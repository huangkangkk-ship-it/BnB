// Advanced Bot AI for tpoisonooo/BnB.
// Replaces only server/bot.js. Game rules, lobby, rendering and assets stay upstream.
// Planner: time-expanded search, chain-reaction prediction, tactical scoring and safe bomb placement.

import { TILE, COLS, ROWS, EMPTY, CRATE, isSoft } from './map.js';
import {
  computeFlameCells, BOMB_FUSE_TICKS, EXPLOSION_TICKS, ROUND_TICKS, TICK_RATE, DT, KICK_SPEED,
} from './game.js';

const DIRS = [
  { dx: 1, dy: 0, dir: 'right' },
  { dx: -1, dy: 0, dir: 'left' },
  { dx: 0, dy: 1, dir: 'down' },
  { dx: 0, dy: -1, dir: 'up' },
];
const tile = n => Math.floor(n / TILE);
const key = (x, y) => `${x},${y}`;
const center = n => n * TILE + TILE / 2;
const clamp = (n, a, b) => Math.max(a, Math.min(b, n));

// Binary min-heap keeps A* frontier operations O(log n), avoiding repeated full-array sorts.
function heapPush(heap, node) {
  let i = heap.length;
  heap.push(node);
  while (i > 0) {
    const p = (i - 1) >> 1;
    if (heap[p].score <= node.score) break;
    heap[i] = heap[p];
    i = p;
  }
  heap[i] = node;
}
function heapPop(heap) {
  const first = heap[0];
  const last = heap.pop();
  if (heap.length) {
    let i = 0;
    while (true) {
      let child = i * 2 + 1;
      if (child >= heap.length) break;
      if (child + 1 < heap.length && heap[child + 1].score < heap[child].score) child++;
      if (heap[child].score >= last.score) break;
      heap[i] = heap[child];
      i = child;
    }
    heap[i] = last;
  }
  return first;
}

export class BotBrain {
  constructor(id, { skill = 5 } = {}) {
    this.id = id;
    this.skill = clamp(skill, 1, 5);
    this.path = [];
    this.lastPos = null;
    this.stuckTicks = 0;
    this.lastPlanTick = -999;
    this.lastGridVer = -1;
    this.lastTarget = null;
    this.aggression = [0.18, 0.3, 0.44, 0.58, 0.7][this.skill - 1];
    this.waitNode = null;
    this.waitTicks = 0;
    this.lastTurtleDismountTick = -99999;
    this.pushPlan = null;
  }

  decide(game) {
    const me = game.players.get(this.id);
    if (!me || !me.alive) return { dirs: [], place: false, use: false };
    if (me.trapped) return { dirs: [], place: false, use: me.inv.needle > 0 };
    // 大厅在每个游戏 tick 前调用 decide；开局倒计时期间引擎拒绝放泡且冻结移动。
    // 此时提前规划布雷会造成“放泡请求被拒绝、逃生路线却被保存”的状态错位。
    if (game.warmup > 0) return { dirs: [], place: false, use: false };

    const x = tile(me.x), y = tile(me.y);
    this.currentTile = [x, y];
    const hazards = this.predictHazards(game);
    // 自己可能同时持有多个遥控水泡；必须离开所有遥控泡的覆盖区再统一引爆，
    // 否则只检查其中一个会导致另一个遥控泡仍覆盖自己时误引爆。
    const remotes = [...game.bombs.values()].filter(b => b.remote && b.ownerId === this.id);
    let canDetonateRemotes = false;
    if (remotes.length) {
      const remoteBlasts = remotes.map(b => new Set(
        computeFlameCells(game.grid, b.tx, b.ty, b.range).map(([a,b]) => key(a,b)),
      ));
      // 把所有自有遥控泡都作为当前危险区；即使已经离开覆盖区，也先完成其他逃生路线。
      canDetonateRemotes = !remoteBlasts.some(blast => blast.has(key(x,y)));
      for (const cells of remoteBlasts) {
        hazards.push({ start: 0, end: EXPLOSION_TICKS + 2, cells });
      }
    }
    const nowDanger = hazards.some(h => h.start <= 0 && h.end >= 0 && h.cells.has(key(x, y)));

    this.detectStuck(me);
    const stepTicks = Math.max(2, Math.ceil(TILE / (Math.max(72, game.effSpeed(me)) * DT)));
    const imminentHere = hazards.some(h => h.start <= stepTicks * 2 && h.cells.has(key(x, y)));
    const mustEscape = nowDanger || imminentHere || (this.path.length > 0 && this.pathInvalid(game, hazards));
    if (mustEscape) {
      this.lastGridVer = game.gridVer;
      this.lastPlanTick = game.tickCount;
      this.waitNode = null;
      this.waitTicks = 0;
      this.pushPlan = null;
      const escape = this.findTimedPath(game, me, hazards, (a,b,t) =>
        t >= 8 && !this.isThreatened(hazards, a, b, t, 12) && this.mobility(game, a, b) >= 2,
      );
      if (escape?.length) {
        this.path = escape;
        this.lastTarget = 'escape';
      } else {
        this.path = [];
      }
    }

    if (this.path.length) return { dirs: this.follow(me), place: false, use: false };

    // 绿乌龟速度过低（84）；在安全条件下用一次自有普通泡拆除坐骑。
    // 坐骑会替玩家挡住这次自爆，并由引擎给予短暂无敌；必须先找到完整逃生路线，
    // 且避开现有炸弹/火焰，不能为了提速把 Bot 送进真正的死亡风险。
    const ownedBombs = [...game.bombs.values()].filter(b=>b.ownerId===this.id).length;
    if (me.mount === 'turtle' && game.tickCount - this.lastTurtleDismountTick > 180
        && me.grace <= 0 && remotes.length === 0 && ownedBombs < me.maxBombs
        && !nowDanger && !imminentHere && !game.bombAt(x,y)) {
      const selfBlast = computeFlameCells(game.grid,x,y,me.range);
      const dismountHazards = [...hazards,{
        start:BOMB_FUSE_TICKS,end:BOMB_FUSE_TICKS+EXPLOSION_TICKS+3,
        cells:new Set(selfBlast.map(([a,b])=>key(a,b))),
      }];
      const escape = this.findTimedPath(game,me,dismountHazards,
        (a,b,t)=>t>=BOMB_FUSE_TICKS-4&&!this.isThreatened(dismountHazards,a,b,t,1)
          &&this.mobility(game,a,b)>=2,
        {block:new Set([key(x,y)]),maxTicks:BOMB_FUSE_TICKS+12});
      if (escape?.length) {
        this.path=escape;
        this.lastTarget='turtle-dismount';
        this.lastTurtleDismountTick=game.tickCount;
        return {dirs:this.follow(me),place:true,use:false};
      }
    }

    // 只有当前站位已脱离全部自有遥控泡覆盖区、且没有待完成的逃生路线时才引爆。
    if (canDetonateRemotes) return { dirs: [], place: true, use: false };

    // 推箱需要连续按住至少 PUSH_TICKS；必须放在战术节流之前，
    // 否则每隔几 tick 返回空方向会重置引擎 pushAcc，导致永远推不动。
    if (this.pushPlan) {
      const p=this.pushPlan;
      const sliding=game.crateSlides?.some(s=>s.fx===p.cx&&s.fy===p.cy);
      const stillThere=game.grid[p.cy]?.[p.cx]===CRATE;
      const pushKey=String(p.cx)+','+String(p.cy)+','+p.dir;
      const pushStarted=me.pushKey===pushKey&&me.pushAcc>0;
      // 首次靠近箱子时给引擎最多两个 tick 建立 pushKey；未真正接触箱子就及时放弃。
      if (stillThere && !pushStarted && !sliding && game.tickCount-p.started < 2) {
        return {dirs:[p.dir],place:false,use:false};
      }
      // 只有引擎确认已开始累计长按，才继续保持方向直到箱子启动滑动。
      if (stillThere && pushStarted && game.tickCount-p.started < 24) {
        return {dirs:[p.dir],place:false,use:false};
      }
      if (sliding) return {dirs:[p.dir],place:false,use:false};
      this.pushPlan=null;
    }

    // 仅限制新战术规划频率；紧急逃生和持续推箱不受影响。
    if (game.tickCount - this.lastPlanTick < 4) {
      return { dirs: [], place: false, use: false };
    }
    this.lastPlanTick = game.tickCount;

    const kickAction = this.chooseKick(game, me, hazards);
    if (kickAction) return kickAction;
    const pushAction = this.choosePush(game, me, hazards);
    if (pushAction) return pushAction;

    const attack = this.chooseBomb(game, me, hazards);
    if (attack) return attack;

    const objectivePath = this.chooseObjective(game, me, hazards);
    if (objectivePath?.length) {
      this.path = objectivePath;
      this.lastTarget = 'objective';
      return { dirs: this.follow(me), place: false, use: false };
    }

    const fallback = this.findTimedPath(game, me, hazards, (a,b,t) => t > 0 && this.mobility(game,a,b) >= 2);
    this.path = fallback || [];
    return { dirs: this.follow(me), place: false, use: false };
  }

  detectStuck(me) {
    const pos = `${Math.round(me.x)},${Math.round(me.y)}`;
    // 路径规划主动等待爆炸经过时，原地不动是预期行为，不应误判为卡死。
    if (this.waitNode) {
      this.lastPos = pos;
      this.stuckTicks = 0;
      return;
    }
    if (pos === this.lastPos) this.stuckTicks++;
    else this.stuckTicks = 0;
    this.lastPos = pos;
    if (this.stuckTicks > Math.round(0.8 * TICK_RATE)) {
      this.path = [];
      this.waitNode = null;
      this.waitTicks = 0;
      this.stuckTicks = 0;
      this.lastPlanTick = -999;
    }
  }

  predictHazards(game) {
    // 遥控泡本身不会倒计时，但会被普通泡连锁引爆；先纳入链式传播，
    // 只有被链式触发的遥控泡才生成有限时间的危险区。
    const bombs = [...game.bombs.values()];
    const times = new Map(bombs.map(b => [b.id, b.remote ? Infinity : Math.max(0, b.fuse)]));
    // A blast that reaches another bomb triggers it; repeat until the chain stabilizes.
    let changed = true;
    for (let pass = 0; changed && pass < bombs.length + 1; pass++) {
      changed = false;
      for (const b of bombs) {
        const t = times.get(b.id);
        const cells = computeFlameCells(game.grid, b.tx, b.ty, b.range);
        for (const other of bombs) {
          if (other.id === b.id) continue;
          if (cells.some(([cx,cy]) => cx === other.tx && cy === other.ty) && times.get(other.id) > t) {
            times.set(other.id, t);
            changed = true;
          }
        }
      }
    }
    const out = [];
    for (const b of bombs) {
      const start = times.get(b.id);
      if (!Number.isFinite(start)) continue; // 未被触发的遥控泡不会自行爆炸
      out.push({ start, end: start + EXPLOSION_TICKS, cells: new Set(computeFlameCells(game.grid,b.tx,b.ty,b.range).map(([a,c])=>key(a,c))) });
    }
    for (const e of game.explosions) {
      out.push({ start: 0, end: Math.max(0,e.ttl), cells: new Set(e.cells.map(([a,b])=>key(a,b))) });
    }
    return out;
  }

  isThreatened(hazards, x, y, t, margin = 0) {
    const k = key(x,y);
    return hazards.some(h => h.cells.has(k) && t + margin >= h.start && t <= h.end + margin);
  }

  walkable(game, x, y, startX, startY) {
    if (x < 0 || y < 0 || x >= COLS || y >= ROWS) return false;
    const flying = game.players.get(this.id)?.mount === 'ufo';
    if (game.grid[y][x] !== EMPTY && !(flying && x > 0 && y > 0 && x < COLS - 1 && y < ROWS - 1)) return false;
    const bomb = game.bombAt(x,y);
    if (bomb && !(x === startX && y === startY)) return false;
    // 引擎会把滑动木箱的目标格也视为实体；寻路必须遵守同一碰撞规则。
    if (game.crateSlides?.some(s => s.tx === x && s.ty === y)) return false;
    return true;
  }

  // Time-expanded A*: each node is (tile, elapsed simulation ticks).
  // Waiting is an explicit action, so a tile may become safe after a blast passes.
  findTimedPath(game, me, hazards, goal, { block = new Set(), maxTicks = 150 } = {}) {
    const sx = tile(me.x), sy = tile(me.y);
    const speed = Math.max(72, game.effSpeed(me));
    const stepTicks = Math.max(2, Math.ceil(TILE / (speed * DT)));
    const start = { x:sx, y:sy, t:0, path:[], score:0 };
    const queue = [start], best = new Map([[key(sx,sy)+'@0',0]]);
    let winner = null, visited = 0;
    while (queue.length && visited++ < 2200) {
      const cur = heapPop(queue);
      if (cur.t > 0 && goal(cur.x,cur.y,cur.t)) { winner = cur; break; }
      const moves = [...DIRS, {dx:0,dy:0,dir:null}];
      for (const m of moves) {
        const nx=cur.x+m.dx, ny=cur.y+m.dy, nt=cur.t+stepTicks;
        if (nt > maxTicks || block.has(key(nx,ny))) continue;
        if (m.dir && !this.walkable(game,nx,ny,sx,sy)) continue;
        if (!m.dir && !this.walkable(game,nx,ny,sx,sy)) continue;
        if (this.isThreatened(hazards,nx,ny,nt,2)) continue;
        // 移动并非瞬移：抵达下一格前，角色仍有一段时间占据当前格。
        // 旧逻辑只检查目的格，可能规划出“目的格安全、离开途中却被当前格火焰击中”的路线。
        // 按半格行程估算离开时间；原地等待则整段时间都必须保证当前格安全。
        let unsafe=false;
        const sourceHold=m.dir?Math.max(1,Math.ceil(stepTicks/2)):stepTicks;
        for(let t=cur.t+1;t<=Math.min(nt,cur.t+sourceHold);t++) {
          if(this.isThreatened(hazards,cur.x,cur.y,t,0)){unsafe=true;break;}
        }
        // 目的格也要覆盖完整移动区间，避免火焰在到达前后出现。
        if(!unsafe) {
          for(let t=cur.t+1;t<=nt;t+=2) {
            if(this.isThreatened(hazards,nx,ny,t,0)){unsafe=true;break;}
          }
        }
        if(unsafe) continue;
        const nk=key(nx,ny)+'@'+nt;
        const cost=nt + this.positionPenalty(game,nx,ny);
        if((best.get(nk)??Infinity)<=cost) continue;
        best.set(nk,cost);
        heapPush(queue,{x:nx,y:ny,t:nt,path:[...cur.path,[nx,ny,m.dir?0:stepTicks]],score:cost+this.heuristic(game,nx,ny)});
      }
    }
    return winner?.path || null;
  }

  heuristic(game,x,y) {
    return Math.max(0, 4-this.mobility(game,x,y))*5;
  }

  positionPenalty(game,x,y) {
    let penalty=0;
    if (this.mobility(game,x,y) <= 1) penalty+=18;
    if (DIRS.some(d=>isSoft(game.grid[y+d.dy]?.[x+d.dx]))) penalty-=2;
    return penalty;
  }

  mobility(game,x,y) {
    let n=0;
    for(const d of DIRS) if(this.walkable(game,x+d.dx,y+d.dy,x,y)) n++;
    return n;
  }

  choosePush(game, me, hazards) {
    const sx=tile(me.x), sy=tile(me.y);
    const enemies=[...game.players.values()].filter(p=>p.id!==this.id&&p.alive&&!p.trapped);
    if (!enemies.length) return null;
    const candidates=[];
    // 只考虑靠近敌人、且推向敌人方向的箱子；Bot 可从侧面绕到箱子后方。
    for(let cy=1;cy<ROWS-1;cy++) for(let cx=1;cx<COLS-1;cx++) {
      if(game.grid[cy][cx]!==CRATE
        ||game.crateSlides?.some(sl=>sl.fx===cx&&sl.fy===cy)) continue;
      for(const d of DIRS) {
        const ax=cx-d.dx, ay=cy-d.dy;
        const nx=cx+d.dx, ny=cy+d.dy;
        if(!this.walkable(game,ax,ay,sx,sy)) continue;
        if(nx<0||ny<0||nx>=COLS||ny>=ROWS||game.grid[ny][nx]!==EMPTY
          ||game.bombAt(nx,ny)||game.items.some(it=>it.x===nx&&it.y===ny)
          ||game.crateSlides?.some(sl=>sl.tx===nx&&sl.ty===ny)
          ||[...game.players.values()].some(p=>p.alive&&game.overlapsTile(p,nx,ny))) continue;
        const useful=enemies.some(e=>{
          const ex=tile(e.x),ey=tile(e.y);
          if(d.dx!==0) return ey===cy && Math.sign(ex-cx)===d.dx
            && Math.abs(ex-cx)<=5 && Math.abs(sy-cy)<=4;
          return ex===cx && Math.sign(ey-cy)===d.dy
            && Math.abs(ey-cy)<=5 && Math.abs(sx-cx)<=4;
        });
        if(!useful) continue;
        const distance=Math.abs(ax-sx)+Math.abs(ay-sy);
        const enemyDistance=Math.min(...enemies.map(e=>Math.abs(tile(e.x)-cx)+Math.abs(tile(e.y)-cy)));
        const rough=24-distance*1.5-enemyDistance*0.6;
        if(rough>0) candidates.push({cx,cy,ax,ay,dir:d.dir,rough,distance});
      }
    }
    // 先按便宜的几何评分排序，只对最有希望的 4 个箱子做时间寻路。
    candidates.sort((a,b)=>b.rough-a.rough);
    for(const c of candidates.slice(0,4)) {
      const path=(sx===c.ax&&sy===c.ay)?[]:this.findTimedPath(game,me,hazards,
        (x,y,t)=>t>0&&x===c.ax&&y===c.ay,{maxTicks:75});
      if(!path?.length&&(sx!==c.ax||sy!==c.ay)) continue;
      if(path?.length) {
        this.path=path;
        this.lastTarget='push-setup';
        return {dirs:this.follow(me),place:false,use:false};
      }
      this.pushPlan={cx:c.cx,cy:c.cy,dir:c.dir,started:game.tickCount};
      this.lastTarget='push-crate';
      return {dirs:[c.dir],place:false,use:false};
    }
    return null;
  }

  chooseKick(game, me, hazards) {
    if (!me.kick || me.mount || game.tickCount - (this.lastKickTick ?? -99999) < 12) return null;
    const sx=tile(me.x), sy=tile(me.y);
    const players=[...game.players.values()].filter(p=>p.alive);
    const enemies=players.filter(p=>p.id!==this.id&&!p.trapped);
    let best=null;
    // 最近的少量普通泡优先评估，避免每个 Bot 每 tick 对全场炸弹重复寻路。
    const bombs=[...game.bombs.values()]
      .filter(b=>!b.remote&&!b.slide&&b.fuse<=Math.round(1.35*TICK_RATE))
      .sort((a,b)=>(Math.abs(a.tx-sx)+Math.abs(a.ty-sy))-(Math.abs(b.tx-sx)+Math.abs(b.ty-sy)))
      .slice(0,5);
    for (const bomb of bombs) {
      for (const d of DIRS) {
        const ax=bomb.tx-d.dx, ay=bomb.ty-d.dy;
        if (!this.walkable(game,ax,ay,sx,sy)) continue;
        // 与引擎 updateBombSlides 保持一致：水泡遇到角色时停在角色前一格。
        let stopX=bomb.tx, stopY=bomb.ty, travel=0;
        // 按剩余引信时间与引擎真实踢泡速度估算可滑行格数，而不是固定只预测 4 格。
        const slideDistance=bomb.fuse*KICK_SPEED*DT;
        const bombAxis=d.dx!==0?bomb.px:bomb.py;
        const nextBoundary=d.dx>0?(bomb.tx+1)*TILE:d.dx<0?bomb.tx*TILE:
          d.dy>0?(bomb.ty+1)*TILE:bomb.ty*TILE;
        const firstCross=Math.abs(nextBoundary-bombAxis);
        const maxSlideTiles=slideDistance<firstCross?0:Math.min(
          Math.max(COLS,ROWS),1+Math.floor((slideDistance-firstCross)/TILE));
        for(let n=1;n<=maxSlideTiles;n++) {
          const tx=bomb.tx+d.dx*n, ty=bomb.ty+d.dy*n;
          if(tx<0||ty<0||tx>=COLS||ty>=ROWS||game.grid[ty][tx]!==EMPTY
            ||(game.bombAt(tx,ty)&&game.bombAt(tx,ty)!==bomb)
            ||game.crateSlides?.some(sl=>sl.tx===tx&&sl.ty===ty)) break;
          if(players.some(p=>p.id!==this.id&&game.overlapsTile(p,tx,ty))) break;
          // 不能把泡踢进自己当前格；引擎也会在该角色处阻挡。
          if(Math.abs(sx-tx)===0&&Math.abs(sy-ty)===0) break;
          stopX=tx; stopY=ty; travel++;
        }
        if(travel<1) continue;
        // 踢泡后 Bot 仍需从原站位脱离爆炸范围；若水泡滑行耗时后剩余引信
        // 不足以让 Bot 至少走开一格，就不执行这次高风险踢泡。
        const slideTicks=Math.ceil((firstCross+(travel-1)*TILE)/(KICK_SPEED*DT));
        const escapeTicks=Math.max(2,Math.ceil(TILE/(Math.max(72,game.effSpeed(me))*DT)));
        if(bomb.fuse-slideTicks < escapeTicks+2) continue;
        const blast=computeFlameCells(game.grid,stopX,stopY,bomb.range);
        const blastSet=new Set(blast.map(([x,y])=>key(x,y)));
        // Bot 踢泡时会停在泡后方；必须至少有一格可立即撤离的安全出口。
        const hasEscape=DIRS.some(ed=>{
          const ex=ax+ed.dx, ey=ay+ed.dy;
          return this.walkable(game,ex,ey,ax,ay)&&!blastSet.has(key(ex,ey));
        });
        const hitsEnemy=enemies.some(e=>blastSet.has(key(tile(e.x),tile(e.y))));
        const hitsMe=blastSet.has(key(sx,sy));
        if(!hitsEnemy || hitsMe || !hasEscape) continue;
        const distance=Math.abs(ax-sx)+Math.abs(ay-sy);
        const score=(hitsEnemy?18:0)+Math.min(4,travel)-distance*1.2;
        if(!best||score>best.score) best={bomb,ax,ay,dir:d.dir,score};
      }
    }
    if(!best||best.score<8) return null;
    const path=(sx===best.ax&&sy===best.ay)?[]:this.findTimedPath(game,me,hazards,
      (x,y,t)=>t>0&&x===best.ax&&y===best.ay,{maxTicks:Math.max(1,best.bomb.fuse-3)});
    if(!path?.length&&(sx!==best.ax||sy!==best.ay)) return null;
    if(path?.length) {
      this.path=path;
      this.lastTarget='kick-setup';
      return {dirs:this.follow(me),place:false,use:false};
    }
    // 抵达泡后方后持续朝泡移动；引擎碰撞时会执行原生 tryKick。
    this.lastKickTick=game.tickCount;
    this.lastTarget='kick';
    return {dirs:[best.dir],place:false,use:false};
  }

  // Estimate how many independent escape directions remain after a candidate blast.
  // This scores corridor denial, not just whether the enemy currently stands in the flame line.
  enemyEscapeOptions(game, enemy, blastSet, maxSteps, startX=tile(enemy.x), startY=tile(enemy.y)) {
    const sx=startX, sy=startY;
    const flying=enemy.mount==='ufo';
    const canStand=(x,y)=>{
      if(x<=0||y<=0||x>=COLS-1||y>=ROWS-1) return false;
      if(!flying&&game.grid[y]?.[x]!==EMPTY) return false;
      if(game.bombAt(x,y)) return false;
      if(game.crateSlides?.some(sl=>sl.tx===x&&sl.ty===y)) return false;
      return true;
    };
    let routes=0;
    const safeArea=new Set();
    for(const d of DIRS) {
      const nx=sx+d.dx, ny=sy+d.dy;
      if(!canStand(nx,ny)) continue;
      // A player may cross a future flame tile before detonation; only the final tile must be safe.
      const queue=[[nx,ny,1]], seen=new Set([key(nx,ny)]);
      let hasSafeDestination=false;
      for(let i=0;i<queue.length;i++) {
        const [x,y,depth]=queue[i];
        if(!blastSet.has(key(x,y))) { hasSafeDestination=true; safeArea.add(key(x,y)); }
        if(depth>=maxSteps) continue;
        for(const step of DIRS) {
          const ax=x+step.dx, ay=y+step.dy, k=key(ax,ay);
          if(seen.has(k)||!canStand(ax,ay)) continue;
          seen.add(k);
          queue.push([ax,ay,depth+1]);
        }
      }
      if(hasSafeDestination) routes++;
    }
    return {routes,area:safeArea.size};
  }
  chooseBomb(game, me, hazards) {
    let owned=0;
    for(const b of game.bombs.values()) if(b.ownerId===this.id) owned++;
    if(owned>=me.maxBombs || game.bombAt(tile(me.x),tile(me.y))) return null;
    const x=tile(me.x), y=tile(me.y);
    const enemies=[...game.players.values()].filter(p=>p.id!==this.id&&p.alive&&!p.trapped);
    const blast=computeFlameCells(game.grid,x,y,me.range);
    const blastSet=new Set(blast.map(([bx,by])=>key(bx,by)));
    let boxCount=0, score=0;
    for(const [bx,by] of blast) {
      if(isSoft(game.grid[by]?.[bx])) boxCount++;
      for(const e of enemies) {
        const ex=tile(e.x),ey=tile(e.y);
        if(ex===bx&&ey===by) score+=12;
        else if(Math.abs(ex-bx)+Math.abs(ey-by)===1) score+=2.5;
      }
    }
    const boxYield=[0,4,10,17,25,31][Math.min(5,boxCount)] ?? 31;
    score += boxYield;
    for(const e of enemies) {
      const ex=tile(e.x),ey=tile(e.y);
      const exits=DIRS.filter(d=>this.walkable(game,ex+d.dx,ey+d.dy,ex,ey)).length;
      if(blast.some(([bx,by])=>Math.abs(ex-bx)+Math.abs(ey-by)<=1)) {
        score += exits<=1?10:exits===2?4:0;
      }
      // 不只瞄准敌人当前所在格：按其最近方向做短距离预测，
      // 若引信期间的可能落点进入爆炸线，给封路布雷额外权重。
      const dir=e.dirs?.[e.dirs.length-1];
      if(dir) {
        const ticks=Math.min(Math.round(TICK_RATE*0.9),Math.max(1,Math.floor(BOMB_FUSE_TICKS*0.4)));
        const tiles=Math.min(2,Math.floor(game.effSpeed(e)*DT*ticks/TILE));
        let px=ex,py=ey;
        if(dir==='left') px-=tiles;
        else if(dir==='right') px+=tiles;
        else if(dir==='up') py-=tiles;
        else if(dir==='down') py+=tiles;
        if(px>0&&py>0&&px<COLS-1&&py<ROWS-1&&blastSet.has(key(px,py))) score+=9;
        else if(px>0&&py>0&&px<COLS-1&&py<ROWS-1
          &&blast.some(([bx,by])=>Math.abs(px-bx)+Math.abs(py-by)===1)) score+=3;
      }
      // Reward placements that cut off escape directions or leave only a tiny safe pocket.
      const blastDistance=Math.min(...blast.map(([bx,by])=>Math.abs(ex-bx)+Math.abs(ey-by)));
      if(blastDistance<=2) {
        const maxSteps=Math.min(7,Math.max(2,Math.floor(game.effSpeed(e)*DT*BOMB_FUSE_TICKS/TILE)));
        const escape=this.enemyEscapeOptions(game,e,blastSet,maxSteps);
        if(escape.routes===0) score+=20;
        else if(escape.routes===1) score+=13;
        else if(escape.routes===2) score+=6;
        if(escape.area<=4) score+=6;
        else if(escape.area<=8) score+=3;
      }
    }
    if(score < 4) return null;
    const ownHazards=[...hazards,{start:BOMB_FUSE_TICKS,end:BOMB_FUSE_TICKS+EXPLOSION_TICKS,
      cells:new Set(blast.map(([a,b])=>key(a,b)))}];
    const safe=this.findTimedPath(game,me,ownHazards,(a,b,t)=>t>=BOMB_FUSE_TICKS-4&&!this.isThreatened(ownHazards,a,b,t,0),
      {block:new Set([key(x,y)]),maxTicks:BOMB_FUSE_TICKS+10});
    if(!safe?.length) return null;
    // Expert bots prefer remote bombs against a nearby opponent when available.
    if(enemies.length && me.inv.remote>0 && score>=9 && this.skill>=4) {
      this.path=safe;
      return {dirs:this.follow(me),place:false,use:true};
    }
    this.path=safe;
    return {dirs:this.follow(me),place:true,use:false};
  }

  chooseObjective(game, me, hazards) {
    const sx=tile(me.x), sy=tile(me.y);
    const candidates=[];
    const enemies=[...game.players.values()].filter(p=>p.id!==this.id&&p.alive&&!p.trapped);
    const chaseWeight=this.aggression+(game.tickCount/ROUND_TICKS)*0.18;

    // 高价值目标优先，但每个目标都必须单独验证可达性。
    for(const it of (me.mount==='ufo'?[]:game.items)) {
      const distance=Math.abs(it.x-sx)+Math.abs(it.y-sy);
      const value=this.itemValue(it,me);
      if(value>0) candidates.push({x:it.x,y:it.y,score:value*3.2-distance*1.15});
    }

    // 预测敌人的短时移动方向，抢占其前方可封锁的相邻格。
    for(const enemy of enemies) {
      const speed=Math.max(72,game.effSpeed(enemy));
      const dir=enemy.dirs?.[enemy.dirs.length-1];
      const lead=Math.min(10,Math.max(3,Math.ceil(TILE/(speed*DT))));
      let ex=tile(enemy.x), ey=tile(enemy.y);
      const advance=Math.max(0,Math.round(speed*DT*lead/TILE));
      if(dir==='left') ex-=advance;
      else if(dir==='right') ex+=advance;
      else if(dir==='up') ey-=advance;
      else if(dir==='down') ey+=advance;
      ex=clamp(ex,1,COLS-2); ey=clamp(ey,1,ROWS-2);
      for(const d of DIRS) {
        const gx=ex+d.dx, gy=ey+d.dy;
        if(!this.walkable(game,gx,gy,sx,sy)) continue;
        const distance=Math.abs(gx-sx)+Math.abs(gy-sy);
        const futureBlast=computeFlameCells(game.grid,gx,gy,me.range);
        const futureSet=new Set(futureBlast.map(([bx,by])=>key(bx,by)));
        const canHit=futureSet.has(key(ex,ey));
        let denial=0;
        const blastDistance=Math.min(...futureBlast.map(([bx,by])=>Math.abs(ex-bx)+Math.abs(ey-by)));
        if(blastDistance<=2) {
          const steps=Math.min(6,Math.max(2,Math.floor(speed*DT*BOMB_FUSE_TICKS/TILE)));
          const escape=this.enemyEscapeOptions(game,enemy,futureSet,steps,ex,ey);
          denial=escape.routes===0?15:escape.routes===1?10:escape.routes===2?4:0;
          if(escape.area<=4) denial+=4;
        }
        candidates.push({x:gx,y:gy,score:(canHit?11:6)*chaseWeight-distance*0.75+denial});
      }
    }

    // 多箱布雷点势场：偏好可覆盖多块软箱且保有活动空间的位置。
    for(let y=1;y<ROWS-1;y++) for(let x=1;x<COLS-1;x++) {
      if(!this.walkable(game,x,y,sx,sy)) continue;
      let boxes=0;
      for(const [bx,by] of computeFlameCells(game.grid,x,y,me.range)) {
        if(isSoft(game.grid[by]?.[bx])) boxes++;
      }
      if(boxes===0) continue;
      const mobility=this.mobility(game,x,y);
      if(mobility<2) continue;
      const distance=Math.abs(x-sx)+Math.abs(y-sy);
      const yieldScore=boxes>=4?19:boxes===3?15:boxes===2?10:5;
      candidates.push({x,y,score:yieldScore-distance*0.9+Math.min(3,mobility)});
    }

    candidates.sort((a,b)=>b.score-a.score);
    const seen=new Set();
    let checked=0;
    // 限制每次决策的候选验证数量，避免高频战斗帧反复进行大量完整寻路。
    for(const candidate of candidates) {
      const k=key(candidate.x,candidate.y);
      if(seen.has(k)) continue;
      seen.add(k);
      if(++checked>8) break;
      const path=this.findTimedPath(game,me,hazards,(x,y,t)=>t>0&&x===candidate.x&&y===candidate.y,
        {maxTicks:120});
      if(path?.length) return path;
    }
    return null;
  }

  itemValue(it,me) {
    const gap=(value,cap)=>Math.max(0,cap-value);
    const values={
      shoe:me.speed>=me.caps.speed?0:5+gap(me.speed,me.caps.speed)/24*1.4,
      bubble:me.maxBombs>=me.caps.bombs?0:6+gap(me.maxBombs,me.caps.bombs)*2,
      potion:me.range>=me.caps.range?0:5+gap(me.range,me.caps.range)*1.8,
      needle:me.inv.needle>=2?0:5+(2-me.inv.needle)*1.2,
      remote:me.inv.remote>=2?0:4+(2-me.inv.remote),
      gremlin:me.range>=me.caps.range?0:11,
      devil:me.speed>=me.caps.speed?0:11,
      kick:me.kick?0:6,
      turtle:me.mount==='turtle'?0:5,
      owl:me.mount==='owl'?0:6,
      pirateTurtle:me.mount==='pirateTurtle'?0:8,
      ufo:me.mount==='ufo'?0:7,
    };
    return values[it.kind]??2;
  }

  pathInvalid(game,hazards) {
    if(!this.path.length) return true;
    const [sx,sy]=this.currentTile || [tile(this.lastX??0),tile(this.lastY??0)];
    const me=game.players.get(this.id);
    const stepTicks=Math.max(2,Math.ceil(TILE/(Math.max(72,game.effSpeed(me))*DT)));
    let elapsed=0;
    for(let i=0;i<this.path.length;i++) {
      const [x,y,wait=0]=this.path[i];
      elapsed += wait || stepTicks;
      if(!this.walkable(game,x,y,sx,sy)) return true;
      if(this.isThreatened(hazards,x,y,elapsed,2)) return true;
    }
    return false;
  }

  follow(me) {
    while(this.path.length) {
      const [x,y,wait=0]=this.path[0];
      const dx=center(x)-me.x, dy=center(y)-me.y;
      if(wait>0 && x===tile(me.x) && y===tile(me.y)) {
        const node=x+','+y+','+wait;
        if(this.waitNode!==node) {
          this.waitNode=node;
          this.waitTicks=wait;
        }
        this.waitTicks--;
        if(this.waitTicks>0) return [];
        this.path.shift();
        this.waitNode=null;
        continue;
      }
      if(Math.abs(dx)<=3&&Math.abs(dy)<=3) {
        this.path.shift();
        this.waitNode=null;
        this.waitTicks=0;
        continue;
      }
      return [Math.abs(dx)>=Math.abs(dy)?(dx>0?'right':'left'):(dy>0?'down':'up')];
    }
    this.waitNode=null;
    this.waitTicks=0;
    return [];
  }
}
