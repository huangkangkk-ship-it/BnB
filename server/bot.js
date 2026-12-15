// Bot AI v2：危险图 + BFS 寻路 + 走位预判与战术站位
// 优先级：紧急逃命 > 安全发育 > 预判封路与攻击站位 > 软块开路

import { TILE, COLS, ROWS, EMPTY, isSoft } from './map.js';
import { computeFlameCells, BOMB_FUSE_TICKS, ROUND_TICKS, TICK_RATE, DT } from './game.js';

const tile = (v) => Math.floor(v / TILE);
const key = (x, y) => `${x},${y}`;
const DIRS4 = [[1, 0], [-1, 0], [0, 1], [0, -1]];

// 所有未爆水泡未来的火焰覆盖（软危险：可以穿过，但不能停留）
// 遥控水泡不会自行爆炸，不计入危险（由持有者的引爆逻辑单独处理）
export function flameDangerMap(game) {
  const danger = new Set();
  for (const b of game.bombs.values()) {
    if (b.remote) continue;
    for (const [x, y] of computeFlameCells(game.grid, b.tx, b.ty, b.range)) danger.add(key(x, y));
  }
  return danger;
}

// 正在爆炸的格子（硬危险：绝不踏入）
export function explosionSet(game) {
  const set = new Set();
  for (const e of game.explosions) for (const [x, y] of e.cells) set.add(key(x, y));
  return set;
}

export class BotBrain {
  constructor(id) {
    this.id = id;
    this.path = [];      // 剩余路径（格坐标，不含当前格）
    this.lastX = 0;
    this.lastY = 0;
    this.stuck = 0;
    this.escape = false; // 当前路径是否为逃生路径（逃生路径允许穿过未来火焰格）
    this._wp = null;     // followPath 正在走向的路径点标识
    this._nextThinkTick = 0; // 下一次主动战术决策时间（游戏 tick）
    this._intentPause = 0;   // 到达目标后的短暂停顿，避免机械地连续变向
    this._lastDirs = [];     // 保留上一帧方向，减少无意义的抖动
    this._turtleSacrifice = null; // 正在等待绿乌龟被自己的水泡炸掉
    this._combo = null;           // 两泡连锁攻击计划
  }

  // 返回 {dirs: [...], place: boolean, use: boolean}
  decide(game) {
    const me = game.players.get(this.id);
    if (!me || !me.alive) return { dirs: [], place: false, use: false };
    // 被困时立即自救，不受拟人化思考延迟影响
    if (me.trapped) return { dirs: [], place: false, use: me.inv.needle > 0 };
    const tx = tile(me.x);
    const ty = tile(me.y);
    const k = key(tx, ty);
    const flame = flameDangerMap(game);
    const boom = explosionSet(game);
    const union = new Set([...flame, ...boom]);

    // 自己的遥控水泡：一旦脱离其火焰范围就引爆（place = 空格语义，引擎内仲裁为引爆）
    for (const b of game.bombs.values()) {
      if (b.remote && b.ownerId === this.id) {
        const cells = computeFlameCells(game.grid, b.tx, b.ty, b.range);
        if (!cells.some(([x, y]) => x === tx && y === ty)) {
          return { dirs: this.followPath(me), place: true, use: false };
        }
      }
    }

    // 绿乌龟脱身必须真正留在自己放下的水泡上，不能放完就自动寻路逃跑。
    if (this._turtleSacrifice) {
      const pending = game.bombAt(this._turtleSacrifice.x, this._turtleSacrifice.y);
      if (me.mount === 'turtle' && pending && pending.ownerId === this.id) {
        return { dirs: [], place: false, use: false };
      }
      // 坐骑已被火焰消耗，或水泡已不在原位：结束等待状态。
      this._turtleSacrifice = null;
    }
    // 绿乌龟是最慢坐骑；利用坐骑挡一次火焰的规则，主动用自己的泡泡换掉它。
    if (me.mount === 'turtle' && !game.bombAt(tx, ty) && !union.has(k)) {
      let owned = 0;
      for (const b of game.bombs.values()) if (b.ownerId === this.id) owned++;
      if (owned < me.maxBombs) {
        this.path = [];
        this.escape = false;
        this._turtleSacrifice = { x: tx, y: ty };
        return { dirs: [], place: true, use: false };
      }
    }

    // 连锁攻击进行中：先沿预定路线到第二个落泡点，再放第二泡并立即撤离。
    // 该分支必须早于普通寻路，否则普通危险评估会把“故意经过首泡火线”的路线取消。
    if (this._combo) {
      const combo = this._combo;
      const first = game.bombAt(combo.firstX, combo.firstY);
      if (!first || first.ownerId !== this.id) {
        this._combo = null;
        this.path = [];
        this.escape = false;
      } else if (this.path.length) {
        const blocked = this.path.some(([x, y]) => boom.has(key(x, y)) || game.bombAt(x, y));
        if (blocked) {
          this._combo = null;
          this.path = [];
          this.escape = false;
        } else {
          const dirs = this.followPath(me);
          this._lastDirs = dirs;
          return { dirs, place: false, use: false };
        }
      } else if (tx === combo.targetX && ty === combo.targetY && !game.bombAt(tx, ty)) {
        let owned = 0;
        for (const b of game.bombs.values()) if (b.ownerId === this.id) owned++;
        if (owned < me.maxBombs) {
          this.path = combo.escapePath;
          this.escape = true;
          this._combo = null;
          const dirs = this.followPath(me);
          this._lastDirs = dirs;
          return { dirs, place: true, use: false };
        }
        this._combo = null;
        this.path = [];
        this.escape = false;
      } else {
        this._combo = null;
        this.path = [];
        this.escape = false;
      }
    }

    // 卡死检测：长时间没挪动就清空路径重新决策
    if (Math.abs(me.x - this.lastX) < 1 && Math.abs(me.y - this.lastY) < 1) this.stuck++;
    else this.stuck = 0;
    this.lastX = me.x;
    this.lastY = me.y;
    if (this.stuck > Math.round(1.25 * TICK_RATE)) { // 约 1.25s 没挪动
      this.path = [];
      this.escape = false;
      this.stuck = 0;
    }

    // 路径保持粘性：只在路径失效，或身处危险且无路可走时才重算逃生路。
    // 每 tick 按当前格重算会让路径点在格子边界处提前切换，导致斜切拐弯卡进砖块
    const invalid = this.pathInvalid(game, union, boom);
    if (invalid || (union.has(k) && this.path.length === 0)) {
      // 危险处理是即时反应：绝不为了“像人”而延迟躲避
      this.path = this.bfs(game, tx, ty, (x, y) => !union.has(key(x, y)), { avoid: boom })
        ?? this.randomStep(game, tx, ty, union);
      this.escape = true;
      this._intentPause = 0;
    } else if (this.path.length === 0) {
      // 非紧急决策按 4–9 tick 的节奏思考（约 0.13–0.30 秒）；
      // 目标路径走完后偶尔短暂停顿，避免每帧重新选目标造成“机器抖动”。
      if (!union.has(k)) {
        const kick = this.tryKickAttack(game, me, tx, ty, union);
        if (kick) {
          this._lastDirs = kick.dirs ?? [];
          this._nextThinkTick = game.tickCount + this.thinkTicks(game, 2, 4);
          return kick;
        }
        const push = this.tryPushBlock(game, me, tx, ty, union);
        if (push) return push;
      }
      if (this._intentPause > 0) {
        this._intentPause--;
        return { dirs: [], place: false, use: false };
      }
      if (game.tickCount < this._nextThinkTick) {
        return { dirs: this._lastDirs, place: false, use: false };
      }
      const placed = this.tryPlace(game, me, tx, ty, flame, boom);
      if (placed) {
        this._nextThinkTick = game.tickCount + this.thinkTicks(game, 3, 6);
        this._lastDirs = placed.dirs ?? [];
        return placed;
      }
      // 目标寻路失败时也尝试探索，但不盲目反复随机改向
      this.path = this.findObjective(game, me, tx, ty, union)
        ?? this.randomStep(game, tx, ty, union)
        ?? [];
      this.escape = false;
      this._nextThinkTick = game.tickCount + this.thinkTicks(game, 3, 6);
      this._intentPause = this.path.length ? 0 : this.thinkTicks(game, 2, 5);
    }
    const dirs = this.followPath(me);
    this._lastDirs = dirs;
    return { dirs, place: false, use: false };
  }

  // 使用游戏自身随机源（若有），便于保持引擎随机行为一致；不引入额外依赖。
  random(game) {
    const rng = typeof game.random === 'function' ? game.random : Math.random;
    return rng();
  }

  thinkTicks(game, min, max) {
    return min + Math.floor(this.random(game) * (max - min + 1));
  }

  // 路径是否失效：终点必须仍是安全格；途经格不能踩正爆炸的火焰、不能被新水泡堵住；
  // 非逃生路径额外要求不穿过任何危险格
  pathInvalid(game, union, boom) {
    if (this.path.length === 0) return false;
    for (const [x, y] of this.path) {
      if (boom.has(key(x, y)) || game.bombAt(x, y)) return true;
      if (!this.escape && union.has(key(x, y))) return true;
    }
    const [ex, ey] = this.path[this.path.length - 1];
    return union.has(key(ex, ey));
  }

  // 贴软块或贴敌人时放泡，前提是存在能在引信内走完的逃生路线
  // 预测敌人未来 1~2 格：只依据当前输入方向与真实碰撞地图，不假设敌人能穿墙。
  predictEnemy(enemy, game) {
    const out = [];
    const dir = enemy.dirs?.[enemy.dirs.length - 1];
    const vec = { right: [1, 0], left: [-1, 0], down: [0, 1], up: [0, -1] }[dir];
    if (!vec) return [[tile(enemy.x), tile(enemy.y)]];
    let x = tile(enemy.x);
    let y = tile(enemy.y);
    for (let step = 1; step <= 2; step++) {
      const nx = x + vec[0];
      const ny = y + vec[1];
      if (!this.walkable(game, nx, ny)) break;
      x = nx;
      y = ny;
      out.push([x, y]);
    }
    return out.length ? out : [[tile(enemy.x), tile(enemy.y)]];
  }

  // 评估放泡是否有战术价值；先确认安全出口，再考虑预判封路。
  tryPlace(game, me, tx, ty, flame, boom) {
    let owned = 0;
    for (const b of game.bombs.values()) if (b.ownerId === this.id) owned++;
    if (owned >= me.maxBombs || game.bombAt(tx, ty)) return null;

    const enemies = [...game.players.values()].filter(
      (p) => p.id !== this.id && p.alive && !p.trapped,
    );
    const nearSoft = DIRS4.some(([dx, dy]) => isSoft(game.grid[ty + dy]?.[tx + dx]));
    // 更积极地争夺近距离主动权：敌人进入 5 格内时，即使旁边没有软块，
    // 也允许在有安全退路的前提下布泡施压；不突破角色自身的泡泡上限。
    const nearEnemy = enemies.some((enemy) =>
      Math.abs(tile(enemy.x) - tx) + Math.abs(tile(enemy.y) - ty) <= 5
    );
    const ownFlameCells = computeFlameCells(game.grid, tx, ty, me.range);
    // 预演连锁：本次火焰触及的水泡会立即爆炸，继续扩展其火焰覆盖。
    const chainFlame = new Set(ownFlameCells.map(([x, y]) => key(x, y)));
    const chainQueue = [];
    const chainedIds = new Set();
    for (const [x, y] of ownFlameCells) {
      const b = game.bombAt(x, y);
      if (b && !chainedIds.has(b.id)) {
        chainedIds.add(b.id);
        chainQueue.push(b);
      }
    }
    while (chainQueue.length) {
      const chained = chainQueue.shift();
      for (const [x, y] of computeFlameCells(game.grid, chained.tx, chained.ty, chained.range)) {
        chainFlame.add(key(x, y));
        const next = game.bombAt(x, y);
        if (next && !chainedIds.has(next.id)) {
          chainedIds.add(next.id);
          chainQueue.push(next);
        }
      }
    }
    let predictedHit = false;
    let pressure = 0;
    for (const enemy of enemies) {
      const predicted = this.predictEnemy(enemy, game);
      const now = [tile(enemy.x), tile(enemy.y)];
      for (let i = 0; i < predicted.length; i++) {
        const [ex, ey] = predicted[i];
        if (chainFlame.has(key(ex, ey))) {
          predictedHit = true;
          pressure += i === 0 ? 3 : 2;
          break;
        }
      }
      if (chainFlame.has(key(now[0], now[1]))) {
        predictedHit = true;
        pressure += 2;
      }
    }
    // 进攻策略：贴软块时持续开路；敌人靠近时主动布泡压迫；
    // 有明确命中机会时优先攻击。远离敌人且没有软块时仍不做纯随机空放。
    if (!nearSoft && !predictedHit && !nearEnemy) return null;

    const soft = new Set([...flame, ...chainFlame]);
    const escape = this.bfs(game, tx, ty,
      (x, y) => !soft.has(key(x, y)) && !boom.has(key(x, y)),
      { avoid: boom, blocked: new Set([key(tx, ty)]) });
    if (!escape || !escape.length) return null;

    // 逃生时间必须留出缓冲；越接近残局，缓冲略微收紧但不允许明显自杀。
    const distanceTicks = escape.length * (TILE / Math.max(1, game.effSpeed(me)) / DT);
    const progress = Math.max(0, Math.min(1, game.tickCount / ROUND_TICKS));
    const safetyMargin = Math.round((0.8 - progress * 0.18) * TICK_RATE);
    if (distanceTicks + safetyMargin >= BOMB_FUSE_TICKS) return null;

    // 若角色容量允许同时放至少两泡，尝试规划一次真正的连锁爆破：
    // 第一泡落在当前位置，沿第一泡火线内的可走格到第二落点，第二泡被第一泡引爆，
    // 然后沿预先验证的安全出口撤离。角色容量只有 1 时不伪造额外泡泡。
    if (owned + 1 < me.maxBombs && (nearEnemy || predictedHit)) {
      const existingDanger = new Set([...flame, ...boom]);
      let bestCombo = null;
      let bestComboScore = -Infinity;
      for (const [cx, cy] of ownFlameCells) {
        if ((cx === tx && cy === ty) || !this.walkable(game, cx, cy)) continue;
        const approach = this.bfs(game, tx, ty, (x, y) => x === cx && y === cy,
          { avoid: existingDanger, maxDepth: 12 });
        if (!approach || !approach.length) continue;
        const secondFlame = computeFlameCells(game.grid, cx, cy, me.range);
        const combined = new Set([...chainFlame, ...secondFlame]);
        const escapeAvoid = new Set([...existingDanger, ...combined]);
        const exit = this.bfs(game, cx, cy, () => false,
          { avoid: escapeAvoid, blocked: new Set([key(cx, cy)]), maxDepth: 16 });
        if (!exit || !exit.length) continue;
        const comboTicks = (approach.length + exit.length) * (TILE / Math.max(1, game.effSpeed(me)) / DT);
        if (comboTicks + safetyMargin >= BOMB_FUSE_TICKS) continue;
        let enemyCoverage = 0;
        for (const enemy of enemies) {
          const targets = [[tile(enemy.x), tile(enemy.y)], ...this.predictEnemy(enemy, game)];
          if (targets.some(([ex, ey]) => combined.has(key(ex, ey)))) enemyCoverage += 1;
        }
        const extraCoverage = secondFlame.reduce((n, [x, y]) =>
          n + (!chainFlame.has(key(x, y)) ? 1 : 0), 0);
        const score = enemyCoverage * 8 + extraCoverage * 0.15 - approach.length - exit.length * 0.4;
        if (score > bestComboScore) {
          bestComboScore = score;
          bestCombo = { targetX: cx, targetY: cy, approach, exit };
        }
      }
      if (bestCombo) {
        this.path = bestCombo.approach;
        this.escape = true;
        this._combo = {
          firstX: tx, firstY: ty,
          targetX: bestCombo.targetX, targetY: bestCombo.targetY,
          escapePath: bestCombo.exit,
        };
        return { dirs: this.followPath(me), place: true, use: false };
      }
    }

    this.path = escape;
    this.escape = true;

    // 对敌人封路时优先普通泡；只有明确有遥控器且攻击线成立才放遥控泡。
    if (predictedHit && pressure >= 2 && me.inv.remote > 0 && !nearSoft) {
      return { dirs: this.followPath(me), place: false, use: true };
    }
    return { dirs: this.followPath(me), place: true };
  }

  // 踢泡战术：绕到水泡反方向，再把泡踢向敌人的当前/预测路线。
  tryKickAttack(game, me, tx, ty, danger) {
    if (!me.kick || me.mount) return null;
    const enemies = [...game.players.values()].filter(
      (p) => p.id !== this.id && p.alive && !p.trapped,
    );
    if (!enemies.length) return null;
    let best = null;
    let bestScore = -Infinity;
    for (const b of game.bombs.values()) {
      if (b.slide) continue;
      for (const [dx, dy] of DIRS4) {
        const behindX = b.tx - dx;
        const behindY = b.ty - dy;
        if (!this.walkable(game, behindX, behindY) || danger.has(key(behindX, behindY))) continue;
        let laneHit = false;
        let laneDistance = Infinity;
        for (const enemy of enemies) {
          const targets = [[tile(enemy.x), tile(enemy.y)], ...this.predictEnemy(enemy, game)];
          for (const [ex, ey] of targets) {
            const aligned = dx !== 0 ? ey === b.ty && (ex - b.tx) * dx > 0
              : ex === b.tx && (ey - b.ty) * dy > 0;
            if (!aligned) continue;
            const dist = Math.abs(ex - b.tx) + Math.abs(ey - b.ty);
            if (dist < laneDistance) laneDistance = dist;
            // 只把确实朝敌人方向且中间没有障碍的踢泡当作攻击。
            let clear = true;
            for (let n = 1; n < dist; n++) {
              const x = b.tx + dx * n;
              const y = b.ty + dy * n;
              if (game.grid[y]?.[x] !== EMPTY || game.bombAt(x, y)) { clear = false; break; }
            }
            if (clear) laneHit = true;
          }
        }
        if (!laneHit) continue;
        const path = this.bfs(game, tx, ty, (x, y) => x === behindX && y === behindY, { avoid: danger });
        if (!path) continue;
        const score = 12 - path.length - laneDistance * 0.2;
        if (score > bestScore) {
          bestScore = score;
          best = { path, direction: dx > 0 ? 'right' : dx < 0 ? 'left' : dy > 0 ? 'down' : 'up' };
        }
      }
    }
    if (!best) return null;
    if (best.path.length) {
      this.path = best.path;
      this.escape = false;
      return { dirs: this.followPath(me), place: false, use: false };
    }
    // 到位后主动顶向水泡，游戏引擎会执行踢泡。
    return { dirs: [best.direction], place: false, use: false };
  }

  // 推动 X 木箱封堵敌人的预测路线；保留足够长的按压时间让引擎完成推箱动作。
  tryPushBlock(game, me, tx, ty, danger) {
    const enemies = [...game.players.values()].filter(
      (p) => p.id !== this.id && p.alive && !p.trapped,
    );
    if (!enemies.length || me.mount) return null;
    let best = null;
    let bestScore = 2.5;
    for (const [dx, dy] of DIRS4) {
      const cx = tx + dx;
      const cy = ty + dy;
      if (game.grid[cy]?.[cx] !== 4) continue; // CRATE：只推动 X 纹木箱
      const nx = cx + dx;
      const ny = cy + dy;
      if (!this.walkable(game, nx, ny) || danger.has(key(nx, ny))) continue;
      if (game.items.some((it) => it.x === nx && it.y === ny)) continue;
      if ([...game.players.values()].some((p) => p.id !== this.id && p.alive && tile(p.x) === nx && tile(p.y) === ny)) continue;
      let score = 0;
      for (const enemy of enemies) {
        const route = [[tile(enemy.x), tile(enemy.y)], ...this.predictEnemy(enemy, game)];
        for (let i = 0; i < route.length; i++) {
          const [ex, ey] = route[i];
          const d = Math.abs(ex - nx) + Math.abs(ey - ny);
          if (d <= 1) score = Math.max(score, 7 - d + (i === 0 ? 0 : 1));
        }
      }
      if (score > bestScore) {
        bestScore = score;
        best = dx > 0 ? 'right' : dx < 0 ? 'left' : dy > 0 ? 'down' : 'up';
      }
    }
    if (!best) return null;
    const hold = this.thinkTicks(game, 13, 18);
    this._lastDirs = [best];
    this._nextThinkTick = game.tickCount + hold;
    return { dirs: [best], place: false, use: false };
  }

  findObjective(game, me, tx, ty, danger) {
    const enemies = [...game.players.values()].filter(
      (p) => p.id !== this.id && p.alive && !p.trapped,
    );

    // 道具价值：先补关键战力，再考虑主动道具；已处于爆炸覆盖的道具不追。
    const itemValue = (kind) => ({
      gremlin: 12, devil: 11, potion: 10, bubble: 9, shoe: 8,
      kick: 7, pirateTurtle: 7, owl: 6, turtle: 6,
      needle: 6, remote: 5,
    }[kind] ?? 4);
    let bestItem = null;
    let bestItemScore = -Infinity;
    for (const it of game.items) {
      if (danger.has(key(it.x, it.y)) || game.bombAt(it.x, it.y)) continue;
      const path = this.bfs(game, tx, ty, (x, y) => x === it.x && y === it.y, { avoid: danger });
      if (!path || !path.length) continue;
      // 远距离道具仍有价值，但不为低价值道具跨越整个地图。
      const score = itemValue(it.kind) * 2.2 - path.length;
      if (score > bestItemScore) {
        bestItemScore = score;
        bestItem = path;
      }
    }

    // 寻找能把敌人未来走位纳入火焰线的站位，而非只追着敌人当前格直线跑。
    let bestAttack = null;
    let bestAttackScore = -Infinity;
    for (const enemy of enemies) {
      const predicted = this.predictEnemy(enemy, game);
      const targets = [[tile(enemy.x), tile(enemy.y)], ...predicted];
      for (let y = 1; y < ROWS - 1; y++) {
        for (let x = 1; x < COLS - 1; x++) {
          if (!this.walkable(game, x, y) || danger.has(key(x, y))) continue;
          const aligned = targets.some(([ex, ey]) => {
            if (ex === x) {
              const step = Math.sign(ey - y);
              if (!step || Math.abs(ey - y) > me.range) return false;
              for (let cy = y + step; cy !== ey; cy += step) {
                if (game.grid[cy][x] !== EMPTY || game.bombAt(x, cy)) return false;
              }
              return true;
            }
            if (ey === y) {
              const step = Math.sign(ex - x);
              if (!step || Math.abs(ex - x) > me.range) return false;
              for (let cx = x + step; cx !== ex; cx += step) {
                if (game.grid[y][cx] !== EMPTY || game.bombAt(cx, y)) return false;
              }
              return true;
            }
            return false;
          });
          if (!aligned) continue;
          const path = this.bfs(game, tx, ty, (px, py) => px === x && py === y, { avoid: danger });
          if (!path || !path.length) continue;
          const dist = path.length;
          const enemyDist = Math.abs(tile(enemy.x) - x) + Math.abs(tile(enemy.y) - y);
          const score = 16 - dist - enemyDist * 0.25 + (predicted.length ? 1.5 : 0);
          if (score > bestAttackScore) {
            bestAttackScore = score;
            bestAttack = path;
          }
        }
      }
    }

    // 发育优先；敌人进入中近距离后才提高封路站位权重，避免全程盲目追杀。
    const nearestEnemy = enemies.reduce((d, e) =>
      Math.min(d, Math.abs(tile(e.x) - tx) + Math.abs(tile(e.y) - ty)), Infinity);
    const attackWeight = nearestEnemy <= 5 ? 1.15 : 0.82;
    const itemScore = bestItem ? bestItemScore : -Infinity;
    const attackScore = bestAttack ? bestAttackScore * attackWeight : -Infinity;
    if (bestItem && itemScore >= attackScore) return bestItem;
    if (bestAttack) return bestAttack;

    // 找软块开路，但优先选择能靠近敌人活动区域的软块，不在同一堵墙前反复放泡。
    const softPath = this.bfs(game, tx, ty, (x, y) =>
      DIRS4.some(([dx, dy]) => isSoft(game.grid[y + dy]?.[x + dx])),
    { avoid: danger });
    return softPath && softPath.length ? softPath : null;
  }

  randomStep(game, tx, ty, danger) {
    const options = [];
    for (const [dx, dy] of DIRS4) {
      const x = tx + dx;
      const y = ty + dy;
      if (this.walkable(game, x, y) && !danger.has(key(x, y))) options.push([x, y]);
    }
    return options.length ? [options[Math.floor(this.random(game) * options.length)]] : [];
  }

  walkable(game, x, y) {
    if (x < 0 || y < 0 || x >= COLS || y >= ROWS) return false;
    if (game.grid[y][x] !== EMPTY) return false;
    return !game.bombAt(x, y);
  }

  // BFS 最短路；avoid 中的格子不可进入也不可作终点；返回不含起点的路径，找不到返回 null
  bfs(game, sx, sy, isGoal, { avoid = new Set(), blocked = new Set(), maxDepth = 64 } = {}) {
    if (isGoal(sx, sy) && !avoid.has(key(sx, sy))) return [];
    const visited = new Set([key(sx, sy), ...blocked]);
    const queue = [[sx, sy, []]];
    while (queue.length) {
      const [x, y, path] = queue.shift();
      if (path.length >= maxDepth) continue;
      for (const [dx, dy] of DIRS4) {
        const nx = x + dx;
        const ny = y + dy;
        const nk = key(nx, ny);
        if (visited.has(nk) || !this.walkable(game, nx, ny)) continue;
        visited.add(nk);
        const np = [...path, [nx, ny]];
        if (isGoal(nx, ny) && !avoid.has(nk)) return np;
        if (!avoid.has(nk)) queue.push([nx, ny, np]);
      }
    }
    return null;
  }

  // 沿路径下一格输出方向（取像素偏差较大的轴）
  // 路径点必须走到格中心附近才算到达：提前转向会让碰撞盒横跨两列/两行，
  // 在窄通道里被砖块卡住（转角辅助只能纠正 ≤12px 的偏差）。
  // 到达判定 = 距中心 ≤3px，或某一轴的偏差符号翻转（防高速时跨过中心来回振荡）
  followPath(me) {
    while (this.path.length) {
      const [nx, ny] = this.path[0];
      const dx = nx * TILE + TILE / 2 - me.x;
      const dy = ny * TILE + TILE / 2 - me.y;
      const wp = `${nx},${ny}`;
      if (this._wp !== wp) {
        this._wp = wp;
        this._pdx = dx;
        this._pdy = dy;
      }
      const crossed = (dx !== 0 && this._pdx !== 0 && Math.sign(dx) !== Math.sign(this._pdx))
        || (dy !== 0 && this._pdy !== 0 && Math.sign(dy) !== Math.sign(this._pdy));
      if ((Math.abs(dx) <= 3 && Math.abs(dy) <= 3) || crossed) {
        this.path.shift();
        this._wp = null;
        continue;
      }
      this._pdx = dx;
      this._pdy = dy;
      if (Math.abs(dx) >= Math.abs(dy)) return [dx > 0 ? 'right' : 'left'];
      return [dy > 0 ? 'down' : 'up'];
    }
    return [];
  }
}
