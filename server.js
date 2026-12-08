const http = require('http');
const fs = require('fs');
const path = require('path');
const { WebSocketServer } = require('ws');

const proto = location.protocol === 'https:' ? 'wss://' : 'ws://';
const ws = new WebSocket(proto + location.host);
const MIME = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css' };

const server = http.createServer((req, res) => {
  let file = req.url === '/' ? '/index.html' : req.url.split('?')[0];
  const full = path.join(__dirname, 'public', path.normalize(file));
  if (!full.startsWith(path.join(__dirname, 'public'))) { res.writeHead(403); return res.end(); }
  fs.readFile(full, (err, data) => {
    if (err) { res.writeHead(404); return res.end('Introuvable'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(full)] || 'text/plain' });
    res.end(data);
  });
});

// ---------- Constantes de jeu ----------
const LIM = 29;
const WIN_SCORE = 7;
const BUY_TIME = 12;
const ROUND_TIME = 100;
const END_TIME = 5;
const WEAPONS = {
  pistol:  { name: 'Pistolet',        dmg: 25, rate: 300, mag: 12, reload: 1200, cost: 0,    pellets: 1, spread: 0.004 },
  rifle:   { name: "Fusil d'assaut",  dmg: 22, rate: 110, mag: 30, reload: 1800, cost: 2900, pellets: 1, spread: 0.012 },
  sniper:  { name: 'Sniper',          dmg: 95, rate: 1200, mag: 5, reload: 2500, cost: 4700, pellets: 1, spread: 0.0 },
};
const SHIELD_COST = 1000;
const ABILITY_CD = { dash: 8, wall: 15, flash: 12 };

// Obstacles (boites alignées sur les axes) : [x, z, largeur, profondeur]
const OBSTACLES = [
  [0, 0, 6, 6], [-12, -10, 4, 4], [12, 10, 4, 4], [-12, 10, 4, 4], [12, -10, 4, 4],
  [0, -18, 8, 2], [0, 18, 8, 2], [-22, 0, 2, 8], [22, 0, 2, 8],
  [-6, 8, 3, 3], [6, -8, 3, 3], [-6, -8, 3, 3], [6, 8, 3, 3],
];
const OBS_H = 3.5;

const wss = new WebSocketServer({ server });
const players = new Map();
let nextId = 1;
let nextWallId = 1;
let walls = []; // murs d'énergie temporaires

const game = {
  phase: 'lobby', // lobby | buy | live | end
  timer: 0,
  score: [0, 0],
  round: 0,
  winner: null,
};

function send(p, msg) { if (p.ws.readyState === 1) p.ws.send(JSON.stringify(msg)); }
function broadcast(msg, exceptId) {
  const data = JSON.stringify(msg);
  for (const [id, p] of players) if (id !== exceptId && p.ws.readyState === 1) p.ws.send(data);
}

function publicPlayer(p) {
  return { id: p.id, name: p.name, team: p.team, x: p.x, y: p.y, z: p.z, ry: p.ry,
           hp: p.hp, shield: p.shield, alive: p.alive, kills: p.kills, deaths: p.deaths };
}

function spawnPoint(team, i) {
  const x = team === 0 ? -26 : 26;
  const z = -12 + (i % 5) * 6;
  return { x, y: 1.6, z };
}

function teamCounts() {
  const c = [0, 0];
  for (const p of players.values()) c[p.team]++;
  return c;
}

// ---------- Collisions ----------
function insideObstacle(x, z, r) {
  for (const [ox, oz, w, d] of OBSTACLES) {
    if (Math.abs(x - ox) < w / 2 + r && Math.abs(z - oz) < d / 2 + r) return true;
  }
  return false;
}

// Rayon contre une boite (slab method) : renvoie la distance ou null
function rayBox(o, d, minx, maxx, miny, maxy, minz, maxz) {
  let tmin = 0, tmax = 1e9;
  const O = [o.x, o.y, o.z], D = [d.x, d.y, d.z];
  const mn = [minx, miny, minz], mx = [maxx, maxy, maxz];
  for (let i = 0; i < 3; i++) {
    if (Math.abs(D[i]) < 1e-8) {
      if (O[i] < mn[i] || O[i] > mx[i]) return null;
    } else {
      let t1 = (mn[i] - O[i]) / D[i], t2 = (mx[i] - O[i]) / D[i];
      if (t1 > t2) [t1, t2] = [t2, t1];
      tmin = Math.max(tmin, t1); tmax = Math.min(tmax, t2);
      if (tmin > tmax) return null;
    }
  }
  return tmin;
}

function wallDistance(o, d) {
  let best = 1e9;
  for (const [ox, oz, w, dd] of OBSTACLES) {
    const t = rayBox(o, d, ox - w / 2, ox + w / 2, 0, OBS_H, oz - dd / 2, oz + dd / 2);
    if (t !== null && t < best) best = t;
  }
  // murs de l'arène
  for (const b of [[-30, -29.9, -30, 30], [29.9, 30, -30, 30], [-30, 30, -30, -29.9], [-30, 30, 29.9, 30]]) {
    const t = rayBox(o, d, b[0], b[1], 0, 6, b[2], b[3]);
    if (t !== null && t < best) best = t;
  }
  // murs d'énergie
  for (const w of walls) {
    const t = rayBox(o, d, w.x - w.hw, w.x + w.hw, 0, 3, w.z - w.hd, w.z + w.hd);
    if (t !== null && t < best) best = t;
  }
  return best;
}

// ---------- Cycle de manches ----------
function resetPlayerForRound(p, i) {
  const sp = spawnPoint(p.team, i);
  Object.assign(p, sp, { hp: 100, alive: true, shield: p.shieldBought ? 50 : 0 });
  p.shieldBought = false;
  p.ammo = WEAPONS[p.weapon].mag;
  p.reloadingUntil = 0;
  p.cd = { dash: 0, wall: 0, flash: 0 };
  p.flashedUntil = 0;
}

function startBuy() {
  game.phase = 'buy';
  game.timer = BUY_TIME;
  game.round++;
  walls = [];
  const idx = [0, 0];
  for (const p of players.values()) resetPlayerForRound(p, idx[p.team]++);
  broadcastFull();
  broadcast({ type: 'phase', phase: 'buy', timer: game.timer, round: game.round, score: game.score });
}

function startLive() {
  game.phase = 'live';
  game.timer = ROUND_TIME;
  broadcast({ type: 'phase', phase: 'live', timer: game.timer, round: game.round, score: game.score });
}

function endRound(winnerTeam, reason) {
  if (game.phase !== 'live') return;
  game.phase = 'end';
  game.timer = END_TIME;
  if (winnerTeam !== null) game.score[winnerTeam]++;
  for (const p of players.values()) {
    p.credits += (winnerTeam === null) ? 1900 : (p.team === winnerTeam ? 3000 : 1900);
  }
  const over = game.score[0] >= WIN_SCORE || game.score[1] >= WIN_SCORE;
  broadcast({ type: 'roundEnd', winner: winnerTeam, reason, score: game.score, over });
  if (over) {
    game.winner = game.score[0] >= WIN_SCORE ? 0 : 1;
    game.timer = 10;
  }
}

function resetMatch() {
  game.score = [0, 0]; game.round = 0; game.winner = null;
  for (const p of players.values()) {
    p.credits = 800; p.weapon = 'pistol'; p.kills = 0; p.deaths = 0; p.shieldBought = false;
  }
}

function checkRoundWin() {
  if (game.phase !== 'live') return;
  const alive = [0, 0];
  for (const p of players.values()) if (p.alive) alive[p.team]++;
  const total = teamCounts();
  if (alive[0] === 0 && total[0] > 0) endRound(1, 'Équipe éliminée');
  else if (alive[1] === 0 && total[1] > 0) endRound(0, 'Équipe éliminée');
}

function broadcastFull() {
  for (const p of players.values()) {
    send(p, { type: 'full', you: p.id, players: [...players.values()].map(publicPlayer),
              credits: p.credits, weapon: p.weapon, ammo: p.ammo, mag: WEAPONS[p.weapon].mag });
  }
}

function canStart() {
  const c = teamCounts();
  return c[0] >= 1 && c[1] >= 1;
}

// Boucle de jeu : 1 tick par seconde pour les phases
setInterval(() => {
  if (game.phase === 'lobby') {
    if (canStart()) { resetMatch(); startBuy(); }
    return;
  }
  if (!canStart()) {
    game.phase = 'lobby'; walls = [];
    broadcast({ type: 'phase', phase: 'lobby', timer: 0, round: 0, score: [0, 0] });
    return;
  }
  game.timer--;
  if (game.phase === 'buy' && game.timer <= 0) startLive();
  else if (game.phase === 'live') {
    if (game.timer <= 0) endRound(null, 'Temps écoulé');
    else checkRoundWin();
  } else if (game.phase === 'end' && game.timer <= 0) {
    if (game.winner !== null) { resetMatch(); }
    startBuy();
  }
  broadcast({ type: 'tick', timer: game.timer });
}, 1000);

// Nettoyage des murs d'énergie expirés
setInterval(() => {
  const now = Date.now();
  const before = walls.length;
  walls = walls.filter(w => w.until > now);
  if (walls.length !== before) broadcast({ type: 'walls', walls: walls.map(w => ({ id: w.id, x: w.x, z: w.z, hw: w.hw, hd: w.hd })) });
}, 250);

// ---------- Connexions ----------
wss.on('connection', (ws) => {
  const id = nextId++;
  const c = teamCounts();
  const team = c[0] <= c[1] ? 0 : 1;
  const sp = spawnPoint(team, c[team]);
  const player = {
    id, ws, name: 'Joueur' + id, team, ...sp, ry: 0, hp: 100, shield: 0, alive: game.phase === 'lobby' || game.phase === 'buy',
    credits: 800, weapon: 'pistol', ammo: WEAPONS.pistol.mag, reloadingUntil: 0, lastShot: 0,
    kills: 0, deaths: 0, shieldBought: false, cd: { dash: 0, wall: 0, flash: 0 }, flashedUntil: 0,
  };
  players.set(id, player);
  send(player, { type: 'init', id, team, obstacles: OBSTACLES, obsH: OBS_H, weapons: WEAPONS, abilityCd: ABILITY_CD,
                 winScore: WIN_SCORE, phase: game.phase, timer: game.timer, round: game.round, score: game.score });
  broadcastFull();
  broadcast({ type: 'join', player: publicPlayer(player) }, id);

  ws.on('message', (raw) => {
    let m;
    try { m = JSON.parse(raw); } catch { return; }
    const now = Date.now();

    if (m.type === 'name') {
      player.name = String(m.name || '').replace(/[^\w \-éèàùçêîôûÉ]/g, '').slice(0, 14) || player.name;
      broadcast({ type: 'rename', id, name: player.name });
    }

    if (m.type === 'move' && player.alive && game.phase !== 'end') {
      if (game.phase === 'buy') return; // figés pendant l'achat
      let nx = Math.max(-LIM, Math.min(LIM, +m.x || 0));
      let nz = Math.max(-LIM, Math.min(LIM, +m.z || 0));
      // anti-téléportation : max ~ 14 unités par seconde (le dash est géré à part)
      const dist = Math.hypot(nx - player.x, nz - player.z);
      if (dist > 3 && now > (player.dashUntil || 0)) { nx = player.x; nz = player.z; }
      if (!insideObstacle(nx, nz, 0.4)) { player.x = nx; player.z = nz; }
      player.y = 1.6;
      player.ry = +m.ry || 0;
    }

    if (m.type === 'buy' && game.phase === 'buy') {
      if (m.item === 'shield') {
        if (player.credits >= SHIELD_COST && !player.shieldBought) { player.credits -= SHIELD_COST; player.shieldBought = true; }
      } else if (WEAPONS[m.item] && m.item !== 'pistol') {
        if (player.credits >= WEAPONS[m.item].cost) { player.credits -= WEAPONS[m.item].cost; player.weapon = m.item; player.ammo = WEAPONS[m.item].mag; }
      }
      send(player, { type: 'bought', credits: player.credits, weapon: player.weapon, ammo: player.ammo, mag: WEAPONS[player.weapon].mag, shield: player.shieldBought });
    }

    if (m.type === 'reload' && player.alive && game.phase === 'live') {
      const w = WEAPONS[player.weapon];
      if (player.ammo < w.mag && now > player.reloadingUntil) {
        player.reloadingUntil = now + w.reload;
        setTimeout(() => { if (player.alive) { player.ammo = w.mag; send(player, { type: 'ammo', ammo: player.ammo, mag: w.mag }); } }, w.reload);
        send(player, { type: 'reloading', ms: w.reload });
      }
    }

    if (m.type === 'shoot' && player.alive && game.phase === 'live') {
      const w = WEAPONS[player.weapon];
      if (now - player.lastShot < w.rate || now < player.reloadingUntil || now < player.flashedUntil - 2000 && false) return;
      if (player.ammo <= 0) return;
      player.lastShot = now;
      player.ammo--;
      send(player, { type: 'ammo', ammo: player.ammo, mag: w.mag });
      const dir = m.dir || {};
      let len = Math.hypot(dir.x, dir.y, dir.z) || 1;
      let d = { x: dir.x / len, y: dir.y / len, z: dir.z / len };
      d = { x: d.x + (Math.random() - 0.5) * w.spread, y: d.y + (Math.random() - 0.5) * w.spread, z: d.z + (Math.random() - 0.5) * w.spread };
      len = Math.hypot(d.x, d.y, d.z); d = { x: d.x / len, y: d.y / len, z: d.z / len };
      const o = { x: player.x, y: player.y, z: player.z };
      const wallT = wallDistance(o, d);
      let best = null, bestT = Math.min(100, wallT), head = false;
      for (const t of players.values()) {
        if (t.id === id || !t.alive || t.team === player.team) continue;
        // corps (capsule approchée par 2 sphères : corps et tête)
        for (const part of [{ y: t.y - 0.9, r: 0.55, h: false }, { y: t.y - 0.1, r: 0.3, h: true }]) {
          const cx = t.x - o.x, cy = part.y - o.y, cz = t.z - o.z;
          const proj = cx * d.x + cy * d.y + cz * d.z;
          if (proj < 0 || proj > bestT) continue;
          const px = o.x + d.x * proj - t.x, py = o.y + d.y * proj - part.y, pz = o.z + d.z * proj - t.z;
          if (Math.hypot(px, py, pz) < part.r) { best = t; bestT = proj; head = part.h; }
        }
      }
      broadcast({ type: 'shot', id, o, d, len: Math.min(bestT, 100) });
      if (best) {
        let dmg = w.dmg * (head ? 2 : 1);
        if (best.shield > 0) { const ab = Math.min(best.shield, dmg * 0.5); best.shield -= ab; dmg -= ab; }
        best.hp -= dmg;
        if (best.hp <= 0) {
          best.alive = false; best.hp = 0; best.deaths++; player.kills++; player.credits += 200;
          broadcast({ type: 'kill', killer: id, victim: best.id, head, killerName: player.name, victimName: best.name });
          checkRoundWin();
        } else {
          send(best, { type: 'hit', hp: Math.round(best.hp), shield: Math.round(best.shield) });
        }
        send(player, { type: 'hitmark', head });
      }
    }

    if (m.type === 'ability' && player.alive && game.phase === 'live') {
      const a = m.name;
      if (!ABILITY_CD[a]) return;
      if (player.cd[a] > now) return;
      const dir = m.dir || { x: 0, y: 0, z: -1 };
      const hl = Math.hypot(dir.x, dir.z) || 1;
      const h = { x: dir.x / hl, z: dir.z / hl };
      if (a === 'dash') {
        let nx = player.x, nz = player.z;
        for (let s = 0; s < 12; s++) {
          const tx = nx + h.x * 0.75, tz = nz + h.z * 0.75;
          if (Math.abs(tx) > LIM || Math.abs(tz) > LIM || insideObstacle(tx, tz, 0.4)) break;
          nx = tx; nz = tz;
        }
        player.x = nx; player.z = nz; player.dashUntil = now + 500;
        send(player, { type: 'teleport', x: nx, z: nz });
      } else if (a === 'wall') {
        const wx = player.x + h.x * 3, wz = player.z + h.z * 3;
        const horizontal = Math.abs(h.x) < Math.abs(h.z); // mur perpendiculaire à la direction
        const wall = { id: nextWallId++, x: wx, z: wz, hw: horizontal ? 2.5 : 0.25, hd: horizontal ? 0.25 : 2.5, until: now + 6000 };
        walls.push(wall);
        broadcast({ type: 'walls', walls: walls.map(w => ({ id: w.id, x: w.x, z: w.z, hw: w.hw, hd: w.hd })) });
      } else if (a === 'flash') {
        const fx = player.x + h.x * 8, fz = player.z + h.z * 8;
        broadcast({ type: 'flashFx', x: fx, z: fz });
        setTimeout(() => {
          for (const t of players.values()) {
            if (!t.alive) continue;
            if (Math.hypot(t.x - fx, t.z - fz) < 12) {
              t.flashedUntil = Date.now() + 2500;
              send(t, { type: 'flashed', ms: 2500 });
            }
          }
        }, 900);
      }
      player.cd[a] = now + ABILITY_CD[a] * 1000;
      send(player, { type: 'cd', name: a, ms: ABILITY_CD[a] * 1000 });
    }
  });

  ws.on('close', () => {
    players.delete(id);
    broadcast({ type: 'leave', id });
    if (game.phase === 'live') checkRoundWin();
  });
});

setInterval(() => {
  const state = [...players.values()].map(p => ({ id: p.id, x: p.x, y: p.y, z: p.z, ry: p.ry, alive: p.alive }));
  broadcast({ type: 'state', players: state });
}, 50);

server.listen(PORT, () => console.log('NEON BREACH sur http://localhost:' + PORT));