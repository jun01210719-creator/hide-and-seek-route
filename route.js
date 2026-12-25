/* 步行路網＋最佳路線（瀏覽器與 Node 共用） */
(function (root) {
  const R = Math.PI / 180, ZONE = 100, AVOID = 8; // 避開範圍（公尺）、範圍內的路當成幾倍長
  const dist = (a, b) => Math.hypot((a[0] - b[0]) * 111195, (a[1] - b[1]) * 111195 * Math.cos(a[0] * R));
  const onSeg = (p, a, b) => { const c = Math.cos(p[0] * R), vx = (b[1] - a[1]) * c, vy = b[0] - a[0], L = vx * vx + vy * vy, t = L ? Math.max(0, Math.min(1, ((p[1] - a[1]) * c * vx + (p[0] - a[0]) * vy) / L)) : 0; return { t, q: [a[0] + t * vy, a[1] + t * (b[1] - a[1])] }; };
  function net(g) {
    const N = []; let y = 0, x = 0; for (let i = 0; i < g.n.length; i += 2) { y += g.n[i]; x += g.n[i + 1]; N.push([y / 1e6, x / 1e6]); }
    const A = N.map(() => []), S = [];
    for (const w of g.w) for (let i = 1; i < w.length; i++) { const a = w[i - 1], b = w[i], d = dist(N[a], N[b]), e = S.length; A[a].push([b, d, e]); A[b].push([a, d, e]); S.push([a, b, d]); }
    const F = new Float32Array(S.length).fill(1);
    const avoid = zs => S.forEach(([a, b], i) => { F[i] = zs.some(z => dist(z, onSeg(z, N[a], N[b]).q) < ZONE) ? AVOID : 1; });
    function snap(p) {
      let best = { off: 1e9 };
      S.forEach(([a, b, d], e) => { const { t, q } = onSeg(p, N[a], N[b]), off = dist(p, q); if (off < best.off) best = { off, a, b, d, t, q, p, e }; });
      return best;
    }
    /* 用加權距離選路（D），另外記實際長度（M） */
    function from(s) {
      const D = new Float64Array(N.length).fill(1e12), M = new Float64Array(N.length), P = new Int32Array(N.length).fill(-1), h = [];
      const push = (d, i) => { let k = h.length; h.push([d, i]); while (k) { const u = (k - 1) >> 1; if (h[u][0] <= h[k][0]) break; [h[u], h[k]] = [h[k], h[u]]; k = u; } };
      const pop = () => { const r = h[0], l = h.pop(); if (h.length) { h[0] = l; let k = 0; for (;;) { let c = 2 * k + 1; if (c >= h.length) break; if (c + 1 < h.length && h[c + 1][0] < h[c][0]) c++; if (h[k][0] <= h[c][0]) break; [h[c], h[k]] = [h[k], h[c]]; k = c; } } return r; };
      const seed = (i, m) => { const d = m * F[s.e]; if (d < D[i]) { D[i] = d; M[i] = m; push(d, i); } }; seed(s.a, s.t * s.d); seed(s.b, (1 - s.t) * s.d);
      while (h.length) { const [d, i] = pop(); if (d > D[i]) continue; for (const [j, w, e] of A[i]) { const c = d + w * F[e]; if (c < D[j]) { D[j] = c; M[j] = M[i] + w; P[j] = i; push(c, j); } } }
      const via = e => {
        const ra = e.t * e.d, rb = (1 - e.t) * e.d, ca = D[e.a] + ra * F[e.e], cb = D[e.b] + rb * F[e.e];
        let r = ca < cb ? [ca, M[e.a] + ra, e.a] : [cb, M[e.b] + rb, e.b];
        if (e.e === s.e) { const m = Math.abs(e.t - s.t) * e.d; if (m * F[e.e] <= r[0]) r = [m * F[e.e], m, -1]; } return r;
      };
      /* 60 公尺內當成可以直接走過去（例如在廣場上） */
      return { to: e => { const r = via(e)[1] + (s.off + e.off) * 1.2, d = dist(s.p, e.p); return d < 60 ? Math.min(r, d * 1.3) : r; },
        path: e => { let i = via(e)[2]; const r = [e.p, e.q]; while (i >= 0) { r.push(N[i]); i = P[i]; } r.push(s.q, s.p); return r.reverse(); } };
    }
    return { snap, from, avoid };
  }
  function world(data, zones = []) {
    const G = net(data.graph), C = []; data.tasks.forEach((t, i) => t.at.forEach(p => C.push({ task: i, p, s: G.snap(p) })));
    const W = { G, C, base: G.snap(data.base.at), data, metro: true, S: (data.metro ? data.metro.stations : []).map(s => G.snap(s.at)) }; avoid(W, zones); return W;
  }
  /* 兩點之間最快的走法：走路，或走到捷運站搭車（要省 2 分鐘以上才搭）。t 分鐘、m 走路公尺 */
  const near = (W, f) => (f.st ??= W.S.map(s => f.to(s)));
  function hop(W, f, g, m, speed) {
    const walk = m / speed; let r = { t: walk, m }; if (!W.metro || !W.S.length) return r;
    const a = near(W, f), b = near(W, g), { enter, hop, stations: s } = W.data.metro;
    for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) if (s[i].n !== s[j].n) { const t = (a[i] + b[j]) / speed + enter + hop * Math.abs(s[i].n - s[j].n); if (t + 2 < walk && t < r.t) r = { t, m: a[i] + b[j], i, j, walk1: a[i], walk2: b[j] }; }
    return r;
  }
  const track = (W, f, g, s, h) => h.i == null ? f.path(s) : [...f.path(W.S[h.i]), ...g.path(W.S[h.j]).reverse()];
  const ride = (W, h) => h.i == null ? null : { from: W.data.metro.stations[h.i], to: W.data.metro.stations[h.j], walk1: h.walk1, walk2: h.walk2 };
  /* 獵人改變時重算所有點之間的走法 */
  function avoid(W, zones) {
    const { G, C, base } = W; G.avoid(zones); W.baseF = G.from(base);
    C.forEach(c => { c.f = G.from(c.s); c.home = c.f.to(base); c.bad = zones.some(z => dist(z, c.p) < ZONE); }); C.forEach(c => { c.d = C.map(e => c.f.to(e.s)); });
  }
  /* 在 mins 分鐘內回到集合點：先排進最多「一定要做」，再求總分最高，同分取最省時間。
     o.out 不排的任務、o.must 一定要做、o.first 第一站、o.spent {id: 這站已經花掉的分鐘} */
  /* 沒有定點的任務（at 是空的）不用走路，用背包問題塞進剩下的時間，結果放 free。
     有 hand 的任務不自動排，選了「先做」或「一定要做」才排。 */
  function solve(W, pos, mins, speed, o = {}, width = 1200) {
    const { G, C, base, data } = W, T = data.tasks, out = o.out || new Set(), must = o.must || new Set(), f = G.from(G.snap(pos)), home = hop(W, f, W.baseF, f.to(base), speed).t, bit = T.map((_, i) => 2 ** i);
    const has = (m, i) => Math.floor(m / bit[i]) % 2 === 1, start = C.map(c => hop(W, f, c.f, f.to(c.s), speed).t), back = C.map(c => hop(W, c.f, W.baseF, c.home, speed).t), way = C.map(c => C.map((e, j) => hop(W, c.f, e.f, c.d[j], speed).t)), need = T.map(t => took(t, o.spent)), pts = T.map(t => t.pts + (must.has(t.id) ? 1e5 : 0));
    const ok = C.map(c => { const id = T[c.task].id; return !out.has(id) && (!T[c.task].hand || must.has(id) || o.first === id) && (!c.bad || must.has(id) || o.first === id); });
    const loose = T.map((t, i) => i).filter(i => !T[i].at.length && !out.has(T[i].id) && (!T[i].hand || must.has(T[i].id) || o.first === T[i].id));
    let sets = [{ t: 0, p: 0, ids: [] }]; // 不用走路的任務：每種花費時間能拿到的最高分
    for (const i of loose) { const all = sets.concat(sets.map(s => ({ t: s.t + need[i], p: s.p + pts[i] + (o.first === T[i].id ? 1e7 : 0), ids: [...s.ids, T[i].id] }))).sort((a, b) => a.t - b.t || b.p - a.p); sets = []; let top = -1; for (const s of all) if (s.p > top) { sets.push(s); top = s.p; } }
    const fill = m => { let a = 0, b = sets.length - 1; while (a < b) { const c = (a + b + 1) >> 1; if (sets[c].t <= m) a = c; else b = c - 1; } return sets[a]; };
    const run = first => {
      const s0 = fill(mins - home); let best = { p: s0.p, end: home + s0.t, st: null, free: s0.ids }, layer = [{ m: 0, c: -1, t: 0, p: 0, prev: null }];
      while (layer.length) {
        const next = new Map();
        for (const x of layer) for (let j = 0; j < C.length; j++) {
          const i = C[j].task; if (!ok[j] || has(x.m, i) || (first && x.c < 0 && T[i].id !== first)) continue;
          const t = x.t + (x.c < 0 ? start[j] : way[x.c][j]) + need[i], e = t + back[j]; if (e > mins) continue;
          const m = x.m + bit[i], key = m * 256 + j, q = next.get(key); if (q && q.t <= t) continue;
          const y = { m, c: j, t, p: x.p + pts[i], prev: x }; next.set(key, y);
          const s = fill(mins - e), p = y.p + s.p, z = e + s.t; if (p > best.p || (p === best.p && z < best.end)) best = { p, end: z, st: y, free: s.ids };
        }
        layer = [...next.values()]; if (layer.length > width) layer = layer.sort((a, b) => (b.p - 15 * b.t) - (a.p - 15 * a.t)).slice(0, width);
      }
      const seq = []; for (let x = best.st; x && x.c >= 0; x = x.prev) seq.unshift(x.c); return { seq, free: best.free };
    };
    const walk = o.first && T.some(t => t.id === o.first && t.at.length); let { seq, free } = run(walk ? o.first : null), firstFail = false;
    if (o.first && !(walk ? seq.length : free.includes(o.first))) { firstFail = true; if (walk) ({ seq, free } = run(null)); }
    const inn = new Set([...seq.map(j => T[C[j].task].id), ...free]);
    return { seq, free, late: home > mins, firstFail, missed: T.filter(t => must.has(t.id) && !out.has(t.id) && !inn.has(t.id)).map(t => t.id) };
  }
  const took = (t, spent) => Math.max(1, t.mins - ((spent && spent[t.id]) || 0));
  /* 依固定順序算每一站抵達時間（分鐘）與路徑 */
  function follow(W, pos, seq, speed, spent, free = [], meal) { const { G, C, base, data } = W; // meal {id, at}：幾分鐘後要停下來做這個（例如吃飯），之後的站都往後延
    const cost = i => took(data.tasks.find(t => t.id === i), spent), stop = meal && free.includes(meal.id) ? cost(meal.id) : 0; // free 的時間平均攤在後面各站之間
    let f = G.from(G.snap(pos)), t = 0; const homeNow = f.to(base), stops = [];
    for (const j of seq) { const c = C[j], h = hop(W, f, c.f, f.to(c.s), speed), task = data.tasks[c.task]; t += h.t; stops.push({ task, at: c.p, meters: h.m, mins: h.t, ride: ride(W, h), arrive: t, path: track(W, f, c.f, c.s, h) }); t += took(task, spent); f = c.f; }
    const extra = free.reduce((s, i) => s + cost(i), 0); stops.forEach((s, k) => { s.arrive += (extra - stop) * k / stops.length; if (stop && s.arrive >= meal.at) s.arrive += stop; });
    const h = hop(W, f, W.baseF, f.to(base), speed); return { stops, homeNow, homeMeters: h.m, homeRide: ride(W, h), end: t + extra + h.t, homePath: track(W, f, W.baseF, base, h) };
  }
  root.Route = { world, avoid, solve, follow, dist, ZONE };
})(globalThis);
