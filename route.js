/* 步行路網＋最佳路線（瀏覽器與 Node 共用） */
(function (root) {
  const R = Math.PI / 180, dist = (a, b) => Math.hypot((a[0] - b[0]) * 111195, (a[1] - b[1]) * 111195 * Math.cos(a[0] * R));
  function net(g) {
    const N = []; let y = 0, x = 0; for (let i = 0; i < g.n.length; i += 2) { y += g.n[i]; x += g.n[i + 1]; N.push([y / 1e6, x / 1e6]); }
    const A = N.map(() => []), S = [];
    for (const w of g.w) for (let i = 1; i < w.length; i++) { const a = w[i - 1], b = w[i], d = dist(N[a], N[b]); A[a].push([b, d]); A[b].push([a, d]); S.push([a, b, d]); }
    function snap(p) {
      let best = { off: 1e9 }; const c = Math.cos(p[0] * R);
      for (const [a, b, d] of S) {
        const A0 = N[a], B = N[b], vx = (B[1] - A0[1]) * c, vy = B[0] - A0[0], L = vx * vx + vy * vy;
        const t = L ? Math.max(0, Math.min(1, ((p[1] - A0[1]) * c * vx + (p[0] - A0[0]) * vy) / L)) : 0;
        const q = [A0[0] + t * vy, A0[1] + t * (B[1] - A0[1])], off = dist(p, q);
        if (off < best.off) best = { off, a, b, d, t, q, p };
      }
      return best;
    }
    function from(s) {
      const D = new Float64Array(N.length).fill(1e9), P = new Int32Array(N.length).fill(-1), h = [];
      const push = (d, i) => { let k = h.length; h.push([d, i]); while (k) { const u = (k - 1) >> 1; if (h[u][0] <= h[k][0]) break; [h[u], h[k]] = [h[k], h[u]]; k = u; } };
      const pop = () => { const r = h[0], l = h.pop(); if (h.length) { h[0] = l; let k = 0; for (;;) { let c = 2 * k + 1; if (c >= h.length) break; if (c + 1 < h.length && h[c + 1][0] < h[c][0]) c++; if (h[k][0] <= h[c][0]) break; [h[c], h[k]] = [h[k], h[c]]; k = c; } } return r; };
      const seed = (i, d) => { if (d < D[i]) { D[i] = d; push(d, i); } }; seed(s.a, s.t * s.d); seed(s.b, (1 - s.t) * s.d);
      while (h.length) { const [d, i] = pop(); if (d > D[i]) continue; for (const [j, w] of A[i]) if (d + w < D[j]) { D[j] = d + w; P[j] = i; push(d + w, j); } }
      const via = e => { const x1 = D[e.a] + e.t * e.d, x2 = D[e.b] + (1 - e.t) * e.d; let r = x1 < x2 ? [x1, e.a] : [x2, e.b]; if (e.a === s.a && e.b === s.b && Math.abs(e.t - s.t) * e.d <= r[0]) r = [Math.abs(e.t - s.t) * e.d, -1]; return r; };
      return { to: e => via(e)[0] + (s.off + e.off) * 1.2,
        path: e => { let i = via(e)[1]; const r = [e.p, e.q]; while (i >= 0) { r.push(N[i]); i = P[i]; } r.push(s.q, s.p); return r.reverse(); } };
    }
    return { snap, from };
  }
  function world(data) {
    const G = net(data.graph), C = []; data.tasks.forEach((t, i) => t.at.forEach(p => C.push({ task: i, p, s: G.snap(p) })));
    const base = G.snap(data.base.at); C.forEach(c => { c.f = G.from(c.s); c.home = c.f.to(base); }); C.forEach(c => { c.d = C.map(e => c.f.to(e.s)); });
    return { G, C, base, data };
  }
  /* 在 mins 分鐘內回到基地、總分最高（同分取最省時間）。width 夠大時等於完整搜尋。 */
  function solve(W, pos, mins, speed, out, width = 4000) {
    const { G, C, base, data } = W, T = data.tasks, s = G.snap(pos), f = G.from(s), home = f.to(base) / speed, bit = T.map((_, i) => 2 ** i);
    const has = (m, i) => Math.floor(m / bit[i]) % 2 === 1, start = C.map(c => f.to(c.s) / speed);
    let best = { pts: 0, end: home, st: null }, layer = [{ m: 0, c: -1, t: 0, p: 0, prev: null }];
    while (layer.length) {
      const next = new Map();
      for (const x of layer) for (let j = 0; j < C.length; j++) {
        const i = C[j].task; if (out.has(T[i].id) || has(x.m, i)) continue;
        const t = x.t + (x.c < 0 ? start[j] : x.st.d[j] / speed) + T[i].mins; if (t + C[j].home / speed > mins) continue;
        const m = x.m + bit[i], key = m * 256 + j, o = next.get(key); if (o && o.t <= t) continue;
        const y = { m, c: j, st: C[j], t, p: x.p + T[i].pts, prev: x }; next.set(key, y);
        const e = t + C[j].home / speed; if (y.p > best.pts || (y.p === best.pts && e < best.end)) best = { pts: y.p, end: e, st: y };
      }
      layer = [...next.values()]; if (layer.length > width) layer = layer.sort((a, b) => (b.p - 15 * b.t) - (a.p - 15 * a.t)).slice(0, width);
    }
    const seq = []; for (let x = best.st; x && x.c >= 0; x = x.prev) seq.unshift(x.c);
    return { seq, late: home > mins };
  }
  /* 依固定順序算每一站抵達時間（分鐘）與路徑 */
  function follow(W, pos, seq, speed) {
    const { G, C, base, data } = W; let f = G.from(G.snap(pos)), t = 0; const stops = [];
    for (const j of seq) { const c = C[j], m = f.to(c.s), task = data.tasks[c.task]; t += m / speed; stops.push({ task, at: c.p, meters: m, arrive: t, path: f.path(c.s) }); t += task.mins; f = c.f; }
    const m = f.to(base); return { stops, homeMeters: m, end: t + m / speed, homePath: f.path(base) };
  }
  root.Route = { world, solve, follow, dist };
})(globalThis);
