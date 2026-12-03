import { readdirSync as R, readFileSync as F, writeFileSync as W, mkdirSync as M } from 'node:fs';

// line solver: forced cells into o; false on contradiction. Scratch lives on `this`.
function SL(c, k, n, o) {
  const { Fw, Bw, pe, pf, ce, fm } = this;
  for (let i = 1; i <= n; i++) { pe[i] = pe[i - 1] + (c[i - 1] === 2 ? 1 : 0); pf[i] = pf[i - 1] + (c[i - 1] === 1 ? 1 : 0); }
  const w1 = n + 1, w2 = n + 2, K = k.length;
  Fw[0] = 1;
  for (let i = 1; i <= n; i++) Fw[i] = pf[i] ? 0 : 1;
  for (let j = 1; j <= K; j++) {
    const b = k[j - 1], o1 = j * w1, o0 = o1 - w1;
    Fw[o1] = 0;
    for (let i = 1; i <= n; i++) {
      let q = c[i - 1] === 1 ? 0 : Fw[o1 + i - 1];
      if (!q) {
        const s = i - b;
        if (s >= 0 && pe[i] === pe[s]) q = j === 1 ? (s ? (Fw[s] && c[s - 1] !== 1 ? 1 : 0) : 1) : s && c[s - 1] !== 1 ? Fw[o0 + s - 1] : 0;
      }
      Fw[o1 + i] = q;
    }
  }
  if (!Fw[K * w1 + n]) return false;
  Bw[K * w2 + n] = 1;
  for (let i = n - 1; i >= 0; i--) Bw[K * w2 + i] = c[i] === 1 ? 0 : Bw[K * w2 + i + 1];
  for (let j = K - 1; j >= 0; j--) {
    const b = k[j], o1 = j * w2, o2 = o1 + w2;
    Bw[o1 + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let q = c[i] === 1 ? 0 : Bw[o1 + i + 1];
      if (!q) {
        const e = i + b;
        if (e <= n && pe[e] === pe[i]) q = j === K - 1 ? (e === n ? 1 : Bw[K * w2 + e] && c[e] !== 1 ? 1 : 0) : e < n && c[e] !== 1 ? Bw[o2 + e + 1] : 0;
      }
      Bw[o1 + i] = q;
    }
  }
  for (let i = 0; i < n; i++) { ce[i] = 0; fm[i] = 0; }
  fm[n] = 0;
  for (let i = 0; i < n; i++) if (!c[i]) for (let j = 0; j <= K; j++) if (Fw[j * w1 + i] && Bw[j * w2 + i + 1]) { ce[i] = 1; break; }
  for (let j = 0; j < K; j++) {
    const b = k[j];
    for (let s = 0; s + b <= n; s++) {
      if (pe[s + b] !== pe[s]) continue;
      let a = j === 0 ? (s ? (Fw[s] && c[s - 1] !== 1 ? 1 : 0) : 1) : s && c[s - 1] !== 1 ? Fw[j * w1 + s - 1] : 0;
      if (!a) continue;
      const e = s + b;
      a = j === K - 1 ? (e === n ? 1 : Bw[K * w2 + e] && c[e] !== 1 ? 1 : 0) : e < n && c[e] !== 1 ? Bw[(j + 1) * w2 + e + 1] : 0;
      if (!a) continue;
      fm[s]++; fm[e]--;
    }
  }
  let a = 0;
  for (let i = 0; i < n; i++) {
    a += fm[i];
    if (c[i]) { o[i] = c[i]; continue; }
    const f = a > 0 ? 1 : 0, e = ce[i];
    if (!f && !e) return false;
    o[i] = f && e ? 0 : f ? 1 : 2;
  }
  return true;
}

let TRIALS = 0, CAP = 0;

// Solve one puzzle; returns a valid full grid or null.
function SOLVE(w, h, rw, cn) {
  const mx = Math.max(w, h), N = w * h;
  const st = {
    Fw: new Uint8Array(4096), Bw: new Uint8Array(4096),
    pe: new Int32Array(mx + 2), pf: new Int32Array(mx + 2),
    ce: new Uint8Array(mx + 2), fm: new Int32Array(mx + 2),
  };
  const sl = SL.bind(st);
  const buf = new Int8Array(mx + 2), out = new Int8Array(mx + 2);
  const rq = new Int32Array(h + 8), cq = new Int32Array(w + 8);
  const rin = new Uint8Array(h), cin = new Uint8Array(w);
  const prop = (g, seeds) => {
    TRIALS++;
    rin.fill(0); cin.fill(0);
    let rn = 0, qn = 0;
    for (const s of seeds) {
      const y = (s / w) | 0, x = s % w;
      if (!rin[y]) { rin[y] = 1; rq[rn++] = y; }
      if (!cin[x]) { cin[x] = 1; cq[qn++] = x; }
    }
    while (rn || qn) {
      while (rn) {
        const y = rq[--rn]; rin[y] = 0;
        for (let x = 0; x < w; x++) buf[x] = g[y * w + x];
        if (!sl(buf, rw[y], w, out)) return false;
        for (let x = 0; x < w; x++) { const v = out[x]; if (v && v !== buf[x]) { g[y * w + x] = v; if (!cin[x]) { cin[x] = 1; cq[qn++] = x; } } }
      }
      while (qn) {
        const x = cq[--qn]; cin[x] = 0;
        for (let y = 0; y < h; y++) buf[y] = g[y * w + x];
        if (!sl(buf, cn[x], h, out)) return false;
        for (let y = 0; y < h; y++) { const v = out[y]; if (v && v !== buf[y]) { g[y * w + x] = v; if (!rin[y]) { rin[y] = 1; rq[rn++] = y; } } }
      }
    }
    return true;
  };
  // check the grid satisfies every clue (called only on a full grid)
  const valid = (g) => {
    for (let y = 0; y < h; y++) {
      const line = g.subarray(y * w, y * w + w), k = rw[y];
      let j = 0, run = 0;
      for (let x = 0; x < w; x++) { if (line[x] === 1) run++; else if (run) { if (k[j++] !== run) return false; run = 0; } }
      if (run && k[j++] !== run) return false;
      if (j !== k.length) return false;
    }
    for (let x = 0; x < w; x++) {
      const k = cn[x];
      let j = 0, run = 0;
      for (let y = 0; y < h; y++) { if (g[y * w + x] === 1) run++; else if (run) { if (k[j++] !== run) return false; run = 0; } }
      if (run && k[j++] !== run) return false;
      if (j !== k.length) return false;
    }
    return true;
  };
  const full = (g) => { for (let i = 0; i < N; i++) if (!g[i]) return false; return true; };
  // failed-literal probing: fix every cell whose one value contradicts
  const probe = (g, passes) => {
    for (let p2 = 0; p2 < passes; p2++) {
      let moved = 0;
      for (let i = 0; i < N; i++) {
        if (g[i]) continue;
        if (TRIALS > CAP) return g;
        const a = g.slice(); a[i] = 1;
        const oa = prop(a, [i]);
        const b = g.slice(); b[i] = 2;
        const ob = prop(b, [i]);
        if (!oa && !ob) return null;
        if (!oa) { g.set(b); moved++; }
        else if (!ob) { g.set(a); moved++; }
      }
      if (!moved) break;
    }
    return g;
  };
  const branch = (g) => {
    let best = -1, bn = 1e9;
    for (let y = 0; y < h; y++) { let n = 0, f = -1; for (let x = 0; x < w; x++) if (!g[y * w + x]) { n++; if (f < 0) f = y * w + x; } if (n && n < bn) { bn = n; best = f; } }
    for (let x = 0; x < w; x++) { let n = 0, f = -1; for (let y = 0; y < h; y++) if (!g[y * w + x]) { n++; if (f < 0) f = y * w + x; } if (n && n < bn) { bn = n; best = f; } }
    return best;
  };

  const all = [];
  for (let y = 0; y < h; y++) all.push(y * w);
  for (let x = 0; x < w; x++) all.push(x);
  const g0 = new Uint8Array(N);
  if (!prop(g0, all)) return null;
  const r0 = probe(g0, 3);
  if (!r0) return null;
  if (full(r0)) return valid(r0) ? r0 : null;
  const stack = [r0];
  while (stack.length) {
    const cur = stack.pop();
    if (full(cur)) { if (valid(cur)) return cur; continue; }
    if (TRIALS > CAP) return null;
    const cell = branch(cur);
    if (cell < 0) continue;
    for (const v of [1, 2]) {
      const nx = cur.slice(); nx[cell] = v;
      if (!prop(nx, [cell])) continue;
      const pf = probe(nx, 2);
      if (pf) stack.push(pf);
    }
  }
  return null;
}

const I = '/input', O = '/output';
for (const d of R(I).sort()) {
  const a = F(I + '/' + d + '/puzzle.txt', 'utf8').trim().split('\n'), [w, h] = a[0].split(' ').map(Number);
  const c = a.map((s) => s.split(' ').map(Number).filter(Boolean));
  TRIALS = 0;
  CAP = 30000;
  const g = SOLVE(w, h, c.slice(1, h + 1), c.slice(h + 1, h + w + 1));
  const ans = g ?? new Uint8Array(w * h).fill(2);
  let txt = '';
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) txt += ans[y * w + x] === 1 ? '#' : '.';
    txt += '\n';
  }
  M(O + '/' + d, { recursive: true });
  W(O + '/' + d + '/solution.txt', txt);
}

export { SL, SOLVE };