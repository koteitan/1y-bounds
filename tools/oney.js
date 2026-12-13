'use strict';
// The 1-Y sequence system (the ancestor-preserving expansion of Phyrion).
// Definition: Phyrion, "Well-Founded Expansion and Lexicographic Well-Ordering for 1-Y",
// section 2, and the Lean function OneY.Numeric.expand in
// https://github.com/Phyrion1343/1Y-Well-Ordering-Lean .  The branch-by-branch
// description used below is the one written out in
// https://github.com/koteitan/1y-wo-por/blob/main/study/05-1y-mountain.md (sections 2-6).
// This file is an independent implementation of that description.

// ---------- mountain ----------

// One layer: rows[r][c] (0 = no node), par[r][c] (-1 = no parent), height[c], top[c].
function buildLayer(values, base) {
  const n = values.length;
  const rows = [values.slice()], par = [base.slice()];
  for (let r = 0; ; r++) {
    const next = new Array(n).fill(0);
    let any = false;
    for (let c = 0; c < n; c++) {
      const p = par[r][c];
      if (p !== -1) { next[c] = rows[r][c] - rows[r][p]; any = true; }
    }
    if (!any) break;
    const np = new Array(n).fill(-1);
    for (let c = 0; c < n; c++) {
      if (next[c] === 0) continue;
      for (let p = par[r][c]; p !== -1; p = par[r][p])
        if (next[p] > 0 && next[p] < next[c]) { np[c] = p; break; }
    }
    rows.push(next); par.push(np);
  }
  const height = new Array(n).fill(0);
  for (let r = 0; r < rows.length; r++) for (let c = 0; c < n; c++) if (rows[r][c] > 0) height[c] = r;
  const top = height.map((h, c) => rows[h][c]);
  return { rows, par, height, top };
}

function nearestSmaller(s) {
  return s.map((v, c) => { for (let p = c - 1; p >= 0; p--) if (s[p] < v) return p; return -1; });
}

// Candidate parents of the next layer: for a column of height h > 0, the nearest
// row-(h-1) ancestor whose height is h-1 or h.
function candidates(L) {
  return L.height.map((h, c) => {
    if (h === 0) return -1;
    for (let p = L.par[h - 1][c]; p !== -1; p = L.par[h - 1][p])
      if (L.height[p] === h - 1 || L.height[p] === h) return p;
    return -1;
  });
}

function mountain(s) {
  const B = Math.max(1, ...s);
  const layers = [];
  let values = s.slice(), base = nearestSmaller(s);
  for (let k = 0; k < B; k++) {
    const L = buildLayer(values, base);
    layers.push(L);
    const cand = candidates(L), tv = L.top.slice();
    base = tv.map((v, c) => { for (let p = cand[c]; p !== -1; p = cand[p]) if (tv[p] < v) return p; return -1; });
    values = tv;
  }
  return layers;
}

// A sequence is one-layer if every top value of layer 0 is 1 (then no higher layer has an edge).
function isOneLayer(s) {
  if (s.length === 0) return true;
  return mountain(s)[0].top.every(v => v === 1);
}

// ---------- bad root ----------

function badRoot(s, layers = mountain(s)) {
  const x = s.length - 1;
  if (x < 0 || layers[0].par[0][x] === -1) return null;
  for (let k = 0; k < layers.length; k++) {
    const L = layers[k];
    for (let r = 0; r < L.rows.length; r++) {
      const p = L.par[r][x];
      if (p !== -1 && L.rows[r][x] - L.rows[r][p] === 1) return { layer: k, row: r, column: p };
    }
  }
  throw new Error('badRoot: the last column has a parent but no bad root was found');
}

// ---------- expansion ----------

function rootAt(L, row, c) {
  let q = c;
  while (L.par[row][q] !== -1) q = L.par[row][q];
  return q;
}

function expand(s, N) {
  if (s.length === 0) return [];
  const layers = mountain(s), x = s.length - 1, br = badRoot(s, layers);
  if (br === null) return s.slice(0, x);
  const K = br.layer, d = br.row, z = br.column, L = x - z, W = x + N * L, B = layers.length;
  const shift = (i, p) => (p < z ? p : p + i * L);
  // new heights hp[k][c] and parents pp[k][c] = array of parents of rows 0..hp-1
  const hp = [], pp = [];
  for (let k = 0; k < B; k++) {
    const Lk = layers[k], H = [], PP = [];
    const orig = (c) => ({ h: Lk.height[c], par: Array.from({ length: Lk.height[c] }, (_, r) => Lk.par[r][c]) });
    for (let c = 0; c < W; c++) {
      if (k > K) {                                   // (1) above the bad-root layer
        if (c < z) { const o = orig(c); H.push(o.h); PP.push(o.par); continue; }
        const i = Math.floor((c - z) / L), j = (c - z) % L, src = z + j;
        H.push(Lk.height[src]);
        PP.push(Array.from({ length: Lk.height[src] }, (_, r) => shift(i, Lk.par[r][src])));
      } else if (k === K) {                          // (2) the bad-root layer
        if (c < x) { const o = orig(c); H.push(o.h); PP.push(o.par); continue; }
        const i = Math.floor((c - z) / L), j = (c - z) % L;
        if (j >= 1) {
          const src = z + j;
          H.push(Lk.height[src]);
          PP.push(Array.from({ length: Lk.height[src] }, (_, r) => shift(i, Lk.par[r][src])));
        } else {
          const hz = Lk.height[z];
          H.push(hz);
          PP.push(Array.from({ length: hz }, (_, r) => (r < d ? shift(i - 1, Lk.par[r][x]) : Lk.par[r][z])));
        }
      } else {                                       // (3) below the bad-root layer
        if (c < x) { const o = orig(c); H.push(o.h); PP.push(o.par); continue; }
        const f = Lk.height[z], e = Lk.height[x] - f;
        if (e <= 0) throw new Error('expand: e <= 0 below the bad-root layer');
        const i = Math.floor((c - z) / L), j = (c - z) % L;
        const sig = j >= 1 ? z + j : x, b = j >= 1 ? i : i - 1;
        const above = Lk.height[sig] >= f && rootAt(Lk, f, sig) === z;
        if (above) {
          const hh = Lk.height[sig] + b * e, par = [];
          for (let r = 0; r < hh; r++) {
            if (r < f) par.push(shift(b, Lk.par[r][sig]));
            else if (r < f + b * e) par.push(Lk.par[f][sig] + b * L);
            else par.push(Lk.par[r - b * e][sig] + b * L);
          }
          H.push(hh); PP.push(par);
        } else {
          H.push(Lk.height[sig]);
          PP.push(Array.from({ length: Lk.height[sig] }, (_, r) => shift(b, Lk.par[r][sig])));
        }
      }
    }
    hp.push(H); pp.push(PP);
  }
  // reconstruct values from the top layer down
  let t = new Array(W).fill(1);
  for (let k = B - 1; k >= 0; k--) {
    const H = hp[k], PP = pp[k];
    const v = [];                                     // v[c][r]
    for (let c = 0; c < W; c++) {
      const col = new Array(H[c] + 1);
      col[H[c]] = t[c];
      for (let r = H[c] - 1; r >= 0; r--) {
        const p = PP[c][r];
        if (!(p >= 0 && p < c) || v[p][r] === undefined) throw new Error('expand: parent without a node');
        col[r] = col[r + 1] + v[p][r];
      }
      v.push(col);
    }
    t = v.map(col => col[0]);
  }
  for (const a of t) if (!Number.isSafeInteger(a)) throw new Error('expand: value too large');
  return t;
}

function show(s) { return '(' + s.join(',') + ')'; }

function compare(a, b) {
  for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return a[i] - b[i];
  return a.length - b.length;
}

module.exports = { mountain, isOneLayer, badRoot, expand, show, compare };
