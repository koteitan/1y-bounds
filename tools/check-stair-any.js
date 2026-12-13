'use strict';
// Checks Lemmas 3.2 and 3.3 of PROOF.md on ALL matrices X with at most h rows,
// at most maxCols columns and entries at most maxVal (not only generated ones):
//   Lemma 3.2: for r <= h-2, the r-parent of the image of column i in St_h(X) is the
//              image of the r-parent of i in X, or P_{h-2} when i has no r-parent;
//              for r = h-1 the image of an existing (h-1)-parent is the (h-1)-parent.
//   Lemma 3.3: the descent St_h(X) -> ... -> St_h(X)<y*> with St_h(X)<y*>[n] = St_h(X[n]).
// Only BM4 is involved here (no 1-Y and no 0-Y).
// Usage: node tools/check-stair-any.js h maxCols maxVal maxN
const BMS = require('./bms.js');
const { stair } = require('./staircase.js');
const h = +(process.argv[2] || 3), maxCols = +(process.argv[3] || 4), maxVal = +(process.argv[4] || 2), maxN = +(process.argv[5] || 2);
let matrices = 0, failures = 0, steps = 0, maxSteps = 0;
function fail(m) { failures++; if (failures <= 20) console.log('FAIL', m); }
function lexLess(a, b) { for (let r = 0; r < h; r++) if (a[r] !== b[r]) return a[r] < b[r]; return false; }
function check(X) {
  matrices++;
  const S = BMS.pad(stair(X, h), h), off = h - 1;
  const PX = BMS.parents(BMS.pad(X, h)), PS = BMS.parents(S);
  for (let i = 0; i < X.length; i++) for (let r = 0; r < h; r++) {
    const px = PX[r][i], ps = PS[r][i + off];
    if (r <= h - 2) { const want = px === -1 ? h - 2 : px + off; if (ps !== want) fail(`Lemma 3.2 X=${BMS.show(X)} i=${i} r=${r}`); }
    else if (px !== -1 && ps !== px + off) fail(`Lemma 3.2 (row h-1) X=${BMS.show(X)} i=${i}`);
  }
  const t = BMS.maximalParentRow(BMS.pad(X, h), PX);
  if (t === -1) {
    if (BMS.key(BMS.expand(S, 0)) !== BMS.key(stair(X.slice(0, -1), h))) fail('case A ' + BMS.show(X));
    return;
  }
  const len = S.length, b = PX[t][X.length - 1];
  let M = S, k = 0;
  for (;;) {
    const PM = BMS.parents(M), rho = BMS.maximalParentRow(M, PM);
    if (rho === t) break;
    const root = PM[rho][len - 1];
    if (!(rho > t && root < h - 1)) { fail(`bad root not a prefix column X=${BMS.show(X)} M=${BMS.show(M)}`); return; }
    const N = BMS.pad(BMS.pad(BMS.expand(M, 1), h).slice(0, len), h);
    const y = M[len - 1], y2 = N[len - 1];
    for (let r = 0; r < h; r++) { const want = r < rho ? y[r] : Math.max(root - r, 0); if (y2[r] !== want) { fail(`step formula X=${BMS.show(X)}`); return; } }
    if (!lexLess(y2, y)) { fail('no lex decrease ' + BMS.show(X)); return; }
    M = N; k++;
    if (k > 10000) { fail('no termination ' + BMS.show(X)); return; }
  }
  steps += k; maxSteps = Math.max(maxSteps, k);
  if (BMS.parents(M)[t][len - 1] !== b + off) fail('final bad root ' + BMS.show(X));
  for (let n = 0; n <= maxN; n++)
    if (BMS.key(BMS.expand(M, n)) !== BMS.key(stair(BMS.expand(BMS.pad(X, h), n), h))) fail(`final X=${BMS.show(X)} n=${n}`);
}
const cols = [];
(function gen(c) { if (c.length === h) { cols.push(c.slice()); return; } for (let v = 0; v <= maxVal; v++) { c.push(v); gen(c); c.pop(); } })([]);
(function rec(X) {
  if (X.length > 0) check(X);
  if (X.length === maxCols) return;
  for (const c of cols) { X.push(c); rec(X); X.pop(); }
})([]);
console.log(JSON.stringify({ h, maxCols, maxVal, maxN, matrices, descentSteps: steps, maxSteps, failures }));
process.exit(failures === 0 ? 0 : 1);
