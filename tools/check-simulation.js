'use strict';
// Checks of the staircase simulation (PROOF.md, sections 2 and 3).
// Usage: node tools/check-simulation.js hMin hMax maxCols maxN
//   For every h in [hMin, hMax], every generated matrix X with X != A_{h+1} that is
//   reached from A_{h+1} = (0^{h+1})(1^{h+1}) by expansions with parameters <= maxN
//   through matrices with at most maxCols columns, and every n <= maxN, it checks
//     (A) last column of X is zero:   St(X)[0]       = St(X[n]);
//     (B) t >= h-2:                   St(X)[n]       = St(X[n]);
//     (C) t <  h-2: the explicit descent St(X) -> M_1 -> ... -> M_q, M_q[n] = St(X[n]),
//   where t is the greatest row in which the last column of X has a parent.  Each
//   matrix M at which a 1-Y expansion is taken is checked to be D(s) for a one-layer
//   1-Y sequence s = F(M), and the 1-Y expansion of s is checked to equal F of the
//   BM4 expansion of M.  The seed identities of section 2 are checked as well.
const BMS = require('./bms.js');
const Z = require('./zeroy.js');
const Y = require('./oney.js');
const { stair, staircase } = require('./staircase.js');

const hMin = +(process.argv[2] || 1), hMax = +(process.argv[3] || 3);
const maxCols = +(process.argv[4] || 8), maxN = +(process.argv[5] || 3);

let failures = 0;
function fail(msg) { failures++; if (failures <= 20) console.log('FAIL', msg); }

// s = F(M) is a one-layer 1-Y sequence with D(s) = M.
function compatible(M) {
  const s = Z.decode(M);
  return BMS.key(Z.encode(s)) === BMS.key(M) && Y.isOneLayer(s);
}
// The 1-Y expansion of F(M) equals F of the BM4 expansion of M.
function sameStep(M, n) {
  return Y.show(Y.expand(Z.decode(M), n)) === Y.show(Z.decode(BMS.expand(M, n)));
}
function colLess(a, b) { for (let r = 0; r < Math.max(a.length, b.length); r++) { const x = a[r] || 0, y = b[r] || 0; if (x !== y) return x < y; } return false; }

const stats = {};
for (let h = hMin; h <= hMax; h++) {
  const st = { matrices: 0, A: 0, B: 0, C: 0, descentSteps: 0, maxDescent: 0, checks: 0 };
  // ---- seed identities ----
  const s = [1]; for (let i = 1; i <= h + 1; i++) s.push(2 ** i);         // s_{h+1} = (1,2,4,...,2^{h+1})
  if (Y.show(Y.expand([1, 3], h + 1)) !== Y.show(s)) fail(`(1,3)[${h + 1}] != ${Y.show(s)}`);
  if (BMS.key(Z.encode(s)) !== BMS.key(staircase(h + 1))) fail(`D(s_${h + 1}) != Z_${h + 1}`);
  if (!Y.isOneLayer(s)) fail(`s_${h + 1} is not one-layer`);
  for (let m = 0; m <= maxN + 2; m++) {
    const lhs = BMS.expand(staircase(h + 1), m);
    const rhs = stair(BMS.expand(BMS.seed(h + 1), m + 1), h);
    if (BMS.key(lhs) !== BMS.key(rhs)) fail(`Z_${h + 1}[${m}] != St_${h}(A_${h + 1}[${m + 1}])`);
    if (!sameStep(staircase(h + 1), m)) fail(`1-Y and BM4 differ at s_${h + 1}[${m}]`);
    st.checks += 2;
  }
  // ---- breadth-first search over the generated matrices below A_{h+1} ----
  const seen = new Set(), queue = [];
  const push = (X) => { if (X.length <= maxCols && !seen.has(BMS.key(X))) { seen.add(BMS.key(X)); queue.push(X); } };
  for (let m = 0; m <= maxN; m++) push(BMS.expand(BMS.seed(h + 1), m));
  while (queue.length) {
    const X = queue.shift();
    for (let n = 0; n <= maxN; n++) push(BMS.expand(X, n));
    if (X.length === 0) continue;
    st.matrices++;
    if (BMS.height(X) > h) { fail('a proper descendant has more than h rows: ' + BMS.show(X)); continue; }
    const S0 = stair(X, h);
    if (!compatible(S0)) { fail('St(X) is not the matrix of a one-layer sequence: ' + BMS.show(X)); continue; }
    const P = BMS.parents(X), t = BMS.maximalParentRow(X, P);
    if (t === -1) {                                                   // case (A)
      st.A++;
      const del = stair(X.slice(0, X.length - 1), h);
      if (BMS.key(BMS.expand(S0, 0)) !== BMS.key(del)) fail('(A) ' + BMS.show(X));
      for (let n = 0; n <= maxN; n++) {
        if (BMS.key(BMS.expand(X, n)) !== BMS.key(X.slice(0, X.length - 1))) fail('(A) X[n] is not a deletion: ' + BMS.show(X));
        st.checks++;
      }
      if (!sameStep(S0, 0)) fail('(A) 1-Y ' + BMS.show(X));
      continue;
    }
    if (t >= h - 2) {                                                 // case (B)
      st.B++;
      for (let n = 0; n <= maxN; n++) {
        if (BMS.key(BMS.expand(S0, n)) !== BMS.key(stair(BMS.expand(X, n), h))) fail(`(B) ${BMS.show(X)} n=${n}`);
        if (!sameStep(S0, n)) fail(`(B) 1-Y ${BMS.show(X)} n=${n}`);
        st.checks += 2;
      }
      continue;
    }
    st.C++;                                                           // case (C)
    const b = P[t][X.length - 1], len = S0.length;
    let M = S0, steps = 0, ok = true;
    while (true) {
      const PM = BMS.parents(M), rho = BMS.maximalParentRow(M, PM), last = BMS.pad(M, h)[M.length - 1];
      if (rho === t) break;
      const root = PM[rho][M.length - 1];
      if (!(rho > t && root < h - 1)) { fail(`(C) bad root is not a prefix column: ${BMS.show(X)} at ${BMS.show(M)}`); ok = false; break; }
      if (!compatible(M)) { fail(`(C) intermediate matrix not one-layer: ${BMS.show(M)}`); ok = false; break; }
      const M1 = BMS.expand(M, 1);
      if (!sameStep(M, 1)) { fail(`(C) 1-Y differs at ${BMS.show(M)}`); ok = false; break; }
      const Mn = BMS.trim(BMS.pad(M1, h).slice(0, len));
      const nl = BMS.pad(Mn, h)[len - 1];
      for (let r = 0; r <= t; r++) if (nl[r] !== last[r]) { fail('(C) rows <= t changed'); ok = false; }
      if (!colLess(nl, last)) { fail('(C) last column did not decrease'); ok = false; }
      if (Y.show(Z.decode(Mn)) !== Y.show(Z.decode(M1).slice(0, len))) { fail('(C) truncation'); ok = false; }
      if (!ok) break;
      M = Mn; steps++;
      if (steps > 1000) { fail('(C) no termination'); ok = false; break; }
    }
    st.descentSteps += steps; st.maxDescent = Math.max(st.maxDescent, steps);
    if (!ok) continue;
    if (!compatible(M)) { fail('(C) final matrix not one-layer ' + BMS.show(M)); continue; }
    if (BMS.parents(M)[t][M.length - 1] !== b + (h - 1)) fail('(C) final bad root is not the image of the bad root of X ' + BMS.show(X));
    for (let n = 0; n <= maxN; n++) {
      if (BMS.key(BMS.expand(M, n)) !== BMS.key(stair(BMS.expand(X, n), h))) fail(`(C) final ${BMS.show(X)} n=${n}`);
      if (!sameStep(M, n)) fail(`(C) final 1-Y ${BMS.show(X)} n=${n}`);
      st.checks += 2;
    }
  }
  stats['h=' + h] = st;
  console.log('h=' + h, JSON.stringify(st));
}
console.log(JSON.stringify({ hMin, hMax, maxCols, maxN, failures }));
process.exit(failures === 0 ? 0 : 1);
