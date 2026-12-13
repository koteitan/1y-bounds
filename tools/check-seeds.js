'use strict';
// Lemma 3.6 of PROOF.md for m, h up to the given bound:
//   (i)   E_m((1,3)) = q_m = (1,2,4,...,2^m)        (1-Y)
//   (ii)  q_m is one-layer
//   (iii) D(q_m) = R_m = (pi_0, ..., pi_m) with m rows
//   (iv)  R_{h+1}[m] = St_h(seed(h+1)[m+1]) and St_h(seed(h+1)[0]) = R_{h+1}[0] minus its last column
// Usage: node tools/check-seeds.js maxM
const BMS = require('./bms.js');
const Z = require('./zeroy.js');
const Y = require('./oney.js');
const { stair, staircase } = require('./staircase.js');
const maxM = +(process.argv[2] || 12);
let checks = 0, failures = 0;
function ok(cond, msg) { checks++; if (!cond) { failures++; console.log('FAIL', msg); } }
for (let m = 0; m <= maxM; m++) {
  const q = [1]; for (let i = 1; i <= m; i++) q.push(2 ** i);
  ok(Y.show(Y.expand([1, 3], m)) === Y.show(q), `(i) m=${m}`);
  ok(Y.isOneLayer(q), `(ii) m=${m}`);
  ok(BMS.key(Z.encode(q)) === BMS.key(staircase(m)), `(iii) m=${m}`);
}
for (let h = 1; h <= maxM; h++) {
  const R = staircase(h + 1);
  for (let m = 0; m <= maxM; m++)
    ok(BMS.key(BMS.expand(R, m)) === BMS.key(stair(BMS.expand(BMS.seed(h + 1), m + 1), h)), `(iv) h=${h} m=${m}`);
  const R0 = BMS.expand(R, 0);
  ok(BMS.key(stair(BMS.expand(BMS.seed(h + 1), 0), h)) === BMS.key(R0.slice(0, R0.length - 1)), `(iv) h=${h} m=0 part 2`);
}
console.log(JSON.stringify({ maxM, checks, failures }));
process.exit(failures === 0 ? 0 : 1);
