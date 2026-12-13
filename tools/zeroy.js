'use strict';
// The depth encoding D and the sum decoding F between 0-Y sequences and BMS
// matrices, following Phyrion, "0Y-BMS-equivalence-proof.md" (sections 2.1 and 2.3)
// in https://github.com/Phyrion1343/1Y-Well-Ordering-Lean .
// There it is proved in Lean that D is an order isomorphism from all legal
// 0-Y sequences onto the invertible matrices, that F(D(s)) = s, and that
// D(E_n(s)) = B_n(D(s)) for the 0-Y expansion E_n and the BM4 expansion B_n.
const BMS = require('./bms.js');

// D(s): column i is (h_0(i), h_1(i), ...), the depths in the parent forests of the 0-Y mountain.
function encode(s) {
  const m = s.length;
  if (m === 0) return [];
  let x = s.slice();
  let prev = s.map((_, i) => i - 1);           // P_{-1}(i) = i - 1
  const rows = [];
  for (let guard = 0; ; guard++) {
    if (guard > 10000) throw new Error('encode: no termination');
    const P = x.map((v, i) => { for (let j = prev[i]; j !== -1; j = prev[j]) if (x[j] < v) return j; return -1; });
    const depth = [];
    for (let i = 0; i < m; i++) depth.push(P[i] === -1 ? 0 : depth[P[i]] + 1);
    if (depth.every(d => d === 0)) break;
    rows.push(depth);
    x = x.map((v, i) => P[i] === -1 ? 1 : v - x[P[i]]);
    prev = P;
  }
  return BMS.trim(s.map((_, i) => rows.map(r => r[i])));
}

// F(A): start from a row of 1 above all rows; v_r(i) = v_{r+1}(i) + v_r(p_r(i)).
function decode(A) {
  const h = BMS.height(A), m = A.length, P = BMS.parents(A);
  let v = new Array(m).fill(1);
  for (let r = h - 1; r >= 0; r--) {
    const w = new Array(m).fill(0);
    for (let i = 0; i < m; i++) w[i] = P[r][i] === -1 ? v[i] : v[i] + w[P[r][i]];
    v = w;
  }
  for (const a of v) if (!Number.isSafeInteger(a)) throw new Error('decode: value too large');
  return v;
}

module.exports = { encode, decode };
