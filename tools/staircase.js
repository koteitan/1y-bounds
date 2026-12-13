'use strict';
// The staircase map St_h from BMS matrices with at most h rows to matrices of
// one-layer 1-Y sequences, and the explicit descent used in case (C) of the
// simulation lemma (lower.md, section 3).
const BMS = require('./bms.js');

// Prefix column P_j (0 <= j <= h-1): P_j[r] = max(j - r, 0) for r < h.
function prefixColumn(j, h) {
  const c = [];
  for (let r = 0; r < h; r++) c.push(Math.max(j - r, 0));
  return c;
}

// St_h(X) = P_0 ... P_{h-2} followed by every column of X plus (h-1, h-2, ..., 1, 0).
function stair(X, h) {
  if (BMS.height(X) > h) throw new Error('stair: X has more than h rows');
  const out = [];
  for (let j = 0; j + 1 < h; j++) out.push(prefixColumn(j, h));
  for (const c of BMS.pad(X, h)) out.push(c.map((v, r) => v + (h - 1 - r)));
  return BMS.trim(out);
}

// The full staircase Z_m = P_0 ... P_m with m rows; D(1,2,4,...,2^m) = Z_m.
function staircase(m) {
  const out = [];
  for (let j = 0; j <= m; j++) out.push(prefixColumn(j, m));
  return BMS.trim(out);
}

module.exports = { prefixColumn, stair, staircase };
