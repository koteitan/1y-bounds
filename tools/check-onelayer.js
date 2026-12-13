'use strict';
// Checks that on one-layer sequences the 1-Y expansion is the 0-Y expansion:
//   s[n] = F(D(s)[n])  for every one-layer s and every n,
// where D(s)[n] is the BM4 expansion.  By Phyrion's Lean theorems F(D(s)) = s and
// D(E_n(s)) = B_n(D(s)), the right-hand side is the 0-Y expansion E_n(s).
// Usage: node tools/check-onelayer.js maxLen maxVal maxN
const BMS = require('./bms.js');
const Z = require('./zeroy.js');
const Y = require('./oney.js');
const maxLen = +(process.argv[2] || 7), maxVal = +(process.argv[3] || 10), maxN = +(process.argv[4] || 3);
let sequences = 0, oneLayer = 0, checks = 0, failures = 0, closed = 0;
function rec(s) {
  if (s.length > 0) {
    sequences++;
    if (Y.isOneLayer(s)) {
      oneLayer++;
      const D = Z.encode(s);
      if (Y.show(Z.decode(D)) !== Y.show(s)) { failures++; console.log('ROUNDTRIP', Y.show(s)); }
      for (let n = 0; n <= maxN; n++) {
        checks++;
        const a = Y.expand(s, n), b = Z.decode(BMS.expand(D, n));
        if (Y.show(a) !== Y.show(b)) { failures++; if (failures <= 10) console.log('DIFF', Y.show(s), n, Y.show(a), Y.show(b)); }
        if (Y.isOneLayer(a)) closed++; else { failures++; if (failures <= 10) console.log('NOT CLOSED', Y.show(s), n, Y.show(a)); }
      }
    }
  }
  if (s.length === maxLen) return;
  const hi = s.length === 0 ? 1 : maxVal;
  for (let v = 1; v <= hi; v++) rec(s.concat([v]));
}
rec([]);
console.log(JSON.stringify({ maxLen, maxVal, maxN, sequences, oneLayer, checks, closedUnderExpansion: closed, failures }));
process.exit(failures === 0 ? 0 : 1);
