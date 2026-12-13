'use strict';
// The same check as tools/check-onelayer.js, on the 1-Y descendants of
// s_m = (1,2,4,...,2^m), m <= maxM (these are one-layer; this is checked too).
// Usage: node tools/check-onelayer-desc.js maxM maxLen maxN
const BMS = require('./bms.js');
const Z = require('./zeroy.js');
const Y = require('./oney.js');
const maxM = +(process.argv[2] || 5), maxLen = +(process.argv[3] || 10), maxN = +(process.argv[4] || 3);
let sequences = 0, checks = 0, failures = 0;
const seen = new Set(), queue = [];
const push = (s) => { const k = Y.show(s); if (s.length <= maxLen && !seen.has(k)) { seen.add(k); queue.push(s); } };
for (let m = 1; m <= maxM; m++) { const s = [1]; for (let i = 1; i <= m; i++) s.push(2 ** i); push(s); }
while (queue.length) {
  const s = queue.shift();
  if (s.length === 0) continue;
  sequences++;
  if (!Y.isOneLayer(s)) { failures++; console.log('NOT ONE-LAYER', Y.show(s)); continue; }
  const D = Z.encode(s);
  for (let n = 0; n <= maxN; n++) {
    checks++;
    const a = Y.expand(s, n), b = Z.decode(BMS.expand(D, n));
    if (Y.show(a) !== Y.show(b)) { failures++; if (failures <= 10) console.log('DIFF', Y.show(s), n, Y.show(a), Y.show(b)); }
    push(a);
  }
}
console.log(JSON.stringify({ maxM, maxLen, maxN, sequences, checks, failures }));
process.exit(failures === 0 ? 0 : 1);
