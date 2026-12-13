'use strict';
// Optional cross-check of tools/oney.js against Phyrion's independent 1-Y expander
// (y1/engine.js in https://github.com/Phyrion1343/1Y-Well-Ordering-Lean).
// Usage: node tools/check-engine.js PATH/TO/engine.js [maxLen] [maxVal] [maxN]
const path = require('path');
const Y = require('./oney.js');
const enginePath = process.argv[2];
if (!enginePath) { console.error('usage: node tools/check-engine.js PATH/TO/engine.js [maxLen] [maxVal] [maxN]'); process.exit(2); }
const Engine = require(path.resolve(enginePath));
const maxLen = +(process.argv[3] || 6), maxVal = +(process.argv[4] || 8), maxN = +(process.argv[5] || 3);

let total = 0, agree = 0, bothErr = 0, mismatch = 0;
function rec(prefix) {
  if (prefix.length >= 1) {
    for (let n = 0; n <= maxN; n++) {
      total++;
      let a, b, ea = null, eb = null;
      try { a = Y.show(Y.expand(prefix, n)); } catch (e) { ea = e.message; }
      try { b = Y.show(Engine.expand(prefix.map(BigInt), n).result.map(Number)); } catch (e) { eb = e.message; }
      if (ea !== null && eb !== null) bothErr++;
      else if (ea === null && eb === null && a === b) agree++;
      else { mismatch++; if (mismatch <= 10) console.log('MISMATCH', Y.show(prefix), 'n=' + n, 'mine=' + (a ?? ea), 'engine=' + (b ?? eb)); }
    }
  }
  if (prefix.length === maxLen) return;
  const lo = 1, hi = prefix.length === 0 ? 1 : maxVal;
  for (let v = lo; v <= hi; v++) rec(prefix.concat([v]));
}
rec([]);
console.log(JSON.stringify({ maxLen, maxVal, maxN, total, agree, bothErr, mismatch }));
process.exit(mismatch === 0 ? 0 : 1);
