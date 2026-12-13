#!/bin/sh
# Runs every check of lower.md section 6 with ranges that finish in a few minutes.
# The ranges recorded in results/ are larger; see lower.md section 6.
# Set ENGINE=PATH/TO/engine.js (y1/engine.js of Phyrion1343/1Y-Well-Ordering-Lean)
# to include the cross-check against Phyrion's implementation.
set -e
DIR=$(dirname "$0")
node "$DIR/check-seeds.js" 12
node "$DIR/check-onelayer.js" 6 9 3
node "$DIR/check-onelayer-desc.js" 5 9 3
node "$DIR/check-stair-any.js" 2 4 2 2
node "$DIR/check-stair-any.js" 3 3 2 2
node "$DIR/check-stair-any.js" 4 3 1 2
node "$DIR/check-simulation.js" 1 3 7 3
node "$DIR/check-simulation.js" 4 4 6 2
if [ -n "$ENGINE" ]; then node "$DIR/check-engine.js" "$ENGINE" 6 6 3; fi
echo "all checks passed"
