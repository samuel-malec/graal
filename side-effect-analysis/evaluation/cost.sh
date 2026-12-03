#!/usr/bin/env bash
# What the side-effect analysis costs in a native-image build: each configuration of one program built REPEATS times, one build at
# a time, the configurations taking turns so that the machine's drift touches them alike. Builds as run.sh builds them, into
# out/<name>-cost-<config>-r<k>/; cost.py then sets each build's stage times, peak RSS and timings.txt side by side.
#
#   evaluation/cost.sh Awfy                        # 5 rounds of graal and graal-ipo, nothing counted, -O3 with trivial inlining: a user's build
#   REPEATS=3 COUNTS=1 CONFIGS="graal graal-ipo" evaluation/cost.sh Awfy   # counted (the counting's cost in both)
#   REPEATS=3 EXTRA="" evaluation/cost.sh LoadStoreElimination
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/../env.sh"

PROGRAM=${1:?usage: cost.sh <program, as run.sh takes it>}
REPEATS=${REPEATS:-5}
read -r -a CONFIGS <<< "${CONFIGS:-graal graal-ipo}"
EXTRA=${EXTRA--O3 -H:+AOTTrivialInline}
export EXTRA
export COUNTS=${COUNTS:-0}  # timing builds count nothing

for round in $(seq 1 "$REPEATS"); do
    for config in "${CONFIGS[@]}"; do
        ONLY=$config TAG=cost-$config-r$round "$HERE/run.sh" "$PROGRAM" || exit 1
    done
done
"$PYTHON" "$SCRIPTS/evaluation/cost.py" "$HERE/out" "$(echo "$PROGRAM" | tr '[:upper:]' '[:lower:]')"
