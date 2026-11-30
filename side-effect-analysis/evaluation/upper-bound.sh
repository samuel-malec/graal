#!/usr/bin/env bash
# The most loads that more precise kill sets could remove: one build each of `graal`, `fields` and `none` (every call kills only the
# VM's state: an upper bound, never sound; its images are never run, only their counts.txt is read) of AWFY (-O3, trivial inlining),
# PetClinic and the Renaissance benchmarks (-O3), then upper_bound.py's table of the loads each leaves in the program's methods.
#
#   evaluation/upper-bound.sh                                   # all of them
#   PROGRAMS="awfy petclinic" BENCHMARKS="scrabble" evaluation/upper-bound.sh
#
# Results: $RESULTS (default ~/eval/upper-bound): one log per program, table.txt, done. The builds are in out/upper-bound/.
# Run on pontos04 alone.
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/../env.sh"
set +e +u
source "$HERE/provenance.sh"
source "$SCRIPTS/frameworks/bundle.sh"
RESULTS=${RESULTS:-$HOME/eval/upper-bound}
mkdir -p "$RESULTS"
cd "$HERE" || exit 1

stamp() { echo "== $(date -Is) $*"; }
wait_quiet() {
    while [[ $(cut -d. -f1 /proc/loadavg) -ge 2 ]]; do sleep 15; done
    echo "machine quiet at $(date +%T), load $(cut -d' ' -f1-3 /proc/loadavg)"
}

stamp "start; graal tree $(sed -n 2p "$G/.synced-from" 2> /dev/null || git -C "$G" rev-parse HEAD)"
stamp "builder home: $(readlink -f "$GRAALVM")"
provenance "$RESULTS"
wait_quiet

UB=$HERE/out/upper-bound
PETCLINIC=${PETCLINIC:-$HOME/eval/petclinic}
RENAISSANCE=${RENAISSANCE:-$HOME/eval/renaissance}
PETCLINIC_OPTIONS=(--enable-monitoring=jmxserver -H:ConfigurationFileDirectories="$SCRIPTS/frameworks/petclinic")
PROGRAMS=${PROGRAMS:-awfy petclinic renaissance}
BENCHMARKS=${BENCHMARKS:-rx-scrabble scala-kmeans scrabble scala-doku dotty finagle-http future-genetic mnemonics par-mnemonics philosophers reactors scala-stm-bench7 akka-uct finagle-chirper fj-kmeans}
specs=()

if [[ " $PROGRAMS " == *" awfy "* ]]; then
    stamp "AWFY"
    ONLY="graal fields none" TAG=ub EXTRA="-O3 -H:+AOTTrivialInline" ./run.sh Awfy > "$RESULTS/awfy.log" 2>&1
    grep -E "built in|FAILED|rror" "$RESULTS/awfy.log"
    specs+=("awfy=out/awfy-ub/graal/counts.txt,out/awfy-ub/fields/counts.txt,out/awfy-ub/none/counts.txt")
fi
if [[ " $PROGRAMS " == *" petclinic "* ]]; then
    stamp "PetClinic"
    for config in graal fields none; do
        wait_quiet > /dev/null
        echo -n "petclinic "
        build_bundle "$config" "$(ls "$PETCLINIC"/app/*.nib)" "$UB/petclinic/$config" "${PETCLINIC_OPTIONS[@]}"
    done
    specs+=("petclinic=$UB/petclinic/graal/graal/counts.txt,$UB/petclinic/fields/fields/counts.txt,$UB/petclinic/none/none/counts.txt")
fi
if [[ " $PROGRAMS " == *" renaissance "* ]]; then
    for b in $BENCHMARKS; do
        stamp "$b"
        for config in graal fields none; do
            wait_quiet > /dev/null
            echo -n "$b "
            build_bundle "$config" "$RENAISSANCE/$b/$b.nib" "$UB/$b/$config" -O3
        done
        specs+=("$b=$UB/$b/graal/graal/counts.txt,$UB/$b/fields/fields/counts.txt,$UB/$b/none/none/counts.txt")
    done
fi

stamp "table"
"$PYTHON" "$SCRIPTS/evaluation/upper_bound.py" "${specs[@]}" | tee "$RESULTS/table.txt"
stamp "done"
touch "$RESULTS/done"
