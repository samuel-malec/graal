#!/usr/bin/env bash
# Every program in three arms: `stock` (the same builder, the feature off), `graal` (the feature on, nothing narrowed) and `fields`
# (every call narrowed to what its callees write, the kill sets worked out in the image builder). One build at a time, the arms taking
# turns inside a round, rounds one after the other. Made from the driver of the final run of 17 Nov 2026 (F98), with the same rounds,
# options and measurements.
#
#   phase threeprograms  AWFY (4 rounds, -O3 with trivial inlining), PetClinic (3), javac (3): build time, peak RSS, size, then run time
#                        with the machine quiet (programs/awfy/time.py, petclinic_load.py, time_javac.py), the first graal image twice (A/A)
#   phase renaissance    the 15 benchmarks, 3 rounds of stock, graal and fields at -O3, build time, peak RSS and size only
#   phase barista        the 11 applications, 3 rounds of stock, graal and fields, build time, peak RSS and size only
#
#   evaluation/all-programs.sh
#   ONLY_PHASES="renaissance barista" RENAISSANCE_ONLY="scrabble" BARISTA_ONLY="spring-petclinic" evaluation/all-programs.sh
#
# Results: $RESULTS (default ~/eval/all-programs: log, tables, summary.txt, done); the builds of the three programs are in
# out/{awfy-arms-*,petclinic-arms-r*,javac-cost-*}, those of Renaissance and Barista in out/arms/<suite>/<program>-r<k>/<arm>/.
# Run on pontos04 alone.
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/../env.sh"
set +e +u
source "$HERE/provenance.sh"
source "$SCRIPTS/frameworks/bundle.sh"
RESULTS=${RESULTS:-$HOME/eval/all-programs}
mkdir -p "$RESULTS"
cd "$HERE" || exit 1
mkdir -p out

stamp() { echo "== $(date -Is) $*"; }
wait_quiet() {  # the timings are of a machine with nothing else running
    while [[ $(cut -d. -f1 /proc/loadavg) -ge 2 ]]; do sleep 15; done
    echo "machine quiet at $(date +%T), load $(cut -d' ' -f1-3 /proc/loadavg)"
}
fail() { stamp "FAILED: $*"; exit 1; }

stamp "start; graal tree $(sed -n 2p "$G/.synced-from" 2> /dev/null || git -C "$G" rev-parse HEAD)"
stamp "builder home: $(readlink -f "$GRAALVM")"
provenance "$RESULTS"
wait_quiet

only=${ONLY_PHASES:-threeprograms renaissance barista}

# ---------------------------------------------------------------- AWFY, PetClinic, javac
if [[ " $only " == *" threeprograms "* ]]; then
    n=${AWFY_BUILDS:-4}
    stamp "AWFY: $n rounds"
    for k in $(seq 1 "$n"); do
        ONLY="graal fields stock" TAG="arms-$k" EXTRA="-O3 -H:+AOTTrivialInline" ./run.sh Awfy > "out/awfy-arms-$k.log" 2>&1 || { tail -30 "out/awfy-arms-$k.log"; fail "AWFY round $k"; }
        grep -E "built in|FAILED|rror" "out/awfy-arms-$k.log"
    done
    wait_quiet
    images=(--image "graal-1=out/awfy-arms-1/graal/awfy-arms-1" --image "graal-1-again=out/awfy-arms-1/graal/awfy-arms-1")
    for k in $(seq 2 "$n"); do images+=(--image "graal-$k=out/awfy-arms-$k/graal/awfy-arms-$k"); done
    for k in $(seq 1 "$n"); do images+=(--image "fields-$k=out/awfy-arms-$k/fields/awfy-arms-$k"); done
    for k in $(seq 1 "$n"); do images+=(--image "stock-$k=out/awfy-arms-$k/stock/awfy-arms-$k"); done
    stamp "AWFY run time (the first graal image twice is the noise)"
    taskset -c 4-7 "$PYTHON" "$HERE/programs/awfy/time.py" "${images[@]}" --runs 5 2> /dev/null | tee "$RESULTS/awfy-time.txt"
    counts=()
    for k in $(seq 1 "$n"); do counts+=("out/awfy-arms-$k/graal/counts.txt" "out/awfy-arms-$k/fields/counts.txt"); done
    stamp "AWFY loads left"
    "$PYTHON" "$SCRIPTS/evaluation/counts.py" "${counts[@]}" | tee "$RESULTS/awfy-counts.txt"

    rounds=${PETCLINIC_ROUNDS:-3}
    stamp "PetClinic: $rounds rounds"
    for r in $(seq 1 "$rounds"); do
        TAG=arms-r$r "$SCRIPTS/frameworks/petclinic.sh" graal fields stock || fail "PetClinic round $r"
    done
    p=$HERE/out
    images=(--image "graal-1=$p/petclinic-arms-r1/graal/image" --image "graal-1-again=$p/petclinic-arms-r1/graal/image")
    for k in $(seq 2 "$rounds"); do images+=(--image "graal-$k=$p/petclinic-arms-r$k/graal/image"); done
    for k in $(seq 1 "$rounds"); do images+=(--image "fields-$k=$p/petclinic-arms-r$k/fields/image"); done
    for k in $(seq 1 "$rounds"); do images+=(--image "stock-$k=$p/petclinic-arms-r$k/stock/image"); done
    wait_quiet
    stamp "PetClinic under load (the first graal image twice is the noise)"
    "$PYTHON" "$SCRIPTS/frameworks/petclinic_load.py" "${images[@]}" --runs 5 --seconds 30 --warmup 15 --clients 16 | tee "$RESULTS/petclinic-load.txt"

    o=$HERE/out
    rounds=${JAVAC_ROUNDS:-3}
    stamp "javac: $rounds rounds of graal, fields and stock (cost-javac.sh)"
    REPEATS=$rounds CONFIGS="graal fields stock" "$SCRIPTS/evaluation/cost-javac.sh" || fail "cost-javac.sh"
    stamp "loads left in javac's methods"
    "$PYTHON" "$SCRIPTS/evaluation/counts.py" "$o/javac-cost-graal-r1/graal/counts.txt" "$o/javac-cost-fields-r1/fields/counts.txt" | tee "$RESULTS/javac-counts.txt"
    rm -rf "$o/javac-aa-copy" && mkdir -p "$o/javac-aa-copy/graal" && cp "$o/javac-cost-graal-r1/graal/javac" "$o/javac-aa-copy/graal/javac"
    builds=("$o"/javac-cost-graal-r{1..3} "$o/javac-aa-copy" "$o"/javac-cost-fields-r{1..3} "$o"/javac-cost-stock-r{1..3})
    [[ $rounds == 3 ]] || builds=()
    if [[ ${#builds[@]} -gt 0 ]]; then
        wait_quiet
        stamp "time javac takes to compile AWFY's sources (the A/A copy is the first image again)"
        taskset -c 4-7 "$PYTHON" "$SCRIPTS/evaluation/time_javac.py" "${builds[@]}" --runs 10 | tee "$RESULTS/javac-time.txt"
    fi
fi

# ---------------------------------------------------------------- Renaissance and Barista: builds only
suite_builds() {  # suite, program, bundle, rounds, options for native-image
    local suite=$1 name=$2 nib=$3 rounds=$4 config r
    shift 4
    [[ -f $nib ]] || { echo "$suite/$name: MISSING $nib"; return; }
    for r in $(seq 1 "$rounds"); do
        for config in graal fields stock; do
            echo -n "$suite/$name r$r "
            build_bundle "$config" "$nib" "$HERE/out/arms/$suite/$name-r$r/$config" "$@"
        done
    done
}

if [[ " $only " == *" renaissance "* ]]; then
    RENAISSANCE=${RENAISSANCE:-$HOME/eval/renaissance}
    stamp "Renaissance: ${RENAISSANCE_ROUNDS:-3} rounds of graal, fields and stock at -O3"
    for benchmark in ${RENAISSANCE_ONLY:-rx-scrabble scala-kmeans scrabble scala-doku dotty finagle-http future-genetic mnemonics par-mnemonics philosophers reactors scala-stm-bench7 akka-uct finagle-chirper fj-kmeans}; do
        wait_quiet > /dev/null
        suite_builds renaissance "$benchmark" "$RENAISSANCE/$benchmark/$benchmark.nib" "${RENAISSANCE_ROUNDS:-3}" -O3
    done
fi

if [[ " $only " == *" barista "* ]]; then
    BARISTA=${BARISTA:-$HOME/eval/barista}
    stamp "Barista: ${BARISTA_ROUNDS:-3} rounds of graal, fields and stock"
    for app in ${BARISTA_ONLY:-vanilla-hello-world vertx-hello-world micronaut-hello-world micronaut-shopcart micronaut-similarity helidon-hello-world dropwizard-hello-world play-scala-hello-world ktor-hello-world spring-hello-world spring-petclinic}; do
        wait_quiet > /dev/null
        suite_builds barista "$app" "$BARISTA/$app/$app.nib" "${BARISTA_ROUNDS:-3}"
    done
fi

stamp "summary"
"$PYTHON" "$SCRIPTS/evaluation/summarize_builds.py" "$HERE/out" | tee "$RESULTS/summary.txt"
stamp "done"
touch "$RESULTS/done"
