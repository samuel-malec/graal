#!/usr/bin/env bash
# Every program in two images, nothing counted (COUNTS=0): `graal` (Native Image as it is) and `graal-ipo` (every call narrowed to
# what its callees write, the kill sets worked out in the image builder), so the difference is what the kill sets cost a user's
# build. One build at a time, the images taking turns inside a round, rounds one after the other. Made from the driver of the final
# run of 17 Nov 2026 (F98), with the same programs, rounds, options and run-time measurements; the final run built stock, graal and
# fields with counting in graal and fields (env.sh: the old names). The loads are counted by upper-bound.sh, not here.
#
#   phase threeprograms  AWFY (4 rounds, -O3 with trivial inlining), PetClinic (3), javac (3): build time, peak RSS, size, then run time
#                        with the machine quiet (programs/awfy/time.py, petclinic_load.py, time_javac.py), the first graal image twice (A/A)
#   phase renaissance    the 15 benchmarks, 3 rounds of each image at -O3, build time, peak RSS and size only
#   phase barista        the 11 applications, 3 rounds of each image, build time, peak RSS and size only
#
#   evaluation/all-programs.sh
#   ONLY_PHASES="renaissance barista" RENAISSANCE_ONLY="scrabble" BARISTA_ONLY="spring-petclinic" evaluation/all-programs.sh
#
# Results: $RESULTS (default ~/eval/all-programs: log, tables, summary.txt, done); the builds of the three programs are in
# out/{awfy-arms-*,petclinic-arms-r*,javac-cost-*}, those of Renaissance and Barista in out/arms/<suite>/<program>-r<k>/<image>/.
# Run on pontos04 alone.
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/../env.sh"
set +e +u
source "$HERE/provenance.sh"
source "$SCRIPTS/frameworks/bundle.sh"
RESULTS=${RESULTS:-$HOME/eval/all-programs}
mkdir -p "$RESULTS"
cd "$HERE" || exit 1
mkdir -p out
export COUNTS=0
ARMS=(graal graal-ipo)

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
        ONLY="${ARMS[*]}" TAG="arms-$k" EXTRA="-O3 -H:+AOTTrivialInline" ./run.sh Awfy > "out/awfy-arms-$k.log" 2>&1 || { tail -30 "out/awfy-arms-$k.log"; fail "AWFY round $k"; }
        grep -E "built in|FAILED|rror" "out/awfy-arms-$k.log"
    done
    wait_quiet
    images=(--image "graal-1=out/awfy-arms-1/graal/awfy-arms-1" --image "graal-1-again=out/awfy-arms-1/graal/awfy-arms-1")
    for k in $(seq 2 "$n"); do images+=(--image "graal-$k=out/awfy-arms-$k/graal/awfy-arms-$k"); done
    for k in $(seq 1 "$n"); do images+=(--image "graal-ipo-$k=out/awfy-arms-$k/graal-ipo/awfy-arms-$k"); done
    stamp "AWFY run time (the first graal image twice is the noise)"
    taskset -c 4-7 "$PYTHON" "$HERE/programs/awfy/time.py" "${images[@]}" --runs 5 2> /dev/null | tee "$RESULTS/awfy-time.txt"

    rounds=${PETCLINIC_ROUNDS:-3}
    stamp "PetClinic: $rounds rounds"
    for r in $(seq 1 "$rounds"); do
        TAG=arms-r$r "$SCRIPTS/frameworks/petclinic.sh" "${ARMS[@]}" || fail "PetClinic round $r"
    done
    p=$HERE/out
    images=(--image "graal-1=$p/petclinic-arms-r1/graal/image" --image "graal-1-again=$p/petclinic-arms-r1/graal/image")
    for k in $(seq 2 "$rounds"); do images+=(--image "graal-$k=$p/petclinic-arms-r$k/graal/image"); done
    for k in $(seq 1 "$rounds"); do images+=(--image "graal-ipo-$k=$p/petclinic-arms-r$k/graal-ipo/image"); done
    wait_quiet
    stamp "PetClinic under load (the first graal image twice is the noise)"
    "$PYTHON" "$SCRIPTS/frameworks/petclinic_load.py" "${images[@]}" --runs 5 --seconds 30 --warmup 15 --clients 16 | tee "$RESULTS/petclinic-load.txt"

    o=$HERE/out
    rounds=${JAVAC_ROUNDS:-3}
    stamp "javac: $rounds rounds of ${ARMS[*]} (cost-javac.sh)"
    REPEATS=$rounds CONFIGS="${ARMS[*]}" "$SCRIPTS/evaluation/cost-javac.sh" || fail "cost-javac.sh"
    rm -rf "$o/javac-aa-copy" && mkdir -p "$o/javac-aa-copy/graal" && cp "$o/javac-cost-graal-r1/graal/javac" "$o/javac-aa-copy/graal/javac"
    builds=("$o"/javac-cost-graal-r{1..3} "$o/javac-aa-copy" "$o"/javac-cost-graal-ipo-r{1..3})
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
        for config in "${ARMS[@]}"; do
            echo -n "$suite/$name r$r "
            build_bundle "$config" "$nib" "$HERE/out/arms/$suite/$name-r$r/$config" "$@"
        done
    done
}

if [[ " $only " == *" renaissance "* ]]; then
    RENAISSANCE=${RENAISSANCE:-$HOME/eval/renaissance}
    stamp "Renaissance: ${RENAISSANCE_ROUNDS:-3} rounds of ${ARMS[*]} at -O3"
    for benchmark in ${RENAISSANCE_ONLY:-rx-scrabble scala-kmeans scrabble scala-doku dotty finagle-http future-genetic mnemonics par-mnemonics philosophers reactors scala-stm-bench7 akka-uct finagle-chirper fj-kmeans}; do
        wait_quiet > /dev/null
        suite_builds renaissance "$benchmark" "$RENAISSANCE/$benchmark/$benchmark.nib" "${RENAISSANCE_ROUNDS:-3}" -O3
    done
fi

if [[ " $only " == *" barista "* ]]; then
    BARISTA=${BARISTA:-$HOME/eval/barista}
    stamp "Barista: ${BARISTA_ROUNDS:-3} rounds of ${ARMS[*]}"
    for app in ${BARISTA_ONLY:-vanilla-hello-world vertx-hello-world micronaut-hello-world micronaut-shopcart micronaut-similarity helidon-hello-world dropwizard-hello-world play-scala-hello-world ktor-hello-world spring-hello-world spring-petclinic}; do
        wait_quiet > /dev/null
        suite_builds barista "$app" "$BARISTA/$app/$app.nib" "${BARISTA_ROUNDS:-3}"
    done
fi

stamp "summary"
"$PYTHON" "$SCRIPTS/evaluation/summarize_builds.py" "$HERE/out" | tee "$RESULTS/summary.txt"
stamp "done"
touch "$RESULTS/done"
