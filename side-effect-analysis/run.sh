#!/usr/bin/env bash
# One program's native images, built by this tree's image builder in each configuration, run, and their output compared with the
# JVM's. What Graal leaves of the program's methods goes to out/<name>/<image>/counts.txt, with the kill sets (kills.txt) and the
# time each of the analysis' steps took (timings.txt).
#
#   ./run.sh Awfy              # a whole program: programs/awfy/, built by its build.sh
#   ./run.sh LoadStoreElimination
#                              # one file of examples/
#   LIE='LoadStoreElimination.countInto(LLoadStoreElimination$Counter;LLoadStoreElimination$Link;)V' ./run.sh LoadStoreElimination
#                              # the control: a false claim that the method writes nothing must show in the output
#   ONLY="graal graal-ipo" TAG=sym EXTRA="-H:-DeleteLocalSymbols" ./run.sh Awfy
#                              # only some of the images, into out/awfy-sym/, with more native-image options
#   COUNTS=0 ./run.sh Awfy     # nothing counted: graal is plain Native Image, graal-ipo what a user would build; for timing builds
#   KILLS_TXT=0 ./run.sh Awfy  # graal-ipo counted, without kills.txt (which names every method)
#
# The images (ONLY, default "graal graal-ipo") are env.sh's: graal (Native Image, with COUNTS=1 the analysis loaded only to count),
# graal-ipo (kill sets), graal-ipo-bound (the upper bound, never sound, so an image that prints something else than the JVM is not
# a failure of the build). No image models concurrency: every lock and volatile access counts as ordering this thread with another.
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/env.sh"
source "$HERE/provenance.sh"

EXAMPLE=${1:?usage: run.sh <a class of examples/, or a program of programs/>}
PROGRAM="$HERE/programs/$(echo "$EXAMPLE" | tr '[:upper:]' '[:lower:]')"
NAME=$(echo "$EXAMPLE" | tr '[:upper:]' '[:lower:]')${LIE:+-lie}${TAG:+-$TAG}
OUT="$HERE/out/$NAME"
MAIN=$EXAMPLE
SOURCES=("$HERE/examples/$EXAMPLE.java")
# A whole program is every class outside the platform's packages; an example is its classes.
SCOPE="$EXAMPLE"
if [[ -x "$PROGRAM/build.sh" ]]; then
    SOURCES=()
    SCOPE=""
fi
MODES=(graal graal-ipo)
if [[ -n "${LIE:-}" ]]; then
    MODES=(graal-ipo)
fi
if [[ -n "${ONLY:-}" ]]; then
    read -r -a MODES <<< "$ONLY"
fi
read -r -a EXTRA_OPTIONS <<< "${EXTRA:-}"
for mode in "${MODES[@]}"; do
    check_image "$mode" || exit 2
done

rm -rf "$OUT"
mkdir -p "$OUT/classes"
provenance "$OUT"  # which code made this: OUT/provenance.txt
if [[ -x "$PROGRAM/build.sh" ]]; then
    PATH="$GRAALVM/bin:$PATH" "$PROGRAM/build.sh" "$OUT/classes"  # it compiles with the javac on the path
else
    "$GRAALVM/bin/javac" -d "$OUT/classes" "${SOURCES[@]}"
fi
# What a program prints and how it exits. A run that takes longer than RUN_TIMEOUT seconds (default 300) is stopped and exits with
# 124: a wrong optimization can make a loop endless.
run() {
    local status=0
    timeout "${RUN_TIMEOUT:-300}" "$@" 2> /dev/null || status=$?
    echo "exit $status"
}
run "$GRAALVM/bin/java" -cp "$OUT/classes" "$MAIN" > "$OUT/jvm.txt"

for mode in "${MODES[@]}"; do
    mkdir -p "$OUT/$mode"
    # The side-effect analysis is a feature of this tree's image builder (SideEffectAnalysisFeature), switched on and configured
    # with the image's options (env.sh).
    image_options "$mode" "$OUT/$mode" "$SCOPE"
    start=$(date +%s)
    if ! "$GRAALVM/bin/native-image" \
            -J--upgrade-module-path="$COMPILER" \
            -cp "$OUT/classes" -EHOME -EPATH \
            -H:+UnlockExperimentalVMOptions ${IMAGE_OPTIONS[@]+"${IMAGE_OPTIONS[@]}"} \
            -H:-AOTTrivialInline "${EXTRA_OPTIONS[@]}" \
            "$MAIN" -o "$OUT/$mode/$NAME" > "$OUT/$mode.log" 2>&1; then
        tail -40 "$OUT/$mode.log"
        exit 1
    fi
    run "$OUT/$mode/$NAME" > "$OUT/$mode/output.txt"
    if cmp -s "$OUT/jvm.txt" "$OUT/$mode/output.txt"; then
        same="prints what the JVM prints"
    else
        same="prints $(tr '\n' ' ' < "$OUT/$mode/output.txt")instead of the JVM's $(tr '\n' ' ' < "$OUT/jvm.txt")"
    fi
    echo "$NAME, $mode: built in $(( $(date +%s) - start )) s, $same"
done
