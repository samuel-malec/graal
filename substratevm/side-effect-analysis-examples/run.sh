#!/usr/bin/env bash
# Builds an example of this folder as two native images with `mx native-image`, runs both, checks that they print what
# the JVM prints, and shows side by side what Graal left of the example's methods:
#
#   graal      the side-effect analysis on, but no call narrowed: every call kills any() (Graal as it is)
#   graal-ipo  every call narrowed to its kill set: the fields and array kinds its callees may write
#   graal-ipo-exc  graal-ipo with the exception model: calls on an object no other thread can see yet
#              (constructor calls, calls on a new exception) get second kill sets (IMAGES=... to build it)
#
#   ./run.sh forwarding/AcrossCall.java   # one example (a file, or the class name forwarding.AcrossCall)
#   ./run.sh show forwarding.AcrossCall   # only show an example built before (instant)
#   ./run.sh package forwarding           # every example of a package, one summary line each
#   ./run.sh list                         # every example, with the first line of its comment
#   ./run.sh lie                          # the control: a false kill set must change what demo.WritingCall prints
#   ./run.sh queens                       # AWFY at -O3 in both images, and Queens timed
#
# Settings: IMAGES="stock graal graal-ipo" adds the stock image (the analysis off); OPT=-O3 another optimization level;
# DUMP=1 sends the example's graphs to IGV (start `mx igv` first); TREE=<graal tree> builds with another tree.
# The images, counts.txt (what Graal left, per method) and kills.txt (each method's kill set) go to out/<example>/<image>/.
# The examples come from the explicit-effects prototype; their comments still speak of the token form in places.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TREE=${TREE:-$(dirname "$(dirname "$HERE")")}
export JAVA_HOME=${JAVA_HOME:-$HOME/.mx/jdks/labsjdk-ce-latest-jvmci-25.4-b23_amd64}
GRAALVM=$TREE/sdk/latest_graalvm_home  # the GraalVM `mx build` made in substratevm: its java and javac
PYTHON=${PYTHON:-python3}
COUNTS=$TREE/side-effect-analysis/evaluation/counts.py
read -r -a IMAGE_LIST <<< "${IMAGES:-graal graal-ipo}"

bold() { printf '\n\033[1m%s\033[0m\n' "$*"; }

# forwarding/AcrossCall.java (from anywhere) or forwarding.AcrossCall -> forwarding.AcrossCall
class_of() {
    local name=$1
    if [[ $name == *.java ]]; then
        name=$(realpath "$name")
        name=${name#"$HERE"/}
        name=${name%.java}
        name=${name//\//.}
    fi
    echo "$name"
}
source_of() { echo "$HERE/${1//.//}.java"; }
out_of() { echo "$HERE/out/$(echo "$1" | tr '[:upper:].' '[:lower:]-')"; }
title_of() {
    sed -n '/^\/\*\*/,/\*\//p' "$(source_of "$1")" | sed -n '2p' | sed 's/^ \* //; s/{@[a-z]* \([^}]*\)}/\1/g'
}

# The native-image options of each image. -H:-AOTTrivialInline keeps the example's small methods apart, so that
# counts.txt shows each one; PROGRAM is the class-name prefix whose methods are narrowed and counted.
options_of() {
    local image=$1 out=$2
    local analysis=(-H:+UnlockExperimentalVMOptions -H:+SideEffectAnalysis -H:SideEffectAnalysisProgram="$PROGRAM"
                    -H:SideEffectAnalysisOutput="$out" -H:SideEffectAnalysisLabel="$image")
    case $image in
        stock)     ;;
        graal)     echo "${analysis[@]}" -H:-SideEffectAnalysisNarrowCalls ;;
        graal-ipo) echo "${analysis[@]}" -H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=build \
                        -H:+SideEffectAnalysisWriteKillSets ${LIE:+-H:SideEffectAnalysisClaimWritesNothing=$LIE} ;;
        graal-ipo-exc) echo "${analysis[@]}" -H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=build \
                        -H:+SideEffectAnalysisWriteKillSets -H:+SideEffectAnalysisExceptionModel ;;
        *)         echo "error: unknown image $image (stock, graal, graal-ipo, graal-ipo-exc)" >&2; exit 2 ;;
    esac
}

# What a program prints and how it exits; a wrong optimization can make a loop endless, so a run stops after 300 s.
run_program() {
    local status=0
    timeout "${RUN_TIMEOUT:-300}" "$@" 2> /dev/null || status=$?
    echo "exit $status"
}

# build <main class> <out> <classpath> [native-image options for every image]: every image of IMAGE_LIST, run and checked.
build() {
    local main=$1 out=$2 classpath=$3
    shift 3
    run_program "$GRAALVM/bin/java" -cp "$classpath" "$main" ${ARGS:-} > "$out/jvm.txt"
    for image in "${IMAGE_LIST[@]}"; do
        mkdir -p "$out/$image"
        local options
        read -r -a options <<< "$(options_of "$image" "$out/$image")"
        local dump=()
        [[ -z ${DUMP:-} ]] || dump=(-H:Dump=:2 -H:PrintGraph=Network -H:MethodFilter="${main##*.}.*")
        local start=$SECONDS
        if ! (cd "$TREE/substratevm" && mx native-image -cp "$classpath" "${options[@]}" -H:-AOTTrivialInline ${OPT:-} \
                "$@" "${dump[@]}" "$main" -o "$out/$image/image") > "$out/$image.log" 2>&1; then
            tail -30 "$out/$image.log"
            echo "error: the $image image did not build (log: $out/$image.log)" >&2
            return 1
        fi
        run_program "$out/$image/image" ${ARGS:-} > "$out/$image/output.txt"
        if cmp -s "$out/jvm.txt" "$out/$image/output.txt"; then
            echo "$image: built in $((SECONDS - start)) s, prints what the JVM prints"
        else
            echo "$image: built in $((SECONDS - start)) s, prints $(tr '\n' ' ' < "$out/$image/output.txt")instead of the JVM's $(tr '\n' ' ' < "$out/jvm.txt")"
        fi
    done
}

example() {
    local example=$1 out
    [[ -f $(source_of "$example") ]] || { echo "error: no example $example ($(source_of "$example")); ./run.sh list shows them" >&2; exit 2; }
    out=$(out_of "$example")${LIE:+-lie}
    rm -rf "$out"
    mkdir -p "$out/classes"
    "$GRAALVM/bin/javac" -nowarn -d "$out/classes" "$(source_of "$example")"
    PROGRAM=$example build "$example" "$out" "$out/classes"
}

# The methods of one class in a counts.txt: the method's line, the counts under it, and the kill set of each narrowed call.
methods_of() {
    awk -v class="$1" '/^[^ ]/ { keep = index($0, class ".") == 1 || index($0, class "$") == 1 } keep' "$2"
}

show() {
    local example=$1 out
    out=$(out_of "$example")
    for image in graal graal-ipo; do
        [[ -f $out/$image/counts.txt ]] || { echo "error: no $out/$image/counts.txt (./run.sh $example builds it)" >&2; exit 1; }
    done
    bold "What it prints: JVM $(head -1 "$out/jvm.txt"), graal $(head -1 "$out/graal/output.txt"), graal-ipo $(head -1 "$out/graal-ipo/output.txt")"
    bold "graal: what Graal left of $example's methods (every call kills any)"
    methods_of "$example" "$out/graal/counts.txt"
    bold "graal-ipo: the same with kill sets (each \"kills\" line is a narrowed call; a call not listed still kills any)"
    methods_of "$example" "$out/graal-ipo/counts.txt"
    bold "kills.txt: the kill set of each of $example's methods (nothing, the locations it may write, or any)"
    awk -F'\t' -v class="$example" 'index($1, class ".") == 1 || index($1, class "$") == 1 {
        printf "  %-70s %s\n", $1, ($2 == "" ? "nothing" : $2) }' "$out/graal-ipo/kills.txt"
    bold "Loads, stores and calls left, graal against graal-ipo"
    "$PYTHON" "$COUNTS" "$out/graal/counts.txt" "$out/graal-ipo/counts.txt"
    if [[ -f $out/graal-ipo-exc/counts.txt ]]; then
        bold "graal-ipo-exc: with the exception model (prints $(head -1 "$out/graal-ipo-exc/output.txt"))"
        methods_of "$example" "$out/graal-ipo-exc/counts.txt"
        bold "graal-ipo-exc: the example's kill sets, and the second ones ([unpublished]) of the constructors it calls"
        awk -F'\t' -v class="$example" 'index($1, class ".") == 1 || index($1, class "$") == 1 || ($1 ~ /<init>.*\[unpublished\]/ && $1 ~ /^java\.lang\.(Throwable|Exception|RuntimeException|IllegalStateException)\./) {
            printf "  %-70s %s\n", $1, ($2 == "" ? "nothing" : $2) }' "$out/graal-ipo-exc/kills.txt"
        grep '^# exception model' "$out/graal-ipo-exc/timings.txt" | sed 's/^# /  /'
        bold "Loads, stores and calls left, graal-ipo against graal-ipo-exc"
        "$PYTHON" "$COUNTS" "$out/graal-ipo/counts.txt" "$out/graal-ipo-exc/counts.txt"
    fi
}

for file in "$GRAALVM/bin/java" "$COUNTS"; do
    [[ -e $file ]] || { echo "error: missing $file (build the tree: mx build in $TREE/substratevm)" >&2; exit 1; }
done

case ${1:-} in
    "" | -h | --help)
        sed -n '2,20p' "$0" | sed 's/^# \{0,1\}//'
        ;;
    list)
        for dir in "$HERE"/*/; do
            package=$(basename "$dir")
            [[ $package != out ]] || continue
            bold "$package"
            for file in "$dir"*.java; do
                name=$package.$(basename "$file" .java)
                printf '  %-40s %s\n' "$name" "$(title_of "$name")"
            done
        done
        ;;
    show)
        show "$(class_of "${2:?usage: run.sh show <example>}")"
        ;;
    package)
        package=${2:?usage: run.sh package <package>}
        [[ -d $HERE/$package ]] || { echo "error: no package $package here" >&2; exit 2; }
        summary=()
        for file in "$HERE/$package"/*.java; do
            name=$package.$(basename "$file" .java)
            bold "== $name"
            if ! example "$name"; then
                summary+=("$name: did not build")
                continue
            fi
            out=$(out_of "$name")
            same=$(cmp -s "$out/jvm.txt" "$out/graal-ipo/output.txt" && echo "same output" || echo "OUTPUT DIFFERS")
            loads=$("$PYTHON" "$COUNTS" "$out/graal/counts.txt" "$out/graal-ipo/counts.txt" | tail -1 | sed -n 's/.*\(loads [-+].*\)/\1/p')
            summary+=("$name: ${loads:-no change in loads}, $same")
        done
        bold "Summary of $package, graal-ipo against graal (./run.sh show <example> for one)"
        printf '  %s\n' "${summary[@]}"
        ;;
    lie)
        bold "== The control: claim that demo.WritingCall.countInto writes nothing (it writes Counter.value)"
        echo "A false kill set lets Graal return the value from before the call: graal-ipo must print less than the JVM."
        IMAGE_LIST=(graal-ipo)
        LIE='demo.WritingCall.countInto(Ldemo/WritingCall$Counter;Ldemo/WritingCall$Link;)V' example demo.WritingCall
        ;;
    queens)
        bold "== AWFY at -O3 with trivial inlining (as a user builds it), graal and graal-ipo"
        out=$HERE/out/awfy
        rm -rf "$out"
        mkdir -p "$out"
        PATH="$GRAALVM/bin:$PATH" "$TREE/side-effect-analysis/programs/awfy/build.sh" "$out/classes"
        # PROGRAM empty: the program is every class outside the JDK, Native Image and Graal.
        OPT="-O3 -H:+AOTTrivialInline" PROGRAM="" build Awfy "$out" "$out/classes"
        bold "Queens.placeQueen: in graal-ipo, the four field loads leave the loop"
        for image in graal graal-ipo; do
            awk '/^[^ ]/ { keep = index($0, "Queens.placeQueen(") == 1 } keep' "$out/$image/counts.txt"
        done
        bold "Queens timed (median ms per iteration, graal first; a laptop is noisier than the benchmark machine)"
        "$PYTHON" "$TREE/side-effect-analysis/programs/awfy/time.py" --image graal="$out/graal/image" \
            --image graal-ipo="$out/graal-ipo/image" --benchmark Queens --runs "${RUNS:-3}" --iterations "${ITERATIONS:-10}"
        ;;
    *)
        name=$(class_of "$1")
        bold "== $name: $(title_of "$name")"
        example "$name"
        show "$name"
        ;;
esac
