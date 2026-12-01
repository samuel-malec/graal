#!/usr/bin/env bash
# What the side-effect analysis costs on a large program: javac, the JDK's com.sun.tools.javac.Main, as `mx javac-image` builds it
# (37,854 reachable methods). Each configuration is built REPEATS times, one build at a time, the configurations taking turns. Each
# image compiles examples/LoadStoreElimination.java, whose classes must print what the JDK's own javac's classes print. Builds go to
# out/javac-cost-<config>-r<k>/, as cost.sh's do, so that cost.py reads them.
#
#   evaluation/cost-javac.sh                                       # 3 rounds of graal and fields
#   REPEATS=1 CONFIGS="stock graal fields none" evaluation/cost-javac.sh
#   KILLS_TXT=0 evaluation/cost-javac.sh                          # fields without kills.txt, for timing
#
# The configurations are run.sh's: stock (the feature off), graal, fields, none. javac's classes are under com.sun., which isn't
# the program by default: the builds name them.
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/../env.sh"
source "$HERE/provenance.sh"

REPEATS=${REPEATS:-3}
read -r -a CONFIGS <<< "${CONFIGS:-graal fields}"
JDK=${JAVA_HOME:-$HOME/.mx/jdks/labsjdk-ce-latest-jvmci-25.4-b23_amd64}
if [[ -d "$JDK/jmods" ]]; then
    SYSTEM=(-Djava.home= --system none -p "$JDK/jmods")  # as Graal's gate runs the image
else
    SYSTEM=(--system "$JDK")
fi
LOAD_STORE_ELIMINATION="$HERE/examples/LoadStoreElimination.java"
REFERENCE="$HERE/out/javac-reference"
rm -rf "$REFERENCE" && mkdir -p "$REFERENCE/classes"
"$JDK/bin/javac" -d "$REFERENCE/classes" "$LOAD_STORE_ELIMINATION"
"$JDK/bin/java" -cp "$REFERENCE/classes" LoadStoreElimination > "$REFERENCE/output.txt" 2>&1

build() {  # configuration, round
    local config=$1 round=$2 flags=()
    local dir="$HERE/out/javac-cost-$config-r$round"
    local feature=(-H:+UnlockExperimentalVMOptions -H:+SideEffectAnalysis -H:SideEffectAnalysisProgram=com.sun.tools.javac
                   -H:SideEffectAnalysisOutput="$dir/$config")
    case $config in
        stock)  feature=() ;;
        graal)  flags=(-H:-SideEffectAnalysisNarrowCalls) ;;
        fields) flags=(-H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=build)
                [[ ${KILLS_TXT:-1} == 0 ]] || flags+=(-H:+SideEffectAnalysisWriteKillSets) ;;
        none)   flags=(-H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=none) ;;
        *) echo "unknown configuration $config (stock, graal, fields, none)" >&2; exit 1 ;;
    esac
    rm -rf "$dir" && mkdir -p "$dir/$config"
    provenance "$dir"
    local start=$SECONDS
    if ! mx -p "$G/substratevm" javac-image "${feature[@]}" "${flags[@]}" > "$dir/$config.log" 2>&1; then
        tail -30 "$dir/$config.log"
        exit 1
    fi
    # mx puts the image in its own build directory, whatever the output path: keep a copy.
    local image
    image=$(grep -oE '/[^ ]*/javac \(executable' "$dir/$config.log" | cut -d' ' -f1)
    cp "$image" "$dir/$config/javac"
    local same="compiles LoadStoreElimination as the JDK's javac does"
    mkdir -p "$dir/$config/classes"
    if ! "$dir/$config/javac" -proc:none "${SYSTEM[@]}" -d "$dir/$config/classes" "$LOAD_STORE_ELIMINATION" > "$dir/$config/javac.txt" 2>&1; then
        same="FAILED to compile LoadStoreElimination: $(head -c 300 "$dir/$config/javac.txt")"
    elif ! "$JDK/bin/java" -cp "$dir/$config/classes" LoadStoreElimination 2>&1 | cmp -s - "$REFERENCE/output.txt"; then
        same="compiled LoadStoreElimination DIFFERENTLY: its classes print something else"
    fi
    echo "javac-cost-$config-r$round: built in $((SECONDS - start)) s, $same"
}

for round in $(seq 1 "$REPEATS"); do
    for config in "${CONFIGS[@]}"; do
        build "$config" "$round"
    done
done
"$PYTHON" "$SCRIPTS/evaluation/cost.py" "$HERE/out" javac
