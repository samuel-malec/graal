#!/usr/bin/env bash
# Builds one example with `mx native-image`, with native-image's own output on the terminal, then runs the image.
# The graphs of the example's methods go to IGV (start it with `mx igv` first). If IGV isn't running, Graal writes them
# to out/native-image/<example>/<image>/graal_dumps/ instead, which IGV opens with File > Open.
#
#   ./native-image.sh demo/Forward.java                   # with kill sets (graal-ipo)
#   ./native-image.sh --graal demo/Forward.java           # the analysis on, no call narrowed: Graal as it is
#   ./native-image.sh --stock demo/Forward.java           # the plain builder, the analysis off
#   ./native-image.sh --no-dump demo/Forward.java         # without the graphs
#   ./native-image.sh demo/Forward.java -O3 --verbose     # anything after the file goes to native-image
#
# The image goes to out/native-image/<example>/<image>/image; with the analysis also counts.txt (what Graal left of each method)
# and, for graal-ipo, kills.txt (each method's kill set). ARGS="..." are passed to the program when it runs.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TREE=${TREE:-$(dirname "$(dirname "$HERE")")}
export JAVA_HOME=${JAVA_HOME:-$HOME/.mx/jdks/labsjdk-ce-latest-jvmci-25.4-b23_amd64}
GRAALVM=$TREE/sdk/latest_graalvm_home

image=graal-ipo
dump=1
while [[ ${1:-} == --* ]]; do
    case $1 in
        --graal) image=graal ;;
        --graal-ipo) image=graal-ipo ;;
        --stock) image=stock ;;
        --no-dump) dump= ;;
        *) echo "error: unknown option $1" >&2; exit 2 ;;
    esac
    shift
done
if [[ $# -lt 1 || ${1:-} != *.java ]]; then
    sed -n '2,13p' "$0" | sed 's/^# \{0,1\}//'
    exit 2
fi
file=$(realpath "$1")
shift

# demo/Forward.java -> the class demo.Forward
relative=${file#"$HERE"/}
class=${relative%.java}
class=${class//\//.}
simple=${class##*.}
out=$HERE/out/native-image/$(echo "$class" | tr '[:upper:].' '[:lower:]-')/$image  # apart from run.sh's out/<example>/
rm -rf "$out"
mkdir -p "$out/classes"
"$GRAALVM/bin/javac" -nowarn -d "$out/classes" "$file"

# -H:-AOTTrivialInline keeps the example's small methods apart, so each one gets its own graph and counts.txt line.
options=(-H:+UnlockExperimentalVMOptions -H:-AOTTrivialInline)
analysis=(-H:+SideEffectAnalysis -H:SideEffectAnalysisProgram="$class" -H:SideEffectAnalysisOutput="$out"
          -H:SideEffectAnalysisLabel="$image")
case $image in
    graal)     options+=("${analysis[@]}" -H:-SideEffectAnalysisNarrowCalls) ;;
    graal-ipo) options+=("${analysis[@]}" -H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=build
                         -H:+SideEffectAnalysisWriteKillSets) ;;
    stock)     ;;
esac
# Every compiled method of the example's classes (Forward and Forward$Link, ...), at dump level 2, to IGV on its
# default port 4445, falling back to files in out/.
if [[ -n $dump ]]; then
    options+=(-H:Dump=:2 -H:PrintGraph=Network -H:MethodFilter="$simple.*,$simple\$*.*" -H:DumpPath="$out/graal_dumps")
fi

command=(mx native-image -cp "$out/classes" "${options[@]}" "$@" "$class" -o "$out/image")
echo "+ (cd $TREE/substratevm && ${command[*]})"
(cd "$TREE/substratevm" && "${command[@]}")

echo
echo "+ $out/image ${ARGS:-}"
"$out/image" ${ARGS:-}
