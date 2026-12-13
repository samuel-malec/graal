#!/usr/bin/env bash
# What the scripts in this directory need, sourced by each of them. The graal tree is the one this directory is in: the scripts build
# and measure the side-effect analysis of the same commit, so a result never mixes the scripts of one commit with the builder of
# another. GRAALVM_HOME is the GraalVM built from it (`mx build` in substratevm): its image builder carries the side-effect analysis
# (SideEffectAnalysisFeature).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"  # this directory; run.sh writes its images to $HERE/out
G="$(dirname "$HERE")"                                # the graal tree
REPO=$G                                               # the tree provenance.sh stamps
SCRIPTS=$HERE                                         # evaluation/, frameworks/, programs/
GRAALVM=${GRAALVM_HOME:-$G/sdk/latest_graalvm_home}
# The compiler with kill sets on invokes: built in the graal tree with `mx build --dependencies GRAAL` in compiler/, and put in place
# of the GraalVM's own.
COMPILER="$G/compiler/mxbuild/dists/graal.jar"
# The reports are Python 3.12 or later with nothing but the standard library: PYTHON=<interpreter> if python3 is older.
PYTHON=${PYTHON:-python3}

for file in "$GRAALVM/bin/native-image" "$COMPILER"; do
    if [[ ! -e "$file" ]]; then
        echo "error: missing $file (build the graal tree: mx build in substratevm, mx build --dependencies GRAAL in compiler)" >&2
        exit 1
    fi
done
if ! "$PYTHON" -c 'import sys; sys.exit(sys.version_info < (3, 12))' 2> /dev/null; then
    echo "warning: $PYTHON is not Python 3.12 or later, so the reports will fail (set PYTHON)" >&2
fi

# The images, the same in every script:
#   graal             Native Image as it is. With COUNTS=1 (the default) the side-effect analysis is loaded only to count what Graal
#                     leaves (counts.txt), narrowing nothing: the compiled code is the same, the build pays for the counting
#   graal-ipo         every call narrowed to the fields and array kinds its callees may write (kill sets worked out in the image
#                     builder). COUNTS=1 also counts, and writes kills.txt unless KILLS_TXT=0; COUNTS=0 counts nothing, for builds
#                     whose time is measured
#   graal-ipo-bound   every call narrowed to the VM's state only: an upper bound on what kill sets could free, never sound, built
#                     only to count, so always counted; its images are not run except for run.sh's own output check
#   graal-ipo-c       graal-ipo with the check oracle (branch c-oracle; measurement only, never sound): the checks named in the
#                     file SITES taken to pass, their exception paths removed (-H:CheckOracleSites); needs
#                     -H:+TrackNodeSourcePosition in EXTRA. Not in IMAGES: only built when named
# CHECK_LIST=<method name prefixes> lists the checks of those methods in checks.txt (-H:CheckOracleList), in any image that loads
# the analysis; it changes no code.
# Build times are measured with COUNTS=0, which makes graal plain Native Image and graal-ipo what a user would build; loads
# with COUNTS=1. Until 3 Dec 2026 the images were stock (now graal with COUNTS=0), graal (graal with COUNTS=1), fields
# (graal-ipo) and none (graal-ipo-bound), and older results keep those names.
IMAGES="graal graal-ipo graal-ipo-bound"

# Checks an image's name; an old name gets its new one.
check_image() {
    case $1 in
        graal|graal-ipo|graal-ipo-bound|graal-ipo-c) return 0 ;;
        stock)  echo "error: the image stock is now graal with COUNTS=0" >&2 ;;
        fields) echo "error: the image fields is now graal-ipo" >&2 ;;
        none)   echo "error: the image none is now graal-ipo-bound" >&2 ;;
        *)      echo "error: unknown image $1 ($IMAGES)" >&2 ;;
    esac
    return 1
}

# Sets the array IMAGE_OPTIONS to the native-image options of an image: image_options <image> <output directory of the analysis>
# [the program's class-name prefixes]. Empty for graal with COUNTS=0, which builds without the analysis.
image_options() {
    local image=$1 out=$2 program=${3:-}
    IMAGE_OPTIONS=()
    check_image "$image" || return 1
    local counts=${COUNTS:-1}
    [[ $image == graal-ipo-bound ]] && counts=1
    [[ $image == graal && $counts == 0 ]] && return 0
    IMAGE_OPTIONS=(-H:+UnlockExperimentalVMOptions -H:+SideEffectAnalysis -H:SideEffectAnalysisOutput="$out")
    [[ -z $program ]] || IMAGE_OPTIONS+=(-H:SideEffectAnalysisProgram="$program")
    case $image in
        graal)           IMAGE_OPTIONS+=(-H:-SideEffectAnalysisNarrowCalls) ;;
        graal-ipo|graal-ipo-c)
                         IMAGE_OPTIONS+=(-H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=build ${LIE:+"-H:SideEffectAnalysisClaimWritesNothing=$LIE"})
                         if [[ $counts == 0 ]]; then
                             IMAGE_OPTIONS+=(-H:-SideEffectAnalysisCountLoads)
                         elif [[ ${KILLS_TXT:-1} != 0 ]]; then
                             IMAGE_OPTIONS+=(-H:+SideEffectAnalysisWriteKillSets)
                         fi
                         # DIAGNOSE=1: also blockers.txt and any-calls.txt (measurement only, the same kill sets and code)
                         [[ ${DIAGNOSE:-0} == 0 ]] || IMAGE_OPTIONS+=(-H:+SideEffectAnalysisDiagnose)
                         # WHATIF=<prefixes>: these methods taken as harmless leaves, never sound, only counted (label graal-ipo-whatif)
                         [[ -z ${WHATIF:-} ]] || IMAGE_OPTIONS+=("-H:SideEffectAnalysisWhatIfHarmless=$WHATIF")
                         # EXC=1: the exception model (label graal-ipo-exc); EXC_VT=1 also assumes a virtual thread's carrier is fixed
                         [[ ${EXC:-0} == 0 ]] || IMAGE_OPTIONS+=(-H:+SideEffectAnalysisExceptionModel)
                         [[ ${EXC_VT:-0} == 0 ]] || IMAGE_OPTIONS+=(-H:+SideEffectAnalysisAssumeVirtualThreadMount) ;;
        graal-ipo-bound) IMAGE_OPTIONS+=(-H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=none) ;;
    esac
    if [[ $image == graal-ipo-c ]]; then
        if [[ -z ${SITES:-} || ! -f ${SITES:-} ]]; then
            echo "error: graal-ipo-c needs SITES, the file of checks to fold" >&2
            return 1
        fi
        IMAGE_OPTIONS+=(-H:CheckOracleSites="$(realpath "$SITES")" -H:SideEffectAnalysisLabel=graal-ipo-c)
    fi
    [[ -z ${CHECK_LIST:-} ]] || IMAGE_OPTIONS+=(-H:CheckOracleList="$CHECK_LIST")
}
