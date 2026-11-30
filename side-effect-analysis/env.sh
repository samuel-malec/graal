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
