#!/usr/bin/env bash
# The control for a Barista application whose image does not start or whose build fails: the same bundle applied by the same builder with the
# analysis loaded but narrowing nothing (graal counted, in graal-counted/) and without it (graal, plain Native Image), into
# out/barista-control/<app>-r1/<image>/, the layout barista_run.py reads with --builds and --configs.
#
#   side-effect-analysis/frameworks/barista-control.sh spring-hello-world dropwizard-hello-world
#   python3 side-effect-analysis/frameworks/barista_run.py --builds side-effect-analysis/out/barista-control --configs graal-counted,graal --rounds 1 --apps spring-hello-world
#
# The builder is the one of the graal tree now, which need not be the one of the builds the control is for: both arms are built here, so the pair
# differs in the feature only. The assets are in $BARISTA (default ~/eval/barista), as for barista.sh.
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/../env.sh"
source "$HERE/provenance.sh"
source "$SCRIPTS/frameworks/bundle.sh"
set +e
BARISTA=${BARISTA:-$HOME/eval/barista}

for app in "$@"; do
    nib="$BARISTA/$app/$app.nib"
    [[ -f $nib ]] || { echo "error: missing $nib" >&2; continue; }
    out="$HERE/out/barista-control/$app-r1"
    echo "$(date +%T) $app"
    COUNTS=1 build_bundle graal "$nib" "$out/graal-counted"
    COUNTS=0 build_bundle graal "$nib" "$out/graal"
done
echo "$(date +%T) done"
