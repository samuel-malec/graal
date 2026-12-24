#!/usr/bin/env bash
# Spring PetClinic, the Native Image bundle that Graal's benchmark suite ships (spring-petclinic-3.0.1-SNAPSHOT.nib, made in 2023),
# built with the side-effect analysis, one image per configuration, into out/petclinic/<config>/. The bundle is applied with this
# builder; two things it needs that the 2023 builder did not: JMX support (--enable-monitoring=jmxserver) and four registrations
# for reflection (petclinic/reachability-metadata.json, found by petclinic/add-missing-registrations.py: build, run, read what the
# image says it lacks). Every configuration gets both, so the images differ only in what the analysis does.
#
#   side-effect-analysis/frameworks/petclinic.sh graal graal-ipo
#   COUNTS=0 TAG=r1 side-effect-analysis/frameworks/petclinic.sh graal graal-ipo   # one timing round of several: out/petclinic-r1/
#
# The images are env.sh's.
#
# The assets are in $PETCLINIC (default ~/eval/petclinic: app/*.nib, workloads/, wrk/, copied from ~/.mx/cache on the laptop).
# petclinic_load.py then starts the images and measures them under load.
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/../env.sh"
source "$HERE/provenance.sh"
source "$SCRIPTS/frameworks/bundle.sh"
set +e
PETCLINIC=${PETCLINIC:-$HOME/eval/petclinic}
NIB=$(ls "$PETCLINIC"/app/*.nib)
OUT="$HERE/out/petclinic${TAG:+-$TAG}"  # TAG: one round of several, out/petclinic-<TAG>/
mkdir -p "$OUT"
[[ $# -gt 0 ]] || { echo "usage: petclinic.sh <graal|graal-ipo|graal-ipo-bound>…" >&2; exit 2; }

# One after the other: builds side by side slow each other down (five at once took 4 to 53 minutes), so their times mean nothing
for config in "$@"; do
    build_bundle "$config" "$NIB" "$OUT/$config" --enable-monitoring=jmxserver -H:ConfigurationFileDirectories="$SCRIPTS/frameworks/petclinic"
done
