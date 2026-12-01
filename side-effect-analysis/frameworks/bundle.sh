# Applying a Native Image bundle (.nib) with the side-effect analysis, one image per configuration. Sourced by petclinic.sh,
# barista.sh and renaissance.sh, after env.sh and provenance.sh:
#
#   build_bundle <configuration> <bundle.nib> <output directory> [native-image options the bundle needs]
#
# builds <output directory>/app.output/default/<executable>, links it as <output directory>/image, and prints one line: the exit
# status, the build time and the size. The analysis' own files (kill sets, timings, counts) are in <output directory>/<configuration>/.
#
#   stock    the same bundle applied by the same builder without the feature: the control that tells whether a failing build or
#            image is ours, and what the feature costs when it narrows nothing
#   graal    the feature on, nothing narrowed: the baseline
#   fields   every call narrowed to what its callees write, the kill sets worked out in the image builder; with kills.txt
#            unless KILLS_TXT=0 (writing it names every method: leave it out of timing builds)
#   none     every call narrowed to the VM's state only: an upper bound on the loads kill sets could free, never sound
#
# No configuration models concurrency: every lock and volatile access counts as ordering this thread with another.

# Sets `flags` for a configuration; the caller declares it local.
configure() {
    case $1 in
        stock)  flags=() ;;
        graal)  flags=(-H:-SideEffectAnalysisNarrowCalls) ;;
        fields) flags=(-H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=build)
                [[ ${KILLS_TXT:-1} == 0 ]] || flags+=(-H:+SideEffectAnalysisWriteKillSets) ;;
        none)   flags=(-H:+SideEffectAnalysisNarrowCalls -H:SideEffectAnalysisKillSets=none) ;;
        *) echo "unknown configuration $1 (stock, graal, fields, none)" >&2; return 1 ;;
    esac
    [[ $1 == stock ]] || flags=(-H:+UnlockExperimentalVMOptions -H:+SideEffectAnalysis -H:SideEffectAnalysisOutput="$2" "${flags[@]}")
}

build_bundle() {  # configuration, bundle, directory, options for native-image
    local config=$1 nib=$2 dir=$3 flags=()
    shift 3
    configure "$config" "$dir/$config" || return 1
    rm -rf "$dir" && mkdir -p "$dir"
    [[ $config == stock ]] || mkdir -p "$dir/$config"
    provenance "$dir"
    cp "$nib" "$dir/app.nib"
    local start=$SECONDS
    ( cd "$dir" && "$GRAALVM/bin/native-image" -J--upgrade-module-path="$COMPILER" -EHOME -EPATH "$@" "${flags[@]}" \
        --bundle-apply=app.nib > "$dir/build.log" 2>&1 )
    local status=$?
    echo "$config: exit $status, built in $((SECONDS - start)) s, $(grep -o 'executable, [0-9.]*MiB' "$dir/build.log" | head -1)"
    local executable
    executable=$(find "$dir/app.output/default" -maxdepth 1 -type f -executable ! -name '*.so' ! -name '*.debug' 2> /dev/null | head -1)
    [[ -z $executable ]] || ln -sfn "$executable" "$dir/image"
    return $status
}
