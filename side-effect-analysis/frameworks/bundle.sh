# Applying a Native Image bundle (.nib) with the side-effect analysis, one image per configuration. Sourced by petclinic.sh,
# barista.sh and renaissance.sh, after env.sh and provenance.sh:
#
#   build_bundle <image> <bundle.nib> <output directory> [native-image options the bundle needs]
#
# builds <output directory>/app.output/default/<executable>, links it as <output directory>/image, and prints one line: the exit
# status, the build time and the size. The analysis' own files (kill sets, timings, counts) are in <output directory>/<configuration>/.
#
# The images are env.sh's: graal, graal-ipo, graal-ipo-bound; COUNTS=0 for builds whose time is measured, which makes graal plain
# Native Image. graal without the analysis is also the control that tells whether a failing build or image is ours.
#
# No image models concurrency: every lock and volatile access counts as ordering this thread with another.

build_bundle() {  # image, bundle, directory, options for native-image
    local config=$1 nib=$2 dir=$3 flags=()
    shift 3
    image_options "$config" "$dir/$config" || return 1
    flags=(${IMAGE_OPTIONS[@]+"${IMAGE_OPTIONS[@]}"})
    rm -rf "$dir" && mkdir -p "$dir"
    [[ ${#flags[@]} -eq 0 ]] || mkdir -p "$dir/$config"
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
