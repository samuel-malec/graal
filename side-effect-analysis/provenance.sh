#!/usr/bin/env bash
# Which code made a result. Sourced by the scripts that build and run images (after env.sh):
#
#   provenance <directory>     writes <directory>/provenance.txt
#
# The graal tree's commit, how many files differ from it and a hash of the difference (a tree copied to pontos04 by sync-pontos.sh
# has no history of its own: it says what it was copied from, in .synced-from). Then the builder the images came from, and a warning
# if sources are newer than the builder's jars, which means the images may lack the changes made since: rebuild with mx.

# The stamp of a tree: the commit, and a hash of the uncommitted changes (tracked files' diff, untracked files' content).
code_stamp() {
    local tree=$1
    echo "commit: $(git -C "$tree" rev-parse HEAD) ($(git -C "$tree" rev-parse --abbrev-ref HEAD)) $(git -C "$tree" log -1 --format=%s)"
    echo "uncommitted: $(git -C "$tree" diff HEAD --name-only | wc -l) tracked files changed, $(git -C "$tree" ls-files --others --exclude-standard | wc -l) untracked"
    echo "diff-sha256: $( { git -C "$tree" diff HEAD; git -C "$tree" ls-files --others --exclude-standard -z | (cd "$tree" && xargs -0 -r sha256sum); } | sha256sum | cut -d' ' -f1)"
}

# Sources newer than a jar: how many, and the first three. The time only says that a source may have changed after the build; a sync
# that copies by content (sync-pontos.sh) gives a file a new time only when its content changed.
newer_than() {  # jar, what to rebuild, source directories
    local jar=$1 rebuild=$2 newer
    shift 2
    newer=$(find "$@" -name '*.java' -newer "$jar" 2> /dev/null)
    [[ -n $newer ]] || return 0
    echo "WARNING: $(wc -l <<< "$newer") of the fork's sources are newer than $(basename "$jar"), so the images may lack those changes ($rebuild); the first three:"
    head -n 3 <<< "$newer" | sed 's/^/    /'
}

provenance() {
    local dir=$1 compiler jar
    mkdir -p "$dir"
    {
        echo "recorded: $(date -Is) on $(hostname)"
        if [[ -f $G/.synced-from ]]; then
            echo "graal tree, a copy made by sync-pontos.sh ($G):"
            sed 's/^/    /' "$G/.synced-from"
        elif git -C "$G" rev-parse HEAD > /dev/null 2>&1; then
            echo "graal tree ($G):"
            code_stamp "$G" | sed 's/^/    /'
        else
            echo "graal tree ($G): no history and no stamp"
        fi
        echo "builder: $(readlink -f "$GRAALVM")"
        compiler=$(readlink -f "$COMPILER")  # a link into mxbuild
        for jar in "$GRAALVM/lib/svm/builder/svm.jar" "$GRAALVM/lib/svm/builder/pointsto.jar" "$compiler"; do
            [[ -e $jar ]] && echo "    $(basename "$jar"): built $(date -r "$jar" -Is), $(stat -c %s "$jar") bytes"
        done
        newer_than "$GRAALVM/lib/svm/builder/svm.jar" "mx build in substratevm" "$G/substratevm/src"
        newer_than "$compiler" "mx build --dependencies GRAAL in compiler" "$G/compiler/src/jdk.graal.compiler/src"
    } > "$dir/provenance.txt"
}
