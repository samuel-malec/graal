#!/usr/bin/env bash
# Mirror this graal tree (the fork and these scripts) to pontos04, so that what runs there is what is here: a file removed here is
# removed there too, what git ignores (out/, mxbuild/, caches), here or there, is neither sent nor deleted (so this tree need not be
# built for its sync to leave the build there alone), and the tree gets a stamp, .synced-from,
# saying which commit it was made from and a hash of what differs from that commit. provenance.sh writes the stamp next to every
# run's output, so a number traces to a code state even when the state was not committed.
#
#   side-effect-analysis/sync-pontos.sh --dry-run     # what would be copied and removed
#   side-effect-analysis/sync-pontos.sh               # do it
#
# REMOTE (default pontos04.fi.muni.cz) and TARGET (default graal-interprocedural, in the remote home) say where.
# After the sources changed: ssh pontos04.fi.muni.cz 'cd ~/graal-interprocedural/substratevm && mx build' (the builder jars the runs
# use), and `mx build --dependencies GRAAL` in compiler/ when the compiler changed.
#
# Files are compared by content (--checksum), and times are not copied (-rlpgoD is -a without -t): a file whose content is the same
# is left alone, with its time there, and a changed file gets the time of the copy. So a checkout, merge or restore here, which
# rewrites the times of files whose content does not change, does not make the sources there look newer than the builder
# (provenance.sh's warning). Every line rsync itemizes is counted, none is hidden.
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
G="$(dirname "$HERE")"
source "$HERE/provenance.sh"
REMOTE=${REMOTE:-pontos04.fi.muni.cz}
TARGET=${TARGET:-graal-interprocedural}
DRY=()
for argument in "$@"; do
    case $argument in
        --dry-run) DRY=(--dry-run) ;;
        *) echo "usage: sync-pontos.sh [--dry-run]" >&2; exit 2 ;;
    esac
done

echo "== $G -> $REMOTE:$TARGET ${DRY[*]}"
ignored=$(mktemp)
there=$(mktemp)
trap 'rm -f "$ignored" "$there"' EXIT
git -C "$G" ls-files --others --ignored --exclude-standard --directory | sed 's|^|/|' > "$ignored"
# What git ignores over there too: the builds there leave files (mx's output, the IDE's) that need not exist here, and a path git
# ignores is neither sent nor deleted, by this tree's .gitignore rules. A path git tracks is never left out, even if a rule matches it.
ssh "$REMOTE" "cd '$TARGET' 2> /dev/null && find . -mindepth 1 \( -name mxbuild -o -name .git \) -prune -o \( -type d -printf '%P/\n' -o -printf '%P\n' \)" \
    | git -C "$G" check-ignore --no-index --stdin > "$there" || true
git -C "$G" ls-files | "${PYTHON:-python3}" -c '
import sys
tracked = set(sys.stdin.read().splitlines())
prefixes = {p[: i + 1] for p in tracked for i, c in enumerate(p) if c == "/"}
for path in open(sys.argv[1]).read().splitlines():
    if path not in tracked and path not in prefixes:
        print("/" + path)
' "$there" >> "$ignored"
echo "   left alone as ignored: $(grep -c . "$ignored") paths ($(grep -c . "$there") found there by the rules)"
# Directories are never removed there (P */): git holds no empty directory, and mx makes some (include/, resources/) that its build
# expects; a directory emptied here stays there as an empty one.
changes=$(rsync -rlpgoD --checksum --delete --itemize-changes "${DRY[@]}" --filter='H __pycache__/' --filter='H *.pyc' --filter='P */' \
    --exclude-from="$ignored" --exclude='/.git' --exclude='.git' --exclude='.idea/' --exclude='mxbuild/' --exclude='latest_graalvm_home' \
    --exclude='.mx.*' --exclude='.synced-from' "$G/" "$REMOTE:$TARGET/") || { echo "rsync failed" >&2; exit 1; }
echo "$changes" | grep 'deleting' | sed 's/^/   /'
echo "   $(grep -c '^<f' <<< "$changes") files copied (new or changed), $(grep -c 'deleting' <<< "$changes") removed," \
     "$(grep -c '^c' <<< "$changes") directories or links made, $(grep -c '^\.' <<< "$changes") other lines (attributes only)"
grep '^<f' <<< "$changes" | sed -n 1,40p | sed 's/^/   changed: /'
grep '^\.' <<< "$changes" | sed -n 1,10p | sed 's/^/   attributes: /'
if [[ ${#DRY[@]} -eq 0 ]]; then
    { echo "synced: $(date -Is) from $(hostname):$G"; code_stamp "$G"; } | ssh "$REMOTE" "cat > $TARGET/.synced-from"
    echo "   stamp: $(code_stamp "$G" | sed -n 1,2p | tr '\n' ' ')"
fi
