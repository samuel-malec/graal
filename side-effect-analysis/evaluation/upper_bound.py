"""The most loads that more precise kill sets could remove, next to what `graal-ipo` removes: the loads Graal leaves in the program's methods in the
image whose calls kill nothing (`-H:SideEffectAnalysisKillSets=none`, never sound), in the `graal-ipo` image and in the `graal` image of the same program.

Usage:
    python3 side-effect-analysis/evaluation/upper_bound.py awfy=out/awfy-ub/graal/counts.txt,out/awfy-ub/graal-ipo/counts.txt,out/awfy-ub/graal-ipo-bound/counts.txt \\
        petclinic=out/upper-bound/petclinic/graal/graal/counts.txt,out/upper-bound/petclinic/graal-ipo/graal-ipo/counts.txt,out/upper-bound/petclinic/graal-ipo-bound/graal-ipo-bound/counts.txt

Each argument is a name and the counts.txt of the three images, `graal`, `graal-ipo` and `graal-ipo-bound`, in that order. The table has one row per program:
the loads (and those in loops) of each image, the change of `graal-ipo` and of `graal-ipo-bound` against `graal`, and the share of the bound that `graal-ipo` reaches
(its removed loads over those the bound removes). If `graal-ipo-bound` leaves about as many loads as `graal-ipo`, no more precise analysis can pay on the program;
if far fewer, there is headroom. The images of `graal-ipo-bound` are never run: the bound is only counted.
"""

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from counts import Counts, read, total


def change(base: int, now: int) -> str:
    return f"{now:,} ({100 * (now - base) / base:+.1f}%)" if base else f"{now:,}"


def row(name: str, graal: Counts, ipo: Counts, bound: Counts) -> str:
    removed_by_bound = graal.loads - bound.loads
    share = f"{100 * (graal.loads - ipo.loads) / removed_by_bound:.0f}%" if removed_by_bound > 0 else "-"
    return (f"{name:22} {graal.loads:>9,} {change(graal.loads, ipo.loads):>18} {change(graal.loads, bound.loads):>18} {share:>7}   "
            f"{graal.loop_loads:>7,} {ipo.loop_loads:>7,} {bound.loop_loads:>7,}   {graal.calls:>8,} {ipo.calls:>8,} {bound.calls:>8,}")


def common(graal: dict[str, Counts], ipo: dict[str, Counts], bound: dict[str, Counts]) -> tuple[Counts, Counts, Counts, int]:
    """The three images' totals over the methods all three compile: an image that inlines differently compiles other methods, and a total over
    all of them would then compare different sets."""
    names = set(graal) & set(ipo) & set(bound)
    return (total({m: graal[m] for m in names}), total({m: ipo[m] for m in names}), total({m: bound[m] for m in names}), len(names))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("programs", nargs="+", metavar="NAME=GRAAL,GRAAL_IPO,BOUND", help="a name and the counts.txt of the three images")
    args = parser.parse_args()
    print("every method an image compiles")
    print(f"{'program':22} {'graal':>9} {'graal-ipo, loads':>18} {'bound, loads':>18} {'share':>7}   {'in loops: graal':>7} {'ipo':>7} {'bound':>7}   {'calls: graal':>8} {'ipo':>8} {'bound':>8}")
    rows = []
    for spec in args.programs:
        name, _, paths = spec.partition("=")
        files = paths.split(",")
        if len(files) != 3:
            parser.error(f"{spec}: three counts.txt expected, graal, graal-ipo and graal-ipo-bound")
        graal, ipo, bound = (read(Path(f)) for f in files)
        rows.append((name, graal, ipo, bound))
        print(row(name, total(graal), total(ipo), total(bound)))
    print("\nthe methods all three images compile")
    print(f"{'program':22} {'methods':>8}   {'graal':>9} {'graal-ipo, loads':>18} {'bound, loads':>18} {'share':>7}   {'in loops: graal':>7} {'ipo':>7} {'bound':>7}")
    for name, graal, ipo, bound in rows:
        g, f, n, count = common(graal, ipo, bound)
        removed_by_bound = g.loads - n.loads
        share = f"{100 * (g.loads - f.loads) / removed_by_bound:.0f}%" if removed_by_bound > 0 else "-"
        print(f"{name:22} {count:>8}   {g.loads:>9,} {change(g.loads, f.loads):>18} {change(g.loads, n.loads):>18} {share:>7}   {g.loop_loads:>7,} {f.loop_loads:>7,} {n.loop_loads:>7,}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
