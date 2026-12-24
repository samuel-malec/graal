"""What the loads in counts.txt lost while it named methods by their short name (until 1 Dec 2026): methods that share one (a
bridge method and the method it bridges to, which differ only in the return type; classes or parameter types of one simple
name in two packages) shared a line, which counted only the method compiled last. Builds since then name every method as
kills.txt does and list the short names several methods share in short-names.txt, so one build shows both namings.

Usage:
    python3 side-effect-analysis/evaluation/short_names.py petclinic=out/petclinic-r1/graal/graal,out/petclinic-r1/graal-ipo/graal-ipo
    python3 side-effect-analysis/evaluation/short_names.py javac=out/javac-cost-graal-r1/graal,out/javac-cost-graal-ipo-r1/graal-ipo scrabble=...

Each argument is a program's name and its graal and graal-ipo image directories, each with counts.txt and short-names.txt. For
each image: the methods and loads counts.txt lists, the short names that stand for several methods, those methods and their
loads, and what a build with short names would have left out of the loads: one method per short name was counted, whichever was
compiled last, so between the loads of all but the largest and of all but the smallest. Then graal-ipo against graal: the change
in the loads with every method counted, and the range a build with short names could have shown instead.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path

import counts


@dataclass
class Image:
    methods: int
    loads: int
    short_names: int  # short names that stand for several methods
    sharing: int  # the methods they stand for
    sharing_loads: int
    least_left_out: int  # loads left out had the method with the most loads of each short name been counted
    most_left_out: int  # ... the one with the fewest

    def __add__(self, other: "Image") -> "Image":
        return Image(*(a + b for a, b in zip(vars(self).values(), vars(other).values())))


def read(directory: Path) -> Image:
    methods = counts.read(directory / "counts.txt")
    groups: dict[str, list[str]] = {}
    for line in (directory / "short-names.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            short, name = line.split("\t")
            groups.setdefault(short, []).append(name)
    sharing = sharing_loads = least = most = 0
    for short, names in groups.items():
        missing = [name for name in names if name not in methods]
        if missing:
            raise SystemExit(f"{directory}: short-names.txt names {missing[0]} for {short}, which counts.txt does not list")
        loads = [methods[name].loads for name in names]
        sharing += len(loads)
        sharing_loads += sum(loads)
        least += sum(loads) - max(loads)
        most += sum(loads) - min(loads)
    return Image(len(methods), counts.total(methods).loads, len(groups), sharing, sharing_loads, least, most)


def row(program: str, label: str, image: Image) -> str:
    share = f"{image.least_left_out / image.loads:.2%}-{image.most_left_out / image.loads:.2%}" if image.loads else "-"
    return (f"{program:24} {label:6} {image.methods:>8} {image.loads:>8} | {image.short_names:>6} {image.sharing:>7} {image.sharing_loads:>7}"
            f" | {image.least_left_out:>6}-{image.most_left_out:<6} ({share})")


def change(graal: Image, ipo: Image) -> str:
    """graal-ipo against graal with every method counted, and the range with short names: each image left out least..most."""
    full = ipo.loads - graal.loads
    low = (ipo.loads - ipo.most_left_out) - (graal.loads - graal.least_left_out)
    high = (ipo.loads - ipo.least_left_out) - (graal.loads - graal.most_left_out)
    def pct(n: int) -> str:
        return f"{n / graal.loads:+.2%}" if graal.loads else "-"
    return f"{'':24} graal-ipo - graal: {full:+d} loads ({pct(full)}) with every method counted; with short names {low:+d} to {high:+d} ({pct(low)} to {pct(high)})"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("programs", nargs="+", metavar="NAME=GRAAL,GRAAL_IPO", help="a program's name and its graal and graal-ipo image directories")
    args = parser.parse_args()

    print(f"{'program':24} {'image':6} {'methods':>8} {'loads':>8} | {'short names for several methods':>22} | loads short names leave out")
    print(f"{'':24} {'':6} {'':>8} {'':>8} | {'names':>6} {'methods':>7} {'loads':>7} | {'least-most':13} (share of the loads)")
    totals = {"graal": Image(0, 0, 0, 0, 0, 0, 0), "graal-ipo": Image(0, 0, 0, 0, 0, 0, 0)}
    for spec in args.programs:
        program, _, paths = spec.partition("=")
        directories = [Path(p) for p in paths.split(",")]
        if not program or len(directories) != 2:
            parser.error(f"{spec}: expected NAME=GRAAL,FIELDS")
        graal, ipo = read(directories[0]), read(directories[1])
        print(row(program, "graal", graal))
        print(row("", "ipo", ipo))
        print(change(graal, ipo))
        totals["graal"] += graal
        totals["graal-ipo"] += ipo
    if len(args.programs) > 1:
        print(row("all", "graal", totals["graal"]))
        print(row("", "ipo", totals["graal-ipo"]))
        print(change(totals["graal"], totals["graal-ipo"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
