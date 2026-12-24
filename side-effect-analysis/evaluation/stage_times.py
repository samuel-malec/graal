"""Native Image's stages in builds of graal and graal-ipo, and what graal-ipo adds to each: the build time by stage.

Usage:
    python3 evaluation/stage_times.py out/awfy-base-t1 out/awfy-base-t2
    python3 evaluation/stage_times.py out/awfy-base-t{1,2,3} --steps

Each directory is one run.sh build pair and holds graal.log and graal-ipo.log (the builder's output, whose [n/8] lines give the
stages; --images graal,fields for builds before 3 Dec 2026). The median over the directories is shown for each image, and the
second against the first. The total is the log's
"Finished generating", the stages the seconds the builder prints for each; other is what the stages do not account for.
--steps adds our own steps of the graal-ipo builds: every step their timings.txt names, in the order they name them, so that a step
whose name changes (facts became recorded facts with the kill sets worked out in the builder) is shown and not counted as 0.
"""

import argparse
import re
import statistics
from pathlib import Path

STAGES = ["init", "analysis", "universe", "parsing", "inlining", "compile", "layout", "image"]


def parse(log: Path) -> dict[str, float] | None:
    text = log.read_text(errors="replace")
    stages = re.findall(r"^\[(\d)/8\].*\((\d+\.\d)s @", text, re.M)
    finished = re.search(r"Finished generating .* in (?:(\d+)m )?(\d+(?:\.\d+)?)s", text)
    if len(stages) != 8 or not finished:
        return None
    found = {name: float(seconds) for name, (_, seconds) in zip(STAGES, stages)}
    found["total"] = int(finished.group(1) or 0) * 60 + float(finished.group(2))
    found["other"] = found["total"] - sum(found[n] for n in STAGES)
    return found


def steps(path: Path) -> dict[str, float]:
    found: dict[str, float] = {}
    if path.exists():
        for line in path.read_text().splitlines():
            parts = line.split("\t")
            if not line.startswith("#") and len(parts) >= 2:
                found[parts[0]] = float(parts[1])
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("directories", nargs="+", type=Path)
    parser.add_argument("--steps", action="store_true", help="also our steps in the second image's builds")
    parser.add_argument("--images", default="graal,graal-ipo", help="the baseline and the image with kill sets")
    args = parser.parse_args()
    base, ipo = args.images.split(",")
    columns = STAGES + ["other", "total"]
    rows = {}
    for config in (base, ipo):
        parsed = [parse(d / f"{config}.log") for d in args.directories]
        failed = sum(p is None for p in parsed)
        good = [p for p in parsed if p]
        rows[config] = [statistics.median(p[c] for p in good) for c in columns] if good else None
        print(f"{config}: {len(good)} builds" + (f", {failed} failed" if failed else "") + ("; totals " + ", ".join(f"{p['total']:.1f}" for p in good) if good else ""))
    w = len(ipo) + len(base) + 1
    if rows[base] and rows[ipo]:
        print(f"{'':{w}}" + "".join(f"{c:>10}" for c in columns))
        for name in (base, ipo):
            print(f"{name:{w}}" + "".join(f"{v:10.1f}" for v in rows[name]))
        print(f"{ipo + '-' + base:{w}}" + "".join(f"{f - g:+10.1f}" for g, f in zip(rows[base], rows[ipo])))
    if args.steps:
        measured = [steps(d / ipo / "timings.txt") for d in args.directories]
        names = list(dict.fromkeys(name for m in measured for name in m))
        missing = [d for d, m in zip(args.directories, measured) if not m]
        if missing:
            print("no timings.txt in: " + ", ".join(str(d) for d in missing))
        print(f"our steps ({ipo}, median s over the builds that have the step):")
        for n in names:
            values = [m[n] for m in measured if n in m]
            print(f"  {n:60} {statistics.median(values):8.2f}" + (f"   (in {len(values)} of {len(measured)} builds)" if len(values) < len(measured) else ""))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
