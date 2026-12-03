"""Build time, peak resident set and image size of the builds of all-programs.sh, per program and arm, from the lines Native Image prints
at the end of each build: "Finished generating 'x' in 1m 23.4s.", "Peak RSS: 5.25GiB", "(executable, 7.81MiB)".

Usage:
    python3 side-effect-analysis/evaluation/summarize_builds.py side-effect-analysis/out
    python3 side-effect-analysis/evaluation/summarize_builds.py side-effect-analysis/out --images stock,graal,fields   # builds before 3 Dec 2026

Arms (--images, default graal,graal-ipo): the images of env.sh, every one against each one before it. An arm differs from another when
the ranges of its builds do not overlap. Programs: AWFY at -O3, PetClinic and javac (tags arms), then the Renaissance benchmarks and the Barista
applications (out/arms/<suite>/<program>-r<k>/<arm>/build.log), with a line per suite over its programs. A build whose log lacks one of the
three lines is listed as failed. Nothing is built or run here.
"""

import argparse
import re
import statistics
from pathlib import Path

PROGRAMS = {  # where each program's build log of an image is, by round
    "AWFY at -O3": "awfy-arms-{k}/{arm}.log",
    "PetClinic": "petclinic-arms-r{k}/{arm}/build.log",
    "javac": "javac-cost-{arm}-r{k}/{arm}.log",
}
SUITES = ("renaissance", "barista")
ARMS: tuple[str, ...] = ("graal", "graal-ipo")  # --images; the first is the baseline
METRICS = (("build", "s"), ("RSS", "rss"), ("size", "mib"))
UNIT = {"KiB": 1 / 1024, "MiB": 1.0, "GiB": 1024.0, "KB": 1 / 1024, "MB": 1.0, "GB": 1024.0}


def seconds(text: str) -> float:
    total = 0.0
    for number, unit in re.findall(r"([\d.]+)([hms])", text):
        total += float(number) * {"h": 3600, "m": 60, "s": 1}[unit]
    return total


def read(log: Path) -> dict[str, float] | None:
    if not log.exists():
        return None
    text = log.read_text(errors="replace")
    time = re.search(r"Finished generating '[^']*' in ([^\n]*?)\.\n", text)
    rss = re.search(r"Peak RSS: ([\d.]+)(GiB|MiB)", text)
    size = re.search(r"\((?:executable|shared library), ([\d.]+)(KiB|MiB|GiB|KB|MB|GB)\)", text)
    if not (time and rss and size):
        return None
    return {"s": seconds(time[1]), "rss": float(rss[1]) * UNIT[rss[2]] / 1024, "mib": float(size[1]) * UNIT[size[2]]}


def span(values: list[float], digits: int = 1) -> str:
    return f"{statistics.median(values):.{digits}f} ({min(values):.{digits}f}–{max(values):.{digits}f})"


def change(a: list[float], b: list[float]) -> tuple[float, bool]:
    """b against a: the change in the medians in per cent, and whether the ranges are apart."""
    return 100 * (statistics.median(b) - statistics.median(a)) / statistics.median(a), min(a) > max(b) or min(b) > max(a)


def versus(a: list[float], b: list[float]) -> str:
    c, apart = change(a, b)
    return f"{c:+.1f}%{' (apart)' if apart else ' (ranges overlap)'}"


def pairs() -> list[tuple[str, str]]:
    """Each arm against every one before it (b against a)."""
    return [(a, b) for i, a in enumerate(ARMS) for b in ARMS[i + 1:]]


def collect(out: Path) -> dict[str, dict[str, dict[str, list[dict[str, float]]]]]:
    """Suite -> program -> arm -> the builds that finished, by round; failed ones are counted under 'failed'."""
    found: dict[str, dict[str, dict[str, list]]] = {"three": {}}
    for program, pattern in PROGRAMS.items():
        found["three"][program] = {arm: [] for arm in ARMS} | {"failed": []}
        for arm in ARMS:
            for k in range(1, 10):
                path = out / pattern.format(k=k, arm=arm)
                if path.exists():
                    values = read(path)
                    (found["three"][program][arm] if values else found["three"][program]["failed"]).append(values or f"{arm} r{k}")
    for suite in SUITES:
        found[suite] = {}
        for directory in sorted((out / "arms" / suite).glob("*-r*/*")):
            if directory.name not in ARMS:
                continue
            program = directory.parent.name.rsplit("-r", 1)[0]
            entry = found[suite].setdefault(program, {arm: [] for arm in ARMS} | {"failed": []})
            values = read(directory / "build.log")
            (entry[directory.name] if values else entry["failed"]).append(values or f"{directory.parent.name.rsplit('-', 1)[1]} {directory.name}")
    return found


def table(name: str, arms: dict[str, list]) -> None:
    print(f"== {name}")
    w = max(len(a) for a in ARMS)
    for arm in ARMS:
        if arms[arm]:
            print(f"  {arm:{w}} builds: " + ", ".join(f"{b['s']:.1f} s / {b['rss']:.2f} GiB / {b['mib']:.2f} MiB" for b in arms[arm]))
    if arms["failed"]:
        print(f"  FAILED: {', '.join(arms['failed'])}")
    print(f"  {'':{w}} {'builds':>6}  {'total build, s':>22}  {'peak RSS, GiB':>20}  {'executable, MiB':>22}")
    for arm in ARMS:
        if arms[arm]:
            builds = arms[arm]
            print(f"  {arm:{w}} {len(builds):>6}  {span([b['s'] for b in builds]):>22}  {span([b['rss'] for b in builds], 2):>20}  {span([b['mib'] for b in builds], 2):>22}")
    for a, b in pairs():
        if arms[a] and arms[b]:
            print(f"  {b} against {a}: " + "; ".join(f"{label} {versus([x[key] for x in arms[a]], [x[key] for x in arms[b]])}" for label, key in METRICS))
    print()


def suite_line(name: str, programs: dict[str, dict[str, list]]) -> None:
    """Over the programs of a suite: the median and mean of each program's change in the medians, and how many are apart."""
    print(f"== {name}: {len(programs)} programs")
    for a, b in pairs():
        rows = {label: [change([x[key] for x in p[a]], [x[key] for x in p[b]]) for p in programs.values() if p[a] and p[b]] for label, key in METRICS}
        count = len(rows["build"])
        if not count:
            continue
        parts = []
        for label, _ in METRICS:
            values = [c for c, _ in rows[label]]
            parts.append(f"{label} median {statistics.median(values):+.1f}% mean {statistics.fmean(values):+.1f}% range {min(values):+.1f}..{max(values):+.1f}% apart in {sum(1 for _, apart in rows[label] if apart)} of {count}")
        print(f"  {b} against {a} ({count} programs): " + "; ".join(parts))
    print()


def main() -> int:
    global ARMS
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("out", type=Path, help="side-effect-analysis/out")
    parser.add_argument("--images", default=",".join(ARMS), help="the arms, comma-separated, the baseline first (default graal,graal-ipo)")
    args = parser.parse_args()
    ARMS = tuple(args.images.split(","))
    found = collect(args.out)
    for program, arms in found["three"].items():
        if any(arms[arm] for arm in ARMS) or arms["failed"]:
            table(program, arms)
    for suite in SUITES:
        if found[suite]:
            suite_line(suite.capitalize(), found[suite])
            for program, arms in found[suite].items():
                table(f"{suite}/{program}", arms)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
