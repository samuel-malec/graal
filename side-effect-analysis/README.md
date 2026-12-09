# Side-effect analysis: building and measuring

Scripts that build native images with the side-effect analysis of this graal tree (`SideEffectAnalysisFeature` in
`substratevm/src/com.oracle.svm.hosted/.../sideeffects/`) and measure what it does: the loads Graal leaves, the build time and
memory, the image size and the run time. They build with the GraalVM of this tree, so every result belongs to one commit, which
`provenance.txt` next to it names.

## Set up

1. `git submodule update --init side-effect-analysis/programs/are-we-fast-yet` (the Are We Fast Yet benchmarks, GPL-3.0, pinned).
2. Build the tree: `cd substratevm && mx build` (the image builder) and `cd compiler && mx build --dependencies GRAAL` (the compiler
   jar the builds put in place of the GraalVM's own), with `JAVA_HOME=~/.mx/jdks/labsjdk-ce-latest-jvmci-25.4-b23_amd64`.
3. Python 3.12 or later as `python3` (or `PYTHON=<interpreter>`); the reports use only the standard library.

Builds and timings run on the benchmark machine, not on a laptop: `sync-pontos.sh` mirrors this tree there (by content, so that
times do not make sources look newer than the builder), then build it there.

## The images

Defined once, in `env.sh` (`image_options`), and the same in every script:

| Image | Options | What it is |
|---|---|---|
| `graal` | none (`COUNTS=0`); `-H:-SideEffectAnalysisNarrowCalls` (`COUNTS=1`) | Native Image as it is. Counted, the analysis is loaded only to count what Graal leaves: the code is the same, the build pays for the counting |
| `graal-ipo` | `-H:SideEffectAnalysisKillSets=build`; with `COUNTS=0` also `-H:-SideEffectAnalysisCountLoads` | every call narrowed to the fields and array kinds its callees may write; counted, it also writes kills.txt (which names every method) unless `KILLS_TXT=0` |
| `graal-ipo-bound` | `-H:SideEffectAnalysisKillSets=none` | every call narrowed to the VM's state: an upper bound on the loads, never sound; always counted, its images are not run |

`COUNTS=1` (the default) counts the loads; `COUNTS=0` is for builds whose time is measured, so that `graal-ipo` against `graal` is
what the kill sets cost a user's build. No image models concurrency: every lock and volatile access counts as ordering this thread
with another. Until 3 Dec 2026 the images were `stock` (now `graal` with `COUNTS=0`), `graal` (`graal` with `COUNTS=1`), `fields`
(`graal-ipo`) and `none` (`graal-ipo-bound`); older results keep those names, and the report scripts read them with
`--images stock,graal,fields` (`summarize_builds.py`), `--images graal,fields` (`cost_programs.py`, `stage_times.py`,
`renaissance_report.py`) or `--old-names` (`cost.py`).

`counts.txt`, `control.txt`, `shape.txt`, `sites.txt` and `inlined.txt` name each method as `kills.txt` does: its class with the
package, its descriptor with the return type, a hidden class by a hash of its code. Methods of hidden classes with the same code
still share a name and are told apart by `#2`, `#3`, ...; `short-names.txt` lists the short names (`Class.method(Param)`, used
until 1 Dec 2026, and still in the inlining and the narrowed calls) that stand for several methods.

## What is where

| Path | What it does |
|---|---|
| `run.sh` | One program in the chosen images (`ONLY`), run and compared with the JVM; `LIE=<method>` is the control a false claim must fail |
| `env.sh`, `provenance.sh` | The tree, the GraalVM, the compiler jar; which code made a result |
| `sync-pontos.sh` | Mirrors this tree to pontos04 and stamps it |
| `examples/LoadStoreElimination.java` | javac's input in `cost-javac.sh`, and the program of the false-claim control |
| `programs/awfy/` | The Are We Fast Yet driver (`Awfy.java`, `build.sh`) and its timing (`time.py`) |
| `frameworks/` | Native Image bundles applied in each image (`bundle.sh`): PetClinic, the Barista applications, the Renaissance benchmarks, and the runs under load |
| `evaluation/reproduce.sh` | The tables from one commit, stage by stage (`--list`); refuses a tree that is not exactly a commit |
| `evaluation/all-programs.sh` | Every program in `graal` and `graal-ipo`, nothing counted, rounds of builds, run time on AWFY, PetClinic and javac, and `summarize_builds.py`'s table |
| `evaluation/upper-bound.sh` | The loads: `graal`, `graal-ipo` and `graal-ipo-bound`, counted, of AWFY, PetClinic, Renaissance and Barista, and `upper_bound.py`'s table |
| `evaluation/cost.sh`, `cost-javac.sh`, `cost.py`, `cost_programs.py` | What the analysis adds to a build, per stage and step |
| `evaluation/awfy-repeat.sh` | AWFY's `graal` and `graal-ipo` built several times and timed together |
| `evaluation/counts.py` | Loads, loads in loops, stores and calls each image leaves |
| `evaluation/short_names.py` | What counts.txt's loads lost while it named methods by their short name (until 1 Dec 2026), from one build's `counts.txt` and `short-names.txt` |
| `evaluation/stage_times.py` | Native Image's stages, and the analysis' own steps (`timings.txt`) |
| `evaluation/control_flow.py`, `shape_metrics.py` | Blocks, edges, ifs and loops left, and the loads by place |
| `evaluation/image_sizes.py`, `scaling.py`, `summarize_builds.py`, `renaissance_report.py`, `barista_compare.py`, `time_javac.py` | Sizes, cost against size, the arms' table, run times and answers |

Output goes to `out/` here (git ignores it). The scripts were copied from the explicit-effects prototype's `graal-native/` and
`scripts/` (commit `1db350e`); what needed its Python tool (the images `objects`, `ceiling`, `graal-dse` and `locks`, the export
for the token form, thread escape) was left out, and so is the feature's code for it on this branch.
