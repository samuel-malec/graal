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

| Image | Options | What it is |
|---|---|---|
| `stock` | the feature off | the same builder without the side-effect analysis |
| `graal` | `-H:-SideEffectAnalysisNarrowCalls` | the feature on, nothing narrowed: the baseline whose loads are counted |
| `fields` | `-H:SideEffectAnalysisKillSets=build` | every call narrowed to the fields and array kinds its callees may write; the scripts add `-H:+SideEffectAnalysisWriteKillSets` (kills.txt, which names every method) unless `KILLS_TXT=0` |
| `none` | `-H:SideEffectAnalysisKillSets=none` | every call narrowed to the VM's state: an upper bound on the loads, never sound |

No configuration models concurrency: every lock and volatile access counts as ordering this thread with another. `none`'s
`counts.txt` labels its lines `fields`, as the feature names it.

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
| `evaluation/all-programs.sh` | Every program in `stock`, `graal` and `fields`, rounds of builds, run time on AWFY, PetClinic and javac, and `summarize_builds.py`'s table |
| `evaluation/upper-bound.sh` | `graal`, `fields` and `none` of AWFY, PetClinic and Renaissance, and `upper_bound.py`'s table |
| `evaluation/cost.sh`, `cost-javac.sh`, `cost.py`, `cost_programs.py` | What the analysis adds to a build, per stage and step |
| `evaluation/awfy-repeat.sh` | AWFY's `graal` and `fields` built several times and timed together |
| `evaluation/counts.py` | Loads, loads in loops, stores and calls each image leaves |
| `evaluation/short_names.py` | What counts.txt's loads lost while it named methods by their short name (until 1 Dec 2026), from one build's `counts.txt` and `short-names.txt` |
| `evaluation/stage_times.py` | Native Image's stages, and the analysis' own steps (`timings.txt`) |
| `evaluation/control_flow.py`, `shape_metrics.py` | Blocks, edges, ifs and loops left, and the loads by place |
| `evaluation/image_sizes.py`, `scaling.py`, `summarize_builds.py`, `renaissance_report.py`, `barista_compare.py`, `time_javac.py` | Sizes, cost against size, the arms' table, run times and answers |

Output goes to `out/` here (git ignores it). The scripts were copied from the explicit-effects prototype's `graal-native/` and
`scripts/` (commit `1db350e`); what needed its Python tool (the images `objects`, `ceiling`, `graal-dse` and `locks`, the export
for the token form, thread escape) was left out, and so is the feature's code for it on this branch.
