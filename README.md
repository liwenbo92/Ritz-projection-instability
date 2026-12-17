# Strong instability of the Dirichlet Ritz projection

Lean 4 formalization for the v09 draft of *Strong maximum-norm instability of the Ritz projection in every dimension at least two and every positive polynomial degree*. The main theorem
[`RitzPk.strongInstability`](RitzPk/StrongInstability.lean) concerns the full
Dirichlet finite element space for fixed degree at least one in dimension at least
two. The extension results have their own domain, mesh and regularity hypotheses.
Start with [the main results and their Lean declarations](RESULTS.md).

## Reproduce from source

Use a new checkout or extract the source archive in an empty directory. Run all
commands in the directory containing `lean-toolchain`. The tested platform is
64-bit Linux. Use Git, [elan](https://github.com/leanprover/elan), Python 3.10+
(standard library only) and a UTF-8 environment. Initial setup needs network
access for the pinned toolchain, dependencies and mathlib cache. Allow several
gigabytes for these and the object files. The compiler and the replay process
can use substantial memory. A full build can take hours.

1. Install the pinned compiler and obtain the dependencies.

   ```sh
   unset LEAN_PATH LEAN_SRC_PATH LEAN_TOOLCHAIN ELAN_TOOLCHAIN
   elan toolchain install "$(cat lean-toolchain)"
   lean --version
   lake --version
   lake exe cache get
   git -C .lake/packages/mathlib rev-parse HEAD
   ```

   Expect Lean **4.32.1** and mathlib
   `520045ab14e26149ee970e2e617ca04b09bde5d6` (tag `v4.32.1`).
   Keep `lake-manifest.json` unchanged. Avoid `lake update`, which can change
   the dependency set. The cache supplies external libraries only. If the
   cache cannot be used, `lake build Mathlib` can build the dependency locally
   at appreciably higher cost.

2. Pick **one** of the following workflows. Both check the same source closure.

   **Clean build with a fixed number of processes** (recommended for reproduction)

   ```sh
   lake env python3 scripts/verify.py --build --jobs 2
   ```

   The script compiles each module with `lean -j1 -t0 -o` in dependency order.
   It uses only the specified dependencies and a fresh `.verify/objects`
   directory. It then checks the axiom reports and replays the project.
   Use `--jobs 1` on a memory-limited machine. Increase the number only if
   memory permits. A second clean run requires a fresh checkout or moving the
   previous `.verify` directory aside.

   **Standard Lake build** (also useful for editor support and incremental work)

   ```sh
   lake build RitzV09
   lake env python3 scripts/verify.py
   ```

   Here the verification step reads `.lake/build/lib/lean`. It does not
   rebuild stale objects. Always run the build after editing any source.
   To reproduce in isolation start with a checkout without a `.lake`
   directory. Do not mix artifacts made by different Lean versions.

3. Check the zero exit status and the final `PASS` line. This release has
   **2,524 library modules** including the root, and 116 axiom reports.
   The expected last line is `PASS — 2524 modules replayed`.
   The two Lean programs in `scripts/` are separate verification tools. The script checks that all
   library sources are reachable from [RitzV09.lean](RitzV09.lean).
   `.verify/axioms.log` contains the reports for the main declarations.
   `.verify/modules.txt` gives the replay order. `.verify/replay.log`
   records each completed module and its local imports. Its final tab-separated `COUNTS` record
   gives modules, serialized declaration entries, repeated theorems and
   partial code-generation helpers, in that order. Some certificates take
   much longer than typical files. A compiler warning is distinct from an
   error. If compilation fails, inspect the indicated log and check the
   toolchain and available memory.

## What is verified

[Check.lean](scripts/Check.lean) prints the dependencies on axioms for the
linked entry points. The verification script allows only `propext`,
`Classical.choice` and `Quot.sound` in those reports.
[Replay.lean](scripts/Replay.lean) reads the project object files, initializes
a fresh environment with external imports only, then uses Lean's kernel
replay facility to check the local declarations in dependency order.
It rejects local axioms, unsafe declarations, proof placeholders and direct
dependencies on native reduction axioms. Repeated generated theorem names
require identical statements and an additional proof check under a fresh
name. Partial `_unsafe_rec` helpers generated for code execution stay out
of the logical environment. No replayed declaration may depend on them.

The external libraries and pinned Lean installation are trusted. Replay
uses the Lean kernel again in a separate environment. It does not implement
a second kernel or check the natural-language interpretation of the paper.
The verifier compares the local imports in each object with the source graph.
An unchanged import list alone cannot detect an edited proof body. For an
independent source check use the clean build workflow above.
The source package contains no build products or local verification logs.

## Layout

- `RitzPk/` contains the general-degree constructions and main results.
- `RitzMain/` and `Ritz71/` contain supporting analysis and geometry.
- `V09Audit/` contains mathematical proofs for v09, including the additional
  approximation, geometry and quantifier statements. The directory name is
  historical.
- `scripts/` contains the reproducibility checks.
