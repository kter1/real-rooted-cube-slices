# Verifying the classification through 18 coordinates

## Quick start

Install Git, Python 3.10 or later, and [Elan](https://github.com/leanprover/elan).
On macOS or Linux run this from the repository root.

```sh
python3 -B formal/verify_all.py
```

The script selects the pinned Lean 4.31.0 project and checks every package revision
against `lake-manifest.json`. On first use it fetches Mathlib's prebuilt dependencies.
Allow space for the toolchain and approximately 7 GB of unpacked dependencies.
A clean run starts in a fresh checkout without `formal/.lake/build`. Incremental runs
reuse Lake's build products. The dependencies must be available from their original
repositories or in a populated, matching `.lake/packages` directory.

A zero exit code and `"status": "pass"` in
`formal/.lake/verification-full.json` indicate completion. The report records
the revision, source and witness hashes, dependency versions, timings, peak child RSS,
counts by dimension, axiom lists and all replayed module names. Check that the
checkout is clean and that the report is for the intended revision.
`--phase build` omits independent replay and writes a separate report.

For a quick inspection after building, use these commands.

```sh
cd formal
lake env lean -s 131072 CubeFormal/Classification.lean
lake env leanchecker CubeFormal.Classification
```

The latter checks the final module in isolation. Use the full command for the entire project.

## What to inspect

1. **The object.** [Counting](CubeFormal/Counting.lean) defines integer tuples
   with bounded coordinates and prescribed sum. [Ehrhart](CubeFormal/Ehrhart.lean)
   proves the inclusion–exclusion series truncates. [Result](CubeFormal/Result.lean)
   exposes `slice_numerator_eq_series`.
2. **The claim.** Read [Classification](CubeFormal/Classification.lean).
   The hypotheses are integers with $2\le n\le18$, $r>0$, $0<k<nr$.
   `cubeSliceClassification_le18` gives the exact degree, requires each
   complex zero to have imaginary part zero and negative real part, and
   characterizes failure of `Nodup` for the complex root multiset.
   The quotient $(n-1)/s$ in Lean uses natural-number division.
3. **The analytic step.** [Alternating](CubeFormal/Alternating.lean) proves
   the disjoint-interval argument. For small dimensions the independent
   [Hermite criterion](CubeFormal/Hermite.lean), [Sylvester criterion](CubeFormal/Sylvester.lean)
   and [simplicity proof](CubeFormal/Simple.lean) supply reality and simplicity.
4. **The arithmetic.** [SignData](CubeFormal/SignData.lean) defines the direct
   expression, [SignFast](CubeFormal/SignFast.lean) proves equivalence of the
   shared evaluation and [SignProof](CubeFormal/SignProof.lean) connects
   a successful check to polynomial values. The [packed arithmetic](CubeFormal/Expr.lean)
   bounds every encoded coefficient. The optimized computation has no external oracle.
5. **The quantifiers.** [SignCoverage](CubeFormal/SignCoverage.lean) handles
   the family-to-slice implications. Inspect the final case analysis of
   [Signs9](CubeFormal/Signs9.lean) or [Signs18](CubeFormal/Signs18.lean).
   Each statement covers arbitrary natural numbers satisfying the hypotheses.
   [Multiplicity](CubeFormal/Multiplicity.lean) proves the exceptional identity
   and transfers the conclusions to the polynomial over the rationals.

## Trust and failure tests

The generator reads the ten original JSON witnesses and reconstructs case splits.
Run `python3 -B formal/generate_signs.py` to check the generated modules byte for byte.
Only `--write` rewrites generated sources. Each case needs a Lean proof even if
the generator or Python checker is faulty. The Lean project has no import of
the legacy top-level `CubeSliceCertificate.lean`, which uses `native_decide`.

The full verification checks the public declarations and key bridges against the
allowlist `propext`, `Classical.choice` and `Quot.sound`. It checks the rejection
examples in [Rejections](Rejections.lean), removes an infinite band and a single
isolated slice in temporary copies, and requires the relevant linear arithmetic
proofs to fail. It runs all three independent Python checks. Each production module is replayed in its own process. The executable treats module
names as prefixes, so the umbrella is replayed by calling the pinned LeanChecker
entry point `replayFromImports` directly. This avoids a duplicate run of the full library.

The trusted computing base includes Lean's kernel, the pinned dependencies and
the machine running them. Kernel replay does not independently validate the
mathematical translation or establish priority. Review the statement and the
[mathematical note](../docs/Research.md) alongside the verification report.

## Local reproduction record

The [machine-readable report](../docs/verification.json) covers verification revision
`d9d2923292e7a0bc7b3442b5e54976c0ed6ed7ce` in the release preparation history.
The proof inputs are identified individually by SHA-256. Source hashes also allow
comparison with checkouts that have different Git histories.

| Check on Apple Silicon, Lean 4.31.0 | Observed result |
|---|---|
| Clean Lake build, pinned dependencies already populated | 631.66 seconds |
| Full verification command with built project | 1,158.12 seconds |
| Project module replays | 54 passed in 880.87 seconds total |
| Public declarations and supporting lemmas audited | 14 passed |
| Verification steps | 63 passed |
| Peak child RSS reported for the successful verification | 5.75 GiB |

A clean local clone at `04f1006` had no project build artifacts. Its build succeeded.
An initial redundant prefix replay was stopped. Updating only the verification driver
to `d9d2923` selected the umbrella exactly. The successful run reused the clean build
and replayed all project declarations. The two coverage mutations intentionally return
exit code 1. The driver checks for the expected failed arithmetic proof in each case.
All Lean sources, witnesses and dependency pins were identical across the two runs.
Timings reflect one machine under varying load. The measurement for child RSS is
the largest value for a single child process. Hosted CI has not been run.
