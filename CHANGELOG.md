# Changes

## v2.0.0

- Extend the Lean classification to all equal-bound slices in 2–18 coordinates.
- Prove strict negativity, the exact degree and both directions of the repeated-root characterization.
- Preserve the original through-eight theorem names and all published JSON witnesses.
- Add a reusable alternating-sign theorem, deterministic generation, negative tests,
  an axiom audit and a command for independent replay.
- Document how the finite certificates cover infinitely many slices.
- Include [two full verification reports](formal/README.md#local-reproduction-record)
  and explain the [overlap with Nill’s theorem](docs/Research.md#lattice-width-and-prior-work).

**Path change.** The original standalone checker moved to
[`legacy/CubeSliceCertificate.lean`](legacy/CubeSliceCertificate.lean).
For the current theorem run `python3 -B formal/verify_all.py` from the repository root.

The archived material at the [v1.0.0 DOI](https://doi.org/10.5281/zenodo.25129210) is unchanged.

## v1.0.0

The formal result covers 2–8 coordinates. Exact Python sign certificates cover 9–18.
The release is available [on GitHub](https://github.com/kter1/real-rooted-cube-slices/tree/v1.0.0).
