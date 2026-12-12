# Earlier standalone checker for 2–8 coordinates

The [formal Lean project](../formal/README.md) supersedes this checker. The
[standalone source](CubeSliceCertificate.lean) is preserved for comparison with
v1.0.0. It uses `native_decide` for one certificate. No production proof imports
it and the v2.0.0 verification command does not run it.

## Running the historical check

With Lean 4.31.0, run this from the repository root.

```sh
lean legacy/CubeSliceCertificate.lean
```

Lean computes all values from the formulas. Its determinant code uses a division-free expansion by column subsets, independently of the Python fraction-free elimination. The file prints the axiom dependencies of the following results.

- `parameterCoverage` covers every reflected parameter pair. `NewtonExpansion.positive` shows that a certified sign pattern gives a positive polynomial value at all nonnegative integer parameters.
- `smallDimensionsArithmetic` checks all arithmetic through four coordinates in the kernel. `isolatedArithmetic` checks all 15 isolated slices in the kernel.
- `arithmeticCertificate` checks the full finite arithmetic through eight coordinates with `native_decide`, which trusts the Lean compiler for that computation. `certifiedExpansionPositive` shows that every certified Newton expansion is positive at all nonnegative integer parameters.

This standalone file does not prove that a certified Newton expansion equals the Hermite minor it was computed from. That identity follows from the degree bound $`D=2d(a-1)`$ and the forward-difference formula in the written proof. The file also leaves the link between lattice counts, Hermite determinants, and real-rootedness to the written proof. It formalizes only the case coverage, the sign-to-positivity implication, and the arithmetic certificates. The [formal proof](../README.md#formal-proof) has none of these gaps. See also [Lean's guide to validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
