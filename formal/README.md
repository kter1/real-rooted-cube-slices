# Real-rooted cube slices through eight coordinates

The theorem `CubeSlices.Formal.hStar_roots_real` proves that the
Ehrhart numerator of the equal-bound cube slice
`{x ∈ [0,r]^n | ∑ᵢ xᵢ = k}` has only real zeros when
`2 ≤ n ≤ 8`, `0 < r`, and `0 < k < n*r`.

The theorem `CubeSlices.Formal.hStar_roots_simple` proves that, in the same
range and apart from `(n, r, k) = (4, 1, 2)`, the multiset of complex zeros has
no repeated element. The exception is the octahedron, whose numerator is
`(1 + t)^2`.

## Reproduce the Lean checks

This project pins Lean 4.31.0 and a matching Mathlib revision. Run these
commands from this directory.

```sh
lake exe cache get
lake build
```

`lake-manifest.json` pins every dependency, so these commands fetch the same versions. `lake exe cache get` downloads prebuilt Mathlib files, about 7 GB once unpacked. The project build then takes about five to ten minutes.

To replay every module through Lean's independent checker, run the loop below. It checks one module per call, because passing all modules to a single call crashed in testing. The full replay took about 20 minutes on an Apple Silicon Mac.

```sh
for f in CubeFormal/*.lean; do
  m=$(echo "$f" | sed 's/\.lean$//; s#/#.#')
  lake env leanchecker "$m" || echo "FAILED: $m"
done
```

The final file prints the axioms of both theorems. They are `propext`,
`Classical.choice`, and `Quot.sound`. All finite sign checks use
`decide +kernel`.

## Proof structure

- [Counting](CubeFormal/Counting.lean) and
  [the Ehrhart numerator](CubeFormal/Ehrhart.lean).
  `dilate_count` counts the integer tuples in each dilated slice by stars
  and bars and inclusion–exclusion. `hStar_toSeries` identifies the
  numerator with the polynomial obtained by truncation after degree
  `n-1`.
- [Hermite's criterion](CubeFormal/Hermite.lean).
  `only_real_roots_of_rootMoment_posSemidef` uses interpolation at a
  nonreal conjugate pair to produce a negative quadratic form.
  [Newton's identities](CubeFormal/Newton.lean) and
  [the reciprocal polynomial](CubeFormal/Criterion.lean) compute the
  moments. [Sylvester's criterion](CubeFormal/Sylvester.lean) is proved
  in the direction needed, by Schur complements. In
  [the bridge](CubeFormal/Bridge.lean), `roots_real_of_slice_leading`
  connects the resulting determinants to zeros of the original numerator.
- [Integer sign certificates](CubeFormal/Efficient.lean).
  The program evaluates each determinant at powers of a radix. Bounds on
  the degrees and coefficient sizes let Lean interpret the integer as
  signed polynomial coefficients. The high bits certify nonnegative
  coefficients and evaluation at the origin certifies a positive
  constant. Together they give strict positivity on the nonnegative
  quadrant. The two largest checks use a separately verified expansion
  that reuses column subsets.
- [Coverage](CubeFormal/Families.lean) and
  [the final theorem](CubeFormal/Result.lean).
  Reflection reduces the parameter range to 27 affine families and
  15 isolated slices, along with the height-one case. The eight-coordinate
  third band is split at gap one for the monomial-coefficient checks.
  The isolated slices use all principal minors, allowing zero determinants.
- [Simple zeros](CubeFormal/Simple.lean) and
  [their isolated-slice checks](CubeFormal/TrimmedArithmetic.lean).
  `nodup_roots_of_rootMoment_posDef` shows that a positive definite moment
  matrix forces distinct roots. The family certificates already give strictly
  positive leading minors. Each isolated slice is rechecked with the moment
  matrix of its exact degree, whose leading minors are strictly positive
  except at `(4, 1, 2)`. These files leave the real-rootedness proof unchanged.
