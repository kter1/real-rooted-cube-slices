# Real-rooted Ehrhart h* for cube slices

[![checks](https://github.com/kter1/real-rooted-cube-slices/actions/workflows/checks.yml/badge.svg)](https://github.com/kter1/real-rooted-cube-slices/actions/workflows/checks.yml)

## Result

For integers $`2\le n\le 8`$, $`r\ge 1`$, and $`1\le k<nr`$, put

```math
P_{r,n,k}=\{x\in[0,r]^n:x_1+\cdots+x_n=k\}.
```

The Ehrhart $`h^*`$-polynomial of $`P_{r,n,k}`$ has only real zeros. The proof combines a Hermite matrix argument with exact finite certificates. It establishes this range of the real-rootedness assertion in the equal-bound case of Ferroni and McGinnis's Conjecture 5.12. [Lattice points in slices of prisms, §5.3](https://arxiv.org/html/2202.11808v2#S5.SS3)

The full theorem is formally verified in Lean 4 with Mathlib as `CubeSlices.Formal.hStar_roots_real`. See [Formal proof](#formal-proof). A stronger form, that the zeros are also simple apart from one exception, is verified as `CubeSlices.Formal.hStar_roots_simple`. See [Simple zeros](#simple-zeros).

For $`9\le n\le 18`$, a separate computer-assisted certificate shows that every zero is simple and negative. This range is not formalized. See [Nine to eighteen coordinates](#nine-to-eighteen-coordinates).

**Status.** This work was developed with AI assistance and has not yet been reviewed by a specialist. The formal proof for $`n\le 8`$ depends only on Lean's three standard axioms. Three further programs check that range by other methods: a Python certificate, a standalone Lean checker, and an audit script. See [Reproduce the checks](#reproduce-the-checks).

## Proof

This is the argument behind the Python certificate. The [formal proof](#formal-proof) follows the same outline, but it replaces the degree bound and the forward differences with an explicit expansion of each determinant.

**Counting lattice points.** The slice has dimension $`d=n-1`$. It is a lattice polytope because at a vertex all but at most one coordinate are box endpoints and the remaining coordinate is determined by the integer $`k`$. For each $`m\ge 0`$, inclusion–exclusion on the coordinates that exceed $`mr`$ gives

```math
L(m)=|mP_{r,n,k}\cap\mathbb Z^n|
=\sum_{j=0}^n(-1)^j\binom nj
\binom{m(k-jr)+d-j}{d}.
```

Here the last binomial is zero when its upper argument is less than $`d`$. In the range $`br<k\le(b+1)r`$, every term with $`j>b`$ is zero. Each retained binomial has nonnegative upper argument and agrees with the falling-product polynomial there. Thus $`L(m)`$ is a polynomial in $`m`$ of degree at most $`d`$. The numerator $`H(t)=(1-t)^n\sum_{m\ge0}L(m)t^m`$ has degree at most $`d`$, with $`H(0)=1`$ and coefficients

```math
h_i=\sum_{m=0}^i(-1)^{i-m}\binom n{i-m}L(m),\qquad 0\le i\le d.
```

When $`r,k`$ vary affinely in two parameters within a fixed band, every $`h_i`$ has total degree at most $`d`$ in those parameters.

**A real-root criterion.** Write $`Q(z)=z^dH(1/z)`$ and let $`z_1,\ldots,z_d`$ be its roots with multiplicity, including any extra zeros at zero. Let $`p_a=\sum_j z_j^a`$ with $`p_0=d`$. Newton's identities compute the $`p_a`$ from the coefficients $`h_i`$. The Hermite matrix $`M=(p_{i+j})_{0\le i,j<d}`$ is real symmetric. For a real coefficient vector $`v`$ and its polynomial $`f(z)=\sum_i v_i z^i`$, one has

```math
v^{\mathsf T}Mv=\sum_{j=1}^d f(z_j)^2.
```

Real roots give a positive semidefinite matrix. If there is a nonreal conjugate pair, prescribe values $`i,-i`$ on that pair and zero on the other distinct roots. Interpolation gives a polynomial of degree less than $`d`$ with real coefficients because the prescribed values respect conjugation. Its quadratic form is negative. Hence positive semidefiniteness of $`M`$ implies all roots of $`Q`$, and therefore all roots of $`H`$, are real. On the infinite parameter families we certify positive definiteness by the leading principal minors. At isolated slices we trim the zero coefficients at the high end of $`H`$ and check all principal minors of the resulting matrix.

**A finite degree bound.** For the leading $`a\times a`$ minor $`D_a`$ of $`M`$, Cauchy–Binet gives a sum of squared Vandermonde products over the $`a`$-element subsets of the root indices. This symmetric polynomial has degree at most $`2(a-1)`$ in each root. To express it in elementary symmetric functions, eliminate a leading monomial of exponent partition $`\lambda`$ by the matching product of the elementary symmetric functions. That product has $`\lambda_1`$ factors. Each factor has degree at most one in any root, so subtraction preserves the bound on degree in each root. Iterating yields an expression of ordinary degree at most $`2(a-1)`$ in the elementary symmetric functions. These are the coefficients $`h_i`$ up to sign. It follows that $`D_a`$ has total degree at most $`D=2d(a-1)`$ in the integer parameters $`x,y`$.

**Exact signs.** For a polynomial $`F`$ of total degree at most $`D`$, forward differences give the identity

```math
F(x,y)=\sum_{u+v\le D}
\bigl(\Delta_x^u\Delta_y^v F\bigr)(0,0)\binom{x}{u}\binom{y}{v}.
```

The one-parameter version uses only the $`x`$ differences. The checkers compute the differences for each $`D_a`$, require every coefficient to be nonnegative, and require the constant to be positive. This proves strict positivity for all nonnegative integer parameters.

**Coverage.** Reflection $`x_i\mapsto r-x_i`$ reduces to $`k\le nr/2`$. For $`k\le r`$ the box constraints are automatic and the numerator depends only on $`k`$. The case $`k=1`$ has $`H(t)=1`$. For $`k\ge T_n`$ use $`k=T_n+x`$ and the representative $`r=k`$. The other $`k\ge2`$ in this first range are isolated cases.

| $`n`$ | $`T_n`$ | Initial isolated widths in band 1 | Band 2 | Band 3 |
|---|---|---|---|---|
| 2 | 2 | — | — | — |
| 3 | 2 | — | — | — |
| 4 | 2 | 1 | — | — |
| 5 | 3 | 1 | — | — |
| 6 | 3 | 1 | 0 | — |
| 7 | 4 | 2 | 1 | — |
| 8 | 4 | 2 | 1 | 0 |

In each band $`1\le b<\lfloor n/2\rfloor`$, write $`k=br+s`$, $`1\le s\le r`$, and $`r=x+s`$. For cutoff zero use $`s=y+1`$. For positive cutoff $`c`$, use $`s=y+2`$, and separately use $`s=1,\ r=c+1+x`$, with $`r=1,\ldots,c`$ tested individually. When $`n`$ is odd, the last band $`b=\lfloor n/2\rfloor`$ has $`1\le s\le r/2`$ and uses $`s=y+1,\ r=x+2s`$. All free parameters are nonnegative integers.

## Formal proof

The Lean project in [`formal/`](formal/) proves the result from first principles, using Lean 4.31.0 and a pinned Mathlib revision. Build steps are in [formal/README.md](formal/README.md).

- **The statement is about actual lattice points.** `boxCount` counts integer tuples in a box with a prescribed sum. `hStarSeries` is $`(1-t)^n`$ times the generating function of those counts. `hStar` is its truncation below degree $`n`$. `slice_numerator_eq_series` proves that the truncation equals the whole series, and `hStar_roots_real` proves that every complex zero of `hStar` is real for $`2\le n\le 8`$, $`0<r`$, $`0<k<nr`$.
- **Every step is formalized.** That includes the inclusion–exclusion count, Hermite's criterion, the link from leading minors to real-rootedness, reflection, coverage, and the isolated slices.
- **No degree bound is needed.** Instead of sampling forward differences, the formalization expands each leading minor as an explicit polynomial in the family parameters. The kernel then checks that every monomial coefficient is nonnegative and the constant term is positive. It uses 27 families, one more than the Python certificate, because it splits the eight-coordinate third band at gap one.
- **Trust.** All finite certificate checks use `decide +kernel`, with no `native_decide` and no `sorry`. `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for both `hStar_roots_real` and `hStar_roots_simple`. Every module also passes an independent replay with `leanchecker`.

## Simple zeros

For $`2\le n\le 8`$, every zero of $`H`$ is simple apart from the octahedron $`(n,r,k)=(4,1,2)`$, where $`H(t)=(1+t)^2`$. This is formally verified as `CubeSlices.Formal.hStar_roots_simple`, which states that the multiset of complex roots of `hStar` has no repeated element. The zeros are also negative, because $`H`$ has nonnegative coefficients by Stanley's theorem and $`H(0)=1`$. That last remark is not part of the Lean statement.

A positive definite Hermite matrix $`M`$ forces the $`d`$ roots of $`Q`$ to be distinct. Otherwise the product of $`z-z_j`$ over the distinct roots has degree less than $`d`$. The real parts of its coefficients form a vector $`v\ne0`$, and since the roots are closed under conjugation, $`v^{\mathsf T}Mv=0`$. Distinct roots of $`Q`$ give distinct zeros of $`H`$.

On the infinite families, the certificates already prove every leading minor strictly positive, so $`M`$ is positive definite. The isolated slices need another matrix, because there $`H`$ can have degree $`e<d`$, and then $`Q`$ has a repeated zero root. For each isolated slice, Lean checks that the coefficients above degree $`e`$ vanish and that the size-$`e`$ Hermite matrix of $`z^eH(1/z)`$ has strictly positive leading minors. This holds for every isolated slice except $`(4,1,2)`$.

The new Lean code is in [`Simple.lean`](formal/CubeFormal/Simple.lean) and [`TrimmedArithmetic.lean`](formal/CubeFormal/TrimmedArithmetic.lean). `audit.py` checks the isolated minors independently, and an exact $`\gcd(H,H')`$ test on all 16,065 slices with $`2\le n\le 8`$ and $`r\le30`$ finds a repeated zero only at $`(4,1,2)`$.

## Nine to eighteen coordinates

For $`9\le n\le 18`$, every $`r\ge1`$ and every $`0<k<nr`$, $`H`$ has only simple negative zeros. This range is a computer-assisted proof with exact integer certificates. It is not part of the Lean formalization.

Instead of the Hermite matrix, the certificate tests signs on the negative axis.

- **Families.** Reflection gives $`k\le nr/2`$. For $`k\le r`$ the slice is the $`k`$-th dilate of a simplex, so $`H`$ depends only on $`k`$; use $`r=k=n+x`$. For $`r\ge2`$ and $`k>r`$, write $`k=ar+b`$ with $`0\le b<r`$. If $`b=0`$, put $`r=2+x`$. If $`b>0`$, put $`b=1+x`$ and $`r=2+Sx+y`$. Here $`S=2`$ in the last band of odd $`n`$, which keeps $`2b\le r`$, and $`S=1`$ otherwise. Members with $`k<n`$ are split off and checked as isolated slices, together with the slices with $`r=1`$ and those with $`r=k<n`$.
- **Sign tests.** Each family lies in one band, so each $`h_i`$ is a polynomial of total degree at most $`d`$ in $`x,y`$, so $`q^dH(-p/q)`$ is one too for a fixed test point $`-p/q`$. Each family carries $`d-1`$ test points $`t_1<\cdots<t_{d-1}<0`$. The forward-difference identity above proves $`h_d>0`$ and $`(-1)^{d-j}H(t_j)>0`$ for all $`x,y\ge0`$. With $`H(0)=1`$ and the sign $`(-1)^d`$ near $`-\infty`$, $`H`$ changes sign $`d`$ times on $`(-\infty,0)`$. Its $`d`$ zeros are therefore distinct and negative.
- **Isolated slices** are counted directly and pass the same test at their actual degree.

The certificate has 262 families and 815 isolated slices, and it checks 135,404 forward differences. Only the test points are stored, in [`signs/`](signs/). The replay rebuilds the case split from the rule above and recomputes everything else. It uses only the Python standard library and takes about three seconds:

```sh
python3 signs/replay.py
```

Formalizing this range in Lean is a natural next step.

## Reproduce the checks

Run the Python certificate with the standard library:

```sh
python3 verify.py
```

It checks 47,124 finite differences across 26 infinite families, plus 15 isolated slices. The eight-coordinate part checks 29,001 differences in six families and five isolated slices.

An independent audit, also standard-library Python, takes about 20 seconds:

```sh
python3 audit.py
```

It compares the $`h^*`$ formula with direct lattice-point counts, confirms that the families and isolated slices cover every reflected parameter pair, and finds no forward differences above the degree bound on an enlarged grid. It also counts real roots with exact Sturm sequences on random slices with $`r`$ up to $`10^6`$, and independently checks the [simple-zeros result](#simple-zeros). These checks support the proof but do not replace it.

A standalone Lean checker, which predates the formal proof and needs no Mathlib, uses the standard Lean 4.31.0 distribution:

~~~sh
lean CubeSliceCertificate.lean
~~~

Lean computes all values from the formulas. Its determinant code uses a division-free expansion by column subsets, independently of the Python fraction-free elimination. The file prints the axiom dependencies of the following results.

- `parameterCoverage` covers every reflected parameter pair. `NewtonExpansion.positive` shows that a certified sign pattern gives a positive polynomial value at all nonnegative integer parameters.
- `smallDimensionsArithmetic` checks all arithmetic through four coordinates in the kernel. `isolatedArithmetic` checks all 15 isolated slices in the kernel.
- `arithmeticCertificate` checks the full finite arithmetic through eight coordinates with `native_decide`, which trusts the Lean compiler for that computation. `certifiedExpansionPositive` shows that every certified Newton expansion is positive at all nonnegative integer parameters.

This standalone file does not prove that a certified Newton expansion equals the Hermite minor it was computed from. That identity follows from the degree bound $`D=2d(a-1)`$ and the forward-difference formula in the written proof. The file also leaves the link between lattice counts, Hermite determinants, and real-rootedness to the written proof. It formalizes only the case coverage, the sign-to-positivity implication, and the arithmetic certificates. The [formal proof](#formal-proof) has none of these gaps. [Lean's guide to validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

## Prior work

The [research discussion](https://github.com/PerAlexandersson/RealRooted/issues/2744) that poses this family as an open problem reported real-rootedness on December 8, 2026. That result covers slice heights $`3\le k\le 6`$ and their reflections, for arbitrary positive capacities. For cubes the reflected height is $`nr-k`$. The issue also records earlier partial results, including the second hypersimplex and the dilations $`P_{qr,n,qk}`$ with $`q\ge n-1`$.

[Nill's large-width theorem](https://arxiv.org/abs/2608.03635) proves real-rootedness in each fixed dimension once the lattice width exceeds a threshold depending on the dimension. On its own it does not settle every $`r`$ and $`k`$.

A non-exhaustive search found no earlier public proof with the exact scope above, so priority is not certified. This work addresses only the real-rootedness clause of Conjecture 5.12, not its splitting-interlacing clause.

## License

Apache License 2.0. See [LICENSE](LICENSE).
