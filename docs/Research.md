# Real-rootedness and multiplicity for equal-bound cube slices through eighteen coordinates

## Statement

For integers $`2\le n\le18`$, $`r\ge1`$ and $`0<k<nr`$ let $`H`$ be determined by

```math
\sum_{m\ge0}\left|\left\{x\in\{0,\ldots,mr\}^n:\sum_i x_i=mk\right\}\right|t^m
=\frac{H(t)}{(1-t)^n}.
```

Every complex zero is strictly negative and real. A repeated zero occurs exactly at
$`(n,r,k)=(4,1,2)`$, where $`H(t)=(1+t)^2`$. With $`s=\min(k,nr-k)`$,

```math
\deg H=n-\lceil n/s\rceil .
```

The constant case has no zeros. The height and common capacity are unrestricted.
The formal statement is [cubeSliceClassification_le18](../formal/CubeFormal/Classification.lean).
The [numerator identity](../formal/CubeFormal/Result.lean) connects it to the counts above.

This gives a bounded-coordinate special case of the real-rootedness assertion in
[Ferroni and McGinnis, Conjecture 5.12](https://arxiv.org/html/2202.11808v2#S5.SS3).
The questions for arbitrary dimension, unequal bounds and unit-split interlacing remain outside the theorem.

## Counting and degree

Set $`D=n-1`$. Inclusion–exclusion gives the count

```math
L(m)=\sum_{j=0}^n(-1)^j\binom nj\binom{m(k-jr)+D-j}{D},
```

with a binomial taken as zero below its lower argument. In a band $`ar\le k\le(a+1)r`$
with $`0\le a<n`$, terms with $`j>a`$ vanish. For $`j\le a`$ the upper argument is nonnegative,
so falling products give the counts even when the binomial vanishes. A polynomial of degree
at most $`D`$ has zero $`n`$-th differences. Consequently

```math
h_i=[t^i]H=\sum_{j=0}^i(-1)^j\binom nj L(i-j),\qquad h_i=0\quad(i\ge n).
```

The degree formula is a standard consequence of [degree and codegree, Definition 3.3 and Remark 3.4](https://arxiv.org/pdf/1805.02967#page=6).
A relative interior lattice point in the $`m`$-th dilation must have all coordinates between
$`1`$ and $`mr-1`$. These bounds realize every integral sum from $`n`$ to $`n(mr-1)`$ when
$`mr\ge2`$. Both inequalities on $`mk`$ hold exactly when $`ms\ge n`$, which itself implies
$`mr\ge2`$. The smallest positive $`m`$ is therefore $`\lceil n/s\rceil`$.
The Lean proof checks the leading and vanishing coefficients directly, independently of this geometric argument.

## Why finitely many cases suffice

Complementing all coordinates replaces $`k`$ by $`nr-k`$. Work with $`2k\le nr`$.

* At $`k=1`$ the numerator is one. For $`2\le k\le r`$ the upper bounds are redundant,
  so replace $`r`$ by $`k`$. The representatives with $`k<n`$ are individual cases and
  $`r=k=n+x`$ is one infinite family.
* The case $`r=1`$ now contributes only finitely many representatives. Otherwise
  $`k>r`$ and $`r\ge2`$. Write $`k=ar+b`$ with $`0\le b<r`$.
  At $`b=0`$ take $`r=2+x`$. At $`b>0`$ take $`b=1+x`$ and $`r=2+Sx+y`$,
  with $`S=2`$ if $`2a+1=n`$ and $`S=1`$ otherwise. The former choice enforces
  $`2b\le r`$ in the last odd band. In every case $`x,y`$ are nonnegative integers.
* For each fixed band $`k`$ grows strictly with every free parameter. In two variables,
  split off the finitely many rows starting below $`k=n`$. Each such row is a finite
  initial segment followed by a ray. The remaining quadrant and all rays have
  $`k\ge n`$. The one-variable case has only an initial segment and a ray.

Generated Lean case splits prove coverage for **all** $`r,k`$ by linear arithmetic once
$`n`$ and the band are fixed. Counting the input records or testing a bounded grid would
not establish this step. For example, [the nine-coordinate proof](../formal/CubeFormal/Signs9.lean)
ends with the theorem `covered9`.

## Root arguments

For $`2\le n\le8`$, the [Hermite argument](../README.md#proof) proves reality.
Positive definite moment matrices give simplicity, using the actual degree on isolated
slices. The exception has counts $`1,6,19,44`$ at dilations zero through three, giving
coefficients $`1,2,1,0`$. The additional sign certificates prove positivity on the
nonnegative real axis and the exact degree. The Hermite and sign calculations use
different parameter decompositions.

For $`9\le n\le18`$, take a polynomial of actual degree $`d`$ with $`h_d>0`$ and $`H(0)=1`$.
The certificate supplies $`d-1`$ ordered rational points $`t_1<\cdots<t_{d-1}<0`$
with $`(-1)^{d-j}H(t_j)>0`$. At a sufficiently negative argument the sign is $`(-1)^d`$.
Consecutive points, including this left endpoint and zero, bound $`d`$ disjoint open
intervals. Continuity gives a root in each. The bound on the cardinality of the
complex root multiset leaves no room for multiplicity or additional roots.
[The alternating-sign theorem](../formal/CubeFormal/Alternating.lean) uses only these
polynomial hypotheses. Degree one uses the two endpoints alone. Constants are handled separately.

## Checking an infinite family

For $`t=-p/q`$, $`q>0`$, the expression

```math
D!\,q^d H(-p/q)=\sum_{i=0}^d (D!h_i)(-p)^i q^{d-i}
```

has integer polynomial coefficients in $`x,y`$. The factor $`D!`$ clears falling-product
denominators uniformly. A signed expression is positive everywhere on the quadrant if
its constant term is positive and all monomial coefficients are nonnegative.

To certify the coefficients, substitute $`x=B,\ y=B^{18}`$ where $`B=2^{1537}`$.
The proof checks the exponent bounds, including absence of collisions, and a bound
strictly below $`B/2`$ on the sum of absolute uncollected term coefficients. A high-bit
test then certifies that every collected coefficient is nonnegative. The separately
proved equality `fast_eq` permits reuse of intermediate counts. Individual points only
require evaluation at the origin, with a check of every coefficient above the claimed degree.

| Sign proof range | Affine families | Individual representatives | Role |
|---|---:|---:|---|
| 2–8 | 41 | 65 | Positive coefficients through the actual degree |
| 9–18 | 262 | 815 | Leading coefficient and alternating evaluations |

The 3,507 family expressions in the second row include one leading coefficient per
family. The Python replay instead tests 135,404 forward differences. Both use the
same published rational nodes. The Lean proof has no dependency on Python returning
a correct result.

## Lattice width and prior work

For $`n\ge2`$, the width in the affine lattice of the slice is

```math
\operatorname{width}(P_{r,n,k})=\min(r,k,nr-k).
```

To see this, reflect if necessary and write $`s=\min(k,nr-k)`$, so $`s\le nr/2`$.
Let $`w=\min(r,s)`$. Any single coordinate takes values in $`[0,w]`$, giving the
upper bound.

For the reverse inequality, take any nonzero integral linear functional on the
difference lattice $`\{v\in\mathbb Z^n:\sum_i v_i=0\}`$. The differences $`e_i-e_j`$
generate this lattice, so the functional takes a nonzero integer value on some
$`e_i-e_j`$. Place $`(w,0)`$ in those two coordinates and distribute $`s-w`$ among
the others. This is feasible with integral coordinates since $`s-w=0`$ for
$`s\le r`$, and otherwise $`s-w=s-r\le(n-2)r`$. Swapping the two entries gives
another point of the slice. The functional changes by at least $`w`$ in absolute
value, proving the lower bound.

[Nill, Theorem 1.1](https://arxiv.org/pdf/2608.03635#page=1) gives $`n-1`$ distinct
negative roots whenever this width exceeds a constant $`C_{n-1}`$ depending only
on dimension. For $`s\le r`$ the slice is a dilated simplex up to reflection.
For $`s>r`$ the width is $`r`$, so for each fixed $`n`$ only finitely many pairs in
that range fall outside Nill's sufficient condition. The paper does not give a
numerical value for the threshold. The classification here covers every admissible
pair for $`2\le n\le18`$, including all small widths.

This width argument explains the overlap with prior work. The Lean proof of
the classification uses neither the width identity nor Nill's theorem.

## Context and limits

[RealRooted issue 2744](https://github.com/PerAlexandersson/RealRooted/issues/2744)
records several overlapping results, including
[the December 8 report for ranks and coranks 3–6](https://github.com/PerAlexandersson/RealRooted/issues/2744#issuecomment-7515032152)
for arbitrary capacities. Our coordinate bound allows all heights at equal capacity.

There is also overlap at integral central heights for $`n\ge3`$ and $`r\ge2`$.
The $`r=2`$ central slice translates to the zero-sum section of $`[-1,1]^n`$.
Cyclic differences of integer potentials modulo constants identify this section
with the polar of the cycle's symmetric edge polytope. At height $`nr/2`$ the
Ehrhart polynomial is obtained by substituting $`rm/2`$ in that of the $`r=2`$
slice. Equality at even $`m`$ suffices to identify the polynomials. Combine
[Ohsugi–Tsuchiya, Theorem 1.4](https://arxiv.org/pdf/2610.06419#page=3) with
[Konoike, Theorem 1.4](https://arxiv.org/html/2504.21395)
for magic positivity under this scaling and hence real-rootedness.

The [earlier archive](https://doi.org/10.5281/zenodo.25129210) contains the
through-eight formalization and the 9–18 Python certificates. This extension uses AI
assistance. The proof check establishes the stated implications in Lean. Priority,
mathematical significance and external review are separate questions. See the
[reviewer guide](../formal/README.md) for reproduction and trust assumptions.
