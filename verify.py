#!/usr/bin/env python3
"""Certify real-rooted h* for equal-bound cube slices with 2–8 coordinates.

Complementing each coordinate reduces to k <= n*r/2.  Let L(m)
count integer points in the mth dilate and H(t) = (1-t)^n sum L(m)t^m.
In a band j*r < k <= (j+1)*r, inclusion-exclusion needs only
terms for 0,...,j.  At an upper endpoint the omitted term is zero.

Fix n, put d = n-1 and form the monic reciprocal z^d H(1/z).
Its power sums give a real Hankel matrix M. For real vectors v with
associated polynomial f, v^T M v = sum f(root)^2 with multiplicities.
If a nonreal conjugate pair exists, interpolate f to be i and -i
on that pair and zero elsewhere. Interpolation gives real f of degree
less than d and a negative quadratic form. Thus a positive definite
matrix certifies real roots. Boundary cases allow semidefiniteness and
are checked separately by all principal minors after dropping zero
leading coefficients of H.

By Cauchy-Binet, the size-b leading minor is the sum of squared
Vandermonde products on b-element subsets of the d roots. This is a
symmetric polynomial with degree at most 2*(b-1) in each root. Its
expression in elementary symmetric functions has ordinary degree at
most 2*(b-1): eliminating a leading monomial of exponent partition
lambda uses a product of lambda[0] elementary symmetric functions.
Each subtraction preserves the bound on degree in each root because
each elementary symmetric function has degree at most one in each root.

For linear parameters x and y, each reciprocal coefficient has total
degree at most d. The size-b leading minor thus has total degree at
most 2*d*(b-1) in x and y. Its forward differences at the origin are
the coefficients in the basis binom(x,i)*binom(y,j). Nonnegative
differences and a positive constant prove the minor positive at all
nonnegative integer parameters.
"""
from itertools import combinations
from math import comb


def coefficients(n, r, k, band):
    counts = [
        sum(
            (-1) ** j * comb(n, j) * comb(m * (k - j * r) + n - 1 - j, n - 1)
            for j in range(band + 1)
        )
        for m in range(n)
    ]
    return [
        sum((-1) ** (i - m) * comb(n, i - m) * counts[m] for m in range(i + 1))
        for i in range(n)
    ]


def hermite(h):
    degree = len(h) - 1
    sums = [degree]
    for i in range(1, 2 * degree - 1):
        value = -sum(h[j] * sums[i - j] for j in range(1, min(i - 1, degree) + 1))
        if i <= degree:
            value -= i * h[i]
        sums.append(value)
    return [[sums[i + j] for j in range(degree)] for i in range(degree)]


def leading_minors(matrix):
    size = len(matrix)
    previous = 1
    minors = []
    for i in range(size):
        pivot = matrix[i][i]
        assert pivot > 0, ("nonpositive leading minor", i, pivot)
        minors.append(pivot)
        for row in range(i + 1, size):
            for column in range(i + 1, size):
                numerator = pivot * matrix[row][column] - matrix[row][i] * matrix[i][column]
                value, remainder = divmod(numerator, previous)
                assert remainder == 0
                matrix[row][column] = value
        previous = pivot
    return minors


def differences(values):
    while values:
        yield values[0]
        values = [b - a for a, b in zip(values, values[1:])]


def certify_region(n, band, parameterize, variables):
    d = n - 1
    degree_limit = 2 * d * (d - 1)
    grid = [
        [
            leading_minors(hermite(coefficients(n, *parameterize(x, y), band)))
            for y in range(degree_limit - x + 1 if variables == 2 else 1)
        ]
        for x in range(degree_limit + 1)
    ]
    checked = 0
    for index in range(d):
        degree = 2 * d * index
        if variables == 1:
            diff = list(differences([row[0][index] for row in grid[: degree + 1]]))
            assert diff[0] > 0 and min(diff) >= 0
            checked += len(diff)
            continue
        rows = [
            list(differences([cell[index] for cell in row[: degree - x + 1]]))
            for x, row in enumerate(grid[: degree + 1])
        ]
        assert rows[0][0] > 0
        for j in range(degree + 1):
            diff = list(differences([row[j] for row in rows[: degree - j + 1]]))
            assert min(diff) >= 0, ("negative finite difference", n, band, index, j)
            checked += len(diff)
    return checked


def determinant(matrix):
    if not matrix:
        return 1
    return sum(
        (-1) ** j * value * determinant([row[:j] + row[j + 1 :] for row in matrix[1:]])
        for j, value in enumerate(matrix[0])
        if value
    )


def certify_point(n, r, k):
    h = coefficients(n, r, k, k // r)
    while len(h) > 1 and h[-1] == 0:
        h.pop()
    matrix = hermite(h)
    for size in range(1, len(matrix) + 1):
        for indices in combinations(range(len(matrix)), size):
            assert determinant([[matrix[i][j] for j in indices] for i in indices]) >= 0
    return h


def main():
    total = 0
    start = {2: 2, 3: 2, 4: 2, 5: 3, 6: 3, 7: 4, 8: 4}
    # On s=1, handle these initial widths as individual cases.
    first_widths = {4: (1,), 5: (1,), 6: (1, 0), 7: (2, 1), 8: (2, 1, 0)}
    for n in range(2, 9):
        threshold = start[n]
        # The k <= r slice depends on k alone and k=1 has H(t)=1.
        regions = [(0, lambda x, y: (threshold + x, threshold + x), 1)]
        points = [(k, k) for k in range(2, threshold)]
        for band in range(1, n // 2):
            # r = (r - s) + s and k = band*r + s, with 1 <= s <= r.
            small = first_widths[n][band - 1]
            if small:
                regions.append(
                    (band, lambda x, y, j=band: (x + y + 2, j * (x + y + 2) + y + 2), 2)
                )
                regions.append(
                    (band, lambda x, y, j=band, a=small: (x + a + 1, j * (x + a + 1) + 1), 1)
                )
                points.extend((r, band * r + 1) for r in range(1, small + 1))
            else:
                regions.append(
                    (band, lambda x, y, j=band: (x + y + 1, j * (x + y + 1) + y + 1), 2)
                )
        if n % 2:
            # With an odd coordinate count, the last band has 1 <= s <= r/2.
            band = n // 2
            regions.append(
                (band, lambda x, y, j=band: (x + 2 * (y + 1), j * (x + 2 * (y + 1)) + y + 1), 2)
            )
        checked = sum(certify_region(n, *region) for region in regions)
        boundary = [(r, k, certify_point(n, r, k)) for r, k in points]
        total += checked
        print(f"n={n}: {len(regions)} regions, {checked} finite differences. Boundary cases {boundary}", flush=True)
    print(f"PASS. All 2–8-coordinate equal-bound cube slices. {total} finite differences.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization so all proof checks execute.")
    main()
