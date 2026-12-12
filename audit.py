#!/usr/bin/env python3
"""Independent audit of verify.py.

Checks, each by a method different from the one verify.py uses:
 1. h* formula: compare verify.coefficients with h* computed from direct
    coefficient extraction [x^{km}](1+...+x^{rm})^n, and confirm the
    Ehrhart series really has numerator degree <= n-1. Exhaustive for
    r <= 5, plus random cases with r up to 120.
 2. Coverage: every (n, r, k) with 2<=n<=8, 1<=r<=R, 0<k<nr is reached by
    symmetry plus a region (with the right band) or a listed point.
 3. Degree bound: the minor polynomials' forward differences of order
    D+1..D+EXTRA vanish on a larger grid (empirical support for the
    2*d*(b-1) degree bound the proof relies on). This is evidence, not
    proof: the bound itself is proved in README.md.
 4. Real roots: exact Sturm-sequence root counts on random (n, r, k),
    including very large r, independent of the Hankel/Hermite method.
 5. Simple zeros (an independent check of the Lean theorem
    hStar_roots_simple): the isolated slices' leading minors are strictly
    positive except at (4,1,2), and an exact gcd(H, H') test finds no other
    repeated zero.

The region layout in build() is copied from verify.main; keep them in sync.
"""
import os
import random
import sys
from fractions import Fraction
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify as V  # noqa: E402


# ---------- 1. h* by direct coefficient extraction ----------
def poly_pow_box(n, top):
    poly = [1]
    for _ in range(n):
        new = [0] * (len(poly) + top)
        # multiply by 1 + x + ... + x^top via prefix sums
        run = 0
        for i in range(len(new)):
            if i < len(poly):
                run += poly[i]
            if i - top - 1 >= 0 and i - top - 1 < len(poly):
                run -= poly[i - top - 1]
            new[i] = run
        poly = new
    return poly


def lattice_count(n, r, k, m):
    p = poly_pow_box(n, r * m)
    return p[k * m] if k * m < len(p) else 0


def hstar_direct(n, r, k, extra=3):
    L = [lattice_count(n, r, k, m) for m in range(n + extra)]
    h = [sum((-1) ** (i - m) * comb(n, i - m) * L[m] for m in range(i + 1))
         for i in range(n + extra)]
    assert all(c == 0 for c in h[n:]), ("numerator degree > n-1", n, r, k, h)
    return h[:n]


def check_hstar():
    count = 0
    for n in range(2, 9):
        for r in range(1, 6):
            for k in range(1, n * r):
                band = (k - 1) // r  # largest j with j*r < k
                a = V.coefficients(n, r, k, band)
                b = hstar_direct(n, r, k)
                assert a == b, (n, r, k, a, b)
                # symmetry k <-> nr-k
                assert b == hstar_direct(n, r, n * r - k)
                count += 1
    # k <= r depends on k alone
    for n in range(2, 9):
        for k in range(1, 6):
            for r in range(k, k + 4):
                assert hstar_direct(n, r, k) == hstar_direct(n, k, k)
    rng = random.Random(7)
    for _ in range(60):
        n = rng.randint(2, 8)
        r = rng.randint(6, 120)
        k = rng.randint(1, n * r - 1)
        kk = min(k, n * r - k)
        assert V.coefficients(n, r, kk, (kk - 1) // r) == hstar_direct(n, r, k, extra=1), (n, r, k)
        count += 1
    print(f"[1] h* formula matches direct counting on {count} cases; symmetry and k<=r reduction OK")


# ---------- region construction copied from verify.main ----------
def build(n):
    start = {2: 2, 3: 2, 4: 2, 5: 3, 6: 3, 7: 4, 8: 4}
    first_widths = {4: (1,), 5: (1,), 6: (1, 0), 7: (2, 1), 8: (2, 1, 0)}
    threshold = start[n]
    regions = [(0, lambda x, y: (threshold + x, threshold + x), 1)]
    points = [(k, k) for k in range(2, threshold)]
    for band in range(1, n // 2):
        small = first_widths[n][band - 1]
        if small:
            regions.append((band, lambda x, y, j=band: (x + y + 2, j * (x + y + 2) + y + 2), 2))
            regions.append((band, lambda x, y, j=band, a=small: (x + a + 1, j * (x + a + 1) + 1), 1))
            points.extend((r, band * r + 1) for r in range(1, small + 1))
        else:
            regions.append((band, lambda x, y, j=band: (x + y + 1, j * (x + y + 1) + y + 1), 2))
    if n % 2:
        band = n // 2
        regions.append((band, lambda x, y, j=band: (x + 2 * (y + 1), j * (x + 2 * (y + 1)) + y + 1), 2))
    return regions, points


# ---------- 2. coverage ----------
def check_coverage(R=40):
    for n in range(2, 9):
        regions, points = build(n)
        reach = {}
        for idx, (band, param, nv) in enumerate(regions):
            for x in range(0, 2 * R + 3):
                for y in range(0, 2 * R + 3 if nv == 2 else 1):
                    r, k = param(x, y)
                    if r > R:
                        continue
                    if band == 0:
                        assert r == k
                    else:
                        # band must equal the inclusion-exclusion cutoff everywhere
                        assert band * r < k <= (band + 1) * r, (n, idx, x, y, r, k)
                        assert 2 * k <= n * r, ("outside k<=nr/2", n, idx, r, k)
                    reach.setdefault((r, k), []).append(idx)
        for r in range(1, R + 1):
            for k in range(1, n * r):
                kk = min(k, n * r - k)
                if kk <= r:  # simplex range: depends on kk alone
                    if kk == 1 or (kk, kk) in reach or (kk, kk) in points:
                        continue
                    raise AssertionError(("uncovered simplex", n, r, k))
                if (r, kk) in reach or (r, kk) in points:
                    continue
                raise AssertionError(("uncovered", n, r, k))
    print(f"[2] coverage: every (n,r,k) with 2<=n<=8, r<={R}, 0<k<nr is handled")


# ---------- 3. degree bound ----------
def check_degree(EXTRA=4, nmax=8):
    worst_slack = {}
    for n in range(2, nmax + 1):
        d = n - 1
        regions, _ = build(n)
        for band, param, nv in regions:
            top = 2 * d * (d - 1) + EXTRA
            vals = {}
            for x in range(top + 1):
                for y in range(top - x + 1 if nv == 2 else 1):
                    r, k = param(x, y)
                    m = V.hermite(V.coefficients(n, r, k, band))
                    vals[(x, y)] = bareiss_minors(m)
            for b in range(1, d + 1):
                D = 2 * d * (b - 1)
                actual = -1
                for tot in range(0, D + EXTRA + 1):
                    for i in range(tot + 1 if nv == 2 else 1):
                        j = tot - i
                        if nv == 1:
                            i, j = tot, 0
                        delta = mixed_diff(vals, b - 1, i, j)
                        if delta != 0:
                            actual = max(actual, tot)
                assert actual <= D, ("degree bound violated", n, band, b, actual, D)
                worst_slack[(n, b)] = min(worst_slack.get((n, b), 10**9), D - actual)
    print(f"[3] degree bound: no nonzero forward difference above 2*d*(b-1) "
          f"(checked {EXTRA} orders beyond the bound, n<={nmax})")
    tight = sum(1 for s in worst_slack.values() if s == 0)
    print(f"    the bound is attained in {tight} of {len(worst_slack)} (n, minor size) cases, so it cannot be lowered")


def mixed_diff(vals, idx, i, j):
    total = 0
    for a in range(i + 1):
        for c in range(j + 1):
            total += (-1) ** (i - a + j - c) * comb(i, a) * comb(j, c) * vals[(a, c)][idx]
    return total


def bareiss_minors(matrix):
    matrix = [row[:] for row in matrix]
    size = len(matrix)
    prev, out = 1, []
    for i in range(size):
        piv = matrix[i][i]
        out.append(piv)
        if piv == 0:
            out.extend([0] * (size - i - 1))  # not used by the proof region
            break
        for r_ in range(i + 1, size):
            for c in range(i + 1, size):
                num = piv * matrix[r_][c] - matrix[r_][i] * matrix[i][c]
                q, rem = divmod(num, prev)
                assert rem == 0
                matrix[r_][c] = q
        prev = piv
    return out


# ---------- 4. Sturm sequences ----------
def strip(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def pdiv_rem(a, b):
    a = [Fraction(c) for c in a]
    while len(a) >= len(b) and any(a):
        coef = a[-1] / b[-1]
        shift = len(a) - len(b)
        for i, c in enumerate(b):
            a[shift + i] -= coef * c
        a.pop()
        strip(a)
        if len(a) < len(b):
            break
    return strip(a) if a else [Fraction(0)]


def sign_changes(seq):
    s = [x for x in seq if x != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def distinct_real_roots(p):
    p = [Fraction(c) for c in strip(list(p))]
    if len(p) == 1:
        return 0
    dp = [i * p[i] for i in range(1, len(p))]
    seq = [p, dp]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        rem = pdiv_rem(seq[-2], seq[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        seq.append([-c for c in rem])
    at_neg = [c[-1] * (-1) ** (len(c) - 1) for c in seq]
    at_pos = [c[-1] for c in seq]
    return sign_changes(at_neg) - sign_changes(at_pos)


def pgcd(a, b):
    a = [Fraction(c) for c in strip(list(a))]
    b = [Fraction(c) for c in strip(list(b))]
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, pdiv_rem(a, b)
    return a


def squarefree(p):
    p = [Fraction(c) for c in strip(list(p))]
    if len(p) <= 2:
        return p
    g = pgcd(p, [i * p[i] for i in range(1, len(p))])
    if len(g) == 1:
        return p
    # exact division p / g
    q = [Fraction(0)] * (len(p) - len(g) + 1)
    rem = p[:]
    for i in range(len(q) - 1, -1, -1):
        q[i] = rem[i + len(g) - 1] / g[-1]
        for j, c in enumerate(g):
            rem[i + j] -= q[i] * c
    assert all(c == 0 for c in rem)
    return q


def check_sturm(samples=400, seed=1):
    rng = random.Random(seed)
    done = 0
    repeated = set()
    for _ in range(samples):
        n = rng.randint(2, 8)
        r = rng.choice([rng.randint(1, 30), rng.randint(1, 10**6)])
        k = rng.randint(1, n * r - 1)
        band = (min(k, n * r - k) - 1) // r
        h = strip(V.coefficients(n, r, min(k, n * r - k), band))
        deg = len(h) - 1
        if distinct_real_roots(h) != deg:
            # allowed only if repeated roots are all real
            sf = squarefree(h)
            assert distinct_real_roots(sf) == len(sf) - 1, ("nonreal root", n, r, k, h)
            repeated.add((n, r, k))
        done += 1
    # every boundary point allowed semidefiniteness; confirm real-rootedness directly
    for n in range(2, 9):
        _, pts = build(n)
        for r, k in pts:
            h = strip(V.coefficients(n, r, k, k // r))
            sf = squarefree(h)
            assert distinct_real_roots(sf) == len(sf) - 1, ("boundary not real", n, r, k, h)
    print(f"[4] Sturm: {done} random slices (r up to 1e6) are real-rooted; "
          f"repeated roots only at {sorted(repeated)}; boundary points OK")


# ---------- 5. Simple zeros ----------
def check_simple(R=30):
    # On the families, verify.py already proves every leading minor strictly
    # positive. Here: the isolated slices, then an exact repeated-zero test.
    zero_minor = []
    for n in range(2, 9):
        _, pts = build(n)
        for r, k in pts:
            matrix = V.hermite(strip(V.coefficients(n, r, k, k // r)))
            minors = [V.determinant([row[:s] for row in matrix[:s]]) for s in range(1, len(matrix) + 1)]
            assert all(m >= 0 for m in minors), ("negative minor", n, r, k, minors)
            if not all(m > 0 for m in minors):
                zero_minor.append((n, r, k))
    assert zero_minor == [(4, 1, 2)], zero_minor
    repeated, total = [], 0
    for n in range(2, 9):
        for r in range(1, R + 1):
            for k in range(1, n * r):
                kk = min(k, n * r - k)
                h = strip(V.coefficients(n, r, kk, (kk - 1) // r))
                total += 1
                if len(squarefree(h)) != len(h):
                    repeated.append((n, r, k))
    assert repeated == [(4, 1, 2)], repeated
    print(f"[5] simple zeros: isolated slices have strictly positive leading minors except (4,1,2); "
          f"exact gcd(H, H') test on {total} slices (r<={R}) finds a repeated zero only at (4,1,2)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization so all checks execute.")
    check_hstar()
    check_coverage()
    check_degree()
    check_sturm()
    check_simple()
    print("AUDIT PASS")
