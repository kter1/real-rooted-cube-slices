#!/usr/bin/env python3
"""Replay the sign certificates for cube slices with 9 to 18 coordinates.

Claim: for 9 <= n <= 18, every r >= 1 and every 0 < k < nr, the Ehrhart
h*-polynomial H of {x in [0,r]^n : x_1 + ... + x_n = k} has only simple
negative zeros.  Standard library only; all arithmetic is exact.

Method (details in ../README.md):
  * Reflection reduces to k <= nr/2.  For k <= r the slice is the k-th dilate
    of the standard simplex, so H depends only on k.
  * The remaining pairs split into finitely many affine families
    (r, k) = (R + dr.(x, y), K + dk.(x, y)), x, y >= 0, plus isolated pairs.
    The split is rebuilt here from the rule, not read from the files.
  * In a family every coefficient of H is a polynomial of total degree at most
    D = n - 1 in (x, y), and so is Q^D H(-p/Q) for a fixed test point -p/Q.
    Nonnegative forward differences at the origin, with a positive constant
    term, make such a polynomial positive at every x, y >= 0.
  * Certified: the top coefficient h_D > 0, and at D - 1 test points
    t_1 < ... < t_{D-1} < 0 the sign of H(t_j) is (-1)^(D-j).  With H(0) = 1
    and the sign (-1)^D near minus infinity, H changes sign D times on
    (-inf, 0), so its D zeros are distinct and negative.
  * Isolated pairs are counted directly and certified the same way at their
    actual degree.
"""
import json
import sys
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent


# ---------- lattice counts and h* ----------
def count(n, r, k, m):
    """Points of the m-th dilate: x in {0..mr}^n with sum mk (inclusion-exclusion)."""
    if m == 0:
        return 1
    total = 0
    for i in range(n + 1):
        rest = m * k - i * (m * r + 1)
        if rest < 0:
            break
        total += (-1) ** i * comb(n, i) * comb(rest + n - 1, n - 1)
    return total


def count_direct(n, r, k, m):
    """The same count by dynamic programming over the coordinates."""
    target, cap = m * k, m * r
    ways = [1] + [0] * target
    for _ in range(n):
        new, running = [0] * (target + 1), 0
        for s in range(target + 1):
            running += ways[s]
            if s > cap:
                running -= ways[s - cap - 1]
            new[s] = running
        ways = new
    return ways[target]


def hstar(n, r, k, counter=count):
    """h_0, ..., h_{n-1}; the coefficients from degree n on vanish (checked)."""
    L = [counter(n, r, k, m) for m in range(n + 2)]
    h = [sum((-1) ** (i - m) * comb(n, i - m) * L[m] for m in range(i + 1)) for i in range(n + 2)]
    assert h[n] == h[n + 1] == 0
    return h[:n]


def value(h, p, q):
    """q^deg * H(-p/q) for integers p, q > 0."""
    d = len(h) - 1
    return sum(c * (-p) ** i * q ** (d - i) for i, c in enumerate(h))


# ---------- the case split ----------
def shifted(f, x, y=0):
    g = dict(f)
    g["R"] = f["R"] + f["dr"][0] * x + (f["dr"][1] * y if f["dim"] == 2 else 0)
    g["K"] = f["K"] + f["dk"][0] * x + (f["dk"][1] * y if f["dim"] == 2 else 0)
    return g


def ray(f, j):
    return {**f, "dim": 1, "dr": [f["dr"][j]], "dk": [f["dk"][j]]}


def split(n):
    """Families and isolated pairs (r, k) covering every reflected slice."""
    fams, isolated = [], [(1, k) for k in range(2, n // 2 + 1)]
    base = []
    for a in range(1, n // 2 + 1):
        if a > 1:  # k = a*r, r = 2 + x
            base.append({"a": a, "dim": 1, "R": 2, "K": 2 * a, "dr": [1], "dk": [a]})
        if 2 * a < n:  # k = a*r + b, b = 1 + x, r = 2 + S*x + y  (S = 2 keeps 2b <= r)
            S = 2 if 2 * a + 1 == n else 1
            base.append({"a": a, "dim": 2, "R": 2, "K": 2 * a + 1, "dr": [S, 1], "dk": [a * S + 1, a]})
    for f in base:  # split off members with k < n (their H may have lower degree)
        x = 0
        while shifted(f, x)["K"] < n:
            g = shifted(f, x)
            if f["dim"] == 1:
                isolated.append((g["R"], g["K"]))
            else:
                y = 0
                while shifted(g, 0, y)["K"] < n:
                    isolated.append((shifted(g, 0, y)["R"], shifted(g, 0, y)["K"]))
                    y += 1
                fams.append(ray(shifted(g, 0, y), 1))
            x += 1
        fams.append(shifted(f, x))
    # k <= r: H depends only on k, represented by r = k.
    fams.append({"a": 0, "dim": 1, "R": n, "K": n, "dr": [1], "dk": [1]})
    isolated += [(k, k) for k in range(2, n)]
    return fams, isolated


def key(f):
    return (f["a"], f["dim"], f["R"], f["K"], tuple(f["dr"]), tuple(f["dk"]))


def member(f, x, y):
    g = shifted(f, x, y)
    return g["R"], g["K"]


# ---------- certificates ----------
def differences(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b - a for a, b in zip(vals, vals[1:])]
    return out


def positive_everywhere(fn, D, dim):
    """True if a polynomial of total degree <= D has nonnegative forward
    differences at the origin and a positive constant term."""
    if dim == 1:
        coeffs = differences([fn(x, 0) for x in range(D + 1)])
    else:
        rows = [differences([fn(x, y) for y in range(D - x + 1)]) for x in range(D + 1)]
        coeffs = [c for v in range(D + 1) for c in differences([rows[x][v] for x in range(D - v + 1)])]
    return coeffs[0] > 0 and min(coeffs) >= 0, len(coeffs)


def nodes_ok(ps, q, count_needed):
    return q > 0 and len(ps) == count_needed and all(p > 0 for p in ps) and ps == sorted(set(ps), reverse=True)


def replay(n):
    D = n - 1
    W = json.loads((HERE / f"witness-{n}.json").read_text())
    assert W["n"] == n
    fams, isolated = split(n)
    assert sorted(key(c["f"]) for c in W["families"]) == sorted(key(f) for f in fams)
    assert sorted((i["r"], i["k"]) for i in W["isolated"]) == sorted(isolated)

    checked = 0
    for c in W["families"]:
        f, q = c["f"], int(c["Q"])
        ps = [int(p) for p in c["nodes"]]  # test points t_j = -p_j/q, most negative first
        assert nodes_ok(ps, q, D - 1)
        a = f["a"]
        # Every member stays in one inclusion-exclusion band with n <= k <= nr/2, r >= 2
        # (simplex family: k = r >= n).
        assert f["R"] >= 2 and f["K"] >= n and 2 * f["K"] <= n * f["R"]
        assert a * f["R"] <= f["K"] <= (a + 1) * f["R"]
        for j in range(f["dim"]):
            assert 0 <= f["dk"][j] and 2 * f["dk"][j] <= n * f["dr"][j]
            assert a * f["dr"][j] <= f["dk"][j] <= (a + 1) * f["dr"][j]
        if a == 0:
            assert f["K"] == f["R"] and f["dk"] == f["dr"]
        cache = {}

        def h_at(x, y):
            if (x, y) not in cache:
                cache[x, y] = hstar(n, *member(f, x, y))
            return cache[x, y]

        ok, m = positive_everywhere(lambda x, y: h_at(x, y)[D], D, f["dim"])
        assert ok, ("top coefficient", n, f)
        checked += m
        for j, p in enumerate(ps, start=1):
            s = (-1) ** (D - j)
            ok, m = positive_everywhere(lambda x, y: s * value(h_at(x, y), p, q), D, f["dim"])
            assert ok, ("sign", n, f, j)
            checked += m

    for i in W["isolated"]:
        r, k = i["r"], i["k"]
        h = hstar(n, r, k, counter=count_direct)
        assert h == hstar(n, r, k)
        while h[-1] == 0:
            h.pop()
        d = len(h) - 1
        q, ps = int(i["Q"]), [int(p) for p in i["nodes"]]
        assert d == i["d"] and h[0] == 1 and h[d] > 0 and nodes_ok(ps, q, max(0, d - 1))
        for j, p in enumerate(ps, start=1):
            v = value(h, p, q)
            assert v != 0 and (v > 0) == ((d - j) % 2 == 0), ("isolated sign", n, r, k, j)

    # Finite sanity check of the split (the rule itself covers every pair).
    where = {}
    for idx, f in enumerate(fams):
        for x in range(0, 60):
            for y in range(0, 60 if f["dim"] == 2 else 1):
                r, k = member(f, x, y)
                if r <= 40:
                    where.setdefault((r, k), []).append(idx)
    for r, k in isolated:
        where.setdefault((r, k), []).append("isolated")
    for r in range(1, 41):
        for k in range(2, n * r // 2 + 1):
            rep = (k, k) if k <= r else (r, k)
            assert len(where.get(rep, [])) == 1, ("coverage", n, r, k)
    return len(W["families"]), len(W["isolated"]), checked


def main():
    total = 0
    for n in range(9, 19):
        f, i, c = replay(n)
        total += c
        print(f"n={n}: {f} families, {i} isolated slices, {c} nonnegative differences", flush=True)
    print(f"PASS. 9-18 coordinates: simple negative zeros. {total} differences.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks execute.")
    main()
