# SPDX-License-Identifier: Apache-2.0
"""Checks for hypertree-torsion.pdf (h_d and L_d). Needs NumPy.

1. The completion identity and the kernel bound for all hypertrees with
   d = 2 and n = 5, 6 (exact integers).
2. Estimates of the two spectral integrals by the cavity recursion for
   matchings on random graphs with the two limiting local structures."""
import sys
from fractions import Fraction
from itertools import combinations
from math import comb, exp, log, sqrt

import numpy as np


def determinant(m):
    m, n, sign, prev = [list(map(int, r)) for r in m], len(m), 1, 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if m[i][k]), None)
            if swap is None:
                return 0
            m[k], m[swap], sign = m[swap], m[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * (m[-1][-1] if n else 1)


def identity(n, tests, rng):
    d, a = 2, 3
    rows = {r: i for i, r in enumerate(combinations(range(n), d))}
    cols = list(combinations(range(n), a))
    mat = np.zeros((len(rows), len(cols)), dtype=np.int64)
    for j, c in enumerate(cols):
        for i in range(a):
            mat[rows[c[:i] + c[i + 1:]], j] = (-1) ** i
    s, m = comb(n - 1, d), len(cols)
    star = [i for r, i in rows.items() if 0 not in r]
    trees = {}
    for t in combinations(range(m), s):
        h = round(abs(np.linalg.det(mat[np.ix_(star, t)].astype(float))))
        if h:
            trees[t] = h * h * n ** comb(n - 2, d - 1)
    assert sum(trees.values()) == n**s
    names = list(trees)
    for t in (Fraction(1, 10), Fraction(1, 2)):
        for i in rng.integers(0, len(names), tests):
            base, total, mass = set(names[i]), Fraction(0), Fraction(0)
            kernel = [sum((t / n) ** k * comb(c, s - k) for k in range(s + 1)) for c in range(s + 1)]
            for b, w in trees.items():
                value = kernel[len(base.intersection(b))]
                total += value * w
                mass += value
            part = mat[:, names[i]]
            gram = (part.T @ part) * t.denominator + t.numerator * np.eye(s, dtype=np.int64)
            assert total == Fraction(determinant(gram.tolist()), t.denominator**s)
            assert mass <= exp(2 * s * sqrt(t / a))
    print(f"n={n}: {len(trees)} hypertrees, identity and kernel bound hold")


def pressure(flat, size, columns, a, eps, rounds):
    c = np.full(columns * a, 0.5)
    for _ in range(rounds):
        total = np.bincount(flat, c, size)
        rho = 1 / (eps + (1 - eps) * np.maximum(total[flat] - c, 0))
        square = rho.reshape(columns, a)
        c = np.sqrt(c / (1 + (1 - eps) * (square.sum(1, keepdims=True) - square)).ravel())
    total = np.bincount(flat, c, size)
    rho = 1 / (eps + (1 - eps) * np.maximum(total[flat] - c, 0))
    value = np.log(eps + (1 - eps) * total).sum()
    value += np.log1p((1 - eps) * rho.reshape(columns, a).sum(1)).sum()
    return (value - np.log1p((1 - eps) * rho * c).sum()) / size


def root(a):
    lo, hi = 1e-9, float(a)
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if 1 / mid - 1 / (exp(mid) - 1) > 1 / a else (lo, mid)
    return lo


def uniform_graph(d, size, rng):
    """Exterior rows choose a column, core rows fill slots in core columns."""
    a, lam = d + 1, root(d + 1)
    x = lam / (exp(lam) - 1)
    exterior = np.arange(round(size * x))
    core = np.arange(exterior.size, size)
    k = rng.poisson(lam, core.size)
    while (bad := k < 2).any():
        k[bad] = rng.poisson(lam, bad.sum())
    while (excess := int(k.sum()) - a * core.size):  # as many columns as rows
        rows = rng.permutation(np.flatnonzero(k > 2) if excess > 0 else core.size)[: abs(excess)]
        k[rows] -= np.sign(excess)
    slots = np.repeat(core, k)
    rng.shuffle(slots)
    slots = slots.reshape(-1, a)
    own = np.column_stack([exterior, rng.integers(0, size, (exterior.size, d))])
    return np.concatenate([slots, own])


rng = np.random.default_rng(2)
size = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
identity(5, 20, rng)
identity(6, 2, rng)
print("d  I_a      gap g       uniform (eps=1e-3,1e-4,1e-5)   determinantal")
for d in range(2, 6):
    a, lam = d + 1, root(d + 1)
    rate = log(lam / (1 - exp(-lam))) - lam / a
    delta = exp(rate - d) - exp(-d)
    u = uniform_graph(d, size, rng)
    w = np.column_stack([np.arange(size), rng.integers(0, size, (size, d))])
    est = [[pressure(g.ravel(), size, len(g), a, e, 300) for e in (1e-3, 1e-4, 1e-5)] for g in (u, w)]
    print(d, f"{rate:.5f}  {2 * delta**2 / a**2:.3e}",
          *(" ".join(f"{v:.4f}" for v in e) + "  " for e in est))
