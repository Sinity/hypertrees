# SPDX-License-Identifier: Apache-2.0
"""Numerical illustrations for hypertree-torsion.pdf. Needs NumPy.

1. The constant L_d from the cavity recursion on a random graph with the
   limiting local structure (an estimate, not a bound).
2. The example in which three replaced columns change the number of perfect
   matchings from at least 2^(N/3) to a bounded number."""
import sys
from math import log

import numpy as np


def smoothed(d, size, eps, rng, rounds):
    """(1/D) log Z_eps by belief propagation. Column i is chosen by row i and
    contains d further uniform rows, so rows have 1 + Poisson(d) columns."""
    a = d + 1
    rows = np.empty((size, a), dtype=np.int64)
    rows[:, 0] = np.arange(size)
    rows[:, 1:] = rng.integers(0, size, (size, d))
    flat = rows.ravel()
    c = np.full(size * a, 0.5)
    for _ in range(rounds):
        total = np.bincount(flat, c, size)
        rho = 1 / (eps + (1 - eps) * np.maximum(total[flat] - c, 0))
        square = rho.reshape(size, a)
        new = 1 / (1 + (1 - eps) * (square.sum(1, keepdims=True) - square)).ravel()
        c = np.sqrt(c * new)
    total = np.bincount(flat, c, size)
    rho = 1 / (eps + (1 - eps) * np.maximum(total[flat] - c, 0))
    value = np.log(eps + (1 - eps) * total).sum()
    value += np.log1p((1 - eps) * rho.reshape(size, a).sum(1)).sum()
    value -= np.log1p((1 - eps) * rho * c).sum()
    return value / size


def matchings(columns, rows):
    """Number of perfect matchings, by dynamic programming over row sets."""
    state = {0: 1}
    last = {r: max(k for k, c in enumerate(columns) if r in c) for r in rows}
    index = {r: k for k, r in enumerate(rows)}
    for k, column in enumerate(columns):
        new = {}
        must = sum(1 << index[r] for r in rows if last[r] == k)
        for used, count in state.items():
            for r in column:
                bit = 1 << index[r]
                if not used & bit and (used | bit) & must == must:
                    new[used | bit] = new.get(used | bit, 0) + count
        state = new
    return sum(state.values())


rng = np.random.default_rng(1)
size = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
print("d   eps=1e-3  eps=1e-4  eps=1e-5   log(a/e)   log a")
for d in range(1, 6):
    vals = [smoothed(d, size, e, rng, 300) for e in (1e-3, 1e-4, 1e-5)]
    print(d, *(f"{v:9.4f}" for v in vals), f"{log(d + 1) - 1:9.4f} {log(d + 1):8.4f}")

plane = [[k % 7, (k + 1) % 7, (k + 3) % 7] for k in range(7)]
base = matchings(plane, list(range(7)))
for n in (9, 12, 15, 18):
    cyclic = [[i, (i + 1) % n, (i + 3) % n] for i in range(n)]
    whole = matchings(cyclic, list(range(n)))
    planes, broken, extra = [], [], 0
    for i in range(n):
        column = []
        for r in (i, i + 1, i + 3):
            if r >= n:
                planes += [[("p", extra, x) for x in e] for e in plane]
                column.append(("p", extra, 0))
                extra += 1
            else:
                column.append(("c", 0, r))
        broken.append(column)
    rows = [("p", e, x) for e in range(extra) for x in range(7)] + [("c", 0, r) for r in range(n)]
    pairs = [frozenset(p) for col in planes + broken
             for p in ((col[0], col[1]), (col[0], col[2]), (col[1], col[2]))]
    assert extra == 4 and len(pairs) == len(set(pairs)), "not linear"
    got = matchings(planes + broken, rows)
    assert whole >= 2 ** (n // 3) and got == base**4
    print(f"N={n}: {whole} matchings of the cyclic system, {got // base**4} after the change"
          f" (both times {base}^4 for the planes)")
