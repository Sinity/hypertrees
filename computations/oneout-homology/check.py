# SPDX-License-Identifier: Apache-2.0
"""Checks for the paper on the cohomology of random 1-out complexes.

1. The sum over graphs equals 2^(n-1) E 2^(beta_1) for n = 4, 5, where the
   expectation is computed from all choices of triangles.
2. The sum over graphs for 4 <= n <= 7, divided by the trivial bound 2^(n-1).
3. The probability of an isolated pair, from all choices for n = 4, 5.
4. Samples for larger n: beta_1 over F_2 and the number of isolated pairs.
Needs NumPy.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, exp
import random
import numpy as np


def rank2(columns):
    pivots = {}
    for v in columns:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def graph_sum(n):
    """(n-2)^C(n,2) times the sum of the products, as an exact integer."""
    edges = list(combinations(range(n), 2))
    index = {e: i for i, e in enumerate(edges)}
    g = np.arange(1 << len(edges), dtype=np.int64)
    bit = [(g >> i & 1).astype(np.int8) for i in range(len(edges))]
    even = {t: 1 - (bit[index[t[0], t[1]]] ^ bit[index[t[0], t[2]]] ^ bit[index[t[1], t[2]]])
            for t in combinations(range(n), 3)}
    assert (n - 2)**len(edges) < 2**53  # products are exact in floating point
    result = np.ones(len(g))
    for i, j in edges:
        result *= sum(even[tuple(sorted((i, j, k)))] for k in range(n) if k not in (i, j))
    values, counts = np.unique(result, return_counts=True)
    return sum(int(x) * int(k) for x, k in zip(values, counts))


def betti(n, triangles):
    index = {e: i for i, e in enumerate(combinations(range(n), 2))}
    r = rank2([sum(1 << index[e] for e in combinations(t, 2)) for t in triangles])
    return comb(n - 1, 2) - r


def isolated(choice):
    """Triangles chosen by exactly two edges that lie in no other chosen one."""
    chosen = {}
    for e, t in choice.items():
        chosen.setdefault(t, []).append(e)
    degree = {}
    for t in chosen:
        for e in combinations(t, 2):
            degree[e] = degree.get(e, 0) + 1
    return [t for t, es in chosen.items() if len(es) == 2 and all(degree[e] == 1 for e in es)]


for n in (4, 5):
    edges = list(combinations(range(n), 2))
    options = [[tuple(sorted((*e, v))) for v in range(n) if v not in e] for e in edges]
    total, count, cache = 0, 0, {}
    for c in product(*options):
        s = frozenset(c)
        if s not in cache:
            cache[s] = 2**betti(n, s)
        total += cache[s]
        count += len(isolated(dict(zip(edges, c))))
    assert graph_sum(n) == 2**(n - 1) * total
    b = n - 2
    p = Fraction(1, b * b) * (1 - Fraction(1, b))**(1 + 2 * (b - 1)) * (1 - Fraction(2, b))**(b - 1)
    assert Fraction(count, b**len(edges)) == comb(n, 3) * 3 * p
for n in (4, 5, 6, 7):
    ratio = Fraction(graph_sum(n), (n-2)**comb(n, 2) * 2**(n-1))
    print(f"n={n}: sum over graphs / 2^(n-1) = {ratio} ({float(ratio):.4f})")

random.seed(3)
for n in (30, 45, 60):
    b1, pairs = [], []
    for _ in range(6):
        choice = {}
        for e in combinations(range(n), 2):
            v = random.choice([v for v in range(n) if v not in e])
            choice[e] = tuple(sorted((*e, v)))
        b1.append(betti(n, set(choice.values())))
        pairs.append(len(isolated(choice)))
        assert b1[-1] >= sum(0 not in t for t in isolated(choice))
    b = n - 2
    mean = comb(n, 3) * 3 / b**2 * (1 - 1 / b)**(1 + 2 * (b - 1)) * (1 - 2 / b)**(b - 1)
    print(f"n={n}: beta_1 over F_2 {b1}, isolated pairs {pairs}, mean {mean:.2f}, limit {exp(-4)*n/2:.2f}")
