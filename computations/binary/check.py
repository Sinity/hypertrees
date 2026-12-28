# SPDX-License-Identifier: Apache-2.0
"""Checks for binary.pdf. Needs NumPy.

python check.py            exact checks (about ten seconds)
python check.py 20 900 3   also sample 900 hypertrees with n = 20, seed 3"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import exp, factorial, log

import numpy as np


def det(m):
    """Fraction-free determinant of an integer matrix."""
    m, n, sign, prev = [r[:] for r in m], len(m), 1, 1
    for k in range(n - 1):
        if m[k][k] == 0:
            j = next((i for i in range(k + 1, n) if m[i][k]), None)
            if j is None:
                return 0
            m[k], m[j], sign = m[j], m[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[-1][-1]


def gram(n, edges):
    index = {e: i for i, e in enumerate(edges)}
    m = [[0] * len(edges) for _ in edges]
    for a, b, c in combinations(range(n), 3):
        hit = [(index[e], s) for e, s in (((b, c), 1), ((a, c), -1), ((a, b), 1)) if e in index]
        if len(hit) == 2:
            for i, s in hit:
                for j, r in hit:
                    m[i][j] += s * r
    return m


def shape(n, edges):
    """Degrees and cycle vertices if the graph is connected and spanning."""
    near = [[] for _ in range(n)]
    for a, b in edges:
        near[a].append(b)
        near[b].append(a)
    seen, stack = {0}, [0]
    while stack:
        for y in near[stack.pop()]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    if len(seen) < n:
        return None
    degree = [len(v) for v in near]
    left, leaves = degree[:], [i for i in range(n) if degree[i] == 1]
    while leaves:
        x = leaves.pop()
        left[x] = 0
        for y in near[x]:
            if left[y] > 0:
                left[y] -= 1
                if left[y] == 1:
                    leaves.append(y)
    return degree, [i for i in range(n) if left[i] > 0]


def product_formula(degree, cycle):
    if len(cycle) % 2 == 0:
        return 0
    value = Fr(4)
    for i, x in enumerate(degree):
        special = len(cycle) == 3 and i in cycle
        value *= Fr(x) ** (x - 3) * (x - 2) if special else Fr(x) ** (x - 2)
    return value


def graphs():
    """Sum of det Q_F / |Aut F| over unicyclic F with n vertices."""
    totals = []
    for n in range(3, 8):
        total = 0
        for i, edges in enumerate(combinations(list(combinations(range(n), 2)), n)):
            found = shape(n, edges)
            if found:
                value = product_formula(*found)
                if n < 7 or i % 40 == 0:
                    assert det(gram(n, edges)) == value
                total += value
        totals.append(Fr(total) / factorial(n))
    return totals


def series(order):
    def mul(a, b):
        c = [Fr(0)] * (order + 1)
        for i, x in enumerate(a):
            for j in range(order + 1 - i):
                c[i + j] += x * b[j]
        return c

    one = [Fr(1)] + [Fr(0)] * order
    tau = [Fr(0)] + [Fr((2 * k) ** (k - 1), factorial(k)) for k in range(1, order + 1)]
    inverse, power, logarithm, twice = one, one, [Fr(0)] * (order + 1), one
    for k in range(1, order + 1):
        power, twice = mul(power, tau), mul(twice, [2 * x for x in tau])
        inverse = [x + y for x, y in zip(inverse, power)]
        logarithm = [x + y / k for x, y in zip(logarithm, twice)]
    v = mul(tau, inverse)
    rest = [x - y for x, y in zip(one, mul(tau, mul(tau, tau)))]
    cubic = mul(mul(v, mul(v, v)), rest)
    return [x - 2 * y - Fr(2, 3) * w for x, y, w in zip(logarithm, v, cubic)]


def boundary(n):
    index = {e: i for i, e in enumerate(combinations(range(n), 2))}
    faces = list(combinations(range(n), 3))
    m = np.zeros((len(index), len(faces)))
    for j, (a, b, c) in enumerate(faces):
        m[index[b, c], j], m[index[a, c], j], m[index[a, b], j] = 1, -1, 1
    return index, faces, m


def corank(masks):
    pivots, rank = {}, 0
    for x in masks:
        while x:
            top = x.bit_length()
            if top not in pivots:
                pivots[top], rank = x, rank + 1
                break
            x ^= pivots[top]
    return len(masks) - rank


def enumeration(n):
    """E |H^1(T; F_2)| from all hypertrees and from the determinants."""
    index, faces, m = boundary(n)
    s = (n - 1) * (n - 2) // 2
    masks = [sum(1 << i for i in np.flatnonzero(col).tolist()) for col in m.T]
    rows = [i for e, i in index.items() if 0 not in e]
    sets = np.array(list(combinations(range(len(faces)), s)))
    weights = np.concatenate([np.rint(np.linalg.det(m[np.ix_(rows, range(len(faces)))][:, part].transpose(1, 0, 2))) ** 2
                              for part in np.array_split(sets, 1 + len(sets) // 20000)])
    norm = n ** ((n - 2) * (n - 3) // 2)
    assert weights.sum() == norm
    first = sum(w * 2 ** corank([masks[j] for j in t]) for t, w in zip(sets, weights) if w) / norm
    down = np.zeros((n, len(index)))
    for (a, b), i in index.items():
        down[a, i], down[b, i] = -1, 1
    cuts, second = down.T @ down / n, 0
    for f in range(1 << s):  # classes: graphs avoiding vertex 0
        chosen = sum(1 << rows[i] for i in range(s) if f >> i & 1)
        keep = [j for j, x in enumerate(masks) if (x & chosen).bit_count() % 2 == 0]
        second += np.linalg.det(m[:, keep] @ m[:, keep].T / n + cuts)
    assert abs(first - second) < 1e-8
    return first


def sample(n, count, seed):
    rng = np.random.default_rng(seed)
    index, faces, m = boundary(n)
    r = (n - 1) * (n - 2) // 2
    masks = [sum(1 << i for i in np.flatnonzero(col).tolist()) for col in m.T]
    u = np.linalg.svd(m, full_matrices=False)[0]
    v = (u[:, :r].T @ m / np.sqrt(n)).T
    result = [0] * 8
    for _ in range(count):
        weight, basis, tree = (v * v).sum(1), np.zeros((r, r)), []
        for k in range(r):
            p = np.maximum(weight, 0)
            j = rng.choice(len(faces), p=p / p.sum())
            tree.append(j)
            w = v[j].copy()
            for _ in range(2):
                w -= basis[:k].T @ (basis[:k] @ w)
            basis[k] = w = w / np.linalg.norm(w)
            weight -= (v @ w) ** 2
            weight[j] = 0
        result[corank([masks[j] for j in tree])] += 1
    return [x / count for x in result]


found, expected = graphs(), series(9)
assert found == expected[3:8]
print("sums of det Q_F / |Aut F|, 3 to 7 vertices:", *found)
for n in (4, 5, 6):
    print(f"n={n}: E|H^1| = {enumeration(n):.8f}")
tau = 0.2
for _ in range(500):
    tau = exp(2 * tau - 2)
ratio = tau / (1 - tau)
mean = -log(1 - 2 * tau) - 2 * ratio - 2 / 3 * ratio**3 * (1 - tau**3)
euler = np.prod(1 - 0.5 ** np.arange(1, 80))
print(f"tau = {tau:.9f}, Lambda = {mean:.9f}, limit of P(odd) = {euler * exp(-mean):.9f}")


def corank_law(r, d):
    i = np.arange(1, 80)
    return 2.0 ** (-d * (d + r)) * np.prod(1 - 0.5 ** i[d + r:]) / np.prod(1 - 0.5 ** i[:d])


law = [sum(exp(-mean) * mean**r / factorial(r) * corank_law(r, h - r) for r in range(h + 1)) for h in range(5)]
print("limit of P(dim = 0, 1, 2, 3, 4):", *(f"{x:.6f}" for x in law))
if len(sys.argv) > 1:
    n, count, seed = map(int, sys.argv[1:])
    print(f"n={n}, {count} samples:", *(f"{x:.4f}" for x in sample(n, count, seed)))
