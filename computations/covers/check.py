# SPDX-License-Identifier: Apache-2.0
"""Checks for covers.pdf: constants, slot balance, the expansion in the proof
of Lemma 13, and the count of letters in Lemma 8. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import exp, log, prod
import random


def f(p, d, s):
    return p * log(p) / (1 - p) - d * log(1 - p) + s * log(1 - p ** (d + 1))


def parameters(p, a, s):
    d, x, r = a - 1, -log(p), 1 / (1 - p)
    q = r - 1
    lam = x / (r**d - s * q**d)
    return x, r, q, lam, s * lam * q**d, lam * (r**a - s * q**a) / a


def minimum(a, s):
    lo, hi = 1e-15, 1 / 16
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if parameters(mid, a, s)[5] > 1 else (lo, mid)
    return lo


print("a  gamma0     gamma0-gamma1  I+gamma0   rows out   columns out")
for a in range(3, 9):
    d = a - 1
    p0, w = minimum(a, 0), minimum(a, 1)
    for p, s in ((p0, 0), (w, 1)):
        x, r, q, lam, z, mu = parameters(p, a, s)
        assert abs(mu - 1) < 1e-9 and abs(a * mu - x * r - z) < 1e-9
        assert abs(1 + log(exp(x) - 1) - x * r - log(lam) - (1 - log(a) + f(p, d, s))) < 1e-9
        assert all(f(p, d, s) <= f(k / 16000, d, s) + 1e-12 for k in range(1, 1001))
    x, r, q, lam, z, _ = parameters(w, a, 1)
    assert 0.81 * lam > 2.002 and 1 - exp(-lam * (1 - 0.1**d)) > 0.9
    g0 = 1 - log(a) + f(p0, d, 0)
    gap = f(p0, d, 0) - f(w, d, 0) - log(1 - w**a)
    if a > 4:  # the difference of the first two terms is below rounding
        gap = -log(1 - w**a) if w**a > 1e-15 else w**a
    lo, hi = 1e-9, a
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if 1 / mid - 1 / (exp(mid) - 1) > 1 / a else (lo, mid)
    rate = log(lo / (1 - exp(-lo))) - lo / a
    assert rate + g0 >= d * (-p0 - log(1 - p0)) - 1e-12
    print(f"{a}  {g0:.6f}  {gap:.3e}      {rate + g0:.6f}   {x * q:.5f}    {z:.2e}")

# The weight of the allowed words at one column, expanded about u = w.
rng = random.Random(1)
for a in range(3, 7):
    for _ in range(20):
        w = Q(rng.randint(1, 60), 1000)
        u = [Q(rng.randint(0, 500), 1000) for _ in range(a)]
        r = 1 / (1 - w)
        total = Q(0)
        for word in product("ABC", repeat=a):
            c = word.count("C")
            if (c == 0 and word.count("A") >= 2) or (c == 1 and word.count("B") == a - 1):
                total += prod({"A": r * (1 - u[i]), "B": r * u[i], "C": Q(1)}[t]
                              for i, t in enumerate(word))
        phi = r**a - (r - 1) ** a
        series = sum((k - 1) * w ** (a - k) * sum(prod(u[i] - w for i in e)
                     for e in combinations(range(a), k)) for k in range(2, a + 1))
        assert total / phi - 1 == series / (1 - w**a)
        nu = Q(1, 2) - w
        assert series / (1 - w**a) <= Q(11, 10) * sum((v - w) ** 2 for v in u) / a

# Lemma 8: at most three assignments of letters per component.
most = {}
for _ in range(3000):
    n, m = rng.randint(1, 4), rng.randint(1, 4)
    edges = [(rng.randrange(n), rng.randrange(m)) for _ in range(rng.randint(1, 8))]
    parent = list(range(n + m))

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for i, j in edges:
        parent[root(i)] = root(n + j)
    parts = len({root(v) for v in range(n + m)})
    count = 0
    for word in product("ABC", repeat=len(edges)):
        def ok(side, size, single):
            for v in range(size):
                at = [t for t, e in zip(word, edges) if e[side] == v]
                x, y = at.count("A"), at.count(single)
                if not ((x == 0 and y == 1) or (x >= 2 and y == 0)):
                    return False
            return True
        count += ok(0, n, "B") and ok(1, m, "C")
    assert count <= 3**parts
    most[parts] = max(most.get(parts, 0), count)
print("largest number of assignments by number of components:", dict(sorted(most.items())))
print("all checks passed")
