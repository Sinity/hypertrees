# SPDX-License-Identifier: Apache-2.0
"""Checks for the paper on torsion in sparse random complexes.

1. Strips: complexes that contain clean strips of odd length and all facets
   away from the protected ridges have the predicted 2-torsion, for d = 2, 3.
   Test integral splitting witnesses for odd strips and rank gaps for both parities.
2. Test the predicted ranks over three fields for every subset of an example.
3. The thresholds c_* and the constants L(c).
"""
from itertools import combinations, permutations
from math import exp, factorial, log
from collections import Counter


def boundary(facets):
    rows = {}
    columns = []
    for f in facets:
        column = {}
        for i in range(len(f)):
            r = rows.setdefault(f[:i] + f[i + 1:], len(rows))
            column[r] = (-1)**i
        columns.append(column)
    return columns


def rank(columns, p):
    pivots = {}
    r = 0
    for column in columns:
        v = {i: x % p for i, x in column.items() if x % p}
        while v:
            i = min(v)
            if i not in pivots:
                inv = pow(v[i], -1, p)
                pivots[i] = {j: x * inv % p for j, x in v.items()}
                r += 1
                break
            x = v[i]
            for j, y in pivots[i].items():
                z = (v.get(j, 0) - x * y) % p
                if z:
                    v[j] = z
                else:
                    v.pop(j, None)
    return r


BIG = 2**61 - 1


def strip(center, cycle):
    k = len(cycle)
    t = [tuple(sorted((*center, cycle[i], cycle[(i + 1) % k], cycle[(i + 2) % k]))) for i in range(k)]
    s = [frozenset((*center, cycle[i], cycle[(i + 1) % k])) for i in range(k)]
    return t, s


def integral_boundary(chain):
    out = Counter()
    for f, coefficient in chain.items():
        for i in range(len(f)):
            out[f[:i] + f[i + 1:]] += (-1)**i * coefficient
    return {e: x for e, x in out.items() if x}


def check_splitting(n, strips, exterior, planted):
    # Facets are oriented in increasing order. Any lift of the mod-two
    # fundamental chain works, since changing a sign adds an even chain.
    vertex = next(v for v in range(n) if all(v not in f for f in planted))
    odd = [strip(a, cycle) for a, cycle in strips if len(cycle) % 2]

    def detect(ridges, chain):
        return sum(chain.get(tuple(sorted(e)), 0) for e in ridges) % 2

    for _, ridges in odd:
        assert all(detect(ridges, integral_boundary({f: 1})) == 0
                   for f in exterior + planted)
    for i, (band, _) in enumerate(odd):
        lift = dict.fromkeys(band, 1)
        rim = integral_boundary(lift)
        cone = {tuple(sorted((*e, vertex))): -1 for e, x in rim.items() if x % 2}
        assert cone.keys() <= set(exterior)
        twice = integral_boundary(lift | cone)
        assert all(x % 2 == 0 for x in twice.values())
        cycle = {e: x // 2 for e, x in twice.items()}
        assert not integral_boundary(cycle)
        assert [detect(ridges, cycle) for _, ridges in odd] == [
            int(i == j) for j in range(len(odd))]


def test(d, n, strips):
    planted, protected = [], []
    for center, cycle in strips:
        t, s = strip(center, cycle)
        planted += t
        protected += s
    assert len(set(planted)) == len(planted)
    facets = [f for f in combinations(range(n), d + 1) if not any(s <= set(f) for s in protected)]
    assert not set(facets) & set(planted)
    check_splitting(n, strips, facets, planted)
    b = boundary(facets + planted)
    ranks = {p: rank(b, p) for p in (2, 3, 5, BIG)}
    odd = sum(len(cycle) % 2 for _, cycle in strips)
    assert ranks[BIG] - ranks[2] == odd and ranks[3] == ranks[5] == ranks[BIG], (ranks, odd)
    print(f"d={d} n={n} strips of length {[len(c) for _, c in strips]}: "
          f"rank drop at 2 vs BIG = {ranks[BIG]-ranks[2]}, none at 3 and 5")


test(2, 9, [((), range(5))])
test(2, 9, [((), range(6))])
test(2, 11, [((), range(7))])
test(2, 13, [((), range(5)), ((), range(5, 10))])
test(2, 14, [((), range(5)), ((), range(5, 12))])
test(3, 9, [((8,), range(5))])
test(3, 13, [((10,), range(5)), ((11,), range(5, 10))])

for k in (5, 6, 7):  # the number of strips on k vertices for d = 2
    seen = {frozenset(strip((), (0, *c))[0]) for c in permutations(range(1, k))}
    assert len(seen) == factorial(k) // (2 * k)

# subsets: boundaries of two 3-simplices joined to an acyclic set of triangles
base = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (4, 5, 6), (4, 5, 7), (4, 6, 7), (5, 6, 7), (0, 4, 8), (1, 4, 8), (2, 5, 8)]
for mask in range(1 << len(base)):
    chosen = [f for i, f in enumerate(base) if mask >> i & 1]
    b = boundary(chosen)
    full = sum(set(base[4 * i:4 * i + 4]) <= set(chosen) for i in (0, 1))
    assert {rank(b, p) for p in (2, 3, BIG)} == {len(chosen) - full}


def bisect(f, lo, hi):
    a = f(lo) > 0
    for _ in range(200):
        mid = (lo + hi) / 2
        if (f(mid) > 0) == a:
            lo = mid
        else:
            hi = mid
    return lo


for d in (2, 3, 4):
    t = bisect(lambda t: (d + 1) * (1 - t) + (1 + d * t) * log(t), 1e-9, .5)
    c = -log(t) / (1 - t)**d
    text = f"d={d}: c_*={c:.4f}"
    for x in (c, 1.5 * c, 11.6):
        y = 1.
        for _ in range(100000):
            y = 1 - exp(-x * y**d)
        g = x * (1 - y) * y**d + x * y**(d + 1) / (d + 1) - y
        u = x * exp(-x) * y**(d - 1)
        text += f"; c={x:.3f}: g={g:.4f}, L={sum(u**l / (2 * l) for l in range(5, 400, 2)):.2e}"
    print(text)
