# SPDX-License-Identifier: Apache-2.0
"""Bands are patterns of order 2: checks (P1), (P2), (P3), the support of the
cycle and the number of automorphisms for the shortest odd bands, d = 2, 3, 4."""
from itertools import combinations, permutations
from math import factorial


def band(d, k):
    a = tuple(range(k, k + d - 2))
    return [tuple(sorted(((i, (i + 1) % k, (i + 2) % k) + a))) for i in range(k)]


def cokernel(m):
    """Invariant factors of a nonsingular integer matrix, by unimodular steps."""
    m = [r[:] for r in m]
    out = []
    while m:
        while True:
            x, i, j = min((abs(v), i, j) for i, r in enumerate(m) for j, v in enumerate(r) if v)
            p = m[i][j]
            for k, r in enumerate(m):
                if k != i and r[j]:
                    q = r[j] // p
                    m[k] = [u - q * v for u, v in zip(r, m[i])]
            for l in range(len(m)):
                if l != j and m[i][l]:
                    q = m[i][l] // p
                    for r in m:
                        r[l] -= q * r[j]
            if all(not r[j] for k, r in enumerate(m) if k != i) and all(not v for l, v in enumerate(m[i]) if l != j):
                bad = next((k for k, r in enumerate(m) if any(v % p for v in r)), None)
                if bad is None:
                    break
                m[i] = [u + v for u, v in zip(m[i], m[bad])]
        out.append(abs(p))
        m = [[v for l, v in enumerate(r) if l != j] for k, r in enumerate(m) if k != i]
    return out


for d in (2, 3, 4):
    for k in (5, 7, 9):
        facets = band(d, k)
        owners = {}
        for n, f in enumerate(facets):
            for i in range(d + 1):
                owners.setdefault(f[:i] + f[i + 1:], []).append((n, (-1)**i))
        protected = [e for e, o in owners.items() if len(o) >= 2]
        assert len(protected) == k                                      # (P1)
        m = [[0] * k for _ in protected]
        for i, e in enumerate(protected):
            for n, sign in owners[e]:
                m[i][n] = sign
        assert cokernel(m) == [1] * (k - 1) + [2]
        seen, todo = {0}, [0]                                           # (P2)
        while todo:
            n = todo.pop()
            for g in range(k):
                if g not in seen and len(set(facets[n]) & set(facets[g])) == d:
                    seen.add(g)
                    todo.append(g)
        assert len(seen) == k
        alpha = d - 2                                                   # (P3)
        assert len(set().union(*facets)) == k + alpha
        for j in range(1, k):
            for c in combinations(facets, j):
                assert len(set().union(*c)) > j + alpha
        # modulo 2 the sum of all facets generates the kernel on protected ridges
        support = [e for e, o in owners.items() if len(o) % 2]
        assert len(support) == (d - 1) * k and not set(support) & set(protected)
        if k + d - 2 <= 8:
            v = k + d - 2
            target = {frozenset(f) for f in facets}
            aut = sum({frozenset(p[x] for x in f) for f in facets} == target for p in permutations(range(v)))
            assert aut == factorial(d - 2) * 2 * k
        print(f"d={d}, length {k}: pattern of order 2 and excess {alpha}")
