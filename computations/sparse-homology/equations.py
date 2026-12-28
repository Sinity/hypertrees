# SPDX-License-Identifier: Apache-2.0
"""Checks for the paper on finite groups in the homology of random complexes.

For each N the script builds the pattern of the paper from the linear system
for N (dimension two) and verifies:
1. 9h triangles, 7h vertices, 9h protected edges, which are the edges in at
   least two triangles, and a connected pattern;
2. the protected square matrix has the cokernel Z/N;
3. deleting t >= 1 triangles deletes fewer than t vertices (all subsets for
   h <= 2);
4. for h <= 2: if the pattern is clean and all other triangles are present,
   the torsion of the first homology group is Z/N.
"""
from itertools import combinations
from math import gcd


def system(n):
    """Equations as lists of (variable, sign), and the root occurrences."""
    if n == 4:
        return 2, [[(0, 1), (0, 1), (1, -1)], [(0, 1), (0, 1), (1, 1)]]
    m = (n - 1) // 2 if n % 2 else n // 2 - 1
    # binary chain for m, with 2 in it if n is even
    chain, eqs = [1], []

    def add(u, v):
        w = u + v
        if w not in chain:
            chain.append(w)
            eqs.append([(chain.index(u), 1), (chain.index(v), 1), (len(chain) - 1, -1)])
        return w

    value = 1
    for bit in bin(m)[3:]:
        value = add(value, value)
        if bit == '1':
            value = add(value, 1)
    assert value == m and (n % 2 or 2 in chain)
    last = chain.index(m)
    eqs.append([(last, 1), (last, 1), (chain.index(1 if n % 2 else 2), 1)])
    return len(chain), eqs


def pattern(n):
    h, eqs = system(n)
    assert len(eqs) == h
    triangles, protected, ports = [], set(), {}
    for i, eq in enumerate(eqs):
        v = (3 * i, 3 * i + 1, 3 * i + 2)
        triangles.append(v)
        for j, (x, sign) in enumerate(eq):
            ports.setdefault(x, []).append((v[j], v[(j + 1) % 3], sign, i))
            protected.add(frozenset((v[j], v[(j + 1) % 3])))
    new = 3 * h
    for x, occurrences in ports.items():
        assert len(occurrences) >= 2
        a, b, s, i = occurrences[0]
        for c, d, t, k in occurrences[1:]:
            if i != k:
                word = (a, b, new, new + 1, c, d) if s == t else (a, b, new, new + 1, d, c)
            else:
                assert s == t
                word = (b, a, new, new + 1, d, c) if b == c else (a, b, new, new + 1, c, d)
                assert word[0] == word[5]
            new += 2
            for q in range(4):
                triangles.append(word[q:q + 3])
            for q in range(5):
                protected.add(frozenset(word[q:q + 2]))
    return h, [tuple(sorted(t)) for t in triangles], protected, new


def matrix(facets, rows):
    index = {r: i for i, r in enumerate(rows)}
    m = [[0] * len(facets) for _ in rows]
    for j, (a, b, c) in enumerate(facets):
        for e, s in (((b, c), 1), ((a, c), -1), ((a, b), 1)):
            if frozenset(e) in index:
                m[index[frozenset(e)]][j] = s
    return m


def smith(m):
    """Nonzero invariant factors (by elimination, pivot of least size)."""
    m = [{j: x for j, x in enumerate(row) if x} for row in m]
    m = [r for r in m if r]
    factors = []
    while m:
        i = min(range(len(m)), key=lambda i: (min(map(abs, m[i].values())), len(m[i])))
        row = m[i]
        j = min(row, key=lambda j: abs(row[j]))
        x = row[j]
        clean = True
        for k, other in enumerate(m):
            if k != i and j in other:
                q = other[j] // x
                for l, y in row.items():
                    z = other.get(l, 0) - q * y
                    if z:
                        other[l] = z
                    else:
                        other.pop(l, None)
                clean &= j not in other
        if clean:
            if any(y % x for y in row.values()):  # column operations in this row
                for l in list(row):
                    if l != j:
                        q = row[l] // x
                        for other in m:
                            if j in other:
                                z = other.get(l, 0) - q * other[j]
                                if z:
                                    other[l] = z
                                else:
                                    other.pop(l, None)
            else:
                factors.append(abs(x))
                m.pop(i)
        m = [r for r in m if r]
    # normalize a diagonal matrix
    for i in range(len(factors)):
        for k in range(i + 1, len(factors)):
            g = gcd(factors[i], factors[k])
            factors[i], factors[k] = g, factors[i] * factors[k] // g
    return factors


for n in range(3, 41):
    h, triangles, protected, size = pattern(n)
    assert len(set(triangles)) == 9 * h == len(protected) and size == 7 * h
    count = {}
    for t in triangles:
        for e in combinations(t, 2):
            count[frozenset(e)] = count.get(frozenset(e), 0) + 1
    assert {e for e, k in count.items() if k > 1} == protected
    seen, todo = {triangles[0]}, [triangles[0]]
    while todo:
        t = todo.pop()
        for s in triangles:
            if s not in seen and len(set(s) & set(t)) == 2:
                seen.add(s)
                todo.append(s)
    assert len(seen) == 9 * h
    f = smith(matrix(triangles, sorted(protected, key=sorted)))
    assert f == [1] * (9 * h - 1) + [n], (n, f)
    if h <= 2:
        masks = [sum(1 << v for v in t) for t in triangles]
        union = [0] * (1 << 9 * h)
        for s in range(1, 1 << 9 * h):
            low = s & -s
            union[s] = union[s ^ low] | masks[low.bit_length() - 1]
            j = s.bit_count()
            assert j == 9 * h or union[s].bit_count() >= j - 2 * h + 1
        vertices = size + 1
        facets = triangles + [t for t in combinations(range(vertices), 3)
                              if t not in set(triangles)
                              and not any(frozenset(e) in protected for e in combinations(t, 2))]
        f = smith(matrix(facets, [frozenset(e) for e in combinations(range(vertices), 2)]))
        assert [x for x in f if x > 1] == [n], (n, f)
        print(f"N={n}: h={h}, all subsets checked, torsion of H_1 with full background: Z/{n}")
print("patterns for N = 3,...,40: sizes, protected edges, connectedness and cokernel Z/N")


def boundary(chain):
    """Integer coefficients in increasing vertex order."""
    out = {}
    for f, x in chain.items():
        for i in range(len(f)):
            e = f[:i] + f[i + 1:]
            out[e] = out.get(e, 0) + (-1)**i * x
    return {e: x for e, x in out.items() if x}


def check_three(d):
    # The equation 3x=0 has two strips from the same root port.
    a = tuple(range(2 - d, 0))
    phi = {a + (0, 1): 1, a + (1, 2): 1, a + (0, 2): -1}
    lift = {a + (0, 1, 2): (-1)**len(a)}
    for word, start in [((1, 0, 3, 4, 2, 1), -1), ((0, 1, 5, 6, 2, 0), 1)]:
        for i in range(5):
            u, v = word[i:i + 2]
            edge = a + tuple(sorted((u, v)))
            value = start * (-1)**i * (1 if u < v else -1)
            assert phi.setdefault(edge, value) == value
            if i < 4:
                t = word[i:i + 3]
                inversions = sum(x > y for x, y in combinations(t, 2))
                lift[a + tuple(sorted(t))] = start * (-1)**(len(a) + i + inversions)
    assert len(lift) == len(phi) == 9
    rim = boundary(lift)
    assert {e: x for e, x in rim.items() if e in phi} == {a + (0, 1): 3}
    assert sum(x % 3 != 0 for x in rim.values()) == 8 + 9 * (d - 2)
    # Cone the rim from a spare vertex, omitting coefficients zero mod 3.
    cone = {e + (7,): (-1)**(d + 1) * x for e, x in rim.items() if x % 3}
    assert all(not phi.keys() & boundary({f: 1}).keys() for f in cone)

    def evaluate(chain):
        return sum(phi.get(e, 0) * x for e, x in chain.items()) % 3

    assert all(evaluate(boundary({f: 1})) == 0 for f in lift | cone)
    triple = boundary(lift | cone)
    assert all(x % 3 == 0 for x in triple.values())
    cycle = {e: x // 3 for e, x in triple.items()}
    assert not boundary(cycle) and evaluate(cycle) == 1
    print(f"N=3, d={d}: the divided cycle pairs to one")


for dimension in (2, 3, 4):
    check_three(dimension)
