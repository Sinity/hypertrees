# SPDX-License-Identifier: Apache-2.0
"""Checks for Sections 15 and 16: builds the two families with a large deficit on
small instances and tests that they are peelable and maximal. Needs NumPy.

python greedy.py 2    triangles      (about ten seconds)
python greedy.py 3    tetrahedra     (about one minute)"""
import sys
from collections import defaultdict
from itertools import combinations, product
from math import comb

import numpy as np

# Peelable families with one free ridge (01 and 047) which cover all ridges.
CAP = [tuple(map(int, t)) for t in
       "015 045 156 126 026 023 034 046 245 124 123 134 235 346 356".split()]
BLOCK = [tuple(map(int, t)) for t in (
    "0124 0126 0134 0135 0137 0157 0167 0235 0236 0237 0246 0247 0256 0345 0357 0367 0456 1236 "
    "1237 1245 1257 1347 1356 1456 1457 1467 1567 2345 2346 2356 2467 2567 3456 3457 3467").split()]
key = lambda *v: tuple(sorted(v))


def fill(path, columns, adjacent, p=0, a=2, end=None):
    """Lemma 4: triangles of a family with one free edge on 0..6 and the path.

    It covers all pairs xy with adjacent(x, y) and contains the triangles
    of p with two consecutive vertices of the path. The first `columns`
    vertices of the path serve as columns, besides 0..6."""
    rest = [v for v in range(7) if v not in (p, a)]
    q, b, *spare = rest
    assert end not in (p, a, b)
    role = dict(zip((0, 2, 1, 3, 4, 5, 6), (p, a, q, b, *spare)))
    tri = [key(*(role[v] for v in t)) for t in CAP if t != (0, 2, 3)]
    covered = set(combinations(range(7), 2))
    for i, y in enumerate(path):
        c = path[i - 1] if i else b
        tri += [key(y, c, p), key(y, c, a)]
        covered |= {key(y, x) for x in (c, p, a)}
    tri.append(key(path[-1], p, a))
    leaf = key(p, q)

    def go(y, old, new):
        nonlocal leaf
        assert leaf == key(y, old) and key(old, new) in covered and key(y, new) not in covered
        tri.append(key(y, old, new))
        leaf = key(y, new)
        covered.add(leaf)

    column = q
    for i, y in enumerate(path):
        go(column, path[i - 1] if i else p, y)
        last = end is not None and i == len(path) - 1
        leave = end if last else next(c for c in (q, *spare) if c not in (column, end))
        free = [c for c in [*range(7), *path[:min(i, columns)]]
                if key(c, y) not in covered and c != leave]
        order = []
        for x in path[columns:i]:
            if key(x, y) not in covered and adjacent(x, y):
                order += [x, free.pop()]
        for c in order + free + [leave]:
            go(y, column, c)
            column = c
    return tri, leaf


class Plan:
    """The steps after the initial family. Ridges which are used, but were
    not created before, have to belong to the initial family."""

    def __init__(self, leaf):
        self.leaf, self.first, self.time, self.used = leaf, leaf, {}, set()
        self.steps = []  # (facets, new ridges, leaf)

    def fresh(self, *v):
        r = key(*v)
        return r not in self.time and r not in self.used and r != self.first

    def need(self, r):
        if r not in self.time:
            self.used.add(r)

    def create(self, r):
        assert self.fresh(*r), r
        self.time[r] = len(self.steps) + 1

    def to(self, *v):
        """Serial step to the new free ridge v."""
        new = key(*v)
        facet = key(*set(self.leaf) | set(new))
        assert len(facet) == len(new) + 1
        for r in combinations(facet, len(new)):
            if r not in (new, self.leaf):
                self.need(r)
        self.create(new)
        self.steps.append(([facet], [new], self.leaf, new))
        self.leaf = new

    def event(self, apex, triple, new):
        """Facets apex + two of the triple, each apex a tuple."""
        facets = [key(*apex, *e) for e in combinations(triple, 2)]
        ridges = [key(*apex, x) for x in triple] + [key(*new)]
        seen = {r for f in facets for r in combinations(f, len(f) - 1)}
        assert self.leaf in seen and set(ridges) <= seen
        for r in seen - set(ridges) - {self.leaf}:
            self.need(r)
        for r in ridges:
            self.create(r)
        self.steps.append((facets, ridges, self.leaf, key(*new)))
        self.leaf = key(*new)


def classes(sizes, start=0):
    out = []
    for s in sizes:
        out.append(list(range(start, start + s)))
        start += s
    return out, start


def peel(facets):
    """Number of facets left after peeling, and the free ridges."""
    at = defaultdict(set)
    for i, f in enumerate(facets):
        for r in combinations(f, len(f) - 1):
            at[r].add(i)
    free = [r for r, s in at.items() if len(s) == 1]
    queue, alive = free[:], len(facets)
    while queue:
        r = queue.pop()
        if len(at[r]) != 1:
            continue
        i, = at[r]
        alive -= 1
        for t in combinations(facets[i], len(r)):
            at[t].discard(i)
            if len(at[t]) == 1:
                queue.append(t)
    return alive, free


def verify(n, d, plan, initial, events):
    assert len(set(initial)) == len(initial)
    left, free = peel(initial)
    assert left == 0 and free == [plan.first], (left, free[:5])
    covered = {r for f in initial for r in combinations(f, d)}
    assert not covered & set(plan.time)
    assert len(covered) + len(plan.time) == comb(n, d)
    family = initial + [f for s in plan.steps for f in s[0]]
    assert len(set(family)) == len(family)
    left, free = peel(family)
    assert left == 0 and free == [plan.leaf]
    # time[r] = step in which r is covered
    time = np.zeros((n,) * d, np.int32)
    for r, t in plan.time.items():
        time[r] = t
    leaves = np.array([(0,) * d] + [s[3] for s in plan.steps])
    power = n ** np.arange(d, -1, -1)
    chosen = np.sort(np.array(family) @ power)
    late = 0
    for head in combinations(range(n), d - 1):
        x, y = np.triu_indices(n - head[-1] - 1, 1)
        q = [np.full(x.size, h) for h in head] + [x + head[-1] + 1, y + head[-1] + 1]
        t = np.array([time[tuple(q[:i] + q[i + 1:])] for i in range(d + 1)])
        take = t.max(0) > 0
        code = power @ np.array(q)
        take &= chosen[np.minimum(np.searchsorted(chosen, code), len(chosen) - 1)] != code
        if not take.any():
            continue
        last, qq = t.max(0)[take], np.array(q)[:, take]
        inside = np.ones(last.size, bool)
        for i in range(d):
            inside &= (qq == leaves[last, i]).any(0)
        assert inside.all(), qq[:, ~inside][:, :3]
        late += last.size
    assert len(family) == len(initial) + len(plan.time) - events
    # Facets on the initial ridges are independent cycles, and the ridges at
    # vertex 7 have independent boundaries. So the initial family has the
    # largest possible size on its ridges, and the family is maximal.
    assert len(initial) == sum(7 not in r for r in covered)
    deficit = comb(n - 1, d) - len(family)
    assert deficit == events - sum(7 in r for r in plan.time)
    print(f"d={d}, n={n}: maximal family of {len(family)} facets, {deficit} less than a hypertree, {events} events, "
          f"{late} facets blocked after the initial family, single free ridge {plan.leaf}")


def triangles():
    base, shifts, pool = 4, [1, 2, 5], 50
    (Z, P1, P2, P3, S), n = classes([base, pool, pool, pool, 40], 0)
    P = [P1, P2, P3]
    X, name = [[], [], []], {}
    for i, z, b in product(range(3), range(base), shifts):
        if (i, z + (i + 1) * b) not in name:
            name[i, z + (i + 1) * b] = n
            X[i].append(n)
            n += 1
    kind = {x: i for i in range(3) for x in X[i]}
    other = n - base
    # relabel: 0..6 and the normal vertices first, Z last
    normal = 3 * other + 20
    shift = 7 + normal
    total = shift + n
    Z, S, P = [z + shift for z in Z], [s + shift for s in S], [[p + shift for p in q] for q in P]
    X = [[x + shift for x in c] for c in X]
    name = {k: v + shift for k, v in name.items()}
    kind = {x + shift: i for x, i in kind.items()}
    normals = list(range(7, shift))
    plan = Plan(key(S[0], 4))
    rng = np.random.default_rng(1)

    def pick(pool, *tests):
        for p in rng.permutation(pool).tolist():
            if all(t(p) for t in tests):
                return p
        raise SystemExit("pool too small")

    def travel(y):
        """From xp to a free edge yp'."""
        x = next(v for v in plan.leaf if v in kind)
        p = next(v for v in plan.leaf if v != x)
        r = pick(P[kind[y]], lambda r: r != p and plan.fresh(y, r))
        s = pick(S, lambda s: plan.fresh(p, s) and plan.fresh(r, s))
        plan.to(p, s), plan.to(s, r), plan.to(r, y)

    def move(x, *tests):
        p = pick(P[kind[x]], lambda p: plan.fresh(x, p), *tests)
        plan.to(x, p)

    start = name[2, 3 * shifts[0]]
    p = pick(P[2])
    plan.to(S[0], p), plan.to(p, start)
    events, link = 0, {}
    for z, b in product(range(base), shifts):
        x1, x2, x3 = (name[i, z + (i + 1) * b] for i in range(3))
        if x3 not in plan.leaf:
            travel(x3)
        plan.to(x3, x1), move(x3), plan.to(x3, x2)
        plan.event((Z[z],), (x1, x2, x3), (x1, x2))
        move(x1)
        link[z] = x1
        events += 1
    done = []
    everyone = [x for c in X for x in c]
    known = lambda x, p: key(x, p) in plan.time or key(x, p) in plan.used or plan.fresh(x, p)
    for x in everyone:
        if x not in plan.leaf:
            travel(x)
        for y in done:
            if key(x, y) in plan.time:
                continue
            # the old column has to be covered at y as well
            q = next(v for v in plan.leaf if v != x)
            if kind[y] == kind[x] and plan.fresh(y, q):
                plan.used.add(key(y, q))
            plan.to(x, y), move(x)
        done.append(x)
    rows = [v for v in range(total) if v not in Z and v not in kind]
    before = []
    for z in range(base):
        x = link[z]
        if x not in plan.leaf:
            travel(x)
        p = next(v for v in plan.leaf if v != x)
        zz = Z[z]
        plan.to(zz, p)
        q = pick(P[0], lambda q: q != p and plan.fresh(x, q))
        inserts = [y for y in everyone + before if key(zz, y) not in plan.time]
        special = {v for c in [*P, S] for v in c}
        plain = [v for v in rows if v not in special]
        plan.to(zz, plain.pop())
        for y in inserts:
            plan.to(zz, y), plan.to(zz, plain.pop())
        for group in [[s for s in S], [v for c in P for v in c if v not in (p, q)]]:
            for r in group:
                plan.to(zz, r)
            plan.to(zz, plain.pop())
        for r in plain + [q]:
            plan.to(zz, r)
        plan.to(x, q)
        before.append(zz)
    others = [v for v in range(shift, total) if v not in Z and v != S[0]]
    first = normal - len(others)
    path = normals[:first]
    for o, m in zip(others, normals[first:]):
        path += [o, m]
    initial, leaf = fill(path + [S[0]], first, lambda u, v: key(u, v) not in plan.time, end=4)
    assert leaf == plan.first
    verify(total, 2, plan, initial, events)


def tetrahedra():
    m, pool = 2, 14
    x2 = sorted({z + w - s for s, z, w in product(range(m), repeat=3)})
    x3 = sorted({z + w + s for s, z, w in product(range(m), repeat=3)})
    others = 3 * m + len(x2) + len(x3) + 3 * pool + 6
    normal = 3 * others + 12
    (P1, P2, P3, Q, R, Z, X1, W, X2, X3), n = classes(
        [pool, pool, pool, 3, 3, m, m, m, len(x2), len(x3)], 7 + normal)
    P, X = [P1, P2, P3], [X1, X2, X3]
    kind = {x: i for i in range(3) for x in X[i]}
    normals = list(range(7, 7 + normal))
    plan = Plan(key(X3[-1], P3[0], 6))
    rng, load = np.random.default_rng(1), defaultdict(int)

    def cell(rows, pool, avoid=()):
        for p in rng.permutation(pool).tolist():
            if p not in avoid and all(plan.fresh(*r, p) for r in rows):
                return p
        raise SystemExit("pool too small")

    def common(row):
        i, j = (kind[x] for x in row)
        return P[i] + P[j]

    def switch(old, new):
        """Leave row old for row new, which shares a vertex with it."""
        u, = set(old) & set(new)
        p = cell([old, new], P[kind[u]])
        plan.to(*old, p), plan.to(*new, p)
        load[key(*new)] += 1

    def travel(old, new):
        """Between two rows of type X1 x X2."""
        if old == new:
            return
        (a, b), (c, d) = old, new
        if a != c and b != d:
            y = min((y for y in X2 if y not in (b, d)), key=lambda y: load[key(a, y)] + load[key(c, y)])
            switch((a, b), (a, y)), switch((a, y), (c, y)), switch((c, y), (c, d))
        else:
            switch(old, new)

    triples = sorted(product(range(m), repeat=3), key=lambda e: e[1] - e[2])
    vertex = lambda s, z, w: (X1[s], X2[x2.index(z + w - s)], X3[x3.index(z + w + s)])
    a, b, c = vertex(*triples[0])
    plan.to(X3[-1], P3[0], b)
    if X3[-1] != c:
        switch((b, X3[-1]), (b, c))
    switch((b, c), (a, b))
    row = (a, b)
    for s, z, w in triples:
        a, b, c = vertex(s, z, w)
        travel(row, (a, b))
        for old, new in (((a, b), (a, c)), ((a, c), (b, c))):
            switch(old, new)
            plan.to(*new, Z[z]), plan.to(*new, cell([new], common(new))), plan.to(*new, W[w])
        switch((b, c), (a, b))
        plan.to(a, b, Z[z])
        plan.event((Z[z], W[w]), (a, b, c), (a, b, W[w]))
        row = (a, b)
    # all rows of two different classes, ending in X1[0] and Z[0]
    snake = lambda A, B: [(a, b) for i, a in enumerate(A) for b in (B if i % 2 == 0 else B[::-1])]
    tour = snake(X2, X3) + snake(X1, X3) + snake(X1[::-1], X2 if m % 2 else X2[::-1])
    for i, new in enumerate(tour):
        if not set(row) & set(new):
            middle = next((u, v) for u in row for v in new if kind[u] != kind[v])
            switch(row, middle), switch(middle, new)
        elif row != new:
            switch(row, new)
        row = new
        for block in (W, Z[::-1]):
            todo = [v for v in block if key(*new, v) not in plan.time]
            if todo:
                plan.to(*new, cell([new], common(new)))
                for v in todo:
                    plan.to(*new, v)
    assert plan.leaf == key(X1[0], X2[-1], Z[0])
    # rows zw
    x = X1[0]
    plan.to(x, Z[0], Q[0])
    plain = lambda: iter(normals)
    seen = []
    column = 0
    for i, z in enumerate(Z):
        order = list(range(m)) if i % 2 == 0 else list(range(m))[::-1]
        for k in order:
            w = W[k]
            if X1[k] not in plan.leaf:
                plan.to(X1[k], z, Q[column])
            plan.to(z, w, Q[column])
            column = (column + 1) % 3
            it = plain()
            plan.to(z, w, next(it))
            inserts = [y for y in X[0] + X[1] + X[2] if key(y, z, w) not in plan.time]
            inserts += [y for y in Z if (y, w) in seen] + [y for y in W if (z, y) in seen]
            for y in inserts:
                plan.to(z, w, y), plan.to(z, w, next(it))
            final = (i, k) == (m - 1, order[-1])
            for r in [*it, *range(7), *P1, *P2, *P3, *Q, *R]:
                if r != (R[0] if final else Q[column]):
                    if key(z, w, r) not in plan.time:
                        plan.to(z, w, r)
            plan.to(z, w, R[0] if final else Q[column])
            seen.append((z, w))
            if not final:
                plan.to(X1[k], z, Q[column])
        if i < m - 1:
            plan.to(X1[k], Z[i + 1], Q[column])
    # rows xw
    order = []
    for a, b in zip(X2, X3):
        order += [a, b]
    for a in X1:
        order.insert(2 * X1.index(a) + 1, a)
    assert all(kind[a] != kind[b] for a, b in zip(order, order[1:])) and len(order) == len(kind)
    column = 0
    direction = W if w == W[0] else W[::-1]
    for i, x in enumerate(order):
        for w in (direction if i % 2 == 0 else direction[::-1]):
            plan.to(x, w, R[column])
            column = (column + 1) % 3
            for y in order[:i]:  # the rows yw are complete
                if kind[y] == kind[x]:
                    plan.to(x, w, y)
            plan.to(x, w, R[column])
    # initial family, one vertex after the other
    initial, leaf = list(BLOCK), (0, 4, 7)
    normalset, z_or_w = set(normals), {**{z: 1 for z in Z}, **{w: 2 for w in W}}
    split = lambda u, v: {z_or_w.get(u), z_or_w.get(v)} == {1, 2}
    for v in range(8, n):
        ys = [y for y in range(7, v) if not split(v, y)]
        u = v - 1
        if v == 8:
            path, columns, (p, a) = [7], 1, (0, 4)
        else:
            p, y = (x for x in leaf if x != u)
            a = 0 if p else 1
            plain = [x for x in ys if x in normalset and x not in (y, u)] + [y]
            strange = [x for x in ys if x not in normalset and x != u]
            if v == n - 1:
                strange.remove(P3[0])
            if u in normalset:
                plain.append(u)
            else:
                strange.insert(0, u)
            columns = len(plain) - len(strange)
            path, others = plain[-columns:], plain[:-columns]
            for x, y in zip(strange, others):
                path += [x, y]
            if v == n - 1:
                path.append(P3[0])
        assert all(x in normalset or y in normalset for x, y in zip(path, path[1:]))
        tri, e = fill(path, columns, lambda x, y: key(v, x, y) not in plan.time, p, a,
                      6 if v == n - 1 else None)
        assert leaf in tri
        initial += [key(v, *t) for t in tri]
        leaf = key(v, *e)
    assert leaf == plan.first, (leaf, plan.first)
    verify(n, 3, plan, initial, m**3)


if __name__ == "__main__":
    for d in sys.argv[1:] or ["2"]:
        triangles() if d == "2" else tetrahedra()
