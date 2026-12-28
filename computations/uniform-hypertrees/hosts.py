# SPDX-License-Identifier: Apache-2.0
"""Small hosts: checks (R1), (R2), the rank, the extension inequality for bases and
the finite upper bound for the number of matchable sets, by exact enumeration."""
from itertools import combinations, product
from math import comb, exp, log


def simplicial(n, d):
    rid = {e: i for i, e in enumerate(combinations(range(n), d))}
    cols = [{rid[f[:i] + f[i + 1:]]: (-1)**i for i in range(d + 1)} for f in combinations(range(n), d + 1)]
    return f"complete complex n={n}, d={d}", d + 1, n - d, len(rid), cols, comb(n - 1, d)


def multipartite(m, k):
    rid, cols = {}, []
    for f in product(range(m), repeat=k + 1):
        cols.append({rid.setdefault((i, f[:i] + f[i + 1:]), len(rid)): (-1)**i for i in range(k + 1)})
    return f"multipartite m={m}, k={k}", k + 1, m, len(rid), cols, m**(k + 1) - (m - 1)**(k + 1)


def cube(n, k):
    """faces are words in 0, 1, 2, where 2 is a free coordinate"""
    faces = [f for f in product(range(3), repeat=n)]
    rid = {f: i for i, f in enumerate(f for f in faces if f.count(2) == k - 1)}
    cols = []
    for f in faces:
        if f.count(2) == k:
            c, sign = {}, 1
            for i in range(n):
                if f[i] == 2:
                    for v in (0, 1):
                        c[rid[f[:i] + (v,) + f[i + 1:]]] = sign * (-1)**v
                    sign = -sign
            cols.append(c)
    s = sum((-1)**(k - 1 - j) * 2**(n - j) * comb(n, j) for j in range(k)) - (-1)**(k - 1)
    return f"cube n={n}, k={k}", 2 * k, n - k + 1, len(rid), cols, s


P = 2**31 - 1


def reduce(v, basis):
    """v modulo the span of an echelon basis {pivot: vector}, over the prime field"""
    v = dict(v)
    for p, w in basis:
        if v.get(p):
            q = v[p]
            for i, x in w.items():
                v[i] = (v.get(i, 0) - q * x) % P
    return {i: x % P for i, x in v.items() if x % P}


def bases(cols, s):
    """all independent s-sets, by depth first search (independence over the rationals and over
    the field with 2^31-1 elements agree here, since all minors are far smaller)"""
    out, stack = [], [(0, (), ())]
    while stack:
        i, chosen, basis = stack.pop()
        if len(chosen) == s:
            out.append(chosen)
            continue
        if len(cols) - i < s - len(chosen):
            continue
        stack.append((i + 1, chosen, basis))
        v = reduce(cols[i], basis)
        if v:
            p = min(v)
            inv = pow(v[p], P - 2, P)
            stack.append((i + 1, chosen + (i,), basis + ((p, {j: x * inv % P for j, x in v.items()}),)))
    return out


def lam(a):
    lo, hi = 1e-9, a
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if 1 / mid - 1 / (exp(mid) - 1) > 1 / a else (lo, mid)
    return lo


for host in (simplicial(5, 2), simplicial(6, 2), simplicial(6, 3), multipartite(2, 2), multipartite(2, 3), cube(3, 2), cube(4, 3)):
    name, a, b, D, cols, s = host
    M = len(cols)
    deg = [0] * D
    for c in cols:
        assert len(c) == a
        for i in c:
            deg[i] += 1
    assert deg == [b] * D and M * a == b * D                                    # (R1)
    pairs = [q for c in cols for q in combinations(sorted(c), 2)]
    assert len(pairs) == len(set(pairs))                                        # (R2)
    basis = ()
    for c in cols:
        v = reduce(c, basis)
        if v:
            p = min(v)
            inv = pow(v[p], P - 2, P)
            basis += ((p, {j: x * inv % P for j, x in v.items()}),)
    assert len(basis) == s                                                      # rank
    B = bases(cols, s)
    T = len(B)
    for w in (1, 2):                                                            # extension
        if s > w:
            count = {}
            for S in B:
                for R in combinations(S, s - w):
                    count[R] = count.get(R, 0) + 1
            assert min(count.values()) >= (M / s)**w - 1e-9
    z = exp(-lam(a) / b)
    bound = log(comb(D, s)) - (M - s) * log(z) + s * log((1 - z**b) / (1 - z))  # finite bound
    assert log(T) <= bound
    print(f"{name}: a={a}, b={b}, D={D}, M={M}, rank {s}, {T} bases, log {log(T):.3f} <= {bound:.3f}")
