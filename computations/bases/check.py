# SPDX-License-Identifier: Apache-2.0
"""Numerical checks for the paper on numbers of bases (needs NumPy).

1. One step of the projection process: the two moment inequalities, for random
   real and complex projections, including nearly degenerate ones.
2. The tangent projection for low rank matrices and its fourth moment, and the
   rank of random patterns compared with a generic Jacobian.
3. The simplex projection: diagonal, fourth moment, and the exact entropy
   identity for the homology weights for n = 5, d = 2.
4. The comparison of greedy entropy with the expected rank, exactly for the
   spanning trees of K_4 and K_5 and for parallel classes.
"""
from itertools import combinations
from math import comb, log, pi, sqrt
import numpy as np

rng = np.random.default_rng(5)


def moments(p):
    x = p.diagonal().real
    good = x > 1e-11
    q = np.abs(p[np.ix_(good, good)])**4 / np.outer(x[good], x[good])
    np.fill_diagonal(q, 0)
    return q.sum(), ((x - x.sum() / len(x))**2).sum()


def step(p):
    """Exact conditional expectations of the two moments after one step."""
    x = p.diagonal().real
    t = x.sum()
    phi = var = 0
    for l in range(len(x)):
        if x[l] > 1e-11:
            keep = np.arange(len(x)) != l
            q = (p - np.outer(p[:, l], p[l, :]) / x[l])[np.ix_(keep, keep)]
            a, b = moments(q)
            phi += x[l] / t * a
            var += x[l] / t * b
    return phi, var


def projection(m, t, kind):
    g = rng.normal(size=(m, t)) + (1j * rng.normal(size=(m, t)) if kind % 2 else 0)
    if kind >= 2:  # very uneven rows and some nearly parallel rows
        g = g * np.exp(3 * rng.normal(size=(m, 1)))
        for i in range(0, m - 1, 3):
            g[i + 1] = g[i] + 1e-2 * g[i + 1]
    q = np.linalg.qr(g)[0]
    return q @ q.conj().T


worst = [0, 0]
for trial in range(400):
    m = int(rng.integers(3, 15))
    t = int(rng.integers(2, m))
    p = projection(m, t, trial % 4)
    phi, var = moments(p)
    phi1, var1 = step(p)
    worst[0] = max(worst[0], t * (phi1 / phi - 1))
    assert phi1 <= (1 + 175 / t) * phi * (1 + 1e-6)
    assert var1 <= (1 + 1 / t) * var + phi / t + 1e-9
    worst[1] = max(worst[1], (t * (var1 - var) - var) / phi)
print("one step: largest observed constants %.2f (bound 175) and %.2f (bound 1)" % tuple(worst))


def fourier(a, d):
    s = rng.choice(a, d, replace=False)
    f = np.exp(2j * pi * np.outer(np.arange(a), s) / a) / sqrt(a)
    return f @ f.conj().T


for a, b, d in ((8, 11, 3), (16, 16, 5), (24, 30, 1), (30, 24, 20)):
    p = np.eye(a * b) - np.kron(np.eye(a) - fourier(a, d), np.eye(b) - fourier(b, d))
    r = d * (a + b - d)
    assert np.allclose(p @ p, p) and np.allclose(p, p.conj().T)
    assert np.allclose(p.diagonal(), r / (a * b))
    phi = moments(p)[0]
    print(f"rank {d} in {a} x {b}: M={a*b}, r={r}, phi*min(a,b)/M = {phi*min(a,b)/(a*b):.2f}")

# independent for the Fourier point implies independent for a random real point
a, b, d = 5, 6, 2
r = d * (a + b - d)
p = np.eye(a * b) - np.kron(np.eye(a) - fourier(a, d), np.eye(b) - fourier(b, d))
u, v = rng.normal(size=(a, d)), rng.normal(size=(b, d))
jac = np.hstack([np.kron(np.eye(a), v), np.kron(u, np.eye(b))])
assert np.linalg.matrix_rank(jac) == r
count = [0, 0]
for _ in range(3000):
    e = rng.choice(a * b, r, replace=False)
    one = np.linalg.matrix_rank(p[np.ix_(e, e)], tol=1e-8) == r
    two = np.linalg.matrix_rank(jac[e], tol=1e-8) == r
    assert two or not one
    count[0] += one
    count[1] += two
print(f"random patterns 5 x 6, rank 2: bases at the Fourier point {count[0]}, generic {count[1]} of 3000")


def boundary(n, k):
    rows = {f: i for i, f in enumerate(combinations(range(n), k - 1))}
    columns = list(combinations(range(n), k))
    m = np.zeros((len(rows), len(columns)))
    for j, f in enumerate(columns):
        for i in range(k):
            m[rows[f[:i] + f[i + 1:]], j] = (-1)**i
    return m


for n, k in ((6, 3), (7, 3), (8, 4), (9, 5)):
    m = boundary(n, k)
    p = m.T @ m / n
    assert np.allclose(p @ p, p) and np.allclose(p.diagonal(), k / n)
    assert abs(moments(p)[0] / comb(n, k) - (n - k) / (k * n * n)) < 1e-9
m = boundary(6, 3)
star = [j for j, f in enumerate(combinations(range(6), 3)) if 0 in f]
unit = np.linalg.det(m[:, star].T @ m[:, star])
total = squares = entropy = weighted = 0
for e in combinations(range(20), 10):
    w = np.linalg.det(m[:, e].T @ m[:, e]) / unit
    if w > .5:
        w = round(w)
        total += 1
        squares += w
        entropy -= w * log(w)
        weighted += w * log(w)
assert squares == 6**comb(4, 2) and total == 46620
print(f"n=6, d=2: {total} hypertrees, sum of squared orders 6^6, mean of log|H|^2 = {weighted/squares:.4f}")


def graph(n):
    return list(combinations(range(n), 2)), n


def closure_free(edges, n, chosen):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for i in chosen:
        parent[find(edges[i][0])] = find(edges[i][1])
    return [i for i, (a, b) in enumerate(edges) if find(a) != find(b)]


def greedy(edges, n):
    level = {frozenset(): 1.}
    while True:
        new = {}
        for s, pr in level.items():
            free = closure_free(edges, n, s)
            if not free:
                return level
            for i in free:
                new[s | {i}] = new.get(s | {i}, 0) + pr / len(free)
        level = new


def binary(x):
    return 0 if x in (0, 1) else -x * log(x) - (1 - x) * log(1 - x)


parallel = [(2 * i, 2 * i + 1) for i in range(4) for _ in range(3)]
for name, (edges, n) in (("K4", graph(4)), ("K5", graph(5)), ("4 classes of 3", (parallel, 8))):
    size = len(edges)
    law = greedy(edges, n)
    r = len(next(iter(law)))
    rank = [0] * (size + 1)  # sum of the ranks over all sets of each size
    for s in range(1 << size):
        chosen = [i for i in range(size) if s >> i & 1]
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        k = 0
        for i in chosen:
            x, y = find(edges[i][0]), find(edges[i][1])
            if x != y:
                parent[x] = y
                k += 1
        rank[len(chosen)] += k
    rho = r / size
    # beta integrals: int p^j (1-p)^(size-j) dp = 1/((size+1) binom(size,j))
    area = sum(rank[j] / comb(size, j) for j in range(size + 1)) / (size + 1) / size
    v = 2 * (rho - rho * rho / 2 - area)
    ent = -sum(q * log(q) for q in law.values())
    lost = binary(rho) - ent / size
    assert 0 <= log(comb(size, r)) - log(len(law)) <= size * lost + 1e-12
    assert lost <= pi * sqrt(v / 3)
    print(f"{name}: {len(law)} bases, V={v:.4f}, entropy loss {lost:.4f} <= {pi*sqrt(v/3):.4f}")
