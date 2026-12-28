"""Uniform k-element rational 2-forests: leaves, isolated edges and the 2-core.

Basis exchange in the rank-k truncation: every boundary column is mapped by one
random k x s matrix modulo the prime 2^31-1, so k columns are independent there
exactly when they are independent modulo the prime, up to a negligible failure
probability.  Compared with the limits at density alpha = k/s.
Usage: python sample.py n alpha sweeps burn seed
"""
import sys
from itertools import combinations
from math import exp
import numpy as np

P = 2**31 - 1


def solve(f, lo, hi):
    """root of f on [lo, hi], where f changes sign from + to -"""
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return lo


def limit(d, alpha):
    a = d + 1
    lam = solve(lambda l: 1 / l - 1 / (exp(l) - 1) - 1 / a, 1e-9, a)
    x = lam / (exp(lam) - 1)
    y, t0 = 1 - x, 1 - exp(-lam)
    crit = y / t0**d
    if alpha < crit:
        return dict(critical=crit, isolated=exp(-a * alpha), leaf=a * alpha * exp(-a * alpha))
    c = lambda t: x / ((1 - t) * t**(d - 1))
    A = lambda t: t + c(t) * (1 - t**a - a * (1 - t) * t**d) / a
    if alpha == 1:
        t, nu = 1., d * x
    else:
        t = solve(lambda t: alpha - A(t), t0, 1 - 1e-12)
        nu = c(t) * (1 - t**d)
    return dict(critical=crit, t=t, isolated=(1 - t) * exp(-nu),
                leaf=exp(-nu) * ((1 - t) * nu + t * x), core=t * y)


def mulmod(A, B):
    """A @ B modulo P for int64 matrices, splitting one factor into 16-bit halves"""
    lo, hi = B & 0xFFFF, B >> 16
    def part(X):  # exact in float64 only below 2^53, so split A as well
        a0, a1 = A & 0x7FFF, A >> 15
        r0 = (a0.astype(float) @ X.astype(float)).astype(np.int64) % P
        r1 = (a1.astype(float) @ X.astype(float)).astype(np.int64) % P
        return (r0 + (r1 << 15)) % P
    return (part(lo) + (part(hi) << 16)) % P


def core(inc, rows):
    """number of edges left after deleting triangles through edges of degree one"""
    live = np.ones(len(inc), bool)
    while True:
        deg = np.bincount(inc[live].ravel(), minlength=rows)
        new = live & (deg[inc] >= 2).all(1)
        if new.sum() == live.sum():
            return (deg > 0).sum()
        live = new


def main(n, alpha, sweeps, burn, seed):
    rng = np.random.default_rng(seed)
    alle = {e: i for i, e in enumerate(combinations(range(n), 2))}
    row = {e: i for i, e in enumerate(combinations(range(1, n), 2))}
    tri = list(combinations(range(n), 3))
    s = len(row)
    k = round(alpha * s)
    G = rng.integers(0, P, (k, s))
    C = np.zeros((k, len(tri)), dtype=np.int64)
    inc = np.empty((len(tri), 3), dtype=np.int64)
    for t, (i, j, l) in enumerate(tri):
        for q, (e, g) in enumerate((((j, l), 1), ((i, l), -1), ((i, j), 1))):
            inc[t, q] = alle[e]
            if e in row:
                C[:, t] = (C[:, t] + g * G[:, row[e]]) % P
    basis = np.array([t for t, u in enumerate(tri) if u[0] == 0][:k])
    # invert the starting matrix by Gauss-Jordan elimination
    W = np.concatenate([C[:, basis], np.eye(k, dtype=np.int64)], 1)
    for i in range(k):
        p = i + np.flatnonzero(W[i:, i])[0]
        W[[i, p]] = W[[p, i]]
        W[i] = W[i] * pow(int(W[i, i]), P - 2, P) % P
        f = W[:, i].copy(); f[i] = 0
        W = (W - f[:, None] * W[i][None, :] % P) % P
    inv = W[:, k:]
    out = []
    for step in range(sweeps * k):
        r = rng.integers(k)
        coef = mulmod(inv[r:r + 1], C)[0]
        t = rng.choice(np.flatnonzero(coef))
        if t != basis[r]:
            col = mulmod(inv, C[:, t:t + 1])[:, 0]
            new = inv[r] * pow(int(coef[t]), P - 2, P) % P
            inv = (inv - col[:, None] * new[None, :] % P) % P
            inv[r] = new
            basis[r] = t
        if step >= burn * k and step % k == 0:
            deg = np.bincount(inc[basis].ravel(), minlength=len(alle))
            D = len(alle)
            out.append(((deg == 0).sum() / D, (deg == 1).sum() / D, core(inc[basis], D) / D))
    m, sd = np.mean(out, 0), np.std(out, 0)
    lim = limit(2, alpha)
    print(f"n={n} k={k} alpha={alpha} samples={len(out)} " + " ".join(f"{a}={b:.4f}" for a, b in lim.items()))
    print("sampled isolated %.4f (%.4f) leaf %.4f (%.4f) core %.4f (%.4f)" %
          (m[0], sd[0], m[1], sd[1], m[2], sd[2]))


if __name__ == "__main__":
    v = sys.argv
    main(int(v[1]), float(v[2]), int(v[3]), int(v[4]), int(v[5]))
