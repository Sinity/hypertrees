"""Basis-exchange sampling of uniform labelled rational 2-hypertrees.

Each step deletes a uniform triangle and inserts a uniform triangle among all
those restoring a basis, so the uniform law on bases is stationary.  Linear
algebra is modulo the prime 2^31-1.  A zero coefficient there which is nonzero
over Q would only suppress a legal move.  Output: ridge (edge) degree frequencies
compared with the limit law and with 1 + Poisson(2).
Usage: python sample.py n sweeps burn seed
"""
import sys
from itertools import combinations
from math import exp, factorial
import numpy as np

P = 2**31 - 1


def limit(d, kmax):
    lo, hi = 1e-9, float(d + 1)
    f = lambda l: 1 / l - 1 / (exp(l) - 1) - 1 / (d + 1)
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    l = lo
    x = l / (exp(l) - 1)
    q = [exp(-d * x) * ((l + d * x)**k - (d * x)**k) / (factorial(k) * (exp(l) - 1))
         for k in range(kmax + 1)]
    return l, x, q


def core(inc, rows):
    """number of ridges left after deleting facets through ridges of degree one"""
    live = np.ones(len(inc), bool)
    while True:
        deg = np.bincount(inc[live].ravel(), minlength=rows)
        new = live & (deg[inc] >= 2).all(1)
        if new.sum() == live.sum():
            return (deg > 0).sum()
        live = new


def main(n, sweeps, burn, seed):
    rng = np.random.default_rng(seed)
    edges = {e: i for i, e in enumerate(combinations(range(1, n), 2))}  # rows avoid 0
    alle = {e: i for i, e in enumerate(combinations(range(n), 2))}
    tri = list(combinations(range(n), 3))
    s = len(edges)
    rows = np.zeros((len(tri), 3), dtype=np.int64)
    sign = np.zeros((len(tri), 3), dtype=np.int64)
    inc = np.zeros((len(tri), 3), dtype=np.int64)
    for t, (i, j, k) in enumerate(tri):
        for c, (e, g) in enumerate((((j, k), 1), ((i, k), P - 1), ((i, j), 1))):
            inc[t, c] = alle[e]
            if e in edges:
                rows[t, c], sign[t, c] = edges[e], g
    # Start at the star of vertex 0: column (0,j,k) is the unit vector of (j,k).
    basis = np.array([t for t, u in enumerate(tri) if u[0] == 0])
    basis = basis[np.argsort([edges[tri[t][1:]] for t in basis])]
    inv = np.eye(s, dtype=np.int64)
    hist = np.zeros(n, dtype=np.int64)
    leaves, cores = [], []
    for step in range(sweeps * s):
        r = rng.integers(s)
        w = inv[r]
        coef = (w[rows] * sign % P).sum(1) % P
        t = rng.choice(np.flatnonzero(coef))
        if t != basis[r]:
            col = np.zeros(s, dtype=np.int64)
            for c in range(3):
                col = (col + inv[:, rows[t, c]] * sign[t, c]) % P
            piv = pow(int(coef[t]), P - 2, P)
            new = w * piv % P
            nz = np.flatnonzero(col)
            inv[nz] = (inv[nz] - col[nz, None] * new[None, :] % P) % P
            inv[r] = new
            basis[r] = t
        if step >= burn * s and step % s == 0:
            deg = np.bincount(inc[basis].ravel(), minlength=len(alle))
            hist += np.bincount(deg, minlength=n)[:n]
            leaves.append((deg == 1).mean())
            cores.append(core(inc[basis], len(alle)) / len(alle))
    emp = hist / hist.sum()
    l, x, q = limit(2, 9)
    print(f"n={n} samples={len(leaves)} lambda={l:.6f} x={x:.6f}")
    print("k  sampled   limit     1+Poisson(2)")
    for k in range(1, 9):
        print(f"{k}  {emp[k]:.5f}   {q[k]:.5f}   {exp(-2)*2**(k-1)/factorial(k-1):.5f}")
    print(f"core fraction {np.mean(cores):.5f}, sd over samples {np.std(cores):.5f}")
    print(f"leaf fraction {np.mean(leaves):.5f}, sd over samples {np.std(leaves):.5f}")


if __name__ == "__main__":
    main(*map(int, sys.argv[1:5]))
