"""Exact finite checks for Section 10 and the 4-cube.  Usage: python squares.py

1. The twenty squares in the 5-cube used for torsion: a binary cycle on forty
   edges, rationally independent, connected through shared edges.
2. All 17-sets of the 24 squares of the 4-cube: rational bases, bases modulo two
   and sets which peel.
"""
from itertools import combinations
import numpy as np


def cube(n):
    """signed edge-square matrix; edges (low vertex, i), squares (low vertex, i, j)"""
    edges = {(v, i): 0 for v in range(2**n) for i in range(n) if not v >> i & 1}
    edges = {e: k for k, e in enumerate(edges)}
    sq = [(v, i, j) for v in range(2**n) for i, j in combinations(range(n), 2)
          if not v >> i & 1 and not v >> j & 1]
    A = np.zeros((len(edges), len(sq)), dtype=np.int64)
    for k, (v, i, j) in enumerate(sq):
        A[edges[v, i], k] = 1
        A[edges[v | 1 << i, j], k] = 1
        A[edges[v | 1 << j, i], k] = -1
        A[edges[v, j], k] = -1
    return A, {s: k for k, s in enumerate(sq)}


def rank(A, p):
    A = A.copy() % p
    r = 0
    for c in range(A.shape[1]):
        piv = np.flatnonzero(A[r:, c])
        if len(piv) == 0:
            continue
        i = r + piv[0]
        A[[r, i]] = A[[i, r]]
        A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
        f = A[:, c].copy(); f[r] = 0
        A = (A - np.outer(f, A[r])) % p
        r += 1
        if r == len(A):
            break
    return r


def five():
    A, sq = cube(5)
    bit = lambda s: sum(1 << (i % 5) for i in s)
    chosen = []
    for i in range(5):
        T = (i, i + 1, i + 3)
        for v in T:
            d = sorted(w % 5 for w in T if w != v)
            chosen.append(sq[bit([v]), d[0], d[1]])
        d = sorted((i % 5, (i + 1) % 5))
        chosen.append(sq[0, d[0], d[1]])
    H = A[:, chosen]
    deg = np.abs(H).sum(1)
    assert len(set(chosen)) == 20 and (deg > 0).sum() == 40 and set(deg) == {0, 2}
    # rank modulo a prime is at most the rational rank, so 20 here proves independence
    assert rank(H, 1000003) == 20 and rank(H, 2) == 19
    G = (np.abs(H).T @ np.abs(H)) > 0
    seen = np.linalg.matrix_power(G.astype(float), 20) > 0
    assert seen.all()
    print("5-cube configuration: independent over Q, one binary relation, connected")


def four():
    """complements: 17 columns form a basis iff the 7 omitted ones are a basis of the
    dual matroid, i.e. a 7x7 minor of an integral kernel basis is nonzero"""
    A, sq = cube(4)
    M = A.shape[1]
    kernel = []           # boundaries of the eight 3-faces span the kernel
    for c in range(4):
        for val in (0, 1):
            col = np.zeros(M, dtype=np.int64)
            i, j, k = [u for u in range(4) if u != c]
            for (p, q, r), sg in (((i, j, k), 1), ((i, k, j), -1), ((j, k, i), 1)):
                col[sq[val << c, p, q]] -= sg
                col[sq[(val << c) | 1 << r, p, q]] += sg
            assert not (A @ col).any()
            kernel.append(col)
    K = np.array(kernel[:7])
    assert rank(K, 1000003) == 7 and rank(A, 1000003) == 17
    sets = np.array(list(combinations(range(M), 7)))
    det = np.concatenate([np.rint(np.linalg.det(K[:, S].transpose(1, 0, 2))).astype(int)
                          for S in np.array_split(sets, 20)])
    rows = [np.flatnonzero(A[:, c]) for c in range(M)]
    peel = 0
    for S in sets[det != 0]:
        live = np.ones(M, bool); live[S] = False
        deg = np.abs(A[:, live]).sum(1)
        todo = [c for c in np.flatnonzero(live) if (deg[rows[c]] == 1).any()]
        while todo:
            c = todo.pop()
            if live[c] and (deg[rows[c]] == 1).any():
                live[c] = False
                deg[rows[c]] -= 1
                todo += [x for x in np.flatnonzero(live) if (deg[rows[x]] == 1).any()]
        peel += not live.any()
    print("4-cube: rational bases", (det != 0).sum(), "binary bases", (det % 2 != 0).sum(),
          "peelable", peel, "largest torsion", abs(det).max())


if __name__ == "__main__":
    five()
    four()
