"""Numerical checks of the formulas in forests.tex (no part of a proof).

Checks A' against finite differences, the two forms of B, stationarity of B in
t, K = K' = 0 at the threshold, the second-order constant, the corner integral
of Lemma 8, and the Linial--Peled constants.
Usage: python check.py
"""
from math import exp, log
import numpy as np
from forest_sample import solve

LP = {2: 2.754, 3: 3.907, 4: 4.962, 5: 5.984}
for d in range(2, 9):
    a = d + 1
    lam = solve(lambda l: 1 / l - 1 / (exp(l) - 1) - 1 / a, 1e-9, a)
    x = lam / (exp(lam) - 1)
    y, t0, I = 1 - x, 1 - exp(-lam), log(x) + d * (1 - x)
    c = lambda t: x / ((1 - t) * t**(d - 1))
    W = lambda t: 1 - t**a - a * (1 - t) * t**d
    A = lambda t: t + c(t) * W(t) / a
    cp = lambda t: c(t) * (1 / (1 - t) - (d - 1) / t)
    Ap = lambda t: 1 - d * x + cp(t) * W(t) / a
    h = lambda t: -t * log(t) - (1 - t) * log(1 - t)
    B = lambda t, al: h(t) + t * (d * log(t) - I) + c(t) * W(t) / a - (al - t) * log(c(t))
    B2 = lambda t, al: (-d * y * t + c(t) * W(t) / a + (d - 1) * log(t) - log(x)
                        + (1 - al) * log(c(t)))
    g = lambda al: al * (1 - log(a * al))
    K = lambda t: g(A(t)) - B(t, A(t))
    crit = y / t0**d
    assert abs(A(t0) - crit) < 1e-9 and abs(K(t0)) < 1e-9
    if d in LP:
        assert abs(a * crit - LP[d]) < 6e-4
    e = (1 - t0) * 1e-3
    for u in (.1, .4, .8):
        t = t0 + u * (1 - t0)
        assert abs((A(t + e) - A(t - e)) / (2 * e) - Ap(t)) < 1e-3
        assert abs(B(t, .97) - B2(t, .97)) < 1e-9
        db = (B(t + e, .97) - B(t - e, .97)) / (2 * e)
        assert abs(db - (A(t) - .97) * cp(t) / c(t)) < 1e-3 * (1 + abs(db))
        dk = (K(t + e) - K(t - e)) / (A(t + e) - A(t - e))
        assert abs(dk - log(c(t) / (a * A(t)))) < 1e-3
    t = t0 + e
    second = y / (2 * crit * (1 - t0) * Ap(t0))
    assert abs(K(t) / (A(t) - crit)**2 / second - 1) < .05
    v = (np.arange(200000) + .5) / 200000
    corner = np.min([(1 - v)**j + 2 * j * v / 3 - (d * v**a if j == a else 0)
                             for j in range(a + 1)], axis=0).mean() - 2 / 3
    assert corner > 1 / 81
    print(f"d={d} alpha*={crit:.5f} core at alpha*={t0*y:.5f} core at 1={y:.5f} "
          f"f(1)={-I:.5f} K(1)={I + 1 - log(a):.5f} corner={corner:.5f}")
print("all checks passed")
