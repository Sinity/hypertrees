# SPDX-License-Identifier: Apache-2.0
"""Checks for the paper on the number of collapsible hypertrees.

1. For (n, d) = (4, 2), (5, 2), (5, 3) and several sets of roots: the number of
   successful codes equals the number of facet choices that can be peeled.
2. The numerical constants. Needs NumPy."""
from itertools import combinations, product
from math import comb, exp, log
import random

import numpy as np


def activates(n, d, roots, test):
    """Activate ridges until nothing changes; test(ridge, vertices) decides."""
    ridges = list(combinations(range(n), d))
    active = set(roots)
    while True:
        new = [r for r in ridges if r not in active and test(r, [
            v for v in range(n) if v not in r and all(
                tuple(sorted({*r, v} - {x})) in active for x in r)])]
        if not new:
            return len(active) == len(ridges)
        active.update(new)


def codes(n, d, trials):
    ridges = list(combinations(range(n), d))
    s = comb(n - 1, d)
    for k in range(trials):
        random.seed(k)
        roots = [r for r in ridges if 0 in r] if k == 0 else random.sample(ridges, len(ridges) - s)
        rest = [r for r in ridges if r not in roots]
        ordinal = choice = 0
        for c in product(range(1, n - d + 1), repeat=s):
            demand = dict(zip(rest, c))
            ordinal += activates(n, d, roots, lambda r, vs: len(vs) >= demand[r])
            choice += activates(n, d, roots, lambda r, vs: (
                [v for v in range(n) if v not in r][demand[r] - 1] in vs))
        assert ordinal == choice, (roots, ordinal, choice)
        print(f"n={n} d={d} roots {k}: {ordinal} successful codes and choices")


def cost(a):
    """I_a, the maximum over m > 0 of log(m/(1-e^-m)) - m/a."""
    lo, hi = 1e-6, 200.0
    f = lambda m: log(m / (1 - exp(-m))) - m / a
    for _ in range(300):
        p, q = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (p, hi) if f(p) < f(q) else (lo, q)
    return f(lo)


def constants():
    x, w = np.polynomial.legendre.leggauss(300)
    t, w = (x + 1) / 2, w / 2
    B = lambda y: -np.log1p(-y) - y
    lower = 0
    for u, v in zip(t, w):
        h, r = 2 / (1 + u), u + (1 - u) * t
        lower += v * u * (-h * log(u) - (1 - u) * np.sum(w * 2 / r**2 * B(r * h / 2)))
    assert abs(lower - (3 - 4 * log(2))) < 1e-7
    phi = lambda b: 1 - b * log(1 + 1 / b)
    upper = (32 / 75 * phi(.5) + 2 * (64 / 225 - 16 / 135) * phi(1.75)
             + (128 / 675 - 64 / 405 + 1 / 27) * phi(3))
    # the same integral, computed from the construction
    direct = 0
    for u, v in zip(t**4, w * 4 * t**3):
        L, R = .8 * u**.75, 8 / 15 * u**.75 - u**1.5 / 3
        direct += v / u * (L * L * phi(.5) + 2 * L * R * phi(1.75) + R * R * phi(3))
    assert abs(upper - direct) < 1e-9
    print(f"d=2: {lower:.6f} <= J <= {upper:.6f}, I = {cost(3):.6f}")
    print(f"bases per facet: {exp(-upper):.4f}, {exp(-lower):.4f}, {exp(-cost(3)):.4f}")
    print(f"exponent of the probability: {lower - cost(3):.4f}, {upper - cost(3):.4f}")
    for d in (3, 4, 5):
        gamma = (1.5 * log(3) - 13 / 9) * (2 / 9)**d
        print(f"d={d}: {cost(d + 1) + gamma:.4f} <= J <= "
              f"{upper + sum(1 / j for j in range(3, d + 1)):.4f}, I = {cost(d + 1):.4f}")


if __name__ == "__main__":
    codes(4, 2, 4)
    codes(5, 2, 6)
    codes(5, 3, 6)
    constants()
