# SPDX-License-Identifier: Apache-2.0
"""Exchange graphs of all collapsible hypertrees for small n and d."""
from itertools import combinations
from math import comb


def explore(n, d, diameter):
    facets = list(combinations(range(n), d + 1))
    s = comb(n - 1, d)
    index = {f: i for i, f in enumerate(facets)}
    stars = [sum(1 << index[tuple(sorted({*r, v}))] for v in range(n) if v not in r)
             for r in combinations(range(n), d)]

    def collapsible(family):
        again = True
        while family and again:
            again = False
            for star in stars:
                t = family & star
                if t and not t & (t - 1):
                    family ^= t
                    again = True
        return not family

    # all collapsible hypertrees: add facets in the order of the list
    states = []

    def extend(family, size, start):
        if size == s:
            states.append(family)
            return
        for i in range(start, len(facets) - (s - size) + 1):
            larger = family | 1 << i
            if collapsible(larger):  # subfamilies of peelable families are peelable
                extend(larger, size + 1, i + 1)

    extend(0, 0, 0)
    known = set(states)

    def distances(start):
        dist = {start: 0}
        queue = [start]
        for family in queue:
            inside = [1 << i for i in range(len(facets)) if family >> i & 1]
            outside = [1 << i for i in range(len(facets)) if not family >> i & 1]
            for x in inside:
                for y in outside:
                    other = family ^ x ^ y
                    if other in known and other not in dist:
                        dist[other] = dist[family] + 1
                        queue.append(other)
        return dist

    cone = sum(1 << i for i, f in enumerate(facets) if 0 in f)
    dist = distances(cone)
    assert len(dist) == len(states)
    assert all(k == bin(t & ~cone).count("1") for t, k in dist.items())
    text = f"n={n} d={d}: {len(states)} collapsible hypertrees, s={s}, connected, " \
           f"distance to a cone = number of facets outside, at most {max(dist.values())}"
    if diameter:
        text += f", diameter {max(max(distances(t).values()) for t in states)}"
    print(text, flush=True)


def disjoint():
    """Two disjoint collapsible hypertrees on six vertices, with collapses."""
    first = "456 346 136 126 245 235 135 234 124 123".split()
    second = "125 134 345 145".split()
    rest = [f for f in ("".join(c) for c in combinations("123456", 3))
            if f not in first and f not in second]
    assert len(first) == 10 and len(rest) == 6 and all("6" in f for f in rest)
    for order in (first, second + rest):
        for i, f in enumerate(order):
            assert any(not any(set(e) <= set(g) for g in order[i + 1:]) for e in combinations(f, 2)), f
    print("two disjoint collapsible hypertrees on six vertices")


if __name__ == "__main__":
    disjoint()
    for n, d, full in ((4, 2, True), (5, 2, True), (5, 3, True), (6, 3, True), (6, 4, True), (6, 2, False)):
        explore(n, d, full)
