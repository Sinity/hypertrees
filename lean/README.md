# Lean proofs

Lean 4.37.1 with Mathlib v4.37.1. These files prove the statements below. The
four on maximal families belong to the paper on greedy collapsible complexes and
contain a complete proof of its Theorem 1, including the asymptotic step. All others are
finite. The separate project [lean-rarity](../lean-rarity/) proves the bound on
the probability of collapse in `hypertrees.pdf` and the lower bound in the count of
hypertrees. The other asymptotic counts, the local limits and the rank estimates
for the random constructions have written proofs only.

| Statement | Where it is used | Lean |
|---|---|---|
| A family of sets of columns, each matched one to one with all rows, has at most as many members as there are exponent vectors of the total degree (columns minus rows) bounded by the row degrees | `hypertrees.pdf` Section 2, `local-limit.pdf` Lemma 6 | `HallCount.count` |
| The same for facets of a simplex, with the exponential bound for that number | `hypertrees.pdf` Section 2 | `HallCount.simplex` |
| The square of the signed simplicial boundary is zero, over any field | `hypertrees.pdf`, `local-limit.pdf` Section 4 | `SignedSimplex.twice` |
| The star of a vertex spans all facet boundaries, and their rank is C(n−1, d) | `local-limit.pdf` Section 4 | `SignedSimplex.star_image`, `SignedSimplex.rank` |
| A set of facets is acyclic with a full skeleton exactly if it is independent and has C(n−1, d) members | all papers | `SignedSimplex.tree_iff` |
| The two finite upper bounds for the number of hypertrees over a field | `hypertrees.pdf` Section 2 | `SignedSimplex.finite_bound` |
| Let v sets of columns be given, each spanning the column space, with every column in at most a of them. Then a family F of independent sets of s − w columns satisfies #F·vʷ ≤ (number of bases)·C(s, w)·aʷ. For facets of a simplex the sets are the stars of the vertices | `hypertrees.pdf`, `local-limit.pdf` | `ExtensionCount.selected`, `Simplicial.extension` |
| If a group acts transitively on the columns, an independent set lies in at least (M/s)^w bases | `cubes.pdf`, inequality (4) | `Transitive.extension` |
| Collapsible sets on a fixed set of rows correspond one to one to locally defined codes | collapse estimates in `hypertrees.pdf` and `cubes.pdf`, `collapsible.pdf` Section 2 | `Collapse.fixed` |
| Hence a bound for the number of codes bounds the number of collapsible sets | the same | `Collapse.count`, `Collapse.simplex` |
| Reverse count: planted sets with sum zero modulo 2 make a small binary corank unlikely | `cubes.pdf`, torsion of square trees | `Planting.reverse_count` |
| The twenty squares of the 5-cube: 40 edges, each in two of the squares; sum zero modulo 2; linearly independent over the rationals | `cubes.pdf`, torsion of square trees | `FiveCube.incidence`, `FiveCube.even`, `FiveCube.independent` |
| A maximal peelable family of triangles with a large deficit has many events with few hits | `greedy.pdf` Section 3 | `Greedy.Triangles.triangle_reduction` |
| A dense family of edge-disjoint triangles with a linear order has cubically many hits | `greedy.pdf`, Section 4 | `Greedy.Dense.dense` |
| A peelable family of triangles on n ≥ 1 vertices has at most C(n−1, 2) members | `greedy.pdf` | `Greedy.Triangles.upper` |
| For every η > 0 and all large n, every maximal peelable family of triangles on n vertices has at least C(n−1, 2) − ηn² members | `greedy.pdf`, Theorem 1 | `Greedy.Triangles.maximal` |
| Certificates with the same roots are joined by one exchange for each pivot with different columns, for any incidence structure | `exchange.pdf` Section 2 | `Exchange.Cert.sweep` |
| Any two collapsible hypertrees of dimension 2 on n vertices are joined by at most C(n−1, 2) + 2(n−1) exchanges through collapsible hypertrees; the cones are such hypertrees | `exchange.pdf`, Theorem 1 | `Exchange.Triangles.connected`, `Exchange.Triangles.cone_hypertree` |

`HallCount.simplex` and `SignedSimplex.finite_bound` hold for all d < n and
m > 0. The hypotheses of the other theorems are in their Lean statements.

Run `lake exe cache get`, then `./check.sh`. The script compiles every file in
a fresh directory and accepts only the axioms `propext`, `Classical.choice`
and `Quot.sound` for the theorems listed in `Check.lean`.

[Planting five-cube configurations](FiveCubePacking.md) extends the twenty-square certificate to a finite rank estimate under explicit hypotheses. It has a separate check, `lake env bash check-five-cube.sh`.
