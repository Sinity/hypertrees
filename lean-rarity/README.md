# Counting hypertrees and measuring the probability of collapse

Lean 4.37.1 with Mathlib v4.37.1. This project treats the complete simplex
and fixed dimension *d* ≥ 2. It gives both conclusions of the theorem in the
[earlier paper](../hypertrees.pdf) and the collapse rate in a finite
formulation. It proves [Conjecture 1.3 of Linial and Peled](https://arxiv.org/abs/1801.02423v1)
and answers their Question 1.6.

Let *T* be the number of rational hypertrees of dimension *d* on *n* labelled vertices and *C* the number of
those which can be collapsed. Put *s* = C(*n*−1, *d*), *a* = *d*+1, *I*ₐ = max over *m* > 0 of
log(*m*/(1−e^(−*m*))) − *m*/*a*, and γ_d = (3/2·log 3 − 13/9)(2/9)^d, which is positive.

| Statement, for every ε > 0 and all large *n* | Declaration |
|---|---|
| *C* ≤ exp(−*s*(γ_d − ε))·*T*, for every fixed *d* ≥ 2 | `Rarity.linial_peled` |
| *C* ≤ exp(−*c*·*n*^d)·*T* with some *c* > 0 that depends on *d* only | `Rarity.linial_peled_power` |
| *C* ≤ exp(*s*(log *n* − *I*ₐ − γ_d + ε)), for every fixed *d* ≥ 2 | `Rarity.collapsible_upper` |
| log *T* ≥ *s*(log *n* − *I*ₐ − ε), for every fixed *d* ≥ 2 | `Dense.treeLower` |
| *d* = 2: *C* ≤ exp(*s*(log *n* − (3 − 4 log 2) + ε)) | `Rarity.Two.collapsible_upper_two` |
| *d* = 2: *C* ≤ exp(−*s*(3 − 4 log 2 − *I*₃ − ε))·*T* | `Rarity.linial_peled_two` |
| *d* = 2: *C* ≤ exp(−*s*/30)·*T* | `Rarity.linial_peled_two_explicit` |

## Limits for the complete simplex

For every fixed *d* ≥ 2 put *c*<sub>d</sub> = `Rarity.Rate.rateConst d`.

| Statement | Declaration in `Rarity.Rate` |
|---|---|
| log *n* − (log *C*)/*s* → *c*<sub>d</sub> | `rateConst_spec` |
| The finite template infima below tend to *c*<sub>d</sub> | `rateConst_templates` |
| log *n* − (log *T*)/*s* → *I*ₐ | `tree_rate` |
| −log(*C*/*T*)/*s* → *c*<sub>d</sub> − *I*ₐ > 0 | `ratio_rate`, `ratio_pos` |
| *I*ₐ + γ_d ≤ *c*<sub>d</sub> ≤ *H* + ∑_{j=3}^d 1/j | `rateConst_bounds` |
| 3 − 4 log 2 ≤ *c*₂ < 0.2712 | `rateConst_two` |

Here *H* is `Rarity.Low.rate2`, the explicit cost of Section 6 of
[Collapsible hypertrees](../collapsible-hypertrees.pdf). The upper bound
starting at *J*₂ instead of *H* uses a written specialization of
`Rarity.Low.rate_step`. The decimal bounds on *J*₂ − *I*₃ in Corollary 3
are also written. `Rarity.collapsible_two_sided` gives the eventual bounds
exp(−*s*/10) ≤ *C*/*T* ≤ exp(−*s*/30) in dimension two.

`rate_theorem` identifies the count limit with the limit as *R* grows of
the infimum of `Tpl.cost` over `k` labels and `L` levels with `k,L ≥ R`,
any finite time alphabet and `Tpl.defect` at most 1/*R*. In [Tpl.lean](Tpl.lean)
each *d*-set of distinct labels has a joint law of level and time. Both averages
give these sets equal weight. The cost uses
the level marginal. The defect compares the upper endpoint of a level
with the sum over labels outside the set divided by *k*. Each summand is
the product of strict earlier-time probabilities for that one replacement label. In Section 1.2
of the paper labels have arbitrary masses, draws may repeat and thresholds
range over the unit interval. Section 4 compares the two infima on paper.

`Rarity.treeUpper` and `Dense.treeLower` give the two sides of the
[basis count](../uniform-hypertrees.pdf) for the complete complex.
The lower bound uses a determinant integral. This project does not cover
the general host theorem, growing dimension or an explicit starting size.

## Checking it

```sh
lake exe cache get
bash check.sh
```

The script compiles 65 modules in a fresh directory, then runs `Check.lean`.
It expects 53 reports listing `propext`, `Classical.choice` and `Quot.sound`.
Select Lean 4.37.1 also outside the project, since the script changes directory.

The folder [alignment](alignment/) compares the statements with the paper. `Align.lean` defines hypertrees by their homology
in coordinates and collapses by the removal of facets, both written from the paper, and proves that these definitions
agree with the ones used in the proof. It then derives the earlier limsup bound (`Audit.printed`), the probability bound
(`Audit.power`) and Conjecture 1.3 (`Audit.conjecture`). `AlignTwo.lean` treats
*d* = 2. `Audit.J_two` retains a rate hypothesis. `Rarity.Rate.rateConst_two`
gives the bound unconditionally for the count limit. These alignment files
address the earlier bounds and definitions only.

Two comments in the sources are older than the rate theorem. In `Interface.lean`, `TreeLower d` is the only statement about all
hypertrees that the one-sided bound for *C*/*T* needs. The exact rate uses both bounds for *T*. In `alignment/AlignTwo.lean`, the count limit
that `Audit.J_two` assumes is now proved as `Rarity.Rate.rateConst_spec`.

```sh
lake build
mkdir -p .lake/alignment
export LEAN_PATH="$PWD/.lake/alignment:$(lake env printenv LEAN_PATH)"
lean -DwarningAsError=true -o .lake/alignment/Align.olean alignment/Align.lean
lean -DwarningAsError=true alignment/AlignTwo.lean
```

## Review

AI systems wrote the proofs under Sinity's direction. For the earlier rarity
proof, a separate AI session compiled the sources, checked the axioms of
1215 constants in the original 38 modules, ran Lean's own `leanchecker`
and wrote the alignment files. Those numbers describe the earlier version
only. For the extended project, the build log reports the three
standard axioms for each of the 53 queries. An independent AI review
compared the new statements with the papers. Another AI session compiled
the 65 modules again from the same sources, checked the axioms of all 2150
constants in them, ran `leanchecker` on every module and compiled both
alignment files. The translation between
the two template problems is a written argument. There has been no
independent human review.

`Hall.lean`, `Boundary.lean` and `Codes.lean` are copies of the files in [lean](../lean/). The code is under the
[Apache License 2.0](LICENSE).
