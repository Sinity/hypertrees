# Collapsible hypertrees are exponentially rare: Lean proof

Lean 4.37.1 with Mathlib v4.37.1. This project proves the second conclusion of the Theorem in
[Counting labelled rational hypertrees and the exponential cost of collapsibility](../hypertrees.pdf),
for every fixed dimension *d* ≥ 2. It gives [Conjecture 1.3 of Linial and Peled](https://arxiv.org/abs/1801.02423v1)
and answers their Question 1.6. No hypothesis is left open.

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

## What is not proved here

- The upper half of log *T* = *s*(log *n* − *I*ₐ + o(1)) as a limit. [lean](../lean/) contains the finite bound behind it.
- Sections 3 to 5 of the paper. The Lean proof of the lower bound for *T* uses a determinant integral instead.
- The growth rate of *C* and the constant *J*_d of [The number of collapsible hypertrees](../collapsible.pdf).
  The bound for *d* = 2 is what the inequality *J*₂ ≥ 3 − 4 log 2 of that paper says about *C*. Its proof here is a different one.
- An explicit value from which *n* is large, and anything uniform in *d*.

## Checking it

```sh
lake exe cache get
bash check.sh
```

The script compiles the 38 modules in a fresh directory. For the 24 statements in `Check.lean` it accepts only the axioms
`propext`, `Classical.choice` and `Quot.sound`. This takes about three minutes on one core.

The folder [alignment](alignment/) compares the statements with the paper. `Align.lean` defines hypertrees by their homology
in coordinates and collapses by the removal of facets, both written from the paper, and proves that these definitions
agree with the ones used in the proof. It then derives the printed limit (`Audit.printed`), the probability bound
(`Audit.power`) and Conjecture 1.3 (`Audit.conjecture`). `AlignTwo.lean` does the same for *d* = 2. In `Audit.J_two` the
growth rate of *C* is a hypothesis.

```sh
lake build
mkdir -p .lake/alignment
export LEAN_PATH="$PWD/.lake/alignment:$(lake env printenv LEAN_PATH)"
lean -DwarningAsError=true -o .lake/alignment/Align.olean alignment/Align.lean
lean -DwarningAsError=true alignment/AlignTwo.lean
```

## Review

AI systems wrote the proofs under Sinity's direction. A second AI session, which had not worked on them, compiled the
sources again, checked the axioms of all 1215 constants in the 38 modules, ran `leanchecker` on every module and wrote
the two alignment files. It used Lean's own kernel, not a second implementation. No human has reviewed the proofs or the
comparison with the paper.

`Hall.lean`, `Boundary.lean` and `Codes.lean` are copies of the files in [lean](../lean/). The code is under the
[Apache License 2.0](LICENSE).
