# Counting labelled rational hypertrees and the exponential cost of collapsibility

For each fixed dimension *d* ≥ 2, this paper gives the exponential constant
in the count of labelled rational hypertrees. Under the uniform distribution,
the fraction that admit a *d*-collapse is exponentially small in the number
of top-dimensional faces.

[Read the paper (PDF, 10 pages)](hypertrees.pdf) · [LaTeX source](hypertrees.tex)

In dimension two, start with the complete graph on the labelled vertices.
Choose a set of triangles forming a rational hypertree, counting each such
set once. At each step, remove an edge contained in exactly one remaining
triangle together with that triangle. Success means removing every triangle.
The paper bounds the probability that such a sequence exists, leaving the
exact decay rate open.

## Proof status

The paper addresses Conjecture 1.3 and Question 1.6 of
[Linial and Peled](https://arxiv.org/abs/1801.02423v1).
AI systems developed, wrote and reviewed the proofs. No human verification
is claimed. A separate Lean check covers the finite counting inequalities
in Section 2 under their stated hypotheses. The formalization is omitted.
The homological reduction, asymptotic arguments, lower bound and collapse
estimate rely on the written proofs.

## Building the paper

Run `pdflatex hypertrees.tex` twice with TeX Live 2025 to resolve references.
