# Rational hypertrees

**Sinity · Research preprints**

Take the complete graph on *n* labelled vertices and choose triangles that
span the space of cycles without any redundancy over the rationals. The result
is a two-dimensional *rational hypertree*, the analogue of a spanning tree. The
same definition makes sense in every dimension *d*. This repository contains
papers about hypertrees chosen uniformly at random, and about *forests*, which are
sets of faces without redundancy that need not span.

| Paper | Question | Answer |
| --- | --- | --- |
| [The local limit of uniform rational hypertrees](local-limit.pdf) ([source](local-limit.tex)) | What does a uniform hypertree look like near a typical face? Is there a local limit, as Mészáros asked in [Problem 6.1](https://arxiv.org/pdf/2101.11504v3#page=26)? | Yes, for every fixed *d* ≥ 2. The limit is an explicit two-type branching tree, different from the limit for the torsion-weighted measure. |
| [Uniform simplicial forests beyond the homology threshold](forests.pdf) ([source](forests.tex)) | How many forests have a given number of faces, and what does a uniform one look like? | The exponential constant and the local limit at every density up to that of a hypertree. From the threshold of [Linial and Peled](https://arxiv.org/abs/1410.1281) on, a uniform forest contains a core of positive density that cannot be collapsed. Its size is determined. |
| [Uniform cubical trees and the probability of collapse](cubes.pdf) ([source](cubes.tex)) | The same questions for faces of the *n*-dimensional cube. How likely is a uniform tree to be collapsible? | The exponential constant and the local limit for every fixed dimension. Collapse is exponentially rare for *k* ≥ 3. For squares it is rare too, but at a strictly slower rate, and a uniform tree has much 2-torsion. |
| [Counting labelled rational hypertrees and the exponential cost of collapsibility](hypertrees.pdf) ([source](hypertrees.tex)) | How many hypertrees are there, and how many can be collapsed ([Linial and Peled](https://arxiv.org/abs/1801.02423v1), Conjecture 1.3 and Question 1.6)? | The exponential constant of the count, and an exponentially small bound on the fraction that collapse. The exact decay rate stays open. |

## An example

In dimension two, the proportion of edges lying in exactly one triangle of a
uniform hypertree tends to 0.1608…. Under the torsion-weighted measure
it tends to 1/e² = 0.1353…. [`sample.py`](computations/local-limit/sample.py)
samples uniform hypertrees by a basis-exchange chain for comparison
(`python sample.py 20 150 20 1`, needs NumPy). It also reports the size of the core, which tends to
0.7163… of all edges. [`forests/sample.py`](computations/forests/sample.py) does the same for
forests with fewer triangles, and [`forests/check.py`](computations/forests/check.py) checks the
formulas of the forest paper numerically. [`cubes/check.py`](computations/cubes/check.py) verifies a
configuration of twenty squares used for torsion and counts the square trees of the 4-cube. The programs need Python with NumPy. The proofs do not use them.

## Proof status

AI systems developed, wrote and reviewed the proofs under Sinity's direction.
There has been no independent human review. The proofs are written proofs.
The directory [lean](lean/) contains Lean 4 proofs of finite statements used in
them: the finite upper bounds for the counts, the rank of the simplicial
boundary, the extension inequalities, the code for collapsible sets, the
reverse count for torsion and the certificate for the twenty squares. Its
[README](lean/README.md) lists them. The asymptotic statements, the local
limits and the bounds for collapse probabilities are not formalized.

## Building

Run `pdflatex` twice on any source with TeX Live 2025.

Code is under the [Apache License 2.0](LICENSE). The papers are under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
