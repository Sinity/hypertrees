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
| [Covers and connected covers](covers.pdf) ([source](covers.tex)) | Take as many random triangles as a hypertree has, and suppose that no edge is isolated. Is there a substantial chance to get a hypertree, as Kalai [asked in 2008](https://gilkalai.wordpress.com/2008/07/06/from-helly-to-cayley-iv-probability-questions/)? | No, for every *d* ≥ 2 the probability is exponentially small with an explicit constant, even if we also require that the complex is connected through its (*d*−1)-faces. The paper counts covers and connected covers in general regular linear hypergraphs. |
| [The torsion of uniform hypertrees](torsion.pdf) ([source](torsion.tex)) | How large is the finite homology group of a uniform hypertree? [Mészáros](https://arxiv.org/abs/2506.14694) answered this for the torsion-weighted measure. | It is smaller by an exponential factor than under the weighted measure. The exact upper edge on the exponential scale is found. The typical size stays open. |
| [The binary homology of determinantal hypertrees](binary.pdf) ([source](binary.tex)) | For the torsion-weighted measure on two-dimensional hypertrees, homology modulo 2 [does not follow](https://arxiv.org/abs/2404.02308) the Cohen–Lenstra law. What is the limit of its dimension? | A Poisson number of small cocycles, with mean 0.000545… in closed form, plus the corank of a random binary matrix whose shape depends on that number. A law for the whole 2-primary part was announced before in a [preprint](https://doi.org/10.5281/zenodo.25147874) which is no longer available, and we claim no priority for the law. |
| [The permanent of a random 1-out complex](one-out.pdf) ([source](one-out.tex)) | Every edge chooses a triangle containing it. Is the typical number of ways to match the chosen triangles back to edges determined by the local limit, as [Linial and Peled](https://arxiv.org/abs/1801.02423v1) asked? | Yes on the exponential scale, in every dimension. The constant is an integral against a spectral measure of the limiting tree. |
| [The number of collapsible hypertrees](collapsible.pdf) ([source](collapsible.tex)) | How many hypertrees can be collapsed, and how unlikely is it that a uniform one can? [Linial and Peled](https://arxiv.org/abs/1801.02423) asked for better bounds. | The count has an exponential growth rate, given by a variational formula. In dimension two there are between (0.762*n*)^(*n*²/2) and (0.797*n*)^(*n*²/2) collapsible hypertrees, up to factors exp(o(*n*²)). No closed formula is known. |
| [Torsion in sparse random complexes on both sides of the transition](transition.pdf) ([source](transition.tex)) | Is integral homology torsion-free away from the critical density, as [Łuczak and Peled](https://arxiv.org/abs/1607.06985) conjectured? | Below it, yes with high probability, even for every subcomplex with the full lower skeleton. At each fixed density above it, a **Z**/2 summand occurs with probability bounded away from zero in dimension two and with high probability in higher dimensions. [Xu](https://doi.org/10.5281/zenodo.25005834) proved positive probability of 2-torsion in dimension two for *c* ≥ 58/5. |
| [Finite abelian groups in the homology of sparse random complexes](groups.pdf) ([source](groups.tex)) | Which finite groups occur above the transition? | Fix a finite abelian group *G*. In every sufficiently high fixed dimension it occurs as a direct summand with high probability. For a summand of order three, dimension five suffices. |
| [Cocycles of random 1-out complexes](cocycles.pdf) ([source](cocycles.tex)) | Does the sum over graphs in the last question of [Linial and Peled](https://arxiv.org/abs/1801.02423) grow as 2^Θ(*n*)? | Yes. With high probability the binary first Betti number has order *n*. In every fixed dimension *d* ≥ 2, the Betti numbers in degrees *d*−1 and *d* are *o*(*n*^*d*) with high probability over all fields simultaneously. |
| [Exchange and exact sampling for collapsible hypertrees](exchange.pdf) ([source](exchange.tex)) | Can one get from every collapsible hypertree to every other by exchanging one face at a time, as [Linial and Peled](https://arxiv.org/abs/1801.02423) asked? How can one sample them? | Yes for *d* = 2 and for *n* ≤ *d* + 3, by short paths. In higher dimension one component contains all but a factor of lower order. A different algorithm samples exactly in time exp(*O*(*n*^(*d*−1/4) log^(5/4) *n*)), compared with exp(*O*(*n*^*d*)) for simple rejection. Rapid mixing and connectivity for *d* ≥ 3 remain open. |
| [Entropy bounds for the number of bases](bases.pdf) ([source](bases.tex)) | How many hypertrees are there when the dimension grows with *n*? How many patterns of entries determine a generic low-rank matrix up to finitely many completions? | In both cases the logarithm of the number is that of the trivial upper bound, with a polynomially small relative error for proportional dimension or rank. Also a bound for all matroids from the expected rank of a random set. |
| [Greedy collapsible complexes](greedy.pdf) ([source](greedy.tex)) | Add random triangles as long as the complex stays collapsible to a graph. How many does this process acquire, as [Linial and Peled](https://arxiv.org/abs/1801.02423) asked? | (1 − o(1))*n*²/2, whatever the order of the triangles. This theorem is verified in [Lean](lean/). From dimension three on, some orders lose a positive proportion of the faces. For a random order in these dimensions there is a lower bound. |
| [Counting labelled rational hypertrees and the exponential cost of collapsibility](hypertrees.pdf) ([source](hypertrees.tex)) | How many hypertrees are there, and how many can be collapsed ([Linial and Peled](https://arxiv.org/abs/1801.02423v1), Conjecture 1.3 and Question 1.6)? | The exponential constant of the count, and an exponentially small bound on the fraction that collapse. The second result is verified in [Lean](lean-rarity/) for every fixed *d* ≥ 2. For the decay rate see [The number of collapsible hypertrees](collapsible.pdf). |

## An example

In dimension two, the proportion of edges lying in exactly one triangle of a
uniform hypertree tends to 0.1608…. Under the torsion-weighted measure
it tends to 1/e² = 0.1353…. [`sample.py`](computations/local-limit/sample.py)
samples uniform hypertrees by a basis-exchange chain for comparison
(`python sample.py 20 150 20 1`, needs NumPy). It also reports the size of the core, which tends to
0.7163… of all edges. [`forests/sample.py`](computations/forests/sample.py) does the same for
forests with fewer triangles, and [`forests/check.py`](computations/forests/check.py) checks the
formulas of the forest paper numerically. [`cubes/check.py`](computations/cubes/check.py) verifies a
configuration of twenty squares used for torsion and counts the square trees of the 4-cube.
[`covers/check.py`](computations/covers/check.py), [`torsion/check.py`](computations/torsion/check.py) and
[`one-out/check.py`](computations/one-out/check.py) check finite identities of the other papers and compute their numerical tables.
[`greedy/check.py`](computations/greedy/check.py) builds two of the extremal families of the greedy paper and tests that they are maximal.
[`collapsible/check.py`](computations/collapsible/check.py) checks the code for collapsible hypertrees on small cases and computes the bounds for their number.
[`exchange/check.py`](computations/exchange/check.py) enumerates small exchange graphs.
[`bases/check.py`](computations/bases/check.py) tests the inequalities of the paper on numbers of bases.
[`transition/check.py`](computations/transition/check.py) constructs integral witnesses and checks their pairings, rank differences and small counts.
[`groups/check.py`](computations/groups/check.py) checks triangular patterns, their integer matrices and a splitting for order three.
[`oneout-homology/check.py`](computations/oneout-homology/check.py) enumerates small graph sums and checks isolated pairs. The programs need Python with NumPy. The proofs do not use them.

## Proof status

AI systems developed, wrote and reviewed the proofs under Sinity's direction.
There has been no independent human review. The theorem on greedy triangle
complexes has a complete Lean 4 proof, and so has the connectivity of the exchange graph
for *d* = 2. The project [lean-rarity](lean-rarity/) proves that collapsible hypertrees are
exponentially rare for every fixed *d* ≥ 2, as Linial and Peled conjectured, and the lower bound in the
count of all hypertrees. The other main theorems have written proofs.
The directory [lean](lean/) also contains Lean proofs of finite statements used in
them: the finite upper bounds for the counts, the rank of the simplicial
boundary, the extension inequalities, the code for collapsible sets, the
reverse count for torsion and the certificate for the twenty squares. The [five-cube supplement](lean/FiveCubePacking.md) checks connectivity, packing and the finite rank bound under explicit load and size assumptions. Its
[README](lean/README.md) lists them. The other asymptotic statements, the local
limits, the exact decay rates and the collapse of cubical trees are not formalized.

## Building

Run `pdflatex` twice on any source with TeX Live 2025.

Code is under the [Apache License 2.0](LICENSE). The papers are under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
