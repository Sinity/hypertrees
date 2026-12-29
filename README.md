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
| [Uniform hypertrees and simplicial forests](uniform-hypertrees.pdf) ([source](uniform-hypertrees.tex)) | How many hypertrees are there, and how many forests with a given number of faces? What does a uniform one look like near a typical face? [Linial and Peled](https://arxiv.org/abs/1801.02423) asked for the count and Mészáros, in [Problem 6.1](https://arxiv.org/pdf/2101.11504v3#page=26), for the local limit. | The exponential constant of the count for every fixed *d* ≥ 2, and an explicit two-type branching tree as the local limit. From the threshold of [Linial and Peled](https://arxiv.org/abs/1410.1281) on, a uniform forest contains a core of positive density that cannot be collapsed. The count and the limit also hold for trees made of faces of the *n*-cube. |
| [Collapsible hypertrees](collapsible-hypertrees.pdf) ([source](collapsible-hypertrees.tex)) | How many hypertrees can be collapsed? Can one get from each of them to every other by exchanging one face at a time? How many triangles does the greedy process acquire? These are questions of [Linial and Peled](https://arxiv.org/abs/1801.02423). | The number has an exponential growth rate, and a uniform hypertree is collapsible with exponentially small probability. In dimension two there are between (0.762*n*)^(*n*²/2) and (0.797*n*)^(*n*²/2) collapsible hypertrees, up to factors exp(o(*n*²)). There all exchanges are possible, and every order of the triangles gives (1 − o(1))*n*²/2 of them. From dimension three on, some orders lose a positive proportion. Also an exact sampler, and results for faces of the *n*-cube. |
| [Torsion and finite coefficients in sparse random complexes](sparse-homology.pdf) ([source](sparse-homology.tex)) | Is integral homology torsion-free away from the critical density, as [Łuczak and Peled](https://arxiv.org/abs/1607.06985) conjectured? Which finite groups occur? | Below the critical density it is torsion-free with high probability, even for every subcomplex with the full lower skeleton. Above it a **Z**/2 summand occurs with probability bounded away from zero in dimension two and with high probability in higher dimensions, and every fixed finite abelian group occurs in high enough dimension. Also bounds for ranks over all fields at once, and the order of the binary Betti number of 1-out complexes. [Xu](https://doi.org/10.5281/zenodo.25005834) proved positive probability of 2-torsion in dimension two for *c* ≥ 58/5. |
| [Covers and connected covers](covers.pdf) ([source](covers.tex)) | Take as many random triangles as a hypertree has, and suppose that no edge is isolated. Is there a substantial chance to get a hypertree, as Kalai [asked in 2008](https://gilkalai.wordpress.com/2008/07/06/from-helly-to-cayley-iv-probability-questions/)? | No, for every *d* ≥ 2 the probability is exponentially small with an explicit constant, even if we also require that the complex is connected through its (*d*−1)-faces. The paper counts covers and connected covers in general regular linear hypergraphs. |
| [Torsion of uniform hypertrees and permanents of 1-out complexes](hypertree-torsion.pdf) ([source](hypertree-torsion.tex)) | Every face of dimension *d* − 1 chooses a *d*-face that contains it. In how many ways can the chosen faces be matched back? Can the typical number be bounded in terms of the local limit, as [Linial and Peled](https://arxiv.org/abs/1801.02423v1) asked? How large is the finite homology group of a uniform hypertree? [Mészáros](https://arxiv.org/abs/2506.14694) answered this for the torsion-weighted measure. | The local limit determines the number on the exponential scale, in every dimension *d* ≥ 2. The same constant gives the size of the group under the weighted measure. Under the uniform measure the group is smaller by an exponential factor, and the paper finds the exact upper edge of its size on the exponential scale. The typical size stays open. |
| [The binary homology of determinantal hypertrees](binary.pdf) ([source](binary.tex)) | For the torsion-weighted measure on two-dimensional hypertrees, homology modulo 2 [does not follow](https://arxiv.org/abs/2404.02308) the Cohen–Lenstra law. What is the limit of its dimension? | A Poisson number of small cocycles, with mean 0.000545… in closed form, plus the corank of a random binary matrix whose shape depends on that number. A law for the whole 2-primary part was announced before in a [preprint](https://doi.org/10.5281/zenodo.25147874) which is no longer available, and we claim no priority for the law. |
| [Entropy bounds for the number of bases](bases.pdf) ([source](bases.tex)) | How many hypertrees are there when the dimension grows with *n*? How many patterns of entries determine a generic low-rank matrix up to finitely many completions? | In both cases the logarithm of the number is that of the trivial upper bound, with a polynomially small relative error for proportional dimension or rank. Also a bound for all matroids from the expected rank of a random set. |

## Earlier papers

Twelve papers are now part of others. Their files stay in place.

| Paper | Now part of |
| --- | --- |
| [The local limit of uniform rational hypertrees](local-limit.pdf) ([source](local-limit.tex)) | [Uniform hypertrees and simplicial forests](uniform-hypertrees.pdf) |
| [Uniform simplicial forests beyond the homology threshold](forests.pdf) ([source](forests.tex)) | [Uniform hypertrees and simplicial forests](uniform-hypertrees.pdf) |
| [Counting labelled rational hypertrees and the exponential cost of collapsibility](hypertrees.pdf) ([source](hypertrees.tex)) | [Uniform hypertrees and simplicial forests](uniform-hypertrees.pdf) and [Collapsible hypertrees](collapsible-hypertrees.pdf) |
| [Uniform cubical trees and the probability of collapse](cubes.pdf) ([source](cubes.tex)) | [Uniform hypertrees and simplicial forests](uniform-hypertrees.pdf) and [Collapsible hypertrees](collapsible-hypertrees.pdf) |
| [The number of collapsible hypertrees](collapsible.pdf) ([source](collapsible.tex)) | [Collapsible hypertrees](collapsible-hypertrees.pdf) |
| [Exchange and exact sampling for collapsible hypertrees](exchange.pdf) ([source](exchange.tex)) | [Collapsible hypertrees](collapsible-hypertrees.pdf) |
| [Greedy collapsible complexes](greedy.pdf) ([source](greedy.tex)) | [Collapsible hypertrees](collapsible-hypertrees.pdf) |
| [Torsion in sparse random complexes on both sides of the transition](transition.pdf) ([source](transition.tex)) | [Torsion and finite coefficients](sparse-homology.pdf) |
| [Finite abelian groups in the homology of sparse random complexes](groups.pdf) ([source](groups.tex)) | [Torsion and finite coefficients](sparse-homology.pdf) |
| [Cocycles of random 1-out complexes](cocycles.pdf) ([source](cocycles.tex)) | [Torsion and finite coefficients](sparse-homology.pdf) |
| [The torsion of uniform hypertrees](torsion.pdf) ([source](torsion.tex)) | [Torsion of uniform hypertrees and permanents](hypertree-torsion.pdf) |
| [The permanent of a random 1-out complex](one-out.pdf) ([source](one-out.tex)) | [Torsion of uniform hypertrees and permanents](hypertree-torsion.pdf) |

## An example

In dimension two, the proportion of edges lying in exactly one triangle of a
uniform hypertree tends to 0.1608…. Under the torsion-weighted measure
it tends to 1/e² = 0.1353….
[`hypertree_sample.py`](computations/uniform-hypertrees/hypertree_sample.py)
samples uniform hypertrees by a basis-exchange chain for comparison
(`python3 hypertree_sample.py 20 150 20 1`). It also reports the size of the core, which tends to
0.7163… of all edges.

## Programs

The programs need Python 3.10 or later with NumPy. The proofs do not use them.

| Paper | Programs in [`computations`](computations/) |
| --- | --- |
| Uniform hypertrees and simplicial forests | [`uniform-hypertrees`](computations/uniform-hypertrees/): two samplers, the formulas of the paper in numbers, and small cubes and multipartite complexes |
| Collapsible hypertrees | [`collapsible-hypertrees`](computations/collapsible-hypertrees/): the code on small cases and the bounds for the constant, small exchange graphs, extremal greedy families, and the twenty squares used for torsion |
| Torsion and finite coefficients | [`sparse-homology`](computations/sparse-homology/): integral witnesses, triangular patterns and their cokernels, short bands, and small graph sums |
| Torsion of uniform hypertrees and permanents | [`hypertree-torsion`](computations/hypertree-torsion/): checks of the identities on small cases, and numerical estimates of the two constants |
| Covers, bases, binary homology | [`covers`](computations/covers/), [`bases`](computations/bases/), [`binary`](computations/binary/) |

The other folders belong to the earlier papers.

## Proof status

AI systems developed, wrote and reviewed the proofs under Sinity's direction.
There has been no independent human review. All results of the papers *Torsion and finite
coefficients in sparse random complexes* and *Torsion of uniform hypertrees and permanents of 1-out complexes* have written proofs only. In *Collapsible hypertrees* and *Uniform hypertrees and
simplicial forests* the last section lists which parts are in Lean. The theorem on greedy triangle
complexes has a complete Lean 4 proof, and so has the theorem on the exchange graph
(connectivity, distances, bounds for the diameter, the large component). The project
[lean-rarity](lean-rarity/) proves the growth rates of labelled rational
hypertrees and of the collapsible ones for every fixed *d* ≥ 2. It also
proves the exact logarithmic rate of the probability of collapse and
its strict exponential decay. The proof uses finite templates. The
comparison with the variational definition in the paper is written.
The directory [lean](lean/) also contains Lean proofs of finite statements used in
them: the finite upper bounds for the counts, the rank of the simplicial
boundary, the extension inequalities, the code for collapsible sets, the
reverse count for torsion and the certificate for the twenty squares. The [five-cube supplement](lean/FiveCubePacking.md) checks connectivity, packing and the finite rank bound under explicit load and size assumptions. Its
[README](lean/README.md) lists them. The local limits, the general forest
enumeration and the collapse probabilities for cubical trees remain outside this formalization.

## Building

Run `pdflatex` three times on any source with TeX Live 2025.

Code is under the [Apache License 2.0](LICENSE). The papers are under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
