# Planting five-cube configurations

[FiveCubePacking.lean](FiveCubePacking.lean) extends [the cubical tree paper](https://github.com/Sinity/hypertrees/blob/45c535f9256bcdbc728a5b0b4b3991f79f24f8bf/cubes.tex#L414). The source was developed by an AI agent under Sinity's direction. The formal result concerns the binary rank deficit of rational bases. The conversion to integral homology is on paper.

* `FiveCube.configuration` completes the configuration lemma at lines 418–427 for the released list. The spanning tree in `propagate` uses explicit common edges. The relation excludes loops, and its reflexive transitive closure connects every ordered pair. The rational independence proof lifts the released minor to all rows.
* `Packed.recover` reconstructs each copy from its component, assuming distinct copies have distinct sets of columns. `packing_count` applies the released `Planting.reverse_count` to unions of disjoint copies. The disjointness concerns used rows. The proof derives the size, parity, independence on selected rows, and the bound on columns that meet those rows.
* `many_packings` double counts extensions. With at most d conflicts per copy including itself and at least m + td copies, the number of t-packings times t! is at least mᵗ. `conflict_bound` supplies d = 40r when each row occurs in at most r copies.
* `Face.copy` embeds the signed columns in any five-face of the n-cube. `Face.identifiable` recovers the free coordinates from the union of directions and the fixed ones from the intersection of smallest vertices. `cube_tail` counts rational bases of the resulting **whole cube** matrix. Its rows include redundant zero rows for pairs whose direction already belongs to the base vertex.

Write s for the rational rank. For any finite family F of five-faces, suppose each row occurs in at most b squares and in at most r chosen patterns, and take natural numbers t and m with m positive. Under

    m + 40rt ≤ |F|,     2^(22t) choose(20tb,20t) t! ≤ m^t,

the number of rational bases B with s ≤ rank₂(B) + t, multiplied by 2ᵗ, is at most the number of rational bases. This is the finite counting form of the lower-tail estimate.

## Specializing by hand

For n ≥ 6 use all N = 2^(n−5) choose(n,5) five-faces, m = N/2, b = n−1 and r = choose(n−1,4). The other free direction determines a square through an edge. Four more directions determine a five-face through it. The fixed coordinates in either case agree with the edge outside the free coordinates. This proves both load bounds. For the paper's t = floor(N / (2²³ (en)²⁰)), the room bound follows from 40r ≤ 40n⁴ ≤ 2²²(en)²⁰. For t > 0, choose(20tb,20t) ≤ (eb)^(20t) and t! ≤ tᵗ give the budget because 2²²(eb)²⁰t ≤ m. At t = 0 the budget is equality and the conclusion is the subset bound. At n = 256 the denominator is below 2²²³ and N ≥ 2²⁵¹, so positive thresholds occur.

The face count, local loads, numerical specialization, the identification of the explicit twenty entries with the cyclic description, and the universal-coefficient argument at line 416 are outside the Lean claim. The five caps are the fourth entries of the five consecutive blocks. In each block the other entries have the three singleton bases in the prescribed triple and the other two coordinates in increasing order.

## Check

Use Lean 4.37.1 with mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The module and check-five-cube.sh sit beside the unchanged [FiveCube.lean, Columns.lean and Torsion.lean](https://github.com/Sinity/hypertrees/tree/45c535f9256bcdbc728a5b0b4b3991f79f24f8bf/lean). From this directory run `lake exe cache get` and `lake env bash check-five-cube.sh`. The script uses a fresh directory, prints source hashes and the main statements, and rejects unexpected transitive axioms.

No independent human review is claimed.
