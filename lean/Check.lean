/- SPDX-License-Identifier: Apache-2.0 -/
import Count
import Codes
import Torsion
import FiveCube
import Greedy
import Connected

/-! The main statements and their axioms. `check.sh` accepts only `propext`,
`Classical.choice` and `Quot.sound`. -/

#print axioms HallCount.count
#print axioms HallCount.simplex
#print axioms SignedSimplex.twice
#print axioms SignedSimplex.star_image
#print axioms SignedSimplex.rank
#print axioms SignedSimplex.tree_iff
#print axioms SignedSimplex.finite_bound
#print axioms ExtensionCount.selected
#print axioms Simplicial.extension
#print axioms Transitive.extension
#print axioms Collapse.fixed
#print axioms Collapse.count
#print axioms Collapse.simplex
#print axioms Planting.reverse_count
#print axioms FiveCube.incidence
#print axioms FiveCube.even
#print axioms FiveCube.independent
#print axioms Greedy.Triangles.triangle_reduction
#print axioms Greedy.Dense.dense
#print axioms Greedy.Triangles.upper
#print axioms Greedy.Triangles.maximal
#print axioms Exchange.Cert.sweep
#print axioms Exchange.Triangles.connected
#print axioms Exchange.Triangles.cone_hypertree
