/- SPDX-License-Identifier: Apache-2.0 -/
import Cone
import Joined
import Ratio
#print axioms Rarity.optimizer
#print axioms Rarity.loomis
#print axioms Rarity.regular
#print axioms Rarity.codes_bound
#print axioms Rarity.numerator
#print axioms Rarity.gamma_gt
#print axioms Rarity.collapsible_upper
#print axioms Rarity.ratio
#print axioms Rarity.rarity
#print axioms Rarity.rarity_power
#print axioms Rarity.collapsible_pos
#print axioms Dense.treeLower
#print axioms Rarity.linial_peled
#print axioms Rarity.linial_peled_power

#print axioms Rarity.box_sum
#print axioms Rarity.Two.cell_bound
#print axioms Rarity.Two.budget_bound
#print axioms Rarity.Two.codes_count
#print axioms Rarity.Two.regular_all
#print axioms Rarity.Two.collapsible_upper_two
#print axioms Rarity.saving_two
#print axioms Rarity.gamma_two_lt
#print axioms Rarity.linial_peled_two
#print axioms Rarity.linial_peled_two_explicit

#print axioms Rarity.Low.template
#print axioms Rarity.Low.total_cost
#print axioms Rarity.Low.rate2_lt
#print axioms Rarity.Low.collapsible_lower_two
#print axioms Rarity.Low.collapsible_lower_two_explicit
#print axioms Rarity.treeUpper
#print axioms Rarity.treeCost_two_gt
#print axioms Rarity.collapsible_ratio_two_lower
#print axioms Rarity.collapsible_two_sided
#print axioms Rarity.collapsible_count_two

#print axioms Rarity.Low.product
#print axioms Rarity.Low.rate_step
#print axioms Rarity.Low.collapsible_lower
#print axioms Rarity.Low.collapsible_ratio_lower
#print axioms Rarity.collapsible_exponent

#print axioms Rarity.Rate.quasi
#print axioms Rarity.Rate.converse
#print axioms Rarity.Rate.eventual
#print axioms Rarity.Rate.direct
#print axioms Rarity.Rate.achieve
#print axioms Rarity.Rate.rate_two_sided
#print axioms Rarity.Rate.rate_theorem
#print axioms Rarity.Rate.rateConst_spec
#print axioms Rarity.Rate.rateConst_templates
#print axioms Rarity.Rate.rateConst_bounds
#print axioms Rarity.Rate.rateConst_two
#print axioms Rarity.Rate.tree_rate
#print axioms Rarity.Rate.ratio_rate
#print axioms Rarity.Rate.ratio_pos

/-! The final theorem with the hypertree definition written out. `Rarity.Collapses` is the
inductive elementary collapse of `Final.lean`; `column` and `cycles` are in `Boundary.lean`. -/
open Filter in
open scoped Classical in
example (d : ℕ) (hd : 2 ≤ d) : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ((Finset.univ.filter fun S : Finset (HallCount.Faces (Fin n) (d+1)) =>
        (LinearIndependent ℚ (fun e : S => SignedSimplex.column ℚ d e.val) ∧
          Submodule.span ℚ (Set.range fun e : S => SignedSimplex.column ℚ d e.val) =
            SignedSimplex.cycles ℚ d) ∧
        Rarity.Collapses d (S.map (Function.Embedding.subtype _))).card : ℝ) ≤
      Real.exp (-(c * (n : ℝ) ^ d)) *
        ((Finset.univ.filter fun S : Finset (HallCount.Faces (Fin n) (d+1)) =>
          LinearIndependent ℚ (fun e : S => SignedSimplex.column ℚ d e.val) ∧
          Submodule.span ℚ (Set.range fun e : S => SignedSimplex.column ℚ d e.val) =
            SignedSimplex.cycles ℚ d).card : ℝ) := by
  obtain ⟨c, hc, h⟩ := Rarity.linial_peled_power hd
  refine ⟨c, hc, h.mono fun n hn => ?_⟩
  unfold Rarity.collapsibleTrees Rarity.treeCount SignedSimplex.trees at hn
  rw [Finset.filter_filter] at hn
  unfold SignedSimplex.IsTree at hn
  convert hn

/-! The rate theorem with the hypertree definition written out. -/
open Filter Topology in
open scoped Classical in
example (d : ℕ) (hd : 2 ≤ d) : ∃ J : ℝ, Tendsto (fun n : ℕ => Real.log n -
    Real.log ((Finset.univ.filter fun S : Finset (HallCount.Faces (Fin n) (d+1)) =>
        (LinearIndependent ℚ (fun e : S => SignedSimplex.column ℚ d e.val) ∧
          Submodule.span ℚ (Set.range fun e : S => SignedSimplex.column ℚ d e.val) =
            SignedSimplex.cycles ℚ d) ∧
        Rarity.Collapses d (S.map (Function.Embedding.subtype _))).card : ℝ) /
      ((n - 1).choose d : ℝ)) atTop (𝓝 J) := by
  refine ⟨Rarity.Rate.rateConst d, (Rarity.Rate.rateConst_spec hd).congr fun n => ?_⟩
  unfold Rarity.collapsibleTrees SignedSimplex.trees Rarity.slots
  rw [Finset.filter_filter]
  unfold SignedSimplex.IsTree
  congr
