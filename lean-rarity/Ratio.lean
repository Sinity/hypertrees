/- SPDX-License-Identifier: Apache-2.0 -/
import Joined
import Rate

/-! The rate of the proportion of collapsible hypertrees among all rational hypertrees. -/
noncomputable section
namespace Rarity.Rate
open Real Filter Topology Rarity.Low
open scoped Classical

/-- The number of all rational hypertrees has the rate `treeCost d`. -/
theorem tree_rate {d : ℕ} (hd : 2 ≤ d) : Tendsto (fun n : ℕ =>
    log n - log (treeCount n d : ℝ) / slots n d) atTop (𝓝 (treeCost d)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [treeUpper hd (half_pos hε), Dense.treeLower d hd (ε / 2) (half_pos hε),
    (slots_tendsto (d := d) (by omega)).eventually_gt_atTop 0] with n h1 h2 h3
  rw [Real.dist_eq, abs_lt]
  have a := (div_le_iff₀ h3).mpr (h1.trans (le_of_eq (mul_comm _ _)))
  have b := (le_div_iff₀ h3).mpr ((le_of_eq (mul_comm _ _)).trans h2)
  constructor <;> linarith

/-- **The probability that a uniform rational hypertree is collapsible** is
`exp (-s (rateConst d - treeCost d + o(1)))` with `s = C(n-1, d)`. -/
theorem ratio_rate {d : ℕ} (hd : 2 ≤ d) : Tendsto (fun n : ℕ =>
    -log (((collapsibleTrees n d).card : ℝ) / treeCount n d) / slots n d) atTop
      (𝓝 (rateConst d - treeCost d)) := by
  refine ((rateConst_spec hd).sub (tree_rate hd)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have C0 : (0 : ℝ) < (collapsibleTrees n d).card := by exact_mod_cast collapsible_pos hn d
  have T0 : (0 : ℝ) < treeCount n d := by
    exact_mod_cast (collapsible_pos hn d).trans_le (Finset.card_filter_le _ _)
  rw [log_div C0.ne' T0.ne']; ring

/-- The exponent is positive. -/
theorem ratio_pos {d : ℕ} (hd : 2 ≤ d) : 0 < rateConst d - treeCost d := by
  linarith [(rateConst_bounds hd).1, gamma_pos d]

/-- `3 - 4 log 2 ≤ J_2 < 0.2712`. -/
theorem rateConst_two : 3 - 4 * log 2 ≤ rateConst 2 ∧ rateConst 2 < 2712 / 10000 := by
  refine ⟨le_rateConst le_rfl fun ε hε => Two.collapsible_upper_two hε, ?_⟩
  have := (rateConst_bounds (d := 2) le_rfl).2
  have e : rate 2 = rate2 := by simp [rate]
  rw [e] at this
  exact this.trans_lt rate2_lt

end Rarity.Rate
