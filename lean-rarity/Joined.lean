/- SPDX-License-Identifier: Apache-2.0 -/
import Final
import Two
import Low
import Upper
import Dims
import Dense.Main

/-! Linial–Peled rarity without hypotheses. The denominator is `Dense.treeLower`
from the treecount work, the numerator is `collapsible_upper`. -/
namespace Rarity
open Filter
open scoped Classical

/-- Among labelled rational hypertrees of dimension `d ≥ 2` the collapsible ones have
proportion at most `exp (-(gamma d - ε) C(n-1, d))` for all large `n`. -/
theorem linial_peled {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((collapsibleTrees n d).card : ℝ) ≤
      Real.exp (-((slots n d : ℝ) * (gamma d - ε))) * treeCount n d :=
  rarity hd (Dense.treeLower d hd) hε

/-- The same with `n ^ d` in the exponent. -/
theorem linial_peled_power {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ((collapsibleTrees n d).card : ℝ) ≤
      Real.exp (-(c * (n : ℝ) ^ d)) * treeCount n d :=
  rarity_power hd (Dense.treeLower d hd)

/-! ### Dimension two with the constant `3 - 4 log 2` -/

lemma treeCost_two : treeCost 2 ≤ Real.log 2 - 1 / 2 := by
  obtain ⟨l, l0, -, -, sup, K, -⟩ := optimizer (a := 3) le_rfl
  have e : treeCost 2 = obj 3 l := by
    unfold treeCost
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, sup]
  rw [e, obj, K]
  have p : 0 < 1 + (3 - 1) * (l / 3) := by positivity
  have h := Real.log_le_sub_one_of_pos (x := (1 + (3 - 1) * (l / 3)) / 2) (by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at h
  linarith

/-- The saving in dimension two is larger than `1/30`. -/
theorem saving_two : 1 / 30 < 3 - 4 * Real.log 2 - treeCost 2 := by
  linarith [treeCost_two, Real.log_two_lt_d9]

/-- It exceeds the constant of the general theorem. -/
theorem gamma_two_lt : gamma 2 < 1 / 30 := by
  have h : Real.log 3 ≤ Real.log 2 + 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (x := (3 : ℝ) / 2) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at this
    linarith
  unfold gamma
  norm_num
  linarith [Real.log_two_lt_d9]

theorem linial_peled_two {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((collapsibleTrees n 2).card : ℝ) ≤
      Real.exp (-((slots n 2 : ℝ) * (3 - 4 * Real.log 2 - treeCost 2 - ε))) * treeCount n 2 := by
  filter_upwards [Two.collapsible_upper_two (half_pos hε),
    Dense.treeLower 2 le_rfl (ε / 2) (half_pos hε)] with n h1 h2
  rcases Nat.eq_zero_or_pos (treeCount n 2) with h | h
  · have : (collapsibleTrees n 2).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans h.le)
    rw [this, h]; simp
  · have T0 : (0 : ℝ) < treeCount n 2 := by exact_mod_cast h
    calc _ ≤ _ := h1
      _ = Real.exp (-((slots n 2 : ℝ) * (3 - 4 * Real.log 2 - treeCost 2 - ε))) *
          Real.exp ((slots n 2 : ℝ) * (Real.log n - treeCost 2 - ε / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← Real.exp_log T0]
          exact Real.exp_le_exp.mpr h2

/-- Explicit form: a uniform two-dimensional rational hypertree is collapsible with
probability at most `exp (-C(n-1,2) / 30)` for all large `n`. -/
theorem linial_peled_two_explicit :
    ∀ᶠ n : ℕ in atTop, ((collapsibleTrees n 2).card : ℝ) ≤
      Real.exp (-((slots n 2 : ℝ) / 30)) * treeCount n 2 := by
  filter_upwards [linial_peled_two (sub_pos.mpr saving_two)] with n h
  refine h.trans (le_of_eq ?_)
  congr 3; ring

/-! ### Lower bound for the ratio in dimension two -/

/-- Collapsible 2-hypertrees are not rarer than `exp (-s (rate2 - I_3 + ε))`. -/
theorem collapsible_ratio_two_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-((slots n 2 : ℝ) * (Low.rate2 - treeCost 2 + ε))) *
      treeCount n 2 ≤ ((collapsibleTrees n 2).card : ℝ) := by
  filter_upwards [Low.collapsible_lower_two (half_pos hε), treeUpper le_rfl (half_pos hε),
    eventually_ge_atTop 1] with n h1 h2 hn
  have C0 : (0 : ℝ) < (collapsibleTrees n 2).card := by exact_mod_cast collapsible_pos hn 2
  have T0 : (0 : ℝ) < treeCount n 2 := by
    exact_mod_cast (collapsible_pos hn 2).trans_le (Finset.card_filter_le _ _)
  rw [← Real.exp_log T0, ← Real.exp_add, ← Real.le_log_iff_exp_le C0]
  refine le_trans ?_ h1
  linarith

/-- Two-sided explicit form: for all large `n` a uniform two-dimensional rational hypertree is
collapsible with probability between `exp (-s/10)` and `exp (-s/30)`, `s = C(n-1,2)`. -/
theorem collapsible_two_sided :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-((slots n 2 : ℝ) / 10)) * treeCount n 2 ≤ ((collapsibleTrees n 2).card : ℝ) ∧
      ((collapsibleTrees n 2).card : ℝ) ≤ Real.exp (-((slots n 2 : ℝ) / 30)) * treeCount n 2 := by
  have g : 0 < 1 / 10 - (Low.rate2 - treeCost 2) := by linarith [Low.rate2_lt, treeCost_two_gt]
  filter_upwards [linial_peled_two_explicit, collapsible_ratio_two_lower g] with n h1 h2
  refine ⟨le_trans (le_of_eq ?_) h2, h1⟩
  congr 3; ring

/-- Counting form: `C ^ (1/s) / n` lies between `exp (-0.2712)` and `exp (-0.2274)`. -/
theorem collapsible_count_two :
    ∀ᶠ n : ℕ in atTop,
      Real.exp ((slots n 2 : ℝ) * (Real.log n - 2712 / 10000)) ≤ ((collapsibleTrees n 2).card : ℝ) ∧
      ((collapsibleTrees n 2).card : ℝ) ≤ Real.exp ((slots n 2 : ℝ) * (Real.log n - 2274 / 10000)) := by
  have g : 0 < 3 - 4 * Real.log 2 - 2274 / 10000 := by linarith [Real.log_two_lt_d9]
  filter_upwards [Low.collapsible_lower_two_explicit, Two.collapsible_upper_two g] with n h1 h2
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  congr 2; ring

/-! ### Every dimension -/

/-- **The order of the exponent is `n ^ d` in every fixed dimension.** For all large `n` the
probability that a uniform rational hypertree is collapsible lies between `exp (-c₁ n^d)`
and `exp (-c₂ n^d)`. -/
theorem collapsible_exponent {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c₁ * (n : ℝ) ^ d)) * treeCount n d ≤ ((collapsibleTrees n d).card : ℝ) ∧
      ((collapsibleTrees n d).card : ℝ) ≤ Real.exp (-(c₂ * (n : ℝ) ^ d)) * treeCount n d := by
  obtain ⟨c₁, h1, a⟩ := Low.collapsible_ratio_lower_power hd
  obtain ⟨c₂, h2, b⟩ := linial_peled_power hd
  exact ⟨c₁, h1, c₂, h2, a.and b⟩

end Rarity
