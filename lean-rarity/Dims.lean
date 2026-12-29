/- SPDX-License-Identifier: Apache-2.0 -/
import Product
import Low
import Upper

/-! Lower bound for the number of collapsible hypertrees in every dimension `d ≥ 2`, from
`d = 2` and the product inequality. -/
noncomputable section
namespace Rarity.Low
open Finset Real Filter Topology

/-- `log C ≥ s (log n - J - o(1))`. -/
def LowerRate (d : ℕ) (J : ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  (slots n d : ℝ) * (log n - J - ε) ≤ log ((collapsibleTrees n d).card : ℝ)

lemma slots_tendsto {d : ℕ} (hd : 1 ≤ d) : Tendsto (fun n : ℕ => (slots n d : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp ?_
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sub_atTop_nat d)
  filter_upwards [eventually_ge_atTop (d+1)] with n hn
  unfold slots
  -- a `d`-subset is determined up to at least `n - d` choices
  have h : ∀ k d : ℕ, 1 ≤ d → k + 1 ≤ (k + d).choose d := by
    intro k d hd
    rw [← Nat.choose_symm_add]
    induction d, hd using Nat.le_induction with
    | base => rw [Nat.choose_succ_self_right]
    | succ d _ ih => exact ih.trans (Nat.choose_le_choose _ (by omega))
  have := h (n - 1 - d) d hd
  rw [Nat.sub_add_cancel (by omega)] at this
  omega

/-- One dimension more costs at most `1 / (d+1)`. -/
theorem rate_step {d : ℕ} {J : ℝ} (h : LowerRate d J) : LowerRate (d+1) (J + 1 / ((d : ℝ) + 1)) := by
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((h (ε / 2) (by linarith)).and (eventually_ge_atTop 1))
  have m1 : 1 ≤ m := (hm m le_rfl).2
  set K := J + 1 / ((d : ℝ) + 1) + ε / 2 with hK
  set L : ℕ → ℝ := fun n => log ((collapsibleTrees n (d+1)).card : ℝ) with hL
  set g : ℕ → ℝ := fun n => (slots n (d+1) : ℝ) * (log n - K) with hg
  have step : ∀ n, m ≤ n → g (n+1) - g n ≤ L (n+1) - L n := by
    intro n hn
    obtain ⟨h1, n1⟩ := hm n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have c1 : (0 : ℝ) < (collapsibleTrees n (d+1)).card := by exact_mod_cast collapsible_pos n1 _
    have c2 : (0 : ℝ) < (collapsibleTrees n d).card := by exact_mod_cast collapsible_pos n1 _
    have pr0 : ((collapsibleTrees n (d+1)).card : ℝ) * (collapsibleTrees n d).card ≤
        (collapsibleTrees (n+1) (d+1)).card := by exact_mod_cast product n1 d
    have pr := log_le_log (mul_pos c1 c2) pr0
    rw [log_mul c1.ne' c2.ne'] at pr
    have pascal : (slots (n+1) (d+1) : ℝ) = slots n d + slots n (d+1) := by
      unfold slots
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact_mod_cast Nat.choose_succ_succ k d
    have absorb : (slots (n+1) (d+1) : ℝ) * (1 / n) = slots n d * (1 / ((d : ℝ) + 1)) := by
      have : n * slots n d = slots (n+1) (d+1) * (d+1) := by
        unfold slots
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        exact Nat.add_one_mul_choose_eq k d
      have h2 : (n : ℝ) * slots n d = slots (n+1) (d+1) * (d+1) := by exact_mod_cast this
      field_simp; linarith
    have lg : log ((n + 1 : ℕ) : ℝ) ≤ log n + 1 / n := by
      have := log_le_sub_one_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
      rw [log_div (by positivity) n0.ne'] at this
      have e : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by push_cast; field_simp; ring
      linarith
    have s0 : (0 : ℝ) ≤ slots (n+1) (d+1) := Nat.cast_nonneg _
    have l2 := mul_le_mul_of_nonneg_left lg s0
    have e1 : g (n+1) - g n = slots (n+1) (d+1) * log ((n + 1 : ℕ) : ℝ) -
        slots n (d+1) * log n - slots n d * K := by
      simp only [hg]; rw [pascal]; ring
    have e2 : (slots (n+1) (d+1) : ℝ) * (log n + 1 / n) =
        slots n d * log n + slots n (d+1) * log n + slots n d * (1 / ((d : ℝ) + 1)) := by
      rw [mul_add, absorb, pascal]; ring
    have e3 : (slots n d : ℝ) * K = slots n d * J + slots n d * (1 / ((d : ℝ) + 1)) +
        slots n d * (ε / 2) := by rw [hK]; ring
    have e4 : (slots n d : ℝ) * (log n - J - ε / 2) = slots n d * log n - slots n d * J -
        slots n d * (ε / 2) := by ring
    simp only [hL]
    linarith
  have low : ∀ n, m ≤ n → g n - g m ≤ L n - L m := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => linarith [step n hn]
  filter_upwards [eventually_ge_atTop m, ((slots_tendsto (d := d+1) (by omega)).const_mul_atTop
    (show 0 < ε / 2 by linarith)).eventually_ge_atTop (g m - L m)] with n h1 h2
  have h3 := low n h1
  have e : (slots n (d+1) : ℝ) * (log n - (J + 1 / ((d : ℝ) + 1)) - ε) =
      g n - ε / 2 * slots n (d+1) := by simp only [hg, hK]; ring
  rw [e]
  linarith

/-- Upper bound for the entropy cost of collapsibility: `rate2 + 1/3 + ⋯ + 1/d`. -/
def rate (d : ℕ) : ℝ := rate2 + ∑ j ∈ Ico 3 (d+1), (1 : ℝ) / j

/-- **Lower bound for the number of collapsible hypertrees in every dimension.** -/
theorem collapsible_lower {d : ℕ} (hd : 2 ≤ d) : LowerRate d (rate d) := by
  induction d, hd using Nat.le_induction with
  | base => intro ε hε; simpa [rate] using collapsible_lower_two hε
  | succ d hd ih =>
    have e : rate (d+1) = rate d + 1 / ((d : ℝ) + 1) := by
      unfold rate; rw [sum_Ico_succ_top (by omega)]; push_cast; ring
    rw [e]; exact rate_step ih

/-- Lower bound for the proportion of collapsible hypertrees. -/
theorem collapsible_ratio_lower {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-((slots n d : ℝ) * (rate d - treeCost d + ε))) * treeCount n d ≤
      ((collapsibleTrees n d).card : ℝ) := by
  classical
  filter_upwards [collapsible_lower hd (ε / 2) (half_pos hε), treeUpper hd (half_pos hε),
    eventually_ge_atTop 1] with n h1 h2 hn
  have C0 : (0 : ℝ) < (collapsibleTrees n d).card := by exact_mod_cast collapsible_pos hn d
  have T0 : (0 : ℝ) < treeCount n d := by
    exact_mod_cast (collapsible_pos hn d).trans_le (Finset.card_filter_le _ _)
  rw [← exp_log T0, ← exp_add, ← le_log_iff_exp_le C0]
  refine le_trans ?_ h1
  linarith

/-- The proportion is at least `exp (-c n^d)`. -/
theorem collapsible_ratio_lower_power {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, exp (-(c * (n : ℝ) ^ d)) * treeCount n d ≤
      ((collapsibleTrees n d).card : ℝ) := by
  refine ⟨|rate d - treeCost d| + 1, by positivity, ?_⟩
  filter_upwards [collapsible_ratio_lower hd one_pos] with n h
  refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ?_)) (Nat.cast_nonneg _)) h
  have s1 : (slots n d : ℝ) ≤ (n : ℝ) ^ d := by
    have : slots n d ≤ n ^ d := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) d)
    exact_mod_cast this
  calc (slots n d : ℝ) * (rate d - treeCost d + 1) ≤ slots n d * (|rate d - treeCost d| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (rate d - treeCost d)]) (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) ^ d * (|rate d - treeCost d| + 1) := mul_le_mul_of_nonneg_right s1 (by positivity)
    _ = _ := mul_comm _ _

end Rarity.Low
