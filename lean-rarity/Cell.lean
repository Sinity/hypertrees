/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field

/-! The loss of one cell. The `i`th smallest entry gets the exponent
`(2 i - 1) / (N (1 + S i))`. All sums are compared by telescoping. -/
noncomputable section
namespace Rarity.Two
open Real Set

def Psi (y : ℝ) : ℝ := -log (1 - y) - y

/-- Mean value inequality in the only form needed. -/
lemma mono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  refine (monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact h0 x (interior_subset hx)

lemma Psi_deriv {y : ℝ} (h : y < 1) : HasDerivAt Psi (y / (1 - y)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have hne : (1 - y) ≠ 0 := by linarith
  have := ((h1.log hne).neg).sub (hasDerivAt_id y)
  refine this.congr_deriv ?_
  field_simp; ring

lemma Psi_zero : Psi 0 = 0 := by simp [Psi]

lemma Psi_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y < 1) : Psi x ≤ Psi y :=
  mono_of_deriv hxy (fun z hz => Psi_deriv (lt_of_le_of_lt hz.2 h1)) fun z hz =>
    div_nonneg (h0.trans hz.1) (by linarith [hz.2])

lemma Psi_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : 0 ≤ Psi y := by
  simpa [Psi_zero] using Psi_mono le_rfl h0 h1

lemma Psi_scale {a y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h0 : 0 ≤ y) (h1 : y < 1) :
    Psi (a * y) ≤ a ^ 2 * Psi y := by
  have h := mono_of_deriv (f := fun z => a ^ 2 * Psi z - Psi (a * z))
    (f' := fun z => a ^ 2 * (z / (1 - z)) - a * z / (1 - a * z) * a) h0
    (fun z hz => by
      have z1 : z < 1 := lt_of_le_of_lt hz.2 h1
      have az : a * z < 1 := by nlinarith [hz.1]
      have h2 : HasDerivAt (fun z : ℝ => a * z) a z := by
        simpa using (hasDerivAt_id z).const_mul a
      exact ((Psi_deriv z1).const_mul _).sub (HasDerivAt.comp z (Psi_deriv az) h2))
    (fun z hz => by
      have z1 : 0 < 1 - z := by linarith [hz.2]
      have az : 1 - z ≤ 1 - a * z := by nlinarith [hz.1]
      have h3 : z / (1 - a * z) ≤ z / (1 - z) := by gcongr; exact hz.1
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg a)
      have e : a * z / (1 - a * z) * a = a ^ 2 * (z / (1 - a * z)) := by ring
      rw [e]; linarith)
  simp only [mul_zero, Psi_zero, sub_zero] at h
  linarith

/-- Antiderivative of `-log (1 - u / a) / u ^ 2`. -/
def F (a u : ℝ) : ℝ := log (1 - u / a) / u + (log u - log (a - u)) / a

lemma F_deriv {a u : ℝ} (h0 : 0 < u) (h1 : u < a) :
    HasDerivAt (F a) (1 / (a * u) + Psi (u / a) / u ^ 2) u := by
  have a0 : 0 < a := h0.trans h1
  have hs : 0 < 1 - u / a := by rw [sub_pos, div_lt_one a0]; exact h1
  have d1 : HasDerivAt (fun u : ℝ => 1 - u / a) (-(1 / a)) u := by
    simpa using ((hasDerivAt_id u).div_const a).const_sub 1
  have d2 : HasDerivAt (fun u : ℝ => a - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub a
  have au : a - u ≠ 0 := by linarith
  have := ((d1.log hs.ne').div (hasDerivAt_id u) h0.ne').add
    (((hasDerivAt_log h0.ne').sub (d2.log au)).div_const a)
  refine this.congr_deriv ?_
  have e : 1 - u / a = (a - u) / a := by field_simp
  simp only [id, Psi]
  generalize hl : log (1 - u / a) = l
  rw [e]
  field_simp
  ring

lemma F_mono {a x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) (h1 : y < a) : F a x ≤ F a y :=
  mono_of_deriv hxy (fun z hz => F_deriv (h0.trans_le hz.1) (hz.2.trans_lt h1)) fun z hz => by
    have z0 := h0.trans_le hz.1
    have a0 : 0 < a := z0.trans (hz.2.trans_lt h1)
    have := Psi_nonneg (y := z / a) (by positivity) ((div_lt_one a0).mpr (hz.2.trans_lt h1))
    positivity

lemma F_step {a x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) (h1 : y < a) :
    (log y - log x) / a + (y - x) * (Psi (x / a) / x ^ 2) ≤ F a y - F a x := by
  have a0 : 0 < a := (h0.trans_le hxy).trans h1
  have h := mono_of_deriv (f := fun z => F a z - log z / a - z * (Psi (x / a) / x ^ 2))
    (f' := fun z => 1 / (a * z) + Psi (z / a) / z ^ 2 - z⁻¹ / a - 1 * (Psi (x / a) / x ^ 2)) hxy
    (fun z hz => ((F_deriv (h0.trans_le hz.1) (hz.2.trans_lt h1)).sub
      ((hasDerivAt_log (h0.trans_le hz.1).ne').div_const a)).sub ((hasDerivAt_id z).mul_const _))
    (fun z hz => by
      have z0 := h0.trans_le hz.1
      have hs := Psi_scale (a := x / z) (y := z / a) (by positivity) ((div_le_one z0).mpr hz.1)
        (by positivity) ((div_lt_one a0).mpr (hz.2.trans_lt h1))
      have e : x / z * (z / a) = x / a := by field_simp
      rw [e] at hs
      have : Psi (x / a) / x ^ 2 ≤ Psi (z / a) / z ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ _ := hs
          _ = _ := by field_simp
      have e2 : 1 / (a * z) = z⁻¹ / a := by field_simp
      rw [e2]; linarith)
  rw [sub_div]
  linarith

lemma F_one {S : ℝ} (h : 0 < S) : F (1 + S) 1 = log (S / (1 + S)) - log S / (1 + S) := by
  have e : 1 - 1 / (1 + S) = S / (1 + S) := by field_simp; ring
  unfold F
  rw [e, log_one, show 1 + S - 1 = S by ring]
  ring

/-- Weighted arithmetic-geometric mean inequality in the form that produces `3 - 4 log 2`. -/
lemma F_start {a u : ℝ} (h0 : 0 < u) (h1 : u < a) :
    -F a u ≤ -(log u / a) + log (1 + u) / u := by
  have a0 : 0 < a := h0.trans h1
  have hs : 0 < 1 - u / a := by rw [sub_pos, div_lt_one a0]; exact h1
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show a ∈ Ioi (0:ℝ) from a0)
    (show (1 - u / a)⁻¹ ∈ Ioi (0:ℝ) from inv_pos.mpr hs) (by positivity : 0 ≤ u / a) hs.le (by ring)
  simp only [smul_eq_mul] at h
  rw [div_mul_cancel₀ _ a0.ne', mul_inv_cancel₀ hs.ne', log_inv, add_comm u 1] at h
  have e : log (a - u) = log a + log (1 - u / a) := by
    rw [← log_mul a0.ne' hs.ne']; congr 1; field_simp
  unfold F
  rw [e]
  generalize log (1 - u / a) = l at h ⊢
  have h2 := div_le_div_of_nonneg_right h h0.le
  have e2 : (u / a * log a + (1 - u / a) * -l) / u = log a / a - l / u + l / a := by
    field_simp; ring
  rw [e2] at h2
  have e3 : (log u - (log a + l)) / a = log u / a - log a / a - l / a := by ring
  rw [e3]
  linarith

/-- The column of one entry `i` in the Jensen bound. -/
lemma column {a N : ℝ} (ha : 1 < a) (hN : 0 < N) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hn : (n : ℝ) ≤ N) :
    ∑ j ∈ Finset.Ico i n, -log (1 - (j : ℝ) / N / a) / (j : ℝ) ^ 2 ≤
      (F a 1 - F a (i / N) + 1 / (a * i)) / N := by
  have a0 : 0 < a := by linarith
  have h : ∀ j ∈ Finset.Ico i n, -log (1 - (j : ℝ) / N / a) / (j : ℝ) ^ 2 ≤
      (F a ((j + 1 : ℕ) / N) - 1 / (a * (j + 1 : ℕ))) / N - (F a (j / N) - 1 / (a * j)) / N := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have jn : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    have hx : (0 : ℝ) < j / N := by positivity
    have hy : ((j + 1 : ℕ) : ℝ) / N < a := ((div_le_one hN).mpr (jn.trans hn)).trans_lt ha
    have hxy : (j : ℝ) / N ≤ (j + 1 : ℕ) / N := by gcongr; omega
    have s := F_step hx hxy hy
    have l1 : 1 / ((j : ℝ) + 1) ≤ log ((j + 1 : ℕ) / N) - log (j / N) := by
      rw [← log_div (by positivity) hx.ne']
      have := one_sub_inv_le_log_of_pos (x := ((j + 1 : ℕ) : ℝ) / N / (j / N)) (by positivity)
      refine le_trans (le_of_eq ?_) this
      push_cast; field_simp; ring
    have l2 := div_le_div_of_nonneg_right l1 a0.le
    rw [← sub_div, le_div_iff₀ hN]
    have e : -log (1 - (j : ℝ) / N / a) / (j : ℝ) ^ 2 * N = 1 / (a * j) +
        ((j + 1 : ℕ) / N - j / N) * (Psi (j / N / a) / (j / N) ^ 2) := by
      unfold Psi
      generalize log (1 - (j : ℝ) / N / a) = l
      push_cast; field_simp; ring
    have e2 : 1 / (a * ((j + 1 : ℕ) : ℝ)) = 1 / ((j : ℝ) + 1) / a := by push_cast; field_simp
    rw [e, e2]
    linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_Ico_sub (fun j : ℕ => (F a (j / N) - 1 / (a * j)) / N) hin, ← sub_div]
  have i0 : (0 : ℝ) < i := by exact_mod_cast hi
  have n0 : (0 : ℝ) < n := i0.trans_le (by exact_mod_cast hin)
  have := F_mono (a := a) (x := n / N) (y := 1) (by positivity) ((div_le_one hN).mpr hn) ha
  have p : 0 < 1 / (a * n) := by positivity
  gcongr
  linarith

lemma odd_sum (n : ℕ) : ∑ i ∈ Finset.range n, (2 * ((i + 1 : ℕ) : ℝ) - 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The exponent of the `i`th smallest entry. -/
def wei (N : ℝ) (S : ℕ → ℝ) (i : ℕ) : ℝ := (2 * i - 1) / N / (1 + S i)

variable {N ρ : ℝ} {S : ℕ → ℝ}

lemma wei_nonneg (hN : 0 < N) (hρ : 0 < ρ) (hS : ∀ i, ρ ≤ S i) (i : ℕ) :
    0 ≤ wei N S (i + 1) := by
  have := hS (i + 1)
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold wei
  refine div_nonneg (div_nonneg ?_ hN.le) (by linarith)
  push_cast; linarith

lemma wei_sum (hN : 0 < N) (hρ : 0 < ρ) (hS : ∀ i, ρ ≤ S i) {j : ℕ} (h0 : 0 < j) (hj : (j : ℝ) ≤ N) :
    ∑ r ∈ Finset.range j, wei N S (r + 1) < j := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast h0
  calc _ ≤ ∑ r ∈ Finset.range j, (2 * ((r + 1 : ℕ) : ℝ) - 1) * (1 / N / (1 + ρ)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 : (0 : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
        have h2 := hS (r+1)
        unfold wei
        calc _ = (2 * ((r + 1 : ℕ) : ℝ) - 1) * (1 / N / (1 + S (r+1))) := by ring
          _ ≤ _ := by gcongr
    _ = (j : ℝ) * (j / N * (1 / (1 + ρ))) := by rw [← Finset.sum_mul, odd_sum]; ring
    _ < j * 1 := by
        refine mul_lt_mul_of_pos_left ?_ j0
        have h1 : (j : ℝ) / N ≤ 1 := (div_le_one hN).mpr hj
        have h2 : 1 / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        calc _ ≤ 1 * (1 / (1 + ρ)) := by gcongr
          _ < 1 := by linarith
    _ = j := mul_one _

/-- Jensen's inequality for one partial sum. -/
lemma jensen (hN : 0 < N) (hρ : 0 < ρ) (hS : ∀ i, ρ ≤ S i) {j : ℕ} (h0 : 0 < j) (hj : (j : ℝ) ≤ N) :
    -log (1 - (∑ r ∈ Finset.range j, wei N S (r + 1)) / j) ≤
      ∑ r ∈ Finset.range j, (2 * ((r + 1 : ℕ) : ℝ) - 1) *
        (-log (1 - (j : ℝ) / N / (1 + S (r + 1))) / (j : ℝ) ^ 2) := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast h0
  have one : ∑ r ∈ Finset.range j, (2 * ((r + 1 : ℕ) : ℝ) - 1) / (j : ℝ) ^ 2 = 1 := by
    rw [← Finset.sum_div, odd_sum, div_self (by positivity)]
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.range j)
    (w := fun r => (2 * ((r + 1 : ℕ) : ℝ) - 1) / (j : ℝ) ^ 2)
    (p := fun r => 1 - (j : ℝ) / N / (1 + S (r + 1)))
    (fun r _ => div_nonneg (by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]) (by positivity))
    one (fun r _ => by
      have h2 := hS (r+1)
      have : (j : ℝ) / N / (1 + S (r + 1)) < 1 := by
        rw [div_lt_one (by linarith)]
        have := (div_le_one hN).mpr hj
        linarith
      simpa using this)
  simp only [smul_eq_mul] at h
  have e : ∑ r ∈ Finset.range j, (2 * ((r + 1 : ℕ) : ℝ) - 1) / (j : ℝ) ^ 2 *
      (1 - (j : ℝ) / N / (1 + S (r + 1))) = 1 - (∑ r ∈ Finset.range j, wei N S (r + 1)) / j := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [one, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold wei; field_simp
  rw [e] at h
  have e2 : ∑ r ∈ Finset.range j, (2 * ((r + 1 : ℕ) : ℝ) - 1) *
        (-log (1 - (j : ℝ) / N / (1 + S (r + 1))) / (j : ℝ) ^ 2) =
      -∑ r ∈ Finset.range j, (2 * ((r + 1 : ℕ) : ℝ) - 1) / (j : ℝ) ^ 2 *
        log (1 - (j : ℝ) / N / (1 + S (r + 1))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [e2]
  exact neg_le_neg h

/-- The value of one entry after summation over all later partial sums. -/
def value (N : ℝ) (S : ℕ → ℝ) (i : ℕ) : ℝ :=
  (2 * i - 1) / N * log (S i / (1 + S i)) -
    wei N S i * (log (S i) + log ((2 * i - 1) / (2 * N))) + 2 * log (1 + i / N)

theorem cell_bound (hN : 0 < N) (hρ : 0 < ρ) (hS : ∀ i, ρ ≤ S i) {n : ℕ} (hn : (n : ℝ) ≤ N) :
    ∑ j ∈ Finset.range n, -log (1 - (∑ r ∈ Finset.range (j + 1), wei N S (r + 1)) / (j + 1 : ℕ)) ≤
      ∑ i ∈ Finset.range n, value N S (i + 1) + (2 + log ((1 + ρ) / ρ)) := by
  have lρ : 0 ≤ log ((1 + ρ) / ρ) := log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · simp; linarith
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  let t : ℕ → ℕ → ℝ := fun i j => (2 * ((i + 1 : ℕ) : ℝ) - 1) *
        (-log (1 - (j : ℝ) / N / (1 + S (i + 1))) / (j : ℝ) ^ 2)
  have odd : ∀ i : ℕ, (0 : ℝ) < 2 * ((i + 1 : ℕ) : ℝ) - 1 := fun i => by
    push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have h1 : ∑ j ∈ Finset.range n,
      -log (1 - (∑ r ∈ Finset.range (j + 1), wei N S (r + 1)) / (j + 1 : ℕ)) ≤
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (j + 1), t i (j + 1) :=
    Finset.sum_le_sum fun j hj => jensen hN hρ hS (Nat.succ_pos j)
      (le_trans (by exact_mod_cast Finset.mem_range.mp hj) hn)
  have h2 : ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (j + 1), t i (j + 1) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico i n, t i (j + 1) := by
    refine Finset.sum_comm' fun j i => ?_
    simp only [Finset.mem_range, Finset.mem_Ico]; omega
  have h3 : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.Ico i n, t i (j + 1) ≤
      value N S (i + 1) + 2 / N + (2 * ((i + 1 : ℕ) : ℝ) - 1) * (log ((1 + ρ) / ρ) / (n : ℝ) ^ 2) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hSi := hS (i + 1)
    set s := S (i + 1) with hs
    have s0 : 0 < s := hρ.trans_le hSi
    have a1 : 1 < 1 + s := by linarith
    have o := odd i
    have i0 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have inN : ((i + 1 : ℕ) : ℝ) ≤ N := le_trans (by exact_mod_cast hi') hn
    have e : ∑ j ∈ Finset.Ico i n, t i (j + 1) = ∑ j ∈ Finset.Ico (i + 1) (n + 1), t i j := by
      rw [Finset.sum_Ico_add' (fun j => t i j) i n 1]
    rw [e, Finset.sum_Ico_succ_top (by omega)]
    have last : t i n ≤ (2 * ((i + 1 : ℕ) : ℝ) - 1) * (log ((1 + ρ) / ρ) / (n : ℝ) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ o.le
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← log_inv]
      have q : (n : ℝ) / N / (1 + s) ≤ 1 / (1 + ρ) := by
        have := (div_le_one hN).mpr hn
        gcongr
      have q2 : 1 - 1 / (1 + ρ) = ρ / (1 + ρ) := by field_simp; ring
      have q3 : 0 < ρ / (1 + ρ) := by positivity
      refine log_le_log (inv_pos.mpr (by linarith)) ?_
      rw [(inv_div ρ (1 + ρ)).symm]
      exact inv_anti₀ q3 (by linarith)
    have col := column a1 hN (Nat.succ_pos i) (by omega : i + 1 ≤ n) hn
    have body : ∑ j ∈ Finset.Ico (i + 1) n, t i j ≤ value N S (i + 1) + 2 / N := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left col o.le).trans ?_
      have hu : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) / N := by positivity
      have st := F_start hu (((div_le_one hN).mpr inN).trans_lt a1)
      have up : F (1 + s) 1 - F (1 + s) (((i + 1 : ℕ) : ℝ) / N) + 1 / ((1 + s) * ((i + 1 : ℕ) : ℝ)) ≤
          log (s / (1 + s)) - log s / (1 + s) +
          (-(log (((i + 1 : ℕ) : ℝ) / N) / (1 + s)) + log (1 + ((i + 1 : ℕ) : ℝ) / N) / (((i + 1 : ℕ) : ℝ) / N)) +
            1 / ((1 + s) * ((i + 1 : ℕ) : ℝ)) := by
        rw [F_one s0]; linarith
      have A := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right up hN.le) o.le
      refine A.trans ?_
      have lz : log ((2 * ((i + 1 : ℕ) : ℝ) - 1) / (2 * N)) ≤ log (((i + 1 : ℕ) : ℝ) / N) := by
        refine log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ (by positivity) hN]
        nlinarith
      have w0 : 0 ≤ (2 * ((i + 1 : ℕ) : ℝ) - 1) / N / (1 + s) := by positivity
      have B := mul_le_mul_of_nonneg_left lz w0
      have ll : 0 ≤ log (1 + ((i + 1 : ℕ) : ℝ) / N) := log_nonneg (by linarith)
      have c1 : (2 * ((i + 1 : ℕ) : ℝ) - 1) *
          (log (1 + ((i + 1 : ℕ) : ℝ) / N) / (((i + 1 : ℕ) : ℝ) / N) / N) ≤
          2 * log (1 + ((i + 1 : ℕ) : ℝ) / N) := by
        have : (2 * ((i + 1 : ℕ) : ℝ) - 1) *
          (log (1 + ((i + 1 : ℕ) : ℝ) / N) / (((i + 1 : ℕ) : ℝ) / N) / N) =
          (2 - 1 / ((i + 1 : ℕ) : ℝ)) * log (1 + ((i + 1 : ℕ) : ℝ) / N) := by field_simp
        rw [this]
        have : 0 < 1 / ((i + 1 : ℕ) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) ll
      have c2 : (2 * ((i + 1 : ℕ) : ℝ) - 1) * (1 / ((1 + s) * ((i + 1 : ℕ) : ℝ)) / N) ≤ 2 / N := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hN.le
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith
      unfold value wei
      rw [← hs]
      generalize log (1 + ((i + 1 : ℕ) : ℝ) / N) / (((i + 1 : ℕ) : ℝ) / N) = q1 at *
      generalize 1 / ((1 + s) * ((i + 1 : ℕ) : ℝ)) = q2 at *
      have ex : (2 * ((i + 1 : ℕ) : ℝ) - 1) * ((log (s / (1 + s)) - log s / (1 + s) +
          (-(log (((i + 1 : ℕ) : ℝ) / N) / (1 + s)) + q1) + q2) / N) =
          (2 * ((i + 1 : ℕ) : ℝ) - 1) / N * log (s / (1 + s)) -
          (2 * ((i + 1 : ℕ) : ℝ) - 1) / N / (1 + s) * log s -
          (2 * ((i + 1 : ℕ) : ℝ) - 1) / N / (1 + s) * log (((i + 1 : ℕ) : ℝ) / N) +
          (2 * ((i + 1 : ℕ) : ℝ) - 1) * (q1 / N) + (2 * ((i + 1 : ℕ) : ℝ) - 1) * (q2 / N) := by ring
      rw [ex]
      linarith
    linarith
  refine h1.trans (h2.le.trans ((Finset.sum_le_sum h3).trans ?_))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, odd_sum]
  have c1 : ∑ _i ∈ Finset.range n, 2 / N ≤ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hN]
    linarith
  have c2 : (n : ℝ) ^ 2 * (log ((1 + ρ) / ρ) / (n : ℝ) ^ 2) = log ((1 + ρ) / ρ) := by
    field_simp
  rw [c2]; linarith

/-- Riemann sum of `log (1 + u)`. -/
lemma log_sum (hN : 0 < N) {n : ℕ} (hn : (n : ℝ) ≤ N) :
    ∑ i ∈ Finset.range n, 2 * log (1 + ((i + 1 : ℕ) : ℝ) / N) ≤ N * (4 * log 2 - 2) + 2 * log 2 := by
  let L : ℝ → ℝ := fun x => (1 + x) * log (1 + x) - x
  have dL : ∀ x : ℝ, 0 ≤ x → HasDerivAt L (log (1 + x)) x := by
    intro x hx
    have a1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    refine ((a1.mul (a1.log (by linarith))).sub (hasDerivAt_id x)).congr_deriv ?_
    have : 1 + x ≠ 0 := by linarith
    field_simp; ring
  have mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (y - x) * log (1 + x) ≤ L y - L x := by
    intro x y hx hxy
    have := mono_of_deriv (f := fun z => L z - z * log (1 + x))
      (f' := fun z => log (1 + z) - 1 * log (1 + x)) hxy
      (fun z hz => (dL z (hx.trans hz.1)).sub ((hasDerivAt_id z).mul_const _))
      (fun z hz => by
        have := log_le_log (by linarith : 0 < 1 + x) (by linarith [hz.1] : 1 + x ≤ 1 + z)
        linarith)
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · have := log_two_gt_d9
    simp only [Finset.range_zero, Finset.sum_empty]
    have : 0 ≤ N * (4 * log 2 - 2) := mul_nonneg hN.le (by linarith)
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' n0
  rw [Finset.sum_range_succ]
  have last : log (1 + ((m + 1 : ℕ) : ℝ) / N) ≤ log 2 :=
    log_le_log (by positivity) (by linarith [(div_le_one hN).mpr hn])
  have h : ∀ i ∈ Finset.range m, 2 * log (1 + ((i + 1 : ℕ) : ℝ) / N) ≤
      2 * N * L (((i + 1 : ℕ) + 1 : ℕ) / N) - 2 * N * L ((i + 1 : ℕ) / N) := by
    intro i _
    have := mono (((i + 1 : ℕ) : ℝ) / N) (((i + 1 : ℕ) + 1 : ℕ) / N) (by positivity) (by gcongr; omega)
    have e : (((i + 1 : ℕ) + 1 : ℕ) : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = 1 / N := by push_cast; ring
    rw [e] at this
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * N)
    calc _ = 2 * N * (1 / N * log (1 + ((i + 1 : ℕ) : ℝ) / N)) := by field_simp
      _ ≤ _ := h2.trans_eq (by ring)
  have s := Finset.sum_le_sum h
  rw [Finset.sum_range_sub (fun i : ℕ => 2 * N * L ((i + 1 : ℕ) / N))] at s
  have L0 : 0 ≤ L ((0 + 1 : ℕ) / N) := by
    have := mono 0 ((0 + 1 : ℕ) / N) le_rfl (by positivity)
    simpa [L] using this
  have L1 : L ((m + 1 : ℕ) / N) ≤ 2 * log 2 - 1 := by
    have hx := (div_le_one hN).mpr hn
    have h1 := mono (((m + 1 : ℕ) : ℝ) / N) 1 (by positivity) hx
    have h2 : 0 ≤ (1 - ((m + 1 : ℕ) : ℝ) / N) * log (1 + ((m + 1 : ℕ) : ℝ) / N) :=
      mul_nonneg (by linarith) (log_nonneg (by linarith [(by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ) / N)]))
    have h3 : L 1 = 2 * log 2 - 1 := by simp only [L]; norm_num
    linarith
  have h4 := mul_le_mul_of_nonneg_left L1 (by positivity : 0 ≤ 2 * N)
  have h5 := mul_nonneg (by positivity : 0 ≤ 2 * N) L0
  linarith

end Rarity.Two
