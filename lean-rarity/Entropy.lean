/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Independent entries on a finite index set, as finite sums: mean values of products,
and counting by entropy. -/
noncomputable section
namespace Rarity.Low
open Finset Real
variable {E M : Type} [Fintype E] [DecidableEq E] [Fintype M]

/-- Weight of a vector with independent entries. -/
def joint (P : E → M → ℝ) (x : E → M) : ℝ := ∏ e, P e (x e)

variable {P : E → M → ℝ}

lemma joint_nonneg (h0 : ∀ e m, 0 ≤ P e m) (x : E → M) : 0 ≤ joint P x :=
  prod_nonneg fun e _ => h0 e _

lemma mean_prod (h1 : ∀ e, ∑ m, P e m = 1) (T : Finset E) (f : E → M → ℝ) :
    ∑ x, joint P x * ∏ e ∈ T, f e (x e) = ∏ e ∈ T, ∑ m, P e m * f e m := by
  have a : ∀ x : E → M, joint P x * ∏ e ∈ T, f e (x e) =
      ∏ e, P e (x e) * (if e ∈ T then f e (x e) else 1) := by
    intro x
    rw [prod_mul_distrib, prod_ite_mem, univ_inter]; rfl
  rw [sum_congr rfl fun x _ => a x]
  have h := (prod_univ_sum (fun _ : E => (univ : Finset M))
    (fun e m => P e m * (if e ∈ T then f e m else 1))).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]
  have b : ∀ e, ∑ m, P e m * (if e ∈ T then f e m else 1) =
      if e ∈ T then ∑ m, P e m * f e m else 1 := by
    intro e
    split
    · rfl
    · simp [h1 e]
  rw [prod_congr rfl fun e _ => b e, prod_ite_mem, univ_inter]

lemma joint_sum (h1 : ∀ e, ∑ m, P e m = 1) : ∑ x, joint P x = 1 := by
  simpa using mean_prod h1 ∅ fun _ _ => 0

lemma mean_one (h1 : ∀ e, ∑ m, P e m = 1) (e : E) (f : M → ℝ) :
    ∑ x, joint P x * f (x e) = ∑ m, P e m * f m := by
  simpa using mean_prod h1 {e} fun _ => f

/-- The entropy of independent entries is additive. -/
lemma entropy_sum (h1 : ∀ e, ∑ m, P e m = 1) :
    ∑ x, negMulLog (joint P x) = ∑ e, ∑ m, negMulLog (P e m) := by
  have a : ∀ x : E → M, negMulLog (joint P x) = ∑ e, joint P x * (-log (P e (x e))) := by
    intro x
    by_cases h : joint P x = 0
    · simp [h]
    · have : ∀ e ∈ univ, P e (x e) ≠ 0 := fun e he => (prod_ne_zero_iff.mp h) e he
      rw [negMulLog, ← mul_sum, sum_neg_distrib, ← log_prod this]
      unfold joint; ring
  rw [sum_congr rfl fun x _ => a x, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mean_one h1 e fun m => -log (P e m)]
  exact sum_congr rfl fun m _ => by rw [negMulLog]; ring

/-- Entropy inside a set. -/
lemma entropy_le {X : Type} (A : Finset X) (w : X → ℝ) (h0 : ∀ x ∈ A, 0 ≤ w x) :
    ∑ x ∈ A, negMulLog (w x) ≤ (∑ x ∈ A, w x) * log A.card + negMulLog (∑ x ∈ A, w x) := by
  set s := ∑ x ∈ A, w x with hs
  rcases (sum_nonneg h0).eq_or_lt with h | h
  · have z : ∀ x ∈ A, w x = 0 := (sum_eq_zero_iff_of_nonneg h0).mp h.symm
    rw [sum_eq_zero fun x hx => by rw [z x hx, negMulLog_zero]]
    rw [hs, ← h]; simp
  · have c0 : 0 < A.card := card_pos.mpr (by
      by_contra hh; rw [not_nonempty_iff_eq_empty] at hh; rw [hh] at h; simp at h)
    have c : (0 : ℝ) < A.card := by exact_mod_cast c0
    have one : ∀ x ∈ A, negMulLog (w x) ≤ w x * log A.card - w x * log s + s / A.card - w x := by
      intro x hx
      rcases (h0 x hx).eq_or_lt with hw | hw
      · rw [← hw]; simp; positivity
      · have := log_le_sub_one_of_pos (x := s / A.card / w x) (by positivity)
        rw [log_div (by positivity) hw.ne', log_div h.ne' c.ne'] at this
        have h2 := mul_le_mul_of_nonneg_left this hw.le
        have e : w x * (s / A.card / w x - 1) = s / A.card - w x := by field_simp
        rw [e] at h2
        rw [negMulLog]; linarith
    refine (sum_le_sum one).trans (le_of_eq ?_)
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_const,
      nsmul_eq_mul, ← hs, negMulLog]
    field_simp; ring

/-- A set of nearly full weight has at least about `exp (entropy)` elements. -/
theorem count_lower (h0 : ∀ e m, 0 ≤ P e m) (h1 : ∀ e, ∑ m, P e m = 1) (G : Finset (E → M))
    [DecidableEq (E → M)] (hG : G.Nonempty) {η : ℝ} (hη : ∑ x ∈ Gᶜ, joint P x ≤ η) :
    ∑ e, ∑ m, negMulLog (P e m) ≤
      log G.card + η * (Fintype.card E * log (Fintype.card M)) + 2 := by
  have j0 := joint_nonneg h0
  have tot := joint_sum h1
  rw [← entropy_sum h1, ← sum_add_sum_compl G]
  rw [← sum_add_sum_compl G] at tot
  have a := entropy_le G (joint P) fun x _ => j0 x
  have b := entropy_le Gᶜ (joint P) fun x _ => j0 x
  set s := ∑ x ∈ G, joint P x
  set t := ∑ x ∈ Gᶜ, joint P x
  have s0 : 0 ≤ s := sum_nonneg fun x _ => j0 x
  have t0 : 0 ≤ t := sum_nonneg fun x _ => j0 x
  have e1 : ∀ r : ℝ, 0 ≤ r → negMulLog r ≤ 1 := by
    intro r hr
    rcases hr.eq_or_lt with h | h
    · rw [← h]; simp
    · have := log_le_sub_one_of_pos (inv_pos.mpr h)
      rw [log_inv] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      rw [mul_sub, mul_inv_cancel₀ h.ne'] at h2
      rw [negMulLog]; linarith
  have g : 0 ≤ log (G.card : ℝ) := log_natCast_nonneg _
  have a2 : s * log G.card ≤ log G.card := mul_le_of_le_one_left g (by linarith)
  have cc : log ((Gᶜ.card : ℕ) : ℝ) ≤ Fintype.card E * log (Fintype.card M) := by
    rw [← log_pow]
    have h : Gᶜ.card ≤ Fintype.card M ^ Fintype.card E := by
      rw [← Fintype.card_fun]; exact card_le_univ _
    rcases Nat.eq_zero_or_pos Gᶜ.card with h2 | h2
    · rw [h2, Nat.cast_zero, log_zero]
      have := log_natCast_nonneg (Fintype.card M ^ Fintype.card E)
      exact_mod_cast this
    · refine log_le_log (by exact_mod_cast h2) (by exact_mod_cast h)
  have c0 : 0 ≤ log ((Gᶜ.card : ℕ) : ℝ) := log_natCast_nonneg _
  have b2 : t * log ((Gᶜ.card : ℕ) : ℝ) ≤ η * (Fintype.card E * log (Fintype.card M)) :=
    mul_le_mul hη cc c0 (t0.trans hη)
  linarith [e1 s s0, e1 t t0]

end Rarity.Low
