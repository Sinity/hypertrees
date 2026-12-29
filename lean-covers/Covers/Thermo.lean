/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Contract
import Covers.Cover
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Field

/-! From the mean size to `log Z`, and from `log Z` to the number of sets of a given size. -/
noncomputable section
namespace Covers
open Real Set Filter Topology
open scoped Classical

variable {E : Type} [Fintype E]

/-- Total weight of the family `P`. -/
def ZF (P : Finset E → Prop) (θ : ℝ) : ℝ := part θ Finset.univ P

/-- Sum of the sizes. -/
def MF (P : Finset E → Prop) (θ : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset E).powerset, if P S then (S.card : ℝ) * θ ^ S.card else 0

/-- Number of members of size `s`. -/
def NF (P : Finset E → Prop) (s : ℕ) : ℕ := (Finset.univ.filter fun S : Finset E => S.card = s ∧ P S).card

variable {P : Finset E → Prop} {θ : ℝ}

/-- The sum of the sizes, column by column. -/
lemma MF_eq : MF P θ = ∑ e : E, θ * part θ (Finset.univ.erase e) fun S => P (insert e S) := by
  have h : ∀ e : E, θ * part θ (Finset.univ.erase e) (fun S => P (insert e S)) =
      ∑ S ∈ (Finset.univ : Finset E).powerset, if e ∈ S then (if P S then θ ^ S.card else 0) else 0 := by
    intro e
    have h1 := Finset.sum_powerset_insert (Finset.notMem_erase e Finset.univ)
      (fun S => if e ∈ S then (if P S then θ ^ S.card else 0) else 0)
    rw [Finset.insert_erase (Finset.mem_univ e)] at h1
    rw [h1, Finset.sum_eq_zero, zero_add]
    · unfold part
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have he : e ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      simp only [Finset.mem_insert_self, ite_true, Finset.card_insert_of_notMem he]
      split <;> ring
    · intro S hS
      have he : e ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      simp [he]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  split <;> simp

lemma ZF_column (e : E) : ZF P θ = part θ (Finset.univ.erase e) P +
    θ * part θ (Finset.univ.erase e) fun S => P (insert e S) := by
  unfold ZF
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ e)]
  exact part_insert (Finset.notMem_erase e _)

/-- Bounds for the mean size from bounds for the odds of every column. -/
lemma mean_bounds {K₁ K₂ : ℝ} (hθ : 0 ≤ θ) (k1 : 0 ≤ K₁)
    (h : ∀ e : E, K₁ * part θ (Finset.univ.erase e) P ≤ part θ (Finset.univ.erase e) (fun S => P (insert e S)) ∧
      part θ (Finset.univ.erase e) (fun S => P (insert e S)) ≤ K₂ * part θ (Finset.univ.erase e) P)
    (k2 : 0 ≤ K₂) :
    Fintype.card E * θ * (K₁ * (1 - K₁ * θ)) * ZF P θ ≤ MF P θ ∧
      MF P θ ≤ Fintype.card E * θ * K₂ * ZF P θ := by
  rw [MF_eq]
  constructor
  · rw [show Fintype.card E * θ * (K₁ * (1 - K₁ * θ)) * ZF P θ =
      ∑ _e : E, θ * (K₁ * (1 - K₁ * θ)) * ZF P θ by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := (h e).1
    have h2 := ZF_column (P := P) (θ := θ) e
    have h3 : 0 ≤ part θ (Finset.univ.erase e) (fun S => P (insert e S)) := part_nonneg hθ
    have h4 : 0 ≤ part θ (Finset.univ.erase e) P := part_nonneg hθ
    set x := part θ (Finset.univ.erase e) (fun S => P (insert e S))
    set y := part θ (Finset.univ.erase e) P
    rw [h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hθ
    have h5 : 0 ≤ K₁ * θ := mul_nonneg k1 hθ
    have h6 : 0 ≤ x - K₁ * y := by linarith
    have h7 : 0 ≤ (K₁ * θ) ^ 2 * x := by positivity
    have h8 : x - K₁ * (1 - K₁ * θ) * (y + θ * x) =
      (x - K₁ * y) * (1 - K₁ * θ) + (K₁ * θ) ^ 2 * x := by ring
    by_cases h9 : K₁ * θ ≤ 1
    · nlinarith [mul_nonneg h6 (sub_nonneg.mpr h9)]
    · push Not at h9
      have h10 : K₁ * (1 - K₁ * θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k1 (by linarith)
      have h11 : 0 ≤ y + θ * x := by positivity
      nlinarith [mul_nonneg (neg_nonneg.mpr h10) h11]
  · rw [show Fintype.card E * θ * K₂ * ZF P θ = ∑ _e : E, θ * (K₂ * ZF P θ) by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring]
    refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ hθ
    refine (h e).2.trans (mul_le_mul_of_nonneg_left ?_ k2)
    rw [ZF_column e]
    have h3 : 0 ≤ part θ (Finset.univ.erase e) (fun S => P (insert e S)) := part_nonneg hθ
    have : 0 ≤ θ * part θ (Finset.univ.erase e) (fun S => P (insert e S)) := mul_nonneg hθ h3
    linarith

lemma ZF_pos (hθ : 0 < θ) (h : ∃ S, P S) : 0 < ZF P θ := by
  obtain ⟨S, hS⟩ := h
  refine Finset.sum_pos' (fun S _ => by split <;> positivity) ⟨S, by simp, ?_⟩
  simp only [hS, ite_true]; positivity

lemma hasDeriv_ZF (P : Finset E → Prop) (hθ : θ ≠ 0) : HasDerivAt (ZF P) (MF P θ / θ) θ := by
  unfold ZF part MF
  rw [Finset.sum_div]
  refine HasDerivAt.fun_sum fun S _ => ?_
  by_cases h : P S
  · simp only [h, ite_true]
    refine (hasDerivAt_pow S.card θ).congr_deriv ?_
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · simp [h0]
    · have : θ ^ S.card = θ ^ (S.card - 1) * θ := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
  · simp only [h, ite_false, zero_div]
    exact hasDerivAt_const _ _

variable {d b : ℕ} {σ : ℝ}

/-- A bound for `|dlam|`. -/
def slope (d : ℕ) (lo : ℝ) : ℝ := 1 / lo + 2 * d + 1

lemma dlam_abs (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) {lo p : ℝ} (hlo : 0 < lo) (h : lo ≤ p)
    (hp : p ≤ 1/16) : |dlam d σ p| ≤ slope d lo := by
  have h0 := hlo.trans_le h
  have hl := log_le_16 h0 hp
  have h1 : |1 / (p * log p)| ≤ 1 / lo := by
    rw [abs_div, abs_one, abs_mul, abs_of_pos h0, abs_of_neg (by linarith)]
    refine one_div_le_one_div_of_le hlo ?_
    nlinarith
  have h2 : |(d:ℝ) / (1 - p)| ≤ 2 * d := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have h3 : |σ * d * p ^ (d-1) / (1 - σ * p ^ d)| ≤ 1 := by
    have := pow_part hs1 h0 (by linarith) (show d ≠ 0 by omega)
    rw [abs_of_nonneg (by positivity)]
    linarith [sig_term hd hs0 hs1 h0 hp]
  unfold dlam slope
  calc _ ≤ |1 / (p * log p) - d / (1 - p)| + |σ * d * p ^ (d-1) / (1 - σ * p ^ d)| := abs_add_le _ _
    _ ≤ (|1 / (p * log p)| + |(d:ℝ) / (1 - p)|) + |σ * d * p ^ (d-1) / (1 - σ * p ^ d)| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

/-- `log Z` follows from the mean size by integration from the left end of the range. -/
theorem integrate (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) (hb : 0 < b) (hP : ∃ S, P S) {lo hi δ δ' D : ℝ}
    (hlo : 0 < lo) (hhi : hi ≤ 1/16) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (mean : ∀ p ∈ Icc lo hi, |MF P (lam d σ p / b) - D * mu d σ p * ZF P (lam d σ p / b)| ≤
      δ * D * ZF P (lam d σ p / b))
    (start : |log (ZF P (lam d σ lo / b)) - D * psi d σ lo| ≤ δ' * D) :
    ∀ p ∈ Icc lo hi, |log (ZF P (lam d σ p / b)) - D * psi d σ p| ≤ (δ' + δ * slope d lo) * D := by
  intro p hp
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have sl : 0 ≤ slope d lo := by unfold slope; positivity
  set f : ℝ → ℝ := fun p => log (ZF P (lam d σ p / b)) - D * psi d σ p with hf
  have facts : ∀ x ∈ Icc lo hi, 0 < x ∧ x < 1 ∧ x ≤ 1/16 := fun x hx =>
    ⟨hlo.trans_le hx.1, by linarith [hx.2], hx.2.trans hhi⟩
  have zpos : ∀ x ∈ Icc lo hi, 0 < ZF P (lam d σ x / b) ∧ 0 < lam d σ x / b := fun x hx => by
    obtain ⟨a1, a2, a3⟩ := facts x hx
    have := lam_pos (σ := σ) (show d ≠ 0 by omega) hs1 a1 a2
    exact ⟨ZF_pos (by positivity) hP, by positivity⟩
  have der : ∀ x ∈ Icc lo hi, HasDerivAt f
      ((MF P (lam d σ x / b) / ZF P (lam d σ x / b) - D * mu d σ x) * dlam d σ x) x := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := facts x hx
    obtain ⟨z1, z2⟩ := zpos x hx
    have lp := lam_pos (σ := σ) (show d ≠ 0 by omega) hs1 a1 a2
    have h1 := (hasDeriv_ZF P z2.ne').comp x ((hasDeriv_lam (by omega) hs1 a1 a2).div_const (b:ℝ))
    refine ((h1.log z1.ne').sub ((hasDeriv_psi (by omega) hs1 a1 a2).const_mul D)).congr_deriv ?_
    simp only [Function.comp]
    field_simp
  have bound : ∀ x ∈ Icc lo hi,
      ‖(MF P (lam d σ x / b) / ZF P (lam d σ x / b) - D * mu d σ x) * dlam d σ x‖ ≤ δ * D * slope d lo := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := facts x hx
    obtain ⟨z1, z2⟩ := zpos x hx
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    refine mul_le_mul ?_ (dlam_abs hd hs0 hs1 hlo hx.1 a3) (abs_nonneg _) (by positivity)
    have h1 := mean x hx
    have h2 : MF P (lam d σ x / b) / ZF P (lam d σ x / b) - D * mu d σ x =
      (MF P (lam d σ x / b) - D * mu d σ x * ZF P (lam d σ x / b)) / ZF P (lam d σ x / b) := by
      field_simp
    rw [h2, abs_div, abs_of_pos z1, div_le_iff₀ z1]
    exact h1
  have hlom : lo ∈ Icc lo hi := ⟨le_rfl, hp.1.trans hp.2⟩
  have key := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (der x hx).hasDerivWithinAt) bound hlom hp
  have h3 : |f p| ≤ |f lo| + |f p - f lo| := by
    have := abs_add_le (f lo) (f p - f lo)
    rwa [add_sub_cancel] at this
  have h4 : ‖p - lo‖ ≤ 1 := by
    rw [norm_eq_abs, abs_of_nonneg (by linarith [hp.1])]; linarith [hp.2]
  have h5 : |f p - f lo| ≤ δ * D * slope d lo := by
    refine key.trans (mul_le_of_le_one_right (by positivity) h4)
  calc |f p| ≤ δ' * D + δ * D * slope d lo := h3.trans (add_le_add start h5)
    _ = _ := by ring

end Covers
