/- SPDX-License-Identifier: Apache-2.0 -/
import Bound
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The limit `n → ∞` of the numerator bound at fixed dimension `d = p + 1`. -/
noncomputable section
namespace Rarity
open Finset Collapse Filter
open scoped Classical Nat Topology
variable {p : ℕ}

/-- `(n - k)^{r} ≥ (1 - ε) n^{r}` eventually. -/
lemma shift_pow (k r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * (n : ℝ) ^ r ≤ ((n : ℝ) - k) ^ r := by
  have h : Tendsto (fun n : ℕ => (1 - (k : ℝ) / n) ^ r) atTop (𝓝 ((1 - 0) ^ r)) :=
    (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))).pow r
  rw [sub_zero, one_pow] at h
  filter_upwards [h.eventually (lt_mem_nhds (by linarith : 1 - ε < 1)), eventually_gt_atTop 0]
    with n hn h0
  have n0 : (0 : ℝ) < n := by exact_mod_cast h0
  have e : ((n : ℝ) - k) ^ r = (1 - (k : ℝ) / n) ^ r * (n : ℝ) ^ r := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e]
  gcongr

/-- `C(n, r) r! ≥ (n + 1 - r)^r`, in real form. -/
lemma choose_lower {n r : ℕ} (h : r ≤ n + 1) :
    ((n : ℝ) + 1 - r) ^ r ≤ (r ! : ℝ) * (n.choose r : ℝ) := by
  have h1 := Nat.pow_sub_le_descFactorial n r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : (((n + 1 - r : ℕ) : ℝ)) ^ r ≤ (r ! : ℝ) * (n.choose r : ℝ) := by exact_mod_cast h1
  rwa [Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at h2

lemma choose_upper (n r : ℕ) : (r ! : ℝ) * (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
  have := Nat.descFactorial_le_pow n r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at this
  exact_mod_cast this

/-- Lower order terms are negligible against the number of facets. -/
lemma negligible (p : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) ^ p * Real.log n) ≤ ε * (slots n (p+1) : ℝ) := by
  have f0 : (0 : ℝ) < ((p+1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hlog : ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ ε / (2 * (p+1)!) * n := by
    have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
      (c := ε / (2 * (p+1)!) / (C + 1)) (by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with n hn h1
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    simp only [Function.comp_apply, id, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg n1),
      abs_of_nonneg (by linarith : (0:ℝ) ≤ n)] at hn
    have hn' : (C + 1) * Real.log n ≤ ε / (2 * (p+1)!) * n := by
      calc _ ≤ (C + 1) * (ε / (2 * (p+1)!) / (C + 1) * n) := by gcongr
        _ = _ := by field_simp
    linarith [Real.log_nonneg n1]
  filter_upwards [hlog, shift_pow (p+1) (p+1) (by norm_num : (0:ℝ) < 1/2),
    eventually_ge_atTop (p+1)] with n h1 h2 h3
  have h4 := choose_lower (n := n - 1) (r := p + 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at h4
  have h5 := h2.trans h4
  have h6 : (n : ℝ) ^ (p+1) ≤ 2 * (p+1)! * (slots n (p+1) : ℝ) := by
    unfold slots; linarith
  calc C * ((n : ℝ) ^ p * Real.log n) = (n : ℝ) ^ p * (C * Real.log n) := by ring
    _ ≤ (n : ℝ) ^ p * (ε / (2 * (p+1)!) * n) := by gcongr
    _ = ε / (2 * (p+1)!) * (n : ℝ) ^ (p+1) := by ring
    _ ≤ ε / (2 * (p+1)!) * (2 * (p+1)! * (slots n (p+1) : ℝ)) := by gcongr
    _ = _ := by field_simp

/-- The crossing level dominates the facets which meet the roots. -/
lemma level (p : ℕ) {T η : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (T - η) * (n : ℝ) ^ (p+2) ≤ ((p+2)! : ℝ) *
      (T * (n.choose (p+2) : ℝ) - ((n-1).choose p : ℝ) * ((n - (p+1) : ℕ) : ℝ)) := by
  have f0 : (0 : ℝ) < ((p+2)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have small : ∀ᶠ n : ℕ in atTop, ((p+2)! : ℝ) ≤ η / 2 * n := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (((p+2)! : ℝ) / (η / 2))
    filter_upwards [this] with n hn
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  filter_upwards [small, shift_pow (p+1) (p+2) (half_pos hη), eventually_ge_atTop (p+2)]
    with n h1 h2 h3
  have h4 := choose_lower (n := n) (r := p + 2) (by omega)
  have e : ((n : ℝ) + 1 - ((p + 2 : ℕ) : ℝ)) = (n : ℝ) - ((p + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e] at h4
  have h5 := h2.trans h4
  have h6 : ((n-1).choose p : ℝ) ≤ (n : ℝ) ^ p := by
    exact_mod_cast (Nat.choose_le_pow (n-1) p).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) p)
  have h7 : ((n - (p+1) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have h8 : ((n-1).choose p : ℝ) * ((n - (p+1) : ℕ) : ℝ) ≤ (n : ℝ) ^ p * n := by gcongr
  have h9 : ((p+2)! : ℝ) * ((n : ℝ) ^ p * n) ≤ η / 2 * n * ((n : ℝ) ^ p * n) := by gcongr
  have h10 : T * ((1 - η / 2) * (n : ℝ) ^ (p+2)) ≤
      T * (((p+2)! : ℝ) * (n.choose (p+2) : ℝ)) := by gcongr
  have h11 : T * (η / 2 * (n : ℝ) ^ (p+2)) ≤ 1 * (η / 2 * (n : ℝ) ^ (p+2)) := by gcongr
  have h12 := mul_le_mul_of_nonneg_left h8 f0.le
  have e2 : η / 2 * n * ((n : ℝ) ^ p * n) = η / 2 * (n : ℝ) ^ (p+2) := by ring
  rw [e2] at h9
  nlinarith

end Rarity
