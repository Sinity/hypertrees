/- SPDX-License-Identifier: Apache-2.0 -/
import Interface
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The tilted sum over one code entry. All sums are bounded by telescoping. -/
noncomputable section
namespace Rarity
open Real

/-- The tilt factor `K = lam / (1 - e^{-lam})`. -/
def tilt (l : ℝ) : ℝ := l / (1 - exp (-l))

def psi (z : ℝ) : ℝ := exp z - 1 - z

lemma tilt_pos {l : ℝ} (hl : 0 < l) : 0 < tilt l := div_pos hl (one_sub_exp_pos hl)

lemma psi_nonneg (z : ℝ) : 0 ≤ psi z := by
  have := add_one_le_exp z
  unfold psi; linarith

lemma psi_scale {y z : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z) :
    psi (z * y) ≤ y ^ 2 * psi z := by
  have h : MonotoneOn (fun z => y ^ 2 * psi z - psi (z * y)) (Set.Ici 0) := by
    have der : ∀ x : ℝ, HasDerivAt (fun z => y ^ 2 * psi z - psi (z * y))
        (y ^ 2 * (exp x - 1) - (exp (x * y) * y - y)) x := by
      intro x
      have h1 : HasDerivAt psi (exp x - 1) x := by
        unfold psi
        exact ((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun z => psi (z * y)) (exp (x * y) * y - y) x := by
        have h3 : HasDerivAt (fun z : ℝ => z * y) y x := by
          simpa using (hasDerivAt_id x).mul_const y
        unfold psi
        exact ((h3.exp).sub_const 1).sub h3
      exact (h1.const_mul _).sub h2
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).differentiableAt.differentiableWithinAt) ?_
    intro x _
    rw [(der x).deriv]
    have conv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ x)
      (by linarith : (0:ℝ) ≤ 1 - y) hy0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at conv
    rw [mul_comm y x] at conv
    have : 0 ≤ y * (y * (exp x - 1) - (exp (x * y) - 1)) :=
      mul_nonneg hy0 (by linarith)
    linarith
  have := h (Set.self_mem_Ici) hz hz
  simp only [zero_mul] at this
  have p0 : psi 0 = 0 := by simp [psi]
  rw [p0] at this
  linarith

/-- A right Riemann sum for a decreasing exponential. -/
lemma sum_tilt {b : ℕ} (hb : 0 < b) {l : ℝ} (hl : 0 < l) :
    ∑ k ∈ Finset.range b, exp (-(l * ((k + 1) / b))) ≤ b / tilt l := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h : ∀ k ∈ Finset.range b, l / b * exp (-(l * ((k + 1) / b))) ≤
      exp (-(l * ((k : ℕ) / b))) - exp (-(l * (((k + 1 : ℕ) : ℝ) / b))) := by
    intro k _
    have e : exp (-(l * ((k : ℕ) / b))) = exp (-(l * ((k + 1) / b))) * exp (l / b) := by
      rw [← exp_add]; congr 1; field_simp; ring
    have := add_one_le_exp (l / b)
    have hp := exp_pos (-(l * (((k:ℝ) + 1) / b)))
    push_cast
    rw [e]
    nlinarith
  have hs := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ => exp (-(l * ((k : ℝ) / b))))] at hs
  simp only [Nat.cast_zero, zero_div, mul_zero, neg_zero, exp_zero, div_self b0.ne',
    mul_one] at hs
  unfold tilt
  rw [div_div_eq_mul_div, le_div_iff₀ hl]
  rw [div_mul_eq_mul_div, div_le_iff₀ b0] at hs
  linarith

lemma sum_excess {b : ℕ} (hb : 0 < b) {q u : ℝ} (hq : 0 < q) :
    ∑ k ∈ Finset.range b, (exp (q * max (u - (k + 1) / b) 0) - 1) ≤
      b / q * psi (q * max u 0) := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  let P := fun v : ℝ => psi (q * max v 0)
  have h : ∀ k ∈ Finset.range b, q / b * (exp (q * max (u - (k + 1) / b) 0) - 1) ≤
      P (u - (k : ℕ) / b) - P (u - ((k + 1 : ℕ) : ℝ) / b) := by
    intro k _
    set w := u - ((k : ℝ) + 1) / b with hw
    have e : u - (k : ℕ) / b = w + 1 / b := by rw [hw]; field_simp; ring
    have e' : u - ((k + 1 : ℕ) : ℝ) / b = w := by rw [hw]; push_cast; rfl
    rw [e, e']
    simp only [P]
    have bi : 0 < 1 / (b : ℝ) := by positivity
    rcases le_total w 0 with h | h
    · rw [max_eq_right h]
      simp only [mul_zero, exp_zero, sub_self]
      have : psi 0 = 0 := by simp [psi]
      rw [this, sub_zero]
      exact psi_nonneg _
    · rw [max_eq_left h, max_eq_left (by linarith)]
      unfold psi
      have e2 : exp (q * (w + 1 / b)) = exp (q * w) * exp (q / b) := by
        rw [← exp_add]; congr 1; ring
      have h1 := add_one_le_exp (q / b)
      have h2 := exp_pos (q * w)
      have h3 : q * (w + 1 / b) = q * w + q / b := by ring
      rw [e2, h3]
      nlinarith
  have hs := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ => P (u - (k : ℝ) / b))] at hs
  simp only [Nat.cast_zero, zero_div, sub_zero] at hs
  have hP : 0 ≤ P (u - (b : ℝ) / b) := psi_nonneg _
  have : q / b * ∑ k ∈ Finset.range b, (exp (q * max (u - (k + 1) / b) 0) - 1) ≤ P u := by
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ b0] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  linarith

/-- The moment of one coordinate. -/
theorem moment {b : ℕ} (hb : 0 < b) {l q c y : ℝ} (hl : 0 < l) (hq : 0 < q) (hc : 0 ≤ c)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∑ k : Fin b, exp (-(l * (((k : ℕ) + 1) / b)) + q * max (c * y - ((k : ℕ) + 1) / b) 0) ≤
      b / tilt l * exp (tilt l / q * psi (q * c) * y ^ 2) := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have K0 := tilt_pos hl
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => exp (-(l * (((k : ℝ) + 1) / b)) + q * max (c * y - ((k : ℝ) + 1) / b) 0)) b]
  have pt : ∀ k ∈ Finset.range b,
      exp (-(l * (((k : ℝ) + 1) / b)) + q * max (c * y - ((k : ℝ) + 1) / b) 0) ≤
        exp (-(l * (((k : ℝ) + 1) / b))) + (exp (q * max (c * y - ((k : ℝ) + 1) / b) 0) - 1) := by
    intro k _
    rw [exp_add]
    have h1 : exp (-(l * (((k : ℝ) + 1) / b))) ≤ 1 := exp_le_one_iff.mpr (by
      have : 0 ≤ l * (((k : ℝ) + 1) / b) := by positivity
      linarith)
    have h2 : 1 ≤ exp (q * max (c * y - ((k : ℝ) + 1) / b) 0) :=
      one_le_exp (by positivity)
    nlinarith
  refine (Finset.sum_le_sum pt).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 := sum_tilt hb hl
  have h2 := sum_excess hb (u := c * y) hq
  rw [max_eq_left (mul_nonneg hc hy0), ← mul_assoc] at h2
  have h3 := psi_scale hy0 hy1 (mul_nonneg hq.le hc)
  have h4 : (b : ℝ) / q * psi (q * c * y) ≤ b / q * (y ^ 2 * psi (q * c)) := by gcongr
  have h5 := add_one_le_exp (tilt l / q * psi (q * c) * y ^ 2)
  have h6 : (b : ℝ) / tilt l * (tilt l / q * psi (q * c) * y ^ 2 + 1) ≤
      b / tilt l * exp (tilt l / q * psi (q * c) * y ^ 2) := by gcongr
  have h7 : (b : ℝ) / tilt l * (tilt l / q * psi (q * c) * y ^ 2 + 1) =
      b / tilt l + b / q * (y ^ 2 * psi (q * c)) := by field_simp; ring
  linarith

end Rarity
