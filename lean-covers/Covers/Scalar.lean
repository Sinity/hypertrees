/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The functions of one variable. `σ = 0` is the case of covers, `σ = 1` the connected case.
The column size is `a = d + 1`. -/
noncomputable section
namespace Covers
open Real Set Filter Topology

/-- `F_σ` of the paper. -/
def FF (d : ℕ) (σ p : ℝ) : ℝ := p * log p / (1 - p) - d * log (1 - p) + log (1 - σ * p ^ (d+1))

def mu (d : ℕ) (σ p : ℝ) : ℝ :=
  -log p * (1 - σ * p ^ (d+1)) / ((d+1) * (1 - p) * (1 - σ * p ^ d))

def lam (d : ℕ) (σ p : ℝ) : ℝ := -log p * (1 - p) ^ d / (1 - σ * p ^ d)

/-- Limit of `log Z / D` at the weight `lam / b`. -/
def psi (d : ℕ) (σ p : ℝ) : ℝ := mu d σ p + log (1 - p) + p * log p / (1 - p)

/-- Logarithmic derivative of `lam`. -/
def dlam (d : ℕ) (σ p : ℝ) : ℝ :=
  1 / (p * log p) - d / (1 - p) + σ * d * p ^ (d-1) / (1 - σ * p ^ d)

/-- Logarithmic derivative of `mu`. -/
def dmu (d : ℕ) (σ p : ℝ) : ℝ :=
  1 / (p * log p) + 1 / (1 - p) + σ * d * p ^ (d-1) / (1 - σ * p ^ d)
    - σ * (d+1) * p ^ d / (1 - σ * p ^ (d+1))

variable {d : ℕ} {σ p : ℝ}

lemma pow_part (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) {k : ℕ} (hk : k ≠ 0) :
    0 < 1 - σ * p ^ k := by
  have h2 : p ^ k < 1 := pow_lt_one₀ h0.le h1 hk
  have h3 : 0 < p ^ k := pow_pos h0 _
  nlinarith

lemma mu_pos (hd : d ≠ 0) (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) : 0 < mu d σ p := by
  have a := pow_part hs1 h0 h1 hd
  have b := pow_part hs1 h0 h1 (Nat.succ_ne_zero d)
  have c := log_neg h0 h1
  have e : 0 < 1 - p := by linarith
  unfold mu
  refine div_pos (mul_pos (by linarith) b) (by positivity)

lemma lam_pos (hd : d ≠ 0) (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) : 0 < lam d σ p := by
  have a := pow_part hs1 h0 h1 hd
  have c := log_neg h0 h1
  have e : 0 < 1 - p := by linarith
  unfold lam
  exact div_pos (mul_pos (by linarith) (by positivity)) a

lemma hasDeriv_part (k : ℕ) (σ p : ℝ) :
    HasDerivAt (fun p : ℝ => 1 - σ * p ^ k) (-(σ * (k * p ^ (k-1)))) p := by
  simpa using ((hasDerivAt_pow k p).const_mul σ).const_sub 1

lemma hasDeriv_mu (hd : d ≠ 0) (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (mu d σ) (mu d σ p * dmu d σ p) p := by
  have a := (pow_part hs1 h0 h1 hd).ne'
  have b := (pow_part hs1 h0 h1 (Nat.succ_ne_zero d)).ne'
  have c := (log_neg h0 h1).ne
  have e : 1 - p ≠ 0 := by linarith
  have h2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by simpa using (hasDerivAt_id p).const_sub 1
  have f : (d:ℝ) + 1 ≠ 0 := by positivity
  have h := (((hasDerivAt_log h0.ne').neg).mul (hasDeriv_part (d+1) σ p)).div
    ((h2.const_mul ((d:ℝ)+1)).mul (hasDeriv_part d σ p)) (mul_ne_zero (mul_ne_zero f e) a)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.neg_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
  unfold mu dmu
  field_simp
  ring

lemma hasDeriv_lam (hd : d ≠ 0) (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (lam d σ) (lam d σ p * dlam d σ p) p := by
  have a := (pow_part hs1 h0 h1 hd).ne'
  have c := (log_neg h0 h1).ne
  have e : 1 - p ≠ 0 := by linarith
  have h2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by simpa using (hasDerivAt_id p).const_sub 1
  have h := (((hasDerivAt_log h0.ne').neg).mul (h2.pow d)).div (hasDeriv_part d σ p) a
  refine h.congr_deriv ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h a ⊢
  unfold lam dlam
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma hasDeriv_mid (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (fun p : ℝ => p * log p / (1 - p)) (1 / (1 - p) + log p / (1 - p) ^ 2) p := by
  have e : 1 - p ≠ 0 := by linarith
  have h2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by simpa using (hasDerivAt_id p).const_sub 1
  refine (((hasDerivAt_id p).mul (hasDerivAt_log h0.ne')).div h2 e).congr_deriv ?_
  simp only [Pi.mul_apply, id]
  field_simp
  ring

/-- `mu · dlam = mu · dmu + log p / (1-p)²`. -/
lemma mu_dlam (hd : d ≠ 0) (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) :
    mu d σ p * dmu d σ p + log p / (1 - p) ^ 2 = mu d σ p * dlam d σ p := by
  have a := (pow_part hs1 h0 h1 hd).ne'
  have b := (pow_part hs1 h0 h1 (Nat.succ_ne_zero d)).ne'
  have c := (log_neg h0 h1).ne
  have e : 1 - p ≠ 0 := by linarith
  have f : (d:ℝ) + 1 ≠ 0 := by positivity
  have key : dlam d σ p - dmu d σ p =
      -((d:ℝ)+1) * (1 - σ * p ^ d) / ((1 - p) * (1 - σ * p ^ (d+1))) := by
    unfold dlam dmu
    field_simp
    ring
  have h2 : mu d σ p * (dlam d σ p - dmu d σ p) = log p / (1 - p) ^ 2 := by
    rw [key]; unfold mu; field_simp
  linarith

lemma hasDeriv_psi (hd : d ≠ 0) (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (psi d σ) (mu d σ p * dlam d σ p) p := by
  have e : 1 - p ≠ 0 := by linarith
  have h2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by simpa using (hasDerivAt_id p).const_sub 1
  refine (((hasDeriv_mu hd hs1 h0 h1).add (h2.log e)).add (hasDeriv_mid h0 h1)).congr_deriv ?_
  rw [← mu_dlam hd hs1 h0 h1]
  field_simp
  ring

lemma hasDeriv_FF (hd : d ≠ 0) (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (FF d σ) (-log p / (1 - p) ^ 2 * (1 / mu d σ p - 1)) p := by
  have a := (pow_part hs1 h0 h1 hd).ne'
  have b := (pow_part hs1 h0 h1 (Nat.succ_ne_zero d)).ne'
  have c := (log_neg h0 h1).ne
  have e : 1 - p ≠ 0 := by linarith
  have f : (d:ℝ) + 1 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by simpa using (hasDerivAt_id p).const_sub 1
  refine (((hasDeriv_mid h0 h1).sub ((h2.log e).const_mul (d:ℝ))).add
    ((hasDeriv_part (d+1) σ p).log b)).congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  unfold mu
  field_simp
  ring

/-- The constant of the count in terms of `psi` and `lam`. -/
lemma gamma_eq (hd : d ≠ 0) (hs1 : σ ≤ 1) (h0 : 0 < p) (h1 : p < 1) (hm : mu d σ p = 1) :
    1 - log ((d:ℝ) + 1) + FF d σ p = psi d σ p - log (lam d σ p) := by
  have a := pow_part hs1 h0 h1 hd
  have b := pow_part hs1 h0 h1 (Nat.succ_ne_zero d)
  have c : 0 < -log p := by linarith [log_neg h0 h1]
  have e : 0 < 1 - p := by linarith
  have f : 0 < (d:ℝ) + 1 := by positivity
  have h2 : log (mu d σ p) = 0 := by rw [hm, log_one]
  unfold psi lam FF
  rw [hm]
  unfold mu at h2
  rw [log_div (by positivity) (by positivity), log_mul c.ne' b.ne', log_mul (by positivity) a.ne',
    log_mul f.ne' e.ne'] at h2
  rw [log_div (by positivity) a.ne', log_mul c.ne' (by positivity), log_pow]
  linarith

end Covers
