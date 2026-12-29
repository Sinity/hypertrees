/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Scalar

/-! The point where `mu = 1`, the minimum of `F_σ`, and numerical bounds near it. -/
noncomputable section
namespace Covers
open Real Set Filter Topology

variable {d : ℕ} {σ p : ℝ}

lemma log16_bounds : 27725 / 10000 < log 16 ∧ log 16 < 27726 / 10000 := by
  have : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2 ^ (4:ℕ) by norm_num, log_pow]; norm_num
  rw [this]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

lemma log_le_16 (h0 : 0 < p) (h : p ≤ 1/16) : log p ≤ -(27725 / 10000) := by
  have h1 := log_le_log h0 h
  rw [one_div, log_inv] at h1
  linarith [log16_bounds.1]

/-- `-p log p ≤ log 16 / 16` on `(0, 1/16]`. -/
lemma p_log_le (h0 : 0 < p) (h : p ≤ 1/16) : p * -log p ≤ 27726 / 160000 := by
  have h1 : -log (16 * p) ≤ (16 * p)⁻¹ - 1 := by
    rw [← log_inv]; exact log_le_sub_one_of_pos (by positivity)
  rw [log_mul (by norm_num) h0.ne'] at h1
  have h2 := log16_bounds.2
  have h3 : p * (16 * p)⁻¹ = 1 / 16 := by field_simp
  nlinarith

lemma d_pow_le (hd : 2 ≤ d) (h0 : 0 < p) (h : p ≤ 1/16) : d * p ^ (d-1) ≤ 1/8 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h1 : ((k + 2 : ℕ) : ℝ) ≤ 2 ^ (k+1) := by
    have : k + 1 < 2 ^ (k+1) := Nat.lt_two_pow_self
    exact_mod_cast this
  calc ((k + 2 : ℕ) : ℝ) * p ^ (k + 2 - 1) ≤ 2 ^ (k+1) * (1/16) ^ (k+1) := by
        gcongr
        rw [show k + 2 - 1 = k + 1 by omega]
        exact pow_le_pow_left₀ h0.le h _
    _ = (1/8) ^ (k+1) := by rw [← mul_pow]; norm_num
    _ ≤ (1/8) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1/8 := by norm_num

lemma pow_part_ge (hs1 : σ ≤ 1) (h0 : 0 < p) (h : p ≤ 1/16) {k : ℕ} (hk : 2 ≤ k) :
    255 / 256 ≤ 1 - σ * p ^ k := by
  have h2 : p ^ k ≤ 1 / 256 := by
    calc p ^ k ≤ p ^ 2 := pow_le_pow_of_le_one h0.le (by linarith) hk
      _ ≤ (1/16) ^ 2 := pow_le_pow_left₀ h0.le h 2
      _ = _ := by norm_num
  have h3 : 0 < p ^ k := pow_pos h0 _
  nlinarith

lemma pow_part_le (hs0 : 0 ≤ σ) (h0 : 0 < p) (k : ℕ) : 1 - σ * p ^ k ≤ 1 := by
  have h3 : 0 < p ^ k := pow_pos h0 _
  nlinarith [mul_nonneg hs0 h3.le]

lemma inv_plog (h0 : 0 < p) (h : p ≤ 1/16) : 1 / (p * log p) ≤ -5 := by
  have h1 := p_log_le h0 h
  have h2 : log p < 0 := by linarith [log_le_16 h0 h]
  have h3 : p * log p < 0 := mul_neg_of_pos_of_neg h0 h2
  rw [div_le_iff_of_neg h3]
  linarith

lemma sig_term (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) (h0 : 0 < p) (h : p ≤ 1/16) :
    σ * d * p ^ (d-1) / (1 - σ * p ^ d) ≤ 1 / 4 := by
  have h1 := pow_part_ge hs1 h0 h hd
  have h2 := d_pow_le hd h0 h
  rw [div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ (d:ℝ) * p ^ (d-1) := by positivity
  nlinarith

lemma dmu_neg (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) (h0 : 0 < p) (h : p ≤ 1/16) :
    dmu d σ p < 0 := by
  have h1 := inv_plog h0 h
  have h2 := sig_term hd hs0 hs1 h0 h
  have h3 : 1 / (1 - p) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h4 : 0 ≤ σ * (d+1) * p ^ d / (1 - σ * p ^ (d+1)) := by
    have := pow_part_ge hs1 h0 h (k := d+1) (by omega)
    positivity
  unfold dmu
  linarith

lemma dlam_neg (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) (h0 : 0 < p) (h : p ≤ 1/16) :
    dlam d σ p < 0 := by
  have h1 := inv_plog h0 h
  have h2 := sig_term hd hs0 hs1 h0 h
  have h3 : 0 ≤ (d:ℝ) / (1 - p) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  unfold dlam
  linarith

lemma Ioc_facts {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/16)) : 0 < x ∧ x < 1 ∧ x ≤ 1/16 :=
  ⟨hx.1, by linarith [hx.2], hx.2⟩

lemma mu_anti (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) : StrictAntiOn (mu d σ) (Ioc 0 (1/16)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
  · intro x hx
    obtain ⟨a, b, c⟩ := Ioc_facts hx
    exact (hasDeriv_mu (by omega) hs1 a b).continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨a, b, c⟩ := Ioc_facts (interior_subset hx)
    rw [(hasDeriv_mu (by omega) hs1 a b).deriv]
    exact mul_neg_of_pos_of_neg (mu_pos (by omega) hs1 a b) (dmu_neg hd hs0 hs1 a c)

lemma lam_anti (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) : StrictAntiOn (lam d σ) (Ioc 0 (1/16)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
  · intro x hx
    obtain ⟨a, b, c⟩ := Ioc_facts hx
    exact (hasDeriv_lam (by omega) hs1 a b).continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨a, b, c⟩ := Ioc_facts (interior_subset hx)
    rw [(hasDeriv_lam (by omega) hs1 a b).deriv]
    exact mul_neg_of_pos_of_neg (lam_pos (by omega) hs1 a b) (dlam_neg hd hs0 hs1 a c)

lemma mu_right (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) : mu d σ (1/16) < 1 := by
  have h0 : (0:ℝ) < 1/16 := by norm_num
  have h1 := pow_part_ge hs1 h0 le_rfl hd
  have h2 := pow_part_le hs0 h0 (d+1)
  have h2' := pow_part_ge hs1 h0 le_rfl (k := d+1) (by omega)
  have h3 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h4 := log16_bounds.2
  have h5 : -log (1/16) = log 16 := by rw [one_div, log_inv, neg_neg]
  have h6 := log16_bounds.1
  unfold mu
  rw [h5, div_lt_one (by positivity)]
  calc log 16 * (1 - σ * (1/16) ^ (d+1)) ≤ log 16 * 1 := by gcongr
    _ < 3 * (1 - 1/16) * (255/256) := by linarith
    _ ≤ _ := by gcongr; linarith

lemma mu_left (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) :
    ∃ x ∈ Ioc (0:ℝ) (1/16), 1 < mu d σ x := by
  have h3 : (2:ℝ) ≤ d := by exact_mod_cast hd
  set x := exp (-(2 * ((d:ℝ)+1))) with hx
  have h0 : 0 < x := exp_pos _
  have h1 : x ≤ 1/16 := by
    rw [hx, ← log_le_log_iff (exp_pos _) (by norm_num), log_exp, one_div, log_inv]
    linarith [log16_bounds.2]
  refine ⟨x, ⟨h0, h1⟩, ?_⟩
  have h2 := pow_part_ge hs1 h0 h1 (k := d+1) (by omega)
  have h4 := pow_part_ge hs1 h0 h1 hd
  have h5 := pow_part_le hs0 h0 d
  have h6 : 0 < 1 - x := by linarith
  unfold mu
  rw [lt_div_iff₀ (by positivity), hx, log_exp, ← hx, one_mul]
  calc ((d:ℝ)+1) * (1 - x) * (1 - σ * x ^ d) ≤ ((d:ℝ)+1) * 1 * 1 := by gcongr; linarith
    _ < (2 * ((d:ℝ)+1)) * (255/256) := by linarith
    _ ≤ _ := by rw [neg_neg]; gcongr

/-- The minimum of `F_σ` on `(0, 1/16]` is attained at the point where `mu = 1`, and only there. -/
theorem exists_point (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) :
    ∃ q ∈ Ioo (0:ℝ) (1/16), mu d σ q = 1 ∧
      ∀ p ∈ Ioc (0:ℝ) (1/16), p ≠ q → FF d σ q < FF d σ p := by
  obtain ⟨x, hx, mx⟩ := mu_left hd hs0 hs1
  have r := mu_right hd hs0 hs1
  have sub : Icc x (1/16) ⊆ Ioc (0:ℝ) (1/16) := fun y hy => ⟨hx.1.trans_le hy.1, hy.2⟩
  have cont : ContinuousOn (mu d σ) (Icc x (1/16)) := fun y hy => by
    obtain ⟨a, b, c⟩ := Ioc_facts (sub hy)
    exact (hasDeriv_mu (by omega) hs1 a b).continuousAt.continuousWithinAt
  obtain ⟨q, hq, mq⟩ := intermediate_value_Icc' hx.2 cont ⟨r.le, mx.le⟩
  have hq0 := (sub hq).1
  have hq1 : q < 1/16 := lt_of_le_of_ne hq.2 fun h => by rw [h] at mq; linarith
  refine ⟨q, ⟨hq0, hq1⟩, mq, fun p hp hne => ?_⟩
  have qm : q ∈ Ioc (0:ℝ) (1/16) := ⟨hq0, hq1.le⟩
  have cF : ∀ y ∈ Ioc (0:ℝ) (1/16), ContinuousAt (FF d σ) y := fun y hy => by
    obtain ⟨a, b, c⟩ := Ioc_facts hy
    exact (hasDeriv_FF (by omega) hs1 a b).continuousAt
  have fac : ∀ y ∈ Ioc (0:ℝ) (1/16), 0 < -log y / (1 - y) ^ 2 := fun y hy => by
    obtain ⟨a, b, c⟩ := Ioc_facts hy
    have := log_neg a b
    have h2 : 0 < 1 - y := by linarith
    exact div_pos (by linarith) (by positivity)
  rcases lt_or_gt_of_ne hne with h | h
  · have anti : StrictAntiOn (FF d σ) (Icc p q) := by
      have ss : Icc p q ⊆ Ioc (0:ℝ) (1/16) := fun y hy => ⟨hp.1.trans_le hy.1, hy.2.trans hq1.le⟩
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy => (cF y (ss hy)).continuousWithinAt) fun y hy => ?_
      rw [interior_Icc] at hy
      have hy' := ss ⟨hy.1.le, hy.2.le⟩
      obtain ⟨a, b, c⟩ := Ioc_facts hy'
      rw [(hasDeriv_FF (by omega) hs1 a b).deriv]
      have h1 : 1 < mu d σ y := mq ▸ mu_anti hd hs0 hs1 hy' qm hy.2
      refine mul_neg_of_pos_of_neg (fac y hy') ?_
      rw [sub_neg, div_lt_one (by linarith)]; exact h1
    exact anti ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
  · have mono : StrictMonoOn (FF d σ) (Icc q p) := by
      have ss : Icc q p ⊆ Ioc (0:ℝ) (1/16) := fun y hy => ⟨hq0.trans_le hy.1, hy.2.trans hp.2⟩
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun y hy => (cF y (ss hy)).continuousWithinAt) fun y hy => ?_
      rw [interior_Icc] at hy
      have hy' := ss ⟨hy.1.le, hy.2.le⟩
      obtain ⟨a, b, c⟩ := Ioc_facts hy'
      rw [(hasDeriv_FF (by omega) hs1 a b).deriv]
      have h1 : mu d σ y < 1 := mq ▸ mu_anti hd hs0 hs1 qm hy' hy.1
      refine mul_pos (fac y hy') ?_
      rw [sub_pos, lt_div_iff₀ (mu_pos (by omega) hs1 a b)]; linarith
    exact mono ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h

/-- Numerical bounds behind the contraction. -/
lemma numbers (h0 : 0 < p) (h : p ≤ 1/16) (hx : 89/100 * ((d:ℝ)+1) ≤ -log p) :
    -log p * d * p ≤ 37/100 := by
  set x := -log p with hxd
  have x0 : 27725/10000 ≤ x := by linarith [log_le_16 h0 h]
  have hp : p = exp (-x) := by rw [hxd, neg_neg, exp_log h0]
  have e1 : 16 * (1 + (x - 27726/10000) + (x - 27726/10000)^2/2) ≤ exp x ∨ x ≤ 27726/10000 := by
    by_cases h1 : x ≤ 27726/10000
    · exact Or.inr h1
    · left
      push Not at h1
      have h2 := quadratic_le_exp_of_nonneg (x := x - 27726/10000) (by linarith)
      have h3 : 16 ≤ exp (27726/10000) := by
        rw [← exp_log (show (0:ℝ) < 16 by norm_num)]
        exact exp_le_exp.mpr log16_bounds.2.le
      have h4 : exp x = exp (27726/10000) * exp (x - 27726/10000) := by rw [← exp_add]; ring_nf
      rw [h4]
      exact mul_le_mul h3 h2 (by nlinarith) (exp_pos _).le
  have hd1 : (d:ℝ) ≤ x / (89/100) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; linarith
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have key : x * (x / (89/100) - 1) ≤ 37/100 * exp x := by
    rcases e1 with e1 | e1
    · nlinarith
    · have h3 : 16 ≤ exp x := by
        have h5 := log_le_log h0 h
        rw [one_div, log_inv] at h5
        rw [← exp_log (show (0:ℝ) < 16 by norm_num)]
        exact exp_le_exp.mpr (by linarith)
      nlinarith
  rw [hp, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ key
  exact mul_le_mul_of_nonneg_left hd1 (by linarith)

end Covers
