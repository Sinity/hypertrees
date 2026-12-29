/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.CoverMean

/-! For large `lam` almost no row is uncovered, which starts the integration. -/
noncomputable section
namespace Covers
open Real Set Filter Topology
open scoped Classical

variable {R E : Type} [Fintype R] [Fintype E] {a b d : ℕ} {σ θ : ℝ}

/-- `psi` is close to `lam / a` for small `p`. -/
lemma psi_start (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x > 0, ∀ p, p ≤ x → Near d p → |psi d σ p - lam d σ p / (d+1)| ≤ δ ∧ p ≤ δ := by
  have h1 : Tendsto (fun p : ℝ => log p * p) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  have h2 : ∀ᶠ p : ℝ in 𝓝[>] 0, -(δ/8) < log p * p := h1.eventually (lt_mem_nhds (by linarith))
  obtain ⟨x, x0, hx⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h2
  refine ⟨min x (δ/8), lt_min x0 (by linarith), fun p hp n => ?_⟩
  have p0 := n.pos
  have p1 := n.lt_one
  have ple := n.le
  have small : -(δ/8) < log p * p := hx ⟨p0, hp.trans (min_le_left _ _)⟩
  have pd : p ≤ δ/8 := hp.trans (min_le_right _ _)
  have lp := lam_pos (σ := σ) (show d ≠ 0 by omega) hs1 p0 p1
  have lx := n.lam_le (σ := σ) hd hs1
  have d1 : (0:ℝ) < d + 1 := by positivity
  refine ⟨?_, by linarith⟩
  have q1 : (1 / (1 - p)) ^ (d+1) - 1 ≤ 2 * (d+1) * p := by
    have := n.inv_pow_sub p0.le (by linarith : p ≤ 8/5 * p)
    simpa using this
  have q2 : 1 ≤ (1 / (1 - p)) ^ (d+1) := one_le_pow₀ (by rw [le_div_iff₀ (by linarith)]; linarith)
  have q3 := n.inv_pow_le (by linarith : p ≤ 8/5 * p)
  have s1 := pow_part_le hs0 p0 (d+1)
  have s2 : 1 - p ≤ 1 - σ * p ^ (d+1) := by
    have : p ^ (d+1) ≤ p ^ 1 := pow_le_pow_of_le_one p0.le p1.le (by omega)
    have h3 : 0 < p ^ (d+1) := pow_pos p0 _
    rw [pow_one] at this
    nlinarith
  set K := (1 / (1 - p)) ^ (d+1)
  set w := 1 - σ * p ^ (d+1)
  have e1 : mu d σ p - lam d σ p / (d+1) = lam d σ p / (d+1) * (K * w - 1) := by
    rw [mu_eq hd hs1 p0 p1]; ring
  have t1 : lam d σ p / (d+1) * (K * w - 1) ≤ δ/4 := by
    calc _ ≤ lam d σ p / (d+1) * (2 * (d+1) * p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = 2 * (lam d σ p * p) := by field_simp
      _ ≤ 2 * (-log p * p) := by gcongr
      _ ≤ _ := by linarith
  have t2 : -(δ/4) ≤ lam d σ p / (d+1) * (K * w - 1) := by
    have h3 : -(2 * p) ≤ K * w - 1 := by nlinarith
    have h4 : lam d σ p / (d+1) ≤ -log p :=
      (div_le_self lp.le (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])).trans lx
    have h5 : lam d σ p / (d+1) * -(2 * p) ≤ lam d σ p / (d+1) * (K * w - 1) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : lam d σ p / (d+1) * (2 * p) ≤ -log p * (2 * p) := by gcongr
    linarith
  have t3 : -(δ/4) ≤ log (1 - p) := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 - p by linarith)
    have h3 : (1 - p)⁻¹ ≤ 1 + 2 * p := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have t4 : log (1 - p) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have t5 : -(δ/4) ≤ p * log p / (1 - p) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have t6 : p * log p / (1 - p) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos p0.le (log_neg p0 p1).le) (by linarith)
  unfold psi
  rw [abs_le]
  constructor <;> linarith

lemma part_true : part θ (Finset.univ : Finset E) (fun _ => True) = (1 + θ) ^ Fintype.card E := by
  unfold part
  simp only [ite_true]
  have := Finset.sum_pow_mul_eq_add_pow θ 1 (Finset.univ : Finset E)
  simp only [one_pow, mul_one, Finset.card_univ] at this
  rw [this, add_comm]

lemma ZF_le_pow (hθ : 0 ≤ θ) (P : Finset E → Prop) : ZF P θ ≤ (1 + θ) ^ Fintype.card E := by
  rw [← part_true]; exact part_mono hθ fun _ _ _ => trivial

lemma ZF_le_exp (hθ : 0 ≤ θ) (P : Finset E → Prop) : ZF P θ ≤ exp (Fintype.card E * θ) := by
  refine (ZF_le_pow hθ P).trans ?_
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp θ]) _

/-- A product lower bound over all rows. -/
lemma telescope {Z : Finset E → Finset R → ℝ} {v : ℝ} (hv : v ≤ 1)
    (h : ∀ Y : Finset R, ∀ i ∉ Y, (1 - v) * Z Finset.univ (insert i Y) ≤ Z Finset.univ Y) :
    (1 - v) ^ Fintype.card R * Z Finset.univ Finset.univ ≤ Z Finset.univ ∅ := by
  have key : ∀ Y : Finset R, (1 - v) ^ Y.card * Z Finset.univ Y ≤ Z Finset.univ ∅ := by
    intro Y
    induction Y using Finset.induction_on with
    | empty => simp
    | @insert i Y hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h Y i hi) (pow_nonneg (by linarith) _)).trans ih
  exact key Finset.univ

lemma cov_univ : covZ (G : Host R E a b) θ Finset.univ Finset.univ = (1 + θ) ^ Fintype.card E := by
  rw [← part_true]
  exact part_congr fun S _ => ⟨fun _ => trivial, fun _ i hi => absurd (Finset.mem_univ i) hi⟩

lemma cov_product (G : Host R E a b) (hθ : 0 ≤ θ) :
    (1 - ((1 + θ) ^ b)⁻¹) ^ Fintype.card R * (1 + θ) ^ Fintype.card E ≤ ZF (Cov G ∅) θ := by
  have q0 : 1 ≤ (1 + θ) ^ b := one_le_pow₀ (by linarith)
  rw [← cov_univ (G := G)]
  refine telescope (Z := covZ G θ) (inv_le_one_of_one_le₀ q0) fun Y i hi => ?_
  have w := cov_weight (G := G) hθ
  have h1 := w.delete_upper hθ one_pos (Y := insert i Y) (Finset.univ \ G.star i) (G.star i)
    Finset.disjoint_sdiff (fun e he => ⟨i, Finset.mem_insert_self _ _, mem_star.mp he⟩) fun L' _ e _ _ => by
      rw [one_mul]; exact w.monoY _ Finset.subset_union_left
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ _), star_card, div_one] at h1
  have h2 := cov_isolate (G := G) (θ := θ) (H := Finset.univ) hi
  rw [← le_div_iff₀ (by positivity), div_eq_inv_mul] at h1
  linarith

/-- The weight at the left end of the range. -/
lemma start_bounds {b M D : ℕ} (hd : 2 ≤ d) (hM : (M:ℝ) * (d+1) = D * b) (b0 : 0 < b) {p v L δ : ℝ}
    (L0 : 0 < L) (hL : L ^ 2 / b ≤ δ) (hv0 : 0 ≤ v) (hv : v ≤ 1/2) (hv1 : v ≤ δ) {Z : ℝ} (hδ : 0 < δ)
    (hpsi : |psi d σ p - L / (d+1)| ≤ δ)
    (h1 : Z ≤ exp (M * (L / b))) (h2 : (1 - v) ^ D * (1 + L / b) ^ M ≤ Z) :
    |log Z - D * psi d σ p| ≤ 4 * δ * D := by
  have b0' : (0:ℝ) < b := by exact_mod_cast b0
  have D0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have z0 : 0 < (1 - v) ^ D * (1 + L / b) ^ M := by
    have : 0 < 1 - v := by linarith
    positivity
  have hMθ : (M : ℝ) * (L / b) = D * (L / (d+1)) := by
    rw [mul_div_assoc', div_eq_iff b0'.ne', mul_div_assoc', div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination L * hM
  have u1 : log Z ≤ D * (L / (d+1)) := by
    rw [← hMθ, ← log_exp (M * (L / b))]; exact log_le_log (z0.trans_le h2) h1
  have l1 := log_le_log z0 h2
  have v1 : 0 < 1 - v := by linarith
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at l1
  have l2 : -(2 * δ) ≤ log (1 - v) := by
    have := one_sub_inv_le_log_of_pos v1
    have h3 : (1 - v)⁻¹ ≤ 1 + 2 * v := by
      rw [inv_le_iff_one_le_mul₀ v1]; nlinarith
    linarith
  have t0 : 0 ≤ L / b := by positivity
  have l3 : L / b - (L / b) ^ 2 ≤ log (1 + L / b) := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + L / b by linarith)
    have h3 : (1 + L / b)⁻¹ ≤ 1 - L / b + (L / b) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : 0 ≤ (L / b) ^ 3 := by positivity
      nlinarith
    linarith
  have l4 : D * (L / (d+1)) - D * δ ≤ M * log (1 + L / b) := by
    have h3 : (M:ℝ) * (L / b) ^ 2 ≤ D * δ := by
      calc _ = M * (L / b) * (L / b) := by ring
        _ = D * (L / (d+1) * (L / b)) := by rw [hMθ]; ring
        _ ≤ D * (L * (L / b)) := by
          gcongr
          exact div_le_self L0.le (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
        _ = D * (L ^ 2 / b) := by ring
        _ ≤ _ := by gcongr
    have h4 := mul_le_mul_of_nonneg_left l3 (Nat.cast_nonneg M : (0:ℝ) ≤ M)
    linarith
  have l5 := mul_le_mul_of_nonneg_left l2 D0
  rw [abs_le] at hpsi ⊢
  have k1 := mul_le_mul_of_nonneg_left hpsi.1 D0
  have k2 := mul_le_mul_of_nonneg_left hpsi.2 D0
  constructor <;> linarith [mul_nonneg D0 hδ.le]

/-- Start of the integration for covers. -/
theorem cov_start (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) : ∃ x > 0, ∀ p, p ≤ x → Near d p → ∃ b₀ : ℕ, 0 < b₀ ∧
    ∀ b ≥ b₀, ∀ (R E : Type) [Fintype R] [Fintype E] (G : Host R E (d+1) b),
      |log (ZF (Cov G ∅) (lam d 0 p / b)) - Fintype.card R * psi d 0 p| ≤ δ * Fintype.card R := by
  obtain ⟨x, x0, hx⟩ := psi_start (σ := 0) hd le_rfl zero_le_one (show 0 < min (δ/12) 1 by positivity)
  refine ⟨x, x0, fun p hp n => ?_⟩
  obtain ⟨h1, h2⟩ := hx p hp n
  have lp := lam_pos (σ := 0) (show d ≠ 0 by omega) zero_le_one n.pos n.lt_one
  obtain ⟨b₁, hb1, H1⟩ := pow_lower (lam d 0 p) 0 one_pos
  obtain ⟨N, hN⟩ := exists_nat_ge ((lam d 0 p) ^ 2 / (δ/4))
  refine ⟨max b₁ (N+1), by positivity, fun b hb R E _ _ G => ?_⟩
  have bb : 0 < b := hb1.trans_le ((le_max_left _ _).trans hb)
  have b0 : (0:ℝ) < b := by exact_mod_cast bb
  have th := theta_nonneg hd n b
  have key := H1 b ((le_max_left _ _).trans hb) _ lp.le le_rfl
  rw [Nat.sub_zero] at key
  have q0 : 0 < (1 + lam d 0 p / b) ^ b := by positivity
  have v1 : ((1 + lam d 0 p / b) ^ b)⁻¹ ≤ 3 * p := by
    have h3 := n.exp_neg_lam (σ := 0) hd le_rfl zero_le_one
    have h4 : ((1 + lam d 0 p / b) ^ b)⁻¹ ≤ 2 * exp (-lam d 0 p) := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ q0]
      have := mul_le_mul_of_nonneg_right key (inv_pos.mpr (exp_pos (lam d 0 p))).le
      rw [mul_inv_cancel₀ (exp_pos _).ne'] at this
      linarith
    linarith [n.pos]
  have m1 := min_le_left (δ/12) 1
  have hbN : (lam d 0 p) ^ 2 / b ≤ δ/4 := by
    have h3 : (N:ℝ) ≤ b := by exact_mod_cast (by have := (le_max_right b₁ (N+1)).trans hb; omega : N ≤ b)
    have h4 := hN.trans h3
    rw [div_le_iff₀ (by positivity)] at h4 ⊢
    linarith
  have fin := start_bounds (σ := 0) (Z := ZF (Cov G ∅) (lam d 0 p / b)) (M := Fintype.card E)
    (D := Fintype.card R) hd (by exact_mod_cast double_count G) bb lp hbN (inv_pos.mpr q0).le
    (v1.trans (by linarith [n.le])) (v1.trans (by linarith)) (by linarith) (h1.trans (by linarith))
    (ZF_le_exp th _) (cov_product G th)
  exact fin.trans (le_of_eq (by ring))

end Covers
