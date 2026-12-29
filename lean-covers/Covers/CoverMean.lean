/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Iterate
import Covers.Count

/-! The mean size of a weighted cover, and the weight for a small value of `p`. -/
noncomputable section
namespace Covers
open Real Set Filter Topology
open scoped Classical

variable {R E : Type} [Fintype R] [Fintype E] {a b d : ℕ} {σ : ℝ}

/-- A host with at least one row has more than `d b` rows. -/
lemma rows_ge (G : Host R E (d+1) b) (i : R) : d * b ≤ Fintype.card R := by
  have h : ((G.star i).biUnion fun e => (G.rows e).erase i).card = ∑ e ∈ G.star i, d := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.card_erase_of_mem (mem_star.mp he), G.size]; rfl
    · intro e he f hf hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      rw [Finset.mem_erase] at h1 h2
      have h3 := Finset.card_le_one.mp (G.linear e f hne) x (Finset.mem_inter.mpr ⟨h1.2, h2.2⟩)
        i (Finset.mem_inter.mpr ⟨mem_star.mp he, mem_star.mp hf⟩)
      exact h1.1 h3
  rw [Finset.sum_const, star_card, smul_eq_mul] at h
  rw [mul_comm, ← h]
  exact Finset.card_le_univ _

lemma good_erase (G : Host R E a b) (e : E) : Good G 1 (Finset.univ.erase e) ∅ := by
  intro j _
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_not, Finset.notMem_empty,
    false_and, exists_false, or_false] at hx hy
  rw [hx.2, hy.2]

lemma mu_eq (hd : 2 ≤ d) (hs1 : σ ≤ 1) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    mu d σ p = lam d σ p / (d+1) * ((1 / (1 - p)) ^ (d+1) * (1 - σ * p ^ (d+1))) := by
  have a := (pow_part hs1 h0 h1 (show d ≠ 0 by omega)).ne'
  have e : 1 - p ≠ 0 := by linarith
  unfold mu lam
  rw [div_pow, one_pow]
  field_simp
  ring

/-- Continuity of `(1-x)^(-(d+1))`, with constants. -/
lemma Near.inv_pow_sub {p : ℝ} (h : Near d p) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 8/5 * p) :
    (1 / (1 - t)) ^ (d+1) - (1 / (1 - s)) ^ (d+1) ≤ 2 * (d+1) * (t - s) := by
  have t1 : t ≤ 1/10 := by linarith [h.le]
  have h1 := pow_sub_le (show 0 ≤ 1 / (1 - s) from one_div_nonneg.mpr (by linarith))
    (one_div_le_one_div_of_le (by linarith : 0 < 1 - t) (by linarith : 1 - t ≤ 1 - s)) (d+1)
  have h2 := ratio_sub hst (by linarith)
  have h3 := h.inv_pow_le ht
  have h4 : 1 / (1 - t) ≤ 10/9 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h5 : 0 < 1 / (1 - t) := one_div_pos.mpr (by linarith)
  refine h1.trans ?_
  rw [Nat.add_sub_cancel]
  push_cast
  calc _ ≤ ((d:ℝ)+1) * (1 / (1 - t)) ^ d * ((t - s) * (1 / (1 - t)) ^ 2) := by gcongr
    _ = ((d:ℝ)+1) * (t - s) * ((1 / (1 - t)) ^ (d+1) * (1 / (1 - t))) := by ring
    _ ≤ ((d:ℝ)+1) * (t - s) * (146/100 * (10/9)) := by
      have : 0 ≤ t - s := by linarith
      gcongr
    _ ≤ ((d:ℝ)+1) * (t - s) * 2 := by
      have : 0 ≤ t - s := by linarith
      gcongr; norm_num
    _ = _ := by ring

variable {lo hi : ℝ}

/-- The mean size of a weighted cover is `mu D`, uniformly on compact ranges. -/
theorem cov_mean (hd : 2 ≤ d) (r : Range d lo hi) {δ : ℝ} (hδ : 0 < δ) : ∃ b₀ : ℕ, 0 < b₀ ∧ ∀ b ≥ b₀,
    ∀ (R E : Type) [Fintype R] [Fintype E] (G : Host R E (d+1) b) (p : ℝ), lo ≤ p → p ≤ hi →
      |MF (Cov G ∅) (lam d 0 p / b) - Fintype.card R * mu d 0 p * ZF (Cov G ∅) (lam d 0 p / b)| ≤
        δ * Fintype.card R * ZF (Cov G ∅) (lam d 0 p / b) := by
  by_cases hr : hi < lo
  · exact ⟨1, one_pos, fun b _ R E _ _ G p h1 h2 => absurd (h1.trans h2) (not_le.mpr hr)⟩
  push Not at hr
  set X := -log lo with hX
  have X0 : 0 < X := by linarith [log_le_16 r.pos (r.near lo le_rfl hr).le]
  set ε := min (δ / (4 * X)) 1 with hε
  have e0 : 0 < ε := lt_min (by positivity) one_pos
  have e1 : ε ≤ 1 := min_le_right _ _
  have e2 : 2 * X * ε ≤ δ / 2 := by
    have := min_le_left (δ / (4 * X)) 1
    rw [← hε, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨b₁, H1⟩ := low_all hd r e0 (1+d)
  obtain ⟨b₂, H2⟩ := up_all hd r e0 e1 (1+d)
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * X ^ 2 / (δ / 2))
  refine ⟨max (max b₁ b₂) (N + 1), by positivity, fun b hb R E _ _ G p h1 h2 => ?_⟩
  have n := r.near p h1 h2
  have b0 : (0:ℝ) < b := by
    have : N + 1 ≤ b := (le_max_right _ _).trans hb
    exact_mod_cast (by omega : 0 < b)
  have bN : 3 * X ^ 2 / b ≤ δ / 2 := by
    have : N + 1 ≤ b := (le_max_right _ _).trans hb
    have h3 : (N:ℝ) ≤ b := by exact_mod_cast (by omega : N ≤ b)
    have h4 := hN.trans h3
    rw [div_le_iff₀ (by positivity)] at h4 ⊢
    linarith
  have low := H1 b ((le_max_left _ _).trans ((le_max_left _ _).trans hb)) R E G p h1 h2
  have up := H2 b ((le_max_right _ _).trans ((le_max_left _ _).trans hb)) R E G p h1 h2
  have th := theta_nonneg hd n b
  have lp := lam_pos (σ := 0) (show d ≠ 0 by omega) zero_le_one n.pos n.lt_one
  have lX : lam d 0 p ≤ X := (n.lam_le hd zero_le_one).trans (by linarith [log_le_log r.pos h1])
  set θ := lam d 0 p / b with hθ
  set l := max 0 (p - ε) with hl
  set u := min (p + ε) (8/5 * p) with hu
  have l0 : 0 ≤ l := le_max_left _ _
  have lp' : l ≤ p := max_le n.pos.le (by linarith)
  have pu : p ≤ u := le_min (by linarith) (by linarith [n.pos])
  have u8 : u ≤ 8/5 * p := min_le_right _ _
  have u1 : u < 1 := by linarith [n.le]
  have l1 : l < 1 := lp'.trans_lt n.lt_one
  set K₁ := (1 / (1 - l)) ^ (d+1) with hK1
  set K₂ := (1 / (1 - u)) ^ (d+1) with hK2
  set K := (1 / (1 - p)) ^ (d+1) with hK
  have K10 : 0 ≤ K₁ := by have : 0 < 1 - l := by linarith
                          positivity
  have K20 : 0 ≤ K₂ := by have : 0 < 1 - u := by linarith
                          positivity
  have q1 : K₂ - K ≤ 2 * (d+1) * ε := (n.inv_pow_sub pu u8).trans (by
    have : u - p ≤ ε := by linarith [min_le_left (p + ε) (8/5 * p)]
    gcongr)
  have q2 : K - K₁ ≤ 2 * (d+1) * ε := (n.inv_pow_sub lp' (by linarith [n.pos])).trans (by
    have : p - l ≤ ε := by linarith [le_max_right 0 (p - ε)]
    gcongr)
  have K1le : K₁ ≤ 146/100 := n.inv_pow_le (by linarith [n.pos])
  have key := mean_bounds (P := Cov G ∅) (K₁ := K₁) (K₂ := K₂) th K10 (fun e => by
    have c : part θ (Finset.univ.erase e) (fun S => Cov G ∅ (insert e S)) =
        covZ G θ (Finset.univ.erase e) (∅ ∪ G.rows e) := part_congr fun S _ => cov_insert
    have g := good_erase G e
    have A := low.many l1.le (k := d) g (G.rows e) (by rw [G.size]) (Finset.disjoint_empty_right _)
    have B := up.many u1.le (k := d) g (G.rows e) (by rw [G.size]) (Finset.disjoint_empty_right _)
    rw [G.size] at A B
    rw [c]
    have hl' : 0 < (1 - l) ^ (d+1) := pow_pos (by linarith) _
    have hu' : 0 < (1 - u) ^ (d+1) := pow_pos (by linarith) _
    constructor
    · rw [hK1, one_div, inv_pow, inv_mul_le_iff₀ hl']; exact A
    · rw [hK2, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hu', mul_comm]; exact B) K20
  have hM : (Fintype.card E : ℝ) * (d+1) = Fintype.card R * b := by exact_mod_cast double_count G
  have hMθ : (Fintype.card E : ℝ) * θ = Fintype.card R * (lam d 0 p / (d+1)) := by
    rw [hθ, mul_div_assoc', div_eq_iff b0.ne', mul_div_assoc', div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination lam d 0 p * hM
  rw [hMθ] at key
  rw [mu_eq hd zero_le_one n.pos n.lt_one, zero_mul, sub_zero, mul_one, ← hK]
  have Z0 : 0 ≤ ZF (Cov G ∅) θ := part_nonneg th
  set Z := ZF (Cov G ∅) θ
  set D := (Fintype.card R : ℝ)
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have d1 : (0:ℝ) < d + 1 := by positivity
  have c1 : lam d 0 p / (d+1) * (K₂ - K) ≤ δ := by
    calc _ ≤ lam d 0 p / (d+1) * (2 * (d+1) * ε) := by gcongr
      _ = 2 * lam d 0 p * ε := by field_simp
      _ ≤ 2 * X * ε := by gcongr
      _ ≤ δ := by linarith
  have c2 : lam d 0 p / (d+1) * (K - K₁ * (1 - K₁ * θ)) ≤ δ := by
    have t1 : K₁ * K₁ * θ ≤ 3 * (X / b) := by
      have : θ ≤ X / b := by rw [hθ]; gcongr
      have h5 : K₁ * K₁ ≤ 3 := by nlinarith
      exact mul_le_mul h5 this th (by norm_num)
    calc _ = lam d 0 p / (d+1) * (K - K₁) + lam d 0 p / (d+1) * (K₁ * K₁ * θ) := by ring
      _ ≤ lam d 0 p / (d+1) * (2 * (d+1) * ε) + X * (3 * (X / b)) := by
        refine add_le_add (by gcongr) (mul_le_mul ?_ t1 (by positivity) X0.le)
        exact (div_le_self lp.le (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])).trans lX
      _ = 2 * lam d 0 p * ε + 3 * X ^ 2 / b := by field_simp
      _ ≤ 2 * X * ε + δ / 2 := by gcongr
      _ ≤ δ := by linarith
  have DZ : 0 ≤ D * Z := mul_nonneg D0 Z0
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right c2 DZ, key.1]
  · linarith [mul_le_mul_of_nonneg_right c1 DZ, key.2]

end Covers
