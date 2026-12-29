/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Point

/-! The recursion maps contract an interval around `p`. -/
noncomputable section
namespace Covers
open Real Set Filter Topology

variable {d : ℕ} {σ p : ℝ}

/-- `A^d - B^d ≤ d A^(d-1) (A - B)`. -/
lemma pow_sub_le {A B : ℝ} (hB : 0 ≤ B) (h : B ≤ A) (d : ℕ) :
    A ^ d - B ^ d ≤ d * A ^ (d-1) * (A - B) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hA : 0 ≤ A := hB.trans h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have e : A ^ k = A ^ (k-1) * A := by rw [← pow_succ]; congr 1; omega
    have h1 : B ^ k ≤ A ^ k := pow_le_pow_left₀ hB h k
    have h2 : A ^ (k+1) - B ^ (k+1) = A * (A ^ k - B ^ k) + B ^ k * (A - B) := by ring
    rw [h2, Nat.add_sub_cancel]
    push_cast
    have h3 := mul_le_mul_of_nonneg_left ih hA
    have h4 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)
    calc _ ≤ A * (k * A ^ (k-1) * (A - B)) + A ^ k * (A - B) := add_le_add h3 h4
      _ = _ := by rw [e]; ring

/-- The exponent of the recursion maps. -/
def expo (d : ℕ) (σ : ℝ) (s t : ℝ) : ℝ := (1 / (1 - s)) ^ d - σ * (t / (1 - t)) ^ d

lemma lam_fix (hd : 2 ≤ d) (hs1 : σ ≤ 1) (h0 : 0 < p) (h : p ≤ 1/16) :
    exp (-(lam d σ p * expo d σ p p)) = p := by
  have a := (pow_part hs1 h0 (by linarith) (show d ≠ 0 by omega)).ne'
  have e : 1 - p ≠ 0 := by linarith
  have : -(lam d σ p * expo d σ p p) = log p := by
    have e' : (1 - p) ^ d ≠ 0 := pow_ne_zero _ e
    unfold lam expo
    rw [div_pow, div_pow, one_pow]
    field_simp
  rw [this, exp_log h0]

lemma ratio_sub {s t : ℝ} (hst : s ≤ t) (ht : t < 1) : 1 / (1 - t) - 1 / (1 - s) ≤ (t - s) * (1 / (1 - t)) ^ 2 := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 - s := by linarith
  rw [show 1 / (1 - t) - 1 / (1 - s) = (t - s) * (1 / (1 - t)) * (1 / (1 - s)) by field_simp; ring,
    sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h1 (by linarith)) ?_
  have : 0 ≤ t - s := by linarith
  positivity

/-- Variation of the exponent. -/
lemma expo_sub (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) {l u ε : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1/10)
    (s t : ℝ) (hs : l ≤ s) (hst : s ≤ t) (htu : t ≤ u) (s' t' : ℝ) (hs' : l ≤ s') (hst' : s' ≤ t')
    (htu' : t' ≤ u) (e1 : t - s ≤ ε) (e2 : t' - s' ≤ ε) :
    expo d σ t s' - expo d σ s t' ≤ 11/10 * d * ε * (1 / (1 - u)) ^ (d+1) := by
  have hu1 : 0 < 1 - u := by linarith
  have hr : ∀ x, x ≤ u → 1 / (1 - x) ≤ 1 / (1 - u) := fun x hx =>
    one_div_le_one_div_of_le hu1 (by linarith)
  have hr0 : ∀ x, x ≤ u → 0 < 1 / (1 - x) := fun x hx => one_div_pos.mpr (by linarith)
  have hε : 0 ≤ ε := by linarith
  set A := 1 / (1 - u) with hA
  have A0 : 0 < A := hr0 u le_rfl
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  -- first part
  have p1 : (1 / (1 - t)) ^ d - (1 / (1 - s)) ^ d ≤ d * ε * A ^ (d+1) := by
    have h1 := pow_sub_le (hr0 s (hst.trans htu)).le (one_div_le_one_div_of_le (by linarith) (by linarith : 1 - t ≤ 1 - s)) d
    refine h1.trans ?_
    calc _ ≤ d * A ^ (d-1) * (ε * A ^ 2) := by
          have h3 := hr0 t htu
          gcongr
          · have := one_div_le_one_div_of_le (show 0 < 1 - t by linarith) (by linarith : 1 - t ≤ 1 - s)
            linarith
          · exact hr t htu
          · exact (ratio_sub hst (by linarith)).trans
              (mul_le_mul e1 (pow_le_pow_left₀ h3.le (hr t htu) 2) (by positivity) hε)
      _ = _ := by
        have : A ^ (d+1) = A ^ (d-1) * A ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
  have p2 : (t' / (1 - t')) ^ d - (s' / (1 - s')) ^ d ≤ d * ε * A ^ (d+1) / 10 := by
    have conv : ∀ x : ℝ, x < 1 → x / (1 - x) = 1 / (1 - x) - 1 := fun x hx => by
      have : 1 - x ≠ 0 := by linarith
      field_simp; ring
    have q0 : ∀ x : ℝ, 0 ≤ x → x ≤ u → 0 ≤ x / (1 - x) := fun x h1 h2 => div_nonneg h1 (by linarith)
    have hle : s' / (1 - s') ≤ t' / (1 - t') := by
      rw [conv _ (by linarith), conv _ (by linarith)]
      have := one_div_le_one_div_of_le (show 0 < 1 - t' by linarith) (by linarith : 1 - t' ≤ 1 - s')
      linarith
    have h1 := pow_sub_le (q0 s' (hl.trans hs') (hst'.trans htu')) hle d
    refine h1.trans ?_
    have h2 : (t' / (1 - t')) ^ (d-1) ≤ A ^ (d-1) / 10 := by
      have h3 : t' / (1 - t') ≤ A * (1/10) := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul (hr t' htu') (htu'.trans hu) (hl.trans (hs'.trans hst')) A0.le
      calc _ ≤ (A * (1/10)) ^ (d-1) := pow_le_pow_left₀ (q0 t' (hl.trans (hs'.trans hst')) htu') h3 _
        _ = A ^ (d-1) * (1/10) ^ (d-1) := mul_pow _ _ _
        _ ≤ A ^ (d-1) * (1/10) ^ 1 := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
            (by positivity)
        _ = _ := by ring
    have h4 : t' / (1 - t') - s' / (1 - s') ≤ ε * A ^ 2 := by
      rw [conv _ (by linarith), conv _ (by linarith)]
      have h5 := ratio_sub hst' (by linarith)
      have h6 := mul_le_mul e2 (pow_le_pow_left₀ (hr0 t' htu').le (hr t' htu') 2) (by positivity) hε
      linarith
    calc _ ≤ d * (A ^ (d-1) / 10) * (ε * A ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2 hd0) h4 (by linarith) (by positivity)
      _ = _ := by
        have : A ^ (d+1) = A ^ (d-1) * A ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
  have p3 : 0 ≤ (d:ℝ) * ε * A ^ (d+1) / 10 := by positivity
  unfold expo
  have p4 := mul_le_mul_of_nonneg_left p2 hs0
  have p5 := mul_le_of_le_one_left p3 hs1
  nlinarith

/-- Everything known about `p`. -/
structure Near (d : ℕ) (p : ℝ) : Prop where
  pos : 0 < p
  le : p ≤ 1/16
  big : 89/100 * ((d:ℝ)+1) ≤ -log p

namespace Near
variable (h : Near d p)
include h

lemma lt_one : p < 1 := by linarith [h.le]

lemma lam_le (hd : 2 ≤ d) (hs1 : σ ≤ 1) : lam d σ p ≤ -log p := by
  have a := pow_part hs1 h.pos h.lt_one (show d ≠ 0 by omega)
  have x0 : 0 ≤ -log p := by linarith [log_le_16 h.pos h.le]
  unfold lam
  rw [div_le_iff₀ a]
  refine mul_le_mul_of_nonneg_left ?_ x0
  have h1 : (1 - p) ^ d ≤ (1 - p) ^ 1 :=
    pow_le_pow_of_le_one (by linarith [h.le]) (by linarith [h.pos]) (by omega)
  have h2 : p ^ d ≤ p ^ 1 := pow_le_pow_of_le_one h.pos.le h.lt_one.le (by omega)
  have h3 : 0 < p ^ d := pow_pos h.pos _
  rw [pow_one] at h1 h2
  nlinarith

lemma exp_neg_lam (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) : exp (-lam d σ p) ≤ 1448/1000 * p := by
  have x0 : 0 ≤ -log p := by linarith [log_le_16 h.pos h.le]
  have h1 : -log p - 37/100 ≤ lam d σ p := by
    have a := pow_part hs1 h.pos h.lt_one (show d ≠ 0 by omega)
    have b := pow_part_le hs0 h.pos d
    have h2 : 1 - d * p ≤ (1 - p) ^ d := by
      have := one_add_mul_le_pow (show -2 ≤ -p by linarith [h.le]) d
      rw [← sub_eq_add_neg] at this
      linarith
    have h3 : -log p * (1 - d * p) ≤ -log p * (1 - p) ^ d := mul_le_mul_of_nonneg_left h2 x0
    have h4 : -log p * (1 - p) ^ d ≤ lam d σ p := by
      unfold lam
      refine le_div_self ?_ a b
      have : 0 ≤ 1 - p := by linarith [h.le]
      positivity
    have h5 := numbers h.pos h.le h.big
    linarith
  calc exp (-lam d σ p) ≤ exp (log p + 37/100) := exp_le_exp.mpr (by linarith)
    _ = p * exp (37/100) := by rw [exp_add, exp_log h.pos]
    _ ≤ p * (1448/1000) := by
      refine mul_le_mul_of_nonneg_left ?_ h.pos.le
      have := exp_bound' (x := 37/100) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    _ = _ := by ring

lemma size_le : ((d:ℝ)+1) * p ≤ 195/1000 := by
  have h1 := p_log_le h.pos h.le
  have h2 := mul_le_mul_of_nonneg_left h.big h.pos.le
  linarith

/-- `(1-u)^(-(d+1))` is bounded for `u ≤ 8p/5`. -/
lemma inv_pow_le {u : ℝ} (hu : u ≤ 8/5 * p) : (1 / (1 - u)) ^ (d+1) ≤ 146/100 := by
  have hu1 : u ≤ 1/10 := by linarith [h.le]
  have h1 : 1 - ((d:ℝ)+1) * u ≤ (1 - u) ^ (d+1) := by
    have := one_add_mul_le_pow (show -2 ≤ -u by linarith) (d+1)
    rw [← sub_eq_add_neg] at this
    push_cast at this
    linarith
  have h2 : ((d:ℝ)+1) * u ≤ 312/1000 := by
    have := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ d + 1 by positivity)
    linarith [h.size_le]
  rw [one_div, inv_pow, inv_le_comm₀ (pow_pos (by linarith) _) (by norm_num)]
  refine le_trans ?_ h1
  norm_num at h2 ⊢
  linarith

/-- The upper map without the use of `ε`. -/
lemma upper_crude (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) {l u : ℝ} (hl : 0 ≤ l) (hl1 : l < 1)
    (hu0 : 0 ≤ u) (hu : u ≤ 8/5 * p) :
    exp (-(lam d σ p * expo d σ l u)) ≤ 15/10 * p := by
  have hu1 : u ≤ 1/10 := by linarith [h.le]
  have lp := lam_pos (σ := σ) (show d ≠ 0 by omega) hs1 h.pos h.lt_one
  have h1 : 1 ≤ (1 / (1 - l)) ^ d := one_le_pow₀ (by
    rw [le_div_iff₀ (by linarith)]; linarith)
  have h2 : (u / (1 - u)) ^ d ≤ 16/9 * p * (1/9) := by
    have h3 : u / (1 - u) ≤ 16/9 * p := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [h.pos]
    have h4 : u / (1 - u) ≤ 1/9 := by linarith [h.le]
    have h5 : 0 ≤ u / (1 - u) := div_nonneg hu0 (by linarith)
    calc _ ≤ (u / (1 - u)) ^ 2 := pow_le_pow_of_le_one h5 (by linarith) hd
      _ = (u / (1 - u)) * (u / (1 - u)) := sq _
      _ ≤ _ := mul_le_mul h3 h4 h5 (by linarith [h.pos])
  have h2' : 0 ≤ (u / (1 - u)) ^ d := pow_nonneg (div_nonneg hu0 (by linarith)) _
  have h6 := h.lam_le (σ := σ) hd hs1
  have h7 := p_log_le h.pos h.le
  have h8 : lam d σ p * (16/9 * p * (1/9)) ≤ 35/1000 := by nlinarith [h.pos]
  have h9 : -(lam d σ p * expo d σ l u) ≤ -lam d σ p + 35/1000 := by
    unfold expo
    have h10 : σ * (u / (1 - u)) ^ d ≤ 16/9 * p * (1/9) := (mul_le_of_le_one_left h2' hs1).trans h2
    nlinarith
  calc _ ≤ exp (-lam d σ p + 35/1000) := exp_le_exp.mpr h9
    _ = exp (-lam d σ p) * exp (35/1000) := exp_add _ _
    _ ≤ (1448/1000 * p) * (10357/10000) := by
      refine mul_le_mul (h.exp_neg_lam hd hs0 hs1) ?_ (exp_pos _).le (by linarith [h.pos])
      have := exp_bound' (x := 35/1000) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    _ ≤ _ := by nlinarith [h.pos]

/-- The upper map contracts. -/
lemma upper_map (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) {l u ε : ℝ} (hl : 0 ≤ l) (hlp : l ≤ p)
    (hpu : p ≤ u) (hu : u ≤ 8/5 * p) (e1 : p - l ≤ ε) (e2 : u - p ≤ ε) :
    exp (-(lam d σ p * expo d σ l u)) ≤ p + 93/100 * ε := by
  have hu1 : u ≤ 1/10 := by linarith [h.le]
  have lp := lam_pos (σ := σ) (show d ≠ 0 by omega) hs1 h.pos h.lt_one
  set U := exp (-(lam d σ p * expo d σ l u)) with hU
  have U0 : 0 < U := exp_pos _
  have crude := h.upper_crude hd hs0 hs1 hl (by linarith [h.le]) (h.pos.le.trans hpu) hu
  have h1 := expo_sub hd hs0 hs1 hl hu1 l p le_rfl hlp hpu p u hlp hpu le_rfl e1 e2
  have h2 := h.inv_pow_le hu
  have hε : 0 ≤ ε := by linarith
  have h3 : U - p ≤ U * (lam d σ p * (expo d σ p p - expo d σ l u)) := by
    have h4 : p = U * exp (-(lam d σ p * (expo d σ p p - expo d σ l u))) := by
      conv_lhs => rw [← lam_fix hd hs1 h.pos h.le]
      rw [hU, ← exp_add]; congr 1; ring
    have h5 := add_one_le_exp (-(lam d σ p * (expo d σ p p - expo d σ l u)))
    nlinarith
  have h6 : expo d σ p p - expo d σ l u ≤ 11/10 * d * ε * (146/100) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h7 := h.lam_le (σ := σ) hd hs1
  have h8 := numbers h.pos h.le h.big
  have x0 : 0 ≤ -log p := lp.le.trans h7
  calc U ≤ p + U * (lam d σ p * (expo d σ p p - expo d σ l u)) := by linarith
    _ ≤ p + (15/10 * p) * (-log p * (11/10 * d * ε * (146/100))) := by
      refine add_le_add_right ((mul_le_mul_of_nonneg_left ?_ U0.le).trans
        (mul_le_mul_of_nonneg_right crude (by positivity))) p
      by_cases h9 : 0 ≤ expo d σ p p - expo d σ l u
      · exact mul_le_mul h7 h6 h9 x0
      · push Not at h9
        exact (mul_neg_of_pos_of_neg lp h9).le.trans (by positivity)
    _ = p + (-log p * d * p) * (ε * (15/10 * (11/10) * (146/100))) := by ring
    _ ≤ p + 37/100 * (ε * (15/10 * (11/10) * (146/100))) := by gcongr
    _ ≤ _ := by linarith

/-- The lower map contracts. -/
lemma lower_map (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) {l u ε : ℝ} (hl : 0 ≤ l) (hlp : l ≤ p)
    (hpu : p ≤ u) (hu : u ≤ 8/5 * p) (e1 : p - l ≤ ε) (e2 : u - p ≤ ε) :
    p - 93/100 * ε ≤ exp (-(lam d σ p * expo d σ u l)) := by
  have hu1 : u ≤ 1/10 := by linarith [h.le]
  have lp := lam_pos (σ := σ) (show d ≠ 0 by omega) hs1 h.pos h.lt_one
  have h1 := expo_sub hd hs0 hs1 hl hu1 p u hlp hpu le_rfl l p le_rfl hlp hpu e2 e1
  have h2 := h.inv_pow_le hu
  have hε : 0 ≤ ε := by linarith
  have h3 : p - exp (-(lam d σ p * expo d σ u l)) ≤
      p * (lam d σ p * (expo d σ u l - expo d σ p p)) := by
    have h4 : exp (-(lam d σ p * expo d σ u l)) =
        p * exp (-(lam d σ p * (expo d σ u l - expo d σ p p))) := by
      conv_rhs => rw [← lam_fix (σ := σ) hd hs1 h.pos h.le]
      rw [lam_fix hd hs1 h.pos h.le]
      conv_rhs => lhs; rw [← lam_fix (σ := σ) hd hs1 h.pos h.le]
      rw [← exp_add]; congr 1; ring
    have h5 := add_one_le_exp (-(lam d σ p * (expo d σ u l - expo d σ p p)))
    rw [h4]
    nlinarith [h.pos]
  have h6 : expo d σ u l - expo d σ p p ≤ 11/10 * d * ε * (146/100) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h7 := h.lam_le (σ := σ) hd hs1
  have h8 := numbers h.pos h.le h.big
  have x0 : 0 ≤ -log p := lp.le.trans h7
  have h9 : p * (lam d σ p * (expo d σ u l - expo d σ p p)) ≤ 93/100 * ε := by
    calc _ ≤ p * (-log p * (11/10 * d * ε * (146/100))) := by
          refine mul_le_mul_of_nonneg_left ?_ h.pos.le
          by_cases h9 : 0 ≤ expo d σ u l - expo d σ p p
          · exact mul_le_mul h7 h6 h9 x0
          · push Not at h9
            exact (mul_neg_of_pos_of_neg lp h9).le.trans (by positivity)
      _ = (-log p * d * p) * (ε * (11/10 * (146/100))) := by ring
      _ ≤ 37/100 * (ε * (11/10 * (146/100))) := by gcongr
      _ ≤ _ := by linarith
  linarith

end Near
end Covers
