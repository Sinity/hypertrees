/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Contract
import Covers.Cover

/-! For large `b` the probability that a row is uncovered is close to `p`, uniformly on compact ranges. -/
noncomputable section
namespace Covers
open Real Set Filter Topology

lemma exp_le_pow {y : ℝ} (hy : 0 ≤ y) {b : ℕ} (hb : 0 < b) (k : ℕ) :
    exp (k * (y / (b + y))) ≤ (1 + y / b) ^ k := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  rw [exp_nat_mul]
  refine pow_le_pow_left₀ (exp_pos _).le ?_ k
  have h1 := one_sub_le_exp_neg (y / (b + y))
  have h2 : 1 - y / (b + y) = b / (b + y) := by field_simp; ring
  have h3 : 0 < b / (b + y) := by positivity
  rw [h2, exp_neg, le_inv_comm₀ h3 (exp_pos _)] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- `(1+y/b)^(b-m)` is close to `exp y`, uniformly for bounded `y`. -/
lemma pow_lower (Y : ℝ) (m : ℕ) {η : ℝ} (hη : 0 < η) : ∃ b₀ : ℕ, 0 < b₀ ∧ ∀ b ≥ b₀, ∀ y : ℝ, 0 ≤ y →
    y ≤ Y → exp y ≤ (1 + η) * (1 + y / b) ^ (b - m) := by
  have l0 : 0 < log (1 + η) := log_pos (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_ge (Y * (m + Y) / log (1 + η))
  refine ⟨max (N + 1) m, by positivity, fun b hb y hy hY => ?_⟩
  have hb1 : N + 1 ≤ b := (le_max_left _ _).trans hb
  have hbm : m ≤ b := (le_max_right _ _).trans hb
  have b0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbN : (N:ℝ) ≤ b := by exact_mod_cast (by omega : N ≤ b)
  have h1 := exp_le_pow hy (show 0 < b by omega) (b - m)
  calc exp y ≤ exp (log (1 + η) + (b - m : ℕ) * (y / (b + y))) := by
        refine exp_le_exp.mpr ?_
        rw [Nat.cast_sub hbm]
        have h2 : y - ((b:ℝ) - m) * (y / (b + y)) = y * (m + y) / (b + y) := by field_simp; ring
        have h3 : y * (m + y) / (b + y) ≤ log (1 + η) := by
          rw [div_le_iff₀ (by positivity)]
          have h4 : Y * (m + Y) ≤ log (1 + η) * b := by
            have := (div_le_iff₀ l0).mp (hN.trans hbN)
            linarith
          have h5 : y * (m + y) ≤ Y * (m + Y) := by gcongr; linarith
          nlinarith
        linarith
    _ = (1 + η) * exp ((b - m : ℕ) * (y / (b + y))) := by
        rw [exp_add, exp_log (by linarith)]
    _ ≤ _ := by gcongr

lemma pow_upper {y : ℝ} (hy : 0 ≤ y) {b : ℕ} (hb : 0 < b) : (1 + y / b) ^ b ≤ exp y := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have h1 : 1 + y / b ≤ exp (y / b) := by linarith [add_one_le_exp (y / b)]
  calc _ ≤ exp (y / b) ^ b := pow_le_pow_left₀ (by positivity) h1 _
    _ = exp y := by rw [← exp_nat_mul]; congr 1; field_simp

variable {R E : Type} [Fintype R] [Fintype E] {b d : ℕ} {G : Host R E (d+1) b} {θ : ℝ}

lemma Low.weaken {Z} (w : Weight G θ Z) {m : ℕ} {l l' : ℝ} (h : Low G Z m l) (hl : l' ≤ l) : Low G Z m l' :=
  fun H Y g i hi => (h H Y g i hi).trans (mul_le_mul_of_nonneg_right (by linarith) (w.nonneg _ _))
lemma Up.weaken {Z} (w : Weight G θ Z) {m : ℕ} {l l' : ℝ} (h : Up G Z m l) (hl : l ≤ l') : Up G Z m l' :=
  fun H Y g i hi => (mul_le_mul_of_nonneg_right (by linarith) (w.nonneg _ _)).trans (h H Y g i hi)

/-- A compact range of `p`. -/
structure Range (d : ℕ) (lo hi : ℝ) : Prop where
  pos : 0 < lo
  near : ∀ p, lo ≤ p → p ≤ hi → Near d p

variable {lo hi : ℝ}

/-- Lower bounds within `ε`, uniformly for large `b`. -/
def LowAt (d : ℕ) (lo hi ε : ℝ) : Prop := ∀ m : ℕ, ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (R E : Type) [Fintype R]
  [Fintype E] (G : Host R E (d+1) b) (p : ℝ), lo ≤ p → p ≤ hi →
  Low G (covZ G (lam d 0 p / b)) m (max 0 (p - ε))

def UpAt (d : ℕ) (lo hi ε : ℝ) : Prop := ∀ m : ℕ, ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (R E : Type) [Fintype R]
  [Fintype E] (G : Host R E (d+1) b) (p : ℝ), lo ≤ p → p ≤ hi →
  Up G (covZ G (lam d 0 p / b)) m (min (p + ε) (8/5 * p))

lemma theta_nonneg (hd : 2 ≤ d) {p : ℝ} (h : Near d p) (b : ℕ) : 0 ≤ lam d 0 p / b :=
  div_nonneg (lam_pos (by omega) zero_le_one h.pos h.lt_one).le (Nat.cast_nonneg _)

lemma low_start (hd : 2 ≤ d) (r : Range d lo hi) : LowAt d lo hi 1 := by
  refine fun m => ⟨0, fun b _ R E _ _ G p h1 h2 => ?_⟩
  have h := r.near p h1 h2
  rw [max_eq_left (by linarith [h.lt_one])]
  exact cov_low_zero (theta_nonneg hd h b) m

lemma low_to_up (hd : 2 ≤ d) (r : Range d lo hi) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (h : LowAt d lo hi ε) : UpAt d lo hi (19/20 * ε) := by
  intro m
  obtain ⟨b₁, H⟩ := h (m+1+d)
  obtain ⟨b₂, b2, hb2⟩ := pow_lower (-log lo * (146/100)) m (show 0 < ε/100 by linarith)
  refine ⟨max b₁ b₂, fun b hb R E _ _ G p h3 h4 => ?_⟩
  have n := r.near p h3 h4
  have b0 : 0 < b := b2.trans_le ((le_max_right _ _).trans hb)
  have low := H b ((le_max_left _ _).trans hb) R E G p h3 h4
  have th := theta_nonneg hd n b
  have lp := lam_pos (σ := 0) (show d ≠ 0 by omega) zero_le_one n.pos n.lt_one
  set l := max 0 (p - ε) with hl
  have l0 : 0 ≤ l := le_max_left _ _
  have lp' : l ≤ p := max_le n.pos.le (by linarith)
  have l1 : l < 1 := lp'.trans_lt n.lt_one
  have up := cov_up th l1 low
  refine Up.weaken (cov_weight th) up ?_
  have A0 : 0 < (1 - l) ^ d := pow_pos (by linarith) _
  set y := lam d 0 p / (1 - l) ^ d with hy
  have y0 : 0 ≤ y := by positivity
  have hx := n.lam_le (σ := 0) hd zero_le_one
  have yY : y ≤ -log lo * (146/100) := by
    have h5 : (1 / (1 - l)) ^ d ≤ 146/100 := by
      refine le_trans ?_ (n.inv_pow_le (u := l) (by linarith [n.pos]))
      exact pow_le_pow_right₀ (by rw [le_div_iff₀ (by linarith)]; linarith) (Nat.le_succ d)
    have h6 : -log p ≤ -log lo := by linarith [log_le_log r.pos h3]
    calc y = lam d 0 p * (1 / (1 - l)) ^ d := by rw [hy, one_div, inv_pow]; rfl
      _ ≤ _ := mul_le_mul (hx.trans h6) h5 (by positivity) (lp.le.trans (hx.trans h6))
  have key := hb2 b ((le_max_right _ _).trans hb) y y0 yY
  have e1 : 1 + lam d 0 p / b / (1 - l) ^ d = 1 + y / b := by rw [hy]; field_simp
  rw [e1]
  have q0 : 0 < (1 + y / b) ^ (b - m) := by positivity
  have h7 : ((1 + y / b) ^ (b - m))⁻¹ ≤ (1 + ε/100) * exp (-y) := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ q0]
    have := mul_le_mul_of_nonneg_right key (inv_pos.mpr (exp_pos y)).le
    rw [mul_inv_cancel₀ (exp_pos y).ne'] at this
    linarith
  have e2 : -y = -(lam d 0 p * expo d 0 l p) := by
    rw [hy]; unfold expo; rw [one_div, inv_pow]; ring
  have e2' : exp (-y) = exp (-(lam d 0 p * expo d 0 l p)) := by rw [e2]
  have c1 := n.upper_crude (σ := 0) hd le_rfl zero_le_one l0 l1 n.pos.le (by linarith [n.pos])
  have c2 := n.upper_map (σ := 0) hd le_rfl zero_le_one l0 lp' le_rfl (by linarith [n.pos])
    (show p - l ≤ ε by linarith [le_max_right 0 (p - ε)]) (by linarith : p - p ≤ ε)
  rw [← e2'] at c1 c2
  refine h7.trans (le_min ?_ ?_)
  · nlinarith [n.le, n.pos, exp_pos (-y)]
  · nlinarith [n.pos, exp_pos (-y)]

lemma up_to_low (hd : 2 ≤ d) (r : Range d lo hi) {ε : ℝ} (h0 : 0 < ε)
    (h : UpAt d lo hi ε) : LowAt d lo hi ε := by
  intro m
  obtain ⟨b₁, H⟩ := h (m+1+d)
  refine ⟨max b₁ 1, fun b hb R E _ _ G p h3 h4 => ?_⟩
  have n := r.near p h3 h4
  have b0 : 0 < b := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hb)
  have up := H b ((le_max_left _ _).trans hb) R E G p h3 h4
  have th := theta_nonneg hd n b
  have lp := lam_pos (σ := 0) (show d ≠ 0 by omega) zero_le_one n.pos n.lt_one
  set u := min (p + ε) (8/5 * p) with hu
  have pu : p ≤ u := le_min (by linarith) (by linarith [n.pos])
  have u8 : u ≤ 8/5 * p := min_le_right _ _
  have u1 : u < 1 := by linarith [n.le]
  have low := cov_low th (n.pos.le.trans pu) u1 up
  refine Low.weaken (cov_weight th) low ?_
  have A0 : 0 < (1 - u) ^ d := pow_pos (by linarith) _
  set y := lam d 0 p / (1 - u) ^ d with hy
  have y0 : 0 ≤ y := by positivity
  have e1 : 1 + lam d 0 p / b / (1 - u) ^ d = 1 + y / b := by rw [hy]; field_simp
  rw [e1]
  have h7 : exp (-y) ≤ ((1 + y / b) ^ b)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (pow_upper y0 b0)
  have e2 : -y = -(lam d 0 p * expo d 0 u p) := by
    rw [hy]; unfold expo; rw [one_div, inv_pow]; ring
  have c := n.lower_map (σ := 0) hd le_rfl zero_le_one n.pos.le le_rfl pu u8
    (by linarith : p - p ≤ ε) (show u - p ≤ ε by linarith [min_le_left (p + ε) (8/5 * p)])
  rw [← e2] at c
  refine le_trans ?_ h7
  exact max_le (exp_pos _).le (by linarith)

lemma LowAt.mono (hd : 2 ≤ d) (r : Range d lo hi) {ε ε' : ℝ} (h : LowAt d lo hi ε) (he : ε ≤ ε') : LowAt d lo hi ε' := by
  intro m
  obtain ⟨b₀, H⟩ := h m
  refine ⟨b₀, fun b hb R E _ _ G p h1 h2 => ?_⟩
  exact Low.weaken (cov_weight (theta_nonneg hd (r.near p h1 h2) b)) (H b hb R E G p h1 h2)
    (max_le_max le_rfl (by linarith))

theorem low_all (hd : 2 ≤ d) (r : Range d lo hi) {ε : ℝ} (h0 : 0 < ε) : LowAt d lo hi ε := by
  have it : ∀ k : ℕ, LowAt d lo hi ((19/20) ^ k) := by
    intro k
    induction k with
    | zero => simpa using low_start hd r
    | succ k ih =>
      rw [pow_succ']
      exact up_to_low hd r (by positivity) (low_to_up hd r (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) ih)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h0 (show (19/20:ℝ) < 1 by norm_num)
  exact (it k).mono hd r hk.le

theorem up_all (hd : 2 ≤ d) (r : Range d lo hi) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : UpAt d lo hi ε := by
  intro m
  obtain ⟨b₀, H⟩ := low_to_up hd r h0 h1 (low_all hd r h0) m
  refine ⟨b₀, fun b hb R E _ _ G p h1 h2 => ?_⟩
  exact Up.weaken (cov_weight (theta_nonneg hd (r.near p h1 h2) b)) (H b hb R E G p h1 h2)
    (min_le_min (by linarith) le_rfl)

end Covers
