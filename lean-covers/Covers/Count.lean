/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Mass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Some size slightly below `D` carries the weight, and the family can be filled up to size `s`. -/
noncomputable section
namespace Covers
open Real Set Filter Topology
open scoped Classical

lemma log_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, log (2 * ((D:ℝ) + 1)) ≤ ε * D := by
  have h1 : Tendsto (fun D : ℕ => 2 * ((D:ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  have h2 := (isLittleO_log_id_atTop.comp_tendsto h1).bound (show 0 < ε / 4 by positivity)
  filter_upwards [h2, eventually_ge_atTop 1] with D h hD
  simp only [Function.comp, id, norm_eq_abs] at h
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  rw [abs_of_nonneg (show 0 ≤ 2 * ((D:ℝ)+1) by positivity)] at h
  have := (le_abs_self _).trans h
  nlinarith

variable {d : ℕ} {σ : ℝ}

/-- One host: the window and its share of the weight. -/
lemma mass_window {E : Type} [Fintype E] {P : Finset E → Prop} {D : ℕ} {b L₁ L₂ L₃ m₁ m₃ δ : ℝ} (b0 : 0 < b)
    (l3 : 0 < L₃) (l23 : L₃ < L₂) (l12 : L₂ < L₁) (hP : ∃ S, P S) (hm1 : m₁ + 2 * δ ≤ 1)
    (g2 : exp (-(log (L₁ / L₂) * δ * D)) ≤ 1/4) (g3 : exp (-(log (L₂ / L₃) * δ * D)) ≤ 1/4)
    (a1 : MF P (L₁ / b) ≤ D * (m₁ + δ) * ZF P (L₁ / b))
    (a3 : D * (m₃ - δ) * ZF P (L₃ / b) ≤ MF P (L₃ / b)) :
    ∃ m : ℕ, (m₃ - 2 * δ) * D ≤ m ∧ (m:ℝ) ≤ (m₁ + 2 * δ) * D ∧
      ZF P (L₂ / b) ≤ 2 * (D + 1) * (NF P m * (L₂ / b) ^ m) := by
  have l2 := l3.trans l23
  have l1 := l2.trans l12
  have t1 : 0 < log (L₁ / L₂) := log_pos ((one_lt_div l2).mpr l12)
  have t3 : 0 < log (L₂ / L₃) := log_pos ((one_lt_div l3).mpr l23)
  have T1 : 0 < L₁ / b := div_pos l1 b0
  have T2 : 0 < L₂ / b := div_pos l2 b0
  have T3 : 0 < L₃ / b := div_pos l3 b0
  have D0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have Z2 : 0 < ZF P (L₂ / b) := ZF_pos T2 hP
  have r1 : L₁ / b / (L₂ / b) = L₁ / L₂ := by field_simp
  have r3 : log (L₃ / b / (L₂ / b)) = -log (L₂ / L₃) := by
    rw [← log_inv]; congr 1; field_simp
  have up := tail_le (P := P) T2 T1 (m := D * (m₁ + δ)) (y := (m₁ + 2 * δ) * D) (by
    rw [r1, mul_assoc]; exact mul_le_mul_of_nonneg_left a1 t1.le)
  have dn := tail_le (P := P) T2 T3 (m := D * (m₃ - δ)) (y := (m₃ - 2 * δ) * D) (by
    rw [r3, mul_assoc, neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left a3 t3.le))
  rw [r1, show log (L₁ / L₂) * ((m₁ + 2 * δ) * D - D * (m₁ + δ)) = log (L₁ / L₂) * δ * D by ring] at up
  rw [r3, show -log (L₂ / L₃) * ((m₃ - 2 * δ) * D - D * (m₃ - δ)) = log (L₂ / L₃) * δ * D by ring] at dn
  simp only [mul_le_mul_iff_right₀ t1] at up
  simp only [neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ t3] at dn
  refine window (P := P) (N := D) T2 (mul_le_of_le_one_left D0 hm1) Z2 (up.trans ?_) (dn.trans ?_)
  · linarith [mul_le_mul_of_nonneg_left g2 Z2.le]
  · linarith [mul_le_mul_of_nonneg_left g3 Z2.le]

/-- One host: the logarithm of the share. -/
lemma mass_log {E : Type} [Fintype E] {P : Finset E → Prop} {D m : ℕ} {b L e s0 s2 l0 Ln : ℝ} (b0 : 0 < b)
    (L0 : 0 < L) (hP : ∃ S, P S)
    (hw : ZF P (L / b) ≤ 2 * (D + 1) * (NF P m * (L / b) ^ m))
    (g1 : log (2 * ((D:ℝ) + 1)) ≤ e * D) (hz : D * (s2 - e) ≤ log (ZF P (L / b)))
    (hm : (1 - 3 * e) * D ≤ m) (hm' : (m:ℝ) ≤ D) (f2 : s0 - e ≤ s2) (f3 : log L ≤ l0 + e) (f4 : |log L| ≤ Ln) :
    0 < NF P m ∧ m * log b + D * (s0 - l0 - e * (4 + 3 * Ln)) ≤ log (NF P m) := by
  have T2 : 0 < L / b := div_pos L0 b0
  have D0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have Z2 : 0 < ZF P (L / b) := ZF_pos T2 hP
  have N0 : 0 < NF P m := by
    by_contra h
    have : NF P m = 0 := by omega
    rw [this] at hw
    simp only [Nat.cast_zero, zero_mul, mul_zero] at hw
    linarith
  have N0' : (0:ℝ) < NF P m := by exact_mod_cast N0
  refine ⟨N0, ?_⟩
  have k1 := log_le_log Z2 hw
  rw [log_mul (by positivity) (by positivity), log_mul N0'.ne' (by positivity), log_pow,
    log_div L0.ne' b0.ne'] at k1
  have k3 : (m:ℝ) * log L ≤ D * log L + 3 * e * D * Ln := by
    have h1 : (D:ℝ) - m ≤ 3 * e * D := by linarith
    have h2 : ((D:ℝ) - m) * -log L ≤ ((D:ℝ) - m) * Ln :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans f4) (by linarith)
    have h3 : ((D:ℝ) - m) * Ln ≤ 3 * e * D * Ln :=
      mul_le_mul_of_nonneg_right h1 ((abs_nonneg _).trans f4)
    linarith
  have k4 := mul_le_mul_of_nonneg_left f2 D0
  have k5 := mul_le_mul_of_nonneg_left f3 D0
  linarith

/-- Almost all of the weight sits on sizes slightly below `D`. -/
theorem mass (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) {q hi : ℝ} (hq0 : 0 < q) (hqh : q < hi)
    (hhi : hi ≤ 1/16) (mq : mu d σ q = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₁ p₂ p₃, q < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ ≤ hi ∧ ∃ δ > 0, ∃ y < 1, ∃ D₀ : ℕ,
    ∀ (E : Type) [Fintype E] (P : Finset E → Prop) (b D : ℕ), 0 < b → D₀ ≤ D → (∃ S, P S) →
      MF P (lam d σ p₁ / b) ≤ D * (mu d σ p₁ + δ) * ZF P (lam d σ p₁ / b) →
      D * (mu d σ p₃ - δ) * ZF P (lam d σ p₃ / b) ≤ MF P (lam d σ p₃ / b) →
      D * (psi d σ p₂ - δ) ≤ log (ZF P (lam d σ p₂ / b)) →
      ∃ m : ℕ, (1 - ε) * D ≤ m ∧ (m:ℝ) ≤ y * D ∧ 0 < NF P m ∧
        m * log b + D * (psi d σ q - log (lam d σ q) - ε) ≤ log (NF P m) := by
  have dn : d ≠ 0 := by omega
  have q1 : q < 1 := by linarith
  have lq := lam_pos (σ := σ) dn hs1 hq0 q1
  obtain ⟨Ln, hLn⟩ : ∃ Ln, Ln = |log (lam d σ q)| + 1 := ⟨_, rfl⟩
  have Ln1 : 1 ≤ Ln := by rw [hLn]; linarith [abs_nonneg (log (lam d σ q))]
  obtain ⟨e, e0, e1, e2⟩ : ∃ e > 0, e ≤ 1 ∧ e * (4 + 3 * Ln) ≤ ε := by
    refine ⟨min (ε / (4 + 3 * Ln)) 1, lt_min (by positivity) one_pos, min_le_right _ _, ?_⟩
    have := min_le_left (ε / (4 + 3 * Ln)) 1
    rwa [le_div_iff₀ (by positivity)] at this
  have c1 : ∀ᶠ p in 𝓝 q, |mu d σ p - 1| < e := by
    have h := (hasDeriv_mu dn hs1 hq0 q1).continuousAt
    rw [Metric.continuousAt_iff'] at h
    simpa [dist_eq, mq] using h e e0
  have c2 : ∀ᶠ p in 𝓝 q, |psi d σ p - psi d σ q| < e := by
    have h := (hasDeriv_psi dn hs1 hq0 q1).continuousAt
    rw [Metric.continuousAt_iff'] at h
    simpa [dist_eq] using h e e0
  have c3 : ∀ᶠ p in 𝓝 q, |log (lam d σ p) - log (lam d σ q)| < e := by
    have h := ((hasDeriv_lam dn hs1 hq0 q1).continuousAt).log lq.ne'
    rw [Metric.continuousAt_iff'] at h
    simpa [dist_eq] using h e e0
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp (c1.and (c2.and c3))
  obtain ⟨w, w0, wr, wh⟩ : ∃ w > 0, w < r ∧ q + w < hi := by
    have h0 : 0 < min r (hi - q) := lt_min r0 (by linarith)
    exact ⟨min r (hi - q) / 2, by positivity, by linarith [min_le_left r (hi - q)],
      by linarith [min_le_right r (hi - q)]⟩
  have hr' : ∀ p, q ≤ p → p ≤ q + w → |mu d σ p - 1| < e ∧ |psi d σ p - psi d σ q| < e ∧
      |log (lam d σ p) - log (lam d σ q)| < e := fun p h1 h2 => hr (by
    rw [dist_eq, abs_of_nonneg (by linarith)]; linarith)
  obtain ⟨p₁, p₂, p₃, o1, o2, o3, o4⟩ : ∃ p₁ p₂ p₃, q < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ = q + w :=
    ⟨q + w/3, q + 2*w/3, q + w, by linarith, by linarith, by linarith, rfl⟩
  have m1 : p₁ ∈ Ioc (0:ℝ) (1/16) := ⟨by linarith, by linarith⟩
  have m2 : p₂ ∈ Ioc (0:ℝ) (1/16) := ⟨by linarith, by linarith⟩
  have m3 : p₃ ∈ Ioc (0:ℝ) (1/16) := ⟨by linarith, by linarith⟩
  have mq' : q ∈ Ioc (0:ℝ) (1/16) := ⟨hq0, by linarith⟩
  have mu1 : mu d σ p₁ < 1 := mq ▸ mu_anti hd hs0 hs1 mq' m1 o1
  have L2 := lam_pos (σ := σ) dn hs1 m2.1 (by linarith [m2.2])
  have L3 := lam_pos (σ := σ) dn hs1 m3.1 (by linarith [m3.2])
  have L12 : lam d σ p₂ < lam d σ p₁ := lam_anti hd hs0 hs1 m1 m2 o2
  have L23 : lam d σ p₃ < lam d σ p₂ := lam_anti hd hs0 hs1 m2 m3 o3
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ > 0, δ ≤ e ∧ δ ≤ (1 - mu d σ p₁) / 4 :=
    ⟨min e ((1 - mu d σ p₁) / 4), lt_min e0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have t1 : 0 < log (lam d σ p₁ / lam d σ p₂) := log_pos ((one_lt_div L2).mpr L12)
  have t3 : 0 < log (lam d σ p₂ / lam d σ p₃) := log_pos ((one_lt_div L3).mpr L23)
  have big : ∀ c : ℝ, 0 < c → ∀ᶠ D : ℕ in atTop, exp (-(c * D)) ≤ 1/4 := by
    intro c hc
    have h1 : Tendsto (fun D : ℕ => c * (D:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    exact (tendsto_exp_neg_atTop_nhds_zero.comp h1).eventually_le_const (by norm_num)
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp ((log_small e0).and ((big _ (mul_pos t1 d0)).and
    (big _ (mul_pos t3 d0))))
  refine ⟨p₁, p₂, p₃, o1, o2, o3, by linarith, δ, d0, mu d σ p₁ + 2 * δ, by linarith, D₀, ?_⟩
  intro E _ P b D hb hD hP a1 a3 a2
  obtain ⟨g1, g2, g3⟩ := hD₀ D hD
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have D0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  obtain ⟨m, hm1, hm2, hm3⟩ := mass_window b0 L3 L23 L12 hP (by linarith) g2 g3 a1 a3
  have f1 := (hr' p₃ (by linarith) (by linarith)).1
  obtain ⟨-, f2, f3⟩ := hr' p₂ (by linarith) (by linarith)
  have k2 : |log (lam d σ p₂)| ≤ Ln := by
    have := abs_add_le (log (lam d σ q)) (log (lam d σ p₂) - log (lam d σ q))
    rw [add_sub_cancel] at this
    rw [hLn]; linarith
  rw [abs_lt] at f1 f2 f3
  have hm4 : (1 - 3 * e) * D ≤ m := (mul_le_mul_of_nonneg_right (by linarith) D0).trans hm1
  have hm5 : (m:ℝ) ≤ D := hm2.trans (mul_le_of_le_one_left D0 (by linarith))
  have hz : D * (psi d σ p₂ - e) ≤ log (ZF P (lam d σ p₂ / b)) :=
    (mul_le_mul_of_nonneg_left (by linarith) D0).trans a2
  have f2' : psi d σ q - e ≤ psi d σ p₂ := by linarith
  have f3' : log (lam d σ p₂) ≤ log (lam d σ q) + e := by linarith
  obtain ⟨N0, fin⟩ := mass_log b0 L2 hP hm3 g1 hz hm4 hm5 f2' f3' k2
  refine ⟨m, ?_, hm2, N0, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ D0) hm4
    have : e * 3 ≤ e * (4 + 3 * Ln) := mul_le_mul_of_nonneg_left (by linarith) e0.le
    linarith
  · have := mul_le_mul_of_nonneg_left e2 D0
    linarith

/-- The logarithmic form of filling. -/
lemma fill_log {E : Type} [Fintype E] {P : Finset E → Prop} (up : ∀ S T, S ⊆ T → P S → P T)
    {b a D m s : ℕ} (ha : 0 < a) (hM : Fintype.card E * a = D * b) (hb : 4 * a ≤ b) (hms : m ≤ s) (hs : s ≤ 2 * D)
    (hm : 0 < NF P m) :
    0 < NF P s ∧ log (NF P m) + ((s:ℝ) - m) * (log b - log (4 * a)) ≤ log (NF P s) := by
  rcases hms.eq_or_lt with rfl | hlt
  · exact ⟨hm, by simp⟩
  set M := Fintype.card E with hMd
  set r := s - m with hr
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have b0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have s0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hMr : (M:ℝ) * a = D * b := by exact_mod_cast hM
  have hsD : (s:ℝ) ≤ 2 * D := by exact_mod_cast hs
  have hb' : 4 * (a:ℝ) ≤ b := by exact_mod_cast hb
  have big : (s:ℝ) * (b / (4 * a)) ≤ M - s := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have sM : s ≤ M := by
    have : (s:ℝ) ≤ M := by
      have : 0 ≤ (s:ℝ) * (b / (4 * a)) := by positivity
      linarith
    exact_mod_cast this
  have h1 := fill_count up hms
  rw [← hr] at h1
  have h2 : ((M - m + 1 - r : ℕ) : ℝ) ^ r ≤ r.factorial * (M - m).choose r := Nat.pow_sub_le_descFactorial (M - m) r |> fun h => by
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h; exact_mod_cast h
  have h3 : (r.factorial : ℝ) * s.choose m ≤ (s:ℝ) ^ r := by
    have h := Nat.descFactorial_le_pow s r
    rw [Nat.descFactorial_eq_factorial_mul_choose, hr, Nat.choose_symm hms] at h
    exact_mod_cast h
  have h4 : (NF P m : ℝ) * ((M - m).choose r) ≤ NF P s * s.choose m := by exact_mod_cast h1
  have h5 : (s:ℝ) * (b / (4 * a)) ≤ ((M - m + 1 - r : ℕ) : ℝ) := by
    have : M - m + 1 - r = M - s + 1 := by omega
    rw [this]; push_cast [Nat.cast_sub sM]; linarith
  have N0 : (0:ℝ) < NF P m := by exact_mod_cast hm
  have h6 : (NF P m : ℝ) * (b / (4 * a)) ^ r ≤ NF P s := by
    have h7 : ((s:ℝ) * (b / (4 * a))) ^ r ≤ r.factorial * (M - m).choose r :=
      (pow_le_pow_left₀ (by positivity) h5 r).trans h2
    rw [mul_pow] at h7
    have sr : 0 < (s:ℝ) ^ r := pow_pos s0 r
    have fr : (0:ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
    have h8 : (NF P m : ℝ) * ((s:ℝ) ^ r * (b / (4 * a)) ^ r) ≤ NF P s * (s:ℝ) ^ r := by
      calc _ ≤ (NF P m : ℝ) * (r.factorial * (M - m).choose r) := by gcongr
        _ = r.factorial * ((NF P m : ℝ) * (M - m).choose r) := by ring
        _ ≤ r.factorial * (NF P s * s.choose m) := by gcongr
        _ = NF P s * (r.factorial * s.choose m) := by ring
        _ ≤ _ := by gcongr
    have h9 : (s:ℝ) ^ r * ((NF P m : ℝ) * (b / (4 * a)) ^ r) ≤ (s:ℝ) ^ r * NF P s := by linarith
    exact le_of_mul_le_mul_left h9 sr
  have q0 : 0 < (NF P m : ℝ) * (b / (4 * a)) ^ r := by positivity
  refine ⟨by exact_mod_cast q0.trans_le h6, ?_⟩
  have h10 := log_le_log q0 h6
  rw [log_mul N0.ne' (by positivity), log_pow, log_div b0.ne' (by positivity)] at h10
  rwa [hr, Nat.cast_sub hms] at h10

end Covers
