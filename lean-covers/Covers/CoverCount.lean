/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.CoverStart

/-! The number of covers of a linear regular host, up to a factor `e^{o(D)}`. -/
noncomputable section
namespace Covers
open Real Set Filter Topology
open scoped Classical

variable {d : ℕ} {σ : ℝ}

lemma near_of_mu (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) {p : ℝ} (h0 : 0 < p) (h : p ≤ 1/16)
    (hm : 24/25 ≤ mu d σ p) : Near d p := by
  refine ⟨h0, h, ?_⟩
  have a := pow_part_ge hs1 h0 h hd
  have b := pow_part_ge hs1 h0 h (k := d+1) (by omega)
  have b' := pow_part_le hs0 h0 (d+1)
  have x0 : 0 ≤ -log p := by linarith [log_le_16 h0 h]
  have d1 : (0:ℝ) < d + 1 := by positivity
  have p1 : 0 < 1 - p := by linarith
  unfold mu at hm
  rw [le_div_iff₀ (by positivity)] at hm
  have h1 : -log p * (1 - σ * p ^ (d+1)) ≤ -log p := mul_le_of_le_one_right x0 b'
  have h2 : ((d:ℝ)+1) * (15/16) * (255/256) ≤ (d+1) * (1 - p) * (1 - σ * p ^ d) := by
    gcongr; linarith
  linarith

/-- The point `q = p_σ` and a range to the right of it where all bounds hold. -/
theorem exists_range (hd : 2 ≤ d) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1) :
    ∃ q hi : ℝ, 0 < q ∧ q < hi ∧ hi ≤ 1/16 ∧ mu d σ q = 1 ∧
      (∀ p ∈ Ioc (0:ℝ) (1/16), p ≠ q → FF d σ q < FF d σ p) ∧ ∀ p, 0 < p → p ≤ hi → Near d p := by
  obtain ⟨q, ⟨q0, q1⟩, mq, mn⟩ := exists_point hd hs0 hs1
  have c1 : ∀ᶠ p in 𝓝 q, 24/25 < mu d σ p :=
    (hasDeriv_mu (by omega) hs1 q0 (by linarith)).continuousAt.eventually (lt_mem_nhds (by rw [mq]; norm_num))
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp c1
  obtain ⟨w, w0, wr, wh⟩ : ∃ w > 0, w < r ∧ q + w < 1/16 := by
    have h0 : 0 < min r (1/16 - q) := lt_min r0 (by linarith)
    exact ⟨min r (1/16 - q) / 2, by positivity, by linarith [min_le_left r (1/16 - q)],
      by linarith [min_le_right r (1/16 - q)]⟩
  have hm : 24/25 < mu d σ (q + w) := hr (by rw [dist_eq]; rw [add_sub_cancel_left, abs_of_pos w0]; exact wr)
  refine ⟨q, q + w, q0, by linarith, wh.le, mq, mn, fun p p0 hp => ?_⟩
  refine near_of_mu hd hs0 hs1 p0 (by linarith) (hm.le.trans ?_)
  exact (mu_anti hd hs0 hs1).antitoneOn ⟨p0, by linarith⟩ ⟨by linarith, wh.le⟩ hp

lemma cov_exists {R E : Type} [Fintype R] [Fintype E] {a b : ℕ} (G : Host R E a b) (hb : 0 < b) :
    ∃ S, Cov G ∅ S := by
  refine ⟨Finset.univ, fun i _ => ?_⟩
  have : 0 < (G.star i).card := by rw [star_card]; exact hb
  obtain ⟨e, he⟩ := Finset.card_pos.mp this
  exact ⟨e, Finset.mem_univ _, mem_star.mp he⟩

/-- `log Z` for covers, uniformly on compact ranges. -/
theorem cov_logZ (hd : 2 ≤ d) {p₀ hi : ℝ} (h0 : 0 < p₀) (hh : p₀ ≤ hi) (near : ∀ p, 0 < p → p ≤ hi → Near d p)
    {δ : ℝ} (hδ : 0 < δ) : ∃ b₀ : ℕ, 0 < b₀ ∧ ∀ b ≥ b₀, ∀ (R E : Type) [Fintype R] [Fintype E]
    (G : Host R E (d+1) b) (p : ℝ), p₀ ≤ p → p ≤ hi →
      |log (ZF (Cov G ∅) (lam d 0 p / b)) - Fintype.card R * psi d 0 p| ≤ δ * Fintype.card R := by
  obtain ⟨x, x0, hx⟩ := cov_start hd (show 0 < δ/2 by linarith)
  set lo := min x p₀ with hlo
  have l0 : 0 < lo := lt_min x0 h0
  have lh : lo ≤ hi := (min_le_right _ _).trans hh
  obtain ⟨b₁, hb1, H1⟩ := hx lo (min_le_left _ _) (near lo l0 lh)
  have sl : 0 < slope d lo := by unfold slope; positivity
  obtain ⟨b₂, hb2, H2⟩ := cov_mean hd ⟨l0, fun p h1 h2 => near p (l0.trans_le h1) h2⟩
    (show 0 < δ / (2 * slope d lo) by positivity)
  refine ⟨max b₁ b₂, by positivity, fun b hb R E _ _ G p h1 h2 => ?_⟩
  have bb : 0 < b := hb1.trans_le ((le_max_left _ _).trans hb)
  have key := integrate (P := Cov G ∅) (D := Fintype.card R) hd le_rfl zero_le_one bb (cov_exists G bb) l0
    (near hi (h0.trans_le hh) le_rfl).le (show 0 ≤ δ / (2 * slope d lo) by positivity) (Nat.cast_nonneg _)
    (fun p hp => H2 b ((le_max_right _ _).trans hb) R E G p hp.1 hp.2) (H1 b ((le_max_left _ _).trans hb) R E G)
    p ⟨(min_le_right _ _).trans h1, h2⟩
  refine key.trans (le_of_eq ?_)
  have : δ / (2 * slope d lo) * slope d lo = δ / 2 := by field_simp
  rw [this]; ring

lemma cov_up_closed {R E : Type} [Fintype R] [Fintype E] {a b : ℕ} (G : Host R E a b) :
    ∀ S T : Finset E, S ⊆ T → Cov G ∅ S → Cov G ∅ T := fun S T h hS i hi => by
  obtain ⟨e, he, h1⟩ := hS i hi
  exact ⟨e, h he, h1⟩

/-- Upper bound for the number of members from the value of `log Z` at one point. -/
lemma NF_upper {E : Type} [Fintype E] {P : Finset E → Prop} {b s : ℕ} {D L ψ δ ζ : ℝ} (hb : 0 < b) (L0 : 0 < L)
    (hN : 0 < NF P s) (hz : log (ZF P (L / b)) ≤ D * ψ + δ * D) (hs : |(s:ℝ) - D| ≤ ζ * D) :
    log (NF P s) ≤ s * log b + D * (ψ - log L) + (δ + ζ * |log L|) * D := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have N0 : (0:ℝ) < NF P s := by exact_mod_cast hN
  have h1 := log_le_log (by positivity) (NF_le (P := P) (show 0 ≤ L / b by positivity) s)
  rw [log_mul N0.ne' (by positivity), log_pow, log_div L0.ne' b0.ne'] at h1
  have h2 : (D - s) * log L ≤ ζ * D * |log L| := by
    calc _ ≤ |(D - s) * log L| := le_abs_self _
      _ = |(s:ℝ) - D| * |log L| := by rw [abs_mul, abs_sub_comm]
      _ ≤ _ := by gcongr
  linarith

/-- The number of covers. Here `1 - log a + F₀(q)` is the constant `γ₀` of the paper. -/
theorem cover_count (hd : 2 ≤ d) {q hi : ℝ} (q0 : 0 < q) (qh : q < hi) (hh : hi ≤ 1/16) (mq : mu d 0 q = 1)
    (near : ∀ p, 0 < p → p ≤ hi → Near d p) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ > 0, ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (R E : Type) [Fintype R] [Fintype E] (G : Host R E (d+1) b) (s : ℕ),
      |(s:ℝ) - Fintype.card R| ≤ ζ * Fintype.card R →
      0 < NF (Cov G ∅) s ∧
      |log (NF (Cov G ∅) s) - (s * log b + (1 - log ((d:ℝ)+1) + FF d 0 q) * Fintype.card R)| ≤
        ε * Fintype.card R := by
  have dn : d ≠ 0 := by omega
  have q1 : q < 1 := by linarith
  have lq := lam_pos (σ := 0) dn zero_le_one q0 q1
  rw [gamma_eq dn zero_le_one q0 q1 mq]
  set A := |log (lam d 0 q)| + log (4 * ((d+1 : ℕ):ℝ)) + 1 with hA
  have hl4 : 0 < log (4 * ((d+1 : ℕ):ℝ)) := log_pos (by push_cast; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  have A0 : 1 ≤ A := by rw [hA]; linarith [abs_nonneg (log (lam d 0 q))]
  obtain ⟨p₁, p₂, p₃, o1, o2, o3, o4, δ, d0, y, hy, D₀, M⟩ :=
    mass (σ := 0) hd le_rfl zero_le_one q0 qh hh mq (show 0 < min (ε / (4 * A)) (1/2) by positivity)
  set ε₁ := min (ε / (4 * A)) (1/2) with he1
  have e10 : 0 < ε₁ := by positivity
  have e11 : ε₁ * (4 * A) ≤ ε := by
    have := min_le_left (ε / (4 * A)) (1/2)
    rwa [← he1, le_div_iff₀ (by positivity)] at this
  obtain ⟨b₁, hb1, H1⟩ := cov_logZ hd q0 qh.le near (show 0 < min δ (ε/2) by positivity)
  obtain ⟨b₂, hb2, H2⟩ := cov_mean hd (lo := q) (hi := hi) ⟨q0, fun p h1 h2 => near p (q0.trans_le h1) h2⟩ d0
  refine ⟨min ε₁ (1 - y), lt_min e10 (by linarith), max (max b₁ b₂) (max D₀ (4*(d+1))), fun b hb R E _ _ G s hs => ?_⟩
  have hb1' : b₁ ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb2' : b₂ ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb3 : D₀ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hb4 : 4*(d+1) ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have bb : 0 < b := hb1.trans_le hb1'
  rcases isEmpty_or_nonempty R with hR | ⟨⟨i⟩⟩
  · have c0 : Fintype.card R = 0 := Fintype.card_eq_zero
    rw [c0] at hs ⊢
    simp only [Nat.cast_zero, sub_zero, mul_zero] at hs ⊢
    have s0 : s = 0 := by exact_mod_cast abs_eq_zero.mp (le_antisymm hs (abs_nonneg _))
    subst s0
    have hE : IsEmpty E := ⟨fun e => by
      have h1 := G.size e
      have : G.rows e = ∅ := Finset.eq_empty_of_isEmpty _
      rw [this] at h1; simp at h1⟩
    have : NF (Cov G ∅) 0 = 1 := by
      unfold NF
      rw [Finset.card_eq_one]
      refine ⟨∅, ?_⟩
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact Finset.card_eq_zero.mp h.1
      · rintro rfl; exact ⟨rfl, fun i _ => hR.elim i⟩
    rw [this]; simp
  have hD : D₀ ≤ Fintype.card R := by
    have := rows_ge G i
    have : 1 * b ≤ d * b := Nat.mul_le_mul_right b (by omega)
    omega
  set D := Fintype.card R with hDdef
  have D0' : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have z1 := min_le_left ε₁ (1 - y)
  have z2 := min_le_right ε₁ (1 - y)
  have hs' := hs
  rw [abs_le] at hs'
  have mean1 := H2 b hb2' R E G p₁ (by linarith) (by linarith)
  have mean3 := H2 b hb2' R E G p₃ (by linarith) (by linarith)
  have logz := H1 b hb1' R E G p₂ (by linarith) (by linarith)
  rw [abs_le] at mean1 mean3 logz
  have h7 : min δ (ε/2) * D ≤ δ * D := mul_le_mul_of_nonneg_right (min_le_left _ _) D0'
  obtain ⟨m, m1, m2, m3, m4⟩ := M E (Cov G ∅) b D bb hD (cov_exists G bb)
    (by linarith [mean1.2]) (by linarith [mean3.1]) (by linarith [logz.1])
  have s1 : (1 - ε₁) * D ≤ s := by
    have := mul_le_mul_of_nonneg_right z1 D0'
    linarith
  have ms : m ≤ s := by
    have := mul_le_mul_of_nonneg_right z2 D0'
    have : (m:ℝ) ≤ s := by linarith
    exact_mod_cast this
  have s2 : (s:ℝ) - D ≤ ε₁ * D := by linarith [mul_le_mul_of_nonneg_right z1 D0']
  have s3 : s ≤ 2 * D := by
    have h1 : ε₁ * D ≤ 1 * D := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by norm_num)) D0'
    have : (s:ℝ) ≤ 2 * D := by linarith
    exact_mod_cast this
  obtain ⟨n0, low⟩ := fill_log (cov_up_closed G) (Nat.succ_pos d) (double_count G) hb4 ms s3 m3
  refine ⟨n0, ?_⟩
  have logq := (abs_le.mp (H1 b hb1' R E G q le_rfl qh.le)).2
  have up := NF_upper (P := Cov G ∅) (D := D) (ψ := psi d 0 q) (δ := min δ (ε/2)) bb lq n0 (by linarith) hs
  have a1 : ε₁ * |log (lam d 0 q)| ≤ ε/4 := by
    have : ε₁ * |log (lam d 0 q)| ≤ ε₁ * A := by gcongr; rw [hA]; linarith
    linarith
  have a2 : 2 * ε₁ * log (4 * ((d+1 : ℕ):ℝ)) + ε₁ ≤ ε/2 := by
    have h1 := abs_nonneg (log (lam d 0 q))
    have : ε₁ * (2 * log (4 * ((d+1 : ℕ):ℝ)) + 1) ≤ ε₁ * (2 * A) := by gcongr; rw [hA]; linarith
    linarith
  rw [abs_le]
  constructor
  · have h1 : ((s:ℝ) - m) * log (4 * ((d+1 : ℕ):ℝ)) ≤ 2 * ε₁ * D * log (4 * ((d+1 : ℕ):ℝ)) := by
      gcongr; linarith
    have h2 := mul_le_mul_of_nonneg_right a2 D0'
    linarith [mul_nonneg hε.le D0']
  · have h1 : min ε₁ (1 - y) * |log (lam d 0 q)| ≤ ε/4 :=
      (mul_le_mul_of_nonneg_right z1 (abs_nonneg _)).trans a1
    have h2 := mul_le_mul_of_nonneg_right h1 D0'
    have h3 := mul_le_mul_of_nonneg_right (min_le_right δ (ε/2)) D0'
    linarith [mul_nonneg hε.le D0']

end Covers
