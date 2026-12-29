/- SPDX-License-Identifier: Apache-2.0 -/
import Loss
import Eventual

/-! The exact exponential rate of the number of collapsible hypertrees. -/
noncomputable section
namespace Rarity.Rate
open Finset Real Filter Topology Rarity.Low
open scoped Classical Nat

lemma neg_log_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -log (1 - x) ≤ 2 * x := by
  have p : 0 < 1 - x := by linarith
  have := one_sub_inv_le_log_of_pos p
  have h2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ p]; nlinarith
  linarith

lemma decay_pow (p : ℕ) {c : ℝ} (hc : 0 < c) (A : ℝ) :
    Tendsto (fun n : ℕ => A * ((n : ℝ) ^ p * exp (-(c * n)))) atTop (𝓝 0) := by
  have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul (A / c ^ p)
  rw [mul_zero] at t
  refine t.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [mul_pow]; field_simp

/-- `(N + k)^d ≤ (1 + ν) d! C(N-1, d)` for large `N`. -/
lemma slots_big (d k : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ N : ℕ in atTop, ((N : ℝ) + k) ^ d ≤ (1 + ν) * ((d ! : ℝ) * slots N d) := by
  have f : Tendsto (fun N : ℕ => (1 + ν) * (1 - (d : ℝ) / N) ^ d - (1 + (k : ℝ) / N) ^ d) atTop
      (𝓝 ((1 + ν) * (1 - 0) ^ d - (1 + 0) ^ d)) :=
    (((tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))).pow d).const_mul _).sub
      ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))).pow d)
  have e : (1 + ν) * (1 - 0) ^ d - (1 + 0 : ℝ) ^ d = ν := by simp
  rw [e] at f
  filter_upwards [f.eventually (lt_mem_nhds hν), eventually_ge_atTop (d + 1)] with N h1 h2
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h3 := choose_lower (n := N - 1) (r := d) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_add_cancel] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + ν by linarith)
  refine le_trans ?_ h4
  have e1 : ((N : ℝ) + k) ^ d = (1 + (k : ℝ) / N) ^ d * (N : ℝ) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : ((N : ℝ) - d) ^ d = (1 - (d : ℝ) / N) ^ d * (N : ℝ) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e1, e2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The blown-up template pays its own cost. -/
lemma main_le {k d N : ℕ} (hk : 0 < k) {X s ν : ℝ} (hX : 0 ≤ X)
    (hs : ((N : ℝ) + k) ^ d ≤ (1 + ν) * ((d ! : ℝ) * s)) :
    ((N : ℝ) / k + 1) ^ d * (k.choose d * X) ≤ (1 + ν) * s * X := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have f0 : (0 : ℝ) < (d ! : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h1 := choose_upper k d
  have e : ((N : ℝ) / k + 1) ^ d * (k : ℝ) ^ d = ((N : ℝ) + k) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  have h2 : ((N : ℝ) / k + 1) ^ d * k.choose d ≤ (1 + ν) * s := by
    refine le_of_mul_le_mul_left ?_ f0
    calc _ = ((N : ℝ) / k + 1) ^ d * ((d ! : ℝ) * k.choose d) := by ring
      _ ≤ ((N : ℝ) / k + 1) ^ d * (k : ℝ) ^ d := by gcongr
      _ ≤ _ := by rw [e]; linarith
  calc _ = ((N : ℝ) / k + 1) ^ d * k.choose d * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hX

/-- **Achievability.** A template with many labels, many levels and small defect gives an upper
bound for the entropy cost at all large sizes. -/
theorem achieve {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℕ, ∃ κ : ℝ, 0 < κ ∧
    ∀ (k L T : ℕ) (t : Tpl k d L T), R ≤ k → 1 ≤ L → t.defect ≤ κ →
      ∀ᶠ N : ℕ in atTop, J N d ≤ t.cost + ε := by
  set F : ℝ := (d ! : ℝ) with hF
  have F0 : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos d
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  set η : ℝ := min (ε / 32) (1 / 2) with hη
  have η0 : 0 < η := lt_min (by linarith) (by norm_num)
  have η1 : η ≤ 1 / 2 := min_le_right _ _
  have η2 : η ≤ ε / 32 := min_le_left _ _
  have lη := neg_log_le η0.le η1
  set μ : ℝ := min (1 / 6) (min (ε / 96) ((ε / (64 * F)) ^ 2 / 2)) with hμ
  have μ0 : 0 < μ := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have μ1 : μ ≤ 1 / 6 := min_le_left _ _
  have μ2 : μ ≤ ε / 96 := (min_le_right _ _).trans (min_le_left _ _)
  have μ3 : μ ≤ (ε / (64 * F)) ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have sμ : √(2 * μ) ≤ ε / (64 * F) := by
    have := sqrt_le_sqrt (show 2 * μ ≤ (ε / (64 * F)) ^ 2 by linarith)
    rwa [sqrt_sq (by positivity)] at this
  have lμ := neg_log_le (x := 3 * μ) (by linarith) (by linarith)
  set c : ℝ := -log μ with hc
  have c0 : 0 ≤ c := by rw [hc]; linarith [log_nonpos μ0.le (by linarith)]
  have cη : 0 ≤ c - log η := by linarith [log_nonpos η0.le (by linarith : η ≤ 1)]
  set θ : ℝ := μ / 2 with hθ
  have θ0 : 0 < θ := by positivity
  obtain ⟨R, _, hR, R1⟩ := exists_nat_small (a := 4 * c * d * F) (by positivity)
    (show 0 < ε / 16 by linarith) d
  refine ⟨R, θ * (ε / 16) / (c - log η + 1), by positivity, fun k L T t hkR hL hdef => ?_⟩
  have hdk : d ≤ k := hR.trans hkR
  have hk : 0 < k := by omega
  have kr : (0 : ℝ) < k := by exact_mod_cast hk
  haveI : Nonempty (Collapse.Ridge (Fin k) d) := by
    have : ((univ : Finset (Fin k)).powersetCard d).Nonempty := by
      rw [powersetCard_nonempty, card_univ, Fintype.card_fin]; exact hdk
    exact this.coe_sort
  have hT : 0 < T := by
    by_contra hh
    have h0 : T = 0 := by omega
    subst h0
    have := t.sum_one (Classical.arbitrary _)
    simp at this
  have cR : (Fintype.card (Collapse.Ridge (Fin k) d)) = k.choose d := ridge_card k d
  have ct := t.cost_nonneg hL
  -- the defect costs little
  have dl : (c - log η) * (t.defect / θ) ≤ ε / 16 := by
    have h1 : t.defect / θ ≤ ε / 16 / (c - log η + 1) := by
      rw [div_le_iff₀ θ0]; refine hdef.trans (le_of_eq ?_); ring
    calc _ ≤ (c - log η) * (ε / 16 / (c - log η + 1)) := mul_le_mul_of_nonneg_left h1 cη
      _ ≤ (c - log η + 1) * (ε / 16 / (c - log η + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  have dl0 : 0 ≤ (c - log η) * (t.defect / θ) := mul_nonneg cη (div_nonneg t.defect_nonneg θ0.le)
  set X := t.cost + (c - log η) * (t.defect / θ) with hX
  have X0 : 0 ≤ X := by positivity
  set ν : ℝ := ε / (16 * (X + 1)) with hν
  have ν0 : 0 < ν := by positivity
  have νX : ν * X ≤ ε / 16 := by
    calc _ ≤ ν * (X + 1) := by gcongr; linarith
      _ = _ := by rw [hν]; field_simp
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  have dec := decay_pow (2 * d + 1) (c := θ ^ 2 / 2) (by positivity) (T : ℝ)
  filter_upwards [slots_big d k ν0, slots_big d 0 one_pos,
    dec.eventually (gt_mem_nhds one_pos),
    (nat.const_mul_atTop μ0).eventually_ge_atTop ((k : ℝ) + L + 1),
    ((slots_tendsto hd).const_mul_atTop (show 0 < ε / 16 by linarith)).eventually_ge_atTop 3,
    eventually_ge_atTop (d + k + 1)] with N h1 h2 h3 h4 h5 h6
  have hN : 0 < N := by omega
  have Nr : (0 : ℝ) < N := by exact_mod_cast hN
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have Lr : (0 : ℝ) < L := by exact_mod_cast hL
  set s : ℝ := (slots N d : ℝ) with hs
  have s0 : 0 < s := by
    rw [hs]; exact_mod_cast Nat.choose_pos (by omega)
  have Ns : (N : ℝ) ^ d ≤ 2 * (F * s) := by
    simp only [Nat.cast_zero, add_zero] at h2; linarith
  set m := ⌈μ * N⌉₊ with hm
  have m1 : μ * N ≤ m := Nat.le_ceil _
  have m2 : (m : ℝ) ≤ 2 * μ * N := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ μ * N by positivity)).le
    linarith
  have mr : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) m1
  have m0 : 0 < m := by exact_mod_cast mr
  have q1 : μ * N ≤ 1 / 6 * N := mul_le_mul_of_nonneg_right μ1 Nr.le
  have mk : (m : ℝ) + k ≤ N := by linarith
  have mkN : m + k ≤ N := by exact_mod_cast mk
  obtain ⟨h, hh⟩ : ∃ h, h = (N - m - k) / L := ⟨_, rfl⟩
  have Lh1 : L * h ≤ N - m - k := by rw [hh]; exact Nat.mul_div_le _ _
  have Lh2 : (N : ℝ) - m - k - L ≤ ((L * h : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := N - m - k) hL
    rw [← hh, mul_comm] at this
    have h2 : (((N - m - k : ℕ) : ℝ)) ≤ ((L * h + L : ℕ) : ℝ) := by exact_mod_cast this.le
    rw [Nat.sub_sub, Nat.cast_sub mkN] at h2
    push_cast at h2 ⊢; linarith
  have Lh3 : (1 - 3 * μ) * N ≤ ((L * h : ℕ) : ℝ) := by linarith
  have p3 : 0 < 1 - 3 * μ := by linarith
  have Lhr : (0 : ℝ) < ((L * h : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) Lh3
  have h0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h7 | h7
    · rw [h7] at Lhr; simp at Lhr
    · exact h7
  have mLh : m ≤ L * h := by
    have : (m : ℝ) ≤ ((L * h : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have la : log N - log ((L * h : ℕ) : ℝ) ≤ 6 * μ := by
    have := log_le_log (by positivity) Lh3
    rw [log_mul p3.ne' Nr.ne'] at this; linarith
  have lc : log N - log m ≤ c := by
    have := log_le_log (by positivity) m1
    rw [log_mul μ0.ne' Nr.ne'] at this; linarith
  have lN : 0 ≤ log (N : ℝ) := log_nonneg N1
  have lNN : log (N : ℝ) ≤ N := (log_le_sub_one_of_pos Nr).trans (by linarith)
  have ch : (N.choose d : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast Nat.choose_le_pow _ _
  set E := exp (-(θ ^ 2 * N / 2)) with hE
  have E0 : 0 < E := exp_pos _
  have h3' : (T : ℝ) * ((N : ℝ) ^ (2 * d + 1) * E) < 1 := by
    have e : θ ^ 2 / 2 * (N : ℝ) = θ ^ 2 * N / 2 := by ring
    rwa [e] at h3
  have small1 : (N.choose d : ℝ) * T * E * (N.choose d * log N) ≤ 1 := by
    calc _ ≤ (N : ℝ) ^ d * T * E * ((N : ℝ) ^ d * N) := by gcongr
      _ = T * ((N : ℝ) ^ (2 * d + 1) * E) := by ring
      _ ≤ 1 := h3'.le
  have small2 : (N.choose d : ℝ) * T * E < 1 := by
    refine lt_of_le_of_lt ?_ h3'
    calc _ ≤ (N : ℝ) ^ (2 * d + 1) * T * E := by
          gcongr
          exact ch.trans (pow_le_pow_right₀ N1 (by omega))
      _ = _ := by ring
  have dir := direct hk t hd hdk (by omega) hT h0 m0 mLh (by omega) (θ := θ) (δ := θ) η0
    (by linarith) θ0.le θ0.le (by rw [hθ]; linarith) small2
  have ls := loss hk t hd hL h0 hN m0 (by omega) (by omega) η0 (by linarith) θ0 la lc (by positivity)
  rw [cR] at ls
  -- the three sums
  have b1 := main_le (N := N) hk X0 h1
  have b2 : (N : ℝ) ^ (d-1) * (4 * √(N * m)) ≤ ε / 8 * s := by
    have r : √((N : ℝ) * m) ≤ √(2 * μ) * N := by
      calc _ ≤ √(2 * μ * N ^ 2) := by
            refine sqrt_le_sqrt ?_
            calc (N : ℝ) * m ≤ N * (2 * μ * N) := by gcongr
              _ = _ := by ring
        _ = _ := by rw [sqrt_mul (by positivity), sqrt_sq Nr.le]
    have pw : (N : ℝ) ^ (d-1) * N = (N : ℝ) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    calc _ ≤ (N : ℝ) ^ (d-1) * (4 * (ε / (64 * F) * N)) := by gcongr; exact r.trans (by gcongr)
      _ = 4 * (ε / (64 * F)) * (N : ℝ) ^ d := by rw [← pw]; ring
      _ ≤ 4 * (ε / (64 * F)) * (2 * (F * s)) := by gcongr
      _ = _ := by field_simp; ring
  have b3 : c * ((N : ℝ) ^ (d-1) * (d * (N / k + 1))) ≤ ε / 16 * s := by
    have pw : (N : ℝ) ^ (d-1) * N = (N : ℝ) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have nk : (N : ℝ) / k + 1 ≤ 2 * N / k := by
      have : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
      have : 1 ≤ (N : ℝ) / k := (one_le_div kr).mpr this
      rw [mul_div_assoc]; linarith
    have Rk : 4 * c * d * F / k ≤ ε / 16 := by
      refine le_trans ?_ R1
      have R0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
      exact div_le_div_of_nonneg_left (by positivity) R0 (by exact_mod_cast hkR)
    calc _ ≤ c * ((N : ℝ) ^ (d-1) * (d * (2 * N / k))) := by gcongr
      _ = 2 * c * d / k * (N : ℝ) ^ d := by rw [← pw]; ring
      _ ≤ 2 * c * d / k * (2 * (F * s)) := by gcongr
      _ = 4 * c * d * F / k * s := by ring
      _ ≤ _ := by gcongr
  have b4 : (1 + ν) * s * X ≤ s * (t.cost + ε / 8) := by
    calc _ = s * (X + ν * X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) s0.le
  have b5 : s * (6 * μ) ≤ s * (ε / 16) := by gcongr; linarith
  have b6 : s * (-log (1 - η)) ≤ s * (ε / 16) := by gcongr; linarith
  have fin : s * log N - log ((collapsibleTrees N d).card : ℝ) ≤ s * (t.cost + ε) := by
    have : 0 ≤ ε * s := by positivity
    linarith
  rw [J, sub_le_comm, le_div_iff₀ s0]
  linarith

/-- Costs of the templates with at least `R` labels and `R` levels and defect at most `1/R`. -/
def costs (d R : ℕ) : Set ℝ :=
  {x | ∃ (k L T : ℕ) (t : Tpl k d L T), R ≤ k ∧ R ≤ L ∧ t.defect ≤ 1 / R ∧ t.cost = x}

/-- Upper estimates by templates, and templates close to the optimum. -/
theorem rate_two_sided {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℝ, Tendsto (fun n => J n d) atTop (𝓝 c) ∧
    (∀ ε > 0, ∀ R : ℕ, ∃ (k L T : ℕ) (t : Tpl k d L T), R ≤ k ∧ R ≤ L ∧ t.cost ≤ c + ε ∧ t.defect ≤ ε) ∧
    ∀ ε > 0, ∃ R : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (k L T : ℕ) (t : Tpl k d L T), R ≤ k → 1 ≤ L →
      t.defect ≤ κ → c ≤ t.cost + ε := by
  have up : IsBoundedUnder (· ≤ ·) atTop fun n => J n d := ⟨_, eventually_map.mpr (J_le hd)⟩
  have lo : IsBoundedUnder (· ≥ ·) atTop fun n => J n d := ⟨_, eventually_map.mpr (le_J hd)⟩
  set c := liminf (fun n => J n d) atTop with hc
  have near : ∀ ε > 0, ∀ R : ℕ, ∃ (k L T : ℕ) (t : Tpl k d L T),
      R ≤ k ∧ R ≤ L ∧ t.cost ≤ c + ε ∧ t.defect ≤ ε := by
    intro ε hε R
    have f : ∃ᶠ n in atTop, J n d < c + ε / 2 :=
      frequently_lt_of_liminf_lt up.isCoboundedUnder_ge (by linarith)
    obtain ⟨n, h1, ⟨L, T, t, h2, h3, h4⟩, h5⟩ :=
      (f.and_eventually ((eventual hd (half_pos hε) R).and (eventually_ge_atTop R))).exists
    exact ⟨n, L, T, t, h5, h2, by linarith, by linarith⟩
  have t : Tendsto (fun n => J n d) atTop (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, κ, κ0, h⟩ := achieve (d := d) (by omega) (half_pos hε)
    obtain ⟨k, L, T, t, h1, h2, h3, h4⟩ := near (min κ (ε / 4)) (lt_min κ0 (by linarith)) (max R 1)
    have h5 := h k L T t ((le_max_left _ _).trans h1) ((le_max_right _ _).trans h2)
      (h4.trans (min_le_left _ _))
    have h6 : ∀ᶠ n in atTop, c - ε < J n d := eventually_lt_of_lt_liminf (by linarith) lo
    filter_upwards [h5, h6] with n h7 h8
    rw [Real.dist_eq, abs_lt]
    have := min_le_right κ (ε / 4)
    constructor <;> linarith
  refine ⟨c, t, near, fun ε hε => ?_⟩
  obtain ⟨R, κ, κ0, h⟩ := achieve (d := d) (by omega) hε
  exact ⟨R, κ, κ0, fun k L T t' h1 h2 h3 => le_of_tendsto t (h k L T t' h1 h2 h3)⟩

/-- **The rate theorem.** In every dimension `d ≥ 2` there is a constant `c` with
`log C = s (log n - c + o(1))`. It is the limit of the least cost of templates with vanishing
defect. -/
theorem rate_theorem {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℝ,
    Tendsto (fun n : ℕ => log n - log ((collapsibleTrees n d).card : ℝ) / slots n d) atTop (𝓝 c) ∧
    Tendsto (fun R : ℕ => sInf (costs d R)) atTop (𝓝 c) := by
  obtain ⟨c, h1, h2, h3⟩ := rate_two_sided hd
  refine ⟨c, h1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, κ, κ0, h4⟩ := h3 (ε / 2) (half_pos hε)
  obtain ⟨R', hR', -, h5⟩ := exists_nat_small zero_le_one κ0 0
  filter_upwards [eventually_ge_atTop (max (max R R') 1)] with M hM
  have M1 : 1 ≤ M := (le_max_right _ _).trans hM
  have M2 : R ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have M3 : R' ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have Mr : (0 : ℝ) < M := by exact_mod_cast M1
  have lb : ∀ x ∈ costs d M, c - ε / 2 ≤ x := by
    rintro x ⟨k, L, T, t, a1, a2, a3, rfl⟩
    have : (1 : ℝ) / M ≤ 1 / R' :=
      one_div_le_one_div_of_le (by exact_mod_cast hR') (by exact_mod_cast M3)
    linarith [h4 k L T t (M2.trans a1) (M1.trans a2) (a3.trans (this.trans h5))]
  obtain ⟨k, L, T, t, b1, b2, b3, b4⟩ := h2 (min (ε / 2) (1 / M)) (lt_min (by linarith) (by positivity)) M
  have mem : t.cost ∈ costs d M := ⟨k, L, T, t, b1, b2, b4.trans (min_le_right _ _), rfl⟩
  have u := csInf_le ⟨_, lb⟩ mem
  have l := le_csInf ⟨_, mem⟩ lb
  rw [Real.dist_eq, abs_lt]
  have := min_le_left (ε / 2) (1 / (M : ℝ))
  constructor <;> linarith

/-- The constant of the rate theorem. -/
def rateConst (d : ℕ) : ℝ := limUnder atTop fun n : ℕ =>
  log n - log ((collapsibleTrees n d).card : ℝ) / slots n d

theorem rateConst_spec {d : ℕ} (hd : 2 ≤ d) : Tendsto (fun n : ℕ =>
    log n - log ((collapsibleTrees n d).card : ℝ) / slots n d) atTop (𝓝 (rateConst d)) :=
  tendsto_nhds_limUnder ((rate_theorem hd).imp fun _ h => h.1)

theorem rateConst_templates {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun R : ℕ => sInf (costs d R)) atTop (𝓝 (rateConst d)) := by
  obtain ⟨c, h1, h2⟩ := rate_theorem hd
  rwa [tendsto_nhds_unique (rateConst_spec hd) h1]

/-- Lower bounds for the constant from upper bounds for the count. -/
theorem le_rateConst {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ((collapsibleTrees n d).card : ℝ) ≤ exp ((slots n d : ℝ) * (log n - x + ε))) : x ≤ rateConst d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have : x - ε ≤ rateConst d := by
    refine ge_of_tendsto (rateConst_spec hd) ?_
    filter_upwards [h ε hε, eventually_ge_atTop 1,
      (slots_tendsto (d := d) (by omega)).eventually_gt_atTop 0] with n h1 hn h2
    have c1 : (0 : ℝ) < (collapsibleTrees n d).card := by exact_mod_cast collapsible_pos hn _
    have h3 := log_le_log c1 h1
    rw [log_exp] at h3
    rw [le_sub_comm, div_le_iff₀ h2]
    linarith
  linarith

/-- `I_{d+1} + γ_d ≤ J_d ≤ H + 1/3 + ⋯ + 1/d`. -/
theorem rateConst_bounds {d : ℕ} (hd : 2 ≤ d) :
    treeCost d + gamma d ≤ rateConst d ∧ rateConst d ≤ rate d := by
  constructor
  · refine le_rateConst hd fun ε hε => ?_
    filter_upwards [collapsible_upper hd hε] with n h
    refine h.trans (le_of_eq ?_)
    congr 2; ring
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto (rateConst_spec hd) ?_
    filter_upwards [collapsible_lower hd ε hε,
      (slots_tendsto (d := d) (by omega)).eventually_gt_atTop 0] with n h1 h2
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2]
    linarith

end Rarity.Rate
