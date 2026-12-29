/- SPDX-License-Identifier: Apache-2.0 -/
import Converse
import Dims

/-! For large `n` the entropy cost of collapsible hypertrees on `n` vertices is nearly the cost of
a template with small defect. -/
noncomputable section
namespace Rarity.Rate
open Finset Real Filter Topology Rarity.Low

/-- The entropy cost per ridge: `log C = s (log n - J n d)`. -/
def J (n d : ℕ) : ℝ := log n - log ((collapsibleTrees n d).card : ℝ) / slots n d

lemma J_le {d : ℕ} (hd : 2 ≤ d) : ∀ᶠ n : ℕ in atTop, J n d ≤ rate d + 1 := by
  filter_upwards [collapsible_lower hd 1 one_pos,
    (slots_tendsto (d := d) (by omega)).eventually_gt_atTop 0] with n h1 h2
  rw [J, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2]
  linarith

lemma le_J {d : ℕ} (hd : 2 ≤ d) : ∀ᶠ n : ℕ in atTop, treeCost d + gamma d - 1 ≤ J n d := by
  filter_upwards [collapsible_upper hd one_pos, eventually_ge_atTop 1,
    (slots_tendsto (d := d) (by omega)).eventually_gt_atTop 0] with n h1 hn h2
  have c1 : (0 : ℝ) < (collapsibleTrees n d).card := by exact_mod_cast collapsible_pos hn _
  have h3 := log_le_log c1 h1
  rw [log_exp] at h3
  rw [J, le_sub_comm, div_le_iff₀ h2]
  linarith

/-- One set of roots carries most codes. -/
lemma best {n d : ℕ} (hn : 1 ≤ n) (hdn : d < n) : ∃ S : Finset (Collapse.Ridge (Fin n) d),
    (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).Nonempty ∧
    (collapsibleTrees n d).card ≤ (n.choose d).choose (slots n d) *
      (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card := by
  have ne : ((univ : Finset (Collapse.Ridge (Fin n) d)).powersetCard (slots n d)).Nonempty := by
    rw [powersetCard_nonempty, card_univ, ridge_card]
    exact Nat.choose_le_choose _ (by omega)
  obtain ⟨S, hS, hm⟩ := exists_max_image _
    (fun S => (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card) ne
  have h := Collapse.simplex (V := Fin n) (by rwa [Fintype.card_fin]) (slots n d)
    (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card (fun S' h' => by
      rw [Fintype.card_fin]; exact hm S' (mem_powersetCard.mpr ⟨subset_univ _, h'⟩))
  rw [Fintype.card_fin] at h
  have h2 := (collapsible_le hn).trans h
  refine ⟨S, card_pos.mp (Nat.pos_of_ne_zero fun h0 => ?_), h2⟩
  rw [h0, mul_zero] at h2
  exact absurd (collapsible_pos hn d) (not_lt.mpr h2)

lemma Tpl.cost_nonneg {k d L T : ℕ} (t : Tpl k d L T) (hL : 0 < L) : 0 ≤ t.cost := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine div_nonneg (sum_nonneg fun e _ => ?_) (Nat.cast_nonneg _)
  have h : ∀ β, t.level e β - 1 / L ≤ t.level e β * log (L * t.level e β) := by
    intro β
    rcases (t.level_nonneg e β).eq_or_lt with h | h
    · rw [← h]; simp
    · have := one_sub_inv_le_log_of_pos (mul_pos L0 h)
      have h2 := mul_le_mul_of_nonneg_left this h.le
      refine le_trans (le_of_eq ?_) h2
      field_simp
  refine le_trans (le_of_eq ?_) (sum_le_sum fun β _ => h β)
  rw [sum_sub_distrib, t.level_sum]
  simp [L0.ne']

lemma exists_nat_small {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (R : ℕ) :
    ∃ K : ℕ, 0 < K ∧ R ≤ K ∧ a / K ≤ θ := by
  refine ⟨max R 1 + ⌈a / θ⌉₊, by have := le_max_right R 1; omega,
    by have := le_max_left R 1; omega, ?_⟩
  have h1 := Nat.le_ceil (a / θ)
  have h2 : (1 : ℝ) ≤ (max R 1 : ℕ) := by exact_mod_cast le_max_right R 1
  have h0 : 0 ≤ a / θ := by positivity
  rw [div_le_iff₀ (by push_cast at h2 ⊢; linarith)]
  push_cast at h2 ⊢
  calc a = θ * (a / θ) := by field_simp
    _ ≤ _ := by gcongr; linarith

lemma extra_le {W Z N K r lB lD l p : ℝ} (hW : W ≤ N) (hZ : Z ≤ N) (W0 : 0 ≤ W) (N0 : 0 ≤ N)
    (K0 : 0 ≤ K) (r0 : 0 ≤ r) (hD : lD ≤ (p + 2) * l) (hl : 1 ≤ l) (hp : 0 ≤ p) :
    W * (r * lB + K * lD) + Z * ((p + 1) * l) ≤ (r * |lB| + K * (p + 2) + (p + 1)) * (N * l) := by
  have a1 : r * lB ≤ r * |lB| * l := by
    calc _ ≤ r * |lB| := by gcongr; exact le_abs_self _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  have a2 := mul_le_mul_of_nonneg_left hD K0
  have a : r * lB + K * lD ≤ (r * |lB| + K * (p + 2)) * l := by linarith
  have b0 : 0 ≤ (r * |lB| + K * (p + 2)) * l := by positivity
  have b1 := mul_le_mul_of_nonneg_left a W0
  have b2 := mul_le_mul_of_nonneg_right hW b0
  have e := mul_le_mul_of_nonneg_right hZ (show 0 ≤ (p + 1) * l by positivity)
  linarith

lemma lnD_le {n p : ℕ} (hn : 2 ≤ n) {D : ℝ} (D0 : 0 ≤ D) (hD : D ≤ (n : ℝ) ^ (p + 1)) :
    log (D + 1) ≤ (p + 2) * log n := by
  have c : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have b : (1 : ℝ) ≤ (n : ℝ) ^ (p + 1) := one_le_pow₀ (by linarith)
  have : D + 1 ≤ (n : ℝ) ^ (p + 2) := by rw [pow_succ (n : ℝ) (p+1)]; nlinarith
  have := log_le_log (by linarith) this
  rw [log_pow] at this; push_cast at this; exact this

lemma small_loss {lam θ μ L d n w K E : ℝ} (l0 : 0 ≤ lam) (lθ : lam * θ = μ / 8) (n0 : 0 < n)
    (d0 : 0 ≤ d) (hw : w ≤ n / K + 1) (h1 : 1 / L ≤ θ) (h2 : 2 * d / n ≤ θ) (h3 : d / K ≤ θ)
    (h4 : E ≤ θ) : lam * (1 / L + d / n + d * w / n + E) ≤ μ / 2 := by
  have w2 : d * w / n ≤ d / K + d / n := by
    calc _ ≤ d * (n / K + 1) / n := by gcongr
      _ = _ := by field_simp
  have e : 2 * d / n = d / n + d / n := by ring
  rw [e] at h2
  calc _ ≤ lam * (4 * θ) := by gcongr; linarith
    _ = μ / 2 := by rw [mul_left_comm, lθ]; ring

/-- **The converse.** -/
theorem eventual {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (R : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ (L T : ℕ) (t : Tpl n d L T), R ≤ L ∧ t.cost ≤ J n d + ε ∧ t.defect ≤ ε := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 1 := ⟨d - 1, by omega⟩
  set μ := min ε 1 with hμ
  have μ0 : 0 < μ := lt_min hε one_pos
  have με : μ ≤ ε := min_le_left _ _
  have μ1 : μ ≤ 1 := min_le_right _ _
  set lam : ℝ := (|rate (p+1)| + 2) / ε with hlam
  have l0 : 0 < lam := by positivity
  set θ : ℝ := μ / (8 * lam) with hθ
  have θ0 : 0 < θ := by positivity
  have lθ : lam * θ = μ / 8 := by rw [hθ]; field_simp
  obtain ⟨L, hL, hRL, L1⟩ := exists_nat_small zero_le_one θ0 R
  obtain ⟨K, hK, -, K1⟩ := exists_nat_small (a := ((p+1 : ℕ) : ℝ)) (Nat.cast_nonneg _) θ0 0
  set B : ℝ := L * ((p+1 : ℕ) * K + 1) with hB
  have B0 : 0 < B := by positivity
  obtain ⟨r, hr, -, r1⟩ := exists_nat_small (a := B) B0.le
    (show 0 < (θ / (B * (p+1 : ℕ))) ^ 2 by positivity) 0
  have r2 : B * (p+1 : ℕ) * √(B / r) ≤ θ := by
    have := Real.sqrt_le_sqrt r1
    rw [Real.sqrt_sq (by positivity)] at this
    calc _ ≤ B * (p+1 : ℕ) * (θ / (B * (p+1 : ℕ))) := by gcongr
      _ = θ := by field_simp
  set M : ℝ := |treeCost (p+1) + gamma (p+1)| + 1 with hM
  set Cst : ℝ := r * |log B| + K * (p + 2) + (p + 1) with hC
  have C0 : 0 ≤ Cst := by positivity
  have t1 : Tendsto (fun n : ℕ => 2 * (L : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t2 : Tendsto (fun n : ℕ => 2 * ((p+1 : ℕ) : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have t3 : Tendsto (fun n : ℕ => (log n + M) * ((p+1 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have a := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).mul_const (((p+1 : ℕ) : ℝ))
    have b := tendsto_const_div_atTop_nhds_zero_nat (M * ((p+1 : ℕ) : ℝ))
    have c := a.add b
    simp only [zero_mul, add_zero] at c
    refine c.congr fun n => ?_
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
    ring
  have μ8 : 0 < μ / 8 := by linarith
  filter_upwards [t1.eventually_le_const μ8, t2.eventually_le_const θ0, t3.eventually_le_const μ8,
    negligible p C0 μ8, J_le hd, le_J hd, eventually_ge_atTop (p + 3)] with n h1 h2 h3 h4 h5 h6 h7
  have hn1 : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hdn : p + 1 < n := by omega
  obtain ⟨S, hS, cS⟩ := best hn1 hdn
  have hw : n ≤ K * (n / K + 1) := by
    have := Nat.lt_div_mul_add (a := n) hK
    rw [Nat.mul_add, mul_comm K]; omega
  obtain ⟨t, ht⟩ := converse (by omega) hdn S hL hr hw hS l0.le
  refine ⟨L, _, t, hRL, ?_⟩
  -- the loss in the defect
  have kap : lam * (1 / L + (p+1 : ℕ) / n + (p+1 : ℕ) * (n / K + 1 : ℕ) / n +
      B * (p+1 : ℕ) * √(B / r)) ≤ μ / 2 := by
    refine small_loss l0.le lθ n0 (Nat.cast_nonneg _) (K := K) ?_ L1 h2 K1 r2
    push_cast; exact add_le_add_left Nat.cast_div_le _
  -- the loss in the cost
  set D : ℝ := (n.choose (p+1) : ℝ) with hD
  have D0 : 0 < D := by rw [hD]; exact_mod_cast Nat.choose_pos hdn.le
  set s : ℝ := (slots n (p+1) : ℝ) with hs
  have s0 : 0 < s := by rw [hs]; exact_mod_cast Nat.choose_pos (by omega)
  set Z : ℝ := ((n-1).choose p : ℝ) with hZ
  have Z0 : 0 ≤ Z := Nat.cast_nonneg _
  have split : D = Z + s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [hD, hZ, hs, slots, Nat.choose_succ_succ]; simp
  have absorb : Z * n = D * (p+1 : ℕ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [hD, hZ]
    have := Nat.add_one_mul_choose_eq k p
    simp only [Nat.add_sub_cancel]
    rw [mul_comm]; exact_mod_cast this
  have ln : 1 ≤ log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le n0]
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    linarith [Real.exp_one_lt_d9]
  set c := (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) (p+1)) (n - (p+1))).card with hc
  have c0 : (0 : ℝ) < c := by exact_mod_cast hS.card_pos
  set lC := log ((collapsibleTrees n (p+1)).card : ℝ) with hlC
  have cC : (0 : ℝ) < (collapsibleTrees n (p+1)).card := by exact_mod_cast collapsible_pos hn1 _
  have np : (0 : ℝ) ≤ (n : ℝ) ^ p := by positivity
  have Zn : Z ≤ (n : ℝ) ^ p := by
    rw [hZ]
    calc (((n-1).choose p : ℕ) : ℝ) ≤ (((n-1) ^ p : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_pow _ _
      _ ≤ _ := by push_cast; gcongr; omega
  have lcodes : lC ≤ Z * ((p + 1) * log n) + log c := by
    have a : ((collapsibleTrees n (p+1)).card : ℝ) ≤
        ((n.choose (p+1)).choose (slots n (p+1)) : ℝ) * c := by exact_mod_cast cS
    have b := log_le_log cC (a.trans (mul_le_mul_of_nonneg_right (roots_exp hn1) c0.le))
    rwa [log_mul (exp_pos _).ne' c0.ne', log_exp] at b
  have W : (n.choose p : ℝ) ≤ (n : ℝ) ^ p := by exact_mod_cast Nat.choose_le_pow _ _
  have lD : log (D + 1) ≤ (p + 2) * log n := by
    refine lnD_le (by omega) D0.le ?_
    rw [hD]; exact_mod_cast Nat.choose_le_pow _ _
  have extra : (n.choose p : ℝ) * (r * log B + K * log (D + 1)) + Z * ((p + 1) * log n) ≤
      Cst * ((n : ℝ) ^ p * log n) := by
    exact extra_le W Zn (Nat.cast_nonneg _) np (Nat.cast_nonneg _) (Nat.cast_nonneg _) lD ln
      (Nat.cast_nonneg _)
  have sD : s ≤ D := by linarith
  have gap : lC / s - lC / D ≤ μ / 8 := by
    have a : lC / s ≤ log n + M := by
      have : J n (p+1) = log n - lC / s := rfl
      have b := neg_abs_le (treeCost (p+1) + gamma (p+1))
      rw [this] at h6; linarith
    have b : lC / s - lC / D = lC / s * (((p+1 : ℕ) : ℝ) / n) := by
      have : ((p+1 : ℕ) : ℝ) / n = Z / D := by rw [div_eq_div_iff n0.ne' D0.ne']; linarith
      rw [this]
      have : Z = D - s := by linarith
      rw [this]; field_simp
    rw [b]
    calc _ ≤ (log n + M) * (((p+1 : ℕ) : ℝ) / n) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc]; exact h3
  have big : ((n.choose p : ℝ) * (r * log B + K * log (D + 1)) - log c) / D ≤ μ / 8 - lC / D := by
    rw [div_le_iff₀ D0, sub_mul, div_mul_cancel₀ _ D0.ne']
    have := mul_le_mul_of_nonneg_left sD μ8.le
    linarith
  have lg : log (n + 2 * L) ≤ log n + μ / 8 := by
    have := log_le_sub_one_of_pos (x := ((n : ℝ) + 2 * L) / n) (by positivity)
    rw [log_div (by positivity) n0.ne'] at this
    have e : ((n : ℝ) + 2 * L) / n - 1 = 2 * L / n := by field_simp; ring
    linarith
  have tot : t.cost + lam * t.defect ≤ J n (p+1) + μ := by
    have a : J n (p+1) = log n - lC / s := rfl
    rw [a]
    refine ht.trans ?_
    simp only [Nat.add_sub_cancel]
    linarith
  have df := t.defect_nonneg
  have cs := t.cost_nonneg hL
  refine ⟨by linarith [mul_nonneg l0.le df], ?_⟩
  have a : lam * t.defect ≤ |rate (p+1)| + 2 := by linarith [le_abs_self (rate (p+1))]
  have e : |rate (p+1)| + 2 = lam * ε := by rw [hlam]; field_simp
  rw [e] at a
  exact le_of_mul_le_mul_left a l0

end Rarity.Rate
