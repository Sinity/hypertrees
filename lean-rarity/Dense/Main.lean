import Dense.Prof
import Dense.Tropic
import Interface

/-! The lower bound for the number of rational hypertrees. -/
noncomputable section
namespace Dense
open MeasureTheory Real Set Filter Topology
open scoped NNReal ENNReal

section cells
variable {d : ℕ} {lam c : ℝ} (h : Tilt d lam c) {N : ℕ} (hN : 0 < N)
include h hN

lemma cell_pos (l : ℕ) : 0 < cellP lam c N l := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  exact sub_pos.mpr (cdf_mono h (by push_cast; gcongr; linarith))

lemma cell_mean (l : ℕ) : ∃ x : ℝ, l / N < x ∧ x < (l + 1) / N ∧
    cellM lam c N l = x * cellP lam c N l := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : (l:ℝ) / N < (l + 1 : ℕ) / N := by push_cast; gcongr; linarith
  have c1 : Continuous (cdf lam c) :=
    continuous_iff_continuousAt.mpr fun x => (cdf_deriv h x).continuousAt
  have c2 : Continuous (mom lam c) :=
    continuous_iff_continuousAt.mpr fun x => (mom_deriv h x).continuousAt
  obtain ⟨x, hx, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (mom lam c) _ hs c2.continuousOn
    (fun x _ => mom_deriv h x) (cdf lam c) _ c1.continuousOn (fun x _ => cdf_deriv h x)
  refine ⟨x, hx.1, by have := hx.2; push_cast at this; exact this, ?_⟩
  have := dens_pos h x
  unfold cellM cellP
  have e' : (c * exp (-(lam * x))) * (mom lam c ((l + 1 : ℕ) / N) - mom lam c (l / N)) =
      (c * exp (-(lam * x))) * (x * (cdf lam c ((l + 1 : ℕ) / N) - cdf lam c (l / N))) := by
    linear_combination -e
  exact mul_left_cancel₀ this.ne' e'

lemma cell_le (l : ℕ) : cellP lam c N l ≤ c * exp (-(lam * (l / N))) / N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hl := h.lam0
  have hc := h.c0
  have e : cellP lam c N l = c / lam * exp (-(lam * (l / N))) * (1 - exp (-(lam / N))) := by
    unfold cellP cdf
    have : -(lam * ((l + 1 : ℕ) / N)) = -(lam * (l / N)) + -(lam / N) := by
      push_cast; field_simp; ring
    rw [this, exp_add]; ring
  have e2 : 1 - exp (-(lam / N)) ≤ lam / N := by linarith [add_one_le_exp (-(lam / N))]
  rw [e]
  calc _ ≤ c / lam * exp (-(lam * (l / N))) * (lam / N) := by gcongr
    _ = _ := by field_simp

lemma cell_sum : ∑ l ∈ Finset.range N, cellP lam c N l = 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  unfold cellP
  rw [Finset.sum_range_sub (fun l : ℕ => cdf lam c (l / N))]
  simp [div_self hN'.ne', cdf_one h, cdf_zero]

lemma cell_msum : ∑ l ∈ Finset.range N, cellM lam c N l = 1 / (d + 1) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  unfold cellM
  rw [Finset.sum_range_sub (fun l : ℕ => mom lam c (l / N))]
  rw [div_self hN'.ne', mom_one h, Nat.cast_zero, zero_div, mom_zero, sub_zero]
end cells

/-- For every `N` there are balanced shells with parameters bounded independently of `N`. -/
theorem exists_shells {d : ℕ} (hd : 1 ≤ d) {lam c : ℝ} (h : Tilt d lam c) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : ∃ T, 0 ≤ T ∧ ∀ N : ℕ, 0 < N → ∃ (ρ : Fin N → ℝ) (R : ℕ → ℝ),
      Shells N d (fun l => cellP lam c N l) ρ R T ((1 - δ) / N) := by
  set C := log (1 + ((d + 1 : ℕ) : ℝ) ^ 2) / 2
  have C0 : 0 ≤ C := div_nonneg (log_nonneg (by nlinarith [sq_nonneg (((d+1:ℕ):ℝ))])) two_pos.le
  set t := 2 * (d * C) / δ ^ 2 + 1
  have t0 : 0 < t := by positivity
  have htC : d * C ≤ δ / 2 * (δ * t) := by
    have : δ / 2 * (δ * t) = d * C + δ ^ 2 / 2 := by simp only [t]; field_simp
    rw [this]; linarith [show 0 < δ ^ 2 / 2 by positivity]
  set T := d * exp t + 2 * (1 + d * exp t) / δ
  have T0 : 0 ≤ T := by positivity
  refine ⟨T, T0, fun N hN => ?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have q0 : 0 < 1 - δ := by linarith
  let p : Fin N → ℝ := fun l => cellP lam c N l
  choose x hx1 hx2 hx3 using cell_mean h hN
  let al : Fin N → ℝ := fun l => (1 - δ) * x l
  have x0 : ∀ l, 0 < x l := fun l => lt_of_le_of_lt (by positivity) (hx1 l)
  have wt : Wt p := ⟨fun l => cell_pos h hN l, by
    simp only [p]; rw [Fin.sum_univ_eq_sum_range (fun l => cellP lam c N l), cell_sum h hN]⟩
  have sub : ∀ A : Finset (Fin N), ∑ l ∈ A, p l * ((d + 1) * al l + δ) ≤
      1 - (1 - ∑ l ∈ A, p l) ^ (d + 1) := by
    intro A
    have s1 := subset_ineq hd h hN (A.map Fin.valEmbedding) (by
      intro k hk
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hk
      exact Finset.mem_range.mpr l.2)
    rw [Finset.sum_map, Finset.sum_map] at s1
    simp only [Fin.valEmbedding_apply] at s1
    change _ ≤ 1 - (1 - ∑ l ∈ A, p l) ^ (d + 1) at s1
    have e : ∑ l ∈ A, p l * ((d + 1) * al l + δ) =
        (1 - δ) * ((d + 1) * ∑ l ∈ A, cellM lam c N l) + δ * ∑ l ∈ A, p l := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hx3 l]; simp only [al, p]; ring
    have P0 : 0 ≤ ∑ l ∈ A, p l := Finset.sum_nonneg fun l _ => (wt.pos l).le
    have P1 : ∑ l ∈ A, p l ≤ 1 := wt.one ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun l _ _ => (wt.pos l).le
    have pw : (1 - ∑ l ∈ A, p l) ^ (d + 1) ≤ 1 - ∑ l ∈ A, p l :=
      pow_le_of_le_one (by linarith) (by linarith) (by omega)
    rw [e]
    nlinarith
  obtain ⟨ρ, hρ, hmom⟩ := exists_crit (d := d) wt (fun l => mul_pos q0 (x0 l)) hδ sub
  have := wt.probCirc ρ
  set η := sumLaw d (circ p ρ)
  have tail : 1 - δ ≤ Gf η T := Gf_tail wt ρ hδ hδ1 hmom t0 htC
  have str : ∀ r s, 0 ≤ r → 0 ≤ s → Gf η r ≤ Gf η s → r ≤ s := fun r s hr hs hh => by
    by_contra hn
    push Not at hn
    exact absurd (Gf_strict η hs hn) (not_lt.mpr hh)
  have ex : ∀ k : ℕ, ∃ r, 0 ≤ r ∧ (k ≤ N → r ≤ T ∧ Gf η r = (1 - δ) * (k / N)) := by
    intro k
    by_cases hk : k ≤ N
    · have hk1 : (k:ℝ) / N ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hk
      have hk0 : 0 ≤ (k:ℝ) / N := by positivity
      have iv := intermediate_value_Icc T0 (Gf_cont η T)
      rw [Gf_zero] at iv
      obtain ⟨r, hr, er⟩ := iv (show (1 - δ) * ((k:ℝ) / N) ∈ _ from
        ⟨by positivity, le_trans (by nlinarith) tail⟩)
      exact ⟨r, hr.1, fun _ => ⟨hr.2, er⟩⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose R R0 hR using ex
  refine ⟨ρ, R, wt, by positivity, R0, fun i j hij hj => ?_, fun k hk => (hR k hk).1,
    fun l => ?_, fun l => ?_, fun l => ?_⟩
  · refine str _ _ (R0 i) (R0 j) ?_
    rw [(hR i (hij.trans hj)).2, (hR j hj).2]
    gcongr
  · refine str _ _ (R0 _) (exp_pos _).le ?_
    rw [(hR l l.2.le).2]
    exact (mul_le_mul_of_nonneg_left (hx1 l).le q0.le).trans_eq (hρ l).symm
  · refine str _ _ (exp_pos _).le (R0 _) ?_
    rw [(hR (l + 1) l.2).2]
    refine (hρ l).trans_le (mul_le_mul_of_nonneg_left ?_ q0.le)
    have := (hx2 l).le
    push_cast; exact this
  · have h1 : R l ≤ R (l + 1) := by
      refine str _ _ (R0 _) (R0 _) ?_
      rw [(hR l l.2.le).2, (hR (l + 1) l.2).2]
      push_cast; gcongr; linarith
    rw [Gf_ann η (R0 _) h1, (hR l l.2.le).2, (hR (l + 1) l.2).2]
    push_cast; field_simp; ring

/-- Profiles whose value approaches `-I_{d+1}`. -/
theorem exists_profile {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℂ → ℝ≥0) (T : ℝ), 0 ≤ T ∧ Profile f T ∧ -Rarity.treeCost d - ε ≤
      ∫ z, log (dens kap (sumLaw d (law f)) z) ∂(law f) - ∫ z, log (f z) ∂(law f) := by
  have ha : (3:ℝ) ≤ (d:ℝ) + 1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨lam, l0, -, -, hval, hmean, -⟩ := Rarity.optimizer ha
  set c := lam / (1 - exp (-lam)) with hc
  have hE := Rarity.one_sub_exp_pos l0
  have tilt : Tilt d lam c := ⟨l0, by rw [hc]; exact div_mul_cancel₀ _ hE.ne', by
    rw [hmean]; ring⟩
  have cost : Rarity.treeCost d = log c - lam / (d + 1) := hval
  set δ := 1 - exp (-(ε / 2))
  have δ0 : 0 < δ := Rarity.one_sub_exp_pos (by positivity)
  have δ1 : δ < 1 := by simp only [δ]; linarith [exp_pos (-(ε / 2))]
  have δl : log (1 - δ) = -(ε / 2) := by simp only [δ]; rw [sub_sub_cancel, log_exp]
  have q0 : 0 < 1 - δ := by linarith
  obtain ⟨T, T0, hT⟩ := exists_shells (by omega) tilt δ0 δ1
  have c0 := tilt.c0
  set k0 := π⁻¹ * ((1 + ((d + 1) * T) ^ 2) ^ 2)⁻¹
  have k0p : 0 < k0 := by positivity
  set B := lam + 2 * d * (c * T) / k0
  have B0 : 0 ≤ B := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (B / (ε / 2)) 0)
  have hN' : (0:ℝ) < N := (le_max_right _ _).trans_lt hN
  have hNp : 0 < N := by exact_mod_cast hN'
  have hB : B / N ≤ ε / 2 := by
    have := (le_max_left _ _).trans_lt hN
    rw [div_lt_iff₀ (by positivity)] at this
    rw [div_le_iff₀ hN']; linarith
  obtain ⟨ρ, R, S⟩ := hT N hNp
  have P0 : 0 ≤ c / N := by positivity
  have hP : ∀ l : Fin N, cellP lam c N l ≤ c / N := fun l => by
    refine (cell_le tilt hNp l).trans ?_
    gcongr
    exact mul_le_of_le_one_right c0.le (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨prof, val⟩ := S.value T0 hP P0
  refine ⟨_, T, T0, prof, le_trans ?_ val⟩
  have ent : ∑ l : Fin N, cellP lam c N l * log (cellP lam c N l / ((1 - δ) / N)) ≤
      log c - lam / (d + 1) + lam / N + ε / 2 := by
    have term : ∀ l : Fin N, cellP lam c N l * log (cellP lam c N l / ((1 - δ) / N)) ≤
        cellP lam c N l * (log c + lam / N + ε / 2) - lam * cellM lam c N l := fun l => by
      have pp := cell_pos tilt hNp l
      obtain ⟨x, _, hx2, hx3⟩ := cell_mean tilt hNp l
      have a1 : cellP lam c N l / ((1 - δ) / N) ≤ c * exp (-(lam * (l / N))) / (1 - δ) := by
        rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right ((le_div_iff₀ hN').mp (cell_le tilt hNp l)) q0.le
      have a2 := log_le_log (by positivity) a1
      rw [log_div (by positivity) q0.ne', log_mul c0.ne' (exp_pos _).ne', log_exp, δl] at a2
      have a3 : lam * x ≤ lam * (l / N) + lam / N := by
        have : lam * x ≤ lam * ((l + 1) / N) := by gcongr
        calc _ ≤ _ := this
          _ = _ := by ring
      rw [hx3]
      calc _ ≤ cellP lam c N l * (log c + lam / N + ε / 2 - lam * x) :=
            mul_le_mul_of_nonneg_left (by linarith) pp.le
        _ = _ := by ring
    refine (Finset.sum_le_sum fun l _ => term l).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun l => cellP lam c N l),
      Fin.sum_univ_eq_sum_range (fun l => cellM lam c N l), cell_sum tilt hNp, cell_msum tilt hNp]
    ring
  have eB : B / N = lam / N + 2 * d * (c / N * T) / k0 := by simp only [B]; field_simp
  rw [cost]
  linarith

/-- The strongest denominator estimate used by the ratio argument. -/
theorem treeLower (d : ℕ) (hd : 2 ≤ d) : Rarity.TreeLower d := by
  intro ε hε
  obtain ⟨f, T, T0, prof, val⟩ := exists_profile hd (half_pos hε)
  set c := π⁻¹ * ((1 + ((d + 1) * T) ^ 2) ^ 2)⁻¹
  have c0 : 0 < c := by positivity
  have hc : ∀ z : ℂ, ‖z‖ ≤ (d + 1) * T → c ≤ kap z := fun z hz => kap_low hz
  have tb : Tendsto (fun n : ℕ => ((n - d : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat d)
  have t1 : Tendsto (fun n : ℕ => err d c ((n - d : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (err d c) atTop (𝓝 0) := by
      unfold err
      have a : Tendsto (fun b : ℝ => (1 + 2 * (2 + 4 * |log c|) * (c⁻¹ + 1) ^ 2) / b) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have a1 : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have a2 : Tendsto (fun b : ℝ => log b / b) atTop (𝓝 0) := by
        simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero)
      have a3 : Tendsto (fun b : ℝ => |log c / b - log b / b|) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := log c)).div_atTop tendsto_id |>.sub a2).abs
      have b1 : Tendsto (fun b : ℝ => (d / c ^ 2) * (2 * b⁻¹ + 4 * |log c / b - log b / b|))
          atTop (𝓝 0) := by
        simpa using ((a1.const_mul 2).add (a3.const_mul 4)).const_mul (d / c ^ 2)
      have b2 : Tendsto (fun b : ℝ => (2 + 4 * |log (c / b)|) * (d / (c ^ 2 * b))) atTop (𝓝 0) := by
        refine b1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with b hb
        rw [← sub_div, abs_div, abs_of_pos hb, log_div c0.ne' hb.ne']
        field_simp
      simpa using a.add b2
    exact hh.comp tb
  have t2 : Tendsto (fun n : ℕ => log n - log ((n - d : ℕ) : ℝ)) atTop (𝓝 0) := by
    have r : Tendsto (fun n : ℕ => 1 + (d:ℝ) / ((n - d : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop tb).const_add 1
    have rl := ((continuousAt_log one_ne_zero).tendsto).comp r
    rw [log_one] at rl
    refine rl.congr' ?_
    filter_upwards [eventually_gt_atTop d] with n hn
    have hb : (0:ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Function.comp_apply, ← log_div hn0.ne' hb.ne']
    congr 1
    have : (n:ℝ) = ((n - d : ℕ) : ℝ) + d := by rw [Nat.cast_sub hn.le]; ring
    rw [this]; field_simp
  have t3 := t1.add t2
  rw [add_zero] at t3
  filter_upwards [t3.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop d] with n h1 h2
  have : NeZero n := ⟨by omega⟩
  have main := count_bound (V := Fin n) 0 d (by rw [Fintype.card_fin]; exact h2) kap_weight prof
    c0 hc T0
  rw [Fintype.card_fin] at main
  refine le_trans ?_ main
  unfold Rarity.slots
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

end Dense
