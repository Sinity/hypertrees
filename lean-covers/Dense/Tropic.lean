import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The truncated exponential law and its subset inequality. -/
noncomputable section
namespace Dense
open Real Set

/-- Distribution function of the truncated exponential law on `[0,1]`. -/
def cdf (lam c τ : ℝ) : ℝ := c / lam * (1 - exp (-(lam * τ)))
/-- Its partial first moment. -/
def mom (lam c τ : ℝ) : ℝ := cdf lam c τ / lam - τ * (c * exp (-(lam * τ))) / lam

/-- Parameters: `c = λ/(1-e^{-λ})` and `c = 1 + dλ/(d+1)`. -/
structure Tilt (d : ℕ) (lam c : ℝ) : Prop where
  lam0 : 0 < lam
  hc : c * (1 - exp (-lam)) = lam
  mean : c = 1 + d * (lam / (d + 1))

variable {d : ℕ} {lam c : ℝ}

lemma Tilt.c0 (h : Tilt d lam c) : 0 < c := by
  have := h.lam0; rw [h.mean]; positivity

lemma cdf_zero : cdf lam c 0 = 0 := by simp [cdf]
lemma mom_zero : mom lam c 0 = 0 := by simp [mom, cdf_zero]

lemma cdf_one (h : Tilt d lam c) : cdf lam c 1 = 1 := by
  have := h.lam0.ne'
  unfold cdf
  rw [mul_one, div_mul_eq_mul_div, h.hc, div_self this]

lemma mom_one (h : Tilt d lam c) : mom lam c 1 = 1 / (d + 1) := by
  have h0 := h.lam0.ne'
  have h1 : c * exp (-lam) = c - lam := by linarith [h.hc]
  have h2 : (d:ℝ) + 1 ≠ 0 := by positivity
  unfold mom
  rw [cdf_one h, mul_one, one_mul, h1, h.mean]
  field_simp; ring

lemma cdf_deriv (h : Tilt d lam c) (τ : ℝ) :
    HasDerivAt (cdf lam c) (c * exp (-(lam * τ))) τ := by
  have h0 := h.lam0.ne'
  have h1 : HasDerivAt (fun τ => -(lam * τ)) (-lam) τ := by
    exact ((hasDerivAt_id τ).const_mul lam).fun_neg.congr_deriv (by ring)
  have h2 := (h1.exp.const_sub 1).const_mul (c / lam)
  refine h2.congr_deriv ?_
  field_simp

lemma mom_deriv (h : Tilt d lam c) (τ : ℝ) :
    HasDerivAt (mom lam c) (τ * (c * exp (-(lam * τ)))) τ := by
  have h0 := h.lam0.ne'
  have h1 : HasDerivAt (fun τ => -(lam * τ)) (-lam) τ := by
    exact ((hasDerivAt_id τ).const_mul lam).fun_neg.congr_deriv (by ring)
  have h2 := ((cdf_deriv h τ).div_const lam).sub
    (((hasDerivAt_id τ).mul (h1.exp.const_mul c)).div_const lam)
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp; ring

lemma dens_pos (h : Tilt d lam c) (τ : ℝ) : 0 < c * exp (-(lam * τ)) :=
  mul_pos h.c0 (exp_pos _)

lemma cdf_mono (h : Tilt d lam c) : StrictMono (cdf lam c) :=
  strictMono_of_deriv_pos fun τ => by rw [(cdf_deriv h τ).deriv]; exact dens_pos h τ

lemma dens_cdf (h : Tilt d lam c) (τ : ℝ) : c * exp (-(lam * τ)) = c - lam * cdf lam c τ := by
  have := h.lam0.ne'
  unfold cdf; field_simp; ring

/-- A function vanishing at both ends whose derivative changes sign once is nonnegative. -/
lemma one_change {f k : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (k x) x) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (sg : ∀ x y, 0 < x → x < y → y < 1 → k x < 0 → k y ≤ 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ f t := by
  by_contra hn
  push Not at hn
  have t0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by rw [← h, h0] at hn; exact lt_irrefl _ hn
  have t1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by rw [h, h1] at hn; exact lt_irrefl _ hn
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨x, hx, ex⟩ := exists_hasDerivAt_eq_slope f k t0 hc.continuousOn fun x _ => hf x
  obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope f k t1 hc.continuousOn fun x _ => hf x
  have kx : k x < 0 := by
    rw [ex, h0]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have ky : 0 < k y := by
    rw [ey, h1]; exact div_pos (by linarith) (by linarith)
  linarith [sg x y hx.1 (hx.2.trans hy.1) hy.2 kx]

lemma quasi (hl : 0 < lam) {u v w : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hw : 0 < c - lam * w) {e : ℕ} {r : ℝ} (hr : 0 < r) (h1 : r < u ^ e * (c - lam * u))
    (h2 : r < w ^ e * (c - lam * w)) : r < v ^ e * (c - lam * v) := by
  have hv := hu.trans huv
  have hw0 := hv.trans hvw
  have pv : 0 < c - lam * v := by nlinarith
  have pu : 0 < c - lam * u := by nlinarith
  set s := (w - v) / (w - u)
  have hd : 0 < w - u := by linarith
  have s0 : 0 < s := div_pos (by linarith) hd
  have s1 : 0 < 1 - s := by
    have : 1 - s = (v - u) / (w - u) := by simp only [s]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hd
  have ev : v = s * u + (1 - s) * w := by simp only [s]; field_simp; ring
  have ep : c - lam * v = s * (c - lam * u) + (1 - s) * (c - lam * w) := by
    rw [ev]; ring
  have conc := strictConcaveOn_log_Ioi.concaveOn
  have a1 := conc.2 (mem_Ioi.mpr hu) (mem_Ioi.mpr hw0) s0.le s1.le (by ring)
  have a2 := conc.2 (mem_Ioi.mpr pu) (mem_Ioi.mpr hw) s0.le s1.le (by ring)
  simp only [smul_eq_mul] at a1 a2
  rw [← ev] at a1
  rw [← ep] at a2
  have b1 := log_lt_log hr h1
  have b2 := log_lt_log hr h2
  rw [log_mul (by positivity) pu.ne', log_pow] at b1
  rw [log_mul (by positivity) hw.ne', log_pow] at b2
  rw [← log_lt_log_iff hr (by positivity), log_mul (by positivity) pv.ne', log_pow]
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left a1 he, mul_lt_mul_of_pos_left b1 s0,
    mul_lt_mul_of_pos_left b2 s1]

lemma tail_ineq (hd : 1 ≤ d) (h : Tilt d lam c) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    cdf lam c t ^ (d + 1) / (d + 1) ≤ mom lam c t := by
  have hd0 : (d:ℝ) + 1 ≠ 0 := by positivity
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have mono := cdf_mono h
  have pos : ∀ x, 0 < x → 0 < cdf lam c x := fun x hx => by
    have := mono hx; rwa [cdf_zero] at this
  have hq : ∀ x, HasDerivAt (fun x => x - cdf lam c x ^ d)
      (1 - d * (cdf lam c x ^ (d - 1) * (c * exp (-(lam * x))))) x := fun x =>
    ((hasDerivAt_id x).sub ((cdf_deriv h x).pow d)).congr_deriv (by ring)
  have q0 : (0:ℝ) - cdf lam c 0 ^ d = 0 := by rw [cdf_zero, zero_pow (by omega)]; ring
  have q1 : (1:ℝ) - cdf lam c 1 ^ d = 0 := by rw [cdf_one h]; simp
  have qsign : ∀ x y, 0 < x → x < y → y < 1 → x - cdf lam c x ^ d < 0 →
      y - cdf lam c y ^ d ≤ 0 := by
    intro x y hx hxy hy h1
    by_contra h2
    push Not at h2
    have hc : Continuous fun x => x - cdf lam c x ^ d :=
      continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
    obtain ⟨u, hu, eu⟩ := exists_hasDerivAt_eq_slope _ _ hx hc.continuousOn fun x _ => hq x
    obtain ⟨v, hv, ev⟩ := exists_hasDerivAt_eq_slope _ _ hxy hc.continuousOn fun x _ => hq x
    obtain ⟨w, hw, ew⟩ := exists_hasDerivAt_eq_slope _ _ hy hc.continuousOn fun x _ => hq x
    rw [q0] at eu
    rw [q1] at ew
    have ku : 1 - d * (cdf lam c u ^ (d - 1) * (c * exp (-(lam * u)))) < 0 := by
      rw [eu]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have kv : 0 < 1 - d * (cdf lam c v ^ (d - 1) * (c * exp (-(lam * v)))) := by
      rw [ev]; exact div_pos (by linarith) (by linarith)
    have kw : 1 - d * (cdf lam c w ^ (d - 1) * (c * exp (-(lam * w)))) < 0 := by
      rw [ew]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [dens_cdf h] at ku kv kw
    have key := quasi (c := c) h.lam0 (pos u hu.1) (mono (hu.2.trans hv.1)) (mono (hv.2.trans hw.1))
      (by rw [← dens_cdf h]; exact dens_pos h w) (e := d - 1) (r := 1 / d) (by positivity)
      (by rw [div_lt_iff₀ hdp]; linarith) (by rw [div_lt_iff₀ hdp]; linarith)
    rw [div_lt_iff₀ hdp] at key
    linarith
  have hH : ∀ x, HasDerivAt (fun x => mom lam c x - cdf lam c x ^ (d + 1) / (d + 1))
      ((c * exp (-(lam * x))) * (x - cdf lam c x ^ d)) x := fun x =>
    ((mom_deriv h x).sub (((cdf_deriv h x).pow (d + 1)).div_const _)).congr_deriv (by
      rw [Nat.add_sub_cancel]; push_cast; field_simp)
  have := one_change hH (by simp [mom_zero, cdf_zero]) (by rw [mom_one h, cdf_one h]; simp)
    (fun x y hx hxy hy hk => by
      have a := dens_pos h x
      have b := dens_pos h y
      have := qsign x y hx hxy hy (by by_contra hn; push Not at hn; nlinarith)
      exact mul_nonpos_of_nonneg_of_nonpos b.le this) ht
  linarith

/-- Cells of a partition of `[0,1]`: mass and first moment. -/
def cellP (lam c : ℝ) (N l : ℕ) : ℝ := cdf lam c ((l + 1 : ℕ) / N) - cdf lam c (l / N)
def cellM (lam c : ℝ) (N l : ℕ) : ℝ := mom lam c ((l + 1 : ℕ) / N) - mom lam c (l / N)

/-- For every set of cells, `(d+1) E[α;A] ≤ 1 - (1 - ν(A))^(d+1)`. -/
theorem subset_ineq (hd : 1 ≤ d) (h : Tilt d lam c) {N : ℕ} (hN : 0 < N) (A : Finset ℕ)
    (hA : A ⊆ Finset.range N) :
    (d + 1) * ∑ l ∈ A, cellM lam c N l ≤ 1 - (1 - ∑ l ∈ A, cellP lam c N l) ^ (d + 1) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have mono := cdf_mono h
  have step : ∀ l : ℕ, (l:ℝ) / N ≤ (l + 1 : ℕ) / N := fun l => by push_cast; gcongr; linarith
  have P0 : ∀ l, 0 ≤ cellP lam c N l := fun l => sub_nonneg.mpr (mono.monotone (step l))
  have Pall : ∑ l ∈ Finset.range N, cellP lam c N l = 1 := by
    unfold cellP
    rw [Finset.sum_range_sub (fun l : ℕ => cdf lam c (l / N))]
    simp [div_self hN'.ne', cdf_one h, cdf_zero]
  set p := ∑ l ∈ A, cellP lam c N l
  have p0 : 0 ≤ p := Finset.sum_nonneg fun l _ => P0 l
  have p1 : p ≤ 1 := Pall ▸ Finset.sum_le_sum_of_subset_of_nonneg hA fun l _ _ => P0 l
  have hcont : Continuous (cdf lam c) :=
    continuous_iff_continuousAt.mpr fun x => (cdf_deriv h x).continuousAt
  obtain ⟨t, ht, et⟩ : ∃ t ∈ Icc (0:ℝ) 1, cdf lam c t = 1 - p := by
    have := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn
    rw [cdf_zero, cdf_one h] at this
    exact this ⟨by linarith, by linarith⟩
  let q : ℝ → ℝ := fun y => mom lam c y - t * cdf lam c y
  have qd : ∀ y, HasDerivAt q ((c * exp (-(lam * y))) * (y - t)) y := fun y =>
    ((mom_deriv h y).sub ((cdf_deriv h y).const_mul t)).congr_deriv (by ring)
  have qc : Continuous q := continuous_iff_continuousAt.mpr fun x => (qd x).continuousAt
  have qanti : AntitoneOn q (Iic t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic t) qc.continuousOn
      (fun x _ => (qd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Iic] at hx
    rw [(qd x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (dens_pos h x).le (by linarith [mem_Iio.mp hx])
  have qmono : MonotoneOn q (Ici t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici t) qc.continuousOn
      (fun x _ => (qd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(qd x).deriv]
    exact mul_nonneg (dens_pos h x).le (by linarith [mem_Ioi.mp hx])
  let W : ℕ → ℝ := fun l => q (max (l / N) t)
  have inc : ∀ l : ℕ, cellM lam c N l - t * cellP lam c N l ≤ W (l + 1) - W l := by
    intro l
    have e : cellM lam c N l - t * cellP lam c N l = q ((l + 1 : ℕ) / N) - q (l / N) := by
      simp only [cellM, cellP, q]; ring
    rw [e]
    have hs := step l
    simp only [W]
    rcases le_total ((l + 1 : ℕ) / N : ℝ) t with h1 | h1
    · rw [max_eq_right h1, max_eq_right (hs.trans h1)]
      linarith [qanti (mem_Iic.mpr (hs.trans h1)) (mem_Iic.mpr h1) hs]
    · rw [max_eq_left h1]
      rcases le_total ((l:ℝ) / N) t with h2 | h2
      · rw [max_eq_right h2]
        linarith [qanti (mem_Iic.mpr h2) (mem_Iic.mpr le_rfl) h2]
      · rw [max_eq_left h2]
  have W0 : ∀ l : ℕ, 0 ≤ W (l + 1) - W l := fun l =>
    sub_nonneg.mpr (qmono (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
      (max_le_max_right t (step l)))
  have tot : ∑ l ∈ A, cellM lam c N l - t * p ≤ q 1 - q t := by
    calc _ = ∑ l ∈ A, (cellM lam c N l - t * cellP lam c N l) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ l ∈ A, (W (l + 1) - W l) := Finset.sum_le_sum fun l _ => inc l
      _ ≤ ∑ l ∈ Finset.range N, (W (l + 1) - W l) :=
          Finset.sum_le_sum_of_subset_of_nonneg hA fun l _ _ => W0 l
      _ = q 1 - q t := by
          rw [Finset.sum_range_sub]
          simp only [W, div_self hN'.ne', Nat.cast_zero, zero_div]
          rw [max_eq_left ht.2, max_eq_right ht.1]
  have tl := tail_ineq hd h ht
  simp only [q, mom_one h, cdf_one h, et] at tot
  rw [et] at tl
  have hd1 : (0:ℝ) < d + 1 := by positivity
  have : ∑ l ∈ A, cellM lam c N l ≤ 1 / (d + 1) - (1 - p) ^ (d + 1) / (d + 1) := by
    nlinarith
  calc _ ≤ (d + 1) * (1 / (d + 1) - (1 - p) ^ (d + 1) / (d + 1)) := by gcongr
    _ = _ := by field_simp

end Dense
