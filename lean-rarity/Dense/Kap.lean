import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds
import Dense.Curv

/-! The weight `κ(z) = 1/(π(1+|z|²)²)` and Gauss's law for its potential. -/
noncomputable section
namespace Dense
open MeasureTheory Real Set intervalIntegral

def kap (z : ℂ) : ℝ := π⁻¹ * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹

lemma kap_cont : Continuous kap := by
  have a : Continuous fun z : ℂ => (1 + ‖z‖ ^ 2) ^ 2 := by fun_prop
  have b : ∀ z : ℂ, (1 + ‖z‖ ^ 2) ^ 2 ≠ 0 := fun z => by positivity
  exact continuous_const.mul (a.inv₀ b)

lemma kap_pos (z : ℂ) : 0 < kap z := by unfold kap; positivity

lemma kap_le_one (z : ℂ) : kap z ≤ 1 := by
  unfold kap
  have h1 : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
  have h2 : ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖z‖])
  exact mul_le_one₀ h1 (by positivity) h2

lemma kap_low {z : ℂ} {R : ℝ} (h : ‖z‖ ≤ R) : π⁻¹ * ((1 + R ^ 2) ^ 2)⁻¹ ≤ kap z := by
  unfold kap; gcongr

lemma kap_lip (u v : ℂ) : |kap u - kap v| ≤ 2 * ‖u - v‖ := by
  have h1 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |(1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| ≤ |x - y| := by
    intro x y hx hy
    have e : (1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹ = (y - x) * ((x + y) / ((1 + x ^ 2) * (1 + y ^ 2))) := by
      field_simp; ring
    rw [e, abs_mul, abs_sub_comm y x]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith [sq_nonneg (x - 1/2), sq_nonneg (y - 1/2), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have h2 : ∀ x : ℝ, 0 < (1 + x ^ 2)⁻¹ ∧ (1 + x ^ 2)⁻¹ ≤ 1 := fun x =>
    ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])⟩
  have h3 := h1 ‖u‖ ‖v‖ (norm_nonneg _) (norm_nonneg _)
  have h4 := abs_norm_sub_norm_le u v
  have hp : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
  have hp0 : 0 < π⁻¹ := by positivity
  obtain ⟨a0, a1⟩ := h2 ‖u‖
  obtain ⟨b0, b1⟩ := h2 ‖v‖
  have e : kap u - kap v = π⁻¹ * (((1 + ‖u‖ ^ 2)⁻¹ - (1 + ‖v‖ ^ 2)⁻¹) *
      ((1 + ‖u‖ ^ 2)⁻¹ + (1 + ‖v‖ ^ 2)⁻¹)) := by
    unfold kap; simp only [← inv_pow]; ring
  rw [e, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (add_pos a0 b0)]
  calc _ ≤ 1 * (‖u - v‖ * 2) := by
        gcongr
        · exact h3.trans h4
        · linarith
    _ = _ := by ring

/-- The point with polar coordinates `r, θ`. -/
def pol (r θ : ℝ) : ℂ := (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)

lemma pol_re (r θ : ℝ) : (pol r θ).re = r * cos θ := by
  unfold pol; rw [Complex.re_ofReal_mul]; simp only [Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
lemma pol_im (r θ : ℝ) : (pol r θ).im = r * sin θ := by
  unfold pol; rw [Complex.im_ofReal_mul]; simp only [Complex.add_im, Complex.ofReal_im,
    Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

lemma pol_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pol r θ‖ = r := by
  unfold pol
  rw [norm_mul, Complex.norm_real, norm_of_nonneg hr]
  have : ‖(Real.cos θ + Real.sin θ * Complex.I : ℂ)‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I θ
    rwa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
  rw [this, mul_one]

lemma pol_cont : Continuous fun p : ℝ × ℝ => pol p.1 p.2 := by unfold pol; fun_prop

/-- `1 + |pol r θ + w|²`. -/
def den (w : ℂ) (r θ : ℝ) : ℝ :=
  1 + r ^ 2 + 2 * r * (w.re * cos θ + w.im * sin θ) + (w.re ^ 2 + w.im ^ 2)

lemma den_eq (w : ℂ) (r θ : ℝ) : den w r θ = 1 + ‖pol r θ + w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : (pol r θ + w).re = r * cos θ + w.re := by rw [Complex.add_re, pol_re]
  have h2 : (pol r θ + w).im = r * sin θ + w.im := by rw [Complex.add_im, pol_im]
  rw [h1, h2]
  unfold den
  linear_combination (-r ^ 2) * sin_sq_add_cos_sq θ

lemma den_pos (w : ℂ) (r θ : ℝ) : 0 < den w r θ := by rw [den_eq]; positivity

/-- Radial derivative of the potential, times `r`. -/
def flow (w : ℂ) (r θ : ℝ) : ℝ := r * (r + (w.re * cos θ + w.im * sin θ)) / den w r θ
/-- Angular derivative of the potential, divided by `r`. -/
def swirl (w : ℂ) (r θ : ℝ) : ℝ := (w.im * cos θ - w.re * sin θ) / den w r θ
/-- Radial derivative of `flow`. -/
def dflow (w : ℂ) (r θ : ℝ) : ℝ := ((2 * r + (w.re * cos θ + w.im * sin θ)) * den w r θ -
  r * (r + (w.re * cos θ + w.im * sin θ)) * (2 * r + 2 * (w.re * cos θ + w.im * sin θ))) /
    den w r θ ^ 2
def dswirl (w : ℂ) (r θ : ℝ) : ℝ := (-(w.re * cos θ + w.im * sin θ) * den w r θ -
  (w.im * cos θ - w.re * sin θ) * (2 * r * (w.im * cos θ - w.re * sin θ))) / den w r θ ^ 2

lemma den_cont : Continuous fun p : ℂ × ℝ × ℝ => den p.1 p.2.1 p.2.2 := by unfold den; fun_prop
lemma flow_cont : Continuous fun p : ℂ × ℝ × ℝ => flow p.1 p.2.1 p.2.2 := by
  have a : Continuous fun p : ℂ × ℝ × ℝ =>
    p.2.1 * (p.2.1 + (p.1.re * cos p.2.2 + p.1.im * sin p.2.2)) := by fun_prop
  exact a.div den_cont fun p => (den_pos _ _ _).ne'
lemma dflow_cont (w : ℂ) : Continuous fun p : ℝ × ℝ => dflow w p.1 p.2 := by
  have b : Continuous fun p : ℝ × ℝ => den w p.1 p.2 := by unfold den; fun_prop
  have a : Continuous fun p : ℝ × ℝ => (2 * p.1 + (w.re * cos p.2 + w.im * sin p.2)) * den w p.1 p.2 -
      p.1 * (p.1 + (w.re * cos p.2 + w.im * sin p.2)) *
        (2 * p.1 + 2 * (w.re * cos p.2 + w.im * sin p.2)) := by fun_prop
  exact a.div (b.pow 2) fun p => pow_ne_zero _ (den_pos _ _ _).ne'
lemma dswirl_cont (w : ℂ) : Continuous fun p : ℝ × ℝ => dswirl w p.1 p.2 := by
  have b : Continuous fun p : ℝ × ℝ => den w p.1 p.2 := by unfold den; fun_prop
  have a : Continuous fun p : ℝ × ℝ => -(w.re * cos p.2 + w.im * sin p.2) * den w p.1 p.2 -
      (w.im * cos p.2 - w.re * sin p.2) * (2 * p.1 * (w.im * cos p.2 - w.re * sin p.2)) := by
    fun_prop
  exact a.div (b.pow 2) fun p => pow_ne_zero _ (den_pos _ _ _).ne'

lemma dflow_t (w : ℂ) (x : ℝ) : Continuous fun θ : ℝ => dflow w x θ :=
  Continuous.comp (g := fun p : ℝ × ℝ => dflow w p.1 p.2) (f := fun θ : ℝ => (x, θ))
    (dflow_cont w) (by fun_prop)
lemma dflow_r (w : ℂ) (θ : ℝ) : Continuous fun x : ℝ => dflow w x θ :=
  Continuous.comp (g := fun p : ℝ × ℝ => dflow w p.1 p.2) (f := fun x : ℝ => (x, θ))
    (dflow_cont w) (by fun_prop)
lemma dswirl_t (w : ℂ) (x : ℝ) : Continuous fun θ : ℝ => dswirl w x θ :=
  Continuous.comp (g := fun p : ℝ × ℝ => dswirl w p.1 p.2) (f := fun θ : ℝ => (x, θ))
    (dswirl_cont w) (by fun_prop)
lemma flow_t (w : ℂ) (x : ℝ) : Continuous fun θ : ℝ => flow w x θ :=
  Continuous.comp (g := fun p : ℂ × ℝ × ℝ => flow p.1 p.2.1 p.2.2)
    (f := fun θ : ℝ => (w, x, θ)) flow_cont (by fun_prop)

lemma flow_deriv (w : ℂ) (r θ : ℝ) : HasDerivAt (fun r => flow w r θ) (dflow w r θ) r := by
  set m := w.re * cos θ + w.im * sin θ with hm
  have h1 : HasDerivAt (fun r : ℝ => r * (r + m)) (2 * r + m) r :=
    ((hasDerivAt_id r).mul ((hasDerivAt_id r).add_const m)).congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun r : ℝ => den w r θ) (2 * r + 2 * m) r := by
    have := (((hasDerivAt_pow 2 r).const_add 1).add
      (((hasDerivAt_id r).const_mul 2).mul_const m)).add_const (w.re ^ 2 + w.im ^ 2)
    exact this.congr_deriv (by simp)
  exact h1.div h2 (den_pos w r θ).ne'

lemma swirl_deriv (w : ℂ) (r θ : ℝ) : HasDerivAt (fun θ => swirl w r θ) (dswirl w r θ) θ := by
  have hm : HasDerivAt (fun θ => w.re * cos θ + w.im * sin θ) (w.im * cos θ - w.re * sin θ) θ :=
    (((hasDerivAt_cos θ).const_mul w.re).add ((hasDerivAt_sin θ).const_mul w.im)).congr_deriv
      (by ring)
  have hm' : HasDerivAt (fun θ => w.im * cos θ - w.re * sin θ)
      (-(w.re * cos θ + w.im * sin θ)) θ :=
    (((hasDerivAt_cos θ).const_mul w.im).sub ((hasDerivAt_sin θ).const_mul w.re)).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun θ : ℝ => den w r θ) (2 * r * (w.im * cos θ - w.re * sin θ)) θ :=
    ((hm.const_mul (2 * r)).const_add (1 + r ^ 2)).add_const (w.re ^ 2 + w.im ^ 2)
  exact hm'.div h2 (den_pos w r θ).ne'

lemma laplace (w : ℂ) (r θ : ℝ) :
    dflow w r θ + dswirl w r θ = 2 * π * (r * kap (pol r θ + w)) := by
  have hD := (den_pos w r θ).ne'
  have hk : kap (pol r θ + w) = π⁻¹ * (den w r θ ^ 2)⁻¹ := by rw [den_eq]; rfl
  rw [hk]
  unfold dflow dswirl
  rw [← add_div]
  have hp := pi_ne_zero
  field_simp
  unfold den
  linear_combination (-(2 * r * (w.re ^ 2 + w.im ^ 2))) * sin_sq_add_cos_sq θ

/-- Mean flow through the circle of radius `r`. -/
def flux (w : ℂ) (r : ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (-π)..π, flow w r θ

def ann (r s : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ ≤ s}

lemma ann_meas (r s : ℝ) : MeasurableSet (ann r s) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- Integration over an annulus in polar coordinates. -/
lemma ann_polar {h : ℂ → ℝ} (hh : Continuous h) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∫ z in ann r s, h z = ∫ x in r..s, ∫ θ in (-π)..π, x * h (pol x θ) := by
  rw [← MeasureTheory.integral_indicator (ann_meas r s), ← Complex.integral_comp_polarCoord_symm]
  have hT : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  rw [hT]
  have hc : Continuous fun p : ℝ × ℝ => p.1 * h (pol p.1 p.2) :=
    continuous_fst.mul (hh.comp pol_cont)
  have e1 : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p.1 • (ann r s).indicator h (Complex.polarCoord.symm p) =
      (Ioc r s ×ˢ Ioo (-π) π).indicator (fun p => p.1 * h (pol p.1 p.2)) p := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have hq : Complex.polarCoord.symm p = pol p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply]; rfl
    rw [hq]
    by_cases hi : p.1 ∈ Ioc r s
    · rw [indicator_of_mem (show pol p.1 p.2 ∈ ann r s by
        unfold ann; rw [mem_ofPred, pol_norm hp0.le]; exact hi),
        indicator_of_mem (show p ∈ Ioc r s ×ˢ Ioo (-π) π from ⟨hi, hp.2⟩)]
      rfl
    · rw [indicator_of_notMem (show pol p.1 p.2 ∉ ann r s by
        unfold ann; rw [mem_ofPred, pol_norm hp0.le]; exact hi),
        indicator_of_notMem (show p ∉ Ioc r s ×ˢ Ioo (-π) π from fun hh => hi hh.1), smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e1,
    setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  have e2 : Ioi (0:ℝ) ×ˢ Ioo (-π) π ∩ Ioc r s ×ˢ Ioo (-π) π = Ioc r s ×ˢ Ioo (-π) π :=
    inter_eq_right.mpr (prod_mono (fun x hx => hr.trans_lt hx.1) subset_rfl)
  rw [e2, Measure.volume_eq_prod, setIntegral_prod]
  · rw [integral_of_le hrs]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    simp only
    rw [integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
  · refine (hc.continuousOn.integrableOn_compact (K := Icc r s ×ˢ Icc (-π) π)
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)

/-- Gauss's law. -/
theorem gauss (w : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∫ z in ann r s, kap (z + w) = flux w s - flux w r := by
  rw [ann_polar (h := fun z => kap (z + w)) (kap_cont.comp (by fun_prop)) hr hrs]
  have dfc := dflow_cont w
  have e1 : ∀ x : ℝ, ∫ θ in (-π)..π, x * kap (pol x θ + w) =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, dflow w x θ := by
    intro x
    have h1 : Continuous fun θ => dflow w x θ := dflow_t w x
    have h2 : Continuous fun θ => dswirl w x θ := dswirl_t w x
    have h3 : ∫ θ in (-π)..π, dswirl w x θ = 0 := by
      rw [integral_eq_sub_of_hasDerivAt (fun θ _ => swirl_deriv w x θ) (h2.intervalIntegrable _ _)]
      simp [swirl, den]
    have h4 : ∀ θ, x * kap (pol x θ + w) = (2 * π)⁻¹ * (dflow w x θ + dswirl w x θ) := by
      intro θ; rw [laplace]; have := pi_ne_zero; field_simp
    simp only [h4]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _), h3, add_zero]
  simp only [e1]
  rw [intervalIntegral.integral_const_mul]
  unfold flux
  rw [← mul_sub]
  congr 1
  have swap : ∫ x in r..s, ∫ θ in (-π)..π, dflow w x θ =
      ∫ θ in (-π)..π, ∫ x in r..s, dflow w x θ := by
    apply intervalIntegral_intervalIntegral_swap
    exact (dfc.continuousOn.integrableOn_compact (K := uIcc r s ×ˢ uIcc (-π) π)
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [swap, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun θ _ => ?_
    exact integral_eq_sub_of_hasDerivAt (fun x _ => flow_deriv w x θ)
      ((dflow_r w θ).intervalIntegrable _ _)
  · exact (flow_t w s).intervalIntegrable _ _
  · exact (flow_t w r).intervalIntegrable _ _

lemma flux_zero (w : ℂ) : flux w 0 = 0 := by simp [flux, flow]

lemma flux_mono (w : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : flux w r ≤ flux w s := by
  have := gauss w hr hrs
  have h : 0 ≤ ∫ z in ann r s, kap (z + w) := integral_nonneg fun z => (kap_pos _).le
  linarith

lemma flux_nonneg (w : ℂ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ flux w r := by
  rw [← flux_zero w]; exact flux_mono w le_rfl hr

/-- `flow` is close to one far out. -/
lemma flow_far {w : ℂ} {r Y : ℝ} (hw : ‖w‖ ≤ Y) (hr : Y < r) (θ : ℝ) :
    1 - (1 + Y) / (r - Y) ≤ flow w r θ ∧ flow w r θ ≤ 1 + (1 + Y) / (r - Y) := by
  have hY : 0 ≤ Y := (norm_nonneg w).trans hw
  set u := pol r θ + w
  have hu : r - Y ≤ ‖u‖ := by
    have h1 := norm_sub_le u w
    have h2 : u - w = pol r θ := by simp [u]
    rw [h2, pol_norm (hY.trans hr.le)] at h1
    linarith
  have hp : 0 < r - Y := by linarith
  have hu0 := hp.trans_le hu
  have key : flow w r θ = 1 - (1 + (w * (starRingEnd ℂ) u).re) / den w r θ := by
    have hD := (den_pos w r θ).ne'
    have h1 : u.re = r * cos θ + w.re := by simp only [u]; rw [Complex.add_re, pol_re]
    have h2 : u.im = r * sin θ + w.im := by simp only [u]; rw [Complex.add_im, pol_im]
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, h1, h2]
    unfold flow
    field_simp
    unfold den; ring
  have h3 : |(w * (starRingEnd ℂ) u).re| ≤ Y * ‖u‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]; gcongr
  have h4 : |(1 + (w * (starRingEnd ℂ) u).re) / den w r θ| ≤ (1 + Y) / (r - Y) := by
    rw [abs_div, abs_of_pos (den_pos w r θ), div_le_div_iff₀ (den_pos w r θ) hp, den_eq]
    change |1 + (w * (starRingEnd ℂ) u).re| * (r - Y) ≤ (1 + Y) * (1 + ‖u‖ ^ 2)
    have h5 : |1 + (w * (starRingEnd ℂ) u).re| ≤ 1 + Y * ‖u‖ :=
      (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    calc _ ≤ (1 + Y * ‖u‖) * ‖u‖ := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖u‖ - 1), mul_nonneg hY (sq_nonneg ‖u‖)]
  rw [key]
  constructor <;> linarith [abs_le.mp h4]

lemma flux_far {w : ℂ} {r Y : ℝ} (hw : ‖w‖ ≤ Y) (hr : Y < r) :
    1 - (1 + Y) / (r - Y) ≤ flux w r ∧ flux w r ≤ 1 + (1 + Y) / (r - Y) := by
  have hc : Continuous fun θ => flow w r θ :=
    flow_t w r
  have hp : -π ≤ π := by linarith [pi_pos]
  have h2 : (0:ℝ) < 2 * π := by positivity
  have hk : ∀ k : ℝ, k = (2 * π)⁻¹ * ∫ _θ in (-π)..π, k := fun k => by
    rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; field_simp; ring
  constructor
  · rw [hk (1 - (1 + Y) / (r - Y))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr h2).le
    exact intervalIntegral.integral_mono_on hp (by simp) (hc.intervalIntegrable _ _)
      fun θ _ => (flow_far hw hr θ).1
  · rw [hk (1 + (1 + Y) / (r - Y))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr h2).le
    exact intervalIntegral.integral_mono_on hp (hc.intervalIntegrable _ _) (by simp)
      fun θ _ => (flow_far hw hr θ).2

lemma ann_finite (r s : ℝ) : volume (ann r s) < ⊤ := by
  refine (measure_mono (t := Metric.closedBall 0 s) fun z hz => ?_).trans_lt
    measure_closedBall_lt_top
  rw [mem_closedBall_zero_iff]; exact hz.2

lemma flux_zero_center {r : ℝ} (hr : 0 ≤ r) : flux 0 r = r ^ 2 / (1 + r ^ 2) := by
  have h : ∀ θ, flow 0 r θ = r ^ 2 / (1 + r ^ 2) := fun θ => by simp [flow, den, sq]
  unfold flux
  simp only [h]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have := pi_ne_zero
  field_simp; ring

/-- The weight is a probability density. -/
theorem kap_weight : Weight kap := by
  have cover : AECover volume Filter.atTop fun n : ℕ => ann 0 (n : ℝ) := by
    refine ⟨?_, fun n => ann_meas _ _⟩
    have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with z hz
    filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
    exact ⟨norm_pos_iff.mpr hz, (Nat.le_ceil _).trans (by exact_mod_cast hn)⟩
  have fi : ∀ n : ℕ, IntegrableOn kap (ann 0 (n:ℝ)) := fun n =>
    Integrable.mono' (g := fun _ => (1:ℝ)) (integrableOn_const (ann_finite _ _).ne)
      kap_cont.aestronglyMeasurable (.of_forall fun z => by
        rw [norm_of_nonneg (kap_pos z).le]; exact kap_le_one z)
  have val : ∀ n : ℕ, ∫ z in ann 0 (n:ℝ), kap z = 1 - 1 / (1 + (n:ℝ) ^ 2) := fun n => by
    have h := gauss 0 le_rfl (Nat.cast_nonneg n)
    simp only [add_zero] at h
    rw [h, flux_zero, flux_zero_center (Nat.cast_nonneg n)]
    field_simp; ring
  have lim : Filter.Tendsto (fun n : ℕ => ∫ z in ann 0 (n:ℝ), kap z) Filter.atTop (nhds 1) := by
    simp only [val]
    have h1 : Filter.Tendsto (fun n : ℕ => 1 + (n:ℝ) ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _
        ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    simpa using (h1.const_div_atTop (1:ℝ)).const_sub 1
  have nn : ∀ᵐ z : ℂ, 0 ≤ kap z := .of_forall fun z => (kap_pos z).le
  exact ⟨kap_cont, fun z => (kap_pos z).le, kap_le_one, fun z => by simp [kap],
    cover.integrable_of_integral_tendsto_of_nonneg_ae 1 fi nn lim,
    cover.integral_eq_of_tendsto_of_nonneg_ae 1 nn fi lim⟩

end Dense
