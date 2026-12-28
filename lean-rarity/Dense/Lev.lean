import Dense.Kap
import Dense.Law
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.Layercake

/-! Mixtures of finitely many centred circles. -/
noncomputable section
namespace Dense
open MeasureTheory Real Set

variable {N : ℕ}

/-- Law of the level. -/
def lev (p : Fin N → ℝ) : Measure (Fin N) := ∑ l, ENNReal.ofReal (p l) • Measure.dirac l
/-- Uniform angle. -/
def unif : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc (-π) π)
/-- Level and angle. -/
def base (p : Fin N → ℝ) : Measure (Fin N × ℝ) := (lev p).prod unif
/-- The point on the circle of its level. -/
def pt (ρ : Fin N → ℝ) (x : Fin N × ℝ) : ℂ := pol (exp (ρ x.1)) x.2
/-- Mixture of circles of radii `exp ρ`. -/
def circ (p ρ : Fin N → ℝ) : Measure ℂ := (base p).map (pt ρ)

instance : IsProbabilityMeasure unif := ⟨by
  have : (0:ℝ) < 2 * π := by positivity
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show (2 * π)⁻¹ * (π - -π) = 1 by field_simp; ring, ENNReal.ofReal_one]⟩

/-- Probability weights. -/
structure Wt (p : Fin N → ℝ) : Prop where
  pos : ∀ l, 0 < p l
  one : ∑ l, p l = 1

lemma Wt.prob {p : Fin N → ℝ} (hp : Wt p) : IsProbabilityMeasure (lev p) := ⟨by
  simp only [lev, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => (hp.pos l).le, hp.one, ENNReal.ofReal_one]⟩

lemma Wt.probBase {p : Fin N → ℝ} (hp : Wt p) : IsProbabilityMeasure (base p) := by
  have := hp.prob; unfold base; infer_instance

lemma Wt.probCirc {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) : IsProbabilityMeasure (circ p ρ) := by
  have := hp.probBase; unfold circ; infer_instance

lemma int_lev {p : Fin N → ℝ} (hp : Wt p) (f : Fin N → ℝ) : ∫ l, f l ∂(lev p) = ∑ l, p l * f l := by
  have h : ∀ l ∈ Finset.univ, Integrable f (ENNReal.ofReal (p l) • Measure.dirac l) := fun l _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [lev, integral_finsetSum_measure h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp.pos l).le, smul_eq_mul]

lemma int_unif (f : ℝ → ℝ) : ∫ θ, f θ ∂unif = (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ := by
  rw [unif, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith [pi_pos])]

lemma int_base {p : Fin N → ℝ} (hp : Wt p) {F : Fin N × ℝ → ℝ} (hF : Integrable F (base p)) :
    ∫ x, F x ∂(base p) = ∑ l, p l * ∫ θ, F (l, θ) ∂unif := by
  have := hp.prob
  unfold base at *
  rw [MeasureTheory.integral_prod _ hF, int_lev hp]

lemma pt_meas (ρ : Fin N → ℝ) : Measurable (pt ρ) := by
  have h : ∀ l, Measurable fun θ => pt ρ (l, θ) := fun l => by
    unfold pt pol; fun_prop
  exact measurable_from_prod_countable_right h

/-- Potential of the weight. -/
def Pot (u : ℂ) : ℝ := log (1 + ‖u‖ ^ 2) / 2

lemma Pot_cont : Continuous Pot := by
  have h : Continuous fun u : ℂ => 1 + ‖u‖ ^ 2 := by fun_prop
  have h2 : ∀ u : ℂ, 1 + ‖u‖ ^ 2 ≠ 0 := fun u => by positivity
  exact (h.log h2).div_const 2

lemma Pot_nonneg (u : ℂ) : 0 ≤ Pot u :=
  div_nonneg (log_nonneg (by nlinarith [sq_nonneg ‖u‖])) two_pos.le

lemma Pot_mono {u : ℂ} {R : ℝ} (h : ‖u‖ ≤ R) : Pot u ≤ log (1 + R ^ 2) / 2 := by
  unfold Pot
  have := norm_nonneg u
  gcongr

lemma log_le_Pot (u : ℂ) : log ‖u‖ ≤ Pot u := by
  unfold Pot
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h]; simp
  · have : log (‖u‖ ^ 2) ≤ log (1 + ‖u‖ ^ 2) := log_le_log (by positivity) (by linarith)
    rw [log_pow] at this; push_cast at this; linarith

lemma pol_t (r : ℝ) : Continuous fun θ => pol r θ := by unfold pol; fun_prop

lemma circleMap_pol (w : ℂ) (r θ : ℝ) : circleMap w r θ = pol r θ + w := by
  unfold circleMap pol
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_comm]

/-- Subharmonicity: the mean potential on a circle is at least the logarithm of its radius. -/
lemma Pot_avg (w : ℂ) {r : ℝ} (hr : 0 < r) :
    max (log r) 0 ≤ ∫ θ, Pot (pol r θ + w) ∂unif := by
  apply max_le
  · have h1 := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := 0) (c := w) hr.ne'
    simp only [sub_zero] at h1
    have h2 : log r ≤ circleAverage (fun z => log ‖z‖) w r := by
      rw [h1]; linarith [posLog_nonneg (x := r⁻¹ * ‖w‖)]
    refine h2.trans ?_
    have hi : CircleIntegrable (fun z : ℂ => log ‖z‖) w r :=
      MeromorphicOn.circleIntegrable_log_norm (f := fun z => z) (fun _ _ => by fun_prop)
    have hc : Continuous fun θ => Pot (circleMap w r θ) :=
      Pot_cont.comp (continuous_circleMap w r)
    have h3 : circleAverage (fun z => log ‖z‖) w r ≤ circleAverage Pot w r := by
      unfold circleAverage
      rw [smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact intervalIntegral.integral_mono_on (by positivity) hi (hc.intervalIntegrable _ _)
        fun θ _ => log_le_Pot _
    refine h3.trans (le_of_eq ?_)
    rw [int_unif]
    unfold circleAverage
    rw [smul_eq_mul]
    congr 1
    have hper : Function.Periodic (fun θ => Pot (circleMap w r θ)) (2 * π) := fun θ => by
      simp only [periodic_circleMap w r θ]
    have h4 := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at h4
    rw [h4]
    simp only [circleMap_pol]
  · exact integral_nonneg fun θ => Pot_nonneg _

lemma flow_eq (w : ℂ) (r θ : ℝ) :
    flow w r θ = (pol r θ * (starRingEnd ℂ) (pol r θ + w)).re / (1 + ‖pol r θ + w‖ ^ 2) := by
  rw [← den_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    pol_re, pol_im]
  unfold flow
  congr 1
  linear_combination (-r ^ 2) * sin_sq_add_cos_sq θ

lemma flow_bound (w : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : |flow w r θ| ≤ r := by
  rw [flow_eq, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖pol r θ + w‖ ^ 2),
    div_le_iff₀ (by positivity)]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, pol_norm hr]
  gcongr
  nlinarith [sq_nonneg (‖pol r θ + w‖ - 1)]

end Dense
