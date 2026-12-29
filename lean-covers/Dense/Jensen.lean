import Dense.Jac
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Change of reference measure: `log N ≥ E log (F/∏f) ` when `∫ F ≤ N`. -/
noncomputable section
namespace Dense
open MeasureTheory Real Finset
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

lemma pi_density (f : ℂ → ℝ≥0) (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure ℂ).withDensity fun z => (f z : ℝ≥0∞))] :
    (Measure.pi fun _ : ι => (volume : Measure ℂ).withDensity fun z => (f z : ℝ≥0∞)) =
      (volume : Measure (ι → ℂ)).withDensity fun t => ((∏ i, f (t i) : ℝ≥0) : ℝ≥0∞) := by
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  let g : ι → ℂ → ℝ := fun i => (s i).indicator fun z => (f z : ℝ)
  have g0 : ∀ i z, 0 ≤ g i z := fun i z => Set.indicator_nonneg (fun _ _ => NNReal.coe_nonneg _) z
  have ge : ∀ i z, ENNReal.ofReal (g i z) = (s i).indicator (fun z => (f z : ℝ≥0∞)) z := by
    intro i z
    by_cases h : z ∈ s i <;> simp [g, h]
  have hfi : Integrable (fun z => (f z : ℝ)) := by
    have h1 : ∫⁻ z, (f z : ℝ≥0∞) = 1 := by
      have := measure_univ (μ := (volume : Measure ℂ).withDensity fun z => (f z : ℝ≥0∞))
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    refine ⟨hf.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => NNReal.coe_nonneg _)]
    simp [h1]
  have gi : ∀ i, Integrable (g i) := fun i => hfi.indicator (hs i)
  have h1 : ∀ t : ι → ℂ, (Set.univ.pi s).indicator
      (fun t => ((∏ i, f (t i) : ℝ≥0) : ℝ≥0∞)) t = ENNReal.ofReal (∏ i, g i (t i)) := by
    intro t
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => g0 i _]
    simp only [ge]
    by_cases h : t ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h, ENNReal.ofNNReal_finsetProd]
      refine prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (h i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_univ_pi, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp only [h1]
  have gp : Integrable (fun t : ι → ℂ => ∏ i, g i (t i)) := Integrable.fintype_prod gi
  rw [← ofReal_integral_eq_lintegral_ofReal gp
    (.of_forall fun t => prod_nonneg fun i _ => g0 i _), integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (g0 i)]
  refine prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (gi i) (.of_forall (g0 i)), withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  simp only [ge]

/-- Jensen's inequality for the logarithm against the product density. -/
theorem jensen (f : ℂ → ℝ≥0) (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure ℂ).withDensity fun z => (f z : ℝ≥0∞))]
    (F : (ι → ℂ) → ℝ) (hF : Integrable F) (F0 : ∀ t, 0 ≤ F t) {N : ℝ} (hN : 0 < N)
    (hFN : ∫ t, F t ≤ N)
    (Fp : ∀ᵐ t ∂(Measure.pi fun _ : ι => (volume : Measure ℂ).withDensity
      fun z => (f z : ℝ≥0∞)), 0 < F t)
    (lF : Integrable (fun t => log (F t)) (Measure.pi fun _ : ι => (volume : Measure ℂ).withDensity
      fun z => (f z : ℝ≥0∞)))
    (lf : Integrable (fun z => log (f z)) ((volume : Measure ℂ).withDensity
      fun z => (f z : ℝ≥0∞))) :
    ∫ t, log (F t) ∂(Measure.pi fun _ : ι => (volume : Measure ℂ).withDensity
      fun z => (f z : ℝ≥0∞)) - Fintype.card ι * ∫ z, log (f z) ∂((volume : Measure ℂ).withDensity
      fun z => (f z : ℝ≥0∞)) ≤ log N := by
  set μ := (volume : Measure ℂ).withDensity fun z => (f z : ℝ≥0∞)
  set P := Measure.pi fun _ : ι => μ
  have hP : P = (volume : Measure (ι → ℂ)).withDensity
    fun t => ((∏ i, f (t i) : ℝ≥0) : ℝ≥0∞) := pi_density f hf
  let p : (ι → ℂ) → ℝ≥0 := fun t => ∏ i, f (t i)
  have hp : Measurable p := by unfold p; fun_prop
  have fpos : ∀ᵐ z ∂μ, 0 < f z := by
    have := ae_withDensity_iff (μ := (volume : Measure ℂ)) (p := fun z => 0 < f z)
      hf.coe_nnreal_ennreal
    exact this.mpr (.of_forall fun z h => pos_iff_ne_zero.mpr (by simpa using h))
  have ev : ∀ i, MeasurePreserving (fun t : ι → ℂ => t i) P μ :=
    fun i => measurePreserving_eval (fun _ : ι => μ) i
  have ppos : ∀ᵐ t ∂P, ∀ i, 0 < f (t i) :=
    ae_all_iff.mpr fun i => (ev i).quasiMeasurePreserving.ae fpos
  have hsm : ∀ t, p t • (F t / p t) = if p t = 0 then 0 else F t := by
    intro t
    split_ifs with h
    · simp [h]
    · have : (p t : ℝ) ≠ 0 := by exact_mod_cast h
      rw [NNReal.smul_def, smul_eq_mul]; field_simp
  have iq : Integrable (fun t => F t / p t) P := by
    rw [hP, integrable_withDensity_iff_integrable_smul hp]
    simp only [hsm]
    refine hF.mono ?_ (.of_forall fun t => ?_)
    · have hset : MeasurableSet {t | p t = 0} := hp (measurableSet_singleton 0)
      have := hF.aestronglyMeasurable.indicator hset.compl
      refine this.congr (.of_forall fun t => ?_)
      by_cases h : p t = 0 <;> simp [Set.indicator, h]
    · split_ifs <;> simp
  have eq : ∫ t, F t / p t ∂P ≤ N := by
    rw [hP, integral_withDensity_eq_integral_smul hp]
    refine le_trans (integral_mono_of_nonneg (.of_forall fun t => ?_) hF (.of_forall fun t => ?_)) hFN
    · simp only [hsm]; split_ifs; exacts [le_rfl, F0 t]
    · simp only [hsm]; split_ifs; exacts [F0 t, le_rfl]
  have ii : ∀ i, Integrable (fun t : ι → ℂ => log (f (t i))) P := fun i =>
    (ev i).integrable_comp_of_integrable lf
  have ei : ∀ i, ∫ t : ι → ℂ, log (f (t i)) ∂P = ∫ z, log (f z) ∂μ := fun i => by
    have h := integral_map (μ := P) (φ := fun t : ι → ℂ => t i) (f := fun z => log (f z))
      (measurable_pi_apply i).aemeasurable
      (measurable_log.comp hf.coe_nnreal_real).aestronglyMeasurable
    rw [(ev i).map_eq] at h
    exact h.symm
  have point : ∀ᵐ t ∂P, log (F t) - ∑ i, log (f (t i)) ≤ F t / p t / N + (log N - 1) := by
    filter_upwards [Fp, ppos] with t h1 h2
    have hpt : (0:ℝ) < p t := by
      have : 0 < p t := prod_pos fun i _ => h2 i
      exact_mod_cast this
    have h3 : ∑ i, log (f (t i)) = log (p t) := by
      simp only [p, NNReal.coe_prod]
      exact (log_prod fun i _ => by exact_mod_cast (h2 i).ne').symm
    have h4 := log_le_sub_one_of_pos (show 0 < F t / p t / N by positivity)
    rw [log_div (by positivity) hN.ne', log_div h1.ne' hpt.ne'] at h4
    rw [h3]; linarith
  have h := integral_mono_ae (lF.sub (integrable_finsetSum _ fun i _ => ii i))
    ((iq.div_const N).add (integrable_const (log N - 1))) point
  have e1 := (integral_sub lF (integrable_finsetSum univ fun i _ => ii i)).symm
  have e2 : ∫ t, ∑ i, log (f (t i)) ∂P = Fintype.card ι * ∫ z, log (f z) ∂μ := by
    rw [integral_finsetSum _ fun i _ => ii i]; simp [ei]
  have e3 := integral_add (iq.div_const N) (integrable_const (μ := P) (log N - 1))
  rw [e2] at e1
  have e4 : ∫ t, F t / p t / N ∂P ≤ 1 := by
    rw [integral_div, div_le_one hN]; exact eq
  have e5 : ∫ _t, (log N - 1) ∂P = log N - 1 := by simp
  calc _ = _ := e1
    _ ≤ _ := h
    _ = _ := e3
    _ ≤ _ := by rw [e5]; linarith

end Dense
