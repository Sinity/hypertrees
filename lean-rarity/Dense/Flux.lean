import Dense.Rot

/-! Averaged fluxes: monotonicity, continuity and a uniform tail bound. -/
noncomputable section
namespace Dense
open MeasureTheory Real Set

variable {N d : ℕ}

/-- Averaged flux. -/
def Gf (η : Measure ℂ) (r : ℝ) : ℝ := ∫ w, flux w r ∂η

lemma flux_le (w : ℂ) {r : ℝ} (hr : 0 ≤ r) : |flux w r| ≤ r := by
  have e : flux w r = ∫ θ, flow w r θ ∂unif := by rw [int_unif]; rfl
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := unif) (f := fun θ => flow w r θ) (C := r)
    (.of_forall fun θ => flow_bound w hr θ)
  simpa using this

section
variable (η : Measure ℂ) [IsProbabilityMeasure η]

lemma flux_int {r : ℝ} (hr : 0 ≤ r) : Integrable (fun w => flux w r) η :=
  bint (flux_cont r) fun w => flux_le w hr

lemma Gf_ann {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∫ z in ann r s, dens kap η z = Gf η s - Gf η r := by
  have : IsFiniteMeasure (volume.restrict (ann r s)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact ann_finite r s⟩
  have hc : Continuous fun p : ℂ × ℂ => kap (p.1 + p.2) := kap_cont.comp (by fun_prop)
  have hi : Integrable (fun p : ℂ × ℂ => kap (p.1 + p.2)) ((volume.restrict (ann r s)).prod η) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (.of_forall fun p => by
      rw [norm_of_nonneg (kap_pos _).le]; exact kap_le_one _)
  unfold dens Gf
  rw [integral_integral_swap (f := fun z w => kap (z + w)) hi]
  simp only [gauss _ hr hrs]
  exact integral_sub (flux_int η (hr.trans hrs)) (flux_int η hr)

lemma kdens_pos (z : ℂ) : 0 < dens kap η z := by
  unfold dens
  rw [integral_pos_iff_support_of_nonneg (fun w => (kap_pos _).le)
    (bint (h := fun w => kap (z + w)) (b := 1) (kap_cont.comp (by fun_prop)) fun w => by
      rw [abs_of_pos (kap_pos _)]; exact kap_le_one _)]
  have : Function.support (fun w => kap (z + w)) = univ := by
    ext w; simp [(kap_pos _).ne']
  rw [this, measure_univ]; exact one_pos

lemma Gf_strict {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) : Gf η r < Gf η s := by
  rw [← sub_pos, ← Gf_ann η hr hrs.le]
  have hi : IntegrableOn (dens kap η) (ann r s) :=
    ((kap_dens_cont η).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) s)).mono_set
      fun z hz => by rw [mem_closedBall_zero_iff]; exact hz.2
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => (kdens_pos η z).le) hi]
  have e : Function.support (dens kap η) = univ := by ext w; simp [(kdens_pos η w).ne']
  rw [e, univ_inter]
  have ho : IsOpen {z : ℂ | r < ‖z‖ ∧ ‖z‖ < s} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine (ho.measure_pos volume ⟨(((r + s) / 2 : ℝ) : ℂ), ?_⟩).trans_le
    (measure_mono fun z hz => ⟨hz.1, hz.2.le⟩)
  change r < _ ∧ _ < s
  rw [Complex.norm_real, norm_of_nonneg (by linarith)]
  constructor <;> linarith

lemma Gf_zero : Gf η 0 = 0 := by simp [Gf, flux_zero]

lemma Gf_cont (T : ℝ) : ContinuousOn (Gf η) (Icc 0 T) := by
  unfold Gf
  refine continuousOn_of_dominated (bound := fun _ => T)
    (fun r _ => (flux_cont r).aestronglyMeasurable)
    (fun r hr => .of_forall fun w => (flux_le w hr.1).trans hr.2) (integrable_const _)
    (.of_forall fun w => Continuous.continuousOn ?_)
  unfold flux
  refine continuous_const.mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact Continuous.comp (g := fun p : ℂ × ℝ × ℝ => flow p.1 p.2.1 p.2.2)
    (f := fun p : ℝ × ℝ => (w, p.1, p.2)) flow_cont (by fun_prop)
end

/-- Uniform tail bound from a first moment. -/
lemma Gf_tail {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) {δ C t : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC : δ * ∑ l, p l * max (ρ l) 0 ≤ C) (ht : 0 < t) (htC : d * C ≤ δ / 2 * (δ * t)) :
    1 - δ ≤ Gf (sumLaw d (circ p ρ)) (d * exp t + 2 * (1 + d * exp t) / δ) := by
  have := hp.probBase
  set Y := d * exp t
  have Y0 : 0 ≤ Y := by positivity
  set T := Y + 2 * (1 + Y) / δ
  have hT : Y < T := by simp only [T]; linarith [show 0 < 2 * (1 + Y) / δ by positivity]
  have hT0 := Y0.trans hT.le
  have hq : (1 + Y) / (T - Y) = δ / 2 := by
    simp only [T, add_sub_cancel_left]; field_simp
  unfold Gf
  rw [← pi_circ hp ρ, integral_map (tot_meas ρ).aemeasurable (flux_cont _).aestronglyMeasurable]
  let S : (Fin d → Fin N × ℝ) → ℝ := fun x => ∑ j, max (ρ (x j).1) 0
  have mm : Measurable fun y : Fin N × ℝ => max (ρ y.1) 0 :=
    (measurable_of_finite fun l => max (ρ l) 0).comp measurable_fst
  have im : Integrable (fun y : Fin N × ℝ => max (ρ y.1) 0) (base p) :=
    Integrable.of_bound mm.aestronglyMeasurable ‖ρ‖ (.of_forall fun y => by
      rw [norm_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (norm_le_pi_norm ρ _)) (norm_nonneg _))
  have ij : ∀ j : Fin d, Integrable (fun x : Fin d → Fin N × ℝ => max (ρ (x j).1) 0)
      (Measure.pi fun _ => base p) := fun j =>
    (measurePreserving_eval (fun _ : Fin d => base p) j).integrable_comp_of_integrable im
  have vj : ∀ j : Fin d, ∫ x : Fin d → Fin N × ℝ, max (ρ (x j).1) 0 ∂(Measure.pi fun _ => base p) =
      ∑ l, p l * max (ρ l) 0 := fun j => by
    have h := integral_map (μ := Measure.pi fun _ : Fin d => base p) (φ := fun x => x j)
      (measurable_pi_apply j).aemeasurable (f := fun y : Fin N × ℝ => max (ρ y.1) 0)
      mm.aestronglyMeasurable
    have e : (Measure.pi fun _ : Fin d => base p).map (fun x => x j) = base p :=
      (measurePreserving_eval (fun _ : Fin d => base p) j).map_eq
    rw [e] at h
    rw [← h, int_base hp im]
    simp
  have iS : Integrable S (Measure.pi fun _ => base p) := integrable_finsetSum _ fun j _ => ij j
  have vS : ∫ x, S x ∂(Measure.pi fun _ => base p) = d * ∑ l, p l * max (ρ l) 0 := by
    simp only [S]
    rw [integral_finsetSum _ fun j _ => ij j]
    simp only [vj]; simp
  have pw : ∀ x : Fin d → Fin N × ℝ, (1 - δ / 2) * (1 - S x / t) ≤ flux (tot ρ x) T := by
    intro x
    rcases le_total t (S x) with h | h
    · have h1 : 1 ≤ S x / t := by rwa [le_div_iff₀ ht, one_mul]
      have := flux_nonneg (tot ρ x) hT0
      nlinarith
    · have hn : ‖tot ρ x‖ ≤ Y := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _j : Fin d, exp t := Finset.sum_le_sum fun j _ => by
              rw [pt_norm]
              refine exp_le_exp.mpr ((le_max_left (ρ (x j).1) 0).trans (le_trans ?_ h))
              exact Finset.single_le_sum (f := fun j => max (ρ (x j).1) 0)
                (fun j _ => le_max_right _ _) (Finset.mem_univ j)
          _ = _ := by simp [Y]
      have h2 := (flux_far hn hT).1
      rw [hq] at h2
      have h3 : 0 ≤ S x / t := div_nonneg (Finset.sum_nonneg fun j _ => le_max_right _ _) ht.le
      nlinarith
  have iF : Integrable (fun x : Fin d → Fin N × ℝ => flux (tot ρ x) T) (Measure.pi fun _ => base p) :=
    Integrable.of_bound ((flux_cont T).measurable.comp (tot_meas ρ)).aestronglyMeasurable T
      (.of_forall fun x => flux_le _ hT0)
  have main := integral_mono (((integrable_const (1:ℝ)).sub (iS.div_const t)).const_mul (1 - δ / 2)) iF pw
  refine le_trans ?_ main
  rw [integral_const_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (iS.div_const t), integral_div, vS]
  simp only [integral_const, probReal_univ, one_smul]
  have h4 : d * (∑ l, p l * max (ρ l) 0) / t ≤ δ / 2 := by
    rw [div_le_iff₀ ht]
    have : δ * (d * ∑ l, p l * max (ρ l) 0) ≤ δ * (δ / 2 * t) := by
      calc _ = d * (δ * ∑ l, p l * max (ρ l) 0) := by ring
        _ ≤ d * C := by gcongr
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left this hδ
  nlinarith

end Dense
