import Dense.Min
import Dense.Diag
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Rotation invariance and stability of convolution powers under Lipschitz tests. -/
noncomputable section
namespace Dense
open MeasureTheory Real Set

variable {N : ℕ}

lemma bint {μ : Measure ℂ} [IsFiniteMeasure μ] {h : ℂ → ℝ} (hc : Continuous h) {b : ℝ}
    (hb : ∀ z, |h z| ≤ b) : Integrable h μ :=
  Integrable.of_bound hc.aestronglyMeasurable b (.of_forall hb)

lemma int_circ {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) {h : ℂ → ℝ} (hc : Continuous h) {b : ℝ}
    (hb : ∀ z, |h z| ≤ b) :
    ∫ z, h z ∂(circ p ρ) = ∑ l, p l * ∫ θ, h (pol (exp (ρ l)) θ) ∂unif := by
  have := hp.probBase
  rw [circ, integral_map (pt_meas ρ).aemeasurable hc.aestronglyMeasurable]
  exact int_base hp (Integrable.of_bound (hc.measurable.comp (pt_meas ρ)).aestronglyMeasurable b
    (.of_forall fun x => hb _))

lemma pol_rot (r θ φ : ℝ) : pol 1 φ * pol r θ = pol r (θ + φ) := by
  apply Complex.ext
  · rw [Complex.mul_re, pol_re, pol_re, pol_im, pol_im, pol_re, cos_add]; ring
  · rw [Complex.mul_im, pol_re, pol_re, pol_im, pol_im, pol_im, sin_add]; ring

lemma pol_per (r : ℝ) : Function.Periodic (pol r) (2 * π) := fun θ => by
  unfold pol; rw [cos_add_two_pi, sin_add_two_pi]

lemma unif_rot (h : ℂ → ℝ) (r φ : ℝ) :
    ∫ θ, h (pol 1 φ * pol r θ) ∂unif = ∫ θ, h (pol r θ) ∂unif := by
  rw [int_unif, int_unif]
  congr 1
  simp only [pol_rot]
  have hper : Function.Periodic (fun θ => h (pol r θ)) (2 * π) := fun θ => by
    simp only [pol_per r θ]
  rw [intervalIntegral.integral_comp_add_right (fun θ => h (pol r θ)) φ]
  have h4 := hper.intervalIntegral_add_eq (-π + φ) (-π)
  rw [show -π + φ + 2 * π = π + φ by ring, show -π + 2 * π = π by ring] at h4
  exact h4

lemma circ_rot {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) (φ : ℝ) :
    (circ p ρ).map (fun z => pol 1 φ * z) = circ p ρ := by
  have := hp.probCirc ρ
  have hm : Continuous fun z : ℂ => pol 1 φ * z := by fun_prop
  have : IsProbabilityMeasure ((circ p ρ).map (fun z => pol 1 φ * z)) := by
    infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  have hb : ∀ z, |h z| ≤ ‖h‖ := fun z => h.norm_coe_le_norm z
  rw [integral_map hm.measurable.aemeasurable h.continuous.aestronglyMeasurable,
    int_circ hp ρ h.continuous hb,
    int_circ hp ρ (h := fun z => h (pol 1 φ * z)) (h.continuous.comp hm) (fun z => hb _)]
  simp only [unif_rot]

lemma sum_rot {μ : Measure ℂ} [IsProbabilityMeasure μ] {u : ℂ} (hu : μ.map (fun z => u * z) = μ)
    (m : ℕ) : (sumLaw m μ).map (fun z => u * z) = sumLaw m μ := by
  have hm : Measurable fun z : ℂ => u * z := by fun_prop
  have h := Measure.pi_map_pi (μ := fun _ : Fin m => μ) (f := fun _ z => u * z)
    (hμ := fun _ => by rw [hu]; infer_instance) fun _ => hm.aemeasurable
  rw [hu] at h
  have m1 : Measurable fun x : Fin m → ℂ => fun i => u * x i :=
    measurable_pi_iff.mpr fun i => hm.comp (measurable_pi_apply i)
  unfold sumLaw
  rw [Measure.map_map hm (by fun_prop)]
  conv_rhs => rw [← h, Measure.map_map (by fun_prop) m1]
  congr 1
  funext x
  simp [Finset.mul_sum]

/-- Radial symmetry of the smoothed density. -/
lemma dens_rot {η : Measure ℂ} (φ : ℝ) (hη : η.map (fun z => pol 1 φ * z) = η) (z : ℂ) :
    dens kap η (pol 1 φ * z) = dens kap η z := by
  unfold dens
  conv_lhs => rw [← hη]
  rw [integral_map (by fun_prop) (by have := kap_cont; fun_prop)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only
  rw [← mul_add]
  unfold kap
  rw [norm_mul, pol_norm zero_le_one, one_mul]

/-- One more summand. -/
lemma sum_succ (μ : Measure ℂ) [IsProbabilityMeasure μ] (m : ℕ) {h : ℂ → ℝ} (hc : Continuous h)
    {b : ℝ} (hb : ∀ z, |h z| ≤ b) :
    ∫ z, h z ∂(sumLaw (m+1) μ) = ∫ y, ∫ x, h (x + y) ∂μ ∂(sumLaw m μ) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0).symm
  have s1 : Measurable fun w : Fin (m+1) → ℂ => ∑ j, w j := by fun_prop
  have s2 : Measurable fun w : Fin m → ℂ => ∑ j, w j := by fun_prop
  have hc2 : Continuous fun p : ℂ × ℂ => h (p.1 + p.2) := hc.comp (by fun_prop)
  rw [sumLaw, integral_map s1.aemeasurable hc.aestronglyMeasurable,
    ← e.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have hi : Integrable (fun p : ℂ × (Fin m → ℂ) => h (p.1 + ∑ j, p.2 j))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    Integrable.of_bound (hc.comp (by fun_prop : Continuous fun p : ℂ × (Fin m → ℂ) =>
      p.1 + ∑ j, p.2 j)).aestronglyMeasurable b (.of_forall fun p => hb _)
  have e2 : ∀ p : ℂ × (Fin m → ℂ),
      h (∑ j, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℂ) 0).symm p j) =
      h (p.1 + ∑ j, p.2 j) := fun p => by
    rw [Fin.sum_univ_succAbove _ 0]
    simp [MeasurableEquiv.piFinSuccAbove]
  rw [integral_congr_ae (.of_forall e2), integral_prod_symm _ hi, sumLaw, integral_map s2.aemeasurable]
  exact hc2.stronglyMeasurable.integral_prod_left.aestronglyMeasurable

/-- Stability of convolution powers. -/
lemma sum_close {μ ν : Measure ℂ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}
    (hD : ∀ (h : ℂ → ℝ) (L b : ℝ), 0 ≤ L → Continuous h → (∀ z, |h z| ≤ b) →
      (∀ u v, |h u - h v| ≤ L * ‖u - v‖) → |∫ z, h z ∂μ - ∫ z, h z ∂ν| ≤ L * D) (m : ℕ) :
    ∀ (h : ℂ → ℝ) (L b : ℝ), 0 ≤ L → Continuous h → (∀ z, |h z| ≤ b) →
      (∀ u v, |h u - h v| ≤ L * ‖u - v‖) →
      |∫ z, h z ∂(sumLaw m μ) - ∫ z, h z ∂(sumLaw m ν)| ≤ m * (L * D) := by
  induction m with
  | zero =>
    intro h L b hL hc hb hl
    have : sumLaw 0 μ = sumLaw 0 ν := by
      unfold sumLaw; rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [this]; simp
  | succ m ih =>
    intro h L b hL hc hb hl
    rw [sum_succ μ m hc hb, sum_succ ν m hc hb]
    have shc : ∀ y, Continuous fun x => h (x + y) := fun y => hc.comp (by fun_prop)
    have Kb : ∀ (τ : Measure ℂ) [IsProbabilityMeasure τ] (y : ℂ), |∫ x, h (x + y) ∂τ| ≤ b := by
      intro τ _ y
      have := norm_integral_le_of_norm_le_const (μ := τ) (f := fun x => h (x + y)) (C := b)
        (.of_forall fun x => hb (x + y))
      simpa using this
    have Kl : ∀ (τ : Measure ℂ) [IsProbabilityMeasure τ] (u v : ℂ),
        |∫ x, h (x + u) ∂τ - ∫ x, h (x + v) ∂τ| ≤ L * ‖u - v‖ := by
      intro τ _ u v
      rw [← integral_sub (bint (shc u) fun x => hb _) (bint (shc v) fun x => hb _)]
      have := norm_integral_le_of_norm_le_const (μ := τ) (f := fun x => h (x + u) - h (x + v))
        (C := L * ‖u - v‖) (.of_forall fun x => by
          have := hl (x + u) (x + v)
          rwa [add_sub_add_left_eq_sub] at this)
      simpa using this
    have Kc : ∀ (τ : Measure ℂ) [IsProbabilityMeasure τ], Continuous fun y => ∫ x, h (x + y) ∂τ := by
      intro τ _
      refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => ?_).continuous
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]
      exact Kl τ u v
    have a1 : |∫ y, ∫ x, h (x + y) ∂μ ∂(sumLaw m μ) - ∫ y, ∫ x, h (x + y) ∂ν ∂(sumLaw m μ)| ≤ L * D := by
      rw [← integral_sub (bint (Kc μ) (Kb μ)) (bint (Kc ν) (Kb ν))]
      have := norm_integral_le_of_norm_le_const (μ := sumLaw m μ)
        (f := fun y => ∫ x, h (x + y) ∂μ - ∫ x, h (x + y) ∂ν) (C := L * D)
        (.of_forall fun y => hD _ L b hL (shc y) (fun x => hb _) fun u v => by
          have := hl (u + y) (v + y)
          rwa [add_sub_add_right_eq_sub] at this)
      simpa using this
    have a2 := ih (fun y => ∫ x, h (x + y) ∂ν) L b hL (Kc ν) (Kb ν) (Kl ν)
    push_cast
    calc _ ≤ _ := abs_sub_le _ (∫ y, ∫ x, h (x + y) ∂ν ∂(sumLaw m μ)) _
      _ ≤ L * D + m * (L * D) := add_le_add a1 a2
      _ = _ := by ring

lemma kap_dens_lip (η : Measure ℂ) [IsProbabilityMeasure η] (u v : ℂ) :
    |dens kap η u - dens kap η v| ≤ 2 * ‖u - v‖ := by
  unfold dens
  have hc : ∀ z, Continuous fun w => kap (z + w) := fun z => kap_cont.comp (by fun_prop)
  have hb : ∀ z, |kap z| ≤ 1 := fun z => by rw [abs_of_pos (kap_pos z)]; exact kap_le_one z
  rw [← integral_sub (bint (hc u) fun w => hb _) (bint (hc v) fun w => hb _)]
  have := norm_integral_le_of_norm_le_const (μ := η) (f := fun w => kap (u + w) - kap (v + w))
    (C := 2 * ‖u - v‖) (.of_forall fun w => by
      have := kap_lip (u + w) (v + w)
      rwa [add_sub_add_right_eq_sub] at this)
  simpa using this

lemma kap_dens_cont (η : Measure ℂ) [IsProbabilityMeasure η] : Continuous (dens kap η) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun u v => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact kap_dens_lip η u v

end Dense
