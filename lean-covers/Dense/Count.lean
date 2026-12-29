import Dense.Curv
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Dense.Diag
import Dense.Jensen
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The count of hypertrees is bounded below by one functional of a planar density. -/
noncomputable section
namespace Dense
open MeasureTheory ProbabilityTheory Real Finset HallCount SignedSimplex Matrix
open scoped ENNReal NNReal

/-- Planar law with density `f`. -/
abbrev law (f : ℂ → ℝ≥0) : Measure ℂ := (volume : Measure ℂ).withDensity fun z => (f z : ℝ≥0∞)

/-- A bounded even density supported in the disc of radius `R`. -/
structure Profile (f : ℂ → ℝ≥0) (R : ℝ) : Prop where
  meas : Measurable f
  prob : IsProbabilityMeasure (law f)
  supp : ∀ z, f z ≠ 0 → ‖z‖ ≤ R
  even : ∀ z, f (-z) = f z
  logint : Integrable (fun z => log (f z)) (law f)

lemma Profile.symm {f : ℂ → ℝ≥0} {R : ℝ} (h : Profile f R) :
    (law f).map (fun z => -z) = law f := by
  ext s hs
  have hn : Measurable fun z : ℂ => -z := measurable_neg
  rw [Measure.map_apply hn hs, withDensity_apply _ hs, withDensity_apply _ (hn hs)]
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℂ)).setLIntegral_comp_preimage hs
    h.meas.coe_nnreal_ennreal
  rw [← h1]
  simp only [h.even]

lemma Profile.ae_le {f : ℂ → ℝ≥0} {R : ℝ} (h : Profile f R) : ∀ᵐ z ∂(law f), ‖z‖ ≤ R := by
  exact (ae_withDensity_iff h.meas.coe_nnreal_ennreal).mpr
    (.of_forall fun z hz => h.supp z (by simpa using hz))

variable {V : Type} [Fintype V] [LinearOrder V]

lemma trees_pos (v : V) (d : ℕ) : 0 < (trees ℚ V d).card := by
  classical
  let S := univ.image (starFacet v d)
  have hi : Function.Injective (starFacet v d) := fun i j h => by
    have := (star_diag v d j i).mp (by rw [← h]; exact (star_diag v d i i).mpr rfl)
    exact this
  refine card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, (tree_iff ℚ v d S).mpr ⟨?_, ?_⟩⟩⟩
  · let e : Rows v d ≃ S := Equiv.ofBijective
      (fun i => ⟨starFacet v d i, mem_image_of_mem _ (mem_univ i)⟩)
      ⟨fun i j hij => hi (congrArg Subtype.val hij), fun ⟨x, hx⟩ => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact ⟨i, rfl⟩⟩
    rw [← linearIndependent_equiv e]
    exact star_independent ℚ v d
  · rw [card_image_of_injective _ hi, card_univ, rows_card]

/-- Error of the finite estimate. -/
def err (d : ℕ) (c b : ℝ) : ℝ :=
  (1 + 2 * (2 + 4 * |log c|) * (c⁻¹ + 1) ^ 2) / b + (2 + 4 * |log (c / b)|) * (d / (c ^ 2 * b))

theorem count_bound (v : V) (d : ℕ) (hd : d < Fintype.card V) {κ : ℂ → ℝ} (hκ : Weight κ)
    {f : ℂ → ℝ≥0} {R : ℝ} (hf : Profile f R) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ z, ‖z‖ ≤ (d + 1) * R → c ≤ κ z) (hR : 0 ≤ R) :
    ((Fintype.card V - 1).choose d : ℝ) *
      (log ((Fintype.card V - d : ℕ) : ℝ) + ∫ z, log (dens κ (sumLaw d (law f)) z) ∂(law f) -
        ∫ z, log (f z) ∂(law f) - err d c (Fintype.card V - d : ℕ)) ≤
      log ((trees ℚ V d).card : ℝ) := by
  classical
  have := hf.prob
  set μ := law f
  set b : ℝ := ((Fintype.card V - d : ℕ) : ℝ)
  have hb : 0 < b := Nat.cast_pos.mpr (by omega)
  let ι := Rows v d
  set P := Measure.pi fun _ : ι => μ
  have cardι : (Fintype.card ι : ℝ) = ((Fintype.card V - 1).choose d : ℝ) := by
    rw [rows_card]
  let A : (ι → ℂ) → Matrix ι ι ℝ := curv (bd v d) κ
  let ep : ∀ i : ι, Ext i → Fin d → ℝ := fun i => coef i
  have hep : ∀ i x j, ep i x j = 1 ∨ ep i x j = -1 := coef_sign
  have Adiag : ∀ t i, A t i i = κ (t i) + ∑ x : Ext i, κ (t i + sgnSum (side i x) (ep i x) t) :=
    curv_diag hκ
  have hec : ∀ i : ι, (Fintype.card (Ext i) : ℝ) + 1 = b := fun i => ext_card i hd
  have sup : ∀ᵐ t ∂P, ∀ i, ‖t i‖ ≤ R := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hf.ae_le
  have k0 : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ R) → ∀ i, c ≤ κ (t i) := fun t ht i =>
    hc _ ((ht i).trans (by nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]))
  have k1 : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ R) → ∀ i (x : Ext i),
      c ≤ κ (t i + sgnSum (side i x) (ep i x) t) := by
    intro t ht i x
    apply hc
    have h1 : ‖sgnSum (side i x) (ep i x) t‖ ≤ ∑ _j : Fin d, R := by
      refine norm_sum_le_of_le _ fun j _ => ?_
      rcases hep i x j with h | h <;> simp [h, ht]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    calc _ ≤ ‖t i‖ + ‖sgnSum (side i x) (ep i x) t‖ := norm_add_le _ _
      _ ≤ R + d * R := add_le_add (ht i) h1
      _ = _ := by ring
  have dl : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ R) → ∀ i, c * b ≤ A t i i := by
    intro t ht i
    rw [Adiag, ← hec i, mul_add, mul_one, add_comm]
    refine add_le_add (k0 t ht i) ?_
    have : c * Fintype.card (Ext i) = ∑ _x : Ext i, c := by simp [mul_comm]
    rw [this]
    exact sum_le_sum fun x _ => k1 t ht i x
  have du : ∀ (t : ι → ℂ) i, A t i i ≤ b := by
    intro t i
    rw [Adiag, ← hec i, add_comm]
    refine add_le_add ?_ (hκ.le_one _)
    have : (Fintype.card (Ext i) : ℝ) = ∑ _x : Ext i, (1:ℝ) := by simp
    rw [this]
    exact sum_le_sum fun x _ => hκ.le_one _
  have sy : ∀ (t : ι → ℂ) i j, A t i j = A t j i := fun t i j =>
    sum_congr rfl fun e _ => by ring
  -- deterministic determinant bound
  set K := 2 + 4 * |log (c / b)|
  have ld : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ R) → 0 < (A t).det ∧
      ∑ i, log (A t i i) - K * (Fintype.card ι * (b * d / (c * b) ^ 2)) ≤ log (A t).det :=
    fun t ht => logdet (A t) (sy t) hc0 (by positivity) hb (curv_low hκ t (k0 t ht)) (dl t ht) (du t)
      (curv_off hκ hd t)
  have Acont : ∀ i j, Continuous fun t => A t i j := by
    intro i j
    have := hκ.cont
    change Continuous fun t : ι → ℂ => ∑ e, κ (∑ i, (bd v d e i : ℂ) * t i) *
      (bd v d e i * bd v d e j)
    fun_prop
  have dcont : Continuous fun t => (A t).det := Continuous.matrix_det
    (continuous_matrix fun i j => Acont i j)
  have ldi : ∀ i, Integrable (fun t => log (A t i i)) P := by
    intro i
    refine Integrable.of_bound (measurable_log.comp (Acont i i).measurable).aestronglyMeasurable
      (|log (c * b)| + |log b|) ?_
    filter_upwards [sup] with t ht
    have h1 := log_le_log (by positivity) (dl t ht i)
    have h2 := log_le_log ((by positivity : 0 < c * b).trans_le (dl t ht i)) (du t i)
    rw [norm_eq_abs, abs_le]
    have := neg_abs_le (log (c * b)); have := le_abs_self (log b)
    have := abs_nonneg (log (c * b)); have := abs_nonneg (log b)
    constructor <;> linarith
  -- upper bound for the determinant, for integrability only
  let U : ℝ := (Fintype.card ι).factorial * (b + 1) ^ Fintype.card ι
  have Uup : ∀ t : ι → ℂ, (A t).det ≤ U := by
    intro t
    have h1 : ∀ i j, |A t i j| ≤ b + 1 := by
      intro i j
      have h2 : |A t i j| ≤ _ := curv_entry hκ t i j
      by_cases hij : j = i
      · subst hij
        have h3 := du t j
        have h4 : 0 ≤ A t j j := by
          rw [Adiag]; exact add_nonneg (hκ.pos _) (sum_nonneg fun x _ => hκ.pos _)
        rw [abs_of_nonneg h4]; linarith
      · linarith [common i j hij]
    have h2 := Matrix.det_le (A := A t) (abv := AbsoluteValue.abs) (x := b + 1) h1
    rw [nsmul_eq_mul] at h2
    exact (le_abs_self _).trans h2
  have lF : Integrable (fun t => log (A t).det) P := by
    let L : ℝ := Fintype.card ι * |log (c * b)| + |K * (Fintype.card ι * (b * d / (c * b) ^ 2))|
    refine Integrable.of_bound (measurable_log.comp dcont.measurable).aestronglyMeasurable
      (L + |log U|) ?_
    filter_upwards [sup] with t ht
    obtain ⟨h1, h2⟩ := ld t ht
    have h3 := log_le_log h1 (Uup t)
    have h4 : -(Fintype.card ι * |log (c * b)|) ≤ ∑ i, log (A t i i) := by
      have : -(Fintype.card ι * |log (c * b)|) = ∑ _i : ι, -|log (c * b)| := by simp
      rw [this]
      exact sum_le_sum fun i _ => (neg_abs_le _).trans (log_le_log (by positivity) (dl t ht i))
    have h5 := le_abs_self (K * (Fintype.card ι * (b * d / (c * b) ^ 2)))
    have h6 := le_abs_self (log U)
    have h7 := abs_nonneg (log U)
    have h8 : 0 ≤ L := by positivity
    rw [norm_eq_abs, abs_le]
    constructor
    · change -(_ + _ + _) ≤ _; linarith
    · linarith
  have base := jensen (ι := ι) f hf.meas (fun t => (A t).det)
    (integral_curv (bd v d) κ hκ.one hκ.int).1
    (fun t => curv_det_nonneg _ hκ.pos t)
    (N := (trees ℚ V d).card) (by exact_mod_cast trees_pos v d)
    (integral_curv_le (bd v d) κ hκ.one hκ.int _ fun S h1 h2 => tree_of S h1 h2)
    (by filter_upwards [sup] with t ht using (ld t ht).1) lF hf.logint
  refine le_trans ?_ base
  have hz : ∀ᵐ z ∂μ, c ≤ dens κ (sumLaw d μ) z := by
    have s2 : ∀ᵐ w ∂(sumLaw d μ), ‖w‖ ≤ d * R := by
      have hm : Measurable fun w : Fin d → ℂ => ∑ j, w j := by fun_prop
      refine (ae_map_iff hm.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr ?_
      have : ∀ᵐ w ∂(Measure.pi fun _ : Fin d => μ), ∀ j, ‖w j‖ ≤ R := ae_all_iff.mpr fun j =>
        (measurePreserving_eval (fun _ : Fin d => μ) j).quasiMeasurePreserving.ae hf.ae_le
      filter_upwards [this] with w hw
      calc _ ≤ ∑ _j : Fin d, R := norm_sum_le_of_le _ fun j _ => hw j
        _ = _ := by simp
    filter_upwards [hf.ae_le] with z hz
    have : ∫ _w, c ∂(sumLaw d μ) ≤ dens κ (sumLaw d μ) z := by
      refine integral_mono_ae (integrable_const _)
        (kap_int hκ.cont hκ.pos hκ.le_one _ z) ?_
      filter_upwards [s2] with w hw
      apply hc
      calc _ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
        _ ≤ R + d * R := add_le_add hz hw
        _ = _ := by ring
    simpa using this
  have dg : ∀ i : ι, log b + ∫ z, log (dens κ (sumLaw d μ) z) ∂μ -
      (1 + 2 * (2 + 4 * |log c|) * (c⁻¹ + 1) ^ 2) / b ≤ ∫ t, log (A t i i) ∂P := by
    intro i
    have h := diag_log hκ.cont hκ.pos hκ.le_one μ hf.symm hc0 hz i (X := Ext i) (side i)
      (side_inj i) (side_ne i) (side_disj i) (ep i) (hep i) (by
        filter_upwards [sup] with t ht
        rw [hec i, ← Adiag]; exact dl t ht i)
    rw [hec i] at h
    simp only [← Adiag] at h
    exact h
  have h1 : ∑ i, ∫ t, log (A t i i) ∂P - K * (Fintype.card ι * (b * d / (c * b) ^ 2)) ≤
      ∫ t, log (A t).det ∂P := by
    have h := integral_mono_ae ((integrable_finsetSum univ fun i _ => ldi i).sub
      (integrable_const (K * (Fintype.card ι * (b * d / (c * b) ^ 2))))) lF
      (by filter_upwards [sup] with t ht using (ld t ht).2)
    have e := integral_sub (integrable_finsetSum univ fun i _ => ldi i)
      (integrable_const (μ := P) (K * (Fintype.card ι * (b * d / (c * b) ^ 2))))
    rw [integral_finsetSum _ fun i _ => ldi i] at e
    simp only [integral_const, probReal_univ, one_smul] at e
    exact e.symm.le.trans h
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => dg i
  simp only [sum_const, card_univ, nsmul_eq_mul] at h2
  rw [← cardι]
  have h3 : b * d / (c * b) ^ 2 = d / (c ^ 2 * b) := by field_simp
  rw [h3] at h1
  unfold err
  nlinarith
end Dense
