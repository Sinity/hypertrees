import Dense.Flux
import Dense.Count

/-! The annular density attached to a balanced system of circles. -/
noncomputable section
namespace Dense
open MeasureTheory Real Set
open scoped NNReal ENNReal

variable {N d : ℕ}

/-- Circles separated by radii which cut the smoothed law into equal masses `m`. -/
structure Shells (N d : ℕ) (p ρ : Fin N → ℝ) (R : ℕ → ℝ) (T m : ℝ) : Prop where
  wt : Wt p
  m0 : 0 < m
  R0 : ∀ k, 0 ≤ R k
  mono : ∀ i j, i ≤ j → j ≤ N → R i ≤ R j
  top : ∀ k, k ≤ N → R k ≤ T
  lo : ∀ l : Fin N, R l ≤ exp (ρ l)
  hi : ∀ l : Fin N, exp (ρ l) ≤ R (l + 1)
  mass : ∀ l : Fin N, ∫ z in ann (R l) (R (l + 1)), dens kap (sumLaw d (circ p ρ)) z = m

/-- The smoothed circle law. -/
abbrev gd (d : ℕ) (p ρ : Fin N → ℝ) : ℂ → ℝ := dens kap (sumLaw d (circ p ρ))

/-- The annular density. -/
def fz (d : ℕ) (p ρ : Fin N → ℝ) (R : ℕ → ℝ) (m : ℝ) (z : ℂ) : ℝ :=
  ∑ l : Fin N, (ann (R l) (R (l + 1))).indicator (fun z => p l / m * gd d p ρ z) z

variable {p ρ : Fin N → ℝ} {R : ℕ → ℝ} {T m : ℝ}

section
variable (S : Shells N d p ρ R T m)
include S

lemma Shells.disj {l k : Fin N} {z : ℂ} (h : z ∈ ann (R l) (R (l + 1)))
    (h' : z ∈ ann (R k) (R (k + 1))) : l = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := S.mono (l + 1) k (by exact hlt) k.2.le
    linarith [h.2, h'.1]
  · have := S.mono (k + 1) l (by exact hlt) l.2.le
    linarith [h'.2, h.1]

/-- On an annulus the sum has one term. -/
lemma Shells.one {q : Fin N → ℂ → ℝ} {l : Fin N} {z : ℂ} (h : z ∈ ann (R l) (R (l + 1))) :
    ∑ k : Fin N, (ann (R k) (R (k + 1))).indicator (q k) z = q l z := by
  rw [Finset.sum_eq_single l]
  · exact indicator_of_mem h _
  · intro k _ hk
    exact indicator_of_notMem (fun h' => hk (S.disj h' h)) _
  · simp

lemma Shells.prob : IsProbabilityMeasure (sumLaw d (circ p ρ)) := by
  have := S.wt.probCirc ρ; infer_instance

lemma Shells.cont : Continuous (gd d p ρ) := by
  have := S.prob; exact kap_dens_cont _

lemma Shells.gpos (z : ℂ) : 0 < gd d p ρ z := by
  have := S.prob; exact kdens_pos _ z

lemma Shells.gle (z : ℂ) : gd d p ρ z ≤ 1 := by
  have := S.prob
  exact (dens_bound kap_cont (fun z => (kap_pos z).le) kap_le_one _ z).2

lemma Shells.fmeas : Measurable (fz d p ρ R m) := by
  unfold fz
  exact Finset.measurable_sum _ fun l _ =>
    (S.cont.measurable.const_mul _).indicator (ann_meas _ _)

lemma Shells.fnn (z : ℂ) : 0 ≤ fz d p ρ R m z :=
  Finset.sum_nonneg fun l _ => indicator_nonneg (fun z _ =>
    mul_nonneg (div_nonneg (S.wt.pos l).le S.m0.le) (S.gpos z).le) z

lemma Shells.mem {z : ℂ} (h : fz d p ρ R m z ≠ 0) : ∃ l : Fin N, z ∈ ann (R l) (R (l + 1)) := by
  by_contra hn
  push Not at hn
  exact h (Finset.sum_eq_zero fun l _ => indicator_of_notMem (hn l) _)

lemma Shells.fval {l : Fin N} {z : ℂ} (h : z ∈ ann (R l) (R (l + 1))) :
    fz d p ρ R m z = p l / m * gd d p ρ z :=
  S.one (q := fun l z => p l / m * gd d p ρ z) h

/-- Integration against the annular law. -/
lemma Shells.integral {h : ℂ → ℝ} (hm : Measurable h) {b : ℝ} (hb : ∀ z, |h z| ≤ b) :
    ∫ z, h z ∂(law fun z => (fz d p ρ R m z).toNNReal) =
      ∑ l : Fin N, p l / m * ∫ z in ann (R l) (R (l + 1)), gd d p ρ z * h z := by
  rw [law, integral_withDensity_eq_integral_smul S.fmeas.real_toNNReal]
  have e : ∀ z, (fz d p ρ R m z).toNNReal • h z = ∑ l : Fin N,
      (ann (R l) (R (l + 1))).indicator (fun z => p l / m * (gd d p ρ z * h z)) z := fun z => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (S.fnn z), smul_eq_mul, fz, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hz : z ∈ ann (R l) (R (l + 1))
    · rw [indicator_of_mem hz, indicator_of_mem hz]; ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  simp only [e]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [MeasureTheory.integral_indicator (ann_meas _ _), integral_const_mul]
  · intro l _
    rw [integrable_indicator_iff (ann_meas _ _)]
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (g := fun _ => b) (integrableOn_const (ann_finite _ _).ne)
      (S.cont.measurable.mul hm).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (S.gpos z)]
    calc _ ≤ 1 * b := mul_le_mul (S.gle z) (hb z) (abs_nonneg _) zero_le_one
      _ = b := one_mul b

lemma Shells.lawprob : IsProbabilityMeasure (law fun z => (fz d p ρ R m z).toNNReal) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : ∀ l : Fin N, Integrable ((ann (R l) (R (l + 1))).indicator
      (fun z => p l / m * gd d p ρ z)) := fun l => by
    rw [integrable_indicator_iff (ann_meas _ _)]
    refine Integrable.const_mul ?_ _
    exact Integrable.mono' (g := fun _ => 1) (integrableOn_const (ann_finite _ _).ne)
      S.cont.aestronglyMeasurable (.of_forall fun z => by
        rw [norm_of_nonneg (S.gpos z).le]; exact S.gle z)
  have hf : Integrable (fz d p ρ R m) := integrable_finsetSum _ fun l _ => hi l
  change ∫⁻ z, ENNReal.ofReal (fz d p ρ R m z) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hf (.of_forall S.fnn)]
  unfold fz
  rw [integral_finsetSum _ fun l _ => hi l]
  have e : ∀ l : Fin N, ∫ z, (ann (R l) (R (l + 1))).indicator (fun z => p l / m * gd d p ρ z) z =
      p l := fun l => by
    rw [MeasureTheory.integral_indicator (ann_meas _ _), integral_const_mul, S.mass l,
      div_mul_cancel₀ _ S.m0.ne']
  simp only [e, S.wt.one, ENNReal.ofReal_one]

lemma Shells.rot (φ : ℝ) (z : ℂ) : gd d p ρ (pol 1 φ * z) = gd d p ρ z := by
  have := S.wt.probCirc ρ
  exact dens_rot φ (sum_rot (circ_rot S.wt ρ φ) d) z

lemma Shells.even (z : ℂ) : fz d p ρ R m (-z) = fz d p ρ R m z := by
  have h1 : pol 1 π = -1 := by simp [pol]
  have h2 : gd d p ρ (-z) = gd d p ρ z := by
    have := S.rot π z
    rwa [h1, neg_one_mul] at this
  have h3 : ∀ r s, -z ∈ ann r s ↔ z ∈ ann r s := fun r s => by
    unfold ann; simp only [mem_ofPred, norm_neg]
  unfold fz
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hz : z ∈ ann (R l) (R (l + 1))
  · rw [indicator_of_mem hz, indicator_of_mem ((h3 _ _).mpr hz), h2]
  · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz ((h3 _ _).mp h))]

lemma Shells.supp {z : ℂ} (h : fz d p ρ R m z ≠ 0) : ‖z‖ ≤ T := by
  obtain ⟨l, hl⟩ := S.mem h
  exact hl.2.trans (S.top _ l.2)

/-- One annulus against its circle. -/
lemma Shells.shell {h : ℂ → ℝ} (hc : Continuous h) {b L : ℝ} (hb : ∀ z, |h z| ≤ b)
    (hL : 0 ≤ L) (hl : ∀ u v, |h u - h v| ≤ L * ‖u - v‖) (l : Fin N) :
    |(∫ z in ann (R l) (R (l + 1)), gd d p ρ z * h z) - m * ∫ θ, h (pol (exp (ρ l)) θ) ∂unif| ≤
      m * (L * (R (l + 1) - R l)) := by
  have hr := S.R0 l
  have hrs : R l ≤ R (l + 1) := S.mono _ _ (Nat.le_succ _) l.2
  set H : ℝ → ℝ := fun x => ∫ θ, h (pol x θ) ∂unif
  have uc : ∀ x, Integrable (fun θ => h (pol x θ)) unif := fun x =>
    Integrable.of_bound (hc.comp (pol_t x)).aestronglyMeasurable b (.of_forall fun θ => hb _)
  have pd : ∀ x y θ, ‖pol x θ - pol y θ‖ = |x - y| := fun x y θ => by
    have e : pol x θ - pol y θ = ((x - y : ℝ) : ℂ) * pol 1 θ := by unfold pol; push_cast; ring
    rw [e, norm_mul, pol_norm zero_le_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have Hl : ∀ x y, |H x - H y| ≤ L * |x - y| := fun x y => by
    simp only [H]
    rw [← integral_sub (uc x) (uc y)]
    have := norm_integral_le_of_norm_le_const (μ := unif) (f := fun θ => h (pol x θ) - h (pol y θ))
      (C := L * |x - y|) (.of_forall fun θ => (hl _ _).trans_eq (by rw [pd]))
    simpa using this
  have Hc : Continuous H := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact Hl u v
  let w : ℝ → ℝ := fun x => 2 * π * (x * gd d p ρ (pol x 0))
  have wc : Continuous w := by
    have : Continuous fun x : ℝ => pol x 0 := by unfold pol; fun_prop
    exact continuous_const.mul (continuous_id.mul (S.cont.comp this))
  have rad : ∀ x θ, gd d p ρ (pol x θ) = gd d p ρ (pol x 0) := fun x θ => by
    have := S.rot θ (pol x 0)
    rwa [pol_rot, zero_add] at this
  have e1 : ∫ z in ann (R l) (R (l + 1)), gd d p ρ z * h z =
      ∫ x in (R l)..(R (l + 1)), w x * H x := by
    rw [ann_polar (h := fun z => gd d p ρ z * h z) (S.cont.mul hc) hr hrs]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [rad, H, w, int_unif]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have := pi_ne_zero
    field_simp
  have e2 : ∫ x in (R l)..(R (l + 1)), w x = m := by
    rw [← S.mass l, ann_polar S.cont hr hrs]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [rad, w]
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have e3 : m * H (exp (ρ l)) = ∫ x in (R l)..(R (l + 1)), w x * H (exp (ρ l)) := by
    rw [intervalIntegral.integral_mul_const, e2]
  change |_ - m * H (exp (ρ l))| ≤ _
  rw [e1, e3, ← intervalIntegral.integral_sub (f := fun x => w x * H x)
    (g := fun x => w x * H (exp (ρ l))) ((wc.mul Hc).intervalIntegrable _ _)
    ((wc.mul continuous_const).intervalIntegrable _ _)]
  have e4 : m * (L * (R (l + 1) - R l)) =
      ∫ x in (R l)..(R (l + 1)), w x * (L * (R (l + 1) - R l)) := by
    rw [intervalIntegral.integral_mul_const, e2]
  rw [e4]
  refine (intervalIntegral.abs_integral_le_integral_abs hrs).trans ?_
  refine intervalIntegral.integral_mono_on hrs
    (((wc.mul Hc).sub (wc.mul continuous_const)).abs.intervalIntegrable _ _)
    ((wc.mul continuous_const).intervalIntegrable _ _) fun x hx => ?_
  have w0 : 0 ≤ w x := mul_nonneg (by positivity) (mul_nonneg (hr.trans hx.1) (S.gpos _).le)
  rw [← mul_sub, abs_mul, abs_of_nonneg w0]
  refine mul_le_mul_of_nonneg_left ((Hl _ _).trans ?_) w0
  refine mul_le_mul_of_nonneg_left ?_ hL
  rw [abs_le]
  constructor <;> linarith [S.lo l, S.hi l, hx.1, hx.2]

/-- The annular law is close to the circle law. -/
lemma Shells.close {P : ℝ} (hP : ∀ l, p l ≤ P) (hP0 : 0 ≤ P)
    (h : ℂ → ℝ) (L b : ℝ) (hL : 0 ≤ L) (hc : Continuous h)
    (hb : ∀ z, |h z| ≤ b) (hl : ∀ u v, |h u - h v| ≤ L * ‖u - v‖) :
    |∫ z, h z ∂(law fun z => (fz d p ρ R m z).toNNReal) - ∫ z, h z ∂(circ p ρ)| ≤ L * (P * T) := by
  rw [S.integral hc.measurable hb, int_circ S.wt ρ hc hb, ← Finset.sum_sub_distrib]
  have m0 := S.m0
  have step : ∀ l : Fin N, |p l / m * (∫ z in ann (R l) (R (l + 1)), gd d p ρ z * h z) -
      p l * ∫ θ, h (pol (exp (ρ l)) θ) ∂unif| ≤ P * (L * (R (l + 1) - R l)) := fun l => by
    have e : p l / m * (∫ z in ann (R l) (R (l + 1)), gd d p ρ z * h z) -
      p l * ∫ θ, h (pol (exp (ρ l)) θ) ∂unif = p l / m *
        ((∫ z in ann (R l) (R (l + 1)), gd d p ρ z * h z) -
          m * ∫ θ, h (pol (exp (ρ l)) θ) ∂unif) := by
      field_simp
    have pl := S.wt.pos l
    rw [e, abs_mul, abs_of_pos (div_pos pl m0)]
    calc _ ≤ p l / m * (m * (L * (R (l + 1) - R l))) :=
          mul_le_mul_of_nonneg_left (S.shell hc hb hL hl l) (div_pos pl m0).le
      _ = p l * (L * (R (l + 1) - R l)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hP l)
          (mul_nonneg hL (sub_nonneg.mpr (S.mono _ _ (Nat.le_succ _) l.2)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => step l).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun l => R (l + 1) - R l),
    Finset.sum_range_sub]
  have := S.R0 0
  have := S.top N le_rfl
  calc _ ≤ P * (L * T) := by gcongr; linarith
    _ = _ := by ring

/-- Lower bound for a smoothed law supported in a disc. -/
lemma Shells.dlow {μ : Measure ℂ} [IsProbabilityMeasure μ] (hT : 0 ≤ T) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ T)
    {z : ℂ} (hz : ‖z‖ ≤ T) :
    π⁻¹ * ((1 + ((d + 1) * T) ^ 2) ^ 2)⁻¹ ≤ dens kap (sumLaw d μ) z := by
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin d => μ), ∀ j, ‖x j‖ ≤ T := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun _ : Fin d => μ) j).quasiMeasurePreserving.ae hμ
  have h2 : ∀ᵐ w ∂(sumLaw d μ), ‖w‖ ≤ d * T := by
    unfold sumLaw
    rw [ae_map_iff (Measurable.aemeasurable (by fun_prop))
      (measurableSet_le measurable_norm measurable_const)]
    filter_upwards [h1] with x hx
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hx j).trans ?_)
    simp
  have h3 := integral_mono_ae (μ := sumLaw d μ)
    (integrable_const (π⁻¹ * ((1 + ((d + 1) * T) ^ 2) ^ 2)⁻¹))
    (kap_int kap_cont (fun z => (kap_pos z).le) kap_le_one (sumLaw d μ) z) (by
      filter_upwards [h2] with w hw
      exact kap_low ((norm_add_le _ _).trans (by linarith)))
  simpa [dens] using h3

lemma Shells.lawsupp : ∀ᵐ z ∂(law fun z => (fz d p ρ R m z).toNNReal), fz d p ρ R m z ≠ 0 := by
  rw [law, ae_withDensity_iff (by have := S.fmeas; fun_prop)]
  refine .of_forall fun z hz h0 => hz ?_
  rw [h0]; simp

lemma Shells.circsupp : ∀ᵐ z ∂(circ p ρ), ‖z‖ ≤ T := by
  unfold circ
  rw [ae_map_iff (pt_meas ρ).aemeasurable (measurableSet_le measurable_norm measurable_const)]
  refine .of_forall fun x => ?_
  rw [pt_norm]
  exact (S.hi x.1).trans (S.top _ x.1.2)

/-- The annular density is an admissible profile and its value is an entropy up to `O(P)`. -/
theorem Shells.value (hT : 0 ≤ T) {P : ℝ} (hP : ∀ l, p l ≤ P) (hP0 : 0 ≤ P) :
    Profile (fun z => (fz d p ρ R m z).toNNReal) T ∧
      -(∑ l, p l * log (p l / m)) -
          2 * d * (P * T) / (π⁻¹ * ((1 + ((d + 1) * T) ^ 2) ^ 2)⁻¹) ≤
        ∫ z, log (dens kap (sumLaw d (law fun z => (fz d p ρ R m z).toNNReal)) z)
            ∂(law fun z => (fz d p ρ R m z).toNNReal) -
          ∫ z, log ((fz d p ρ R m z).toNNReal : ℝ) ∂(law fun z => (fz d p ρ R m z).toNNReal) := by
  set f : ℂ → ℝ≥0 := fun z => (fz d p ρ R m z).toNNReal
  have fm : Measurable f := S.fmeas.real_toNNReal
  have fv : ∀ z, (f z : ℝ) = fz d p ρ R m z := fun z => Real.coe_toNNReal _ (S.fnn z)
  have hprob : IsProbabilityMeasure (law f) := S.lawprob
  have cprob := S.wt.probCirc ρ
  set k0 := π⁻¹ * ((1 + ((d + 1) * T) ^ 2) ^ 2)⁻¹ with hk0
  have k0p : 0 < k0 := by positivity
  have S1 : ∀ᵐ z ∂(law f), fz d p ρ R m z ≠ 0 := S.lawsupp
  have S2 : ∀ᵐ z ∂(law f), ‖z‖ ≤ T := S1.mono fun z hz => S.supp hz
  have glow : ∀ z, ‖z‖ ≤ T → k0 ≤ gd d p ρ z := fun z hz => S.dlow hT S.circsupp hz
  have flow' : ∀ z, ‖z‖ ≤ T → k0 ≤ dens kap (sumLaw d (law f)) z := fun z hz => S.dlow hT S2 hz
  have ppos : ∀ l, 0 < p l / m := fun l => div_pos (S.wt.pos l) S.m0
  let Lc : ℂ → ℝ := fun z => ∑ l : Fin N, (ann (R l) (R (l + 1))).indicator
    (fun _ => log (p l / m)) z
  have Lm : Measurable Lc := Finset.measurable_sum _ fun l _ =>
    measurable_const.indicator (ann_meas _ _)
  have Lb : ∀ z, |Lc z| ≤ ∑ l, |log (p l / m)| := fun z => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    by_cases hz : z ∈ ann (R l) (R (l + 1))
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
  have Li : Integrable Lc (law f) := Integrable.of_bound Lm.aestronglyMeasurable _ (.of_forall Lb)
  have Lv : ∫ z, Lc z ∂(law f) = ∑ l, p l * log (p l / m) := by
    rw [S.integral Lm Lb]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : ∫ z in ann (R l) (R (l + 1)), gd d p ρ z * Lc z =
        ∫ z in ann (R l) (R (l + 1)), gd d p ρ z * log (p l / m) :=
      setIntegral_congr_fun (ann_meas _ _) fun z hz => by
        have := S.one (q := fun l _ => log (p l / m)) hz
        simp only [Lc]; rw [this]
    rw [e, integral_mul_const, S.mass l]
    have := S.m0.ne'
    field_simp
  have split : ∀ z, fz d p ρ R m z ≠ 0 → log (f z) = Lc z + log (gd d p ρ z) := fun z hz => by
    obtain ⟨l, hl⟩ := S.mem hz
    have h1 := S.one (q := fun l _ => log (p l / m)) hl
    simp only [Lc]
    rw [h1, fv, S.fval hl, log_mul (ppos l).ne' (S.gpos z).ne']
  have lgi : ∀ (g : ℂ → ℝ), Measurable g → (∀ z, ‖z‖ ≤ T → k0 ≤ g z) → (∀ z, g z ≤ 1) →
      Integrable (fun z => log (g z)) (law f) := fun g gm gl gu => by
    refine Integrable.of_bound (measurable_log.comp gm).aestronglyMeasurable |log k0| ?_
    filter_upwards [S2] with z hz
    have h1 := log_le_log k0p (gl z hz)
    have h2 := log_nonpos (k0p.le.trans (gl z hz)) (gu z)
    rw [Real.norm_eq_abs, abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith
  have gi := lgi _ S.cont.measurable glow S.gle
  have fi := lgi _ (kap_dens_cont (sumLaw d (law f))).measurable flow' fun z =>
    (dens_bound kap_cont (fun z => (kap_pos z).le) kap_le_one _ z).2
  have ae : (fun z => log (f z : ℝ)) =ᵐ[law f] fun z => Lc z + log (gd d p ρ z) :=
    S1.mono split
  refine ⟨⟨fm, hprob, fun z hz => S.supp fun h0 => hz ?_, fun z => ?_, ?_⟩, ?_⟩
  · simp only [f]; rw [h0, Real.toNNReal_zero]
  · simp only [f]; rw [S.even]
  · exact (Li.add gi).congr ae.symm
  rw [integral_congr_ae ae, integral_add Li gi, Lv]
  have key : -(2 * d * (P * T) / k0) ≤
      ∫ z, (log (dens kap (sumLaw d (law f)) z) - log (gd d p ρ z)) ∂(law f) := by
    have h := integral_mono_ae (μ := law f) (integrable_const (-(2 * d * (P * T) / k0)))
      (fi.sub gi) (by
        filter_upwards [S2] with z hz
        have a := flow' z hz
        have ap := k0p.trans_le a
        have gp := S.gpos z
        have cl := sum_close (μ := law f) (ν := circ p ρ) (D := P * T)
          (S.close hP hP0) d (fun w => kap (z + w)) 2 1 two_pos.le
          (kap_cont.comp (by fun_prop)) (fun w => by
            rw [abs_of_pos (kap_pos _)]; exact kap_le_one _) (fun u v => by
            have := kap_lip (z + u) (z + v)
            rwa [add_sub_add_left_eq_sub] at this)
        change |dens kap (sumLaw d (law f)) z - gd d p ρ z| ≤ _ at cl
        have l1 := log_le_sub_one_of_pos (div_pos gp ap)
        rw [log_div gp.ne' ap.ne'] at l1
        have l2 : gd d p ρ z / dens kap (sumLaw d (law f)) z - 1 ≤ 2 * d * (P * T) / k0 := by
          rw [div_sub_one ap.ne']
          have q0 : 0 ≤ 2 * d * (P * T) := by positivity
          have : gd d p ρ z - dens kap (sumLaw d (law f)) z ≤ 2 * d * (P * T) := by
            linarith [(abs_le.mp cl).1]
          exact div_le_div₀ q0 this k0p a
        simp only [Pi.sub_apply]
        linarith)
    simpa using h
  rw [integral_sub fi gi] at key
  linarith
end
end Dense
