import Dense.Coer
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The circle energy has a minimizer, and its critical equations fix the fluxes. -/
noncomputable section
namespace Dense
open MeasureTheory Real Set Filter Topology

variable {N d : ℕ}

lemma flux_cont (r : ℝ) : Continuous fun w => flux w r := by
  unfold flux
  refine continuous_const.mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact Continuous.comp (g := fun p : ℂ × ℝ × ℝ => flow p.1 p.2.1 p.2.2)
    (f := fun p : ℂ × ℝ => (p.1, r, p.2)) flow_cont (by fun_prop)

lemma pt_cont (x : Fin N × ℝ) : Continuous fun ρ : Fin N → ℝ => pt ρ x := by
  unfold pt pol; fun_prop

lemma tot_cont {m : ℕ} (x : Fin m → Fin N × ℝ) : Continuous fun ρ : Fin N → ℝ => tot ρ x := by
  unfold tot
  exact continuous_finsetSum _ fun j _ => pt_cont (x j)

/-- Mean potential. -/
def mpot (p : Fin N → ℝ) (d : ℕ) (ρ : Fin N → ℝ) : ℝ :=
  ∫ x : Fin (d+1) → Fin N × ℝ, Pot (tot ρ x) ∂(Measure.pi fun _ => base p)

lemma mpot_cont {p : Fin N → ℝ} (hp : Wt p) : Continuous (mpot p d) := by
  have := hp.probBase
  refine continuous_iff_continuousAt.mpr fun ρ₀ => ?_
  unfold mpot
  apply continuousAt_of_dominated (bound := fun _ =>
    log (1 + (((d+1 : ℕ):ℝ) * exp (‖ρ₀‖ + 1)) ^ 2) / 2)
  · exact .of_forall fun ρ => (pot_int ρ).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds ρ₀ one_pos] with ρ hρ
    refine .of_forall fun x => ?_
    rw [norm_of_nonneg (Pot_nonneg _)]
    refine Pot_mono (tot_norm (fun l => ?_) x)
    have h1 := (le_abs_self _).trans (norm_le_pi_norm ρ l)
    have h2 := norm_sub_norm_le ρ ρ₀
    rw [Metric.mem_ball, dist_eq_norm] at hρ
    linarith
  · exact integrable_const _
  · exact .of_forall fun x => (Pot_cont.comp (tot_cont x)).continuousAt

lemma Pot_deriv {u : ℝ → ℂ} {u' : ℂ} {s : ℝ} (h : HasDerivAt u u' s) :
    HasDerivAt (fun s => Pot (u s)) ((u' * (starRingEnd ℂ) (u s)).re / (1 + ‖u s‖ ^ 2)) s := by
  have hr : HasDerivAt (fun s => (u s).re) u'.re s :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h)
  have hi : HasDerivAt (fun s => (u s).im) u'.im s :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h)
  have e : ∀ z : ℂ, 1 + ‖z‖ ^ 2 = 1 + (z.re ^ 2 + z.im ^ 2) := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  unfold Pot
  simp only [e]
  have h1 := (((hr.fun_pow 2).fun_add (hi.fun_pow 2)).const_add 1).log
    (by positivity : 1 + ((u s).re ^ 2 + (u s).im ^ 2) ≠ 0)
  refine (h1.div_const 2).congr_deriv ?_
  have hD : 1 + ((u s).re ^ 2 + (u s).im ^ 2) ≠ 0 := by positivity
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  push_cast
  field_simp
  ring

/-- Derivative of the total in one level parameter. -/
def dtot (ρ : Fin N → ℝ) (k : Fin N) (x : Fin (d+1) → Fin N × ℝ) : ℂ :=
  ∑ j, if (x j).1 = k then pt ρ (x j) else 0

lemma tot_deriv (ρ : Fin N → ℝ) (k : Fin N) (x : Fin (d+1) → Fin N × ℝ) (s : ℝ) :
    HasDerivAt (fun s => tot (Function.update ρ k s) x) (dtot (Function.update ρ k s) k x) s := by
  unfold tot dtot
  refine HasDerivAt.fun_sum fun j _ => ?_
  by_cases h : (x j).1 = k
  · rw [ite_eq_left h]
    unfold pt
    simp only [h, Function.update_self]
    unfold pol
    exact ((hasDerivAt_exp s).ofReal_comp).mul_const _
  · rw [ite_eq_right h]
    unfold pt
    simp only [Function.update_of_ne h]
    exact hasDerivAt_const _ _

lemma dtot_meas (ρ : Fin N → ℝ) (k : Fin N) :
    Measurable fun x : Fin (d+1) → Fin N × ℝ => dtot ρ k x := by
  unfold dtot
  refine Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.ite ?_ ((pt_meas ρ).comp (measurable_pi_apply j)) measurable_const
  exact (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton k)

/-- Integrand of the derivative. -/
def dpot (ρ : Fin N → ℝ) (k : Fin N) (x : Fin (d+1) → Fin N × ℝ) : ℝ :=
  (dtot ρ k x * (starRingEnd ℂ) (tot ρ x)).re / (1 + ‖tot ρ x‖ ^ 2)

lemma dpot_meas (ρ : Fin N → ℝ) (k : Fin N) :
    Measurable fun x : Fin (d+1) → Fin N × ℝ => dpot ρ k x := by
  have a := dtot_meas (d := d) ρ k
  have b := tot_meas ρ (m := d+1)
  have c : Measurable fun x : Fin (d+1) → Fin N × ℝ => (starRingEnd ℂ) (tot ρ x) :=
    Complex.continuous_conj.measurable.comp b
  exact (Complex.measurable_re.comp (a.mul c)).div ((b.norm.pow_const 2).const_add 1)

lemma dpot_bound (ρ : Fin N → ℝ) (k : Fin N) (x : Fin (d+1) → Fin N × ℝ) :
    ‖dpot ρ k x‖ ≤ (d + 1 : ℕ) * exp (ρ k) := by
  have h1 : ‖dtot ρ k x‖ ≤ (d + 1 : ℕ) * exp (ρ k) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Fin (d+1), exp (ρ k) := Finset.sum_le_sum fun j _ => by
          split_ifs with h
          · rw [pt_norm, h]
          · rw [norm_zero]; exact (exp_pos _).le
      _ = _ := by simp
  refine le_trans ?_ h1
  unfold dpot
  rw [norm_div, norm_of_nonneg (by positivity : 0 ≤ 1 + ‖tot ρ x‖ ^ 2),
    div_le_iff₀ (by positivity)]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  gcongr
  nlinarith [sq_nonneg (‖tot ρ x‖ - 1)]

lemma mpot_deriv {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun s => mpot p d (Function.update ρ k s))
      (∫ x : Fin (d+1) → Fin N × ℝ, dpot ρ k x ∂(Measure.pi fun _ => base p)) (ρ k) := by
  have := hp.probBase
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Measure.pi fun _ : Fin (d+1) => base p)
    (F := fun s x => Pot (tot (Function.update ρ k s) x))
    (F' := fun s x => dpot (Function.update ρ k s) k x) (x₀ := ρ k)
    (bound := fun _ => (d + 1 : ℕ) * exp (ρ k + 1)) (Metric.ball_mem_nhds (ρ k) one_pos)
    (.of_forall fun s => (pot_int _).aestronglyMeasurable) (pot_int _)
    (dpot_meas _ _).aestronglyMeasurable
    (.of_forall fun x s hs => by
      refine (dpot_bound _ k x).trans ?_
      rw [Function.update_self]
      have := (abs_lt.mp (by simpa [Real.dist_eq] using hs : |s - ρ k| < 1)).2
      gcongr; linarith)
    (integrable_const _)
    (.of_forall fun x s _ => Pot_deriv (tot_deriv ρ k x s))).2
  simp only [Function.update_eq_self] at h
  exact h

lemma dpot_sum (ρ : Fin N → ℝ) (k : Fin N) (x : Fin (d+1) → Fin N × ℝ) :
    dpot ρ k x = ∑ j, if (x j).1 = k then flow (tot ρ x - pt ρ (x j)) (exp (ρ k)) (x j).2 else 0 := by
  unfold dpot dtot
  rw [Finset.sum_mul, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [flow_eq]
    have : pt ρ (x j) = pol (exp (ρ k)) (x j).2 := by unfold pt; rw [h]
    rw [← this, add_sub_cancel]
  · simp

lemma pi_circ {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) :
    (Measure.pi fun _ : Fin d => base p).map (tot ρ) = sumLaw d (circ p ρ) := by
  have := hp.probBase
  have := hp.probCirc ρ
  have h := Measure.pi_map_pi (μ := fun _ : Fin d => base p) (f := fun _ => pt ρ)
    (hμ := fun _ => by change SigmaFinite (circ p ρ); infer_instance)
    fun _ => (pt_meas ρ).aemeasurable
  rw [sumLaw]
  change _ = Measure.map _ (Measure.pi fun _ : Fin d => (base p).map (pt ρ))
  have m1 : Measurable fun x : Fin d → Fin N × ℝ => fun i => pt ρ (x i) :=
    measurable_pi_iff.mpr fun i => (pt_meas ρ).comp (measurable_pi_apply i)
  rw [← h, Measure.map_map (by fun_prop) m1]
  rfl

lemma dpot_int {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) (k : Fin N) :
    ∫ x : Fin (d+1) → Fin N × ℝ, dpot ρ k x ∂(Measure.pi fun _ => base p) =
      (d + 1) * (p k * ∫ w, flux w (exp (ρ k)) ∂(sumLaw d (circ p ρ))) := by
  have := hp.probBase
  let F : Fin (d+1) → (Fin (d+1) → Fin N × ℝ) → ℝ := fun j x =>
    if (x j).1 = k then flow (tot ρ x - pt ρ (x j)) (exp (ρ k)) (x j).2 else 0
  have Fm : ∀ j, Measurable (F j) := fun j => by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton k)
    · have a : Measurable fun x : Fin (d+1) → Fin N × ℝ => tot ρ x - pt ρ (x j) :=
        (tot_meas ρ).sub ((pt_meas ρ).comp (measurable_pi_apply j))
      have b : Measurable fun x : Fin (d+1) → Fin N × ℝ => (x j).2 :=
        measurable_snd.comp (measurable_pi_apply j)
      exact Measurable.comp (g := fun p : ℂ × ℝ × ℝ => flow p.1 p.2.1 p.2.2)
        (f := fun x : Fin (d+1) → Fin N × ℝ => (tot ρ x - pt ρ (x j), exp (ρ k), (x j).2))
        flow_cont.measurable (a.prodMk (measurable_const.prodMk b))
  have Fb : ∀ j x, ‖F j x‖ ≤ exp (ρ k) := fun j x => by
    simp only [F]
    split_ifs
    · exact flow_bound _ (exp_pos _).le _
    · rw [norm_zero]; exact (exp_pos _).le
  have Fi : ∀ j, Integrable (F j) (Measure.pi fun _ => base p) := fun j =>
    Integrable.of_bound (Fm j).aestronglyMeasurable _ (.of_forall (Fb j))
  have e : ∀ x : Fin (d+1) → Fin N × ℝ, dpot ρ k x = ∑ j, F j x := dpot_sum ρ k
  simp only [e]
  rw [integral_finsetSum _ fun j _ => Fi j]
  have each : ∀ j, ∫ x, F j x ∂(Measure.pi fun _ => base p) =
      p k * ∫ w, flux w (exp (ρ k)) ∂(sumLaw d (circ p ρ)) := by
    intro j
    rw [split j (Fi j), ← pi_circ hp ρ, integral_map (tot_meas ρ).aemeasurable
      (flux_cont _).aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x' => ?_)
    simp only
    let H : Fin N × ℝ → ℝ := fun y => if y.1 = k then flow (tot ρ x') (exp (ρ k)) y.2 else 0
    have eH : ∀ y : Fin N × ℝ, F j (j.insertNth y x') = H y := fun y => by
      simp only [F, H, Fin.insertNth_apply_same]
      rw [tot_insert, add_sub_cancel_left]
    simp only [eH]
    have Hm : Measurable H := by
      refine Measurable.ite (measurable_fst (measurableSet_singleton k)) ?_ measurable_const
      exact (flow_t _ _).measurable.comp measurable_snd
    have Hi : Integrable H (base p) := Integrable.of_bound Hm.aestronglyMeasurable (exp (ρ k))
      (.of_forall fun y => by rw [← eH]; exact Fb _ _)
    rw [int_base hp Hi, Finset.sum_eq_single k]
    · simp only [H, ite_true]
      rw [int_unif]; rfl
    · intro l _ hl
      simp [H, hl]
    · simp
  simp only [each]
  simp

/-- Existence of radii whose fluxes are prescribed, with a uniform first moment. -/
theorem exists_crit {p al : Fin N → ℝ} (hp : Wt p) (ha : ∀ l, 0 < al l) {η : ℝ} (hη : 0 < η)
    (sub : ∀ A : Finset (Fin N), ∑ l ∈ A, p l * ((d + 1) * al l + η) ≤
      1 - (1 - ∑ l ∈ A, p l) ^ (d + 1)) :
    ∃ ρ : Fin N → ℝ, (∀ k, ∫ w, flux w (exp (ρ k)) ∂(sumLaw d (circ p ρ)) = al k) ∧
      η * ∑ l, p l * max (ρ l) 0 ≤ log (1 + ((d + 1 : ℕ) : ℝ) ^ 2) / 2 := by
  have := hp.probBase
  let En : (Fin N → ℝ) → ℝ := fun ρ => mpot p d ρ - (d + 1) * ∑ l, p l * al l * ρ l
  have hc : Continuous En := (mpot_cont hp).sub (by fun_prop)
  have low : ∀ ρ, ∑ l, p l * (η * max (ρ l) 0 + (d + 1) * al l * max (-ρ l) 0) ≤ En ρ := by
    intro ρ
    have h := coercive hp (fun l => (ha l).le) hη.le sub ρ
    have e : ∑ l, p l * (η * max (ρ l) 0 + (d + 1) * al l * max (-ρ l) 0) =
        ∑ l, p l * ((d + 1) * al l + η) * max (ρ l) 0 - (d + 1) * ∑ l, p l * al l * ρ l := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have : ρ l = max (ρ l) 0 - max (-ρ l) 0 := by
        rcases le_total 0 (ρ l) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      linear_combination (d + 1) * p l * al l * this
    rw [e]
    exact sub_le_sub_right h _
  have term0 : ∀ (ρ : Fin N → ℝ) l,
      0 ≤ p l * (η * max (ρ l) 0 + (d + 1) * al l * max (-ρ l) 0) := fun ρ l => by
    have := (hp.pos l).le; have := (ha l).le; positivity
  have ex : ∃ ρ, ∀ ρ', En ρ ≤ En ρ' := by
    refine hc.exists_forall_le' (x₀ := 0) ?_
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · exact .of_forall fun ρ => by rw [Subsingleton.elim ρ 0]
    obtain ⟨l₀, hl₀⟩ := Finite.exists_min fun l => p l * min η ((d + 1) * al l)
    set c := p l₀ * min η ((d + 1) * al l₀)
    have c0 : 0 < c := mul_pos (hp.pos _) (lt_min hη (mul_pos (by positivity) (ha _)))
    have b : ∀ ρ, c * ‖ρ‖ ≤ En ρ := by
      intro ρ
      obtain ⟨l, hl⟩ : ∃ l, ‖ρ‖ = ‖ρ l‖ := by
        obtain ⟨l, hl⟩ := Finite.exists_max fun l => ‖ρ l‖
        exact ⟨l, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hl) (norm_le_pi_norm ρ l)⟩
      rw [hl]
      refine le_trans ?_ ((Finset.single_le_sum (fun l _ => term0 ρ l) (Finset.mem_univ l)).trans (low ρ))
      refine (mul_le_mul_of_nonneg_right (hl₀ l) (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hp.pos l).le
      rw [Real.norm_eq_abs]
      rcases le_total 0 (ρ l) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -ρ l ≤ 0), mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : 0 ≤ -ρ l), mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    filter_upwards [(tendsto_norm_cocompact_atTop (E := Fin N → ℝ)).eventually_ge_atTop (En 0 / c)]
      with ρ hρ
    refine le_trans ?_ (b ρ)
    rw [div_le_iff₀ c0] at hρ
    linarith
  obtain ⟨ρ, hρ⟩ := ex
  refine ⟨ρ, fun k => ?_, ?_⟩
  · have h1 := mpot_deriv (d := d) hp ρ k
    have h2 : HasDerivAt (fun s => (d + 1 : ℝ) * ∑ l, p l * al l * Function.update ρ k s l)
        ((d + 1) * (p k * al k)) (ρ k) := by
      refine HasDerivAt.const_mul _ ?_
      have e : ∀ s, ∑ l, p l * al l * Function.update ρ k s l =
          p k * al k * s + ∑ l ∈ Finset.univ.erase k, p l * al l * ρ l := fun s => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      simp only [e]
      exact (((hasDerivAt_id (ρ k)).const_mul (p k * al k)).add_const _).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s => En (Function.update ρ k s)) _ (ρ k) := h1.sub h2
    have h4 : IsLocalMin (fun s => En (Function.update ρ k s)) (ρ k) :=
      .of_forall fun s => by simp only [Function.update_eq_self]; exact hρ _
    have h5 := h4.hasDerivAt_eq_zero h3
    rw [dpot_int hp] at h5
    have hp0 := (hp.pos k).ne'
    have hd0 : (d:ℝ) + 1 ≠ 0 := by positivity
    have h6 : ((d + 1) * p k) * ((∫ w, flux w (exp (ρ k)) ∂(sumLaw d (circ p ρ))) - al k) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left (mul_ne_zero hd0 hp0))
  · have h1 := (low ρ).trans (hρ 0)
    have h2 : En 0 ≤ log (1 + ((d + 1 : ℕ) : ℝ) ^ 2) / 2 := by
      simp only [En, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
      unfold mpot
      calc _ ≤ ∫ _x : Fin (d+1) → Fin N × ℝ, log (1 + ((d + 1 : ℕ) : ℝ) ^ 2) / 2
              ∂(Measure.pi fun _ => base p) := by
            refine integral_mono (pot_int 0) (integrable_const _) fun x => ?_
            have := tot_norm (ρ := (0 : Fin N → ℝ)) (T := 0) (fun l => le_rfl) x
            rw [exp_zero, mul_one] at this
            exact Pot_mono this
        _ = _ := by simp
    refine le_trans ?_ (h1.trans h2)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have := (hp.pos l).le; have := (ha l).le
    have : 0 ≤ p l * ((d + 1) * al l * max (-ρ l) 0) := by positivity
    linarith

end Dense
