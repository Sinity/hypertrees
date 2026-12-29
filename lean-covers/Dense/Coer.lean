import Dense.Lev

/-! Coercivity of the circle energy. -/
noncomputable section
namespace Dense
open MeasureTheory Real Set

variable {N d : ℕ}

lemma split {B : Measure (Fin N × ℝ)} [IsProbabilityMeasure B] (j : Fin (d+1))
    {F : (Fin (d+1) → Fin N × ℝ) → ℝ} (hF : Integrable F (Measure.pi fun _ => B)) :
    ∫ x, F x ∂(Measure.pi fun _ => B) =
      ∫ x', ∫ y, F (j.insertNth y x') ∂B ∂(Measure.pi fun _ : Fin d => B) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => B) j).symm
  rw [← h.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have hF' := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  exact integral_prod_symm _ hF'

/-- Sum of the points. -/
def tot (ρ : Fin N → ℝ) {m : ℕ} (x : Fin m → Fin N × ℝ) : ℂ := ∑ j, pt ρ (x j)

lemma tot_meas (ρ : Fin N → ℝ) {m : ℕ} : Measurable fun x : Fin m → Fin N × ℝ => tot ρ x := by
  unfold tot
  exact Finset.measurable_sum _ fun j _ => (pt_meas ρ).comp (measurable_pi_apply j)

lemma pt_norm (ρ : Fin N → ℝ) (x : Fin N × ℝ) : ‖pt ρ x‖ = exp (ρ x.1) := pol_norm (exp_pos _).le _

lemma tot_norm {ρ : Fin N → ℝ} {T : ℝ} (h : ∀ l, ρ l ≤ T) {m : ℕ} (x : Fin m → Fin N × ℝ) :
    ‖tot ρ x‖ ≤ m * exp T := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j : Fin m, exp T := Finset.sum_le_sum fun j _ => by
        rw [pt_norm]; exact exp_le_exp.mpr (h _)
    _ = _ := by simp

lemma tot_insert (ρ : Fin N → ℝ) (j : Fin (d+1)) (y : Fin N × ℝ) (x : Fin d → Fin N × ℝ) :
    tot ρ (j.insertNth y x : Fin (d+1) → Fin N × ℝ) = pt ρ y + tot ρ x := by
  unfold tot
  rw [Fin.sum_univ_succAbove _ j]
  simp

lemma pot_int {B : Measure (Fin N × ℝ)} [IsProbabilityMeasure B] (ρ : Fin N → ℝ) {m : ℕ} :
    Integrable (fun x : Fin m → Fin N × ℝ => Pot (tot ρ x)) (Measure.pi fun _ => B) := by
  have hT : ∀ l, ρ l ≤ ‖ρ‖ := fun l => (le_abs_self _).trans (norm_le_pi_norm ρ l)
  refine Integrable.of_bound (Pot_cont.measurable.comp (tot_meas ρ)).aestronglyMeasurable
    (log (1 + (m * exp ‖ρ‖) ^ 2) / 2) (.of_forall fun x => ?_)
  rw [norm_of_nonneg (Pot_nonneg _)]
  exact Pot_mono (tot_norm hT x)

/-- Levels of a configuration. -/
def lv {m : ℕ} (x : Fin m → Fin N × ℝ) : Fin m → Fin N := fun j => (x j).1

lemma lv_meas {m : ℕ} : Measurable (lv : (Fin m → Fin N × ℝ) → _) := by
  unfold lv; fun_prop

lemma lv_insert (j : Fin (d+1)) (l : Fin N) (θ θ' : ℝ) (x : Fin d → Fin N × ℝ) :
    lv (j.insertNth (l, θ) x : Fin (d+1) → Fin N × ℝ) = lv (j.insertNth (l, θ') x) := by
  funext i
  unfold lv
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · simp
  · simp

lemma lv_int {B : Measure (Fin N × ℝ)} [IsProbabilityMeasure B] {m : ℕ}
    (b : (Fin m → Fin N) → ℝ) :
    Integrable (fun x : Fin m → Fin N × ℝ => b (lv x)) (Measure.pi fun _ => B) := by
  have hm : Measurable b := measurable_of_finite b
  refine Integrable.of_bound (hm.comp lv_meas).aestronglyMeasurable (∑ l, |b l|)
    (.of_forall fun x => ?_)
  exact Finset.single_le_sum (f := fun l => |b l|) (fun l _ => abs_nonneg _) (Finset.mem_univ (lv x))

lemma lvpot_int {B : Measure (Fin N × ℝ)} [IsProbabilityMeasure B] (ρ : Fin N → ℝ) {m : ℕ}
    (b : (Fin m → Fin N) → ℝ) :
    Integrable (fun x : Fin m → Fin N × ℝ => b (lv x) * Pot (tot ρ x)) (Measure.pi fun _ => B) := by
  have hm : Measurable b := measurable_of_finite b
  refine (pot_int ρ).bdd_mul (c := ∑ l, |b l|) (hm.comp lv_meas).aestronglyMeasurable
    (.of_forall fun x => ?_)
  exact Finset.single_le_sum (f := fun l => |b l|) (fun l _ => abs_nonneg _) (Finset.mem_univ (lv x))

lemma pt_pot {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) (j : Fin (d+1))
    (b : (Fin (d+1) → Fin N) → ℝ) (hb : ∀ l, 0 ≤ b l) :
    ∫ x, b (lv x) * max (ρ (lv x j)) 0 ∂(Measure.pi fun _ => base p) ≤
      ∫ x, b (lv x) * Pot (tot ρ x) ∂(Measure.pi fun _ => base p) := by
  have := hp.probBase
  have i1 := lvpot_int (B := base p) ρ b
  have i2 := lv_int (B := base p) fun l => b l * max (ρ (l j)) 0
  have hd := i1.sub i2
  rw [← sub_nonneg, ← integral_sub i1 i2]
  have hd' : Integrable (fun x : Fin (d+1) → Fin N × ℝ => b (lv x) * Pot (tot ρ x) -
    b (lv x) * max (ρ (lv x j)) 0) (Measure.pi fun _ => base p) := hd
  rw [split j hd']
  refine integral_nonneg fun x' => ?_
  simp only [Pi.zero_apply]
  set w := tot ρ x'
  let c : Fin N → ℝ := fun l => b (lv (j.insertNth (l, 0) x' : Fin (d+1) → Fin N × ℝ))
  have e : ∀ y : Fin N × ℝ, b (lv (j.insertNth y x' : Fin (d+1) → Fin N × ℝ)) *
      Pot (tot ρ (j.insertNth y x' : Fin (d+1) → Fin N × ℝ)) -
      b (lv (j.insertNth y x' : Fin (d+1) → Fin N × ℝ)) *
        max (ρ (lv (j.insertNth y x' : Fin (d+1) → Fin N × ℝ) j)) 0 =
      c y.1 * (Pot (pt ρ y + w) - max (ρ y.1) 0) := by
    rintro ⟨l, θ⟩
    rw [lv_insert j l θ 0, tot_insert]
    simp only [c, lv, Fin.insertNth_apply_same]
    ring
  simp only [e]
  have hT : ∀ l, ρ l ≤ ‖ρ‖ := fun l => (le_abs_self _).trans (norm_le_pi_norm ρ l)
  have pm : Measurable fun y => Pot (pt ρ y + w) :=
    Pot_cont.measurable.comp ((pt_meas ρ).add_const w)
  have pb : ∀ y, ‖Pot (pt ρ y + w)‖ ≤ log (1 + (exp ‖ρ‖ + ‖w‖) ^ 2) / 2 := fun y => by
    rw [norm_of_nonneg (Pot_nonneg _)]
    refine Pot_mono ((norm_add_le _ _).trans ?_)
    rw [pt_norm]; gcongr; exact hT _
  have cm : Measurable fun y : Fin N × ℝ => c y.1 := (measurable_of_finite c).comp measurable_fst
  have mm : Measurable fun y : Fin N × ℝ => max (ρ y.1) 0 :=
    (measurable_of_finite fun l => max (ρ l) 0).comp measurable_fst
  have im : Integrable (fun y : Fin N × ℝ => max (ρ y.1) 0) (base p) :=
    Integrable.of_bound mm.aestronglyMeasurable ‖ρ‖ (.of_forall fun y => by
      rw [norm_of_nonneg (le_max_right _ _)]; exact max_le (hT _) (norm_nonneg _))
  have ip : Integrable (fun y => Pot (pt ρ y + w)) (base p) :=
    Integrable.of_bound pm.aestronglyMeasurable _ (.of_forall pb)
  have ii : Integrable (fun y : Fin N × ℝ => c y.1 * (Pot (pt ρ y + w) - max (ρ y.1) 0)) (base p) :=
    (ip.sub im).bdd_mul (c := ∑ l, |c l|) cm.aestronglyMeasurable (.of_forall fun y =>
      Finset.single_le_sum (f := fun l => |c l|) (fun l _ => abs_nonneg _) (Finset.mem_univ y.1))
  rw [int_base hp ii]
  refine Finset.sum_nonneg fun l _ => mul_nonneg (hp.pos l).le ?_
  simp only
  rw [integral_const_mul]
  refine mul_nonneg (hb _) ?_
  have hc : Continuous fun θ => Pot (pol (exp (ρ l)) θ + w) :=
    Pot_cont.comp ((pol_t _).add continuous_const)
  have il : Integrable (fun θ => Pot (pol (exp (ρ l)) θ + w)) unif :=
    Integrable.of_bound hc.aestronglyMeasurable _ (.of_forall fun θ => pb (l, θ))
  change 0 ≤ ∫ θ, (Pot (pol (exp (ρ l)) θ + w) - max (ρ l) 0) ∂unif
  rw [integral_sub il (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have := Pot_avg w (exp_pos (ρ l))
  rw [log_exp] at this
  linarith

/-- An index of maximal level parameter. -/
def top (ρ : Fin N → ℝ) (l : Fin (d+1) → Fin N) : Fin (d+1) :=
  (Finset.exists_max_image Finset.univ (fun i => ρ (l i)) Finset.univ_nonempty).choose
lemma top_le (ρ : Fin N → ℝ) (l : Fin (d+1) → Fin N) (i : Fin (d+1)) : ρ (l i) ≤ ρ (l (top ρ l)) :=
  (Finset.exists_max_image Finset.univ (fun i => ρ (l i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

lemma max_pot {p : Fin N → ℝ} (hp : Wt p) (ρ : Fin N → ℝ) :
    ∫ x : Fin (d+1) → Fin N × ℝ, max (ρ (lv x (top ρ (lv x)))) 0 ∂(Measure.pi fun _ => base p) ≤
      ∫ x : Fin (d+1) → Fin N × ℝ, Pot (tot ρ x) ∂(Measure.pi fun _ => base p) := by
  have := hp.probBase
  let b : Fin (d+1) → (Fin (d+1) → Fin N) → ℝ := fun j l => if top ρ l = j then 1 else 0
  have b0 : ∀ j l, 0 ≤ b j l := fun j l => by simp only [b]; split_ifs <;> norm_num
  have e1 : ∀ x : Fin (d+1) → Fin N × ℝ, max (ρ (lv x (top ρ (lv x)))) 0 =
      ∑ j, b j (lv x) * max (ρ (lv x j)) 0 := fun x => by simp [b]
  have e2 : ∀ x : Fin (d+1) → Fin N × ℝ, Pot (tot ρ x) = ∑ j, b j (lv x) * Pot (tot ρ x) :=
    fun x => by simp [b]
  simp only [e1]
  rw [integral_finsetSum _ fun j _ => lv_int (B := base p) fun l => b j l * max (ρ (l j)) 0]
  rw [integral_congr_ae (.of_forall e2), integral_finsetSum _ fun j _ => lvpot_int (B := base p) ρ (b j)]
  exact Finset.sum_le_sum fun j _ => pt_pot hp ρ j (b j) (b0 j)

lemma lev_set {q : Fin N → ℝ} (hq : ∀ l, 0 ≤ q l) (P : Fin N → Prop) [DecidablePred P] :
    lev q {l | P l} = ENNReal.ofReal (∑ l with P l, q l) := by
  rw [lev, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg fun l _ => hq l,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ (Set.toFinite _).measurableSet, smul_eq_mul]
  by_cases h : P l <;> simp [h]

/-- Coercivity from the subset inequality with margin `η`. -/
theorem coercive {p al : Fin N → ℝ} (hp : Wt p) (ha : ∀ l, 0 ≤ al l) {η : ℝ} (hη : 0 ≤ η)
    (sub : ∀ A : Finset (Fin N), ∑ l ∈ A, p l * ((d + 1) * al l + η) ≤
      1 - (1 - ∑ l ∈ A, p l) ^ (d + 1)) (ρ : Fin N → ℝ) :
    ∑ l, p l * ((d + 1) * al l + η) * max (ρ l) 0 ≤
      ∫ x : Fin (d+1) → Fin N × ℝ, Pot (tot ρ x) ∂(Measure.pi fun _ => base p) := by
  classical
  have := hp.probBase
  have := hp.prob
  refine le_trans ?_ (max_pot hp ρ)
  set P : Measure (Fin (d+1) → Fin N × ℝ) := Measure.pi fun _ => base p
  let q : Fin N → ℝ := fun l => p l * ((d + 1) * al l + η)
  have q0 : ∀ l, 0 ≤ q l := fun l =>
    mul_nonneg (hp.pos l).le (add_nonneg (mul_nonneg (by positivity) (ha l)) hη)
  let M : (Fin (d+1) → Fin N) → ℝ := fun l => max (ρ (l (top ρ l))) 0
  have iM : Integrable (fun x => M (lv x)) P := lv_int M
  have M0 : ∀ l, 0 ≤ M l := fun l => le_max_right _ _
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => M0 _),
    ofReal_integral_eq_lintegral_ofReal iM (.of_forall fun x => M0 _)]
  have L : ENNReal.ofReal (∑ l, q l * max (ρ l) 0) = ∫⁻ l, ENNReal.ofReal (max (ρ l) 0) ∂(lev q) := by
    rw [lev, lintegral_finsetSum_measure,
      ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (q0 l) (le_max_right _ _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, ENNReal.ofReal_mul (q0 l), smul_eq_mul]
  rw [L, lintegral_eq_lintegral_meas_lt (f := fun l => max (ρ l) 0) (lev q)
    (.of_forall fun l => le_max_right _ _)
    (measurable_of_finite _).aemeasurable,
    lintegral_eq_lintegral_meas_lt (f := fun x => M (lv x)) P (.of_forall fun x => M0 _) iM.aemeasurable]
  refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht => ?_)
  have t0 : 0 < t := ht
  set A : Finset (Fin N) := Finset.univ.filter fun l => t < ρ l
  have h1 : {l | t < max (ρ l) 0} = {l | t < ρ l} := by
    ext l; simp [lt_max_iff, t0.not_gt]
  rw [h1, lev_set q0]
  have h2 : {x : Fin (d+1) → Fin N × ℝ | t < M (lv x)} =
      (Set.univ.pi fun _ : Fin (d+1) => {y : Fin N × ℝ | ¬ t < ρ y.1})ᶜ := by
    ext x
    simp only [M, Set.mem_ofPred, lt_max_iff, t0.not_gt, or_false, mem_compl_iff, mem_univ_pi,
      not_forall, not_not]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨i, hi⟩ => lt_of_lt_of_le hi (top_le ρ (lv x) i)⟩
  have m1 : MeasurableSet {y : Fin N × ℝ | ¬ t < ρ y.1} :=
    (Set.toFinite {l : Fin N | ¬ t < ρ l}).measurableSet.preimage measurable_fst
  have h3 : base p {y : Fin N × ℝ | ¬ t < ρ y.1} = ENNReal.ofReal (1 - ∑ l ∈ A, p l) := by
    have e : {y : Fin N × ℝ | ¬ t < ρ y.1} = {l : Fin N | ¬ t < ρ l} ×ˢ univ := by
      ext y; simp
    rw [e, base, Measure.prod_prod, measure_univ, mul_one, lev_set fun l => (hp.pos l).le]
    congr 1
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => t < ρ l) p
    rw [hp.one] at this
    linarith
  have hA1 : ∑ l ∈ A, p l ≤ 1 := hp.one ▸ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun l _ _ => (hp.pos l).le
  rw [h2, prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => m1), Measure.pi_pi]
  simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _)]
  exact ENNReal.ofReal_le_ofReal (sub A)

end Dense
