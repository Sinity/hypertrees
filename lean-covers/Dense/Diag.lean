import Dense.Law
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Expected logarithm of a sum of `b` terms sharing one variable and otherwise independent. -/
noncomputable section
namespace Dense
open MeasureTheory ProbabilityTheory Real Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma dens_bound {κ : ℂ → ℝ} (hc : Continuous κ) (h0 : ∀ z, 0 ≤ κ z) (h1 : ∀ z, κ z ≤ 1)
    (η : Measure ℂ) [IsProbabilityMeasure η] (z : ℂ) :
    0 ≤ dens κ η z ∧ dens κ η z ≤ 1 := by
  refine ⟨integral_nonneg fun w => h0 _, ?_⟩
  have : dens κ η z ≤ ∫ _w, (1:ℝ) ∂η := by
    refine integral_mono_of_nonneg (.of_forall fun w => h0 _) (integrable_const _)
      (.of_forall fun w => h1 _)
  simpa using this

lemma kap_int {κ : ℂ → ℝ} (hc : Continuous κ) (h0 : ∀ z, 0 ≤ κ z) (h1 : ∀ z, κ z ≤ 1)
    (η : Measure ℂ) [IsProbabilityMeasure η] (z : ℂ) : Integrable (fun w => κ (z + w)) η :=
  Integrable.of_bound (by fun_prop) 1 (.of_forall fun w => by
    rw [norm_of_nonneg (h0 _)]; exact h1 _)

lemma dens_meas {κ : ℂ → ℝ} (hc : Continuous κ) (η : Measure ℂ) [IsProbabilityMeasure η] :
    Measurable (dens κ η) := by
  have : StronglyMeasurable (fun p : ℂ × ℂ => κ (p.1 + p.2)) :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => κ (p.1 + p.2)).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- Centered normalized contribution of one term. -/
def dev (κ : ℂ → ℝ) (η : Measure ℂ) (z w : ℂ) : ℝ := κ (z + w) / dens κ η z - 1

section diag
variable {κ : ℂ → ℝ} (hc : Continuous κ) (h0 : ∀ z, 0 ≤ κ z) (h1 : ∀ z, κ z ≤ 1)
  (η : Measure ℂ) [IsProbabilityMeasure η]
include hc h0 h1

omit h0 h1 in
lemma dev_meas : Measurable (fun p : ℂ × ℂ => dev κ η p.1 p.2) := by
  unfold dev
  have := dens_meas hc η
  have := hc.measurable
  fun_prop

omit h0 h1 in
lemma dev2_meas : Measurable
    (fun p : ℂ × ℂ × ℂ => dev κ η p.1 p.2.1 * dev κ η p.1 p.2.2) := by
  have a : Measurable (fun p : ℂ × ℂ × ℂ => dev κ η p.1 p.2.1) :=
    (dev_meas hc η).comp (g := fun p : ℂ × ℂ => dev κ η p.1 p.2) (f := fun p : ℂ × ℂ × ℂ => (p.1, p.2.1))
      (by fun_prop)
  have b : Measurable (fun p : ℂ × ℂ × ℂ => dev κ η p.1 p.2.2) :=
    (dev_meas hc η).comp (g := fun p : ℂ × ℂ => dev κ η p.1 p.2) (f := fun p : ℂ × ℂ × ℂ => (p.1, p.2.2))
      (by fun_prop)
  exact a.mul b

lemma dev_mean {z : ℂ} (hz : dens κ η z ≠ 0) :
    Integrable (dev κ η z) η ∧ ∫ w, dev κ η z w ∂η = 0 := by
  have hi := (kap_int hc h0 h1 η z).div_const (dens κ η z)
  refine ⟨hi.sub (integrable_const 1), ?_⟩
  unfold dev
  rw [integral_sub hi (integrable_const _), integral_div]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [show (∫ w, κ (z + w) ∂η) = dens κ η z from rfl, div_self hz, sub_self]

omit hc in
lemma dev_bound {c : ℝ} (hc0 : 0 < c) {z w : ℂ} (hz : c ≤ dens κ η z) :
    |dev κ η z w| ≤ c⁻¹ + 1 := by
  have hp := hc0.trans_le hz
  have a : 0 ≤ κ (z + w) / dens κ η z := div_nonneg (h0 _) hp.le
  have b : κ (z + w) / dens κ η z ≤ c⁻¹ := by
    rw [div_eq_mul_inv]
    calc _ ≤ 1 * c⁻¹ := mul_le_mul (h1 _) (inv_anti₀ hc0 hz) (inv_nonneg.mpr hp.le) zero_le_one
      _ = _ := one_mul _
  have := inv_pos.mpr hc0
  unfold dev
  rw [abs_le]; constructor <;> linarith

lemma mean_one (μ : Measure ℂ) [IsProbabilityMeasure μ] {c : ℝ} (hc0 : 0 < c)
    (hz : ∀ᵐ z ∂μ, c ≤ dens κ η z) :
    Integrable (fun p : ℂ × ℂ => dev κ η p.1 p.2) (μ.prod η) ∧
      ∫ p, dev κ η p.1 p.2 ∂(μ.prod η) = 0 := by
  have hm := (dev_meas hc η).aestronglyMeasurable (μ := μ.prod η)
  have hi : Integrable (fun p : ℂ × ℂ => dev κ η p.1 p.2) (μ.prod η) := by
    refine Integrable.of_bound hm (c⁻¹ + 1) ?_
    have := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := η)).ae hz
    filter_upwards [this] with p hp
    exact dev_bound h0 h1 η hc0 hp
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  rw [integral_congr_ae (g := fun _ => (0:ℝ)) ?_, integral_zero]
  filter_upwards [hz] with z hz
  exact (dev_mean hc h0 h1 η (hc0.trans_le hz).ne').2

lemma mean_two (μ : Measure ℂ) [IsProbabilityMeasure μ] {c : ℝ} (hc0 : 0 < c)
    (hz : ∀ᵐ z ∂μ, c ≤ dens κ η z) :
    ∫ p : ℂ × ℂ × ℂ, dev κ η p.1 p.2.1 * dev κ η p.1 p.2.2 ∂(μ.prod (η.prod η)) = 0 := by
  have hm := dev2_meas hc η
  have hi : Integrable (fun p : ℂ × ℂ × ℂ => dev κ η p.1 p.2.1 * dev κ η p.1 p.2.2)
      (μ.prod (η.prod η)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable ((c⁻¹ + 1) * (c⁻¹ + 1)) ?_
    have := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := η.prod η)).ae hz
    filter_upwards [this] with p hp
    rw [norm_mul]
    exact mul_le_mul (dev_bound h0 h1 η hc0 hp) (dev_bound h0 h1 η hc0 hp) (abs_nonneg _)
      (by positivity)
  have key : ∀ᵐ z ∂μ, ∫ q : ℂ × ℂ, dev κ η z q.1 * dev κ η z q.2 ∂(η.prod η) = 0 := ?_
  · have h := integral_prod (μ := μ) (ν := η.prod η)
      (fun p : ℂ × ℂ × ℂ => dev κ η p.1 p.2.1 * dev κ η p.1 p.2.2) hi
    exact h.trans ((integral_congr_ae key).trans (by simp))
  filter_upwards [hz] with z hz
  have e : ∫ q : ℂ × ℂ, dev κ η z q.1 * dev κ η z q.2 ∂(η.prod η) =
      (∫ w, dev κ η z w ∂η) * ∫ w, dev κ η z w ∂η := integral_prod_mul _ _
  rw [e, (dev_mean hc h0 h1 η (hc0.trans_le hz).ne').2,
    zero_mul]

end diag

section terms
variable {κ : ℂ → ℝ} (hc : Continuous κ) (h0 : ∀ z, 0 ≤ κ z) (h1 : ∀ z, κ z ≤ 1)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hs : μ.map (fun z => -z) = μ) {d : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hz : ∀ᵐ z ∂μ, c ≤ dens κ (sumLaw d μ) z) (i : ι)
include hc h0 h1 hs hc0 hz

lemma term_mean (σ : Fin d → ι) (hσ : Function.Injective σ) (hi : ∀ j, σ j ≠ i)
    (ε : Fin d → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∫ t, dev κ (sumLaw d μ) (t i) (sgnSum σ ε t) ∂(Measure.pi fun _ : ι => μ) = 0 := by
  have h := (mean_one hc h0 h1 (sumLaw d μ) μ hc0 hz).2
  rw [← joint1 μ hs i σ hσ hi ε hε] at h
  have h2 := integral_map (μ := Measure.pi fun _ : ι => μ) (φ := fun t => (t i, sgnSum σ ε t))
    (Measurable.aemeasurable (by fun_prop)) ((dev_meas hc (sumLaw d μ)).aestronglyMeasurable)
  exact h2.symm.trans h

lemma term_cov (σ τ : Fin d → ι) (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) (hi : ∀ j, σ j ≠ i) (hi' : ∀ j, τ j ≠ i)
    (hd : ∀ j k, σ j ≠ τ k)
    (ε ε' : Fin d → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) (hε' : ∀ j, ε' j = 1 ∨ ε' j = -1) :
    ∫ t, dev κ (sumLaw d μ) (t i) (sgnSum σ ε t) * dev κ (sumLaw d μ) (t i) (sgnSum τ ε' t)
      ∂(Measure.pi fun _ : ι => μ) = 0 := by
  have h := mean_two hc h0 h1 (sumLaw d μ) μ hc0 hz
  rw [← joint2 μ hs i σ τ hσ hτ hi hi' hd ε ε' hε hε'] at h
  have m := dev2_meas hc (sumLaw d μ)
  have h2 := integral_map (μ := Measure.pi fun _ : ι => μ)
    (φ := fun t => (t i, sgnSum σ ε t, sgnSum τ ε' t))
    (Measurable.aemeasurable (by fun_prop)) m.aestronglyMeasurable
  exact h2.symm.trans h

end terms

/-- Expected logarithm of a diagonal entry. -/
theorem diag_log {κ : ℂ → ℝ} (hc : Continuous κ) (h0 : ∀ z, 0 ≤ κ z) (h1 : ∀ z, κ z ≤ 1)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hs : μ.map (fun z => -z) = μ) {d : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hz : ∀ᵐ z ∂μ, c ≤ dens κ (sumLaw d μ) z) (i : ι)
    {X : Type*} [Fintype X] [DecidableEq X] (σ : X → Fin d → ι)
    (hσ : ∀ x, Function.Injective (σ x)) (hi : ∀ x j, σ x j ≠ i)
    (hd : ∀ x y, x ≠ y → ∀ j k, σ x j ≠ σ y k)
    (ε : X → Fin d → ℝ) (hε : ∀ x j, ε x j = 1 ∨ ε x j = -1)
    (hl : ∀ᵐ t ∂(Measure.pi fun _ : ι => μ), c * (Fintype.card X + 1) ≤
      κ (t i) + ∑ x, κ (t i + sgnSum (σ x) (ε x) t)) :
    log (Fintype.card X + 1) + ∫ z, log (dens κ (sumLaw d μ) z) ∂μ -
      (1 + 2 * (2 + 4 * |log c|) * (c⁻¹ + 1) ^ 2) / (Fintype.card X + 1) ≤
    ∫ t, log (κ (t i) + ∑ x, κ (t i + sgnSum (σ x) (ε x) t)) ∂(Measure.pi fun _ : ι => μ) := by
  set P := Measure.pi fun _ : ι => μ
  set η := sumLaw d μ
  set g := dens κ η
  set b : ℝ := Fintype.card X + 1
  have hb : 0 < b := by positivity
  set B := c⁻¹ + 1
  have hB : 0 < B := by positivity
  set K := 2 + 4 * |log c|
  have hK : 0 ≤ K := by positivity
  let Q : (ι → ℂ) → ℝ := fun t => κ (t i) + ∑ x, κ (t i + sgnSum (σ x) (ε x) t)
  let Y : X → (ι → ℂ) → ℝ := fun x t => dev κ η (t i) (sgnSum (σ x) (ε x) t)
  let Y0 : (ι → ℂ) → ℝ := fun t => dev κ η (t i) 0
  have mk := hc.measurable
  have mg : Measurable g := dens_meas hc η
  have mdev := dev_meas hc η
  have mY : ∀ x, Measurable (Y x) := fun x =>
    mdev.comp (g := fun p : ℂ × ℂ => dev κ η p.1 p.2)
      (f := fun t : ι → ℂ => (t i, sgnSum (σ x) (ε x) t)) (by fun_prop)
  have mY0 : Measurable Y0 := mdev.comp (g := fun p : ℂ × ℂ => dev κ η p.1 p.2)
      (f := fun t : ι → ℂ => (t i, (0:ℂ))) (by fun_prop)
  have mQ : Measurable Q := by
    have : Continuous Q := by unfold Q; fun_prop
    exact this.measurable
  have hg : ∀ᵐ t ∂P, c ≤ g (t i) :=
    (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hz
  have bY : ∀ x, ∀ᵐ t ∂P, |Y x t| ≤ B := fun x => by
    filter_upwards [hg] with t ht; exact dev_bound h0 h1 η hc0 ht
  have bY0 : ∀ᵐ t ∂P, |Y0 t| ≤ B := by
    filter_upwards [hg] with t ht; exact dev_bound h0 h1 η hc0 ht
  have iY : ∀ x, Integrable (Y x) P := fun x =>
    Integrable.of_bound (mY x).aestronglyMeasurable B (bY x)
  have iY0 : Integrable Y0 P := Integrable.of_bound mY0.aestronglyMeasurable B bY0
  have iYY : ∀ x y, Integrable (fun t => Y x t * Y y t) P := fun x y =>
    Integrable.of_bound ((mY x).mul (mY y)).aestronglyMeasurable (B * B) (by
      filter_upwards [bY x, bY y] with t h h'
      rw [norm_mul]; exact mul_le_mul h h' (abs_nonneg _) hB.le)
  have eY : ∀ x, ∫ t, Y x t ∂P = 0 := fun x =>
    term_mean hc h0 h1 μ hs hc0 hz i (σ x) (hσ x) (hi x) (ε x) (hε x)
  have eYY : ∀ x y, x ≠ y → ∫ t, Y x t * Y y t ∂P = 0 := fun x y hxy =>
    term_cov hc h0 h1 μ hs hc0 hz i (σ x) (σ y) (hσ x) (hσ y) (hi x) (hi y) (hd x y hxy)
      (ε x) (ε y) (hε x) (hε y)
  have eY0 : -1 ≤ ∫ t, Y0 t ∂P := by
    have : ∫ _t, (-1:ℝ) ∂P ≤ ∫ t, Y0 t ∂P := by
      refine integral_mono_ae (integrable_const _) iY0 ?_
      filter_upwards [hg] with t ht
      have := div_nonneg (h0 (t i + 0)) (hc0.trans_le ht).le
      change -1 ≤ κ (t i + 0) / g (t i) - 1
      linarith
    simpa using this
  let S : (ι → ℂ) → ℝ := fun t => ∑ x, Y x t
  have iS : Integrable S P := integrable_finsetSum _ fun x _ => iY x
  have eS : ∫ t, S t ∂P = 0 := by
    rw [integral_finsetSum _ fun x _ => iY x]; simp [eY]
  have hS2 : ∀ t, S t ^ 2 = ∑ x, ∑ y, Y x t * Y y t := fun t => by
    simp only [S, sq, sum_mul_sum]
  have iS2 : Integrable (fun t => S t ^ 2) P := by
    simp only [hS2]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => iYY x y
  have eS2 : ∫ t, S t ^ 2 ∂P ≤ Fintype.card X * B ^ 2 := by
    simp only [hS2]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => iYY x y]
    have : (Fintype.card X : ℝ) * B ^ 2 = ∑ _x : X, B ^ 2 := by simp
    rw [this]
    refine sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => iYY x y, sum_eq_single x (fun y _ h => eYY x y h.symm)
      (fun h => (h (mem_univ x)).elim)]
    have h2 : ∫ t, Y x t * Y x t ∂P ≤ ∫ _t, B ^ 2 ∂P := by
      refine integral_mono_ae (iYY x x) (integrable_const _) ?_
      filter_upwards [bY x] with t ht
      have := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
      simpa [sq] using this
    simpa using h2
  have iY2 : Integrable (fun t => Y0 t ^ 2) P :=
    Integrable.of_bound (mY0.pow_const 2).aestronglyMeasurable (B ^ 2) (by
      filter_upwards [bY0] with t h
      rw [norm_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  have eY2 : ∫ t, Y0 t ^ 2 ∂P ≤ B ^ 2 := by
    have h2 : ∫ t, Y0 t ^ 2 ∂P ≤ ∫ _t, B ^ 2 ∂P := by
      refine integral_mono_ae iY2 (integrable_const _) ?_
      filter_upwards [bY0] with t ht
      exact sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
    simpa using h2
  have ilg : Integrable (fun t : ι → ℂ => log (g (t i))) P := by
    refine Integrable.of_bound
      (measurable_log.comp (mg.comp (measurable_pi_apply i))).aestronglyMeasurable (|log c|) ?_
    filter_upwards [hg] with t ht
    have a := log_le_log hc0 ht
    have e := log_nonpos (hc0.trans_le ht).le (dens_bound hc h0 h1 η (t i)).2
    rw [norm_eq_abs, abs_of_nonpos e, abs_of_nonpos (a.trans e)]; linarith
  have elg : ∫ t : ι → ℂ, log (g (t i)) ∂P = ∫ z, log (g z) ∂μ := by
    have h := coord_law (ι := ι) μ i
    conv_rhs => rw [← h]
    exact (integral_map (μ := P) (φ := fun t : ι → ℂ => t i) (f := fun z => log (g z))
      (measurable_pi_apply i).aemeasurable
      (measurable_log.comp mg).aestronglyMeasurable).symm
  have point : ∀ᵐ t ∂P, log b + log (g (t i)) + (Y0 t + S t) / b -
      K * (2 * Y0 t ^ 2 + 2 * S t ^ 2) / b ^ 2 ≤ log (Q t) := by
    filter_upwards [hg, hl] with t ht hQ
    have gp : 0 < g (t i) := hc0.trans_le ht
    have gle : g (t i) ≤ 1 := (dens_bound hc h0 h1 η (t i)).2
    have Qp : 0 < Q t := (by positivity : 0 < c * b).trans_le hQ
    have hx : c ≤ Q t / (b * g (t i)) := by
      rw [le_div_iff₀ (by positivity)]
      calc c * (b * g (t i)) ≤ c * (b * 1) := by gcongr
        _ ≤ Q t := by rw [mul_one]; exact hQ
    have hlog := log_ge hc0 hx
    rw [log_div Qp.ne' (by positivity), log_mul hb.ne' gp.ne'] at hlog
    have ex : Q t / (b * g (t i)) - 1 = (Y0 t + S t) / b := by
      have h3 : Y0 t + S t = Q t / g (t i) - b := by
        simp only [Y0, S, Y, Q, dev, add_zero, sum_sub_distrib, add_div, sum_div]
        simp [b]; ring
      rw [h3]; field_simp
    rw [ex] at hlog
    have h4 : ((Y0 t + S t) / b) ^ 2 ≤ (2 * Y0 t ^ 2 + 2 * S t ^ 2) / b ^ 2 := by
      rw [div_pow]; gcongr; nlinarith [sq_nonneg (Y0 t - S t)]
    have h5 := mul_le_mul_of_nonneg_left h4 hK
    rw [mul_div_assoc]
    linarith
  have iQ : Integrable (fun t => log (Q t)) P := by
    refine Integrable.of_bound (measurable_log.comp mQ).aestronglyMeasurable (|log (c * b)| + |log b|) ?_
    filter_upwards [hl] with t hQ
    have hcb : 0 < c * b := by positivity
    have a := log_le_log hcb hQ
    have e : Q t ≤ b := by
      have : ∑ x, κ (t i + sgnSum (σ x) (ε x) t) ≤ ∑ _x : X, (1:ℝ) := sum_le_sum fun x _ => h1 _
      simp at this
      have := h1 (t i)
      simp only [Q, b]; linarith
    have e' := log_le_log (hcb.trans_le hQ) e
    rw [norm_eq_abs, abs_le]
    have := neg_abs_le (log (c * b)); have := le_abs_self (log b)
    have := abs_nonneg (log (c * b)); have := abs_nonneg (log b)
    constructor <;> linarith
  have i1 : Integrable (fun t => log b + log (g (t i))) P := (integrable_const _).add ilg
  have i2 : Integrable (fun t => (Y0 t + S t) / b) P := (iY0.add iS).div_const b
  have i3 : Integrable (fun t => K * (2 * Y0 t ^ 2 + 2 * S t ^ 2) / b ^ 2) P :=
    (((iY2.const_mul 2).add (iS2.const_mul 2)).const_mul K).div_const _
  have fin := integral_mono_ae ((i1.add i2).sub i3) iQ point
  refine le_trans ?_ fin
  have e1 : ∫ t, (log b + log (g (t i))) ∂P = log b + ∫ z, log (g z) ∂μ := by
    rw [integral_add (integrable_const _) ilg, elg]; simp
  have e2 : ∫ t, (Y0 t + S t) / b ∂P = (∫ t, Y0 t ∂P) / b := by
    rw [integral_div, integral_add iY0 iS, eS, add_zero]
  have e3 : ∫ t, K * (2 * Y0 t ^ 2 + 2 * S t ^ 2) / b ^ 2 ∂P =
      K * (2 * ∫ t, Y0 t ^ 2 ∂P + 2 * ∫ t, S t ^ 2 ∂P) / b ^ 2 := by
    rw [integral_div, integral_const_mul,
      integral_add (iY2.const_mul 2) (iS2.const_mul 2), integral_const_mul, integral_const_mul]
  have e4 := (integral_sub (i1.add i2) i3).trans (congrArg (· - _) (integral_add i1 i2))
  rw [e1, e2, e3] at e4
  refine le_trans ?_ e4.ge
  have h6 : (-1) / b ≤ (∫ t, Y0 t ∂P) / b := by gcongr
  have h7 : K * (2 * ∫ t, Y0 t ^ 2 ∂P + 2 * ∫ t, S t ^ 2 ∂P) / b ^ 2 ≤ 2 * K * B ^ 2 / b := by
    calc _ ≤ K * (2 * B ^ 2 + 2 * (Fintype.card X * B ^ 2)) / b ^ 2 := by gcongr
      _ = 2 * K * B ^ 2 / b := by
        have : (Fintype.card X : ℝ) = b - 1 := by simp [b]
        rw [this]; field_simp; ring
  have h8 : (1 + 2 * K * B ^ 2) / b = 1 / b + 2 * K * B ^ 2 / b := add_div _ _ _
  have h9 : (-1) / b = -(1 / b) := neg_div _ _
  rw [h8]; linarith

end Dense
