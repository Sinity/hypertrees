import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! `∫ det (∑ₑ κ(⟨δₑ,t⟩) δₑ δₑᵀ) dt` over `ℂ^ι` counts the bases among the vectors `δₑ`. -/
noncomputable section
namespace Dense
open MeasureTheory Matrix Finset
open scoped Matrix

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- The complex linear form of a real vector. -/
def form (a : ι → ℝ) (t : ι → ℂ) : ℂ := ∑ i, (a i : ℂ) * t i

/-- The random curvature matrix. -/
def curv (δ : E → ι → ℝ) (κ : ℂ → ℝ) (t : ι → ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ e, κ (form (δ e) t) * (δ e i * δ e j)

/-- The matrix of the selected rows. -/
def sel (δ : E → ι → ℝ) (f : ι → E) : Matrix ι ι ℝ := Matrix.of fun i j => δ (f i) j

def cmap (M : Matrix ι ι ℝ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := Matrix.toLin' (M.map (algebraMap ℝ ℂ))

lemma cmap_apply (M : Matrix ι ι ℝ) (t : ι → ℂ) (i : ι) : cmap M t i = form (M i) t := by
  simp [cmap, form, Matrix.mulVec, dotProduct]

lemma cmap_det (M : Matrix ι ι ℝ) :
    LinearMap.det ((cmap M).restrictScalars ℝ) = M.det ^ 2 := by
  rw [LinearMap.det_restrictScalars, cmap, LinearMap.det_toLin', Algebra.norm_complex_apply]
  have : (M.map (algebraMap ℝ ℂ)).det = ((M.det : ℝ) : ℂ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [this, Complex.normSq_ofReal, sq]

lemma integral_prod (κ : ℂ → ℝ) (hκ : ∫ z, κ z = 1) (hi : Integrable κ)
    (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    Integrable (fun t : ι → ℂ => ∏ i, κ (form (M i) t)) ∧
    ∫ t : ι → ℂ, ∏ i, κ (form (M i) t) = (M.det ^ 2)⁻¹ := by
  let L := (cmap M).restrictScalars ℝ
  have hd : LinearMap.det L ≠ 0 := by rw [cmap_det]; positivity
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ι → ℂ)) hd
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  let e := (LinearEquiv.ofIsUnitDet (f := L) (v := Module.finBasis ℝ (ι → ℂ))
    (v' := Module.finBasis ℝ (ι → ℂ)) (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr hd))
  have he : MeasurableEmbedding L := by
    have : (L : (ι → ℂ) → (ι → ℂ)) = e.toContinuousLinearEquiv.toHomeomorph := by
      ext x; rfl
    rw [this]; exact e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hprod : Integrable (fun u : ι → ℂ => ∏ i, κ (u i)) := Integrable.fintype_prod (fun _ => hi)
  have hint : ∫ u : ι → ℂ, ∏ i, κ (u i) = 1 := by
    rw [integral_fintype_prod_volume_eq_prod]; simp [hκ]
  have hfun : (fun t : ι → ℂ => ∏ i, κ (form (M i) t)) = (fun u : ι → ℂ => ∏ i, κ (u i)) ∘ L := by
    funext t; simp only [Function.comp]
    exact prod_congr rfl fun i _ => by rw [← cmap_apply]; rfl
  have hmap' : Measure.map L volume = ENNReal.ofReal ((M.det ^ 2)⁻¹) • volume := by
    rw [hmap, cmap_det, abs_of_nonneg (by positivity)]
  constructor
  · rw [hfun, ← he.integrable_map_iff, hmap']
    exact hprod.smul_measure ENNReal.ofReal_ne_top
  · rw [hfun]
    simp only [Function.comp_def]
    rw [← he.integral_map (g := fun u : ι → ℂ => ∏ i, κ (u i)), hmap', integral_smul_measure, hint,
      ENNReal.toReal_ofReal (by positivity)]
    simp

lemma curv_det (δ : E → ι → ℝ) (κ : ℂ → ℝ) (t : ι → ℂ) :
    (curv δ κ t).det = ∑ f : ι → E,
      ((∏ i, δ (f i) i) * (sel δ f).det) * ∏ i, κ (form (sel δ f i) t) := by
  have h : (curv δ κ t) = fun i => ∑ e, (κ (form (δ e) t) * δ e i) • δ e := by
    funext i j
    simp [curv, mul_assoc]
  change detRowAlternating (curv δ κ t) = _
  rw [h]
  change (detRowAlternating (R := ℝ) (n := ι)).toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  change _ • (sel δ f).det = _
  have h2 : (∏ i, (κ (form (δ (f i)) t) * δ (f i) i)) * (sel δ f).det =
      ((∏ i, δ (f i) i) * (sel δ f).det) * ∏ i, κ (form (δ (f i)) t) := by
    rw [prod_mul_distrib]; ring
  exact h2

open scoped Classical in
theorem integral_curv (δ : E → ι → ℝ) (κ : ℂ → ℝ) (hκ : ∫ z, κ z = 1) (hi : Integrable κ) :
    Integrable (fun t => (curv δ κ t).det) ∧
    ∫ t, (curv δ κ t).det =
      ((univ.filter fun f : ι → E => (sel δ f).det ≠ 0).card : ℝ) / (Fintype.card ι).factorial := by
  simp only [curv_det]
  have term : ∀ f : ι → E, Integrable (fun t : ι → ℂ =>
      ((∏ i, δ (f i) i) * (sel δ f).det) * ∏ i, κ (form (sel δ f i) t)) ∧
      ∫ t : ι → ℂ, ((∏ i, δ (f i) i) * (sel δ f).det) * ∏ i, κ (form (sel δ f i) t) =
        if (sel δ f).det ≠ 0 then (∏ i, δ (f i) i) / (sel δ f).det else 0 := by
    intro f
    by_cases h : (sel δ f).det = 0
    · simp [h]
    · obtain ⟨h1, h2⟩ := integral_prod κ hκ hi _ h
      refine ⟨h1.const_mul _, ?_⟩
      rw [integral_const_mul, h2, ite_eq_left h]; field_simp
  refine ⟨integrable_finsetSum _ fun f _ => (term f).1, ?_⟩
  rw [integral_finsetSum _ fun f _ => (term f).1]
  simp only [(term _).2]
  set F := fun f : ι → E => if (sel δ f).det ≠ 0 then (∏ i, δ (f i) i) / (sel δ f).det else 0
  have hperm : ∀ σ : Equiv.Perm ι, ∑ f, F f = ∑ f, F (f ∘ σ) := fun σ =>
    (Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl E)) F).symm.trans
      (sum_congr rfl fun f _ => by congr 1)
  have hsel : ∀ (σ : Equiv.Perm ι) f, (sel δ (f ∘ σ)).det = Equiv.Perm.sign σ * (sel δ f).det :=
    fun σ f => det_permute σ (sel δ f)
  have hf : ∀ f, ∑ σ : Equiv.Perm ι, F (f ∘ σ) = if (sel δ f).det ≠ 0 then 1 else 0 := by
    intro f
    by_cases h : (sel δ f).det = 0
    · simp [F, hsel, h]
    · have : ∀ σ : Equiv.Perm ι, F (f ∘ σ) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, sel δ f (σ i) i) / (sel δ f).det := by
        intro σ
        have hs : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have hs0 : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one hs
        simp only [F, hsel]
        rw [ite_eq_left (mul_ne_zero hs0 h), div_eq_div_iff (mul_ne_zero hs0 h) h]
        change (∏ i, δ (f (σ i)) i) * (sel δ f).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∏ i, δ (f (σ i)) i) * (((Equiv.Perm.sign σ : ℤ) : ℝ) * (sel δ f).det)
        linear_combination (-(∏ i, δ (f (σ i)) i) * (sel δ f).det) * hs
      rw [sum_congr rfl fun σ _ => this σ, ← sum_div, ← det_apply', div_self h, ite_eq_left h]
  have hfac : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hfac, ← Fintype.card_perm, mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const,
    sum_congr rfl fun σ _ => hperm σ, sum_comm, sum_congr rfl fun f _ => hf f, sum_boole]

open scoped Classical in
/-- The number of independent families is at most `|ι|!` times the number of bases. -/
theorem families (δ : E → ι → ℝ) (B : Finset (Finset E))
    (hB : ∀ S : Finset E, S.card = Fintype.card ι → LinearIndependent ℝ (fun e : S => δ e) → S ∈ B) :
    (univ.filter fun f : ι → E => (sel δ f).det ≠ 0).card ≤ (Fintype.card ι).factorial * B.card := by
  have inj : ∀ f : ι → E, (sel δ f).det ≠ 0 → LinearIndependent ℝ (fun i => δ (f i)) :=
    fun f h => linearIndependent_rows_of_det_ne_zero h
  refine card_le_mul_card_image_of_maps_to (f := fun f : ι → E => univ.image f) (t := B) ?_ _ ?_
  · intro f hf
    have h := inj f (mem_filter.mp hf).2
    have hi : Function.Injective f := fun i j hij => h.injective (by simp [hij])
    apply hB
    · rw [card_image_of_injective _ hi, card_univ]
    · let e : ι ≃ (univ.image f : Finset E) := Equiv.ofBijective
        (fun i => ⟨f i, mem_image_of_mem _ (mem_univ i)⟩)
        ⟨fun i j hij => hi (congrArg Subtype.val hij), fun ⟨x, hx⟩ => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact ⟨i, rfl⟩⟩
      rw [← linearIndependent_equiv e]
      exact h
  · intro S _
    let T := (univ.filter fun f : ι → E => (sel δ f).det ≠ 0).filter fun f => univ.image f = S
    by_cases hS : T.Nonempty
    · obtain ⟨f0, h0⟩ := hS
      have h1 := (mem_filter.mp h0)
      have hi0 : Function.Injective f0 := fun i j hij =>
        (inj f0 (mem_filter.mp h1.1).2).injective (by simp [hij])
      have hc : S.card = Fintype.card ι := by
        rw [← h1.2, card_image_of_injective _ hi0, card_univ]
      calc T.card ≤ Fintype.card (ι ↪ S) := by
            rw [← Fintype.card_coe]
            refine Fintype.card_le_of_injective (fun f : T => (⟨fun i => ⟨f.1 i, by
              rw [← (mem_filter.mp f.2).2]; exact mem_image_of_mem _ (mem_univ i)⟩, fun i j hij =>
              (inj f.1 (mem_filter.mp (mem_filter.mp f.2).1).2).injective
                (congrArg δ (congrArg Subtype.val hij))⟩ : ι ↪ S)) ?_
            intro f g hfg
            apply Subtype.ext; funext i
            exact congrArg Subtype.val (DFunLike.congr_fun hfg i)
        _ = (Fintype.card ι).factorial := by
            rw [Fintype.card_embedding_eq, Fintype.card_coe, hc, Nat.descFactorial_self]
    · rw [not_nonempty_iff_eq_empty] at hS
      change T.card ≤ _
      rw [hS]; simp

theorem integral_curv_le (δ : E → ι → ℝ) (κ : ℂ → ℝ) (hκ : ∫ z, κ z = 1) (hi : Integrable κ)
    (B : Finset (Finset E))
    (hB : ∀ S : Finset E, S.card = Fintype.card ι → LinearIndependent ℝ (fun e : S => δ e) → S ∈ B) :
    ∫ t, (curv δ κ t).det ≤ B.card := by
  classical
  rw [(integral_curv δ κ hκ hi).2, div_le_iff₀ (by positivity)]
  have := families δ B hB
  rw [mul_comm]; exact_mod_cast this

end Dense
