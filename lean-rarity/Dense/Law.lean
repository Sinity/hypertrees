import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Dense.LogDet

/-! Expected logarithm of a sum of `b` terms which share one variable and are otherwise
independent. -/
noncomputable section
namespace Dense
open MeasureTheory ProbabilityTheory Real Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Law of the sum of `d` independent variables of law `μ`. -/
def sumLaw (d : ℕ) (μ : Measure ℂ) : Measure ℂ :=
  (Measure.pi fun _ : Fin d => μ).map fun w => ∑ j, w j

instance (d : ℕ) (μ : Measure ℂ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (sumLaw d μ) := by
  unfold sumLaw; infer_instance

/-- Local average of `κ`. -/
def dens (κ : ℂ → ℝ) (η : Measure ℂ) (z : ℂ) : ℝ := ∫ w, κ (z + w) ∂η

section law
variable (μ : Measure ℂ) [IsProbabilityMeasure μ] {d : ℕ}

abbrev sgnSum (σ : Fin d → ι) (ε : Fin d → ℝ) (t : ι → ℂ) : ℂ := ∑ j, (ε j : ℂ) * t (σ j)

lemma coord_indep : iIndepFun (fun (k : ι) (t : ι → ℂ) => t k) (Measure.pi fun _ : ι => μ) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

lemma coord_law (k : ι) : (Measure.pi fun _ : ι => μ).map (fun t => t k) = μ :=
  (measurePreserving_eval (fun _ : ι => μ) k).map_eq

lemma sgnSum_law (hs : μ.map (fun z => -z) = μ) (σ : Fin d → ι) (hσ : Function.Injective σ)
    (ε : Fin d → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    (Measure.pi fun _ : ι => μ).map (sgnSum σ ε) = sumLaw d μ := by
  have h1 : iIndepFun (fun (j : Fin d) (t : ι → ℂ) => (ε j : ℂ) * t (σ j))
      (Measure.pi fun _ : ι => μ) :=
    ((coord_indep μ).precomp hσ).comp (fun j z => (ε j : ℂ) * z) fun j => by fun_prop
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun j => Measurable.aemeasurable (by fun_prop)).mp h1
  have h3 : ∀ j, (Measure.pi fun _ : ι => μ).map (fun t => (ε j : ℂ) * t (σ j)) = μ := by
    intro j
    rcases hε j with h | h
    · simpa [h] using coord_law μ (σ j)
    · simp only [h, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
      have : (fun t : ι → ℂ => -t (σ j)) = (fun z => -z) ∘ fun t => t (σ j) := rfl
      rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), coord_law, hs]
  simp only [h3] at h2
  rw [sumLaw, ← h2, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma joint1 (hs : μ.map (fun z => -z) = μ) (i : ι) (σ : Fin d → ι) (hσ : Function.Injective σ)
    (hi : ∀ j, σ j ≠ i) (ε : Fin d → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    (Measure.pi fun _ : ι => μ).map (fun t => (t i, sgnSum σ ε t)) = μ.prod (sumLaw d μ) := by
  have h := (coord_indep (ι := ι) μ).indepFun_finset {i} (univ.erase i)
    (disjoint_singleton_left.mpr (notMem_erase i univ)) (fun k => by fun_prop)
  have h' : IndepFun (fun t : ι → ℂ => t i) (sgnSum σ ε) (Measure.pi fun _ : ι => μ) :=
    h.comp (φ := fun p : ({i} : Finset ι) → ℂ => p ⟨i, mem_singleton_self i⟩)
      (ψ := fun p : ↥(Finset.erase univ i) → ℂ =>
        ∑ j, (ε j : ℂ) * p ⟨σ j, mem_erase.mpr ⟨hi j, mem_univ _⟩⟩) (by fun_prop) (by fun_prop)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aemeasurable (by fun_prop))).mp h', coord_law,
    sgnSum_law μ hs σ hσ ε hε]

lemma joint2 (hs : μ.map (fun z => -z) = μ) (i : ι) (σ τ : Fin d → ι) (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) (hi : ∀ j, σ j ≠ i) (hi' : ∀ j, τ j ≠ i)
    (hd : ∀ j k, σ j ≠ τ k)
    (ε ε' : Fin d → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) (hε' : ∀ j, ε' j = 1 ∨ ε' j = -1) :
    (Measure.pi fun _ : ι => μ).map (fun t => (t i, sgnSum σ ε t, sgnSum τ ε' t)) =
      μ.prod ((sumLaw d μ).prod (sumLaw d μ)) := by
  have h := (coord_indep (ι := ι) μ).indepFun_finset {i} (univ.erase i)
    (disjoint_singleton_left.mpr (notMem_erase i univ)) (fun k => by fun_prop)
  have h' : IndepFun (fun t : ι → ℂ => t i) (fun t => (sgnSum σ ε t, sgnSum τ ε' t))
      (Measure.pi fun _ : ι => μ) :=
    h.comp (φ := fun p : ({i} : Finset ι) → ℂ => p ⟨i, mem_singleton_self i⟩)
      (ψ := fun p : ↥(Finset.erase univ i) → ℂ =>
        (∑ j, (ε j : ℂ) * p ⟨σ j, mem_erase.mpr ⟨hi j, mem_univ _⟩⟩,
          ∑ j, (ε' j : ℂ) * p ⟨τ j, mem_erase.mpr ⟨hi' j, mem_univ _⟩⟩))
      (by fun_prop) (by fun_prop)
  have k := (coord_indep (ι := ι) μ).indepFun_finset (univ.image σ) (univ.image τ)
    (by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      obtain ⟨l, _, hl⟩ := mem_image.mp hy
      exact hd j l hl.symm) (fun k => by fun_prop)
  have k' : IndepFun (sgnSum σ ε) (sgnSum τ ε') (Measure.pi fun _ : ι => μ) :=
    k.comp (φ := fun p : ↥(Finset.image σ univ) → ℂ =>
        ∑ j, (ε j : ℂ) * p ⟨σ j, mem_image_of_mem _ (mem_univ j)⟩)
      (ψ := fun p : ↥(Finset.image τ univ) → ℂ =>
        ∑ j, (ε' j : ℂ) * p ⟨τ j, mem_image_of_mem _ (mem_univ j)⟩) (by fun_prop) (by fun_prop)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aemeasurable (by fun_prop))).mp h', coord_law,
    (indepFun_iff_map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aemeasurable (by fun_prop))).mp k',
    sgnSum_law μ hs σ hσ ε hε, sgnSum_law μ hs τ hτ ε' hε']

end law

end Dense
