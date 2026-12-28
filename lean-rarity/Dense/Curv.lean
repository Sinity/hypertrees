import Dense.Geo
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! Entries of the curvature matrix of the signed boundary. -/
noncomputable section
namespace Dense
open Finset HallCount SignedSimplex Matrix MeasureTheory

section quad
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

lemma curv_quad (δ : E → ι → ℝ) (κ : ℂ → ℝ) (t : ι → ℂ) (x : ι → ℝ) :
    x ⬝ᵥ curv δ κ t *ᵥ x = ∑ e, κ (form (δ e) t) * (∑ i, δ e i * x i) ^ 2 := by
  have : ∀ e, κ (form (δ e) t) * (∑ i, δ e i * x i) ^ 2 =
      ∑ i, ∑ j, x i * (κ (form (δ e) t) * (δ e i * δ e j) * x j) := by
    intro e
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [this, dotProduct, mulVec]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change x i * ((∑ e, κ (form (δ e) t) * (δ e i * δ e j)) * x j) = _
  rw [sum_mul, mul_sum]

lemma curv_det_nonneg (δ : E → ι → ℝ) {κ : ℂ → ℝ} (hκ : ∀ z, 0 ≤ κ z) (t : ι → ℂ) :
    0 ≤ (curv δ κ t).det := by
  refine (PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_).det_nonneg
  · ext i j
    simp only [conjTranspose_apply, star_trivial, curv, of_apply]
    exact sum_congr rfl fun e _ => by ring
  · rw [star_trivial, curv_quad]
    exact sum_nonneg fun e _ => mul_nonneg (hκ _) (sq_nonneg _)
end quad

/-- A probability density used to weigh the facets. -/
structure Weight (κ : ℂ → ℝ) : Prop where
  cont : Continuous κ
  pos : ∀ z, 0 ≤ κ z
  le_one : ∀ z, κ z ≤ 1
  even : ∀ z, κ (-z) = κ z
  int : Integrable κ
  one : ∫ z, κ z = 1

variable {V : Type} [Fintype V] [LinearOrder V] {v : V} {d : ℕ} {κ : ℂ → ℝ} (hκ : Weight κ)
include hκ

lemma kap_sign (e : Faces V (d+1)) (i : Rows v d) (h : i.val ⊆ e.val) (z : ℂ) :
    κ ((bd v d e i : ℂ) * z) = κ z := by
  rcases bd_sign h with h | h <;> simp [h, hκ.even]

/-- Coefficients of the other ridges in a facet through `i`. -/
def coef (i : Rows v d) (x : Ext i) (j : Fin d) : ℝ :=
  bd v d (up i x) i * bd v d (up i x) (side i x j)

omit hκ in
lemma coef_sign (i : Rows v d) (x : Ext i) (j : Fin d) : coef i x j = 1 ∨ coef i x j = -1 := by
  rcases bd_sign ((up_sub i x i).mpr (Or.inl rfl)) with h | h <;>
  rcases bd_sign ((up_sub i x _).mpr (Or.inr ⟨j, rfl⟩)) with h' | h' <;> simp [coef, h, h']

lemma curv_diag (t : Rows v d → ℂ) (i : Rows v d) : curv (bd v d) κ t i i =
    κ (t i) + ∑ x : Ext i, κ (t i + sgnSum (side i x) (coef i x) t) := by
  change ∑ e, κ (form (bd v d e) t) * (bd v d e i * bd v d e i) = _
  rw [sum_facets i (fun e => κ (form (bd v d e) t) * (bd v d e i * bd v d e i))
    (fun e he => by rw [bd_out he]; ring)]
  have h1 : i.val ⊆ (starFacet v d i).val := (star_diag v d i i).mpr rfl
  rw [bd_sq h1, form_star, kap_sign hκ _ i h1, mul_one]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h2 := (up_sub i x i).mpr (Or.inl rfl)
  rw [bd_sq h2, form_up, kap_sign hκ _ i h2, mul_one]
  rfl

lemma curv_entry (t : Rows v d → ℂ) (i j : Rows v d) :
    |curv (bd v d) κ t i j| ≤ ∑ e : Faces V (d+1), |bd v d e i| * |bd v d e j| := by
  change |∑ e, κ (form (bd v d e) t) * (bd v d e i * bd v d e j)| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hκ.pos _)]
  exact mul_le_of_le_one_left (by positivity) (hκ.le_one _)

lemma curv_off (hd : d < Fintype.card V) (t : Rows v d → ℂ) (i : Rows v d) :
    ∑ j ∈ univ.erase i, curv (bd v d) κ t i j ^ 2 ≤ ((Fintype.card V - d : ℕ) : ℝ) * d := by
    have h1 : ∀ j ∈ univ.erase i, curv (bd v d) κ t i j ^ 2 ≤ ∑ e : Faces V (d+1), |bd v d e i| * |bd v d e j| := by
      intro j hj
      have h2 := common i j (mem_erase.mp hj).1
      have h3 := curv_entry hκ t i j
      have h4 := abs_nonneg (curv (bd v d) κ t i j)
      rw [← sq_abs]
      nlinarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    simp only [← mul_sum]
    calc _ ≤ ∑ e : Faces V (d+1), |bd v d e i| * d := by
          refine sum_le_sum fun e _ => ?_
          by_cases h : i.val ⊆ e.val
          · exact mul_le_mul_of_nonneg_left (facet_ridges e i h) (abs_nonneg _)
          · simp [bd_out h]
      _ = ((Fintype.card V - d : ℕ) : ℝ) * d := by
          rw [← sum_mul, sum_facets i (fun e => |bd v d e i|) (fun e he => by simp [bd_out he])]
          have a1 : ∀ e : Faces V (d+1), i.val ⊆ e.val → |bd v d e i| = 1 := fun e h => by
            rcases bd_sign h with h | h <;> simp [h]
          rw [a1 _ ((star_diag v d i i).mpr rfl),
            sum_congr rfl fun x _ => a1 _ ((up_sub i x i).mpr (Or.inl rfl)), ← ext_card i hd]
          simp [add_comm]

omit hκ in
lemma star_inj : Function.Injective (starFacet v d) := by
  intro i j h
  apply (star_diag v d j i).mp
  rw [← h]
  exact (star_diag v d i i).mpr rfl

omit hκ in
lemma star_form (i : Rows v d) (x : Rows v d → ℝ) :
    (∑ j, bd v d (starFacet v d i) j * x j) ^ 2 = x i ^ 2 := by
  have h1 : i.val ⊆ (starFacet v d i).val := (star_diag v d i i).mpr rfl
  have h2 : ∑ j, bd v d (starFacet v d i) j * x j = bd v d (starFacet v d i) i * x i := by
    apply sum_eq_single i
    · intro j _ hj
      rw [bd_out (fun h => hj ((star_diag v d i j).mp h)), zero_mul]
    · simp
  rw [h2, mul_pow]
  rcases bd_sign h1 with h | h <;> simp [h]

lemma curv_low {c : ℝ} (t : Rows v d → ℂ) (ht : ∀ i, c ≤ κ (t i)) (x : Rows v d → ℝ) :
    c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ curv (bd v d) κ t *ᵥ x := by
  rw [curv_quad]
  let a : Faces V (d+1) → ℝ := fun e => κ (form (bd v d e) t) * (∑ j, bd v d e j * x j) ^ 2
  have a0 : ∀ e, 0 ≤ a e := fun e => mul_nonneg (hκ.pos _) (sq_nonneg _)
  have h1 : ∀ i, c * x i ^ 2 ≤ a (starFacet v d i) := by
    intro i
    simp only [a]
    rw [star_form, form_star, kap_sign hκ _ i ((star_diag v d i i).mpr rfl)]
    exact mul_le_mul_of_nonneg_right (ht i) (sq_nonneg _)
  have h2 : ∑ i, a (starFacet v d i) ≤ ∑ e, a e := by
    have h3 := sum_map univ ⟨starFacet v d, star_inj⟩ a
    simp only [Function.Embedding.coeFn_mk] at h3
    rw [← h3]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => a0 e
  rw [mul_sum]
  exact (sum_le_sum fun i _ => h1 i).trans h2

end Dense
