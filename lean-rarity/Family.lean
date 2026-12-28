/- SPDX-License-Identifier: Apache-2.0 -/
import Regular

/-! A finite family, fixed in advance, containing all structured approximations. -/
noncomputable section
namespace Rarity
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {p : ℕ}

/-- The cell average determined by the layers and by the number of ones in each cell. -/
def table {N r : ℕ} (h : Fin r → Layer V p) (t : (Fin r → Fin (p+1) → Bool) → Fin (N+1))
    (x : Fin (p+1) → V) : ℝ :=
  ((t (cell h x)).val : ℝ) / (univ.filter (cell h · = cell h x)).card

def family (V : Type) [Fintype V] (p R : ℕ) : Finset ((Fin (p+1) → V) → ℝ) :=
  (range R).biUnion fun r => univ.image
    fun q : (Fin r → Layer V p) × ((Fin r → Fin (p+1) → Bool) →
      Fin (Fintype.card (Fin (p+1) → V) + 1)) => table q.1 q.2

theorem family_card (R : ℕ) : (family V p R).card ≤
    R * (2 ^ ((p+1) * Fintype.card V ^ p * R) *
      (Fintype.card V ^ (p+1) + 1) ^ (2 ^ ((p+1) * R))) := by
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _r ∈ range R, 2 ^ ((p+1) * Fintype.card V ^ p * R) *
      (Fintype.card V ^ (p+1) + 1) ^ (2 ^ ((p+1) * R)) := sum_le_sum fun r hr => ?_
    _ = _ := by simp
  have hr' : r ≤ R := (mem_range.mp hr).le
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_prod]
  have e1 : Fintype.card (Fin r → Layer V p) = 2 ^ ((p+1) * Fintype.card V ^ p * r) := by
    simp only [Layer, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  have e2 : Fintype.card ((Fin r → Fin (p+1) → Bool) → Fin (Fintype.card (Fin (p+1) → V) + 1)) =
      (Fintype.card V ^ (p+1) + 1) ^ (2 ^ ((p+1) * r)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_mul]
  rw [e1, e2]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hr'))
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ hr')))

/-- Weak regularity in the form used for the union bound. -/
theorem structured (hp : 1 ≤ p) (f : (Fin (p+1) → V) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    {R : ℕ} (hR : 0 < R) : ∃ g ∈ family V p R, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
      ∑ x, f x * g x = ∑ x, g x ^ 2 ∧
      ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), f (j.removeNth X) ≤
        (∑ x, g x ^ 2) ^ (((p : ℝ) + 2) / (p + 1)) +
          (p+2) * (Fintype.card V : ℝ) ^ (p+2) / √R := by
  have h0 : ∀ x, 0 ≤ f x := fun x => by rcases hf x with h | h <;> simp [h]
  have h1 : ∀ x, f x ≤ 1 := fun x => by rcases hf x with h | h <;> simp [h]
  obtain ⟨r, hr, h, e, b⟩ := regular hp f h0 h1 hR
  refine ⟨approx h f, ?_, fun x => mean_nonneg _ h0 _, fun x => mean_le_one _ h1 _, e, b⟩
  let t : (Fin r → Fin (p+1) → Bool) → Fin (Fintype.card (Fin (p+1) → V) + 1) := fun k =>
    ⟨((univ.filter (cell h · = k)).filter (f · = 1)).card,
      Nat.lt_succ_of_le (card_le_univ _)⟩
  refine mem_biUnion.mpr ⟨r, mem_range.mpr hr, mem_image.mpr ⟨(h, t), mem_univ _, ?_⟩⟩
  funext x
  simp only [table, approx, mean, t]
  congr 1
  · rw [card_filter]
    push_cast
    refine sum_congr (by ext y; simp) fun y _ => ?_
    rcases hf y with h | h <;> simp [h]
  · congr 2
    ext y; simp

end Rarity
