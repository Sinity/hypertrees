/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Host
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Weighted sums over sets of columns with a constraint, and the case of covers. -/
noncomputable section
namespace Covers
open Finset
open scoped Classical

/-- Sum of `θ^|S|` over the `S ⊆ H` with `P S`. -/
def part {E : Type} (θ : ℝ) (H : Finset E) (P : Finset E → Prop) : ℝ :=
  ∑ S ∈ H.powerset, if P S then θ ^ S.card else 0

section part
variable {E : Type} {θ : ℝ} {H H' : Finset E} {P Q : Finset E → Prop}

lemma part_nonneg (hθ : 0 ≤ θ) : 0 ≤ part θ H P :=
  sum_nonneg fun S _ => by split <;> positivity

lemma part_filter : part θ H P = ∑ S ∈ H.powerset.filter P, θ ^ S.card := (sum_filter _ _).symm

lemma part_mono (hθ : 0 ≤ θ) (h : ∀ S ⊆ H, P S → Q S) : part θ H P ≤ part θ H Q := by
  refine sum_le_sum fun S hS => ?_
  have := h S (mem_powerset.mp hS)
  by_cases hp : P S
  · simp [hp, this hp]
  · simp only [hp, ite_false]; split <;> positivity

lemma part_congr (h : ∀ S ⊆ H, (P S ↔ Q S)) : part θ H P = part θ H Q :=
  sum_congr rfl fun S hS => by simp [h S (mem_powerset.mp hS)]

lemma part_monoH (hθ : 0 ≤ θ) (h : H ⊆ H') : part θ H P ≤ part θ H' P :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun S _ _ => by split <;> positivity

lemma part_insert {e : E} (he : e ∉ H) :
    part θ (insert e H) P = part θ H P + θ * part θ H fun S => P (insert e S) := by
  unfold part
  rw [sum_powerset_insert he, mul_sum]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have : e ∉ S := fun h => he (mem_powerset.mp hS h)
  rw [card_insert_of_notMem this]
  split <;> ring

lemma part_or (hθ : 0 ≤ θ) : part θ H (fun S => P S ∨ Q S) ≤ part θ H P + part θ H Q := by
  unfold part
  rw [← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have : 0 ≤ θ ^ S.card := by positivity
  by_cases h1 : P S <;> by_cases h2 : Q S <;> simp [h1, h2, this]

lemma part_split (Q : Finset E → Prop) :
    part θ H P = part θ H (fun S => P S ∧ Q S) + part θ H (fun S => P S ∧ ¬ Q S) := by
  unfold part
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h1 : P S <;> by_cases h2 : Q S <;> simp [h1, h2]

end part

variable {R E : Type} [Fintype R] [Fintype E] {a b : ℕ}

/-- Constraints which give a weight in the sense of the recursion. -/
theorem weight_of {G : Host R E a b} {θ : ℝ} (hθ : 0 ≤ θ) (P : Finset R → Finset E → Prop)
    (mono : ∀ {Y Y' : Finset R} (S), Y ⊆ Y' → P Y S → P Y' S)
    (split : ∀ {Y : Finset R} {S : Finset E} {e : E}, e ∉ S → (∃ y ∈ Y, y ∈ G.rows e) →
      (P Y (insert e S) ↔ P (Y ∪ G.rows e) S)) :
    Weight G θ fun H Y => part θ H (P Y) where
  nonneg _ _ := part_nonneg hθ
  monoH _ h := part_monoH hθ h
  monoY _ _ _ h := part_mono hθ fun S _ => mono S h
  split := by
    intro H Y e he h
    rw [part_insert he, part_congr fun S hS => split (fun h => he (hS h)) h]

variable (G : Host R E a b)

/-- All rows outside `Y` are covered. -/
def Cov (Y : Finset R) (S : Finset E) : Prop := ∀ i ∉ Y, ∃ e ∈ S, i ∈ G.rows e

variable {G} {θ : ℝ}

lemma cov_insert {Y : Finset R} {S : Finset E} {e : E} :
    Cov G Y (insert e S) ↔ Cov G (Y ∪ G.rows e) S := by
  constructor
  · intro h i hi
    rw [mem_union, not_or] at hi
    obtain ⟨f, hf, hr⟩ := h i hi.1
    rcases mem_insert.mp hf with rfl | hf
    · exact absurd hr hi.2
    · exact ⟨f, hf, hr⟩
  · intro h i hi
    by_cases hr : i ∈ G.rows e
    · exact ⟨e, mem_insert_self _ _, hr⟩
    · obtain ⟨f, hf, h1⟩ := h i (by simp [hi, hr])
      exact ⟨f, mem_insert_of_mem hf, h1⟩

lemma cov_mono {Y Y' : Finset R} (S : Finset E) (h : Y ⊆ Y') (hs : Cov G Y S) : Cov G Y' S :=
  fun i hi => hs i fun hh => hi (h hh)

variable (G θ) in
/-- The weight of covers. -/
def covZ (H : Finset E) (Y : Finset R) : ℝ := part θ H (Cov G Y)

lemma cov_weight (hθ : 0 ≤ θ) : Weight G θ (covZ G θ) :=
  weight_of hθ (Cov G) cov_mono fun _ _ => cov_insert

lemma cov_isolate {H : Finset E} {Y : Finset R} {i : R} (hi : i ∉ Y) :
    covZ G θ H (insert i Y) = covZ G θ H Y + covZ G θ (H \ G.star i) (insert i Y) := by
  unfold covZ
  rw [part_split fun S => ∃ e ∈ S, i ∈ G.rows e]
  congr 1
  · refine part_congr fun S _ => ⟨fun ⟨h1, h2⟩ j hj => ?_, fun h => ⟨cov_mono S (subset_insert _ _) h, h i hi⟩⟩
    by_cases hji : j = i
    · exact hji ▸ h2
    · exact h1 j (by simp [hji, hj])
  · rw [part_filter, part_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_left, mem_star, not_exists, not_and]
    tauto

variable {d : ℕ} {G : Host R E (d+1) b}

lemma cov_up (hθ : 0 ≤ θ) {m : ℕ} {l : ℝ} (hl : l < 1) (h : Low G (covZ G θ) (m+1+d) l) :
    Up G (covZ G θ) m ((1 + θ / (1 - l) ^ d) ^ (b - m))⁻¹ := by
  intro H Y g i hi
  have h1 := (cov_weight hθ).isolate_upper hθ hl h g hi
  have h2 := cov_isolate (G := G) (θ := θ) (H := H) hi
  have hp : 0 < (1 + θ / (1 - l) ^ d) ^ (b - m) := by
    have : 0 < (1 - l) ^ d := pow_pos (by linarith) _
    positivity
  rw [← le_div_iff₀ hp, div_eq_inv_mul] at h1
  linarith

lemma cov_low (hθ : 0 ≤ θ) {m : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1)
    (h : Up G (covZ G θ) (m+1+d) u) :
    Low G (covZ G θ) m ((1 + θ / (1 - u) ^ d) ^ b)⁻¹ := by
  intro H Y g i hi
  have h1 := (cov_weight hθ).isolate_lower hθ hu0 hu h g (i := i)
  have h2 := cov_isolate (G := G) (θ := θ) (H := H) hi
  have hp : 0 < (1 + θ / (1 - u) ^ d) ^ b := by
    have : 0 < (1 - u) ^ d := pow_pos (by linarith) _
    positivity
  rw [← div_le_iff₀ hp, div_eq_inv_mul] at h1
  linarith

lemma cov_low_zero (hθ : 0 ≤ θ) (m : ℕ) : Low G (covZ G θ) m 0 := by
  intro H Y _ i _
  rw [sub_zero, one_mul]
  exact (cov_weight hθ).monoY H (subset_insert _ _)

end Covers
