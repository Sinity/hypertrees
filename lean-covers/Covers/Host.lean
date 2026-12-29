/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Regular linear hypergraphs and the deletion recursion for a weight `Z H Y`,
where `H` is the set of available columns and `Y` the set of exempt rows. -/
noncomputable section
namespace Covers
open Finset
open scoped Classical

/-- `D` rows, columns with `a` rows, every row in `b` columns, two columns share at most one row. -/
structure Host (R E : Type) [Fintype R] [Fintype E] (a b : ℕ) where
  rows : E → Finset R
  size : ∀ e, (rows e).card = a
  degree : ∀ i, (univ.filter fun e => i ∈ rows e).card = b
  linear : ∀ e f, e ≠ f → (rows e ∩ rows f).card ≤ 1

variable {R E : Type} [Fintype R] [Fintype E] {a b : ℕ} (G : Host R E a b)

/-- Columns through a row. -/
def Host.star (i : R) : Finset E := univ.filter fun e => i ∈ G.rows e

variable {G}
lemma mem_star {i : R} {e : E} : e ∈ G.star i ↔ i ∈ G.rows e := by simp [Host.star]

lemma star_card (i : R) : (G.star i).card = b := G.degree i

/-- Two different rows lie in at most one common column. -/
lemma pair_card {i j : R} (h : i ≠ j) : (G.star i ∩ G.star j).card ≤ 1 := by
  refine card_le_one.mpr fun e he f hf => ?_
  simp only [mem_inter, mem_star] at he hf
  by_contra hne
  have h2 : ({i, j} : Finset R).card ≤ (G.rows e ∩ G.rows f).card := card_le_card (by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [he, hf])
  rw [card_pair h] at h2
  exact absurd (h2.trans (G.linear e f hne)) (by norm_num)

/-- Number of incidences: `M a = D b`. -/
lemma double_count (G : Host R E a b) : Fintype.card E * a = Fintype.card R * b := by
  have h1 : ∑ e : E, (G.rows e).card = Fintype.card E * a := by simp [G.size]
  have h2 : ∑ i : R, (G.star i).card = Fintype.card R * b := by simp [star_card]
  rw [← h1, ← h2]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ)
    (fun e i => i ∈ G.rows e) |>.symm ▸ (by simp [bipartiteAbove, bipartiteBelow, Host.star])

variable (G) in
/-- All but `m` columns through a row outside `Y` are available and avoid `Y`. -/
def Good (m : ℕ) (H : Finset E) (Y : Finset R) : Prop :=
  ∀ j ∉ Y, ((G.star j).filter fun e => e ∉ H ∨ ∃ y ∈ Y, y ∈ G.rows e).card ≤ m

lemma Good.mono {m m' : ℕ} {H : Finset E} {Y : Finset R} (h : Good G m H Y) (hm : m ≤ m') :
    Good G m' H Y := fun j hj => (h j hj).trans hm

lemma good_univ : Good G 0 univ ∅ := by
  intro j _
  simp

lemma Good.insert {m : ℕ} {H H' : Finset E} {Y : Finset R} {i : R} (h : Good G m H Y)
    (hH : ∀ e ∈ H, e ∉ H' → i ∈ G.rows e) : Good G (m+1) H' (insert i Y) := by
  intro j hj
  have hji : j ≠ i := fun h => hj (h ▸ mem_insert_self _ _)
  have hjY : j ∉ Y := fun h => hj (mem_insert_of_mem h)
  refine (card_le_card (t := ((G.star j).filter fun e => e ∉ H ∨ ∃ y ∈ Y, y ∈ G.rows e) ∪
    (G.star j ∩ G.star i)) ?_).trans ((card_union_le _ _).trans
      (add_le_add (h j hjY) (pair_card hji)))
  intro e he
  simp only [mem_filter, mem_union, mem_inter, mem_star, mem_insert, exists_eq_or_imp] at he ⊢
  obtain ⟨h1, h2⟩ := he
  by_cases hi : i ∈ G.rows e
  · exact Or.inr ⟨h1, hi⟩
  · refine Or.inl ⟨h1, ?_⟩
    rcases h2 with h2 | h2 | h2
    · by_cases h3 : e ∈ H
      · exact absurd (hH e h3 h2) hi
      · exact Or.inl h3
    · exact absurd h2 hi
    · exact Or.inr h2

lemma Good.union {m : ℕ} {H : Finset E} {Y : Finset R} (h : Good G m H Y) (J : Finset R) :
    Good G (m + J.card) H (Y ∪ J) := by
  induction J using Finset.induction_on with
  | empty => simpa using h
  | @insert j J hj ih =>
    rw [card_insert_of_notMem hj, union_insert, ← add_assoc]
    exact ih.insert fun e h1 h2 => absurd h1 h2

/-- Axioms of the recursion. -/
structure Weight (G : Host R E a b) (θ : ℝ) (Z : Finset E → Finset R → ℝ) : Prop where
  nonneg : ∀ H Y, 0 ≤ Z H Y
  monoH : ∀ {H H' : Finset E} (Y), H ⊆ H' → Z H Y ≤ Z H' Y
  monoY : ∀ (H) {Y Y' : Finset R}, Y ⊆ Y' → Z H Y ≤ Z H Y'
  split : ∀ {H : Finset E} {Y : Finset R} {e : E}, e ∉ H → (∃ y ∈ Y, y ∈ G.rows e) →
    Z (insert e H) Y = Z H Y + θ * Z H (Y ∪ G.rows e)

variable {θ : ℝ} {Z : Finset E → Finset R → ℝ}

variable (G Z) in
/-- `q ≥ l` for the conditional probability that `i` violates its constraint. -/
def Low (m : ℕ) (l : ℝ) : Prop :=
  ∀ H Y, Good G m H Y → ∀ i ∉ Y, Z H Y ≤ (1 - l) * Z H (insert i Y)

variable (G Z) in
/-- `q ≤ u`. -/
def Up (m : ℕ) (u : ℝ) : Prop :=
  ∀ H Y, Good G m H Y → ∀ i ∉ Y, (1 - u) * Z H (insert i Y) ≤ Z H Y

lemma Low.anti {m m' : ℕ} {l : ℝ} (h : Low G Z m' l) (hm : m ≤ m') : Low G Z m l :=
  fun H Y g => h H Y (g.mono hm)
lemma Up.anti {m m' : ℕ} {l : ℝ} (h : Up G Z m' l) (hm : m ≤ m') : Up G Z m l :=
  fun H Y g => h H Y (g.mono hm)

lemma Low.many {m k : ℕ} {l : ℝ} (hl : l ≤ 1) (h : Low G Z (m+k) l) {H : Finset E} {Y : Finset R}
    (g : Good G m H Y) (J : Finset R) (hJ : J.card ≤ k + 1) (hd : Disjoint J Y) :
    Z H Y ≤ (1 - l) ^ J.card * Z H (Y ∪ J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [card_insert_of_notMem hj] at hJ
    rw [disjoint_insert_left] at hd
    have h1 := ih (by omega) hd.2
    have h2 := h H (Y ∪ J) ((g.union J).mono (by omega)) j (by simp [hj, hd.1])
    rw [card_insert_of_notMem hj, union_insert, pow_succ, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _))

lemma Up.many {m k : ℕ} {u : ℝ} (hu : u ≤ 1) (h : Up G Z (m+k) u) {H : Finset E} {Y : Finset R}
    (g : Good G m H Y) (J : Finset R) (hJ : J.card ≤ k + 1) (hd : Disjoint J Y) :
    (1 - u) ^ J.card * Z H (Y ∪ J) ≤ Z H Y := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [card_insert_of_notMem hj] at hJ
    rw [disjoint_insert_left] at hd
    have h1 := ih (by omega) hd.2
    have h2 := h H (Y ∪ J) ((g.union J).mono (by omega)) j (by simp [hj, hd.1])
    rw [card_insert_of_notMem hj, union_insert, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)).trans h1

namespace Weight
variable (w : Weight G θ Z)
include w

/-- Deleting columns through an exempt row, upper bound. -/
lemma delete_upper (hθ : 0 ≤ θ) {A : ℝ} (hA : 0 < A) {Y : Finset R} (H : Finset E)
    (L : Finset E) (hL : Disjoint L H) (hY : ∀ e ∈ L, ∃ y ∈ Y, y ∈ G.rows e)
    (h : ∀ L' ⊆ L, ∀ e ∈ L, e ∉ L' → Z (H ∪ L') Y ≤ A * Z (H ∪ L') (Y ∪ G.rows e)) :
    Z H Y * (1 + θ / A) ^ L.card ≤ Z (H ∪ L) Y := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert e L he ih =>
    rw [disjoint_insert_left] at hL
    have h1 := ih hL.2 (fun f hf => hY f (mem_insert_of_mem hf)) fun L' hL' f hf =>
      h L' (hL'.trans (subset_insert _ _)) f (mem_insert_of_mem hf)
    have h2 := h L (subset_insert _ _) e (mem_insert_self _ _) he
    rw [union_insert, w.split (by simp [hL.1, he]) (hY e (mem_insert_self _ _)),
      card_insert_of_notMem he, pow_succ, ← mul_assoc]
    have h3 : 0 ≤ 1 + θ / A := by positivity
    calc _ ≤ Z (H ∪ L) Y * (1 + θ / A) := mul_le_mul_of_nonneg_right h1 h3
      _ = Z (H ∪ L) Y + θ * (Z (H ∪ L) Y / A) := by field_simp
      _ ≤ _ := by
        gcongr
        rw [div_le_iff₀ hA]; linarith

/-- Deleting columns through an exempt row, lower bound. -/
lemma delete_lower (hθ : 0 ≤ θ) {A : ℝ} (hA : 0 < A) {Y : Finset R} (H : Finset E)
    (L : Finset E) (hL : Disjoint L H) (hY : ∀ e ∈ L, ∃ y ∈ Y, y ∈ G.rows e)
    (h : ∀ L' ⊆ L, ∀ e ∈ L, e ∉ L' → A * Z (H ∪ L') (Y ∪ G.rows e) ≤ Z (H ∪ L') Y) :
    Z (H ∪ L) Y ≤ Z H Y * (1 + θ / A) ^ L.card := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert e L he ih =>
    rw [disjoint_insert_left] at hL
    have h1 := ih hL.2 (fun f hf => hY f (mem_insert_of_mem hf)) fun L' hL' f hf =>
      h L' (hL'.trans (subset_insert _ _)) f (mem_insert_of_mem hf)
    have h2 := h L (subset_insert _ _) e (mem_insert_self _ _) he
    rw [union_insert, w.split (by simp [hL.1, he]) (hY e (mem_insert_self _ _)),
      card_insert_of_notMem he, pow_succ, ← mul_assoc]
    have h3 : 0 ≤ 1 + θ / A := by positivity
    calc _ ≤ Z (H ∪ L) Y + θ * (Z (H ∪ L) Y / A) := by
          gcongr
          rw [le_div_iff₀ hA]; linarith
      _ = Z (H ∪ L) Y * (1 + θ / A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 h3

end Weight

variable {d : ℕ} {G : Host R E (d+1) b}

/-- The probability that an exempt row `i` is uncovered, from above. -/
theorem Weight.isolate_upper (w : Weight G θ Z) (hθ : 0 ≤ θ) {m : ℕ} {l : ℝ} (hl : l < 1)
    (h : Low G Z (m+1+d) l) {H : Finset E} {Y : Finset R} (g : Good G m H Y) {i : R} (hi : i ∉ Y) :
    Z (H \ G.star i) (insert i Y) * (1 + θ / (1 - l) ^ d) ^ (b - m) ≤ Z H (insert i Y) := by
  set B := (G.star i).filter fun e => e ∉ H ∨ ∃ y ∈ Y, y ∈ G.rows e with hB
  set L := G.star i \ B with hL
  have hc : b - m ≤ L.card := by
    have h1 : B ⊆ G.star i := filter_subset _ _
    have h2 : B.card ≤ m := g i hi
    rw [hL, card_sdiff_of_subset h1, star_card]; omega
  have hLm : ∀ e ∈ L, i ∈ G.rows e ∧ e ∈ H ∧ ∀ y ∈ Y, y ∉ G.rows e := by
    intro e he
    simp only [hL, hB, mem_sdiff, mem_filter, mem_star, not_and, not_or, not_not, not_exists] at he
    exact ⟨he.1, (he.2 he.1).1, (he.2 he.1).2⟩
  have hLH : L ⊆ H := fun e he => (hLm e he).2.1
  have hA : 0 < (1 - l) ^ d := pow_pos (by linarith) _
  have key := w.delete_upper hθ hA (Y := insert i Y) (H \ L) L disjoint_sdiff
    (fun e he => ⟨i, mem_insert_self _ _, (hLm e he).1⟩) (by
      intro L' hL' e he _
      have g1 : Good G (m+1) (H \ L ∪ L') (insert i Y) := g.insert fun f h1 h2 => by
        simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at h2
        exact (hLm f (h2.1 h1)).1
      have hcard : ((G.rows e).erase i).card = d := by
        rw [card_erase_of_mem (hLm e he).1, G.size]; rfl
      have h1 := h.many hl.le (k := d) g1 ((G.rows e).erase i) (by omega) (by
        rw [disjoint_left]
        intro x hx hx'
        rw [mem_erase] at hx
        rcases mem_insert.mp hx' with h | h
        · exact hx.1 h
        · exact (hLm e he).2.2 x h hx.2)
      rw [hcard] at h1
      refine h1.trans (le_of_eq ?_)
      congr 2
      ext x
      simp only [mem_union, mem_insert, mem_erase]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.2
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hx : x = i
          · exact Or.inl (Or.inl hx)
          · exact Or.inr ⟨hx, h⟩)
  rw [sdiff_union_of_subset hLH] at key
  refine le_trans ?_ key
  refine mul_le_mul (w.monoH _ (sdiff_subset_sdiff le_rfl ?_)) (pow_le_pow_right₀ ?_ hc)
    (by positivity) (w.nonneg _ _)
  · exact sdiff_subset
  · have : 0 ≤ θ / (1 - l) ^ d := by positivity
    linarith

/-- The probability that an exempt row `i` is uncovered, from below. -/
theorem Weight.isolate_lower (w : Weight G θ Z) (hθ : 0 ≤ θ) {m : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < 1) (h : Up G Z (m+1+d) u) {H : Finset E} {Y : Finset R} (g : Good G m H Y) {i : R} :
    Z H (insert i Y) ≤ Z (H \ G.star i) (insert i Y) * (1 + θ / (1 - u) ^ d) ^ b := by
  set L := H ∩ G.star i with hL
  have hA : 0 < (1 - u) ^ d := pow_pos (by linarith) _
  have hLm : ∀ e ∈ L, i ∈ G.rows e := fun e he => mem_star.mp (mem_inter.mp he).2
  have key := w.delete_lower hθ hA (Y := insert i Y) (H \ G.star i) L
    (disjoint_left.mpr fun e he h => (mem_sdiff.mp h).2 (mem_inter.mp he).2)
    (fun e he => ⟨i, mem_insert_self _ _, hLm e he⟩) (by
      intro L' hL' e he _
      have g1 : Good G (m+1) (H \ G.star i ∪ L') (insert i Y) := g.insert fun f h1 h2 => by
        simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at h2
        exact mem_star.mp (h2.1 h1)
      have hcard : (G.rows e \ insert i Y).card ≤ d := by
        have h1 : G.rows e \ insert i Y ⊆ (G.rows e).erase i := by
          intro x hx
          simp only [mem_sdiff, mem_insert, not_or, mem_erase] at hx ⊢
          exact ⟨hx.2.1, hx.1⟩
        have h2 := card_le_card h1
        rw [card_erase_of_mem (hLm e he), G.size] at h2
        exact h2
      have h1 := h.many hu.le (k := d) g1 (G.rows e \ insert i Y) (by omega) sdiff_disjoint
      rw [union_sdiff_self_eq_union] at h1
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (w.nonneg _ _)) h1
      exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard)
  have e1 : H \ G.star i ∪ L = H := by rw [hL]; exact sdiff_union_inter _ _
  rw [e1] at key
  refine key.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ ?_) (w.nonneg _ _))
  · have : 0 ≤ θ / (1 - u) ^ d := by positivity
    linarith
  · rw [← star_card (G := G) i]; exact card_le_card inter_subset_right

end Covers
