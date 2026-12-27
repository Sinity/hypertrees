/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Finset.Powerset

/-! Bases among finitely many labelled columns of a vector space.
Counts always refer to labels, so equal columns are allowed. -/
noncomputable section
namespace LabelledColumns
open Finset Submodule Module
open scoped Classical

variable (K : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M]
  {E : Type*} (c : E → M)

abbrev colSpan (S : Finset E) := span K (c '' (S : Set E))
abbrev rankOn (S : Finset E) := finrank K (colSpan K c S)
abbrev totalRank := finrank K (span K (Set.range c))

theorem span_labels (S : Finset E) :
    span K (Set.range fun e : S => c e.val) = colSpan K c S := by
  exact congrArg (span K) (Set.range_domRestrict c (S : Set E))

theorem rank_le_card (S : Finset E) : rankOn K c S ≤ S.card := by
  have h := finrank_span_finset_le_card (R := K) (S.image c)
  rw [coe_image] at h
  exact h.trans card_image_le

theorem rank_eq_card {S : Finset E} (hi : LinearIndepOn K c (S : Set E)) :
    rankOn K c S = S.card := by
  rw [rankOn, ← span_labels, finrank_span_eq_card
    (show LinearIndependent K (fun e : S => c e.val) from hi), Fintype.card_coe]

theorem span_le_total (S : Finset E) : colSpan K c S ≤ span K (Set.range c) :=
  span_mono (Set.image_subset_range _ _)

variable [Fintype E]

theorem rank_le_total (S : Finset E) : rankOn K c S ≤ totalRank K c := by
  let : Module.Finite K (span K (Set.range c)) :=
    Module.Finite.span_of_finite K (Set.finite_range c)
  exact Submodule.finrank_mono (span_le_total K c S)

theorem spans_iff {S : Finset E} (hi : LinearIndepOn K c (S : Set E)) :
    colSpan K c S = span K (Set.range c) ↔ S.card = totalRank K c := by
  let : Module.Finite K (span K (Set.range c)) :=
    Module.Finite.span_of_finite K (Set.finite_range c)
  rw [← rank_eq_card K c hi]
  exact ⟨fun h => congrArg (fun U : Submodule K M => finrank K U) h,
    Submodule.eq_of_le_of_finrank_eq (span_le_total K c S)⟩

def outside (S : Finset E) : Finset E :=
  univ.filter fun e => c e ∉ span K (c '' (S : Set E))

/-- Use s = totalRank K c for full bases. Other sizes enumerate independent sets. -/
def bases (s : ℕ) : Finset (Finset E) :=
  univ.filter fun B => B.card = s ∧ LinearIndepOn K c (B : Set E)

def over (s : ℕ) (S : Finset E) : Finset (Finset E) :=
  (bases K c s).filter fun B => S ⊆ B

theorem mem_over {S B : Finset E} {s : ℕ} :
    B ∈ over K c s S ↔ B.card = s ∧ LinearIndepOn K c (B : Set E) ∧ S ⊆ B := by
  simp only [over, bases, mem_filter, mem_univ, true_and, and_assoc]

theorem spans {s : ℕ} (rank : totalRank K c = s)
    {B : Finset E} (hb : B ∈ bases K c s) :
    colSpan K c B = span K (Set.range c) := by
  obtain ⟨hc, hi⟩ := (mem_filter.mp hb).2
  exact (spans_iff K c hi).mpr (hc.trans rank.symm)

theorem fresh {S : Finset E} {e : E} (he : e ∈ outside K c S) : e ∉ S :=
  fun hm => (mem_filter.mp he).2 (subset_span ⟨e, hm, rfl⟩)

theorem augment {S : Finset E} {e : E} (hi : LinearIndepOn K c (S : Set E))
    (he : e ∈ outside K c S) : LinearIndepOn K c (↑(insert e S : Finset E) : Set E) := by
  rw [coe_insert, linearIndepOn_insert (show e ∉ (S : Set E) from fresh K c he)]
  exact ⟨hi, (mem_filter.mp he).2⟩

/-- The selected columns and the outside part of any spanning set still span.
Use the rank of S here, even when S has repeated or zero columns. -/
theorem rank_add_outside (S T : Finset E)
    (ht : colSpan K c T = span K (Set.range c)) :
    totalRank K c ≤ rankOn K c S + ((outside K c S).filter fun e => e ∈ T).card := by
  let D := (outside K c S).filter fun e => e ∈ T
  let : Module.Finite K (colSpan K c S) :=
    Module.Finite.span_of_finite K (S.finite_toSet.image c)
  let : Module.Finite K (colSpan K c D) :=
    Module.Finite.span_of_finite K (D.finite_toSet.image c)
  have h : span K (Set.range c) ≤ colSpan K c S ⊔ colSpan K c D := by
    rw [← ht]
    unfold colSpan
    rw [← span_union, ← Set.image_union]
    apply span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    by_cases hmem : c e ∈ span K (c '' (S : Set E))
    · exact span_mono (Set.image_mono Set.subset_union_left) hmem
    · exact subset_span ⟨e, Or.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hmem⟩, he⟩), rfl⟩
  exact (Submodule.finrank_mono h).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left (rank_le_card K c D) _))

theorem outside_card (S T : Finset E) {w : ℕ}
    (rank : totalRank K c = S.card + w)
    (ht : colSpan K c T = span K (Set.range c)) :
    w ≤ ((outside K c S).filter fun e => e ∈ T).card := by
  have h := rank_add_outside K c S T ht
  rw [rank] at h
  exact Nat.le_of_add_le_add_left (h.trans (Nat.add_le_add_right (rank_le_card K c S) _))

/-- Complete using only new labels from a prescribed spanning set T.
The seed need not lie in T. No stars, counting weights or incidence bounds. -/
theorem extend {S T : Finset E} (hi : LinearIndepOn K c (S : Set E))
    (ht : colSpan K c T = span K (Set.range c)) :
    ∃ B ∈ over K c (totalRank K c) S, ∀ e ∈ B, e ∉ S → e ∈ T := by
  have le := rank_le_total K c S
  rw [rank_eq_card K c hi] at le
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction w generalizing S with
  | zero =>
    exact ⟨S, (mem_over K c).mpr ⟨by simpa using hw.symm, hi, Subset.rfl⟩,
      fun _ h hn => False.elim (hn h)⟩
  | succ w ih =>
    obtain ⟨e, he⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos w)
      (outside_card K c S T hw ht))
    obtain ⟨hx, hT⟩ := mem_filter.mp he
    have hn := fresh K c hx
    obtain ⟨B,hB,hnew⟩ := ih (augment K c hi hx)
      (by rw [card_insert_of_notMem hn, hw]; omega)
    obtain ⟨hc, hbi, hs⟩ := (mem_over K c).mp hB
    refine ⟨B, (mem_over K c).mpr ⟨hc, hbi, (insert_subset_iff.mp hs).2⟩, ?_⟩
    intro x hxb hxs
    by_cases h : x = e
    · exact h.symm ▸ hT
    · exact hnew x hxb (by simp [h, hxs])

end LabelledColumns
end
