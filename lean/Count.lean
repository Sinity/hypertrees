/- SPDX-License-Identifier: Apache-2.0 -/
import Boundary
import Extension
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-! Extension counts for hypertrees, and for columns with a transitive group. -/
noncomputable section
open Finset
open scoped Classical

namespace Simplicial
open HallCount SignedSimplex LabelledColumns
variable {V : Type} [Fintype V] [LinearOrder V] (K : Type) [Field K]

/-- Acyclic complexes with a full skeleton are the bases of the signed boundary. -/
theorem bases_eq_trees (v : V) (d : ℕ) :
    bases K (column (V := V) K d) ((Fintype.card V - 1).choose d) = trees K V d := by
  ext S
  simp only [bases, trees, mem_filter, mem_univ, true_and, tree_iff K v d]
  exact and_comm

/-- A family of independent sets, each `w` short of a hypertree. -/
theorem extension (v : V) (d : ℕ) {r w : ℕ}
    (size : r + w = (Fintype.card V - 1).choose d)
    (F : Finset (Finset (Faces V (d+1))))
    (hf : ∀ S ∈ F, S.card = r ∧ LinearIndepOn K (column K d) (S : Set (Faces V (d+1)))) :
    F.card * Fintype.card V ^ w ≤
      (trees K V d).card *
        ((Fintype.card V - 1).choose d).choose w * (d+1) ^ w := by
  rw [← bases_eq_trees K v d]
  refine ExtensionCount.selected K (column K d) (fun u : V => SignedSimplex.star u d)
    (fun u => star_image K u d) ?_ (SignedSimplex.rank K v d) size F hf
  intro e
  refine le_trans (b := e.val.card) (card_le_card ?_) (mem_powersetCard.mp e.property).2.le
  intro u hu
  simpa only [mem_filter, mem_univ, true_and, SignedSimplex.star] using hu

end Simplicial

namespace Transitive
open LabelledColumns
open scoped Pointwise
variable (K : Type*) [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {E G : Type*} [Fintype E] [Group G] [Fintype G] [MulAction G E]
  [MulAction.IsPretransitive G E] (c : E → W)

/-- If a finite group acts transitively on the labels and maps bases to
spanning sets, every independent set of `s - w` columns lies in at least
`(M / s) ^ w` of the bases, where `M` is the number of columns. -/
theorem extension {s : ℕ} (rank : totalRank K c = s)
    (move : ∀ (g : G) (B : Finset E), B ∈ bases K c s →
      colSpan K c (g • B) = Submodule.span K (Set.range c))
    (w : ℕ) (S : Finset E) (size : S.card + w = s)
    (hi : LinearIndepOn K c (S : Set E)) :
    Fintype.card E ^ w ≤ (over K c s S).card * s ^ w := by
  obtain ⟨B, hB, -⟩ := extend K c (S := S) (T := univ) hi (by simp [colSpan])
  rw [rank] at hB
  obtain ⟨hc, hbi, -⟩ := (mem_over K c).mp hB
  have hb : B ∈ bases K c s := mem_filter.mpr ⟨mem_univ _, hc, hbi⟩
  rcases isEmpty_or_nonempty E with he | ⟨⟨x⟩⟩
  · have hs : s = 0 := by rw [← hc, card_eq_zero]; exact eq_empty_of_isEmpty B
    obtain rfl : w = 0 := by omega
    simpa using ExtensionCount.complete K c (fun _ : Unit => B)
      (fun _ => spans K c rank hb) (a := 1) (fun e => (IsEmpty.false e).elim) rank 0 S size hi
  let m := Fintype.card (MulAction.stabilizer G x)
  have hm : 0 < m := Fintype.card_pos
  have hG : Fintype.card G = Fintype.card E * m := by
    rw [← MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x]
    congr 1
    exact Fintype.card_congr
      (Equiv.subtypeUnivEquiv fun e => MulAction.exists_smul_eq G x e)
  have fiber : ∀ e y : E, (univ.filter fun g : G => g • y = e).card = m := by
    intro e y
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x y
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G x e
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun g => ⟨k⁻¹ * g.val * h, ?_⟩
        invFun := fun g => ⟨k * g.val * h⁻¹, ?_⟩
        left_inv := fun g => Subtype.ext (by group)
        right_inv := fun g => Subtype.ext (by group) }
    · rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, g.2, inv_smul_smul]
    · rw [mul_smul, mul_smul, inv_smul_smul, g.2]
  have deg : ∀ e, (univ.filter fun g : G => e ∈ g • B).card ≤ s * m := by
    intro e
    have : (univ.filter fun g : G => e ∈ g • B) ⊆
        B.biUnion fun y => univ.filter fun g : G => g • y = e := by
      intro g hg
      obtain ⟨y, hy, h⟩ := mem_smul_finset.mp (mem_filter.mp hg).2
      exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    simp [fiber, hc]
  have h := ExtensionCount.complete K c (fun g : G => g • B)
    (fun g => move g B hb) deg rank w S size hi
  rw [hG, mul_pow, mul_pow, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos hm w)

end Transitive
end
