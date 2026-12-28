/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! Finite incidence peeling. Rows I witness the removal of columns E.
A column can be removed if one of its rows belongs to no other column. -/
noncomputable section
namespace IncidencePeel
open Finset
open scoped Classical
variable {I E : Type} [DecidableEq I] [DecidableEq E]
variable (H : I → E → Prop)

/-- All incident rows still in S must be i. Membership of i is separate. -/
def Only (S : Finset I) (i : I) (e : E) : Prop :=
  H i e ∧ ∀ j ∈ S, H j e → j = i

variable {H} {S : Finset I} {B C : Finset E} {i : I} {e : E}

/-- List-free presentation of a forward sequence of degree-one removals.
The tail has no facet incident to the ridge just removed. -/
inductive Peel (H : I → E → Prop) : Finset I → Finset E → Prop
  | nil : Peel H ∅ ∅
  | cons {S : Finset I} {B : Finset E} {i : I} {e : E} : i ∉ S → H i e → (∀ d ∈ B, ¬ H i d) →
      Peel H S B → Peel H (insert i S) (insert e B)

lemma Peel.size (h : Peel H S B) : S.card = B.card := by
  induction h with
  | nil => rfl
  | cons hi he free _ ih =>
    rw [card_insert_of_notMem hi,card_insert_of_notMem (fun hd => free _ hd he),ih]

lemma Peel.used (h : Peel H S B) (hi : i ∈ S) : ∃ e ∈ B, H i e := by
  induction h with
  | nil => simp at hi
  | cons _ he _ _ ih =>
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨_,mem_insert_self _ _,he⟩
    obtain ⟨e,he',ha⟩ := ih hi
    exact ⟨e,mem_insert_of_mem he',ha⟩

/-- A row of degree one at the indicated column. -/
def Leaf (H : I → E → Prop) (B : Finset E) (i : I) (e : E) :=
  e ∈ B ∧ Only (flip H) B e i

/-- A family with no prescribed pivot set. -/
def Peelable (H : I → E → Prop) (B : Finset E) := ∃ S, Peel H S B

/-- Look at the first deletion that meets the chosen subfamily. -/
theorem Peel.leaf (h : Peel H S B) (sub : C ⊆ B) (hne : C.Nonempty) :
    ∃ i e, Leaf H C i e := by
  induction h with
  | nil => obtain ⟨e,he⟩ := hne; exact (notMem_empty e (sub he)).elim
  | @cons S B i e _ he free _ ih =>
    by_cases hc : e ∈ C
    · refine ⟨i,e,hc,he,fun d hd ha => ?_⟩
      exact (mem_insert.mp (sub hd)).resolve_right (fun hb => free d hb ha)
    exact ih fun d hd => (mem_insert.mp (sub hd)).resolve_left (fun eq => hc (eq ▸ hd))

/-- Peel any available leaf first. The tail cannot have used its pivot. -/
theorem Leaf.prepend (l : Leaf H B i e) (h : Peelable H (B.erase e)) :
    Peelable H B := by
  obtain ⟨S,hs⟩ := h
  have free : ∀ d ∈ B.erase e, ¬ H i d :=
    fun d hd ha => (mem_erase.mp hd).1 (l.2.2 d (mem_erase.mp hd).2 ha)
  have fresh : i ∉ S := by
    intro hi
    obtain ⟨d,hd,ha⟩ := hs.used hi
    exact free d hd ha
  have p := Peel.cons (H := H) fresh l.2.1 free hs
  rw [insert_erase l.1] at p
  exact ⟨_,p⟩

/-- A finite family peels exactly when every nonempty subfamily has a leaf. -/
theorem peelable_iff :
    Peelable H B ↔ ∀ C ⊆ B, C.Nonempty → ∃ i e, Leaf H C i e := by
  constructor
  · rintro ⟨_,p⟩ C sub hn
    exact p.leaf sub hn
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro h
    by_cases hn : B.Nonempty
    · obtain ⟨i,e,l⟩ := h B (Subset.refl _) hn
      exact l.prepend (ih _ (erase_ssubset l.1) fun C sub => h C (sub.trans (erase_subset _ _)))
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,.nil⟩

theorem Peelable.mono (h : Peelable H B) (sub : C ⊆ B) : Peelable H C :=
  peelable_iff.mpr fun D hd => peelable_iff.mp h D (hd.trans sub)

theorem Leaf.erase_iff (l : Leaf H B i e) : Peelable H (B.erase e) ↔ Peelable H B :=
  ⟨l.prepend,fun h => h.mono (erase_subset _ _)⟩

variable {q : E}

/-- The old columns cover every row of q and have no leaf outside those rows. -/
def Blocks (H : I → E → Prop) (C : Finset E) (q : E) : Prop :=
  (∀ i, H i q → ∃ e ∈ C, H i e) ∧ (∀ i e, Leaf H C i e → H i q)

omit [DecidableEq I] in
/-- A joint obstruction is exactly a leafless family after adjoining q. -/
theorem blocks_iff (fresh : q ∉ C) :
    Blocks H C q ↔ ¬ ∃ i e, Leaf H (insert q C) i e := by
  constructor
  · rintro ⟨cover,frozen⟩ ⟨i,e,he,ha,only⟩
    rcases mem_insert.mp he with rfl | hc
    · obtain ⟨d,hd,hid⟩ := cover i ha
      exact fresh ((only d (mem_insert_of_mem hd) hid) ▸ hd)
    · have hq := frozen i e ⟨hc,ha,fun d hd => only d (mem_insert_of_mem hd)⟩
      exact fresh ((only _ (mem_insert_self _ _) hq).symm ▸ hc)
  intro h
  constructor
  · intro i hi
    by_contra hn
    refine h ⟨i,q,mem_insert_self _ _,hi,?_⟩
    intro d hd ha
    exact (mem_insert.mp hd).resolve_right (fun hc => hn ⟨d,hc,ha⟩)
  · rintro i e ⟨he,ha,only⟩
    by_contra hn
    refine h ⟨i,e,mem_insert_of_mem he,ha,?_⟩
    intro d hd had
    rcases mem_insert.mp hd with rfl | hc
    · exact (hn had).elim
    exact only d hc had

/-- Exact rejection test for a new column in a peelable family. -/
theorem refused_iff (old : Peelable H B) (fresh : q ∉ B) :
    ¬ Peelable H (insert q B) ↔ ∃ C ⊆ B, Blocks H C q := by
  constructor
  · intro refused
    rw [peelable_iff] at refused
    by_contra none
    apply refused
    intro D sub hn
    by_cases hq : q ∈ D
    · have small : D.erase q ⊆ B := by
        intro e he
        exact (mem_insert.mp (sub (mem_erase.mp he).2)).resolve_left (mem_erase.mp he).1
      by_contra h
      apply none
      refine ⟨D.erase q,small,(blocks_iff (notMem_erase _ _)).mpr ?_⟩
      rwa [insert_erase hq]
    · refine peelable_iff.mp old D ?_ hn
      intro e he
      exact (mem_insert.mp (sub he)).resolve_left (fun eq => hq (eq ▸ he))
  rintro ⟨C,sub,h⟩ ok
  exact (blocks_iff (fun hc => fresh (sub hc))).mp h
    (peelable_iff.mp ok (insert q C) (insert_subset_insert q sub) (insert_nonempty _ _))

/-- Once refused, a proposal stays refused as the accepted family grows. -/
theorem refused_mono (sub : B ⊆ C) (h : ¬ Peelable H (insert q B)) :
    ¬ Peelable H (insert q C) :=
  fun ok => h (ok.mono (insert_subset_insert q sub))

/-- Before testing q one may delete an old column on any unfrozen leaf. -/
theorem frozen_step {i : I} {e : E} (fresh : q ∉ B) (l : Leaf H B i e) (out : ¬ H i q) :
    Peelable H (insert q (B.erase e)) ↔ Peelable H (insert q B) := by
  have ne : q ≠ e := fun eq => fresh (eq.symm ▸ l.1)
  have leaf : Leaf H (insert q B) i e := by
    refine ⟨mem_insert_of_mem l.1,l.2.1,?_⟩
    intro d hd ha
    rcases mem_insert.mp hd with rfl | hb
    · exact (out ha).elim
    exact l.2.2 d hb ha
  rw [← erase_insert_of_ne ne]
  exact leaf.erase_iff

end IncidencePeel
