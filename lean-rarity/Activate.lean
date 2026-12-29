/- SPDX-License-Identifier: Apache-2.0 -/
import Final

/-! Lower bound for the number of collapsible hypertrees by activation codes, and a
criterion for codes: every ridge has a rank, and more than `c i` facets whose other ridges
are roots or have smaller rank. -/
noncomputable section
namespace Rarity.Low
open Finset SignedSimplex HallCount
open scoped Classical

lemma path_of_rank {I E : Type} [DecidableEq I] [DecidableEq E] {H : I → E → Prop}
    (F : Finset E) (c rk : I → ℕ) (S : Finset I)
    (h : ∀ i ∈ S, c i < (F.filter fun e => H i e ∧ ∀ j ∈ S, H j e → j ≠ i → rk j < rk i).card) :
    ∀ T ⊆ S, Collapse.Path H F c T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact .done
    · obtain ⟨i, hi, hm⟩ := T.exists_min_image rk hn
      refine .step hi ((h i (hT hi)).trans_le (card_le_card ?_))
        (ih _ (erase_ssubset hi) ((erase_subset _ _).trans hT))
      intro e he
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h1, h2, fun j hj hje =>
        by_contra fun hne => (hm j hj).not_gt (h3 j (hT hj) hje hne)⟩

lemma peel_independent {I E : Type} [DecidableEq I] [DecidableEq E] {H : I → E → Prop}
    {S : Finset I} {B : Finset E} (h : Collapse.Peel H S B) (c : E → I → ℚ)
    (hc : ∀ e ∈ B, ∀ i, c e i ≠ 0 ↔ H i e) (g : E → ℚ)
    (h0 : ∀ i, ∑ e ∈ B, g e * c e i = 0) : ∀ e ∈ B, g e = 0 := by
  induction h with
  | nil => simp
  | @cons S B i e _ he free _ ih =>
    have hn : e ∉ B := fun hd => free _ hd he
    have ge : g e = 0 := by
      have h1 := h0 i
      rw [sum_insert hn, sum_eq_zero fun f hf => ?_, add_zero] at h1
      · exact (mul_eq_zero.mp h1).resolve_right ((hc e (mem_insert_self _ _) i).mpr he)
      · have : c f i = 0 := by
          by_contra hh
          exact free f hf ((hc f (mem_insert_of_mem hf) i).mp hh)
        rw [this, mul_zero]
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact ge
    · refine ih (fun f hf => hc f (mem_insert_of_mem hf)) (fun j => ?_) f hf
      have h1 := h0 j
      rwa [sum_insert hn, ge, zero_mul, zero_add] at h1

lemma peel_collapses {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {S : Finset (Collapse.Ridge V d)}
    {B : Finset (Finset V)} (h : Collapse.Peel (Collapse.inc (V := V) (d := d)) S B) :
    Collapses d B := by
  induction h with
  | nil => exact .empty
  | @cons S B i e _ he free _ ih =>
    have hn : e ∉ B := fun hd => free _ hd he
    refine .step (mem_insert_self e B) (r := i.val) he (mem_powersetCard.mp i.2).2 ?_
      (by rwa [erase_insert hn])
    intro f hf hr
    rcases mem_insert.mp hf with rfl | hf
    · rfl
    · exact absurd hr (free f hf)

/-- Every support of the right size comes from a collapsible hypertree. -/
theorem le_collapsible {n d : ℕ} (hn : 1 ≤ n) : collapseCount n d ≤ (collapsibleTrees n d).card := by
  have v : Fin n := ⟨0, hn⟩
  unfold collapseCount
  refine card_le_card_of_injOn (fun B => univ.filter fun e : Faces (Fin n) (d+1) => e.val ∈ B) ?_ ?_
  · intro B hB
    obtain ⟨sub, hc, S, hp⟩ := mem_filter.mp (mem_coe.mp hB)
    have sub := mem_powerset.mp sub
    have back : (univ.filter fun e : Faces (Fin n) (d+1) => e.val ∈ B).map
        (Function.Embedding.subtype _) = B := by
      ext e
      constructor
      · intro h
        obtain ⟨f, hf, rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hf).2
      · intro h
        exact mem_map.mpr ⟨⟨e, sub h⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (tree_iff ℚ v d _).mpr ⟨?_, ?_⟩⟩, ?_⟩)
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      set T := univ.filter fun e : Faces (Fin n) (d+1) => e.val ∈ B with hT
      let g' : Finset (Fin n) → ℚ := fun e =>
        if h : e ∈ (univ : Finset (Fin n)).powersetCard (d+1) then
          (if h2 : (⟨e, h⟩ : Faces (Fin n) (d+1)) ∈ T then g ⟨⟨e, h⟩, h2⟩ else 0) else 0
      let c : Finset (Fin n) → Collapse.Ridge (Fin n) d → ℚ := fun e i =>
        if h : e ∈ (univ : Finset (Fin n)).powersetCard (d+1) then column ℚ d ⟨e, h⟩ i else 0
      have gv : ∀ e : T, g' e.val.val = g e := by
        intro e
        simp only [g']
        rw [dif_pos e.val.2, dif_pos e.2]
      have cv : ∀ (e : Faces (Fin n) (d+1)) i, c e.val i = column ℚ d e i := by
        intro e i
        simp only [c]
        rw [dif_pos e.2]
      have key := peel_independent hp c (fun e he i => by
          rw [cv ⟨e, sub he⟩ i]
          exact support ℚ d ⟨e, sub he⟩ i) g' (fun i => by
          have h1 := congrFun hg i
          rw [Finset.sum_apply] at h1
          rw [← back, sum_map, ← sum_coe_sort]
          refine Eq.trans (sum_congr rfl fun e _ => ?_) h1
          change g' e.val.val * c e.val.val i = g e * column ℚ d e.val i
          rw [gv, cv])
      intro e
      rw [← gv e]
      exact key e.val.val (mem_filter.mp e.2).2
    · rw [← card_map (Function.Embedding.subtype _), back, hc, Fintype.card_fin, slots]
    · rw [back]; exact peel_collapses hp
  · intro B hB C hC h
    have sB := mem_powerset.mp (mem_filter.mp (mem_coe.mp hB)).1
    have sC := mem_powerset.mp (mem_filter.mp (mem_coe.mp hC)).1
    ext e
    constructor
    · intro he
      have : (⟨e, sB he⟩ : Faces (Fin n) (d+1)) ∈
        univ.filter fun e : Faces (Fin n) (d+1) => e.val ∈ B := mem_filter.mpr ⟨mem_univ _, he⟩
      dsimp only at h
      rw [h] at this
      exact (mem_filter.mp this).2
    · intro he
      have : (⟨e, sC he⟩ : Faces (Fin n) (d+1)) ∈
        univ.filter fun e : Faces (Fin n) (d+1) => e.val ∈ C := mem_filter.mpr ⟨mem_univ _, he⟩
      dsimp only at h
      rw [← h] at this
      exact (mem_filter.mp this).2

/-- Codes on a set of `slots n d` ridges give collapsible hypertrees. -/
theorem codes_le {n d : ℕ} (hd : d < n) (S : Finset (Collapse.Ridge (Fin n) d))
    (hS : S.card = slots n d) :
    (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card ≤
      (collapsibleTrees n d).card := by
  have deg := Collapse.simplex_degree (V := Fin n) d
  rw [Fintype.card_fin] at deg
  refine (Collapse.lower (Nat.sub_pos_of_lt hd) deg S).trans ?_
  rw [hS]
  exact le_collapsible (by omega)

end Rarity.Low
