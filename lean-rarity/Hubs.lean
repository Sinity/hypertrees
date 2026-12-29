/- SPDX-License-Identifier: Apache-2.0 -/
import Activate

/-! Activation in dimension `d`: ridges which meet the first `m` vertices become active in the
order of their smallest vertex, the others by times. -/
noncomputable section
namespace Rarity.Rate
open Finset
open scoped Classical
variable {n d : ℕ}

/-- Exchange the vertex `v` for `y`. -/
def ex {V : Type} [DecidableEq V] (e : Finset V) (v y : V) : Finset V := insert y (e.erase v)

lemma ex_card {V : Type} [DecidableEq V] {e : Finset V} {v y : V} (hv : v ∈ e) (hy : y ∉ e) :
    (ex e v y).card = e.card := by
  rw [ex, card_insert_of_notMem fun h => hy (mem_erase.mp h).2, card_erase_add_one hv]

/-- Smallest vertex. -/
def low (e : Finset (Fin n)) : ℕ := if h : e.Nonempty then (e.min' h).val else 0

lemma low_le {e : Finset (Fin n)} {v : Fin n} (hv : v ∈ e) : low e ≤ v.val := by
  rw [low, dite_eq_left ⟨v, hv⟩]; exact min'_le e v hv

lemma low_mem {e : Finset (Fin n)} (h : e.Nonempty) : ∃ v ∈ e, v.val = low e := by
  rw [low, dite_eq_left h]; exact ⟨_, min'_mem e h, rfl⟩

lemma facets_ge (e : Collapse.Ridge (Fin n) d) (S : Finset (Collapse.Ridge (Fin n) d))
    (rk : Finset (Fin n) → ℕ) (Y : Finset (Fin n))
    (hY : ∀ y ∈ Y, y ∉ e.val ∧ ∀ v ∈ e.val, rk (ex e.val v y) < rk e.val) :
    Y.card ≤ ((Collapse.facets (Fin n) d).filter fun f => Collapse.inc e f ∧
      ∀ j ∈ S, Collapse.inc j f → j ≠ e → rk j.val < rk e.val).card := by
  have ce : e.val.card = d := (mem_powersetCard.mp e.2).2
  refine card_le_card_of_injOn (fun y => insert y e.val) ?_ ?_
  · intro y hy
    obtain ⟨h1, h2⟩ := hY y (mem_coe.mp hy)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      subset_insert _ _, ?_⟩)
    · rw [card_insert_of_notMem h1, ce]
    · intro j _ sub ne
      have sub : j.val ⊆ insert y e.val := sub
      have cj : j.val.card = d := (mem_powersetCard.mp j.2).2
      have yj : y ∈ j.val := by
        by_contra hh
        refine ne (Subtype.ext (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [ce, cj])))
        rcases mem_insert.mp (sub hx) with rfl | h
        · exact absurd hx hh
        · exact h
      have se : j.val.erase y ⊆ e.val := fun x hx => by
        obtain ⟨a, b⟩ := mem_erase.mp hx
        exact (mem_insert.mp (sub b)).resolve_left a
      have d0 : 0 < d := by rw [← cj]; exact card_pos.mpr ⟨y, yj⟩
      obtain ⟨v, hv⟩ := card_eq_one.mp (show (e.val \ j.val.erase y).card = 1 by
        rw [card_sdiff_of_subset se, card_erase_of_mem yj, ce, cj]; omega)
      have ve : v ∈ e.val := (mem_sdiff.mp (by rw [hv]; exact mem_singleton_self v)).1
      have : j.val = ex e.val v y := by
        have h3 : e.val.erase v = j.val.erase y := by
          rw [erase_eq, ← hv, Finset.sdiff_sdiff_eq_self se]
        rw [ex, h3, insert_erase yj]
      rw [this]; exact h2 v ve
  · intro y hy z hz h
    have h : insert y e.val = insert z e.val := h
    have : y ∈ insert z e.val := h ▸ mem_insert_self _ _
    exact (mem_insert.mp this).resolve_right (hY y (mem_coe.mp hy)).1

/-- Ridges without the vertex 0. -/
def free (n d : ℕ) : Finset (Collapse.Ridge (Fin n) d) := univ.filter fun e => 1 ≤ low e.val

lemma free_card (hd : 1 ≤ d) (hn : 1 ≤ n) : (free n d).card = slots n d := by
  let z : Fin n := ⟨0, hn⟩
  have h : (free n d).map (Function.Embedding.subtype _) = (univ.erase z).powersetCard d := by
    ext e
    constructor
    · intro h
      obtain ⟨f, hf, rfl⟩ := mem_map.mp h
      have h1 : 1 ≤ low f.val := (mem_filter.mp hf).2
      refine mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨?_, mem_univ _⟩, (mem_powersetCard.mp f.2).2⟩
      rintro rfl
      have := low_le (e := f.val) hx
      simp only [z] at this; omega
    · intro h
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp h
      refine mem_map.mpr ⟨⟨e, mem_powersetCard.mpr ⟨subset_univ _, h2⟩⟩,
        mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      obtain ⟨v, hv, hl⟩ := low_mem (e := e) (card_pos.mp (by omega))
      change 1 ≤ low e
      by_contra h5
      exact (mem_erase.mp (h1 hv)).1 (Fin.ext (by simp only [z]; omega))
  rw [← card_map (Function.Embedding.subtype _), h, card_powersetCard, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, slots]

lemma cardlt {n k : ℕ} (hk : k ≤ n) : (univ.filter fun y : Fin n => y.val < k).card = k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Fin.castLEquiv hk).symm, Fintype.card_fin]

theorem activates {m : ℕ} (hd : 1 ≤ d) (hmn : m ≤ n) (tm : Finset (Fin n) → ℕ)
    (c : Collapse.Ridge (Fin n) d → ℕ)
    (h1 : ∀ e, 1 ≤ low e.val → low e.val < m → c e < low e.val)
    (h2 : ∀ e, m ≤ low e.val → c e < m + (univ.filter fun y : Fin n => (m ≤ y.val ∧ y ∉ e.val) ∧
      ∀ v ∈ e.val, tm (ex e.val v y) < tm e.val).card) :
    Collapse.Park Collapse.inc (free n d) (Collapse.facets (Fin n) d) c := by
  obtain ⟨rk, small, big⟩ : ∃ rk : Finset (Fin n) → ℕ,
      (∀ e, low e < m → rk e = low e) ∧ (∀ e, m ≤ low e → rk e = m + tm e) :=
    ⟨fun e => if low e < m then low e else m + tm e,
      fun e h => ite_eq_left h, fun e h => ite_eq_right (by omega)⟩
  refine (Low.path_of_rank _ c (fun e => rk e.val) _ ?_ _ Subset.rfl).park
  intro e he
  suffices hh : ∃ Y : Finset (Fin n), c e < Y.card ∧ ∀ y ∈ Y, y ∉ e.val ∧
      ∀ v ∈ e.val, rk (ex e.val v y) < rk e.val by
    obtain ⟨Y, h4, h5⟩ := hh
    have h6 := h4.trans_le (facets_ge e (free n d) rk Y h5)
    convert h6
  have le1 : 1 ≤ low e.val := (mem_filter.mp he).2
  have ne : e.val.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp e.2).2]; omega)
  obtain ⟨v0, hv0, hl⟩ := low_mem ne
  have out : ∀ y : Fin n, y.val < low e.val → y ∉ e.val := fun y hy h => by
    have := low_le h; omega
  have lex : ∀ v y, low (ex e.val v y) ≤ y.val := fun v y => low_le (mem_insert_self _ _)
  rcases Nat.lt_or_ge (low e.val) m with hm | hm
  · refine ⟨univ.filter fun y : Fin n => y.val < low e.val, ?_, ?_⟩
    · rw [cardlt (by have := v0.2; omega)]; exact h1 e le1 hm
    intro y hy
    have hy : y.val < low e.val := (mem_filter.mp hy).2
    refine ⟨out y hy, fun v _ => ?_⟩
    have := lex v y
    rw [small e.val hm, small _ (by omega)]; omega
  · have re := big e.val hm
    have dis : Disjoint (univ.filter fun y : Fin n => y.val < m)
        (univ.filter fun y : Fin n => (m ≤ y.val ∧ y ∉ e.val) ∧
          ∀ v ∈ e.val, tm (ex e.val v y) < tm e.val) := by
      rw [disjoint_left]
      intro y a b
      have a := (mem_filter.mp a).2
      have b := (mem_filter.mp b).2.1.1
      omega
    have cu := card_union_of_disjoint dis
    rw [cardlt hmn] at cu
    refine ⟨_, lt_of_lt_of_eq (h2 e hm) cu.symm, ?_⟩
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · have hy : y.val < m := (mem_filter.mp hy).2
      refine ⟨out y (by omega), fun v _ => ?_⟩
      have := lex v y
      rw [re, small _ (by omega)]; omega
    · obtain ⟨⟨hy, hn⟩, c1⟩ := (mem_filter.mp hy).2
      refine ⟨hn, fun v hv => ?_⟩
      have a1 : m ≤ low (ex e.val v y) := by
        obtain ⟨u, hu, hl⟩ := low_mem (e := ex e.val v y) ⟨y, mem_insert_self _ _⟩
        rcases mem_insert.mp hu with rfl | hu
        · omega
        · have := low_le (mem_erase.mp hu).2; omega
      have := c1 v hv
      rw [re, big _ a1]; omega

end Rarity.Rate
