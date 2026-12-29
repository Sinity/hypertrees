/- SPDX-License-Identifier: Apache-2.0 -/
import Activate

/-! Edges on `Fin n`: the first `m` vertices are hubs, whose edges become active in the order
of the smaller end. The other edges become active by levels. -/
noncomputable section
namespace Rarity.Low
open Finset
open scoped Classical

abbrev Edge (n : ℕ) := Collapse.Ridge (Fin n) 2

/-- Edges by ends and ends by edges. -/
structure Pairs (n : ℕ) where
  ed : Fin n → Fin n → Edge n
  lo : Edge n → Fin n
  hi : Edge n → Fin n
  hed : ∀ i j, i ≠ j → (ed i j).val = {i, j}
  lt : ∀ e, lo e < hi e
  val : ∀ e, e.val = {lo e, hi e}

lemma pairs_exist {n : ℕ} (hn : 2 ≤ n) : Nonempty (Pairs n) := by
  have two : ∀ i j : Fin n, i ≠ j → ({i, j} : Finset (Fin n)) ∈ (univ : Finset (Fin n)).powersetCard 2 :=
    fun i j h => mem_powersetCard.mpr ⟨subset_univ _, card_pair h⟩
  have ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have ends : ∀ e : Edge n, ∃ p : Fin n × Fin n, p.1 < p.2 ∧ e.val = {p.1, p.2} := by
    intro e
    obtain ⟨a, b, h, he⟩ := card_eq_two.mp (mem_powersetCard.mp e.2).2
    rcases lt_or_gt_of_ne h with h1 | h1
    · exact ⟨(a, b), h1, he⟩
    · exact ⟨(b, a), h1, by rw [he, pair_comm]⟩
  choose f hf using ends
  exact ⟨{
    ed := fun i j => if h : i ≠ j then ⟨{i, j}, two i j h⟩ else ⟨_, two _ _ ne⟩
    lo := fun e => (f e).1
    hi := fun e => (f e).2
    hed := fun i j h => by rw [dif_pos h]
    lt := fun e => (hf e).1
    val := fun e => (hf e).2 }⟩

variable {n : ℕ} (p : Pairs n)

/-- Edges which avoid the vertex 0. -/
def Pairs.free : Finset (Edge n) := univ.filter fun e => 1 ≤ (p.lo e).val

lemma Pairs.free_card (hn : 1 ≤ n) : p.free.card = slots n 2 := by
  let z : Fin n := ⟨0, hn⟩
  have h : p.free.map (Function.Embedding.subtype _) = (univ.erase z).powersetCard 2 := by
    ext e
    constructor
    · intro h
      obtain ⟨f, hf, rfl⟩ := mem_map.mp h
      have h1 : 1 ≤ (p.lo f).val := (mem_filter.mp hf).2
      have h2 : (p.lo f).val < (p.hi f).val := p.lt f
      refine mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨?_, mem_univ _⟩, (mem_powersetCard.mp f.2).2⟩
      rintro rfl
      change z ∈ f.val at hx
      rw [p.val f] at hx
      rcases mem_insert.mp hx with h3 | h3
      · rw [← h3] at h1; simp [z] at h1
      · rw [← mem_singleton.mp h3] at h2; simp [z] at h2
    · intro h
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp h
      let f : Edge n := ⟨e, mem_powersetCard.mpr ⟨subset_univ _, h2⟩⟩
      refine mem_map.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      have h3 : p.lo f ∈ e := by
        have : p.lo f ∈ f.val := by rw [p.val f]; exact mem_insert_self _ _
        exact this
      have h4 := (mem_erase.mp (h1 h3)).1
      by_contra h5
      exact h4 (Fin.ext (by simp only [z]; omega))
  rw [← card_map (Function.Embedding.subtype _), h, card_powersetCard, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, slots]

variable {p}

lemma Pairs.lo_ed {i j : Fin n} (h : i ≠ j) : p.lo (p.ed i j) = i ∨ p.lo (p.ed i j) = j := by
  have : p.lo (p.ed i j) ∈ (p.ed i j).val := by rw [p.val]; exact mem_insert_self _ _
  rw [p.hed i j h] at this
  simpa using this

lemma Pairs.lo_le {i j : Fin n} (h : i ≠ j) : p.lo (p.ed i j) ≤ j := by
  have : j ∈ (p.ed i j).val := by rw [p.hed i j h]; simp
  rw [p.val] at this
  rcases mem_insert.mp this with h1 | h1
  · exact h1.ge
  · exact (p.lt _).le.trans (mem_singleton.mp h1).ge

/-- Third vertices whose two edges have smaller rank give facets. -/
lemma facets_ge (e : Edge n) (S : Finset (Edge n)) (rk : Edge n → ℕ) (Y : Finset (Fin n))
    (hY : ∀ y ∈ Y, p.lo e ≠ y ∧ p.hi e ≠ y ∧
      (p.ed (p.lo e) y ∈ S → rk (p.ed (p.lo e) y) < rk e) ∧
      (p.ed (p.hi e) y ∈ S → rk (p.ed (p.hi e) y) < rk e)) :
    Y.card ≤ ((Collapse.facets (Fin n) 2).filter fun f => Collapse.inc e f ∧
      ∀ j ∈ S, Collapse.inc j f → j ≠ e → rk j < rk e).card := by
  have out : ∀ y ∈ Y, y ∉ e.val := by
    intro y hy h
    rw [p.val] at h
    obtain ⟨h1, h2, -⟩ := hY y hy
    rcases mem_insert.mp h with h | h
    · exact h1 h.symm
    · exact h2 (mem_singleton.mp h).symm
  have ce : e.val.card = 2 := (mem_powersetCard.mp e.2).2
  refine card_le_card_of_injOn (fun y => insert y e.val) ?_ ?_
  · intro y hy
    have hy := mem_coe.mp hy
    obtain ⟨h1, h2, h3, h4⟩ := hY y hy
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      subset_insert _ _, ?_⟩)
    · rw [card_insert_of_notMem (out y hy), ce]
    · intro j hj sub ne
      have sub : j.val ⊆ insert y e.val := sub
      have cj : j.val.card = 2 := (mem_powersetCard.mp j.2).2
      have yj : y ∈ j.val := by
        by_contra hh
        refine ne (Subtype.ext (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [ce, cj])))
        rcases mem_insert.mp (sub hx) with rfl | h
        · exact absurd hx hh
        · exact h
      obtain ⟨x, hx⟩ := card_eq_one.mp (show (j.val.erase y).card = 1 by
        rw [card_erase_of_mem yj, cj])
      have hx1 : x ∈ j.val.erase y := by rw [hx]; exact mem_singleton_self x
      obtain ⟨xy, xj⟩ := mem_erase.mp hx1
      have jv : j.val = {x, y} := by rw [← insert_erase yj, hx, pair_comm]
      have xe : x ∈ e.val := (mem_insert.mp (sub xj)).resolve_left xy
      rw [p.val] at xe
      rcases mem_insert.mp xe with h | h
      · have : j = p.ed (p.lo e) y := Subtype.ext (by rw [p.hed _ _ h1, jv, h])
        rw [this]; exact h3 (this ▸ hj)
      · have : j = p.ed (p.hi e) y := Subtype.ext (by rw [p.hed _ _ h2, jv, mem_singleton.mp h])
        rw [this]; exact h4 (this ▸ hj)
  · intro y hy z hz h
    have h : insert y e.val = insert z e.val := h
    have : y ∈ insert z e.val := h ▸ mem_insert_self _ _
    exact (mem_insert.mp this).resolve_right (out y (mem_coe.mp hy))

lemma cardlt {n k : ℕ} (hk : k ≤ n) : (univ.filter fun y : Fin n => y.val < k).card = k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Fin.castLEquiv hk).symm, Fintype.card_fin]

/-- Hub edges below their smaller end and level edges with enough active triangles activate. -/
theorem activates {m N : ℕ} (hmn : m ≤ n) (T : Edge n → ℕ → ℕ) (c : Edge n → ℕ)
    (h1 : ∀ e, 1 ≤ (p.lo e).val → (p.lo e).val < m → c e < (p.lo e).val)
    (T0 : ∀ e, T e 0 = 0) (h2 : ∀ e, m ≤ (p.lo e).val → c e < T e N)
    (h3 : ∀ e, m ≤ (p.lo e).val → ∀ r < N, T e (r+1) ≤ m +
      (univ.filter fun y : Fin n => (m ≤ y.val ∧ p.lo e ≠ y ∧ p.hi e ≠ y) ∧
        c (p.ed (p.lo e) y) < T (p.ed (p.lo e) y) r ∧
        c (p.ed (p.hi e) y) < T (p.ed (p.hi e) y) r).card) :
    Collapse.Park Collapse.inc p.free (Collapse.facets (Fin n) 2) c := by
  obtain ⟨rk, small, big⟩ : ∃ rk : Edge n → ℕ,
      (∀ e : Edge n, (p.lo e).val < m → rk e = (p.lo e).val) ∧
      (∀ e : Edge n, m ≤ (p.lo e).val → rk e = m + sInf {r | c e < T e r}) :=
    ⟨fun e => if (p.lo e).val < m then (p.lo e).val else m + sInf {r | c e < T e r},
      fun e h => ite_eq_left h, fun e h => ite_eq_right (by omega)⟩
  refine (path_of_rank _ c rk _ ?_ _ Subset.rfl).park
  intro e he
  suffices hh : ∃ Y : Finset (Fin n), c e < Y.card ∧ ∀ y ∈ Y, p.lo e ≠ y ∧ p.hi e ≠ y ∧
      (p.ed (p.lo e) y ∈ p.free → rk (p.ed (p.lo e) y) < rk e) ∧
      (p.ed (p.hi e) y ∈ p.free → rk (p.ed (p.hi e) y) < rk e) by
    obtain ⟨Y, h4, h5⟩ := hh
    have h6 := h4.trans_le (facets_ge e p.free rk Y h5)
    convert h6
  have le1 : 1 ≤ (p.lo e).val := (mem_filter.mp he).2
  have lh : (p.lo e).val < (p.hi e).val := p.lt e
  rcases Nat.lt_or_ge (p.lo e).val m with hm | hm
  · refine ⟨univ.filter fun y : Fin n => y.val < (p.lo e).val, ?_, ?_⟩
    · rw [cardlt (p.lo e).2.le]; exact h1 e le1 hm
    intro y hy
    have hy : y.val < (p.lo e).val := (mem_filter.mp hy).2
    have n1 : p.lo e ≠ y := fun h => by rw [h] at hy; omega
    have n2 : p.hi e ≠ y := fun h => by rw [← h] at hy; omega
    have a1 : (p.lo (p.ed (p.lo e) y)).val ≤ y.val := p.lo_le n1
    have a2 : (p.lo (p.ed (p.hi e) y)).val ≤ y.val := p.lo_le n2
    refine ⟨n1, n2, fun _ => ?_, fun _ => ?_⟩ <;>
      rw [small e hm, small _ (by omega)] <;> omega
  · have ne : {r | c e < T e r}.Nonempty := ⟨N, h2 e hm⟩
    have hs : c e < T e (sInf {r | c e < T e r}) := Nat.sInf_mem ne
    have sN : sInf {r | c e < T e r} ≤ N := Nat.sInf_le (h2 e hm)
    have re := big e hm
    obtain ⟨r, hr⟩ : ∃ r, sInf {r | c e < T e r} = r + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => by rw [h, T0] at hs; omega
    rw [hr] at hs sN re
    have dis : Disjoint (univ.filter fun y : Fin n => y.val < m)
        (univ.filter fun y : Fin n => (m ≤ y.val ∧ p.lo e ≠ y ∧ p.hi e ≠ y) ∧
        c (p.ed (p.lo e) y) < T (p.ed (p.lo e) y) r ∧
        c (p.ed (p.hi e) y) < T (p.ed (p.hi e) y) r) := by
      rw [disjoint_left]
      intro y a b
      have a := (mem_filter.mp a).2
      have b := (mem_filter.mp b).2.1.1
      omega
    have cu := card_union_of_disjoint dis
    rw [cardlt hmn] at cu
    refine ⟨_, lt_of_lt_of_eq (hs.trans_le (h3 e hm r (by omega))) cu.symm, ?_⟩
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · have hy : y.val < m := (mem_filter.mp hy).2
      have n1 : p.lo e ≠ y := fun h => by rw [← h] at hy; omega
      have n2 : p.hi e ≠ y := fun h => by rw [← h] at hy; omega
      have a1 : (p.lo (p.ed (p.lo e) y)).val ≤ y.val := p.lo_le n1
      have a2 : (p.lo (p.ed (p.hi e) y)).val ≤ y.val := p.lo_le n2
      refine ⟨n1, n2, fun _ => ?_, fun _ => ?_⟩ <;>
        rw [re, small _ (by omega)] <;> omega
    · obtain ⟨⟨hy, n1, n2⟩, c1, c2⟩ := (mem_filter.mp hy).2
      have a1 : m ≤ (p.lo (p.ed (p.lo e) y)).val := by
        rcases p.lo_ed n1 with h | h <;> rw [h] <;> omega
      have a2 : m ≤ (p.lo (p.ed (p.hi e) y)).val := by
        rcases p.lo_ed n2 with h | h <;> rw [h] <;> omega
      have s1 : sInf {r | c (p.ed (p.lo e) y) < T (p.ed (p.lo e) y) r} ≤ r := Nat.sInf_le c1
      have s2 : sInf {r | c (p.ed (p.hi e) y) < T (p.ed (p.hi e) y) r} ≤ r := Nat.sInf_le c2
      refine ⟨n1, n2, fun _ => ?_, fun _ => ?_⟩
      · rw [re, big _ a1]; omega
      · rw [re, big _ a2]; omega

end Rarity.Low
