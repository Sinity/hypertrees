/- SPDX-License-Identifier: Apache-2.0 -/
import Connected
import Faces
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise

/-! Two disjoint collapsible hypertrees of dimension two on any set of at least six vertices. -/
noncomputable section

namespace Exchange
open Finset IncidencePeel
open scoped Classical
variable {I E : Type} [DecidableEq I] [DecidableEq E] {H : I → E → Prop} {B : Finset E}

/-- Add a column with a row which is in no old column. -/
lemma peelable_insert (h : Peelable H B) {i : I} {e : E} (he : H i e) (free : ∀ d ∈ B, ¬ H i d) :
    Peelable H (insert e B) := by
  obtain ⟨S,p⟩ := h
  exact ⟨_,.cons (fun hi => by obtain ⟨d,hd,h⟩ := p.used hi; exact free d hd h) he free p⟩

/-- A list of pairs of a row and a column in which no row is in a later column. -/
lemma peelable_list (l : List (I × E)) (h : ∀ p ∈ l, H p.1 p.2)
    (ord : l.Pairwise fun p q => ¬ H p.1 q.2) : Peelable H (l.map Prod.snd).toFinset := by
  induction l with
  | nil => exact ⟨∅,by simpa using Peel.nil⟩
  | cons p l ih =>
    rw [List.pairwise_cons] at ord
    rw [List.map_cons,List.toFinset_cons]
    refine peelable_insert (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) ord.2)
      (h p List.mem_cons_self) fun d hd => ?_
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ord.1 q hq

/-- Add independent columns, each with its own new row. -/
lemma peelable_union {J : Type} (T : Finset J) (r : J → I) (t : J → E) (hB : Peelable H B)
    (h : ∀ x ∈ T, H (r x) (t x)) (old : ∀ x ∈ T, ∀ d ∈ B, ¬ H (r x) d)
    (new : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H (r x) (t y)) :
    Peelable H (B ∪ T.image t) ∧ (B ∪ T.image t).card = B.card + T.card := by
  constructor
  · induction T using Finset.induction_on with
    | empty => simpa using hB
    | @insert x T hx ih =>
      rw [image_insert,union_insert]
      refine peelable_insert (ih (fun y hy => h y (mem_insert_of_mem hy))
        (fun y hy => old y (mem_insert_of_mem hy)) fun y hy z hz =>
          new y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)) (h x (mem_insert_self _ _)) ?_
      intro d hd
      rcases mem_union.mp hd with hd | hd
      · exact old x (mem_insert_self _ _) d hd
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
        exact new x (mem_insert_self _ _) y (mem_insert_of_mem hy) (by rintro rfl; exact hx hy)
  · rw [card_union_of_disjoint,card_image_of_injOn]
    · intro x hx y hy e
      by_contra ne
      exact new x hx y hy ne (e ▸ h x hx)
    · refine disjoint_left.mpr fun d hd hd' => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd'
      exact old x hx _ hd (h x hx)

end Exchange

namespace Exchange.Triangles
open Finset IncidencePeel Greedy Greedy.Triangles Exchange.Faces
open scoped Classical

/-- Faces are transported by injective maps of vertices. -/
def move {V X : Type} (g : V ↪ X) (k : ℕ) : Face V k ↪ Face X k where
  toFun s := ⟨s.val.map g,by rw [card_map,s.property]⟩
  inj' s t h := Subtype.ext (map_injective g (congrArg Subtype.val h))

section base
/-- An edge and a triangle on six vertices. -/
abbrev Pair := Face (Fin 6) 2 × Face (Fin 6) 3

def listA : List Pair := [(⟨{4,5},by decide⟩,⟨{3,4,5},by decide⟩),
  (⟨{3,5},by decide⟩,⟨{2,3,5},by decide⟩),(⟨{2,5},by decide⟩,⟨{0,2,5},by decide⟩),
  (⟨{0,5},by decide⟩,⟨{0,1,5},by decide⟩),(⟨{3,4},by decide⟩,⟨{1,3,4},by decide⟩),
  (⟨{1,4},by decide⟩,⟨{1,2,4},by decide⟩),(⟨{0,4},by decide⟩,⟨{0,2,4},by decide⟩),
  (⟨{2,3},by decide⟩,⟨{1,2,3},by decide⟩),(⟨{0,3},by decide⟩,⟨{0,1,3},by decide⟩),
  (⟨{0,1},by decide⟩,⟨{0,1,2},by decide⟩)]

def listB : List Pair := [(⟨{0,1},by decide⟩,⟨{0,1,4},by decide⟩),
  (⟨{0,2},by decide⟩,⟨{0,2,3},by decide⟩),(⟨{2,3},by decide⟩,⟨{2,3,4},by decide⟩),
  (⟨{3,4},by decide⟩,⟨{0,3,4},by decide⟩),(⟨{0,3},by decide⟩,⟨{0,3,5},by decide⟩),
  (⟨{0,4},by decide⟩,⟨{0,4,5},by decide⟩),(⟨{1,2},by decide⟩,⟨{1,2,5},by decide⟩),
  (⟨{1,3},by decide⟩,⟨{1,3,5},by decide⟩),(⟨{1,4},by decide⟩,⟨{1,4,5},by decide⟩),
  (⟨{2,4},by decide⟩,⟨{2,4,5},by decide⟩)]

instance {k l : ℕ} : DecidableRel (Sub : Face (Fin 6) k → Face (Fin 6) l → Prop) :=
  fun p f => inferInstanceAs (Decidable (p.val ⊆ f.val))

lemma baseA : Peelable (Sub (k := 2)) (listA.map Prod.snd).toFinset :=
  peelable_list _ (by decide) (by decide)
lemma baseB : Peelable (Sub (k := 2)) (listB.map Prod.snd).toFinset :=
  peelable_list _ (by decide) (by decide)
lemma base_size : (listA.map Prod.snd).toFinset.card = 10 ∧
    (listB.map Prod.snd).toFinset.card = 10 := by decide
lemma base_disjoint : Disjoint (listA.map Prod.snd).toFinset (listB.map Prod.snd).toFinset := by
  decide
end base

variable {X : Type}

/-- The partner of x in the star with centre r and one leaf l moved to c. -/
def next (r c l x : X) : X := if x = l then c else r

/-- Cone from a new vertex v over the tree given by `next`. -/
lemma grow {W : Finset X} {A : Finset (Face X 3)} {v r c l : X} (hv : v ∉ W) (hr : r ∈ W)
    (hc : c ∈ W) (cr : c ≠ r) (lr : l ≠ r) (cl : c ≠ l)
    (inside : ∀ t ∈ A, t.val ⊆ W) (p : Peelable (Sub (k := 2)) A) :
    ∃ A' : Finset (Face X 3), Peelable (Sub (k := 2)) A' ∧ A'.card = A.card + (W.card - 1) ∧
      ∀ t ∈ A', t ∈ A ∨ ∃ x ∈ W, x ≠ r ∧ t.val = {v,x,next r c l x} := by
  have ne : ∀ x ∈ W, v ≠ x := fun x hx e => hv (e ▸ hx)
  have nx : ∀ x, x ≠ r → x ≠ next r c l x := by
    intro x hx
    unfold next
    split_ifs with h
    · exact h ▸ cl.symm
    · exact hx
  have nW : ∀ x, next r c l x ∈ W := by
    intro x
    unfold next
    split_ifs
    · exact hc
    · exact hr
  let e : X → Face X 2 := fun x => if h : v ≠ x then edge h else ⟨{r,c},card_pair cr.symm⟩
  let t : X → Face X 3 := fun x => if h : v ≠ x ∧ v ≠ next r c l x ∧ x ≠ next r c l x then
    ⟨{v,x,next r c l x},card_eq_three.mpr ⟨_,_,_,h.1,h.2.1,h.2.2,rfl⟩⟩
    else ⟨{r,c,l},card_eq_three.mpr ⟨_,_,_,cr.symm,lr.symm,cl,rfl⟩⟩
  have he : ∀ x ∈ W, (e x).val = {v,x} := fun x hx => by simp [e,ne x hx]
  have ht : ∀ x ∈ W, x ≠ r → (t x).val = {v,x,next r c l x} := fun x hx h => by
    simp only [t]
    rw [dite_eq_left ⟨ne x hx,ne _ (nW x),nx x h⟩]
  have own : ∀ x ∈ W, x ≠ r → Sub (e x) (t x) := by
    intro x hx h y hy
    rw [he x hx] at hy
    rw [ht x hx h]
    simp only [mem_insert,mem_singleton] at hy ⊢
    tauto
  have old : ∀ x ∈ W, ∀ d ∈ A, ¬ Sub (e x) d := fun x hx d hd h =>
    hv (inside d hd (h (by rw [he x hx]; simp)))
  have new : ∀ x ∈ W, ∀ y ∈ W, y ≠ r → x ≠ y → x ≠ next r c l y → ¬ Sub (e x) (t y) := by
    intro x hx y hy hr xy xn h
    have : x ∈ (t y).val := h (by rw [he x hx]; simp)
    rw [ht y hy hr] at this
    simp only [mem_insert,mem_singleton] at this
    rcases this with h | h | h
    · exact ne x hx h.symm
    · exact xy h
    · exact xn h
  have one := peelable_union {c} e t p (by simpa using own c hc cr) (by simpa using old c hc)
    (by simp)
  have two := peelable_union ((W.erase r).erase c) e t one.1
    (fun x hx => own x (mem_of_mem_erase (mem_of_mem_erase hx))
      (ne_of_mem_erase (mem_of_mem_erase hx)))
    (fun x hx d hd => by
      have xW := mem_of_mem_erase (mem_of_mem_erase hx)
      have xr := ne_of_mem_erase (mem_of_mem_erase hx)
      rcases mem_union.mp hd with hd | hd
      · exact old x xW d hd
      · obtain rfl : d = t c := by simpa using hd
        exact new x xW c hc cr (ne_of_mem_erase hx) (by simp [next,cl,xr]))
    (fun x hx y hy xy => by
      have xW := mem_of_mem_erase (mem_of_mem_erase hx)
      have yW := mem_of_mem_erase (mem_of_mem_erase hy)
      have xr := ne_of_mem_erase (mem_of_mem_erase hx)
      refine new x xW y yW (ne_of_mem_erase (mem_of_mem_erase hy)) xy ?_
      unfold next
      split_ifs
      · exact ne_of_mem_erase hx
      · exact xr)
  refine ⟨_,two.1,?_,fun d hd => ?_⟩
  · have h1 := card_erase_add_one hr
    have h2 := card_erase_add_one (mem_erase.mpr ⟨cr,hc⟩)
    rw [two.2,one.2,card_singleton]
    omega
  · rcases mem_union.mp hd with hd | hd
    · rcases mem_union.mp hd with hd | hd
      · exact .inl hd
      · obtain rfl : d = t c := by simpa using hd
        exact .inr ⟨c,hc,cr,ht c hc cr⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      have xW := mem_of_mem_erase (mem_of_mem_erase hx)
      have xr := ne_of_mem_erase (mem_of_mem_erase hx)
      exact .inr ⟨x,xW,xr,ht x xW xr⟩

/-- Two disjoint peelable families of the size of a cone on the vertices of W. -/
def Pair' (W : Finset X) : Prop := ∃ A B : Finset (Face X 3),
  (∀ t ∈ A, t.val ⊆ W) ∧ (∀ t ∈ B, t.val ⊆ W) ∧ Peelable (Sub (k := 2)) A ∧
    Peelable (Sub (k := 2)) B ∧ A.card = (W.card - 1).choose 2 ∧ B.card = (W.card - 1).choose 2 ∧
      Disjoint A B

/-- Six vertices. -/
lemma pair_base (g : Fin 6 ↪ X) : Pair' (univ.map g) := by
  have sub : ∀ {k l} (p : Face (Fin 6) k) (f : Face (Fin 6) l),
      Sub (move g k p) (move g l f) ↔ Sub p f := fun p f => map_subset_map
  have ins : ∀ T : Finset (Face (Fin 6) 3), ∀ t ∈ T.map (move g 3), t.val ⊆ univ.map g := by
    intro T t ht
    obtain ⟨s,_,rfl⟩ := mem_map.mp ht
    exact map_subset_map.mpr (subset_univ _)
  obtain ⟨S,p⟩ := baseA
  obtain ⟨S',p'⟩ := baseB
  refine ⟨_,_,ins _,ins _,⟨_,peel_map (move g 2) (move g 3) sub p⟩,
    ⟨_,peel_map (move g 2) (move g 3) sub p'⟩,?_,?_,(disjoint_map _).mpr base_disjoint⟩
  · rw [card_map,card_map,base_size.1]; rfl
  · rw [card_map,card_map,base_size.2]; rfl

/-- One more vertex. -/
lemma pair_step {W : Finset X} {v : X} (hv : v ∉ W) (x : Fin 4 ↪ X) (hx : ∀ i, x i ∈ W)
    (h : Pair' W) : Pair' (insert v W) := by
  obtain ⟨A,B,iA,iB,pA,pB,cA,cB,dis⟩ := h
  have ne : ∀ i j, i ≠ j → x i ≠ x j := fun i j h e => h (x.injective e)
  obtain ⟨A',pA',cA',mA⟩ := grow (l := x 1) hv (hx 0) (hx 2) (ne _ _ (by decide))
    (ne _ _ (by decide))
    (ne _ _ (by decide)) iA pA
  obtain ⟨B',pB',cB',mB⟩ := grow (l := x 2) hv (hx 1) (hx 3) (ne _ _ (by decide))
    (ne _ _ (by decide))
    (ne _ _ (by decide)) iB pB
  have nW : ∀ r ∈ W, ∀ c ∈ W, ∀ l z, next r c l z ∈ W := by
    intro r hr c hc l z
    unfold next
    split_ifs
    · exact hc
    · exact hr
  have ins : ∀ z ∈ W, ∀ y ∈ W, ({v,z,y} : Finset X) ⊆ insert v W := fun z hz y hy =>
    insert_subset_insert _ (insert_subset hz (singleton_subset_iff.mpr hy))
  have size : (W.card - 1).choose 2 + (W.card - 1) = ((insert v W).card - 1).choose 2 := by
    rw [card_insert_of_notMem hv]
    have := card_pos.mpr ⟨_,hx 0⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
    rw [hk,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.choose_succ_succ' k 1]
    simp [add_comm]
  refine ⟨A',B',fun t ht => ?_,fun t ht => ?_,pA',pB',by rw [cA',cA,size],by rw [cB',cB,size],
    disjoint_left.mpr fun t hA hB => ?_⟩
  · rcases mA t ht with h | ⟨z,hz,_,h⟩
    · exact (iA t h).trans (subset_insert _ _)
    · exact h ▸ ins z hz _ (nW _ (hx 0) _ (hx 2) _ _)
  · rcases mB t ht with h | ⟨z,hz,_,h⟩
    · exact (iB t h).trans (subset_insert _ _)
    · exact h ▸ ins z hz _ (nW _ (hx 1) _ (hx 3) _ _)
  · rcases mA t hA with hA | ⟨z,hz,zr,eA⟩ <;> rcases mB t hB with hB | ⟨y,hy,yr,eB⟩
    · exact disjoint_left.mp dis hA hB
    · exact hv (iA t hA (eB ▸ mem_insert_self _ _))
    · exact hv (iB t hB (eA ▸ mem_insert_self _ _))
    · have mem : ∀ w ∈ W, (w = z ∨ w = next (x 0) (x 2) (x 1) z) ↔
          (w = y ∨ w = next (x 1) (x 3) (x 2) y) := by
        intro w hw
        have nv : w ≠ v := fun e => hv (e ▸ hw)
        have := congrArg (w ∈ ·) (eA.symm.trans eB)
        simpa [nv] using this
      have m0 := mem _ (hx 0)
      have m1 := mem _ (hx 1)
      have m2 := mem _ (hx 2)
      have n01 := ne 0 1 (by decide)
      have n02 := ne 0 2 (by decide)
      have n03 := ne 0 3 (by decide)
      have n12 := ne 1 2 (by decide)
      have n13 := ne 1 3 (by decide)
      have n23 := ne 2 3 (by decide)
      unfold next at m0 m1 m2
      split_ifs at m0 m1 m2 with h1 h2 h2
      · subst h1 h2
        simp [n12,n13] at m1
      · subst h1
        simp [n12.symm] at m2
        exact h2 m2.symm
      · subst h2
        simp [n02,n03] at m0
      · simp [n01] at m0 m1
        rcases m1 with m1
        exact h1 m1.symm

/-- **Lower bound.** On at least six vertices there are two disjoint collapsible hypertrees. -/
theorem disjoint_pair [Fintype X] (hn : 6 ≤ Fintype.card X) :
    ∃ A B : Finset (Face X 3), Hypertree A ∧ Hypertree B ∧ Disjoint A B := by
  obtain ⟨g⟩ : Nonempty (Fin 6 ↪ X) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have all : ∀ T : Finset X, Pair' (univ.map g ∪ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using pair_base g
    | @insert v T _ ih =>
      rw [union_insert]
      by_cases hv : v ∈ univ.map g ∪ T
      · rwa [insert_eq_of_mem hv]
      · exact pair_step hv ((Fin.castLEEmb (by decide)).trans g)
          (fun i => mem_union_left _ (mem_map_of_mem g (mem_univ _))) ih
  obtain ⟨A,B,_,_,pA,pB,cA,cB,dis⟩ := all univ
  rw [union_eq_right.mpr (subset_univ _),card_univ] at cA cB
  rw [← rows_sub] at pA pB
  exact ⟨A,B,⟨pA,cA⟩,⟨pB,cB⟩,dis⟩

end Exchange.Triangles
