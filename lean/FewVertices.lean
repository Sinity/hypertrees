/- SPDX-License-Identifier: Apache-2.0 -/
import Connected
import Faces
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! At most d + 3 vertices. A set of facets can be removed exactly if the complements of the other
facets are a set of roots in dimension n - d - 1. In dimension at most two such sets of the smallest
size are the bases of a matroid: the empty set, one vertex, or a spanning tree. So the distance of
two hypertrees is the number of facets which have to be replaced. -/
noncomputable section
namespace Exchange
open Finset IncidencePeel Function
open scoped Classical
set_option linter.unusedSectionVars false

/-- Exchange of a root, if the closure has the exchange property. -/
lemma exchange_roots {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E] {H : I → E → Prop}
    {Y : Finset E} {Z Z' : Finset I}
    (ex : ∀ (A : Finset I) (e f : I), Gen H Y (insert f A) e → ¬ Gen H Y A e →
      Gen H Y (insert e A) f)
    (gZ : ∀ i, Gen H Y Z i) (gZ' : ∀ i, Gen H Y Z' i) {e : I} (ne : e ∉ Z)
    (min : ¬ ∀ i, Gen H Y (Z'.erase e) i) :
    ∃ f ∈ Z, f ∉ Z' ∧ ∀ i, Gen H Y (insert e (Z.erase f)) i := by
  -- a smallest set P of roots in Z from which e is reached
  obtain ⟨P,hP,low⟩ := (Z.powerset.filter fun P => Gen H Y P e).exists_min_image card
    ⟨Z,mem_filter.mpr ⟨mem_powerset_self _,gZ e⟩⟩
  obtain ⟨sub,hP⟩ := mem_filter.mp hP
  have sub := mem_powerset.mp sub
  have out : ¬ P ⊆ Z' := by
    intro h
    refine min fun i => (gZ' i).trans (Subset.refl _) fun j hj => ?_
    by_cases je : j = e
    · subst je
      exact hP.trans (Subset.refl _) fun k hk => .root (mem_erase.mpr
        ⟨by rintro rfl; exact ne (sub hk),h hk⟩)
    · exact .root (mem_erase.mpr ⟨je,hj⟩)
  obtain ⟨f,hf,nf⟩ := not_subset.mp out
  have less : ¬ Gen H Y (P.erase f) e := by
    intro h
    have := low (P.erase f) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),h⟩)
    exact absurd this (not_le.mpr (card_erase_lt_of_mem hf))
  have new := ex (P.erase f) e f (by rwa [insert_erase hf]) less
  refine ⟨f,sub hf,nf,fun i => (gZ i).trans (Subset.refl _) fun j hj => ?_⟩
  by_cases jf : j = f
  · subst jf
    refine new.trans (Subset.refl _) fun k hk => .root ?_
    exact insert_subset_insert _ (erase_subset_erase _ sub) hk
  · exact .root (mem_insert_of_mem (mem_erase.mpr ⟨jf,hj⟩))

namespace Faces
open Greedy Greedy.Triangles Relation
variable {X : Type} [Fintype X] {d d' : ℕ}

/-- The ridge e is reached from Z when all facets may be used. -/
abbrev Reach (Z : Finset (Face X d)) (e : Face X d) : Prop :=
  Gen Sub (univ : Finset (Face X (d + 1))) Z e

section two
variable {Z A : Finset (Face X 2)} {x y : X}

omit [Fintype X] in
lemma pair_eq {x y u v : X} (h : ({x,y} : Finset X) = {u,v}) : x = u ∧ y = v ∨ x = v ∧ y = u := by
  have := congrArg (fun s : Finset X => (s : Set X)) h
  simp only [coe_insert,coe_singleton] at this
  exact Set.pair_eq_pair_iff.mp this

omit [Fintype X] in
lemma join_symm (h : Triangles.Join Z x y) : Triangles.Join Z y x := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp,e.trans (pair_comm _ _)⟩

omit [Fintype X] in
lemma path_symm (h : ReflTransGen (Triangles.Join Z) x y) :
    ReflTransGen (Triangles.Join Z) y x := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact (ReflTransGen.single (join_symm s)).trans ih

/-- Reached edges have their ends in the same component. -/
lemma path_of_reach {p : Face X 2} (h : Reach Z p) :
    ∀ x ∈ p.val, ∀ y ∈ p.val, ReflTransGen (Triangles.Join Z) x y := by
  refine h.closed (fun p => ∀ x ∈ p.val, ∀ y ∈ p.val, ReflTransGen (Triangles.Join Z) x y)
    (fun p hp x hx y hy => ?_) fun p f _ sub ih x hx y hy => ?_
  · by_cases h : x = y
    · exact h ▸ .refl
    · refine .single ⟨p,hp,(eq_of_subset_of_card_le (insert_subset hx
        (singleton_subset_iff.mpr hy)) ?_).symm⟩
      rw [p.property,card_pair h]
  · by_cases h : x = y
    · exact h ▸ .refl
    obtain ⟨w,hw,nw⟩ : ∃ w ∈ f.val, w ∉ p.val :=
      exists_mem_notMem_of_card_lt_card (by rw [p.property,f.property]; decide)
    have xw : x ≠ w := fun e => nw (e ▸ hx)
    have wy : w ≠ y := fun e => nw (e ▸ hy)
    have one := ih (Triangles.edge xw) (insert_subset (sub hx) (singleton_subset_iff.mpr hw))
      (fun e => nw (e ▸ by simp)) x (by simp) w (by simp)
    have two := ih (Triangles.edge wy) (insert_subset hw (singleton_subset_iff.mpr (sub hy)))
      (fun e => nw (e ▸ by simp)) w (by simp) y (by simp)
    exact one.trans two

/-- All edges inside a component are reached. -/
lemma reach_of_path (h : ReflTransGen (Triangles.Join Z) x y) (xy : x ≠ y) :
    Reach Z (Triangles.edge xy) := by
  suffices main : x = y ∨ ∃ h : x ≠ y, Reach Z (Triangles.edge h) by
    exact (main.resolve_left xy).choose_spec
  clear xy
  induction h with
  | refl => exact .inl rfl
  | @tail u v _ s ih =>
    obtain ⟨p,hp,ep⟩ := s
    by_cases xv : x = v
    · exact .inl xv
    refine .inr ⟨xv,?_⟩
    rcases ih with rfl | ⟨xu,ih⟩
    · exact .root ((Subtype.ext ep : p = Triangles.edge xv) ▸ hp)
    have uv : u ≠ v := by
      rintro rfl
      have := p.property
      rw [ep] at this
      simp at this
    refine .step (f := ⟨{x,u,v},card_eq_three.mpr ⟨x,u,v,xu,xv,uv,rfl⟩⟩) (mem_univ _)
      (insert_subset_insert _ (subset_insert _ _)) fun j hj nj => ?_
    rcases Triangles.sides xu xv uv hj with rfl | rfl | rfl
    · exact ih
    · exact (nj rfl).elim
    · exact .root ((Subtype.ext ep : p = Triangles.edge uv) ▸ hp)

/-- The exchange property for forests. -/
lemma exchange_two {e f : Face X 2} (h : Reach (insert f A) e) (no : ¬ Reach A e) :
    Reach (insert e A) f := by
  obtain ⟨x,y,xy,ee⟩ := card_eq_two.mp e.property
  obtain ⟨u,v,uv,ef⟩ := card_eq_two.mp f.property
  obtain rfl : e = Triangles.edge xy := Subtype.ext ee
  obtain rfl : f = Triangles.edge uv := Subtype.ext ef
  have mono : ∀ {s t}, ReflTransGen (Triangles.Join A) s t →
      ReflTransGen (Triangles.Join (insert (Triangles.edge xy) A)) s t := fun h =>
    ReflTransGen.mono (show Triangles.Join A ≤ Triangles.Join (insert (Triangles.edge xy) A) from
      fun _ _ ⟨p,hp,ep⟩ => ⟨p,mem_insert_of_mem hp,ep⟩) _ _ h
  have inv : ∀ z, ReflTransGen (Triangles.Join (insert (Triangles.edge uv) A)) x z →
      ReflTransGen (Triangles.Join A) x z ∨
      (ReflTransGen (Triangles.Join A) x u ∧ ReflTransGen (Triangles.Join A) v z) ∨
      (ReflTransGen (Triangles.Join A) x v ∧ ReflTransGen (Triangles.Join A) u z) := by
    intro z hz
    induction hz with
    | refl => exact .inl .refl
    | @tail z w _ s ih =>
      obtain ⟨p,hp,ep⟩ := s
      rcases mem_insert.mp hp with rfl | hp
      · rcases pair_eq ep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rcases ih with h | ⟨h,_⟩ | ⟨h,_⟩
          · exact .inr (.inl ⟨h,.refl⟩)
          · exact .inr (.inl ⟨h,.refl⟩)
          · exact .inl h
        · rcases ih with h | ⟨h,_⟩ | ⟨h,_⟩
          · exact .inr (.inr ⟨h,.refl⟩)
          · exact .inl h
          · exact .inr (.inr ⟨h,.refl⟩)
      · have s : Triangles.Join A z w := ⟨p,hp,ep⟩
        exact ih.imp (·.tail s) (Or.imp (fun h => ⟨h.1,h.2.tail s⟩) fun h => ⟨h.1,h.2.tail s⟩)
  have j : Triangles.Join (insert (Triangles.edge xy) A) x y := ⟨_,mem_insert_self _ _,rfl⟩
  refine reach_of_path ?_ uv
  rcases (inv y (path_of_reach h x (by simp) y (by simp))).resolve_left
    (fun h => no (reach_of_path h xy)) with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact (mono (path_symm h1)).trans ((ReflTransGen.single j).trans (mono (path_symm h2)))
  · exact (mono h2).trans ((ReflTransGen.single (join_symm j)).trans (mono h1))

/-- A connected graph has at least n - 1 edges. -/
lemma size_two (h : ∀ e, Reach Z e) : Fintype.card X ≤ Z.card + 1 := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Fintype.card_eq_zero]; exact Nat.zero_le _
  let G : SimpleGraph X := {
    Adj x y := x ≠ y ∧ Triangles.Join Z x y
    symm := ⟨fun _ _ h => ⟨h.1.symm,join_symm h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have con : G.Connected := by
    refine ⟨fun x y => ?_⟩
    by_cases xy : x = y
    · exact xy ▸ .refl _
    have := path_of_reach (h (Triangles.edge xy)) x (by simp) y (by simp)
    clear xy
    induction this with
    | refl => exact .refl _
    | @tail u v _ s ih =>
      by_cases uv : u = v
      · exact uv ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨uv,s⟩)
  have edges : Nat.card G.edgeSet ≤ Z.card := by
    let m : Face X 2 → Sym2 X := fun p => s((card_eq_two.mp p.property).choose,
      (card_eq_two.mp p.property).choose_spec.choose)
    have sub : G.edgeSet ⊆ (Z.image m : Set (Sym2 X)) := by
      intro q
      induction q with
      | _ x y =>
        rintro ⟨_,p,hp,ep⟩
        refine mem_coe.mpr (mem_image.mpr ⟨p,hp,?_⟩)
        rcases pair_eq (ep.symm.trans (card_eq_two.mp p.property).choose_spec.choose_spec.2)
          with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Sym2.eq_iff.mpr (.inl ⟨h1.symm,h2.symm⟩)
        · exact Sym2.eq_iff.mpr (.inr ⟨h2.symm,h1.symm⟩)
    calc Nat.card G.edgeSet ≤ Nat.card (Z.image m : Set (Sym2 X)) :=
          Nat.card_mono (finite_toSet _) sub
      _ = (Z.image m).card := by simp
      _ ≤ Z.card := card_image_le
  have := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at this
  omega

/-- It is enough to join every vertex to one of them. -/
lemma reach_of_paths {z : X} (h : ∀ x, ReflTransGen (Triangles.Join Z) z x) (e : Face X 2) :
    Reach Z e := by
  obtain ⟨x,y,xy,ee⟩ := card_eq_two.mp e.property
  obtain rfl : e = Triangles.edge xy := Subtype.ext ee
  exact reach_of_path ((path_symm (h x)).trans (h y)) xy

/-- Two spanning trees without a common edge on at least four vertices: the path v₀, v₁, v₂, ...
and the edges {vᵢ, vᵢ₊₂} together with {v₀, v₃}. -/
lemma two_trees (hn : 4 ≤ Fintype.card X) : ∃ S T : Finset (Face X 2),
    S.card + 1 = Fintype.card X ∧ T.card + 1 = Fintype.card X ∧
    Disjoint S T ∧ (∀ e, Reach S e) ∧ ∀ e, Reach T e := by
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card X = m + 4 := ⟨_,(Nat.sub_add_cancel hn).symm⟩
  let v : Fin (m + 4) ≃ X := (Fintype.equivFinOfCardEq hm).symm
  let e : ∀ i j : ℕ, i < m + 4 → j < m + 4 → i ≠ j → Face X 2 := fun i j hi hj h =>
    ⟨{v ⟨i,hi⟩,v ⟨j,hj⟩},card_pair fun q => h (congrArg Fin.val (v.injective q))⟩
  have inj : ∀ {i j k l : ℕ} {hi hj hk hl} (h h'), e i j hi hj h = e k l hk hl h' →
      i = k ∧ j = l ∨ i = l ∧ j = k := by
    intro i j k l hi hj hk hl h h' q
    have val : ∀ {x y : Fin (m + 4)}, v x = v y → x.val = y.val := fun q =>
      congrArg Fin.val (v.injective q)
    exact (pair_eq (congrArg Subtype.val q)).imp (fun q => ⟨val q.1,val q.2⟩)
      fun q => ⟨val q.1,val q.2⟩
  let a : Fin (m + 3) → Face X 2 := fun i => e i.val (i.val + 1) (by omega) (by omega) (by omega)
  let b : Fin (m + 2) → Face X 2 := fun i => e i.val (i.val + 2) (by omega) (by omega) (by omega)
  let c : Face X 2 := e 0 3 (by omega) (by omega) (by omega)
  let S := univ.image a
  let T := insert c (univ.image b)
  have all : ∀ {Z : Finset (Face X 2)}, (∀ k (hk : k < m + 4),
      ReflTransGen (Triangles.Join Z) (v ⟨0,by omega⟩) (v ⟨k,hk⟩)) → ∀ e, Reach Z e := by
    intro Z h
    refine reach_of_paths (z := v ⟨0,by omega⟩) fun x => ?_
    obtain ⟨⟨k,hk⟩,rfl⟩ := v.surjective x
    exact h k hk
  have rS : ∀ e, Reach S e := by
    refine all fun k => ?_
    induction k with
    | zero => exact fun _ => .refl
    | succ k ih =>
      exact fun hk => (ih (by omega)).tail ⟨a ⟨k,by omega⟩,mem_image_of_mem _ (mem_univ _),rfl⟩
  have rT : ∀ e, Reach T e := by
    have step : ∀ k (hk : k + 2 < m + 4), Triangles.Join T (v ⟨k,by omega⟩) (v ⟨k + 2,hk⟩) :=
      fun k hk => ⟨b ⟨k,by omega⟩,mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),rfl⟩
    have first : Triangles.Join T (v ⟨0,by omega⟩) (v ⟨3,by omega⟩) := ⟨c,mem_insert_self _ _,rfl⟩
    refine all fun k => ?_
    induction k using Nat.twoStepInduction with
    | zero => exact fun _ => .refl
    | one => exact fun _ => (ReflTransGen.single first).tail (join_symm (step 1 (by omega)))
    | more k ih _ => exact fun hk => (ih (by omega)).tail (step k hk)
  have cS : S.card ≤ m + 3 := card_image_le.trans (by simp)
  have cT : T.card ≤ m + 3 := (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans (by simp)))
  have h1 := size_two rS
  have h2 := size_two rT
  refine ⟨S,T,by omega,by omega,disjoint_left.mpr fun p hS hT => ?_,rS,rT⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  rcases mem_insert.mp hT with h | h
  · rcases inj (by omega) (by omega) h with h | h <;> omega
  · obtain ⟨j,_,h⟩ := mem_image.mp h
    rcases inj (by omega) (by omega) h with h | h <;> omega

end two

section one
variable {Z A : Finset (Face X 1)}

/-- One vertex is enough. -/
lemma reach_one {z : Face X 1} (hz : z ∈ Z) (e : Face X 1) : Reach Z e := by
  by_cases h : e = z
  · exact .root (h ▸ hz)
  obtain ⟨x,hx⟩ := card_eq_one.mp z.property
  obtain ⟨y,hy⟩ := card_eq_one.mp e.property
  have ne : y ≠ x := by
    rintro rfl
    exact h (Subtype.ext (hy.trans hx.symm))
  refine .step (f := ⟨{y,x},card_pair ne⟩) (mem_univ _) (by unfold Sub; rw [hy]; simp)
    fun j hj nj => .root ?_
  obtain ⟨w,hw⟩ := card_eq_one.mp j.property
  have : w ∈ ({y,x} : Finset X) := hj (hw ▸ mem_singleton_self w)
  rcases mem_insert.mp this with rfl | h
  · exact (nj (Subtype.ext (hw.trans hy.symm))).elim
  · rw [mem_singleton] at h
    exact (Subtype.ext (hw.trans (h ▸ hx.symm)) : j = z) ▸ hz

/-- At least one vertex is needed. -/
lemma size_one (h : ∀ e, Reach Z e) [Nonempty X] : Z.Nonempty := by
  refine (h ⟨{Classical.arbitrary X},card_singleton _⟩).closed (fun _ => Z.Nonempty)
    (fun i hi => ⟨i,hi⟩) fun i f _ inc ih => ?_
  obtain ⟨w,hw,nw⟩ : ∃ w ∈ f.val, w ∉ i.val :=
    exists_mem_notMem_of_card_lt_card (by rw [i.property,f.property]; decide)
  refine ih ⟨{w},card_singleton w⟩ (singleton_subset_iff.mpr hw) ?_
  rintro rfl
  exact nw (mem_singleton_self w)

end one

lemma face_card (X : Type) [Fintype X] (k : ℕ) :
    Fintype.card (Face X k) = (Fintype.card X).choose k := Fintype.card_finset_len k

/-- In dimension at most two the closure has the exchange property. -/
lemma exchange_small (hd : d ≤ 2) [Nonempty X] (A : Finset (Face X d)) (e f : Face X d)
    (h : Reach (insert f A) e) (no : ¬ Reach A e) : Reach (insert e A) f := by
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · refine (no (.step (f := ⟨{Classical.arbitrary X},card_singleton _⟩) (mem_univ _) ?_
      fun j _ nj => (nj (Subtype.ext ?_)).elim)).elim
    · unfold Sub
      rw [card_eq_zero.mp e.property]
      exact empty_subset _
    · rw [card_eq_zero.mp e.property,card_eq_zero.mp j.property]
  · exact reach_one (mem_insert_self _ _) f
  · exact exchange_two h no

/-- In dimension at most two, the number of roots is not smaller than for a cone. -/
lemma size_small (hd : d ≤ 2) [Nonempty X] {Z : Finset (Face X d)} (h : ∀ e, Reach Z e) :
    (Fintype.card X).choose d ≤ Z.card + (Fintype.card X - 1).choose d := by
  have pos : 0 < Fintype.card X := Fintype.card_pos
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · simp
  · have := card_pos.mpr (size_one h)
    simp only [Nat.choose_one_right]
    omega
  · have := size_two h
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have pas : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ' k 1
    rw [hk,Nat.succ_eq_add_one] at this ⊢
    rw [pas,Nat.choose_one_right,Nat.add_sub_cancel]
    omega

/-- The complements of the facets which are not in A. -/
def roots (h : d + 1 + d' = Fintype.card X) (A : Finset (Face X (d + 1))) : Finset (Face X d') :=
  (A.map (compl h))ᶜ

/-- **Duality.** The facets of A can be removed one after the other exactly if everything can be
reached from the complements of the other facets. -/
theorem peelable_iff_roots (h : d + 1 + d' = Fintype.card X) [Nonempty X]
    {A : Finset (Face X (d + 1))} :
    Peelable (Sub (k := d)) A ↔ ∀ e, Reach (roots h A) e := by
  have h1 : d + (d' + 1) = Fintype.card X := by omega
  have h2 : d' + 1 + d = Fintype.card X := by omega
  have h3 : d' + (d + 1) = Fintype.card X := by omega
  have : Nonempty (Face X (d' + 1)) := by
    obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := d' + 1)
      (by rw [card_univ]; omega)
    exact ⟨⟨t,ht⟩⟩
  constructor
  · rintro ⟨S,p⟩ e
    obtain ⟨φ,c,_⟩ := exists_cert (dual h1 h p)
    exact (c.gen e).trans (subset_univ _) fun _ h => .root h
  · intro g
    obtain ⟨φ,c,_⟩ := exists_cert_of_gen g
    have p := dual (d := d') (d' := d) h3 h2 c.peel
    rw [roots,_root_.compl_compl,compl_compl] at p
    exact ⟨_,p⟩

lemma compl_mem {k l : ℕ} (h : k + l = Fintype.card X) (h' : l + k = Fintype.card X)
    (f : Face X l) : ∃ g : Face X k, compl h g = f :=
  ⟨compl h' f,Subtype.ext (_root_.compl_compl f.val)⟩

/-- **At most d + 3 vertices.** The number of exchanges between two hypertrees is the number of
facets which have to be replaced. -/
theorem few_steps (h : d + 1 + d' = Fintype.card X) (hd : d' ≤ 2) {B : Finset (Face X (d + 1))}
    (pB : Peelable (Sub (k := d)) B) (cB : B.card = (Fintype.card X - 1).choose d) (k : ℕ) :
    ∀ A : Finset (Face X (d + 1)), Peelable (Sub (k := d)) A → A.card = B.card →
      (A \ B).card = k → Steps (Sub (k := d)) k A B := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  induction k with
  | zero =>
    intro A _ hc hk
    exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)) hc.ge ▸
      .refl _ _
  | succ k ih =>
    intro A pA hc hk
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
    obtain ⟨gA,gB⟩ := mem_sdiff.mp hg
    have mem : ∀ (C : Finset (Face X (d + 1))) (f : Face X (d + 1)),
        compl h f ∈ roots h C ↔ f ∉ C := fun C f => by simp [roots]
    have rB := (peelable_iff_roots h).mp pB
    obtain ⟨f,fA,fB,gen⟩ := exchange_roots (e := compl h g) (exchange_small hd)
      ((peelable_iff_roots h).mp pA) rB (fun q => (mem A g).mp q gA) fun low => by
        have h1 := size_small hd low
        have h2 := card_erase_add_one ((mem B g).mpr gB)
        have h3 : (roots h B).card + B.card = (Fintype.card X).choose d' := by
          rw [roots,card_compl,card_map,face_card]
          refine Nat.sub_add_cancel ?_
          rw [← face_card,← card_map (compl h)]
          exact card_le_univ _
        have h4 : (Fintype.card X - 1).choose d = (Fintype.card X - 1).choose d' :=
          Nat.choose_symm_of_eq_add (by omega)
        omega
    obtain ⟨g',rfl⟩ := compl_mem h (by omega) f
    have gA' : g' ∉ A := (mem A g').mp fA
    have gB' : g' ∈ B := by_contra fun q => fB ((mem B g').mpr q)
    have ne : g' ≠ g := by rintro rfl; exact gA' gA
    have eq : roots h (insert g' (A.erase g)) =
        insert (compl h g) ((roots h A).erase (compl h g')) := by
      ext j
      obtain ⟨j,rfl⟩ := compl_mem h (by omega) j
      simp only [mem,mem_insert,mem_erase,(compl h).injective.eq_iff,ne_eq]
      by_cases e : j = g
      · subst e; simp [ne.symm]
      · simp [e]
    have pA' : Peelable (Sub (k := d)) (insert g' (A.erase g)) :=
      (peelable_iff_roots h).mpr (eq ▸ gen)
    refine .step ⟨pA,pA',g,gA,g',gA',rfl⟩ (ih _ pA' ?_ ?_)
    · rw [card_insert_of_notMem fun q => gA' (mem_of_mem_erase q),card_erase_add_one gA,hc]
    · have : insert g' (A.erase g) \ B = (A \ B).erase g := by
        rw [insert_sdiff_of_mem _ gB',erase_sdiff_comm]
      rw [this,card_erase_of_mem hg,hk,Nat.add_sub_cancel]

/-- Every set of roots of the right size belongs to a hypertree, and the number of facets in which
two hypertrees differ can be seen from the roots. -/
lemma exists_of_roots (h : d + 1 + d' = Fintype.card X) [Nonempty X] {Z : Finset (Face X d')}
    (hZ : ∀ e, Reach Z e)
    (hc : Z.card + (Fintype.card X - 1).choose d = (Fintype.card X).choose d') :
    ∃ A : Finset (Face X (d + 1)), Peelable (Sub (k := d)) A ∧
      A.card = (Fintype.card X - 1).choose d ∧ ∀ g, g ∉ A ↔ compl h g ∈ Z := by
  let A : Finset (Face X (d + 1)) := univ.filter fun g => compl h g ∉ Z
  have mem : ∀ g, g ∉ A ↔ compl h g ∈ Z := fun g => by simp [A]
  have eq : roots h A = Z := by
    ext j
    obtain ⟨j,rfl⟩ := compl_mem h (by omega) j
    rw [← mem j]
    simp [roots]
  refine ⟨A,(peelable_iff_roots h).mpr (eq ▸ hZ),?_,mem⟩
  have := card_add_card_compl (A.map (compl h))
  rw [show (A.map (compl h))ᶜ = Z from eq,card_map,face_card] at this
  omega

/-- Disjoint sets of roots give hypertrees which differ in as many facets as there are roots. -/
lemma apart (h : d + 1 + d' = Fintype.card X) [Nonempty X] {S T : Finset (Face X d')}
    (rS : ∀ e, Reach S e) (rT : ∀ e, Reach T e) (dis : Disjoint S T)
    (cS : S.card + (Fintype.card X - 1).choose d = (Fintype.card X).choose d')
    (cT : T.card + (Fintype.card X - 1).choose d = (Fintype.card X).choose d') :
    ∃ A B : Finset (Face X (d + 1)),
      (Peelable (Sub (k := d)) A ∧ A.card = (Fintype.card X - 1).choose d) ∧
      (Peelable (Sub (k := d)) B ∧ B.card = (Fintype.card X - 1).choose d) ∧
      T.card ≤ (A \ B).card := by
  obtain ⟨A,pA,cA,mA⟩ := exists_of_roots h rS cS
  obtain ⟨B,pB,cB,mB⟩ := exists_of_roots h rT cT
  refine ⟨A,B,⟨pA,cA⟩,⟨pB,cB⟩,?_⟩
  rw [← card_map (compl h)]
  refine card_le_card fun t ht => ?_
  obtain ⟨g,rfl⟩ := compl_mem h (by omega) t
  exact mem_map_of_mem _ (mem_sdiff.mpr
    ⟨by_contra fun q => disjoint_left.mp dis ((mA g).mp q) ht,(mB g).mpr ht⟩)

end Faces
end Exchange
