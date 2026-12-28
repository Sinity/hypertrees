/- SPDX-License-Identifier: Apache-2.0 -/
import Component
import Diameter
import Disjoint
import FewVertices
import Mathlib.Combinatorics.SimpleGraph.Diam

/-! The exchange graph of collapsible hypertrees: Theorem 1 of "Exchange and exact sampling for
collapsible hypertrees". The definitions in this file use only Mathlib. -/
noncomputable section
namespace ExchangeGraph
open Finset

/-- A facet is a set of d + 1 of the n vertices. -/
abbrev Facet (n d : ℕ) := {f : Finset (Fin n) // f.card = d + 1}

/-- The facets of X can be removed one after the other such that each facet f, when it is removed,
contains a ridge e, that is a set of d vertices, which is in no other remaining facet. -/
inductive Collapsible {n d : ℕ} : Finset (Facet n d) → Prop
  | nil : Collapsible ∅
  | remove {X : Finset (Facet n d)} {f : Facet n d} {e : Finset (Fin n)} :
      f ∈ X → e.card = d → e ⊆ f.val → (∀ g ∈ X, e ⊆ g.val → g = f) →
        Collapsible (X.erase f) → Collapsible X

/-- A collapsible hypertree is a collapsible set of C(n - 1, d) facets. -/
abbrev Hypertree (n d : ℕ) :=
  {X : Finset (Facet n d) // X.card = (n - 1).choose d ∧ Collapsible X}

/-- Two hypertrees are adjacent if they differ in one facet. -/
def exchange (n d : ℕ) : SimpleGraph (Hypertree n d) where
  Adj X Y := (X.val \ Y.val).card = 1
  symm := ⟨fun X Y h => by rwa [card_sdiff_comm (Y.property.1.trans X.property.1.symm)]⟩
  loopless := ⟨fun X h => by simp at h⟩

/-- The facets which contain the vertex a. -/
def facetsAt {n : ℕ} (a : Fin n) (d : ℕ) : Finset (Facet n d) := univ.filter fun f => a ∈ f.val

/-- The function h of the paper, with natural logarithms. -/
def h (t : ℝ) : ℝ := -t * Real.log t - (1 - t) * Real.log (1 - t)

section bridge
open Exchange Exchange.Faces IncidencePeel Greedy Greedy.Triangles
variable {n d : ℕ}

lemma collapsible_iff {i : DecidableEq (Face (Fin n) d)} {j : DecidableEq (Face (Fin n) (d + 1))}
    {X : Finset (Facet n d)} : Collapsible X ↔ @Peelable _ _ i j Sub X := by
  obtain rfl : j = fun a b => Subtype.instDecidableEq a b := Subsingleton.elim _ _
  constructor
  · intro h
    induction h with
    | nil => exact ⟨∅,.nil⟩
    | @remove X f e hf he sub only _ ih => exact Leaf.prepend (i := ⟨e,he⟩) ⟨hf,sub,only⟩ ih
  · rintro ⟨S,p⟩
    induction p with
    | nil => exact .nil
    | @cons S B i f _ hf free _ ih =>
      have nf : f ∉ B := fun h => free f h hf
      refine .remove (mem_insert_self _ _) i.property hf (fun g hg h => ?_)
        (by rwa [erase_insert nf])
      exact (mem_insert.mp hg).resolve_right fun h' => free g h' h

lemma facetsAt_eq (a : Fin n) (d : ℕ) : facetsAt a d = Exchange.Faces.cone a d := by
  ext f
  simp [facetsAt,Exchange.Faces.cone]

lemma face (hd : d < n) : Nonempty (Face (Fin n) (d + 1)) := by
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := d + 1) (by simpa)
  exact ⟨⟨t,ht⟩⟩

/-- Exchanges give a walk. -/
lemma walk {i : DecidableEq (Face (Fin n) d)} {j : DecidableEq (Face (Fin n) (d + 1))} {k : ℕ}
    {A B : Finset (Facet n d)} (h : @Steps _ _ i j Sub k A B)
    (hA : A.card = (n - 1).choose d ∧ Collapsible A)
    (hB : B.card = (n - 1).choose d ∧ Collapsible B) :
    ∃ w : (exchange n d).Walk ⟨A,hA⟩ ⟨B,hB⟩, w.length ≤ k := by
  obtain rfl : j = fun a b => Subtype.instDecidableEq a b := Subsingleton.elim _ _
  induction h with
  | refl k A => exact ⟨.nil,Nat.zero_le _⟩
  | @step k A B C e _ ih =>
    obtain ⟨_,p,x,hx,y,hy,rfl⟩ := e
    have ne : x ≠ y := fun e => hy (e ▸ hx)
    have hc : (insert y (A.erase x)).card = A.card := by
      rw [card_insert_of_notMem fun h => hy (mem_of_mem_erase h),card_erase_add_one hx]
    obtain ⟨w,hw⟩ := ih ⟨hc.trans hA.1,collapsible_iff.mpr p⟩ hB
    refine ⟨.cons ?_ w,by rw [SimpleGraph.Walk.length_cons]; omega⟩
    have : A \ insert y (A.erase x) = {x} := by
      ext z
      simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
      constructor
      · rintro ⟨h1,h2⟩
        by_contra h3
        exact h2 (.inr ⟨h3,h1⟩)
      · rintro rfl
        exact ⟨hx,fun h => h.elim ne fun h => h.1 rfl⟩
    show (A \ insert y (A.erase x)).card = 1
    rw [this,card_singleton]

/-- A walk is at least as long as the number of facets which have to be replaced. -/
lemma lower {X Y : Hypertree n d} (w : (exchange n d).Walk X Y) :
    (X.val \ Y.val).card ≤ w.length := by
  induction w with
  | nil => simp
  | @cons X Y Z e w ih =>
    have e : (X.val \ Y.val).card = 1 := e
    rw [SimpleGraph.Walk.length_cons]
    calc (X.val \ Z.val).card ≤ (X.val \ Y.val ∪ Y.val \ Z.val).card :=
          card_le_card (sdiff_triangle _ _ _)
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := by omega

lemma hyper_iff {X : Finset (Facet n d)} :
    Hyper X ↔ X.card = (n - 1).choose d ∧ Collapsible X := by
  unfold Hyper
  rw [Fintype.card_fin,and_comm,collapsible_iff]

lemma facetsAt_hypertree (hd : d < n) (a : Fin n) :
    (facetsAt a d).card = (n - 1).choose d ∧ Collapsible (facetsAt a d) := by
  have := face hd
  rw [facetsAt_eq]
  exact hyper_iff.mp (cone_hyper a)

end bridge

/-- The cone of the vertex a, as a hypertree. -/
def cone {n d : ℕ} (hd : d < n) (a : Fin n) : Hypertree n d :=
  ⟨facetsAt a d,facetsAt_hypertree hd a⟩

section proofs
open Exchange Exchange.Faces IncidencePeel Greedy Greedy.Triangles
variable {n d : ℕ}

/-- Short walks between all pairs bound the diameter. -/
lemma diam_le {k : ℕ} (hd : d < n)
    (hw : ∀ X Y : Hypertree n d, ∃ w : (exchange n d).Walk X Y, w.length ≤ k) :
    (exchange n d).Connected ∧ (exchange n d).diam ≤ k := by
  have : Nonempty (Hypertree n d) := ⟨cone hd ⟨0,by omega⟩⟩
  refine ⟨⟨fun X Y => ⟨(hw X Y).choose⟩⟩,?_⟩
  obtain ⟨X,Y,e⟩ := (exchange n d).exists_dist_eq_diam
  obtain ⟨w,hw⟩ := hw X Y
  exact e ▸ (SimpleGraph.dist_le w).trans hw

/-- The distance is determined by a walk of the smallest possible length. -/
lemma dist_eq {X Y : Hypertree n d}
    (hw : ∃ w : (exchange n d).Walk X Y, w.length ≤ (X.val \ Y.val).card) :
    (exchange n d).dist X Y = (X.val \ Y.val).card := by
  obtain ⟨w,hw⟩ := hw
  obtain ⟨v,hv⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨w⟩
  exact le_antisymm ((SimpleGraph.dist_le w).trans hw) (hv ▸ lower v)

lemma triangles_iff {X : Finset (Facet n 2)} :
    Triangles.Hypertree X ↔ X.card = (n - 1).choose 2 ∧ Collapsible X := by
  unfold Triangles.Hypertree
  rw [Fintype.card_fin,and_comm,collapsible_iff,rows_sub]

lemma walk_triangles {r : DecidableEq (Fin n)} {i : DecidableEq (Face (Fin n) 2)}
    {j : DecidableEq (Face (Fin n) 3)} {k : ℕ} {X Y : Hypertree n 2}
    (h : @Steps _ _ i j (H (@rows _ r)) k X.val Y.val) :
    ∃ w : (exchange n 2).Walk X Y, w.length ≤ k := by
  rw [rows_sub] at h
  exact walk h X.property Y.property

/-- The bound of `Triangles.short` in the form s + 2 n - 7, and s + 2 n - 8 for n ≥ 7. -/
lemma bound {n s k : ℕ} (hn : 4 ≤ n) (h : n * k + 6 * (n - 1) ≤ n * (s + 2 * (n - 1))) :
    k ≤ s + 2 * n - 7 ∧ (7 ≤ n → k ≤ s + 2 * n - 8) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1,by omega⟩
  rw [Nat.add_sub_cancel] at h
  constructor
  · by_contra hc
    have hc : s + 2 * (m + 1) ≤ k + 6 := by omega
    nlinarith [Nat.mul_le_mul_left (m + 1) hc]
  · intro h7
    by_contra hc
    have hc : s + 2 * (m + 1) ≤ k + 7 := by omega
    nlinarith [Nat.mul_le_mul_left (m + 1) hc]

end proofs

section theorems
open Exchange Exchange.Faces Greedy Greedy.Triangles
variable {n d : ℕ}

/-- For d = 2 the graph is connected, and the distance of X to a cone is the number of facets of X
which are not in the cone. -/
theorem dimension_two_cone (hn : 3 ≤ n) : (exchange n 2).Connected ∧
    ∀ (X : Hypertree n 2) (a : Fin n),
      (exchange n 2).dist X (cone hn a) = (X.val \ facetsAt a 2).card := by
  refine ⟨(diam_le hn fun X Y => walk_triangles
    (Triangles.connected (triangles_iff.mpr X.property) (triangles_iff.mpr Y.property))).1,
    fun X a => dist_eq ?_⟩
  have := Triangles.cone_steps a _ X.val (triangles_iff.mpr X.property) rfl
  have e : (cone hn a).val = Triangles.cone a := facetsAt_eq a 2
  rw [← e] at this
  convert walk_triangles this

/-- For d = 2 and n ≥ 6 there are two hypertrees without a common facet, so the diameter is at
least s = C(n - 1, 2). -/
theorem dimension_two_lower (hn : 6 ≤ n) : (n - 1).choose 2 ≤ (exchange n 2).diam := by
  have con := (dimension_two_cone (n := n) (by omega)).1
  have := con.nonempty
  obtain ⟨A,B,hA,hB,dis⟩ := Triangles.disjoint_pair (X := Fin n) (by simpa using hn)
  let X : Hypertree n 2 := ⟨A,triangles_iff.mp hA⟩
  let Y : Hypertree n 2 := ⟨B,triangles_iff.mp hB⟩
  obtain ⟨w,hw⟩ := con.exists_walk_length_eq_dist X Y
  have h1 : (X.val \ Y.val).card ≤ w.length := lower w
  have h2 : X.val \ Y.val = X.val := by
    refine sdiff_eq_self_of_disjoint ?_
    convert dis
  rw [h2,X.property.1,hw] at h1
  exact h1.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp con))

/-- For d = 2 the diameter is at most s + 2 n - 7 if n ≥ 4, and at most s + 2 n - 8 if n ≥ 7. -/
theorem dimension_two_upper (hn : 4 ≤ n) :
    (exchange n 2).diam ≤ (n - 1).choose 2 + 2 * n - 7 ∧
    (7 ≤ n → (exchange n 2).diam ≤ (n - 1).choose 2 + 2 * n - 8) := by
  have main : ∀ X Y : Hypertree n 2, ∃ k, (∃ w : (exchange n 2).Walk X Y, w.length ≤ k) ∧
      k ≤ (n - 1).choose 2 + 2 * n - 7 ∧ (7 ≤ n → k ≤ (n - 1).choose 2 + 2 * n - 8) := by
    intro X Y
    obtain ⟨k,st,hk⟩ := Triangles.short (X := Fin n) (by simpa using hn)
      (triangles_iff.mpr X.property) (triangles_iff.mpr Y.property)
    rw [Fintype.card_fin] at hk
    exact ⟨k,walk_triangles st,bound hn hk⟩
  constructor
  · refine (diam_le (by omega) fun X Y => ?_).2
    obtain ⟨k,⟨w,hw⟩,h,_⟩ := main X Y
    exact ⟨w,hw.trans h⟩
  · intro h7
    refine (diam_le (by omega) fun X Y => ?_).2
    obtain ⟨k,⟨w,hw⟩,_,h⟩ := main X Y
    exact ⟨w,hw.trans (h h7)⟩

/-- **Theorem 1 (i).** For d = 2 and n ≥ 3 the graph is connected, the distance of X to a cone is
the number of facets of X which are not in the cone, and for n ≥ 6 the diameter is at least s and
at most s + 2 n - 6, where s = C(n - 1, 2). -/
theorem dimension_two (hn : 3 ≤ n) :
    (exchange n 2).Connected ∧
    (∀ (X : Hypertree n 2) (a : Fin n),
      (exchange n 2).dist X (cone hn a) = (X.val \ facetsAt a 2).card) ∧
    (6 ≤ n → (n - 1).choose 2 ≤ (exchange n 2).diam ∧
      (exchange n 2).diam ≤ (n - 1).choose 2 + 2 * n - 6) := by
  obtain ⟨con,hc⟩ := dimension_two_cone hn
  refine ⟨con,hc,fun h6 => ⟨dimension_two_lower h6,?_⟩⟩
  exact (dimension_two_upper (by omega)).1.trans (by omega)

/-- For n ≤ d + 3 the graph is connected, and the distance of any two hypertrees is the number of
facets in which they differ. -/
theorem few_vertices (hd : d < n) (hn : n ≤ d + 3) : (exchange n d).Connected ∧
    ∀ X Y : Hypertree n d, (exchange n d).dist X Y = (X.val \ Y.val).card := by
  have main : ∀ X Y : Hypertree n d,
      ∃ w : (exchange n d).Walk X Y, w.length ≤ (X.val \ Y.val).card := by
    intro X Y
    obtain ⟨d',hd'⟩ : ∃ d', d + 1 + d' = n := ⟨_,Nat.add_sub_cancel' hd⟩
    have st := few_steps (X := Fin n) (by rwa [Fintype.card_fin]) (by omega)
      (hyper_iff.mpr Y.property).1 (hyper_iff.mpr Y.property).2 _ X.val
      (hyper_iff.mpr X.property).1 (X.property.1.trans Y.property.1.symm) rfl
    convert walk st X.property Y.property
  have : Nonempty (Hypertree n d) := ⟨cone hd ⟨0,by omega⟩⟩
  exact ⟨⟨fun X Y => ⟨(main X Y).choose⟩⟩,fun X Y => dist_eq (main X Y)⟩

/-- There are C(n - 1, d + 1) facets outside a hypertree. -/
lemma diff_le (hd : d < n) (X Y : Hypertree n d) :
    (X.val \ Y.val).card ≤ (n - 1).choose (d + 1) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1,by omega⟩
  have h1 : (X.val \ Y.val).card + Y.val.card ≤ (m + 1).choose (d + 1) := by
    rw [card_sdiff_add_card]
    refine (card_le_univ _).trans ?_
    rw [face_card,Fintype.card_fin]
  have h2 : Y.val.card = m.choose d := Y.property.1
  have h3 := Nat.choose_succ_succ' m d
  show _ ≤ m.choose (d + 1)
  omega

/-- The exact diameter for n ≤ d + 3: it is 0 for n = d + 1, it is 1 for n = d + 2, and it is
n - 1 = d + 2 for n = d + 3 if d ≥ 1. -/
theorem few_vertices_diam (d : ℕ) : (exchange (d + 1) d).diam = 0 ∧
    (exchange (d + 2) d).diam = 1 ∧ (1 ≤ d → (exchange (d + 3) d).diam = d + 2) := by
  have upper : ∀ {n : ℕ}, d < n → n ≤ d + 3 → (exchange n d).diam ≤ (n - 1).choose (d + 1) := by
    intro n hd hn
    obtain ⟨con,dist⟩ := few_vertices hd hn
    have := con.nonempty
    obtain ⟨X,Y,e⟩ := (exchange n d).exists_dist_eq_diam
    rw [← e,dist]
    exact diff_le hd X Y
  have lower : ∀ {n d' : ℕ}, d + 1 + d' = n → d' ≤ 2 → ∀ S T : Finset (Face (Fin n) d'),
      (∀ e, Reach S e) → (∀ e, Reach T e) → Disjoint S T →
      S.card + (n - 1).choose d = n.choose d' → T.card + (n - 1).choose d = n.choose d' →
        T.card ≤ (exchange n d).diam := by
    intro n d' h hd' S T rS rT dis cS cT
    obtain ⟨con,dist⟩ := few_vertices (n := n) (d := d) (by omega) (by omega)
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    have := con.nonempty
    obtain ⟨A,B,hA,hB,hc⟩ := apart (X := Fin n) (by rwa [Fintype.card_fin]) rS rT (by convert dis)
      (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    refine hc.trans ?_
    have h1 := dist ⟨A,hyper_iff.mp hA⟩ ⟨B,hyper_iff.mp hB⟩
    have h2 := SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp con)
      (u := ⟨A,hyper_iff.mp hA⟩) (v := ⟨B,hyper_iff.mp hB⟩)
    rw [h1] at h2
    convert h2
  refine ⟨?_,?_,fun h1 => ?_⟩
  · have := upper (n := d + 1) (by omega) (by omega)
    simpa using this
  · -- two vertices as roots
    refine le_antisymm (by simpa using upper (n := d + 2) (by omega) (by omega)) ?_
    let v : Fin (d + 2) → Face (Fin (d + 2)) 1 := fun i => ⟨{i},card_singleton i⟩
    have := lower (n := d + 2) (d' := 1) (by omega) (by omega) {v ⟨0,by omega⟩} {v ⟨1,by omega⟩}
      (reach_one (mem_singleton_self _)) (reach_one (mem_singleton_self _)) (by simp [v])
    rw [show d + 2 - 1 = d + 1 from rfl] at this
    simp only [card_singleton,Nat.choose_succ_self_right,Nat.choose_one_right] at this
    exact this (by omega) (by omega)
  · -- two spanning trees without a common edge
    refine le_antisymm (by simpa using upper (n := d + 3) (by omega) (by omega)) ?_
    obtain ⟨S,T,cS,cT,dis,rS,rT⟩ := two_trees (X := Fin (d + 3)) (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at cS cT
    have pas : (d + 3).choose 2 = (d + 2) + (d + 2).choose d := by
      have h2 : (d + 3).choose 2 = (d + 2).choose 1 + (d + 2).choose 2 :=
        Nat.choose_succ_succ' (d + 2) 1
      have h3 : (d + 2).choose 2 = (d + 2).choose d := Nat.choose_symm_of_eq_add (by omega)
      rw [Nat.choose_one_right] at h2
      omega
    have := lower (n := d + 3) (d' := 2) (by omega) (by omega) S T rS rT dis
    rw [show d + 3 - 1 = d + 2 from rfl,pas] at this
    have := this (by omega) (by omega)
    omega

/-- **Theorem 1 (ii).** For n ≤ d + 3 the graph is connected with diameter at most s = C(n - 1, d),
and the distance of X to a cone is the number of facets of X which are not in the cone. -/
theorem few_vertices_cone (hd : d < n) (hn : n ≤ d + 3) :
    (exchange n d).Connected ∧ (exchange n d).diam ≤ (n - 1).choose d ∧
    ∀ (X : Hypertree n d) (a : Fin n),
      (exchange n d).dist X (cone hd a) = (X.val \ facetsAt a d).card := by
  obtain ⟨con,dist⟩ := few_vertices hd hn
  have := con.nonempty
  refine ⟨con,?_,fun X a => dist X (cone hd a)⟩
  obtain ⟨X,Y,e⟩ := (exchange n d).exists_dist_eq_diam
  rw [← e,dist]
  exact (card_le_card sdiff_subset).trans X.property.1.le

/-- **Theorem 1 (iii).** For all n and d the cones are in the same component, and this component
has at least C exp (-s h((d + 1) / n)) elements, where C is the number of all collapsible
hypertrees and s = C(n - 1, d). -/
theorem component (hd : d < n) : ∃ 𝒦 : (exchange n d).ConnectedComponent,
    (∀ a : Fin n, cone hd a ∈ 𝒦.supp) ∧
    (Nat.card (Hypertree n d) : ℝ) *
      Real.exp (-((n - 1).choose d * h ((d + 1 : ℝ) / n))) ≤ Nat.card 𝒦.supp := by
  classical
  have := face hd
  let 𝒦 := (exchange n d).connectedComponentMk (cone hd ⟨0,by omega⟩)
  have cones : ∀ a : Fin n, cone hd a ∈ 𝒦.supp := by
    intro a
    obtain ⟨l,hl⟩ := cone_steps (d := d) a (⟨0,by omega⟩ : Fin n)
    have e : ∀ a, Exchange.Faces.cone a d = (cone hd a).val := fun a => (facetsAt_eq a d).symm
    rw [e,e] at hl
    obtain ⟨w,_⟩ := walk hl (cone hd a).property (cone hd ⟨0,by omega⟩).property
    exact SimpleGraph.ConnectedComponent.sound ⟨w⟩
  refine ⟨𝒦,cones,?_⟩
  rcases Nat.lt_or_ge (d + 1) n with lt | ge
  · let 𝒦' : Finset (Finset (Face (Fin n) (d + 1))) :=
      (univ.filter fun X : Hypertree n d => X ∈ 𝒦.supp).image Subtype.val
    have size : 𝒦'.card ≤ Nat.card 𝒦.supp := by
      refine card_image_le.trans (Nat.subtype_card _ fun X => ?_).symm.le
      simp
    have all : Nat.card (Hypertree n d) = (univ.filter (Hyper (X := Fin n) (d := d))).card :=
      Nat.subtype_card _ fun X => by simp [hyper_iff]
    have main := large (X := Fin n) (d := d) (by simpa using lt) 𝒦' (fun a φ c => by
      -- a set with such a certificate is joined to a cone
      have hy := hyper_iff.mp (Hyper.of_cert c)
      have st := star_steps c
      rw [← facetsAt_eq a d] at st
      obtain ⟨w,_⟩ := walk st hy (cone hd a).property
      exact mem_image.mpr ⟨⟨_,hy⟩,mem_filter.mpr ⟨mem_univ _,
        (SimpleGraph.ConnectedComponent.sound ⟨w⟩).trans (cones a)⟩,rfl⟩) rfl
    rw [Fintype.card_fin] at main
    rw [all]
    refine le_trans (le_of_eq ?_) (main.trans (Nat.cast_le.mpr size))
    congr 2
    unfold h
    push_cast
    ring
  · -- there is only one facet
    obtain rfl : n = d + 1 := by omega
    have con := (few_vertices hd (by omega)).1
    have all : Nat.card 𝒦.supp = Nat.card (Hypertree (d + 1) d) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun X =>
        SimpleGraph.ConnectedComponent.sound (con.preconnected X _))
    have one : ((d : ℝ) + 1) / ((d + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      exact div_self (by positivity)
    rw [all,one]
    simp [h]

end theorems

end ExchangeGraph
