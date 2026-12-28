/- SPDX-License-Identifier: Apache-2.0 -/
import Exchange
import Packing
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Powerset

/-! The exchange graph of collapsible hypertrees of dimension two is connected. -/
noncomputable section
namespace Exchange.Triangles
open Finset IncidencePeel Greedy Greedy.Triangles Function
open scoped Classical
variable {X : Type} [Fintype X] {Z : Finset (Face X 2)} {φ : Face X 2 → Face X 3} {a x y : X}

abbrev edge (h : x ≠ y) : Face X 2 := ⟨{x,y},card_pair h⟩

omit [Fintype X] in
lemma inc {p : Face X 2} {f : Face X 3} : H rows p f ↔ p.val ⊆ f.val := mem

omit [Fintype X] in
lemma sides (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y) {p : Face X 2} (h : p.val ⊆ {a,x,y}) :
    p = edge ax ∨ p = edge ay ∨ p = edge xy := by
  obtain ⟨u,v,uv,e⟩ := card_eq_two.mp p.property
  have hu : u ∈ ({a,x,y} : Finset X) := h (by simp [e])
  have hv : v ∈ ({a,x,y} : Finset X) := h (by simp [e])
  simp only [mem_insert,mem_singleton] at hu hv
  have sw : ∀ s t : X, ({s,t} : Finset X) = {t,s} := fun s t => pair_comm s t
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact (uv rfl).elim
    | exact .inl (Subtype.ext e)
    | exact .inl (Subtype.ext (e.trans (sw _ _)))
    | exact .inr (.inl (Subtype.ext e))
    | exact .inr (.inl (Subtype.ext (e.trans (sw _ _))))
    | exact .inr (.inr (Subtype.ext e))
    | exact .inr (.inr (Subtype.ext (e.trans (sw _ _))))

/-- Two vertices are joined by a root. -/
def Join (Z : Finset (Face X 2)) (x y : X) : Prop := ∃ p ∈ Z, p.val = {x,y}

/-- The roots of a certificate connect all vertices. -/
lemma linked (c : Cert (H rows) Z φ) (p : Face X 2) :
    ∀ x ∈ p.val, ∀ y ∈ p.val, Relation.ReflTransGen (Join Z) x y := by
  refine c.closed (fun p => ∀ x ∈ p.val, ∀ y ∈ p.val, Relation.ReflTransGen (Join Z) x y)
    ?_ ?_ p
  · intro p hp x hx y hy
    by_cases h : x = y
    · exact h ▸ .refl
    refine .single ⟨p,hp,(eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      ?_).symm⟩
    rw [p.property,card_pair h]
  · intro p _ hp ih x hx y hy
    by_cases h : x = y
    · exact h ▸ .refl
    have sub := inc.mp hp
    obtain ⟨w,hw,nw⟩ : ∃ w ∈ (φ p).val, w ∉ p.val :=
      exists_mem_notMem_of_card_lt_card (by rw [p.property,(φ p).property]; decide)
    have xw : x ≠ w := fun e => nw (e ▸ hx)
    have wy : w ≠ y := fun e => nw (e ▸ hy)
    have one := ih (edge xw) (inc.mpr (insert_subset (sub hx) (singleton_subset_iff.mpr hw)))
      (fun e => nw (e ▸ by simp)) x (by simp) w (by simp)
    have two := ih (edge wy) (inc.mpr (insert_subset hw (singleton_subset_iff.mpr (sub hy))))
      (fun e => nw (e ▸ by simp)) w (by simp) y (by simp)
    exact one.trans two

/-- The edges at a vertex. -/
def star (a : X) : Finset (Face X 2) := univ.filter fun p => a ∈ p.val

lemma star_card (a : X) : (star a).card = Fintype.card X - 1 := by
  rw [← card_univ,← card_erase_of_mem (mem_univ a),← card_attach (s := univ.erase a)]
  symm
  refine card_bij (fun v _ => edge (ne_of_mem_erase v.property).symm) ?_ ?_ ?_
  · intro v _
    simp [star]
  · intro u _ v _ h
    have h : ({a,u.val} : Finset X) = {a,v.val} := congrArg Subtype.val h
    have : u.val ∈ ({a,v.val} : Finset X) := h ▸ by simp
    rcases mem_insert.mp this with h | h
    · exact (ne_of_mem_erase u.property h).elim
    · exact Subtype.ext (mem_singleton.mp h)
  · intro p hp
    have ap : a ∈ p.val := (mem_filter.mp hp).2
    obtain ⟨t,ht⟩ := card_eq_one.mp (show (p.val.erase a).card = 1 by
      rw [card_erase_of_mem ap,p.property])
    have tm : t ∈ p.val.erase a := ht ▸ mem_singleton_self t
    exact ⟨⟨t,mem_erase.mpr ⟨ne_of_mem_erase tm,mem_univ _⟩⟩,mem_attach _ _,
      Subtype.ext ((congrArg (insert a) ht).symm.trans (insert_erase ap))⟩

lemma rest_card (a : X) : (star a)ᶜ.card = (Fintype.card X - 1).choose 2 := by
  have pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨a⟩
  have all : Fintype.card (Face X 2) = (Fintype.card X).choose 2 := by
    rw [← card_univ (α := X),← size 2 (univ : Finset X),← card_univ]
    exact congrArg card (by ext p; simp [mem])
  rw [card_compl,star_card,all]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hk,Nat.succ_eq_add_one,Nat.choose_succ_succ' k 1]
  simp

/-- If some edge at a is not a root, then one more edge at a can be made a root. -/
lemma turn (c : Cert (H rows) Z φ) (h : ¬ star a ⊆ Z) :
    ∃ (x y : X) (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y),
      edge ax ∈ Z ∧ edge xy ∈ Z ∧ edge ay ∉ Z := by
  obtain ⟨p,hp,np⟩ := not_subset.mp h
  have ap : a ∈ p.val := (mem_filter.mp hp).2
  obtain ⟨t,ht⟩ := card_eq_one.mp (show (p.val.erase a).card = 1 by
    rw [card_erase_of_mem ap,p.property])
  have e : p.val = {a,t} := by rw [← insert_erase ap,ht]
  have path := linked c p a ap t (by simp [e])
  let P : X → Prop := fun v => v = a ∨ Join Z a v
  have last : ¬ P t := by
    rintro (rfl | ⟨q,hq,eq⟩)
    · have := p.property
      rw [e] at this
      simp at this
    · exact np ((Subtype.ext (eq.trans e.symm) : q = p) ▸ hq)
  obtain ⟨x,y,px,py,q,hq,eq⟩ : ∃ x y, P x ∧ ¬ P y ∧ Join Z x y := by
    clear ht e ap
    induction path with
    | refl => exact (last (.inl rfl)).elim
    | @tail u v _ s ih =>
      by_cases hu : P u
      · exact ⟨u,v,hu,last,s⟩
      · exact ih hu
  have ay : a ≠ y := fun h => py (.inl h.symm)
  have ax : a ≠ x := by
    rintro rfl
    exact py (.inr ⟨q,hq,eq⟩)
  have xy : x ≠ y := by rintro rfl; exact py px
  obtain ⟨r,hr,er⟩ := px.resolve_left ax.symm
  exact ⟨x,y,ax,ay,xy,(Subtype.ext er : r = edge ax) ▸ hr,(Subtype.ext eq : q = edge xy) ▸ hq,
    fun h => py (.inr ⟨_,h,rfl⟩)⟩

/-- At most one exchange is needed to obtain one more root at a. -/
lemma improve (c : Cert (H rows) Z φ) (h : ¬ star a ⊆ Z) :
    ∃ Z' φ', Cert (H rows) Z' φ' ∧ Z'.card = Z.card ∧
      (star a \ Z').card + 1 = (star a \ Z).card ∧ Steps (H rows) 1 (fam Z φ) (fam Z' φ') := by
  obtain ⟨x,y,ax,ay,xy,hax,hxy,hay⟩ := turn c h
  let f : Face X 3 := ⟨{a,x,y},card_eq_three.mpr ⟨a,x,y,ax,ay,xy,rfl⟩⟩
  have iay : H rows (edge ay) f := inc.mpr (by simp [f])
  have ixy : H rows (edge xy) f := inc.mpr (by simp [f])
  have c1 : Cert (H rows) Z (update φ (edge ay) f) := by
    refine c.update hay iay fun j hj nj => .root ?_
    rcases sides ax ay xy (inc.mp hj) with rfl | rfl | rfl
    · exact hax
    · exact (nj rfl).elim
    · exact hxy
  have s := c.steps hay c1
  set φ1 := update φ (edge ay) f with hφ1
  have ne : edge ay ≠ edge xy := by
    intro h
    have h : ({a,y} : Finset X) = {x,y} := congrArg Subtype.val h
    have : a ∈ ({x,y} : Finset X) := h ▸ by simp
    simp [ax,ay] at this
  have ne' : edge ax ≠ edge xy := by
    intro h
    have h : ({a,x} : Finset X) = {x,y} := congrArg Subtype.val h
    have : a ∈ ({x,y} : Finset X) := h ▸ by simp
    simp [ax,ay] at this
  let Z' := insert (edge ay) (Z.erase (edge xy))
  let φ2 := update φ1 (edge xy) f
  have out : edge xy ∉ Z' := by simp [Z',ne.symm]
  have base : Act (H rows) Z' φ2 (edge xy) := by
    refine .step out (by simpa [φ2] using ixy) fun j hj nj => .root ?_
    rw [show φ2 (edge xy) = f from update_self ..] at hj
    rcases sides ax ay xy (inc.mp hj) with rfl | rfl | rfl
    · exact mem_insert_of_mem (mem_erase.mpr ⟨ne',hax⟩)
    · exact mem_insert_self _ _
    · exact (nj rfl).elim
  have c2 : Cert (H rows) Z' φ2 := by
    refine c1.closed _ (fun i hi => ?_) fun i hi hf ih => ?_
    · by_cases e : i = edge xy
      · exact e ▸ base
      · exact .root (mem_insert_of_mem (mem_erase.mpr ⟨e,hi⟩))
    · by_cases e : i = edge ay
      · exact .root (e ▸ mem_insert_self _ _)
      · have n : i ≠ edge xy := fun h => hi (h ▸ hxy)
        have eq : φ2 i = φ1 i := update_of_ne n _ _
        refine .step ?_ (by rwa [eq]) (by rwa [eq])
        simp [Z',e,hi]
  have eq : fam Z φ1 = fam Z' φ2 := by
    ext d
    simp only [fam,mem_image,mem_compl]
    constructor
    · rintro ⟨j,hj,rfl⟩
      by_cases e : j = edge ay
      · exact ⟨edge xy,out,by rw [e]; simp [φ2,hφ1]⟩
      · have n : j ≠ edge xy := fun h => hj (h ▸ hxy)
        exact ⟨j,by simp [Z',e,hj],update_of_ne n _ _⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases e : j = edge xy
      · exact ⟨edge ay,hay,by rw [e]; simp [φ2,hφ1]⟩
      · refine ⟨j,fun h => hj (mem_insert_of_mem (mem_erase.mpr ⟨e,h⟩)),?_⟩
        exact (update_of_ne e _ _).symm
  refine ⟨Z',φ2,c2,?_,?_,eq ▸ s⟩
  · rw [card_insert_of_notMem (fun h => hay (mem_of_mem_erase h)),card_erase_of_mem hxy]
    have := card_pos.mpr ⟨_,hxy⟩
    omega
  · have mem1 : edge ay ∈ star a \ Z := by simp [star,hay]
    have : star a \ Z' = (star a \ Z).erase (edge ay) := by
      ext p
      have : p = edge xy → p ∉ star a := by
        rintro rfl
        simp [star,ax,ay]
      simp only [Z',mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [this,card_erase_of_mem mem1]
    have := card_pos.mpr ⟨_,mem1⟩
    omega

/-- Reach a certificate whose roots are the edges at a. -/
lemma normalize (a : X) (k : ℕ) : ∀ (Z : Finset (Face X 2)) (φ : Face X 2 → Face X 3),
    Cert (H rows) Z φ → Z.card = Fintype.card X - 1 → (star a \ Z).card = k →
      ∃ φ', Cert (H rows) (star a) φ' ∧ Steps (H rows) k (fam Z φ) (fam (star a) φ') := by
  induction k with
  | zero =>
    intro Z φ c hz h
    have sub : star a ⊆ Z := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    have eq : star a = Z := eq_of_subset_of_card_le sub (hz.trans (star_card a).symm).le
    exact ⟨φ,eq ▸ c,eq ▸ .refl _ _⟩
  | succ k ih =>
    intro Z φ c hz h
    have no : ¬ star a ⊆ Z := by
      intro sub
      rw [sdiff_eq_empty_iff_subset.mpr sub] at h
      simp at h
    obtain ⟨Z',φ',c',e,d,s⟩ := improve c no
    obtain ⟨φ2,c2,s2⟩ := ih Z' φ' c' (e.trans hz) (by omega)
    exact ⟨φ2,c2,Nat.add_comm 1 k ▸ s.trans s2⟩

/-- A collapsible hypertree of dimension two: triangles that can be removed one after the other,
each through an edge in no other remaining triangle, as many as in a cone. -/
def Hypertree (A : Finset (Face X 3)) : Prop :=
  Peelable (H rows) A ∧ A.card = (Fintype.card X - 1).choose 2

lemma Hypertree.cert {A : Finset (Face X 3)} (h : Hypertree A) (ne : A.Nonempty) (a : X) :
    ∃ φ, Cert (H rows) (star a) φ ∧
      Steps (H rows) (Fintype.card X - 1) A (fam (star a) φ) := by
  obtain ⟨⟨S,p⟩,hc⟩ := h
  have : Nonempty (Face X 3) := ⟨ne.choose⟩
  have : Nonempty X := ⟨a⟩
  obtain ⟨φ,c,rfl⟩ := exists_cert p
  have all : Fintype.card (Face X 2) = (Fintype.card X).choose 2 := by
    rw [← card_univ (α := X),← size 2 (univ : Finset X),← card_univ]
    exact congrArg card (by ext p; simp [mem])
  have pos : 0 < Fintype.card X := Fintype.card_pos
  have pas : (Fintype.card X).choose 2 = (Fintype.card X - 1) + (Fintype.card X - 1).choose 2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hk,Nat.succ_eq_add_one,Nat.choose_succ_succ' k 1]
    simp
  have hz : Sᶜ.card = Fintype.card X - 1 := by
    rw [card_compl,p.size,hc,all]
    omega
  obtain ⟨φ',c',s⟩ := normalize a _ _ φ c hz rfl
  exact ⟨φ',c',s.mono ((card_le_card sdiff_subset).trans (star_card a).le)⟩

/-- All triangles which contain a. -/
def cone (a : X) : Finset (Face X 3) := univ.filter fun f => a ∈ f.val

/-- The cone is a collapsible hypertree. -/
theorem cone_hypertree [Nonempty (Face X 3)] (a : X) : Hypertree (cone a) := by
  let φ : Face X 2 → Face X 3 := fun p =>
    if h : a ∈ p.val then Classical.arbitrary _
    else ⟨insert a p.val,by rw [card_insert_of_notMem h,p.property]⟩
  have val : ∀ p, a ∉ p.val → (φ p).val = insert a p.val := fun p h => by simp [φ,h]
  have out : ∀ p : Face X 2, p ∉ star a ↔ a ∉ p.val := fun p => by simp [star]
  have c : Cert (H rows) (star a) φ := by
    intro p
    by_cases h : p ∈ star a
    · exact .root h
    have hp := (out p).mp h
    refine .step h (inc.mpr (by rw [val p hp]; exact subset_insert _ _)) fun j hj nj => .root ?_
    by_contra hn
    have sub := inc.mp hj
    rw [val p hp,subset_insert_iff_of_notMem ((out j).mp hn)] at sub
    exact nj (Subtype.ext (eq_of_subset_of_card_le sub (by rw [p.property,j.property])))
  have eq : fam (star a) φ = cone a := by
    ext f
    simp only [fam,mem_image,mem_compl,cone,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [val p ((out p).mp hp)]
      exact mem_insert_self _ _
    · intro hf
      have h : a ∉ f.val.erase a := notMem_erase _ _
      refine ⟨⟨f.val.erase a,by rw [card_erase_of_mem hf,f.property]⟩,(out _).mpr h,Subtype.ext ?_⟩
      rw [val _ h]
      exact insert_erase hf
  exact eq ▸ ⟨⟨_,c.peel⟩,c.peel.size.symm.trans (rest_card a)⟩

/-- **Connectivity.** Any two collapsible hypertrees of dimension two on X are joined by a
sequence of exchanges of one triangle, through collapsible hypertrees. -/
theorem connected {A B : Finset (Face X 3)} (hA : Hypertree A) (hB : Hypertree B) :
    Steps (H rows) ((Fintype.card X - 1).choose 2 + 2 * (Fintype.card X - 1)) A B := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · have : B = ∅ := card_eq_zero.mp (hB.2.trans (hA.2.symm.trans card_empty))
    exact this ▸ .refl _ _
  have ne' : B.Nonempty := card_pos.mp (hB.2.trans hA.2.symm ▸ card_pos.mpr ne)
  obtain ⟨a⟩ : Nonempty X := 
    ⟨(card_pos.mp (show 0 < ne.choose.val.card by rw [ne.choose.property]; decide)).choose⟩
  obtain ⟨φ,c,s⟩ := hA.cert ne a
  obtain ⟨ψ,d,t⟩ := hB.cert ne' a
  have le : (((star a)ᶜ).filter fun i => φ i ≠ ψ i).card ≤ (Fintype.card X - 1).choose 2 :=
    (card_filter_le _ _).trans (rest_card a).le
  exact ((s.trans ((c.sweep d).mono le)).trans t.symm).mono (by omega)

/-- Exchanges stay inside the set of collapsible hypertrees. -/
theorem Hypertree.exchange {A B : Finset (Face X 3)} (hA : Hypertree A) (h : Exch (H rows) A B) :
    Hypertree B := by
  obtain ⟨_,p,x,hx,y,hy,rfl⟩ := h
  refine ⟨p,?_⟩
  rw [card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)),card_erase_of_mem hx,← hA.2]
  have := card_pos.mpr ⟨x,hx⟩
  omega

end Exchange.Triangles
