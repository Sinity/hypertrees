/- SPDX-License-Identifier: Apache-2.0 -/
import Dense
import Packing
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Maximal peelable triangle families have (1/2 - o(1)) n^2 members. -/
noncomputable section
namespace Greedy.Triangles
open Finset IncidencePeel
open scoped Classical
variable {X : Type}

abbrev tri (x y z : ℕ → X) (k : ℕ) : Finset X := {x k,y k,z k}

/-- The events of an ordered packing in terms of vertices. The sides are xz and yz. -/
structure Listed (A : Finset (Face X 3)) (V : Finset (Face X 2)) (m : ℕ) (T : Finset (Face X 3))
    (x y z : ℕ → X) : Prop where
  ne : ∀ k < m, x k ≠ y k ∧ x k ≠ z k ∧ y k ≠ z k
  cov : ∀ p : Face X 2, p ∈ V ↔ ∃ k < m, p.val ⊆ tri x y z k
  once : ∀ i < m, ∀ j < m, ∀ p : Face X 2, p.val ⊆ tri x y z i → p.val ⊆ tri x y z j → i = j
  comp : ∀ k < m, ∀ q ∈ A, (({x k,z k} : Finset X) ⊆ q.val ∨ ({y k,z k} : Finset X) ⊆ q.val) →
    (∀ p ∈ rows q, p.val = {x k,z k} ∨ p.val = {y k,z k} ∨ ∃ i < k, p.val ⊆ tri x y z i) → q ∈ T

lemma split {e : Face X 3} {a b : Face X 2} (ha : a ∈ rows e) (hb : b ∈ rows e) (ne : a ≠ b) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ a.val = {u,w} ∧ b.val = {v,w} ∧ e.val = {u,v,w} := by
  have ha := mem.mp ha
  have hb := mem.mp hb
  have ne' : a.val ≠ b.val := fun h => ne (Subtype.ext h)
  obtain ⟨p,q,pq,ea⟩ := card_eq_two.mp a.property
  obtain ⟨w,hwa,hwb⟩ : ∃ w ∈ a.val, w ∈ b.val := by
    by_contra h
    push Not at h
    have d : Disjoint a.val b.val := disjoint_left.mpr h
    have := card_le_card (union_subset ha hb)
    rw [card_union_of_disjoint d,a.property,b.property,e.property] at this
    omega
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (a.val.erase w).card = 1 by
    rw [card_erase_of_mem hwa,a.property])
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (b.val.erase w).card = 1 by
    rw [card_erase_of_mem hwb,b.property])
  have uw : u ≠ w := (mem_erase.mp (hu ▸ mem_singleton_self u : u ∈ a.val.erase w)).1
  have vw : v ≠ w := (mem_erase.mp (hv ▸ mem_singleton_self v : v ∈ b.val.erase w)).1
  have a' : a.val = {u,w} := by rw [← insert_erase hwa,hu,pair_comm]
  have b' : b.val = {v,w} := by rw [← insert_erase hwb,hv,pair_comm]
  have uv : u ≠ v := by rintro rfl; exact ne' (a'.trans b'.symm)
  refine ⟨u,v,w,uv,uw,vw,a',b',(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ha (by simp [a'])
    · exact hb (by simp [b'])
    · exact ha hwa
  · rw [e.property,card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩]

lemma listed [Nonempty X] {A : Finset (Face X 3)} {V m T} (o : Ordered rows A V m T) :
    ∃ x y z, Listed A V m T x y z := by
  induction o with
  | nil =>
    let c : ℕ → X := fun _ => Classical.arbitrary X
    exact ⟨c,c,c,by simp,by simp,by simp,by simp⟩
  | @add V m T e a b c _ eq ab _ _ sep ih =>
    obtain ⟨x,y,z,h⟩ := ih
    have ha : a ∈ rows e := by simp [eq]
    have hb : b ∈ rows e := by simp [eq]
    obtain ⟨u,v,w,uv,uw,vw,ea,eb,ee⟩ := split ha hb ab
    let x' := Function.update x m u
    let y' := Function.update y m v
    let z' := Function.update z m w
    have old : ∀ i < m, x' i = x i ∧ y' i = y i ∧ z' i = z i := fun i hi => by
      simp [x',y',z',hi.ne]
    have new : x' m = u ∧ y' m = v ∧ z' m = w := by simp [x',y',z']
    have told : ∀ i < m, tri x' y' z' i = tri x y z i := fun i hi => by
      obtain ⟨h1,h2,h3⟩ := old i hi; simp only [tri,h1,h2,h3]
    have tnew : tri x' y' z' m = e.val := by
      obtain ⟨h1,h2,h3⟩ := new; simp only [tri,h1,h2,h3,ee]
    refine ⟨x',y',z',?_,?_,?_,?_⟩
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · obtain ⟨h1,h2,h3⟩ := old k hk; rw [h1,h2,h3]; exact h.ne k hk
      · obtain ⟨h1,h2,h3⟩ := new; rw [h1,h2,h3]; exact ⟨uv,uw,vw⟩
    · intro p
      rw [mem_union,h.cov]
      constructor
      · rintro (hp | ⟨k,hk,hp⟩)
        · exact ⟨m,Nat.lt_succ_self _,tnew ▸ mem.mp hp⟩
        · exact ⟨k,hk.trans (Nat.lt_succ_self _),told k hk ▸ hp⟩
      · rintro ⟨k,hk,hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Or.inr ⟨k,hk,told k hk ▸ hp⟩
        · exact Or.inl (mem.mpr (tnew ▸ hp))
    · intro i hi j hj p pi pj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h.once i hi j hj p (told i hi ▸ pi) (told j hj ▸ pj)
      · exact (sep p (mem.mpr (tnew ▸ pj)) ((h.cov p).mpr ⟨i,hi,told i hi ▸ pi⟩)).elim
      · exact (sep p (mem.mpr (tnew ▸ pi)) ((h.cov p).mpr ⟨j,hj,told j hj ▸ pj⟩)).elim
      · rfl
    · intro k hk q hq side all
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · obtain ⟨h1,h2,h3⟩ := old k hk
        rw [h1,h2,h3] at side
        refine mem_union_left _ (mem_union_left _ (h.comp k hk q hq side fun p hp => ?_))
        have := all p hp
        rw [h1,h2,h3] at this
        rcases this with s | s | ⟨i,hi,s⟩
        · exact Or.inl s
        · exact Or.inr (Or.inl s)
        · exact Or.inr (Or.inr ⟨i,hi,told i (hi.trans hk) ▸ s⟩)
      · obtain ⟨h1,h2,h3⟩ := new
        rw [h1,h2,h3,← ea,← eb] at side
        have sub : rows q ⊆ insert a (insert b V) := by
          intro p hp
          have := all p hp
          rw [h1,h2,h3,← ea,← eb] at this
          rcases this with s | s | ⟨i,hi,s⟩
          · exact mem_insert.mpr (Or.inl (Subtype.ext s))
          · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (Subtype.ext s)))
          · exact mem_insert_of_mem (mem_insert_of_mem ((h.cov p).mpr ⟨i,hi,told i hi ▸ s⟩))
        rcases side with s | s
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq,mem.mpr s,sub⟩))
        · refine mem_union_right _ (mem_filter.mpr ⟨hq,mem.mpr s,sub.trans ?_⟩)
          rw [insert_comm]

lemma pairs {u v w : X} {p : Face X 2} (h : p.val ⊆ {u,v,w}) :
    p.val = {u,v} ∨ p.val = {u,w} ∨ p.val = {v,w} := by
  obtain ⟨s,t,ne,e⟩ := card_eq_two.mp p.property
  have hs : s ∈ ({u,v,w} : Finset X) := h (by simp [e])
  have ht : t ∈ ({u,v,w} : Finset X) := h (by simp [e])
  simp only [mem_insert,mem_singleton] at hs ht
  rw [e]
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | simp [pair_comm]

variable {A : Finset (Face X 3)} {V : Finset (Face X 2)} {m : ℕ} {T : Finset (Face X 3)}
  {x y z : ℕ → X}

lemma Listed.unique (h : Listed A V m T x y z) : Dense.Once m x y z := by
  have key : ∀ i < m, ∀ j < m, ∀ u v, u ≠ v → u ∈ tri x y z i → v ∈ tri x y z i →
      u ∈ tri x y z j → v ∈ tri x y z j → i = j := by
    intro i hi j hj u v ne a b c d
    exact h.once i hi j hj ⟨{u,v},card_pair ne⟩ (insert_subset a (singleton_subset_iff.mpr b))
      (insert_subset c (singleton_subset_iff.mpr d))
  refine ⟨fun k hk => (h.ne k hk).2.2,?_,?_,?_⟩
  · intro i hi j hj a b
    exact key i hi j hj (x i) (y i) (h.ne i hi).1 (by simp) (by simp) (by simp [a]) (by simp [b])
  · intro i hi j hj a b
    exact key i hi j hj (x i) (z i) (h.ne i hi).2.1 (by simp) (by simp) (by simp [a]) (by simp [b])
  · intro i hi j hj e
    rcases Sym2.eq_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩ <;>
    exact key i hi j hj (y i) (z i) (h.ne i hi).2.2 (by simp) (by simp) (by simp [a]) (by simp [b])

variable [Fintype X]

lemma Listed.mem_hit (h : Listed (faces 3 univ) V m T x y z) {p : X × X × X}
    (hp : p ∈ Dense.hits m x y z) : ∃ q ∈ T, q.val = {p.1,p.2.1,p.2.2} := by
  obtain ⟨u,v,w⟩ := p
  obtain ⟨-,i,j,ij,jm,xi,xj,yi,zj,vw,k,km,side⟩ := mem_filter.mp hp
  dsimp only at xi xj yi zj vw side ⊢
  have uv : u ≠ v := by rw [← xi,← yi]; exact (h.ne i (ij.trans jm)).1
  have uw : u ≠ w := by rw [← xj,← zj]; exact (h.ne j jm).2.1
  have side' : ({v,w} : Finset X) = {y k,z k} := by
    rcases side with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
    · rw [a,b,pair_comm]
  let q : Face X 3 := ⟨{u,v,w},card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩⟩
  refine ⟨q,?_,rfl⟩
  have hq : q ∈ faces 3 univ := mem.mpr (subset_univ _)
  have uvi : ({u,v} : Finset X) ⊆ tri x y z i := by
    rw [← xi,← yi]; intro t; simp only [tri,mem_insert,mem_singleton]; tauto
  have uwj : ({u,w} : Finset X) = {x j,z j} := by rw [xj,zj]
  have vwk : ({v,w} : Finset X) ⊆ tri x y z k := by rw [side']; exact subset_insert _ _
  rcases lt_or_ge j k with jk | kj
  · refine h.comp k km q hq (Or.inr ?_) fun p hp => ?_
    · rw [← side']; exact subset_insert _ _
    rcases pairs (mem.mp hp) with e | e | e
    · exact Or.inr (Or.inr ⟨i,ij.trans jk,e ▸ uvi⟩)
    · refine Or.inr (Or.inr ⟨j,jk,?_⟩)
      rw [e,uwj]; intro t; simp only [tri,mem_insert,mem_singleton]; tauto
    · exact Or.inr (Or.inl (e.trans side'))
  · refine h.comp j jm q hq (Or.inl ?_) fun p hp => ?_
    · rw [← uwj]; intro t; simp only [q,mem_insert,mem_singleton]; tauto
    rcases pairs (mem.mp hp) with e | e | e
    · exact Or.inr (Or.inr ⟨i,ij,e ▸ uvi⟩)
    · exact Or.inl (e.trans uwj)
    · rcases kj.lt_or_eq with kj | rfl
      · exact Or.inr (Or.inr ⟨k,kj,e ▸ vwk⟩)
      · exact Or.inr (Or.inl (e.trans side'))

lemma Listed.hits_le (h : Listed (faces 3 univ) V m T x y z) :
    #(Dense.hits m x y z) ≤ 27 * #T := by
  have step := card_le_mul_card_image_of_maps_to
    (s := Dense.hits m x y z) (t := T.image (fun q => q.val))
    (f := fun p => ({p.1,p.2.1,p.2.2} : Finset X))
    (fun p hp => by obtain ⟨q,hq,e⟩ := h.mem_hit hp; exact mem_image.mpr ⟨q,hq,e⟩) 27 ?_
  · exact step.trans (Nat.mul_le_mul_left _ card_image_le)
  intro b hb
  obtain ⟨q,_,rfl⟩ := mem_image.mp hb
  have sub : {p ∈ Dense.hits m x y z | ({p.1,p.2.1,p.2.2} : Finset X) = q.val} ⊆
      q.val ×ˢ q.val ×ˢ q.val := by
    intro p hp
    have e := (mem_filter.mp hp).2
    simp only [mem_product,← e]
    simp
  have := card_le_card sub
  rwa [card_product,card_product,q.property] at this

lemma pivots {S : Finset (Face X 2)} {B : Finset (Face X 3)} (p : Peel (H rows) S B) :
    #B ≤ (Fintype.card X).choose 2 := by
  rw [← p.size,← card_univ,← size]
  exact card_le_card fun q _ => mem.mpr (subset_univ _)

/-- Every maximal peelable family of triangles on n vertices has at least
n(n-1)/2 - o(n²) members, uniformly in the family. -/
theorem lower {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (X : Type) [Fintype X],
    N ≤ Fintype.card X → ∀ B : Finset (Face X 3), Terminal rows B →
      ((Fintype.card X).choose 2 : ℝ) - η * (Fintype.card X)^2 ≤ #B := by
  obtain ⟨c,hc,N,dense⟩ := Dense.dense (η := min (η/8) 1) (by positivity)
  set K := ⌈4/η⌉₊ + 3 with eK
  refine ⟨max N (max (K+2) (⌈54*K/c⌉₊+1)),?_⟩
  intro X _ hN B term
  have h₁ : N ≤ Fintype.card X := (le_max_left _ _).trans hN
  have h₂ : K+2 ≤ Fintype.card X := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have h₃ : ⌈54*K/c⌉₊+1 ≤ Fintype.card X := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨V,m,T,ord,hT,hB⟩ := triangle_reduction univ mem_univ (K := K) (by omega)
    (by rwa [card_univ]) term
  rw [card_univ] at hB
  obtain ⟨x,y,z,l⟩ := listed ord
  set n : ℝ := (Fintype.card X : ℝ) with en
  have posn : 0 < n := by rw [en]; exact_mod_cast (show 0 < Fintype.card X by omega)
  have mn : (m : ℝ) ≤ n^2 := by
    have : #(range m) ≤ #(univ : Finset (X × X)) := by
      refine card_le_card_of_injOn (fun k => (x k,y k)) (fun _ _ => mem_univ _) ?_
      intro i hi j hj e
      exact l.unique.xy i (mem_range.mp hi) j (mem_range.mp hj) (Prod.ext_iff.mp e).1
        (Prod.ext_iff.mp e).2
    rw [card_range,card_univ,Fintype.card_prod] at this
    rw [pow_two,en]; exact_mod_cast this
  have few : (m : ℝ) < η/8 * n^2 := by
    by_contra h
    have h : min (η/8) 1 * n^2 ≤ m := by
      refine le_trans ?_ (not_lt.mp h)
      gcongr; exact min_le_left _ _
    have d := dense X m x y z h₁ l.unique h
    have u : (#(Dense.hits m x y z) : ℝ) ≤ 27 * (2*K*m) := by
      exact_mod_cast l.hits_le.trans (Nat.mul_le_mul_left _ hT)
    have big : 54*K/c < n := by
      have h : ((⌈54*K/c⌉₊ + 1 : ℕ) : ℝ) ≤ n := by rw [en]; exact Nat.cast_le.mpr h₃
      rw [Nat.cast_add,Nat.cast_one] at h
      linarith [Nat.le_ceil (54*K/c : ℝ)]
    rw [div_lt_iff₀ hc] at big
    have : c * n^3 ≤ 54 * K * n^2 := by
      calc c * n^3 ≤ 27 * (2*K*m) := d.trans u
        _ = 54 * K * m := by ring
        _ ≤ _ := by gcongr
    nlinarith [pow_pos posn 2]
  obtain ⟨S,p⟩ := term.1
  have top := pivots p
  have half : ((Fintype.card X).choose 2 : ℝ) ≤ n^2/2 := by
    have := Nat.choose_le_pow_div (α := ℝ) 2 (Fintype.card X)
    simpa using this
  have hB' : (K:ℝ) * (Fintype.card X).choose 2 ≤ (K+4) * #B + 4*K*m := by exact_mod_cast hB
  have top' : (#B : ℝ) ≤ (Fintype.card X).choose 2 := by exact_mod_cast top
  have Kη : 4 ≤ K * η := by
    have : 4/η ≤ K := (Nat.le_ceil _).trans (by rw [eK]; push_cast; linarith)
    rwa [div_le_iff₀ hη] at this
  have posK : (0:ℝ) < K := by rw [eK]; positivity
  by_contra bad
  have bad := not_le.mp bad
  have e1 : (K:ℝ) * (η * n^2) < K * ((Fintype.card X).choose 2 - #B) := by
    apply mul_lt_mul_of_pos_left _ posK; linarith
  have e2 : (K:ℝ) * m ≤ K * (η/8 * n^2) := by gcongr
  have e3 : 4 * n^2 ≤ K * η * n^2 := by gcongr
  nlinarith

/-- A set of vertices is either respected by all triangles, or it is
crossed by a covered edge which is not a pivot. -/
lemma cut {S : Finset (Face X 2)} {B : Finset (Face X 3)} (p : Peel (H rows) S B)
    (A : Finset X) :
    (∀ e ∈ B, ∀ s ∈ e.val, ∀ t ∈ e.val, s ∈ A → t ∈ A) ∨
      ∃ q : Face X 2, q ∈ cov rows B ∧ q ∉ S ∧ ∃ s ∈ q.val, ∃ t ∈ q.val, s ∈ A ∧ t ∉ A := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons S B a e out ha free tail ih =>
    rcases ih with ih | ⟨q,hq,hS,cr⟩
    · by_cases h : ∀ s ∈ e.val, ∀ t ∈ e.val, s ∈ A → t ∈ A
      · left
        intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · exact h
        · exact ih d hd
      push Not at h
      obtain ⟨s,hs,t,ht,sA,tA⟩ := h
      have st : s ≠ t := by rintro rfl; exact tA sA
      obtain ⟨r,hr⟩ := card_eq_one.mp (show ((e.val.erase s).erase t).card = 1 by
        rw [card_erase_of_mem (mem_erase.mpr ⟨st.symm,ht⟩),card_erase_of_mem hs,e.property])
      have hr' : r ∈ (e.val.erase s).erase t := hr ▸ mem_singleton_self r
      obtain ⟨rt,hr'⟩ := mem_erase.mp hr'
      obtain ⟨rs,re⟩ := mem_erase.mp hr'
      have pick : ∀ q : Face X 2, q ≠ a → q.val ⊆ e.val → (∃ s ∈ q.val, ∃ t ∈ q.val, s ∈ A ∧ t ∉ A) →
          ∃ q : Face X 2, q ∈ cov rows (insert e B) ∧ q ∉ insert a S ∧
            ∃ s ∈ q.val, ∃ t ∈ q.val, s ∈ A ∧ t ∉ A := by
        intro q ne sub cr
        refine ⟨q,mem_biUnion.mpr ⟨e,mem_insert_self _ _,mem.mpr sub⟩,?_,cr⟩
        intro hq
        have hq := (mem_insert.mp hq).resolve_left ne
        obtain ⟨d,hd,hqd⟩ := tail.used hq
        obtain ⟨s,hs,t,ht,sA,tA⟩ := cr
        exact tA (ih d hd s (mem.mp hqd hs) t (mem.mp hqd ht) sA)
      right
      let q₁ : Face X 2 := ⟨{s,t},card_pair st⟩
      by_cases h₁ : q₁ = a
      swap
      · exact pick q₁ h₁ (insert_subset hs (singleton_subset_iff.mpr ht))
          ⟨s,by simp [q₁],t,by simp [q₁],sA,tA⟩
      by_cases rA : r ∈ A
      · let q₂ : Face X 2 := ⟨{r,t},card_pair rt⟩
        refine pick q₂ ?_ (insert_subset re (singleton_subset_iff.mpr ht))
          ⟨r,by simp [q₂],t,by simp [q₂],rA,tA⟩
        rw [← h₁]; intro eq
        have : r ∈ q₁.val := eq ▸ (by simp [q₂] : r ∈ q₂.val)
        simp [q₁,rs,rt] at this
      · let q₂ : Face X 2 := ⟨{r,s},card_pair rs⟩
        refine pick q₂ ?_ (insert_subset re (singleton_subset_iff.mpr hs))
          ⟨s,by simp [q₂],r,by simp [q₂],sA,rA⟩
        rw [← h₁]; intro eq
        have : r ∈ q₁.val := eq ▸ (by simp [q₂] : r ∈ q₂.val)
        simp [q₁,rs,rt] at this
    · right
      obtain ⟨d,hd,hqd⟩ := mem_biUnion.mp hq
      refine ⟨q,mem_biUnion.mpr ⟨d,mem_insert_of_mem hd,hqd⟩,?_,cr⟩
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact free d hd hqd
      · exact hS h

/-- Peelable families have at most (n-1)(n-2)/2 members. -/
theorem upper [Nonempty X] {B : Finset (Face X 3)} (peel : Peelable (H rows) B) :
    #B ≤ (Fintype.card X - 1).choose 2 := by
  obtain ⟨S,p⟩ := peel
  let G : SimpleGraph X :=
    { Adj := fun u v => u ≠ v ∧ ∀ q : Face X 2, q.val = {u,v} → q ∉ S
      symm := ⟨fun u v h => ⟨h.1.symm,fun q hq => h.2 q (hq.trans (pair_comm _ _))⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  have conn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_contra no
    let A : Finset X := univ.filter fun w => G.Reachable u w
    have uA : u ∈ A := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
    have vA : v ∉ A := fun h => no (mem_filter.mp h).2
    have uv : u ≠ v := by rintro rfl; exact vA uA
    obtain ⟨q,hS,s,hs,t,ht,sA,tA⟩ :
        ∃ q : Face X 2, q ∉ S ∧ ∃ s ∈ q.val, ∃ t ∈ q.val, s ∈ A ∧ t ∉ A := by
      rcases cut p A with h | ⟨q,_,hS,cr⟩
      · refine ⟨⟨{u,v},card_pair uv⟩,fun hS => ?_,u,by simp,v,by simp,uA,vA⟩
        obtain ⟨d,hd,hqd⟩ := p.used hS
        have sub := mem.mp hqd
        exact vA (h d hd u (sub (by simp)) v (sub (by simp)) uA)
      · exact ⟨q,hS,cr⟩
    have st : s ≠ t := by rintro rfl; exact tA sA
    have eq : ({s,t} : Finset X) = q.val :=
      eq_of_subset_of_card_le (insert_subset hs (singleton_subset_iff.mpr ht))
        (by rw [q.property,card_pair st])
    have adj : G.Adj s t := ⟨st,fun q' hq' => by
      have : q' = q := Subtype.ext (hq'.trans eq)
      exact this ▸ hS⟩
    exact tA (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp sA).2.trans adj.reachable⟩)
  have edges := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at edges
  have le : #G.edgeFinset ≤ #((faces 2 (univ : Finset X) \ S).image fun q => q.val) := by
    refine card_le_card_of_injOn (fun e => e.toFinset) ?_ ?_
    · intro e
      induction e using Sym2.ind with
      | _ u v =>
        intro h
        have h : G.Adj u v := by simpa using h
        have e' : (s(u,v)).toFinset = {u,v} := by ext; simp
        refine mem_image.mpr ⟨⟨{u,v},card_pair h.1⟩,mem_sdiff.mpr ⟨mem.mpr (subset_univ _),
          h.2 _ rfl⟩,e'.symm⟩
    · intro e _ f _ h
      refine Sym2.ext fun w => ?_
      have h : e.toFinset = f.toFinset := h
      rw [← Sym2.mem_toFinset,h,Sym2.mem_toFinset]
  have sub : S ⊆ faces 2 (univ : Finset X) := fun q _ => mem.mpr (subset_univ _)
  have le := le.trans card_image_le
  rw [card_sdiff_of_subset sub,size,card_univ,p.size] at le
  have pos : 0 < Fintype.card X := Fintype.card_pos
  have pas : (Fintype.card X).choose 2 = (Fintype.card X - 1) + (Fintype.card X - 1).choose 2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hk,Nat.succ_eq_add_one,Nat.choose_succ_succ' k 1]
    simp
  have := pivots p
  omega

/-- The size of every maximal peelable family of triangles on a large finite set X. -/
theorem maximal {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (X : Type) [Fintype X],
    N ≤ Fintype.card X → ∀ B : Finset (Face X 3), Terminal rows B →
      ((Fintype.card X - 1).choose 2 : ℝ) - η * (Fintype.card X)^2 ≤ #B ∧
      #B ≤ (Fintype.card X - 1).choose 2 := by
  obtain ⟨N,h⟩ := lower hη
  refine ⟨N + 1,fun X _ hn B term => ?_⟩
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have low := h X (by omega) B term
  refine ⟨le_trans ?_ low,upper term.1⟩
  have le : (((Fintype.card X - 1).choose 2 : ℕ) : ℝ) ≤ ((Fintype.card X).choose 2 : ℕ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.sub_le _ 1))
  exact sub_le_sub_right le _

end Greedy.Triangles
