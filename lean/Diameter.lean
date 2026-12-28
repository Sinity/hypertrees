/- SPDX-License-Identifier: Apache-2.0 -/
import ConeDistance
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! An upper bound for the distance of two collapsible hypertrees of dimension two. Both are
moved to certificates whose roots are the edges at a, and a is chosen by averaging. -/
noncomputable section
namespace Exchange.Triangles
open Finset IncidencePeel Greedy Greedy.Triangles Function
open scoped Classical
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] {Z Z' : Finset (Face X 2)} {φ ψ φ' ψ' : Face X 2 → Face X 3}
variable {a : X}

/-- φ' arises from φ when the edges at a become the roots: the old roots which avoid a use their
triangle at a, and nothing else changes for edges which avoid a. -/
structure Normal (a : X) (Z : Finset (Face X 2)) (φ φ' : Face X 2 → Face X 3) : Prop where
  root : ∀ i ∈ Z, a ∉ i.val → (φ' i).val = insert a i.val
  same : ∀ i ∉ Z, a ∉ i.val → φ' i = φ i

/-- At most one exchange is needed to obtain one more root at a. -/
lemma improve' (c : Cert (H rows) Z φ) (h : ¬ star a ⊆ Z) :
    ∃ Z' φ', Cert (H rows) Z' φ' ∧ Z'.card = Z.card ∧
      (star a \ Z').card + 1 = (star a \ Z).card ∧ Steps (H rows) 1 (fam Z φ) (fam Z' φ') ∧
      (∀ i ∈ Z, a ∉ i.val → i ∈ Z' ∨ (φ' i).val = insert a i.val) ∧
      ∀ i ∉ Z, a ∉ i.val → i ∉ Z' ∧ φ' i = φ i := by
  obtain ⟨x,y,ax,ay,xy,hax,hxy,hay⟩ := turn c h
  let f : Face X 3 := ⟨{a,x,y},card_eq_three.mpr ⟨a,x,y,ax,ay,xy,rfl⟩⟩
  have s : Sides f (edge ax) (edge ay) (edge xy) := sides_iff ax ay xy rfl
  have iay := (s (edge ay)).mpr (.inr (.inl rfl))
  have ixy := (s (edge xy)).mpr (.inr (.inr rfl))
  have axy : a ∉ (edge xy).val := by simp [ax,ay]
  have ne : edge ay ≠ edge xy := fun h => axy (h ▸ by simp)
  have ne' : edge ax ≠ edge xy := fun h => axy (h ▸ by simp)
  have c1 : Cert (H rows) Z (update φ (edge ay) f) := by
    refine c.update hay iay fun j hj nj => .root ?_
    rcases (s j).mp hj with rfl | rfl | rfl
    · exact hax
    · exact (nj rfl).elim
    · exact hxy
  have st := c.steps hay c1
  set φ1 := update φ (edge ay) f with hφ1
  let Z' := insert (edge ay) (Z.erase (edge xy))
  let φ2 := update φ1 (edge xy) f
  have out : edge xy ∉ Z' := by simp [Z',ne.symm]
  have base : Act (H rows) Z' φ2 (edge xy) := by
    refine .step out (by simpa [φ2] using ixy) fun j hj nj => .root ?_
    rw [show φ2 (edge xy) = f from update_self ..] at hj
    rcases (s j).mp hj with rfl | rfl | rfl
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
  refine ⟨Z',φ2,c2,?_,?_,eq ▸ st,fun i hi ai => ?_,fun i hi ai => ?_⟩
  · rw [card_insert_of_notMem (fun h => hay (mem_of_mem_erase h)),card_erase_add_one hxy]
  · have mem1 : edge ay ∈ star a \ Z := by simp [star,hay]
    have : star a \ Z' = (star a \ Z).erase (edge ay) := by
      ext p
      have : p = edge xy → p ∉ star a := by
        rintro rfl
        simp [star,ax,ay]
      simp only [Z',mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [this,card_erase_add_one mem1]
  · by_cases e : i = edge xy
    · subst e
      exact .inr (by rw [show φ2 (edge xy) = f from update_self ..])
    · exact .inl (mem_insert_of_mem (mem_erase.mpr ⟨e,hi⟩))
  · have n1 : i ≠ edge ay := by rintro rfl; exact ai (by simp)
    have n2 : i ≠ edge xy := fun h => hi (h ▸ hxy)
    exact ⟨by simp [Z',n1,hi],(update_of_ne n2 _ _).trans (update_of_ne n1 _ _)⟩

/-- Make the edges at a the roots, with one exchange for each edge at a which was no root. -/
lemma normal (a : X) (k : ℕ) : ∀ (Z : Finset (Face X 2)) (φ : Face X 2 → Face X 3),
    Cert (H rows) Z φ → Z.card = Fintype.card X - 1 → (star a \ Z).card = k →
      ∃ φ', Cert (H rows) (star a) φ' ∧ Steps (H rows) k (fam Z φ) (fam (star a) φ') ∧
        Normal a Z φ φ' := by
  induction k with
  | zero =>
    intro Z φ c hz h
    have sub : star a ⊆ Z := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    obtain rfl : star a = Z := eq_of_subset_of_card_le sub (hz.trans (star_card a).symm).le
    exact ⟨φ,c,.refl _ _,fun i hi ai => (ai (mem_filter.mp hi).2).elim,fun _ _ _ => rfl⟩
  | succ k ih =>
    intro Z φ c hz h
    have no : ¬ star a ⊆ Z := by
      intro sub
      rw [sdiff_eq_empty_iff_subset.mpr sub] at h
      simp at h
    obtain ⟨Z',φ',c',e,d,s,r1,r2⟩ := improve' c no
    obtain ⟨φ2,c2,s2,n2⟩ := ih Z' φ' c' (e.trans hz) (by omega)
    refine ⟨φ2,c2,Nat.add_comm 1 k ▸ s.trans s2,fun i hi ai => ?_,fun i hi ai => ?_⟩
    · by_cases h' : i ∈ Z'
      · exact n2.root i h' ai
      · rw [n2.same i h' ai]
        exact (r1 i hi ai).resolve_left h'
    · obtain ⟨h1,h2⟩ := r2 i hi ai
      rw [n2.same i h1 ai,h2]

/-- Every root of one of the certificates gives a vertex for which both normal forms use the
same triangle at this edge, and a common root gives two of them. -/
lemma agree (hn : 4 ≤ Fintype.card X) (c : Cert (H rows) Z φ) (d : Cert (H rows) Z' ψ)
    (φ' ψ' : X → Face X 2 → Face X 3) (hφ : ∀ a, Normal a Z φ (φ' a))
    (hψ : ∀ a, Normal a Z' ψ (ψ' a)) (i : Face X 2) :
    (if i ∈ Z then 1 else 0) + (if i ∈ Z' then 1 else 0) ≤
      (univ.filter fun a => a ∉ i.val ∧ φ' a i = ψ' a i).card := by
  have apex : ∀ {W : Finset (Face X 2)} {χ : Face X 2 → Face X 3}, Cert (H rows) W χ → i ∉ W →
      ∃ a, a ∉ i.val ∧ (χ i).val = insert a i.val := by
    intro W χ c hi
    have sub := inc.mp (c.incident hi)
    obtain ⟨a,ha,na⟩ : ∃ a ∈ (χ i).val, a ∉ i.val :=
      exists_mem_notMem_of_card_lt_card (by rw [i.property,(χ i).property]; decide)
    exact ⟨a,na,over ha na (inc.mpr sub)⟩
  by_cases h : i ∈ Z <;> by_cases h' : i ∈ Z'
  · have : (univ.filter fun a => a ∉ i.val ∧ φ' a i = ψ' a i) = i.valᶜ := by
      ext a
      simp only [mem_filter,mem_univ,true_and,mem_compl,and_iff_left_iff_imp]
      exact fun ha => Subtype.ext (((hφ a).root i h ha).trans ((hψ a).root i h' ha).symm)
    rw [this,card_compl,i.property]
    simp only [h,h',ite_true]
    omega
  · obtain ⟨a,na,e⟩ := apex d h'
    simp only [h,h',ite_true,ite_false]
    refine card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,na,Subtype.ext ?_⟩⟩
    rw [(hφ a).root i h na,(hψ a).same i h' na,e]
  · obtain ⟨a,na,e⟩ := apex c h
    simp only [h,h',ite_true,ite_false]
    refine card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,na,Subtype.ext ?_⟩⟩
    rw [(hψ a).root i h' na,(hφ a).same i h na,e]
  · simp [h,h']

/-- The number of roots at a, summed over a. -/
lemma degrees (Z : Finset (Face X 2)) : ∑ a, (star a ∩ Z).card = 2 * Z.card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset X)) (t := Z)
    fun a i => a ∈ i.val
  simp only [bipartiteAbove,bipartiteBelow] at this
  calc ∑ a, (star a ∩ Z).card = ∑ a, (Z.filter fun i => a ∈ i.val).card :=
        sum_congr rfl fun a _ => congrArg card (by ext i; simp [star,and_comm])
    _ = ∑ i ∈ Z, (univ.filter fun a => a ∈ i.val).card := this
    _ = ∑ i ∈ Z, 2 := sum_congr rfl fun i _ => by
        rw [show (univ.filter fun a => a ∈ i.val) = i.val by ext a; simp,i.property]
    _ = 2 * Z.card := by rw [sum_const,smul_eq_mul,mul_comm]

/-- A certificate of a hypertree has n - 1 roots. -/
lemma Hypertree.roots [Nonempty X] {A : Finset (Face X 3)} (h : Hypertree A) (ne : A.Nonempty) :
    ∃ Z φ, Cert (H rows) Z φ ∧ fam Z φ = A ∧ Z.card = Fintype.card X - 1 := by
  obtain ⟨⟨S,p⟩,hc⟩ := h
  have : Nonempty (Face X 3) := ⟨ne.choose⟩
  obtain ⟨φ,c,f⟩ := exists_cert p
  refine ⟨Sᶜ,φ,c,f,?_⟩
  have a : X := Classical.arbitrary X
  have h1 := card_add_card_compl (star a)
  have h2 := card_add_card_compl S
  rw [rest_card,star_card] at h1
  rw [p.size,hc] at h2
  omega

/-- **Upper bound for the distance.** Two collapsible hypertrees of dimension two on n ≥ 4
vertices are joined by k exchanges with n k ≤ n (s + 2 (n - 1)) - 6 (n - 1). -/
theorem short (hn : 4 ≤ Fintype.card X) {A B : Finset (Face X 3)} (hA : Hypertree A)
    (hB : Hypertree B) : ∃ k, Steps (H rows) k A B ∧
      Fintype.card X * k + 6 * (Fintype.card X - 1) ≤
        Fintype.card X * ((Fintype.card X - 1).choose 2 + 2 * (Fintype.card X - 1)) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have pos : 0 < (Fintype.card X - 1).choose 2 := Nat.choose_pos (by omega)
  obtain ⟨Z,φ,c,rfl,hZ⟩ := hA.roots (card_pos.mp (hA.2 ▸ pos))
  obtain ⟨Z',ψ,d,rfl,hZ'⟩ := hB.roots (card_pos.mp (hB.2 ▸ pos))
  choose φ' c' s n using fun a => normal a _ Z φ c hZ rfl
  choose ψ' d' t m using fun a => normal a _ Z' ψ d hZ' rfl
  let L : X → ℕ := fun a => (star a \ Z).card +
    (((star a)ᶜ).filter fun i => φ' a i ≠ ψ' a i).card + (star a \ Z').card
  let g : X → ℕ := fun a => (star a ∩ Z).card + (star a ∩ Z').card +
    (univ.filter fun i : Face X 2 => a ∉ i.val ∧ φ' a i = ψ' a i).card
  have both : ∀ a, L a + g a =
      (Fintype.card X - 1).choose 2 + 2 * (Fintype.card X - 1) := by
    intro a
    have h1 := card_sdiff_add_card_inter (star a) Z
    have h2 := card_sdiff_add_card_inter (star a) Z'
    have h3 : (((star a)ᶜ).filter fun i => φ' a i = ψ' a i).card +
        (((star a)ᶜ).filter fun i => φ' a i ≠ ψ' a i).card = ((star a)ᶜ).card :=
      card_filter_add_card_filter_not _
    have h4 : (univ.filter fun i : Face X 2 => a ∉ i.val ∧ φ' a i = ψ' a i) =
        ((star a)ᶜ).filter fun i => φ' a i = ψ' a i := by ext i; simp [star]
    rw [star_card] at h1 h2
    rw [rest_card] at h3
    simp only [L,g,h4]
    omega
  have gain : 6 * (Fintype.card X - 1) ≤ ∑ a, g a := by
    have h1 := degrees Z
    have h2 := degrees Z'
    have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset X))
      (t := (univ : Finset (Face X 2))) fun a i => a ∉ i.val ∧ φ' a i = ψ' a i
    simp only [bipartiteAbove,bipartiteBelow] at h3
    have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Face X 2))) =>
      agree hn c d φ' ψ' n m i
    rw [sum_add_distrib,← card_filter,← card_filter] at h4
    simp only [filter_univ_mem] at h4
    simp only [g,sum_add_distrib]
    rw [h1,h2,h3]
    omega
  have total : ∑ a, L a + ∑ a, g a =
      Fintype.card X * ((Fintype.card X - 1).choose 2 + 2 * (Fintype.card X - 1)) := by
    rw [← sum_add_distrib,sum_congr rfl fun a _ => both a,sum_const,card_univ,smul_eq_mul]
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset X) L univ_nonempty
  have least : Fintype.card X * L a ≤ ∑ a, L a := by
    have := card_nsmul_le_sum univ L (L a) fun b hb => ha b hb
    rwa [card_univ,smul_eq_mul] at this
  refine ⟨L a,((s a).trans ((c' a).sweep (d' a))).trans (t a).symm,?_⟩
  omega

end Exchange.Triangles
