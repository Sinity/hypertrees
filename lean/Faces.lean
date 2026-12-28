/- SPDX-License-Identifier: Apache-2.0 -/
import Generate
import Packing

/-! Certificates for facets of any dimension: ridges are sets of d vertices, facets are sets of
d + 1 vertices. Cones, the replacement of all roots by the star of a vertex, and duality. -/
noncomputable section
namespace Exchange
open Finset IncidencePeel Function
open scoped Classical
set_option linter.unusedSectionVars false

section general
variable {I E I' E' : Type} [DecidableEq I] [DecidableEq E] [DecidableEq I'] [DecidableEq E']
variable {H : I → E → Prop} {H' : I' → E' → Prop} {S : Finset I} {A B : Finset E}

/-- Removals are transported by injective maps which preserve incidence. -/
lemma peel_map (g : I ↪ I') (h : E ↪ E') (hH : ∀ i e, H' (g i) (h e) ↔ H i e)
    (p : Peel H S B) : Peel H' (S.map g) (B.map h) := by
  induction p with
  | nil => simpa using Peel.nil
  | @cons S B i e hi he free _ ih =>
    rw [map_insert,map_insert]
    refine .cons (by simpa using hi) ((hH i e).mpr he) (fun d' hd' inc => ?_) ih
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hd'
    exact free d hd ((hH i d).mp inc)

/-- A column which contains no old pivot can be added at the end of the sequence. -/
lemma peel_last (p : Peel H S B) {i : I} {e : E} (hi : i ∉ S) (he : H i e)
    (free : ∀ j ∈ S, ¬ H j e) : Peel H (insert i S) (insert e B) := by
  induction p with
  | nil => exact .cons hi he (by simp) .nil
  | @cons S B j f hj hf fr _ ih =>
    rw [insert_comm i j,insert_comm e f]
    refine .cons ?_ hf (fun d hd => ?_) (ih (fun h => hi (mem_insert_of_mem h))
      fun k hk => free k (mem_insert_of_mem hk))
    · rw [mem_insert,not_or]
      exact ⟨fun h => hi (h ▸ mem_insert_self _ _),hj⟩
    · rcases mem_insert.mp hd with rfl | hd
      · exact free j (mem_insert_self _ _)
      · exact fr d hd

/-- The transpose: rows and columns change their roles, and the order is reversed. -/
lemma Peel.dual (p : Peel H S B) : Peel (flip H) B S := by
  induction p with
  | nil => exact .nil
  | @cons S B i e hi he free _ ih => exact peel_last ih (fun h => free e h he) he free

/-- Every exchange changes only one column. -/
lemma Steps.lower {k : ℕ} (h : Steps H k A B) : (A \ B).card ≤ k := by
  induction h with
  | refl k A => simp
  | @step k A B C e _ ih =>
    obtain ⟨_,_,x,_,y,_,rfl⟩ := e
    have : A \ C ⊆ insert x (insert y (A.erase x) \ C) := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
      by_cases e : z = x
      · exact e ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_sdiff.mpr
          ⟨mem_insert_of_mem (mem_erase.mpr ⟨e,h1⟩),h2⟩)
    exact (card_le_card this).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ih 1))

end general

namespace Faces
open Greedy.Triangles

/-- Inclusion of faces. -/
def Sub {X : Type} {k l : ℕ} (e : Face X k) (f : Face X l) : Prop := e.val ⊆ f.val

/-- The incidence of edges and triangles used for dimension two. -/
lemma rows_sub {X : Type} {i : DecidableEq X} :
    (Greedy.H (@rows X i) : Face X 2 → Face X 3 → Prop) = Sub := by
  funext e f
  exact propext mem

variable {X : Type} [Fintype X] {d : ℕ} {a : X}

/-- The faces of d vertices which contain a. -/
def star (a : X) (d : ℕ) : Finset (Face X d) := univ.filter fun e => a ∈ e.val

/-- The facets which contain a. -/
def cone (a : X) (d : ℕ) : Finset (Face X (d + 1)) := univ.filter fun f => a ∈ f.val

lemma mem_star {e : Face X d} : e ∈ star a d ↔ a ∈ e.val := by simp [star]
lemma mem_cone {f : Face X (d + 1)} : f ∈ cone a d ↔ a ∈ f.val := by simp [cone]

/-- The number of ridges which avoid a. -/
lemma rest_card (a : X) (d : ℕ) : (star a d)ᶜ.card = (Fintype.card X - 1).choose d := by
  rw [← card_univ,← card_erase_of_mem (mem_univ a),← card_powersetCard]
  refine card_bij (fun e _ => e.val) (fun e he => ?_) (fun e _ f _ h => Subtype.ext h)
    fun s hs => ?_
  · refine mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨?_,mem_univ _⟩,e.property⟩
    rintro rfl
    exact mem_compl.mp he (mem_star.mpr hx)
  · obtain ⟨h1,h2⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s,h2⟩,mem_compl.mpr fun h => notMem_erase a _ (h1 (mem_star.mp h)),rfl⟩

/-- The facet e ∪ {a}, for a ∉ e. -/
def up [Nonempty (Face X (d + 1))] (a : X) (e : Face X d) : Face X (d + 1) :=
  if h : a ∈ e.val then Classical.arbitrary _
  else ⟨insert a e.val,by rw [card_insert_of_notMem h,e.property]⟩

section up
variable [Nonempty (Face X (d + 1))] {e j : Face X d} {f : Face X (d + 1)}

lemma up_val (h : a ∉ e.val) : (up a e).val = insert a e.val := by simp [up,h]

lemma up_cone (h : a ∉ e.val) : up a e ∈ cone a d := mem_cone.mpr (up_val h ▸ mem_insert_self _ _)

lemma up_sub (h : a ∉ e.val) : Sub e (up a e) := by
  unfold Sub
  rw [up_val h]
  exact subset_insert _ _

lemma eq_up (h : a ∉ e.val) (hf : Sub e f) (ha : a ∈ f.val) : f = up a e := by
  refine Subtype.ext ((eq_of_subset_of_card_le ?_ ?_).symm)
  · rw [up_val h]
    exact insert_subset ha hf
  · rw [f.property,(up a e).property]

/-- The other ridges of e ∪ {a} contain a. -/
lemma up_other (h : a ∉ e.val) (hj : Sub j (up a e)) (ne : j ≠ e) : a ∈ j.val := by
  by_contra hn
  unfold Sub at hj
  rw [up_val h,subset_insert_iff_of_notMem hn] at hj
  exact ne (Subtype.ext (eq_of_subset_of_card_le hj (by rw [e.property,j.property])))

/-- The cone has a certificate whose roots are the star of its vertex. -/
lemma cone_cert (a : X) : Cert Sub (star a d) (up a) ∧ fam (star a d) (up a) = cone a d := by
  have out : ∀ e : Face X d, e ∉ star a d ↔ a ∉ e.val := fun e => not_congr mem_star
  constructor
  · intro e
    by_cases h : e ∈ star a d
    · exact .root h
    · exact .step h (up_sub ((out e).mp h)) fun j hj nj =>
        .root (mem_star.mpr (up_other ((out e).mp h) hj nj))
  · ext f
    simp only [fam,mem_image,mem_compl]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact up_cone ((out e).mp he)
    · intro hf
      have ha := mem_cone.mp hf
      have h : a ∉ f.val.erase a := notMem_erase _ _
      let e : Face X d := ⟨f.val.erase a,by rw [card_erase_of_mem ha,f.property]; rfl⟩
      exact ⟨e,(out e).mpr h,(eq_up h (erase_subset _ _) ha).symm⟩

lemma cone_card (a : X) (d : ℕ) [Nonempty (Face X (d + 1))] :
    (cone a d).card = (Fintype.card X - 1).choose d := by
  rw [← rest_card a d,← (cone_cert (d := d) a).2]
  exact (cone_cert a).1.peel.size.symm

/-- The cone also has a certificate whose roots are the star of another vertex. -/
lemma cone_other (a b : X) : ∃ φ, Cert Sub (star b d) φ ∧ fam (star b d) φ = cone a d := by
  refine exists_cert_of_card ?_ (by rw [cone_card,rest_card])
  have one : ∀ e : Face X d, a ∈ e.val → Gen Sub (cone a d) (star b d) e := by
    intro e ha
    by_cases hb : b ∈ e.val
    · exact .root (mem_star.mpr hb)
    · exact .step (mem_cone.mpr (up_val hb ▸ mem_insert_of_mem ha)) (up_sub hb)
        fun j hj nj => .root (mem_star.mpr (up_other hb hj nj))
  intro e
  by_cases ha : a ∈ e.val
  · exact one e ha
  · exact .step (up_cone ha) (up_sub ha) fun j hj nj => one j (up_other ha hj nj)

/-- If the star of a can be chosen as roots, the distance to the cone is the number of facets
which avoid a. -/
lemma star_steps {φ : Face X d → Face X (d + 1)} (c : Cert Sub (star a d) φ) :
    Steps (Sub (k := d)) (fam (star a d) φ \ cone a d).card (fam (star a d) φ) (cone a d) := by
  have s := c.sweep (cone_cert a).1
  rw [(cone_cert a).2] at s
  refine s.mono ?_
  rw [← card_image_of_injOn (f := φ)]
  · refine card_le_card fun f hf => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    have h1' := mem_compl.mp h1
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ h1,fun h => h2 ?_⟩
    exact eq_up (fun h => h1' (mem_star.mpr h)) (c.incident h1') (mem_cone.mp h)
  · intro i hi j hj h
    exact c.inj (mem_compl.mp (mem_filter.mp hi).1) (mem_compl.mp (mem_filter.mp hj).1) h

/-- Keep the facets which avoid a, and complete them by facets at a. The result has a certificate
whose roots are the star of a. -/
lemma project {Z : Finset (Face X d)} {φ : Face X d → Face X (d + 1)} (c : Cert Sub Z φ) (a : X) :
    ∃ ψ, Cert Sub (star a d) ψ ∧ fam (star a d) ψ \ cone a d = fam Z φ \ cone a d := by
  let ψ : Face X d → Face X (d + 1) := fun e => if e ∉ Z ∧ a ∉ (φ e).val then φ e else up a e
  have old : ∀ e, e ∉ Z → a ∉ (φ e).val → ψ e = φ e := fun e h1 h2 => ite_eq_left ⟨h1,h2⟩
  have new : ∀ e, ¬ (e ∉ Z ∧ a ∉ (φ e).val) → ψ e = up a e := fun e h => ite_eq_right h
  have base : ∀ e, ¬ (e ∉ Z ∧ a ∉ (φ e).val) → Act Sub (star a d) ψ e := by
    intro e h
    by_cases ha : a ∈ e.val
    · exact .root (mem_star.mpr ha)
    · refine .step (fun h => ha (mem_star.mp h)) (by rw [new e h]; exact up_sub ha)
        fun j hj nj => ?_
      rw [new e h] at hj
      exact .root (mem_star.mpr (up_other ha hj nj))
  refine ⟨ψ,c.closed _ (fun e he => base e fun h => h.1 he) fun e he inc ih => ?_,?_⟩
  · by_cases h : a ∈ (φ e).val
    · exact base e fun h' => h'.2 h
    · have ha : a ∉ e.val := fun q => h (inc q)
      refine .step (fun q => ha (mem_star.mp q)) (by rwa [old e he h]) fun j hj nj => ?_
      rw [old e he h] at hj
      exact ih j hj nj
  · ext f
    simp only [fam,mem_sdiff,mem_image,mem_compl,mem_cone]
    constructor
    · rintro ⟨⟨e,he,rfl⟩,h⟩
      have ha : a ∉ e.val := fun q => he (mem_star.mpr q)
      by_cases h' : e ∉ Z ∧ a ∉ (φ e).val
      · rw [old e h'.1 h'.2] at h ⊢
        exact ⟨⟨e,h'.1,rfl⟩,h⟩
      · rw [new e h'] at h
        exact (h (up_val ha ▸ mem_insert_self _ _)).elim
    · rintro ⟨⟨e,he,rfl⟩,h⟩
      have ha : a ∉ e.val := fun q => h (c.incident he q)
      exact ⟨⟨e,fun q => ha (mem_star.mp q),old e he h⟩,h⟩

end up

/-- Complements. -/
def compl {k l : ℕ} (h : k + l = Fintype.card X) : Face X k ↪ Face X l where
  toFun e := ⟨e.valᶜ,by rw [card_compl,e.property]; omega⟩
  inj' e f h := Subtype.ext (compl_injective (congrArg Subtype.val h))

lemma compl_sub {k l k' l' : ℕ} (h : k + l = Fintype.card X) (h' : k' + l' = Fintype.card X)
    (e : Face X k) (f : Face X k') : Sub (compl h' f) (compl h e) ↔ Sub e f :=
  compl_subset_compl

lemma compl_compl {k l : ℕ} (h : k + l = Fintype.card X) (h' : l + k = Fintype.card X)
    (B : Finset (Face X k)) : (B.map (compl h)).map (compl h') = B := by
  ext e
  simp only [mem_map,exists_exists_and_eq_and]
  constructor
  · rintro ⟨f,hf,rfl⟩
    rwa [show compl h' (compl h f) = f from Subtype.ext (_root_.compl_compl f.val)]
  · exact fun he => ⟨e,he,Subtype.ext (_root_.compl_compl e.val)⟩

/-- **Duality.** The complements of the pivots of A can be removed through the complements of the
facets of A. -/
theorem dual {d' : ℕ} (h : d + (d' + 1) = Fintype.card X) (h' : d + 1 + d' = Fintype.card X)
    {S : Finset (Face X d)} {A : Finset (Face X (d + 1))} (p : Peel Sub S A) :
    Peel Sub (A.map (compl h')) (S.map (compl h)) :=
  peel_map (compl h') (compl h) (fun f e => compl_sub h h' e f) (Peel.dual p)

end Faces
end Exchange
