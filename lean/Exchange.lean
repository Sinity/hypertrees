/- SPDX-License-Identifier: Apache-2.0 -/
import Peel
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Preorder.Finite

/-! Certificates of peelable families and exchanges of single columns. -/
noncomputable section
namespace Exchange
open Finset IncidencePeel Function
open scoped Classical
set_option linter.unusedSectionVars false
variable {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
variable {H : I → E → Prop} {Z : Finset I} {φ ψ : I → E}

/-- The rows which become active, starting from the roots Z. A row i outside Z becomes active
as soon as all other rows of its column φ i are active. -/
inductive Act (H : I → E → Prop) (Z : Finset I) (φ : I → E) : I → Prop
  | root {i : I} : i ∈ Z → Act H Z φ i
  | step {i : I} : i ∉ Z → H i (φ i) → (∀ j, H j (φ i) → j ≠ i → Act H Z φ j) → Act H Z φ i

/-- Everything becomes active. -/
def Cert (H : I → E → Prop) (Z : Finset I) (φ : I → E) : Prop := ∀ i, Act H Z φ i

/-- The columns of the pivots. -/
def fam (Z : Finset I) (φ : I → E) : Finset E := Zᶜ.image φ

/-- A set of rows which is closed under one step of the activation contains all rows. -/
lemma Cert.closed (c : Cert H Z φ) (K : I → Prop) (hz : ∀ i ∈ Z, K i)
    (hs : ∀ i ∉ Z, H i (φ i) → (∀ j, H j (φ i) → j ≠ i → K j) → K i) (i : I) : K i := by
  induction c i with
  | root h => exact hz _ h
  | step h1 h2 _ ih => exact hs _ h1 h2 ih

lemma Cert.incident (c : Cert H Z φ) {i : I} (hi : i ∉ Z) : H i (φ i) := by
  cases c i with
  | root h => exact (hi h).elim
  | step _ h _ => exact h

/-- A certificate gives a sequence of removals. -/
theorem Cert.peel (c : Cert H Z φ) : Peel H Zᶜ (fam Z φ) := by
  let good : Finset I → Prop := fun S =>
    S ⊆ Zᶜ ∧ Peel H S (S.image φ) ∧ ∀ j ∈ S, ∀ i, H i (φ j) → i ∈ Z ∨ i ∈ S
  have start : good ∅ := ⟨by simp,by simpa using Peel.nil,by simp⟩
  obtain ⟨S,hS,top⟩ := (Finset.univ.filter good).exists_max_image card
    ⟨∅,by simpa using start⟩
  obtain ⟨sub,p,cl⟩ := (mem_filter.mp hS).2
  have all : ∀ i, i ∈ Z ∨ i ∈ S := by
    refine c.closed _ (fun i h => .inl h) fun i hi inc h => ?_
    by_contra hn
    push Not at hn
    have free : ∀ d ∈ S.image φ, ¬ H i d := by
      intro d hd ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      rcases cl j hj i ha with h | h
      · exact hn.1 h
      · exact hn.2 h
    have g : good (insert i S) := by
      refine ⟨insert_subset (by simpa using hi) sub,?_,?_⟩
      · rw [image_insert]
        exact .cons hn.2 inc free p
      · intro j hj k hk
        rcases mem_insert.mp hj with rfl | hj
        · by_cases e : k = j
          · exact .inr (e ▸ mem_insert_self _ _)
          · exact (h k hk e).imp_right mem_insert_of_mem
        · exact (cl j hj k hk).imp_right mem_insert_of_mem
    have := top _ (mem_filter.mpr ⟨mem_univ _,g⟩)
    rw [card_insert_of_notMem hn.2] at this
    omega
  have eq : S = Zᶜ := subset_antisymm sub fun i hi =>
    (all i).resolve_left (by simpa using hi)
  subst eq
  exact p

/-- Different pivots have different columns. -/
theorem Cert.inj (c : Cert H Z φ) {i j : I} (hi : i ∉ Z) (hj : j ∉ Z) (h : φ i = φ j) : i = j :=
  card_image_iff.mp c.peel.size.symm (by simpa using hi) (by simpa using hj) h

/-- A sequence of removals gives a certificate. -/
theorem exists_cert [Nonempty E] {S : Finset I} {B : Finset E} (p : Peel H S B) :
    ∃ φ, Cert H Sᶜ φ ∧ fam Sᶜ φ = B := by
  induction p with
  | nil => exact ⟨fun _ => Classical.arbitrary E,fun i => .root (by simp),by simp [fam]⟩
  | @cons S B i e hi he free p ih =>
    obtain ⟨φ,c,f⟩ := ih
    have f' : S.image φ = B := by simpa [fam] using f
    have upd : ∀ j ∈ S, update φ i e j = φ j := fun j hj =>
      update_of_ne (by rintro rfl; exact hi hj) _ _
    have rest : ∀ j, j ≠ i → Act H (insert i S)ᶜ (update φ i e) j := by
      intro j
      induction c j with
      | @root j h =>
        intro ne
        exact .root (by simp [ne] at h ⊢; exact h)
      | @step j h1 h2 h3 ih =>
        intro ne
        have hj : j ∈ S := by simpa using h1
        refine .step (by simp [hj]) (by rwa [upd j hj]) fun k hk nk => ?_
        rw [upd j hj] at hk
        refine ih k hk nk ?_
        rintro rfl
        exact free _ (f' ▸ mem_image_of_mem _ hj) hk
    refine ⟨update φ i e,fun j => ?_,?_⟩
    · by_cases h : j = i
      · subst h
        refine .step (by simp) (by simpa using he) fun k _ nk => rest k nk
      · exact rest j h
    · simp only [fam,compl_compl,image_insert,update_self]
      rw [image_congr (g := φ) fun j hj => upd j hj,f']

/-- Exchange of one column in a peelable family. -/
def Exch (H : I → E → Prop) (A B : Finset E) : Prop :=
  Peelable H A ∧ Peelable H B ∧ ∃ x ∈ A, ∃ y ∉ A, B = insert y (A.erase x)

/-- At most k exchanges lead from A to B. -/
inductive Steps (H : I → E → Prop) : ℕ → Finset E → Finset E → Prop
  | refl (k : ℕ) (A : Finset E) : Steps H k A A
  | step {k : ℕ} {A B C : Finset E} : Exch H A B → Steps H k B C → Steps H (k + 1) A C

lemma Exch.symm {A B : Finset E} (h : Exch H A B) : Exch H B A := by
  obtain ⟨a,b,x,hx,y,hy,rfl⟩ := h
  have ne : x ≠ y := fun e => hy (e ▸ hx)
  refine ⟨b,a,y,mem_insert_self _ _,x,by simp [ne],?_⟩
  rw [erase_insert (fun h => hy (mem_of_mem_erase h)),insert_erase hx]

lemma Steps.trans {k l : ℕ} {A B C : Finset E} (h : Steps H k A B) (h' : Steps H l B C) :
    Steps H (k + l) A C := by
  induction h with
  | refl k A =>
    clear * - h'
    induction h' with
    | refl l A => exact .refl _ _
    | step e _ ih => exact .step e ih
  | @step k A B D e _ ih => rw [Nat.add_right_comm]; exact .step e (ih h')

lemma Steps.mono {k l : ℕ} {A B : Finset E} (h : Steps H k A B) (hl : k ≤ l) : Steps H l A B := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact h.trans (.refl m B)

lemma Steps.symm {k : ℕ} {A B : Finset E} (h : Steps H k A B) : Steps H k B A := by
  induction h with
  | refl k A => exact .refl _ _
  | @step k A B C e _ ih => exact ih.trans (.step e.symm (.refl 0 _))

/-- Change the column of one pivot. It suffices that the new column can be used. -/
theorem Cert.update (c : Cert H Z φ) {e : I} {f : E} (he : e ∉ Z) (inc : H e f)
    (h : ∀ j, H j f → j ≠ e → Act H Z (update φ e f) j) : Cert H Z (update φ e f) := by
  have a : Act H Z (Function.update φ e f) e :=
    .step he (by simpa using inc) (by simpa using h)
  refine c.closed _ (fun i hi => .root hi) fun i hi hf ih => ?_
  by_cases ie : i = e
  · exact ie ▸ a
  · exact .step hi (by rwa [update_of_ne ie]) (by rwa [update_of_ne ie])

/-- Changing the column of one pivot is at most one exchange. -/
theorem Cert.steps (c : Cert H Z φ) {e : I} {f : E} (he : e ∉ Z)
    (c' : Cert H Z (Function.update φ e f)) :
    Steps H 1 (fam Z φ) (fam Z (Function.update φ e f)) := by
  by_cases same : φ e = f
  · subst same
    rw [update_eq_self]
    exact .refl _ _
  have he' : e ∈ Zᶜ := by simpa using he
  have keep : ∀ j, j ≠ e → Function.update φ e f j = φ j := fun j hj => update_of_ne hj _ _
  have fresh : f ∉ fam Z φ := by
    intro h
    obtain ⟨j,hj,hf⟩ := mem_image.mp h
    have ne : j ≠ e := by rintro rfl; exact same hf
    exact ne (c'.inj (by simpa using hj) he (by rw [keep j ne,hf,update_self]))
  refine .step ⟨⟨_,c.peel⟩,⟨_,c'.peel⟩,φ e,mem_image_of_mem _ he',f,fresh,?_⟩ (.refl 0 _)
  ext d
  simp only [fam,mem_insert,mem_erase,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases h : j = e
    · subst h; simp
    · refine .inr ⟨?_,j,hj,(keep j h).symm⟩
      rw [keep j h]
      exact fun q => h (c.inj (by simpa using hj) he q)
  · rintro (rfl | ⟨ne,j,hj,rfl⟩)
    · exact ⟨e,he',update_self ..⟩
    · exact ⟨j,hj,keep j (by rintro rfl; exact ne rfl)⟩

/-- Two certificates with the same roots are joined by as many exchanges as there are pivots
with different columns. -/
theorem Cert.sweep (c : Cert H Z φ) (c' : Cert H Z ψ) :
    Steps H (Zᶜ.filter fun i => φ i ≠ ψ i).card (fam Z φ) (fam Z ψ) := by
  generalize hk : (Zᶜ.filter fun i => φ i ≠ ψ i).card = k
  induction k generalizing φ with
  | zero =>
    have eq : fam Z φ = fam Z ψ := image_congr fun i hi => by
      by_contra h
      exact notMem_empty i (card_eq_zero.mp hk ▸ mem_filter.mpr ⟨hi,h⟩)
    exact eq ▸ .refl _ _
  | succ k ih =>
    -- rows which are activated by pivots that agree
    let K : I → Prop := fun i => ∀ χ : I → E, (∀ j ∉ Z, φ j = ψ j → χ j = φ j) → Act H Z χ i
    obtain ⟨e,he,ne,inc,h⟩ : ∃ e ∉ Z, φ e ≠ ψ e ∧ H e (ψ e) ∧ ∀ j, H j (ψ e) → j ≠ e → K j := by
      by_contra hn
      push Not at hn
      have all : ∀ i, K i := by
        refine c'.closed _ (fun i hi χ _ => .root hi) fun i hi hf hj => ?_
        by_cases eq : φ i = ψ i
        · intro χ hχ
          have : χ i = ψ i := (hχ i hi eq).trans eq
          exact .step hi (by rwa [this]) fun j hj' nj => hj j (by rwa [this] at hj') nj χ hχ
        · obtain ⟨j,h1,h2,h3⟩ := hn i hi eq hf
          exact (h3 (hj j h1 h2)).elim
      obtain ⟨e,he⟩ := card_pos.mp (hk.symm ▸ Nat.succ_pos k : 0 < (Zᶜ.filter fun i => φ i ≠ ψ i).card)
      obtain ⟨he,ne⟩ := mem_filter.mp he
      have he : e ∉ Z := mem_compl.mp he
      obtain ⟨j,_,_,h3⟩ := hn e he ne (c'.incident he)
      exact h3 (all j)
    have c1 : Cert H Z (Function.update φ e (ψ e)) := c.update he inc fun j hj nj =>
      h j hj nj _ fun i _ eq => update_of_ne (by rintro rfl; exact ne eq) _ _
    have s := c.steps he c1
    have hk' : (Zᶜ.filter fun i => Function.update φ e (ψ e) i ≠ ψ i).card = k := by
      have : (Zᶜ.filter fun i => Function.update φ e (ψ e) i ≠ ψ i) =
          (Zᶜ.filter fun i => φ i ≠ ψ i).erase e := by
        ext i
        by_cases h : i = e
        · subst h; simp
        · simp [h]
      have mem : e ∈ Zᶜ.filter fun i => φ i ≠ ψ i := mem_filter.mpr ⟨mem_compl.mpr he,ne⟩
      rw [this,card_erase_of_mem mem,hk]
      rfl
    exact Nat.add_comm 1 k ▸ s.trans (ih c1 hk')

end Exchange
