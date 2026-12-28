/- SPDX-License-Identifier: Apache-2.0 -/
import Exchange

/-! Rows generated from a set of roots by a family of columns. A family with the right number of
columns is peelable exactly if some set of roots generates all rows. -/
noncomputable section
namespace Exchange
open Finset IncidencePeel Function
open scoped Classical
set_option linter.unusedSectionVars false
variable {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
variable {H : I → E → Prop} {Z Z' : Finset I} {Y Y' A : Finset E} {φ : I → E}

/-- The rows which can be reached from Z. A column of Y may be used as soon as all its rows
except one are reached. -/
inductive Gen (H : I → E → Prop) (Y : Finset E) (Z : Finset I) : I → Prop
  | root {i : I} : i ∈ Z → Gen H Y Z i
  | step {i : I} {f : E} : f ∈ Y → H i f → (∀ j, H j f → j ≠ i → Gen H Y Z j) → Gen H Y Z i

/-- A property which holds for the roots and is closed under steps holds for all reached rows. -/
lemma Gen.closed {i : I} (h : Gen H Y Z i) (K : I → Prop) (hz : ∀ i ∈ Z, K i)
    (hs : ∀ i, ∀ f ∈ Y, H i f → (∀ j, H j f → j ≠ i → K j) → K i) : K i := by
  induction h with
  | root h => exact hz _ h
  | step h1 h2 _ ih => exact hs _ _ h1 h2 ih

/-- Larger families of columns reach more, and it suffices to reach the roots. -/
lemma Gen.trans {i : I} (h : Gen H Y Z i) (hY : Y ⊆ Y') (hz : ∀ i ∈ Z, Gen H Y' Z' i) :
    Gen H Y' Z' i :=
  h.closed _ hz fun _ _ hf inc ih => .step (hY hf) inc ih

lemma Cert.gen (c : Cert H Z φ) (i : I) : Gen H (fam Z φ) Z i :=
  c.closed _ (fun _ h => .root h)
    (fun _ hi inc ih => .step (mem_image_of_mem _ (mem_compl.mpr hi)) inc ih) i

/-- If all rows are reached, then there is a certificate with these roots. -/
theorem exists_cert_of_gen [Nonempty E] (h : ∀ i, Gen H Y Z i) :
    ∃ φ, Cert H Z φ ∧ fam Z φ ⊆ Y := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · have all : ∀ i, i ∈ Z := fun i => by
      cases h i with
      | root h => exact h
      | step h _ _ => exact (notMem_empty _ h).elim
    refine ⟨fun _ => Classical.arbitrary E,fun i => .root (all i),?_⟩
    intro e he
    obtain ⟨i,hi,_⟩ := mem_image.mp he
    exact (mem_compl.mp hi (all i)).elim
  suffices main : ∀ (k : ℕ) (φ : I → E), (∀ i, φ i ∈ Y) →
      (univ.filter fun i => ¬ Act H Z φ i).card = k → ∃ φ, (∀ i, φ i ∈ Y) ∧ Cert H Z φ by
    obtain ⟨φ,hφ,c⟩ := main _ (fun _ => y) (fun _ => hy) rfl
    exact ⟨φ,c,fun e he => by obtain ⟨i,_,rfl⟩ := mem_image.mp he; exact hφ i⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro φ hφ hk
    by_cases c : Cert H Z φ
    · exact ⟨φ,hφ,c⟩
    -- some row is not active, but all other rows of one of its columns are
    obtain ⟨i,f,hf,inc,no,ot⟩ : ∃ i, ∃ f ∈ Y, H i f ∧ ¬ Act H Z φ i ∧
        ∀ j, H j f → j ≠ i → Act H Z φ j := by
      by_contra hn
      push Not at hn
      refine c fun i => (h i).closed _ (fun i hi => .root hi) fun i f hf inc ih => ?_
      by_contra no
      obtain ⟨j,h1,h2,h3⟩ := hn i f hf inc no
      exact h3 (ih j h1 h2)
    have hi : i ∉ Z := fun h => no (.root h)
    have old : ∀ j, Act H Z φ j → Act H Z (update φ i f) j := by
      intro j hj
      induction hj with
      | root h => exact .root h
      | @step j h1 h2 h3 ih =>
        have ne : j ≠ i := by rintro rfl; exact no (.step h1 h2 h3)
        exact .step h1 (by rwa [update_of_ne ne]) (by rwa [update_of_ne ne])
    have new : Act H Z (update φ i f) i :=
      .step hi (by simpa using inc) fun j hj ne => old j (ot j (by simpa using hj) ne)
    refine ih _ ?_ (update φ i f) (fun j => ?_) rfl
    · rw [← hk]
      refine card_lt_card ⟨fun j hj => ?_,fun sub => ?_⟩
      · simp only [mem_filter,mem_univ,true_and] at hj ⊢
        exact fun h => hj (old j h)
      · exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,no⟩))).2 new
    · by_cases e : j = i
      · subst e; simpa using hf
      · rw [update_of_ne e]; exact hφ j

/-- The case in which every column is needed. -/
theorem exists_cert_of_card [Nonempty E] (h : ∀ i, Gen H A Z i) (hc : A.card ≤ Zᶜ.card) :
    ∃ φ, Cert H Z φ ∧ fam Z φ = A := by
  obtain ⟨φ,c,sub⟩ := exists_cert_of_gen h
  exact ⟨φ,c,eq_of_subset_of_card_le sub (hc.trans c.peel.size.le)⟩

/-- Fewer columns than pivots do not reach everything. -/
theorem not_gen [Nonempty E] (hc : A.card < Zᶜ.card) : ∃ i, ¬ Gen H A Z i := by
  by_contra hn
  push Not at hn
  obtain ⟨φ,c,sub⟩ := exists_cert_of_gen hn
  exact absurd (card_le_card sub) (not_le.mpr (hc.trans_eq c.peel.size))

/-- Suppose that A has no superfluous column, and that some column does not satisfy P. Then there
is a last one: a column F without P such that the others reach all its rows except one row p,
and after p a family C of columns with P is sufficient. The set R consists of rows reached
without F. -/
theorem exists_last [Nonempty E] (gen : ∀ i, Gen H A Z i) (size : A.card = Zᶜ.card)
    (P : E → Prop) (out : ∃ F ∈ A, ¬ P F) :
    ∃ F ∈ A, ¬ P F ∧ ∃ p, H p F ∧ ¬ Gen H (A.erase F) Z p ∧
      (∀ j, H j F → j ≠ p → Gen H (A.erase F) Z j) ∧
      ∃ R : Finset I, (∀ i ∈ R, Gen H (A.erase F) Z i) ∧
        ∃ C ⊆ A, (∀ f ∈ C, P f) ∧ ∀ i, Gen H C (insert p R) i := by
  -- take F such that the others reach as much as possible
  let R : E → Finset I := fun F => univ.filter fun i => Gen H (A.erase F) Z i
  have mR : ∀ F i, i ∈ R F ↔ Gen H (A.erase F) Z i := fun F i => by simp [R]
  obtain ⟨F₀,hF₀,nF₀⟩ := out
  obtain ⟨F,hF,top⟩ := (A.filter fun f => ¬ P f).exists_max_image (fun F => (R F).card)
    ⟨F₀,mem_filter.mpr ⟨hF₀,nF₀⟩⟩
  obtain ⟨hF,nF⟩ := mem_filter.mp hF
  -- p is the only row of F which the others do not reach
  obtain ⟨p,np,ip,op⟩ : ∃ p, ¬ Gen H (A.erase F) Z p ∧ H p F ∧
      ∀ j, H j F → j ≠ p → Gen H (A.erase F) Z j := by
    by_contra hn
    push Not at hn
    obtain ⟨i,hi⟩ := not_gen (H := H) (A := A.erase F) (Z := Z)
      ((card_erase_lt_of_mem hF).trans_eq size)
    refine hi ((gen i).closed _ (fun i h => .root h) fun i f hf hi' ih => ?_)
    by_cases e : f = F
    · subst e
      by_contra no
      obtain ⟨j,h1,h2,h3⟩ := hn i no hi'
      exact h3 (ih j h1 h2)
    · exact .step (mem_erase.mpr ⟨e,hf⟩) hi' ih
  refine ⟨F,hF,nF,p,ip,np,op,R F,fun i h => (mR F i).mp h,A.filter P,filter_subset _ _,
    fun f hf => (mem_filter.mp hf).2,?_⟩
  by_contra hn
  -- otherwise another column q without P can be used later than F
  obtain ⟨q,f,hf,hq,nq,oq⟩ : ∃ q, ∃ f ∈ A, H q f ∧
      ¬ Gen H (A.filter P) (insert p (R F)) q ∧
      ∀ j, H j f → j ≠ q → Gen H (A.filter P) (insert p (R F)) j := by
    by_contra hc
    push Not at hc
    refine hn fun i => (gen i).closed _ (fun i h => .root (mem_insert_of_mem
      ((mR F i).mpr (.root h)))) fun i f hf hi ih => ?_
    by_contra no
    obtain ⟨j,h1,h2,h3⟩ := hc i f hf hi no
    exact h3 (ih j h1 h2)
  have nf : ¬ P f := fun h => nq (.step (mem_filter.mpr ⟨hf,h⟩) hq oq)
  have base : ∀ i, Gen H (A.erase F) Z i → Gen H (A.erase f) Z i := by
    intro i hi
    induction hi with
    | root h => exact .root h
    | @step i g h1 h2 h3 ih =>
      refine .step (mem_erase.mpr ⟨?_,mem_of_mem_erase h1⟩) h2 ih
      rintro rfl
      refine nq (.root (mem_insert_of_mem ((mR F q).mpr ?_)))
      by_cases e : q = i
      · exact e ▸ .step h1 h2 h3
      · exact h3 q hq e
  have ne : F ≠ f := by
    rintro rfl
    by_cases e : q = p
    · exact nq (.root (e ▸ mem_insert_self _ _))
    · exact nq (.root (mem_insert_of_mem ((mR F q).mpr (op q hq e))))
  have more : R F ⊂ R f := by
    refine ⟨fun i hi => (mR f i).mpr (base i ((mR F i).mp hi)),fun sub => np ?_⟩
    exact (mR F p).mp (sub ((mR f p).mpr (.step (mem_erase.mpr ⟨ne,hF⟩) ip
      fun j hj nj => base j (op j hj nj))))
  exact absurd (top f (mem_filter.mpr ⟨hf,nf⟩)) (not_le.mpr (card_lt_card more))

/-- Exchange F for G. If the new family reaches the row p from `exists_last`, it is peelable. -/
theorem peelable_of_last [Nonempty E] {P : E → Prop} {F G : E} {p : I} {R : Finset I} {C : Finset E}
    (size : A.card = Zᶜ.card) (hF : F ∈ A) (nF : ¬ P F) (hG : G ∉ A)
    (hR : ∀ i ∈ R, Gen H (A.erase F) Z i) (sub : C ⊆ A) (hC : ∀ f ∈ C, P f)
    (rest : ∀ i, Gen H C (insert p R) i)
    (hp : Gen H (insert G (A.erase F)) Z p) : Peelable H (insert G (A.erase F)) := by
  have gen : ∀ i, Gen H (insert G (A.erase F)) Z i := by
    intro i
    refine (rest i).trans (fun f hf => ?_) fun i hi => ?_
    · exact mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; exact nF (hC _ hf),sub hf⟩)
    · rcases mem_insert.mp hi with rfl | hi
      · exact hp
      · exact (hR i hi).trans (subset_insert _ _) fun i h => .root h
  have hc : (insert G (A.erase F)).card ≤ Zᶜ.card := by
    rw [card_insert_of_notMem (fun h => hG (mem_of_mem_erase h)),card_erase_add_one hF,size]
  obtain ⟨φ,c,e⟩ := exists_cert_of_card gen hc
  exact ⟨_,e ▸ c.peel⟩

end Exchange
