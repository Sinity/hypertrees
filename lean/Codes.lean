/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-! Deterministic collapse encoding in a finite incidence system.
S is the set still inactive (roots are outside it), F the untested facets.
A code counts misses, so the one-based demand is c i + 1. -/
noncomputable section
namespace Collapse
open Finset
open scoped Classical
variable {I E : Type} [DecidableEq I] [DecidableEq E]
variable (H : I → E → Prop)

def Only (S : Finset I) (i : I) (e : E) : Prop :=
  H i e ∧ ∀ j ∈ S, H j e → j = i

def offers (S : Finset I) (F : Finset E) (i : I) :=
  F.filter (Only H S i)

def Park (S : Finset I) (F : Finset E) (c : I → ℕ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ i ∈ T, c i < (offers H T F i).card

/-- Smaller time means earlier in reverse collapse order. -/
def Valid (S : Finset I) (F : Finset E) (f : I → E) (t : I → ℕ) : Prop :=
  ∀ i ∈ S, f i ∈ F ∧ H i (f i) ∧ ∀ j ∈ S, H j (f i) → j ≠ i → t j < t i

variable {H} {S T : Finset I} {F : Finset E} {i j : I} {e : E}
  {c : I → ℕ} {f : I → E} {t : I → ℕ}

omit [DecidableEq I] [DecidableEq E] in
lemma Only.mono (h : Only H S i e) (hT : T ⊆ S) : Only H T i e :=
  ⟨h.1, fun j hj => h.2 j (hT hj)⟩

omit [DecidableEq I] [DecidableEq E] in
lemma Valid.ready (h : Valid H S F f t) (hne : S.Nonempty) :
    ∃ i ∈ S, f i ∈ offers H S F i := by
  obtain ⟨i,hi,hm⟩ := S.exists_min_image t hne
  obtain ⟨hf,ha,hb⟩ := h i hi
  exact ⟨i,hi,mem_filter.mpr ⟨hf,ha,fun j hj he =>
    Classical.byContradiction fun hn => (hm j hj).not_gt (hb j hj he hn)⟩⟩

omit [DecidableEq I] in
lemma Valid.restrict (h : Valid H S F f t) (hT : T ⊆ S)
    (ho : Only H S i e) (skip : i ∈ T → f i ≠ e) :
    Valid H T (F.erase e) f t := by
  intro j hj
  obtain ⟨hf,ha,hb⟩ := h j (hT hj)
  refine ⟨mem_erase.mpr ⟨?_,hf⟩,ha,fun k hk => hb k (hT hk)⟩
  intro he
  have heq := ho.2 j (hT hj) (he ▸ ha)
  subst j
  exact skip hj he

/-- A deterministic rule for choosing an eligible pair. -/
structure Policy (H : I → E → Prop) where
  next : Finset I → Finset E → I → E → Prop
  sound : ∀ {S F i e}, next S F i e → i ∈ S ∧ e ∈ offers H S F i
  unique : ∀ {S F i e j d}, next S F i e → next S F j d → i = j ∧ e = d
  live : ∀ {S F}, (∃ i ∈ S, (offers H S F i).Nonempty) → ∃ i e, next S F i e

def policy (H : I → E → Prop) : Policy H := by
  let P := fun (S : Finset I) (F : Finset E) (p : I × E) =>
    p.1 ∈ S ∧ p.2 ∈ offers H S F p.1
  refine ⟨fun S F i e => ∃ h : ∃ p, P S F p, h.choose = (i,e), ?_, ?_, ?_⟩
  · rintro S F i e ⟨h,hh⟩
    exact show P S F (i,e) from hh ▸ h.choose_spec
  · rintro S F i e j d ⟨h,hh⟩ ⟨_,hk⟩
    exact Prod.mk.inj (hh.symm.trans hk)
  · rintro S F ⟨i,hi,e,he⟩
    have h : ∃ p, P S F p := ⟨(i,e),hi,he⟩
    exact ⟨_,_,h,rfl⟩

/-- The state after a test deletes e globally. All subsequent inactive sets
are subsets of S, so no other inactive pivot can ever use it. -/
inductive Run (p : Policy H) : Finset I → Finset E → (I → ℕ) → Finset E → Prop
  | done {F : Finset E} {c : I → ℕ} : Run p ∅ F c ∅
  | hit {S : Finset I} {F : Finset E} {c : I → ℕ} {B : Finset E} {i : I} {e : E} : p.next S F i e → c i = 0 →
      Run p (S.erase i) (F.erase e) c B → Run p S F c (insert e B)
  | miss {S : Finset I} {F : Finset E} {c : I → ℕ} {B : Finset E} {i : I} {e : E} : p.next S F i e → 0 < c i →
      Run p S (F.erase e) (Function.update c i (c i - 1)) B → Run p S F c B

variable {p : Policy H} {B C : Finset E}

theorem Run.deterministic (h : Run p S F c B) (k : Run p S F c C) : B = C := by
  induction h generalizing C with
  | done =>
    cases k with
    | done => rfl
    | hit a _ _ | miss a _ _ => exact absurd (p.sound a).1 (notMem_empty _)
  | hit a z _ ih =>
    cases k with
    | done => exact absurd (p.sound a).1 (notMem_empty _)
    | hit b _ r =>
      obtain ⟨rfl,rfl⟩ := p.unique a b
      rw [ih r]
    | miss b u _ =>
      obtain ⟨rfl,rfl⟩ := p.unique a b
      omega
  | miss a u _ ih =>
    cases k with
    | done => exact absurd (p.sound a).1 (notMem_empty _)
    | hit b z _ =>
      obtain ⟨rfl,rfl⟩ := p.unique a b
      omega
    | miss b _ r =>
      obtain ⟨rfl,rfl⟩ := p.unique a b
      exact ih r

theorem encode (p : Policy H) (h : Valid H S F f t) :
    ∃ c : I → ℕ, (∀ i ∉ S, c i = 0) ∧ Run p S F c (S.image f) := by
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨j,hj,hf⟩ := h.ready hn
      obtain ⟨i,e,a⟩ := p.live ⟨j,hj,_,hf⟩
      obtain ⟨hi,he⟩ := p.sound a
      obtain ⟨heF,ho⟩ := mem_filter.mp he
      have sub := erase_ssubset heF
      by_cases eq : f i = e
      · obtain ⟨c,hc,r⟩ := ih _ sub (h.restrict (erase_subset i S) ho
          (fun hi' => False.elim (notMem_erase i S hi')))
        refine ⟨c,fun k hk => hc k (fun h' => hk (mem_erase.mp h').2),?_⟩
        have im : S.image f = insert e ((S.erase i).image f) := by
          rw [← eq, ← image_insert, insert_erase hi]
        rw [im]
        exact .hit a (hc i (notMem_erase i S)) r
      · obtain ⟨c,hc,r⟩ := ih _ sub (h.restrict (Subset.refl S) ho (fun _ => eq))
        refine ⟨Function.update c i (c i + 1), ?_, .miss a (by simp) ?_⟩
        · intro k hk
          have ne : k ≠ i := fun hki => hk (hki.symm ▸ hi)
          simp [ne,hc k hk]
        · simpa using r
    · rw [not_nonempty_iff_eq_empty.mp hn, image_empty]
      exact ⟨fun _ => 0, fun _ _ => rfl, .done⟩

omit [DecidableEq I] in
lemma offers_erase : offers H S (F.erase e) i = (offers H S F i).erase e := by
  ext d
  simp [offers, and_assoc]

lemma miss_transfer (a : e ∈ offers H S F i) (u : 0 < c i)
    (ht : T ⊆ S) (hj : j ∈ T) :
    Function.update c i (c i - 1) j < (offers H T (F.erase e) j).card ↔
      c j < (offers H T F j).card := by
  obtain ⟨he,ho⟩ := mem_filter.mp a
  rw [offers_erase]
  by_cases eq : j = i
  · subst j
    have hm : e ∈ offers H T F i := mem_filter.mpr ⟨he,ho.mono ht⟩
    have := card_erase_add_one hm
    rw [Function.update_self]
    omega
  · have hm : e ∉ offers H T F j :=
      fun h => eq (ho.2 j (ht hj) (mem_filter.mp h).2.1)
    rw [Function.update_of_ne eq,erase_eq_of_notMem hm]

omit [DecidableEq I] in
lemma hit_transfer (a : e ∈ offers H S F i) (ht : T ⊆ S) (hj : j ∈ T)
    (hi : i ∉ T) : offers H T (F.erase e) j = offers H T F j := by
  rw [offers_erase, erase_eq_of_notMem]
  intro h
  exact hi (((mem_filter.mp a).2.2 j (ht hj) (mem_filter.mp h).2.1) ▸ hj)

theorem Run.park (r : Run p S F c B) : Park H S F c := by
  induction r with
  | done =>
    rintro T ht ⟨i,hi⟩
    exact absurd (ht hi) (notMem_empty _)
  | @hit S F c B i e a z _ ih =>
    intro T ht hn
    obtain ⟨_,he⟩ := p.sound a
    by_cases hi : i ∈ T
    · obtain ⟨hf,ho⟩ := mem_filter.mp he
      exact ⟨i,hi,by rw [z]; exact card_pos.mpr ⟨e,mem_filter.mpr ⟨hf,ho.mono ht⟩⟩⟩
    · obtain ⟨j,hj,hc⟩ := ih T (subset_erase.mpr ⟨ht,hi⟩) hn
      rw [hit_transfer he ht hj hi] at hc
      exact ⟨j,hj,hc⟩
  | miss a u _ ih =>
    intro T ht hn
    obtain ⟨j,hj,hc⟩ := ih T ht hn
    exact ⟨j,hj,(miss_transfer (p.sound a).2 u ht hj).mp hc⟩

theorem Park.run (h : Park H S F c) (p : Policy H) : ∃ B, Run p S F c B := by
  induction F using Finset.strongInductionOn generalizing S c with
  | _ F ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨j,hj,hc⟩ := h S (Subset.refl _) hn
      obtain ⟨i,e,a⟩ := p.live (F := F) ⟨j,hj,card_pos.mp (Nat.zero_lt_of_lt hc)⟩
      obtain ⟨_,he⟩ := p.sound a
      have sub := erase_ssubset (mem_filter.mp he).1
      by_cases z : c i = 0
      · have hk : Park H (S.erase i) (F.erase e) c := by
          intro T ht hne
          have ts := ht.trans (erase_subset i S)
          obtain ⟨k,hk,hb⟩ := h T ts hne
          rw [← hit_transfer he ts hk (fun hi => notMem_erase i S (ht hi))] at hb
          exact ⟨k,hk,hb⟩
        obtain ⟨B,r⟩ := ih _ sub hk
        exact ⟨_,.hit a z r⟩
      · have u : 0 < c i := by omega
        have hk : Park H S (F.erase e) (Function.update c i (c i - 1)) := by
          intro T ht hne
          obtain ⟨k,hk,hb⟩ := h T ht hne
          exact ⟨k,hk,(miss_transfer he u ht hk).mpr hb⟩
        obtain ⟨B,r⟩ := ih _ sub hk
        exact ⟨_,.miss a u r⟩
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨_,.done⟩

/-- An activation path in the *original* incidence system. -/
inductive Path (H : I → E → Prop) (F : Finset E) (c : I → ℕ) : Finset I → Prop
  | done : Path H F c ∅
  | step {S : Finset I} {i : I} : i ∈ S → c i < (offers H S F i).card →
      Path H F c (S.erase i) → Path H F c S

omit [DecidableEq E] in
lemma Path.lift {G : Finset E} {d : I → ℕ} (h : Path H F c S)
    (go : ∀ T ⊆ S, ∀ j ∈ T, c j < (offers H T F j).card →
      d j < (offers H T G j).card) : Path H G d S := by
  induction h with
  | done => exact .done
  | @step S i hi h ih' ih =>
    exact .step hi (go S (Subset.refl _) i hi h)
      (ih fun T ht => go T (ht.trans (erase_subset i S)))

theorem Run.path (r : Run p S F c B) : Path H F c S := by
  induction r with
  | done => exact .done
  | @hit S F c B i e a z _ ih =>
    obtain ⟨hi,he⟩ := p.sound a
    refine .step hi (by rw [z]; exact card_pos.mpr ⟨_,he⟩) (ih.lift ?_)
    intro T ht j hj h
    rwa [hit_transfer he (ht.trans (erase_subset i S)) hj
      (fun hi' => notMem_erase i S (ht hi'))] at h
  | miss a u _ ih =>
    exact ih.lift fun _ ht _ hj => (miss_transfer (p.sound a).2 u ht hj).mp

omit [DecidableEq E] in
/-- A feasible order suffices even if the replay policy picks a different order. -/
theorem Path.park (r : Path H F c S) : Park H S F c := by
  induction r with
  | done =>
    rintro T ht ⟨i,hi⟩
    exact absurd (ht hi) (notMem_empty _)
  | @step S i _ h _ ih =>
    intro T ht hn
    by_cases hi : i ∈ T
    · refine ⟨i,hi,lt_of_lt_of_le h (card_le_card ?_)⟩
      intro e he
      obtain ⟨hf,ho⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hf,ho.mono ht⟩
    · exact ih T (subset_erase.mpr ⟨ht,hi⟩) hn

theorem local_iff (p : Policy H) : Path H F c S ↔ ∃ B, Run p S F c B := by
  constructor
  · exact fun h => h.park.run p
  · rintro ⟨_,r⟩
    exact r.path

def inside (H : I → E → Prop) (S : Finset I) (F : Finset E) :=
  F.filter fun e => ∀ j ∈ S, ¬ H j e

/-- All offers become internal exactly when the pivot activates. -/
theorem gain (hi : i ∈ S) :
    (inside H (S.erase i) F).card = (inside H S F).card + (offers H S F i).card := by
  have sub : inside H S F ⊆ inside H (S.erase i) F := by
    intro e he
    obtain ⟨hf,ho⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hf,fun j hj => ho j (mem_erase.mp hj).2⟩
  have diff : inside H (S.erase i) F \ inside H S F = offers H S F i := by
    ext e
    rw [mem_sdiff,inside,inside,offers,mem_filter,mem_filter,mem_filter]
    constructor
    · rintro ⟨⟨hf,h⟩,hn⟩
      refine ⟨hf,?_,?_⟩
      · by_contra he
        apply hn
        refine ⟨hf,?_⟩
        intro j hj
        by_cases eq : j = i
        · exact eq.symm ▸ he
        · exact h j (mem_erase.mpr ⟨eq,hj⟩)
      · intro j hj he
        exact Classical.byContradiction fun ne => h j (mem_erase.mpr ⟨ne,hj⟩) he
    · rintro ⟨hf,ha,hb⟩
      exact ⟨⟨hf,fun j hj he => (mem_erase.mp hj).1 (hb j (mem_erase.mp hj).2 he)⟩,
        fun h => h.2 i hi ha⟩
  have h := card_sdiff_add_card_eq_card sub
  rw [diff,add_comm] at h
  exact h.symm

/-- A prefix, indexed by initial and residual inactive sets. -/
inductive Reach (H : I → E → Prop) (F : Finset E) (c : I → ℕ) :
    Finset I → Finset I → Prop
  | refl {S : Finset I} : Reach H F c S S
  | step {S T : Finset I} {i : I} : i ∈ S → c i < (offers H S F i).card →
      Reach H F c (S.erase i) T → Reach H F c S T

omit [DecidableEq E] in
lemma Reach.subset (r : Reach H F c S T) : T ⊆ S := by
  induction r with
  | refl => exact Subset.refl _
  | step _ _ _ ih => exact ih.trans (erase_subset _ _)

theorem Reach.budget (r : Reach H F c S T) :
    (inside H S F).card + ∑ j ∈ S \ T, (c j + 1) ≤ (inside H T F).card := by
  induction r with
  | refl => simp
  | @step S T i hi h r ih =>
    have hn : i ∉ T := fun ht => notMem_erase i S (r.subset ht)
    have he : S \ T = insert i (S.erase i \ T) := by
      ext k
      by_cases eq : k = i
      · simp [eq,hi,hn]
      · simp [eq]
    rw [he,sum_insert (by simp)]
    rw [gain hi] at ih
    omega

def Degree (H : I → E → Prop) (F : Finset E) (b : ℕ) : Prop :=
  ∀ i, (F.filter (H i)).card ≤ b

omit [DecidableEq I] [DecidableEq E] in
lemma Degree.bound {b : ℕ} (h : Degree H F b) (S : Finset I) (i : I) :
    (offers H S F i).card ≤ b := by
  apply le_trans _ (h i)
  exact card_le_card fun e he =>
    mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩

/-- Strict overshoot by less than one degree at the first integer crossing.
The returned suffix is still completable. -/
theorem Path.cross {b m : ℕ} (r : Path H F c S) (deg : Degree H F b)
    (lo : (inside H S F).card < m) (hi : m ≤ F.card) :
    ∃ T, Reach H F c S T ∧ Path H F c T ∧ m ≤ (inside H T F).card ∧
      (inside H T F).card < m + b ∧
      (inside H S F).card + ∑ j ∈ S \ T, (c j + 1) < m + b := by
  induction r with
  | done =>
    simp [inside] at lo
    omega
  | @step S i hp h r ih =>
    by_cases hlt : (inside H (S.erase i) F).card < m
    · obtain ⟨T,ht,hr,hl,hu,_⟩ := ih hlt
      have reach : Reach H F c S T := .step hp h ht
      exact ⟨T,reach,hr,hl,hu,lt_of_le_of_lt reach.budget hu⟩
    · have reach : Reach H F c S (S.erase i) := .step hp h .refl
      have hu : (inside H (S.erase i) F).card < m + b := by
        rw [gain hp]
        have := deg.bound S i
        omega
      exact ⟨_,reach,r,le_of_not_gt hlt,hu,lt_of_le_of_lt reach.budget hu⟩

lemma Run.subset (r : Run p S F c B) : B ⊆ F := by
  induction r with
  | done => exact empty_subset _
  | hit a _ _ ih =>
    exact insert_subset (mem_filter.mp (p.sound a).2).1 (ih.trans (erase_subset _ _))
  | miss _ _ _ ih => exact ih.trans (erase_subset _ _)

/-- The support alone decides all branches for fixed roots. -/
theorem Run.uniqueCode {d : I → ℕ} (h : Run p S F c B) (k : Run p S F d C)
    (eq : B = C) : ∀ i ∈ S, c i = d i := by
  induction h generalizing C d with
  | done => simp
  | @hit S F c B i e a z r ih =>
    cases k with
    | done => exact absurd (p.sound a).1 (notMem_empty _)
    | @hit _ _ _ D j g b w s =>
      obtain ⟨rfl,rfl⟩ := p.unique a b
      have hB : e ∉ B := fun he => notMem_erase e F (r.subset he)
      have hD : e ∉ D := fun he => notMem_erase e F (s.subset he)
      have same := congrArg (fun X : Finset E => X.erase e) eq
      simp only [erase_insert hB,erase_insert hD] at same
      intro l hl
      by_cases hl' : l = i
      · subst l
        exact z.trans w.symm
      · exact ih s same l (mem_erase.mpr ⟨hl',hl⟩)
    | miss b _ s =>
      obtain ⟨rfl,rfl⟩ := p.unique a b
      exact False.elim (notMem_erase e F (s.subset (eq ▸ mem_insert_self e B)))
  | @miss S F c B i e a u r ih =>
    cases k with
    | done => exact absurd (p.sound a).1 (notMem_empty _)
    | @hit _ _ _ D j g b _ s =>
      obtain ⟨rfl,rfl⟩ := p.unique a b
      exact False.elim (notMem_erase e F (r.subset (eq.symm ▸ mem_insert_self e D)))
    | miss b v s =>
      obtain ⟨rfl,rfl⟩ := p.unique a b
      intro l hl
      have h' := ih s eq l hl
      by_cases hl' : l = i
      · subst l
        simp only [Function.update_self] at h'
        omega
      · simpa [hl'] using h'

/-- List-free presentation of a forward sequence of degree-one removals.
The tail has no facet incident to the ridge just removed. -/
inductive Peel (H : I → E → Prop) : Finset I → Finset E → Prop
  | nil : Peel H ∅ ∅
  | cons {S : Finset I} {B : Finset E} {i : I} {e : E} : i ∉ S → H i e → (∀ d ∈ B, ¬ H i d) →
      Peel H S B → Peel H (insert i S) (insert e B)

lemma Peel.size (h : Peel H S B) : S.card = B.card := by
  induction h with
  | nil => rfl
  | cons hi he free _ ih =>
    rw [card_insert_of_notMem hi,card_insert_of_notMem (fun hd => free _ hd he),ih]

theorem Peel.valid [Nonempty E] (h : Peel H S B) (sub : B ⊆ F) :
    ∃ f t, Valid H S F f t ∧ S.image f = B ∧ ∀ j ∈ S, t j < S.card := by
  induction h with
  | nil =>
    exact ⟨fun _ => Classical.arbitrary E,fun _ => 0,by simp [Valid]⟩
  | @cons S B i e hi he free _ ih =>
    obtain ⟨f,t,hv,him,ht⟩ := ih ((subset_insert _ _).trans sub)
    let g := Function.update f i e
    let u := Function.update t i S.card
    have old : ∀ j ∈ S, g j = f j ∧ u j = t j := by
      intro j hj
      have ne : j ≠ i := fun h => hi (h ▸ hj)
      simp [g,u,ne]
    refine ⟨g,u,?_,?_,?_⟩
    · intro j hjAll
      rcases mem_insert.mp hjAll with rfl | hj
      · rw [show g j = e by simp [g],show u j = S.card by simp [u]]
        refine ⟨sub (mem_insert_self _ _),he,?_⟩
        intro k hk _ ne
        have hks := (mem_insert.mp hk).resolve_left ne
        rw [(old k hks).2]
        exact ht k hks
      · obtain ⟨hf,ha,hb⟩ := hv j hj
        rw [(old j hj).1,(old j hj).2]
        refine ⟨hf,ha,?_⟩
        intro k hk ha' ne
        rcases mem_insert.mp hk with rfl | hk
        · exact False.elim (free _ (him ▸ mem_image_of_mem f hj) ha')
        · rw [(old k hk).2]
          exact hb k hk ha' ne
    · rw [image_insert,show g i = e by simp [g],
        image_congr (fun j hj => (old j hj).1),him]
    · rw [card_insert_of_notMem hi]
      intro j hjAll
      rcases mem_insert.mp hjAll with rfl | hj
      · simp [u]
      · rw [(old j hj).2]
        exact Nat.lt_succ_of_lt (ht j hj)

theorem Valid.peel (h : Valid H S F f t) : Peel H S (S.image f) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,hm⟩ := S.exists_max_image t hn
      have hv : Valid H (S.erase i) F f t := by
        intro j hj
        obtain ⟨hf,ha,hb⟩ := h j (mem_erase.mp hj).2
        exact ⟨hf,ha,fun k hk => hb k (mem_erase.mp hk).2⟩
      have free : ∀ d ∈ (S.erase i).image f, ¬ H i d := by
        intro d hd
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
        obtain ⟨ne,hj'⟩ := mem_erase.mp hj
        exact fun ha => (hm j hj').not_gt ((h j hj').2.2 i hi ha ne.symm)
      have hp := Peel.cons (notMem_erase i S) (h i hi).2.1 free (ih _ (erase_ssubset hi) hv)
      rwa [← image_insert,insert_erase hi] at hp
    · rw [not_nonempty_iff_eq_empty.mp hn,image_empty]
      exact .nil

lemma Peel.snoc (h : Peel H S B) (hi : i ∉ S) (he : H i e)
    (ho : ∀ j ∈ S, ¬ H j e) : Peel H (insert i S) (insert e B) := by
  induction h with
  | nil => exact .cons (notMem_empty _) he (by simp) .nil
  | @cons S B j d hj hd free _ ih =>
    have ne : i ≠ j := fun eq => hi (mem_insert.mpr (.inl eq))
    rw [insert_comm i j,insert_comm e d]
    refine .cons (by simp [ne.symm,hj]) hd ?_ (ih (fun h => hi (mem_insert_of_mem h))
      (fun k hk => ho k (mem_insert_of_mem hk)))
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact ho j (mem_insert_self _ _)
    · exact free g hg

theorem Run.peel (r : Run p S F c B) : Peel H S B := by
  induction r with
  | done => exact .nil
  | @hit S F c B i e a _ _ ih =>
    obtain ⟨hi,he⟩ := p.sound a
    have ho := (mem_filter.mp he).2
    have h := ih.snoc (notMem_erase i S) ho.1
      (fun j hj h => (mem_erase.mp hj).1 (ho.2 j (mem_erase.mp hj).2 h))
    rwa [insert_erase hi] at h
  | miss _ _ _ ih => exact ih

theorem Peel.encode (h : Peel H S B) (sub : B ⊆ F) (p : Policy H) :
    ∃ c : I → ℕ, (∀ i ∉ S, c i = 0) ∧ Run p S F c B := by
  by_cases hn : B.Nonempty
  · obtain ⟨e,_⟩ := hn
    let _ : Nonempty E := ⟨e⟩
    obtain ⟨f,t,hv,him,_⟩ := h.valid sub
    rw [← him]
    exact Collapse.encode p hv
  · have hb := not_nonempty_iff_eq_empty.mp hn
    have hs : S = ∅ := card_eq_zero.mp (h.size.trans (by simp [hb]))
    rw [hs,hb]
    exact ⟨fun _ => 0,fun _ _ => rfl,.done⟩

/-- The direct certificate from a degree-one sequence. Every replay path
has the prefix budget, and each eligible integer level admits a crossing. -/
theorem Peel.certificate {b : ℕ} (h : Peel H S B) (sub : B ⊆ F)
    (p : Policy H) (deg : Degree H F b) :
    ∃ c : I → ℕ, (∀ i ∉ S, c i = 0) ∧ Run p S F c B ∧ Park H S F c ∧
      Path H F c S ∧ (∀ T, Reach H F c S T →
        (inside H S F).card + ∑ j ∈ S \ T, (c j + 1) ≤ (inside H T F).card) ∧
      ∀ m, (inside H S F).card < m → m ≤ F.card →
        ∃ T, Reach H F c S T ∧ Path H F c T ∧ m ≤ (inside H T F).card ∧
          (inside H T F).card < m + b ∧
          (inside H S F).card + ∑ j ∈ S \ T, (c j + 1) < m + b := by
  obtain ⟨c,hc,r⟩ := h.encode sub p
  exact ⟨c,hc,r,r.park,r.path,fun _ ht => ht.budget,fun _ => r.path.cross deg⟩

def decode (p : Policy H) (S : Finset I) (F : Finset E) (c : I → ℕ) :=
  if h : ∃ B, Run p S F c B then h.choose else ∅

theorem Park.decode_run (h : Park H S F c) (p : Policy H) :
    Run p S F c (decode p S F c) := by
  rw [decode,dite_eq_left (h.run p)]
  exact (h.run p).choose_spec

variable [Fintype I]

/-- Exactly one padding of each nonroot vector. -/
def codes (H : I → E → Prop) (S : Finset I) (F : Finset E) (b : ℕ) :=
  (univ : Finset (I → Fin b)).filter fun x =>
    (∀ i ∉ S, (x i).val = 0) ∧ Park H S F (fun i => (x i).val)

def supports (H : I → E → Prop) (S : Finset I) (F : Finset E) :=
  F.powerset.filter (Peel H S)

variable {b : ℕ}

theorem fixed (hb : 0 < b) (deg : Degree H F b) (S : Finset I) :
    (supports H S F).card = (codes H S F b).card := by
  let p := policy H
  let D := fun x : I → Fin b => decode p S F (fun i => (x i).val)
  have run : ∀ x ∈ codes H S F b, Run p S F (fun i => (x i).val) (D x) :=
    fun _ hx => (mem_filter.mp hx).2.2.decode_run p
  have im : supports H S F = (codes H S F b).image D := by
    ext B
    constructor
    · intro h
      obtain ⟨hs,hp⟩ := mem_filter.mp h
      obtain ⟨c,hc,r⟩ := hp.encode (mem_powerset.mp hs) p
      have small : ∀ i, c i < b := by
        intro i
        by_cases hi : i ∈ S
        · obtain ⟨j,hj,hlt⟩ := r.park {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
          obtain rfl := mem_singleton.mp hj
          exact lt_of_lt_of_le hlt (deg.bound _ _)
        · rw [hc i hi]
          exact hb
      let x : I → Fin b := fun i => ⟨c i,small i⟩
      have hx : x ∈ codes H S F b := mem_filter.mpr ⟨mem_univ _,hc,r.park⟩
      exact mem_image.mpr ⟨x,hx,(run x hx).deterministic r⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr (run x hx).subset,(run x hx).peel⟩
  rw [im,card_image_iff]
  intro x hx y hy eq
  funext i
  apply Fin.ext
  by_cases hi : i ∈ S
  · exact (run x hx).uniqueCode (run y hy) eq i hi
  · exact ((mem_filter.mp hx).2.1 i hi).trans ((mem_filter.mp hy).2.1 i hi).symm

/-- All supports with s removals, without fixing their pivot set. -/
def allSupports (H : I → E → Prop) (F : Finset E) (s : ℕ) :=
  F.powerset.filter fun B => B.card = s ∧ ∃ S, Peel H S B

theorem lower (hb : 0 < b) (deg : Degree H F b) (S : Finset I) :
    (codes H S F b).card ≤ (allSupports H F S.card).card := by
  rw [← fixed hb deg]
  apply card_le_card
  intro B h
  obtain ⟨hs,hp⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hs,hp.size.symm,S,hp⟩

theorem count (hb : 0 < b) (deg : Degree H F b) (s K : ℕ)
    (cap : ∀ S : Finset I, S.card = s → (codes H S F b).card ≤ K) :
    (allSupports H F s).card ≤ (Fintype.card I).choose s * K := by
  let P := (univ : Finset I).powersetCard s
  have sub : allSupports H F s ⊆ P.biUnion (fun S => supports H S F) := by
    intro B h
    obtain ⟨hs,hb',S,hp⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨S,mem_powersetCard_univ.mpr (hp.size.trans hb'),
      mem_filter.mpr ⟨hs,hp⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ S ∈ P, (supports H S F).card := card_biUnion_le
    _ ≤ ∑ _S ∈ P, K := by
      apply sum_le_sum
      intro S hS
      rw [fixed hb deg]
      exact cap S (mem_powersetCard_univ.mp hS)
    _ = _ := by simp [P,card_powersetCard]


section Simplex
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Ridge (V : Type) [Fintype V] (d : ℕ) := ↥((univ : Finset V).powersetCard d)
def inc {d : ℕ} (i : Ridge V d) (e : Finset V) := i.val ⊆ e
def facets (V : Type) [Fintype V] (d : ℕ) := (univ : Finset V).powersetCard (d+1)

lemma simplex_degree (d : ℕ) :
    Degree (inc (V := V) (d := d)) (facets V d) (Fintype.card V - d) := by
  intro i
  have hi := (mem_powersetCard.mp i.property).2
  have eq : ((facets V d).filter (inc i)) =
      ((univ : Finset V).powersetCard (d+1)).filter (i.val ⊆ ·) := by
    ext e
    simp [facets,inc]
  have h := card_filter_powersetCard_subset i.val univ (d+1) (subset_univ _) (by omega)
  rw [hi,card_univ] at h
  have eq' : (Finset.filter (inc i) (facets V d)).card ≤ Fintype.card V - d := by
    rw [eq,h]
    simp
  exact eq'

theorem simplex {d : ℕ} (hd : d < Fintype.card V) (s K : ℕ)
    (cap : ∀ S : Finset (Ridge V d), S.card = s →
      (codes inc S (facets V d) (Fintype.card V - d)).card ≤ K) :
    (allSupports (inc (d := d)) (facets V d) s).card ≤
      ((Fintype.card V).choose d).choose s * K := by
  have h := count (Nat.sub_pos_of_lt hd) (simplex_degree d) s K cap
  simpa [Ridge,Fintype.card_coe,card_powersetCard] using h
end Simplex

end Collapse
