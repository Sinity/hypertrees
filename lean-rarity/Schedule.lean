/- SPDX-License-Identifier: Apache-2.0 -/
import Extract

/-! Positions of the ridges in an activation order and thresholds for every star. -/
noncomputable section
namespace Rarity.Rate
open Finset
open scoped Classical

/-- Positions along an activation path. Roots have position 0. -/
theorem positions {I E : Type} [DecidableEq I] {H : I → E → Prop} {F : Finset E} {c : I → ℕ} {S : Finset I}
    (h : Collapse.Path H F c S) : ∃ pos : I → ℕ, (∀ i ∉ S, pos i = 0) ∧ (∀ i, pos i ≤ S.card) ∧
      ∀ i ∈ S, c i < (F.filter fun f => H i f ∧ ∀ j, H j f → j ≠ i → pos j < pos i).card := by
  induction h with
  | done => exact ⟨fun _ => 0, fun _ _ => rfl, fun _ => le_rfl, fun i hi => absurd hi (notMem_empty i)⟩
  | @step S i hi hc _ ih =>
    obtain ⟨pos, h0, h1, h2⟩ := ih
    have ce := card_erase_add_one hi
    refine ⟨fun j => if j = i then 1 else if j ∈ S then pos j + 1 else 0, ?_, ?_, ?_⟩
    · intro j hj
      have : j ≠ i := fun h => hj (h ▸ hi)
      simp [this, hj]
    · intro j
      have := h1 j
      dsimp only
      split
      · omega
      · split <;> omega
    · intro j hj
      by_cases hji : j = i
      · subst hji
        refine hc.trans_le (card_le_card fun f hf => ?_)
        obtain ⟨a, b, d⟩ := mem_filter.mp hf
        refine mem_filter.mpr ⟨a, b, fun k hk hne => ?_⟩
        have : k ∉ S := fun hh => hne (d k hh hk)
        simp [hne, this]
      · have := h2 j (mem_erase.mpr ⟨hji, hj⟩)
        refine this.trans_le (card_le_card fun f hf => ?_)
        obtain ⟨a, b, d⟩ := mem_filter.mp hf
        refine mem_filter.mpr ⟨a, b, fun k hk hne => ?_⟩
        have := d k hk hne
        simp only [hji, hj, ite_true, ite_false]
        split
        · omega
        · split <;> omega

/-- Thresholds which cut a list of positions into `K` groups of size at most `w`. -/
theorem group {ι : Type} (s : Finset ι) (pos : ι → ℕ) (P : ℕ) {K w : ℕ} (hw : s.card ≤ K * w) :
    ∃ a : Fin K → Fin (P+1), ∀ t ≤ P,
      (s.filter fun i => pos i < t ∧ ¬ ∃ j, pos i ≤ (a j).val ∧ (a j).val < t).card ≤ w := by
  let N : ℕ → ℕ := fun p => (s.filter fun i => pos i < p).card
  have N0 : N 0 = 0 := by simp [N]
  have mono : Monotone N := fun p q h => card_le_card fun i hi => by
    obtain ⟨a, b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a, b.trans_le h⟩
  refine ⟨fun j => ⟨Nat.findGreatest (fun p => N p ≤ j.val * w) P,
    Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩, fun t ht => ?_⟩
  rcases Nat.eq_zero_or_pos (N t) with h | h
  · refine (Nat.le_of_eq (card_eq_zero.mpr ?_)).trans (Nat.zero_le _)
    have := card_eq_zero.mp h
    refine filter_eq_empty_iff.mpr fun i hi hh => ?_
    exact filter_eq_empty_iff.mp this hi hh.1
  have Ns : N t ≤ s.card := card_filter_le _ _
  have w0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h1 | h1
    · subst h1; omega
    · exact h1
  obtain ⟨j, hj⟩ : ∃ j, j = (N t - 1) / w := ⟨_, rfl⟩
  have j1 : j * w < N t := by have := Nat.div_mul_le_self (N t - 1) w; rw [← hj] at this; omega
  have j2 : N t ≤ j * w + w := by
    have := Nat.lt_div_mul_add (a := N t - 1) w0
    rw [← hj] at this
    omega
  have jK : j < K := by
    by_contra hh
    have := Nat.mul_le_mul_right w (not_lt.mp hh); omega
  set A := Nat.findGreatest (fun p => N p ≤ j * w) P with hA
  have a1 : N A ≤ j * w :=
    Nat.findGreatest_spec (P := fun p => N p ≤ j * w) (Nat.zero_le P) (by simp [N0])
  have a2 : A < t := by
    by_contra hh
    have := mono (not_lt.mp hh); omega
  have a3 : j * w < N (A+1) := by
    by_contra hh
    have := Nat.le_findGreatest (P := fun p => N p ≤ j * w) (show A + 1 ≤ P by omega) (not_lt.mp hh)
    omega
  have sub : (s.filter fun i => pos i < t ∧ ¬ ∃ j' : Fin K, pos i ≤
      Nat.findGreatest (fun p => N p ≤ j'.val * w) P ∧
      Nat.findGreatest (fun p => N p ≤ j'.val * w) P < t) ⊆
      (s.filter fun i => pos i < t) \ (s.filter fun i => pos i < A + 1) := by
    intro i hi
    obtain ⟨b1, b2, b3⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨b1, b2⟩, fun hh => b3 ⟨⟨j, jK⟩, ?_, a2⟩⟩
    have := (mem_filter.mp hh).2
    exact Nat.lt_succ_iff.mp this
  refine (card_le_card sub).trans ?_
  rw [card_sdiff_of_subset fun i hi => by
    obtain ⟨a, b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a, by omega⟩]
  change N t - N (A+1) ≤ w
  omega

variable {n d : ℕ}

/-- Position of a set of vertices. -/
def pf (pos : Collapse.Ridge (Fin n) d → ℕ) (s : Finset (Fin n)) : ℕ :=
  if h : s ∈ (univ : Finset (Fin n)).powersetCard d then pos ⟨s, h⟩ else 0

lemma pf_ridge (pos : Collapse.Ridge (Fin n) d → ℕ) (e : Collapse.Ridge (Fin n) d) :
    pf pos e.val = pos e := by rw [pf, dite_eq_left e.2]

/-- Thresholds for all stars. -/
abbrev Sched (n d K P : ℕ) := Collapse.Ridge (Fin n) (d-1) → Fin K → Fin (P+1)

/-- The star of a ridge at a vertex. -/
def star (e : Collapse.Ridge (Fin n) d) (v : Fin n) (hv : v ∈ e.val) : Collapse.Ridge (Fin n) (d-1) :=
  ⟨e.val.erase v, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_erase_of_mem hv, (mem_powersetCard.mp e.2).2]⟩⟩

/-- Rounded time of a ridge at position `x`. -/
def tau {K P : ℕ} (a : Sched n d K P) (e : Collapse.Ridge (Fin n) d) (x : ℕ) : ℕ :=
  (e.val.attach ×ˢ (univ : Finset (Fin K))).sup fun p =>
    if (a (star e p.1.val p.1.2) p.2).val < x then (a (star e p.1.val p.1.2) p.2).val + 1 else 0

lemma tau_le {K P : ℕ} (a : Sched n d K P) (e : Collapse.Ridge (Fin n) d) (x : ℕ) : tau a e x ≤ x :=
  Finset.sup_le fun p _ => by split <;> omega

lemma le_tau {K P : ℕ} (a : Sched n d K P) (e : Collapse.Ridge (Fin n) d) (x : ℕ) {v : Fin n}
    (hv : v ∈ e.val) (j : Fin K) (h : (a (star e v hv) j).val < x) :
    (a (star e v hv) j).val < tau a e x := by
  have := Finset.le_sup (s := e.val.attach ×ˢ (univ : Finset (Fin K)))
    (f := fun p => if (a (star e p.1.val p.1.2) p.2).val < x then
      (a (star e p.1.val p.1.2) p.2).val + 1 else 0) (b := (⟨v, hv⟩, j))
    (mem_product.mpr ⟨mem_attach _ _, mem_univ _⟩)
  simp only [h, ite_true] at this
  exact this

/-- The possible rounded times of a ridge. -/
def vals {K P : ℕ} (a : Sched n d K P) (e : Collapse.Ridge (Fin n) d) : Finset ℕ :=
  insert 0 ((e.val.attach ×ˢ (univ : Finset (Fin K))).image fun p =>
    (a (star e p.1.val p.1.2) p.2).val + 1)

lemma tau_mem {K P : ℕ} (a : Sched n d K P) (e : Collapse.Ridge (Fin n) d) (x : ℕ) :
    tau a e x ∈ vals a e := by
  refine Finset.sup_induction (p := fun y => y ∈ vals a e) (mem_insert_self _ _) ?_ ?_
  · intro x hx y hy
    rcases le_total x y with h | h
    · rwa [sup_eq_right.mpr h]
    · rwa [sup_eq_left.mpr h]
  · intro p hp
    split
    · exact mem_insert_of_mem (mem_image_of_mem _ hp)
    · exact mem_insert_self _ _

lemma vals_card {K P : ℕ} (a : Sched n d K P) (e : Collapse.Ridge (Fin n) d) :
    (vals a e).card ≤ d * K + 1 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (le_of_eq ?_)))
  rw [card_product, card_attach, card_univ, Fintype.card_fin, (mem_powersetCard.mp e.2).2]

lemma vals_lt {K P : ℕ} (a : Sched n d K P) (e : Collapse.Ridge (Fin n) d) {x : ℕ}
    (hx : x ∈ vals a e) : x < P + 2 := by
  rcases mem_insert.mp hx with rfl | h
  · omega
  · obtain ⟨p, _, rfl⟩ := mem_image.mp h
    have := (a (star e p.1.val p.1.2) p.2).2; omega

/-- A list of the possible times. -/
theorem list_vals {K P : ℕ} (a : Sched n d K P) : ∃ tm : Collapse.Ridge (Fin n) d →
    Fin (d * K + 1) → Fin (P+2), ∀ e, ∀ x ∈ vals a e, ∃ i, (tm e i).val = x := by
  have : ∀ e : Collapse.Ridge (Fin n) d, ∃ tm : Fin (d * K + 1) → Fin (P+2),
      ∀ x ∈ vals a e, ∃ i, (tm i).val = x := by
    intro e
    let f := (vals a e).equivFin
    refine ⟨fun i => if h : i.val < (vals a e).card then
      ⟨(f.symm ⟨i.val, h⟩).val, vals_lt a e (f.symm ⟨i.val, h⟩).2⟩ else ⟨0, by omega⟩, fun x hx => ?_⟩
    refine ⟨⟨(f ⟨x, hx⟩).val, (f ⟨x, hx⟩).2.trans_le (vals_card a e)⟩, ?_⟩
    simp
  choose tm h using this
  exact ⟨tm, h⟩

/-- Thresholds for one activation order. The rounded times lose at most `d w` vertices. -/
theorem schedule (hd : 1 ≤ d) {S : Finset (Collapse.Ridge (Fin n) d)}
    {c : Collapse.Ridge (Fin n) d → ℕ}
    (h : Collapse.Path Collapse.inc (Collapse.facets (Fin n) d) c S) {K w P : ℕ} (hw : n ≤ K * w)
    (hP : S.card ≤ P) :
    ∃ (a : Sched n d K P) (pos : Collapse.Ridge (Fin n) d → ℕ), ∀ e ∈ S,
      c e < (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val,
        tau a (exr e v y) (pos (exr e v y)) < tau a e (pos e)).card + d * w := by
  obtain ⟨pos, _, h1, h2⟩ := positions h
  have gr := fun σ : Collapse.Ridge (Fin n) (d-1) =>
    group (univ.filter (· ∉ σ.val)) (fun y => pf pos (insert y σ.val)) P (K := K) (w := w)
      ((card_le_univ _).trans (by simpa using hw))
  choose a ha using gr
  refine ⟨a, pos, fun e he => (h2 e he).trans_le ?_⟩
  -- facets are vertices outside `e`
  have st : (((Collapse.facets (Fin n) d).filter fun f => Collapse.inc e f ∧
      ∀ j, Collapse.inc j f → j ≠ e → pos j < pos e)).card ≤
      (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val, pos (exr e v y) < pos e).card := by
    refine (card_le_card (t := (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val,
      pos (exr e v y) < pos e).image fun y => insert y e.val) ?_).trans card_image_le
    intro f hf
    obtain ⟨b1, b2, b3⟩ := mem_filter.mp hf
    have b2 : e.val ⊆ f := b2
    have cf : f.card = d + 1 := (mem_powersetCard.mp b1).2
    have ce : e.val.card = d := (mem_powersetCard.mp e.2).2
    obtain ⟨y, hy⟩ := card_eq_one.mp (show (f \ e.val).card = 1 by
      rw [card_sdiff_of_subset b2]; omega)
    have yf := mem_sdiff.mp (show y ∈ f \ e.val by rw [hy]; exact mem_singleton_self y)
    refine mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, yf.2, fun v hv => b3 _ ?_ ?_⟩, ?_⟩
    · change (exr e v y).val ⊆ f
      rw [exr_val hv yf.2]
      exact insert_subset yf.1 ((erase_subset _ _).trans b2)
    · intro hh
      have := (exr_back hv yf.2).1
      rw [hh] at this; exact yf.2 this
    · rw [insert_eq, ← hy, sdiff_union_of_subset b2]
  suffices hh : (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val, pos (exr e v y) < pos e).card ≤
      (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val,
        tau a (exr e v y) (pos (exr e v y)) < tau a e (pos e)).card + d * w by
    convert st.trans hh
  -- vertices lost by rounding, for every star
  let B : Fin n → Finset (Fin n) := fun v => univ.filter fun y => y ∉ e.val.erase v ∧
    pf pos (insert y (e.val.erase v)) < pos e ∧ ¬ ∃ j, ∃ hv : v ∈ e.val,
      pf pos (insert y (e.val.erase v)) ≤ (a (star e v hv) j).val ∧ (a (star e v hv) j).val < pos e
  have cB : ∀ v ∈ e.val, (B v).card ≤ w := by
    intro v hv
    refine le_trans (card_le_card fun y hy => ?_) (ha (star e v hv) (pos e) ((h1 e).trans hP))
    obtain ⟨_, b1, b2, b3⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, b1⟩, b2, fun ⟨j, hj⟩ => b3 ⟨j, hv, hj⟩⟩
  have cov : (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val, pos (exr e v y) < pos e) ⊆
      (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val,
        tau a (exr e v y) (pos (exr e v y)) < tau a e (pos e)) ∪ e.val.biUnion B := by
    intro y hy
    obtain ⟨_, y1, y2⟩ := mem_filter.mp hy
    by_cases hB : y ∈ e.val.biUnion B
    · exact mem_union_right _ hB
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, y1, fun v hv => ?_⟩)
      have ev : pf pos (insert y (e.val.erase v)) = pos (exr e v y) := by
        rw [← pf_ridge pos (exr e v y), exr_val hv y1]; rfl
      have nb : ∃ j, pos (exr e v y) ≤ (a (star e v hv) j).val ∧ (a (star e v hv) j).val < pos e := by
        by_contra hh
        refine hB (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _,
          fun h => y1 (mem_erase.mp h).2, by rw [ev]; exact y2 v hv, ?_⟩⟩)
        rintro ⟨j, _, hj⟩
        rw [ev] at hj
        exact hh ⟨j, hj⟩
      obtain ⟨j, j1, j2⟩ := nb
      exact (tau_le a _ _).trans_lt (j1.trans_lt (le_tau a e (pos e) hv j j2))
  refine (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ cB).trans (le_of_eq ?_))
  rw [(mem_powersetCard.mp e.2).2, smul_eq_mul]

end Rarity.Rate
