/- SPDX-License-Identifier: Apache-2.0 -/
import Blow
import Activate

/-! A template gives many codes on every large vertex set. -/
noncomputable section
namespace Rarity.Rate
open Finset Real Rarity.Low
open scoped Classical
variable {N k d : ℕ}

/-- The weight of a set of first components. -/
lemma joint_fst {E A B : Type} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype B]
    (P : E → A × B → ℝ) (Z : Finset (E → A)) :
    ∑ c ∈ Z, joint (fun e a => ∑ b, P e (a, b)) c =
      ∑ x ∈ univ.filter (fun x : E → A × B => (fun e => (x e).1) ∈ Z), joint P x := by
  rw [sum_filter, ← (Equiv.arrowProdEquivProdArrow E (fun _ => A) (fun _ => B)).symm.sum_comp,
    Fintype.sum_prod_type]
  have : ∀ c : E → A, ∑ y : E → B, (if (fun e => (((Equiv.arrowProdEquivProdArrow E (fun _ => A)
      (fun _ => B)).symm (c, y)) e).1) ∈ Z then joint P ((Equiv.arrowProdEquivProdArrow E
        (fun _ => A) (fun _ => B)).symm (c, y)) else 0) =
      if c ∈ Z then joint (fun e a => ∑ b, P e (a, b)) c else 0 := by
    intro c
    change ∑ y : E → B, (if c ∈ Z then ∏ e, P e (c e, y e) else 0) = _
    split
    · rw [joint, prod_univ_sum, Fintype.piFinset_univ]
    · simp
  rw [sum_congr rfl fun c _ => this c, ← sum_filter]
  congr 1; ext; simp

lemma sum_union_le {A B : Type} [DecidableEq B] (S : Finset A) (F : A → Finset B) (w : B → ℝ)
    (h : ∀ x, 0 ≤ w x) : ∑ x ∈ S.biUnion F, w x ≤ ∑ a ∈ S, ∑ x ∈ F a, w x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := F a) (s₂ := S.biUnion F) (f := w)
    have h2 : 0 ≤ ∑ x ∈ F a ∩ S.biUnion F, w x := sum_nonneg fun x _ => h x
    linarith

variable (hk : 0 < k) [Nonempty (Collapse.Ridge (Fin k) d)]

/-- Ridges which follow the template. -/
def Reg (m : ℕ) (e : Collapse.Ridge (Fin N) d) : Prop := m ≤ low e.val ∧ Inj hk e.val

/-- Number of values for the other ridges. -/
def zz (m : ℕ) (e : Collapse.Ridge (Fin N) d) : ℕ :=
  if low e.val = 0 then 1 else if low e.val < m then low e.val else m

/-- Mass of the levels which are too high. -/
def excess {L T : ℕ} (t : Tpl k d L T) (θ : ℝ) (e : Collapse.Ridge (Fin k) d) : ℝ :=
  ∑ a, if ((a.1.val : ℝ) + 1) / L ≤ t.q e a.2.val + θ then 0 else t.p e a

/-- Relative entropy of the levels of one ridge. -/
def kl {L T : ℕ} (t : Tpl k d L T) (e : Collapse.Ridge (Fin k) d) : ℝ :=
  ∑ β, t.level e β * log (L * t.level e β)

lemma laws {L T b h m : ℕ} (t : Tpl k d L T) (hT : 0 < T) (hh : 0 < h) (hb : L * h ≤ b) (hm : 0 < m)
    (hmB : m ≤ L * h) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (θ : ℝ) (e : Collapse.Ridge (Fin N) d) :
    ∃ P : Fin b × Fin T → ℝ, (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧
      (Reg hk m e → (∀ s, ∑ j, P (j, s) = ∑ β, t.p (im hk e) (β, s)) ∧
        (∀ j s, P (j, s) ≠ 0 → j.val < m ∨ ∃ β : Fin L, j.val < (β.val + 1) * h ∧
          ((β.val : ℝ) + 1) / L ≤ t.q (im hk e) s.val + θ) ∧
        log ((L * h : ℕ) : ℝ) - kl t (im hk e) -
          excess t θ (im hk e) * (log ((L * h : ℕ) : ℝ) - log m - log η) + log (1 - η) ≤
            ∑ j, negMulLog (∑ s, P (j, s))) ∧
      (¬ Reg hk m e → (∀ j s, P (j, s) ≠ 0 → j.val < zz m e) ∧
        log (zz m e) ≤ ∑ j, negMulLog (∑ s, P (j, s))) := by
  by_cases hr : Reg hk m e
  · obtain ⟨P, a1, a2, a3, a4, a5⟩ := repair hh hb hm hmB (t.nonneg (im hk e)) (t.sum_one (im hk e))
      (fun a => ((a.1.val : ℝ) + 1) / L ≤ t.q (im hk e) a.2.val + θ) h0 h1
    refine ⟨P, a1, a2, fun _ => ⟨a3, a4, ?_⟩, fun hn => absurd hr hn⟩
    refine le_trans (le_of_eq ?_) a5
    unfold excess kl Tpl.level
    congr
  · have z0 : 0 < zz m e := by unfold zz; split; exact one_pos; split <;> omega
    have zb : zz m e ≤ b := by unfold zz; split; omega; split <;> omega
    have zr : (0 : ℝ) < zz m e := by exact_mod_cast z0
    let P : Fin b × Fin T → ℝ := fun x => if x.1.val < zz m e ∧ x.2.val = 0 then 1 / zz m e else 0
    have mg : ∀ j : Fin b, ∑ s, P (j, s) = if j.val < zz m e then 1 / (zz m e : ℝ) else 0 := by
      intro j
      rw [sum_eq_single (⟨0, hT⟩ : Fin T)]
      · simp [P]
      · intro s _ hs
        have : s.val ≠ 0 := fun hh => hs (Fin.ext hh)
        simp [P, this]
      · intro hh; exact absurd (mem_univ _) hh
    refine ⟨P, fun x => by simp only [P]; split <;> positivity, ?_, fun h => absurd h hr, fun _ => ⟨?_, ?_⟩⟩
    · rw [Fintype.sum_prod_type, sum_congr rfl fun j _ => mg j, ← sum_filter, sum_const, cardlt zb,
        nsmul_eq_mul]
      field_simp
    · intro j s hj
      by_contra hh
      exact hj (by simp [P, hh])
    · have : ∀ j : Fin b, negMulLog (∑ s, P (j, s)) =
          if j.val < zz m e then negMulLog (1 / (zz m e : ℝ)) else 0 := by
        intro j; rw [mg]; split <;> simp
      rw [sum_congr rfl fun j _ => this j, ← sum_filter, sum_const, cardlt zb, nsmul_eq_mul,
        negMulLog, log_div one_ne_zero zr.ne', log_one]
      refine le_of_eq ?_
      field_simp; ring

/-- Entropy which one ridge contributes. -/
def gain {L T : ℕ} (t : Tpl k d L T) (h m : ℕ) (η θ : ℝ) (e : Collapse.Ridge (Fin N) d) : ℝ :=
  if Reg hk m e then log ((L * h : ℕ) : ℝ) - kl t (im hk e) -
    excess t θ (im hk e) * (log ((L * h : ℕ) : ℝ) - log m - log η) + log (1 - η) else log (zz m e)

/-- **The number of codes at one size.** -/
theorem direct {L T h m : ℕ} (t : Tpl k d L T) (hd : 1 ≤ d) (hdk : d ≤ k) (hdN : d < N) (hT : 0 < T)
    (hh : 0 < h) (hm : 0 < m) (hmB : m ≤ L * h) (hB : L * h + m + k ≤ N)
    {η θ δ : ℝ} (h0 : 0 < η) (h1 : η < 1) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hmN : (θ + δ) * N ≤ m)
    (small : (N.choose d : ℝ) * T * exp (-(δ ^ 2 * N / 2)) < 1) :
    ∑ e : Collapse.Ridge (Fin N) d, gain hk t h m η θ e ≤ log ((collapsibleTrees N d).card : ℝ) +
      (N.choose d : ℝ) * T * exp (-(δ ^ 2 * N / 2)) * (N.choose d * log N) + 2 := by
  have N0 : 0 < N := by omega
  have Nr : (0 : ℝ) < N := by exact_mod_cast N0
  have hb : L * h ≤ N - d := by omega
  have b0 : 0 < N - d := by omega
  have L0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h2 | h2
    · subst h2; omega
    · exact h2
  have Lr : (0 : ℝ) < L := by exact_mod_cast L0
  choose P P0 P1 Pr Pn using fun e : Collapse.Ridge (Fin N) d => laws hk t hT hh hb hm hmB h0 h1 θ e
  set codes := Collapse.codes Collapse.inc (free N d) (Collapse.facets (Fin N) d) (N - d) with hcodes
  let P' : Collapse.Ridge (Fin N) d → Fin (N - d) → ℝ := fun e j => ∑ s, P e (j, s)
  have P0' : ∀ e j, 0 ≤ P' e j := fun e j => sum_nonneg fun s _ => P0 e _
  have P1' : ∀ e, ∑ j, P' e j = 1 := fun e => by rw [← P1 e, Fintype.sum_prod_type]
  -- vectors with too few vertices for some ridge and some time
  let Bad : Collapse.Ridge (Fin N) d × Fin T → Finset (Collapse.Ridge (Fin N) d → Fin (N - d) × Fin T) :=
    fun p => if Reg hk m p.1 then univ.filter fun x =>
      (((cand hk m p.1).filter fun y => ∀ f ∈ ring p.1 y, (x f).2.val < p.2.val).card : ℝ) ≤
        ((N : ℝ) - m - k) * t.q (im hk p.1) p.2.val - δ * N else ∅
  have badle : ∀ p, ∑ x ∈ Bad p, joint P x ≤ exp (-(δ ^ 2 * N / 2)) := by
    intro p
    simp only [Bad]
    split
    · next hr => exact tail hk t N0 P0 P1 (fun e a b => (Pr e ⟨a, b⟩).1) hr.1 hr.2 p.2.val hδ
    · simp; positivity
  have good : ∀ x : Collapse.Ridge (Fin N) d → Fin (N - d) × Fin T, joint P x ≠ 0 →
      (∀ p, x ∉ Bad p) → (fun e => (x e).1) ∈ codes := by
    intro x hx hg
    have sup : ∀ e, P e ((x e).1, (x e).2) ≠ 0 := fun e => (prod_ne_zero_iff.mp hx) e (mem_univ _)
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro e he
      have l0 : low e.val = 0 := by
        by_contra hh; exact he (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      have nr : ¬ Reg hk m e := fun hh => by have := hh.1; omega
      have := (Pn e nr).1 _ _ (sup e)
      rw [zz, ite_eq_left l0] at this
      exact Nat.lt_one_iff.mp this
    · let tm : Finset (Fin N) → ℕ := fun s =>
        if hs : s ∈ (univ : Finset (Fin N)).powersetCard d then (x ⟨s, hs⟩).2.val else 0
      have tme : ∀ e : Collapse.Ridge (Fin N) d, tm e.val = (x e).2.val := fun e => by
        simp only [tm]; rw [dite_eq_left e.2]
      have hmN' : m ≤ N := by omega
      refine activates hd hmN' tm (fun e => (x e).1.val) ?_ ?_
      · intro e e1 e2
        have nr : ¬ Reg hk m e := fun hh => by have := hh.1; omega
        have := (Pn e nr).1 _ _ (sup e)
        rwa [zz, ite_eq_right (by omega), ite_eq_left e2] at this
      · intro e e1
        by_cases hr : Reg hk m e
        · rcases (Pr e hr).2.1 _ _ (sup e) with h2 | ⟨β, h2, h3⟩
          · exact h2.trans_le (Nat.le_add_right _ _)
          have ng := hg (e, (x e).2)
          simp only [Bad, hr, ite_true, mem_filter, mem_univ, true_and, not_le] at ng
          have sub : ((cand hk m e).filter fun y => ∀ f ∈ ring e y, (x f).2.val < (x e).2.val).card ≤
              (univ.filter fun y : Fin N => (m ≤ y.val ∧ y ∉ e.val) ∧
                ∀ v ∈ e.val, tm (ex e.val v y) < tm e.val).card := by
            refine card_le_card fun y hy => ?_
            obtain ⟨y1, y2⟩ := mem_filter.mp hy
            obtain ⟨_, y3, y4⟩ := mem_filter.mp y1
            have ye : y ∉ e.val := fun hh => y4 (by rw [im_val hk hr.2]; exact mem_image_of_mem _ hh)
            refine mem_filter.mpr ⟨mem_univ _, ⟨y3, ye⟩, fun v hv => ?_⟩
            rw [← exr_val hv ye, tme, tme]
            exact y2 _ (mem_image_of_mem _ hv)
          have sub' : (((cand hk m e).filter fun y => ∀ f ∈ ring e y, (x f).2.val < (x e).2.val).card : ℝ) ≤
              ((univ.filter fun y : Fin N => (m ≤ y.val ∧ y ∉ e.val) ∧
                ∀ v ∈ e.val, tm (ex e.val v y) < tm e.val).card : ℝ) := by exact_mod_cast sub
          have h2' : (((x e).1.val : ℕ) : ℝ) + 1 ≤ (β.val + 1) * h := by exact_mod_cast h2
          have q0 : 0 ≤ t.q (im hk e) (x e).2.val := div_nonneg (sum_nonneg fun y _ =>
            prod_nonneg fun v _ => t.before_nonneg _ _) (Nat.cast_nonneg _)
          have hB' : (L : ℝ) * h ≤ N - m - k := by
            have : ((L * h + m + k : ℕ) : ℝ) ≤ N := by exact_mod_cast hB
            push_cast at this; linarith
          have k1 : ((β.val : ℝ) + 1) * h ≤ (N - m - k) * t.q (im hk e) (x e).2.val + θ * N := by
            rw [div_le_iff₀ Lr] at h3
            have hhr : (0 : ℝ) ≤ h := Nat.cast_nonneg _
            calc _ ≤ (t.q (im hk e) (x e).2.val + θ) * L * h := mul_le_mul_of_nonneg_right h3 hhr
              _ = (L * h) * t.q (im hk e) (x e).2.val + θ * (L * h) := by ring
              _ ≤ _ := by
                refine add_le_add (mul_le_mul_of_nonneg_right hB' q0) (mul_le_mul_of_nonneg_left ?_ hθ)
                have := Nat.cast_nonneg (α := ℝ) m
                have := Nat.cast_nonneg (α := ℝ) k
                linarith
          have fin : (((x e).1.val : ℕ) : ℝ) < m + ((univ.filter fun y : Fin N =>
              (m ≤ y.val ∧ y ∉ e.val) ∧ ∀ v ∈ e.val, tm (ex e.val v y) < tm e.val).card : ℝ) := by
            linarith
          exact_mod_cast fin
        · have := (Pn e hr).1 _ _ (sup e)
          rw [zz, ite_eq_right (by omega), ite_eq_right (by omega)] at this
          exact this.trans_le (Nat.le_add_right _ _)
  have miss : ∑ c ∈ codesᶜ, joint P' c ≤ (N.choose d : ℝ) * T * exp (-(δ ^ 2 * N / 2)) := by
    refine (joint_fst P codesᶜ).trans_le ?_
    calc _ ≤ ∑ x ∈ (univ : Finset (Collapse.Ridge (Fin N) d × Fin T)).biUnion Bad, joint P x := by
          rw [← sum_filter_add_sum_filter_not _ (fun x => joint P x = 0)]
          rw [sum_eq_zero fun x hx => (mem_filter.mp hx).2, zero_add]
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => joint_nonneg P0 x
          obtain ⟨a, b⟩ := mem_filter.mp hx
          have a := mem_compl.mp (mem_filter.mp a).2
          by_contra hh
          exact a (good x b fun p hp => hh (mem_biUnion.mpr ⟨p, mem_univ _, hp⟩))
      _ ≤ ∑ p, ∑ x ∈ Bad p, joint P x := sum_union_le _ _ _ (joint_nonneg P0)
      _ ≤ ∑ _p : Collapse.Ridge (Fin N) d × Fin T, exp (-(δ ^ 2 * N / 2)) := sum_le_sum fun p _ => badle p
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
          push_cast; ring
  have ne : codes.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    rw [hh, compl_empty, joint_sum P1'] at miss
    exact absurd small (not_lt.mpr miss)
  have cl := count_lower P0' P1' codes ne miss
  have c1 : log (codes.card : ℝ) ≤ log ((collapsibleTrees N d).card : ℝ) := by
    refine log_le_log (by exact_mod_cast ne.card_pos) ?_
    exact_mod_cast codes_le hdN (free N d) (free_card hd (by omega))
  have c2 : (Fintype.card (Collapse.Ridge (Fin N) d) : ℝ) * log (Fintype.card (Fin (N - d))) ≤
      N.choose d * log N := by
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast b0) ?_) (Nat.cast_nonneg _)
    exact_mod_cast Nat.sub_le _ _
  have c3 := mul_le_mul_of_nonneg_left c2
    (show 0 ≤ (N.choose d : ℝ) * T * exp (-(δ ^ 2 * N / 2)) by positivity)
  have c4 : ∑ e : Collapse.Ridge (Fin N) d, gain hk t h m η θ e ≤ ∑ e, ∑ j, negMulLog (P' e j) := by
    refine sum_le_sum fun e _ => ?_
    unfold gain
    split
    · next hr => exact (Pr e hr).2.2
    · next hr => exact (Pn e hr).2
  linarith

end Rarity.Rate
