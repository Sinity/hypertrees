/- SPDX-License-Identifier: Apache-2.0 -/
import Columns
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! How many bases contain a given independent set. -/
noncomputable section
namespace ExtensionCount
open Finset LabelledColumns
open scoped Classical

/-- Count incidences with an integer weight, retaining fractional degree bounds. -/
theorem weighted {X Y : Type*} (L : Finset X) (R : Finset Y)
    (p : X → Y → Prop) [∀ x y, Decidable (p x y)] (m n b : ℕ)
    (hl : ∀ x ∈ L, m ≤ (R.bipartiteAbove p x).card * b)
    (hr : ∀ y ∈ R, (L.bipartiteBelow p y).card ≤ n) :
    L.card * m ≤ R.card * n * b := by
  calc
    _ = ∑ _x ∈ L, m := by simp
    _ ≤ ∑ x ∈ L, (R.bipartiteAbove p x).card * b := sum_le_sum hl
    _ = (∑ y ∈ R, (L.bipartiteBelow p y).card) * b := by
      rw [← sum_mul, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ (∑ _y ∈ R, n) * b := Nat.mul_le_mul_right _ (sum_le_sum hr)
    _ = _ := by simp

variable (K : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M]
  {E V : Type*} [Fintype E] [Fintype V] (c : E → M)

variable (star : V → Finset E) {a : ℕ}
  (hs : ∀ v, colSpan K c (star v) = Submodule.span K (Set.range c))
  (hd : ∀ e, (univ.filter fun v => e ∈ star v).card ≤ a)
include hs hd

theorem average (S : Finset E) {w : ℕ}
    (rank : totalRank K c = S.card + w) :
    Fintype.card V * w ≤ (outside K c S).card * a := by
  rw [← card_univ]
  exact card_mul_le_card_mul (fun v e => e ∈ star v)
    (fun v _ => outside_card K c S (star v) rank (hs v)) (fun e _ => hd e)

/-- Count first steps of chains to full bases. A final basis can occur through
at most w+1 different first steps. Cancelling here divides out the factorial
one factor at a time. -/
theorem complete {s : ℕ} (rank : totalRank K c = s)
    (w : ℕ) (S : Finset E) (size : S.card + w = s)
    (hi : LinearIndepOn K c (S : Set E)) :
    Fintype.card V ^ w ≤ (over K c s S).card * a ^ w := by
  induction w generalizing S with
  | zero =>
    have hm : S ∈ over K c s S :=
      (mem_over K c).mpr ⟨by simpa using size, hi, Subset.rfl⟩
    rw [pow_zero, pow_zero, mul_one]
    exact one_le_card.mpr ⟨S, hm⟩
  | succ w ih =>
    let X := outside K c S
    let Y := over K c s S
    have count : X.card * Fintype.card V ^ w ≤ Y.card * (w+1) * a ^ w := by
      apply weighted X Y (fun e B => e ∈ B)
      · intro e he
        have hne := fresh K c he
        have hi' := augment K c hi he
        refine (ih (insert e S) (by rw [card_insert_of_notMem hne]; omega) hi').trans
          (Nat.mul_le_mul_right _ (card_le_card ?_))
        intro B hB
        obtain ⟨hb, hsub⟩ := mem_filter.mp hB
        obtain ⟨heB, hsB⟩ := insert_subset_iff.mp hsub
        exact (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr ⟨hb, hsB⟩, heB⟩
      · intro B hB
        obtain ⟨hc, _, hsub⟩ := (mem_over K c).mp hB
        refine le_trans (b := (B \ S).card) (card_le_card ?_) ?_
        · intro e he
          obtain ⟨hex, heb⟩ := (mem_bipartiteBelow _).mp he
          exact mem_sdiff.mpr ⟨heb, fresh K c hex⟩
        · rw [card_sdiff_of_subset hsub, hc]
          omega
    have avg := average K c star hs hd S (rank.trans size.symm)
    have hw : 0 < w + 1 := Nat.succ_pos w
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      _ = Fintype.card V * (w+1) * Fintype.card V ^ w := by rw [pow_succ]; ac_rfl
      _ ≤ X.card * a * Fintype.card V ^ w := Nat.mul_le_mul_right _ avg
      _ = X.card * Fintype.card V ^ w * a := by ac_rfl
      _ ≤ Y.card * (w+1) * a ^ w * a := Nat.mul_le_mul_right _ count
      _ = _ := by rw [pow_succ]; unfold Y; ac_rfl

/-- Arbitrary distinct selected r-sets, with at most choose(s,w) per basis. -/
theorem selected {s r w : ℕ} (rank : totalRank K c = s)
    (size : r + w = s) (F : Finset (Finset E))
    (hf : ∀ S ∈ F, S.card = r ∧ LinearIndepOn K c (S : Set E)) :
    F.card * Fintype.card V ^ w ≤ (bases K c s).card * s.choose w * a ^ w := by
  apply weighted F (bases K c s) (fun S B => S ⊆ B)
  · intro S h
    exact complete K c star hs hd rank w S (by rw [(hf S h).1, size]) (hf S h).2
  · intro B h
    refine le_trans (b := (B.powersetCard r).card) (card_le_card ?_) ?_
    · intro S hS
      obtain ⟨hm, hsub⟩ := (mem_bipartiteBelow _).mp hS
      exact mem_powersetCard.mpr ⟨hsub, (hf S hm).1⟩
    · rw [card_powersetCard, (mem_filter.mp h).2.1, Nat.choose_symm_of_eq_add size.symm]

end ExtensionCount
end
