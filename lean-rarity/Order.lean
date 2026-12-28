/- SPDX-License-Identifier: Apache-2.0 -/
import Rank
import Levels

/-! Codes with cheap prefixes, for fixed cells and fixed level sizes. Every code is refined
to vectors with different entries, whose sorted entries pay for the prefixes. -/
noncomputable section
namespace Rarity.Two
open Finset

section Sorted
variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
variable {c : I → κ} {S : Finset I} {y : I → ℕ}

omit [Fintype I] [DecidableEq I] [Fintype κ] in
lemma rk_lt {i j : I} (hj : j ∈ S) (h : c i = c j) (hy : y i < y j) :
    rk c S y i < rk c S y j := by
  refine card_lt_card ⟨fun a ha => ?_, fun hs => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h1, h2.trans h, by omega⟩
  · have := (mem_filter.mp (hs (mem_filter.mpr ⟨hj, rfl, le_rfl⟩))).2.2
    omega

omit [Fintype I] [DecidableEq I] [Fintype κ] in
lemma rk_pos {i : I} (hi : i ∈ S) : 1 ≤ rk c S y i :=
  card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl, le_rfl⟩⟩

omit [Fintype I] [DecidableEq I] [Fintype κ] in
lemma rk_le (i : I) : rk c S y i ≤ num c S (c i) :=
  card_le_card fun a ha => by
    obtain ⟨h1, h2, _⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h1, h2⟩

omit [Fintype I] [DecidableEq I] [Fintype κ] in
lemma rk_inj (inj : ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j) (q : κ) :
    Set.InjOn (rk c S y) (S.filter fun i => c i = q) := by
  intro i hi j hj h
  obtain ⟨i1, i2⟩ := mem_filter.mp (mem_coe.mp hi)
  obtain ⟨j1, j2⟩ := mem_filter.mp (mem_coe.mp hj)
  rcases lt_trichotomy (y i) (y j) with h' | h' | h'
  · exact absurd h (rk_lt j1 (i2.trans j2.symm) h').ne
  · exact inj i i1 j j1 h'
  · exact absurd h (rk_lt i1 (j2.trans i2.symm) h').ne'

omit [Fintype I] [DecidableEq I] in
/-- Sums over a cell in sorted order. -/
lemma reindex (inj : ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j) (f : κ → ℕ → ℝ) :
    ∑ i ∈ S, f (c i) (rk c S y i) = ∑ q, ∑ r ∈ range (num c S q), f q (r + 1) := by
  rw [← sum_fiberwise S c]
  refine sum_congr rfl fun q _ => ?_
  have im : (S.filter fun i => c i = q).image (rk c S y) = Icc 1 (num c S q) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨rk_pos h1, h2 ▸ rk_le i⟩
    · rw [card_image_of_injOn (rk_inj inj q), Nat.card_Icc]; exact le_of_eq rfl
  have e : ∑ r ∈ range (num c S q), f q (r + 1) = ∑ r ∈ Icc 1 (num c S q), f q r := by
    rw [range_eq_Ico, sum_Ico_add' (fun r => f q r) 0 (num c S q) 1]
    rfl
  rw [e, ← im, sum_image (rk_inj inj q)]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

omit [Fintype I] in
/-- The smallest entries of each cell are cheapest. -/
lemma smallest (inj : ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j) {A : Finset I} (hA : A ⊆ S) :
    ∑ i ∈ S.filter (fun i => rk c S y i ≤ num c A (c i)), y i ≤ ∑ i ∈ A, y i := by
  rw [← sum_fiberwise _ c, ← sum_fiberwise A c]
  refine sum_le_sum fun q _ => ?_
  set B := (S.filter fun i => rk c S y i ≤ num c A (c i)).filter fun i => c i = q with hB
  set D := A.filter fun i => c i = q with hD
  have mB : ∀ i, i ∈ B ↔ i ∈ S ∧ c i = q ∧ rk c S y i ≤ D.card := by
    intro i
    simp only [hB, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [h3] at h2; exact ⟨h1, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by rw [h2]; exact h3⟩, h2⟩
  have cB : B.card ≤ D.card := by
    have : B.card ≤ (Icc 1 D.card).card :=
      card_le_card_of_injOn (rk c S y) (fun i hi => by
        obtain ⟨h1, _, h3⟩ := (mB i).mp (mem_coe.mp hi)
        exact mem_coe.mpr (mem_Icc.mpr ⟨rk_pos h1, h3⟩)) fun i hi j hj h => by
          obtain ⟨h1, h2, _⟩ := (mB i).mp (mem_coe.mp hi)
          obtain ⟨g1, g2, _⟩ := (mB j).mp (mem_coe.mp hj)
          exact rk_inj inj q (mem_coe.mpr (mem_filter.mpr ⟨h1, h2⟩))
            (mem_coe.mpr (mem_filter.mpr ⟨g1, g2⟩)) h
    simpa using this
  have cross : ∀ i ∈ B \ D, ∀ j ∈ D \ B, y i ≤ y j := by
    intro i hi j hj
    obtain ⟨hi, _⟩ := mem_sdiff.mp hi
    obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
    obtain ⟨h1, h2, h3⟩ := (mB i).mp hi
    obtain ⟨g1, g2⟩ := mem_filter.mp hj
    by_contra hlt
    push Not at hlt
    have := rk_lt (c := c) h1 (g2.trans h2.symm) hlt
    exact hj' ((mB j).mpr ⟨hA g1, g2, by omega⟩)
  have cd : (B \ D).card ≤ (D \ B).card := card_sdiff_le_card_sdiff_iff.mpr cB
  have key : ∑ i ∈ B \ D, y i ≤ ∑ i ∈ D \ B, y i := by
    rcases (B \ D).eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · obtain ⟨a, ha, hm⟩ := exists_max_image (B \ D) y h
      calc _ ≤ (B \ D).card * y a := by
            simpa using sum_le_card_nsmul _ _ _ hm
        _ ≤ (D \ B).card * y a := Nat.mul_le_mul_right _ cd
        _ ≤ _ := by simpa using card_nsmul_le_sum _ _ _ fun j hj => cross a ha j hj
  have h1 := sum_inter_add_sum_sdiff B D y
  have h2 := sum_inter_add_sum_sdiff D B y
  rw [inter_comm] at h2
  omega

end Sorted

variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
  {N : κ → ℝ} {m : ℕ → κ → ℕ} {ρ : ℝ} {K : ℕ}

lemma lam_pos (hρ : 0 < ρ) (k : ℕ) : 0 < lam N m ρ k := by
  have := hρ.trans_le (ess_ge (N := N) (m := m) (ρ := ρ) k)
  unfold lam; positivity

lemma mu_nonneg (N0 : ∀ q, 0 ≤ N q) (hρ : 0 < ρ) (mono : ∀ k q, m k q ≤ m (k + 1) q) (k : ℕ) :
    0 ≤ mu (lam N m ρ) K k := by
  unfold mu
  split
  · have h : ess N m ρ k ≤ ess N m ρ (k + 1) := by
      refine max_le_max (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ener_mono N0 mono k)
        (sum_nonneg fun q _ => N0 q))) le_rfl
    have := hρ.trans_le (ess_ge (N := N) (m := m) (ρ := ρ) k)
    rw [sub_nonneg]
    have h1 : (0 : ℝ) ≤ 1 + ess N m ρ (k + 1) := by linarith
    unfold lam
    gcongr
  · rw [sub_zero]; exact (lam_pos hρ k).le

/-- The part of the budget which is paid by the prefixes. -/
def rest (N : κ → ℝ) (m : ℕ → κ → ℕ) (ρ : ℝ) (K : ℕ) : ℝ :=
  ∑ q, ∑ r ∈ range (m K q), (expn N m ρ q (r + 1) * (Real.log (ess N m ρ (idx m q (r + 1))) +
    Real.log ((2 * ((r + 1 : ℕ) : ℝ) - 1) / (2 * N q))) - expn N m ρ q (r + 1))

def losses (N : κ → ℝ) (m : ℕ → κ → ℕ) (ρ : ℝ) (K : ℕ) : ℝ :=
  ∑ q, ∑ j ∈ range (m K q),
    -Real.log (1 - (∑ r ∈ range (j + 1), expn N m ρ q (r + 1)) / (j + 1 : ℕ))

variable {c : I → κ} {S : Finset I}

/-- Every vector with cheap prefixes has large weight. -/
theorem pay (N0 : ∀ q, 0 ≤ N q) (hρ : 0 < ρ) (mono : ∀ k q, m k q ≤ m (k + 1) q)
    (m0 : ∀ q, m 0 q = 0) (mN : ∀ k q, (m k q : ℝ) ≤ N q) (mK : ∀ q, m K q = num c S q)
    {A : ℕ → Finset I} (hA : ∀ k, A k ⊆ S) (cA : ∀ k ≤ K, ∀ q, num c (A k) q = m k q)
    {y : I → ℕ} (inj : ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j) (y1 : ∀ i ∈ S, 1 ≤ y i)
    {B : ℝ} (hB : 0 < B) {E : ℕ → ℝ}
    (cheap : ∀ k < K, (∑ i ∈ A (k + 1), (y i : ℝ)) / B ≤ E (k + 1)) :
    1 ≤ Real.exp (∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * E (k + 1) + rest N m ρ K) *
      ∏ i ∈ S, ((y i : ℝ) / B) ^ (-expn N m ρ (c i) (rk c S y i)) := by
  let j : I → ℕ := fun i => idx m (c i) (rk c S y i)
  have rK : ∀ i, rk c S y i ≤ m K (c i) := fun i => by rw [mK]; exact rk_le i
  have lev : ∑ i ∈ S, (y i : ℝ) / B * lam N m ρ (j i) ≤
      ∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * E (k + 1) := by
    rw [levels S (fun i => (y i : ℝ) / B) j (lam N m ρ) K fun i hi =>
      idx_range mono m0 (rk_pos hi) (rK i)]
    rw [← abel (lam N m ρ) (fun k => ∑ i ∈ S, if j i ≤ k then (y i : ℝ) / B else 0) (by
      refine sum_eq_zero fun i hi => ite_eq_right ?_
      have := (idx_range (K := K) mono m0 (rk_pos hi) (rK i)).1
      change ¬ idx m (c i) (rk c S y i) ≤ 0
      omega) K]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (mu_nonneg N0 hρ mono _)
    have hk := mem_range.mp hk
    refine le_trans ?_ (cheap k hk)
    rw [← sum_filter, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ hB.le
    have h := smallest (c := c) inj (hA (k + 1))
    have e : S.filter (fun i => j i ≤ k + 1) =
        S.filter fun i => rk c S y i ≤ num c (A (k + 1)) (c i) := by
      refine filter_congr fun i _ => ?_
      rw [cA (k + 1) (by omega)]
      exact idx_iff mono (rK i) (k + 1)
    rw [e]
    exact_mod_cast h
  have re := reindex (c := c) inj (fun q r => expn N m ρ q r * (Real.log (ess N m ρ (idx m q r)) +
    Real.log ((2 * (r : ℝ) - 1) / (2 * N q))) - expn N m ρ q r)
  have re' : rest N m ρ K = ∑ i ∈ S, (expn N m ρ (c i) (rk c S y i) *
      (Real.log (ess N m ρ (j i)) + Real.log ((2 * (rk c S y i : ℝ) - 1) / (2 * N (c i)))) -
        expn N m ρ (c i) (rk c S y i)) := by
    rw [re]
    unfold rest
    exact sum_congr rfl fun q _ => by rw [mK]
  have prod : ∏ i ∈ S, ((y i : ℝ) / B) ^ (-expn N m ρ (c i) (rk c S y i)) =
      Real.exp (∑ i ∈ S, -(expn N m ρ (c i) (rk c S y i) * Real.log ((y i : ℝ) / B))) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun i hi => ?_
    have : (0 : ℝ) < y i := by exact_mod_cast y1 i hi
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1; ring
  rw [prod, ← Real.exp_add]
  refine Real.one_le_exp ?_
  have one : ∀ i ∈ S, 0 ≤ (y i : ℝ) / B * lam N m ρ (j i) + (expn N m ρ (c i) (rk c S y i) *
      (Real.log (ess N m ρ (j i)) + Real.log ((2 * (rk c S y i : ℝ) - 1) / (2 * N (c i)))) -
        expn N m ρ (c i) (rk c S y i)) +
        -(expn N m ρ (c i) (rk c S y i) * Real.log ((y i : ℝ) / B)) := by
    intro i hi
    have hy : (0 : ℝ) < y i := by exact_mod_cast y1 i hi
    have r1 : (1 : ℝ) ≤ rk c S y i := by exact_mod_cast rk_pos hi
    have Np : 0 < N (c i) := by
      have h1 : (rk c S y i : ℝ) ≤ m K (c i) := by exact_mod_cast rK i
      linarith [mN K (c i)]
    set s := ess N m ρ (j i) with hs
    have s0 : 0 < s := hρ.trans_le (ess_ge _)
    set r : ℝ := (rk c S y i : ℝ)
    have rp : 0 < 2 * r - 1 := by linarith
    have ew : expn N m ρ (c i) (rk c S y i) = (2 * r - 1) / N (c i) / (1 + s) := rfl
    have w0 : 0 < expn N m ρ (c i) (rk c S y i) := by rw [ew]; positivity
    have el : lam N m ρ (j i) = 2 / ((1 + s) * s) := rfl
    have h := Real.log_le_sub_one_of_pos (x := (y i : ℝ) / B / (s * ((2 * r - 1) / (2 * N (c i)))))
      (by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul s0.ne' (by positivity)] at h
    have h2 := mul_le_mul_of_nonneg_left h w0.le
    have e : expn N m ρ (c i) (rk c S y i) * ((y i : ℝ) / B / (s * ((2 * r - 1) / (2 * N (c i)))) - 1) =
        (y i : ℝ) / B * lam N m ρ (j i) - expn N m ρ (c i) (rk c S y i) := by
      rw [ew, el]; field_simp
    rw [e] at h2
    linarith
  have := sum_nonneg one
  rw [sum_add_distrib, sum_add_distrib, ← re'] at this
  linarith

lemma expn_nonneg (N0 : ∀ q, 0 ≤ N q) (hρ : 0 < ρ) (q : κ) (r : ℕ) :
    0 ≤ expn N m ρ q (r + 1) := by
  rcases (N0 q).eq_or_lt with h | h
  · unfold expn wei; rw [← h]; simp
  · exact wei_nonneg h hρ (fun i => ess_ge _) r

/-- The sum of the weights over all vectors with different entries. -/
theorem weights (N0 : ∀ q, 0 ≤ N q) (hρ : 0 < ρ) (mN : ∀ k q, (m k q : ℝ) ≤ N q)
    (mK : ∀ q, m K q = num c S q) {B : ℕ} (hB : 0 < B) :
    ∑ y ∈ box S B, ∏ i ∈ S, ((y i : ℝ) / B) ^ (-expn N m ρ (c i) (rk c S y i)) ≤
      (B : ℝ) ^ S.card * Real.exp (losses N m ρ K) := by
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  let w : κ → ℕ → ℝ := fun q r => if r = 0 then 0 else expn N m ρ q r
  have w1 : ∀ q r, w q (r + 1) = expn N m ρ q (r + 1) := fun q r => ite_eq_right (Nat.succ_ne_zero r)
  have w0 : ∀ q r, 0 ≤ w q r := by
    intro q r
    cases r with
    | zero => exact le_of_eq (ite_eq_left rfl).symm
    | succ r => rw [w1]; exact expn_nonneg N0 hρ q r
  have cu : ∀ q j, cum w q j = ∑ r ∈ range j, expn N m ρ q (r + 1) := fun q j =>
    sum_congr rfl fun r _ => w1 q r
  have hW : ∀ q j, 0 < j → j ≤ num c S q → cum w q j < j := by
    intro q j h0 hj
    rw [← mK] at hj
    have h1 : (j : ℝ) ≤ N q := le_trans (by exact_mod_cast hj) (mN K q)
    have h2 : 0 < N q := lt_of_lt_of_le (by exact_mod_cast h0) h1
    rw [cu]
    exact wei_sum h2 hρ (fun i => ess_ge _) h0 h1
  have main := box_sum c w w0 S hW B
  have tot : (S.card : ℝ) = ∑ q, (num c S q : ℝ) := by
    have := card_eq_sum_card_fiberwise (f := c) (s := S) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)
    exact_mod_cast this
  have term : ∀ y ∈ box S B, ∏ i ∈ S, ((y i : ℝ) / B) ^ (-expn N m ρ (c i) (rk c S y i)) =
      (B : ℝ) ^ (∑ q, cum w q (num c S q)) * wt c w S y := by
    intro y hy
    obtain ⟨h1, -, inj⟩ := mem_box.mp hy
    have re := reindex (c := c) inj w
    have : ∑ q, cum w q (num c S q) = ∑ i ∈ S, w (c i) (rk c S y i) := by rw [re]; rfl
    rw [this, Real.rpow_sum_of_pos B0, wt, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hw : w (c i) (rk c S y i) = expn N m ρ (c i) (rk c S y i) :=
      ite_eq_right (by have := rk_pos (c := c) (y := y) hi; omega)
    rw [hw, Real.div_rpow (Nat.cast_nonneg _) B0.le, Real.rpow_neg B0.le, div_inv_eq_mul, mul_comm]
  rw [sum_congr rfl term, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left main (Real.rpow_nonneg B0.le _)).trans (le_of_eq ?_)
  have ex : ∑ q, cum w q (num c S q) + expo c w S = S.card := by
    unfold expo; rw [sum_sub_distrib, ← tot]; ring
  rw [← mul_assoc, ← Real.rpow_add B0, ex, Real.rpow_natCast]
  congr 1
  unfold gain losses
  rw [Real.exp_sum]
  refine prod_congr rfl fun q _ => ?_
  rw [mK, Real.exp_sum]
  refine prod_congr rfl fun r hr => ?_
  have h := hW q (r + 1) (Nat.succ_pos r) (mem_range.mp hr)
  have r0 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [← cu]
  have p : 0 < 1 - cum w q (r + 1) / ((r + 1 : ℕ) : ℝ) := by
    rw [sub_pos, div_lt_one r0]; exact h
  rw [Real.exp_neg, Real.exp_log p]
  field_simp

/-- All refinements of one code. -/
def block {b : ℕ} (S : Finset I) (M : ℕ) (x : I → Fin b) : Finset (I → ℕ) :=
  Fintype.piFinset fun i => if i ∈ S then Ioc (M * (x i).val) (M * ((x i).val + 1)) else {0}

lemma pi_card (S : Finset I) (t : I → Finset ℕ) {a : ℕ} (h : ∀ i ∈ S, (t i).card = a) :
    (Fintype.piFinset fun i => if i ∈ S then t i else {0}).card = a ^ S.card := by
  rw [Fintype.card_piFinset]
  have : ∀ i, (if i ∈ S then t i else ({0} : Finset ℕ)).card = if i ∈ S then a else 1 := by
    intro i
    split
    next hi => exact h i hi
    next => simp
  rw [prod_congr rfl fun i _ => this i, prod_ite_mem, univ_inter, prod_const]

lemma mem_pad {S : Finset I} {t : I → Finset ℕ} {y : I → ℕ} :
    y ∈ (Fintype.piFinset fun i => if i ∈ S then t i else {0}) ↔
      (∀ i ∈ S, y i ∈ t i) ∧ ∀ i ∉ S, y i = 0 := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i; rwa [ite_eq_left hi] at this
    · have := h i; rw [ite_eq_right hi] at this; exact mem_singleton.mp this
  · rintro ⟨h1, h2⟩ i
    split
    next hi => exact h1 i hi
    next hi => exact mem_singleton.mpr (h2 i hi)

/-- Vectors with two equal entries are rare. -/
lemma ties (S : Finset I) (B : ℕ) :
    ((Fintype.piFinset fun i => if i ∈ S then Icc 1 B else {0}).filter fun y =>
      ¬ ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j).card ≤ S.card ^ 2 * B ^ (S.card - 1) := by
  have sub : ((Fintype.piFinset fun i => if i ∈ S then Icc 1 B else {0}).filter fun y =>
      ¬ ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j) ⊆ (S ×ˢ S).biUnion fun p =>
        (Fintype.piFinset fun i => if i ∈ S then Icc 1 B else {0}).filter fun y =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ y p.1 = y p.2 := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    push Not at h2
    obtain ⟨i, hi, j, hj, h3, h4⟩ := h2
    exact mem_biUnion.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, mem_filter.mpr ⟨h1, hi, hj, h4, h3⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have one : ∀ p ∈ S ×ˢ S, ((Fintype.piFinset fun i => if i ∈ S then Icc 1 B else {0}).filter fun y =>
      p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ y p.1 = y p.2).card ≤ B ^ (S.card - 1) := by
    rintro ⟨i, j⟩ hp
    have hj := (mem_product.mp hp).2
    rw [← card_erase_of_mem hj, ← pi_card (S.erase j) (fun _ => Icc 1 B) (fun _ _ => by simp)]
    refine card_le_card_of_injOn (fun y => Function.update y j 0) ?_ ?_
    · intro y hy
      obtain ⟨h1, _⟩ := mem_filter.mp (mem_coe.mp hy)
      obtain ⟨h1, h2⟩ := mem_pad.mp h1
      refine mem_coe.mpr (mem_pad.mpr ⟨fun k hk => ?_, fun k hk => ?_⟩)
      · obtain ⟨k1, k2⟩ := mem_erase.mp hk
        simp only [Function.update_of_ne k1]; exact h1 k k2
      · by_cases h : k = j
        · simp only [h, Function.update_self]
        · simp only [Function.update_of_ne h]
          exact h2 k fun hh => hk (mem_erase.mpr ⟨h, hh⟩)
    · intro y hy z hz h
      obtain ⟨_, _, _, h1, h2⟩ := mem_filter.mp (mem_coe.mp hy)
      obtain ⟨_, _, _, _, g2⟩ := mem_filter.mp (mem_coe.mp hz)
      simp only at h1 h2 g2
      have e : ∀ k, k ≠ j → y k = z k := fun k hk => by
        have := congrFun h k
        simpa only [Function.update_of_ne hk] using this
      funext k
      by_cases hk : k = j
      · rw [hk, ← h2, ← g2]; exact e i h1
      · exact e k hk
  refine (sum_le_card_nsmul _ _ _ one).trans (le_of_eq ?_)
  rw [card_product, smul_eq_mul, sq]

/-- The number of codes with given cells and given level sizes. -/
theorem codes_count {b : ℕ} (hb : 0 < b) (N0 : ∀ q, 0 ≤ N q) (hρ : 0 < ρ)
    (mono : ∀ k q, m k q ≤ m (k + 1) q) (m0 : ∀ q, m 0 q = 0) (mN : ∀ k q, (m k q : ℝ) ≤ N q)
    (mK : ∀ q, m K q = num c S q) {E : ℕ → ℝ} (X : Finset (I → Fin b))
    (hX : ∀ x ∈ X, (∀ i ∉ S, (x i).val = 0) ∧ ∃ A : ℕ → Finset I, (∀ k, A k ⊆ S) ∧
      (∀ k ≤ K, ∀ q, num c (A k) q = m k q) ∧
      ∀ k < K, ∑ i ∈ A (k + 1), (((x i).val : ℝ) + 1) ≤ b * E (k + 1)) :
    (X.card : ℝ) ≤ (b : ℝ) ^ S.card * Real.exp
      (∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * E (k + 1) + rest N m ρ K + losses N m ρ K) := by
  set Z := Real.exp
      (∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * E (k + 1) + rest N m ρ K + losses N m ρ K) with hZ
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have step : ∀ M : ℕ, 0 < M → (X.card : ℝ) * (M : ℝ) ^ S.card ≤
      (S.card : ℝ) ^ 2 * ((b : ℝ) * M) ^ (S.card - 1) + ((b : ℝ) * M) ^ S.card * Z := by
    intro M hM
    have M0 : (0 : ℝ) < M := by exact_mod_cast hM
    set U := X.biUnion (block S M) with hU
    have memb : ∀ x : I → Fin b, ∀ y, y ∈ block S M x ↔
        (∀ i ∈ S, M * (x i).val < y i ∧ y i ≤ M * ((x i).val + 1)) ∧ ∀ i ∉ S, y i = 0 := by
      intro x y; unfold block; rw [mem_pad]; simp only [mem_Ioc]
    have cU : U.card = X.card * M ^ S.card := by
      rw [hU, card_biUnion]
      · rw [sum_congr rfl (g := fun _ => M ^ S.card) fun x _ => by
          unfold block
          exact pi_card S _ fun i _ => by rw [Nat.card_Ioc, Nat.mul_succ]; omega]
        simp
      · intro x hx z hz hne
        refine disjoint_left.mpr fun y h1 h2 => hne ?_
        funext i
        apply Fin.ext
        by_cases hi : i ∈ S
        · obtain ⟨a1, a2⟩ := ((memb x y).mp h1).1 i hi
          obtain ⟨c1, c2⟩ := ((memb z y).mp h2).1 i hi
          have q1 : (x i).val < (z i).val + 1 := lt_of_mul_lt_mul_left (a1.trans_le c2) (Nat.zero_le M)
          have q2 : (z i).val < (x i).val + 1 := lt_of_mul_lt_mul_left (c1.trans_le a2) (Nat.zero_le M)
          omega
        · rw [(hX x hx).1 i hi, (hX z hz).1 i hi]
    have inP : U ⊆ Fintype.piFinset fun i => if i ∈ S then Icc 1 (b * M) else {0} := by
      intro y hy
      obtain ⟨x, _, h⟩ := mem_biUnion.mp hy
      obtain ⟨h1, h2⟩ := (memb x y).mp h
      refine mem_pad.mpr ⟨fun i hi => mem_Icc.mpr ⟨by have := (h1 i hi).1; omega, ?_⟩, h2⟩
      refine (h1 i hi).2.trans ?_
      rw [mul_comm b M]
      exact Nat.mul_le_mul_left _ (x i).isLt
    have sp := card_filter_add_card_filter_not (s := U)
      (fun y => ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j)
    have bad : (U.filter fun y => ¬ ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j).card ≤
        S.card ^ 2 * (b * M) ^ (S.card - 1) :=
      (card_le_card (filter_subset_filter _ inP)).trans (ties S (b * M))
    have good : ((U.filter fun y => ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j).card : ℝ) ≤
        ((b : ℝ) * M) ^ S.card * Z := by
      have h1 : ∀ y ∈ U.filter (fun y => ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j), (1 : ℝ) ≤
          Real.exp (∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * E (k + 1) + rest N m ρ K) *
          ∏ i ∈ S, ((y i : ℝ) / (b * M : ℕ)) ^ (-expn N m ρ (c i) (rk c S y i)) := by
        intro y hy
        obtain ⟨hy, inj⟩ := mem_filter.mp hy
        obtain ⟨x, hx, h⟩ := mem_biUnion.mp hy
        obtain ⟨h1, h2⟩ := (memb x y).mp h
        obtain ⟨-, A, a1, a2, a3⟩ := hX x hx
        refine pay N0 hρ mono m0 mN mK a1 a2 inj (fun i hi => by have := (h1 i hi).1; omega)
          (by positivity) fun k hk => ?_
        rw [div_le_iff₀ (by positivity)]
        calc ∑ i ∈ A (k + 1), (y i : ℝ) ≤ ∑ i ∈ A (k + 1), M * (((x i).val : ℝ) + 1) :=
              sum_le_sum fun i hi => by exact_mod_cast (h1 i (a1 _ hi)).2
          _ = M * ∑ i ∈ A (k + 1), (((x i).val : ℝ) + 1) := by rw [mul_sum]
          _ ≤ M * (b * E (k + 1)) := mul_le_mul_of_nonneg_left (a3 k hk) M0.le
          _ = _ := by push_cast; ring
      have sub : U.filter (fun y => ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j) ⊆ box S (b * M) := by
        intro y hy
        obtain ⟨hy, inj⟩ := mem_filter.mp hy
        obtain ⟨g1, g2⟩ := mem_pad.mp (inP hy)
        exact mem_box.mpr ⟨fun i hi => mem_Icc.mp (g1 i hi), g2, inj⟩
      calc _ = ∑ _y ∈ U.filter (fun y => ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j), (1 : ℝ) := by simp
        _ ≤ _ := sum_le_sum h1
        _ ≤ ∑ y ∈ box S (b * M),
            Real.exp (∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * E (k + 1) + rest N m ρ K) *
            ∏ i ∈ S, ((y i : ℝ) / (b * M : ℕ)) ^ (-expn N m ρ (c i) (rk c S y i)) :=
          sum_le_sum_of_subset_of_nonneg sub fun y _ _ => mul_nonneg (Real.exp_pos _).le
            (prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _)
        _ ≤ Real.exp (∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * E (k + 1) + rest N m ρ K) *
            (((b * M : ℕ) : ℝ) ^ S.card * Real.exp (losses N m ρ K)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (weights N0 hρ mN mK (Nat.mul_pos hb hM)) (Real.exp_pos _).le
        _ = _ := by rw [hZ, Real.exp_add _ (losses N m ρ K)]; push_cast; ring
    have h2 : (X.card : ℝ) * (M : ℝ) ^ S.card = (U.card : ℝ) := by rw [cU]; push_cast; rfl
    rw [h2, ← sp]
    have bad' : ((U.filter fun y => ¬ ∀ i ∈ S, ∀ j ∈ S, y i = y j → i = j).card : ℝ) ≤
        (S.card : ℝ) ^ 2 * ((b : ℝ) * M) ^ (S.card - 1) := by exact_mod_cast bad
    push_cast
    linarith
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · have := step 1 Nat.one_pos
    simpa [h0] using this
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set C := (S.card : ℝ) ^ 2 * (b : ℝ) ^ (S.card - 1) with hC
    have C0 : 0 ≤ C := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
    have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    have h := step M (by exact_mod_cast M0)
    have e : (M : ℝ) ^ S.card = M * (M : ℝ) ^ (S.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h0]
    have p : 0 < (M : ℝ) ^ (S.card - 1) := by positivity
    rw [div_lt_iff₀ hε] at hM
    rw [mul_pow, mul_pow] at h
    have h3 : (X.card : ℝ) * (M : ℝ) ^ S.card ≤ ((b : ℝ) ^ S.card * Z + ε) * (M : ℝ) ^ S.card := by
      have : C * (M : ℝ) ^ (S.card - 1) ≤ ε * (M : ℝ) ^ S.card := by
        rw [e]
        calc _ ≤ (M * ε) * (M : ℝ) ^ (S.card - 1) := mul_le_mul_of_nonneg_right hM.le p.le
          _ = _ := by ring
      calc _ ≤ _ := h
        _ = C * (M : ℝ) ^ (S.card - 1) + (b : ℝ) ^ S.card * Z * (M : ℝ) ^ S.card := by rw [hC]; ring
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right h3 (by positivity)

end Rarity.Two
