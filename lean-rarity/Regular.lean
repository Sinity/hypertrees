/- SPDX-License-Identifier: Apache-2.0 -/
import Shadow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Weak regularity for functions of `p+1` coordinates, tested against products of
functions which each miss one coordinate. The approximation is a cell average. -/
noncomputable section
namespace Rarity
open Finset
open scoped Classical

section Mean
variable {Ω κ κ' : Type} [Fintype Ω]

/-- Mean of `f` on the cell with colour `k`. -/
def mean (P : Ω → κ) (f : Ω → ℝ) (k : κ) : ℝ :=
  (∑ y ∈ univ.filter (P · = k), f y) / (univ.filter (P · = k)).card

lemma mean_nonneg (P : Ω → κ) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) (k : κ) : 0 ≤ mean P f k :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma mean_le_one (P : Ω → κ) {f : Ω → ℝ} (h : ∀ x, f x ≤ 1) (k : κ) : mean P f k ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc _ ≤ ∑ _y ∈ univ.filter (P · = k), (1 : ℝ) := sum_le_sum fun x _ => h x
    _ = _ := by simp

variable [Fintype κ] [Fintype κ']

lemma mean_sum (P : Ω → κ) (f : Ω → ℝ) (φ : κ → ℝ) :
    ∑ x, mean P f (P x) * φ (P x) = ∑ x, f x * φ (P x) := by
  rw [← sum_fiberwise univ P, ← sum_fiberwise univ P (fun x => f x * φ (P x))]
  refine sum_congr rfl fun k _ => ?_
  have h1 : ∑ x ∈ univ.filter (P · = k), mean P f (P x) * φ (P x) =
      ∑ _x ∈ univ.filter (P · = k), mean P f k * φ k :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have h2 : ∑ x ∈ univ.filter (P · = k), f x * φ (P x) =
      (∑ x ∈ univ.filter (P · = k), f x) * φ k := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [h1, h2, sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rcases (univ.filter (P · = k)).eq_empty_or_nonempty with h | h
  · simp [h]
  · have : ((univ.filter (P · = k)).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr h).ne'
    rw [mean, mul_div_cancel₀ _ this]

lemma mean_self (P : Ω → κ) (f : Ω → ℝ) :
    ∑ x, f x * mean P f (P x) = ∑ x, mean P f (P x) ^ 2 := by
  rw [← mean_sum P f (mean P f)]
  exact sum_congr rfl fun x _ => (sq _).symm

/-- Refining the cells by a set on which the error correlates raises the energy. -/
lemma increment (P : Ω → κ) (Q : Ω → κ') (π : κ' → κ) (h : ∀ x, π (Q x) = P x)
    (f : Ω → ℝ) (ψ : κ' → ℝ) (hψ : ∀ k, ψ k ^ 2 ≤ 1) :
    (∑ x, (f x - mean P f (P x)) * ψ (Q x)) ^ 2 ≤
      (∑ x, mean Q f (Q x) ^ 2 - ∑ x, mean P f (P x) ^ 2) * Fintype.card Ω := by
  have h1 : ∑ x, (f x - mean P f (P x)) * ψ (Q x) =
      ∑ x, (mean Q f (Q x) - mean P f (P x)) * ψ (Q x) := by
    simp only [sub_mul, sum_sub_distrib]
    rw [mean_sum Q f ψ]
  have h2 : ∑ x, mean Q f (Q x) * mean P f (P x) = ∑ x, mean P f (P x) ^ 2 := by
    rw [← mean_self]
    have := mean_sum Q f (fun k => mean P f (π k))
    simpa only [h] using this
  have h3 : ∑ x, (mean Q f (Q x) - mean P f (P x)) ^ 2 =
      ∑ x, mean Q f (Q x) ^ 2 - ∑ x, mean P f (P x) ^ 2 := by
    have : ∀ x, (mean Q f (Q x) - mean P f (P x)) ^ 2 =
        mean Q f (Q x) ^ 2 - 2 * (mean Q f (Q x) * mean P f (P x)) + mean P f (P x) ^ 2 :=
      fun x => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2]
    ring
  rw [h1, ← h3]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  gcongr
  calc _ ≤ ∑ _x : Ω, (1 : ℝ) := sum_le_sum fun x _ => hψ _
    _ = _ := by simp

end Mean

variable {V : Type} [Fintype V] {p : ℕ}

/-- One Boolean function for each omitted coordinate. -/
abbrev Layer (V : Type) (p : ℕ) := Fin (p+1) → (Fin p → V) → Bool

def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
lemma bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

/-- The cell of a tuple under finitely many layers. -/
def cell {r : ℕ} (h : Fin r → Layer V p) (x : Fin (p+1) → V) : Fin r → Fin (p+1) → Bool :=
  fun j i => h j i (i.removeNth x)

/-- The structured approximation of `f`. -/
def approx {r : ℕ} (h : Fin r → Layer V p) (f : (Fin (p+1) → V) → ℝ) (x : Fin (p+1) → V) : ℝ :=
  mean (cell h) f (cell h x)

/-- After fewer than `R` refinements all Boolean cylinder products are nearly orthogonal
to the error. -/
theorem stop (f : (Fin (p+1) → V) → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {R : ℕ} (hR : 0 < R) : ∃ r < R, ∃ h : Fin r → Layer V p, ∀ u : Layer V p,
      (∑ x, (f x - approx h f x) * ∏ i, bit (u i (i.removeNth x))) ^ 2 ≤
        (Fintype.card (Fin (p+1) → V) : ℝ) ^ 2 / R := by
  set N : ℝ := (Fintype.card (Fin (p+1) → V) : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  by_contra hcon
  push Not at hcon
  have grow : ∀ r ≤ R, ∃ h : Fin r → Layer V p,
      (r : ℝ) * (N / R) ≤ ∑ x, approx h f x ^ 2 ∧ (0 < r → (r : ℝ) * (N / R) <
        ∑ x, approx h f x ^ 2) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_, fun h => absurd h (lt_irrefl 0)⟩
      simp only [Nat.cast_zero, zero_mul]
      exact sum_nonneg fun _ _ => sq_nonneg _
    | succ r ih =>
      intro hr
      obtain ⟨h, hh, -⟩ := ih (by omega)
      obtain ⟨u, hu⟩ := hcon r (by omega) h
      have hi := increment (cell h) (cell (Fin.snoc h u : Fin (r+1) → Layer V p))
        (fun k j => k j.castSucc) (by
          intro x; funext j i; simp [cell]) f
        (fun k => ∏ i, bit (k (Fin.last r) i)) (by
          intro k
          refine pow_le_one₀ (prod_nonneg fun i _ => bit_nonneg _) ?_
          exact prod_le_one₀ (fun i _ => bit_nonneg _) fun i _ => bit_le_one _)
      simp only [cell, Fin.snoc_last] at hi
      have hi' := hu.trans_le hi
      change N ^ 2 / R < (∑ x, approx (Fin.snoc h u : Fin (r+1) → Layer V p) f x ^ 2 -
        ∑ x, approx h f x ^ 2) * N at hi'
      have Npos : 0 < N := by
        rcases N0.eq_or_lt with h' | h'
        · rw [← h'] at hi'; simp at hi'
        · exact h'
      have key : N / R < ∑ x, approx (Fin.snoc h u : Fin (r+1) → Layer V p) f x ^ 2 -
          ∑ x, approx h f x ^ 2 := by
        refine lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_of_eq ?_) hi') N0
        ring
      refine ⟨Fin.snoc h u, ?_, fun _ => ?_⟩ <;> push_cast <;> linarith
  obtain ⟨h, -, hh⟩ := grow R le_rfl
  have hh := hh hR
  rw [mul_div_cancel₀ _ R0.ne'] at hh
  have : ∑ x, approx h f x ^ 2 ≤ N := by
    calc _ ≤ ∑ _x : Fin (p+1) → V, (1 : ℝ) := sum_le_sum fun x _ =>
          pow_le_one₀ (mean_nonneg _ h0 _) (mean_le_one _ h1 _)
      _ = _ := by simp [hN]
  linarith

/-- A linear functional on `[0,1]`-valued functions is dominated at a Boolean one. -/
lemma round {Z : Type} [Fintype Z] (c w : Z → ℝ) (h0 : ∀ z, 0 ≤ w z) (h1 : ∀ z, w z ≤ 1) :
    ∃ b : Z → Bool, |∑ z, w z * c z| ≤ |∑ z, bit (b z) * c z| := by
  rcases le_total 0 (∑ z, w z * c z) with h | h
  · refine ⟨fun z => decide (0 < c z), ?_⟩
    rw [abs_of_nonneg h]
    refine le_trans (sum_le_sum fun z _ => ?_) (le_abs_self _)
    by_cases hc : 0 < c z
    · simp only [bit, hc, decide_true, ite_true]
      nlinarith [h1 z]
    · simp only [bit, hc, decide_false, Bool.false_eq_true, ite_false]
      nlinarith [h0 z]
  · refine ⟨fun z => decide (c z < 0), ?_⟩
    rw [abs_of_nonpos h]
    refine le_trans (neg_le_neg (sum_le_sum fun z _ => ?_)) (neg_le_abs _)
    by_cases hc : c z < 0
    · simp only [bit, hc, decide_true, ite_true]
      nlinarith [h1 z]
    · simp only [bit, hc, decide_false, Bool.false_eq_true, ite_false]
      nlinarith [h0 z]

lemma round_all (φ : (Fin (p+1) → V) → ℝ) (u : Fin (p+1) → (Fin p → V) → ℝ)
    (h0 : ∀ i z, 0 ≤ u i z) (h1 : ∀ i z, u i z ≤ 1) :
    ∃ b : Layer V p, |∑ x, φ x * ∏ i, u i (i.removeNth x)| ≤
      |∑ x, φ x * ∏ i, bit (b i (i.removeNth x))| := by
  have step : ∀ I : Finset (Fin (p+1)), ∃ b : Layer V p,
      |∑ x, φ x * ∏ i, u i (i.removeNth x)| ≤
      |∑ x, φ x * ∏ i, (if i ∈ I then bit (b i (i.removeNth x)) else u i (i.removeNth x))| := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ _ => false, by simp⟩
    | insert i I hi ih =>
      obtain ⟨b, hb⟩ := ih
      let W := fun x : Fin (p+1) → V => φ x * ∏ j ∈ univ.erase i,
        (if j ∈ I then bit (b j (j.removeNth x)) else u j (j.removeNth x))
      let c := fun z : Fin p → V => ∑ x ∈ univ.filter (fun x => i.removeNth x = z), W x
      have col : ∀ w : (Fin p → V) → ℝ,
          ∑ x, W x * w (i.removeNth x) = ∑ z, w z * c z := by
        intro w
        rw [← sum_fiberwise univ (fun x : Fin (p+1) → V => i.removeNth x)]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, mul_comm]
      obtain ⟨b', hb'⟩ := round c (u i) (h0 i) (h1 i)
      refine ⟨Function.update b i b', hb.trans ?_⟩
      have e1 : ∑ x, φ x * ∏ j, (if j ∈ I then bit (b j (j.removeNth x))
          else u j (j.removeNth x)) = ∑ z, u i z * c z := by
        rw [← col]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_right hi]
        ring
      have e2 : ∑ x, φ x * ∏ j, (if j ∈ insert i I then
          bit (Function.update b i b' j (j.removeNth x)) else u j (j.removeNth x)) =
            ∑ z, bit (b' z) * c z := by
        rw [← col (fun z => bit (b' z))]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left (mem_insert_self _ _),
          Function.update_self]
        have : ∏ j ∈ univ.erase i, (if j ∈ insert i I then
            bit (Function.update b i b' j (j.removeNth x)) else u j (j.removeNth x)) =
            ∏ j ∈ univ.erase i, (if j ∈ I then bit (b j (j.removeNth x))
              else u j (j.removeNth x)) := by
          refine prod_congr rfl fun j hj => ?_
          have ne := (mem_erase.mp hj).1
          rw [Function.update_of_ne ne]
          simp [mem_insert, ne]
        rw [this]
        ring
      rw [e1, e2]
      exact hb'
  obtain ⟨b, hb⟩ := step univ
  exact ⟨b, by simpa using hb⟩

/-- The error is nearly orthogonal to every product with one factor exchanged. -/
lemma exchange (φ : (Fin (p+1) → V) → ℝ) {δ : ℝ}
    (hφ : ∀ u : Layer V p, |∑ x, φ x * ∏ i, bit (u i (i.removeNth x))| ≤ δ)
    (k : Fin (p+2)) (w : Fin (p+2) → (Fin (p+1) → V) → ℝ)
    (h0 : ∀ i z, 0 ≤ w i z) (h1 : ∀ i z, w i z ≤ 1) :
    |∑ X : Fin (p+2) → V, φ (k.removeNth X) * ∏ j ∈ univ.erase k, w j (j.removeNth X)| ≤
      Fintype.card V * δ := by
  have split : ∑ X : Fin (p+2) → V, φ (k.removeNth X) *
      ∏ j ∈ univ.erase k, w j (j.removeNth X) =
      ∑ v : V, ∑ x : Fin (p+1) → V, φ x * ∏ j : Fin (p+1),
        w (k.succAbove j) ((k.succAbove j).removeNth (k.insertNth v x : Fin (p+2) → V)) := by
    rw [← (Fin.insertNthEquiv (fun _ : Fin (p+2) => V) k).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
    simp only [Fin.insertNthEquiv_apply, Fin.removeNth_insertNth]
    congr 1
    have h := Fin.prod_univ_succAbove
      (fun j => if j = k then 1 else w j (j.removeNth (k.insertNth v x : Fin (p+2) → V))) k
    simp only [ite_true, one_mul, Fin.succAbove_ne, ite_false] at h
    rw [← h, ← mul_prod_erase univ _ (mem_univ k), ite_eq_left rfl, one_mul]
    exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
  rw [split]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _v : V, δ := sum_le_sum fun v _ => ?_
    _ = _ := by simp
  have indep : ∀ (j : Fin (p+1)) (x y : Fin (p+1) → V), j.removeNth x = j.removeNth y →
      (k.succAbove j).removeNth (k.insertNth v x : Fin (p+2) → V) =
        (k.succAbove j).removeNth (k.insertNth v y : Fin (p+2) → V) := by
    intro j x y hxy
    funext l
    simp only [Fin.removeNth]
    rcases Fin.eq_self_or_eq_succAbove k ((k.succAbove j).succAbove l) with e | ⟨m, e⟩
    · rw [e]; simp
    · rw [e]
      simp only [Fin.insertNth_apply_succAbove]
      have hm : m ≠ j := by
        rintro rfl
        exact (Fin.succAbove_ne _ _) e
      obtain ⟨m', rfl⟩ := Fin.exists_succAbove_eq hm
      exact congrFun hxy m'
  let u : Fin (p+1) → (Fin p → V) → ℝ := fun j z =>
    w (k.succAbove j) ((k.succAbove j).removeNth
      (k.insertNth v (j.insertNth v z : Fin (p+1) → V) : Fin (p+2) → V))
  have hu : ∀ x : Fin (p+1) → V, ∏ j : Fin (p+1),
      w (k.succAbove j) ((k.succAbove j).removeNth (k.insertNth v x : Fin (p+2) → V)) =
        ∏ j, u j (j.removeNth x) := by
    intro x
    refine prod_congr rfl fun j _ => ?_
    simp only [u]
    rw [indep j x (j.insertNth v (j.removeNth x)) (by rw [Fin.removeNth_insertNth])]
  simp only [hu]
  obtain ⟨b, hb⟩ := round_all φ u (fun _ _ => h0 _ _) (fun _ _ => h1 _ _)
  exact hb.trans (hφ b)

/-- Replacing all factors in the simplex product. -/
theorem replace (f g : (Fin (p+1) → V) → ℝ) {δ : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hφ : ∀ u : Layer V p, |∑ x, (f x - g x) * ∏ i, bit (u i (i.removeNth x))| ≤ δ) :
    ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), f (j.removeNth X) ≤
      ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), g (j.removeNth X) + (p+2) * (Fintype.card V * δ) := by
  have step : ∀ I : Finset (Fin (p+2)),
      ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), f (j.removeNth X) ≤
        ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), (if j ∈ I then g (j.removeNth X) else f (j.removeNth X)) +
          I.card * (Fintype.card V * δ) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | insert k I hk ih =>
      have h := exchange (fun x => f x - g x) hφ k
        (fun j => if j ∈ I then g else f)
        (fun j z => by split; exacts [hg0 z, hf0 z])
        (fun j z => by split; exacts [hg1 z, hf1 z])
      have e : ∑ X : Fin (p+2) → V, (f (k.removeNth X) - g (k.removeNth X)) *
          ∏ j ∈ univ.erase k, (if j ∈ I then g else f) (j.removeNth X) =
          ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), (if j ∈ I then g (j.removeNth X) else f (j.removeNth X)) -
          ∑ X : Fin (p+2) → V, ∏ j,
            (if j ∈ insert k I then g (j.removeNth X) else f (j.removeNth X)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun X _ => ?_
        rw [← mul_prod_erase univ _ (mem_univ k), ite_eq_right hk,
          ← mul_prod_erase univ (fun j => if j ∈ insert k I then _ else _) (mem_univ k),
          ite_eq_left (mem_insert_self _ _), sub_mul]
        congr 2
        · exact prod_congr rfl fun j _ => by split <;> rfl
        · refine prod_congr rfl fun j hj => ?_
          simp only [mem_insert, (mem_erase.mp hj).1, false_or]
          split <;> rfl
      have h' := (le_abs_self _).trans h
      rw [e] at h'
      rw [card_insert_of_notMem hk]
      push_cast
      linarith
  have := step univ
  simpa using this

/-- Loomis–Whitney for one function, with squares in place of the `(p+1)`st powers. -/
theorem shadow (hp : 1 ≤ p) (g : (Fin (p+1) → V) → ℝ) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), g (j.removeNth X) ≤
      (∑ x, g x ^ 2) ^ (((p : ℝ) + 2) / (p + 1)) := by
  have h := loomis (V := V) (p+1) (Nat.succ_pos p) (fun _ x => (g x).toNNReal)
  rw [← NNReal.coe_le_coe] at h
  push_cast at h
  simp only [prod_const, card_univ, Fintype.card_fin, Real.coe_toNNReal _ (h0 _)] at h
  refine h.trans ?_
  have pow : ∀ x, g x ^ ((p : ℝ) + 1) ≤ g x ^ 2 := by
    intro x
    have e : g x ^ ((p : ℝ) + 1) = g x ^ (p + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [e]
    exact pow_le_pow_of_le_one (h0 x) (h1 x) (by omega)
  have s0 : 0 ≤ ∑ x, g x ^ ((p : ℝ) + 1) := sum_nonneg fun x _ => Real.rpow_nonneg (h0 x) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul s0]
  have e : 1 / ((p : ℝ) + 1) * ((p + 1 + 1 : ℕ) : ℝ) = ((p : ℝ) + 2) / (p + 1) := by
    push_cast; ring
  rw [e]
  exact Real.rpow_le_rpow s0 (sum_le_sum fun x _ => pow x) (by positivity)

/-- Every `{0,1}`-valued function has a structured approximation, from a family fixed in
advance, whose energy controls its simplex count. -/
theorem regular (hp : 1 ≤ p) (f : (Fin (p+1) → V) → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {R : ℕ} (hR : 0 < R) : ∃ r < R, ∃ h : Fin r → Layer V p,
      ∑ x, f x * approx h f x = ∑ x, approx h f x ^ 2 ∧
      ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), f (j.removeNth X) ≤
        (∑ x, approx h f x ^ 2) ^ (((p : ℝ) + 2) / (p + 1)) +
          (p+2) * (Fintype.card V : ℝ) ^ (p+2) / √R := by
  obtain ⟨r, hr, h, hh⟩ := stop f h0 h1 hR
  refine ⟨r, hr, h, mean_self _ _, ?_⟩
  have hφ : ∀ u : Layer V p, |∑ x, (f x - approx h f x) * ∏ i, bit (u i (i.removeNth x))| ≤
      (Fintype.card V : ℝ) ^ (p+1) / √R := by
    intro u
    refine Real.abs_le_sqrt (hh u) |>.trans (le_of_eq ?_)
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    simp
  have g0 : ∀ x, 0 ≤ approx h f x := fun x => mean_nonneg _ h0 _
  have g1 : ∀ x, approx h f x ≤ 1 := fun x => mean_le_one _ h1 _
  refine (replace f (approx h f) h0 h1 g0 g1 hφ).trans ?_
  refine add_le_add (shadow hp _ g0 g1) (le_of_eq ?_)
  ring

end Rarity
