/- SPDX-License-Identifier: Apache-2.0 -/
import Shape
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Averages over the labels. All sums are geometric. The cost per edge tends to `rate2`
as the grid ratio tends to 1. -/
noncomputable section
namespace Rarity.Low
open Finset Real Filter Topology

/-- Proportion of the vertices with label at least `a`, before rounding. -/
def PP (x : ℝ) (a : ℕ) : ℝ := if a = 0 then 1 else 4 / 5 * x ^ (2 * a)
def pp (x : ℝ) (a : ℕ) : ℝ := PP x a - PP x (a+1)

variable {x : ℝ} {i J : ℕ}

lemma PP_succ (a : ℕ) : PP x (a+1) = 4 / 5 * x ^ (2 * (a+1)) := ite_eq_right (by omega)
lemma PP_nonneg (h0 : 0 < x) (a : ℕ) : 0 ≤ PP x a := by unfold PP; split <;> positivity
lemma pp_zero : pp x 0 = 1 - 4 / 5 * x ^ 2 := by rw [pp, PP_succ, PP, ite_eq_left rfl]
lemma pp_succ (a : ℕ) : pp x (a+1) = 4 / 5 * (1 - x ^ 2) * x ^ (2 * (a+1)) := by
  rw [pp, PP_succ, PP_succ]; ring
lemma pp_nonneg (h0 : 0 < x) (h1 : x ≤ 1) (a : ℕ) : 0 ≤ pp x a := by
  have h2 : x ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  cases a with
  | zero => rw [pp_zero]; linarith
  | succ a =>
    rw [pp_succ]
    have : 0 ≤ 1 - x ^ 2 := by linarith
    positivity
lemma pp_sum (J : ℕ) : ∑ a ∈ range J, pp x a = 1 - PP x J := by
  unfold pp; rw [sum_range_sub' (PP x) J]; simp [PP]

lemma hh_old {a : ℕ} (h : a ≤ i) : hh x a i = x ^ (6 * i - 5 * a) := ite_eq_right (by omega)
lemma hh_new {a : ℕ} (h : i < a) : hh x a i = x ^ i := ite_eq_left h
lemma hh_mono (h0 : 0 < x) (h1 : x ≤ 1) (a i : ℕ) : hh x a i ≤ hh x (a+1) i := by
  unfold hh; split_ifs <;> first | omega | exact pow_le_pow_of_le_one h0.le h1 (by omega)

/-- The available proportion of triangles is almost `x ^ (4 i)`. -/
theorem supply (h0 : 0 < x) (h1 : x ≤ 1) (hJ : x ^ (2 * J) ≤ 4 / 5) (hi : i ≤ J) :
    x ^ 2 * x ^ (4 * i) ≤ ∑ a ∈ range J, pp x a * hh x a i ^ 2 + PP x J := by
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have old : ∀ i : ℕ, 1 / 5 * x ^ (4 * i) ≤ ∑ a ∈ range (i+1), pp x a * hh x a i ^ 2 := by
    intro i
    induction i with
    | zero => simp only [zero_add, sum_range_one, pp_zero]; simp [hh]; linarith
    | succ i ih =>
      rw [sum_range_succ, hh_old le_rfl, pp_succ]
      have e : ∑ a ∈ range (i+1), pp x a * hh x a (i+1) ^ 2 =
          x ^ 12 * ∑ a ∈ range (i+1), pp x a * hh x a i ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun a ha => ?_
        have : st a i = 6 := ite_eq_right (by have := mem_range.mp ha; omega)
        rw [hh_succ, this]; ring
      rw [e]
      have a1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ x ^ 12)
      have e2 : (x ^ (6 * (i+1) - 5 * (i+1))) ^ 2 = x ^ (2 * (i+1)) := by
        rw [← pow_mul]; congr 1; omega
      rw [e2]
      have key : 0 ≤ x ^ 8 + 4 * (1 - x ^ 2) - 1 := by nlinarith [sq_nonneg (x ^ 4 - 1), sq_nonneg (x ^ 2 - 1)]
      have := mul_nonneg (by positivity : 0 ≤ 1 / 5 * x ^ (4 * i + 4)) key
      have e3 : 1 / 5 * x ^ (4 * i + 4) * (x ^ 8 + 4 * (1 - x ^ 2) - 1) =
          x ^ 12 * (1 / 5 * x ^ (4 * i)) + 4 / 5 * (1 - x ^ 2) * x ^ (2 * (i+1)) * x ^ (2 * (i+1)) -
            1 / 5 * x ^ (4 * (i+1)) := by ring
      linarith
  rcases hi.lt_or_eq with h | h
  · have new : ∀ j, i + 1 ≤ j → x ^ (2 * i) * PP x (i+1) + ∑ a ∈ range (i+1), pp x a * hh x a i ^ 2 ≤
        ∑ a ∈ range j, pp x a * hh x a i ^ 2 + x ^ (2 * i) * PP x j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => linarith
      | succ j hj ih =>
        rw [sum_range_succ (fun a => pp x a * hh x a i ^ 2) j, hh_new (show i < j by omega), ← pow_mul,
          mul_comm i 2]
        have : pp x j = PP x j - PP x (j+1) := rfl
        rw [this]; linarith
    have a1 := new J h
    have a2 : x ^ (2 * i) * PP x J ≤ PP x J :=
      mul_le_of_le_one_left (PP_nonneg h0 J) (pow_le_one₀ h0.le h1)
    have a3 := old i
    rw [PP_succ] at a1
    have p : 0 < x ^ (4 * i) := by positivity
    have e : x ^ (2 * i) * (4 / 5 * x ^ (2 * (i+1))) = 4 / 5 * (x ^ 2 * x ^ (4 * i)) := by ring
    have : x ^ 2 * x ^ (4 * i) ≤ x ^ (4 * i) := mul_le_of_le_one_left p.le x2
    linarith
  · subst h
    have a1 : 0 ≤ ∑ a ∈ range i, pp x a * hh x a i ^ 2 :=
      sum_nonneg fun a _ => mul_nonneg (pp_nonneg h0 h1 a) (sq_nonneg _)
    have a2 : x ^ 2 * x ^ (4 * i) ≤ PP x i := by
      cases i with
      | zero => simp at hJ; norm_num at hJ
      | succ i =>
        rw [PP_succ]
        have e : x ^ 2 * x ^ (4 * (i+1)) = x ^ 2 * (x ^ (2 * (i+1)) * x ^ (2 * (i+1))) := by ring
        rw [e]
        refine (mul_le_of_le_one_left (by positivity) x2).trans ?_
        exact mul_le_mul_of_nonneg_right hJ (by positivity)
    linarith

/-- Larger label counts only increase the supply. -/
lemma abel_counts (C : ℕ → ℝ) (n : ℝ) (f : ℕ → ℝ) (h0 : C 0 = n) (hC : ∀ a, n * PP x a ≤ C a)
    (f0 : ∀ a, f a ≤ f (a+1)) (f1 : ∀ a, f a ≤ 1) :
    n * (∑ a ∈ range J, pp x a * f a + PP x J) ≤ ∑ a ∈ range J, (C a - C (a+1)) * f a + C J := by
  have key : ∀ j, n * (∑ a ∈ range j, pp x a * f a) ≤
      ∑ a ∈ range j, (C a - C (a+1)) * f a + (C j - n * PP x j) * f j := by
    intro j
    induction j with
    | zero => simp [h0, PP]
    | succ j ih =>
      rw [sum_range_succ, sum_range_succ]
      have := mul_le_mul_of_nonneg_left (f0 j) (sub_nonneg.mpr (hC (j+1)))
      unfold pp at *
      linarith
  have a := key J
  have b := mul_le_mul_of_nonneg_left (f1 J) (sub_nonneg.mpr (hC J))
  linarith

/-- Coefficients of the activity of the labels which are already passed. -/
def al (x : ℝ) : ℝ := 8 / 15 * (x ^ 2)⁻¹
def be (x : ℝ) : ℝ := al x - 1 + 4 / 5 * x ^ 2

lemma be_nonneg (h0 : 0 < x) : 0 ≤ be x := by
  unfold be al
  have p : 0 < x ^ 2 := by positivity
  have : 0 ≤ (8 / 15 - x ^ 2 + 4 / 5 * (x ^ 2) ^ 2) * (x ^ 2)⁻¹ :=
    mul_nonneg (by nlinarith [sq_nonneg (x ^ 2 - 5 / 8)]) (by positivity)
  have e : (8 / 15 - x ^ 2 + 4 / 5 * (x ^ 2) ^ 2) * (x ^ 2)⁻¹ =
      8 / 15 * (x ^ 2)⁻¹ - 1 + 4 / 5 * x ^ 2 := by field_simp
  linarith

lemma old_sum (h0 : 0 < x) (h1 : x ≤ 1) : ∀ i : ℕ, ∑ a ∈ range (i+1), pp x a * hh x a i ≤
    al x * x ^ (3 * i) - be x * (x ^ (3 * i)) ^ 2 := by
  intro i
  induction i with
  | zero => simp only [zero_add, sum_range_one, pp_zero]; simp [hh, be]; linarith
  | succ i ih =>
    rw [sum_range_succ, hh_old le_rfl, pp_succ]
    have e : ∑ a ∈ range (i+1), pp x a * hh x a (i+1) =
        x ^ 6 * ∑ a ∈ range (i+1), pp x a * hh x a i := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have : st a i = 6 := ite_eq_right (by have := mem_range.mp ha; omega)
      rw [hh_succ, this]; ring
    rw [e, show 6 * (i+1) - 5 * (i+1) = i + 1 by omega]
    have a1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ x ^ 6)
    have key : 4 / 5 * (1 - x ^ 2) ≤ al x * (1 - x ^ 3) := by
      unfold al
      have p : 0 < x ^ 2 := by positivity
      have : 0 ≤ (1 - x) ^ 2 * (3 * x ^ 2 + 4 * x + 2) * (4 / 15 * (x ^ 2)⁻¹) := by positivity
      have e : (1 - x) ^ 2 * (3 * x ^ 2 + 4 * x + 2) * (4 / 15 * (x ^ 2)⁻¹) =
          8 / 15 * (x ^ 2)⁻¹ * (1 - x ^ 3) - 4 / 5 * (1 - x ^ 2) := by field_simp; ring
      linarith
    have a2 := mul_le_mul_of_nonneg_right key (by positivity : 0 ≤ x ^ (3 * (i+1)))
    have e3 : 4 / 5 * (1 - x ^ 2) * x ^ (2 * (i+1)) * x ^ (i+1) =
        4 / 5 * (1 - x ^ 2) * x ^ (3 * (i+1)) := by ring
    have e4 : x ^ 6 * (al x * x ^ (3 * i) - be x * (x ^ (3 * i)) ^ 2) =
        al x * x ^ 3 * x ^ (3 * (i+1)) - be x * (x ^ (3 * (i+1))) ^ 2 := by ring
    rw [e3]; linarith

lemma new_sum (h0 : 0 < x) (h1 : x ≤ 1) (i J : ℕ) :
    ∑ a ∈ range J, (if i < a then pp x a * hh x a i else 0) ≤ 4 / 5 * x ^ (3 * i) := by
  have key : ∀ j, ∑ a ∈ range j, (if i < a then pp x a else 0) + PP x (max j (i+1)) = PP x (i+1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      by_cases h : i < j
      · rw [ite_eq_left h]
        rw [max_eq_left (by omega)] at ih ⊢
        rw [pp]; linarith
      · rw [ite_eq_right h]
        rw [max_eq_right (by omega)] at ih ⊢
        linarith
  have e : ∑ a ∈ range J, (if i < a then pp x a * hh x a i else 0) =
      x ^ i * ∑ a ∈ range J, (if i < a then pp x a else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    split
    · next h => rw [hh_new h, mul_comm]
    · simp
  rw [e]
  have a1 : ∑ a ∈ range J, (if i < a then pp x a else 0) ≤ PP x (i+1) := by
    have := PP_nonneg h0 (max J (i+1)); linarith [key J]
  refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans ?_
  rw [PP_succ]
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have : x ^ i * (4 / 5 * x ^ (2 * (i+1))) = 4 / 5 * x ^ (3 * i) * x ^ 2 := by ring
  rw [this]
  exact mul_le_of_le_one_right (by positivity) x2

lemma level_total (h0 : 0 < x) (h1 : x ≤ 1) (hi : i < J) :
    ∑ a ∈ range J, ∑ b ∈ range J, pp x a * pp x b * (vv x a b i * psi' x (kk a b i)) ≤
      16 / 25 * psi' x 2 * x ^ (6 * i) + 8 / 5 * psi' x 7 * (al x * x ^ (6 * i) - be x * x ^ (9 * i)) +
        psi' x 12 * (al x ^ 2 * x ^ (6 * i) - 2 * al x * be x * x ^ (9 * i) + be x ^ 2 * x ^ (12 * i)) := by
  set f : ℕ → ℝ := fun a => if i < a then pp x a * hh x a i else 0 with hf
  set g : ℕ → ℝ := fun a => if i < a then 0 else pp x a * hh x a i with hg
  have p2 := psi_nonneg h0 h1 2 (by norm_num)
  have p7 := psi_nonneg h0 h1 7 (by norm_num)
  have p12 := psi_nonneg h0 h1 12 (by norm_num)
  have e : ∀ a b, pp x a * pp x b * (vv x a b i * psi' x (kk a b i)) =
      psi' x 2 * (f a * f b) + psi' x 7 * (f a * g b) + psi' x 7 * (g a * f b) +
        psi' x 12 * (g a * g b) := by
    intro a b
    simp only [hf, hg, vv, kk, st]
    split_ifs <;> simp <;> ring
  have e2 : ∑ a ∈ range J, ∑ b ∈ range J, pp x a * pp x b * (vv x a b i * psi' x (kk a b i)) =
      psi' x 2 * (∑ a ∈ range J, f a) ^ 2 + 2 * psi' x 7 * ((∑ a ∈ range J, f a) * ∑ a ∈ range J, g a) +
        psi' x 12 * (∑ a ∈ range J, g a) ^ 2 := by
    simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul]; ring
  have hF := new_sum h0 h1 i J
  have hG : ∑ a ∈ range J, g a ≤ al x * x ^ (3 * i) - be x * (x ^ (3 * i)) ^ 2 := by
    refine le_trans (le_of_eq ?_) (old_sum h0 h1 i)
    rw [← sum_subset (range_mono (show i + 1 ≤ J from hi)) fun a _ ha => ite_eq_left (by
      have := mem_range.not.mp ha; omega)]
    exact sum_congr rfl fun a ha => ite_eq_right (by have := mem_range.mp ha; omega)
  have F0 : 0 ≤ ∑ a ∈ range J, f a := sum_nonneg fun a _ => by
    simp only [hf]; split; exacts [mul_nonneg (pp_nonneg h0 h1 a) (hh_pos h0).le, le_rfl]
  have G0 : 0 ≤ ∑ a ∈ range J, g a := sum_nonneg fun a _ => by
    simp only [hg]; split; exacts [le_rfl, mul_nonneg (pp_nonneg h0 h1 a) (hh_pos h0).le]
  rw [e2]
  have b1 := pow_le_pow_left₀ F0 hF 2
  have b2 := mul_le_mul hF hG G0 (by positivity)
  have b3 := pow_le_pow_left₀ G0 hG 2
  have c1 := mul_le_mul_of_nonneg_left b1 p2
  have c2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * psi' x 7)
  have c3 := mul_le_mul_of_nonneg_left b3 p12
  refine (add_le_add (add_le_add c1 c2) c3).trans (le_of_eq ?_)
  ring

lemma geom_up (h0 : 0 < x) (h1 : x < 1) (J : ℕ) {s : ℕ} (hs : 0 < s) :
    (-log x) * ∑ i ∈ range J, x ^ (s * i) ≤ (x ^ s)⁻¹ / s := by
  have xs : 0 < x ^ s := by positivity
  have p : x ^ s < 1 := pow_lt_one₀ h0.le h1 hs.ne'
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have g := log_le_sub_one_of_pos (inv_pos.mpr xs)
  rw [log_inv, log_pow] at g
  have e := mul_neg_geom_sum (x ^ s) J
  simp only [← pow_mul] at e
  have q : 0 ≤ ∑ i ∈ range J, x ^ (s * i) := sum_nonneg fun _ _ => by positivity
  have a1 := mul_le_mul_of_nonneg_right g q
  have a2 : ((x ^ s)⁻¹ - 1) * ∑ i ∈ range J, x ^ (s * i) ≤ (x ^ s)⁻¹ := by
    have : ((x ^ s)⁻¹ - 1) * ∑ i ∈ range J, x ^ (s * i) =
        (x ^ s)⁻¹ * ((1 - x ^ s) * ∑ i ∈ range J, x ^ (s * i)) := by field_simp
    rw [this, e]
    exact mul_le_of_le_one_right (by positivity) (by have : 0 < x ^ (s * J) := by positivity
                                                     linarith)
  rw [le_div_iff₀ s0]; linarith

lemma geom_low (h0 : 0 < x) (h1 : x < 1) (J : ℕ) {s : ℕ} (hs : 0 < s) :
    (1 - x ^ J) / s ≤ (-log x) * ∑ i ∈ range J, x ^ (s * i) := by
  have xs : 0 < x ^ s := by positivity
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have g := log_le_sub_one_of_pos xs
  rw [log_pow] at g
  have e := mul_neg_geom_sum (x ^ s) J
  simp only [← pow_mul] at e
  have q : 0 ≤ ∑ i ∈ range J, x ^ (s * i) := sum_nonneg fun _ _ => by positivity
  have a1 := mul_le_mul_of_nonneg_right (show 1 - x ^ s ≤ s * (-log x) by linarith) q
  rw [e] at a1
  have a2 : x ^ (s * J) ≤ x ^ J := pow_le_pow_of_le_one h0.le h1.le (Nat.le_mul_of_pos_left J hs)
  rw [div_le_iff₀ s0]; linarith

/-- Bound for the total cost, with `z = x ^ J`. -/
def RR (x z : ℝ) : ℝ := 34 * (-log x) + 16 / 25 * psi' x 2 * ((x ^ 6)⁻¹ / 6) +
  8 / 5 * psi' x 7 * (al x * ((x ^ 6)⁻¹ / 6) - be x * ((1 - z) / 9)) +
  psi' x 12 * (al x ^ 2 * ((x ^ 6)⁻¹ / 6) - 2 * al x * be x * ((1 - z) / 9) +
    be x ^ 2 * ((x ^ 12)⁻¹ / 12))

theorem total_cost (h0 : 0 < x) (h1 : x < 1) (J : ℕ) :
    ∑ a ∈ range J, ∑ b ∈ range J, pp x a * pp x b * cost x J a b ≤ RR x (x ^ J) := by
  have l : 0 < -log x := by have := log_neg h0 h1; linarith
  set l' := -log x with hl
  have p2 := psi_nonneg h0 h1.le 2 (by norm_num)
  have p7 := psi_nonneg h0 h1.le 7 (by norm_num)
  have p12 := psi_nonneg h0 h1.le 12 (by norm_num)
  have a0 : 0 ≤ al x := by unfold al; positivity
  have b0 := be_nonneg h0
  have e : ∑ a ∈ range J, ∑ b ∈ range J, pp x a * pp x b * cost x J a b =
      34 * l' * (∑ a ∈ range J, pp x a) ^ 2 + l' * ∑ i ∈ range J, ∑ a ∈ range J, ∑ b ∈ range J,
        pp x a * pp x b * (vv x a b i * psi' x (kk a b i)) := by
    have e1 : ∀ a b, pp x a * pp x b * cost x J a b = 34 * l' * (pp x a * pp x b) +
        l' * ∑ i ∈ range J, pp x a * pp x b * (vv x a b i * psi' x (kk a b i)) := by
      intro a b; rw [cost, ← hl, ← mul_sum]; ring
    simp only [e1, sum_add_distrib, ← mul_sum]
    congr 1
    · rw [← sum_mul]; ring
    · congr 1
      simp only [mul_sum]
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  rw [e]
  have t : (∑ a ∈ range J, pp x a) ^ 2 ≤ 1 := by
    refine pow_le_one₀ (sum_nonneg fun a _ => pp_nonneg h0 h1.le a) ?_
    rw [pp_sum]; linarith [PP_nonneg h0 J]
  have u := sum_le_sum fun i hi => level_total h0 h1.le (mem_range.mp hi) (J := J) (i := i)
  have u2 := mul_le_mul_of_nonneg_left u l.le
  have t2 := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 34 * l')
  refine (add_le_add t2 u2).trans ?_
  have g6 := geom_up h0 h1 J (s := 6) (by norm_num)
  have g9 := geom_low h0 h1 J (s := 9) (by norm_num)
  have g12 := geom_up h0 h1 J (s := 12) (by norm_num)
  rw [← hl] at g6 g9 g12
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  set G6 := ∑ i ∈ range J, x ^ (6 * i)
  set G9 := ∑ i ∈ range J, x ^ (9 * i)
  set G12 := ∑ i ∈ range J, x ^ (12 * i)
  push_cast at g6 g9 g12
  have m1 := mul_le_mul_of_nonneg_left g6 (by positivity : 0 ≤ 16 / 25 * psi' x 2)
  have m2 := mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left g6 a0)
    (mul_le_mul_of_nonneg_left g9 b0)) (by positivity : 0 ≤ 8 / 5 * psi' x 7)
  have m3 := mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub
    (mul_le_mul_of_nonneg_left g6 (by positivity : 0 ≤ al x ^ 2))
    (mul_le_mul_of_nonneg_left g9 (by positivity : 0 ≤ 2 * al x * be x)))
    (mul_le_mul_of_nonneg_left g12 (by positivity : 0 ≤ be x ^ 2))) p12
  unfold RR
  rw [← hl]
  linarith

/-- The constant of the lower bound for collapsible 2-hypertrees. -/
def rate2 : ℝ := 8 / 75 * (4 - 2 * log 3) + 56 / 675 * (4 - 7 * log (11 / 7)) +
  (32 / 675 - 16 / 405 + 1 / 108) * (4 - 12 * log (4 / 3))

lemma RR_one : RR 1 0 = rate2 := by
  have e2 : el 2 = log 3 := by unfold el; norm_num
  have e7 : el 7 = log (11 / 7) := by unfold el; norm_num
  have e12 : el 12 = log (4 / 3) := by unfold el; norm_num
  unfold RR rate2 psi' be al
  rw [e2, e7, e12]
  norm_num; ring

lemma RR_cont : ContinuousAt (fun p : ℝ × ℝ => RR p.1 p.2) (1, 0) := by
  have f : ContinuousAt (fun p : ℝ × ℝ => p.1) (1, 0) := continuousAt_fst
  have g : ContinuousAt (fun p : ℝ × ℝ => p.2) (1, 0) := continuousAt_snd
  have l : ContinuousAt (fun p : ℝ × ℝ => log p.1) (1, 0) := f.log (by norm_num)
  have i : ∀ k : ℕ, ContinuousAt (fun p : ℝ × ℝ => (p.1 ^ k)⁻¹) (1, 0) := fun k =>
    (f.pow k).inv₀ (by norm_num)
  have i2 := i 2
  have i6 := i 6
  have i12 := i 12
  unfold RR psi' be al
  fun_prop

/-- Suitable grid parameters. -/
theorem choose_grid {ε : ℝ} (hε : 0 < ε) : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ∃ J : ℕ, 1 ≤ J ∧
    x ^ (2 * J) ≤ 1 / 5 ∧ RR x (x ^ J) + 8 * x ^ J ≤ rate2 + ε := by
  have c := RR_cont.eventually (gt_mem_nhds (b := RR 1 0) (a := RR 1 0 + ε / 2) (by linarith))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp c
  set x := 1 - min (δ / 2) (1 / 2) with hx
  have m0 : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have m1 := min_le_right (δ / 2) (1 / 2)
  have m2 := min_le_left (δ / 2) (1 / 2)
  have x0 : 0 < x := by linarith
  have x1 : x < 1 := by linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < min (min δ (ε / 16)) (1 / 5) by positivity) x1
  have j1 := (hJ.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have j2 := (hJ.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have j3 := hJ.trans_le (min_le_right _ _)
  have z0 : 0 < x ^ J := by positivity
  refine ⟨x, x0, x1, J, ?_, ?_, ?_⟩
  · by_contra h
    rw [show J = 0 by omega, pow_zero] at j3; norm_num at j3
  · rw [mul_comm, pow_mul]; nlinarith
  · have d : dist (x, x ^ J) ((1 : ℝ), (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · rw [abs_lt]; constructor <;> simp only <;> linarith
      · simpa [abs_of_pos z0] using j1
    have := hδ d
    rw [RR_one] at this
    simp only at this
    linarith

theorem rate2_lt : rate2 < 2712 / 10000 := by
  have low : ∀ {y t : ℝ}, 0 < y → exp t ≤ y → t ≤ log y := fun h1 h2 => (le_log_iff_exp_le h1).mpr h2
  have ex : ∀ (u : ℝ) (m : ℕ), 0 ≤ u → u ≤ 1 → exp (m * u) ≤
      (∑ k ∈ range 6, u ^ k / (k.factorial : ℝ) + u ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℕ) * 6)) ^ m := by
    intro u m h1 h2
    rw [exp_natCast_mul]
    have := exp_bound' h1 h2 (n := 6) (by norm_num)
    exact pow_le_pow_left₀ (exp_pos _).le (by simpa using this) m
  have l3 : (10985 / 10000 : ℝ) ≤ log 3 := by
    refine low (by norm_num) ?_
    have := ex (10985 / 80000) 8 (by norm_num) (by norm_num)
    rw [show ((8 : ℕ) : ℝ) * (10985 / 80000) = 10985 / 10000 by norm_num] at this
    refine this.trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  have l7 : (4519 / 10000 : ℝ) ≤ log (11 / 7) := by
    refine low (by norm_num) ?_
    have := ex (4519 / 40000) 4 (by norm_num) (by norm_num)
    rw [show ((4 : ℕ) : ℝ) * (4519 / 40000) = 4519 / 10000 by norm_num] at this
    refine this.trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  have l12 : (2876 / 10000 : ℝ) ≤ log (4 / 3) := by
    refine low (by norm_num) ?_
    have := ex (2876 / 40000) 4 (by norm_num) (by norm_num)
    rw [show ((4 : ℕ) : ℝ) * (2876 / 40000) = 2876 / 10000 by norm_num] at this
    refine this.trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  unfold rate2
  linarith

end Rarity.Low
