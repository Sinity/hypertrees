/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! The shape of the levels for `d = 2` on a geometric grid with ratio `x < 1`.
A vertex with label `a` has the activity `hh x a i` at grid point `i`. An edge has the
product of the activities of its ends. -/
noncomputable section
namespace Rarity.Low
open Finset Real

def hh (x : ℝ) (a i : ℕ) : ℝ := if i < a then x ^ i else x ^ (6 * i - 5 * a)
def st (a i : ℕ) : ℕ := if i < a then 1 else 6
def vv (x : ℝ) (a b i : ℕ) : ℝ := hh x a i * hh x b i
def kk (a b i : ℕ) : ℕ := st a i + st b i

variable {x : ℝ} {a b i J : ℕ}

lemma hh_succ : hh x a (i+1) = hh x a i * x ^ st a i := by
  unfold hh st
  by_cases h : i < a
  · rw [ite_eq_left h, ite_eq_left h, ← pow_add]
    split
    · rfl
    · congr 1; omega
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega), ← pow_add]
    congr 1; omega

lemma vv_succ : vv x a b (i+1) = vv x a b i * x ^ kk a b i := by
  unfold vv kk; rw [hh_succ, hh_succ, pow_add]; ring

lemma hh_pos (h0 : 0 < x) : 0 < hh x a i := by unfold hh; split <;> positivity
lemma hh_le (h0 : 0 < x) (h1 : x ≤ 1) : hh x a i ≤ 1 := by
  unfold hh; split <;> exact pow_le_one₀ h0.le h1
lemma vv_pos (h0 : 0 < x) : 0 < vv x a b i := mul_pos (hh_pos h0) (hh_pos h0)
lemma vv_le (h0 : 0 < x) (h1 : x ≤ 1) : vv x a b i ≤ 1 :=
  mul_le_one₀ (hh_le h0 h1) (hh_pos h0).le (hh_le h0 h1)
lemma vv_zero : vv x a b 0 = 1 := by
  unfold vv hh
  rcases Nat.eq_zero_or_pos a with h | h <;> rcases Nat.eq_zero_or_pos b with h2 | h2 <;> simp [h, h2]
lemma kk_cases : kk a b i = 2 ∨ kk a b i = 7 ∨ kk a b i = 12 := by
  unfold kk st; split <;> split <;> simp
lemma kk_le : kk a b i ≤ 12 := by rcases kk_cases (a := a) (b := b) (i := i) with h | h | h <;> omega
lemma kk_pos : 0 < kk a b i := by rcases kk_cases (a := a) (b := b) (i := i) with h | h | h <;> omega
lemma kk_mono : kk a b i ≤ kk a b (i+1) := by unfold kk st; split_ifs <;> omega
lemma vv_low (h0 : 0 < x) (h1 : x ≤ 1) : ∀ i, x ^ (12 * i) ≤ vv x a b i := by
  intro i
  induction i with
  | zero => rw [vv_zero]; simp
  | succ i ih =>
    rw [vv_succ, show 12 * (i+1) = 12 * i + 12 by ring, pow_add]
    exact mul_le_mul ih (pow_le_pow_of_le_one h0.le h1 kk_le) (by positivity) (vv_pos h0).le

/-- Block end divided by `n`. -/
def top (x : ℝ) (a b i : ℕ) : ℝ := x ^ 3 * (x ^ (4 * i) * vv x a b i)
/-- Mass of the block which is left at grid point `i`. -/
def mu (x : ℝ) (J a b i : ℕ) : ℝ := if i < J then vv x a b i - vv x a b (i+1) else vv x a b i
/-- Width of that block divided by `n`. -/
def wid (x : ℝ) (J a b i : ℕ) : ℝ :=
  if i < J then top x a b (i+1) - top x a b (i+2) else top x a b (i+1)

lemma mu_pos (h0 : 0 < x) (h1 : x < 1) : 0 < mu x J a b i := by
  unfold mu; split
  · rw [vv_succ]
    have := pow_lt_one₀ h0.le h1 (kk_pos (a := a) (b := b) (i := i)).ne'
    have := mul_lt_mul_of_pos_left this (vv_pos (a := a) (b := b) (i := i) h0)
    linarith
  · exact vv_pos h0

lemma wid_ge (h0 : 0 < x) (h1 : x < 1) (hi : i < J) :
    x ^ (4 * i + 19) * (vv x a b i * (1 - x ^ (kk a b i + 4))) ≤ wid x J a b i := by
  have v := vv_pos (a := a) (b := b) (i := i) h0
  rw [wid, ite_eq_left hi, top, top, vv_succ (i := i+1), vv_succ (i := i)]
  set k := kk a b i
  set k' := kk a b (i+1)
  have e : x ^ 3 * (x ^ (4 * (i+1)) * (vv x a b i * x ^ k)) -
      x ^ 3 * (x ^ (4 * (i+2)) * (vv x a b i * x ^ k * x ^ k')) =
      x ^ (4 * i + 7) * (vv x a b i * (x ^ k * (1 - x ^ (k' + 4)))) := by ring
  rw [e, show 4 * i + 19 = (4 * i + 7) + 12 by ring, pow_add x (4 * i + 7) 12, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ v.le
  have a1 : x ^ 12 ≤ x ^ k := pow_le_pow_of_le_one h0.le h1.le kk_le
  have a2 : x ^ (k' + 4) ≤ x ^ (k + 4) := pow_le_pow_of_le_one h0.le h1.le (by have := kk_mono (a := a) (b := b) (i := i); omega)
  have a3 : x ^ (k + 4) ≤ 1 := pow_le_one₀ h0.le h1.le
  exact mul_le_mul a1 (by linarith) (by linarith) (by positivity)

lemma wid_pos (h0 : 0 < x) (h1 : x < 1) : 0 < wid x J a b i := by
  by_cases hi : i < J
  · refine lt_of_lt_of_le ?_ (wid_ge h0 h1 hi)
    have : x ^ (kk a b i + 4) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    have v := vv_pos (a := a) (b := b) (i := i) h0
    have : 0 < 1 - x ^ (kk a b i + 4) := by linarith
    positivity
  · rw [wid, ite_eq_right hi, top]
    have v := vv_pos (a := a) (b := b) (i := i+1) h0
    positivity

lemma geo (h0 : 0 < x) (h1 : x < 1) (k : ℕ) :
    x ^ (k + 3) * ((k + 4) * (1 - x ^ k)) ≤ k * (1 - x ^ (k + 4)) := by
  have p : 0 < 1 - x := by linarith
  have a1 : 1 - x ^ k ≤ (1 - x) * k := by
    rw [← mul_neg_geom_sum]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    calc _ ≤ ∑ _i ∈ range k, (1 : ℝ) := sum_le_sum fun i _ => pow_le_one₀ h0.le h1.le
      _ = k := by simp
  have a2 : (1 - x) * ((k + 4) * x ^ (k + 3)) ≤ 1 - x ^ (k + 4) := by
    rw [← mul_neg_geom_sum]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    calc ((k : ℝ) + 4) * x ^ (k + 3) = ∑ _i ∈ range (k + 4), x ^ (k + 3) := by simp
      _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_of_le_one h0.le h1.le (by have := mem_range.mp hi; omega)
  calc x ^ (k + 3) * ((k + 4) * (1 - x ^ k)) ≤ x ^ (k + 3) * ((k + 4) * ((1 - x) * k)) := by gcongr
    _ = k * ((1 - x) * ((k + 4) * x ^ (k + 3))) := by ring
    _ ≤ _ := by gcongr

/-- `L k = log (1 + 4 / k)`. -/
def el (k : ℕ) : ℝ := log (((k : ℝ) + 4) / k)

lemma ratio_low (h0 : 0 < x) (h1 : x < 1) (hi : i < J) :
    log (mu x J a b i / wid x J a b i) ≤ (4 * i + 34) * (-log x) - el (kk a b i) := by
  have v := vv_pos (a := a) (b := b) (i := i) h0
  have w := wid_pos (J := J) (a := a) (b := b) (i := i) h0 h1
  have m := mu_pos (J := J) (a := a) (b := b) (i := i) h0 h1
  have kp : (0 : ℝ) < kk a b i := by exact_mod_cast kk_pos
  have key : mu x J a b i * (x ^ (4 * i + 34) * ((kk a b i + 4) / kk a b i)) ≤ wid x J a b i := by
    refine le_trans ?_ (wid_ge h0 h1 hi)
    rw [mu, ite_eq_left hi, vv_succ]
    set k := kk a b i with hk
    have g := geo h0 h1 k
    have a1 : x ^ 15 * ((k + 4) * (1 - x ^ k)) ≤ x ^ (k + 3) * ((k + 4) * (1 - x ^ k)) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1.le (by have := kk_le (a := a) (b := b) (i := i); omega)) ?_
      have : x ^ k ≤ 1 := pow_le_one₀ h0.le h1.le
      have : 0 ≤ 1 - x ^ k := by linarith
      positivity
    have a2 := a1.trans g
    have e1 : (vv x a b i - vv x a b i * x ^ k) * (x ^ (4 * i + 34) * ((k + 4) / k)) =
        x ^ (4 * i + 19) * vv x a b i / k * (x ^ 15 * ((k + 4) * (1 - x ^ k))) := by
      rw [show 4 * i + 34 = (4 * i + 19) + 15 by ring, pow_add]; field_simp
    have e2 : x ^ (4 * i + 19) * (vv x a b i * (1 - x ^ (k + 4))) =
        x ^ (4 * i + 19) * vv x a b i / k * (k * (1 - x ^ (k + 4))) := by field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left a2 (by positivity)
  have h2 := log_le_log (by positivity) key
  rw [log_mul m.ne' (by positivity), log_mul (by positivity) (by positivity), log_pow] at h2
  rw [log_div m.ne' w.ne', el]
  push_cast at h2
  linarith

lemma ratio_last (h0 : 0 < x) (h1 : x < 1) :
    log (mu x J a b J / wid x J a b J) ≤ (4 * J + 34) * (-log x) := by
  have v := vv_pos (a := a) (b := b) (i := J) h0
  have w := wid_pos (J := J) (a := a) (b := b) (i := J) h0 h1
  have m := mu_pos (J := J) (a := a) (b := b) (i := J) h0 h1
  have key : mu x J a b J * x ^ (4 * J + 34) ≤ wid x J a b J := by
    rw [mu, ite_eq_right (lt_irrefl _), wid, ite_eq_right (lt_irrefl _), top, vv_succ]
    have : x ^ (4 * J + 34) ≤ x ^ 3 * (x ^ (4 * (J+1)) * x ^ kk a b J) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one h0.le h1.le (by have := kk_le (a := a) (b := b) (i := J); omega)
    calc _ ≤ vv x a b J * (x ^ 3 * (x ^ (4 * (J+1)) * x ^ kk a b J)) :=
          mul_le_mul_of_nonneg_left this v.le
      _ = _ := by ring
  have h2 := log_le_log (by positivity) key
  rw [log_mul m.ne' (by positivity), log_pow] at h2
  rw [log_div m.ne' w.ne']
  push_cast at h2
  linarith

def psi' (x : ℝ) (k : ℕ) : ℝ := 4 - x ^ 12 * (k * el k)

lemma el_nonneg (k : ℕ) (hk : 0 < k) : 0 ≤ el k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  exact log_nonneg (by rw [le_div_iff₀ this]; linarith)

lemma k_el (k : ℕ) (hk : 0 < k) : k * el k ≤ 4 := by
  have p : (0 : ℝ) < k := by exact_mod_cast hk
  have := log_le_sub_one_of_pos (x := ((k : ℝ) + 4) / k) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left this p.le
  rw [el]
  refine h2.trans (le_of_eq ?_)
  field_simp; ring

lemma psi_nonneg (h0 : 0 < x) (h1 : x ≤ 1) (k : ℕ) (hk : 0 < k) : 0 ≤ psi' x k := by
  have a1 := k_el k hk
  have a2 : 0 ≤ k * el k := mul_nonneg (Nat.cast_nonneg _) (el_nonneg k hk)
  have a3 : x ^ 12 ≤ 1 := pow_le_one₀ h0.le h1
  have := mul_le_of_le_one_left a2 a3
  unfold psi'; linarith

/-- Upper bound for the entropy cost of an edge with labels `a`, `b`. -/
def cost (x : ℝ) (J a b : ℕ) : ℝ :=
  34 * (-log x) + (-log x) * ∑ i ∈ range J, vv x a b i * psi' x (kk a b i)

lemma cost_nonneg (h0 : 0 < x) (h1 : x ≤ 1) : 0 ≤ cost x J a b := by
  have l : 0 ≤ -log x := by have := log_nonpos h0.le h1; linarith
  exact add_nonneg (by positivity) (mul_nonneg l (sum_nonneg fun i _ =>
    mul_nonneg (vv_pos h0).le (psi_nonneg h0 h1 _ kk_pos)))

theorem mu_sum : ∑ i ∈ range (J+1), mu x J a b i = 1 := by
  rw [sum_range_succ, sum_congr rfl fun i hi => show mu x J a b i = vv x a b i - vv x a b (i+1) by
    rw [mu, ite_eq_left (mem_range.mp hi)], sum_range_sub' (vv x a b) J, mu, ite_eq_right (lt_irrefl _),
    vv_zero]
  ring

theorem cost_bound (h0 : 0 < x) (h1 : x < 1) :
    ∑ i ∈ range (J+1), mu x J a b i * log (mu x J a b i / wid x J a b i) ≤ cost x J a b := by
  have l : 0 < -log x := by have := log_neg h0 h1; linarith
  set l' := -log x with hl
  have step : ∀ i ∈ range J, mu x J a b i * log (mu x J a b i / wid x J a b i) ≤
      l' * (4 * (i * (vv x a b i - vv x a b (i+1)))) + 34 * l' * mu x J a b i -
        l' * (vv x a b i * (x ^ 12 * (kk a b i * el (kk a b i)))) := by
    intro i hi
    have hi := mem_range.mp hi
    have m := mu_pos (J := J) (a := a) (b := b) (i := i) h0 h1
    have v := vv_pos (a := a) (b := b) (i := i) h0
    have e := el_nonneg (kk a b i) kk_pos
    refine (mul_le_mul_of_nonneg_left (ratio_low h0 h1 hi) m.le).trans ?_
    have me : mu x J a b i = vv x a b i - vv x a b (i+1) := by rw [mu, ite_eq_left hi]
    have low : l' * (vv x a b i * (x ^ 12 * kk a b i)) ≤ mu x J a b i := by
      rw [me, vv_succ]
      set k := kk a b i
      have xk : 0 < x ^ k := by positivity
      have g := log_le_sub_one_of_pos (inv_pos.mpr xk)
      rw [log_inv, log_pow] at g
      have g2 := mul_le_mul_of_nonneg_left g xk.le
      rw [mul_sub, mul_inv_cancel₀ xk.ne'] at g2
      have a1 : x ^ 12 ≤ x ^ k := pow_le_pow_of_le_one h0.le h1.le kk_le
      have a2 : x ^ 12 * (k * l') ≤ x ^ k * (k * l') := mul_le_mul_of_nonneg_right a1 (by positivity)
      have a3 : x ^ 12 * (k * l') ≤ 1 - x ^ k := by
        refine a2.trans (le_trans (le_of_eq ?_) (g2.trans (le_of_eq (by ring))))
        rw [hl]; ring
      calc _ = vv x a b i * (x ^ 12 * (k * l')) := by ring
        _ ≤ vv x a b i * (1 - x ^ k) := mul_le_mul_of_nonneg_left a3 v.le
        _ = _ := by ring
    have low2 := mul_le_mul_of_nonneg_right low e
    rw [← me]
    nlinarith [low2]
  have last : mu x J a b J * log (mu x J a b J / wid x J a b J) ≤
      l' * (4 * (J * vv x a b J)) + 34 * l' * mu x J a b J := by
    refine (mul_le_mul_of_nonneg_left (ratio_last h0 h1) (mu_pos h0 h1).le).trans (le_of_eq ?_)
    rw [show mu x J a b J = vv x a b J by rw [mu, ite_eq_right (lt_irrefl _)]]; ring
  have abel : ∀ J : ℕ, ∑ i ∈ range J, (i : ℝ) * (vv x a b i - vv x a b (i+1)) + J * vv x a b J ≤
      ∑ i ∈ range J, vv x a b i := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ, sum_range_succ]; push_cast
      have h2 : vv x a b (J+1) ≤ vv x a b J := by
        rw [vv_succ]; exact mul_le_of_le_one_right (vv_pos h0).le (pow_le_one₀ h0.le h1.le)
      linarith
  have ms := mu_sum (x := x) (J := J) (a := a) (b := b)
  rw [sum_range_succ] at ms ⊢
  refine (add_le_add (sum_le_sum step) last).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (abel J) (by positivity : 0 ≤ 4 * l')
  have e : cost x J a b = 34 * l' + (4 * l' * ∑ i ∈ range J, vv x a b i -
      l' * ∑ i ∈ range J, vv x a b i * (x ^ 12 * (kk a b i * el (kk a b i)))) := by
    rw [cost, ← hl]
    simp only [psi', mul_sub, sum_sub_distrib]
    rw [← sum_mul]; ring
  rw [e]
  have h4 : 34 * l' * ∑ i ∈ range J, mu x J a b i + 34 * l' * mu x J a b J = 34 * l' := by
    rw [← mul_add, ms, mul_one]
  linarith

end Rarity.Low
