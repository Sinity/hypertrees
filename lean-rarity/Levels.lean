/- SPDX-License-Identifier: Apache-2.0 -/
import Cell
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! All cells and all levels together: the total exponent is at most
`V (4 log 2 - 3)` up to small errors, where `V` is the number of edges. -/
noncomputable section
namespace Rarity.Two
open Finset

/-- Antiderivative of `2 s log (s / (1 + s))`. -/
def Phi (s : ℝ) : ℝ := s * (s * Real.log s) - s ^ 2 * Real.log (1 + s) - s + Real.log (1 + s)

lemma Phi_deriv {s : ℝ} (h : 0 < s) :
    HasDerivAt Phi (2 * s * (Real.log s - Real.log (1 + s))) s := by
  have a1 : HasDerivAt (fun y : ℝ => 1 + y) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  have hne : 1 + s ≠ 0 := by linarith
  have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have := ((((hasDerivAt_id s).mul ((hasDerivAt_id s).mul (Real.hasDerivAt_log h.ne'))).sub
    (sq.mul (a1.log hne))).sub (hasDerivAt_id s)).add (a1.log hne)
  refine this.congr_deriv ?_
  simp only [id, Pi.mul_apply]
  field_simp; ring

lemma Phi_cont : ContinuousOn Phi (Set.Ici 0) := by
  have h : ContinuousOn (fun s : ℝ => Real.log (1 + s)) (Set.Ici 0) :=
    ContinuousOn.log (by fun_prop) fun s hs => by
      have : (0:ℝ) ≤ s := hs
      linarith
  have h2 : Continuous fun s : ℝ => s * Real.log s := Real.continuous_mul_log
  unfold Phi
  exact (((continuousOn_id.mul h2.continuousOn).sub ((continuousOn_id.pow 2).mul h)).sub
    continuousOn_id).add h

lemma Phi_mono {t t' c δ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ t')
    (h : ∀ s, t < s → s < t' → 0 ≤ 2 * s * (Real.log s - Real.log (1 + s) - c) + δ) :
    (t' ^ 2 - t ^ 2) * c ≤ Phi t' - Phi t + δ * (t' - t) := by
  have m : MonotoneOn (fun s => Phi s - s ^ 2 * c + δ * s) (Set.Icc t t') := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · have := Phi_cont.mono (fun s hs => h0.trans hs.1 : Set.Icc t t' ⊆ Set.Ici 0)
      exact (this.sub (by fun_prop)).add (by fun_prop)
    all_goals
      intro s hs
      rw [interior_Icc] at hs
      have sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have d := ((Phi_deriv (h0.trans_lt hs.1)).sub (sq.mul_const c)).add
        ((hasDerivAt_id s).const_mul δ)
    · exact d.differentiableAt.differentiableWithinAt
    · have e : deriv (fun s => Phi s - s ^ 2 * c + δ * s) s =
          2 * s * (Real.log s - Real.log (1 + s)) - 2 * s * c + δ * 1 := d.deriv
      rw [e]
      linarith [h s hs.1 hs.2]
  have := m (Set.left_mem_Icc.mpr h1) (Set.right_mem_Icc.mpr h1) h1
  simp only at this
  linarith

lemma Phi_one : Phi 1 = -1 := by unfold Phi; norm_num; ring

lemma Phi_end {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Phi t ≤ -1 + 2 * (1 - t ^ 2) := by
  have := Phi_mono (c := 0) (δ := 2) h0 h1 fun s hs _ => by
    have s0 := h0.trans_lt hs
    have h := Real.log_le_sub_one_of_pos (x := (1 + s) / s) (by positivity)
    rw [Real.log_div (by linarith) s0.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * s)
    have e : 2 * s * ((1 + s) / s - 1) = 2 := by field_simp; ring
    linarith
  rw [Phi_one] at this
  nlinarith

lemma Phi_level {t t' ρ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ t') (hρ : 0 < ρ) :
    (t' ^ 2 - t ^ 2) * Real.log (max t' ρ / (1 + max t' ρ)) ≤
      Phi t' - Phi t + 2 * (ρ + (t' - t)) * (t' - t) := by
  set S := max t' ρ with hS
  have S0 : 0 < S := lt_max_of_lt_right hρ
  refine Phi_mono h0 h1 fun s hs hs' => ?_
  have s0 := h0.trans_lt hs
  have sS : s ≤ S := hs'.le.trans (le_max_left _ _)
  have bd : S ≤ s + (ρ + (t' - t)) := max_le (by linarith) (by linarith)
  have h := Real.log_le_sub_one_of_pos (x := S / s) (by positivity)
  rw [Real.log_div S0.ne' s0.ne'] at h
  have h3 := Real.log_le_log (by linarith : 0 < 1 + s) (by linarith : 1 + s ≤ 1 + S)
  rw [Real.log_div S0.ne' (by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * s)
  have e : 2 * s * (S / s - 1) = 2 * (S - s) := by field_simp
  have h4 := mul_nonneg (by linarith : 0 ≤ 2 * s) (sub_nonneg.mpr h3)
  linarith

/-- Summation by levels. -/
lemma levels {I : Type} (T : Finset I) (a : I → ℝ) (j : I → ℕ) (g : ℕ → ℝ) (K : ℕ)
    (h : ∀ i ∈ T, 1 ≤ j i ∧ j i ≤ K) :
    ∑ i ∈ T, a i * g (j i) = ∑ k ∈ range K, g (k + 1) *
      (∑ i ∈ T, (if j i ≤ k + 1 then a i else 0) - ∑ i ∈ T, (if j i ≤ k then a i else 0)) := by
  have e : ∀ k, g (k + 1) * (∑ i ∈ T, (if j i ≤ k + 1 then a i else 0) -
      ∑ i ∈ T, (if j i ≤ k then a i else 0)) =
      ∑ i ∈ T, if j i = k + 1 then a i * g (j i) else 0 := by
    intro k
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h1 : j i = k + 1
    · rw [ite_eq_left h1.le, ite_eq_right (by omega), ite_eq_left h1, h1]; ring
    · rw [ite_eq_right h1]
      by_cases h2 : j i ≤ k
      · rw [ite_eq_left h2, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right h2, ite_eq_right (by omega)]; ring
  rw [sum_congr rfl fun k _ => e k, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := h i hi
  rw [sum_eq_single (j i - 1)]
  · rw [ite_eq_left (by omega)]
  · intro k _ hk; exact ite_eq_right (by omega)
  · intro hk; exact absurd (mem_range.mpr (by omega)) hk

/-- Differences of a sequence cut off after `K`. -/
def mu (lam : ℕ → ℝ) (K k : ℕ) : ℝ := lam k - if k < K then lam (k + 1) else 0

lemma abel (lam T : ℕ → ℝ) (h0 : T 0 = 0) (K : ℕ) :
    ∑ k ∈ range K, mu lam K (k + 1) * T (k + 1) =
      ∑ k ∈ range K, lam (k + 1) * (T (k + 1) - T k) := by
  cases K with
  | zero => simp
  | succ J =>
    have h : ∀ J, ∑ k ∈ range J, (lam (k + 1) - lam (k + 2)) * T (k + 1) + lam (J + 1) * T (J + 1) =
        ∑ k ∈ range (J + 1), lam (k + 1) * (T (k + 1) - T k) := by
      intro J
      induction J with
      | zero => simp [h0]
      | succ J ih => rw [sum_range_succ _ (J + 1), ← ih, sum_range_succ _ J]; ring
    rw [← h J, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [mu, ite_eq_left (by have := mem_range.mp hk; omega)]
    · rw [mu, ite_eq_right (lt_irrefl _), sub_zero]

section Data
variable {κ : Type} [Fintype κ]

/-- First level which contains the `r`th entry of the cell `q`. -/
def idx (m : ℕ → κ → ℕ) (q : κ) (r : ℕ) : ℕ := sInf {k | r ≤ m k q}

omit [Fintype κ] in
lemma idx_iff {m : ℕ → κ → ℕ} (mono : ∀ k q, m k q ≤ m (k + 1) q) {K : ℕ} {q : κ} {r : ℕ}
    (h : r ≤ m K q) (k : ℕ) : idx m q r ≤ k ↔ r ≤ m k q := by
  have ne : {k | r ≤ m k q}.Nonempty := ⟨K, h⟩
  constructor
  · intro hk
    exact (Nat.sInf_mem ne : r ≤ m (idx m q r) q).trans (monotone_nat_of_le_succ (fun k => mono k q) hk)
  · intro hk; exact Nat.sInf_le hk

omit [Fintype κ] in
lemma idx_range {m : ℕ → κ → ℕ} (mono : ∀ k q, m k q ≤ m (k + 1) q) (m0 : ∀ q, m 0 q = 0)
    {K : ℕ} {q : κ} {r : ℕ} (h1 : 1 ≤ r) (h : r ≤ m K q) : 1 ≤ idx m q r ∧ idx m q r ≤ K := by
  refine ⟨?_, (idx_iff mono h K).mpr h⟩
  by_contra hh
  have := (idx_iff mono h 0).mp (by omega)
  rw [m0] at this; omega

variable (N : κ → ℝ) (m : ℕ → κ → ℕ) (ρ : ℝ)

/-- Energy of a level, and its normalized square root. -/
def ener (k : ℕ) : ℝ := ∑ q, (m k q : ℝ) ^ 2 / N q
def tee (k : ℕ) : ℝ := √(ener N m k / ∑ q, N q)
def ess (k : ℕ) : ℝ := max (tee N m k) ρ
def lam (k : ℕ) : ℝ := 2 / ((1 + ess N m ρ k) * ess N m ρ k)
/-- Exponent of the `r`th entry of a cell. -/
def expn (q : κ) (r : ℕ) : ℝ := wei (N q) (fun i => ess N m ρ (idx m q i)) r

/-- Everything that does not depend on the code. -/
def budget (K : ℕ) : ℝ :=
  ∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * ((∑ q, N q) / 3 * tee N m (k + 1) ^ 3) +
  ∑ q, ∑ r ∈ range (m K q), (expn N m ρ q (r + 1) * (Real.log (ess N m ρ (idx m q (r + 1))) +
    Real.log ((2 * ((r + 1 : ℕ) : ℝ) - 1) / (2 * N q))) - expn N m ρ q (r + 1)) +
  ∑ q, ∑ j ∈ range (m K q),
    -Real.log (1 - (∑ r ∈ range (j + 1), expn N m ρ q (r + 1)) / (j + 1 : ℕ))

variable {N m ρ} {K : ℕ}

lemma ess_ge (k : ℕ) : ρ ≤ ess N m ρ k := le_max_right _ _

lemma level_sum (mono : ∀ k q, m k q ≤ m (k + 1) q) (m0 : ∀ q, m 0 q = 0) (g : ℕ → ℝ) :
    ∑ q, ∑ r ∈ range (m K q), (2 * ((r + 1 : ℕ) : ℝ) - 1) / N q * g (idx m q (r + 1)) =
      ∑ k ∈ range K, g (k + 1) * (ener N m (k + 1) - ener N m k) := by
  have part : ∀ k ≤ K, ∑ i ∈ (univ : Finset κ).sigma (fun q => range (m K q)),
      (if idx m i.1 (i.2 + 1) ≤ k then (2 * ((i.2 + 1 : ℕ) : ℝ) - 1) / N i.1 else 0) = ener N m k := by
    intro k hk
    rw [sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    simp only
    have hm : m k q ≤ m K q := monotone_nat_of_le_succ (fun k => mono k q) hk
    rw [← odd_sum, sum_div, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    rw [mem_filter, mem_range, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact (idx_iff mono h1 k).mp h2
    · intro h; exact ⟨by omega, (idx_iff mono (by omega : r + 1 ≤ m K q) k).mpr h⟩
  rw [← sum_sigma (univ : Finset κ) (fun q => range (m K q))
    (fun i => (2 * ((i.2 + 1 : ℕ) : ℝ) - 1) / N i.1 * g (idx m i.1 (i.2 + 1))),
    levels _ (fun i : (_ : κ) × ℕ => (2 * ((i.2 + 1 : ℕ) : ℝ) - 1) / N i.1)
      (fun i => idx m i.1 (i.2 + 1)) g K fun i hi => idx_range mono m0 (Nat.succ_pos _)
        (mem_range.mp (mem_sigma.mp hi).2)]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  rw [part (k + 1) (by omega), part k (by omega)]

lemma ener_mono (N0 : ∀ q, 0 ≤ N q) (mono : ∀ k q, m k q ≤ m (k + 1) q) (k : ℕ) :
    ener N m k ≤ ener N m (k + 1) := by
  refine sum_le_sum fun q _ => div_le_div_of_nonneg_right ?_ (N0 q)
  have := mono k q
  gcongr

theorem budget_bound (N0 : ∀ q, 0 ≤ N q) (V0 : 0 < ∑ q, N q) (hρ : 0 < ρ)
    (mono : ∀ k q, m k q ≤ m (k + 1) q) (m0 : ∀ q, m 0 q = 0) (mN : ∀ k q, (m k q : ℝ) ≤ N q)
    {η : ℝ} (inc : ∀ k < K, ener N m (k + 1) - ener N m k ≤ η ^ 2 * ∑ q, N q) (hη : 0 ≤ η) :
    budget N m ρ K ≤ (∑ q, N q) * (4 * Real.log 2 - 3 + 2 * (ρ + η) + 2 * (1 - tee N m K ^ 2)) +
      Fintype.card κ * (2 + Real.log ((1 + ρ) / ρ) + 2 * Real.log 2) := by
  set V := ∑ q, N q with hV
  have e0 : ∀ k, 0 ≤ ener N m k := fun k => sum_nonneg fun q _ => div_nonneg (sq_nonneg _) (N0 q)
  have t2 : ∀ k, V * tee N m k ^ 2 = ener N m k := fun k => by
    rw [tee, Real.sq_sqrt (div_nonneg (e0 k) V0.le)]; field_simp
  have t0 : ∀ k, 0 ≤ tee N m k := fun k => Real.sqrt_nonneg _
  have tm : ∀ k, tee N m k ≤ tee N m (k + 1) := fun k =>
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ener_mono N0 mono k) V0.le)
  have tz : tee N m 0 = 0 := by simp [tee, ener, m0]
  have t1 : ∀ k, tee N m k ≤ 1 := by
    intro k
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one V0]
    refine sum_le_sum fun q _ => ?_
    have h1 := mN k q
    rcases (N0 q).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_le_iff₀ h, sq]; exact mul_le_mul h1 h1 (Nat.cast_nonneg _) h.le
  have s0 : ∀ k, 0 < ess N m ρ k := fun k => hρ.trans_le (ess_ge k)
  -- the cost of the prefixes
  have cost : ∑ k ∈ range K, mu (lam N m ρ) K (k + 1) * (V / 3 * tee N m (k + 1) ^ 3) ≤
      ∑ q, ∑ r ∈ range (m K q), expn N m ρ q (r + 1) := by
    rw [abel (lam N m ρ) (fun k => V / 3 * tee N m k ^ 3) (by simp [tz])]
    have e : ∑ q, ∑ r ∈ range (m K q), expn N m ρ q (r + 1) =
        ∑ q, ∑ r ∈ range (m K q), (2 * ((r + 1 : ℕ) : ℝ) - 1) / N q *
          (fun k => 1 / (1 + ess N m ρ k)) (idx m q (r + 1)) :=
      sum_congr rfl fun q _ => sum_congr rfl fun r _ => by unfold expn wei; ring
    rw [e]
    refine le_trans ?_ (level_sum (K := K) mono m0 (fun k => 1 / (1 + ess N m ρ k))).ge
    refine sum_le_sum fun k _ => ?_
    rw [← t2, ← t2]
    set a := tee N m k
    set b := tee N m (k + 1)
    have ab : a ≤ b := tm k
    have a0 : 0 ≤ a := t0 k
    have bS : b ≤ ess N m ρ (k + 1) := le_max_left _ _
    set s := ess N m ρ (k + 1)
    have sp : 0 < s := s0 _
    have cub : 2 * (b ^ 3 - a ^ 3) ≤ 3 * s * (b ^ 2 - a ^ 2) := by
      have h1 : 2 * (b ^ 3 - a ^ 3) ≤ 3 * b * (b ^ 2 - a ^ 2) := by
        have : 3 * b * (b ^ 2 - a ^ 2) - 2 * (b ^ 3 - a ^ 3) = (b - a) ^ 2 * (b + 2 * a) := by ring
        have h2 : 0 ≤ (b - a) ^ 2 * (b + 2 * a) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have h3 : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right bS h3
      linarith
    have e1 : lam N m ρ (k + 1) * (V / 3 * b ^ 3 - V / 3 * a ^ 3) =
        V / (3 * (1 + s) * s) * (2 * (b ^ 3 - a ^ 3)) := by
      change 2 / ((1 + s) * s) * _ = _
      field_simp
    have e2 : 1 / (1 + s) * (V * b ^ 2 - V * a ^ 2) =
        V / (3 * (1 + s) * s) * (3 * s * (b ^ 2 - a ^ 2)) := by field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left cub (by positivity)
  -- the cells
  have cells : ∑ q, ∑ j ∈ range (m K q),
      -Real.log (1 - (∑ r ∈ range (j + 1), expn N m ρ q (r + 1)) / (j + 1 : ℕ)) ≤
      ∑ q, ((∑ r ∈ range (m K q), (2 * ((r + 1 : ℕ) : ℝ) - 1) / N q *
          (fun k => Real.log (ess N m ρ k / (1 + ess N m ρ k))) (idx m q (r + 1))) -
        (∑ r ∈ range (m K q), expn N m ρ q (r + 1) * (Real.log (ess N m ρ (idx m q (r + 1))) +
          Real.log ((2 * ((r + 1 : ℕ) : ℝ) - 1) / (2 * N q)))) +
        (N q * (4 * Real.log 2 - 2) + (2 + Real.log ((1 + ρ) / ρ) + 2 * Real.log 2))) := by
    refine sum_le_sum fun q _ => ?_
    rcases (N0 q).eq_or_lt with h | h
    · have : m K q = 0 := by
        have := mN K q; rw [← h] at this
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      rw [this, ← h]
      have l1 : 0 ≤ Real.log ((1 + ρ) / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
      have l2 := Real.log_two_gt_d9
      simp; linarith
    · have c := cell_bound h hρ (S := fun i => ess N m ρ (idx m q i)) (fun i => ess_ge _) (mN K q)
      have l := log_sum h (mN K q)
      refine c.trans ?_
      have : ∑ i ∈ range (m K q), value (N q) (fun i => ess N m ρ (idx m q i)) (i + 1) =
          (∑ r ∈ range (m K q), (2 * ((r + 1 : ℕ) : ℝ) - 1) / N q *
          (fun k => Real.log (ess N m ρ k / (1 + ess N m ρ k))) (idx m q (r + 1))) -
        (∑ r ∈ range (m K q), expn N m ρ q (r + 1) * (Real.log (ess N m ρ (idx m q (r + 1))) +
          Real.log ((2 * ((r + 1 : ℕ) : ℝ) - 1) / (2 * N q)))) +
        ∑ i ∈ range (m K q), 2 * Real.log (1 + ((i + 1 : ℕ) : ℝ) / N q) := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => rfl
      rw [this]; linarith
  have main : ∑ q, ∑ r ∈ range (m K q), (2 * ((r + 1 : ℕ) : ℝ) - 1) / N q *
      (fun k => Real.log (ess N m ρ k / (1 + ess N m ρ k))) (idx m q (r + 1)) ≤
      V * (-1 + 2 * (1 - tee N m K ^ 2) + 2 * (ρ + η)) := by
    refine (level_sum (K := K) mono m0
      (fun k => Real.log (ess N m ρ k / (1 + ess N m ρ k)))).le.trans ?_
    have st : ∀ k ∈ range K, Real.log (ess N m ρ (k + 1) / (1 + ess N m ρ (k + 1))) *
        (ener N m (k + 1) - ener N m k) ≤
        V * (Phi (tee N m (k + 1)) + 2 * (ρ + η) * tee N m (k + 1)) -
          V * (Phi (tee N m k) + 2 * (ρ + η) * tee N m k) := by
      intro k hk
      have h1 := Phi_level (t0 k) (tm k) hρ
      have h2 : tee N m (k + 1) - tee N m k ≤ η := by
        refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hη)
        have h3 := inc k (mem_range.mp hk)
        rw [← t2, ← t2, ← mul_sub, mul_comm (η ^ 2)] at h3
        have h4 := le_of_mul_le_mul_left h3 V0
        have := t0 k; have := tm k
        nlinarith
      have h5 : 2 * (ρ + (tee N m (k + 1) - tee N m k)) * (tee N m (k + 1) - tee N m k) ≤
          2 * (ρ + η) * (tee N m (k + 1) - tee N m k) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (tm k))
      have h6 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h5)) V0.le
      rw [← t2, ← t2]
      unfold ess
      linarith
    refine (sum_le_sum st).trans ?_
    rw [sum_range_sub (fun k => V * (Phi (tee N m k) + 2 * (ρ + η) * tee N m k)), tz]
    have p0 : Phi 0 = 0 := by simp [Phi]
    rw [p0, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ V0.le
    have h1 := Phi_end (t0 K) (t1 K)
    have h2 := mul_le_mul_of_nonneg_left (t1 K) (by positivity : 0 ≤ 2 * (ρ + η))
    linarith
  unfold budget
  simp only [sum_add_distrib, sum_sub_distrib] at cells ⊢
  rw [← sum_mul, ← hV] at cells
  simp only [sum_const, card_univ, nsmul_eq_mul] at cells
  linarith

end Data
end Rarity.Two
