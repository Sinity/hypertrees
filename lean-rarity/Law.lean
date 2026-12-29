/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-! A law on `Fin b` which is uniform on consecutive blocks with prescribed masses. -/
noncomputable section
namespace Rarity.Low
open Finset Real

/-- Uniform on the blocks `[T r, T (r+1))` with mass `q r`. -/
def dens (T : ℕ → ℕ) (q : ℕ → ℝ) (N x : ℕ) : ℝ :=
  ∑ r ∈ range N, if T r ≤ x ∧ x < T (r+1) then q r / (T (r+1) - T r : ℕ) else 0

variable {T : ℕ → ℕ} {q : ℕ → ℝ} {N : ℕ}

lemma T_mono (h : ∀ r < N, T r < T (r+1)) : ∀ s ≤ N, ∀ r ≤ s, T r ≤ T s := by
  intro s
  induction s with
  | zero => intro _ r hr; rw [Nat.le_zero.mp hr]
  | succ s ih =>
    intro hs r hr
    rcases Nat.lt_or_eq_of_le hr with h1 | h1
    · exact (ih (by omega) r (by omega)).trans (h s (by omega)).le
    · rw [h1]

lemma dens_block (h : ∀ r < N, T r < T (r+1)) {r x : ℕ} (hr : r < N) (h1 : T r ≤ x)
    (h2 : x < T (r+1)) : dens T q N x = q r / (T (r+1) - T r : ℕ) := by
  rw [dens, sum_eq_single r, if_pos ⟨h1, h2⟩]
  · intro s hs hne
    have hs := mem_range.mp hs
    refine if_neg fun hh => ?_
    rcases Nat.lt_or_gt_of_ne hne with h3 | h3
    · have := T_mono h r hr.le (s+1) h3; omega
    · have := T_mono h s hs.le (r+1) h3; omega
  · intro hh; exact absurd (mem_range.mpr hr) hh

lemma dens_out (h : ∀ r < N, T r < T (r+1)) {x : ℕ} (hx : T N ≤ x) : dens T q N x = 0 := by
  refine sum_eq_zero fun r hr => if_neg fun hh => ?_
  have := T_mono h N le_rfl (r+1) (mem_range.mp hr); omega

lemma dens_sum (h : ∀ r < N, T r < T (r+1)) (T0 : T 0 = 0) (f : ℝ → ℝ) :
    ∀ s ≤ N, ∑ x ∈ range (T s), f (dens T q N x) =
      ∑ r ∈ range s, ((T (r+1) - T r : ℕ) : ℝ) * f (q r / (T (r+1) - T r : ℕ)) := by
  intro s
  induction s with
  | zero => intro _; simp [T0]
  | succ s ih =>
    intro hs
    rw [sum_range_succ, ← ih (by omega), ← sum_range_add_sum_Ico _ (h s (by omega)).le]
    congr 1
    rw [sum_congr rfl fun x hx => by
      rw [dens_block h (show s < N by omega) (mem_Ico.mp hx).1 (mem_Ico.mp hx).2], sum_const,
      Nat.card_Ico, nsmul_eq_mul]

theorem law {b : ℕ} (h : ∀ r < N, T r < T (r+1)) (T0 : T 0 = 0) (hb : T N ≤ b)
    (q0 : ∀ r, 0 ≤ q r) (q1 : ∑ r ∈ range N, q r = 1) : ∃ P : Fin b → ℝ, (∀ x, 0 ≤ P x) ∧
      ∑ x, P x = 1 ∧ (∀ r ≤ N, ∑ x : Fin b, (if x.val < T r then P x else 0) =
        ∑ i ∈ range r, q i) ∧
      ∑ x, negMulLog (P x) =
        ∑ r ∈ range N, (q r * log ((T (r+1) - T r : ℕ) : ℝ) + negMulLog (q r)) ∧
      ∀ x : Fin b, T N ≤ x.val → P x = 0 := by
  have pos : ∀ r < N, (0 : ℝ) < ((T (r+1) - T r : ℕ) : ℝ) := fun r hr => by
    have := h r hr
    exact_mod_cast (by omega : 0 < T (r+1) - T r)
  have cut : ∀ (f : ℝ → ℝ), ∀ r ≤ N, ∑ x ∈ range b, (if x < T r then f (dens T q N x) else 0) =
      ∑ x ∈ range (T r), f (dens T q N x) := by
    intro f r hr
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    have := T_mono h N le_rfl r hr
    simp only [mem_filter, mem_range]; omega
  have full : ∀ (f : ℝ → ℝ), f 0 = 0 → ∑ x ∈ range b, f (dens T q N x) =
      ∑ x ∈ range (T N), f (dens T q N x) := by
    intro f f0
    rw [← cut f N le_rfl]
    refine sum_congr rfl fun x _ => ?_
    split
    · rfl
    · rw [dens_out h (by omega), f0]
  have mass : ∀ r ≤ N, ∑ x ∈ range (T r), dens T q N x = ∑ i ∈ range r, q i := by
    intro r hr
    rw [dens_sum h T0 (fun y => y) r hr]
    exact sum_congr rfl fun i hi => mul_div_cancel₀ _ (pos i (by have := mem_range.mp hi; omega)).ne'
  refine ⟨fun x => dens T q N x.val, fun x => ?_, ?_, ?_, ?_, fun x hx => dens_out h hx⟩
  · exact sum_nonneg fun r _ => by
      split
      · exact div_nonneg (q0 r) (Nat.cast_nonneg _)
      · exact le_rfl
  · rw [Fin.sum_univ_eq_sum_range (fun x => dens T q N x) b, full (fun y => y) rfl, mass N le_rfl, q1]
  · intro r hr
    rw [Fin.sum_univ_eq_sum_range (fun x => if x < T r then dens T q N x else 0) b,
      cut (fun y => y) r hr, mass r hr]
  · rw [Fin.sum_univ_eq_sum_range (fun x => negMulLog (dens T q N x)) b,
      full negMulLog negMulLog_zero, dens_sum h T0 negMulLog N le_rfl]
    refine sum_congr rfl fun r hr => ?_
    have p := pos r (mem_range.mp hr)
    rcases (q0 r).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · rw [negMulLog, negMulLog, log_div h1.ne' p.ne']
      field_simp; ring

end Rarity.Low
