/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! The discrete Loomis–Whitney inequality for tuples with one entry removed. -/
noncomputable section
namespace Rarity
open Finset NNReal

/-- Hölder's inequality for a finite family of functions on a finite type. -/
lemma holder {α ι : Type} [Fintype α] (s : Finset ι) (f : ι → α → ℝ≥0) (p : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (h0 : ∀ i ∈ s, 0 ≤ p i) :
    ∑ a, ∏ i ∈ s, f i a ^ p i ≤ ∏ i ∈ s, (∑ a, f i a) ^ p i := by
  let _ : MeasurableSpace α := ⊤
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := MeasureTheory.Measure.count) s
    (f := fun i a => (f i a : ENNReal)) (fun i _ => measurable_from_top.aemeasurable) hp h0
  simp only [MeasureTheory.lintegral_count, tsum_fintype] at h
  rw [← ENNReal.coe_le_coe]
  push_cast
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine sum_congr rfl fun a _ => prod_congr rfl fun i hi => ?_
    rw [ENNReal.coe_rpow_of_nonneg _ (h0 i hi)]
  · refine prod_congr rfl fun i hi => ?_
    rw [ENNReal.coe_rpow_of_nonneg _ (h0 i hi)]
    push_cast
    rfl

lemma prodRpow {ι : Type} (s : Finset ι) (f : ι → ℝ≥0) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, ih, NNReal.mul_rpow]

variable {V : Type} [Fintype V]

lemma sum_cons {n : ℕ} {R : Type*} [AddCommMonoid R] (F : (Fin (n+1) → V) → R) :
    ∑ x, F x = ∑ v, ∑ z : Fin n → V, F (Fin.cons v z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => V)).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype V] in
lemma removeNth_succ_cons {n : ℕ} (j : Fin (n+1)) (v : V) (z : Fin (n+1) → V) :
    Fin.removeNth j.succ (Fin.cons v z : Fin (n+2) → V) =
      (Fin.cons v (Fin.removeNth j z) : Fin (n+1) → V) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.removeNth]
  · simp [Fin.removeNth]

/-- Loomis–Whitney. -/
theorem loomis (d : ℕ) (hd : 0 < d) (G : Fin (d+1) → (Fin d → V) → ℝ≥0) :
    ∑ X : Fin (d+1) → V, ∏ j, G j (j.removeNth X) ≤
      ∏ j, (∑ x, G j x ^ (d : ℝ)) ^ (1 / (d : ℝ)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · have one : ∀ v (z : Fin 1 → V),
          (Fin.removeNth 1 (Fin.cons v z : Fin 2 → V) : Fin 1 → V) = fun _ => v := by
        intro v z
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      simp only [zero_add, Nat.cast_one, div_one, rpow_one]
      rw [sum_cons, Fin.prod_univ_two, sum_mul_sum, sum_comm]
      refine (sum_congr rfl fun z _ => ?_).le
      rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp (fun x => G 0 z * G 1 x)]
      refine sum_congr rfl fun v _ => ?_
      rw [Fin.prod_univ_two, one, Fin.removeNth_zero, Fin.tail_cons]
      rfl
    · have d0 : (0 : ℝ) < d := by exact_mod_cast hd'
      have D0 : (0 : ℝ) < d + 1 := by positivity
      have hpq : ((d : ℝ) + 1).HolderConjugate (((d : ℝ) + 1) / d) := by
        rw [Real.holderConjugate_iff]
        refine ⟨by linarith, ?_⟩
        field_simp
        ring
      push_cast
      let A := fun (j : Fin (d+1)) (v : V) =>
        ∑ z : Fin d → V, G j.succ (Fin.cons v z) ^ ((d : ℝ) + 1)
      have inner : ∀ v, ∑ z : Fin (d+1) → V, ∏ j, G j (j.removeNth (Fin.cons v z : Fin (d+2) → V))
          ≤ (∑ x, G 0 x ^ ((d : ℝ) + 1)) ^ (1 / ((d : ℝ) + 1)) *
            ∏ j, A j v ^ (1 / ((d : ℝ) + 1)) := by
        intro v
        have h1 : ∀ z : Fin (d+1) → V,
            ∏ j, G j (j.removeNth (Fin.cons v z : Fin (d+2) → V)) =
              G 0 z * ∏ j : Fin (d+1), G j.succ (Fin.cons v (j.removeNth z)) := by
          intro z
          rw [Fin.prod_univ_succ, Fin.removeNth_zero, Fin.tail_cons]
          simp only [removeNth_succ_cons]
        simp only [h1]
        refine (NNReal.inner_le_Lp_mul_Lq univ _ _ hpq).trans ?_
        gcongr
        have h2 := ih hd' (fun j z => G j.succ (Fin.cons v z) ^ (((d : ℝ) + 1) / d))
        have h3 : ∑ z : Fin (d+1) → V, (∏ j : Fin (d+1), G j.succ (Fin.cons v (j.removeNth z)))
              ^ (((d : ℝ) + 1) / d) ≤ ∏ j, A j v ^ (1 / (d : ℝ)) := by
          refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
          · refine sum_congr rfl fun z _ => ?_
            rw [← prodRpow]
          · refine prod_congr rfl fun j _ => ?_
            congr 1
            refine sum_congr rfl fun z _ => ?_
            rw [← NNReal.rpow_mul]
            congr 1
            field_simp
        refine (NNReal.rpow_le_rpow h3 (by positivity)).trans (le_of_eq ?_)
        rw [← prodRpow]
        refine prod_congr rfl fun j _ => ?_
        rw [← NNReal.rpow_mul]
        congr 1
        field_simp
      rw [sum_cons]
      refine (sum_le_sum fun v _ => inner v).trans ?_
      rw [← mul_sum, Fin.prod_univ_succ]
      gcongr
      refine (holder univ A (fun _ => 1 / ((d : ℝ) + 1)) ?_ (fun _ _ => by positivity)).trans
        (le_of_eq ?_)
      · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
      · refine prod_congr rfl fun j _ => ?_
        congr 1
        rw [sum_cons]

end Rarity
