/- SPDX-License-Identifier: Apache-2.0 -/
import Entropy
import Law
import Hubs

/-! Lower tail for the number of good disjoint sets. -/
noncomputable section
namespace Rarity.Rate
open Finset Real Rarity.Low
variable {E M : Type} [Fintype E] [DecidableEq E] [Fintype M] {P : E → M → ℝ}

theorem lower_tail {W : Type} [DecidableEq W] (h0 : ∀ e m, 0 ≤ P e m) (h1 : ∀ e, ∑ m, P e m = 1)
    (I : Finset W) (a : W → Finset E) (ha : (I : Set W).PairwiseDisjoint a)
    (A : E → M → Prop) [∀ e, DecidablePred (A e)]
    {k D N : ℝ} (hD : 0 ≤ D) (hN : 0 < N) (cI : (I.card : ℝ) ≤ N)
    (hk : k + D ≤ ∑ w ∈ I, ∏ e ∈ a w, ∑ m, if A e m then P e m else 0) :
    ∑ x ∈ univ.filter (fun x : E → M =>
      ((I.filter fun w => ∀ e ∈ a w, A e (x e)).card : ℝ) ≤ k), joint P x ≤
        exp (-(D ^ 2 / (2 * N))) := by
  set p : E → ℝ := fun e => ∑ m, if A e m then P e m else 0 with hp
  set lam := D / N with hl
  have l0 : 0 ≤ lam := by positivity
  set c := 1 - exp (-lam) with hc
  let f : E → M → ℝ := fun e m => if A e m then 1 else 0
  have pe : ∀ e, ∑ m, P e m * f e m = p e := fun e => by
    refine sum_congr rfl fun m _ => ?_
    simp only [f]; split <;> simp
  have p0 : ∀ e, 0 ≤ p e := fun e => sum_nonneg fun m _ => by split; exacts [h0 e m, le_rfl]
  have p1 : ∀ e, p e ≤ 1 := fun e => by
    rw [← h1 e]; exact sum_le_sum fun m _ => by split; exacts [le_rfl, h0 e m]
  have q0 : ∀ w, 0 ≤ ∏ e ∈ a w, p e := fun w => prod_nonneg fun e _ => p0 e
  have q1 : ∀ w, ∏ e ∈ a w, p e ≤ 1 := fun w => Finset.prod_le_one₀ (fun e _ => p0 e) fun e _ => p1 e
  have lap : ∑ x, joint P x * ∏ w ∈ I, (1 + (-c) * ∏ e ∈ a w, f e (x e)) =
      ∏ w ∈ I, (1 + (-c) * ∏ e ∈ a w, p e) := by
    simp only [prod_one_add, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun J hJ => ?_
    have dis : (J : Set W).PairwiseDisjoint a := ha.subset (coe_subset.mpr (mem_powerset.mp hJ))
    have key : ∀ g : E → ℝ, ∏ w ∈ J, (-c) * ∏ e ∈ a w, g e =
        (∏ _w ∈ J, (-c)) * ∏ e ∈ J.biUnion a, g e := by
      intro g; rw [prod_biUnion dis, prod_mul_distrib]
    rw [key p, sum_congr rfl fun x _ => by rw [key fun e => f e (x e)]]
    rw [← prod_congr rfl fun e _ => pe e, ← mean_prod h1, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have ex : ∀ x : E → M, ∏ w ∈ I, (1 + (-c) * ∏ e ∈ a w, f e (x e)) =
      exp (-lam * (I.filter fun w => ∀ e ∈ a w, A e (x e)).card) := by
    intro x
    have : ∀ w ∈ I, 1 + (-c) * ∏ e ∈ a w, f e (x e) =
        if ∀ e ∈ a w, A e (x e) then exp (-lam) else 1 := by
      intro w _
      split
      · next h => rw [prod_eq_one fun e he => ite_eq_left (h e he)]; simp [hc]
      · next h =>
        push Not at h
        obtain ⟨e, he, hh⟩ := h
        rw [prod_eq_zero he (ite_eq_right hh)]; simp
    rw [prod_congr rfl this, ← prod_filter, prod_const, ← exp_natCast_mul]
    congr 1; ring
  have c0 : 0 ≤ c := by
    have : exp (-lam) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have cl : lam - lam ^ 2 / 2 ≤ c := by
    have h2 := quadratic_le_exp_of_nonneg l0
    have h3 : exp (-lam) * exp lam = 1 := by rw [← exp_add]; simp
    have h5 : exp (-lam) * (1 + lam + lam ^ 2 / 2) ≤ 1 := by
      calc _ ≤ exp (-lam) * exp lam := by gcongr
        _ = 1 := h3
    have h6 : 1 ≤ (1 - lam + lam ^ 2 / 2) * (1 + lam + lam ^ 2 / 2) := by nlinarith [sq_nonneg (lam ^ 2)]
    have h7 : 0 < 1 + lam + lam ^ 2 / 2 := by positivity
    have h8 : exp (-lam) ≤ 1 - lam + lam ^ 2 / 2 := le_of_mul_le_mul_right (h5.trans h6) h7
    linarith
  set mu := ∑ w ∈ I, ∏ e ∈ a w, p e with hmu
  have mu1 : mu ≤ N := by
    refine le_trans ?_ cI
    calc mu ≤ ∑ _w ∈ I, (1 : ℝ) := sum_le_sum fun w _ => q1 w
      _ = _ := by simp
  have mu0 : 0 ≤ mu := sum_nonneg fun w _ => q0 w
  have up : ∏ w ∈ I, (1 + (-c) * ∏ e ∈ a w, p e) ≤ exp (-c * mu) := by
    rw [hmu, mul_sum, exp_sum]
    refine prod_le_prod₀ (fun w _ => ?_) fun w _ => ?_
    · have h3 : c ≤ 1 := by linarith [exp_pos (-lam)]
      nlinarith [q0 w, q1 w]
    · linarith [add_one_le_exp (-c * ∏ e ∈ a w, p e)]
  have mk : ∑ x ∈ univ.filter (fun x : E → M =>
      ((I.filter fun w => ∀ e ∈ a w, A e (x e)).card : ℝ) ≤ k), joint P x ≤
      exp (lam * k) * exp (-c * mu) := by
    calc _ ≤ ∑ x ∈ univ.filter (fun x : E → M =>
          ((I.filter fun w => ∀ e ∈ a w, A e (x e)).card : ℝ) ≤ k),
          exp (lam * k) * (joint P x * ∏ w ∈ I, (1 + (-c) * ∏ e ∈ a w, f e (x e))) := by
          refine sum_le_sum fun x hx => ?_
          have hx := (mem_filter.mp hx).2
          rw [ex, mul_left_comm, ← exp_add]
          refine le_mul_of_one_le_right (joint_nonneg h0 x) (one_le_exp ?_)
          have := mul_le_mul_of_nonneg_left hx l0
          linarith
      _ ≤ ∑ x, exp (lam * k) * (joint P x * ∏ w ∈ I, (1 + (-c) * ∏ e ∈ a w, f e (x e))) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => ?_
          rw [ex]
          exact mul_nonneg (exp_pos _).le (mul_nonneg (joint_nonneg h0 x) (exp_pos _).le)
      _ ≤ _ := by
          rw [← mul_sum, lap]
          exact mul_le_mul_of_nonneg_left up (exp_pos _).le
  refine mk.trans ?_
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have s1 : lam * k ≤ lam * (mu - D) := mul_le_mul_of_nonneg_left (by linarith) l0
  have s2 : (lam - lam ^ 2 / 2) * mu ≤ c * mu := mul_le_mul_of_nonneg_right cl mu0
  have s3 : lam ^ 2 / 2 * mu ≤ lam ^ 2 / 2 * N := mul_le_mul_of_nonneg_left mu1 (by positivity)
  have s4 : lam ^ 2 / 2 * N - lam * D = -(D ^ 2 / (2 * N)) := by rw [hl]; field_simp; ring
  linarith

end Rarity.Rate
