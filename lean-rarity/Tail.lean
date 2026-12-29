/- SPDX-License-Identifier: Apache-2.0 -/
import Entropy

/-! A lower tail bound for the number of good pairs of independent entries. -/
noncomputable section
namespace Rarity.Low
open Finset Real
variable {E M : Type} [Fintype E] [DecidableEq E] [Fintype M] {P : E → M → ℝ}

/-- Few of the pairs `(e₁ w, e₂ w)` lie in the prescribed sets only with tiny weight. -/
theorem lower_tail {W : Type} [DecidableEq W] (h0 : ∀ e m, 0 ≤ P e m) (h1 : ∀ e, ∑ m, P e m = 1)
    (I : Finset W) (a b : W → E) (ha : Set.InjOn a I) (hb : Set.InjOn b I)
    (hab : ∀ v ∈ I, ∀ w ∈ I, a v ≠ b w) (A : E → M → Prop) [∀ e, DecidablePred (A e)]
    {k D N : ℝ} (hD : 0 ≤ D) (hN : 0 < N) (cI : (I.card : ℝ) ≤ N)
    (hk : k + D ≤ ∑ w ∈ I, (∑ m, if A (a w) m then P (a w) m else 0) *
      (∑ m, if A (b w) m then P (b w) m else 0)) :
    ∑ x ∈ univ.filter (fun x : E → M =>
      ((I.filter fun w => A (a w) (x (a w)) ∧ A (b w) (x (b w))).card : ℝ) ≤ k), joint P x ≤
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
  -- the Laplace transform
  have lap : ∑ x, joint P x * ∏ w ∈ I, (1 + (-c) * (f (a w) (x (a w)) * f (b w) (x (b w)))) =
      ∏ w ∈ I, (1 + (-c) * (p (a w) * p (b w))) := by
    simp only [prod_one_add, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun J hJ => ?_
    have hJ' := mem_powerset.mp hJ
    have ia : Set.InjOn a J := ha.mono (coe_subset.mpr hJ')
    have ib : Set.InjOn b J := hb.mono (coe_subset.mpr hJ')
    have dis : Disjoint (J.image a) (J.image b) := by
      rw [disjoint_left]
      intro e h2 h3
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h2
      obtain ⟨w, hw, h⟩ := mem_image.mp h3
      exact hab v (hJ' hv) w (hJ' hw) h.symm
    have key : ∀ g : E → ℝ, ∏ w ∈ J, (-c) * (g (a w) * g (b w)) =
        (∏ _w ∈ J, (-c)) * ∏ e ∈ J.image a ∪ J.image b, g e := by
      intro g
      rw [prod_union dis, prod_image ia, prod_image ib, prod_mul_distrib, prod_mul_distrib]
    rw [key p, sum_congr rfl fun x _ => by rw [key fun e => f e (x e)]]
    rw [← prod_congr rfl fun e _ => pe e, ← mean_prod h1, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have ex : ∀ x : E → M, ∏ w ∈ I, (1 + (-c) * (f (a w) (x (a w)) * f (b w) (x (b w)))) =
      exp (-lam * (I.filter fun w => A (a w) (x (a w)) ∧ A (b w) (x (b w))).card) := by
    intro x
    have : ∀ w ∈ I, 1 + (-c) * (f (a w) (x (a w)) * f (b w) (x (b w))) =
        if A (a w) (x (a w)) ∧ A (b w) (x (b w)) then exp (-lam) else 1 := by
      intro w _
      by_cases h2 : A (a w) (x (a w)) <;> by_cases h3 : A (b w) (x (b w)) <;>
        simp [f, h2, h3, hc]
    rw [prod_congr rfl this, ← prod_filter, prod_const, ← exp_nat_mul]
    congr 1; ring
  have c0 : 0 ≤ c := by
    have : exp (-lam) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have cl : lam - lam ^ 2 / 2 ≤ c := by
    -- `exp (-t) ≤ 1 - t + t ^ 2 / 2`
    have h2 := quadratic_le_exp_of_nonneg l0
    have h3 : exp (-lam) * exp lam = 1 := by rw [← exp_add]; simp
    have h4 := exp_pos (-lam)
    have h5 : exp (-lam) * (1 + lam + lam ^ 2 / 2) ≤ 1 := by
      calc _ ≤ exp (-lam) * exp lam := by gcongr
        _ = 1 := h3
    have h6 : 1 ≤ (1 - lam + lam ^ 2 / 2) * (1 + lam + lam ^ 2 / 2) := by nlinarith [sq_nonneg (lam ^ 2)]
    have h7 : 0 < 1 + lam + lam ^ 2 / 2 := by positivity
    have h8 : exp (-lam) ≤ 1 - lam + lam ^ 2 / 2 := le_of_mul_le_mul_right (h5.trans h6) h7
    linarith
  set mu := ∑ w ∈ I, p (a w) * p (b w) with hmu
  have mu1 : mu ≤ N := by
    refine le_trans ?_ cI
    calc mu ≤ ∑ _w ∈ I, (1 : ℝ) := sum_le_sum fun w _ => mul_le_one₀ (p1 _) (p0 _) (p1 _)
      _ = _ := by simp
  have mu0 : 0 ≤ mu := sum_nonneg fun w _ => mul_nonneg (p0 _) (p0 _)
  have up : ∏ w ∈ I, (1 + (-c) * (p (a w) * p (b w))) ≤ exp (-c * mu) := by
    rw [hmu, mul_sum, exp_sum]
    refine prod_le_prod₀ (fun w _ => ?_) fun w _ => ?_
    · have h2 : p (a w) * p (b w) ≤ 1 := mul_le_one₀ (p1 _) (p0 _) (p1 _)
      have h3 : c ≤ 1 := by linarith [exp_pos (-lam)]
      nlinarith [mul_nonneg (p0 (a w)) (p0 (b w))]
    · linarith [add_one_le_exp (-c * (p (a w) * p (b w)))]
  have mk : ∑ x ∈ univ.filter (fun x : E → M =>
      ((I.filter fun w => A (a w) (x (a w)) ∧ A (b w) (x (b w))).card : ℝ) ≤ k), joint P x ≤
      exp (lam * k) * exp (-c * mu) := by
    calc _ ≤ ∑ x ∈ univ.filter (fun x : E → M =>
          ((I.filter fun w => A (a w) (x (a w)) ∧ A (b w) (x (b w))).card : ℝ) ≤ k),
          exp (lam * k) * (joint P x *
            ∏ w ∈ I, (1 + (-c) * (f (a w) (x (a w)) * f (b w) (x (b w))))) := by
          refine sum_le_sum fun x hx => ?_
          have hx := (mem_filter.mp hx).2
          rw [ex, mul_left_comm, ← exp_add]
          refine le_mul_of_one_le_right (joint_nonneg h0 x) (one_le_exp ?_)
          have := mul_le_mul_of_nonneg_left hx l0
          linarith
      _ ≤ ∑ x, exp (lam * k) * (joint P x *
            ∏ w ∈ I, (1 + (-c) * (f (a w) (x (a w)) * f (b w) (x (b w))))) := by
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

end Rarity.Low
