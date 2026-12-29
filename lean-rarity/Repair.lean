/- SPDX-License-Identifier: Apache-2.0 -/
import Tails

/-! The law of one ridge: uniform inside the levels. Levels which are too high for the time are
replaced by a small uniform value. The entropy drops little if this is rare. -/
noncomputable section
namespace Rarity.Rate
open Finset Real Rarity.Low
open scoped Classical

lemma mix {x y η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 < η) (h1 : η < 1) :
    negMulLog x + negMulLog y + x * log (1 - η) + y * log η ≤ negMulLog (x + y) := by
  have k : ∀ {u v c : ℝ}, 0 ≤ u → u ≤ v → 0 < c → negMulLog u + u * log c + u * log v ≤ v * c - u := by
    intro u v c hu hv hc
    rcases hu.eq_or_lt with h | h
    · rw [← h]; simp; exact mul_nonneg (hu.trans hv) hc.le
    · have v0 := h.trans_le hv
      have := log_le_sub_one_of_pos (x := v * c / u) (by positivity)
      rw [log_div (by positivity) h.ne', log_mul v0.ne' hc.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      have e : u * (v * c / u - 1) = v * c - u := by field_simp
      rw [e] at h2
      rw [negMulLog]; linarith
  have a := k hx (by linarith : x ≤ x + y) (by linarith : 0 < 1 - η)
  have b := k hy (by linarith : y ≤ x + y) h0
  simp only [negMulLog] at a b ⊢
  linarith

lemma part {x p : ℝ} (hx : 0 ≤ x) (hp : x ≤ p) : negMulLog p ≤ negMulLog x + negMulLog (p - x) := by
  have k : ∀ {u : ℝ}, 0 ≤ u → u ≤ p → u * log u ≤ u * log p := by
    intro u h1 h2
    rcases h1.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (log_le_log h h2) h1
  have a := k hx hp
  have b := k (sub_nonneg.mpr hp) (by linarith)
  simp only [negMulLog]
  linarith

/-- Replacing the part `p - g` of mass `w` by the uniform law on `m` values. -/
theorem replace {b B m : ℕ} (hB : B ≤ b) (hm : 0 < m) (hmB : m ≤ B) {p g : Fin b → ℝ}
    (g0 : ∀ j, 0 ≤ g j) (gp : ∀ j, g j ≤ p j) (p1 : ∑ j, p j = 1) (pB : ∀ j, B ≤ j.val → p j = 0)
    {w η : ℝ} (hw : ∑ j, (p j - g j) = w) (h0 : 0 < η) (h1 : η < 1) :
    ∑ j, negMulLog (p j) - w * (log B - log m - log η) + log (1 - η) ≤
      ∑ j : Fin b, negMulLog (g j + if j.val < m then w / m else 0) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have w0 : 0 ≤ w := by rw [← hw]; exact sum_nonneg fun j _ => sub_nonneg.mpr (gp j)
  have card : ∀ r ≤ b, (univ.filter fun j : Fin b => j.val < r).card = r := fun r hr => cardlt hr
  have sg : ∑ j, g j = 1 - w := by rw [← hw, sum_sub_distrib, p1]; ring
  have sr : ∑ j : Fin b, (if j.val < m then w / m else 0) = w := by
    rw [← sum_filter, sum_const, card m (hmB.trans hB), nsmul_eq_mul]; field_simp
  have er : ∑ j : Fin b, negMulLog (if j.val < m then w / m else 0) = w * log m + negMulLog w := by
    have : ∀ j : Fin b, negMulLog (if j.val < m then w / m else 0) =
        if j.val < m then negMulLog (w / m) else 0 := fun j => by split <;> simp
    rw [sum_congr rfl fun j _ => this j, ← sum_filter, sum_const, card m (hmB.trans hB), nsmul_eq_mul]
    rcases w0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [negMulLog, negMulLog, log_div h.ne' m0.ne']; field_simp; ring
  have ed : ∑ j, negMulLog (p j - g j) ≤ w * log B + negMulLog w := by
    have h := entropy_le (univ.filter fun j : Fin b => j.val < B) (fun j => p j - g j)
      fun j _ => sub_nonneg.mpr (gp j)
    have z : ∀ j : Fin b, ¬ j.val < B → p j - g j = 0 := fun j hj => by
      have := pB j (not_lt.mp hj)
      have := g0 j; have := gp j; linarith
    have s1 : ∑ j ∈ univ.filter (fun j : Fin b => j.val < B), (p j - g j) = w := by
      rw [← hw, sum_filter]
      exact sum_congr rfl fun j _ => by split; rfl; next h => exact (z j h).symm
    have s2 : ∑ j ∈ univ.filter (fun j : Fin b => j.val < B), negMulLog (p j - g j) =
        ∑ j, negMulLog (p j - g j) := by
      rw [sum_filter]
      exact sum_congr rfl fun j _ => by split; rfl; next h => rw [z j h]; simp
    rw [s1, s2, card B hB] at h
    exact h
  have a := sum_le_sum fun (j : Fin b) (_ : j ∈ univ) =>
    mix (g0 j) (y := if j.val < m then w / m else 0) (by split <;> positivity) h0 h1
  have c := sum_le_sum fun (j : Fin b) (_ : j ∈ univ) => part (g0 j) (gp j)
  simp only [sum_add_distrib, ← sum_mul] at a c
  rw [sg, sr, er] at a
  have l1 : log (1 - η) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have : w * log (1 - η) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w0 l1
  linarith

/-- Uniform values inside the levels. -/
lemma spread {b L h : ℕ} (hh : 0 < h) (hb : L * h ≤ b) (f : Fin L → ℝ) (F : ℝ → ℝ) (F0 : F 0 = 0) :
    ∑ j : Fin b, F (if hj : j.val / h < L then f ⟨j.val / h, hj⟩ else 0) = h * ∑ β, F (f β) := by
  let φ : ℕ → ℝ := fun j => F (if hj : j / h < L then f ⟨j / h, hj⟩ else 0)
  have e1 : ∑ j : Fin b, φ j.val = ∑ j ∈ range (L * h), φ j := by
    rw [Fin.sum_univ_eq_sum_range φ b]
    symm
    refine sum_subset (range_subset_range.mpr hb) fun j _ hj => ?_
    have : ¬ j / h < L := by
      rw [Nat.div_lt_iff_lt_mul hh]; simpa using hj
    simp only [φ]; rw [dite_eq_right this, F0]
  change ∑ j : Fin b, φ j.val = _
  rw [e1, sum_range, ← (finProdFinEquiv (m := L) (n := h)).sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  have : ∀ x : Fin h, φ (finProdFinEquiv (β, x)).val = F (f β) := by
    intro x
    have : (finProdFinEquiv (β, x)).val / h = β.val := by
      simp only [finProdFinEquiv_apply_val]
      rw [Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt x.2, zero_add]
    simp only [φ, this, β.2, dite_true]
  rw [sum_congr rfl fun x _ => this x]
  simp

/-- **The law of one ridge.** -/
theorem repair {b L h m T : ℕ} (hh : 0 < h) (hb : L * h ≤ b) (hm : 0 < m) (hmB : m ≤ L * h)
    {p : Fin L × Fin T → ℝ} (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1) (A : Fin L × Fin T → Prop)
    {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ P : Fin b × Fin T → ℝ, (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧
      (∀ s, ∑ j, P (j, s) = ∑ β, p (β, s)) ∧
      (∀ j s, P (j, s) ≠ 0 → j.val < m ∨ ∃ β : Fin L, j.val < (β.val + 1) * h ∧ A (β, s)) ∧
      log ((L * h : ℕ) : ℝ) - ∑ β, (∑ s, p (β, s)) * log (L * ∑ s, p (β, s)) -
          (∑ a, if A a then 0 else p a) * (log ((L * h : ℕ) : ℝ) - log m - log η) + log (1 - η) ≤
        ∑ j, negMulLog (∑ s, P (j, s)) := by
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have L0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h2 | h2
    · subst h2; omega
    · exact h2
  have Lr : (0 : ℝ) < L := by exact_mod_cast L0
  let bad : Fin T → ℝ := fun s => ∑ β, if A (β, s) then 0 else p (β, s)
  let G : Fin T → Fin L → ℝ := fun s β => (if A (β, s) then p (β, s) else 0) / h
  let g : Fin T → Fin b → ℝ := fun s j => if hj : j.val / h < L then G s ⟨j.val / h, hj⟩ else 0
  have bad0 : ∀ s, 0 ≤ bad s := fun s => sum_nonneg fun β _ => by split; exacts [le_rfl, p0 _]
  have G0 : ∀ s β, 0 ≤ G s β := fun s β => div_nonneg (by split; exacts [p0 _, le_rfl]) hr.le
  have g0 : ∀ s j, 0 ≤ g s j := fun s j => by simp only [g]; split; exacts [G0 _ _, le_rfl]
  have card : (univ.filter fun j : Fin b => j.val < m).card = m := cardlt (hmB.trans hb)
  have unif : ∀ x : ℝ, ∑ j : Fin b, (if j.val < m then x / m else 0) = x := by
    intro x; rw [← sum_filter, sum_const, card, nsmul_eq_mul]; field_simp
  have sg : ∀ s, ∑ j, g s j = ∑ β, if A (β, s) then p (β, s) else 0 := by
    intro s
    have := spread hh hb (G s) (fun x => x) rfl
    simp only [g]
    rw [this, mul_sum]
    exact sum_congr rfl fun β _ => by simp only [G]; field_simp
  have marg : ∀ s, ∑ j, (g s j + if j.val < m then bad s / m else 0) = ∑ β, p (β, s) := by
    intro s
    rw [sum_add_distrib, sg, unif, ← sum_add_distrib]
    exact sum_congr rfl fun β _ => by split <;> simp
  refine ⟨fun x => g x.2 x.1 + if x.1.val < m then bad x.2 / m else 0, fun x =>
    add_nonneg (g0 _ _) (by split; exacts [div_nonneg (bad0 _) mr.le, le_rfl]), ?_, marg, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, sum_comm, sum_congr rfl fun s _ => marg s, sum_comm, ← p1,
      Fintype.sum_prod_type]
  · intro j s hj
    by_cases h2 : j.val < m
    · exact Or.inl h2
    · right
      simp only [h2, ite_false, add_zero, g, G] at hj
      by_cases h3 : j.val / h < L
      · refine ⟨⟨j.val / h, h3⟩, Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hh, ?_⟩
        by_contra h4
        exact hj (by rw [dite_eq_left h3, ite_eq_right h4, zero_div])
      · exact absurd (dite_eq_right h3) hj
  · let q : Fin L → ℝ := fun β => (∑ s, p (β, s)) / h
    let p' : Fin b → ℝ := fun j => if hj : j.val / h < L then q ⟨j.val / h, hj⟩ else 0
    let g' : Fin b → ℝ := fun j => ∑ s, g s j
    have lev : ∑ β, ∑ s, p (β, s) = 1 := by rw [← p1, Fintype.sum_prod_type]
    have gp : ∀ j, g' j ≤ p' j := by
      intro j
      simp only [g', p', g]
      split
      · simp only [G, q, ← sum_div]
        refine div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) hr.le
        split; exacts [le_rfl, p0 _]
      · simp
    have p1' : ∑ j, p' j = 1 := by
      have := spread hh hb q (fun x => x) rfl
      simp only [p']
      rw [this, mul_sum, ← lev]
      exact sum_congr rfl fun β _ => by simp only [q]; field_simp
    have pB : ∀ j : Fin b, L * h ≤ j.val → p' j = 0 := by
      intro j hj
      have : ¬ j.val / h < L := by rw [Nat.div_lt_iff_lt_mul hh]; omega
      simp only [p']; rw [dite_eq_right this]
    have hw : ∑ j, (p' j - g' j) = ∑ s, bad s := by
      rw [sum_sub_distrib, p1', ← lev]
      simp only [g']
      rw [sum_comm (s := (univ : Finset (Fin b))), sum_congr rfl fun s _ => sg s,
        sum_comm (s := (univ : Finset (Fin L))), ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun β _ => by split <;> simp
    have hw2 : ∑ s, bad s = ∑ a, if A a then 0 else p a := by
      simp only [bad]; rw [sum_comm, ← Fintype.sum_prod_type (f := fun a => if A a then 0 else p a)]
    have key := replace (w := ∑ s, bad s) hb hm hmB (fun j => sum_nonneg fun s _ => g0 s j) gp p1' pB hw h0 h1
    have en : ∑ j, negMulLog (p' j) = log ((L * h : ℕ) : ℝ) -
        ∑ β, (∑ s, p (β, s)) * log (L * ∑ s, p (β, s)) := by
      have := spread hh hb q negMulLog negMulLog_zero
      simp only [p']
      rw [this, mul_sum]
      have one : ∀ β, h * negMulLog (q β) = (∑ s, p (β, s)) * log ((L * h : ℕ) : ℝ) -
          (∑ s, p (β, s)) * log (L * ∑ s, p (β, s)) := by
        intro β
        simp only [q]
        rcases (sum_nonneg fun s _ => p0 (β, s) : 0 ≤ ∑ s, p (β, s)).eq_or_lt with h2 | h2
        · rw [← h2]; simp
        · rw [negMulLog, log_div h2.ne' hr.ne']
          push_cast
          rw [log_mul Lr.ne' hr.ne', log_mul Lr.ne' h2.ne']
          field_simp; ring
      rw [sum_congr rfl fun β _ => one β, sum_sub_distrib, ← sum_mul, lev, one_mul]
    rw [en, hw2] at key
    refine key.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    congr 1
    dsimp only
    rw [sum_add_distrib, ← hw2]
    congr 1
    split
    · rw [sum_div]
    · simp

end Rarity.Rate
