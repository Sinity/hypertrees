/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-! Injective integer vectors weighted by powers of their order statistics inside cells.
The sum is bounded by removing the largest entry. -/
noncomputable section
namespace Rarity
open Finset

/-- One step of the telescoping sum for `v ^ (β - 1)`. -/
lemma power_step {α β w : ℝ} (hα : 0 ≤ α) (hw : 0 ≤ w) (e : β = α + 1 - w) (hβ : 0 < β)
    {v : ℕ} (hv : 1 ≤ v) :
    (v : ℝ) ^ (-w) * ((v - 1 : ℕ) : ℝ) ^ α ≤ ((v : ℝ) ^ β - ((v - 1 : ℕ) : ℝ) ^ β) / β := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  set x : ℝ := ((v - 1 : ℕ) : ℝ) / v with hx
  have x0 : 0 ≤ x := by positivity
  have hv1 : ((v - 1 : ℕ) : ℝ) = v - 1 := by push_cast [Nat.cast_sub hv]; ring
  have x1 : x ≤ 1 := by rw [hx, div_le_one v0, hv1]; linarith
  have xe : ((v - 1 : ℕ) : ℝ) = v * x := by rw [hx]; field_simp
  have key : β * (1 - x) * x ^ α ≤ 1 - x ^ β := by
    rcases le_total β 1 with h | h
    · have b := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hβ.le h
      rw [show 1 + (x - 1) = x by ring] at b
      have h1 : x ^ α ≤ 1 := Real.rpow_le_one x0 x1 hα
      have h2 : 0 ≤ β * (1 - x) := mul_nonneg hβ.le (by linarith)
      nlinarith
    · rcases x0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hβ.ne']
        have : 0 < α ∨ α = 0 := hα.lt_or_eq.imp id Eq.symm
        rcases this with h3 | h3
        · rw [Real.zero_rpow h3.ne']; simp
        · rw [h3, Real.rpow_zero]; linarith
      · have b := one_add_mul_self_le_rpow_one_add (s := x⁻¹ - 1)
          (by linarith [(inv_pos.mpr h0)]) h
        rw [show 1 + (x⁻¹ - 1) = x⁻¹ by ring, Real.inv_rpow x0] at b
        have p := Real.rpow_pos_of_pos h0 β
        have b2 := mul_le_mul_of_nonneg_right b p.le
        rw [inv_mul_cancel₀ p.ne'] at b2
        have h1 : x ^ α ≤ x ^ (β - 1) :=
          Real.rpow_le_rpow_of_exponent_ge h0 x1 (by linarith)
        have h2 : 0 ≤ β * (1 - x) := mul_nonneg hβ.le (by linarith)
        have h3 : x ^ (β - 1) = x ^ β * x⁻¹ := by
          rw [Real.rpow_sub h0, Real.rpow_one]; rfl
        have h4 : β * (1 - x) * x ^ (β - 1) = β * (x⁻¹ - 1) * x ^ β := by
          rw [h3]; field_simp
        calc _ ≤ β * (1 - x) * x ^ (β - 1) := by gcongr
          _ ≤ _ := by rw [h4]; linarith
  rw [xe, Real.mul_rpow v0.le x0, Real.mul_rpow v0.le x0, le_div_iff₀ hβ]
  have hvβ : (v : ℝ) ^ (-w) * (v : ℝ) ^ α * v = (v : ℝ) ^ β := by
    rw [← Real.rpow_add v0]
    nth_rewrite 2 [← Real.rpow_one (v : ℝ)]
    rw [← Real.rpow_add v0]; congr 1; linarith
  have e1 : (v : ℝ) * (1 - x) = 1 := by rw [mul_sub, ← xe, hv1]; ring
  have pv := Real.rpow_pos_of_pos v0 β
  calc _ = (v : ℝ) ^ (-w) * (v : ℝ) ^ α * (v * (1 - x)) * x ^ α * β := by rw [e1]; ring
    _ = (v : ℝ) ^ β * (β * (1 - x) * x ^ α) := by rw [← hvβ]; ring
    _ ≤ (v : ℝ) ^ β * (1 - x ^ β) := mul_le_mul_of_nonneg_left key pv.le
    _ = _ := by ring

lemma power_sum {α β w : ℝ} (hα : 0 ≤ α) (hw : 0 ≤ w) (e : β = α + 1 - w) (hβ : 0 < β) (m : ℕ) :
    ∑ v ∈ Icc 1 m, (v : ℝ) ^ (-w) * ((v - 1 : ℕ) : ℝ) ^ α ≤ (m : ℝ) ^ β / β := by
  induction m with
  | zero => simp [Real.zero_rpow hβ.ne']
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    have := power_step hα hw e hβ (v := m + 1) (by omega)
    rw [Nat.add_sub_cancel, sub_div] at this
    rw [Nat.add_sub_cancel]
    linarith

variable {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]

/-- Rank of `i` among the members of `T` in its cell. -/
def rk (c : I → κ) (T : Finset I) (y : I → ℕ) (i : I) : ℕ :=
  (T.filter fun j => c j = c i ∧ y j ≤ y i).card

def num (c : I → κ) (T : Finset I) (q : κ) : ℕ := (T.filter fun j => c j = q).card

/-- Vectors on `T` with different entries in `1, ..., m`. -/
def box (T : Finset I) (m : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset fun i => if i ∈ T then Icc 1 m else {0}).filter fun y =>
    ∀ i ∈ T, ∀ j ∈ T, y i = y j → i = j

lemma mem_box {T : Finset I} {m : ℕ} {y : I → ℕ} : y ∈ box T m ↔
    (∀ i ∈ T, 1 ≤ y i ∧ y i ≤ m) ∧ (∀ i ∉ T, y i = 0) ∧
      ∀ i ∈ T, ∀ j ∈ T, y i = y j → i = j := by
  simp only [box, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, h'⟩
    · have := h i; rw [ite_eq_left hi] at this; exact mem_Icc.mp this
    · have := h i; rw [ite_eq_right hi] at this; exact mem_singleton.mp this
  · rintro ⟨h, h0, h'⟩
    refine ⟨fun i => ?_, h'⟩
    split
    next hi => exact mem_Icc.mpr (h i hi)
    next hi => exact mem_singleton.mpr (h0 i hi)

def wt (c : I → κ) (w : κ → ℕ → ℝ) (T : Finset I) (y : I → ℕ) : ℝ :=
  ∏ i ∈ T, (y i : ℝ) ^ (-w (c i) (rk c T y i))

/-- Partial sums of the exponents, `W q j = w q 1 + ... + w q j`. -/
def cum (w : κ → ℕ → ℝ) (q : κ) (j : ℕ) : ℝ := ∑ r ∈ range j, w q (r + 1)

def expo (c : I → κ) (w : κ → ℕ → ℝ) (T : Finset I) : ℝ :=
  ∑ q, ((num c T q : ℝ) - cum w q (num c T q))

def gain (c : I → κ) (w : κ → ℕ → ℝ) (T : Finset I) : ℝ :=
  ∏ q, ∏ r ∈ range (num c T q), ((r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) - cum w q (r + 1))

lemma num_erase (c : I → κ) {T : Finset I} {e : I} (he : e ∈ T) (q : κ) :
    num c T q = num c (T.erase e) q + if q = c e then 1 else 0 := by
  unfold num
  rw [filter_erase]
  split
  next h => rw [card_erase_add_one (mem_filter.mpr ⟨he, h.symm⟩)]
  next h =>
    rw [erase_eq_of_notMem fun hh => h (mem_filter.mp hh).2.symm]; rfl

/-- The sum over all injective vectors is controlled by the partial sums. -/
theorem box_sum (c : I → κ) (w : κ → ℕ → ℝ) (w0 : ∀ q r, 0 ≤ w q r) (T : Finset I) :
    (∀ q j, 0 < j → j ≤ num c T q → cum w q j < j) → ∀ m : ℕ,
    ∑ y ∈ box T m, wt c w T y ≤ (m : ℝ) ^ expo c w T * gain c w T := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hW m
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : box (∅ : Finset I) m = {0} := by
      ext y; rw [mem_box, mem_singleton]
      constructor
      · rintro ⟨-, h, -⟩; exact funext fun i => h i (notMem_empty i)
      · rintro rfl; simp
    simp [this, wt, expo, gain, num, cum]
  have npos : ∀ e ∈ T, 0 < num c T (c e) := fun e he =>
    card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
  have cell0 : ∀ q, 0 ≤ (num c T q : ℝ) - cum w q (num c T q) := by
    intro q
    rcases Nat.eq_zero_or_pos (num c T q) with h | h
    · simp [h, cum]
    · linarith [hW q _ h le_rfl]
  have β0 : 0 < expo c w T := by
    obtain ⟨e, he⟩ := hT
    refine sum_pos' (fun q _ => cell0 q) ⟨c e, mem_univ _, ?_⟩
    linarith [hW (c e) _ (npos e he) le_rfl]
  have hW' : ∀ e ∈ T, ∀ q j, 0 < j → j ≤ num c (T.erase e) q → cum w q j < j := by
    intro e he q j h1 h2
    refine hW q j h1 (h2.trans ?_)
    rw [num_erase c he]; omega
  have α0 : ∀ e ∈ T, 0 ≤ expo c w (T.erase e) := by
    intro e he
    refine sum_nonneg fun q _ => ?_
    rcases Nat.eq_zero_or_pos (num c (T.erase e) q) with h | h
    · simp [h, cum]
    · linarith [hW' e he q _ h le_rfl]
  have βe : ∀ e ∈ T, expo c w T = expo c w (T.erase e) + 1 - w (c e) (num c T (c e)) := by
    intro e he
    have h : ∀ q, (num c T q : ℝ) - cum w q (num c T q) =
        ((num c (T.erase e) q : ℝ) - cum w q (num c (T.erase e) q)) +
          if q = c e then 1 - w (c e) (num c T (c e)) else 0 := by
      intro q
      have h1 := num_erase c he q
      split
      next hq =>
        subst hq
        rw [ite_eq_left rfl] at h1
        rw [h1, cum, sum_range_succ, ← cum]
        push_cast; ring
      next hq =>
        rw [ite_eq_right hq, add_zero] at h1
        rw [h1, add_zero]
    unfold expo
    rw [sum_congr rfl fun q _ => h q, sum_add_distrib, sum_ite_eq' univ (c e),
      ite_eq_left (mem_univ _)]
    ring
  have gp : 0 ≤ gain c w T := by
    refine prod_nonneg fun q _ => prod_nonneg fun r hr => div_nonneg (Nat.cast_nonneg _) ?_
    linarith [hW q (r+1) (Nat.succ_pos _) (mem_range.mp hr)]
  have ge : ∀ e ∈ T, gain c w (T.erase e) = gain c w T *
      (((num c T (c e) : ℝ) - cum w (c e) (num c T (c e))) / num c T (c e)) := by
    intro e he
    have h : ∀ q, ∏ r ∈ range (num c T q), ((r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) - cum w q (r + 1)) =
        (∏ r ∈ range (num c (T.erase e) q), ((r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) - cum w q (r + 1))) *
        if q = c e then ((num c T (c e) : ℝ) / (num c T (c e) - cum w (c e) (num c T (c e)))) else 1 := by
      intro q
      have h1 := num_erase c he q
      split
      next hq =>
        subst hq
        rw [ite_eq_left rfl] at h1
        rw [h1, prod_range_succ]
      next hq =>
        rw [ite_eq_right hq, add_zero] at h1
        rw [h1, mul_one]
    unfold gain
    rw [prod_congr rfl fun q _ => h q, prod_mul_distrib, prod_ite_eq' univ (c e),
      ite_eq_left (mem_univ _)]
    have h2 := hW (c e) _ (npos e he) le_rfl
    have h3 : (0 : ℝ) < num c T (c e) := by exact_mod_cast npos e he
    have h4 : (num c T (c e) : ℝ) - cum w (c e) (num c T (c e)) ≠ 0 := by linarith
    field_simp
  -- remove the largest entry
  have split : ∑ y ∈ box T m, wt c w T y ≤ ∑ e ∈ T, ∑ v ∈ Icc 1 m,
      ∑ y ∈ box (T.erase e) (v - 1), (v : ℝ) ^ (-w (c e) (num c T (c e))) * wt c w (T.erase e) y := by
    have cover : ∀ y : I → ℕ, ∃ e ∈ T, ∀ i ∈ T, y i ≤ y e := fun y => exists_max_image T y hT
    choose! top htop hmax using cover
    rw [sum_congr rfl fun e _ => sum_sigma' _ _ _, sum_sigma']
    let φ : (I → ℕ) → (_ : I) × (_ : ℕ) × (I → ℕ) :=
      fun y => ⟨top y, y (top y), Function.update y (top y) 0⟩
    have lt : ∀ y ∈ box T m, ∀ i ∈ T.erase (top y), y i < y (top y) := by
      intro y hy i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      refine lt_of_le_of_ne (hmax y i hi) fun h => hne ?_
      exact (mem_box.mp hy).2.2 i hi _ (htop y) h
    have inj : Set.InjOn φ (box T m) := by
      intro y hy z hz h
      have h1 : top y = top z := congrArg Sigma.fst h
      have h2 : y (top y) = z (top z) := congrArg (fun s => s.2.1) h
      have h3 : Function.update y (top y) 0 = Function.update z (top z) 0 :=
        congrArg (fun s => s.2.2) h
      funext i
      by_cases hi : i = top y
      · rw [hi, h2, h1]
      · have := congrFun h3 i
        rwa [Function.update_of_ne hi, Function.update_of_ne (h1 ▸ hi)] at this
    let G : (_ : I) × (_ : ℕ) × (I → ℕ) → ℝ := fun s =>
      (s.2.1 : ℝ) ^ (-w (c s.1) (num c T (c s.1))) * wt c w (T.erase s.1) s.2.2
    have step : ∑ y ∈ box T m, wt c w T y = ∑ s ∈ (box T m).image φ, G s := by
      rw [sum_image inj]
      refine sum_congr rfl fun y hy => ?_
      have he := htop y
      simp only [φ, G]
      unfold wt
      rw [← mul_prod_erase T _ he]
      congr 1
      · congr 2
        unfold rk num
        congr 2
        ext j; simp only [mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hmax y j h.1⟩⟩
      · refine prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
        congr 3
        unfold rk
        congr 1
        ext j
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hj : j ≠ top y := by
            rintro rfl; exact absurd h3 (not_le.mpr (lt y hy i hi))
          refine ⟨⟨hj, h1⟩, h2, ?_⟩
          rwa [Function.update_of_ne hj, Function.update_of_ne (ne_of_mem_erase hi)]
        · rintro ⟨⟨h0, h1⟩, h2, h3⟩
          rw [Function.update_of_ne h0, Function.update_of_ne (ne_of_mem_erase hi)] at h3
          exact ⟨h1, h2, h3⟩
    rw [step]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => ?_
      · intro s hs
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
        have hb := mem_box.mp hy
        simp only [mem_sigma, φ]
        refine ⟨htop y, mem_Icc.mpr (hb.1 _ (htop y)), mem_box.mpr ⟨?_, ?_, ?_⟩⟩
        · intro i hi
          rw [Function.update_of_ne (ne_of_mem_erase hi)]
          have := lt y hy i hi
          exact ⟨(hb.1 i (mem_of_mem_erase hi)).1, by omega⟩
        · intro i hi
          by_cases h : i = top y
          · rw [h, Function.update_self]
          · rw [Function.update_of_ne h]
            exact hb.2.1 i fun hh => hi (mem_erase.mpr ⟨h, hh⟩)
        · intro i hi j hj h
          rw [Function.update_of_ne (ne_of_mem_erase hi),
            Function.update_of_ne (ne_of_mem_erase hj)] at h
          exact hb.2.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) h
      · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (prod_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine split.trans ?_
  have inner : ∀ e ∈ T, ∑ v ∈ Icc 1 m, ∑ y ∈ box (T.erase e) (v - 1),
      (v : ℝ) ^ (-w (c e) (num c T (c e))) * wt c w (T.erase e) y ≤
      (m : ℝ) ^ expo c w T / expo c w T * gain c w (T.erase e) := by
    intro e he
    have ge0 : 0 ≤ gain c w (T.erase e) := by
      rw [ge e he]
      exact mul_nonneg gp (div_nonneg (cell0 _) (Nat.cast_nonneg _))
    refine le_trans (sum_le_sum fun v _ => ?_)
      (le_trans (le_of_eq (sum_mul _ _ _).symm) (mul_le_mul_of_nonneg_right
        (power_sum (α0 e he) (w0 _ _) (βe e he) β0 m) ge0))
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ (erase_ssubset he) (hW' e he) (v - 1))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (sum_le_sum inner).trans ?_
  rw [← mul_sum, sum_congr rfl ge, ← mul_sum]
  have total : ∑ e ∈ T, ((num c T (c e) : ℝ) - cum w (c e) (num c T (c e))) / num c T (c e) =
      expo c w T := by
    rw [← sum_fiberwise T c]
    unfold expo
    refine sum_congr rfl fun q _ => ?_
    rw [sum_congr rfl (g := fun _ => ((num c T q : ℝ) - cum w q (num c T q)) / num c T q)
      fun e he => by rw [(mem_filter.mp he).2], sum_const, nsmul_eq_mul]
    change (num c T q : ℝ) * _ = _
    rcases Nat.eq_zero_or_pos (num c T q) with h | h
    · simp [h, cum]
    · have : (num c T q : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
  rw [total]
  refine le_of_eq ?_
  field_simp

end Rarity
