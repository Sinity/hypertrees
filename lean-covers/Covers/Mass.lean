/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Thermo

/-! Tilting: the sizes concentrate, so some size close to `D` carries almost all of the weight. -/
noncomputable section
namespace Covers
open Real Set Filter Topology
open scoped Classical

variable {E : Type} [Fintype E] {P : Finset E → Prop} {θ θ' : ℝ}

lemma ZF_filter : ZF P θ = ∑ S ∈ Finset.univ.filter P, θ ^ S.card := by
  unfold ZF; rw [part_filter, Finset.powerset_univ]

lemma MF_filter : MF P θ = ∑ S ∈ Finset.univ.filter P, (S.card : ℝ) * θ ^ S.card := by
  unfold MF; rw [Finset.powerset_univ, Finset.sum_filter]

/-- Jensen for the change of weights. -/
lemma tilt_le (hθ : 0 < θ) (hθ' : 0 < θ') {m : ℝ} (hm : log (θ' / θ) * MF P θ' ≤ log (θ' / θ) * m * ZF P θ') :
    ZF P θ' * exp (-(log (θ' / θ) * m)) ≤ ZF P θ := by
  set τ := log (θ' / θ) with hτ
  have e : ∀ k : ℕ, θ ^ k = θ' ^ k * exp (-(τ * k)) := by
    intro k
    rw [hτ, log_div hθ'.ne' hθ.ne', show -((log θ' - log θ) * k) = k * log θ - k * log θ' by ring,
      exp_sub, mul_comm (k:ℝ) (log θ), mul_comm (k:ℝ) (log θ'), exp_mul, exp_mul, exp_log hθ, exp_log hθ',
      rpow_natCast, rpow_natCast]
    field_simp
  rw [ZF_filter, ZF_filter (θ := θ)]
  have h : ∑ S ∈ Finset.univ.filter P, exp (-(τ * m)) * (θ' ^ S.card * (1 - τ * S.card + τ * m)) ≤
      ∑ S ∈ Finset.univ.filter P, θ ^ S.card := by
    refine Finset.sum_le_sum fun S _ => ?_
    rw [e S.card]
    have h1 := add_one_le_exp (τ * m - τ * S.card)
    have h2 : exp (-(τ * S.card)) = exp (-(τ * m)) * exp (τ * m - τ * S.card) := by
      rw [← exp_add]; congr 1; ring
    rw [h2]
    have h3 : 0 < θ' ^ S.card := pow_pos hθ' _
    have h4 := exp_pos (-(τ * m))
    calc _ = exp (-(τ * m)) * θ' ^ S.card * (τ * m - τ * S.card + 1) := by ring
      _ ≤ exp (-(τ * m)) * θ' ^ S.card * exp (τ * m - τ * S.card) := by gcongr
      _ = _ := by ring
  refine le_trans ?_ h
  rw [← Finset.mul_sum]
  have h5 : ∑ S ∈ Finset.univ.filter P, θ' ^ S.card * (1 - τ * S.card + τ * m) =
      ZF P θ' - τ * MF P θ' + τ * m * ZF P θ' := by
    rw [ZF_filter, MF_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h5, mul_comm, ← ZF_filter]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

/-- One tail. For `θ < θ'` this is the upper tail, for `θ' < θ` the lower tail. -/
lemma tail_le (hθ : 0 < θ) (hθ' : 0 < θ') {m y : ℝ}
    (hm : log (θ' / θ) * MF P θ' ≤ log (θ' / θ) * m * ZF P θ') :
    ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ log (θ' / θ) * y ≤ log (θ' / θ) * S.card), θ ^ S.card ≤
      ZF P θ * exp (-(log (θ' / θ) * (y - m))) := by
  set τ := log (θ' / θ) with hτ
  have h1 := tilt_le hθ hθ' hm
  rw [← hτ] at h1
  have e : ∀ k : ℕ, θ ^ k = θ' ^ k * exp (-(τ * k)) := by
    intro k
    rw [hτ, log_div hθ'.ne' hθ.ne', show -((log θ' - log θ) * k) = k * log θ - k * log θ' by ring,
      exp_sub, mul_comm (k:ℝ) (log θ), mul_comm (k:ℝ) (log θ'), exp_mul, exp_mul, exp_log hθ, exp_log hθ',
      rpow_natCast, rpow_natCast]
    field_simp
  calc _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ τ * y ≤ τ * S.card), θ' ^ S.card * exp (-(τ * y)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [e]
        have h2 := (Finset.mem_filter.mp hS).2.2
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (pow_pos hθ' _).le
    _ ≤ ∑ S ∈ Finset.univ.filter P, θ' ^ S.card * exp (-(τ * y)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => by positivity
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩
    _ = ZF P θ' * exp (-(τ * m)) * exp (-(τ * (y - m))) := by
        rw [← Finset.sum_mul, ← ZF_filter, mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (exp_pos _).le

/-- If both tails are small, one size in the window carries a proportion `1/(2(N+1))`. -/
lemma window (hθ : 0 < θ) {y₁ y₃ : ℝ} {N : ℕ} (hN : y₁ ≤ N) (hZ : 0 < ZF P θ)
    (up : ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ y₁ ≤ S.card), θ ^ S.card ≤ ZF P θ / 4)
    (dn : ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ (S.card : ℝ) ≤ y₃), θ ^ S.card ≤ ZF P θ / 4) :
    ∃ m : ℕ, y₃ ≤ m ∧ (m:ℝ) ≤ y₁ ∧ ZF P θ ≤ 2 * (N + 1) * (NF P m * θ ^ m) := by
  by_contra hcon
  push Not at hcon
  set B := ZF P θ / (2 * (N + 1)) with hB
  have N0 : (0:ℝ) < 2 * (N + 1) := by positivity
  have mid : ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ y₃ < S.card ∧ (S.card : ℝ) < y₁), θ ^ S.card <
      (N + 1) * B := by
    have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ y₃ < S.card ∧ (S.card : ℝ) < y₁), θ ^ S.card =
        ∑ m ∈ Finset.range (N+1), ∑ S ∈ (Finset.univ.filter
          (fun S : Finset E => P S ∧ y₃ < S.card ∧ (S.card : ℝ) < y₁)).filter (fun S => S.card = m), θ ^ S.card := by
      refine (Finset.sum_fiberwise_of_maps_to (fun S hS => ?_) _).symm
      have h2 := (Finset.mem_filter.mp hS).2.2.2
      have h3 : (S.card : ℝ) < N := h2.trans_le hN
      exact Finset.mem_range.mpr (by have : S.card < N := by exact_mod_cast h3
                                     omega)
    rw [h1]
    calc _ < ∑ _m ∈ Finset.range (N+1), B := by
          refine Finset.sum_lt_sum_of_nonempty (by simp) fun m _ => ?_
          by_cases hm : y₃ < m ∧ (m:ℝ) < y₁
          · have h4 := hcon m hm.1.le hm.2.le
            refine lt_of_le_of_lt (b := NF P m * θ ^ m) ?_ ?_
            · unfold NF
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine le_trans (le_of_eq (Finset.sum_congr rfl fun S hS => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun _ => θ ^ m) (fun S hS => ?_) fun _ _ _ => by positivity)
              · rw [(Finset.mem_filter.mp hS).2]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
                exact ⟨hS.2, hS.1.1⟩
            · rw [hB, lt_div_iff₀ N0]; linarith
          · rw [Finset.sum_eq_zero]
            · positivity
            · intro S hS
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
              exact absurd (hS.2 ▸ hS.1.2) hm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have e : (N + 1) * B = ZF P θ / 2 := by rw [hB]; field_simp
  rw [e] at mid
  have cover : ZF P θ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ y₁ ≤ S.card), θ ^ S.card +
      ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ (S.card : ℝ) ≤ y₃), θ ^ S.card +
      ∑ S ∈ Finset.univ.filter (fun S : Finset E => P S ∧ y₃ < S.card ∧ (S.card : ℝ) < y₁), θ ^ S.card := by
    rw [ZF_filter]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have h0 : 0 < θ ^ S.card := pow_pos hθ _
    by_cases h1 : P S
    · by_cases h2 : y₁ ≤ S.card
      · simp only [h1, h2, true_and, ite_true]
        have : ∀ q : Prop, [Decidable q] → 0 ≤ (if q then θ ^ S.card else 0) := fun q _ => by split <;> positivity
        have a := this ((S.card : ℝ) ≤ y₃)
        have b := this (y₃ < S.card ∧ (S.card : ℝ) < y₁)
        linarith
      · by_cases h3 : (S.card : ℝ) ≤ y₃
        · simp only [h1, h2, h3, true_and, ite_true, ite_false]
          have : 0 ≤ (if y₃ < S.card ∧ (S.card : ℝ) < y₁ then θ ^ S.card else 0) := by split <;> positivity
          linarith
        · push Not at h2 h3
          simp [h1, h2, h3, not_le.mpr h2, not_le.mpr h3]
    · simp [h1]
  linarith

/-- Upper bound for the number of members of size `s`. -/
lemma NF_le (hθ : 0 ≤ θ) (s : ℕ) : NF P s * θ ^ s ≤ ZF P θ := by
  rw [ZF_filter]
  unfold NF
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun S hS => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun S : Finset E => θ ^ S.card) (fun S hS => ?_) fun _ _ _ => by positivity)
  · rw [(Finset.mem_filter.mp hS).2.1]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩

/-- Adding columns: the family is closed upwards. -/
lemma fill_count (up : ∀ S T, S ⊆ T → P S → P T) {m s : ℕ} (hms : m ≤ s) :
    NF P m * (Fintype.card E - m).choose (s - m) ≤ NF P s * s.choose m := by
  unfold NF
  refine Finset.card_mul_le_card_mul (r := fun S T => S ⊆ T) (fun S hS => ?_) fun T hT => ?_
  · obtain ⟨-, hS1, hS2⟩ := Finset.mem_filter.mp hS
    rw [← hS1, ← Finset.card_compl, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun U => S ∪ U) (fun U hU => ?_) fun U hU U' hU' h => ?_
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hU
      have hd : Disjoint S U := Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_compl.mp (hU.1 h2)) h1
      simp only [Finset.coe_filter, Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨⟨by rw [Finset.card_union_of_disjoint hd, hU.2, hS1]; omega, up _ _ Finset.subset_union_left hS2⟩,
        Finset.subset_union_left⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hU hU'
      have key : ∀ V : Finset E, V ⊆ Sᶜ → (S ∪ V) \ S = V := fun V hV => by
        rw [Finset.union_sdiff_left]
        exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_compl.mp (hV h1)) h2)
      have h' : S ∪ U = S ∪ U' := h
      rw [← key U hU.1, h', key U' hU'.1]
  · obtain ⟨-, hT1, -⟩ := Finset.mem_filter.mp hT
    rw [← hT1, ← Finset.card_powersetCard]
    refine Finset.card_le_card fun S hS => ?_
    simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.mem_powersetCard.mpr ⟨hS.2, hS.1.1⟩

end Covers
