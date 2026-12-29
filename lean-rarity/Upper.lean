/- SPDX-License-Identifier: Apache-2.0 -/
import Cone

/-! Upper bound for the number of all rational hypertrees, `log T ≤ s (log n - I_a + ε)`.
It is the limit of the finite bound `SignedSimplex.finite_bound`. -/
noncomputable section
namespace Rarity
open Real Filter Topology
open scoped Classical

theorem treeUpper {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log (treeCount n d) ≤ (slots n d : ℝ) * (log n - treeCost d + ε) := by
  have a3 : (3 : ℝ) ≤ (d : ℝ) + 1 := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                        linarith
  obtain ⟨m, m0, -, -, sup, -, -⟩ := optimizer a3
  have hcost : treeCost d = obj ((d : ℝ) + 1) m := by unfold treeCost; rw [sup]
  have a0 : 0 < (d : ℝ) + 1 := by linarith
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  have err : ∀ᶠ n : ℕ in atTop, m + m / ((d : ℝ) + 1) * d ≤ ε * ((n : ℝ) - d) := by
    filter_upwards [(nat.const_mul_atTop hε).eventually_ge_atTop
      (m + m / ((d : ℝ) + 1) * d + ε * d)] with n hn
    linarith
  filter_upwards [err, eventually_gt_atTop d] with n he hn
  have v : Fin n := ⟨0, by omega⟩
  have fb := SignedSimplex.finite_bound ℚ v d (by rw [Fintype.card_fin]; exact hn) m0
  simp only [Fintype.card_fin] at fb
  obtain ⟨h1, h2⟩ := fb
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have bv : ((n - d : ℕ) : ℝ) = (n : ℝ) - d := Nat.cast_sub hn.le
  have b0 : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - d)
  set b : ℝ := ((n - d : ℕ) : ℝ) with hb
  have u0 : 0 < m / b := div_pos m0 b0
  have em := one_sub_exp_pos m0
  have eu : 0 < 1 - exp (-m / b) := by rw [neg_div]; exact one_sub_exp_pos u0
  have T1 : (treeCount n d : ℝ) ≤ _ := le_trans (by exact_mod_cast h1) h2
  have sM : slots n d ≤ n.choose (d+1) := by
    unfold slots
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ]; omega
  -- `C(n, d+1) (d+1) = C(n-1, d) n`
  have abs : ((n.choose (d+1) : ℕ) : ℝ) * (d + 1) = slots n d * n := by
    unfold slots
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := Nat.add_one_mul_choose_eq k d
    rw [Nat.add_sub_cancel]
    have h : (((k + 1) * k.choose d : ℕ) : ℝ) = (((k+1).choose (d+1) * (d+1) : ℕ) : ℝ) := by rw [this]
    push_cast at h ⊢; linarith
  have T0 : (0 : ℝ) < treeCount n d := by
    have := collapsible_pos (n := n) (by omega) d
    exact_mod_cast this.trans_le (Finset.card_filter_le _ _)
  have l1 := log_le_log T0 T1
  rw [log_div (pow_pos (div_pos em eu) _).ne' (pow_pos (exp_pos _) _).ne', log_pow, log_pow, log_exp,
    log_div em.ne' eu.ne', Nat.cast_sub (show (n - 1).choose d ≤ n.choose (d+1) from sM)] at l1
  -- `log (1 - exp (-u)) ≥ log u - u`
  have l2 : log (m / b) - m / b ≤ log (1 - exp (-m / b)) := by
    rw [show log (m / b) - m / b = log (m / b / exp (m / b)) by
      rw [log_div u0.ne' (exp_pos _).ne', log_exp]]
    refine log_le_log (div_pos u0 (exp_pos _)) ?_
    rw [div_le_iff₀ (exp_pos _), sub_mul, ← exp_add, neg_div]
    simp only [neg_add_cancel, exp_zero, one_mul]
    linarith [add_one_le_exp (m / b)]
  rw [log_div m0.ne' b0.ne'] at l2
  have lb : log b ≤ log n := log_le_log b0 (by rw [bv]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have s0 : (0 : ℝ) ≤ slots n d := Nat.cast_nonneg _
  have M : ((n.choose (d+1) : ℕ) : ℝ) = slots n d * n / (d + 1) := by rw [← abs]; field_simp
  have key : (slots n d : ℝ) * (log (1 - exp (-m)) - log (1 - exp (-m / b))) -
      (((n.choose (d+1) : ℕ) : ℝ) - slots n d) * (-m / b) ≤
      slots n d * (log n - obj ((d : ℝ) + 1) m + ε) := by
    rw [M]
    have e : (slots n d : ℝ) * (log (1 - exp (-m)) - log (1 - exp (-m / b))) -
        (slots n d * n / (d + 1) - slots n d) * (-m / b) =
        slots n d * (log (1 - exp (-m)) - log (1 - exp (-m / b)) + m / (d + 1) * (n / b) - m / b) := by
      field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ s0
    rw [obj_eq m0]
    have small : m / b + m / (d + 1) * (n / b) - m / (d + 1) ≤ ε := by
      have : m / b + m / ((d : ℝ) + 1) * (n / b) - m / (d + 1) = (m + m / ((d : ℝ) + 1) * d) / b := by
        have : (n : ℝ) = b + d := by rw [bv]; ring
        rw [this]; field_simp; ring
      rw [this, div_le_iff₀ b0, bv]; exact he
    have : 0 < m / b := u0
    linarith
  rw [hcost]
  exact l1.trans key

/-- `I_3 > 0.1713`. -/
theorem treeCost_two_gt : 1713 / 10000 < treeCost 2 := by
  obtain ⟨l, l0, -, mx, sup, -, -⟩ := optimizer (a := 3) le_rfl
  have e : treeCost 2 = obj 3 l := by
    unfold treeCost
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, sup]
  rw [e]
  refine lt_of_lt_of_le ?_ (mx 2 (by norm_num))
  have b1 : exp 2 ≤ 73891 / 10000 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos (1 : ℝ)]
  have b2 : exp (838 / 1000) ≤ 2312 / 1000 := by
    refine (exp_bound' (n := 7) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have c1 : (73891 / 10000 : ℝ)⁻¹ ≤ exp (-2) := by
    rw [exp_neg]; exact inv_anti₀ (exp_pos _) b1
  have p := one_sub_exp_pos (m := 2) (by norm_num)
  have h : (838 : ℝ) / 1000 ≤ log (2 / (1 - exp (-2))) := by
    rw [le_log_iff_exp_le (div_pos (by norm_num) p), le_div_iff₀ p]
    calc _ ≤ (2312 / 1000 : ℝ) * (1 - (73891 / 10000 : ℝ)⁻¹) :=
          mul_le_mul b2 (by linarith) p.le (by norm_num)
      _ ≤ _ := by norm_num
  unfold obj
  linarith

end Rarity
