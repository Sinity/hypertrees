/- Independent statement check for the d = 2 bound with 3 - 4 log 2. Audit file, not a new result.
   T, C and the hypertree and collapse definitions are those of Align.lean, written from the paper. T n 1 and C n 1 are dimension two. -/
import Align
open Filter
noncomputable section
namespace Audit

/-- I_3 of the paper, written out. -/
def I3 : ℝ := sSup ((fun m : ℝ => Real.log (m / (1 - Real.exp (-m))) - m / 3) '' Set.Ioi 0)

theorem I3_eq : I3 = Rarity.treeCost 2 := by
  have h := cost 2 le_rfl
  rw [show (((2:ℕ):ℝ) + 1) = 3 by norm_num] at h
  exact h.csSup_eq

theorem I3_max : IsGreatest
    ((fun m : ℝ => Real.log (m / (1 - Real.exp (-m))) - m / 3) '' Set.Ioi 0) I3 := by
  have h := cost 2 le_rfl
  rw [show (((2:ℕ):ℝ) + 1) = 3 by norm_num] at h
  rwa [I3_eq]

lemma s_pos {n : ℕ} (hn : 3 ≤ n) : (0:ℝ) < ((n-1).choose 2 : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1)

/-- limsup s⁻¹ log (C/T) ≤ -(3 - 4 log 2 - I_3) in dimension two. -/
theorem ratio_two : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    (1 / ((n-1).choose 2 : ℝ)) * Real.log ((C n 1 : ℝ) / T n 1) ≤ -(3 - 4 * Real.log 2 - I3) + ε := by
  intro ε hε
  filter_upwards [Rarity.linial_peled_two hε, eventually_ge_atTop 3] with n h hn
  obtain ⟨c0, ct⟩ := (printed 1 le_rfl).1 n (by omega)
  have t0 : (0:ℝ) < T n 1 := by exact_mod_cast c0.trans_le ct
  have c0' : (0:ℝ) < C n 1 := by exact_mod_cast c0
  have h' : (C n 1 : ℝ) ≤
      Real.exp (-(((n-1).choose 2 : ℝ) * (3 - 4 * Real.log 2 - I3 - ε))) * T n 1 := by
    rw [C_eq, T_eq, I3_eq]; exact h
  have l := Real.log_le_log (div_pos c0' t0) ((div_le_iff₀ t0).mpr h')
  rw [Real.log_exp] at l
  rw [one_div, inv_mul_le_iff₀ (s_pos hn)]
  exact l.trans (le_of_eq (by ring))

/-- limsup (s⁻¹ log C - log n) ≤ -(3 - 4 log 2) in dimension two. -/
theorem upper_two : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    (1 / ((n-1).choose 2 : ℝ)) * Real.log (C n 1) - Real.log n ≤ -(3 - 4 * Real.log 2) + ε := by
  intro ε hε
  filter_upwards [Rarity.Two.collapsible_upper_two hε, eventually_ge_atTop 3] with n h hn
  have c0 : (0:ℝ) < C n 1 := by exact_mod_cast ((printed 1 le_rfl).1 n (by omega)).1
  have h' : (C n 1 : ℝ) ≤ Real.exp (((n-1).choose 2 : ℝ) * (Real.log n - (3 - 4 * Real.log 2) + ε)) := by
    rw [C_eq]; exact h
  have l := Real.log_le_log c0 h'
  rw [Real.log_exp] at l
  have := (inv_mul_le_iff₀ (s_pos hn)).mpr l
  rw [one_div]; linarith

/-- What this says about J_2: if Theorem 1 of the paper holds with constant J, then J ≥ 3 - 4 log 2.
    Theorem 1 is the hypothesis `rate`. It is not proved in Lean. -/
theorem J_two (J : ℝ) (rate : Tendsto (fun n : ℕ =>
    (1 / ((n-1).choose 2 : ℝ)) * Real.log (C n 1) - Real.log n) atTop (nhds (-J))) :
    3 - 4 * Real.log 2 ≤ J := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := le_of_tendsto rate (upper_two ε hε)
  linarith

/-- Explicit probability bound. -/
theorem explicit_two : ∀ᶠ n : ℕ in atTop,
    (C n 1 : ℝ) / T n 1 ≤ Real.exp (-(((n-1).choose 2 : ℝ) / 30)) := by
  filter_upwards [Rarity.linial_peled_two_explicit, eventually_ge_atTop 1] with n h hn
  obtain ⟨c0, ct⟩ := (printed 1 le_rfl).1 n hn
  have t0 : (0:ℝ) < T n 1 := by exact_mod_cast c0.trans_le ct
  refine (div_le_iff₀ t0).mpr ?_
  rw [C_eq, T_eq]; exact h

/-- The new saving is larger than gamma_2, so the general theorem at d = 2 is implied. -/
theorem sharper : (3/2 * Real.log 3 - 13/9) * (2/9:ℝ)^2 < 1/30 ∧ 1/30 < 3 - 4 * Real.log 2 - I3 ∧
    (0.2274:ℝ) < 3 - 4 * Real.log 2 := by
  refine ⟨Rarity.gamma_two_lt, I3_eq ▸ Rarity.saving_two, ?_⟩
  linarith [Real.log_two_lt_d9]

/- The reviewed general statements, unchanged. -/
example {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ((Rarity.collapsibleTrees n d).card : ℝ) ≤
      Real.exp (-((((n-1).choose d : ℕ) : ℝ) * ((3/2 * Real.log 3 - 13/9) * (2/9)^d - ε))) * Rarity.treeCount n d :=
  Rarity.linial_peled hd hε
example {d : ℕ} (hd : 2 ≤ d) : ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ((Rarity.collapsibleTrees n d).card : ℝ) ≤ Real.exp (-(c * (n:ℝ)^d)) * Rarity.treeCount n d :=
  Rarity.linial_peled_power hd

end Audit
#print axioms Audit.I3_max
#print axioms Audit.ratio_two
#print axioms Audit.upper_two
#print axioms Audit.J_two
#print axioms Audit.explicit_two
#print axioms Audit.sharper
#print axioms Rarity.linial_peled_two
#print axioms Rarity.linial_peled_two_explicit
#print axioms Rarity.Two.collapsible_upper_two
#print axioms Rarity.linial_peled
#print axioms Rarity.linial_peled_power
