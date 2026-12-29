/- SPDX-License-Identifier: Apache-2.0 -/
import Boundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Definitions shared by the numerator (collapse) and the denominator (treecount).
`TreeLower d` is the only statement about all hypertrees which the ratio needs. -/
noncomputable section
namespace Rarity
open Real Set Filter

/-- Number of labelled rational hypertrees of dimension `d` on `Fin n`. -/
def treeCount (n d : ℕ) : ℕ := (SignedSimplex.trees ℚ (Fin n) d).card

/-- Number of facets of a hypertree. -/
def slots (n d : ℕ) : ℕ := (n - 1).choose d

/-- The one-variable objective, with `a = d + 1`. -/
def obj (a m : ℝ) : ℝ := log (m / (1 - exp (-m))) - m / a

/-- The constant `I_a = max_{m > 0} (log (m / (1 - e^{-m})) - m / a)`, `a = d + 1`. -/
def treeCost (d : ℕ) : ℝ := sSup (obj ((d : ℝ) + 1) '' Ioi 0)

/-- Interface for the denominator: `log T ≥ s (log n - I_a - o(1))`. -/
def TreeLower (d : ℕ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  (slots n d : ℝ) * (log n - treeCost d - ε) ≤ log (treeCount n d)

lemma one_sub_exp_pos {m : ℝ} (hm : 0 < m) : 0 < 1 - exp (-m) := by
  have : exp (-m) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
  linarith

lemma obj_eq {a m : ℝ} (hm : 0 < m) :
    obj a m = log m - log (1 - exp (-m)) - m / a := by
  rw [obj, log_div hm.ne' (one_sub_exp_pos hm).ne']

/-- Beyond `a` the objective is at most its value at `a`. -/
lemma obj_le_right {a m : ℝ} (ha : 0 < a) (hm : a ≤ m) : obj a m ≤ obj a a := by
  have hm0 := ha.trans_le hm
  rw [obj_eq hm0, obj_eq ha]
  have h1 : log (1 - exp (-a)) ≤ log (1 - exp (-m)) :=
    log_le_log (one_sub_exp_pos ha) (by
      have : exp (-m) ≤ exp (-a) := exp_le_exp.mpr (by linarith)
      linarith)
  have h2 : log m - log a ≤ m / a - 1 := by
    rw [← log_div hm0.ne' ha.ne']
    exact log_le_sub_one_of_pos (div_pos hm0 ha)
  have : a / a = 1 := div_self ha.ne'
  linarith

/-- `m / (1 - e^{-m}) ≤ 1 + m`. -/
lemma tilt_le {m : ℝ} (hm : 0 < m) : m / (1 - exp (-m)) ≤ 1 + m := by
  rw [div_le_iff₀ (one_sub_exp_pos hm)]
  have h : exp (-m) * (1 + m) ≤ 1 := by
    have := add_one_le_exp m
    calc _ ≤ exp (-m) * exp m := by gcongr; linarith
      _ = 1 := by rw [← exp_add]; simp
  nlinarith

lemma obj_le_left {a m : ℝ} (ha : 0 < a) (hm : 0 < m) : obj a m ≤ m := by
  have h1 : log (m / (1 - exp (-m))) ≤ log (1 + m) :=
    log_le_log (div_pos hm (one_sub_exp_pos hm)) (tilt_le hm)
  have h2 : log (1 + m) ≤ 1 + m - 1 := log_le_sub_one_of_pos (by linarith)
  have : 0 ≤ m / a := by positivity
  unfold obj
  linarith

lemma obj_one {a : ℝ} (ha : 3 ≤ a) : 1 / 8 ≤ obj a 1 := by
  have h1 : 0 < 1 - exp (-1 : ℝ) := one_sub_exp_pos one_pos
  have h2 : (1 : ℝ) / a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) ha
  have h3 : (11 : ℝ) / 24 ≤ -log (1 - exp (-1)) := by
    have he : (0.3678 : ℝ) < exp (-1) := by
      rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos 1)]
      exact exp_one_lt_d9.trans (by norm_num)
    have h4 := log_le_log h1 (show 1 - exp (-1 : ℝ) ≤ 0.6322 by linarith)
    have h5 : log (0.6322 : ℝ) ≤ -(11 / 24) := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := Real.one_sub_le_exp_neg (11 / 24 : ℝ)
      have h6 : exp (-(11 / 24 : ℝ)) = (exp (-(11 / 192 : ℝ))) ^ 8 := by
        rw [← exp_natCast_mul]; norm_num
      have h7 : (1 - 11 / 192 + (11/192)^2/2 - (11/192)^3/6 : ℝ) ≤ exp (-(11 / 192 : ℝ)) := by
        have := Real.exp_bound' (x := 11/192) (by norm_num) (by norm_num) (n := 4) (by norm_num)
        rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
        refine this.trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [h6]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h7 8)
      norm_num
    linarith
  rw [obj_eq one_pos]
  simp only [log_one]
  linarith

/-- The maximum is attained at some `lam < a` where the tilt `K = lam / (1 - e^{-lam})`
equals `1 + (a - 1) lam / a < a`. -/
theorem optimizer {a : ℝ} (ha : 3 ≤ a) : ∃ lam, 0 < lam ∧ lam < a ∧
    (∀ m, 0 < m → obj a m ≤ obj a lam) ∧ sSup (obj a '' Ioi 0) = obj a lam ∧
    lam / (1 - exp (-lam)) = 1 + (a - 1) * (lam / a) ∧ lam / (1 - exp (-lam)) < a := by
  have ha0 : 0 < a := by linarith
  have cont : ContinuousOn (obj a) (Icc (1/8) a) := by
    unfold obj
    refine ContinuousOn.sub (ContinuousOn.log ?_ ?_) (continuous_id.div_const a).continuousOn
    · refine ContinuousOn.div continuousOn_id
        (continuous_const.sub (continuous_exp.comp continuous_neg)).continuousOn ?_
      intro x hx
      exact (one_sub_exp_pos (by linarith [hx.1])).ne'
    · intro x hx
      have : 0 < x := by linarith [hx.1]
      exact (div_pos this (one_sub_exp_pos this)).ne'
  obtain ⟨l, hl, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : (1:ℝ)/8 ≤ a)) cont
  have l0 : 0 < l := by linarith [hl.1]
  have one : obj a 1 ≤ obj a l := hmax ⟨by norm_num, by linarith⟩
  have all : ∀ m, 0 < m → obj a m ≤ obj a l := by
    intro m hm
    rcases le_total m (1/8) with h | h
    · linarith [obj_le_left ha0 hm, obj_one ha]
    rcases le_total m a with h' | h'
    · exact hmax ⟨h, h'⟩
    · exact (obj_le_right ha0 h').trans (hmax ⟨by linarith, le_rfl⟩)
  have sup : sSup (obj a '' Ioi 0) = obj a l := by
    apply IsGreatest.csSup_eq
    refine ⟨mem_image_of_mem _ l0, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact all m hm
  have loc : IsLocalMax (fun m => log m - log (1 - exp (-m)) - m / a) l := by
    filter_upwards [lt_mem_nhds l0] with m hm
    rw [← obj_eq hm, ← obj_eq l0]
    exact all m hm
  have hp := one_sub_exp_pos l0
  have der : HasDerivAt (fun m => log m - log (1 - exp (-m)) - m / a)
      (l⁻¹ - exp (-l) / (1 - exp (-l)) - 1 / a) l := by
    have h1 : HasDerivAt (fun m : ℝ => 1 - exp (-m)) (exp (-l)) l := by
      have := ((hasDerivAt_neg l).exp).const_sub 1
      simpa using this
    exact ((hasDerivAt_log l0.ne').sub (h1.log hp.ne')).sub ((hasDerivAt_id l).div_const a)
  have zero := loc.hasDerivAt_eq_zero der
  have K : l / (1 - exp (-l)) = 1 + (a - 1) * (l / a) := by
    have hne := hp.ne'
    have hl0 := l0.ne'
    field_simp at zero ⊢
    linear_combination (-1 : ℝ) * zero
  have la : l < a := by
    have hlt : (1 : ℝ) / a < l⁻¹ := by
      have : 0 < exp (-l) / (1 - exp (-l)) := by positivity
      linarith
    rw [one_div] at hlt
    exact (inv_lt_inv₀ ha0 l0).mp hlt
  refine ⟨l, l0, la, all, sup, K, ?_⟩
  rw [K]
  have : l / a < 1 := (div_lt_one ha0).mpr la
  nlinarith

end Rarity
