/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Simplex
import Covers.CoverCount
import Dense.Main

/-! Stages 1 and 2: hypertrees and matchable sets among the covers. -/
noncomputable section
namespace Covers
open Real Set Filter Topology Kalai
open scoped Classical

variable {n d : ℕ}

lemma card_NF {E : Type} [Fintype E] (P : Finset E → Prop) (s : ℕ) :
    Nat.card {S : Finset E // S.card = s ∧ P S} = NF P s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl

lemma prob_eq (A B : Finset (Face n (d+1)) → Prop) :
    prob n d A B = (NF (fun S => A S ∧ B S) ((n-1).choose d) : ℝ) / NF A ((n-1).choose d) := by
  unfold prob; rw [card_NF, card_NF]

lemma NF_mono {E : Type} [Fintype E] {P Q : Finset E → Prop} {s : ℕ} (h : ∀ S, S.card = s → P S → Q S) :
    NF P s ≤ NF Q s := by
  refine Finset.card_le_card fun S hS => ?_
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hS
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h S h1 h2⟩

/-- Every hypertree counted in lean-rarity lies in the class `P`. -/
lemma tree_le_NF (hn : 0 < n) {P : Finset (Face n (d+1)) → Prop}
    (h : ∀ S, SignedSimplex.IsTree ℚ d S → P S) : Rarity.treeCount n d ≤ NF P ((n-1).choose d) := by
  refine Finset.card_le_card fun S hS => ?_
  have ht : SignedSimplex.IsTree ℚ d S := (Finset.mem_filter.mp hS).2
  have hc := ((SignedSimplex.tree_iff ℚ (⟨0, hn⟩ : Fin n) d S).mp ht).2
  rw [Fintype.card_fin] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h S ht⟩

/-! ### Sizes -/

lemma slots_le : (n-1).choose d ≤ n.choose d := Nat.choose_le_choose d (Nat.sub_le n 1)

/-- `D - s = d D / n`. -/
lemma slots_gap (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((n.choose d : ℕ) : ℝ) - ((n-1).choose d : ℕ) = d / n * (n.choose d : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := Nat.add_one_mul_choose_eq m k
  have h2 : (m+1).choose (k+1) = m.choose k + m.choose (k+1) := Nat.choose_succ_succ m k
  have h1' : ((m:ℝ) + 1) * (m.choose k : ℕ) = ((m+1).choose (k+1) : ℕ) * ((k:ℝ) + 1) := by exact_mod_cast h1
  have h2' : (((m+1).choose (k+1) : ℕ) : ℝ) = (m.choose k : ℕ) + (m.choose (k+1) : ℕ) := by exact_mod_cast h2
  rw [Nat.add_sub_cancel]
  have m0 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  push_cast
  field_simp
  linear_combination h1' + ((m:ℝ)+1) * h2'

lemma gap_small (hd : 1 ≤ d) {ζ : ℝ} (hζ : 0 < ζ) : ∀ᶠ n : ℕ in atTop,
    ((n.choose d : ℕ) : ℝ) - ((n-1).choose d : ℕ) ≤ ζ * (n.choose d : ℕ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (d / ζ)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  rw [slots_gap hd (by omega)]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  rw [div_le_iff₀ n0]
  have := (div_le_iff₀ hζ).mp (hN.trans h)
  linarith

/-! ### The constants -/

lemma I_eq : Kalai.I d = Rarity.treeCost d := rfl

lemma FF_zero (p : ℝ) : FF d 0 p = F₀ d p := by simp [FF, F₀]
lemma FF_one (p : ℝ) : FF d 1 p = F₁ d p := by simp [FF, F₀, F₁]

lemma obj_le_I (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) : log (m / (1 - exp (-m))) - m / (d+1) ≤ Kalai.I d := by
  have a3 : (3:ℝ) ≤ (d:ℝ) + 1 := by have : (2:ℝ) ≤ d := by exact_mod_cast hd
                                    linarith
  obtain ⟨l, -, -, mx, sup, -, -⟩ := Rarity.optimizer a3
  rw [I_eq]
  unfold Rarity.treeCost
  rw [sup]
  exact mx m hm

lemma I_pos (hd : 2 ≤ d) : 0 < Kalai.I d := by
  have a3 : (3:ℝ) ≤ (d:ℝ) + 1 := by have : (2:ℝ) ≤ d := by exact_mod_cast hd
                                    linarith
  have h1 := Rarity.obj_one a3
  have h2 := obj_le_I hd one_pos
  unfold Rarity.obj at h1
  linarith

lemma gamma_min {F : ℕ → ℝ → ℝ} {q : ℝ} (h : UniqueMin F d q) : gamma F d = 1 - log (d+1) + F d q := by
  unfold gamma
  congr 1
  refine IsLeast.csInf_eq ⟨⟨q, ⟨h.1, h.2.1.le⟩, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  by_cases hpq : p = q
  · rw [hpq]
  · exact (h.2.2 p hp.1 hp.2 hpq).le

/-- `I + γ₀ ≥ d (-p₀ - log (1 - p₀)) > 0`. -/
lemma cover_const (hd : 2 ≤ d) {q : ℝ} (h : UniqueMin F₀ d q) (mq : mu d 0 q = 1) :
    d * (-q - log (1 - q)) ≤ Kalai.I d + gamma F₀ d ∧ 0 < d * (-q - log (1 - q)) := by
  have q0 := h.1
  have q1 : q < 1 := by linarith [h.2.1]
  have e : 1 - q ≠ 0 := by linarith
  have d1 : (d:ℝ) + 1 ≠ 0 := by positivity
  have ht : -log q = (d+1) * (1 - q) := by
    unfold mu at mq
    rw [zero_mul, zero_mul, sub_zero, mul_one, mul_one, div_eq_one_iff_eq (mul_ne_zero d1 e)] at mq
    exact mq
  have t0 : 0 < -log q := by linarith [log_neg q0 q1]
  constructor
  · have h1 := obj_le_I hd t0
    rw [neg_neg, exp_log q0, ht] at h1
    have h2 : (d+1) * (1 - q) / (1 - q) = (d:ℝ) + 1 := by field_simp
    have h3 : (d+1) * (1 - q) / ((d:ℝ)+1) = 1 - q := by field_simp
    rw [h2, h3] at h1
    rw [gamma_min h]
    unfold F₀
    have h4 : q * log q / (1 - q) = -(q * (d+1)) := by
      rw [show log q = -((d+1) * (1 - q)) by linarith]; field_simp
    rw [h4]
    linarith
  · have h1 : log (1 - q) < 1 - q - 1 := log_lt_sub_one_of_pos (by linarith) (by linarith)
    have d0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact mul_pos d0 (by linarith)

/-! ### From counts to probabilities -/

/-- Numerators between the number of trees and the number of matchable sets, over a class of
known size. -/
theorem decay_of (hd : 2 ≤ d) (A B : ∀ n, Finset (Face n (d+1)) → Prop) (g : ℝ)
    (h1 : ∀ n S, d < n → SignedSimplex.IsTree ℚ d S → A n S ∧ B n S)
    (h2 : ∀ n S, d < n → B n S → Kalai.Matched S)
    (h3 : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, 0 < NF (A n) ((n-1).choose d) ∧
      |log (NF (A n) ((n-1).choose d)) - (((n-1).choose d : ℕ) * log (n - d : ℕ) + g * (n.choose d : ℕ))| ≤
        ε * (n.choose d : ℕ)) :
    Decays d (fun n => prob n d (A n) (B n)) (Kalai.I d + g) := by
  intro ε hε
  obtain ⟨ζ, z0, b₀, H⟩ := matched_upper hd (show 0 < ε/2 by linarith)
  have big : ∀ᶠ n : ℕ in atTop, Rarity.treeCost d + ε/2 < log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  refine eventually_atTop.mp ?_
  filter_upwards [h3 (ε/2) (by linarith), Dense.treeLower d hd (ε/2) (by linarith),
    gap_small (d := d) (by omega) z0, eventually_ge_atTop (b₀ + d + 1), big] with n hden htree hgap hn hbig
  obtain ⟨den0, hden⟩ := hden
  have hn0 : 0 < n := by omega
  have hdn : d < n := by omega
  unfold Rarity.slots at htree
  have ep : (((n-1).choose d : ℕ) : ℝ) ≤ (n.choose d : ℕ) := by exact_mod_cast slots_le
  have es0 : (0:ℝ) < ((n-1).choose d : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ n - 1)
  have lowle := tree_le_NF (d := d) hn0 (P := fun S => A n S ∧ B n S) fun S hS => h1 n S hdn hS
  have uple : NF (fun S => A n S ∧ B n S) ((n-1).choose d) ≤ NF (Matched (simplex n d)) ((n-1).choose d) :=
    NF_mono fun S _ h => (matched_iff S).mp (h2 n S hdn h.2)
  have T0 : (0:ℝ) < Rarity.treeCount n d := by
    have h5 : 0 < log (Rarity.treeCount n d) :=
      lt_of_lt_of_le (mul_pos es0 (by linarith)) htree
    by_contra h6
    have h7 : (Rarity.treeCount n d : ℝ) = 0 := le_antisymm (not_lt.mp h6) (Nat.cast_nonneg _)
    rw [h7, log_zero] at h5
    exact lt_irrefl _ h5
  have N1 : (0:ℝ) < NF (fun S => A n S ∧ B n S) ((n-1).choose d) :=
    T0.trans_le (by exact_mod_cast lowle)
  have N2 : (0:ℝ) < NF (A n) ((n-1).choose d) := by exact_mod_cast den0
  have hup := H (n-d) (by omega) _ _ (simplex n d) ((n-1).choose d) (by rw [card_face]; exact slots_le)
    (by rw [card_face]; exact hgap) (lt_of_lt_of_le (by exact_mod_cast N1) uple)
  rw [card_face, ← I_eq] at hup
  rw [← I_eq] at htree
  have l1 := log_le_log T0 (show (Rarity.treeCount n d : ℝ) ≤ NF (fun S => A n S ∧ B n S) ((n-1).choose d) by
    exact_mod_cast lowle)
  have l2 := log_le_log N1 (show (NF (fun S => A n S ∧ B n S) ((n-1).choose d) : ℝ) ≤
    NF (Matched (simplex n d)) ((n-1).choose d) by exact_mod_cast uple)
  have lb : log ((n - d : ℕ) : ℝ) ≤ log n := log_le_log (by exact_mod_cast (by omega : 0 < n - d))
    (by exact_mod_cast Nat.sub_le n d)
  have low : (((n-1).choose d : ℕ) : ℝ) * log ((n - d : ℕ) : ℝ) - (Kalai.I d + ε/2) * (n.choose d : ℕ) ≤
      log (NF (fun S => A n S ∧ B n S) ((n-1).choose d)) := by
    have k1 := mul_le_mul_of_nonneg_left lb es0.le
    have k2 := mul_le_mul_of_nonneg_right ep (show 0 ≤ Kalai.I d + ε/2 by linarith [I_pos hd])
    linarith
  rw [abs_le] at hden
  rw [prob_eq, ← exp_log N1, ← exp_log N2, ← exp_sub]
  constructor <;> refine exp_le_exp.mpr ?_ <;> linarith

/-- The point `p₀` and the number of covers of the simplicial host. -/
theorem cover_class (hd : 2 ≤ d) : ∃ q, UniqueMin F₀ d q ∧ mu d 0 q = 1 ∧ ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    0 < NF (Kalai.Covers (n := n) (d := d)) ((n-1).choose d) ∧
      |log (NF (Kalai.Covers (n := n) (d := d)) ((n-1).choose d)) -
        (((n-1).choose d : ℕ) * log (n - d : ℕ) + gamma F₀ d * (n.choose d : ℕ))| ≤ ε * (n.choose d : ℕ) := by
  obtain ⟨q, hi, q0, qh, hh, mq, mn, near⟩ := exists_range (σ := 0) hd le_rfl zero_le_one
  have um : UniqueMin F₀ d q := ⟨q0, by linarith, fun p h1 h2 h3 => by
    have := mn p ⟨h1, h2⟩ h3
    rwa [FF_zero, FF_zero] at this⟩
  refine ⟨q, um, mq, fun ε hε => ?_⟩
  obtain ⟨ζ, z0, b₀, H⟩ := cover_count hd q0 qh hh mq near hε
  filter_upwards [gap_small (d := d) (by omega) z0, eventually_ge_atTop (b₀ + d + 1)] with n hgap hn
  have ep : (((n-1).choose d : ℕ) : ℝ) ≤ (n.choose d : ℕ) := by exact_mod_cast slots_le
  have key := H (n-d) (by omega) _ _ (simplex n d) ((n-1).choose d) (by
    rw [card_face, abs_sub_comm, abs_of_nonneg (by linarith)]; exact hgap)
  have e : NF (Kalai.Covers (n := n) (d := d)) ((n-1).choose d) = NF (Cov (simplex n d) ∅) ((n-1).choose d) :=
    le_antisymm (NF_mono fun S _ h => (covers_iff S).mp h) (NF_mono fun S _ h => (covers_iff S).mpr h)
  rw [e, gamma_min um, ← FF_zero]
  rw [card_face] at key
  exact key

/-- Stage 2. -/
theorem coverRate : CoverRate := by
  intro d hd
  obtain ⟨q, um, mq, h⟩ := cover_class hd
  obtain ⟨c1, c2⟩ := cover_const hd um mq
  refine ⟨⟨q, um, c1, c2⟩, ?_, ?_⟩
  · exact decay_of hd (fun _ => Kalai.Covers) (fun _ => Kalai.Hypertree) _
      (fun n S hn hS => ⟨tree_covers hn hS, (hypertree_iff (by omega) S).mpr hS⟩)
      (fun n S hn hS => tree_matched (by omega) ((hypertree_iff (by omega) S).mp hS)) h
  · exact decay_of hd (fun _ => Kalai.Covers) (fun _ => Kalai.Matched) _
      (fun n S hn hS => ⟨tree_covers hn hS, tree_matched (by omega) hS⟩) (fun n S hn hS => hS) h

/-- Stage 1. -/
theorem rare : Rare := by
  intro d hd
  obtain ⟨⟨q, -, c1, c2⟩, h, -⟩ := coverRate d hd
  have c0 : 0 < Kalai.I d + gamma F₀ d := lt_of_lt_of_le c2 c1
  refine ⟨(Kalai.I d + gamma F₀ d) / 2, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := h ((Kalai.I d + gamma F₀ d) / 2) (by positivity)
  refine ⟨N, fun n hn => (hN n hn).2.trans (le_of_eq ?_)⟩
  congr 1; ring

end Covers
