/- SPDX-License-Identifier: Apache-2.0 -/
import Numerator

/-! Collapsible hypertrees are exponentially rare.

`collapsible_upper` is unconditional. `rarity` and `rarity_power` use the lower
bound `TreeLower d` for the number of all hypertrees, which is a hypothesis here. -/
noncomputable section
namespace Rarity
open Finset Filter
open scoped Classical Topology

/-- Repeated removal of a facet which contains a `d`-set lying in no other remaining
facet, until no facet is left. -/
inductive Collapses {V : Type} [DecidableEq V] (d : ℕ) : Finset (Finset V) → Prop
  | empty : Collapses d ∅
  | step {B : Finset (Finset V)} {e r : Finset V} : e ∈ B → r ⊆ e → r.card = d →
      (∀ f ∈ B, r ⊆ f → f = e) → Collapses d (B.erase e) → Collapses d B

/-- Labelled rational hypertrees of dimension `d` on `Fin n` which are `d`-collapsible. -/
def collapsibleTrees (n d : ℕ) : Finset (Finset (HallCount.Faces (Fin n) (d+1))) :=
  (SignedSimplex.trees ℚ (Fin n) d).filter fun S => Collapses d (S.map (Function.Embedding.subtype _))

/-- The additional exponential loss of collapsible hypertrees. -/
def gamma (d : ℕ) : ℝ := (3 / 2 * Real.log 3 - 13 / 9) * (2 / 9) ^ d

lemma peel_touch {I E : Type} [DecidableEq I] [DecidableEq E] {H : I → E → Prop}
    {S : Finset I} {B : Finset E} (h : Collapse.Peel H S B) : ∀ i ∈ S, ∃ e ∈ B, H i e := by
  induction h with
  | nil => simp
  | @cons S B i e _ he _ _ ih =>
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨e, mem_insert_self _ _, he⟩
    · obtain ⟨f, hf, h⟩ := ih j hj
      exact ⟨f, mem_insert_of_mem hf, h⟩

lemma collapses_peel {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {B : Finset (Finset V)}
    (h : Collapses d B) : ∃ S, Collapse.Peel (Collapse.inc (V := V) (d := d)) S B := by
  induction h with
  | empty => exact ⟨∅, .nil⟩
  | @step B e r he hr hc free _ ih =>
    obtain ⟨S, hS⟩ := ih
    let i : Collapse.Ridge V d := ⟨r, mem_powersetCard.mpr ⟨subset_univ _, hc⟩⟩
    have none : ∀ f ∈ B.erase e, ¬ Collapse.inc i f := by
      intro f hf hi
      exact (mem_erase.mp hf).1 (free f (mem_erase.mp hf).2 hi)
    have hi : i ∉ S := by
      intro hi
      obtain ⟨f, hf, h⟩ := peel_touch hS i hi
      exact none f hf h
    refine ⟨insert i S, ?_⟩
    have := Collapse.Peel.cons (H := Collapse.inc (V := V) (d := d)) hi
      (show Collapse.inc i e from hr) none hS
    rwa [insert_erase he] at this

lemma collapsible_le {n d : ℕ} (hn : 1 ≤ n) :
    (collapsibleTrees n d).card ≤ collapseCount n d := by
  have v : Fin n := ⟨0, hn⟩
  unfold collapseCount
  refine card_le_card_of_injOn (fun S => S.map (Function.Embedding.subtype _)) ?_
    (fun _ _ _ _ h => map_injective _ h)
  intro S hS
  obtain ⟨ht, hc⟩ := mem_filter.mp (mem_coe.mp hS)
  have ht' := (SignedSimplex.tree_iff ℚ v d S).mp (mem_filter.mp ht).2
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, collapses_peel hc⟩)
  · intro e he
    obtain ⟨f, -, rfl⟩ := mem_map.mp he
    exact f.2
  · rw [card_map, ht'.2, Fintype.card_fin, slots]

lemma log_three_bound : (1099 : ℝ) / 1000 - 1 / 1000 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : Real.exp ((1099 : ℝ) / 1000 - 1 / 1000) = Real.exp (549 / 4000) ^ 8 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h2 := Real.exp_bound' (x := 549/4000) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  rw [h]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le h2 8).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem gamma_gt (d : ℕ) : 1 / 5 * (2 / 9 : ℝ) ^ d < gamma d := by
  unfold gamma
  have := log_three_bound
  gcongr
  linarith

theorem gamma_pos (d : ℕ) : 0 < gamma d := lt_trans (by positivity) (gamma_gt d)

/-- **Unconditional upper bound.** Collapsible hypertrees fall short of the exponential
rate `log n - I_a` by at least `gamma d`, in every fixed dimension `d ≥ 2`. -/
theorem collapsible_upper {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((collapsibleTrees n d).card : ℝ) ≤
      Real.exp ((slots n d : ℝ) * (Real.log n - treeCost d - gamma d + ε)) := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 1 := ⟨d - 1, by omega⟩
  have hp : 1 ≤ p := by omega
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨l, l0, -, -, sup, -, K⟩ := optimizer (a := (p : ℝ) + 2) (by linarith)
  have a0 : (0 : ℝ) < (p : ℝ) + 2 := by linarith
  have cost : treeCost (p+1) = obj ((p : ℝ) + 2) l := by
    unfold treeCost
    have e : (((p + 1 : ℕ) : ℝ) + 1) = (p : ℝ) + 2 := by push_cast; ring
    rw [e, sup]
  have L := log_three_bound
  have L2 : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)
    linarith
  -- the choice of parameters
  set q : ℝ := 2 * ((p : ℝ) + 2) with hq
  have q0 : 0 < q := by positivity
  set κ : ℝ := Real.log 3 / q with hκ
  have qκ : q * κ = Real.log 3 := by rw [hκ]; field_simp
  have psi3 : psi (q * κ) = 2 - Real.log 3 := by
    rw [qκ, psi, Real.exp_log (by norm_num)]; ring
  have half : tilt l / q ≤ 1 / 2 := by
    rw [div_le_iff₀ q0, hq]
    have : tilt l < (p : ℝ) + 2 := K
    linarith
  have β1 : 3 / 2 * Real.log 3 - 1 ≤ q * κ - tilt l / q * psi (q * κ) := by
    have h := mul_le_mul_of_nonneg_right half (by linarith : 0 ≤ 2 - Real.log 3)
    rw [psi3, qκ]
    linarith
  filter_upwards [numerator hp l0 q0 (div_nonneg (by linarith) q0.le : 0 ≤ κ)
    (by norm_num : (0:ℝ) < 2/9) (by norm_num) (by linarith) hε, eventually_ge_atTop 1]
    with n h hn
  refine (Nat.cast_le.mpr (collapsible_le hn)).trans (h.trans (Real.exp_le_exp.mpr ?_))
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [cost]
  have e : q * (2/9 : ℝ) ^ (p+2) / (p+2) = 4 / 9 * (2/9) ^ (p+1) := by
    rw [hq]; field_simp; ring
  have h2 := mul_le_mul_of_nonneg_right β1 (by positivity : (0:ℝ) ≤ (2/9) ^ (p+1))
  rw [e, gamma]
  linarith

/-- The ratio, for any lower bound on the number of hypertrees with loss `δ`. -/
theorem ratio {d : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (lower : ∀ᶠ n : ℕ in atTop,
      (slots n d : ℝ) * (Real.log n - treeCost d - δ) ≤ Real.log (treeCount n d))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ((collapsibleTrees n d).card : ℝ) ≤
        Real.exp (-((slots n d : ℝ) * (gamma d - δ - ε))) * treeCount n d := by
  filter_upwards [collapsible_upper hd hε, lower] with n h1 h2
  rcases Nat.eq_zero_or_pos (treeCount n d) with h | h
  · have : (collapsibleTrees n d).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans h.le)
    rw [this, h]; simp
  · have T0 : (0 : ℝ) < treeCount n d := by exact_mod_cast h
    calc _ ≤ _ := h1
      _ = Real.exp (-((slots n d : ℝ) * (gamma d - δ - ε))) *
          Real.exp ((slots n d : ℝ) * (Real.log n - treeCost d - δ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← Real.exp_log T0]
          exact Real.exp_le_exp.mpr h2

/-- Linial–Peled rarity, from the asymptotic lower bound for all hypertrees. -/
theorem rarity {d : ℕ} (hd : 2 ≤ d) (lower : TreeLower d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((collapsibleTrees n d).card : ℝ) ≤
      Real.exp (-((slots n d : ℝ) * (gamma d - ε))) * treeCount n d := by
  filter_upwards [ratio hd (lower (ε/2) (half_pos hε)) (half_pos hε)] with n h
  refine h.trans (le_of_eq ?_)
  congr 3; ring

/-- The same with `n ^ d` in the exponent. -/
theorem rarity_power {d : ℕ} (hd : 2 ≤ d) (lower : TreeLower d) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ((collapsibleTrees n d).card : ℝ) ≤
      Real.exp (-(c * (n : ℝ) ^ d)) * treeCount n d := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 1 := ⟨d - 1, by omega⟩
  have g0 := gamma_pos (p+1)
  have f0 : (0 : ℝ) < ((p+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine ⟨gamma (p+1) / (4 * (p+1).factorial), by positivity, ?_⟩
  filter_upwards [rarity hd lower (half_pos g0),
    shift_pow (p+1) (p+1) (by norm_num : (0:ℝ) < 1/2), eventually_ge_atTop (p+1)] with n h h2 h3
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have h4 := choose_lower (n := n - 1) (r := p + 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at h4
  have h5 := h2.trans h4
  have h6 : (n : ℝ) ^ (p+1) ≤ 2 * (p+1).factorial * (slots n (p+1) : ℝ) := by
    unfold slots; linarith
  have h7 : gamma (p+1) / (4 * (p+1).factorial) * (n : ℝ) ^ (p+1) ≤
      gamma (p+1) / (4 * (p+1).factorial) * (2 * (p+1).factorial * (slots n (p+1) : ℝ)) := by
    gcongr
  have h8 : gamma (p+1) / (4 * (p+1).factorial) * (2 * (p+1).factorial * (slots n (p+1) : ℝ)) =
      (slots n (p+1) : ℝ) * (gamma (p+1) - gamma (p+1) / 2) := by field_simp; ring
  linarith

end Rarity
