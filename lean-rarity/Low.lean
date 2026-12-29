/- SPDX-License-Identifier: Apache-2.0 -/
import Cone
import Labels
import Totals
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Lower bound for the number of collapsible 2-hypertrees:
`log C ≥ s (log n - rate2 - ε)` with `rate2 < 0.2712`. -/
noncomputable section
namespace Rarity.Low
open Finset Real Filter Topology
open scoped Classical

/-- Number of vertices with label at least `a`. The last `a` counts the hubs. -/
def cn (x : ℝ) (n a : ℕ) : ℕ := if a = 0 then n else ⌈4 / 5 * x ^ (2 * a) * (n : ℝ)⌉₊

variable {x : ℝ} {n J : ℕ}

lemma cn_ge (a : ℕ) : (n : ℝ) * PP x a ≤ cn x n a := by
  unfold cn PP; split
  · simp
  · rw [mul_comm]; exact Nat.le_ceil _

lemma cn_le (h0 : 0 < x) (a : ℕ) : (cn x n a : ℝ) ≤ n * PP x a + 1 := by
  unfold cn PP; split
  · simp
  · rw [mul_comm (n : ℝ)]
    exact (Nat.ceil_lt_add_one (by positivity)).le

lemma cn_mono (h0 : 0 < x) (h1 : x ≤ 1) (a : ℕ) : cn x n (a+1) ≤ cn x n a := by
  rw [cn, ite_eq_right (by omega), Nat.ceil_le, cn]
  have p : x ^ (2 * (a+1)) ≤ 1 := pow_le_one₀ h0.le h1
  split
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  · refine le_trans ?_ (Nat.le_ceil _)
    have : x ^ (2 * (a+1)) ≤ x ^ (2 * a) := pow_le_pow_of_le_one h0.le h1 (by omega)
    gcongr

lemma cost_comm (a b : ℕ) : cost x J a b = cost x J b a := by
  unfold cost
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [show vv x a b i = vv x b a i from mul_comm _ _, show kk a b i = kk b a i from add_comm _ _]

/-- Margin divided by `n`. -/
def marg (x : ℝ) (J : ℕ) : ℝ := (x ^ 2 - x ^ 3) * x ^ (16 * J) / 2

lemma marg_pos (h0 : 0 < x) (h1 : x < 1) : 0 < marg x J := by
  have : x ^ 2 - x ^ 3 = x ^ 2 * (1 - x) := by ring
  have : 0 < x ^ 2 - x ^ 3 := by rw [this]; exact mul_pos (by positivity) (by linarith)
  unfold marg; positivity

/-- The expected number of active triangles exceeds the next block end. -/
lemma margin (h0 : 0 < x) (h1 : x < 1) (hJ : x ^ (2 * J) ≤ 1 / 5) (hn : 2 ≤ marg x J * n)
    (p : Pairs n) (lab : Fin n → ℕ)
    (hl : ∀ f : ℕ → ℝ, ∑ y ∈ univ.filter (fun y : Fin n => cn x n J ≤ y.val), f (lab y) =
        ∑ a ∈ range J, ((cn x n a : ℝ) - cn x n (a+1)) * f a) (J1 : 1 ≤ J)
    (e : Edge n) (he : cn x n J ≤ (p.lo e).val) (r : ℕ) (hr : r < J + 1) :
    (TT x J n (lab (p.lo e)) (lab (p.hi e)) (r+1) : ℝ) - cn x n J + marg x J * n ≤
      ∑ y ∈ p.third (cn x n J) e,
        act (fun f => qq x J (lab (p.lo f)) (lab (p.hi f))) (p.ed (p.lo e) y) r *
        act (fun f => qq x J (lab (p.lo f)) (lab (p.hi f))) (p.ed (p.hi e) y) r := by
  set a := lab (p.lo e)
  set b := lab (p.hi e)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have t := TT_le (n := n) (J := J) (a := a) (b := b) h0 r
  have x23 : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ h0.le h1.le
  have x3 : x ^ 3 ≤ 1 := pow_le_one₀ h0.le h1.le
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp only [act, range_zero, sum_empty, mul_zero, sum_const_zero]
    rw [Nat.sub_zero] at t
    have a1 : top x a b (J+1) ≤ x ^ (2 * J) * (1 / 5) := by
      have v := vv_le (a := a) (b := b) (i := J+1) h0 h1.le
      have v0 := vv_pos (a := a) (b := b) (i := J+1) h0
      unfold top
      calc _ ≤ 1 * (x ^ (4 * (J+1)) * 1) := by gcongr
        _ ≤ x ^ (4 * J) := by
            rw [one_mul, mul_one]; exact pow_le_pow_of_le_one h0.le h1.le (by omega)
        _ = x ^ (2 * J) * x ^ (2 * J) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity)
    have a2 : marg x J ≤ x ^ (2 * J) * (1 / 2) := by
      unfold marg
      have : x ^ (16 * J) ≤ x ^ (2 * J) := pow_le_pow_of_le_one h0.le h1.le (by omega)
      have x30 : 0 < x ^ 3 := by positivity
      have : (x ^ 2 - x ^ 3) * x ^ (16 * J) ≤ 1 * x ^ (2 * J) :=
        mul_le_mul (by linarith) this (by positivity) zero_le_one
      linarith
    have a3 := cn_ge (x := x) (n := n) J
    rw [PP, ite_eq_right (by omega)] at a3
    have a4 := mul_le_mul_of_nonneg_left a1 n0
    have a5 := mul_le_mul_of_nonneg_right a2 n0
    have a6 : 0 ≤ x ^ (2 * J) * n := by positivity
    linarith
  · obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    set i := J - r with hi
    rw [show J + 1 - (r+1) = i by omega] at t
    have ab : ∀ f : Edge n, act (fun f => qq x J (lab (p.lo f)) (lab (p.hi f))) f (r+1) =
        vv x (lab (p.lo f)) (lab (p.hi f)) i := fun f => act_qq (by omega)
    have sy : ∀ u w : Fin n, u ≠ w → vv x (lab (p.lo (p.ed u w))) (lab (p.hi (p.ed u w))) i =
        hh x (lab u) i * hh x (lab w) i := fun u w h =>
      sym_ed (fun u w => vv x (lab u) (lab w) i) (fun _ _ => mul_comm _ _) h
    have e1 : ∑ y ∈ p.third (cn x n J) e,
        act (fun f => qq x J (lab (p.lo f)) (lab (p.hi f))) (p.ed (p.lo e) y) (r+1) *
        act (fun f => qq x J (lab (p.lo f)) (lab (p.hi f))) (p.ed (p.hi e) y) (r+1) =
        vv x a b i * ∑ y ∈ p.third (cn x n J) e, hh x (lab y) i ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨-, n1, n2⟩ := (mem_filter.mp hy).2
      rw [ab, ab, sy _ _ n1, sy _ _ n2]
      unfold vv; ring
    rw [e1]
    have s1 : ∑ y ∈ univ.filter (fun y : Fin n => cn x n J ≤ y.val), hh x (lab y) i ^ 2 ≤
        ∑ y ∈ p.third (cn x n J) e, hh x (lab y) i ^ 2 + 2 := by
      have sub : univ.filter (fun y : Fin n => cn x n J ≤ y.val) ⊆
          p.third (cn x n J) e ∪ {p.lo e, p.hi e} := by
        intro y hy
        have hy := (mem_filter.mp hy).2
        by_cases h1 : p.lo e = y
        · exact mem_union_right _ (by simp [h1])
        by_cases h2 : p.hi e = y
        · exact mem_union_right _ (by simp [h2])
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hy, h1, h2⟩)
      have sq : ∀ y : Fin n, hh x (lab y) i ^ 2 ≤ 1 := fun y =>
        pow_le_one₀ (hh_pos h0).le (hh_le h0 h1.le)
      refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans ?_
      have ui := sum_union_inter (s₁ := p.third (cn x n J) e) (s₂ := {p.lo e, p.hi e})
        (f := fun y => hh x (lab y) i ^ 2)
      have i0 : 0 ≤ ∑ y ∈ p.third (cn x n J) e ∩ {p.lo e, p.hi e}, hh x (lab y) i ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      rw [sum_pair (p.lt e).ne] at ui
      linarith [sq (p.lo e), sq (p.hi e)]
    have s2 := abel_counts (J := J) (x := x) (fun a => (cn x n a : ℝ)) n (fun a => hh x a i ^ 2)
      (by simp [cn]) cn_ge (fun a => pow_le_pow_left₀ (hh_pos h0).le (hh_mono h0 h1.le a i) 2)
      (fun a => pow_le_one₀ (hh_pos h0).le (hh_le h0 h1.le))
    have s3 := hl fun a => hh x a i ^ 2
    have s4 := supply (i := i) h0 h1.le (hJ.trans (by norm_num)) (show i ≤ J by omega)
    have s5 := mul_le_mul_of_nonneg_left s4 n0
    have v0 := vv_pos (a := a) (b := b) (i := i) h0
    have v1 := vv_le (a := a) (b := b) (i := i) h0 h1.le
    have low : x ^ (16 * J) ≤ vv x a b i * x ^ (4 * i) := by
      calc x ^ (16 * J) ≤ x ^ (12 * i) * x ^ (4 * i) := by
            rw [← pow_add]; exact pow_le_pow_of_le_one h0.le h1.le (by omega)
        _ ≤ _ := mul_le_mul_of_nonneg_right (vv_low h0 h1.le i) (by positivity)
    have g1 : 2 * (marg x J * n) ≤ vv x a b i * x ^ (4 * i) * (x ^ 2 - x ^ 3) * n := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right low (sub_nonneg.mpr x23)) n0
      unfold marg; linarith
    have g2 : vv x a b i * (n * (x ^ 2 * x ^ (4 * i)) - cn x n J - 2) ≤
        vv x a b i * ∑ y ∈ p.third (cn x n J) e, hh x (lab y) i ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) v0.le
    have g3 : vv x a b i * (cn x n J : ℝ) ≤ cn x n J := mul_le_of_le_one_left (Nat.cast_nonneg _) v1
    unfold top at t
    linarith

/-- The bound for one large `n`. -/
theorem fixed_n (h0 : 0 < x) (h1 : x < 1) (J1 : 1 ≤ J) (hJ : x ^ (2 * J) ≤ 1 / 5) {η : ℝ}
    (e0 : 0 < η) (e1 : η ≤ 1 / 2) (hn : 6 ≤ n)
    (hw : ∀ a < J, ∀ b < J, ∀ i ≤ J, 1 ≤ η * (n * wid x J a b i))
    (hb : (n : ℝ) * x ^ 3 ≤ n - 2) (hd : 2 ≤ marg x J * n)
    (hm : (cn x n J : ℝ) ≤ x ^ (2 * J) * n)
    (hp : (n : ℝ) ^ 2 * ((J + 1) * exp (-(marg x J ^ 2 / 2 * n))) * ((n : ℝ) ^ 2 * n) + 2 ≤ η * n ^ 2)
    (hs : ∑ a ∈ range J, ∑ b ∈ range J, ((cn x n a : ℝ) - cn x n (a+1)) *
      ((cn x n b : ℝ) - cn x n (b+1)) * cost x J a b ≤ (RR x (x ^ J) + η) * n ^ 2) :
    (slots n 2 : ℝ) * log n ≤ log ((collapsibleTrees n 2).card : ℝ) +
      n ^ 2 * (RR x (x ^ J) / 2 + 4 * x ^ J + 4 * η) := by
  obtain ⟨p⟩ := pairs_exist (n := n) (by omega)
  obtain ⟨lab, l1, l2⟩ := labels (n := n) (cn x n) (by simp [cn]) (cn_mono h0 h1.le) J
  set m := cn x n J with hmd
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m1 : 1 ≤ m := by
    rw [hmd, cn, ite_eq_right (by omega)]; exact Nat.ceil_pos.mpr (by positivity)
  have mn : m ≤ n := by
    have : ∀ a, cn x n a ≤ n := fun a => by
      induction a with
      | zero => simp [cn]
      | succ a ih => exact (cn_mono h0 h1.le a).trans ih
    exact this J
  have labs : ∀ e, m ≤ (p.lo e).val → lab (p.lo e) < J ∧ lab (p.hi e) < J := fun e he =>
    ⟨l1 _ he, l1 _ (by have h : (p.lo e).val < (p.hi e).val := p.lt e
                       omega)⟩
  have D0 : 0 ≤ marg x J * n := by linarith
  have main := template p (m := m) (N := J+1) (by omega) mn
    (fun e => TT x J n (lab (p.lo e)) (lab (p.hi e))) (fun e => qq x J (lab (p.lo e)) (lab (p.hi e)))
    D0 (fun e => by simp [TT]) (fun e he r hr => by
      obtain ⟨la, lb⟩ := labs e he
      have s := TT_step (n := n) (a := lab (p.lo e)) (b := lab (p.hi e)) h0 (show r ≤ J by omega)
      have w := hw _ la _ lb (J - r) (by omega)
      have w0 := wid_pos (J := J) (a := lab (p.lo e)) (b := lab (p.hi e)) (i := J - r) h0 h1
      have w1 : η * (n * wid x J (lab (p.lo e)) (lab (p.hi e)) (J - r)) ≤
        1 / 2 * (n * wid x J (lab (p.lo e)) (lab (p.hi e)) (J - r)) :=
        mul_le_mul_of_nonneg_right e1 (by positivity)
      have : (TT x J n (lab (p.lo e)) (lab (p.hi e)) r : ℝ) <
        TT x J n (lab (p.lo e)) (lab (p.hi e)) (r+1) := by linarith
      exact_mod_cast this) (fun e _ => by
      have t := TT_le (n := n) (J := J) (a := lab (p.lo e)) (b := lab (p.hi e)) h0 J
      rw [show J + 1 - J = 1 by omega] at t
      have v1 := vv_le (a := lab (p.lo e)) (b := lab (p.hi e)) (i := 1) h0 h1.le
      have v0 := vv_pos (a := lab (p.lo e)) (b := lab (p.hi e)) (i := 1) h0
      have t2 : top x (lab (p.lo e)) (lab (p.hi e)) 1 ≤ x ^ 3 := by
        unfold top
        refine mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left v0.le (pow_le_one₀ h0.le h1.le)).trans v1)
      have t3 := mul_le_mul_of_nonneg_left t2 n0.le
      have t4 : (TT x J n (lab (p.lo e)) (lab (p.hi e)) (J+1) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      exact_mod_cast t4) (fun e r => (mu_pos h0 h1).le) (fun e _ => qq_sum)
    (fun e he r hr => margin h0 h1 hJ hd p lab l2 J1 e he r hr)
  beta_reduce at main
  -- the exceptional probability
  have cE : (Fintype.card (Edge n) : ℝ) ≤ n ^ 2 / 2 := by
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_choose_two]
    nlinarith
  have cE0 : (0 : ℝ) ≤ Fintype.card (Edge n) := Nat.cast_nonneg _
  have cE2 : (Fintype.card (Edge n) : ℝ) ≤ n ^ 2 := by nlinarith
  have small : (Fintype.card (Edge n) * (((J+1 : ℕ) : ℝ) * exp (-((marg x J * n) ^ 2 / (2 * n))))) *
      (Fintype.card (Edge n) * log ((n - 2 : ℕ) : ℝ)) + 2 ≤ η * n ^ 2 := by
    refine le_trans ?_ hp
    have e : (marg x J * n) ^ 2 / (2 * n) = marg x J ^ 2 / 2 * n := by field_simp
    have lg : log ((n - 2 : ℕ) : ℝ) ≤ n := by
      refine (log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast Nat.sub_le n 2)
    have lg0 : 0 ≤ log ((n - 2 : ℕ) : ℝ) := log_natCast_nonneg _
    rw [e]; push_cast
    gcongr
  -- edge by edge
  have each : ∀ e : Edge n, (if 1 ≤ (p.lo e).val then log (n : ℝ) else 0) ≤
      (if (p.lo e).val < m then log ((p.lo e).val : ℝ) else
        ent (TT x J n (lab (p.lo e)) (lab (p.hi e))) (qq x J (lab (p.lo e)) (lab (p.hi e))) (J+1)) +
      (if 1 ≤ (p.lo e).val ∧ (p.lo e).val < m then log ((n : ℝ) / (p.lo e).val) else 0) +
      ((if m ≤ (p.lo e).val ∧ m ≤ (p.hi e).val then cost x J (lab (p.lo e)) (lab (p.hi e)) else 0) +
        2 * η) := by
    intro e
    have lh : (p.lo e).val < (p.hi e).val := p.lt e
    rcases Nat.lt_or_ge (p.lo e).val m with h | h
    · rw [ite_eq_left h, ite_eq_right (show ¬ (m ≤ (p.lo e).val ∧ m ≤ (p.hi e).val) by omega)]
      by_cases h2 : 1 ≤ (p.lo e).val
      · have : (0 : ℝ) < (p.lo e).val := by exact_mod_cast h2
        rw [ite_eq_left h2, ite_eq_left ⟨h2, h⟩, log_div n0.ne' this.ne']; linarith
      · rw [ite_eq_right h2, ite_eq_right (by omega), show (p.lo e).val = 0 by omega]
        simp; linarith
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨h, by omega⟩]
      obtain ⟨la, lb⟩ := labs e h
      have := edge_ent (n := n) (J := J) h0 h1 e0 e1 (by omega) (hw _ la _ lb)
      linarith
  have tot := sum_le_sum fun e (_ : e ∈ (univ : Finset (Edge n))) => each e
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at tot
  have fc : (univ.filter fun e : Edge n => 1 ≤ (p.lo e).val).card = slots n 2 := by
    have := p.free_card (by omega : 1 ≤ n)
    unfold Pairs.free at this
    convert this
  rw [fc] at tot
  have hub : ∑ e : Edge n, (if 1 ≤ (p.lo e).val ∧ (p.lo e).val < m then
      log ((n : ℝ) / (p.lo e).val) else 0) ≤ 4 * x ^ J * n ^ 2 := by
    have nn : ∀ i : Fin n, 0 ≤ (if 1 ≤ i.val ∧ i.val < m then log ((n : ℝ) / i.val) else 0) := by
      intro i; split
      · next h =>
        have : (0 : ℝ) < i.val := by exact_mod_cast h.1
        refine log_nonneg ((one_le_div this).mpr (by exact_mod_cast i.2.le))
      · exact le_rfl
    refine (sum_edges_all p (fun i _ => if 1 ≤ i.val ∧ i.val < m then log ((n : ℝ) / i.val) else 0)
      (fun i _ => nn i)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have h2 := hub_loss (n := n) (m := m) (by omega) m1 mn
    have h3 : √((n : ℝ) * m) ≤ n * x ^ J := by
      rw [sqrt_le_left (by positivity)]
      have := mul_le_mul_of_nonneg_left hm n0.le
      refine this.trans (le_of_eq (by ring))
    have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) n0.le
    refine h4.trans (le_of_eq (by ring))
  have costs : 2 * ∑ e : Edge n, (if m ≤ (p.lo e).val ∧ m ≤ (p.hi e).val then
      cost x J (lab (p.lo e)) (lab (p.hi e)) else 0) ≤ (RR x (x ^ J) + η) * n ^ 2 := by
    refine (sum_edges_half p (fun i j => if m ≤ i.val ∧ m ≤ j.val then
      cost x J (lab i) (lab j) else 0) (fun i j => ?_) fun i j => ?_).trans ?_
    · split; exacts [cost_nonneg h0 h1.le, le_rfl]
    · rw [cost_comm]; simp only [and_comm]
    · refine le_trans (le_of_eq ?_) hs
      have in1 : ∀ i : Fin n, ∑ j : Fin n, (if m ≤ i.val ∧ m ≤ j.val then cost x J (lab i) (lab j) else 0) =
          if m ≤ i.val then ∑ b ∈ range J, ((cn x n b : ℝ) - cn x n (b+1)) * cost x J (lab i) b else 0 := by
        intro i
        split
        · next h => rw [← l2 fun b => cost x J (lab i) b, sum_filter]; simp [h]
        · next h => simp [h]
      rw [sum_congr rfl fun i _ => in1 i, ← sum_filter,
        l2 fun a => ∑ b ∈ range J, ((cn x n b : ℝ) - cn x n (b+1)) * cost x J a b]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
  have etas : (∑ _e : Edge n, 2 * η) ≤ η * n ^ 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]; nlinarith
  have costs' := (le_div_iff₀' (zero_lt_two (α := ℝ))).mpr costs
  have all := tot.trans (add_le_add (add_le_add main hub) (add_le_add costs' etas))
  clear tot main hub costs costs' etas each hs hw
  have e : (RR x (x ^ J) + η) * (n : ℝ) ^ 2 / 2 = n ^ 2 * (RR x (x ^ J) / 2) + η * n ^ 2 / 2 := by ring
  have e' : (n : ℝ) ^ 2 * (RR x (x ^ J) / 2 + 4 * x ^ J + 4 * η) =
      n ^ 2 * (RR x (x ^ J) / 2) + 4 * x ^ J * n ^ 2 + 4 * (η * n ^ 2) := by ring
  have pos : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
  rw [e] at all
  rw [e']
  linarith

lemma decay {c A : ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ => A * ((n : ℝ) ^ 3 * exp (-(c * n)))) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have h2 := h.const_mul (A * (c ^ 3)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  field_simp

/-- **Lower bound for the number of collapsible 2-hypertrees.** -/
theorem collapsible_lower_two {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (slots n 2 : ℝ) * (log n - rate2 - ε) ≤
      log ((collapsibleTrees n 2).card : ℝ) := by
  obtain ⟨x, h0, h1, J, J1, hJ, hR⟩ := choose_grid (show 0 < ε / 4 by linarith)
  set η := min (ε / 32) (1 / 2) with hη
  have e0 : 0 < η := lt_min (by linarith) (by norm_num)
  have e1 : η ≤ 1 / 2 := min_le_right _ _
  have e2 : η ≤ ε / 32 := min_le_left _ _
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  have big : ∀ {c : ℝ}, 0 < c → ∀ A : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ c * n := fun hc A =>
    (nat.const_mul_atTop hc).eventually_ge_atTop A
  have ew : ∀ᶠ n : ℕ in atTop, ∀ a < J, ∀ b < J, ∀ i ≤ J, 1 ≤ η * (n * wid x J a b i) := by
    have : ∀ᶠ n : ℕ in atTop, ∀ t ∈ range J ×ˢ range J ×ˢ range (J+1),
        1 ≤ η * (n * wid x J t.1 t.2.1 t.2.2) := by
      rw [Finset.eventually_all]
      intro t _
      filter_upwards [big (mul_pos e0 (wid_pos (J := J) (a := t.1) (b := t.2.1) (i := t.2.2) h0 h1)) 1]
        with n hn
      linarith
    filter_upwards [this] with n hn a ha b hb i hi
    exact hn (a, b, i) (mem_product.mpr ⟨mem_range.mpr ha, mem_product.mpr
      ⟨mem_range.mpr hb, mem_range.mpr (Nat.lt_succ_of_le hi)⟩⟩)
  have eb : ∀ᶠ n : ℕ in atTop, (n : ℝ) * x ^ 3 ≤ n - 2 := by
    have : x ^ 3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
    filter_upwards [big (sub_pos.mpr this) 2] with n hn; linarith
  have ed := big (marg_pos (J := J) h0 h1) 2
  have em : ∀ᶠ n : ℕ in atTop, (cn x n J : ℝ) ≤ x ^ (2 * J) * n := by
    filter_upwards [big (show 0 < 1 / 5 * x ^ (2 * J) by positivity) 1] with n hn
    have := cn_le (n := n) h0 J
    rw [PP, ite_eq_right (by omega)] at this
    linarith
  have ep : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * ((J + 1) * exp (-(marg x J ^ 2 / 2 * n))) *
      ((n : ℝ) ^ 2 * n) + 2 ≤ η * n ^ 2 := by
    have mp := marg_pos (J := J) h0 h1
    have t := (decay (c := marg x J ^ 2 / 2) (A := (J : ℝ) + 1) (by positivity)).eventually
      (gt_mem_nhds (show 0 < η / 2 by linarith))
    filter_upwards [t, big (show 0 < η / 2 by linarith) 2, eventually_ge_atTop 1] with n h2 h3 h4
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h4
    have h5 := mul_le_mul_of_nonneg_right h2.le (sq_nonneg (n : ℝ))
    have h6 : η / 2 * n ≤ η / 2 * (n : ℝ) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith); nlinarith
    have e : (n : ℝ) ^ 2 * ((J + 1) * exp (-(marg x J ^ 2 / 2 * n))) * ((n : ℝ) ^ 2 * n) =
        ((J : ℝ) + 1) * ((n : ℝ) ^ 3 * exp (-(marg x J ^ 2 / 2 * n))) * n ^ 2 := by ring
    rw [e]; linarith
  have es : ∀ᶠ n : ℕ in atTop, ∑ a ∈ range J, ∑ b ∈ range J, ((cn x n a : ℝ) - cn x n (a+1)) *
      ((cn x n b : ℝ) - cn x n (b+1)) * cost x J a b ≤ (RR x (x ^ J) + η) * n ^ 2 := by
    have inv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp nat
    have lim : ∀ a, Tendsto (fun n : ℕ => (cn x n a : ℝ) / n) atTop (𝓝 (PP x a)) := by
      intro a
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := PP x a))
        (h := fun n : ℕ => PP x a + (n : ℝ)⁻¹) (by simpa using inv.const_add (PP x a)) ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have n0 : (0 : ℝ) < n := by exact_mod_cast hn
        rw [le_div_iff₀ n0, mul_comm]; exact cn_ge a
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have n0 : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_le_iff₀ n0, add_mul, inv_mul_cancel₀ n0.ne', mul_comm]; exact cn_le h0 a
    have t : Tendsto (fun n : ℕ => ∑ a ∈ range J, ∑ b ∈ range J, ((cn x n a : ℝ) / n - cn x n (a+1) / n) *
        ((cn x n b : ℝ) / n - cn x n (b+1) / n) * cost x J a b) atTop
        (𝓝 (∑ a ∈ range J, ∑ b ∈ range J, pp x a * pp x b * cost x J a b)) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        (((lim a).sub (lim (a+1))).mul ((lim b).sub (lim (b+1)))).mul_const _
    have lt := t.eventually (gt_mem_nhds (show _ < RR x (x ^ J) + η by
      linarith [total_cost h0 h1 J]))
    filter_upwards [lt, eventually_gt_atTop 0] with n h2 hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 := mul_le_mul_of_nonneg_right h2.le (sq_nonneg (n : ℝ))
    refine le_trans (le_of_eq ?_) h3
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun b _ => by field_simp
  have r0 : 0 ≤ rate2 := by
    have a1 := log_le_sub_one_of_pos (x := (3 : ℝ) / 2) (by norm_num)
    have a2 := log_le_sub_one_of_pos (x := (11 : ℝ) / 7) (by norm_num)
    have a3 := log_le_sub_one_of_pos (x := (4 : ℝ) / 3) (by norm_num)
    rw [log_div (by norm_num) (by norm_num)] at a1
    unfold rate2
    linarith [log_two_lt_d9]
  filter_upwards [ew, eb, ed, em, ep, es, eventually_ge_atTop 6,
    big (show 0 < ε / 8 by linarith) (3 / 2 * (rate2 + ε))] with n k1 k2 k3 k4 k5 k6 k7 k8
  have f := fixed_n h0 h1 J1 hJ e0 e1 k7 k1 k2 k3 k4 k5 k6
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s2 : 2 * (slots n 2 : ℝ) = ((n : ℝ) - 1) * (n - 2) := by
    rw [slots, Nat.cast_choose_two, Nat.cast_sub (by omega)]; push_cast; ring
  have k9 := mul_le_mul_of_nonneg_right k8 n0.le
  have k10 : RR x (x ^ J) / 2 + 4 * x ^ J + 4 * η ≤ rate2 / 2 + ε / 4 := by linarith
  have k11 := mul_le_mul_of_nonneg_left k10 (sq_nonneg (n : ℝ))
  have k12 : (slots n 2 : ℝ) * (rate2 + ε) = ((n : ℝ) ^ 2 / 2 - 3 / 2 * n + 1) * (rate2 + ε) := by
    have : (slots n 2 : ℝ) = (n : ℝ) ^ 2 / 2 - 3 / 2 * n + 1 := by linarith
    rw [this]
  have k13 : (slots n 2 : ℝ) * (log n - rate2 - ε) = slots n 2 * log n - slots n 2 * (rate2 + ε) := by ring
  rw [k13, k12]
  nlinarith

/-- Explicit form with `0.2712`. -/
theorem collapsible_lower_two_explicit :
    ∀ᶠ n : ℕ in atTop, exp ((slots n 2 : ℝ) * (log n - 2712 / 10000)) ≤
      ((collapsibleTrees n 2).card : ℝ) := by
  filter_upwards [collapsible_lower_two (sub_pos.mpr rate2_lt), eventually_ge_atTop 1] with n h hn
  have c : (0 : ℝ) < (collapsibleTrees n 2).card := by exact_mod_cast collapsible_pos hn 2
  rw [← le_log_iff_exp_le c]
  refine le_trans (le_of_eq ?_) h
  ring

end Rarity.Low
