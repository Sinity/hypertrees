/- SPDX-License-Identifier: Apache-2.0 -/
import Pairs
import Law
import Tail

/-! Finite lower bound for the number of collapsible 2-hypertrees from levels: block ends
`T e r` and masses `q e r` of the entries, such that the expected number of active
triangles exceeds the next block end by a margin. -/
noncomputable section
namespace Rarity.Low
open Finset Real
open scoped Classical
variable {n : ℕ}

/-- Active mass of an edge at level `r`. -/
def act (q : Edge n → ℕ → ℝ) (e : Edge n) (r : ℕ) : ℝ := ∑ i ∈ range r, q e i

/-- Third vertices outside the hubs. -/
def Pairs.third (p : Pairs n) (m : ℕ) (e : Edge n) : Finset (Fin n) :=
  univ.filter fun y => m ≤ y.val ∧ p.lo e ≠ y ∧ p.hi e ≠ y

lemma third_ed (p : Pairs n) {m : ℕ} {e : Edge n} (he : m ≤ (p.lo e).val) {y : Fin n}
    (hy : y ∈ p.third m e) : m ≤ (p.lo (p.ed (p.lo e) y)).val ∧ m ≤ (p.lo (p.ed (p.hi e) y)).val := by
  obtain ⟨h, n1, n2⟩ := (mem_filter.mp hy).2
  have lh : (p.lo e).val < (p.hi e).val := p.lt e
  constructor
  · rcases p.lo_ed n1 with h | h <;> rw [h] <;> omega
  · rcases p.lo_ed n2 with h | h <;> rw [h] <;> omega

lemma tail_edge (p : Pairs n) {m : ℕ} {P : Edge n → Fin (n - 2) → ℝ}
    (P0 : ∀ e x, 0 ≤ P e x) (P1 : ∀ e, ∑ x, P e x = 1) (T : Edge n → ℕ → ℕ) (q : Edge n → ℕ → ℝ)
    (r : ℕ) (hQ : ∀ e, m ≤ (p.lo e).val →
      ∑ x : Fin (n - 2), (if x.val < T e r then P e x else 0) = act q e r)
    {k D : ℝ} (hD : 0 ≤ D) (hn : 0 < n) (e : Edge n) (he : m ≤ (p.lo e).val)
    (h : k + D ≤ ∑ y ∈ p.third m e, act q (p.ed (p.lo e) y) r * act q (p.ed (p.hi e) y) r) :
    ∑ x ∈ univ.filter (fun x : Edge n → Fin (n - 2) => (((p.third m e).filter fun y =>
      (x (p.ed (p.lo e) y)).val < T (p.ed (p.lo e) y) r ∧
      (x (p.ed (p.hi e) y)).val < T (p.ed (p.hi e) y) r).card : ℝ) ≤ k), joint P x ≤
      exp (-(D ^ 2 / (2 * n))) := by
  have lh : (p.lo e).val < (p.hi e).val := p.lt e
  have inj : ∀ i : Fin n, ∀ v w : Fin n, i ≠ v → i ≠ w → p.ed i v = p.ed i w → v = w := by
    intro i v w hv hw h
    have h1 : v ∈ (p.ed i w).val := by rw [← h, p.hed i v hv]; simp
    rw [p.hed i w hw] at h1
    rcases mem_insert.mp h1 with h2 | h2
    · exact absurd h2.symm hv
    · exact mem_singleton.mp h2
  refine lower_tail P0 P1 (p.third m e) (fun y => p.ed (p.lo e) y) (fun y => p.ed (p.hi e) y)
    ?_ ?_ ?_ (fun f x => x.val < T f r) hD (by exact_mod_cast hn) ?_ ?_
  · intro v hv w hw h
    exact inj _ v w (mem_filter.mp (mem_coe.mp hv)).2.2.1 (mem_filter.mp (mem_coe.mp hw)).2.2.1 h
  · intro v hv w hw h
    exact inj _ v w (mem_filter.mp (mem_coe.mp hv)).2.2.2 (mem_filter.mp (mem_coe.mp hw)).2.2.2 h
  · intro v hv w hw h
    have hv := (mem_filter.mp hv).2
    have hw := (mem_filter.mp hw).2
    have h1 : p.lo e ∈ (p.ed (p.hi e) w).val := by rw [← h, p.hed _ _ hv.2.1]; simp
    rw [p.hed _ _ hw.2.2] at h1
    rcases mem_insert.mp h1 with h2 | h2
    · rw [h2] at lh; exact lt_irrefl _ lh
    · exact hw.2.1 (mem_singleton.mp h2)
  · have := card_le_univ (p.third m e)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  · refine h.trans (le_of_eq (sum_congr rfl fun y hy => ?_))
    obtain ⟨a, b⟩ := third_ed p he hy
    rw [hQ _ a, hQ _ b]

/-- Entropy of the entries of a level edge. -/
def ent (T : ℕ → ℕ) (q : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ r ∈ range N, (q r * log ((T (r+1) - T r : ℕ) : ℝ) + negMulLog (q r))

theorem template (p : Pairs n) {m N : ℕ} (hn : 3 ≤ n) (hmn : m ≤ n)
    (T : Edge n → ℕ → ℕ) (q : Edge n → ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D) (T0 : ∀ e, T e 0 = 0)
    (T1 : ∀ e, m ≤ (p.lo e).val → ∀ r < N, T e r < T e (r+1))
    (T2 : ∀ e, m ≤ (p.lo e).val → T e N ≤ n - 2) (q0 : ∀ e r, 0 ≤ q e r)
    (q1 : ∀ e, m ≤ (p.lo e).val → ∑ r ∈ range N, q e r = 1)
    (h : ∀ e, m ≤ (p.lo e).val → ∀ r < N, (T e (r+1) : ℝ) - m + D ≤
      ∑ y ∈ p.third m e, act q (p.ed (p.lo e) y) r * act q (p.ed (p.hi e) y) r) :
    ∑ e, (if (p.lo e).val < m then log ((p.lo e).val : ℝ) else ent (T e) (q e) N) ≤
      log ((collapsibleTrees n 2).card : ℝ) +
        (Fintype.card (Edge n) * (N * exp (-(D ^ 2 / (2 * n))))) *
          (Fintype.card (Edge n) * log ((n - 2 : ℕ) : ℝ)) + 2 := by
  have laws : ∀ e : Edge n, ∃ P : Fin (n - 2) → ℝ, (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧
      ∑ x, negMulLog (P x) =
        (if (p.lo e).val < m then log ((p.lo e).val : ℝ) else ent (T e) (q e) N) ∧
      ((p.lo e).val < m → ∀ x : Fin (n - 2), max (p.lo e).val 1 ≤ x.val → P x = 0) ∧
      (m ≤ (p.lo e).val → (∀ r ≤ N, ∑ x : Fin (n - 2), (if x.val < T e r then P x else 0) =
        act q e r) ∧ ∀ x : Fin (n - 2), T e N ≤ x.val → P x = 0) := by
    intro e
    rcases Nat.lt_or_ge (p.lo e).val m with hm | hm
    · have lh : (p.lo e).val < (p.hi e).val := p.lt e
      have hh := (p.hi e).2
      obtain ⟨P, a, b, -, c, d⟩ := law (b := n - 2) (N := 1)
        (T := fun r => if r = 0 then 0 else max (p.lo e).val 1) (q := fun _ => 1)
        (by intro r hr; obtain rfl : r = 0 := by omega
            simp) (by simp) (by simp; omega) (fun _ => zero_le_one) (by simp)
      refine ⟨P, a, b, ?_, fun _ => by simpa using d, fun h => by omega⟩
      rw [c, ite_eq_left hm]
      rcases Nat.eq_zero_or_pos (p.lo e).val with h0 | h0
      · simp [h0]
      · simp [max_eq_left (show 1 ≤ (p.lo e).val from h0)]
    · obtain ⟨P, a, b, c, d, f⟩ := law (T1 e hm) (T0 e) (T2 e hm) (q0 e) (q1 e hm)
      exact ⟨P, a, b, by rw [d, ite_eq_right (by omega), ent], fun h => by omega, fun _ => ⟨c, f⟩⟩
  choose P P0 P1 P2 P3 P4 using laws
  set G := Collapse.codes Collapse.inc p.free (Collapse.facets (Fin n) 2) (n - 2) with hG
  let bad : Edge n → ℕ → Finset (Edge n → Fin (n - 2)) := fun e r =>
    if m ≤ (p.lo e).val then univ.filter (fun x : Edge n → Fin (n - 2) => (((p.third m e).filter fun y =>
      (x (p.ed (p.lo e) y)).val < T (p.ed (p.lo e) y) r ∧
      (x (p.ed (p.hi e) y)).val < T (p.ed (p.hi e) y) r).card : ℝ) ≤ (T e (r+1) : ℝ) - m) else ∅
  have badw : ∀ e, ∀ r < N, ∑ x ∈ bad e r, joint P x ≤ exp (-(D ^ 2 / (2 * n))) := by
    intro e r hr
    simp only [bad]
    split
    · next hm =>
      exact tail_edge p P0 P1 T q r (fun e he => (P4 e he).1 r hr.le) hD (by omega) e hm (h e hm r hr)
    · simpa using (exp_pos _).le
  have good : ∀ x : Edge n → Fin (n - 2), joint P x ≠ 0 → (∀ e, ∀ r < N, x ∉ bad e r) → x ∈ G := by
    intro x hx hb
    have nz : ∀ e, P e (x e) ≠ 0 := fun e => (prod_ne_zero_iff.mp hx) e (mem_univ e)
    have s1 : ∀ e, (p.lo e).val < m → (x e).val < max (p.lo e).val 1 := fun e he => by
      by_contra hh; exact nz e (P3 e he _ (by omega))
    have s2 : ∀ e, m ≤ (p.lo e).val → (x e).val < T e N := fun e he => by
      by_contra hh; exact nz e ((P4 e he).2 _ (by omega))
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro e he
      have h0 : (p.lo e).val = 0 := by
        by_contra hh; exact he (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      rcases Nat.eq_zero_or_pos m with hm | hm
      · -- no hubs: the first condition is impossible
        exfalso
        have hN : 0 < N := by
          by_contra hh
          have := q1 e (by omega)
          rw [show N = 0 by omega] at this; simp at this
        have h1 := h e (by omega) 0 hN
        have h2 := T1 e (by omega) 0 hN
        simp only [act, range_zero, sum_empty, mul_zero, sum_const_zero, hm, Nat.cast_zero] at h1
        have h3 : (0 : ℝ) < T e (0+1) := by exact_mod_cast (by omega : 0 < T e (0+1))
        linarith
      · have := s1 e (by omega)
        rw [h0] at this
        simpa using this
    · refine activates hmn T (fun e => (x e).val) (fun e h1 h2 => ?_) T0 s2 ?_
      · have := s1 e h2; rwa [max_eq_left h1] at this
      · intro e he r hr
        have h1 := hb e r hr
        simp only [bad, ite_eq_left he] at h1
        have h2 := lt_of_not_ge fun hh => h1 (mem_filter.mpr ⟨mem_univ _, hh⟩)
        rw [Pairs.third, filter_filter] at h2
        have h3 : (T e (r+1) : ℝ) < ((m + (univ.filter fun y : Fin n =>
            (m ≤ y.val ∧ p.lo e ≠ y ∧ p.hi e ≠ y) ∧
            (x (p.ed (p.lo e) y)).val < T (p.ed (p.lo e) y) r ∧
            (x (p.ed (p.hi e) y)).val < T (p.ed (p.hi e) y) r).card : ℕ) : ℝ) := by
          push_cast; linarith
        exact (Nat.cast_lt.mp h3).le
  have small : ∑ x ∈ Gᶜ, joint P x ≤ Fintype.card (Edge n) * (N * exp (-(D ^ 2 / (2 * n)))) := by
    have j0 := joint_nonneg P0
    calc ∑ x ∈ Gᶜ, joint P x ≤ ∑ x ∈ Gᶜ, ∑ e, ∑ r ∈ range N, (if x ∈ bad e r then joint P x else 0) := by
          refine sum_le_sum fun x hx => ?_
          have nn : ∀ e, ∀ r ∈ range N, 0 ≤ (if x ∈ bad e r then joint P x else 0) := fun e r _ => by
            split; exacts [j0 x, le_rfl]
          by_cases h0 : joint P x = 0
          · rw [h0]; simp
          · have : ∃ e, ∃ r < N, x ∈ bad e r := by
              by_contra hh; push Not at hh
              exact (mem_compl.mp hx) (good x h0 hh)
            obtain ⟨e, r, hr, hb⟩ := this
            calc joint P x = (if x ∈ bad e r then joint P x else 0) := (ite_eq_left hb).symm
              _ ≤ _ := single_le_sum (nn e) (mem_range.mpr hr)
              _ ≤ _ := single_le_sum (f := fun e => ∑ r ∈ range N, (if x ∈ bad e r then joint P x else 0))
                  (fun e _ => sum_nonneg (nn e)) (mem_univ e)
      _ = ∑ e, ∑ r ∈ range N, ∑ x ∈ Gᶜ, (if x ∈ bad e r then joint P x else 0) := by
          rw [sum_comm]; exact sum_congr rfl fun e _ => sum_comm
      _ ≤ ∑ _e : Edge n, ∑ _r ∈ range N, exp (-(D ^ 2 / (2 * n))) := by
          refine sum_le_sum fun e _ => sum_le_sum fun r hr => le_trans ?_ (badw e r (mem_range.mp hr))
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun x _ _ => j0 x
      _ = _ := by simp
  have cG := codes_le (d := 2) (by omega) p.free (p.free_card (by omega))
  rw [← sum_congr rfl fun e _ => P2 e]
  rcases G.eq_empty_or_nonempty with he | hne
  · -- then the bound on the complement gives weight one
    have h1 := joint_sum P1
    rw [he, compl_empty, h1] at small
    have h2 : ∑ e, ∑ x, negMulLog (P e x) ≤ Fintype.card (Edge n) * log ((n - 2 : ℕ) : ℝ) := by
      calc _ ≤ ∑ _e : Edge n, log ((n - 2 : ℕ) : ℝ) := by
            refine sum_le_sum fun e _ => ?_
            have := entropy_le univ (P e) fun x _ => P0 e x
            rw [P1 e, card_univ, Fintype.card_fin] at this
            simpa using this
        _ = _ := by simp
    have h3 : 0 ≤ (Fintype.card (Edge n) : ℝ) * log ((n - 2 : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
    have h4 := le_mul_of_one_le_left h3 small
    linarith [log_natCast_nonneg (collapsibleTrees n 2).card]
  · have h1 := count_lower P0 P1 G hne small
    rw [Fintype.card_fin] at h1
    have h2 : log (G.card : ℝ) ≤ log ((collapsibleTrees n 2).card : ℝ) :=
      log_le_log (by exact_mod_cast card_pos.mpr hne) (by exact_mod_cast cG)
    linarith

end Rarity.Low
