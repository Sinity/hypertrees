/- SPDX-License-Identifier: Apache-2.0 -/
import Direct
import Labels
import Converse

/-! The entropy lost against `log N` per ridge, summed over all ridges. -/
noncomputable section
namespace Rarity.Rate
open Finset Real Rarity.Low
open scoped Classical
variable {N k d : ℕ} (hk : 0 < k)

lemma class_le (j : Fin k) : (univ.filter fun y : Fin N => lab hk y = j).card ≤ N / k + 1 := by
  have := card_le_card_of_injOn (s := univ.filter fun y : Fin N => lab hk y = j)
    (t := range (N / k + 1)) (fun y => y.val / k) (fun y _ => by
      refine mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right y.2.le))))
    (fun y hy z hz h => by
      have a := congrArg Fin.val (mem_filter.mp (mem_coe.mp hy)).2
      have b := congrArg Fin.val (mem_filter.mp (mem_coe.mp hz)).2
      change y.val % k = _ at a
      change z.val % k = _ at b
      dsimp only at h
      refine Fin.ext ?_
      rw [← Nat.div_add_mod y.val k, ← Nat.div_add_mod z.val k, a, b, h])
  simpa using this

/-- Ridges with given labels. -/
lemma fiber_le [Nonempty (Collapse.Ridge (Fin k) d)] (f : Collapse.Ridge (Fin k) d) :
    (univ.filter fun e : Collapse.Ridge (Fin N) d => Inj hk e.val ∧ im hk e = f).card ≤
      (N / k + 1) ^ d := by
  let Φ : Finset (f.val → Fin N) := Fintype.piFinset fun j => univ.filter fun y => lab hk y = j.val
  have cΦ : Φ.card ≤ (N / k + 1) ^ d := by
    rw [Fintype.card_piFinset]
    calc _ ≤ ∏ _j : f.val, (N / k + 1) := prod_le_prod' fun j _ => class_le hk j.val
      _ = _ := by rw [prod_const, card_univ, Fintype.card_coe, (mem_powersetCard.mp f.2).2]
  refine le_trans ?_ ((card_image_le (f := fun φ : f.val → Fin N => univ.image φ)).trans cΦ)
  refine card_le_card_of_injOn (fun e => e.val) (fun e he => ?_) fun _ _ _ _ h => Subtype.ext h
  obtain ⟨h1, h2⟩ := (mem_filter.mp (mem_coe.mp he)).2
  have hv := im_val hk h1
  rw [h2] at hv
  have ch : ∀ j : f.val, ∃ v ∈ e.val, lab hk v = j.val := fun j => by
    exact mem_image.mp (hv ▸ j.2 : j.val ∈ e.val.image (lab hk))
  choose φ φ1 φ2 using ch
  refine mem_coe.mpr (mem_image.mpr ⟨φ, Fintype.mem_piFinset.mpr fun j =>
    mem_filter.mpr ⟨mem_univ _, φ2 j⟩, ?_⟩)
  ext v
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    exact φ1 j
  · intro h
    have hj : lab hk v ∈ f.val := by rw [hv]; exact mem_image_of_mem _ h
    exact mem_image.mpr ⟨⟨lab hk v, hj⟩, mem_univ _, h1 (φ1 _) h (φ2 _)⟩

lemma reg_sum [Nonempty (Collapse.Ridge (Fin k) d)] (m : ℕ) (g : Collapse.Ridge (Fin k) d → ℝ)
    (g0 : ∀ f, 0 ≤ g f) : ∑ e : Collapse.Ridge (Fin N) d, (if Reg hk m e then g (im hk e) else 0) ≤
      ((N : ℝ) / k + 1) ^ d * ∑ f, g f := by
  rw [← sum_fiberwise univ (im hk), mul_sum]
  refine sum_le_sum fun f _ => ?_
  have c : ((univ.filter fun e : Collapse.Ridge (Fin N) d => Inj hk e.val ∧ im hk e = f).card : ℝ) ≤
      ((N : ℝ) / k + 1) ^ d := by
    refine le_trans (b := (((N / k + 1) ^ d : ℕ) : ℝ)) (by exact_mod_cast fiber_le hk f) ?_
    push_cast
    gcongr
    exact Nat.cast_div_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right c (g0 f))
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter]
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : im hk e = f
  · by_cases h2 : Inj hk e.val
    · simp only [h1, h2, and_self, ite_true]
      split; exacts [le_rfl, g0 f]
    · have : ¬ Reg hk m e := fun h => h2 h.2
      simp [h1, h2, this]
  · simp [h1]

lemma ridges_below (d : ℕ) : Fintype.card (Collapse.Ridge (Fin N) (d-1)) ≤ N ^ (d-1) := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

/-- Ridges with two equal labels are rare. -/
lemma repeat_card (hd : 1 ≤ d) : (univ.filter fun e : Collapse.Ridge (Fin N) d => ¬ Inj hk e.val).card ≤
    N ^ (d-1) * (d * (N / k + 1)) := by
  let Q : Finset (Σ _ : Collapse.Ridge (Fin N) (d-1), Fin N) :=
    univ.sigma fun σ => (σ.val.image (lab hk)).biUnion fun j => univ.filter fun y => lab hk y = j
  have cQ : Q.card ≤ N ^ (d-1) * (d * (N / k + 1)) := by
    rw [card_sigma]
    refine (sum_le_card_nsmul _ _ (d * (N / k + 1)) fun σ _ => ?_).trans ?_
    · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun j _ => class_le hk j).trans ?_)
      rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ (card_image_le.trans ?_)
      rw [(mem_powersetCard.mp σ.2).2]; omega
    · rw [smul_eq_mul, card_univ]; exact Nat.mul_le_mul_right _ (ridges_below d)
  have ex : ∀ e : Collapse.Ridge (Fin N) d, ∃ u, ¬ Inj hk e.val →
      u ∈ e.val ∧ ∃ v ∈ e.val, v ≠ u ∧ lab hk v = lab hk u := by
    intro e
    by_cases h : Inj hk e.val
    · have : e.val.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp e.2).2]; omega)
      exact ⟨this.choose, fun hh => absurd h hh⟩
    · have h' := h
      unfold Inj Set.InjOn at h'
      push Not at h'
      obtain ⟨a, ha, b, hb, h1, h2⟩ := h'
      exact ⟨a, fun _ => ⟨ha, b, hb, h2.symm, h1.symm⟩⟩
  choose u hu using ex
  refine le_trans ?_ cQ
  let G : Collapse.Ridge (Fin N) d → Σ _ : Collapse.Ridge (Fin N) (d-1), Fin N := fun e =>
    if h : u e ∈ e.val then ⟨star e (u e) h, u e⟩ else
      ⟨Classical.choice (by
        have : e.val.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp e.2).2]; omega)
        exact ⟨star e this.choose this.choose_spec⟩), u e⟩
  refine card_le_card_of_injOn G ?_ ?_
  · intro e he
    obtain ⟨h1, v, h2, h3, h4⟩ := hu e (mem_filter.mp (mem_coe.mp he)).2
    simp only [G]
    rw [dite_eq_left h1]
    refine mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨lab hk (u e), ?_, ?_⟩⟩)
    · exact mem_image.mpr ⟨v, mem_erase.mpr ⟨h3, h2⟩, h4⟩
    · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · intro e he f hf h
    have h1 := (hu e (mem_filter.mp (mem_coe.mp he)).2).1
    have h2 := (hu f (mem_filter.mp (mem_coe.mp hf)).2).1
    simp only [G] at h
    rw [dite_eq_left h1, dite_eq_left h2] at h
    obtain ⟨a, b⟩ := Sigma.mk.inj_iff.mp h
    have b := eq_of_heq b
    have a := congrArg Subtype.val a
    change e.val.erase (u e) = f.val.erase (u f) at a
    refine Subtype.ext ?_
    rw [← insert_erase h1, ← insert_erase h2, a, b]

/-- Ridges with a given smallest vertex. -/
lemma low_card (hd : 1 ≤ d) (y : Fin N) :
    (univ.filter fun e : Collapse.Ridge (Fin N) d => low e.val = y.val).card ≤ N ^ (d-1) := by
  have mem : ∀ e : Collapse.Ridge (Fin N) d, low e.val = y.val → y ∈ e.val := by
    intro e h
    obtain ⟨v, hv, hl⟩ := low_mem (e := e.val)
      (card_pos.mp (by rw [(mem_powersetCard.mp e.2).2]; omega))
    have : v = y := Fin.ext (hl.trans h)
    rwa [this] at hv
  have h := hit_card hd ({y} : Finset (Fin N))
  rw [card_singleton, one_mul] at h
  refine (card_le_card fun e he => ?_).trans (h.trans (Nat.choose_le_pow _ _))
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [disjoint_singleton_right, not_not]
  exact mem e (mem_filter.mp he).2

lemma hub_sum (hd : 1 ≤ d) (hN : 0 < N) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ e : Collapse.Ridge (Fin N) d, (if 1 ≤ low e.val ∧ low e.val < m then
      log ((N : ℝ) / low e.val) else 0) ≤ (N : ℝ) ^ (d-1) * (4 * √(N * m)) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  let F : Fin N → ℝ := fun y => if 1 ≤ y.val ∧ y.val < m then log ((N : ℝ) / y.val) else 0
  have F0 : ∀ y, 0 ≤ F y := by
    intro y; simp only [F]; split
    · next h =>
      refine log_nonneg ((one_le_div (by exact_mod_cast h.1)).mpr ?_)
      exact_mod_cast y.2.le
    · exact le_rfl
  have lt : ∀ e : Collapse.Ridge (Fin N) d, low e.val < N := by
    intro e
    obtain ⟨v, _, hl⟩ := low_mem (e := e.val)
      (card_pos.mp (by rw [(mem_powersetCard.mp e.2).2]; omega))
    rw [← hl]; exact v.2
  calc _ = ∑ e : Collapse.Ridge (Fin N) d, F ⟨low e.val, lt e⟩ := rfl
    _ = ∑ y, ∑ e ∈ univ.filter (fun e : Collapse.Ridge (Fin N) d => (⟨low e.val, lt e⟩ : Fin N) = y),
        F ⟨low e.val, lt e⟩ := (sum_fiberwise _ _ _).symm
    _ ≤ ∑ y, (N : ℝ) ^ (d-1) * F y := by
        refine sum_le_sum fun y _ => ?_
        rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).2], sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (F0 y)
        have := low_card hd y
        have e : (univ.filter fun e : Collapse.Ridge (Fin N) d => (⟨low e.val, lt e⟩ : Fin N) = y) =
            univ.filter fun e : Collapse.Ridge (Fin N) d => low e.val = y.val := by
          ext e; simp [Fin.ext_iff]
        rw [e]; exact_mod_cast this
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hub_loss hN hm hmN) (by positivity)

lemma kl_nonneg {L T : ℕ} (t : Tpl k d L T) (hL : 0 < L) (e : Collapse.Ridge (Fin k) d) : 0 ≤ kl t e := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h : ∀ β, t.level e β - 1 / L ≤ t.level e β * log (L * t.level e β) := by
    intro β
    rcases (t.level_nonneg e β).eq_or_lt with h | h
    · rw [← h]; simp
    · have := one_sub_inv_le_log_of_pos (mul_pos L0 h)
      have h2 := mul_le_mul_of_nonneg_left this h.le
      refine le_trans (le_of_eq ?_) h2
      field_simp
  refine le_trans (le_of_eq ?_) (sum_le_sum fun β _ => h β)
  rw [sum_sub_distrib, t.level_sum]
  simp [L0.ne']

lemma excess_nonneg {L T : ℕ} (t : Tpl k d L T) (θ : ℝ) (e : Collapse.Ridge (Fin k) d) : 0 ≤ excess t θ e :=
  sum_nonneg fun a _ => by split; exacts [le_rfl, t.nonneg e a]

/-- Markov's inequality for the defect. -/
lemma excess_sum {L T : ℕ} (t : Tpl k d L T) {θ : ℝ} (hθ : 0 < θ)
    (h0 : 0 < Fintype.card (Collapse.Ridge (Fin k) d)) :
    ∑ e, excess t θ e ≤ Fintype.card (Collapse.Ridge (Fin k) d) * (t.defect / θ) := by
  have R0 : (0 : ℝ) < Fintype.card (Collapse.Ridge (Fin k) d) := by exact_mod_cast h0
  rw [Tpl.defect, div_div, mul_div_assoc', mul_div_mul_left _ _ R0.ne', sum_div]
  refine sum_le_sum fun e _ => ?_
  rw [excess, sum_div]
  refine sum_le_sum fun a _ => ?_
  rw [le_div_iff₀ hθ]
  split
  · rw [zero_mul]; exact mul_nonneg (t.nonneg e a) (le_max_right _ _)
  · next h =>
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) (t.nonneg e a)
    linarith [not_le.mp h]

/-- **The total loss.** -/
theorem loss [Nonempty (Collapse.Ridge (Fin k) d)] {L T h m : ℕ} (t : Tpl k d L T) (hd : 1 ≤ d)
    (hL : 0 < L) (hh : 0 < h) (hN : 0 < N) (hm : 1 ≤ m) (hmN : m ≤ N) (hLN : L * h ≤ N)
    {η θ a c : ℝ} (h0 : 0 < η) (h1 : η < 1) (hθ : 0 < θ)
    (ha : log N - log ((L * h : ℕ) : ℝ) ≤ a) (hc : log N - log m ≤ c) (ha0 : 0 ≤ a) :
    (slots N d : ℝ) * (log N - a + log (1 - η)) - ∑ e : Collapse.Ridge (Fin N) d, gain hk t h m η θ e ≤
      ((N : ℝ) / k + 1) ^ d * (Fintype.card (Collapse.Ridge (Fin k) d) *
        (t.cost + (c - log η) * (t.defect / θ))) +
      (N : ℝ) ^ (d-1) * (4 * √(N * m)) + c * ((N : ℝ) ^ (d-1) * (d * (N / k + 1))) := by
  have Nr : (0 : ℝ) < N := by exact_mod_cast hN
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have c0 : 0 ≤ c := (sub_nonneg.mpr (log_le_log mr (by exact_mod_cast hmN))).trans hc
  have lη : log η ≤ 0 := log_nonpos h0.le h1.le
  have lη' : log (1 - η) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have cη : 0 ≤ c - log η := by linarith
  have Lh : (0 : ℝ) < ((L * h : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL hh
  have lLh : log ((L * h : ℕ) : ℝ) ≤ log N := log_le_log Lh (by exact_mod_cast hLN)
  let g : Collapse.Ridge (Fin k) d → ℝ := fun f => kl t f + (c - log η) * excess t θ f
  have g0 : ∀ f, 0 ≤ g f := fun f =>
    add_nonneg (kl_nonneg t hL f) (mul_nonneg cη (excess_nonneg t θ f))
  have hR : 0 < Fintype.card (Collapse.Ridge (Fin k) d) := Fintype.card_pos
  have R0 : (0 : ℝ) < Fintype.card (Collapse.Ridge (Fin k) d) := by exact_mod_cast hR
  have gs : ∑ f, g f ≤ Fintype.card (Collapse.Ridge (Fin k) d) *
      (t.cost + (c - log η) * (t.defect / θ)) := by
    simp only [g]
    rw [sum_add_distrib, ← mul_sum, mul_add]
    have e1 : ∑ f, kl t f = Fintype.card (Collapse.Ridge (Fin k) d) * t.cost := by
      rw [Tpl.cost, mul_div_cancel₀ _ R0.ne']; rfl
    have e2 := mul_le_mul_of_nonneg_left (excess_sum t hθ hR) cη
    rw [e1]; linarith
  have one : ∀ e : Collapse.Ridge (Fin N) d,
      (if 1 ≤ low e.val then log N - a + log (1 - η) else 0) - gain hk t h m η θ e ≤
      (if Reg hk m e then g (im hk e) else 0) +
        (if 1 ≤ low e.val ∧ low e.val < m then log ((N : ℝ) / low e.val) else 0) +
        (if ¬ Inj hk e.val then c else 0) := by
    intro e
    have i3 : (0 : ℝ) ≤ if ¬ Inj hk e.val then c else 0 := by split; exacts [c0, le_rfl]
    by_cases hr : Reg hk m e
    · have l1 : 1 ≤ low e.val := hm.trans hr.1
      have n2 : ¬ (1 ≤ low e.val ∧ low e.val < m) := fun hh => by have := hr.1; omega
      rw [gain, ite_eq_left hr, ite_eq_left hr, ite_eq_left l1, ite_eq_right n2]
      have o0 := excess_nonneg t θ (im hk e)
      have : excess t θ (im hk e) * (log ((L * h : ℕ) : ℝ) - log m - log η) ≤
          (c - log η) * excess t θ (im hk e) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) o0
      simp only [g]
      linarith
    · rw [gain, ite_eq_right hr, ite_eq_right hr, zz]
      rcases Nat.eq_zero_or_pos (low e.val) with l0 | l0
      · simp only [l0]; simpa using i3
      · replace l0 : 1 ≤ low e.val := l0
        have ln : low e.val ≠ 0 := by omega
        rcases Nat.lt_or_ge (low e.val) m with l2 | l2
        · have lr : (0 : ℝ) < low e.val := by exact_mod_cast l0
          rw [ite_eq_left l0, ite_eq_right ln, ite_eq_left l2, ite_eq_left ⟨l0, l2⟩,
            log_div Nr.ne' lr.ne']
          linarith
        · have ni : ¬ Inj hk e.val := fun hh => hr ⟨l2, hh⟩
          rw [ite_eq_left l0, ite_eq_right ln, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left ni]
          linarith
  have tot := sum_le_sum fun (e : Collapse.Ridge (Fin N) d) (_ : e ∈ univ) => one e
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib] at tot
  have f1 : ∑ e : Collapse.Ridge (Fin N) d, (if 1 ≤ low e.val then log N - a + log (1 - η) else 0) =
      slots N d * (log N - a + log (1 - η)) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← free_card hd hN]; rfl
  have f2 : ∑ e : Collapse.Ridge (Fin N) d, (if ¬ Inj hk e.val then c else 0) ≤
      c * ((N : ℝ) ^ (d-1) * (d * (N / k + 1))) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ c0
    refine le_trans (b := ((N ^ (d-1) * (d * (N / k + 1)) : ℕ) : ℝ))
      (by exact_mod_cast repeat_card hk hd) ?_
    push_cast
    gcongr
    exact Nat.cast_div_le
  rw [f1] at tot
  have f3 := reg_sum (N := N) hk m g g0
  have f4 := mul_le_mul_of_nonneg_left gs (show 0 ≤ ((N : ℝ) / k + 1) ^ d by positivity)
  have f5 := hub_sum (d := d) hd hN hm hmN
  linarith

end Rarity.Rate
