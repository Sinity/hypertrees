/- SPDX-License-Identifier: Apache-2.0 -/
import Schedule

/-! Many codes with the same roots give a template on the `n` vertices. -/
noncomputable section
namespace Rarity.Rate
open Finset
open Real (log log_pow log_mul log_div log_le_log)
open scoped Classical
variable {n d : ℕ}

lemma ridge_card (n d : ℕ) : Fintype.card (Collapse.Ridge (Fin n) d) = n.choose d := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

/-- Few ridges meet a bounded set of vertices. -/
lemma hit_card (hd : 1 ≤ d) (Y : Finset (Fin n)) :
    (Codes.hit (d := d) Y).card ≤ Y.card * n.choose (d-1) := by
  have sub : Codes.hit (d := d) Y ⊆ Y.biUnion fun y => univ.filter fun e => y ∈ e.val := by
    intro e he
    obtain ⟨y, h1, h2⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    exact mem_biUnion.mpr ⟨y, h2, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun y _ => ?_))
  have : n.choose (d-1) = ((univ : Finset (Fin n)).powersetCard (d-1)).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [this]
  refine card_le_card_of_injOn (fun e => e.val.erase y) ?_ ?_
  · intro e he
    refine mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, ?_⟩)
    rw [card_erase_of_mem (mem_filter.mp (mem_coe.mp he)).2, (mem_powersetCard.mp e.2).2]
  · intro e he f hf h
    have a := (mem_filter.mp (mem_coe.mp he)).2
    have b := (mem_filter.mp (mem_coe.mp hf)).2
    refine Subtype.ext ?_
    rw [← insert_erase a, ← insert_erase b]
    exact congrArg (insert y) h

/-- Values of one level. -/
lemma level_card {b L : ℕ} (hb : 0 < b) (hL : 0 < L) (β : Fin L) :
    ((univ.filter fun x : Fin b => L * x.val / b = β.val).card : ℝ) ≤ b / L + 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h : (univ.filter fun x : Fin b => L * x.val / b = β.val).card ≤
      (Finset.Icc (β.val * b / L) ((β.val + 1) * b / L)).card := by
    refine card_le_card_of_injOn (fun x => x.val) ?_ fun x _ y _ h => Fin.ext h
    intro x hx
    have h1 := (mem_filter.mp (mem_coe.mp hx)).2
    have h2 := Nat.div_mul_le_self (L * x.val) b
    have h3 := Nat.lt_div_mul_add (a := L * x.val) hb
    rw [h1] at h2 h3
    refine mem_coe.mpr (mem_Icc.mpr ⟨Nat.div_le_of_le_mul h2, ?_⟩)
    rw [Nat.le_div_iff_mul_le hL]
    nlinarith
  rw [Nat.card_Icc] at h
  have a1 : (((β.val + 1) * b / L : ℕ) : ℝ) ≤ (β.val + 1) * b / L := by
    have := Nat.cast_div_le (α := ℝ) (m := (β.val + 1) * b) (n := L)
    push_cast at this; exact this
  have a2 : (β.val : ℝ) * b / L ≤ ((β.val * b / L : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ L0]
    have := Nat.lt_div_mul_add (a := β.val * b) hL
    have h2 : ((β.val * b : ℕ) : ℝ) ≤ ((β.val * b / L * L + L : ℕ) : ℝ) := by exact_mod_cast this.le
    push_cast at h2; linarith
  have a3 : ((univ.filter fun x : Fin b => L * x.val / b = β.val).card : ℝ) + ((β.val * b / L : ℕ) : ℝ) ≤
      (((β.val + 1) * b / L : ℕ) : ℝ) + 1 := by
    have := Nat.div_le_div_right (c := L) (show β.val * b ≤ (β.val + 1) * b by nlinarith)
    exact_mod_cast (by omega : (univ.filter fun x : Fin b => L * x.val / b = β.val).card +
      β.val * b / L ≤ (β.val + 1) * b / L + 1)
  have a4 : ((β.val : ℝ) + 1) * b / L = β.val * b / L + b / L := by ring
  linarith

/-- The codes with a common schedule. -/
theorem common (hd : 1 ≤ d) (S : Finset (Collapse.Ridge (Fin n) d)) (K : ℕ) {w : ℕ} (hw : n ≤ K * w)
    (hn : (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).Nonempty) :
    ∃ (a : Sched n d K (n.choose d)) (X : Finset (Collapse.Ridge (Fin n) d → Fin (n - d)))
      (pos : (Collapse.Ridge (Fin n) d → Fin (n - d)) → Collapse.Ridge (Fin n) d → ℕ),
      X.Nonempty ∧ (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card ≤
        (n.choose d + 1) ^ (K * n.choose (d-1)) * X.card ∧
      ∀ x ∈ X, ∀ e, (x e).val ≤ (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val,
        tau a (exr e v y) (pos x (exr e v y)) < tau a e (pos x e)).card + d * w := by
  set Z := Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d) with hZ
  have hP : S.card ≤ n.choose d := by rw [← ridge_card]; exact card_le_univ _
  have each : ∀ x : Collapse.Ridge (Fin n) d → Fin (n - d), ∃ (a : Sched n d K (n.choose d))
      (pos : Collapse.Ridge (Fin n) d → ℕ), x ∈ Z → ∀ e ∈ S,
      (x e).val < (univ.filter fun y : Fin n => y ∉ e.val ∧ ∀ v ∈ e.val,
        tau a (exr e v y) (pos (exr e v y)) < tau a e (pos e)).card + d * w := by
    intro x
    by_cases hx : x ∈ Z
    · have pk := (mem_filter.mp hx).2.2
      obtain ⟨B, r⟩ := pk.run (Collapse.policy _)
      obtain ⟨a, pos, h⟩ := schedule hd r.path hw hP
      exact ⟨a, pos, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun _ => 0, fun h => absurd h hx⟩
  choose a pos h using each
  obtain ⟨a0, ha0, hm⟩ := exists_max_image (Z.image a) (fun a0 => (Z.filter (a · = a0)).card)
    (hn.image a)
  obtain ⟨x0, hx0, rfl⟩ := mem_image.mp ha0
  refine ⟨a x0, Z.filter (a · = a x0), pos, ⟨x0, mem_filter.mpr ⟨hx0, rfl⟩⟩, ?_, ?_⟩
  · have c1 : Z.card = ∑ a1 ∈ Z.image a, (Z.filter (a · = a1)).card :=
      card_eq_sum_card_image a Z
    have c2 : (Z.image a).card ≤ (n.choose d + 1) ^ (K * n.choose (d-1)) := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ridge_card, ← pow_mul]
    rw [c1]
    refine (sum_le_card_nsmul _ _ _ hm).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ c2
  · intro x hx e
    obtain ⟨hx, hax⟩ := mem_filter.mp hx
    by_cases he : e ∈ S
    · have := h x hx e he
      rw [hax] at this
      exact this.le
    · rw [(mem_filter.mp hx).2.1 e he]; exact Nat.zero_le _

/-- **A template from the codes.** -/
theorem converse (hd : 1 ≤ d) (hdn : d < n) (S : Finset (Collapse.Ridge (Fin n) d)) {K L w r : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hw : n ≤ K * w)
    (hn : (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ t : Tpl n d L (n.choose d + 2), t.cost + lam * t.defect ≤
      ((n.choose (d-1) : ℝ) * (r * log (L * (d * K + 1)) + K * log (n.choose d + 1)) -
        log (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card) /
          n.choose d + log (n + 2 * L) +
      lam * ((1 / L + d / n + d * w / n) +
        L * (d * K + 1) * d * √(L * (d * K + 1) / r)) := by
  obtain ⟨a, X, pos, hX, cX, thr⟩ := common hd S K hw hn
  obtain ⟨tm, htm⟩ := list_vals a
  have idx := fun (x : Collapse.Ridge (Fin n) d → Fin (n - d)) (e : Collapse.Ridge (Fin n) d) =>
    htm e _ (tau_mem a e (pos x e))
  choose i hi using idx
  have hb : 0 < n - d := Nat.sub_pos_of_lt hdn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have b0 : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast hb
  have bn : (((n - d : ℕ) : ℝ)) + d = n := by exact_mod_cast Nat.sub_add_cancel hdn.le
  have D0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hdn.le
  haveI : Nonempty X := hX.coe_sort
  let F : Codes n d (n - d) L (d * K + 1) (n.choose d + 2) :=
    { Ω := X
      u := fun x => x.val
      inj := Subtype.val_injective
      lev := fun x => ⟨L * x.val / (n - d), by
        rw [Nat.div_lt_iff_lt_mul hb]; exact Nat.mul_lt_mul_of_pos_left x.2 hL⟩
      i := fun x => i x.val
      tm := tm
      sz := ((n - d : ℕ) : ℝ) / L + 2
      sz_pos := by positivity
      lev_le := fun β => by
        refine le_trans (le_of_eq ?_) (level_card hb hL β)
        simp only [Fin.ext_iff] }
  have R : Fintype.card (Collapse.Ridge (Fin n) d) = n.choose d := ridge_card n d
  have R0 : 0 < Fintype.card (Collapse.Ridge (Fin n) d) := by rw [R]; exact Nat.choose_pos hdn.le
  -- the threshold inequality
  have T : ∀ (ω : F.Ω) e, ((F.lev (F.u ω e)).val + 1 : ℝ) / L ≤
      F.avail ω e (F.tm e (F.i ω e)).val + (1 / L + d / n + d * w / n) := by
    intro ω e
    have h1 := thr ω.val ω.2 e
    have av : F.avail ω e (F.tm e (F.i ω e)).val = ((univ.filter fun y : Fin n => y ∉ e.val ∧
        ∀ v ∈ e.val, tau a (exr e v y) (pos ω.val (exr e v y)) < tau a e (pos ω.val e)).card : ℝ) / n := by
      rw [Codes.avail]
      congr 1
      rw [← filter_filter, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_boole]
      have hh : (∀ v ∈ e.val, (F.tm (exr e v y) (F.i ω (exr e v y))).val < (F.tm e (F.i ω e)).val) ↔
          ∀ v ∈ e.val, tau a (exr e v y) (pos ω.val (exr e v y)) < tau a e (pos ω.val e) :=
        forall₂_congr fun v _ => by
          change (tm _ (i ω.val _)).val < (tm e (i ω.val e)).val ↔ _
          rw [hi, hi]
      simp only [hh]
      split <;> simp
    rw [av]
    set A := (univ.filter fun y : Fin n => y ∉ e.val ∧
        ∀ v ∈ e.val, tau a (exr e v y) (pos ω.val (exr e v y)) < tau a e (pos ω.val e)).card
    have xb : ((ω.val e).val : ℝ) ≤ ((n - d : ℕ) : ℝ) := by exact_mod_cast (ω.val e).2.le
    have h1' : ((ω.val e).val : ℝ) ≤ A + d * w := by exact_mod_cast h1
    have l1 : ((F.lev (F.u ω e)).val : ℝ) ≤ L * (ω.val e).val / ((n - d : ℕ) : ℝ) := by
      have := Nat.cast_div_le (α := ℝ) (m := L * (ω.val e).val) (n := n - d)
      push_cast [-Nat.cast_sub] at this
      exact this
    set x : ℝ := ((ω.val e).val : ℝ)
    have x0 : 0 ≤ x := Nat.cast_nonneg _
    generalize ((n - d : ℕ) : ℝ) = b at *
    have l2 : (((F.lev (F.u ω e)).val : ℝ) + 1) / L ≤ x / b + 1 / L := by
      rw [add_div]
      refine add_le_add_left ?_ _
      rw [div_le_iff₀ L0]
      refine l1.trans (le_of_eq (by ring))
    have l3 : x / b ≤ x / n + d / n := by
      rw [← add_div, div_le_div_iff₀ b0 n0, ← bn]
      nlinarith [mul_le_mul_of_nonneg_right xb (Nat.cast_nonneg (α := ℝ) d)]
    have l4 : x / n ≤ A / n + d * w / n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right h1' n0.le
    linarith
  obtain ⟨Y, hY, md⟩ := F.mean_defect (by omega : 0 < n) hr R0 (by positivity) T
  have mc := F.mean_cost Y hL R0
  have O0 : (0 : ℝ) < Fintype.card F.Ω := by exact_mod_cast Fintype.card_pos
  have cO : Fintype.card F.Ω = X.card := Fintype.card_coe X
  have LM : (1 : ℝ) ≤ L * ((d * K + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hL (Nat.succ_pos (d * K))
  have lm := Real.log_nonneg LM
  have hc : ((Codes.hit (d := d) Y).card : ℝ) ≤ r * n.choose (d-1) := by
    exact_mod_cast (hit_card hd Y).trans (Nat.mul_le_mul_right _ hY)
  have lX : log (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card ≤
      n.choose (d-1) * (K * log (n.choose d + 1)) + log X.card := by
    have c0 : (0 : ℝ) < (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card := by
      exact_mod_cast hn.card_pos
    have X0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
    have := log_le_log c0 (show _ ≤ ((n.choose d : ℝ) + 1) ^ (K * n.choose (d-1)) * X.card by
      exact_mod_cast cX)
    rw [log_mul (by positivity) X0.ne', log_pow] at this
    push_cast at this
    linarith
  have mc2 : (∑ ω, (F.tpl Y ω).cost) / Fintype.card F.Ω ≤
      ((n.choose (d-1) : ℝ) * (r * log (L * (d * K + 1)) + K * log (n.choose d + 1)) -
        log (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card) /
          n.choose d + log (n + 2 * L) := by
    refine mc.trans (add_le_add ?_ ?_)
    · rw [R, cO]
      refine div_le_div_of_nonneg_right ?_ D0.le
      have := mul_le_mul_of_nonneg_right hc lm
      push_cast at this ⊢
      linarith
    · refine log_le_log (mul_pos L0 F.sz_pos) ?_
      change (L : ℝ) * (((n - d : ℕ) : ℝ) / L + 2) ≤ _
      have : (L : ℝ) * (((n - d : ℕ) : ℝ) / L + 2) = ((n - d : ℕ) : ℝ) + 2 * L := by field_simp
      rw [this]
      have := Nat.cast_nonneg (α := ℝ) d
      linarith
  push_cast at md
  have tot : (∑ ω, ((F.tpl Y ω).cost + lam * (F.tpl Y ω).defect)) / Fintype.card F.Ω ≤
      ((n.choose (d-1) : ℝ) * (r * log (L * (d * K + 1)) + K * log (n.choose d + 1)) -
        log (Collapse.codes Collapse.inc S (Collapse.facets (Fin n) d) (n - d)).card) /
          n.choose d + log (n + 2 * L) +
      lam * ((1 / L + d / n + d * w / n) +
        L * (d * K + 1) * d * √(L * (d * K + 1) / r)) := by
    rw [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
    exact add_le_add mc2 (mul_le_mul_of_nonneg_left md hlam)
  rw [div_le_iff₀ O0] at tot
  by_contra hc
  push Not at hc
  have := sum_lt_sum_of_nonempty (univ_nonempty (α := F.Ω)) fun ω _ => hc (F.tpl Y ω)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card F.Ω : ℝ)] at this
  exact absurd tot (not_le.mpr this)

end Rarity.Rate
