/- SPDX-License-Identifier: Apache-2.0 -/
import Tpl

/-! A family of codes with common times gives a template: small cost if the family is large,
small defect if every code satisfies the threshold inequality. -/
noncomputable section
namespace Rarity.Rate
open Finset
open Real (log log_pow log_mul log_div log_prod log_le_log log_le_sub_one_of_pos)
open scoped Classical

lemma sum_is {Ω C : Type} [Fintype C] {n d : ℕ} (col : Ω → Collapse.Ridge (Fin n) d → C)
    (e : Collapse.Ridge (Fin n) d) (A : C → Prop) (x : Ω) :
    ∑ c ∈ univ.filter A, is col e c x = if A (col x e) then 1 else 0 := by
  rw [sum_filter, sum_eq_single (col x e)]
  · simp [is]
  · intro c _ hc; simp [is, hc.symm]
  · intro h; exact absurd (mem_univ _) h

/-- Codes and times. `u ω e` is the number of missed facets, `i ω e` the index of the time. -/
structure Codes (n d b L m T : ℕ) where
  Ω : Type
  [fin : Fintype Ω]
  [ne : Nonempty Ω]
  u : Ω → Collapse.Ridge (Fin n) d → Fin b
  inj : Function.Injective u
  /-- Level of a value. -/
  lev : Fin b → Fin L
  i : Ω → Collapse.Ridge (Fin n) d → Fin m
  tm : Collapse.Ridge (Fin n) d → Fin m → Fin T
  /-- Bound for the number of values with one level. -/
  sz : ℝ
  sz_pos : 0 < sz
  lev_le : ∀ β, ((univ.filter (lev · = β)).card : ℝ) ≤ sz

attribute [instance] Codes.fin Codes.ne

namespace Codes
variable {n d b L m T : ℕ} (F : Codes n d b L m T)

abbrev Col (_ : Codes n d b L m T) := Fin L × Fin m

def col (ω : F.Ω) (e : Collapse.Ridge (Fin n) d) : Fin L × Fin m := (F.lev (F.u ω e), F.i ω e)

/-- The conditional template. -/
def tpl (Y : Finset (Fin n)) (ω : F.Ω) : Tpl n d L T :=
  push (fun e c => cond (view F.col Y) (is F.col e c) ω)
    (fun e c => cond_nonneg (is_nonneg F.col e c) ω) (fun e => cond_is_sum F.col Y e ω)
    (fun e c => (c.1, F.tm e c.2))

lemma tpl_before (Y : Finset (Fin n)) (ω : F.Ω) (e : Collapse.Ridge (Fin n) d) (s : ℕ) :
    (F.tpl Y ω).before e s =
      cond (view F.col Y) (fun x => if (F.tm e (F.col x e).2).val < s then 1 else 0) ω := by
  rw [tpl, push_before, ← sum_filter, ← cond_finsum]
  congr 1
  funext x
  convert sum_is F.col e (fun c => (F.tm e c.2).val < s) x

lemma tpl_level (Y : Finset (Fin n)) (ω : F.Ω) (e : Collapse.Ridge (Fin n) d) (β : Fin L) :
    (F.tpl Y ω).level e β =
      cond (view F.col Y) (fun x => if F.lev (F.u x e) = β then 1 else 0) ω := by
  rw [tpl, push_level, ← sum_filter, ← cond_finsum]
  congr 1
  funext x
  convert sum_is F.col e (fun c => c.1 = β) x
  rfl

/-- The number of ridges which meet `Y`. -/
def hit (Y : Finset (Fin n)) : Finset (Collapse.Ridge (Fin n) d) := univ.filter fun e => ¬ Disjoint e.val Y

lemma view_card (Y : Finset (Fin n)) : ((univ : Finset F.Ω).image (view F.col Y)).card ≤
    (L * m) ^ (hit (d := d) Y).card := by
  have : ((univ : Finset F.Ω).image (view F.col Y)).card ≤
      Fintype.card (hit (d := d) Y → Fin L × Fin m) := by
    have h : ((univ : Finset F.Ω).image (view F.col Y)) ⊆
        (univ : Finset (hit (d := d) Y → Fin L × Fin m)).image
          (fun f e => if h : e ∈ hit Y then some (f ⟨e, h⟩) else none) := by
      intro g hg
      obtain ⟨ω, _, rfl⟩ := mem_image.mp hg
      refine mem_image.mpr ⟨fun e => F.col ω e.val, mem_univ _, ?_⟩
      funext e
      by_cases h : Disjoint e.val Y <;> simp [view, hit, h]
    exact (card_le_card h).trans card_image_le
  simpa using this

/-- Entropy of the levels, given the view. -/
theorem levels (Y : Finset (Fin n)) :
    ∑ ω, ∑ e, ∑ β, (F.tpl Y ω).level e β * log ((F.tpl Y ω).level e β) ≤
      Fintype.card F.Ω * ((hit (d := d) Y).card * log (L * m) - log (Fintype.card F.Ω) +
        Fintype.card (Collapse.Ridge (Fin n) d) * log F.sz) := by
  set ρ := view F.col Y
  set O : ℝ := (Fintype.card F.Ω : ℝ) with hO
  have O0 : 0 < O := by rw [hO]; exact_mod_cast Fintype.card_pos
  set R : ℝ := (Fintype.card (Collapse.Ridge (Fin n) d) : ℝ) with hR
  let ps : F.Ω → Collapse.Ridge (Fin n) d → Fin L → ℝ := fun ω e β => (F.tpl Y ω).level e β
  have pk : ∀ e β, Known ρ (fun ω => ps ω e β) := fun e β x y h => by
    simp only [ps, tpl_level]; exact cond_known ρ _ x y h
  have p0 : ∀ ω e β, 0 ≤ ps ω e β := fun ω e β => (F.tpl Y ω).level_nonneg e β
  have own : ∀ ω e, 0 < ps ω e (F.lev (F.u ω e)) := by
    intro ω e
    simp only [ps, tpl_level, cond, mean]
    refine div_pos (sum_pos' (fun x _ => by split <;> norm_num) ⟨ω, by simp, by simp⟩) ?_
    refine Nat.cast_pos.mpr (card_pos.mpr ⟨ω, by simp⟩)
  let W : F.Ω → ℝ := fun ω => ∏ e, ps ω e (F.lev (F.u ω e)) / F.sz
  have W0 : ∀ ω, 0 < W ω := fun ω => prod_pos fun e _ => div_pos (own ω e) F.sz_pos
  set Q := (univ : Finset F.Ω).image ρ with hQ
  have Q0 : (0 : ℝ) < Q.card := by
    have h2 : (univ : Finset F.Ω).Nonempty := univ_nonempty
    exact_mod_cast card_pos.mpr (h2.image ρ)
  have WQ : ∑ ω, W ω ≤ Q.card := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := Q) (g := ρ) fun x hx => mem_image_of_mem ρ hx]
    calc _ ≤ ∑ _k ∈ Q, (1 : ℝ) := sum_le_sum fun k hk => ?_
      _ = _ := by simp
    obtain ⟨ω0, _, rfl⟩ := mem_image.mp hk
    calc _ = ∑ ω ∈ univ.filter (ρ · = ρ ω0), ∏ e, ps ω0 e (F.lev (F.u ω e)) / F.sz :=
          sum_congr rfl fun ω hω => prod_congr rfl fun e _ => by
            have := pk e (F.lev (F.u ω e)) ω ω0 (mem_filter.mp hω).2
            dsimp only at this
            rw [this]
      _ = ∑ f ∈ (univ.filter (ρ · = ρ ω0)).image F.u, ∏ e, ps ω0 e (F.lev (f e)) / F.sz :=
          by rw [sum_image fun x _ y _ h => F.inj h]
      _ ≤ ∑ f : Collapse.Ridge (Fin n) d → Fin b, ∏ e, ps ω0 e (F.lev (f e)) / F.sz :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ =>
            prod_nonneg fun e _ => div_nonneg (p0 _ _ _) F.sz_pos.le
      _ = ∏ e, ∑ x : Fin b, ps ω0 e (F.lev x) / F.sz := by
          rw [prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun e _ => sum_nonneg fun x _ =>
            div_nonneg (p0 _ _ _) F.sz_pos.le) fun e _ => ?_
          rw [← sum_div, div_le_one F.sz_pos, ← sum_fiberwise univ F.lev]
          calc _ = ∑ β, ((univ.filter (F.lev · = β)).card : ℝ) * ps ω0 e β := by
                refine sum_congr rfl fun β _ => ?_
                rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
            _ ≤ ∑ β, F.sz * ps ω0 e β :=
                sum_le_sum fun β _ => mul_le_mul_of_nonneg_right (F.lev_le β) (p0 _ _ _)
            _ = F.sz := by rw [← mul_sum, (F.tpl Y ω0).level_sum e, mul_one]
  have gibbs : ∑ ω, log (W ω) ≤ O * (log Q.card - log O) := by
    have one : ∀ ω, log (W ω) ≤ W ω * (O / Q.card) - 1 + (log Q.card - log O) := by
      intro ω
      have := log_le_sub_one_of_pos (x := W ω * (O / Q.card)) (mul_pos (W0 ω) (div_pos O0 Q0))
      rw [log_mul (W0 ω).ne' (div_pos O0 Q0).ne', log_div O0.ne' Q0.ne'] at this
      linarith
    refine (sum_le_sum fun ω _ => one ω).trans ?_
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← hO]
    have : (∑ ω, W ω) * (O / Q.card) ≤ O := by
      calc _ ≤ Q.card * (O / Q.card) := mul_le_mul_of_nonneg_right WQ (by positivity)
        _ = O := by field_simp
    linarith
  have lw : ∀ ω, log (W ω) = ∑ e, log (ps ω e (F.lev (F.u ω e))) - R * log F.sz := by
    intro ω
    simp only [W]
    rw [log_prod fun e _ => (div_pos (own ω e) F.sz_pos).ne',
      sum_congr rfl fun e _ => log_div (own ω e).ne' F.sz_pos.ne', sum_sub_distrib]
    simp [hR]
  have sw : ∑ ω, ∑ e, log (ps ω e (F.lev (F.u ω e))) =
      ∑ ω, ∑ e, ∑ β, ps ω e β * log (ps ω e β) := by
    rw [sum_comm, sum_comm (s := (univ : Finset F.Ω))]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    have : ∀ β, ∑ ω, ps ω e β * log (ps ω e β) =
        ∑ ω, (if F.lev (F.u ω e) = β then 1 else 0) * log (ps ω e β) := by
      intro β
      have := cond_sum (π := ρ) (f := fun x => if F.lev (F.u x e) = β then 1 else 0)
        (h := fun ω => log (ps ω e β)) (fun x y h => by
          have := pk e β x y h
          dsimp only at this ⊢; rw [this])
      rw [← this]
      exact sum_congr rfl fun ω _ => by simp only [ps, tpl_level]; rfl
    rw [sum_congr rfl fun β _ => this β, sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp
  have cq : log Q.card ≤ (hit (d := d) Y).card * log (L * m) := by
    rw [← log_pow]
    refine log_le_log Q0 ?_
    exact_mod_cast F.view_card Y
  rw [sum_congr rfl fun ω _ => lw ω, sum_sub_distrib, sw, sum_const, card_univ, nsmul_eq_mul,
    ← hO] at gibbs
  have := mul_le_mul_of_nonneg_left cq O0.le
  change ∑ ω, ∑ e, ∑ β, ps ω e β * log (ps ω e β) ≤ _
  linarith

/-- Mean cost of the conditional templates. -/
theorem mean_cost (Y : Finset (Fin n)) (hL : 0 < L)
    (hR : 0 < Fintype.card (Collapse.Ridge (Fin n) d)) :
    (∑ ω, (F.tpl Y ω).cost) / Fintype.card F.Ω ≤
      ((hit (d := d) Y).card * log (L * m) - log (Fintype.card F.Ω)) /
        Fintype.card (Collapse.Ridge (Fin n) d) + log (L * F.sz) := by
  have O0 : (0 : ℝ) < Fintype.card F.Ω := by exact_mod_cast Fintype.card_pos
  have R0 : (0 : ℝ) < Fintype.card (Collapse.Ridge (Fin n) d) := by exact_mod_cast hR
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have e : ∀ ω, (F.tpl Y ω).cost = (∑ e, ∑ β, (F.tpl Y ω).level e β *
      log ((F.tpl Y ω).level e β)) / Fintype.card (Collapse.Ridge (Fin n) d) + log L := by
    intro ω
    rw [Tpl.cost, div_add' _ _ _ R0.ne']
    congr 1
    have : ∀ e, ∑ β, (F.tpl Y ω).level e β * log (L * (F.tpl Y ω).level e β) =
        ∑ β, (F.tpl Y ω).level e β * log ((F.tpl Y ω).level e β) + log L := by
      intro e
      have l1 : log (L : ℝ) = ∑ β, (F.tpl Y ω).level e β * log L := by
        rw [← sum_mul, (F.tpl Y ω).level_sum e, one_mul]
      rw [l1, ← sum_add_distrib]
      refine sum_congr rfl fun β _ => ?_
      rcases ((F.tpl Y ω).level_nonneg e β).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [log_mul L0.ne' h.ne']; ring
    rw [sum_congr rfl fun e _ => this e, sum_add_distrib]
    simp [mul_comm]
  rw [sum_congr rfl fun ω _ => e ω, sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul,
    log_mul L0.ne' F.sz_pos.ne', div_le_iff₀ O0]
  have h := div_le_div_of_nonneg_right (F.levels Y) R0.le
  refine (add_le_add_left h _).trans (le_of_eq ?_)
  field_simp; ring

/-- Available vertices of a code before the time `s`. -/
def avail (ω : F.Ω) (e : Collapse.Ridge (Fin n) d) (s : ℕ) : ℝ :=
  (∑ y ∈ univ.filter (· ∉ e.val), ∏ v ∈ e.val,
    if (F.tm (exr e v y) (F.i ω (exr e v y))).val < s then (1 : ℝ) else 0) / n

lemma tpl_defect (Y : Finset (Fin n)) (ω : F.Ω) : (F.tpl Y ω).defect =
    (∑ e, ∑ c, cond (view F.col Y) (is F.col e c) ω *
      max (((c.1.val : ℝ) + 1) / L - (F.tpl Y ω).q e (F.tm e c.2).val) 0) /
        Fintype.card (Collapse.Ridge (Fin n) d) := by
  rw [Tpl.defect]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  generalize (F.tpl Y ω).q e = Q
  exact push_sum e fun a => max (((a.1.val : ℝ) + 1) / L - Q a.2.val) 0

/-- All sets exchanged with `y` are before the time of the colour `c` of `e`. -/
def early (e : Collapse.Ridge (Fin n) d) (y : Fin n) (c : Fin L × Fin m) (v : Fin n) (x : F.Ω) : ℝ :=
  if (F.tm (exr e v y) (F.col x (exr e v y)).2).val < (F.tm e c.2).val then 1 else 0

/-- Deviation from independence. -/
def err (Y : Finset (Fin n)) (e : Collapse.Ridge (Fin n) d) (y : Fin n) (c : Fin L × Fin m)
    (ω : F.Ω) : ℝ :=
  |cond (view F.col Y) (fun x => is F.col e c x * ∏ v ∈ e.val, F.early e y c v x) ω -
    cond (view F.col Y) (is F.col e c) ω * ∏ v ∈ e.val, cond (view F.col Y) (F.early e y c v) ω|

lemma err_sum {r : ℕ} (hr : 0 < r) : ∃ Y : Finset (Fin n), Y.card ≤ r ∧
    ∑ e : Collapse.Ridge (Fin n) d, ∑ y ∈ univ.filter (· ∉ e.val), ∑ c, ∑ ω, F.err Y e y c ω ≤
      L * m * d * (Fintype.card (Collapse.Ridge (Fin n) d) * n * Fintype.card F.Ω *
        √(L * m / r)) := by
  obtain ⟨Y, hY, qu⟩ := quasi F.col hr
  refine ⟨Y, hY, ?_⟩
  have qu := qu fun e c e' c' => (F.tm e' c'.2).val < (F.tm e c.2).val
  have cc : (Fintype.card (Fin L × Fin m) : ℝ) = L * m := by simp
  rw [cc] at qu
  have eq : ∀ e y c v x, F.early e y c v x =
      @ite ℝ ((F.tm (exr e v y) (F.col x (exr e v y)).2).val < (F.tm e c.2).val)
        (Classical.propDecidable _) 1 0 := by
    intro e y c v x; unfold early; congr
  have ef : ∀ e y c v, F.early e y c v = fun x =>
      @ite ℝ ((F.tm (exr e v y) (F.col x (exr e v y)).2).val < (F.tm e c.2).val)
        (Classical.propDecidable _) 1 0 := fun e y c v => funext (eq e y c v)
  simp only [err, ef]
  exact qu

/-- Mean of the threshold inequality on the event that `e` has the colour `c`. -/
lemma key {δ : ℝ} (Y : Finset (Fin n)) (e : Collapse.Ridge (Fin n) d) (c : Fin L × Fin m) (ω : F.Ω)
    (h : ∀ ω, ((F.lev (F.u ω e)).val + 1 : ℝ) / L ≤ F.avail ω e (F.tm e (F.i ω e)).val + δ) :
    cond (view F.col Y) (is F.col e c) ω * (((c.1.val : ℝ) + 1) / L - δ) ≤
      (∑ y ∈ univ.filter (· ∉ e.val), cond (view F.col Y)
        (fun x => is F.col e c x * ∏ v ∈ e.val, F.early e y c v x) ω) / n := by
  generalize view F.col Y = ρ
  have a1 : cond ρ (is F.col e c) ω * (((c.1.val : ℝ) + 1) / L - δ) =
      cond ρ (fun x => is F.col e c x * (((c.1.val : ℝ) + 1) / L - δ)) ω :=
    (cond_mul (h := fun _ => ((c.1.val : ℝ) + 1) / L - δ) (fun _ _ _ => rfl) ω).symm
  have a2 : (∑ y ∈ univ.filter (· ∉ e.val), cond ρ
      (fun x => is F.col e c x * ∏ v ∈ e.val, F.early e y c v x) ω) / n =
      cond ρ (fun x => is F.col e c x * ((∑ y ∈ univ.filter (· ∉ e.val),
        ∏ v ∈ e.val, F.early e y c v x) / n)) ω := by
    rw [← cond_finsum, div_eq_mul_inv, ← cond_mul (h := fun _ => (n : ℝ)⁻¹) (fun _ _ _ => rfl)]
    congr 1; funext x; rw [← mul_sum]; ring
  rw [a1, a2]
  refine cond_mono (fun x => ?_) ω
  by_cases hx : F.col x e = c
  · refine mul_le_mul_of_nonneg_left ?_ (is_nonneg F.col e c x)
    have := h x
    rw [avail] at this
    have c1 : F.lev (F.u x e) = c.1 := congrArg Prod.fst hx
    have c2 : F.i x e = c.2 := congrArg Prod.snd hx
    rw [c1, c2] at this
    change _ ≤ (∑ y ∈ univ.filter (· ∉ e.val), ∏ v ∈ e.val,
      if (F.tm (exr e v y) (F.i x (exr e v y))).val < (F.tm e c.2).val then (1 : ℝ) else 0) / n
    linarith
  · simp [is, hx]

lemma one {δ : ℝ} (hδ : 0 ≤ δ) (Y : Finset (Fin n)) (e : Collapse.Ridge (Fin n) d)
    (c : Fin L × Fin m) (ω : F.Ω)
    (h : ∀ ω, ((F.lev (F.u ω e)).val + 1 : ℝ) / L ≤ F.avail ω e (F.tm e (F.i ω e)).val + δ) :
    cond (view F.col Y) (is F.col e c) ω *
      max (((c.1.val : ℝ) + 1) / L - (F.tpl Y ω).q e (F.tm e c.2).val) 0 ≤
      δ * cond (view F.col Y) (is F.col e c) ω +
        (∑ y ∈ univ.filter (· ∉ e.val), F.err Y e y c ω) / n := by
  have k := F.key Y e c ω h
  have dif : (∑ y ∈ univ.filter (· ∉ e.val), cond (view F.col Y)
      (fun x => is F.col e c x * ∏ v ∈ e.val, F.early e y c v x) ω) / n -
      cond (view F.col Y) (is F.col e c) ω * (F.tpl Y ω).q e (F.tm e c.2).val ≤
        (∑ y ∈ univ.filter (· ∉ e.val), F.err Y e y c ω) / n := by
    rw [Tpl.q, mul_div_assoc', ← sub_div, mul_sum, ← sum_sub_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun y _ => ?_) (Nat.cast_nonneg _)
    simp only [tpl_before]
    exact le_abs_self _
  have P0 := cond_nonneg (π := view F.col Y) (is_nonneg F.col e c) ω
  have E0 : 0 ≤ (∑ y ∈ univ.filter (· ∉ e.val), F.err Y e y c ω) / n :=
    div_nonneg (sum_nonneg fun y _ => abs_nonneg _) (Nat.cast_nonneg _)
  generalize cond (view F.col Y) (is F.col e c) ω = P at *
  rw [mul_max_of_nonneg _ _ P0, mul_zero]
  refine max_le ?_ (by positivity)
  linarith

lemma defect_le {δ : ℝ} (hδ : 0 ≤ δ) (hR : 0 < Fintype.card (Collapse.Ridge (Fin n) d))
    (Y : Finset (Fin n)) (ω : F.Ω)
    (h : ∀ ω e, ((F.lev (F.u ω e)).val + 1 : ℝ) / L ≤ F.avail ω e (F.tm e (F.i ω e)).val + δ) :
    (F.tpl Y ω).defect ≤ δ +
      (∑ e : Collapse.Ridge (Fin n) d, ∑ y ∈ univ.filter (· ∉ e.val), ∑ c, F.err Y e y c ω) / n /
        Fintype.card (Collapse.Ridge (Fin n) d) := by
  have R0 : (0 : ℝ) < Fintype.card (Collapse.Ridge (Fin n) d) := by exact_mod_cast hR
  rw [tpl_defect, div_le_iff₀ R0, add_mul, div_mul_cancel₀ _ R0.ne', sum_div]
  calc _ ≤ ∑ e, ∑ c, (δ * cond (view F.col Y) (is F.col e c) ω +
        (∑ y ∈ univ.filter (· ∉ e.val), F.err Y e y c ω) / n) :=
        sum_le_sum fun e _ => sum_le_sum fun c _ => F.one hδ Y e c ω fun ω => h ω e
    _ = ∑ e : Collapse.Ridge (Fin n) d,
        (δ + (∑ y ∈ univ.filter (· ∉ e.val), ∑ c, F.err Y e y c ω) / n) := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_add_distrib, ← mul_sum, cond_is_sum F.col Y e ω, mul_one, ← sum_div, sum_comm]
    _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring

/-- Mean defect of the conditional templates. -/
theorem mean_defect {r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hR : 0 < Fintype.card (Collapse.Ridge (Fin n) d)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ω e, ((F.lev (F.u ω e)).val + 1 : ℝ) / L ≤ F.avail ω e (F.tm e (F.i ω e)).val + δ) :
    ∃ Y : Finset (Fin n), Y.card ≤ r ∧
      (∑ ω, (F.tpl Y ω).defect) / Fintype.card F.Ω ≤ δ + L * m * d * √(L * m / r) := by
  have O0 : (0 : ℝ) < Fintype.card F.Ω := by exact_mod_cast Fintype.card_pos
  have R0 : (0 : ℝ) < Fintype.card (Collapse.Ridge (Fin n) d) := by exact_mod_cast hR
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Y, hY, qu⟩ := F.err_sum hr
  refine ⟨Y, hY, ?_⟩
  have sw : ∑ ω, ∑ e : Collapse.Ridge (Fin n) d, ∑ y ∈ univ.filter (· ∉ e.val), ∑ c, F.err Y e y c ω =
      ∑ e : Collapse.Ridge (Fin n) d, ∑ y ∈ univ.filter (· ∉ e.val), ∑ c, ∑ ω, F.err Y e y c ω := by
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  rw [div_le_iff₀ O0]
  refine (sum_le_sum fun ω _ => F.defect_le hδ hR Y ω h).trans ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div, sw, sum_const, card_univ, nsmul_eq_mul, add_mul,
    mul_comm δ]
  refine add_le_add_right ?_ _
  rw [div_div, div_le_iff₀ (by positivity)]
  refine qu.trans (le_of_eq ?_)
  ring

end Codes
end Rarity.Rate
