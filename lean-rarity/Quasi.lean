/- SPDX-License-Identifier: Apache-2.0 -/
import Regular
import Hubs

/-! Colours of the ridges of a random structure are nearly independent on the ridges of a random
simplex, after conditioning on the colours of all ridges which meet a bounded set of vertices. -/
noncomputable section
namespace Rarity.Rate
open Finset
open scoped Classical

section cond
variable {Ω κ κ' : Type} [Fintype Ω] [Fintype κ] [Fintype κ']

/-- Conditional mean given `π`, for the uniform distribution. -/
def cond (π : Ω → κ) (f : Ω → ℝ) (ω : Ω) : ℝ := mean π f (π ω)

/-- `h` is a function of `π`. -/
def Known {β : Type} (π : Ω → κ) (h : Ω → β) : Prop := ∀ x y, π x = π y → h x = h y

variable {π : Ω → κ} {π' : Ω → κ'} {f g h : Ω → ℝ}

lemma cond_known (π : Ω → κ) (f : Ω → ℝ) : Known π (cond π f) := fun x y e => by
  rw [cond, cond, e]

lemma Known.trans {β : Type} {h : Ω → β} (a : Known π h) (b : Known π' π) : Known π' h :=
  fun x y e => a x y (b x y e)

lemma cond_sum (hh : Known π h) : ∑ x, cond π f x * h x = ∑ x, f x * h x := by
  let φ : κ → ℝ := fun k => if e : ∃ x, π x = k then h e.choose else 0
  have : ∀ x, h x = φ (π x) := fun x => by
    have e : ∃ y, π y = π x := ⟨x, rfl⟩
    simp only [φ]; rw [dif_pos e]; exact hh _ _ e.choose_spec.symm
  simp only [this]
  exact mean_sum π f φ

lemma cond_nonneg (h0 : ∀ x, 0 ≤ f x) (x : Ω) : 0 ≤ cond π f x := mean_nonneg π h0 _
lemma cond_le_one (h0 : ∀ x, f x ≤ 1) (x : Ω) : cond π f x ≤ 1 := mean_le_one π h0 _

lemma cond_finsum {ι : Type} (s : Finset ι) (F : ι → Ω → ℝ) (x : Ω) :
    cond π (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, cond π (F i) x := by
  simp only [cond, mean]
  rw [sum_comm, sum_div]

lemma cond_sub (x : Ω) : cond π (fun y => f y - g y) x = cond π f x - cond π g x := by
  simp only [cond, mean, sum_sub_distrib, sub_div]

lemma cond_mul (hh : Known π h) (x : Ω) : cond π (fun y => f y * h y) x = cond π f x * h x := by
  simp only [cond, mean]
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  exact sum_congr rfl fun y hy => by rw [hh y x (mem_filter.mp hy).2]

lemma cond_self (hh : Known π h) (x : Ω) : cond π h x = h x := by
  simp only [cond, mean]
  rw [sum_congr rfl fun y hy => hh y x (mem_filter.mp hy).2, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀]
  have : 0 < (univ.filter (π · = π x)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact_mod_cast this.ne'

lemma cond_mono (hf : ∀ x, f x ≤ g x) (x : Ω) : cond π f x ≤ cond π g x := by
  simp only [cond, mean]
  exact div_le_div_of_nonneg_right (sum_le_sum fun y _ => hf y) (Nat.cast_nonneg _)

/-- Averages do not increase the mean absolute value. -/
lemma cond_abs : ∑ x, |cond π f x| ≤ ∑ x, |f x| := by
  let s : Ω → ℝ := fun x => if 0 ≤ cond π f x then 1 else -1
  have hs : Known π s := fun x y e => by simp only [s]; rw [cond_known π f x y e]
  calc _ = ∑ x, cond π f x * s x := sum_congr rfl fun x _ => by
        simp only [s]; split
        · next h => rw [abs_of_nonneg h, mul_one]
        · next h => rw [abs_of_neg (not_le.mp h)]; ring
    _ = ∑ x, f x * s x := cond_sum hs
    _ ≤ _ := sum_le_sum fun x _ => by
        simp only [s]; split
        · rw [mul_one]; exact le_abs_self _
        · rw [mul_neg, mul_one]; exact neg_le_abs _

/-- The tower rule, tested with a function known to the finer partition. -/
lemma cond_tower (r : Known π' π) (hg : Known π' g) (x : Ω) :
    cond π (fun y => f y * g y) x = cond π (fun y => cond π' f y * g y) x := by
  simp only [cond, mean]
  congr 1
  rw [sum_filter, sum_filter]
  let i : Ω → ℝ := fun y => if π y = π x then g y else 0
  have hi : Known π' i := fun y z e => by simp only [i]; rw [r y z e, hg y z e]
  have := cond_sum (f := f) hi
  simp only [cond, mean, i, mul_ite, mul_zero] at this
  exact this.symm

/-- One factor becomes independent if the finer partition does not change its mean. -/
lemma split_one (r : Known π' π) (hg : Known π' g) (g1 : ∀ x, |g x| ≤ 1) :
    ∑ x, |cond π (fun y => f y * g y) x - cond π f x * cond π g x| ≤
      ∑ x, |cond π' f x - cond π f x| := by
  have e : ∀ x, cond π (fun y => f y * g y) x - cond π f x * cond π g x =
      cond π (fun y => (cond π' f y - cond π f y) * g y) x := by
    intro x
    rw [cond_tower r hg, mul_comm (cond π f x), ← cond_mul (cond_known π f), ← cond_sub]
    congr 1; funext y; ring
  simp only [e]
  refine cond_abs.trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (g1 x)

/-- Several factors. -/
lemma split_all {ι : Type} (s : Finset ι) (φ : ι → Ω → ℝ) (f : Ω → ℝ) {κ₂ : ι → Type}
    [∀ i, Fintype (κ₂ i)] (ρ : ∀ i, Ω → κ₂ i)
    (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (φ0 : ∀ i x, 0 ≤ φ i x) (φ1 : ∀ i x, φ i x ≤ 1)
    (r : ∀ i, Known (ρ i) π) (kf : ∀ i ∈ s, Known (ρ i) f)
    (kφ : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → Known (ρ i) (φ j)) :
    ∑ x, |cond π (fun y => f y * ∏ i ∈ s, φ i y) x - cond π f x * ∏ i ∈ s, cond π (φ i) x| ≤
      ∑ i ∈ s, ∑ x, |cond (ρ i) (φ i) x - cond π (φ i) x| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ih := ih (fun j hj => kf j (mem_insert_of_mem hj))
      (fun j hj k hk => kφ j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have p0 : ∀ x, 0 ≤ ∏ j ∈ s, φ j x := fun x => prod_nonneg fun j _ => φ0 j x
    have p1 : ∀ x, ∏ j ∈ s, φ j x ≤ 1 := fun x => Finset.prod_le_one₀ (fun j _ => φ0 j x) fun j _ => φ1 j x
    have kg : Known (ρ i) (fun y => f y * ∏ j ∈ s, φ j y) := fun x y e => by
      dsimp only
      rw [kf i (mem_insert_self _ _) x y e]
      congr 1
      exact prod_congr rfl fun j hj => kφ i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj)) x y e
    have st := split_one (f := φ i) (r i) kg fun x => by
      rw [abs_of_nonneg (mul_nonneg (f0 x) (p0 x))]
      exact mul_le_one₀ (f1 x) (p0 x) (p1 x)
    rw [sum_insert hi]
    refine le_trans ?_ (add_le_add st ih)
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have e1 : (fun y => f y * ∏ j ∈ insert i s, φ j y) = fun y => φ i y * (f y * ∏ j ∈ s, φ j y) := by
      funext y; rw [prod_insert hi]; ring
    rw [e1, prod_insert hi]
    set A := cond π (fun y => φ i y * (f y * ∏ j ∈ s, φ j y)) x
    set B := cond π (fun y => f y * ∏ j ∈ s, φ j y) x
    set P := ∏ j ∈ s, cond π (φ j) x
    have e2 : A - cond π f x * (cond π (φ i) x * P) =
        (A - cond π (φ i) x * B) + cond π (φ i) x * (B - cond π f x * P) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_nonneg (cond_nonneg (φ0 i) x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (cond_le_one (φ1 i) x)

/-- Refinement raises the energy by the mean square of the change. -/
lemma energy_gain (r : Known π' π) : ∑ x, (cond π' f x - cond π f x) ^ 2 =
    ∑ x, cond π' f x ^ 2 - ∑ x, cond π f x ^ 2 := by
  have a := cond_sum (f := f) ((cond_known π f).trans r)
  have b := cond_sum (f := f) (cond_known π f)
  rw [← b] at a
  have : ∀ x, (cond π' f x - cond π f x) ^ 2 = cond π' f x ^ 2 - cond π f x ^ 2 -
      2 * (cond π' f x * cond π f x - cond π f x * cond π f x) := fun x => by ring
  rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    sum_sub_distrib, a]
  ring

end cond

variable {Ω C : Type} [Fintype Ω] [Fintype C] {n d : ℕ}

/-- Exchange a vertex of a ridge. -/
def exr (e : Collapse.Ridge (Fin n) d) (v y : Fin n) : Collapse.Ridge (Fin n) d :=
  if h : v ∈ e.val ∧ y ∉ e.val then
    ⟨ex e.val v y, mem_powersetCard.mpr ⟨subset_univ _, by
      rw [ex_card h.1 h.2]; exact (mem_powersetCard.mp e.2).2⟩⟩ else e

lemma exr_val {e : Collapse.Ridge (Fin n) d} {v y : Fin n} (hv : v ∈ e.val) (hy : y ∉ e.val) :
    (exr e v y).val = ex e.val v y := by rw [exr, dif_pos ⟨hv, hy⟩]

lemma exr_back {e : Collapse.Ridge (Fin n) d} {v y : Fin n} (hv : v ∈ e.val) (hy : y ∉ e.val) :
    y ∈ (exr e v y).val ∧ v ∉ (exr e v y).val ∧ exr (exr e v y) y v = e := by
  have vy : v ≠ y := fun h => hy (h ▸ hv)
  have a : y ∈ (exr e v y).val := by rw [exr_val hv hy]; exact mem_insert_self _ _
  have b : v ∉ (exr e v y).val := by
    rw [exr_val hv hy, ex, mem_insert, not_or]; exact ⟨vy, notMem_erase _ _⟩
  refine ⟨a, b, Subtype.ext ?_⟩
  rw [exr_val a b, exr_val hv hy, ex, ex, erase_insert fun h => hy (mem_erase.mp h).2, insert_erase hv]

/-- The colours of the ridges which meet `Y`. -/
def view (col : Ω → Collapse.Ridge (Fin n) d → C) (Y : Finset (Fin n)) (ω : Ω) :
    Collapse.Ridge (Fin n) d → Option C := fun e => if Disjoint e.val Y then none else some (col ω e)

/-- Indicator of a colour. -/
def is (col : Ω → Collapse.Ridge (Fin n) d → C) (e : Collapse.Ridge (Fin n) d) (a : C) (ω : Ω) : ℝ :=
  if col ω e = a then 1 else 0

variable (col : Ω → Collapse.Ridge (Fin n) d → C)

lemma view_known {Y Y' : Finset (Fin n)} (h : Y ⊆ Y') : Known (view col Y') (view col Y) := by
  intro x y e
  funext i
  have := congrFun e i
  simp only [view] at this ⊢
  by_cases h1 : Disjoint i.val Y
  · simp [h1]
  · have h2 : ¬ Disjoint i.val Y' := fun hh => h1 (hh.mono_right h)
    simpa [h1, h2] using this

lemma col_known {Y : Finset (Fin n)} {e : Collapse.Ridge (Fin n) d} {v : Fin n} (hv : v ∈ e.val)
    (hY : v ∈ Y) : Known (view col Y) (fun ω => col ω e) := by
  intro x y h
  have := congrFun h e
  have h2 : ¬ Disjoint e.val Y := fun hh => disjoint_left.mp hh hv hY
  simpa [view, h2] using this

/-- Change of the conditional law of the colour of `e` if `v` is added. -/
def change (Y : Finset (Fin n)) (e : Collapse.Ridge (Fin n) d) (v : Fin n) : ℝ :=
  ∑ a, ∑ ω, |cond (view col (insert v Y)) (is col e a) ω - cond (view col Y) (is col e a) ω|

def total (Y : Finset (Fin n)) : ℝ :=
  ∑ e : Collapse.Ridge (Fin n) d, ∑ a, ∑ ω, cond (view col Y) (is col e a) ω ^ 2

lemma is_nonneg (e : Collapse.Ridge (Fin n) d) (a : C) (ω : Ω) : 0 ≤ is col e a ω := by
  unfold is; split <;> norm_num
lemma is_le_one (e : Collapse.Ridge (Fin n) d) (a : C) (ω : Ω) : is col e a ω ≤ 1 := by
  unfold is; split <;> norm_num

lemma cond_is_sum (Y : Finset (Fin n)) (e : Collapse.Ridge (Fin n) d) (ω : Ω) :
    ∑ a, cond (view col Y) (is col e a) ω = 1 := by
  rw [← cond_finsum]
  have : (fun y => ∑ a, is col e a y) = fun _ => 1 := by
    funext y; simp [is]
  rw [this]; exact cond_self (fun _ _ _ => rfl) ω

lemma total_nonneg (Y : Finset (Fin n)) : 0 ≤ total col Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma total_le (Y : Finset (Fin n)) : total col Y ≤
    Fintype.card (Collapse.Ridge (Fin n) d) * Fintype.card Ω := by
  unfold total
  calc _ ≤ ∑ e : Collapse.Ridge (Fin n) d, ∑ _ω : Ω, (1 : ℝ) := by
        refine sum_le_sum fun e _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun ω _ => ?_
        rw [← cond_is_sum col Y e ω]
        refine sum_le_sum fun a _ => ?_
        have h0 := cond_nonneg (π := view col Y) (is_nonneg col e a) ω
        have h1 := cond_le_one (π := view col Y) (is_le_one col e a) ω
        nlinarith
    _ = _ := by simp

/-- A bounded set of vertices after which no single vertex adds much. -/
lemma saturated {m : ℕ} (hm : 0 < m) : ∃ Y : Finset (Fin n), Y.card ≤ m ∧ ∀ v,
    total col (insert v Y) ≤ total col Y +
      Fintype.card (Collapse.Ridge (Fin n) d) * Fintype.card Ω / m := by
  by_contra hc
  push Not at hc
  set K : ℝ := (Fintype.card (Collapse.Ridge (Fin n) d) : ℝ) * (Fintype.card Ω : ℝ) with hK
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have step : ∀ j ≤ m, ∃ Y : Finset (Fin n), Y.card ≤ j ∧ j * (K / m) ≤ total col Y := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, by simp, by simpa using total_nonneg col ∅⟩
    | succ j ih =>
      intro hj
      obtain ⟨Y, h1, h2⟩ := ih (by omega)
      obtain ⟨v, hv⟩ := hc Y (by omega)
      refine ⟨insert v Y, (card_insert_le _ _).trans (by omega), ?_⟩
      push_cast; linarith
  obtain ⟨Y, h1, h2⟩ := step m le_rfl
  obtain ⟨v, hv⟩ := hc Y h1
  have := total_le col (insert v Y)
  rw [mul_div_cancel₀ _ m0.ne'] at h2
  have : 0 ≤ K / m := by positivity
  linarith

lemma change_nonneg (Y : Finset (Fin n)) (e : Collapse.Ridge (Fin n) d) (v : Fin n) :
    0 ≤ change col Y e v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma gain_is (Y : Finset (Fin n)) (v : Fin n) (e : Collapse.Ridge (Fin n) d) (a : C) :
    ∑ ω, (cond (view col (insert v Y)) (is col e a) ω - cond (view col Y) (is col e a) ω) ^ 2 =
      ∑ ω, cond (view col (insert v Y)) (is col e a) ω ^ 2 -
        ∑ ω, cond (view col Y) (is col e a) ω ^ 2 :=
  energy_gain (view_known col (subset_insert v Y))

lemma change_total {m : ℕ} (hm : 0 < m) (Y : Finset (Fin n)) (h : ∀ v,
    total col (insert v Y) ≤ total col Y +
      Fintype.card (Collapse.Ridge (Fin n) d) * Fintype.card Ω / m) :
    ∑ e, ∑ v, change col Y e v ≤ Fintype.card (Collapse.Ridge (Fin n) d) * n * Fintype.card Ω *
      √(Fintype.card C / m) := by
  set R : ℝ := (Fintype.card (Collapse.Ridge (Fin n) d) : ℝ)
  set O : ℝ := (Fintype.card Ω : ℝ)
  set c : ℝ := (Fintype.card C : ℝ)
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  let D : (Collapse.Ridge (Fin n) d × Fin n) × (C × Ω) → ℝ := fun p =>
    cond (view col (insert p.1.2 Y)) (is col p.1.1 p.2.1) p.2.2 -
      cond (view col Y) (is col p.1.1 p.2.1) p.2.2
  have e1 : ∑ e, ∑ v, change col Y e v = ∑ p, |D p| := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]; rfl
  have e2 : ∑ p, D p ^ 2 = ∑ v, (total col (insert v Y) - total col Y) := by
    have i : ∀ v (e : Collapse.Ridge (Fin n) d) a, ∑ ω, D ((e, v), (a, ω)) ^ 2 =
        ∑ ω, cond (view col (insert v Y)) (is col e a) ω ^ 2 -
          ∑ ω, cond (view col Y) (is col e a) ω ^ 2 :=
      fun v e a => gain_is col Y v e a
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [i, sum_sub_distrib, total]
  have e3 : ∑ p, D p ^ 2 ≤ n * (R * O / m) := by
    rw [e2]
    have h3 : ∀ v ∈ (univ : Finset (Fin n)), total col (insert v Y) - total col Y ≤ R * O / m :=
      fun v _ => by linarith [h v]
    refine (sum_le_card_nsmul _ _ _ h3).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  clear_value D
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset
    ((Collapse.Ridge (Fin n) d × Fin n) × (C × Ω)))) (f := fun p => |D p|)
  simp only [sq_abs] at cs
  have cc : ((univ : Finset ((Collapse.Ridge (Fin n) d × Fin n) × (C × Ω))).card : ℝ) =
      R * n * (c * O) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    push_cast; rfl
  rw [cc] at cs
  have R0 : 0 ≤ R := Nat.cast_nonneg _
  have O0 : 0 ≤ O := Nat.cast_nonneg _
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  rw [e1]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine cs.trans ((mul_le_mul_of_nonneg_left e3 (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- Exchange of the two vertices: every pair of a ridge and a vertex outside occurs `d` times. -/
lemma exchange_sum (F : Collapse.Ridge (Fin n) d → Fin n → ℝ) :
    ∑ e : Collapse.Ridge (Fin n) d, ∑ y ∈ univ.filter (· ∉ e.val), ∑ v ∈ e.val, F (exr e v y) v =
      d * ∑ e : Collapse.Ridge (Fin n) d, ∑ v ∈ univ.filter (· ∉ e.val), F e v := by
  have r : (d : ℝ) * ∑ e : Collapse.Ridge (Fin n) d, ∑ v ∈ univ.filter (· ∉ e.val), F e v =
      ∑ e : Collapse.Ridge (Fin n) d, ∑ v ∈ univ.filter (· ∉ e.val), ∑ _y ∈ e.val, F e v := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_const, (mem_powersetCard.mp e.2).2, nsmul_eq_mul]
  rw [r]
  simp only [sum_sigma']
  refine sum_nbij' (fun p => ⟨exr p.1 p.2.2 p.2.1, ⟨p.2.2, p.2.1⟩⟩)
    (fun p => ⟨exr p.1 p.2.2 p.2.1, ⟨p.2.2, p.2.1⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨e, y, v⟩ hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
    obtain ⟨a, b, _⟩ := exr_back hp.2 hp.1
    exact ⟨b, a⟩
  · rintro ⟨e, y, v⟩ hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
    obtain ⟨a, b, _⟩ := exr_back hp.2 hp.1
    exact ⟨b, a⟩
  · rintro ⟨e, v, y⟩ hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    simp only [(exr_back hp.2 hp.1).2.2]
  · rintro ⟨e, v, y⟩ hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    simp only [(exr_back hp.2 hp.1).2.2]
  · rintro ⟨e, y, v⟩ _
    rfl

/-- **Colours are nearly independent on simplices.** -/
theorem quasi {m : ℕ} (hm : 0 < m) : ∃ Y : Finset (Fin n), Y.card ≤ m ∧
    ∀ A : Collapse.Ridge (Fin n) d → C → Collapse.Ridge (Fin n) d → C → Prop,
    ∑ e : Collapse.Ridge (Fin n) d, ∑ y ∈ univ.filter (· ∉ e.val), ∑ a, ∑ ω,
      |cond (view col Y) (fun x => is col e a x * ∏ v ∈ e.val,
          if A e a (exr e v y) (col x (exr e v y)) then 1 else 0) ω -
        cond (view col Y) (is col e a) ω * ∏ v ∈ e.val, cond (view col Y) (fun x =>
          if A e a (exr e v y) (col x (exr e v y)) then 1 else 0) ω| ≤
      Fintype.card C * d * (Fintype.card (Collapse.Ridge (Fin n) d) * n * Fintype.card Ω *
        √(Fintype.card C / m)) := by
  obtain ⟨Y, h1, h2⟩ := saturated col hm
  refine ⟨Y, h1, fun A => ?_⟩
  have tot := change_total col hm Y h2
  have one : ∀ e : Collapse.Ridge (Fin n) d, ∀ y ∈ univ.filter (· ∉ e.val), ∀ a, ∑ ω,
      |cond (view col Y) (fun x => is col e a x * ∏ v ∈ e.val,
          if A e a (exr e v y) (col x (exr e v y)) then 1 else 0) ω -
        cond (view col Y) (is col e a) ω * ∏ v ∈ e.val, cond (view col Y) (fun x =>
          if A e a (exr e v y) (col x (exr e v y)) then 1 else 0) ω| ≤
      ∑ v ∈ e.val, change col Y (exr e v y) v := by
    intro e y hy a
    have hy := (mem_filter.mp hy).2
    refine (split_all e.val (fun v x => if A e a (exr e v y) (col x (exr e v y)) then 1 else 0)
      (is col e a) (fun v => view col (insert v Y)) (is_nonneg col e a) (is_le_one col e a)
      (fun v x => by split <;> norm_num) (fun v x => by split <;> norm_num)
      (fun v => view_known col (subset_insert _ _)) ?_ ?_).trans ?_
    · intro v hv x z hh
      have := col_known col hv (mem_insert_self v Y) x z hh
      dsimp only at this
      simp only [is, this]
    · intro v hv w hw ne x z hh
      have vm : v ∈ (exr e w y).val := by
        rw [exr_val hw hy]; exact mem_insert_of_mem (mem_erase.mpr ⟨ne.symm, hv⟩)
      have := col_known col vm (mem_insert_self v Y) x z hh
      dsimp only at this
      simp only [this]
    · refine sum_le_sum fun v _ => ?_
      set e' := exr e v y
      have ex1 : (fun x => if A e a e' (col x e') then (1 : ℝ) else 0) =
          fun x => ∑ c ∈ univ.filter (A e a e'), is col e' c x := by
        funext x
        simp only [is, sum_ite_eq, mem_filter, mem_univ, true_and]
      rw [ex1]
      simp only [cond_finsum, ← sum_sub_distrib]
      calc _ ≤ ∑ ω, ∑ c ∈ univ.filter (A e a e'),
            |cond (view col (insert v Y)) (is col e' c) ω - cond (view col Y) (is col e' c) ω| :=
            sum_le_sum fun ω _ => abs_sum_le_sum_abs _ _
        _ ≤ ∑ ω, ∑ c, |cond (view col (insert v Y)) (is col e' c) ω -
              cond (view col Y) (is col e' c) ω| := sum_le_sum fun ω _ =>
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
        _ = _ := sum_comm
  calc _ ≤ ∑ e : Collapse.Ridge (Fin n) d, ∑ y ∈ univ.filter (· ∉ e.val), ∑ _a : C,
        ∑ v ∈ e.val, change col Y (exr e v y) v :=
        sum_le_sum fun e _ => sum_le_sum fun y hy => sum_le_sum fun a _ => one e y hy a
    _ = Fintype.card C * ∑ e : Collapse.Ridge (Fin n) d, ∑ y ∈ univ.filter (· ∉ e.val),
        ∑ v ∈ e.val, change col Y (exr e v y) v := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    _ = Fintype.card C * (d * ∑ e : Collapse.Ridge (Fin n) d, ∑ v ∈ univ.filter (· ∉ e.val),
        change col Y e v) := by rw [exchange_sum]
    _ ≤ Fintype.card C * (d * ∑ e : Collapse.Ridge (Fin n) d, ∑ v, change col Y e v) := by
        gcongr with e _
        · intro v _ _; exact change_nonneg col Y e v
        · exact filter_subset _ _
    _ ≤ _ := by rw [mul_assoc]; gcongr

end Rarity.Rate
