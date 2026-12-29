/- SPDX-License-Identifier: Apache-2.0 -/
import Template
import Shape

/-! Labels of the vertices, sums over edges, and the levels of one edge. -/
noncomputable section
namespace Rarity.Low
open Finset Real
open scoped Classical

lemma card_between {n u v : ℕ} (h : u ≤ v) (hv : v ≤ n) :
    (univ.filter fun y : Fin n => u ≤ y.val ∧ y.val < v).card = v - u := by
  have e : (univ.filter fun y : Fin n => u ≤ y.val ∧ y.val < v) =
      (univ.filter fun y : Fin n => y.val < v) \ (univ.filter fun y : Fin n => y.val < u) := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; omega
  rw [e, card_sdiff_of_subset (fun y hy => mem_filter.mpr ⟨mem_univ _, by
    have := (mem_filter.mp hy).2; omega⟩), cardlt hv, cardlt (h.trans hv)]

theorem labels {n : ℕ} (C : ℕ → ℕ) (C0 : C 0 = n) (mono : ∀ a, C (a+1) ≤ C a) (J : ℕ) :
    ∃ lab : Fin n → ℕ, (∀ y : Fin n, C J ≤ y.val → lab y < J) ∧ ∀ f : ℕ → ℝ,
      ∑ y ∈ univ.filter (fun y : Fin n => C J ≤ y.val), f (lab y) =
        ∑ a ∈ range J, ((C a : ℝ) - C (a+1)) * f a := by
  have le : ∀ a, C a ≤ n := fun a => by
    induction a with
    | zero => exact C0.le
    | succ a ih => exact (mono a).trans ih
  induction J with
  | zero =>
    refine ⟨fun _ => 0, fun y hy => by have := y.2; omega, fun f => ?_⟩
    rw [sum_range_zero, C0]
    exact sum_eq_zero fun y hy => by have := (mem_filter.mp hy).2; have := y.2; omega
  | succ J ih =>
    obtain ⟨lab, h1, h2⟩ := ih
    refine ⟨fun y => if y.val < C J then J else lab y, fun y hy => ?_, fun f => ?_⟩
    · dsimp only
      split
      · omega
      · exact (h1 y (by omega)).trans (Nat.lt_succ_self J)
    · have split : univ.filter (fun y : Fin n => C (J+1) ≤ y.val) =
          univ.filter (fun y : Fin n => C J ≤ y.val) ∪
            univ.filter (fun y : Fin n => C (J+1) ≤ y.val ∧ y.val < C J) := by
        ext y; have := mono J
        simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      have dis : Disjoint (univ.filter (fun y : Fin n => C J ≤ y.val))
          (univ.filter (fun y : Fin n => C (J+1) ≤ y.val ∧ y.val < C J)) := by
        rw [disjoint_left]; intro y a b
        have a := (mem_filter.mp a).2
        have b := (mem_filter.mp b).2.2
        omega
      rw [split, sum_union dis, sum_range_succ, ← h2 f]
      congr 1
      · refine sum_congr rfl fun y hy => ?_
        have hy := (mem_filter.mp hy).2
        exact congrArg f (ite_eq_right (by omega))
      · rw [sum_congr rfl fun y hy => congrArg f (ite_eq_left (mem_filter.mp hy).2.2), sum_const,
          card_between (mono J) (le J), nsmul_eq_mul, Nat.cast_sub (mono J)]

variable {n : ℕ} (p : Pairs n)

lemma sum_edges (F : Fin n → Fin n → ℝ) (h0 : ∀ i j, 0 ≤ F i j) :
    ∑ e, F (p.lo e) (p.hi e) ≤ ∑ i, ∑ j, if i < j then F i j else 0 := by
  rw [← sum_product', ← sum_filter (s := univ ×ˢ univ) (p := fun z : Fin n × Fin n => z.1 < z.2)
    (f := fun z => F z.1 z.2)]
  have inj : Function.Injective fun e : Edge n => (p.lo e, p.hi e) := by
    intro e f h
    have h1 := (Prod.mk.inj h)
    exact Subtype.ext (by rw [p.val e, p.val f, h1.1, h1.2])
  rw [← sum_image (s := univ) (g := fun e : Edge n => (p.lo e, p.hi e))
    (f := fun z : Fin n × Fin n => F z.1 z.2) (fun a _ b _ h => inj h)]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => h0 _ _
  obtain ⟨e, -, rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, p.lt e⟩

lemma sum_edges_all (F : Fin n → Fin n → ℝ) (h0 : ∀ i j, 0 ≤ F i j) :
    ∑ e, F (p.lo e) (p.hi e) ≤ ∑ i, ∑ j, F i j :=
  (sum_edges p F h0).trans (sum_le_sum fun i _ => sum_le_sum fun j _ => by
    split; exacts [le_rfl, h0 i j])

lemma sum_edges_half (F : Fin n → Fin n → ℝ) (h0 : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j = F j i) :
    2 * ∑ e, F (p.lo e) (p.hi e) ≤ ∑ i, ∑ j, F i j := by
  have a := sum_edges p F h0
  have b : ∑ i, ∑ j, (if i < j then F i j else 0) = ∑ i, ∑ j, (if j < i then F i j else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]
  have c : ∑ i, ∑ j, (if i < j then F i j else 0) + ∑ i, ∑ j, (if j < i then F i j else 0) ≤
      ∑ i, ∑ j, F i j := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; simp
    · subst h; simpa using h0 i i
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; simp
  linarith

variable {p}

lemma sym_ed (G : Fin n → Fin n → ℝ) (hs : ∀ i j, G i j = G j i) {i j : Fin n} (h : i ≠ j) :
    G (p.lo (p.ed i j)) (p.hi (p.ed i j)) = G i j := by
  have e := p.val (p.ed i j)
  rw [p.hed i j h] at e
  have l := p.lt (p.ed i j)
  have a : p.lo (p.ed i j) ∈ ({i, j} : Finset (Fin n)) := by rw [e]; simp
  have b : p.hi (p.ed i j) ∈ ({i, j} : Finset (Fin n)) := by rw [e]; simp
  rcases mem_insert.mp a with a | a <;> rcases mem_insert.mp b with b | b
  · rw [a, b] at l; exact absurd l (lt_irrefl _)
  · rw [a, mem_singleton.mp b]
  · rw [mem_singleton.mp a, b, hs]
  · rw [mem_singleton.mp a, mem_singleton.mp b] at l; exact absurd l (lt_irrefl _)

/-- Block ends for labels `a`, `b`. -/
def TT (x : ℝ) (J n a b r : ℕ) : ℕ := if r = 0 then 0 else ⌊(n : ℝ) * top x a b (J + 2 - r)⌋₊
def qq (x : ℝ) (J a b r : ℕ) : ℝ := mu x J a b (J - r)

variable {x : ℝ} {J a b : ℕ}

lemma top_pos (h0 : 0 < x) (i : ℕ) : 0 < top x a b i := by
  have := vv_pos (a := a) (b := b) (i := i) h0
  unfold top; positivity

lemma TT_le (h0 : 0 < x) (r : ℕ) : (TT x J n a b (r+1) : ℝ) ≤ n * top x a b (J + 1 - r) := by
  rw [TT, ite_eq_right (by omega), show J + 2 - (r+1) = J + 1 - r by omega]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (top_pos h0 _).le)

lemma TT_step (h0 : 0 < x) {r : ℕ} (hr : r ≤ J) :
    (n : ℝ) * wid x J a b (J - r) - 1 ≤ (TT x J n a b (r+1) : ℝ) - TT x J n a b r := by
  have a1 : (n : ℝ) * top x a b (J + 1 - r) - 1 ≤ TT x J n a b (r+1) := by
    rw [TT, ite_eq_right (by omega), show J + 2 - (r+1) = J + 1 - r by omega]
    exact (Nat.sub_one_lt_floor _).le
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    rw [Nat.sub_zero, wid, ite_eq_right (lt_irrefl _)]
    simpa [TT] using a1
  · obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have a2 := TT_le (n := n) (J := J) (a := a) (b := b) h0 r
    rw [wid, ite_eq_left (by omega), show J - (r+1) + 1 = J + 1 - (r+1) by omega,
      show J - (r+1) + 2 = J + 1 - r by omega, mul_sub]
    linarith

lemma act_qq {r : ℕ} (hr : r ≤ J) : ∑ i ∈ range (r+1), qq x J a b i = vv x a b (J - r) := by
  induction r with
  | zero => simp [qq, mu]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega), qq, mu, ite_eq_left (by omega), show J - (r+1) + 1 = J - r by omega]
    ring

lemma qq_sum : ∑ r ∈ range (J+1), qq x J a b r = 1 := by
  rw [act_qq le_rfl, Nat.sub_self, vv_zero]

/-- Entropy of one edge. -/
theorem edge_ent (h0 : 0 < x) (h1 : x < 1) {η : ℝ} (e0 : 0 < η) (e1 : η ≤ 1 / 2) (hn : 0 < n)
    (hw : ∀ i ≤ J, 1 ≤ η * (n * wid x J a b i)) :
    log n - 2 * η - cost x J a b ≤ ent (TT x J n a b) (qq x J a b) (J+1) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have le : -(2 * η) ≤ log (1 - η) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 - η by linarith))
    rw [log_inv] at h
    have : (1 - η)⁻¹ - 1 ≤ 2 * η := by
      rw [sub_le_iff_le_add, inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have one : ∀ r ∈ range (J+1), qq x J a b r * (log n - 2 * η) -
      mu x J a b (J - r) * log (mu x J a b (J - r) / wid x J a b (J - r)) ≤
      qq x J a b r * log ((TT x J n a b (r+1) - TT x J n a b r : ℕ) : ℝ) + negMulLog (qq x J a b r) := by
    intro r hr
    have hr : r ≤ J := by have := mem_range.mp hr; omega
    have s := TT_step (n := n) (a := a) (b := b) h0 hr
    have w := wid_pos (J := J) (a := a) (b := b) (i := J - r) h0 h1
    have m := mu_pos (J := J) (a := a) (b := b) (i := J - r) h0 h1
    have h2 := hw (J - r) (by omega)
    have h3 : (1 - η) * (n * wid x J a b (J - r)) ≤ (TT x J n a b (r+1) : ℝ) - TT x J n a b r := by linarith
    have p1 : 0 < 1 - η := by linarith
    have h4 : TT x J n a b r ≤ TT x J n a b (r+1) := by
      have : (0 : ℝ) < (1 - η) * (n * wid x J a b (J - r)) := by positivity
      exact_mod_cast (by linarith : (TT x J n a b r : ℝ) ≤ TT x J n a b (r+1))
    rw [Nat.cast_sub h4]
    have h5 := log_le_log (by positivity) h3
    rw [log_mul p1.ne' (by positivity), log_mul n0.ne' w.ne'] at h5
    rw [negMulLog, log_div m.ne' w.ne']
    change mu x J a b (J - r) * _ - _ ≤ mu x J a b (J - r) * _ + -mu x J a b (J - r) * log (mu x J a b (J - r))
    have h6 := mul_le_mul_of_nonneg_left h5 m.le
    have h7 := mul_le_mul_of_nonneg_left le m.le
    linarith
  have s := sum_le_sum one
  rw [sum_sub_distrib, ← sum_mul, qq_sum, one_mul] at s
  have refl := sum_range_reflect (fun i => mu x J a b i * log (mu x J a b i / wid x J a b i)) (J+1)
  simp only [Nat.add_sub_cancel] at refl
  rw [refl] at s
  have c := cost_bound (J := J) (a := a) (b := b) h0 h1
  unfold ent
  linarith

/-- Loss of the hub edges. -/
theorem hub_loss {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ y : Fin n, (if 1 ≤ y.val ∧ y.val < m then log ((n : ℝ) / y.val) else 0) ≤ 4 * √(n * m) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fin.sum_univ_eq_sum_range (fun y => if 1 ≤ y ∧ y < m then log ((n : ℝ) / y) else 0) n]
  have a1 : ∀ y ∈ range n, (if 1 ≤ y ∧ y < m then log ((n : ℝ) / y) else 0) ≤
      2 * √n * (if 1 ≤ y ∧ y < m then (√y)⁻¹ else 0) := by
    intro y _
    split
    · next h =>
      have y0 : (0 : ℝ) < y := by exact_mod_cast h.1
      have h2 := log_le_sub_one_of_pos (sqrt_pos.mpr (div_pos n0 y0))
      rw [log_sqrt (div_pos n0 y0).le, sqrt_div n0.le] at h2
      have h3 : √(n : ℝ) / √(y : ℝ) = √n * (√(y : ℝ))⁻¹ := div_eq_mul_inv _ _
      rw [h3] at h2
      linarith
    · simp
  have a2 : ∀ k : ℕ, ∑ y ∈ range (k+1), (if 1 ≤ y then (√(y : ℝ))⁻¹ else 0) ≤ 2 * √(k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ite_eq_left (by omega)]
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have s1 : √(k : ℝ) ≤ √((k + 1 : ℕ) : ℝ) := sqrt_le_sqrt (by push_cast; linarith)
      have s0 : 0 < √((k + 1 : ℕ) : ℝ) := sqrt_pos.mpr (by positivity)
      have q1 := sq_sqrt k0
      have q2 := sq_sqrt (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity)
      have q3 : (√((k + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * √((k + 1 : ℕ) : ℝ) - 2 * √(k : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ s0]
        push_cast at q2 ⊢
        nlinarith [sqrt_nonneg (k : ℝ), sq_nonneg (√((k : ℝ) + 1) - √(k : ℝ))]
      linarith
  have a3 : ∑ y ∈ range n, (if 1 ≤ y ∧ y < m then (√(y : ℝ))⁻¹ else 0) ≤ 2 * √(m : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : ∑ y ∈ range n, (if 1 ≤ y ∧ y < k + 1 then (√(y : ℝ))⁻¹ else 0) =
        ∑ y ∈ range (k+1), (if 1 ≤ y then (√(y : ℝ))⁻¹ else 0) := by
      rw [← sum_subset (range_mono hmn) fun y _ hy => ite_eq_right (by
        have := mem_range.not.mp hy; omega)]
      refine sum_congr rfl fun y hy => ?_
      have := mem_range.mp hy
      by_cases h : 1 ≤ y
      · rw [ite_eq_left ⟨h, this⟩, ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [this]
    refine (a2 k).trans ?_
    have : √(k : ℝ) ≤ √((k + 1 : ℕ) : ℝ) := sqrt_le_sqrt (by push_cast; linarith)
    linarith
  refine (sum_le_sum a1).trans ?_
  rw [← mul_sum, sqrt_mul n0.le]
  have := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 2 * √(n : ℝ))
  linarith

end Rarity.Low
