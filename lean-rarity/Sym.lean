/- SPDX-License-Identifier: Apache-2.0 -/
import Price
import Rank
import Mathlib.Data.Sym.Card

/-! Weak regularity in dimension two: one vertex labelling serves several edge sets, and
cells are unordered pairs of labels. Also the nested prefixes of a completable code. -/
noncomputable section
namespace Rarity.Two
open Finset Collapse
open scoped Classical Nat

/-- Labels built from `r` pairs of vertex sets. -/
abbrev Label (r : ℕ) := Fin r → Fin 2 → Bool

variable {V : Type} [Fintype V]

def pcell {L : Type} (π : V → L) (x : Fin (1+1) → V) : Sym2 L := s(π (x 0), π (x 1))

def swap (x : Fin (1+1) → V) : Fin (1+1) → V := fun i => x (Equiv.swap 0 1 i)

lemma sum_swap (F : (Fin (1+1) → V) → ℝ) : ∑ x, F (swap x) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap (0 : Fin (1+1)) 1) (Equiv.refl V)) _ _ fun x => by
    congr 1

/-- The energy of the cell averages. -/
def energy {r : ℕ} (π : V → Label r) (f : (Fin (1+1) → V) → ℝ) : ℝ :=
  ∑ x, mean (pcell π) f (pcell π x) ^ 2

/-- One labelling is regular for all `K` functions. -/
theorem regular_all {K R : ℕ} (hR : 0 < R) (f : Fin K → (Fin (1+1) → V) → ℝ)
    (h0 : ∀ k x, 0 ≤ f k x) (h1 : ∀ k x, f k x ≤ 1) (sym : ∀ k x, f k (swap x) = f k x) :
    ∃ π : V → Label (K * R), ∀ k, ∀ u : Layer V 1,
      (∑ x, (f k x - mean (pcell π) (f k) (pcell π x)) * ∏ i, bit (u i (i.removeNth x))) ^ 2 ≤
        (Fintype.card (Fin (1+1) → V) : ℝ) ^ 2 / R := by
  set N : ℝ := (Fintype.card (Fin (1+1) → V) : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  by_contra hcon
  push Not at hcon
  have grow : ∀ r ≤ K * R, ∃ π : V → Label (K * R), (∀ v j i, r ≤ j.val → π v j i = false) ∧
      (r : ℝ) * (N / R) ≤ ∑ k, energy π (f k) ∧
      (0 < r → (r : ℝ) * (N / R) < ∑ k, energy π (f k)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ _ _ => false, fun _ _ _ _ => rfl, ?_, fun h => absurd h (lt_irrefl 0)⟩
      simp only [Nat.cast_zero, zero_mul]
      exact sum_nonneg fun k _ => sum_nonneg fun _ _ => sq_nonneg _
    | succ r ih =>
      intro hr
      obtain ⟨π, hz, hh, -⟩ := ih (by omega)
      obtain ⟨k, u, hu⟩ := hcon π
      let j0 : Fin (K * R) := ⟨r, by omega⟩
      let σ : V → Label (K * R) := fun v =>
        Function.update (π v) j0 fun i => if i = 0 then u 1 (fun _ => v) else u 0 (fun _ => v)
      let back : Label (K * R) → Label (K * R) := fun l => Function.update l j0 fun _ => false
      have hb : ∀ v, back (σ v) = π v := by
        intro v; funext j i
        by_cases h : j = j0
        · subst h
          simp only [back, Function.update_self]
          exact (hz v j0 i le_rfl).symm
        · simp only [back, σ, Function.update_of_ne h]
      have comp : ∀ x, Sym2.map back (pcell σ x) = pcell π x := by
        intro x; simp only [pcell, Sym2.map_mk, hb]
      let ψ : Sym2 (Label (K * R)) → ℝ := Sym2.lift ⟨fun l l' =>
        (bit (l j0 0) * bit (l' j0 1) + bit (l' j0 0) * bit (l j0 1)) / 2, fun l l' => by ring⟩
      have b0 := bit_nonneg
      have b1 := bit_le_one
      have ψ1 : ∀ q, ψ q ^ 2 ≤ 1 := by
        intro q
        induction q using Sym2.ind with
        | _ l l' =>
          have e : ψ s(l, l') = (bit (l j0 0) * bit (l' j0 1) + bit (l' j0 0) * bit (l j0 1)) / 2 := rfl
          rw [e]
          have q1 := mul_le_one₀ (b1 (l j0 0)) (b0 (l' j0 1)) (b1 (l' j0 1))
          have q2 := mul_le_one₀ (b1 (l' j0 0)) (b0 (l j0 1)) (b1 (l j0 1))
          have q3 := mul_nonneg (b0 (l j0 0)) (b0 (l' j0 1))
          have q4 := mul_nonneg (b0 (l' j0 0)) (b0 (l j0 1))
          exact pow_le_one₀ (by linarith) (by linarith)
      have inc := fun k' => increment (pcell π) (pcell σ) (Sym2.map back) comp (f k')
      have test : ∑ x, (f k x - mean (pcell π) (f k) (pcell π x)) * ∏ i, bit (u i (i.removeNth x)) =
          ∑ x, (f k x - mean (pcell π) (f k) (pcell π x)) * ψ (pcell σ x) := by
        let ζ : (Fin (1+1) → V) → ℝ := fun x => f k x - mean (pcell π) (f k) (pcell π x)
        have ζs : ∀ x, ζ (swap x) = ζ x := by
          intro x
          have : pcell π (swap x) = pcell π x := by
            simp only [pcell, swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact Sym2.eq_swap
          simp only [ζ, sym, this]
        let P : (Fin (1+1) → V) → ℝ := fun x => bit (u 1 (fun _ => x 0)) * bit (u 0 (fun _ => x 1))
        have e1 : ∀ x : Fin (1+1) → V, ∏ i, bit (u i (i.removeNth x)) = P x := by
          intro x
          have a0 : (0 : Fin (1+1)).removeNth x = fun _ => x 1 := by
            funext j; fin_cases j; rfl
          have a1 : (1 : Fin (1+1)).removeNth x = fun _ => x 0 := by
            funext j; fin_cases j; rfl
          rw [Fin.prod_univ_two, a0, a1, mul_comm]
        have e2 : ∀ x, ψ (pcell σ x) = (P x + P (swap x)) / 2 := by
          intro x
          simp only [ψ, pcell, Sym2.lift_mk, σ, Function.update_self, P, swap,
            Equiv.swap_apply_left, Equiv.swap_apply_right]
          simp
        change ∑ x, ζ x * _ = ∑ x, ζ x * _
        have e3 : ∑ x, ζ x * P (swap x) = ∑ x, ζ x * P x := by
          rw [← sum_swap fun x => ζ x * P x]
          exact sum_congr rfl fun x _ => by rw [ζs]
        calc _ = ∑ x, ζ x * P x := sum_congr rfl fun x _ => by rw [e1]
          _ = (∑ x, ζ x * P x + ∑ x, ζ x * P (swap x)) / 2 := by rw [e3]; ring
          _ = _ := by
            rw [← sum_add_distrib, sum_div]
            exact sum_congr rfl fun x _ => by rw [e2]; ring
      have hi := inc k ψ ψ1
      rw [← test] at hi
      have hi' : N ^ 2 / R < (energy σ (f k) - energy π (f k)) * N := hu.trans_le hi
      have Npos : 0 < N := by
        rcases N0.eq_or_lt with h' | h'
        · rw [← h'] at hi'; simp at hi'
        · exact h'
      have key : N / R < energy σ (f k) - energy π (f k) := by
        refine lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_of_eq ?_) hi') N0
        ring
      have others : ∀ k', energy π (f k') ≤ energy σ (f k') := by
        intro k'
        have h := inc k' (fun _ => 0) (fun _ => by norm_num)
        simp only [mul_zero, sum_const_zero] at h
        have h' : 0 ≤ (energy σ (f k') - energy π (f k')) * N := by
          rw [zero_pow two_ne_zero] at h; exact h
        have := nonneg_of_mul_nonneg_left h' Npos
        linarith
      have tot : N / R < ∑ k', energy σ (f k') - ∑ k', energy π (f k') := by
        rw [← sum_sub_distrib]
        exact key.trans_le (single_le_sum (f := fun k' => energy σ (f k') - energy π (f k'))
          (fun k' _ => sub_nonneg.mpr (others k')) (mem_univ k))
      refine ⟨σ, ?_, ?_, fun _ => ?_⟩
      · intro v j i hj
        have : j ≠ j0 := by rintro rfl; simp [j0] at hj
        simp only [σ, Function.update_of_ne this]
        exact hz v j i (by omega)
      · push_cast; linarith
      · push_cast; linarith
  obtain ⟨π, -, h2, hh⟩ := grow (K * R) le_rfl
  have cap : ∑ k, energy π (f k) ≤ K * N := by
    calc _ ≤ ∑ _k : Fin K, N := sum_le_sum fun k _ => by
          calc _ ≤ ∑ _x : Fin (1+1) → V, (1 : ℝ) := sum_le_sum fun x _ =>
                pow_le_one₀ (mean_nonneg _ (h0 k) _) (mean_le_one _ (h1 k) _)
            _ = _ := by simp [hN]
      _ = _ := by simp
  obtain ⟨k, -⟩ := hcon π
  have hh := hh (Nat.mul_pos (k.pos) hR)
  rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ R0.ne'] at hh
  linarith

/-- Nested prefixes of every size. -/
theorem prefixes {I E : Type} [DecidableEq I] [DecidableEq E] {H : I → E → Prop} {F : Finset E}
    {c : I → ℕ} {S : Finset I} (h : Path H F c S) : ∃ B : ℕ → Finset I, B 0 = ∅ ∧
      (∀ a, B a ⊆ B (a+1)) ∧ (∀ a, (B a).card = min a S.card) ∧
      ∀ a, B a ⊆ S ∧ Reach H F c S (S \ B a) := by
  induction h with
  | done => exact ⟨fun _ => ∅, rfl, fun _ => Subset.refl _, by simp, fun _ => ⟨Subset.refl _, by simpa using Reach.refl⟩⟩
  | @step S i hi h _ ih =>
    obtain ⟨B, b0, b1, b2, b3⟩ := ih
    refine ⟨fun a => Nat.casesOn a ∅ fun a => insert i (B a), rfl, ?_, ?_, ?_⟩
    · intro a
      cases a with
      | zero => exact empty_subset _
      | succ a => exact insert_subset_insert _ (b1 a)
    · intro a
      cases a with
      | zero => simp
      | succ a =>
        have : i ∉ B a := fun h => notMem_erase i S ((b3 a).1 h)
        have hp := card_pos.mpr ⟨i, hi⟩
        change (insert i (B a)).card = _
        rw [card_insert_of_notMem this, b2, card_erase_of_mem hi]; omega
    · intro a
      cases a with
      | zero => exact ⟨empty_subset _, by simpa using Reach.refl⟩
      | succ a =>
        refine ⟨insert_subset hi ((b3 a).1.trans (erase_subset _ _)), ?_⟩
        have e : S \ insert i (B a) = S.erase i \ B a := by
          ext j; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
        change Reach H F c S (S \ insert i (B a))
        rw [e]
        exact .step hi h (b3 a).2

/-- An ordering of an edge. -/
lemma exists_order (i : Ridge V (1+1)) : ∃ x : Fin (1+1) → V, univ.image x = i.val := by
  have h := orderings (k := 1+1) i.val (ridge_card i)
  have : 0 < (univ.filter fun x : Fin (1+1) → V => univ.image x = i.val).card := by
    rw [h]; exact Nat.factorial_pos _
  obtain ⟨x, hx⟩ := card_pos.mp this
  exact ⟨x, (mem_filter.mp hx).2⟩

/-- The cell of an edge. -/
def ecell {L : Type} (π : V → L) (i : Ridge V (1+1)) : Sym2 L := pcell π (exists_order i).choose

lemma ecell_eq {L : Type} (π : V → L) {i : Ridge V (1+1)} {x : Fin (1+1) → V}
    (h : univ.image x = i.val) : pcell π x = ecell π i := by
  have h' := (exists_order i).choose_spec
  unfold ecell
  set y := (exists_order i).choose
  have hy := image_injective (ridge_card i) h'
  have e : ({x 0, x 1} : Finset V) = {y 0, y 1} := by
    have := h.trans h'.symm
    simpa [Fin.univ_succ, image_insert] using this
  have hx := image_injective (ridge_card i) h
  have x01 : x 0 ≠ x 1 := fun hh => absurd (hx hh) (by decide)
  have y01 : y 0 ≠ y 1 := fun hh => absurd (hy hh) (by decide)
  have m0 : x 0 = y 0 ∨ x 0 = y 1 := by
    have : x 0 ∈ ({y 0, y 1} : Finset V) := e ▸ mem_insert_self _ _
    simpa using this
  have m1 : x 1 = y 0 ∨ x 1 = y 1 := by
    have : x 1 ∈ ({y 0, y 1} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa using this
  unfold pcell
  rcases m0 with a | a <;> rcases m1 with b | b
  · exact absurd (a.trans b.symm) x01
  · rw [a, b]
  · rw [a, b]; exact Sym2.eq_swap
  · exact absurd (a.trans b.symm) x01

/-- Half the number of ordered pairs in a cell. -/
def size {L : Type} (π : V → L) (q : Sym2 L) : ℝ :=
  ((univ.filter fun x : Fin (1+1) → V => pcell π x = q).card : ℝ) / 2

lemma size_nonneg {L : Type} (π : V → L) (q : Sym2 L) : 0 ≤ size π q := by unfold size; positivity

lemma ind_swap (A : Finset (Ridge V (1+1))) (x : Fin (1+1) → V) : ind A (swap x) = ind A x := by
  have : univ.image (swap x) = univ.image x := by
    have : swap x = x ∘ (Equiv.swap (0 : Fin (1+1)) 1) := rfl
    rw [this, ← image_image, image_univ_equiv]
  unfold ind; rw [this]

lemma cell_count {L : Type} (π : V → L) (A : Finset (Ridge V (1+1))) (q : Sym2 L) :
    ∑ x ∈ univ.filter (fun x : Fin (1+1) → V => pcell π x = q), ind A x = 2 * num (ecell π) A q := by
  have h := ind_sum A (fun x => if pcell π x = q then (1:ℝ) else 0)
  rw [sum_filter]
  have e : ∀ x, (if pcell π x = q then ind A x else 0) = ind A x * if pcell π x = q then (1:ℝ) else 0 :=
    fun x => by split <;> simp
  rw [sum_congr rfl fun x _ => e x, h]
  have g : ∀ i ∈ A, ∑ x ∈ univ.filter (fun x : Fin (1+1) → V => univ.image x = i.val),
      (if pcell π x = q then (1:ℝ) else 0) = if ecell π i = q then 2 else 0 := by
    intro i _
    rw [sum_congr rfl (g := fun _ => if ecell π i = q then (1:ℝ) else 0) fun x hx => by
      rw [ecell_eq π (mem_filter.mp hx).2], sum_const, orderings _ (ridge_card i)]
    split <;> simp
  rw [sum_congr rfl g, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

lemma ind_01 (A : Finset (Ridge V (1+1))) (x : Fin (1+1) → V) : 0 ≤ ind A x ∧ ind A x ≤ 1 := by
  unfold ind; split <;> norm_num

lemma num_le {L : Type} (π : V → L) (A : Finset (Ridge V (1+1))) (q : Sym2 L) :
    (num (ecell π) A q : ℝ) ≤ size π q := by
  have h := cell_count π A q
  have : ∑ x ∈ univ.filter (fun x : Fin (1+1) → V => pcell π x = q), ind A x ≤
      (univ.filter (fun x : Fin (1+1) → V => pcell π x = q)).card := by
    calc _ ≤ ∑ _x ∈ univ.filter (fun x : Fin (1+1) → V => pcell π x = q), (1:ℝ) :=
          sum_le_sum fun x _ => (ind_01 A x).2
      _ = _ := by simp
  unfold size; linarith

lemma size_sum {L : Type} [Fintype L] (π : V → L) :
    ∑ q, size π q = (Fintype.card V : ℝ) ^ 2 / 2 := by
  unfold size
  rw [← sum_div]
  congr 1
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (1+1) → V))) (t := univ)
    (f := pcell π) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
  exact_mod_cast this.symm

lemma energy_eq {L : Type} [Fintype L] (π : V → L) (A : Finset (Ridge V (1+1))) :
    ∑ x, mean (pcell π) (ind A) (pcell π x) ^ 2 =
      2 * ∑ q, (num (ecell π) A q : ℝ) ^ 2 / size π q := by
  rw [← sum_fiberwise univ (pcell π), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_congr rfl (g := fun _ => mean (pcell π) (ind A) q ^ 2) fun x hx => by
    rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
  have hs : ((univ.filter fun x : Fin (1+1) → V => pcell π x = q).card : ℝ) = 2 * size π q := by
    unfold size; ring
  have hm : mean (pcell π) (ind A) q = 2 * num (ecell π) A q / (2 * size π q) := by
    unfold mean
    congr 1
    · convert cell_count π A q
    · convert hs
  rw [hm, hs]
  rcases eq_or_ne (size π q) 0 with h | h
  · simp [h]
  · field_simp

lemma triangles (A : Finset (Ridge V (1+1))) (g : (Fin (1+1) → V) → ℝ) (g0 : ∀ x, 0 ≤ g x)
    (g1 : ∀ x, g x ≤ 1) {δ : ℝ}
    (h : ∀ u : Layer V 1, |∑ x, (ind A x - g x) * ∏ i, bit (u i (i.removeNth x))| ≤ δ) :
    6 * ((full A).card : ℝ) ≤ (∑ x, g x ^ 2) ^ ((3 : ℝ) / 2) + 3 * (Fintype.card V * δ) := by
  have h4 := full_sum A
  have h5 := replace (ind A) g (fun x => (ind_01 A x).1) (fun x => (ind_01 A x).2) g0 g1 h
  have h6 := shadow le_rfl g g0 g1
  have f6 : (((1+2)! : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have e : (((1:ℕ) : ℝ) + 2) / ((1:ℕ) + 1) = 3 / 2 := by norm_num
  have e2 : (((1:ℕ) : ℝ) + 2) = 3 := by norm_num
  rw [f6] at h4
  rw [e] at h6
  rw [e2] at h5
  exact h4.trans (h5.trans (add_le_add h6 le_rfl))

/-- Triangles inside a regular edge set. -/
theorem full_bound {L : Type} [Fintype L] (A : Finset (Ridge V (1+1))) {R : ℕ} (π : V → L)
    (reg : ∀ u : Layer V 1,
      (∑ x, (ind A x - mean (pcell π) (ind A) (pcell π x)) * ∏ i, bit (u i (i.removeNth x))) ^ 2 ≤
        (Fintype.card (Fin (1+1) → V) : ℝ) ^ 2 / R) :
    6 * ((full A).card : ℝ) ≤
      (2 * ∑ q, (num (ecell π) A q : ℝ) ^ 2 / size π q) ^ ((3 : ℝ) / 2) +
        3 * (Fintype.card V * ((Fintype.card V : ℝ) ^ 2 / √R)) := by
  have hc : (Fintype.card (Fin (1+1) → V) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [← energy_eq π A]
  refine triangles A (fun x => mean (pcell π) (ind A) (pcell π x))
    (fun x => mean_nonneg (pcell π) (fun x => (ind_01 A x).1) (pcell π x))
    (fun x => mean_le_one (pcell π) (fun x => (ind_01 A x).2) (pcell π x)) fun u => ?_
  refine abs_le_of_sq_le_sq ((reg u).trans (le_of_eq ?_)) (by positivity)
  rw [hc, div_pow, Real.sq_sqrt (Nat.cast_nonneg R)]

/-- The entries of a prefix cost at most the number of triangles inside it and the roots. -/
theorem prefix_full {S A : Finset (Ridge V (1+1))} {c : Ridge V (1+1) → ℕ} (hA : A ⊆ S)
    (r : Reach inc (facets V (1+1)) c S (S \ A)) :
    ∑ j ∈ A, ((c j : ℝ) + 1) ≤
      (full A).card + (univ \ S).card * ((Fintype.card V - (1+1) : ℕ) : ℝ) := by
  have h1 := r.budget
  rw [Finset.sdiff_sdiff_eq_self hA] at h1
  have h2 := inside_le S (S \ A)
  rw [Finset.sdiff_sdiff_eq_self hA] at h2
  have : ∑ j ∈ A, (c j + 1) ≤ (full A).card + (univ \ S).card * (Fintype.card V - (1+1)) := by omega
  exact_mod_cast this

end Rarity.Two
