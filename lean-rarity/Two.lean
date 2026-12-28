/- SPDX-License-Identifier: Apache-2.0 -/
import Sym
import Order
import Final

/-! The upper bound with the constant `3 - 4 log 2` in dimension two. -/
noncomputable section
namespace Rarity.Two
open Finset Collapse Filter
open scoped Classical Nat Topology

variable {V L : Type} [Fintype V] [Fintype L]

/-- A chain of prefixes with prescribed numbers of edges in all cells. -/
def Chain (S : Finset (Ridge V (1+1))) (K q R : ℕ) (π : V → L) (m : ℕ → Sym2 L → ℕ)
    (x : Ridge V (1+1) → ℕ) : Prop :=
  ∃ A : ℕ → Finset (Ridge V (1+1)), (∀ k, A k ⊆ S) ∧ A 0 = ∅ ∧ (∀ k, A k ⊆ A (k+1)) ∧ A K = S ∧
    (∀ k, (A (k+1)).card ≤ (A k).card + q) ∧ (∀ k u, num (ecell π) (A k) u = m k u) ∧
    ∀ k < K, ∑ i ∈ A (k+1), ((x i : ℝ) + 1) ≤
      ((2 * ∑ u, (m (k+1) u : ℝ) ^ 2 / size π u) ^ ((3 : ℝ) / 2) +
        3 * (Fintype.card V * ((Fintype.card V : ℝ) ^ 2 / √R))) / 6 +
        (univ \ S).card * ((Fintype.card V - (1+1) : ℕ) : ℝ)

/-- The error terms of one data set. -/
def slack (n : ℝ) (R : ℕ) (ρ : ℝ) (c : ℕ) : ℝ :=
  6 * n + c * (2 + Real.log ((1 + ρ) / ρ) + 2 * Real.log 2) + (n ^ 2 / √R + 2 * n) * (2 / ρ)

theorem data_count {n b : ℕ} (hV : Fintype.card V = n) (hb : b = n - (1+1)) (hn : 6 ≤ n) {S : Finset (Ridge V (1+1))}
    (hS : 2 * (S.card : ℝ) = ((n : ℝ) - 1) * (n - 2))
    (hZ : (univ \ S).card = n - 1) {K q R : ℕ} (hK : 0 < K) (hR : 0 < R)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hq : 2 * (q : ℝ) ≤ η ^ 2 * ((n : ℝ) ^ 2 / 2))
    (π : V → L) (m : ℕ → Sym2 L → ℕ) (X : Finset (Ridge V (1+1) → Fin b))
    (hX : ∀ x ∈ X, (∀ i ∉ S, (x i).val = 0) ∧ Chain S K q R π m fun i => (x i).val) :
    (X.card : ℝ) ≤ ((b : ℝ)) ^ S.card * Real.exp
      ((n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + η)) +
        slack (n) R ρ (Fintype.card (Sym2 L))) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  have hb0 : 0 < b := by omega
  have n6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have bn : (b : ℝ) = n - 2 := by rw [hb, Nat.cast_sub (by omega)]; norm_num
  obtain ⟨-, A, a1, a2, a3, a4, a5, a6, -⟩ := hX x0 hx0
  have mono : ∀ k u, m k u ≤ m (k+1) u := fun k u => by
    rw [← a6, ← a6]; exact card_le_card (filter_subset_filter _ (a3 k))
  have m0 : ∀ u, m 0 u = 0 := fun u => by rw [← a6, a2]; simp [num]
  have mN : ∀ k u, (m k u : ℝ) ≤ size π u := fun k u => by rw [← a6]; exact num_le π _ u
  have mK : ∀ u, m K u = num (ecell π) S u := fun u => by rw [← a6, a4]
  have N0 := size_nonneg π
  have Vs : ∑ u, size π u = (n : ℝ) ^ 2 / 2 := by rw [size_sum, hV]
  have V0 : 0 < ∑ u, size π u := by rw [Vs]; positivity
  have tot : ∀ k, ∑ u, (m k u : ℝ) = (A k).card := by
    intro k
    have := card_eq_sum_card_fiberwise (f := ecell π) (s := A k) (t := univ)
      fun _ _ => mem_coe.mpr (mem_univ _)
    rw [this]; push_cast
    exact sum_congr rfl fun u _ => by rw [← a6]; rfl
  have inc : ∀ k < K, ener (size π) m (k+1) - ener (size π) m k ≤ η ^ 2 * ∑ u, size π u := by
    intro k _
    have h1 : ener (size π) m (k+1) - ener (size π) m k ≤
        ∑ u, 2 * ((m (k+1) u : ℝ) - m k u) := by
      unfold ener
      rw [← sum_sub_distrib]
      refine sum_le_sum fun u _ => ?_
      have g1 := mN (k+1) u
      have g2 : (m k u : ℝ) ≤ m (k+1) u := by exact_mod_cast mono k u
      have g3 : (0 : ℝ) ≤ m k u := Nat.cast_nonneg _
      rcases (N0 u).eq_or_lt with h | h
      · rw [← h, div_zero, div_zero]; linarith
      · rw [← sub_div, div_le_iff₀ h]
        nlinarith [mul_nonneg (sub_nonneg.mpr g2) (by linarith : 0 ≤ 2 * size π u - m (k+1) u - m k u)]
    rw [← mul_sum, sum_sub_distrib, tot, tot] at h1
    have h2 : ((A (k+1)).card : ℝ) ≤ (A k).card + q := by exact_mod_cast a5 k
    rw [Vs]; linarith
  have en : ∀ k, 0 ≤ ener (size π) m k := fun k =>
    sum_nonneg fun u _ => div_nonneg (sq_nonneg _) (N0 u)
  have t0 : ∀ k, 0 ≤ tee (size π) m k := fun k => Real.sqrt_nonneg _
  have t2 : ∀ k, (n : ℝ) ^ 2 / 2 * tee (size π) m k ^ 2 = ener (size π) m k := fun k => by
    rw [tee, Vs, Real.sq_sqrt (div_nonneg (en k) (by positivity))]; field_simp
  have t1 : ∀ k, tee (size π) m k ≤ 1 := by
    intro k
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one V0]
    refine sum_le_sum fun u _ => ?_
    have h1 := mN k u
    rcases (N0 u).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_le_iff₀ h, sq]; exact mul_le_mul h1 h1 (Nat.cast_nonneg _) h.le
  have fin : (n : ℝ) ^ 2 / 2 * (2 * (1 - tee (size π) m K ^ 2)) ≤ 6 * n := by
    have h1 : 2 * (S.card : ℝ) - (n : ℝ) ^ 2 / 2 ≤ ener (size π) m K := by
      rw [← a4, ← tot, ← Vs, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun u _ => ?_
      rcases (N0 u).eq_or_lt with h | h
      · have := mN K u; rw [← h] at this ⊢
        have h0 : (m K u : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
        rw [h0]; simp
      · rw [le_div_iff₀ h]; nlinarith [sq_nonneg ((m K u : ℝ) - size π u)]
    rw [← t2] at h1
    nlinarith
  set err : ℝ := (n : ℝ) ^ 2 / √R + 2 * n with herr
  have R0 : 0 < √(R : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hR)
  have err0 : 0 ≤ err := by positivity
  have count := codes_count (c := ecell π) (S := S) (K := K) hb0 N0 hρ mono m0 mN mK
    (E := fun k => (∑ u, size π u) / 3 * tee (size π) m k ^ 3 + err) X (by
    intro x hx
    obtain ⟨h0, A, a1, a2, a3, a4, a5, a6, a7⟩ := hX x hx
    refine ⟨h0, A, a1, fun k _ u => a6 k u, fun k hk => (a7 k hk).trans ?_⟩
    have e1 : 2 * ∑ u, (m (k+1) u : ℝ) ^ 2 / size π u = (n * tee (size π) m (k+1)) ^ 2 := by
      have := t2 (k+1)
      unfold ener at this
      rw [← this]; ring
    have e2 : ((n * tee (size π) m (k+1)) ^ 2) ^ ((3 : ℝ) / 2) = (n * tee (size π) m (k+1)) ^ 3 := by
      have h : 0 ≤ (n : ℝ) * tee (size π) m (k+1) := mul_nonneg (by linarith) (t0 _)
      rw [← Real.rpow_natCast, ← Real.rpow_mul h, ← Real.rpow_natCast]
      norm_num
    have z : ((univ \ S).card : ℝ) = n - 1 := by rw [hZ, Nat.cast_sub (by omega)]; norm_num
    rw [e1, e2, z, Vs, hV, ← hb, bn, herr]
    set t := tee (size π) m (k+1)
    have ht0 : 0 ≤ t ^ 3 := pow_nonneg (t0 _) 3
    have ht1 : t ^ 3 ≤ 1 := pow_le_one₀ (t0 _) (t1 _)
    set r : ℝ := (n : ℝ) ^ 2 / √R
    have r0 : 0 ≤ r := by positivity
    have h1 : (n : ℝ) ^ 2 * t ^ 3 ≤ (n : ℝ) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) ht1
    have h2 : 0 ≤ ((n : ℝ) - 4) * r := mul_nonneg (by linarith) r0
    have ex : ((n : ℝ) * t) ^ 3 = n * ((n : ℝ) ^ 2 * t ^ 3) := by ring
    rw [ex]
    nlinarith)
  refine count.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have bud := budget_bound (N := size π) (m := m) (K := K) N0 V0 hρ mono m0 mN inc hη
  rw [Vs] at bud
  have ones : ∑ k ∈ range K, mu (lam (size π) m ρ) K (k+1) ≤ 2 / ρ := by
    have h := abel (lam (size π) m ρ) (fun k => if k = 0 then 0 else 1) (by simp) K
    simp only [Nat.succ_ne_zero, ite_false, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false] at h
    rw [h]
    obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le' hK
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, sub_self, mul_zero, sum_const_zero, zero_add, ite_true,
      sub_zero, mul_one]
    have := ess_ge (N := size π) (m := m) (ρ := ρ) 1
    unfold lam
    have : ρ ≤ (1 + ess (size π) m ρ 1) * ess (size π) m ρ 1 := by nlinarith
    gcongr
  have ones' := mul_le_mul_of_nonneg_left ones err0
  have sp : ∑ k ∈ range K, mu (lam (size π) m ρ) K (k+1) *
      ((∑ u, size π u) / 3 * tee (size π) m (k+1) ^ 3 + err) + rest (size π) m ρ K +
        losses (size π) m ρ K =
      budget (size π) m ρ K + err * ∑ k ∈ range K, mu (lam (size π) m ρ) K (k+1) := by
    unfold budget rest losses
    simp only [mul_add, sum_add_distrib]
    rw [← sum_mul]; ring
  rw [sp]
  unfold slack
  linarith

theorem codes_two {n b : ℕ} (hV : Fintype.card V = n) (hb : b = n - (1+1)) (hn : 6 ≤ n) {S : Finset (Ridge V (1+1))}
    (hS : 2 * (S.card : ℝ) = ((n : ℝ) - 1) * (n - 2))
    (hZ : (univ \ S).card = n - 1) {K q R : ℕ} (hK : 0 < K) (hR : 0 < R)
    (hKq : S.card ≤ K * q) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hq : 2 * (q : ℝ) ≤ η ^ 2 * ((n : ℝ) ^ 2 / 2))
    (label : ∀ f : Fin K → (Fin (1+1) → V) → ℝ, (∀ k x, 0 ≤ f k x) → (∀ k x, f k x ≤ 1) →
      (∀ k x, f k (swap x) = f k x) → ∃ π : V → L, ∀ k, ∀ u : Layer V 1,
      (∑ x, (f k x - mean (pcell π) (f k) (pcell π x)) * ∏ i, bit (u i (i.removeNth x))) ^ 2 ≤
        (Fintype.card (Fin (1+1) → V) : ℝ) ^ 2 / R) :
    ((codes inc S (facets V (1+1)) b).card : ℝ) ≤
      (Fintype.card L : ℝ) ^ n *
        ((n : ℝ) ^ 2 + 1) ^ (Fintype.card (Sym2 L) * (K+1)) *
      (((b : ℝ)) ^ S.card * Real.exp
      ((n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + η)) +
        slack (n) R ρ (Fintype.card (Sym2 L)))) := by
  let D := (V → L) × (Fin (K+1) → Sym2 L → Fin (n^2+1))
  let ex : (Fin (K+1) → Sym2 L → Fin (n^2+1)) → ℕ → Sym2 L → ℕ :=
    fun μ k u => (μ ⟨min k K, by omega⟩ u).val
  let P : D → Finset (Ridge V (1+1) → Fin b) := fun D =>
    (codes inc S (facets V (1+1)) b).filter fun x =>
      Chain S K q R D.1 (ex D.2) fun i => (x i).val
  have Sn : S.card ≤ n ^ 2 := by
    have : (S.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (6 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact_mod_cast this
  have cover : codes inc S (facets V (1+1)) b ⊆ (univ : Finset D).biUnion P := by
    intro x hx
    have hp := (mem_codes.mp hx).2
    obtain ⟨B, run⟩ := hp.run (policy inc)
    obtain ⟨B, b0, b1, b2, b3⟩ := prefixes run.path
    have bmono : Monotone B := monotone_nat_of_le_succ b1
    let A : ℕ → Finset (Ridge V (1+1)) := fun k => B (k * q)
    have AK : ∀ k, K ≤ k → A k = S := fun k hk => by
      refine eq_of_subset_of_card_le (b3 _).1 ?_
      change S.card ≤ (B (k * q)).card
      rw [b2]
      exact le_min (hKq.trans (Nat.mul_le_mul_right _ hk)) le_rfl
    obtain ⟨π, reg⟩ := label (fun k => ind (A (k.val+1))) (fun k x => (ind_01 _ x).1)
      (fun k x => (ind_01 _ x).2) (fun k x => ind_swap _ x)
    have small : ∀ k u, num (ecell π) (A k) u < n^2+1 := fun k u =>
      Nat.lt_succ_of_le (((card_filter_le _ _).trans (card_le_card (b3 _).1)).trans Sn)
    let μ : Fin (K+1) → Sym2 L → Fin (n^2+1) := fun k u => ⟨num (ecell π) (A k.val) u, small _ _⟩
    have hμ : ∀ k u, num (ecell π) (A k) u = ex μ k u := by
      intro k u
      change _ = num (ecell π) (A (min k K)) u
      rcases le_total k K with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, AK k h, AK K le_rfl]
    refine mem_biUnion.mpr ⟨(π, μ), mem_univ _, mem_filter.mpr ⟨hx, A, fun k => (b3 _).1, ?_, ?_,
      AK K le_rfl, ?_, hμ, ?_⟩⟩
    · change B (0 * q) = ∅
      rw [zero_mul, b0]
    · intro k; exact bmono (Nat.mul_le_mul_right _ (Nat.le_succ k))
    · intro k
      change (B ((k+1) * q)).card ≤ (B (k * q)).card + q
      rw [b2, b2, Nat.succ_mul]; omega
    · intro k hk
      have h1 := prefix_full (b3 ((k+1) * q)).1 (b3 ((k+1) * q)).2
      have h2 := full_bound (A (k+1)) π (reg ⟨k, hk⟩)
      simp only [hμ] at h2
      refine h1.trans (add_le_add ?_ le_rfl)
      rw [le_div_iff₀ (by norm_num), mul_comm]
      rw [hV] at h2 ⊢
      exact h2
  have each : ∀ d : D, ((P d).card : ℝ) ≤ ((b : ℝ)) ^ S.card * Real.exp
      ((n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + η)) + slack n R ρ (Fintype.card (Sym2 L))) :=
    fun d => data_count hV hb hn hS hZ hK hR hρ hη hq d.1 (ex d.2) (P d) fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact ⟨(mem_codes.mp h1).1, h2⟩
  have cD : (Fintype.card D : ℝ) = (Fintype.card L : ℝ) ^ n *
      ((n : ℝ) ^ 2 + 1) ^ (Fintype.card (Sym2 L) * (K+1)) := by
    change (Fintype.card ((V → L) × (Fin (K+1) → Sym2 L → Fin (n^2+1))) : ℝ) = _
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, hV, pow_mul]
    push_cast; rfl
  calc _ ≤ (((univ : Finset D).biUnion P).card : ℝ) := by exact_mod_cast card_le_card cover
    _ ≤ ∑ d : D, ((P d).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _d : D, ((b : ℝ)) ^ S.card * Real.exp
      ((n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + η)) + slack n R ρ (Fintype.card (Sym2 L))) :=
        sum_le_sum fun d _ => each d
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, cD]

lemma slots_two {n : ℕ} (hn : 2 ≤ n) : 2 * (slots n (1+1) : ℝ) = ((n : ℝ) - 1) * (n - 2) := by
  rw [slots]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : 2 * (k + 1).choose 2 = (k + 1) * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd)
  have h' : 2 * (((k + 2 - 1).choose (1+1) : ℕ) : ℝ) = ((k : ℝ) + 1) * k := by exact_mod_cast h
  rw [h']; push_cast; ring

/-- Finite bound with the label type fixed. -/
lemma codes_const {K R : ℕ} (hK : 0 < K) (hR : 0 < R) {ρ : ℝ} (hρ : 0 < ρ)
    (hK1 : 4 / ρ ^ 2 < K) :
    ∃ cL c : ℕ, ∀ n : ℕ, 6 ≤ n → 8 / ρ ^ 2 ≤ n → ∀ S : Finset (Ridge (Fin n) (1+1)),
      S.card = slots n (1+1) → ((codes inc S (facets (Fin n) (1+1)) (n - (1+1))).card : ℝ) ≤
      (cL : ℝ) ^ n * ((n : ℝ) ^ 2 + 1) ^ (c * (K+1)) * (((n - (1+1) : ℕ) : ℝ) ^ slots n (1+1) *
        Real.exp ((n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + ρ)) + slack n R ρ c)) := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨Fintype.card (Label (K * R)), @Fintype.card (Sym2 (Label (K * R))) inferInstance, fun n hn hnρ S hS => ?_⟩
  have n6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : 2 * (S.card : ℝ) = ((n : ℝ) - 1) * (n - 2) := by
    rw [hS]; exact slots_two (by omega)
  have hZ : (univ \ S).card = n - 1 := by
    rw [roots_card (by omega) S hS, Nat.choose_one_right]
  have hq : 2 * ((S.card / K + 1 : ℕ) : ℝ) ≤ ρ ^ 2 * ((n : ℝ) ^ 2 / 2) := by
    have h1 : ((S.card / K : ℕ) : ℝ) ≤ S.card / K := Nat.cast_div_le
    have h2 : (S.card : ℝ) / K ≤ (n : ℝ) ^ 2 / 2 * (ρ ^ 2 / 4) := by
      rw [div_le_iff₀ K0]
      rw [div_lt_iff₀ (by positivity)] at hK1
      have h3 : 2 * (S.card : ℝ) ≤ (n : ℝ) ^ 2 := by rw [hs2]; nlinarith
      have h4 : (n : ℝ) ^ 2 / 2 * 1 ≤ (n : ℝ) ^ 2 / 2 * (K * ρ ^ 2 / 4) := by gcongr; linarith
      linarith
    have h5 : 8 ≤ ρ ^ 2 * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hnρ
      have : (n : ℝ) * ρ ^ 2 ≤ (n : ℝ) ^ 2 * ρ ^ 2 := by gcongr; nlinarith
      linarith
    push_cast
    linarith
  have := codes_two (V := Fin n) (L := Label (K * R)) (Fintype.card_fin n) rfl hn hs2 (by convert hZ) hK hR
    (q := S.card / K + 1) (by
      have := Nat.lt_div_mul_add (a := S.card) hK
      rw [Nat.mul_succ, mul_comm]; omega) hρ hρ.le hq
    (fun f h0 h1 h2 => regular_all hR f h0 h1 h2)
  rw [hS] at this
  convert this

/-- Collecting the exponents. -/
lemma exponent_two {n s cL e cS R : ℕ} {ε ρ L C1 : ℝ} (hρ : 0 < ρ) (hρd : ρ = ε / 40)
    (hn : 6 ≤ n) (L1 : 1 ≤ L) (s2 : 2 * (s : ℝ) = ((n : ℝ) - 1) * (n - 2))
    (hC1 : 0 ≤ C1 ∧ C1 = 2 + Real.log ((1 + ρ) / ρ) + 2 * Real.log 2)
    (sR : 1 / √(R : ℝ) * (2 / ρ) ≤ ρ)
    (neg : (2 + cL + 3 * e + 6 + cS * C1 + 4 / ρ) * ((n : ℝ) ^ 1 * L) ≤ ε / 2 * s) :
    ((n - 1 : ℕ) : ℝ) * ((((1:ℕ) : ℝ) + 1) * L) + (n * cL + e * (3 * L) + (s * L +
      ((n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + ρ)) + slack n R ρ cS))) ≤
      s * (L - (3 - 4 * Real.log 2) + ε) := by
  obtain ⟨C10, hC1⟩ := hC1
  have hε : 0 < ε := by linarith
  have n6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have c0 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have nL : (n : ℝ) ≤ n * L := le_mul_of_one_le_right n0.le L1
  have LL : L ≤ n * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have oL : 1 ≤ (n : ℝ) * L := by linarith
  have i1 : ((n - 1 : ℕ) : ℝ) * ((((1:ℕ) : ℝ) + 1) * L) ≤ 2 * (n * L) := by
    have : ((n - 1 : ℕ) : ℝ) * L ≤ n * L := by gcongr
    push_cast; linarith
  have i2 : (n : ℝ) * cL ≤ cL * (n * L) := by
    rw [mul_comm]; gcongr
  have i3 : (e : ℝ) * (3 * L) ≤ 3 * e * (n * L) := by
    calc (e : ℝ) * (3 * L) = 3 * e * L := by ring
      _ ≤ _ := by gcongr
  have i4 : (cS : ℝ) * C1 ≤ cS * C1 * (n * L) := le_mul_of_one_le_right (by positivity) oL
  have i5 : 2 * (n : ℝ) * (2 / ρ) ≤ 4 / ρ * (n * L) := by
    calc 2 * (n : ℝ) * (2 / ρ) = 4 / ρ * n := by ring
      _ ≤ _ := by gcongr
  have i6 : (n : ℝ) ^ 2 / √(R : ℝ) * (2 / ρ) ≤ (n : ℝ) ^ 2 * ρ := by
    calc _ = (n : ℝ) ^ 2 * (1 / √(R : ℝ) * (2 / ρ)) := by ring
      _ ≤ _ := by gcongr
  have i7 : (n : ℝ) ^ 2 ≤ 4 * s := by nlinarith
  have i8 : (n : ℝ) ^ 2 * ρ ≤ 4 * s * ρ := by gcongr
  have l2 : 4 * Real.log 2 - 3 ≤ 0 := by linarith [Real.log_two_lt_d9]
  have i9 : (n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3) ≤ s * (4 * Real.log 2 - 3) :=
    mul_le_mul_of_nonpos_right (by nlinarith) l2
  have i10 : 4 * (s : ℝ) * ρ = s * ε / 10 := by rw [hρd]; ring
  have se : 0 ≤ (s : ℝ) * ε := by positivity
  rw [pow_one] at neg
  have neg' : (2 + cL + 3 * e + 6 + cS * C1 + 4 / ρ) * ((n : ℝ) * L) ≤ ε / 2 * s := neg
  have x1 : (n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + ρ)) =
      (n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3) + 2 * ((n : ℝ) ^ 2 * ρ) := by ring
  have x2 : slack n R ρ cS = 6 * n + cS * C1 + ((n : ℝ) ^ 2 / √(R : ℝ) * (2 / ρ) +
      2 * (n : ℝ) * (2 / ρ)) := by unfold slack; rw [← hC1]; ring
  have x3 : (s : ℝ) * (L - (3 - 4 * Real.log 2) + ε) =
      s * L + s * (4 * Real.log 2 - 3) + s * ε := by ring
  have x4 : (2 + cL + 3 * e + 6 + cS * C1 + 4 / ρ) * ((n : ℝ) * L) = 2 * (n * L) + cL * (n * L) +
      3 * e * (n * L) + 6 * (n * L) + cS * C1 * (n * L) + 4 / ρ * (n * L) := by ring
  have x5 : ε / 2 * (s : ℝ) = s * ε / 2 := by ring
  rw [x4, x5] at neg'
  rw [x1, x2, x3]
  have x6 : 6 * (n : ℝ) ≤ 6 * (n * L) := by linarith only [nL]
  clear hρd sR s2 hC1 hn c0 neg x1 x2 x3 x4 x5
  generalize ((n - 1 : ℕ) : ℝ) * ((((1:ℕ) : ℝ) + 1) * L) = y1 at *
  generalize (n : ℝ) ^ 2 / √(R : ℝ) * (2 / ρ) = y2 at *
  generalize 2 * (n : ℝ) * (2 / ρ) = y3 at *
  generalize 4 / ρ * ((n : ℝ) * L) = y4 at *
  generalize (n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3) = y5 at *
  generalize (s : ℝ) * (4 * Real.log 2 - 3) = y6 at *
  generalize (cS : ℝ) * C1 * (n * L) = y7 at *
  linarith only [i1, i2, i3, i4, i5, i6, i8, i9, i10, x6, neg', se]

/-- The constant `3 - 4 log 2` for all collapsible supports. -/
theorem numerator_two {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (collapseCount n (1+1) : ℝ) ≤ Real.exp ((slots n (1+1) : ℝ) *
      (Real.log n - (3 - 4 * Real.log 2) + ε)) := by
  set ρ := ε / 40 with hρd
  have hρ : 0 < ρ := by positivity
  obtain ⟨K, hK1⟩ := exists_nat_gt (4 / ρ ^ 2)
  have K0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK1
  have hK : 0 < K := by exact_mod_cast K0
  obtain ⟨R, hR1⟩ := exists_nat_gt ((2 / ρ ^ 2) ^ 2)
  have R0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR1
  have hR : 0 < R := by exact_mod_cast R0
  have sR : 1 / √(R : ℝ) * (2 / ρ) ≤ ρ := by
    have h : 2 / ρ ^ 2 < √(R : ℝ) := Real.lt_sqrt_of_sq_lt hR1
    have h0 : 0 < √(R : ℝ) := Real.sqrt_pos.mpr R0
    rw [div_lt_iff₀ (by positivity)] at h
    rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
    calc 2 ≤ √(R : ℝ) * ρ ^ 2 := h.le
      _ = _ := by ring
  obtain ⟨cL, cS, hcS⟩ := codes_const hK hR hρ hK1
  set C1 := 2 + Real.log ((1 + ρ) / ρ) + 2 * Real.log 2 with hC1
  have C10 : 0 ≤ C1 := by
    have : 0 ≤ Real.log ((1 + ρ) / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    linarith
  set e : ℕ := cS * (K+1) with he
  have hC : (0 : ℝ) ≤ 2 + cL + 3 * e + 6 + cS * C1 + 4 / ρ := by positivity
  filter_upwards [negligible 1 hC (half_pos hε), eventually_ge_atTop 6,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8 / ρ ^ 2)] with n neg hn hnρ
  have n6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  set s := slots n (1+1) with hs
  set L := Real.log n with hL
  have L1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le n0]
    linarith [Real.exp_one_lt_three]
  have s2 : 2 * (s : ℝ) = ((n : ℝ) - 1) * (n - 2) := slots_two (by omega)
  set B := (cL : ℝ) ^ n * ((n : ℝ) ^ 2 + 1) ^ e * (((n - (1+1) : ℕ) : ℝ) ^ s *
        Real.exp ((n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + ρ)) + slack n R ρ cS)) with hB
  have B0 : 0 ≤ B := by positivity
  have total := Collapse.simplex (V := Fin n) (d := 1+1) (by rw [Fintype.card_fin]; omega) s ⌊B⌋₊ (by
    intro S hS
    rw [Fintype.card_fin]
    exact Nat.le_floor (hcS n hn hnρ S hS))
  rw [Fintype.card_fin] at total
  have total' : (collapseCount n (1+1) : ℝ) ≤ ((n.choose (1+1)).choose s : ℝ) * B := by
    calc (collapseCount n (1+1) : ℝ) ≤ (((n.choose (1+1)).choose s * ⌊B⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast total
      _ ≤ _ := by push_cast; gcongr; exact Nat.floor_le B0
  refine total'.trans ?_
  have r1 := roots_exp (p := 1) (n := n) (by omega)
  rw [Nat.choose_one_right] at r1
  have r2 : (cL : ℝ) ^ n ≤ Real.exp (n * cL) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (cL : ℝ)]) _
  have r3 : ((n : ℝ) ^ 2 + 1) ^ e ≤ Real.exp (e * (3 * L)) := by
    rw [Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : Real.exp (3 * L) = (n : ℝ) ^ 3 := by
      have h : Real.exp (((3:ℕ):ℝ) * L) = Real.exp L ^ 3 := by rw [Real.exp_natCast_mul]
      rw [Real.exp_log n0] at h
      exact_mod_cast h
    rw [this]; nlinarith [sq_nonneg (n : ℝ)]
  have r4 : ((n - (1+1) : ℕ) : ℝ) ^ s ≤ Real.exp (s * L) := by
    rw [Real.exp_natCast_mul, Real.exp_log n0]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le _ _) _
  have all : ((n.choose (1+1)).choose s : ℝ) * B ≤
      Real.exp (((n - 1 : ℕ) : ℝ) * ((((1:ℕ) : ℝ) + 1) * L)) * (Real.exp (n * cL) * Real.exp (e * (3 * L)) *
        (Real.exp (s * L) *
          Real.exp ((n : ℝ) ^ 2 / 2 * (4 * Real.log 2 - 3 + 2 * (ρ + ρ)) + slack n R ρ cS))) := by
    rw [hB]; gcongr
  refine all.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  exact exponent_two hρ hρd (by omega) L1 s2 ⟨C10, hC1⟩ sR neg

/-- Two-dimensional collapsible hypertrees: `C ≤ (e^{-(3 - 4 log 2) + o(1)} n) ^ C(n-1, 2)`. -/
theorem collapsible_upper_two {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ((collapsibleTrees n 2).card : ℝ) ≤ Real.exp ((slots n 2 : ℝ) *
      (Real.log n - (3 - 4 * Real.log 2) + ε)) := by
  filter_upwards [numerator_two hε, eventually_ge_atTop 1] with n h hn
  exact (Nat.cast_le.mpr (collapsible_le hn)).trans h

end Rarity.Two
