/- SPDX-License-Identifier: Apache-2.0 -/
import Price
import Weight

/-! The finite upper bound for the number of completable codes with given roots. -/
noncomputable section
namespace Rarity
open Finset Collapse
open scoped Classical Nat
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}

/-- Sum of a product over vectors which vanish outside `S`. -/
lemma sum_padded {I : Type} [Fintype I] [DecidableEq I] {b : ℕ} (S : Finset I) (w : I → Fin b → ℝ)
    (B : I → ℝ) (h0 : ∀ i ∈ S, ∀ k, 0 ≤ w i k) (hB : ∀ i ∈ S, ∑ k, w i k ≤ B i) :
    ∑ x ∈ univ.filter (fun x : I → Fin b => ∀ i ∉ S, (x i).val = 0), ∏ i ∈ S, w i (x i) ≤
      ∏ i ∈ S, B i := by
  let t : I → Finset (Fin b) := fun i => if i ∈ S then univ else univ.filter (·.val = 0)
  let ω : I → Fin b → ℝ := fun i k => if i ∈ S then w i k else 1
  have e1 : (univ.filter fun x : I → Fin b => ∀ i ∉ S, (x i).val = 0) = Fintype.piFinset t := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S <;> simp [h]
  have e2 : ∀ x : I → Fin b, ∏ i ∈ S, w i (x i) = ∏ i, ω i (x i) := by
    intro x
    simp only [ω, prod_ite_mem, univ_inter]
  have e3 : ∏ i ∈ S, B i = ∏ i, if i ∈ S then B i else 1 := by
    simp only [prod_ite_mem, univ_inter]
  rw [e1, sum_congr rfl fun x _ => e2 x, ← prod_univ_sum, e3]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => ?_) fun i _ => ?_
  · simp only [ω]; split
    next h => exact h0 i h k
    next => exact zero_le_one
  · simp only [ω, t]
    split
    next h => exact hB i h
    next h =>
      rw [sum_const, nsmul_eq_mul, mul_one]
      have : (univ.filter fun k : Fin b => k.val = 0).card ≤ 1 := by
        rw [card_le_one]
        intro a ha c hc
        exact Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)
      exact_mod_cast this

omit [DecidableEq V] in
lemma inside_card (S : Finset (Ridge V (p+1))) (F : Finset (Finset V)) :
    (inside inc S F).card ≤ F.card := by
  refine card_le_card fun e he => ?_
  have h : e ∈ F ∧ ∀ j ∈ S, ¬ inc j e := by simpa only [inside, mem_filter] using he
  exact h.1

lemma mem_codes {S : Finset (Ridge V (p+1))} {F : Finset (Finset V)} {b : ℕ}
    {x : Ridge V (p+1) → Fin b} : x ∈ codes inc S F b ↔
      (∀ i ∉ S, (x i).val = 0) ∧ Park inc S F (fun i => (x i).val) := by
  unfold codes
  simp only [mem_filter, mem_univ, true_and]

/-- Exponential weight of one entry. -/
def entry (b : ℕ) (l q κ : ℝ) (g : (Fin (p+1) → V) → ℝ) (i : Ridge V (p+1)) (k : Fin b) : ℝ :=
  Real.exp (-(l * (((k : ℕ) + 1) / b)) + q * max (κ * ave g i - ((k : ℕ) + 1) / b) 0)

lemma charge {b : ℕ} (hb0 : 0 < b) (S : Finset (Ridge V (p+1))) (F : Finset (Finset V))
    {l q κ : ℝ} (hl : 0 < l) (hq : 0 < q) (hκ : 0 ≤ κ) (g : (Fin (p+1) → V) → ℝ)
    (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1) :
    ∑ x ∈ codes inc S F b, ∏ i ∈ S, entry b l q κ g i (x i) ≤
      (b / tilt l) ^ S.card *
        Real.exp (tilt l / q * psi (q * κ) * ∑ i ∈ S, ave g i ^ 2) := by
  have sub : codes inc S F b ⊆
      univ.filter (fun x : Ridge V (p+1) → Fin b => ∀ i ∉ S, (x i).val = 0) := by
    intro x hx
    rw [mem_filter]
    exact ⟨mem_univ _, (mem_codes.mp hx).1⟩
  have pos : ∀ i k, 0 ≤ entry b l q κ g i k := fun i k => by unfold entry; positivity
  have h1 : ∑ x ∈ codes inc S F b, ∏ i ∈ S, entry b l q κ g i (x i) ≤
      ∑ x ∈ univ.filter (fun x : Ridge V (p+1) → Fin b => ∀ i ∉ S, (x i).val = 0),
        ∏ i ∈ S, entry b l q κ g i (x i) :=
    sum_le_sum_of_subset_of_nonneg sub fun x _ _ => prod_nonneg fun i _ => pos i _
  have h2 := sum_padded S (entry b l q κ g)
      (fun i => b / tilt l * Real.exp (tilt l / q * psi (q * κ) * ave g i ^ 2))
      (fun i _ k => pos i k)
      (fun i _ => moment hb0 hl hq hκ (ave_nonneg g0 i) (ave_le_one g1 i))
  have h3 : ∏ i ∈ S, (b / tilt l * Real.exp (tilt l / q * psi (q * κ) * ave g i ^ 2)) =
      (b / tilt l) ^ S.card *
        Real.exp (tilt l / q * psi (q * κ) * ∑ i ∈ S, ave g i ^ 2) := by
    rw [prod_mul_distrib, prod_const, mul_sum, Real.exp_sum]
  refine h1.trans (le_trans (le_of_eq ?_) (h2.trans_eq h3))
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter]

theorem codes_bound (hp : 1 ≤ p) (hn : p + 1 < Fintype.card V) (S : Finset (Ridge V (p+1)))
    {m R : ℕ} (hR : 0 < R)
    (lo : (univ \ S).card * (Fintype.card V - (p+1)) < m) (hi : m ≤ (facets V (p+1)).card)
    {l q κ Qmin : ℝ} (hl : 0 < l) (hq : 0 < q) (hκ : 0 ≤ κ)
    (hβ : 0 ≤ q * κ - tilt l / q * psi (q * κ))
    (hQ : ∀ Q : ℝ, 0 ≤ Q →
      ((p+2)! : ℝ) * (m - (univ \ S).card * ((Fintype.card V - (p+1) : ℕ) : ℝ)) ≤
        Q ^ (((p : ℝ) + 2) / (p + 1)) + (p+2) * (Fintype.card V : ℝ) ^ (p+2) / √R → Qmin ≤ Q) :
    ((codes inc S (facets V (p+1)) (Fintype.card V - (p+1))).card : ℝ) ≤
      (family V p R).card * (((Fintype.card V - (p+1) : ℕ) : ℝ) / tilt l) ^ S.card *
        Real.exp (l * ((facets V (p+1)).card / ((Fintype.card V - (p+1) : ℕ) : ℝ)) +
          q * (m / ((Fintype.card V - (p+1) : ℕ) : ℝ) + 1) -
          (q * κ - tilt l / q * psi (q * κ)) * (Qmin / ((p+1)! : ℝ))) := by
  set b := Fintype.card V - (p+1) with hb
  have hb0 : 0 < b := by omega
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb0
  have f0 : (0 : ℝ) < ((p+1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have K0 := tilt_pos hl
  set M := (facets V (p+1)).card with hM
  set f : ℝ := ((p+1)! : ℝ) with hf
  set β := q * κ - tilt l / q * psi (q * κ) with hβd
  let Q := fun g : (Fin (p+1) → V) → ℝ => ∑ x, g x ^ 2
  let X := fun (x : Ridge V (p+1) → Fin b) (i : Ridge V (p+1)) => (((x i).val : ℝ) + 1) / b
  let good := (family V p R).filter fun g => (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ Qmin ≤ Q g
  let w := fun (g : (Fin (p+1) → V) → ℝ) => entry b l q κ g
  let W := fun g => Real.exp (l * (M / b) + q * (m / b + 1) - q * κ * (Q g / f))
  -- every code is charged to a member of the family
  have one : ∀ x ∈ codes inc S (facets V (p+1)) b,
      (1 : ℝ) ≤ ∑ g ∈ good, W g * ∏ i ∈ S, w g i (x i) := by
    intro x hx
    obtain ⟨-, hpark⟩ := mem_codes.mp hx
    obtain ⟨B, run⟩ := hpark.run (policy inc)
    have r := run.path
    have total : ∑ i ∈ S, X x i ≤ M / b := by
      have h := (path_total r).budget
      rw [sdiff_empty] at h
      have h' : ∑ j ∈ S, ((x j).val + 1) ≤ M :=
        (Nat.le_add_left _ _).trans (h.trans (inside_card _ _))
      simp only [X]
      rw [← sum_div]
      gcongr
      exact_mod_cast h'
    obtain ⟨g, hg, g0, g1, h1, h2⟩ := price hp hn r hR lo hi (κ := κ)
    have hgood : g ∈ good := by
      simp only [good, mem_filter]
      exact ⟨hg, g0, g1, hQ _ (sum_nonneg fun _ _ => sq_nonneg _) h1⟩
    refine le_trans ?_ (single_le_sum (f := fun g => W g * ∏ i ∈ S, w g i (x i))
      (fun g _ => mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => (Real.exp_pos _).le))
      hgood)
    simp only [W, w, entry]
    rw [← Real.exp_sum, ← Real.exp_add, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum]
    refine Real.one_le_exp ?_
    have h3 := mul_le_mul_of_nonneg_left total hl.le
    have h4 := mul_le_mul_of_nonneg_left h2 hq.le
    simp only [X] at h3
    simp only [Q]
    linarith
  have fixed : ∀ g ∈ good, ∑ x ∈ codes inc S (facets V (p+1)) b, W g * ∏ i ∈ S, w g i (x i) ≤
      (b / tilt l) ^ S.card * Real.exp (l * (M / b) + q * (m / b + 1) - β * (Qmin / f)) := by
    intro g hg
    simp only [good, mem_filter] at hg
    obtain ⟨-, g0, g1, hQg⟩ := hg
    rw [← mul_sum]
    have h1 := charge hb0 S (facets V (p+1)) hl hq hκ g g0 g1
    have h2 : tilt l / q * psi (q * κ) * ∑ i ∈ S, ave g i ^ 2 ≤
        tilt l / q * psi (q * κ) * (Q g / f) :=
      mul_le_mul_of_nonneg_left (ave_sq S g)
        (mul_nonneg (div_nonneg K0.le hq.le) (psi_nonneg _))
    have h3 : β * (Qmin / f) ≤ β * (Q g / f) := by gcongr
    calc _ ≤ W g * ((b / tilt l) ^ S.card *
          Real.exp (tilt l / q * psi (q * κ) * ∑ i ∈ S, ave g i ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (b / tilt l) ^ S.card * Real.exp (l * (M / b) + q * (m / b + 1) - q * κ * (Q g / f) +
          tilt l / q * psi (q * κ) * ∑ i ∈ S, ave g i ^ 2) := by
          simp only [W]
          rw [Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [hβd] at h3 ⊢
          linarith
  calc ((codes inc S (facets V (p+1)) b).card : ℝ)
      = ∑ _x ∈ codes inc S (facets V (p+1)) b, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ codes inc S (facets V (p+1)) b, ∑ g ∈ good, W g * ∏ i ∈ S, w g i (x i) :=
        sum_le_sum one
    _ = ∑ g ∈ good, ∑ x ∈ codes inc S (facets V (p+1)) b, W g * ∏ i ∈ S, w g i (x i) :=
        sum_comm
    _ ≤ ∑ _g ∈ good, (b / tilt l) ^ S.card *
          Real.exp (l * (M / b) + q * (m / b + 1) - β * (Qmin / f)) := sum_le_sum fixed
    _ = good.card * ((b / tilt l) ^ S.card *
          Real.exp (l * (M / b) + q * (m / b + 1) - β * (Qmin / f))) := by simp
    _ ≤ (family V p R).card * ((b / tilt l) ^ S.card *
          Real.exp (l * (M / b) + q * (m / b + 1) - β * (Qmin / f))) := by
        gcongr
        exact filter_subset _ _
    _ = _ := by ring

end Rarity
