/- SPDX-License-Identifier: Apache-2.0 -/
import Hall
import Interface
import Covers.CoverMean

/-! Upper bound for the number of sets of columns which can be matched to distinct rows.
The bound for a fixed set of rows is `HallCount.count`, from lean-rarity. -/
noncomputable section
namespace Covers
open Real Set Filter Topology
open scoped Classical

variable {R E : Type} [Fintype R] [Fintype E] {a b d : ℕ}

/-- The columns of `S` have distinct representatives among their rows. -/
def Matched (G : Host R E a b) (S : Finset E) : Prop :=
  ∃ f : S → R, Function.Injective f ∧ ∀ e, f e ∈ G.rows e.1

/-- For a fixed set `Y` of `s` rows. -/
lemma matched_fixed (G : Host R E a b) (hb : 0 < b) (Y : Finset R) {m : ℝ} (hm : 0 < m) :
    ((Finset.univ.filter fun S : Finset E => HallCount.Matches (fun e (i : Y) => i.1 ∈ G.rows e) S).card : ℝ) ≤
      ((1 - exp (-m)) / (1 - exp (-m / b))) ^ Y.card / exp (-m / b) ^ (Fintype.card E - Y.card) := by
  have h1 := HallCount.count (fun e (i : Y) => i.1 ∈ G.rows e)
    (Finset.univ.filter fun S : Finset E => HallCount.Matches (fun e (i : Y) => i.1 ∈ G.rows e) S)
    (fun S hS => (Finset.mem_filter.mp hS).2) (fun _ => b) (fun i => by
      unfold HallCount.incidence
      refine le_of_eq (Eq.trans ?_ (star_card (G := G) i.1))
      unfold Host.star
      congr!)
  have h2 := HallCount.tilt_exp Y b (Fintype.card E - Fintype.card Y) hb hm
  rw [Fintype.card_coe] at h1 h2
  exact le_trans (by exact_mod_cast h1) h2

/-- All matched sets, by the choice of the set of representatives. -/
lemma matched_count (G : Host R E a b) (hb : 0 < b) (s : ℕ) {m : ℝ} (hm : 0 < m) :
    (NF (Matched G) s : ℝ) ≤ (Fintype.card R).choose s *
      (((1 - exp (-m)) / (1 - exp (-m / b))) ^ s / exp (-m / b) ^ (Fintype.card E - s)) := by
  have h : (Finset.univ.filter fun S : Finset E => S.card = s ∧ Matched G S) ⊆
      (Finset.univ.powersetCard s : Finset (Finset R)).biUnion fun Y =>
        Finset.univ.filter fun S : Finset E => HallCount.Matches (fun e (i : Y) => i.1 ∈ G.rows e) S := by
    intro S hS
    obtain ⟨hc, f, hf, hr⟩ := (Finset.mem_filter.mp hS).2
    set Y := Finset.univ.image f with hY
    have g : ∀ i : Y, ∃ e : S, f e = i.1 := fun i => by
      obtain ⟨e, -, he⟩ := Finset.mem_image.mp i.2
      exact ⟨e, he⟩
    choose g hg using g
    have gi : Function.Injective fun i => (g i).1 := fun i j hij =>
      Subtype.ext (by rw [← hg i, ← hg j, Subtype.ext hij])
    refine Finset.mem_biUnion.mpr ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i => (g i).1, gi⟩, ?_, fun i => ?_⟩⟩
    · rw [hY, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe, hc]
    · ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, rfl⟩; exact (g i).2
      · intro he
        have hm' : f ⟨e, he⟩ ∈ Y := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        refine ⟨⟨_, hm'⟩, ?_⟩
        have := hf (hg ⟨_, hm'⟩)
        rw [this]
    · change i.1 ∈ G.rows (g i).1
      rw [← hg i]; exact hr _
  have h1 : (NF (Matched G) s : ℝ) ≤ ∑ Y ∈ (Finset.univ.powersetCard s : Finset (Finset R)),
      ((Finset.univ.filter fun S : Finset E => HallCount.Matches (fun e (i : Y) => i.1 ∈ G.rows e) S).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h).trans Finset.card_biUnion_le
  refine h1.trans ?_
  rw [← Finset.card_univ (α := R), ← Finset.card_powersetCard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun Y hY => ?_
  have := matched_fixed G hb Y hm
  rwa [(Finset.mem_powersetCard.mp hY).2] at this

/-- A binomial coefficient close to the end of its row. -/
lemma choose_small {ε : ℝ} (hε : 0 < ε) : ∃ ζ > 0, ∀ D s : ℕ, s ≤ D → (D:ℝ) - s ≤ ζ * D →
    log (D.choose s) ≤ ε * D := by
  set t := min (ε/2) (1/2) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1/2 := min_le_right _ _
  have l0 : 0 < -log t := by linarith [log_neg t0 (by linarith)]
  refine ⟨ε / 2 / -log t, by positivity, fun D s hs h => ?_⟩
  have c0 : 0 < ((D.choose s : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have h1 : ((D.choose s : ℕ) : ℝ) * t ^ (D - s) ≤ (1 + t) ^ D := by
    rw [add_pow]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k => (1:ℝ) ^ k * t ^ (D - k) * (D.choose k))
      (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))
    rw [one_pow]; ring
  have h2 := log_le_log (by positivity) h1
  rw [log_mul c0.ne' (by positivity), log_pow, log_pow, Nat.cast_sub hs] at h2
  have h3 : log (1 + t) ≤ ε/2 := (by linarith [log_le_sub_one_of_pos (show 0 < 1 + t by linarith)] : log (1+t) ≤ t).trans (min_le_left _ _)
  have h4 : ((D:ℝ) - s) * -log t ≤ ε/2 * D := by
    calc _ ≤ ε / 2 / -log t * D * -log t := by gcongr
      _ = ε / 2 / -log t * -log t * D := by ring
      _ = _ := by rw [div_mul_cancel₀ _ l0.ne']
  have h5 : (D:ℝ) * log (1 + t) ≤ D * (ε/2) := by gcongr
  linarith

/-- The number of matchable sets has the exponent `I_a` at most. -/
theorem matched_upper (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) : ∃ ζ > 0, ∃ b₀ : ℕ, ∀ b ≥ b₀,
    ∀ (R E : Type) [Fintype R] [Fintype E] (G : Host R E (d+1) b) (s : ℕ), s ≤ Fintype.card R →
      (Fintype.card R : ℝ) - s ≤ ζ * Fintype.card R → 0 < NF (Matched G) s →
      log (NF (Matched G) s) ≤ s * log b + (-Rarity.treeCost d + ε) * Fintype.card R := by
  have a3 : (3:ℝ) ≤ (d:ℝ) + 1 := by have : (2:ℝ) ≤ d := by exact_mod_cast hd
                                    linarith
  obtain ⟨m, m0, -, -, sup, -, -⟩ := Rarity.optimizer a3
  have hcost : Rarity.treeCost d = Rarity.obj ((d:ℝ)+1) m := by unfold Rarity.treeCost; rw [sup]
  have em := Rarity.one_sub_exp_pos m0
  have a0 : 0 < (d:ℝ)+1 := by linarith
  rw [Rarity.obj_eq m0] at hcost
  set Q := |log m - log (1 - exp (-m))| + 1 with hQ
  have Q0 : 0 < Q := by positivity
  obtain ⟨ζ, z0, hz⟩ := choose_small (show 0 < ε/4 by linarith)
  obtain ⟨N, hN⟩ := exists_nat_ge (m / (ε/4))
  refine ⟨min ζ (ε / (4 * Q)), by positivity, N + 1, fun b hb R E _ _ G s hs hs' hpos => ?_⟩
  have bb : 0 < b := by omega
  have b0 : (0:ℝ) < b := by exact_mod_cast bb
  have D0 : (0:ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have mb : m / b ≤ ε/4 := by
    have h3 : (N:ℝ) ≤ b := by exact_mod_cast (by omega : N ≤ b)
    have h4 := hN.trans h3
    rw [div_le_iff₀ (by positivity)] at h4 ⊢
    linarith
  set D := Fintype.card R with hDd
  have hM : (Fintype.card E : ℝ) * (d+1) = D * b := by exact_mod_cast double_count G
  have hM' : (Fintype.card E : ℝ) * (m / b) = D * (m / (d+1)) := by
    rw [mul_div_assoc', div_eq_iff b0.ne', mul_div_assoc', div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination m * hM
  have u0 : 0 < m / b := div_pos m0 b0
  have eu : 0 < 1 - exp (-m / b) := by rw [neg_div]; exact Rarity.one_sub_exp_pos u0
  have N0 : (0:ℝ) < NF (Matched G) s := by exact_mod_cast hpos
  have c0 : (0:ℝ) < D.choose s := by exact_mod_cast Nat.choose_pos hs
  have key := log_le_log N0 (matched_count G bb s m0)
  rw [log_mul c0.ne' (by positivity), log_div (by positivity) (by positivity), log_pow, log_pow, log_exp,
    log_div em.ne' eu.ne'] at key
  have k1 := hz D s hs (hs'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) D0))
  have l2 : log (m / b) - m / b ≤ log (1 - exp (-m / b)) := by
    rw [show log (m / b) - m / b = log (m / b / exp (m / b)) by
      rw [log_div u0.ne' (exp_pos _).ne', log_exp]]
    refine log_le_log (div_pos u0 (exp_pos _)) ?_
    rw [div_le_iff₀ (exp_pos _), sub_mul, ← exp_add, neg_div]
    simp only [neg_add_cancel, exp_zero, one_mul]
    linarith [add_one_le_exp (m / b)]
  rw [log_div m0.ne' b0.ne'] at l2
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have sD : (s:ℝ) ≤ D := by exact_mod_cast hs
  have k2 : ((Fintype.card E - s : ℕ) : ℝ) * (-m / b) ≥ -(D * (m / (d+1))) := by
    rw [← hM', neg_div, mul_neg]
    have : ((Fintype.card E - s : ℕ) : ℝ) ≤ Fintype.card E := by exact_mod_cast Nat.sub_le _ _
    have := mul_le_mul_of_nonneg_right this u0.le
    linarith
  have k3 := mul_le_mul_of_nonneg_left l2 s0
  have k4 : (s:ℝ) * (m / b) ≤ D * (ε/4) := mul_le_mul sD mb u0.le D0
  have k5 : ((D:ℝ) - s) * (log m - log (1 - exp (-m))) ≤ ε/4 * D := by
    have h1 : log m - log (1 - exp (-m)) ≤ Q := by rw [hQ]; linarith [le_abs_self (log m - log (1 - exp (-m)))]
    calc _ ≤ ((D:ℝ) - s) * Q := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ ε / (4 * Q) * D * Q := by
        refine mul_le_mul_of_nonneg_right (hs'.trans ?_) Q0.le
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) D0
      _ = _ := by field_simp
  rw [hcost]
  linarith [mul_nonneg hε.le D0]

end Covers
