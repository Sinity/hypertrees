/- SPDX-License-Identifier: Apache-2.0 -/
import Columns
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Planting even configurations into bases of an integer matrix.
If many configurations are independent over the rationals on a few rows, but
have sum zero modulo two, few bases have small deficit modulo two. -/
noncomputable section
namespace Planting
open Finset LabelledColumns Submodule
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E] (A : E → I → ℤ)

abbrev rat (e : E) (i : I) : ℚ := (A e i : ℚ)
abbrev bin (e : E) (i : I) : ZMod 2 := (A e i : ZMod 2)

/-- Columns that do not vanish on the rows in `W`. -/
def touching (W : Finset I) : Finset E := univ.filter fun e => ∃ i ∈ W, A e i ≠ 0

variable {A}

omit [Fintype I] in
lemma seed {S P : Finset E} {W : Finset I}
    (hS : LinearIndepOn ℚ (rat A) (S : Set E))
    (hP : LinearIndepOn ℚ (fun e (i : W) => rat A e i) (P : Set E)) :
    LinearIndepOn ℚ (rat A) (↑((S \ touching A W) ∪ P) : Set E) := by
  rw [linearIndepOn_finset_iff]
  intro g hg
  have zero : ∀ e ∈ S \ touching A W, ∀ i ∈ W, A e i = 0 := by
    intro e he i hi
    by_contra h
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _, i, hi, h⟩)
  have onP : ∀ e ∈ P, g e = 0 := by
    refine linearIndepOn_finset_iff.mp hP g ?_
    funext i
    have h := congrFun hg i.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    rw [← h]
    refine sum_subset (s₁ := P) (s₂ := (S \ touching A W) ∪ P) subset_union_right
      fun e he hn => ?_
    have he' := (mem_union.mp he).resolve_right hn
    simp [rat, zero e he' i i.2]
  intro e he
  by_cases hp : e ∈ P
  · exact onP e hp
  have he' := (mem_union.mp he).resolve_right hp
  let g' : E → ℚ := fun x => if x ∉ P ∧ x ∉ touching A W then g x else 0
  have sum : ∑ x ∈ S, g' x • rat A x = 0 := by
    rw [← hg]
    simp only [g', ite_smul, zero_smul]
    rw [← sum_filter]
    refine sum_subset (fun x hx => ?_) (fun x hx hn => ?_)
    · obtain ⟨h1, -, h3⟩ := mem_filter.mp hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨h1, h3⟩)
    · have : x ∈ P := by
        by_contra hp'
        obtain ⟨h1, h2⟩ := mem_sdiff.mp ((mem_union.mp hx).resolve_right hp')
        exact hn (mem_filter.mpr ⟨h1, hp', h2⟩)
      rw [onP x this, zero_smul]
  have h := linearIndepOn_finset_iff.mp hS g' sum e (mem_sdiff.mp he').1
  simpa [g', hp, (mem_sdiff.mp he').2] using h

omit [Fintype E] in
lemma rank_union (S T : Finset E) :
    rankOn (ZMod 2) (bin A) (S ∪ T) ≤ rankOn (ZMod 2) (bin A) S + T.card := by
  have e : colSpan (ZMod 2) (bin A) (S ∪ T) =
      colSpan (ZMod 2) (bin A) S ⊔ colSpan (ZMod 2) (bin A) T := by
    unfold colSpan
    rw [coe_union, Set.image_union, span_union]
  unfold rankOn
  rw [e]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (rank_le_card (ZMod 2) (bin A) T) _)

omit [Fintype E] in
lemma rank_mono {S T : Finset E} (h : S ⊆ T) :
    rankOn (ZMod 2) (bin A) S ≤ rankOn (ZMod 2) (bin A) T :=
  Submodule.finrank_mono (span_mono (Set.image_mono (coe_subset.mpr h)))

omit [Fintype I] in
/-- Even subsets of `B` are at most `2 ^ (|B| - rank)`. -/
lemma even_subsets (B : Finset E) (F : Finset (Finset E)) {q : ℕ}
    (hF : ∀ P ∈ F, P ⊆ B ∧ ∑ e ∈ P, bin A e = 0)
    (hq : B.card ≤ rankOn (ZMod 2) (bin A) B + q) : F.card ≤ 2 ^ q := by
  let f : (B → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    Fintype.linearCombination (ZMod 2) (fun e : B => bin A e.val)
  have hr : Module.finrank (ZMod 2) (LinearMap.range f) = rankOn (ZMod 2) (bin A) B := by
    rw [Fintype.range_linearCombination, span_labels]
  have hk : Module.finrank (ZMod 2) (LinearMap.ker f) ≤ q := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hr, Module.finrank_pi, Fintype.card_coe] at h
    omega
  have card : Fintype.card (LinearMap.ker f) ≤ 2 ^ q := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right two_pos hk
  refine le_trans ?_ card
  rw [← card_univ]
  let u : Finset E → B → ZMod 2 := fun P e => if e.val ∈ P then 1 else 0
  have hu : ∀ P ∈ F, u P ∈ LinearMap.ker f := by
    intro P hP
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, ← (hF P hP).2]
    simp only [u, ite_smul, one_smul, zero_smul]
    rw [sum_coe_sort B (fun e => if e ∈ P then bin A e else 0), sum_ite_mem,
      inter_eq_right.mpr (hF P hP).1]
  refine card_le_card_of_injOn (fun P => if h : u P ∈ LinearMap.ker f then ⟨u P, h⟩ else 0)
    (fun _ _ => mem_univ _) ?_
  intro P hP Q hQ h
  have h' : u P = u Q := by
    simpa [hu P hP, hu Q hQ] using h
  ext e
  by_cases he : e ∈ B
  · have := congrFun h' ⟨e, he⟩
    simp only [u] at this
    by_cases h1 : e ∈ P <;> by_cases h2 : e ∈ Q <;> simp_all
  · exact ⟨fun h => absurd ((hF P hP).1 h) he, fun h => absurd ((hF Q hQ).1 h) he⟩

/-- **Reverse count.** Let `F` be a family of sets of `p` columns, each with sum zero
modulo two and independent over the rationals on a set of rows which at most `g`
columns touch. Then, among the bases, those with deficit at most `t` modulo two
satisfy `#{deficit ≤ t} * #F ≤ #bases * (2 ^ (p + t) * choose g p)`. -/
theorem reverse_count {s p g t : ℕ} (rank : totalRank ℚ (rat A) = s)
    (F : Finset (Finset E)) (W : Finset E → Finset I)
    (size : ∀ P ∈ F, P.card = p)
    (even : ∀ P ∈ F, ∑ e ∈ P, bin A e = 0)
    (indep : ∀ P ∈ F, LinearIndepOn ℚ (fun e (i : W P) => rat A e i) (P : Set E))
    (touch : ∀ P ∈ F, (touching A (W P)).card ≤ g) :
    ((bases ℚ (rat A) s).filter fun S => s ≤ rankOn (ZMod 2) (bin A) S + t).card * F.card ≤
      (bases ℚ (rat A) s).card * (2 ^ (p + t) * g.choose p) := by
  set L := (bases ℚ (rat A) s).filter fun S => s ≤ rankOn (ZMod 2) (bin A) S + t with hL
  have inside : ∀ P ∈ F, P ⊆ touching A (W P) := by
    intro P hP e he
    have h := (indep P hP).ne_zero he
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact mem_filter.mpr ⟨mem_univ _, i.val, i.2, by simpa [rat] using hi⟩
  have ex : ∀ x : Finset E × Finset E, x ∈ L ×ˢ F → ∃ B ∈ bases ℚ (rat A) s,
      (x.1 \ touching A (W x.2)) ∪ x.2 ⊆ B ∧ B \ x.2 ⊆ x.1 := by
    rintro ⟨S, P⟩ hx
    obtain ⟨hS, hP⟩ := mem_product.mp hx
    have hb := (mem_filter.mp hS).1
    obtain ⟨B, hB, hnew⟩ := extend ℚ (rat A)
      (seed (mem_filter.mp hb).2.2 (indep P hP)) (spans ℚ (rat A) rank hb)
    rw [rank] at hB
    obtain ⟨hc, hi, hs⟩ := (mem_over ℚ (rat A)).mp hB
    refine ⟨B, mem_filter.mpr ⟨mem_univ _, hc, hi⟩, hs, fun e he => ?_⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.mp he
    by_cases h : e ∈ (S \ touching A (W P)) ∪ P
    · exact (mem_sdiff.mp ((mem_union.mp h).resolve_right h2)).1
    · exact hnew e h1 h
  choose! f hf hsub hold using ex
  have main : (L ×ˢ F).card ≤ (2 ^ (p + t) * g.choose p) * ((L ×ˢ F).image f).card := by
    refine card_le_mul_card_image _ _ fun B hB => ?_
    have facts : ∀ x ∈ (L ×ˢ F).filter (fun x => f x = B),
        x.1 ∈ bases ℚ (rat A) s ∧ s ≤ rankOn (ZMod 2) (bin A) x.1 + t ∧ x.2 ∈ F ∧
        (x.1 \ touching A (W x.2)) ∪ x.2 ⊆ B ∧ B \ x.2 ⊆ x.1 := by
      intro x hx
      obtain ⟨hm, rfl⟩ := mem_filter.mp hx
      obtain ⟨hS, hP⟩ := mem_product.mp hm
      exact ⟨(mem_filter.mp hS).1, (mem_filter.mp hS).2, hP, hsub x hm, hold x hm⟩
    obtain ⟨x₀, hx₀, h₀⟩ := mem_image.mp hB
    have hBb : B ∈ bases ℚ (rat A) s := h₀ ▸ hf x₀ hx₀
    have hBc : B.card = s := (mem_filter.mp hBb).2.1
    have removed : ∀ x ∈ (L ×ˢ F).filter (fun x => f x = B),
        x.1 \ (B \ x.2) ∈ (touching A (W x.2)).powersetCard p := by
      intro x hx
      obtain ⟨h1, -, h3, h4, h5⟩ := facts x hx
      refine mem_powersetCard.mpr ⟨fun e he => ?_, ?_⟩
      · obtain ⟨he1, he2⟩ := mem_sdiff.mp he
        by_contra hn
        exact he2 (mem_sdiff.mpr ⟨h4 (mem_union_left _ (mem_sdiff.mpr ⟨he1, hn⟩)),
          fun h => hn (inside _ h3 h)⟩)
      · have hs := card_le_card (union_subset_iff.mp h4).2
        rw [card_sdiff_of_subset h5, card_sdiff_of_subset (union_subset_iff.mp h4).2,
          (mem_filter.mp h1).2.1, hBc, size _ h3]
        rw [size _ h3, hBc] at hs
        omega
    have hrank : B.card ≤ rankOn (ZMod 2) (bin A) B + (p + t) := by
      have hx : x₀ ∈ (L ×ˢ F).filter (fun x => f x = B) := mem_filter.mpr ⟨hx₀, h₀⟩
      obtain ⟨-, h2, h3, h4, h5⟩ := facts x₀ hx
      have hu : x₀.1 = (B \ x₀.2) ∪ (x₀.1 \ (B \ x₀.2)) := (union_sdiff_of_subset h5).symm
      have r := rank_union (A := A) (B \ x₀.2) (x₀.1 \ (B \ x₀.2))
      rw [← hu, (mem_powersetCard.mp (removed x₀ hx)).2] at r
      have := rank_mono (A := A) (sdiff_subset (s := B) (t := x₀.2))
      omega
    let Q := F.filter fun P => P ⊆ B
    have hQ : Q.card ≤ 2 ^ (p + t) := even_subsets B Q
      (fun P hP => ⟨(mem_filter.mp hP).2, even P (mem_filter.mp hP).1⟩) hrank
    calc
      _ ≤ (Q.sigma fun P => (touching A (W P)).powersetCard p).card := by
        refine card_le_card_of_injOn (fun x => ⟨x.2, x.1 \ (B \ x.2)⟩) ?_ ?_
        · intro x hx
          obtain ⟨-, -, h3, h4, -⟩ := facts x hx
          exact mem_sigma.mpr ⟨mem_filter.mpr ⟨h3, (union_subset_iff.mp h4).2⟩, removed x hx⟩
        · rintro ⟨S, P⟩ hx ⟨S', P'⟩ hy h
          obtain ⟨-, -, -, -, h5⟩ := facts _ hx
          obtain ⟨-, -, -, -, h5'⟩ := facts _ hy
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          obtain ⟨rfl, h⟩ := h
          refine Prod.ext ?_ rfl
          rw [← union_sdiff_of_subset h5, ← union_sdiff_of_subset h5', h]
      _ = ∑ P ∈ Q, (touching A (W P)).card.choose p := by simp [card_sigma]
      _ ≤ ∑ _P ∈ Q, g.choose p := sum_le_sum fun P hP =>
        Nat.choose_le_choose p (touch P (mem_filter.mp hP).1)
      _ = Q.card * g.choose p := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hQ
  rw [card_product] at main
  refine main.trans ?_
  rw [mul_comm]
  refine Nat.mul_le_mul_right _ (card_le_card ?_)
  intro B hB
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
  exact hf x hx

end Planting
end
