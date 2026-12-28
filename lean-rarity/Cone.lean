/- SPDX-License-Identifier: Apache-2.0 -/
import Final

/-! The definitions are not vacuous: the cone over a vertex is a collapsible hypertree,
so both counts are positive for every `n ≥ 1`. -/
noncomputable section
namespace Rarity
open Finset SignedSimplex HallCount
open scoped Classical

lemma star_collapses {n d : ℕ} (v : Fin n) (B : Finset (Finset (Fin n)))
    (hB : ∀ e ∈ B, v ∈ e ∧ e.card = d + 1) : Collapses d B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact .empty
    · obtain ⟨hv, hc⟩ := hB e he
      refine .step he (erase_subset v e) (by rw [card_erase_of_mem hv, hc]; rfl) ?_
        (ih _ (erase_ssubset he) fun f hf => hB f (mem_erase.mp hf).2)
      intro f hf hr
      obtain ⟨hvf, hcf⟩ := hB f hf
      have sub : e ⊆ f := by
        rw [← insert_erase hv]
        exact insert_subset hvf hr
      exact (eq_of_subset_of_card_le sub (by rw [hc, hcf])).symm

lemma star_eq {n : ℕ} (v : Fin n) (d : ℕ) : SignedSimplex.star v d = univ.image (starFacet v d) := by
  ext e
  constructor
  · intro he
    have hv : v ∈ e.val := (mem_filter.mp he).2
    have hc : e.val.card = d + 1 := (mem_powersetCard.mp e.2).2
    refine mem_image.mpr ⟨⟨e.val.erase v, mem_powersetCard.mpr
      ⟨fun x hx => ?_, by rw [card_erase_of_mem hv, hc]; rfl⟩⟩, mem_univ _, ?_⟩
    · exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
    · exact Subtype.ext (insert_erase hv)
  · intro he
    obtain ⟨i, -, rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _, star_mem v d i⟩

theorem cone_mem {n d : ℕ} (v : Fin n) : SignedSimplex.star v d ∈ collapsibleTrees n d := by
  have inj : Function.Injective (starFacet v d) := by
    intro i j h
    refine (star_diag v d j i).mp ?_
    rw [← h]
    exact (star_diag v d i i).mpr rfl
  have pre : ∀ e : SignedSimplex.star v d, ∃ i, starFacet v d i = e.val := by
    intro e
    have he : e.val ∈ univ.image (starFacet v d) := (star_eq v d) ▸ e.2
    obtain ⟨i, -, h⟩ := mem_image.mp he
    exact ⟨i, h⟩
  choose r hr using pre
  have rinj : Function.Injective r := fun a b h => Subtype.ext (by rw [← hr a, ← hr b, h])
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (tree_iff ℚ v d _).mpr ⟨?_, ?_⟩⟩, ?_⟩
  · have h := (star_independent ℚ v d).comp r rinj
    have e : (fun i => column ℚ d (starFacet v d i)) ∘ r =
        fun e : SignedSimplex.star v d => column ℚ d e.val := by
      funext e
      simp only [Function.comp_apply, hr]
    rwa [e] at h
  · rw [star_eq, card_image_of_injective _ inj, card_univ, rows_card]
  · refine star_collapses v _ fun e he => ?_
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    exact ⟨(mem_filter.mp hf).2, (mem_powersetCard.mp f.2).2⟩

theorem collapsible_pos {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : 0 < (collapsibleTrees n d).card :=
  card_pos.mpr ⟨_, cone_mem ⟨0, hn⟩⟩

end Rarity
