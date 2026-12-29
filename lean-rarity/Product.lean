/- SPDX-License-Identifier: Apache-2.0 -/
import Activate
import Cone

/-! The inequality of Linial and Peled `C (n+1, d+1) ≥ C (n, d+1) * C (n, d)`: a collapsible
hypertree on `n` vertices together with the cone over a collapsible hypertree of one
dimension less. -/
noncomputable section
namespace Rarity.Low
open Finset
open scoped Classical

/-- Collapsible hypertrees as families of vertex sets. -/
def fam (n d : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((univ : Finset (Fin n)).powersetCard (d+1)).powerset.filter fun B =>
    B.card = slots n d ∧ Collapses d B

lemma fam_card {n d : ℕ} (hn : 1 ≤ n) : (fam n d).card = (collapsibleTrees n d).card := by
  have e : (fam n d).card = collapseCount n d := by
    unfold collapseCount Collapse.allSupports fam
    congr 1
    ext B
    simp only [mem_filter, Collapse.facets]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨collapses_peel, ?_⟩
    rintro ⟨S, h⟩; exact peel_collapses h
  rw [e]
  exact le_antisymm (le_collapsible hn) (collapsible_le hn)

variable {V W : Type} [DecidableEq V] [DecidableEq W]

lemma collapses_map (g : V ↪ W) {d : ℕ} {B : Finset (Finset V)} (h : Collapses d B) :
    Collapses d (B.map (mapEmbedding g).toEmbedding) := by
  induction h with
  | empty => exact .empty
  | @step B e r he hr hc free _ ih =>
    refine .step (e := e.map g) (r := r.map g) (mem_map.mpr ⟨e, he, rfl⟩) (map_subset_map.mpr hr)
      (by rw [card_map, hc]) ?_ ?_
    · intro f hf hrf
      obtain ⟨f', hf', rfl⟩ := mem_map.mp hf
      exact congrArg (Finset.map g) (free f' hf' (map_subset_map.mp hrf))
    · rw [map_erase] at ih; exact ih

lemma insert_inj {v : V} {e f : Finset V} (he : v ∉ e) (hf : v ∉ f) (h : insert v e = insert v f) :
    e = f := by rw [← erase_insert he, h, erase_insert hf]

/-- The coned facets collapse first. -/
lemma collapses_cone {v : V} {d : ℕ} {A B : Finset (Finset V)} (hA : ∀ e ∈ A, v ∉ e)
    (hB : ∀ e ∈ B, v ∉ e) (cA : Collapses (d+1) A) (cB : Collapses d B) :
    Collapses (d+1) (A ∪ B.image (insert v)) := by
  induction cB with
  | empty => simpa using cA
  | @step B e r he hr hc free _ ih =>
    have vr : v ∉ r := fun h => hB e he (hr h)
    have ve := hB e he
    refine .step (e := insert v e) (r := insert v r)
      (mem_union_right _ (mem_image_of_mem _ he)) (insert_subset_insert v hr)
      (by rw [card_insert_of_notMem vr, hc]) ?_ ?_
    · intro f hf hrf
      rcases mem_union.mp hf with h | h
      · exact absurd (hrf (mem_insert_self _ _)) (hA f h)
      · obtain ⟨g, hg, rfl⟩ := mem_image.mp h
        refine congrArg (insert v) (free g hg fun x hx => ?_)
        exact (mem_insert.mp (hrf (mem_insert_of_mem hx))).resolve_left fun h => vr (h ▸ hx)
    · have := ih fun f hf => hB f (mem_erase.mp hf).2
      convert this using 1
      ext f
      simp only [mem_erase, mem_union, mem_image]
      constructor
      · rintro ⟨ne, h | ⟨g, hg, rfl⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨g, ⟨fun h => ne (by rw [h]), hg⟩, rfl⟩
      · rintro (h | ⟨g, ⟨ne, hg⟩, rfl⟩)
        · exact ⟨fun h2 => hA f h (h2 ▸ mem_insert_self _ _), Or.inl h⟩
        · exact ⟨fun h => ne (insert_inj (hB g hg) ve h), Or.inr ⟨g, hg, rfl⟩⟩

/-- **The product inequality** of Linial and Peled. -/
theorem product {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (collapsibleTrees n (d+1)).card * (collapsibleTrees n d).card ≤
      (collapsibleTrees (n+1) (d+1)).card := by
  rw [← fam_card hn, ← fam_card hn, ← fam_card (by omega), ← card_product]
  let g : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
  let G : Finset (Fin n) ↪ Finset (Fin (n+1)) := (mapEmbedding g).toEmbedding
  let v : Fin (n+1) := Fin.last n
  have out : ∀ e : Finset (Fin n), v ∉ G e := by
    intro e h
    obtain ⟨x, -, hx⟩ := mem_map.mp h
    have hx : x.castSucc = Fin.last n := hx
    exact (Fin.castSucc_lt_last x).ne hx
  have outB : ∀ B : Finset (Finset (Fin n)), ∀ e ∈ B.map G, v ∉ e := by
    intro B e he
    obtain ⟨f, -, rfl⟩ := mem_map.mp he
    exact out f
  have cG : ∀ e, (G e).card = e.card := fun e => card_map _
  have inj : ∀ B : Finset (Finset (Fin n)), Set.InjOn (insert v) (B.map G : Set (Finset (Fin (n+1)))) :=
    fun B e he f hf h => insert_inj (outB B e he) (outB B f hf) h
  refine card_le_card_of_injOn (fun p => p.1.map G ∪ (p.2.map G).image (insert v)) ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
    obtain ⟨a1, a2, a3⟩ := mem_filter.mp h1
    obtain ⟨b1, b2, b3⟩ := mem_filter.mp h2
    have a1 := mem_powerset.mp a1
    have b1 := mem_powerset.mp b1
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr fun e he => ?_, ?_,
      collapses_cone (outB _) (outB _) (collapses_map g a3) (collapses_map g b3)⟩)
    · refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rcases mem_union.mp he with h | h
      · obtain ⟨f, hf, rfl⟩ := mem_map.mp h
        rw [cG]; exact (mem_powersetCard.mp (a1 hf)).2
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
        rw [card_insert_of_notMem (outB _ f hf)]
        obtain ⟨f', hf', rfl⟩ := mem_map.mp hf
        rw [cG, (mem_powersetCard.mp (b1 hf')).2]
    · rw [card_union_of_disjoint, card_image_of_injOn (inj _), card_map, card_map, a2, b2]
      · unfold slots
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ]; ring
      · rw [disjoint_left]
        intro e h1 h2
        obtain ⟨f, -, rfl⟩ := mem_image.mp h2
        exact outB _ _ h1 (mem_insert_self _ _)
  · have rec1 : ∀ A B : Finset (Finset (Fin n)),
        (A.map G ∪ (B.map G).image (insert v)).filter (fun e => v ∉ e) = A.map G := by
      intro A B; ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hv⟩
        · exact h
        · obtain ⟨f, -, rfl⟩ := mem_image.mp h
          exact absurd (mem_insert_self _ _) hv
      · exact fun h => ⟨Or.inl h, outB _ e h⟩
    have rec2 : ∀ A B : Finset (Finset (Fin n)),
        (A.map G ∪ (B.map G).image (insert v)).filter (fun e => v ∈ e) = (B.map G).image (insert v) := by
      intro A B; ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hv⟩
        · exact absurd hv (outB _ e h)
        · exact h
      · intro h
        refine ⟨Or.inr h, ?_⟩
        obtain ⟨f, -, rfl⟩ := mem_image.mp h
        exact mem_insert_self _ _
    rintro ⟨A, B⟩ - ⟨A', B'⟩ - h
    have h : A.map G ∪ (B.map G).image (insert v) = A'.map G ∪ (B'.map G).image (insert v) := h
    have h1 : A.map G = A'.map G := by rw [← rec1 A B, h, rec1]
    have h2 : (B.map G).image (insert v) = (B'.map G).image (insert v) := by rw [← rec2 A B, h, rec2]
    have sub : ∀ X Y : Finset (Finset (Fin n)),
        (X.map G).image (insert v) = (Y.map G).image (insert v) → X.map G ⊆ Y.map G := by
      intro X Y hh e he
      have : insert v e ∈ (Y.map G).image (insert v) := hh ▸ mem_image_of_mem _ he
      obtain ⟨f, hf, hfe⟩ := mem_image.mp this
      rwa [← insert_inj (outB _ f hf) (outB _ e he) hfe]
    exact Prod.ext (map_injective G h1)
      (map_injective G (Subset.antisymm (sub _ _ h2) (sub _ _ h2.symm)))

end Rarity.Low
