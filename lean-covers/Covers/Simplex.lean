/- SPDX-License-Identifier: Apache-2.0 -/
import Statement
import Boundary
import Covers.Cover
import Covers.Match

/-! The simplicial host, and rational hypertrees as bases of the boundary matrix. -/
noncomputable section
namespace Covers
open Finset HallCount Kalai
open scoped Classical

variable {n d : ℕ}

lemma face_card {k : ℕ} (t : Face n k) : t.1.card = k := (mem_powersetCard.mp t.2).2

/-- Rows are ridges, columns are facets. -/
def simplex (n d : ℕ) : Host (Face n d) (Face n (d+1)) (d+1) (n-d) where
  rows e := univ.filter fun r => r.1 ⊆ e.1
  size e := by
    have h : ((univ.filter fun r : Face n d => r.1 ⊆ e.1).map ⟨Subtype.val, Subtype.val_injective⟩) =
        powersetCard d e.1 := by
      ext t
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_powersetCard]
      constructor
      · rintro ⟨r, h, rfl⟩; exact ⟨h, face_card r⟩
      · rintro ⟨h, hc⟩; exact ⟨⟨t, mem_powersetCard.mpr ⟨subset_univ _, hc⟩⟩, h, rfl⟩
    rw [← card_map, h, card_powersetCard, face_card, Nat.choose_succ_self_right]
  degree r := by
    have h : ((univ.filter fun e : Face n (d+1) => r ∈ univ.filter fun r : Face n d => r.1 ⊆ e.1).map
        ⟨Subtype.val, Subtype.val_injective⟩) = r.1ᶜ.image fun x => insert x r.1 := by
      ext t
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_image, mem_compl]
      constructor
      · rintro ⟨e, h, rfl⟩
        obtain ⟨x, xe, xr⟩ := exists_mem_notMem_of_card_lt_card
          (show r.1.card < e.1.card by rw [face_card, face_card]; omega)
        exact ⟨x, xr, eq_of_subset_of_card_le (insert_subset xe h)
          (by rw [card_insert_of_notMem xr, face_card, face_card])⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨insert x r.1, mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_insert_of_notMem hx, face_card]⟩⟩, subset_insert _ _, rfl⟩
    have h' := congrArg card h
    rw [card_map] at h'
    refine Eq.trans (by congr!) (h'.trans ?_)
    rw [card_image_of_injOn, card_compl, Fintype.card_fin, face_card]
    intro x hx y hy hxy
    have hx' : x ∉ r.1 := by simpa using hx
    have h1 : x ∈ insert y r.1 := by
      have : insert x r.1 = insert y r.1 := hxy
      rw [← this]; exact mem_insert_self _ _
    exact (mem_insert.mp h1).resolve_right hx'
  linear e f hne := by
    refine card_le_one.mpr fun i hi j hj => ?_
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hi hj
    have hlt : (e.1 ∩ f.1).card ≤ d := by
      by_contra h
      have h1 : e.1 ∩ f.1 = e.1 := eq_of_subset_of_card_le inter_subset_left (by rw [face_card]; omega)
      have h2 : e.1 ∩ f.1 = f.1 := eq_of_subset_of_card_le inter_subset_right (by rw [face_card]; omega)
      exact hne (Subtype.ext (h1.symm.trans h2))
    have key : ∀ i : Face n d, i.1 ⊆ e.1 → i.1 ⊆ f.1 → i.1 = e.1 ∩ f.1 := fun i h1 h2 =>
      eq_of_subset_of_card_le (subset_inter h1 h2) (by rw [face_card]; exact hlt)
    exact Subtype.ext ((key i hi.1 hi.2).trans (key j hj.1 hj.2).symm)

lemma mem_rows {r : Face n d} {e : Face n (d+1)} : r ∈ (simplex n d).rows e ↔ r.1 ⊆ e.1 := by
  simp [simplex]

lemma card_face (n k : ℕ) : Fintype.card (Face n k) = n.choose k := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

lemma covers_iff (S : Finset (Face n (d+1))) : Kalai.Covers S ↔ Cov (simplex n d) ∅ S := by
  unfold Kalai.Covers Cov
  simp only [notMem_empty, not_false_eq_true, true_implies, mem_rows]

lemma matched_iff (S : Finset (Face n (d+1))) : Kalai.Matched S ↔ Covers.Matched (simplex n d) S := by
  unfold Kalai.Matched Covers.Matched
  simp only [mem_rows]

/-! ### Homology in coordinates -/

lemma boundary_eq (c : Finset (Fin n) → ℚ) : Kalai.boundary c = SignedSimplex.boundary ℚ c := by
  funext t
  rw [SignedSimplex.boundary, LinearMap.sum_apply, Finset.sum_apply]
  rfl

/-- Restriction to degrees with a given property commutes with the boundary. -/
lemma boundary_trunc (z : Finset (Fin n) → ℚ) (hz : Kalai.boundary z = 0) (P : ℕ → Prop) [DecidablePred P] :
    Kalai.boundary (fun t => if P t.card then z t else 0) = 0 := by
  funext t
  have h := congrFun hz t
  unfold Kalai.boundary at h ⊢
  by_cases hP : P (t.card + 1)
  · refine (sum_congr rfl fun x _ => ?_).trans h
    split
    · rfl
    · next hx => beta_reduce; rw [card_insert_of_notMem hx, ite_eq_left hP]
  · refine sum_eq_zero fun x _ => ?_
    split
    · rfl
    · next hx => beta_reduce; rw [card_insert_of_notMem hx, ite_eq_right hP, mul_zero]

/-- A chain on the facets. -/
def topChain (g : Face n (d+1) → ℚ) : Finset (Fin n) → ℚ := ∑ e, g e • SignedSimplex.atom ℚ e.1

lemma topChain_apply (g : Face n (d+1) → ℚ) (t : Finset (Fin n)) :
    topChain g t = if h : t ∈ powersetCard (d+1) univ then g ⟨t, h⟩ else 0 := by
  unfold topChain
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, SignedSimplex.atom, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split
  · next h =>
    rw [sum_eq_single ⟨t, h⟩]
    · simp
    · intro e _ he
      rw [ite_eq_right]
      rintro rfl; exact he rfl
    · intro h'; exact absurd (mem_univ _) h'
  · next h =>
    refine sum_eq_zero fun e _ => ?_
    rw [ite_eq_right]
    rintro rfl; exact h e.2

lemma boundary_top (g : Face n (d+1) → ℚ) (r : Face n d) :
    Kalai.boundary (topChain g) r.1 = ∑ e, g e * SignedSimplex.column ℚ d e r := by
  rw [boundary_eq, topChain, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [map_smul]; rfl

lemma boundary_top_off (g : Face n (d+1) → ℚ) (t : Finset (Fin n)) (ht : t.card ≠ d) :
    Kalai.boundary (topChain g) t = 0 := by
  unfold Kalai.boundary
  refine sum_eq_zero fun x _ => ?_
  split
  · rfl
  · next hx =>
    rw [topChain_apply, dite_eq_right, mul_zero]
    intro h
    have := (mem_powersetCard.mp h).2
    rw [card_insert_of_notMem hx] at this
    omega

lemma sum_col (S : Finset (Face n (d+1))) (g : Face n (d+1) → ℚ) (hg : ∀ e ∉ S, g e = 0) (r : Face n d) :
    ∑ e, g e * SignedSimplex.column ℚ d e r = (∑ e : S, g e.1 • SignedSimplex.column ℚ d e.1) r := by
  rw [Finset.sum_apply, ← sum_subset (subset_univ S) (fun e _ he => by rw [hg e he, zero_mul]), ← sum_coe_sort S]
  rfl

theorem tree_of_hypertree {S : Finset (Face n (d+1))} (h : Kalai.Hypertree S) : SignedSimplex.IsTree ℚ d S := by
  constructor
  · refine Fintype.linearIndependent_iff.mpr fun g hg e => ?_
    set g' : Face n (d+1) → ℚ := fun e => if h : e ∈ S then g ⟨e, h⟩ else 0 with hg'
    have g0 : ∀ e ∉ S, g' e = 0 := fun e he => by simp [hg', he]
    have gS : ∀ e : S, g' e.1 = g e := fun e => by simp [hg']
    have cyc : Kalai.boundary (topChain g') = 0 := by
      funext t
      by_cases ht : t.card = d
      · have := boundary_top g' (⟨t, mem_powersetCard.mpr ⟨subset_univ _, ht⟩⟩ : Face n d)
        rw [sum_col S g' g0] at this
        simp only [gS] at this
        rw [hg] at this
        exact this
      · exact boundary_top_off g' t ht
    obtain ⟨c, c0, hc⟩ := h (topChain g') (fun t ht => by
      rw [topChain_apply]
      split
      · next h' => exact g0 _ fun hS => ht (Or.inr ⟨_, hS, rfl⟩)
      · rfl) cyc
    have h1 := congrFun hc e.1.1
    rw [topChain_apply, dite_eq_left e.1.2] at h1
    have h2 : Kalai.boundary c e.1.1 = 0 := by
      unfold Kalai.boundary
      refine sum_eq_zero fun x _ => ?_
      split
      · rfl
      · next hx =>
        rw [c0, mul_zero]
        rintro (h3 | ⟨f, -, h3⟩)
        · rw [card_insert_of_notMem hx, face_card] at h3; omega
        · have := congrArg card h3
          rw [card_insert_of_notMem hx, face_card, face_card] at this; omega
    rw [← gS e]
    exact h1.symm.trans h2
  · refine le_antisymm ?_ fun z hz => ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, rfl⟩; exact SignedSimplex.column_cycle ℚ d _
    · have cyc := (SignedSimplex.cycle_iff ℚ d z).mp hz
      rw [← boundary_eq] at cyc
      obtain ⟨c, c0, hc⟩ := h (SignedSimplex.homogeneous ℚ d z) (fun t ht => by
        rw [SignedSimplex.homogeneous, dite_eq_right]
        intro h'
        exact ht (Or.inl (mem_powersetCard.mp h').2.le)) cyc
      have h1 : z = ∑ e : S, c e.1.1 • SignedSimplex.column ℚ d e.1 := by
        funext r
        have h2 := congrFun hc r.1
        rw [SignedSimplex.homogeneous, dite_eq_left r.2] at h2
        have g0 : ∀ e ∉ S, (fun e : Face n (d+1) => c e.1) e = 0 := fun e he => c0 e.1 (by
          rintro (h3 | ⟨f, hf, h3⟩)
          · rw [face_card] at h3; omega
          · exact he (Subtype.ext h3 ▸ hf))
        rw [← sum_col S _ g0 r, ← boundary_top, ← show z ⟨r.1, r.2⟩ = z r from rfl, ← h2]
        unfold Kalai.boundary
        refine sum_congr rfl fun x _ => ?_
        split
        · rfl
        · next hx =>
          rw [topChain_apply, dite_eq_left (mem_powersetCard.mpr ⟨subset_univ _, by
            rw [card_insert_of_notMem hx, face_card]⟩)]
      rw [h1]
      exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

theorem hypertree_of_tree (hn : 0 < n) {S : Finset (Face n (d+1))} (h : SignedSimplex.IsTree ℚ d S) :
    Kalai.Hypertree S := by
  obtain ⟨ind, span⟩ := h
  intro z z0 hz
  let v : Fin n := ⟨0, hn⟩
  -- the top part vanishes
  have top : ∀ e : Face n (d+1), z e.1 = 0 := by
    have g0 : ∀ e ∉ S, (fun e : Face n (d+1) => z e.1) e = 0 := fun e he => z0 e.1 (by
      rintro (h3 | ⟨f, hf, h3⟩)
      · rw [face_card] at h3; omega
      · exact he (Subtype.ext h3 ▸ hf))
    have h1 : ∑ e : S, z e.1.1 • SignedSimplex.column ℚ d e.1 = 0 := by
      funext r
      rw [← sum_col S _ g0 r, ← boundary_top]
      have h2 : Kalai.boundary z r.1 = 0 := congrFun hz r.1
      refine Eq.trans ?_ h2
      unfold Kalai.boundary
      refine sum_congr rfl fun x _ => ?_
      split
      · rfl
      · next hx =>
        rw [topChain_apply, dite_eq_left (mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_insert_of_notMem hx, face_card]⟩)]
    intro e
    by_cases he : e ∈ S
    · exact Fintype.linearIndependent_iff.mp ind (fun e => z e.1.1) h1 ⟨e, he⟩
    · exact g0 e he
  have big : ∀ t : Finset (Fin n), d < t.card → z t = 0 := by
    intro t ht
    by_cases h1 : t.card = d + 1
    · exact top ⟨t, mem_powersetCard.mpr ⟨subset_univ _, h1⟩⟩
    · refine z0 t ?_
      rintro (h3 | ⟨f, -, h3⟩)
      · omega
      · exact h1 (h3 ▸ face_card f)
  -- the part in degree d is a combination of the columns
  have mid : (fun r : Face n d => z r.1) ∈ SignedSimplex.cycles ℚ (V := Fin n) d := by
    refine (SignedSimplex.cycle_iff ℚ d _).mpr ?_
    rw [← boundary_eq, ← boundary_trunc z hz (· = d)]
    congr 1
    funext t
    unfold SignedSimplex.homogeneous
    by_cases ht : t.card = d
    · rw [dite_eq_left (mem_powersetCard.mpr ⟨subset_univ _, ht⟩), ite_eq_left ht]
    · rw [dite_eq_right (fun h => ht (mem_powersetCard.mp h).2), ite_eq_right ht]
  rw [← span] at mid
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mid
  set g' : Face n (d+1) → ℚ := fun e => if h : e ∈ S then g ⟨e, h⟩ else 0 with hg'
  have g0 : ∀ e ∉ S, g' e = 0 := fun e he => by simp [hg', he]
  have gS : ∀ e : S, g' e.1 = g e := fun e => by simp [hg']
  set low : Finset (Fin n) → ℚ := fun t => if t.card < d then z t else 0 with hlow
  have lowc : Kalai.boundary low = 0 := boundary_trunc z hz (· < d)
  refine ⟨SignedSimplex.cone ℚ v low + topChain g', fun t ht => ?_, ?_⟩
  · have ht' : ¬ t.card ≤ d ∧ ∀ e ∈ S, t ≠ e.1 := by
      constructor
      · exact fun h => ht (Or.inl h)
      · exact fun e he h => ht (Or.inr ⟨e, he, h⟩)
    rw [Pi.add_apply, SignedSimplex.cone_apply, topChain_apply]
    have a1 : (if v ∈ t then SignedSimplex.signAt ℚ (t.erase v) v * low (t.erase v) else 0) = 0 := by
      split
      · next hv =>
        rw [hlow]; simp only
        rw [ite_eq_right, mul_zero]
        rw [card_erase_of_mem hv]; omega
      · rfl
    rw [a1, zero_add]
    split
    · next h' => exact g0 _ fun hS => ht'.2 _ hS rfl
    · rfl
  · have a1 : Kalai.boundary (SignedSimplex.cone ℚ v low) = low := by
      have := SignedSimplex.contraction ℚ v low
      rwa [← boundary_eq low, lowc, map_zero, add_zero, ← boundary_eq] at this
    have a2 : Kalai.boundary (SignedSimplex.cone ℚ v low + topChain g') =
        Kalai.boundary (SignedSimplex.cone ℚ v low) + Kalai.boundary (topChain g') := by
      rw [boundary_eq, boundary_eq, boundary_eq, map_add]
    rw [a2, a1]
    funext t
    rw [Pi.add_apply]
    rcases lt_trichotomy t.card d with h1 | h1 | h1
    · rw [boundary_top_off g' t h1.ne, add_zero, hlow]; simp [h1]
    · have := boundary_top g' (⟨t, mem_powersetCard.mpr ⟨subset_univ _, h1⟩⟩ : Face n d)
      rw [sum_col S g' g0] at this
      simp only [gS] at this
      rw [hg] at this
      rw [this, hlow]; simp [h1]
    · rw [boundary_top_off g' t h1.ne', add_zero, hlow, big t h1]; simp [h1.not_gt]

/-- Hypertrees in the sense of the statement are those counted in lean-rarity. -/
theorem hypertree_iff (hn : 0 < n) (S : Finset (Face n (d+1))) :
    Kalai.Hypertree S ↔ SignedSimplex.IsTree ℚ d S := ⟨tree_of_hypertree, hypertree_of_tree hn⟩

/-- A hypertree covers all ridges. -/
theorem tree_covers (hd : d < n) {S : Finset (Face n (d+1))} (h : SignedSimplex.IsTree ℚ d S) :
    Kalai.Covers S := by
  intro r
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ : ∃ x, x ∉ r.1 := by
    by_contra h'
    push Not at h'
    have : r.1 = univ := eq_univ_of_forall h'
    have h2 := face_card r
    rw [this, card_univ, Fintype.card_fin] at h2
    omega
  let e : Face n (d+1) := ⟨insert x r.1, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem hx, face_card]⟩⟩
  have h1 : SignedSimplex.column ℚ d e r ≠ 0 := (SignedSimplex.support ℚ d e r).mpr (subset_insert _ _)
  have h2 : SignedSimplex.column ℚ d e ∈ SignedSimplex.cycles ℚ (V := Fin n) d := SignedSimplex.column_cycle ℚ d e
  rw [← h.2] at h2
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h2
  refine h1 ?_
  rw [← hg, Finset.sum_apply]
  refine sum_eq_zero fun f _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  have : SignedSimplex.column ℚ d f.1 r = 0 := by
    by_contra h3
    exact hcon f.1 f.2 ((SignedSimplex.support ℚ d f.1 r).mp h3)
  rw [this, mul_zero]

/-- The facets of a hypertree can be matched to distinct ridges. -/
theorem tree_matched (hn : 0 < n) {S : Finset (Face n (d+1))} (h : SignedSimplex.IsTree ℚ d S) :
    Kalai.Matched S := by
  let v : Fin n := ⟨0, hn⟩
  have hc := ((SignedSimplex.tree_iff ℚ v d S).mp h).2
  obtain ⟨f, hf, ha⟩ := match_of_star v d (SignedSimplex.column ℚ d) (SignedSimplex.support ℚ d) S hc
    fun i => by rw [h.2]; exact SignedSimplex.column_cycle ℚ d _
  have g : ∀ e : S, ∃ i, f i = e.1 := fun e => by
    have : e.1 ∈ univ.image f := by rw [hf]; exact e.2
    obtain ⟨i, -, hi⟩ := mem_image.mp this
    exact ⟨i, hi⟩
  choose g hg using g
  refine ⟨fun e => ridge v d (g e), fun e e' he => ?_, fun e => ?_⟩
  · have he' : ridge v d (g e) = ridge v d (g e') := he
    have : g e = g e' := Subtype.ext (congrArg Subtype.val he' : _)
    exact Subtype.ext (by rw [← hg e, ← hg e', this])
  · have := ha (g e)
    rw [hg e] at this
    exact this

end Covers
