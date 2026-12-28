import Dense.Jac
import Dense.Law
import Interface

/-! Incidence facts for the signed boundary on the ridges avoiding a vertex. -/
noncomputable section
namespace Dense
open Finset HallCount SignedSimplex

variable {V : Type} [Fintype V] [LinearOrder V] (v : V) (d : ℕ)

/-- Real boundary entries, restricted to the ridges avoiding `v`. -/
def bd (e : Faces V (d+1)) (i : Rows v d) : ℝ := ((column ℚ d e (ridge v d i) : ℚ) : ℝ)

variable {v d}

lemma bd_ne (e : Faces V (d+1)) (i : Rows v d) : bd v d e i ≠ 0 ↔ i.val ⊆ e.val := by
  unfold bd
  rw [Ne, Rat.cast_eq_zero, ← Ne, support]
  rfl

lemma bd_out {e : Faces V (d+1)} {i : Rows v d} (h : ¬ i.val ⊆ e.val) : bd v d e i = 0 :=
  not_ne_iff.mp (mt (bd_ne e i).mp h)

lemma bd_sign {e : Faces V (d+1)} {i : Rows v d} (h : i.val ⊆ e.val) :
    bd v d e i = 1 ∨ bd v d e i = -1 := by
  have hi := (mem_powersetCard.mp i.property).2
  have he := (mem_powersetCard.mp e.property).2
  obtain ⟨x,xe,xi⟩ := exists_mem_notMem_of_card_lt_card
    (show i.val.card < e.val.card by omega)
  have hh := eq_of_subset_of_card_le (insert_subset xe h)
    (by rw [card_insert_of_notMem xi, hi, he])
  unfold bd
  rw [deletion ℚ d e (ridge v d i) x xi hh]
  rcases neg_one_pow_eq_or ℚ ((filter (· < x) (ridge v d i).val).card) with h | h
  · left; simp [signAt, h]
  · right; simp [signAt, h]

lemma bd_sq {e : Faces V (d+1)} {i : Rows v d} (h : i.val ⊆ e.val) :
    bd v d e i * bd v d e i = 1 := by rcases bd_sign h with h | h <;> simp [h]

/-- The other vertices which extend a ridge. -/
abbrev Ext (i : Rows v d) := {x : V // x ≠ v ∧ x ∉ i.val}

def up (i : Rows v d) (x : Ext i) : Faces V (d+1) :=
  ⟨insert x.val i.val, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem x.2.2, (mem_powersetCard.mp i.property).2]⟩⟩

def vert (i : Rows v d) (j : Fin d) : V :=
  i.val.orderEmbOfFin (mem_powersetCard.mp i.property).2 j

lemma vert_mem (i : Rows v d) (j : Fin d) : vert i j ∈ i.val := orderEmbOfFin_mem _ _ _

lemma vert_inj (i : Rows v d) : Function.Injective (vert i) := fun _ _ h =>
  (i.val.orderEmbOfFin (mem_powersetCard.mp i.property).2).injective h

lemma vert_surj (i : Rows v d) {y : V} (hy : y ∈ i.val) : ∃ j, vert i j = y := by
  have := range_orderEmbOfFin i.val (mem_powersetCard.mp i.property).2
  have h : y ∈ Set.range (i.val.orderEmbOfFin (mem_powersetCard.mp i.property).2) := by
    rw [this]; exact hy
  exact h

/-- The other ridges, avoiding `v`, of the facet `i ∪ x`. -/
def side (i : Rows v d) (x : Ext i) (j : Fin d) : Rows v d :=
  ⟨insert x.val (i.val.erase (vert i j)), mem_powersetCard.mpr ⟨by
    refine insert_subset (mem_erase.mpr ⟨x.2.1, mem_univ _⟩) ((erase_subset _ _).trans ?_)
    exact (mem_powersetCard.mp i.property).1, by
    have hi := (mem_powersetCard.mp i.property).2
    rw [card_insert_of_notMem (fun h => x.2.2 (mem_of_mem_erase h)),
      card_erase_of_mem (vert_mem i j), hi]
    have := j.pos
    omega⟩⟩

lemma side_vert (i : Rows v d) (x : Ext i) (j : Fin d) : vert i j ∉ (side i x j).val := by
  intro h
  rcases mem_insert.mp h with h | h
  · exact x.2.2 (h ▸ vert_mem i j)
  · exact (mem_erase.mp h).1 rfl

lemma side_inj (i : Rows v d) (x : Ext i) : Function.Injective (side i x) := by
  intro j k h
  by_contra hne
  have h1 := side_vert i x j
  rw [h] at h1
  exact h1 (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hne (vert_inj i h), vert_mem i j⟩))

lemma side_ne (i : Rows v d) (x : Ext i) (j : Fin d) : side i x j ≠ i := by
  intro h
  have h1 : x.val ∈ (side i x j).val := mem_insert_self x.val _
  rw [h] at h1
  exact x.2.2 h1

lemma side_disj (i : Rows v d) (x y : Ext i) (h : x ≠ y) (j k : Fin d) :
    side i x j ≠ side i y k := by
  intro he
  have : x.val ∈ (side i y k).val := he ▸ mem_insert_self x.val _
  rcases mem_insert.mp this with h' | h'
  · exact h (Subtype.ext h')
  · exact x.2.2 (mem_of_mem_erase h')

lemma up_sub (i : Rows v d) (x : Ext i) (k : Rows v d) :
    k.val ⊆ (up i x).val ↔ k = i ∨ ∃ j, side i x j = k := by
  have hi := (mem_powersetCard.mp i.property).2
  have hk := (mem_powersetCard.mp k.property).2
  constructor
  · intro h
    by_cases hx : x.val ∈ k.val
    · right
      have hs : k.val.erase x.val ⊆ i.val := by
        intro y hy
        obtain ⟨h1, h2⟩ := mem_erase.mp hy
        rcases mem_insert.mp (h h2) with h3 | h3
        · exact (h1 h3).elim
        · exact h3
      have hc : (k.val.erase x.val).card < i.val.card := by
        rw [card_erase_of_mem hx, hi, hk]
        have : 0 < k.val.card := card_pos.mpr ⟨_, hx⟩
        omega
      obtain ⟨y, y1, y2⟩ := exists_mem_notMem_of_card_lt_card hc
      obtain ⟨j, rfl⟩ := vert_surj i y1
      refine ⟨j, Subtype.ext ?_⟩
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        by_cases hzx : z = x.val
        · exact hzx ▸ mem_insert_self _ _
        · have := mem_erase.mpr ⟨hzx, hz⟩
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => y2 (h ▸ this), hs this⟩)
      · rw [hk, (mem_powersetCard.mp (side i x j).property).2]
    · left
      apply Subtype.ext
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp (h hz) with h3 | h3
        · exact (hx (h3 ▸ hz)).elim
        · exact h3
      · rw [hi, hk]
  · rintro (rfl | ⟨j, rfl⟩)
    · exact subset_insert _ _
    · exact insert_subset_insert _ (erase_subset _ _)

lemma up_inj (i : Rows v d) : Function.Injective (up i) := by
  intro x y h
  have h1 : x.val ∈ (up i y).val := h ▸ mem_insert_self x.val i.val
  rcases mem_insert.mp h1 with h2 | h2
  · exact Subtype.ext h2
  · exact (x.2.2 h2).elim

/-- Sum over the facets containing a ridge. -/
lemma sum_facets (i : Rows v d) (F : Faces V (d+1) → ℝ) (hF : ∀ e, ¬ i.val ⊆ e.val → F e = 0) :
    ∑ e, F e = F (starFacet v d i) + ∑ x : Ext i, F (up i x) := by
  have hn : starFacet v d i ∉ univ.image (up i) := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_image.mp h
    have : v ∈ (up i x).val := hx ▸ mem_insert_self v i.val
    rcases mem_insert.mp this with h | h
    · exact x.2.1 h.symm
    · exact avoids v d i h
  rw [← sum_image (g := up i) (f := F) (fun x _ y _ h => up_inj i h), ← sum_insert hn]
  symm
  apply sum_subset (subset_univ _)
  intro e _ he
  apply hF
  intro hs
  apply he
  have hi := (mem_powersetCard.mp i.property).2
  have hc := (mem_powersetCard.mp e.property).2
  obtain ⟨x,xe,xi⟩ := exists_mem_notMem_of_card_lt_card
    (show i.val.card < e.val.card by omega)
  have hh := eq_of_subset_of_card_le (insert_subset xe hs)
    (by rw [card_insert_of_notMem xi, hi, hc])
  by_cases hv : x = v
  · subst hv
    exact mem_insert.mpr (Or.inl (Subtype.ext hh.symm))
  · exact mem_insert_of_mem (mem_image.mpr ⟨⟨x, hv, xi⟩, mem_univ _, Subtype.ext hh⟩)

lemma ext_card (i : Rows v d) (hd : d < Fintype.card V) :
    (Fintype.card (Ext i) : ℝ) + 1 = (Fintype.card V - d : ℕ) := by
  have hi := (mem_powersetCard.mp i.property).2
  have : Fintype.card (Ext i) = Fintype.card V - (d + 1) := by
    rw [Fintype.card_subtype]
    have : (univ.filter fun x => x ≠ v ∧ x ∉ i.val) = univ \ insert v i.val := by
      ext x; simp
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ,
      card_insert_of_notMem (avoids v d i), hi]
  rw [this]
  have : Fintype.card V - d = Fintype.card V - (d+1) + 1 := by omega
  rw [this]; push_cast; ring

/-- Boundary forms on the facets containing `i`. -/
lemma form_star (i : Rows v d) (t : Rows v d → ℂ) :
    form (bd v d (starFacet v d i)) t = (bd v d (starFacet v d i) i : ℂ) * t i := by
  unfold form
  rw [sum_eq_single i]
  · intro j _ hj
    rw [bd_out (fun h => hj ((star_diag v d i j).mp h))]; simp
  · simp

lemma form_up (i : Rows v d) (x : Ext i) (t : Rows v d → ℂ) :
    form (bd v d (up i x)) t = (bd v d (up i x) i : ℂ) *
      (t i + sgnSum (side i x) (fun j => bd v d (up i x) i * bd v d (up i x) (side i x j)) t) := by
  have hq : (bd v d (up i x) i : ℂ) * (bd v d (up i x) i : ℂ) = 1 := by
    exact_mod_cast bd_sq ((up_sub i x i).mpr (Or.inl rfl))
  have h1 : form (bd v d (up i x)) t = (bd v d (up i x) i : ℂ) * t i +
      ∑ j, (bd v d (up i x) (side i x j) : ℂ) * t (side i x j) := by
    unfold form
    have hn : i ∉ univ.image (side i x) := by
      intro h; obtain ⟨j, _, hj⟩ := mem_image.mp h; exact side_ne i x j hj
    rw [← sum_image (g := side i x) (f := fun k => (bd v d (up i x) k : ℂ) * t k)
      (fun j _ k _ h => side_inj i x h),
      ← sum_insert (f := fun k => (bd v d (up i x) k : ℂ) * t k) hn]
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    rw [bd_out]
    · simp
    · intro h
      apply hk
      rcases (up_sub i x k).mp h with rfl | ⟨j, rfl⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  rw [h1, mul_add, sgnSum, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  push_cast
  linear_combination (-(bd v d (up i x) (side i x j) : ℂ) * t (side i x j)) * hq

/-- The number of ridges of a facet other than a given one is at most `d`. -/
lemma facet_ridges (e : Faces V (d+1)) (i : Rows v d) (hi : i.val ⊆ e.val) :
    ∑ j ∈ univ.erase i, |bd v d e j| ≤ d := by
  have h1 : ∀ j ∈ univ.erase i, |bd v d e j| = if j.val ⊆ e.val then 1 else 0 := by
    intro j _
    split_ifs with h
    · rcases bd_sign h with h | h <;> simp [h]
    · simp [bd_out h]
  rw [sum_congr rfl h1, sum_boole]
  have h2 : ((univ.erase i).filter fun j : Rows v d => j.val ⊆ e.val).card + 1 ≤ d + 1 := by
    have : ((univ.erase i).filter fun j : Rows v d => j.val ⊆ e.val).image Subtype.val ∪ {i.val} ⊆
        e.val.powersetCard d := by
      intro s hs
      rcases mem_union.mp hs with h | h
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        exact mem_powersetCard.mpr ⟨(mem_filter.mp hj).2, (mem_powersetCard.mp j.property).2⟩
      · rw [mem_singleton.mp h]
        exact mem_powersetCard.mpr ⟨hi, (mem_powersetCard.mp i.property).2⟩
    have hc := card_le_card this
    rw [card_union_of_disjoint, card_image_of_injective _ Subtype.val_injective, card_singleton,
      card_powersetCard, (mem_powersetCard.mp e.property).2] at hc
    · simpa using hc
    · rw [disjoint_singleton_right]
      intro h
      obtain ⟨j, hj, hji⟩ := mem_image.mp h
      exact (mem_erase.mp (mem_filter.mp hj).1).1 (Subtype.ext hji)
  exact_mod_cast (by omega : ((univ.erase i).filter fun j : Rows v d => j.val ⊆ e.val).card ≤ d)

/-- Two distinct ridges lie in at most one common facet. -/
lemma common (i j : Rows v d) (hij : j ≠ i) :
    ∑ e : Faces V (d+1), |bd v d e i| * |bd v d e j| ≤ 1 := by
  have h1 : ∀ e : Faces V (d+1), |bd v d e i| * |bd v d e j| =
      if i.val ⊆ e.val ∧ j.val ⊆ e.val then 1 else 0 := by
    intro e
    by_cases hi : i.val ⊆ e.val
    · by_cases hj : j.val ⊆ e.val
      · rcases bd_sign hi with h | h <;> rcases bd_sign hj with h' | h' <;> simp [h, h', hi, hj]
      · simp [bd_out hj, hj]
    · simp [bd_out hi, hi]
  rw [sum_congr rfl fun e _ => h1 e, sum_boole]
  have : (univ.filter fun e : Faces V (d+1) => i.val ⊆ e.val ∧ j.val ⊆ e.val).card ≤ 1 := by
    rw [card_le_one]
    have key : ∀ e ∈ univ.filter (fun e : Faces V (d+1) => i.val ⊆ e.val ∧ j.val ⊆ e.val),
        i.val ∪ j.val = e.val := by
      intro e he
      obtain ⟨h1, h2⟩ := (mem_filter.mp he).2
      have ci := (mem_powersetCard.mp i.property).2
      have cj := (mem_powersetCard.mp j.property).2
      apply eq_of_subset_of_card_le (union_subset h1 h2)
      rw [(mem_powersetCard.mp e.property).2]
      have : i.val.card < (i.val ∪ j.val).card := by
        apply card_lt_card
        refine ⟨subset_union_left, fun h => hij (Subtype.ext ?_)⟩
        exact eq_of_subset_of_card_le (subset_union_right.trans h) (by rw [ci, cj])
      omega
    intro a ha b hb
    exact Subtype.ext ((key a ha).symm.trans (key b hb))
  exact_mod_cast this

/-- Independent restricted columns of full size give a hypertree. -/
lemma tree_of (S : Finset (Faces V (d+1))) (hS : S.card = Fintype.card (Rows v d))
    (h : LinearIndependent ℝ fun e : S => bd v d e) : S ∈ trees ℚ V d := by
  classical
  rw [trees, mem_filter]
  refine ⟨mem_univ _, (tree_iff ℚ v d S).mpr ⟨?_, hS.trans (rows_card v d)⟩⟩
  have h1 : LinearIndependent ℚ fun e : S => bd v d e := h.restrict_scalars' ℚ
  let c : (Rows v d → ℚ) →ₗ[ℚ] (Rows v d → ℝ) :=
    LinearMap.pi fun i => (Algebra.linearMap ℚ ℝ).comp (LinearMap.proj i)
  let r : (Faces V d → ℚ) →ₗ[ℚ] (Rows v d → ℚ) := LinearMap.pi fun i => LinearMap.proj (ridge v d i)
  have h2 : (fun e : S => bd v d e) = (c.comp r) ∘ fun e : S => column ℚ d e.val := by
    funext e i; simp [c, r, bd]
  rw [h2] at h1
  exact h1.of_comp _

end Dense
