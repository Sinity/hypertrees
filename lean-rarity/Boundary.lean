/- SPDX-License-Identifier: Apache-2.0 -/
import Hall
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The signed boundary of the complete simplicial complex over any field.
Augmented chains are functions on all finite subsets. -/
noncomputable section
namespace SignedSimplex
open Finset HallCount
variable {V : Type} [LinearOrder V] (K : Type) [Field K]

/-- Position of x in the increasing enumeration of insert x t, starting at zero. -/
def signAt (t : Finset V) (x : V) : K := (-1 : K) ^ (t.filter (· < x)).card

theorem square (t : Finset V) (x : V) : signAt K t x * signAt K t x = 1 := by
  unfold signAt
  rw [← mul_pow]
  simp

theorem sign_insert (t : Finset V) (x y : V) (hx : x ∉ t) :
    signAt K (insert x t) y = if x < y then -signAt K t y else signAt K t y := by
  unfold signAt
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hx]), pow_succ]
    simp
  · rfl

theorem signs (t : Finset V) {x y : V} (hx : x ∉ t) (hy : y ∉ t) (hne : x ≠ y) :
    signAt K t x * signAt K (insert x t) y +
    signAt K t y * signAt K (insert y t) x = 0 := by
  rw [sign_insert K t x y hx, sign_insert K t y x hy]
  rcases lt_or_gt_of_ne hne with h | h <;> simp [h, not_lt.mpr h.le, mul_comm]

abbrev Chains (V K : Type) := Finset V → K

def del (x : V) : Chains V K →ₗ[K] Chains V K where
  toFun c t := if x ∈ t then 0 else signAt K t x * c (insert x t)
  map_add' c b := by funext t; simp only [Pi.add_apply]; split <;> simp [mul_add]
  map_smul' a c := by funext t; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split <;> simp [mul_left_comm]

def cone (v : V) : Chains V K →ₗ[K] Chains V K where
  toFun c t := if v ∈ t then signAt K (t.erase v) v * c (t.erase v) else 0
  map_add' c b := by funext t; simp only [Pi.add_apply]; split <;> simp [mul_add]
  map_smul' a c := by funext t; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split <;> simp [mul_left_comm]

theorem del_apply (x : V) (c : Chains V K) (t : Finset V) :
    del K x c t = if x ∈ t then 0 else signAt K t x * c (insert x t) := rfl
theorem cone_apply (v : V) (c : Chains V K) (t : Finset V) :
    cone K v c t = if v ∈ t then signAt K (t.erase v) v * c (t.erase v) else 0 := rfl

variable [Fintype V]

def boundary : Chains V K →ₗ[K] Chains V K := ∑ x : V, del K x

theorem twice (c : Chains V K) : boundary K (boundary K c) = 0 := by
  simp only [boundary, LinearMap.sum_apply, map_sum]
  rw [sum_comm, ← Fintype.sum_prod_type' (fun x y : V => del K x (del K y c))]
  refine sum_involution (fun p _ => Prod.swap p) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl)
  · rintro ⟨x,y⟩ _
    funext t
    by_cases hx : x ∈ t
    · simp [del_apply, hx]
    by_cases hy : y ∈ t
    · simp [del_apply, hy]
    by_cases h : x = y
    · subst y; simp [del_apply]
    simp only [Prod.swap, Pi.add_apply, Pi.zero_apply, del_apply, mem_insert, hx, hy,
      h, Ne.symm h, or_self, ite_false]
    rw [insert_comm y x, ← mul_assoc, ← mul_assoc, ← add_mul, signs K t hx hy h, zero_mul]
  · rintro ⟨x,y⟩ _ hn he
    have h : y = x := congrArg Prod.fst he
    subst y
    apply hn
    funext t
    simp [del_apply]

theorem contraction (v : V) (c : Chains V K) :
    boundary K (cone K v c) + cone K v (boundary K c) = c := by
  simp only [boundary, LinearMap.sum_apply, map_sum, ← sum_add_distrib]
  rw [sum_eq_single v]
  · funext t
    by_cases h : v ∈ t
    · simp [del_apply, cone_apply, h, insert_erase h, ← mul_assoc, square]
    · simp [del_apply, cone_apply, h, erase_insert h, ← mul_assoc, square]
  · intro x _ h
    funext t
    by_cases hv : v ∈ t
    · let u := t.erase v
      have hu : v ∉ u := notMem_erase _ _
      have ht : t = insert v u := (insert_erase hv).symm
      rw [ht]
      by_cases hx : x ∈ u
      · simp [del_apply, cone_apply, hx, erase_insert hu]
      simp only [Pi.add_apply, Pi.zero_apply, del_apply, cone_apply, mem_insert, h, Ne.symm h,
        hx, hu, or_false, or_true, eq_self, ite_true, ite_false, erase_insert hu,
        erase_insert_of_ne h]
      rw [← mul_assoc, ← mul_assoc, ← add_mul, sign_insert K u v x hu, sign_insert K u x v hx]
      rcases lt_or_gt_of_ne h with hl | hl <;> simp [hl, not_lt.mpr hl.le, mul_comm]
    · simp [del_apply, cone_apply, hv, Ne.symm h]
  · simp

def restrictTo (d : ℕ) : Chains V K →ₗ[K] (Faces V d → K) where
  toFun c i := c i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atom (s : Finset V) : Chains V K := fun t => if t = s then 1 else 0

def column (d : ℕ) (e : Faces V (d+1)) : Faces V d → K :=
  restrictTo K d (boundary K (atom K e.val))

theorem deletion (d : ℕ) (e : Faces V (d+1)) (i : Faces V d)
    (x : V) (hx : x ∉ i.val) (he : insert x i.val = e.val) :
    column K d e i = signAt K i.val x := by
  change boundary K (atom K e.val) i.val = _
  rw [boundary, LinearMap.sum_apply, Finset.sum_apply, sum_eq_single x]
  · simp [del_apply, atom, hx, he]
  · intro y _ h
    have hne : insert y i.val ≠ e.val := by
      intro hy
      have hx' : x ∈ insert y i.val := hy.symm ▸ (he ▸ mem_insert_self x i.val : x ∈ e.val)
      exact (mem_insert.mp hx').elim h.symm hx
    simp [del_apply, atom, hne]
  · simp

theorem support (d : ℕ) (e : Faces V (d+1)) (i : Faces V d) :
    column K d e i ≠ 0 ↔ i.val ⊆ e.val := by
  constructor
  · contrapose
    intro h
    change boundary K (atom K e.val) i.val = 0
    rw [boundary, LinearMap.sum_apply, Finset.sum_apply]
    apply sum_eq_zero
    intro x _
    have hn : insert x i.val ≠ e.val := fun he => h (he ▸ subset_insert x i.val)
    simp [del_apply, atom, hn]
  · intro h
    have hi := (mem_powersetCard.mp i.property).2
    have he := (mem_powersetCard.mp e.property).2
    obtain ⟨x,xe,xi⟩ := exists_mem_notMem_of_card_lt_card
      (show i.val.card < e.val.card by omega)
    have hh := eq_of_subset_of_card_le (insert_subset xe h)
      (by rw [card_insert_of_notMem xi, hi, he])
    rw [deletion K d e i x xi hh]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-- Degree-d component of augmented cycles (faces of cardinality d). -/
def cycles (d : ℕ) : Submodule K (Faces V d → K) :=
  (LinearMap.ker (boundary K)).map (restrictTo K d)

theorem projection_injective (v : V) (d : ℕ) (z : Faces V d → K)
    (hz : z ∈ cycles K d) (h : ∀ i, z (ridge v d i) = 0) : z = 0 := by
  obtain ⟨c,hc,rfl⟩ := hz
  have hc' : boundary K c = 0 := hc
  have he := contraction K v c
  rw [hc', map_zero, add_zero] at he
  funext t
  change c t.val = 0
  rw [← congrFun he t.val, boundary, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_eq_zero
  intro x _
  rw [del_apply]
  split
  · rfl
  next hx =>
    rw [cone_apply]
    split
    next hv =>
      let u := (insert x t.val).erase v
      have hu : u ⊆ univ.erase v := by
        intro a ha
        exact mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_univ _⟩
      have hd : u.card = d := by
        unfold u
        rw [card_erase_of_mem hv, card_insert_of_notMem hx,
          (mem_powersetCard.mp t.property).2, Nat.add_sub_cancel]
      have hh : c u = 0 := h ⟨u,mem_powersetCard.mpr ⟨hu,hd⟩⟩
      rw [show c ((insert x t.val).erase v) = 0 from hh, mul_zero, mul_zero]
    · rw [mul_zero]

theorem column_cycle (d : ℕ) (e : Faces V (d+1)) : column K d e ∈ cycles K d :=
  ⟨boundary K (atom K e.val), LinearMap.mem_ker.mpr (twice K _), rfl⟩

theorem diagonal (v : V) (d : ℕ) (i j : Rows v d) :
    column K d (starFacet v d i) (ridge v d j) ≠ 0 ↔ j = i :=
  (support K d _ _).trans (star_diag v d i j)

theorem star_independent (v : V) (d : ℕ) :
    LinearIndependent K (fun i : Rows v d => column K d (starFacet v d i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  have he := congrFun hg (ridge v d j)
  rw [Finset.sum_apply, sum_eq_single j] at he
  · exact (mul_eq_zero.mp he).resolve_right ((diagonal K v d j j).mpr rfl)
  · intro i _ h
    have hh := not_ne_iff.mp (mt (diagonal K v d i j).mp h.symm)
    simp [hh]
  · simp

theorem star_cycles (v : V) (d : ℕ) :
    Submodule.span K (Set.range fun i : Rows v d => column K d (starFacet v d i)) =
      cycles K (V := V) d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact column_cycle K d _
  intro z hz
  let a := fun i : Rows v d => column K d (starFacet v d i)
  let g := fun i : Rows v d => z (ridge v d i) / a i (ridge v d i)
  let y := ∑ i, g i • a i
  have hy : y ∈ cycles K d := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (column_cycle K d _)
  have he : z - y = 0 := by
    apply projection_injective K v d _ (Submodule.sub_mem _ hz hy)
    intro j
    rw [Pi.sub_apply, sub_eq_zero]
    unfold y
    rw [Finset.sum_apply, sum_eq_single j]
    · exact (div_mul_cancel₀ _ ((diagonal K v d j j).mpr rfl)).symm
    · intro i _ h
      have hh : a i (ridge v d j) = 0 := not_ne_iff.mp (mt (diagonal K v d i j).mp h.symm)
      simp [hh]
    · simp
  rw [sub_eq_zero.mp he]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem star_span (v : V) (d : ℕ) :
    Submodule.span K (Set.range fun i : Rows v d => column K d (starFacet v d i)) =
      Submodule.span K (Set.range (column (V := V) K d)) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact Set.mem_range_self _
  rw [star_cycles]
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  exact column_cycle K d e

theorem rank (v : V) (d : ℕ) :
    Module.finrank K (Submodule.span K (Set.range (column (V := V) K d))) =
      (Fintype.card V - 1).choose d := by
  rw [← star_span K v d, finrank_span_eq_card (star_independent K v d), rows_card]

/-- All facets through v, indexed as a subset of the full ground set. -/
def star (v : V) (d : ℕ) := univ.filter fun e : Faces V (d+1) => v ∈ e.val

theorem star_mem (v : V) (d : ℕ) (i : Rows v d) : v ∈ (starFacet v d i).val :=
  mem_insert_self _ _

theorem star_image (v : V) (d : ℕ) :
    Submodule.span K (column K d '' (↑(star v d) : Set (Faces V (d+1)))) =
      Submodule.span K (Set.range (column (V := V) K d)) := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_subset_range _ _)
  rw [← star_span K v d]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨starFacet v d i,mem_filter.mpr ⟨mem_univ _,star_mem v d i⟩,rfl⟩

/-- Extend a degree-d vector by zero in every other degree. -/
def homogeneous (d : ℕ) (z : Faces V d → K) : Chains V K := fun t =>
  if h : t ∈ (univ : Finset V).powersetCard d then z ⟨t,h⟩ else 0

theorem cycle_iff (d : ℕ) (z : Faces V d → K) :
    z ∈ cycles K d ↔ boundary K (homogeneous K d z) = 0 := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    have hc' : boundary K c = 0 := hc
    funext t
    by_cases h : t.card + 1 = d
    · rw [← hc', boundary,
        LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
      apply sum_congr rfl
      intro x _
      rw [del_apply, del_apply]
      split
      · rfl
      next hx =>
        have hm : insert x t ∈ (univ : Finset V).powersetCard d :=
          mem_powersetCard.mpr ⟨subset_univ _,(card_insert_of_notMem hx).trans h⟩
        rw [homogeneous, dite_eq_left hm]
        rfl
    · rw [boundary, LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply]
      apply sum_eq_zero
      intro x _
      rw [del_apply]
      split
      · rfl
      next hx =>
        simp [homogeneous, mem_powersetCard, card_insert_of_notMem hx, h]
  · intro h
    refine ⟨homogeneous K d z,LinearMap.mem_ker.mpr h,?_⟩
    funext t
    change homogeneous K d z t.val = z t
    rw [homogeneous, dite_eq_left t.property]

/-- Independent columns spanning all ridge cycles, with no cardinality assumption. -/
def IsTree (d : ℕ) (S : Finset (Faces V (d+1))) : Prop :=
  LinearIndependent K (fun e : S => column K d e.val) ∧
  Submodule.span K (Set.range fun e : S => column K d e.val) = cycles K d

/-- Actual top boundary on the selected facets. -/
def topMap (d : ℕ) (S : Finset (Faces V (d+1))) : (S → K) →ₗ[K] (Faces V d → K) :=
  Fintype.linearCombination K (fun e : S => column K d e.val)

/-- The target contains every degree. Only the degree d-1 component can occur. -/
def down (d : ℕ) : (Faces V d → K) →ₗ[K] Chains V K :=
  (boundary K).comp ({
    toFun := homogeneous K d
    map_add' := by
      intro c b
      funext t
      simp only [homogeneous, Pi.add_apply]
      split <;> simp
    map_smul' := by
      intro a c
      funext t
      simp only [homogeneous, RingHom.id_apply, Pi.smul_apply]
      split <;> simp } : (Faces V d → K) →ₗ[K] Chains V K)

theorem exact_iff (d : ℕ) (S : Finset (Faces V (d+1))) :
    IsTree K d S ↔ LinearMap.ker (topMap K d S) = ⊥ ∧
      LinearMap.range (topMap K d S) = LinearMap.ker (down (V := V) K d) := by
  have he : LinearMap.ker (down (V := V) K d) = cycles K d := by
    ext z
    exact (cycle_iff K d z).symm
  rw [he, LinearMap.ker_eq_bot, topMap, Fintype.range_linearCombination,
    IsTree, linearIndependent_iff_injective_fintypeLinearCombination]

theorem tree_iff (v : V) (d : ℕ) (S : Finset (Faces V (d+1))) :
    IsTree K d S ↔ LinearIndependent K (fun e : S => column K d e.val) ∧
      S.card = (Fintype.card V - 1).choose d := by
  have hr : Module.finrank K (cycles (V := V) K d) = (Fintype.card V - 1).choose d := by
    rw [← star_cycles K v d, star_span K v d, rank K v d]
  constructor
  · rintro ⟨hi,hs⟩
    refine ⟨hi,?_⟩
    rw [← hr, ← hs, finrank_span_eq_card hi, Fintype.card_coe]
  · rintro ⟨hi,hc⟩
    refine ⟨hi,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact column_cycle K d _
    · rw [hr, finrank_span_eq_card hi, Fintype.card_coe, hc]

open scoped Classical in
def trees (V : Type) [Fintype V] [LinearOrder V] (d : ℕ) :
    Finset (Finset (Faces V (d+1))) := univ.filter (IsTree K d)

theorem finite_bound (v : V) (d : ℕ) (hd : d < Fintype.card V) {m : ℝ} (hm : 0 < m) :
    let n := Fintype.card V
    let s := (n - 1).choose d
    let M := n.choose (d + 1)
    let b := n - d
    let J := box (fun _ : Rows v d => b) (M - s)
    (trees K V d).card ≤ J.card ∧
      (J.card : ℝ) ≤ ((1 - Real.exp (-m)) / (1 - Real.exp (-m / b))) ^ s /
        Real.exp (-m / b) ^ (M - s) := by
  classical
  refine HallCount.spanning v d hd (column K d) (support K d) (trees K V d) ?_ ?_ hm
  · intro S h
    exact ((tree_iff K v d S).mp (mem_filter.mp h).2).2
  · intro S h i
    have ht : IsTree K d S := (mem_filter.mp h).2
    rw [ht.2]
    exact column_cycle K d _

end SignedSimplex

end
