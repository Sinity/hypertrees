/- SPDX-License-Identifier: Apache-2.0 -/
import FiveCube
import Torsion
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Order.WellFounded

/-! Common-edge connectivity and the full boundary matrix of the five-cube configuration. -/
namespace FiveCube
open Finset
abbrev Row := Finset (Fin 5) × Fin 5

def Adj (i j : Fin 20) : Prop :=
  i ≠ j ∧ ∃ e : Row, coeff (square i) e ≠ 0 ∧ coeff (square j) e ≠ 0

/-- Propagate along a spanning tree, checking the shared edge at every step. -/
theorem propagate (P : Fin 20 → Prop) (root : P 0)
    (step : ∀ i j, P i → Adj i j → P j) : ∀ i, P i := by
  have h1 := step 0 1 root ⟨by decide, ({0, 1}, 3), by decide +kernel⟩
  have h2 := step 0 2 root ⟨by decide, ({0, 3}, 1), by decide +kernel⟩
  have h3 := step 0 3 root ⟨by decide, ({0}, 1), by decide +kernel⟩
  have h10 := step 0 10 root ⟨by decide, ({0}, 3), by decide +kernel⟩
  have h14 := step 1 14 h1 ⟨by decide, ({1}, 3), by decide +kernel⟩
  have h9 := step 2 9 h2 ⟨by decide, ({3}, 0), by decide +kernel⟩
  have h12 := step 2 12 h2 ⟨by decide, ({3}, 1), by decide +kernel⟩
  have h7 := step 3 7 h3 ⟨by decide, (∅, 1), by decide +kernel⟩
  have h19 := step 3 19 h3 ⟨by decide, (∅, 0), by decide +kernel⟩
  have h8 := step 10 8 h10 ⟨by decide, ({0, 2}, 3), by decide +kernel⟩
  have h17 := step 10 17 h10 ⟨by decide, ({0}, 2), by decide +kernel⟩
  have h4 := step 14 4 h14 ⟨by decide, ({1}, 4), by decide +kernel⟩
  have h13 := step 14 13 h14 ⟨by decide, ({1, 4}, 3), by decide +kernel⟩
  have h11 := step 9 11 h9 ⟨by decide, ({3}, 2), by decide +kernel⟩
  have h15 := step 12 15 h12 ⟨by decide, ({3}, 4), by decide +kernel⟩
  have h5 := step 7 5 h7 ⟨by decide, ({2}, 1), by decide +kernel⟩
  have h16 := step 19 16 h19 ⟨by decide, ({4}, 0), by decide +kernel⟩
  have h18 := step 8 18 h8 ⟨by decide, ({2}, 0), by decide +kernel⟩
  have h6 := step 4 6 h4 ⟨by decide, ({1, 4}, 2), by decide +kernel⟩
  intro i
  fin_cases i <;> assumption

theorem connected (i j : Fin 20) : Relation.ReflTransGen Adj i j := by
  have back : ∀ k, Relation.ReflTransGen Adj k 0 :=
    propagate _ .refl fun _ _ h ⟨hne, e, hi, hj⟩ => h.head ⟨hne.symm, e, hj, hi⟩
  exact propagate (Relation.ReflTransGen Adj i) (back i) (fun _ _ h a => h.tail a) j

theorem full_independent :
    LinearIndependent ℚ (fun k (e : Row) => (coeff (square k) e : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  apply Fintype.linearIndependent_iff.mp independent g
  funext p
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hg (edge p)

/-- The four conclusions of the configuration lemma, on the explicit square list. -/
theorem configuration :
    ((∀ e, (univ.filter fun k => coeff (square k) e ≠ 0).card = 0 ∨
      (univ.filter fun k => coeff (square k) e ≠ 0).card = 2) ∧
    (univ.filter fun e => ∃ k, coeff (square k) e ≠ 0).card = 40) ∧
    (∀ i j, Relation.ReflTransGen Adj i j) ∧
    LinearIndependent ℚ (fun k (e : Row) => (coeff (square k) e : ℚ)) ∧
    (∀ e, ((∑ k, coeff (square k) e : ℤ) : ZMod 2) = 0) :=
  ⟨incidence, connected, full_independent, even⟩

theorem valid : ∀ k, (square k).2.1 < (square k).2.2 ∧
    (square k).2.1 ∉ (square k).1 ∧ (square k).2.2 ∉ (square k).1 ∧
    coeff (square k) ((square k).1, (square k).2.1) ≠ 0 := by decide +kernel

theorem no_loop (i : Fin 20) : ¬ Adj i i := fun h => h.1 rfl
end FiveCube

/-! Planting disjoint copies of the five-cube pattern in an integer boundary matrix. -/
noncomputable section
namespace FiveCube
open Finset Planting LabelledColumns
open scoped Classical
variable {E I C : Type} (A : E → I → ℤ)

/-- A column copy with the original boundary coefficients on embedded rows,
and zero elsewhere. Rows include unused edge labels. -/
structure Copy where
  col : Fin 20 ↪ E
  row : Row → I
  onRow : ∀ k e, A (col k) (row e) = coeff (square k) e
  offRow : ∀ k i, i ∉ Set.range row → A (col k) i = 0

variable {A}
def Copy.faces (c : Copy A) := univ.image c.col
theorem Copy.mem_faces (c : Copy A) (x : E) : x ∈ c.faces ↔ ∃ k, c.col k = x := by
  simp [faces]
def Copy.rows (c : Copy A) := univ.image fun p => c.row (edge p)
def Copy.support (c : Copy A) : Set I := {i | ∃ k, A (c.col k) i ≠ 0}

theorem Copy.size (c : Copy A) : c.faces.card = 20 := by
  rw [faces, card_image_of_injective _ c.col.injective, card_univ, Fintype.card_fin]

theorem Copy.parity (c : Copy A) : ∑ x ∈ c.faces, bin A x = 0 := by
  rw [faces, sum_image c.col.injective.injOn]
  funext i
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases hi : i ∈ Set.range c.row
  · obtain ⟨e, rfl⟩ := hi
    simpa only [bin, c.onRow, Int.cast_sum] using even e
  · exact sum_eq_zero fun k _ => by simp [bin, c.offRow k i hi]

variable (f : C → Copy A)
def Packed (S : Finset C) : Prop := (S : Set C).PairwiseDisjoint fun a => (f a).support
def planted (S : Finset C) := S.biUnion fun a => (f a).faces
def minorRows (S : Finset C) := S.biUnion fun a => (f a).rows

variable {f} {S T : Finset C}

theorem Packed.unique (h : Packed f S) {a b : C} (ha : a ∈ S) (hb : b ∈ S)
    {i : I} (hi : i ∈ (f a).support) (hj : i ∈ (f b).support) : a = b := by
  by_contra hn
  exact Set.disjoint_left.mp (h ha hb hn) hi hj

theorem Packed.separate (h : Packed f S) :
    (S : Set C).PairwiseDisjoint fun a => (f a).faces := by
  intro a ha b hb hn
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨k, _, rfl⟩ := mem_image.mp hx
  obtain ⟨l, _, hl⟩ := mem_image.mp hy
  let e : Row := ((square k).1, (square k).2.1)
  have he : A ((f a).col k) ((f a).row e) ≠ 0 := by
    rw [(f a).onRow]
    exact (valid k).2.2.2
  exact hn (h.unique ha hb (i := (f a).row e) ⟨k, he⟩ ⟨l, by rw [hl]; exact he⟩)

/-- A connected copy contained in a packing must be one whole component. -/
theorem Packed.recover (h : Packed f S) (inj : Function.Injective fun a => (f a).faces)
    {a : C} (sub : (f a).faces ⊆ planted f S) : a ∈ S := by
  have cover (k) := mem_biUnion.mp (sub (mem_image_of_mem (f a).col (mem_univ k)))
  obtain ⟨b, hb, h0⟩ := cover 0
  have all : ∀ k, (f a).col k ∈ (f b).faces := by
    refine propagate _ h0 ?_
    rintro i j hi ⟨_, e, ei, ej⟩
    obtain ⟨d, hd, hj⟩ := cover j
    obtain ⟨u, _, hu⟩ := mem_image.mp hi
    obtain ⟨v, _, hv⟩ := mem_image.mp hj
    have eq : b = d := h.unique hb hd (i := (f a).row e)
      ⟨u, by rw [hu, (f a).onRow]; exact ei⟩
      ⟨v, by rw [hv, (f a).onRow]; exact ej⟩
    rw [eq]
    exact hj
  have eq : a = b := inj (eq_of_subset_of_card_le (by
    intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    exact all k) (by simp [Copy.size]))
  exact eq.symm ▸ hb

theorem Packed.size (h : Packed f S) : (planted f S).card = S.card * 20 := by
  rw [planted, card_biUnion h.separate]
  simp [Copy.size]

theorem Packed.parity (h : Packed f S) : ∑ x ∈ planted f S, bin A x = 0 := by
  rw [planted, sum_biUnion h.separate]
  simp [Copy.parity]

theorem used : ∀ p, ∃ k, coeff (square k) (edge p) ≠ 0 := by decide +kernel

theorem Packed.independent (h : Packed f S) :
    LinearIndepOn ℚ (fun x (i : minorRows f S) => rat A x i) (planted f S : Set E) := by
  rw [linearIndepOn_finset_iff]
  intro g hg x hx
  obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
  obtain ⟨k, _, rfl⟩ := mem_image.mp hxa
  refine Fintype.linearIndependent_iff.mp FiveCube.independent (fun j => g ((f a).col j)) ?_ k
  funext p
  let i := (f a).row (edge p)
  have hi : i ∈ minorRows f S :=
    mem_biUnion.mpr ⟨a, ha, mem_image_of_mem (fun q => (f a).row (edge q)) (mem_univ p)⟩
  have act : i ∈ (f a).support := by
    obtain ⟨l, hl⟩ := used p
    exact ⟨l, by unfold i; rw [(f a).onRow]; exact hl⟩
  have z := congrFun hg ⟨i, hi⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, rat] at z ⊢
  have sub : (f a).faces ⊆ planted f S := fun y hy => mem_biUnion.mpr ⟨a, ha, hy⟩
  have outside : ∀ y ∈ planted f S, y ∉ (f a).faces → g y • (A y i : ℚ) = 0 := by
    intro y hy hn
    obtain ⟨b, hb, hyb⟩ := mem_biUnion.mp hy
    obtain ⟨l, _, rfl⟩ := mem_image.mp hyb
    have zero : A ((f b).col l) i = 0 := by
      by_contra nz
      have eq := h.unique ha hb act ⟨l, nz⟩
      exact hn (by rw [eq]; exact hyb)
    simp [zero]
  rw [← sum_subset sub outside, Copy.faces, sum_image (f a).col.injective.injOn] at z
  simpa only [i, (f a).onRow] using z

variable [Fintype E] [Fintype I]

omit [Fintype I] in
theorem touch_bound {b : ℕ} (deg : ∀ i, (univ.filter fun x => A x i ≠ 0).card ≤ b)
    (f : C → Copy A) (S : Finset C) :
    (touching A (minorRows f S)).card ≤ S.card * 20 * b := by
  have bound : (minorRows f S).card ≤ S.card * 20 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _a ∈ S, 20 := sum_le_sum fun a _ =>
        card_image_le.trans (by simp)
      _ = _ := by simp
  have sub : touching A (minorRows f S) ⊆
      (minorRows f S).biUnion fun i => univ.filter fun x => A x i ≠ 0 := by
    intro x hx
    obtain ⟨_, i, hi, hxi⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hxi⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _i ∈ minorRows f S, b := sum_le_sum fun i _ => deg i
    _ = (minorRows f S).card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ bound

/-- Finite torsion counting inequality for any family of t-copy packings.
The column labels distinguish copies by their sets of twenty squares. -/
theorem packing_count {s t b : ℕ} (rank : totalRank ℚ (rat A) = s)
    (deg : ∀ i, (univ.filter fun x => A x i ≠ 0).card ≤ b)
    (inj : Function.Injective fun a => (f a).faces)
    (F : Finset (Finset C)) (good : ∀ S ∈ F, Packed f S ∧ S.card = t) :
    ((bases ℚ (rat A) s).filter fun B => s ≤ rankOn (ZMod 2) (bin A) B + t).card * F.card ≤
      (bases ℚ (rat A) s).card * (2 ^ (21 * t) * (t * 20 * b).choose (t * 20)) := by
  have one : Set.InjOn (planted f) (F : Set (Finset C)) := by
    intro S hS T hT eq
    ext a
    constructor
    · intro ha
      apply (good T hT).1.recover inj
      rw [← eq]
      exact fun _ hx => mem_biUnion.mpr ⟨a, ha, hx⟩
    · intro ha
      apply (good S hS).1.recover inj
      rw [eq]
      exact fun _ hx => mem_biUnion.mpr ⟨a, ha, hx⟩
  let W := fun P => minorRows f ((F.filter fun S => planted f S = P).biUnion id)
  have recover (S) (hs : S ∈ F) : W (planted f S) = minorRows f S := by
    have e : (F.filter fun T => planted f T = planted f S) = {S} := by
      ext T
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => one h.1 hs h.2, by rintro rfl; exact ⟨hs, rfl⟩⟩
    simp [W, e]
  rw [← card_image_iff.mpr one, show 21 * t = t * 20 + t by omega]
  apply reverse_count rank (F.image (planted f)) W
  · intro P hp
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hp
    rw [(good S hs).1.size, (good S hs).2]
  · intro P hp
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hp
    exact (good S hs).1.parity
  · intro P hp
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hp
    rw [recover S hs]
    exact (good S hs).1.independent
  · intro P hp
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hp
    rw [recover S hs, ← (good S hs).2]
    exact touch_bound deg f S
end FiveCube
end

/-! Count the packings by their one-copy extensions. -/
noncomputable section
namespace FiveCube
open Finset Planting LabelledColumns
open scoped Classical
variable {E I C : Type} {A : E → I → ℤ} [Fintype C] (f : C → Copy A)

/-- Include the copy itself in its forbidden neighbourhood. -/
def conflicts (a : C) : Finset C :=
  univ.filter fun x => x = a ∨ ¬ Disjoint (f x).support (f a).support

def packings (k : ℕ) : Finset (Finset C) :=
  univ.filter fun S => Packed f S ∧ S.card = k

variable {f}

theorem mem_packings {S : Finset C} {k : ℕ} :
    S ∈ packings f k ↔ Packed f S ∧ S.card = k := by simp [packings]

theorem extensions {k m d : ℕ} (limit : ∀ a, (conflicts f a).card ≤ d)
    (room : m + k * d ≤ Fintype.card C) :
    (packings f k).card * m ≤ (packings f (k+1)).card * (k+1) := by
  refine card_mul_le_card_mul (fun S T => S ⊆ T) ?_ ?_
  · intro S hs
    obtain ⟨h, sz⟩ := mem_packings.mp hs
    let bad := S.biUnion (conflicts f)
    have small : bad.card ≤ k * d := by
      calc
        _ ≤ ∑ a ∈ S, (conflicts f a).card := card_biUnion_le
        _ ≤ ∑ _a ∈ S, d := sum_le_sum fun a _ => limit a
        _ = _ := by simp [sz]
    have many : m ≤ (univ \ bad).card := by
      have e := card_sdiff_add_card_eq_card (subset_univ bad)
      rw [card_univ] at e
      omega
    have free {x} (hx : x ∈ univ \ bad) (a) (ha : a ∈ S) :
        x ≠ a ∧ Disjoint (f x).support (f a).support := by
      have hn : x ∉ conflicts f a := fun hx' =>
        (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨a, ha, hx'⟩)
      simpa [conflicts] using hn
    have fresh {x} (hx : x ∈ univ \ bad) : x ∉ S := fun ha => (free hx x ha).1 rfl
    refine many.trans (card_le_card_of_injOn (fun x => insert x S) ?_
      (S.insert_inj_on.mono (fun _ hx => fresh hx)))
    intro x hx
    change insert x S ∈ (packings f (k+1)).bipartiteAbove (fun U V => U ⊆ V) S
    rw [mem_bipartiteAbove]
    refine ⟨mem_packings.mpr ⟨?_, ?_⟩, subset_insert _ _⟩
    · rw [Packed, coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨h, fun a ha _ => (free hx a ha).2⟩
    · rw [card_insert_of_notMem (fresh hx), sz]
  · intro T ht
    have sz := (mem_packings.mp ht).2
    refine le_trans (b := (T.image T.erase).card) (card_le_card ?_) (card_image_le.trans sz.le)
    intro S hs
    rw [mem_bipartiteBelow] at hs
    obtain ⟨h, sub⟩ := hs
    obtain ⟨x, hx, eq⟩ := exists_eq_insert_iff.mpr ⟨sub, by rw [(mem_packings.mp h).2, sz]⟩
    rw [← eq]
    exact mem_image.mpr ⟨x, mem_insert_self _ _, erase_insert hx⟩

theorem many_packings {t m d : ℕ} (limit : ∀ a, (conflicts f a).card ≤ d)
    (room : m + t * d ≤ Fintype.card C) :
    m ^ t ≤ (packings f t).card * t.factorial := by
  induction t with
  | zero =>
    have h : ∅ ∈ packings f 0 := mem_packings.mpr ⟨by simp [Packed], rfl⟩
    simpa using card_pos.mpr (show (packings f 0).Nonempty from ⟨_, h⟩)
  | succ k ih =>
    have room' : m + k * d ≤ Fintype.card C := by rw [Nat.succ_mul] at room; omega
    rw [pow_succ, Nat.factorial_succ]
    calc
      _ ≤ (packings f k).card * k.factorial * m := Nat.mul_le_mul_right _ (ih room')
      _ = (packings f k).card * m * k.factorial := by ac_rfl
      _ ≤ (packings f (k+1)).card * (k+1) * k.factorial :=
        Nat.mul_le_mul_right _ (extensions limit room')
      _ = _ := by rw [Nat.mul_assoc]

variable [Fintype E] [Fintype I]

/-- A 2^(-t) tail bound, expressed as a comparison of finite cardinalities.
The last inequality is the exact numerical budget before bounding the binomial. -/
theorem deficit_tail {s t b d m : ℕ} (rank : totalRank ℚ (rat A) = s)
    (deg : ∀ i, (univ.filter fun x => A x i ≠ 0).card ≤ b)
    (inj : Function.Injective fun a => (f a).faces)
    (limit : ∀ a, (conflicts f a).card ≤ d)
    (room : m + t * d ≤ Fintype.card C) (pos : 0 < m)
    (budget : 2 ^ (22 * t) * (t * 20 * b).choose (t * 20) * t.factorial ≤ m ^ t) :
    ((bases ℚ (rat A) s).filter fun B => s ≤ rankOn (ZMod 2) (bin A) B + t).card * 2 ^ t ≤
      (bases ℚ (rat A) s).card := by
  let L := ((bases ℚ (rat A) s).filter fun B => s ≤ rankOn (ZMod 2) (bin A) B + t).card
  let N := (bases ℚ (rat A) s).card
  let q := (t * 20 * b).choose (t * 20)
  have hc := packing_count rank deg inj (packings f t) (fun _ h => mem_packings.mp h)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos t)
  calc
    L * 2 ^ t * m ^ t ≤ L * 2 ^ t * ((packings f t).card * t.factorial) :=
      Nat.mul_le_mul_left _ (many_packings limit room)
    _ = L * (packings f t).card * (2 ^ t * t.factorial) := by ac_rfl
    _ ≤ N * (2 ^ (21 * t) * q) * (2 ^ t * t.factorial) := Nat.mul_le_mul_right _ hc
    _ = N * (2 ^ (22 * t) * q * t.factorial) := by
      rw [show 22 * t = 21 * t + t by omega, pow_add]
      ac_rfl
    _ ≤ N * m ^ t := Nat.mul_le_mul_left _ budget
end FiveCube
end

/-! Embedding the twenty squares into any five-face of the n-cube. -/
namespace FiveCube
open Finset
variable {n : ℕ}

abbrev CubeSquare (n : ℕ) := {s : Finset (Fin n) × Fin n × Fin n //
  s.2.1 < s.2.2 ∧ s.2.1 ∉ s.1 ∧ s.2.2 ∉ s.1}
abbrev CubeRow (n : ℕ) := Finset (Fin n) × Fin n
def boundary (s : CubeSquare n) (e : CubeRow n) := coeff s.val e

/-- Fixed one-coordinates and the five free coordinates in increasing order. -/
structure Face (n : ℕ) where
  base : Finset (Fin n)
  dir : Fin 5 → Fin n
  increasing : StrictMono dir
  free : ∀ i, dir i ∉ base

namespace Face
variable (a : Face n)
def vertex (s : Finset (Fin 5)) := a.base ∪ s.image a.dir
def liftRow (e : Row) : CubeRow n := (a.vertex e.1, a.dir e.2)

theorem mem_vertex (s : Finset (Fin 5)) (j : Fin 5) : a.dir j ∈ a.vertex s ↔ j ∈ s := by
  rw [vertex, mem_union, or_iff_right (a.free j), mem_image]
  exact ⟨by rintro ⟨i, hi, h⟩; exact a.increasing.injective h ▸ hi, fun h => ⟨j, h, rfl⟩⟩

theorem vertex_inj : Function.Injective a.vertex := by
  intro s t h
  ext j
  rw [← a.mem_vertex s, ← a.mem_vertex t, h]

theorem row_inj : Function.Injective a.liftRow := by
  intro s t h
  exact Prod.ext (a.vertex_inj (congrArg Prod.fst h)) (a.increasing.injective (congrArg Prod.snd h))

def liftSquare (k : Fin 20) : CubeSquare n :=
  ⟨(a.vertex (square k).1, a.dir (square k).2.1, a.dir (square k).2.2),
    a.increasing (valid k).1, mt (a.mem_vertex _ _).mp (valid k).2.1,
    mt (a.mem_vertex _ _).mp (valid k).2.2.1⟩

theorem distinct : ∀ i j, square i = square j → i = j := by decide +kernel

theorem lift_inj : Function.Injective a.liftSquare := by
  intro i j h
  have e := congrArg Subtype.val h
  exact distinct i j (Prod.ext (a.vertex_inj (congrArg Prod.fst e))
    (Prod.ext (a.increasing.injective (congrArg (fun s => s.2.1) e))
      (a.increasing.injective (congrArg (fun s => s.2.2) e))))

theorem lifted (k : Fin 20) (e : CubeRow n) :
    boundary (a.liftSquare k) e =
      (if e = a.liftRow ((square k).1, (square k).2.1) then 1 else 0) +
      (if e = a.liftRow (insert (square k).2.1 (square k).1, (square k).2.2) then 1 else 0) -
      (if e = a.liftRow (insert (square k).2.2 (square k).1, (square k).2.1) then 1 else 0) -
      (if e = a.liftRow ((square k).1, (square k).2.2) then 1 else 0) := by
  simp only [boundary, liftSquare, coeff, liftRow, vertex, image_insert, union_insert]
  split_ifs <;> rfl

def copy : Copy (boundary (n := n)) where
  col := ⟨a.liftSquare, a.lift_inj⟩
  row := a.liftRow
  onRow := by
    intro k e
    change boundary (a.liftSquare k) (a.liftRow e) = _
    simp only [lifted, a.row_inj.eq_iff, coeff]
  offRow := by
    intro k i hi
    have ne (e) : i ≠ a.liftRow e := fun h => hi ⟨e, h.symm⟩
    change boundary (a.liftSquare k) i = 0
    simp [lifted, ne]

theorem covers : ∀ j : Fin 5, ∃ k, (square k).2.1 = j ∨ (square k).2.2 = j := by
  decide +kernel

theorem mem_copy (s : CubeSquare n) : s ∈ a.copy.faces ↔ ∃ k, a.liftSquare k = s :=
  a.copy.mem_faces s

theorem read_dir (x : Fin n) : x ∈ Set.range a.dir ↔
    ∃ s ∈ a.copy.faces, s.val.2.1 = x ∨ s.val.2.2 = x := by
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨k, h⟩ := covers j
    exact ⟨a.liftSquare k, (a.mem_copy _).mpr ⟨k, rfl⟩,
      h.imp (congrArg a.dir) (congrArg a.dir)⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨k, rfl⟩ := (a.mem_copy s).mp hs
    exact h.elim (fun e => ⟨(square k).2.1, e⟩) (fun e => ⟨(square k).2.2, e⟩)

theorem read_base (x : Fin n) : x ∈ a.base ↔ ∀ s ∈ a.copy.faces, x ∈ s.val.1 := by
  constructor
  · intro hx s hs
    obtain ⟨k, rfl⟩ := (a.mem_copy s).mp hs
    change x ∈ a.base ∪ (square k).1.image a.dir
    exact mem_union_left _ hx
  · intro h
    have hx : x ∈ a.vertex (square 3).1 := h (a.liftSquare 3) ((a.mem_copy _).mpr ⟨3, rfl⟩)
    rw [show (square 3).1 = ∅ by decide] at hx
    simpa [vertex] using hx

theorem identifiable : Function.Injective (fun a : Face n => a.copy.faces) := by
  intro a b h
  change a.copy.faces = b.copy.faces at h
  have base : a.base = b.base := by
    ext x
    rw [a.read_base, b.read_base, h]
  have dir : a.dir = b.dir := by
    apply (a.increasing.range_inj_of_wellFoundedLT b.increasing).mp
    ext x
    rw [a.read_dir, b.read_dir, h]
  cases a
  cases b
  rw [Face.mk.injEq]
  exact ⟨base, dir⟩
end Face
end FiveCube

noncomputable section
namespace FiveCube
open Finset Planting LabelledColumns
open scoped Classical
variable {E I C : Type} {A : E → I → ℤ} [Fintype C] {f : C → Copy A}

theorem conflict_bound {r : ℕ}
    (load : ∀ i, (univ.filter fun a => i ∈ (f a).support).card ≤ r) (a : C) :
    (conflicts f a).card ≤ 40 * r := by
  let R : Finset Row := univ.filter fun e => ∃ k, coeff (square k) e ≠ 0
  let L := fun e => univ.filter fun x => (f a).row e ∈ (f x).support
  have sub : conflicts f a ⊆ R.biUnion L := by
    intro x hx
    have meet : ∃ i, i ∈ (f x).support ∧ i ∈ (f a).support := by
      rcases (mem_filter.mp hx).2 with eq | hn
      · subst x
        obtain ⟨k, hk⟩ := used 0
        have h : (f a).row (edge 0) ∈ (f a).support :=
          ⟨k, by rw [(f a).onRow]; exact hk⟩
        exact ⟨_, h, h⟩
      · exact Set.not_disjoint_iff.mp hn
    obtain ⟨i, hi, k, hk⟩ := meet
    have him : i ∈ Set.range (f a).row := by
      by_contra hn
      exact hk ((f a).offRow k i hn)
    obtain ⟨e, rfl⟩ := him
    rw [(f a).onRow] at hk
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, k, hk⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have size : R.card = 40 := incidence.2
  calc
    _ ≤ (R.biUnion L).card := card_le_card sub
    _ ≤ ∑ e ∈ R, (L e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ R, r := sum_le_sum fun e _ => load ((f a).row e)
    _ = _ := by simp [size]

/-- The actual cube matrix. B ranges over its rational bases. F can be any
finite set of five-faces. Unused rows (direction already present) are zero.
The two local loads and the finite numerical bounds remain explicit. -/
theorem cube_tail {n b r t m : ℕ} (F : Finset (Face n))
    (deg : ∀ i, (univ.filter fun x : CubeSquare n => boundary x i ≠ 0).card ≤ b)
    (load : ∀ i, (univ.filter fun a : F => i ∈ a.val.copy.support).card ≤ r)
    (room : m + t * (40 * r) ≤ F.card) (pos : 0 < m)
    (budget : 2 ^ (22 * t) * (t * 20 * b).choose (t * 20) * t.factorial ≤ m ^ t) :
    let A := boundary (n := n)
    let s := totalRank ℚ (rat A)
    ((bases ℚ (rat A) s).filter fun B => s ≤ rankOn (ZMod 2) (bin A) B + t).card * 2 ^ t ≤
      (bases ℚ (rat A) s).card := by
  exact deficit_tail (f := fun a : F => a.val.copy) rfl deg
    (fun _ _ h => Subtype.ext (Face.identifiable h)) (conflict_bound load)
    (by simpa using room) pos budget

end FiveCube
end
