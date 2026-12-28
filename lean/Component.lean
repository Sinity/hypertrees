/- SPDX-License-Identifier: Apache-2.0 -/
import Faces
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! The number of collapsible hypertrees compared with the number of those for which the star of
some vertex can be chosen as roots. -/
noncomputable section
namespace Exchange.Faces
open Finset IncidencePeel Greedy.Triangles Function
open scoped Classical

/-- Sets of the size of K, counted with weights. For a given part outside K the weights have a sum
of at most one. -/
lemma weights {E : Type} [DecidableEq E] (K : Finset E) (𝒜 : Finset (Finset E)) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    ∑ A ∈ 𝒜, p ^ (A ∩ K).card * q ^ (K.card - (A ∩ K).card) ≤ ((𝒜.image (· \ K)).card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (t := 𝒜.image (· \ K)) fun A hA => mem_image_of_mem _ hA,
    show ((𝒜.image (· \ K)).card : ℝ) = ∑ _B ∈ 𝒜.image (· \ K), (1 : ℝ) by simp]
  refine sum_le_sum fun B _ => ?_
  have inj : Set.InjOn (· ∩ K) (𝒜.filter (· \ K = B) : Set (Finset E)) := by
    intro A hA A' hA' e
    have e1 := (mem_filter.mp hA).2
    have e2 := (mem_filter.mp hA').2
    have e : A ∩ K = A' ∩ K := e
    rw [← sdiff_union_inter A K,← sdiff_union_inter A' K,e,e1,e2]
  calc ∑ A ∈ 𝒜.filter (· \ K = B), p ^ (A ∩ K).card * q ^ (K.card - (A ∩ K).card)
      = ∑ T ∈ (𝒜.filter (· \ K = B)).image (· ∩ K), p ^ T.card * q ^ (K.card - T.card) :=
        (sum_image (f := fun T : Finset E => p ^ T.card * q ^ (K.card - T.card)) inj).symm
    _ ≤ ∑ T ∈ K.powerset, p ^ T.card * q ^ (K.card - T.card) := by
        refine sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => by positivity
        obtain ⟨A,_,rfl⟩ := mem_image.mp hT
        exact mem_powerset.mpr inter_subset_right
    _ = 1 := by rw [sum_pow_mul_eq_add_pow,h,one_pow]

variable {X : Type} [Fintype X] {d : ℕ}

/-- The collapsible hypertrees of dimension d. -/
def Hyper (A : Finset (Face X (d + 1))) : Prop :=
  Peelable (Sub (k := d)) A ∧ A.card = (Fintype.card X - 1).choose d

lemma Hyper.of_cert {a : X} {φ : Face X d → Face X (d + 1)} (c : Cert (Sub (k := d)) (star a d) φ) :
    Hyper (fam (star a d) φ) := ⟨⟨_,c.peel⟩,c.peel.size.symm.trans (rest_card a d)⟩

/-- The cone is a collapsible hypertree. -/
lemma cone_hyper [Nonempty (Face X (d + 1))] (a : X) : Hyper (cone a d) :=
  (cone_cert (d := d) a).2 ▸ .of_cert (cone_cert a).1

/-- All cones are joined by exchanges. -/
lemma cone_steps [Nonempty (Face X (d + 1))] (a b : X) :
    ∃ k, Steps (Sub (k := d)) k (cone a d) (cone b d) := by
  obtain ⟨φ,c,e⟩ := cone_other (d := d) a b
  exact ⟨_,e ▸ star_steps c⟩

/-- Every facet contains d + 1 vertices. -/
lemma cone_sum (A : Finset (Face X (d + 1))) : ∑ a, (A ∩ cone a d).card = (d + 1) * A.card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset X)) (t := A)
    fun a f => a ∈ f.val
  simp only [bipartiteAbove,bipartiteBelow] at this
  calc ∑ a, (A ∩ cone a d).card = ∑ a, (A.filter fun f => a ∈ f.val).card :=
        sum_congr rfl fun a _ => congrArg card (by ext f; simp [cone])
    _ = ∑ f ∈ A, (univ.filter fun a => a ∈ f.val).card := this
    _ = ∑ f ∈ A, (d + 1) := sum_congr rfl fun f _ => by
        rw [show (univ.filter fun a => a ∈ f.val) = f.val by ext a; simp,f.property]
    _ = (d + 1) * A.card := by rw [sum_const,smul_eq_mul,mul_comm]

/-- **A large component.** Let 𝒦 contain all sets which have a certificate with a star as roots.
Then 𝒦 has at least C exp (-s h) elements, where C is the number of all collapsible hypertrees and
h = -p log p - (1 - p) log (1 - p) with p = (d + 1) / n. -/
theorem large (hn : d + 1 < Fintype.card X) (𝒦 : Finset (Finset (Face X (d + 1))))
    (hK : ∀ a φ, Cert (Sub (k := d)) (star a d) φ → fam (star a d) φ ∈ 𝒦) {p : ℝ}
    (hp : p = (d + 1 : ℕ) / Fintype.card X) :
    ((univ.filter (Hyper (X := X) (d := d))).card : ℝ) *
      Real.exp (((Fintype.card X - 1).choose d : ℝ) *
        (p * Real.log p + (1 - p) * Real.log (1 - p))) ≤ (𝒦.card : ℝ) := by
  set 𝒜 := univ.filter (Hyper (X := X) (d := d)) with h𝒜
  set s := (Fintype.card X - 1).choose d with hs
  set n := Fintype.card X with hn'
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p0 : 0 < p := by rw [hp]; exact div_pos (by exact_mod_cast Nat.succ_pos d) n0
  have p1 : p < 1 := by rw [hp,div_lt_one n0]; exact_mod_cast hn
  have q0 : 0 < 1 - p := by linarith
  have np : (n : ℝ) * p = (d + 1 : ℕ) := by rw [hp]; field_simp
  have : Nonempty (Face X (d + 1)) := by
    obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := d + 1)
      (by rw [card_univ]; exact hn.le)
    exact ⟨⟨t,ht⟩⟩
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  -- the logarithms of the weights
  let m : X → Finset (Face X (d + 1)) → ℝ := fun a A =>
    ((A ∩ cone a d).card : ℝ) * Real.log p + ((s : ℝ) - (A ∩ cone a d).card) * Real.log (1 - p)
  let M : ℝ := (s : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p))
  have total : ∑ a, ∑ A ∈ 𝒜, m a A = ∑ _a : X, (𝒜.card : ℝ) * M := by
    rw [sum_comm,sum_const,card_univ,nsmul_eq_mul]
    have each : ∀ A ∈ 𝒜, ∑ a, m a A = n * M := by
      intro A hA
      have hc : A.card = s := (mem_filter.mp hA).2.2
      have h1 : ∑ a, ((A ∩ cone a d).card : ℝ) = n * p * s := by
        rw [np,← hc]
        exact_mod_cast cone_sum A
      simp only [m,sum_add_distrib,← sum_mul,sum_sub_distrib,h1,sum_const,card_univ,nsmul_eq_mul,M]
      ring
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul]
    ring
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty total.symm.le
  -- the images under the projection
  have few : ((𝒜.image (· \ cone a d)).card : ℝ) ≤ 𝒦.card := by
    have : 𝒜.image (· \ cone a d) ⊆ 𝒦.image (· \ cone a d) := by
      intro B hB
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
      obtain ⟨S,r⟩ := (mem_filter.mp hA).2.1
      obtain ⟨φ,c,rfl⟩ := exists_cert r
      obtain ⟨ψ,c',e⟩ := project c a
      exact mem_image.mpr ⟨_,hK a ψ c',e⟩
    exact_mod_cast (card_le_card this).trans card_image_le
  refine le_trans ?_ ((weights (cone a d) 𝒜 p0.le q0.le (by ring)).trans few)
  have exp : ∀ A ∈ 𝒜, Real.exp M * (1 + (m a A - M)) ≤
      p ^ (A ∩ cone a d).card * (1 - p) ^ ((cone a d).card - (A ∩ cone a d).card) := by
    intro A _
    have le : (A ∩ cone a d).card ≤ s := by
      rw [hs,← cone_card a d]
      exact card_le_card inter_subset_right
    have : p ^ (A ∩ cone a d).card * (1 - p) ^ ((cone a d).card - (A ∩ cone a d).card) =
        Real.exp (m a A) := by
      rw [cone_card,Real.exp_add,Real.exp_natCast_mul,Real.exp_log p0,← Nat.cast_sub le,
        Real.exp_natCast_mul,Real.exp_log q0]
    rw [this,show m a A = M + (m a A - M) by ring,Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [show M + (m a A - M) - M = m a A - M by ring,add_comm]
    exact Real.add_one_le_exp _
  refine le_trans ?_ (sum_le_sum exp)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith

end Exchange.Faces
