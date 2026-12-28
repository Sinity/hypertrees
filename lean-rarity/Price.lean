/- SPDX-License-Identifier: Apache-2.0 -/
import Codes
import Family
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm

/-! From a completable code to a structured prefix. -/
noncomputable section
namespace Rarity
open Finset Collapse
open scoped Classical Nat
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}

omit [Fintype V] in
lemma image_injective {k : ℕ} {x : Fin k → V} {e : Finset V} (he : e.card = k)
    (h : univ.image x = e) : Function.Injective x := by
  have : (univ.image x).card = (univ : Finset (Fin k)).card := by rw [h, he]; simp
  exact fun a b hab => card_image_iff.mp this (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab

lemma orderings {k : ℕ} (e : Finset V) (he : e.card = k) :
    (univ.filter fun x : Fin k → V => univ.image x = e).card = k ! := by
  have h : (univ.filter fun x : Fin k → V => univ.image x = e) =
      univ.image fun σ : Fin k ≃ e => fun i => (σ i : V) := by
    ext x
    constructor
    · intro hx
      have hx' := (mem_filter.mp hx).2
      let f : Fin k → e := fun i => ⟨x i, hx' ▸ mem_image_of_mem x (mem_univ i)⟩
      have inj : Function.Injective f := fun a b hab =>
        image_injective he hx' (congrArg Subtype.val hab)
      have bij : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨inj, by simp [he]⟩
      exact mem_image.mpr ⟨Equiv.ofBijective f bij, mem_univ _, rfl⟩
    · intro hx
      obtain ⟨σ, -, rfl⟩ := mem_image.mp hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext v
      constructor
      · intro hv
        obtain ⟨i, -, rfl⟩ := mem_image.mp hv
        exact (σ i).2
      · intro hv
        exact mem_image.mpr ⟨σ.symm ⟨v, hv⟩, mem_univ _, by simp⟩
  rw [h, card_image_of_injective, card_univ, Fintype.card_equiv (e.equivFinOfCardEq he).symm]
  · simp
  · intro σ τ hst
    ext i
    exact congrFun hst i

/-- Indicator of a set of ridges, on ordered tuples. -/
def ind (A : Finset (Ridge V (p+1))) (x : Fin (p+1) → V) : ℝ :=
  if ∃ i ∈ A, i.val = univ.image x then 1 else 0

/-- Average over the orderings of a ridge. -/
def ave (g : (Fin (p+1) → V) → ℝ) (i : Ridge V (p+1)) : ℝ :=
  (∑ x ∈ univ.filter (fun x : Fin (p+1) → V => univ.image x = i.val), g x) / ((p+1)! : ℝ)

omit [DecidableEq V] in
lemma ridge_card (i : Ridge V p) : i.val.card = p := (mem_powersetCard.mp i.property).2

lemma ind_sum (A : Finset (Ridge V (p+1))) (g : (Fin (p+1) → V) → ℝ) :
    ∑ x, ind A x * g x = ∑ i ∈ A, ∑ x ∈ univ.filter
      (fun x : Fin (p+1) → V => univ.image x = i.val), g x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold ind
  split
  next h =>
    obtain ⟨i, hi, e⟩ := h
    rw [sum_eq_single i, ite_eq_left e.symm, one_mul]
    · intro j _ hj
      exact ite_eq_right fun h => hj (Subtype.ext (h.symm.trans e.symm))
    · exact fun h => absurd hi h
  next h =>
    rw [zero_mul, sum_eq_zero]
    intro i hi
    exact ite_eq_right fun e => h ⟨i, hi, e.symm⟩

lemma ave_sum (A : Finset (Ridge V (p+1))) (g : (Fin (p+1) → V) → ℝ) :
    ∑ i ∈ A, ave g i = (∑ x, ind A x * g x) / ((p+1)! : ℝ) := by
  rw [ind_sum, sum_div]; rfl

lemma ave_nonneg {g : (Fin (p+1) → V) → ℝ} (h : ∀ x, 0 ≤ g x) (i : Ridge V (p+1)) :
    0 ≤ ave g i := div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma ave_le_one {g : (Fin (p+1) → V) → ℝ} (h : ∀ x, g x ≤ 1) (i : Ridge V (p+1)) :
    ave g i ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_const, orderings _ (ridge_card i)]
  simp

lemma ave_sq (S : Finset (Ridge V (p+1))) (g : (Fin (p+1) → V) → ℝ) :
    ∑ i ∈ S, ave g i ^ 2 ≤ (∑ x, g x ^ 2) / ((p+1)! : ℝ) := by
  have f0 : (0 : ℝ) < ((p+1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have one : ∀ i ∈ S, ave g i ^ 2 ≤ ave (fun x => g x ^ 2) i := by
    intro i _
    have h := sq_sum_le_card_mul_sum_sq
      (s := univ.filter (fun x : Fin (p+1) → V => univ.image x = i.val)) (f := g)
    rw [orderings _ (ridge_card i)] at h
    unfold ave
    rw [div_pow, div_le_div_iff₀ (by positivity) f0]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right h f0.le
      _ = _ := by ring
  refine (sum_le_sum one).trans ?_
  rw [ave_sum]
  gcongr with x
  unfold ind
  split
  · simp
  · simpa using sq_nonneg (g x)

/-- Facets all of whose ridges lie in `A`. -/
def full (A : Finset (Ridge V (p+1))) : Finset (Finset V) :=
  (facets V (p+1)).filter fun e => ∀ i : Ridge V (p+1), inc i e → i ∈ A

lemma full_sum (A : Finset (Ridge V (p+1))) :
    ((p+2)! : ℝ) * (full A).card ≤
      ∑ X : Fin (p+2) → V, ∏ j : Fin (p+2), ind A (j.removeNth X) := by
  have h : ((p+2)! : ℝ) * (full A).card =
      ∑ X : Fin (p+2) → V, ∑ e ∈ full A, (if univ.image X = e then (1:ℝ) else 0) := by
    rw [sum_comm]
    have : ∀ e ∈ full A, ∑ X : Fin (p+2) → V, (if univ.image X = e then (1:ℝ) else 0) =
        ((p+2)! : ℝ) := by
      intro e he
      have hc : e.card = p + 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
      rw [sum_boole, orderings e hc]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]
  rw [h]
  refine sum_le_sum fun X _ => ?_
  rw [sum_ite_eq]
  split
  next hX =>
    obtain ⟨hF, hA⟩ := mem_filter.mp hX
    have hc : (univ.image X).card = p + 2 := (mem_powersetCard.mp hF).2
    have inj := image_injective hc rfl
    refine (le_of_eq ?_)
    symm
    refine prod_eq_one fun j _ => ?_
    have card : (univ.image (j.removeNth X : Fin (p+1) → V)).card = p + 1 := by
      have inj' : Function.Injective (j.removeNth X : Fin (p+1) → V) :=
        fun a b hab => Fin.succAbove_right_injective (inj hab)
      rw [card_image_of_injective _ inj']
      simp
    refine ite_eq_left ⟨⟨univ.image (j.removeNth X : Fin (p+1) → V),
      mem_powersetCard.mpr ⟨subset_univ _, card⟩⟩, hA _ ?_, rfl⟩
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem X (mem_univ _)
  next =>
    exact prod_nonneg fun j _ => by unfold ind; split <;> norm_num

/-- Facets containing a root are few. -/
lemma inside_le (S T : Finset (Ridge V (p+1))) :
    (inside inc T (facets V (p+1))).card ≤
      (full (S \ T)).card + (univ \ S).card * (Fintype.card V - (p+1)) := by
  have sub : inside inc T (facets V (p+1)) ⊆ full (S \ T) ∪
      (univ \ S).biUnion fun i => (facets V (p+1)).filter (inc i) := by
    intro e he
    have he' : e ∈ facets V (p+1) ∧ ∀ j ∈ T, ¬ inc j e := by
      simpa only [inside, mem_filter] using he
    obtain ⟨hF, hT⟩ := he'
    by_cases h : ∃ i : Ridge V (p+1), inc i e ∧ i ∉ S
    · obtain ⟨i, hi, hS⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i, mem_sdiff.mpr ⟨mem_univ _, hS⟩, mem_filter.mpr ⟨hF, hi⟩⟩)
    · push Not at h
      exact mem_union_left _ (mem_filter.mpr
        ⟨hF, fun i hi => mem_sdiff.mpr ⟨h i hi, fun ht => hT i ht hi⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  gcongr
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ => simplex_degree (p+1) i

lemma full_empty : (full (∅ : Finset (Ridge V (p+1)))).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨hF, h⟩ := mem_filter.mp he
  obtain ⟨u, hu, hc⟩ := exists_subset_card_eq (s := e) (n := p+1)
    (by rw [(mem_powersetCard.mp hF).2]; omega)
  exact absurd (h ⟨u, mem_powersetCard.mpr ⟨subset_univ _, hc⟩⟩ hu) (notMem_empty _)

lemma path_total {I E : Type} [DecidableEq I] [DecidableEq E] {H : I → E → Prop}
    {F : Finset E} {c : I → ℕ} {S : Finset I} (h : Path H F c S) : Reach H F c S ∅ := by
  induction h with
  | done => exact .refl
  | step hi h _ ih => exact .step hi h ih

/-- A completable code has a structured set of ridges in the fixed family whose
entries are cheap in total, while its energy is forced by the crossing level `m`. -/
theorem price (hp : 1 ≤ p) {S : Finset (Ridge V (p+1))} {c : Ridge V (p+1) → ℕ}
    (hn : p + 1 < Fintype.card V)
    (r : Path inc (facets V (p+1)) c S) {m R : ℕ} (hR : 0 < R)
    (lo : (univ \ S).card * (Fintype.card V - (p+1)) < m) (hi : m ≤ (facets V (p+1)).card)
    {κ : ℝ} :
    ∃ g ∈ family V p R, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
      ((p+2)! : ℝ) * (m - (univ \ S).card * ((Fintype.card V - (p+1) : ℕ) : ℝ)) ≤
        (∑ x, g x ^ 2) ^ (((p : ℝ) + 2) / (p + 1)) +
          (p+2) * (Fintype.card V : ℝ) ^ (p+2) / √R ∧
      κ * ((∑ x, g x ^ 2) / ((p+1)! : ℝ)) -
          (m / ((Fintype.card V - (p+1) : ℕ) : ℝ) + 1) ≤
        ∑ i ∈ S, max (κ * ave g i - ((c i : ℝ) + 1) / ((Fintype.card V - (p+1) : ℕ) : ℝ)) 0 := by
  set b := Fintype.card V - (p+1) with hb
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have start : (inside inc S (facets V (p+1))).card < m := by
    have := inside_le S S
    rw [Finset.sdiff_self, full_empty, zero_add] at this
    exact lt_of_le_of_lt this lo
  obtain ⟨T, -, -, h1, -, h3⟩ := r.cross (simplex_degree (p+1)) start hi
  set A := S \ T with hA
  obtain ⟨g, hg, g0, g1, e, bound⟩ := structured hp (ind A)
    (fun x => by unfold ind; split <;> simp) hR
  refine ⟨g, hg, g0, g1, ?_, ?_⟩
  · refine le_trans ?_ ((full_sum A).trans bound)
    have h := h1.trans (inside_le S T)
    have h' : (m : ℝ) ≤ (full A).card + (univ \ S).card * (b : ℝ) := by exact_mod_cast h
    gcongr
    linarith
  · have h4 : ∑ j ∈ A, ((c j : ℝ) + 1) ≤ m + b := by
      have : ∑ j ∈ A, (c j + 1) ≤ m + b := by omega
      exact_mod_cast this
    calc κ * ((∑ x, g x ^ 2) / ((p+1)! : ℝ)) - (m / (b : ℝ) + 1)
        ≤ κ * ∑ i ∈ A, ave g i - (∑ j ∈ A, ((c j : ℝ) + 1)) / b := by
          rw [ave_sum, e]
          have : (∑ j ∈ A, ((c j : ℝ) + 1)) / b ≤ m / (b : ℝ) + 1 := by
            rw [div_add_one b0.ne']
            gcongr
          linarith
      _ = ∑ i ∈ A, (κ * ave g i - ((c i : ℝ) + 1) / b) := by
          rw [sum_sub_distrib, mul_sum, sum_div]
      _ ≤ ∑ i ∈ A, max (κ * ave g i - ((c i : ℝ) + 1) / b) 0 :=
          sum_le_sum fun i _ => le_max_left _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => le_max_right _ _

end Rarity
