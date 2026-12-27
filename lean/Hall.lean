/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Interpolation for transversal bases of an arbitrary finite incidence system. -/
noncomputable section
namespace HallCount
open Finset MvPolynomial
open scoped Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

/-- An edge for each coordinate, with the selected edges exactly S. -/
def Matches (A : E → I → Prop) (S : Finset E) : Prop :=
  ∃ f : I ↪ E, univ.image f = S ∧ ∀ i, A (f i) i

abbrev Params (E I : Type) := E × Option I
def allowed (A : E → I → Prop) (e : E) : Option I → Prop
  | none => True
  | some i => A e i

def entry (A : E → I → Prop) (e : E) (i : Option I) :
    MvPolynomial (Params E I) ℚ :=
  if allowed A e i then X (e,i) else 0

omit [Fintype I] [Fintype E] in
/-- Each required minor separately specializes to the identity. -/
theorem minor {J : Type} [Fintype J] [DecidableEq J]
    (A : E → I → Prop) (r : J → E) (c : J → Option I)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (ha : ∀ j, allowed A (r j) (c j)) :
    (Matrix.of fun i j => entry A (r i) (c j)).det ≠ 0 := by
  let v : Params E I → ℚ := fun p => if ∃ k, r k = p.1 ∧ c k = p.2 then 1 else 0
  have h : (Matrix.of fun i j => entry A (r i) (c j)).map (eval v) = 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp [entry, ha, v, show ∃ k, r k = r i ∧ c k = c i from ⟨i,rfl,rfl⟩]
    · have hne : ¬∃ k, r k = r i ∧ c k = c j := by
        rintro ⟨k,hk,hl⟩
        exact hij ((hr hk).symm.trans (hc hl))
      unfold entry
      split <;> simp [v, hne]
  intro hz
  have ht := congrArg (eval v) hz
  rw [RingHom.map_det] at ht
  change (Matrix.map (Matrix.of fun i j => entry A (r i) (c j)) (eval v)).det = _ at ht
  rw [h, Matrix.det_one, map_zero] at ht
  exact one_ne_zero ht

def extend (f : I ↪ E) (e : E) : Option I → E
  | none => e
  | some i => f i

def good (A : E → I → Prop) (f : I ↪ E) :=
  (Matrix.of fun i j => entry A (f i) (some j)).det *
    ∏ e ∈ (univ.image f)ᶜ, (Matrix.of fun i j => entry A (extend f e i) j).det

theorem good_ne (A : E → I → Prop) (f : I ↪ E) (ha : ∀ i, A (f i) i) :
    good A f ≠ 0 := by
  refine mul_ne_zero (minor A f some f.injective (Option.some_injective I) ha) ?_
  apply prod_ne_zero_iff.mpr
  intro e he
  have hn : ∀ i, f i ≠ e := by simpa using he
  apply minor A (extend f e) id _ Function.injective_id
  · intro j
    cases j with
    | none => trivial
    | some i => exact ha i
  · intro i j
    cases i <;> cases j <;> simp [extend, hn, Ne.symm (hn _)]

/-- One rational specialization avoids every bad minor in a finite family. -/
theorem specialize {B : Type} [Fintype B] (A : E → I → Prop)
    (f : B → I ↪ E) (ha : ∀ s i, A (f s i) i) :
    ∃ v : Params E I → ℚ, ∀ s, eval v (good A (f s)) ≠ 0 := by
  by_contra! h
  have hn : (∏ s, good A (f s)) ≠ 0 := prod_ne_zero_iff.mpr fun s _ => good_ne A (f s) (ha s)
  apply hn
  apply MvPolynomial.funext
  intro v
  obtain ⟨s,hs⟩ := h v
  rw [map_prod, map_zero]
  exact prod_eq_zero (mem_univ s) hs

def affine (a : E → Option I → ℚ) (e : E) : MvPolynomial I ℚ :=
  C (a e none) + ∑ i, C (a e (some i)) * X i

omit [Fintype E] [DecidableEq I] [DecidableEq E] in
theorem affine_eval (a : E → Option I → ℚ) (e : E) (x : I → ℚ) :
    eval x (affine a e) = a e none + ∑ i, a e (some i) * x i := by
  simp [affine]

def coeffs (A : E → I → Prop) (v : Params E I → ℚ) (e : E) (i : Option I) :=
  eval v (entry A e i)

theorem separate (A : E → I → Prop) (v : Params E I → ℚ) (f : I ↪ E)
    (h : eval v (good A f) ≠ 0) :
    ∃ x : I → ℚ, ∀ e, eval x (affine (coeffs A v) e) = 0 ↔ e ∈ univ.image f := by
  let a := coeffs A v
  let M := Matrix.of fun i j => a (f i) (some j)
  rw [good, map_mul, map_prod] at h
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h
  rw [RingHom.map_det] at hl
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hl)
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun i => -a (f i) none)
  have heq : ∀ i, eval x (affine a (f i)) = 0 := by
    intro i
    rw [affine_eval]
    exact add_eq_zero_iff_eq_neg'.mpr (congrFun hx i)
  refine ⟨x, fun e => ⟨fun hz => ?_, ?_⟩⟩
  · by_contra hn
    have hd := prod_ne_zero_iff.mp hr e (mem_compl.mpr hn)
    rw [RingHom.map_det] at hd
    let N := Matrix.of fun i j => a (extend f e i) j
    have hn' : IsUnit N := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    let y : Option I → ℚ := fun j => Option.elim j 1 x
    have hy : N.mulVec y = N.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      change (∑ j, a (extend f e i) j * y j) = 0
      rw [Fintype.sum_option]
      change a (extend f e i) none * 1 + (∑ j, a (extend f e i) (some j) * x j) = 0
      rw [mul_one, ← affine_eval]
      cases i with
      | none => exact hz
      | some i => exact heq i
    exact one_ne_zero (show (1 : ℚ) = 0 from
      congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hn' hy) none)
  · intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact heq i

def witness (a : E → Option I → ℚ) (S : Finset E) :=
  ∏ e ∈ Sᶜ, affine a e

omit [DecidableEq I] in
theorem independent (B : Finset (Finset E)) (a : E → Option I → ℚ)
    (hc : ∀ s : B, s.val.card = Fintype.card I)
    (hx : ∀ s : B, ∃ x : I → ℚ, ∀ e, eval x (affine a e) = 0 ↔ e ∈ s.val) :
    LinearIndependent ℚ (fun s : B => witness a s.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg s
  obtain ⟨x,hs⟩ := hx s
  have hn : eval x (witness a s.val) ≠ 0 := by
    rw [witness, map_prod]
    exact prod_ne_zero_iff.mpr fun e he hz => mem_compl.mp he ((hs e).mp hz)
  have hz : ∀ t : B, t ≠ s → eval x (witness a t.val) = 0 := by
    intro t ht
    have hns : ¬ s.val ⊆ t.val :=
      fun h => ht (Subtype.ext (eq_of_subset_of_card_le h ((hc t).trans (hc s).symm).le).symm)
    obtain ⟨e,he,het⟩ := not_subset.mp hns
    rw [witness, map_prod]
    exact prod_eq_zero (mem_compl.mpr het) ((hs e).mpr he)
  have h := congrArg (aeval x : MvPolynomial I ℚ →ₐ[ℚ] ℚ) hg
  simp only [map_sum, map_smul, aeval_eq_eval, smul_eq_mul, map_zero] at h
  rw [sum_eq_single s (fun t _ ht => by rw [hz t ht, mul_zero])
    (by simp)] at h
  exact (mul_eq_zero.mp h).resolve_right hn

omit [DecidableEq I] [Fintype E] in
theorem total (a : E → Option I → ℚ) (T : Finset E) :
    (∏ e ∈ T, affine a e).totalDegree ≤ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [prod_insert he, card_insert_of_notMem he, Nat.add_comm]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
    apply (totalDegree_add _ _).trans
    refine max_le (by simp) (totalDegree_finsetSum_le fun i _ => ?_)
    exact (totalDegree_mul _ _).trans (by simp)

omit [Fintype E] [DecidableEq E] in
theorem coord (A : E → I → Prop) (v : Params E I → ℚ) (e : E) (i : I) :
    degreeOf i (affine (coeffs A v) e) ≤ if A e i then 1 else 0 := by
  apply (degreeOf_add_le _ _ _).trans
  refine max_le (by simp) ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_))
  by_cases hij : i = j
  · subst j
    by_cases h : A e i
    · exact (degreeOf_C_mul_le _ _ _).trans (by simp [h])
    · simp [coeffs, entry, allowed, h]
  · exact (degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X_of_ne hij]; exact Nat.zero_le _)

def incidence (A : E → I → Prop) (i : I) := (univ.filter fun e => A e i).card

theorem cap (A : E → I → Prop) (v : Params E I → ℚ) (S : Finset E)
    (h : Matches A S) (i : I) :
    degreeOf i (witness (coeffs A v) S) < incidence A i := by
  refine lt_of_le_of_lt ((degreeOf_prod_le _ _ _).trans
    (sum_le_sum fun e _ => coord A v e i)) ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  obtain ⟨f,hf,ha⟩ := h
  apply card_lt_card
  refine (ssubset_iff_of_subset (filter_subset_filter _ (subset_univ _))).mpr
    ⟨f i, mem_filter.mpr ⟨mem_univ _,ha i⟩,fun ht => ?_⟩
  exact mem_compl.mp (mem_filter.mp ht).1 (hf ▸ mem_image_of_mem f (mem_univ i))

/-- Bounded exponent vectors with a total budget. -/
def box (b : I → ℕ) (D : ℕ) : Finset (∀ i, Fin (b i)) :=
  univ.filter fun j => ∑ i, (j i).val ≤ D

def mono (b : I → ℕ) (j : ∀ i, Fin (b i)) : MvPolynomial I ℚ :=
  monomial (Finsupp.equivFunOnFinite.symm fun i => (j i).val) 1

theorem dimension {B : Type} [Fintype B] (b : I → ℕ) (D : ℕ)
    (p : B → MvPolynomial I ℚ) (hli : LinearIndependent ℚ p)
    (ht : ∀ s, (p s).totalDegree ≤ D)
    (hd : ∀ s i, degreeOf i (p s) < b i) :
    Fintype.card B ≤ (box b D).card := by
  let q : box b D → MvPolynomial I ℚ := fun j => mono b j.val
  rw [← Fintype.card_coe]
  refine (linearIndependent_iff_card_le_finrank_span.mp hli).trans
    (le_trans ?_ (finrank_range_le_card (R := ℚ) q))
  have := Module.Finite.span_of_finite ℚ (Set.finite_range q)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  rw [(p s).as_sum]
  apply Submodule.sum_mem
  intro m hm
  let j : ∀ i, Fin (b i) := fun i => ⟨m i, lt_of_le_of_lt (monomial_le_degreeOf i hm) (hd s i)⟩
  have hj : j ∈ box b D := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := (le_totalDegree hm).trans (ht s)
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact h
  have hq : q ⟨j,hj⟩ = monomial m 1 := by
    unfold q mono
    change monomial (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite m)) _ = _
    rw [Equiv.symm_apply_apply]
  have hmem := Submodule.subset_span (R := ℚ) (s := Set.range q) (Set.mem_range_self (⟨j,hj⟩ : box b D))
  rw [hq] at hmem
  simpa only [smul_monomial, smul_eq_mul, mul_one] using
    (Submodule.smul_mem (Submodule.span ℚ (Set.range q)) ((p s).coeff m) hmem)

/-- Counts supports, even when they have several matchings. -/
theorem count (A : E → I → Prop) (B : Finset (Finset E))
    (hm : ∀ S ∈ B, Matches A S) (b : I → ℕ) (hb : ∀ i, incidence A i ≤ b i) :
    B.card ≤ (box b (Fintype.card E - Fintype.card I)).card := by
  choose f hf ha using fun s : B => hm s.val s.property
  obtain ⟨v,hv⟩ := specialize A f ha
  have hc : ∀ s : B, s.val.card = Fintype.card I := by
    intro s
    rw [← hf s, card_image_of_injective _ (f s).injective, card_univ]
  rw [← Fintype.card_coe]
  refine dimension _ _ (fun s : B => witness (coeffs A v) s.val)
    (independent B _ hc ?_) ?_ ?_
  · intro s
    obtain ⟨x,hx⟩ := separate A v (f s) (hv s)
    exact ⟨x, fun e => (hx e).trans (by rw [hf s])⟩
  · intro s
    exact (total _ s.valᶜ).trans (by rw [card_compl, hc])
  · intro s i
    exact (cap A v _ (hm _ s.property) i).trans_le (hb i)

omit [Fintype E] in
/-- The nonzero Leibniz term gives a matching for actual square minors. -/
theorem of_det {K : Type*} [Field K] (A : E → I → Prop) (a : E → I → K)
    (hs : ∀ e i, a e i ≠ 0 → A e i) (g : I ↪ E)
    (h : (Matrix.of fun i j => a (g i) j).det ≠ 0) : Matches A (univ.image g) := by
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ.toEmbedding.trans g, ?_, fun i => hs _ _ (prod_ne_zero_iff.mp
    (mul_ne_zero_iff.mp hσ).2 i (mem_univ i))⟩
  ext e
  simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply]
  exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩,fun ⟨i,hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

theorem tilt (b : I → ℕ) (D : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    ((box b D).card : ℝ) ≤ (∏ i, ∑ k : Fin (b i), z ^ k.val) / z ^ D := by
  apply (le_div_iff₀ (pow_pos hz D)).mpr
  rw [Fintype.prod_sum (fun i (k : Fin (b i)) => z ^ k.val)]
  calc
    _ = ∑ _j ∈ box b D, z ^ D := by simp
    _ ≤ ∑ j ∈ box b D, ∏ i, z ^ (j i).val := by
      apply sum_le_sum
      intro j hj
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hz.le hz' (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      prod_nonneg fun _ _ => pow_nonneg hz.le _

theorem tilt_exp (I : Type) [Fintype I] [DecidableEq I] (b D : ℕ) (hb : 0 < b)
    {m : ℝ} (hm : 0 < m) :
    ((box (fun _ : I => b) D).card : ℝ) ≤
      ((1 - Real.exp (-m)) / (1 - Real.exp (-m / b))) ^ Fintype.card I /
        Real.exp (-m / b) ^ D := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hz : Real.exp (-m / b) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hm) hb')
  have hp : Real.exp (-m / b) ^ b = Real.exp (-m) := by
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hb'.ne']
  have hg : (∑ k : Fin b, Real.exp (-m / b) ^ k.val) =
      (1 - Real.exp (-m)) / (1 - Real.exp (-m / b)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.exp (-m / b) ^ k), geom_sum_eq hz.ne, hp,
      ← neg_div_neg_eq, neg_sub, neg_sub]
  simpa only [hg, prod_const, card_univ] using
    tilt (fun _ : I => b) D (Real.exp_pos _) hz.le

omit [Fintype E] in
/-- The basis is supplied on its own subtype, without an ordering or a matching. -/
theorem of_independent {K : Type*} [Field K] (A : E → I → Prop) (a : E → I → K)
    (hs : ∀ e i, a e i ≠ 0 → A e i) (S : Finset E) (hc : S.card = Fintype.card I)
    (hli : LinearIndependent K (fun e : S => a e.val)) : Matches A S := by
  let u : I ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hc])
  let g : I ↪ E := u.toEmbedding.trans (Function.Embedding.subtype _)
  have he : univ.image g = S := by
    ext e
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (u i).property
    · intro h
      exact mem_image.mpr ⟨u.symm ⟨e,h⟩,mem_univ _,congrArg Subtype.val (u.apply_symm_apply ⟨e,h⟩)⟩
  have hu : IsUnit (Matrix.of fun i j => a (g i) j) :=
    Matrix.linearIndependent_row_iff_isUnit.mp (hli.comp u u.injective)
  exact he ▸ of_det A a hs g ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

abbrev Faces (V : Type) [Fintype V] (k : ℕ) := ↥((univ : Finset V).powersetCard k)
abbrev Rows {V : Type} [Fintype V] [DecidableEq V] (v : V) (d : ℕ) :=
  ↥((univ.erase v).powersetCard d)

variable {V : Type} [Fintype V] [DecidableEq V]

def contains (v : V) (d : ℕ) (e : Faces V (d+1)) (i : Rows v d) : Prop :=
  i.val ⊆ e.val

theorem extensions (v : V) (d : ℕ) (i : Rows v d) :
    incidence (contains v d) i = Fintype.card V - d := by
  have hi := (mem_powersetCard.mp i.property).2
  let t := (univ : Finset V).powersetCard (d+1)
  have h : (univ.filter fun e : Faces V (d+1) => contains v d e i).image Subtype.val =
      t.filter (i.val ⊆ ·) := by
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨f.property,(mem_filter.mp hf).2⟩
    · intro he
      obtain ⟨ht,hs⟩ := mem_filter.mp he
      exact mem_image.mpr ⟨⟨e,ht⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
  unfold incidence
  rw [← card_image_of_injective _ Subtype.val_injective, h]
  unfold t
  rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega), hi, card_univ]
  simp

theorem rows_card (v : V) (d : ℕ) :
    Fintype.card (Rows v d) = (Fintype.card V - 1).choose d := by
  unfold Rows
  rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ]

omit [DecidableEq V] in
theorem faces_card (V : Type) [Fintype V] (k : ℕ) :
    Fintype.card (Faces V k) = (Fintype.card V).choose k := by
  unfold Faces
  rw [Fintype.card_coe, card_powersetCard, card_univ]

def ridge (v : V) (d : ℕ) (i : Rows v d) : Faces V d :=
  ⟨i.val, mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp i.property).2⟩⟩

theorem avoids (v : V) (d : ℕ) (i : Rows v d) : v ∉ i.val :=
  fun h => (mem_erase.mp ((mem_powersetCard.mp i.property).1 h)).1 rfl

def starFacet (v : V) (d : ℕ) (i : Rows v d) : Faces V (d+1) :=
  ⟨insert v i.val, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem (avoids v d i), (mem_powersetCard.mp i.property).2]⟩⟩

theorem star_diag (v : V) (d : ℕ) (i j : Rows v d) :
    (ridge v d j).val ⊆ (starFacet v d i).val ↔ j = i := by
  constructor
  · intro h
    apply Subtype.ext
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_insert.mp (h hx) with rfl | hx'
      · exact (avoids _ _ j hx).elim
      · exact hx'
    · exact ((mem_powersetCard.mp i.property).2.trans (mem_powersetCard.mp j.property).2.symm).le
  · rintro rfl
    exact subset_insert _ _

/-- It suffices that the selected columns span the star columns on the full row set. -/
theorem match_of_star {K : Type*} [Field K] (v : V) (d : ℕ)
    (a : Faces V (d+1) → Faces V d → K)
    (hs : ∀ e i, a e i ≠ 0 ↔ i.val ⊆ e.val)
    (S : Finset (Faces V (d+1))) (hc : S.card = (Fintype.card V - 1).choose d)
    (hspan : ∀ i, a (starFacet v d i) ∈ Submodule.span K (Set.range fun e : S => a e.val)) :
    Matches (contains v d) S := by
  let P : (Faces V d → K) →ₗ[K] (Rows v d → K) :=
    { toFun := fun x i => x (ridge v d i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let u := fun e : S => P (a e.val)
  have ht : ⊤ ≤ Submodule.span K (Set.range u) := by
    rw [← (Pi.basisFun K (Rows v d)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hmap : Set.MapsTo P (Set.range fun e : S => a e.val) (Set.range u) := by
      rintro _ ⟨e,rfl⟩
      exact ⟨e,rfl⟩
    have hmem : P (a (starFacet v d i)) ∈ Submodule.span K (Set.range u) :=
      Submodule.mapsTo_span hmap (hspan i)
    let c := a (starFacet v d i) (ridge v d i)
    have hne : c ≠ 0 := (hs _ _).mpr ((star_diag _ _ _ _).mpr rfl)
    have he : Pi.basisFun K (Rows v d) i = c⁻¹ • P (a (starFacet v d i)) := by
      funext j
      rw [Pi.basisFun_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      change _ = c⁻¹ * a (starFacet v d i) (ridge v d j)
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left rfl]
        exact (inv_mul_cancel₀ hne).symm
      · have hz := not_ne_iff.mp (mt (hs _ _).mp (mt (star_diag v d i j).mp hj))
        simp [hj, hz]
    rw [he]
    exact Submodule.smul_mem _ _ hmem
  refine of_independent (contains v d) (fun e => P (a e))
    (fun e i => (hs e (ridge v d i)).mp) S (hc.trans (rows_card v d).symm) ?_
  exact linearIndependent_of_top_le_span_of_card_eq_finrank ht
    (by rw [Fintype.card_coe, Module.finrank_pi, hc, rows_card])

/-- Matchable sets of facets: at most as many as exponent vectors, and a tilted bound. -/
theorem simplex (v : V) (d : ℕ) (hd : d < Fintype.card V)
    (B : Finset (Finset (Faces V (d+1))))
    (hm : ∀ S ∈ B, Matches (contains v d) S) {m : ℝ} (hmpos : 0 < m) :
    let n := Fintype.card V
    let s := (n - 1).choose d
    let M := n.choose (d + 1)
    let b := n - d
    let J := box (fun _ : Rows v d => b) (M - s)
    B.card ≤ J.card ∧
      (J.card : ℝ) ≤ ((1 - Real.exp (-m)) / (1 - Real.exp (-m / b))) ^ s /
        Real.exp (-m / b) ^ (M - s) := by
  dsimp only
  constructor
  · have h := count (contains v d) B hm (fun _ => Fintype.card V - d)
      (fun i => (extensions v d i).le)
    rw [faces_card, rows_card] at h
    exact h
  · have h := tilt_exp (Rows v d) (Fintype.card V - d)
      ((Fintype.card V).choose (d+1) - (Fintype.card V - 1).choose d)
      (Nat.sub_pos_of_lt hd) hmpos
    rw [rows_card] at h
    exact h

/-- Full incidence matrices. Only the support, the size and spanning of the star matter. -/
theorem spanning (v : V) (d : ℕ) (hd : d < Fintype.card V)
    {K : Type*} [Field K] (a : Faces V (d+1) → Faces V d → K)
    (hs : ∀ e i, a e i ≠ 0 ↔ i.val ⊆ e.val)
    (B : Finset (Finset (Faces V (d+1))))
    (hc : ∀ S ∈ B, S.card = (Fintype.card V - 1).choose d)
    (hspan : ∀ S ∈ B, ∀ i, a (starFacet v d i) ∈
      Submodule.span K (Set.range fun e : S => a e.val))
    {m : ℝ} (hmpos : 0 < m) :
    let n := Fintype.card V
    let s := (n - 1).choose d
    let M := n.choose (d + 1)
    let b := n - d
    let J := box (fun _ : Rows v d => b) (M - s)
    B.card ≤ J.card ∧
      (J.card : ℝ) ≤ ((1 - Real.exp (-m)) / (1 - Real.exp (-m / b))) ^ s /
        Real.exp (-m / b) ^ (M - s) :=
  simplex v d hd B (fun S h => match_of_star v d a hs S (hc S h) (hspan S h)) hmpos

end HallCount
