/- Independent statement check for the joined rarity theorem. Audit file, not a new result.
   The paper's objects are defined here from scratch and matched with the definitions in the sources. -/
import Joined
import Cone
open Filter Finset HallCount
open scoped Classical
noncomputable section
namespace Audit

/-- Sign of the ridge t in the facet insert x t: alternating in the position of x. -/
def sgn {n : ℕ} (t : Finset (Fin n)) (x : Fin n) : ℚ := (-1) ^ (t.filter (· < x)).card

/-- Signed boundary matrix between sets of size k+1 and sets of size k. -/
def bd {n k : ℕ} (e : Faces (Fin n) (k+1)) (i : Faces (Fin n) k) : ℚ :=
  ∑ x : Fin n, if x ∉ i.val ∧ insert x i.val = e.val then sgn i.val x else 0

/-- H_d = 0 and H_{d-1} = 0 over ℚ for the full (d-1)-skeleton with facets S, written in coordinates. -/
def Hypertree {n d : ℕ} (S : Finset (Faces (Fin n) (d+1+1))) : Prop :=
  (∀ c : Faces (Fin n) (d+1+1) → ℚ, (∀ e ∉ S, c e = 0) → (∀ i, ∑ e, c e * bd e i = 0) → c = 0) ∧
  (∀ z : Faces (Fin n) (d+1) → ℚ, (∀ j, ∑ i, z i * bd i j = 0) →
    ∃ c : Faces (Fin n) (d+1+1) → ℚ, (∀ e ∉ S, c e = 0) ∧ ∀ i, z i = ∑ e, c e * bd e i)

lemma bd_eq {n k : ℕ} (e : Faces (Fin n) (k+1)) (i : Faces (Fin n) k) :
    bd e i = SignedSimplex.column ℚ k e i := by
  change _ = SignedSimplex.boundary ℚ (SignedSimplex.atom ℚ e.val) i.val
  rw [SignedSimplex.boundary, LinearMap.sum_apply, Finset.sum_apply, bd]
  refine sum_congr rfl fun x _ => ?_
  rw [SignedSimplex.del_apply]
  by_cases h : x ∈ i.val <;> simp [h, SignedSimplex.atom, sgn, SignedSimplex.signAt]

lemma cyc {n k : ℕ} (z : Faces (Fin n) (k+1) → ℚ) :
    z ∈ SignedSimplex.cycles ℚ (k+1) ↔ ∀ j : Faces (Fin n) k, ∑ i, z i * bd i j = 0 := by
  have key : ∀ t : Finset (Fin n), SignedSimplex.boundary ℚ (SignedSimplex.homogeneous ℚ (k+1) z) t =
      ∑ x, if x ∈ t then 0 else SignedSimplex.signAt ℚ t x *
        SignedSimplex.homogeneous ℚ (k+1) z (insert x t) := by
    intro t
    rw [SignedSimplex.boundary, LinearMap.sum_apply, Finset.sum_apply]; rfl
  have main : ∀ j : Faces (Fin n) k, ∑ i, z i * bd i j =
      SignedSimplex.boundary ℚ (SignedSimplex.homogeneous ℚ (k+1) z) j.val := by
    intro j
    rw [key]
    simp only [bd, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ j.val
    · simp [h]
    · have m : insert x j.val ∈ (univ : Finset (Fin n)).powersetCard (k+1) :=
        mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_insert_of_notMem h, (mem_powersetCard.mp j.2).2]⟩
      rw [sum_eq_single (⟨insert x j.val, m⟩ : Faces (Fin n) (k+1))]
      · simp only [h, not_false_eq_true, true_and, ite_true, ite_false]
        rw [SignedSimplex.homogeneous, dite_eq_left m, mul_comm]; rfl
      · intro i _ hi
        have : insert x j.val ≠ i.val := fun e => hi (Subtype.ext e.symm)
        simp [this]
      · intro hh; exact absurd (mem_univ _) hh
  rw [SignedSimplex.cycle_iff]
  constructor
  · intro h j; rw [main, h]; rfl
  · intro h
    funext t
    by_cases ht : t.card = k
    · have := h ⟨t, mem_powersetCard.mpr ⟨subset_univ _, ht⟩⟩
      rw [main] at this; exact this
    · rw [key]
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ t
      · simp [hx]
      · rw [ite_eq_right hx, SignedSimplex.homogeneous, dite_eq_right, mul_zero]
        intro m
        have := (mem_powersetCard.mp m).2
        rw [card_insert_of_notMem hx] at this
        omega

theorem hypertree_iff {n d : ℕ} (S : Finset (Faces (Fin n) (d+1+1))) :
    Hypertree S ↔ SignedSimplex.IsTree ℚ (d+1) S := by
  have col : ∀ (c : Faces (Fin n) (d+1+1) → ℚ), (∀ e ∉ S, c e = 0) → ∀ i,
      ∑ e, c e * bd e i = (∑ e : S, c e.val • SignedSimplex.column ℚ (d+1) e.val) i := by
    intro c hc i
    rw [Finset.sum_apply, ← sum_subset (subset_univ S) (fun e _ he => by rw [hc e he, zero_mul]),
      ← sum_coe_sort S]
    exact sum_congr rfl fun e _ => by rw [bd_eq]; rfl
  let ext : (S → ℚ) → Faces (Fin n) (d+1+1) → ℚ := fun g e => if h : e ∈ S then g ⟨e,h⟩ else 0
  have ext0 : ∀ g, ∀ e ∉ S, ext g e = 0 := fun g e he => by simp [ext, he]
  have extS : ∀ g (e : S), ext g e.val = g e := fun g e => by simp [ext]
  unfold Hypertree SignedSimplex.IsTree
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Fintype.linearIndependent_iff.mpr fun g hg e => ?_, le_antisymm ?_ fun z hz => ?_⟩
    · have := h1 (ext g) (ext0 g) fun i => by
        rw [col _ (ext0 g)]; simp only [extS]; rw [hg]; rfl
      rw [← extS g e, this]; rfl
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, rfl⟩; exact SignedSimplex.column_cycle ℚ _ _
    · obtain ⟨c, c0, hc⟩ := h2 z ((cyc z).mp hz)
      have : z = ∑ e : S, c e.val • SignedSimplex.column ℚ (d+1) e.val :=
        funext fun i => by rw [hc, col c c0]
      rw [this]
      exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  · rintro ⟨h1, h2⟩
    constructor
    · intro c c0 h
      funext e
      by_cases he : e ∈ S
      · exact Fintype.linearIndependent_iff.mp h1 (fun e => c e.val)
          (funext fun i => by rw [← col c c0]; exact h i) ⟨e, he⟩
      · exact c0 e he
    · intro z hz
      have := (cyc z).mpr hz
      rw [← h2] at this
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp this
      refine ⟨ext g, ext0 g, fun i => ?_⟩
      rw [col _ (ext0 g)]; simp only [extS]; rw [hg]

/-- Removal of all facets, one at a time, each through a ridge of current degree exactly one. -/
inductive Clears {n : ℕ} (d : ℕ) : Finset (Finset (Fin n)) → Prop
  | done : Clears d ∅
  | remove {B : Finset (Finset (Fin n))} (r e : Finset (Fin n)) (size : r.card = d)
      (unique : B.filter (r ⊆ ·) = {e}) (rest : Clears d (B \ {e})) : Clears d B

theorem clears_iff {n d : ℕ} (B : Finset (Finset (Fin n))) : Clears d B ↔ Rarity.Collapses d B := by
  constructor
  · intro h
    induction h with
    | done => exact .empty
    | @remove B r e size unique _ ih =>
      have he : e ∈ B.filter (r ⊆ ·) := by rw [unique]; exact mem_singleton_self e
      rw [sdiff_singleton_eq_erase] at ih
      exact .step (mem_filter.mp he).1 (mem_filter.mp he).2 size
        (fun f hf hr => mem_singleton.mp (unique ▸ mem_filter.mpr ⟨hf, hr⟩)) ih
  · intro h
    induction h with
    | empty => exact .done
    | @step B e r he hr hc free _ ih =>
      refine .remove r e hc (eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨he, hr⟩, fun f hf =>
        free f (mem_filter.mp hf).1 (mem_filter.mp hf).2⟩) ?_
      rwa [sdiff_singleton_eq_erase]

/-- T and C of the paper in dimension d+1. -/
def T (n d : ℕ) : ℕ := (univ.filter fun S : Finset (Faces (Fin n) (d+1+1)) => Hypertree S).card
def C (n d : ℕ) : ℕ := (univ.filter fun S : Finset (Faces (Fin n) (d+1+1)) =>
  Hypertree S ∧ Clears (d+1) (S.image Subtype.val)).card

lemma T_eq (n d : ℕ) : T n d = Rarity.treeCount n (d+1) := by
  unfold T Rarity.treeCount SignedSimplex.trees
  congr 1; ext S; simp [hypertree_iff]
lemma C_eq (n d : ℕ) : C n d = (Rarity.collapsibleTrees n (d+1)).card := by
  unfold C Rarity.collapsibleTrees SignedSimplex.trees
  congr 1; ext S
  simp [hypertree_iff, clears_iff, map_eq_image]

/-- The printed second conclusion for dimension d+1 ≥ 2: limsup s⁻¹ log (C/T) ≤ -γ. Both counts are positive
for n ≥ 1, so the logarithm is not a junk value. -/
theorem printed (d : ℕ) (hd : 2 ≤ d+1) :
    (∀ n, 1 ≤ n → 0 < C n d ∧ C n d ≤ T n d) ∧
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / ((n-1).choose (d+1) : ℝ)) * Real.log ((C n d : ℝ) / T n d) ≤
        -((3/2 * Real.log 3 - 13/9) * (2/9)^(d+1)) + ε := by
  have pos : ∀ n, 1 ≤ n → 0 < C n d ∧ C n d ≤ T n d := fun n hn =>
    ⟨C_eq n d ▸ Rarity.collapsible_pos hn (d+1),
     card_le_card fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.1⟩⟩
  refine ⟨pos, fun ε hε => ?_⟩
  filter_upwards [Rarity.linial_peled hd hε, eventually_ge_atTop (d+2)] with n h hn
  obtain ⟨c0, ct⟩ := pos n (by omega)
  have t0 : (0:ℝ) < T n d := by exact_mod_cast c0.trans_le ct
  have c0' : (0:ℝ) < C n d := by exact_mod_cast c0
  have s0 : (0:ℝ) < ((n-1).choose (d+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d+1 ≤ n-1)
  rw [← C_eq, ← T_eq] at h
  have l := Real.log_le_log (div_pos c0' t0) ((div_le_iff₀ t0).mpr h)
  rw [Real.log_exp] at l
  rw [one_div, inv_mul_le_iff₀ s0]
  refine l.trans (le_of_eq ?_)
  unfold Rarity.slots Rarity.gamma
  ring

/-- The printed corollary: probability at most exp(-Ω(n^d)). -/
theorem power (d : ℕ) (hd : 2 ≤ d+1) : ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    (C n d : ℝ) / T n d ≤ Real.exp (-(c * (n:ℝ)^(d+1))) := by
  obtain ⟨c, hc, h⟩ := Rarity.linial_peled_power hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h hn
  obtain ⟨c0, ct⟩ := (printed d hd).1 n hn
  have t0 : (0:ℝ) < T n d := by exact_mod_cast c0.trans_le ct
  rw [← C_eq, ← T_eq] at h
  exact (div_le_iff₀ t0).mpr h

/-- Linial--Peled Conjecture 1.3 as printed: |C|/|T| → 0. -/
theorem conjecture (d : ℕ) (hd : 2 ≤ d+1) :
    Tendsto (fun n => (C n d : ℝ) / T n d) atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := power d hd
  have e : Tendsto (fun n : ℕ => Real.exp (-(c * (n:ℝ)^(d+1)))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop (Nat.succ_ne_zero d)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  exact squeeze_zero' (Eventually.of_forall fun n => by positivity) h e

/-- The constant I_a is an attained maximum over m > 0. -/
theorem cost (d : ℕ) (hd : 2 ≤ d) : IsGreatest
    ((fun m : ℝ => Real.log (m / (1 - Real.exp (-m))) - m / ((d:ℝ)+1)) '' Set.Ioi 0) (Rarity.treeCost d) := by
  have : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨l, l0, -, all, sup, -⟩ := Rarity.optimizer (a := (d:ℝ)+1) (by linarith)
  unfold Rarity.treeCost; rw [sup]
  exact ⟨⟨l, l0, rfl⟩, by rintro _ ⟨m, hm, rfl⟩; exact all m hm⟩

end Audit
#print axioms Audit.hypertree_iff
#print axioms Audit.clears_iff
#print axioms Audit.printed
#print axioms Audit.power
#print axioms Audit.conjecture
#print axioms Audit.cost
#print axioms Rarity.linial_peled
#print axioms Rarity.linial_peled_power
#print axioms Dense.treeLower
