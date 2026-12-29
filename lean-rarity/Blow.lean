/- SPDX-License-Identifier: Apache-2.0 -/
import Repair
import Tpl

/-! Vertices with labels. Ridges with different labels take the law of their set of labels. -/
noncomputable section
namespace Rarity.Rate
open Finset Real Rarity.Low
open scoped Classical
variable {N k d : ℕ}

/-- The label of a vertex. -/
def lab (hk : 0 < k) (y : Fin N) : Fin k := ⟨y.val % k, Nat.mod_lt _ hk⟩

/-- Different labels. -/
def Inj (hk : 0 < k) (e : Finset (Fin N)) : Prop := Set.InjOn (lab hk) (e : Set (Fin N))

/-- The labels of a ridge. -/
def im (hk : 0 < k) [Nonempty (Collapse.Ridge (Fin k) d)] (e : Collapse.Ridge (Fin N) d) :
    Collapse.Ridge (Fin k) d :=
  if h : Inj hk e.val then ⟨e.val.image (lab hk), mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_image_of_injOn h, (mem_powersetCard.mp e.2).2]⟩⟩ else Classical.arbitrary _

variable (hk : 0 < k) [Nonempty (Collapse.Ridge (Fin k) d)]

lemma im_val {e : Collapse.Ridge (Fin N) d} (h : Inj hk e.val) :
    (im hk e).val = e.val.image (lab hk) := by rw [im, dite_eq_left h]

lemma exr_inj {e : Collapse.Ridge (Fin N) d} (h : Inj hk e.val) {v y : Fin N} (hv : v ∈ e.val)
    (hy : lab hk y ∉ (im hk e).val) : y ∉ e.val ∧ Inj hk (exr e v y).val ∧
      im hk (exr e v y) = exr (im hk e) (lab hk v) (lab hk y) := by
  rw [im_val hk h] at hy
  have ye : y ∉ e.val := fun hh => hy (mem_image_of_mem _ hh)
  have ij : Inj hk (exr e v y).val := by
    rw [exr_val hv ye]
    intro a ha b hb hab
    rcases mem_insert.mp (mem_coe.mp ha) with h1 | h1 <;>
      rcases mem_insert.mp (mem_coe.mp hb) with h2 | h2
    · rw [h1, h2]
    · subst h1
      exact absurd (mem_image.mpr ⟨b, (mem_erase.mp h2).2, hab.symm⟩) hy
    · subst h2
      exact absurd (mem_image.mpr ⟨a, (mem_erase.mp h1).2, hab⟩) hy
    · exact h (mem_erase.mp h1).2 (mem_erase.mp h2).2 hab
  refine ⟨ye, ij, Subtype.ext ?_⟩
  have hv' : lab hk v ∈ (im hk e).val := by rw [im_val hk h]; exact mem_image_of_mem _ hv
  have hy' : lab hk y ∉ (im hk e).val := by rwa [im_val hk h]
  rw [im_val hk ij, exr_val hv ye, exr_val hv' hy', im_val hk h, ex, ex, image_insert]
  congr 1
  ext x
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    exact ⟨fun hh => h1 (h h2 hv hh), a, h2, rfl⟩
  · rintro ⟨h1, a, h2, rfl⟩
    exact ⟨a, ⟨fun hh => h1 (by rw [hh]), h2⟩, rfl⟩

/-- Vertices of one label outside the hub. -/
lemma class_ge (m : ℕ) (j : Fin k) : ((N : ℝ) - m) / k - 1 ≤
    ((univ.filter fun y : Fin N => m ≤ y.val ∧ lab hk y = j).card : ℝ) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  rcases Nat.lt_or_ge N m with h | h
  · refine le_trans ?_ (Nat.cast_nonneg _)
    have : (N : ℝ) - m ≤ 0 := by linarith [show (N : ℝ) ≤ m from by exact_mod_cast h.le]
    linarith [div_nonpos_of_nonpos_of_nonneg this k0.le]
  -- one vertex in every full block of `k` vertices after the hub
  let r := (N - m) / k
  have hr : r * k ≤ N - m := Nat.div_mul_le_self _ _
  let c := (j.val + k - m % k) % k
  have hc : c < k := Nat.mod_lt _ hk
  have hcj : (m + c) % k = j.val := by
    have hm := Nat.mod_lt m hk
    have hj := j.2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have e : m + (j.val + k - m % k) = j.val + k * (m / k + 1) := by
      have := Nat.div_add_mod m k
      rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have lt : ∀ i < r, m + c + k * i < N := by
    intro i hi
    have : k * (i + 1) ≤ k * r := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, mul_comm k r] at this; omega
  have cr : r ≤ (univ.filter fun y : Fin N => m ≤ y.val ∧ lab hk y = j).card := by
    have := card_le_card_of_injOn (s := (univ : Finset (Fin r)))
      (t := univ.filter fun y : Fin N => m ≤ y.val ∧ lab hk y = j)
      (fun i => ⟨m + c + k * i.val, lt i.val i.2⟩) (fun i _ => by
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, Fin.ext ?_⟩)
        change (m + c + k * i.val) % k = _
        rw [Nat.add_mul_mod_self_left, hcj]) (fun a _ b _ hab => by
        have := congrArg Fin.val hab
        dsimp only at this
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk (by omega)))
    simpa using this
  have : ((N : ℝ) - m) / k - 1 ≤ r := by
    rw [sub_le_iff_le_add, div_le_iff₀ k0]
    have := Nat.lt_div_mul_add (a := N - m) hk
    have h2 : ((N - m : ℕ) : ℝ) ≤ ((r * k + k : ℕ) : ℝ) := by exact_mod_cast this.le
    rw [Nat.cast_sub h] at h2; push_cast at h2; linarith
  exact this.trans (by exact_mod_cast cr)

/-- The vertices which may complete `e`. -/
def cand (m : ℕ) (e : Collapse.Ridge (Fin N) d) : Finset (Fin N) :=
  univ.filter fun y => m ≤ y.val ∧ lab hk y ∉ (im hk e).val

/-- The mean number of vertices whose exchanged ridges come before `s`. -/
lemma mean_ge {L T : ℕ} (t : Tpl k d L T) (m : ℕ) {e : Collapse.Ridge (Fin N) d}
    (h : Inj hk e.val) (s : ℕ) : ((N : ℝ) - m - k) * t.q (im hk e) s ≤
      ∑ y ∈ cand hk m e, ∏ v ∈ e.val, t.before (im hk (exr e v y)) s := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  let f : Fin k → ℝ := fun j => ∏ u ∈ (im hk e).val, t.before (exr (im hk e) u j) s
  have f0 : ∀ j, 0 ≤ f j := fun j => prod_nonneg fun u _ => t.before_nonneg _ _
  have e1 : ∀ y ∈ cand hk m e, ∏ v ∈ e.val, t.before (im hk (exr e v y)) s = f (lab hk y) := by
    intro y hy
    have hy := (mem_filter.mp hy).2.2
    simp only [f]
    rw [im_val hk h, prod_image h]
    exact prod_congr rfl fun v hv => by rw [(exr_inj hk h hv hy).2.2]
  rw [sum_congr rfl e1, ← sum_fiberwise_of_maps_to (s := cand hk m e)
    (t := univ.filter (· ∉ (im hk e).val)) (g := lab hk)
    fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.2⟩]
  have e2 : ((N : ℝ) - m - k) * t.q (im hk e) s =
      ∑ j ∈ univ.filter (· ∉ (im hk e).val), (((N : ℝ) - m) / k - 1) * f j := by
    rw [Tpl.q, ← mul_sum]; field_simp; rfl
  rw [e2]
  refine sum_le_sum fun j hj => ?_
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((class_ge hk m j).trans (le_of_eq ?_)) (f0 j)
  congr 2
  ext y
  simp only [cand, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, b⟩; exact ⟨⟨a, by rw [b]; exact (mem_filter.mp hj).2⟩, b⟩
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩

/-- The exchanged ridges for one vertex. -/
def ring (e : Collapse.Ridge (Fin N) d) (y : Fin N) : Finset (Collapse.Ridge (Fin N) d) :=
  e.val.image fun v => exr e v y

lemma exr_injOn {e : Collapse.Ridge (Fin N) d} {y : Fin N} (hy : y ∉ e.val) :
    Set.InjOn (fun v => exr e v y) e.val := by
  intro v hv w hw h
  by_contra ne
  have a := (exr_back hv hy).2.1
  dsimp only at h
  rw [h, exr_val hw hy] at a
  exact a (mem_insert_of_mem (mem_erase.mpr ⟨ne, hv⟩))

lemma ring_disjoint (e : Collapse.Ridge (Fin N) d) (I : Finset (Fin N)) (hI : ∀ y ∈ I, y ∉ e.val) :
    (I : Set (Fin N)).PairwiseDisjoint (ring e) := by
  intro y hy z hz ne
  rw [Function.onFun, disjoint_left]
  intro f hf hg
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hf
  obtain ⟨w, hw, h⟩ := mem_image.mp hg
  have a := (exr_back hv (hI y hy)).1
  rw [← h, exr_val hw (hI z hz)] at a
  rcases mem_insert.mp a with h1 | h1
  · exact ne h1
  · exact hI y hy (mem_erase.mp h1).2

/-- **Few codes lack vertices.** -/
theorem tail {L T b m : ℕ} (t : Tpl k d L T) (hN : 0 < N)
    {P : Collapse.Ridge (Fin N) d → Fin b × Fin T → ℝ}
    (h0 : ∀ e x, 0 ≤ P e x) (h1 : ∀ e, ∑ x, P e x = 1)
    (hP : ∀ e : Collapse.Ridge (Fin N) d, m ≤ low e.val → Inj hk e.val →
      ∀ s, ∑ j, P e (j, s) = ∑ β, t.p (im hk e) (β, s))
    {e : Collapse.Ridge (Fin N) d} (hm : m ≤ low e.val) (h : Inj hk e.val) (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ x ∈ univ.filter (fun x : Collapse.Ridge (Fin N) d → Fin b × Fin T =>
      (((cand hk m e).filter fun y => ∀ f ∈ ring e y, (x f).2.val < s).card : ℝ) ≤
        ((N : ℝ) - m - k) * t.q (im hk e) s - δ * N), joint P x ≤ exp (-(δ ^ 2 * N / 2)) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have out : ∀ y ∈ cand hk m e, y ∉ e.val := by
    intro y hy hh
    refine (mem_filter.mp hy).2.2 ?_
    rw [im_val hk h]; exact mem_image_of_mem _ hh
  have bef : ∀ f : Collapse.Ridge (Fin N) d, m ≤ low f.val → Inj hk f.val →
      ∑ x, (if x.2.val < s then P f x else 0) = t.before (im hk f) s := by
    intro f a b
    have sw : ∀ {A : Type} [Fintype A] (F : A × Fin T → ℝ),
        ∑ x, (if x.2.val < s then F x else 0) = ∑ u : Fin T, if u.val < s then ∑ a, F (a, u) else 0 := by
      intro A _ F
      rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun u _ => ?_
      split <;> simp [*]
    rw [Tpl.before, sw, sw]
    exact sum_congr rfl fun u _ => by rw [hP f a b u]
  have lo := lower_tail h0 h1 (cand hk m e) (ring e) (ring_disjoint e _ out)
    (fun _ x => x.2.val < s) (k := ((N : ℝ) - m - k) * t.q (im hk e) s - δ * N) (D := δ * N)
    (N := N) (by positivity) N0
    (by exact_mod_cast (card_le_univ _).trans (le_of_eq (Fintype.card_fin N))) (by
      rw [sub_add_cancel]
      refine (mean_ge hk t m h s).trans (le_of_eq (sum_congr rfl fun y hy => ?_))
      rw [ring, prod_image (exr_injOn (out y hy))]
      refine prod_congr rfl fun v hv => (bef _ ?_ ?_).symm
      · rw [exr_val hv (out y hy)]
        obtain ⟨u, hu, hl⟩ := low_mem (e := ex e.val v y) ⟨y, mem_insert_self _ _⟩
        rw [← hl]
        rcases mem_insert.mp hu with rfl | hu
        · exact (mem_filter.mp hy).2.1
        · exact hm.trans (low_le (mem_erase.mp hu).2)
      · exact (exr_inj hk h hv (mem_filter.mp hy).2.2).2.1)
  refine lo.trans (le_of_eq ?_)
  congr 1
  field_simp

end Rarity.Rate
