/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! Many edge-disjoint triangles in a linear order give a cubic number of
triangles which consist of a chord, a later side at its first end and a side. -/
noncomputable section
namespace Greedy.Dense
open Finset SimpleGraph SzemerediRegularity
open scoped Classical

lemma early (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (#{k ∈ S | (#{i ∈ S | i < k} : ℝ) < t} : ℝ) ≤ t + 1 := by
  set A := {k ∈ S | (#{i ∈ S | i < k} : ℝ) < t} with hA
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h]; simp; linarith
  have ha := A.max'_mem h
  have sub : A.erase (A.max' h) ⊆ {i ∈ S | i < A.max' h} := by
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_le_of_ne (A.le_max' i hi) ne⟩
  have c := card_le_card sub
  rw [card_erase_of_mem ha] at c
  have lt := (mem_filter.mp ha).2
  have c' : (#A : ℝ) ≤ #{i ∈ S | i < A.max' h} + 1 := by exact_mod_cast (by omega)
  linarith

lemma late (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (#{k ∈ S | (#{i ∈ S | k < i} : ℝ) < t} : ℝ) ≤ t + 1 := by
  set A := {k ∈ S | (#{i ∈ S | k < i} : ℝ) < t} with hA
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h]; simp; linarith
  have ha := A.min'_mem h
  have sub : A.erase (A.min' h) ⊆ {i ∈ S | A.min' h < i} := by
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_le_of_ne (A.min'_le i hi) ne.symm⟩
  have c := card_le_card sub
  rw [card_erase_of_mem ha] at c
  have lt := (mem_filter.mp ha).2
  have c' : (#A : ℝ) ≤ #{i ∈ S | A.min' h < i} + 1 := by exact_mod_cast (by omega)
  linarith

variable {X : Type} [Fintype X] {m : ℕ} {x y z : ℕ → X}

/-- The sides opposite to x. -/
def Side (m : ℕ) (y z : ℕ → X) (v w : X) :=
  ∃ k < m, (v = y k ∧ w = z k) ∨ (v = z k ∧ w = y k)

def sides (m : ℕ) (y z : ℕ → X) : SimpleGraph X where
  Adj v w := v ≠ w ∧ Side m y z v w
  symm := ⟨fun _ _ ⟨n,k,hk,h⟩ => ⟨n.symm,k,hk,by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def hits (m : ℕ) (x y z : ℕ → X) : Finset (X × X × X) :=
  univ.filter fun p => ∃ i j, i < j ∧ j < m ∧ x i = p.1 ∧ x j = p.1 ∧
    y i = p.2.1 ∧ z j = p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ Side m y z p.2.1 p.2.2

/-- Hypotheses: no pair is used twice. -/
structure Once (m : ℕ) (x y z : ℕ → X) : Prop where
  ne : ∀ k < m, y k ≠ z k
  xy : ∀ i < m, ∀ j < m, x i = x j → y i = y j → i = j
  xz : ∀ i < m, ∀ j < m, x i = x j → z i = z j → i = j
  yz : ∀ i < m, ∀ j < m, s(y i,z i) = s(y j,z j) → i = j

/-- Count the discarded indices, over all x and all cells. -/
lemma trim (P : Finpartition (univ : Finset X)) (x v : ℕ → X) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (Q : Finset ℕ → ℕ → ℝ → Prop)
    (hQ : ∀ S t, 0 ≤ t → (#{k ∈ S | Q S k t} : ℝ) ≤ t + 1) :
    (#{k ∈ range m | ∃ U ∈ P.parts, v k ∈ U ∧
      Q {i ∈ range m | x i = x k ∧ v i ∈ U} k (#U * ε)} : ℝ)
      ≤ Fintype.card X * (Fintype.card X * ε + #P.parts) := by
  let S (u : X) (U : Finset X) := {i ∈ range m | x i = u ∧ v i ∈ U}
  let W (u : X) := P.parts.biUnion fun U => {k ∈ S u U | Q (S u U) k (#U * ε)}
  have sub : {k ∈ range m | ∃ U ∈ P.parts, v k ∈ U ∧
      Q {i ∈ range m | x i = x k ∧ v i ∈ U} k (#U * ε)} ⊆ univ.biUnion W := by
    intro k hk
    obtain ⟨hm,U,hU,hv,hq⟩ := mem_filter.mp hk
    exact mem_biUnion.mpr ⟨x k,mem_univ _,mem_biUnion.mpr ⟨U,hU,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hm,rfl,hv⟩,hq⟩⟩⟩
  have one (u : X) : (#(W u) : ℝ) ≤ Fintype.card X * ε + #P.parts := by
    calc (#(W u) : ℝ) ≤ ∑ U ∈ P.parts, (#{k ∈ S u U | Q (S u U) k (#U * ε)} : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ U ∈ P.parts, ((#U : ℝ) * ε + 1) :=
          sum_le_sum fun U _ => hQ _ _ (by positivity)
      _ = _ := by
          rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,P.sum_card_parts]
          simp
  calc _ ≤ (#(univ.biUnion W) : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ ∑ u, (#(W u) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _u : X, ((Fintype.card X : ℝ) * ε + #P.parts) := sum_le_sum fun u _ => one u
    _ = _ := by simp [mul_add]

lemma cell {P : Finpartition (univ : Finset X)} (eq : P.IsEquipartition) {M : ℝ}
    (hM : (#P.parts : ℝ) ≤ M) {U : Finset X} (hU : U ∈ P.parts) :
    (Fintype.card X : ℝ) / (2 * M) ≤ #U := by
  have pos : 0 < #P.parts := card_pos.mpr ⟨_,hU⟩
  have le : #P.parts ≤ Fintype.card X := P.card_parts_le_card
  have av : Fintype.card X / #P.parts ≤ #U := eq.average_le_card_part hU
  have one : 1 ≤ Fintype.card X / #P.parts := (Nat.one_le_div_iff pos).mpr le
  have lt := Nat.lt_mul_div_succ (Fintype.card X) pos
  have b : Fintype.card X ≤ 2 * #P.parts * #U := by nlinarith
  have b' : (Fintype.card X : ℝ) ≤ 2 * #P.parts * #U := by exact_mod_cast b
  have posM : 0 < M := lt_of_lt_of_le (by exact_mod_cast pos) hM
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg #U : (0:ℝ) ≤ #U)]

/-- One good index gives quadratically many hits with the same x. -/
lemma local_hits (o : Once m x y z) {ε : ℝ} (hε : 0 < ε) {U V : Finset X} {k : ℕ} 
    (uni : (sides m y z).IsUniform (ε/8) U V) (den : ε/4 ≤ (sides m y z).edgeDensity U V)
    (hy : (#U : ℝ) * (ε/8) ≤ #{i ∈ range m | (x i = x k ∧ y i ∈ U) ∧ i < k})
    (hz : (#V : ℝ) * (ε/8) ≤ #{i ∈ range m | (x i = x k ∧ z i ∈ V) ∧ k < i}) :
    (ε/8)^3 * #U * #V ≤ #{p ∈ hits m x y z | p.1 = x k} := by
  set I := {i ∈ range m | (x i = x k ∧ y i ∈ U) ∧ i < k}
  set J := {i ∈ range m | (x i = x k ∧ z i ∈ V) ∧ k < i}
  have cy : #(I.image y) = #I := card_image_of_injOn fun i hi j hj h => by
    have hi := mem_filter.mp hi; have hj := mem_filter.mp hj
    exact o.xy i (mem_range.mp hi.1) j (mem_range.mp hj.1) (hi.2.1.1.trans hj.2.1.1.symm) h
  have cz : #(J.image z) = #J := card_image_of_injOn fun i hi j hj h => by
    have hi := mem_filter.mp hi; have hj := mem_filter.mp hj
    exact o.xz i (mem_range.mp hi.1) j (mem_range.mp hj.1) (hi.2.1.1.trans hj.2.1.1.symm) h
  have sy : I.image y ⊆ U := image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2.1.2
  have sz : J.image z ⊆ V := image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2.1.2
  have near := uni sy sz (by rwa [cy]) (by rwa [cz])
  have dens : ε/8 ≤ ((sides m y z).edgeDensity (I.image y) (J.image z) : ℝ) := by
    have := (abs_lt.mp near).1
    linarith
  have count : (ε/8) * (#I * #J) ≤ (#((sides m y z).interedges (I.image y) (J.image z)) : ℝ) := by
    by_cases h0 : (#I : ℝ) * #J = 0
    · rw [h0,mul_zero]; positivity
    have pos : (0:ℝ) < #I * #J := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [SimpleGraph.edgeDensity_def] at dens
    push_cast at dens
    rw [cy,cz,le_div_iff₀ pos] at dens
    exact dens
  have inj : #((sides m y z).interedges (I.image y) (J.image z)) ≤
      #{p ∈ hits m x y z | p.1 = x k} := by
    refine card_le_card_of_injOn (fun p => (x k,p)) ?_ (fun p _ q _ h => (Prod.ext_iff.mp h).2)
    rintro ⟨v,w⟩ hp
    obtain ⟨hv,hw,ne,side⟩ := (SimpleGraph.mem_interedges_iff _).mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have hi := mem_filter.mp hi; have hj := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,j,hi.2.2.trans hj.2.2,
      mem_range.mp hj.1,hi.2.1.1,hj.2.1.1,rfl,rfl,ne,side⟩,rfl⟩
  calc (ε/8)^3 * #U * #V = (ε/8) * ((#U * (ε/8)) * (#V * (ε/8))) := by ring
    _ ≤ (ε/8) * (#I * #J) := by gcongr
    _ ≤ _ := count
    _ ≤ _ := by exact_mod_cast inj

theorem dense {η : ℝ} (hη : 0 < η) : ∃ c > (0:ℝ), ∃ N : ℕ,
    ∀ (X : Type) [Fintype X] (m : ℕ) (x y z : ℕ → X), N ≤ Fintype.card X →
      Once m x y z → η * (Fintype.card X)^2 ≤ m →
      c * (Fintype.card X)^3 ≤ #(hits m x y z) := by
  set ε := η/4 with eε
  have hε : 0 < ε := by positivity
  set l := ⌈4/ε⌉₊
  set M : ℝ := (bound (ε/8) l : ℝ) with eM
  have posM : 0 < M := by rw [eM]; exact_mod_cast bound_pos (ε/8) l
  refine ⟨(η/2) * ((ε/8)^3 / (2*M)^2),by positivity,max (l+1) ⌈16*M/η⌉₊,?_⟩
  intro X _ m x y z hN o hm
  have hl : l ≤ Fintype.card X := by have := le_max_left (l+1) ⌈16*M/η⌉₊; omega
  have pos : 0 < Fintype.card X := by have := le_max_left (l+1) ⌈16*M/η⌉₊; omega
  have : Nonempty X := Fintype.card_pos_iff.mp pos
  have big : 16*M ≤ η * Fintype.card X := by
    have h : (⌈16*M/η⌉₊ : ℝ) ≤ Fintype.card X := by exact_mod_cast (le_max_right _ _).trans hN
    have := (Nat.le_ceil (16*M/η)).trans h
    rw [div_le_iff₀ hη] at this
    linarith
  set n : ℝ := (Fintype.card X : ℝ) with en
  have posn : 0 < n := by rw [en]; exact_mod_cast pos
  let G := sides m y z
  obtain ⟨P,eq,lo,hi,uni⟩ := szemeredi_regularity G (by positivity : 0 < ε/8) hl
  have hi' : (#P.parts : ℝ) ≤ M := by rw [eM]; exact_mod_cast hi
  have lost := G.regularityReduced_edges_card_aux hε eq uni
    ((Nat.le_ceil _).trans (by exact_mod_cast lo))
  let G' := G.regularityReduced P (ε/8) (ε/4)
  let Bad₁ := {k ∈ range m | ¬ G'.Adj (y k) (z k)}
  let Bad₂ := {k ∈ range m | ∃ U ∈ P.parts, y k ∈ U ∧
    (#{j ∈ {i ∈ range m | x i = x k ∧ y i ∈ U} | j < k} : ℝ) < #U * (ε/8)}
  let Bad₃ := {k ∈ range m | ∃ U ∈ P.parts, z k ∈ U ∧
    (#{j ∈ {i ∈ range m | x i = x k ∧ z i ∈ U} | k < j} : ℝ) < #U * (ε/8)}
  let C := range m \ (Bad₁ ∪ Bad₂ ∪ Bad₃)
  have adj (k : ℕ) (hk : k < m) : G.Adj (y k) (z k) := ⟨o.ne k hk,k,hk,Or.inl ⟨rfl,rfl⟩⟩
  have b₁ : (#Bad₁ : ℝ) ≤ ε * n^2 := by
    have le : G' ≤ G := regularityReduced_le
    have c : #Bad₁ ≤ #(G.edgeFinset \ G'.edgeFinset) := by
      refine card_le_card_of_injOn (fun k => s(y k,z k)) ?_ ?_
      · intro k hk
        have hk := mem_filter.mp hk
        have h1 := adj k (mem_range.mp hk.1)
        have h2 := hk.2
        simp only [coe_sdiff,Set.mem_sdiff,mem_coe,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
        exact ⟨h1,h2⟩
      · intro i hi j hj h
        exact o.yz i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) h
    have sub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono le
    have c' : (#Bad₁ : ℝ) ≤ #G.edgeFinset - #G'.edgeFinset := by
      rw [← cast_card_sdiff sub]; exact_mod_cast c
    push_cast at lost
    linarith
  have b₂ : (#Bad₂ : ℝ) ≤ n * (n * (ε/8) + M) :=
    (trim P x y m (by positivity) (fun S k t => (#{i ∈ S | i < k} : ℝ) < t)
      (fun S t ht => early S ht)).trans (by gcongr)
  have b₃ : (#Bad₃ : ℝ) ≤ n * (n * (ε/8) + M) :=
    (trim P x z m (by positivity) (fun S k t => (#{i ∈ S | k < i} : ℝ) < t)
      (fun S t ht => late S ht)).trans (by gcongr)
  have cC : η/2 * n^2 ≤ (#C : ℝ) := by
    have h₁ : #(range m) - #(Bad₁ ∪ Bad₂ ∪ Bad₃) ≤ #C := le_card_sdiff _ _
    have h₂ := card_union_le (Bad₁ ∪ Bad₂) Bad₃
    have h₃ := card_union_le Bad₁ Bad₂
    rw [card_range] at h₁
    have h : (m : ℝ) ≤ #C + #Bad₁ + #Bad₂ + #Bad₃ := by exact_mod_cast (by omega)
    have t : 16 * (n * M) ≤ η * n^2 := by nlinarith
    have : ε * n^2 = η * n^2 / 4 := by rw [eε]; ring
    have : n * (n * (ε/8) + M) = η * n^2 / 32 + n * M := by rw [eε]; ring
    nlinarith
  let A := C.image x
  have cA : η/2 * n ≤ (#A : ℝ) := by
    have h : #C ≤ Fintype.card X * #A := by
      refine card_le_mul_card_image C _ fun u _ => ?_
      refine (card_le_card_of_injOn y (fun _ _ => mem_univ _) ?_).trans_eq card_univ
      intro i hi j hj h
      have hi := mem_filter.mp hi; have hj := mem_filter.mp hj
      exact o.xy i (mem_range.mp (mem_sdiff.mp hi.1).1) j (mem_range.mp (mem_sdiff.mp hj.1).1)
        (hi.2.trans hj.2.symm) h
    have h' : (#C : ℝ) ≤ n * #A := by rw [en]; exact_mod_cast h
    have : n * (η/2 * n) ≤ n * #A := by nlinarith
    exact le_of_mul_le_mul_left this posn
  have each : ∀ u ∈ A, (ε/8)^3 / (2*M)^2 * n^2 ≤ (#{p ∈ hits m x y z | p.1 = u} : ℝ) := by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    obtain ⟨hr,hb⟩ := mem_sdiff.mp hk
    simp only [mem_union,not_or] at hb
    have a : G'.Adj (y k) (z k) := by
      by_contra h; exact hb.1.1 (mem_filter.mpr ⟨hr,h⟩)
    obtain ⟨_,U,hU,V,hV,yU,zV,_,u',d⟩ := a
    have e₁ : (#U : ℝ) * (ε/8) ≤ #{i ∈ range m | (x i = x k ∧ y i ∈ U) ∧ i < k} := by
      by_contra h
      refine hb.1.2 (mem_filter.mpr ⟨hr,U,hU,yU,?_⟩)
      rw [filter_filter]; exact not_le.mp h
    have e₂ : (#V : ℝ) * (ε/8) ≤ #{i ∈ range m | (x i = x k ∧ z i ∈ V) ∧ k < i} := by
      by_contra h
      refine hb.2 (mem_filter.mpr ⟨hr,V,hV,zV,?_⟩)
      rw [filter_filter]; exact not_le.mp h
    refine le_trans ?_ (local_hits o hε u' d e₁ e₂)
    have s₁ := cell eq hi' hU
    have s₂ := cell eq hi' hV
    calc (ε/8)^3 / (2*M)^2 * n^2 = (ε/8)^3 * (n/(2*M)) * (n/(2*M)) := by ring
      _ ≤ _ := by gcongr
  calc _ = (η/2 * n) * ((ε/8)^3 / (2*M)^2 * n^2) := by ring
    _ ≤ #A * ((ε/8)^3 / (2*M)^2 * n^2) := by gcongr
    _ = ∑ _u ∈ A, ((ε/8)^3 / (2*M)^2 * n^2) := by simp
    _ ≤ ∑ u ∈ A, (#{p ∈ hits m x y z | p.1 = u} : ℝ) := sum_le_sum each
    _ ≤ ∑ u : X, (#{p ∈ hits m x y z | p.1 = u} : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = #(hits m x y z) := by
        exact_mod_cast (card_eq_sum_card_fiberwise (f := fun p : X × X × X => p.1)
          (s := hits m x y z) (t := univ) (fun p _ => mem_univ _)).symm

end Greedy.Dense
