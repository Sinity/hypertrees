/- SPDX-License-Identifier: Apache-2.0 -/
import Generate
import Connected

/-! In dimension two the distance from a collapsible hypertree to a cone is the number of its
triangles outside the cone. -/
noncomputable section
namespace Exchange.Triangles
open Finset IncidencePeel Greedy Greedy.Triangles Function
open scoped Classical
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] {A Y : Finset (Face X 3)} {Z : Finset (Face X 2)}
variable {F G f : Face X 3} {p i j k : Face X 2} {a x y w : X}

/-- The rows of a triangle are i, j and k. -/
def Sides (f : Face X 3) (i j k : Face X 2) : Prop := ∀ r, H rows r f ↔ r = i ∨ r = j ∨ r = k

lemma Sides.swap (h : Sides f i j k) : Sides f j i k := fun r => by rw [h r]; tauto
lemma Sides.turn (h : Sides f i j k) : Sides f j k i := fun r => by rw [h r]; tauto

/-- If two edges of a triangle in Y are reached, so is the third. -/
lemma Sides.gen (h : Sides f i j k) (hf : f ∈ Y) (hj : Gen (H rows) Y Z j)
    (hk : Gen (H rows) Y Z k) : Gen (H rows) Y Z i :=
  .step hf ((h i).mpr (.inl rfl)) fun r hr ne => by
    rcases (h r).mp hr with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact hj
    · exact hk

lemma sides_iff (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y) (e : f.val = {a,x,y}) :
    Sides f (edge ax) (edge ay) (edge xy) := by
  intro r
  constructor
  · exact fun h => sides ax ay xy (e ▸ inc.mp h)
  · rintro (rfl | rfl | rfl) <;> refine inc.mpr ?_ <;> rw [e] <;> intro t <;> simp <;> tauto

/-- A triangle at a, seen from one of its edges at a. -/
lemma split (af : a ∈ f.val) (ai : a ∈ i.val) (hi : H rows i f) :
    ∃ j k, Sides f i j k ∧ i ≠ j ∧ a ∈ j.val ∧ a ∉ k.val := by
  have sub := inc.mp hi
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (i.val.erase a).card = 1 by
    rw [card_erase_of_mem ai,i.property])
  have hu' : u ∈ i.val.erase a := hu ▸ mem_singleton_self u
  have au : a ≠ u := (ne_of_mem_erase hu').symm
  have ei : i.val = {a,u} := by rw [← insert_erase ai,hu]
  obtain ⟨v,hv,nv⟩ : ∃ v ∈ f.val, v ∉ i.val :=
    exists_mem_notMem_of_card_lt_card (by rw [i.property,f.property]; decide)
  have av : a ≠ v := fun e => nv (e ▸ ai)
  have uv : u ≠ v := fun e => nv (e ▸ mem_of_mem_erase hu')
  have ef : f.val = {a,u,v} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact af
      · exact sub (mem_of_mem_erase hu')
      · exact hv
    · rw [f.property,card_eq_three.mpr ⟨a,u,v,au,av,uv,rfl⟩]
  have ii : i = edge au := Subtype.ext ei
  exact ⟨edge av,edge uv,ii ▸ sides_iff au av uv ef,fun e => nv (e ▸ by simp),by simp,
    by simp [au,av]⟩

/-- A triangle is determined by a vertex and the opposite edge. -/
lemma over (af : a ∈ f.val) (ak : a ∉ k.val) (hk : H rows k f) : f.val = insert a k.val :=
  (eq_of_subset_of_card_le (insert_subset af (inc.mp hk))
    (by rw [f.property,card_insert_of_notMem ak,k.property])).symm

/-- Let triangles which contain a reach everything from p and the rows in R. Then a property
of the edges at a which holds in R and passes along these triangles holds for all edges at a. -/
lemma spread {R : Finset (Face X 2)} {C : Finset (Face X 3)} (ap : a ∉ p.val)
    (hC : ∀ f ∈ C, a ∈ f.val) (rest : ∀ i, Gen (H rows) C (insert p R) i)
    (Good : Face X 2 → Prop) (h0 : ∀ i ∈ R, a ∈ i.val → Good i)
    (h1 : ∀ f ∈ C, ∀ i j k, a ∈ f.val → Sides f i j k → a ∈ i.val → a ∈ j.val → a ∉ k.val →
      Good j → (k ∈ R ∨ k = p) → Good i) : ∀ i, a ∈ i.val → Good i := by
  intro i
  refine ((rest i).closed (fun i => (a ∈ i.val → Good i) ∧ (a ∉ i.val →
    i ∈ R ∨ i = p ∨ ∀ j : Face X 2, a ∈ j.val → j.val ⊆ insert a i.val → Good j)) ?_ ?_).1
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨fun h => (ap h).elim,fun _ => .inr (.inl rfl)⟩
    · exact ⟨fun h => h0 i hi h,fun _ => .inl hi⟩
  · intro i f hf hi ih
    have af := hC f hf
    refine ⟨fun ai => ?_,fun ai => .inr (.inr fun j aj hj => ?_)⟩
    · obtain ⟨j,k,s,ij,aj,ak⟩ := split af ai hi
      have gj := (ih j ((s j).mpr (.inr (.inl rfl))) ij.symm).1 aj
      rcases (ih k ((s k).mpr (.inr (.inr rfl))) (by rintro rfl; exact ak ai)).2 ak with h | h | h
      · exact h1 f hf i j k af s ai aj ak gj (.inl h)
      · exact h1 f hf i j k af s ai aj ak gj (.inr h)
      · exact h i ai (by rw [← over af ak ((s k).mpr (.inr (.inr rfl)))]; exact inc.mp hi)
    · refine (ih j (inc.mpr ?_) (by rintro rfl; exact ai aj)).1 aj
      rw [over af ai hi]
      exact hj

/-- A hypertree which is not contained in the cone over a has a neighbour with one more
triangle in this cone. -/
theorem approach (hA : Peelable (H rows) A) (a : X) (out : ¬ A ⊆ cone a) :
    ∃ F ∈ A, a ∉ F.val ∧ ∃ G ∉ A, a ∈ G.val ∧ Peelable (H rows) (insert G (A.erase F)) := by
  obtain ⟨S,q⟩ := hA
  obtain ⟨F₀,hF₀,nF₀⟩ := not_subset.mp out
  have : Nonempty (Face X 3) := ⟨F₀⟩
  have size : A.card = Sᶜᶜ.card := by rw [compl_compl]; exact q.size.symm
  obtain ⟨φ,c,fA⟩ := exists_cert q
  generalize Sᶜ = Z at c size fA
  have gen : ∀ i, Gen (H rows) A Z i := fun i => fA ▸ c.gen i
  -- the last triangle F without a, and the edge p for which it is used
  obtain ⟨F,hF,aF,p,ip,np,op,R,hR,C,sub,hC,rest⟩ := exists_last gen size (fun f => a ∈ f.val)
    ⟨F₀,hF₀,fun h => nF₀ (by simp [cone,h])⟩
  have keep : ∀ f ∈ A, a ∈ f.val → f ∈ A.erase F := fun f hf h =>
    mem_erase.mpr ⟨by rintro rfl; exact aF h,hf⟩
  -- it suffices to reach p
  have finish : ∀ G ∉ A, a ∈ G.val → Gen (H rows) (insert G (A.erase F)) Z p →
      ∃ F ∈ A, a ∉ F.val ∧ ∃ G ∉ A, a ∈ G.val ∧ Peelable (H rows) (insert G (A.erase F)) :=
    fun G hG aG hp => ⟨F,hF,aF,G,hG,aG,peelable_of_last size hF aF hG hR sub hC rest hp⟩
  have ap : a ∉ p.val := fun h => aF (inc.mp ip h)
  obtain ⟨x,y,xy,ep⟩ := card_eq_two.mp p.property
  obtain ⟨w,hw,nw⟩ : ∃ w ∈ F.val, w ∉ p.val :=
    exists_mem_notMem_of_card_lt_card (by rw [p.property,F.property]; decide)
  have xF : x ∈ F.val := inc.mp ip (by simp [ep])
  have yF : y ∈ F.val := inc.mp ip (by simp [ep])
  have ax : a ≠ x := by rintro rfl; exact aF xF
  have ay : a ≠ y := by rintro rfl; exact aF yF
  have aw : a ≠ w := by rintro rfl; exact aF hw
  have xw : x ≠ w := by rintro rfl; exact nw (by simp [ep])
  have yw : y ≠ w := by rintro rfl; exact nw (by simp [ep])
  obtain rfl : p = edge xy := Subtype.ext ep
  have gx : Gen (H rows) (A.erase F) Z (edge xw) :=
    op _ (inc.mpr (insert_subset xF (singleton_subset_iff.mpr hw))) fun e => nw (e ▸ by simp)
  have gy : Gen (H rows) (A.erase F) Z (edge yw) :=
    op _ (inc.mpr (insert_subset yF (singleton_subset_iff.mpr hw))) fun e => nw (e ▸ by simp)
  -- the triangle over p
  let T : Face X 3 := ⟨{a,x,y},card_eq_three.mpr ⟨a,x,y,ax,ay,xy,rfl⟩⟩
  have aT : a ∈ T.val := by simp [T]
  have sT : Sides T (edge ax) (edge ay) (edge xy) := sides_iff ax ay xy rfl
  have only : ∀ f, a ∈ f.val → H rows (edge xy) f → f = T := fun f af h =>
    Subtype.ext (over af ap h)
  by_cases hT : T ∈ A
  swap
  · -- all edges at a are reached before p
    have star := spread ap hC rest (fun i => Gen (H rows) (A.erase F) Z i)
      (fun i h _ => hR i h) fun f hf i j k af s ai aj ak gj gk => by
        refine s.gen (keep f (sub hf) af) gj ?_
        rcases gk with gk | rfl
        · exact hR _ gk
        · exact (hT (only f af ((s _).mpr (.inr (.inr rfl))) ▸ sub hf)).elim
    refine finish T hT aT (sT.turn.turn.gen (mem_insert_self _ _) ?_ ?_)
    · exact (star _ (by simp)).trans (subset_insert _ _) fun i h => .root h
    · exact (star _ (by simp)).trans (subset_insert _ _) fun i h => .root h
  -- otherwise one of the edges ax and ay is reached before p
  have main : ∀ u v : X, ∀ (au : a ≠ u) (av : a ≠ v) (uw : u ≠ w) (vw : v ≠ w),
      Sides T (edge au) (edge av) (edge xy) →
      Gen (H rows) (A.erase F) Z (edge uw) → Gen (H rows) (A.erase F) Z (edge vw) →
      Gen (H rows) (A.erase F) Z (edge av) →
      ∃ F ∈ A, a ∉ F.val ∧ ∃ G ∉ A, a ∈ G.val ∧ Peelable (H rows) (insert G (A.erase F)) := by
    intro u v au av uw vw s gu gv gav
    have nu : ¬ Gen (H rows) (A.erase F) Z (edge au) := fun h =>
      np (s.turn.turn.gen (keep T hT aT) h gav)
    have up : ∀ (G : Face X 3) (i : Face X 2), Gen (H rows) (A.erase F) Z i →
        Gen (H rows) (insert G (A.erase F)) Z i := fun G i h =>
      h.trans (subset_insert _ _) fun i h => .root h
    by_cases gw : Gen (H rows) (A.erase F) Z (edge aw)
    · -- reach au through w
      let G : Face X 3 := ⟨{a,u,w},card_eq_three.mpr ⟨a,u,w,au,aw,uw,rfl⟩⟩
      have aG : a ∈ G.val := by simp [G]
      have sG : Sides G (edge au) (edge aw) (edge uw) := sides_iff au aw uw rfl
      have hG : G ∉ A := fun h => nu (sG.gen (keep G h aG) gw gu)
      exact finish G hG aG (s.turn.turn.gen (mem_insert_of_mem (keep T hT aT))
        (sG.gen (mem_insert_self _ _) (up G _ gw) (up G _ gu)) (up G _ gav))
    · -- reach aw through v, and then au
      let G : Face X 3 := ⟨{a,v,w},card_eq_three.mpr ⟨a,v,w,av,aw,vw,rfl⟩⟩
      have aG : a ∈ G.val := by simp [G]
      have sG : Sides G (edge aw) (edge av) (edge vw) := (sides_iff av aw vw rfl).swap
      have hG : G ∉ A := fun h => gw (sG.gen (keep G h aG) gav gv)
      have g1 : Gen (H rows) (insert G (A.erase F)) Z (edge aw) :=
        sG.gen (mem_insert_self _ _) (up G _ gav) (up G _ gv)
      refine finish G hG aG (s.turn.turn.gen (mem_insert_of_mem (keep T hT aT)) ?_ (up G _ gav))
      by_contra no
      have good := spread ap hC rest (fun i => Gen (H rows) (A.erase F) Z i ∨
        ¬ Gen (H rows) (insert G (A.erase F)) Z i) (fun i h _ => .inl (hR i h)) ?_
        (edge aw) (by simp)
      · rcases good with h | h
        · exact gw h
        · exact h g1
      intro f hf i j k af sf ai aj ak gj gk
      by_contra hn
      push Not at hn
      obtain ⟨n1,n2⟩ := hn
      rcases gk with gk | rfl
      · have gk := hR _ gk
        rcases gj with gj | gj
        · exact n1 (sf.gen (keep f (sub hf) af) gj gk)
        · exact gj (sf.swap.gen (mem_insert_of_mem (keep f (sub hf) af)) n2 (up G _ gk))
      · -- f is the triangle over p
        have ef := only f af ((sf _).mpr (.inr (.inr rfl)))
        rcases (s i).mp (ef ▸ (sf i).mpr (.inl rfl)) with rfl | rfl | rfl
        · exact no n2
        · exact n1 gav
        · exact ap ai
  by_cases gax : Gen (H rows) (A.erase F) Z (edge ax)
  · exact main y x ay ax yw xw sT.swap gy gx gax
  by_cases gay : Gen (H rows) (A.erase F) Z (edge ay)
  · exact main x y ax ay xw yw sT gx gy gay
  -- if neither edge is reached before p, no edge at a can be reached through p
  refine (gax (spread ap hC rest (fun i => Gen (H rows) (A.erase F) Z i)
    (fun i h _ => hR i h) (fun f hf i j k af s ai aj ak gj gk => ?_) _
    (by simp))).elim
  rcases gk with gk | rfl
  · exact s.gen (keep f (sub hf) af) gj (hR _ gk)
  · have ef := only f af ((s _).mpr (.inr (.inr rfl)))
    rcases (sT j).mp (ef ▸ (s j).mpr (.inr (.inl rfl))) with rfl | rfl | rfl
    · exact (gax gj).elim
    · exact (gay gj).elim
    · exact (ap aj).elim

/-- **Distance to a cone.** Any collapsible hypertree of dimension two is joined to the cone
over a by as many exchanges as it has triangles outside of this cone. -/
theorem cone_steps (a : X) (k : ℕ) : ∀ A : Finset (Face X 3), Hypertree A →
    (A \ cone a).card = k → Steps (H rows) k A (cone a) := by
  induction k with
  | zero =>
    intro A hA h
    have sub : A ⊆ cone a := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    rcases isEmpty_or_nonempty (Face X 3) with e | e
    · rw [Subsingleton.elim A (cone a)]
      exact .refl _ _
    · rw [eq_of_subset_of_card_le sub ((cone_hypertree a).2.trans hA.2.symm).le]
      exact .refl _ _
  | succ k ih =>
    intro A hA h
    obtain ⟨F,hF,aF,G,hG,aG,p⟩ := approach hA.1 a fun sub => by
      rw [sdiff_eq_empty_iff_subset.mpr sub] at h
      simp at h
    have ex : Exch (H rows) A (insert G (A.erase F)) := ⟨hA.1,p,F,hF,G,hG,rfl⟩
    refine .step ex (ih _ (hA.exchange ex) ?_)
    have mem : F ∈ A \ cone a := by simp [cone,hF,aF]
    have eq : insert G (A.erase F) \ cone a = (A \ cone a).erase F := by
      ext f
      have : f = G → f ∈ cone a := by rintro rfl; simp [cone,aG]
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [eq,card_erase_of_mem mem,h]
    rfl

end Exchange.Triangles
