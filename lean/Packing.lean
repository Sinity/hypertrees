/- SPDX-License-Identifier: Apache-2.0 -/
import Peel
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset

/-! A finite packing theorem for maximal peelable families with three rows per column. -/
namespace Greedy
open Finset IncidencePeel
variable {I E : Type} [DecidableEq I] [DecidableEq E]
variable (r : E → Finset I)
def H (i : I) (e : E) := i ∈ r e
def cov (B : Finset E) := B.biUnion r
def Closed (B : Finset E) :=
  ∀ q, r q ⊆ cov r B → Peelable (H r) (insert q B) → q ∈ B

variable {r} {B : Finset E} {a b c : I} {e : E}
omit [DecidableEq E] in
lemma hit {i : I} (he : e ∈ B) (hi : i ∈ r e) : i ∈ cov r B :=
  mem_biUnion.mpr ⟨e,he,hi⟩
lemma grow : cov r (insert e B) = r e ∪ cov r B := by simp [cov]

lemma previous (cl : Closed r (insert e B)) (ha : a ∈ r e) (new : a ∉ cov r B) :
    Closed r B := by
  intro q hq ok
  have ne : q ≠ e := by rintro rfl; exact new (hq ha)
  obtain ⟨S,hs⟩ := ok
  have free : ∀ d ∈ insert q B, ¬ H r a d := by
    intro d hd h
    rcases mem_insert.mp hd with rfl | hd
    · exact new (hq h)
    exact new (hit hd h)
  have out : a ∉ S := by
    intro h
    obtain ⟨d,hd,hi⟩ := hs.used h
    exact free d hd hi
  have ok' : Peelable (H r) (insert q (insert e B)) := by
    rw [insert_comm]
    exact ⟨_,Peel.cons out ha free hs⟩
  exact (mem_insert.mp (cl q (hq.trans (by rw [grow]; exact subset_union_right)) ok')).resolve_left ne

/-- Each subfamily using a colored row has a colored leaf avoiding any one row. -/
structure Tree (r : E → Finset I) (B : Finset E) (C : Finset I) : Prop where
  inside : C ⊆ cov r B
  many : ∀ D ⊆ B, ∀ i ∈ C, ∀ d ∈ D, i ∈ r d → ∀ x : I,
    ∃ j ∈ C, j ≠ x ∧ ∃ f, Leaf (H r) D j f

variable {C : Finset I}
def Shield (r : E → Finset I) (U C : Finset I) (i : I) :=
  ∀ q, r q ⊆ U → i ∈ r q → ∃ j ∈ C, j ≠ i ∧ j ∈ r q

lemma Tree.shield (t : Tree r B C) (cl : Closed r B) (ok : Peelable (H r) B)
    (hi : a ∈ C) : Shield r (cov r B) C a := by
  intro q hq ha
  by_cases mem : q ∈ B
  · obtain ⟨j,hj,ne,f,hf,hjf,_⟩ := t.many {q} (singleton_subset_iff.mpr mem) a hi q
      (mem_singleton_self _) ha a
    obtain rfl := mem_singleton.mp hf
    exact ⟨j,hj,ne,hjf⟩
  obtain ⟨D,sub,cover,frozen⟩ := (refused_iff ok mem).mp (fun p => mem (cl q hq p))
  obtain ⟨d,hd,h⟩ := cover a ha
  obtain ⟨j,hj,ne,f,l⟩ := t.many D sub a hi d hd h a
  exact ⟨j,hj,ne,frozen j f l⟩

lemma freshLeaf {D : Finset E} (s : D ⊆ insert e B) (he : e ∈ D)
    (ha : a ∈ r e) (na : a ∉ cov r B) : Leaf (H r) D a e := by
  refine ⟨he,ha,fun d hd h => (mem_insert.mp (s hd)).resolve_right ?_⟩
  exact fun hb => na (hit hb h)

lemma birth (ab : a ≠ b) (ha : a ∈ r e) (hb : b ∈ r e)
    (na : a ∉ cov r B) (nb : b ∉ cov r B) : Tree r (insert e B) {a,b} := by
  constructor
  · rw [grow]; exact insert_subset (mem_union_left _ ha)
      (singleton_subset_iff.mpr (mem_union_left _ hb))
  intro D s i hi d hd h x
  have he : e ∈ D := by
    have eq : d = e := by
      refine (mem_insert.mp (s hd)).resolve_right (fun k => ?_)
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact na (hit k h)
      exact nb (hit k h)
    exact eq ▸ hd
  by_cases hx : a = x
  · subst x; exact ⟨b,by simp,ab.symm,e,freshLeaf s he hb nb⟩
  exact ⟨a,by simp,hx,e,freshLeaf s he ha na⟩

/-- Add a triangle with at most one old row in C. If it has one,
the new pivot must be colored as well. -/
lemma extend (t : Tree r B C) (ha : a ∈ r e) (na : a ∉ cov r B)
    (hb : b ∈ C) (be : b ∈ r e) (only : ∀ i ∈ C, i ∈ r e → i = b) :
    Tree r (insert e B) (insert a C) := by
  constructor
  · rw [grow]; exact insert_subset (mem_union_left _ ha) (t.inside.trans subset_union_right)
  intro D s i hi d hd h x
  have sub : D.erase e ⊆ B := fun f hf =>
    (mem_insert.mp (s (mem_of_mem_erase hf))).resolve_left (mem_erase.mp hf).1
  by_cases use : e ∈ D ∧ a ≠ x
  · exact ⟨a,mem_insert_self _ _,use.2,e,freshLeaf s use.1 ha na⟩
  by_cases old : ∃ k ∈ C, ∃ f ∈ D.erase e, k ∈ r f
  · obtain ⟨k,hk,f,hf,hkf⟩ := old
    let y := if e ∈ D then b else x
    obtain ⟨j,hj,ne,g,hg,hjg,uniq⟩ := t.many _ sub k hk f hf hkf y
    have avoid : j ≠ x := by
      by_cases he : e ∈ D
      · have ax : a = x := Classical.byContradiction fun n => use ⟨he,n⟩
        exact fun eq => na ((eq.trans ax.symm) ▸ t.inside hj)
      simpa [y,he] using ne
    refine ⟨j,mem_insert_of_mem hj,avoid,g,mem_of_mem_erase hg,hjg,?_⟩
    intro v hv hvj
    by_cases ve : v = e
    · subst v; exact (ne (by simpa [y,hv] using only j hj hvj)).elim
    exact uniq v (mem_erase.mpr ⟨ve,hv⟩) hvj
  have eq : d = e := by
    by_contra n
    have hd' := mem_erase.mpr ⟨n,hd⟩
    rcases mem_insert.mp hi with rfl | hc
    · exact na (hit (sub hd') h)
    exact old ⟨i,hc,d,hd',h⟩
  subst d
  have ax : a = x := Classical.byContradiction fun n => use ⟨hd,n⟩
  refine ⟨b,mem_insert_of_mem hb,fun eq => na ((eq.trans ax.symm) ▸ t.inside hb),e,hd,be,?_⟩
  intro f hf hbf
  by_contra n
  exact old ⟨b,hb,f,mem_erase.mpr ⟨n,hf⟩,hbf⟩

lemma skip (t : Tree r B C) (miss : ∀ i ∈ C, i ∉ r e) : Tree r (insert e B) C := by
  constructor
  · rw [grow]; exact t.inside.trans subset_union_right
  intro D s i hi d hd h x
  have sub : D.erase e ⊆ B := fun f hf =>
    (mem_insert.mp (s (mem_of_mem_erase hf))).resolve_left (mem_erase.mp hf).1
  have de : d ≠ e := by rintro rfl; exact miss i hi h
  obtain ⟨j,hj,ne,f,hf,hjf,u⟩ := t.many _ sub i hi d (mem_erase.mpr ⟨de,hd⟩) h x
  refine ⟨j,hj,ne,f,mem_of_mem_erase hf,hjf,?_⟩
  intro g hg hjg
  exact u g (mem_erase.mpr ⟨by rintro rfl; exact miss j hj hjg,hg⟩) hjg

def Sep (U V : Finset I) := ∀ i ∈ U, i ∉ V
inductive Stock (r : E → Finset I) (K : ℕ) (B : Finset E) : Finset I → ℕ → Prop
  | nil : Stock r K B ∅ 0
  | cons {C U p} : Tree r B C → C.Nonempty → C.card < K → Sep C U →
      Stock r K B U p → Stock r K B (C ∪ U) (K - C.card + p)

variable {K p m : ℕ} {U V : Finset I}
omit [DecidableEq E] in
lemma Stock.sub (s : Stock r K B U p) : U ⊆ cov r B := by
  induction s with
  | nil => exact empty_subset _
  | cons t _ _ _ _ ih => exact union_subset t.inside ih

lemma Stock.pass (s : Stock r K B U p) (h : Sep U (r e)) : Stock r K (insert e B) U p := by
  induction s with
  | nil => exact .nil
  | cons t n k d _ ih =>
    exact .cons (skip t (fun i hi => h i (mem_union_left _ hi))) n k d
      (ih (fun i hi => h i (mem_union_right _ hi)))

omit [DecidableEq E] in
lemma Stock.pop (s : Stock r K B U p) (h : b ∈ U) :
    ∃ C W q, Tree r B C ∧ b ∈ C ∧ C.card < K ∧ Sep C W ∧
      Stock r K B W q ∧ U = C ∪ W ∧ p = K - C.card + q := by
  induction s with
  | nil => simp at h
  | @cons D W q t n k d s ih =>
    rcases mem_union.mp h with h | h
    · exact ⟨_,_,_,t,h,k,d,s,rfl,rfl⟩
    obtain ⟨C,L,z,tc,hc,kc,dc,sl,rfl,rfl⟩ := ih h
    refine ⟨C,D ∪ L,_,tc,hc,kc,?_,.cons t n k ?_ sl,?_,by omega⟩
    · intro i hi hu
      rcases mem_union.mp hu with hd | hl
      · exact d i hd (mem_union_left _ hi)
      exact dc i hi hl
    · exact fun i hi hl => d i hi (mem_union_right _ hl)
    · exact union_left_comm _ _ _

omit [DecidableEq E] in
lemma Stock.drop (s : Stock r K B U p) (b : I) :
    ∃ W q, Stock r K B W q ∧ W ⊆ U ∧ b ∉ W ∧ p ≤ K + q := by
  by_cases h : b ∈ U
  · obtain ⟨C,W,q,_,hc,_,d,sw,rfl,rfl⟩ := s.pop h
    exact ⟨_,_,sw,subset_union_right,d b hc,by omega⟩
  exact ⟨_,_,s,Subset.rfl,h,by omega⟩

/-- U is the union of all earlier event rows. The side tests only require
these rows and the two sides. In particular the new chord may be absent. -/
def Good (r : E → Finset I) (K : ℕ) (U : Finset I) (a b : I) :=
  ∃ C : Finset I, C.card ≤ K ∧ Shield r (insert a (insert b U)) C a

inductive Pack (r : E → Finset I) (K : ℕ) : Finset I → ℕ → Prop
  | nil : Pack r K ∅ 0
  | add {V : Finset I} {m : ℕ} {e : E} {a b c : I} : Pack r K V m → r e = {a,b,c} → a ≠ b → a ≠ c → b ≠ c →
      Sep (r e) V → Good r K V a b → Good r K V b a → Pack r K (r e ∪ V) (m+1)

lemma good (t : Tree r B C) (cl : Closed r B) (ok : Peelable (H r) B)
    (k : C.card ≤ K) (hi : a ∈ C) (hb : b ∈ cov r B) (sub : V ⊆ cov r B) :
    Good r K V a b := by
  exact ⟨C,k,fun q h => t.shield cl ok hi q
    (h.trans (insert_subset (t.inside hi) (insert_subset hb sub)))⟩

def State (r : E → Finset I) (K : ℕ) (B : Finset E) :=
  ∃ U V p m, Stock r K B U p ∧ Pack r K V m ∧ V ⊆ cov r B ∧ Sep U V ∧
    K * (cov r B).card ≤ (K+4) * B.card + 2*p + 4*K*m

lemma stepCost (ne : e ∉ B) {d p' m' : ℕ}
    (size : (cov r (insert e B)).card ≤ (cov r B).card + d)
    (h : K * (cov r B).card ≤ (K+4) * B.card + 2*p + 4*K*m)
    (pay : K*d + 2*p + 4*K*m ≤ K+4 + 2*p' + 4*K*m') :
    K * (cov r (insert e B)).card ≤ (K+4) * (insert e B).card + 2*p' + 4*K*m' := by
  have l := Nat.mul_le_mul_left K size
  rw [Nat.mul_add] at l
  rw [card_insert_of_notMem ne,Nat.mul_add,Nat.mul_one]
  omega

lemma addEvent (eq : r e = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ne : e ∉ B) (pack : Pack r K V m) (sub : V ⊆ cov r B)
    (sep : Sep (r e) V) (g : Good r K V a b) (g' : Good r K V b a)
    (s : Stock r K B U p) (d : Sep U V) (miss : Sep U (r e))
    {z l : ℕ} (size : (cov r (insert e B)).card ≤ (cov r B).card + l)
    (h : K * (cov r B).card ≤ (K+4) * B.card + 2*z + 4*K*m)
    (pay : K*l + 2*z ≤ K+4 + 2*p + 4*K) : State r K (insert e B) := by
  refine ⟨_,_,_,_,s.pass miss,.add pack eq ab ac bc sep g g',?_,?_,stepCost ne size h ?_⟩
  · rw [grow]; exact union_subset_union (Subset.refl _) sub
  · exact fun i hi hu => (mem_union.mp hu).elim (miss i hi) (d i hi)
  · rw [Nat.mul_succ (4*K)]; omega

omit [DecidableEq E] in
lemma avoid (eq : r e = {a,b,c}) (na : a ∉ U) (nb : b ∉ U) (nc : c ∉ U) :
    Sep U (r e) := by
  intro i hi he
  rw [eq] at he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact na hi
  · exact nb hi
  exact nc hi

lemma two (k : 2 < K) (cl : Closed r (insert e B)) (ok : Peelable (H r) (insert e B))
    (eq : r e = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (na : a ∉ cov r B) (nb : b ∉ cov r B)
    (s : Stock r K B U p) (pack : Pack r K V m) (sub : V ⊆ cov r B) (d : Sep U V)
    (h : K * (cov r B).card ≤ (K+4) * B.card + 2*p + 4*K*m) : State r K (insert e B) := by
  have ha : a ∈ r e := by simp [eq]
  have hb : b ∈ r e := by simp [eq]
  have ne : e ∉ B := fun he => na (hit he ha)
  have t := birth ab ha hb na nb
  have card : ({a,b} : Finset I).card = 2 := by simp [ab]
  have small : ({a,b} : Finset I).card < K := card ▸ k
  have av : a ∉ V := fun hv => na (sub hv)
  have bv : b ∉ V := fun hv => nb (sub hv)
  have au : a ∉ U := fun hu => na (s.sub hu)
  have bu : b ∉ U := fun hu => nb (s.sub hu)
  have sub' : V ⊆ cov r (insert e B) := by rw [grow]; exact sub.trans subset_union_right
  have size : (cov r (insert e B)).card ≤ (cov r B).card + 3 := by
    rw [grow,eq]
    have l := card_union_le ({a,b,c} : Finset I) (cov r B)
    rw [card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩] at l
    omega
  by_cases live : c ∈ U
  · obtain ⟨W,q,sw,wu,cw,loss⟩ := s.drop c
    have sep : Sep (r e) V := fun i hi hv => avoid eq av bv (d c live) i hv hi
    have g : Good r K V a b := good t cl ok small.le (by simp) (t.inside (by simp)) sub'
    have g' : Good r K V b a := good t cl ok small.le (by simp) (t.inside (by simp)) sub'
    refine addEvent eq ab ac bc ne pack sub sep g g' sw (fun i hi => d i (wu hi))
      (avoid eq (fun hi => au (wu hi)) (fun hi => bu (wu hi)) cw) size h ?_
    omega
  have left : Sep ({a,b} : Finset I) U := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact au
    exact bu
  refine ⟨_,_,_,_,.cons t (insert_nonempty _ _) small left (s.pass (avoid eq au bu live)),
    pack,sub',?_,stepCost ne size h ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact av
      exact bv
    exact d i hi
  · rw [card]; omega

lemma one (cl : Closed r B) (ok : Peelable (H r) B)
    (eq : r e = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (na : a ∉ cov r B) (ob : b ∈ cov r B) (oc : c ∈ cov r B)
    (s : Stock r K B U p) (pack : Pack r K V m) (sub : V ⊆ cov r B) (d : Sep U V)
    (h : K * (cov r B).card ≤ (K+4) * B.card + 2*p + 4*K*m)
    (order : c ∈ U → b ∈ U) : State r K (insert e B) := by
  have ha : a ∈ r e := by simp [eq]
  have ne : e ∉ B := fun he => na (hit he ha)
  have au : a ∉ U := fun hu => na (s.sub hu)
  have av : a ∉ V := fun hv => na (sub hv)
  have sub' : V ⊆ cov r (insert e B) := by rw [grow]; exact sub.trans subset_union_right
  have size : (cov r (insert e B)).card ≤ (cov r B).card + 1 := by
    rw [grow,eq]
    simp [ob,oc,na]
  by_cases lb : b ∈ U
  · obtain ⟨C,W,q,t,hb,k,sep,sw,rfl,rfl⟩ := s.pop lb
    have bw := sep b hb
    have dw : Sep W V := fun i hi => d i (mem_union_right _ hi)
    have aw : a ∉ W := fun hi => au (mem_union_right _ hi)
    by_cases lc : c ∈ C ∪ W
    · obtain ⟨D,_,_,td,hc,kd,_⟩ := s.pop lc
      obtain ⟨L,z,sl,lw,cz,loss⟩ := sw.drop c
      have sep' : Sep (r e) V := fun i hi hv => avoid eq av (d b lb) (d c lc) i hv hi
      have eq' : r e = {b,c,a} := by rw [eq]; ext; simp; tauto
      refine addEvent eq' bc ab.symm ac.symm ne pack sub sep'
        (good t cl ok k.le hb oc sub) (good td cl ok kd.le hc ob sub)
        sl (fun i hi => dw i (lw hi))
        (avoid eq (fun hi => aw (lw hi)) (fun hi => bw (lw hi)) cz) size h ?_
      omega
    have miss := sw.pass (avoid eq aw bw (fun hi => lc (mem_union_right _ hi)))
    have nf : a ∉ C := fun hi => na (t.inside hi)
    have te := extend t ha na hb (by simp [eq]) (by
      intro i hi he
      simp only [eq,mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact (nf hi).elim
      · rfl
      exact (lc (mem_union_left _ hi)).elim)
    by_cases room : (insert a C).card < K
    · have sep' : Sep (insert a C) W := fun i hi =>
        (mem_insert.mp hi).elim (fun h => h.symm ▸ aw) (sep i)
      refine ⟨_,_,_,_,.cons te (insert_nonempty _ _) room sep' miss,pack,sub',?_,
        stepCost ne size h ?_⟩
      · intro i hi
        rcases mem_union.mp hi with hi | hi
        · rcases mem_insert.mp hi with rfl | hi
          · exact av
          exact d i (mem_union_left _ hi)
        exact dw i hi
      · rw [card_insert_of_notMem nf]; omega
    · rw [card_insert_of_notMem nf] at room
      exact ⟨_,_,_,_,miss,pack,sub',dw,stepCost ne size h (by omega)⟩
  exact ⟨_,_,_,_,s.pass (avoid eq au lb (mt order lb)),pack,sub',d,stepCost ne size h (by omega)⟩

def Triple (r : E → Finset I) := ∀ e, (r e).card = 3

theorem states {S : Finset I} (tri : Triple r) (k : 2 < K) (peel : Peel (H r) S B)
    (cl : Closed r B) : State r K B := by
  induction peel with
  | nil => exact ⟨_,_,_,_,.nil,.nil,empty_subset _,by simp [Sep],by simp [cov]⟩
  | @cons S B a e out ha free tail ih =>
    have na : a ∉ cov r B := by
      intro h
      obtain ⟨f,hf,hi⟩ := mem_biUnion.mp h
      exact free f hf hi
    have old := previous cl ha na
    obtain ⟨U,V,p,m,s,pack,sub,d,h⟩ := ih old
    have ok : Peelable (H r) (insert e B) := ⟨_,.cons out ha free tail⟩
    change a ∈ r e at ha
    obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show ((r e).erase a).card = 2 by
      rw [card_erase_of_mem ha,tri e])
    have n : a ∉ ({b,c} : Finset I) := eq ▸ notMem_erase _ _
    simp only [mem_insert,mem_singleton,not_or] at n
    have re : r e = {a,b,c} := by rw [← eq,insert_erase ha]
    have rev : r e = {a,c,b} := by rw [re]; ext; simp; tauto
    by_cases ob : b ∈ cov r B
    · by_cases oc : c ∈ cov r B
      · by_cases order : c ∈ U → b ∈ U
        · exact one old ⟨_,tail⟩ re n.1 n.2 bc na ob oc s pack sub d h order
        exact one old ⟨_,tail⟩ rev n.2 n.1 bc.symm na oc ob s pack sub d h
          (fun hb => (order (fun _ => hb)).elim)
      exact two k cl ok rev n.2 n.1 bc.symm na oc s pack sub d h
    exact two k cl ok re n.1 n.2 bc na ob s pack sub d h

/-- At every row there are K columns meeting pairwise only on that row. -/
def Fans (r : E → Finset I) (K : ℕ) :=
  ∀ i, ∃ F : Finset E, K ≤ F.card ∧ (∀ e ∈ F, i ∈ r e) ∧
    ∀ e ∈ F, ∀ f ∈ F, ∀ j ∈ r e, j ∈ r f → j ≠ i → e = f

def Terminal (r : E → Finset I) (B : Finset E) :=
  Peelable (H r) B ∧ ∀ q, Peelable (H r) (insert q B) → q ∈ B

lemma full (term : Terminal r B) (fan : Fans r K) (k : 2 < K) (i : I) : i ∈ cov r B := by
  obtain ⟨F,l,all,_⟩ := fan i
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by omega)
  by_contra n
  obtain ⟨S,hs⟩ := term.1
  have out : i ∉ S := by
    intro hi
    obtain ⟨d,hd,h⟩ := hs.used hi
    exact n (hit hd h)
  exact n (hit (term.2 e ⟨_,.cons out (all e he) (fun d hd h => n (hit hd h)) hs⟩) (all e he))

lemma large (term : Terminal r B) (fan : Fans r K) (k : 2 < K)
    (t : Tree r B C) (n : C.Nonempty) : K ≤ C.card := by
  obtain ⟨i,hi⟩ := n
  obtain ⟨F,l,all,only⟩ := fan i
  have ex : ∀ e ∈ F, ∃ j ∈ C, j ≠ i ∧ j ∈ r e := fun e he =>
    t.shield (fun q _ => term.2 q) term.1 hi e (fun x _ => full term fan k x) (all e he)
  classical
  let f (e : E) := if h : e ∈ F then Classical.choose (ex e h) else i
  have spec (e : E) (he : e ∈ F) : f e ∈ C ∧ f e ≠ i ∧ f e ∈ r e := by
    simpa [f,he] using Classical.choose_spec (ex e he)
  apply l.trans
  apply card_le_card_of_injOn f (fun e he => (spec e he).1)
  intro e he g hg eq
  exact only e he g hg _ (spec e he).2.2 (eq.symm ▸ (spec g hg).2.2) (spec e he).2.1

theorem reduction (tri : Triple r) (fan : Fans r K) (k : 2 < K) (term : Terminal r B) :
    ∃ V m, Pack r K V m ∧ K * (cov r B).card ≤ (K+4) * B.card + 4*K*m := by
  obtain ⟨S,peel⟩ := term.1
  obtain ⟨U,V,p,m,s,pack,_,_,h⟩ := states tri k peel (fun q _ => term.2 q)
  refine ⟨V,m,pack,?_⟩
  cases s with
  | nil => simpa using h
  | cons t n j => exact (Nat.not_lt_of_ge (large term fan k t n) j).elim

end Greedy

namespace Greedy
open Finset IncidencePeel
variable {I E : Type} [DecidableEq I] [DecidableEq E]
variable {r : E → Finset I} {K m : ℕ} {V : Finset I} {a b : I}

/-- Two distinct rows determine at most one column. -/
def LinearRows (r : E → Finset I) := ∀ e f i j, i ∈ r e → i ∈ r f →
  j ∈ r e → j ∈ r f → j ≠ i → e = f

/-- All completions of this side using only the two sides and past rows. -/
def completions (r : E → Finset I) (A : Finset E) (V : Finset I) (a b : I) :=
  A.filter fun q => a ∈ r q ∧ r q ⊆ insert a (insert b V)

lemma count (lin : LinearRows r) (g : Good r K V a b) (A : Finset E) :
    (completions r A V a b).card ≤ K := by
  obtain ⟨C,k,s⟩ := g
  let T := completions r A V a b
  have ex (e : E) (he : e ∈ T) := s e (mem_filter.mp he).2.2 (mem_filter.mp he).2.1
  let f (e : E) := if h : e ∈ T then Classical.choose (ex e h) else a
  have spec (e : E) (he : e ∈ T) : f e ∈ C ∧ f e ≠ a ∧ f e ∈ r e := by
    simpa [f,he] using Classical.choose_spec (ex e he)
  apply le_trans _ k
  apply card_le_card_of_injOn f (fun e he => (spec e he).1)
  intro e he q hq eq
  exact lin e q a _ (mem_filter.mp he).2.1 (mem_filter.mp hq).2.1 (spec e he).2.2
    (eq.symm ▸ (spec q hq).2.2) (spec e he).2.1

/-- An ordered packing with an explicit union of all side completions.
A may be the entire ambient triangle set. -/
inductive Ordered (r : E → Finset I) (A : Finset E) :
    Finset I → ℕ → Finset E → Prop
  | nil : Ordered r A ∅ 0 ∅
  | add {V m T e a b c} : Ordered r A V m T → r e = {a,b,c} →
      a ≠ b → a ≠ c → b ≠ c → Sep (r e) V →
      Ordered r A (r e ∪ V) (m+1)
        (T ∪ completions r A V a b ∪ completions r A V b a)

lemma Pack.ordered (lin : LinearRows r) (pack : Pack r K V m) (A : Finset E) :
    ∃ T, Ordered r A V m T ∧ T.card ≤ 2*K*m := by
  induction pack with
  | nil => exact ⟨_,.nil,by simp⟩
  | @add V m e a b c _ eq ab ac bc sep g g' ih =>
    obtain ⟨T,ord,l⟩ := ih
    refine ⟨_,.add ord eq ab ac bc sep,?_⟩
    have l₁ := count lin g A
    have l₂ := count lin g' A
    have l₃ := card_union_le T (completions r A V a b)
    have l₄ := card_union_le (T ∪ completions r A V a b) (completions r A V b a)
    rw [Nat.mul_succ]
    omega

theorem ordered_reduction (tri : Triple r) (lin : LinearRows r) (fan : Fans r K)
    (k : 2 < K) {B : Finset E} (term : Terminal r B) (A : Finset E) :
    ∃ V m T, Ordered r A V m T ∧ T.card ≤ 2*K*m ∧
      K * (cov r B).card ≤ (K+4) * B.card + 4*K*m := by
  obtain ⟨V,m,pack,h⟩ := reduction tri fan k term
  obtain ⟨T,ord,l⟩ := pack.ordered lin A
  exact ⟨V,m,T,ord,l,h⟩

end Greedy

namespace Greedy.Triangles
open Finset
variable {X : Type} [DecidableEq X]
abbrev Face (X : Type) (n : ℕ) := {s : Finset X // s.card = n}

def faces (n : ℕ) (s : Finset X) : Finset (Face X n) :=
  (s.powersetCard n).attach.image fun p => ⟨p.val,(mem_powersetCard.mp p.property).2⟩

lemma size (n : ℕ) (s : Finset X) : (faces n s).card = s.card.choose n := by
  unfold faces
  rw [card_image_of_injOn,card_attach,card_powersetCard]
  intro a _ b _ h
  exact Subtype.ext (congrArg (fun z : Face X n => z.val) h)

lemma mem {n : ℕ} {s : Finset X} {p : Face X n} : p ∈ faces n s ↔ p.val ⊆ s := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact (mem_powersetCard.mp q.property).1
  intro h
  exact mem_image.mpr ⟨⟨p.val,mem_powersetCard.mpr ⟨h,p.property⟩⟩,mem_attach _ _,Subtype.ext rfl⟩

def rows (e : Face X 3) := faces 2 e.val
lemma triple : Triple (rows (X := X)) := by
  intro e
  rw [rows,size,e.property]
  rfl

lemma linear : LinearRows (rows (X := X)) := by
  intro e f i j ie if' je jf ne
  have l : 3 ≤ (i.val ∪ j.val).card := by
    have lt : i.val ⊂ i.val ∪ j.val := by
      refine ⟨subset_union_left,fun sub => ne (Subtype.ext ?_)⟩
      exact eq_of_subset_of_card_le (subset_union_right.trans sub) (by rw [i.property,j.property])
    have := card_lt_card lt
    rw [i.property] at this
    exact this
  apply Subtype.ext
  exact (eq_of_subset_of_card_le (union_subset (mem.mp ie) (mem.mp je)) (by rw [e.property]; exact l)).symm.trans
    (eq_of_subset_of_card_le (union_subset (mem.mp if') (mem.mp jf)) (by rw [f.property]; exact l))

lemma fans (s : Finset X) (all : ∀ x, x ∈ s) {K : ℕ} (h : K+2 ≤ s.card) :
    Fans (rows (X := X)) K := by
  intro i
  let W := s \ i.val
  let f (x : W) : Face X 3 := ⟨insert x.val i.val,by
    rw [card_insert_of_notMem (mem_sdiff.mp x.property).2,i.property]⟩
  refine ⟨W.attach.image f,?_,?_,fun e he g hg j je jg ne =>
    linear e g i j ?_ ?_ je jg ne⟩
  · rw [card_image_of_injOn,card_attach,card_sdiff_of_subset
      (show i.val ⊆ s from fun x _ => all x),i.property]
    · omega
    intro x _ y _ eq
    have hx : x.val ∈ (f y).val := eq ▸ (show x.val ∈ (f x).val from mem_insert_self _ _)
    exact Subtype.ext ((mem_insert.mp hx).resolve_right (mem_sdiff.mp x.property).2)
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact mem.mpr (subset_insert _ _)
  · obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact mem.mpr (subset_insert _ _)
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    exact mem.mpr (subset_insert _ _)

/-- Concrete full-skeleton triangle problem. -/
theorem triangle_reduction (s : Finset X) (all : ∀ x, x ∈ s) {K : ℕ}
    (k : 2 < K) (h : K+2 ≤ s.card) {B : Finset (Face X 3)} (term : Terminal rows B) :
    ∃ V m T, Ordered rows (faces 3 s) V m T ∧ T.card ≤ 2*K*m ∧
      K * s.card.choose 2 ≤ (K+4) * B.card + 4*K*m := by
  have fan := fans s all h
  have eq : cov rows B = faces 2 s := by
    ext i
    exact ⟨fun _ => mem.mpr (fun x _ => all x),fun _ => full term fan k i⟩
  have res := ordered_reduction triple linear fan k term (faces 3 s)
  rwa [eq,size] at res

end Greedy.Triangles
