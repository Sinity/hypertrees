/- SPDX-License-Identifier: Apache-2.0 -/
import Quasi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Finite templates. The labels are `k` vertices. Every set `e` of `d` labels has a law on pairs of
a level in `Fin L` and a time in `Fin T`. Level `β` stands for a threshold which is uniform in
`(β/L, (β+1)/L]`. -/
noncomputable section
namespace Rarity.Rate
open Finset Real
open scoped Classical

structure Tpl (k d L T : ℕ) where
  /-- The law of level and time. -/
  p : Collapse.Ridge (Fin k) d → Fin L × Fin T → ℝ
  nonneg : ∀ e a, 0 ≤ p e a
  sum_one : ∀ e, ∑ a, p e a = 1

namespace Tpl
variable {k d L T : ℕ} (t : Tpl k d L T)

/-- Probability that the time of `e` is before `s`. -/
def before (e : Collapse.Ridge (Fin k) d) (s : ℕ) : ℝ := ∑ a, if a.2.val < s then t.p e a else 0

/-- Expected proportion of labels `y` for which all exchanged sets are before `s`. -/
def q (e : Collapse.Ridge (Fin k) d) (s : ℕ) : ℝ :=
  (∑ y ∈ univ.filter (· ∉ e.val), ∏ v ∈ e.val, t.before (exr e v y) s) / k

/-- Mean excess of the threshold over the available proportion. -/
def defect : ℝ := (∑ e, ∑ a, t.p e a * max (((a.1.val : ℝ) + 1) / L - t.q e a.2.val) 0) /
  Fintype.card (Collapse.Ridge (Fin k) d)

/-- Probability of the level `β`. -/
def level (e : Collapse.Ridge (Fin k) d) (β : Fin L) : ℝ := ∑ s, t.p e (β, s)

/-- Mean relative entropy of the threshold to the uniform law. -/
def cost : ℝ := (∑ e, ∑ β, t.level e β * log (L * t.level e β)) /
  Fintype.card (Collapse.Ridge (Fin k) d)

lemma level_nonneg (e : Collapse.Ridge (Fin k) d) (β : Fin L) : 0 ≤ t.level e β :=
  sum_nonneg fun _ _ => t.nonneg _ _

lemma level_sum (e : Collapse.Ridge (Fin k) d) : ∑ β, t.level e β = 1 := by
  rw [← t.sum_one e, Fintype.sum_prod_type]; rfl

lemma before_nonneg (e : Collapse.Ridge (Fin k) d) (s : ℕ) : 0 ≤ t.before e s :=
  sum_nonneg fun a _ => by split; exacts [t.nonneg e a, le_rfl]

lemma before_le_one (e : Collapse.Ridge (Fin k) d) (s : ℕ) : t.before e s ≤ 1 := by
  rw [← t.sum_one e]
  exact sum_le_sum fun a _ => by split; exacts [le_rfl, t.nonneg e a]

lemma defect_nonneg : 0 ≤ t.defect :=
  div_nonneg (sum_nonneg fun e _ => sum_nonneg fun a _ =>
    mul_nonneg (t.nonneg e a) (le_max_right _ _)) (Nat.cast_nonneg _)

end Tpl

/-- A law with weights `w` on a finite set, pushed forward to levels and times. -/
def push {k d L T : ℕ} {C : Type} [Fintype C] (w : Collapse.Ridge (Fin k) d → C → ℝ)
    (h0 : ∀ e c, 0 ≤ w e c) (h1 : ∀ e, ∑ c, w e c = 1)
    (g : Collapse.Ridge (Fin k) d → C → Fin L × Fin T) : Tpl k d L T where
  p e a := ∑ c ∈ univ.filter (g e · = a), w e c
  nonneg e a := sum_nonneg fun c _ => h0 e c
  sum_one e := by rw [sum_fiberwise univ (g e) (w e), h1 e]

section push
variable {k d L T : ℕ} {C : Type} [Fintype C] {w : Collapse.Ridge (Fin k) d → C → ℝ}
    {h0 : ∀ e c, 0 ≤ w e c} {h1 : ∀ e, ∑ c, w e c = 1}
    {g : Collapse.Ridge (Fin k) d → C → Fin L × Fin T}

lemma push_sum (e : Collapse.Ridge (Fin k) d) (φ : Fin L × Fin T → ℝ) :
    ∑ a, (push w h0 h1 g).p e a * φ a = ∑ c, w e c * φ (g e c) := by
  rw [← sum_fiberwise univ (g e) (fun c => w e c * φ (g e c))]
  refine sum_congr rfl fun a _ => ?_
  change (∑ c ∈ univ.filter (g e · = a), w e c) * φ a = _
  rw [sum_mul]
  exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]

lemma push_before (e : Collapse.Ridge (Fin k) d) (s : ℕ) :
    (push w h0 h1 g).before e s = ∑ c, if (g e c).2.val < s then w e c else 0 := by
  have := push_sum (h0 := h0) (h1 := h1) (g := g) e (fun a => if a.2.val < s then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  exact this

lemma push_level (e : Collapse.Ridge (Fin k) d) (β : Fin L) :
    (push w h0 h1 g).level e β = ∑ c, if (g e c).1 = β then w e c else 0 := by
  have := push_sum (h0 := h0) (h1 := h1) (g := g) e (fun a => if a.1 = β then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [← this, Tpl.level, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp

end push
end Rarity.Rate
