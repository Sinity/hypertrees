/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-! Twenty squares of the 5-cube which form a cycle modulo two but are
linearly independent over the rationals. Vertices are subsets of `Fin 5`. -/
namespace FiveCube
open Finset

/-- Coefficient of the edge from `w` to `w ∪ {l}` in the boundary of the square
with smallest vertex `v` and directions `i`, `j`. -/
def coeff {n : ℕ} (s : Finset (Fin n) × Fin n × Fin n) (e : Finset (Fin n) × Fin n) : ℤ :=
  (if e = (s.1, s.2.1) then 1 else 0) + (if e = (insert s.2.1 s.1, s.2.2) then 1 else 0)
    - (if e = (insert s.2.2 s.1, s.2.1) then 1 else 0) - (if e = (s.1, s.2.2) then 1 else 0)

/-- For each `i` the squares `[{v}, {i, i+1, i+3}]` and the cap `[∅, {i, i+1}]`. -/
def square : Fin 20 → Finset (Fin 5) × Fin 5 × Fin 5 := ![
  ({0}, 1, 3), ({1}, 0, 3), ({3}, 0, 1), (∅, 0, 1),
  ({1}, 2, 4), ({2}, 1, 4), ({4}, 1, 2), (∅, 1, 2),
  ({2}, 0, 3), ({3}, 0, 2), ({0}, 2, 3), (∅, 2, 3),
  ({3}, 1, 4), ({4}, 1, 3), ({1}, 3, 4), (∅, 3, 4),
  ({4}, 0, 2), ({0}, 2, 4), ({2}, 0, 4), (∅, 0, 4)]

/-- Every edge lies in none or in two of the squares, and forty edges occur. -/
theorem incidence :
    (∀ e, (univ.filter fun k => coeff (square k) e ≠ 0).card = 0 ∨
      (univ.filter fun k => coeff (square k) e ≠ 0).card = 2) ∧
    (univ.filter fun e => ∃ k, coeff (square k) e ≠ 0).card = 40 := by
  decide +kernel

/-- The sum of the squares is zero modulo two. -/
theorem even : ∀ e, ((∑ k, coeff (square k) e : ℤ) : ZMod 2) = 0 := by
  decide +kernel

/-- Twenty edges on which the squares stay independent. -/
def edge : Fin 20 → Finset (Fin 5) × Fin 5 := ![
  (∅, 0), (∅, 1), (∅, 2), (∅, 3), ({0}, 1),
  ({0}, 2), ({0}, 3), ({1}, 0), ({1}, 2), ({1}, 3),
  ({2}, 0), ({2}, 1), ({2}, 3), ({3}, 0), ({3}, 1),
  ({3}, 2), ({4}, 0), ({4}, 1), ({4}, 2), ({0,2}, 3)]

/-- Twice the inverse of the corresponding minor. -/
def inverse : Fin 20 → Fin 20 → ℤ := ![
  ![0, 1, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1],
  ![0, -1, -1, 0, 1, 0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
  ![0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 1],
  ![0, -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
  ![0, -1, 1, 0, -1, 0, -1, 0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1],
  ![0, 1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1],
  ![-2, -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, -2, 1],
  ![0, 1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
  ![0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
  ![0, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 0, -1],
  ![0, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
  ![0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
  ![0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 1],
  ![2, 1, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 2, 2, -1],
  ![0, -1, -1, 0, 1, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
  ![0, 1, 1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
  ![2, 1, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, -1],
  ![0, 1, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1],
  ![0, -1, -1, 0, -1, 0, -1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, -1],
  ![2, 1, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1]]

theorem certificate : ∀ k m, ∑ p, inverse k p * coeff (square m) (edge p) =
    if k = m then 2 else 0 := by
  decide +kernel

/-- The squares are linearly independent, already on the twenty chosen edges. -/
theorem independent :
    LinearIndependent ℚ (fun k (p : Fin 20) => (coeff (square k) (edge p) : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h : ∑ p, (inverse k p : ℚ) * ∑ m, g m * (coeff (square m) (edge p) : ℚ) = 0 := by
    refine sum_eq_zero fun p _ => ?_
    have := congrFun hg p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [this, mul_zero]
  have c : ∀ m, ∑ p, (inverse k p : ℚ) * (coeff (square m) (edge p) : ℚ) =
      if k = m then 2 else 0 := by
    intro m
    have := certificate k m
    exact_mod_cast this
  have e : ∑ p, (inverse k p : ℚ) * ∑ m, g m * (coeff (square m) (edge p) : ℚ) = 2 * g k := by
    simp only [mul_sum]
    rw [sum_comm]
    calc _ = ∑ m, g m * ∑ p, (inverse k p : ℚ) * (coeff (square m) (edge p) : ℚ) := by
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun p _ => by ring
      _ = 2 * g k := by simp [c, mul_comm]
  rw [e] at h
  simpa using h

end FiveCube
