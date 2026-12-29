/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Kalai's question of 2008 on complexes without isolated faces

Statement of Corollary 3 of `covers.tex` (label `cor:kalai`). The proofs are in `Main.lean`.
The vertex set is `Fin n`. A set `S` of `(d+1)`-subsets stands for the `d`-dimensional complex with a
complete `(d-1)`-skeleton and the facets `S`. -/

noncomputable section
namespace Kalai
open Finset Real

/-- The subsets of `Fin n` with `k` elements. Ridges have `d` and facets `d+1` elements. -/
abbrev Face (n k : ℕ) := {t : Finset (Fin n) // t ∈ powersetCard k univ}

variable {n d : ℕ}

/-- Every ridge is contained in a member of `S`. -/
def Covers (S : Finset (Face n (d+1))) : Prop := ∀ r : Face n d, ∃ e ∈ S, r.1 ⊆ e.1

/-- The bipartite incidence graph `G(S)` of all ridges and the facets in `S`. -/
def incidence (S : Finset (Face n (d+1))) : SimpleGraph (Face n d ⊕ S) :=
  SimpleGraph.fromRel fun u v => ∃ r e, u = .inl r ∧ v = .inr e ∧ r.1 ⊆ e.1.1

/-- The facets in `S` can be matched to distinct ridges contained in them. -/
def Matched (S : Finset (Face n (d+1))) : Prop :=
  ∃ f : S → Face n d, Function.Injective f ∧ ∀ e, (f e).1 ⊆ e.1.1

/-- The boundary map of the augmented simplicial chain complex over `ℚ`, on all subsets of `Fin n`. -/
def boundary (c : Finset (Fin n) → ℚ) (t : Finset (Fin n)) : ℚ :=
  ∑ x, if x ∈ t then 0 else (-1) ^ #{y ∈ t | y < x} * c (insert x t)

/-- The complex: all sets with at most `d` elements and the members of `S`. -/
def faces (S : Finset (Face n (d+1))) : Set (Finset (Fin n)) := {t | #t ≤ d ∨ ∃ e ∈ S, t = e.1}

/-- `S` is a rational hypertree: the reduced rational homology of the complex vanishes, that is,
every cycle on the complex is the boundary of a chain on the complex. -/
def Hypertree (S : Finset (Face n (d+1))) : Prop :=
  ∀ z : Finset (Fin n) → ℚ, (∀ t ∉ faces S, z t = 0) → boundary z = 0 →
    ∃ c : Finset (Fin n) → ℚ, (∀ t ∉ faces S, c t = 0) ∧ boundary c = z

/-- The probability that `B S` holds for a uniform set `S` of `C(n-1,d)` facets with `A S`. -/
def prob (n d : ℕ) (A B : Finset (Face n (d+1)) → Prop) : ℝ :=
  Nat.card {S : Finset (Face n (d+1)) // #S = (n-1).choose d ∧ A S ∧ B S} /
    Nat.card {S : Finset (Face n (d+1)) // #S = (n-1).choose d ∧ A S}

/-- `I_a` with `a = d+1`. -/
def I (d : ℕ) : ℝ := sSup ((fun v : ℝ => log (v / (1 - exp (-v))) - v / (d + 1)) '' Set.Ioi 0)

/-- `F₀` and `F₁`. -/
def F₀ (d : ℕ) (p : ℝ) : ℝ := p * log p / (1 - p) - d * log (1 - p)
def F₁ (d : ℕ) (p : ℝ) : ℝ := F₀ d p + log (1 - p ^ (d+1))

/-- `γ = 1 - log a + min F` over `(0, 1/16]`. -/
def gamma (F : ℕ → ℝ → ℝ) (d : ℕ) : ℝ := 1 - log (d + 1) + sInf (F d '' Set.Ioc 0 (1/16))

/-- `q` is the only point where `F d` attains its minimum over `(0, 1/16]`, and it is interior. -/
def UniqueMin (F : ℕ → ℝ → ℝ) (d : ℕ) (q : ℝ) : Prop :=
  0 < q ∧ q < 1/16 ∧ ∀ p, 0 < p → p ≤ 1/16 → p ≠ q → F d q < F d p

/-- `P n = exp(-(c + o(1)) D)` with `D = C(n,d)`. -/
def Decays (d : ℕ) (P : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
  exp (-(c + ε) * n.choose d) ≤ P n ∧ P n ≤ exp (-(c - ε) * n.choose d)

/-- Stage 1. Hypertrees are exponentially rare among covers. -/
def Rare : Prop := ∀ d ≥ 2, ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
  prob n d Covers Hypertree ≤ exp (-c * n.choose d)

/-- Stage 2. The exact exponent for covers, for hypertrees and for matchable sets. -/
def CoverRate : Prop := ∀ d ≥ 2,
  (∃ p₀, UniqueMin F₀ d p₀ ∧ I d + gamma F₀ d ≥ d * (-p₀ - log (1 - p₀)) ∧
    0 < d * (-p₀ - log (1 - p₀))) ∧
  Decays d (fun n => prob n d Covers Hypertree) (I d + gamma F₀ d) ∧
  Decays d (fun n => prob n d Covers Matched) (I d + gamma F₀ d)

/-- Stage 3. The same for sets with a connected incidence graph. In progress, see `STATUS.md`. -/
def ConnectedRate : Prop := ∀ d ≥ 2,
  (∃ p₁, UniqueMin F₁ d p₁) ∧ 0 < I d + gamma F₁ d ∧
  Decays d (fun n => prob n d (fun S => (incidence S).Connected) Hypertree) (I d + gamma F₁ d)

end Kalai
