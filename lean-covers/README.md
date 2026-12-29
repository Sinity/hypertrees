# Lean 4 proof: Kalai's question of 2008 on covers (Corollary 3, Stages 1 and 2)

Complete, unconditional Lean 4.37.1 proof of the uniform-cover and matchable-set parts of Corollary `cor:kalai` of `covers.tex` (`Kalai.rare` and `Kalai.cover_rate`), plus `Covers.cover_count` (first equation of Theorem `thm:main`). The connected-cover part (`Kalai.ConnectedRate`) is not yet proved in Lean.

- **Statement:** `Statement.lean` (Mathlib definitions only).
- **Main theorems:** `Kalai.rare`, `Kalai.cover_rate`, `Covers.cover_count`, `Covers.matched_upper` in `Main.lean`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`).
- **Build:** `lake exe cache get && bash check.sh`.
- **Verification scope:** Built from source by the author AI session; statements compared against `covers.tex` by an independent AI session. No human mathematical review.
