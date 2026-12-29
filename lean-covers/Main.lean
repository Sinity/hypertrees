/- SPDX-License-Identifier: Apache-2.0 -/
import Covers.Assemble

/-! The theorems. Their statements are in `Statement.lean`. -/
namespace Kalai

/-- Stage 1. For fixed `d ≥ 2` a uniform set of `C(n-1,d)` facets which covers all ridges is a rational
hypertree with probability at most `exp(-c C(n,d))`, with some `c > 0` which depends on `d` only. -/
theorem rare : Rare := Covers.rare

/-- Stage 2. The exponent is `I_a + γ₀`, for hypertrees and for sets which can be matched to distinct ridges. -/
theorem cover_rate : CoverRate := Covers.coverRate

end Kalai
