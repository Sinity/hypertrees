/- SPDX-License-Identifier: Apache-2.0 -/
import Asymptotic

/-! The exponential upper bound for all collapsible supports, with free parameters. -/
noncomputable section
namespace Rarity
open Finset Collapse Filter
open scoped Classical Nat Topology
variable {p : ℕ}

lemma facets_card (n k : ℕ) : (facets (Fin n) k).card = n.choose (k+1) := by
  simp [facets, card_powersetCard]

lemma ridges_card (n k : ℕ) : Fintype.card (Ridge (Fin n) k) = n.choose k := by
  simp [Ridge]

lemma roots_card {n : ℕ} (hn : 1 ≤ n) (S : Finset (Ridge (Fin n) (p+1)))
    (hS : S.card = slots n (p+1)) : (univ \ S).card = (n-1).choose p := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, ridges_card, hS, slots]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.choose_succ_succ]
  simp

/-- A log-scale bound for the size of the structured family. -/
lemma family_exp {n R : ℕ} (hn : 3 ≤ n) :
    ((family (Fin n) p R).card : ℝ) ≤ Real.exp (R + (p+1) * (n : ℝ) ^ p * R +
      2 ^ ((p+1) * R) * ((p+2) * Real.log n)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := family_card (V := Fin n) (p := p) R
  rw [Fintype.card_fin] at h
  have h1 : (n ^ (p+1) + 1 : ℕ) ≤ n ^ (p+2) := by
    have : 1 ≤ n ^ (p+1) := Nat.one_le_pow _ _ (by omega)
    calc n ^ (p+1) + 1 ≤ n ^ (p+1) * 2 := by omega
      _ ≤ n ^ (p+1) * n := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h2 : ((family (Fin n) p R).card : ℝ) ≤
      R * ((2 : ℝ) ^ ((p+1) * n ^ p * R) * ((n : ℝ) ^ (p+2)) ^ (2 ^ ((p+1) * R))) := by
    have h3 := h.trans (Nat.mul_le_mul_left R (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)))
    exact_mod_cast h3
  refine h2.trans ?_
  have e1 : (R : ℝ) ≤ Real.exp R := by linarith [Real.add_one_le_exp (R : ℝ)]
  have e2 : (2 : ℝ) ^ ((p+1) * n ^ p * R) ≤ Real.exp ((p+1) * (n : ℝ) ^ p * R) := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) this _).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]
    push_cast; congr 1; ring
  have e3 : ((n : ℝ) ^ (p+2)) ^ (2 ^ ((p+1) * R)) =
      Real.exp (2 ^ ((p+1) * R) * ((p+2) * Real.log n)) := by
    have : (n : ℝ) ^ (p+2) = Real.exp ((p+2) * Real.log n) := by
      conv_lhs => rw [← Real.exp_log n0]
      rw [← Real.exp_natCast_mul]; push_cast; rfl
    rw [this, ← Real.exp_natCast_mul]; push_cast; rfl
  rw [e3, Real.exp_add, Real.exp_add, mul_assoc (Real.exp (R : ℝ))]
  exact mul_le_mul e1 (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le) (by positivity)
    (Real.exp_pos _).le

/-- The root choices cost `e^{o(s)}`. -/
lemma roots_exp {n : ℕ} (hn : 1 ≤ n) :
    ((n.choose (p+1)).choose (slots n (p+1)) : ℝ) ≤
      Real.exp (((n-1).choose p : ℝ) * ((p+1) * Real.log n)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : n.choose (p+1) = (n-1).choose p + slots n (p+1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.choose_succ_succ]; simp [slots]
  have h : (n.choose (p+1)).choose (slots n (p+1)) ≤ (n ^ (p+1)) ^ ((n-1).choose p) := by
    rw [Nat.choose_symm_of_eq_add (by rw [e, add_comm])]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.choose_le_pow _ _) _)
  have h' : ((n.choose (p+1)).choose (slots n (p+1)) : ℝ) ≤
      ((n : ℝ) ^ (p+1)) ^ ((n-1).choose p) := by exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  have : (n : ℝ) ^ (p+1) = Real.exp ((p+1) * Real.log n) := by
    conv_lhs => rw [← Real.exp_log n0]
    rw [← Real.exp_natCast_mul]; push_cast; rfl
  rw [this, ← Real.exp_natCast_mul]

/-- Collecting the exponents. All terms of lower order are absorbed by `P L`. -/
lemma exponents {a d s Z P L l q T β τ u ε K x y X R c : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ d)
    (s0 : 0 ≤ s) (Z0 : 0 ≤ Z) (ZP : Z ≤ P) (P1 : 1 ≤ P) (L1 : 1 ≤ L) (hl : 0 ≤ l) (hq : 0 ≤ q)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hx : x = (Z + s) / a) (hy : y ≤ T * ((Z + s) / a) + 1) (hX : s * τ ≤ X)
    (hτ : β * (u - τ) ≤ ε / 2)
    (small : (d + R + d * R + c * a + l + q * T + 2 * q) * (P * L) ≤ ε / 2 * s) :
    Z * (d * L) + (R + d * P * R + c * (a * L)) + s * (L - K) + (l * x + q * (y + 1) - β * X) ≤
      s * (L - (K - l / a) + q * T / a - β * u + ε) := by
  have a0 : 0 < a := by linarith
  have PL : P ≤ P * L := le_mul_of_one_le_right (by linarith) L1
  have LPL : L ≤ P * L := le_mul_of_one_le_left (by linarith) P1
  have oPL : 1 ≤ P * L := P1.trans PL
  have Za : Z / a ≤ P * L := (div_le_self Z0 ha).trans (ZP.trans PL)
  have i1 : Z * (d * L) ≤ d * (P * L) := by
    calc Z * (d * L) ≤ P * (d * L) := by gcongr
      _ = _ := by ring
  have i2 : R ≤ R * (P * L) := le_mul_of_one_le_right hR oPL
  have i3 : d * P * R ≤ d * R * (P * L) := by
    calc d * P * R = d * R * P := by ring
      _ ≤ _ := by gcongr
  have i4 : c * (a * L) ≤ c * a * (P * L) := by
    calc c * (a * L) = c * a * L := by ring
      _ ≤ _ := by gcongr
  have i5 : l * x ≤ s * (l / a) + l * (P * L) := by
    calc l * x = s * (l / a) + l * (Z / a) := by rw [hx]; ring
      _ ≤ _ := by gcongr
  have i6 : q * (y + 1) ≤ s * (q * T / a) + q * T * (P * L) + 2 * q * (P * L) := by
    calc q * (y + 1) ≤ q * (T * ((Z + s) / a) + 1 + 1) := by gcongr
      _ = s * (q * T / a) + q * T * (Z / a) + 2 * q * 1 := by ring
      _ ≤ _ := by gcongr
  have i7 : β * (s * τ) ≤ β * X := by gcongr
  have i8 : s * (β * (u - τ)) ≤ s * (ε / 2) := by gcongr
  linarith

/-- Collapsible supports with a hypertree's number of facets. -/
def collapseCount (n d : ℕ) : ℕ :=
  (allSupports (inc (V := Fin n) (d := d)) (facets (Fin n) d) (slots n d)).card

theorem numerator (hp : 1 ≤ p) {l q κ t : ℝ} (hl : 0 < l) (hq : 0 < q) (hκ : 0 ≤ κ)
    (ht0 : 0 < t) (ht1 : t < 1) (hβ : 0 ≤ q * κ - tilt l / q * psi (q * κ))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (collapseCount n (p+1) : ℝ) ≤ Real.exp ((slots n (p+1) : ℝ) *
        (Real.log n - obj ((p : ℝ) + 2) l + q * t ^ (p+2) / (p+2) -
          (q * κ - tilt l / q * psi (q * κ)) * t ^ (p+1) + ε)) := by
  set β := q * κ - tilt l / q * psi (q * κ) with hβd
  have K0 := tilt_pos hl
  set T := t ^ (p+2) with hT
  have T0 : 0 < T := by positivity
  have T1 : T ≤ 1 := pow_le_one₀ ht0.le ht1.le
  have t1 : t ^ (p+1) ≤ 1 := pow_le_one₀ ht0.le ht1.le
  have tp : 0 < t ^ (p+1) := by positivity
  -- a slightly smaller energy level
  obtain ⟨τ, τ0, τ1, hτ⟩ : ∃ τ, 0 ≤ τ ∧ τ < t ^ (p+1) ∧ β * (t ^ (p+1) - τ) ≤ ε / 2 := by
    set δ := min (1/2) (ε / (2 * (β + 1))) with hδ
    have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have δ1 : δ ≤ 1/2 := min_le_left _ _
    have δ2 : δ ≤ ε / (2 * (β + 1)) := min_le_right _ _
    refine ⟨t ^ (p+1) * (1 - δ), by nlinarith, by nlinarith, ?_⟩
    have h1 : β * δ ≤ ε / 2 := by
      rw [le_div_iff₀ (by positivity)] at δ2
      nlinarith
    have h2 : β * (t ^ (p+1) - t ^ (p+1) * (1 - δ)) = t ^ (p+1) * (β * δ) := by ring
    rw [h2]
    have : 0 ≤ β * δ := mul_nonneg hβ δ0.le
    nlinarith
  set e : ℝ := ((p : ℝ) + 2) / (p + 1) with he
  have e0 : 0 < e := by positivity
  have pe : ((p : ℝ) + 1) * e = p + 2 := by rw [he]; field_simp
  have powe : ∀ y : ℝ, 0 ≤ y → (y ^ (p+1)) ^ e = y ^ (p+2) := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    push_cast
    rw [pe]
    exact_mod_cast Real.rpow_natCast y (p+2)
  have gap : 0 < T - τ ^ e := by
    have := Real.rpow_lt_rpow τ0 τ1 e0
    rw [powe t ht0.le] at this
    linarith
  set g := T - τ ^ e with hg
  obtain ⟨R, hR, hRg⟩ : ∃ R : ℕ, 0 < R ∧ ((p : ℝ) + 2) / √R ≤ g / 3 := by
    refine ⟨⌈(3 * ((p : ℝ) + 2) / g) ^ 2⌉₊ + 1, Nat.succ_pos _, ?_⟩
    have h1 : 3 * ((p : ℝ) + 2) / g ≤ √((⌈(3 * ((p : ℝ) + 2) / g) ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      push_cast
      linarith [Nat.le_ceil ((3 * ((p : ℝ) + 2) / g) ^ 2)]
    have h0 : 0 < 3 * ((p : ℝ) + 2) / g := by positivity
    rw [div_le_iff₀ (h0.trans_le h1)]
    calc (p : ℝ) + 2 = g / 3 * (3 * ((p : ℝ) + 2) / g) := by field_simp
      _ ≤ _ := by gcongr
  set C : ℝ := (p+1) + R + (p+1) * R + 2 ^ ((p+1) * R) * (p+2) + l + q * T + 2 * q with hC
  have C0 : 0 ≤ C := by positivity
  filter_upwards [level p T0.le T1 (div_pos gap (by norm_num : (0:ℝ) < 3)),
    negligible p C0 (half_pos hε), eventually_ge_atTop (p+3)] with n h1 h2 h3
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcard : p + 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  set s := slots n (p+1) with hs
  set Z := (n-1).choose p with hZ
  set M := n.choose (p+2) with hM
  set b := n - (p+1) with hb
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have bn : (b : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have f2 : (0 : ℝ) < ((p+2)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have f1 : (0 : ℝ) < ((p+1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  set m := ⌈T * (M : ℝ)⌉₊ with hm
  have m1 : T * M ≤ m := Nat.le_ceil _
  have m2 : (m : ℝ) ≤ T * M + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hi : m ≤ M := by
    rw [hm, Nat.ceil_le]
    nlinarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  have npow : (0 : ℝ) < (n : ℝ) ^ (p+2) := by positivity
  have τe : 0 ≤ τ ^ e := Real.rpow_nonneg τ0 _
  have lo : Z * b < m := by
    have : (0 : ℝ) < T * M - Z * b := by
      have h : 0 < (T - g / 3) * (n : ℝ) ^ (p+2) := by
        refine mul_pos ?_ npow
        linarith
      exact (mul_pos_iff_of_pos_left f2).mp (h.trans_le h1)
    exact_mod_cast (by linarith : (Z : ℝ) * b < m)
  set B := ((family (Fin n) p R).card : ℝ) * ((b : ℝ) / tilt l) ^ s *
    Real.exp (l * ((M : ℝ) / b) + q * (m / b + 1) - β * (τ * (n : ℝ) ^ (p+1) / ((p+1)! : ℝ)))
    with hB
  have B0 : 0 ≤ B := by positivity
  have cap : ∀ S : Finset (Ridge (Fin n) (p+1)), S.card = s →
      (codes inc S (facets (Fin n) (p+1)) (Fintype.card (Fin n) - (p+1))).card ≤ ⌊B⌋₊ := by
    intro S hS
    have hZS : (univ \ S).card = Z := roots_card (by omega) S hS
    refine Nat.le_floor ?_
    have h := codes_bound hp hcard S (m := m) hR
      (by rw [hZS, Fintype.card_fin]; exact lo) (by rw [facets_card]; exact hi)
      (Qmin := τ * (n : ℝ) ^ (p+1)) hl hq hκ hβ (by
        intro Q hQ0 hQ
        by_contra hlt
        push Not at hlt
        have h4 := Real.rpow_le_rpow hQ0 hlt.le e0.le
        rw [Real.mul_rpow τ0 (by positivity), powe n n0.le] at h4
        rw [hZS, Fintype.card_fin] at hQ
        have h5 : ((p+2)! : ℝ) * (T * M - Z * (b : ℝ)) ≤ ((p+2)! : ℝ) * (m - Z * (b : ℝ)) := by
          gcongr
        have h6 : ((p : ℝ) + 2) * (n : ℝ) ^ (p+2) / √R ≤ g / 3 * (n : ℝ) ^ (p+2) := by
          calc _ = ((p : ℝ) + 2) / √R * (n : ℝ) ^ (p+2) := by ring
            _ ≤ _ := by gcongr
        have h7 := h1.trans (h5.trans (hQ.trans (add_le_add h4 h6)))
        have h8 : 0 < g / 3 * (n : ℝ) ^ (p+2) := by positivity
        have h9 : (T - g / 3) * (n : ℝ) ^ (p+2) = (τ ^ e + g / 3) * (n : ℝ) ^ (p+2) +
            g / 3 * (n : ℝ) ^ (p+2) := by rw [hg]; ring
        linarith)
    rw [hS, facets_card, Fintype.card_fin] at h
    rw [Fintype.card_fin]
    exact h
  have total := Collapse.simplex (V := Fin n) (by rw [Fintype.card_fin]; omega) s ⌊B⌋₊ cap
  rw [Fintype.card_fin] at total
  have total' : (collapseCount n (p+1) : ℝ) ≤ ((n.choose (p+1)).choose s : ℝ) * B := by
    calc (collapseCount n (p+1) : ℝ) ≤ (((n.choose (p+1)).choose s * ⌊B⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast total
      _ ≤ _ := by push_cast; gcongr; exact Nat.floor_le B0
  refine total'.trans ?_
  have main : (b / tilt l : ℝ) ^ s ≤ Real.exp (s * (Real.log n - Real.log (tilt l))) := by
    rw [← Real.log_div n0.ne' K0.ne', Real.exp_natCast_mul, Real.exp_log (by positivity)]
    gcongr
  have r1 := roots_exp (p := p) (n := n) (by omega)
  have r2 := family_exp (p := p) (n := n) (R := R) (by omega)
  have prodle : ((n.choose (p+1)).choose s : ℝ) * B ≤
      Real.exp ((Z : ℝ) * ((p+1) * Real.log n)) * (Real.exp (R + (p+1) * (n : ℝ) ^ p * R +
        2 ^ ((p+1) * R) * ((p+2) * Real.log n)) *
        Real.exp (s * (Real.log n - Real.log (tilt l))) *
        Real.exp (l * ((M : ℝ) / b) + q * (m / b + 1) -
          β * (τ * (n : ℝ) ^ (p+1) / ((p+1)! : ℝ)))) := by
    rw [hB]; gcongr
  refine prodle.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  -- arithmetic of the exponents
  have b0 : (0 : ℝ) < b := by linarith
  have split : (n.choose (p+1) : ℝ) = Z + s := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [hZ, hs, hk]
    rw [Nat.choose_succ_succ]; simp [slots]
  have Mb : (M : ℝ) / b = (Z + s) / ((p : ℝ) + 2) := by
    rw [← split, div_eq_div_iff b0.ne' (by positivity)]
    have := Nat.choose_succ_right_eq n (p+1)
    exact_mod_cast this
  have L1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0]
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    linarith [Real.exp_one_lt_three]
  set L := Real.log n with hL
  set P := (n : ℝ) ^ p with hP
  have P1 : 1 ≤ P := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
  have ZP : (Z : ℝ) ≤ P := by
    have := (Nat.choose_le_pow (n-1) p).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) p)
    rw [hP]; exact_mod_cast this
  have Z0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have q1 : (m : ℝ) / b ≤ T * ((Z + s) / ((p : ℝ) + 2)) + 1 := by
    rw [← Mb]
    have : (1 : ℝ) / b ≤ 1 := by rw [div_le_one b0]; exact b1
    calc (m : ℝ) / b ≤ (T * M + 1) / b := by gcongr
      _ = T * (M / b) + 1 / b := by ring
      _ ≤ _ := by linarith
  have q2 : (s : ℝ) * τ ≤ τ * (n : ℝ) ^ (p+1) / ((p+1)! : ℝ) := by
    rw [le_div_iff₀ f1]
    have h5 := choose_upper n (p+1)
    rw [split] at h5
    have h6 : ((p+1)! : ℝ) * s ≤ (n : ℝ) ^ (p+1) :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left Z0) f1.le).trans h5
    calc (s : ℝ) * τ * ((p+1)! : ℝ) = τ * (((p+1)! : ℝ) * s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 τ0
  have obje : obj ((p : ℝ) + 2) l = Real.log (tilt l) - l / (p+2) := rfl
  rw [obje]
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have := exponents (K := Real.log (tilt l)) (u := t ^ (p+1)) (by linarith : (1:ℝ) ≤ p + 2)
    (by linarith : (0:ℝ) ≤ p + 1) s0 Z0 ZP P1 L1 hl.le hq.le T0.le hβ (Nat.cast_nonneg R)
    (by positivity : (0:ℝ) ≤ 2 ^ ((p+1) * R)) Mb q1 q2 hτ h2
  linarith

end Rarity
