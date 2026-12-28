import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A lower bound for `log det` of a positive matrix whose off-diagonal part is small in
Hilbert-Schmidt norm. Small eigenvalues only enter through the logarithm of a crude bound. -/
noncomputable section
namespace Dense
open Real Matrix Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma log_ge {x m : ℝ} (hm : 0 < m) (hx : m ≤ x) :
    (x - 1) - (2 + 4 * |log m|) * (x - 1) ^ 2 ≤ log x := by
  have hx0 := hm.trans_le hx
  have habs := abs_nonneg (log m)
  have hsq := sq_nonneg (x - 1)
  rcases le_total (1/2) x with h | h
  · have h1 := one_sub_inv_le_log_of_pos hx0
    have h2 : 1 - x⁻¹ = (x - 1) - (x - 1) ^ 2 * x⁻¹ := by field_simp; ring
    have h3 : x⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hx0 two_pos]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hsq
    have h5 := mul_nonneg habs hsq
    linarith
  · have h1 : log m ≤ log x := log_le_log hm hx
    have h2 : (1:ℝ)/4 ≤ (x - 1) ^ 2 := by nlinarith
    have h3 := neg_abs_le (log m)
    have h5 := mul_le_mul_of_nonneg_left h2 habs
    linarith

/-- Spectral form for a symmetric matrix bounded below by `m`. -/
theorem logdet_sym (N : Matrix ι ι ℝ) (hN : N.IsHermitian) {m : ℝ} (hm : 0 < m)
    (low : ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ x ⬝ᵥ N *ᵥ x) :
    0 < N.det ∧
    (N - 1).trace - (2 + 4 * |log m|) * ((N - 1) * (N - 1)).trace ≤ log N.det := by
  have ev : ∀ i, m ≤ hN.eigenvalues i := by
    intro i
    have h1 := low (hN.eigenvectorBasis i)
    have h2 := hN.mulVec_eigenvectorBasis i
    have h3 : ∑ j, (hN.eigenvectorBasis i) j ^ 2 = 1 := by
      have := hN.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq, sqrt_eq_one] at this
      simpa using this
    rw [h3] at h1
    have h4 : (hN.eigenvectorBasis i : ι → ℝ) ⬝ᵥ N *ᵥ (hN.eigenvectorBasis i : ι → ℝ) =
        hN.eigenvalues i := by
      rw [h2]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      calc _ = hN.eigenvalues i * ∑ j, (hN.eigenvectorBasis i) j ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by rw [h3, mul_one]
    linarith
  have pos : ∀ i, 0 < hN.eigenvalues i := fun i => hm.trans_le (ev i)
  have hdet : N.det = ∏ i, hN.eigenvalues i := by simpa using hN.det_eq_prod_eigenvalues
  have ht : N.trace = ∑ i, hN.eigenvalues i := by simpa using hN.trace_eq_sum_eigenvalues
  have ht2 : (N * N).trace = ∑ i, hN.eigenvalues i ^ 2 := by
    let U : Matrix ι ι ℝ := hN.eigenvectorUnitary
    have hU : star U * U = 1 := (mem_unitaryGroup_iff').mp hN.eigenvectorUnitary.2
    have hs : N = U * diagonal hN.eigenvalues * star U := by
      have := hN.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply] using this
    have : N * N = U * (diagonal hN.eigenvalues * diagonal hN.eigenvalues) * star U := by
      conv_lhs => rw [hs]
      calc _ = U * diagonal hN.eigenvalues * (star U * U) * diagonal hN.eigenvalues * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨hdet ▸ prod_pos fun i _ => pos i, ?_⟩
  have e1 : (N - 1).trace = ∑ i, (hN.eigenvalues i - 1) := by
    rw [trace_sub, ht, trace_one, sum_sub_distrib]; simp
  have e2 : ((N - 1) * (N - 1)).trace = ∑ i, (hN.eigenvalues i - 1) ^ 2 := by
    have : (N - 1) * (N - 1) = N * N - N - N + 1 := by noncomm_ring
    rw [this, trace_add, trace_sub, trace_sub, ht, ht2, trace_one, ← sum_sub_distrib,
      ← sum_sub_distrib]
    have : (Fintype.card ι : ℝ) = ∑ _i : ι, (1:ℝ) := by simp
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, hdet, log_prod fun i _ => (pos i).ne', mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => log_ge hm (ev i)

/-- Normalized form. `m` bounds the matrix below, `c ≤ A i i ≤ M`, and `q` bounds the squared
off-diagonal entries in each row. -/
theorem logdet (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j = A j i) {m c M q : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hM : 0 < M)
    (low : ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x)
    (dl : ∀ i, c ≤ A i i) (du : ∀ i, A i i ≤ M)
    (off : ∀ i, ∑ j ∈ univ.erase i, A i j ^ 2 ≤ q) :
    0 < A.det ∧
    ∑ i, log (A i i) - (2 + 4 * |log (m / M)|) * (Fintype.card ι * (q / c ^ 2)) ≤ log A.det := by
  have dp : ∀ i, 0 < A i i := fun i => hc.trans_le (dl i)
  let r : ι → ℝ := fun i => (√(A i i))⁻¹
  have rp : ∀ i, 0 < r i := fun i => inv_pos.mpr (sqrt_pos.mpr (dp i))
  have r2 : ∀ i, r i ^ 2 = (A i i)⁻¹ := fun i => by simp [r, inv_pow, sq_sqrt (dp i).le]
  let N := diagonal r * A * diagonal r
  have Nij : ∀ i j, N i j = r i * A i j * r j := fun i j => by
    simp [N, mul_diagonal, diagonal_mul]
  have hN : N.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, Nij, hA j i]; ring
  have lowN : ∀ x : ι → ℝ, m / M * ∑ i, x i ^ 2 ≤ x ⬝ᵥ N *ᵥ x := by
    intro x
    have h := low fun i => r i * x i
    have e : x ⬝ᵥ N *ᵥ x = (fun i => r i * x i) ⬝ᵥ A *ᵥ (fun i => r i * x i) := by
      simp only [dotProduct, mulVec, Nij, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e]
    refine le_trans ?_ h
    rw [div_mul_eq_mul_div, mul_div_assoc, sum_div]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hm.le
    rw [mul_pow, r2, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (dp i) (du i)) (sq_nonneg _)
  obtain ⟨p, h⟩ := logdet_sym N hN (div_pos hm hM) lowN
  have dN : N.det = (∏ i, r i) ^ 2 * A.det := by
    simp only [N, det_mul, det_diagonal]; ring
  have pr : 0 < ∏ i, r i := prod_pos fun i _ => rp i
  have pA : 0 < A.det := by
    rw [dN] at p; exact (pos_iff_pos_of_mul_pos p).mp (by positivity)
  refine ⟨pA, ?_⟩
  have e0 : ∀ i j, (N - 1 : Matrix ι ι ℝ) i j = r i * A i j * r j - if i = j then 1 else 0 :=
    fun i j => by rw [Matrix.sub_apply, Matrix.one_apply, Nij]
  have t1 : (N - 1).trace = 0 := by
    change ∑ i, (N - 1 : Matrix ι ι ℝ) i i = 0
    refine sum_eq_zero fun i _ => ?_
    rw [e0, ite_eq_left rfl]
    have : r i * A i i * r i = r i ^ 2 * A i i := by ring
    rw [this, r2, inv_mul_cancel₀ (dp i).ne', sub_self]
  have t2 : ((N - 1) * (N - 1)).trace ≤ Fintype.card ι * (q / c ^ 2) := by
    have : (Fintype.card ι : ℝ) * (q / c ^ 2) = ∑ _i : ι, q / c ^ 2 := by simp
    rw [this]
    change ∑ i, ((N - 1) * (N - 1) : Matrix ι ι ℝ) i i ≤ _
    refine sum_le_sum fun i _ => ?_
    rw [Matrix.mul_apply]
    have h1 : ∀ j, (N - 1 : Matrix ι ι ℝ) i j * (N - 1 : Matrix ι ι ℝ) j i = if j = i then 0 else (r i ^ 2 * r j ^ 2) * A i j ^ 2 := by
      intro j
      split_ifs with hij
      · subst hij
        have : r j * A j j * r j = r j ^ 2 * A j j := by ring
        rw [e0, ite_eq_left rfl, this, r2, inv_mul_cancel₀ (dp j).ne', sub_self, zero_mul]
      · rw [e0, e0, ite_eq_right hij, ite_eq_right (Ne.symm hij), hA j i]; ring
    rw [sum_congr rfl fun j _ => h1 j]
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [ite_true, zero_add]
    calc _ ≤ ∑ j ∈ univ.erase i, (c ^ 2)⁻¹ * A i j ^ 2 := by
          refine sum_le_sum fun j hj => ?_
          rw [ite_eq_right (ne_of_mem_erase hj), r2, r2, sq c, mul_inv]
          have := inv_anti₀ hc (dl i)
          have := inv_anti₀ hc (dl j)
          have := (inv_pos.mpr (dp i)).le
          have := (inv_pos.mpr (dp j)).le
          gcongr
      _ ≤ _ := by
          rw [← mul_sum, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (off i) (by positivity)
  have ld : log N.det = log A.det - ∑ i, log (A i i) := by
    rw [dN, log_mul (by positivity) pA.ne', ← prod_pow, log_prod fun i _ => by
      have := rp i; positivity]
    simp only [r2, log_inv, sum_neg_distrib]; ring
  rw [ld, t1] at h
  have hk : 0 ≤ 2 + 4 * |log (m / M)| := by positivity
  have := mul_le_mul_of_nonneg_left t2 hk
  linarith

end Dense
