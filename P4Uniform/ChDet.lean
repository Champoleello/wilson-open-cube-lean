import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Determinant of a small perturbation of the identity

`|log |det (1 + R)| - tr R| ≤ 4 ‖R‖²_HS` when `‖R x‖ ≤ ‖x‖ / 2`.
-/

open Finset Matrix

namespace P4
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem log_two_sided {x : ℝ} (hx : 1 / 4 ≤ x) : |Real.log x - (x - 1)| ≤ 3 * (x - 1) ^ 2 := by
  have p : 0 < x := by linarith
  have up := Real.log_le_sub_one_of_pos p
  have lo := Real.one_sub_inv_le_log_of_pos p
  rw [abs_le]
  refine ⟨?_, by nlinarith [sq_nonneg (x - 1)]⟩
  rcases le_total (1 / 2) x with h | h
  · have : x - 1 - 3 * (x - 1) ^ 2 ≤ 1 - x⁻¹ := by
      have e : 1 - x⁻¹ - (x - 1 - 3 * (x - 1) ^ 2) = (x - 1) ^ 2 * (3 * x - 1) * x⁻¹ := by field_simp; ring
      have : 0 ≤ (x - 1) ^ 2 * (3 * x - 1) * x⁻¹ := by
        have : 0 ≤ 3 * x - 1 := by linarith
        positivity
      linarith
    linarith
  · -- use `log x = 2 log √x`
    have s := Real.one_sub_inv_le_log_of_pos (Real.sqrt_pos.2 p)
    rw [Real.log_sqrt p.le] at s
    obtain ⟨y, hy⟩ : ∃ y, y = √x := ⟨_, rfl⟩
    have y2 : y ^ 2 = x := by rw [hy]; exact Real.sq_sqrt p.le
    have y0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 p
    rw [← hy] at s
    have y1 : 1 / 2 ≤ y := by nlinarith
    have yi : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ y0 two_pos]; linarith
    have ym : y * y⁻¹ = 1 := mul_inv_cancel₀ y0.ne'
    have y3 : y ≤ 3 / 4 := by nlinarith
    have k : y ^ 2 - 1 - 3 * (y ^ 2 - 1) ^ 2 ≤ 2 * (1 - y⁻¹) := by
      have e : 2 * (1 - y⁻¹) - (y ^ 2 - 1 - 3 * (y ^ 2 - 1) ^ 2) = (1 - y) * y⁻¹ * (-2 + y * (1 + y) + 3 * y * (1 - y) * (1 + y) ^ 2) := by
        field_simp; ring
      have q : 0 ≤ -2 + y * (1 + y) + 3 * y * (1 - y) * (1 + y) ^ 2 := by
        have a : 3 / 16 ≤ y * (1 - y) := by nlinarith
        have b : 9 / 4 ≤ (1 + y) ^ 2 := by nlinarith
        have c := mul_le_mul a b (by norm_num) (by linarith)
        nlinarith
      have : 0 ≤ (1 - y) * y⁻¹ * (-2 + y * (1 + y) + 3 * y * (1 - y) * (1 + y) ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) (inv_pos.2 y0).le) q
      linarith
    rw [y2] at k
    linarith

theorem trace_tt (M : Matrix ι ι ℝ) : (Mᵀ * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (sq _).symm

/-- Hilbert-Schmidt norm squared. -/
def hs2 (M : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem hs2_nonneg (M : Matrix ι ι ℝ) : 0 ≤ hs2 M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem hs2_add (A B C : Matrix ι ι ℝ) : hs2 (A + B + C) ≤ 3 * (hs2 A + hs2 B + hs2 C) := by
  unfold hs2
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j), sq_nonneg (B i j - C i j), sq_nonneg (A i j - C i j)]

theorem hs2_tr (A : Matrix ι ι ℝ) : hs2 Aᵀ = hs2 A := by unfold hs2; exact sum_comm

/-- `‖R M‖²_HS ≤ k ‖M‖²_HS`. -/
theorem hs2_mul {R : Matrix ι ι ℝ} {k : ℝ} (h : ∀ x, ∑ i, (R *ᵥ x) i ^ 2 ≤ k * ∑ i, x i ^ 2) (M : Matrix ι ι ℝ) :
    hs2 (R * M) ≤ k * hs2 M := by
  rw [← hs2_tr, ← hs2_tr M]
  unfold hs2
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have := h fun i => M i j
  simpa only [transpose_apply, mul_apply, mulVec, dotProduct] using this

/-- **Determinant bound.** -/
theorem det_near {R : Matrix ι ι ℝ} (h : ∀ x, ∑ i, (R *ᵥ x) i ^ 2 ≤ 1 / 4 * ∑ i, x i ^ 2) :
    (1 + R).det ≠ 0 ∧ |Real.log |(1 + R).det| - R.trace| ≤ 28 * hs2 R := by
  obtain ⟨S, hS⟩ : ∃ S, S = (1 + R)ᵀ * (1 + R) := ⟨_, rfl⟩
  have herm : S.IsHermitian := by
    rw [hS, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  -- lower bound for the form
  have low : ∀ x, 1 / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ S *ᵥ x := by
    intro x
    have e : x ⬝ᵥ S *ᵥ x = ∑ i, (x i + (R *ᵥ x) i) ^ 2 := by
      rw [hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, add_mulVec, one_mulVec]
      exact sum_congr rfl fun i _ => (sq _).symm
    have e2 : x ⬝ᵥ x = ∑ i, x i ^ 2 := sum_congr rfl fun i _ => (sq _).symm
    have a := h x
    have b : ∑ i, x i ^ 2 ≤ 2 * ∑ i, (x i + (R *ᵥ x) i) ^ 2 + 2 * ∑ i, (R *ᵥ x) i ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + 2 * (R *ᵥ x) i)]
    rw [e, e2]; linarith
  have ev : ∀ i, 1 / 4 ≤ herm.eigenvalues i := by
    intro i
    obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = (herm.eigenvectorBasis i).ofLp := ⟨_, rfl⟩
    have e1 : S *ᵥ v = herm.eigenvalues i • v := by rw [hv]; exact herm.mulVec_eigenvectorBasis i
    have e2 : v ⬝ᵥ v = 1 := by
      have := herm.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖herm.eigenvectorBasis i‖ ^ 2 = 1 := by rw [this]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h2
      rw [hv]; simpa [dotProduct, sq] using h2
    have := low v
    rwa [e1, dotProduct_smul, e2, smul_eq_mul, mul_one, mul_one] at this
  have d1 : S.det = (1 + R).det ^ 2 := by rw [hS, det_mul, det_transpose, sq]
  have d2 : S.det = ∏ i, herm.eigenvalues i := by simpa using herm.det_eq_prod_eigenvalues
  have pos : 0 < S.det := by rw [d2]; exact prod_pos fun i _ => by linarith [ev i]
  have ne : (1 + R).det ≠ 0 := fun h0 => by rw [d1, h0] at pos; norm_num at pos
  refine ⟨ne, ?_⟩
  have l1 : 2 * Real.log |(1 + R).det| = ∑ i, Real.log (herm.eigenvalues i) := by
    rw [← Real.log_prod fun i _ => by linarith [ev i], ← d2, d1, ← sq_abs, Real.log_pow]; norm_num
  have t1 : S.trace = ∑ i, herm.eigenvalues i := by simpa using herm.trace_eq_sum_eigenvalues
  have S1 : S - 1 = R + Rᵀ + Rᵀ * R := by rw [hS, transpose_add, transpose_one]; noncomm_ring
  have t2 : ∑ i, (herm.eigenvalues i - 1) = 2 * R.trace + hs2 R := by
    have : (S - 1).trace = ∑ i, (herm.eigenvalues i - 1) := by rw [trace_sub, t1, sum_sub_distrib, trace_one]; simp
    rw [← this, S1, trace_add, trace_add, trace_transpose, trace_tt]; unfold hs2; ring
  -- sum of squares of eigenvalues
  have t3 : ∑ i, (herm.eigenvalues i - 1) ^ 2 = hs2 (S - 1) := by
    obtain ⟨U, hU⟩ : ∃ U : Matrix ι ι ℝ, U = (herm.eigenvectorUnitary : Matrix ι ι ℝ) := ⟨_, rfl⟩
    have u1 : U * Uᵀ = 1 := by
      have := (Unitary.mem_iff.1 herm.eigenvectorUnitary.2).2
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← hU] at this
    have u2 : Uᵀ * U = 1 := mul_eq_one_comm.1 u1
    have sp : S = U * diagonal herm.eigenvalues * Uᵀ := by
      have := herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← hU] at this
      simpa using this
    obtain ⟨D, hD⟩ : ∃ D : Matrix ι ι ℝ, D = diagonal fun i => herm.eigenvalues i - 1 := ⟨_, rfl⟩
    have sp2 : S - 1 = U * D * Uᵀ := by
      have : D = diagonal herm.eigenvalues - 1 := by rw [hD, ← diagonal_one, diagonal_sub]
      rw [this, mul_sub, sub_mul, mul_one, u1, ← sp]
    have tD : Dᵀ = D := by rw [hD, diagonal_transpose]
    have : hs2 (S - 1) = ((S - 1)ᵀ * (S - 1)).trace := (trace_tt _).symm
    rw [this, sp2, transpose_mul, transpose_mul, transpose_transpose, tD]
    have e : U * (D * Uᵀ) * (U * D * Uᵀ) = U * (D * (Uᵀ * U) * D) * Uᵀ := by simp only [Matrix.mul_assoc]
    rw [e, u2, mul_one, trace_mul_comm, ← Matrix.mul_assoc, u2, one_mul, hD, diagonal_mul_diagonal, trace_diagonal]
    exact sum_congr rfl fun _ _ => sq _
  have t4 : hs2 (S - 1) ≤ 9 * hs2 R := by
    rw [S1]
    refine (hs2_add _ _ _).trans ?_
    have h' : ∀ x, ∑ i, (Rᵀ *ᵥ x) i ^ 2 ≤ 1 / 4 * ∑ i, x i ^ 2 := by
      intro x
      obtain ⟨y, hy⟩ : ∃ y, y = Rᵀ *ᵥ x := ⟨_, rfl⟩
      rw [← hy]
      have a : ∑ i, y i ^ 2 = ∑ i, x i * (R *ᵥ y) i := by
        have : y ⬝ᵥ y = x ⬝ᵥ R *ᵥ y := by
          conv_lhs => rw [hy, ← hy]
          rw [dotProduct_mulVec, ← mulVec_transpose, ← hy]
        simpa [dotProduct, sq] using this
      have b := h y
      have c : ∑ i, x i * (R *ᵥ y) i ≤ 1 / 8 * ∑ i, x i ^ 2 + 2 * ∑ i, (R *ᵥ y) i ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 4 * (R *ᵥ y) i)]
      linarith
    have := hs2_mul h' R
    rw [hs2_tr]; nlinarith [hs2_nonneg R]
  have t5 : |∑ i, Real.log (herm.eigenvalues i) - ∑ i, (herm.eigenvalues i - 1)| ≤ 3 * ∑ i, (herm.eigenvalues i - 1) ^ 2 := by
    rw [← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => log_two_sided (ev i))
  rw [← l1, t2, t3] at t5
  have := abs_le.1 t5
  have := hs2_nonneg R
  rw [abs_le]; constructor <;> linarith

end P4
