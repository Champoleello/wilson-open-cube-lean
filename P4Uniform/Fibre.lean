import P4Uniform.Transfer
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Gaussian integral over the fibre

For matrices `J, N` whose joint map `(w, t) ↦ J w + N t` is invertible with determinant of modulus one,
and `B` with `B J = 1`, `B N = 0`, the integral over `t` of the standard Gaussian at `J w + N t` is the
Gaussian density in `w` with covariance `B Bᵀ`.
-/

open MeasureTheory ENNReal Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace P4

variable {E W K : Type*} [Fintype E] [Fintype W] [Fintype K] [DecidableEq E] [DecidableEq W]
  [DecidableEq K]

/-- Squared Euclidean norm. -/
def sqn {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

theorem sqn_dot {ι : Type*} [Fintype ι] (x : ι → ℝ) : sqn x = x ⬝ᵥ x := by
  unfold sqn dotProduct; exact sum_congr rfl fun i _ => sq _

theorem measurable_sqn {ι : Type*} [Fintype ι] : Measurable (sqn : (ι → ℝ) → ℝ) := by
  unfold sqn; fun_prop

/-- Standard Gaussian integral. -/
theorem lintegral_std (ι : Type*) [Fintype ι] :
    ∫⁻ x : ι → ℝ, ENNReal.ofReal (Real.exp (-(sqn x) / 2))
      = ENNReal.ofReal (√(2 * Real.pi)) ^ Fintype.card ι := by
  have e : ∀ x : ι → ℝ, ENNReal.ofReal (Real.exp (-(sqn x) / 2))
      = ∏ i, ENNReal.ofReal (Real.exp (-(1 / 2) * x i ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, ← mul_sum]
    congr 2; unfold sqn; ring
  simp only [e]
  rw [volume_pi, lintegral_pi_prod (volume : Measure ℝ)
    (f := fun _ y => ENNReal.ofReal (Real.exp (-(1 / 2) * y ^ 2))) fun i => by fun_prop]
  rw [prod_const, card_univ, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul_sq (by norm_num)) (.of_forall fun x => (Real.exp_pos _).le),
    integral_gaussian]
  congr 4; ring

/-- A square matrix of determinant of modulus one preserves Lebesgue measure. -/
theorem mp_det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : |M.det| = 1) :
    MeasurePreserving (fun x : ι → ℝ => M *ᵥ x) := by
  have h0 : M.det ≠ 0 := fun h' => by rw [h'] at h; simp at h
  refine ⟨(LinearMap.continuous_of_finiteDimensional (Matrix.toLin' M)).measurable, ?_⟩
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi h0
  rw [abs_inv, h] at this
  have e : ⇑(Matrix.toLin' M) = fun x : ι → ℝ => M *ᵥ x := by funext x; simp
  rw [e] at this
  simpa using this

omit [DecidableEq E] in
/-- The joint map preserves Lebesgue measure. -/
theorem mp_joint {J : Matrix E W ℝ} {N : Matrix E K ℝ} (e : E ≃ W ⊕ K)
    (hd : |((fromCols J N).submatrix e.symm id).det| = 1) :
    MeasurePreserving (fun q : (W → ℝ) × (K → ℝ) => J *ᵥ q.1 + N *ᵥ q.2) := by
  have a := (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : W ⊕ K => ℝ)
  have b := mp_det hd
  have c := volume_measurePreserving_piCongrLeft (fun _ : E => ℝ) e.symm
  have h := c.comp (b.comp a)
  have hf : (fun q : (W → ℝ) × (K → ℝ) => J *ᵥ q.1 + N *ᵥ q.2)
      = ⇑(MeasurableEquiv.piCongrLeft (fun _ : E => ℝ) e.symm) ∘
        (fun x => (fromCols J N).submatrix e.symm id *ᵥ x) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : W ⊕ K => ℝ).symm := by
    funext q x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    change _ = MeasurableEquiv.piCongrLeft (fun _ : E => ℝ) e.symm _ (e.symm y)
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi]
  rw [hf]; exact h

/-- Gaussian integral with a positive definite covariance. -/
theorem lintegral_cov {S : Matrix W W ℝ} (hS : S.PosDef) :
    ∫⁻ w : W → ℝ, ENNReal.ofReal (Real.exp (-(w ⬝ᵥ S⁻¹ *ᵥ w) / 2))
      = ENNReal.ofReal (√S.det) * ENNReal.ofReal (√(2 * Real.pi)) ^ Fintype.card W := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix W W ℝ, S = Cᴴ * C :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.posSemidef.nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hC
  have hd : S.det = C.det ^ 2 := by rw [hC, det_mul, det_transpose]; ring
  have hd0 : C.det ≠ 0 := fun h => by have := hS.det_pos; rw [hd, h] at this; simp at this
  have hu : IsUnit C.det := isUnit_iff_ne_zero.2 hd0
  have q : ∀ y : W → ℝ, (Cᵀ *ᵥ y) ⬝ᵥ S⁻¹ *ᵥ (Cᵀ *ᵥ y) = sqn y := by
    intro y
    have : S⁻¹ *ᵥ (Cᵀ *ᵥ y) = C⁻¹ *ᵥ y := by
      rw [hC, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (by rwa [det_transpose]), Matrix.mul_one]
    rw [this, sqn_dot, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hm : Measurable fun w : W → ℝ => ENNReal.ofReal (Real.exp (-(w ⬝ᵥ S⁻¹ *ᵥ w) / 2)) := by
    have : Continuous fun w : W → ℝ => w ⬝ᵥ S⁻¹ *ᵥ w := by fun_prop
    fun_prop
  have hdt : Cᵀ.det ≠ 0 := by rwa [det_transpose]
  have h := lintegral_map (μ := (volume : Measure (W → ℝ))) hm
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' Cᵀ)).measurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdt, lintegral_smul_measure] at h
  simp only [Matrix.toLin'_apply, q] at h
  rw [lintegral_std, smul_eq_mul, det_transpose] at h
  rw [← h, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hd, Real.sqrt_sq_eq_abs, abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.2 hd0), ENNReal.ofReal_one, one_mul]

omit [DecidableEq K] in
/-- **Gaussian integral over the fibre.** -/
theorem fibre {J : Matrix E W ℝ} {N : Matrix E K ℝ} {B : Matrix W E ℝ} {T : Matrix K E ℝ}
    (hBJ : B * J = 1) (hBN : B * N = 0) (hA : J * B + N * T = 1)
    (hmp : MeasurePreserving (fun q : (W → ℝ) × (K → ℝ) => J *ᵥ q.1 + N *ᵥ q.2)) (w : W → ℝ) :
    (∫⁻ t : K → ℝ, ENNReal.ofReal (Real.exp (-(sqn (J *ᵥ w + N *ᵥ t)) / 2)))
        * (ENNReal.ofReal (√(B * Bᵀ).det) * ENNReal.ofReal (√(2 * Real.pi)) ^ Fintype.card W)
      = ENNReal.ofReal (Real.exp (-(w ⬝ᵥ (B * Bᵀ)⁻¹ *ᵥ w) / 2))
        * ENNReal.ofReal (√(2 * Real.pi)) ^ Fintype.card E := by
  obtain ⟨S, hSd⟩ : ∃ S, S = B * Bᵀ := ⟨_, rfl⟩
  have hS : S.PosDef := by
    rw [hSd, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    refine Matrix.PosDef.mul_conjTranspose_self B fun x y h => ?_
    have := congrArg (fun v => v ᵥ* J) h
    simpa [Matrix.vecMul_vecMul, hBJ] using this
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  rw [← hSd]
  obtain ⟨c, hc⟩ : ∃ c, c = ∫⁻ s : K → ℝ, ENNReal.ofReal (Real.exp (-(sqn (N *ᵥ s)) / 2)) := ⟨_, rfl⟩
  -- completing the square
  have key : ∀ w : W → ℝ, ∫⁻ t : K → ℝ, ENNReal.ofReal (Real.exp (-(sqn (J *ᵥ w + N *ᵥ t)) / 2))
      = ENNReal.ofReal (Real.exp (-(w ⬝ᵥ S⁻¹ *ᵥ w) / 2)) * c := by
    intro w
    obtain ⟨y, hy⟩ : ∃ y, y = S⁻¹ *ᵥ w := ⟨_, rfl⟩
    have hw : S *ᵥ y = w := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    obtain ⟨u, hu0⟩ : ∃ u, u = Bᵀ *ᵥ y := ⟨_, rfl⟩
    have hBu : B *ᵥ u = w := by rw [hu0, Matrix.mulVec_mulVec, ← hSd, hw]
    have hdec : ∀ t : K → ℝ, J *ᵥ w + N *ᵥ t = u + N *ᵥ (t - T *ᵥ u) := by
      intro t
      have h1 : u = J *ᵥ w + N *ᵥ (T *ᵥ u) := by
        conv_lhs => rw [← Matrix.one_mulVec u, ← hA]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBu]
      rw [Matrix.mulVec_sub, eq_sub_of_add_eq h1.symm]; abel
    have ho : ∀ s : K → ℝ, u ⬝ᵥ N *ᵥ s = 0 := by
      intro s
      rw [hu0, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hBN]
      simp
    have huu : u ⬝ᵥ u = w ⬝ᵥ S⁻¹ *ᵥ w := by
      conv_lhs => rw [hu0, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← hu0, hBu, dotProduct_comm]
      rw [hy]
    have hsq : ∀ t : K → ℝ, sqn (J *ᵥ w + N *ᵥ t) = w ⬝ᵥ S⁻¹ *ᵥ w + sqn (N *ᵥ (t - T *ᵥ u)) := by
      intro t
      rw [hdec, sqn_dot, sqn_dot, add_dotProduct, dotProduct_add, dotProduct_add, ho,
        dotProduct_comm (N *ᵥ _) u, ho, huu]
      ring
    simp only [hsq]
    have e : ∀ t : K → ℝ, ENNReal.ofReal (Real.exp (-(w ⬝ᵥ S⁻¹ *ᵥ w + sqn (N *ᵥ (t - T *ᵥ u))) / 2))
        = ENNReal.ofReal (Real.exp (-(w ⬝ᵥ S⁻¹ *ᵥ w) / 2))
          * ENNReal.ofReal (Real.exp (-(sqn (N *ᵥ (t - T *ᵥ u))) / 2)) := by
      intro t
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self
      (fun s => ENNReal.ofReal (Real.exp (-(sqn (N *ᵥ s)) / 2))) (T *ᵥ u), hc]
  have mE : Measurable fun x : E → ℝ => ENNReal.ofReal (Real.exp (-(sqn x) / 2)) := by
    have := measurable_sqn (ι := E); fun_prop
  have tot : c * (ENNReal.ofReal (√S.det) * ENNReal.ofReal (√(2 * Real.pi)) ^ Fintype.card W)
      = ENNReal.ofReal (√(2 * Real.pi)) ^ Fintype.card E := by
    have mq : Measurable fun q : (W → ℝ) × (K → ℝ) =>
        ENNReal.ofReal (Real.exp (-(sqn (J *ᵥ q.1 + N *ᵥ q.2)) / 2)) := mE.comp hmp.measurable
    rw [← lintegral_std E, ← hmp.lintegral_comp mE, Measure.volume_eq_prod,
      lintegral_prod _ mq.aemeasurable]
    simp only [key]
    have hm : Measurable fun w : W → ℝ => ENNReal.ofReal (Real.exp (-(w ⬝ᵥ S⁻¹ *ᵥ w) / 2)) := by
      have : Continuous fun w : W → ℝ => w ⬝ᵥ S⁻¹ *ᵥ w := by fun_prop
      fun_prop
    rw [lintegral_mul_const _ hm, lintegral_cov hS, mul_comm]
  rw [key, mul_assoc, tot]

end P4
