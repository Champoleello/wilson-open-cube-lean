import P4Uniform.Modes
import P4Uniform.MehlerForm

/-!
# The kernel `K_G` in normal coordinates

With `z = A x` in each colour, `K_G(A x, A y) |det A|³` is a product of one-dimensional Mehler kernels, and
the Gaussian form on invariants has the same min-max levels as the form of the product.
-/

open MeasureTheory ENNReal Finset Matrix
open scoped Kronecker

namespace P4

variable {m : ℕ}

/-! ### Linear changes of variable -/

section change
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ}

/-- Multiplication by an invertible matrix. -/
noncomputable def mE (h1 : M * N = 1) (h2 : N * M = 1) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun x := M *ᵥ x
  invFun x := N *ᵥ x
  left_inv x := by simp [mulVec_mulVec, h2]
  right_inv x := by simp [mulVec_mulVec, h1]
  measurable_toFun := (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' M)).measurable
  measurable_invFun := (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' N)).measurable

theorem map_mE (h1 : M * N = 1) (h2 : N * M = 1) :
    Measure.map (mE h1 h2) volume = ENNReal.ofReal |N.det| • volume := by
  have hd : M.det * N.det = 1 := by rw [← det_mul, h1, det_one]
  have h0 : M.det ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi h0
  rw [inv_eq_of_mul_eq_one_right hd] at this
  exact this

theorem lintegral_mE (h1 : M * N = 1) (h2 : N * M = 1) (h : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x, h (M *ᵥ x) = ENNReal.ofReal |N.det| * ∫⁻ z, h z := by
  have := lintegral_map_equiv (μ := volume) h (mE h1 h2)
  rw [map_mE, lintegral_smul_measure, smul_eq_mul] at this
  exact this.symm

theorem integral_mE (h1 : M * N = 1) (h2 : N * M = 1) (h : (ι → ℝ) → ℝ) :
    ∫ x, h (M *ᵥ x) = |N.det| * ∫ z, h z := by
  have := (mE h1 h2).measurableEmbedding.integral_map (μ := volume) h
  rw [map_mE, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at this
  exact this.symm

end change

/-! ### Colours -/

/-- The same matrix on each colour. -/
def c3 {W : Type*} [DecidableEq W] (A : Matrix W W ℝ) : Matrix (W × Fin 3) (W × Fin 3) ℝ :=
  A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)

section c3
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem c3_mulVec (A : Matrix W W ℝ) (x : W × Fin 3 → ℝ) (e : W) (c : Fin 3) :
    (c3 A *ᵥ x) (e, c) = (A *ᵥ fun i => x (i, c)) e := by
  simp [c3, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem c3_mul (A B : Matrix W W ℝ) : c3 (A * B) = c3 A * c3 B := by
  unfold c3; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype W] in
theorem c3_one : c3 (1 : Matrix W W ℝ) = 1 := Matrix.one_kronecker_one

theorem c3_det (A : Matrix W W ℝ) : (c3 A).det = A.det ^ 3 := by
  unfold c3; rw [Matrix.det_kronecker]; simp

theorem c3_adv (A : Matrix W W ℝ) (a : SU2) (x : W × Fin 3 → ℝ) :
    c3 A *ᵥ adv a x = adv a (c3 A *ᵥ x) := by
  funext ⟨e, c⟩
  rw [c3_mulVec]
  change _ = Ad a (fun c => (c3 A *ᵥ x) (e, c)) c
  simp only [c3_mulVec, Ad_apply]
  change ∑ i, A e i * ∑ k, rot a c k * x (i, k) = ∑ k, rot a c k * ∑ i, A e i * x (i, k)
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

end c3

/-! ### The kernel -/

/-- `r = e^{-ω}` with `ω = 2 arsinh(√μ/2)`. -/
noncomputable def rr (μ : ℝ) : ℝ := Real.exp (-(2 * Real.arsinh (√μ / 2)))

theorem rr_pos (μ : ℝ) : 0 < rr μ := Real.exp_pos _

theorem rr_lt_one {μ : ℝ} (h : 0 < μ) : rr μ < 1 := by
  have := Real.arsinh_pos_iff.2 (div_pos (Real.sqrt_pos.2 h) two_pos)
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

theorem rr_eq {μ : ℝ} (h : 0 ≤ μ) : (rr μ)⁻¹ + rr μ - 2 = μ := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.arsinh (√μ / 2) := ⟨_, rfl⟩
  have hs : Real.sinh t ^ 2 = μ / 4 := by rw [ht, Real.sinh_arsinh, div_pow, Real.sq_sqrt h]; norm_num
  have h1 := Real.cosh_two_mul t
  rw [Real.cosh_sq, Real.cosh_eq] at h1
  unfold rr
  rw [← ht, ← Real.exp_neg, neg_neg]
  linarith

theorem rr_anti {μ μ' : ℝ} (h : μ ≤ μ') : rr μ' ≤ rr μ := by
  unfold rr
  have : Real.arsinh (√μ / 2) ≤ Real.arsinh (√μ' / 2) :=
    Real.arsinh_le_arsinh.2 (by have := Real.sqrt_le_sqrt h; linarith)
  exact Real.exp_le_exp.2 (by linarith)

theorem extL_mat (z : XX m) (e : Edge m) (c : Fin 3) :
    extL e c z = (Jr m *ᵥ fun b => z (b, c)) e := by
  unfold extL Jr Jz Matrix.mulVec dotProduct
  by_cases h : IsTree e
  · have : ∀ c : Chord m, e ≠ c.1 := fun c h' => c.2 (h' ▸ h)
    simp [this, h]
  · simp only [h, not_false_eq_true, dite_true, LinearMap.proj_apply]
    rw [sum_eq_single (⟨e, h⟩ : Chord m)]
    · simp
    · intro b _ hb
      rw [Matrix.map_apply, if_neg fun h' => hb (Subtype.ext h'.symm)]; simp
    · simp

theorem nF_mat (z z' : XX m) (t : TT m) :
    nF1 ((z, z', t) : Om m) = ∑ c, ∑ f, (Fr m *ᵥ fun b => z (b, c)) f ^ 2
      ∧ nF2 ((z, z', t) : Om m) = ∑ c, ∑ f, (Fr m *ᵥ fun b => z' (b, c)) f ^ 2 := by
  constructor
  · unfold nF1
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun f _ => ?_
    rw [F1_eq, Fr_mulVec]
    congr 2; funext e; exact extL_mat z e c
  · unfold nF2
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun f _ => ?_
    rw [F2_eq, Fr_mulVec]
    congr 2; funext e; exact extL_mat z' e c

/-- The contraction factors in normal coordinates. -/
noncomputable def rJ (μ : Chord m → ℝ) (j : Chord m × Fin 3) : ℝ := rr (μ j.1)

theorem kJ_eq {μ : Chord m → ℝ} (hμ : ∀ i, 0 < μ i) (x y : XX m) :
    kJ (rJ μ) x y = ((2 * Real.pi) ^ (3 * (Fintype.card (Chord m) : ℝ) / 2))⁻¹
      * Real.exp (-(1 / 2) * (∑ c, ∑ i, (y (i, c) - x (i, c)) ^ 2)
        - 1 / 4 * ((∑ c, ∑ i, μ i * x (i, c) ^ 2) + ∑ c, ∑ i, μ i * y (i, c) ^ 2)) := by
  unfold kJ k1
  rw [prod_mul_distrib, prod_const, ← Real.exp_sum]
  congr 1
  · rw [inv_pow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  · congr 1
    rw [Fintype.sum_prod_type, sum_comm, mul_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show (rJ μ (i, c))⁻¹ + rJ μ (i, c) - 2 = μ i from rr_eq (hμ i).le]; ring

/-- Data of the normal coordinates. -/
structure NC (m : ℕ) where
  A : Matrix (Chord m) (Chord m) ℝ
  μ : Chord m → ℝ
  sg : A * Aᵀ = Sg m
  curl : ∀ x, ∑ f, (Fr m *ᵥ (A *ᵥ x)) f ^ 2 = ∑ i, μ i * x i ^ 2
  pos : ∀ i, 0 < μ i

namespace NC
variable (n : NC m)

theorem det_sq : n.A.det ^ 2 = (Sg m).det := by rw [← n.sg, det_mul, det_transpose, sq]

theorem det_ne : n.A.det ≠ 0 := fun h => by
  have := (Sg_posDef (m := m)).det_pos
  rw [← n.det_sq, h] at this; simp at this

/-- `x ↦ A x` on the three colours, and its inverse. -/
noncomputable def M : Matrix (Chord m × Fin 3) (Chord m × Fin 3) ℝ := c3 n.A
noncomputable def N : Matrix (Chord m × Fin 3) (Chord m × Fin 3) ℝ := c3 n.A⁻¹

theorem MN : n.M * n.N = 1 := by
  unfold M N; rw [← c3_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 n.det_ne), c3_one]
theorem NM : n.N * n.M = 1 := by
  unfold M N; rw [← c3_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 n.det_ne), c3_one]

/-- `|det A|³`. -/
noncomputable def d : ℝ := |n.A.det| ^ 3

theorem d_pos : 0 < n.d := pow_pos (abs_pos.2 n.det_ne) 3

theorem abs_det_M : |n.M.det| = n.d := by unfold M d; rw [c3_det, abs_pow]

theorem abs_det_N : |n.N.det| = n.d⁻¹ := by
  have h : n.M.det * n.N.det = 1 := by rw [← det_mul, n.MN, det_one]
  rw [← n.abs_det_M, ← abs_inv, inv_eq_of_mul_eq_one_right h]

theorem KG_M (x y : XX m) : KG m (n.M *ᵥ x) (n.M *ᵥ y) = n.d⁻¹ * kJ (rJ n.μ) x y := by
  have hu : IsUnit n.A.det := isUnit_iff_ne_zero.2 n.det_ne
  have hut : IsUnit (n.Aᵀ).det := by rwa [det_transpose]
  have q : ∀ w : Chord m → ℝ, (n.A *ᵥ w) ⬝ᵥ ((Sg m)⁻¹ *ᵥ (n.A *ᵥ w)) = ∑ i, w i ^ 2 := by
    intro w
    rw [← n.sg, Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_nonsing_inv, transpose_transpose,
      nonsing_inv_mul _ hu, one_mulVec]
    exact sum_congr rfl fun _ _ => (sq _).symm
  have dt : (Sg m).det ^ (3 / 2 : ℝ) = n.d := by
    rw [← n.det_sq, ← sq_abs, d, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast]
    norm_num
  have e : ∀ (z : XX m) (c : Fin 3), (fun b => (n.M *ᵥ z) (b, c)) = n.A *ᵥ fun i => z (i, c) :=
    fun z c => funext fun b => c3_mulVec _ _ _ _
  have e2 : ∀ c, (fun b => (n.M *ᵥ y) (b, c) - (n.M *ᵥ x) (b, c))
      = n.A *ᵥ fun i => y (i, c) - x (i, c) := by
    intro c
    have : (fun i => y (i, c) - x (i, c)) = (fun i => y (i, c)) - fun i => x (i, c) := rfl
    rw [this, mulVec_sub, ← e, ← e]; rfl
  unfold KG
  rw [(nF_mat _ _ _).1, (nF_mat _ _ _).2, kJ_eq n.pos, dt]
  simp only [e, e2, q, n.curl]
  rw [div_eq_mul_inv, mul_inv]; ring

end NC

end P4
