import P4Uniform.Kernel
import P4Uniform.Curl
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Normal modes of the kernel `K_G`

`Σ = A Aᵀ` and `Aᵀ (Fᵀ F) A = diag μ`, with `μ i ≥ 2 s₁²` and equality for some `i`.
-/

open Finset Matrix

namespace P4

variable {m : ℕ}

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
/-- Simultaneous diagonalisation. -/
theorem exists_modes {W : Type*} [Fintype W] [DecidableEq W] {S D : Matrix W W ℝ} (hS : S.PosDef)
    (hD : Dᵀ = D) : ∃ (A : Matrix W W ℝ) (μ : W → ℝ), A * Aᵀ = S ∧ Aᵀ * D * A = diagonal μ := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix W W ℝ, S = C * Cᵀ := by
    obtain ⟨C, hC⟩ : ∃ C : Matrix W W ℝ, S = Cᴴ * C :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.posSemidef.nonneg
    exact ⟨Cᵀ, by rw [hC, conjTranspose_eq_transpose_of_trivial, transpose_transpose]⟩
  have hH : (Cᵀ * D * C).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, hD, Matrix.mul_assoc]
  obtain ⟨U, hU⟩ : ∃ U : Matrix W W ℝ, U = (hH.eigenvectorUnitary : Matrix W W ℝ) := ⟨_, rfl⟩
  have u1 : U * Uᵀ = 1 := by
    have := (Unitary.mem_iff.1 hH.eigenvectorUnitary.2).2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← hU] at this
  have u2 : Uᵀ * U = 1 := mul_eq_one_comm.1 u1
  have sp : Cᵀ * D * C = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      ← hU] at this
    simpa using this
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hμ] at sp
  refine ⟨C * U, μ, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, u1, Matrix.one_mul, hC]
  · calc (C * U)ᵀ * D * (C * U) = Uᵀ * (Cᵀ * D * C) * U := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Uᵀ * U) * diagonal μ * (Uᵀ * U) := by
          rw [sp]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [u2, Matrix.one_mul, Matrix.mul_one]

/-! ### Gradients -/

theorem sum_edge3 (G : Edge m → ℝ) : ∑ e, G e
    = ∑ i, ∑ j, ∑ k, G (ex i j k) + (∑ i, ∑ j, ∑ k, G (ey i j k) + ∑ i, ∑ j, ∑ k, G (ez i j k)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- Adjointness of gradient and divergence. -/
theorem grad_adj (u : Edge m → ℝ) (t : Vx m → ℝ) :
    ∑ e, u e * (t (src e) - t (tgt e)) = -∑ v, t v * dvg u v := by
  rw [sum_edge3, sum_vx]
  have a : ∑ i, ∑ j, ∑ k, t (i, j, k) * dvg u (i, j, k)
      = ∑ j, ∑ k, ∑ i, t (i, j, k) * dv (fun i => u (ex i j k)) i
        + (∑ i, ∑ k, ∑ j, t (i, j, k) * dv (fun j => u (ey i j k)) j
          + ∑ i, ∑ j, ∑ k, t (i, j, k) * dv (fun k => u (ez i j k)) k) := by
    simp only [dvg, mul_add, sum_add_distrib, add_assoc]
    congr 1
    · rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
    · congr 1; exact sum_congr rfl fun i _ => sum_comm
  rw [a]
  simp only [fun j k => dv_adj (fun i => t (i, j, k)) fun i => u (ex i j k),
    fun i k => dv_adj (fun j => t (i, j, k)) fun j => u (ey i j k),
    fun i j => dv_adj (fun k => t (i, j, k)) fun k => u (ez i j k), neg_add, ← sum_neg_distrib, gr]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    simp only [src, tgt]; ring
  · congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      simp only [src, tgt]; ring
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [src, tgt]; ring

theorem curl_grad (t : Vx m → ℝ) (f : Face m) : curl (fun e => t (src e) - t (tgt e)) f = 0 := by
  rw [curl_eq]
  rcases f with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩ <;> simp only [fedge, src, tgt] <;> simp

/-- The gradient of a function vanishing at the root. -/
theorem Nr_grad (t : NonRoot m → ℝ) : ∃ T : Vx m → ℝ, Nr m *ᵥ t = fun e => T (src e) - T (tgt e) := by
  refine ⟨fun u => ∑ v : NonRoot m, (if u = v.1 then 1 else 0) * t v, ?_⟩
  funext e
  rw [← sum_sub_distrib]
  unfold Nr Nz Matrix.mulVec dotProduct
  refine sum_congr rfl fun v _ => ?_
  simp only [Matrix.map_apply]; push_cast; ring

/-- Gradients of vertex functions vanishing at the root test the divergence. -/
theorem dvg_of_Nr {u : Edge m → ℝ} (h : (Nr m)ᵀ *ᵥ u = 0) (v : Vx m) : dvg u v = 0 := by
  have h1 : ∀ t : NonRoot m → ℝ, u ⬝ᵥ Nr m *ᵥ t = 0 := fun t => by
    rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
  have h2 : ∀ v : Vx m, v ≠ 0 → dvg u v = 0 := by
    intro v hv
    have := h1 (Pi.single (⟨v, hv⟩ : NonRoot m) 1)
    have e : ∀ e, (Nr m *ᵥ Pi.single (⟨v, hv⟩ : NonRoot m) (1 : ℝ)) e
        = (if src e = v then 1 else 0) - (if tgt e = v then 1 else 0) := by
      intro e
      rw [mulVec_single_one]; simp only [Matrix.col_apply, Nr, Nz, Matrix.map_apply]; push_cast; rfl
    unfold dotProduct at this
    simp only [e] at this
    rw [grad_adj u fun w => if w = v then 1 else 0] at this
    simpa using this
  by_cases hv : v = 0
  · subst hv
    have s := grad_adj u fun _ => 1
    simp only [sub_self, mul_zero, sum_const_zero, one_mul] at s
    have : ∑ v, dvg u v = dvg u 0 := sum_eq_single 0 (fun v _ h => h2 v h) (by simp)
    linarith
  · exact h2 v hv

theorem Nr_of_dvg {u : Edge m → ℝ} (h : ∀ v, dvg u v = 0) : (Nr m)ᵀ *ᵥ u = 0 := by
  refine dotProduct_eq_zero _ fun t => ?_
  rw [mulVec_transpose, ← dotProduct_mulVec]
  obtain ⟨T, hT⟩ := Nr_grad t
  rw [hT]
  have := grad_adj u T
  simp only [h, mul_zero, sum_const_zero, neg_zero] at this
  exact this

/-! ### The curl on chords -/

/-- The matrix of `F = curl ∘ J`. -/
noncomputable def Fr (m : ℕ) : Matrix (Face m) (Chord m) ℝ := fun f c => curl (fun e => Jr m e c) f

theorem curl_sum {ι : Type*} (s : Finset ι) (v : ι → Edge m → ℝ) (f : Face m) :
    curl (fun e => ∑ i ∈ s, v i e) f = ∑ i ∈ s, curl (v i) f := by
  unfold curl; simp only [mul_sum]; exact sum_comm

theorem Fr_mulVec (w : Chord m → ℝ) (f : Face m) : (Fr m *ᵥ w) f = curl (Jr m *ᵥ w) f := by
  have : (Jr m *ᵥ w) = fun e => ∑ c, Jr m e c * w c := rfl
  rw [this, curl_sum]
  unfold Matrix.mulVec dotProduct Fr
  refine sum_congr rfl fun c _ => ?_
  unfold curl; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring

theorem Fr_Br (u : Edge m → ℝ) (f : Face m) : (Fr m *ᵥ (Br m *ᵥ u)) f = curl u f := by
  have h : u = Jr m *ᵥ (Br m *ᵥ u) + Nr m *ᵥ (Tr m *ᵥ u) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, JrBr, one_mulVec]
  obtain ⟨T, hT⟩ := Nr_grad (Tr m *ᵥ u)
  rw [Fr_mulVec]
  conv_rhs => rw [h, hT]
  have a : ∀ a b : Edge m → ℝ, curl (a + b) f = curl a f + curl b f := fun a b => by
    unfold curl; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  rw [a, curl_grad, add_zero]

/-- The form of the curl on chords against `Σ⁻¹`. -/
theorem curl_Sg (hm : 1 ≤ m) (y : Chord m → ℝ) :
    2 * s1sq m * (y ⬝ᵥ Sg m *ᵥ y) ≤ ∑ f, (Fr m *ᵥ (Sg m *ᵥ y)) f ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = (Br m)ᵀ *ᵥ y := ⟨_, rfl⟩
  have hd : ∀ v, dvg u v = 0 := dvg_of_Nr (by
    rw [hu, mulVec_mulVec, ← transpose_mul, Br_N, transpose_zero, zero_mulVec])
  have e1 : Sg m *ᵥ y = Br m *ᵥ u := by rw [hu, mulVec_mulVec]; rfl
  have e2 : y ⬝ᵥ Sg m *ᵥ y = ∑ e, u e ^ 2 := by
    rw [e1, dotProduct_mulVec, ← mulVec_transpose, ← hu]
    exact sum_congr rfl fun e _ => (sq _).symm
  rw [e2, e1]
  simp only [Fr_Br]
  exact curl_gap hm u hd

theorem curl_Sg_low (hm : 1 ≤ m) : ∃ y : Chord m → ℝ, 0 < y ⬝ᵥ Sg m *ᵥ y ∧
    ∑ f, (Fr m *ᵥ (Sg m *ᵥ y)) f ^ 2 = 2 * s1sq m * (y ⬝ᵥ Sg m *ᵥ y) := by
  obtain ⟨u, hu⟩ : ∃ u, u = lowU m := ⟨_, rfl⟩
  have hN := Nr_of_dvg (u := u) (by rw [hu]; exact lowU_dvg)
  have h : u = (Br m)ᵀ *ᵥ ((Jr m)ᵀ *ᵥ u) := by
    have : ((Br m)ᵀ * (Jr m)ᵀ + (Tr m)ᵀ * (Nr m)ᵀ) *ᵥ u = u := by
      rw [← transpose_mul, ← transpose_mul, ← transpose_add, JrBr, transpose_one, one_mulVec]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hN, mulVec_zero, add_zero] at this
    exact this.symm
  obtain ⟨y, hy⟩ : ∃ y, y = (Jr m)ᵀ *ᵥ u := ⟨_, rfl⟩
  rw [← hy] at h
  have e1 : Sg m *ᵥ y = Br m *ᵥ u := by rw [h, mulVec_mulVec]; rfl
  have e2 : y ⬝ᵥ Sg m *ᵥ y = ∑ e, u e ^ 2 := by
    rw [e1, dotProduct_mulVec, ← mulVec_transpose, ← h]
    exact sum_congr rfl fun e _ => (sq _).symm
  refine ⟨y, ?_, ?_⟩
  · rw [e2, hu]
    exact lowU_ne hm
  · rw [e2, e1]; simp only [Fr_Br]; rw [hu]; exact lowU_curl m

/-- **Normal modes.** -/
theorem normal_modes (hm : 1 ≤ m) : ∃ (A : Matrix (Chord m) (Chord m) ℝ) (μ : Chord m → ℝ),
    A * Aᵀ = Sg m ∧ (∀ x, ∑ f, (Fr m *ᵥ (A *ᵥ x)) f ^ 2 = ∑ i, μ i * x i ^ 2)
      ∧ (∀ i, 2 * s1sq m ≤ μ i) ∧ ∃ i, μ i = 2 * s1sq m := by
  obtain ⟨A, μ, h1, h2⟩ := exists_modes (S := Sg m) (D := (Fr m)ᵀ * Fr m) Sg_posDef
    (by rw [transpose_mul, transpose_transpose])
  have h3 : ∀ x, ∑ f, (Fr m *ᵥ (A *ᵥ x)) f ^ 2 = ∑ i, μ i * x i ^ 2 := by
    intro x
    calc _ = (Fr m *ᵥ (A *ᵥ x)) ⬝ᵥ (Fr m *ᵥ (A *ᵥ x)) := sum_congr rfl fun _ _ => sq _
      _ = x ⬝ᵥ (Aᵀ * ((Fr m)ᵀ * Fr m) * A) *ᵥ x := by
          simp only [← mulVec_mulVec]
          rw [dotProduct_mulVec x, vecMul_transpose, dotProduct_mulVec (A *ᵥ x), vecMul_transpose]
      _ = _ := by
          rw [h2]; unfold dotProduct
          exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have hdet : IsUnit A.det := by
    have := (Sg_posDef (m := m)).det_pos
    rw [← h1, det_mul, det_transpose] at this
    exact isUnit_iff_ne_zero.2 fun h => by simp [h] at this
  have hAt : IsUnit (Aᵀ).det := by rwa [det_transpose]
  -- `x = Aᵀ y`
  have h4 : ∀ x : Chord m → ℝ, ∃ y, x = Aᵀ *ᵥ y := fun x =>
    ⟨(Aᵀ)⁻¹ *ᵥ x, by rw [mulVec_mulVec, mul_nonsing_inv _ hAt, one_mulVec]⟩
  have h5 : ∀ y, A *ᵥ (Aᵀ *ᵥ y) = Sg m *ᵥ y := fun y => by rw [mulVec_mulVec, h1]
  have h6 : ∀ y, y ⬝ᵥ Sg m *ᵥ y = ∑ i, (Aᵀ *ᵥ y) i ^ 2 := fun y => by
    rw [← h5, dotProduct_mulVec, ← mulVec_transpose]
    exact sum_congr rfl fun _ _ => (sq _).symm
  have lo : ∀ i, 2 * s1sq m ≤ μ i := by
    intro i
    obtain ⟨y, hy⟩ := h4 (Pi.single i 1)
    have := curl_Sg hm y
    rw [h6, ← h5, h3, ← hy] at this
    simpa [Pi.single_apply] using this
  refine ⟨A, μ, h1, h3, lo, ?_⟩
  obtain ⟨y, hy, he⟩ := curl_Sg_low hm
  rw [h6, ← h5, h3, mul_sum] at he
  rw [h6] at hy
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hy.ne'
  refine ⟨i, ?_⟩
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i => μ i * (Aᵀ *ᵥ y) i ^ 2 - 2 * s1sq m * (Aᵀ *ᵥ y) i ^ 2) (fun i _ => by
      have := lo i; rw [← sub_mul]; exact mul_nonneg (by linarith) (sq_nonneg _))).1
    (by rw [sum_sub_distrib, he, sub_self]) i (mem_univ i)
  rw [← sub_mul] at hz
  linarith [(mul_eq_zero.1 hz).resolve_right hi]

end P4
