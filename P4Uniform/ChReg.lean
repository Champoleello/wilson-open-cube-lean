import P4Uniform.ChMap
import P4Uniform.ChDet
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The chart on the region of moderate fields: injectivity and jacobian
-/

open Quaternion Finset

namespace P4
variable {m : ℕ} {g : ℝ}

/-- `Σ |t|² + Σ |b|²`. -/
noncomputable def T2 (ζ : WF m) : ℝ := ∑ v, ‖tq ζ v‖ ^ 2 + N2 (bq ζ)

theorem N2_nonneg (w : Edge m → ℍ[ℝ]) : 0 ≤ N2 w := sum_nonneg fun _ _ => sq_nonneg _
theorem T2_nonneg (ζ : WF m) : 0 ≤ T2 ζ := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (N2_nonneg _)

theorem S3_sq (ζ : WF m) (e : Edge m) : S3 ζ e ^ 2 ≤ 3 * (‖tq ζ (src e)‖ ^ 2 + ‖tq ζ (tgt e)‖ ^ 2 + ‖bq ζ e‖ ^ 2) := by
  unfold S3
  nlinarith [sq_nonneg (‖tq ζ (src e)‖ - ‖tq ζ (tgt e)‖), sq_nonneg (‖tq ζ (src e)‖ - ‖bq ζ e‖), sq_nonneg (‖tq ζ (tgt e)‖ - ‖bq ζ e‖)]

theorem sum_S3 (ζ : WF m) : ∑ e, S3 ζ e ^ 2 ≤ 18 * T2 ζ := by
  obtain ⟨a, b⟩ := sum_src_tgt (f := fun v => ‖tq ζ v‖ ^ 2) fun _ => sq_nonneg _
  have := sum_le_sum fun e (_ : e ∈ univ) => S3_sq ζ e
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at this
  have n := N2_nonneg (bq ζ)
  unfold T2; unfold N2 at *; linarith

theorem N2_le_norm (ζ : WF m) : N2 (bq ζ) ≤ ‖ζ‖ ^ 2 := by rw [norm_split]; linarith [Gd_nonneg ζ]

theorem S3_le (hm : 1 ≤ m) (ζ : WF m) (e : Edge m) : S3 ζ e ≤ 27 * ‖ζ‖ := by
  have t : ∀ v, ‖tq ζ v‖ ≤ 13 * ‖ζ‖ := fun v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := (tq_bounds hm ζ).1 v; have := Gd_le ζ; have := sq_nonneg ‖ζ‖; rw [mul_pow]; linarith
  have b : ‖bq ζ e‖ ≤ ‖ζ‖ := le_of_sq_le_sq ((single_le_sum (f := fun e => ‖bq ζ e‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ e)).trans (N2_le_norm ζ)) (norm_nonneg _)
  unfold S3; linarith [t (src e), t (tgt e)]

theorem co_le (c : Fin 3) (q : ℍ[ℝ]) : |co c q| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_comp]
  fin_cases c <;> simp [co] <;> nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

theorem sum_co_le (q : ℍ[ℝ]) : ∑ c, co c q ^ 2 ≤ ‖q‖ ^ 2 := by
  rw [norm_sq_comp, Fin.sum_univ_three]; simp [co]; nlinarith [sq_nonneg q.re]

/-- Coefficients of a bounded functional. -/
theorem row_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) {k : ℝ} (hk : 0 ≤ k) (h : ∀ x, |L x| ≤ k * ‖x‖) :
    ∑ j, L (EuclideanSpace.single j 1) ^ 2 ≤ k ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ ι, x = ∑ j, L (EuclideanSpace.single j 1) • EuclideanSpace.single j (1 : ℝ) := ⟨_, rfl⟩
  have e1 : L x = ∑ j, L (EuclideanSpace.single j 1) ^ 2 := by
    rw [hx, map_sum]; exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, sq]
  have e2 : ‖x‖ ^ 2 = ∑ j, L (EuclideanSpace.single j 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun j _ => ?_
    have : x j = L (EuclideanSpace.single j 1) := by rw [hx]; simp [Pi.single_apply]
    rw [this, Real.norm_eq_abs, sq_abs]
  have a := (abs_le.1 (h x)).2
  rw [e1, ← e2] at a
  have : ‖x‖ ≤ k := by
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]; exact hk
    · exact le_of_mul_le_mul_right (by linarith) h0
  rw [← e2]; exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-- **Jacobian of the chart at one point.** -/
theorem Ps_jac (hm : 1 ≤ m) (hg : 0 < g) {ζ : WF m} (hS : ∀ e, g * S3 ζ e ≤ 1 / 4)
    (op : ∀ h : WF m, 36 * g ^ 2 * ∑ e, S3 ζ e ^ 2 * S3 h e ^ 2 ≤ 1 / 4 * ‖h‖ ^ 2) :
    ∃ D : WF m →L[ℝ] WF m, HasFDerivAt (Pz g) D ζ ∧ (∀ h, ‖D h - h‖ ≤ 1 / 2 * ‖h‖) ∧ D.det ≠ 0 ∧
      |Real.log (|D.det|)| ≤ 40000000 * g ^ 2 * T2 ζ := by
  obtain ⟨D, hD, H⟩ := Ps_deriv hg hS
  -- difference on a link
  have dif : ∀ h e, ∃ q : ℍ[ℝ], (∀ c, D h (e, c) - h (e, c) = co c q) ∧ ‖q‖ ≤ 6 * g * S3 ζ e * S3 h e := fun h e => by
    obtain ⟨β, ρ, h1, h2, h3, -⟩ := H h e
    refine ⟨β + ρ, fun c => by rw [h1, co_add]; ring, (norm_add_le _ _).trans ?_⟩
    have : 16 * g ^ 2 * S3 ζ e ^ 2 * S3 h e ≤ 4 * g * S3 ζ e * S3 h e := by
      calc _ = 16 * (g * S3 ζ e) * (g * S3 ζ e * S3 h e) := by ring
        _ ≤ 16 * (1 / 4) * (g * S3 ζ e * S3 h e) := by
            have := S3_nonneg ζ e; have := S3_nonneg h e
            gcongr; exact hS e
        _ = _ := by ring
    linarith
  have opn : ∀ h, ‖D h - h‖ ^ 2 ≤ 1 / 4 * ‖h‖ ^ 2 := fun h => by
    refine le_trans ?_ (op h)
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun e _ => ?_
    obtain ⟨q, h1, h2⟩ := dif h e
    calc _ = ∑ c, co c q ^ 2 := sum_congr rfl fun c _ => by rw [Real.norm_eq_abs, sq_abs, ← h1]; rfl
      _ ≤ ‖q‖ ^ 2 := sum_co_le q
      _ ≤ (6 * g * S3 ζ e * S3 h e) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = _ := by ring
  obtain ⟨B, hB⟩ : ∃ B, B = (EuclideanSpace.basisFun (Edge m × Fin 3) ℝ).toBasis := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = LinearMap.toMatrix B B (D : WF m →ₗ[ℝ] WF m) := ⟨_, rfl⟩
  have Me : ∀ i j, M i j = D (EuclideanSpace.single j 1) i := fun i j => by
    rw [hM, LinearMap.toMatrix_apply, hB]; simp
  have dt : D.det = M.det := by rw [hM, LinearMap.det_toMatrix]
  obtain ⟨R, hR⟩ : ∃ R, R = M - 1 := ⟨_, rfl⟩
  have Re : ∀ i j, R i j = D (EuclideanSpace.single j 1) i - (EuclideanSpace.single j (1 : ℝ) : WF m) i := fun i j => by
    rw [hR, Matrix.sub_apply, Me, Matrix.one_apply]; simp [Pi.single_apply]
  have M1 : M = 1 + R := by rw [hR]; abel
  have Rv : ∀ x : Edge m × Fin 3 → ℝ, ∀ i, (R.mulVec x) i = (D (WithLp.toLp 2 x) - WithLp.toLp 2 x : WF m) i := fun x i => by
    have ex : (WithLp.toLp 2 x : WF m) = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    have : (D (WithLp.toLp 2 x)) i = ∑ j, x j * D (EuclideanSpace.single j 1) i := by
      conv_lhs => rw [ex, map_sum]
      simp
    rw [PiLp.sub_apply, this]
    unfold Matrix.mulVec dotProduct
    simp only [Re, sub_mul, sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun _ _ => mul_comm _ _
    · simp [Pi.single_apply]
  have nr := det_near (R := R) (fun x => by
    have := opn (WithLp.toLp 2 x)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    simpa only [Rv] using this)
  rw [← M1, ← dt] at nr
  -- rows
  have T0 := T2_nonneg ζ
  have s3 := sum_S3 ζ
  have hs : hs2 R ≤ 26244 * 54 * g ^ 2 * T2 ζ := by
    unfold hs2
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ e, ∑ _c : Fin 3, (162 * g * S3 ζ e) ^ 2 := sum_le_sum fun e _ => sum_le_sum fun c _ => by
          have k0 : 0 ≤ 162 * g * S3 ζ e := by have := S3_nonneg ζ e; positivity
          obtain ⟨L, hL⟩ : ∃ L : WF m →L[ℝ] ℝ, ∀ x, L x = D x (e, c) - x (e, c) :=
            ⟨(EuclideanSpace.proj (𝕜 := ℝ) (e, c)).comp D - EuclideanSpace.proj (𝕜 := ℝ) (e, c), fun _ => rfl⟩
          have := row_sq L k0 fun x => by
            obtain ⟨q, h1, h2⟩ := dif x e
            rw [hL, h1]
            refine (co_le c q).trans (h2.trans ?_)
            have := S3_le hm x e
            calc _ ≤ 6 * g * S3 ζ e * (27 * ‖x‖) := by
                  have := S3_nonneg ζ e; gcongr
              _ = _ := by ring
          simpa only [hL, ← Re] using this
      _ = 3 * 26244 * g ^ 2 * ∑ e, S3 ζ e ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun e _ => ?_
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 3 * 26244 * g ^ 2 * (18 * T2 ζ) := by gcongr
      _ = _ := by ring
  have tr : |R.trace| ≤ 432 * 54 * g ^ 2 * T2 ζ := by
    unfold Matrix.trace
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ e, ∑ _c : Fin 3, 432 * g ^ 2 * S3 ζ e ^ 2 := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun e _ =>
          (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun c _ => by
            obtain ⟨β, ρ, h1, -, h3, h4⟩ := H (EuclideanSpace.single (e, c) 1) e
            have z := h4 c fun j hj a => by simp [Pi.single_apply, hj]
            rw [Matrix.diag_apply, Re, h1, z, add_zero, add_sub_cancel_left]
            refine (co_le c ρ).trans (h3.trans ?_)
            have := S3_le hm (EuclideanSpace.single (e, c) (1 : ℝ) : WF m) e
            rw [PiLp.norm_single, norm_one, mul_one] at this
            calc _ ≤ 16 * g ^ 2 * S3 ζ e ^ 2 * 27 := by gcongr
              _ = _ := by ring
      _ = 3 * 432 * g ^ 2 * ∑ e, S3 ζ e ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun e _ => ?_
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 3 * 432 * g ^ 2 * (18 * T2 ζ) := by gcongr
      _ = _ := by ring
  refine ⟨D, hD, fun h => ?_, nr.1, ?_⟩
  · refine le_of_sq_le_sq ((opn h).trans (le_of_eq (by ring))) (by positivity)
  · have a := abs_le.1 nr.2; have b := abs_le.1 tr
    have : 0 ≤ g ^ 2 * T2 ζ := by positivity
    rw [abs_le]; constructor <;> linarith

end P4
