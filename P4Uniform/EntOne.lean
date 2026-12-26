import P4Uniform.EntStep

/-!
# One small step for nonnegative measurable functions
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4

/-- Real version of a function with finite square integral. -/
theorem real_part {κ : Type*} [Fintype κ] {h : (κ → ℝ) → ℝ≥0∞} (mh : Measurable h) (nh : ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1) :
    MemLp (fun x => (h x).toReal) 2 (gm κ) ∧ ∫ x, (h x).toReal ^ 2 ∂gm κ ≤ 1 ∧
      ∀ᵐ x ∂gm κ, h x = ENNReal.ofReal (h x).toReal := by
  have fin : ∀ᵐ x ∂gm κ, h x ≠ ⊤ := by
    filter_upwards [ae_lt_top (mh.pow_const 2) (nh.trans_lt one_lt_top).ne] with x hx h'
    rw [h'] at hx; simp at hx
  have ae : ∀ᵐ x ∂gm κ, h x = ENNReal.ofReal (h x).toReal := by
    filter_upwards [fin] with x hx; exact (ENNReal.ofReal_toReal hx).symm
  have m2 : Measurable fun x => (h x).toReal ^ 2 := mh.ennreal_toReal.pow_const 2
  have e : ∫⁻ x, ENNReal.ofReal ((h x).toReal ^ 2) ∂gm κ = ∫⁻ x, h x ^ 2 ∂gm κ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae] with x hx
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← hx]
  have i : Integrable (fun x => (h x).toReal ^ 2) (gm κ) := by
    refine ⟨m2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _), e]
    exact nh.trans_lt one_lt_top
  refine ⟨(memLp_two_iff_integrable_sq mh.ennreal_toReal.aestronglyMeasurable).2 i, ?_, ae⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) m2.aestronglyMeasurable, e]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using nh)

/-- Pointwise second order expansion of the exponential. -/
theorem exp_pt {K A0 s q E p e : ℝ} (hK : 0 ≤ K) (s0 : 0 < s) (s1 : s ≤ 1) (p1 : 1 ≤ p) (e1 : 1 ≤ e)
    (hp : p ^ 4 ≤ A0 * e) (h1 : |q| ≤ K * p) (h2 : Real.exp |E| ≤ Real.exp K * e)
    (h3 : |E - s ^ 2 * q| ≤ K * s ^ 3 * p ^ 2) :
    Real.exp E ≤ 1 + s ^ 2 * q + s ^ 3 * ((K * A0 + 4 * K ^ 2 * A0 * Real.exp K) * (e * e)) := by
  have p2 : p ≤ p ^ 2 := by nlinarith
  have p4 : p ^ 2 ≤ p ^ 4 := pow_le_pow_right₀ p1 (by norm_num)
  have s3 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one s0.le s1 (by norm_num)
  have s4 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one s0.le s1 (by norm_num)
  have A0e : 0 ≤ A0 * e := le_trans (by positivity) hp
  have a : |E| ≤ 2 * K * s ^ 2 * p ^ 2 := by
    have : |E| ≤ |E - s ^ 2 * q| + |s ^ 2 * q| := by
      have := abs_add_le (E - s ^ 2 * q) (s ^ 2 * q); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at this
    have b1 : s ^ 2 * |q| ≤ s ^ 2 * (K * p ^ 2) := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left p2 hK)) (sq_nonneg s)
    have b2 : K * p ^ 2 * s ^ 3 ≤ K * p ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left s3 (by positivity)
    linarith
  have E2 : E ^ 2 ≤ 4 * K ^ 2 * s ^ 3 * (A0 * e) := by
    calc E ^ 2 = |E| ^ 2 := (sq_abs E).symm
      _ ≤ (2 * K * s ^ 2 * p ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a 2
      _ = 4 * K ^ 2 * p ^ 4 * s ^ 4 := by ring
      _ ≤ 4 * K ^ 2 * p ^ 4 * s ^ 3 := mul_le_mul_of_nonneg_left s4 (by positivity)
      _ = 4 * K ^ 2 * s ^ 3 * p ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have t := exp_le_two E
  have t2 : E ^ 2 * Real.exp |E| ≤ 4 * K ^ 2 * s ^ 3 * (A0 * e) * (Real.exp K * e) :=
    mul_le_mul E2 h2 (Real.exp_pos _).le (by positivity)
  have t3 : K * s ^ 3 * p ^ 2 ≤ K * s ^ 3 * (A0 * e * e) := by
    refine mul_le_mul_of_nonneg_left ((p4.trans hp).trans ?_) (by positivity)
    exact le_mul_of_one_le_right A0e e1
  have t4 := (abs_le.1 h3).2
  have eq : s ^ 3 * ((K * A0 + 4 * K ^ 2 * A0 * Real.exp K) * (e * e))
      = K * s ^ 3 * (A0 * e * e) + 4 * K ^ 2 * s ^ 3 * (A0 * e) * (Real.exp K * e) := by ring
  rw [eq]; linarith

namespace EntData
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : EntData ι κ)

theorem step (K : ℝ) (hK : 0 ≤ K) : ∃ A s0 : ℝ, 0 ≤ A ∧ 0 < s0 ∧ s0 ≤ 1 ∧ ∀ s : ℝ, 0 < s → s ≤ s0 →
    ∀ q E : (ι → ℝ) → ℝ, Measurable q → Measurable E → (∀ z, |q z| ≤ K * (1 + ‖z‖ ^ 2)) →
    (∀ z, |E z| ≤ K + D.c / 2 * ‖z‖ ^ 2) → (∀ z, |E z - s ^ 2 * q z| ≤ K * s ^ 3 * (1 + ‖z‖ ^ 2) ^ 2) →
    ∀ h k : (κ → ℝ) → ℝ≥0∞, Measurable h → Measurable k → ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1 → ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1 →
      ∫⁻ z, h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (E z)) ∂gm ι
        ≤ ENNReal.ofReal (Real.exp (s ^ 2 * (∫ z, q z ∂gm ι) + A * s ^ 3)) := by
  obtain ⟨A0, A01, hA0⟩ := poly_le_exp (half_pos D.c0)
  obtain ⟨A2, s0, hA2, h0, h1, Q⟩ := D.quad (K * A0) (by positivity)
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = K * A0 + 4 * K ^ 2 * A0 * Real.exp K := ⟨_, rfl⟩
  have A1p : 0 ≤ A1 := by rw [hA1]; positivity
  have C0 := D.C0
  refine ⟨A2 + A1 * D.C * 2, s0, by positivity, h0, h1, fun s sp hs q E mq mE bq bE bEq h k mh mk nh nk => ?_⟩
  have s1 := hs.trans h1
  obtain ⟨lh, nh', eh⟩ := real_part mh nh
  obtain ⟨lk, nk', ek⟩ := real_part mk nk
  have ww : ∀ z : ι → ℝ, Real.exp (D.c / 2 * ‖z‖ ^ 2) * Real.exp (D.c / 2 * ‖z‖ ^ 2) = D.w z := fun z => by
    unfold w; rw [← Real.exp_add]; congr 1; ring
  have e1 : ∀ z : ι → ℝ, 1 ≤ Real.exp (D.c / 2 * ‖z‖ ^ 2) := fun z => Real.one_le_exp (by have := D.c0; positivity)
  have pt : ∀ z, Real.exp (E z) ≤ 1 + s ^ 2 * q z + s ^ 3 * (A1 * D.w z) := fun z => by
    rw [← ww, hA1]
    refine exp_pt hK sp s1 (by have := sq_nonneg ‖z‖; linarith) (e1 z) (hA0 _ (sq_nonneg _)) (bq z) ?_ (bEq z)
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (bE z)
  have bq' : ∀ z, |q z| ≤ K * A0 * D.w z := fun z => by
    refine (bq z).trans ?_
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hK
    have a := hA0 (‖z‖ ^ 2) (sq_nonneg _)
    have b : 1 + ‖z‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ 4 := le_self_pow₀ (by have := sq_nonneg ‖z‖; linarith) (by norm_num)
    refine b.trans (a.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    rw [← ww]; exact le_mul_of_one_le_right (Real.exp_pos _).le (e1 z)
  obtain ⟨I1, -⟩ := D.form mh.ennreal_toReal mk.ennreal_toReal lh lk (g := fun z => 1 + s ^ 2 * q z)
    ((mq.const_mul _).const_add 1) (A := 1 + K * A0) (by positivity) fun z => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg s), add_mul, one_mul]
      refine add_le_add (D.w_one z) ((mul_le_of_le_one_left (abs_nonneg _) ?_).trans (bq' z))
      nlinarith
  obtain ⟨I2, B2⟩ := D.form mh.ennreal_toReal mk.ennreal_toReal lh lk (g := fun z => s ^ 3 * (A1 * D.w z))
    ((D.measurable_w.const_mul _).const_mul _) (A := s ^ 3 * A1) (by positivity) fun z => by
      have := (D.w_one z)
      rw [abs_of_nonneg (by positivity), mul_assoc]
  have F := Q s sp hs q mq bq' _ _ mh.ennreal_toReal mk.ennreal_toReal lh lk nh' nk'
  have pos : ∀ z, 0 ≤ 1 + s ^ 2 * q z + s ^ 3 * (A1 * D.w z) := fun z => (Real.exp_pos _).le.trans (pt z)
  calc _ ≤ ∫⁻ z, ENNReal.ofReal ((h (D.L1 z)).toReal * (k (D.L2 z)).toReal * (1 + s ^ 2 * q z)
        + (h (D.L1 z)).toReal * (k (D.L2 z)).toReal * (s ^ 3 * (A1 * D.w z))) ∂gm ι := by
        refine lintegral_mono_ae ?_
        filter_upwards [D.m1.quasiMeasurePreserving.ae eh, D.m2.quasiMeasurePreserving.ae ek] with z hz1 hz2
        rw [← mul_add, ENNReal.ofReal_mul (mul_nonneg toReal_nonneg toReal_nonneg),
          ENNReal.ofReal_mul toReal_nonneg, ← hz1, ← hz2]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pt z)) _
    _ = ENNReal.ofReal (∫ z, ((h (D.L1 z)).toReal * (k (D.L2 z)).toReal * (1 + s ^ 2 * q z)
        + (h (D.L1 z)).toReal * (k (D.L2 z)).toReal * (s ^ 3 * (A1 * D.w z))) ∂gm ι) := by
        refine (ofReal_integral_eq_lintegral_ofReal (I1.add I2) (.of_forall fun z => ?_)).symm
        dsimp only [Pi.zero_apply, Pi.add_apply]
        rw [← mul_add]; exact mul_nonneg (mul_nonneg toReal_nonneg toReal_nonneg) (pos z)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add I1 I2]
        have B3 := (le_abs_self _).trans B2
        have B4 : s ^ 3 * A1 * D.C * ((∫ x, (h x).toReal ^ 2 ∂gm κ) + ∫ x, (k x).toReal ^ 2 ∂gm κ)
            ≤ s ^ 3 * A1 * D.C * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have s4 : A2 * s ^ 4 ≤ A2 * s ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one sp.le s1 (by norm_num)) hA2
        have ex := Real.add_one_le_exp (s ^ 2 * (∫ z, q z ∂gm ι) + (A2 + A1 * D.C * 2) * s ^ 3)
        refine le_trans ?_ ex
        linarith

end EntData
end P4
