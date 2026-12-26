import P4Uniform.EntOne
import P4Uniform.EntSmooth
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shift of a small step

The form `qb` is the identity minus half of the two endpoint projections. Translating the Gaussian by `v` and
absorbing half of the density in each endpoint function leaves exactly the exponent `-qb v z - qb v v / 2`.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4

namespace EntData
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : EntData ι κ)

/-- `⟨v, w⟩ - ½ ⟨L₁ v, L₁ w⟩ - ½ ⟨L₂ v, L₂ w⟩`. -/
noncomputable def qb (v w : ι → ℝ) : ℝ :=
  ∑ i, v i * w i - (∑ j, D.L1 v j * D.L1 w j) / 2 - (∑ j, D.L2 v j * D.L2 w j) / 2

theorem qb_add_left (u v w : ι → ℝ) : D.qb (u + v) w = D.qb u w + D.qb v w := by
  unfold qb; simp only [map_add, Pi.add_apply, add_mul, sum_add_distrib]; ring
theorem qb_smul_left (c : ℝ) (v w : ι → ℝ) : D.qb (c • v) w = c * D.qb v w := by
  unfold qb; simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]; ring
theorem qb_comm (v w : ι → ℝ) : D.qb v w = D.qb w v := by
  unfold qb; simp only [mul_comm]
theorem qb_add_right (u v w : ι → ℝ) : D.qb u (v + w) = D.qb u v + D.qb u w := by
  rw [qb_comm, qb_add_left, qb_comm _ v, qb_comm _ w]
theorem qb_smul_right (c : ℝ) (v w : ι → ℝ) : D.qb v (c • w) = c * D.qb v w := by
  rw [qb_comm, qb_smul_left, qb_comm]
theorem qb_pos {v : ι → ℝ} (h : v ≠ 0) : 0 < D.qb v v := D.pos v h
theorem qb_nonneg (v : ι → ℝ) : 0 ≤ D.qb v v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [qb]
  · exact (D.qb_pos h).le

theorem solve [DecidableEq ι] : ∃ K : ℝ, 0 ≤ K ∧ ∀ g : ι → ℝ, ∃ v : ι → ℝ, (∀ w, D.qb v w = ∑ i, g i * w i) ∧ ‖v‖ ≤ K * ‖g‖ := by
  obtain ⟨T, hT⟩ : ∃ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ v i, T v i = D.qb v (Pi.single i 1) :=
    ⟨{ toFun := fun v i => D.qb v (Pi.single i 1)
       map_add' := fun u v => funext fun i => D.qb_add_left _ _ _
       map_smul' := fun c v => funext fun i => D.qb_smul_left _ _ _ }, fun _ _ => rfl⟩
  have ex : ∀ v w, D.qb v w = ∑ i, T v i * w i := fun v w => by
    obtain ⟨φ, hφ⟩ : ∃ φ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ w, φ w = D.qb v w :=
      ⟨{ toFun := fun w => D.qb v w
         map_add' := fun a b => D.qb_add_right _ _ _
         map_smul' := fun c a => D.qb_smul_right _ _ _ }, fun _ => rfl⟩
    rw [← hφ]
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (Pi.single i (w i) : ι → ℝ) = w i • Pi.single i 1 := by
      ext j; by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [this, map_smul, hφ, hT, smul_eq_mul, mul_comm]
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h
    have := D.qb_pos h
    rw [ex, hv] at this; simp at this
  obtain ⟨S, hS⟩ : ∃ S, S = (LinearEquiv.ofInjectiveEndo T inj).symm.toLinearMap.toContinuousLinearMap := ⟨_, rfl⟩
  refine ⟨‖S‖, norm_nonneg _, fun g => ⟨S g, fun w => ?_, S.le_opNorm g⟩⟩
  have : T (S g) = g := by
    rw [hS]; exact (LinearEquiv.ofInjectiveEndo T inj).apply_symm_apply g
  rw [ex, this]

/-- Translation of the bilinear form. -/
theorem shift (v : ι → ℝ) {h k : (κ → ℝ) → ℝ≥0∞} (mh : Measurable h) (mk : Measurable k) :
    ∃ h' k' : (κ → ℝ) → ℝ≥0∞, Measurable h' ∧ Measurable k' ∧ ∫⁻ x, h' x ^ 2 ∂gm κ = ∫⁻ x, h x ^ 2 ∂gm κ ∧
      ∫⁻ x, k' x ^ 2 ∂gm κ = ∫⁻ x, k x ^ 2 ∂gm κ ∧ ∀ F : (ι → ℝ) → ℝ, Measurable F →
        ∫⁻ z, h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (F z)) ∂gm ι
          = ∫⁻ z, h' (D.L1 z) * k' (D.L2 z) * ENNReal.ofReal (Real.exp (F (z + v) - D.qb v z - D.qb v v / 2)) ∂gm ι := by
  have half : ∀ (a : κ → ℝ) {f : (κ → ℝ) → ℝ≥0∞}, Measurable f → ∃ f' : (κ → ℝ) → ℝ≥0∞, Measurable f' ∧
      ∫⁻ x, f' x ^ 2 ∂gm κ = ∫⁻ x, f x ^ 2 ∂gm κ ∧ ∀ x, f' x = f (x + a) *
        ENNReal.ofReal (Real.exp (-(∑ j, a j * x j) / 2 - (∑ j, a j * a j) / 4)) := by
    intro a f mf
    have m1 : Measurable fun x : κ → ℝ => ENNReal.ofReal (Real.exp (-(∑ j, a j * x j) / 2 - (∑ j, a j * a j) / 4)) := by
      fun_prop
    refine ⟨fun x => f (x + a) * _, (mf.comp (measurable_add_const a)).mul m1, ?_, fun _ => rfl⟩
    have m2 : Measurable fun x : κ → ℝ => f x ^ 2 * ENNReal.ofReal (Real.exp (-(∑ j, a j * x j) + (∑ j, a j ^ 2) / 2)) :=
      (mf.pow_const 2).mul (by fun_prop)
    have e := lint_shift a m2
    refine Eq.trans ?_ (e.trans ?_)
    · refine lintegral_congr fun x => ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 3
      simp only [Pi.add_apply, mul_add, sum_add_distrib, sq]; push_cast; ring
    · refine lintegral_congr fun x => ?_
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have : -(∑ j, a j * x j) + (∑ j, a j ^ 2) / 2 + (∑ i, a i * x i - (∑ i, a i ^ 2) / 2) = 0 := by ring
      rw [this]; simp
  obtain ⟨h', mh', nh', eh⟩ := half (D.L1 v) mh
  obtain ⟨k', mk', nk', ek⟩ := half (D.L2 v) mk
  refine ⟨h', k', mh', mk', nh', nk', fun F mF => ?_⟩
  have m2 : Measurable fun z : ι → ℝ => h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (F z))
      * ENNReal.ofReal (Real.exp (-(∑ j, v j * z j) + (∑ j, v j ^ 2) / 2)) :=
    (((mh.comp D.m1.measurable).mul (mk.comp D.m2.measurable)).mul mF.exp.ennreal_ofReal).mul (by fun_prop)
  refine Eq.trans ?_ ((lint_shift v m2).symm.trans ?_)
  · refine lintegral_congr fun x => ?_
    rw [mul_assoc _ (ENNReal.ofReal _) (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have : -(∑ j, v j * x j) + (∑ j, v j ^ 2) / 2 + (∑ i, v i * x i - (∑ i, v i ^ 2) / 2) = 0 := by ring
    rw [this]; simp
  · refine lintegral_congr fun z => ?_
    rw [eh, ek, map_add, map_add]
    have r : ∀ a b c d e : ℝ≥0∞, a * b * c * d = a * b * (c * d) := fun a b c d _ => by ring
    have r' : ∀ a b c d e : ℝ≥0∞, a * b * (c * d) * e = a * c * (b * d * e) := fun a b c d e => by ring
    rw [r _ _ _ _ 0, r' _ _ _ _ _, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 3
    unfold qb
    simp only [Pi.add_apply, mul_add, sum_add_distrib, sq]; ring

/-- From normalized to arbitrary functions. -/
theorem homog {g : (ι → ℝ) → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ 0)
    (H : ∀ h k : (κ → ℝ) → ℝ≥0∞, Measurable h → Measurable k → ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1 → ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1 →
      ∫⁻ z, h (D.L1 z) * k (D.L2 z) * g z ∂gm ι ≤ M)
    {h k : (κ → ℝ) → ℝ≥0∞} (mh : Measurable h) (mk : Measurable k) :
    ∫⁻ z, h (D.L1 z) * k (D.L2 z) * g z ∂gm ι
      ≤ (∫⁻ x, h x ^ 2 ∂gm κ) ^ (1 / 2 : ℝ) * (∫⁻ x, k x ^ 2 ∂gm κ) ^ (1 / 2 : ℝ) * M := by
  obtain ⟨a, ha⟩ : ∃ a, a = ∫⁻ x, h x ^ 2 ∂gm κ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∫⁻ x, k x ^ 2 ∂gm κ := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have z1 : a = 0 → ∫⁻ z, h (D.L1 z) * k (D.L2 z) * g z ∂gm ι = 0 := fun h0 => by
    rw [ha, lintegral_eq_zero_iff (mh.pow_const 2)] at h0
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [D.m1.quasiMeasurePreserving.ae h0] with z hz
    have : h (D.L1 z) = 0 := by simpa using hz
    simp [this]
  have z2 : b = 0 → ∫⁻ z, h (D.L1 z) * k (D.L2 z) * g z ∂gm ι = 0 := fun h0 => by
    rw [hb, lintegral_eq_zero_iff (mk.pow_const 2)] at h0
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [D.m2.quasiMeasurePreserving.ae h0] with z hz
    have : k (D.L2 z) = 0 := by simpa using hz
    simp [this]
  by_cases a0 : a = 0
  · rw [z1 a0]; exact bot_le
  by_cases b0 : b = 0
  · rw [z2 b0]; exact bot_le
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have a' : a ^ (1 / 2 : ℝ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, a0]
  have b' : b ^ (1 / 2 : ℝ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, b0]
  by_cases a1 : a = ⊤
  · rw [a1, ENNReal.top_rpow_of_pos hp, ENNReal.top_mul b', ENNReal.top_mul hM]; exact le_top
  by_cases b1 : b = ⊤
  · rw [b1, ENNReal.top_rpow_of_pos hp, ENNReal.mul_top a', ENNReal.top_mul hM]; exact le_top
  have a2 : a ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le a1
  have b2 : b ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le b1
  have sqh : ∀ {c : ℝ≥0∞}, (c ^ (1 / 2 : ℝ)) ^ 2 = c := fun {c} => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have nrm : ∀ {f : (κ → ℝ) → ℝ≥0∞} {c : ℝ≥0∞}, Measurable f → c = ∫⁻ x, f x ^ 2 ∂gm κ → c ≠ 0 → c ≠ ⊤ →
      ∫⁻ x, ((c ^ (1 / 2 : ℝ))⁻¹ * f x) ^ 2 ∂gm κ ≤ 1 := fun {f c} mf hc c0 c1 => by
    simp only [mul_pow]
    rw [lintegral_const_mul _ (mf.pow_const 2), ← hc, ← ENNReal.inv_pow, sqh, ENNReal.inv_mul_cancel c0 c1]
  have := H _ _ (mh.const_mul (a ^ (1 / 2 : ℝ))⁻¹) (mk.const_mul (b ^ (1 / 2 : ℝ))⁻¹) (nrm mh ha a0 a1) (nrm mk hb b0 b1)
  calc _ = ∫⁻ z, a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * ((a ^ (1 / 2 : ℝ))⁻¹ * h (D.L1 z) * ((b ^ (1 / 2 : ℝ))⁻¹ * k (D.L2 z)) * g z) ∂gm ι := by
        refine lintegral_congr fun z => ?_
        have r : ∀ p q p' q' u v w : ℝ≥0∞, p * q * (p' * u * (q' * v) * w) = (p * p') * (q * q') * (u * v * w) :=
          fun _ _ _ _ _ _ _ => by ring
        rw [r, ENNReal.mul_inv_cancel a' a2, ENNReal.mul_inv_cancel b' b2]; simp
    _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top a2 b2)
    _ ≤ _ := mul_le_mul_right this _

end EntData
end P4
