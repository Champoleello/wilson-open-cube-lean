import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The standard Gaussian measure on `ℝ^κ`

Translation density, stability under rotation, exponential moments.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4

variable {κ : Type*} [Fintype κ]

/-- The standard Gaussian probability on `ℝ^κ`. -/
noncomputable def gm (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gm κ) := by unfold gm; infer_instance

/-- Its density. -/
noncomputable def gd (x : κ → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

theorem gd_pos (x : κ → ℝ) : 0 < gd x := prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

theorem measurable_gd : Measurable (gd : (κ → ℝ) → ℝ) :=
  Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

theorem gm_eq : gm κ = volume.withDensity fun x => ENNReal.ofReal (gd x) := by
  symm
  unfold gm
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hms : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hms, ← lintegral_indicator hms]
  have e : ∀ x : κ → ℝ, (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (gd x)) x
      = ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := fun x => by
    by_cases h : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]; unfold gd; congr 1
      exact prod_congr rfl fun i _ => (Set.indicator_of_mem (h i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  simp only [e]
  have nn : ∀ i t, 0 ≤ (s i).indicator (gaussianPDFReal 0 1) t := fun i t =>
    Set.indicator_nonneg (fun t _ => gaussianPDFReal_nonneg _ _ _) t
  have int : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 1)) := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun i => (s i).indicator (gaussianPDFReal 0 1)) int)
    (.of_forall fun x => prod_nonneg fun i _ => nn i _),
    integral_fintype_prod_eq_prod (fun i => (s i).indicator (gaussianPDFReal 0 1)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (nn i)]
  refine prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i), gaussianReal_apply_eq_integral _ one_ne_zero]

theorem gd_add (x v : κ → ℝ) :
    gd x = gd (x + v) * Real.exp (∑ i, v i * (x + v) i - (∑ i, v i ^ 2) / 2) := by
  unfold gd
  rw [sum_div, ← sum_sub_distrib, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [gaussianPDFReal_def, Pi.add_apply]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2; simp; ring

/-- Cameron-Martin. -/
theorem lint_shift (v : κ → ℝ) {f : (κ → ℝ) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f (x + v) ∂gm κ
    = ∫⁻ x, f x * ENNReal.ofReal (Real.exp (∑ i, v i * x i - (∑ i, v i ^ 2) / 2)) ∂gm κ := by
  have m1 : Measurable fun x : κ → ℝ => ENNReal.ofReal (gd x) := measurable_gd.ennreal_ofReal
  have m2 : Measurable fun x : κ → ℝ => ENNReal.ofReal (Real.exp (∑ i, v i * x i - (∑ i, v i ^ 2) / 2)) := by
    fun_prop
  rw [gm_eq, lintegral_withDensity_eq_lintegral_mul _ m1 (show Measurable fun x => f (x + v) from hf.comp (measurable_add_const v)),
    lintegral_withDensity_eq_lintegral_mul _ m1 (show Measurable fun x => f x *
      ENNReal.ofReal (Real.exp (∑ i, v i * x i - (∑ i, v i ^ 2) / 2)) from hf.mul m2)]
  refine Eq.trans ?_ (lintegral_add_right_eq_self _ v)
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [gd_add x v, ENNReal.ofReal_mul (gd_pos _).le]
  ring

theorem map_shift (v : κ → ℝ) : (gm κ).map (fun x => x + v)
    = (gm κ).withDensity fun x => ENNReal.ofReal (Real.exp (∑ i, v i * x i - (∑ i, v i ^ 2) / 2)) := by
  have m2 : Measurable fun x : κ → ℝ => ENNReal.ofReal (Real.exp (∑ i, v i * x i - (∑ i, v i ^ 2) / 2)) := by
    fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_add_const v), lint_shift v hf, lintegral_withDensity_eq_lintegral_mul _ m2 hf]
  exact lintegral_congr fun x => by simp [mul_comm]

theorem int_shift (v : κ → ℝ) (f : (κ → ℝ) → ℝ) : ∫ x, f (x + v) ∂gm κ
    = ∫ x, f x * Real.exp (∑ i, v i * x i - (∑ i, v i ^ 2) / 2) ∂gm κ := by
  have := (MeasurableEquiv.addRight v).measurableEmbedding.integral_map (μ := gm κ) f
  refine this.symm.trans ?_
  change ∫ x, f x ∂((gm κ).map fun x => x + v) = _
  have m2 : Measurable fun x : κ → ℝ => ENNReal.ofReal (Real.exp (∑ i, v i * x i - (∑ i, v i ^ 2) / 2)) := by
    fun_prop
  rw [map_shift, integral_withDensity_eq_integral_toReal_smul₀ m2.aemeasurable (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- Rotation of two independent copies. -/
theorem mp_rot {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun p : (κ → ℝ) × (κ → ℝ) => a • p.1 + b • p.2) ((gm κ).prod (gm κ)) (gm κ) := by
  have one : MeasurePreserving (fun p : ℝ × ℝ => a * p.1 + b * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    have e : (fun p : ℝ × ℝ => a * p.1 + b * p.2) = (fun p => p.1 + p.2) ∘ Prod.map (a * ·) (b * ·) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_mul]
    change (gaussianReal _ _ ∗ gaussianReal _ _) = _
    rw [gaussianReal_conv_gaussianReal]
    congr 1
    · simp
    · ext; simpa using h
  have A := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ κ (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)).symm
  have P := measurePreserving_pi (fun _ : κ => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => gaussianReal 0 1) (fun _ => one)
  exact P.comp A

theorem mp_eval (i : κ) : MeasurePreserving (fun x : κ → ℝ => x i) (gm κ) (gaussianReal 0 1) :=
  measurePreserving_eval _ i

theorem int_eval (i : κ) : ∫ x, x i ∂gm κ = 0 := by
  rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← (mp_eval i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]

theorem exp_sq_int {c : ℝ} (hc : c < 1 / 2) : Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (.of_forall fun _ => gaussianPDF_lt_top)]
  have := (integrable_exp_neg_mul_sq (show 0 < 1 / 2 - c by linarith)).const_mul (√(2 * Real.pi * (1 : NNReal)))⁻¹
  refine this.congr (.of_forall fun x => ?_)
  dsimp only
  rw [toReal_gaussianPDF, gaussianPDFReal_def, smul_eq_mul]
  dsimp only
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2; simp; ring

/-- Exponential square moments. -/
theorem exp_nsq_int {c : ℝ} (h0 : 0 ≤ c) (hc : c < 1 / 2) :
    Integrable (fun x : κ → ℝ => Real.exp (c * ‖x‖ ^ 2)) (gm κ) := by
  have : Integrable (fun x : κ → ℝ => ∏ i, Real.exp (c * x i ^ 2)) (gm κ) :=
    Integrable.fintype_prod (f := fun _ t => Real.exp (c * t ^ 2)) fun _ => exp_sq_int hc
  refine this.mono (by fun_prop) (.of_forall fun x => ?_)
  rw [← Real.exp_sum, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, ← mul_sum]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ h0)
  exact norm_sq_le_sum x
where
  norm_sq_le_sum (x : κ → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
    have nn : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.le_sqrt (norm_nonneg _) nn]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

end P4
