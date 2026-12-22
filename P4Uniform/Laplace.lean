import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# A function with vanishing Laplace transform is zero
-/

open MeasureTheory ENNReal ProbabilityTheory

namespace P4

variable {ι : Type*} [Fintype ι]

theorem laplace_zero {g : (ι → ℝ) → ℝ}
    (hi : ∀ t : ι → ℝ, Integrable fun x => Real.exp (∑ i, t i * x i) * g x)
    (h0 : ∀ t : ι → ℝ, ∫ x, Real.exp (∑ i, t i * x i) * g x = 0) : g =ᵐ[volume] 0 := by
  classical
  have hg : Integrable g := by simpa using hi 0
  have key : ∀ s : ℝ → ℝ, (s = id ∨ s = Neg.neg) →
      ∀ t : ι → ℝ, Integrable (fun x => Real.exp (∑ i, t i * x i)) (volume.withDensity fun x => ENNReal.ofReal (s (g x)))
        ∧ ∫ x, Real.exp (∑ i, t i * x i) ∂(volume.withDensity fun x => ENNReal.ofReal (s (g x)))
          = ∫ x, Real.exp (∑ i, t i * x i) * max (s (g x)) 0 := by
    intro s hs t
    have hsm : AEMeasurable (fun x => ENNReal.ofReal (s (g x))) := by
      rcases hs with rfl | rfl
      · exact hg.aemeasurable.ennreal_ofReal
      · exact hg.aemeasurable.neg.ennreal_ofReal
    have hlt : ∀ᵐ x, ENNReal.ofReal (s (g x)) < ⊤ := .of_forall fun x => ENNReal.ofReal_lt_top
    constructor
    · rw [integrable_withDensity_iff_integrable_smul₀' hsm hlt]
      refine (hi t).mono ?_ (.of_forall fun x => ?_)
      · exact (hsm.ennreal_toReal.aestronglyMeasurable).smul
          (Continuous.aestronglyMeasurable (by fun_prop))
      · rw [ENNReal.toReal_ofReal', smul_eq_mul, norm_mul, norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        rcases hs with rfl | rfl
        · exact max_le (le_abs_self _) (abs_nonneg _)
        · exact max_le (neg_le_abs _) (abs_nonneg _)
    · rw [integral_withDensity_eq_integral_toReal_smul₀ hsm hlt]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm]
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (ι → ℝ), μ = volume.withDensity fun x => ENNReal.ofReal (id (g x)) :=
    ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ : Measure (ι → ℝ), μ = volume.withDensity fun x => ENNReal.ofReal (-g x) :=
    ⟨_, rfl⟩
  have k1 := key id (Or.inl rfl)
  have k2 := key Neg.neg (Or.inr rfl)
  rw [← hμ] at k1
  rw [← hμ'] at k2
  have fin1 : IsFiniteMeasure μ := by
    have := (k1 0).1; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.exp_zero] at this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
  have fin2 : IsFiniteMeasure μ' := by
    have := (k2 0).1; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.exp_zero] at this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
  have eqI : ∀ t : ι → ℝ, ∫ x, Real.exp (∑ i, t i * x i) ∂μ = ∫ x, Real.exp (∑ i, t i * x i) ∂μ' := by
    intro t
    rw [(k1 t).2, (k2 t).2, ← sub_eq_zero, ← integral_sub]
    · refine Eq.trans ?_ (h0 t)
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [id]
      rw [← mul_sub]; congr 1
      rcases le_total 0 (g x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · refine (hi t).mono ?_ (.of_forall fun x => ?_)
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
          (hg.aestronglyMeasurable.sup aestronglyMeasurable_const)
      · rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
    · refine (hi t).mono ?_ (.of_forall fun x => ?_)
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
          (hg.aestronglyMeasurable.neg.sup aestronglyMeasurable_const)
      · rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _)
  have hzero : μ = 0 ↔ μ' = 0 := by
    have := eqI 0
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.exp_zero, integral_const, smul_eq_mul,
      mul_one] at this
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff,
      ← measureReal_eq_zero_iff, this]
  have hE : μ = μ' := by
    refine Measure.ext_of_charFunDual (funext fun D => ?_)
    have hD : ∀ (t : ℝ) (x : ι → ℝ), t * D x = ∑ i, (t * D (Pi.single i 1)) * x i := by
      intro t x
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (x i) : ι → ℝ) = x i • Pi.single i 1 := by
        ext j; by_cases h : j = i
        · subst h; simp
        · simp [h]
      rw [this, map_smul, smul_eq_mul]; ring
    have hm : mgf (fun x => D x) μ = mgf (fun x => D x) μ' := by
      funext t; unfold mgf; exact (integral_congr_ae (.of_forall fun x => by rw [hD])).trans
        ((eqI fun i => t * D (Pi.single i 1)).trans (integral_congr_ae (.of_forall fun x => by dsimp only; rw [hD])))
    have hs : integrableExpSet (fun x => D x) μ = Set.univ := by
      ext t; simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (k1 fun i => t * D (Pi.single i 1)).1.congr (.of_forall fun x => by dsimp only; rw [← hD])
    have hc := eqOn_complexMGF_of_mgf' hm hzero (x := Complex.I) (by rw [hs]; simp)
    rw [charFunDual_apply, charFunDual_apply]
    unfold complexMGF at hc
    simpa only [mul_comm] using hc
  rw [hμ, hμ'] at hE
  have fl : ∫⁻ x, ENNReal.ofReal (id (g x)) ≠ ⊤ := by
    have := measure_ne_top μ Set.univ
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this
  have := (withDensity_eq_iff hg.aemeasurable.ennreal_ofReal hg.aemeasurable.neg.ennreal_ofReal fl).1 hE
  filter_upwards [this] with x hx
  simp only [Pi.neg_apply] at hx
  rcases lt_trichotomy (g x) 0 with h | h | h
  · rw [ENNReal.ofReal_of_nonpos h.le] at hx
    exact absurd hx (ENNReal.ofReal_pos.2 (neg_pos.2 h)).ne
  · exact h
  · rw [ENNReal.ofReal_of_nonpos (neg_neg_of_pos h).le] at hx
    exact absurd hx (ENNReal.ofReal_pos.2 h).ne'

end P4
