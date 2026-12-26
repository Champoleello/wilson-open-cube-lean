import P4Uniform.EntShift

/-!
# Composition of two scales

If the averaged inequality holds at scale `r` with bound `M`, the inequality at scale `√(r² + s²)` reduces to
one step at scale `s` against `M`.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
namespace EntData
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : EntData ι κ)

theorem compose {r s R : ℝ} (R0 : 0 < R) (hR : R ^ 2 = r ^ 2 + s ^ 2)
    {f : (ι → ℝ) → ℝ≥0∞} (mf : Measurable f) {M : (ι → ℝ) → ℝ≥0∞} (M0 : ∀ x, M x ≠ 0) (x : ι → ℝ)
    (H : ∀ y, ∀ h k : (κ → ℝ) → ℝ≥0∞, Measurable h → Measurable k → ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1 → ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1 →
      ∫⁻ z, h (D.L1 z) * k (D.L2 z) * f (y + r • z) ∂gm ι ≤ M y)
    {N : ℝ≥0∞} (S : ∀ h k : (κ → ℝ) → ℝ≥0∞, Measurable h → Measurable k → ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1 → ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1 →
      ∫⁻ z, h (D.L1 z) * k (D.L2 z) * M (x + s • z) ∂gm ι ≤ N)
    (h k : (κ → ℝ) → ℝ≥0∞) (mh : Measurable h) (mk : Measurable k) (nh : ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1) (nk : ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1) :
    ∫⁻ z, h (D.L1 z) * k (D.L2 z) * f (x + R • z) ∂gm ι ≤ N := by
  have ab : (s / R) ^ 2 + (r / R) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hR, add_comm]; exact div_self (by rw [← hR]; positivity)
  have sqh : ∀ {c : ℝ≥0∞}, (c ^ (1 / 2 : ℝ)) ^ 2 = c := fun {c} => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have side : ∀ h : (κ → ℝ) → ℝ≥0∞, Measurable h → ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1 →
      Measurable (fun a : κ → ℝ => (∫⁻ b, h ((s / R) • a + (r / R) • b) ^ 2 ∂gm κ) ^ (1 / 2 : ℝ)) ∧
      ∫⁻ a, ((∫⁻ b, h ((s / R) • a + (r / R) • b) ^ 2 ∂gm κ) ^ (1 / 2 : ℝ)) ^ 2 ∂gm κ ≤ 1 := fun h mh nh => by
    have m : Measurable fun p : (κ → ℝ) × (κ → ℝ) => h ((s / R) • p.1 + (r / R) • p.2) ^ 2 :=
      (mh.comp (by fun_prop)).pow_const 2
    refine ⟨m.lintegral_prod_right'.pow_const _, ?_⟩
    simp only [sqh]
    rw [← lintegral_prod _ m.aemeasurable]
    have := (mp_rot (κ := κ) ab).lintegral_comp (mh.pow_const 2)
    exact this.trans_le nh
  obtain ⟨m1, n1⟩ := side h mh nh
  obtain ⟨m2, n2⟩ := side k mk nk
  have ml1 : Measurable D.L1 := D.m1.measurable
  have ml2 : Measurable D.L2 := D.m2.measurable
  have mF : Measurable fun z : ι → ℝ => h (D.L1 z) * k (D.L2 z) * f (x + R • z) :=
    ((mh.comp ml1).mul (mk.comp ml2)).mul (mf.comp (by fun_prop))
  have e := (mp_rot (κ := ι) ab).lintegral_comp mF
  have mF' : Measurable fun p : (ι → ℝ) × (ι → ℝ) => h (D.L1 ((s / R) • p.1 + (r / R) • p.2))
      * k (D.L2 ((s / R) • p.1 + (r / R) • p.2)) * f (x + R • ((s / R) • p.1 + (r / R) • p.2)) :=
    mF.comp (by fun_prop : Measurable fun p : (ι → ℝ) × (ι → ℝ) => (s / R) • p.1 + (r / R) • p.2)
  rw [← e, lintegral_prod _ mF'.aemeasurable]
  refine le_trans (lintegral_mono fun a => ?_) (S _ _ m1 m2 n1 n2)
  have q := D.homog (g := fun z => f (x + s • a + r • z)) (M0 (x + s • a)) (H (x + s • a))
    (h := fun b => h ((s / R) • D.L1 a + (r / R) • b)) (k := fun b => k ((s / R) • D.L2 a + (r / R) • b))
    (mh.comp (by fun_prop)) (mk.comp (by fun_prop))
  refine le_trans (le_of_eq ?_) q
  refine lintegral_congr fun b => ?_
  have : x + R • ((s / R) • a + (r / R) • b) = x + s • a + r • b := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ R0.ne', mul_div_cancel₀ _ R0.ne', add_assoc]
  simp only [map_add, map_smul, this]

end EntData
end P4
