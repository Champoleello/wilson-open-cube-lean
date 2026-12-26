import P4Uniform.EntAvg
import P4Uniform.EntFlow

/-!
# Initial scale

For a Lipschitz function the inequality holds at scale `s` with an error of order `s`.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
namespace EntData
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : EntData ι κ)

theorem hk_le {h k : (κ → ℝ) → ℝ≥0∞} (mh : Measurable h) (mk : Measurable k) (nh : ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1)
    (nk : ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1) : ∫⁻ z, h (D.L1 z) * k (D.L2 z) ∂gm ι ≤ 1 := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (gm ι) (Real.HolderConjugate.two_two)
    (mh.comp D.m1.measurable).aemeasurable (mk.comp D.m2.measurable).aemeasurable
  have e1 := D.m1.lintegral_comp (mh.pow_const 2)
  have e2 := D.m2.lintegral_comp (mk.pow_const 2)
  have c : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by rw [← ENNReal.rpow_natCast]; norm_num
  simp only [Function.comp, c, e1, e2, Pi.mul_apply] at H
  refine H.trans (mul_le_one' ?_ ?_)
  · exact ENNReal.rpow_le_one nh (by norm_num)
  · exact ENNReal.rpow_le_one nk (by norm_num)

theorem int_norm : Integrable (fun z : ι → ℝ => ‖z‖) (gm ι) :=
  int_poly.mono' (by fun_prop) (.of_forall fun z => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ ^ 2)])

theorem base {F : (ι → ℝ) → ℝ} {B l : ℝ} (mF : Measurable F) (b : ∀ x, |F x| ≤ B) (l0 : 0 ≤ l)
    (lip : ∀ a a', |F a - F a'| ≤ l * ‖a - a'‖) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 < s → s ≤ 1 → ∀ x,
    ∀ h k : (κ → ℝ) → ℝ≥0∞, Measurable h → Measurable k → ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1 → ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1 →
      ∫⁻ z, h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (F (x + s • z))) ∂gm ι
        ≤ ENNReal.ofReal (Real.exp (Wg (D.Gt F (s ^ 2)) s x + C * s)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∫ z : ι → ℝ, ‖z‖ ∂gm ι := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact integral_nonneg fun _ => norm_nonneg _
  have c0 := D.c0; have C0 := D.C0
  obtain ⟨L, hL⟩ : ∃ L, L = Real.exp (l ^ 2 / (4 * D.c)) := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; exact Real.exp_pos _
  refine ⟨L * (D.C * 2) + l * P, by positivity, fun s sp s1 x h k mh mk nh nk => ?_⟩
  have low : F x - l * P * s ≤ Wg (D.Gt F (s ^ 2)) s x := by
    have i1 : Integrable (fun y : ι → ℝ => F x - l * s * ‖y‖) (gm ι) := (integrable_const _).sub (int_norm.const_mul _)
    have e : F x - l * P * s = ∫ y : ι → ℝ, (F x - l * s * ‖y‖) ∂gm ι := by
      rw [integral_sub (integrable_const _) (int_norm.const_mul _), integral_const_mul, ← hP]; simp; ring
    rw [e]
    refine integral_mono i1 (int_bdd ((D.measurable_Gt b (pow_pos sp 2)).comp (by fun_prop)) fun y => D.Gt_le b (pow_pos sp 2) _) fun y => ?_
    refine le_trans ?_ (D.le_Gt b (pow_pos sp 2) _)
    have := (abs_le.1 (lip (x + s • y) x)).1
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg sp.le] at this
    dsimp only; linarith
  have pt : ∀ z : ι → ℝ, Real.exp (F (x + s • z)) ≤ Real.exp (F x) * (1 + s * L * Real.exp (D.c * ‖z‖ ^ 2)) := fun z => by
    have a := (abs_le.1 (lip (x + s • z) x)).2
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg sp.le] at a
    have cv := convexOn_exp.2 (Set.mem_univ (l * ‖z‖)) (Set.mem_univ 0) sp.le (sub_nonneg.2 s1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at cv
    have y : Real.exp (l * ‖z‖) ≤ L * Real.exp (D.c * ‖z‖ ^ 2) := by
      rw [hL, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have := div_nonneg (sq_nonneg (l - 2 * D.c * ‖z‖)) (by positivity : 0 ≤ 4 * D.c)
      have e : (l - 2 * D.c * ‖z‖) ^ 2 / (4 * D.c) = l ^ 2 / (4 * D.c) + D.c * ‖z‖ ^ 2 - l * ‖z‖ := by field_simp; ring
      linarith
    have := mul_le_mul_of_nonneg_left y sp.le
    calc Real.exp (F (x + s • z)) ≤ Real.exp (F x + s * (l * ‖z‖)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (F x) * Real.exp (s * (l * ‖z‖)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have mm := D.mom h k mh mk
  have m0 : Measurable fun z : ι → ℝ => h (D.L1 z) * k (D.L2 z) := (mh.comp D.m1.measurable).mul (mk.comp D.m2.measurable)
  have tot : ∫⁻ z, h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (1 + s * L * Real.exp (D.c * ‖z‖ ^ 2)) ∂gm ι
      ≤ ENNReal.ofReal (1 + s * L * (D.C * 2)) := by
    calc _ = ∫⁻ z, (h (D.L1 z) * k (D.L2 z) + ENNReal.ofReal (s * L) * (h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (D.c * ‖z‖ ^ 2)))) ∂gm ι := by
          refine lintegral_congr fun z => ?_
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity)]; ring
      _ = (∫⁻ z, h (D.L1 z) * k (D.L2 z) ∂gm ι) + ENNReal.ofReal (s * L) * ∫⁻ z, h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (D.c * ‖z‖ ^ 2)) ∂gm ι := by
          rw [lintegral_add_left m0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ 1 + ENNReal.ofReal (s * L) * (ENNReal.ofReal D.C * (1 + 1)) :=
          add_le_add (D.hk_le mh mk nh nk) (mul_le_mul_right (mm.trans (mul_le_mul_right (add_le_add nh nk) _)) _)
      _ = _ := by
          have : (1 + 1 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [this, ← ENNReal.ofReal_mul C0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (F x)) * (h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (1 + s * L * Real.exp (D.c * ‖z‖ ^ 2))) ∂gm ι := by
        refine lintegral_mono fun z => ?_
        refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (pt z)) _).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right tot _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.add_one_le_exp (s * L * (D.C * 2))
      calc _ ≤ Real.exp (F x) * Real.exp (s * L * (D.C * 2)) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (F x + s * L * (D.C * 2)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end EntData
end P4
