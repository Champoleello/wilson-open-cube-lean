import P4Uniform.Main
import P4Uniform.Taylor

/-!
# The one-link normalizer

In the logarithmic chart, scaled by `g = β^{-1/2}`, the Haar density of `SU(2)` is
`(g³/2π²) sinc²(g|x|)` on `|x| < π/g`. Hence `c_β = (g³/2π²) · Zg g`, and here we prove
`Zg g = (2π)^{3/2} (1 + O(g²))`, formula (7) of the manuscript.
-/

open MeasureTheory Finset

namespace P4

/-- Integrand of the normalizer, zero outside the chart. -/
noncomputable def zint (g : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  if g * nrm x < Real.pi then
    Real.sinc (g * nrm x) ^ 2 * Real.exp (-((1 - Real.cos (g * nrm x)) / g ^ 2)) else 0

/-- The normalizer, up to the factor `g³/2π²`. -/
noncomputable def Zg (g : ℝ) : ℝ := ∫ x, zint g x

theorem exp_diff {a b m : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * Real.exp (-m) := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 (neg_le_neg h)]), abs_sub_comm,
    abs_of_nonneg (by linarith)]
  have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (a - b)
  have h3 := Real.exp_pos (-a)
  have h4 : Real.exp (-a) ≤ Real.exp (-m) := Real.exp_le_exp.2 (by linarith)
  calc Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (a - b)) := by rw [h1]; ring
    _ ≤ Real.exp (-a) * (b - a) := mul_le_mul_of_nonneg_left (by linarith) h3.le
    _ ≤ Real.exp (-m) * (b - a) := by
        apply mul_le_mul_of_nonneg_right h4; linarith
    _ = _ := by ring

/-- Pointwise comparison with the Gaussian. -/
theorem zint_sub_le {g : ℝ} (hg : 0 < g) (x : Fin 3 → ℝ) :
    |zint g x - Real.exp (-(nrm x ^ 2 / 2))|
      ≤ g ^ 2 * ((3 * nrm x ^ 4 + 8 * nrm x ^ 2) * Real.exp (-(2 / Real.pi ^ 2 * nrm x ^ 2))) := by
  have hr := nrm_nonneg x
  unfold zint
  generalize nrm x = r at hr ⊢
  have hpi := Real.two_le_pi
  have hpi2 : 4 ≤ Real.pi ^ 2 := by nlinarith
  have hc : 2 / Real.pi ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hE : Real.exp (-(r ^ 2 / 2)) ≤ Real.exp (-(2 / Real.pi ^ 2 * r ^ 2)) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg r])
  have hE0 := Real.exp_pos (-(2 / Real.pi ^ 2 * r ^ 2))
  have hs0 : 0 ≤ g * r := by positivity
  have hg2 : 0 < g ^ 2 := by positivity
  split_ifs with h
  · set E := Real.exp (-(2 / Real.pi ^ 2 * r ^ 2))
    set a := (1 - Real.cos (g * r)) / g ^ 2 with ha
    have h1 : 2 / Real.pi ^ 2 * r ^ 2 ≤ a := by
      have := Real.cos_le_one_sub_mul_cos_sq (x := g * r) (by rw [abs_of_nonneg hs0]; exact h.le)
      rw [ha, le_div_iff₀ hg2]
      nlinarith
    have h2 : |a - r ^ 2 / 2| ≤ 3 * g ^ 2 * r ^ 4 := by
      have := cos_quad (g * r)
      have e : a - r ^ 2 / 2 = (1 - Real.cos (g * r) - (g * r) ^ 2 / 2) / g ^ 2 := by
        rw [ha]; field_simp
      rw [e, abs_div, abs_of_pos hg2, div_le_iff₀ hg2]
      refine this.trans (le_of_eq (by ring))
    have h3 : |Real.exp (-a) - Real.exp (-(r ^ 2 / 2))| ≤ 3 * g ^ 2 * r ^ 4 * E :=
      (exp_diff h1 (by nlinarith [sq_nonneg r])).trans (by gcongr)
    have h4 : |Real.sinc (g * r) ^ 2 - 1| ≤ 4 * (g * r) ^ 2 := by
      have k1 := sinc_quad (g * r)
      have k2 := Real.abs_sinc_le_one (g * r)
      have k3 : |1 + Real.sinc (g * r)| ≤ 2 := by
        rw [abs_le] at k2 ⊢; constructor <;> linarith [k2.1, k2.2]
      have := abs_mul_le' k1 k3
      rw [show Real.sinc (g * r) ^ 2 - 1 = -((1 - Real.sinc (g * r)) * (1 + Real.sinc (g * r))) by
        ring, abs_neg]
      linarith
    have h5 : Real.exp (-a) ≤ E := Real.exp_le_exp.2 (by linarith)
    have h6 : |(Real.sinc (g * r) ^ 2 - 1) * Real.exp (-a)| ≤ 4 * (g * r) ^ 2 * E :=
      abs_mul_le' h4 (by rwa [abs_of_pos (Real.exp_pos _)])
    have e : Real.sinc (g * r) ^ 2 * Real.exp (-a) - Real.exp (-(r ^ 2 / 2))
        = (Real.sinc (g * r) ^ 2 - 1) * Real.exp (-a)
          + (Real.exp (-a) - Real.exp (-(r ^ 2 / 2))) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h6 h3).trans ?_)
    have : 0 ≤ g ^ 2 * r ^ 2 * E := by positivity
    nlinarith
  · have h1 : 1 ≤ (g * r) ^ 2 := one_le_pow₀ (by linarith [not_lt.1 h])
    rw [zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    refine hE.trans ?_
    have h2 : 0 ≤ g ^ 2 * (3 * r ^ 4) := by positivity
    calc Real.exp (-(2 / Real.pi ^ 2 * r ^ 2)) = 1 * Real.exp (-(2 / Real.pi ^ 2 * r ^ 2)) := by ring
      _ ≤ (g ^ 2 * (3 * r ^ 4 + 8 * r ^ 2)) * Real.exp (-(2 / Real.pi ^ 2 * r ^ 2)) := by
          gcongr; nlinarith
      _ = _ := by ring

theorem gauss_integrable {b : ℝ} (hb : 0 < b) :
    Integrable fun x : Fin 3 → ℝ => Real.exp (-(b * nrm x ^ 2)) := by
  have h : Integrable (fun x : Fin 3 → ℝ => ∏ i, Real.exp (-b * x i ^ 2)) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hb
  refine h.congr (.of_forall fun x => ?_)
  simp only
  rw [← Real.exp_sum, nrm_sq, Fin.sum_univ_three]; ring_nf

theorem gauss_integral :
    ∫ x : Fin 3 → ℝ, Real.exp (-(nrm x ^ 2 / 2)) = √(2 * Real.pi) ^ 3 := by
  have h : ∀ x : Fin 3 → ℝ, Real.exp (-(nrm x ^ 2 / 2)) = ∏ i, Real.exp (-(1 / 2) * x i ^ 2) := by
    intro x; rw [← Real.exp_sum, nrm_sq, Fin.sum_univ_three]; ring_nf
  simp only [h]
  rw [integral_fintype_prod_volume_eq_prod (fun _ y => Real.exp (-(1 / 2 : ℝ) * y ^ 2))]
  simp only [integral_gaussian, prod_const, card_univ, Fintype.card_fin]
  congr 2; ring

theorem continuous_nrm : Continuous nrm := by unfold nrm; fun_prop

theorem zint_measurable (g : ℝ) : Measurable (zint g) := by
  have h1 : Measurable nrm := continuous_nrm.measurable
  have h2 : Measurable Real.sinc := Real.continuous_sinc.measurable
  unfold zint
  refine Measurable.ite (measurableSet_lt (h1.const_mul g) measurable_const) ?_ measurable_const
  exact ((h2.comp (h1.const_mul g)).pow_const 2).mul (by fun_prop)

/-- `Zg g = (2π)^{3/2} + O(g²)`. -/
theorem Zg_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ g : ℝ, 0 < g → |Zg g - √(2 * Real.pi) ^ 3| ≤ K * g ^ 2 := by
  set c := 2 / Real.pi ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set D := 3 * (4 / c) ^ 2 + 8 * (4 / c) with hD
  have hD0 : 0 ≤ D := by positivity
  have hi := gauss_integrable (b := c / 2) (by positivity)
  refine ⟨D * ∫ x : Fin 3 → ℝ, Real.exp (-(c / 2 * nrm x ^ 2)), ?_, ?_⟩
  · exact mul_nonneg hD0 (integral_nonneg fun x => (Real.exp_pos _).le)
  intro g hg
  have pt : ∀ x : Fin 3 → ℝ, ‖zint g x - Real.exp (-(nrm x ^ 2 / 2))‖
      ≤ g ^ 2 * D * Real.exp (-(c / 2 * nrm x ^ 2)) := by
    intro x
    rw [Real.norm_eq_abs]
    refine (zint_sub_le hg x).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hr : 0 ≤ nrm x ^ 2 := sq_nonneg _
    rw [show nrm x ^ 4 = (nrm x ^ 2) ^ 2 by ring]
    generalize nrm x ^ 2 = s at hr ⊢
    have k1 : s ≤ 4 / c * Real.exp (c * s / 4) := by
      have := Real.add_one_le_exp (c * s / 4)
      calc s = 4 / c * (c * s / 4) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have k3 : 1 ≤ Real.exp (c * s / 4) := Real.one_le_exp (by positivity)
    set e := Real.exp (c * s / 4) with he
    have k2 : s ^ 2 ≤ (4 / c * e) ^ 2 := by gcongr
    have k4 : Real.exp (-(c * s)) * e ^ 2 = Real.exp (-(c / 2 * s)) := by
      rw [he, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have k5 : 4 / c * e ≤ 4 / c * e ^ 2 := by
      gcongr; exact le_self_pow₀ k3 two_ne_zero
    rw [← k4]
    calc (3 * s ^ 2 + 8 * s) * Real.exp (-(c * s))
        ≤ (3 * (4 / c * e) ^ 2 + 8 * (4 / c * e ^ 2)) * Real.exp (-(c * s)) := by
          gcongr; exact k1.trans k5
      _ = _ := by rw [hD]; ring
  have hgi : Integrable fun x : Fin 3 → ℝ => Real.exp (-(nrm x ^ 2 / 2)) := by
    refine (gauss_integrable (b := 1 / 2) (by norm_num)).congr (.of_forall fun x => ?_)
    simp only; ring_nf
  have hbi := hi.const_mul (g ^ 2 * D)
  have hdi : Integrable fun x => zint g x - Real.exp (-(nrm x ^ 2 / 2)) := by
    refine hbi.mono' ?_ (.of_forall pt)
    exact ((zint_measurable g).sub
      (by have := continuous_nrm; exact (by fun_prop : Continuous _).measurable)).aestronglyMeasurable
  have hzi : Integrable (zint g) := by
    refine (hdi.add hgi).congr (.of_forall fun x => ?_); simp
  rw [← gauss_integral, Zg, ← integral_sub hzi hgi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbi (.of_forall pt)).trans (le_of_eq ?_)
  rw [integral_const_mul]; ring

theorem abs_log_le {x : ℝ} (h : |x - 1| ≤ 1 / 2) : |Real.log x| ≤ 2 * |x - 1| := by
  have h' := abs_le.1 h
  have hx : 0 < x := by linarith [h'.1]
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.one_sub_inv_le_log_of_pos hx
  have h3 : |1 - x⁻¹| ≤ 2 * |x - 1| := by
    rw [show 1 - x⁻¹ = (x - 1) / x by field_simp, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    nlinarith [abs_nonneg (x - 1), h'.1]
  rw [abs_le] at h3 ⊢
  constructor
  · linarith [h3.1]
  · linarith [le_abs_self (x - 1), abs_nonneg (x - 1)]

end P4
