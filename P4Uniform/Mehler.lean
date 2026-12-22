import P4Uniform.Spectral
import P4Uniform.Laplace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Products of one-dimensional Mehler kernels

`k1 r x y = (2π)^{-1/2} exp(-(y-x)²/2 - μ (x²+y²)/4)` with `μ = r⁻¹ + r - 2`, `0 < r < 1`, has the coherent
states `E1 r u` with `K E1(u) = √r E1(r u)`.
-/

open MeasureTheory ENNReal Finset

namespace P4

/-! ### One dimension -/

/-- Gaussian density of mean `μ` and variance `s`. -/
noncomputable def Gs (μ s x : ℝ) : ℝ := (√(2 * Real.pi * s))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * s))

theorem Gs_eq (μ : ℝ) {s : ℝ} (hs : 0 < s) : Gs μ s = ProbabilityTheory.gaussianPDFReal μ ⟨s, hs.le⟩ := by
  funext x; rfl

theorem Gs_nonneg (μ s x : ℝ) : 0 ≤ Gs μ s x := by unfold Gs; positivity

theorem Gs_moments (μ : ℝ) {s : ℝ} (hs : 0 < s) (a b c : ℝ) :
    Integrable (fun x => Gs μ s x * (a + b * x + c * x ^ 2)) ∧
      ∫ x, Gs μ s x * (a + b * x + c * x ^ 2) = a + b * μ + c * (s + μ ^ 2) := by
  obtain ⟨v, hv⟩ : ∃ v : NNReal, v = ⟨s, hs.le⟩ := ⟨_, rfl⟩
  have hvs : (v : ℝ) = s := by rw [hv]; rfl
  have hv0 : v ≠ 0 := fun h => hs.ne' (by rw [← hvs, h]; rfl)
  have m2 : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal μ v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have i1 : Integrable (fun x : ℝ => x) (ProbabilityTheory.gaussianReal μ v) := m2.integrable one_le_two
  have i2 : Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal μ v) := m2.integrable_sq
  have e2 : ∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.gaussianReal μ v = s + μ ^ 2 := by
    have := ProbabilityTheory.variance_eq_sub m2
    rw [ProbabilityTheory.variance_id_gaussianReal] at this
    have h1 : ∫ x, id x ∂ProbabilityTheory.gaussianReal μ v = μ :=
      ProbabilityTheory.integral_id_gaussianReal
    rw [h1, hvs] at this
    have h2 : ∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.gaussianReal μ v
      = ∫ x, (id ^ 2 : ℝ → ℝ) x ∂ProbabilityTheory.gaussianReal μ v := rfl
    rw [h2]; linarith
  have i3 : Integrable (fun x : ℝ => a + b * x + c * x ^ 2) (ProbabilityTheory.gaussianReal μ v) :=
    ((integrable_const a).add (i1.const_mul b)).add (i2.const_mul c)
  rw [Gs_eq μ hs, ← hv]
  constructor
  · rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv0,
      integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (.of_forall fun _ =>
        ProbabilityTheory.gaussianPDF_lt_top)] at i3
    simpa only [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul] using i3
  · have := ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := μ) hv0
      (f := fun x : ℝ => a + b * x + c * x ^ 2)
    simp only [smul_eq_mul] at this
    have s1 : ∫ x : ℝ, a + b * x + c * x ^ 2 ∂ProbabilityTheory.gaussianReal μ v
        = (∫ x : ℝ, a + b * x ∂ProbabilityTheory.gaussianReal μ v)
          + ∫ x : ℝ, c * x ^ 2 ∂ProbabilityTheory.gaussianReal μ v :=
      integral_add ((integrable_const a).add (i1.const_mul b)) (i2.const_mul c)
    rw [← this, s1, integral_add (integrable_const a) (i1.const_mul b), integral_const_mul, integral_const_mul, e2,
      ProbabilityTheory.integral_id_gaussianReal]
    simp

theorem Gs_int (μ : ℝ) {s : ℝ} (hs : 0 < s) : Integrable (Gs μ s) ∧ ∫ x, Gs μ s x = 1 := by
  have := Gs_moments μ hs 1 0 0
  simpa using this

/-- Inverse length `√(r⁻¹ - r)`. -/
noncomputable def qq (r : ℝ) : ℝ := √(r⁻¹ - r)

/-- Coherent states. -/
noncomputable def E1 (r u x : ℝ) : ℝ :=
  √(qq r / √(2 * Real.pi)) * Real.exp (qq r * u * x - qq r ^ 2 * x ^ 2 / 4 - u ^ 2 / 2)

/-- One-dimensional kernel. -/
noncomputable def k1 (r x y : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * Real.exp (-(y - x) ^ 2 / 2 - (r⁻¹ + r - 2) / 4 * (x ^ 2 + y ^ 2))

section one
variable {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
include h0 h1

theorem qq_sq : qq r ^ 2 = r⁻¹ - r :=
  Real.sq_sqrt (by have := (one_lt_inv₀ h0).2 h1; linarith)

theorem qq_pos : 0 < qq r := Real.sqrt_pos.2 (by have := (one_lt_inv₀ h0).2 h1; linarith)

theorem E1_mul (u v x : ℝ) :
    E1 r u x * E1 r v x = Real.exp (u * v) * Gs ((u + v) / qq r) (1 / qq r ^ 2) x := by
  have hq := qq_pos h0 h1
  have hp := Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)
  unfold E1 Gs
  have a : (√(2 * Real.pi * (1 / qq r ^ 2)))⁻¹ = qq r / √(2 * Real.pi) := by
    rw [mul_one_div, Real.sqrt_div (by positivity), Real.sqrt_sq hq.le, inv_div]
  have b : √(qq r / √(2 * Real.pi)) * √(qq r / √(2 * Real.pi)) = qq r / √(2 * Real.pi) :=
    Real.mul_self_sqrt (by positivity)
  rw [a, mul_mul_mul_comm, b, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp; ring

theorem k1_E1 (v x y : ℝ) :
    k1 r x y * E1 r v y = √r * E1 r (r * v) x * Gs (r * (x + qq r * v)) r y := by
  have hq := qq_sq h0 h1
  have hp := Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)
  have hrs : r * r⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  unfold k1 E1 Gs
  rw [Real.sqrt_mul (by positivity) r, mul_inv, mul_mul_mul_comm, ← Real.exp_add]
  have hr := Real.sqrt_pos.2 h0
  have e : -(y - r * (x + qq r * v)) ^ 2 / (2 * r) = -(y - r * (x + qq r * v)) ^ 2 * r⁻¹ / 2 := by
    field_simp
  have key : -(y - x) ^ 2 / 2 - (r⁻¹ + r - 2) / 4 * (x ^ 2 + y ^ 2)
      + (qq r * v * y - qq r ^ 2 * y ^ 2 / 4 - v ^ 2 / 2)
      = (qq r * (r * v) * x - qq r ^ 2 * x ^ 2 / 4 - (r * v) ^ 2 / 2)
        + -(y - r * (x + qq r * v)) ^ 2 / (2 * r) := by
    rw [e]
    linear_combination (-(y ^ 2) / 4 + x ^ 2 / 4 + r * v ^ 2 / 2) * hq
      + (-(y * (x + qq r * v)) + r * (x + qq r * v) ^ 2 / 2 + v ^ 2 / 2) * hrs
  rw [key, Real.exp_add]
  field_simp

omit h1 in
theorem k1_le (x y : ℝ) : k1 r x y ≤ Gs x 1 y := by
  unfold k1 Gs
  rw [mul_one, mul_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hrs : r * r⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have : 0 ≤ r⁻¹ + r - 2 := by nlinarith [sq_nonneg (r - 1), inv_pos.2 h0]
  nlinarith [mul_nonneg this (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem int_E1_mul (u v : ℝ) : Integrable (fun x => E1 r u x * E1 r v x)
    ∧ ∫ x, E1 r u x * E1 r v x = Real.exp (u * v) := by
  have hs : 0 < 1 / qq r ^ 2 := by have := qq_pos h0 h1; positivity
  obtain ⟨a, b⟩ := Gs_int ((u + v) / qq r) hs
  simp only [E1_mul h0 h1]
  exact ⟨a.const_mul _, by rw [integral_const_mul, b, mul_one]⟩

theorem int_k1_E1 (v x : ℝ) : ∫ y, k1 r x y * E1 r v y = √r * E1 r (r * v) x := by
  simp only [k1_E1 h0 h1]
  rw [integral_const_mul, (Gs_int _ h0).2, mul_one]

theorem int_l1 (v : ℝ) : ∫ x, (qq r * x * E1 r 0 x) * E1 r v x = v := by
  have hq := qq_pos h0 h1
  have hs : 0 < 1 / qq r ^ 2 := by positivity
  have e : ∀ x, (qq r * x * E1 r 0 x) * E1 r v x
      = Gs ((0 + v) / qq r) (1 / qq r ^ 2) x * (0 + qq r * x + 0 * x ^ 2) := by
    intro x
    rw [mul_assoc, E1_mul h0 h1, zero_mul, Real.exp_zero]; ring
  simp only [e]
  rw [(Gs_moments _ hs _ _ _).2]; field_simp; ring

theorem int_h1 : ∫ x, E1 r 0 x * ((qq r ^ 2 * x ^ 2 - 1) * E1 r 0 x) = 0 := by
  have hq := qq_pos h0 h1
  have hs : 0 < 1 / qq r ^ 2 := by positivity
  have e : ∀ x, E1 r 0 x * ((qq r ^ 2 * x ^ 2 - 1) * E1 r 0 x)
      = Gs ((0 + 0) / qq r) (1 / qq r ^ 2) x * (-1 + 0 * x + qq r ^ 2 * x ^ 2) := by
    intro x
    rw [mul_left_comm, E1_mul h0 h1, zero_mul, Real.exp_zero]; ring
  simp only [e]
  rw [(Gs_moments _ hs _ _ _).2]; field_simp; ring

theorem int_k1_h1 (x : ℝ) : ∫ y, k1 r x y * ((qq r ^ 2 * y ^ 2 - 1) * E1 r 0 y)
    = √r * r ^ 2 * ((qq r ^ 2 * x ^ 2 - 1) * E1 r 0 x) := by
  have e : ∀ y, k1 r x y * ((qq r ^ 2 * y ^ 2 - 1) * E1 r 0 y)
      = √r * E1 r 0 x * (Gs (r * x) r y * (-1 + 0 * y + qq r ^ 2 * y ^ 2)) := by
    intro y
    rw [mul_left_comm, k1_E1 h0 h1, mul_zero, mul_zero, add_zero]; ring
  simp only [e]
  rw [integral_const_mul, (Gs_moments _ h0 _ _ _).2]
  have hq := qq_sq h0 h1
  have hrs : r * r⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  linear_combination √r * E1 r 0 x * (r * hq + hrs)

end one

/-! ### Products -/

variable {J : Type*} [Fintype J]

/-- Product function. -/
def PJ (φ : J → ℝ → ℝ) (x : J → ℝ) : ℝ := ∏ j, φ j (x j)

/-- Product kernel. -/
noncomputable def kJ (r : J → ℝ) (x y : J → ℝ) : ℝ := ∏ j, k1 (r j) (x j) (y j)

/-- Product coherent state. -/
noncomputable def EJ (r u x : J → ℝ) : ℝ := PJ (fun j => E1 (r j) (u j)) x

theorem int_PJ_mul (φ ψ : J → ℝ → ℝ) : ∫ x, PJ φ x * PJ ψ x = ∏ j, ∫ t, φ j t * ψ j t := by
  simp only [PJ, ← prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod fun j t => φ j t * ψ j t

theorem int_kJ {r : J → ℝ} {φ ψ : J → ℝ → ℝ} {c : J → ℝ}
    (h : ∀ j x, ∫ y, k1 (r j) x y * φ j y = c j * ψ j x) (x : J → ℝ) :
    ∫ y, kJ r x y * PJ φ y = (∏ j, c j) * PJ ψ x := by
  simp only [PJ, kJ, ← prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod fun j t => k1 (r j) (x j) t * φ j t]
  exact prod_congr rfl fun j _ => h j _

section many
variable {r : J → ℝ} (h0 : ∀ j, 0 < r j) (h1 : ∀ j, r j < 1)

theorem EJ_pos (h0 : ∀ j, 0 < r j) (h1 : ∀ j, r j < 1) (u x : J → ℝ) : 0 < EJ r u x := by
  refine prod_pos fun j _ => ?_
  have := qq_pos (h0 j) (h1 j)
  have hp := Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)
  unfold E1
  exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)

theorem continuous_EJ (r u : J → ℝ) : Continuous (EJ r u) := by
  unfold EJ PJ E1; fun_prop

theorem EJ_exp (r u x : J → ℝ) :
    EJ r u x = Real.exp (∑ j, qq (r j) * u j * x j) * Real.exp (-(∑ j, u j ^ 2) / 2) * EJ r 0 x := by
  unfold EJ PJ E1
  rw [← Real.exp_add, neg_div, sum_div, ← sum_neg_distrib, ← sum_add_distrib, Real.exp_sum,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← Real.exp_add]
  simp only [Pi.zero_apply]; ring_nf

include h0 h1

theorem int_EJ (u v : J → ℝ) : Integrable (fun x => EJ r u x * EJ r v x)
    ∧ ∫ x, EJ r u x * EJ r v x = Real.exp (∑ j, u j * v j) := by
  constructor
  · simp only [EJ, PJ, ← prod_mul_distrib]
    exact Integrable.fintype_prod (f := fun j t => E1 (r j) (u j) t * E1 (r j) (v j) t)
      fun j => (int_E1_mul (h0 j) (h1 j) _ _).1
  · simp only [EJ]
    rw [int_PJ_mul, Real.exp_sum]
    exact prod_congr rfl fun j _ => (int_E1_mul (h0 j) (h1 j) _ _).2

theorem memLp_EJ (u : J → ℝ) : MemLp (EJ r u) 2 := by
  rw [memLp_two_iff_integrable_sq (continuous_EJ r u).aestronglyMeasurable]
  simpa only [sq] using (int_EJ h0 h1 u u).1

theorem kJ_EJ (v x : J → ℝ) : ∫ y, kJ r x y * EJ r v y = (∏ j, √(r j)) * EJ r (fun j => r j * v j) x := by
  unfold EJ
  exact int_kJ (fun j x => int_k1_E1 (h0 j) (h1 j) _ x) x

variable [DecidableEq J]

omit h0 h1 in
theorem PJ_single (φ : J → ℝ → ℝ) (j : J) (f : ℝ → ℝ) (x : J → ℝ) :
    PJ (fun i t => if i = j then f t * φ i t else φ i t) x = f (x j) * PJ φ x := by
  unfold PJ
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => φ i (x i)) (mem_univ j),
    ← mul_assoc]
  congr 1
  · exact if_pos rfl
  · exact prod_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)

/-- One-quantum functions. -/
theorem int_lJ (j : J) (v : J → ℝ) : ∫ x, (qq (r j) * x j * EJ r 0 x) * EJ r v x = v j := by
  have e := fun x => PJ_single (fun i => E1 (r i) 0) j (fun t => qq (r j) * t) x
  have e0 : ∀ x, EJ r 0 x = PJ (fun i => E1 (r i) 0) x := fun x => rfl
  simp only [e0, ← e]
  unfold EJ
  rw [int_PJ_mul, prod_eq_single j]
  · simp only [if_true]; exact int_l1 (h0 j) (h1 j) _
  · intro i _ hi
    simp only [if_neg hi]
    rw [(int_E1_mul (h0 i) (h1 i) _ _).2, zero_mul, Real.exp_zero]
  · simp

/-- Two-quanta functions. -/
noncomputable def hJ (r : J → ℝ) (j : J) (x : J → ℝ) : ℝ := (qq (r j) ^ 2 * x j ^ 2 - 1) * EJ r 0 x

omit h0 h1 in
theorem hJ_eq (j : J) (x : J → ℝ) : hJ r j x
    = PJ (fun i t => if i = j then (qq (r j) ^ 2 * t ^ 2 - 1) * E1 (r i) 0 t else E1 (r i) 0 t) x :=
  (PJ_single (fun i => E1 (r i) 0) j (fun t => qq (r j) ^ 2 * t ^ 2 - 1) x).symm

theorem int_hJ (j : J) : ∫ x, EJ r 0 x * hJ r j x = 0 := by
  simp only [hJ_eq]
  unfold EJ
  rw [int_PJ_mul]
  refine prod_eq_zero (mem_univ j) ?_
  simp only [if_true]; exact int_h1 (h0 j) (h1 j)

theorem kJ_hJ (j : J) (x : J → ℝ) :
    ∫ y, kJ r x y * hJ r j y = (∏ i, √(r i)) * r j ^ 2 * hJ r j x := by
  simp only [hJ_eq]
  rw [int_kJ (c := fun i => √(r i) * if i = j then r i ^ 2 else 1)
    (ψ := fun i t => if i = j then (qq (r j) ^ 2 * t ^ 2 - 1) * E1 (r i) 0 t else E1 (r i) 0 t),
    prod_mul_distrib, prod_ite_eq' univ j, if_pos (mem_univ j)]
  intro i t
  by_cases h : i = j
  · subst h; simp only [if_true]; exact int_k1_h1 (h0 i) (h1 i) t
  · simp only [if_neg h, mul_one]
    have := int_k1_E1 (h0 i) (h1 i) 0 t
    rwa [mul_zero] at this

/-- Domination of polynomials of degree two in one variable. -/
theorem memLp_poly (j : J) {f : (J → ℝ) → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C * (Real.exp (qq (r j) * x j) + Real.exp (-(qq (r j) * x j)))) :
    MemLp (fun x => f x * EJ r 0 x) 2 := by
  have m := ((memLp_EJ h0 h1 (Pi.single j 1)).add (memLp_EJ h0 h1 (Pi.single j (-1)))).const_mul
    (C * Real.exp (1 / 2))
  refine m.mono (hf.mul (continuous_EJ r 0)).aestronglyMeasurable (.of_forall fun x => ?_)
  have hs : ∀ t : ℝ, EJ r (Pi.single j t) x
      = Real.exp (qq (r j) * t * x j) * Real.exp (-t ^ 2 / 2) * EJ r 0 x := by
    intro t
    rw [EJ_exp]
    congr 3
    · rw [sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; ring) (by simp), Pi.single_eq_same]
    · rw [sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; ring) (by simp), Pi.single_eq_same,
        neg_div]
  have h := EJ_pos h0 h1 0 x
  have e : C * Real.exp (1 / 2) * (EJ r (Pi.single j 1) x + EJ r (Pi.single j (-1)) x)
      = C * (Real.exp (qq (r j) * x j) + Real.exp (-(qq (r j) * x j))) * EJ r 0 x := by
    rw [hs, hs]
    have a : Real.exp (1 / 2 : ℝ) * Real.exp (-1 ^ 2 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have b : Real.exp (1 / 2 : ℝ) * Real.exp (-(-1) ^ 2 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    rw [show qq (r j) * 1 * x j = qq (r j) * x j by ring, show qq (r j) * -1 * x j = -(qq (r j) * x j) by ring]
    linear_combination C * EJ r 0 x * Real.exp (qq (r j) * x j) * a
      + C * EJ r 0 x * Real.exp (-(qq (r j) * x j)) * b
  change ‖f x * EJ r 0 x‖ ≤ ‖C * Real.exp (1 / 2) * (EJ r (Pi.single j 1) x + EJ r (Pi.single j (-1)) x)‖
  rw [e, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (hC x).trans (le_abs_self _)

theorem memLp_lJ (j : J) : MemLp (fun x : J → ℝ => qq (r j) * x j * EJ r 0 x) 2 := by
  refine memLp_poly h0 h1 j (f := fun x => qq (r j) * x j) (by fun_prop) (C := 1) fun x => ?_
  have a := Real.add_one_le_exp (qq (r j) * x j)
  have b := Real.add_one_le_exp (-(qq (r j) * x j))
  have c := Real.exp_pos (qq (r j) * x j)
  have d := Real.exp_pos (-(qq (r j) * x j))
  rw [abs_le]; constructor <;> linarith

theorem memLp_hJ (j : J) : MemLp (hJ r j) 2 := by
  refine memLp_poly h0 h1 j (f := fun x => qq (r j) ^ 2 * x j ^ 2 - 1) (by fun_prop) (C := 2) fun x => ?_
  rw [← mul_pow]
  obtain ⟨t, ht⟩ : ∃ t, t = qq (r j) * x j := ⟨_, rfl⟩
  rw [← ht]
  have a := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
  rw [sq_abs] at a
  have b : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
    rcases abs_cases t with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (-t)]
    · linarith [Real.exp_pos t]
  have c : (0 : ℝ) ≤ t ^ 2 := sq_nonneg _
  have d := abs_nonneg t
  rw [abs_le]; constructor <;> linarith

end many

end P4
