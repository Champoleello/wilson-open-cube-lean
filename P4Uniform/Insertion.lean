import P4Uniform.OpNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Polynomial insertions in a Gaussian joint kernel

The kernel is `c · exp(-‖S p‖²/2)`, with `S` an injective linear map on the joint space `(z, z', t)`.
A linear exponent is removed by translating all the variables, which does not change the norm.
-/

open MeasureTheory ENNReal Finset

namespace P4

section algebra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {ι : Type*} [Fintype ι]

/-- The quadratic form `‖S p‖²`. -/
def qf (S : Ω →ₗ[ℝ] (ι → ℝ)) (p : Ω) : ℝ := ∑ i, S p i ^ 2

theorem qf_nonneg (S : Ω →ₗ[ℝ] (ι → ℝ)) (p : Ω) : 0 ≤ qf S p :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Riesz representation for the form of `S`. -/
theorem exists_dual [FiniteDimensional ℝ Ω] {S : Ω →ₗ[ℝ] (ι → ℝ)} (hS : Function.Injective S)
    (L : Ω →ₗ[ℝ] ℝ) : ∃ a, ∀ p, L p = ∑ i, S a i * S p i := by
  let B : Ω →ₗ[ℝ] Module.Dual ℝ Ω :=
    { toFun := fun a => ∑ i, S a i • (LinearMap.proj i ∘ₗ S)
      map_add' := fun a b => by simp [add_smul, sum_add_distrib]
      map_smul' := fun r a => by simp [mul_smul, smul_sum] }
  have hB : ∀ a p, B a p = ∑ i, S a i * S p i := fun a p => by
    simp [B, LinearMap.sum_apply]
  have hinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : ∑ i, S a i * S a i = 0 := by rw [← hB, ha]; rfl
    have h1 : ∀ i, S a i = 0 := fun i => by
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (S a i))).1 h0 i (mem_univ i)
      exact mul_self_eq_zero.1 this
    exact hS (by rw [map_zero]; ext i; exact h1 i)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := Ω)).symm).1 hinj
  obtain ⟨a, ha⟩ := hsurj L
  exact ⟨a, fun p => by rw [← ha, hB]⟩

end algebra

variable {X T : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup T] [Module ℝ T]
  [MeasurableSpace X] [MeasurableSpace T] {ι : Type*} [Fintype ι]

/-- The Gaussian joint kernel. -/
noncomputable def gker (S : X × X × T →ₗ[ℝ] (ι → ℝ)) (c : ℝ) (p : X × X × T) : ℝ≥0∞ :=
  ENNReal.ofReal (c * Real.exp (-(qf S p) / 2))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ T]
  [MeasurableAdd₂ X] [MeasurableAdd₂ T]
  {μ : Measure X} {ν : Measure T} [SFinite μ] [SFinite ν]
  [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
  {S : X × X × T →ₗ[ℝ] (ι → ℝ)} {c : ℝ}

/-- Exponential insertions. -/
theorem opN_exp_insertion (hS : Function.Injective S) (L : X × X × T →ₗ[ℝ] ℝ)
    {A : ℝ} (hL : ∀ p, L p ^ 2 ≤ A ^ 2 * qf S p) :
    opN μ ν (fun p => ENNReal.ofReal (Real.exp (L p)) * gker S c p)
      ≤ ENNReal.ofReal (Real.exp (A ^ 2 / 2)) * opN μ ν (gker S c) := by
  obtain ⟨a, ha⟩ := exists_dual hS L
  have hLa : L a = qf S a := by rw [ha, qf]; exact sum_congr rfl fun i _ => by ring
  have hqA : qf S a ≤ A ^ 2 := by
    have h := hL a
    rw [hLa] at h
    rcases (qf_nonneg S a).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  have hid : ∀ p, L p + -(qf S p) / 2 = qf S a / 2 + -(qf S (p + -a)) / 2 := by
    intro p
    have : qf S (p + -a) = qf S p - 2 * L p + qf S a := by
      rw [ha]; simp only [qf, map_add, map_neg, Pi.add_apply, Pi.neg_apply]
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have e : (fun p => ENNReal.ofReal (Real.exp (L p)) * gker S c p)
      = fun p => ENNReal.ofReal (Real.exp (qf S a / 2)) * gker S c (p + -a) := by
    ext p
    unfold gker
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_left_comm, ← Real.exp_add, hid, Real.exp_add]
    ring_nf
  rw [e]
  refine (opN_const_mul _ ENNReal.ofReal_ne_top _).trans ?_
  gcongr
  exact opN_translate (gker S c) (-a)

/-- **Polynomial insertions**, with absolute values on every linear factor. -/
theorem insertion (hS : Function.Injective S) (hG : Measurable (gker S c))
    {κ : Type*} (s : Finset κ) (L : κ → X × X × T →ₗ[ℝ] ℝ)
    (hLm : ∀ i, Measurable (L i)) {A : κ → ℝ} (hA : ∀ i, 0 < A i)
    (hL : ∀ i p, L i p ^ 2 ≤ A i ^ 2 * qf S p) :
    Bd μ ν (gker S c) (fun p => ∏ i ∈ s, |L i p|) ((4 * √(#s : ℝ)) ^ #s * ∏ i ∈ s, A i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using Bd.one (μ := μ) (ν := ν) (G := gker S c)
  set d := #s with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hs.card_pos
  set r := √(d : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hd0
  have hrr : r * r = d := Real.mul_self_sqrt hd0.le
  -- signed sums of the normalised factors
  let N : κ → X × X × T →ₗ[ℝ] ℝ := fun i => (r * A i)⁻¹ • L i
  let E : Finset κ → X × X × T →ₗ[ℝ] ℝ := fun t => ∑ i ∈ t, N i + ∑ i ∈ s \ t, -(N i)
  have hN : ∀ i p, |N i p| ≤ r⁻¹ * √(qf S p) := by
    intro i p
    have hAi := hA i
    have h1 : |L i p| ≤ A i * √(qf S p) := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (qf_nonneg S p)]; exact hL i p
    simp only [N, LinearMap.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_of_pos (by positivity)]
    calc (r * A i)⁻¹ * |L i p| ≤ (r * A i)⁻¹ * (A i * √(qf S p)) := by gcongr
      _ = _ := by field_simp
  have hE : ∀ t ∈ s.powerset, ∀ p, E t p ^ 2 ≤ r ^ 2 * qf S p := by
    intro t ht p
    have hts := mem_powerset.1 ht
    have h1 : |E t p| ≤ r * √(qf S p) := by
      calc |E t p| ≤ ∑ i ∈ t, |N i p| + ∑ i ∈ s \ t, |N i p| := by
            simp only [E, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.neg_apply]
            refine (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) ?_)
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            simp only [abs_neg]
        _ = ∑ i ∈ s, |N i p| := by rw [add_comm, sum_sdiff hts]
        _ ≤ ∑ _i ∈ s, r⁻¹ * √(qf S p) := sum_le_sum fun i _ => hN i p
        _ = r * √(qf S p) := by
            rw [sum_const, nsmul_eq_mul, ← hd, ← hrr]; field_simp
    calc E t p ^ 2 = |E t p| ^ 2 := (sq_abs _).symm
      _ ≤ (r * √(qf S p)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (qf_nonneg S p)]
  have hNm : ∀ i, Measurable (N i) := fun i => by
    show Measurable fun p => (r * A i)⁻¹ * L i p
    exact (hLm i).const_mul _
  have hEm : ∀ t, Measurable (E t) := fun t => by
    have : (E t : X × X × T → ℝ) = fun p => ∑ i ∈ t, N i p + ∑ i ∈ s \ t, -(N i p) := by
      ext p; simp [E, LinearMap.sum_apply]
    rw [this]
    exact (Finset.measurable_sum _ fun i _ => hNm i).add
      (Finset.measurable_sum _ fun i _ => (hNm i).neg)
  have hBdE : ∀ t ∈ s.powerset,
      Bd μ ν (gker S c) (fun p => Real.exp (E t p)) (Real.exp (r ^ 2 / 2)) := fun t ht =>
    ⟨fun p => (Real.exp_pos _).le, Real.continuous_exp.measurable.comp (hEm t), (Real.exp_pos _).le,
      opN_exp_insertion hS (E t) (hE t ht)⟩
  have hsumBd := (Bd.sum hG s.powerset hBdE).smul (c := ∏ i ∈ s, (r * A i))
    (prod_nonneg fun i _ => (mul_pos hr0 (hA i)).le)
  have hpt : ∀ p, ∏ i ∈ s, |L i p| ≤ (∏ i ∈ s, (r * A i)) * ∑ t ∈ s.powerset, Real.exp (E t p) := by
    intro p
    have h1 : ∑ t ∈ s.powerset, Real.exp (E t p)
        = ∏ i ∈ s, (Real.exp (N i p) + Real.exp (-(N i p))) := by
      rw [prod_add]
      refine sum_congr rfl fun t _ => ?_
      simp only [E, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.neg_apply]
      rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
    rw [h1, ← prod_mul_distrib]
    refine prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
    have hAi := hA i
    have h2 : |L i p| = (r * A i) * |N i p| := by
      simp only [N, LinearMap.smul_apply, smul_eq_mul, abs_mul]
      rw [abs_of_pos (by positivity : 0 < (r * A i)⁻¹)]; field_simp
    rw [h2]
    gcongr
    have h3 := Real.add_one_le_exp (N i p)
    have h4 := Real.add_one_le_exp (-(N i p))
    have h5 := Real.exp_pos (N i p)
    have h6 := Real.exp_pos (-(N i p))
    rcases abs_cases (N i p) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  refine (hsumBd.anti (fun p => prod_nonneg fun i _ => abs_nonneg _)
    (Finset.measurable_prod _ fun i _ => continuous_abs.measurable.comp (hLm i)) hpt).weaken ?_
  rw [sum_const, card_powerset, nsmul_eq_mul, prod_mul_distrib, prod_const, ← hd]
  have he : Real.exp (r ^ 2 / 2) ≤ 2 ^ d := by
    have h1 : Real.exp (1 / 2) ≤ 2 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc Real.exp (r ^ 2 / 2) = Real.exp (1 / 2) ^ d := by
          rw [← Real.exp_nat_mul, sq, hrr]; ring_nf
      _ ≤ 2 ^ d := by gcongr
  have hpA : 0 ≤ ∏ i ∈ s, A i := prod_nonneg fun i _ => (hA i).le
  push_cast
  calc r ^ d * (∏ i ∈ s, A i) * (2 ^ d * Real.exp (r ^ 2 / 2))
      ≤ r ^ d * (∏ i ∈ s, A i) * (2 ^ d * 2 ^ d) := by gcongr
    _ = (4 * r) ^ d * ∏ i ∈ s, A i := by
        rw [← mul_pow, mul_pow 4 r]; norm_num; ring

end P4
