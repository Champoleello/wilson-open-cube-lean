import P4Uniform.Second

/-!
# Formula (2) for the min-max levels

The logarithm of the ratio of the first two min-max levels of the Wilson transfer on gauge-invariant
functions, uniformly for `β/m¹⁰` large. That these levels are the two largest eigenvalues of the compact
operator is not proved here.
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4

/-- The gap of formula (2): `4 arsinh(√2 sin(π/(2(m+1))))`. -/
noncomputable def gapE (m : ℕ) : ℝ := 4 * Real.arsinh (√2 * Real.sin (Real.pi / (2 * (m + 1))))

theorem gapE_le (m : ℕ) : gapE m ≤ 6 := by
  have h1 : √2 * Real.sin (Real.pi / (2 * (m + 1))) ≤ 3 / 2 := by
    have a : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have b := Real.sin_le_one (Real.pi / (2 * (m + 1)))
    have c := Real.sqrt_nonneg 2
    nlinarith
  have h2 : Real.arsinh (√2 * Real.sin (Real.pi / (2 * (m + 1)))) ≤ 3 / 2 := by
    refine (Real.arsinh_le_arsinh.2 h1).trans ?_
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.2 (by norm_num)
  unfold gapE; linarith

/-- Logarithms of close ratios. -/
theorem log_close {w R δ : ℝ} (hR : 0 < R) (h : |w - R| ≤ δ) (hδ : δ ≤ R / 2) :
    0 < w ∧ |Real.log w - Real.log R| ≤ 2 * δ / R := by
  have h1 := abs_le.1 h
  have hw : R / 2 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h
  refine ⟨hw0, ?_⟩
  have a : Real.log w - Real.log R ≤ δ / R := by
    rw [← Real.log_div hw0.ne' hR.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hR.ne']
    exact div_le_div_of_nonneg_right h1.2 hR.le
  have b : Real.log R - Real.log w ≤ 2 * δ / R := by
    rw [← Real.log_div hR.ne' hw0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hw0.ne', div_le_div_iff₀ hw0 hR]
    nlinarith
  have c : δ / R ≤ 2 * δ / R := div_le_div_of_nonneg_right (by linarith) hR.le
  rw [abs_le]; constructor <;> linarith

/-- The error of `wilson_levels` is `o(1/m)` when `β/m¹⁰ → ∞`. -/
theorem eps_small {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) : ∃ M K : ℝ, 1 ≤ M ∧ 1 ≤ K ∧
    ∀ m : ℕ, M ≤ m → ∀ β : ℝ, K * (m : ℝ) ^ 10 ≤ β →
      C * m ^ 4 / √β + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)) ≤ δ / m := by
  obtain ⟨k, hk⟩ : ∃ k, k = max 1 (2 * C / δ) := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by rw [hk]; exact le_max_left _ _
  have k2 : 2 * C ≤ δ * k := by
    have : 2 * C / δ ≤ k := by rw [hk]; exact le_max_right _ _
    rw [div_le_iff₀ hδ] at this; linarith
  refine ⟨max 16 k, k ^ 2, (by norm_num : (1 : ℝ) ≤ 16).trans (le_max_left _ _), by nlinarith, ?_⟩
  intro m hm β hβ
  have m16 : (16 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have mk : k ≤ m := (le_max_right _ _).trans hm
  have m0 : (0 : ℝ) < m := by linarith
  have a : C * (m : ℝ) ^ 4 / √β ≤ δ / 2 / m := by
    have hs : k * (m : ℝ) ^ 5 ≤ √β := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (k * (m : ℝ) ^ 5) ^ 2 = k ^ 2 * (m : ℝ) ^ 10 := by ring
        _ ≤ β := hβ
    have hp : 0 < k * (m : ℝ) ^ 5 := by positivity
    rw [div_le_div_iff₀ (hp.trans_le hs) m0]
    calc C * (m : ℝ) ^ 4 * m = C * (m : ℝ) ^ 5 := by ring
      _ ≤ δ / 2 * (k * (m : ℝ) ^ 5) := by
          have : (0 : ℝ) < (m : ℝ) ^ 5 := by positivity
          nlinarith
      _ ≤ δ / 2 * √β := by gcongr
  have b : C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)) ≤ δ / 2 / m := by
    have l0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    have p : (16 : ℝ) ≤ (m : ℝ) ^ (7 / 4 : ℝ) := by
      refine m16.trans ?_
      conv_lhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have e : Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)) ≤ ((m : ℝ) ^ 2)⁻¹ := by
      have : ((m : ℝ) ^ 2)⁻¹ = Real.exp (-(2 * Real.log m)) := by
        rw [Real.exp_neg, show 2 * Real.log m = ((2 : ℕ) : ℝ) * Real.log m by norm_num, Real.exp_nat_mul,
          Real.exp_log m0]
      rw [this]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg (sub_nonneg.2 p) l0]
    calc _ ≤ C * ((m : ℝ) ^ 2)⁻¹ := by gcongr
      _ ≤ δ / 2 / m := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) m0]
          nlinarith [mul_le_mul_of_nonneg_left mk hδ.le]
  calc _ ≤ δ / 2 / m + δ / 2 / m := add_le_add a b
    _ = δ / m := by ring

/-- **Formula (2) for the min-max levels.** For every `η > 0` there are `M, K` such that for `m ≥ M` and
`β ≥ K m¹⁰` the first two min-max levels `λ₀, λ₁` of the Wilson transfer on gauge-invariant functions are
positive and `|-log(λ₁/λ₀) - 4 arsinh(√2 sin(π/(2(m+1))))| ≤ η/m`. -/
theorem formula_two {η : ℝ} (hη : 0 < η) : ∃ M K : ℝ, ∀ m : ℕ, M ≤ m → ∀ β : ℝ, K * (m : ℝ) ^ 10 ≤ β →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν],
    0 < (QW m ν (√β)⁻¹).sec ∧ 0 < (QW m ν (√β)⁻¹).top ∧
    |-Real.log ((QW m ν (√β)⁻¹).sec / (QW m ν (√β)⁻¹).top)
      - 4 * Real.arsinh (√2 * Real.sin (Real.pi / (2 * (m + 1))))| ≤ η / m := by
  obtain ⟨C, m₀, hC, main⟩ := wilson_levels
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = Real.exp (-6) := ⟨_, rfl⟩
  have hR0p : 0 < R0 := by rw [hR0]; exact Real.exp_pos _
  obtain ⟨M, K, hM, hK, eps⟩ := eps_small hC
    (show 0 < min (η * R0 / 8) (R0 / 8) by positivity)
  refine ⟨max m₀ M, K, fun m hm β hβ ν _ _ => ?_⟩
  have hmM : M ≤ m := (le_max_right _ _).trans hm
  have m1 : (1 : ℝ) ≤ m := hM.trans hmM
  have m0 : (0 : ℝ) < m := by linarith
  have hmN : 1 ≤ m := by exact_mod_cast m1
  have hβ1 : (m : ℝ) ^ 10 ≤ β := le_trans (le_mul_of_one_le_left (by positivity) hK) hβ
  obtain ⟨ε, hε⟩ : ∃ ε, ε = C * m ^ 4 / √β
      + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)) := ⟨_, rfl⟩
  have small := eps m hmM β hβ
  rw [← hε] at small
  have s1 : ε ≤ η * R0 / 8 / m := small.trans (div_le_div_of_nonneg_right (min_le_left _ _) m0.le)
  have s2 : ε ≤ R0 / 8 := small.trans ((div_le_self (by positivity) m1).trans (min_le_right _ _))
  obtain ⟨hL, -, -, -, h5⟩ := main m ((le_max_left _ _).trans hm) β hβ1 ν ε hε
  rw [gauss_second hmN, mul_div_cancel_left₀ _ hL.ne'] at h5
  have hR : R0 ≤ Real.exp (-gapE m) := by rw [hR0]; exact Real.exp_le_exp.2 (by linarith [gapE_le m])
  change |_ - Real.exp (-gapE m)| ≤ _ at h5
  obtain ⟨w0, hw⟩ := log_close (Real.exp_pos _) h5 (by linarith)
  have sn : 0 ≤ (QW m ν (√β)⁻¹).sec := sec_mem
  have tn : 0 < (QW m ν (√β)⁻¹).top := by
    rcases lt_trichotomy (QW m ν (√β)⁻¹).top 0 with h | h | h
    · exact absurd w0 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos sn h.le))
    · rw [h, _root_.div_zero] at w0; exact absurd w0 (lt_irrefl _)
    · exact h
  refine ⟨(div_pos_iff_of_pos_right tn).1 w0, tn, ?_⟩
  rw [Real.log_exp] at hw
  change |-Real.log _ - gapE m| ≤ _
  rw [show ∀ x : ℝ, -x - gapE m = -(x - -gapE m) by intro x; ring, abs_neg]
  refine hw.trans ?_
  calc 2 * (4 * ε) / Real.exp (-gapE m) ≤ 2 * (4 * (η * R0 / 8 / m)) / R0 := by gcongr
    _ = η / m := by field_simp; ring

end P4
