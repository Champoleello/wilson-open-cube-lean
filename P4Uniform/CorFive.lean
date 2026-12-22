import P4Uniform.BandOut
import P4Uniform.LowMode

/-!
# Corollary 5: the first singlet band has rank six, and the projection `3/64`

`corollary_five` is the statement of the manuscript in `ε`-`δ` form of the limit `m → ∞`, `β/m¹⁰ → ∞`.
-/

open MeasureTheory ENNReal Finset Matrix Quaternion Filter Topology

namespace P4

/-! ### Energies for large `m` -/

/-- The one-quantum energy at stiffness `c s₁²`. -/
theorem energy_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => (m : ℝ) * (2 * Real.arsinh (√(c * s1sq m) / 2))) atTop (𝓝 (√c * Real.pi)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun m : ℕ => Real.pi / (2 * ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have tp : ∀ m, 0 < t m := fun m => by rw [ht]; positivity
  have t0 : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.pi / 2)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    rw [ht]; field_simp
  have mt : Tendsto (fun m : ℕ => (m : ℝ) * t m) atTop (𝓝 (Real.pi / 2)) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (Real.pi / 2)
    rw [mul_one] at this
    refine this.congr fun m => ?_
    rw [ht]; field_simp
  have d : HasDerivAt (fun x => 2 * Real.arsinh (√c * Real.sin x)) (2 * √c) 0 := by
    have h1 : HasDerivAt (fun x => √c * Real.sin x) (√c * Real.cos 0) 0 := (Real.hasDerivAt_sin 0).const_mul _
    have h2 := (h1.arsinh).const_mul 2
    have e : 2 * (√(1 + (√c * Real.sin 0) ^ 2))⁻¹ • (√c * Real.cos 0) = 2 * √c := by simp
    rw [← e]; exact h2
  have s := (hasDerivAt_iff_tendsto_slope.1 d).comp
    (tendsto_nhdsWithin_iff.2 ⟨t0, .of_forall fun m => (tp m).ne'⟩)
  have p := mt.mul s
  rw [show Real.pi / 2 * (2 * √c) = √c * Real.pi by ring] at p
  refine p.congr fun m => ?_
  have h0 : 0 ≤ Real.sin (t m) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (tp m).le ?_
    rw [ht]; dsimp only
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e : √(c * s1sq m) / 2 = √c * Real.sin (t m) := by
    rw [s1sq_eq, Real.sqrt_mul hc.le, Real.sqrt_sq (by rw [ht] at h0; dsimp only at h0; linarith), ht]; ring
  have := (tp m).ne'
  rw [e, Function.comp, slope_def_field, Real.sin_zero, mul_zero, Real.arsinh_zero, mul_zero, sub_zero, sub_zero]
  field_simp

theorem exp_gap {x y : ℝ} : (y - x) * Real.exp (-y) ≤ Real.exp (-x) - Real.exp (-y) := by
  have : Real.exp (-x) = Real.exp (y - x) * Real.exp (-y) := by rw [← Real.exp_add]; congr 1; ring
  rw [this]
  nlinarith [Real.add_one_le_exp (y - x), Real.exp_pos (-y)]

theorem exp_low {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have a := Real.add_one_le_exp x
  have b : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have c := Real.exp_pos (-x)
  nlinarith

theorem band_log {P Q w m c d s η₀ : ℝ} (mp : 0 < m) (h1 : |P - -(2 * w)| ≤ 16 * d) (h2 : |Q| ≤ 2 * (2 * d))
    (h3 : |2 * (m * w) - c| ≤ η₀ / 2) (hd : d * m = s / 4) (h5 : 5 * s ≤ η₀ / 2) :
    |-m * (P - Q) - c| ≤ η₀ := by
  have e : -m * (P - Q) - c = -(m * (P - -(2 * w))) + m * Q + (2 * (m * w) - c) := by ring
  have a : |m * (P - -(2 * w))| ≤ m * (16 * d) := by
    rw [abs_mul, abs_of_pos mp]; exact mul_le_mul_of_nonneg_left h1 mp.le
  have b : |m * Q| ≤ m * (2 * (2 * d)) := by
    rw [abs_mul, abs_of_pos mp]; exact mul_le_mul_of_nonneg_left h2 mp.le
  have a' := abs_le.1 a
  have b' := abs_le.1 b
  have c' := abs_le.1 h3
  have k : m * (16 * d) + m * (2 * (2 * d)) = 5 * s := by linear_combination 20 * hd
  rw [e, abs_le]
  constructor <;> linarith [a'.1, a'.2, b'.1, b'.2, c'.1, c'.2]

theorem band_mul {z x d γ r' : ℝ} (hz : 0 < z) (h1 : |x - 1| ≤ 2 * d) (h2 : d ≤ γ / 4) (h3 : r' + γ ≤ z)
    (h4 : z ≤ 1 - 2 * γ) (hγ : 0 ≤ γ) : r' + γ / 2 ≤ z * x ∧ z * x ≤ 1 - γ / 2 := by
  have a := abs_le.1 h1
  have b : |z * (x - 1)| ≤ 1 * (2 * d) := by
    rw [abs_mul, abs_of_pos hz]; exact mul_le_mul (by linarith) h1 (abs_nonneg _) one_pos.le
  have c := abs_le.1 b
  have e : z * x = z + z * (x - 1) := by ring
  rw [e]; constructor <;> linarith [c.1, c.2]

/-- A small parameter. -/
theorem exists_theta (R : ℝ) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ ζ ∧
    (3 + 28 * R) * θ ≤ 1 / 100 ∧ ovE R θ ≤ 1 / 100 ∧
    30 * (3 * √((45 + 28 * R) * θ) + 12 * ovE R θ) + 12 * ((3 + 28 * R) * θ) ≤ η := by
  have a : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ b : ℝ, 0 < b → ∀ᶠ θ in 𝓝[>] (0 : ℝ), f θ ≤ b := by
    intro f hf h0 b hb
    have : ∀ᶠ θ in 𝓝 (0 : ℝ), f θ < b := hf.continuousAt.eventually_lt continuousAt_const (by rwa [h0])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have u : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  have c := ((u.and
    (a (fun θ => θ) continuous_id rfl ζ hζ)).and
    ((a (fun θ => (3 + 28 * R) * θ) (by fun_prop) (by simp) (1 / 100) (by norm_num)).and
    ((a (ovE R) (by unfold ovE; fun_prop) (by simp [ovE]) (1 / 100) (by norm_num)).and
    (a (fun θ => 30 * (3 * √((45 + 28 * R) * θ) + 12 * ovE R θ) + 12 * ((3 + 28 * R) * θ))
      (by unfold ovE; fun_prop) (by simp [ovE]) η hη)))).exists
  obtain ⟨θ, ⟨h1, h2⟩, h3, h4, h5⟩ := c
  exact ⟨θ, h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 1000000 in
/-- **Corollary 5.** Let `0 < η₀ < π(√3 - √2)/2` and `η > 0`. There are `M, K` such that for `m ≥ M`,
for every `a` that is `√(2p_*)` times a unit direction of the lowest spatial eigenspace (`IsLow m a`; for
instance the explicit `lowMode m t` with `t ≠ 0`) and for `β ≥ K m¹⁰`, the following holds for the Wilson
transfer on gauge-invariant functions. It has a largest eigenvalue `l₀`, simple, with a normalized positive
eigenfunction `Ω`. There are six orthonormal eigenfunctions `Ψ j` with
`-m log(l_j/l₀) ∈ [2√2π - η₀, 2√2π + η₀]`, and every eigenfunction with a positive eigenvalue in this band is
a combination of them, so the band projection has rank six. The function `f = probe β^{-1/2} a`, which is
measurable, gauge invariant and has values in `(0, 1]`, satisfies `|∑_j ⟨Ψ_j, (f - ⟨f⟩) Ω⟩² - 3/64| ≤ η`.
The function depends on `m`, `β` and the direction only, not on `η₀` or `η`. -/
theorem corollary_five {η₀ η : ℝ} (h0 : 0 < η₀) (h1 : η₀ < Real.pi * (√3 - √2) / 2) (hη : 0 < η) :
    ∃ M K : ℝ, ∀ m : ℕ, M ≤ m → (∀ t : Fin 3 → ℝ, t ≠ 0 → IsLow m (lowMode m t)) ∧
    ∀ a : Chord m → ℝ, IsLow m a → ∀ β : ℝ, K * (m : ℝ) ^ 10 ≤ β →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν],
    ∃ (l₀ : ℝ) (Ω : (Edge m → SU2) → ℝ) (l : Fin 6 → ℝ) (Ψ : Fin 6 → (Edge m → SU2) → ℝ),
      0 < l₀ ∧ Eig m ν (√β)⁻¹ l₀ Ω ∧ (∀ U, 0 < Ω U) ∧ ∫ U, Ω U ^ 2 ∂Measure.pi (fun _ : Edge m => ν) = 1 ∧
      (∀ t φ, Eig m ν (√β)⁻¹ t φ → t ≤ l₀) ∧
      (∀ φ, Eig m ν (√β)⁻¹ l₀ φ → ∃ c : ℝ, ∀ᵐ U ∂Measure.pi (fun _ : Edge m => ν), φ U = c * Ω U) ∧
      (∀ j, Eig m ν (√β)⁻¹ (l j) (Ψ j) ∧ 0 < l j ∧ |-m * Real.log (l j / l₀) - 2 * √2 * Real.pi| ≤ η₀) ∧
      (∀ j k, ∫ U, Ψ j U * Ψ k U ∂Measure.pi (fun _ : Edge m => ν) = if j = k then 1 else 0) ∧
      (∀ t φ, Eig m ν (√β)⁻¹ t φ → 0 < t → |-m * Real.log (t / l₀) - 2 * √2 * Real.pi| ≤ η₀ →
        ∀ᵐ U ∂Measure.pi (fun _ : Edge m => ν),
          φ U = ∑ j, (∫ V, Ψ j V * φ V ∂Measure.pi (fun _ : Edge m => ν)) * Ψ j U) ∧
      Measurable (probe (√β)⁻¹ a) ∧ (∀ h U, probe (√β)⁻¹ a (act h U) = probe (√β)⁻¹ a U) ∧
      (∀ U, 0 < probe (√β)⁻¹ a U ∧ probe (√β)⁻¹ a U ≤ 1) ∧
      |∑ j, (∫ U, Ψ j U * ((probe (√β)⁻¹ a U
          - ∫ V, Ω V * (probe (√β)⁻¹ a V * Ω V) ∂Measure.pi (fun _ : Edge m => ν)) * Ω U)
            ∂Measure.pi (fun _ : Edge m => ν)) ^ 2 - 3 / 64| ≤ η := by
  have pi0 := Real.pi_pos
  have q2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have q3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 < √2 := by positivity
  have p3 : 0 < √3 := by positivity
  have l2 : 1 < √2 := by nlinarith
  have l3 : √3 < 2 := by nlinarith
  obtain ⟨h, hh⟩ : ∃ h, h = Real.pi * (√3 - √2) / 2 := ⟨_, rfl⟩
  rw [← hh] at h1
  have hp : 0 < h := h0.trans h1
  obtain ⟨c, hcd⟩ : ∃ c, c = 2 * √2 * Real.pi := ⟨_, rfl⟩
  have ch : 2 * h < c := by rw [hh, hcd]; nlinarith
  have cp : 0 < c := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c + 3 * h / 2 := ⟨_, rfl⟩
  have κp : 0 < κ := by linarith
  have k1 : κ < √2 * Real.pi + √3 * Real.pi := by rw [hκ, hcd, hh]; nlinarith
  have k2 : κ < 3 * (√2 * Real.pi) := by nlinarith
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * κ / h := ⟨_, rfl⟩
  obtain ⟨θ, θ0, θ1, θ2, θ3, θ4⟩ := exists_theta R hη (ζ := min (1 / 4) (η₀ / (10 * h))) (by positivity)
  have θ5 : 5 * (θ * h) ≤ η₀ / 2 := by
    have := θ1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have θ6 := θ1.trans (min_le_left _ _)
  obtain ⟨C, m₀, hC, main⟩ := kernel_main
  obtain ⟨M, K, hM1, hK1, eps⟩ := eps_small hC (show 0 < θ * h / 8 by positivity)
  -- energies
  have E0 := energy_tendsto (c := 2) (by norm_num)
  have E1 := energy_tendsto (c := 3) (by norm_num)
  have ev1 : ∀ᶠ m : ℕ in atTop, |2 * ((m : ℝ) * (2 * Real.arsinh (√(2 * s1sq m) / 2))) - c| ≤ min (h / 2) (η₀ / 2) := by
    have := (E0.const_mul 2).sub_const c
    rw [show 2 * (√2 * Real.pi) - c = 0 by rw [hcd]; ring] at this
    have := this.abs
    rw [abs_zero] at this
    exact (this.eventually_lt_const (show 0 < min (h / 2) (η₀ / 2) by positivity)).mono fun _ h => h.le
  have ev2 : ∀ᶠ m : ℕ in atTop, κ ≤ 3 * ((m : ℝ) * (2 * Real.arsinh (√(2 * s1sq m) / 2))) :=
    ((E0.const_mul 3).eventually_const_lt k2).mono fun _ h => h.le
  have ev3 : ∀ᶠ m : ℕ in atTop, κ ≤ (m : ℝ) * (2 * Real.arsinh (√(2 * s1sq m) / 2))
      + (m : ℝ) * (2 * Real.arsinh (√(3 * s1sq m) / 2)) :=
    ((E0.add E1).eventually_const_lt k1).mono fun _ h => h.le
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨max (max m₀ M) (max m₁ (2 * κ)), K, fun m hm => ?_⟩
  have a1 : m₀ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have a2 : M ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have a3 : m₁ ≤ m := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have a4 : 2 * κ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨b1, b2, b3⟩ := hm₁ m a3
  have m1 : (1 : ℝ) ≤ m := hM1.trans a2
  have mN : 1 ≤ m := by exact_mod_cast m1
  have mp : (0 : ℝ) < m := by linarith
  refine ⟨fun t ht => lowMode_isLow mN ht, fun a ha β hβ ν _ _ => ?_⟩
  obtain ⟨n, i, n3, n4, n5, n6, na⟩ := modes_of_low mN ha
  rw [← na]
  -- parameters
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * Real.arsinh (√(2 * s1sq m) / 2) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = 2 * Real.arsinh (√(3 * s1sq m) / 2) := ⟨_, rfl⟩
  rw [← hw] at b1 b2 b3
  rw [← hw'] at b3
  have r0 : rr (2 * s1sq m) = Real.exp (-w) := by rw [hw]; rfl
  have r1 : rr (3 * s1sq m) = Real.exp (-w') := by rw [hw']; rfl
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-(2 * w)) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = Real.exp (-(κ / m)) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = h / (4 * m) := ⟨_, rfl⟩
  have γp : 0 < γ := by rw [hγ]; positivity
  have b1' := abs_le.1 (b1.trans (min_le_left _ _))
  have b1'' := abs_le.1 (b1.trans (min_le_right _ _))
  -- scaled quantities
  have sc : ∀ x y : ℝ, x ≤ y * m → x / m ≤ y := fun x y hxy => by rwa [div_le_iff₀ mp]
  have sc' : ∀ x y : ℝ, x * m ≤ y → x ≤ y / m := fun x y hxy => by rwa [le_div_iff₀ mp]
  have w2 : 2 * w ≤ (c + h / 2) / m := sc' _ _ (by linarith)
  have w1 : c / 2 / m ≤ 2 * w := sc _ _ (by linarith)
  have κ1 : κ / m ≤ 1 / 2 := by rw [div_le_iff₀ mp]; linarith
  have r'2 : 1 / 2 ≤ r' := by
    rw [hr']; have := Real.add_one_le_exp (-(κ / m)); linarith
  have g0 : γ = h / 4 / m := by rw [hγ]; field_simp
  -- a gap above `r'`
  have low : ∀ x, x ≤ (κ - h / 2) / m → r' + γ ≤ Real.exp (-x) := fun x hx => by
    have e := exp_gap (x := x) (y := κ / m)
    rw [← hr'] at e
    have : h / 2 / m ≤ κ / m - x := by
      have : (κ - h / 2) / m = κ / m - h / 2 / m := by ring
      linarith
    have : h / 2 / m * (1 / 2) ≤ (κ / m - x) * r' := mul_le_mul this r'2 (by norm_num) (by
      have : 0 ≤ h / 2 / m := by positivity
      linarith)
    have g : γ = h / 2 / m * (1 / 2) := by rw [hγ]; field_simp; ring
    linarith
  have high : ∀ x, h / m ≤ x → Real.exp (-x) ≤ 1 - 2 * γ := fun x hx => by
    have hs : h / m ≤ 1 := by
      refine le_trans ?_ (κ1.trans (by norm_num))
      exact div_le_div_of_nonneg_right (by linarith) mp.le
    have e := exp_low (x := h / m) (by positivity) hs
    have e2 : Real.exp (-x) ≤ Real.exp (-(h / m)) := Real.exp_le_exp.2 (by linarith)
    have g : 2 * γ = h / m / 2 := by rw [hγ]; field_simp; ring
    linarith
  have hrlow : r' + γ ≤ r := by
    rw [hr]; refine low _ (w2.trans (div_le_div_of_nonneg_right (by linarith) mp.le))
  have hrhigh : r + 2 * γ ≤ 1 := by
    have := high (2 * w) (le_trans (div_le_div_of_nonneg_right (by linarith) mp.le) w1)
    rw [← hr] at this; linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hβ1 : (m : ℝ) ^ 10 ≤ β := le_trans (le_mul_of_one_le_left (by positivity) hK1) hβ
  have ε2 : 2 * (θ * γ / 2) ≤ θ * γ := by linarith
  have Q : Par n i r r' γ R θ (θ * γ / 2) := by
    refine ⟨n4, ⟨2 * s1sq m, 3 * s1sq m, n5, n3, n6,
      ?_, ?_, ?_⟩, γp, hrlow, by linarith, r'2, ?_, by positivity, ε2, θ0, θ2⟩
    · rw [r0, ← Real.exp_nat_mul, hr']
      refine Real.exp_le_exp.2 ?_
      have := sc κ (3 * w) (by linarith)
      push_cast; linarith
    · rw [r0, r1, ← Real.exp_add, hr']
      refine Real.exp_le_exp.2 ?_
      have := sc κ (w + w') (by linarith)
      linarith
    · rw [r0, ← Real.exp_nat_mul, hr]; congr 1; push_cast; ring
    · have e := Real.add_one_le_exp (-(κ / m))
      have : R * γ = κ / m := by rw [hR, hγ]; field_simp
      rw [this, hr']; linarith
  have hM : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal |(WK m (√β)⁻¹ p).toReal - GR m p|) ≤ ENNReal.ofReal (θ * γ / 2 * Lam m) := by
    refine (main m a1 β hβ1).trans ?_
    rw [← ofReal_Lam mN, ← ENNReal.ofReal_mul' (Lam_pos mN).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((eps m a2 β hβ).trans (le_of_eq ?_))
      (Lam_pos mN).le)
    rw [hγ]; field_simp; ring
  obtain ⟨l₀, Ω, l, Ψ, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ :=
    band_out ν (inv_pos.2 (Real.sqrt_pos.2 hβ0)) n mN Q θ3 hM
  have hL := Lam_pos mN
  have δp : 0 < θ * γ := by positivity
  have δ1 : θ * γ ≤ γ / 4 := by nlinarith
  have γ1 : γ ≤ 1 / 4 := by linarith
  have o6' := abs_le.1 o6
  have l0p : 0 < l₀ := by
    have : 0 < l₀ / Lam m := by linarith
    exact (div_pos_iff_of_pos_right hL).1 this
  have δm : θ * γ * m = θ * h / 4 := by rw [hγ]; field_simp
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = l₀ / Lam m := ⟨_, rfl⟩
  rw [← hx0] at o6 o6'
  have x0p : 0 < x0 := by rw [hx0]; positivity
  refine ⟨l₀, Ω, l, Ψ, l0p, o1, o2, o3, o4, o5, fun j => ?_, o8, fun t φ ht tp hb => ?_, measurable_probe _ _,
    probe_inv _ _, probe_mem _ _, o10.trans θ4⟩
  · obtain ⟨u1, u2⟩ := o7 j
    have r2 : 1 / 2 ≤ r := by linarith
    obtain ⟨v1, v2⟩ := log_close (by linarith) u2 (by linarith)
    obtain ⟨-, v3⟩ := log_close (R := 1) one_pos o6 (by linarith)
    rw [Real.log_one, sub_zero, div_one] at v3
    have e : l j / l₀ = l j / Lam m / x0 := by rw [hx0]; field_simp
    refine ⟨u1, (div_pos_iff_of_pos_right hL).1 v1, ?_⟩
    have v2' : |Real.log (l j / Lam m) - Real.log r| ≤ 16 * (θ * γ) := by
      refine v2.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left r2 δp.le
      calc 2 * (4 * (θ * γ)) = 16 * (θ * γ * (1 / 2)) := by ring
        _ ≤ 16 * (θ * γ * r) := by linarith only [this]
        _ = _ := by ring
    rw [hr, Real.log_exp] at v2'
    rw [e, Real.log_div v1.ne' x0p.ne', ← hcd]
    exact band_log mp v2' v3 (b1.trans (min_le_right _ _)) δm θ5
  · rw [← hcd] at hb
    have hb' := abs_le.1 hb
    obtain ⟨y, hy⟩ : ∃ y, y = -Real.log (t / l₀) := ⟨_, rfl⟩
    have ey : t / Lam m = Real.exp (-y) * x0 := by
      rw [hy, neg_neg, Real.exp_log (by positivity), hx0]; field_simp
    have hy1 : y ≤ (κ - h / 2) / m := sc' _ _ (by rw [hy]; linarith)
    have hy2 : h / m ≤ y := sc _ _ (by rw [hy]; linarith)
    have z1 := low y hy1
    have z2 := high y hy2
    have z3 := Real.exp_pos (-y)
    refine o9 t φ ht ?_ ?_
    · rw [ey]; exact (band_mul z3 o6 δ1 z1 z2 γp.le).1
    · rw [ey]; exact (band_mul z3 o6 δ1 z1 z2 γp.le).2

end P4
