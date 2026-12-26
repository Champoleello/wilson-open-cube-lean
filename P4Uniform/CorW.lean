import P4Uniform.BandW

/-!
# Corollary 3: the band of rank six and the limit `3/64` for `β / m⁴ → ∞`
-/

open MeasureTheory ENNReal Finset Filter Topology

namespace P4

/-- Conditions under which the transverse coordinate is unique. -/
def okB (m : ℕ) (β : ℝ) : Prop := 0 < β ∧ 10 ^ 9 * ((√β)⁻¹) ^ 2 * m * (10000 * (m : ℝ) ^ 3 + 10000 * m ^ 3) ≤ 1

/-- Normal modes of the cube of side `m`. -/
noncomputable def nM {m : ℕ} (h : 1 ≤ m) : NC m := (exists_md3 h).choose
/-- The three lowest modes. -/
noncomputable def iM {m : ℕ} (h : 1 ≤ m) : Fin 3 → Chord m := (exists_md3 h).choose_spec.choose
theorem mM {m : ℕ} (h : 1 ≤ m) : Md3 (nM h) (iM h) := (exists_md3 h).choose_spec.choose_spec

open Classical in
/-- **The function `f_m`**: `exp(-|Y|²/2)`, where `Y` is the normalized colour triplet of a lowest mode in the transverse
coordinate of `U`, on the configurations with such a coordinate of energy at most `10000 m³`, and `0` elsewhere. -/
noncomputable def fm (m : ℕ) (β : ℝ) : (Edge m → SU2) → ℝ :=
  if h : 1 ≤ m ∧ okB m β then obs (nM h.1) (√β)⁻¹ (10000 * m ^ 3) (Fm (nM h.1).μ (iM h.1 0)) else fun _ => 0

theorem fm_spec (m : ℕ) (β : ℝ) : Measurable (fm m β) ∧ (∀ h U, fm m β (act h U) = fm m β U) ∧ ∀ U, 0 ≤ fm m β U ∧ fm m β U ≤ 1 := by
  unfold fm
  split_ifs with h
  · obtain ⟨hm, β0, hs⟩ := h
    obtain ⟨ν, _, _⟩ := exists_haar
    have hg : 0 < (√β)⁻¹ := by positivity
    have mr : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have m3 : (m : ℝ) ≤ m ^ 3 := le_self_pow₀ mr (by norm_num)
    have R0 : 0 < 10000 * (m : ℝ) ^ 3 := by positivity
    have mS := (gauss_form (nM hm) ν hm hg (cb_pos ν hg) R0 le_rfl (by linarith) hs).1
    have mF : Measurable (Fm (nM hm).μ (iM hm 0)) := by unfold Fm; fun_prop
    obtain ⟨a, b, c, -⟩ := obs_spec (nM hm) hm hg R0.le (le_trans (by gcongr; linarith) hs) mS mF (Fm_inv _ _) fun x => by
      have := gauss_mem fun c => qq (rr ((nM hm).μ (iM hm 0))) * x (iM hm 0, c)
      exact ⟨this.1.le, this.2⟩
    exact ⟨a, b, c⟩
  · exact ⟨measurable_const, fun _ _ => rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩

/-- A small parameter. -/
theorem exists_theta2 {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ ζ ∧ 3 * √θ ≤ 1 / 100 ∧
    24 * (3 * √(2 * ((1 + 4 * 200) * θ)) + 6 * (3 * √θ)) + 12 * ((1 + 4 * 200) * θ) ≤ η := by
  have a : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ b : ℝ, 0 < b → ∀ᶠ θ in 𝓝[>] (0 : ℝ), f θ ≤ b := by
    intro f hf h0 b hb
    have : ∀ᶠ θ in 𝓝 (0 : ℝ), f θ < b := hf.continuousAt.eventually_lt continuousAt_const (by rwa [h0])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have u : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, h1, h2, h3, h4⟩ := (u.and ((a (fun θ => θ) continuous_id rfl ζ hζ).and ((a (fun θ => 3 * √θ) (by fun_prop) (by simp) (1 / 100) (by norm_num)).and
    (a (fun θ => 24 * (3 * √(2 * ((1 + 4 * 200) * θ)) + 6 * (3 * √θ)) + 12 * ((1 + 4 * 200) * θ)) (by fun_prop) (by simp) η hη)))).exists
  exact ⟨θ, h1, h2, h3, h4⟩

theorem exp_sm {m : ℕ} {A : ℝ} (hm : 1 ≤ m) (A0 : 0 < A) (hA : A ≤ m) : Real.exp (-(m : ℝ) ^ 3) ≤ 1 / A / m := by
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a := Real.add_one_le_exp ((m : ℝ) ^ 3)
  have b : A * m ≤ (m : ℝ) ^ 3 := by
    calc A * m ≤ m * m := by gcongr
      _ ≤ m * m * m := le_mul_of_one_le_right (by positivity) mr
      _ = _ := by ring
  rw [div_div, Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (by linarith)

/-- The logarithms of the band. -/
theorem band_log2 {m x y r w c δ θ η₀ L : ℝ} (mp : 0 < m) (hL : 0 < L) (x1 : |x / L - 1| ≤ δ) (y1 : |y / L - r| ≤ 801 * δ) (hr : r = Real.exp (-(2 * w))) (r2 : 1 / 2 ≤ r)
    (δe : δ = θ * (1 / 20 / m)) (θ0 : 0 < θ) (θ1 : 200 * (801 * θ) ≤ 1) (m1 : 1 ≤ m) (θ2 : 200 * θ ≤ η₀ / 2) (hc : |2 * (m * w) - c| ≤ η₀ / 2) :
    0 < y ∧ |-m * Real.log (y / x) - c| ≤ η₀ := by
  have δ0 : 0 < δ := by rw [δe]; positivity
  have δm : δ * m = θ / 20 := by rw [δe]; field_simp
  have δs : δ ≤ θ / 20 := by rw [← δm]; exact le_mul_of_one_le_right δ0.le m1
  obtain ⟨v1, v2⟩ := log_close (by linarith) y1 (by linarith)
  obtain ⟨u1, u2⟩ := log_close (R := 1) one_pos x1 (by linarith)
  rw [Real.log_one, sub_zero, div_one] at u2
  have v3 : |Real.log (y / L) - Real.log r| ≤ 3204 * δ := by
    refine v2.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left r2 δ0.le
    linarith
  rw [hr, Real.log_exp] at v3
  refine ⟨(div_pos_iff_of_pos_right hL).1 v1, ?_⟩
  have e : y / x = y / L / (x / L) := by field_simp
  rw [e, Real.log_div v1.ne' u1.ne']
  obtain ⟨P, hP⟩ : ∃ P, P = Real.log (y / L) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.log (x / L) := ⟨_, rfl⟩
  rw [← hP] at v3 ⊢; rw [← hQ] at u2 ⊢
  have a1 := abs_le.1 v3; have a2 := abs_le.1 u2; have a3 := abs_le.1 hc
  have b1 := mul_le_mul_of_nonneg_left a1.1 mp.le
  have b2 := mul_le_mul_of_nonneg_left a1.2 mp.le
  have b3 := mul_le_mul_of_nonneg_left a2.1 mp.le
  have b4 := mul_le_mul_of_nonneg_left a2.2 mp.le
  rw [abs_le]; constructor <;> nlinarith

/-- Numerical bounds on the window. -/
theorem win_num {η₀ : ℝ} (h1 : η₀ < Real.pi * (√3 - √2) / 2) : 2 * √2 * Real.pi + η₀ ≤ 9.4 ∧ 1 ≤ 2 * √2 * Real.pi - η₀ := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have a2 : (1.4142 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have b2 : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have a3 : (1.732 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have b3 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have pp := Real.pi_pos
  constructor
  · have e : 2 * √2 * Real.pi + Real.pi * (√3 - √2) / 2 = Real.pi * (3 / 2 * √2 + √3 / 2) := by ring
    have : Real.pi * (3 / 2 * √2 + √3 / 2) ≤ 3.1416 * 2.9875 := mul_le_mul p2.le (by linarith) (by positivity) (by norm_num)
    norm_num at this ⊢; linarith
  · have a : Real.pi * (√3 - √2) ≤ 4 * 0.5 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have b : 1 * 3 ≤ √2 * Real.pi := mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
    linarith

/-- The parameters of the band. -/
theorem par_num {m ρ r ζ θ K u r' γ : ℝ} (mp : 0 < m) (hu : u = 1 / m) (ζ0 : 0 < ζ) (K0 : 0 < K) (ζK : ζ * K ≤ 1 / 20)
    (θ0 : 0 < θ) (θ6 : θ ≤ 1 / 100000000) (gap : ρ + 2 / 5 * u ≤ r) (rt : r ≤ 1 - u) (x1 : 1 / 2 ≤ ρ) (x2 : 1 - 10 * u ≤ ρ)
    (hr' : r' = ρ + ζ * (K / m)) (hγ : γ = 1 / 20 * u) : Par2 r r' γ (θ * γ) 200 θ ∧ r' ≤ ρ + 1 / 20 * u := by
  have u0 : 0 < u := by rw [hu]; positivity
  have zK : ζ * (K / m) ≤ 1 / 20 * u := by
    have : ζ * (K / m) = ζ * K * u := by rw [hu]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right ζK u0.le
  have zK0 : 0 ≤ ζ * (K / m) := by positivity
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, rfl, θ0, by linarith⟩, by linarith⟩

/-- The eigenvalues in the window, in units of the leading one. -/
theorem win_mul {m t l₀ L c η₀ u ρ r' γ θ : ℝ} (mr : 1 ≤ m) (hu : u = 1 / m) (hγ : γ = 1 / 20 * u) (hL : 0 < L) (l0p : 0 < l₀) (tp : 0 < t)
    (θ0 : 0 < θ) (θ6 : θ ≤ 1 / 100000000) (o6 : |l₀ / L - 1| ≤ θ * γ) (c1 : c + η₀ ≤ 9.4) (c2 : 1 ≤ c - η₀)
    (hb : |-m * Real.log (t / l₀) - c| ≤ η₀) (rr : r' ≤ ρ + 1 / 20 * u) (x3 : ρ + 1 / 5 * u ≤ Real.exp (-(9.4 / m))) :
    r' + γ / 2 ≤ t / L ∧ t / L ≤ 1 - γ / 2 := by
  have mp : 0 < m := by linarith
  have u0 : 0 < u := by rw [hu]; positivity
  have u1 : u ≤ 1 := by rw [hu, div_le_one mp]; exact mr
  have γp : 0 < γ := by linarith
  have hb' := abs_le.1 hb
  obtain ⟨y, hy⟩ : ∃ y, y = -Real.log (t / l₀) := ⟨_, rfl⟩
  have hy' : -m * Real.log (t / l₀) = y * m := by rw [hy]; ring
  rw [hy'] at hb'
  have ey : t / L = Real.exp (-y) * (l₀ / L) := by
    rw [hy, neg_neg, Real.exp_log (by positivity)]; field_simp
  have hy1 : y ≤ 9.4 / m := by rw [le_div_iff₀ mp]; linarith
  have hy2 : u ≤ y := by rw [hu, div_le_iff₀ mp]; linarith
  have z1 : r' + γ ≤ Real.exp (-y) := by
    have : Real.exp (-(9.4 / m)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
    linarith
  have z2 : Real.exp (-y) ≤ 1 - 2 * γ := by
    have a := Real.add_one_le_exp u
    have : Real.exp (-y) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
    have b : Real.exp (-u) ≤ 1 - u / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      refine le_trans ?_ a
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have δ1 : θ * γ ≤ γ / 8 := by nlinarith
  have o6d : |l₀ / L - 1| ≤ γ / 8 := o6.trans δ1
  have bm := band_mul (Real.exp_pos (-y)) (d := γ / 16) (o6d.trans (by linarith)) (by linarith) z1 z2 γp.le
  rwa [← ey] at bm

/-- The size of the errors. -/
theorem err_num {m : ℕ} {g ζ θ A : ℝ} (mN : 1 ≤ m) (θ0 : 0 < θ) (ζ0 : 0 < ζ) (hA : A = 40 * Kc / θ) (m3 : A ≤ m) (ga : g ^ 2 * (m : ℝ) ^ 4 ≤ ζ / A) :
    errW m g ζ ≤ θ * (1 / 20 / m) := by
  have K0 := Kc_pos
  have A0 : 0 < A := by rw [hA]; positivity
  have mp : (0 : ℝ) < m := by exact_mod_cast mN
  have ex := exp_sm mN A0 m3
  have a : g ^ 2 * (m : ℝ) ^ 3 / ζ = g ^ 2 * (m : ℝ) ^ 4 / ζ / m := by field_simp
  have b : g ^ 2 * (m : ℝ) ^ 4 / ζ ≤ 1 / A := by
    rw [div_le_iff₀ ζ0]; exact ga.trans (le_of_eq (by ring))
  unfold errW
  rw [a]
  calc _ ≤ Kc * (1 / A / m + 1 / A / m) := by gcongr
    _ = _ := by rw [hA]; field_simp; norm_num

/-- **Corollary 3.** There are gauge-invariant functions `0 ≤ f_m ≤ 1` (`fm m β`) such that, for `0 < η₀ < π(√3 - √2)/2` and
`η > 0`, there are `M, K` such that for `m ≥ M` and `β ≥ K m⁴` the following holds for the Wilson transfer on gauge-invariant
functions. It has a largest eigenvalue `l₀`, simple, with a normalized positive eigenfunction `Ω`. There are six orthonormal
eigenfunctions `Ψ j` with `-m log(l_j/l₀) ∈ [2√2π - η₀, 2√2π + η₀]`, and every eigenfunction with a positive eigenvalue in this
band is a combination of them, so the band projection has rank six. Finally `|∑_j ⟨Ψ_j, (f_m - ⟨f_m⟩) Ω⟩² - 3/64| ≤ η`.
The function depends on `m` and `β` only, not on `η₀` or `η`. -/
theorem corollary_three : (∀ m β, Measurable (fm m β) ∧ (∀ h U, fm m β (act h U) = fm m β U) ∧ ∀ U, 0 ≤ fm m β U ∧ fm m β U ≤ 1) ∧
    ∀ {η₀ η : ℝ}, 0 < η₀ → η₀ < Real.pi * (√3 - √2) / 2 → 0 < η →
    ∃ M K : ℝ, ∀ m : ℕ, M ≤ m → ∀ β : ℝ, K * (m : ℝ) ^ 4 ≤ β →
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
      |∑ j, (∫ U, Ψ j U * ((fm m β U
          - ∫ V, Ω V * (fm m β V * Ω V) ∂Measure.pi (fun _ : Edge m => ν)) * Ω U)
            ∂Measure.pi (fun _ : Edge m => ν)) ^ 2 - 3 / 64| ≤ η := by
  refine ⟨fm_spec, fun {η₀ η} h0 h1 hη => ?_⟩
  obtain ⟨c1, c2⟩ := win_num h1
  obtain ⟨c, hcd⟩ : ∃ c, c = 2 * √2 * Real.pi := ⟨_, rfl⟩
  rw [← hcd] at c1 c2
  have K0 := Kc_pos
  obtain ⟨θ, θ0, θ1, θ3, θ4⟩ := exists_theta2 hη (ζ := min (1 / 100000000) (η₀ / 400)) (by positivity)
  have θ5 : 200 * θ ≤ η₀ / 2 := by have := θ1.trans (min_le_right _ _); linarith
  have θ6 : θ ≤ 1 / 100000000 := θ1.trans (min_le_left _ _)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min 1 (1 / 20 / Kc) := ⟨_, rfl⟩
  have ζ0 : 0 < ζ := by rw [hζ]; positivity
  have ζ1 : ζ ≤ 1 := by rw [hζ]; exact min_le_left _ _
  have ζK : ζ * Kc ≤ 1 / 20 := by
    have : ζ ≤ 1 / 20 / Kc := by rw [hζ]; exact min_le_right _ _
    rwa [le_div_iff₀ K0] at this
  obtain ⟨α, α0, M, M1, H⟩ := wil ζ ζ0 ζ1
  have ev1 : ∀ᶠ m : ℕ in atTop, |2 * ((m : ℝ) * (2 * Real.arsinh (√(2 * s1sq m) / 2))) - c| ≤ η₀ / 2 := by
    have := ((energy_tendsto (c := 2) (by norm_num)).const_mul 2).sub_const c
    rw [show 2 * (√2 * Real.pi) - c = 0 by rw [hcd]; ring] at this
    have := this.abs
    rw [abs_zero] at this
    exact (this.eventually_lt_const (show 0 < η₀ / 2 by positivity)).mono fun _ h => h.le
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 ev1
  obtain ⟨A, hA⟩ : ∃ A, A = 40 * Kc / θ := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨α', hα'⟩ : ∃ α', α' = min (min α (1 / 20000000000000)) (ζ / A) := ⟨_, rfl⟩
  have α0' : 0 < α' := by rw [hα']; positivity
  have s0 : 0 < √θ := Real.sqrt_pos.2 θ0
  refine ⟨max (max M m₁) (max A (1 / √θ)), α'⁻¹, fun m hm β hβ ν _ _ => ?_⟩
  have m1 : M ≤ m := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have m2 : m₁ ≤ m := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have m3 : A ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have m4 : 1 / √θ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have mN : 1 ≤ m := M1.trans m1
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast mN
  have mp : (0 : ℝ) < m := by linarith
  have β0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨g, hg'⟩ : ∃ g, g = (√β)⁻¹ := ⟨_, rfl⟩
  have hg : 0 < g := by rw [hg']; positivity
  have g2 : g ^ 2 = β⁻¹ := by rw [hg', inv_pow, Real.sq_sqrt β0.le]
  have ga : g ^ 2 * (m : ℝ) ^ 4 ≤ α' := by
    rw [g2, inv_mul_le_iff₀ β0]
    rwa [inv_mul_le_iff₀ α0', mul_comm] at hβ
  have ok : 1 ≤ m ∧ okB m β := by
    refine ⟨mN, β0, ?_⟩
    rw [← hg']
    have a : g ^ 2 * (m : ℝ) ^ 4 ≤ 1 / 20000000000000 := ga.trans (by rw [hα']; exact (min_le_left _ _).trans (min_le_right _ _))
    have b : 10 ^ 9 * g ^ 2 * m * (10000 * (m : ℝ) ^ 3 + 10000 * m ^ 3) = 20000000000000 * (g ^ 2 * (m : ℝ) ^ 4) := by ring
    rw [b]; linarith
  have ef : fm m β = obs (nM mN) g (10000 * m ^ 3) (Fm (nM mN).μ (iM mN 0)) := by unfold fm; rw [dif_pos ok, hg']
  rw [ef, ← hg']
  have I := mM mN
  obtain ⟨ρ, ρ0, ρ1, gap, -, rh, rt, ⟨x1, x2, x3⟩, P, W⟩ := H m m1 g hg (ga.trans (by rw [hα']; exact (min_le_left _ _).trans (min_le_left _ _))) ν (nM mN) (iM mN) I
  -- parameters
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / m := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have dv : ∀ a : ℝ, a / m = a * u := fun a => by rw [hu]; ring
  obtain ⟨r', hr'⟩ : ∃ r', r' = ρ + ζ * (Kc / m) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / 20 / m := ⟨_, rfl⟩
  have γu : γ = 1 / 20 * u := by rw [hγ, dv]
  rw [dv] at gap x2 x3
  rw [← hu] at rt
  obtain ⟨Q, rb⟩ := par_num mp hu ζ0 K0 ζK θ0 θ6 gap rt x1 x2 hr' γu
  have e1 : errW m g ζ ≤ θ * γ := by
    rw [hγ]; exact err_num mN θ0 ζ0 hA m3 (ga.trans (by rw [hα']; exact min_le_right _ _))
  have e2 : Real.exp (-(m : ℝ) ^ 3) ≤ √θ := (exp_cube mN).trans (by
    rw [div_le_iff₀ mp]; rw [div_le_iff₀ s0] at m4; linarith)
  obtain ⟨l₀, Ω, l, Ψ, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := band_w ν hg mN I W hr' Q e1 e2 θ3
  have hL := L0_pos (nM mN) hg (cb_pos ν hg)
  obtain ⟨L, eL⟩ : ∃ L, L = L0 (nM mN) g := ⟨_, rfl⟩
  rw [← eL] at hL o6 o7 o9
  have γp : 0 < γ := Q.hγ
  have dl : θ * γ ≤ 1 / 2 := by
    have : γ ≤ 1 := by have := Q.g2; have := Q.g1; have := Q.hr'; linarith
    nlinarith
  have o6' := abs_le.1 o6
  have x0p : 0 < l₀ / L := by linarith
  have l0p : 0 < l₀ := (div_pos_iff_of_pos_right hL).1 x0p
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * Real.arsinh (√(2 * s1sq m) / 2) := ⟨_, rfl⟩
  have hwc := hm₁ m m2
  rw [← hw] at hwc
  have er : rr (2 * s1sq m) ^ 2 = Real.exp (-(2 * w)) := by
    have : rr (2 * s1sq m) = Real.exp (-w) := by rw [hw]; rfl
    rw [this, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← hcd]
  refine ⟨l₀, Ω, l, Ψ, l0p, o1, o2, o3, o4, o5, fun j => ?_, o8, fun t φ ht tp hb => ?_, o10.trans θ4⟩
  · obtain ⟨u1, u2⟩ := o7 j
    norm_num at u2
    obtain ⟨z1, z2⟩ := band_log2 mp hL o6 u2 er rh (by rw [hγ]) θ0 (by linarith) mr θ5 hwc
    exact ⟨u1, z1, z2⟩
  · obtain ⟨z1, z2⟩ := win_mul mr hu γu hL l0p tp θ0 θ6 o6 c1 c2 hb rb x3
    exact o9 t φ ht z1 z2

end P4
