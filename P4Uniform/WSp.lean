import P4Uniform.WNum
import P4Uniform.WPk

/-!
# The Wilson form near its top, with explicit errors
-/

open Finset MeasureTheory ENNReal

namespace P4
variable {m : ℕ} {g : ℝ}

theorem cN_pos : 0 < cN KK := by unfold cN KK; norm_num
theorem cS_pos : 0 < cS KK (9 * 10000) := by
  have : 0 < cA KK (9 * 10000) := by unfold cA KK; positivity
  unfold cS; have : (0 : ℝ) < KK := by unfold KK; norm_num
  positivity

/-- Error constant. -/
noncomputable def Kc : ℝ := 42 * (2 * cN KK + 11) / cS KK (9 * 10000) ^ 2 + 2 * cN KK + 17

/-- The error. -/
noncomputable def errW (m : ℕ) (g η : ℝ) : ℝ := Kc * (g ^ 2 * m ^ 3 / η + Real.exp (-(m : ℝ) ^ 3))

/-- Conditions on the modes. -/
structure Md3 (n : NC m) (i : Fin 3 → Chord m) : Prop where
  e : ∀ k, n.μ (i k) = 2 * s1sq m
  mn : ∀ c, 2 * s1sq m ≤ n.μ c
  inj : Function.Injective i
  nx : ∀ c, c ∉ Set.range i → 3 * s1sq m ≤ n.μ c

/-- Conclusions. -/
structure WSp (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (n : NC m) (i : Fin 3 → Chord m) (g η ρ : ℝ)
    (P : WPk ν n g (10000 * m ^ 3) (Real.exp (-(m : ℝ) ^ 3))) : Prop where
  up : ∀ φ, Measurable φ → (∀ h U, φ (act h U) = φ U) → MemLp φ 2 (hp ν (Edge m)) →
    (QW m ν g).q φ ≤ L0 n g * ((∫ x, P.T ((SA g (10000 * m ^ 3)).indicator φ) x ∂muN n) ^ 2
      + rr (2 * s1sq m) ^ 2 * ∑ p, (∫ x, w3 n i p x * P.T ((SA g (10000 * m ^ 3)).indicator φ) x ∂muN n) ^ 2
      + (ρ + η * (Kc / m)) * (∫ U, φ U ^ 2 ∂hp ν (Edge m) - (∫ x, P.T ((SA g (10000 * m ^ 3)).indicator φ) x ∂muN n) ^ 2
        - ∑ p, (∫ x, w3 n i p x * P.T ((SA g (10000 * m ^ 3)).indicator φ) x ∂muN n) ^ 2)
      + errW m g η * ∫ U, φ U ^ 2 ∂hp ν (Edge m)) ∧
    0 ≤ ∫ U, φ U ^ 2 ∂hp ν (Edge m) - (∫ x, P.T ((SA g (10000 * m ^ 3)).indicator φ) x ∂muN n) ^ 2
        - ∑ p, (∫ x, w3 n i p x * P.T ((SA g (10000 * m ^ 3)).indicator φ) x ∂muN n) ^ 2
  low : ∀ (c : ℝ) (b : PP3 → ℝ) φ, Measurable φ → (∀ h U, φ (act h U) = φ U) → (∀ U, U ∉ SA g (10000 * m ^ 3) → φ U = 0) → MemLp φ 2 (hp ν (Edge m)) →
    (∀ x, Qx n x ≤ 10000 * m ^ 3 → P.T φ x = lw7 n i c b x) →
    L0 n g * (c ^ 2 + rr (2 * s1sq m) ^ 2 * ∑ p, b p ^ 2 - errW m g η * (c ^ 2 + ∑ p, b p ^ 2)) ≤ (QW m ν g).q φ ∧
    ∫ U, φ U ^ 2 ∂hp ν (Edge m) ≤ c ^ 2 + ∑ p, b p ^ 2

/-- Arithmetic of the errors. -/
theorem err_arith {s k η q M d r ρ ε : ℝ} (s0 : 0 < s) (k0 : 0 < k) (η0 : 0 < η) (η1 : η ≤ 1) (q0 : 0 < q) (hq : q ≤ η * s / 100) (M1 : 1 ≤ M)
    (hd : d - ρ ≤ (2 * k + 10) / M) (hr : ρ ≤ r) (hrd : r ≤ d) (ε0 : 0 ≤ ε) (hε : ε ≤ 1 / M) :
    1 ≤ s / q ∧ 3 / (s / q) + 2 * (12 / (s / q) ^ 2) ≤ η / 2 ∧
    (2 * (3 / (s / q)) ^ 2 / η + 2 * (12 / (s / q) ^ 2)) * (d - r + ε) ≤ 42 * (2 * k + 11) / s ^ 2 * (q ^ 2 / M / η) ∧
    12 / (s / q) ^ 2 * (d - r + ε) ≤ 42 * (2 * k + 11) / s ^ 2 * (q ^ 2 / M / η) := by
  obtain ⟨z, hz⟩ : ∃ z, z = q / s := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  have z1 : z ≤ η / 100 := by rw [hz, div_le_iff₀ s0]; linarith
  have e1 : 3 / (s / q) = 3 * z := by rw [hz]; field_simp
  have e2 : 12 / (s / q) ^ 2 = 12 * z ^ 2 := by rw [hz]; field_simp
  have e3 : 42 * (2 * k + 11) / s ^ 2 * (q ^ 2 / M / η) = 42 * z ^ 2 / η * ((2 * k + 11) / M) := by rw [hz]; field_simp
  have w : d - r + ε ≤ (2 * k + 11) / M := by
    have : (2 * k + 11) / M = (2 * k + 10) / M + 1 / M := by ring
    linarith
  have w0 : 0 ≤ d - r + ε := by linarith
  have t : z ^ 2 ≤ z ^ 2 / η := by rw [le_div_iff₀ η0]; nlinarith [sq_nonneg z]
  have t0 : 0 ≤ z ^ 2 / η := by positivity
  rw [e1, e2, e3]
  refine ⟨?_, by nlinarith, ?_, ?_⟩
  · rw [le_div_iff₀ q0]; nlinarith
  · refine mul_le_mul ?_ w w0 (by positivity)
    have : 2 * (3 * z) ^ 2 / η = 18 * (z ^ 2 / η) := by ring
    rw [this, mul_div_assoc]; linarith
  · refine mul_le_mul ?_ w w0 (by positivity)
    rw [mul_div_assoc]; linarith

theorem exp_cube (hm : 1 ≤ m) : Real.exp (-(m : ℝ) ^ 3) ≤ 1 / m := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by linarith) ?_
  have := Real.add_one_le_exp ((m : ℝ) ^ 3)
  have : (m : ℝ) ≤ m ^ 3 := le_self_pow₀ m1 (by norm_num)
  linarith

section parts
variable {R ε μ0 a1 a2 e1 e2 : ℝ} (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (n : NC m) (i : Fin 3 → Chord m)

theorem wsp_up (hg : 0 < g) (P : WPk ν n g R ε) (hμ : 0 < μ0) (h0 : ∀ k, n.μ (i k) = μ0) (hi : Function.Injective i)
    (E1 : ∀ f : XX m → ℝ, Measurable f → MemLp f 2 (muN n) → Inv f → (∀ x, ¬ Qx n x ≤ R → f x = 0) →
      WF7 n g R P.l f ≤ (∫ x, f x ∂muN n) ^ 2 + rr μ0 ^ 2 * ∑ p, (∫ x, w3 n i p x * f x ∂muN n) ^ 2
        + a1 * (∫ x, f x ^ 2 ∂muN n - (∫ x, f x ∂muN n) ^ 2 - ∑ p, (∫ x, w3 n i p x * f x ∂muN n) ^ 2) + e1 * ∫ x, f x ^ 2 ∂muN n)
    (h12 : a1 ≤ a2) (h20 : 0 ≤ a2) (he1 : 0 ≤ e1) (he2 : e1 + ε ≤ e2) :
    ∀ φ, Measurable φ → (∀ h U, φ (act h U) = φ U) → MemLp φ 2 (hp ν (Edge m)) →
    (QW m ν g).q φ ≤ L0 n g * ((∫ x, P.T ((SA g R).indicator φ) x ∂muN n) ^ 2
      + rr μ0 ^ 2 * ∑ p, (∫ x, w3 n i p x * P.T ((SA g R).indicator φ) x ∂muN n) ^ 2
      + a2 * (∫ U, φ U ^ 2 ∂hp ν (Edge m) - (∫ x, P.T ((SA g R).indicator φ) x ∂muN n) ^ 2
        - ∑ p, (∫ x, w3 n i p x * P.T ((SA g R).indicator φ) x ∂muN n) ^ 2)
      + e2 * ∫ U, φ U ^ 2 ∂hp ν (Edge m)) ∧
    0 ≤ ∫ U, φ U ^ 2 ∂hp ν (Edge m) - (∫ x, P.T ((SA g R).indicator φ) x ∂muN n) ^ 2
        - ∑ p, (∫ x, w3 n i p x * P.T ((SA g R).indicator φ) x ∂muN n) ^ 2 := by
  intro φ mφ iφ h2
  have L := L0_pos n hg (cb_pos ν hg)
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (SA g R).indicator φ := ⟨_, rfl⟩
  have mψ : Measurable ψ := by rw [hψ]; exact mφ.indicator P.mS
  have iψ : ∀ h U, ψ (act h U) = ψ U := fun h U => by
    rw [hψ]
    by_cases hU : U ∈ SA g R
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((SA_act h U).2 hU), iφ]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem fun h' => hU ((SA_act h U).1 h')]
  have h2ψ : MemLp ψ 2 (hp ν (Edge m)) := by rw [hψ]; exact h2.indicator P.mS
  have zψ : ∀ U, U ∉ SA g R → ψ U = 0 := fun U hU => by rw [hψ, Set.indicator_of_notMem hU]
  have F := (abs_le.1 (P.form φ mφ iφ h2)).2
  rw [← hψ] at F ⊢
  obtain ⟨J1, J2⟩ := P.iso ψ mψ iψ zψ h2ψ
  have W := E1 (P.T ψ) (P.Tm ψ mψ) J1 (P.Ti ψ iψ) (P.T0 ψ)
  rw [← J2] at W
  have le : ∫ U, ψ U ^ 2 ∂hp ν (Edge m) ≤ ∫ U, φ U ^ 2 ∂hp ν (Edge m) := integral_mono h2ψ.integrable_sq h2.integrable_sq fun U => by
    dsimp only; rw [hψ]
    by_cases hU : U ∈ SA g R
    · rw [Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem hU]; simp; positivity
  -- Bessel
  have bes : 0 ≤ ∫ U, ψ U ^ 2 ∂hp ν (Edge m) - (∫ x, P.T ψ x ∂muN n) ^ 2 - ∑ p, (∫ x, w3 n i p x * P.T ψ x ∂muN n) ^ 2 := by
    obtain ⟨c', hc'⟩ : ∃ c', c' = ∫ x, P.T ψ x ∂muN n := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b' : PP3 → ℝ, b' = fun p => ∫ x, w3 n i p x * P.T ψ x ∂muN n := ⟨_, rfl⟩
    have hb2 : ∀ p, ∫ x, w3 n i p x * P.T ψ x ∂muN n = b' p := fun p => by rw [hb']
    have pr := lw7_pair n i c' b' J1
    have sq := lw7_sq n i hμ h0 hi c' b'
    simp only [hb2] at pr ⊢
    rw [← hc'] at pr ⊢
    have M2 := memLp_lw7 n i c' b'
    have i1 : Integrable (fun x => P.T ψ x ^ 2) (muN n) := J1.integrable_sq
    have i2 : Integrable (fun x => 2 * (lw7 n i c' b' x * P.T ψ x)) (muN n) := (M2.integrable_mul J1).const_mul 2
    have i3 : Integrable (fun x => lw7 n i c' b' x * lw7 n i c' b' x) (muN n) := M2.integrable_mul M2
    have i12 : Integrable (fun x => P.T ψ x ^ 2 - 2 * (lw7 n i c' b' x * P.T ψ x)) (muN n) := i1.sub i2
    have p0 : 0 ≤ ∫ x, (P.T ψ x ^ 2 - 2 * (lw7 n i c' b' x * P.T ψ x) + lw7 n i c' b' x * lw7 n i c' b' x) ∂muN n :=
      integral_nonneg fun x => by
        have : P.T ψ x ^ 2 - 2 * (lw7 n i c' b' x * P.T ψ x) + lw7 n i c' b' x * lw7 n i c' b' x = (P.T ψ x - lw7 n i c' b' x) ^ 2 := by ring
        rw [Pi.zero_apply, this]; positivity
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, pr, sq, ← J2] at p0
    have : ∑ p, b' p * b' p = ∑ p, b' p ^ 2 := sum_congr rfl fun p _ => by ring
    rw [this] at p0; linarith
  refine ⟨?_, by linarith⟩
  refine le_trans (show _ ≤ L0 n g * WF7 n g R P.l (P.T ψ) + L0 n g * (ε * ∫ U, φ U ^ 2 ∂hp ν (Edge m)) by linarith) ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ L.le
  have S0 : 0 ≤ ∫ U, ψ U ^ 2 ∂hp ν (Edge m) := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ U, φ U ^ 2 ∂hp ν (Edge m) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = ∫ U, ψ U ^ 2 ∂hp ν (Edge m) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (∫ x, P.T ψ x ∂muN n) ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ p, (∫ x, w3 n i p x * P.T ψ x ∂muN n) ^ 2 := ⟨_, rfl⟩
  rw [← hN', ← hu, ← hv] at W bes
  rw [← hN', ← hN] at le; rw [← hN'] at S0
  rw [← hN, ← hu, ← hv]
  have s1 : a1 * (N' - u - v) ≤ a2 * (N - u - v) := mul_le_mul h12 (by linarith) bes h20
  have s2 : e1 * N' ≤ e1 * N := mul_le_mul_of_nonneg_left le he1
  have s3 : (e1 + ε) * N ≤ e2 * N := mul_le_mul_of_nonneg_right he2 (S0.trans le)
  linarith

theorem wsp_low (hg : 0 < g) (P : WPk ν n g R ε) (ε0 : 0 ≤ ε) (hμ : 0 < μ0) (h0 : ∀ k, n.μ (i k) = μ0) (hi : Function.Injective i)
    (E2 : ∀ (c : ℝ) (b : PP3 → ℝ), c ^ 2 + rr μ0 ^ 2 * ∑ p, b p ^ 2 - e1 * (c ^ 2 + ∑ p, b p ^ 2) ≤ WF7 n g R P.l (lw7 n i c b)) (he2 : e1 + ε ≤ e2) :
    ∀ (c : ℝ) (b : PP3 → ℝ) φ, Measurable φ → (∀ h U, φ (act h U) = φ U) → (∀ U, U ∉ SA g R → φ U = 0) → MemLp φ 2 (hp ν (Edge m)) →
    (∀ x, Qx n x ≤ R → P.T φ x = lw7 n i c b x) →
    L0 n g * (c ^ 2 + rr μ0 ^ 2 * ∑ p, b p ^ 2 - e2 * (c ^ 2 + ∑ p, b p ^ 2)) ≤ (QW m ν g).q φ ∧
    ∫ U, φ U ^ 2 ∂hp ν (Edge m) ≤ c ^ 2 + ∑ p, b p ^ 2 := by
  intro c b φ mφ iφ zφ h2 hT
  have L := L0_pos n hg (cb_pos ν hg)
  have ind : (SA g R).indicator φ = φ := Set.indicator_eq_self.2 fun U hU => by_contra fun h => hU (zφ U h)
  have F := (abs_le.1 (P.form φ mφ iφ h2)).1
  rw [ind] at F
  have eW : WF7 n g R P.l (P.T φ) = WF7 n g R P.l (lw7 n i c b) := by
    unfold WF7
    refine setIntegral_congr_fun (measurableSet_DD n) fun s hs => ?_
    beta_reduce
    rw [hT _ hs.1, hT _ hs.2.1]
  obtain ⟨J1, J2⟩ := P.iso φ mφ iφ zφ h2
  have nn : ∫ U, φ U ^ 2 ∂hp ν (Edge m) ≤ c ^ 2 + ∑ p, b p ^ 2 := by
    rw [J2, ← lw7_sq n i hμ h0 hi c b]
    have M2 := memLp_lw7 n i c b
    refine integral_mono J1.integrable_sq (M2.integrable_mul M2) fun x => ?_
    by_cases hx : Qx n x ≤ R
    · dsimp only [Pi.mul_apply]; rw [hT x hx]; linarith
    · dsimp only [Pi.mul_apply]; rw [P.T0 φ x hx]; nlinarith [mul_self_nonneg (lw7 n i c b x)]
  refine ⟨?_, nn⟩
  have W := E2 c b
  rw [← eW] at W
  have S0 : 0 ≤ c ^ 2 + ∑ p, b p ^ 2 := by positivity
  have s2 := mul_le_mul_of_nonneg_right he2 S0
  have s3 := mul_le_mul_of_nonneg_left nn ε0
  refine le_trans (mul_le_mul_of_nonneg_left (show _ ≤ WF7 n g R P.l (P.T φ) - ε * ∫ U, φ U ^ 2 ∂hp ν (Edge m) by linarith) L.le) ?_
  rw [mul_sub]; linarith

end parts

/-- **The Wilson form near its top.** -/
theorem wil : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ α : ℝ, 0 < α ∧ ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m → ∀ g : ℝ, 0 < g → g ^ 2 * (m : ℝ) ^ 4 ≤ α →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (n : NC m) (i : Fin 3 → Chord m), Md3 n i →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ + 2 / 5 / m ≤ rr (2 * s1sq m) ^ 2 ∧ 1 - 9 / m ≤ rr (2 * s1sq m) ^ 2 ∧ 1 / 2 ≤ rr (2 * s1sq m) ^ 2 ∧
      rr (2 * s1sq m) ^ 2 ≤ 1 - 1 / m ∧ (1 / 2 ≤ ρ ∧ 1 - 10 / m ≤ ρ ∧ ρ + 1 / 5 / m ≤ Real.exp (-(9.4 / m))) ∧ ∃ P : WPk ν n g (10000 * m ^ 3) (Real.exp (-(m : ℝ) ^ 3)), WSp ν n i g η ρ P := by
  intro η η0 η1
  obtain ⟨c, c0, c1, off⟩ := off_SA
  obtain ⟨K1, K10, ft⟩ := form_tail
  obtain ⟨M, M1, num⟩ := mod_num cN_pos.le
  have s0 := cS_pos
  have k0 := cN_pos
  obtain ⟨α, hα⟩ : ∃ α, α = min ((η * cS KK (9 * 10000) / 100) ^ 2) (min (1 / 20000000000000) (min (c / 10000) (1 / (K1 + 1)))) := ⟨_, rfl⟩
  refine ⟨α, by rw [hα]; positivity, M, M1, fun m hm g hg hs ν _ _ n i I => ?_⟩
  have a1 : α ≤ (η * cS KK (9 * 10000) / 100) ^ 2 := by rw [hα]; exact min_le_left _ _
  have a2 : α ≤ 1 / 20000000000000 := by rw [hα]; exact (min_le_right _ _).trans (min_le_left _ _)
  have a3 : α ≤ c / 10000 := by rw [hα]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a4 : α ≤ 1 / (K1 + 1) := by rw [hα]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have m1 : 1 ≤ m := M1.trans hm
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have mp : (0 : ℝ) < m := by linarith
  obtain ⟨ρ, ρ0, ρ1, r3, r01, gap, r9, rh, dρ, rt, -, ex⟩ := num m hm
  have g2 : g ^ 2 ≤ g ^ 2 * (m : ℝ) ^ 4 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ mr)
  have gq : (g * (m : ℝ) ^ 2) ^ 2 = g ^ 2 * (m : ℝ) ^ 4 := by ring
  have q0 : 0 < g * (m : ℝ) ^ 2 := by positivity
  have hq : g * (m : ℝ) ^ 2 ≤ η * cS KK (9 * 10000) / 100 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [gq]; exact hs.trans a1
  have hs9 : 10 ^ 9 * g ^ 2 * m * (10000 * (m : ℝ) ^ 3 + 10000 * m ^ 3) ≤ 1 := by
    have : 10 ^ 9 * g ^ 2 * m * (10000 * (m : ℝ) ^ 3 + 10000 * m ^ 3) = 20000000000000 * (g ^ 2 * (m : ℝ) ^ 4) := by ring
    rw [this]; linarith
  have hR : (m : ℝ) ≤ 10000 * m ^ 3 := by
    have : (m : ℝ) ≤ m ^ 3 := le_self_pow₀ mr (by norm_num)
    have : (0 : ℝ) ≤ m ^ 3 := by positivity
    linarith
  obtain ⟨P⟩ := wpk ν n m1 hg hR hs9 (fun U hU => off m g _ U hg (by positivity) (by
    have : (m : ℝ) * (g ^ 2 * (10000 * m ^ 3)) = 10000 * (g ^ 2 * (m : ℝ) ^ 4) := by ring
    rw [this]; linarith) hU) (ft m n g m1 hg (by
      have : K1 * g ^ 2 ≤ K1 * (1 / (K1 + 1)) := by gcongr; linarith
      refine this.trans ?_
      rw [mul_one_div, div_le_one (by positivity)]; linarith))
  have rd : rr (2 * s1sq m) ^ 2 ≤ Real.exp (cN KK / m) := by
    have : 1 ≤ Real.exp (cN KK / m) := Real.one_le_exp (by positivity)
    have : (0 : ℝ) ≤ 1 / m := by positivity
    linarith
  have ρr : ρ ≤ rr (2 * s1sq m) ^ 2 := by
    have : (0 : ℝ) ≤ 2 / 5 / m := by positivity
    linarith
  obtain ⟨b1, b2, b3, b4⟩ := err_arith (ε := Real.exp (-(m : ℝ) ^ 3)) s0 k0 η0 η1 q0 hq mr dρ ρr rd (Real.exp_pos _).le (exp_cube m1)
  have eL : LL m g 10000 = cS KK (9 * 10000) / (g * m ^ 2) := rfl
  rw [← eL] at b1 b2 b3 b4
  obtain ⟨E1, E2⟩ := W_est n m1 hg (by norm_num : (1 : ℝ) ≤ 10000) hs9 b1 P.ml P.bl (tails m1 n) (by have := s1sq_pos m1; positivity) I.e I.mn I.inj I.nx r3 r01 ρ1 η0 η1 b2
  have L := L0_pos n hg (cb_pos ν hg)
  obtain ⟨X, hX⟩ : ∃ X, X = 42 * (2 * cN KK + 11) / cS KK (9 * 10000) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = g ^ 2 * (m : ℝ) ^ 3 / η := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have ε0 : 0 ≤ Real.exp (-(m : ℝ) ^ 3) := (Real.exp_pos _).le
  have eY : (g * (m : ℝ) ^ 2) ^ 2 / m / η = Y := by rw [hY]; field_simp
  rw [eY, ← hX] at b3 b4
  have er : errW m g η = (X + 2 * cN KK + 17) * (Y + Real.exp (-(m : ℝ) ^ 3)) := by unfold errW Kc; rw [← hX, ← hY]
  have er1 : X * Y + 6 * Real.exp (-(m : ℝ) ^ 3) ≤ errW m g η := by
    rw [er]
    have : (X + 2 * cN KK + 17) * (Y + Real.exp (-(m : ℝ) ^ 3)) = X * Y + 17 * Real.exp (-(m : ℝ) ^ 3) + (X * Real.exp (-(m : ℝ) ^ 3) + 2 * cN KK * (Y + Real.exp (-(m : ℝ) ^ 3)) + 17 * Y) := by ring
    rw [this]
    have : 0 ≤ X * Real.exp (-(m : ℝ) ^ 3) + 2 * cN KK * (Y + Real.exp (-(m : ℝ) ^ 3)) + 17 * Y := by positivity
    linarith
  refine ⟨ρ, ρ0, ρ1, gap, r9, rh, rt, ex, P, ⟨?_, ?_⟩⟩
  · refine wsp_up ν n i hg P (by have := s1sq_pos m1; positivity) I.e I.inj E1 ?_ ?_ ?_ ?_
    · have : (2 * cN KK + 10) / m ≤ Kc / m := by
        gcongr; unfold Kc; rw [← hX]; linarith
      have := mul_le_mul_of_nonneg_left (dρ.trans this) η0.le
      linarith
    · have : 0 ≤ Kc := by unfold Kc; positivity
      positivity
    · have : 0 ≤ Real.exp (cN KK / m) - rr (2 * s1sq m) ^ 2 + Real.exp (-(m : ℝ) ^ 3) := by linarith
      positivity
    · linarith
  · exact wsp_low ν n i hg P ε0 (by have := s1sq_pos m1; positivity) I.e I.inj E2 (by linarith)

end P4
