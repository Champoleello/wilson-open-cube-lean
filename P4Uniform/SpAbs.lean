import P4Uniform.KnRel

/-!
# The spectral estimate relative to the energy, in abstract form

`N` is the norm, `B₀` the reference form, `B = B₀ - R` its cut version, `K₁`, `K₂` the first and second order errors,
bounded by the energy `E = (1 + δ) N - B`. The first order error vanishes on the low vector `ψ`, so it enters squared.
-/

namespace P4

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem form_cross {E K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (sE : ∀ u v, E u v = E v u) (sK : ∀ u v, K u v = K v u) {c : ℝ}
    (h : ∀ u, |K u u| ≤ c * E u u) (u v : V) {t : ℝ} (ht : 0 < t) : 2 * |K u v| ≤ c * (t * E u u + E v v / t) := by
  have e : ∀ F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, F u v = F v u) → ∀ s : ℝ, F (t • u + s • v) (t • u + s • v) = t ^ 2 * F u u + 2 * t * s * F u v + s ^ 2 * F v v := fun F hF s => by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; rw [hF v u]; ring
  have a := abs_le.1 (h (t • u + (1 : ℝ) • v))
  have b := abs_le.1 (h (t • u + (-1 : ℝ) • v))
  rw [e K sK, e E sE] at a b
  have key : 2 * t * |K u v| ≤ c * (t ^ 2 * E u u + E v v) := by
    rcases abs_cases (K u v) with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [k] <;> nlinarith [a.1, a.2, b.1, b.2]
  have : c * (t * E u u + E v v / t) = c * (t ^ 2 * E u u + E v v) / t := by field_simp
  rw [this, le_div_iff₀ ht]; linarith

/-- **Relative estimate.** -/
theorem master {N B₀ R K₁ K₂ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (sN : ∀ u v, N u v = N v u) (sB : ∀ u v, B₀ u v = B₀ v u) (sR : ∀ u v, R u v = R v u)
    (s1 : ∀ u v, K₁ u v = K₁ v u) (s2 : ∀ u v, K₂ u v = K₂ v u) {δ c₁ c₂ : ℝ}
    (h0 : ∀ u, 0 ≤ (1 + δ) * N u u - (B₀ u u - R u u)) (h1 : ∀ u, |K₁ u u| ≤ c₁ * ((1 + δ) * N u u - (B₀ u u - R u u)))
    (h2 : ∀ u, |K₂ u u| ≤ c₂ * ((1 + δ) * N u u - (B₀ u u - R u u))) (c1 : 0 ≤ c₁) (c2 : 0 ≤ c₂)
    {ψ h : V} (oN : N ψ h = 0) (oB : B₀ ψ h = 0) (z1 : K₁ ψ ψ = 0) {r e₀ ε η : ℝ} (hr : B₀ h h ≤ r * N h h) (r1 : r ≤ 1 + δ) (nh : 0 ≤ N h h) (nψ : 0 ≤ N ψ ψ)
    (e0 : 0 ≤ e₀) (he : (1 + δ) * N ψ ψ - (B₀ ψ ψ - R ψ ψ) ≤ e₀ * N ψ ψ) (ε0 : 0 ≤ ε)
    (Rf : |R (ψ + h) (ψ + h)| ≤ ε * N (ψ + h) (ψ + h)) (Rc : |R (ψ + h) ψ| ≤ ε * N (ψ + h) (ψ + h)) (Rψ : |R ψ ψ| ≤ ε * N (ψ + h) (ψ + h))
    (η0 : 0 < η) (η1 : η ≤ 1) (hη : c₁ + 2 * c₂ ≤ η / 2) :
    (B₀ - R + K₁ + K₂) (ψ + h) (ψ + h) ≤ B₀ ψ ψ + (r + η * (1 + δ - r)) * N h h + ((2 * c₁ ^ 2 / η + 2 * c₂) * e₀ + 5 * ε) * N (ψ + h) (ψ + h) := by
  obtain ⟨E, hE⟩ : ∃ E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, E = (1 + δ) • N - (B₀ - R) := ⟨_, rfl⟩
  have eE : ∀ u v, E u v = (1 + δ) * N u v - (B₀ u v - R u v) := fun u v => by rw [hE]; simp
  have sE : ∀ u v, E u v = E v u := fun u v => by rw [eE, eE, sN, sB, sR]
  simp only [← eE] at h0 h1 h2 he
  obtain ⟨n, hn⟩ : ∃ n, n = N (ψ + h) (ψ + h) := ⟨_, rfl⟩
  have nn : n = N ψ ψ + N h h := by
    rw [hn]; simp only [map_add, LinearMap.add_apply]; rw [sN h ψ, oN]; ring
  have n0 : 0 ≤ n := by rw [nn]; positivity
  rw [← hn] at Rf Rc Rψ ⊢
  have ex : ∀ F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, F u v = F v u) → F (ψ + h) (ψ + h) = F ψ ψ + 2 * F ψ h + F h h := fun F hF => by
    simp only [map_add, LinearMap.add_apply]; rw [hF h ψ]; ring
  -- the error of the cut on `h`
  have Rh : R h h ≤ 4 * (ε * n) := by
    have e1 := ex R sR
    have e2 : R (ψ + h) ψ = R ψ ψ + R ψ h := by simp only [map_add, LinearMap.add_apply]; rw [sR h ψ]
    have := (abs_le.1 Rf).2; have := (abs_le.1 Rc).1; have := (abs_le.1 Rψ).2
    linarith
  -- the energy of `h`
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = η / 2 + (c₁ + 2 * c₂) := ⟨_, rfl⟩
  have κ1 : κ ≤ η := by linarith
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have low : B₀ h h + κ * E h h ≤ (r + η * (1 + δ - r)) * N h h + 4 * (ε * n) := by
    rw [eE]
    have a1 : (1 - κ) * B₀ h h ≤ (1 - κ) * (r * N h h) := mul_le_mul_of_nonneg_left hr (by linarith)
    have a2 : κ * R h h ≤ 1 * (4 * (ε * n)) := by
      rcases le_total 0 (R h h) with k | k
      · exact mul_le_mul (by linarith) Rh k zero_le_one
      · exact (mul_nonpos_of_nonneg_of_nonpos κ0 k).trans (by positivity)
    have a3 : κ * ((1 + δ - r) * N h h) ≤ η * ((1 + δ - r) * N h h) := mul_le_mul_of_nonneg_right κ1 (mul_nonneg (by linarith) nh)
    nlinarith
  -- cross term
  have cr : 2 * K₁ ψ h ≤ 2 * c₁ ^ 2 / η * E ψ ψ + η / 2 * E h h := by
    rcases c1.eq_or_lt with k | k
    · have q := form_cross sE s1 h1 ψ h one_pos
      rw [← k, zero_mul] at q
      have := le_abs_self (K₁ ψ h)
      have a := h0 h; have : 0 ≤ η / 2 * E h h := by positivity
      rw [← k]; simp; linarith
    · have q := form_cross sE s1 h1 ψ h (t := 2 * c₁ / η) (by positivity)
      have e : c₁ * (2 * c₁ / η * E ψ ψ + E h h / (2 * c₁ / η)) = 2 * c₁ ^ 2 / η * E ψ ψ + η / 2 * E h h := by field_simp
      rw [e] at q
      linarith [le_abs_self (K₁ ψ h)]
  have k2 : K₂ (ψ + h) (ψ + h) ≤ 2 * c₂ * (E ψ ψ + E h h) := by
    have a := (abs_le.1 (h2 (ψ + h))).2
    have b := h0 (ψ - h)
    have c : E (ψ + h) (ψ + h) + E (ψ - h) (ψ - h) = 2 * (E ψ ψ + E h h) := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]; ring
    nlinarith
  have k1 : K₁ (ψ + h) (ψ + h) ≤ 2 * c₁ ^ 2 / η * E ψ ψ + η / 2 * E h h + c₁ * E h h := by
    rw [ex K₁ s1, z1]; linarith [(abs_le.1 (h1 h)).2]
  have b0 : B₀ (ψ + h) (ψ + h) = B₀ ψ ψ + B₀ h h := by rw [ex B₀ sB, oB]; ring
  have eψ : (2 * c₁ ^ 2 / η + 2 * c₂) * E ψ ψ ≤ (2 * c₁ ^ 2 / η + 2 * c₂) * (e₀ * n) := by
    refine mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (by rw [nn]; linarith) e0
  have fin : (B₀ - R + K₁ + K₂) (ψ + h) (ψ + h) = B₀ (ψ + h) (ψ + h) - R (ψ + h) (ψ + h) + K₁ (ψ + h) (ψ + h) + K₂ (ψ + h) (ψ + h) := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
  rw [fin, b0]
  have := (abs_le.1 Rf).1
  rw [hκ] at low
  linarith

/-- Lower bound on the low vectors. -/
theorem master_low {N B₀ R K₁ K₂ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {δ c₂ : ℝ}
    (h2 : ∀ u, |K₂ u u| ≤ c₂ * ((1 + δ) * N u u - (B₀ u u - R u u))) (c2 : 0 ≤ c₂)
    {ψ : V} (z1 : K₁ ψ ψ = 0) {e₀ ε : ℝ} (he : (1 + δ) * N ψ ψ - (B₀ ψ ψ - R ψ ψ) ≤ e₀ * N ψ ψ) (Rψ : |R ψ ψ| ≤ ε * N ψ ψ) :
    B₀ ψ ψ - (c₂ * e₀ + ε) * N ψ ψ ≤ (B₀ - R + K₁ + K₂) ψ ψ := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  rw [z1]
  have a := (abs_le.1 (h2 ψ)).1
  have b := mul_le_mul_of_nonneg_left he c2
  have := (abs_le.1 Rψ).2
  nlinarith

end P4
