import P4Uniform.EntCut
import P4Uniform.EntGap

/-!
# The entropy inequality for the Gaussian kernel of P4

Section 7 of the article, in the modes that diagonalize the curl and the temporal Laplacian. `J` indexes the
transverse modes (with colour), of stiffness `μ j > 0`; `T` the temporal modes, of eigenvalue `κ t > 0`.
A point is `s = (a, b, t)`, with `a j = s (inl j)`, `b j = s (inr (inl j))`, `t i = s (inr (inr i))`.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
variable {J T : Type*} [Fintype J] [Fintype T]

/-- `N(s)² = ‖b - a‖² + ‖dt‖² + (‖curl a‖² + ‖curl b‖²) / 2`. -/
noncomputable def Nsq (μ : J → ℝ) (κ : T → ℝ) (s : J ⊕ (J ⊕ T) → ℝ) : ℝ :=
  ∑ j, (s (.inr (.inl j)) - s (.inl j)) ^ 2 + ∑ t, κ t * s (.inr (.inr t)) ^ 2
    + (∑ j, μ j * s (.inl j) ^ 2 + ∑ j, μ j * s (.inr (.inl j)) ^ 2) / 2

/-- The top function of the Gaussian kernel, not normalized. -/
noncomputable def OmP (μ : J → ℝ) (a : J → ℝ) : ℝ := Real.exp (-(∑ j, √(μ j + μ j ^ 2 / 4) * a j ^ 2) / 2)

/-- Stationary probability `Ω² da / ∫ Ω²`. -/
noncomputable def muP (μ : J → ℝ) : Measure (J → ℝ) :=
  (∫⁻ a, ENNReal.ofReal (OmP μ a ^ 2))⁻¹ • volume.withDensity fun a => ENNReal.ofReal (OmP μ a ^ 2)

/-- `Ω(a) exp(-N(s)²/2) Ω(b)`. -/
noncomputable def nuW (μ : J → ℝ) (κ : T → ℝ) (s : J ⊕ (J ⊕ T) → ℝ) : ℝ :=
  OmP μ (fun j => s (.inl j)) * Real.exp (-Nsq μ κ s / 2) * OmP μ (fun j => s (.inr (.inl j)))

/-- The joint probability `ν` of section 7. -/
noncomputable def nuP (μ : J → ℝ) (κ : T → ℝ) : Measure (J ⊕ (J ⊕ T) → ℝ) :=
  (∫⁻ s, ENNReal.ofReal (nuW μ κ s))⁻¹ • volume.withDensity fun s => ENNReal.ofReal (nuW μ κ s)

theorem map_gauss {ι : Type*} [Fintype ι] (Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (inj : Function.Injective Φ) {W : (ι → ℝ) → ℝ}
    (mW : Measurable W) (hW : ∀ v, W (Φ v) = Real.exp (-(∑ i, v i ^ 2) / 2)) :
    (gm ι).map Φ = (∫⁻ x, ENNReal.ofReal (W x))⁻¹ • volume.withDensity fun x => ENNReal.ofReal (W x) := by
  have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
  have d0 : LinearMap.det Φ ≠ 0 := by
    have := LinearMap.isUnit_det Φ ((Module.End.isUnit_iff _).2 ⟨inj, LinearMap.injective_iff_surjective.1 inj⟩)
    exact this.ne_zero
  have mW' : Measurable fun x => ENNReal.ofReal (W x) := mW.ennreal_ofReal
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∏ _i : ι, (√(2 * Real.pi))⁻¹ := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal C * ENNReal.ofReal |(LinearMap.det Φ)⁻¹| := ⟨_, rfl⟩
  have key : (gm ι).map Φ = c • volume.withDensity fun x => ENNReal.ofReal (W x) := by
    ext s hs
    have e : ∀ v, ENNReal.ofReal (gd v) = ENNReal.ofReal C * ENNReal.ofReal (W (Φ v)) := fun v => by
      rw [← ENNReal.ofReal_mul C0, hW, gd_eq, hC]
    rw [Measure.map_apply mΦ hs, gm_eq, withDensity_apply _ (mΦ hs), Measure.smul_apply, withDensity_apply _ hs]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_map hs mW' mΦ,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ d0, Measure.restrict_smul, lintegral_smul_measure, hc, smul_eq_mul, smul_eq_mul, mul_assoc]
  have one : c * ∫⁻ x, ENNReal.ofReal (W x) = 1 := by
    have : (gm ι).map Φ Set.univ = 1 := by rw [Measure.map_apply mΦ .univ]; simp
    rw [key, Measure.smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul] at this
    exact this
  rw [key, ENNReal.eq_inv_of_mul_eq_one_left one]

/-- Whitening: `ν` and `μ` are images of standard Gaussians, and `N²` is the quadratic form of the abstract data. -/
theorem whiten {μ : J → ℝ} {κ : T → ℝ} (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) :
    ∃ (E : EntData (J ⊕ (J ⊕ T)) J) (Φ : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J ⊕ (J ⊕ T) → ℝ)) (Ψ : (J → ℝ) →ₗ[ℝ] (J → ℝ)),
      Function.Injective Φ ∧ (gm _).map Φ = nuP μ κ ∧ (gm J).map Ψ = muP μ ∧ (∀ v, Nsq μ κ (Φ v) = E.qb v v) ∧
      (∀ v, (fun j => Φ v (.inl j)) = Ψ (E.L1 v)) ∧ (∀ v, (fun j => Φ v (.inr (.inl j))) = Ψ (E.L2 v)) ∧
      ∀ v, nuW μ κ (Φ v) = Real.exp (-(∑ i, v i ^ 2) / 2) := by
  -- parameters
  obtain ⟨p, hp⟩ : ∃ p : J → ℝ, p = fun j => √(μ j + μ j ^ 2 / 4) := ⟨_, rfl⟩
  have p0 : ∀ j, 0 < p j := fun j => by rw [hp]; have := hμ j; exact Real.sqrt_pos.2 (by positivity)
  have p2 : ∀ j, p j ^ 2 = μ j + μ j ^ 2 / 4 := fun j => by rw [hp]; have := hμ j; exact Real.sq_sqrt (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : J → ℝ, r = fun j => 1 + μ j / 2 - p j := ⟨_, rfl⟩
  have rp : ∀ j, r j * (1 + μ j / 2 + p j) = 1 := fun j => by rw [hr]; linear_combination -p2 j
  have r0 : ∀ j, 0 < r j := fun j => by
    have := hμ j; have := p0 j
    exact (pos_iff_pos_of_mul_pos (by rw [rp]; exact one_pos)).2 (by positivity : 0 < 1 + μ j / 2 + p j)
  have r1 : ∀ j, r j < 1 := fun j => by
    have a := hμ j; have b := p0 j; have := rp j; nlinarith [r0 j, mul_pos (r0 j) a, mul_pos (r0 j) b]
  obtain ⟨q, hq⟩ : ∃ q : J → ℝ, q = fun j => √(2 * p j * r j) := ⟨_, rfl⟩
  have q0 : ∀ j, 0 < q j := fun j => by rw [hq]; have := p0 j; have := r0 j; exact Real.sqrt_pos.2 (by positivity)
  have q2 : ∀ j, q j ^ 2 = 2 * p j * r j := fun j => by rw [hq]; have := p0 j; have := r0 j; exact Real.sq_sqrt (by positivity)
  have rq : ∀ j, r j ^ 2 + q j ^ 2 = 1 := fun j => by
    rw [q2]; have := rp j; rw [hr] at this ⊢; linear_combination this
  obtain ⟨σ, hσ⟩ : ∃ σ : J → ℝ, σ = fun j => √(1 / (2 * p j)) := ⟨_, rfl⟩
  have σ0 : ∀ j, 0 < σ j := fun j => by rw [hσ]; have := p0 j; exact Real.sqrt_pos.2 (by positivity)
  have σ2 : ∀ j, 2 * p j * σ j ^ 2 = 1 := fun j => by
    have := p0 j
    have e : σ j ^ 2 = 1 / (2 * p j) := by rw [hσ]; exact Real.sq_sqrt (by positivity)
    rw [e]; field_simp
  obtain ⟨τ, hτ⟩ : ∃ τ : T → ℝ, τ = fun t => √(1 / κ t) := ⟨_, rfl⟩
  have τ0 : ∀ t, 0 < τ t := fun t => by rw [hτ]; have := hκ t; exact Real.sqrt_pos.2 (by positivity)
  have τ2 : ∀ t, κ t * τ t ^ 2 = 1 := fun t => by
    have := hκ t
    have e : τ t ^ 2 = 1 / κ t := by rw [hτ]; exact Real.sq_sqrt (by positivity)
    rw [e]; field_simp
  -- the abstract data
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ j, r j ≤ ρ := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · exact ⟨0, le_rfl, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j0, hj⟩ := Finite.exists_max r
      exact ⟨r j0, (r0 j0).le, r1 j0, hj⟩
  obtain ⟨c, C, c0, c2, C0, mom⟩ := mom_model (T := T) rq fun j => (q0 j).ne'
  obtain ⟨E, E1, E2⟩ : ∃ E : EntData (J ⊕ (J ⊕ T)) J, E.L1 = l1 ∧ E.L2 = l2 r q :=
    ⟨{ L1 := l1, L2 := l2 r q, m1 := mp_l1, m2 := mp_l2 rq, ρ := ρ, ρ1 := ρ1
       gap := gap_model rq ρ0 ρ1.le (fun j => (r0 j).le) hρ
       pos := pos_model rq fun j => (q0 j).ne'
       c := c, c0 := c0, c2 := c2, C := C, C0 := C0, mom := mom }, rfl, rfl⟩
  -- change of coordinates
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J ⊕ (J ⊕ T) → ℝ), ∀ v, Φ v
      = Sum.elim (fun j => σ j * v (.inl j)) (Sum.elim (fun j => σ j * (r j * v (.inl j) + q j * v (.inr (.inl j)))) fun t => τ t * v (.inr (.inr t))) :=
    ⟨{ toFun := fun v => Sum.elim (fun j => σ j * v (.inl j)) (Sum.elim (fun j => σ j * (r j * v (.inl j) + q j * v (.inr (.inl j)))) fun t => τ t * v (.inr (.inr t)))
       map_add' := fun u v => by ext (j | j | t) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr] <;> ring
       map_smul' := fun c v => by
        ext (j | j | t) <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr] <;> ring }, fun _ => rfl⟩
  have Φa : ∀ v j, Φ v (.inl j) = σ j * v (.inl j) := fun v j => by rw [hΦ]; rfl
  have Φb : ∀ v j, Φ v (.inr (.inl j)) = σ j * (r j * v (.inl j) + q j * v (.inr (.inl j))) := fun v j => by rw [hΦ]; rfl
  have Φt : ∀ v t, Φ v (.inr (.inr t)) = τ t * v (.inr (.inr t)) := fun v j => by rw [hΦ]; rfl
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have a : ∀ j, v (.inl j) = 0 := fun j => by
      have := congrFun hv (.inl j); rw [Φa] at this
      exact (mul_eq_zero.1 this).resolve_left (σ0 j).ne'
    ext (j | j | t)
    · exact a j
    · have := congrFun hv (.inr (.inl j)); rw [Φb, a, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (σ0 j).ne')).resolve_left (q0 j).ne'
    · have := congrFun hv (.inr (.inr t)); rw [Φt] at this
      exact (mul_eq_zero.1 this).resolve_left (τ0 t).ne'
  -- the two quadratic forms agree
  have mode : ∀ j (x z : ℝ), (σ j * (r j * x + q j * z) - σ j * x) ^ 2 + μ j * (σ j * x) ^ 2 / 2 + μ j * (σ j * (r j * x + q j * z)) ^ 2 / 2
      = x ^ 2 / 2 + z ^ 2 - (r j * x + q j * z) ^ 2 / 2 := fun j x z => by
    obtain ⟨y, hy⟩ : ∃ y, y = r j * x + q j * z := ⟨_, rfl⟩
    have hz : r j * (2 * p j * z ^ 2) = (y - r j * x) ^ 2 := by rw [hy]; linear_combination -z ^ 2 * q2 j
    have hm : μ j / 2 = r j + p j - 1 := by rw [hr]; ring
    have hrr : r j * (r j + 2 * p j) = 1 := by have := rp j; rw [hr] at this ⊢; linear_combination this
    rw [← hy]
    have rn := (r0 j).ne'; have pn := (p0 j).ne'
    have : r j * (2 * p j) * ((σ j * y - σ j * x) ^ 2 + μ j * (σ j * x) ^ 2 / 2 + μ j * (σ j * y) ^ 2 / 2
      - (x ^ 2 / 2 + z ^ 2 - y ^ 2 / 2)) = 0 := by
      have e : (σ j * y - σ j * x) ^ 2 + μ j * (σ j * x) ^ 2 / 2 + μ j * (σ j * y) ^ 2 / 2 = σ j ^ 2 * ((y - x) ^ 2 + μ j / 2 * (x ^ 2 + y ^ 2)) := by ring
      rw [e, hm]
      linear_combination r j * ((y - x) ^ 2 + (r j + p j - 1) * (x ^ 2 + y ^ 2)) * σ2 j - hz + y ^ 2 * hrr
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have quad : ∀ v, Nsq μ κ (Φ v) = E.qb v v := fun v => by
    unfold Nsq EntData.qb
    simp only [Φa, Φb, Φt, E1, E2, Fintype.sum_sum_type]
    have t1 : ∑ t, κ t * (τ t * v (.inr (.inr t))) ^ 2 = ∑ t, v (.inr (.inr t)) * v (.inr (.inr t)) :=
      sum_congr rfl fun t _ => by linear_combination v (.inr (.inr t)) ^ 2 * τ2 t
    rw [t1]
    have t2 := sum_congr (rfl : (univ : Finset J) = univ) fun j _ => mode j (v (.inl j)) (v (.inr (.inl j)))
    have l1e : ∀ j, l1 v j = v (.inl j) := fun _ => rfl
    have l2e : ∀ j, l2 r q v j = r j * v (.inl j) + q j * v (.inr (.inl j)) := fun _ => rfl
    simp only [l1e, l2e, ← sq]
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_div] at t2
    linarith
  have expo : ∀ v, nuW μ κ (Φ v) = Real.exp (-(∑ i, v i ^ 2) / 2) := fun v => by
    unfold nuW OmP
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [quad]
    unfold EntData.qb
    have pe : ∀ j, √(μ j + μ j ^ 2 / 4) = p j := fun j => by rw [hp]
    simp only [Φa, Φb, E1, E2, pe]
    have l1e : ∀ j, l1 v j = v (.inl j) := fun _ => rfl
    have l2e : ∀ j, l2 r q v j = r j * v (.inl j) + q j * v (.inr (.inl j)) := fun _ => rfl
    have u1 : ∑ j, p j * (σ j * v (.inl j)) ^ 2 = (∑ j, l1 v j * l1 v j) / 2 := by
      rw [sum_div]; exact sum_congr rfl fun j _ => by rw [l1e]; linear_combination v (.inl j) ^ 2 / 2 * σ2 j
    have u2 : ∑ j, p j * (σ j * (r j * v (.inl j) + q j * v (.inr (.inl j)))) ^ 2 = (∑ j, l2 r q v j * l2 r q v j) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by rw [l2e]; linear_combination (r j * v (.inl j) + q j * v (.inr (.inl j))) ^ 2 / 2 * σ2 j
    rw [u1, u2]
    simp only [sq]; ring
  have mOm : Measurable (OmP μ) := by unfold OmP; fun_prop
  have mW : Measurable (nuW μ κ) := by
    unfold nuW Nsq
    exact ((mOm.comp (by fun_prop)).mul (by fun_prop)).mul (mOm.comp (by fun_prop))
  have hν : (gm _).map Φ = nuP μ κ := map_gauss Φ inj mW expo
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (J → ℝ) →ₗ[ℝ] (J → ℝ), ∀ v j, Ψ v j = σ j * v j :=
    ⟨{ toFun := fun v j => σ j * v j
       map_add' := fun u v => by ext j; simp only [Pi.add_apply]; ring
       map_smul' := fun c v => by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, fun _ _ => rfl⟩
  have injΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv; ext j
    have := congrFun hv j; rw [hΨ] at this
    exact (mul_eq_zero.1 this).resolve_left (σ0 j).ne'
  have mΨ : Measurable Ψ := Ψ.continuous_of_finiteDimensional.measurable
  have hm : (gm J).map Ψ = muP μ := map_gauss (W := fun a => OmP μ a ^ 2) Ψ injΨ (mOm.pow_const 2) fun v => by
    unfold OmP
    rw [← Real.exp_nat_mul]; congr 1
    have pe : ∀ j, √(μ j + μ j ^ 2 / 4) = p j := fun j => by rw [hp]
    simp only [hΨ, pe]
    have : ∑ j, p j * (σ j * v j) ^ 2 = (∑ j, v j ^ 2) / 2 := by
      rw [sum_div]; exact sum_congr rfl fun j _ => by linear_combination v j ^ 2 / 2 * σ2 j
    rw [this]; push_cast; ring
  exact ⟨E, Φ, Ψ, inj, hν, hm, quad, fun v => by ext j; rw [Φa, hΨ, E1]; rfl, fun v => by ext j; rw [Φb, hΨ, E2]; rfl, expo⟩

/-- Both endpoint marginals of `ν` are equal to `μ`. -/
theorem marginals {μ : J → ℝ} {κ : T → ℝ} (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) :
    IsProbabilityMeasure (nuP μ κ) ∧ (nuP μ κ).map (fun s j => s (.inl j)) = muP μ
      ∧ (nuP μ κ).map (fun s j => s (.inr (.inl j))) = muP μ := by
  obtain ⟨E, Φ, Ψ, -, hν, hm, -, a1, a2, -⟩ := whiten hμ hκ
  have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
  have mΨ : Measurable Ψ := Ψ.continuous_of_finiteDimensional.measurable
  refine ⟨hν ▸ Measure.isProbabilityMeasure_map mΦ.aemeasurable, ?_, ?_⟩
  · rw [← hν, ← hm, Measure.map_map (by fun_prop) mΦ, ← E.m1.map_eq, Measure.map_map mΨ E.m1.measurable]
    congr 1; exact funext a1
  · rw [← hν, ← hm, Measure.map_map (by fun_prop) mΦ, ← E.m2.map_eq, Measure.map_map mΨ E.m2.measurable]
    congr 1; exact funext a2

/-- **Proposition (entropy inequality for the Gaussian kernel).** `D` is any set and `F` any function bounded
on `D`; `h`, `k` have norm at most one in `L²(μ)`. -/
theorem entropy_gauss {μ : J → ℝ} {κ : T → ℝ} (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (D : Set (J ⊕ (J ⊕ T) → ℝ))
    (F : (J ⊕ (J ⊕ T) → ℝ) → ℝ) {B : ℝ} (hF : ∀ s ∈ D, |F s| ≤ B) (h k : (J → ℝ) → ℝ≥0∞) (mh : Measurable h)
    (mk : Measurable k) (nh : ∫⁻ a, h a ^ 2 ∂muP μ ≤ 1) (nk : ∫⁻ a, k a ^ 2 ∂muP μ ≤ 1) :
    ∫⁻ s, h (fun j => s (.inl j)) * k (fun j => s (.inr (.inl j)))
        * D.indicator (fun s => ENNReal.ofReal (Real.exp (F s))) s ∂nuP μ κ
      ≤ ENNReal.ofReal (Real.exp (∫ Y, (⨆ s : D, (F s - Nsq μ κ (s - Y) / 2)) ∂nuP μ κ)) := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨E, Φ, Ψ, inj, hν, hm, quad, a1, a2, -⟩ := whiten hμ hκ
  have surj : Function.Surjective Φ := LinearMap.injective_iff_surjective.1 inj
  have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
  have mΨ : Measurable Ψ := Ψ.continuous_of_finiteDimensional.measurable
  have nrm : ∀ f : (J → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ a, f a ^ 2 ∂muP μ ≤ 1 → ∫⁻ x, f (Ψ x) ^ 2 ∂gm J ≤ 1 := fun f mf nf => by
    rwa [← hm, lintegral_map (mf.pow_const 2) mΨ] at nf
  have key := E.entropy_cut (S := Φ ⁻¹' D) (F := fun v => F (Φ v)) (ne.preimage surj) (fun v hv => hF _ hv)
    (mh.comp mΨ) (mk.comp mΨ) (nrm h mh nh) (nrm k mk nk)
  have sup : ∀ v, E.supS (Φ ⁻¹' D) (fun v => F (Φ v)) v = ⨆ s : D, (F s - Nsq μ κ (s - Φ v) / 2) := fun v => by
    refine Function.Surjective.iSup_congr (fun s : Φ ⁻¹' D => (⟨Φ s, s.2⟩ : D)) (fun ⟨s, hs⟩ => ?_) fun s => ?_
    · obtain ⟨w, rfl⟩ := surj s
      exact ⟨⟨w, hs⟩, rfl⟩
    · dsimp only
      rw [← map_sub, quad]
  have mN : Measurable fun Y => ⨆ s : D, (F s - Nsq μ κ (s - Y) / 2) := by
    have : LowerSemicontinuous fun Y => ⨆ s : D, (F s - Nsq μ κ (s - Y) / 2) := by
      refine lowerSemicontinuous_ciSup (fun Y => ⟨B, ?_⟩) fun s => ?_
      · rintro _ ⟨s, rfl⟩
        have : 0 ≤ Nsq μ κ (s - Y) := by obtain ⟨w, hw⟩ := surj (s - Y); rw [← hw, quad]; exact E.qb_nonneg w
        have := (abs_le.1 (hF s s.2)).2
        dsimp only; linarith
      · have : Continuous fun Y => F s - Nsq μ κ (s - Y) / 2 := by unfold Nsq; fun_prop
        exact this.lowerSemicontinuous
    exact this.measurable
  have right : ∫ Y, (⨆ s : D, (F s - Nsq μ κ (s - Y) / 2)) ∂nuP μ κ = ∫ y, E.supS (Φ ⁻¹' D) (fun v => F (Φ v)) y ∂gm _ := by
    rw [← hν, integral_map mΦ.aemeasurable mN.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun y => (sup y).symm)
  rw [right]
  refine le_trans (le_of_eq ?_) key
  have inv : MeasurableEmbedding Φ :=
    (LinearEquiv.ofInjectiveEndo Φ inj).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [← hν, inv.lintegral_map]
  refine lintegral_congr fun v => ?_
  rw [a1, a2]; rfl

end P4
