import P4Uniform.Lift

/-!
# Formula (1) with operators

The invariant functions of the chord coordinates form a closed subspace `Is m` of `L²`. On it there are
two bounded operators, the Gaussian one with kernel `K_G` and the Wilson transfer extended by zero, and
formula (1) holds for their operator norms.
-/

open MeasureTheory ENNReal Finset Matrix Quaternion Filter Topology

namespace P4

set_option linter.unusedSectionVars false

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### General facts -/

section gen
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A contractive linear relation is a contraction. -/
theorem graph_map (P : Submodule ℝ (A × B)) (D : Submodule ℝ A) (h1 : ∀ a ∈ D, ∃ b, (a, b) ∈ P)
    (h2 : ∀ a b, (a, b) ∈ P → ‖b‖ ≤ ‖a‖) : ∃ U : D →L[ℝ] B, ∀ a : D, ((a : A), U a) ∈ P := by
  have un : ∀ a b b', (a, b) ∈ P → (a, b') ∈ P → b = b' := fun a b b' h h' => by
    have := h2 (a - a) (b - b') (P.sub_mem h h')
    rw [sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))
  choose u hu using fun a : D => h1 a a.2
  let L : D →ₗ[ℝ] B :=
    { toFun := u
      map_add' := fun a b => un _ _ _ (hu (a + b)) (P.add_mem (hu a) (hu b))
      map_smul' := fun c a => un _ _ _ (hu (c • a)) (P.smul_mem c (hu a)) }
  exact ⟨L.mkContinuous 1 fun a => by rw [one_mul]; exact h2 _ _ (hu a), hu⟩

end gen

/-- The operator of a bounded form. -/
theorem op_of_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) : ∃ S : H →L[ℝ] H, ∀ F E, ⟪S F, E⟫ = B F E := by
  have h : ∀ F E, ⟪(InnerProductSpace.toDual ℝ H).symm (B F), E⟫ = B F E := fun F E =>
    InnerProductSpace.toDual_symm_apply
  let L : H →ₗ[ℝ] H :=
    { toFun := fun F => (InnerProductSpace.toDual ℝ H).symm (B F)
      map_add' := fun a b => ext_inner_right ℝ fun E => by
        rw [inner_add_left, h, h, h, map_add, _root_.add_apply]
      map_smul' := fun c a => ext_inner_right ℝ fun E => by
        rw [RingHom.id_apply, real_inner_smul_left, h, h, map_smul, _root_.smul_apply, smul_eq_mul] }
  refine ⟨L.mkContinuous ‖B‖ fun F => ?_, h⟩
  change ‖(InnerProductSpace.toDual ℝ H).symm (B F)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]; exact B.le_opNorm F

/-- The operator norm from the form on the unit ball. -/
theorem norm_le_of_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : H →L[ℝ] H} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ F E, ‖F‖ ≤ 1 → ‖E‖ ≤ 1 → ⟪D F, E⟫ ≤ c) : ‖D‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hc fun x hx => ?_
  rcases eq_or_ne (D x) 0 with h0 | h0
  · rw [h0, norm_zero]; exact hc
  have n := norm_pos_iff.2 h0
  have := h x (‖D x‖⁻¹ • D x) hx.le (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
  rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ n.ne'] at this

variable {m : ℕ}

/-- Square-integrable functions of the chord coordinates. -/
noncomputable abbrev HX (m : ℕ) := Lp ℝ 2 (volume : Measure (XX m))

/-- The subspace of functions invariant under simultaneous conjugation. -/
noncomputable def Is (m : ℕ) : Submodule ℝ (HX m) where
  carrier := {F | ∃ F' : XX m → ℝ, Measurable F' ∧ Inv F' ∧ F =ᵐ[volume] F'}
  zero_mem' := ⟨fun _ => 0, measurable_const, fun _ _ => rfl, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro a b ⟨a', a1, a2, a3⟩ ⟨b', b1, b2, b3⟩
    refine ⟨fun U => a' U + b' U, a1.add b1, fun h U => by simp only [a2 h U, b2 h U], ?_⟩
    filter_upwards [Lp.coeFn_add a b, a3, b3] with U x y z
    rw [x, Pi.add_apply, y, z]
  smul_mem' := by
    rintro c a ⟨a', a1, a2, a3⟩
    refine ⟨fun U => c * a' U, a1.const_mul c, fun h U => by simp only [a2 h U], ?_⟩
    filter_upwards [Lp.coeFn_smul c a, a3] with U x y
    rw [x, Pi.smul_apply, y, smul_eq_mul]

theorem isClosed_Is : IsClosed (Is m : Set (HX m)) := by
  refine isClosed_of_closure_subset fun F hF => ?_
  obtain ⟨s, hs, hl⟩ := mem_closure_iff_seq_limit.1 hF
  choose f f1 f2 f3 using hs
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  refine ⟨fun z => limsup (fun k => f (ns k) z) atTop, Measurable.limsup fun k => f1 _, fun a z => ?_, ?_⟩
  · simp only [f2 _ a z]
  · filter_upwards [hns, ae_all_iff.2 f3] with z h1 h2
    simp only [h2] at h1
    exact h1.limsup_eq.symm

noncomputable instance : CompleteSpace (Is m) := isClosed_Is.completeSpace_coe

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- `(F, φ)` with `φ` gauge invariant and equal to `F` on the chart. -/
noncomputable def PW (g : ℝ) : Submodule ℝ (HX m × HW m ν) where
  carrier := {p | ∃ (F : XX m → ℝ) (φ : (Edge m → SU2) → ℝ), Measurable F ∧ Inv F ∧ Measurable φ ∧ Gi φ ∧
    hatR g φ = (chX m g).indicator F ∧ p.1 =ᵐ[volume] F ∧ p.2 =ᵐ[hp ν (Edge m)] φ}
  zero_mem' := by
    refine ⟨fun _ => 0, fun _ => 0, measurable_const, fun _ _ => rfl, measurable_const, fun _ _ => rfl, ?_,
      Lp.coeFn_zero _ _ _, Lp.coeFn_zero _ _ _⟩
    funext z; simp [hatR]
  add_mem' := by
    rintro a b ⟨F, φ, a1, a2, a3, a4, a5, a6, a7⟩ ⟨E, ψ, b1, b2, b3, b4, b5, b6, b7⟩
    refine ⟨fun z => F z + E z, fun U => φ U + ψ U, a1.add b1, fun h U => by simp only [a2 h U, b2 h U],
      a3.add b3, fun h U => by simp only [a4 h U, b4 h U], ?_, ?_, ?_⟩
    · funext z
      rw [hatR_add, a5, b5]
      by_cases h : z ∈ chX m g
      · simp only [Set.indicator_of_mem h]
      · simp only [Set.indicator_of_notMem h, add_zero]
    · filter_upwards [Lp.coeFn_add a.1 b.1, a6, b6] with U x y z
      rw [Prod.fst_add, x, Pi.add_apply, y, z]
    · filter_upwards [Lp.coeFn_add a.2 b.2, a7, b7] with U x y z
      rw [Prod.snd_add, x, Pi.add_apply, y, z]
  smul_mem' := by
    rintro c a ⟨F, φ, a1, a2, a3, a4, a5, a6, a7⟩
    refine ⟨fun z => c * F z, fun U => c * φ U, a1.const_mul c, fun h U => by simp only [a2 h U],
      a3.const_mul c, fun h U => by simp only [a4 h U], ?_, ?_, ?_⟩
    · funext z
      rw [hatR_smul, a5]
      by_cases h : z ∈ chX m g
      · simp only [Set.indicator_of_mem h]
      · simp only [Set.indicator_of_notMem h, mul_zero]
    · filter_upwards [Lp.coeFn_smul c a.1, a6] with U x y
      rw [Prod.smul_fst, x, Pi.smul_apply, y, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul c a.2, a7] with U x y
      rw [Prod.smul_snd, x, Pi.smul_apply, y, smul_eq_mul]

/-- The lift as a contraction from `Is m`. -/
theorem exists_lift {g : ℝ} (hg : 0 < g) : ∃ U : Is m →L[ℝ] HW m ν, ∀ F : Is m, ((F : HX m), U F) ∈ PW ν g := by
  refine graph_map (PW ν g) (Is m) ?_ ?_
  · rintro F ⟨F', f1, f2, f3⟩
    obtain ⟨φ, a, b, c⟩ := lift_chart hg f1 f2
    have L : MemLp φ 2 (hp ν (Edge m)) := memLp_W ν (g := g) a (by
      change ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) < ⊤
      rw [nsq_hatR ν hg a b, c]
      refine (nsq_indicator_le g F').trans_lt ?_
      rw [nsq_of_memLp (memLp_ae f3)]; exact ENNReal.ofReal_lt_top)
    exact ⟨L.toLp φ, F', φ, f1, f2, a, b, c, f3, L.coeFn_toLp⟩
  · rintro F φ ⟨F', φ', a1, a2, a3, a4, a5, a6, a7⟩
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    dsimp only at a6 a7
    rw [norm_ae a6, norm_ae a7]
    have := nsq_indicator_le (m := m) g F'
    rw [← a5, ← nsq_hatR ν hg a3 a4, nsq_of_memLp (memLp_ae a6)] at this
    have e := nsq_W ν (memLp_ae a7) g
    change ∫⁻ U, ENNReal.ofReal |φ' U| ^ 2 ∂hp ν (Edge m) = _ at e
    rw [e] at this
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).1 this

/-- The relation of a function with its pull-back to normal coordinates. -/
noncomputable def Ppb (n : NC m) : Submodule ℝ (HX m × HJ (Chord m × Fin 3)) where
  carrier := {p | ∃ F : XX m → ℝ, Measurable F ∧ p.1 =ᵐ[volume] F ∧ p.2 =ᵐ[volume] n.pb F}
  zero_mem' := ⟨fun _ => 0, measurable_const, Lp.coeFn_zero _ _ _,
    (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => by simp [NC.pb])⟩
  add_mem' := by
    rintro a b ⟨F, a1, a6, a7⟩ ⟨E, b1, b6, b7⟩
    refine ⟨fun z => F z + E z, a1.add b1, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add a.1 b.1, a6, b6] with U x y z
      rw [Prod.fst_add, x, Pi.add_apply, y, z]
    · filter_upwards [Lp.coeFn_add a.2 b.2, a7, b7] with U x y z
      rw [Prod.snd_add, x, Pi.add_apply, y, z]; unfold NC.pb; ring
  smul_mem' := by
    rintro c a ⟨F, a1, a6, a7⟩
    refine ⟨fun z => c * F z, a1.const_mul c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c a.1, a6] with U x y
      rw [Prod.smul_fst, x, Pi.smul_apply, y, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul c a.2, a7] with U x y
      rw [Prod.smul_snd, x, Pi.smul_apply, y, smul_eq_mul]; unfold NC.pb; ring

theorem exists_pbL (n : NC m) : ∃ U : Is m →L[ℝ] HJ (Chord m × Fin 3), ∀ F : Is m,
    ((F : HX m), U F) ∈ Ppb n := by
  refine graph_map (Ppb n) (Is m) ?_ ?_
  · rintro F ⟨F', f1, -, f3⟩
    have L := memLp_of_nsq (n.measurable_pb f1) (by
      rw [n.nsq_pb, nsq_of_memLp (memLp_ae f3)]; exact ENNReal.ofReal_lt_top)
    exact ⟨L.toLp _, F', f1, f3, L.coeFn_toLp⟩
  · rintro F G ⟨F', a1, a6, a7⟩
    dsimp only at a6 a7
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (le_of_eq ?_)
    rw [norm_ae a6, norm_ae a7]
    simp only [sq]; exact n.inn_pb _ _

/-- The form of `K_G` in normal coordinates. -/
theorem form_pb (n : NC m) {F H : XX m → ℝ} (h1 : MemLp (n.pb F) 2) (h2 : MemLp (n.pb H) 2) :
    BJ (rJ n.μ) (n.pb F) (n.pb H) = ∫ z, ∫ z', F z * KG m z z' * H z' := by
  rw [BJ_iterated n.rpos h1 h2]
  have e : ∀ x y, n.pb F x * kJ (rJ n.μ) x y * n.pb H y
      = n.d * (n.d * (F (n.M *ᵥ x) * KG m (n.M *ᵥ x) (n.M *ᵥ y) * H (n.M *ᵥ y))) := by
    intro x y
    have hd := n.d_pos.ne'
    rw [n.KG_M]
    unfold NC.pb
    calc _ = (√n.d * √n.d) * (F (n.M *ᵥ x) * kJ (rJ n.μ) x y * H (n.M *ᵥ y)) := by ring
      _ = _ := by rw [n.sd]; field_simp
  simp only [e, integral_const_mul]
  have i1 : ∀ x, ∫ y, F (n.M *ᵥ x) * KG m (n.M *ᵥ x) (n.M *ᵥ y) * H (n.M *ᵥ y)
      = n.d⁻¹ * ∫ z', F (n.M *ᵥ x) * KG m (n.M *ᵥ x) z' * H z' := fun x => by
    rw [integral_mE n.MN n.NM fun z' => F (n.M *ᵥ x) * KG m (n.M *ᵥ x) z' * H z', n.abs_det_N]
  simp only [i1, integral_const_mul]
  rw [integral_mE n.MN n.NM fun z => ∫ z', F z * KG m z z' * H z', n.abs_det_N,
    mul_inv_cancel_left₀ n.d_pos.ne', mul_inv_cancel_left₀ n.d_pos.ne']

/-- Two lifts of the same function agree. -/
theorem lift_unique {g : ℝ} (hg : 0 < g) {φ ψ : (Edge m → SU2) → ℝ} (h1 : Measurable φ) (h2 : Measurable ψ)
    (i1 : Gi φ) (i2 : Gi ψ) (h : hatR g φ =ᵐ[volume] hatR g ψ) : φ =ᵐ[hp ν (Edge m)] ψ := by
  have e := nsq_hatR ν hg (φ := fun U => φ U + -1 * ψ U) (h1.add (h2.const_mul _))
    fun h U => by simp only [i1 h U, i2 h U]
  have z : ∫⁻ z, ENNReal.ofReal |hatR g (fun U => φ U + -1 * ψ U) z| ^ 2 = 0 := by
    rw [lintegral_eq_zero_iff (by have := measurable_hatR g (h1.add (h2.const_mul (-1))); fun_prop)]
    filter_upwards [h] with z hz
    rw [hatR_add g φ (fun U => -1 * ψ U), hatR_smul, hz]; simp
  rw [z, lintegral_eq_zero_iff (by fun_prop)] at e
  filter_upwards [e] with U hU
  have : |φ U + -1 * ψ U| ≤ 0 := ENNReal.ofReal_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hU)
  linarith [abs_nonpos_iff.1 this]

set_option maxHeartbeats 6000000 in
/-- **Formula (1) of Theorem 1 for operators.** There are `C, m₀`, independent of `m` and `β`, such that for
`m ≥ m₀` and `β ≥ m¹⁰` there are bounded operators `G`, `T` on the Hilbert space `Is m` of invariant
functions in `L²(dz)` with: `G` has the kernel `K_G`; `T` is the Wilson transfer `M D M` carried to the
chord coordinates and extended by zero, that is `⟨T F, H⟩ = ⟨φ, M D M ψ⟩` whenever `φ, ψ` are gauge
invariant with images the restrictions of `F, H` to the chart, and every `F` has such a `φ`; and
`‖T - G‖ ≤ (C m⁴/√β + C exp(-m^{7/4} log m / 8)) ‖G‖`. -/
theorem formula_one_op : ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν], ∃ T G : Is m →L[ℝ] Is m,
      (∀ F H : Is m, inner ℝ (G F) H = ∫ z, ∫ z', (F : HX m) z * KG m z z' * (H : HX m) z') ∧
      (∀ F H : Is m, ∀ φ ψ : (Edge m → SU2) → ℝ, Measurable φ → Measurable ψ →
        (∀ h U, φ (act h U) = φ U) → (∀ h U, ψ (act h U) = ψ U) →
        hatR (√β)⁻¹ φ =ᵐ[volume] (chX m (√β)⁻¹).indicator (F : HX m) →
        hatR (√β)⁻¹ ψ =ᵐ[volume] (chX m (√β)⁻¹).indicator (H : HX m) →
        inner ℝ (T F) H = ∫ q, φ q.1 * (ker (kS (√β)⁻¹) (wS (√β)⁻¹) q.1 q.2).toReal * ψ q.2
          ∂(hp ν (Edge m)).prod (hp ν (Edge m))) ∧
      (∀ F : Is m, ∃ φ : (Edge m → SU2) → ℝ, Measurable φ ∧ (∀ h U, φ (act h U) = φ U) ∧
        hatR (√β)⁻¹ φ =ᵐ[volume] (chX m (√β)⁻¹).indicator (F : HX m)) ∧
      ‖T - G‖ ≤ (C * m ^ 4 / √β + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m))) * ‖G‖ := by
  obtain ⟨C, m₀, hC, main⟩ := formula_one_KG
  refine ⟨C, max m₀ 1, hC, fun m hm β hβ ν _ _ => ?_⟩
  have m1 : (1 : ℝ) ≤ m := (le_max_right _ _).trans hm
  have mN : 1 ≤ m := by exact_mod_cast m1
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hg := inv_pos.2 (Real.sqrt_pos.2 hβ0)
  have hc := cb_pos ν hg
  have main' := main m ((le_max_left _ _).trans hm) β hβ ν
  obtain ⟨ε, hε⟩ : ∃ ε, ε = C * m ^ 4 / √β
    + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  rw [← hε] at main' ⊢
  obtain ⟨g, hgd⟩ : ∃ g, g = (√β)⁻¹ := ⟨_, rfl⟩
  rw [← hgd] at main' hg hc ⊢
  obtain ⟨A, μ, a1, a2, a3, -⟩ := normal_modes mN
  obtain ⟨n⟩ : Nonempty (NC m) := ⟨⟨A, μ, a1, a2, fun i => lt_of_lt_of_le
    (by have := s1sq_pos mN; positivity) (a3 i)⟩⟩
  -- the Gaussian operator
  obtain ⟨V, hV⟩ := exists_pbL n
  obtain ⟨B0, hB0⟩ := exists_BL (r := rJ n.μ) n.rpos
  obtain ⟨G0, hG0⟩ := op_of_form B0
  obtain ⟨G, hG⟩ : ∃ G : Is m →L[ℝ] Is m, G = (ContinuousLinearMap.adjoint V).comp (G0.comp V) := ⟨_, rfl⟩
  have eG : ∀ F H : Is m, inner ℝ (G F) H = ∫ z, ∫ z', (F : HX m) z * KG m z z' * (H : HX m) z' := by
    intro F H
    rw [hG]
    change inner ℝ (ContinuousLinearMap.adjoint V (G0 (V F))) H = _
    rw [ContinuousLinearMap.adjoint_inner_left, hG0, hB0]
    obtain ⟨F', f1, f2, f3⟩ := hV F
    obtain ⟨H', h1, h2, h3⟩ := hV H
    dsimp only at f2 f3 h2 h3
    rw [BJ_congr f3 h3, form_pb n (memLp_ae f3) (memLp_ae h3)]
    refine integral_congr_ae ?_
    filter_upwards [f2] with z hz
    refine integral_congr_ae ?_
    filter_upwards [h2] with z' hz'
    rw [hz, hz']
  -- the Wilson operator
  obtain ⟨U, hU⟩ := exists_lift (m := m) ν hg
  obtain ⟨T0, -, -, ae⟩ := (KA ν m hc).exists_T (hp ν (Edge m))
  obtain ⟨T, hT⟩ : ∃ T : Is m →L[ℝ] Is m, T = (ContinuousLinearMap.adjoint U).comp (T0.comp U) := ⟨_, rfl⟩
  have hR : ∀ F : Is m, ∃ φ : (Edge m → SU2) → ℝ, Measurable φ ∧ Gi φ ∧
      hatR g φ =ᵐ[volume] (chX m g).indicator (F : HX m) ∧ U F =ᵐ[hp ν (Edge m)] φ := by
    intro F
    obtain ⟨F', φ, -, -, b3, b4, b5, b6, b7⟩ := hU F
    dsimp only at b6 b7
    refine ⟨φ, b3, b4, ?_, b7⟩
    rw [b5]
    filter_upwards [b6] with z hz
    by_cases h : z ∈ chX m g
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hz]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have eT : ∀ F H : Is m, ∀ φ ψ : (Edge m → SU2) → ℝ, Measurable φ → Measurable ψ → Gi φ → Gi ψ →
      hatR g φ =ᵐ[volume] (chX m g).indicator (F : HX m) →
      hatR g ψ =ᵐ[volume] (chX m g).indicator (H : HX m) →
      inner ℝ (T F) H = ∫ q, φ q.1 * (ker (kS g) (wS g) q.1 q.2).toReal * ψ q.2
        ∂(hp ν (Edge m)).prod (hp ν (Edge m)) := by
    intro F H φ ψ p1 p2 p3 p4 p5 p6
    obtain ⟨φ', c1, c2, c3, c4⟩ := hR F
    obtain ⟨ψ', d1, d2, d3, d4⟩ := hR H
    have e1 := c4.trans (lift_unique ν hg c1 p1 c2 p3 (c3.trans p5.symm))
    have e2 := d4.trans (lift_unique ν hg d1 p2 d2 p4 (d3.trans p6.symm))
    have L1 := memLp_ae e1
    have L2 := memLp_ae e2
    rw [hT]
    change inner ℝ (ContinuousLinearMap.adjoint U (T0 (U F))) H = _
    rw [ContinuousLinearMap.adjoint_inner_left, inner_ae (ae (U F)) e2]
    have i := (KW m hc).integrable_form (hp ν (Edge m)) L1 L2
    change _ = ∫ q, φ q.1 * (KW m hc).k q.1 q.2 * ψ q.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m))
    rw [integral_prod_symm _ i]
    refine integral_congr_ae (.of_forall fun W => ?_)
    dsimp only
    rw [integral_mul_const]
    congr 1
    have k1 : ∫ V, (KA ν m hc).k W V * U F V ∂hp ν (Edge m) = ∫ V, kR g W V * φ V ∂hp ν (Edge m) := by
      rw [← kA_apply ν hc p1 p3 L1 W]
      refine integral_congr_ae ?_
      filter_upwards [e1] with V hV; rw [hV]; rfl
    rw [k1]
    exact integral_congr_ae (.of_forall fun V => by
      change kR g W V * φ V = φ V * kR g V W; rw [kR_symm hc]; ring)
  refine ⟨T, G, eG, eT, fun F => ?_, ?_⟩
  · obtain ⟨φ, a, b, c, -⟩ := hR F; exact ⟨φ, a, b, c⟩
  -- the bound
  have hL := Lam_pos mN
  have nb : ∀ {F : HX m} {F' : XX m → ℝ}, F =ᵐ[volume] F' → ‖F‖ ≤ 1 →
      ∫⁻ z, ENNReal.ofReal |F' z| ^ 2 ≤ 1 := fun {F F'} h h1 => by
    rw [nsq_of_memLp (memLp_ae h), ← norm_ae h, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) h1)
  have LG : LamG m = ENNReal.ofReal (Lam m) := by rw [LamG_eq, ← Lam_inv, ← ofReal_Lam mN]
  have low : Lam m ≤ ‖G‖ := by
    rw [← QG_top mN]
    refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨(norm_nonneg G : 0 ≤ ‖G‖), fun f hf hn => ?_⟩
    have L : MemLp f 2 := memLp_of_nsq hf.1 (lt_of_le_of_lt hn ENNReal.one_lt_top)
    obtain ⟨F, hF⟩ : ∃ F : Is m, F = ⟨L.toLp f, f, hf.1, hf.2, L.coeFn_toLp⟩ := ⟨_, rfl⟩
    have F1 : (F : HX m) =ᵐ[volume] f := by rw [hF]; exact L.coeFn_toLp
    have Fn : ‖F‖ ≤ 1 := by
      have : ‖(F : HX m)‖ ^ 2 ≤ 1 := by
        rw [norm_ae F1]
        have hn' : ∫⁻ x, ENNReal.ofReal |f x| ^ 2 ≤ 1 := hn
        rw [nsq_of_memLp L] at hn'
        simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).1 hn'
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
    have e : (QG m).q f = inner ℝ (G F) F := by
      rw [eG]
      change ∫ p : Om m, f p.1 * GR m p * f p.2.1 = _
      rw [integral_KG mN hf.1 hf.1 hn hn]
      refine integral_congr_ae ?_
      filter_upwards [F1] with z hz
      refine integral_congr_ae ?_
      filter_upwards [F1] with z' hz'
      rw [hz, hz']
    rw [e]
    refine (real_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖G‖ * ‖F‖ * ‖F‖ := mul_le_mul_of_nonneg_right (G.le_opNorm F) (norm_nonneg _)
      _ ≤ ‖G‖ * 1 * 1 := by gcongr
      _ = _ := by ring
  refine le_trans (norm_le_of_ball (mul_nonneg ε0 hL.le) fun F H hF hH => ?_)
    (mul_le_mul_of_nonneg_left low ε0)
  obtain ⟨F', f1, f2, f3⟩ := F.2
  obtain ⟨H', h1, h2, h3⟩ := H.2
  obtain ⟨φ, ψ, p1, p2, p3, p4, -, -, p7, p8, -, p10⟩ := main' F' H' f1 h1 f2 h2 (nb f3 hF) (nb h3 hH)
  have ind : ∀ {F : HX m} {F' : XX m → ℝ}, F =ᵐ[volume] F' →
      (chX m g).indicator F' =ᵐ[volume] (chX m g).indicator (F : XX m → ℝ) := fun {F F'} h => by
    filter_upwards [h] with z hz
    by_cases hz' : z ∈ chX m g
    · rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz', hz]
    · rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz']
  have x1 := eT F H φ ψ p1 p2 p3 p4 (by rw [p7]; exact ind f3) (by rw [p8]; exact ind h3)
  have x2 : inner ℝ (G F) H = ∫ z, ∫ z', F' z * KG m z z' * H' z' := by
    rw [eG]
    refine integral_congr_ae ?_
    filter_upwards [f3] with z hz
    refine integral_congr_ae ?_
    filter_upwards [h3] with z' hz'
    rw [hz, hz']
  rw [← x1, ← x2, LG, ← ENNReal.ofReal_mul ε0, Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ε0 hL.le)] at p10
  rw [_root_.sub_apply, inner_sub_left]
  exact (le_abs_self _).trans p10

end P4
