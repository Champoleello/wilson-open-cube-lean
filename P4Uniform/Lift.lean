import P4Uniform.Pair
import P4Uniform.Third
import P4Uniform.Eigen

/-!
# The Wilson transfer and the Gaussian form as a pair

`Vs` are the classes of gauge-invariant functions, `Ps` relates a gauge-invariant function with an
invariant function of the normal coordinates whose restriction to the chart is its image.
-/

open MeasureTheory ENNReal Finset Matrix Quaternion

namespace P4

set_option linter.unusedSectionVars false

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {m : ℕ} (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Square-integrable functions of the links. -/
noncomputable abbrev HW (m : ℕ) (ν : Measure SU2) := Lp ℝ 2 (hp ν (Edge m))

/-- Gauge invariance. -/
def Gi (φ : (Edge m → SU2) → ℝ) : Prop := ∀ h U, φ (act h U) = φ U

theorem hatR_add (g : ℝ) (φ ψ : (Edge m → SU2) → ℝ) (z : XX m) :
    hatR g (fun U => φ U + ψ U) z = hatR g φ z + hatR g ψ z := by unfold hatR; ring

theorem hatR_smul (g c : ℝ) (φ : (Edge m → SU2) → ℝ) (z : XX m) :
    hatR g (fun U => c * φ U) z = c * hatR g φ z := by unfold hatR; ring

/-- Classes of gauge-invariant functions. -/
noncomputable def Vs (m : ℕ) (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] : Submodule ℝ (HW m ν) where
  carrier := {φ | ∃ φ' : (Edge m → SU2) → ℝ, Measurable φ' ∧ Gi φ' ∧ φ =ᵐ[hp ν (Edge m)] φ'}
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

/-- `F` represents `φ` on the chart. -/
def Rel (g : ℝ) (_n : NC m) (φ : (Edge m → SU2) → ℝ) (F : XX m → ℝ) : Prop :=
  Measurable φ ∧ Gi φ ∧ Measurable F ∧ Inv F ∧ hatR g φ = (chX m g).indicator F

noncomputable def Ps (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (g : ℝ) (n : NC m) :
    Submodule ℝ (HW m ν × HJ (Chord m × Fin 3)) where
  carrier := {p | ∃ φ F, Rel g n φ F ∧ p.1 =ᵐ[hp ν (Edge m)] φ ∧ p.2 =ᵐ[volume] n.pb F}
  zero_mem' := by
    refine ⟨fun _ => 0, fun _ => 0, ⟨measurable_const, fun _ _ => rfl, measurable_const, fun _ _ => rfl, ?_⟩,
      Lp.coeFn_zero _ _ _, ?_⟩
    · funext z; simp [hatR]
    · refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => ?_)
      simp [NC.pb]
  add_mem' := by
    rintro a b ⟨φ, F, ⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ ⟨ψ, E, ⟨b1, b2, b3, b4, b5⟩, b6, b7⟩
    refine ⟨fun U => φ U + ψ U, fun z => F z + E z, ⟨a1.add b1, fun h U => by simp only [a2 h U, b2 h U],
      a3.add b3, fun h U => by simp only [a4 h U, b4 h U], ?_⟩, ?_, ?_⟩
    · funext z
      rw [hatR_add, a5, b5]
      by_cases h : z ∈ chX m g
      · simp only [Set.indicator_of_mem h]
      · simp only [Set.indicator_of_notMem h, add_zero]
    · filter_upwards [Lp.coeFn_add a.1 b.1, a6, b6] with U x y z
      rw [Prod.fst_add, x, Pi.add_apply, y, z]
    · filter_upwards [Lp.coeFn_add a.2 b.2, a7, b7] with U x y z
      rw [Prod.snd_add, x, Pi.add_apply, y, z]; unfold NC.pb; ring
  smul_mem' := by
    rintro c a ⟨φ, F, ⟨a1, a2, a3, a4, a5⟩, a6, a7⟩
    refine ⟨fun U => c * φ U, fun z => c * F z, ⟨a1.const_mul c, fun h U => by simp only [a2 h U],
      a3.const_mul c, fun h U => by simp only [a4 h U], ?_⟩, ?_, ?_⟩
    · funext z
      rw [hatR_smul, a5]
      by_cases h : z ∈ chX m g
      · simp only [Set.indicator_of_mem h]
      · simp only [Set.indicator_of_notMem h, mul_zero]
    · filter_upwards [Lp.coeFn_smul c a.1, a6] with U x y
      rw [Prod.smul_fst, x, Pi.smul_apply, y, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul c a.2, a7] with U x y
      rw [Prod.smul_snd, x, Pi.smul_apply, y, smul_eq_mul]; unfold NC.pb; ring

theorem inner_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : Lp ℝ 2 μ} {f' g' : X → ℝ}
    (h1 : f =ᵐ[μ] f') (h2 : g =ᵐ[μ] g') : ⟪f, g⟫ = ∫ x, f' x * g' x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x a b
  rw [a, b]; simp [mul_comm]

theorem norm_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : Lp ℝ 2 μ} {f' : X → ℝ}
    (h1 : f =ᵐ[μ] f') : ‖f‖ ^ 2 = ∫ x, f' x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_ae h1 h1]; simp only [sq]

theorem memLp_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : Lp ℝ 2 μ} {f' : X → ℝ}
    (h1 : f =ᵐ[μ] f') : MemLp f' 2 μ := (memLp_congr_ae h1).1 (Lp.memLp f)

section
variable {g : ℝ} (hg : 0 < g) (n : NC m)
include hg

theorem ind_hatR (φ : (Edge m → SU2) → ℝ) : (chX m g).indicator (hatR g φ) = hatR g φ := by
  funext z
  by_cases h : z ∈ chX m g
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, hatR_zero g φ h]

/-- Every gauge-invariant class has an isometric image in the model. -/
theorem Ps_ex (φ : HW m ν) (h : φ ∈ Vs m ν) : ∃ F, (φ, F) ∈ Ps ν g n ∧ ‖F‖ = ‖φ‖ ∧
    ∀ ψ E, (ψ, E) ∈ Ps ν g n → ⟪ψ, φ⟫ = ⟪E, F⟫ := by
  obtain ⟨φ', a1, a2, a3⟩ := h
  have mF := measurable_hatR g a1
  have nF : ∫⁻ x, ENNReal.ofReal |n.pb (hatR g φ') x| ^ 2 < ⊤ := by
    rw [n.nsq_pb, ← nsq_hatR ν hg a1 a2]
    exact (nsq_W ν (memLp_ae a3) g).trans_lt ENNReal.ofReal_lt_top
  have L := memLp_of_nsq (n.measurable_pb mF) nF
  have e := L.coeFn_toLp
  refine ⟨L.toLp _, ⟨φ', hatR g φ', ⟨a1, a2, mF, hatR_inv g a2, (ind_hatR hg φ').symm⟩, a3, e⟩, ?_, ?_⟩
  · have : ‖L.toLp _‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [norm_ae e, norm_ae a3]
      simp only [sq]
      rw [n.inn_pb, inner_hatR ν hg a1 a1 a2 a2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  · rintro ψ E ⟨ψ', E', ⟨b1, b2, b3, b4, b5⟩, b6, b7⟩
    rw [inner_ae b6 a3, inner_ae b7 e, n.inn_pb, inner_hatR ν hg b1 a1 b2 a2, b5]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases h : z ∈ chX m g
    · simp only [Set.indicator_of_mem h]
    · simp only [hatR_zero g φ' h, mul_zero]

/-- Every invariant function of the model has a lift. -/
theorem Ps_lift {G : XX m → ℝ} (hG : Measurable G) (hGi : Inv G) (h2 : MemLp G 2 (volume : Measure (XX m))) :
    ∃ φ ∈ Vs m ν, (φ, h2.toLp G) ∈ Ps ν g n := by
  obtain ⟨F, f1, f2, f3⟩ := n.pb_surj G hG hGi
  obtain ⟨φ', a, b, c⟩ := lift_chart hg f1 f2
  have L : MemLp φ' 2 (hp ν (Edge m)) := memLp_W ν (g := g) a (by
    change ∫⁻ U, ENNReal.ofReal |φ' U| ^ 2 ∂hp ν (Edge m) < ⊤
    rw [nsq_hatR ν hg a b, c]
    refine (nsq_indicator_le g F).trans_lt ?_
    rw [← n.nsq_pb, f3, nsq_of_memLp h2]; exact ENNReal.ofReal_lt_top)
  have R : Rel g n φ' F := ⟨a, b, f1, f2, c⟩
  exact ⟨L.toLp φ', ⟨φ', a, b, L.coeFn_toLp⟩, ⟨φ', F, R, L.coeFn_toLp, by rw [f3]; exact h2.coeFn_toLp⟩⟩

/-- Positive functions have a nonnegative overlap with lifts of positive functions. -/
theorem Ps_pos {ψ : HW m ν} {E : HJ (Chord m × Fin 3)} (h : (ψ, E) ∈ Ps ν g n) (hE : ∀ᵐ x, 0 ≤ E x)
    {Ω : HW m ν} {Ω' : (Edge m → SU2) → ℝ} (h1 : Measurable Ω') (h2 : Gi Ω') (h3 : Ω =ᵐ[hp ν (Edge m)] Ω')
    (h4 : ∀ U, 0 ≤ Ω' U) : 0 ≤ ⟪ψ, Ω⟫ := by
  obtain ⟨ψ', E', ⟨b1, b2, b3, b4, b5⟩, b6, b7⟩ := h
  have e : ∫ z, hatR g ψ' z * hatR g Ω' z = ∫ z, E' z * hatR g Ω' z := by
    rw [b5]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases h : z ∈ chX m g
    · simp only [Set.indicator_of_mem h]
    · simp only [hatR_zero g Ω' h, mul_zero]
  rw [inner_ae b6 h3, inner_hatR ν hg b1 h1 b2 h2, e, ← n.inn_pb]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hE, b7] with x a b
  rw [b] at a
  refine mul_nonneg a (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg ?_ (h4 _)))
  exact prod_nonneg fun _ _ => hdR_nonneg hg _

end

/-- Closeness on the unit ball is closeness. -/
theorem cl_of_ball {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {T : H →L[ℝ] H} {B : K →L[ℝ] K →L[ℝ] ℝ} {P : Submodule ℝ (H × K)} {ε : ℝ}
    (c1 : ∀ φ F, (φ, F) ∈ P → ‖F‖ ≤ 1 → |⟪T φ, φ⟫ - B F F| ≤ ε) (φ : H) (F : K) (h : (φ, F) ∈ P) :
    |⟪T φ, φ⟫ - B F F| ≤ ε * ‖F‖ ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = ⟪T φ, φ⟫ - B F F := ⟨_, rfl⟩
  have sc : ∀ t : ℝ, |t| * ‖F‖ ≤ 1 → t ^ 2 * |D| ≤ ε := fun t ht => by
    have := c1 (t • φ) (t • F) (P.smul_mem t h) (by rw [norm_smul]; exact ht)
    have e : ⟪T (t • φ), t • φ⟫ - B (t • F) (t • F) = t ^ 2 * D := by
      rw [hD, map_smul, map_smul, map_smul, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
        smul_eq_mul, smul_eq_mul]; ring
    rwa [e, abs_mul, abs_of_nonneg (sq_nonneg t)] at this
  rw [← hD]
  by_cases h0 : ‖F‖ = 0
  · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    by_contra hn
    have hp := not_le.1 hn
    have e0 : 0 ≤ ε := by simpa using sc 0 (by simp)
    have := sc (√((ε + 1) / |D|)) (by rw [h0, mul_zero]; exact zero_le_one)
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp.ne'] at this
    linarith
  · have hp : 0 < ‖F‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have := sc ‖F‖⁻¹ (by rw [abs_of_pos (inv_pos.2 hp), inv_mul_cancel₀ hp.ne'])
    rwa [inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm] at this

/-- The pair. -/
theorem exists_pair {g : ℝ} (hg : 0 < g) (hc : 0 < cb g) (n : NC m) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal |(WK m g p).toReal - GR m p|) ≤ ENNReal.ofReal (ε * Lam m)) :
    ∃ (T : HW m ν →L[ℝ] HW m ν) (B : HJ (Chord m × Fin 3) →L[ℝ] HJ (Chord m × Fin 3) →L[ℝ] ℝ),
      Pair T B (Vs m ν) (Ps ν g n) ε ∧ IsCompactOperator T ∧
      (∀ f : HW m ν, T f =ᵐ[hp ν (Edge m)] fun U => (Lam m)⁻¹ * ∫ V, kA ν g U V * f V ∂hp ν (Edge m)) ∧
      (∀ F E, B F E = (Lam m)⁻¹ * BJ (rJ n.μ) F E) := by
  have hL := Lam_pos hm
  obtain ⟨T0, c, s, ae⟩ := (KA ν m hc).exists_T (hp ν (Edge m))
  obtain ⟨B0, hB0⟩ := exists_BL (r := rJ n.μ) n.rpos
  have aeT : ∀ f : HW m ν, ((Lam m)⁻¹ • T0) f =ᵐ[hp ν (Edge m)]
      fun U => (Lam m)⁻¹ * ∫ V, kA ν g U V * f V ∂hp ν (Edge m) := fun f => by
    filter_upwards [ae f, Lp.coeFn_smul (Lam m)⁻¹ (T0 f)] with U x y
    rw [_root_.smul_apply, y, Pi.smul_apply, x, smul_eq_mul]; rfl
  have eB : ∀ F E, ((Lam m)⁻¹ • B0) F E = (Lam m)⁻¹ * BJ (rJ n.μ) F E := fun F E => by
    rw [_root_.smul_apply, _root_.smul_apply, hB0, smul_eq_mul]
  refine ⟨(Lam m)⁻¹ • T0, (Lam m)⁻¹ • B0, ⟨fun x y => ?_, fun x y => ?_, fun f => ?_, Ps_ex ν hg n, ?_, hε⟩,
    by exact c.smul (Lam m)⁻¹, aeT, eB⟩
  · rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, s]
  · rw [eB, eB, BJ_symm]
  · refine ⟨_, ?_, fun h U => ?_, aeT f⟩
    · exact (((KA ν m hc).cont_int (hp ν (Edge m)) f).const_mul _).measurable
    · simp only [kA_inv ν hc]
  -- closeness of the forms
  have c1 : ∀ φ F, (φ, F) ∈ Ps ν g n → ‖F‖ ≤ 1 →
      |⟪((Lam m)⁻¹ • T0) φ, φ⟫ - ((Lam m)⁻¹ • B0) F F| ≤ ε := by
    rintro φ F ⟨φ', F', ⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ h1
    have n1 : ∫⁻ z, ENNReal.ofReal |F' z| ^ 2 ≤ 1 := by
      have L := memLp_ae a7
      rw [← n.nsq_pb, nsq_of_memLp L, ← norm_ae a7, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) h1)
    have L := memLp_ae a6
    have q := (forms_close ν hm hg a3 n1 a1 a2 a5).trans hM
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity), q_A ν hc a1 a2 L,
      ← n.q_pb hm a3 n1] at q
    have e1 : ⟪T0 φ, φ⟫ = ∫ p, φ' p.1 * (KA ν m hc).k p.1 p.2 * φ' p.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m)) := by
      rw [(KA ν m hc).form_eq (hp ν (Edge m)) ae]
      have q1 : ∀ᵐ p ∂(hp ν (Edge m)).prod (hp ν (Edge m)), φ p.1 = φ' p.1 :=
        Measure.quasiMeasurePreserving_fst.ae a6
      have q2 : ∀ᵐ p ∂(hp ν (Edge m)).prod (hp ν (Edge m)), φ p.2 = φ' p.2 :=
        Measure.quasiMeasurePreserving_snd.ae a6
      refine integral_congr_ae ?_
      filter_upwards [q1, q2] with p a b
      rw [a, b]
    rw [← e1] at q
    rw [eB, BJ_congr a7 a7, _root_.smul_apply, real_inner_smul_left, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL]
    linarith
  exact cl_of_ball c1

end P4
