import P4Uniform.Perron
import P4Uniform.GapFormula

/-!
# The min-max levels of the Wilson transfer are its two largest eigenvalues

The kernel is averaged over gauge transformations on both sides; the averaged kernel is continuous,
symmetric, positive and has the same action on gauge-invariant functions. Formula (2) follows for the
two largest eigenvalues.
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4

set_option linter.unusedSectionVars false

variable {m : ℕ}

/-! ### The kernel -/

/-- The transfer kernel as a real function. -/
noncomputable def kR (g : ℝ) (U V : Edge m → SU2) : ℝ := (ker (kS g) (wS g) U V).toReal

theorem kR_eq {g : ℝ} (hc : 0 < cb g) (U V : Edge m → SU2) : kR g U V
    = Real.exp (-(1 / 2 * ∑ f, vS (face U f)) / g ^ 2) * (∏ e, (lw g (V e * (U e)⁻¹) / cb g))
      * Real.exp (-(1 / 2 * ∑ f, vS (face V f)) / g ^ 2) := by
  unfold kR ker wS kS
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 2
  exact prod_congr rfl fun e _ => ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hc.le)

theorem continuous_vS : Continuous vS := continuous_const.sub (continuous_re.comp continuous_subtype_val)

theorem continuous_lw (g : ℝ) : Continuous (lw g) := by
  have : lw g = fun U => Real.exp (-(vS U / g ^ 2)) := rfl
  rw [this]; exact Real.continuous_exp.comp ((continuous_vS.div_const _).neg)

theorem continuous_face (f : Face m) : Continuous fun U : Edge m → SU2 => face U f := by
  unfold face; fun_prop

theorem vS_inv (x : SU2) : vS x⁻¹ = vS x := by unfold vS; rw [coe_inv_star]; simp

theorem act_inv (h : Vx m → SU2) (U : Edge m → SU2) : act h⁻¹ (act h U) = U := by
  rw [act_act, inv_mul_cancel]; funext e; simp [act]

theorem act_inv' (h : Vx m → SU2) (U : Edge m → SU2) : act h (act h⁻¹ U) = U := by
  rw [act_act, mul_inv_cancel]; funext e; simp [act]

theorem kR_act (g : ℝ) (h : Vx m → SU2) (U V : Edge m → SU2) :
    kR g (act h U) (act h V) = kR g U V := by
  unfold kR ker
  rw [wS_inv, wS_inv]
  congr 3
  refine prod_congr rfl fun e _ => ?_
  have : act h V e * (act h U e)⁻¹ = h (src e) * (V e * (U e)⁻¹) * (h (src e))⁻¹ := by
    simp [act, mul_assoc]
  rw [this]
  unfold kS lw
  have := vS_conj (h (src e)) (V e * (U e)⁻¹)
  unfold vS at this
  rw [this]

/-- The kernel as a continuous symmetric positive kernel. -/
noncomputable def KW (m : ℕ) {g : ℝ} (hc : 0 < cb g) : CK (Edge m → SU2) where
  k := kR g
  cont := by
    simp only [kR_eq hc]
    have a : ∀ f : Face m, Continuous fun U : Edge m → SU2 => vS (face U f) := fun f =>
      continuous_vS.comp (continuous_face f)
    have b : ∀ e : Edge m, Continuous fun p : (Edge m → SU2) × (Edge m → SU2) =>
        lw g (p.2 e * (p.1 e)⁻¹) := fun e => (continuous_lw g).comp (by fun_prop)
    have c : Continuous fun U : Edge m → SU2 => Real.exp (-(1 / 2 * ∑ f, vS (face U f)) / g ^ 2) := by
      fun_prop
    exact ((c.comp continuous_fst).mul (continuous_finsetProd _ fun e _ => (b e).div_const _)).mul
      (c.comp continuous_snd)
  symm U V := by
    rw [kR_eq hc, kR_eq hc, mul_right_comm, mul_comm (Real.exp _) (Real.exp _), mul_right_comm]
    congr 2
    refine prod_congr rfl fun e _ => ?_
    have : V e * (U e)⁻¹ = (U e * (V e)⁻¹)⁻¹ := by simp
    rw [this]; unfold lw
    have := vS_inv (U e * (V e)⁻¹)
    unfold vS at this
    rw [this]
  pos U V := by
    rw [kR_eq hc]
    exact mul_pos (mul_pos (Real.exp_pos _) (prod_pos fun e _ => div_pos (Real.exp_pos _) hc))
      (Real.exp_pos _)

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem continuous_act : Continuous fun q : (Vx m → SU2) × (Edge m → SU2) => act q.1 q.2 := by
  unfold act; fun_prop

theorem cont_kR {g : ℝ} (hc : 0 < cb g) :
    Continuous fun p : (Edge m → SU2) × (Edge m → SU2) => kR g p.1 p.2 := (KW m hc).cont

theorem kR_symm {g : ℝ} (hc : 0 < cb g) (U V : Edge m → SU2) : kR g U V = kR g V U := (KW m hc).symm U V

theorem kR_pos {g : ℝ} (hc : 0 < cb g) (U V : Edge m → SU2) : 0 < kR g U V := (KW m hc).pos U V

theorem QW_q (g : ℝ) (φ : (Edge m → SU2) → ℝ) : (QW m ν g).q φ
    = ∫ x, φ x.1 * kR g x.1 x.2 * φ x.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m)) := rfl

section avg
attribute [local irreducible] kR act

/-- The averaged kernel. -/
noncomputable def kA (g : ℝ) (U V : Edge m → SU2) : ℝ :=
  ∫ q, kR g (act q.1 U) (act q.2 V) ∂(hp ν (Vx m)).prod (hp ν (Vx m))

theorem cont_kA_int {g : ℝ} (hc : 0 < cb g) : Continuous
    fun x : ((Edge m → SU2) × (Edge m → SU2)) × ((Vx m → SU2) × (Vx m → SU2)) =>
      kR g (act x.2.1 x.1.1) (act x.2.2 x.1.2) := by
  have a1 := (continuous_act (m := m)).comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.comp continuous_fst) : Continuous
      fun x : ((Edge m → SU2) × (Edge m → SU2)) × ((Vx m → SU2) × (Vx m → SU2)) => (x.2.1, x.1.1))
  have a2 := (continuous_act (m := m)).comp ((continuous_snd.comp continuous_snd).prodMk
    (continuous_snd.comp continuous_fst) : Continuous
      fun x : ((Edge m → SU2) × (Edge m → SU2)) × ((Vx m → SU2) × (Vx m → SU2)) => (x.2.2, x.1.2))
  exact (cont_kR hc).comp (a1.prodMk a2)

/-- For fixed links the integrand is continuous. -/
theorem cont_q {g : ℝ} (hc : 0 < cb g) (U V : Edge m → SU2) : Continuous
    fun q : (Vx m → SU2) × (Vx m → SU2) => kR g (act q.1 U) (act q.2 V) :=
  (cont_kA_int hc).comp (Continuous.prodMk_right (U, V))

theorem integrable_cont {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {f : Y → ℝ}
    (hf : Continuous f) : Integrable f μ := (memLp_cont μ hf).integrable one_le_two

theorem kA_cont {g : ℝ} (hc : 0 < cb g) :
    Continuous fun p : (Edge m → SU2) × (Edge m → SU2) => kA ν g p.1 p.2 := by
  have := continuous_parametric_integral_of_continuous
    (μ := (hp ν (Vx m)).prod (hp ν (Vx m)))
    (f := fun (p : (Edge m → SU2) × (Edge m → SU2)) (q : (Vx m → SU2) × (Vx m → SU2)) =>
      kR g (act q.1 p.1) (act q.2 p.2)) (cont_kA_int hc) isCompact_univ
  simp only [Measure.restrict_univ] at this
  exact this

theorem kA_symm {g : ℝ} (hc : 0 < cb g) (U V : Edge m → SU2) : kA ν g U V = kA ν g V U := by
  unfold kA
  rw [← integral_prod_swap]
  exact integral_congr_ae (.of_forall fun q => kR_symm hc _ _)

theorem kA_pos {g : ℝ} (hc : 0 < cb g) (U V : Edge m → SU2) : 0 < kA ν g U V := by
  have hp' : ∀ q : (Vx m → SU2) × (Vx m → SU2), 0 < kR g (act q.1 U) (act q.2 V) := fun q => kR_pos hc _ _
  unfold kA
  refine (integral_pos_iff_support_of_nonneg (fun q => (hp' q).le) (integrable_cont _ (cont_q hc U V))).2 ?_
  rw [show Function.support (fun q : (Vx m → SU2) × (Vx m → SU2) => kR g (act q.1 U) (act q.2 V))
    = Set.univ from Set.eq_univ_of_forall fun q => (hp' q).ne']
  simp

/-- The averaged kernel is continuous, symmetric and positive. -/
noncomputable def KA (m : ℕ) {g : ℝ} (hc : 0 < cb g) : CK (Edge m → SU2) :=
  ⟨kA ν g, kA_cont ν hc, kA_symm ν hc, kA_pos ν hc⟩

theorem kA_inv {g : ℝ} (hc : 0 < cb g) (a : Vx m → SU2) (U V : Edge m → SU2) :
    kA ν g (act a U) V = kA ν g U V := by
  haveI := haar_right ν
  have m1 : MeasurePreserving (fun h : Vx m → SU2 => h * a) (hp ν (Vx m)) (hp ν (Vx m)) := by
    have e : (fun h : Vx m → SU2 => h * a) = fun h i => (1 : Vx m → SU2) i * h i * a i := by
      funext h i; simp
    rw [e]; exact mp_pi ν 1 a
  have m2 := m1.prod (MeasurePreserving.id (hp ν (Vx m)))
  have h := integral_map (μ := (hp ν (Vx m)).prod (hp ν (Vx m))) m2.measurable.aemeasurable
    (f := fun q : (Vx m → SU2) × (Vx m → SU2) => kR g (act q.1 U) (act q.2 V))
    (cont_q hc U V).aestronglyMeasurable
  rw [m2.map_eq] at h
  unfold kA
  rw [h]
  exact integral_congr_ae (.of_forall fun q => by simp only [act_act, Prod.map, id])

/-- Change of variables by a gauge transformation. -/
theorem integral_act (h : Vx m → SU2) {f : (Edge m → SU2) → ℝ} (hf : Measurable f) :
    ∫ U, f (act h U) ∂hp ν (Edge m) = ∫ U, f U ∂hp ν (Edge m) := by
  haveI := haar_right ν
  conv_rhs => rw [← (mp_act ν h).map_eq]
  rw [integral_map (mp_act ν h).measurable.aemeasurable hf.aestronglyMeasurable]

/-- The two kernels agree on gauge-invariant functions. -/
theorem kA_apply {g : ℝ} (hc : 0 < cb g) {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ)
    (hφi : ∀ h U, φ (act h U) = φ U) (h2 : MemLp φ 2 (hp ν (Edge m))) (U : Edge m → SU2) :
    ∫ V, kA ν g U V * φ V ∂hp ν (Edge m) = ∫ V, kR g U V * φ V ∂hp ν (Edge m) := by
  have c := (cont_kA_int (m := m) hc).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd :
    Continuous fun x : (Edge m → SU2) × ((Vx m → SU2) × (Vx m → SU2)) => ((U, x.1), x.2))
  have i : Integrable (fun x : (Edge m → SU2) × ((Vx m → SU2) × (Vx m → SU2)) =>
      kR g (act x.2.1 U) (act x.2.2 x.1) * φ x.1)
      ((hp ν (Edge m)).prod ((hp ν (Vx m)).prod (hp ν (Vx m)))) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    exact ((h2.integrable one_le_two).comp_fst _).bdd_mul c.aestronglyMeasurable
      (.of_forall fun p => hC p trivial)
  have kv : ∀ W : Edge m → SU2, Measurable fun V => kR g W V := fun W =>
    ((cont_kR hc).comp (Continuous.prodMk_right W)).measurable
  have e1 : ∀ V, kA ν g U V * φ V = ∫ q, kR g (act q.1 U) (act q.2 V) * φ V
      ∂(hp ν (Vx m)).prod (hp ν (Vx m)) := fun V => (integral_mul_const _ _).symm
  simp only [e1]
  rw [integral_integral_swap i]
  have e2 : ∀ q : (Vx m → SU2) × (Vx m → SU2),
      ∫ V, kR g (act q.1 U) (act q.2 V) * φ V ∂hp ν (Edge m)
        = ∫ V, kR g U V * φ V ∂hp ν (Edge m) := by
    intro q
    have a := integral_act ν q.2 (f := fun V => kR g (act q.1 U) V * φ V) ((kv _).mul hφ)
    have b := integral_act ν q.1 (f := fun V => kR g (act q.1 U) V * φ V) ((kv _).mul hφ)
    simp only [hφi, kR_act] at a b
    rw [a, ← b]
  simp only [e2]
  simp

end avg

/-! ### Norms and forms -/

theorem nsq_W {φ : (Edge m → SU2) → ℝ} (h : MemLp φ 2 (hp ν (Edge m))) (g : ℝ) :
    (QW m ν g).nsq φ = ENNReal.ofReal (∫ U, φ U ^ 2 ∂hp ν (Edge m)) := by
  change ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) = _
  simp only [ofReal_abs_sq]
  rw [ofReal_integral_eq_lintegral_ofReal h.integrable_sq (.of_forall fun x => sq_nonneg _)]

theorem memLp_W {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ) {g : ℝ} (h : (QW m ν g).nsq φ < ⊤) :
    MemLp φ 2 (hp ν (Edge m)) := by
  rw [memLp_two_iff_integrable_sq hφ.aestronglyMeasurable]
  refine ⟨(hφ.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
  have : ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) < ⊤ := h
  simpa only [ofReal_abs_sq] using this

theorem q_W {g : ℝ} (hc : 0 < cb g) {φ : (Edge m → SU2) → ℝ} (h2 : MemLp φ 2 (hp ν (Edge m))) :
    (QW m ν g).q φ = ∫ U, φ U * ∫ V, kR g U V * φ V ∂hp ν (Edge m) ∂hp ν (Edge m) := by
  have i : Integrable (fun x : (Edge m → SU2) × (Edge m → SU2) => φ x.1 * kR g x.1 x.2 * φ x.2)
    ((hp ν (Edge m)).prod (hp ν (Edge m))) := (KW m hc).integrable_form (hp ν (Edge m)) h2 h2
  rw [QW_q, integral_prod _ i]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [mul_assoc]
  exact integral_const_mul _ _

theorem q_A {g : ℝ} (hc : 0 < cb g) {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ)
    (hφi : ∀ h U, φ (act h U) = φ U) (h2 : MemLp φ 2 (hp ν (Edge m))) :
    (QW m ν g).q φ = ∫ p, φ p.1 * (KA ν m hc).k p.1 p.2 * φ p.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m)) := by
  rw [q_W ν hc h2, integral_prod _ ((KA ν m hc).integrable_form (hp ν (Edge m)) h2 h2)]
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [← kA_apply ν hc hφ hφi h2, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun V => (mul_assoc _ _ _).symm)

/-! ### Eigenfunctions -/

/-- `φ` is a gauge-invariant square-integrable eigenfunction of the Wilson transfer, not almost everywhere
zero, with eigenvalue `l`. -/
def Eig (m : ℕ) (ν : Measure SU2) (g l : ℝ) (φ : (Edge m → SU2) → ℝ) : Prop :=
  Measurable φ ∧ (∀ h U, φ (act h U) = φ U) ∧
    ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂Measure.pi (fun _ : Edge m => ν) < ⊤ ∧
    ¬ (∀ᵐ U ∂Measure.pi (fun _ : Edge m => ν), φ U = 0) ∧
    ∀ᵐ U ∂Measure.pi (fun _ : Edge m => ν),
      ∫ V, (ker (kS g) (wS g) U V).toReal * φ V ∂Measure.pi (fun _ : Edge m => ν) = l * φ U

theorem sq_pos_of_ne {φ : (Edge m → SU2) → ℝ} (h2 : MemLp φ 2 (hp ν (Edge m)))
    (h : ¬ ∀ᵐ U ∂hp ν (Edge m), φ U = 0) : 0 < ∫ U, φ U ^ 2 ∂hp ν (Edge m) := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => h ?_
  have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h2.integrable_sq).1 h0.symm
  filter_upwards [this] with U hU
  exact pow_eq_zero_iff two_ne_zero |>.1 hU

/-- **The two largest eigenvalues are the min-max levels.** For every `m` and `g > 0`: the first level is a
simple eigenvalue with a positive gauge-invariant eigenfunction, the second level is strictly smaller,
every other eigenvalue on gauge-invariant functions is at most the second level, and the second level is an
eigenvalue when it is positive. -/
theorem wilson_spectrum {g : ℝ} (hg : 0 < g) :
    (QW m ν g).sec < (QW m ν g).top ∧
    (∃ Ω, Eig m ν g (QW m ν g).top Ω ∧ (∀ U, 0 < Ω U) ∧
      ∀ φ, Eig m ν g (QW m ν g).top φ → ∃ c : ℝ, ∀ᵐ U ∂hp ν (Edge m), φ U = c * Ω U) ∧
    (∀ l φ, Eig m ν g l φ → l = (QW m ν g).top ∨ l ≤ (QW m ν g).sec) ∧
    (0 < (QW m ν g).sec → ∃ Ψ, Eig m ν g (QW m ν g).sec Ψ) := by
  have hc : 0 < cb g := cb_pos ν hg
  obtain ⟨Ω, l, s, Ωc, Ωp, Ωn, s0, sl, ΩT, b1, b2, un, ex⟩ := (KA ν m hc).perron (hp ν (Edge m))
  have hl : 0 < l := s0.trans_lt sl
  have inv : ∀ {f : (Edge m → SU2) → ℝ} {t : ℝ}, t ≠ 0 →
      (∀ U, ∫ V, (KA ν m hc).k U V * f V ∂hp ν (Edge m) = t * f U) → ∀ h U, f (act h U) = f U := by
    intro f t ht hf h U
    refine mul_left_cancel₀ ht ?_
    rw [← hf, ← hf]
    exact integral_congr_ae (.of_forall fun V => by
      change kA ν g (act h U) V * f V = kA ν g U V * f V; rw [kA_inv ν hc])
  have Ωi := inv hl.ne' ΩT
  have Ω2 := memLp_cont (hp ν (Edge m)) Ωc
  have ΩR : ∀ U, ∫ V, kR g U V * Ω V ∂hp ν (Edge m) = l * Ω U := fun U => by
    rw [← kA_apply ν hc Ωc.measurable Ωi Ω2]; exact ΩT U
  -- bounds for admissible functions
  have le1 : ∀ f, (QW m ν g).adm f → (QW m ν g).nsq f ≤ 1 →
      MemLp f 2 (hp ν (Edge m)) ∧ ∫ U, f U ^ 2 ∂hp ν (Edge m) ≤ 1 := by
    intro f hf hn
    have h2 := memLp_W ν hf.1 (lt_of_le_of_lt hn ENNReal.one_lt_top)
    refine ⟨h2, ?_⟩
    rw [nsq_W ν h2] at hn
    simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).1 hn
  have top : (QW m ν g).top = l := by
    have mem : ∀ f, (QW m ν g).adm f → (QW m ν g).nsq f ≤ 1 → (QW m ν g).q f ≤ l := by
      intro f hf hn
      obtain ⟨h2, h1⟩ := le1 f hf hn
      rw [q_A ν hc hf.1 hf.2 h2]
      exact (b1 f h2).trans (mul_le_of_le_one_right hl.le h1)
    refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ ⟨hl.le, mem⟩) (le_csInf ⟨l, hl.le, mem⟩ fun c hc' => ?_)
    have := hc'.2 Ω ⟨Ωc.measurable, Ωi⟩ (by rw [nsq_W ν Ω2, Ωn, ENNReal.ofReal_one])
    rw [q_W ν hc Ω2] at this
    simp only [ΩR] at this
    have e : ∫ U, Ω U * (l * Ω U) ∂hp ν (Edge m) = l := by
      calc _ = ∫ U, l * Ω U ^ 2 ∂hp ν (Edge m) := integral_congr_ae (.of_forall fun U => by dsimp only; ring)
        _ = l := by rw [integral_const_mul, Ωn, mul_one]
    rwa [e] at this
  have secmem : ∃ ω, (QW m ν g).adm ω ∧ (QW m ν g).nsq ω < ⊤ ∧ (QW m ν g).Bd ω s := by
    refine ⟨Ω, ⟨Ωc.measurable, Ωi⟩, by rw [nsq_W ν Ω2]; exact ENNReal.ofReal_lt_top, s0, fun f hf hn ho => ?_⟩
    obtain ⟨h2, h1⟩ := le1 f hf hn
    rw [q_A ν hc hf.1 hf.2 h2]
    exact (b2 f h2 ho).trans (mul_le_of_le_one_right s0 h1)
  have sec : (QW m ν g).sec = s := by
    refine le_antisymm (csInf_le ⟨0, fun _ h => by obtain ⟨_, _, _, h, _⟩ := h; exact h⟩ secmem)
      (le_csInf ⟨s, secmem⟩ fun c hc' => ?_)
    obtain ⟨ω, hω, hn, hB⟩ := hc'
    rcases s0.eq_or_lt with h | hs
    · rw [← h]; exact hB.1
    obtain ⟨Ψ, Ψc, Ψn, Ψo, ΨT⟩ := ex hs
    have Ψi := inv hs.ne' ΨT
    have Ψ2 := memLp_cont (hp ν (Edge m)) Ψc
    have ΨR : ∀ U, ∫ V, kR g U V * Ψ V ∂hp ν (Edge m) = s * Ψ U := fun U => by
      rw [← kA_apply ν hc Ψc.measurable Ψi Ψ2]; exact ΨT U
    have W := memLp_W ν hω.1 hn
    have comb : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
        a * (∫ U, Ω U * ω U ∂hp ν (Edge m)) + b * (∫ U, Ψ U * ω U ∂hp ν (Edge m)) = 0 → s ≤ c := by
      intro a b hab ho
      obtain ⟨f, hf⟩ : ∃ f : (Edge m → SU2) → ℝ, f = fun U => a * Ω U + b * Ψ U := ⟨_, rfl⟩
      have fc : Continuous f := by rw [hf]; fun_prop
      have f2 := memLp_cont (hp ν (Edge m)) fc
      have i1 : Integrable (fun U => Ω U ^ 2) (hp ν (Edge m)) := integrable_cont _ (Ωc.pow 2)
      have i2 : Integrable (fun U => Ψ U ^ 2) (hp ν (Edge m)) := integrable_cont _ (Ψc.pow 2)
      have i3 : Integrable (fun U => Ψ U * Ω U) (hp ν (Edge m)) := integrable_cont _ (Ψc.mul Ωc)
      have quad : ∀ x y z : ℝ, ∫ U, (x * Ω U ^ 2 + y * Ψ U ^ 2 + z * (Ψ U * Ω U)) ∂hp ν (Edge m) = x + y := by
        intro x y z
        have s1 := integral_add ((i1.const_mul x).add (i2.const_mul y)) (i3.const_mul z)
        have s2 := integral_add (i1.const_mul x) (i2.const_mul y)
        simp only [Pi.add_apply] at s1 s2
        rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, Ωn, Ψn, Ψo]; ring
      have n1 : ∫ U, f U ^ 2 ∂hp ν (Edge m) = 1 := by
        rw [← hab, ← quad (a ^ 2) (b ^ 2) (2 * a * b)]
        exact integral_congr_ae (.of_forall fun U => by simp only [hf]; ring)
      have Tf : ∀ U, ∫ V, kR g U V * f V ∂hp ν (Edge m) = a * (l * Ω U) + b * (s * Ψ U) := by
        intro U
        have j1 : Integrable (fun V => kR g U V * Ω V) (hp ν (Edge m)) :=
          (KW m hc).int_row (hp ν (Edge m)) U Ω2
        have j2 : Integrable (fun V => kR g U V * Ψ V) (hp ν (Edge m)) :=
          (KW m hc).int_row (hp ν (Edge m)) U Ψ2
        rw [← ΩR, ← ΨR, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (j1.const_mul a) (j2.const_mul b)]
        exact integral_congr_ae (.of_forall fun V => by
          simp only [hf]; ring)
      have q : (QW m ν g).q f = l * a ^ 2 + s * b ^ 2 := by
        rw [q_W ν hc f2]
        simp only [Tf]
        rw [← quad (l * a ^ 2) (s * b ^ 2) (a * b * (l + s))]
        exact integral_congr_ae (.of_forall fun U => by simp only [hf]; ring)
      have := hB.2 f ⟨fc.measurable, fun h U => by simp only [hf, Ωi, Ψi]⟩
        (by rw [nsq_W ν f2, n1, ENNReal.ofReal_one]) (by
          change ∫ U, f U * ω U ∂hp ν (Edge m) = 0
          have j1 : Integrable (fun U => Ω U * ω U) (hp ν (Edge m)) := Ω2.integrable_mul W
          have j2 : Integrable (fun U => Ψ U * ω U) (hp ν (Edge m)) := Ψ2.integrable_mul W
          rw [← ho, ← integral_const_mul, ← integral_const_mul,
            ← integral_add (j1.const_mul a) (j2.const_mul b)]
          exact integral_congr_ae (.of_forall fun U => by simp only [hf]; ring))
      rw [q] at this
      nlinarith [mul_nonneg (sub_nonneg.2 sl.le) (sq_nonneg a)]
    obtain ⟨x, hx⟩ : ∃ x, x = ∫ U, Ω U * ω U ∂hp ν (Edge m) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = ∫ U, Ψ U * ω U ∂hp ν (Edge m) := ⟨_, rfl⟩
    rw [← hx, ← hy] at comb
    by_cases h0 : x ^ 2 + y ^ 2 = 0
    · have : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact comb 1 0 (by norm_num) (by rw [this]; ring)
    · have hp0 : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hr := Real.sqrt_pos.2 hp0
      have hr2 := Real.sq_sqrt hp0.le
      refine comb (-y / √(x ^ 2 + y ^ 2)) (x / √(x ^ 2 + y ^ 2)) ?_ ?_
      · rw [div_pow, div_pow, hr2]; field_simp; ring
      · field_simp; ring
  have uΩ : ¬ ∀ᵐ U ∂hp ν (Edge m), Ω U = 0 := fun h => by
    obtain ⟨U, hU⟩ := h.exists; exact (Ωp U).ne' hU
  rw [top, sec]
  refine ⟨sl, ⟨Ω, ⟨Ωc.measurable, Ωi, ?_, uΩ, .of_forall ΩR⟩, Ωp, ?_⟩, ?_, ?_⟩
  · exact (nsq_W ν Ω2 g).trans_lt ENNReal.ofReal_lt_top
  · rintro φ ⟨hφ, hφi, hn, -, he⟩
    have h2 := memLp_W ν (g := g) hφ hn
    refine ⟨_, un φ h2 ?_⟩
    filter_upwards [he] with U hU
    rw [← hU]; exact kA_apply ν hc hφ hφi h2 U
  · rintro t φ ⟨hφ, hφi, hn, h0, he⟩
    have h2 := memLp_W ν (g := g) hφ hn
    by_cases ht : t = l
    · exact Or.inl ht
    right
    have eA : ∀ᵐ U ∂hp ν (Edge m), ∫ V, (KA ν m hc).k U V * φ V ∂hp ν (Edge m) = t * φ U := by
      filter_upwards [he] with U hU
      rw [← hU]; exact kA_apply ν hc hφ hφi h2 U
    have o : ∫ U, φ U * Ω U ∂hp ν (Edge m) = 0 := by
      have i1 := (KA ν m hc).integrable_form (hp ν (Edge m)) h2 Ω2
      have a1 : ∫ p, φ p.1 * (KA ν m hc).k p.1 p.2 * Ω p.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m))
          = l * ∫ U, φ U * Ω U ∂hp ν (Edge m) := by
        rw [integral_prod _ i1, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun U => ?_)
        simp only [mul_assoc]
        rw [integral_const_mul, ΩT]; ring
      have a2 : ∫ p, φ p.1 * (KA ν m hc).k p.1 p.2 * Ω p.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m))
          = t * ∫ U, φ U * Ω U ∂hp ν (Edge m) := by
        rw [integral_prod_symm _ i1, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [eA] with U hU
        rw [← mul_assoc, ← hU, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun V => by dsimp only; rw [(KA ν m hc).symm V U]; ring)
      rw [a1] at a2
      by_contra hne
      exact ht (mul_right_cancel₀ hne a2).symm
    have p := sq_pos_of_ne ν h2 h0
    have b := b2 φ h2 o
    have e : ∫ p, φ p.1 * (KA ν m hc).k p.1 p.2 * φ p.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m))
        = t * ∫ U, φ U ^ 2 ∂hp ν (Edge m) := by
      rw [integral_prod _ ((KA ν m hc).integrable_form (hp ν (Edge m)) h2 h2), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [eA] with U hU
      simp only [mul_assoc]
      rw [integral_const_mul, hU]; ring
    rw [e] at b
    exact le_of_mul_le_mul_right b p
  · intro hs
    obtain ⟨Ψ, Ψc, Ψn, Ψo, ΨT⟩ := ex hs
    have Ψi := inv hs.ne' ΨT
    have Ψ2 := memLp_cont (hp ν (Edge m)) Ψc
    refine ⟨Ψ, Ψc.measurable, Ψi, (nsq_W ν Ψ2 g).trans_lt ENNReal.ofReal_lt_top, fun h => ?_,
      .of_forall fun U => ?_⟩
    · have : ∫ U, Ψ U ^ 2 ∂hp ν (Edge m) = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by filter_upwards [h] with U hU; rw [hU]; norm_num)]
        simp
      rw [Ψn] at this; exact one_ne_zero this
    · exact (kA_apply ν hc Ψc.measurable Ψi Ψ2 U).symm.trans (ΨT U)

/-- **Formula (2) of Theorem 1.** For every `η > 0` there are `M, K` such that for `m ≥ M` and
`β ≥ K m¹⁰` the Wilson transfer on gauge-invariant functions has two largest eigenvalues
`λ₀ > λ₁ > 0`, `λ₀` simple with a positive eigenfunction, every other eigenvalue at most `λ₁`, and
`|-log(λ₁/λ₀) - 4 arsinh(√2 sin(π/(2(m+1))))| ≤ η/m`. -/
theorem formula_two_eig {η : ℝ} (hη : 0 < η) : ∃ M K : ℝ, ∀ m : ℕ, M ≤ m → ∀ β : ℝ,
    K * (m : ℝ) ^ 10 ≤ β → ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν],
    ∃ l₀ l₁ : ℝ, 0 < l₁ ∧ l₁ < l₀ ∧
      (∃ Ω, Eig m ν (√β)⁻¹ l₀ Ω ∧ (∀ U, 0 < Ω U) ∧
        ∀ φ, Eig m ν (√β)⁻¹ l₀ φ → ∃ c : ℝ, ∀ᵐ U ∂Measure.pi (fun _ : Edge m => ν), φ U = c * Ω U) ∧
      (∃ Ψ, Eig m ν (√β)⁻¹ l₁ Ψ) ∧
      (∀ l φ, Eig m ν (√β)⁻¹ l φ → l = l₀ ∨ l ≤ l₁) ∧
      |-Real.log (l₁ / l₀) - 4 * Real.arsinh (√2 * Real.sin (Real.pi / (2 * (m + 1))))| ≤ η / m := by
  obtain ⟨M, K, h⟩ := formula_two hη
  refine ⟨max M 1, max K 1, fun m hm β hβ ν _ _ => ?_⟩
  have m1 : (1 : ℝ) ≤ m := (le_max_right _ _).trans hm
  have hp10 : (0 : ℝ) < (m : ℝ) ^ 10 := by positivity
  have hβ1 : K * (m : ℝ) ^ 10 ≤ β :=
    (mul_le_mul_of_nonneg_right (le_max_left K 1) hp10.le).trans hβ
  have hβ0 : 0 < β :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le one_pos (le_max_right K 1)) hp10) hβ
  obtain ⟨a, -, c⟩ := h m ((le_max_left _ _).trans hm) β hβ1 ν
  obtain ⟨s1, s2, s3, s4⟩ := wilson_spectrum (m := m) ν (inv_pos.2 (Real.sqrt_pos.2 hβ0))
  exact ⟨_, _, a, s1, s2, s4 a, s3, c⟩

end P4
