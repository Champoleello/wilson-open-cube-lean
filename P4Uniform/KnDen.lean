import P4Uniform.ChOrb
import P4Uniform.ChMode

/-!
# Densities of the chart in the coordinates of the modes
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4
variable {m : ℕ} {g A B : ℝ}

theorem log_sqrt {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : (√(1 - x ^ 2))⁻¹ = Real.exp (-(Real.log (1 - x ^ 2)) / 2) ∧
    |-(Real.log (1 - x ^ 2)) / 2| ≤ x ^ 2 := by
  have p : 0 < 1 - x ^ 2 := by nlinarith
  constructor
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg p.le, Real.rpow_def_of_pos p]; congr 1; ring
  · have a := Real.log_le_sub_one_of_pos p
    have b := Real.one_sub_inv_le_log_of_pos p
    have c : (1 - x ^ 2)⁻¹ ≤ 1 + 2 * x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ p]; nlinarith [mul_nonneg (sq_nonneg x) (by nlinarith : (0 : ℝ) ≤ 1 - 2 * x ^ 2)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]

/-- The density is constant up to the exponential of a quadratic quantity. -/
theorem rh_den (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) {ζ : WF m}
    (hζ : ζ ∈ Rg m A B) : ∃ l : ℝ, rh g ζ = ENNReal.ofReal (jg g ^ Fintype.card (Edge m) * Real.exp l) ∧
      |l| ≤ 50000000 * g ^ 2 * T2 ζ := by
  have S := Sm_of hm hg hA hB hs hζ
  obtain ⟨D0, Dl⟩ := (chart_vol hm hg hA hB hs).2.2.1 ζ hζ
  have j0 : 0 < jg g := by unfold jg; positivity
  obtain ⟨x, hx⟩ : ∃ x : Edge m → ℝ, x = fun e => nrm (g • fun c => Pz g ζ (e, c)) := ⟨_, rfl⟩
  have x0 : ∀ e, 0 ≤ x e := fun e => by rw [hx]; exact nrm_nonneg _
  have x1 : ∀ e, x e ≤ 2 * (g * S3 ζ e) := fun e => by rw [hx]; exact (cfg_coe hg S e).2
  have x2 : ∀ e, x e ≤ 1 / 2 := fun e => by linarith [x1 e, S.1 e]
  refine ⟨Real.log (Dj g ζ) + ∑ e, -(Real.log (1 - x e ^ 2)) / 2, ?_, ?_⟩
  · have h : ∀ e, dgi g (fun c => Pz g ζ (e, c)) = ENNReal.ofReal (jg g * Real.exp (-(Real.log (1 - x e ^ 2)) / 2)) := fun e => by
      have xe : nrm (g • fun c => Pz g ζ (e, c)) = x e := by rw [hx]
      unfold dgi di
      rw [xe, if_pos (by linarith [x2 e]), ← ENNReal.ofReal_mul j0.le, (log_sqrt (x0 e) (x2 e)).1]
    unfold rh
    simp only [h]
    rw [← ENNReal.ofReal_prod_of_nonneg fun e _ => by positivity, ← ENNReal.ofReal_mul D0.le, prod_mul_distrib, prod_const, card_univ,
      Real.exp_add, Real.exp_log D0, Real.exp_sum]
    congr 1; ring
  · have a : |∑ e, -(Real.log (1 - x e ^ 2)) / 2| ≤ 72 * g ^ 2 * T2 ζ := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => (log_sqrt (x0 e) (x2 e)).2).trans ?_)
      have : ∀ e, x e ^ 2 ≤ 4 * g ^ 2 * S3 ζ e ^ 2 := fun e =>
        (pow_le_pow_left₀ (x0 e) (x1 e) 2).trans_eq (by ring)
      refine (sum_le_sum fun e _ => this e).trans ?_
      rw [← mul_sum]
      have := mul_le_mul_of_nonneg_left (sum_S3 ζ) (by positivity : 0 ≤ 4 * g ^ 2)
      linarith
    refine (abs_add_le _ _).trans ?_
    have : 0 ≤ g ^ 2 * T2 ζ := mul_nonneg (sq_nonneg g) (T2_nonneg ζ)
    linarith

variable (n : NC m)

/-- Transverse energy in the modes. -/
noncomputable def Qx (x : XX m) : ℝ := ∑ j : Chord m × Fin 3, n.μ j.1 * x j ^ 2

theorem mem_Rg (x : XX m) (y : TY m) : Md n x y ∈ Rg m A B ↔ Qx n x ≤ A ∧ ∑ t, y t ^ 2 ≤ B := by
  change Cl _ ≤ A ∧ Gd _ ≤ B ↔ _
  rw [Cl_Md, Gd_Md]; rfl

theorem T2_Md (hm : 1 ≤ m) (x : XX m) (y : TY m) : T2 (Md n x y) ≤ m ^ 2 * ∑ t, y t ^ 2 + ∑ j, x j ^ 2 := by
  unfold T2
  rw [N2_Md, ← Gd_Md n x y]
  linarith [(tq_bounds hm (Md n x y)).2.1]

/-- The transverse configuration of the modes. -/
noncomputable def sX (g : ℝ) (x : XX m) : Edge m → SU2 := sB g (Md n x 0)

theorem sX_eq (x : XX m) (y : TY m) : sB g (Md n x y) = sX n g x := by
  unfold sX sB; funext e; rw [bq_Md]

theorem cont_Md : Continuous fun p : XX m × TY m => Md n p.1 p.2 := by
  unfold Md
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

theorem measurable_sB : Measurable (sB (m := m) g) := by
  refine measurable_pi_lambda _ fun e => ?_
  have cb : Continuous fun ζ : WF m => bq ζ e := by
    obtain ⟨L, h⟩ := lin_of_line (fun ζ : WF m => bq ζ e) fun ζ h s => bq_line ζ h s e
    exact L.continuous.congr h
  have : Continuous fun ζ : WF m => fun c => co c (g • bq ζ e) := by
    refine continuous_pi fun c => (co_cont c).comp (cb.const_smul g)
  exact measurable_Qs.comp this.measurable

theorem measurable_sX : Measurable (sX n g) :=
  measurable_sB.comp ((cont_Md n).comp (by fun_prop : Continuous fun x : XX m => (x, (0 : TY m)))).measurable

theorem rq_iq (a : SU2) (x : Fin 3 → ℝ) : rq a (iq x) = iq (Ad a x) := by
  ext <;> simp [rq, iq, Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem bq_adv (a : SU2) (x : XX m) (y : TY m) (e : Edge m) : bq (Md n (adv a x) y) e = rq a (bq (Md n x 0) e) := by
  unfold bq
  rw [rq_iq]; congr 1; funext c
  rw [bl_Md, Ad_apply]
  simp only [bl_Md, adv, Ad_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Qx_adv (a : SU2) (x : XX m) : Qx n (adv a x) = Qx n x := by
  unfold Qx; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← mul_sum]
  exact sum_congr rfl fun i _ => by rw [show ∑ c, adv a x (i, c) ^ 2 = ∑ c, x (i, c) ^ 2 from Ad_inner a fun c => x (i, c)]

theorem sq_adv (a : SU2) (x : XX m) : ∑ j, adv a x j ^ 2 = ∑ j, x j ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Ad_inner a fun c => x (i, c)

theorem measurable_Qx : Measurable (Qx n) := by unfold Qx; fun_prop

theorem sX_adv (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hs : 10 ^ 9 * g ^ 2 * m * A ≤ 1) {x : XX m} (hx : Qx n x ≤ A) (a : SU2) :
    sX n g (adv a x) = act (fun _ => a) (sX n g x) := by
  have r : ∀ x, Qx n x ≤ A → Sm g (Md n x 0) := fun x hx => Sm_of hm hg hA (le_refl 0) (by rwa [add_zero]) ((mem_Rg n x 0).2 ⟨hx, by simp⟩)
  exact (sB_rot hg (r x hx) (r _ (by rwa [Qx_adv])) a fun e => bq_adv n a x 0 e).symm

/-- Integrals over the chart in the coordinates of the modes. -/
theorem int_Md {G : WF m → ℝ≥0∞} (hG : Measurable G) : ∫⁻ ζ in Rg m A B, G ζ
    = ∫⁻ x in {x | Qx n x ≤ A}, ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B}, G (Md n x y) := by
  have mR : MeasurableSet (Rg m A B) := Rg_closed.measurableSet
  have mA : MeasurableSet {x | Qx n x ≤ A} := measurableSet_le (measurable_Qx n) measurable_const
  have mB : MeasurableSet {y : TY m | ∑ t, y t ^ 2 ≤ B} := measurableSet_le (by fun_prop) measurable_const
  rw [← (mp_Md n).setLIntegral_comp_preimage mR hG]
  have : (fun p : XX m × TY m => Md n p.1 p.2) ⁻¹' Rg m A B = {x | Qx n x ≤ A} ×ˢ {y : TY m | ∑ t, y t ^ 2 ≤ B} := by
    ext p; exact mem_Rg n p.1 p.2
  have mc : Measurable fun p : XX m × TY m => G (Md n p.1 p.2) := hG.comp (cont_Md n).measurable
  rw [this, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ mc.aemeasurable]

theorem ball_vol {s : ℝ} (hs : 0 < s) : volume {y : TY m | ∑ t, y t ^ 2 ≤ s} ≠ 0 ∧ volume {y : TY m | ∑ t, y t ^ 2 ≤ s} ≠ ⊤ := by
  constructor
  · have op : IsOpen {y : TY m | ∑ t, y t ^ 2 < s} := isOpen_lt (by fun_prop) continuous_const
    exact ne_of_gt (lt_of_lt_of_le (op.measure_pos _ ⟨0, by simpa using hs⟩) (measure_mono fun y (hy : _ < s) => hy.le))
  · refine ne_top_of_le_ne_top ?_ (measure_mono (t := Metric.closedBall 0 (√s)) fun y (hy : _ ≤ s) => ?_)
    · exact (isCompact_closedBall _ _).measure_ne_top
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro t
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((single_le_sum (f := fun t => y t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)).trans hy)

/-- A density may be averaged over a measure-preserving family. -/
theorem avg_gen {X G : Type*} [MeasurableSpace X] [MeasurableSpace G] {μ : Measure X} [SFinite μ] {ν : Measure G} [IsProbabilityMeasure ν]
    {T : G × X → X} (mT : Measurable T) (hT : ∀ a, MeasurePreserving (fun x => T (a, x)) μ μ) {S : Set X} (mS : MeasurableSet S)
    (hS : ∀ a x, T (a, x) ∈ S ↔ x ∈ S) {J f : X → ℝ≥0∞} (mJ : Measurable J) (mf : Measurable f) (hf : ∀ a x, x ∈ S → f (T (a, x)) = f x) :
    ∫⁻ x in S, J x * f x ∂μ = ∫⁻ x in S, (∫⁻ a, J (T (a, x)) ∂ν) * f x ∂μ := by
  have mi : Measurable (S.indicator fun x => J x * f x) := (mJ.mul mf).indicator mS
  have rot : ∀ a, ∫⁻ x in S, J (T (a, x)) * f x ∂μ = ∫⁻ x in S, J x * f x ∂μ := fun a => by
    rw [← lintegral_indicator mS, ← lintegral_indicator mS, ← (hT a).lintegral_comp mi]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem ((hS a x).2 h), Set.indicator_of_mem h, hf a x h]
    · rw [Set.indicator_of_notMem fun h' => h ((hS a x).1 h'), Set.indicator_of_notMem h]
  have mk : ∀ x, Measurable fun a => J (T (a, x)) := fun x => mJ.comp (mT.comp (measurable_id.prodMk measurable_const))
  have e : ∀ x, (∫⁻ a, J (T (a, x)) ∂ν) * f x = ∫⁻ a, J (T (a, x)) * f x ∂ν := fun x => (lintegral_mul_const _ (mk x)).symm
  have mj : Measurable fun q : X × G => J (T (q.2, q.1)) * f q.1 :=
    ((mJ.comp mT).comp (measurable_snd.prodMk measurable_fst)).mul (mf.comp measurable_fst)
  simp only [e]
  have sw := lintegral_lintegral_swap (μ := μ.restrict S) (ν := ν) (f := fun x a => J (T (a, x)) * f x) mj.aemeasurable
  rw [sw, lintegral_congr rot, lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 1000000 in
/-- **Integration over orbits in the modes.** -/
theorem orbit_mode (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 < A) (hs : 10 ^ 9 * g ^ 2 * m * (A + m) ≤ 1)
    (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] : MeasurableSet (SA (m := m) g A) ∧
    ∃ (C : ℝ) (l : XX m → ℝ), 0 < C ∧ Measurable l ∧ (∀ a x, l (adv a x) = l x) ∧
      (∀ x, |l x| ≤ 50000000 * g ^ 2 * (∑ j, x j ^ 2 + m ^ 3)) ∧
      ∀ F : (Edge m → SU2) → ℝ≥0∞, Measurable F → (∀ h U, F (act h U) = F U) →
        ∫⁻ U in SA g A, F U ∂hp ν (Edge m) = ∫⁻ x in {x | Qx n x ≤ A}, ENNReal.ofReal (C * Real.exp (l x)) * F (sX n g x) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨mS, v, v0, vt, main⟩ := orbit_int hm hg hA m0 hs ν
  refine ⟨mS, ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (TY m), S = {y : TY m | ∑ t, y t ^ 2 ≤ (m : ℝ)} := ⟨_, rfl⟩
  obtain ⟨b0, bt⟩ := ball_vol (m := m) m0
  rw [← hS] at b0 bt
  have mSS : MeasurableSet S := by rw [hS]; exact measurableSet_le (by fun_prop) measurable_const
  have mA : MeasurableSet {x | Qx n x ≤ A} := measurableSet_le (measurable_Qx n) measurable_const
  have j0 : 0 < jg g := by unfold jg; positivity
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = jg g ^ Fintype.card (Edge m) := ⟨_, rfl⟩
  have c0p : 0 < c0 := by rw [hc0]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (v⁻¹ * volume S).toReal * c0 := ⟨_, rfl⟩
  have fin : v⁻¹ * volume S ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 v0) bt
  have fin0 : v⁻¹ * volume S ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 vt) b0
  have Cp : 0 < C := by rw [hC]; exact mul_pos (ENNReal.toReal_pos fin0 fin) c0p
  have CE : v⁻¹ * (volume S * ENNReal.ofReal c0) = ENNReal.ofReal C := by
    rw [hC, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fin, mul_assoc]
  obtain ⟨J, hJ⟩ : ∃ J : XX m → ℝ≥0∞, J = fun x => v⁻¹ * ∫⁻ y in S, rh g (Md n x y) := ⟨_, rfl⟩
  have mJ : Measurable J := by
    rw [hJ]; refine Measurable.const_mul ?_ _
    exact (measurable_rh.comp (cont_Md n).measurable).lintegral_prod_right'
  obtain ⟨R, hR⟩ : ∃ R : XX m → ℝ, R = fun x => 50000000 * g ^ 2 * (∑ j, x j ^ 2 + (m : ℝ) ^ 3) := ⟨_, rfl⟩
  have R0 : ∀ x, 0 ≤ R x := fun x => by rw [hR]; positivity
  have bd : ∀ x, Qx n x ≤ A → ENNReal.ofReal (C * Real.exp (-R x)) ≤ J x ∧ J x ≤ ENNReal.ofReal (C * Real.exp (R x)) := fun x hx => by
    have pt : ∀ y ∈ S, ENNReal.ofReal (c0 * Real.exp (-R x)) ≤ rh g (Md n x y) ∧ rh g (Md n x y) ≤ ENNReal.ofReal (c0 * Real.exp (R x)) := fun y hy => by
      rw [hS] at hy
      obtain ⟨l, e, hl⟩ := rh_den hm hg hA.le m0.le hs ((mem_Rg n x y).2 ⟨hx, hy⟩)
      have : |l| ≤ R x := by
        refine hl.trans ?_
        rw [hR]
        refine mul_le_mul_of_nonneg_left ((T2_Md n hm x y).trans ?_) (by positivity)
        have : (m : ℝ) ^ 2 * ∑ t, y t ^ 2 ≤ m ^ 2 * m := mul_le_mul_of_nonneg_left hy (by positivity)
        nlinarith
      have := abs_le.1 this
      rw [e, ← hc0]
      constructor <;> refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) c0p.le) <;> linarith
    have key : ∀ r : ℝ, v⁻¹ * ∫⁻ _ in S, ENNReal.ofReal (c0 * Real.exp r) = ENNReal.ofReal (C * Real.exp r) := fun r => by
      rw [setLIntegral_const, ENNReal.ofReal_mul c0p.le, ENNReal.ofReal_mul Cp.le, ← CE]; ring
    rw [← key, ← key, hJ]
    exact ⟨mul_le_mul_right (setLIntegral_mono' mSS fun y hy => (pt y hy).1) _,
      mul_le_mul_right (setLIntegral_mono' mSS fun y hy => (pt y hy).2) _⟩
  obtain ⟨Jm, hJm⟩ : ∃ Jm : XX m → ℝ≥0∞, Jm = fun x => ∫⁻ a, J (adv a x) ∂ν := ⟨_, rfl⟩
  have mJm : Measurable Jm := by
    rw [hJm]
    exact Measurable.lintegral_prod_left' (f := fun q : SU2 × XX m => J (adv q.1 q.2)) (mJ.comp measurable_adv')
  have R_adv : ∀ a x, R (adv a x) = R x := fun a x => by rw [hR]; dsimp only; rw [sq_adv]
  have Jm_adv : ∀ a x, Jm (adv a x) = Jm x := fun a x => by
    haveI := haar_right ν
    rw [hJm]; dsimp only
    simp only [← adv_mul]
    exact lintegral_mul_right_eq_self (μ := ν) (fun b => J (adv b x)) a
  have bm : ∀ x, Qx n x ≤ A → ENNReal.ofReal (C * Real.exp (-R x)) ≤ Jm x ∧ Jm x ≤ ENNReal.ofReal (C * Real.exp (R x)) := fun x hx => by
    have h : ∀ a, ENNReal.ofReal (C * Real.exp (-R x)) ≤ J (adv a x) ∧ J (adv a x) ≤ ENNReal.ofReal (C * Real.exp (R x)) := fun a => by
      rw [← R_adv a x]; exact bd _ (by rwa [Qx_adv])
    rw [hJm]
    constructor
    · refine le_trans (le_of_eq ?_) (lintegral_mono fun a => (h a).1); simp
    · refine (lintegral_mono fun a => (h a).2).trans (le_of_eq ?_); simp
  refine ⟨C, fun x => if Qx n x ≤ A then Real.log ((Jm x).toReal / C) else 0, Cp, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite mA (Real.measurable_log.comp (mJm.ennreal_toReal.div_const _)) measurable_const
  · intro a x; dsimp only; rw [Qx_adv, Jm_adv]
  · intro x
    dsimp only
    split_ifs with hx
    · obtain ⟨h1, h2⟩ := bm x hx
      have ft : Jm x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
      have a1 := (ENNReal.ofReal_le_iff_le_toReal ft).1 h1
      have a2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
      have p : 0 < (Jm x).toReal := lt_of_lt_of_le (by positivity) a1
      have q : 0 < (Jm x).toReal / C := by positivity
      have e : 50000000 * g ^ 2 * (∑ j, x j ^ 2 + (m : ℝ) ^ 3) = R x := by rw [hR]
      rw [e, abs_le]
      constructor
      · rw [Real.le_log_iff_exp_le q, le_div_iff₀ Cp]; linarith
      · rw [Real.log_le_iff_le_exp q, div_le_iff₀ Cp]; linarith
    · rw [abs_zero]; positivity
  · intro F mF iF
    have mFs : Measurable fun x => F (sX n g x) := mF.comp (measurable_sX n)
    have base : ∫⁻ U in SA g A, F U ∂hp ν (Edge m) = ∫⁻ x in {x | Qx n x ≤ A}, J x * F (sX n g x) := by
      have := main F mF iF
      have mr : Measurable fun ζ : WF m => rh g ζ * F (sB g ζ) := measurable_rh.mul (mF.comp measurable_sB)
      have mr2 : Measurable fun p : XX m × TY m => rh g (Md n p.1 p.2) * F (sB g (Md n p.1 p.2)) := mr.comp (cont_Md n).measurable
      have mr3 : Measurable fun x => ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ (m : ℝ)}, rh g (Md n x y) * F (sB g (Md n x y)) :=
        Measurable.lintegral_prod_right' mr2
      rw [int_Md n mr] at this
      rw [← one_mul (∫⁻ U in SA g A, F U ∂hp ν (Edge m)), ← ENNReal.inv_mul_cancel v0 vt, mul_assoc, this,
        ← lintegral_const_mul _ mr3]
      · refine lintegral_congr fun x => ?_
        rw [hJ]; dsimp only
        rw [mul_assoc, ← hS]; congr 1
        have mr4 : Measurable fun y : TY m => rh g (Md n x y) := measurable_rh.comp ((cont_Md n).measurable.comp measurable_prodMk_left)
        rw [← lintegral_mul_const _ mr4]
        exact lintegral_congr fun y => by rw [sX_eq]
    have avg : ∫⁻ x in {x | Qx n x ≤ A}, J x * F (sX n g x) = ∫⁻ x in {x | Qx n x ≤ A}, Jm x * F (sX n g x) := by
      rw [hJm]
      exact avg_gen (T := fun q : SU2 × XX m => adv q.1 q.2) measurable_adv' mp_adv mA (fun a x => by
        change Qx n _ ≤ A ↔ Qx n _ ≤ A; rw [Qx_adv]) mJ mFs fun a x hx => by
        dsimp only
        rw [sX_adv n hm hg hA.le (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hs) hx a, iF]
    rw [base, avg]
    refine setLIntegral_congr_fun mA fun x hx => ?_
    dsimp only
    have hx' : Qx n x ≤ A := hx
    rw [if_pos hx']
    obtain ⟨h1, h2⟩ := bm x hx'
    have ft : Jm x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
    have p : 0 < (Jm x).toReal := lt_of_lt_of_le (by positivity) ((ENNReal.ofReal_le_iff_le_toReal ft).1 h1)
    rw [Real.exp_log (by positivity), mul_div_cancel₀ _ Cp.ne', ENNReal.ofReal_toReal ft]

end P4
