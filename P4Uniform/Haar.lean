import P4Uniform.Wilson
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall

/-!
# Haar measure of `SU(2)` in the logarithmic chart

`SU(2)` is the group of unit quaternions. We prove that its normalized Haar measure is the image of
`(2π²)⁻¹ sinc²|x| dx` on the ball `|x| < π` under `x ↦ qexp x`.
-/

open MeasureTheory ENNReal Set Quaternion Metric

namespace P4

noncomputable instance : MeasurableSpace ℍ[ℝ] := borel _
instance : BorelSpace ℍ[ℝ] := ⟨rfl⟩

/-- `SU(2)` as the group of unit quaternions. -/
abbrev SU2 := sphere (0 : ℍ[ℝ]) 1

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Surface measure on the unit sphere of colour space. -/
noncomputable abbrev σ2 : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere

/-- A point of the unit sphere as a colour vector. -/
def dir (w : sphere (0 : E3) 1) : Fin 3 → ℝ := WithLp.ofLp (w : E3)

theorem measurable_dir : Measurable dir := by
  unfold dir; fun_prop

theorem measurable_nrm : Measurable nrm := by unfold nrm; fun_prop

theorem nrm_eq (x : E3) : nrm (WithLp.ofLp x) = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]; simp [nrm]

theorem nrm_smul_dir {r : ℝ} (hr : 0 ≤ r) (w) : nrm (r • dir w) = r := by
  have h := nrm_eq (r • (w : E3))
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr] at h
  exact h

/-- Polar coordinates in colour space. -/
theorem polar3 {f : (Fin 3 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ w, f (r • dir w) ∂σ2 := by
  have hd : Module.finrank ℝ E3 = 3 := by simp
  have hm := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rw [hd] at hm
  have h1 : ∫⁻ x, f x = ∫⁻ x : E3, f (WithLp.ofLp x) :=
    ((PiLp.volume_preserving_ofLp (Fin 3)).lintegral_comp hf).symm
  have hg : Measurable fun x : E3 => f (WithLp.ofLp x) := by fun_prop
  have h2 : ∫⁻ x : E3, f (WithLp.ofLp x)
      = ∫⁻ x : ({0}ᶜ : Set E3), f (WithLp.ofLp (x : E3)) ∂((volume : Measure E3).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x : E3 => f (WithLp.ofLp x)),
      restrict_compl_singleton]
  have hF : Measurable fun q : sphere (0 : E3) 1 × Ioi (0 : ℝ) => f ((q.2 : ℝ) • dir q.1) :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_dir.comp measurable_fst))
  have h3 : ∫⁻ x : ({0}ᶜ : Set E3), f (WithLp.ofLp (x : E3)) ∂((volume : Measure E3).comap Subtype.val)
      = ∫⁻ q, f ((q.2 : ℝ) • dir q.1) ∂(σ2.prod (Measure.volumeIoiPow (3 - 1))) := by
    rw [← hm.lintegral_comp hF]
    refine lintegral_congr fun x => ?_
    congr 1
    have := congrArg (fun y : ({0}ᶜ : Set E3) => WithLp.ofLp (y : E3))
      ((homeomorphUnitSphereProd E3).symm_apply_apply x)
    have hx : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [dir, smul_smul, mul_inv_cancel₀ hx]
  rw [h1, h2, h3, lintegral_prod_symm' _ hF, Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF.lintegral_prod_left']
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ 2) * ∫⁻ w, f (r • dir w) ∂σ2)

/-- Density of the logarithmic chart, without its constant. -/
noncomputable def dens (x : Fin 3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if nrm x < Real.pi then Real.sinc (nrm x) ^ 2 else 0)

theorem measurable_dens : Measurable dens :=
  (Measurable.ite (measurable_nrm measurableSet_Iio)
    ((Real.continuous_sinc.measurable.comp measurable_nrm).pow_const 2) measurable_const).ennreal_ofReal

theorem sinc_mul (r : ℝ) : Real.sinc r * r = Real.sin r := by
  by_cases h0 : r = 0
  · simp [h0]
  · rw [Real.sinc_of_ne_zero h0]; field_simp

/-- Polar coordinates in `ℝ × ℝ³` with the angular part in the logarithmic chart. -/
theorem polar4 {F : ℝ × (Fin 3 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
      ∫⁻ x, dens x * F (r * Real.cos (nrm x), (r * Real.sinc (nrm x)) • x) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ → ℝ≥0∞, A = fun p => ∫⁻ w, F (p.1, p.2 • dir w) ∂σ2 := ⟨_, rfl⟩
  have hAm : Measurable A := by
    rw [hA]
    refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × sphere (0 : E3) 1 =>
      F (q.1.1, q.1.2 • dir q.2)) (hF.comp ?_)
    exact (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).smul (measurable_dir.comp measurable_snd))
  obtain ⟨H, hH⟩ : ∃ H : ℝ × ℝ → ℝ≥0∞, H = fun p =>
    (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ 2) * A (p.1, s)) p.2 := ⟨_, rfl⟩
  have hHm : Measurable H := by
    rw [hH]
    have : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2) * A p := by fun_prop
    exact this.indicator (measurable_snd measurableSet_Ioi)
  have h1 : ∫⁻ p, F p = ∫⁻ p, H p := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable,
      lintegral_prod _ hHm.aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [polar3 (f := fun y => F (a, y)) (hF.comp measurable_prodMk_left), hH, hA, ← lintegral_indicator measurableSet_Ioi]
  rw [h1, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod]
  swap
  · have : Measurable (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 := by fun_prop
    exact (h2.mul (hHm.comp this)).aemeasurable
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  have hm2 : Measurable fun x : Fin 3 → ℝ =>
      dens x * F (r * Real.cos (nrm x), (r * Real.sinc (nrm x)) • x) := by
    refine measurable_dens.mul (hF.comp ?_)
    exact ((Real.measurable_cos.comp measurable_nrm).const_mul r).prodMk
      (((Real.continuous_sinc.measurable.comp measurable_nrm).const_mul r).smul measurable_id)
  dsimp only
  rw [polar3 hm2, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_const_mul']
  swap
  · exact ENNReal.ofReal_ne_top
  refine lintegral_congr fun t => ?_
  by_cases ht : 0 < t ∧ t < Real.pi
  · have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rw [indicator_of_mem (show t ∈ Ioo (-Real.pi) Real.pi from ⟨by linarith [Real.pi_pos], ht.2⟩),
      indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht.1)]
    have e : ∀ w, dens (t • dir w) * F (r * Real.cos (nrm (t • dir w)),
        (r * Real.sinc (nrm (t • dir w))) • t • dir w)
        = ENNReal.ofReal (Real.sinc t ^ 2) * F (r * Real.cos t, (r * Real.sin t) • dir w) := by
      intro w
      rw [dens, nrm_smul_dir ht.1.le, if_pos ht.2, smul_smul, mul_assoc r, sinc_mul]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hH, hA]
    change ENNReal.ofReal r * (Ioi (0 : ℝ)).indicator _ (r * Real.sin t) = _
    rw [indicator_of_mem (show r * Real.sin t ∈ Ioi (0 : ℝ) from mul_pos hr0 hs)]
    simp only [← mul_assoc]
    rw [← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← sinc_mul]; ring
  · have r0 : (Ioi (0 : ℝ)).indicator (fun a => ENNReal.ofReal (a ^ 2) * ∫⁻ w, dens (a • dir w)
        * F (r * Real.cos (nrm (a • dir w)), (r * Real.sinc (nrm (a • dir w))) • a • dir w) ∂σ2) t
        = 0 := by
      by_cases h0 : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from h0)]
        have : ∀ w, dens (t • dir w) = 0 := fun w => by
          rw [dens, nrm_smul_dir h0.le, if_neg fun h => ht ⟨h0, h⟩, ENNReal.ofReal_zero]
        simp [this]
      · exact indicator_of_notMem h0 _
    rw [r0, mul_zero]
    by_cases h1 : t ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem h1, hH]
      have h0 : t ≤ 0 := not_lt.1 fun h => ht ⟨h, h1.2⟩
      have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 h1.1.le
      change ENNReal.ofReal r * (Ioi (0 : ℝ)).indicator _ (r * Real.sin t) = _
      rw [indicator_of_notMem, mul_zero]
      exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr0.le hs)
    · exact indicator_of_notMem h1 _

/-! ### Invariance -/

/-- Real and imaginary parts to quaternion. -/
def qmk (p : ℝ × (Fin 3 → ℝ)) : ℍ[ℝ] := ⟨p.1, p.2 0, p.2 1, p.2 2⟩

theorem lintegral_qmk {F : ℍ[ℝ] → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (qmk p) = ∫⁻ v, F (Quaternion.linearIsometryEquivTuple.symm v) := by
  have m1 : Measurable fun v : EuclideanSpace ℝ (Fin 4) =>
      F (Quaternion.linearIsometryEquivTuple.symm v) :=
    hF.comp Quaternion.linearIsometryEquivTuple.symm.continuous.measurable
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).lintegral_comp m1]
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm _).lintegral_comp
      (m1.comp (PiLp.volume_preserving_toLp (Fin 4)).measurable)

theorem measurable_qmk : Measurable qmk := by
  have : Continuous qmk := by
    have h : qmk = fun p : ℝ × (Fin 3 → ℝ) =>
      Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 ![p.1, p.2 0, p.2 1, p.2 2]) := rfl
    rw [h]
    refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  exact this.measurable

/-- Left multiplication by a unit quaternion as an isometry. -/
noncomputable def mulL (u : SU2) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun q := u * q
  invFun q := (u⁻¹ : SU2) * q
  left_inv q := by
    change ((u⁻¹ : SU2) : ℍ[ℝ]) * (u * q) = q
    rw [← mul_assoc, ← Metric.unitSphere.coe_mul, inv_mul_cancel, Metric.unitSphere.coe_one, one_mul]
  right_inv q := by
    change (u : ℍ[ℝ]) * ((u⁻¹ : SU2) * q) = q
    rw [← mul_assoc, ← Metric.unitSphere.coe_mul, mul_inv_cancel, Metric.unitSphere.coe_one, one_mul]
  map_add' := mul_add _
  map_smul' c q := mul_smul_comm c _ q
  norm_map' q := by
    change ‖(u : ℍ[ℝ]) * q‖ = ‖q‖
    rw [norm_mul, norm_eq_of_mem_sphere, one_mul]

theorem lintegral_mulL {F : ℍ[ℝ] → ℝ≥0∞} (hF : Measurable F) (u : SU2) :
    ∫⁻ p, F (u * qmk p) = ∫⁻ p, F (qmk p) := by
  have hm : Measurable fun q : ℍ[ℝ] => F (u * q) := hF.comp (mulL u).continuous.measurable
  rw [lintegral_qmk hF, lintegral_qmk hm]
  obtain ⟨M, hM⟩ : ∃ M : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
    M = (Quaternion.linearIsometryEquivTuple.symm.trans (mulL u)).trans
      Quaternion.linearIsometryEquivTuple := ⟨_, rfl⟩
  refine Eq.trans ?_ (M.measurePreserving.lintegral_comp
    (hF.comp Quaternion.linearIsometryEquivTuple.symm.continuous.measurable))
  refine lintegral_congr fun v => ?_
  rw [hM]
  change _ = F (Quaternion.linearIsometryEquivTuple.symm (Quaternion.linearIsometryEquivTuple
    ((u : ℍ[ℝ]) * Quaternion.linearIsometryEquivTuple.symm v)))
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem qmk_exp (r : ℝ) (x : Fin 3 → ℝ) :
    qmk (r * Real.cos (nrm x), (r * Real.sinc (nrm x)) • x) = r • qexp x := by
  ext <;> simp [qmk, qexp, mul_assoc]

theorem norm_qexp (x : Fin 3 → ℝ) : ‖qexp x‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (qexp x)
  rw [qexp_unit] at h
  nlinarith [norm_nonneg (qexp x)]

/-- The exponential with values in the group. -/
noncomputable def Exp (x : Fin 3 → ℝ) : SU2 := ⟨qexp x, by simp [norm_qexp]⟩

theorem measurable_qexp : Measurable qexp := by
  have h : qexp = fun x => qmk (1 * Real.cos (nrm x), (1 * Real.sinc (nrm x)) • x) := by
    funext x; rw [qmk_exp, one_smul]
  rw [h]
  exact measurable_qmk.comp (((Real.measurable_cos.comp measurable_nrm).const_mul 1).prodMk
      (((Real.continuous_sinc.measurable.comp measurable_nrm).const_mul 1).smul measurable_id))

theorem measurable_Exp : Measurable Exp := measurable_qexp.subtype_mk

/-- The chart integral is invariant under left multiplication. -/
theorem chart_invariant {f : ℍ[ℝ] → ℝ≥0∞} (hf : Measurable f) (u : SU2) :
    ∫⁻ x, dens x * f (u * qexp x) = ∫⁻ x, dens x * f (qexp x) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3)
    * (Iio (1 : ℝ)).indicator 1 r := ⟨_, rfl⟩
  have key : ∀ {h : ℍ[ℝ] → ℝ≥0∞}, Measurable h →
      ∫⁻ p, (Iio (1 : ℝ)).indicator 1 ‖qmk p‖ * h (‖qmk p‖⁻¹ • qmk p)
        = c * ∫⁻ x, dens x * h (qexp x) := by
    intro h hh
    have hm : Measurable fun q : ℍ[ℝ] => (Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ‖q‖
        * h (‖q‖⁻¹ • q) :=
      ((measurable_one.indicator measurableSet_Iio).comp measurable_norm).mul
        (hh.comp (measurable_norm.inv.smul measurable_id))
    refine (polar4 (hm.comp measurable_qmk)).trans ?_
    have hmc : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 3)
        * (Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) r :=
      (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 3)).mul
        (measurable_one.indicator measurableSet_Iio)
    rw [hc, ← lintegral_mul_const _ hmc]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    have e : ∀ x, dens x * ((Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ‖r • qexp x‖
        * h (‖r • qexp x‖⁻¹ • r • qexp x))
        = (Iio (1 : ℝ)).indicator 1 r * (dens x * h (qexp x)) := by
      intro x
      rw [norm_smul, norm_qexp, mul_one, Real.norm_of_nonneg hr0.le, smul_smul,
        inv_mul_cancel₀ hr0.ne', one_smul]
      ring
    dsimp only [Function.comp_apply]
    simp only [qmk_exp, e]
    rw [lintegral_const_mul' _ _ (by unfold indicator; split_ifs <;> simp), mul_assoc]
  have h1 := key hf
  have h2 := key (hf.comp (mulL u).continuous.measurable)
  have hm : Measurable fun q : ℍ[ℝ] => (Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ‖q‖
      * f (‖q‖⁻¹ • q) :=
    ((measurable_one.indicator measurableSet_Iio).comp measurable_norm).mul
      (hf.comp (measurable_norm.inv.smul measurable_id))
  have h3 := lintegral_mulL hm u
  have h4 : ∀ p, (Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ‖(u : ℍ[ℝ]) * qmk p‖
      * f (‖(u : ℍ[ℝ]) * qmk p‖⁻¹ • ((u : ℍ[ℝ]) * qmk p))
      = (Iio (1 : ℝ)).indicator 1 ‖qmk p‖ * (f ∘ mulL u) (‖qmk p‖⁻¹ • qmk p) := by
    intro p
    rw [norm_mul, norm_eq_of_mem_sphere, one_mul]
    simp [mulL]
  simp only [h4] at h3
  rw [h2, h1] at h3
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine (setLIntegral_pos_iff ?_).2 ?_ |>.ne'
    · exact (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 3)).mul
        (measurable_one.indicator measurableSet_Iio)
    · refine lt_of_lt_of_le (b := volume (Ioo (0 : ℝ) 1)) (by simp) (measure_mono fun r hr => ?_)
      refine ⟨?_, hr.1⟩
      simpa [pow_pos hr.1] using hr.2
  have hct : c ≠ ⊤ := by
    rw [hc]
    refine ne_top_of_le_ne_top (b := ∫⁻ r in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator 1 r) ?_ ?_
    · rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
        inter_comm, Ioi_inter_Iio]
      simp
    · refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
      by_cases h : r ∈ Iio (1 : ℝ)
      · rw [indicator_of_mem h, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (le_of_lt hr) (le_of_lt h))
      · simp [indicator_of_notMem h]
  exact (ENNReal.mul_right_inj hc0 hct).1 h3

/-- Total mass of the chart density. -/
theorem lintegral_dens : ∫⁻ x, dens x = ENNReal.ofReal (2 * Real.pi ^ 2) := by
  have hσ : σ2 univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
    rw [show Module.finrank ℝ E3 = 3 by simp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; ring
  rw [polar3 measurable_dens]
  have e : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ w, dens (r • dir w) ∂σ2
      = (Iio Real.pi).indicator (fun r => ENNReal.ofReal (4 * Real.pi * Real.sin r ^ 2)) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have : ∀ w, dens (r • dir w) = ENNReal.ofReal (if r < Real.pi then Real.sinc r ^ 2 else 0) :=
      fun w => by rw [dens, nrm_smul_dir hr0.le]
    simp only [this, lintegral_const, hσ]
    by_cases h : r < Real.pi
    · rw [if_pos h, indicator_of_mem (show r ∈ Iio Real.pi from h),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← sinc_mul]
      congr 1; ring
    · rw [if_neg h, indicator_of_notMem (show r ∉ Iio Real.pi from h)]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e, setLIntegral_indicator measurableSet_Iio, inter_comm,
    Ioi_inter_Iio, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
      integral_sin_sq]
    simp; ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall fun r => by positivity

/-- **Haar measure in the logarithmic chart.** -/
theorem haar_chart (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {f : SU2 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f U ∂ν = ENNReal.ofReal (2 * Real.pi ^ 2)⁻¹ * ∫⁻ x, dens x * f (Exp x) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Measure SU2, κ = ENNReal.ofReal (2 * Real.pi ^ 2)⁻¹ •
    Measure.map Exp (volume.withDensity dens) := ⟨_, rfl⟩
  have hint : ∀ {h : SU2 → ℝ≥0∞}, Measurable h → ∫⁻ U, h U ∂κ
      = ENNReal.ofReal (2 * Real.pi ^ 2)⁻¹ * ∫⁻ x, dens x * h (Exp x) := by
    intro h hh
    rw [hκ, lintegral_smul_measure, lintegral_map hh measurable_Exp,
      show (∫⁻ a, h (Exp a) ∂volume.withDensity dens) = ∫⁻ a, (h ∘ Exp) a ∂volume.withDensity dens from rfl,
      lintegral_withDensity_eq_lintegral_mul _ measurable_dens (hh.comp measurable_Exp)]
    rfl
  have hprob : IsProbabilityMeasure κ := ⟨by
    have := hint (measurable_const (a := (1 : ℝ≥0∞)))
    simp only [lintegral_const, one_mul, mul_one, lintegral_dens] at this
    rw [this, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩
  have hinv : κ.IsMulLeftInvariant := ⟨fun u => by
    ext s hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hs : MeasurableSet ((↑) ⁻¹' t : Set SU2) := measurable_subtype_coe ht
    have hmu : Measurable fun U : SU2 => u * U := (continuous_const_mul u).measurable
    rw [Measure.map_apply hmu hs, ← lintegral_indicator_one (hmu hs), ← lintegral_indicator_one hs,
      hint (measurable_one.indicator (hmu hs)), hint (measurable_one.indicator hs)]
    congr 1
    exact chart_invariant (f := t.indicator 1) (measurable_one.indicator ht) u⟩
  have hh : κ.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior κ univ
    isCompact_univ (by simp) (by simp) (by simp)
  rw [← hint hf, Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν κ]

/-- The same chart after scaling by `g`. -/
theorem haar_chart_scaled (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {g : ℝ} (hg : 0 < g) {f : SU2 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f U ∂ν = ENNReal.ofReal (jg g) * ∫⁻ x, dens (g • x) * f (Exp (g • x)) := by
  have hm : Measurable fun x => dens x * f (Exp x) := measurable_dens.mul (hf.comp measurable_Exp)
  have h := lintegral_map (μ := (volume : Measure (Fin 3 → ℝ))) hm (measurable_const_smul g)
  rw [Measure.map_addHaar_smul _ hg.ne', lintegral_smul_measure] at h
  rw [haar_chart ν hf, ← h, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by unfold jg; positivity)]
  congr 2
  rw [Module.finrank_fin_fun, abs_of_pos (by positivity), jg]
  field_simp

/-- The one-link weight. -/
noncomputable def lw (g : ℝ) (U : SU2) : ℝ := Real.exp (-((1 - (U : ℍ[ℝ]).re) / g ^ 2))

theorem continuous_re : Continuous fun q : ℍ[ℝ] => q.re := by
  have h : (fun q : ℍ[ℝ] => q.re) = fun q => Quaternion.linearIsometryEquivTuple q 0 := rfl
  rw [h]
  exact (PiLp.continuous_apply 2 _ 0).comp Quaternion.linearIsometryEquivTuple.continuous

theorem measurable_lw (g : ℝ) : Measurable (lw g) := by
  have := continuous_re.measurable.comp (measurable_subtype_coe (p := (· ∈ sphere (0 : ℍ[ℝ]) 1)))
  exact (((this.const_sub 1).div_const _).neg).exp

/-- `cb g` is the one-link integral `∫ exp(-β v(U)) dU` over the group. -/
theorem cb_eq_haar (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {g : ℝ} (hg : 0 < g) : ENNReal.ofReal (cb g) = ∫⁻ U, ENNReal.ofReal (lw g U) ∂ν := by
  have hj : 0 < jg g := by unfold jg; positivity
  have e : ∀ x, dens (g • x) * ENNReal.ofReal (lw g (Exp (g • x))) = ENNReal.ofReal (zint g x) := by
    intro x
    have hn : nrm (g • x) = g * nrm x := nrm_smul hg.le x
    have hr : ((Exp (g • x) : SU2) : ℍ[ℝ]).re = Real.cos (g * nrm x) := by
      change Real.cos (nrm (g • x)) = _; rw [hn]
    rw [dens, lw, hr, hn, zint, ← ENNReal.ofReal_mul (by split_ifs <;> positivity)]
    split_ifs <;> simp
  have h := haar_chart_scaled ν hg (measurable_lw g).ennreal_ofReal
  simp only [e] at h
  have hle : ∫⁻ U, ENNReal.ofReal (lw g U) ∂ν ≤ 1 := by
    calc _ ≤ ∫⁻ _, 1 ∂ν := lintegral_mono fun U => by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg ?_ (by positivity))))
          have h1 := Quaternion.normSq_eq_norm_mul_self (U : ℍ[ℝ])
          rw [norm_eq_of_mem_sphere, Quaternion.normSq_def'] at h1
          nlinarith [sq_nonneg (U : ℍ[ℝ]).imI, sq_nonneg (U : ℍ[ℝ]).imJ, sq_nonneg (U : ℍ[ℝ]).imK]
      _ = 1 := by simp
  have hfin : ∫⁻ x, ENNReal.ofReal (zint g x) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (by simpa using hj)] at h
    rw [h] at hle; simp at hle
  have h0 : ∀ x, 0 ≤ zint g x := fun x => by unfold zint; split_ifs <;> positivity
  rw [h, cb, ENNReal.ofReal_mul hj.le, Zg, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall h0) (zint_measurable g).aestronglyMeasurable, ENNReal.ofReal_toReal hfin]

end P4
