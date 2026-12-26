import P4Uniform.ChLin
import P4Uniform.Transfer
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Haar measure of `SU(2)` in the chart of imaginary parts
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4

theorem shrink {X : Type*} [MeasurableSpace X] {μ : Measure X} {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ⊆ t) {f : X → ℝ≥0∞} (h0 : ∀ x ∈ t \ s, f x = 0) : ∫⁻ x in t, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
  rw [← lintegral_indicator hs, ← lintegral_indicator ht]
  refine lintegral_congr fun x => ?_
  by_cases a : x ∈ s
  · rw [Set.indicator_of_mem a, Set.indicator_of_mem (h a)]
  · rw [Set.indicator_of_notMem a]
    by_cases b : x ∈ t
    · rw [Set.indicator_of_mem b, h0 x ⟨b, a⟩]
    · rw [Set.indicator_of_notMem b]

theorem norm_iq' (x : Fin 3 → ℝ) : ‖iq x‖ = nrm x := by
  have := norm_iq x
  unfold nrm; rw [← this, Real.sqrt_sq (norm_nonneg _)]

theorem norm_qs' {p : ℍ[ℝ]} (h : p.re = 0) (hp : ‖p‖ ≤ 1) : ‖qs p‖ = 1 := by
  have := norm_sq_im (qs p)
  have e : sg p ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg p])
  rw [qs_im h, qs_re h, e, sub_add_cancel] at this
  nlinarith [norm_nonneg (qs p)]

/-- The chart. -/
noncomputable def Qs (x : Fin 3 → ℝ) : SU2 := if h : nrm x ≤ 1 then ⟨qs (iq x), by simp [norm_qs' (iq_re x) (by rwa [norm_iq'])]⟩ else 1

theorem Qs_coe {x : Fin 3 → ℝ} (h : nrm x ≤ 1) : (Qs x : ℍ[ℝ]) = qs (iq x) := by unfold Qs; rw [dif_pos h]

theorem continuous_iq : Continuous iq := by
  have : iq = fun x => qmk (0, x) := rfl
  rw [this]
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ], ∀ x, L x = iq x :=
    ⟨{ toFun := iq, map_add' := fun x y => by ext <;> simp [iq], map_smul' := fun s x => by ext <;> simp [iq] }, fun _ => rfl⟩
  have := L.continuous_of_finiteDimensional
  exact this.congr hL

theorem continuous_qs : Continuous qs := by
  unfold qs sg
  have : Continuous fun p : ℍ[ℝ] => √(1 - ‖p‖ ^ 2) := by fun_prop
  exact (Quaternion.continuous_coe.comp this).add continuous_id

theorem measurable_Qs : Measurable Qs := by
  have m1 : Measurable fun x => qs (iq x) := (continuous_qs.comp continuous_iq).measurable
  have ms : MeasurableSet {x : Fin 3 → ℝ | nrm x ≤ 1} := measurable_nrm measurableSet_Iic
  refine Measurable.subtype_mk (p := (· ∈ Metric.sphere (0 : ℍ[ℝ]) 1)) (f := fun x => (Qs x : ℍ[ℝ])) (h := fun x => (Qs x).2) ?_
  have e : (fun x => (Qs x : ℍ[ℝ])) = fun x => if nrm x ≤ 1 then qs (iq x) else 1 := by
    funext x; split_ifs with h
    · exact Qs_coe h
    · unfold Qs; rw [dif_neg h]; rfl
  rw [e]; exact m1.ite ms measurable_const

/-- Density of Haar measure. -/
noncomputable def di (x : Fin 3 → ℝ) : ℝ≥0∞ := if nrm x < 1 then ENNReal.ofReal (√(1 - nrm x ^ 2))⁻¹ else 0

theorem measurable_di : Measurable di :=
  (((measurable_nrm.pow_const 2).const_sub 1).sqrt.inv.ennreal_ofReal).ite (measurable_nrm measurableSet_Iio) measurable_const

theorem Qs_exp {r : ℝ} (h0 : 0 < r) (h1 : r < Real.pi / 2) (w) : Qs (Real.sin r • dir w) = Exp (r • dir w) := by
  have s0 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos])
  have c0 : 0 ≤ Real.cos r := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1.le
  have n := nrm_smul_dir s0 w
  have n2 := nrm_smul_dir h0.le w
  apply Subtype.ext
  rw [Qs_coe (by rw [n]; exact Real.sin_le_one r)]
  have e : sg (iq (Real.sin r • dir w)) = Real.cos r := by
    unfold sg; rw [norm_iq', n, ← Real.sqrt_sq c0]; congr 1; nlinarith [Real.sin_sq_add_cos_sq r]
  change _ = qexp (r • dir w)
  have k := sinc_mul r
  unfold qs qexp; rw [e, n2]
  ext <;> simp [iq, ← k] <;> ring

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- **Haar measure in the chart**, for functions supported where the real part is positive. -/
theorem haar_im {f : SU2 → ℝ≥0∞} (hf : Measurable f) (h0 : ∀ U : SU2, (U : ℍ[ℝ]).re ≤ 0 → f U = 0) :
    ∫⁻ U, f U ∂ν = ENNReal.ofReal (2 * Real.pi ^ 2)⁻¹ * ∫⁻ x, di x * f (Qs x) := by
  have pp := Real.pi_pos
  rw [haar_chart ν hf, polar3 (f := fun x => dens x * f (Exp x)) (measurable_dens.mul (hf.comp measurable_Exp)),
    polar3 (f := fun x => di x * f (Qs x)) (measurable_di.mul (hf.comp measurable_Qs))]
  congr 1
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ≥0∞, A = fun s => ENNReal.ofReal (s ^ 2) * ∫⁻ w, di (s • dir w) * f (Qs (s • dir w)) ∂σ2 := ⟨_, rfl⟩
  have l1 : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ w, dens (r • dir w) * f (Exp (r • dir w)) ∂σ2
      = ∫⁻ r in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (r ^ 2) * ∫⁻ w, dens (r • dir w) * f (Exp (r • dir w)) ∂σ2 := by
    refine shrink measurableSet_Ioo measurableSet_Ioi (fun r hr => hr.1) fun r hr => ?_
    have r0 : 0 < r := hr.1
    have r1 : Real.pi / 2 ≤ r := by by_contra h; exact hr.2 ⟨r0, not_le.1 h⟩
    have : ∀ w, dens (r • dir w) * f (Exp (r • dir w)) = 0 := fun w => by
      have n2 := nrm_smul_dir r0.le w
      by_cases h : r < Real.pi
      · rw [h0 _ (by change Real.cos (nrm (r • dir w)) ≤ 0; rw [n2]; exact Real.cos_nonpos_of_pi_div_two_le_of_le r1 (by linarith)), mul_zero]
      · unfold dens; rw [n2, if_neg h]; simp
    simp [this]
  have l2 : ∫⁻ r in Set.Ioi (0 : ℝ), A r = ∫⁻ r in Set.Ioo (0 : ℝ) 1, A r := by
    refine shrink measurableSet_Ioo measurableSet_Ioi (fun r hr => hr.1) fun r hr => ?_
    have r0 : 0 < r := hr.1
    have r1 : 1 ≤ r := by by_contra h; exact hr.2 ⟨r0, not_le.1 h⟩
    have : ∀ w, di (r • dir w) = 0 := fun w => by unfold di; rw [nrm_smul_dir r0.le w, if_neg (not_lt.2 r1)]
    rw [hA]; simp [this]
  have im : Real.sin '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 1 := by
    ext s; constructor
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      refine ⟨Real.sin_pos_of_pos_of_lt_pi h1 (by linarith), ?_⟩
      rw [← Real.sin_pi_div_two]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h2
    · rintro ⟨h1, h2⟩
      exact ⟨Real.arcsin s, ⟨Real.arcsin_pos.2 h1, Real.arcsin_lt_pi_div_two.2 h2⟩, Real.sin_arcsin (by linarith) h2.le⟩
  have l3 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioo (0 : ℝ) (Real.pi / 2)) measurableSet_Ioo
    (fun r _ => (Real.hasDerivAt_sin r).hasDerivWithinAt)
    (fun x hx y hy h => Real.injOn_sin ⟨by linarith [hx.1], hx.2.le⟩ ⟨by linarith [hy.1], hy.2.le⟩ h) A
  rw [l1]
  change _ = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ w, di (r • dir w) * f (Qs (r • dir w)) ∂σ2
  have : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ w, di (r • dir w) * f (Qs (r • dir w)) ∂σ2 = ∫⁻ r in Set.Ioi (0 : ℝ), A r := by rw [hA]
  rw [this, l2, ← im, l3]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have s0 : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  have c0 : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1], hr.2⟩
  have s1 : Real.sin r < 1 := by nlinarith [Real.sin_sq_add_cos_sq r]
  have d1 : ∀ w, dens (r • dir w) * f (Exp (r • dir w)) = ENNReal.ofReal (Real.sinc r ^ 2) * f (Exp (r • dir w)) := fun w => by
    unfold dens; rw [nrm_smul_dir hr.1.le w, if_pos (by linarith [hr.2])]
  have d2 : ∀ w, di (Real.sin r • dir w) * f (Qs (Real.sin r • dir w)) = ENNReal.ofReal (Real.cos r)⁻¹ * f (Exp (r • dir w)) := fun w => by
    unfold di; rw [nrm_smul_dir s0.le w, if_pos s1, Qs_exp hr.1 hr.2]
    congr 3; rw [← Real.sqrt_sq c0.le]; congr 1; nlinarith [Real.sin_sq_add_cos_sq r]
  have mE : Measurable fun w => f (Exp (r • dir w)) := hf.comp (measurable_Exp.comp (measurable_dir.const_smul r))
  rw [hA]; dsimp only
  simp only [d1, d2]
  rw [lintegral_const_mul _ mE, lintegral_const_mul _ mE, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [abs_of_pos c0, ← sinc_mul r]; field_simp

noncomputable def dgi (g : ℝ) (x : Fin 3 → ℝ) : ℝ≥0∞ := ENNReal.ofReal (jg g) * di (g • x)

theorem measurable_dgi (g : ℝ) : Measurable (dgi g) := (measurable_di.comp (measurable_const_smul g)).const_mul _

theorem haar_im_scaled {g : ℝ} (hg : 0 < g) {f : SU2 → ℝ≥0∞} (hf : Measurable f) (h0 : ∀ U : SU2, (U : ℍ[ℝ]).re ≤ 0 → f U = 0) :
    ∫⁻ U, f U ∂ν = ∫⁻ x, dgi g x * f (Qs (g • x)) := by
  have hm : Measurable fun x => di x * f (Qs x) := measurable_di.mul (hf.comp measurable_Qs)
  have h := lintegral_map (μ := (volume : Measure (Fin 3 → ℝ))) hm (measurable_const_smul g)
  rw [haar_im ν hf h0]
  rw [Measure.map_addHaar_smul _ hg.ne', lintegral_smul_measure] at h
  unfold dgi
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by unfold jg; positivity)]
  congr 2
  rw [Module.finrank_fin_fun, abs_of_pos (by positivity)]; unfold jg; field_simp

/-- Field of group elements. -/
noncomputable def QQ {ι : Type*} (g : ℝ) (y : ι × Fin 3 → ℝ) : ι → SU2 := fun i => Qs (g • fun c => y (i, c))

theorem measurable_QQ {ι : Type*} (g : ℝ) : Measurable (QQ (ι := ι) g) :=
  measurable_pi_lambda _ fun i => measurable_Qs.comp ((by fun_prop : Measurable fun y : ι × Fin 3 → ℝ => fun c => y (i, c)).const_smul g)

/-- Products of Haar measures in the chart of imaginary parts. -/
theorem haar_pi_im {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g) {F : (ι → SU2) → ℝ≥0∞}
    (hF : Measurable F) (h0 : ∀ U : ι → SU2, (∃ i, (U i : ℍ[ℝ]).re ≤ 0) → F U = 0) :
    ∫⁻ U, F U ∂hp ν ι = ∫⁻ y : ι × Fin 3 → ℝ, (∏ i, dgi g fun c => y (i, c)) * F (QQ g y) := by
  have hE : Measurable fun x : Fin 3 → ℝ => Qs (g • x) := measurable_Qs.comp (measurable_const_smul g)
  obtain ⟨P, hP⟩ : ∃ P : Set SU2, P = (fun U : SU2 => (U : ℍ[ℝ]).re) ⁻¹' Set.Ioi 0 := ⟨_, rfl⟩
  have mP : MeasurableSet P := by
    rw [hP]; exact (continuous_re.measurable.comp measurable_subtype_coe) measurableSet_Ioi
  have h1 : Measure.pi (fun _ : ι => ν.restrict P) = Measure.map (fun (y : ι → Fin 3 → ℝ) i => Qs (g • y i))
      ((volume : Measure (ι → Fin 3 → ℝ)).withDensity fun y => ∏ i, dgi g (y i)) := by
    have hm : Measurable fun (y : ι → Fin 3 → ℝ) i => Qs (g • y i) :=
      measurable_pi_lambda _ fun i => hE.comp (measurable_pi_apply i)
    refine Measure.pi_eq fun s hs => ?_
    have hsp := MeasurableSet.univ_pi hs
    rw [Measure.map_apply hm hsp, withDensity_apply _ (hm hsp), ← lintegral_indicator (hm hsp)]
    have e : ∀ y : ι → Fin 3 → ℝ, ((fun (y : ι → Fin 3 → ℝ) i => Qs (g • y i)) ⁻¹' Set.univ.pi s).indicator
        (fun y => ∏ i, dgi g (y i)) y
        = ∏ i, dgi g (y i) * (s i).indicator (1 : SU2 → ℝ≥0∞) (Qs (g • y i)) := by
      intro y
      by_cases h : ∀ i, Qs (g • y i) ∈ s i
      · rw [Set.indicator_of_mem (by simpa [Set.mem_pi] using h)]
        exact prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (h i)]; simp
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_pi] using h)]
        obtain ⟨i, hi⟩ := not_forall.1 h
        exact (prod_eq_zero (mem_univ i) (by rw [Set.indicator_of_notMem hi, mul_zero])).symm
    simp only [e]
    rw [volume_pi, lintegral_pi_prod (volume : Measure (Fin 3 → ℝ))
      (f := fun i x => dgi g x * (s i).indicator (1 : SU2 → ℝ≥0∞) (Qs (g • x)))
      fun i => (measurable_dgi g).mul ((measurable_one.indicator (hs i)).comp hE)]
    refine prod_congr rfl fun i _ => ?_
    have pos : ∀ x : Fin 3 → ℝ, dgi g x * (s i).indicator (1 : SU2 → ℝ≥0∞) (Qs (g • x))
        = dgi g x * (s i ∩ P).indicator (1 : SU2 → ℝ≥0∞) (Qs (g • x)) := fun x => by
      by_cases h : nrm (g • x) < 1
      · have : Qs (g • x) ∈ P := by
          rw [hP]; change 0 < (Qs (g • x) : ℍ[ℝ]).re
          rw [Qs_coe h.le, qs_re (iq_re _)]
          unfold sg; rw [norm_iq']; exact Real.sqrt_pos.2 (by nlinarith [nrm_nonneg (g • x)])
        by_cases k : Qs (g • x) ∈ s i
        · rw [Set.indicator_of_mem k, Set.indicator_of_mem (show _ ∈ s i ∩ P from ⟨k, this⟩)]
        · rw [Set.indicator_of_notMem k, Set.indicator_of_notMem fun h => k h.1]
      · unfold dgi di; rw [if_neg h]; simp
    simp only [pos]
    rw [← haar_im_scaled ν hg (measurable_one.indicator ((hs i).inter mP)) fun U hU =>
      Set.indicator_of_notMem (fun h => by rw [hP] at h; exact absurd h.2 (by simpa using hU)) _,
      lintegral_indicator_one ((hs i).inter mP), Measure.restrict_apply (hs i)]
  have hd : Measurable fun y : ι → Fin 3 → ℝ => ∏ i, dgi g (y i) :=
    Finset.measurable_prod _ fun i _ => (measurable_dgi g).comp (measurable_pi_apply i)
  have hd' : Measurable fun y : ι × Fin 3 → ℝ => ∏ i, dgi g fun c => y (i, c) :=
    Finset.measurable_prod _ fun i _ => (measurable_dgi g).comp (by fun_prop)
  have hm : Measurable fun (y : ι → Fin 3 → ℝ) i => Qs (g • y i) :=
    measurable_pi_lambda _ fun i => hE.comp (measurable_pi_apply i)
  have r : ∫⁻ U, F U ∂hp ν ι = ∫⁻ U, F U ∂Measure.pi (fun _ : ι => ν.restrict P) := by
    rw [← Measure.restrict_pi_pi, ← shrink (MeasurableSet.univ_pi fun _ => mP) MeasurableSet.univ (Set.subset_univ _)
      fun U hU => h0 U ?_, setLIntegral_univ]
    by_contra h
    push Not at h
    exact hU.2 fun i _ => by rw [hP]; exact h i
  rw [r, h1, lintegral_map hF hm]
  refine (lintegral_withDensity_eq_lintegral_mul _ hd (hF.comp hm)).trans ?_
  exact (mp_curry ι).lintegral_comp (hd'.mul (hF.comp (measurable_QQ g)))

end P4
