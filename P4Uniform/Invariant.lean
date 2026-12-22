import P4Uniform.Cut

/-!
# Simultaneous adjoint invariance

The image of the gauge-invariant functions under `hatR` is exactly the set of functions on the chart
invariant under simultaneous conjugation. The norm of an invariant nonnegative kernel on all of
`L²(dz)` equals its norm on the invariant subspace. Together with `kernel_main` this gives formula (1).
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4

set_option linter.unusedSectionVars false

variable {m : ℕ}

/-! ### The adjoint action on `ℝ³` -/

/-- Matrix of `x ↦ a x a⁻¹` on imaginary quaternions. -/
def rot (a : SU2) : Matrix (Fin 3) (Fin 3) ℝ :=
  let q : ℍ[ℝ] := a
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

/-- Adjoint action. -/
def Ad (a : SU2) (x : Fin 3 → ℝ) : Fin 3 → ℝ := (rot a).mulVec x

/-- Imaginary part. -/
def im3 (U : SU2) : Fin 3 → ℝ := ![(U : ℍ[ℝ]).imI, (U : ℍ[ℝ]).imJ, (U : ℍ[ℝ]).imK]

theorem unit_sq (a : SU2) : (a : ℍ[ℝ]).re ^ 2 + (a : ℍ[ℝ]).imI ^ 2 + (a : ℍ[ℝ]).imJ ^ 2
    + (a : ℍ[ℝ]).imK ^ 2 = 1 := by
  have h1 := Quaternion.normSq_eq_norm_mul_self (a : ℍ[ℝ])
  rw [norm_eq_of_mem_sphere, Quaternion.normSq_def'] at h1
  linarith

theorem coe_inv_star (a : SU2) : ((a⁻¹ : SU2) : ℍ[ℝ]) = star (a : ℍ[ℝ]) := by
  rw [Metric.unitSphere.coe_inv]
  have h1 := Quaternion.normSq_eq_norm_mul_self (a : ℍ[ℝ])
  rw [norm_eq_of_mem_sphere] at h1
  change (normSq (a : ℍ[ℝ]))⁻¹ • star (a : ℍ[ℝ]) = _
  rw [h1]; simp

theorem Ad_mul (a b : SU2) (x : Fin 3 → ℝ) : Ad (a * b) x = Ad a (Ad b x) := by
  funext c
  fin_cases c <;>
    simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Metric.unitSphere.coe_mul,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- Conjugation acts on the imaginary part by `Ad`. -/
theorem im3_conj (a U : SU2) : im3 (a * U * a⁻¹) = Ad a (im3 U) := by
  have h : ((a * U * a⁻¹ : SU2) : ℍ[ℝ]) = (a : ℍ[ℝ]) * (U : ℍ[ℝ]) * star (a : ℍ[ℝ]) := by
    rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, coe_inv_star]
  unfold im3
  rw [h]
  funext c
  fin_cases c <;>
    simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      <;> ring

theorem re_conj (a U : SU2) : ((a * U * a⁻¹ : SU2) : ℍ[ℝ]).re = (U : ℍ[ℝ]).re := by
  have := vS_conj a U; unfold vS at this; linarith

theorem Ad_inner (a : SU2) (x : Fin 3 → ℝ) : ∑ c, Ad a x c ^ 2 = ∑ c, x c ^ 2 := by
  have h := unit_sq a
  have : ∑ c, Ad a x c ^ 2 = ((a : ℍ[ℝ]).re ^ 2 + (a : ℍ[ℝ]).imI ^ 2 + (a : ℍ[ℝ]).imJ ^ 2
      + (a : ℍ[ℝ]).imK ^ 2) ^ 2 * ∑ c, x c ^ 2 := by
    simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  rw [this, h]; ring

theorem nrm_Ad (a : SU2) (x : Fin 3 → ℝ) : nrm (Ad a x) = nrm x := by unfold nrm; rw [Ad_inner]

theorem Ad_smul (a : SU2) (s : ℝ) (x : Fin 3 → ℝ) : Ad a (s • x) = s • Ad a x :=
  Matrix.mulVec_smul _ _ _

theorem det_rot (a : SU2) : (rot a).det = 1 := by
  have h := unit_sq a
  have : (rot a).det = ((a : ℍ[ℝ]).re ^ 2 + (a : ℍ[ℝ]).imI ^ 2 + (a : ℍ[ℝ]).imJ ^ 2
      + (a : ℍ[ℝ]).imK ^ 2) ^ 3 := by
    rw [Matrix.det_fin_three]; simp [rot]; ring
  rw [this, h]; norm_num

theorem measurable_Ad' : Measurable fun q : SU2 × (Fin 3 → ℝ) => Ad q.1 q.2 := by
  have h0 : Measurable fun q : SU2 × (Fin 3 → ℝ) => (q.1 : ℍ[ℝ]).re :=
    (Quaternion.continuous_re.comp (continuous_subtype_val.comp continuous_fst)).measurable
  have h1 : Measurable fun q : SU2 × (Fin 3 → ℝ) => (q.1 : ℍ[ℝ]).imI :=
    (Quaternion.continuous_imI.comp (continuous_subtype_val.comp continuous_fst)).measurable
  have h2 : Measurable fun q : SU2 × (Fin 3 → ℝ) => (q.1 : ℍ[ℝ]).imJ :=
    (Quaternion.continuous_imJ.comp (continuous_subtype_val.comp continuous_fst)).measurable
  have h3 : Measurable fun q : SU2 × (Fin 3 → ℝ) => (q.1 : ℍ[ℝ]).imK :=
    (Quaternion.continuous_imK.comp (continuous_subtype_val.comp continuous_fst)).measurable
  refine measurable_pi_lambda _ fun c => ?_
  fin_cases c <;> simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> fun_prop

theorem Ad_eq (a : SU2) : Ad a = ⇑(Matrix.toLin' (rot a)) := by funext x; simp [Ad]

theorem measurable_Ad (a : SU2) : Measurable (Ad a) := by
  rw [Ad_eq]; exact (LinearMap.continuous_of_finiteDimensional _).measurable

theorem mp_Ad (a : SU2) : MeasurePreserving (Ad a) := by
  refine ⟨measurable_Ad a, ?_⟩
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := rot a) (by rw [det_rot]; norm_num)
  rw [det_rot, ← Ad_eq] at this
  simpa using this

/-! ### The action on families of vectors -/

/-- Simultaneous adjoint action. -/
def adv {ι : Type*} (a : SU2) (y : ι × Fin 3 → ℝ) : ι × Fin 3 → ℝ :=
  fun q => Ad a (fun c => y (q.1, c)) q.2

theorem adv_mul {ι : Type*} (a b : SU2) (y : ι × Fin 3 → ℝ) : adv (a * b) y = adv a (adv b y) := by
  funext q; exact congrFun (Ad_mul a b _) q.2

theorem measurable_adv' {ι : Type*} : Measurable fun q : SU2 × (ι × Fin 3 → ℝ) => adv q.1 q.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  have h1 : Measurable fun q : SU2 × (ι × Fin 3 → ℝ) => (q.1, fun c => q.2 (i.1, c)) :=
    measurable_fst.prodMk (by fun_prop)
  have h2 := Measurable.comp (g := fun q : SU2 × (Fin 3 → ℝ) => Ad q.1 q.2) measurable_Ad' h1
  exact (measurable_pi_apply i.2).comp h2

theorem measurable_adv {ι : Type*} (a : SU2) : Measurable (adv a : (ι × Fin 3 → ℝ) → _) := by
  refine measurable_pi_lambda _ fun i => ?_
  have h1 : Measurable fun q : ι × Fin 3 → ℝ => fun c => q (i.1, c) := by fun_prop
  exact (measurable_pi_apply i.2).comp ((measurable_Ad a).comp h1)

theorem mp_adv {ι : Type*} [Fintype ι] (a : SU2) :
    MeasurePreserving (adv a : (ι × Fin 3 → ℝ) → ι × Fin 3 → ℝ) := by
  have h1 : MeasurePreserving (fun (Y : ι → Fin 3 → ℝ) i => Ad a (Y i)) :=
    volume_preserving_pi fun _ => mp_Ad a
  have h2 := (mp_curry ι).comp h1
  refine ⟨measurable_adv a, ?_⟩
  conv_lhs => rw [← (mp_curry ι).map_eq]
  rw [Measure.map_map (measurable_adv a) (mp_curry ι).measurable]
  exact h2.map_eq

/-- Functions invariant under simultaneous conjugation. -/
def Inv {α : Type*} (f : XX m → α) : Prop := ∀ a z, f (adv a z) = f z

/-! ### The Gaussian kernel is invariant -/

/-- The action on the joint space. -/
def adO (a : SU2) (p : Om m) : Om m := (adv a p.1, adv a p.2.1, adv a p.2.2)

theorem mp_adO (a : SU2) : MeasurePreserving (adO a : Om m → Om m) :=
  (mp_adv a).prod ((mp_adv a).prod (mp_adv a))

theorem Ad_apply (a : SU2) (x : Fin 3 → ℝ) (c : Fin 3) : Ad a x c = ∑ k, rot a c k * x k := rfl

theorem z1_ad (a : SU2) (e : Edge m) (c : Fin 3) (p : Om m) :
    z1 e c (adO a p) = Ad a (fun k => z1 e k p) c := by
  by_cases h : IsTree e
  · simp [z1_tree h, Ad_apply]
  · simp only [z1_chord ⟨e, h⟩]; rfl

theorem z2_ad (a : SU2) (e : Edge m) (c : Fin 3) (p : Om m) :
    z2 e c (adO a p) = Ad a (fun k => z2 e k p) c := by
  by_cases h : IsTree e
  · simp [z2_tree h, Ad_apply]
  · simp only [z2_chord ⟨e, h⟩]; rfl

theorem tt_ad (a : SU2) (v : Vx m) (c : Fin 3) (p : Om m) :
    tt v c (adO a p) = Ad a (fun k => tt v k p) c := by
  by_cases h : v = 0
  · subst h; simp [tt_root, Ad_apply]
  · simp only [tt_nonroot ⟨v, h⟩]; rfl

theorem sq_ad {ι : Type*} [Fintype ι] (a : SU2) (x : ι → Fin 3 → ℝ) :
    ∑ q : ι × Fin 3, Ad a (x q.1) q.2 ^ 2 = ∑ q : ι × Fin 3, x q.1 q.2 ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Ad_inner a _

theorem Gm_ad (a : SU2) (p : Om m) : Gm m (adO a p) = Gm m p := by
  have h1 : nxi (adO a p) = nxi p := by
    unfold nxi
    rw [← sq_ad a fun e c => xi e c p]
    refine sum_congr rfl fun q _ => ?_
    congr 1
    rw [xi_eq, z1_ad, z2_ad, tt_ad, tt_ad]
    simp only [Ad_apply, xi_eq, Fin.sum_univ_three]; ring
  have h2 : nF1 (adO a p) = nF1 p := by
    unfold nF1
    rw [← sq_ad a fun e c => F1 e c p]
    refine sum_congr rfl fun q _ => ?_
    congr 1
    rw [F1_eq, curl_eq]
    simp only [z1_ad, Ad_apply, F1_eq, curl_eq, Fin.sum_univ_three]; ring
  have h3 : nF2 (adO a p) = nF2 p := by
    unfold nF2
    rw [← sq_ad a fun e c => F2 e c p]
    refine sum_congr rfl fun q _ => ?_
    congr 1
    rw [F2_eq, curl_eq]
    simp only [z2_ad, Ad_apply, F2_eq, curl_eq, Fin.sum_univ_three]; ring
  rw [Gm_eq, Gm_eq, h1, h2, h3]

/-! ### The norm on invariants -/

/-- Operator norm on the functions invariant under simultaneous conjugation. -/
noncomputable def opI (w : Om m → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : XX m → ℝ≥0∞) (φ : XX m → ℝ≥0∞) (_ : Test volume f) (_ : Test volume φ) (_ : Inv f)
    (_ : Inv φ), form volume volume w f φ

/-- Quadratic mean over the group. -/
noncomputable def qm (ν : Measure SU2) (f : XX m → ℝ≥0∞) (z : XX m) : ℝ≥0∞ :=
  (∫⁻ a, f (adv a z) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem qm_inv (f : XX m → ℝ≥0∞) : Inv (qm ν f) := by
  haveI := haar_right ν
  intro b z
  unfold qm
  congr 1
  simp only [← adv_mul]
  exact lintegral_mul_right_eq_self (fun a => f (adv a z) ^ (2 : ℝ)) b

theorem qm_test {f : XX m → ℝ≥0∞} (hf : Test volume f) : Test volume (qm ν f) := by
  have hm : Measurable fun q : XX m × SU2 => f (adv q.2 q.1) ^ (2 : ℝ) :=
    (hf.1.comp (measurable_adv'.comp measurable_swap)).pow_const _
  refine ⟨hm.lintegral_prod_right'.pow_const _, ?_⟩
  have e : ∀ z, qm ν f z ^ 2 = ∫⁻ a, f (adv a z) ^ (2 : ℝ) ∂ν := fun z => by
    rw [qm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simp only [e]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have : ∀ a : SU2, ∫⁻ z : XX m, f (adv a z) ^ (2 : ℝ) = ∫⁻ z, f z ^ 2 := fun a => by
    rw [(mp_adv a).lintegral_comp (f := fun z => f z ^ (2 : ℝ)) (hf.1.pow_const _)]
    simp
  simp only [this]
  simpa using hf.2

theorem meas_ad {f : XX m → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry fun (a : SU2) (z : XX m) => f (adv a z)) :=
  hf.comp measurable_adv'

theorem meas_ad2 {f : XX m → ℝ≥0∞} (hf : Measurable f) (z : XX m) :
    Measurable fun a : SU2 => f (adv a z) := (meas_ad hf).of_uncurry_right (y := z)

set_option maxHeartbeats 1000000 in
/-- **The norm of an invariant nonnegative kernel is attained on invariant functions.** -/
theorem opN_eq_opI {w : Om m → ℝ≥0∞} (hw : Measurable w) (hi : ∀ a p, w (adO a p) = w p) :
    opN (volume : Measure (XX m)) (volume : Measure (TT m)) w = opI w := by
  obtain ⟨ν, _, _⟩ := exists_haar
  refine le_antisymm (opN_le fun f φ hf hφ => ?_) ?_
  · have hf1 := hf.1
    have hφ1 := hφ.1
    have hfa : Measurable fun q : Om m × SU2 => f (adv q.2 q.1.1) :=
      Measurable.comp (g := Function.uncurry fun (a : SU2) (z : XX m) => f (adv a z))
        (f := fun q : Om m × SU2 => (q.2, q.1.1)) (meas_ad hf1)
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have hφa : Measurable fun q : Om m × SU2 => φ (adv q.2 q.1.2.1) :=
      Measurable.comp (g := Function.uncurry fun (a : SU2) (z : XX m) => φ (adv a z))
        (f := fun q : Om m × SU2 => (q.2, q.1.2.1)) (meas_ad hφ1)
        (measurable_snd.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    have hG : Measurable fun q : Om m × SU2 => f (adv q.2 q.1.1) * w q.1 * φ (adv q.2 q.1.2.1) :=
      (hfa.mul (hw.comp measurable_fst)).mul hφa
    have h1 : ∀ a : SU2, form volume volume w f φ
        = ∫⁻ p : Om m, f (adv a p.1) * w p * φ (adv a p.2.1) := by
      intro a
      have hF : Measurable fun p : Om m => f p.1 * w p * φ p.2.1 := by fun_prop
      refine ((mp_adO a).lintegral_comp hF).symm.trans (lintegral_congr fun p => ?_)
      rw [hi]; rfl
    calc form volume volume w f φ = ∫⁻ _a : SU2, form volume volume w f φ ∂ν := by simp
      _ = ∫⁻ a : SU2, (∫⁻ p : Om m, f (adv a p.1) * w p * φ (adv a p.2.1)) ∂ν :=
          lintegral_congr fun a => h1 a
      _ = ∫⁻ p : Om m, (∫⁻ a : SU2, f (adv a p.1) * w p * φ (adv a p.2.1) ∂ν) :=
          (lintegral_lintegral_swap hG.aemeasurable).symm
      _ ≤ ∫⁻ p : Om m, qm ν f p.1 * w p * qm ν φ p.2.1 := by
          refine lintegral_mono fun p => ?_
          have m1 : Measurable fun a : SU2 => f (adv a p.1) := meas_ad2 hf1 p.1
          have m2 : Measurable fun a : SU2 => φ (adv a p.2.1) := meas_ad2 hφ1 p.2.1
          have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
            m1.aemeasurable m2.aemeasurable
          calc ∫⁻ a : SU2, f (adv a p.1) * w p * φ (adv a p.2.1) ∂ν
              = w p * ∫⁻ a : SU2, f (adv a p.1) * φ (adv a p.2.1) ∂ν := by
                rw [← lintegral_const_mul (w p) (f := fun a : SU2 => f (adv a p.1) * φ (adv a p.2.1)) (m1.mul m2)]
                exact lintegral_congr fun a => by ring
            _ ≤ w p * (qm ν f p.1 * qm ν φ p.2.1) := by gcongr; exact hh
            _ = _ := by ring
      _ ≤ opI w := le_iSup_of_le (qm ν f) (le_iSup_of_le (qm ν φ) (le_iSup_of_le (qm_test ν hf)
          (le_iSup_of_le (qm_test ν hφ) (le_iSup_of_le (qm_inv ν f)
            (le_iSup_of_le (qm_inv ν φ) le_rfl)))))
  · exact iSup_le fun f => iSup_le fun φ => iSup_le fun hf => iSup_le fun hφ => iSup_le fun _ =>
      iSup_le fun _ => form_le_opN w hf hφ

/-- `Λ` on all of `L²(dz)` equals `Λ` on the invariant subspace. -/
theorem Lam_inv (m : ℕ) :
    opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) = opI (Gm m) :=
  opN_eq_opI measurable_Gm Gm_ad

/-! ### Chord holonomies under gauge transformations -/

section gauge

variable {G : Type*} [Group G]

theorem pr_tele (a : ℕ → G) (f f' : ℕ → G) :
    ∀ n, (∀ i < n, f' i = a i * f i * (a (i + 1))⁻¹) → pr f' n = a 0 * pr f n * (a n)⁻¹ := by
  intro n
  induction n with
  | zero => intro _; simp [pr]
  | succ n ih =>
    intro h
    rw [pr, pr, ih fun i hi => h i (by omega), h n (by omega)]
    group

theorem kk_act (h : Vx m → G) (U : Edge m → G) (v : Vx m) :
    kk (act h U) v = h 0 * kk U v * (h v)⁻¹ := by
  obtain ⟨i, j, k⟩ := v
  have key : ∀ (b : Fin (m + 1) → G) (f f' : ℕ → G) (n : Fin (m + 1)),
      (∀ l (hl : l < m), f' l = b (Fin.castSucc ⟨l, hl⟩) * f l * (b (Fin.succ ⟨l, hl⟩))⁻¹) →
      pr f' n = b 0 * pr f n * (b n)⁻¹ := by
    intro b f f' n hb
    have := pr_tele (fun l => if hl : l < m + 1 then b ⟨l, hl⟩ else 1) f f' n fun l hl => by
      have h1 : l < m := by have := n.2; omega
      rw [hb l h1, dif_pos (by omega), dif_pos (by omega)]; rfl
    rw [this, dif_pos (by omega), dif_pos n.2]; rfl
  have e1 := key (fun l => h (0, 0, l)) (fun n => if h : n < m then U (ez 0 0 ⟨n, h⟩) else 1)
    (fun n => if h' : n < m then act h U (ez 0 0 ⟨n, h'⟩) else 1) k fun l hl => by
      simp [hl, act, src, tgt]
  have e2 := key (fun l => h (0, l, k)) (fun n => if h : n < m then U (ey 0 ⟨n, h⟩ k) else 1)
    (fun n => if h' : n < m then act h U (ey 0 ⟨n, h'⟩ k) else 1) j fun l hl => by
      simp [hl, act, src, tgt]
  have e3 := key (fun l => h (l, j, k)) (fun n => if h : n < m then U (ex ⟨n, h⟩ j k) else 1)
    (fun n => if h' : n < m then act h U (ex ⟨n, h'⟩ j k) else 1) i fun l hl => by
      simp [hl, act, src, tgt]
  simp only [kk]
  rw [e1, e2, e3, show (0 : Vx m) = (0, 0, 0) from rfl]
  group

theorem hol_act (h : Vx m → G) (U : Edge m → G) :
    hol (act h U) = fun e => h 0 * hol U e * (h 0)⁻¹ := by
  funext e
  simp only [hol, act, kk_act]
  group

theorem kk_ext (P : {e : Edge m // ¬ IsTree e} → G) : kk (ext P) = 1 := by
  rw [kk_congr (U' := fun _ => (1 : G)) fun e he => by simp [ext, he]]
  have : ∀ n, pr (fun _ => (1 : G)) n = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [pr, ih]
  funext v
  simp [kk, this]

theorem hol_ext (P : {e : Edge m // ¬ IsTree e} → G) : hol (ext P) = P := by
  funext e
  simp [hol, act, kk_ext, ext, e.2]

end gauge

/-! ### The principal logarithm -/

/-- Principal logarithm on `SU(2)`. -/
noncomputable def Lg (U : SU2) : Fin 3 → ℝ :=
  (Real.sinc (Real.arccos (U : ℍ[ℝ]).re))⁻¹ • im3 U

theorem sinc_pos' {s : ℝ} (h0 : 0 ≤ s) (h : s < Real.pi) : 0 < Real.sinc s := by
  rcases h0.eq_or_lt with h1 | h1
  · simp [← h1]
  · rw [Real.sinc_of_ne_zero h1.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 h) h1

theorem Lg_Exp {x : Fin 3 → ℝ} (h : nrm x < Real.pi) : Lg (Exp x) = x := by
  have h1 : ((Exp x : SU2) : ℍ[ℝ]).re = Real.cos (nrm x) := rfl
  have h2 : im3 (Exp x) = Real.sinc (nrm x) • x := by
    funext c; fin_cases c <;> simp [im3, Exp, qexp]
  rw [Lg, h1, Real.arccos_cos (nrm_nonneg x) h.le, h2, smul_smul,
    inv_mul_cancel₀ (sinc_pos' (nrm_nonneg x) h).ne', one_smul]

theorem Lg_conj (a U : SU2) : Lg (a * U * a⁻¹) = Ad a (Lg U) := by
  rw [Lg, Lg, re_conj, im3_conj, Ad_smul]

theorem measurable_Lg : Measurable Lg := by
  have h0 : Measurable fun U : SU2 => (U : ℍ[ℝ]).re :=
    (Quaternion.continuous_re.comp continuous_subtype_val).measurable
  have h1 : Measurable im3 := by
    refine measurable_pi_lambda _ fun c => ?_
    fin_cases c
    · exact (Quaternion.continuous_imI.comp continuous_subtype_val).measurable
    · exact (Quaternion.continuous_imJ.comp continuous_subtype_val).measurable
    · exact (Quaternion.continuous_imK.comp continuous_subtype_val).measurable
  exact ((Real.continuous_sinc.measurable.comp (Real.continuous_arccos.measurable.comp h0)).inv).smul h1

theorem Exp_Ad (a : SU2) (x : Fin 3 → ℝ) : Exp (Ad a x) = a * Exp x * a⁻¹ := by
  have h2 : ∀ x, im3 (Exp x) = Real.sinc (nrm x) • x := fun x => by
    funext c; fin_cases c <;> simp [im3, Exp, qexp]
  have hre : ((Exp (Ad a x) : SU2) : ℍ[ℝ]).re = ((a * Exp x * a⁻¹ : SU2) : ℍ[ℝ]).re := by
    rw [re_conj]; change Real.cos _ = Real.cos _; rw [nrm_Ad]
  have him : im3 (Exp (Ad a x)) = im3 (a * Exp x * a⁻¹) := by
    rw [im3_conj, h2, h2, Ad_smul, nrm_Ad]
  refine Subtype.ext (QuaternionAlgebra.ext hre ?_ ?_ ?_)
  · exact congrFun him 0
  · exact congrFun him 1
  · exact congrFun him 2

/-! ### The image of the gauge-invariant functions -/

/-- The chart in the chord variables. -/
def chX (m : ℕ) (g : ℝ) : Set (XX m) := {z | ∀ e : Chord m, nrm (g • fun c => z (e, c)) < Real.pi}

theorem measurableSet_chX (g : ℝ) : MeasurableSet (chX m g) := by
  have : chX m g = ⋂ e : Chord m, {z | nrm (g • fun c => z (e, c)) < Real.pi} := by
    ext z; simp [chX]
  rw [this]
  exact MeasurableSet.iInter fun e => measurableSet_lt
    (measurable_nrm.comp (Measurable.const_smul (by fun_prop) g)) measurable_const

theorem hdR_Ad (g : ℝ) (a : SU2) (x : Fin 3 → ℝ) : hdR g (Ad a x) = hdR g x := by
  unfold hdR; rw [← Ad_smul, nrm_Ad, nrm_Ad]

/-- The images of gauge-invariant functions are invariant under simultaneous conjugation. -/
theorem hatR_inv (g : ℝ) {φ : (Edge m → SU2) → ℝ} (hφi : ∀ h U, φ (act h U) = φ U) :
    Inv (hatR g φ) := by
  intro a z
  have h1 : ext (EE g (adv a z)) = act (fun _ => a) (ext (EE g z)) := by
    funext e
    by_cases h : IsTree e
    · simp [ext, act, h]
    · simp only [ext, act, h, not_false_eq_true, dite_true]
      change Exp (g • Ad a fun c => z (⟨e, h⟩, c)) = _
      rw [← Ad_smul, Exp_Ad]; rfl
  unfold hatR
  rw [h1, hφi]
  congr 1
  exact prod_congr rfl fun e _ => hdR_Ad g a _

set_option maxHeartbeats 1000000 in
/-- **Surjectivity.** Every measurable function on the chords, invariant under simultaneous
conjugation and zero outside the chart, is the image of a measurable gauge-invariant function. -/
theorem hatR_surj {g : ℝ} (hg : 0 < g) {f : XX m → ℝ} (hf : Measurable f) (hfi : Inv f)
    (h0 : ∀ z, z ∉ chX m g → f z = 0) :
    ∃ φ : (Edge m → SU2) → ℝ, Measurable φ ∧ (∀ h U, φ (act h U) = φ U) ∧ hatR g φ = f := by
  obtain ⟨LL, hLL⟩ : ∃ L : (Chord m → SU2) → XX m, L = fun P q => (g⁻¹ • Lg (P q.1)) q.2 := ⟨_, rfl⟩
  have mL : Measurable LL := by
    rw [hLL]
    exact measurable_pi_lambda _ fun q => (measurable_pi_apply q.2).comp
      ((measurable_Lg.comp (measurable_pi_apply q.1)).const_smul g⁻¹)
  have hd : Measurable (hdR g) := by
    refine Measurable.ite (measurableSet_lt (measurable_nrm.comp (measurable_const_smul g))
      measurable_const) ?_ measurable_const
    exact (Real.continuous_sinc.measurable.comp (measurable_nrm.const_mul g)).const_mul _
  obtain ⟨D, hD⟩ : ∃ D : XX m → ℝ, D = fun z => ∏ e : Chord m, hdR g fun c => z (e, c) := ⟨_, rfl⟩
  have mD : Measurable D := by
    rw [hD]; exact Finset.measurable_prod _ fun e _ => hd.comp (by fun_prop)
  have hDi : ∀ a z, D (adv a z) = D z := fun a z => by
    rw [hD]; exact prod_congr rfl fun e _ => hdR_Ad g a _
  refine ⟨fun U => f (LL (hol U)) / D (LL (hol U)),
    (hf.comp (mL.comp measurable_hol)).div (mD.comp (mL.comp measurable_hol)), fun h U => ?_, ?_⟩
  · have : LL (hol (act h U)) = adv (h 0) (LL (hol U)) := by
      rw [hol_act, hLL]
      funext q
      change (g⁻¹ • Lg (h 0 * hol U q.1 * (h 0)⁻¹)) q.2 = Ad (h 0) (g⁻¹ • Lg (hol U q.1)) q.2
      rw [Lg_conj, Ad_smul]
    change f (LL (hol (act h U))) / D (LL (hol (act h U))) = _
    rw [this, hfi (h 0) _, hDi]
  · funext z
    unfold hatR
    by_cases hz : z ∈ chX m g
    · have hL : LL (hol (ext (EE g z))) = z := by
        rw [hol_ext, hLL]
        funext q
        change (g⁻¹ • Lg (Exp (g • fun c => z (q.1, c)))) q.2 = z q
        rw [Lg_Exp (hz q.1), smul_smul, inv_mul_cancel₀ hg.ne', one_smul]
      have hDz : (∏ e : Chord m, hdR g fun c => z (e, c)) ≠ 0 := by
        refine prod_ne_zero_iff.2 fun e _ => ?_
        have := hz e
        unfold hdR
        rw [if_pos this]
        rw [nrm_smul' hg] at this
        exact (mul_pos (Real.sqrt_pos.2 (jg_pos hg))
          (sinc_pos' (mul_nonneg hg.le (nrm_nonneg _)) this)).ne'
      have e : (∏ e : Chord m, hdR g fun c => z (e, c)) = D z := by rw [hD]
      rw [e] at hDz ⊢
      change D z * (f (LL (hol (ext (EE g z)))) / D (LL (hol (ext (EE g z))))) = f z
      rw [hL]; exact mul_div_cancel₀ _ hDz
    · rw [h0 z hz]
      obtain ⟨e, he⟩ : ∃ e : Chord m, ¬ nrm (g • fun c => z (e, c)) < Real.pi := by
        by_contra hc; exact hz fun e => by_contra fun he => hc ⟨e, he⟩
      rw [prod_eq_zero (mem_univ e) (if_neg he), zero_mul]

/-! ### Formula (1) -/

set_option maxHeartbeats 1000000 in
/-- **Formula (1) of Theorem 1**, as a bound of the bilinear form on the invariant subspace.

There are `C, m₀`, independent of `m` and `β`, such that for `m ≥ m₀`, `β ≥ m¹⁰` and all real `F, H` in
the unit ball of `L²(dz)` invariant under simultaneous conjugation, not necessarily supported in the
chart: the restrictions of `F, H` to the chart are the images of gauge-invariant `φ, ψ` in the unit ball
of `L²(SU(2)^E)`, and `⟨φ, M D M ψ⟩`, which is the transfer extended by zero, differs from `⟨F, G H⟩` by
at most `(C m⁴/√β + C exp(-m^{7/4} log m / 8)) Λ`. Here `Λ = opI (Gm m)` is the norm of the Gaussian
operator on the invariant subspace. -/
theorem formula_one : ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (F H : XX m → ℝ),
    Measurable F → Measurable H → Inv F → Inv H →
    ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1 → ∫⁻ z, ENNReal.ofReal |H z| ^ 2 ≤ 1 →
    ∃ φ ψ : (Edge m → SU2) → ℝ, Measurable φ ∧ Measurable ψ ∧
      (∀ h U, φ (act h U) = φ U) ∧ (∀ h U, ψ (act h U) = ψ U) ∧
      ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1 ∧
      ∫⁻ U, ENNReal.ofReal |ψ U| ^ 2 ∂hp ν (Edge m) ≤ 1 ∧
      hatR (√β)⁻¹ φ = (chX m (√β)⁻¹).indicator F ∧ hatR (√β)⁻¹ ψ = (chX m (√β)⁻¹).indicator H ∧
      Integrable (fun q => φ q.1 * (ker (kS (√β)⁻¹) (wS (√β)⁻¹) q.1 q.2).toReal * ψ q.2)
        ((hp ν (Edge m)).prod (hp ν (Edge m))) ∧
      Integrable (fun p : Om m => F p.1 * GR m p * H p.2.1) ∧
      ‖(∫ q, φ q.1 * (ker (kS (√β)⁻¹) (wS (√β)⁻¹) q.1 q.2).toReal * ψ q.2
            ∂(hp ν (Edge m)).prod (hp ν (Edge m)))
          - ∫ p : Om m, F p.1 * GR m p * H p.2.1‖ₑ
        ≤ ENNReal.ofReal (C * m ^ 4 / √β
              + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)))
            * opI (Gm m) := by
  obtain ⟨C, m₀, hC, main⟩ := kernel_main
  refine ⟨C, max m₀ 1, hC, ?_⟩
  intro m hm β hβ ν _ _ F H hF hH hFi hHi hF2 hH2
  have hm1 : (1 : ℝ) ≤ m := (le_max_right _ _).trans hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hM := main m ((le_max_left _ _).trans hm) β hβ
  rw [Lam_inv] at hM
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = (√β)⁻¹ := ⟨_, rfl⟩
  rw [← hgdef] at hM ⊢
  have hg : 0 < g := hgdef ▸ inv_pos.2 (Real.sqrt_pos.2 hβ0)
  have hcs := measurableSet_chX (m := m) g
  have hci : ∀ a z, adv a z ∈ chX m g ↔ z ∈ chX m g := fun a z => by
    refine forall_congr' fun e => ?_
    change nrm (g • Ad a fun c => z (e, c)) < _ ↔ _
    rw [← Ad_smul, nrm_Ad]
  have lift : ∀ {F : XX m → ℝ}, Measurable F → Inv F → ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1 →
      ∃ φ : (Edge m → SU2) → ℝ, Measurable φ ∧ (∀ h U, φ (act h U) = φ U) ∧
        ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1 ∧ hatR g φ = (chX m g).indicator F := by
    intro F hF hFi hF2
    obtain ⟨φ, h1, h2, h3⟩ := hatR_surj hg (hF.indicator hcs)
      (fun a z => by
        by_cases h : z ∈ chX m g
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hci a z).2 h), hFi]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hci a z).1 h')])
      (fun z hz => Set.indicator_of_notMem hz F)
    refine ⟨φ, h1, h2, ?_, h3⟩
    rw [hat_isometry ν hg (φ := fun U => ENNReal.ofReal |φ U|) (by fun_prop) fun h U => by rw [h2]]
    simp only [hat_ofReal hg, hatR_abs hg, h3]
    refine (lintegral_mono fun z => ?_).trans hF2
    by_cases h : z ∈ chX m g
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; simp
  obtain ⟨φ, a1, a2, a3, a4⟩ := lift hF hFi hF2
  obtain ⟨ψ, b1, b2, b3, b4⟩ := lift hH hHi hH2
  obtain ⟨hi1, hi, e⟩ := transfer_real ν hg a1 b1 a2 b2 a3 b3
  have hW : ∀ p : Om m, hatR g φ p.1 * (WK m g p).toReal * hatR g ψ p.2.1
      = F p.1 * (WK m g p).toReal * H p.2.1 := by
    intro p
    by_cases hp : p ∈ chart m g
    · have c1 : p.1 ∈ chX m g := hp.1
      have c2 : p.2.1 ∈ chX m g := hp.2.1
      rw [a4, b4, Set.indicator_of_mem c1, Set.indicator_of_mem c2]
    · have : WK m g p = 0 := Set.indicator_of_notMem hp _
      rw [this]; simp
  simp only [hW] at hi e
  have t1 : Test volume fun z => ENNReal.ofReal |F z| := ⟨by fun_prop, hF2⟩
  have t2 : Test volume fun z => ENNReal.ofReal |H z| := ⟨by fun_prop, hH2⟩
  have hG0 : ∀ p : Om m, 0 ≤ GR m p := fun p => by unfold GR; positivity
  have hGt : ∀ p : Om m, (Gm m p).toReal = GR m p := fun p => by
    rw [Gm_eq_GR, ENNReal.toReal_ofReal (hG0 p)]
  have hi2 : Integrable (fun p : Om m => F p.1 * GR m p * H p.2.1) := by
    have := integrable_of_triple (μ := (volume : Measure (Om m))) (a := fun p : Om m => F p.1)
      (b := fun p : Om m => H p.2.1) (k := Gm m) (by fun_prop) (by fun_prop) measurable_Gm
      (fun p => by rw [Gm_eq_GR]; simp)
      (lt_of_le_of_lt (form_le_opN (Gm m) t1 t2) (opN_Gm_lt_top hmN))
    simpa only [hGt] using this
  refine ⟨φ, ψ, a1, b1, a2, b2, a3, b3, a4, b4, hi1, hi2, ?_⟩
  rw [e, ← integral_sub hi hi2]
  have e2 : ∀ p : Om m, F p.1 * (WK m g p).toReal * H p.2.1 - F p.1 * GR m p * H p.2.1
      = F p.1 * ((WK m g p).toReal - GR m p) * H p.2.1 := fun p => by ring
  simp only [e2]
  exact (abs_integral_le_opN (h := fun p : Om m => (WK m g p).toReal - GR m p) t1 t2).trans hM

end P4
