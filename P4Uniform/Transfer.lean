import P4Uniform.Haar
import P4Uniform.Tree

/-!
# The explicit kernel `WW` is the rooted Wilson transfer on `SU(2)`

For gauge-invariant functions on the links of the open cube the transfer `M D M`, defined with Haar
measure on `SU(2)`, equals the integral operator with joint kernel `WW` in the logarithmic chart.
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4

set_option linter.unusedSectionVars false

variable {m : ℕ}

/-! ### Products of charts -/

theorem lintegral_pi_prod_fin {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    ∀ (n : ℕ) (f : Fin n → X → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ y, f i y ∂μ := by
  intro n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    have hm : Measurable fun x : Fin (n + 1) → X => ∏ i, f i (x i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm _
    rw [← hs.lintegral_comp hm, Fin.prod_univ_succ, ← ih (fun i => f i.succ) fun i => hf _]
    have hm2 : Measurable fun x : Fin n → X => ∏ i, f i.succ (x i) :=
      Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
    rw [← lintegral_prod_mul (hf 0).aemeasurable hm2.aemeasurable]
    refine lintegral_congr fun q => ?_
    rw [Fin.prod_univ_succ]
    rfl

theorem lintegral_pi_prod {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : ι => μ) = ∏ i, ∫⁻ y, f i y ∂μ := by
  have hm : Measurable fun x : ι → X => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have e := Fintype.equivFin ι
  have hs := measurePreserving_piCongrLeft (fun _ : ι => μ) e.symm
  rw [← hs.lintegral_comp hm, ← e.symm.prod_comp,
    ← lintegral_pi_prod_fin μ _ (fun i => f (e.symm i)) fun i => hf _]
  refine lintegral_congr fun x => ?_
  rw [← e.symm.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  congr 1
  exact Equiv.piCongrLeft_apply_apply (fun _ : ι => X) e.symm x i

/-- Lebesgue measure on colour vectors, uncurried. -/
theorem mp_curry (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun (y : ι → Fin 3 → ℝ) (q : ι × Fin 3) => y q.1 q.2) := by
  have hm : Measurable fun (y : ι → Fin 3 → ℝ) (q : ι × Fin 3) => y q.1 q.2 := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (y : ι → Fin 3 → ℝ) (q : ι × Fin 3) => y q.1 q.2) ⁻¹' Set.univ.pi s
      = Set.univ.pi fun i => Set.univ.pi fun c => s (i, c) := by
    ext y; simp [Set.mem_pi]
  rw [this, volume_pi_pi, Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => volume_pi_pi _

/-- Group elements with scaled logarithms `y`. -/
noncomputable def EE {ι : Type*} (g : ℝ) (y : ι × Fin 3 → ℝ) : ι → SU2 :=
  fun i => Exp (g • fun c => y (i, c))

theorem measurable_EE {ι : Type*} (g : ℝ) : Measurable (EE g : (ι × Fin 3 → ℝ) → ι → SU2) := by
  refine measurable_pi_lambda _ fun i => measurable_Exp.comp (Measurable.const_smul ?_ g)
  fun_prop

/-- Density of one group variable in the scaled chart. -/
noncomputable def dg (g : ℝ) (x : Fin 3 → ℝ) : ℝ≥0∞ := ENNReal.ofReal (jg g) * dens (g • x)

theorem measurable_dg (g : ℝ) : Measurable (dg g) :=
  (measurable_dens.comp (measurable_const_smul g)).const_mul _

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Haar measure is right invariant, since `SU(2)` is compact. -/
theorem haar_right : ν.IsMulRightInvariant := ⟨fun a => by
  have hp : IsProbabilityMeasure (Measure.map (fun x => x * a) ν) :=
    Measure.isProbabilityMeasure_map (continuous_mul_const a).measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- Products of Haar measures in the logarithmic chart. -/
theorem haar_pi_chart {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g) {F : (ι → SU2) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ U, F U ∂hp ν ι = ∫⁻ y : ι × Fin 3 → ℝ, (∏ i, dg g fun c => y (i, c)) * F (EE g y) := by
  have hE : Measurable fun x : Fin 3 → ℝ => Exp (g • x) := measurable_Exp.comp (measurable_const_smul g)
  have h1 : hp ν ι = Measure.map (fun (y : ι → Fin 3 → ℝ) i => Exp (g • y i))
      ((volume : Measure (ι → Fin 3 → ℝ)).withDensity fun y => ∏ i, dg g (y i)) := by
    have hm : Measurable fun (y : ι → Fin 3 → ℝ) i => Exp (g • y i) :=
      measurable_pi_lambda _ fun i => hE.comp (measurable_pi_apply i)
    refine Measure.pi_eq fun s hs => ?_
    have hsp := MeasurableSet.univ_pi hs
    rw [Measure.map_apply hm hsp, withDensity_apply _ (hm hsp), ← lintegral_indicator (hm hsp)]
    have e : ∀ y : ι → Fin 3 → ℝ, ((fun (y : ι → Fin 3 → ℝ) i => Exp (g • y i)) ⁻¹' Set.univ.pi s).indicator
        (fun y => ∏ i, dg g (y i)) y
        = ∏ i, dg g (y i) * (s i).indicator (1 : SU2 → ℝ≥0∞) (Exp (g • y i)) := by
      intro y
      by_cases h : ∀ i, Exp (g • y i) ∈ s i
      · rw [Set.indicator_of_mem (by simpa [Set.mem_pi] using h)]
        exact prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (h i)]; simp
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_pi] using h)]
        obtain ⟨i, hi⟩ := not_forall.1 h
        exact (prod_eq_zero (mem_univ i) (by rw [Set.indicator_of_notMem hi, mul_zero])).symm
    simp only [e]
    rw [volume_pi, lintegral_pi_prod (volume : Measure (Fin 3 → ℝ))
      (f := fun i x => dg g x * (s i).indicator (1 : SU2 → ℝ≥0∞) (Exp (g • x)))
      fun i => (measurable_dg g).mul ((measurable_one.indicator (hs i)).comp hE)]
    refine prod_congr rfl fun i _ => ?_
    rw [← lintegral_indicator_one (hs i), haar_chart_scaled ν hg (measurable_one.indicator (hs i)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => by rw [dg, mul_assoc]
  have hd : Measurable fun y : ι → Fin 3 → ℝ => ∏ i, dg g (y i) :=
    Finset.measurable_prod _ fun i _ => (measurable_dg g).comp (measurable_pi_apply i)
  have hd' : Measurable fun y : ι × Fin 3 → ℝ => ∏ i, dg g fun c => y (i, c) :=
    Finset.measurable_prod _ fun i _ => (measurable_dg g).comp (by fun_prop)
  have hm : Measurable fun (y : ι → Fin 3 → ℝ) i => Exp (g • y i) :=
    measurable_pi_lambda _ fun i => hE.comp (measurable_pi_apply i)
  rw [h1, lintegral_map hF hm]
  refine (lintegral_withDensity_eq_lintegral_mul _ hd (hF.comp hm)).trans ?_
  exact (mp_curry ι).lintegral_comp (hd'.mul (hF.comp (measurable_EE g)))

/-! ### The Wilson weights on the group -/

/-- `v(U) = 1 - re U`. -/
def vS (U : SU2) : ℝ := 1 - (U : ℍ[ℝ]).re

/-- Holonomy of an elementary square. -/
noncomputable def face (U : Edge m → SU2) (f : Face m) : SU2 :=
  U (fedge f 0) * U (fedge f 1) * (U (fedge f 2))⁻¹ * (U (fedge f 3))⁻¹

/-- The multiplication `M_β = exp(-β S / 2)`, with `β = g⁻²`. -/
noncomputable def wS (g : ℝ) (U : Edge m → SU2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 / 2 * ∑ f, vS (face U f)) / g ^ 2))

/-- The one-link kernel `k_β = exp(-β v) / c_β`. -/
noncomputable def kS (g : ℝ) (U : SU2) : ℝ≥0∞ := ENNReal.ofReal (lw g U / cb g)

theorem measurable_vS : Measurable vS :=
  (continuous_re.measurable.comp measurable_subtype_coe).const_sub 1

theorem vS_conj (a x : SU2) : vS (a * x * a⁻¹) = vS x := by
  have h : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by
    simp only [Quaternion.re_mul]; ring
  unfold vS
  rw [Metric.unitSphere.coe_mul, h, ← Metric.unitSphere.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]

theorem measurable_wS (g : ℝ) : Measurable (wS g : (Edge m → SU2) → ℝ≥0∞) := by
  unfold wS face
  have : ∀ f : Face m, Measurable fun U : Edge m → SU2 =>
      vS (U (fedge f 0) * U (fedge f 1) * (U (fedge f 2))⁻¹ * (U (fedge f 3))⁻¹) :=
    fun f => measurable_vS.comp (by fun_prop)
  fun_prop

theorem wS_inv (g : ℝ) (h : Vx m → SU2) (U : Edge m → SU2) : wS g (act h U) = wS g U := by
  unfold wS
  congr 5
  refine sum_congr rfl fun f _ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := fedge_closed f
  rw [← vS_conj (h (src (fedge f 0))) (face U f)]
  congr 1
  simp only [face, act, h2, h3, h4, ← h1]
  group

/-! ### Matching with `WW` -/

/-- The chart where all scaled logarithms are principal. -/
def chart (m : ℕ) (g : ℝ) : Set (Om m) :=
  {p | (∀ e, nrm (g • zv p e) < Real.pi) ∧ (∀ e, nrm (g • zv' p e) < Real.pi)
    ∧ ∀ v, nrm (g • tv p v) < Real.pi}

/-- Half density of one chord. -/
noncomputable def hd (g : ℝ) (x : Fin 3 → ℝ) : ℝ≥0∞ :=
  if nrm (g • x) < Real.pi then ENNReal.ofReal (√(jg g) * Real.sinc (g * nrm x)) else 0

/-- The isometry from functions of the chords to `L²(dz)`: composition with the chart and
multiplication by the half density. -/
noncomputable def hat (g : ℝ) (φ : (Edge m → SU2) → ℝ≥0∞) (z : XX m) : ℝ≥0∞ :=
  (∏ e : Chord m, hd g fun c => z (e, c)) * φ (ext (EE g z))

theorem nrm_smul' {g : ℝ} (hg : 0 < g) (x : Fin 3 → ℝ) : nrm (g • x) = g * nrm x := nrm_smul hg.le x

theorem sinc_nonneg {s : ℝ} (h0 : 0 ≤ s) (h : s < Real.pi) : 0 ≤ Real.sinc s := by
  rcases h0.eq_or_lt with h1 | h1
  · simp [← h1]
  · rw [Real.sinc_of_ne_zero h1.ne']
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 h.le) h0

theorem hd_sq {g : ℝ} (hg : 0 < g) (x : Fin 3 → ℝ) : hd g x * hd g x = dg g x := by
  have hj : 0 ≤ jg g := by unfold jg; positivity
  unfold hd dg dens
  by_cases h : nrm (g • x) < Real.pi
  · rw [if_pos h, if_pos h, nrm_smul' hg, ← ENNReal.ofReal_mul hj, ← ENNReal.ofReal_mul]
    · congr 1
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hj]; ring
    · rw [nrm_smul' hg] at h
      exact mul_nonneg (Real.sqrt_nonneg _) (sinc_nonneg (mul_nonneg hg.le (nrm_nonneg _)) h)
  · simp [h]

/-- Coordinates of the group elements entering a word. -/
theorem coe_ext1 (g : ℝ) (p : Om m) (e : Edge m) :
    ((ext (EE g p.1) e : SU2) : ℍ[ℝ]) = qexp fun c => g * z1 e c p := by
  by_cases h : IsTree e
  · have : qexp (fun c => g * z1 e c p) = 1 := by
      ext <;> simp [qexp, z1_tree h, nrm]
    rw [this]; simp [ext, h]
  · simp only [ext, h, not_false_eq_true, dite_true]
    change qexp _ = _
    congr 1; funext c
    rw [z1_chord ⟨e, h⟩]; rfl

theorem coe_ext2 (g : ℝ) (p : Om m) (e : Edge m) :
    ((ext (EE g p.2.1) e : SU2) : ℍ[ℝ]) = qexp fun c => g * z2 e c p := by
  by_cases h : IsTree e
  · have : qexp (fun c => g * z2 e c p) = 1 := by
      ext <;> simp [qexp, z2_tree h, nrm]
    rw [this]; simp [ext, h]
  · simp only [ext, h, not_false_eq_true, dite_true]
    change qexp _ = _
    congr 1; funext c
    rw [z2_chord ⟨e, h⟩]; rfl

theorem coe_rt (g : ℝ) (p : Om m) (v : Vx m) :
    ((rt (EE g p.2.2) v : SU2) : ℍ[ℝ]) = qexp fun c => g * tt v c p := by
  by_cases h : v = 0
  · subst h
    have : qexp (fun c => g * tt (0 : Vx m) c p) = 1 := by
      ext <;> simp [qexp, tt_root, nrm]
    rw [this]; simp [rt]
  · simp only [rt, ne_eq, h, not_false_eq_true, dite_true]
    change qexp _ = _
    congr 1; funext c
    rw [tt_nonroot ⟨v, h⟩]; rfl

theorem coe_inv' {U : SU2} {a : Fin 3 → ℝ} (h : (U : ℍ[ℝ]) = qexp a) :
    ((U⁻¹ : SU2) : ℍ[ℝ]) = qexp fun c => -a c := by
  rw [Metric.unitSphere.coe_inv, h, qexp_neg]
  change (normSq (qexp a))⁻¹ • star (qexp a) = _
  rw [qexp_unit]; simp

theorem word_edge (g : ℝ) (p : Om m) (e : Edge m) :
    vS (rt (EE g p.2.2) (src e) * ext (EE g p.2.1) e * (rt (EE g p.2.2) (tgt e))⁻¹
      * (ext (EE g p.1) e)⁻¹) = vw fun i c => g * wd p (Sum.inl e) i c := by
  unfold vS vw
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul,
    coe_inv' (coe_rt g p _), coe_inv' (coe_ext1 g p _), coe_rt, coe_ext2]
  simp [wd, word]

theorem word_face1 (g : ℝ) (p : Om m) (f : Face m) :
    vS (face (ext (EE g p.1)) f) = vw fun i c => g * wd p (Sum.inr (Sum.inl f)) i c := by
  unfold vS vw face
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul,
    coe_inv' (coe_ext1 g p _), coe_inv' (coe_ext1 g p _), coe_ext1, coe_ext1]
  simp [wd, word, sgn]

theorem word_face2 (g : ℝ) (p : Om m) (f : Face m) :
    vS (face (ext (EE g p.2.1)) f) = vw fun i c => g * wd p (Sum.inr (Sum.inr f)) i c := by
  unfold vS vw face
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul,
    coe_inv' (coe_ext2 g p _), coe_inv' (coe_ext2 g p _), coe_ext2, coe_ext2]
  simp [wd, word, sgn]

include ν in
theorem cb_pos {g : ℝ} (hg : 0 < g) : 0 < cb g := by
  rw [← ENNReal.ofReal_pos, cb_eq_haar ν hg, lintegral_pos_iff_support (measurable_lw g).ennreal_ofReal]
  have : Function.support (fun U => ENNReal.ofReal (lw g U)) = Set.univ := by
    ext U; simp [lw, Real.exp_pos]
  rw [this]; simp

include ν in
/-- All Wilson weights together. -/
theorem weights {g : ℝ} (hg : 0 < g) (p : Om m) :
    wS g (ext (EE g p.1)) * (∏ e, kS g (rt (EE g p.2.2) (src e) * ext (EE g p.2.1) e
      * (rt (EE g p.2.2) (tgt e))⁻¹ * (ext (EE g p.1) e)⁻¹)) * wS g (ext (EE g p.2.1))
    = ENNReal.ofReal ((cb g ^ Fintype.card (Edge m))⁻¹ * Real.exp (-action g p)) := by
  have hc := cb_pos ν hg
  have h1 : ∀ e, kS g (rt (EE g p.2.2) (src e) * ext (EE g p.2.1) e
      * (rt (EE g p.2.2) (tgt e))⁻¹ * (ext (EE g p.1) e)⁻¹)
      = ENNReal.ofReal (Real.exp (-(vw fun i c => g * wd p (Sum.inl e) i c) / g ^ 2) * (cb g)⁻¹) := by
    intro e
    rw [← word_edge, kS, lw, vS, div_eq_mul_inv, neg_div]
  simp only [h1, wS, word_face1, word_face2]
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ => by positivity, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, inv_pow]
  rw [show ∀ a b c d : ℝ, a * (b * c) * d = c * (a * b * d) by intros; ring, ← Real.exp_add,
    ← Real.exp_add]
  congr 2
  rw [action, ← sum_div, sum_neg_distrib]
  ring

set_option maxHeartbeats 1000000 in
/-- **The explicit kernel is the Wilson transfer.**

`φ` and `ψ` are gauge-invariant functions of the links of the open cube, `ν` is normalized Haar
measure on `SU(2)`, and `β = g⁻²`. The left side is `⟨φ, M D M ψ⟩` on `L²(SU(2)^E)`; the right side is
the integral of `WW`, cut to the principal chart, between the images of `φ` and `ψ` in `L²(dz)`. -/
theorem wilson_transfer {g : ℝ} (hg : 0 < g) {φ ψ : (Edge m → SU2) → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφi : ∀ h U, φ (act h U) = φ U) (hψi : ∀ h U, ψ (act h U) = ψ U) :
    ∫⁻ U, ∫⁻ U', φ U * ker (kS g) (wS g) U U' * ψ U' ∂hp ν (Edge m) ∂hp ν (Edge m)
      = ∫⁻ z, ∫⁻ z', ∫⁻ t, hat g φ z * (chart m g).indicator (fun p => ENNReal.ofReal (WW m g p)) (z, z', t)
          * hat g ψ z' := by
  haveI := haar_right ν
  have hk : Measurable (kS g) := ((measurable_lw g).div_const _).ennreal_ofReal
  have hkc : ∀ a x, kS g (a * x * a⁻¹) = kS g x := by
    intro a x
    have := vS_conj a x
    unfold vS at this
    unfold kS lw
    rw [this]
  rw [transfer_tree ν hk hkc (measurable_wS g) (wS_inv g) hφ hψ hφi hψi]
  -- measurability of the group integrand
  obtain ⟨J, hJ⟩ : ∃ J : (Chord m → SU2) × (Chord m → SU2) × (NonRoot m → SU2) → ℝ≥0∞,
      J = fun q => φ (ext q.1) * (wS g (ext q.1)
          * (∏ e, kS g (rt q.2.2 (src e) * ext q.2.1 e * (rt q.2.2 (tgt e))⁻¹ * (ext q.1 e)⁻¹))
          * wS g (ext q.2.1)) * ψ (ext q.2.1) := ⟨_, rfl⟩
  have hJm : Measurable J := by
    have a1 : Measurable fun q : (Chord m → SU2) × (Chord m → SU2) × (NonRoot m → SU2) => ext q.1 :=
      measurable_ext.comp measurable_fst
    have a2 : Measurable fun q : (Chord m → SU2) × (Chord m → SU2) × (NonRoot m → SU2) => ext q.2.1 :=
      measurable_ext.comp (measurable_fst.comp measurable_snd)
    have a3 : Measurable fun q : (Chord m → SU2) × (Chord m → SU2) × (NonRoot m → SU2) => rt q.2.2 :=
      measurable_rt.comp (measurable_snd.comp measurable_snd)
    have b1 := fun e => measurable_pi_iff.1 a1 e
    have b2 := fun e => measurable_pi_iff.1 a2 e
    have b3 := fun v => measurable_pi_iff.1 a3 v
    rw [hJ]
    refine ((hφ.comp a1).mul ((((measurable_wS g).comp a1).mul ?_).mul
      ((measurable_wS g).comp a2))).mul (hψ.comp a2)
    refine Finset.measurable_prod _ fun e _ => hk.comp ?_
    exact (((b3 (src e)).mul (b2 e)).mul (b3 (tgt e)).inv).mul (b1 e).inv
  refine Eq.trans (b := ∫⁻ P, ∫⁻ P', ∫⁻ h, J (P, P', h) ∂hp ν (NonRoot m) ∂hp ν (Chord m)
    ∂hp ν (Chord m)) (by rw [hJ]) ?_
  have m2 : Measurable fun q : (Chord m → SU2) × (Chord m → SU2) =>
      ∫⁻ h, J (q.1, q.2, h) ∂hp ν (NonRoot m) :=
    Measurable.lintegral_prod_right' (f := fun r : ((Chord m → SU2) × (Chord m → SU2)) × (NonRoot m → SU2)
      => J (r.1.1, r.1.2, r.2)) (hJm.comp (by fun_prop))
  rw [haar_pi_chart ν hg (F := fun P => ∫⁻ P', ∫⁻ h, J (P, P', h) ∂hp ν (NonRoot m) ∂hp ν (Chord m))
    m2.lintegral_prod_right']
  have fin : ∀ {ι : Type} [Fintype ι] (y : ι × Fin 3 → ℝ), (∏ i, dg g fun c => y (i, c)) ≠ ⊤ :=
    fun y => ENNReal.prod_ne_top fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine lintegral_congr fun z => ?_
  rw [haar_pi_chart ν hg (F := fun P' => ∫⁻ h, J (EE g z, P', h) ∂hp ν (NonRoot m))
    (m2.comp measurable_prodMk_left), ← lintegral_const_mul' _ _ (fin z)]
  refine lintegral_congr fun z' => ?_
  rw [haar_pi_chart ν hg (F := fun h => J (EE g z, EE g z', h))
    (hJm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))),
    ← lintegral_const_mul' _ _ (fin z'), ← lintegral_const_mul' _ _ (fin z)]
  refine lintegral_congr fun t => ?_
  have hw := weights ν hg ((z, z', t) : Om m)
  rw [hJ]
  dsimp only at hw ⊢
  rw [hw]
  have d1 : ∀ y : XX m, (∏ i : Chord m, dg g fun c => y (i, c))
      = (∏ i : Chord m, hd g fun c => y (i, c)) * ∏ i : Chord m, hd g fun c => y (i, c) := by
    intro y
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => (hd_sq hg _).symm
  rw [d1, d1, hat, hat]
  have main : (∏ i : Chord m, hd g fun c => z (i, c)) * (∏ i : Chord m, hd g fun c => z' (i, c))
      * (∏ i : NonRoot m, dg g fun c => t (i, c))
      * ENNReal.ofReal ((cb g ^ Fintype.card (Edge m))⁻¹ * Real.exp (-action g ((z, z', t) : Om m)))
      = (chart m g).indicator (fun p => ENNReal.ofReal (WW m g p)) (z, z', t) := by
    by_cases hc : ((z, z', t) : Om m) ∈ chart m g
    · rw [Set.indicator_of_mem hc]
      obtain ⟨c1, c2, c3⟩ := hc
      have hj : 0 ≤ jg g := by unfold jg; positivity
      have hcb := (cb_pos ν hg).le
      have s1 : ∀ i : Chord m, hd g (fun c => z (i, c))
          = ENNReal.ofReal (√(jg g) * Real.sinc (g * nrm (zv ((z, z', t) : Om m) i))) :=
        fun i => if_pos (c1 i)
      have s2 : ∀ i : Chord m, hd g (fun c => z' (i, c))
          = ENNReal.ofReal (√(jg g) * Real.sinc (g * nrm (zv' ((z, z', t) : Om m) i))) :=
        fun i => if_pos (c2 i)
      have s3 : ∀ i : NonRoot m, dg g (fun c => t (i, c))
          = ENNReal.ofReal (jg g * Real.sinc (g * nrm (tv ((z, z', t) : Om m) i)) ^ 2) := by
        intro i
        rw [dg, dens, ENNReal.ofReal_mul hj]
        have := c3 i
        congr 2
        change (if nrm (g • tv ((z, z', t) : Om m) i) < Real.pi then _ else _) = _
        rw [if_pos this]
        change Real.sinc (nrm (g • tv ((z, z', t) : Om m) i)) ^ 2 = _
        rw [nrm_smul' hg]
      have n1 : ∀ i : Chord m, 0 ≤ √(jg g) * Real.sinc (g * nrm (zv ((z, z', t) : Om m) i)) :=
        fun i => mul_nonneg (Real.sqrt_nonneg _)
          (sinc_nonneg (mul_nonneg hg.le (nrm_nonneg _)) (by rw [← nrm_smul' hg]; exact c1 i))
      have n2 : ∀ i : Chord m, 0 ≤ √(jg g) * Real.sinc (g * nrm (zv' ((z, z', t) : Om m) i)) :=
        fun i => mul_nonneg (Real.sqrt_nonneg _)
          (sinc_nonneg (mul_nonneg hg.le (nrm_nonneg _)) (by rw [← nrm_smul' hg]; exact c2 i))
      have n3 : ∀ i : NonRoot m, 0 ≤ jg g * Real.sinc (g * nrm (tv ((z, z', t) : Om m) i)) ^ 2 :=
        fun i => by positivity
      have p1 := prod_nonneg fun i (_ : i ∈ (univ : Finset (Chord m))) => n1 i
      have p2 := prod_nonneg fun i (_ : i ∈ (univ : Finset (Chord m))) => n2 i
      have p3 := prod_nonneg fun i (_ : i ∈ (univ : Finset (NonRoot m))) => n3 i
      simp only [s1, s2, s3]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => n1 i, ← ENNReal.ofReal_prod_of_nonneg fun i _ => n2 i,
        ← ENNReal.ofReal_prod_of_nonneg fun i _ => n3 i, ← ENNReal.ofReal_mul p1,
        ← ENNReal.ofReal_mul (mul_nonneg p1 p2), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg p1 p2) p3)]
      congr 1
      rw [WW]; ring
    · rw [Set.indicator_of_notMem hc]
      have z0 : ∀ x : Fin 3 → ℝ, ¬ nrm (g • x) < Real.pi → hd g x = 0 := fun x hx => if_neg hx
      have z1 : ∀ x : Fin 3 → ℝ, ¬ nrm (g • x) < Real.pi → dg g x = 0 := fun x hx => by
        rw [dg, dens, if_neg hx]; simp
      simp only [chart, Set.mem_setOf_eq, not_and_or, not_forall] at hc
      rcases hc with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [prod_eq_zero (f := fun i : Chord m => hd g fun c => z (i, c)) (mem_univ i) (z0 _ hi)]; simp
      · rw [prod_eq_zero (f := fun i : Chord m => hd g fun c => z' (i, c)) (mem_univ i) (z0 _ hi)]; simp
      · rw [prod_eq_zero (f := fun i : NonRoot m => dg g fun c => t (i, c)) (mem_univ i) (z1 _ hi)]; simp
  rw [← main]
  ring

/-- `hat` preserves the `L²` norm of gauge-invariant functions. -/
theorem hat_isometry {g : ℝ} (hg : 0 < g) {φ : (Edge m → SU2) → ℝ≥0∞} (hφ : Measurable φ)
    (hφi : ∀ h U, φ (act h U) = φ U) :
    ∫⁻ U, φ U ^ 2 ∂hp ν (Edge m) = ∫⁻ z, hat g φ z ^ 2 := by
  haveI := haar_right ν
  rw [lintegral_tree_inv ν (H := fun U => φ U ^ 2) (hφ.pow_const 2) fun h U => by rw [hφi],
    haar_pi_chart ν hg (F := fun P => φ (ext P) ^ 2) ((hφ.comp measurable_ext).pow_const 2)]
  refine lintegral_congr fun z => ?_
  rw [hat, mul_pow, sq (∏ e : Chord m, hd g fun c => z (e, c)), ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => (hd_sq hg _).symm

/-- A normalized Haar measure on `SU(2)` exists, so the statements above are not empty. -/
theorem exists_haar : ∃ ν : Measure SU2, ν.IsHaarMeasure ∧ IsProbabilityMeasure ν :=
  ⟨Measure.haarMeasure ⊤, inferInstance, ⟨by
    have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts SU2))
    simpa using h⟩⟩

end P4
