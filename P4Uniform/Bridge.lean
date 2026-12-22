import P4Uniform.Transfer

/-!
# One statement for the Wilson transfer operator on `SU(2)`

`wilson_comparison` and `wilson_transfer` are joined here. For real gauge-invariant functions the
matrix elements of the Haar-measure transfer and of the Gaussian operator differ by the uniform error
of `wilson_comparison` plus the two parts outside the cutoff set, which remain explicit.
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4

variable {m : ℕ}

theorem measurable_zv (e : Chord m) : Measurable fun p : Om m => zv p e := by unfold zv; fun_prop
theorem measurable_zv' (e : Chord m) : Measurable fun p : Om m => zv' p e := by unfold zv'; fun_prop
theorem measurable_tv (v : NonRoot m) : Measurable fun p : Om m => tv p v := by unfold tv; fun_prop

theorem measurable_action (g : ℝ) : Measurable (action g : Om m → ℝ) := by
  have hw : ∀ w : Word m, Measurable fun p : Om m => vw fun i c => g * wd p w i c := by
    intro w
    have h : ∀ i, Measurable fun p : Om m => fun c => g * wd p w i c := fun i =>
      measurable_pi_lambda _ fun c => (measurable_om _).const_mul g
    have hE : ∀ i, Measurable fun p : Om m => Exp fun c => g * wd p w i c :=
      fun i => measurable_Exp.comp (h i)
    have := measurable_vS.comp ((((hE 0).mul (hE 1)).mul (hE 2)).mul (hE 3))
    exact this
  unfold action
  refine ((Finset.measurable_sum _ fun e _ => hw _).add ?_ |>.add ?_).div_const _
  · exact (Finset.measurable_sum _ fun e _ => hw _).const_mul _
  · exact (Finset.measurable_sum _ fun e _ => hw _).const_mul _

theorem measurable_WW (g : ℝ) : Measurable (WW m g) := by
  have hs : ∀ {f : Om m → Fin 3 → ℝ}, Measurable f → Measurable fun p => Real.sinc (g * nrm (f p)) :=
    fun hf => Real.continuous_sinc.measurable.comp ((measurable_nrm.comp hf).const_mul g)
  unfold WW
  refine ((((Finset.measurable_prod _ fun e _ => ?_).mul (Finset.measurable_prod _ fun e _ => ?_)).mul
    (Finset.measurable_prod _ fun v _ => ?_)).mul_const _).mul (measurable_action g).neg.exp
  · exact (hs (measurable_zv e)).const_mul _
  · exact (hs (measurable_zv' e)).const_mul _
  · exact ((hs (measurable_tv v)).pow_const 2).const_mul _

theorem measurable_nF1 : Measurable (nF1 : Om m → ℝ) :=
  Finset.measurable_sum _ fun _ _ => (measurable_om _).pow_const 2
theorem measurable_nF2 : Measurable (nF2 : Om m → ℝ) :=
  Finset.measurable_sum _ fun _ _ => (measurable_om _).pow_const 2
theorem measurable_nxi : Measurable (nxi : Om m → ℝ) :=
  Finset.measurable_sum _ fun _ _ => (measurable_om _).pow_const 2

theorem measurable_GR : Measurable (GR m) := by
  have h1 := measurable_nF1 (m := m)
  have h2 := measurable_nF2 (m := m)
  have h3 := measurable_nxi (m := m)
  unfold GR; fun_prop

theorem measurableSet_Dcut (K H : ℝ) : MeasurableSet (Dcut m K H) :=
  (measurableSet_le measurable_nF1 measurable_const).inter
    ((measurableSet_le measurable_nF2 measurable_const).inter
      (measurableSet_le measurable_nxi measurable_const))

theorem measurableSet_chart (g : ℝ) : MeasurableSet (chart m g) := by
  have h : ∀ {f : Om m → Fin 3 → ℝ}, Measurable f → MeasurableSet {p | nrm (g • f p) < Real.pi} :=
    fun hf => measurableSet_lt (measurable_nrm.comp (hf.const_smul g)) measurable_const
  have e : chart m g = (⋂ e, {p | nrm (g • zv p e) < Real.pi}) ∩
      ((⋂ e, {p | nrm (g • zv' p e) < Real.pi}) ∩ ⋂ v, {p | nrm (g • tv p v) < Real.pi}) := by
    ext p; simp [chart]
  rw [e]
  exact (MeasurableSet.iInter fun e => h (measurable_zv e)).inter
    ((MeasurableSet.iInter fun e => h (measurable_zv' e)).inter
      (MeasurableSet.iInter fun v => h (measurable_tv v)))

/-- For large `m` the cutoff set lies in the principal chart. -/
theorem Dcut_subset_chart {K H g : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hg : 0 < g) (hm1 : 1 ≤ m)
    (hm : 34 * (1 + K + H) ≤ m) (hgm : g * (m : ℝ) ^ 5 ≤ 1) : Dcut m K H ⊆ chart m g := by
  intro p hp
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + K + H := ⟨_, rfl⟩
  rw [← hB] at hm
  have hB0 : 0 < B := by linarith
  have hgm3 : g * (m : ℝ) ^ 3 ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1' (by norm_num)) hg.le) hgm
  have hV : ((m : ℝ) + 1) ^ 3 ≤ 8 * m ^ 3 := by
    calc ((m : ℝ) + 1) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have k : ∀ L : ℝ, 0 ≤ L → L ≤ B → L ^ 2 * ((m : ℝ) + 1) ^ 3 ≤ 8 * B ^ 2 * m ^ 3 := by
    intro L h0 h1
    calc _ ≤ B ^ 2 * (8 * (m : ℝ) ^ 3) := by gcongr
      _ = _ := by ring
  have h1 := hp.1.trans (k K hK (by linarith))
  have h2 := hp.2.1.trans (k K hK (by linarith))
  have h3 := hp.2.2.trans (k H hH (by linarith))
  have size : ∀ a : Fin 3 → ℝ, (∀ c, ∃ i : JJ m, a c = quart i p) → nrm (g • a) < Real.pi := by
    intro a ha
    have hq : ∀ c, a c ^ 2 ≤ 96 * B ^ 2 * (m : ℝ) ^ 4 := by
      intro c
      obtain ⟨i, hi⟩ := ha c
      rw [hi]
      calc quart i p ^ 2 ≤ 4 * m * (nF1 p + nF2 p + nxi p) := quart_max i p
        _ ≤ 4 * m * (8 * B ^ 2 * m ^ 3 + 8 * B ^ 2 * m ^ 3 + 8 * B ^ 2 * m ^ 3) := by gcongr
        _ = _ := by ring
    have hn : nrm a ≤ 17 * B * (m : ℝ) ^ 2 := by
      refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans' (le_abs_self _)
      rw [nrm_sq]
      have : 0 ≤ B ^ 2 * (m : ℝ) ^ 4 := by positivity
      calc _ ≤ 288 * (B ^ 2 * (m : ℝ) ^ 4) := by linarith [hq 0, hq 1, hq 2]
        _ ≤ 289 * (B ^ 2 * (m : ℝ) ^ 4) := by linarith
        _ = _ := by ring
    have h34 : 17 * B * (m : ℝ) ^ 2 ≤ m ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_right hm (sq_nonneg (m : ℝ))
      linarith [show (m : ℝ) * m ^ 2 = m ^ 3 by ring]
    rw [nrm_smul' hg]
    calc g * nrm a ≤ g * (m ^ 3 / 2) := by gcongr; exact hn.trans h34
      _ = g * m ^ 3 / 2 := by ring
      _ ≤ 1 / 2 := by linarith
      _ < Real.pi := by linarith [Real.two_le_pi]
  exact ⟨fun e => size _ fun c => ⟨Sum.inl (e.1, c), by simp only [quart, z1_chord]; rfl⟩,
    fun e => size _ fun c => ⟨Sum.inr (Sum.inl (e.1, c)), by simp only [quart, z2_chord]; rfl⟩,
    fun v => size _ fun c => ⟨Sum.inr (Sum.inr (v.1, c)), by simp only [quart, tt_nonroot]; rfl⟩⟩

/-- The Wilson joint kernel, zero outside the principal chart. -/
noncomputable def WK (m : ℕ) (g : ℝ) : Om m → ℝ≥0∞ :=
  (chart m g).indicator fun p => ENNReal.ofReal (WW m g p)

theorem measurable_WK (g : ℝ) : Measurable (WK m g) :=
  (measurable_WW g).ennreal_ofReal.indicator (measurableSet_chart g)

theorem measurable_hd (g : ℝ) : Measurable (hd g) := by
  refine Measurable.ite (measurableSet_lt (measurable_nrm.comp (measurable_const_smul g))
    measurable_const) ?_ measurable_const
  exact ((Real.continuous_sinc.measurable.comp (measurable_nrm.const_mul g)).const_mul _).ennreal_ofReal

theorem measurable_hat (g : ℝ) {φ : (Edge m → SU2) → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (hat g φ) :=
  (Finset.measurable_prod _ fun e _ => (measurable_hd g).comp (by fun_prop)).mul
    (hφ.comp (measurable_ext.comp (measurable_EE g)))

theorem measurable_ker (g : ℝ) :
    Measurable fun q : (Edge m → SU2) × (Edge m → SU2) => ker (kS g) (wS g) q.1 q.2 := by
  have hk : Measurable (kS g) := ((measurable_lw g).div_const _).ennreal_ofReal
  unfold ker
  refine (((measurable_wS g).comp measurable_fst).mul ?_).mul ((measurable_wS g).comp measurable_snd)
  refine Finset.measurable_prod _ fun e _ => hk.comp ?_
  fun_prop

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- `wilson_transfer` with integrals over the product spaces. -/
theorem transfer_form {g : ℝ} (hg : 0 < g) {φ ψ : (Edge m → SU2) → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφi : ∀ h U, φ (act h U) = φ U) (hψi : ∀ h U, ψ (act h U) = ψ U) :
    ∫⁻ q, φ q.1 * ker (kS g) (wS g) q.1 q.2 * ψ q.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m))
      = form volume volume (WK m g) (hat g φ) (hat g ψ) := by
  have hk := measurable_ker (m := m) g
  have h1 := measurable_hat g hφ
  have h2 := measurable_hat g hψ
  have h3 := measurable_WK (m := m) g
  rw [lintegral_prod _ (by fun_prop), wilson_transfer ν hg hφ hψ hφi hψi, form]
  have m1 : Measurable fun p : Om m => hat g φ p.1 * WK m g p * hat g ψ p.2.1 := by fun_prop
  rw [lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact (lintegral_prod _ (m1.comp measurable_prodMk_left).aemeasurable).symm

/-- Real version of the half density. -/
noncomputable def hdR (g : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  if nrm (g • x) < Real.pi then √(jg g) * Real.sinc (g * nrm x) else 0

/-- The isometry on real functions. -/
noncomputable def hatR (g : ℝ) (φ : (Edge m → SU2) → ℝ) (z : XX m) : ℝ :=
  (∏ e : Chord m, hdR g fun c => z (e, c)) * φ (ext (EE g z))

theorem hdR_nonneg {g : ℝ} (hg : 0 < g) (x : Fin 3 → ℝ) : 0 ≤ hdR g x := by
  unfold hdR
  split_ifs with h
  · rw [nrm_smul' hg] at h
    exact mul_nonneg (Real.sqrt_nonneg _) (sinc_nonneg (mul_nonneg hg.le (nrm_nonneg _)) h)
  · exact le_rfl

theorem hat_ofReal {g : ℝ} (hg : 0 < g) (φ : (Edge m → SU2) → ℝ) (z : XX m) :
    hat g (fun U => ENNReal.ofReal (φ U)) z = ENNReal.ofReal (hatR g φ z) := by
  unfold hat hatR
  rw [ENNReal.ofReal_mul (prod_nonneg fun _ _ => hdR_nonneg hg _),
    ENNReal.ofReal_prod_of_nonneg fun _ _ => hdR_nonneg hg _]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  unfold hd hdR
  split_ifs <;> simp

theorem hatR_neg (g : ℝ) (φ : (Edge m → SU2) → ℝ) (z : XX m) :
    hatR g (fun U => -φ U) z = -hatR g φ z := by simp [hatR]

theorem hatR_abs {g : ℝ} (hg : 0 < g) (φ : (Edge m → SU2) → ℝ) (z : XX m) :
    hatR g (fun U => |φ U|) z = |hatR g φ z| := by
  rw [hatR, hatR, abs_mul, abs_of_nonneg (prod_nonneg fun _ _ => hdR_nonneg hg _)]

theorem measurable_hatR (g : ℝ) {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ) :
    Measurable (hatR g φ) := by
  have hd : Measurable (hdR g) := by
    refine Measurable.ite (measurableSet_lt (measurable_nrm.comp (measurable_const_smul g))
      measurable_const) ?_ measurable_const
    exact (Real.continuous_sinc.measurable.comp (measurable_nrm.const_mul g)).const_mul _
  exact (Finset.measurable_prod _ fun e _ => hd.comp (by fun_prop)).mul
    (hφ.comp (measurable_ext.comp (measurable_EE g)))

/-- Positive part of a product `a k b` with `k ≥ 0`. -/
theorem ofReal_triple (a b : ℝ) {k : ℝ≥0∞} (hk : k ≠ ⊤) :
    ENNReal.ofReal (a * k.toReal * b) = ENNReal.ofReal a * k * ENNReal.ofReal b
      + ENNReal.ofReal (-a) * k * ENNReal.ofReal (-b) := by
  have e : ∀ x y : ℝ, 0 ≤ x → ENNReal.ofReal x * k * ENNReal.ofReal y
      = ENNReal.ofReal (x * k.toReal * y) := by
    intro x y hx
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx, ENNReal.ofReal_toReal hk]
  rcases le_total 0 a with h | h
  · rw [e a b h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h)]; simp
  · rw [e (-a) (-b) (neg_nonneg.2 h), ENNReal.ofReal_of_nonpos h]; simp

/-- Integral of `a k b` through four nonnegative integrals. -/
theorem integral_triple {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : Ω → ℝ} {k : Ω → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hkm : Measurable k) (hk : ∀ x, k x ≠ ⊤)
    (hi : Integrable (fun x => a x * (k x).toReal * b x) μ) :
    ∫ x, a x * (k x).toReal * b x ∂μ
      = (∫⁻ x, ENNReal.ofReal (a x) * k x * ENNReal.ofReal (b x) ∂μ
          + ∫⁻ x, ENNReal.ofReal (-a x) * k x * ENNReal.ofReal (-b x) ∂μ).toReal
        - (∫⁻ x, ENNReal.ofReal (-a x) * k x * ENNReal.ofReal (b x) ∂μ
          + ∫⁻ x, ENNReal.ofReal (a x) * k x * ENNReal.ofReal (-b x) ∂μ).toReal := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, ← lintegral_add_left (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  congr 2
  · exact lintegral_congr fun x => ofReal_triple _ _ (hk x)
  · refine lintegral_congr fun x => ?_
    rw [show -(a x * (k x).toReal * b x) = -a x * (k x).toReal * b x by ring, ofReal_triple _ _ (hk x),
      neg_neg]

include ν in
theorem ker_le (g : ℝ) {hg : 0 < g} (U U' : Edge m → SU2) :
    ker (kS g) (wS g) U U' ≤ ENNReal.ofReal (cb g)⁻¹ ^ Fintype.card (Edge m) := by
  have hv : ∀ U : SU2, 0 ≤ vS U := by
    intro U
    have h1 := Quaternion.normSq_eq_norm_mul_self (U : ℍ[ℝ])
    rw [norm_eq_of_mem_sphere, Quaternion.normSq_def'] at h1
    unfold vS
    nlinarith [sq_nonneg (U : ℍ[ℝ]).imI, sq_nonneg (U : ℍ[ℝ]).imJ, sq_nonneg (U : ℍ[ℝ]).imK]
  have hw : ∀ U : Edge m → SU2, wS g U ≤ 1 := by
    intro U
    refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
    have := sum_nonneg fun f (_ : f ∈ (univ : Finset (Face m))) => hv (face U f)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hcb := cb_pos ν hg
  have hk : ∀ U : SU2, kS g U ≤ ENNReal.ofReal (cb g)⁻¹ := by
    intro U
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.2 hcb.le) (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (div_nonneg (hv U) (by positivity))
  unfold ker
  calc _ ≤ 1 * (∏ _e : Edge m, ENNReal.ofReal (cb g)⁻¹) * 1 := by
        gcongr
        · exact hw _
        · exact hk _
        · exact hw _
    _ = _ := by simp

/-- `∫ |f| ≤ 1` on a probability space when `∫ f² ≤ 1`. -/
theorem lintegral_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ≥0∞} (hf : ∫⁻ x, f x ^ 2 ∂μ ≤ 1) : ∫⁻ x, f x ∂μ ≤ 2 := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (1 + f x ^ 2) ∂μ := lintegral_mono fun x => by
        rcases le_total (f x) 1 with h | h
        · exact h.trans le_self_add
        · exact (le_self_pow₀ h (by norm_num)).trans le_add_self
    _ = 1 + ∫⁻ x, f x ^ 2 ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ ≤ 1 + 1 := by gcongr
    _ = 2 := by norm_num

theorem integrable_of_triple {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : Ω → ℝ}
    {k : Ω → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) (hkm : Measurable k) (hk : ∀ x, k x ≠ ⊤)
    (h : ∫⁻ x, ENNReal.ofReal |a x| * k x * ENNReal.ofReal |b x| ∂μ < ⊤) :
    Integrable (fun x => a x * (k x).toReal * b x) μ := by
  refine ⟨by fun_prop, ?_⟩
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hk x)]

/-- **The Wilson transfer on real functions.** `⟨φ, M D M ψ⟩`, with Haar measure on `SU(2)^E`, is the
matrix element of the kernel `WK` between the images of `φ` and `ψ`. -/
theorem transfer_real {g : ℝ} (hg : 0 < g) {φ ψ : (Edge m → SU2) → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφi : ∀ h U, φ (act h U) = φ U) (hψi : ∀ h U, ψ (act h U) = ψ U)
    (hφ2 : ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1)
    (hψ2 : ∫⁻ U, ENNReal.ofReal |ψ U| ^ 2 ∂hp ν (Edge m) ≤ 1) :
    Integrable (fun q => φ q.1 * (ker (kS g) (wS g) q.1 q.2).toReal * ψ q.2)
      ((hp ν (Edge m)).prod (hp ν (Edge m))) ∧
    Integrable (fun p : Om m => hatR g φ p.1 * (WK m g p).toReal * hatR g ψ p.2.1) ∧
    ∫ q, φ q.1 * (ker (kS g) (wS g) q.1 q.2).toReal * ψ q.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m))
      = ∫ p : Om m, hatR g φ p.1 * (WK m g p).toReal * hatR g ψ p.2.1 := by
  have hk := measurable_ker (m := m) g
  have hW := measurable_WK (m := m) g
  have h1 := measurable_hatR g hφ
  have h2 := measurable_hatR g hψ
  have hkt : ∀ q : (Edge m → SU2) × (Edge m → SU2), ker (kS g) (wS g) q.1 q.2 ≠ ⊤ := fun q =>
    ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ker_le ν g (hg := hg) q.1 q.2)
  have hWt : ∀ p : Om m, WK m g p ≠ ⊤ := fun p => by
    unfold WK Set.indicator; split_ifs <;> simp
  -- the four nonnegative pieces
  have piece : ∀ {a b : (Edge m → SU2) → ℝ}, Measurable a → Measurable b →
      (∀ h U, a (act h U) = a U) → (∀ h U, b (act h U) = b U) →
      ∫⁻ q, ENNReal.ofReal (a q.1) * ker (kS g) (wS g) q.1 q.2 * ENNReal.ofReal (b q.2)
        ∂(hp ν (Edge m)).prod (hp ν (Edge m))
      = ∫⁻ p : Om m, ENNReal.ofReal (hatR g a p.1) * WK m g p * ENNReal.ofReal (hatR g b p.2.1) := by
    intro a b ha hb hai hbi
    have := transfer_form ν hg ha.ennreal_ofReal hb.ennreal_ofReal
      (fun h U => by rw [hai]) (fun h U => by rw [hbi])
    simp only [form, hat_ofReal hg] at this
    exact this
  have hfin : ∫⁻ q, ENNReal.ofReal |φ q.1| * ker (kS g) (wS g) q.1 q.2 * ENNReal.ofReal |ψ q.2|
      ∂(hp ν (Edge m)).prod (hp ν (Edge m)) < ⊤ := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = ENNReal.ofReal (cb g)⁻¹ ^ Fintype.card (Edge m) := ⟨_, rfl⟩
    have hct : c ≠ ⊤ := hc ▸ ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc _ ≤ ∫⁻ q, c * (ENNReal.ofReal |φ q.1| * ENNReal.ofReal |ψ q.2|)
          ∂(hp ν (Edge m)).prod (hp ν (Edge m)) := lintegral_mono fun q => by
            have := ker_le ν g (hg := hg) q.1 q.2
            rw [← hc] at this
            calc _ ≤ ENNReal.ofReal |φ q.1| * c * ENNReal.ofReal |ψ q.2| := by gcongr
              _ = _ := by ring
      _ = c * ((∫⁻ U, ENNReal.ofReal |φ U| ∂hp ν (Edge m)) * ∫⁻ U, ENNReal.ofReal |ψ U| ∂hp ν (Edge m)) := by
          rw [lintegral_const_mul' _ _ hct, lintegral_prod_mul
            (f := fun U => ENNReal.ofReal |φ U|) (g := fun U => ENNReal.ofReal |ψ U|)
            (by fun_prop) (by fun_prop)]
      _ ≤ c * (2 * 2) := by gcongr; exacts [lintegral_le_two hφ2, lintegral_le_two hψ2]
      _ < ⊤ := ENNReal.mul_lt_top hct.lt_top (by finiteness)
  have hi2 : Integrable (fun p : Om m => hatR g φ p.1 * (WK m g p).toReal * hatR g ψ p.2.1) := by
    refine integrable_of_triple (a := fun p : Om m => hatR g φ p.1) (b := fun p : Om m => hatR g ψ p.2.1)
      (by fun_prop) (by fun_prop) hW hWt ?_
    rw [piece (a := fun U => |φ U|) (b := fun U => |ψ U|) (by fun_prop) (by fun_prop) (fun h U => by rw [hφi]) (fun h U => by rw [hψi])] at hfin
    simpa only [hatR_abs hg] using hfin
  have hi1 := integrable_of_triple (a := fun q : (Edge m → SU2) × (Edge m → SU2) => φ q.1)
    (b := fun q => ψ q.2) (by fun_prop) (by fun_prop) hk hkt hfin
  refine ⟨hi1, hi2, ?_⟩
  have hφn : ∀ h U, -φ (act h U) = -φ U := fun h U => by rw [hφi]
  have hψn : ∀ h U, -ψ (act h U) = -ψ U := fun h U => by rw [hψi]
  rw [integral_triple (a := fun q : (Edge m → SU2) × (Edge m → SU2) => φ q.1) (b := fun q => ψ q.2)
      (by fun_prop) (by fun_prop) hk hkt hi1,
    integral_triple (a := fun p : Om m => hatR g φ p.1) (b := fun p : Om m => hatR g ψ p.2.1)
      (by fun_prop) (by fun_prop) hW hWt hi2,
    piece hφ hψ hφi hψi, piece (a := fun U => -φ U) (b := fun U => -ψ U) hφ.neg hψ.neg hφn hψn,
    piece (a := fun U => -φ U) hφ.neg hψ hφn hψi, piece (b := fun U => -ψ U) hφ hψ.neg hφi hψn]
  simp only [hatR_neg]

/-- The images of unit functions are unit test functions. -/
theorem test_hatR {g : ℝ} (hg : 0 < g) {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ)
    (hφi : ∀ h U, φ (act h U) = φ U)
    (hφ2 : ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1) :
    Test volume fun z => ENNReal.ofReal |hatR g φ z| := by
  have h := measurable_hatR g hφ
  refine ⟨by fun_prop, ?_⟩
  rw [hat_isometry ν hg (φ := fun U => ENNReal.ofReal |φ U|) (by fun_prop)
    fun h U => by rw [hφi]] at hφ2
  simpa only [hat_ofReal hg, hatR_abs hg] using hφ2

/-- **Kernel form of the comparison.** The kernels of the Wilson transfer (zero outside the chart) and of
the Gaussian operator, on all of `L²(dz)`: the norm of the absolute difference is at most the uniform
relative error plus the two parts outside the cutoff set. -/
theorem kernel_split {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
      opN (volume : Measure (XX m)) (volume : Measure (TT m))
          (fun p => ENNReal.ofReal |(WK m (√β)⁻¹ p).toReal - GR m p|)
        ≤ ENNReal.ofReal (C * m ^ 4 / √β
              + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)))
            * opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m)
          + opN (volume : Measure (XX m)) (volume : Measure (TT m))
              ((Dcut m K H)ᶜ.indicator (WK m (√β)⁻¹))
          + opN (volume : Measure (XX m)) (volume : Measure (TT m)) ((Dcut m K H)ᶜ.indicator (Gm m)) := by
  obtain ⟨C, m₀, hC, main⟩ := wilson_comparison hK hH
  refine ⟨C, max m₀ (max 1 (34 * (1 + K + H))), hC, ?_⟩
  intro m hm β hβ
  obtain ⟨ν, _, _⟩ := exists_haar
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm' := (le_max_right _ _).trans hm
  have hm1 : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm'
  have hmB : 34 * (1 + K + H) ≤ m := (le_max_right _ _).trans hm'
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hsβ : 0 < √β := Real.sqrt_pos.2 hβ0
  have hM := main m hm₀ β hβ
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = (√β)⁻¹ := ⟨_, rfl⟩
  rw [← hgdef] at hM ⊢
  have hg : 0 < g := hgdef ▸ inv_pos.2 hsβ
  have hgm : g * (m : ℝ) ^ 5 ≤ 1 := by
    rw [hgdef, inv_mul_le_iff₀ hsβ, mul_one]
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]; exact hβ
  have hsub := Dcut_subset_chart hK hH hg hmN hmB hgm
  have hG0 : ∀ p : Om m, 0 ≤ GR m p := fun p => by unfold GR; positivity
  have hD := measurableSet_Dcut (m := m) K H
  have mA : Measurable ((Dcut m K H).indicator fun p => ENNReal.ofReal |WW m g p - GR m p|) :=
    ((((measurable_WW g).sub measurable_GR).norm).ennreal_ofReal).indicator hD
  have mB : Measurable ((Dcut m K H)ᶜ.indicator (WK m g)) := (measurable_WK g).indicator hD.compl
  refine (opN_mono fun p => ?_).trans ((opN_add (w := fun p =>
    (Dcut m K H).indicator (fun p => ENNReal.ofReal |WW m g p - GR m p|) p
      + (Dcut m K H)ᶜ.indicator (WK m g) p) (mA.add mB)).trans
      (add_le_add_left ((opN_add mA).trans (add_le_add_left hM _)) _))
  by_cases hp : p ∈ Dcut m K H
  · have hc := hsub hp
    have h0 : 0 ≤ WW m g p := by
      have n : ∀ x : Fin 3 → ℝ, nrm (g • x) < Real.pi → 0 ≤ Real.sinc (g * nrm x) := fun x hx =>
        sinc_nonneg (mul_nonneg hg.le (nrm_nonneg _)) (by rwa [nrm_smul' hg] at hx)
      have hcb := (cb_pos ν hg).le
      have hj : 0 ≤ jg g := by unfold jg; positivity
      unfold WW
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (by positivity)) (Real.exp_pos _).le
      · exact prod_nonneg fun e _ => mul_nonneg (Real.sqrt_nonneg _) (n _ (hc.1 e))
      · exact prod_nonneg fun e _ => mul_nonneg (Real.sqrt_nonneg _) (n _ (hc.2.1 e))
      · exact prod_nonneg fun e _ => by positivity
    have hp' : p ∉ (Dcut m K H)ᶜ := fun h => h hp
    rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hp', Set.indicator_of_notMem hp', WK,
      Set.indicator_of_mem hc, ENNReal.toReal_ofReal h0]
    simp
  · have hp' : p ∈ (Dcut m K H)ᶜ := hp
    rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hp', Set.indicator_of_mem hp', zero_add,
      Gm_eq_GR]
    have hWt : WK m g p ≠ ⊤ := by unfold WK Set.indicator; split_ifs <;> simp
    calc ENNReal.ofReal |(WK m g p).toReal - GR m p|
        ≤ ENNReal.ofReal ((WK m g p).toReal + GR m p) := ENNReal.ofReal_le_ofReal (by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (hG0 p)])
      _ = _ := by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (hG0 p), ENNReal.ofReal_toReal hWt]


/-- Matrix elements of the difference are bounded by the norm of the kernel difference; both integrals converge
absolutely. -/
theorem matrix_le_kernel (hmN : 1 ≤ m) {g : ℝ} (hg : 0 < g) {φ ψ : (Edge m → SU2) → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφi : ∀ h U, φ (act h U) = φ U) (hψi : ∀ h U, ψ (act h U) = ψ U)
    (hφ2 : ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1)
    (hψ2 : ∫⁻ U, ENNReal.ofReal |ψ U| ^ 2 ∂hp ν (Edge m) ≤ 1) :
    Integrable (fun q => φ q.1 * (ker (kS g) (wS g) q.1 q.2).toReal * ψ q.2)
      ((hp ν (Edge m)).prod (hp ν (Edge m))) ∧
    Integrable (fun p : Om m => hatR g φ p.1 * GR m p * hatR g ψ p.2.1) ∧
    ‖(∫ q, φ q.1 * (ker (kS g) (wS g) q.1 q.2).toReal * ψ q.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m)))
        - ∫ p : Om m, hatR g φ p.1 * GR m p * hatR g ψ p.2.1‖ₑ
      ≤ opN (volume : Measure (XX m)) (volume : Measure (TT m))
          (fun p => ENNReal.ofReal |(WK m g p).toReal - GR m p|) := by
  obtain ⟨hi1, hi, e⟩ := transfer_real ν hg hφ hψ hφi hψi hφ2 hψ2
  have t1 := test_hatR ν hg hφ hφi hφ2
  have t2 := test_hatR ν hg hψ hψi hψ2
  have hG0 : ∀ p : Om m, 0 ≤ GR m p := fun p => by unfold GR; positivity
  have hGt : ∀ p : Om m, (Gm m p).toReal = GR m p := fun p => by
    rw [Gm_eq_GR, ENNReal.toReal_ofReal (hG0 p)]
  have h1 := measurable_hatR g hφ
  have h2 := measurable_hatR g hψ
  have hi2 : Integrable (fun p : Om m => hatR g φ p.1 * GR m p * hatR g ψ p.2.1) := by
    have := integrable_of_triple (μ := (volume : Measure (Om m))) (a := fun p : Om m => hatR g φ p.1)
      (b := fun p : Om m => hatR g ψ p.2.1) (k := Gm m) (by fun_prop) (by fun_prop) measurable_Gm
      (fun p => by rw [Gm_eq_GR]; simp)
      (lt_of_le_of_lt (form_le_opN (Gm m) t1 t2) (opN_Gm_lt_top hmN))
    simpa only [hGt] using this
  refine ⟨hi1, hi2, ?_⟩
  rw [e, ← integral_sub hi hi2]
  have e2 : ∀ p : Om m, hatR g φ p.1 * (WK m g p).toReal * hatR g ψ p.2.1
      - hatR g φ p.1 * GR m p * hatR g ψ p.2.1
      = hatR g φ p.1 * ((WK m g p).toReal - GR m p) * hatR g ψ p.2.1 := fun p => by ring
  simp only [e2]
  refine (abs_integral_le_opN (h := fun p : Om m => (WK m g p).toReal - GR m p) t1 t2)

/-- **The Wilson transfer against the Gaussian operator.**

For all cutoffs `K, H` there are `C, m₀`, independent of `m` and `β`, such that for `m ≥ m₀`,
`β ≥ m¹⁰` and all real gauge-invariant `φ, ψ` of norm at most one in `L²(SU(2)^E)`, the matrix elements
of the transfer `M D M` and of the Gaussian operator differ by at most the uniform relative error plus
the norms of the two kernels outside the cutoff set. -/
theorem wilson_operator {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
      ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (φ ψ : (Edge m → SU2) → ℝ),
      Measurable φ → Measurable ψ →
      (∀ h U, φ (act h U) = φ U) → (∀ h U, ψ (act h U) = ψ U) →
      ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1 →
      ∫⁻ U, ENNReal.ofReal |ψ U| ^ 2 ∂hp ν (Edge m) ≤ 1 →
      ‖(∫ q, φ q.1 * (ker (kS (√β)⁻¹) (wS (√β)⁻¹) q.1 q.2).toReal * ψ q.2
            ∂(hp ν (Edge m)).prod (hp ν (Edge m)))
          - ∫ p : Om m, hatR (√β)⁻¹ φ p.1 * GR m p * hatR (√β)⁻¹ ψ p.2.1‖ₑ
        ≤ ENNReal.ofReal (C * m ^ 4 / √β
              + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)))
            * opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m)
          + opN (volume : Measure (XX m)) (volume : Measure (TT m))
              ((Dcut m K H)ᶜ.indicator (WK m (√β)⁻¹))
          + opN (volume : Measure (XX m)) (volume : Measure (TT m)) ((Dcut m K H)ᶜ.indicator (Gm m)) := by
  obtain ⟨C, m₀, hC, main⟩ := kernel_split hK hH
  refine ⟨C, max m₀ 1, hC, ?_⟩
  intro m hm β hβ ν _ _ φ ψ hφ hψ hφi hψi hφ2 hψ2
  have hm1 : (1 : ℝ) ≤ m := (le_max_right _ _).trans hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hM := main m ((le_max_left _ _).trans hm) β hβ
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = (√β)⁻¹ := ⟨_, rfl⟩
  rw [← hgdef] at hM ⊢
  have hg : 0 < g := hgdef ▸ inv_pos.2 (Real.sqrt_pos.2 hβ0)
  exact (matrix_le_kernel ν hmN hg hφ hψ hφi hψi hφ2 hψ2).2.2.trans hM

end P4
