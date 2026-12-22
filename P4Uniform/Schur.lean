import P4Uniform.Bridge

/-!
# Contraction of the temporal convolutions, and a lower bound for the Gaussian norm
-/

open MeasureTheory ENNReal Finset Quaternion Metric Filter Topology

namespace P4

variable {m : ℕ}

theorem two_mul_le_sq (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  lift a to NNReal using ha
  lift b to NNReal using hb
  have := two_mul_le_add_sq a b
  rw [mul_assoc] at this
  exact_mod_cast this

/-- Weighted Schur test. -/
theorem schur {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X} {ν : Measure T}
    [SFinite μ] [SFinite ν] {u : X → ℝ≥0∞} {c : X × X × T → ℝ≥0∞} (hu : Measurable u)
    (hc : Measurable c) {A : ℝ≥0∞}
    (h1 : ∀ z, ∫⁻ z', ∫⁻ t, u z' ^ 2 * c (z, z', t) ∂ν ∂μ ≤ A)
    (h2 : ∀ z', ∫⁻ z, ∫⁻ t, u z ^ 2 * c (z, z', t) ∂ν ∂μ ≤ A) :
    opN μ ν (fun p => u p.1 * u p.2.1 * c p) ≤ A := by
  refine opN_le fun f φ hf hφ => ?_
  have hf1 := hf.1
  have hφ1 := hφ.1
  have m1 : Measurable fun p : X × X × T => f p.1 ^ 2 * (u p.2.1 ^ 2 * c p) := by fun_prop
  have m2 : Measurable fun p : X × X × T => φ p.2.1 ^ 2 * (u p.1 ^ 2 * c p) := by fun_prop
  have s1 : ∫⁻ p, f p.1 ^ 2 * (u p.2.1 ^ 2 * c p) ∂(μ.prod (μ.prod ν)) ≤ A := by
    rw [lintegral_prod _ m1.aemeasurable]
    calc _ = ∫⁻ z, f z ^ 2 * ∫⁻ z', ∫⁻ t, u z' ^ 2 * c (z, z', t) ∂ν ∂μ ∂μ := by
          refine lintegral_congr fun z => ?_
          have m3 : Measurable fun q : X × T => u q.1 ^ 2 * c (z, q.1, q.2) := by fun_prop
          refine (lintegral_const_mul (μ := μ.prod ν) (f z ^ 2) m3).trans ?_
          congr 1
          exact lintegral_prod _ m3.aemeasurable
      _ ≤ ∫⁻ z, f z ^ 2 * A ∂μ := lintegral_mono fun z => mul_le_mul_right (h1 z) _
      _ = (∫⁻ z, f z ^ 2 ∂μ) * A := lintegral_mul_const _ (by fun_prop)
      _ ≤ 1 * A := by gcongr; exact hf.2
      _ = A := one_mul _
  have s2 : ∫⁻ p, φ p.2.1 ^ 2 * (u p.1 ^ 2 * c p) ∂(μ.prod (μ.prod ν)) ≤ A := by
    rw [lintegral_prod _ m2.aemeasurable]
    calc _ = ∫⁻ z, ∫⁻ z', φ z' ^ 2 * ∫⁻ t, u z ^ 2 * c (z, z', t) ∂ν ∂μ ∂μ := by
          refine lintegral_congr fun z => ?_
          have m3 : Measurable fun q : X × T => φ q.1 ^ 2 * (u z ^ 2 * c (z, q.1, q.2)) := by fun_prop
          rw [lintegral_prod _ m3.aemeasurable]
          refine lintegral_congr fun z' => ?_
          exact lintegral_const_mul (μ := ν) (f := fun t => u z ^ 2 * c (z, z', t)) (φ z' ^ 2) (by fun_prop)
      _ = ∫⁻ z', ∫⁻ z, φ z' ^ 2 * ∫⁻ t, u z ^ 2 * c (z, z', t) ∂ν ∂μ ∂μ := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          refine Measurable.mul (by fun_prop) ?_
          exact Measurable.lintegral_prod_right' (f := fun r : (X × X) × T =>
            u r.1.1 ^ 2 * c (r.1.1, r.1.2, r.2)) (by fun_prop)
      _ = ∫⁻ z', φ z' ^ 2 * ∫⁻ z, ∫⁻ t, u z ^ 2 * c (z, z', t) ∂ν ∂μ ∂μ := by
          refine lintegral_congr fun z' => lintegral_const_mul _ ?_
          exact Measurable.lintegral_prod_right' (f := fun r : X × T =>
            u r.1 ^ 2 * c (r.1, z', r.2)) (by fun_prop)
      _ ≤ ∫⁻ z', φ z' ^ 2 * A ∂μ := lintegral_mono fun z' => mul_le_mul_right (h2 z') _
      _ = (∫⁻ z', φ z' ^ 2 ∂μ) * A := lintegral_mul_const _ (by fun_prop)
      _ ≤ 1 * A := by gcongr; exact hφ.2
      _ = A := one_mul _
  have key : 2 * form μ ν (fun p => u p.1 * u p.2.1 * c p) f φ ≤ 2 * A := by
    unfold form
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    calc _ ≤ ∫⁻ p, (f p.1 ^ 2 * (u p.2.1 ^ 2 * c p) + φ p.2.1 ^ 2 * (u p.1 ^ 2 * c p))
          ∂(μ.prod (μ.prod ν)) := lintegral_mono fun p => by
            calc _ = 2 * ((f p.1 * u p.2.1) * (φ p.2.1 * u p.1)) * c p := by ring
              _ ≤ ((f p.1 * u p.2.1) ^ 2 + (φ p.2.1 * u p.1) ^ 2) * c p := by
                  gcongr; exact two_mul_le_sq _ _
              _ = _ := by ring
      _ = _ := lintegral_add_left m1 _
      _ ≤ A + A := add_le_add s1 s2
      _ = 2 * A := (two_mul A).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 key

/-! ### The temporal convolution on the group -/

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Haar measure is invariant under inversion. -/
theorem haar_inv : MeasurePreserving (fun x : SU2 => x⁻¹) ν ν := by
  haveI := haar_right ν
  refine ⟨measurable_inv, ?_⟩
  have hl : (Measure.map (fun x : SU2 => x⁻¹) ν).IsMulLeftInvariant :=
    (inferInstance : ν.inv.IsMulLeftInvariant)
  have hp : IsProbabilityMeasure (Measure.map (fun x : SU2 => x⁻¹) ν) :=
    Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  have hh : (Measure.map (fun x : SU2 => x⁻¹) ν).IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ
      isCompact_univ (by simp) (by simp) (by simp)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem conv_one {k : SU2 → ℝ≥0∞} (hk : Measurable k) (P : Edge m → SU2) :
    ∫⁻ P', ∫⁻ h, ∏ e, k (rt h (src e) * ext P' e * (rt h (tgt e))⁻¹ * (P e)⁻¹)
      ∂hp ν {v : Vx m // v ≠ 0} ∂hp ν {e : Edge m // ¬ IsTree e}
      = (∫⁻ x, k x ∂ν) ^ Fintype.card (Edge m) := by
  haveI := haar_right ν
  have hm : Measurable fun U : Edge m → SU2 => ∏ e, k (U e * (P e)⁻¹) :=
    Finset.measurable_prod _ fun e _ => hk.comp (by fun_prop)
  refine (lintegral_tree ν hm).symm.trans ?_
  rw [lintegral_pi_prod ν (f := fun e x => k (x * (P e)⁻¹)) fun e => hk.comp (by fun_prop)]
  have : ∀ e, ∫⁻ x, k (x * (P e)⁻¹) ∂ν = ∫⁻ x, k x ∂ν := fun e =>
    (measurePreserving_mul_right ν (P e)⁻¹).lintegral_comp hk
  simp [this]

theorem conv_two {k : SU2 → ℝ≥0∞} (hk : Measurable k) (hc : ∀ a x, k (a * x * a⁻¹) = k x)
    (hi : ∀ x, k x⁻¹ = k x) (P' : Edge m → SU2) :
    ∫⁻ P, ∫⁻ h, ∏ e, k (rt h (src e) * P' e * (rt h (tgt e))⁻¹ * (ext P e)⁻¹)
      ∂hp ν {v : Vx m // v ≠ 0} ∂hp ν {e : Edge m // ¬ IsTree e}
      = (∫⁻ x, k x ∂ν) ^ Fintype.card (Edge m) := by
  rw [← conv_one ν hk P']
  refine lintegral_congr fun P => ?_
  have hmp : MeasurePreserving (fun (h : {v : Vx m // v ≠ 0} → SU2) v => (h v)⁻¹) (hp ν _) (hp ν _) :=
    measurePreserving_pi _ _ fun _ => haar_inv ν
  have hm : Measurable fun h : {v : Vx m // v ≠ 0} → SU2 =>
      ∏ e, k (rt h (src e) * P' e * (rt h (tgt e))⁻¹ * (ext P e)⁻¹) := by
    have b := fun v => measurable_pi_iff.1 (measurable_rt (m := m) (G := SU2)) v
    exact Finset.measurable_prod _ fun e _ => hk.comp
      ((((b (src e)).mul_const _).mul (b (tgt e)).inv).mul_const _)
  rw [← hmp.lintegral_comp hm]
  refine lintegral_congr fun h => prod_congr rfl fun e _ => ?_
  have hr : ∀ v, rt (fun v => (h v)⁻¹) v = (rt h v)⁻¹ := by
    intro v; unfold rt; split_ifs <;> simp
  rw [hr, hr, ← hi, ← hc (rt h (src e))⁻¹ (rt h (src e) * ext P e * (rt h (tgt e))⁻¹ * (P' e)⁻¹)]
  congr 1
  group

theorem lw_conj (g : ℝ) (a x : SU2) : ENNReal.ofReal (lw g (a * x * a⁻¹)) = ENNReal.ofReal (lw g x) := by
  have := vS_conj a x
  unfold vS at this
  unfold lw; rw [this]

theorem lw_inv (g : ℝ) (x : SU2) : ENNReal.ofReal (lw g x⁻¹) = ENNReal.ofReal (lw g x) := by
  unfold lw
  rw [Metric.unitSphere.coe_inv]
  congr 5
  change ((normSq (x : ℍ[ℝ]))⁻¹ • star (x : ℍ[ℝ])).re = _
  rw [Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]; simp

/-- Temporal weight at coupling `g'` in the chart at scale `g`, with vertex densities. -/
noncomputable def cT (g g' : ℝ) (p : Om m) : ℝ≥0∞ :=
  (∏ v : NonRoot m, dg g (tv p v))
    * ENNReal.ofReal (Real.exp (-(∑ e : Edge m, vw fun i c => g * wd p (Sum.inl e) i c) / g' ^ 2))

theorem cT_eq (g g' : ℝ) (p : Om m) : cT g g' p = (∏ v : NonRoot m, dg g (tv p v))
    * ∏ e, ENNReal.ofReal (lw g' (rt (EE g p.2.2) (src e) * ext (EE g p.2.1) e
      * (rt (EE g p.2.2) (tgt e))⁻¹ * (ext (EE g p.1) e)⁻¹)) := by
  unfold cT
  congr 1
  unfold lw
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ => (Real.exp_pos _).le]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  rw [← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [← word_edge, vS]; ring

theorem measurable_vwT (g : ℝ) (e : Edge m) :
    Measurable fun p : Om m => vw fun i c => g * wd p (Sum.inl e) i c := by
  have h : ∀ i, Measurable fun p : Om m => fun c => g * wd p (Sum.inl e) i c := fun i =>
    measurable_pi_lambda _ fun c => (measurable_om _).const_mul g
  have hE : ∀ i, Measurable fun p : Om m => Exp fun c => g * wd p (Sum.inl e) i c :=
    fun i => measurable_Exp.comp (h i)
  exact measurable_vS.comp ((((hE 0).mul (hE 1)).mul (hE 2)).mul (hE 3))

theorem measurable_cT (g g' : ℝ) : Measurable (cT g g' : Om m → ℝ≥0∞) := by
  unfold cT
  refine (Finset.measurable_prod _ fun v _ => (measurable_dg g).comp (measurable_tv v)).mul ?_
  exact ((Finset.measurable_sum _ fun e _ => measurable_vwT g e).neg.div_const _).exp.ennreal_ofReal

/-- Product of the chord half densities. -/
noncomputable def hz (g : ℝ) (z : XX m) : ℝ≥0∞ := ∏ e : Chord m, hd g fun c => z (e, c)

theorem measurable_hz (g : ℝ) : Measurable (hz g : XX m → ℝ≥0∞) :=
  Finset.measurable_prod _ fun e _ => (measurable_hd g).comp (by fun_prop)

theorem hz_sq {g : ℝ} (hg : 0 < g) (z : XX m) : hz g z ^ 2 = ∏ e : Chord m, dg g fun c => z (e, c) := by
  rw [hz, sq, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => hd_sq hg _

theorem ofReal_lw_meas (g : ℝ) : Measurable fun U => ENNReal.ofReal (lw g U) :=
  (measurable_lw g).ennreal_ofReal

theorem dg_prod_ne_top {ι : Type*} [Fintype ι] (g : ℝ) (y : ι × Fin 3 → ℝ) :
    (∏ i, dg g fun c => y (i, c)) ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

include ν in
theorem marg_one {g g' : ℝ} (hg : 0 < g) (hg' : 0 < g') (z : XX m) :
    ∫⁻ z' : XX m, ∫⁻ t : TT m, hz g z' ^ 2 * cT g g' (z, z', t)
      = ENNReal.ofReal (cb g') ^ Fintype.card (Edge m) := by
  haveI := haar_right ν
  rw [cb_eq_haar ν hg', ← conv_one ν (ofReal_lw_meas g') (ext (EE g z))]
  have b := fun v => measurable_pi_iff.1 (measurable_rt (m := m) (G := SU2)) v
  have b' := fun e => measurable_pi_iff.1 (measurable_ext (m := m) (G := SU2)) e
  obtain ⟨J, hJd⟩ : ∃ J : (Chord m → SU2) × (NonRoot m → SU2) → ℝ≥0∞, J = fun q =>
      ∏ e, ENNReal.ofReal (lw g' (rt q.2 (src e) * ext q.1 e * (rt q.2 (tgt e))⁻¹ * (ext (EE g z) e)⁻¹)) := ⟨_, rfl⟩
  have hJ : Measurable J := hJd ▸
    Finset.measurable_prod _ fun e _ => (ofReal_lw_meas g').comp
      (((((b (src e)).comp measurable_snd).mul ((b' e).comp measurable_fst)).mul
        ((b (tgt e)).comp measurable_snd).inv).mul_const _)
  refine Eq.trans ?_ (b := ∫⁻ P, ∫⁻ h, J (P, h) ∂hp ν (NonRoot m) ∂hp ν (Chord m)) (by rw [hJd])
  rw [haar_pi_chart ν hg (F := fun P => ∫⁻ h, J (P, h) ∂hp ν (NonRoot m)) hJ.lintegral_prod_right']
  refine lintegral_congr fun z' => ?_
  rw [haar_pi_chart ν hg (F := fun h => J (EE g z', h)) (hJ.comp measurable_prodMk_left), hz_sq hg,
    ← lintegral_const_mul' _ _ (dg_prod_ne_top g _)]
  refine lintegral_congr fun t => ?_
  rw [cT_eq, hJd]; rfl

include ν in
theorem marg_two {g g' : ℝ} (hg : 0 < g) (hg' : 0 < g') (z' : XX m) :
    ∫⁻ z : XX m, ∫⁻ t : TT m, hz g z ^ 2 * cT g g' (z, z', t)
      = ENNReal.ofReal (cb g') ^ Fintype.card (Edge m) := by
  haveI := haar_right ν
  rw [cb_eq_haar ν hg', ← conv_two ν (ofReal_lw_meas g') (lw_conj g') (lw_inv g') (ext (EE g z'))]
  have b := fun v => measurable_pi_iff.1 (measurable_rt (m := m) (G := SU2)) v
  have b' := fun e => measurable_pi_iff.1 (measurable_ext (m := m) (G := SU2)) e
  obtain ⟨J, hJd⟩ : ∃ J : (Chord m → SU2) × (NonRoot m → SU2) → ℝ≥0∞, J = fun q =>
      ∏ e, ENNReal.ofReal (lw g' (rt q.2 (src e) * ext (EE g z') e * (rt q.2 (tgt e))⁻¹ * (ext q.1 e)⁻¹)) := ⟨_, rfl⟩
  have hJ : Measurable J := hJd ▸
    Finset.measurable_prod _ fun e _ => (ofReal_lw_meas g').comp
      (((((b (src e)).comp measurable_snd).mul_const _).mul
        ((b (tgt e)).comp measurable_snd).inv).mul ((b' e).comp measurable_fst).inv)
  refine Eq.trans ?_ (b := ∫⁻ P, ∫⁻ h, J (P, h) ∂hp ν (NonRoot m) ∂hp ν (Chord m)) (by rw [hJd])
  rw [haar_pi_chart ν hg (F := fun P => ∫⁻ h, J (P, h) ∂hp ν (NonRoot m)) hJ.lintegral_prod_right']
  refine lintegral_congr fun z => ?_
  rw [haar_pi_chart ν hg (F := fun h => J (EE g z, h)) (hJ.comp measurable_prodMk_left), hz_sq hg,
    ← lintegral_const_mul' _ _ (dg_prod_ne_top g _)]
  refine lintegral_congr fun t => ?_
  rw [cT_eq, hJd]; rfl

/-- **The temporal convolution**, at any coupling, is bounded by its total mass. -/
theorem conv_opN {g g' : ℝ} (hg : 0 < g) (hg' : 0 < g') :
    opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => hz g p.1 * hz g p.2.1 * cT g g' p) ≤ ENNReal.ofReal (cb g') ^ Fintype.card (Edge m) := by
  obtain ⟨ν, _, _⟩ := exists_haar
  exact schur (measurable_hz g) (measurable_cT g g') (fun z => (marg_one ν hg hg' z).le)
    fun z' => (marg_two ν hg hg' z').le

/-! ### The Gaussian convolution, as a limit of the group convolutions -/

/-- The Gaussian joint kernel without its endpoint multipliers. -/
noncomputable def NG (m : ℕ) (p : Om m) : ℝ :=
  ((√(2 * Real.pi) ^ 3) ^ Fintype.card (Edge m))⁻¹ * Real.exp (-(nxi p) / 2)

theorem measurable_NG : Measurable (NG m) := by
  have := measurable_nxi (m := m); unfold NG; fun_prop

/-- Real form of the normalized group kernel in the chart. -/
noncomputable def nR (g : ℝ) (p : Om m) : ℝ :=
  (∏ e : Chord m, if nrm (g • zv' p e) < Real.pi then Real.sinc (g * nrm (zv' p e)) ^ 2 else 0)
  * (∏ v : NonRoot m, if nrm (g • tv p v) < Real.pi then Real.sinc (g * nrm (tv p v)) ^ 2 else 0)
  * (Zg g ^ Fintype.card (Edge m))⁻¹
  * Real.exp (-((∑ e : Edge m, vw fun i c => g * wd p (Sum.inl e) i c) / g ^ 2))

theorem tendsto_Zg : Tendsto Zg (𝓝[>] 0) (𝓝 (√(2 * Real.pi) ^ 3)) := by
  obtain ⟨K, hK, h⟩ := Zg_bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun g : ℝ => K * g ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun g : ℝ => K * g ^ 2) (𝓝 0) (𝓝 (K * 0 ^ 2)) := by
      exact (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact h g hg

theorem tendsto_dens (x : Fin 3 → ℝ) : Tendsto (fun g : ℝ =>
    if nrm (g • x) < Real.pi then Real.sinc (g * nrm x) ^ 2 else 0) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun g : ℝ => Real.sinc (g * nrm x) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous fun g : ℝ => Real.sinc (g * nrm x) ^ 2 := by
      have := Real.continuous_sinc; fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine h1.congr' ?_
  have h2 : Tendsto (fun g : ℝ => g * nrm x) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun g : ℝ => g * nrm x := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, h2.eventually (gt_mem_nhds Real.pi_pos)] with g hg hs
  rw [if_pos]
  rwa [nrm_smul' hg]

theorem tendsto_word (A : Fin 4 → Fin 3 → ℝ) : Tendsto (fun g : ℝ =>
    vw (fun i c => g * A i c) / g ^ 2) (𝓝[>] 0) (𝓝 ((∑ c, (∑ i, A i c) ^ 2) / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun g : ℝ => g * |XY A| + 1200 * g ^ 2 * ∑ i, ∑ c, A i c ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun g : ℝ => g * |XY A| + 1200 * g ^ 2 * ∑ i, ∑ c, A i c ^ 4 := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  have h3 : ∀ i, ∀ᶠ g : ℝ in 𝓝[>] 0, g * nrm (A i) ≤ 1 := by
    intro i
    have c : Continuous fun g : ℝ => g * nrm (A i) := by fun_prop
    have t : Tendsto (fun g : ℝ => g * nrm (A i)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (t.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 h3] with g hg h
  have hg0 : (0 : ℝ) < g := hg
  have w := word_estimate A hg0 h
  rw [Real.norm_eq_abs]
  calc _ = |(vw (fun i c => g * A i c) / g ^ 2 - (∑ c, (∑ i, A i c) ^ 2) / 2 - g * XY A) + g * XY A| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hg0]; linarith)

theorem tendsto_nR (p : Om m) : Tendsto (fun g => nR g p) (𝓝[>] 0) (𝓝 (NG m p)) := by
  have h1 := tendsto_finsetProd (univ : Finset (Chord m)) fun e _ => tendsto_dens (zv' p e)
  have h2 := tendsto_finsetProd (univ : Finset (NonRoot m)) fun v _ => tendsto_dens (tv p v)
  have hs : (√(2 * Real.pi) ^ 3) ^ Fintype.card (Edge m) ≠ 0 := by positivity
  have h3 := (tendsto_Zg.pow (Fintype.card (Edge m))).inv₀ hs
  have h4 := tendsto_finsetSum (univ : Finset (Edge m)) fun e _ => tendsto_word (wd p (Sum.inl e))
  have h5 := (Real.continuous_exp.tendsto _).comp h4.neg
  have h := ((h1.mul h2).mul h3).mul h5
  have e : (∏ _e : Chord m, (1 : ℝ)) * (∏ _v : NonRoot m, (1 : ℝ))
      * ((√(2 * Real.pi) ^ 3) ^ Fintype.card (Edge m))⁻¹
      * Real.exp (-∑ e : Edge m, (∑ c, (∑ i, wd p (Sum.inl e) i c) ^ 2) / 2) = NG m p := by
    simp only [prod_const_one, one_mul, NG]
    congr 2
    rw [← sum_div, neg_div]
    simp only [wd, word_sum_edge, nxi, Fintype.sum_prod_type]
  rw [e] at h
  refine h.congr fun g => ?_
  simp only [nR, Function.comp, sum_div]

theorem jg_pos {g : ℝ} (hg : 0 < g) : 0 < jg g := by unfold jg; positivity

theorem Zg_pos {g : ℝ} (hg : 0 < g) : 0 < Zg g := by
  obtain ⟨ν, _, _⟩ := exists_haar
  exact (mul_pos_iff_of_pos_left (jg_pos hg)).1 (cb_pos ν hg)

theorem dg_eq {g : ℝ} (hg : 0 < g) (x : Fin 3 → ℝ) : dg g x = ENNReal.ofReal (jg g *
    if nrm (g • x) < Real.pi then Real.sinc (g * nrm x) ^ 2 else 0) := by
  rw [dg, dens, ENNReal.ofReal_mul (jg_pos hg).le, nrm_smul' hg]

/-- The normalized group kernel in the chart. -/
theorem nR_eq {g : ℝ} (hg : 0 < g) (p : Om m) : ENNReal.ofReal (nR g p)
    = (ENNReal.ofReal (cb g) ^ Fintype.card (Edge m))⁻¹ * (hz g p.2.1 ^ 2 * cT g g p) := by
  have hj := jg_pos hg
  have hZ := Zg_pos hg
  have hcb : 0 < cb g := mul_pos hj hZ
  have n : ∀ x : Fin 3 → ℝ, 0 ≤ if nrm (g • x) < Real.pi then Real.sinc (g * nrm x) ^ 2 else 0 :=
    fun x => by split_ifs <;> positivity
  have e1 : hz g p.2.1 ^ 2 = ENNReal.ofReal (∏ e : Chord m, jg g *
      if nrm (g • zv' p e) < Real.pi then Real.sinc (g * nrm (zv' p e)) ^ 2 else 0) := by
    rw [hz_sq hg, ENNReal.ofReal_prod_of_nonneg fun e _ => mul_nonneg hj.le (n _)]
    exact prod_congr rfl fun e _ => dg_eq hg _
  have e2 : (∏ v : NonRoot m, dg g (tv p v)) = ENNReal.ofReal (∏ v : NonRoot m, jg g *
      if nrm (g • tv p v) < Real.pi then Real.sinc (g * nrm (tv p v)) ^ 2 else 0) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun e _ => mul_nonneg hj.le (n _)]
    exact prod_congr rfl fun e _ => dg_eq hg _
  have p1 : 0 ≤ ∏ e : Chord m, jg g *
      if nrm (g • zv' p e) < Real.pi then Real.sinc (g * nrm (zv' p e)) ^ 2 else 0 :=
    prod_nonneg fun e _ => mul_nonneg hj.le (n _)
  have p2 : 0 ≤ ∏ v : NonRoot m, jg g *
      if nrm (g • tv p v) < Real.pi then Real.sinc (g * nrm (tv p v)) ^ 2 else 0 :=
    prod_nonneg fun e _ => mul_nonneg hj.le (n _)
  rw [cT, e1, e2, ← ENNReal.ofReal_pow hcb.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_mul p1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [nR, cb, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, card_univ, mul_pow,
    ← card_chord, pow_add, pow_add, neg_div]
  have := hj.ne'
  field_simp

theorem fatou_aux {κ : Type*} [MeasurableSpace κ] (μ : Measure κ) (q : κ → Om m) (hq : Measurable q)
    (h : ∀ g : ℝ, 0 < g → ∫⁻ x, hz g (q x).2.1 ^ 2 * cT g g (q x) ∂μ
      ≤ ENNReal.ofReal (cb g) ^ Fintype.card (Edge m)) :
    ∫⁻ x, ENNReal.ofReal (NG m (q x)) ∂μ ≤ 1 := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have s0 : ∀ n, 0 < s n := fun n => by rw [hs]; positivity
  have ht : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨hs ▸ tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall s0⟩
  have hm : ∀ n, Measurable fun x => ENNReal.ofReal (nR (s n) (q x)) := by
    intro n
    simp only [nR_eq (s0 n)]
    exact ((((measurable_hz (s n)).comp (measurable_fst.comp measurable_snd)).pow_const 2).mul
      (measurable_cT (s n) (s n))).const_mul _ |>.comp hq
  calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (nR (s n) (q x))) atTop ∂μ := by
        refine lintegral_congr fun x => ?_
        exact (((ENNReal.continuous_ofReal.tendsto _).comp
          ((tendsto_nR (q x)).comp ht)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (nR (s n) (q x)) ∂μ) atTop := lintegral_liminf_le hm
    _ ≤ liminf (fun _ : ℕ => (1 : ℝ≥0∞)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        obtain ⟨ν, _, _⟩ := exists_haar
        have hcb := cb_pos ν (s0 n)
        have h0 : ENNReal.ofReal (cb (s n)) ^ Fintype.card (Edge m) ≠ 0 :=
          pow_ne_zero _ (ENNReal.ofReal_pos.2 hcb).ne'
        have h1 : ENNReal.ofReal (cb (s n)) ^ Fintype.card (Edge m) ≠ ⊤ :=
          ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        simp only [nR_eq (s0 n)]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0)]
        calc _ ≤ (ENNReal.ofReal (cb (s n)) ^ Fintype.card (Edge m))⁻¹
              * ENNReal.ofReal (cb (s n)) ^ Fintype.card (Edge m) := by gcongr; exact h _ (s0 n)
          _ = 1 := ENNReal.inv_mul_cancel h0 h1
    _ = 1 := by simp

theorem NG_marg (z : XX m) : ∫⁻ z' : XX m, ∫⁻ t : TT m, ENNReal.ofReal (NG m (z, z', t)) ≤ 1 := by
  obtain ⟨ν, _, _⟩ := exists_haar
  have hm : Measurable fun q : XX m × TT m => ENNReal.ofReal (NG m (z, q.1, q.2)) :=
    (measurable_NG.comp (by fun_prop)).ennreal_ofReal
  have := fatou_aux (volume : Measure (XX m × TT m)) (fun q => (z, q.1, q.2)) (by fun_prop) (by
    intro g hg
    refine le_of_eq (Eq.trans ?_ (marg_one ν hg hg z))
    exact lintegral_prod _ (Measurable.aemeasurable (((measurable_hz g).comp measurable_fst).pow_const 2
      |>.mul ((measurable_cT g g).comp (by fun_prop)))))
  refine le_trans (le_of_eq ?_) this
  exact (lintegral_prod _ hm.aemeasurable).symm

/-- `ξ` depends on the endpoints only through `z' - z`. -/
theorem nxi_swap (z z' : XX m) (t : TT m) : nxi ((z, z', t) : Om m) = nxi ((-z', -z, t) : Om m) := by
  unfold nxi
  refine sum_congr rfl fun a _ => ?_
  congr 1
  rw [xi_eq, xi_eq]
  have h1 : z1 a.1 a.2 ((-z', -z, t) : Om m) = -z2 a.1 a.2 ((z, z', t) : Om m) := by
    by_cases h : IsTree a.1
    · rw [z1_tree h, z2_tree h, neg_zero]
    · rw [z1_chord ⟨a.1, h⟩, z2_chord ⟨a.1, h⟩]; rfl
  have h2 : z2 a.1 a.2 ((-z', -z, t) : Om m) = -z1 a.1 a.2 ((z, z', t) : Om m) := by
    by_cases h : IsTree a.1
    · rw [z1_tree h, z2_tree h, neg_zero]
    · rw [z2_chord ⟨a.1, h⟩, z1_chord ⟨a.1, h⟩]; rfl
  have h3 : ∀ v, tt v a.2 ((-z', -z, t) : Om m) = tt v a.2 ((z, z', t) : Om m) := by
    intro v; simp [tt]
  rw [h1, h2, h3, h3]; ring

theorem NG_marg' (z' : XX m) : ∫⁻ z : XX m, ∫⁻ t : TT m, ENNReal.ofReal (NG m (z, z', t)) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (NG_marg (-z'))
  have hm : Measurable fun z : XX m => ∫⁻ t : TT m, ENNReal.ofReal (NG m (-z', z, t)) :=
    Measurable.lintegral_prod_right' (f := fun r : XX m × TT m => ENNReal.ofReal (NG m (-z', r.1, r.2)))
      (measurable_NG.comp (by fun_prop)).ennreal_ofReal
  rw [← (Measure.measurePreserving_neg (volume : Measure (XX m))).lintegral_comp hm]
  refine lintegral_congr fun z => lintegral_congr fun t => ?_
  unfold NG
  rw [nxi_swap z z' t]

/-- The normalized Gaussian convolution is a contraction. -/
theorem NG_opN : opN (volume : Measure (XX m)) (volume : Measure (TT m))
    (fun p => ENNReal.ofReal (NG m p)) ≤ 1 := by
  have := schur (μ := (volume : Measure (XX m))) (ν := (volume : Measure (TT m)))
    (u := fun _ => (1 : ℝ≥0∞)) (c := fun p : Om m => ENNReal.ofReal (NG m p)) measurable_const
    measurable_NG.ennreal_ofReal (A := 1) (by simpa using NG_marg) (by simpa using NG_marg')
  simpa using this

end P4
