import P4Uniform.Group
import P4Uniform.Schur

/-!
# The common cutoff, and the comparison on the whole operator

Both kernels are exponentially small outside the cutoff set, relative to the Gaussian norm. With
`kernel_split` this gives the operator comparison without a cutoff.
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4

variable {m : ℕ}

/-- The vertex count `V = (m+1)³`. -/
noncomputable def VV (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ 3

theorem VV_pos (m : ℕ) : 0 < VV m := by unfold VV; positivity

theorem edge_le (m : ℕ) : (Fintype.card (Edge m) : ℝ) ≤ 3 * VV m := by
  unfold VV
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  nlinarith [sq_nonneg ((m : ℝ) + 1)]

theorem face_le (m : ℕ) : (Fintype.card (Face m) : ℝ) ≤ 3 * VV m := by
  unfold VV
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg this this]

theorem exp_two : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]

/-- Powers with exponent `E` are at most exponential in `V`. -/
theorem pow_edge_le {a c : ℝ} (h1 : 0 ≤ a) (h : a ≤ Real.exp c) (hc : 0 ≤ c) :
    a ^ Fintype.card (Edge m) ≤ Real.exp (3 * c * VV m) := by
  calc a ^ Fintype.card (Edge m) ≤ Real.exp c ^ Fintype.card (Edge m) := by gcongr
    _ = Real.exp (Fintype.card (Edge m) * c) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [edge_le m])

/-! ### Lower bound for the Gaussian norm -/

theorem gauss_lower (m : ℕ) : ENNReal.ofReal (Real.exp (-(60 * VV m)))
    ≤ opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) := by
  obtain ⟨Bx, hBx⟩ : ∃ B : Set (XX m), B = Set.Icc (fun _ => -(1 / 2)) (fun _ => 1 / 2) := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ B : Set (TT m), B = Set.Icc (fun _ => -(1 / 2)) (fun _ => 1 / 2) := ⟨_, rfl⟩
  have vx : volume Bx = 1 := by rw [hBx, Real.volume_Icc_pi]; norm_num
  have vt : volume Bt = 1 := by rw [hBt, Real.volume_Icc_pi]; norm_num
  have mx : MeasurableSet Bx := hBx ▸ measurableSet_Icc
  have mt : MeasurableSet Bt := hBt ▸ measurableSet_Icc
  have test : Test volume (Bx.indicator (1 : XX m → ℝ≥0∞)) := by
    refine ⟨measurable_one.indicator mx, ?_⟩
    have : ∀ x, Bx.indicator (1 : XX m → ℝ≥0∞) x ^ 2 = Bx.indicator 1 x := by
      intro x; by_cases h : x ∈ Bx <;> simp [h]
    simp only [this]
    rw [lintegral_indicator_one mx, vx]
  refine le_trans ?_ (form_le_opN (Gm m) test test)
  have hmem : ∀ {ι : Type} (y : ι → ℝ), y ∈ Set.Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2) →
      ∀ i, |y i| ≤ 1 / 2 := fun y hy i => abs_le.2 ⟨hy.1 i, hy.2 i⟩
  have hpt : ∀ p : Om m, p ∈ Bx ×ˢ (Bx ×ˢ Bt) → Real.exp (-(60 * VV m)) ≤ GR m p := by
    rintro ⟨z, z', t⟩ ⟨hz, hz', ht⟩
    rw [hBx] at hz hz'
    rw [hBt] at ht
    have b1 : ∀ e c, |z1 e c ((z, z', t) : Om m)| ≤ 1 / 2 := by
      intro e c
      by_cases h : IsTree e
      · rw [z1_tree h]; norm_num
      · rw [z1_chord ⟨e, h⟩]; exact hmem z hz _
    have b2 : ∀ e c, |z2 e c ((z, z', t) : Om m)| ≤ 1 / 2 := by
      intro e c
      by_cases h : IsTree e
      · rw [z2_tree h]; norm_num
      · rw [z2_chord ⟨e, h⟩]; exact hmem z' hz' _
    have b3 : ∀ v c, |tt v c ((z, z', t) : Om m)| ≤ 1 / 2 := by
      intro v c
      by_cases h : v = 0
      · subst h; rw [tt_root]; norm_num
      · rw [tt_nonroot ⟨v, h⟩]; exact hmem t ht _
    have four : ∀ {a b c d : ℝ}, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → |c| ≤ 1 / 2 → |d| ≤ 1 / 2 →
        (a + b - c - d) ^ 2 ≤ 4 := by
      intro a b c d ha hb hc hd
      rw [abs_le] at ha hb hc hd
      nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]
    have n1 : nF1 ((z, z', t) : Om m) ≤ 36 * VV m := by
      calc _ ≤ ∑ _a : Face m × Fin 3, (4 : ℝ) := sum_le_sum fun a _ => by
            rw [F1_eq, curl_eq]; exact four (b1 _ _) (b1 _ _) (b1 _ _) (b1 _ _)
        _ = 12 * Fintype.card (Face m) := by simp [card_univ]; ring
        _ ≤ _ := by linarith [face_le m]
    have n2 : nF2 ((z, z', t) : Om m) ≤ 36 * VV m := by
      calc _ ≤ ∑ _a : Face m × Fin 3, (4 : ℝ) := sum_le_sum fun a _ => by
            rw [F2_eq, curl_eq]; exact four (b2 _ _) (b2 _ _) (b2 _ _) (b2 _ _)
        _ = 12 * Fintype.card (Face m) := by simp [card_univ]; ring
        _ ≤ _ := by linarith [face_le m]
    have n3 : nxi ((z, z', t) : Om m) ≤ 36 * VV m := by
      calc _ ≤ ∑ _a : Edge m × Fin 3, (4 : ℝ) := sum_le_sum fun a _ => by
            rw [xi_eq, show ∀ a b c d : ℝ, a - b + c - d = a + c - b - d by intros; ring]
            exact four (b2 _ _) (b3 _ _) (b1 _ _) (b3 _ _)
        _ = 12 * Fintype.card (Edge m) := by simp [card_univ]; ring
        _ ≤ _ := by linarith [edge_le m]
    have hs : √(2 * Real.pi) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
    have hs0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hs3 : √(2 * Real.pi) ^ 3 ≤ Real.exp 6 := by
      calc _ ≤ (3 : ℝ) ^ 3 := by gcongr
        _ ≤ Real.exp 2 ^ 3 := by gcongr; exact exp_two
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have hc := pow_edge_le (m := m) (by positivity) hs3 (by norm_num)
    rw [GR, gauss_const]
    calc Real.exp (-(60 * VV m)) ≤ Real.exp (-(3 * 6 * VV m)) * Real.exp (-(36 * VV m)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [VV_pos m])
      _ ≤ _ := by
          gcongr
          · rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hc
          · linarith
  unfold form
  calc ENNReal.ofReal (Real.exp (-(60 * VV m)))
      = ∫⁻ p, (Bx ×ˢ (Bx ×ˢ Bt)).indicator (fun _ => ENNReal.ofReal (Real.exp (-(60 * VV m)))) p
          ∂((volume : Measure (XX m)).prod ((volume : Measure (XX m)).prod (volume : Measure (TT m)))) := by
        rw [lintegral_indicator (mx.prod (mx.prod mt)), setLIntegral_const, Measure.prod_prod,
          Measure.prod_prod, vx, vt]
        simp
    _ ≤ _ := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ Bx ×ˢ (Bx ×ˢ Bt)
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2.1, Gm_eq_GR]
          simpa using ENNReal.ofReal_le_ofReal (hpt p hp)
        · rw [Set.indicator_of_notMem hp]; exact zero_le

/-! ### The Gaussian kernel outside the cutoff -/

/-- Scaling of Lebesgue integrals. -/
theorem lintegral_scale {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) {f : (ι → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f (a⁻¹ • x) = ENNReal.ofReal a ^ Fintype.card ι * ∫⁻ x, f x := by
  have h := lintegral_map (μ := (volume : Measure (ι → ℝ))) hf (measurable_const_smul a⁻¹)
  rw [Measure.map_addHaar_smul _ (inv_pos.2 ha).ne', lintegral_smul_measure] at h
  rw [← h, smul_eq_mul, Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity), inv_pow, inv_inv,
    ENNReal.ofReal_pow ha.le]

theorem measurable_smulOm (a : ℝ) : Measurable fun p : Om m => a • p :=
  (measurable_fst.const_smul a).prodMk ((measurable_snd.fst.const_smul a).prodMk
    (measurable_snd.snd.const_smul a))

/-- Gaussian convolution with doubled variance. -/
noncomputable def ND (m : ℕ) (p : Om m) : ℝ≥0∞ := ENNReal.ofReal (NG m ((√2)⁻¹ • p))

theorem ND_opN : opN (volume : Measure (XX m)) (volume : Measure (TT m)) (ND m)
    ≤ ENNReal.ofReal (Real.exp (6 * VV m)) := by
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hcard : Fintype.card (Chord m × Fin 3) + Fintype.card (NonRoot m × Fin 3)
      = 3 * Fintype.card (Edge m) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← card_chord]; ring
  have hfac : ENNReal.ofReal √2 ^ Fintype.card (Chord m × Fin 3)
      * ENNReal.ofReal √2 ^ Fintype.card (NonRoot m × Fin 3) ≤ ENNReal.ofReal (Real.exp (6 * VV m)) := by
    rw [← pow_add, hcard, pow_mul, ← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : √2 ^ 3 ≤ Real.exp 2 := by
      refine le_trans ?_ exp_two
      have h1 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc √2 ^ 3 = √2 ^ 2 * √2 := by ring
        _ ≤ 3 := by rw [h1]; linarith
    have := pow_edge_le (m := m) (by positivity) h2 (by norm_num)
    rwa [show (3 : ℝ) * 2 = 6 by norm_num] at this
  have hN : Measurable fun p : Om m => ENNReal.ofReal (NG m p) := measurable_NG.ennreal_ofReal
  have gen : ∀ F : XX m × TT m → ℝ≥0∞, Measurable F → (∫⁻ x, ∫⁻ t, F (x, t)) ≤ 1 →
      ∫⁻ x : XX m, ∫⁻ t : TT m, F ((√2)⁻¹ • x, (√2)⁻¹ • t) ≤ ENNReal.ofReal (Real.exp (6 * VV m)) := by
    intro F hF h1
    have e1 : ∀ x : XX m, ∫⁻ t : TT m, F ((√2)⁻¹ • x, (√2)⁻¹ • t)
        = ENNReal.ofReal √2 ^ Fintype.card (NonRoot m × Fin 3) * ∫⁻ t, F ((√2)⁻¹ • x, t) := fun x =>
      lintegral_scale hs (f := fun t => F ((√2)⁻¹ • x, t)) (hF.comp measurable_prodMk_left)
    simp only [e1]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      lintegral_scale hs (f := fun x => ∫⁻ t, F (x, t)) hF.lintegral_prod_right', ← mul_assoc, mul_comm (_ ^ _) (_ ^ _)]
    calc _ ≤ _ * 1 := mul_le_mul_right h1 _
      _ ≤ _ := by rw [mul_one]; exact hfac
  have := schur (μ := (volume : Measure (XX m))) (ν := (volume : Measure (TT m)))
    (u := fun _ => (1 : ℝ≥0∞)) (c := ND m) measurable_const
    (hN.comp (measurable_smulOm _)) (A := ENNReal.ofReal (Real.exp (6 * VV m)))
    (fun z => by
      simpa [ND, Prod.smul_mk] using gen (fun q => ENNReal.ofReal (NG m ((√2)⁻¹ • z, q.1, q.2))) (hN.comp (by fun_prop))
        (NG_marg ((√2)⁻¹ • z)))
    (fun z' => by
      simpa [ND, Prod.smul_mk] using gen (fun q => ENNReal.ofReal (NG m (q.1, (√2)⁻¹ • z', q.2))) (hN.comp (by fun_prop))
        (NG_marg' ((√2)⁻¹ • z')))
  simpa using this

theorem ND_eq (p : Om m) : ND m p = ENNReal.ofReal
    (((√(2 * Real.pi) ^ 3) ^ Fintype.card (Edge m))⁻¹ * Real.exp (-(nxi p) / 4)) := by
  have h : nxi ((√2)⁻¹ • p) = nxi p / 2 := by
    unfold nxi
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [ND, NG, h]; congr 3; ring

/-- Three bounds for a kernel give a bound of the operator norm. -/
theorem opN_three {w a b c : Om m → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    {A B C : ℝ≥0∞} (hA : opN volume volume a ≤ A) (hB : opN volume volume b ≤ B)
    (hC : opN volume volume c ≤ C) (h : ∀ p, w p ≤ a p + b p + c p) :
    opN (volume : Measure (XX m)) (volume : Measure (TT m)) w ≤ A + B + C :=
  (opN_mono h).trans ((opN_add (w := fun p => a p + b p) (ha.add hb)).trans
    (add_le_add ((opN_add ha).trans (add_le_add hA hB)) hC))

theorem scaled_opN {w : Om m → ℝ≥0∞} {r : ℝ} {A : ℝ≥0∞}
    (h : opN (volume : Measure (XX m)) (volume : Measure (TT m)) w ≤ A) :
    opN (volume : Measure (XX m)) (volume : Measure (TT m)) (fun p => ENNReal.ofReal r * w p)
      ≤ ENNReal.ofReal r * A :=
  (opN_const_mul _ ENNReal.ofReal_ne_top w).trans (mul_le_mul_right h _)

/-- The Gaussian part of the cutoff lemma. -/
theorem gauss_cut (m : ℕ) :
    opN (volume : Measure (XX m)) (volume : Measure (TT m))
        ((Dcut m (√(4 * 150 + 1)) (√(4 * 150 + 1)))ᶜ.indicator (Gm m))
      ≤ ENNReal.ofReal (3 * Real.exp (-(61 * VV m))) := by
  have hV := VV_pos m
  have hN : Measurable fun p : Om m => ENNReal.ofReal (NG m p) := measurable_NG.ennreal_ofReal
  have hN2 : Measurable (ND m) := hN.comp (measurable_smulOm _)
  have hK : √(4 * 150 + 1 : ℝ) ^ 2 = 601 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have e : ENNReal.ofReal (3 * Real.exp (-(61 * VV m)))
      = ENNReal.ofReal (Real.exp (-(61 * VV m))) + ENNReal.ofReal (Real.exp (-(61 * VV m)))
        + ENNReal.ofReal (Real.exp (-(61 * VV m))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [e]
  have k1 : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal (Real.exp (-(61 * VV m))) * ENNReal.ofReal (NG m p))
      ≤ ENNReal.ofReal (Real.exp (-(61 * VV m))) := by
    simpa using scaled_opN (r := Real.exp (-(61 * VV m))) (NG_opN (m := m))
  have k3 : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal (Real.exp (-(67 * VV m))) * ND m p)
      ≤ ENNReal.ofReal (Real.exp (-(61 * VV m))) := by
    refine (scaled_opN (r := Real.exp (-(67 * VV m))) (ND_opN (m := m))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  refine opN_three (hN.const_mul _) (hN.const_mul _) k1 k1 k3 fun p => ?_
  by_cases hp : p ∈ Dcut m (√(4 * 150 + 1)) (√(4 * 150 + 1))
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hp)]; exact zero_le
  rw [Set.indicator_of_mem (show p ∈ (Dcut m _ _)ᶜ from hp), Gm_eq_GR, GR, gauss_const]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((√(2 * Real.pi) ^ 3) ^ Fintype.card (Edge m))⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have n1 := nF1_nonneg p
  have n2 := nF2_nonneg p
  have n3 := nxi_nonneg p
  have bound : ∀ {r y : ℝ}, -(nxi p) / 2 - (nF1 p + nF2 p) / 4 ≤ r + y →
      ENNReal.ofReal (c * Real.exp (-(nxi p) / 2 - (nF1 p + nF2 p) / 4))
        ≤ ENNReal.ofReal (Real.exp r) * ENNReal.ofReal (c * Real.exp y) := by
    intro r y h
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ c * Real.exp (r + y) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  simp only [Dcut, Set.mem_setOf_eq, not_and_or, not_le, hK] at hp
  rw [ND_eq, NG, ← hc]
  change (_ : ℝ) < _ ∨ (_ : ℝ) < _ ∨ (_ : ℝ) < _ at hp
  have hV' : VV m = ((m : ℝ) + 1) ^ 3 := rfl
  rw [← hV'] at hp
  rcases hp with h | h | h
  · exact (bound (r := -(61 * VV m)) (y := -(nxi p) / 2) (by linarith)).trans
      (le_self_add.trans le_self_add)
  · exact (bound (r := -(61 * VV m)) (y := -(nxi p) / 2) (by linarith)).trans
      (le_add_self.trans le_self_add)
  · exact (bound (r := -(67 * VV m)) (y := -(nxi p) / 4) (by linarith)).trans le_add_self

/-! ### The Wilson kernel outside the cutoff -/

/-- The Wilson kernel as chord half densities, temporal weight and spatial weights. -/
theorem WK_eq {g : ℝ} (hg : 0 < g) (p : Om m) :
    WK m g p = hz g p.1 * hz g p.2.1 * (∏ v : NonRoot m, dg g (tv p v))
      * ENNReal.ofReal ((cb g ^ Fintype.card (Edge m))⁻¹ * Real.exp (-action g p)) := by
  obtain ⟨ν, _, _⟩ := exists_haar
  have hj := (jg_pos hg).le
  have hcb := (cb_pos ν hg).le
  by_cases hc : p ∈ chart m g
  · rw [WK, Set.indicator_of_mem hc]
    obtain ⟨c1, c2, c3⟩ := hc
    have n : ∀ x : Fin 3 → ℝ, nrm (g • x) < Real.pi → 0 ≤ √(jg g) * Real.sinc (g * nrm x) := fun x hx =>
      mul_nonneg (Real.sqrt_nonneg _) (sinc_nonneg (mul_nonneg hg.le (nrm_nonneg _))
        (by rwa [nrm_smul' hg] at hx))
    have s1 : hz g p.1 = ENNReal.ofReal (∏ e : Chord m, √(jg g) * Real.sinc (g * nrm (zv p e))) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun e _ => n _ (c1 e)]
      exact prod_congr rfl fun e _ => if_pos (c1 e)
    have s2 : hz g p.2.1 = ENNReal.ofReal (∏ e : Chord m, √(jg g) * Real.sinc (g * nrm (zv' p e))) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun e _ => n _ (c2 e)]
      exact prod_congr rfl fun e _ => if_pos (c2 e)
    have s3 : (∏ v : NonRoot m, dg g (tv p v))
        = ENNReal.ofReal (∏ v : NonRoot m, jg g * Real.sinc (g * nrm (tv p v)) ^ 2) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun e _ => by positivity]
      exact prod_congr rfl fun e _ => by rw [dg_eq hg, if_pos (c3 e)]
    have p1 := prod_nonneg fun e (_ : e ∈ (univ : Finset (Chord m))) => n _ (c1 e)
    have p2 := prod_nonneg fun e (_ : e ∈ (univ : Finset (Chord m))) => n _ (c2 e)
    have p3 : 0 ≤ ∏ v : NonRoot m, jg g * Real.sinc (g * nrm (tv p v)) ^ 2 :=
      prod_nonneg fun e _ => by positivity
    rw [s1, s2, s3, ← ENNReal.ofReal_mul p1, ← ENNReal.ofReal_mul (mul_nonneg p1 p2),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg p1 p2) p3)]
    congr 1
    rw [WW]; ring
  · rw [WK, Set.indicator_of_notMem hc]
    simp only [chart, Set.mem_setOf_eq, not_and_or, not_forall] at hc
    rcases hc with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · have : hz g p.1 = 0 := prod_eq_zero (mem_univ i) (if_neg hi)
      rw [this]; simp
    · have : hz g p.2.1 = 0 := prod_eq_zero (mem_univ i) (if_neg hi)
      rw [this]; simp
    · have : (∏ v : NonRoot m, dg g (tv p v)) = 0 :=
        prod_eq_zero (mem_univ i) (by rw [dg_eq hg, if_neg hi]; simp)
      rw [this]; simp

theorem vw_nonneg (A : Fin 4 → Fin 3 → ℝ) : 0 ≤ vw A :=
  vS_nonneg (Exp (A 0) * Exp (A 1) * Exp (A 2) * Exp (A 3))

theorem aT_nonneg (g : ℝ) (p : Om m) : 0 ≤ aT g p :=
  div_nonneg (sum_nonneg fun _ _ => vw_nonneg _) (sq_nonneg g)
theorem aS_nonneg (g : ℝ) (p : Om m) : 0 ≤ aS g p :=
  div_nonneg (sum_nonneg fun _ _ => vw_nonneg _) (sq_nonneg g)
theorem aS'_nonneg (g : ℝ) (p : Om m) : 0 ≤ aS' g p :=
  div_nonneg (sum_nonneg fun _ _ => vw_nonneg _) (sq_nonneg g)

/-- The ratio of the one-link normalizers at couplings `β/2` and `β` is bounded. -/
theorem cb_ratio : ∃ m₀ : ℝ, ∀ g : ℝ, 0 < g → m₀ * g ^ 2 ≤ 1 → cb (√2 * g) ≤ 9 * cb g := by
  obtain ⟨K, hK, h⟩ := Zg_bound
  refine ⟨4 * K, fun g hg hgK => ?_⟩
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : √2 ^ 3 ≤ 3 := by
    have h3 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc √2 ^ 3 = √2 ^ 2 * √2 := by ring
      _ ≤ 3 := by rw [h2]; linarith
  have a1 := abs_le.1 (h g hg)
  have a2 := abs_le.1 (h (√2 * g) (mul_pos hs hg))
  rw [mul_pow, h2] at a2
  have hs1 : 1 ≤ √(2 * Real.pi) ^ 3 :=
    one_le_pow₀ (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi]))
  have hj := jg_pos hg
  have hj2 : jg (√2 * g) = √2 ^ 3 * jg g := by unfold jg; ring
  have hZ : Zg (√2 * g) ≤ 3 * Zg g := by linarith [a1.1, a2.2]
  have hZ0 := Zg_pos (mul_pos hs hg)
  rw [cb, cb, hj2]
  calc √2 ^ 3 * jg g * Zg (√2 * g) ≤ 3 * jg g * (3 * Zg g) := by gcongr
    _ = _ := by ring

/-- The Wilson part of the cutoff lemma. -/
theorem wilson_cut : ∃ m₀ : ℝ, ∀ m : ℕ, m₀ ≤ m → ∀ g : ℝ, 0 < g → g * (m : ℝ) ^ 5 ≤ 1 →
    opN (volume : Measure (XX m)) (volume : Measure (TT m))
        ((Dcut m (√(4 * 150 + 1)) (√(4 * 150 + 1)))ᶜ.indicator (WK m g))
      ≤ ENNReal.ofReal (3 * Real.exp (-(61 * VV m))) := by
  obtain ⟨M, hM⟩ := cb_ratio
  refine ⟨max M (200000 * (150 + 1)), fun m hm g hg hgm => ?_⟩
  have hmM := (le_max_left _ _).trans hm
  have hmB := (le_max_right _ _).trans hm
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hgm1 : g * m ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hm1 (by norm_num)) hg.le) hgm
  have hg1 : g ≤ 1 := (le_mul_of_one_le_right hg.le hm1).trans hgm1
  have hrat : cb (√2 * g) ≤ 9 * cb g := by
    refine hM g hg ?_
    calc M * g ^ 2 ≤ m * g ^ 2 := by gcongr
      _ = g * m * g := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul _
  have hV := VV_pos m
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨ν, _, _⟩ := exists_haar
  have hcb := cb_pos ν hg
  have hcb2 := cb_pos ν (mul_pos hs hg)
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card (Edge m) := ⟨_, rfl⟩
  -- the two comparison kernels
  obtain ⟨T, hT⟩ : ∃ T : ℝ → Om m → ℝ≥0∞, T = fun g' p => hz g p.1 * hz g p.2.1 * cT g g' p := ⟨_, rfl⟩
  have hTm : ∀ g', Measurable (T g') := fun g' => by
    rw [hT]
    exact (((measurable_hz g).comp measurable_fst).mul
      ((measurable_hz g).comp (measurable_fst.comp measurable_snd))).mul (measurable_cT g g')
  have k1 : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal ((cb g ^ n)⁻¹ * Real.exp (-(75 * VV m))) * T g p)
      ≤ ENNReal.ofReal (Real.exp (-(61 * VV m))) := by
    refine (scaled_opN (A := ENNReal.ofReal (cb g) ^ n) (by rw [hT, hn]; exact conv_opN hg hg)).trans ?_
    rw [← ENNReal.ofReal_pow hcb.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (cb g ^ n)⁻¹ * Real.exp (-(75 * VV m)) * cb g ^ n = Real.exp (-(75 * VV m)) := by
      have := (pow_pos hcb n).ne'; field_simp
    rw [this]; exact Real.exp_le_exp.2 (by linarith)
  have k2 : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal ((cb g ^ n)⁻¹ * Real.exp (-(75 * VV m))) * T (√2 * g) p)
      ≤ ENNReal.ofReal (Real.exp (-(61 * VV m))) := by
    refine (scaled_opN (A := ENNReal.ofReal (cb (√2 * g)) ^ n)
      (by rw [hT, hn]; exact conv_opN hg (mul_pos hs hg))).trans ?_
    rw [← ENNReal.ofReal_pow hcb2.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h9 : (9 : ℝ) ≤ Real.exp 4 := by
      calc (9 : ℝ) = 3 ^ 2 := by norm_num
        _ ≤ Real.exp 2 ^ 2 := by gcongr; exact exp_two
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have h9' := pow_edge_le (m := m) (by norm_num) h9 (by norm_num)
    rw [← hn] at h9'
    calc _ ≤ (cb g ^ n)⁻¹ * Real.exp (-(75 * VV m)) * (9 * cb g) ^ n := by gcongr
      _ = 9 ^ n * Real.exp (-(75 * VV m)) := by
          rw [mul_pow]; have := (pow_pos hcb n).ne'; field_simp
      _ ≤ Real.exp (3 * 4 * VV m) * Real.exp (-(75 * VV m)) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e : ENNReal.ofReal (3 * Real.exp (-(61 * VV m)))
      = ENNReal.ofReal (Real.exp (-(61 * VV m))) + ENNReal.ofReal (Real.exp (-(61 * VV m)))
        + ENNReal.ofReal (Real.exp (-(61 * VV m))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [e]
  refine opN_three ((hTm g).const_mul _) ((hTm g).const_mul _) k1 k1 k2 fun p => ?_
  by_cases hp : p ∈ Dcut m (√(4 * 150 + 1)) (√(4 * 150 + 1))
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hp)]; exact zero_le
  rw [Set.indicator_of_mem (show p ∈ (Dcut m _ _)ᶜ from hp)]
  by_cases hc : p ∈ chart m g
  swap
  · rw [WK, Set.indicator_of_notMem hc]; exact zero_le
  have t0 := aT_nonneg g p
  have t1 := aS_nonneg g p
  have t2 := aS'_nonneg g p
  have ha := action_split g p
  have ecT : cT g g p = (∏ v : NonRoot m, dg g (tv p v)) * ENNReal.ofReal (Real.exp (-aT g p)) := by
    rw [cT, aT, neg_div]
  have ecT2 : cT g (√2 * g) p
      = (∏ v : NonRoot m, dg g (tv p v)) * ENNReal.ofReal (Real.exp (-(aT g p / 2))) := by
    rw [cT, aT, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    congr 3
    have := hg.ne'
    field_simp
  have bound : ∀ {y : ℝ}, 75 * VV m + y ≤ action g p → WK m g p
      ≤ ENNReal.ofReal ((cb g ^ n)⁻¹ * Real.exp (-(75 * VV m)))
        * (hz g p.1 * hz g p.2.1 * ((∏ v : NonRoot m, dg g (tv p v)) * ENNReal.ofReal (Real.exp (-y)))) := by
    intro y hy
    rw [WK_eq hg, ← hn]
    calc _ ≤ hz g p.1 * hz g p.2.1 * (∏ v : NonRoot m, dg g (tv p v))
          * ENNReal.ofReal ((cb g ^ n)⁻¹ * Real.exp (-(75 * VV m)) * Real.exp (-y)) := by
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          rw [mul_assoc, ← Real.exp_add]
          gcongr; linarith
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
  have cases : 150 * VV m < aS g p ∨ 150 * VV m < aS' g p ∨ 150 * VV m < aT g p := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    exact hp (Dcut_of_action (by norm_num) hg hmN hmB hgm hc hcon.1 hcon.2.1 hcon.2.2)
  rw [hT]
  dsimp only
  rw [ecT, ecT2]
  rcases cases with h | h | h
  · exact (bound (y := aT g p) (by rw [ha]; linarith)).trans (le_self_add.trans le_self_add)
  · exact (bound (y := aT g p) (by rw [ha]; linarith)).trans (le_add_self.trans le_self_add)
  · exact (bound (y := aT g p / 2) (by rw [ha]; linarith)).trans le_add_self

/-! ### The comparison on the whole operator -/

theorem exp_V_le {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-VV m) ≤ Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 : (m : ℝ) ^ (7 / 4 : ℝ) ≤ m ^ 2 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have h2 : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm0).trans (by linarith)
  have h3 := Real.log_nonneg hm1
  calc 1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m ≤ 1 / 8 * (m : ℝ) ^ 2 * m := by gcongr
    _ ≤ VV m := by unfold VV; nlinarith [pow_pos hm0 3, pow_pos hm0 2]

/-- **Comparison of the whole kernels.** There are `C, m₀` such that for all `m ≥ m₀` and `β ≥ m¹⁰` the
kernels of the Wilson transfer (extended by zero outside the chart) and of the Gaussian operator differ
in norm by at most `(C m⁴/√β + C exp(-m^{7/4} log m / 8)) Λ`, with `Λ` the norm of the Gaussian
operator. There is no cutoff in the statement. -/
theorem kernel_main : ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
    opN (volume : Measure (XX m)) (volume : Measure (TT m))
        (fun p => ENNReal.ofReal |(WK m (√β)⁻¹ p).toReal - GR m p|)
      ≤ ENNReal.ofReal (C * m ^ 4 / √β
            + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)))
          * opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) := by
  obtain ⟨C, m₀, hC, main⟩ := kernel_split (K := √(4 * 150 + 1)) (H := √(4 * 150 + 1))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨m₁, hW⟩ := wilson_cut
  refine ⟨C + 6, max m₀ (max m₁ 1), by linarith, fun m hm β hβ => ?_⟩
  have h0 := (le_max_left _ _).trans hm
  have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm1 : (1 : ℝ) ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hsβ : 0 < √β := Real.sqrt_pos.2 hβ0
  have hgm : (√β)⁻¹ * (m : ℝ) ^ 5 ≤ 1 := by
    rw [inv_mul_le_iff₀ hsβ, mul_one]
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]; exact hβ
  obtain ⟨L, hL⟩ : ∃ L, L = opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) := ⟨_, rfl⟩
  have hlow := gauss_lower m
  rw [← hL] at hlow
  have hcut : ENNReal.ofReal (3 * Real.exp (-(61 * VV m)))
      ≤ ENNReal.ofReal (3 * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m))) * L := by
    calc _ = ENNReal.ofReal (3 * Real.exp (-VV m)) * ENNReal.ofReal (Real.exp (-(60 * VV m))) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; congr 3; ring
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hlow
          have := exp_V_le hmN; linarith
  have h2 := main m h0 β hβ
  rw [← hL] at h2 ⊢
  refine h2.trans ((add_le_add (add_le_add_right ((hW m h1 _ (inv_pos.2 hsβ) hgm).trans hcut) _)
    ((gauss_cut m).trans hcut)).trans ?_)
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have : 0 ≤ (m : ℝ) ^ 4 / √β := by positivity
  rw [mul_div_assoc, mul_div_assoc]
  linarith

/-- **The estimate of formula (1) on matrix elements between gauge-invariant functions.** The part of
the Gaussian operator outside the chart is not seen here; it is in `kernel_main`, and the full formula
(1) is `formula_one` in `Invariant.lean`.

There are `C, m₀`, independent of `m` and `β`, such that for `m ≥ m₀`, `β ≥ m¹⁰` and all real
gauge-invariant `φ, ψ` of norm at most one in `L²(SU(2)^E)`, the matrix element `⟨φ, M D M ψ⟩` with Haar
measure and the Gaussian matrix element of the images of `φ, ψ` in `L²(dz)` differ by at most
`(C m⁴/√β + C exp(-m^{7/4} log m / 8)) Λ`. Both integrals converge absolutely. `Λ` is the norm of the
Gaussian kernel on all of `L²(dz)`; it equals the norm on the invariant subspace by `Lam_inv`. -/
theorem wilson_main : ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (φ ψ : (Edge m → SU2) → ℝ),
    Measurable φ → Measurable ψ →
    (∀ h U, φ (act h U) = φ U) → (∀ h U, ψ (act h U) = ψ U) →
    ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1 →
    ∫⁻ U, ENNReal.ofReal |ψ U| ^ 2 ∂hp ν (Edge m) ≤ 1 →
    Integrable (fun q => φ q.1 * (ker (kS (√β)⁻¹) (wS (√β)⁻¹) q.1 q.2).toReal * ψ q.2)
        ((hp ν (Edge m)).prod (hp ν (Edge m))) ∧
    Integrable (fun p : Om m => hatR (√β)⁻¹ φ p.1 * GR m p * hatR (√β)⁻¹ ψ p.2.1) ∧
    ‖(∫ q, φ q.1 * (ker (kS (√β)⁻¹) (wS (√β)⁻¹) q.1 q.2).toReal * ψ q.2
          ∂(hp ν (Edge m)).prod (hp ν (Edge m)))
        - ∫ p : Om m, hatR (√β)⁻¹ φ p.1 * GR m p * hatR (√β)⁻¹ ψ p.2.1‖ₑ
      ≤ ENNReal.ofReal (C * m ^ 4 / √β
            + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)))
          * opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) := by
  obtain ⟨C, m₀, hC, main⟩ := kernel_main
  refine ⟨C, max m₀ 1, hC, ?_⟩
  intro m hm β hβ ν _ _ φ ψ hφ hψ hφi hψi hφ2 hψ2
  have hm1 : (1 : ℝ) ≤ m := (le_max_right _ _).trans hm
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨h1, h2, h3⟩ := matrix_le_kernel ν (by exact_mod_cast hm1)
    (inv_pos.2 (Real.sqrt_pos.2 hβ0)) hφ hψ hφi hψi hφ2 hψ2
  exact ⟨h1, h2, h3.trans (main m ((le_max_left _ _).trans hm) β hβ)⟩

end P4
