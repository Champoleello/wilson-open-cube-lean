import P4Uniform.SpAbs
import P4Uniform.LowMode

/-!
# The reference Gaussian and the Mehler form
-/

open MeasureTheory ENNReal Finset

namespace P4
variable {m : ℕ} (n : NC m)

/-- Normalized top function. -/
noncomputable abbrev e0 (x : XX m) : ℝ := EJ (rJ n.μ) 0 x
/-- Top value of the Mehler kernel. -/
noncomputable def Pr : ℝ := ∏ j : Chord m × Fin 3, √(rJ n.μ j)

theorem Pr_pos : 0 < Pr n := prod_pos fun j _ => Real.sqrt_pos.2 (rr_pos _)
theorem e0_pos (x : XX m) : 0 < e0 n x := EJ_pos (rJ_pos n.μ) (rJ_lt n.μ n.pos) 0 x
theorem cont_e0 : Continuous (e0 n) := continuous_EJ _ _

theorem Om_e0 (x : XX m) : OmP (fun p : Chord m × Fin 3 => n.μ p.1) x = √(zO n).toReal * e0 n x := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∏ j : Chord m × Fin 3, √(qq (rJ n.μ j) / √(2 * Real.pi)) := ⟨_, rfl⟩
  have C0 : 0 < C := by
    rw [hC]; exact prod_pos fun j _ => Real.sqrt_pos.2 (div_pos (qq_pos (rJ_pos n.μ j) (rJ_lt n.μ n.pos j)) (by positivity))
  have e : ∀ x, e0 n x = C * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x := fun x => by
    unfold e0 EJ PJ E1 OmP
    rw [prod_mul_distrib, ← hC, ← Real.exp_sum, neg_div, sum_div, ← sum_neg_distrib]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    have : qq (rJ n.μ j) ^ 2 = 2 * √(n.μ j.1 + n.μ j.1 ^ 2 / 4) := by
      unfold rJ; rw [qq_rr (n.pos _), Real.sq_sqrt (by positivity)]
    rw [this]; simp only [Pi.zero_apply]; ring
  have a : ∫ x : XX m, OmP (fun p : Chord m × Fin 3 => n.μ p.1) x ^ 2 = (zO n).toReal := by
    unfold zO
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg _) ((mOm n).pow_const 2).aestronglyMeasurable]
  have b := EJ0_norm n.μ n.pos
  have c : ∀ x, EJ (rJ n.μ) 0 x ^ 2 = C ^ 2 * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x ^ 2 := fun x => by
    rw [show EJ (rJ n.μ) 0 x = e0 n x from rfl, e]; ring
  simp only [c] at b
  rw [integral_const_mul, a] at b
  have z := zO_pos n
  have : √(zO n).toReal * C = 1 := by
    rw [← Real.sqrt_sq C0.le, ← Real.sqrt_mul z.le, mul_comm, b, Real.sqrt_one]
  rw [e, ← mul_assoc, this, one_mul]

/-- Power of `2π` for the chords. -/
noncomputable def pC (m : ℕ) : ℝ := (2 * Real.pi) ^ (3 * (Fintype.card (Chord m) : ℝ) / 2)
theorem pC_pos : 0 < pC m := by unfold pC; positivity

theorem nuW_kJ (x x' : XX m) (y : TY m) : nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) (tri x x' y)
    = (zO n).toReal * pC m * (e0 n x * kJ (rJ n.μ) x x' * e0 n x') * Real.exp (-(∑ t, y t ^ 2) / 2) := by
  have w : nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) (tri x x' y)
      = OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * Real.exp (-N3 n (tri x x' y) / 2) * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x' := rfl
  have q : √(zO n).toReal * √(zO n).toReal = (zO n).toReal := Real.mul_self_sqrt (zO_pos n).le
  have k : Real.exp (-N3 n (tri x x' y) / 2) = pC m * kJ (rJ n.μ) x x' * Real.exp (-(∑ t, y t ^ 2) / 2) := by
    rw [kJ_eq n.pos]
    change _ = pC m * ((pC m)⁻¹ * _) * _
    rw [mul_inv_cancel_left₀ pC_pos.ne', ← Real.exp_add]
    congr 1
    have s : ∀ f : Chord m × Fin 3 → ℝ, ∑ c : Fin 3, ∑ i, f (i, c) = ∑ j, f j := fun f => by rw [Fintype.sum_prod_type, sum_comm]
    rw [s fun j => (x' j - x j) ^ 2, s fun j => n.μ j.1 * x j ^ 2, s fun j => n.μ j.1 * x' j ^ 2]
    change -(∑ j, (x' j - x j) ^ 2 + ∑ t, 1 * y t ^ 2 + (∑ j : Chord m × Fin 3, n.μ j.1 * x j ^ 2 + ∑ j : Chord m × Fin 3, n.μ j.1 * x' j ^ 2) / 2) / 2 = _
    simp only [one_mul]; ring
  rw [w, k, Om_e0, Om_e0]
  linear_combination (e0 n x * e0 n x' * pC m * kJ (rJ n.μ) x x' * Real.exp (-(∑ t, y t ^ 2) / 2)) * q

/-- Gaussian integral of the temporal modes. -/
noncomputable def gT (m : ℕ) : ℝ≥0∞ := ∫⁻ y : TY m, ENNReal.ofReal (Real.exp (-(∑ t, y t ^ 2) / 2))

theorem gT_eq (b : ℝ) (hb : 0 < b) : ∫⁻ y : TY m, ENNReal.ofReal (Real.exp (-b * (∑ t, y t ^ 2))) = ENNReal.ofReal (√(Real.pi / b) ^ Fintype.card (Tl m × Fin 3)) := by
  have e : ∀ y : TY m, Real.exp (-b * (∑ t, y t ^ 2)) = ∏ t, Real.exp (-b * y t ^ 2) := fun y => by rw [← Real.exp_sum, mul_sum]
  simp only [e]
  have I : Integrable (fun y : TY m => ∏ t, Real.exp (-b * y t ^ 2)) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (-b * x ^ 2)) fun _ => integrable_exp_neg_mul_sq hb
  rw [← ofReal_integral_eq_lintegral_ofReal I (.of_forall fun y => prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  rw [integral_fintype_prod_volume_eq_prod fun (_ : Tl m × Fin 3) x => Real.exp (-b * x ^ 2)]
  rw [prod_const, integral_gaussian, card_univ]

theorem mker : Measurable fun q : XX m × XX m => e0 n q.1 * kJ (rJ n.μ) q.1 q.2 * e0 n q.2 :=
  ((((cont_e0 n).comp continuous_fst).mul (continuous_kJ _)).mul ((cont_e0 n).comp continuous_snd)).measurable

theorem ker0 (x x' : XX m) : 0 ≤ e0 n x * kJ (rJ n.μ) x x' * e0 n x' := mul_nonneg (mul_nonneg (e0_pos n x).le (kJ_nonneg _ _ _)) (e0_pos n x').le

theorem fac_int {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ] {μ' : Measure Y} {k : X → X → ℝ} (k0 : ∀ x x', 0 ≤ k x x')
    (mk : Measurable fun q : X × X => ENNReal.ofReal (k q.1 q.2)) {e : Y → ℝ} (me : Measurable e) {c : ℝ} (c0 : 0 ≤ c)
    {F : X → X → ℝ≥0∞} (hF : Measurable fun q : X × X => F q.1 q.2) :
    ∫⁻ x, ∫⁻ x', ∫⁻ y, ENNReal.ofReal (c * k x x' * e y) * F x x' ∂μ' ∂μ ∂μ
      = ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (e y) ∂μ') * ∫⁻ x, ∫⁻ x', ENNReal.ofReal (k x x') * F x x' ∂μ ∂μ := by
  have i1 : ∀ x x', ∫⁻ y, ENNReal.ofReal (c * k x x' * e y) * F x x' ∂μ'
      = ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (e y) ∂μ') * (ENNReal.ofReal (k x x') * F x x') := fun x x' => by
    have h : ∀ y, ENNReal.ofReal (c * k x x' * e y) * F x x' = (ENNReal.ofReal c * (ENNReal.ofReal (k x x') * F x x')) * ENNReal.ofReal (e y) := fun y => by
      rw [ENNReal.ofReal_mul (mul_nonneg c0 (k0 x x')), ENNReal.ofReal_mul c0]; ring
    simp only [h]
    rw [lintegral_const_mul _ me.ennreal_ofReal]; ring
  simp only [i1]
  have i3 : Measurable fun x => ∫⁻ x', ENNReal.ofReal (k x x') * F x x' ∂μ := (mk.mul hF).lintegral_prod_right'
  rw [← lintegral_const_mul _ i3]
  refine lintegral_congr fun x => ?_
  have : Measurable fun x' => ENNReal.ofReal (k x x') * F x x' := (mk.mul hF).comp measurable_prodMk_left
  rw [lintegral_const_mul _ this]

theorem lint_ab {F : XX m → XX m → ℝ≥0∞} (hF : Measurable fun q : XX m × XX m => F q.1 q.2) :
    zN n * ∫⁻ s, F (fun j => s (.inl j)) (fun j => s (.inr (.inl j))) ∂nuN n
      = ENNReal.ofReal ((zO n).toReal * pC m) * gT m * ∫⁻ x, ∫⁻ x', ENNReal.ofReal (e0 n x * kJ (rJ n.μ) x x' * e0 n x') * F x x' := by
  have mF : Measurable fun s : S3p m => F (fun j => s (.inl j)) (fun j => s (.inr (.inl j))) :=
    hF.comp (f := fun s : S3p m => ((fun j => s (.inl j) : XX m), (fun j => s (.inr (.inl j)) : XX m))) (by fun_prop)
  have z := zO_pos n; have p := pC_pos (m := m)
  have mG : Measurable fun s : S3p m => ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s) * F (fun j => s (.inl j)) (fun j => s (.inr (.inl j))) :=
    (measurable_nuW _ _).ennreal_ofReal.mul mF
  rw [← lint_nuN n mF, ← lint_tri mG]
  have eF : ∀ (x x' : XX m) (y : TY m), F (fun j => tri x x' y (.inl j)) (fun j => tri x x' y (.inr (.inl j))) = F x x' := fun _ _ _ => rfl
  simp only [nuW_kJ, eF]
  exact fac_int (ker0 n) (mker n).ennreal_ofReal (e := fun y : TY m => Real.exp (-(∑ t, y t ^ 2) / 2)) (by fun_prop) (by positivity) hF

theorem lint_one : ∫⁻ x, ∫⁻ x', ENNReal.ofReal (e0 n x * kJ (rJ n.μ) x x' * e0 n x') = ENNReal.ofReal (Pr n) := by
  have mk := (mker n).ennreal_ofReal
  have L := memLp_EJ (rJ_pos n.μ) (rJ_lt n.μ n.pos) 0
  have b := BJ_EJ0 n.μ n.pos L
  have e : ∫ x : XX m, EJ (rJ n.μ) 0 x * EJ (rJ n.μ) 0 x = 1 := by simpa only [sq] using EJ0_norm n.μ n.pos
  rw [e, mul_one] at b
  rw [← lintegral_prod (fun q : XX m × XX m => ENNReal.ofReal (e0 n q.1 * kJ (rJ n.μ) q.1 q.2 * e0 n q.2)) mk.aemeasurable]
  have I : Integrable (fun q : XX m × XX m => e0 n q.1 * kJ (rJ n.μ) q.1 q.2 * e0 n q.2) := integrable_BJ (rJ_pos n.μ) L L
  rw [← Measure.volume_eq_prod, ← ofReal_integral_eq_lintegral_ofReal I (.of_forall fun q => ker0 n q.1 q.2)]
  congr 1

/-- The partition functions. -/
theorem zN_eq : zN n = ENNReal.ofReal ((zO n).toReal * pC m) * gT m * ENNReal.ofReal (Pr n) := by
  haveI := prob_nuN n
  have := lint_ab n (F := fun _ _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at this
  rw [this, lint_one]

/-- **The pair of endpoints.** -/
theorem lint_pair {F : XX m → XX m → ℝ≥0∞} (hF : Measurable fun q : XX m × XX m => F q.1 q.2) :
    ENNReal.ofReal (Pr n) * ∫⁻ s, F (fun j => s (.inl j)) (fun j => s (.inr (.inl j))) ∂nuN n
      = ∫⁻ x, ∫⁻ x', ENNReal.ofReal (e0 n x * kJ (rJ n.μ) x x' * e0 n x') * F x x' := by
  have a := lint_ab n hF
  have z := zN_ne n
  rw [zN_eq] at a z
  have c0 : ENNReal.ofReal ((zO n).toReal * pC m) * gT m ≠ 0 := (mul_ne_zero_iff.1 z.1).1
  have c1 : ENNReal.ofReal ((zO n).toReal * pC m) * gT m ≠ ⊤ := fun h => z.2 (by
    rw [h, ENNReal.top_mul]; exact (ENNReal.ofReal_pos.2 (Pr_pos n)).ne')
  rw [mul_assoc] at a
  exact (ENNReal.mul_right_inj c0 c1).1 a

theorem map_pair : (nuN n).map (fun s : S3p m => ((fun j => s (.inl j) : XX m), (fun j => s (.inr (.inl j)) : XX m)))
    = (ENNReal.ofReal (Pr n))⁻¹ • (volume : Measure (XX m × XX m)).withDensity fun q => ENNReal.ofReal (e0 n q.1 * kJ (rJ n.μ) q.1 q.2 * e0 n q.2) := by
  have mp : Measurable fun s : S3p m => ((fun j => s (.inl j) : XX m), (fun j => s (.inr (.inl j)) : XX m)) := by fun_prop
  have P0 := (ENNReal.ofReal_pos.2 (Pr_pos n)).ne'
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  rw [lintegral_map mF mp, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (mker n).ennreal_ofReal mF, smul_eq_mul,
    ← ENNReal.mul_right_inj P0 ENNReal.ofReal_ne_top, ← mul_assoc, ENNReal.mul_inv_cancel P0 ENNReal.ofReal_ne_top, one_mul,
    Measure.volume_eq_prod, lintegral_prod _ ((mker n).ennreal_ofReal.mul mF).aemeasurable]
  exact lint_pair n (F := fun x x' => F (x, x')) mF

/-- **The Gaussian form.** -/
theorem int_pair {f h : XX m → ℝ} (mf : Measurable f) (mh : Measurable h) :
    ∫ s, f (fun j => s (.inl j)) * h (fun j => s (.inr (.inl j))) ∂nuN n = (Pr n)⁻¹ * BJ (rJ n.μ) (fun x => f x * e0 n x) (fun x => h x * e0 n x) := by
  have mp : Measurable fun s : S3p m => ((fun j => s (.inl j) : XX m), (fun j => s (.inr (.inl j)) : XX m)) := by fun_prop
  have mg : Measurable fun q : XX m × XX m => f q.1 * h q.2 := (mf.comp measurable_fst).mul (mh.comp measurable_snd)
  rw [← integral_map (f := fun q : XX m × XX m => f q.1 * h q.2) mp.aemeasurable mg.aestronglyMeasurable, map_pair, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (mker n).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_inv, ENNReal.toReal_ofReal (Pr_pos n).le, smul_eq_mul]
  unfold BJ
  congr 1
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (ker0 n _ _), smul_eq_mul]; ring

theorem muN_eq : muN n = (volume : Measure (XX m)).withDensity fun x => ENNReal.ofReal (e0 n x ^ 2) := by
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have z := zO_pos n
  rw [lintegral_withDensity_eq_lintegral_mul _ ((cont_e0 n).measurable.pow_const 2).ennreal_ofReal mF, ← ENNReal.mul_right_inj (zO_ne n).1 (zO_ne n).2,
    ← lint_muN n mF, ← lintegral_const_mul' _ _ (zO_ne n).2]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, Om_e0, mul_pow, Real.sq_sqrt z.le, ENNReal.ofReal_mul z.le, ENNReal.ofReal_toReal (zO_ne n).2, mul_assoc]

theorem int_mu (f : XX m → ℝ) : ∫ x, f x ∂muN n = ∫ x, e0 n x ^ 2 * f x := by
  rw [muN_eq, integral_withDensity_eq_integral_toReal_smul ((cont_e0 n).measurable.pow_const 2).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

theorem memLp_e0 {f : XX m → ℝ} (mf : Measurable f) : MemLp f 2 (muN n) ↔ MemLp (fun x => f x * e0 n x) 2 := by
  have m2 : Measurable fun x => f x * e0 n x := mf.mul (cont_e0 n).measurable
  rw [memLp_two_iff_integrable_sq mf.aestronglyMeasurable, memLp_two_iff_integrable_sq m2.aestronglyMeasurable, muN_eq,
    integrable_withDensity_iff_integrable_smul' ((cont_e0 n).measurable.pow_const 2).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]; ring

end P4
