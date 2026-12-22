import P4Uniform.Mehler

/-!
# The two top levels of a product Mehler kernel on `L²(ℝ^J)`
-/

open MeasureTheory ENNReal Finset

namespace P4

variable {J : Type*} [Fintype J] {r : J → ℝ}

theorem k1_nonneg (r x y : ℝ) : 0 ≤ k1 r x y := by unfold k1; positivity

theorem kJ_nonneg (r x y : J → ℝ) : 0 ≤ kJ r x y := prod_nonneg fun _ _ => k1_nonneg _ _ _

theorem kJ_symm (r x y : J → ℝ) : kJ r x y = kJ r y x := by
  unfold kJ k1; exact prod_congr rfl fun j _ => by ring_nf

theorem continuous_kJ (r : J → ℝ) : Continuous fun p : (J → ℝ) × (J → ℝ) => kJ r p.1 p.2 := by
  unfold kJ k1; fun_prop

theorem kJ_mass (h0 : ∀ j, 0 < r j) (x : J → ℝ) : ∫⁻ y, ENNReal.ofReal (kJ r x y) ≤ 1 := by
  have i : Integrable (fun y : J → ℝ => ∏ j, Gs (x j) 1 (y j)) :=
    Integrable.fintype_prod (f := fun j t => Gs (x j) 1 t) fun j => (Gs_int _ one_pos).1
  have e : ∫ y : J → ℝ, ∏ j, Gs (x j) 1 (y j) = 1 := by
    rw [integral_fintype_prod_volume_eq_prod fun j t => Gs (x j) 1 t]
    exact prod_eq_one fun j _ => (Gs_int _ one_pos).2
  calc _ ≤ ∫⁻ y : J → ℝ, ENNReal.ofReal (∏ j, Gs (x j) 1 (y j)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (prod_le_prod (fun j _ => k1_nonneg _ _ _) fun j _ => k1_le (h0 j) _ _)
    _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun y => prod_nonneg fun j _ =>
          Gs_nonneg _ _ _), e, ENNReal.ofReal_one]

/-- The form of the kernel. -/
noncomputable def BJ (r : J → ℝ) (f g : (J → ℝ) → ℝ) : ℝ :=
  ∫ p : (J → ℝ) × (J → ℝ), f p.1 * kJ r p.1 p.2 * g p.2

theorem sq_kJ (h0 : ∀ j, 0 < r j) {f : (J → ℝ) → ℝ} (hf : MemLp f 2) :
    Integrable (fun p : (J → ℝ) × (J → ℝ) => f p.1 ^ 2 * kJ r p.1 p.2)
      ∧ ∫ p : (J → ℝ) × (J → ℝ), f p.1 ^ 2 * kJ r p.1 p.2 ≤ ∫ x, f x ^ 2 := by
  have hk := (continuous_kJ r).measurable
  have hs := hf.integrable_sq
  have m1 : AEStronglyMeasurable (fun p : (J → ℝ) × (J → ℝ) => f p.1 ^ 2 * kJ r p.1 p.2) :=
    (hf.1.comp_fst.pow 2).mul hk.aestronglyMeasurable
  have nn : ∀ p : (J → ℝ) × (J → ℝ), 0 ≤ f p.1 ^ 2 * kJ r p.1 p.2 := fun p =>
    mul_nonneg (sq_nonneg _) (kJ_nonneg _ _ _)
  have b : ∫⁻ p : (J → ℝ) × (J → ℝ), ENNReal.ofReal (f p.1 ^ 2 * kJ r p.1 p.2)
      ≤ ENNReal.ofReal (∫ x, f x ^ 2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (by
      rw [← Measure.volume_eq_prod]; exact m1.aemeasurable.ennreal_ofReal),
      ofReal_integral_eq_lintegral_ofReal hs (.of_forall fun x => sq_nonneg _)]
    refine lintegral_mono fun x => ?_
    simp only [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (f x ^ 2) * 1 := by gcongr; exact kJ_mass h0 x
      _ = _ := mul_one _
  refine ⟨⟨m1, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall nn)]
    exact b.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall nn) m1]
    exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => sq_nonneg _) b

theorem sq_kJ' (h0 : ∀ j, 0 < r j) {g : (J → ℝ) → ℝ} (hg : MemLp g 2) :
    Integrable (fun p : (J → ℝ) × (J → ℝ) => g p.2 ^ 2 * kJ r p.1 p.2)
      ∧ ∫ p : (J → ℝ) × (J → ℝ), g p.2 ^ 2 * kJ r p.1 p.2 ≤ ∫ x, g x ^ 2 := by
  obtain ⟨a, b⟩ := sq_kJ h0 hg
  have mp : MeasurePreserving (Prod.swap : (J → ℝ) × (J → ℝ) → _) := Measure.measurePreserving_swap
  have me : MeasurableEmbedding (Prod.swap : (J → ℝ) × (J → ℝ) → (J → ℝ) × (J → ℝ)) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have e : (fun p : (J → ℝ) × (J → ℝ) => g p.2 ^ 2 * kJ r p.1 p.2)
      = (fun p : (J → ℝ) × (J → ℝ) => g p.1 ^ 2 * kJ r p.1 p.2) ∘ Prod.swap := by
    funext p; simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]; rw [kJ_symm]
  rw [e]
  exact ⟨(mp.integrable_comp_emb me).2 a, (mp.integral_comp me _).trans_le b⟩

theorem integrable_BJ (h0 : ∀ j, 0 < r j) {f g : (J → ℝ) → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun p : (J → ℝ) × (J → ℝ) => f p.1 * kJ r p.1 p.2 * g p.2) := by
  refine ((sq_kJ h0 hf).1.add (sq_kJ' h0 hg).1).mono
    ((hf.1.comp_fst.mul (continuous_kJ r).aestronglyMeasurable).mul hg.1.comp_snd)
    (.of_forall fun p => ?_)
  have := kJ_nonneg r p.1 p.2
  simp only [Pi.add_apply]
  have pq : 0 ≤ (f p.1 ^ 2 + g p.2 ^ 2) * kJ r p.1 p.2 := mul_nonneg (by positivity) this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← add_mul, abs_of_nonneg pq, mul_right_comm, abs_mul, abs_of_nonneg this]
  refine mul_le_mul_of_nonneg_right ?_ this
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f p.1 + g p.2), sq_nonneg (f p.1 - g p.2),
    sq_nonneg (f p.1), sq_nonneg (g p.2)]

theorem BJ_abs (h0 : ∀ j, 0 < r j) {f g : (J → ℝ) → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    |BJ r f g| ≤ ((∫ x, f x ^ 2) + ∫ x, g x ^ 2) / 2 := by
  obtain ⟨a, b⟩ := sq_kJ h0 hf
  obtain ⟨c, d⟩ := sq_kJ' h0 hg
  unfold BJ
  calc _ ≤ ∫ p : (J → ℝ) × (J → ℝ), |f p.1 * kJ r p.1 p.2 * g p.2| := abs_integral_le_integral_abs
    _ ≤ ∫ p : (J → ℝ) × (J → ℝ), 1 / 2 * (f p.1 ^ 2 * kJ r p.1 p.2 + g p.2 ^ 2 * kJ r p.1 p.2) := by
        refine integral_mono (integrable_BJ h0 hf hg).abs ((a.add c).const_mul _) fun p => ?_
        have := kJ_nonneg r p.1 p.2
        dsimp only
        rw [mul_right_comm, abs_mul, abs_of_nonneg this, ← add_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ this
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f p.1 + g p.2), sq_nonneg (f p.1 - g p.2)]
    _ ≤ _ := by rw [integral_const_mul, integral_add a c]; linarith

theorem BJ_congr {f f' g g' : (J → ℝ) → ℝ} (h1 : f =ᵐ[volume] f') (h2 : g =ᵐ[volume] g') :
    BJ r f g = BJ r f' g' := by
  refine integral_congr_ae ?_
  have q1 : ∀ᵐ p : (J → ℝ) × (J → ℝ), f p.1 = f' p.1 := Measure.quasiMeasurePreserving_fst.ae h1
  have q2 : ∀ᵐ p : (J → ℝ) × (J → ℝ), g p.2 = g' p.2 := Measure.quasiMeasurePreserving_snd.ae h2
  filter_upwards [q1, q2] with p a b
  rw [a, b]

theorem BJ_symm (f g : (J → ℝ) → ℝ) : BJ r f g = BJ r g f := by
  have mp : MeasurePreserving (Prod.swap : (J → ℝ) × (J → ℝ) → _) := Measure.measurePreserving_swap
  have me : MeasurableEmbedding (Prod.swap : (J → ℝ) × (J → ℝ) → (J → ℝ) × (J → ℝ)) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  unfold BJ
  rw [← mp.integral_comp me]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]; rw [kJ_symm]; ring

theorem BJ_add (h0 : ∀ j, 0 < r j) {f f' g : (J → ℝ) → ℝ} (hf : MemLp f 2) (hf' : MemLp f' 2)
    (hg : MemLp g 2) : BJ r (f + f') g = BJ r f g + BJ r f' g := by
  unfold BJ
  rw [← integral_add (integrable_BJ h0 hf hg) (integrable_BJ h0 hf' hg)]
  exact integral_congr_ae (.of_forall fun p => by simp only [Pi.add_apply]; ring)

theorem BJ_smul (c : ℝ) (f g : (J → ℝ) → ℝ) : BJ r (c • f) g = c * BJ r f g := by
  unfold BJ
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Partial integration of the form. -/
theorem BJ_iter (h0 : ∀ j, 0 < r j) {f g : (J → ℝ) → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) {c : ℝ}
    {g' : (J → ℝ) → ℝ} (h : ∀ x, ∫ y, kJ r x y * g y = c * g' x) :
    BJ r f g = c * ∫ x, f x * g' x := by
  have i := integrable_BJ h0 hf hg
  unfold BJ
  rw [Measure.volume_eq_prod] at i ⊢
  rw [integral_prod _ i, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_assoc]
  rw [integral_const_mul, h]; ring

/-! ### On `L²` -/

/-- The Hilbert space. -/
noncomputable abbrev HJ (J : Type*) [Fintype J] := Lp ℝ 2 (volume : Measure (J → ℝ))

theorem inner_HJ {f g : (J → ℝ) → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]; simp [mul_comm]

theorem bound_of_quad {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (b : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (h : ∀ f g, |b f g| ≤ (‖f‖ ^ 2 + ‖g‖ ^ 2) / 2) (f g : H) : ‖b f g‖ ≤ 1 * ‖f‖ * ‖g‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have a := norm_pos_iff.2 hf
  have c := norm_pos_iff.2 hg
  have := h (‖f‖⁻¹ • f) (‖g‖⁻¹ • g)
  rw [map_smul, map_smul, LinearMap.smul_apply, norm_smul, norm_smul, norm_inv, norm_inv, norm_norm,
    norm_norm, inv_mul_cancel₀ a.ne', inv_mul_cancel₀ c.ne', smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    abs_of_pos (inv_pos.2 a), abs_of_pos (inv_pos.2 c)] at this
  rw [Real.norm_eq_abs, one_mul]
  have e : |b f g| = ‖f‖ * ‖g‖ * (‖g‖⁻¹ * (‖f‖⁻¹ * |b f g|)) := by field_simp
  rw [e]
  nlinarith [mul_pos a c]

theorem normsq_HJ (f : HJ J) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by simp [sq])

/-- The form as a bounded bilinear form on `L²`. -/
theorem exists_BL (h0 : ∀ j, 0 < r j) : ∃ B : HJ J →L[ℝ] HJ J →L[ℝ] ℝ, ∀ f g, B f g = BJ r f g := by
  obtain ⟨b, hb⟩ : ∃ b : HJ J →ₗ[ℝ] HJ J →ₗ[ℝ] ℝ, ∀ f g, b f g = BJ r f g := by
    have ad : ∀ f f' g : HJ J, BJ r (f + f' : HJ J) g = BJ r f g + BJ r f' g := fun f f' g => by
      rw [BJ_congr (Lp.coeFn_add f f') (Filter.EventuallyEq.refl _ _), BJ_add h0 (Lp.memLp f) (Lp.memLp f') (Lp.memLp g)]
    have sm : ∀ (c : ℝ) (f g : HJ J), BJ r (c • f : HJ J) g = c • BJ r f g := fun c f g => by
      rw [BJ_congr (Lp.coeFn_smul c f) (Filter.EventuallyEq.refl _ _), BJ_smul, smul_eq_mul]
    exact ⟨LinearMap.mk₂ ℝ (fun f g : HJ J => BJ r f g) ad sm
      (fun f g g' => by rw [BJ_symm, ad, BJ_symm _ f, BJ_symm _ f])
      (fun c f g => by rw [BJ_symm, sm, BJ_symm]), fun f g => rfl⟩
  refine ⟨b.mkContinuous₂ 1 (bound_of_quad b fun f g => ?_), fun f g => hb f g⟩
  rw [hb, normsq_HJ, normsq_HJ]
  exact BJ_abs h0 (Lp.memLp f) (Lp.memLp g)

variable (h0 : ∀ j, 0 < r j) (h1 : ∀ j, r j < 1)
include h0 h1

/-- Coherent states span a dense subspace. -/
theorem dense_EJ : Dense (Submodule.span ℝ (Set.range fun u => (memLp_EJ h0 h1 u).toLp (EJ r u))
    : Set (HJ J)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have ho : ∀ u, ∫ x, EJ r u x * f x = 0 := by
    intro u
    have := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨u, rfl⟩)
    dsimp only at this
    rwa [← Lp.toLp_coeFn f (Lp.memLp f), inner_HJ, ] at this
  have hq := fun j => qq_pos (h0 j) (h1 j)
  have ex : ∀ (t x : J → ℝ), Real.exp (∑ i, t i * x i) * (EJ r 0 x * f x)
      = Real.exp ((∑ j, (t j / qq (r j)) ^ 2) / 2) * (EJ r (fun j => t j / qq (r j)) x * f x) := by
    intro t x
    rw [EJ_exp r (fun j => t j / qq (r j))]
    have a : ∑ j, qq (r j) * (t j / qq (r j)) * x j = ∑ i, t i * x i :=
      sum_congr rfl fun j _ => by rw [mul_div_cancel₀ _ (hq j).ne']
    have b : Real.exp ((∑ j, (t j / qq (r j)) ^ 2) / 2) * Real.exp (-(∑ j, (t j / qq (r j)) ^ 2) / 2) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    rw [a]
    linear_combination -(Real.exp (∑ i, t i * x i) * EJ r 0 x * f x) * b
  have z := laplace_zero (g := fun x => EJ r 0 x * f x)
    (fun t => by
      simp only [ex]
      exact ((memLp_EJ h0 h1 _).integrable_mul (Lp.memLp f)).const_mul _)
    (fun t => by simp only [ex]; rw [integral_const_mul, ho, mul_zero])
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [z] with x hx
  exact (mul_eq_zero.1 hx).resolve_left (EJ_pos h0 h1 0 x).ne'

theorem BJ_EJ (u v : J → ℝ) : BJ r (EJ r u) (EJ r v)
    = (∏ j, √(r j)) * Real.exp (∑ j, r j * (u j * v j)) := by
  rw [BJ_iter h0 (memLp_EJ h0 h1 u) (memLp_EJ h0 h1 v) (kJ_EJ h0 h1 v), (int_EJ h0 h1 _ _).2]
  congr 2; exact sum_congr rfl fun j _ => by ring

/-- First level. -/
theorem BJ_top {f : (J → ℝ) → ℝ} (hf : MemLp f 2) : BJ r f f ≤ (∏ j, √(r j)) * ∫ x, f x ^ 2 := by
  obtain ⟨B, hB⟩ := exists_BL (r := r) h0
  have eB : ∀ {f g : (J → ℝ) → ℝ} (hf : MemLp f 2) (hg : MemLp g 2), B (hf.toLp f) (hg.toLp g) = BJ r f g :=
    fun hf hg => (hB _ _).trans (BJ_congr hf.coeFn_toLp hg.coeFn_toLp)
  have := first_level B (fun u => (memLp_EJ h0 h1 u).toLp (EJ r u)) (L := ∏ j, √(r j)) (r := r)
    (dense_EJ h0 h1) (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (fun j => (h0 j).le) (fun j => (h1 j).le)
    (fun u v => by rw [inner_HJ]; exact (int_EJ h0 h1 u v).2)
    (fun u v => by rw [eB]; exact BJ_EJ h0 h1 u v) (hf.toLp f)
  rw [eB, inner_HJ] at this
  simpa only [sq] using this

/-- Second level. -/
theorem BJ_sec {ρ : ℝ} (hρ : ∀ i j, r i * r j ≤ ρ) {f : (J → ℝ) → ℝ} (hf : MemLp f 2)
    (f0 : ∫ x, EJ r 0 x * f x = 0) (f1 : ∀ j, ∫ x, (x j * EJ r 0 x) * f x = 0) :
    BJ r f f ≤ (∏ j, √(r j)) * ρ * ∫ x, f x ^ 2 := by
  classical
  obtain ⟨B, hB⟩ := exists_BL (r := r) h0
  have eB : ∀ {f g : (J → ℝ) → ℝ} (hf : MemLp f 2) (hg : MemLp g 2), B (hf.toLp f) (hg.toLp g) = BJ r f g :=
    fun hf hg => (hB _ _).trans (BJ_congr hf.coeFn_toLp hg.coeFn_toLp)
  have := second_level B (fun u => (memLp_EJ h0 h1 u).toLp (EJ r u)) (L := ∏ j, √(r j)) (r := r)
    (dense_EJ h0 h1) (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (fun j => (h0 j).le) (fun j => (h1 j).le) hρ
    (fun u v => by rw [inner_HJ]; exact (int_EJ h0 h1 u v).2)
    (fun u v => by rw [eB]; exact BJ_EJ h0 h1 u v)
    (fun j => (memLp_lJ h0 h1 j).toLp _) (fun j v => by rw [inner_HJ]; exact int_lJ h0 h1 j v)
    (hf.toLp f) (by rw [inner_HJ]; exact f0) (fun j => by
      rw [inner_HJ]
      have e : ∀ x : J → ℝ, qq (r j) * x j * EJ r 0 x * f x = qq (r j) * (x j * EJ r 0 x * f x) :=
        fun x => by ring
      simp only [e]; rw [integral_const_mul, f1, mul_zero])
  rw [eB, inner_HJ] at this
  simpa only [sq] using this

end P4
