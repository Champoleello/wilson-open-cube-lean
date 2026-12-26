import P4Uniform.EntP4
import Mathlib.Probability.Independence.Basic

/-!
# Second moments of the reference Gaussian, colour by colour
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
set_option linter.unusedSectionVars false
variable {J T : Type*} [Fintype J] [Fintype T]

/-- One colour of a point. -/
def cl3 (c : Fin 3) (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : J ⊕ (J ⊕ T) → ℝ :=
  Sum.elim (fun j => s (.inl (j, c))) (Sum.elim (fun j => s (.inr (.inl (j, c)))) fun t => s (.inr (.inr (t, c))))

/-- The point with given colours. -/
def gl (f : Fin 3 → J ⊕ (J ⊕ T) → ℝ) : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ :=
  Sum.elim (fun p => f p.2 (.inl p.1)) (Sum.elim (fun p => f p.2 (.inr (.inl p.1))) fun p => f p.2 (.inr (.inr p.1)))

theorem cl_gl (f : Fin 3 → J ⊕ (J ⊕ T) → ℝ) (c : Fin 3) : cl3 c (gl f) = f c := by
  ext (j | j | t) <;> rfl

theorem cl_add (c : Fin 3) (s s' : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : cl3 c (s + s') = cl3 c s + cl3 c s' := by
  ext (j | j | t) <;> rfl

theorem cl_sub (c : Fin 3) (s s' : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : cl3 c (s - s') = cl3 c s - cl3 c s' := by
  ext (j | j | t) <;> rfl

theorem cl_neg (c : Fin 3) (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : cl3 c (-s) = -cl3 c s := by
  ext (j | j | t) <;> rfl

theorem measurable_cl (c : Fin 3) : Measurable (cl3 c : ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) → _) := by
  refine measurable_pi_lambda _ ?_
  rintro (j | j | t) <;> exact measurable_pi_apply _

theorem measurable_gl {Φ : (J ⊕ (J ⊕ T) → ℝ) → (J ⊕ (J ⊕ T) → ℝ)} (mΦ : Measurable Φ) :
    Measurable fun v : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => gl fun c => Φ (cl3 c v) := by
  refine measurable_pi_lambda _ ?_
  rintro (⟨j, c⟩ | ⟨j, c⟩ | ⟨t, c⟩)
  · exact (measurable_pi_apply (.inl j)).comp (mΦ.comp (measurable_cl c))
  · exact (measurable_pi_apply (.inr (.inl j))).comp (mΦ.comp (measurable_cl c))
  · exact (measurable_pi_apply (.inr (.inr t))).comp (mΦ.comp (measurable_cl c))

theorem Nsq_cl (μ : J → ℝ) (κ : T → ℝ) (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) :
    Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s = ∑ c, Nsq μ κ (cl3 c s) := by
  unfold Nsq
  simp only [Fintype.sum_prod_type_right, sum_add_distrib, ← sum_div]
  rfl

theorem Nsq_nonneg {μ : J → ℝ} {κ : T → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (s : J ⊕ (J ⊕ T) → ℝ) : 0 ≤ Nsq μ κ s := by
  unfold Nsq
  have a := sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (hμ j) (sq_nonneg (s (.inl j)))
  have b := sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (hμ j) (sq_nonneg (s (.inr (.inl j))))
  have c := sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (hκ j) (sq_nonneg (s (.inr (.inr j))))
  have d := sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (s (.inr (.inl j)) - s (.inl j))
  linarith

theorem nuW_cl (μ : J → ℝ) (κ : T → ℝ) (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) :
    nuW (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s = ∏ c, nuW μ κ (cl3 c s) := by
  unfold nuW OmP
  rw [Nsq_cl]
  simp only [← Real.exp_add, ← Real.exp_sum]
  congr 1
  simp only [Fintype.sum_prod_type_right, sum_add_distrib, ← sum_div, sum_neg_distrib]
  rfl

theorem measurable_nuW (μ : J → ℝ) (κ : T → ℝ) : Measurable (nuW μ κ) := by
  have mOm : Measurable (OmP μ) := by unfold OmP; fun_prop
  unfold nuW Nsq
  exact ((mOm.comp (by fun_prop)).mul (by fun_prop)).mul (mOm.comp (by fun_prop))

/-- The Gaussian is the image of a standard one, colour by colour. -/
theorem whiten3 {μ : J → ℝ} {κ : T → ℝ} (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) :
    ∃ Φ : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J ⊕ (J ⊕ T) → ℝ), (∀ v, Nsq μ κ (Φ v) ≤ ∑ i, v i ^ 2) ∧
      (gm ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))).map (fun v => gl fun c => Φ (cl3 c v))
        = nuP (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) := by
  obtain ⟨E, Φ, Ψ, inj, hν, -, quad, -, -, ex⟩ := whiten hμ hκ
  refine ⟨Φ, fun v => ?_, ?_⟩
  · rw [quad]; unfold EntData.qb
    have a := sum_nonneg fun i (_ : i ∈ univ) => mul_self_nonneg (E.L1 v i)
    have b := sum_nonneg fun i (_ : i ∈ univ) => mul_self_nonneg (E.L2 v i)
    simp only [← sq] at *; linarith
  · obtain ⟨Φ3, h3⟩ : ∃ Φ3 : ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) →ₗ[ℝ] _, ∀ v, Φ3 v = gl fun c => Φ (cl3 c v) :=
      ⟨{ toFun := fun v => gl fun c => Φ (cl3 c v)
         map_add' := fun u v => by
          simp only [cl_add, map_add]; ext (j | j | t) <;> rfl
         map_smul' := fun a v => by
          have : ∀ c, cl3 c (a • v) = a • cl3 c v := fun c => by ext (j | j | t) <;> rfl
          simp only [this, map_smul]; ext (j | j | t) <;> rfl }, fun _ => rfl⟩
    have i3 : Function.Injective Φ3 := by
      intro u v h
      rw [h3, h3] at h
      have : ∀ c, cl3 c u = cl3 c v := fun c => inj (by rw [← cl_gl (fun c => Φ (cl3 c u)) c, h, cl_gl])
      ext (⟨j, c⟩ | ⟨j, c⟩ | ⟨t, c⟩)
      · exact congrFun (this c) (.inl j)
      · exact congrFun (this c) (.inr (.inl j))
      · exact congrFun (this c) (.inr (.inr t))
    have := map_gauss Φ3 i3 (measurable_nuW (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1)) fun v => by
      rw [nuW_cl, h3]
      simp only [cl_gl, ex, ← Real.exp_sum]
      congr 1
      simp only [← sum_div, sum_neg_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type_right, sum_add_distrib]
      rfl
    unfold nuP
    rw [← this]; congr 1; funext v; exact (h3 v).symm

section mom
variable {μ : J → ℝ} {κ : T → ℝ} (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t)

/-- The reference Gaussian with three colours. -/
noncomputable abbrev nu3 (μ : J → ℝ) (κ : T → ℝ) : Measure ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) :=
  nuP (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1)

theorem sq_exp (x : ℝ) : x ^ 2 ≤ Real.exp x + Real.exp (-x) ∧ x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ Real.exp y + Real.exp (-y) ∧ y ^ 4 ≤ 24 * (Real.exp y + Real.exp (-y)) := fun y hy => by
    have a := Real.sum_le_exp_of_nonneg hy 5
    have b := Real.one_sub_le_exp_neg y
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at a
    norm_num at a
    have c := Real.exp_pos (-y)
    refine ⟨?_, ?_⟩
    · nlinarith [pow_nonneg hy 3, sq_nonneg (y ^ 2 - 4)]
    · nlinarith [pow_nonneg hy 3, sq_nonneg y]
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · have := h (-x) (by linarith)
    rw [neg_neg, neg_sq, Even.neg_pow (by decide : Even 4)] at this
    constructor <;> [linarith [this.1]; linarith [this.2]]

/-- Moments of a linear functional of a standard Gaussian. -/
theorem lin_mom {ι : Type*} [Fintype ι] (l : (ι → ℝ) →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (hl : ∀ v, l v ^ 2 ≤ K * ∑ i, v i ^ 2) :
    ∫⁻ v, ENNReal.ofReal (l v ^ 2) ∂gm ι ≤ ENNReal.ofReal (4 * K) ∧ ∫⁻ v, ENNReal.ofReal (l v ^ 4) ∂gm ι ≤ ENNReal.ofReal (96 * K ^ 2) := by
  classical
  rcases hK.eq_or_lt with h0 | K0
  · have : ∀ v, l v = 0 := fun v => by have := hl v; rw [← h0, zero_mul] at this; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    simp [this]
  obtain ⟨k, hk⟩ : ∃ k, k = √K := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; exact Real.sqrt_pos.2 K0
  have k2 : k ^ 2 = K := by rw [hk]; exact Real.sq_sqrt hK
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, u = fun i => l (Pi.single i 1) / k := ⟨_, rfl⟩
  have lu : ∀ v, l v = k * ∑ i, u i * v i := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ l v, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by ext j; simp [Pi.single_apply, eq_comm]
    rw [this, hu, smul_eq_mul]; field_simp
  have u1 : ∑ i, u i ^ 2 ≤ 1 := by
    have h := hl u
    rw [lu, ← k2] at h
    simp only [← sq] at h
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, u i ^ 2 := ⟨_, rfl⟩
    rw [← hS] at h ⊢
    have S0 : 0 ≤ S := by rw [hS]; positivity
    rw [mul_pow, mul_le_mul_iff_right₀ (by positivity)] at h
    nlinarith
  have ee : Real.exp ((∑ i, u i ^ 2) / 2) ≤ 2 := by
    have : Real.exp ((∑ i, u i ^ 2) / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have h2 := Real.one_sub_le_exp_neg (1 / 2)
    have h3 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have I : ∀ w : ι → ℝ, Integrable (fun x => Real.exp (∑ i, w i * x i)) (gm ι) := fun w =>
    by_contra fun h => by
      have := int_exp_lin w
      rw [integral_undef h] at this
      exact (Real.exp_pos _).ne this
  obtain ⟨X, hX⟩ : ∃ X : (ι → ℝ) → ℝ, X = fun v => ∑ i, u i * v i := ⟨_, rfl⟩
  have base : ∫⁻ v, ENNReal.ofReal (Real.exp (X v) + Real.exp (-X v)) ∂gm ι ≤ ENNReal.ofReal 4 := by
    have e : ∀ v, Real.exp (-X v) = Real.exp (∑ i, (-u i) * v i) := fun v => by rw [hX]; simp [sum_neg_distrib]
    have i1 : Integrable (fun v => Real.exp (X v)) (gm ι) := by rw [hX]; exact I u
    have i2 : Integrable (fun v => Real.exp (-X v)) (gm ι) := by simp only [e]; exact I _
    refine (ofReal_integral_eq_lintegral_ofReal (i1.add i2) (.of_forall fun v => (add_pos (Real.exp_pos _) (Real.exp_pos _)).le)).symm.le.trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have a := integral_add i1 i2
    refine a.le.trans ?_
    simp only [e]
    rw [int_exp_lin, hX, int_exp_lin]
    simp only [neg_sq]; linarith
  have mX : Measurable X := by rw [hX]; fun_prop
  constructor
  · calc _ ≤ ∫⁻ v, ENNReal.ofReal K * ENNReal.ofReal (Real.exp (X v) + Real.exp (-X v)) ∂gm ι := lintegral_mono fun v => by
          rw [← ENNReal.ofReal_mul hK, lu, mul_pow, k2]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK)
          rw [hX]; exact (sq_exp _).1
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal 4 := by
          rw [lintegral_const_mul _ (by fun_prop)]; gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hK, mul_comm]
  · calc _ ≤ ∫⁻ v, ENNReal.ofReal (24 * K ^ 2) * ENNReal.ofReal (Real.exp (X v) + Real.exp (-X v)) ∂gm ι := lintegral_mono fun v => by
          rw [← ENNReal.ofReal_mul (by positivity), lu, mul_pow, ← k2]
          refine ENNReal.ofReal_le_ofReal ?_
          have := (sq_exp (X v)).2
          rw [hX] at this ⊢
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ k ^ 4)
          linarith
      _ ≤ ENNReal.ofReal (24 * K ^ 2) * ENNReal.ofReal 4 := by
          rw [lintegral_const_mul _ (by fun_prop)]; gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- One colour as a linear map. -/
def clL (c : Fin 3) : ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) →ₗ[ℝ] (J ⊕ (J ⊕ T) → ℝ) where
  toFun := cl3 c
  map_add' := cl_add c
  map_smul' a v := by ext (j | j | t) <;> rfl

theorem sq_cl (c : Fin 3) (v : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ∑ i, cl3 c v i ^ 2 ≤ ∑ i, v i ^ 2 := by
  have : ∑ i, v i ^ 2 = ∑ c, ∑ i, cl3 c v i ^ 2 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type_right, sum_add_distrib]; rfl
  rw [this]
  exact single_le_sum (f := fun c => ∑ i, cl3 c v i ^ 2) (fun c _ => by positivity) (mem_univ c)

include hμ hκ in
/-- Moments of a linear functional of one colour. -/
theorem mom_lin (c : Fin 3) (l : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (hl : ∀ x, l x ^ 2 ≤ K * Nsq μ κ x) :
    ∫⁻ s, ENNReal.ofReal (l (cl3 c s) ^ 2) ∂nu3 μ κ ≤ ENNReal.ofReal (4 * K) ∧
    ∫⁻ s, ENNReal.ofReal (l (cl3 c s) ^ 4) ∂nu3 μ κ ≤ ENNReal.ofReal (96 * K ^ 2) := by
  obtain ⟨Φ, h1, h2⟩ := whiten3 hμ hκ
  have ml : Measurable l := l.continuous_of_finiteDimensional.measurable
  have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
  have mg := measurable_gl mΦ
  have key := lin_mom ((l ∘ₗ Φ) ∘ₗ clL c) hK fun v => by
    refine (hl _).trans (mul_le_mul_of_nonneg_left ((h1 _).trans (sq_cl c v)) hK)
  unfold nu3
  have p2 : Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => ENNReal.ofReal (l (cl3 c s) ^ 2) := ((ml.comp (measurable_cl c)).pow_const 2).ennreal_ofReal
  have p4 : Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => ENNReal.ofReal (l (cl3 c s) ^ 4) := ((ml.comp (measurable_cl c)).pow_const 4).ennreal_ofReal
  rw [← h2, lintegral_map p2 mg,
    lintegral_map p4 mg]
  simp only [cl_gl]
  exact key

include hμ hκ in
/-- Different colours are independent. -/
theorem col_prod {c c' : Fin 3} (h : c ≠ c') {f : (J ⊕ (J ⊕ T) → ℝ) × (J ⊕ (J ⊕ T) → ℝ) → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ s, f (cl3 c s, cl3 c' s) ∂nu3 μ κ = ∫⁻ s', ∫⁻ s, f (cl3 c s, cl3 c' s') ∂nu3 μ κ ∂nu3 μ κ := by
  classical
  obtain ⟨Φ, h1, h2⟩ := whiten3 hμ hκ
  have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
  have mg := measurable_gl mΦ
  haveI : IsProbabilityMeasure (nu3 μ κ) := by unfold nu3; rw [← h2]; exact Measure.isProbabilityMeasure_map mg.aemeasurable
  have ind : IndepFun (cl3 c) (cl3 c') (nu3 μ κ) := by
    unfold nu3
    rw [← h2]
    have base : iIndepFun (fun i (v : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) => v i) (gm _) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    obtain ⟨S, hS⟩ : ∃ S : Fin 3 → Finset ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))),
        S = fun c => univ.filter fun i => Sum.elim (fun p => p.2) (Sum.elim (fun p => p.2) fun p => p.2) i = c := ⟨_, rfl⟩
    have dis : Disjoint (S c) (S c') := by
      rw [hS, disjoint_left]; intro i hi hi'
      simp only [mem_filter, mem_univ, true_and] at hi hi'
      exact h (hi.symm.trans hi')
    have two := base.indepFun_finset (S c) (S c') dis fun i => measurable_pi_apply i
    have rc : ∀ d, ∃ G : (S d → ℝ) → (J ⊕ (J ⊕ T) → ℝ), Measurable G ∧ ∀ v : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ,
        cl3 d v = G fun i => v i := fun d => by
      refine ⟨fun w => Sum.elim (fun j => w ⟨.inl (j, d), by rw [hS]; simp⟩) (Sum.elim (fun j => w ⟨.inr (.inl (j, d)), by rw [hS]; simp⟩)
        fun j => w ⟨.inr (.inr (j, d)), by rw [hS]; simp⟩), ?_, fun v => rfl⟩
      refine measurable_pi_lambda _ ?_
      rintro (j | j | t) <;> exact measurable_pi_apply _
    obtain ⟨G, mG, hG⟩ := rc c
    obtain ⟨G', mG', hG'⟩ := rc c'
    have := two.comp (mΦ.comp mG) (mΦ.comp mG')
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_cl c).aemeasurable (measurable_cl c').aemeasurable,
      Measure.map_map ((measurable_cl c).prodMk (measurable_cl c')) mg, Measure.map_map (measurable_cl c) mg, Measure.map_map (measurable_cl c') mg]
    have := (indepFun_iff_map_prod_eq_prod_map_map ((mΦ.comp mG).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)).aemeasurable
      ((mΦ.comp mG').comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)).aemeasurable).1 this
    have e : ∀ d, cl3 d ∘ (fun v : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => gl fun c => Φ (cl3 c v)) = fun v => Φ (cl3 d v) := fun d => by
      funext v; exact cl_gl _ d
    rw [e, e]
    have e2 : ((fun a => (cl3 c a, cl3 c' a)) ∘ fun v : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => gl fun c => Φ (cl3 c v))
        = fun v => (Φ (cl3 c v), Φ (cl3 c' v)) := by funext v; exact Prod.ext (cl_gl _ c) (cl_gl _ c')
    rw [e2]
    simp only [hG, hG']
    exact this
  have mp := (indepFun_iff_map_prod_eq_prod_map_map (measurable_cl c).aemeasurable (measurable_cl c').aemeasurable).1 ind
  haveI := Measure.isProbabilityMeasure_map (μ := nu3 μ κ) (measurable_cl c).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := nu3 μ κ) (measurable_cl c').aemeasurable
  rw [← lintegral_map mf ((measurable_cl c).prodMk (measurable_cl c')), mp, lintegral_prod_symm _ mf.aemeasurable,
    lintegral_map mf.lintegral_prod_left' (measurable_cl c')]
  refine lintegral_congr fun s' => ?_
  exact lintegral_map (mf.comp measurable_prodMk_right) (measurable_cl c)

include hμ hκ in
/-- Exponential moment of `N²`. -/
theorem exp_N : ∫⁻ s, ENNReal.ofReal (Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s / 4)) ∂nu3 μ κ
    ≤ ENNReal.ofReal (2 ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))) := by
  obtain ⟨Φ, h1, h2⟩ := whiten3 hμ hκ
  have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
  have mg := measurable_gl mΦ
  have mN : Measurable fun s => ENNReal.ofReal (Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s / 4)) := by
    unfold Nsq; fun_prop
  have one : ∫ x, Real.exp (1 / 4 * x ^ 2) ∂gaussianReal 0 1 ≤ 2 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (1 / 4 * x ^ 2) = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * x ^ 2) := fun x => by
      unfold gaussianPDFReal
      rw [smul_eq_mul, mul_assoc, ← Real.exp_add]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      congr 2; ring
    simp only [this]
    rw [integral_const_mul, integral_gaussian]
    have pi0 := Real.pi_pos
    rw [inv_mul_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_div_eq_mul_div, div_one]; linarith
  calc _ = ∫⁻ v, ENNReal.ofReal (Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (gl fun c => Φ (cl3 c v)) / 4)) ∂gm _ := by
        unfold nu3; rw [← h2, lintegral_map mN mg]
    _ ≤ ∫⁻ v : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ, ENNReal.ofReal (∏ i, Real.exp (1 / 4 * v i ^ 2)) ∂gm _ := lintegral_mono fun v => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_sum, ← mul_sum]
        refine Real.exp_le_exp.2 ?_
        have a : ∑ i, v i ^ 2 = ∑ c, ∑ i, cl3 c v i ^ 2 := by
          simp only [Fintype.sum_sum_type, Fintype.sum_prod_type_right, sum_add_distrib]; rfl
        rw [Nsq_cl, a]
        simp only [cl_gl]
        have := sum_le_sum fun c (_ : c ∈ univ) => h1 (cl3 c v)
        linarith
    _ = ENNReal.ofReal (∏ _i : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)), ∫ x, Real.exp (1 / 4 * x ^ 2) ∂gaussianReal 0 1) := by
        unfold gm
        rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f := fun _ t => Real.exp (1 / 4 * t ^ 2)) fun _ => exp_sq_int (by norm_num))
          (.of_forall fun v => prod_nonneg fun _ _ => (Real.exp_pos _).le)]
        congr 1
        exact integral_fintype_prod_eq_prod (fun _ t => Real.exp (1 / 4 * t ^ 2))
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [prod_const, card_univ]
        exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) one _

end mom

end P4
