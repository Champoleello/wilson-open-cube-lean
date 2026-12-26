import P4Uniform.EntStep

/-!
# The whitened Gaussian of the two endpoints

Coordinates `(x, z, t)`; the endpoints are `x` and `r x + q z`, with `r² + q² = 1` in each mode.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
variable {ι κ J T : Type*} [Fintype ι] [Fintype κ] [Fintype J] [Fintype T]

theorem gd_eq (x : κ → ℝ) : gd x = (∏ _i : κ, (√(2 * Real.pi))⁻¹) * Real.exp (-(∑ i, x i ^ 2) / 2) := by
  unfold gd
  rw [← sum_neg_distrib, sum_div, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [gaussianPDFReal]

/-- A linear isometric involution preserves the Gaussian measure. -/
theorem mp_invol (S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (inv : ∀ x, S (S x) = x) (iso : ∀ x, ∑ i, S x i ^ 2 = ∑ i, x i ^ 2) :
    MeasurePreserving S (gm ι) (gm ι) := by
  have c : Continuous S := S.continuous_of_finiteDimensional
  have d : LinearMap.det S * LinearMap.det S = 1 := by
    rw [← LinearMap.det_comp]
    have : S ∘ₗ S = LinearMap.id := LinearMap.ext inv
    rw [this, LinearMap.det_id]
  have d0 : LinearMap.det S ≠ 0 := fun h => by simp [h] at d
  have ad : |(LinearMap.det S)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 d with h | h <;> simp [h]
  have vol : MeasurePreserving S (volume : Measure (ι → ℝ)) volume := ⟨c.measurable, by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ d0, ad]; simp⟩
  refine ⟨c.measurable, ?_⟩
  ext s hs
  have m : Measurable fun x : ι → ℝ => ENNReal.ofReal (gd x) := measurable_gd.ennreal_ofReal
  rw [Measure.map_apply c.measurable hs, gm_eq, withDensity_apply _ (c.measurable hs), withDensity_apply _ hs,
    ← vol.setLIntegral_comp_preimage hs m]
  refine lintegral_congr fun x => ?_
  rw [gd_eq, gd_eq, iso]

variable (r q : J → ℝ)

/-- The first endpoint. -/
def l1 : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun v j := v (.inl j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second endpoint. -/
def l2 : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun v j := r j * v (.inl j) + q j * v (.inr (.inl j))
  map_add' u v := by ext j; simp only [Pi.add_apply]; ring
  map_smul' c v := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The reflection exchanging the endpoints. -/
def swapL : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J ⊕ (J ⊕ T) → ℝ) where
  toFun v := Sum.elim (fun j => r j * v (.inl j) + q j * v (.inr (.inl j)))
    (Sum.elim (fun j => q j * v (.inl j) - r j * v (.inr (.inl j))) fun t => v (.inr (.inr t)))
  map_add' u v := by ext (j | j | t) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr] <;> ring
  map_smul' c v := by
    ext (j | j | t) <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr] <;> ring

theorem mp_split : MeasurePreserving (fun v : J ⊕ (J ⊕ T) → ℝ => (fun j => v (.inl j), fun j => v (.inr j)))
    (gm (J ⊕ (J ⊕ T))) ((gm J).prod (gm (J ⊕ T))) :=
  measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ (J ⊕ T) => gaussianReal 0 1)

theorem mp_l1 : MeasurePreserving (l1 : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J → ℝ)) (gm (J ⊕ (J ⊕ T))) (gm J) :=
  measurePreserving_fst.comp mp_split

variable {r q}

theorem mp_swap (h : ∀ j, r j ^ 2 + q j ^ 2 = 1) : MeasurePreserving (swapL r q : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] _) (gm _) (gm _) := by
  refine mp_invol _ (fun v => ?_) fun v => ?_
  · ext (j | j | t)
    · change r j * (r j * v (.inl j) + q j * v (.inr (.inl j))) + q j * (q j * v (.inl j) - r j * v (.inr (.inl j))) = _
      linear_combination (v (.inl j)) * h j
    · change q j * (r j * v (.inl j) + q j * v (.inr (.inl j))) - r j * (q j * v (.inl j) - r j * v (.inr (.inl j))) = _
      linear_combination (v (.inr (.inl j))) * h j
    · rfl
  · simp only [Fintype.sum_sum_type]
    rw [← add_assoc, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    change (r j * v (.inl j) + q j * v (.inr (.inl j))) ^ 2 + (q j * v (.inl j) - r j * v (.inr (.inl j))) ^ 2 = _
    linear_combination (v (.inl j) ^ 2 + v (.inr (.inl j)) ^ 2) * h j

omit [Fintype J] [Fintype T] in
theorem l1_swap (v : J ⊕ (J ⊕ T) → ℝ) : l1 (swapL r q v) = l2 r q v := rfl

theorem mp_l2 (h : ∀ j, r j ^ 2 + q j ^ 2 = 1) :
    MeasurePreserving (l2 r q : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J → ℝ)) (gm _) (gm J) := mp_l1.comp (mp_swap h)

omit [Fintype J] [Fintype T] in
theorem l2_swap (h : ∀ j, r j ^ 2 + q j ^ 2 = 1) (v : J ⊕ (J ⊕ T) → ℝ) : l2 r q (swapL r q v) = l1 v := by
  ext j
  change r j * (r j * v (.inl j) + q j * v (.inr (.inl j))) + q j * (q j * v (.inl j) - r j * v (.inr (.inl j))) = v (.inl j)
  linear_combination (v (.inl j)) * h j

theorem pos_model (h : ∀ j, r j ^ 2 + q j ^ 2 = 1) (hq : ∀ j, q j ≠ 0) (v : J ⊕ (J ⊕ T) → ℝ) (hv : v ≠ 0) :
    0 < ∑ i, v i * v i - (∑ j, l1 v j * l1 v j) / 2 - (∑ j, l2 r q v j * l2 r q v j) / 2 := by
  have e : ∑ i, v i * v i - (∑ j, l1 v j * l1 v j) / 2 - (∑ j, l2 r q v j * l2 r q v j) / 2
      = ∑ j, (v (.inr (.inl j)) ^ 2 / 2 + (q j * v (.inl j) - r j * v (.inr (.inl j))) ^ 2 / 2) + ∑ t, v (.inr (.inr t)) ^ 2 := by
    simp only [Fintype.sum_sum_type]
    have a : ∑ t, v (.inr (.inr t)) * v (.inr (.inr t)) = ∑ t, v (.inr (.inr t)) ^ 2 := sum_congr rfl fun t _ => by ring
    rw [a, sum_div, sum_div, ← add_assoc, ← sum_add_distrib, add_sub_right_comm, add_sub_right_comm, ← sum_sub_distrib, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    change v (.inl j) * v (.inl j) + v (.inr (.inl j)) * v (.inr (.inl j)) - v (.inl j) * v (.inl j) / 2
      - (r j * v (.inl j) + q j * v (.inr (.inl j))) * (r j * v (.inl j) + q j * v (.inr (.inl j))) / 2 = _
    linear_combination (-(v (.inl j) ^ 2 + v (.inr (.inl j)) ^ 2) / 2) * h j
  rw [e]
  have p1 : ∀ j, 0 ≤ v (.inr (.inl j)) ^ 2 / 2 + (q j * v (.inl j) - r j * v (.inr (.inl j))) ^ 2 / 2 := fun j => by positivity
  have s1 := sum_nonneg fun j (_ : j ∈ univ) => p1 j
  have s2 := sum_nonneg fun t (_ : t ∈ univ) => sq_nonneg (v (.inr (.inr t)))
  refine lt_of_le_of_ne (add_nonneg s1 s2) fun h0 => hv ?_
  have o := (add_eq_zero_iff_of_nonneg s1 s2).1 h0.symm
  have z1 := (sum_eq_zero_iff_of_nonneg fun j _ => p1 j).1 o.1
  have z2 := (sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (v (.inr (.inr t)))).1 o.2
  have w : ∀ j, v (.inr (.inl j)) = 0 := fun j => by
    have := z1 j (mem_univ _)
    refine pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (v (.inr (.inl j))), sq_nonneg (q j * v (.inl j) - r j * v (.inr (.inl j)))])
  ext (j | j | t)
  · have := z1 j (mem_univ _)
    rw [w j] at this
    have : (q j * v (.inl j)) ^ 2 = 0 := by nlinarith
    exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_left (hq j)
  · exact w j
  · exact pow_eq_zero_iff two_ne_zero |>.1 (z2 t (mem_univ _))

theorem nsq_le_sum (v : ι → ℝ) : ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
  have p : 0 ≤ ∑ i, v i ^ 2 := by positivity
  have : ‖v‖ ≤ √(∑ i, v i ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.abs_le_sqrt (single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (Real.sq_sqrt p)

theorem exp_sum_int {c : ℝ} (hc : c < 1 / 2) : Integrable (fun x : κ → ℝ => Real.exp (c * ∑ i, x i ^ 2)) (gm κ) := by
  have : Integrable (fun x : κ → ℝ => ∏ i, Real.exp (c * x i ^ 2)) (gm κ) :=
    Integrable.fintype_prod (f := fun _ t => Real.exp (c * t ^ 2)) fun _ => exp_sq_int hc
  refine this.congr (.of_forall fun x => ?_)
  dsimp only; rw [mul_sum, Real.exp_sum]

/-- Exponential moment with a square integrable endpoint factor. -/
theorem mom_model (h : ∀ j, r j ^ 2 + q j ^ 2 = 1) (hq : ∀ j, q j ≠ 0) : ∃ c C : ℝ, 0 < c ∧ c < 1 / 4 ∧ 0 ≤ C ∧
    ∀ f g : (J → ℝ) → ℝ≥0∞, Measurable f → Measurable g →
      ∫⁻ z : J ⊕ (J ⊕ T) → ℝ, f (l1 z) * g (l2 r q z) * ENNReal.ofReal (Real.exp (c * ‖z‖ ^ 2)) ∂gm _
        ≤ ENNReal.ofReal C * ((∫⁻ x, f x ^ 2 ∂gm J) + ∫⁻ x, g x ^ 2 ∂gm J) := by
  obtain ⟨c, c0, c1, c2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 32 ∧ ∀ j, c ≤ q j ^ 2 / 32 := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · exact ⟨1 / 32, by norm_num, le_rfl, fun j => isEmptyElim j⟩
    · obtain ⟨j0, hj⟩ := Finite.exists_min fun j => q j ^ 2
      have := hq j0
      refine ⟨min (1 / 32) (q j0 ^ 2 / 32), by positivity, min_le_left _ _, fun j => (min_le_right _ _).trans ?_⟩
      have := hj j; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ w : J ⊕ T → ℝ, Real.exp (1 / 4 * ∑ i, w i ^ 2) ∂gm _ := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  have side : ∀ f : (J → ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ z : J ⊕ (J ⊕ T) → ℝ, f (l1 z) ^ 2 * ENNReal.ofReal (Real.exp (c * (∑ i, z i ^ 2) + (∑ j, (l2 r q z j ^ 2 - l1 z j ^ 2)) / 16)) ∂gm _
        ≤ ENNReal.ofReal M * ∫⁻ x, f x ^ 2 ∂gm J := fun f mf => by
    have pt : ∀ z : J ⊕ (J ⊕ T) → ℝ, c * (∑ i, z i ^ 2) + (∑ j, (l2 r q z j ^ 2 - l1 z j ^ 2)) / 16 ≤ 1 / 4 * ∑ i, z (.inr i) ^ 2 := fun z => by
      simp only [Fintype.sum_sum_type]
      have a : ∑ j, (c * z (.inl j) ^ 2 + c * z (.inr (.inl j)) ^ 2 + (l2 r q z j ^ 2 - l1 z j ^ 2) / 16) ≤ ∑ j, 1 / 4 * z (.inr (.inl j)) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        change c * z (.inl j) ^ 2 + c * z (.inr (.inl j)) ^ 2 + ((r j * z (.inl j) + q j * z (.inr (.inl j))) ^ 2 - z (.inl j) ^ 2) / 16 ≤ _
        obtain ⟨x, hx⟩ : ∃ x, x = z (.inl j) := ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y, y = z (.inr (.inl j)) := ⟨_, rfl⟩
        rw [← hx, ← hy]
        have h1 := mul_le_mul_of_nonneg_right (c2 j) (sq_nonneg x)
        have h2 := mul_le_mul_of_nonneg_right c1 (sq_nonneg y)
        have hj := h j
        have e : (r j * x + q j * y) ^ 2 - x ^ 2 = -(q j ^ 2 * x ^ 2) + 2 * (r j * q j * (x * y)) + q j ^ 2 * y ^ 2 := by
          linear_combination x ^ 2 * hj
        have k : 2 * (r j * q j * (x * y)) ≤ q j ^ 2 * x ^ 2 / 2 + 2 * r j ^ 2 * y ^ 2 := by
          nlinarith [sq_nonneg (q j * x - 2 * (r j * y))]
        have k2 : r j ^ 2 * y ^ 2 + q j ^ 2 * y ^ 2 = y ^ 2 := by linear_combination y ^ 2 * hj
        have k3 : 0 ≤ q j ^ 2 * y ^ 2 := by positivity
        have k4 := sq_nonneg y
        rw [e]; linarith
      have b : c * ∑ t, z (.inr (.inr t)) ^ 2 ≤ 1 / 4 * ∑ t, z (.inr (.inr t)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_div] at a
      linarith
    have m2 : Measurable fun w : J ⊕ T → ℝ => ENNReal.ofReal (Real.exp (1 / 4 * ∑ i, w i ^ 2)) := by fun_prop
    have me : Measurable fun p : (J → ℝ) × (J ⊕ T → ℝ) => f p.1 ^ 2 * ENNReal.ofReal (Real.exp (1 / 4 * ∑ i, p.2 i ^ 2)) :=
      ((mf.comp measurable_fst).pow_const 2).mul (m2.comp measurable_snd)
    calc _ ≤ ∫⁻ z : J ⊕ (J ⊕ T) → ℝ, f (fun j => z (.inl j)) ^ 2 * ENNReal.ofReal (Real.exp (1 / 4 * ∑ i, z (.inr i) ^ 2)) ∂gm _ :=
          lintegral_mono fun z => mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (pt z))) _
      _ = ∫⁻ p, f p.1 ^ 2 * ENNReal.ofReal (Real.exp (1 / 4 * ∑ i, p.2 i ^ 2)) ∂((gm J).prod (gm (J ⊕ T))) := mp_split.lintegral_comp me
      _ = (∫⁻ x, f x ^ 2 ∂gm J) * ∫⁻ w : J ⊕ T → ℝ, ENNReal.ofReal (Real.exp (1 / 4 * ∑ i, w i ^ 2)) ∂gm _ :=
          lintegral_prod_mul (mf.pow_const 2).aemeasurable m2.aemeasurable
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (exp_sum_int (by norm_num)) (.of_forall fun _ => (Real.exp_pos _).le), ← hM, mul_comm]
      _ ≤ _ := le_rfl
  refine ⟨c, M, c0, by linarith, M0, fun f g mf mg => ?_⟩
  have s1 := side f mf
  have s2 := side g mg
  have ml1 : Measurable (l1 : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J → ℝ)) := mp_l1.measurable
  have ml2 : Measurable (l2 r q : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] (J → ℝ)) := (mp_l2 h).measurable
  have mm : ∀ g : (J → ℝ) → ℝ≥0∞, Measurable g → ∀ a : ℝ, Measurable fun z : J ⊕ (J ⊕ T) → ℝ => g (l1 z) ^ 2 * ENNReal.ofReal (Real.exp (c * (∑ i, z i ^ 2) + (∑ j, (l2 r q z j ^ 2 - l1 z j ^ 2)) / 16)) :=
    fun g mg a => ((mg.comp ml1).pow_const 2).mul (by
      have m1 : ∀ j, Measurable fun z : J ⊕ (J ⊕ T) → ℝ => l1 z j := fun j => (measurable_pi_apply j).comp ml1
      have m2 : ∀ j, Measurable fun z : J ⊕ (J ⊕ T) → ℝ => l2 r q z j := fun j => (measurable_pi_apply j).comp ml2
      fun_prop)
  have s3 := (mp_swap (T := T) h).lintegral_comp (mm g mg 0)
  have sw : ∀ z : J ⊕ (J ⊕ T) → ℝ, ∑ i, swapL r q z i ^ 2 = ∑ i, z i ^ 2 := fun z => by
    simp only [Fintype.sum_sum_type]
    rw [← add_assoc, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    change (r j * z (.inl j) + q j * z (.inr (.inl j))) ^ 2 + (q j * z (.inl j) - r j * z (.inr (.inl j))) ^ 2 = _
    linear_combination (z (.inl j) ^ 2 + z (.inr (.inl j)) ^ 2) * h j
  simp only [l1_swap, l2_swap h, sw] at s3
  rw [← s3] at s2
  rw [mul_add]
  refine le_trans ?_ (add_le_add s1 s2)
  rw [← lintegral_add_left (mm f mf 0)]
  refine lintegral_mono fun z => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = f (l1 z) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = g (l2 r q z) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (∑ j, (l2 r q z j ^ 2 - l1 z j ^ 2)) / 16 := ⟨_, rfl⟩
  have hu' : (∑ j, (l1 z j ^ 2 - l2 r q z j ^ 2)) / 16 = -u := by
    rw [hu, ← neg_div, ← sum_neg_distrib]; congr 1; exact sum_congr rfl fun j _ => by ring
  rw [← ha, ← hb, ← hu, hu']
  have nz := mul_le_mul_of_nonneg_left (nsq_le_sum z) c0.le
  have split : ∀ x : ℝ≥0∞, ∀ u : ℝ, x ^ 2 * ENNReal.ofReal (Real.exp (c * (∑ i, z i ^ 2) + u))
      = (x * ENNReal.ofReal (Real.exp ((c * (∑ i, z i ^ 2) + u) / 2))) ^ 2 := fun x u => by
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 3; push_cast; ring
  rw [split, split]
  have amgm : ∀ x y : ℝ≥0∞, x * y ≤ x ^ 2 + y ^ 2 := fun x y => by
    rcases le_total x y with h | h
    · calc x * y ≤ y * y := mul_le_mul_left h y
        _ = y ^ 2 := (sq y).symm
        _ ≤ _ := le_add_self
    · calc x * y ≤ x * x := mul_le_mul_right h x
        _ = x ^ 2 := (sq x).symm
        _ ≤ _ := le_self_add
  refine le_trans (le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 nz)) _) (le_of_eq ?_)) (amgm _ _)
  have e : Real.exp (c * ∑ i, z i ^ 2) = Real.exp ((c * (∑ i, z i ^ 2) + u) / 2) * Real.exp ((c * (∑ i, z i ^ 2) + -u) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring

end P4
