import P4Uniform.EntGauss

/-!
# One small Gaussian step

`EntData` collects what is used of a pair of endpoint maps: both push the standard Gaussian to the standard
Gaussian, mean-zero functions of the two endpoints have correlation at most `ρ < 1`, and a small exponential
square moment is bounded as a bilinear form. `step_form` is the second order bound for one step.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4

structure EntData (ι κ : Type*) [Fintype ι] [Fintype κ] where
  L1 : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)
  L2 : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)
  m1 : MeasurePreserving L1 (gm ι) (gm κ)
  m2 : MeasurePreserving L2 (gm ι) (gm κ)
  ρ : ℝ
  ρ1 : ρ < 1
  gap : ∀ h k : (κ → ℝ) → ℝ, MemLp h 2 (gm κ) → MemLp k 2 (gm κ) → ∫ x, h x ∂gm κ = 0 → ∫ x, k x ∂gm κ = 0 →
    ∫ z, h (L1 z) * k (L2 z) ∂gm ι ≤ ρ * ((∫ x, h x ^ 2 ∂gm κ) + ∫ x, k x ^ 2 ∂gm κ) / 2
  pos : ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, v i * v i - (∑ j, L1 v j * L1 v j) / 2 - (∑ j, L2 v j * L2 v j) / 2
  c : ℝ
  c0 : 0 < c
  c2 : c < 1 / 4
  C : ℝ
  C0 : 0 ≤ C
  mom : ∀ h k : (κ → ℝ) → ℝ≥0∞, Measurable h → Measurable k →
    ∫⁻ z, h (L1 z) * k (L2 z) * ENNReal.ofReal (Real.exp (c * ‖z‖ ^ 2)) ∂gm ι
      ≤ ENNReal.ofReal C * ((∫⁻ x, h x ^ 2 ∂gm κ) + ∫⁻ x, k x ^ 2 ∂gm κ)

theorem exp_le_two (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_or_gt |x| 1 with h | h
  · have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2
    nlinarith [sq_nonneg x]
  · have h2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at *; nlinarith [Real.exp_pos x]
    · have : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h0
      rw [abs_of_nonpos h0] at h h1 ⊢
      nlinarith

theorem poly_le_exp {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 4 ≤ A * Real.exp (c * t) := by
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 (4 / c) := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM]; exact le_max_left _ _
  have M2 : 1 ≤ M * (c / 4) := by
    have : 4 / c * (c / 4) = 1 := by field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right (by rw [hM]; exact le_max_right _ _) (by positivity)
  refine ⟨M ^ 4, one_le_pow₀ M1, fun t ht => ?_⟩
  have h : 1 + t ≤ M * Real.exp (c / 4 * t) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c / 4 * t)) (by linarith : 0 ≤ M)
    nlinarith [mul_le_mul_of_nonneg_right M2 ht]
  calc (1 + t) ^ 4 ≤ (M * Real.exp (c / 4 * t)) ^ 4 := pow_le_pow_left₀ (by positivity) h 4
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

namespace EntData
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : EntData ι κ)

/-- The weight. -/
noncomputable def w (z : ι → ℝ) : ℝ := Real.exp (D.c * ‖z‖ ^ 2)

theorem w_one (z : ι → ℝ) : 1 ≤ D.w z := Real.one_le_exp (by have := D.c0; positivity)

theorem measurable_w : Measurable D.w := by unfold w; fun_prop

/-- Bounded bilinear forms. -/
theorem form {a b : (κ → ℝ) → ℝ} (ma : Measurable a) (mb : Measurable b) (ha : MemLp a 2 (gm κ))
    (hb : MemLp b 2 (gm κ)) {g : (ι → ℝ) → ℝ} (mg : Measurable g) {A : ℝ} (hA : 0 ≤ A) (hg : ∀ z, |g z| ≤ A * D.w z) :
    Integrable (fun z => a (D.L1 z) * b (D.L2 z) * g z) (gm ι)
      ∧ |∫ z, a (D.L1 z) * b (D.L2 z) * g z ∂gm ι| ≤ A * D.C * ((∫ x, a x ^ 2 ∂gm κ) + ∫ x, b x ^ 2 ∂gm κ) := by
  have i1 := ha.integrable_sq
  have i2 := hb.integrable_sq
  have sq : ∀ {f : (κ → ℝ) → ℝ}, Integrable (fun x => f x ^ 2) (gm κ) →
      ∫⁻ x, (‖f x‖ₑ) ^ 2 ∂gm κ = ENNReal.ofReal (∫ x, f x ^ 2 ∂gm κ) := fun {f} hf => by
    rw [ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have key : ∫⁻ z, ‖a (D.L1 z) * b (D.L2 z) * g z‖ₑ ∂gm ι
      ≤ ENNReal.ofReal (A * D.C * ((∫ x, a x ^ 2 ∂gm κ) + ∫ x, b x ^ 2 ∂gm κ)) := by
    have h := D.mom (fun x => ‖a x‖ₑ) (fun x => ‖b x‖ₑ) ma.enorm mb.enorm
    rw [sq i1, sq i2, ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _), ← ENNReal.ofReal_mul D.C0] at h
    calc _ ≤ ∫⁻ z, ENNReal.ofReal A * (‖a (D.L1 z)‖ₑ * ‖b (D.L2 z)‖ₑ * ENNReal.ofReal (Real.exp (D.c * ‖z‖ ^ 2))) ∂gm ι := by
          refine lintegral_mono fun z => ?_
          rw [enorm_mul, enorm_mul, mul_left_comm, ← ENNReal.ofReal_mul hA]
          refine mul_le_mul_right ?_ _
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hg z)
      _ = ENNReal.ofReal A * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by rw [mul_assoc A, ENNReal.ofReal_mul hA]; exact mul_le_mul_right h _
  have m : Measurable fun z => a (D.L1 z) * b (D.L2 z) * g z :=
    ((ma.comp D.m1.measurable).mul (mb.comp D.m2.measurable)).mul mg
  have I : Integrable (fun z => a (D.L1 z) * b (D.L2 z) * g z) (gm ι) :=
    ⟨m.aestronglyMeasurable, key.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨I, ?_⟩
  have nn : 0 ≤ A * D.C * ((∫ x, a x ^ 2 ∂gm κ) + ∫ x, b x ^ 2 ∂gm κ) :=
    mul_nonneg (mul_nonneg hA D.C0) (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))
  refine (norm_integral_le_integral_norm (μ := gm ι) fun z => a (D.L1 z) * b (D.L2 z) * g z).trans ?_
  rw [integral_norm_eq_lintegral_enorm m.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal nn key

theorem int_w (g : (ι → ℝ) → ℝ) (mg : Measurable g) {A : ℝ} (hg : ∀ z, |g z| ≤ A * D.w z) : Integrable g (gm ι) := by
  refine ((exp_nsq_int D.c0.le (by linarith [D.c2])).const_mul A).mono' mg.aestronglyMeasurable (.of_forall hg)

theorem int_w2 (g : (ι → ℝ) → ℝ) (mg : Measurable g) {A : ℝ} (hg : ∀ z, |g z| ≤ A * D.w z) :
    Integrable (fun z => g z ^ 2) (gm ι) ∧ ∫ z, g z ^ 2 ∂gm ι ≤ A ^ 2 * ∫ z, D.w z ^ 2 ∂gm ι := by
  have i : Integrable (fun z => D.w z ^ 2) (gm ι) := by
    refine (exp_nsq_int (c := 2 * D.c) (by linarith [D.c0]) (by linarith [D.c2])).congr (.of_forall fun z => ?_)
    unfold w; dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h : ∀ z, g z ^ 2 ≤ A ^ 2 * D.w z ^ 2 := fun z => by
    rw [← mul_pow, ← sq_abs (g z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
  have j : Integrable (fun z => g z ^ 2) (gm ι) :=
    (i.const_mul (A ^ 2)).mono' (mg.pow_const 2).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h z)
  refine ⟨j, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono j (i.const_mul _) h

theorem int_lin {X : Type*} [MeasurableSpace X] {μ : Measure X} {p a b c : X → ℝ} (ip : Integrable p μ)
    (ia : Integrable a μ) (ib : Integrable b μ) (ic : Integrable c μ) (k β α : ℝ) :
    Integrable (fun z => k * p z + (β * a z + (α * b z + c z))) μ ∧
      ∫ z, (k * p z + (β * a z + (α * b z + c z))) ∂μ
        = k * (∫ z, p z ∂μ) + (β * (∫ z, a z ∂μ) + (α * (∫ z, b z ∂μ) + ∫ z, c z ∂μ)) := by
  have i1 : Integrable (fun z => α * b z + c z) μ := (ib.const_mul α).add ic
  have i2 : Integrable (fun z => β * a z + (α * b z + c z)) μ := (ia.const_mul β).add i1
  refine ⟨(ip.const_mul k).add i2, ?_⟩
  rw [integral_add (ip.const_mul k) i2, integral_add (ia.const_mul β) i1, integral_add (ib.const_mul α) ic,
    integral_const_mul, integral_const_mul, integral_const_mul]

theorem var_mean {f g : (κ → ℝ) → ℝ} {a : ℝ} (lf : MemLp f 2 (gm κ)) (ha : a = ∫ x, f x ∂gm κ)
    (hg : g = fun x => f x - a) : ∫ x, g x ^ 2 ∂gm κ = (∫ x, f x ^ 2 ∂gm κ) - a ^ 2 := by
  have i1 := lf.integrable one_le_two
  have e : ∀ x, g x ^ 2 = 1 * f x ^ 2 + (-(2 * a) * f x + (0 * f x + a ^ 2)) := fun x => by rw [hg]; ring
  simp only [e]
  rw [(int_lin lf.integrable_sq i1 i1 (integrable_const _) _ _ _).2, ← ha]
  simp; ring

theorem side_pt {δ x y a t : ℝ} (hδ : 0 < δ) (ha : a ^ 2 ≤ 1) :
    t * (a * (x * y)) ≤ δ / 8 * x ^ 2 + 2 / δ * t ^ 2 * y ^ 2 := by
  have e : δ / 8 * x ^ 2 + 2 / δ * t ^ 2 * y ^ 2 - t * (a * (x * y))
      = 2 / δ * (δ / 4 * x - t * a * y) ^ 2 + 2 / δ * t ^ 2 * y ^ 2 * (1 - a ^ 2) := by
    field_simp; ring
  have h : 0 ≤ 1 - a ^ 2 := by linarith
  have : 0 ≤ 2 / δ * (δ / 4 * x - t * a * y) ^ 2 + 2 / δ * t ^ 2 * y ^ 2 * (1 - a ^ 2) := by positivity
  linarith

theorem mul_pt (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]

set_option maxHeartbeats 1000000 in
/-- Second order bound for the real bilinear form. -/
theorem quad (K : ℝ) (hK : 0 ≤ K) : ∃ A s0 : ℝ, 0 ≤ A ∧ 0 < s0 ∧ s0 ≤ 1 ∧ ∀ s : ℝ, 0 < s → s ≤ s0 →
    ∀ q : (ι → ℝ) → ℝ, Measurable q → (∀ z, |q z| ≤ K * D.w z) →
    ∀ h k : (κ → ℝ) → ℝ, Measurable h → Measurable k → MemLp h 2 (gm κ) → MemLp k 2 (gm κ) →
      ∫ x, h x ^ 2 ∂gm κ ≤ 1 → ∫ x, k x ^ 2 ∂gm κ ≤ 1 →
      ∫ z, h (D.L1 z) * k (D.L2 z) * (1 + s ^ 2 * q z) ∂gm ι ≤ 1 + s ^ 2 * (∫ z, q z ∂gm ι) + A * s ^ 4 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - D.ρ := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; linarith [D.ρ1]
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ z, D.w z ^ 2 ∂gm ι := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; exact integral_nonneg fun _ => sq_nonneg _
  obtain ⟨T, hT⟩ : ∃ T, T = K * ∫ z, D.w z ∂gm ι := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; exact mul_nonneg hK (integral_nonneg fun _ => (Real.exp_pos _).le)
  have K2 : 0 ≤ K + T := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * T + 16 * (K + T) * D.C / δ + 1 := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := by rw [hY]; have := D.C0; have : 0 ≤ 16 * (K + T) * D.C / δ := by positivity
                        linarith
  refine ⟨4 * ((K + T) ^ 2 * W) / δ, 1 / Y, by positivity, by positivity, by rw [div_le_one (by linarith)]; exact Y1,
    fun s sp hs q mq hq h k mh mk lh lk nh nk => ?_⟩
  have s1 : s ≤ 1 := hs.trans (by rw [div_le_one (by linarith)]; exact Y1)
  have sY : s ^ 2 * Y ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hs; nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∫ z, q z ∂gm ι := ⟨_, rfl⟩
  have iq := D.int_w q mq hq
  have hτT : |τ| ≤ T := by
    rw [hτ, hT, ← integral_const_mul]
    exact (norm_integral_le_integral_norm (μ := gm ι) q).trans (integral_mono iq.norm
      ((exp_nsq_int D.c0.le (by linarith [D.c2])).const_mul K) hq)
  have w1 := D.w_one
  obtain ⟨p, hp⟩ : ∃ p : (ι → ℝ) → ℝ, p = fun z => q z - τ := ⟨_, rfl⟩
  have mp : Measurable p := by rw [hp]; exact mq.sub_const _
  have pb : ∀ z, |p z| ≤ (K + T) * D.w z := fun z => by
    rw [hp]; refine (abs_sub _ _).trans ?_
    nlinarith [hq z, w1 z]
  have p0 : ∫ z, p z ∂gm ι = 0 := by
    rw [hp]; dsimp only; rw [integral_sub iq (integrable_const _), ← hτ]; simp
  obtain ⟨ip2, p2⟩ := D.int_w2 p mp pb
  rw [← hW] at p2
  -- means
  obtain ⟨α, hα⟩ : ∃ α, α = ∫ x, h x ∂gm κ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ∫ x, k x ∂gm κ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : (κ → ℝ) → ℝ, u = fun x => h x - α := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (κ → ℝ) → ℝ, v = fun x => k x - β := ⟨_, rfl⟩
  have ih : Integrable h (gm κ) := lh.integrable one_le_two
  have ik : Integrable k (gm κ) := lk.integrable one_le_two
  have mu : Measurable u := by rw [hu]; exact mh.sub_const _
  have mv : Measurable v := by rw [hv]; exact mk.sub_const _
  have lu : MemLp u 2 (gm κ) := by rw [hu]; exact lh.sub (memLp_const _)
  have lv : MemLp v 2 (gm κ) := by rw [hv]; exact lk.sub (memLp_const _)
  have u0 : ∫ x, u x ∂gm κ = 0 := by
    rw [hu]; dsimp only; rw [integral_sub ih (integrable_const _), ← hα]; simp
  have v0 : ∫ x, v x ∂gm κ = 0 := by
    rw [hv]; dsimp only; rw [integral_sub ik (integrable_const _), ← hβ]; simp
  have nu := var_mean lh hα hu
  have nv := var_mean lk hβ hv
  obtain ⟨U, hU⟩ : ∃ U, U = ∫ x, u x ^ 2 ∂gm κ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ x, v x ^ 2 ∂gm κ := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; exact integral_nonneg fun _ => sq_nonneg _
  have V0 : 0 ≤ V := by rw [hV]; exact integral_nonneg fun _ => sq_nonneg _
  rw [← hU] at nu
  rw [← hV] at nv
  have a1 : α ^ 2 + U ≤ 1 := by linarith
  have b1 : β ^ 2 + V ≤ 1 := by linarith
  have αa : |α| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have βa : |β| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  -- pulled back pieces
  have mu' := mu.comp D.m1.measurable
  have mv' := mv.comp D.m2.measurable
  have cu : ∀ f : (κ → ℝ) → ℝ, Measurable f → ∫ z, f (D.L1 z) ∂gm ι = ∫ x, f x ∂gm κ := fun f mf => by
    rw [← D.m1.map_eq, integral_map D.m1.measurable.aemeasurable mf.aestronglyMeasurable]
  have cv : ∀ f : (κ → ℝ) → ℝ, Measurable f → ∫ z, f (D.L2 z) ∂gm ι = ∫ x, f x ∂gm κ := fun f mf => by
    rw [← D.m2.map_eq, integral_map D.m2.measurable.aemeasurable mf.aestronglyMeasurable]
  have Iu : Integrable (fun z => u (D.L1 z)) (gm ι) := D.m1.integrable_comp_of_integrable (lu.integrable one_le_two)
  have Iv : Integrable (fun z => v (D.L2 z)) (gm ι) := D.m2.integrable_comp_of_integrable (lv.integrable one_le_two)
  have Iu2 : Integrable (fun z => u (D.L1 z) ^ 2) (gm ι) := D.m1.integrable_comp_of_integrable lu.integrable_sq
  have Iv2 : Integrable (fun z => v (D.L2 z) ^ 2) (gm ι) := D.m2.integrable_comp_of_integrable lv.integrable_sq
  obtain ⟨Iuv, -⟩ := D.form mu mv lu lv (g := fun _ => 1) measurable_const zero_le_one fun z => by
    rw [abs_one, one_mul]; exact w1 z
  obtain ⟨Iuvp, Buvp⟩ := D.form mu mv lu lv mp K2 pb
  have G := D.gap u v lu lv u0 v0
  rw [← hU, ← hV] at G Buvp
  simp only [mul_one] at Iuv
  -- one-sided terms
  have side : ∀ f : (ι → ℝ) → ℝ, Measurable f → Integrable (fun z => f z ^ 2) (gm ι) →
      ∀ a : ℝ, |a| ≤ 1 → Integrable (fun z => f z * p z) (gm ι) ∧
        s ^ 2 * (a * ∫ z, f z * p z ∂gm ι) ≤ δ / 8 * (∫ z, f z ^ 2 ∂gm ι) + 2 * ((K + T) ^ 2 * W) / δ * s ^ 4 := by
    intro f mf if2 a ha
    have i : Integrable (fun z => f z * p z) (gm ι) := by
      refine ((if2.add ip2).div_const 2).mono' (mf.mul mp).aestronglyMeasurable (.of_forall fun z => ?_)
      exact mul_pt _ _
    refine ⟨i, ?_⟩
    have a2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    calc s ^ 2 * (a * ∫ z, f z * p z ∂gm ι) = ∫ z, s ^ 2 * (a * (f z * p z)) ∂gm ι := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ ∫ z, (δ / 8 * f z ^ 2 + 2 / δ * s ^ 4 * p z ^ 2) ∂gm ι := by
          refine integral_mono ((i.const_mul _).const_mul _) ((if2.const_mul _).add (ip2.const_mul _)) fun z => ?_
          dsimp only
          have := side_pt (x := f z) (y := p z) (t := s ^ 2) δ0 a2
          rwa [← pow_mul] at this
      _ = δ / 8 * (∫ z, f z ^ 2 ∂gm ι) + 2 / δ * s ^ 4 * ∫ z, p z ^ 2 ∂gm ι := by
          rw [integral_add (if2.const_mul _) (ip2.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 2 / δ * s ^ 4 by positivity)
          have e : 2 / δ * s ^ 4 * ((K + T) ^ 2 * W) = 2 * ((K + T) ^ 2 * W) / δ * s ^ 4 := by ring
          linarith
  obtain ⟨Iup, Bup⟩ := side _ mu' Iu2 β βa
  obtain ⟨Ivp, Bvp⟩ := side _ mv' Iv2 α αa
  simp only [Function.comp] at Iup Bup Ivp Bvp
  rw [cu (fun x => u x ^ 2) (mu.pow_const 2), ← hU] at Bup
  rw [cv (fun x => v x ^ 2) (mv.pow_const 2), ← hV] at Bvp
  have Ip : Integrable p (gm ι) := D.int_w p mp pb
  have ex : ∀ z, h (D.L1 z) * k (D.L2 z) * (1 + s ^ 2 * q z)
      = (1 + s ^ 2 * τ) * (α * β * 1 + (β * u (D.L1 z) + (α * v (D.L2 z) + u (D.L1 z) * v (D.L2 z))))
        + s ^ 2 * (α * β * p z + (β * (u (D.L1 z) * p z) + (α * (v (D.L2 z) * p z)
          + u (D.L1 z) * v (D.L2 z) * p z))) := fun z => by
    rw [hu, hv, hp]; ring
  obtain ⟨J1, j1⟩ := int_lin (integrable_const (1 : ℝ)) Iu Iv Iuv (α * β) β α
  obtain ⟨J2, j2⟩ := int_lin Ip Iup Ivp Iuvp (α * β) β α
  simp only [ex]
  rw [integral_add (J1.const_mul _) (J2.const_mul _), integral_const_mul, integral_const_mul, j1, j2,
    cu u mu, cv v mv, u0, v0, p0, ← hτ]
  simp only [integral_const, probReal_univ, mul_zero, zero_add, smul_eq_mul, mul_one]
  have t1 : s ^ 2 * |τ| ≤ 1 / 2 := by
    have : s ^ 2 * (2 * T) ≤ s ^ 2 * Y := mul_le_mul_of_nonneg_left (by
      rw [hY]; have := D.C0; have : 0 ≤ 16 * (K + T) * D.C / δ := by positivity
      linarith) (by positivity)
    have := mul_le_mul_of_nonneg_left hτT (sq_nonneg s)
    linarith
  have t2 : 1 / 2 ≤ 1 + s ^ 2 * τ := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le τ) (sq_nonneg s); linarith
  have X1 : α * β + ∫ z, u (D.L1 z) * v (D.L2 z) ∂gm ι ≤ 1 - δ / 2 * (U + V) := by
    rw [hδ]; nlinarith [sq_nonneg (α - β)]
  have X2 := mul_le_mul_of_nonneg_left X1 (by linarith : 0 ≤ 1 + s ^ 2 * τ)
  have X3 : δ / 4 * (U + V) ≤ (1 + s ^ 2 * τ) * (δ / 2 * (U + V)) := by
    have := mul_le_mul_of_nonneg_right t2 (show 0 ≤ δ / 2 * (U + V) by positivity); linarith
  have X4 : s ^ 2 * ∫ z, u (D.L1 z) * v (D.L2 z) * p z ∂gm ι ≤ δ / 16 * (U + V) := by
    have g1 : s ^ 2 * (16 * (K + T) * D.C / δ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by
      rw [hY]; linarith) (by positivity)) sY
    have g2 : s ^ 2 * ((K + T) * D.C) ≤ δ / 16 := by
      have e : s ^ 2 * (16 * (K + T) * D.C / δ) = s ^ 2 * ((K + T) * D.C) * 16 / δ := by ring
      rw [e, div_le_one δ0] at g1; linarith
    calc _ ≤ s ^ 2 * ((K + T) * D.C * (U + V)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans Buvp) (by positivity)
      _ = s ^ 2 * ((K + T) * D.C) * (U + V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right g2 (by positivity)
  have e4 : 4 * ((K + T) ^ 2 * W) / δ * s ^ 4 = 2 * (2 * ((K + T) ^ 2 * W) / δ * s ^ 4) := by ring
  rw [e4]
  have : 0 ≤ δ * (U + V) := by positivity
  linarith

end EntData
end P4
