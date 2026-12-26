import P4Uniform.GauW

/-!
# Spectrum of the reference Gaussian form on invariant functions
-/

open MeasureTheory ENNReal Finset

namespace P4
variable {m : ℕ} (n : NC m)

/-- The Gaussian form on functions of the endpoints. -/
noncomputable def G0 (f h : XX m → ℝ) : ℝ := ∫ s, f (fun j => s (.inl j)) * h (fun j => s (.inr (.inl j))) ∂nuN n

/-- The six singlets over the vacuum. -/
noncomputable def w3 (i : Fin 3 → Chord m) (p : PP3) (x : XX m) : ℝ := (√3)⁻¹ * ∑ c : Fin 3,
  if i p.1.1 = i p.1.2 then ((qq (rr (n.μ (i p.1.1))) * x (i p.1.1, c)) ^ 2 - 1) / √2 else (qq (rr (n.μ (i p.1.1))) * x (i p.1.1, c)) * (qq (rr (n.μ (i p.1.2))) * x (i p.1.2, c))

variable (i : Fin 3 → Chord m)

theorem w3_e0 (p : PP3) (x : XX m) : w3 n i p x * e0 n x = W3 n.μ i p x := by
  unfold w3 W3
  rw [mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [HJJ_two]
  simp only [Prod.mk.injEq, and_true, rJ]

theorem cont_w3 (p : PP3) : Continuous (w3 n i p) := by
  unfold w3
  refine continuous_const.mul (continuous_finsetSum _ fun c _ => ?_)
  split_ifs <;> fun_prop

theorem w3_neg (p : PP3) (x : XX m) : w3 n i p (-x) = w3 n i p x := by
  unfold w3
  congr 1
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> simp only [Pi.neg_apply] <;> ring

theorem w3_inv (p : PP3) : Inv (w3 n i p) := fun a x => by
  have h := W3_inv n.μ i p a x
  rw [← w3_e0, ← w3_e0, show e0 n (adv a x) = e0 n x from EJ0_inv n.μ a x] at h
  exact mul_right_cancel₀ (e0_pos n x).ne' h

theorem memLp_w3 (p : PP3) : MemLp (w3 n i p) 2 (muN n) := by
  rw [memLp_e0 n (cont_w3 n i p).measurable]
  simp only [w3_e0]; exact memLp_W3 n.μ i n.pos p

theorem int_mul_mu (f h : XX m → ℝ) : ∫ x, f x * h x ∂muN n = ∫ x, (f x * e0 n x) * (h x * e0 n x) := by
  rw [int_mu]; exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)

theorem w3_orth (hi : Function.Injective i) (p p' : PP3) : ∫ x, w3 n i p x * w3 n i p' x ∂muN n = if p = p' then 1 else 0 := by
  rw [int_mul_mu]; simp only [w3_e0]; exact W3_orth n.μ i n.pos hi p p'

theorem G0_one {f : XX m → ℝ} (mf : Measurable f) (f2 : MemLp f 2 (muN n)) : G0 n (fun _ => 1) f = ∫ x, f x ∂muN n := by
  unfold G0
  rw [int_pair n measurable_const mf]
  simp only [one_mul]
  have := BJ_EJ0 n.μ n.pos ((memLp_e0 n mf).1 f2)
  rw [this]
  change (Pr n)⁻¹ * (Pr n * _) = _
  rw [inv_mul_cancel_left₀ (Pr_pos n).ne', int_mu]
  exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)

theorem G0_symm {f h : XX m → ℝ} (mf : Measurable f) (mh : Measurable h) : G0 n f h = G0 n h f := by
  unfold G0; rw [int_pair n mf mh, int_pair n mh mf, BJ_symm]

theorem G0_w3 {μ0 : ℝ} (h0 : ∀ k, n.μ (i k) = μ0) (p : PP3) {f : XX m → ℝ} (mf : Measurable f) (f2 : MemLp f 2 (muN n)) :
    G0 n (w3 n i p) f = rr μ0 ^ 2 * ∫ x, w3 n i p x * f x ∂muN n := by
  unfold G0
  rw [int_pair n (cont_w3 n i p).measurable mf, int_mul_mu]
  simp only [w3_e0]
  rw [BJ_W3 n.μ i n.pos h0 p ((memLp_e0 n mf).1 f2)]
  change (Pr n)⁻¹ * (Pr n * _ * _) = _
  rw [mul_assoc, inv_mul_cancel_left₀ (Pr_pos n).ne']

theorem w3_mean {μ0 : ℝ} (hμ : 0 < μ0) (h0 : ∀ k, n.μ (i k) = μ0) (p : PP3) : ∫ x, w3 n i p x ∂muN n = 0 := by
  haveI := prob_muN n
  have mw := (cont_w3 n i p).measurable
  have a := G0_one n mw (memLp_w3 n i p)
  have b := G0_w3 n i h0 p (f := fun _ => 1) measurable_const (memLp_const 1)
  rw [G0_symm n mw measurable_const, a] at b
  simp only [mul_one] at b
  have r0 := rr_pos μ0; have r1 := rr_lt_one hμ
  have : rr μ0 ^ 2 < 1 := pow_lt_one₀ r0.le r1 two_ne_zero
  have c : (1 - rr μ0 ^ 2) * ∫ x, w3 n i p x ∂muN n = 0 := by linarith
  exact (mul_eq_zero.1 c).resolve_left (by linarith)

/-- **Vacuum, six singlets, and the rest.** -/
theorem G0_third {μ0 μ1 ρ : ℝ} (hmin : ∀ c, μ0 ≤ n.μ c) (hi : Function.Injective i) (h1 : ∀ c, c ∉ Set.range i → μ1 ≤ n.μ c) (r3 : rr μ0 ^ 3 ≤ ρ)
    (r01 : rr μ0 * rr μ1 ≤ ρ) {f : XX m → ℝ} (mf : Measurable f) (f2 : MemLp f 2 (muN n)) (fi : Inv f) :
    G0 n f f ≤ ρ * (∫ x, f x ^ 2 ∂muN n) + (1 - ρ) * (∫ x, f x ∂muN n) ^ 2 + (rr μ0 ^ 2 - ρ) * ∑ p, (∫ x, w3 n i p x * f x ∂muN n) ^ 2 := by
  have k := third_inv n.μ i n.pos hmin hi h1 r3 r01 ((memLp_e0 n mf).1 f2) (fun a x => by
    rw [fi, show e0 n (adv a x) = e0 n x from EJ0_inv n.μ a x])
  have P := Pr_pos n
  unfold G0
  rw [int_pair n mf mf]
  have e1 : ∫ x, f x ^ 2 ∂muN n = ∫ x, (f x * e0 n x) ^ 2 := by rw [int_mu]; exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  have e2 : ∫ x, f x ∂muN n = ∫ x, EJ (rJ n.μ) 0 x * (f x * e0 n x) := by rw [int_mu]; exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  simp only [int_mul_mu, w3_e0]
  rw [e1, e2, inv_mul_le_iff₀ P]
  exact k

/-! ### Moments -/

theorem gauss_bump (j : Chord m × Fin 3) : Integrable (fun x : XX m => Real.exp ((qq (rJ n.μ j) * x j) ^ 2 / 4)) (muN n) ∧
    ∫ x, Real.exp ((qq (rJ n.μ j) * x j) ^ 2 / 4) ∂muN n = √2 := by
  classical
  have q0 : ∀ k, 0 < qq (rJ n.μ k) := fun k => qq_pos (rJ_pos n.μ k) (rJ_lt n.μ n.pos k)
  have h2 : (0 : ℝ) < √(2 * Real.pi) := by positivity
  have sq0 : ∀ (k : Chord m × Fin 3) t, E1 (rJ n.μ k) 0 t ^ 2 = qq (rJ n.μ k) / √(2 * Real.pi) * Real.exp (-(qq (rJ n.μ k) ^ 2 / 2) * t ^ 2) := fun k t => by
    unfold E1
    rw [mul_pow, Real.sq_sqrt (div_nonneg (q0 k).le h2.le), ← Real.exp_nat_mul]; congr 2; push_cast; ring
  obtain ⟨F, hF⟩ : ∃ F : Chord m × Fin 3 → ℝ → ℝ, F = fun k t => E1 (rJ n.μ k) 0 t ^ 2 * if k = j then Real.exp ((qq (rJ n.μ j) * t) ^ 2 / 4) else 1 := ⟨_, rfl⟩
  have Fe : ∀ x : XX m, e0 n x ^ 2 * Real.exp ((qq (rJ n.μ j) * x j) ^ 2 / 4) = ∏ k, F k (x k) := fun x => by
    rw [hF]; unfold e0 EJ PJ
    rw [prod_mul_distrib, prod_pow, prod_ite_eq' univ j fun k => Real.exp ((qq (rJ n.μ j) * x k) ^ 2 / 4), if_pos (mem_univ j)]; rfl
  have Fj : ∀ t, F j t = qq (rJ n.μ j) / √(2 * Real.pi) * Real.exp (-(qq (rJ n.μ j) ^ 2 / 4) * t ^ 2) := fun t => by
    rw [hF]; dsimp only; rw [if_pos rfl, sq0, mul_assoc, ← Real.exp_add]; congr 2; ring
  have Fk : ∀ k, k ≠ j → ∀ t, F k t = qq (rJ n.μ k) / √(2 * Real.pi) * Real.exp (-(qq (rJ n.μ k) ^ 2 / 2) * t ^ 2) := fun k hk t => by
    rw [hF]; dsimp only; rw [if_neg hk, sq0, mul_one]
  have I : ∀ k, Integrable (F k) := fun k => by
    have := q0 k
    by_cases hk : k = j
    · subst hk; rw [show F k = _ from funext Fj]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    · rw [show F k = _ from funext (Fk k hk)]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have val : ∀ (q b : ℝ), 0 < q → 0 < b → q / √(2 * Real.pi) * √(Real.pi / (q ^ 2 / b)) = √(b / 2) := fun q b hq hb => by
    have e : √(b / 2 * (2 * Real.pi) / q ^ 2) = √(b / 2) * √(2 * Real.pi) / q := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (x := b / 2) (by positivity), Real.sqrt_sq hq.le]
    rw [show Real.pi / (q ^ 2 / b) = (b / 2) * (2 * Real.pi) / q ^ 2 by field_simp, e]
    generalize √(2 * Real.pi) = z at h2
    generalize √(b / 2) = w
    field_simp
  have V : ∀ k, ∫ t, F k t = if k = j then √2 else 1 := fun k => by
    split_ifs with hk
    · subst hk; simp only [Fj]; rw [integral_const_mul, integral_gaussian, val _ _ (q0 k) (by norm_num)]; norm_num
    · simp only [Fk k hk]; rw [integral_const_mul, integral_gaussian, val _ _ (q0 k) (by norm_num)]; norm_num
  constructor
  · rw [muN_eq, integrable_withDensity_iff_integrable_smul' ((cont_e0 n).measurable.pow_const 2).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (Integrable.fintype_prod I).congr (.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, Fe]
  · rw [int_mu]; simp only [Fe]
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [V]
    rw [prod_ite_eq' univ j fun _ => √2, if_pos (mem_univ j)]

theorem pow_bump (t : ℝ) : t ^ 8 ≤ 6144 * Real.exp (t ^ 2 / 4) := by
  have := Real.pow_div_factorial_le_exp (t ^ 2 / 4) (by positivity) 4
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f, div_le_iff₀ (by norm_num)] at this
  nlinarith

/-- Fourth moments of the singlets. -/
theorem w3_four (p : PP3) : Integrable (fun x => w3 n i p x ^ 4) (muN n) ∧ ∫ x, w3 n i p x ^ 4 ∂muN n ≤ 400000 := by
  haveI := prob_muN n
  obtain ⟨bu, hbu⟩ : ∃ bu : Chord m → Fin 3 → XX m → ℝ, bu = fun k c x => Real.exp ((qq (rJ n.μ (k, c)) * x (k, c)) ^ 2 / 4) := ⟨_, rfl⟩
  have Ib : ∀ k c, Integrable (bu k c) (muN n) := fun k c => by rw [hbu]; exact (gauss_bump n (k, c)).1
  have Vb : ∀ k c, ∫ x, bu k c x ∂muN n = √2 := fun k c => by rw [hbu]; exact (gauss_bump n (k, c)).2
  have pt : ∀ x, w3 n i p x ^ 4 ≤ 3 * ∑ c : Fin 3, (2 + 12288 * (bu (i p.1.1) c x + bu (i p.1.2) c x)) := fun x => by
    have t3 : (√3)⁻¹ ^ 4 = (1 / 9 : ℝ) := by
      rw [inv_pow, show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    have t2 : √2 ^ 4 = (4 : ℝ) := by rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    unfold w3
    rw [mul_pow, t3]
    have s4 : ∀ f : Fin 3 → ℝ, (∑ c, f c) ^ 4 ≤ 27 * ∑ c, f c ^ 4 := fun f => by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have h1 : (f 0 + f 1 + f 2) ^ 2 ≤ 3 * (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) := by nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 0 - f 2), sq_nonneg (f 1 - f 2)]
      have h2 : (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) ^ 2 ≤ 3 * (f 0 ^ 4 + f 1 ^ 4 + f 2 ^ 4) := by
        nlinarith [sq_nonneg (f 0 ^ 2 - f 1 ^ 2), sq_nonneg (f 0 ^ 2 - f 2 ^ 2), sq_nonneg (f 1 ^ 2 - f 2 ^ 2)]
      have h3 := pow_le_pow_left₀ (sq_nonneg (f 0 + f 1 + f 2)) h1 2
      nlinarith
    refine (mul_le_mul_of_nonneg_left (s4 _) (by norm_num)).trans ?_
    rw [← mul_assoc, show (1 / 9 : ℝ) * 27 = 3 by norm_num]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (by norm_num)
    have a1 := pow_bump (qq (rJ n.μ (i p.1.1, c)) * x (i p.1.1, c))
    have a2 := pow_bump (qq (rJ n.μ (i p.1.2, c)) * x (i p.1.2, c))
    rw [hbu]; dsimp only
    change _ ≤ 2 + 12288 * (Real.exp ((qq (rr (n.μ (i p.1.1))) * x (i p.1.1, c)) ^ 2 / 4) + Real.exp ((qq (rr (n.μ (i p.1.2))) * x (i p.1.2, c)) ^ 2 / 4))
    change (qq (rr (n.μ (i p.1.1))) * x (i p.1.1, c)) ^ 8 ≤ _ at a1
    change (qq (rr (n.μ (i p.1.2))) * x (i p.1.2, c)) ^ 8 ≤ _ at a2
    change _ ≤ 6144 * Real.exp ((qq (rr (n.μ (i p.1.1))) * x (i p.1.1, c)) ^ 2 / 4) at a1
    change _ ≤ 6144 * Real.exp ((qq (rr (n.μ (i p.1.2))) * x (i p.1.2, c)) ^ 2 / 4) at a2
    generalize qq (rr (n.μ (i p.1.1))) * x (i p.1.1, c) = u at *
    generalize qq (rr (n.μ (i p.1.2))) * x (i p.1.2, c) = v at *
    have e1 := Real.exp_pos (u ^ 2 / 4); have e2 := Real.exp_pos (v ^ 2 / 4)
    split_ifs
    · rw [div_pow, t2]
      have : (u ^ 2 - 1) ^ 4 ≤ 8 * (u ^ 8 + 1) := by
        have h1 : (u ^ 2 - 1) ^ 2 ≤ 2 * (u ^ 4 + 1) := by nlinarith [sq_nonneg (u ^ 2 + 1)]
        have h2 := pow_le_pow_left₀ (sq_nonneg (u ^ 2 - 1)) h1 2
        nlinarith [sq_nonneg (u ^ 4 - 1)]
      linarith
    · have : (u * v) ^ 4 ≤ u ^ 8 + v ^ 8 := by nlinarith [sq_nonneg (u ^ 4 - v ^ 4), sq_nonneg (u ^ 4), sq_nonneg (v ^ 4)]
      linarith
  have It : ∀ c : Fin 3, Integrable (fun x => (2 : ℝ) + 12288 * (bu (i p.1.1) c x + bu (i p.1.2) c x)) (muN n) := fun c =>
    (integrable_const _).add (((Ib _ _).add (Ib _ _)).const_mul _)
  have IT : Integrable (fun x => 3 * ∑ c : Fin 3, ((2 : ℝ) + 12288 * (bu (i p.1.1) c x + bu (i p.1.2) c x))) (muN n) :=
    (integrable_finsetSum _ fun c _ => It c).const_mul 3
  have I4 : Integrable (fun x => w3 n i p x ^ 4) (muN n) := IT.mono' ((cont_w3 n i p).pow 4).aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pt x)
  refine ⟨I4, (integral_mono I4 IT pt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun c _ => It c]
  have : ∀ c : Fin 3, ∫ x, ((2 : ℝ) + 12288 * (bu (i p.1.1) c x + bu (i p.1.2) c x)) ∂muN n = 2 + 12288 * (√2 + √2) := fun c => by
    have h1 : Integrable (fun x => 12288 * (bu (i p.1.1) c x + bu (i p.1.2) c x)) (muN n) := ((Ib _ _).add (Ib _ _)).const_mul _
    rw [integral_add (integrable_const _) h1, integral_const_mul, integral_add (Ib _ _) (Ib _ _), Vb, Vb]; simp
  simp only [this]
  have s2 : √2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  simp; linarith

end P4
