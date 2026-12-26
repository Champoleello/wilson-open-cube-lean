import P4Uniform.EntModel
import P4Uniform.Spectral
import P4Uniform.Laplace

/-!
# Correlation gap of the two endpoints

Coherent states `exp(u·x - |u|²/2)` diagonalize the pairing of the two endpoints.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace P4
variable {ι κ J T : Type*} [Fintype ι] [Fintype κ] [Fintype J] [Fintype T]

theorem int_exp_lin (u : κ → ℝ) : ∫ x, Real.exp (∑ i, u i * x i) ∂gm κ = Real.exp ((∑ i, u i ^ 2) / 2) := by
  have := int_shift u (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, one_mul, Real.exp_sub] at this
  rw [integral_div] at this
  rw [eq_div_iff (Real.exp_pos _).ne', one_mul] at this
  exact this.symm

/-- Coherent state. -/
noncomputable def coh (u x : κ → ℝ) : ℝ := Real.exp (∑ i, u i * x i - (∑ i, u i ^ 2) / 2)

theorem measurable_coh (u : κ → ℝ) : Measurable (coh u) := by unfold coh; fun_prop

theorem memLp_coh (u : κ → ℝ) : MemLp (coh u) 2 (gm κ) := by
  rw [memLp_two_iff_integrable_sq (measurable_coh u).aestronglyMeasurable]
  have e : ∀ x, coh u x ^ 2 = Real.exp (∑ i, (2 * u i) * x i) * Real.exp (-∑ i, u i ^ 2) := fun x => by
    unfold coh
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
    simp only [mul_assoc, ← mul_sum]; push_cast; ring
  simp only [e]
  refine Integrable.mul_const ?_ _
  by_contra h
  have := int_exp_lin fun i => 2 * u i
  rw [integral_undef h] at this
  exact (Real.exp_pos _).ne this

theorem inner_gm {f g : (κ → ℝ) → ℝ} (hf : MemLp f 2 (gm κ)) (hg : MemLp g 2 (gm κ)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂gm κ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]; simp [mul_comm]

theorem inner_coh (u v : κ → ℝ) : ∫ x, coh u x * coh v x ∂gm κ = Real.exp (∑ i, u i * v i) := by
  have e : ∀ x, coh u x * coh v x = Real.exp (∑ i, (u i + v i) * x i) * Real.exp (-((∑ i, u i ^ 2) / 2 + (∑ i, v i ^ 2) / 2)) := fun x => by
    unfold coh; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    simp only [add_mul, sum_add_distrib]; ring
  simp only [e]
  rw [integral_mul_const, int_exp_lin, ← Real.exp_add]; congr 1
  rw [sum_div, sum_div, sum_div, ← sum_add_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem dense_coh : Dense (Submodule.span ℝ (Set.range fun u : κ → ℝ => (memLp_coh u).toLp (coh u)) : Set (Lp ℝ 2 (gm κ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have mf := Lp.memLp f
  have ho : ∀ u, ∫ x, coh u x * f x ∂gm κ = 0 := fun u => by
    have := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨u, rfl⟩)
    dsimp only at this
    rwa [← Lp.toLp_coeFn f mf, inner_gm] at this
  have ex : ∀ (t x : κ → ℝ), Real.exp (∑ i, t i * x i) * f x = Real.exp ((∑ i, t i ^ 2) / 2) * (coh t x * f x) := fun t x => by
    unfold coh; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have it : ∀ t : κ → ℝ, Integrable (fun x => Real.exp (∑ i, t i * x i) * f x) (gm κ) := fun t => by
    simp only [ex]; exact ((memLp_coh t).integrable_mul mf).const_mul _
  have i0 : ∀ t : κ → ℝ, ∫ x, Real.exp (∑ i, t i * x i) * f x ∂gm κ = 0 := fun t => by
    simp only [ex]; rw [integral_const_mul, ho, mul_zero]
  suffices z : (f : (κ → ℝ) → ℝ) =ᵐ[gm κ] 0 from (Lp.eq_zero_iff_ae_eq_zero).2 z
  generalize (f : (κ → ℝ) → ℝ) = φ at it i0 ⊢
  have md : Measurable fun x : κ → ℝ => ENNReal.ofReal (gd x) := measurable_gd.ennreal_ofReal
  have lt : ∀ᵐ x : κ → ℝ ∂volume, ENNReal.ofReal (gd x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have conv : ∀ t x : κ → ℝ, (ENNReal.ofReal (gd x)).toReal • (Real.exp (∑ i, t i * x i) * φ x)
      = Real.exp (∑ i, t i * x i) * (gd x * φ x) := fun t x => by
    rw [ENNReal.toReal_ofReal (gd_pos x).le, smul_eq_mul]; ring
  have z := laplace_zero (g := fun x => gd x * φ x)
    (fun t => by
      have := it t
      rw [gm_eq, integrable_withDensity_iff_integrable_smul₀' md.aemeasurable lt] at this
      simpa only [conv] using this)
    (fun t => by
      have := i0 t
      rw [gm_eq, integral_withDensity_eq_integral_toReal_smul md lt] at this
      simpa only [conv] using this)
  have ac : gm κ ≪ volume := by rw [gm_eq]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [ac.ae_le z] with x hx
  exact (mul_eq_zero.1 hx).resolve_left (gd_pos x).ne'

variable {r q : J → ℝ}

/-- The pairing of the endpoints on coherent states. -/
theorem pair_coh (h : ∀ j, r j ^ 2 + q j ^ 2 = 1) (u v : J → ℝ) :
    ∫ z : J ⊕ (J ⊕ T) → ℝ, coh u (l1 z) * coh v (l2 r q z) ∂gm _ = Real.exp (∑ j, r j * (u j * v j)) := by
  obtain ⟨w, hw⟩ : ∃ w : J ⊕ (J ⊕ T) → ℝ, w = Sum.elim (fun j => u j + r j * v j) (Sum.elim (fun j => q j * v j) fun _ => 0) := ⟨_, rfl⟩
  have e : ∀ z : J ⊕ (J ⊕ T) → ℝ, coh u (l1 z) * coh v (l2 r q z)
      = Real.exp (∑ i, w i * z i) * Real.exp (-((∑ i, u i ^ 2) / 2 + (∑ i, v i ^ 2) / 2)) := fun z => by
    unfold coh; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have : ∑ i, w i * z i = ∑ j, u j * l1 z j + ∑ j, v j * l2 r q z j := by
      rw [hw]; simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      change _ = u j * z (.inl j) + v j * (r j * z (.inl j) + q j * z (.inr (.inl j)))
      ring
    rw [this]; ring
  simp only [e]
  rw [integral_mul_const, int_exp_lin, ← Real.exp_add]; congr 1
  rw [hw]; simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero]
  rw [← sum_add_distrib, sum_div, sum_div, sum_div, ← sum_add_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination (v j ^ 2 / 2) * h j

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (B : H →L[ℝ] H →L[ℝ] ℝ) (e : (J → ℝ) → H)

theorem form_span (hB : ∀ u v, B (e u) (e v) = Real.exp (∑ j, r j * (u j * v j))) (s : Finset (J → ℝ)) (c : (J → ℝ) → ℝ) :
    B (∑ a ∈ s, c a • e a) (∑ a ∈ s, c a • e a) = ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, r j * (a j * b j)) := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hB, mul_sum]
  exact sum_comm.trans <| sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The form is nonnegative. -/
theorem form_nonneg (hd : Dense (Submodule.span ℝ (Set.range e) : Set H)) (hr0 : ∀ j, 0 ≤ r j)
    (hB : ∀ u v, B (e u) (e v) = Real.exp (∑ j, r j * (u j * v j))) (f : H) : 0 ≤ B f f := by
  refine dense_nonneg (Q := fun f => B f f) e hd (by fun_prop) (fun s c => ?_) f
  rw [form_span B e hB]
  have hs : HasSum (fun n : ℕ => ∑ a ∈ s, ∑ b ∈ s, c a * c b * (∑ j, r j * (a j * b j)) ^ n / n.factorial)
      (∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, r j * (a j * b j))) := by
    refine hasSum_sum fun a _ => hasSum_sum fun b _ => ?_
    refine ((exp_hasSum _).mul_left (c a * c b)).congr_fun fun n => ?_
    ring
  refine hs.nonneg fun n => ?_
  simp only [← sum_div]
  refine div_nonneg ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, mul_one]
    rw [← sum_mul_sum, ← sq]; positivity
  · have o := order_nonneg s c (fun a j => √(r j) * a j) (fun _ => 0) 1 n fun p => by
      rw [prod_const, card_univ, Fintype.card_fin, zero_pow hn.ne']; exact zero_le_one
    have e1 : ∀ a b : J → ℝ, ∑ j, √(r j) * a j * (√(r j) * b j) = ∑ j, r j * (a j * b j) := fun a b =>
      sum_congr rfl fun j _ => by linear_combination (a j * b j) * Real.mul_self_sqrt (hr0 j)
    simpa only [e1, zero_mul, sum_const_zero, zero_pow hn.ne', sub_zero, one_mul] using o

/-- The form contracts by `ρ` off the vacuum. -/
theorem form_gap (hd : Dense (Submodule.span ℝ (Set.range e) : Set H)) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ ρ)
    (he : ∀ u v, ⟪e u, e v⟫ = Real.exp (∑ j, u j * v j))
    (hB : ∀ u v, B (e u) (e v) = Real.exp (∑ j, r j * (u j * v j))) (f : H) (h0 : ⟪e 0, f⟫ = 0) :
    B f f ≤ ρ * ⟪f, f⟫ := by
  have key : 0 ≤ ρ * ⟪f, f⟫ + (1 - ρ) * ⟪e 0, f⟫ ^ 2 - B f f := by
    refine dense_nonneg (Q := fun f => ρ * ⟪f, f⟫ + (1 - ρ) * ⟪e 0, f⟫ ^ 2 - B f f) e hd (by fun_prop) (fun s c => ?_) f
    have q0 : ⟪e 0, ∑ a ∈ s, c a • e a⟫ ^ 2 = ∑ a ∈ s, ∑ b ∈ s, c a * c b := by
      simp only [inner_sum, real_inner_smul_right, he, Pi.zero_apply, zero_mul, sum_const_zero, Real.exp_zero, mul_one]
      rw [sq, sum_mul_sum]
    have q3 : ⟪∑ a ∈ s, c a • e a, ∑ a ∈ s, c a • e a⟫ = ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, a j * b j) := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, he]
      exact sum_comm.trans <| sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    have e1 : ρ * ⟪∑ a ∈ s, c a • e a, ∑ a ∈ s, c a • e a⟫ + (1 - ρ) * ⟪e 0, ∑ a ∈ s, c a • e a⟫ ^ 2
        - B (∑ a ∈ s, c a • e a) (∑ a ∈ s, c a • e a)
        = ∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * Real.exp (∑ j, a j * b j) + (1 - ρ) - Real.exp (∑ j, r j * (a j * b j))) := by
      rw [q0, q3, form_span B e hB]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [e1]
    have hs : HasSum (fun n : ℕ => ∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (∑ j, a j * b j) ^ n + (1 - ρ) * 0 ^ n
        - (∑ j, r j * (a j * b j)) ^ n) / n.factorial)
        (∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * Real.exp (∑ j, a j * b j) + (1 - ρ) - Real.exp (∑ j, r j * (a j * b j)))) := by
      refine hasSum_sum fun a _ => hasSum_sum fun b _ => ?_
      have z := (exp_hasSum 0).mul_left (1 - ρ)
      rw [Real.exp_zero, mul_one] at z
      refine (((((exp_hasSum _).mul_left ρ).add z).sub (exp_hasSum _)).mul_left (c a * c b)).congr_fun fun n => ?_
      ring
    refine hs.nonneg fun n => ?_
    simp only [← sum_div]
    refine div_nonneg ?_ (by positivity)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [zero_pow hn.ne', mul_zero, add_zero]
      refine order_nonneg s c (fun a => a) r ρ n fun p => ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Fin.prod_univ_succ]
      have : ∏ i : Fin m, r (p i.succ) ≤ 1 := prod_le_one (fun i _ => hr0 _) fun i _ => (hr1 _).trans hρ
      exact (mul_le_of_le_one_right (hr0 _) this).trans (hr1 _)
  rw [h0] at key; linarith

end Abstract

theorem gap_model (h : ∀ j, r j ^ 2 + q j ^ 2 = 1) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ ρ)
    (f g : (J → ℝ) → ℝ) (mf : MemLp f 2 (gm J)) (mg : MemLp g 2 (gm J)) (f0 : ∫ x, f x ∂gm J = 0) (g0 : ∫ x, g x ∂gm J = 0) :
    ∫ z : J ⊕ (J ⊕ T) → ℝ, f (l1 z) * g (l2 r q z) ∂gm _ ≤ ρ * ((∫ x, f x ^ 2 ∂gm J) + ∫ x, g x ^ 2 ∂gm J) / 2 := by
  have p1 := mp_l1 (J := J) (T := T)
  have p2 := mp_l2 (T := T) h
  obtain ⟨B, hB⟩ : ∃ B : Lp ℝ 2 (gm J) →L[ℝ] Lp ℝ 2 (gm J) →L[ℝ] ℝ, ∀ f g, B f g
      = ⟪Lp.compMeasurePreservingₗᵢ ℝ _ p1 f, Lp.compMeasurePreservingₗᵢ ℝ _ p2 g⟫ :=
    ⟨(innerSL ℝ).bilinearComp (Lp.compMeasurePreservingₗᵢ ℝ _ p1).toContinuousLinearMap (Lp.compMeasurePreservingₗᵢ ℝ _ p2).toContinuousLinearMap,
      fun _ _ => rfl⟩
  have eB : ∀ {f g : (J → ℝ) → ℝ} (hf : MemLp f 2 (gm J)) (hg : MemLp g 2 (gm J)),
      B (hf.toLp f) (hg.toLp g) = ∫ z : J ⊕ (J ⊕ T) → ℝ, f (l1 z) * g (l2 r q z) ∂gm _ := fun {f g} hf hg => by
    rw [hB]
    have := inner_gm (hf.comp_measurePreserving p1) (hg.comp_measurePreserving p2)
    exact this
  have bB : ∀ u v : J → ℝ, B ((memLp_coh u).toLp _) ((memLp_coh v).toLp _) = Real.exp (∑ j, r j * (u j * v j)) :=
    fun u v => by rw [eB, pair_coh h]
  have hd := dense_coh (κ := J)
  have he : ∀ u v : J → ℝ, ⟪(memLp_coh u).toLp (coh u), (memLp_coh v).toLp (coh v)⟫ = Real.exp (∑ j, u j * v j) :=
    fun u v => by rw [inner_gm, inner_coh]
  have sym : B (mf.toLp f) (mg.toLp g) = B (mg.toLp g) (mf.toLp f) := by
    rw [eB, eB]
    have m : AEStronglyMeasurable (fun z : J ⊕ (J ⊕ T) → ℝ => f (l1 z) * g (l2 r q z)) (gm _) :=
      (mf.comp_measurePreserving p1).1.mul (mg.comp_measurePreserving p2).1
    have sw := mp_swap (T := T) h
    have := integral_map (μ := gm _) sw.measurable.aemeasurable (by rw [sw.map_eq]; exact m)
    rw [sw.map_eq] at this
    rw [this]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [l1_swap, l2_swap h, mul_comm]
  have c0 : ∀ x : J → ℝ, coh 0 x = 1 := fun x => by simp [coh]
  have o : ⟪(memLp_coh 0).toLp (coh (0 : J → ℝ)), mf.toLp f + mg.toLp g⟫ = 0 := by
    rw [inner_add_right, inner_gm, inner_gm]; simp only [c0, one_mul, f0, g0, add_zero]
  have k1 := form_gap B _ hd hρ hr0 hr1 he bB (mf.toLp f + mg.toLp g) o
  have k2 := form_nonneg B _ hd hr0 bB (mf.toLp f - mg.toLp g)
  have n0 : 0 ≤ ⟪mf.toLp f - mg.toLp g, mf.toLp f - mg.toLp g⟫ := real_inner_self_nonneg
  have n1 : ⟪mf.toLp f, mf.toLp f⟫ = ∫ x, f x ^ 2 ∂gm J := by rw [inner_gm]; simp only [sq]
  have n2 : ⟪mg.toLp g, mg.toLp g⟫ = ∫ x, g x ^ 2 ∂gm J := by rw [inner_gm]; simp only [sq]
  have k3 := mul_nonneg ρ0 n0
  simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, n1, n2,
    real_inner_comm (mf.toLp f) (mg.toLp g)] at k1 k2 k3
  rw [← eB mf mg]
  linarith

end P4
