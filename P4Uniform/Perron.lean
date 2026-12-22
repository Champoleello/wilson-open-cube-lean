import P4Uniform.KernelOp
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Two top levels of a positive continuous kernel
-/

open MeasureTheory

namespace P4

local notation "⟪" x ", " y "⟫" => inner ℝ x y

set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (K : CK X)

namespace CK

theorem cont_int (f : Lp ℝ 2 μ) : Continuous fun x => ∫ y, K.k x y * f y ∂μ := by
  simp only [← K.row_inner μ]
  exact (K.continuous_row μ).inner continuous_const

theorem int_row (x : X) {f : X → ℝ} (hf : MemLp f 2 μ) : Integrable (fun y => K.k x y * f y) μ :=
  (memLp_cont μ (K.cont_right x)).integrable_mul hf

/-- Positivity improvement. -/
theorem improve {f : Lp ℝ 2 μ} (h0 : 0 ≤ᵐ[μ] f) (hf : f ≠ 0) (x : X) : 0 < ∫ y, K.k x y * f y ∂μ := by
  have nn : 0 ≤ᵐ[μ] fun y => K.k x y * f y := by
    filter_upwards [h0] with y hy; exact mul_nonneg (K.pos x y).le hy
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun h => hf ?_
  have := (integral_eq_zero_iff_of_nonneg_ae nn (K.int_row μ x (Lp.memLp f))).1 h.symm
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [this] with y hy
  exact (mul_eq_zero.1 hy).resolve_left (K.pos x y).ne'

section op
variable {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hc : IsCompactOperator T) (hs : ∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫)
  (ae : ∀ f : Lp ℝ 2 μ, T f =ᵐ[μ] fun x => ∫ y, K.k x y * f y ∂μ)
include ae

theorem form_eq (f g : Lp ℝ 2 μ) : ⟪T f, g⟫ = ∫ p, g p.1 * K.k p.1 p.2 * f p.2 ∂μ.prod μ := by
  rw [integral_prod _ (K.integrable_form μ (Lp.memLp g) (Lp.memLp f)), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae f] with x hx
  rw [hx]
  simp only [mul_assoc]
  rw [integral_const_mul]; simp

/-- Continuous representative of an eigenvector. -/
theorem rep {f : Lp ℝ 2 μ} {l : ℝ} (hl : l ≠ 0) (h : T f = l • f) :
    ∃ φ : X → ℝ, Continuous φ ∧ f =ᵐ[μ] φ ∧ ∀ x, ∫ y, K.k x y * φ y ∂μ = l * φ x := by
  refine ⟨fun x => l⁻¹ * ∫ y, K.k x y * f y ∂μ, (K.cont_int μ f).const_mul _, ?_, ?_⟩
  · filter_upwards [ae f, Lp.coeFn_smul l f] with x a b
    rw [h, b, Pi.smul_apply, smul_eq_mul] at a
    rw [← a, inv_mul_cancel_left₀ hl]
  · intro x
    rw [mul_inv_cancel_left₀ hl]
    refine integral_congr_ae ?_
    filter_upwards [ae f, Lp.coeFn_smul l f] with y a b
    rw [h, b, Pi.smul_apply, smul_eq_mul] at a
    rw [← a, inv_mul_cancel_left₀ hl]

theorem lev_pos : 0 < lev T := by
  obtain ⟨u, hu⟩ : ∃ u : Lp ℝ 2 μ, u = (memLp_cont μ (continuous_const (y := (1 : ℝ)))).toLp _ := ⟨_, rfl⟩
  have hu1 : u =ᵐ[μ] fun _ => (1 : ℝ) := by rw [hu]; exact MemLp.coeFn_toLp _
  have hu0 : u ≠ 0 := fun h => by
    rw [h] at hu1
    obtain ⟨x, a, b⟩ := (hu1.and (Lp.coeFn_zero ℝ 2 μ)).exists
    rw [a] at b; exact one_ne_zero b
  have nn : 0 ≤ᵐ[μ] u := by filter_upwards [hu1] with x hx; rw [hx]; exact zero_le_one
  have p : 0 < ⟪T u, u⟫ := by
    have e : ⟪T u, u⟫ = ∫ x, (∫ y, K.k x y * u y ∂μ) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ae u, hu1] with x a b
      rw [a, b]; simp
    rw [e]
    have hpos := fun x => K.improve μ nn hu0 x
    have hi : Integrable (fun x => ∫ y, K.k x y * u y ∂μ) μ :=
      (memLp_cont μ (K.cont_int μ u)).integrable one_le_two
    refine (integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hi).2 ?_
    rw [show Function.support (fun x => ∫ y, K.k x y * u y ∂μ) = Set.univ from
      Set.eq_univ_of_forall fun x => (hpos x).ne']
    simp
  have := lev_bound T u
  by_contra hn
  have h0 : lev T = 0 := le_antisymm (not_lt.1 hn) (lev_nonneg T)
  rw [h0, zero_mul] at this; linarith

include hs

/-- An eigenvector at the top has a strict sign. -/
theorem sign {f : Lp ℝ 2 μ} (h : T f = lev T • f) (hf : f ≠ 0) :
    (∀ᵐ x ∂μ, 0 < f x) ∨ ∀ᵐ x ∂μ, f x < 0 := by
  have hl := K.lev_pos μ ae
  -- a nonnegative eigenvector is positive
  have ps : ∀ g : Lp ℝ 2 μ, T g = lev T • g → 0 ≤ᵐ[μ] g → g ≠ 0 → ∀ᵐ x ∂μ, 0 < g x := by
    intro g hg h0 hg0
    filter_upwards [ae g, Lp.coeFn_smul (lev T) g] with x a b
    rw [hg, b, Pi.smul_apply, smul_eq_mul] at a
    have := K.improve μ h0 hg0 x
    rw [← a] at this
    exact (mul_pos_iff_of_pos_left hl).1 this
  have habs := Lp.coeFn_abs f
  have ha : T |f| = lev T • |f| := by
    refine eig_of_max hs (lev_bound T) ?_
    rw [norm_abs_eq_norm]
    have e : ⟪T f, f⟫ = lev T * ‖f‖ ^ 2 := by rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [← e, K.form_eq μ ae, K.form_eq μ ae]
    refine integral_mono_ae (K.integrable_form μ (Lp.memLp f) (Lp.memLp f))
      (K.integrable_form μ (Lp.memLp _) (Lp.memLp _)) ?_
    have q1 : ∀ᵐ p ∂μ.prod μ, (|f| : Lp ℝ 2 μ) p.1 = |f p.1| := Measure.quasiMeasurePreserving_fst.ae habs
    have q2 : ∀ᵐ p ∂μ.prod μ, (|f| : Lp ℝ 2 μ) p.2 = |f p.2| := Measure.quasiMeasurePreserving_snd.ae habs
    filter_upwards [q1, q2] with p a b
    rw [a, b]
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_pos (K.pos _ _)]
  have h0a : 0 ≤ᵐ[μ] (|f| : Lp ℝ 2 μ) := by
    filter_upwards [habs] with x hx; rw [hx]; exact abs_nonneg _
  have hadd := Lp.coeFn_add |f| f
  by_cases hg : |f| + f = 0
  · right
    have hne : |f| ≠ 0 := fun h' => hf (by rwa [h', zero_add] at hg)
    rw [hg] at hadd
    filter_upwards [ps _ ha h0a hne, hadd, habs, Lp.coeFn_zero ℝ 2 μ] with x a b c d
    rw [d, Pi.zero_apply, Pi.add_apply] at b
    linarith
  · left
    have := ps (|f| + f) (by rw [map_add, ha, h, smul_add]) (by
      filter_upwards [hadd, habs] with x a b
      rw [a, Pi.add_apply, b, Pi.zero_apply]; linarith [neg_abs_le (f x)]) hg
    filter_upwards [this, hadd, habs] with x a b c
    rw [b, Pi.add_apply, c] at a
    by_contra hn
    rw [abs_of_nonpos (not_lt.1 hn)] at a; linarith

theorem not_orth {f g : Lp ℝ 2 μ} (h : T f = lev T • f) (hf : f ≠ 0) (hg : ∀ᵐ x ∂μ, 0 < g x) :
    ⟪g, f⟫ ≠ 0 := by
  have go : ∀ u : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 < u x) → ⟪g, u⟫ ≠ 0 := by
    intro u hu h0
    have e : ⟪g, u⟫ = ∫ x, g x * u x ∂μ := by
      rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])
    rw [e] at h0
    have := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hu, hg] with x a b; exact (mul_pos b a).le)
      ((Lp.memLp g).integrable_mul (Lp.memLp u))).1 h0
    obtain ⟨x, a, b, c⟩ := (this.and (hu.and hg)).exists
    exact (mul_pos c b).ne' a
  rcases K.sign μ hs ae h hf with hp | hn
  · exact go f hp
  · intro h0
    refine go (-f) ?_ (by rw [inner_neg_right, h0, neg_zero])
    filter_upwards [hn, Lp.coeFn_neg f] with x a b
    rw [b, Pi.neg_apply]; linarith

end op

/-- **Perron data.** For a continuous symmetric positive kernel on a compact probability space. -/
theorem perron : ∃ (Ω : X → ℝ) (l s : ℝ), Continuous Ω ∧ (∀ x, 0 < Ω x) ∧ ∫ x, Ω x ^ 2 ∂μ = 1 ∧
    0 ≤ s ∧ s < l ∧ (∀ x, ∫ y, K.k x y * Ω y ∂μ = l * Ω x) ∧
    (∀ f, MemLp f 2 μ → ∫ p, f p.1 * K.k p.1 p.2 * f p.2 ∂μ.prod μ ≤ l * ∫ x, f x ^ 2 ∂μ) ∧
    (∀ f, MemLp f 2 μ → ∫ x, f x * Ω x ∂μ = 0 →
      ∫ p, f p.1 * K.k p.1 p.2 * f p.2 ∂μ.prod μ ≤ s * ∫ x, f x ^ 2 ∂μ) ∧
    (∀ f, MemLp f 2 μ → (∀ᵐ x ∂μ, ∫ y, K.k x y * f y ∂μ = l * f x) →
      ∀ᵐ x ∂μ, f x = (∫ y, f y * Ω y ∂μ) * Ω x) ∧
    (0 < s → ∃ g : X → ℝ, Continuous g ∧ ∫ x, g x ^ 2 ∂μ = 1 ∧ ∫ x, g x * Ω x ∂μ = 0 ∧
      ∀ x, ∫ y, K.k x y * g y ∂μ = s * g x) := by
  obtain ⟨T, hc, hs, ae⟩ := K.exists_T μ
  have hl := K.lev_pos μ ae
  obtain ⟨w, hw0, hw⟩ := lev_eig hs hc hl
  -- a positive unit eigenvector
  obtain ⟨Ω, hΩe, hΩp, hΩn⟩ : ∃ Ω : Lp ℝ 2 μ, T Ω = lev T • Ω ∧ (∀ᵐ x ∂μ, 0 < Ω x) ∧ ‖Ω‖ = 1 := by
    obtain ⟨v, hv, hv0, hvp⟩ : ∃ v : Lp ℝ 2 μ, T v = lev T • v ∧ v ≠ 0 ∧ ∀ᵐ x ∂μ, 0 < v x := by
      rcases K.sign μ hs ae hw hw0 with h | h
      · exact ⟨w, hw, hw0, h⟩
      · refine ⟨-w, by rw [map_neg, hw, smul_neg], neg_ne_zero.2 hw0, ?_⟩
        filter_upwards [h, Lp.coeFn_neg w] with x a b
        rw [b, Pi.neg_apply]; linarith
    have n := norm_pos_iff.2 hv0
    refine ⟨‖v‖⁻¹ • v, by rw [map_smul, hv, smul_comm], ?_, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne']⟩
    filter_upwards [hvp, Lp.coeFn_smul ‖v‖⁻¹ v] with x a b
    rw [b, Pi.smul_apply, smul_eq_mul]; positivity
  have hΩ1 : ⟪Ω, Ω⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hΩn]; norm_num
  -- the operator with the top removed
  obtain ⟨T1, hT1⟩ : ∃ T1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      T1 = T - lev T • ((innerSL ℝ Ω).smulRight Ω) := ⟨_, rfl⟩
  have e1 : ∀ f, T1 f = T f - (lev T * ⟪Ω, f⟫) • Ω := fun f => by
    rw [hT1]; simp [smul_smul]
  have c1 : IsCompactOperator T1 := by
    rw [hT1]
    have r : IsCompactOperator ((innerSL ℝ Ω).smulRight Ω : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
      (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ Ω)).continuous_comp
        (g := fun t : ℝ => t • Ω) (by fun_prop)
    exact hc.sub (r.smul (lev T))
  have s1 : ∀ f g, ⟪T1 f, g⟫ = ⟪f, T1 g⟫ := fun f g => by
    rw [e1, e1, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs,
      real_inner_comm f Ω]; ring
  have z1 : T1 Ω = 0 := by rw [e1, hΩ1, mul_one, hΩe, sub_self]
  have q1 : ∀ f, ⟪T1 f, f⟫ = ⟪T f, f⟫ - lev T * ⟪Ω, f⟫ ^ 2 := fun f => by
    rw [e1, inner_sub_left, real_inner_smul_left]; ring
  have le1 : lev T1 ≤ lev T := lev_le hl.le fun f => by
    rw [q1]; have := lev_bound T f; nlinarith [mul_nonneg hl.le (sq_nonneg ⟪Ω, f⟫)]
  -- eigenvectors of the reduced operator
  have eig1 : 0 < lev T1 → ∃ g, g ≠ 0 ∧ ⟪Ω, g⟫ = 0 ∧ T g = lev T1 • g := by
    intro hp
    obtain ⟨g, g0, hg⟩ := lev_eig s1 c1 hp
    have o : ⟪Ω, g⟫ = 0 := by
      have := s1 Ω g
      rw [z1, inner_zero_left, hg, real_inner_smul_right] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hp.ne'
    refine ⟨g, g0, o, ?_⟩
    rw [← hg, e1, o, mul_zero, zero_smul, sub_zero]
  have lt1 : lev T1 < lev T := by
    refine lt_of_le_of_ne le1 fun h => ?_
    obtain ⟨g, g0, o, hg⟩ := eig1 (by rw [h]; exact hl)
    rw [h] at hg
    exact K.not_orth μ hs ae hg g0 hΩp o
  -- continuous representatives
  obtain ⟨φ, φc, φe, φT⟩ := K.rep μ ae hl.ne' hΩe
  have φm := memLp_cont μ φc
  have inφ : ∀ f : Lp ℝ 2 μ, ⟪Ω, f⟫ = ∫ x, f x * φ x ∂μ := fun f => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φe] with x hx
    rw [← hx]; simp
  have φ0 : ∀ x, 0 < φ x := fun x => by
    have := K.improve μ (f := Ω) (hΩp.mono fun x h => h.le) (fun h => by rw [h] at hΩn; simp at hΩn) x
    have e : ∫ y, K.k x y * Ω y ∂μ = lev T * φ x := by
      rw [← φT]; refine integral_congr_ae ?_
      filter_upwards [φe] with y hy; rw [hy]
    rw [e] at this
    exact (mul_pos_iff_of_pos_left hl).1 this
  -- translation of norms and forms
  have nm : ∀ {f : X → ℝ} (hf : MemLp f 2 μ), ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := fun hf => by
    rw [← real_inner_self_eq_norm_sq, inner_L2]; simp only [sq]
  have fm : ∀ {f : X → ℝ} (hf : MemLp f 2 μ), ⟪T (hf.toLp f), hf.toLp f⟫
      = ∫ p, f p.1 * K.k p.1 p.2 * f p.2 ∂μ.prod μ := fun {f} hf => by
    rw [K.form_eq μ ae]
    have q1 : ∀ᵐ p ∂μ.prod μ, hf.toLp f p.1 = f p.1 := Measure.quasiMeasurePreserving_fst.ae hf.coeFn_toLp
    have q2 : ∀ᵐ p ∂μ.prod μ, hf.toLp f p.2 = f p.2 := Measure.quasiMeasurePreserving_snd.ae hf.coeFn_toLp
    refine integral_congr_ae ?_
    filter_upwards [q1, q2] with p a b
    rw [a, b]
  have io : ∀ {f : X → ℝ} (hf : MemLp f 2 μ), ⟪Ω, hf.toLp f⟫ = ∫ x, f x * φ x ∂μ := fun hf => by
    rw [inφ]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]
  refine ⟨φ, lev T, lev T1, φc, φ0, ?_, lev_nonneg _, lt1, φT, ?_, ?_, ?_, ?_⟩
  · rw [← hΩ1, inφ]; refine integral_congr_ae ?_
    filter_upwards [φe] with x hx; rw [hx, sq]
  · intro f hf
    rw [← fm hf, ← nm hf]; exact lev_bound T _
  · intro f hf ho
    have := lev_bound T1 (hf.toLp f)
    rwa [q1, io, ho, fm, nm, zero_pow two_ne_zero, mul_zero, sub_zero] at this
  · intro f hf he
    obtain ⟨u, hu⟩ : ∃ u, u = hf.toLp f := ⟨_, rfl⟩
    have hue : u =ᵐ[μ] f := by rw [hu]; exact hf.coeFn_toLp
    have hTu : T u = lev T • u := by
      refine Lp.ext ?_
      filter_upwards [ae u, Lp.coeFn_smul (lev T) u, he, hue] with x a b c d
      rw [a, b, Pi.smul_apply, smul_eq_mul, d, ← c]
      refine integral_congr_ae ?_
      filter_upwards [hue] with y hy; rw [hy]
    have hd : u - ⟪Ω, u⟫ • Ω = 0 := by
      by_contra hn
      refine K.not_orth μ hs ae (f := u - ⟪Ω, u⟫ • Ω) (g := Ω) ?_ hn hΩp ?_
      · rw [map_sub, map_smul, hTu, hΩe, smul_sub, smul_comm]
      · rw [inner_sub_right, real_inner_smul_right, hΩ1]; ring
    have hd' : u = ⟪Ω, u⟫ • Ω := sub_eq_zero.1 hd
    have c : ⟪Ω, u⟫ = ∫ y, f y * φ y ∂μ := by rw [hu, io]
    rw [c] at hd'
    have h3 := Lp.coeFn_smul (∫ y, f y * φ y ∂μ) Ω
    rw [← hd'] at h3
    filter_upwards [hue, h3, φe] with x a b d
    rw [← a, b, Pi.smul_apply, smul_eq_mul, d]
  · intro hp
    obtain ⟨g, g0, o, hg⟩ := eig1 hp
    have n := norm_pos_iff.2 g0
    obtain ⟨u, hu⟩ : ∃ u, u = ‖g‖⁻¹ • g := ⟨_, rfl⟩
    have hTu : T u = lev T1 • u := by rw [hu, map_smul, hg, smul_comm]
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne']
    have hu2 : ⟪Ω, u⟫ = 0 := by rw [hu, real_inner_smul_right, o, mul_zero]
    obtain ⟨ψ, ψc, ψe, ψT⟩ := K.rep μ ae hp.ne' hTu
    refine ⟨ψ, ψc, ?_, ?_, ψT⟩
    · have : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
      rw [← this, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [ψe] with x hx; rw [← hx]; simp [sq]
    · rw [← hu2, inφ]; refine integral_congr_ae ?_
      filter_upwards [ψe] with x hx; rw [← hx]

end CK

end P4
