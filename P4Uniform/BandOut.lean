import P4Uniform.Probe

/-!
# The band of the Wilson transfer for fixed `m` and `β`

The perturbation theorem `Band` applied to the Wilson transfer, stated for eigenfunctions.
-/

open MeasureTheory ENNReal Finset Matrix Quaternion

namespace P4

set_option linter.unusedSectionVars false

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {m : ℕ} (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem card_PP3' : Fintype.card PP3 = 6 := card_PP3

/-- Multiplication by a function with values in `[0, 1]` is a contraction. -/
theorem mul_contr {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Measurable f)
    (h : ∀ x, 0 < f x ∧ f x ≤ 1) : ∃ M : Lp ℝ 2 μ → Lp ℝ 2 μ, (∀ φ, M φ =ᵐ[μ] fun x => f x * φ x) ∧
      (∀ φ ψ, ‖M φ - M ψ‖ ≤ ‖φ - ψ‖) ∧ ∀ φ, ‖M φ‖ ≤ ‖φ‖ := by
  have L : ∀ φ : Lp ℝ 2 μ, MemLp (fun x => f x * φ x) 2 μ := fun φ =>
    (Lp.memLp φ).mono (hf.aestronglyMeasurable.mul (Lp.memLp φ).1) (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (h x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h x).2)
  have key : ∀ χ ψ : Lp ℝ 2 μ, (∀ᵐ x ∂μ, |χ x| ≤ |ψ x|) → ‖χ‖ ≤ ‖ψ‖ := fun χ ψ hh => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hh] with x hx; exact hx
  have ab : ∀ x t, |f x * t| ≤ |t| := fun x t => by
    rw [abs_mul, abs_of_pos (h x).1]; exact mul_le_of_le_one_left (abs_nonneg _) (h x).2
  refine ⟨fun φ => (L φ).toLp _, fun φ => (L φ).coeFn_toLp, fun φ ψ => key _ _ ?_, fun φ => key _ _ ?_⟩
  · filter_upwards [Lp.coeFn_sub ((L φ).toLp _) ((L ψ).toLp _), (L φ).coeFn_toLp, (L ψ).coeFn_toLp,
      Lp.coeFn_sub φ ψ] with x a b c d
    rw [a, d, Pi.sub_apply, Pi.sub_apply, b, c, ← mul_sub]; exact ab x _
  · filter_upwards [(L φ).coeFn_toLp] with x a
    rw [a]; exact ab x _

theorem norm_one_of {H : Type*} [NormedAddCommGroup H] {x : H} (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

/-- Data for the parameters of the band. -/
structure Par (n : NC m) (i : Fin 3 → Chord m) (r r' γ R θ ε : ℝ) : Prop where
  inj : Function.Injective i
  ex : ∃ μ0 μ1, (∀ k, n.μ (i k) = μ0) ∧ (∀ c, μ0 ≤ n.μ c) ∧ (∀ c, c ∉ Set.range i → μ1 ≤ n.μ c) ∧
    rr μ0 ^ 3 ≤ r' ∧ rr μ0 * rr μ1 ≤ r' ∧ r = rr μ0 ^ 2
  hγ : 0 < γ
  g1 : r' + γ ≤ r
  g2 : r + γ ≤ 1
  hr' : 1 / 2 ≤ r'
  hR : 1 - r' ≤ R * γ
  ε0 : 0 ≤ ε
  hε : 2 * ε ≤ θ * γ
  hθ : 0 < θ
  small : (3 + 28 * R) * θ ≤ 1 / 100

/-- The normalized transfer and its band. -/
theorem exists_band {g : ℝ} (hg : 0 < g) (hc : 0 < cb g) (n : NC m) (hm : 1 ≤ m) {i : Fin 3 → Chord m}
    {r r' γ R θ ε : ℝ} (Q : Par n i r r' γ R θ ε)
    (hM : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal |(WK m g p).toReal - GR m p|) ≤ ENNReal.ofReal (ε * Lam m)) :
    ∃ (T : HW m ν →L[ℝ] HW m ν) (B : HJ (Chord m × Fin 3) →L[ℝ] HJ (Chord m × Fin 3) →L[ℝ] ℝ)
      (v : HW m ν) (w : PP3 → HW m ν) (e0 : HJ (Chord m × Fin 3)) (e : PP3 → HJ (Chord m × Fin 3)),
      Pair T B (Vs m ν) (Ps ν g n) ε ∧
      (∀ f : HW m ν, T f =ᵐ[hp ν (Edge m)] fun U => (Lam m)⁻¹ * ∫ V, kA ν g U V * f V ∂hp ν (Edge m)) ∧
      Band T (· ∈ Vs m ν) v w r r' γ (θ * γ) R θ ∧ e0 =ᵐ[volume] EJ (rJ n.μ) 0 ∧
      (∀ p, e p =ᵐ[volume] W3 n.μ i p) ∧ v ∈ Vs m ν ∧ (∀ p, w p ∈ Vs m ν) ∧ (v, e0) ∈ Ps ν g n ∧
      (∀ p, (w p, e p) ∈ Ps ν g n) ∧ (∀ p, ‖e p‖ = 1) ∧ ∀ p F, B (e p) F = r * ⟪e p, F⟫ := by
  classical
  obtain ⟨μ0, μ1, h0, hmin, h1, r3, r01, hr⟩ := Q.ex
  have hL := Lam_pos hm
  have pL : ∏ j, √(rJ n.μ j) = Lam m := by
    have t := (n.QG_eq_QJ hm).1
    rw [QG_top hm, QJ_top n.μ n.pos] at t; exact t.symm
  obtain ⟨T, B, A, cpt, aeT, eB⟩ := exists_pair ν hg hc n hm Q.ε0 hM
  have L0 := memLp_EJ (rJ_pos n.μ) (rJ_lt n.μ n.pos) 0
  have L3 := fun p => memLp_W3 n.μ i n.pos p
  obtain ⟨v, vV, vP⟩ := Ps_lift ν hg n (continuous_EJ _ _).measurable (EJ0_inv n.μ) L0
  choose w wV wP using fun p => Ps_lift ν hg n (continuous_W3 n.μ i p).measurable (W3_inv n.μ i p) (L3 p)
  have a0 := L0.coeFn_toLp
  have a3 := fun p => (L3 p).coeFn_toLp
  have n0 : ‖L0.toLp _‖ = 1 := norm_one_of (by rw [norm_ae a0, EJ0_norm n.μ n.pos])
  have no : ∀ p q, ⟪(L3 p).toLp _, (L3 q).toLp _⟫ = if p = q then (1 : ℝ) else 0 := fun p q => by
    rw [inner_ae (a3 p) (a3 q), W3_orth n.μ i n.pos Q.inj]
  have n3 : ∀ p, ‖(L3 p).toLp _‖ = 1 := fun p => norm_one_of (by
    rw [← real_inner_self_eq_norm_sq, no, if_pos rfl])
  have B0 : ∀ F, B (L0.toLp _) F = ⟪L0.toLp _, F⟫ := fun F => by
    rw [eB, BJ_congr a0 (Filter.EventuallyEq.refl _ _), BJ_EJ0 n.μ n.pos (Lp.memLp F), pL,
      inv_mul_cancel_left₀ hL.ne', inner_ae a0 (Filter.EventuallyEq.refl _ _)]
    exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
  have B3 : ∀ p F, B ((L3 p).toLp _) F = r * ⟪(L3 p).toLp _, F⟫ := fun p F => by
    rw [eB, BJ_congr (a3 p) (Filter.EventuallyEq.refl _ _), BJ_W3 n.μ i n.pos h0 p (Lp.memLp F), pL,
      mul_assoc, inv_mul_cancel_left₀ hL.ne', inner_ae (a3 p) (Filter.EventuallyEq.refl _ _), hr]
  refine ⟨T, B, v, w, L0.toLp _, fun p => (L3 p).toLp _, A, aeT, ?_, a0, a3, vV, wV, vP, wP, n3, B3⟩
  refine A.band card_PP3' cpt vV wV vP wP n0 no B0 B3 ?_ Q.hγ Q.g1 Q.g2 Q.hr' Q.hR Q.hε Q.hθ Q.small
  rintro φ F ⟨φ', F', ⟨-, -, b3, b4, -⟩, -, b7⟩
  have LF := memLp_ae b7
  have t := third_inv n.μ i n.pos hmin Q.inj h1 r3 r01 LF (n.inv_pb b4)
  rw [pL] at t
  have e1 : ∀ p, ⟪(L3 p).toLp _, F⟫ = ∫ x, W3 n.μ i p x * n.pb F' x := fun p => inner_ae (a3 p) b7
  rw [eB, BJ_congr b7 b7, inv_mul_le_iff₀ hL, norm_ae b7, inner_ae a0 b7, hr]
  simp only [e1]
  exact t

section out
variable {g : ℝ} (hc : 0 < cb g) {T : HW m ν →L[ℝ] HW m ν} (hm : 1 ≤ m)
  (aeT : ∀ f : HW m ν, T f =ᵐ[hp ν (Edge m)] fun U => (Lam m)⁻¹ * ∫ V, kA ν g U V * f V ∂hp ν (Edge m))
include hc hm aeT

theorem ae_L (f : HW m ν) : (Lam m • T) f =ᵐ[hp ν (Edge m)]
    fun U => ∫ V, (KA ν m hc).k U V * f V ∂hp ν (Edge m) := by
  filter_upwards [aeT f, Lp.coeFn_smul (Lam m) (T f)] with U x y
  rw [_root_.smul_apply, y, Pi.smul_apply, x, smul_eq_mul, mul_inv_cancel_left₀ (Lam_pos hm).ne']; rfl

/-- Eigenfunctions are eigenvectors. -/
theorem eig_vec {l : ℝ} {φ : (Edge m → SU2) → ℝ} (h : Eig m ν g l φ) : ∃ f : HW m ν,
    f =ᵐ[hp ν (Edge m)] φ ∧ f ≠ 0 ∧ T f = (l / Lam m) • f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have L := memLp_W ν (g := g) h1 h3
  have e := L.coeFn_toLp
  refine ⟨L.toLp φ, e, fun h0 => h4 ?_, Lp.ext ?_⟩
  · rw [h0] at e
    filter_upwards [e, Lp.coeFn_zero ℝ 2 (hp ν (Edge m))] with U a b
    rw [← a, b]; rfl
  · filter_upwards [aeT (L.toLp φ), Lp.coeFn_smul (l / Lam m) (L.toLp φ), e, h5] with U a b c d
    rw [a, b, Pi.smul_apply, c, smul_eq_mul]
    have : ∫ V, kA ν g U V * (L.toLp φ) V ∂hp ν (Edge m) = l * φ U := by
      rw [← d]
      refine Eq.trans (integral_congr_ae ?_) (kA_apply ν hc h1 h2 L U)
      filter_upwards [e] with V hV; rw [hV]
    rw [this]; ring

/-- Eigenvectors with nonzero eigenvalue are eigenfunctions. -/
theorem vec_eig {t : ℝ} (ht : t ≠ 0) {f : HW m ν} (hf : f ≠ 0) (h : T f = t • f) :
    ∃ φ, Eig m ν g (Lam m * t) φ ∧ f =ᵐ[hp ν (Edge m)] φ := by
  have hl : Lam m * t ≠ 0 := mul_ne_zero (Lam_pos hm).ne' ht
  obtain ⟨φ, φc, φe, φT⟩ := (KA ν m hc).rep (hp ν (Edge m)) (ae_L ν hc hm aeT) hl
    (f := f) (by rw [_root_.smul_apply, h, smul_smul])
  have inv : Gi φ := fun a U => by
    refine mul_left_cancel₀ hl ?_
    rw [← φT, ← φT]
    exact integral_congr_ae (.of_forall fun V => by
      change kA ν g (act a U) V * φ V = kA ν g U V * φ V; rw [kA_inv ν hc])
  have L := memLp_cont (hp ν (Edge m)) φc
  refine ⟨φ, ⟨φc.measurable, inv, (nsq_W ν L g).trans_lt ENNReal.ofReal_lt_top, fun h0 => hf ?_,
    .of_forall fun U => (kA_apply ν hc φc.measurable inv L U).symm.trans (φT U)⟩, φe⟩
  refine Lp.ext ?_
  filter_upwards [h0, φe, Lp.coeFn_zero ℝ 2 (hp ν (Edge m))] with U a b c
  rw [b, a, c]; rfl

end out

/-- The error of the overlap. -/
noncomputable def ovE (R θ : ℝ) : ℝ := √θ + 2 * √(3 * ((3 + 28 * R) * θ))

/-- **The band for fixed parameters.** -/
theorem band_out {g : ℝ} (hg : 0 < g) (n : NC m) (hm : 1 ≤ m) {i : Fin 3 → Chord m}
    {r r' γ R θ ε : ℝ} (Q : Par n i r r' γ R θ ε) (small2 : ovE R θ ≤ 1 / 100)
    (hM : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal |(WK m g p).toReal - GR m p|) ≤ ENNReal.ofReal (ε * Lam m)) :
    ∃ (l₀ : ℝ) (Ω : (Edge m → SU2) → ℝ) (l : Fin 6 → ℝ) (Ψ : Fin 6 → (Edge m → SU2) → ℝ),
      Eig m ν g l₀ Ω ∧ (∀ U, 0 < Ω U) ∧ ∫ U, Ω U ^ 2 ∂hp ν (Edge m) = 1 ∧
      (∀ t φ, Eig m ν g t φ → t ≤ l₀) ∧
      (∀ φ, Eig m ν g l₀ φ → ∃ c : ℝ, ∀ᵐ U ∂hp ν (Edge m), φ U = c * Ω U) ∧
      |l₀ / Lam m - 1| ≤ 2 * (θ * γ) ∧
      (∀ j, Eig m ν g (l j) (Ψ j) ∧ |l j / Lam m - r| ≤ 4 * (θ * γ)) ∧
      (∀ j k, ∫ U, Ψ j U * Ψ k U ∂hp ν (Edge m) = if j = k then 1 else 0) ∧
      (∀ t φ, Eig m ν g t φ → r' + γ / 2 ≤ t / Lam m → t / Lam m ≤ 1 - γ / 2 →
        ∀ᵐ U ∂hp ν (Edge m), φ U = ∑ j, (∫ V, Ψ j V * φ V ∂hp ν (Edge m)) * Ψ j U) ∧
      |∑ j, (∫ U, Ψ j U * ((probe g (n.co (i 0)) U - ∫ V, Ω V * (probe g (n.co (i 0)) V * Ω V) ∂hp ν (Edge m))
          * Ω U) ∂hp ν (Edge m)) ^ 2 - 3 / 64|
        ≤ 30 * (3 * √((45 + 28 * R) * θ) + 12 * ovE R θ) + 12 * ((3 + 28 * R) * θ) := by
  have hc : 0 < cb g := cb_pos ν hg
  have hL := Lam_pos hm
  obtain ⟨T, B, v, w, e0, e, A, aeT, D, a0, a3, vV, wV, vP, wP, n3, B3⟩ := exists_band ν hg hc n hm Q hM
  have dp := D.d0; have d1 := D.d1; have hγ := D.hγ; have th := D.th; have γ1 := D.γ1
  have g1 := Q.g1; have g2 := Q.g2; have r'2 := Q.hr'
  have dγ : θ * γ ≤ γ / 5000 := by nlinarith
  obtain ⟨Ω, l₀, -, Ωc, Ωp, Ωn, -, -, ΩT, b1, -, un, -⟩ := (KA ν m hc).perron (hp ν (Edge m))
  have ΩL := memLp_cont (hp ν (Edge m)) Ωc
  have Ωe := ΩL.coeFn_toLp
  obtain ⟨Ωh, hΩh⟩ : ∃ u : HW m ν, u = ΩL.toLp Ω := ⟨_, rfl⟩
  rw [← hΩh] at Ωe
  have Ωhn : ‖Ωh‖ = 1 := norm_one_of (by rw [norm_ae Ωe, Ωn])
  have fT : ∀ f : HW m ν, ⟪T f, f⟫ = (Lam m)⁻¹ * ∫ p, f p.1 * (KA ν m hc).k p.1 p.2 * f p.2
      ∂(hp ν (Edge m)).prod (hp ν (Edge m)) := fun f => by
    rw [← (KA ν m hc).form_eq (hp ν (Edge m)) (ae_L ν hc hm aeT), _root_.smul_apply, real_inner_smul_left,
      inv_mul_cancel_left₀ hL.ne']
  have up : ∀ f : HW m ν, ⟪T f, f⟫ ≤ l₀ / Lam m * ‖f‖ ^ 2 := fun f => by
    rw [fT, inv_mul_le_iff₀ hL, norm_ae (Filter.EventuallyEq.refl _ (f : (Edge m → SU2) → ℝ))]
    refine (b1 f (Lp.memLp f)).trans (le_of_eq ?_)
    field_simp
  have TΩ : T Ωh = (l₀ / Lam m) • Ωh := by
    refine Lp.ext ?_
    filter_upwards [aeT Ωh, Lp.coeFn_smul (l₀ / Lam m) Ωh, Ωe] with U a b c
    rw [a, b, Pi.smul_apply, c, smul_eq_mul]
    have : ∫ V, kA ν g U V * Ωh V ∂hp ν (Edge m) = l₀ * Ω U := by
      rw [← ΩT]; refine integral_congr_ae ?_
      filter_upwards [Ωe] with V hV; rw [hV]; rfl
    rw [this]; ring
  have Ωh0 : Ωh ≠ 0 := fun h => by rw [h, norm_zero] at Ωhn; exact zero_ne_one Ωhn
  have l00 : l₀ ≠ 0 := fun h => by
    have := ΩT 1
    rw [h, zero_mul] at this
    have p := (KA ν m hc).improve (hp ν (Edge m)) (f := Ωh) (by
      filter_upwards [Ωe] with U hU; rw [hU]; exact (Ωp U).le) Ωh0 1
    refine p.ne' (Eq.trans (integral_congr_ae ?_) this)
    filter_upwards [Ωe] with V hV; rw [hV]
  have Ωi : Gi Ω := fun a U => by
    refine mul_left_cancel₀ l00 ?_
    rw [← ΩT, ← ΩT]
    exact integral_congr_ae (.of_forall fun V => by
      change kA ν g (act a U) V * Ω V = kA ν g U V * Ω V; rw [kA_inv ν hc])
  have ov0 : 0 ≤ ⟪v, Ωh⟫ := Ps_pos ν hg n vP (by
    filter_upwards [a0] with x hx
    rw [hx]; unfold EJ PJ E1
    exact prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) Ωc.measurable Ωi Ωe
    fun U => (Ωp U).le
  obtain ⟨tv1, tv2⟩ := D.topv Ωhn TΩ up ov0
  obtain ⟨f, l, fo, fT', frk⟩ := D.rank
  have l0' := (abs_le.1 tv1).1
  have lj : ∀ j, l j ≤ r + 4 * (θ * γ) ∧ r - 4 * (θ * γ) ≤ l j := fun j =>
    ⟨by linarith [(abs_le.1 (fT' j).2).2], by linarith [(abs_le.1 (fT' j).2).1]⟩
  have lne : ∀ j, l j ≠ 0 := fun j => by have := (lj j).2; linarith
  have fne : ∀ j, f j ≠ 0 := fun j => norm_pos_iff.1 (by rw [fo.1 j]; exact one_pos)
  choose Ψ ΨE Ψe using fun j => vec_eig ν hc hm aeT (lne j) (fne j) (fT' j).1
  have fΩ : ∀ j, ⟪f j, Ωh⟫ = 0 := fun j => by
    have := A.sy (f j) Ωh
    rw [(fT' j).1, TΩ, real_inner_smul_left, real_inner_smul_right] at this
    have h' : (l j - l₀ / Lam m) * ⟪f j, Ωh⟫ = 0 := by linarith
    refine (mul_eq_zero.1 h').resolve_left fun h => ?_
    have := (lj j).1; linarith
  refine ⟨l₀, Ω, fun j => Lam m * l j, Ψ, ⟨Ωc.measurable, Ωi, (nsq_W ν ΩL g).trans_lt ENNReal.ofReal_lt_top,
    fun h => ?_, .of_forall fun U => (kA_apply ν hc Ωc.measurable Ωi ΩL U).symm.trans (ΩT U)⟩, Ωp, Ωn,
    fun t φ h => ?_, fun φ h => ?_, tv1, fun j => ⟨ΨE j, ?_⟩, fun j k => ?_, fun t φ h h1 h2 => ?_, ?_⟩
  · obtain ⟨U, hU⟩ := h.exists; exact (Ωp U).ne' hU
  · obtain ⟨u, -, u0, uT⟩ := eig_vec ν hc hm aeT h
    have := up u
    rw [uT, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have p : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 u0) 2
    exact (div_le_div_iff_of_pos_right hL).1 (le_of_mul_le_mul_right this p)
  · obtain ⟨h1, h2, h3, -, h5⟩ := h
    have L := memLp_W ν (g := g) h1 h3
    refine ⟨_, un φ L ?_⟩
    filter_upwards [h5] with U hU
    rw [← hU]; exact kA_apply ν hc h1 h2 L U
  · rw [mul_div_cancel_left₀ _ hL.ne']; exact (fT' j).2
  · rw [← inner_ae (Ψe j) (Ψe k)]
    exact orthonormal_iff_ite.1 fo j k
  · obtain ⟨u, ue, -, uT⟩ := eig_vec ν hc hm aeT h
    have key := frk _ u uT h1 h2
    have c1 : ∀ j, ⟪f j, u⟫ = ∫ V, Ψ j V * φ V ∂hp ν (Edge m) := fun j => inner_ae (Ψe j) ue
    have s := Lp.coeFn_finsetSum (univ : Finset (Fin 6)) fun j => ⟪f j, u⟫ • f j
    rw [← key] at s
    have c2 : ∀ᵐ U ∂hp ν (Edge m), ∀ j, (⟪f j, u⟫ • f j : HW m ν) U = ⟪f j, u⟫ * f j U ∧ f j U = Ψ j U :=
      ae_all_iff.2 fun j => by
        filter_upwards [Lp.coeFn_smul ⟪f j, u⟫ (f j), Ψe j] with U a b
        exact ⟨by rw [a]; rfl, b⟩
    filter_upwards [ue, s, c2] with U a b c
    rw [← a, b, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [(c j).1, (c j).2, c1]
  -- the bounded function
  obtain ⟨M, hM1, hM2, hM3⟩ := mul_contr (μ := hp ν (Edge m)) (measurable_probe g (n.co (i 0)))
    (probe_mem g (n.co (i 0)))
  -- the vacuum lift times the function
  obtain ⟨E, hE, En⟩ : ∃ E : HJ (Chord m × Fin 3), (M v, E) ∈ Ps ν g n ∧
      E =ᵐ[volume] fun x => Fm n.μ (i 0) x * EJ (rJ n.μ) 0 x := by
    obtain ⟨v', F', hR, b6, b7⟩ := vP
    have q := hR.probe hg (n.co (i 0))
    have e1 : n.pb (fun z => probeZ (n.co (i 0)) z * F' z) = fun x => Fm n.μ (i 0) x * n.pb F' x := by
      funext x; unfold NC.pb; dsimp only; rw [n.probeZ_M]; ring
    obtain ⟨M', hM1', -, -⟩ := mul_contr (μ := (volume : Measure (XX m))) (f := Fm n.μ (i 0))
      (by unfold Fm; fun_prop) (fun x => gauss_mem _)
    refine ⟨M' e0, ⟨_, _, q, ?_, ?_⟩, ?_⟩
    · filter_upwards [hM1 v, b6] with U a b
      rw [a, b]
    · rw [e1]
      filter_upwards [hM1' e0, b7] with x a b
      rw [a, b]
    · filter_upwards [hM1' e0, a0] with x a b
      rw [a, b]
  have En1 : ‖E‖ ≤ 1 := by
    have n0 : ‖e0‖ = 1 := norm_one_of (by rw [norm_ae a0, EJ0_norm n.μ n.pos])
    rw [← n0]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [En, a0] with x a b
    rw [a, b, norm_mul, Real.norm_eq_abs]
    have := gauss_mem fun c => qq (rr (n.μ (i 0))) * x (i 0, c)
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    unfold Fm; rw [abs_of_pos this.1]; exact this.2
  have r2 : 1 / 2 ≤ r := by linarith
  have st : ∀ p, |⟪w p, M v⟫ - if p = ⟨(0, 0), le_rfl⟩ then -(√3 / 8) else 0| ≤ √θ := fun p => by
    obtain ⟨F, -, tr, k, k'⟩ := A.off (wV p) (wP p) (n3 p) r2 (B3 p)
    have x1 : ⟪w p, M v⟫ = ⟪e p, E⟫ - ⟪e p - F, E⟫ := by
      rw [real_inner_comm, tr _ _ hE, inner_sub_left, real_inner_comm F E]; ring
    have x2 : ⟪e p, E⟫ = if p = ⟨(0, 0), le_rfl⟩ then -(√3 / 8) else 0 := by
      rw [inner_ae (a3 p) En, W3_mult n.μ i n.pos Q.inj]
    rw [x1, x2, sub_sub_cancel_left, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) En1).trans ?_
    refine Real.le_sqrt_of_sq_le ?_
    rw [k]; have := Q.hε; nlinarith [Q.hθ]
  have s3 : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have fin := D.overlap fo fT' (x := M Ωh) (j0 := ⟨(0, 0), le_rfl⟩) (c := -(√3 / 8)) (e := ovE R θ)
    ((hM3 _).trans (by rw [Ωhn]; norm_num))
    (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith) (fun p => by
      have y1 : ⟪w p, M Ωh⟫ = ⟪w p, M v⟫ + ⟪w p, M Ωh - M v⟫ := by rw [inner_sub_right]; ring
      have y2 : |⟪w p, M Ωh - M v⟫| ≤ 2 * √(3 * ((3 + 28 * R) * θ)) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        refine mul_le_mul (D.wle p) ((hM2 _ _).trans ?_) (norm_nonneg _) (by norm_num)
        exact Real.le_sqrt_of_sq_le tv2
      have y3 := st p
      rw [y1, add_sub_right_comm]
      exact (abs_add_le _ _).trans (add_le_add y3 y2)) small2
  have c2 : (-(√3 / 8)) ^ 2 = (3 / 64 : ℝ) := by
    rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [c2] at fin
  refine le_trans (le_of_eq ?_) fin
  congr 2
  refine sum_congr rfl fun j _ => ?_
  congr 1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ∫ V, Ω V * (probe g (n.co (i 0)) V * Ω V) ∂hp ν (Edge m) := ⟨_, rfl⟩
  rw [← hκ]
  have z : ⟪f j, M Ωh - κ • Ωh⟫ = ⟪f j, M Ωh⟫ := by
    rw [inner_sub_right, real_inner_smul_right, fΩ, mul_zero, sub_zero]
  rw [← z]
  refine (inner_ae (Ψe j) ?_).symm
  filter_upwards [Lp.coeFn_sub (M Ωh) (κ • Ωh), hM1 Ωh, Lp.coeFn_smul κ Ωh, Ωe] with U a b c d
  rw [a, Pi.sub_apply, b, c, Pi.smul_apply, d, smul_eq_mul]; ring

end P4
