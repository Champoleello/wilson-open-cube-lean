import P4Uniform.Band2
import P4Uniform.WThm
import P4Uniform.BandOut

/-!
# The band of rank six and the observable, for `β ≥ C m⁴`
-/

open MeasureTheory ENNReal Finset

namespace P4

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {m : ℕ} (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Multiplication by a function with values in `[0, 1]` is a contraction. -/
theorem mul_contr0 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Measurable f)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : ∃ M : Lp ℝ 2 μ → Lp ℝ 2 μ, (∀ φ, M φ =ᵐ[μ] fun x => f x * φ x) ∧
      (∀ φ ψ, ‖M φ - M ψ‖ ≤ ‖φ - ψ‖) ∧ ∀ φ, ‖M φ‖ ≤ ‖φ‖ := by
  have L : ∀ φ : Lp ℝ 2 μ, MemLp (fun x => f x * φ x) 2 μ := fun φ =>
    (Lp.memLp φ).mono (hf.aestronglyMeasurable.mul (Lp.memLp φ).1) (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (h x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h x).2)
  have key : ∀ χ ψ : Lp ℝ 2 μ, (∀ᵐ x ∂μ, |χ x| ≤ |ψ x|) → ‖χ‖ ≤ ‖ψ‖ := fun χ ψ hh => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hh] with x hx; exact hx
  have ab : ∀ x t, |f x * t| ≤ |t| := fun x t => by
    rw [abs_mul, abs_of_nonneg (h x).1]; exact mul_le_of_le_one_left (abs_nonneg _) (h x).2
  refine ⟨fun φ => (L φ).toLp _, fun φ => (L φ).coeFn_toLp, fun φ ψ => key _ _ ?_, fun φ => key _ _ ?_⟩
  · filter_upwards [Lp.coeFn_sub ((L φ).toLp _) ((L ψ).toLp _), (L φ).coeFn_toLp, (L ψ).coeFn_toLp,
      Lp.coeFn_sub φ ψ] with x a b c d
    rw [a, d, Pi.sub_apply, Pi.sub_apply, b, c, ← mul_sub]; exact ab x _
  · filter_upwards [(L φ).coeFn_toLp] with x a
    rw [a]; exact ab x _


/-- Cauchy-Schwarz on a small set, with a bounded factor. -/
theorem int_sq_ind {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} (mS : MeasurableSet S) {a F : X → ℝ}
    (ha : MemLp a 2 μ) (mF : Measurable F) (F1 : ∀ x, |F x| ≤ 1) : |∫ x in S, a x * F x ∂μ| ≤ √(μ S).toReal * √(∫ x, a x ^ 2 ∂μ) := by
  have F2 : MemLp (S.indicator F) 2 μ := (MemLp.of_bound mF.aestronglyMeasurable 1 (.of_forall F1)).indicator mS
  have h := cs_real ha F2
  have e : ∫ x in S, a x * F x ∂μ = ∫ x, a x * S.indicator F x ∂μ := by
    rw [← integral_indicator mS]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · dsimp only; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have b : ∫ x, S.indicator F x ^ 2 ∂μ ≤ (μ S).toReal := by
    have : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ S).toReal := by rw [integral_indicator mS]; simp [Measure.real]
    rw [← this]
    refine integral_mono F2.integrable_sq ((integrable_const 1).indicator mS) fun x => ?_
    by_cases hx : x ∈ S
    · dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (F1 x)
    · dsimp only; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; norm_num
  rw [e]
  refine abs_integral_le_integral_abs.trans (h.trans ?_)
  rw [mul_comm]
  gcongr

section out
variable {g : ℝ} (hc : 0 < cb g) {T : HW m ν →L[ℝ] HW m ν} {L : ℝ} (hLp : 0 < L)
  (aeT : ∀ f : HW m ν, T f =ᵐ[hp ν (Edge m)] fun U => (L)⁻¹ * ∫ V, kA ν g U V * f V ∂hp ν (Edge m))
include hc hLp aeT

theorem ae_L2 (f : HW m ν) : (L • T) f =ᵐ[hp ν (Edge m)]
    fun U => ∫ V, (KA ν m hc).k U V * f V ∂hp ν (Edge m) := by
  filter_upwards [aeT f, Lp.coeFn_smul (L) (T f)] with U x y
  rw [_root_.smul_apply, y, Pi.smul_apply, x, smul_eq_mul, mul_inv_cancel_left₀ hLp.ne']; rfl

/-- Eigenfunctions are eigenvectors. -/
theorem eig_vec2 {l : ℝ} {φ : (Edge m → SU2) → ℝ} (h : Eig m ν g l φ) : ∃ f : HW m ν,
    f =ᵐ[hp ν (Edge m)] φ ∧ f ≠ 0 ∧ T f = (l / L) • f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have L' := memLp_W ν (g := g) h1 h3
  have e := L'.coeFn_toLp
  refine ⟨L'.toLp φ, e, fun h0 => h4 ?_, Lp.ext ?_⟩
  · rw [h0] at e
    filter_upwards [e, Lp.coeFn_zero ℝ 2 (hp ν (Edge m))] with U a b
    rw [← a, b]; rfl
  · filter_upwards [aeT (L'.toLp φ), Lp.coeFn_smul (l / L) (L'.toLp φ), e, h5] with U a b c d
    rw [a, b, Pi.smul_apply, c, smul_eq_mul]
    have : ∫ V, kA ν g U V * (L'.toLp φ) V ∂hp ν (Edge m) = l * φ U := by
      rw [← d]
      refine Eq.trans (integral_congr_ae ?_) (kA_apply ν hc h1 h2 L' U)
      filter_upwards [e] with V hV; rw [hV]
    rw [this]; ring

/-- Eigenvectors with nonzero eigenvalue are eigenfunctions. -/
theorem vec_eig2 {t : ℝ} (ht : t ≠ 0) {f : HW m ν} (hf : f ≠ 0) (h : T f = t • f) :
    ∃ φ, Eig m ν g (L * t) φ ∧ f =ᵐ[hp ν (Edge m)] φ := by
  have hl : L * t ≠ 0 := mul_ne_zero hLp.ne' ht
  obtain ⟨φ, φc, φe, φT⟩ := (KA ν m hc).rep (hp ν (Edge m)) (ae_L2 ν hc hLp aeT) hl
    (f := f) (by rw [_root_.smul_apply, h, smul_smul])
  have inv : Gi φ := fun a U => by
    refine mul_left_cancel₀ hl ?_
    rw [← φT, ← φT]
    exact integral_congr_ae (.of_forall fun V => by
      change kA ν g (act a U) V * φ V = kA ν g U V * φ V; rw [kA_inv ν hc])
  have L' := memLp_cont (hp ν (Edge m)) φc
  refine ⟨φ, ⟨φc.measurable, inv, (nsq_W ν L' g).trans_lt ENNReal.ofReal_lt_top, fun h0 => hf ?_,
    .of_forall fun U => (kA_apply ν hc φc.measurable inv L' U).symm.trans (φT U)⟩, φe⟩
  refine Lp.ext ?_
  filter_upwards [h0, φe, Lp.coeFn_zero ℝ 2 (hp ν (Edge m))] with U a b c
  rw [b, a, c]; rfl

end out

/-- Gaussian overlaps of the multiplier on the region of moderate energy. -/
theorem w3_Fm (hm : 1 ≤ m) (n : NC m) {i : Fin 3 → Chord m} (hi : Function.Injective i) (p : PP3) {G : XX m → ℝ}
    (h1 : ∀ x, Qx n x ≤ 10000 * m ^ 3 → G x = w3 n i p x * Fm n.μ (i 0) x) (h0 : ∀ x, ¬ Qx n x ≤ 10000 * m ^ 3 → G x = 0) :
    |∫ x, G x ∂muN n - if p = ⟨(0, 0), le_rfl⟩ then -(√3 / 8) else 0| ≤ Real.exp (-(m : ℝ) ^ 3) := by
  haveI := prob_muN n; haveI := prob_nuN n
  have tl := tails hm n
  have mQ : MeasurableSet {x : XX m | Qx n x ≤ 10000 * m ^ 3} := measurableSet_le (measurable_Qx n) measurable_const
  have mF : Measurable (Fm n.μ (i 0)) := by unfold Fm; fun_prop
  have mw := (cont_w3 n i p).measurable
  have w2 := memLp_w3 n i p
  have F1 : ∀ x, |Fm n.μ (i 0) x| ≤ 1 := fun x => by
    have := gauss_mem fun c => qq (rr (n.μ (i 0))) * x (i 0, c)
    unfold Fm; rw [abs_of_pos this.1]; exact this.2
  have full : ∫ x, w3 n i p x * Fm n.μ (i 0) x ∂muN n = if p = ⟨(0, 0), le_rfl⟩ then -(√3 / 8) else 0 := by
    rw [int_mul_mu, ← W3_mult n.μ i n.pos hi p]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [w3_e0])
  have i1 : Integrable (fun x => w3 n i p x * Fm n.μ (i 0) x) (muN n) := (w2.integrable (by norm_num)).mul_bdd mF.aestronglyMeasurable (c := 1) (.of_forall fun x => F1 x)
  have eG : G = {x : XX m | Qx n x ≤ 10000 * m ^ 3}.indicator fun x => w3 n i p x * Fm n.μ (i 0) x := by
    funext x
    by_cases hx : Qx n x ≤ 10000 * m ^ 3
    · rw [h1 x hx, Set.indicator_of_mem (show x ∈ {x : XX m | Qx n x ≤ 10000 * m ^ 3} from hx)]
    · rw [h0 x hx, Set.indicator_of_notMem (show x ∉ {x : XX m | Qx n x ≤ 10000 * m ^ 3} from hx)]
  have sp := integral_add_compl mQ i1
  rw [← full, eG, integral_indicator mQ, ← sp, sub_add_cancel_left, abs_neg]
  have cs := int_sq_ind (μ := muN n) mQ.compl w2 mF F1
  refine cs.trans ?_
  have n2 : ∫ x, w3 n i p x ^ 2 ∂muN n = 1 := by
    have := w3_orth n i hi p p
    rw [if_pos rfl] at this; rw [← this]; exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  rw [n2, Real.sqrt_one, mul_one]
  have ma : Measurable fun s : S3p m => (fun j => s (.inl j) : XX m) := by fun_prop
  have me : (muN n) {x : XX m | Qx n x ≤ 10000 * m ^ 3}ᶜ ≤ (nuN n) (DD n (10000 * m ^ 3) (10000 * m ^ 3))ᶜ := by
    rw [← marg1 n, Measure.map_apply ma mQ.compl]
    exact measure_mono fun s hs hd => hs hd.1
  have me' := ENNReal.toReal_mono (measure_ne_top _ _) me
  have ε1 := tl.one; have ε0 := tl.pos
  refine le_trans (Real.sqrt_le_sqrt ?_) (tl.low.trans (by nlinarith))
  have : 0 ≤ ((nuN n) (DD n (10000 * m ^ 3) (10000 * m ^ 3))ᶜ).toReal := ENNReal.toReal_nonneg
  linarith

/-- Parameters of the band. -/
structure Par2 (r r' γ δ R θ : ℝ) : Prop where
  hγ : 0 < γ
  g1 : r' + γ ≤ r
  g2 : r + γ ≤ 1
  hr' : 1 / 2 ≤ r'
  hR : 1 - r' ≤ R * γ
  hδ : δ = θ * γ
  hθ : 0 < θ
  small : 100 * (1 + 4 * R) * R * θ ≤ 1

/-- **The band for fixed parameters.** -/
theorem band_w {g η ρ : ℝ} (hg : 0 < g) (hm : 1 ≤ m) {n : NC m} {i : Fin 3 → Chord m} (I : Md3 n i)
    {P : WPk ν n g (10000 * m ^ 3) (Real.exp (-(m : ℝ) ^ 3))} (W : WSp ν n i g η ρ P) {r' γ δ R θ : ℝ} (er : r' = ρ + η * (Kc / m))
    (Q : Par2 (rr (2 * s1sq m) ^ 2) r' γ δ R θ) (e1 : errW m g η ≤ δ) (e2 : Real.exp (-(m : ℝ) ^ 3) ≤ √θ) (e3 : 3 * √θ ≤ 1 / 100) :
    ∃ (l₀ : ℝ) (Ω : (Edge m → SU2) → ℝ) (l : Fin 6 → ℝ) (Ψ : Fin 6 → (Edge m → SU2) → ℝ),
      Eig m ν g l₀ Ω ∧ (∀ U, 0 < Ω U) ∧ ∫ U, Ω U ^ 2 ∂hp ν (Edge m) = 1 ∧
      (∀ t φ, Eig m ν g t φ → t ≤ l₀) ∧
      (∀ φ, Eig m ν g l₀ φ → ∃ c : ℝ, ∀ᵐ U ∂hp ν (Edge m), φ U = c * Ω U) ∧
      |l₀ / L0 n g - 1| ≤ δ ∧
      (∀ j, Eig m ν g (l j) (Ψ j) ∧ |l j / L0 n g - rr (2 * s1sq m) ^ 2| ≤ (1 + 4 * R) * δ) ∧
      (∀ j k, ∫ U, Ψ j U * Ψ k U ∂hp ν (Edge m) = if j = k then 1 else 0) ∧
      (∀ t φ, Eig m ν g t φ → r' + γ / 2 ≤ t / L0 n g → t / L0 n g ≤ 1 - γ / 2 →
        ∀ᵐ U ∂hp ν (Edge m), φ U = ∑ j, (∫ V, Ψ j V * φ V ∂hp ν (Edge m)) * Ψ j U) ∧
      |∑ j, (∫ U, Ψ j U * ((obs n g (10000 * m ^ 3) (Fm n.μ (i 0)) U - ∫ V, Ω V * (obs n g (10000 * m ^ 3) (Fm n.μ (i 0)) V * Ω V) ∂hp ν (Edge m))
          * Ω U) ∂hp ν (Edge m)) ^ 2 - 3 / 64|
        ≤ 24 * (3 * √(2 * ((1 + 4 * R) * θ)) + 6 * (3 * √θ)) + 12 * ((1 + 4 * R) * θ) := by
  classical
  have hc : 0 < cb g := cb_pos ν hg
  have hL := L0_pos n hg hc
  obtain ⟨L, eL⟩ : ∃ L, L = L0 n g := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = rr (2 * s1sq m) ^ 2 := ⟨_, rfl⟩
  have up := W.up; have low := W.low
  rw [← eL] at hL up low ⊢
  rw [← hr] at Q up low ⊢
  rw [← er] at up
  have hγ := Q.hγ; have g1 := Q.g1; have g2 := Q.g2; have r'2 := Q.hr'
  have d0 : 0 < δ := by rw [Q.hδ]; exact mul_pos Q.hθ hγ
  -- the operator
  obtain ⟨T0, c0, s0, ae0⟩ := (KA ν m hc).exists_T (hp ν (Edge m))
  obtain ⟨T, hT⟩ : ∃ T, T = L⁻¹ • T0 := ⟨_, rfl⟩
  have aeT : ∀ f : HW m ν, T f =ᵐ[hp ν (Edge m)] fun U => L⁻¹ * ∫ V, kA ν g U V * f V ∂hp ν (Edge m) := fun f => by
    rw [hT]
    filter_upwards [ae0 f, Lp.coeFn_smul L⁻¹ (T0 f)] with U x y
    rw [_root_.smul_apply, y, Pi.smul_apply, x, smul_eq_mul]; rfl
  have cT : IsCompactOperator T := by rw [hT]; exact c0.smul L⁻¹
  have sT : ∀ x y : HW m ν, ⟪T x, y⟫ = ⟪x, T y⟫ := fun x y => by
    rw [hT, _root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, s0]
  have vT : ∀ (t : ℝ) (f : HW m ν), t ≠ 0 → T f = t • f → f ∈ Vs m ν := fun t f ht h => by
    have : T f ∈ Vs m ν := by
      refine ⟨_, ?_, fun h U => ?_, aeT f⟩
      · exact (((KA ν m hc).cont_int (hp ν (Edge m)) f).const_mul _).measurable
      · simp only [kA_inv ν hc]
    rw [h] at this
    have := (Vs m ν).smul_mem t⁻¹ this
    rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
  have fT : ∀ f : HW m ν, ⟪T f, f⟫ = L⁻¹ * ∫ p, f p.1 * (KA ν m hc).k p.1 p.2 * f p.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m)) := fun f => by
    rw [hT, _root_.smul_apply, real_inner_smul_left, (KA ν m hc).form_eq (hp ν (Edge m)) ae0]
  have qT : ∀ (f : HW m ν) φ, f =ᵐ[hp ν (Edge m)] φ → Measurable φ → Gi φ → ⟪T f, f⟫ = L⁻¹ * (QW m ν g).q φ := fun f φ a mφ iφ => by
    rw [fT, q_A ν hc mφ iφ (memLp_ae a)]
    congr 1
    have q1 : ∀ᵐ p ∂(hp ν (Edge m)).prod (hp ν (Edge m)), f p.1 = φ p.1 := Measure.quasiMeasurePreserving_fst.ae a
    have q2 : ∀ᵐ p ∂(hp ν (Edge m)).prod (hp ν (Edge m)), f p.2 = φ p.2 := Measure.quasiMeasurePreserving_snd.ae a
    refine integral_congr_ae ?_
    filter_upwards [q1, q2] with p a b
    rw [a, b]
  -- test vectors
  obtain ⟨G, mG, iG, zG, G2, TG⟩ := P.test (i := i) 1 0
  have l1 : ∀ x, lw7 n i 1 0 x = 1 := fun x => by unfold lw7; simp
  choose H mH iH zH H2 TH using fun p => P.test (i := i) 0 (Pi.single p 1)
  have l3 : ∀ p x, lw7 n i 0 (Pi.single p 1) x = w3 n i p x := fun p x => by unfold lw7; simp [Pi.single_apply, ite_mul]
  obtain ⟨v, hv⟩ : ∃ v : HW m ν, v = G2.toLp G := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : PP3 → HW m ν, w = fun p => (H2 p).toLp (H p) := ⟨_, rfl⟩
  have ve : v =ᵐ[hp ν (Edge m)] G := by rw [hv]; exact G2.coeFn_toLp
  have we : ∀ p, w p =ᵐ[hp ν (Edge m)] H p := fun p => by rw [hw]; exact (H2 p).coeFn_toLp
  -- combinations
  have cbn : ∀ (c : ℝ) (b : PP3 → ℝ), ⟪T (c • v + ∑ j, b j • w j), c • v + ∑ j, b j • w j⟫ ≥ c ^ 2 + r * ∑ j, b j ^ 2 - δ * (c ^ 2 + ∑ j, b j ^ 2) ∧
      ‖c • v + ∑ j, b j • w j‖ ^ 2 ≤ c ^ 2 + ∑ j, b j ^ 2 := fun c b => by
    obtain ⟨φ, hφ⟩ : ∃ φ : (Edge m → SU2) → ℝ, φ = fun U => c * G U + ∑ j, b j * H j U := ⟨_, rfl⟩
    have a : (c • v + ∑ j, b j • w j : HW m ν) =ᵐ[hp ν (Edge m)] φ := by
      have h1 : ∀ᵐ U ∂hp ν (Edge m), ∀ j, (b j • w j : HW m ν) U = b j * H j U := ae_all_iff.2 fun j => by
        filter_upwards [Lp.coeFn_smul (b j) (w j), we j] with U x y
        rw [x, Pi.smul_apply, y, smul_eq_mul]
      filter_upwards [Lp.coeFn_add (c • v) (∑ j, b j • w j), Lp.coeFn_smul c v, ve, Lp.coeFn_finsetSum (univ : Finset PP3) fun j => b j • w j, h1] with U x y z t s
      rw [x, Pi.add_apply, y, Pi.smul_apply, z, t, Finset.sum_apply, hφ, smul_eq_mul]
      congr 1; exact sum_congr rfl fun j _ => s j
    have mφ : Measurable φ := by
      rw [hφ]; exact (mG.const_mul c).add (Finset.measurable_sum _ fun j _ => (mH j).const_mul (b j))
    have iφ : Gi φ := fun h U => by rw [hφ]; beta_reduce; rw [iG]; simp only [iH]
    have zφ : ∀ U, U ∉ SA g (10000 * m ^ 3) → φ U = 0 := fun U hU => by rw [hφ]; beta_reduce; rw [zG U hU]; simp [zH _ U hU]
    have Tφ : ∀ x, Qx n x ≤ 10000 * m ^ 3 → P.T φ x = lw7 n i c b x := fun x hx => by
      have : ∀ s : Finset PP3, P.T (fun U => c * G U + ∑ j ∈ s, b j * H j U) x = c * P.T G x + ∑ j ∈ s, b j * P.T (H j) x := fun s => by
        induction s using Finset.induction_on with
        | empty =>
          have := P.Tlin c 0 G G x
          simp only [sum_empty, add_zero]
          simpa using this
        | insert a s ha ih =>
          have e := P.Tlin 1 (b a) (fun U => c * G U + ∑ j ∈ s, b j * H j U) (H a) x
          have e2 : (fun U => c * G U + ∑ j ∈ insert a s, b j * H j U) = fun U => 1 * (c * G U + ∑ j ∈ s, b j * H j U) + b a * H a U := by
            funext U; rw [sum_insert ha]; ring
          rw [e2, e, ih, sum_insert ha]; ring
      rw [hφ, this, TG x hx, l1]
      unfold lw7
      rw [mul_one]; congr 1
      exact sum_congr rfl fun j _ => by rw [TH j x hx, l3]
    obtain ⟨a1, a2⟩ := low c b φ mφ iφ zφ (memLp_ae a) Tφ
    refine ⟨?_, by rw [norm_ae a]; exact a2⟩
    rw [qT _ φ a mφ iφ, ge_iff_le, le_inv_mul_iff₀ hL]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hL.le) a1
    have := mul_le_mul_of_nonneg_right e1 (show 0 ≤ c ^ 2 + ∑ j, b j ^ 2 by positivity)
    linarith
  -- projections of invariant functions
  have prj : ∀ (f : HW m ν) φ, f =ᵐ[hp ν (Edge m)] φ → Measurable φ → Gi φ →
      ⟪v, f⟫ = ∫ x, P.T ((SA g (10000 * m ^ 3)).indicator φ) x ∂muN n ∧ ∀ p, ⟪w p, f⟫ = ∫ x, w3 n i p x * P.T ((SA g (10000 * m ^ 3)).indicator φ) x ∂muN n := fun f φ a mφ iφ => by
    have F2 := memLp_ae a
    constructor
    · rw [real_inner_comm, inner_ae a ve, P.inn mφ iφ F2 mG iG zG G2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      by_cases hx : Qx n x ≤ 10000 * m ^ 3
      · rw [TG x hx, l1, mul_one]
      · rw [P.T0 _ x hx, zero_mul]
    · intro p
      rw [real_inner_comm, inner_ae a (we p), P.inn mφ iφ F2 (mH p) (iH p) (zH p) (H2 p)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      by_cases hx : Qx n x ≤ 10000 * m ^ 3
      · rw [TH p x hx, l3, mul_comm]
      · rw [P.T0 _ x hx, zero_mul, mul_zero]
  have quad : ∀ f ∈ Vs m ν, ⟪v, f⟫ ^ 2 + ∑ j, ⟪w j, f⟫ ^ 2 ≤ ‖f‖ ^ 2 ∧
      ⟪T f, f⟫ ≤ (r' + δ) * ‖f‖ ^ 2 + (1 - r') * ⟪v, f⟫ ^ 2 + (r - r') * ∑ j, ⟪w j, f⟫ ^ 2 := by
    rintro f ⟨φ, mφ, iφ, a⟩
    obtain ⟨p1, p2⟩ := prj f φ a mφ iφ
    obtain ⟨u1, u2⟩ := up φ mφ iφ (memLp_ae a)
    simp only [← p1, ← p2, ← norm_ae a] at u1 u2
    refine ⟨by linarith, ?_⟩
    rw [qT f φ a mφ iφ, inv_mul_le_iff₀ hL]
    refine u1.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    have := mul_le_mul_of_nonneg_right e1 (sq_nonneg ‖f‖)
    linarith
  -- the top vector
  obtain ⟨Ω, l₀, -, Ωc, Ωp, Ωn, -, -, ΩT, b1, -, un, -⟩ := (KA ν m hc).perron (hp ν (Edge m))
  have ΩL := memLp_cont (hp ν (Edge m)) Ωc
  have Ωe := ΩL.coeFn_toLp
  obtain ⟨Ωh, hΩh⟩ : ∃ u : HW m ν, u = ΩL.toLp Ω := ⟨_, rfl⟩
  rw [← hΩh] at Ωe
  have Ωhn : ‖Ωh‖ = 1 := norm_one_of (by rw [norm_ae Ωe, Ωn])
  have upT : ∀ f : HW m ν, ⟪T f, f⟫ ≤ l₀ / L * ‖f‖ ^ 2 := fun f => by
    rw [fT, inv_mul_le_iff₀ hL, norm_ae (Filter.EventuallyEq.refl _ (f : (Edge m → SU2) → ℝ))]
    refine (b1 f (Lp.memLp f)).trans (le_of_eq ?_)
    field_simp
  have TΩ : T Ωh = (l₀ / L) • Ωh := by
    refine Lp.ext ?_
    filter_upwards [aeT Ωh, Lp.coeFn_smul (l₀ / L) Ωh, Ωe] with U a b c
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
  have ov0 : 0 ≤ ⟪v, Ωh⟫ := by
    rw [(prj Ωh Ω Ωe Ωc.measurable Ωi).1]
    exact integral_nonneg fun x => P.Tpos _ (fun U => Set.indicator_nonneg (fun U _ => (Ωp U).le) U) x
  have D : Bd2 T (· ∈ Vs m ν) v w Ωh (l₀ / L) r r' γ δ R θ :=
    ⟨sT, cT, vT, card_PP3', fun c b => (cbn c b).2, fun c b => (cbn c b).1, fun f hf => (quad f hf).1, fun f hf => (quad f hf).2, Ωhn, TΩ, upT, ov0,
      hγ, g1, g2, r'2, Q.hR, Q.hδ, Q.hθ, Q.small⟩
  obtain ⟨tv1, tv2⟩ := D.topv
  obtain ⟨f, l, fo, fT', frk⟩ := D.rank
  have Dg := D.Dg; have dD := D.dD
  have lne : ∀ j, l j ≠ 0 := fun j => by have := (abs_le.1 (fT' j).2.1).1; linarith
  have fne : ∀ j, f j ≠ 0 := fun j => norm_pos_iff.1 (by rw [fo.1 j]; exact one_pos)
  choose Ψ ΨE Ψe using fun j => vec_eig2 ν hc hL aeT (lne j) (fne j) (fT' j).1
  have fΩ : ∀ j, ⟪f j, Ωh⟫ = 0 := fun j => (fT' j).2.2
  refine ⟨l₀, Ω, fun j => L * l j, Ψ, ⟨Ωc.measurable, Ωi, (nsq_W ν ΩL g).trans_lt ENNReal.ofReal_lt_top,
    fun h => ?_, .of_forall fun U => (kA_apply ν hc Ωc.measurable Ωi ΩL U).symm.trans (ΩT U)⟩, Ωp, Ωn,
    fun t φ h => ?_, fun φ h => ?_, tv1, fun j => ⟨ΨE j, ?_⟩, fun j k => ?_, fun t φ h h1 h2 => ?_, ?_⟩
  · obtain ⟨U, hU⟩ := h.exists; exact (Ωp U).ne' hU
  · obtain ⟨u, -, u0, uT⟩ := eig_vec2 ν hc hL aeT h
    have := upT u
    rw [uT, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have p : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 u0) 2
    exact (div_le_div_iff_of_pos_right hL).1 (le_of_mul_le_mul_right this p)
  · obtain ⟨h1, h2, h3, -, h5⟩ := h
    have L2 := memLp_W ν (g := g) h1 h3
    refine ⟨_, un φ L2 ?_⟩
    filter_upwards [h5] with U hU
    rw [← hU]; exact kA_apply ν hc h1 h2 L2 U
  · rw [mul_div_cancel_left₀ _ hL.ne']; exact (fT' j).2.1
  · rw [← inner_ae (Ψe j) (Ψe k)]
    exact orthonormal_iff_ite.1 fo j k
  · obtain ⟨u, ue, -, uT⟩ := eig_vec2 ν hc hL aeT h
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
  -- the observable
  have mF : Measurable (Fm n.μ (i 0)) := by unfold Fm; fun_prop
  obtain ⟨o1, o2, o3, o4⟩ := P.mult (Fm n.μ (i 0)) mF (Fm_inv n.μ (i 0)) fun x => by
    have := gauss_mem fun c => qq (rr (n.μ (i 0))) * x (i 0, c)
    exact ⟨this.1.le, this.2⟩
  obtain ⟨F, hF⟩ : ∃ F, F = obs n g (10000 * m ^ 3) (Fm n.μ (i 0)) := ⟨_, rfl⟩
  rw [← hF] at o1 o2 o3 o4 ⊢
  obtain ⟨M, hM1, hM2, hM3⟩ := mul_contr0 (μ := hp ν (Edge m)) o1 o3
  have st : ∀ p, |⟪w p, M v⟫ - if p = ⟨(0, 0), le_rfl⟩ then -(√3 / 8) else 0| ≤ √θ := fun p => by
    have Mv : M v =ᵐ[hp ν (Edge m)] fun U => F U * G U := by
      filter_upwards [hM1 v, ve] with U a b; rw [a, b]
    have z : ∀ U, U ∉ SA g (10000 * m ^ 3) → (fun U => F U * G U) U = 0 := fun U hU => by beta_reduce; rw [zG U hU, mul_zero]
    have ind : (SA g (10000 * m ^ 3)).indicator (H p) = H p := Set.indicator_eq_self.2 fun U hU => by_contra fun h => hU (zH p U h)
    have mFG : Measurable fun U => F U * G U := o1.mul mG
    rw [inner_ae (we p) Mv, P.inn (mH p) (iH p) (H2 p) mFG (fun h U => by rw [o2, iG]) z (memLp_ae Mv), ind]
    refine (w3_Fm hm n I.inj p (fun x hx => ?_) (fun x hx => ?_)).trans e2
    · rw [TH p x hx, l3, o4, TG x hx, l1, mul_one]
    · rw [P.T0 _ x hx, zero_mul]
  have s3 : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have tv3 : ‖Ωh - v‖ ≤ 2 * √θ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt Q.hθ.le]; linarith
  have fin := D.overlap fo fT' (x := M Ωh) (j0 := ⟨(0, 0), le_rfl⟩) (c := -(√3 / 8)) (e := 3 * √θ)
    ((hM3 _).trans (by rw [Ωhn]; norm_num))
    (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith) (fun p => by
      have y1 : ⟪w p, M Ωh⟫ = ⟪w p, M v⟫ + ⟪w p, M Ωh - M v⟫ := by rw [inner_sub_right]; ring
      have w1 : ‖w p‖ ≤ 1 := by have := D.wle p; nlinarith [norm_nonneg (w p)]
      have y2 : |⟪w p, M Ωh - M v⟫| ≤ 1 * (2 * √θ) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul w1 ((hM2 _ _).trans tv3) (norm_nonneg _) zero_le_one)
      have y3 := st p
      rw [y1, add_sub_right_comm]
      exact (abs_add_le _ _).trans (by linarith)) e3
  have c2 : (-(√3 / 8)) ^ 2 = (3 / 64 : ℝ) := by
    rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [c2] at fin
  refine le_trans (le_of_eq ?_) fin
  congr 2
  refine sum_congr rfl fun j _ => ?_
  congr 1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ∫ V, Ω V * (F V * Ω V) ∂hp ν (Edge m) := ⟨_, rfl⟩
  rw [← hκ]
  have z : ⟪f j, M Ωh - κ • Ωh⟫ = ⟪f j, M Ωh⟫ := by
    rw [inner_sub_right, real_inner_smul_right, fΩ, mul_zero, sub_zero]
  rw [← z]
  refine (inner_ae (Ψe j) ?_).symm
  filter_upwards [Lp.coeFn_sub (M Ωh) (κ • Ωh), hM1 Ωh, Lp.coeFn_smul κ Ωh, Ωe] with U a b c d
  rw [a, Pi.sub_apply, b, c, Pi.smul_apply, d, smul_eq_mul]; ring

end P4
