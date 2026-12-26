import P4Uniform.WSp
import P4Uniform.LowMode

/-!
# Theorem 2: the gap with a second-order error for `β ≥ C m⁴`
-/

open Finset MeasureTheory ENNReal

namespace P4
variable {m : ℕ} {g : ℝ}

section levels
variable {R ε η ρ : ℝ} {ν : Measure SU2} [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {n : NC m} {i : Fin 3 → Chord m}

/-- Inner products after the transfer. -/
theorem WPk.inn (P : WPk ν n g R ε) {φ ψ : (Edge m → SU2) → ℝ} (mφ : Measurable φ) (iφ : ∀ h U, φ (act h U) = φ U) (h2 : MemLp φ 2 (hp ν (Edge m)))
    (mψ : Measurable ψ) (iψ : ∀ h U, ψ (act h U) = ψ U) (zψ : ∀ U, U ∉ SA g R → ψ U = 0) (h2ψ : MemLp ψ 2 (hp ν (Edge m))) :
    ∫ U, φ U * ψ U ∂hp ν (Edge m) = ∫ x, P.T ((SA g R).indicator φ) x * P.T ψ x ∂muN n := by
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = (SA g R).indicator φ := ⟨_, rfl⟩
  have e : ∀ U, φ U * ψ U = χ U * ψ U := fun U => by
    rw [hχ]
    by_cases hU : U ∈ SA g R
    · rw [Set.indicator_of_mem hU]
    · rw [zψ U hU]; ring
  simp only [e]
  rw [← hχ]
  have mχ : Measurable χ := by rw [hχ]; exact mφ.indicator P.mS
  have iχ : ∀ h U, χ (act h U) = χ U := fun h U => by
    rw [hχ]
    by_cases hU : U ∈ SA g R
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((SA_act h U).2 hU), iφ]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem fun h' => hU ((SA_act h U).1 h')]
  have h2χ : MemLp χ 2 (hp ν (Edge m)) := by rw [hχ]; exact h2.indicator P.mS
  have zχ : ∀ U, U ∉ SA g R → χ U = 0 := fun U hU => by rw [hχ, Set.indicator_of_notMem hU]
  obtain ⟨a1, a2⟩ := P.iso χ mχ iχ zχ h2χ
  obtain ⟨b1, b2⟩ := P.iso ψ mψ iψ zψ h2ψ
  have s2 : MemLp (fun U => 1 * χ U + 1 * ψ U) 2 (hp ν (Edge m)) := (h2χ.const_mul 1).add (h2ψ.const_mul 1)
  obtain ⟨-, c2⟩ := P.iso (fun U => 1 * χ U + 1 * ψ U) ((mχ.const_mul 1).add (mψ.const_mul 1)) (fun h U => by rw [iχ, iψ])
    (fun U hU => by rw [zχ U hU, zψ U hU]; ring) s2
  simp only [P.Tlin] at c2
  have pol : ∀ {X : Type} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ}, MemLp a 2 μ → MemLp b 2 μ →
      ∫ x, (1 * a x + 1 * b x) ^ 2 ∂μ = ∫ x, a x ^ 2 ∂μ + 2 * ∫ x, a x * b x ∂μ + ∫ x, b x ^ 2 ∂μ := fun {X} _ {μ a b} ha hb => by
    have i1 : Integrable (fun x => a x ^ 2) μ := ha.integrable_sq
    have i2 : Integrable (fun x => 2 * (a x * b x)) μ := (ha.integrable_mul hb).const_mul 2
    have i3 : Integrable (fun x => b x ^ 2) μ := hb.integrable_sq
    have i12 : Integrable (fun x => a x ^ 2 + 2 * (a x * b x)) μ := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  rw [pol h2χ h2ψ, pol a1 b1, a2, b2] at c2
  linarith

/-- Test functions. -/
theorem WPk.test (P : WPk ν n g R ε) (c : ℝ) (b : PP3 → ℝ) : ∃ φ, Measurable φ ∧ (∀ h U, φ (act h U) = φ U) ∧ (∀ U, U ∉ SA g R → φ U = 0) ∧
    MemLp φ 2 (hp ν (Edge m)) ∧ ∀ x, Qx n x ≤ R → P.T φ x = lw7 n i c b x :=
  P.lift _ (cont_lw7 n i c b).measurable (lw7_inv n i c b) (memLp_lw7 n i c b)

/-- **The two levels.** -/
theorem levels (hg : 0 < g) {P : WPk ν n g (10000 * m ^ 3) (Real.exp (-(m : ℝ) ^ 3))} (W : WSp ν n i g η ρ P)
    (hr : ρ + η * (Kc / m) ≤ rr (2 * s1sq m) ^ 2) (r1 : rr (2 * s1sq m) ^ 2 ≤ 1) (r0 : 0 ≤ ρ + η * (Kc / m)) (e0 : 0 ≤ errW m g η) :
    L0 n g * (1 - errW m g η) ≤ (QW m ν g).top ∧ (QW m ν g).top ≤ L0 n g * (1 + errW m g η) ∧
    L0 n g * (rr (2 * s1sq m) ^ 2 - errW m g η) ≤ (QW m ν g).sec ∧ (QW m ν g).sec ≤ L0 n g * (rr (2 * s1sq m) ^ 2 + errW m g η) := by
  obtain ⟨e, he⟩ : ∃ e, e = errW m g η := ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r, r = rr (2 * s1sq m) ^ 2 := ⟨_, rfl⟩
  have L := L0_pos n hg (cb_pos ν hg)
  have r00 : 0 ≤ r := by rw [hr']; positivity
  have up := W.up; have low := W.low
  rw [← he] at up low e0 ⊢
  rw [← hr'] at up low hr r1 ⊢
  have adm : ∀ f, (QW m ν g).adm f → (QW m ν g).nsq f ≤ 1 → MemLp f 2 (hp ν (Edge m)) ∧ ∫ U, f U ^ 2 ∂hp ν (Edge m) ≤ 1 := by
    intro f hf hn
    have h2 := memLp_W ν hf.1 (lt_of_le_of_lt hn ENNReal.one_lt_top)
    refine ⟨h2, ?_⟩
    rw [nsq_W ν h2] at hn
    simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).1 hn
  have bT : ∀ f, (QW m ν g).adm f → (QW m ν g).nsq f ≤ 1 → (QW m ν g).q f ≤ L0 n g * (1 + e) := fun f hf hn => by
    obtain ⟨h2, h1⟩ := adm f hf hn
    obtain ⟨a, b⟩ := up f hf.1 hf.2 h2
    refine a.trans (mul_le_mul_of_nonneg_left ?_ L.le)
    obtain ⟨N, hN⟩ : ∃ N, N = ∫ U, f U ^ 2 ∂hp ν (Edge m) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ p, (∫ x, w3 n i p x * P.T ((SA g (10000 * m ^ 3)).indicator f) x ∂muN n) ^ 2 := ⟨_, rfl⟩
    have S0 : 0 ≤ S := by rw [hS]; positivity
    rw [← hN, ← hS] at b ⊢; rw [← hN] at h1
    have := mul_le_mul_of_nonneg_right (hr.trans r1) b
    have := mul_le_mul_of_nonneg_right r1 S0
    have := mul_le_mul_of_nonneg_left h1 e0
    linarith
  have norm1 : ∀ φ : (Edge m → SU2) → ℝ, MemLp φ 2 (hp ν (Edge m)) → ∫ U, φ U ^ 2 ∂hp ν (Edge m) ≤ 1 → (QW m ν g).nsq φ ≤ 1 := fun φ h2 h => by
    rw [nsq_W ν h2]; exact ENNReal.ofReal_le_one.2 h
  obtain ⟨G, mG, iG, zG, G2, TG⟩ := P.test (i := i) 1 0
  have l1 : ∀ x, lw7 n i 1 0 x = 1 := fun x => by unfold lw7; simp
  refine ⟨?_, csInf_le ⟨0, fun _ h => h.1⟩ ⟨by positivity, bT⟩, ?_, ?_⟩
  · obtain ⟨a, b⟩ := low 1 0 G mG iG zG G2 TG
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero, add_zero, one_pow, mul_one] at a b
    refine le_csInf ⟨_, by positivity, bT⟩ fun c hc => a.trans ?_
    exact hc.2 G ⟨mG, iG⟩ (norm1 G G2 b)
  · obtain ⟨p0⟩ : Nonempty PP3 := Fintype.card_pos_iff.1 (by rw [card_PP3]; norm_num)
    have secmem : ∃ ω, (QW m ν g).adm ω ∧ (QW m ν g).nsq ω < ⊤ ∧ (QW m ν g).Bd ω (L0 n g * (1 + e)) :=
      ⟨G, ⟨mG, iG⟩, by rw [nsq_W ν G2]; exact ENNReal.ofReal_lt_top, by positivity, fun f hf hn _ => bT f hf hn⟩
    refine le_csInf ⟨_, secmem⟩ fun c hc => ?_
    obtain ⟨ω, hω, hn, hB⟩ := hc
    have W2 := memLp_W ν hω.1 hn
    obtain ⟨H, mH, iH, zH, H2, TH⟩ := P.test (i := i) 0 (Pi.single p0 1)
    have comb : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
        a * (∫ U, G U * ω U ∂hp ν (Edge m)) + b * (∫ U, H U * ω U ∂hp ν (Edge m)) = 0 → L0 n g * (r - e) ≤ c := by
      intro a b hab ho
      have f2 : MemLp (fun U => a * G U + b * H U) 2 (hp ν (Edge m)) := (G2.const_mul a).add (H2.const_mul b)
      have Tq : ∀ x, Qx n x ≤ 10000 * m ^ 3 → P.T (fun U => a * G U + b * H U) x = lw7 n i a (Pi.single p0 b) x := fun x hx => by
        rw [P.Tlin, TG x hx, TH x hx, l1]; unfold lw7
        simp [Pi.single_apply, ite_mul]
      have mF : Measurable fun U => a * G U + b * H U := (mG.const_mul a).add (mH.const_mul b)
      have iF : ∀ h U, (fun U => a * G U + b * H U) (act h U) = (fun U => a * G U + b * H U) U := fun h U => by beta_reduce; rw [iG, iH]
      obtain ⟨q1, q2⟩ := low a (Pi.single p0 b) (fun U => a * G U + b * H U) mF iF (fun U hU => by beta_reduce; rw [zG U hU, zH U hU]; ring) f2 Tq
      have s : ∑ p, (Pi.single p0 b : PP3 → ℝ) p ^ 2 = b ^ 2 := by simp [Pi.single_apply, ite_pow]
      rw [s, hab] at q1 q2
      have := hB.2 (fun U => a * G U + b * H U) ⟨mF, iF⟩ (norm1 _ f2 q2) (by
        change ∫ U, (a * G U + b * H U) * ω U ∂hp ν (Edge m) = 0
        have j1 : Integrable (fun U => G U * ω U) (hp ν (Edge m)) := G2.integrable_mul W2
        have j2 : Integrable (fun U => H U * ω U) (hp ν (Edge m)) := H2.integrable_mul W2
        rw [← ho, ← integral_const_mul, ← integral_const_mul, ← integral_add (j1.const_mul a) (j2.const_mul b)]
        exact integral_congr_ae (.of_forall fun U => by dsimp only; ring))
      refine le_trans (mul_le_mul_of_nonneg_left ?_ L.le) (q1.trans this)
      nlinarith [sq_nonneg a, mul_nonneg (sub_nonneg.2 r1) (sq_nonneg a)]
    obtain ⟨x, hx⟩ : ∃ x, x = ∫ U, G U * ω U ∂hp ν (Edge m) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = ∫ U, H U * ω U ∂hp ν (Edge m) := ⟨_, rfl⟩
    rw [← hx, ← hy] at comb
    by_cases h0 : x ^ 2 + y ^ 2 = 0
    · have : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact comb 1 0 (by norm_num) (by rw [this]; ring)
    · have hp0 : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hr := Real.sqrt_pos.2 hp0
      have hr2 := Real.sq_sqrt hp0.le
      refine comb (-y / √(x ^ 2 + y ^ 2)) (x / √(x ^ 2 + y ^ 2)) ?_ ?_
      · rw [div_pow, div_pow, hr2]; field_simp; ring
      · field_simp; ring
  · refine csInf_le ⟨0, fun _ h => by obtain ⟨_, _, _, h, _⟩ := h; exact h⟩
      ⟨G, ⟨mG, iG⟩, by rw [nsq_W ν G2]; exact ENNReal.ofReal_lt_top, by positivity, fun f hf hn ho => ?_⟩
    obtain ⟨h2, h1⟩ := adm f hf hn
    obtain ⟨a, b⟩ := up f hf.1 hf.2 h2
    have z : ∫ x, P.T ((SA g (10000 * m ^ 3)).indicator f) x ∂muN n = 0 := by
      change ∫ U, f U * G U ∂hp ν (Edge m) = 0 at ho
      rw [P.inn hf.1 hf.2 h2 mG iG zG G2] at ho
      rw [← ho]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      by_cases hx : Qx n x ≤ 10000 * m ^ 3
      · rw [TG x hx, l1, mul_one]
      · rw [P.T0 _ x hx, zero_mul]
    rw [z] at a b
    refine a.trans (mul_le_mul_of_nonneg_left ?_ L.le)
    obtain ⟨N, hN⟩ : ∃ N, N = ∫ U, f U ^ 2 ∂hp ν (Edge m) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ p, (∫ x, w3 n i p x * P.T ((SA g (10000 * m ^ 3)).indicator f) x ∂muN n) ^ 2 := ⟨_, rfl⟩
    rw [← hN, ← hS] at b ⊢; rw [← hN] at h1
    have := mul_le_mul_of_nonneg_right hr b
    have := mul_le_mul_of_nonneg_left h1 r00
    have := mul_le_mul_of_nonneg_left h1 e0
    linarith

end levels

/-- Logarithm of the ratio. -/
theorem log_levels {L r e t s : ℝ} (hL : 0 < L) (r0 : 1 / 2 ≤ r) (r1 : r ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 8)
    (t1 : L * (1 - e) ≤ t) (t2 : t ≤ L * (1 + e)) (s1 : L * (r - e) ≤ s) (s2 : s ≤ L * (r + e)) :
    0 < s ∧ |Real.log (t / s) + Real.log r| ≤ 8 * e := by
  have sp : 0 < s := lt_of_lt_of_le (mul_pos hL (by linarith)) s1
  have tp : 0 < t := lt_of_lt_of_le (mul_pos hL (by linarith)) t1
  refine ⟨sp, ?_⟩
  have rp : 0 < r := by linarith
  have e2 : Real.log (t / s) + Real.log r = Real.log (t * r / s) := by
    rw [← Real.log_mul (by positivity) rp.ne']; congr 1; field_simp
  have qp : 0 < t * r / s := by positivity
  have u : Real.log (t * r / s) ≤ t * r / s - 1 := Real.log_le_sub_one_of_pos qp
  have l := Real.one_sub_inv_le_log_of_pos qp
  rw [e2, abs_le]
  constructor
  · refine le_trans ?_ l
    rw [inv_div]
    have : s / (t * r) ≤ 1 + 8 * e := by
      rw [div_le_iff₀ (by positivity)]
      have a : L * (1 - e) * r ≤ t * r := mul_le_mul_of_nonneg_right t1 rp.le
      have b : (r + e) ≤ (1 + 8 * e) * ((1 - e) * r) := by nlinarith [mul_nonneg e0 rp.le, mul_nonneg e0 e0, mul_nonneg (mul_nonneg e0 rp.le) (sub_nonneg.2 e1)]
      have c := mul_le_mul_of_nonneg_left b hL.le
      have d := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + 8 * e by linarith)
      linarith
    linarith
  · refine u.trans ?_
    have : t * r / s ≤ 1 + 8 * e := by
      rw [div_le_iff₀ sp]
      have a : t * r ≤ L * (1 + e) * r := mul_le_mul_of_nonneg_right t2 rp.le
      have b : (1 + e) * r ≤ (1 + 8 * e) * (r - e) := by nlinarith [mul_nonneg e0 rp.le, mul_nonneg e0 e0, mul_nonneg e0 (sub_nonneg.2 r0), mul_nonneg e0 (sub_nonneg.2 e1)]
      have c := mul_le_mul_of_nonneg_left b hL.le
      have d := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 1 + 8 * e by linarith)
      linarith
    linarith

theorem log_rr : Real.log (rr (2 * s1sq m) ^ 2) = -(4 * Real.arsinh (√2 * Real.sin (Real.pi / (2 * (m + 1))))) := by
  have hs : 0 ≤ Real.sin (Real.pi / (2 * (m + 1))) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e : √(2 * s1sq m) / 2 = √2 * Real.sin (Real.pi / (2 * (m + 1))) := by
    rw [s1sq_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
  unfold rr
  rw [e, ← Real.exp_nat_mul, Real.log_exp]; push_cast; ring

/-- Modes exist. -/
theorem exists_md3 (hm : 1 ≤ m) : ∃ (n : NC m) (i : Fin 3 → Chord m), Md3 n i := by
  obtain ⟨A, μ, i, h1, h2, h3, h4, h5, h6⟩ := normal_modes3 hm
  exact ⟨⟨A, μ, h1, h2, fun c => lt_of_lt_of_le (by have := s1sq_pos hm; positivity) (h3 c)⟩, i, ⟨h5, h3, h4, h6⟩⟩

theorem Kc_pos : 0 < Kc := by have := cN_pos; have := cS_pos; unfold Kc; positivity

/-- **Theorem 2.** There are `c, C, C* > 0` and `m₀` such that for `m ≥ m₀` and `β ≥ C* m⁴` the Wilson transfer on
gauge-invariant functions has two largest eigenvalues `λ₀ > λ₁ > 0`, `λ₀` simple with a positive eigenfunction, every other
eigenvalue at most `λ₁`, and `|log(λ₀/λ₁) - 2ω*| ≤ C (m³/β + e^{-cV})`, `log(λ₀/λ₁) ≥ c/m`, where
`2ω* = 4 arsinh(√2 sin(π/(2(m+1))))` and `V = (m+1)³`. -/
theorem second_order : ∃ c C Cs : ℝ, 0 < c ∧ 0 < C ∧ 0 < Cs ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, Cs * (m : ℝ) ^ 4 ≤ β →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν],
    ∃ l₀ l₁ : ℝ, 0 < l₁ ∧ l₁ < l₀ ∧
      (∃ Ω, Eig m ν (√β)⁻¹ l₀ Ω ∧ (∀ U, 0 < Ω U) ∧
        ∀ φ, Eig m ν (√β)⁻¹ l₀ φ → ∃ c : ℝ, ∀ᵐ U ∂Measure.pi (fun _ : Edge m => ν), φ U = c * Ω U) ∧
      (∃ Ψ, Eig m ν (√β)⁻¹ l₁ Ψ) ∧
      (∀ l φ, Eig m ν (√β)⁻¹ l φ → l = l₀ ∨ l ≤ l₁) ∧
      |Real.log (l₀ / l₁) - 4 * Real.arsinh (√2 * Real.sin (Real.pi / (2 * (m + 1))))|
        ≤ C * ((m : ℝ) ^ 3 / β + Real.exp (-(c * ((m : ℝ) + 1) ^ 3))) ∧
      c / m ≤ Real.log (l₀ / l₁) := by
  have K0 := Kc_pos
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (2 / 5 / Kc) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have ηK : η * Kc ≤ 2 / 5 := by
    have : η ≤ 2 / 5 / Kc := by rw [hη]; exact min_le_right _ _
    rwa [le_div_iff₀ K0] at this
  obtain ⟨α, α0, M, M1, H⟩ := wil η η0 η1
  obtain ⟨M2, hM2⟩ := exists_nat_ge (64 * Kc)
  obtain ⟨α', hα'⟩ : ∃ α', α' = min α (η / (64 * Kc)) := ⟨_, rfl⟩
  have α0' : 0 < α' := by rw [hα']; positivity
  refine ⟨1 / 8, 8 * Kc / η, α'⁻¹, by norm_num, by positivity, by positivity, max M M2, M1.trans (le_max_left _ _), fun m hm β hβ ν _ _ => ?_⟩
  have m1 : 1 ≤ m := M1.trans ((le_max_left _ _).trans hm)
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have mp : (0 : ℝ) < m := by linarith
  have mK : 64 * Kc ≤ m := hM2.trans (by exact_mod_cast (le_max_right M M2).trans hm)
  have β0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨g, hg'⟩ : ∃ g, g = (√β)⁻¹ := ⟨_, rfl⟩
  have hg : 0 < g := by rw [hg']; positivity
  have g2 : g ^ 2 = β⁻¹ := by rw [hg', inv_pow, Real.sq_sqrt β0.le]
  have ga : g ^ 2 * (m : ℝ) ^ 4 ≤ α' := by
    rw [g2, inv_mul_le_iff₀ β0]
    rwa [inv_mul_le_iff₀ α0', mul_comm] at hβ
  rw [← hg']
  obtain ⟨n, i, I⟩ := exists_md3 m1
  obtain ⟨ρ, ρ0, ρ1, gap, -, rh, rt, -, P, W⟩ := H m ((le_max_left _ _).trans hm) g hg (ga.trans (by rw [hα']; exact min_le_left _ _)) ν n i I
  have ga2 : g ^ 2 * (m : ℝ) ^ 4 / η ≤ 1 / (64 * Kc) := by
    have : g ^ 2 * (m : ℝ) ^ 4 ≤ η / (64 * Kc) := ga.trans (by rw [hα']; exact min_le_right _ _)
    rw [div_le_iff₀ η0, show 1 / (64 * Kc) * η = η / (64 * Kc) by ring]; exact this
  have ex : Real.exp (-(m : ℝ) ^ 3) ≤ 1 / (64 * Kc) / m := by
    have a := Real.add_one_le_exp ((m : ℝ) ^ 3)
    have b : 64 * Kc * m ≤ (m : ℝ) ^ 3 := by
      calc 64 * Kc * m ≤ m * m := by gcongr
        _ ≤ m * m * m := le_mul_of_one_le_right (by positivity) mr
        _ = _ := by ring
    rw [div_div, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have es : errW m g η ≤ 1 / 32 / m := by
    have a : g ^ 2 * (m : ℝ) ^ 3 / η = g ^ 2 * (m : ℝ) ^ 4 / η / m := by field_simp
    have b : g ^ 2 * (m : ℝ) ^ 3 / η ≤ 1 / (64 * Kc) / m := by rw [a]; gcongr
    unfold errW
    calc _ ≤ Kc * (1 / (64 * Kc) / m + 1 / (64 * Kc) / m) := by gcongr
      _ = _ := by field_simp; norm_num
  have e0 : 0 ≤ errW m g η := by unfold errW; positivity
  have im : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one mp]; exact mr
  have i0 : 0 < 1 / (m : ℝ) := by positivity
  have es' : errW m g η ≤ 1 / 32 * (1 / m) := by rw [mul_one_div]; exact es
  have r1 : rr (2 * s1sq m) ^ 2 ≤ 1 := by linarith
  have hr : ρ + η * (Kc / m) ≤ rr (2 * s1sq m) ^ 2 := by
    refine le_trans ?_ gap
    have : η * (Kc / m) = η * Kc / m := by ring
    rw [this]; gcongr
  obtain ⟨t1, t2, s1, s2⟩ := levels hg W hr r1 (by positivity) e0
  obtain ⟨sp, lg⟩ := log_levels (L0_pos n hg (cb_pos ν hg)) rh r1 e0 (by linarith) t1 t2 s1 s2
  obtain ⟨w1, w2, w3, w4⟩ := wilson_spectrum (m := m) ν hg
  refine ⟨_, _, sp, w1, w2, w4 sp, w3, ?_, ?_⟩
  · rw [log_rr] at lg
    refine lg.trans ?_
    have V := VV_le m1
    have b : Real.exp (-(m : ℝ) ^ 3) ≤ Real.exp (-(1 / 8 * ((m : ℝ) + 1) ^ 3)) := Real.exp_le_exp.2 (by unfold VV at V; linarith)
    have ie : 1 ≤ 1 / η := by rw [le_div_iff₀ η0]; linarith
    unfold errW
    rw [g2]
    have c : β⁻¹ * (m : ℝ) ^ 3 / η = 1 / η * ((m : ℝ) ^ 3 / β) := by field_simp
    have d : Real.exp (-(m : ℝ) ^ 3) ≤ 1 / η * Real.exp (-(1 / 8 * ((m : ℝ) + 1) ^ 3)) :=
      b.trans (le_mul_of_one_le_left (Real.exp_pos _).le ie)
    rw [c]
    calc _ ≤ 8 * (Kc * (1 / η * ((m : ℝ) ^ 3 / β) + 1 / η * Real.exp (-(1 / 8 * ((m : ℝ) + 1) ^ 3)))) := by gcongr
      _ = _ := by ring
  · have l := (abs_le.1 lg).1
    have rl : Real.log (rr (2 * s1sq m) ^ 2) ≤ -(1 / m) := by
      have := Real.log_le_sub_one_of_pos (show 0 < rr (2 * s1sq m) ^ 2 by linarith)
      linarith
    have : (1 / 8 : ℝ) / m = 1 / 8 * (1 / m) := by ring
    rw [this]; linarith

end P4
