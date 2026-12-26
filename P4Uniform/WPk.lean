import P4Uniform.KEnd
import P4Uniform.KnSur
import P4Uniform.SpM

/-!
# The transfer between the Wilson form and the Gaussian, as one package
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4
variable {m : ℕ} {g R ε : ℝ}

open Classical in
/-- **The observable.** If `U` is gauge equivalent to the transverse configuration `sX n g x` with energy `Qx n x ≤ R`,
the value is `F x`; otherwise it is `0`. -/
noncomputable def obs (n : NC m) (g R : ℝ) (F : XX m → ℝ) (U : Edge m → SU2) : ℝ :=
  if h : ∃ x, Qx n x ≤ R ∧ ∃ k : Vx m → SU2, act k (sX n g x) = U then F h.choose else 0

theorem obs_spec (n : NC m) (hm : 1 ≤ m) (hg : 0 < g) (hR : 0 ≤ R) (hs : 10 ^ 9 * g ^ 2 * m * R ≤ 1) (mS : MeasurableSet (SA (m := m) g R))
    {F : XX m → ℝ} (mF : Measurable F) (iF : Inv F) (F1 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    Measurable (obs n g R F) ∧ (∀ h U, obs n g R F (act h U) = obs n g R F U) ∧ (∀ U, 0 ≤ obs n g R F U ∧ obs n g R F U ≤ 1) ∧
    ∀ x, Qx n x ≤ R → obs n g R F (sX n g x) = F x := by
  obtain ⟨f, mf, i_f, zf, val, -⟩ := lift_inv n hm hg hR hs mS mF iF
  have e : obs n g R F = f := by
    funext U
    unfold obs
    split_ifs with h
    · obtain ⟨h1, k, h2⟩ := h.choose_spec
      rw [← val _ h1]; exact (i_f k _).symm.trans (congrArg f h2)
    · exact (zf U fun hU => h (by obtain ⟨k, x, hx, e⟩ := (SA_ran n U).1 hU; exact ⟨x, hx, k, e⟩)).symm
  refine ⟨by rw [e]; exact mf, by rw [e]; exact i_f, fun U => ?_, by rw [e]; exact val⟩
  unfold obs; split_ifs
  · exact F1 _
  · exact ⟨le_rfl, zero_le_one⟩

/-- Data of the transfer. -/
structure WPk (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (n : NC m) (g R ε : ℝ) where
  l : XX m → ℝ
  T : ((Edge m → SU2) → ℝ) → XX m → ℝ
  ml : Measurable l
  bl : ∀ x, |l x| ≤ 50000000 * g ^ 2 * (∑ j, x j ^ 2 + m ^ 3)
  Tlin : ∀ (a b : ℝ) φ ψ x, T (fun U => a * φ U + b * ψ U) x = a * T φ x + b * T ψ x
  Tm : ∀ φ, Measurable φ → Measurable (T φ)
  Ti : ∀ φ, (∀ h U, φ (act h U) = φ U) → Inv (T φ)
  T0 : ∀ φ x, ¬ Qx n x ≤ R → T φ x = 0
  mS : MeasurableSet (SA (m := m) g R)
  iso : ∀ φ, Measurable φ → (∀ h U, φ (act h U) = φ U) → (∀ U, U ∉ SA g R → φ U = 0) → MemLp φ 2 (hp ν (Edge m)) →
    MemLp (T φ) 2 (muN n) ∧ ∫ U, φ U ^ 2 ∂hp ν (Edge m) = ∫ x, T φ x ^ 2 ∂muN n
  lift : ∀ h : XX m → ℝ, Measurable h → Inv h → MemLp h 2 (muN n) → ∃ φ, Measurable φ ∧ (∀ h U, φ (act h U) = φ U) ∧ (∀ U, U ∉ SA g R → φ U = 0) ∧
    MemLp φ 2 (hp ν (Edge m)) ∧ ∀ x, Qx n x ≤ R → T φ x = h x
  mult : ∀ F : XX m → ℝ, Measurable F → Inv F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) → Measurable (obs n g R F) ∧ (∀ h U, obs n g R F (act h U) = obs n g R F U) ∧
    (∀ U, 0 ≤ obs n g R F U ∧ obs n g R F U ≤ 1) ∧ ∀ φ x, T (fun U => obs n g R F U * φ U) x = F x * T φ x
  Tpos : ∀ φ, (∀ U, 0 ≤ φ U) → ∀ x, 0 ≤ T φ x
  form : ∀ φ, Measurable φ → (∀ h U, φ (act h U) = φ U) → MemLp φ 2 (hp ν (Edge m)) →
    |(QW m ν g).q φ - L0 n g * WF7 n g R l (T ((SA g R).indicator φ))| ≤ L0 n g * (ε * ∫ U, φ U ^ 2 ∂hp ν (Edge m))

theorem wpk (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (n : NC m) (hm : 1 ≤ m) (hg : 0 < g) (hR : (m : ℝ) ≤ R)
    (hs : 10 ^ 9 * g ^ 2 * m * (R + R) ≤ 1) (off : ∀ U : Edge m → SU2, U ∉ SA g R → g ^ 2 * R / 8 ≤ Sw U)
    (he : 2 * Real.exp (-(R / 16)) * (cb (√2 * g) / cb g) ^ Fintype.card (Edge m) ≤ L0 n g * ε) : Nonempty (WPk ν n g R ε) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have R0 : 0 < R := by linarith
  have hc := cb_pos ν hg
  have hs1 : 10 ^ 9 * g ^ 2 * m * R ≤ 1 := le_trans (by gcongr; linarith) hs
  obtain ⟨mS, C, l, Cp, ml, il, bl, G⟩ := gauss_form n ν hm hg hc R0 le_rfl hR hs
  have z := zO_pos n
  have fin : ∀ φ : (Edge m → SU2) → ℝ, Measurable φ → (∫⁻ U, ENNReal.ofReal (φ U ^ 2) ∂hp ν (Edge m) ≠ ⊤ ↔ MemLp φ 2 (hp ν (Edge m))) := fun φ mφ => by
    rw [memLp_two_iff_integrable_sq mφ.aestronglyMeasurable]
    refine ⟨fun h => ⟨(mφ.pow_const 2).aestronglyMeasurable, ?_⟩, fun h => ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]; exact h.lt_top
    · exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)).1 h.2).ne
  have fin' : ∀ f : XX m → ℝ, Measurable f → (∫⁻ U, ENNReal.ofReal (f U ^ 2) ∂muN n ≠ ⊤ ↔ MemLp f 2 (muN n)) := fun φ mφ => by
    rw [memLp_two_iff_integrable_sq mφ.aestronglyMeasurable]
    refine ⟨fun h => ⟨(mφ.pow_const 2).aestronglyMeasurable, ?_⟩, fun h => ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]; exact h.lt_top
    · exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)).1 h.2).ne
  have mT := fun φ (hφ : Measurable φ) => measurable_Tf (g := g) (A := R) (C := C) n ml hφ
  refine ⟨⟨l, Tf n g R C l, ml, bl, ?_, mT, fun φ iφ => Tf_inv n hm hg R0.le hs1 il iφ, fun φ x h => if_neg h, mS, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b φ ψ x; unfold Tf; split_ifs <;> ring
  · intro φ mφ iφ zφ h2
    have N := (G φ mφ iφ zφ).1
    have f1 := (fin φ mφ).2 h2
    have f2 : MemLp (Tf n g R C l φ) 2 (muN n) := (fin' _ (mT φ mφ)).1 (by rw [← N]; exact f1)
    refine ⟨f2, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun U => sq_nonneg _) (mφ.pow_const 2).aestronglyMeasurable, N,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun U => sq_nonneg _) ((mT φ mφ).pow_const 2).aestronglyMeasurable]
  · intro h mh ih h2
    have mO : Measurable fun x : XX m => OmP (fun p : Chord m × Fin 3 => n.μ p.1) x := mOm n
    have mh' : Measurable fun x => h x * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x / (√(zO n).toReal * √(C * Real.exp (l x))) :=
      (mh.mul mO).div ((((ml.exp).const_mul C).sqrt).const_mul _)
    obtain ⟨φ, mφ, iφ, zφ, val, -⟩ := lift_inv n hm hg R0.le hs1 mS mh' (fun a x => by rw [ih a x, Om_adv, il])
    have vT : ∀ x, Qx n x ≤ R → Tf n g R C l φ x = h x := fun x hx => by
      unfold Tf
      rw [if_pos hx, val x hx]
      have o := Om_pos n x
      have e1 : 0 < √(zO n).toReal := Real.sqrt_pos.2 z
      have e2 : 0 < √(C * Real.exp (l x)) := Real.sqrt_pos.2 (by positivity)
      field_simp
    refine ⟨φ, mφ, iφ, zφ, (fin φ mφ).1 ?_, vT⟩
    rw [(G φ mφ iφ zφ).1]
    refine ne_top_of_le_ne_top ((fin' h mh).2 h2) (lintegral_mono fun x => ?_)
    by_cases hx : Qx n x ≤ R
    · rw [vT x hx]
    · unfold Tf; rw [if_neg hx]; simp
  · intro F mF iF F1
    obtain ⟨o1, o2, o3, o4⟩ := obs_spec n hm hg R0.le hs1 mS mF iF F1
    refine ⟨o1, o2, o3, fun φ x => ?_⟩
    unfold Tf
    split_ifs with hx
    · beta_reduce; rw [o4 x hx]; ring
    · ring
  · intro φ hφ x
    unfold Tf
    split_ifs with hx
    · have := Om_pos n x; have := hφ (sX n g x); positivity
    · exact le_rfl
  · intro φ mφ iφ h2
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (SA g R).indicator φ := ⟨_, rfl⟩
    have mψ : Measurable ψ := by rw [hψ]; exact mφ.indicator mS
    have iψ : ∀ h U, ψ (act h U) = ψ U := fun h U => by
      rw [hψ]
      by_cases hU : U ∈ SA g R
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((SA_act h U).2 hU), iφ]
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem fun h' => hU ((SA_act h U).1 h')]
    have h2ψ : MemLp ψ 2 (hp ν (Edge m)) := by rw [hψ]; exact h2.indicator mS
    have a := form_cut ν hg mS off mφ h2
    rw [← hψ] at a ⊢
    have b := (G ψ mψ iψ fun U hU => by rw [hψ, Set.indicator_of_notMem hU]).2 ((fin ψ mψ).2 h2ψ)
    rw [integral_indicator (measurableSet_DD n)] at b
    have le : ∫ U, ψ U ^ 2 ∂hp ν (Edge m) ≤ ∫ U, φ U ^ 2 ∂hp ν (Edge m) := integral_mono h2ψ.integrable_sq h2.integrable_sq fun U => by
      dsimp only; rw [hψ]
      by_cases hU : U ∈ SA g R
      · rw [Set.indicator_of_mem hU]
      · rw [Set.indicator_of_notMem hU]; simp; positivity
    have cc : 0 ≤ (cb (√2 * g) / cb g) ^ Fintype.card (Edge m) := by
      have : 0 < cb (√2 * g) := cb_pos ν (by positivity)
      positivity
    have S0 : 0 ≤ ∫ U, φ U ^ 2 ∂hp ν (Edge m) := integral_nonneg fun _ => sq_nonneg _
    have k := mul_le_mul_of_nonneg_right he S0
    have k2 : Real.exp (-(R / 16)) * ((cb (√2 * g) / cb g) ^ Fintype.card (Edge m) * ∫ U, ψ U ^ 2 ∂hp ν (Edge m))
      ≤ Real.exp (-(R / 16)) * ((cb (√2 * g) / cb g) ^ Fintype.card (Edge m) * ∫ U, φ U ^ 2 ∂hp ν (Edge m)) := by gcongr
    have t := abs_sub_le ((QW m ν g).q φ) ((QW m ν g).q ψ) (L0 n g * WF7 n g R l (Tf n g R C l ψ))
    unfold WF7 at t ⊢
    linarith

end P4
