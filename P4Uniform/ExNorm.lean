import P4Uniform.ExSup

/-!
# The Gaussian kernel with density `e^F`, `F ≤ τ P + σ (U + K M³)`, has norm at most `exp (C / M)`
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
set_option linter.unusedSectionVars false
variable {J T I I' : Type*} [Fintype J] [Fintype T] [Fintype I] [Fintype I']

theorem par_sum {ι : Type*} (S : Finset ι) (w a b : ι → ℝ) :
    ∑ i ∈ S, w i * (a i - b i) ^ 2 = 2 * ∑ i ∈ S, w i * a i ^ 2 + 2 * ∑ i ∈ S, w i * b i ^ 2 - ∑ i ∈ S, w i * (a i + b i) ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring

theorem Nsq_sub {μ : J → ℝ} {κ : T → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (s Y : J ⊕ (J ⊕ T) → ℝ) :
    Nsq μ κ (s - Y) ≤ 2 * Nsq μ κ s + 2 * Nsq μ κ Y := by
  have := Nsq_nonneg hμ hκ (s + Y)
  unfold Nsq at this ⊢
  simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
  have e1 : ∑ j, ((s (.inr (.inl j)) - Y (.inr (.inl j))) - (s (.inl j) - Y (.inl j))) ^ 2 = 2 * ∑ j, (s (.inr (.inl j)) - s (.inl j)) ^ 2
      + 2 * ∑ j, (Y (.inr (.inl j)) - Y (.inl j)) ^ 2 - ∑ j, ((s (.inr (.inl j)) + Y (.inr (.inl j))) - (s (.inl j) + Y (.inl j))) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e1, par_sum, par_sum, par_sum]; linarith

/-- Enlarged cutoff constant. -/
noncomputable def cA (K A : ℝ) : ℝ := A ^ 2 + 8 * K + 8
/-- Admissible size of the coefficients. -/
noncomputable def cS (K A : ℝ) : ℝ := 1 / (1000 * K * cA K A)
/-- Constant in the norm bound. -/
noncomputable def cN (K : ℝ) : ℝ := 216 * K * (6 * (16 * K ^ 2 + 32 * K ^ 3) * K) + (8 * (3 * (K * (96 * K ^ 2 + 4 * K))) + K) + 200

/-- Majorant of the supremum. -/
noncomputable def Hsup {μ : J → ℝ} {κ : T → ℝ} {K M : ℝ} (Q : Cub μ κ I K M) (q : Qua μ κ I' K M) (A τ σ : ℝ)
    (Y : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ :=
  216 * K * τ ^ 2 * Q.GG Y + σ * (8 * q.U Y + K * M ^ 3)
    + 200 * Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4 - cA K A * M ^ 3 / 8)

section
variable {μ : J → ℝ} {κ : T → ℝ} {K M A τ σ : ℝ} (Q : Cub μ κ I K M) (q : Qua μ κ I' K M)
variable (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (K1 : 1 ≤ K) (A1 : 1 ≤ A) (M1 : 1 ≤ M)
  (hτ : |τ| ≤ cS K A / M ^ 2) (σ0 : 0 ≤ σ) (hσ : σ ≤ cS K A / M ^ 4)
include hμ hκ K1 A1 M1 hτ σ0 hσ

theorem Hsup_nonneg (Y) : 0 ≤ Hsup Q q A τ σ Y := by
  unfold Hsup
  have a := Q.GG_nonneg Y
  have b := q.U_nonneg Y
  have : 0 < M := by linarith
  positivity

theorem sup_point (s Y : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ)
    (hs : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ A * M ^ 3) :
    τ * Q.P s + σ * (q.U s + K * M ^ 3) - Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) / 2
      ≤ τ * Q.P Y + Hsup Q q A τ σ Y := by
  have hμ' := fun j => (hμ j).le
  have hκ' := fun j => (hκ j).le
  have M0 : 0 < M := by linarith
  have K0 : 0 < K := by linarith
  have A2 : A ^ 2 ≤ cA K A := by unfold cA; linarith
  have A4 : 1 ≤ cA K A := by unfold cA; nlinarith
  have A3 : A ≤ cA K A := by nlinarith
  have N0 := fun x => Nsq_nonneg (μ := fun p : J × Fin 3 => μ p.1) (κ := fun p : T × Fin 3 => κ p.1) (fun p => hμ' p.1) (fun p => hκ' p.1) x
  obtain ⟨n, hn⟩ : ∃ n, n = √(Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = √(Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y)) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have n2 : n ^ 2 = Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y := by rw [hn]; exact Real.sq_sqrt (N0 _)
  have l2 : l ^ 2 = Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) := by rw [hl]; exact Real.sq_sqrt (N0 _)
  have GG0 := Q.GG_nonneg Y
  have U0 := q.U_nonneg Y
  have eq0 : ∀ s' : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ, Q.P 0 = 0 := fun _ => by
    have := Q.P_neg 0; rw [neg_zero] at this; linarith
  have G0 : Q.GG 0 = 0 := by unfold Cub.GG Cub.G Cub.g1 Cub.g2 Cub.g3; simp [show ∀ c, cl3 c (0 : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) = 0 from fun c => by ext (j | j | t) <;> rfl]
  have Nz : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) 0 ≤ 0 ^ 2 := by unfold Nsq; simp
  have Pn : ∀ x (r : ℝ), 0 ≤ r → Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) x ≤ r ^ 2 → |Q.P x| ≤ 6 * (K * √M * r ^ 3) := fun x r r0 h => by
    have := Q.P_incr hμ' hκ' K0.le M0.le 0 x le_rfl r0 Nz h
    rw [zero_add, eq0 0, G0] at this
    simpa using this
  rw [← l2]
  rcases le_or_gt (n ^ 2) (cA K A * M ^ 3) with h | h
  · obtain ⟨R, hR⟩ : ∃ R, R = √(cA K A * M ^ 3) := ⟨_, rfl⟩
    have R0 : 0 ≤ R := by rw [hR]; positivity
    have R2 : R ^ 2 = cA K A * M ^ 3 := by rw [hR]; exact Real.sq_sqrt (by positivity)
    have nR : n ≤ R := le_of_sq_le_sq (by rw [R2]; exact h) R0
    have lR : l ≤ 2 * R := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) ≤ 2 * Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s
          + 2 * Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y := by
        exact Nsq_sub (fun p => hμ' p.1) (fun p => hκ' p.1) s Y
      have a3 : A * M ^ 3 ≤ cA K A * M ^ 3 := by gcongr
      rw [l2, mul_pow, R2]; rw [n2] at h; linarith
    have p := Q.P_incr hμ' hκ' K0.le M0.le Y (s - Y) n0 l0 n2.ge l2.ge
    have u := q.U_add hμ' hκ' K0.le M0.le Y (s - Y) l2.ge
    rw [add_sub_cancel] at p u
    have e : 0 ≤ 200 * Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4 - cA K A * M ^ 3 / 8) := by positivity
    refine (sup_near (c := cS K A) (p := Q.P Y) (g := Q.GG Y) (u := q.U Y) K1 A4 M1 rfl hτ σ0 hσ n0 l0 GG0 R0 R2 nR lR ?_).trans (by unfold Hsup; linarith)
    have t1 : τ * Q.P s ≤ τ * Q.P Y + |τ| * |Q.P s - Q.P Y| := by
      have := le_abs_self (τ * (Q.P s - Q.P Y)); rw [abs_mul] at this; linarith
    have t2 := mul_le_mul_of_nonneg_left p (abs_nonneg τ)
    have t3 := mul_le_mul_of_nonneg_left u σ0
    linarith
  · have u := q.U_le hμ' hκ' K0.le M0.le s hs
    have ps := Pn s (√(A * M ^ 3)) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]; exact hs)
    have := sup_far (c := cS K A) (p := Q.P Y) (q := Q.P s) (w := q.U s + K * M ^ 3) K1 A1 A2 M1 rfl hτ σ0 hσ n0 h (Pn Y n n0 n2.ge) ps (by linarith) le_rfl
    rw [n2] at this
    have b1 : 0 ≤ 216 * K * τ ^ 2 * Q.GG Y := by positivity
    have b2 : 0 ≤ σ * (8 * q.U Y + K * M ^ 3) := by positivity
    unfold Hsup
    linarith [sq_nonneg l]

theorem mom_Hsup (cI : (Fintype.card I : ℝ) ≤ K * M ^ 3) (cI' : (Fintype.card I' : ℝ) ≤ K * M ^ 3)
    (cd : (Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) : ℝ) ≤ K * M ^ 3) :
    ∫⁻ Y, ENNReal.ofReal (Hsup Q q A τ σ Y) ∂nu3 μ κ ≤ ENNReal.ofReal (cN K / M) := by
  have M0 : 0 < M := by linarith
  have K0 : 0 < K := by linarith
  have c1 : cS K A ≤ 1 := by
    unfold cS; rw [div_le_one (by unfold cA; positivity)]
    have : 1 ≤ cA K A := by unfold cA; nlinarith
    nlinarith [one_le_mul_of_one_le_of_one_le K1 this]
  have M4 : 0 < M ^ 4 := by positivity
  have M2 : 0 < M ^ 2 := by positivity
  haveI := (marginals (μ := fun p : J × Fin 3 => μ p.1) (κ := fun p : T × Fin 3 => κ p.1) (fun p => hμ p.1) fun p => hκ p.1).1
  have a := Q.mom_GG hμ hκ K0.le
  have b := q.mom_U hμ hκ K0.le
  have c := exp_N hμ hκ
  have mP := Finset.measurable_sum univ fun (c : Fin 3) _ => (Q.measurable_G c (c + 1) (c + 2)).add (Q.measurable_G c (c + 2) (c + 1))
  have mG : Measurable Q.GG := mP
  have mU := q.measurable_U
  have mN : Measurable (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1)) := by unfold Nsq; fun_prop
  have t2 : τ ^ 2 ≤ 1 / M ^ 4 := by
    have : |τ| ≤ 1 / M ^ 2 := hτ.trans (by gcongr)
    rw [← sq_abs]
    calc _ ≤ (1 / M ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by rw [div_pow, one_pow, ← pow_mul]
  have s2 : σ ≤ 1 / M ^ 4 := hσ.trans (by gcongr)
  have ex : (2 : ℝ) ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) * Real.exp (-(cA K A * M ^ 3 / 8)) ≤ 1 / M := by
    have h2 : (2 : ℝ) ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) ≤ Real.exp (K * M ^ 3) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc _ ≤ Real.exp 1 ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) := pow_le_pow_left₀ (by norm_num) this _
        _ = Real.exp (Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ _ := Real.exp_le_exp.2 cd
    have h3 : M * Real.exp (-M ^ 3) ≤ 1 := by
      have a1 := Real.add_one_le_exp (M ^ 3)
      have a2 : M ≤ M ^ 3 := le_self_pow₀ M1 (by norm_num)
      have a3 : Real.exp (-M ^ 3) * Real.exp (M ^ 3) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-M ^ 3)]
    calc _ ≤ Real.exp (K * M ^ 3) * Real.exp (-(cA K A * M ^ 3 / 8)) := by gcongr
      _ ≤ Real.exp (-M ^ 3) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          unfold cA; nlinarith [mul_nonneg (sq_nonneg A) (pow_pos M0 3).le]
      _ ≤ _ := by rw [le_div_iff₀ M0]; linarith
  have r1 : 216 * K * τ ^ 2 * (6 * (16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I) ≤ 216 * K * (6 * (16 * K ^ 2 + 32 * K ^ 3) * K) / M := by
    calc _ ≤ 216 * K * (1 / M ^ 4) * (6 * (16 * K ^ 2 + 32 * K ^ 3) * (K * M ^ 3)) := by gcongr
      _ = _ := by field_simp
  have r2 : σ * (8 * (3 * (Fintype.card I' * (96 * K ^ 2 + 4 * K))) + K * M ^ 3) ≤ (8 * (3 * (K * (96 * K ^ 2 + 4 * K))) + K) / M := by
    calc _ ≤ 1 / M ^ 4 * (8 * (3 * ((K * M ^ 3) * (96 * K ^ 2 + 4 * K))) + K * M ^ 3) := by gcongr
      _ = _ := by field_simp
  calc _ = ∫⁻ Y, (ENNReal.ofReal (216 * K * τ ^ 2) * ENNReal.ofReal (Q.GG Y) + (ENNReal.ofReal (σ * 8) * ENNReal.ofReal (q.U Y) + ENNReal.ofReal (σ * (K * M ^ 3))))
        + ENNReal.ofReal (200 * Real.exp (-(cA K A * M ^ 3 / 8))) * ENNReal.ofReal (Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4)) ∂nu3 μ κ := by
        refine lintegral_congr fun Y => ?_
        have g0 := Q.GG_nonneg Y
        have u0 := q.U_nonneg Y
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold Hsup
        rw [mul_assoc 200, ← Real.exp_add]
        rw [show -(cA K A * M ^ 3 / 8) + Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4
          = Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4 - cA K A * M ^ 3 / 8 by ring]
        ring
    _ ≤ (ENNReal.ofReal (216 * K * τ ^ 2) * ENNReal.ofReal (6 * (16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I)
          + (ENNReal.ofReal (σ * 8) * ENNReal.ofReal (3 * (Fintype.card I' * (96 * K ^ 2 + 4 * K))) + ENNReal.ofReal (σ * (K * M ^ 3))))
        + ENNReal.ofReal (200 * Real.exp (-(cA K A * M ^ 3 / 8))) * ENNReal.ofReal (2 ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))) := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const, measure_univ, mul_one]
        gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : cN K / M = 216 * K * (6 * (16 * K ^ 2 + 32 * K ^ 3) * K) / M + (8 * (3 * (K * (96 * K ^ 2 + 4 * K))) + K) / M + 200 * (1 / M) := by
          unfold cN; field_simp
        rw [this]
        linarith

theorem int_P : Integrable Q.P (nu3 μ κ) ∧ ∫ Y, Q.P Y ∂nu3 μ κ = 0 := by
  have hμ' := fun j => (hμ j).le
  have hκ' := fun j => (hκ j).le
  have M0 : 0 < M := by linarith
  have K0 : 0 < K := by linarith
  have N0 := fun x => Nsq_nonneg (μ := fun p : J × Fin 3 => μ p.1) (κ := fun p : T × Fin 3 => κ p.1) (fun p => hμ' p.1) (fun p => hκ' p.1) x
  have ma : ∀ i, Measurable (Q.a i) := fun i => (Q.a i).continuous_of_finiteDimensional.measurable
  have mb : ∀ i, Measurable (Q.b i) := fun i => (Q.b i).continuous_of_finiteDimensional.measurable
  have mz : ∀ i, Measurable (Q.z i) := fun i => (Q.z i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  have mP : Measurable Q.P := by unfold Cub.P Cub.t; fun_prop
  have P0 : Q.P 0 = 0 := by have := Q.P_neg 0; rw [neg_zero] at this; linarith
  have G0 : Q.GG 0 = 0 := by unfold Cub.GG Cub.G Cub.g1 Cub.g2 Cub.g3; simp [show ∀ c, cl3 c (0 : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) = 0 from fun c => by ext (j | j | t) <;> rfl]
  have Nz : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) 0 ≤ 0 ^ 2 := by unfold Nsq; simp
  have mN : Measurable (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1)) := by unfold Nsq; fun_prop
  constructor
  · have i1 : Integrable (fun Y => Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4)) (nu3 μ κ) := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (Real.exp_pos _).le)]
      exact (exp_N hμ hκ).trans_lt ENNReal.ofReal_lt_top
    refine (i1.const_mul (6 * (K * √M) * 200)).mono' mP.aestronglyMeasurable (.of_forall fun x => ?_)
    obtain ⟨r, hr⟩ : ∃ r, r = √(Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) x) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; positivity
    have r2 : r ^ 2 = Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) x := by rw [hr]; exact Real.sq_sqrt (N0 _)
    have := Q.P_incr hμ' hκ' K0.le M0.le 0 x le_rfl r0 Nz r2.ge
    rw [zero_add, P0, G0] at this
    rw [← r2, Real.norm_eq_abs]
    have f := far_exp (sq_nonneg r)
    have f2 : Real.exp (r ^ 2 / 8) ≤ Real.exp (r ^ 2 / 4) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg r])
    have f3 : r ^ 3 ≤ 200 * Real.exp (r ^ 2 / 4) := by nlinarith [sq_nonneg (r * (r - 1)), sq_nonneg r]
    calc |Q.P x| ≤ 6 * (K * √M) * r ^ 3 := by simpa [mul_assoc] using this
      _ ≤ 6 * (K * √M) * (200 * Real.exp (r ^ 2 / 4)) := by gcongr
      _ = _ := by ring
  · have sym : (nu3 μ κ).map (fun s => -s) = nu3 μ κ := by
      obtain ⟨Φ, h1, h2⟩ := whiten3 hμ hκ
      have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
      have mg := measurable_gl (J := J) (T := T) mΦ
      have g : (gm ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))).map (fun v => -v) = gm _ := by
        have := (measurePreserving_pi (fun _ : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
          (f := fun _ x => -x) fun _ => ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩).map_eq
        exact this
      unfold nu3
      conv_rhs => rw [← h2, ← g]
      rw [← h2, Measure.map_map measurable_neg mg, Measure.map_map mg measurable_neg]
      congr 1; funext v
      simp only [Function.comp_apply]
      ext (⟨j, c⟩ | ⟨j, c⟩ | ⟨t, c⟩) <;> simp [gl, cl_neg]
    have h : ∫ Y, Q.P Y ∂nu3 μ κ = ∫ Y, Q.P (-Y) ∂nu3 μ κ := by
      conv_lhs => rw [← sym, integral_map measurable_neg.aemeasurable mP.aestronglyMeasurable]
    simp only [Q.P_neg, integral_neg] at h
    linarith

/-- **Norm of the kernel with exponential density.** -/
theorem exp_norm (cI : (Fintype.card I : ℝ) ≤ K * M ^ 3) (cI' : (Fintype.card I' : ℝ) ≤ K * M ^ 3)
    (cd : (Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) : ℝ) ≤ K * M ^ 3)
    (D : Set ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ))
    (hD : ∀ s ∈ D, Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ A * M ^ 3)
    (F : ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) → ℝ) {B : ℝ} (hB : ∀ s ∈ D, |F s| ≤ B)
    (hF : ∀ s ∈ D, F s ≤ τ * Q.P s + σ * (q.U s + K * M ^ 3)) (h k : (J × Fin 3 → ℝ) → ℝ≥0∞) (mh : Measurable h)
    (mk : Measurable k) (nh : ∫⁻ a, h a ^ 2 ∂muP (fun p : J × Fin 3 => μ p.1) ≤ 1) (nk : ∫⁻ a, k a ^ 2 ∂muP (fun p : J × Fin 3 => μ p.1) ≤ 1) :
    ∫⁻ s, h (fun j => s (.inl j)) * k (fun j => s (.inr (.inl j)))
        * D.indicator (fun s => ENNReal.ofReal (Real.exp (F s))) s ∂nu3 μ κ ≤ ENNReal.ofReal (Real.exp (cN K / M)) := by
  rcases D.eq_empty_or_nonempty with rfl | ne
  · simp
  haveI := ne.to_subtype
  refine (entropy_gauss (fun p : J × Fin 3 => hμ p.1) (fun p : T × Fin 3 => hκ p.1) D F hB h k mh mk nh nk).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  obtain ⟨iP, P0⟩ := int_P Q hμ hκ K1 A1 M1 hτ σ0 hσ
  have mH := mom_Hsup Q q hμ hκ K1 A1 M1 hτ σ0 hσ cI cI' cd
  have H0 := Hsup_nonneg Q q hμ hκ K1 A1 M1 hτ σ0 hσ
  have meH : Measurable (Hsup Q q A τ σ) := by
    have mP := Finset.measurable_sum univ fun (c : Fin 3) _ => (Q.measurable_G c (c + 1) (c + 2)).add (Q.measurable_G c (c + 2) (c + 1))
    have mG : Measurable Q.GG := mP
    have mU := q.measurable_U
    unfold Hsup Nsq; fun_prop
  have iH : Integrable (Hsup Q q A τ σ) (nu3 μ κ) := ⟨meH.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall H0)]; exact mH.trans_lt ENNReal.ofReal_lt_top⟩
  have c0 : 0 ≤ cN K / M := by unfold cN; positivity
  have IH : ∫ Y, Hsup Q q A τ σ Y ∂nu3 μ κ ≤ cN K / M := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall H0) meH.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal c0 mH
  have pt : ∀ Y, (⨆ s : D, (F s - Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) / 2)) ≤ τ * Q.P Y + Hsup Q q A τ σ Y := fun Y =>
    ciSup_le fun s => (sub_le_sub_right (hF s s.2) _).trans (sup_point Q q hμ hκ K1 A1 M1 hτ σ0 hσ s Y (hD s s.2))
  by_cases iS : Integrable (fun Y => ⨆ s : D, (F s - Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) / 2)) (nu3 μ κ)
  · refine (integral_mono iS ((iP.const_mul τ).add iH) pt).trans ?_
    refine (integral_add (iP.const_mul τ) iH).le.trans ?_
    rw [integral_const_mul, P0, mul_zero, zero_add]; exact IH
  · exact (integral_undef iS).le.trans c0

end

end P4
