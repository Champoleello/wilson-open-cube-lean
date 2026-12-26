import P4Uniform.KnForm
import P4Uniform.RelTwo

/-!
# Relative bounds for the Wilson exponent on the common domain
-/

open MeasureTheory ENNReal Finset

namespace P4
variable {J T I I' : Type*} [Fintype J] [Fintype T] [Fintype I] [Fintype I']

section gen
variable {μ : J → ℝ} {κ : T → ℝ} {K M A τ σ : ℝ} (Q : Cub μ κ I K M) (q : Qua μ κ I' K M)

theorem Cub.measurable_P : Measurable Q.P := by
  have ma : ∀ i, Measurable (Q.a i) := fun i => (Q.a i).continuous_of_finiteDimensional.measurable
  have mb : ∀ i, Measurable (Q.b i) := fun i => (Q.b i).continuous_of_finiteDimensional.measurable
  have mz : ∀ i, Measurable (Q.z i) := fun i => (Q.z i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  unfold Cub.P Cub.t; fun_prop

theorem Cub.P_bdd (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M) (R : ℝ) :
    ∃ C, ∀ s, Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ R → |Q.P s| ≤ C := by
  refine ⟨6 * (√(3 * K * Q.GG 0) * √R + K * √M * (3 * 0 * √R ^ 2 + √R ^ 3)), fun s hs => ?_⟩
  have p0 : Q.P 0 = 0 := by have := Q.P_neg 0; rw [neg_zero] at this; linarith
  have h := Q.P_incr hμ hκ hK hM 0 s le_rfl (Real.sqrt_nonneg R) (by simp [Nsq]) (hs.trans (by
    rcases le_total 0 R with h | h
    · rw [Real.sq_sqrt h]
    · rw [Real.sqrt_eq_zero_of_nonpos h]; simpa using h))
  rwa [zero_add, p0, sub_zero] at h

/-- `exp_norm` for real nonnegative functions. -/
theorem exp_norm_real (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (K1 : 1 ≤ K) (A1 : 1 ≤ A) (M1 : 1 ≤ M)
    (hτ : |τ| ≤ cS K A / M ^ 2) (σ0 : 0 ≤ σ) (hσ : σ ≤ cS K A / M ^ 4)
    (cI : (Fintype.card I : ℝ) ≤ K * M ^ 3) (cI' : (Fintype.card I' : ℝ) ≤ K * M ^ 3)
    (cd : (Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) : ℝ) ≤ K * M ^ 3)
    {D : Set ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ)} (mD : MeasurableSet D)
    (hD : ∀ s ∈ D, Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ A * M ^ 3)
    {F : ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) → ℝ} (mF : Measurable F) {B : ℝ} (hB : ∀ s ∈ D, |F s| ≤ B)
    (hF : ∀ s ∈ D, F s ≤ τ * Q.P s + σ * (q.U s + K * M ^ 3)) {u : (J × Fin 3 → ℝ) → ℝ} (mu : Measurable u) (u0 : ∀ x, 0 ≤ u x)
    (u2 : MemLp u 2 (muP fun p : J × Fin 3 => μ p.1)) :
    ∫ s in D, u (fun j => s (.inl j)) * u (fun j => s (.inr (.inl j))) * Real.exp (F s) ∂nu3 μ κ
      ≤ Real.exp (cN K / M) * ∫ x, u x ^ 2 ∂muP (fun p : J × Fin 3 => μ p.1) := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ x, u x ^ 2 ∂muP (fun p : J × Fin 3 => μ p.1) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact integral_nonneg fun x => sq_nonneg _
  have lN : ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂muP (fun p : J × Fin 3 => μ p.1) = ENNReal.ofReal N := by
    rw [hN, ofReal_integral_eq_lintegral_ofReal u2.integrable_sq (.of_forall fun x => sq_nonneg _)]
  have p1 : Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => (fun j => s (.inl j) : J × Fin 3 → ℝ) := by fun_prop
  have p2 : Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => (fun j => s (.inr (.inl j)) : J × Fin 3 → ℝ) := by fun_prop
  rw [← hN]
  -- any c > 0 with N ≤ c
  have key : ∀ c : ℝ, 0 < c → N ≤ c → ∫ s in D, u (fun j => s (.inl j)) * u (fun j => s (.inr (.inl j))) * Real.exp (F s) ∂nu3 μ κ ≤ Real.exp (cN K / M) * c := fun c c0 hc => by
    obtain ⟨h, hh⟩ : ∃ h : (J × Fin 3 → ℝ) → ℝ≥0∞, h = fun x => ENNReal.ofReal (u x / √c) := ⟨_, rfl⟩
    have mh : Measurable h := by rw [hh]; exact (mu.div_const _).ennreal_ofReal
    have nh : ∫⁻ a, h a ^ 2 ∂muP (fun p : J × Fin 3 => μ p.1) ≤ 1 := by
      have : ∀ a, h a ^ 2 = ENNReal.ofReal (1 / c) * ENNReal.ofReal (u a ^ 2) := fun a => by
        rw [hh, ← ENNReal.ofReal_pow (div_nonneg (u0 a) (Real.sqrt_nonneg _)), ← ENNReal.ofReal_mul (by positivity), div_pow, Real.sq_sqrt c0.le]; congr 1; ring
      simp only [this]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lN, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_mul_eq_div, div_le_one c0]; exact hc
    have e := exp_norm Q q hμ hκ K1 A1 M1 hτ σ0 hσ cI cI' cd D hD F hB hF h h mh mh nh nh
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s => mul_nonneg (mul_nonneg (u0 _) (u0 _)) (Real.exp_pos _).le)
      ((((mu.comp p1).mul (mu.comp p2)).mul mF.exp).aestronglyMeasurable)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [mul_comm (Real.exp _), ENNReal.ofReal_mul c0.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right e _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator mD]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ D
    · have d0 := fun x => div_nonneg (u0 x) (Real.sqrt_nonneg c)
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, hh, ← ENNReal.ofReal_mul (d0 _), ← ENNReal.ofReal_mul (mul_nonneg (d0 _) (d0 _)), ← ENNReal.ofReal_mul c0.le]
      congr 1
      have : √c * √c = c := Real.mul_self_sqrt c0.le
      have s0 : √c ≠ 0 := (Real.sqrt_pos.2 c0).ne'
      field_simp
      rw [Real.sq_sqrt c0.le]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero, mul_zero]
  have cont : ∀ ε : ℝ, 0 < ε → ∫ s in D, u (fun j => s (.inl j)) * u (fun j => s (.inr (.inl j))) * Real.exp (F s) ∂nu3 μ κ ≤ Real.exp (cN K / M) * N + ε := fun ε hε => by
    have E := Real.exp_pos (cN K / M)
    refine (key (N + ε / Real.exp (cN K / M)) (by positivity) (by linarith [div_pos hε E])).trans (le_of_eq ?_)
    field_simp
  exact le_of_forall_pos_le_add cont

end gen

variable {m : ℕ} {g : ℝ} (n : NC m)

/-- The form that measures the relative errors. -/
noncomputable def ED (κ : ℝ) (f : XX m → ℝ) : ℝ :=
  Real.exp (cN KK / m) * ∫ x, f x ^ 2 ∂muN n - ∫ s in DD n (κ * m ^ 3) (κ * m ^ 3), f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j))) ∂nuN n

/-- The large parameter `c / α`. -/
noncomputable def LL (m : ℕ) (g κ : ℝ) : ℝ := cS KK (9 * κ) / (g * m ^ 2)

theorem N3_DD {A B : ℝ} {s : S3p m} (h : s ∈ DD n A B) : N3 n s ≤ 8 * B + A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Qx at h1 h2; unfold Nl at h4; unfold N3 Nsq
  simp only [one_mul]; linarith

/-- **Relative bounds of first and second order.** -/
theorem rel_two (hm : 1 ≤ m) (hg : 0 < g) {κ : ℝ} (hκ : 1 ≤ κ) (hs : 10 ^ 9 * g ^ 2 * m * (κ * m ^ 3 + κ * m ^ 3) ≤ 1) (hL : 1 ≤ LL m g κ)
    {l : XX m → ℝ} (ml : Measurable l) (hl : ∀ x, |l x| ≤ 50000000 * g ^ 2 * (∑ j, x j ^ 2 + m ^ 3)) {f : XX m → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 (muN n)) :
    |∫ s in DD n (κ * m ^ 3) (κ * m ^ 3), f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j))) * (g * (QC n hm).P s) ∂nuN n| ≤ 3 / LL m g κ * ED n κ f ∧
    |∫ s in DD n (κ * m ^ 3) (κ * m ^ 3), f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j))) * (Real.exp (rhoW n g l s) - 1 - g * (QC n hm).P s) ∂nuN n|
      ≤ 12 / LL m g κ ^ 2 * ED n κ f := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith
  have K1 : (1 : ℝ) ≤ KK := by unfold KK; norm_num
  have K0 : (0 : ℝ) < KK := by linarith
  have A1 : 1 ≤ 9 * κ := by linarith
  have ca : 0 < cA KK (9 * κ) := by unfold cA; positivity
  have c0 : 0 < cS KK (9 * κ) := by unfold cS; positivity
  have cle : cS KK (9 * κ) * 200000000 ≤ 1 := by
    have : (8 : ℝ) * KK ≤ cA KK (9 * κ) := by unfold cA; nlinarith [sq_nonneg (9 * κ)]
    unfold cS
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    calc (1 : ℝ) * 200000000 ≤ 1000 * KK * (8 * KK) := by unfold KK; norm_num
      _ ≤ _ := by gcongr
  have mDD := measurableSet_DD (A := κ * m ^ 3) (B := κ * m ^ 3) n
  have k0 : (0 : ℝ) ≤ κ * m ^ 3 := by positivity
  have hD : ∀ s ∈ DD n (κ * m ^ 3) (κ * m ^ 3), N3 n s ≤ 9 * κ * m ^ 3 := fun s h => (N3_DD n h).trans (by linarith)
  have μ0 := fun j => (n.pos j).le
  obtain ⟨C1, hC1⟩ := (QC n hm).P_bdd μ0 (fun _ => zero_le_one) K0.le m0.le (9 * κ * m ^ 3)
  have hU : ∀ s ∈ DD n (κ * m ^ 3) (κ * m ^ 3), (QR n hm).U s ≤ KK * m * (9 * κ * m ^ 3) ^ 2 + KK * m ^ 2 * (9 * κ * m ^ 3) := fun s h =>
    (QR n hm).U_le μ0 (fun _ => zero_le_one) K0.le m0.le s (hD s h)
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 200000000 * g ^ 2 * (KK * m * (9 * κ * m ^ 3) ^ 2 + KK * m ^ 2 * (9 * κ * m ^ 3) + KK * m ^ 3) := ⟨_, rfl⟩
  haveI := prob_nuN n; haveI := prob_muN n
  have ma : Measurable fun s : S3p m => (fun j => s (.inl j) : XX m) := by fun_prop
  have mb : Measurable fun s : S3p m => (fun j => s (.inr (.inl j)) : XX m) := by fun_prop
  have na : ((nuN n).restrict (DD n (κ * m ^ 3) (κ * m ^ 3))).map (fun s : S3p m => (fun j => s (.inl j) : XX m)) ≤ muN n := by
    rw [← marg1 n]; exact Measure.map_mono Measure.restrict_le_self ma
  have nb : ((nuN n).restrict (DD n (κ * m ^ 3) (κ * m ^ 3))).map (fun s : S3p m => (fun j => s (.inr (.inl j)) : XX m)) ≤ muN n := by
    rw [← marg2 n]; exact Measure.map_mono Measure.restrict_le_self mb
  have mP := (QC n hm).measurable_P
  have mU := (QR n hm).measurable_U
  have mR := measurable_rhoW n (g := g) ml
  have cd := cards hm
  have t := two_forms (ν := (nuN n).restrict (DD n (κ * m ^ 3) (κ * m ^ 3))) (μ := muN n) ma mb na nb (p := fun s => g * (QC n hm).P s)
    (r := fun s => rhoW n g l s - g * (QC n hm).P s) (w := fun s => 200000000 * g ^ 2 * ((QR n hm).U s + KK * m ^ 3)) (mP.const_mul g) (mR.sub (mP.const_mul g))
    ((mU.add_const _).const_mul _) (M := max (g * C1) C2) (by
      filter_upwards [ae_restrict_mem mDD] with s h
      rw [abs_mul, abs_of_pos hg]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_left (hC1 s (hD s h)) hg.le)) (by
      filter_upwards [ae_restrict_mem mDD] with s h
      have := rhoW_exp n hm hg k0 k0 hs hl h.1 h.2.1 h.2.2.1
      have e : tri (fun j => s (.inl j)) (fun j => s (.inr (.inl j))) (fun t => s (.inr (.inr t))) = s := by funext i; rcases i with i | i | i <;> rfl
      rwa [e] at this) (by
      filter_upwards [ae_restrict_mem mDD] with s h
      refine le_max_of_le_right ?_
      rw [hC2]; exact mul_le_mul_of_nonneg_left (by linarith [hU s h]) (by positivity)) (L := LL m g κ) (δ := Real.exp (cN KK / m) - 1) hL
    (fun t σ ht h0 h1 u mu u0 u2 => by
      have d : 0 < g * (m : ℝ) ^ 2 := by positivity
      have hτ : |t * g| ≤ cS KK (9 * κ) / (m : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_pos hg]
        calc _ ≤ LL m g κ * g := by gcongr
          _ = _ := by unfold LL; field_simp
      have hσ : σ * (200000000 * g ^ 2) ≤ cS KK (9 * κ) / (m : ℝ) ^ 4 := by
        calc _ ≤ LL m g κ ^ 2 * (200000000 * g ^ 2) := by gcongr
          _ = cS KK (9 * κ) * (cS KK (9 * κ) * 200000000) / (m : ℝ) ^ 4 := by unfold LL; field_simp
          _ ≤ cS KK (9 * κ) * 1 / (m : ℝ) ^ 4 := by gcongr
          _ = _ := by rw [mul_one]
      have k := exp_norm_real (QC n hm) (QR n hm) n.pos (fun _ => one_pos) K1 A1 m1 hτ (by positivity) hσ cd.1 cd.2.1 cd.2.2.1 mDD hD
        (F := fun x => t * (g * (QC n hm).P x) + σ * (200000000 * g ^ 2 * ((QR n hm).U x + KK * m ^ 3)))
        (((mP.const_mul g).const_mul t).add (((mU.add_const _).const_mul _).const_mul σ)) (B := LL m g κ * (g * C1) + LL m g κ ^ 2 * C2) (fun s h => by
          have a1 := hC1 s (hD s h)
          have a2 := hU s h
          have a3 := (QR n hm).U_nonneg s
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_of_pos hg]; gcongr
          · rw [abs_of_nonneg (by positivity), hC2]; gcongr) (fun s h => le_of_eq (by ring)) mu u0 u2
      rw [add_sub_cancel]; exact k) hf hf2
  rw [add_sub_cancel] at t
  refine ⟨t.1, ?_⟩
  simp only [add_sub_cancel] at t
  exact t.2

end P4
