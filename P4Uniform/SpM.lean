import P4Uniform.SpG

/-!
# Upper and lower spectral estimates for the reduced Wilson form
-/

open MeasureTheory ENNReal Finset

namespace P4
variable {m : ℕ} (n : NC m) {g κ : ℝ}

theorem bdd_DD (hm : 1 ≤ m) (hg : 0 < g) (hκ : 1 ≤ κ) (hs : 10 ^ 9 * g ^ 2 * m * (κ * m ^ 3 + κ * m ^ 3) ≤ 1)
    {l : XX m → ℝ} (hl : ∀ x, |l x| ≤ 50000000 * g ^ 2 * (∑ j, x j ^ 2 + m ^ 3)) :
    ∃ C, ∀ s ∈ DD n (κ * m ^ 3) (κ * m ^ 3), |g * (QC n hm).P s| ≤ C ∧ |Real.exp (rhoW n g l s) - 1 - g * (QC n hm).P s| ≤ C := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have K0 : (0 : ℝ) ≤ KK := by unfold KK; norm_num
  have k0 : (0 : ℝ) ≤ κ * m ^ 3 := by positivity
  have μ0 := fun j => (n.pos j).le
  obtain ⟨C1, hC1⟩ := (QC n hm).P_bdd μ0 (fun _ => zero_le_one) K0 m0 (9 * κ * m ^ 3)
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 200000000 * g ^ 2 * (KK * m * (9 * κ * m ^ 3) ^ 2 + KK * m ^ 2 * (9 * κ * m ^ 3) + KK * m ^ 3) := ⟨_, rfl⟩
  refine ⟨Real.exp (g * C1 + C2) + 1 + g * C1, fun s h => ?_⟩
  have hD : N3 n s ≤ 9 * κ * m ^ 3 := (N3_DD n h).trans (by linarith)
  have a1 : |g * (QC n hm).P s| ≤ g * C1 := by
    rw [abs_mul, abs_of_pos hg]; exact mul_le_mul_of_nonneg_left (hC1 s hD) hg.le
  have a2 := (QR n hm).U_le μ0 (fun _ => zero_le_one) K0 m0 s hD
  have a3 := rhoW_exp n hm hg k0 k0 hs hl h.1 h.2.1 h.2.2.1
  have e : tri (fun j => s (.inl j)) (fun j => s (.inr (.inl j))) (fun t => s (.inr (.inr t))) = s := by funext i; rcases i with i | i | i <;> rfl
  rw [e] at a3
  have a4 : 200000000 * g ^ 2 * ((QR n hm).U s + KK * m ^ 3) ≤ C2 := by rw [hC2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have E := Real.exp_pos (g * C1 + C2)
  have b1 := abs_le.1 a1; have b3 := abs_le.1 a3
  have E2 : Real.exp (rhoW n g l s) ≤ Real.exp (g * C1 + C2) := Real.exp_le_exp.2 (by linarith)
  have E3 := Real.exp_pos (rhoW n g l s)
  constructor
  · linarith
  · rw [abs_le]; constructor <;> linarith

/-- Smallness of the tails, `ε`. -/
structure Tails (κ ε : ℝ) : Prop where
  pos : 0 ≤ ε
  one : ε ≤ 1
  low : √(20000000 * ((nuN n) (DD n (κ * m ^ 3) (κ * m ^ 3))ᶜ).toReal) ≤ ε ^ 2
  cut : Real.exp (-(κ * m ^ 3 / 4)) * √2 ^ Fintype.card (Edge m × Fin 3) / Pr n ≤ ε

/-- **The spectral estimates.** -/
theorem W_est (hm : 1 ≤ m) (hg : 0 < g) (hκ : 1 ≤ κ) (hs : 10 ^ 9 * g ^ 2 * m * (κ * m ^ 3 + κ * m ^ 3) ≤ 1) (hL : 1 ≤ LL m g κ)
    {l : XX m → ℝ} (ml : Measurable l) (hl : ∀ x, |l x| ≤ 50000000 * g ^ 2 * (∑ j, x j ^ 2 + m ^ 3))
    {ε : ℝ} (T : Tails n κ ε) {i : Fin 3 → Chord m} {μ0 μ1 ρ : ℝ} (hμ : 0 < μ0) (h0 : ∀ k, n.μ (i k) = μ0) (hmin : ∀ c, μ0 ≤ n.μ c)
    (hi : Function.Injective i) (h1 : ∀ c, c ∉ Set.range i → μ1 ≤ n.μ c) (r3 : rr μ0 ^ 3 ≤ ρ) (r01 : rr μ0 * rr μ1 ≤ ρ) (hρ : ρ ≤ 1)
    {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) (hη : 3 / LL m g κ + 2 * (12 / LL m g κ ^ 2) ≤ η / 2) :
    (∀ f : XX m → ℝ, Measurable f → MemLp f 2 (muN n) → Inv f → (∀ x, ¬ Qx n x ≤ κ * m ^ 3 → f x = 0) →
      WF7 n g (κ * m ^ 3) l f ≤ (∫ x, f x ∂muN n) ^ 2 + rr μ0 ^ 2 * ∑ p, (∫ x, w3 n i p x * f x ∂muN n) ^ 2
        + (ρ + η * (Real.exp (cN KK / m) - ρ)) * (∫ x, f x ^ 2 ∂muN n - (∫ x, f x ∂muN n) ^ 2 - ∑ p, (∫ x, w3 n i p x * f x ∂muN n) ^ 2)
        + ((2 * (3 / LL m g κ) ^ 2 / η + 2 * (12 / LL m g κ ^ 2)) * (Real.exp (cN KK / m) - rr μ0 ^ 2 + ε) + 5 * ε) * ∫ x, f x ^ 2 ∂muN n) ∧
    ∀ (c : ℝ) (b : PP3 → ℝ), c ^ 2 + rr μ0 ^ 2 * ∑ p, b p ^ 2 - (12 / LL m g κ ^ 2 * (Real.exp (cN KK / m) - rr μ0 ^ 2 + ε) + ε) * (c ^ 2 + ∑ p, b p ^ 2)
      ≤ WF7 n g (κ * m ^ 3) l (lw7 n i c b) := by
  haveI := prob_nuN n; haveI := prob_muN n
  obtain ⟨R, hR⟩ : ∃ R, R = κ * (m : ℝ) ^ 3 := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = Real.exp (cN KK / m) := ⟨_, rfl⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have r0 := rr_pos μ0; have r1 := rr_lt_one hμ
  have r2 : rr μ0 ^ 2 ≤ 1 := pow_le_one₀ r0.le r1.le
  have d1 : 1 ≤ d := by
    rw [hd]; refine Real.one_le_exp (div_nonneg ?_ (by linarith)); unfold cN KK; norm_num
  have ε0 := T.pos
  have Lp : 0 < LL m g κ := by linarith
  have mD := measurableSet_DD (A := R) (B := R) n
  have ma : Measurable fun s : S3p m => (fun j => s (.inl j) : XX m) := by fun_prop
  have mb : Measurable fun s : S3p m => (fun j => s (.inr (.inl j)) : XX m) := by fun_prop
  have na : ∀ S : Set (S3p m), ((nuN n).restrict S).map (fun s : S3p m => (fun j => s (.inl j) : XX m)) ≤ muN n := fun S => by
    rw [← marg1 n]; exact Measure.map_mono Measure.restrict_le_self ma
  have nb : ∀ S : Set (S3p m), ((nuN n).restrict S).map (fun s : S3p m => (fun j => s (.inr (.inl j)) : XX m)) ≤ muN n := fun S => by
    rw [← marg2 n]; exact Measure.map_mono Measure.restrict_le_self mb
  have mP := (QC n hm).measurable_P
  have mR := measurable_rhoW n (g := g) ml
  obtain ⟨C, hC⟩ := bdd_DD n hm hg hκ hs hl
  have hrel := fun (u : XX m → ℝ) hu hu2 => rel_two n hm hg hκ hs hL ml hl (f := u) hu hu2
  rw [← hR] at hC hrel ⊢
  -- the forms
  obtain ⟨N, eN⟩ := nk_exists (muN n)
  obtain ⟨B0, eB, sB, qB⟩ := fk_exists (ν := nuN n) (μ := muN n) ma mb (marg1 n).le (marg2 n).le (k := fun _ => 1) measurable_const (C := 1) (by simp)
  obtain ⟨Rf, eR, sR, qR⟩ := fk_exists (ν := (nuN n).restrict (DD n R R)ᶜ) (μ := muN n) ma mb (na _) (nb _) (k := fun _ => 1) measurable_const (C := 1) (by simp)
  obtain ⟨K1, -, s1, q1⟩ := fk_exists (ν := (nuN n).restrict (DD n R R)) (μ := muN n) ma mb (na _) (nb _) (k := fun s => g * (QC n hm).P s) (mP.const_mul g) (C := C) (by
    filter_upwards [ae_restrict_mem mD] with s h using (hC s h).1)
  obtain ⟨K2, -, s2, q2⟩ := fk_exists (ν := (nuN n).restrict (DD n R R)) (μ := muN n) ma mb (na _) (nb _) (k := fun s => Real.exp (rhoW n g l s) - 1 - g * (QC n hm).P s)
    ((mR.exp.sub_const 1).sub (mP.const_mul g)) (C := C) (by filter_upwards [ae_restrict_mem mD] with s h using (hC s h).2)
  simp only [mul_one] at eB eR qB qR
  have sN : ∀ u v, N u v = N v u := fun u v => by rw [eN, eN]; exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  have eN2 : ∀ u, N u u = ∫ x, u.1 x ^ 2 ∂muN n := fun u => by rw [eN]; exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  have I0 : ∀ (S : Set (S3p m)) (u : LV (muN n)), Integrable (fun s => u.1 (fun j => s (.inl j)) * u.1 (fun j => s (.inr (.inl j)))) ((nuN n).restrict S) := fun S u =>
    int_pull ma mb (na S) (nb S) u.2.2 u.2.2
  -- the cut form
  have eD : ∀ u, B0 u u - Rf u u = ∫ s in DD n R R, u.1 (fun j => s (.inl j)) * u.1 (fun j => s (.inr (.inl j))) ∂nuN n := fun u => by
    rw [qB, qR]
    have I := I0 Set.univ u
    rw [Measure.restrict_univ] at I
    have := integral_add_compl mD I
    linarith
  have eED : ∀ u, (1 + (d - 1)) * N u u - (B0 u u - Rf u u) = ED n κ u.1 := fun u => by
    rw [eD, eN2]; unfold ED; rw [← hd, ← hR]; ring
  have eW : ∀ u : LV (muN n), (B0 - Rf + K1 + K2) u u = WF7 n g R l u.1 := fun u => by
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    rw [eD, q1, q2]
    have J1 : Integrable (fun s => u.1 (fun j => s (.inl j)) * u.1 (fun j => s (.inr (.inl j))) * (g * (QC n hm).P s)) ((nuN n).restrict (DD n R R)) :=
      (I0 _ u).mul_bdd (mP.const_mul g).aestronglyMeasurable (c := C) (by filter_upwards [ae_restrict_mem mD] with s h using (hC s h).1)
    have J2 : Integrable (fun s => u.1 (fun j => s (.inl j)) * u.1 (fun j => s (.inr (.inl j))) * (Real.exp (rhoW n g l s) - 1 - g * (QC n hm).P s)) ((nuN n).restrict (DD n R R)) :=
      (I0 _ u).mul_bdd ((mR.exp.sub_const 1).sub (mP.const_mul g)).aestronglyMeasurable (c := C) (by filter_upwards [ae_restrict_mem mD] with s h using (hC s h).2)
    unfold WF7
    have J01 : Integrable (fun s => u.1 (fun j => s (.inl j)) * u.1 (fun j => s (.inr (.inl j))) + u.1 (fun j => s (.inl j)) * u.1 (fun j => s (.inr (.inl j))) * (g * (QC n hm).P s)) ((nuN n).restrict (DD n R R)) := (I0 _ u).add J1
    rw [← integral_add (I0 _ u) J1, ← integral_add J01 J2]
    exact integral_congr_ae (.of_forall fun s => by dsimp only; ring)
  have c1 : 0 < 3 / LL m g κ := by positivity
  have c2 : 0 ≤ 12 / LL m g κ ^ 2 := by positivity
  have b1 : ∀ u, |K1 u u| ≤ 3 / LL m g κ * ((1 + (d - 1)) * N u u - (B0 u u - Rf u u)) := fun u => by
    rw [eED, q1]; exact (hrel u.1 u.2.1 u.2.2).1
  have b2 : ∀ u, |K2 u u| ≤ 12 / LL m g κ ^ 2 * ((1 + (d - 1)) * N u u - (B0 u u - Rf u u)) := fun u => by
    rw [eED, q2]; exact (hrel u.1 u.2.1 u.2.2).2
  have b0 : ∀ u, 0 ≤ (1 + (d - 1)) * N u u - (B0 u u - Rf u u) := fun u =>
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (b1 u)) c1
  -- low vectors
  obtain ⟨t, ht⟩ : ∃ t, t = √(20000000 * ((nuN n) (DD n R R)ᶜ).toReal) := ⟨_, rfl⟩
  have t2 : t ≤ ε ^ 2 := by rw [ht, hR]; exact T.low
  have t0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have tε : t ≤ ε := t2.trans (by nlinarith [T.one])
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → (PP3 → ℝ) → LV (muN n), ∀ c b, (Ψ c b).1 = lw7 n i c b := ⟨fun c b => ⟨_, (cont_lw7 n i c b).measurable, memLp_lw7 n i c b⟩, fun _ _ => rfl⟩
  have NΨ : ∀ c b, N (Ψ c b) (Ψ c b) = c ^ 2 + ∑ p, b p ^ 2 := fun c b => by rw [eN, hΨ]; exact lw7_sq n i hμ h0 hi c b
  have B0Ψ : ∀ (c : ℝ) (b : PP3 → ℝ) (v : LV (muN n)), B0 (Ψ c b) v = c * ∫ x, v.1 x ∂muN n + rr μ0 ^ 2 * ∑ p, b p * ∫ x, w3 n i p x * v.1 x ∂muN n := fun c b v => by
    have e : ∀ u v : LV (muN n), B0 u v = G0 n u.1 v.1 := fun u v => by
      rw [eB]; have := G0_symm n v.2.1 u.2.1; unfold G0 at this ⊢; rw [this]; ring
    obtain ⟨w1, hw1⟩ : ∃ w : LV (muN n), w.1 = fun _ => (1 : ℝ) := ⟨⟨_, measurable_const, memLp_const 1⟩, rfl⟩
    obtain ⟨wp, hwp⟩ : ∃ w : PP3 → LV (muN n), ∀ p, (w p).1 = w3 n i p := ⟨fun p => ⟨_, (cont_w3 n i p).measurable, memLp_w3 n i p⟩, fun _ => rfl⟩
    have dec : Ψ c b = c • w1 + ∑ p, b p • wp p := by
      apply Subtype.ext; funext x
      rw [hΨ]; simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hw1, hwp, mul_one]; rfl
    rw [dec]
    simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    rw [e, hw1, G0_one n v.2.1 v.2.2, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [e, hwp, G0_w3 n i h0 p v.2.1 v.2.2]; ring
  have BΨ : ∀ c b, B0 (Ψ c b) (Ψ c b) = c ^ 2 + rr μ0 ^ 2 * ∑ p, b p ^ 2 := fun c b => by
    rw [B0Ψ, hΨ, lw7_mean n i hμ h0]
    simp only [lw7_w3 n i hμ h0 hi]
    congr 1
    · ring
    · congr 1; exact sum_congr rfl fun p _ => by ring
  have KΨ : ∀ c b, K1 (Ψ c b) (Ψ c b) = 0 := fun c b => by
    rw [q1, hΨ]; exact odd_zero n (lw7_neg n i c b) fun s => by rw [(QC n hm).P_neg]; ring
  have fin : ((nuN n).restrict (DD n R R)ᶜ) Set.univ = (nuN n) (DD n R R)ᶜ := by rw [Measure.restrict_apply_univ]
  have tail : ∀ c b, ∫ s in (DD n R R)ᶜ, lw7 n i c b (fun j => s (.inl j)) ^ 2 ∂nuN n ≤ t * (c ^ 2 + ∑ p, b p ^ 2) ∧
      ∫ s in (DD n R R)ᶜ, lw7 n i c b (fun j => s (.inr (.inl j))) ^ 2 ∂nuN n ≤ t * (c ^ 2 + ∑ p, b p ^ 2) := fun c b => by
    obtain ⟨I4, V4⟩ := lw7_four n i c b
    have mw := (cont_lw7 n i c b).measurable
    have S0 : 0 ≤ c ^ 2 + ∑ p, b p ^ 2 := by positivity
    have one : ∀ π : S3p m → XX m, Measurable π → (nuN n).map π = muN n → ∫ s in (DD n R R)ᶜ, lw7 n i c b (π s) ^ 2 ∂nuN n ≤ t * (c ^ 2 + ∑ p, b p ^ 2) := fun π mπ hπ => by
      have J : Integrable (fun s => lw7 n i c b (π s) ^ 4) (nuN n) := by
        rw [← hπ] at I4; exact I4.comp_measurable mπ
      have V : ∫ s in (DD n R R)ᶜ, lw7 n i c b (π s) ^ 4 ∂nuN n ≤ 20000000 * (c ^ 2 + ∑ p, b p ^ 2) ^ 2 := by
        refine (setIntegral_le_integral J (.of_forall fun s => by positivity)).trans ?_
        rw [← integral_map (f := fun x => lw7 n i c b x ^ 4) mπ.aemeasurable (mw.pow_const 4).aestronglyMeasurable, hπ]; exact V4
      refine (four_tail (mw.comp mπ) J.integrableOn V).trans (le_of_eq ?_)
      rw [measureReal_def, fin, ht, show 20000000 * (c ^ 2 + ∑ p, b p ^ 2) ^ 2 * ((nuN n) (DD n R R)ᶜ).toReal = 20000000 * ((nuN n) (DD n R R)ᶜ).toReal * (c ^ 2 + ∑ p, b p ^ 2) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq S0]
    exact ⟨one _ ma (marg1 n), one _ mb (marg2 n)⟩
  have RΨ : ∀ c b, |Rf (Ψ c b) (Ψ c b)| ≤ t * (c ^ 2 + ∑ p, b p ^ 2) := fun c b => by
    rw [qR]
    have h := cross_tail ma mb (na (DD n R R)ᶜ) (nb (DD n R R)ᶜ) (Ψ c b).2.2 (Ψ c b).2.2
    refine h.trans ?_
    rw [hΨ]
    have S0 : 0 ≤ t * (c ^ 2 + ∑ p, b p ^ 2) := by positivity
    calc _ ≤ √(t * (c ^ 2 + ∑ p, b p ^ 2)) * √(t * (c ^ 2 + ∑ p, b p ^ 2)) :=
          mul_le_mul (Real.sqrt_le_sqrt (tail c b).1) (Real.sqrt_le_sqrt (tail c b).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt S0
  have EΨ : ∀ c b, (1 + (d - 1)) * N (Ψ c b) (Ψ c b) - (B0 (Ψ c b) (Ψ c b) - Rf (Ψ c b) (Ψ c b)) ≤ (d - rr μ0 ^ 2 + ε) * N (Ψ c b) (Ψ c b) := fun c b => by
    have a := (abs_le.1 (RΨ c b)).2
    rw [NΨ, BΨ]
    have S1 : 0 ≤ ∑ p, b p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have S0 : 0 ≤ c ^ 2 + ∑ p, b p ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right tε S0
    have := mul_le_mul_of_nonneg_right r2 (sq_nonneg c)
    linarith
  rw [← hd]
  constructor
  · intro f mf f2 fi sf
    obtain ⟨F, hF⟩ : ∃ F : LV (muN n), F.1 = f := ⟨⟨f, mf, f2⟩, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = ∫ x, f x ∂muN n := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : PP3 → ℝ, b = fun p => ∫ x, w3 n i p x * f x ∂muN n := ⟨_, rfl⟩
    have hb' : ∀ p, ∫ x, w3 n i p x * f x ∂muN n = b p := fun p => by rw [hb]
    simp only [hb']
    rw [← hc]
    obtain ⟨h, hh⟩ : ∃ h : LV (muN n), h = F - Ψ c b := ⟨_, rfl⟩
    have Fd : F = Ψ c b + h := by rw [hh]; abel
    have hv : ∀ x, h.1 x = f x - lw7 n i c b x := fun x => by rw [hh, ← hF, ← hΨ]; rfl
    have If : Integrable f (muN n) := f2.integrable (by norm_num)
    have Iw : Integrable (lw7 n i c b) (muN n) := (memLp_lw7 n i c b).integrable (by norm_num)
    have hm0 : ∫ x, h.1 x ∂muN n = 0 := by
      simp only [hv]; rw [integral_sub If Iw, lw7_mean n i hμ h0, ← hc, sub_self]
    have hwp : ∀ p, ∫ x, w3 n i p x * h.1 x ∂muN n = 0 := fun p => by
      simp only [hv, mul_sub]
      have i1 : Integrable (fun x => w3 n i p x * f x) (muN n) := (memLp_w3 n i p).integrable_mul f2
      have i2 : Integrable (fun x => w3 n i p x * lw7 n i c b x) (muN n) := (memLp_w3 n i p).integrable_mul (memLp_lw7 n i c b)
      rw [integral_sub i1 i2, lw7_w3 n i hμ h0 hi, hb', sub_self]
    have oN : N (Ψ c b) h = 0 := by
      rw [eN, hΨ, lw7_pair n i c b h.2.2, hm0]; simp only [hwp, mul_zero, sum_const_zero, add_zero]
    have oB : B0 (Ψ c b) h = 0 := by rw [B0Ψ, hm0]; simp only [hwp, mul_zero, sum_const_zero, add_zero]
    have hin : Inv h.1 := fun a x => by rw [hv, hv, fi, lw7_inv n i c b a x]
    have Bh : B0 h h ≤ ρ * N h h := by
      have k := G0_third n i hmin hi h1 r3 r01 h.2.1 h.2.2 hin
      rw [hm0] at k; simp only [hwp] at k
      rw [qB, eN2]; unfold G0 at k; simpa using k
    have nh : 0 ≤ N h h := by rw [eN2]; exact integral_nonneg fun x => sq_nonneg _
    have nF : N F F = ∫ x, f x ^ 2 ∂muN n := by rw [eN2, hF]
    have nn : N F F = N (Ψ c b) (Ψ c b) + N h h := by
      rw [Fd]; simp only [map_add, LinearMap.add_apply]; rw [sN h (Ψ c b), oN]; ring
    have S0 : 0 ≤ c ^ 2 + ∑ p, b p ^ 2 := by positivity
    have SF : c ^ 2 + ∑ p, b p ^ 2 ≤ N F F := by rw [nn, NΨ]; linarith
    have n0 : 0 ≤ N F F := S0.trans SF
    -- tails
    have Rψ : |Rf (Ψ c b) (Ψ c b)| ≤ ε * N F F := (RΨ c b).trans (mul_le_mul tε SF S0 ε0)
    have RF : |Rf F F| ≤ ε * N F F := by
      have P := Pr_pos n
      have k := cut_tail n (A := R) (B := R) R0 mf sf
      obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ s in (DD n R R)ᶜ, ENNReal.ofReal |f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j)))| ∂nuN n := ⟨_, rfl⟩
      rw [← hJ, ← ofReal_integral_eq_lintegral_ofReal f2.integrable_sq (.of_forall fun x => sq_nonneg _), ← nF, ← ENNReal.ofReal_mul (by positivity)] at k
      have I := (I0 (DD n R R)ᶜ F).abs
      rw [hF] at I
      have eJ : J = ENNReal.ofReal (∫ s in (DD n R R)ᶜ, |f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j)))| ∂nuN n) := by
        rw [hJ, ofReal_integral_eq_lintegral_ofReal I (.of_forall fun x => abs_nonneg _)]
      rw [eJ, ← ENNReal.ofReal_mul P.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
      rw [qR, hF]
      refine abs_integral_le_integral_abs.trans ?_
      have cu := T.cut
      rw [← hR, div_le_iff₀ P] at cu
      have : Pr n * ∫ s in (DD n R R)ᶜ, |f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j)))| ∂nuN n ≤ Pr n * (ε * N F F) := by
        refine k.trans ((mul_le_mul_of_nonneg_right cu n0).trans (le_of_eq (by ring)))
      exact le_of_mul_le_mul_left this P
    have RC : |Rf F (Ψ c b)| ≤ ε * N F F := by
      have q : √(t * (c ^ 2 + ∑ p, b p ^ 2)) ≤ ε * √(N F F) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt n0]
        exact mul_le_mul t2 SF S0 (sq_nonneg _)
      have sF : ∀ (π : S3p m → XX m), Measurable π → ((nuN n).restrict (DD n R R)ᶜ).map π ≤ muN n → √(∫ s in (DD n R R)ᶜ, F.1 (π s) ^ 2 ∂nuN n) ≤ √(N F F) := fun π mπ hπ => by
        refine Real.sqrt_le_sqrt ?_
        rw [eN2]; exact int_sq_le mπ hπ F.2.1 F.2.2
      have h1' := cross_tail ma mb (na (DD n R R)ᶜ) (nb (DD n R R)ᶜ) F.2.2 (Ψ c b).2.2
      have h2' := cross_tail ma mb (na (DD n R R)ᶜ) (nb (DD n R R)ᶜ) (Ψ c b).2.2 F.2.2
      have g1 := h1'.trans (mul_le_mul (sF _ ma (na _)) ((Real.sqrt_le_sqrt (by rw [hΨ]; exact (tail c b).2)).trans q) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have g2 := h2'.trans (mul_le_mul ((Real.sqrt_le_sqrt (by rw [hΨ]; exact (tail c b).1)).trans q) (sF _ mb (nb _)) (Real.sqrt_nonneg _) (by positivity))
      have sq := Real.mul_self_sqrt n0
      have e1 : √(N F F) * (ε * √(N F F)) = ε * N F F := by linear_combination ε * sq
      have e2 : ε * √(N F F) * √(N F F) = ε * N F F := by linear_combination ε * sq
      rw [e1] at g1; rw [e2] at g2
      rw [eR, abs_div, abs_two, div_le_iff₀ two_pos]
      exact (abs_add_le _ _).trans (by linarith)
    have M := master sN sB sR s1 s2 b0 b1 b2 c1.le c2 oN oB (KΨ c b) Bh (by linarith) nh (by rw [NΨ]; exact S0) (by linarith) (EΨ c b) ε0
      (by rw [← Fd]; exact RF) (by rw [← Fd]; exact RC) (by rw [← Fd]; exact Rψ) η0 η1 hη
    rw [← Fd, eW, hF, BΨ, nF] at M
    have nh2 : N h h = ∫ x, f x ^ 2 ∂muN n - c ^ 2 - ∑ p, b p ^ 2 := by rw [← nF, nn, NΨ]; ring
    rw [nh2, show 1 + (d - 1) - ρ = d - ρ by ring] at M
    exact M
  · intro c b
    have M := master_low (N := N) (B₀ := B0) (R := Rf) (K₁ := K1) (K₂ := K2) b2 c2 (KΨ c b) (EΨ c b) (ε := ε) (by
      rw [NΨ]; exact (RΨ c b).trans (mul_le_mul_of_nonneg_right tε (by positivity)))
    rw [eW, hΨ, BΨ, NΨ] at M
    exact M

end P4
