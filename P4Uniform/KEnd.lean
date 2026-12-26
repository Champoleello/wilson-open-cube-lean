import P4Uniform.GThm
import P4Uniform.KnForm
import P4Uniform.GauW

/-!
# Cut of the endpoints, and a lower bound for the scale
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4
variable {m : ℕ} {g A : ℝ}

theorem cw_sm (s : ℝ) (w : Edge m → ℍ[ℝ]) (c : Fin 3) (e : Edge m) : cw c (fun e => s • w e) e = s * cw c w e := co_smul c s _

theorem dvs (s : ℝ) {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) : dv (fun j => s * a j) i = s * dv a i := by
  have h1 : (Fin.cons 0 (fun j => s * a j) : Fin (k + 1) → ℝ) = fun i => s * (Fin.cons 0 a : Fin (k + 1) → ℝ) i := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have h2 : (Fin.snoc (fun j => s * a j) 0 : Fin (k + 1) → ℝ) = fun i => s * (Fin.snoc a 0 : Fin (k + 1) → ℝ) i := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  unfold dv; rw [h1, h2]; ring

/-- **Outside the transverse region the spatial action is large.** -/
theorem off_SA : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (m : ℕ) (g A : ℝ) (U : Edge m → SU2), 0 < g → 0 ≤ A → m * (g ^ 2 * A) ≤ 8 * c →
    U ∉ SA g A → g ^ 2 * A / 8 ≤ Sw U := by
  obtain ⟨c, c0, c1, G⟩ := gauge
  refine ⟨c, c0, c1, fun m g A U hg hA hs hU => ?_⟩
  by_contra hS
  rw [not_le] at hS
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨h, h1, h2, h3⟩ := G m U (by nlinarith)
  refine hU ?_
  obtain ⟨V, hV⟩ : ∃ V, V = act h U := ⟨_, rfl⟩
  rw [← hV] at h1 h2 h3
  have re0 : ∀ e, ((g⁻¹ • wq V e : ℍ[ℝ])).re = 0 := fun e => by
    have := wq_re V e
    simp [this]
  have dz : ∀ c v, dvg (cw c fun e => g⁻¹ • wq V e) v = 0 := fun c v => by
    have l := h2 c v
    unfold dvg at l ⊢
    simp only [cw_sm, dvs]
    rw [← mul_add, ← mul_add, l, mul_zero]
  obtain ⟨b1, b2⟩ := mk_spec (b := fun e => g⁻¹ • wq V e) (t := fun _ : Vx m => (0 : ℍ[ℝ])) re0 dz (fun _ => rfl) (by simp)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = mk (fun e => g⁻¹ • wq V e) (fun _ : Vx m => (0 : ℍ[ℝ])) := ⟨_, rfl⟩
  rw [← hζ] at b1 b2
  have cl : Cl (bq ζ) = g⁻¹ ^ 2 * Cl (wq V) := by
    have cs : ∀ (u : Edge m → ℝ) f, curl (fun e => g⁻¹ * u e) f = g⁻¹ * curl u f := fun u f => by
      unfold curl; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [b1]; unfold Cl
    have : ∀ c, cw c (fun e => g⁻¹ • wq V e) = fun e => g⁻¹ * cw c (wq V) e := fun c => funext fun e => cw_sm _ _ _ _
    simp only [this, cs, mul_pow, mul_sum]
  refine ⟨h, ζ, ⟨?_, ?_⟩, ?_⟩
  · rw [cl]
    have e := EH_eq (wq V); have d := Dv_nonneg (wq V)
    have k : g⁻¹ ^ 2 * g ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hg.ne', one_pow]
    calc g⁻¹ ^ 2 * Cl (wq V) ≤ g⁻¹ ^ 2 * (g ^ 2 * A) := by gcongr; linarith
      _ = A := by rw [← mul_assoc, k, one_mul]
  · unfold Gd; rw [b2]; simp
  · rw [← hV]
    funext e; apply Subtype.ext
    unfold sB
    have x : g • bq ζ e = (V e : ℍ[ℝ]).im := by
      rw [b1]; change g • (g⁻¹ • wq V e) = _; rw [smul_smul, mul_inv_cancel₀ hg.ne', one_smul]; rfl
    have n1 := unit_norm (V e)
    rw [x, QU_coe (by simp) ((im_norm_le _).trans n1.le), qs_of_unit n1 (h1 e)]

theorem wS_off (hg : 0 < g) {U : Edge m → SU2} (h : g ^ 2 * A / 8 ≤ Sw U) : wS g U ≤ ENNReal.ofReal (Real.exp (-(A / 16))) := by
  unfold wS
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  change -(1 / 2 * Sw U) / g ^ 2 ≤ _
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **Cut of the endpoints.** -/
theorem form_cut (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (hg : 0 < g) (mS : MeasurableSet (SA (m := m) g A))
    (off : ∀ U : Edge m → SU2, U ∉ SA g A → g ^ 2 * A / 8 ≤ Sw U) {φ : (Edge m → SU2) → ℝ} (mφ : Measurable φ) (h2 : MemLp φ 2 (hp ν (Edge m))) :
    |(QW m ν g).q φ - (QW m ν g).q ((SA g A).indicator φ)| ≤ Real.exp (-(A / 16)) * ((cb (√2 * g) / cb g) ^ Fintype.card (Edge m) * ∫ U, φ U ^ 2 ∂hp ν (Edge m)) := by
  have hc := cb_pos ν hg
  have h21 : MemLp ((SA g A).indicator φ) 2 (hp ν (Edge m)) := h2.indicator mS
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (SA g A).indicator φ := ⟨_, rfl⟩
  rw [← hψ] at h21 ⊢
  have i1 : Integrable (fun x : (Edge m → SU2) × (Edge m → SU2) => φ x.1 * kR g x.1 x.2 * φ x.2) ((hp ν (Edge m)).prod (hp ν (Edge m))) := (KW m hc).integrable_form (hp ν (Edge m)) h2 h2
  have i2 : Integrable (fun x : (Edge m → SU2) × (Edge m → SU2) => ψ x.1 * kR g x.1 x.2 * ψ x.2) ((hp ν (Edge m)).prod (hp ν (Edge m))) := (KW m hc).integrable_form (hp ν (Edge m)) h21 h21
  rw [QW_q, QW_q, ← integral_sub i1 i2]
  have kl : ∀ U V : Edge m → SU2, U ∉ SA g A ∨ V ∉ SA g A → ENNReal.ofReal (kR g U V) ≤ ENNReal.ofReal (Real.exp (-(A / 16))) * KH g U V := fun U V h => by
    rw [← ker_ofReal hc]
    have := kS_le_kH hc hg (U := U) (V := V) (b := 0) (by rw [mul_zero]; exact sum_nonneg fun e _ => vS_nonneg _)
    simp only [zero_div, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at this
    unfold ker
    rcases h with h | h
    · calc _ ≤ ENNReal.ofReal (Real.exp (-(A / 16))) * KH g U V * 1 := by
            gcongr
            · exact wS_off hg (off U h)
            · exact wS_le _
        _ = _ := mul_one _
    · calc _ ≤ 1 * KH g U V * ENNReal.ofReal (Real.exp (-(A / 16))) := by
            gcongr
            · exact wS_le _
            · exact wS_off hg (off V h)
        _ = _ := by rw [one_mul, mul_comm]
  have pt : ∀ U V, ENNReal.ofReal |φ U * kR g U V * φ V - ψ U * kR g U V * ψ V| ≤ ENNReal.ofReal (Real.exp (-(A / 16))) * (ENNReal.ofReal |φ U * φ V| * KH g U V) := fun U V => by
    by_cases h : U ∉ SA g A ∨ V ∉ SA g A
    · have z : ψ U * kR g U V * ψ V = 0 := by
        rw [hψ]
        rcases h with h | h
        · rw [Set.indicator_of_notMem h]; ring
        · rw [Set.indicator_of_notMem h]; ring
      rw [z, sub_zero, show φ U * kR g U V * φ V = φ U * φ V * kR g U V by ring, abs_mul, abs_of_pos (kR_pos hc U V), ENNReal.ofReal_mul (abs_nonneg _)]
      calc _ ≤ ENNReal.ofReal |φ U * φ V| * (ENNReal.ofReal (Real.exp (-(A / 16))) * KH g U V) := by gcongr; exact kl U V h
        _ = _ := by ring
    · push Not at h
      rw [hψ, Set.indicator_of_mem h.1, Set.indicator_of_mem h.2]; simp
  have K := KH_le (g := g) ν mφ
  have I2 : ∫⁻ U, ENNReal.ofReal (φ U ^ 2) ∂hp ν (Edge m) = ENNReal.ofReal (∫ U, φ U ^ 2 ∂hp ν (Edge m)) :=
    (ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (.of_forall fun x => sq_nonneg _)).symm
  have cc : 0 ≤ cb (√2 * g) / cb g := by
    have : 0 < cb (√2 * g) := cb_pos ν (by positivity)
    positivity
  have S0 : 0 ≤ ∫ U, φ U ^ 2 ∂hp ν (Edge m) := integral_nonneg fun _ => sq_nonneg _
  rw [I2, int_kH ν hg hc, ← ENNReal.ofReal_pow cc, ← ENNReal.ofReal_mul (by positivity)] at K
  refine abs_integral_le_integral_abs.trans ?_
  have i3 : Integrable (fun x : (Edge m → SU2) × (Edge m → SU2) => |φ x.1 * kR g x.1 x.2 * φ x.2 - ψ x.1 * kR g x.1 x.2 * ψ x.2|) ((hp ν (Edge m)).prod (hp ν (Edge m))) := (i1.sub i2).abs
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun x => abs_nonneg _), lintegral_prod _ i3.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (lintegral_mono fun U => lintegral_mono fun V => pt U V).trans ?_
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr

/-- Lower bound for the scale. -/
theorem L0_ge : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (n : NC m) (g : ℝ), 1 ≤ m → 0 < g → K * g ^ 2 ≤ 1 → Real.exp (-(63 * VV m)) ≤ L0 n g := by
  obtain ⟨K, K0, h⟩ := Zg_bound
  refine ⟨K, K0, fun m n g hm hg hs => ?_⟩
  obtain ⟨s, es⟩ : ∃ s, s = √(2 * Real.pi) := ⟨_, rfl⟩
  have s1 : 1 ≤ s := by rw [es]; exact Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have s3 : 1 ≤ s ^ 3 := one_le_pow₀ s1
  have b := (abs_le.1 (h g hg)).2
  rw [← es] at b
  have Zp := Zg_pos hg
  have Z : Zg g ≤ 2 * s ^ 3 := by linarith
  have j := jg_pos hg
  have jc : jg g / cb g = (Zg g)⁻¹ := by unfold cb; field_simp
  have z := zO_pos n
  have P := Pr_pos n
  have gt : gT m = ENNReal.ofReal (s ^ Fintype.card (Tl m × Fin 3)) := by
    have := gT_eq (m := m) (1 / 2) (by norm_num)
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring, ← es] at this
    rw [← this]; unfold gT
    exact lintegral_congr fun y => by congr 2; ring
  have pc : pC m = s ^ (3 * Fintype.card (Chord m)) := by
    unfold pC
    rw [es, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have q : (zN n).toReal / (zO n).toReal = (s ^ 3) ^ Fintype.card (Edge m) * Pr n := by
    rw [zN_eq, gt, pc, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal P.le,
      ← card_CT, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    field_simp; ring
  have pl : Real.exp (-(60 * VV m)) ≤ Pr n := by
    have e : Pr n = Lam m := by
      rw [Lam_formula hm n]; unfold Pr rJ
      rw [Fintype.prod_prod_type]; exact prod_congr rfl fun i _ => by simp
    have k := gauss_lower m
    rw [← ofReal_Lam hm, ENNReal.ofReal_le_ofReal_iff (Lam_pos hm).le] at k
    rwa [e]
  have two : (2 : ℝ) ^ Fintype.card (Edge m) ≤ Real.exp (3 * VV m) := by
    have := pow_edge_le (m := m) (a := 2) (c := 1) (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by norm_num)
    simpa using this
  have low : (Real.exp (3 * VV m))⁻¹ ≤ (jg g / cb g) ^ Fintype.card (Edge m) * (s ^ 3) ^ Fintype.card (Edge m) := by
    rw [jc, ← mul_pow]
    have : (2 : ℝ)⁻¹ ≤ (Zg g)⁻¹ * s ^ 3 := by
      rw [inv_mul_eq_div, le_div_iff₀ Zp]; linarith
    calc _ ≤ ((2 : ℝ) ^ Fintype.card (Edge m))⁻¹ := inv_anti₀ (by positivity) two
      _ = (2 : ℝ)⁻¹ ^ Fintype.card (Edge m) := (inv_pow _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this _
  unfold L0
  rw [q, ← mul_assoc]
  calc _ = (Real.exp (3 * VV m))⁻¹ * Real.exp (-(60 * VV m)) := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul low pl (Real.exp_pos _).le ((inv_pos.2 (Real.exp_pos _)).le.trans low)

end P4
