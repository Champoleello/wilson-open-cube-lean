import P4Uniform.ChLin
import P4Uniform.ChRem

/-!
# The chart `(t, b) ↦ im (act (h_t) σ(b))` and its derivative
-/

open Quaternion Finset

namespace P4
variable {m : ℕ} {g : ℝ}

theorem lin_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : WF m → F)
    (h : ∀ ζ h (s : ℝ), f (ζ + s • h) = f ζ + s • f h) : ∃ L : WF m →L[ℝ] F, ∀ ζ, L ζ = f ζ := by
  have z : f 0 = 0 := by
    have := h 0 0 1; simp only [one_smul, add_zero] at this; simpa using this
  obtain ⟨L, hL⟩ : ∃ L : WF m →ₗ[ℝ] F, ∀ ζ, L ζ = f ζ := ⟨
    { toFun := f
      map_add' := fun x y => by have := h x y 1; simpa only [one_smul] using this
      map_smul' := fun s y => by have := h 0 y s; rw [z, zero_add, zero_add] at this; exact this }, fun _ => rfl⟩
  exact ⟨⟨L, L.continuous_of_finiteDimensional⟩, hL⟩

/-- The word on a link. -/
noncomputable def Pw (g : ℝ) (ζ : WF m) (e : Edge m) : ℍ[ℝ] :=
  qs (g • tq ζ (src e)) * qs (g • bq ζ e) * star (qs (g • tq ζ (tgt e)))

/-- The chart. -/
noncomputable def Pz (g : ℝ) (ζ : WF m) : WF m := WithLp.toLp 2 fun p => g⁻¹ * co p.2 (Pw g ζ p.1)

/-- Size of the fields at a link. -/
noncomputable def S3 (ζ : WF m) (e : Edge m) : ℝ := ‖tq ζ (src e)‖ + ‖tq ζ (tgt e)‖ + ‖bq ζ e‖

theorem S3_nonneg (ζ : WF m) (e : Edge m) : 0 ≤ S3 ζ e := by unfold S3; positivity

theorem co_smul (c : Fin 3) (s : ℝ) (q : ℍ[ℝ]) : co c (s • q) = s * co c q := by fin_cases c <;> simp [co]

theorem Pw_im (g : ℝ) (ζ : WF m) (e : Edge m) :
    (Pw g ζ e).im = Jq (g • tq ζ (src e)) (g • tq ζ (tgt e)) (g • bq ζ e) + g • zq ζ e := by
  unfold Jq Pw; rw [zq_eq, smul_add, smul_sub]; abel

theorem sq_smul (hg : 0 < g) (x : ℍ[ℝ]) : ‖g • x‖ = g * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hg.le]

theorem Ps_eq (hg : 0 < g) (ζ : WF m) (e : Edge m) (c : Fin 3) : Pz g ζ (e, c) = ζ (e, c)
    + g⁻¹ * co c (Jq (g • tq ζ (src e)) (g • tq ζ (tgt e)) (g • bq ζ e)) := by
  change g⁻¹ * co c (Pw g ζ e) = _
  rw [← co_im, Pw_im, co_add, co_smul, zq, co_iq, mul_add, inv_mul_cancel_left₀ hg.ne']; unfold cc; ring

theorem three_le {M : ℝ} {ζ : WF m} {e : Edge m} (hg : 0 < g) (h : g * S3 ζ e ≤ M) :
    ‖g • tq ζ (src e)‖ ≤ M ∧ ‖g • tq ζ (tgt e)‖ ≤ M ∧ ‖g • bq ζ e‖ ≤ M := by
  rw [sq_smul hg, sq_smul hg, sq_smul hg]
  unfold S3 at h
  have := mul_nonneg hg.le (norm_nonneg (tq ζ (src e))); have := mul_nonneg hg.le (norm_nonneg (tq ζ (tgt e)))
  have := mul_nonneg hg.le (norm_nonneg (bq ζ e))
  exact ⟨by linarith, by linarith, by linarith⟩

theorem smul_re0 {q : ℍ[ℝ]} (h : q.re = 0) : (g • q).re = 0 := by simp [h]

/-- **Derivative of the chart.** -/
theorem Ps_deriv (hg : 0 < g) {ζ : WF m} (hS : ∀ e, g * S3 ζ e ≤ 1 / 4) : ∃ D : WF m →L[ℝ] WF m,
    HasFDerivAt (Pz g) D ζ ∧ ∀ h e, ∃ β ρ : ℍ[ℝ], (∀ c, D h (e, c) = h (e, c) + co c β + co c ρ) ∧
      ‖β‖ ≤ 2 * g * S3 ζ e * S3 h e ∧ ‖ρ‖ ≤ 16 * g ^ 2 * S3 ζ e ^ 2 * S3 h e ∧
      ∀ k, (∀ j ≠ k, ∀ a, h (a, j) = 0) → co k β = 0 := by
  have small := fun e => three_le hg (hS e)
  -- linear fields
  have Lt : ∀ v, ∃ L : WF m →L[ℝ] ℍ[ℝ], ∀ ζ, L ζ = g • tq ζ v := fun v =>
    lin_of_line _ fun ζ h s => by rw [tq_line, smul_add, smul_comm g s]
  have Lb : ∀ e, ∃ L : WF m →L[ℝ] ℍ[ℝ], ∀ ζ, L ζ = g • bq ζ e := fun e =>
    lin_of_line _ fun ζ h s => by rw [bq_line, smul_add, smul_comm g s]
  have dPw : ∀ e, DifferentiableAt ℝ (fun ζ : WF m => Pw g ζ e) ζ := fun e => by
    obtain ⟨L1, h1⟩ := Lt (src e); obtain ⟨L2, h2⟩ := Lt (tgt e); obtain ⟨L3, h3⟩ := Lb e
    have d1 : DifferentiableAt ℝ (fun ζ => qs (g • tq ζ (src e))) ζ := by
      simp only [← h1]
      exact (qs_diff (by rw [h1]; exact (small e).1.trans_lt (by norm_num))).comp ζ L1.differentiableAt
    have d2 : DifferentiableAt ℝ (fun ζ => qs (g • tq ζ (tgt e))) ζ := by
      simp only [← h2]
      exact (qs_diff (by rw [h2]; exact (small e).2.1.trans_lt (by norm_num))).comp ζ L2.differentiableAt
    have d3 : DifferentiableAt ℝ (fun ζ => qs (g • bq ζ e)) ζ := by
      simp only [← h3]
      exact (qs_diff (by rw [h3]; exact (small e).2.2.trans_lt (by norm_num))).comp ζ L3.differentiableAt
    obtain ⟨Ls, hLs⟩ : ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q, L q = star q := by
      obtain ⟨L, hL⟩ : ∃ L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ], ∀ q, L q = star q :=
        ⟨{ toFun := fun q => star q, map_add' := star_add, map_smul' := fun s q => by ext <;> simp }, fun _ => rfl⟩
      exact ⟨⟨L, L.continuous_of_finiteDimensional⟩, hL⟩
    have d4 : DifferentiableAt ℝ (fun ζ => star (qs (g • tq ζ (tgt e)))) ζ := by
      simp only [← hLs]; exact Ls.differentiableAt.comp ζ d2
    exact (d1.mul d3).mul d4
  obtain ⟨Lc, hLc⟩ : ∃ L : Fin 3 → ℍ[ℝ] →L[ℝ] ℝ, ∀ c q, L c q = co c q := by
    have : ∀ c, ∃ L : ℍ[ℝ] →L[ℝ] ℝ, ∀ q, L q = co c q := fun c => by
      obtain ⟨L, hL⟩ : ∃ L : ℍ[ℝ] →ₗ[ℝ] ℝ, ∀ q, L q = co c q := ⟨{ toFun := co c, map_add' := co_add c, map_smul' := fun s q => co_smul c s q }, fun _ => rfl⟩
      exact ⟨⟨L, L.continuous_of_finiteDimensional⟩, hL⟩
    choose L hL using this
    exact ⟨L, hL⟩
  have dPs : DifferentiableAt ℝ (Pz g) ζ := by
    rw [differentiableAt_euclidean]
    rintro ⟨e, c⟩
    have : (fun ζ : WF m => Pz g ζ (e, c)) = fun ζ => g⁻¹ * Lc c (Pw g ζ e) := by funext ζ; rw [hLc]; rfl
    rw [this]
    exact ((Lc c).differentiableAt.comp ζ (dPw e)).const_mul _
  refine ⟨fderiv ℝ (Pz g) ζ, dPs.hasFDerivAt, fun h e => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = g • tq ζ (src e) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ p, p = g • tq ζ (tgt e) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ p, p = g • bq ζ e := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ p, p = g • tq h (src e) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ p, p = g • tq h (tgt e) := ⟨_, rfl⟩
  obtain ⟨c', hc⟩ : ∃ p, p = g • bq h e := ⟨_, rfl⟩
  have p0 : p.re = 0 := hp ▸ smul_re0 (tq_re _ _)
  have q0 : q.re = 0 := hq ▸ smul_re0 (tq_re _ _)
  have w0 : w.re = 0 := hw ▸ smul_re0 (bq_re _ _)
  have a0 : a.re = 0 := ha ▸ smul_re0 (tq_re _ _)
  have b0 : b.re = 0 := hb ▸ smul_re0 (tq_re _ _)
  have c0 : c'.re = 0 := hc ▸ smul_re0 (bq_re _ _)
  have ln : HasDerivAt (fun s : ℝ => ζ + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add ζ
  obtain ⟨V, hV⟩ : ∃ V, HasDerivAt (fun s : ℝ => Pw g (ζ + s • h) e) V 0 := by
    have d := (dPw e).hasFDerivAt
    have e0 : ζ = ζ + (0 : ℝ) • h := by simp
    rw [e0] at d
    refine ⟨fderiv ℝ (fun ζ : WF m => Pw g ζ e) (ζ + (0 : ℝ) • h) h, ?_⟩
    exact d.comp_hasDerivAt (0 : ℝ) ln
  obtain ⟨B, hB⟩ : ∃ B, B = (a * w + p * c' - c' * q - w * b - a * q - p * b).im := ⟨_, rfl⟩
  have dB := Bq_deriv p q w a b c'
  rw [← hB] at dB
  obtain ⟨Li, hLi⟩ : ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q, L q = q.im := by
    obtain ⟨L, hL⟩ : ∃ L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ], ∀ q, L q = q.im :=
      ⟨{ toFun := fun q => q.im, map_add' := im_add', map_smul' := fun s q => by ext <;> simp }, fun _ => rfl⟩
    exact ⟨⟨L, L.continuous_of_finiteDimensional⟩, hL⟩
  have dVi : HasDerivAt (fun s : ℝ => (Pw g (ζ + s • h) e).im) V.im 0 := by
    have := Li.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hV
    rw [hLi] at this
    exact this.congr_of_eventuallyEq (.of_forall fun s => (hLi _).symm)
  have dl : HasDerivAt (fun s : ℝ => (w + s • c') + ((p + s • a) - (q + s • b))) (c' + (a - b)) 0 := by
    have k : ∀ x y : ℍ[ℝ], HasDerivAt (fun s : ℝ => x + s • y) y 0 := fun x y => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    exact (k w c').add ((k p a).sub (k q b))
  have dR : HasDerivAt (fun s : ℝ => Rq (p + s • a) (q + s • b) (w + s • c')) (V.im - (c' + (a - b)) - B) 0 := by
    refine ((dVi.sub dl).sub dB).congr_of_eventuallyEq (.of_forall fun s => ?_)
    change _ = (Pw g (ζ + s • h) e).im - _ - _
    unfold Pw Rq Jq
    rw [tq_line, tq_line, bq_line, smul_add, smul_add, smul_add, smul_comm g s, smul_comm g s, smul_comm g s,
      ← hp, ← hq, ← hw, ← ha, ← hb, ← hc]
    ext <;> simp <;> ring
  have eD : ∀ c, fderiv ℝ (Pz g) ζ h (e, c) = g⁻¹ * co c V := fun c => by
    have d := dPs.hasFDerivAt
    have e0 : ζ = ζ + (0 : ℝ) • h := by simp
    have d1 : HasDerivAt (fun s : ℝ => Pz g (ζ + s • h)) (fderiv ℝ (Pz g) ζ h) 0 := by
      rw [e0] at d
      have := d.comp_hasDerivAt (0 : ℝ) ln
      rwa [← e0] at this
    have d2 : HasDerivAt (fun s : ℝ => Pz g (ζ + s • h) (e, c)) (fderiv ℝ (Pz g) ζ h (e, c)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (e, c)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d1
    have d3 : HasDerivAt (fun s : ℝ => g⁻¹ * Lc c (Pw g (ζ + s • h) e)) (g⁻¹ * Lc c V) 0 :=
      ((Lc c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hV).const_mul _
    rw [hLc] at d3
    refine d2.unique (d3.congr_of_eventuallyEq (.of_forall fun s => ?_))
    change g⁻¹ * co c (Pw g (ζ + s • h) e) = g⁻¹ * Lc c (Pw g (ζ + s • h) e)
    rw [hLc]
  have sm := three_le hg (le_refl (g * S3 ζ e))
  rw [← hp, ← hq, ← hw] at sm
  have hs : ‖a‖ + ‖b‖ + ‖c'‖ = g * S3 h e := by
    rw [ha, hb, hc, sq_smul hg, sq_smul hg, sq_smul hg]; unfold S3; ring
  have bR := Rq_deriv (lt_of_le_of_lt (hS e) (by norm_num)) sm.1 sm.2.1 sm.2.2 p0 q0 w0 a0 b0 c0 dR
  have bB := Bq_deriv_le (a := a) (b := b) (c := c') sm.1 sm.2.1 sm.2.2
  rw [← hB, hs] at bB
  rw [hs] at bR
  have gi := inv_pos.2 hg
  refine ⟨g⁻¹ • B, g⁻¹ • (V.im - (c' + (a - b)) - B), fun c => ?_, ?_, ?_, fun k hk => ?_⟩
  · have z : c' + (a - b) = g • zq h e := by rw [zq_eq, hc, ha, hb, smul_add, smul_sub]
    rw [eD, co_smul, co_smul, co_sub, co_sub, z, co_smul, co_im, zq, co_iq]
    unfold cc; field_simp; ring
  · rw [norm_smul, Real.norm_of_nonneg gi.le, inv_mul_le_iff₀ hg]
    refine bB.trans (le_of_eq (by ring))
  · rw [norm_smul, Real.norm_of_nonneg gi.le, inv_mul_le_iff₀ hg]
    refine bR.trans (le_of_eq (by ring))
  · have tz : ∀ j ≠ k, ∀ v, co j (tq h v) = 0 := fun j hj v => by
      unfold tq; rw [co_iq]; unfold tl cc; simp [hk j hj]
    have bz : ∀ j ≠ k, ∀ e, co j (bq h e) = 0 := fun j hj e => by
      have a := tz j hj (src e); have b := tz j hj (tgt e)
      unfold tq at a b; rw [co_iq] at a b
      unfold bq; rw [co_iq]; unfold bl; rw [a, b]; unfold cc; simp [hk j hj]
    rw [co_smul, hB, Bq_diag k p0 q0 w0 a0 b0 c0 (fun j hj => by rw [ha, co_smul, tz j hj, mul_zero])
      (fun j hj => by rw [hb, co_smul, tz j hj, mul_zero]) (fun j hj => by rw [hc, co_smul, bz j hj, mul_zero]), mul_zero]

end P4
