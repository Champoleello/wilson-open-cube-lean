import P4Uniform.KnCub
import P4Uniform.KnWord

/-!
# The Wilson exponent: quadratic form, cubic term, remainder
-/

open Quaternion Finset

namespace P4
variable {m : ℕ} (n : NC m)

/-- Points `(x, x', y)` with three colours. -/
abbrev S3p (m : ℕ) := (Chord m × Fin 3) ⊕ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3)) → ℝ

/-- `N²` with three colours. -/
noncomputable abbrev N3 (s : S3p m) : ℝ := Nsq (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s

theorem N3_eq (s : S3p m) : N3 n s = ∑ c, N0 n (cl3 c s) := Nsq_cl n.μ (fun _ => 1) s

/-- Quaternion letters. -/
noncomputable def qL (w : Wo m) (j : Fin 4) (s : S3p m) : ℍ[ℝ] := iq fun c => Lt n w j (cl3 c s)

theorem sum_qL (w : Wo m) (s : S3p m) : qL n w 0 s + qL n w 1 s + qL n w 2 s + qL n w 3 s = iq fun c => Zt n w (cl3 c s) := by
  unfold qL Zt
  simp only [← iq_add]; congr 1; funext c; rw [LinearMap.sum_apply, Fin.sum_univ_four]

/-- One minus the real part of a word. -/
noncomputable def wv (g : ℝ) (w : Wo m) (s : S3p m) : ℝ :=
  1 - (qs (g • qL n w 0 s) * qs (g • qL n w 1 s) * qs (g • qL n w 2 s) * qs (g • qL n w 3 s)).re

theorem dq_smul (g : ℝ) (z p q : ℍ[ℝ]) : dq (g • z) (g • p) (g • q) = g ^ 3 * dq z p q := by
  unfold dq; rw [mul_sum]; exact sum_congr rfl fun c _ => by simp only [co_smul]; ring

/-- Cubic term of a word. -/
noncomputable def cw3 (w : Wo m) (s : S3p m) : ℝ :=
  ∑ p : Fin 6, dq (iq fun c => Zt n w (cl3 c s)) (qL n w (prs p).1 s) (qL n w (prs p).2 s)

theorem wv_exp {g : ℝ} (hg : 0 < g) (w : Wo m) (s : S3p m) (h : ∀ j, ‖g • qL n w j s‖ ≤ 1) :
    |wv n g w s / g ^ 2 - ((∑ c, Zt n w (cl3 c s) ^ 2) / 2 + g * cw3 n w s)| ≤ 40 * g ^ 2 * ∑ j, ‖qL n w j s‖ ^ 4 := by
  have r0 : ∀ j, (g • qL n w j s).re = 0 := fun j => smul_re0 (iq_re _)
  have e := word_exp (r0 0) (r0 1) (r0 2) (r0 3) (h 0) (h 1) (h 2) (h 3)
  have z : g • qL n w 0 s + g • qL n w 1 s + g • qL n w 2 s + g • qL n w 3 s = g • iq fun c => Zt n w (cl3 c s) := by
    rw [← sum_qL, smul_add, smul_add, smul_add]
  rw [z] at e
  simp only [dq_smul, norm_smul, Real.norm_of_nonneg hg.le, mul_pow] at e
  rw [norm_iq] at e
  have c3 : cw3 n w s = dq (iq fun c => Zt n w (cl3 c s)) (qL n w 0 s) (qL n w 1 s) + dq (iq fun c => Zt n w (cl3 c s)) (qL n w 0 s) (qL n w 2 s)
      + dq (iq fun c => Zt n w (cl3 c s)) (qL n w 0 s) (qL n w 3 s) + dq (iq fun c => Zt n w (cl3 c s)) (qL n w 1 s) (qL n w 2 s)
      + dq (iq fun c => Zt n w (cl3 c s)) (qL n w 1 s) (qL n w 3 s) + dq (iq fun c => Zt n w (cl3 c s)) (qL n w 2 s) (qL n w 3 s) := by
    unfold cw3; rw [Fin.sum_univ_six]; rfl
  have g2 : 0 < g ^ 2 := by positivity
  rw [← mul_le_mul_iff_right₀ g2, ← abs_of_pos g2, ← abs_mul, abs_of_pos g2]
  refine le_trans (le_of_eq ?_) (e.trans (le_of_eq ?_))
  · congr 1
    unfold wv; rw [c3]; field_simp; try ring
  · rw [Fin.sum_univ_four]
    try ring

variable (hm : 1 ≤ m)

theorem cubic_eq (s : S3p m) : ∑ w, ww w * cw3 n w s = -(QC n hm).P s := by
  unfold Cub.P Cub.t cw3 dq
  have e : ∀ c : Fin 3, ((∑ i : Wo m × Fin 6, (QC n hm).z i (cl3 c s) * (QC n hm).a i (cl3 (c + 1) s) * (QC n hm).b i (cl3 (c + 2) s))
      - ∑ i : Wo m × Fin 6, (QC n hm).z i (cl3 c s) * (QC n hm).a i (cl3 (c + 2) s) * (QC n hm).b i (cl3 (c + 1) s))
      = -∑ w, ww w * ∑ p : Fin 6, Zt n w (cl3 c s) * (Lt n w (prs p).1 (cl3 (c + 1) s) * Lt n w (prs p).2 (cl3 (c + 2) s)
        - Lt n w (prs p).1 (cl3 (c + 2) s) * Lt n w (prs p).2 (cl3 (c + 1) s)) := fun c => by
    rw [← sum_sub_distrib, Fintype.sum_prod_type, ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    change (-ww w * Zt n w (cl3 c s)) * _ * _ - (-ww w * Zt n w (cl3 c s)) * _ * _ = _
    change (-ww w * Zt n w (cl3 c s)) * Lt n w (prs p).1 (cl3 (c + 1) s) * Lt n w (prs p).2 (cl3 (c + 2) s)
      - (-ww w * Zt n w (cl3 c s)) * Lt n w (prs p).1 (cl3 (c + 2) s) * Lt n w (prs p).2 (cl3 (c + 1) s) = _
    ring
  simp only [e, sum_neg_distrib, neg_neg]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, sum_comm]
  unfold qL
  simp only [co_iq]

theorem four_iq (f : Fin 3 → ℝ) : ‖iq f‖ ^ 4 ≤ 3 * ∑ c, f c ^ 4 := by
  have : ‖iq f‖ ^ 4 = (∑ c, f c ^ 2) ^ 2 := by rw [← norm_iq]; ring
  rw [this]; simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (f 0 ^ 2 - f 1 ^ 2), sq_nonneg (f 0 ^ 2 - f 2 ^ 2), sq_nonneg (f 1 ^ 2 - f 2 ^ 2)]

theorem letters_four (s : S0 m) : ∑ w, ∑ j, Lt n w j s ^ 4 ≤ 13 * ∑ i, (QR n hm).f i s ^ 4 := by
  have sg2 : ∀ j, sgn j ^ 4 = 1 := fun j => by fin_cases j <;> norm_num [sgn]
  have e : ∑ i, (QR n hm).f i s ^ 4 = ∑ e, LA n e s ^ 4 + (∑ e, LB n e s ^ 4 + ∑ v, LT n v s ^ 4) := sum_site _
  have A0 : 0 ≤ ∑ e, LA n e s ^ 4 := by positivity
  have B0 : 0 ≤ ∑ e, LB n e s ^ 4 := by positivity
  have T0 : 0 ≤ ∑ v, LT n v s ^ 4 := by positivity
  rw [e, sum_comm, sum_congr rfl fun j (_ : j ∈ univ) => Fintype.sum_sum_type _, sum_add_distrib]
  have h1 : ∑ j, ∑ q : Face m × Fin 2, Lt n (.inl q) j s ^ 4 ≤ 12 * (∑ e, LA n e s ^ 4 + ∑ e, LB n e s ^ 4) := by
    have : ∀ j, ∑ q : Face m × Fin 2, Lt n (.inl q) j s ^ 4 ≤ 3 * (∑ e, LA n e s ^ 4 + ∑ e, LB n e s ^ 4) := fun j => by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, sum_add_distrib]
      have e0 : ∑ f, Lt n (.inl (f, 0)) j s ^ 4 = ∑ f, LA n (fedge f j) s ^ 4 := sum_congr rfl fun f _ => by
        change (sgn j * LA n (fedge f j) s) ^ 4 = _; rw [mul_pow, sg2, one_mul]
      have e1 : ∑ f, Lt n (.inl (f, 1)) j s ^ 4 = ∑ f, LB n (fedge f j) s ^ 4 := sum_congr rfl fun f _ => by
        change (sgn j * LB n (fedge f j) s) ^ 4 = _; rw [mul_pow, sg2, one_mul]
      rw [e0, e1]
      have x := sum_slot (G := fun e => LA n e s ^ 4) (fun e => by positivity) j
      have y := sum_slot (G := fun e => LB n e s ^ 4) (fun e => by positivity) j
      linarith
    refine (sum_le_sum fun j _ => this j).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h2 : ∑ j, ∑ e, Lt n (.inr e) j s ^ 4 ≤ 6 * ∑ v, LT n v s ^ 4 + ∑ e, LA n e s ^ 4 + ∑ e, LB n e s ^ 4 := by
    have v := sum_src_tgt (f := fun v => LT n v s ^ 4) fun v => by positivity
    have e0 : ∑ e, Lt n (.inr e) 0 s ^ 4 = ∑ e, LT n (src e) s ^ 4 := rfl
    have e1 : ∑ e, Lt n (.inr e) 1 s ^ 4 = ∑ e, LB n e s ^ 4 := rfl
    have e2 : ∑ e, Lt n (.inr e) 2 s ^ 4 = ∑ e, LT n (tgt e) s ^ 4 := sum_congr rfl fun e _ => by simp [Lt, Even.neg_pow (by decide : Even 4)]
    have e3 : ∑ e, Lt n (.inr e) 3 s ^ 4 = ∑ e, LA n e s ^ 4 := sum_congr rfl fun e _ => by simp [Lt, Even.neg_pow (by decide : Even 4)]
    rw [Fin.sum_univ_four, e0, e1, e2, e3]; linarith [v.1, v.2]
  linarith

/-- **Expansion of the exponent.** -/
theorem expo {g : ℝ} (hg : 0 < g) (s : S3p m) (h : ∀ w j, ‖g • qL n w j s‖ ≤ 1) :
    |∑ w, ww w * (wv n g w s / g ^ 2) - (N3 n s / 2 - g * (QC n hm).P s)| ≤ 1560 * g ^ 2 * (QR n hm).U s := by
  have w01 : ∀ w : Wo m, 0 ≤ ww w ∧ ww w ≤ 1 := fun w => by rcases w with w | w <;> norm_num [ww]
  have e1 : N3 n s / 2 - g * (QC n hm).P s = ∑ w, ww w * ((∑ c, Zt n w (cl3 c s) ^ 2) / 2 + g * cw3 n w s) := by
    simp only [mul_add, sum_add_distrib]
    have a : ∑ w, ww w * ((∑ c, Zt n w (cl3 c s) ^ 2) / 2) = N3 n s / 2 := by
      rw [N3_eq, sum_div]
      simp only [← Zt_sum, sum_div, mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun c _ => sum_congr rfl fun w _ => by ring
    have b : ∑ w, ww w * (g * cw3 n w s) = g * ∑ w, ww w * cw3 n w s := by rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    rw [a, b, cubic_eq n hm]; ring
  rw [e1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have one : ∀ w, |ww w * (wv n g w s / g ^ 2) - ww w * ((∑ c, Zt n w (cl3 c s) ^ 2) / 2 + g * cw3 n w s)|
      ≤ 40 * g ^ 2 * ∑ j, 3 * ∑ c, Lt n w j (cl3 c s) ^ 4 := fun w => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (w01 w).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (w01 w).2).trans ((wv_exp n hg w s (h w)).trans ?_)
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => four_iq _) (by positivity)
  refine (sum_le_sum fun w _ => one w).trans ?_
  have re : ∑ w, 40 * g ^ 2 * ∑ j, 3 * ∑ c, Lt n w j (cl3 c s) ^ 4 = 120 * g ^ 2 * ∑ c, ∑ w, ∑ j, Lt n w j (cl3 c s) ^ 4 := by
    simp only [mul_sum]
    rw [sum_comm' (s := univ) (t := fun _ : Wo m => (univ : Finset (Fin 4))) (t' := univ) (s' := fun _ => univ) (by simp)]
    simp only [← mul_sum]
    have : ∀ f : Fin 4 → Wo m → Fin 3 → ℝ, ∑ j, ∑ w, ∑ c, f j w c = ∑ c, ∑ w, ∑ j, f j w c := fun f => by
      rw [sum_comm' (s := univ) (t := fun _ : Fin 4 => (univ : Finset (Wo m))) (t' := univ) (s' := fun _ => univ) (by simp)]
      rw [sum_congr rfl fun w _ => sum_comm, sum_comm]
    rw [← this]; simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [re]
  have fin : ∑ c, ∑ w, ∑ j, Lt n w j (cl3 c s) ^ 4 ≤ 13 * (QR n hm).U s := by
    refine (sum_le_sum fun c _ => letters_four n hm (cl3 c s)).trans ?_
    rw [← mul_sum]; unfold Qua.U
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => sum_le_sum fun i _ => ?_) (by norm_num)
    linarith [sq_nonneg ((QR n hm).f i (cl3 c s))]
  calc _ ≤ 120 * g ^ 2 * (13 * (QR n hm).U s) := mul_le_mul_of_nonneg_left fin (by positivity)
    _ = _ := by ring

end P4
