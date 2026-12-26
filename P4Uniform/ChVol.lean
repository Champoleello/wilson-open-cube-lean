import P4Uniform.ChReg
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Change of variables for the chart
-/

open Quaternion Finset MeasureTheory

namespace P4
variable {m : ℕ} {g A B : ℝ}

/-- Region of moderate fields. -/
def Rg (m : ℕ) (A B : ℝ) : Set (WF m) := {ζ | Cl (bq ζ) ≤ A ∧ Gd ζ ≤ B}

theorem quad_convex {ι : Type*} [Fintype ι] (L : ι → WF m →L[ℝ] ℝ) (A : ℝ) : Convex ℝ {ζ : WF m | ∑ i, L i ζ ^ 2 ≤ A} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  calc _ ≤ ∑ i, (a * L i x ^ 2 + b * L i y ^ 2) := sum_le_sum fun i _ => by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hb' : b = 1 - a := by linarith
        subst hb'
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L i x - L i y))]
    _ = a * ∑ i, L i x ^ 2 + b * ∑ i, L i y ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ a * A + b * A := by gcongr
    _ = A := by rw [← add_mul, hab, one_mul]

theorem quad_closed {ι : Type*} [Fintype ι] (L : ι → WF m →L[ℝ] ℝ) (A : ℝ) : IsClosed {ζ : WF m | ∑ i, L i ζ ^ 2 ≤ A} :=
  isClosed_le (by fun_prop) continuous_const

theorem exists_forms (m : ℕ) : (∃ L : (Fin 3 × Face m) → WF m →L[ℝ] ℝ, ∀ ζ, Cl (bq ζ) = ∑ i, L i ζ ^ 2) ∧
    ∃ L : (Fin 3 × Edge m) → WF m →L[ℝ] ℝ, ∀ ζ, Gd ζ = ∑ i, L i ζ ^ 2 := by
  constructor
  · choose L hL using fun i : Fin 3 × Face m => lin_of_line (fun ζ : WF m => curl (cw i.1 (bq ζ)) i.2) fun ζ h s => by
      have : cw i.1 (bq (ζ + s • h)) = fun e => cw i.1 (bq ζ) e + s * cw i.1 (bq h) e := by
        funext e; unfold cw; rw [bq_line, co_add, co_smul]
      rw [this, curl_eq, curl_eq, curl_eq, smul_eq_mul]; ring
    exact ⟨L, fun ζ => by unfold Cl; rw [Fintype.sum_prod_type]; simp only [hL]⟩
  · choose L hL using fun i : Fin 3 × Edge m => lin_of_line (fun ζ : WF m => tl (cc i.1 ζ) (src i.2) - tl (cc i.1 ζ) (tgt i.2)) fun ζ h s => by
      have x : cc i.1 (ζ + s • h) = fun e => cc i.1 ζ e + s * cc i.1 h e := rfl
      rw [x, tl_line, tl_line, smul_eq_mul]; ring
    exact ⟨L, fun ζ => by rw [Gd_eq, Fintype.sum_prod_type]; simp only [hL]⟩

theorem Rg_convex : Convex ℝ (Rg m A B) := by
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := exists_forms m
  unfold Rg; simp only [hL, hL']
  exact (quad_convex L A).inter (quad_convex L' B)

theorem Rg_closed : IsClosed (Rg m A B) := by
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := exists_forms m
  unfold Rg; simp only [hL, hL']
  exact (quad_closed L A).inter (quad_closed L' B)

theorem cs2 {ι : Type*} [Fintype ι] (x y : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ∑ i, x i ^ 2 ≤ a ^ 2) (h2 : ∑ i, y i ^ 2 ≤ b ^ 2) :
    ∑ i, x i * y i ≤ a * b := by
  refine (abs_le_of_sq_le_sq' ((sum_mul_sq_le_sq_mul_sq univ x y).trans ?_) (by positivity)).2
  rw [mul_pow]; exact mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- The two smallness conditions on the region. -/
theorem Rg_small (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) {ζ : WF m}
    (hζ : ζ ∈ Rg m A B) : (∀ e, g * S3 ζ e ≤ 1 / 4) ∧
      ∀ h : WF m, 36 * g ^ 2 * ∑ e, S3 ζ e ^ 2 * S3 h e ^ 2 ≤ 1 / 4 * ‖h‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := hζ
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨t1, -, t4⟩ := tq_bounds hm ζ
  have sb := sup_le hm (bq ζ) (bq_re ζ)
  rw [EH_bq] at sb
  have b4 := N4_le hm (bq ζ) (bq_re ζ)
  rw [EH_bq] at b4
  have G0 := Gd_nonneg ζ; have C0 := Cl_nonneg (bq ζ)
  have mAB : A + B ≤ m * (A + B) := le_mul_of_one_le_left (by positivity) m1
  have sup : ∀ e, S3 ζ e ^ 2 ≤ 2187 * (A + B) := fun e => by
    have := S3_sq ζ e; have := t1 (src e); have := t1 (tgt e); have := sb e
    linarith
  constructor
  · intro e
    have := S3_nonneg ζ e
    refine le_of_sq_le_sq ?_ (by norm_num)
    have a : g ^ 2 * S3 ζ e ^ 2 ≤ g ^ 2 * (2187 * (m * (A + B))) := by gcongr; exact (sup e).trans (by linarith)
    rw [mul_pow]; linarith
  · intro h
    have f4 : ∑ e, (S3 ζ e ^ 2) ^ 2 ≤ (3 ^ 7 * √m * (A + B)) ^ 2 := by
      obtain ⟨a, b⟩ := sum_src_tgt (f := fun v => ‖tq ζ v‖ ^ 4) fun _ => by positivity
      calc _ ≤ ∑ e, 27 * (‖tq ζ (src e)‖ ^ 4 + ‖tq ζ (tgt e)‖ ^ 4 + ‖bq ζ e‖ ^ 4) := sum_le_sum fun e _ => by
            have := pow_le_pow_left₀ (sq_nonneg _) (S3_sq ζ e) 2
            nlinarith [sq_nonneg (‖tq ζ (src e)‖ ^ 2 - ‖tq ζ (tgt e)‖ ^ 2), sq_nonneg (‖tq ζ (src e)‖ ^ 2 - ‖bq ζ e‖ ^ 2), sq_nonneg (‖tq ζ (tgt e)‖ ^ 2 - ‖bq ζ e‖ ^ 2)]
        _ = 27 * (∑ e, ‖tq ζ (src e)‖ ^ 4 + ∑ e, ‖tq ζ (tgt e)‖ ^ 4 + N4 (bq ζ)) := by
            rw [← mul_sum, sum_add_distrib, sum_add_distrib]; rfl
        _ ≤ 27 * (6 * (3 ^ 9 * m * B ^ 2) + 9 ^ 5 * m * A ^ 2) := by
            have x1 : 3 ^ 9 * (m : ℝ) * Gd ζ ^ 2 ≤ 3 ^ 9 * m * B ^ 2 := by gcongr
            have x2 : 9 ^ 5 * (m : ℝ) * Cl (bq ζ) ^ 2 ≤ 9 ^ 5 * m * A ^ 2 := by gcongr
            linarith
        _ ≤ 3 ^ 14 * m * (A + B) ^ 2 := by
            have : 0 ≤ (m : ℝ) * (A * B) := by positivity
            have : 0 ≤ (m : ℝ) * A ^ 2 := by positivity
            have : 0 ≤ (m : ℝ) * B ^ 2 := by positivity
            nlinarith
        _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    obtain ⟨-, -, th⟩ := tq_bounds hm h
    have Gh := Gd_nonneg h
    obtain ⟨a, b⟩ := sum_src_tgt (f := fun v => ‖tq h v‖ ^ 4) fun _ => by positivity
    have tb : 3 * (3 ^ 9 * (m : ℝ) * Gd h ^ 2) = (3 ^ 5 * √m * Gd h) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have mm : √(m : ℝ) * √m = m := Real.mul_self_sqrt (by positivity)
    have c1 := cs2 (fun e => S3 ζ e ^ 2) (fun e => ‖tq h (src e)‖ ^ 2) (by positivity) (by positivity : 0 ≤ 3 ^ 5 * √m * Gd h) f4 (by
      rw [← tb]; refine le_trans (le_of_eq ?_) (a.trans (by gcongr)); exact sum_congr rfl fun _ _ => by ring)
    have c2 := cs2 (fun e => S3 ζ e ^ 2) (fun e => ‖tq h (tgt e)‖ ^ 2) (by positivity) (by positivity : 0 ≤ 3 ^ 5 * √m * Gd h) f4 (by
      rw [← tb]; refine le_trans (le_of_eq ?_) (b.trans (by gcongr)); exact sum_congr rfl fun _ _ => by ring)
    have e0 : 3 ^ 7 * √(m : ℝ) * (A + B) * (3 ^ 5 * √m * Gd h) = 3 ^ 12 * (m * (A + B)) * Gd h := by
      linear_combination 3 ^ 12 * (A + B) * Gd h * mm
    rw [e0] at c1 c2
    have c3 : ∑ e, S3 ζ e ^ 2 * ‖bq h e‖ ^ 2 ≤ 2187 * (m * (A + B)) * N2 (bq h) := by
      unfold N2; rw [mul_sum]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ((sup e).trans (by linarith)) (sq_nonneg _)
    have tot : ∑ e, S3 ζ e ^ 2 * S3 h e ^ 2 ≤ 3 * (2 * 3 ^ 12 * (m * (A + B)) * Gd h + 2187 * (m * (A + B)) * N2 (bq h)) := by
      calc _ ≤ ∑ e, 3 * (S3 ζ e ^ 2 * ‖tq h (src e)‖ ^ 2 + S3 ζ e ^ 2 * ‖tq h (tgt e)‖ ^ 2 + S3 ζ e ^ 2 * ‖bq h e‖ ^ 2) := sum_le_sum fun e _ => by
            have := mul_le_mul_of_nonneg_left (S3_sq h e) (sq_nonneg (S3 ζ e)); linarith
        _ = 3 * (∑ e, S3 ζ e ^ 2 * ‖tq h (src e)‖ ^ 2 + ∑ e, S3 ζ e ^ 2 * ‖tq h (tgt e)‖ ^ 2 + ∑ e, S3 ζ e ^ 2 * ‖bq h e‖ ^ 2) := by
            rw [← mul_sum, sum_add_distrib, sum_add_distrib]
        _ ≤ _ := by linarith
    have Nh := N2_nonneg (bq h)
    rw [norm_split h]
    have y : 0 ≤ (m : ℝ) * (A + B) := by positivity
    have tot2 : ∑ e, S3 ζ e ^ 2 * S3 h e ^ 2 ≤ 4000000 * (m * (A + B)) * (N2 (bq h) + Gd h) := by
      nlinarith [mul_nonneg y Gh, mul_nonneg y Nh]
    calc _ ≤ 36 * g ^ 2 * (4000000 * (m * (A + B)) * (N2 (bq h) + Gd h)) := by gcongr
      _ = 144000000 * (g ^ 2 * m * (A + B)) * (N2 (bq h) + Gd h) := by ring
      _ ≤ _ := by gcongr; linarith

/-- Jacobian. -/
noncomputable def Dj (g : ℝ) (ζ : WF m) : ℝ := |(fderiv ℝ (Pz g) ζ).det|

theorem measurable_Dj : Measurable (Dj (m := m) g) := by
  have : Continuous fun L : WF m →L[ℝ] WF m => |L.det| := ContinuousLinearMap.continuous_det.abs
  exact this.measurable.comp (measurable_fderiv ℝ _)

/-- **Change of variables in the chart.** -/
theorem chart_vol (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) :
    Set.InjOn (Pz g) (Rg m A B) ∧ MeasurableSet (Pz g '' Rg m A B) ∧
    (∀ ζ ∈ Rg m A B, 0 < Dj g ζ ∧ |Real.log (Dj g ζ)| ≤ 40000000 * g ^ 2 * T2 ζ) ∧
    ∀ F : WF m → ENNReal, ∫⁻ x in Pz g '' Rg m A B, F x = ∫⁻ ζ in Rg m A B, ENNReal.ofReal (Dj g ζ) * F (Pz g ζ) := by
  have J : ∀ ζ ∈ Rg m A B, _ := fun ζ hζ => Ps_jac hm hg (Rg_small hm hg hA hB hs hζ).1 (Rg_small hm hg hA hB hs hζ).2
  have hd : ∀ ζ ∈ Rg m A B, HasFDerivWithinAt (Pz g) (fderiv ℝ (Pz g) ζ) (Rg m A B) ζ := fun ζ hζ => by
    obtain ⟨D, hD, -⟩ := J ζ hζ
    exact hD.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have inj : Set.InjOn (Pz g) (Rg m A B) := by
    intro x hx y hy hxy
    have := Rg_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun ζ => Pz g ζ - ζ)
      (f' := fun ζ => fderiv ℝ (Pz g) ζ - ContinuousLinearMap.id ℝ _) (C := 1 / 2)
      (fun ζ hζ => (hd ζ hζ).sub (hasFDerivWithinAt_id _ _)) (fun ζ hζ => by
        obtain ⟨D, hD, h1, -⟩ := J ζ hζ
        rw [hD.fderiv]
        exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) h1) hx hy
    have e : Pz g y - y - (Pz g x - x) = -(y - x) := by rw [hxy]; abel
    rw [e, norm_neg] at this
    have z : ‖y - x‖ = 0 := by linarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 z)).symm
  have ms : MeasurableSet (Rg m A B) := Rg_closed.measurableSet
  refine ⟨inj, measurable_image_of_fderivWithin ms hd inj, fun ζ hζ => ?_, fun F => ?_⟩
  · obtain ⟨D, hD, -, h2, h3⟩ := J ζ hζ
    unfold Dj; rw [hD.fderiv]; exact ⟨abs_pos.2 h2, h3⟩
  · exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ms hd inj F

end P4
