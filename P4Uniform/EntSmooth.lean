import P4Uniform.EntGauss
import P4Uniform.EntStep

/-!
# Second order expansion of a Gaussian average

`smooth`: for bounded measurable `G` and `r ≥ δ`, the average `u ↦ ∫ G(x + r y + u) dγ(y)` has a second order
expansion at `u = 0` with a cubic remainder, with constants depending only on `δ` and the bound of `G`.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4

variable {ι : Type*} [Fintype ι]

theorem dot_le (a y : ι → ℝ) : |∑ i, a i * y i| ≤ Fintype.card ι * (‖a‖ * ‖y‖) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ (univ : Finset ι), |a i * y i| ≤ ‖a‖ * ‖y‖ := fun i _ => by
    rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
  exact (sum_le_sum this).trans (by rw [sum_const, card_univ, nsmul_eq_mul])

theorem exp_three (s : ℝ) : |Real.exp s - 1 - s - s ^ 2 / 2| ≤ |s| ^ 3 * Real.exp |s| := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp (s : ℂ) 3
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  refine le_trans (le_of_eq ?_) this
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  simp [Finset.sum_range_succ, Nat.factorial]; ring

/-- Pointwise remainder. -/
theorem taylor_pt {n α Y θ η : ℝ} (n1 : 1 ≤ n) (a0 : 0 ≤ α) (a1 : α ≤ 1) (Y1 : 1 ≤ Y)
    (h1 : |θ| ≤ n * (α * Y)) (h2 : 0 ≤ η) (h3 : η ≤ n * α ^ 2) :
    |Real.exp (θ - η) - (1 + θ + (θ ^ 2 / 2 - η))| ≤ α ^ 3 * (10 * n ^ 3 * Y ^ 3 * Real.exp (2 * n * Y)) := by
  have hs : |θ - η| ≤ 2 * n * Y * α := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h2]
    have : n * α ^ 2 ≤ n * (α * Y) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    linarith
  have hs' : |θ - η| ≤ 2 * n * Y := hs.trans (mul_le_of_le_one_right (by positivity) a1)
  have A := exp_three (θ - η)
  have B : |θ - η| ^ 3 * Real.exp |θ - η| ≤ (2 * n * Y * α) ^ 3 * Real.exp (2 * n * Y) :=
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 3) (Real.exp_le_exp.2 hs') (Real.exp_pos _).le (by positivity)
  have e : Real.exp (θ - η) - (1 + θ + (θ ^ 2 / 2 - η))
      = (Real.exp (θ - η) - 1 - (θ - η) - (θ - η) ^ 2 / 2) + (η ^ 2 / 2 - θ * η) := by ring
  have E1 : 1 ≤ Real.exp (2 * n * Y) := Real.one_le_exp (by positivity)
  have t0 : |θ * η| ≤ n ^ 3 * Y ^ 3 * α ^ 3 := by
    rw [abs_mul, abs_of_nonneg h2]
    calc |θ| * η ≤ n * (α * Y) * (n * α ^ 2) := mul_le_mul h1 h3 h2 (by positivity)
      _ = n ^ 2 * Y * α ^ 3 := by ring
      _ ≤ n ^ 3 * Y ^ 3 * α ^ 3 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
        · exact pow_le_pow_right₀ n1 (by norm_num)
        · exact le_self_pow₀ Y1 (by norm_num)
  have t1 : η ^ 2 ≤ n ^ 3 * Y ^ 3 * α ^ 3 := by
    calc η ^ 2 ≤ (n * α ^ 2) ^ 2 := pow_le_pow_left₀ h2 h3 2
      _ = n ^ 2 * 1 * α ^ 4 := by ring
      _ ≤ n ^ 3 * Y ^ 3 * α ^ 3 := by
        refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_ (by positivity) (by positivity)
        · exact pow_le_pow_right₀ n1 (by norm_num)
        · exact one_le_pow₀ Y1
        · exact pow_le_pow_of_le_one a0 a1 (by norm_num)
  have X : 0 ≤ n ^ 3 * Y ^ 3 * α ^ 3 := by positivity
  have X2 := le_mul_of_one_le_right X E1
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have t2 : |η ^ 2 / 2 - θ * η| ≤ 2 * (n ^ 3 * Y ^ 3 * α ^ 3) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ η ^ 2 / 2)]; linarith
  calc _ ≤ (2 * n * Y * α) ^ 3 * Real.exp (2 * n * Y) + 2 * (n ^ 3 * Y ^ 3 * α ^ 3 * Real.exp (2 * n * Y)) := by
        linarith
    _ = _ := by ring

theorem cube_exp (n : ℝ) (_ : 0 ≤ n) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ 3 * Real.exp (2 * n * (1 + t)) ≤ A * Real.exp (1 / 4 * t ^ 2) := by
  obtain ⟨A, A1, h⟩ := poly_le_exp one_pos
  refine ⟨A * Real.exp (2 * n + (2 * n + 1) ^ 2), by positivity, fun t ht => ?_⟩
  have a : (1 + t) ^ 3 ≤ A * Real.exp t := by
    refine (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 4)).trans ?_
    simpa using h t ht
  calc _ ≤ A * Real.exp t * Real.exp (2 * n * (1 + t)) := mul_le_mul_of_nonneg_right a (Real.exp_pos _).le
    _ = A * Real.exp (t + 2 * n * (1 + t)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ A * Real.exp (2 * n + (2 * n + 1) ^ 2 + 1 / 4 * t ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t / 2 - (2 * n + 1))])) (by linarith)
    _ = _ := by rw [Real.exp_add (2 * n + _)]; ring

/-- Quadratic form of a matrix. -/
def qfE (H : ι → ι → ℝ) (u v : ι → ℝ) : ℝ := ∑ i, ∑ j, H i j * (u i * v j)

theorem qf_le {H : ι → ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i j, |H i j| ≤ K) (u v : ι → ℝ) :
    |qfE H u v| ≤ (Fintype.card ι) ^ 2 * K * (‖u‖ * ‖v‖) := by
  unfold qfE
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ (univ : Finset ι), |∑ j, H i j * (u i * v j)| ≤ Fintype.card ι * (K * (‖u‖ * ‖v‖)) := fun i _ => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ (univ : Finset ι), |H i j * (u i * v j)| ≤ K * (‖u‖ * ‖v‖) := fun j _ => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (h i j) (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg _))
        (by positivity) hK
    exact (sum_le_sum this).trans (by rw [sum_const, card_univ, nsmul_eq_mul])
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

theorem smooth_unit [DecidableEq ι] (B : ℝ) (hB : 0 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧ ∀ Φ : (ι → ℝ) → ℝ, Measurable Φ →
    (∀ y, |Φ y| ≤ B) → ∃ (g : ι → ℝ) (H : ι → ι → ℝ), (∀ i, |g i| ≤ K) ∧ (∀ i j, |H i j| ≤ K) ∧
      ∀ a : ι → ℝ, |(∫ y, Φ (y + a) ∂gm ι) - (∫ y, Φ y ∂gm ι) - (∑ i, g i * a i) - qfE H a a / 2| ≤ K * ‖a‖ ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι + 1 := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by rw [hn]; have : (0 : ℝ) ≤ Fintype.card ι := by positivity
                        linarith
  have cn : (Fintype.card ι : ℝ) ≤ n := by rw [hn]; linarith
  obtain ⟨A, A0, hA⟩ := cube_exp n (by linarith)
  obtain ⟨w, hw⟩ : ∃ w : (ι → ℝ) → ℝ, w = fun y => Real.exp (1 / 4 * ‖y‖ ^ 2) := ⟨_, rfl⟩
  have iw : Integrable w (gm ι) := by rw [hw]; exact exp_nsq_int (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ y, w y ∂gm ι := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM, hw]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  have w1 : ∀ y, 1 ≤ w y := fun y => by rw [hw]; exact Real.one_le_exp (by positivity)
  have wsq : ∀ y, ‖y‖ ^ 2 ≤ 4 * w y := fun y => by
    rw [hw]; have := Real.add_one_le_exp (1 / 4 * ‖y‖ ^ 2); dsimp only; linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 10 * n ^ 3 * A := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = B * 5 * M := ⟨_, rfl⟩
  have K10 : 0 ≤ K1 := by rw [hK1]; positivity
  have dom : ∀ {Φ f : (ι → ℝ) → ℝ} {c : ℝ}, Measurable Φ → (∀ y, |Φ y| ≤ B) → Measurable f →
      (∀ y, |f y| ≤ c * w y) → Integrable (fun y => Φ y * f y) (gm ι) ∧ |∫ y, Φ y * f y ∂gm ι| ≤ B * c * M := by
    intro Φ f c mΦ bΦ mf bf
    have p : ∀ y, |Φ y * f y| ≤ B * c * w y := fun y => by
      rw [abs_mul, mul_assoc]; exact mul_le_mul (bΦ y) (bf y) (abs_nonneg _) hB
    have i : Integrable (fun y => Φ y * f y) (gm ι) := (iw.const_mul (B * c)).mono' (mΦ.mul mf).aestronglyMeasurable
      (.of_forall p)
    refine ⟨i, (norm_integral_le_integral_norm (μ := gm ι) fun y => Φ y * f y).trans ?_⟩
    rw [hM, ← integral_const_mul]
    exact integral_mono i.norm (iw.const_mul _) p
  refine ⟨B * R * M + 2 * B + n * K1 + n ^ 2 * K1 + K1, by positivity, fun Φ mΦ bΦ => ?_⟩
  have m1 : ∀ i : ι, Measurable fun y : ι → ℝ => y i := fun i => measurable_pi_apply i
  have D0 := dom (f := fun _ => 1) (c := 1) mΦ bΦ measurable_const fun y => by rw [abs_one, one_mul]; exact w1 y
  have D1 : ∀ i, _ := fun i => dom (f := fun y => y i) (c := 5) mΦ bΦ (m1 i) fun y => by
    have a := norm_le_pi_norm y i
    rw [Real.norm_eq_abs] at a
    nlinarith [wsq y, w1 y, sq_nonneg (‖y‖ - 1)]
  have D2 : ∀ i j, _ := fun i j => dom (f := fun y => y i * y j - if i = j then 1 else 0) (c := 5) mΦ bΦ
      (((m1 i).mul (m1 j)).sub_const _) fun y => by
    have a := norm_le_pi_norm y i
    have b := norm_le_pi_norm y j
    rw [Real.norm_eq_abs] at a b
    have c : |y i * y j| ≤ ‖y‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul a b (abs_nonneg _) (norm_nonneg _)
    have d : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    refine (abs_sub _ _).trans ?_
    linarith [wsq y, w1 y]
  refine ⟨fun i => ∫ y, Φ y * y i ∂gm ι, fun i j => ∫ y, Φ y * (y i * y j - if i = j then 1 else 0) ∂gm ι,
    fun i => (D1 i).2.trans ?_, fun i j => (D2 i j).2.trans ?_, fun a => ?_⟩
  · rw [← hK1]; have : 0 ≤ B * R * M + 2 * B + n * K1 + n ^ 2 * K1 := by positivity
    linarith
  · rw [← hK1]; have : 0 ≤ B * R * M + 2 * B + n * K1 + n ^ 2 * K1 := by positivity
    linarith
  -- the two polynomials
  have P1 : Integrable (fun y => Φ y * ∑ i, a i * y i) (gm ι)
      ∧ ∫ y, Φ y * ∑ i, a i * y i ∂gm ι = ∑ i, (∫ y, Φ y * y i ∂gm ι) * a i := by
    have e : ∀ y, Φ y * ∑ i, a i * y i = ∑ i, Φ y * y i * a i := fun y => by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [e]
    refine ⟨integrable_finsetSum _ fun i _ => (D1 i).1.mul_const _, ?_⟩
    rw [integral_finsetSum _ fun i _ => (D1 i).1.mul_const _]
    exact sum_congr rfl fun i _ => integral_mul_const _ _
  have P2 : Integrable (fun y => Φ y * ((∑ i, a i * y i) ^ 2 - ∑ i, a i ^ 2)) (gm ι)
      ∧ ∫ y, Φ y * ((∑ i, a i * y i) ^ 2 - ∑ i, a i ^ 2) ∂gm ι
        = qfE (fun i j => ∫ y, Φ y * (y i * y j - if i = j then 1 else 0) ∂gm ι) a a := by
    have e : ∀ y, Φ y * ((∑ i, a i * y i) ^ 2 - ∑ i, a i ^ 2)
        = ∑ i, ∑ j, Φ y * (y i * y j - if i = j then 1 else 0) * (a i * a j) := fun y => by
      have e1 : ∑ i, a i ^ 2 = ∑ i, ∑ j, (if i = j then 1 else 0) * (a i * a j) :=
        sum_congr rfl fun i _ => by simp [sq]
      rw [e1, sq, sum_mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have I : ∀ i ∈ (univ : Finset ι), Integrable (fun y => ∑ j, Φ y * (y i * y j - if i = j then 1 else 0)
        * (a i * a j)) (gm ι) := fun i _ => integrable_finsetSum _ fun j _ => (D2 i j).1.mul_const _
    simp only [e]
    refine ⟨integrable_finsetSum _ I, ?_⟩
    rw [integral_finsetSum _ I]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (D2 i j).1.mul_const _]
    exact sum_congr rfl fun j _ => integral_mul_const _ _
  have a0 := norm_nonneg a
  have gB : |∑ i, (∫ y, Φ y * y i ∂gm ι) * a i| ≤ n * K1 * ‖a‖ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ (univ : Finset ι), |(∫ y, Φ y * y i ∂gm ι) * a i| ≤ K1 * ‖a‖ := fun i _ => by
      rw [abs_mul, hK1]; exact mul_le_mul (D1 i).2 (norm_le_pi_norm a i) (abs_nonneg _) (by rw [← hK1]; exact K10)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right cn (by positivity)
  have hB' := qf_le (H := fun i j => ∫ y, Φ y * (y i * y j - if i = j then 1 else 0) ∂gm ι) K10
    (fun i j => by rw [hK1]; exact (D2 i j).2) a a
  have hB2 : (Fintype.card ι : ℝ) ^ 2 * K1 * (‖a‖ * ‖a‖) ≤ n ^ 2 * K1 * ‖a‖ ^ 2 := by
    rw [sq ‖a‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cn 2) K10)
      (by positivity)
  rcases le_or_gt ‖a‖ 1 with h1 | h1
  · -- small shift
    have pt : ∀ y : ι → ℝ, |Real.exp (∑ i, a i * y i - (∑ i, a i ^ 2) / 2)
        - (1 + ∑ i, a i * y i + ((∑ i, a i * y i) ^ 2 / 2 - (∑ i, a i ^ 2) / 2))| ≤ ‖a‖ ^ 3 * R * w y := fun y => by
      have t := taylor_pt (θ := ∑ i, a i * y i) (η := (∑ i, a i ^ 2) / 2) (α := ‖a‖) (Y := 1 + ‖y‖) n1 a0 h1
        (by linarith [norm_nonneg y]) ?_ (by have : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
                                             linarith) ?_
      · refine t.trans ?_
        have := mul_le_mul_of_nonneg_left (hA ‖y‖ (norm_nonneg _)) (show 0 ≤ ‖a‖ ^ 3 * (10 * n ^ 3) by positivity)
        rw [hR, hw]; dsimp only
        linarith
      · refine (dot_le a y).trans ?_
        have := norm_nonneg y
        exact mul_le_mul cn (mul_le_mul_of_nonneg_left (by linarith) a0) (by positivity) (by linarith)
      · have := (le_abs_self _).trans (dot_le a a)
        have e : ∑ i, a i ^ 2 = ∑ i, a i * a i := sum_congr rfl fun _ _ => sq _
        have t2 := mul_le_mul_of_nonneg_right cn (show 0 ≤ ‖a‖ * ‖a‖ by positivity)
        have : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        rw [sq ‖a‖]; linarith
    have me2 : Measurable fun y : ι → ℝ => Real.exp (∑ i, a i * y i - (∑ i, a i ^ 2) / 2)
        - (1 + ∑ i, a i * y i + ((∑ i, a i * y i) ^ 2 / 2 - (∑ i, a i ^ 2) / 2)) := by fun_prop
    have D3 := dom (c := ‖a‖ ^ 3 * R) mΦ bΦ me2 pt
    have ex : (∫ y, Φ (y + a) ∂gm ι) - (∫ y, Φ y ∂gm ι) - (∑ i, (∫ y, Φ y * y i ∂gm ι) * a i)
        - qfE (fun i j => ∫ y, Φ y * (y i * y j - if i = j then 1 else 0) ∂gm ι) a a / 2
        = ∫ y, Φ y * (Real.exp (∑ i, a i * y i - (∑ i, a i ^ 2) / 2)
        - (1 + ∑ i, a i * y i + ((∑ i, a i * y i) ^ 2 / 2 - (∑ i, a i ^ 2) / 2))) ∂gm ι := by
      have iΦ : Integrable Φ (gm ι) := by simpa using D0.1
      have s : ∀ y, Φ y * Real.exp (∑ i, a i * y i - (∑ i, a i ^ 2) / 2)
          = 1 * (Φ y * (Real.exp (∑ i, a i * y i - (∑ i, a i ^ 2) / 2)
        - (1 + ∑ i, a i * y i + ((∑ i, a i * y i) ^ 2 / 2 - (∑ i, a i ^ 2) / 2))))
          + (1 * Φ y + (1 / 2 * (Φ y * ((∑ i, a i * y i) ^ 2 - ∑ i, a i ^ 2)) + Φ y * ∑ i, a i * y i)) :=
        fun y => by ring
      rw [int_shift a Φ]
      simp only [s]
      rw [(EntData.int_lin D3.1 iΦ P2.1 P1.1 _ _ _).2, P1.2, P2.2]
      ring
    rw [ex]
    refine D3.2.trans ?_
    have : 0 ≤ (2 * B + n * K1 + n ^ 2 * K1 + K1) * ‖a‖ ^ 3 := by positivity
    linarith
  · -- large shift
    have b0 : ∀ v : ι → ℝ, |∫ y, Φ (y + v) ∂gm ι| ≤ B := fun v => by
      refine (norm_integral_le_of_norm_le_const (μ := gm ι) (f := fun y => Φ (y + v)) (C := B)
        (.of_forall fun y => bΦ _)).trans ?_
      simp
    have b1 := b0 a
    have b2 := b0 0
    simp only [add_zero] at b2
    have p1 : ‖a‖ ≤ ‖a‖ ^ 3 := le_self_pow₀ h1.le (by norm_num)
    have p2 : ‖a‖ ^ 2 ≤ ‖a‖ ^ 3 := pow_le_pow_right₀ h1.le (by norm_num)
    have p3 : 1 ≤ ‖a‖ ^ 3 := one_le_pow₀ h1.le
    have q1 : n * K1 * ‖a‖ ≤ n * K1 * ‖a‖ ^ 3 := mul_le_mul_of_nonneg_left p1 (by positivity)
    have q2 : n ^ 2 * K1 * ‖a‖ ^ 2 ≤ n ^ 2 * K1 * ‖a‖ ^ 3 := mul_le_mul_of_nonneg_left p2 (by positivity)
    have q3 : 2 * B * 1 ≤ 2 * B * ‖a‖ ^ 3 := mul_le_mul_of_nonneg_left p3 (by positivity)
    have q4 : 0 ≤ (B * R * M + K1) * ‖a‖ ^ 3 := by positivity
    have q5 : 0 ≤ n ^ 2 * K1 * ‖a‖ ^ 3 := by positivity
    have r1 := abs_le.1 b1
    have r2 := abs_le.1 b2
    have r3 := abs_le.1 gB
    have r4 := abs_le.1 (hB'.trans hB2)
    rw [abs_le]
    constructor <;> linarith

end P4
