import P4Uniform.EntAvg

/-!
# One small step of the flow

If `G'` dominates every translate of `G` up to the quadratic cost, one small Gaussian step costs at most the
change of the averages, up to `s³`.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace EntData
variable (D : EntData ι κ)

set_option maxHeartbeats 1600000 in
theorem small [DecidableEq ι] (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) : ∃ A s0 : ℝ, 0 ≤ A ∧ 0 < s0 ∧ s0 ≤ 1 ∧
    ∀ s, 0 < s → s ≤ s0 → ∀ r, δ ≤ r → r ≤ 1 → ∀ G G' : (ι → ℝ) → ℝ, Measurable G → Measurable G' →
    (∀ y, |G y| ≤ B) → (∀ y, |G' y| ≤ B) → (∀ y v, G (y + s ^ 2 • v) - s ^ 2 * D.qb v v / 2 ≤ G' y) →
    ∀ x, ∀ h k : (κ → ℝ) → ℝ≥0∞, Measurable h → Measurable k → ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1 → ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1 →
      ∫⁻ z, h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (Wg G r (x + s • z))) ∂gm ι
        ≤ ENNReal.ofReal (Real.exp (Wg G' (√(r ^ 2 + s ^ 2)) x + A * s ^ 3)) := by
  obtain ⟨K, K0, hK⟩ := smooth_r (ι := ι) B δ hB hδ
  obtain ⟨S, S0, hS⟩ := D.solve
  obtain ⟨V, hV⟩ : ∃ V, V = S * K := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; positivity
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have c0 := D.c0
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * B + (n * K) ^ 2 / (2 * D.c) + n * K * V + n ^ 2 * K * (1 + V) ^ 2 + 4 * K * (1 + V) ^ 3 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨A, s0, A0, h0, h1, st⟩ := D.step M M0
  obtain ⟨P, hP⟩ : ∃ P, P = ∫ z : ι → ℝ, (1 + ‖z‖ ^ 2) ^ 2 ∂gm ι := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact integral_nonneg fun _ => by positivity
  refine ⟨A + M * P, s0, by positivity, h0, h1, fun s sp hs r r1 r2 G G' mG mG' bG bG' dom x h k mh mk nh nk => ?_⟩
  have s1 := hs.trans h1
  have r0 : 0 < r := hδ.trans_le r1
  obtain ⟨g, H, bg, bH, T⟩ := hK r r1 r2 G mG bG x
  obtain ⟨v, ev, nv⟩ := hS g
  have nv : ‖v‖ ≤ V := by
    rw [hV]; exact nv.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg K0).2 bg) S0)
  have mW := measurable_Wg mG r
  obtain ⟨h', k', mh', mk', nh', nk', sh⟩ := D.shift (s • v) mh mk
  rw [sh (fun z => Wg G r (x + s • z)) (mW.comp (by fun_prop))]
  obtain ⟨E, hE⟩ : ∃ E : (ι → ℝ) → ℝ, E = fun z => Wg G r (x + (s • z + s ^ 2 • v)) - Wg G r x - s * (∑ i, g i * z i)
      - s ^ 2 * (∑ i, g i * v i) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (ι → ℝ) → ℝ, q = fun z => (∑ i, g i * v i) / 2 + qfE H z z / 2 := ⟨_, rfl⟩
  have mE : Measurable E := by
    rw [hE]; exact (((mW.comp (by fun_prop)).sub_const _).sub (by fun_prop)).sub_const _
  have mq : Measurable q := by rw [hq]; unfold qfE; fun_prop
  have eE : ∀ z, Wg G r (x + s • (z + s • v)) - D.qb (s • v) z - D.qb (s • v) (s • v) / 2 = Wg G r x + E z := fun z => by
    rw [hE, D.qb_smul_left, D.qb_smul_left, D.qb_smul_right, ev, ev]
    have : s • (z + s • v) = s • z + s ^ 2 • v := by rw [smul_add, smul_smul, sq]
    rw [this]; ring
  have gv : |∑ i, g i * v i| ≤ n * K * V := by
    refine (dot_abs K0 bg v).trans ?_
    rw [← hn]; exact mul_le_mul_of_nonneg_left nv (by positivity)
  have qz : ∀ a b : ι → ℝ, |qfE H a b| ≤ n ^ 2 * K * (‖a‖ * ‖b‖) := fun a b => by rw [hn]; exact qf_le K0 bH a b
  have bq : ∀ z, |q z| ≤ M * (1 + ‖z‖ ^ 2) := fun z => by
    have a := abs_le.1 (qz z z); have b := abs_le.1 gv
    have e : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    have m1 : n ^ 2 * K + n * K * V ≤ M := by
      rw [hM]
      have : n ^ 2 * K * 1 ≤ n ^ 2 * K * (1 + V) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
      have : 0 ≤ (n * K) ^ 2 / (2 * D.c) := by positivity
      have : 0 ≤ 4 * K * (1 + V) ^ 3 := by positivity
      linarith
    have m2 := mul_le_mul_of_nonneg_right m1 (show 0 ≤ 1 + ‖z‖ ^ 2 by linarith)
    have u1 : 0 ≤ n ^ 2 * K := by positivity
    have u2 : 0 ≤ n * K * V := by positivity
    have u3 := mul_nonneg u1 e
    have u4 := mul_nonneg u2 e
    rw [hq, abs_le]; dsimp only
    constructor <;> nlinarith
  have bE : ∀ z, |E z| ≤ M + D.c / 2 * ‖z‖ ^ 2 := fun z => by
    have a1 := abs_le.1 (Wg_le bG r (x + (s • z + s ^ 2 • v)))
    have a2 := abs_le.1 (Wg_le bG r x)
    have a3 : |s * ∑ i, g i * z i| ≤ (n * K) ^ 2 / (2 * D.c) + D.c / 2 * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_of_pos sp]
      have := dot_abs K0 bg z
      rw [← hn] at this
      calc s * |∑ i, g i * z i| ≤ 1 * (n * K * ‖z‖) := mul_le_mul s1 this (abs_nonneg _) zero_le_one
        _ ≤ _ := by
          have := div_nonneg (sq_nonneg (n * K - D.c * ‖z‖)) (by positivity : 0 ≤ 2 * D.c)
          have e : (n * K - D.c * ‖z‖) ^ 2 / (2 * D.c) = (n * K) ^ 2 / (2 * D.c) + D.c / 2 * ‖z‖ ^ 2 - n * K * ‖z‖ := by
            field_simp; ring
          linarith
    have a4 : |s ^ 2 * (∑ i, g i * v i) / 2| ≤ n * K * V := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos sp 2), abs_two]
      have : s ^ 2 * |∑ i, g i * v i| ≤ 1 * (n * K * V) :=
        mul_le_mul (pow_le_one₀ sp.le s1) gv (abs_nonneg _) zero_le_one
      have : 0 ≤ n * K * V := by positivity
      linarith
    have a3 := abs_le.1 a3; have a4 := abs_le.1 a4
    have : 0 ≤ n ^ 2 * K * (1 + V) ^ 2 := by positivity
    have : 0 ≤ 4 * K * (1 + V) ^ 3 := by positivity
    rw [hE, hM, abs_le]; dsimp only
    constructor <;> linarith
  have bEq : ∀ z, |E z - s ^ 2 * q z| ≤ M * s ^ 3 * (1 + ‖z‖ ^ 2) ^ 2 := fun z => by
    have t := T (s • z + s ^ 2 • v)
    have z0 := norm_nonneg z
    have e1 : ∑ i, g i * (s • z + s ^ 2 • v) i = s * (∑ i, g i * z i) + s ^ 2 * ∑ i, g i * v i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have nu : ‖s • z + s ^ 2 • v‖ ≤ s * (‖z‖ + V) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg sp.le, Real.norm_of_nonneg (by positivity)]
      have : s ^ 2 * ‖v‖ ≤ s * V := by
        rw [sq, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ sp.le
        exact (mul_le_of_le_one_left (norm_nonneg _) s1).trans nv
      linarith
    have nu3 : K * ‖s • z + s ^ 2 • v‖ ^ 3 ≤ 4 * K * (1 + V) ^ 3 * (s ^ 3 * (1 + ‖z‖ ^ 2) ^ 2) := by
      have := (pow_le_pow_left₀ (norm_nonneg _) nu 3)
      rw [mul_pow] at this
      have := mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (cube_poly z0 V0) (by positivity))) K0
      refine this.trans (le_of_eq (by ring))
    have q1 : |s ^ 3 * (qfE H z v + qfE H v z) + s ^ 4 * qfE H v v| ≤ 2 * (n ^ 2 * K * (1 + V) ^ 2 * (s ^ 3 * (1 + ‖z‖ ^ 2) ^ 2)) := by
      have a := abs_le.1 (qz z v); have b := abs_le.1 (qz v z); have c := qz v v
      have c' : |s * qfE H v v| ≤ n ^ 2 * K * (‖v‖ * ‖v‖) := by
        rw [abs_mul, abs_of_pos sp]; exact (mul_le_of_le_one_left (abs_nonneg _) s1).trans c
      have c' := abs_le.1 c'
      have N : 2 * (‖z‖ * ‖v‖) + ‖v‖ * ‖v‖ ≤ 2 * ((1 + V) ^ 2 * (1 + ‖z‖ ^ 2) ^ 2) := by
        have x1 : ‖z‖ * ‖v‖ ≤ ‖z‖ * V := mul_le_mul_of_nonneg_left nv z0
        have x2 : ‖v‖ * ‖v‖ ≤ V * V := mul_le_mul nv nv (norm_nonneg _) V0
        have x3 : (1 + ‖z‖ ^ 2) ≤ (1 + ‖z‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg (‖z‖ ^ 2)]
        have x4 := mul_le_mul_of_nonneg_left x3 (sq_nonneg (1 + V))
        nlinarith [mul_nonneg V0 (sq_nonneg (‖z‖ - 1)), mul_nonneg V0 V0, mul_nonneg (mul_nonneg V0 V0) (sq_nonneg ‖z‖), sq_nonneg ‖z‖, mul_nonneg V0 (sq_nonneg ‖z‖)]
      have N' := mul_le_mul_of_nonneg_left N (show 0 ≤ n ^ 2 * K by positivity)
      have e : s ^ 3 * (qfE H z v + qfE H v z) + s ^ 4 * qfE H v v = s ^ 3 * (qfE H z v + qfE H v z + s * qfE H v v) := by ring
      have cm := mul_comm ‖v‖ ‖z‖
      have : |qfE H z v + qfE H v z + s * qfE H v v| ≤ n ^ 2 * K * (2 * ((1 + V) ^ 2 * (1 + ‖z‖ ^ 2) ^ 2)) := by
        rw [cm] at b
        rw [abs_le]; constructor <;> nlinarith
      rw [e, abs_mul, abs_of_pos (pow_pos sp 3)]
      refine (mul_le_mul_of_nonneg_left this (pow_pos sp 3).le).trans (le_of_eq (by ring))
    rw [e1, qf_add] at t
    have t := abs_le.1 (t.trans nu3); have q1 := abs_le.1 q1
    have X : 0 ≤ s ^ 3 * (1 + ‖z‖ ^ 2) ^ 2 := by positivity
    have MM : n ^ 2 * K * (1 + V) ^ 2 + 4 * K * (1 + V) ^ 3 ≤ M := by
      rw [hM]
      have : 0 ≤ (n * K) ^ 2 / (2 * D.c) := by positivity
      have : 0 ≤ n * K * V := by positivity
      linarith
    have MM := mul_le_mul_of_nonneg_right MM X
    rw [hE, hq, abs_le]; dsimp only
    constructor <;> linarith
  have R := st s sp hs q E mq mE bq bE bEq h' k' mh' mk' (nh'.trans_le nh) (nk'.trans_le nk)
  -- comparison of the integrals
  have iq : Integrable q (gm ι) := (int_poly.const_mul M).mono' mq.aestronglyMeasurable (.of_forall fun z =>
    (bq z).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z‖, sq_nonneg (‖z‖ ^ 2)]) M0))
  have iE : Integrable E (gm ι) := (int_poly.const_mul (M + D.c / 2)).mono' mE.aestronglyMeasurable
    (.of_forall fun z => (bE z).trans (by
      nlinarith [sq_nonneg ‖z‖, mul_nonneg M0 (sq_nonneg ‖z‖), mul_nonneg M0 (sq_nonneg (‖z‖ ^ 2)),
        mul_nonneg c0.le (sq_nonneg ‖z‖), mul_nonneg c0.le (sq_nonneg (‖z‖ ^ 2))]))
  have cmp : s ^ 2 * (∫ z, q z ∂gm ι) ≤ (∫ z, E z ∂gm ι) + M * s ^ 3 * P := by
    rw [← integral_const_mul, hP, ← integral_const_mul, ← integral_add iE (int_poly.const_mul _)]
    refine integral_mono (iq.const_mul _) (iE.add (int_poly.const_mul _)) fun z => ?_
    have := (abs_le.1 (bEq z)).1
    linarith
  have iW : Integrable (fun z => Wg G r (x + (s • z + s ^ 2 • v))) (gm ι) :=
    int_bdd (mW.comp (by fun_prop)) fun z => Wg_le bG _ _
  have intE : ∫ z, E z ∂gm ι = (∫ z, Wg G r (x + (s • z + s ^ 2 • v)) ∂gm ι) - Wg G r x - s ^ 2 * D.qb v v / 2 := by
    rw [hE, ev]; exact int_affine iW _ _ _ _
  have big := avg_dom r0 sp mG mG' bG bG' v (fun y => dom y v) x
  calc _ = ∫⁻ z, ENNReal.ofReal (Real.exp (Wg G r x)) * (h' (D.L1 z) * k' (D.L2 z) * ENNReal.ofReal (Real.exp (E z))) ∂gm ι := by
        refine lintegral_congr fun z => ?_
        rw [eE, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right R _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have : (A + M * P) * s ^ 3 = A * s ^ 3 + M * s ^ 3 * P := by ring
      linarith

end EntData
end P4
