import P4Uniform.EntShift

/-!
# Gaussian averages

`Wg G r x` is the Gaussian average of `G` around `x` at scale `r`: Taylor expansion and
comparison of two scales.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Gaussian average at scale `r`. -/
noncomputable def Wg (G : (ι → ℝ) → ℝ) (r : ℝ) (x : ι → ℝ) : ℝ := ∫ y, G (x + r • y) ∂gm ι

theorem int_bdd {f : (ι → ℝ) → ℝ} {B : ℝ} (m : Measurable f) (b : ∀ x, |f x| ≤ B) : Integrable f (gm ι) :=
  Integrable.of_bound m.aestronglyMeasurable B (.of_forall fun x => b x)

theorem Wg_le {G : (ι → ℝ) → ℝ} {B : ℝ} (b : ∀ x, |G x| ≤ B) (r : ℝ) (x : ι → ℝ) : |Wg G r x| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := gm ι) (f := fun y => G (x + r • y)) (.of_forall fun y => b (x + r • y))
  simpa [Wg] using this

theorem measurable_Wg {G : (ι → ℝ) → ℝ} (m : Measurable G) (r : ℝ) : Measurable (Wg G r) := by
  have : StronglyMeasurable fun p : (ι → ℝ) × (ι → ℝ) => G (p.1 + r • p.2) :=
    (m.comp (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right' (ν := gm ι)).measurable

/-- Taylor expansion of the average, uniform for `δ ≤ r ≤ 1`. -/
theorem smooth_r [DecidableEq ι] (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r, δ ≤ r → r ≤ 1 →
    ∀ G : (ι → ℝ) → ℝ, Measurable G → (∀ y, |G y| ≤ B) → ∀ x, ∃ (g : ι → ℝ) (H : ι → ι → ℝ),
      (∀ i, |g i| ≤ K) ∧ (∀ i j, |H i j| ≤ K) ∧
      ∀ u : ι → ℝ, |Wg G r (x + u) - Wg G r x - (∑ i, g i * u i) - qfE H u u / 2| ≤ K * ‖u‖ ^ 3 := by
  obtain ⟨K, K0, hK⟩ := smooth_unit (ι := ι) B hB
  refine ⟨K * (1 / δ) ^ 3, by positivity, fun r h1 h2 G mG bG x => ?_⟩
  have r0 : 0 < r := hδ.trans_le h1
  obtain ⟨g, H, bg, bH, T⟩ := hK (fun y => G (x + r • y)) (mG.comp (by fun_prop)) (fun y => bG _)
  have i0 : 0 < 1 / r := by positivity
  have i1 : 1 ≤ 1 / r := by rw [le_div_iff₀ r0]; linarith
  have i2 : 1 / r ≤ 1 / δ := one_div_le_one_div_of_le hδ h1
  have p3 : (1 / r) ^ 3 ≤ (1 / δ) ^ 3 := pow_le_pow_left₀ i0.le i2 3
  have p1 : 1 / r ≤ (1 / r) ^ 3 := by simpa using pow_le_pow_right₀ i1 (show 1 ≤ 3 by norm_num)
  have p2 : (1 / r) ^ 2 ≤ (1 / r) ^ 3 := pow_le_pow_right₀ i1 (by norm_num)
  refine ⟨fun i => g i * (1 / r), fun i j => H i j * (1 / r) ^ 2, fun i => ?_, fun i j => ?_, fun u => ?_⟩
  · rw [abs_mul, abs_of_pos i0]; exact mul_le_mul (bg i) (p1.trans p3) i0.le K0
  · rw [abs_mul, abs_of_pos (pow_pos i0 2)]; exact mul_le_mul (bH i j) (p2.trans p3) (by positivity) K0
  · have t := T ((1 / r) • u)
    have e1 : ∫ y, G (x + r • (y + (1 / r) • u)) ∂gm ι = Wg G r (x + u) := by
      unfold Wg; refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only; congr 1
      rw [smul_add, smul_smul, mul_one_div_cancel r0.ne', one_smul]; abel
    have e2 : ∑ i, g i * ((1 / r) • u) i = ∑ i, g i * (1 / r) * u i :=
      sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have e3 : qfE H ((1 / r) • u) ((1 / r) • u) = qfE (fun i j => H i j * (1 / r) ^ 2) u u := by
      unfold qfE; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e2, e3, norm_smul, Real.norm_of_nonneg i0.le, mul_pow] at t
    refine t.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p3 (by positivity)) K0

theorem cube_poly {x V : ℝ} (hx : 0 ≤ x) (hV : 0 ≤ V) : (x + V) ^ 3 ≤ 4 * (1 + V) ^ 3 * (1 + x ^ 2) ^ 2 := by
  have a : x + V ≤ (1 + V) * (1 + x) := by nlinarith [mul_nonneg hx hV]
  have b : (x + V) ^ 3 ≤ ((1 + V) * (1 + x)) ^ 3 := pow_le_pow_left₀ (by positivity) a 3
  have c1 : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
  have c2 : 1 + x ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
  have c : (1 + x) ^ 3 ≤ 4 * (1 + x ^ 2) ^ 2 := by
    calc (1 + x) ^ 3 = (1 + x) ^ 2 * (1 + x) := by ring
      _ ≤ 2 * (1 + x ^ 2) * (2 * (1 + x ^ 2)) := mul_le_mul c1 c2 (by positivity) (by positivity)
      _ = _ := by ring
  rw [mul_pow] at b
  nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ (1 + V) ^ 3 by positivity)]

theorem dot_abs {g : ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (bg : ∀ i, |g i| ≤ K) (z : ι → ℝ) :
    |∑ i, g i * z i| ≤ Fintype.card ι * K * ‖z‖ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ (univ : Finset ι), |g i * z i| ≤ K * ‖z‖ := fun i _ => by
    rw [abs_mul]; exact mul_le_mul (bg i) (norm_le_pi_norm z i) (abs_nonneg _) hK
  refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, card_univ]; ring

theorem qf_add (H : ι → ι → ℝ) (z v : ι → ℝ) (s : ℝ) :
    qfE H (s • z + s ^ 2 • v) (s • z + s ^ 2 • v) = s ^ 2 * qfE H z z + s ^ 3 * (qfE H z v + qfE H v z) + s ^ 4 * qfE H v v := by
  unfold qfE
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem int_poly : Integrable (fun z : ι → ℝ => (1 + ‖z‖ ^ 2) ^ 2) (gm ι) := by
  obtain ⟨A, A1, hA⟩ := poly_le_exp (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ((exp_nsq_int (κ := ι) (c := 1 / 4) (by norm_num) (by norm_num)).const_mul A).mono'
    (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (hA (‖z‖ ^ 2) (sq_nonneg _))
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖z‖]) (by norm_num)

/-- The average at scale `√(r² + s²)` dominates the translated average at scale `r`. -/
theorem avg_dom {G G' : (ι → ℝ) → ℝ} {B r s c : ℝ} (r0 : 0 < r) (sp : 0 < s) (mG : Measurable G) (mG' : Measurable G')
    (bG : ∀ y, |G y| ≤ B) (bG' : ∀ y, |G' y| ≤ B) (v : ι → ℝ) (dom : ∀ y, G (y + s ^ 2 • v) - c ≤ G' y) (x : ι → ℝ) :
    (∫ z, Wg G r (x + (s • z + s ^ 2 • v)) ∂gm ι) - c ≤ Wg G' (√(r ^ 2 + s ^ 2)) x := by
  have mW := measurable_Wg mG r
  have iW : Integrable (fun z => Wg G r (x + (s • z + s ^ 2 • v))) (gm ι) :=
    int_bdd (mW.comp (by fun_prop)) fun z => Wg_le bG _ _
  obtain ⟨R, hR⟩ : ∃ R, R = √(r ^ 2 + s ^ 2) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have R2 : R ^ 2 = r ^ 2 + s ^ 2 := by rw [hR]; exact Real.sq_sqrt (by positivity)
  have mp := mp_rot (κ := ι) (a := s / R) (b := r / R) (by rw [div_pow, div_pow, ← add_div, R2, add_comm]; exact div_self (by positivity))
  have m' : Measurable fun y : ι → ℝ => G' (x + R • y) := mG'.comp (by fun_prop)
  have m2 : Measurable fun p : (ι → ℝ) × (ι → ℝ) => G' (x + s • p.1 + r • p.2) := mG'.comp (by fun_prop)
  have e : Wg G' R x = ∫ p, G' (x + s • p.1 + r • p.2) ∂((gm ι).prod (gm ι)) := by
    unfold Wg
    have im := integral_map (μ := (gm ι).prod (gm ι)) mp.measurable.aemeasurable (f := fun y : ι → ℝ => G' (x + R • y)) m'.aestronglyMeasurable
    rw [mp.map_eq] at im
    refine im.trans (integral_congr_ae (.of_forall fun p => ?_))
    dsimp only; congr 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ R0.ne', mul_div_cancel₀ _ R0.ne', add_assoc]
  rw [← hR, e, integral_prod _ (Integrable.of_bound m2.aestronglyMeasurable B (.of_forall fun p => bG' _))]
  have : (∫ z, Wg G r (x + (s • z + s ^ 2 • v)) ∂gm ι) - c
      = ∫ z, (Wg G r (x + (s • z + s ^ 2 • v)) - c) ∂gm ι := by
    rw [integral_sub iW (integrable_const _)]; simp
  rw [this]
  refine integral_mono (iW.sub (integrable_const _)) ((int_bdd (f := fun z => Wg G' r (x + s • z)) ((measurable_Wg mG' r).comp (by fun_prop)) fun z => Wg_le bG' _ _)) fun z => ?_
  have i1 : Integrable (fun y : ι → ℝ => G (x + (s • z + s ^ 2 • v) + r • y)) (gm ι) := int_bdd (mG.comp (by fun_prop)) fun _ => bG _
  have : Wg G r (x + (s • z + s ^ 2 • v)) - c
      = ∫ y, (G (x + (s • z + s ^ 2 • v) + r • y) - c) ∂gm ι := by
    rw [integral_sub i1 (integrable_const _)]; simp [Wg]
  dsimp only
  rw [this]
  refine integral_mono (i1.sub (integrable_const _)) (int_bdd (mG'.comp (by fun_prop)) fun _ => bG' _) fun y => ?_
  have := dom (x + s • z + r • y)
  have e : x + (s • z + s ^ 2 • v) + r • y = x + s • z + r • y + s ^ 2 • v := by abel
  dsimp only
  rw [e]; exact this

theorem int_affine {W : (ι → ℝ) → ℝ} (iW : Integrable W (gm ι)) (a s c : ℝ) (g : ι → ℝ) :
    ∫ z, (W z - a - s * (∑ i, g i * z i) - c) ∂gm ι = (∫ z, W z ∂gm ι) - a - c := by
  have i1 : ∀ i, Integrable (fun z : ι → ℝ => z i) (gm ι) := fun i =>
    int_poly.mono' (measurable_pi_apply i).aestronglyMeasurable (.of_forall fun z => by
      have := norm_le_pi_norm z i
      nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ ^ 2)])
  have i2 : Integrable (fun z : ι → ℝ => s * ∑ i, g i * z i) (gm ι) :=
    (integrable_finsetSum _ fun i _ => (i1 i).const_mul (g i)).const_mul s
  have e2 : ∫ z : ι → ℝ, s * ∑ i, g i * z i ∂gm ι = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (i1 i).const_mul (g i)]
    simp [integral_const_mul, int_eval]
  have i3 : Integrable (fun z : ι → ℝ => W z - a) (gm ι) := iW.sub (integrable_const _)
  have i4 : Integrable (fun z : ι → ℝ => W z - a - s * ∑ i, g i * z i) (gm ι) := i3.sub i2
  rw [integral_sub i4 (integrable_const _), integral_sub i3 i2, integral_sub iW (integrable_const _), e2]
  simp

end P4
