import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Relative form bounds from operator bounds

If the positive kernels with density `e^{sρ}`, `s = ±L, ±2L`, have norm at most `1 + δ`, then the kernel with
density `e^ρ - 1` is bounded by `5/L` times the form `(1 + δ)‖f‖² - ⟨f, K₀ f⟩`, for real `f` of any sign.
-/

open MeasureTheory

namespace P4

theorem exp_convex {L x : ℝ} (hL : 1 ≤ L) : L * (Real.exp x - 1) ≤ Real.exp (L * x) - 1 := by
  have h := (convexOn_exp : ConvexOn ℝ Set.univ Real.exp).2 (Set.mem_univ (L * x)) (Set.mem_univ 0)
    (show 0 ≤ 1 / L by positivity) (show 0 ≤ 1 - 1 / L by rw [sub_nonneg, div_le_one (by linarith)]; exact hL) (by ring)
  have L0 : 0 < L := by linarith
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [show 1 / L * (L * x) = x by field_simp] at h
  have := mul_le_mul_of_nonneg_left h L0.le
  have e : L * (1 / L * Real.exp (L * x) + (1 - 1 / L)) = Real.exp (L * x) + (L - 1) := by field_simp
  rw [e] at this; linarith

theorem exp_convex' {L x : ℝ} (hL : 1 ≤ L) : L * (1 - Real.exp x) ≤ Real.exp (-L * x) - 1 := by
  have a := Real.add_one_le_exp (-L * x)
  have b := Real.add_one_le_exp x
  nlinarith

theorem exp_abs {L x : ℝ} (hL : 1 ≤ L) : L * |Real.exp x - 1| ≤ Real.exp (2 * L * x) + Real.exp (-(2 * L) * x) := by
  have p1 := Real.exp_pos (2 * L * x)
  have p2 := Real.exp_pos (-(2 * L) * x)
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have a := exp_convex (x := x) hL
    have : Real.exp (L * x) ≤ Real.exp (2 * L * x) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  · rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    have a := exp_convex' (x := x) hL
    have : Real.exp (-L * x) ≤ Real.exp (-(2 * L) * x) := Real.exp_le_exp.2 (by nlinarith)
    linarith

theorem exp_two' (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] {ν : Measure S} {μ : Measure X}

theorem int_pull {a b : S → X} (ha : Measurable a) (hb : Measurable b) (ma : ν.map a ≤ μ) (mb : ν.map b ≤ μ)
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun s => u (a s) * v (b s)) ν :=
  ((hu.mono_measure ma).comp_of_map ha.aemeasurable).integrable_mul ((hv.mono_measure mb).comp_of_map hb.aemeasurable)

/-- **Relative form bound.** -/
theorem form_rel {a b : S → X} (ha : Measurable a) (hb : Measurable b) (ma : ν.map a ≤ μ) (mb : ν.map b ≤ μ)
    {ρ : S → ℝ} (hρ : Measurable ρ) {M : ℝ} (hM : ∀ᵐ s ∂ν, |ρ s| ≤ M) {L δ : ℝ} (hL : 1 ≤ L)
    (H : ∀ t : ℝ, |t| ≤ 2 * L → ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ u x) → MemLp u 2 μ →
      ∫ s, u (a s) * u (b s) * Real.exp (t * ρ s) ∂ν ≤ (1 + δ) * ∫ x, u x ^ 2 ∂μ)
    {f : X → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    |∫ s, f (a s) * f (b s) * (Real.exp (ρ s) - 1) ∂ν|
      ≤ 5 / L * ((1 + δ) * ∫ x, f x ^ 2 ∂μ - ∫ s, f (a s) * f (b s) ∂ν) := by
  have L0 : 0 < L := by linarith
  obtain ⟨p, hp⟩ : ∃ p : X → ℝ, p = fun x => max (f x) 0 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : X → ℝ, n = fun x => max (-f x) 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : X → ℝ, w = fun x => p x + n x := ⟨_, rfl⟩
  have pm : Measurable p := by rw [hp]; exact hf.max measurable_const
  have nm : Measurable n := by rw [hn]; exact hf.neg.max measurable_const
  have wm : Measurable w := by rw [hw]; exact pm.add nm
  have p0 : ∀ x, 0 ≤ p x := fun x => by rw [hp]; exact le_max_right _ _
  have n0 : ∀ x, 0 ≤ n x := fun x => by rw [hn]; exact le_max_right _ _
  have w0 : ∀ x, 0 ≤ w x := fun x => by rw [hw]; exact add_nonneg (p0 x) (n0 x)
  have fe : ∀ x, f x = p x - n x := fun x => by
    rw [hp, hn]; dsimp only; rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have pn : ∀ x, p x * n x = 0 := fun x => by
    rw [hp, hn]; dsimp only; rcases le_total 0 (f x) with h | h
    · rw [max_eq_right (by linarith : -f x ≤ 0), mul_zero]
    · rw [max_eq_right h, zero_mul]
  have p2 : MemLp p 2 μ := hf2.mono pm.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (p0 x), hp]; exact max_le (le_abs_self _) (abs_nonneg _))
  have n2 : MemLp n 2 μ := hf2.mono nm.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (n0 x), hn]; exact max_le (neg_le_abs _) (abs_nonneg _))
  have w2 : MemLp w 2 μ := by rw [hw]; exact p2.add n2
  have em : ∀ t : ℝ, Measurable fun s => Real.exp (t * ρ s) := fun t => Real.measurable_exp.comp (hρ.const_mul t)
  have eb : ∀ t : ℝ, ∀ᵐ s ∂ν, ‖Real.exp (t * ρ s)‖ ≤ Real.exp (|t| * M) := fun t => hM.mono fun s hs => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have I : ∀ (t : ℝ) (u v : X → ℝ), MemLp u 2 μ → MemLp v 2 μ → Integrable (fun s => u (a s) * v (b s) * Real.exp (t * ρ s)) ν :=
    fun t u v hu hv => (int_pull ha hb ma mb hu hv).mul_bdd (em t).aestronglyMeasurable (eb t)
  obtain ⟨W, hW⟩ : ∃ W : ℝ → (X → ℝ) → ℝ, W = fun t u => ∫ s, u (a s) * u (b s) * Real.exp (t * ρ s) ∂ν := ⟨_, rfl⟩
  have HW : ∀ t : ℝ, |t| ≤ 2 * L → ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ u x) → MemLp u 2 μ →
      W t u ≤ (1 + δ) * ∫ x, u x ^ 2 ∂μ := by rw [hW]; exact H
  -- squares
  have s1 : ∫ x, f x ^ 2 ∂μ = ∫ x, p x ^ 2 ∂μ + ∫ x, n x ^ 2 ∂μ := by
    rw [← integral_add p2.integrable_sq n2.integrable_sq]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [fe]; linear_combination -2 * pn x)
  have s2 : ∫ x, w x ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun x => by dsimp only; rw [fe, hw]; linear_combination 4 * pn x)
  -- lower bound for positive functions
  have low : ∀ t : ℝ, |t| ≤ 2 * L → ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ u x) → MemLp u 2 μ →
      2 * W 0 u - (1 + δ) * ∫ x, u x ^ 2 ∂μ ≤ W t u := fun t ht u hu hu0 hu2 => by
    have h := HW (-t) (by rwa [abs_neg]) u hu hu0 hu2
    have : 2 * W 0 u ≤ W t u + W (-t) u := by
      rw [hW]; dsimp only
      rw [← integral_const_mul, ← integral_add (I t u u hu2 hu2) (I (-t) u u hu2 hu2)]
      refine integral_mono ((I 0 u u hu2 hu2).const_mul 2) ((I t u u hu2 hu2).add (I (-t) u u hu2 hu2)) fun s => ?_
      have := exp_two' (t * ρ s)
      have q := mul_nonneg (hu0 (a s)) (hu0 (b s))
      dsimp only [Pi.add_apply]
      rw [zero_mul, Real.exp_zero, neg_mul]; nlinarith
    linarith
  have f0 : ∫ s, f (a s) * f (b s) ∂ν ≤ W 0 p + W 0 n := by
    rw [hW]; dsimp only
    rw [← integral_add (I 0 p p p2 p2) (I 0 n n n2 n2)]
    refine integral_mono (int_pull ha hb ma mb hf2 hf2) ((I 0 p p p2 p2).add (I 0 n n n2 n2)) fun s => ?_
    dsimp only [Pi.add_apply]
    rw [fe, fe, zero_mul, Real.exp_zero]
    nlinarith [mul_nonneg (p0 (a s)) (n0 (b s)), mul_nonneg (n0 (a s)) (p0 (b s))]
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + δ) * ∫ x, f x ^ 2 ∂μ - ∫ s, f (a s) * f (b s) ∂ν := ⟨_, rfl⟩
  -- cross terms
  have Ic : ∀ t : ℝ, Integrable (fun s => (p (a s) * n (b s) + n (a s) * p (b s)) * Real.exp (t * ρ s)) ν := fun t => by
    simp only [add_mul]; exact (I t p n p2 n2).add (I t n p n2 p2)
  have cr : ∀ t : ℝ, |t| ≤ 2 * L → ∫ s, (p (a s) * n (b s) + n (a s) * p (b s)) * Real.exp (t * ρ s) ∂ν ≤ 2 * q := fun t ht => by
    have e : ∫ s, (p (a s) * n (b s) + n (a s) * p (b s)) * Real.exp (t * ρ s) ∂ν = W t w - W t p - W t n := by
      rw [hW]; dsimp only
      rw [← integral_sub' (I t w w w2 w2) (I t p p p2 p2), ← integral_sub' ((I t w w w2 w2).sub (I t p p p2 p2)) (I t n n n2 n2)]
      refine integral_congr_ae (.of_forall fun s => ?_)
      dsimp only [Pi.sub_apply]; rw [hw]; ring
    have h1 := HW t ht w wm w0 w2
    have h2 := low t ht p pm p0 p2
    have h3 := low t ht n nm n0 n2
    rw [s2] at h1
    rw [e, hq]
    rw [s1] at h1 ⊢; linarith
  have diag : ∀ t : ℝ, |t| ≤ 2 * L → W t p + W t n - (W 0 p + W 0 n) ≤ q := fun t ht => by
    have h2 := HW t ht p pm p0 p2
    have h3 := HW t ht n nm n0 n2
    rw [hq, s1]; linarith
  have If : Integrable (fun s => f (a s) * f (b s) * (Real.exp (ρ s) - 1)) ν := by
    have := (I 1 f f hf2 hf2).sub (I 0 f f hf2 hf2)
    refine this.congr (.of_forall fun s => ?_)
    dsimp only [Pi.sub_apply]; rw [one_mul, zero_mul, Real.exp_zero]; ring
  have bL : |L| ≤ 2 * L := by rw [abs_of_pos L0]; linarith
  have bL' : |(-L)| ≤ 2 * L := by rw [abs_neg]; exact bL
  have b2 : |2 * L| ≤ 2 * L := by rw [abs_of_pos (by linarith)]
  have b2' : |(-(2 * L))| ≤ 2 * L := by rw [abs_neg]; exact b2
  -- both signs
  have both : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * L * ∫ s, f (a s) * f (b s) * (Real.exp (ρ s) - 1) ∂ν ≤ 5 * q := fun σ hσ => by
    have bs : |σ * L| ≤ 2 * L := by rcases hσ with h | h <;> rw [h] <;> [rw [one_mul]; rw [neg_one_mul]] <;> assumption
    have d := diag (σ * L) bs
    have c1 := cr (2 * L) b2
    have c2 := cr (-(2 * L)) b2'
    have J1 := ((I (σ * L) p p p2 p2).add (I (σ * L) n n n2 n2)).sub ((I 0 p p p2 p2).add (I 0 n n n2 n2))
    have J2 := (Ic (2 * L)).add (Ic (-(2 * L)))
    have key : σ * L * ∫ s, f (a s) * f (b s) * (Real.exp (ρ s) - 1) ∂ν ≤ (W (σ * L) p + W (σ * L) n - (W 0 p + W 0 n))
        + (∫ s, (p (a s) * n (b s) + n (a s) * p (b s)) * Real.exp (2 * L * ρ s) ∂ν
          + ∫ s, (p (a s) * n (b s) + n (a s) * p (b s)) * Real.exp (-(2 * L) * ρ s) ∂ν) := by
      rw [hW]; dsimp only
      rw [← integral_add' (Ic _) (Ic _), ← integral_add' (I (σ * L) p p p2 p2) (I (σ * L) n n n2 n2),
        ← integral_add' (I 0 p p p2 p2) (I 0 n n n2 n2), ← integral_sub' ((I (σ * L) p p p2 p2).add (I (σ * L) n n n2 n2))
          ((I 0 p p p2 p2).add (I 0 n n n2 n2)), ← integral_add' J1 J2, ← integral_const_mul]
      refine integral_mono (If.const_mul _) (J1.add J2) fun s => ?_
      dsimp only [Pi.add_apply, Pi.sub_apply]
      rw [zero_mul, Real.exp_zero, fe, fe]
      have q1 := mul_nonneg (p0 (a s)) (p0 (b s))
      have q2 := mul_nonneg (n0 (a s)) (n0 (b s))
      have q3 := mul_nonneg (p0 (a s)) (n0 (b s))
      have q4 := mul_nonneg (n0 (a s)) (p0 (b s))
      have e1 : σ * L * (Real.exp (ρ s) - 1) ≤ Real.exp (σ * L * ρ s) - 1 := by
        rcases hσ with h | h <;> rw [h]
        · simpa using exp_convex (x := ρ s) hL
        · have := exp_convex' (x := ρ s) hL
          rw [neg_one_mul]; linarith
      have e2 : -(σ * L * (Real.exp (ρ s) - 1)) ≤ Real.exp (2 * L * ρ s) + Real.exp (-(2 * L) * ρ s) := by
        refine le_trans ?_ (exp_abs hL)
        rcases hσ with h | h <;> rw [h]
        · have := mul_le_mul_of_nonneg_left (neg_le_abs (Real.exp (ρ s) - 1)) L0.le; linarith
        · have := mul_le_mul_of_nonneg_left (le_abs_self (Real.exp (ρ s) - 1)) L0.le; linarith
      nlinarith [mul_le_mul_of_nonneg_left e1 (add_nonneg q1 q2), mul_le_mul_of_nonneg_left e2 (add_nonneg q3 q4)]
    linarith
  rw [← hq, div_mul_eq_mul_div, le_div_iff₀ L0]
  have h1 := both 1 (Or.inl rfl)
  have h2 := both (-1) (Or.inr rfl)
  rcases abs_cases (∫ s, f (a s) * f (b s) * (Real.exp (ρ s) - 1) ∂ν) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end P4
