import P4Uniform.RelForm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# First and second order relative form bounds
-/

open MeasureTheory

namespace P4

theorem exp_second {L p r w : ℝ} (hL : 1 ≤ L) (hw : 0 ≤ w) (hr : |r| ≤ w) :
    |Real.exp (p + r) - 1 - p| ≤ 2 / L ^ 2 * ((Real.exp (L * p + L ^ 2 * w) - 1) + (Real.exp (-L * p + L ^ 2 * w) - 1)) := by
  have L0 : 0 < L := by linarith
  -- square root form of the hyperbolic cosine
  have ch : ∀ x : ℝ, 0 ≤ x → L * (Real.exp x - Real.exp (-x)) ≤ Real.exp (L * x) - Real.exp (-(L * x)) := fun x hx => by
    have := exp_convex (x := 2 * x) hL
    have m1 : MonotoneOn (fun x => (Real.exp (L * x) - Real.exp (-(L * x))) - L * (Real.exp x - Real.exp (-x))) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop)) (Differentiable.differentiableOn (by fun_prop)) fun y hy => ?_
      rw [interior_Ici] at hy
      have hy' : (0 : ℝ) < y := hy
      have d : HasDerivAt (fun x => (Real.exp (L * x) - Real.exp (-(L * x))) - L * (Real.exp x - Real.exp (-x)))
          ((Real.exp (L * y) * (L * 1) - Real.exp (-(L * y)) * (-(L * 1))) - L * (Real.exp y - Real.exp (-y) * (-1))) y := by
        have h1 := ((hasDerivAt_id y).const_mul L)
        exact ((h1.exp).sub (h1.neg.exp)).sub (((Real.hasDerivAt_exp y).sub ((hasDerivAt_id y).neg.exp)).const_mul L)
      rw [d.deriv]
      have c := Real.cosh_le_cosh.2 (show |y| ≤ |L * y| by rw [abs_of_pos hy', abs_of_pos (by positivity)]; nlinarith)
      rw [Real.cosh_eq, Real.cosh_eq] at c
      nlinarith
    have := m1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    simp at this; linarith
  have cs0 : ∀ x : ℝ, 0 ≤ x → L ^ 2 * (Real.exp x + Real.exp (-x) - 2) ≤ Real.exp (L * x) + Real.exp (-(L * x)) - 2 := fun x hx => by
    have sq : ∀ y : ℝ, Real.exp y + Real.exp (-y) - 2 = (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 := fun y => by
      have h1 : Real.exp y = Real.exp (y / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h2 : Real.exp (-y) = Real.exp (-(y / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; simp
      rw [h1, h2]; linear_combination 2 * h3
    rw [sq x, sq (L * x), ← mul_pow, mul_div_assoc]
    have b : Real.exp (-(x / 2)) ≤ Real.exp (x / 2) := Real.exp_le_exp.2 (by linarith)
    exact pow_le_pow_left₀ (mul_nonneg L0.le (by linarith)) (ch _ (by linarith)) 2
  have csq : L ^ 2 * (Real.exp p + Real.exp (-p) - 2) ≤ Real.exp (L * p) + Real.exp (-(L * p)) - 2 := by
    rcases le_total 0 p with h | h
    · exact cs0 p h
    · have := cs0 (-p) (by linarith)
      rw [neg_neg, mul_neg, neg_neg] at this; linarith
  have L2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have V := exp_convex (x := w) L2
  have c2 := exp_two' p
  have v0 : 0 ≤ Real.exp w - 1 := by linarith [Real.add_one_le_exp w]
  have r1 : |Real.exp r - 1| ≤ Real.exp w - 1 := by
    obtain ⟨a, b⟩ := abs_le.1 hr
    rw [abs_le]
    exact ⟨by linarith [Real.add_one_le_exp r, Real.add_one_le_exp w], by linarith [Real.exp_le_exp.2 b]⟩
  have p1 := Real.add_one_le_exp p
  have p2 := Real.add_one_le_exp (-p)
  have lhs : |Real.exp (p + r) - 1 - p| ≤ (Real.exp p + Real.exp (-p)) * (Real.exp w - 1) + (Real.exp p + Real.exp (-p) - 2) := by
    rw [Real.exp_add, show Real.exp p * Real.exp r - 1 - p = Real.exp p * (Real.exp r - 1) + (Real.exp p - 1 - p) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos p)]
      exact mul_le_mul (by linarith [Real.exp_pos (-p)]) r1 (abs_nonneg _) (by linarith)
    · rw [abs_of_nonneg (by linarith)]; linarith
  refine lhs.trans ?_
  rw [Real.exp_add, Real.exp_add, neg_mul]
  generalize Real.exp p + Real.exp (-p) = c at *
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp (L * p) + Real.exp (-(L * p)) := ⟨_, rfl⟩
  rw [show Real.exp (L * p) * Real.exp (L ^ 2 * w) - 1 + (Real.exp (-(L * p)) * Real.exp (L ^ 2 * w) - 1) = C * (Real.exp (L ^ 2 * w) - 1) + (C - 2) by rw [hC]; ring]
  rw [← hC] at csq
  generalize Real.exp w - 1 = v at *
  generalize Real.exp (L ^ 2 * w) - 1 = V' at *
  have cC : c ≤ C := by nlinarith
  have V0 : 0 ≤ V' := le_trans (by positivity) V
  have k1 : L ^ 2 * (c * v) ≤ C * V' := by
    calc _ = c * (L ^ 2 * v) := by ring
      _ ≤ C * V' := mul_le_mul cC V (by positivity) (by linarith)
  have k2 : 0 ≤ C - 2 := by linarith
  have k3 : 0 ≤ C * V' := mul_nonneg (by linarith) V0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] {ν : Measure S} {μ : Measure X}

theorem int_lin3 {A B C : S → ℝ} (h1 : Integrable A ν) (h2 : Integrable B ν) (h3 : Integrable C ν) :
    ∫ s, (2 * A s + 2 * B s - C s) ∂ν = 2 * ∫ s, A s ∂ν + 2 * ∫ s, B s ∂ν - ∫ s, C s ∂ν := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  exact integral_sub ((h1.const_mul 2).add (h2.const_mul 2)) h3

/-- From positive functions to functions of any sign. -/
theorem signed_of_pos {a b : S → X} (ha : Measurable a) (hb : Measurable b) (ma : ν.map a ≤ μ) (mb : ν.map b ≤ μ)
    {k : S → ℝ} (hk : Measurable k) {M : ℝ} (hM : ∀ᵐ s ∂ν, |k s| ≤ M) {κ δ : ℝ} (κ0 : 0 ≤ κ)
    (H : ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ u x) → MemLp u 2 μ →
      |∫ s, u (a s) * u (b s) * k s ∂ν| ≤ κ * ((1 + δ) * ∫ x, u x ^ 2 ∂μ - ∫ s, u (a s) * u (b s) ∂ν))
    {f : X → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    |∫ s, f (a s) * f (b s) * k s ∂ν| ≤ 3 * κ * ((1 + δ) * ∫ x, f x ^ 2 ∂μ - ∫ s, f (a s) * f (b s) ∂ν) := by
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
  have p2 : MemLp p 2 μ := hf2.mono pm.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (p0 x), hp]; exact max_le (le_abs_self _) (abs_nonneg _))
  have n2 : MemLp n 2 μ := hf2.mono nm.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (n0 x), hn]; exact max_le (neg_le_abs _) (abs_nonneg _))
  have w2 : MemLp w 2 μ := by rw [hw]; exact p2.add n2
  have I0 : ∀ u v : X → ℝ, MemLp u 2 μ → MemLp v 2 μ → Integrable (fun s => u (a s) * v (b s)) ν := fun u v hu hv => int_pull ha hb ma mb hu hv
  have I : ∀ u v : X → ℝ, MemLp u 2 μ → MemLp v 2 μ → Integrable (fun s => u (a s) * v (b s) * k s) ν :=
    fun u v hu hv => (I0 u v hu hv).mul_bdd hk.aestronglyMeasurable hM
  have par : ∀ q : S → ℝ, Integrable (fun s => p (a s) * p (b s) * q s) ν → Integrable (fun s => n (a s) * n (b s) * q s) ν →
      Integrable (fun s => f (a s) * f (b s) * q s) ν → Integrable (fun s => w (a s) * w (b s) * q s) ν →
      ∫ s, f (a s) * f (b s) * q s ∂ν = 2 * ∫ s, p (a s) * p (b s) * q s ∂ν + 2 * ∫ s, n (a s) * n (b s) * q s ∂ν - ∫ s, w (a s) * w (b s) * q s ∂ν :=
    fun q h1 h2 h3 h4 => by
      rw [← int_lin3 h1 h2 h4]
      refine integral_congr_ae (.of_forall fun s => ?_)
      dsimp only [Pi.add_apply]; rw [fe, fe, hw]; ring
  have s1 : ∫ x, w x ^ 2 ∂μ = 2 * ∫ x, p x ^ 2 ∂μ + 2 * ∫ x, n x ^ 2 ∂μ - ∫ x, f x ^ 2 ∂μ := by
    rw [← int_lin3 p2.integrable_sq n2.integrable_sq hf2.integrable_sq]
    exact integral_congr_ae (.of_forall fun x => by dsimp only [Pi.add_apply]; rw [fe, hw]; ring)
  have s2 : ∫ x, w x ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ := integral_congr_ae (.of_forall fun x => by
    dsimp only; rw [fe, hw, hp, hn]; dsimp only
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring)
  have s3 : ∫ s, f (a s) * f (b s) ∂ν ≤ ∫ s, w (a s) * w (b s) ∂ν := by
    refine integral_mono (I0 f f hf2 hf2) (I0 w w w2 w2) fun s => ?_
    dsimp only; rw [fe, fe, hw]
    nlinarith [mul_nonneg (p0 (a s)) (n0 (b s)), mul_nonneg (n0 (a s)) (p0 (b s))]
  have e1 := par k (I p p p2 p2) (I n n n2 n2) (I f f hf2 hf2) (I w w w2 w2)
  have e2 := par (fun _ => 1) (by simpa using I0 p p p2 p2) (by simpa using I0 n n n2 n2) (by simpa using I0 f f hf2 hf2) (by simpa using I0 w w w2 w2)
  simp only [mul_one] at e2
  have h1 := H p pm p0 p2; have h2 := H n nm n0 n2; have h3 := H w wm w0 w2
  rw [e1]
  have tri : ∀ x y z : ℝ, |2 * x + 2 * y - z| ≤ 2 * |x| + 2 * |y| + |z| := fun x y z => by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) le_rfl)
    rw [abs_mul, abs_mul, abs_two]
  refine (tri _ _ _).trans ?_
  have : κ * ((1 + δ) * ∫ x, w x ^ 2 ∂μ - ∫ s, w (a s) * w (b s) ∂ν) ≤ κ * ((1 + δ) * ∫ x, f x ^ 2 ∂μ - ∫ s, f (a s) * f (b s) ∂ν) :=
    mul_le_mul_of_nonneg_left (by rw [s2]; linarith) κ0
  have id : 2 * (κ * ((1 + δ) * ∫ x, p x ^ 2 ∂μ - ∫ s, p (a s) * p (b s) ∂ν)) + 2 * (κ * ((1 + δ) * ∫ x, n x ^ 2 ∂μ - ∫ s, n (a s) * n (b s) ∂ν))
      = κ * ((1 + δ) * ∫ x, w x ^ 2 ∂μ - ∫ s, w (a s) * w (b s) ∂ν) + κ * ((1 + δ) * ∫ x, f x ^ 2 ∂μ - ∫ s, f (a s) * f (b s) ∂ν) := by
    linear_combination (-κ * (1 + δ)) * s1 + κ * e2
  linarith

/-- **First and second order bounds.** -/
theorem two_forms {a b : S → X} (ha : Measurable a) (hb : Measurable b) (ma : ν.map a ≤ μ) (mb : ν.map b ≤ μ)
    {p r w : S → ℝ} (hp : Measurable p) (hr : Measurable r) (hw : Measurable w) {M : ℝ} (bp : ∀ᵐ s ∂ν, |p s| ≤ M) (br : ∀ᵐ s ∂ν, |r s| ≤ w s) (bw : ∀ᵐ s ∂ν, w s ≤ M)
    {L δ : ℝ} (hL : 1 ≤ L)
    (H : ∀ t s : ℝ, |t| ≤ L → 0 ≤ s → s ≤ L ^ 2 → ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ u x) → MemLp u 2 μ →
      ∫ x, u (a x) * u (b x) * Real.exp (t * p x + s * w x) ∂ν ≤ (1 + δ) * ∫ x, u x ^ 2 ∂μ)
    {f : X → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 μ) :
    |∫ s, f (a s) * f (b s) * p s ∂ν| ≤ 3 / L * ((1 + δ) * ∫ x, f x ^ 2 ∂μ - ∫ s, f (a s) * f (b s) ∂ν) ∧
    |∫ s, f (a s) * f (b s) * (Real.exp (p s + r s) - 1 - p s) ∂ν| ≤ 12 / L ^ 2 * ((1 + δ) * ∫ x, f x ^ 2 ∂μ - ∫ s, f (a s) * f (b s) ∂ν) := by
  have L0 : 0 < L := by linarith
  have I0 : ∀ u v : X → ℝ, MemLp u 2 μ → MemLp v 2 μ → Integrable (fun s => u (a s) * v (b s)) ν := fun u v hu hv => int_pull ha hb ma mb hu hv
  have mE : ∀ t s : ℝ, Measurable fun x => Real.exp (t * p x + s * w x) := fun t s => ((hp.const_mul t).add (hw.const_mul s)).exp
  have bE : ∀ t s : ℝ, 0 ≤ s → ∀ᵐ x ∂ν, ‖Real.exp (t * p x + s * w x)‖ ≤ Real.exp (|t| * M + s * M) := fun t s hs => by
    filter_upwards [bp, bw] with x h1 h2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (add_le_add ((le_abs_self _).trans ?_) (mul_le_mul_of_nonneg_left h2 hs))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have IE : ∀ (t s : ℝ) (u : X → ℝ), 0 ≤ s → MemLp u 2 μ → Integrable (fun x => u (a x) * u (b x) * Real.exp (t * p x + s * w x)) ν :=
    fun t s u hs hu => (I0 u u hu hu).mul_bdd (mE t s).aestronglyMeasurable (bE t s hs)
  have aL : |L| ≤ L := (abs_of_pos L0).le
  have aL' : |(-L)| ≤ L := by rw [abs_neg]; exact aL
  constructor
  · rw [show 3 / L = 3 * (1 / L) by ring]
    refine signed_of_pos ha hb ma mb hp bp (by positivity) (fun u mu u0 u2 => ?_) hf hf2
    have Ip : Integrable (fun s => u (a s) * u (b s) * p s) ν := (I0 u u u2 u2).mul_bdd hp.aestronglyMeasurable bp
    have key : ∀ t : ℝ, |t| ≤ L → t * ∫ s, u (a s) * u (b s) * p s ∂ν ≤ (1 + δ) * ∫ x, u x ^ 2 ∂μ - ∫ s, u (a s) * u (b s) ∂ν := fun t ht => by
      have h := H t 0 ht le_rfl (by positivity) u mu u0 u2
      have : ∫ s, u (a s) * u (b s) ∂ν + t * ∫ s, u (a s) * u (b s) * p s ∂ν ≤ ∫ x, u (a x) * u (b x) * Real.exp (t * p x + 0 * w x) ∂ν := by
        rw [← integral_const_mul, ← integral_add (I0 u u u2 u2) (Ip.const_mul t)]
        refine integral_mono ((I0 u u u2 u2).add (Ip.const_mul t)) (IE t 0 u le_rfl u2) fun s => ?_
        have e := Real.add_one_le_exp (t * p s)
        have q := mul_nonneg (u0 (a s)) (u0 (b s))
        dsimp only [Pi.add_apply]
        rw [zero_mul, add_zero]; nlinarith
      linarith
    have k1 := key L aL; have k2 := key (-L) aL'
    rw [one_div, inv_mul_eq_div, abs_le, le_div_iff₀ L0, ← neg_div, div_le_iff₀ L0]
    constructor <;> linarith
  · rw [show 12 / L ^ 2 = 3 * (4 / L ^ 2) by ring]
    have mk : Measurable fun s => Real.exp (p s + r s) - 1 - p s := ((hp.add hr).exp.sub_const 1).sub hp
    have pt : ∀ᵐ s ∂ν, |Real.exp (p s + r s) - 1 - p s| ≤ 2 / L ^ 2 * ((Real.exp (L * p s + L ^ 2 * w s) - 1) + (Real.exp (-L * p s + L ^ 2 * w s) - 1)) := by
      filter_upwards [br] with s h
      exact exp_second hL ((abs_nonneg _).trans h) h
    have L2 : (0 : ℝ) ≤ L ^ 2 := by positivity
    have bk : ∀ᵐ s ∂ν, |Real.exp (p s + r s) - 1 - p s| ≤ 2 / L ^ 2 * (Real.exp (|L| * M + L ^ 2 * M) + Real.exp (|(-L)| * M + L ^ 2 * M)) := by
      filter_upwards [pt, bE L (L ^ 2) L2, bE (-L) (L ^ 2) L2] with s h h1 h2
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1 h2
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine signed_of_pos ha hb ma mb mk bk (by positivity) (fun u mu u0 u2 => ?_) hf hf2
    have h1 := H L (L ^ 2) aL L2 le_rfl u mu u0 u2
    have h2 := H (-L) (L ^ 2) aL' L2 le_rfl u mu u0 u2
    have i1 := IE L (L ^ 2) u L2 u2
    have i2 := IE (-L) (L ^ 2) u L2 u2
    have i0 := I0 u u u2 u2
    have big := ((i1.add i2).sub (i0.const_mul 2)).const_mul (2 / L ^ 2)
    calc _ ≤ ∫ s, |u (a s) * u (b s) * (Real.exp (p s + r s) - 1 - p s)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ s, 2 / L ^ 2 * ((u (a s) * u (b s) * Real.exp (L * p s + L ^ 2 * w s) + u (a s) * u (b s) * Real.exp (-L * p s + L ^ 2 * w s)) - 2 * (u (a s) * u (b s))) ∂ν := by
        refine integral_mono_ae (i0.mul_bdd mk.aestronglyMeasurable bk).abs big ?_
        filter_upwards [pt] with s h
        have q := mul_nonneg (u0 (a s)) (u0 (b s))
        change |u (a s) * u (b s) * (Real.exp (p s + r s) - 1 - p s)| ≤ _
        rw [abs_mul, abs_of_nonneg q]
        refine (mul_le_mul_of_nonneg_left h q).trans (le_of_eq (by ring))
      _ = 2 / L ^ 2 * ((∫ s, u (a s) * u (b s) * Real.exp (L * p s + L ^ 2 * w s) ∂ν + ∫ s, u (a s) * u (b s) * Real.exp (-L * p s + L ^ 2 * w s) ∂ν) - 2 * ∫ s, u (a s) * u (b s) ∂ν) := by
        rw [integral_const_mul, ← integral_const_mul 2, ← integral_add i1 i2]
        congr 1; exact integral_sub (i1.add i2) (i0.const_mul 2)
      _ ≤ 2 / L ^ 2 * (2 * ((1 + δ) * ∫ x, u x ^ 2 ∂μ - ∫ s, u (a s) * u (b s) ∂ν)) := by gcongr; linarith
      _ = _ := by ring

end P4
