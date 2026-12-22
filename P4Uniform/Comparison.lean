import P4Uniform.OpNorm
import P4Uniform.Scalar

/-!
# From the mixed operator bound to the uniform comparison on the cutoff set

We write `x = y⁸` for the side of the cube, so that all fractional powers become integer ones.
-/

open MeasureTheory ENNReal Finset

namespace P4

/-- Right hand side of the mixed operator bound, divided by the Gaussian norm. -/
noncomputable def mixB (C x : ℝ) (j l : ℕ) : ℝ :=
  (C * √(((3 * j + 4 * l : ℕ) : ℝ) + 1)) ^ (3 * j + 4 * l) * (C * x ^ 4) ^ j * (C * x ^ 5) ^ l

section coefficients

variable {C x g : ℝ}

/-- Common majorant of the six coefficients at order `k`. -/
theorem coeffs (hC : 1 ≤ C) (hx : 1 ≤ x) (hg : 0 < g) (hgx : g * x ^ 5 ≤ 1) {k M : ℕ}
    (hk : k < M) (hM1 : 60000 * C ^ 8 * (M * (g * x ^ 4) ^ 2) ≤ 1)
    (hM2 : 720000 * C ^ 10 * (M * (g ^ 2 * x ^ 5)) ^ 2 ≤ 1) :
    (g * x ^ 4) * ((2 * g) ^ (2 * k) / ((2 * k).factorial : ℝ)) * mixB C x (2 * k) 0
    + g ^ 2 / (4 * (g * x ^ 4)) * ((2 * g) ^ (2 * k) / ((2 * k).factorial : ℝ))
        * mixB C x (2 * k + 2) 0
    + g ^ 2 * ((2 * g) ^ (2 * k) / ((2 * k).factorial : ℝ)) * mixB C x (2 * k) 1
    + (g * x ^ 4) * ((2 * g ^ 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * mixB C x 0 (2 * k)
    + g ^ 2 / (4 * (g * x ^ 4)) * ((2 * g ^ 2) ^ (2 * k) / ((2 * k).factorial : ℝ))
        * mixB C x 2 (2 * k)
    + g ^ 2 * ((2 * g ^ 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * mixB C x 0 (2 * k + 1)
    ≤ 3 * C ^ 2 * (g * x ^ 4) * (855 * Real.exp 1 * C ^ 6 * (1 / 2) ^ k) := by
  have hC0 : 0 < C := by linarith
  have hx0 : 0 < x := by linarith
  have hf : (0 : ℝ) < (2 * k).factorial := by positivity
  have hW := W_bound (δ := g * x ^ 4) hC hk hM1
  have hZ := Z_bound (ε := g ^ 2 * x ^ 5) hC hk hM2
  set f : ℝ := ((2 * k).factorial : ℝ)
  set W := C ^ (6 * k + 6) * (6 * k + 7 : ℝ) ^ (3 * k + 3) * (2 * C * (g * x ^ 4)) ^ (2 * k) / f
  set Z := C ^ (8 * k + 6) * (8 * k + 7 : ℝ) ^ (4 * k + 3) * (2 * C * (g ^ 2 * x ^ 5)) ^ (2 * k) / f
  have hW0 : 0 ≤ W := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have rW : ∀ s : ℕ, s ≤ 6 * k + 6 →
      (C * √((s : ℝ) + 1)) ^ s ≤ C ^ (6 * k + 6) * (6 * k + 7 : ℝ) ^ (3 * k + 3) := by
    intro s hs
    refine (root_mono hC (n := 3 * k + 3) (by omega)).trans (le_of_eq ?_)
    rw [show 2 * (3 * k + 3) = 6 * k + 6 by ring]; push_cast; ring_nf
  have rZ : ∀ s : ℕ, s ≤ 8 * k + 6 →
      (C * √((s : ℝ) + 1)) ^ s ≤ C ^ (8 * k + 6) * (8 * k + 7 : ℝ) ^ (4 * k + 3) := by
    intro s hs
    refine (root_mono hC (n := 4 * k + 3) (by omega)).trans (le_of_eq ?_)
    rw [show 2 * (4 * k + 3) = 8 * k + 6 by ring]; push_cast; ring_nf
  have rWW : ∀ s : ℕ, s ≤ 6 * k + 6 →
      (C * √((s : ℝ) + 1)) ^ s * (2 * C * (g * x ^ 4)) ^ (2 * k) / f ≤ W := fun s hs => by
    have := rW s hs
    show _ ≤ C ^ (6 * k + 6) * (6 * k + 7 : ℝ) ^ (3 * k + 3) * (2 * C * (g * x ^ 4)) ^ (2 * k) / f
    gcongr
  have rZZ : ∀ s : ℕ, s ≤ 8 * k + 6 →
      (C * √((s : ℝ) + 1)) ^ s * (2 * C * (g ^ 2 * x ^ 5)) ^ (2 * k) / f ≤ Z := fun s hs => by
    have := rZ s hs
    show _ ≤ C ^ (8 * k + 6) * (8 * k + 7 : ℝ) ^ (4 * k + 3) * (2 * C * (g ^ 2 * x ^ 5)) ^ (2 * k) / f
    gcongr
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hC21 : 1 ≤ C ^ 2 := by nlinarith
  -- `ε ≤ δ`
  have hed : g ^ 2 * x ^ 5 ≤ g * x ^ 4 := by
    have h1 : g * x ≤ 1 := by
      have : g * x ≤ g * x ^ 5 := by
        have : x ≤ x ^ 5 := le_self_pow₀ hx (by norm_num)
        gcongr
      linarith
    have : g ^ 2 * x ^ 5 = (g * x) * (g * x ^ 4) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) h1
  set δ := g * x ^ 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have e1 : δ * ((2 * g) ^ (2 * k) / f) * mixB C x (2 * k) 0 ≤ C ^ 2 * δ * W := by
    calc _ = δ * ((C * √(((3 * (2 * k) + 4 * 0 : ℕ) : ℝ) + 1)) ^ (3 * (2 * k) + 4 * 0)
          * (2 * C * δ) ^ (2 * k) / f) := by
          rw [mixB, show 2 * C * δ = 2 * g * (C * x ^ 4) by rw [hδ]; ring, mul_pow (2 * g)]; ring
      _ ≤ δ * W := by have := rWW (3 * (2 * k) + 4 * 0) (by omega); gcongr
      _ ≤ _ := by have : 0 ≤ δ * W := by positivity
                  nlinarith
  have e2 : g ^ 2 / (4 * δ) * ((2 * g) ^ (2 * k) / f) * mixB C x (2 * k + 2) 0
      ≤ C ^ 2 * δ * W := by
    calc _ = C ^ 2 * δ / 4 * ((C * √(((3 * (2 * k + 2) + 4 * 0 : ℕ) : ℝ) + 1))
            ^ (3 * (2 * k + 2) + 4 * 0) * (2 * C * δ) ^ (2 * k) / f) := by
          rw [mixB, show 2 * C * δ = 2 * g * (C * x ^ 4) by rw [hδ]; ring, mul_pow (2 * g),
            pow_add (C * x ^ 4), hδ]
          field_simp
      _ ≤ C ^ 2 * δ / 4 * W := by have := rWW (3 * (2 * k + 2) + 4 * 0) (by omega); gcongr
      _ ≤ _ := by have : 0 ≤ C ^ 2 * δ * W := by positivity
                  linarith
  have e3 : g ^ 2 * ((2 * g) ^ (2 * k) / f) * mixB C x (2 * k) 1 ≤ C ^ 2 * δ * W := by
    calc _ = C * (g ^ 2 * x ^ 5) * ((C * √(((3 * (2 * k) + 4 * 1 : ℕ) : ℝ) + 1))
            ^ (3 * (2 * k) + 4 * 1) * (2 * C * δ) ^ (2 * k) / f) := by
          rw [mixB, show 2 * C * δ = 2 * g * (C * x ^ 4) by rw [hδ]; ring, mul_pow (2 * g)]; ring
      _ ≤ C ^ 2 * δ * W := by have := rWW (3 * (2 * k) + 4 * 1) (by omega); gcongr
  have e4 : δ * ((2 * g ^ 2) ^ (2 * k) / f) * mixB C x 0 (2 * k) ≤ C ^ 2 * δ * Z := by
    calc _ = δ * ((C * √(((3 * 0 + 4 * (2 * k) : ℕ) : ℝ) + 1)) ^ (3 * 0 + 4 * (2 * k))
          * (2 * C * (g ^ 2 * x ^ 5)) ^ (2 * k) / f) := by
          rw [mixB, show 2 * C * (g ^ 2 * x ^ 5) = 2 * g ^ 2 * (C * x ^ 5) by ring,
            mul_pow (2 * g ^ 2)]; ring
      _ ≤ δ * Z := by have := rZZ (3 * 0 + 4 * (2 * k)) (by omega); gcongr
      _ ≤ _ := by have : 0 ≤ δ * Z := by positivity
                  nlinarith
  have e5 : g ^ 2 / (4 * δ) * ((2 * g ^ 2) ^ (2 * k) / f) * mixB C x 2 (2 * k)
      ≤ C ^ 2 * δ * Z := by
    calc _ = C ^ 2 * δ / 4 * ((C * √(((3 * 2 + 4 * (2 * k) : ℕ) : ℝ) + 1))
            ^ (3 * 2 + 4 * (2 * k)) * (2 * C * (g ^ 2 * x ^ 5)) ^ (2 * k) / f) := by
          rw [mixB, show 2 * C * (g ^ 2 * x ^ 5) = 2 * g ^ 2 * (C * x ^ 5) by ring,
            mul_pow (2 * g ^ 2), hδ]
          field_simp
      _ ≤ C ^ 2 * δ / 4 * Z := by have := rZZ (3 * 2 + 4 * (2 * k)) (by omega); gcongr
      _ ≤ _ := by have : 0 ≤ C ^ 2 * δ * Z := by positivity
                  linarith
  have e6 : g ^ 2 * ((2 * g ^ 2) ^ (2 * k) / f) * mixB C x 0 (2 * k + 1) ≤ C ^ 2 * δ * Z := by
    calc _ = C * (g ^ 2 * x ^ 5) * ((C * √(((3 * 0 + 4 * (2 * k + 1) : ℕ) : ℝ) + 1))
            ^ (3 * 0 + 4 * (2 * k + 1)) * (2 * C * (g ^ 2 * x ^ 5)) ^ (2 * k) / f) := by
          rw [mixB, show 2 * C * (g ^ 2 * x ^ 5) = 2 * g ^ 2 * (C * x ^ 5) by ring,
            mul_pow (2 * g ^ 2)]; ring
      _ ≤ C ^ 2 * δ * Z := by have := rZZ (3 * 0 + 4 * (2 * k + 1)) (by omega); gcongr
  have : C ^ 2 * δ * (W + Z) ≤ C ^ 2 * δ * (855 * Real.exp 1 * C ^ 6 * (1 / 2) ^ k) := by
    gcongr; linarith
  linarith

end coefficients

/-- The scalar tail on the cutoff set. -/
theorem tail_bound {C y : ℝ} (hC : 1 ≤ C) (hy : 32 * C ≤ y) {M : ℕ} (hM : y ^ 14 ≤ M) :
    3 * C ^ 2 * y ^ 32 * (2 * Real.exp (2 * C * y ^ 13)) / y ^ (2 * M)
      ≤ 6 * C ^ 2 * Real.exp (-(y ^ 14 * Real.log y)) := by
  have hy0 : 0 < y := by linarith
  have hlog : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]; linarith [Real.exp_one_lt_d9]
  have h1 : y ^ (2 * M) = Real.exp (2 * M * Real.log y) := by
    rw [show 2 * (M : ℝ) * Real.log y = ((2 * M : ℕ) : ℝ) * Real.log y by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hy0]
  have h2 : y ^ 32 = Real.exp (32 * Real.log y) := by
    rw [show (32 : ℝ) * Real.log y = ((32 : ℕ) : ℝ) * Real.log y by norm_num,
      Real.exp_nat_mul, Real.exp_log hy0]
  have h64 : (64 : ℝ) ≤ y ^ 14 := by
    calc (64 : ℝ) ≤ 32 ^ 14 := by norm_num
      _ ≤ y ^ 14 := by gcongr; linarith
  have h3 : 32 * Real.log y + 2 * C * y ^ 13 - 2 * M * Real.log y ≤ -(y ^ 14 * Real.log y) := by
    have a1 : 2 * C * y ^ 13 ≤ y ^ 14 / 16 := by
      have : 0 < y ^ 13 := by positivity
      nlinarith
    have a2 : y ^ 14 * Real.log y ≤ M * Real.log y := by gcongr
    have a3 : y ^ 14 ≤ y ^ 14 * Real.log y := le_mul_of_one_le_right (by positivity) hlog
    have a4 : 64 * Real.log y ≤ y ^ 14 * Real.log y := by gcongr
    linarith
  rw [h1, h2, div_eq_mul_inv, ← Real.exp_neg]
  calc _ = 6 * C ^ 2 * Real.exp (32 * Real.log y + 2 * C * y ^ 13 - 2 * M * Real.log y) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X} {ν : Measure T}

/-- **Uniform comparison on the cutoff set, abstract form.**
All constants are explicit, and depend only on `C`. Here `y⁸` is the side of the cube. -/
theorem comparison {C y g : ℝ} (hC : 1 ≤ C) (hy0 : 0 < y) (hy : 120000 * C ^ 8 ≤ y ^ 2) (hg : 0 < g)
    (hgy : g * (y ^ 8) ^ 5 ≤ 1) {G : X × X × T → ℝ≥0∞} (hG : Measurable G)
    {P U R : X × X × T → ℝ} (hU : ∀ p, 0 ≤ U p)
    (mixed : ∀ j l : ℕ, Bd μ ν G (fun p => |P p| ^ j * U p ^ l) (mixB C (y ^ 8) j l))
    {D : Set (X × X × T)} (supP : ∀ p ∈ D, |P p| ≤ C * y ^ 52)
    (supU : ∀ p ∈ D, U p ≤ C * (y ^ 8) ^ 11) (hR : ∀ p ∈ D, |R p| ≤ g ^ 2 * U p) :
    opN μ ν (fun p => D.indicator (fun p => ENNReal.ofReal |Real.exp (g * P p + R p) - 1|) p * G p)
      ≤ ENNReal.ofReal (14000 * C ^ 8 * (g * (y ^ 8) ^ 4)
          + 6 * C ^ 2 * Real.exp (-(y ^ 14 * Real.log y))) * opN μ ν G := by
  have hC0 : 0 < C := by linarith
  have hC8 : 1 ≤ C ^ 8 := one_le_pow₀ hC
  have hy32 : 32 * C ≤ y := by
    have : C ^ 2 ≤ C ^ 8 := pow_le_pow_right₀ hC (by norm_num)
    exact (pow_le_pow_iff_left₀ (by positivity) hy0.le two_ne_zero).1 (by nlinarith)
  have hy1 : 1 ≤ y := by linarith
  set x := y ^ 8 with hx
  have hx1 : 1 ≤ x := one_le_pow₀ hy1
  have hx0 : 0 < x := by linarith
  set M := ⌈y ^ 14⌉₊ with hMdef
  have hM : y ^ 14 ≤ M := Nat.le_ceil _
  have hM' : (M : ℝ) ≤ 2 * y ^ 14 := by
    have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y ^ 14 by positivity)).le
    have h1 : 1 ≤ y ^ 14 := one_le_pow₀ hy1
    linarith
  set δ := g * x ^ 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδx : δ * x ≤ 1 := by rw [hδ]; linarith [show g * x ^ 4 * x = g * x ^ 5 by ring]
  have hM1 : 60000 * C ^ 8 * (M * δ ^ 2) ≤ 1 := by
    have h1 : (δ * x) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hδx
    calc 60000 * C ^ 8 * (M * δ ^ 2) ≤ 60000 * C ^ 8 * (2 * y ^ 14 * δ ^ 2) := by gcongr
      _ = 120000 * C ^ 8 * (y ^ 14 * δ ^ 2) := by ring
      _ ≤ y ^ 2 * (y ^ 14 * δ ^ 2) := by gcongr
      _ = (δ * x) ^ 2 := by rw [hx]; ring
      _ ≤ 1 := h1
  have hM2 : 720000 * C ^ 10 * (M * (g ^ 2 * x ^ 5)) ^ 2 ≤ 1 := by
    have h1 : (g * x ^ 5) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) hgy
    have h2 : C ^ 10 ≤ C ^ 16 := pow_le_pow_right₀ hC (by norm_num)
    have h3 : (120000 * C ^ 8) ^ 2 ≤ (y ^ 2) ^ 2 := by gcongr
    have h4 : 2880000 * C ^ 10 ≤ y ^ 4 := by nlinarith [show 0 < C ^ 16 by positivity]
    have h5 : y ^ 32 ≤ y ^ 80 := pow_le_pow_right₀ hy1 (by norm_num)
    calc 720000 * C ^ 10 * (M * (g ^ 2 * x ^ 5)) ^ 2
        ≤ 720000 * C ^ 10 * (2 * y ^ 14 * (g ^ 2 * x ^ 5)) ^ 2 := by gcongr
      _ = 2880000 * C ^ 10 * (g ^ 4 * x ^ 10 * y ^ 28) := by ring
      _ ≤ y ^ 4 * (g ^ 4 * x ^ 10 * y ^ 28) := by gcongr
      _ = g ^ 4 * x ^ 10 * y ^ 32 := by ring
      _ ≤ g ^ 4 * x ^ 10 * y ^ 80 := by gcongr
      _ = (g * x ^ 5) ^ 4 := by rw [hx]; ring
      _ ≤ 1 := h1
  -- the six families of nonnegative polynomials
  let H : ℕ → X × X × T → ℝ := fun k p =>
      δ * ((2 * g) ^ (2 * k) / ((2 * k).factorial : ℝ)) * (|P p| ^ (2 * k) * U p ^ 0)
    + g ^ 2 / (4 * δ) * ((2 * g) ^ (2 * k) / ((2 * k).factorial : ℝ))
        * (|P p| ^ (2 * k + 2) * U p ^ 0)
    + g ^ 2 * ((2 * g) ^ (2 * k) / ((2 * k).factorial : ℝ)) * (|P p| ^ (2 * k) * U p ^ 1)
    + δ * ((2 * g ^ 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * (|P p| ^ 0 * U p ^ (2 * k))
    + g ^ 2 / (4 * δ) * ((2 * g ^ 2) ^ (2 * k) / ((2 * k).factorial : ℝ))
        * (|P p| ^ 2 * U p ^ (2 * k))
    + g ^ 2 * ((2 * g ^ 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) * (|P p| ^ 0 * U p ^ (2 * k + 1))
  have hHeq : ∀ k p, H k p = (δ + (g * P p) ^ 2 / (4 * δ) + g ^ 2 * U p) *
      ((2 * (g * P p)) ^ (2 * k) / ((2 * k).factorial : ℝ)
        + (2 * (g ^ 2 * U p)) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    intro k p
    have e1 : (2 * (g * P p)) ^ (2 * k) = (2 * g) ^ (2 * k) * |P p| ^ (2 * k) := by
      rw [← mul_assoc, mul_pow, pow_mul |P p|, sq_abs, ← pow_mul]
    have e2 : (g * P p) ^ 2 = g ^ 2 * |P p| ^ 2 := by rw [mul_pow, sq_abs]
    simp only [H]
    rw [e1, e2, ← mul_assoc 2 (g ^ 2), mul_pow (2 * g ^ 2)]
    ring
  have hH : ∀ k ∈ range M, Bd μ ν G (H k)
      (3 * C ^ 2 * δ * (855 * Real.exp 1 * C ^ 6 * (1 / 2) ^ k)) := by
    intro k hk
    refine Bd.weaken ?_ (coeffs hC hx1 hg hgy (mem_range.1 hk) hM1 hM2)
    exact (((((((mixed _ _).smul (by positivity)).add hG ((mixed _ _).smul (by positivity))).add hG
      ((mixed _ _).smul (by positivity))).add hG ((mixed _ _).smul (by positivity))).add hG
      ((mixed _ _).smul (by positivity))).add hG ((mixed _ _).smul (by positivity)))
  set τ := 6 * C ^ 2 * Real.exp (-(y ^ 14 * Real.log y)) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hBd := (Bd.sum hG (range M) hH).add hG (Bd.one.smul hτ0)
  have hsum : ∑ k ∈ range M, 3 * C ^ 2 * δ * (855 * Real.exp 1 * C ^ 6 * (1 / 2) ^ k) + τ * 1
      ≤ 14000 * C ^ 8 * δ + τ := by
    have : ∑ k ∈ range M, 3 * C ^ 2 * δ * (855 * Real.exp 1 * C ^ 6 * (1 / 2) ^ k)
        = 2565 * Real.exp 1 * C ^ 8 * δ * ∑ k ∈ range M, (1 / 2 : ℝ) ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this]
    have h1 := half_sum M
    have h2 := Real.exp_one_lt_d9
    have h3 : 2565 * Real.exp 1 * C ^ 8 * δ * ∑ k ∈ range M, (1 / 2 : ℝ) ^ k
        ≤ 2565 * Real.exp 1 * C ^ 8 * δ * 2 := by gcongr
    have h4 : 0 < C ^ 8 * δ := by positivity
    nlinarith
  refine le_trans (opN_mono fun p => ?_) (hBd.weaken hsum).le
  gcongr
  by_cases hp : p ∈ D
  swap
  · simp [hp]
  rw [Set.indicator_of_mem hp]
  apply ENNReal.ofReal_le_ofReal
  set q := g * P p with hq
  set b := g ^ 2 * U p with hb
  have hb0 : 0 ≤ b := mul_nonneg (by positivity) (hU p)
  refine (abs_exp_sub_one_le (q := q) hδ0 (hR p hp)).trans ?_
  set pre := δ + q ^ 2 / (4 * δ) + b with hpre
  have hpre0 : 0 ≤ pre := by positivity
  -- pointwise size on the cutoff set
  have hq1 : |q| ≤ C * y ^ 12 := by
    rw [hq, abs_mul, abs_of_pos hg]
    calc g * |P p| ≤ g * (C * y ^ 52) := by gcongr; exact supP p hp
      _ = C * y ^ 12 * (g * x ^ 5) := by rw [hx]; ring
      _ ≤ C * y ^ 12 * 1 := by gcongr
      _ = _ := by ring
  have hb1 : b ≤ C * y ^ 8 := by
    calc g ^ 2 * U p ≤ g ^ 2 * (C * x ^ 11) := by gcongr; exact supU p hp
      _ = C * y ^ 8 * (g * x ^ 5) ^ 2 := by rw [hx]; ring
      _ ≤ C * y ^ 8 * 1 := by gcongr; exact pow_le_one₀ (by positivity) hgy
      _ = _ := by ring
  have hy32' : 1 ≤ y ^ 32 := one_le_pow₀ hy1
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hCle : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  have hpre1 : pre ≤ 3 * C ^ 2 * y ^ 32 := by
    have a1 : δ ≤ C ^ 2 * y ^ 32 := by
      have : δ ≤ 1 := (le_mul_of_one_le_right hδ0.le hx1).trans hδx
      nlinarith
    have a2 : q ^ 2 / (4 * δ) ≤ C ^ 2 * y ^ 32 := by
      have hP2 : |P p| ^ 2 ≤ (C * y ^ 52) ^ 2 := by gcongr; exact supP p hp
      rw [div_le_iff₀ (by positivity), hq, mul_pow, ← sq_abs (P p)]
      calc g ^ 2 * |P p| ^ 2 ≤ g ^ 2 * (C * y ^ 52) ^ 2 := by gcongr
        _ = C ^ 2 * y ^ 32 * δ * (g * x ^ 5) := by rw [hδ, hx]; ring
        _ ≤ C ^ 2 * y ^ 32 * δ * 1 := by gcongr
        _ ≤ C ^ 2 * y ^ 32 * (4 * δ) := by
          have : 0 ≤ C ^ 2 * y ^ 32 * δ := by positivity
          linarith
    have a3 : b ≤ C ^ 2 * y ^ 32 := hb1.trans (by
      gcongr
      norm_num)
    linarith
  have tq := cosh_le_trunc (2 * q) hy1 M
  have tb := cosh_le_trunc (2 * b) hy1 M
  have cb : ∀ z : ℝ, |z| ≤ C * y ^ 12 → Real.cosh (y * (2 * z)) ≤ Real.exp (2 * C * y ^ 13) := by
    intro z hz
    rw [← Real.cosh_abs]
    have h1 : |y * (2 * z)| ≤ 2 * C * y ^ 13 := by
      rw [abs_mul, abs_mul, abs_of_pos hy0, abs_two]
      calc y * (2 * |z|) ≤ y * (2 * (C * y ^ 12)) := by gcongr
        _ = _ := by ring
    refine le_trans ?_ (Real.exp_le_exp.2 h1)
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -|y * (2 * z)| ≤ |y * (2 * z)| by
      linarith [abs_nonneg (y * (2 * z))])
    linarith
  have cq := cb q hq1
  have cb' := cb b (by
    rw [abs_of_nonneg hb0]
    exact hb1.trans (by gcongr; norm_num))
  have ht := tail_bound hC hy32 hM
  calc pre * (Real.cosh (2 * q) + Real.cosh (2 * b))
      ≤ pre * ((∑ k ∈ range M, (2 * q) ^ (2 * k) / ((2 * k).factorial : ℝ)
          + ∑ k ∈ range M, (2 * b) ^ (2 * k) / ((2 * k).factorial : ℝ))
          + 2 * Real.exp (2 * C * y ^ 13) / y ^ (2 * M)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpre0
        have : Real.cosh (y * (2 * q)) / y ^ (2 * M) + Real.cosh (y * (2 * b)) / y ^ (2 * M)
            ≤ 2 * Real.exp (2 * C * y ^ 13) / y ^ (2 * M) := by
          rw [← add_div]; gcongr; linarith
        linarith
    _ = ∑ k ∈ range M, H k p + pre * (2 * Real.exp (2 * C * y ^ 13) / y ^ (2 * M)) := by
        rw [mul_add, ← sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun k _ => (hHeq k p).symm
    _ ≤ ∑ k ∈ range M, H k p + τ * 1 := by
        refine add_le_add_right ?_ _
        rw [mul_one]
        refine le_trans ?_ ht
        rw [mul_div_assoc (3 * C ^ 2 * y ^ 32)]
        exact mul_le_mul_of_nonneg_right hpre1 (by positivity)

end P4
