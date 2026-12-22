import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar estimates behind the uniform comparison

`δ = g m⁴`, `ε = g² m⁵`; these are the bounds on the truncated series and on its tail.
-/

open Finset

namespace P4

/-- Pointwise majorant, with no sign condition on `q`. -/
theorem abs_exp_sub_one_le {q R b δ : ℝ} (hδ : 0 < δ) (hR : |R| ≤ b) :
    |Real.exp (q + R) - 1| ≤
      (δ + q ^ 2 / (4 * δ) + b) * (Real.cosh (2 * q) + Real.cosh (2 * b)) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hR
  set u := |q| + b with hu
  have hu0 : 0 ≤ u := by positivity
  have hx : |q + R| ≤ u := (abs_add_le _ _).trans (by linarith)
  have h1 : |Real.exp (q + R) - 1| ≤ u * Real.exp u := by
    rcases abs_le.1 hx with ⟨h2, h3⟩
    rw [abs_le]
    constructor
    · have a1 : 1 - u ≤ Real.exp (q + R) := by linarith [Real.add_one_le_exp (q + R)]
      have a2 : u ≤ u * Real.exp u := le_mul_of_one_le_right hu0 (Real.one_le_exp hu0)
      linarith
    · have a1 : Real.exp (q + R) ≤ Real.exp u := Real.exp_le_exp.2 h3
      have a2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have a3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      have a4 := Real.exp_pos u
      nlinarith
  have h2 : u ≤ δ + q ^ 2 / (4 * δ) + b := by
    have : |q| ≤ δ + q ^ 2 / (4 * δ) := by
      rw [← sq_abs q, ← sub_nonneg]
      have : δ + |q| ^ 2 / (4 * δ) - |q| = (2 * δ - |q|) ^ 2 / (4 * δ) := by field_simp; ring
      rw [this]; positivity
    linarith
  have h3 : Real.exp u ≤ Real.cosh (2 * q) + Real.cosh (2 * b) := by
    have e1 : Real.exp (2 * |q|) ≤ 2 * Real.cosh (2 * q) := by
      rw [← Real.cosh_abs (2 * q), abs_mul, abs_two, Real.cosh_eq]
      linarith [Real.exp_pos (-(2 * |q|))]
    have e2 : Real.exp (2 * b) ≤ 2 * Real.cosh (2 * b) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * b))]
    have e3 : Real.exp (2 * |q|) = Real.exp |q| ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have e4 : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hu, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp |q| - Real.exp b)]
  calc _ ≤ u * Real.exp u := h1
    _ ≤ _ := mul_le_mul h2 h3 (Real.exp_pos _).le (hu0.trans h2)

/-- Truncation of `cosh` with a rescaled tail. -/
theorem cosh_le_trunc (x : ℝ) {lam : ℝ} (hl : 1 ≤ lam) (M : ℕ) :
    Real.cosh x ≤ ∑ k ∈ range M, x ^ (2 * k) / (2 * k).factorial
      + Real.cosh (lam * x) / lam ^ (2 * M) := by
  have hl0 : 0 < lam := by linarith
  have H := Real.hasSum_cosh x
  have H' := (Real.hasSum_cosh (lam * x)).div_const (lam ^ (2 * M))
  have hs := (hasSum_sum_of_ne_finset_zero (s := range M)
    (f := fun k => if k ∈ range M then x ^ (2 * k) / ((2 * k).factorial : ℝ) else 0)
    (fun b hb => by simp [hb])).add H'
  have := hasSum_le (fun k => ?_) H hs
  · refine this.trans (le_of_eq ?_)
    congr 1
    exact sum_congr rfl fun k hk => by simp [hk]
  · by_cases hk : k ∈ range M
    · simp only [hk, if_true]
      have : 0 ≤ (lam * x) ^ (2 * k) / ((2 * k).factorial : ℝ) / lam ^ (2 * M) := by
        have : 0 ≤ (lam * x) ^ (2 * k) := by rw [pow_mul]; positivity
        positivity
      linarith
    · simp only [hk, if_false, zero_add]
      have hk' : M ≤ k := by simpa using hk
      have h1 : lam ^ (2 * M) ≤ lam ^ (2 * k) := pow_le_pow_right₀ hl (by omega)
      have h2 : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
      rw [mul_pow, div_right_comm]
      gcongr
      rw [le_div_iff₀ (by positivity)]
      nlinarith

/-- `(k+1)^{2k} / (2k)! ≤ e^{k+1}`. -/
theorem pow_div_fact (k : ℕ) :
    ((k : ℝ) + 1) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.exp 1 * Real.exp 1 ^ k := by
  have := Real.pow_div_factorial_le_exp ((k : ℝ) + 1) (by positivity) (2 * k)
  refine this.trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

theorem succ_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))

/-- Rearrangement of powers used in `W_bound`. -/
theorem W_alg (C n Y f : ℝ) (k : ℕ) :
    C ^ (6 * k + 6) * (7 * n) ^ (3 * k + 3) * (4 * C ^ 2 * Y) ^ k / f
      = 343 * C ^ 6 * n ^ 3 * (1372 * C ^ 8 * (n * Y)) ^ k * (n ^ (2 * k) / f) := by
  have a : (7 * n) ^ (3 * k + 3) = 343 ^ k * n ^ (3 * k) * (343 * n ^ 3) := by
    rw [pow_add, pow_mul, show (7 * n) ^ 3 = 343 * n ^ 3 by ring, mul_pow, ← pow_mul]
  have b : (1372 * C ^ 8 * (n * Y)) ^ k = 343 ^ k * C ^ (6 * k) * n ^ k * (4 * C ^ 2 * Y) ^ k := by
    rw [show 1372 * C ^ 8 * (n * Y) = 343 * C ^ 6 * n * (4 * C ^ 2 * Y) by ring, mul_pow, mul_pow,
      mul_pow, ← pow_mul]
  rw [a, b]
  generalize (4 * C ^ 2 * Y) ^ k = Z
  generalize (343 : ℝ) ^ k = N
  ring

/-- Rearrangement of powers used in `Z_bound`. -/
theorem Z_alg (C n Y f : ℝ) (k : ℕ) :
    C ^ (8 * k + 6) * (8 * n) ^ (4 * k + 3) * (4 * C ^ 2 * Y) ^ k / f
      = 512 * C ^ 6 * n ^ 3 * (16384 * C ^ 10 * (n ^ 2 * Y)) ^ k * (n ^ (2 * k) / f) := by
  have a : (8 * n) ^ (4 * k + 3) = 4096 ^ k * n ^ (4 * k) * (512 * n ^ 3) := by
    rw [pow_add, pow_mul, show (8 * n) ^ 4 = 4096 * n ^ 4 by ring, mul_pow, ← pow_mul]; ring
  have b : (16384 * C ^ 10 * (n ^ 2 * Y)) ^ k
      = 4096 ^ k * C ^ (8 * k) * n ^ (2 * k) * (4 * C ^ 2 * Y) ^ k := by
    rw [show 16384 * C ^ 10 * (n ^ 2 * Y) = 4096 * C ^ 8 * n ^ 2 * (4 * C ^ 2 * Y) by ring,
      mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [a, b]
  generalize (4 * C ^ 2 * Y) ^ k = Z
  generalize (4096 : ℝ) ^ k = N
  ring

theorem geom_alg (a E Y : ℝ) (k : ℕ) :
    a * ((2 : ℝ) ^ k) ^ 3 * Y ^ k * (E * E ^ k) = a * E * (8 * E * Y) ^ k := by
  have t : ((2 : ℝ) ^ k) ^ 3 = 8 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [t, mul_pow, mul_pow]; ring

/-- The cubic series, term by term. -/
theorem W_bound {C δ : ℝ} (hC : 1 ≤ C) {k M : ℕ} (hk : k < M)
    (hM : 60000 * C ^ 8 * (M * δ ^ 2) ≤ 1) :
    C ^ (6 * k + 6) * (6 * k + 7 : ℝ) ^ (3 * k + 3) * (2 * C * δ) ^ (2 * k)
      / ((2 * k).factorial : ℝ) ≤ 343 * Real.exp 1 * C ^ 6 * (1 / 2) ^ k := by
  have hC0 : 0 < C := by linarith
  have he := Real.exp_one_lt_d9
  have hk1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
  have h7 : (6 * k + 7 : ℝ) ≤ 7 * (k + 1) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsq : (2 * C * δ) ^ (2 * k) = (4 * C ^ 2 * δ ^ 2) ^ k := by rw [pow_mul]; ring
  rw [hsq]
  calc _ ≤ C ^ (6 * k + 6) * (7 * (k + 1) : ℝ) ^ (3 * k + 3) * (4 * C ^ 2 * δ ^ 2) ^ k
        / ((2 * k).factorial : ℝ) := by gcongr
    _ = 343 * C ^ 6 * ((k + 1 : ℝ)) ^ 3 * (1372 * C ^ 8 * ((k + 1) * δ ^ 2)) ^ k
        * (((k : ℝ) + 1) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
        rw [← W_alg]
    _ ≤ 343 * C ^ 6 * ((2 : ℝ) ^ k) ^ 3 * (1372 * C ^ 8 * (M * δ ^ 2)) ^ k
        * (Real.exp 1 * Real.exp 1 ^ k) := by
        gcongr
        · exact succ_le_two_pow k
        · exact pow_div_fact k
    _ = 343 * Real.exp 1 * C ^ 6 * (8 * 1372 * Real.exp 1 * C ^ 8 * (M * δ ^ 2)) ^ k := by
        rw [geom_alg]; ring_nf
    _ ≤ _ := by
        gcongr
        have : 0 ≤ C ^ 8 * (M * δ ^ 2) := by positivity
        nlinarith

/-- The quartic series, term by term. -/
theorem Z_bound {C ε : ℝ} (hC : 1 ≤ C) {k M : ℕ} (hk : k < M)
    (hM : 720000 * C ^ 10 * (M * ε) ^ 2 ≤ 1) :
    C ^ (8 * k + 6) * (8 * k + 7 : ℝ) ^ (4 * k + 3) * (2 * C * ε) ^ (2 * k)
      / ((2 * k).factorial : ℝ) ≤ 512 * Real.exp 1 * C ^ 6 * (1 / 2) ^ k := by
  have hC0 : 0 < C := by linarith
  have he := Real.exp_one_lt_d9
  have hk1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
  have h7 : (8 * k + 7 : ℝ) ≤ 8 * (k + 1) := by linarith
  have hsq : (2 * C * ε) ^ (2 * k) = (4 * C ^ 2 * ε ^ 2) ^ k := by rw [pow_mul]; ring
  rw [hsq]
  calc _ ≤ C ^ (8 * k + 6) * (8 * (k + 1) : ℝ) ^ (4 * k + 3) * (4 * C ^ 2 * ε ^ 2) ^ k
        / ((2 * k).factorial : ℝ) := by gcongr
    _ = 512 * C ^ 6 * ((k + 1 : ℝ)) ^ 3 * (16384 * C ^ 10 * ((k + 1) ^ 2 * ε ^ 2)) ^ k
        * (((k : ℝ) + 1) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
        rw [← Z_alg]
    _ ≤ 512 * C ^ 6 * ((2 : ℝ) ^ k) ^ 3 * (16384 * C ^ 10 * ((M : ℝ) ^ 2 * ε ^ 2)) ^ k
        * (Real.exp 1 * Real.exp 1 ^ k) := by
        gcongr
        · exact succ_le_two_pow k
        · exact pow_div_fact k
    _ = 512 * Real.exp 1 * C ^ 6 * (8 * 16384 * Real.exp 1 * C ^ 10 * (M * ε) ^ 2) ^ k := by
        rw [geom_alg]; ring_nf
    _ ≤ _ := by
        gcongr
        have : 0 ≤ C ^ 10 * (M * ε) ^ 2 := by positivity
        nlinarith

theorem half_sum (M : ℕ) : ∑ k ∈ range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) M
  rw [this]
  have : (0 : ℝ) < (1 / 2) ^ M := by positivity
  rw [div_le_iff_of_neg (by norm_num)]; linarith

/-- The factor `(C √(s+1))^s` is monotone in `s`. -/
theorem root_mono {C : ℝ} (hC : 1 ≤ C) {s n : ℕ} (h : s ≤ 2 * n) :
    (C * √(s + 1)) ^ s ≤ C ^ (2 * n) * (2 * n + 1 : ℝ) ^ n := by
  have h' : (s : ℝ) ≤ 2 * n := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  calc (C * √(s + 1)) ^ s ≤ (C * √(2 * n + 1)) ^ s := by gcongr
    _ ≤ (C * √(2 * n + 1)) ^ (2 * n) := by
        apply pow_le_pow_right₀ _ h
        have : 1 ≤ √(2 * n + 1 : ℝ) := Real.one_le_sqrt.2 (by linarith)
        nlinarith
    _ = _ := by rw [mul_pow, pow_mul (√_), Real.sq_sqrt (by positivity)]

end P4
