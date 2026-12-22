import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Field

/-!
# Levels of a Gaussian transfer from its coherent states

Let `e u`, `u ∈ ℝ^J`, span a dense subspace of a real Hilbert space, with `⟨e u, e v⟩ = exp(u·v)`, and let
`B` be a bounded bilinear form with `B(e u, e v) = L exp(Σ r_j u_j v_j)`, `0 ≤ r_j ≤ 1`. Then
`B(f,f) ≤ L ‖f‖²`, and `B(f,f) ≤ L ρ ‖f‖²` when `f` is orthogonal to `e 0` and to the one-quantum vectors
and `r_i r_j ≤ ρ`. Completeness of Hermite functions is not used.
-/

open Finset

namespace P4

variable {J : Type*} [Fintype J]

/-- Powers of a finite sum over words. -/
theorem pow_words (a : J → ℝ) (n : ℕ) : (∑ j, a j) ^ n = ∑ p : Fin n → J, ∏ i, a (p i) :=
  Fintype.sum_pow _ _

/-- One Taylor order is positive semidefinite. -/
theorem order_nonneg {K : Type*} (s : Finset K) (c : K → ℝ) (u : K → J → ℝ) (r : J → ℝ) (ρ : ℝ) (n : ℕ)
    (h : ∀ p : Fin n → J, ∏ i, r (p i) ≤ ρ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (∑ j, u a j * u b j) ^ n - (∑ j, r j * (u a j * u b j)) ^ n) := by
  have e : ∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (∑ j, u a j * u b j) ^ n
      - (∑ j, r j * (u a j * u b j)) ^ n)
      = ∑ p : Fin n → J, (ρ - ∏ i, r (p i)) * (∑ a ∈ s, c a * ∏ i, u a (p i)) ^ 2 := by
    have : ∀ a b, c a * c b * (ρ * (∑ j, u a j * u b j) ^ n - (∑ j, r j * (u a j * u b j)) ^ n)
        = ∑ p : Fin n → J, (ρ - ∏ i, r (p i)) * ((c a * ∏ i, u a (p i)) * (c b * ∏ i, u b (p i))) := by
      intro a b
      rw [pow_words, pow_words, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp only [prod_mul_distrib]; ring
    simp only [this]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_sum]
  rw [e]
  exact sum_nonneg fun p _ => mul_nonneg (sub_nonneg.2 (h p)) (sq_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- A continuous quadratic expression nonnegative on finite combinations is nonnegative. -/
theorem dense_nonneg {K : Type*} (e : K → H) (hd : Dense (Submodule.span ℝ (Set.range e) : Set H))
    {Q : H → ℝ} (hQ : Continuous Q)
    (h : ∀ (s : Finset K) (c : K → ℝ), 0 ≤ Q (∑ a ∈ s, c a • e a)) (f : H) : 0 ≤ Q f := by
  have hc : IsClosed {f | 0 ≤ Q f} := isClosed_le continuous_const hQ
  have : (Submodule.span ℝ (Set.range e) : Set H) ⊆ {f | 0 ≤ Q f} := by
    intro g hg
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
    exact h c.support c
  exact (hc.closure_subset_iff.2 this) (hd f)

theorem exp_hasSum (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

variable (B : H →L[ℝ] H →L[ℝ] ℝ) (e : (J → ℝ) → H) {L : ℝ} {r : J → ℝ}

/-- First level. -/
theorem first_level (hd : Dense (Submodule.span ℝ (Set.range e) : Set H)) (hL : 0 ≤ L)
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (he : ∀ u v, ⟪e u, e v⟫ = Real.exp (∑ j, u j * v j))
    (hB : ∀ u v, B (e u) (e v) = L * Real.exp (∑ j, r j * (u j * v j))) (f : H) :
    B f f ≤ L * ⟪f, f⟫ := by
  have hQ : Continuous fun f => L * ⟪f, f⟫ - B f f := by fun_prop
  refine sub_nonneg.1 (dense_nonneg e hd hQ (fun s c => ?_) f)
  have e1 : L * ⟪∑ a ∈ s, c a • e a, ∑ a ∈ s, c a • e a⟫ - B (∑ a ∈ s, c a • e a) (∑ a ∈ s, c a • e a)
      = L * ∑ a ∈ s, ∑ b ∈ s, c a * c b * (Real.exp (∑ j, a j * b j)
          - Real.exp (∑ j, r j * (a j * b j))) := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, he, hB, mul_sum,
      ← sum_sub_distrib]
    exact sum_comm.trans <| sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e1]
  refine mul_nonneg hL ?_
  have hs : HasSum (fun n : ℕ => ∑ a ∈ s, ∑ b ∈ s, c a * c b * (1 * (∑ j, a j * b j) ^ n
      - (∑ j, r j * (a j * b j)) ^ n) / n.factorial)
      (∑ a ∈ s, ∑ b ∈ s, c a * c b * (Real.exp (∑ j, a j * b j) - Real.exp (∑ j, r j * (a j * b j)))) := by
    refine hasSum_sum fun a _ => hasSum_sum fun b _ => ?_
    refine (((exp_hasSum _).sub (exp_hasSum _)).mul_left (c a * c b)).congr_fun fun n => ?_
    ring
  refine hs.nonneg fun n => ?_
  simp only [← sum_div]
  refine div_nonneg (order_nonneg s c (fun a => a) r 1 n fun p => ?_) (by positivity)
  exact prod_le_one (fun i _ => hr0 _) fun i _ => hr1 _

/-- Second level, orthogonally to the vacuum and to the one-quantum vectors. -/
theorem second_level (hd : Dense (Submodule.span ℝ (Set.range e) : Set H)) (hL : 0 ≤ L) {ρ : ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) (hρ : ∀ i j, r i * r j ≤ ρ)
    (he : ∀ u v, ⟪e u, e v⟫ = Real.exp (∑ j, u j * v j))
    (hB : ∀ u v, B (e u) (e v) = L * Real.exp (∑ j, r j * (u j * v j)))
    (l : J → H) (hl : ∀ j v, ⟪l j, e v⟫ = v j) (f : H) (h0 : ⟪e 0, f⟫ = 0) (h1 : ∀ j, ⟪l j, f⟫ = 0) :
    B f f ≤ L * ρ * ⟪f, f⟫ := by
  have hQ : Continuous fun f => L * (ρ * ⟪f, f⟫ + (1 - ρ) * ⟪e 0, f⟫ ^ 2 + ∑ j, (r j - ρ) * ⟪l j, f⟫ ^ 2)
      - B f f := by fun_prop
  have key : 0 ≤ L * (ρ * ⟪f, f⟫ + (1 - ρ) * ⟪e 0, f⟫ ^ 2 + ∑ j, (r j - ρ) * ⟪l j, f⟫ ^ 2) - B f f := by
    refine dense_nonneg e hd hQ (fun s c => ?_) f
    have q0 : ⟪e 0, ∑ a ∈ s, c a • e a⟫ ^ 2 = ∑ a ∈ s, ∑ b ∈ s, c a * c b := by
      simp only [inner_sum, real_inner_smul_right, he, Pi.zero_apply, zero_mul, sum_const_zero,
        Real.exp_zero, mul_one]
      rw [sq, sum_mul_sum]
    have q1 : ∀ j, ⟪l j, ∑ a ∈ s, c a • e a⟫ ^ 2 = ∑ a ∈ s, ∑ b ∈ s, c a * c b * (a j * b j) := by
      intro j
      simp only [inner_sum, real_inner_smul_right, hl]
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    have q2 : ∑ j, (r j - ρ) * ⟪l j, ∑ a ∈ s, c a • e a⟫ ^ 2
        = ∑ a ∈ s, ∑ b ∈ s, c a * c b * (∑ j, r j * (a j * b j) - ρ * ∑ j, a j * b j) := by
      simp only [q1, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have q3 : ⟪∑ a ∈ s, c a • e a, ∑ a ∈ s, c a • e a⟫
        = ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, a j * b j) := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, he]
      exact sum_comm.trans <| sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    have q4 : B (∑ a ∈ s, c a • e a) (∑ a ∈ s, c a • e a)
        = L * ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, r j * (a j * b j)) := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, hB, mul_sum]
      exact sum_comm.trans <| sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [q0, q2, q3, q4, ← mul_sub]
    refine mul_nonneg hL ?_
    have e1 : ρ * (∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, a j * b j))
        + (1 - ρ) * (∑ a ∈ s, ∑ b ∈ s, c a * c b)
        + ∑ a ∈ s, ∑ b ∈ s, c a * c b * (∑ j, r j * (a j * b j) - ρ * ∑ j, a j * b j)
        - ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, r j * (a j * b j))
        = ∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (Real.exp (∑ j, a j * b j) - 1 - ∑ j, a j * b j)
          - (Real.exp (∑ j, r j * (a j * b j)) - 1 - ∑ j, r j * (a j * b j))) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]; ring
    rw [e1]
    have tail : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ (n + 2) / (n + 2).factorial) (Real.exp x - 1 - x) := by
      intro x
      have := (hasSum_nat_add_iff' 2).2 (exp_hasSum x)
      simpa [sum_range_succ, sub_sub] using this
    have hs : HasSum (fun n : ℕ => ∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (∑ j, a j * b j) ^ (n + 2)
        - (∑ j, r j * (a j * b j)) ^ (n + 2)) / (n + 2).factorial)
        (∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (Real.exp (∑ j, a j * b j) - 1 - ∑ j, a j * b j)
          - (Real.exp (∑ j, r j * (a j * b j)) - 1 - ∑ j, r j * (a j * b j)))) := by
      refine hasSum_sum fun a _ => hasSum_sum fun b _ => ?_
      refine ((((tail _).mul_left ρ).sub (tail _)).mul_left (c a * c b)).congr_fun fun n => ?_
      ring
    refine hs.nonneg fun n => ?_
    simp only [← sum_div]
    refine div_nonneg (order_nonneg s c (fun a => a) r ρ (n + 2) fun p => ?_) (by positivity)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    calc _ ≤ r (p 0) * r (p (Fin.succ 0)) * 1 :=
          mul_le_mul_of_nonneg_left (prod_le_one (fun i _ => hr0 _) fun i _ => hr1 _)
            (mul_nonneg (hr0 _) (hr0 _))
      _ ≤ ρ := by rw [mul_one]; exact hρ _ _
  simp only [h0, h1] at key
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero,
    add_zero] at key
  linarith

end P4
