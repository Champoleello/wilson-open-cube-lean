import P4Uniform.Band

/-!
# A band for an operator that is close to a model in another Hilbert space

`P` relates vectors of `H` with vectors of `K`; the forms agree on related vectors up to `ε`. The model
form `B` has exact eigenvectors `e₀, e j`. Related vectors in `H` are an approximate band.
-/

open Finset

namespace P4

set_option linter.unusedSectionVars false

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Two close forms on related vectors. -/
structure Pair (T : H →L[ℝ] H) (B : K →L[ℝ] K →L[ℝ] ℝ) (V : Submodule ℝ H) (P : Submodule ℝ (H × K))
    (ε : ℝ) : Prop where
  sy : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫
  bs : ∀ x y, B x y = B y x
  tv : ∀ f, T f ∈ V
  ex : ∀ φ ∈ V, ∃ F, (φ, F) ∈ P ∧ ‖F‖ = ‖φ‖ ∧ ∀ ψ E, (ψ, E) ∈ P → ⟪ψ, φ⟫ = ⟪E, F⟫
  cl : ∀ φ F, (φ, F) ∈ P → |⟪T φ, φ⟫ - B F F| ≤ ε * ‖F‖ ^ 2
  ε0 : 0 ≤ ε

namespace Pair

variable {T : H →L[ℝ] H} {B : K →L[ℝ] K →L[ℝ] ℝ} {V : Submodule ℝ H} {P : Submodule ℝ (H × K)} {ε : ℝ}
  (A : Pair T B V P ε)
include A

theorem bil {φ ψ : H} {F E : K} (h1 : (φ, F) ∈ P) (h2 : (ψ, E) ∈ P) :
    |⟪T φ, ψ⟫ - B F E| ≤ ε * (‖F‖ ^ 2 + ‖E‖ ^ 2) / 2 := by
  have a := A.cl _ _ (P.add_mem h1 h2)
  have b := A.cl _ _ (P.sub_mem h1 h2)
  have e1 : ⟪T (φ + ψ), φ + ψ⟫ - B (F + E) (F + E) - (⟪T (φ - ψ), φ - ψ⟫ - B (F - E) (F - E))
      = 4 * (⟪T φ, ψ⟫ - B F E) := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      _root_.add_apply, _root_.sub_apply]
    rw [A.sy ψ φ, real_inner_comm (T φ) ψ, A.bs E F]; ring
  have e2 := parallelogram_law_with_norm ℝ F E
  have a' := abs_le.1 a
  have b' := abs_le.1 b
  have e3 : ε * ‖F + E‖ ^ 2 + ε * ‖F - E‖ ^ 2 = 2 * (ε * (‖F‖ ^ 2 + ‖E‖ ^ 2)) := by
    rw [← mul_add]; linear_combination ε * e2
  rw [abs_le]; constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]

/-- The part of a model vector which is lost. -/
theorem off {u : H} {e : K} {r : ℝ} (hu : u ∈ V) (h : (u, e) ∈ P) (he : ‖e‖ = 1) (hr : 1 / 2 ≤ r)
    (hB : ∀ F, B e F = r * ⟪e, F⟫) : ∃ F, (u, F) ∈ P ∧ (∀ ψ E, (ψ, E) ∈ P → ⟪ψ, u⟫ = ⟪E, F⟫) ∧
      ‖e - F‖ ^ 2 = 1 - ‖u‖ ^ 2 ∧ 1 - ‖u‖ ^ 2 ≤ 2 * ε := by
  obtain ⟨F, a, b, c⟩ := A.ex u hu
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have eF : ⟪e, F⟫ = ‖u‖ ^ 2 := by rw [← c u e h, real_inner_self_eq_norm_sq]
  have k : ‖e - F‖ ^ 2 = 1 - ‖u‖ ^ 2 := by rw [@norm_sub_sq_real, he, eF, b]; ring
  refine ⟨F, a, c, k, ?_⟩
  have m0 : ((0 : H), e - F) ∈ P := by have := P.sub_mem h a; simpa using this
  have d := (abs_le.1 (A.bil h m0)).1
  rw [inner_zero_right, hB, inner_sub_right, ee, eF, he, k] at d
  have n0 : 0 ≤ 1 - ‖u‖ ^ 2 := by rw [← k]; positivity
  have := A.ε0
  nlinarith [sq_nonneg ‖u‖, mul_nonneg this (sq_nonneg ‖u‖), mul_nonneg n0 (sub_nonneg.2 hr)]

theorem near {u : H} {e : K} {r : ℝ} (hu : u ∈ V) (h : (u, e) ∈ P) (he : ‖e‖ = 1)
    (hB : ∀ F, B e F = r * ⟪e, F⟫) : ‖T u - r • u‖ ≤ ε := by
  obtain ⟨h', hh⟩ : ∃ h', h' = T u - r • u := ⟨_, rfl⟩
  rw [← hh]
  have hV : h' ∈ V := by rw [hh]; exact V.sub_mem (A.tv u) (V.smul_mem _ hu)
  obtain ⟨F, a, b, c⟩ := A.ex h' hV
  rcases eq_or_ne h' 0 with z | z
  · rw [z, norm_zero]; exact A.ε0
  have n := norm_pos_iff.2 z
  have d := (abs_le.1 (A.bil h (P.smul_mem ‖h'‖⁻¹ a))).2
  have e1 : ⟪T u, h'⟫ - r * ⟪e, F⟫ = ‖h'‖ ^ 2 := by
    have e0 : ⟪T u - r • u, h'⟫ = ⟪T u, h'⟫ - r * ⟪u, h'⟫ := by rw [inner_sub_left, real_inner_smul_left]
    rw [← c u e h, ← e0, ← hh, real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_right, hB, norm_smul, norm_inv, norm_norm, he] at d
  rw [b, inv_mul_cancel₀ n.ne'] at d
  have e2 : ‖h'‖⁻¹ * ⟪T u, h'⟫ - r * (‖h'‖⁻¹ * ⟪e, F⟫) = ‖h'‖ := by
    calc _ = ‖h'‖⁻¹ * (⟪T u, h'⟫ - r * ⟪e, F⟫) := by ring
      _ = _ := by rw [e1, sq, inv_mul_cancel_left₀ n.ne']
  rw [e2] at d
  linarith

theorem band {g : H} {e0 : K} {κ : Type*} [Fintype κ] [DecidableEq κ] (hcard : Fintype.card κ = 6)
    {w : κ → H} {e : κ → K} {r r' γ R θ : ℝ} (cpt : IsCompactOperator T)
    (gV : g ∈ V) (wV : ∀ j, w j ∈ V) (gP : (g, e0) ∈ P) (wP : ∀ j, (w j, e j) ∈ P) (n0 : ‖e0‖ = 1)
    (no : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0) (B0 : ∀ F, B e0 F = ⟪e0, F⟫)
    (Bw : ∀ j F, B (e j) F = r * ⟪e j, F⟫)
    (quad : ∀ φ F, (φ, F) ∈ P → B F F ≤ r' * ‖F‖ ^ 2 + (1 - r') * ⟪e0, F⟫ ^ 2 + (r - r') * ∑ j, ⟪e j, F⟫ ^ 2)
    (hγ : 0 < γ) (g1 : r' + γ ≤ r) (g2 : r + γ ≤ 1) (hr' : 1 / 2 ≤ r') (hR : 1 - r' ≤ R * γ)
    (hε : 2 * ε ≤ θ * γ) (hθ : 0 < θ) (small : (3 + 28 * R) * θ ≤ 1 / 100) :
    Band T (· ∈ V) g w r r' γ (θ * γ) R θ := by
  have r2 : 1 / 2 ≤ r := by linarith
  have ne : ∀ j, ‖e j‖ = 1 := fun j => by
    have := no j j
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (e j)]
  have B0' : ∀ F, B e0 F = 1 * ⟪e0, F⟫ := fun F => by rw [B0, one_mul]
  have ε0 := A.ε0
  refine ⟨A.sy, cpt, fun l f hl h => ?_, hcard, ?_, fun i j => ?_, ?_, fun j => ?_, fun f hf => ?_, hγ, g1, g2,
    hr', hR, rfl, hθ, small⟩
  · have := V.smul_mem l⁻¹ (A.tv f)
    rwa [h, smul_smul, inv_mul_cancel₀ hl, one_smul] at this
  · obtain ⟨F, a, c, k, d⟩ := A.off gV gP n0 (by norm_num) B0'
    have : 0 ≤ 1 - ‖g‖ ^ 2 := by rw [← k]; positivity
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨F, a, c, k, d⟩ := A.off (wV j) (wP j) (ne j) r2 (Bw j)
    have m0 : ((0 : H), e j - F) ∈ P := by have := P.sub_mem (wP j) a; simpa using this
    have q := A.bil (wP i) m0
    rw [inner_zero_right, Bw, inner_sub_right, no, ← c _ _ (wP i), ne, k, zero_sub, abs_neg, abs_mul,
      abs_of_pos (by linarith)] at q
    rw [abs_sub_comm]
    have := abs_nonneg ((if i = j then (1 : ℝ) else 0) - ⟪w i, w j⟫)
    have n1 : 0 ≤ ε * ‖w j‖ ^ 2 := by positivity
    nlinarith
  · have := A.near gV gP n0 B0'
    rw [one_smul] at this; linarith
  · linarith [A.near (wV j) (wP j) (ne j) (Bw j)]
  · obtain ⟨F, a, b, c⟩ := A.ex f hf
    have q := quad f F a
    have d := (abs_le.1 (A.cl f F a)).2
    have e1 : ∀ j, ⟪w j, f⟫ = ⟪e j, F⟫ := fun j => c _ _ (wP j)
    simp only [e1]
    rw [c _ _ gP]
    rw [b] at q d
    nlinarith [sq_nonneg ‖f‖]

end Pair

end P4
