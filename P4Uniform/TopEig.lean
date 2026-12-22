import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# The top of a compact symmetric operator

The least `c ≥ 0` with `⟪T f, f⟫ ≤ c ‖f‖²`, when positive, is an eigenvalue.
-/

namespace P4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Least nonnegative upper bound of the quadratic form. -/
noncomputable def lev (T : H →L[ℝ] H) : ℝ := sInf {c | 0 ≤ c ∧ ∀ f, ⟪T f, f⟫ ≤ c * ‖f‖ ^ 2}

theorem lev_ne (T : H →L[ℝ] H) : ({c | 0 ≤ c ∧ ∀ f, ⟪T f, f⟫ ≤ c * ‖f‖ ^ 2} : Set ℝ).Nonempty :=
  ⟨‖T‖, norm_nonneg _, fun f => by
    calc _ ≤ ‖T f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖f‖ * ‖f‖ := by gcongr; exact T.le_opNorm f
      _ = _ := by ring⟩

theorem lev_nonneg (T : H →L[ℝ] H) : 0 ≤ lev T := Real.sInf_nonneg fun _ h => h.1

theorem lev_le {T : H →L[ℝ] H} {c : ℝ} (h0 : 0 ≤ c) (h : ∀ f, ⟪T f, f⟫ ≤ c * ‖f‖ ^ 2) : lev T ≤ c :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨h0, h⟩

theorem lev_bound (T : H →L[ℝ] H) (f : H) : ⟪T f, f⟫ ≤ lev T * ‖f‖ ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hp : 0 < ‖f‖ ^ 2 := pow_pos (norm_pos_iff.2 hf) 2
  rw [← div_le_iff₀ hp]
  exact le_csInf (lev_ne T) fun c hc => (div_le_iff₀ hp).2 (hc.2 f)

/-- For a nonnegative symmetric form, `A f` is controlled by `⟪A f, f⟫`. -/
theorem psd_norm {A : H →L[ℝ] H} (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (h0 : ∀ x, 0 ≤ ⟪A x, x⟫) (f : H) :
    ‖A f‖ ^ 2 ≤ (‖A‖ + 1) * ⟪A f, f⟫ := by
  obtain ⟨t, ht⟩ : ∃ t, t = (‖A‖ + 1)⁻¹ := ⟨_, rfl⟩
  have hA := norm_nonneg A
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t * (‖A‖ + 1) = 1 := by rw [ht]; exact inv_mul_cancel₀ (by positivity)
  have h := h0 (f - t • A f)
  have e : ⟪A (f - t • A f), f - t • A f⟫ = ⟪A f, f⟫ - 2 * t * ‖A f‖ ^ 2 + t ^ 2 * ⟪A (A f), A f⟫ := by
    rw [map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hs (A f) f, real_inner_self_eq_norm_sq]; ring
  have b : ⟪A (A f), A f⟫ ≤ ‖A‖ * ‖A f‖ ^ 2 := by
    calc _ ≤ ‖A (A f)‖ * ‖A f‖ := real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖A f‖ * ‖A f‖ := by gcongr; exact A.le_opNorm _
      _ = _ := by ring
  rw [e] at h
  have n := sq_nonneg ‖A f‖
  have k : t * ‖A f‖ ^ 2 ≤ ⟪A f, f⟫ := by
    have k1 : t ^ 2 * ⟪A (A f), A f⟫ ≤ t ^ 2 * (‖A‖ * ‖A f‖ ^ 2) := by gcongr
    have k2 : t ^ 2 * (‖A‖ * ‖A f‖ ^ 2) = t * ‖A f‖ ^ 2 - t ^ 2 * ‖A f‖ ^ 2 := by
      linear_combination t * ‖A f‖ ^ 2 * ht1
    nlinarith [mul_nonneg (sq_nonneg t) n]
  calc ‖A f‖ ^ 2 = (‖A‖ + 1) * (t * ‖A f‖ ^ 2) := by linear_combination -‖A f‖ ^ 2 * ht1
    _ ≤ _ := by gcongr

variable {T : H →L[ℝ] H} (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
include hs

theorem gap_norm {μ : ℝ} (hb : ∀ f, ⟪T f, f⟫ ≤ μ * ‖f‖ ^ 2) : ∃ C, 0 < C ∧ ∀ f,
    ‖(T - μ • (1 : H →L[ℝ] H)) f‖ ^ 2 ≤ C * (μ * ‖f‖ ^ 2 - ⟪T f, f⟫) := by
  obtain ⟨A, hA⟩ : ∃ A : H →L[ℝ] H, A = μ • (1 : H →L[ℝ] H) - T := ⟨_, rfl⟩
  have eA : ∀ x, A x = μ • x - T x := fun x => by rw [hA]; rfl
  have q : ∀ f, ⟪A f, f⟫ = μ * ‖f‖ ^ 2 - ⟪T f, f⟫ := fun f => by
    rw [eA, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  refine ⟨‖A‖ + 1, by positivity, fun f => ?_⟩
  have := psd_norm (A := A) (fun x y => by
    rw [eA, eA, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs])
    (fun x => by rw [q]; linarith [hb x]) f
  rw [q] at this
  have e : (T - μ • (1 : H →L[ℝ] H)) f = -A f := by rw [eA]; simp
  rw [e, norm_neg]; exact this

/-- A maximiser is an eigenvector. -/
theorem eig_of_max {μ : ℝ} (hb : ∀ f, ⟪T f, f⟫ ≤ μ * ‖f‖ ^ 2) {f : H} (h : μ * ‖f‖ ^ 2 ≤ ⟪T f, f⟫) :
    T f = μ • f := by
  obtain ⟨C, hC, hc⟩ := gap_norm hs hb
  have := hc f
  have z : ‖(T - μ • (1 : H →L[ℝ] H)) f‖ ^ 2 ≤ 0 := this.trans (by nlinarith)
  have : (T - μ • (1 : H →L[ℝ] H)) f = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm z (sq_nonneg _)))
  exact sub_eq_zero.1 this

/-- **The top is an eigenvalue.** -/
theorem lev_eig (hT : IsCompactOperator T) (hp : 0 < lev T) : ∃ f, f ≠ 0 ∧ T f = lev T • f := by
  by_contra hc
  push Not at hc
  have hn : ¬ Module.End.HasEigenvalue (T : Module.End ℝ H) (lev T) := fun h => by
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact hc v hv.2 (Module.End.mem_eigenspace_iff.1 hv.1)
  obtain ⟨K, hK⟩ := hT.antilipschitz_of_not_hasEigenvalue hp.ne' hn
  obtain ⟨C, hC, hb⟩ := gap_norm hs (lev_bound T)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (K : ℝ) ^ 2 * C + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have key : ∀ f, ⟪T f, f⟫ ≤ (lev T - D⁻¹) * ‖f‖ ^ 2 := by
    intro f
    have a : ‖f‖ ≤ K * ‖(T - lev T • (1 : H →L[ℝ] H)) f‖ := by
      have := hK.le_mul_dist f 0
      simpa only [dist_zero_right, map_zero] using this
    have a2 : ‖f‖ ^ 2 ≤ K ^ 2 * ‖(T - lev T • (1 : H →L[ℝ] H)) f‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) a 2
    have g : 0 ≤ lev T * ‖f‖ ^ 2 - ⟪T f, f⟫ := by linarith [lev_bound T f]
    have b : ‖f‖ ^ 2 ≤ D * (lev T * ‖f‖ ^ 2 - ⟪T f, f⟫) := by
      calc _ ≤ (K : ℝ) ^ 2 * (C * (lev T * ‖f‖ ^ 2 - ⟪T f, f⟫)) := a2.trans (by gcongr; exact hb f)
        _ ≤ _ := by rw [hD]; nlinarith
    have c : D⁻¹ * ‖f‖ ^ 2 ≤ lev T * ‖f‖ ^ 2 - ⟪T f, f⟫ := by rwa [inv_mul_le_iff₀ hD0]
    linarith
  have hi := inv_pos.2 hD0
  have := lev_le (T := T) (c := max 0 (lev T - D⁻¹)) (le_max_left _ _) fun f =>
    (key f).trans (by gcongr; exact le_max_right _ _)
  rcases max_cases (0 : ℝ) (lev T - D⁻¹) with h | h <;> rw [h.1] at this <;> linarith

end P4
