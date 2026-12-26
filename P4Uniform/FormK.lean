import P4Uniform.RelTwo

/-!
# Kernel forms as bilinear maps, and tails by Cauchy-Schwarz
-/

open MeasureTheory Finset

namespace P4
variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]

/-- Measurable square integrable functions. -/
def LV (μ : Measure X) : Submodule ℝ (X → ℝ) where
  carrier := {f | Measurable f ∧ MemLp f 2 μ}
  add_mem' := fun h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨measurable_const, MemLp.zero⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, h.2.const_smul c⟩

theorem fk_exists {ν : Measure S} {μ : Measure X} {a b : S → X} (ha : Measurable a) (hb : Measurable b) (ma : ν.map a ≤ μ) (mb : ν.map b ≤ μ)
    {k : S → ℝ} (mk : Measurable k) {C : ℝ} (hC : ∀ᵐ s ∂ν, |k s| ≤ C) :
    ∃ F : LV μ →ₗ[ℝ] LV μ →ₗ[ℝ] ℝ, (∀ u v, F u v = (∫ s, u.1 (a s) * v.1 (b s) * k s ∂ν + ∫ s, v.1 (a s) * u.1 (b s) * k s ∂ν) / 2) ∧
      (∀ u v, F u v = F v u) ∧ ∀ u, F u u = ∫ s, u.1 (a s) * u.1 (b s) * k s ∂ν := by
  have I : ∀ u v : LV μ, Integrable (fun s => u.1 (a s) * v.1 (b s) * k s) ν := fun u v =>
    (int_pull ha hb ma mb u.2.2 v.2.2).mul_bdd mk.aestronglyMeasurable hC
  obtain ⟨T, hT⟩ : ∃ T : LV μ → LV μ → ℝ, T = fun u v => ∫ s, u.1 (a s) * v.1 (b s) * k s ∂ν := ⟨_, rfl⟩
  have a1 : ∀ u u' v, T (u + u') v = T u v + T u' v := fun u u' v => by
    rw [hT]; dsimp only; rw [← integral_add (I u v) (I u' v)]
    exact integral_congr_ae (.of_forall fun s => by simp only [Submodule.coe_add, Pi.add_apply]; ring)
  have a2 : ∀ u v v', T u (v + v') = T u v + T u v' := fun u v v' => by
    rw [hT]; dsimp only; rw [← integral_add (I u v) (I u v')]
    exact integral_congr_ae (.of_forall fun s => by simp only [Submodule.coe_add, Pi.add_apply]; ring)
  have s1 : ∀ (c : ℝ) u v, T (c • u) v = c * T u v := fun c u v => by
    rw [hT]; dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
  have s2 : ∀ (c : ℝ) u v, T u (c • v) = c * T u v := fun c u v => by
    rw [hT]; dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
  refine ⟨LinearMap.mk₂ ℝ (fun u v => (T u v + T v u) / 2) (fun u u' v => ?_) (fun c u v => ?_) (fun u v v' => ?_) (fun c u v => ?_), fun u v => ?_, fun u v => ?_, fun u => ?_⟩
  · rw [a1, a2]; ring
  · rw [s1, s2, smul_eq_mul]; ring
  · rw [a1, a2]; ring
  · rw [s1, s2, smul_eq_mul]; ring
  · rw [LinearMap.mk₂_apply, hT]
  · rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply]; ring
  · rw [LinearMap.mk₂_apply, hT]; ring

theorem nk_exists (μ : Measure X) : ∃ F : LV μ →ₗ[ℝ] LV μ →ₗ[ℝ] ℝ, ∀ u v, F u v = ∫ x, u.1 x * v.1 x ∂μ := by
  have h := fk_exists (ν := μ) (μ := μ) (a := id) (b := id) measurable_id measurable_id (by rw [Measure.map_id]) (by rw [Measure.map_id]) (k := fun _ => 1) measurable_const (C := 1) (by simp)
  obtain ⟨F, h1, -, -⟩ := h
  refine ⟨F, fun u v => ?_⟩
  rw [h1]
  have : ∫ x, v.1 (id x) * u.1 (id x) * 1 ∂μ = ∫ x, u.1 (id x) * v.1 (id x) * 1 ∂μ := integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  rw [this]; simp

/-- Cauchy-Schwarz for real functions. -/
theorem cs_real {ν : Measure S} {f g : S → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : ∫ s, |f s * g s| ∂ν ≤ √(∫ s, f s ^ 2 ∂ν) * √(∫ s, g s ^ 2 ∂ν) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (p := 2) (q := 2) (f := fun s => |f s|) (g := fun s => |g s|) (by constructor <;> norm_num)
    (.of_forall fun s => abs_nonneg _) (.of_forall fun s => abs_nonneg _) (by have := hf.norm; simpa [Real.norm_eq_abs] using this) (by have := hg.norm; simpa [Real.norm_eq_abs] using this)
  simp only [← abs_mul] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simp

/-- Off-diagonal tails. -/
theorem cross_tail {ν : Measure S} {μ : Measure X} {a b : S → X} (ha : Measurable a) (hb : Measurable b) (ma : ν.map a ≤ μ) (mb : ν.map b ≤ μ)
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : |∫ s, u (a s) * v (b s) ∂ν| ≤ √(∫ s, u (a s) ^ 2 ∂ν) * √(∫ s, v (b s) ^ 2 ∂ν) :=
  abs_integral_le_integral_abs.trans (cs_real ((hu.mono_measure ma).comp_of_map ha.aemeasurable) ((hv.mono_measure mb).comp_of_map hb.aemeasurable))

theorem int_sq_le {ν : Measure S} {μ : Measure X} {a : S → X} (ha : Measurable a) (ma : ν.map a ≤ μ) {u : X → ℝ} (mu : Measurable u) (hu : MemLp u 2 μ) :
    ∫ s, u (a s) ^ 2 ∂ν ≤ ∫ x, u x ^ 2 ∂μ := by
  rw [← integral_map (f := fun x => u x ^ 2) ha.aemeasurable (mu.pow_const 2).aestronglyMeasurable]
  exact integral_mono_measure ma (.of_forall fun x => sq_nonneg _) hu.integrable_sq

/-- Second moments on a small set. -/
theorem four_tail {ν : Measure S} [IsFiniteMeasure ν] {f : S → ℝ} (mf : Measurable f) (f4 : Integrable (fun s => f s ^ 4) ν) {M : ℝ} (hM : ∫ s, f s ^ 4 ∂ν ≤ M) :
    ∫ s, f s ^ 2 ∂ν ≤ √(M * (ν.real Set.univ)) := by
  have h2 : MemLp (fun s => f s ^ 2) 2 ν := by
    rw [memLp_two_iff_integrable_sq (mf.pow_const 2).aestronglyMeasurable]
    refine f4.congr (.of_forall fun s => ?_); dsimp only; ring
  have h := cs_real h2 (memLp_const (1 : ℝ))
  have e0 : ∀ s, |f s ^ 2| = f s ^ 2 := fun s => abs_of_nonneg (sq_nonneg _)
  simp only [e0, one_pow, integral_const, smul_eq_mul, mul_one] at h
  have e : ∀ s, (f s ^ 2) ^ 2 = f s ^ 4 := fun s => by ring
  simp only [e] at h
  refine h.trans ?_
  rw [Real.sqrt_mul' _ measureReal_nonneg]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _)

end P4
