import P4Uniform.Lift

/-!
# The bounded gauge-invariant function

`probe g a` is the Gaussian of one spatial mode of the scaled chord logarithms. Multiplication by it is
multiplication by `Fm` in normal coordinates.
-/

open MeasureTheory ENNReal Finset Matrix Quaternion

namespace P4

set_option linter.unusedSectionVars false

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {m : ℕ}

/-- `exp(-½ ∑_c (∑_e a_e z_{e,c})²)` in the chord coordinates. -/
noncomputable def probeZ (a : Chord m → ℝ) (z : XX m) : ℝ :=
  Real.exp (-(∑ c, (∑ e, a e * z (e, c)) ^ 2) / 2)

/-- The same function of the scaled logarithms `g⁻¹ log` of the chord holonomies. -/
noncomputable def probe (g : ℝ) (a : Chord m → ℝ) (U : Edge m → SU2) : ℝ :=
  Real.exp (-(∑ c, (∑ e, a e * (g⁻¹ • Lg (hol U e)) c) ^ 2) / 2)

theorem gauss_mem (s : Fin 3 → ℝ) : 0 < Real.exp (-(∑ c, s c ^ 2) / 2) ∧ Real.exp (-(∑ c, s c ^ 2) / 2) ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 ?_⟩
  have : 0 ≤ ∑ c, s c ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem probe_mem (g : ℝ) (a : Chord m → ℝ) (U : Edge m → SU2) : 0 < probe g a U ∧ probe g a U ≤ 1 :=
  gauss_mem _

theorem measurable_probe (g : ℝ) (a : Chord m → ℝ) : Measurable (probe g a) := by
  have h : ∀ (e : Chord m) (c : Fin 3), Measurable fun U : Edge m → SU2 => (g⁻¹ • Lg (hol U e)) c := fun e c =>
    (measurable_pi_apply c).comp
      ((measurable_Lg.comp ((measurable_pi_apply e).comp measurable_hol)).const_smul g⁻¹)
  have k : ∀ c : Fin 3, Measurable fun U : Edge m → SU2 => (∑ e, a e * (g⁻¹ • Lg (hol U e)) c) ^ 2 := fun c =>
    (Finset.measurable_sum _ fun e _ => (h e c).const_mul (a e)).pow_const 2
  exact Real.measurable_exp.comp ((Finset.measurable_sum _ fun c _ => k c).neg.div_const 2)

theorem measurable_probeZ (a : Chord m → ℝ) : Measurable (probeZ a) := by unfold probeZ; fun_prop

theorem probe_inv (g : ℝ) (a : Chord m → ℝ) : Gi (probe g a) := by
  intro h U
  unfold probe
  have e : ∀ c, ∑ e, a e * (g⁻¹ • Lg (hol (act h U) e)) c
      = Ad (h 0) (fun c => ∑ e, a e * (g⁻¹ • Lg (hol U e)) c) c := by
    intro c
    have : ∀ e, (g⁻¹ • Lg (hol (act h U) e)) c = ∑ k, rot (h 0) c k * (g⁻¹ • Lg (hol U e)) k := fun e => by
      rw [hol_act, Lg_conj, ← Ad_smul]; rfl
    simp only [this]
    change _ = ∑ k, rot (h 0) c k * ∑ e, a e * (g⁻¹ • Lg (hol U e)) k
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun e _ => by ring
  simp only [e, Ad_inner]

theorem probeZ_inv (a : Chord m → ℝ) : Inv (probeZ a) := by
  intro h z
  unfold probeZ
  have e : ∀ c, ∑ e, a e * adv h z (e, c) = Ad h (fun c => ∑ e, a e * z (e, c)) c := by
    intro c
    change ∑ e, a e * (∑ k, rot h c k * z (e, k)) = ∑ k, rot h c k * ∑ e, a e * z (e, k)
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun e _ => by ring
  simp only [e, Ad_inner]

/-- On the chart the two functions agree. -/
theorem probe_chart {g : ℝ} (hg : 0 < g) (a : Chord m → ℝ) {z : XX m} (hz : z ∈ chX m g) :
    probe g a (ext (EE g z)) = probeZ a z := by
  have : ∀ (e : Chord m) c, (g⁻¹ • Lg (hol (ext (EE g z)) e)) c = z (e, c) := fun e c => by
    rw [hol_ext]
    change (g⁻¹ • Lg (Exp (g • fun c => z (e, c)))) c = _
    rw [Lg_Exp (hz e), smul_smul, inv_mul_cancel₀ hg.ne', one_smul]
  unfold probe probeZ; simp only [this]

theorem Rel.probe {g : ℝ} (hg : 0 < g) {n : NC m} {φ : (Edge m → SU2) → ℝ} {F : XX m → ℝ} (h : Rel g n φ F)
    (a : Chord m → ℝ) : Rel g n (fun U => P4.probe g a U * φ U) (fun z => probeZ a z * F z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(measurable_probe g a).mul h1, fun h U => by simp only [probe_inv g a h U, h2 h U],
    (measurable_probeZ a).mul h3, fun h z => by simp only [probeZ_inv a h z, h4 h z], ?_⟩
  funext z
  by_cases hz : z ∈ chX m g
  · have := congrFun h5 z
    rw [Set.indicator_of_mem hz] at this ⊢
    rw [← this]; unfold hatR; dsimp only; rw [probe_chart hg a hz]; ring
  · rw [Set.indicator_of_notMem hz, hatR_zero g _ hz]

/-- Coefficients of a normal mode. -/
noncomputable def NC.co (n : NC m) (i0 : Chord m) (e : Chord m) : ℝ := qq (rr (n.μ i0)) * n.A⁻¹ i0 e

theorem NC.probeZ_M (n : NC m) (i0 : Chord m) (x : XX m) :
    probeZ (n.co i0) (n.M *ᵥ x) = Fm n.μ i0 x := by
  have e : ∀ c, ∑ e, n.co i0 e * (n.M *ᵥ x) (e, c) = qq (rr (n.μ i0)) * x (i0, c) := by
    intro c
    have h1 : ∀ e, (n.M *ᵥ x) (e, c) = (n.A *ᵥ fun i => x (i, c)) e := fun e => c3_mulVec _ _ _ _
    simp only [h1, NC.co, mul_assoc, ← mul_sum]
    congr 1
    change (n.A⁻¹ *ᵥ (n.A *ᵥ fun i => x (i, c))) i0 = _
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 n.det_ne), one_mulVec]
  unfold probeZ Fm; simp only [e]

end P4
