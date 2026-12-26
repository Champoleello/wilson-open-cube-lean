import P4Uniform.Tree

/-!
# Abstract integration over gauge orbits
-/

open Finset MeasureTheory ENNReal

namespace P4
variable {m : ℕ} {G : Type*} [Group G]
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem act_mul' (h k : Vx m → G) (U : Edge m → G) : act h (act k U) = act (fun v => h v * k v) U := by
  funext e; simp [act, mul_assoc]

section occ
variable (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

/-- Haar measure of the gauge transformations that bring `U` into `O`. -/
noncomputable def oc (O : Set (Edge m → G)) (U : Edge m → G) : ℝ≥0∞ :=
  ∫⁻ k, O.indicator (1 : (Edge m → G) → ℝ≥0∞) (act k U) ∂hp ν (Vx m)

variable {O : Set (Edge m → G)} (mO : MeasurableSet O)
include mO

theorem oc_joint {F : (Edge m → G) → ℝ≥0∞} (mF : Measurable F) :
    Measurable fun q : (Edge m → G) × (Vx m → G) => O.indicator F (act q.2 q.1) :=
  (mF.indicator mO).comp ((measurable_act : Measurable fun q : (Vx m → G) × (Edge m → G) => act q.1 q.2).comp measurable_swap)

theorem measurable_oc : Measurable (oc ν O) := (oc_joint mO measurable_one).lintegral_prod_right'

theorem oc_slice (U : Edge m → G) : Measurable fun k : Vx m → G => O.indicator (1 : (Edge m → G) → ℝ≥0∞) (act k U) :=
  (oc_joint mO measurable_one).comp measurable_prodMk_left

theorem oc_inv (h : Vx m → G) (U : Edge m → G) : oc ν O (act h U) = oc ν O U := by
  unfold oc
  rw [← (mp_pi ν (fun _ : Vx m => 1) h).lintegral_comp (oc_slice mO U)]
  refine lintegral_congr fun k => ?_
  rw [act_mul']; simp

theorem oc_ton {F : (Edge m → G) → ℝ≥0∞} (mF : Measurable F) (iF : ∀ h U, F (act h U) = F U) :
    ∫⁻ U, oc ν O U * F U ∂hp ν (Edge m) = ∫⁻ U in O, F U ∂hp ν (Edge m) := by
  have e1 : ∀ U, oc ν O U * F U = ∫⁻ k, O.indicator F (act k U) ∂hp ν (Vx m) := fun U => by
    unfold oc
    rw [← lintegral_mul_const _ (oc_slice mO U)]
    refine lintegral_congr fun k => ?_
    by_cases h : act k U ∈ O
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, iF]; simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  simp only [e1]
  rw [lintegral_lintegral_swap (oc_joint mO mF).aemeasurable]
  have e2 : ∀ k, ∫⁻ U, O.indicator F (act k U) ∂hp ν (Edge m) = ∫⁻ U, O.indicator F U ∂hp ν (Edge m) := fun k =>
    (mp_act ν k).lintegral_comp (mF.indicator mO)
  simp only [e2]
  rw [lintegral_const, measure_univ, mul_one, lintegral_indicator mO]

omit mO in
theorem oc_le (U : Edge m → G) : oc ν O U ≤ 1 := by
  unfold oc
  calc _ ≤ ∫⁻ _ : Vx m → G, 1 ∂hp ν (Vx m) := lintegral_mono fun k => (Set.indicator_le_self O 1 (act k U))
    _ = 1 := by simp

/-- Abstract orbit formula. -/
theorem oc_main {S : Set (Edge m → G)} {v : ℝ≥0∞} (h1 : ∀ U ∈ S, oc ν O U = v) (h2 : ∀ U, U ∉ S → oc ν O U = 0)
    (pos : hp ν (Edge m) O ≠ 0) : MeasurableSet S ∧ v ≠ 0 ∧ v ≠ ⊤ ∧
    ∀ F : (Edge m → G) → ℝ≥0∞, Measurable F → (∀ h U, F (act h U) = F U) →
      v * ∫⁻ U in S, F U ∂hp ν (Edge m) = ∫⁻ U in O, F U ∂hp ν (Edge m) := by
  have v0 : v ≠ 0 := fun h => by
    have t := oc_ton ν mO (F := fun _ => 1) measurable_const fun _ _ => rfl
    rw [setLIntegral_one] at t
    refine pos (t.symm.trans ?_)
    have : ∀ U, oc ν O U = 0 := fun U => by
      by_cases hU : U ∈ S
      · rw [h1 U hU, h]
      · exact h2 U hU
    simp [this]
  have mS : MeasurableSet S := by
    have : S = oc ν O ⁻¹' {0}ᶜ := by
      ext U; constructor
      · intro h; change oc ν O U ≠ 0; rw [h1 U h]; exact v0
      · intro h; by_contra h'; exact h (h2 U h')
    rw [this]; exact measurable_oc ν mO (measurableSet_singleton 0).compl
  have vt : v ≠ ⊤ := by
    have : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have t := oc_ton ν mO (F := fun _ => 1) measurable_const fun _ _ => rfl
      rw [setLIntegral_one] at t
      refine pos (t.symm.trans ?_)
      have : ∀ U, oc ν O U = 0 := fun U => h2 U (by rw [h]; simp)
      simp [this]
    obtain ⟨U, hU⟩ := this
    rw [← h1 U hU]; exact ((oc_le ν U).trans_lt one_lt_top).ne
  refine ⟨mS, v0, vt, fun F mF iF => ?_⟩
  rw [← oc_ton ν mO mF iF, ← lintegral_const_mul _ mF, ← lintegral_indicator mS]
  refine lintegral_congr fun U => ?_
  by_cases hU : U ∈ S
  · rw [Set.indicator_of_mem hU, h1 U hU]
  · rw [Set.indicator_of_notMem hU, h2 U hU, zero_mul]

end occ

end P4
