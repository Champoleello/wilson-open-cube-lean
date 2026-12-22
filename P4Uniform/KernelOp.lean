import P4Uniform.TopEig
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral operators with continuous kernel on a compact probability space

The operator on `L²` is compact and symmetric; when the kernel is positive its top eigenvalue is simple
with a positive continuous eigenfunction.
-/

open MeasureTheory BoundedContinuousFunction

namespace P4

set_option linter.unusedSectionVars false

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- A continuous symmetric positive kernel. -/
structure CK (X : Type*) [TopologicalSpace X] where
  k : X → X → ℝ
  cont : Continuous fun p : X × X => k p.1 p.2
  symm : ∀ x y, k x y = k y x
  pos : ∀ x y, 0 < k x y

variable (μ : Measure X) [IsProbabilityMeasure μ] (K : CK X)

theorem inner_L2 {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]; simp [mul_comm]

theorem memLp_cont {f : X → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (.of_forall fun x => hC x trivial)

namespace CK

theorem cont_right (x : X) : Continuous (K.k x) := K.cont.comp (Continuous.prodMk_right x)

/-- The row `K(x, ·)` as an element of `L²`. -/
noncomputable def row (x : X) : Lp ℝ 2 μ := (memLp_cont μ (K.cont_right x)).toLp _

theorem continuous_row : Continuous (K.row μ) := by
  have c : Continuous fun x : X => (⟨K.k x, K.cont_right x⟩ : C(X, ℝ)) :=
    (ContinuousMap.curry ⟨fun p : X × X => K.k p.1 p.2, K.cont⟩).continuous
  exact (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).continuous.comp c

theorem row_inner (x : X) (f : Lp ℝ 2 μ) : ⟪K.row μ x, f⟫ = ∫ y, K.k x y * f y ∂μ := by
  have := inner_L2 μ (memLp_cont μ (K.cont_right x)) (Lp.memLp f)
  rwa [Lp.toLp_coeFn] at this

theorem row_bound : ∃ C, 0 ≤ C ∧ ∀ x, ‖K.row μ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (K.continuous_row μ).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x trivial).trans (le_max_left _ _)⟩

/-- The operator into bounded continuous functions. -/
theorem exists_Tc : ∃ S : Lp ℝ 2 μ →L[ℝ] (X →ᵇ ℝ), ∀ f x, S f x = ⟪K.row μ x, f⟫ := by
  obtain ⟨C, hC0, hC⟩ := K.row_bound μ
  have ct : ∀ f : Lp ℝ 2 μ, Continuous fun x => ⟪K.row μ x, f⟫ := fun f =>
    (K.continuous_row μ).inner continuous_const
  let L : Lp ℝ 2 μ →ₗ[ℝ] (X →ᵇ ℝ) :=
    { toFun := fun f => mkOfCompact ⟨fun x => ⟪K.row μ x, f⟫, ct f⟩
      map_add' := fun f g => by ext x; simp [inner_add_right]
      map_smul' := fun c f => by ext x; simp [real_inner_smul_right] }
  refine ⟨L.mkContinuous C fun f => ?_, fun f x => rfl⟩
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

theorem compact_Tc {S : Lp ℝ 2 μ →L[ℝ] (X →ᵇ ℝ)} (hS : ∀ f x, S f x = ⟪K.row μ x, f⟫) :
    IsCompactOperator S := by
  obtain ⟨C, hC0, hC⟩ := K.row_bound μ
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall S.toLinearMap one_pos).2 ?_
  refine arzela_ascoli (Metric.closedBall (0 : ℝ) C) (isCompact_closedBall _ _) _ ?_ ?_
  · rintro _ x ⟨f, hf, rfl⟩
    rw [mem_closedBall_zero_iff] at hf ⊢
    change ‖S f x‖ ≤ C
    rw [hS]
    calc _ ≤ ‖K.row μ x‖ * ‖f‖ := norm_inner_le_norm _ _
      _ ≤ C * 1 := by gcongr; exact hC x
      _ = C := mul_one _
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have := Metric.tendsto_nhds.1 ((K.continuous_row μ).continuousAt (x := x₀)) ε hε
    filter_upwards [this] with x hx
    rintro ⟨_, f, hf, rfl⟩
    rw [mem_closedBall_zero_iff] at hf
    change dist (S f x₀) (S f x) < ε
    rw [hS, hS, Real.dist_eq, ← inner_sub_left]
    calc _ ≤ ‖K.row μ x₀ - K.row μ x‖ * ‖f‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖K.row μ x₀ - K.row μ x‖ * 1 := by gcongr
      _ < ε := by rw [mul_one, ← dist_eq_norm, dist_comm]; exact hx

theorem integrable_form {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p : X × X => f p.1 * K.k p.1 p.2 * g p.2) (μ.prod μ) := by
  have i := (hf.integrable one_le_two).mul_prod (hg.integrable one_le_two)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn K.cont.continuousOn
  refine (i.bdd_mul K.cont.aestronglyMeasurable (.of_forall fun p => hC p trivial)).congr
    (.of_forall fun p => ?_)
  dsimp only; ring

/-- **The operator on `L²`**: compact, symmetric, with continuous values. -/
theorem exists_T : ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, IsCompactOperator T ∧ (∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫)
    ∧ ∀ f : Lp ℝ 2 μ, T f =ᵐ[μ] fun x => ∫ y, K.k x y * f y ∂μ := by
  obtain ⟨S, hS⟩ := K.exists_Tc μ
  have ae : ∀ f : Lp ℝ 2 μ, (BoundedContinuousFunction.toLp 2 μ ℝ (S f) : Lp ℝ 2 μ)
      =ᵐ[μ] fun x => ∫ y, K.k x y * f y ∂μ := fun f => by
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (S f)] with x hx
    rw [hx, hS, row_inner]
  refine ⟨(BoundedContinuousFunction.toLp 2 μ ℝ).comp S, (K.compact_Tc μ hS).continuous_comp
    (BoundedContinuousFunction.toLp 2 μ ℝ).continuous, ?_, ae⟩
  have fm : ∀ f g : Lp ℝ 2 μ, ⟪(BoundedContinuousFunction.toLp 2 μ ℝ).comp S f, g⟫
      = ∫ p, g p.1 * K.k p.1 p.2 * f p.2 ∂μ.prod μ := by
    intro f g
    rw [integral_prod _ (K.integrable_form μ (Lp.memLp g) (Lp.memLp f)), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae f] with x hx
    have hx' : (BoundedContinuousFunction.toLp 2 μ ℝ).comp S f x = _ := hx
    rw [hx']
    simp only [mul_assoc]
    rw [integral_const_mul]; simp
  intro f g
  refine (fm f g).trans (Eq.trans ?_ ((fm g f).symm.trans (real_inner_comm _ _)))
  rw [← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]; rw [K.symm]; ring

end CK

end P4
