import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod

/-!
# Norm of an integral operator with a nonnegative joint kernel

`w (z, z', t)` is a nonnegative joint kernel; the operator has kernel `∫ w(z,z',t) dt`.
`opN` is the supremum of the bilinear form over nonnegative test functions of `L²` norm at most one.
-/

open MeasureTheory ENNReal

namespace P4

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

/-- The value of the bilinear form of the joint kernel `w`. -/
noncomputable def form (μ : Measure X) (ν : Measure T) (w : X × X × T → ℝ≥0∞)
    (f φ : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p, f p.1 * w p * φ p.2.1 ∂(μ.prod (μ.prod ν))

/-- Nonnegative measurable test function with `L²` norm at most one. -/
def Test (μ : Measure X) (f : X → ℝ≥0∞) : Prop := Measurable f ∧ ∫⁻ x, f x ^ 2 ∂μ ≤ 1

/-- Operator norm of the integral operator with nonnegative joint kernel `w`. -/
noncomputable def opN (μ : Measure X) (ν : Measure T) (w : X × X × T → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : X → ℝ≥0∞) (φ : X → ℝ≥0∞) (_ : Test μ f) (_ : Test μ φ), form μ ν w f φ

variable {μ : Measure X} {ν : Measure T}

theorem form_le_opN (w : X × X × T → ℝ≥0∞) {f φ : X → ℝ≥0∞} (hf : Test μ f) (hφ : Test μ φ) :
    form μ ν w f φ ≤ opN μ ν w :=
  le_iSup_of_le f (le_iSup_of_le φ (le_iSup_of_le hf (le_iSup_of_le hφ le_rfl)))

theorem opN_le {w : X × X × T → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ f φ, Test μ f → Test μ φ → form μ ν w f φ ≤ b) : opN μ ν w ≤ b :=
  iSup_le fun f => iSup_le fun φ => iSup_le fun hf => iSup_le fun hφ => h f φ hf hφ

theorem opN_mono {w w' : X × X × T → ℝ≥0∞} (h : ∀ p, w p ≤ w' p) : opN μ ν w ≤ opN μ ν w' :=
  opN_le fun f φ hf hφ => le_trans
    (lintegral_mono fun p => by have := h p; dsimp only; gcongr) (form_le_opN w' hf hφ)

theorem opN_const_mul (c : ℝ≥0∞) (hc : c ≠ ∞) (w : X × X × T → ℝ≥0∞) :
    opN μ ν (fun p => c * w p) ≤ c * opN μ ν w :=
  opN_le fun f φ hf hφ => by
    have : form μ ν (fun p => c * w p) f φ = c * form μ ν w f φ := by
      unfold form
      rw [← lintegral_const_mul' c _ hc]
      congr 1; ext p; ring
    rw [this]
    gcongr
    exact form_le_opN w hf hφ

theorem opN_add {w w' : X × X × T → ℝ≥0∞} (hw : Measurable w) :
    opN μ ν (fun p => w p + w' p) ≤ opN μ ν w + opN μ ν w' :=
  opN_le fun f φ hf hφ => by
    have hf1 := hf.1
    have hφ1 := hφ.1
    have : form μ ν (fun p => w p + w' p) f φ = form μ ν w f φ + form μ ν w' f φ := by
      unfold form
      rw [← lintegral_add_left (by fun_prop)]
      congr 1; ext p; ring
    rw [this]
    exact add_le_add (form_le_opN w hf hφ) (form_le_opN w' hf hφ)

theorem opN_zero : opN μ ν (fun _ => 0) = 0 :=
  le_antisymm (opN_le fun f φ _ _ => by simp [form]) zero_le

theorem measurableAdd_of (Y : Type*) [MeasurableSpace Y] [Add Y] [MeasurableAdd₂ Y] :
    MeasurableAdd Y where
  measurable_const_add _ := measurable_const.add measurable_id
  measurable_add_const _ := measurable_id.add measurable_const

theorem measurableAdd_prod (Y Z : Type*) [MeasurableSpace Y] [Add Y] [MeasurableAdd Y]
    [MeasurableSpace Z] [Add Z] [MeasurableAdd Z] : MeasurableAdd (Y × Z) where
  measurable_const_add c := ((measurable_const_add c.1).comp measurable_fst).prodMk
    ((measurable_const_add c.2).comp measurable_snd)
  measurable_add_const c := ((measurable_add_const c.1).comp measurable_fst).prodMk
    ((measurable_add_const c.2).comp measurable_snd)

/-- Translating both endpoints and the fibre variable does not change the norm. -/
theorem opN_translate [AddGroup X] [AddGroup T] [MeasurableAdd₂ X] [MeasurableAdd₂ T]
    [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
    (w : X × X × T → ℝ≥0∞) (a : X × X × T) :
    opN μ ν (fun p => w (p + a)) ≤ opN μ ν w :=
  opN_le fun f φ hf hφ => by
    have key : ∀ (g : X → ℝ≥0∞) (b : X), Test μ g → Test μ (fun x => g (x + -b)) := by
      intro g b hg
      refine ⟨hg.1.comp (measurable_add_const _), ?_⟩
      rw [lintegral_add_right_eq_self (fun x => g x ^ 2)]
      exact hg.2
    haveI := measurableAdd_of X
    haveI := measurableAdd_of T
    haveI := measurableAdd_prod X T
    haveI := measurableAdd_prod X (X × T)
    refine le_trans (le_of_eq ?_) (form_le_opN w (key f a.1 hf) (key φ a.2.1 hφ))
    unfold form
    rw [← lintegral_add_right_eq_self
      (fun p : X × X × T => f (p.1 + -a.1) * w p * φ (p.2.1 + -a.2.1)) a]
    simp [add_assoc]

/-! ### Weighted bounds relative to a fixed kernel -/

/-- `Bd G h b`: the weight `h ≥ 0` inserted in the kernel `G` has norm at most `b‖G‖`. -/
structure Bd (μ : Measure X) (ν : Measure T) (G : X × X × T → ℝ≥0∞) (h : X × X × T → ℝ)
    (b : ℝ) : Prop where
  nn : ∀ p, 0 ≤ h p
  meas : Measurable h
  bnn : 0 ≤ b
  le : opN μ ν (fun p => ENNReal.ofReal (h p) * G p) ≤ ENNReal.ofReal b * opN μ ν G

variable {G : X × X × T → ℝ≥0∞} {h h' : X × X × T → ℝ} {b b' : ℝ}

theorem Bd.weaken (H : Bd μ ν G h b) (hb : b ≤ b') : Bd μ ν G h b' :=
  ⟨H.nn, H.meas, H.bnn.trans hb, H.le.trans (by gcongr)⟩

theorem Bd.anti (H : Bd μ ν G h b) (h0 : ∀ p, 0 ≤ h' p) (hm : Measurable h')
    (hh : ∀ p, h' p ≤ h p) : Bd μ ν G h' b :=
  ⟨h0, hm, H.bnn, (opN_mono fun p => by have := hh p; gcongr).trans H.le⟩

theorem Bd.one : Bd μ ν G (fun _ => 1) 1 :=
  ⟨fun _ => zero_le_one, measurable_const, zero_le_one, by simp⟩

theorem Bd.zero : Bd μ ν G (fun _ => 0) 0 :=
  ⟨fun _ => le_rfl, measurable_const, le_rfl, by simp [opN_zero]⟩

theorem Bd.add (hG : Measurable G) (H : Bd μ ν G h b) (H' : Bd μ ν G h' b') :
    Bd μ ν G (fun p => h p + h' p) (b + b') := by
  refine ⟨fun p => add_nonneg (H.nn p) (H'.nn p), H.meas.add H'.meas, add_nonneg H.bnn H'.bnn, ?_⟩
  have hm := H.meas
  have e : (fun p => ENNReal.ofReal (h p + h' p) * G p)
      = fun p => ENNReal.ofReal (h p) * G p + ENNReal.ofReal (h' p) * G p := by
    ext p; rw [ENNReal.ofReal_add (H.nn p) (H'.nn p), add_mul]
  rw [e, ENNReal.ofReal_add H.bnn H'.bnn, add_mul]
  exact (opN_add (by fun_prop)).trans (add_le_add H.le H'.le)

theorem Bd.smul {c : ℝ} (hc : 0 ≤ c) (H : Bd μ ν G h b) : Bd μ ν G (fun p => c * h p) (c * b) := by
  refine ⟨fun p => mul_nonneg hc (H.nn p), H.meas.const_mul c, mul_nonneg hc H.bnn, ?_⟩
  have e : (fun p => ENNReal.ofReal (c * h p) * G p)
      = fun p => ENNReal.ofReal c * (ENNReal.ofReal (h p) * G p) := by
    ext p; rw [ENNReal.ofReal_mul hc, mul_assoc]
  rw [e, ENNReal.ofReal_mul hc, mul_assoc]
  refine (opN_const_mul _ ENNReal.ofReal_ne_top _).trans ?_
  have := H.le
  gcongr

theorem Bd.sum (hG : Measurable G) {ι : Type*} (s : Finset ι) {h : ι → X × X × T → ℝ} {b : ι → ℝ}
    (H : ∀ i ∈ s, Bd μ ν G (h i) (b i)) :
    Bd μ ν G (fun p => ∑ i ∈ s, h i p) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (H a (Finset.mem_insert_self _ _)).add hG
      (ih fun i hi => H i (Finset.mem_insert_of_mem hi))

end P4
