import P4Uniform.Strips
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tree gauge on the open cube, for any group with an invariant probability measure

The product Haar measure on the links is the image of the product measure on nonroot vertices and
chords under `(h, P) ↦ h • ext P`. Gauge-invariant quadratic forms reduce to the chords.
-/

open MeasureTheory ENNReal Finset

namespace P4

set_option linter.unusedSectionVars false

variable {m : ℕ} {G : Type*} [Group G]

/-- Gauge action: `U_uv ↦ h_u U_uv h_v⁻¹`. -/
def act (h : Vx m → G) (U : Edge m → G) : Edge m → G := fun e => h (src e) * U e * (h (tgt e))⁻¹

/-- Extension of chord holonomies by `1` on the tree. -/
def ext (P : {e : Edge m // ¬ IsTree e} → G) : Edge m → G :=
  fun e => if h : ¬ IsTree e then P ⟨e, h⟩ else 1

/-- Extension by `1` at the root. -/
def rt (h : {v : Vx m // v ≠ 0} → G) : Vx m → G := fun v => if hv : v ≠ 0 then h ⟨v, hv⟩ else 1

theorem act_act (h k : Vx m → G) (U : Edge m → G) : act h (act k U) = act (h * k) U := by
  funext e; simp [act, mul_assoc]

/-- Ordered product of the first `n` terms. -/
def pr (f : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => pr f n * f n

/-- Holonomy of the tree path from the root. -/
def kk (U : Edge m → G) : Vx m → G := fun v =>
  pr (fun n => if h : n < m then U (ez 0 0 ⟨n, h⟩) else 1) v.2.2
    * pr (fun n => if h : n < m then U (ey 0 ⟨n, h⟩ v.2.2) else 1) v.2.1
    * pr (fun n => if h : n < m then U (ex ⟨n, h⟩ v.2.1 v.2.2) else 1) v.1

theorem kk_zero (U : Edge m → G) : kk U 0 = 1 := by simp [kk, pr]

theorem kk_tree (U : Edge m → G) {e : Edge m} (he : IsTree e) : act (kk U) U e = 1 := by
  rcases e with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩
  · simp [act, kk, src, tgt, pr, mul_assoc]
  · obtain rfl : i = 0 := he
    simp [act, kk, src, tgt, pr, mul_assoc]
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := he
    simp [act, kk, src, tgt, pr]

theorem kk_congr {U U' : Edge m → G} (h : ∀ e, IsTree e → U e = U' e) : kk U = kk U' := by
  funext v
  have h1 : ∀ n (hn : n < m), U (ez 0 0 ⟨n, hn⟩) = U' (ez 0 0 ⟨n, hn⟩) := fun n hn => h _ ⟨rfl, rfl⟩
  have h2 : ∀ n (hn : n < m), U (ey 0 ⟨n, hn⟩ v.2.2) = U' (ey 0 ⟨n, hn⟩ v.2.2) := fun n hn => h _ rfl
  have h3 : ∀ n (hn : n < m), U (ex ⟨n, hn⟩ v.2.1 v.2.2) = U' (ex ⟨n, hn⟩ v.2.1 v.2.2) :=
    fun n hn => h _ trivial
  simp only [kk, h1, h2, h3]

/-- Chord holonomies. -/
def hol (U : Edge m → G) : {e : Edge m // ¬ IsTree e} → G := fun e => act (kk U) U e

theorem act_kk (U : Edge m → G) : act (kk U) U = ext (hol U) := by
  funext e
  by_cases h : IsTree e
  · simp [ext, h, kk_tree U h]
  · simp [ext, h, hol]

theorem rt_mul (h : {v : Vx m // v ≠ 0} → G) (k : Vx m → G) (hk : k 0 = 1) :
    rt h * k = rt (fun v => h v * k v) := by
  funext v
  by_cases hv : v = 0
  · subst hv; simp [rt, hk]
  · simp [rt, hv]

section measure

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_act : Measurable fun q : (Vx m → G) × (Edge m → G) => act q.1 q.2 := by
  unfold act; fun_prop

theorem measurable_ext : Measurable (ext : ({e : Edge m // ¬ IsTree e} → G) → Edge m → G) := by
  refine measurable_pi_lambda _ fun e => ?_
  unfold ext
  by_cases h : IsTree e
  · simp [h]
  · simp only [h, not_false_eq_true, dite_true]; fun_prop

theorem measurable_rt : Measurable (rt : ({v : Vx m // v ≠ 0} → G) → Vx m → G) := by
  refine measurable_pi_lambda _ fun v => ?_
  unfold rt
  by_cases h : v = 0
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, dite_true]; fun_prop

theorem measurable_pr {X : Type*} [MeasurableSpace X] {f : X → ℕ → G}
    (hf : ∀ n, Measurable fun x => f x n) (n : ℕ) : Measurable fun x => pr (f x) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.mul (hf n)

theorem measurable_kk : Measurable (kk : (Edge m → G) → Vx m → G) := by
  refine measurable_pi_lambda _ fun v => ?_
  refine ((measurable_pr (fun n => ?_) _).mul (measurable_pr (fun n => ?_) _)).mul
    (measurable_pr (fun n => ?_) _) <;> by_cases h : n < m <;> simp only [h, dite_true, dite_false] <;>
    fun_prop

theorem measurable_hol : Measurable (hol : (Edge m → G) → _) := by
  have h : Measurable fun U : Edge m → G => act (kk U) U :=
    measurable_act.comp (measurable_kk.prodMk measurable_id)
  exact measurable_pi_lambda _ fun e => (measurable_pi_apply e.1).comp h

variable (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

/-- Product Haar measure on a finite family of links or vertices. -/
noncomputable abbrev hp (ι : Type*) [Fintype ι] : Measure (ι → G) := Measure.pi fun _ => ν

theorem mp_two (a b : G) : MeasurePreserving (fun x => a * x * b) ν ν :=
  (measurePreserving_mul_right ν b).comp (measurePreserving_mul_left ν a)

theorem mp_pi {ι : Type*} [Fintype ι] (a b : ι → G) :
    MeasurePreserving (fun (x : ι → G) i => a i * x i * b i) (hp ν ι) (hp ν ι) :=
  measurePreserving_pi _ _ fun i => mp_two ν (a i) (b i)

theorem mp_act (h : Vx m → G) : MeasurePreserving (act h) (hp ν (Edge m)) (hp ν (Edge m)) :=
  mp_pi ν _ _

/-- The chord holonomies are independent Haar variables. -/
theorem lintegral_hol {F : ({e : Edge m // ¬ IsTree e} → G) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ U, F (hol U) ∂hp ν (Edge m) = ∫⁻ P, F P ∂hp ν _ := by
  have hs := (measurePreserving_piEquivPiSubtypeProd (fun _ : Edge m => ν) IsTree).symm _
  rw [← hs.lintegral_comp (f := fun U => F (hol U)) (hF.comp measurable_hol),
    lintegral_prod (fun q => F (hol ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge m => G) IsTree).symm q)))
      ((hF.comp measurable_hol).comp hs.measurable).aemeasurable]
  have key : ∀ a : {e : Edge m // IsTree e} → G,
      ∫⁻ b, F (hol ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge m => G) IsTree).symm (a, b)))
        ∂hp ν _ = ∫⁻ P, F P ∂hp ν _ := by
    intro a
    obtain ⟨k, hk⟩ : ∃ k : Vx m → G, ∀ b, kk
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge m => G) IsTree).symm (a, b)) = k := by
      refine ⟨kk ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge m => G) IsTree).symm
        (a, fun _ => 1)), fun b => kk_congr fun e he => ?_⟩
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
    refine Eq.trans (lintegral_congr fun b => ?_) ((mp_pi ν (fun e : {e : Edge m // ¬ IsTree e} =>
      k (src e.1)) fun e => (k (tgt e.1))⁻¹).lintegral_comp hF)
    congr 1
    funext e
    simp only [hol, act, hk]
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, e.2]
  refine (lintegral_congr key).trans ?_
  simp

/-- **Tree gauge.** Product Haar measure on the links, in vertex and chord variables. -/
theorem lintegral_tree {H : (Edge m → G) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ U, H U ∂hp ν (Edge m)
      = ∫⁻ P, ∫⁻ h, H (act (rt h) (ext P)) ∂hp ν {v : Vx m // v ≠ 0} ∂hp ν _ := by
  have m1 : Measurable fun q : ({v : Vx m // v ≠ 0} → G) × (Edge m → G) => H (act (rt q.1) q.2) :=
    hH.comp (measurable_act.comp ((measurable_rt.comp measurable_fst).prodMk measurable_snd))
  have m2 : Measurable fun q : ({e : Edge m // ¬ IsTree e} → G) × ({v : Vx m // v ≠ 0} → G) =>
      H (act (rt q.2) (ext q.1)) :=
    m1.comp (measurable_snd.prodMk (measurable_ext.comp measurable_fst))
  calc ∫⁻ U, H U ∂hp ν (Edge m)
      = ∫⁻ _h, ∫⁻ U, H U ∂hp ν (Edge m) ∂hp ν {v : Vx m // v ≠ 0} := by simp
    _ = ∫⁻ h, ∫⁻ U, H (act (rt h) U) ∂hp ν (Edge m) ∂hp ν {v : Vx m // v ≠ 0} :=
        lintegral_congr fun h => ((mp_act ν (rt h)).lintegral_comp hH).symm
    _ = ∫⁻ U, ∫⁻ h, H (act (rt h) U) ∂hp ν {v : Vx m // v ≠ 0} ∂hp ν (Edge m) :=
        lintegral_lintegral_swap m1.aemeasurable
    _ = ∫⁻ U, ∫⁻ h, H (act (rt h) (ext (hol U))) ∂hp ν {v : Vx m // v ≠ 0} ∂hp ν (Edge m) := by
        refine lintegral_congr fun U => ?_
        have m3 : Measurable fun h : {v : Vx m // v ≠ 0} → G => H (act (rt h) U) :=
          m1.comp (measurable_id.prodMk measurable_const)
        rw [← (mp_pi ν (fun _ : {v : Vx m // v ≠ 0} => (1 : G)) fun v => kk U v.1).lintegral_comp m3]
        refine lintegral_congr fun h => ?_
        rw [← act_kk, act_act, rt_mul _ _ (kk_zero U)]
        simp
    _ = _ := lintegral_hol ν (F := fun P => ∫⁻ h, H (act (rt h) (ext P)) ∂hp ν {v : Vx m // v ≠ 0})
        m2.lintegral_prod_right'

/-- Gauge-invariant functions integrate over the chords alone. -/
theorem lintegral_tree_inv {H : (Edge m → G) → ℝ≥0∞} (hH : Measurable H)
    (hi : ∀ h U, H (act h U) = H U) :
    ∫⁻ U, H U ∂hp ν (Edge m) = ∫⁻ P, H (ext P) ∂hp ν _ := by
  rw [lintegral_tree ν hH]; simp [hi]

/-- Kernel of `M D M`: the multiplication `w` on both sides of the convolution by `∏ k`. -/
noncomputable def ker (k : G → ℝ≥0∞) (w : (Edge m → G) → ℝ≥0∞) (U U' : Edge m → G) : ℝ≥0∞ :=
  w U * (∏ e, k (U' e * (U e)⁻¹)) * w U'

/-- **Reduction of the transfer to the rooted kernel** on gauge-invariant functions. -/
theorem transfer_tree {k : G → ℝ≥0∞} (hk : Measurable k) (hc : ∀ a x, k (a * x * a⁻¹) = k x)
    {w : (Edge m → G) → ℝ≥0∞} (hw : Measurable w) (hwi : ∀ h U, w (act h U) = w U)
    {φ ψ : (Edge m → G) → ℝ≥0∞} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφi : ∀ h U, φ (act h U) = φ U) (hψi : ∀ h U, ψ (act h U) = ψ U) :
    ∫⁻ U, ∫⁻ U', φ U * ker k w U U' * ψ U' ∂hp ν (Edge m) ∂hp ν (Edge m)
      = ∫⁻ P, ∫⁻ P', ∫⁻ h, φ (ext P) * (w (ext P)
          * (∏ e, k (rt h (src e) * ext P' e * (rt h (tgt e))⁻¹ * (ext P e)⁻¹)) * w (ext P'))
          * ψ (ext P') ∂hp ν {v : Vx m // v ≠ 0} ∂hp ν _ ∂hp ν _ := by
  have mk : Measurable fun q : (Edge m → G) × (Edge m → G) => φ q.1 * ker k w q.1 q.2 * ψ q.2 := by
    unfold ker
    refine ((hφ.comp measurable_fst).mul (((hw.comp measurable_fst).mul ?_).mul
      (hw.comp measurable_snd))).mul (hψ.comp measurable_snd)
    refine Finset.measurable_prod _ fun e _ => hk.comp ?_
    fun_prop
  have hki : ∀ h U U', ker k w (act h U) (act h U') = ker k w U U' := by
    intro h U U'
    unfold ker
    rw [hwi, hwi]
    congr 2
    refine prod_congr rfl fun e _ => ?_
    rw [← hc (h (src e)) (U' e * (U e)⁻¹)]
    congr 1
    simp [act, mul_assoc]
  rw [lintegral_tree_inv ν (H := fun U => ∫⁻ U', φ U * ker k w U U' * ψ U' ∂hp ν (Edge m))
    mk.lintegral_prod_right']
  · refine lintegral_congr fun P => ?_
    rw [lintegral_tree ν (H := fun U' => φ (ext P) * ker k w (ext P) U' * ψ U')
      (mk.comp measurable_prodMk_left)]
    refine lintegral_congr fun P' => lintegral_congr fun h => ?_
    rw [hψi, ker, hwi]
    rfl
  · intro h U
    rw [← (mp_act ν h).lintegral_comp (f := fun U' => φ (act h U) * ker k w (act h U) U' * ψ U')
      (mk.comp measurable_prodMk_left)]
    refine lintegral_congr fun U' => ?_
    rw [hφi, hψi, hki]

end measure

end P4
