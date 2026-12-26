import P4Uniform.KnForm
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Invariant functions with given values on the transverse section
-/

open MeasureTheory Finset Metric Quaternion

namespace P4
variable {m : ℕ} {g A : ℝ} (n : NC m)

theorem Md_surj (ζ : WF m) : ∃ x y, Md n x y = ζ := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ((Chord m × Fin 3) ⊕ (Tl m × Fin 3) → ℝ) →ₗ[ℝ] WF m,
      ∀ s, L s = Md n (fun j => s (.inl j)) fun t => s (.inr t) :=
    ⟨{ toFun := fun s => Md n (fun j => s (.inl j)) fun t => s (.inr t)
       map_add' := fun a b => by
        ext p; simp only [Md, Pi.add_apply, PiLp.add_apply, add_mul, sum_add_distrib]; ring
       map_smul' := fun a b => by
        ext p; simp only [Md, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, RingHom.id_apply]; ring }, fun _ => rfl⟩
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have h := norm_Md n (fun j => s (.inl j)) fun t => s (.inr t)
    rw [← hL, hs, norm_zero] at h
    have a : 0 ≤ ∑ j : Chord m × Fin 3, s (.inl j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have b : 0 ≤ ∑ j : Tl m × Fin 3, s (.inr j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    funext i
    rcases i with i | i
    · have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 (by linarith : ∑ j : Chord m × Fin 3, s (.inl j) ^ 2 = 0) i (mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    · have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 (by linarith : ∑ j : Tl m × Fin 3, s (.inr j) ^ 2 = 0) i (mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
  have card : Fintype.card ((Chord m × Fin 3) ⊕ (Tl m × Fin 3)) = Fintype.card (Edge m × Fin 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ← card_CT m, Fintype.card_sum, add_mul]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by
    rw [Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace, card])).1 inj
  obtain ⟨s, hs⟩ := sur ζ
  exact ⟨_, _, (hL s).symm.trans hs⟩

theorem Sm_sX (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hs : 10 ^ 9 * g ^ 2 * m * A ≤ 1) {x : XX m} (hx : Qx n x ≤ A) : Sm g (Md n x 0) :=
  Sm_of hm hg hA (le_refl 0) (by rwa [add_zero]) ((mem_Rg n x 0).2 ⟨hx, by simp⟩)

theorem sX_inj (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hs : 10 ^ 9 * g ^ 2 * m * A ≤ 1) {x x' : XX m} (hx : Qx n x ≤ A) (hx' : Qx n x' ≤ A)
    (h : sX n g x = sX n g x') : x = x' := by
  classical
  have e : ∀ e c, ∑ k, x (k, c) * bs n (.inl k) e = ∑ k, x' (k, c) * bs n (.inl k) e := fun e c => by
    have a := (sB_coe hg (Sm_sX n hm hg hA hs hx) e).2
    have a' := (sB_coe hg (Sm_sX n hm hg hA hs hx') e).2
    have h' : sB g (Md n x 0) e = sB g (Md n x' 0) e := congrFun h e
    rw [h', a'] at a
    have k : g • bq (Md n x' 0) e = g • bq (Md n x 0) e := by
      have r := smul_re0 (g := g) (bq_re (Md n x 0) e); have r' := smul_re0 (g := g) (bq_re (Md n x' 0) e)
      have := congrArg Quaternion.im a
      rwa [qs_im r', qs_im r] at this
    have k' := smul_right_injective _ hg.ne' k
    have := congrArg (co c) k'
    unfold bq at this
    rw [co_iq, co_iq, bl_Md, bl_Md] at this; exact this.symm
  funext ⟨k0, c⟩
  have p : ∀ x : XX m, ∑ e, (∑ k, x (k, c) * bs n (.inl k) e) * bs n (.inl k0) e = x (k0, c) := fun x => by
    simp only [sum_mul]; rw [sum_comm]
    simp only [mul_assoc, ← mul_sum, bs_on]
    simp
  rw [← p x, ← p x']; simp only [e]

/-- Measurable functions with given values on a measurable image. -/
theorem lift_gen {K X Z : Type*} [MeasurableSpace K] [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace K] [StandardBorelSpace X] [StandardBorelSpace Z]
    {S : Set X} (mS : MeasurableSet S) {T : Set Z} (mT : MeasurableSet T) {p : K → X → Z} (mp : Measurable fun q : K × X => p q.1 q.2)
    (ran : ∀ U, U ∈ T ↔ ∃ k, ∃ x ∈ S, p k x = U) {h : X → ℝ} (mh : Measurable h)
    (wd : ∀ k k' x x', x ∈ S → x' ∈ S → p k x = p k' x' → h x = h x') :
    ∃ φ : Z → ℝ, Measurable φ ∧ (∀ k x, x ∈ S → φ (p k x) = h x) ∧ ∀ U, U ∉ T → φ U = 0 := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : Z → ℝ, φ = fun U => if hU : ∃ q : K × X, q.2 ∈ S ∧ p q.1 q.2 = U then h hU.choose.2 else 0 := ⟨_, rfl⟩
  have val : ∀ k x, x ∈ S → φ (p k x) = h x := fun k x hx => by
    have ex : ∃ q' : K × X, q'.2 ∈ S ∧ p q'.1 q'.2 = p k x := ⟨(k, x), hx, rfl⟩
    rw [hφ]; dsimp only
    rw [dif_pos ex]; exact wd _ _ _ _ ex.choose_spec.1 hx ex.choose_spec.2
  have zer : ∀ U, U ∉ T → φ U = 0 := fun U hU => by
    rw [hφ]; dsimp only
    rw [dif_neg]
    rintro ⟨q, h1, h2⟩; exact hU ((ran U).2 ⟨_, _, h1, h2⟩)
  refine ⟨φ, ?_, val, zer⟩
  haveI := mS.standardBorel
  obtain ⟨f, hf⟩ : ∃ f : K × S → Z, f = fun q => p q.1 q.2.1 := ⟨_, rfl⟩
  have mf : Measurable f := by rw [hf]; exact mp.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have rf : Set.range f = T := by
    ext U; rw [ran]; constructor
    · rintro ⟨⟨k, x, hx⟩, rfl⟩; exact ⟨k, x, hx, by rw [hf]⟩
    · rintro ⟨k, x, hx, rfl⟩; exact ⟨(k, ⟨x, hx⟩), by rw [hf]⟩
  have c : Measurable (φ ∘ f) := by
    have : φ ∘ f = fun q => h q.2.1 := funext fun q => by rw [hf]; exact val _ _ q.2.2
    rw [this]; exact mh.comp (measurable_subtype_coe.comp measurable_snd)
  have r := (mf.measurable_comp_iff_restrict).1 c
  rw [rf] at r
  refine measurable_of_restrict_of_restrict_compl mT r ?_
  have : Tᶜ.restrict φ = fun _ => 0 := funext fun U => zer U.1 U.2
  rw [this]; exact measurable_const

theorem SA_ran (U : Edge m → SU2) : U ∈ SA g A ↔ ∃ k : Vx m → SU2, ∃ x ∈ {x | Qx n x ≤ A}, act k (sX n g x) = U := by
  constructor
  · rintro ⟨k, ζ, hζ, e⟩
    obtain ⟨x, y, rfl⟩ := Md_surj n ζ
    refine ⟨k⁻¹, x, ((mem_Rg n x y).1 hζ).1, ?_⟩
    rw [← sX_eq n x y, ← e, act_inv]
  · rintro ⟨k, x, hx, rfl⟩
    rw [SA_act]
    exact ⟨1, Md n x 0, (mem_Rg n x 0).2 ⟨hx, by simp⟩, by funext e; simp [act, sX]⟩

theorem lift_wd (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hs : 10 ^ 9 * g ^ 2 * m * A ≤ 1) {h : XX m → ℝ} (ih : Inv h) : ∀ (k k' : Vx m → SU2) x x', Qx n x ≤ A → Qx n x' ≤ A → act k (sX n g x) = act k' (sX n g x') → h x = h x' := by
  intro k k' x x' hx hx' e
  have e2 : act (fun v => (k' v)⁻¹ * k v) (sX n g x) = sX n g x' := by
    have := congrArg (act k'⁻¹) e
    rw [act_inv] at this
    rw [← this]; funext e; simp [act, mul_assoc]
  have u := sB_unique hm hg (Sm_sX n hm hg hA hs hx) (Sm_sX n hm hg hA hs hx') e2
  obtain ⟨a, ha⟩ : ∃ a, a = (k' 0)⁻¹ * k 0 := ⟨_, rfl⟩
  have e3 : act (fun _ => a) (sX n g x) = sX n g x' := by
    rw [← e2]; congr 1; funext v; rw [ha]; exact u 0 v
  rw [← sX_adv n hm hg hA hs hx] at e3
  rw [← sX_inj n hm hg hA hs (by rwa [Qx_adv]) hx' e3, ih]

theorem act_one' (U : Edge m → SU2) : act 1 U = U := by funext e; simp [act]
theorem act_two (k k' : Vx m → SU2) (U : Edge m → SU2) : act k (act k' U) = act (k * k') U := by funext e; simp [act, mul_assoc]
theorem meas_act_sX : Measurable fun q : (Vx m → SU2) × XX m => act q.1 (sX n g q.2) := by
  have h : Measurable (sX n g) := measurable_sX n
  generalize sX n g = f at h
  refine measurable_pi_lambda _ fun e => ?_
  have a : ∀ v, Measurable fun q : (Vx m → SU2) × XX m => q.1 v := fun v => (measurable_pi_apply v).comp measurable_fst
  have b : Measurable fun q : (Vx m → SU2) × XX m => f q.2 e := (measurable_pi_apply e).comp (h.comp measurable_snd)
  exact ((a _).mul b).mul (a _).inv

instance : StandardBorelSpace SU2 := (isClosed_sphere (x := (0 : ℍ[ℝ])) (ε := 1)).measurableSet.standardBorel

theorem lift_ex (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hs : 10 ^ 9 * g ^ 2 * m * A ≤ 1) (mS : MeasurableSet (SA (m := m) g A)) {h : XX m → ℝ} (mh : Measurable h) (ih : Inv h) :
    ∃ φ : (Edge m → SU2) → ℝ, Measurable φ ∧ (∀ k x, x ∈ {x | Qx n x ≤ A} → φ (act k (sX n g x)) = h x) ∧ ∀ U, U ∉ SA g A → φ U = 0 := by
  have mA : MeasurableSet {x | Qx n x ≤ A} := measurableSet_le (measurable_Qx n) measurable_const
  exact lift_gen (K := Vx m → SU2) (X := XX m) (Z := Edge m → SU2) mA mS (p := fun k x => act k (sX n g x)) (meas_act_sX n) (SA_ran n) mh (lift_wd n hm hg hA hs ih)

/-- **Lifting.** -/
theorem lift_inv (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hs : 10 ^ 9 * g ^ 2 * m * A ≤ 1) (mS : MeasurableSet (SA (m := m) g A)) {h : XX m → ℝ} (mh : Measurable h) (ih : Inv h) :
    ∃ φ : (Edge m → SU2) → ℝ, Measurable φ ∧ (∀ k U, φ (act k U) = φ U) ∧ (∀ U, U ∉ SA g A → φ U = 0) ∧ (∀ x, Qx n x ≤ A → φ (sX n g x) = h x) ∧
      ∀ U, φ U = 0 ∨ ∃ x, Qx n x ≤ A ∧ φ U = h x := by
  obtain ⟨φ, mφ, val, zer⟩ := lift_ex n hm hg hA hs mS mh ih
  refine ⟨φ, mφ, fun k U => ?_, zer, fun x hx => ?_, fun U => ?_⟩
  · by_cases hU : U ∈ SA g A
    · obtain ⟨k', x, hx, rfl⟩ := (SA_ran n U).1 hU
      have : act k (act k' (sX n g x)) = act (k * k') (sX n g x) := act_two _ _ _
      rw [this, val _ _ hx, val _ _ hx]
    · rw [zer U hU, zer _ (by rwa [SA_act])]
  · rw [← val 1 x hx, act_one']
  · by_cases hU : U ∈ SA g A
    · obtain ⟨k', x, hx, rfl⟩ := (SA_ran n U).1 hU
      exact Or.inr ⟨x, hx, val _ _ hx⟩
    · exact Or.inl (zer U hU)

end P4
