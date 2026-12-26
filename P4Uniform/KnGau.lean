import P4Uniform.KnInt
import P4Uniform.ExGau

/-!
# The Wilson transfer as a form over the reference Gaussian
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4
variable {m : ℕ} {g A B : ℝ}

section conv
variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem int_kH (hg : 0 < g) (hc : 0 < cb g) : ∫⁻ x, kH g x ∂ν = ENNReal.ofReal (cb (√2 * g) / cb g) := by
  have h := cb_eq_haar ν (g := √2 * g) (by positivity)
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.2 hc).le, h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun U => ?_
  unfold kH
  rw [← ENNReal.ofReal_mul (inv_pos.2 hc).le, div_eq_inv_mul]
  have : vS U / (2 * g ^ 2) = (1 - (U : ℍ[ℝ]).re) / (√2 * g) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; rfl
  rw [this]; rfl

theorem KH_symm (U V : Edge m → SU2) : KH g U V = KH g V U := by
  unfold KH kH
  refine prod_congr rfl fun e _ => ?_
  have : V e * (U e)⁻¹ = (U e * (V e)⁻¹)⁻¹ := by simp
  rw [this, vS_inv]

theorem int_KH (U : Edge m → SU2) : ∫⁻ V, KH g U V ∂hp ν (Edge m) = (∫⁻ x, kH g x ∂ν) ^ Fintype.card (Edge m) := by
  haveI := haar_right ν
  unfold KH
  rw [lintegral_pi_prod ν (f := fun e x => kH g (x * (U e)⁻¹)) fun e => (measurable_kH g).comp (by fun_prop)]
  have : ∀ e, ∫⁻ x, kH g (x * (U e)⁻¹) ∂ν = ∫⁻ x, kH g x ∂ν := fun e =>
    (measurePreserving_mul_right ν (U e)⁻¹).lintegral_comp (measurable_kH g)
  simp [this]

end conv

/-- Schur bound for a product function. -/
theorem schur_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {K : X → X → ℝ≥0∞} (mK : Measurable fun q : X × X => K q.1 q.2)
    (sK : ∀ x y, K x y = K y x) {M : ℝ≥0∞} (hK : ∀ x, ∫⁻ y, K x y ∂μ = M) {φ : X → ℝ} (hφ : Measurable φ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal |φ x * φ y| * K x y ∂μ ∂μ ≤ M * ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂μ := by
  obtain ⟨u, hu⟩ : ∃ u : X → ℝ≥0∞, u = fun U => ENNReal.ofReal (φ U ^ 2 / 2) := ⟨_, rfl⟩
  have mu : Measurable u := by rw [hu]; exact ((hφ.pow_const 2).div_const 2).ennreal_ofReal
  have two : ∀ U, u U + u U = ENNReal.ofReal (φ U ^ 2) := fun U => by
    rw [hu]; dsimp only; rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have pt : ∀ U V, ENNReal.ofReal |φ U * φ V| * K U V ≤ u U * K U V + u V * K U V := fun U V => by
    rw [← add_mul, hu]; dsimp only
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul]; nlinarith [sq_nonneg (|φ U| - |φ V|), sq_abs (φ U), sq_abs (φ V)]
  have m1 : Measurable fun q : X × X => u q.1 * K q.1 q.2 := (mu.comp measurable_fst).mul mK
  have m2 : Measurable fun q : X × X => u q.2 * K q.1 q.2 := (mu.comp measurable_snd).mul mK
  have a1 : ∫⁻ U, ∫⁻ V, u U * K U V ∂μ ∂μ = M * ∫⁻ U, u U ∂μ := by
    rw [← lintegral_const_mul _ mu]
    refine lintegral_congr fun U => ?_
    have mm : Measurable fun V => K U V := mK.comp measurable_prodMk_left
    rw [lintegral_const_mul _ mm, hK, mul_comm]
  have a2 : ∫⁻ U, ∫⁻ V, u V * K U V ∂μ ∂μ = M * ∫⁻ U, u U ∂μ := by
    rw [lintegral_lintegral_swap m2.aemeasurable, ← a1]
    exact lintegral_congr fun U => lintegral_congr fun V => by rw [sK]
  have tw : ∫⁻ U, u U ∂μ + ∫⁻ U, u U ∂μ = ∫⁻ U, ENNReal.ofReal (φ U ^ 2) ∂μ := by
    rw [← lintegral_add_left mu]; exact lintegral_congr two
  calc _ ≤ ∫⁻ U, ((∫⁻ V, u U * K U V ∂μ) + ∫⁻ V, u V * K U V ∂μ) ∂μ := by
        refine lintegral_mono fun U => ?_
        have mm : Measurable fun V => u U * K U V := m1.comp measurable_prodMk_left
        rw [← lintegral_add_left mm]
        exact lintegral_mono fun V => pt U V
    _ = M * ∫⁻ U, u U ∂μ + M * ∫⁻ U, u U ∂μ := by
        have mm : Measurable fun U => ∫⁻ V, u U * K U V ∂μ := m1.lintegral_prod_right'
        rw [lintegral_add_left mm, a1, a2]
    _ = _ := by rw [← mul_add, tw]

theorem KH_le (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ) :
    ∫⁻ U, ∫⁻ V, ENNReal.ofReal |φ U * φ V| * KH g U V ∂hp ν (Edge m) ∂hp ν (Edge m)
      ≤ (∫⁻ x, kH g x ∂ν) ^ Fintype.card (Edge m) * ∫⁻ U, ENNReal.ofReal (φ U ^ 2) ∂hp ν (Edge m) :=
  schur_sq measurable_KH KH_symm (int_KH ν) hφ


/-- Difference of the integrals of the positive and negative parts. -/
theorem int_parts {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ} (hF : Measurable F)
    (h1 : ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≠ ⊤) (h2 : ∫⁻ x, ENNReal.ofReal (-F x) ∂μ ≠ ⊤) : Integrable F μ ∧
    ∫ x, F x ∂μ = (∫⁻ x, ENNReal.ofReal (F x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-F x) ∂μ).toReal := by
  have i : Integrable F μ := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    have : ∀ x, ‖F x‖ₑ = ENNReal.ofReal (F x) + ENNReal.ofReal (-F x) := fun x => by
      rw [Real.enorm_eq_ofReal_abs]
      rcases le_total 0 (F x) with h | h
      · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (by linarith : -F x ≤ 0), add_zero]
      · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
    unfold HasFiniteIntegral
    simp only [this]
    rw [lintegral_add_left hF.ennreal_ofReal]
    exact ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩
  exact ⟨i, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i⟩

variable (n : NC m)

/-- Endpoint probability. -/
noncomputable abbrev muN : Measure (XX m) := muP fun p : Chord m × Fin 3 => n.μ p.1
/-- Joint probability. -/
noncomputable abbrev nuN : Measure (S3p m) := nu3 n.μ fun _ : Tl m => (1 : ℝ)
/-- Normalizers. -/
noncomputable def zO : ℝ≥0∞ := ∫⁻ a : XX m, ENNReal.ofReal (OmP (fun p : Chord m × Fin 3 => n.μ p.1) a ^ 2)
noncomputable def zN : ℝ≥0∞ := ∫⁻ s : S3p m, ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s)

theorem inv_ne {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞} (hh : IsProbabilityMeasure ((∫⁻ x, f x ∂μ)⁻¹ • μ.withDensity f)) :
    (∫⁻ x, f x ∂μ) ≠ 0 ∧ (∫⁻ x, f x ∂μ) ≠ ⊤ := by
  have h : ((∫⁻ x, f x ∂μ)⁻¹ • μ.withDensity f) Set.univ = 1 := measure_univ
  rw [Measure.smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul] at h
  constructor
  · intro h0; rw [h0] at h; simp at h
  · intro h0; rw [h0] at h; simp at h

theorem marginals3 {J T : Type*} [Fintype J] [Fintype T] (μ : J → ℝ) (κ : T → ℝ) (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) :
    IsProbabilityMeasure (nu3 μ κ) ∧ (nu3 μ κ).map (fun s j => s (.inl j)) = muP (fun p : J × Fin 3 => μ p.1)
      ∧ (nu3 μ κ).map (fun s j => s (.inr (.inl j))) = muP (fun p : J × Fin 3 => μ p.1) :=
  marginals (fun p => hμ p.1) fun p => hκ p.1

theorem prob_nuN : IsProbabilityMeasure (nuN n) := (marginals3 n.μ (fun _ => 1) n.pos fun _ => one_pos).1
theorem marg1 : (nuN n).map (fun s j => s (.inl j)) = muN n := (marginals3 n.μ (fun _ => 1) n.pos fun _ => one_pos).2.1
theorem marg2 : (nuN n).map (fun s j => s (.inr (.inl j))) = muN n := (marginals3 n.μ (fun _ => 1) n.pos fun _ => one_pos).2.2
theorem prob_muN : IsProbabilityMeasure (muN n) := by
  haveI := prob_nuN n
  rw [← marg1]
  have : Measurable fun (s : S3p m) (j : Chord m × Fin 3) => s (.inl j) := by fun_prop
  exact Measure.isProbabilityMeasure_map this.aemeasurable

theorem zO_ne : zO n ≠ 0 ∧ zO n ≠ ⊤ :=
  inv_ne (hh := prob_muN n) (f := fun a : XX m => ENNReal.ofReal (OmP (fun p : Chord m × Fin 3 => n.μ p.1) a ^ 2))
theorem zN_ne : zN n ≠ 0 ∧ zN n ≠ ⊤ :=
  inv_ne (hh := prob_nuN n) (f := fun s : S3p m => ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s))

theorem lint_dens {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞} (hf : Measurable f)
    (h0 : ∫⁻ x, f x ∂μ ≠ 0) (ht : ∫⁻ x, f x ∂μ ≠ ⊤) {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, f x * F x ∂μ = (∫⁻ x, f x ∂μ) * ∫⁻ x, F x ∂((∫⁻ x, f x ∂μ)⁻¹ • μ.withDensity f) := by
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul, lintegral_withDensity_eq_lintegral_mul _ hf hF]
  rfl

theorem mOm (n : NC m) : Measurable (OmP fun p : Chord m × Fin 3 => n.μ p.1) := by unfold OmP; fun_prop

theorem lint_muN {F : XX m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (OmP (fun p : Chord m × Fin 3 => n.μ p.1) x ^ 2) * F x = zO n * ∫⁻ x, F x ∂muN n :=
  lint_dens ((mOm n).pow_const 2).ennreal_ofReal (zO_ne n).1 (zO_ne n).2 hF

theorem lint_nuN {F : S3p m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s) * F s = zN n * ∫⁻ x, F x ∂nuN n :=
  lint_dens (measurable_nuW _ _).ennreal_ofReal (zN_ne n).1 (zN_ne n).2 hF

/-- The integration in the three groups of variables. -/
theorem lint_tri {G : S3p m → ℝ≥0∞} (hG : Measurable G) : ∫⁻ x, ∫⁻ x', ∫⁻ y, G (tri x x' y) = ∫⁻ s, G s := by
  have e1 := volume_measurePreserving_sumPiEquivProdPi (fun _ : (Chord m × Fin 3) ⊕ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3)) => ℝ)
  have e2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : (Chord m × Fin 3) ⊕ (Tl m × Fin 3) => ℝ)
  have t : Measurable fun q : XX m × (XX m × TY m) => tri q.1 q.2.1 q.2.2 := by
    refine measurable_pi_lambda _ ?_
    rintro (j | j | j)
    · exact (measurable_pi_apply j).comp measurable_fst
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have t' : Measurable fun q : XX m × ((Chord m × Fin 3) ⊕ (Tl m × Fin 3) → ℝ) => (Sum.elim q.1 q.2 : S3p m) := by
    refine measurable_pi_lambda _ ?_
    rintro (j | j)
    · exact (measurable_pi_apply j).comp measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have s1 : ∫⁻ s, G s = ∫⁻ q : XX m × ((Chord m × Fin 3) ⊕ (Tl m × Fin 3) → ℝ), G (Sum.elim q.1 q.2) := by
    rw [← e1.lintegral_comp (f := fun q : XX m × ((Chord m × Fin 3) ⊕ (Tl m × Fin 3) → ℝ) => G (Sum.elim q.1 q.2)) (hG.comp t')]
    refine lintegral_congr fun s => ?_
    congr 1; ext (j | j) <;> rfl
  have gt : Measurable fun q : XX m × ((Chord m × Fin 3) ⊕ (Tl m × Fin 3) → ℝ) => G (Sum.elim q.1 q.2) := hG.comp t'
  rw [s1, Measure.volume_eq_prod, lintegral_prod _ gt.aemeasurable]
  refine lintegral_congr fun x => ?_
  have u : Measurable fun q : XX m × TY m => G (tri x q.1 q.2) := (hG.comp t).comp measurable_prodMk_left
  rw [← lintegral_prod (fun q : XX m × TY m => G (tri x q.1 q.2)) u.aemeasurable, ← Measure.volume_eq_prod, ← e2.lintegral_comp u]
  refine lintegral_congr fun s => ?_
  congr 1; ext (j | j | j) <;> rfl

/-- The common domain. -/
def DD (A B : ℝ) : Set (S3p m) := {s | Qx n (fun j => s (.inl j)) ≤ A ∧ Qx n (fun j => s (.inr (.inl j))) ≤ A ∧ ∑ t, s (.inr (.inr t)) ^ 2 ≤ B ∧ Nl s ≤ 8 * B}

theorem measurableSet_DD : MeasurableSet (DD n A B) := by
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_le ((measurable_Qx n).comp (measurable_pi_lambda _ fun j => measurable_pi_apply (Sum.inl j))) measurable_const
  · exact measurableSet_le ((measurable_Qx n).comp (measurable_pi_lambda _ fun j => measurable_pi_apply (Sum.inr (Sum.inl j)))) measurable_const
  · change MeasurableSet {s : S3p m | ∑ t, s (.inr (.inr t)) ^ 2 ≤ B}
    exact measurableSet_le (by fun_prop) measurable_const
  · change MeasurableSet {s : S3p m | Nl s ≤ 8 * B}
    exact measurableSet_le (by unfold Nl; fun_prop) measurable_const

theorem lint_cut {G : S3p m → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in {x | Qx n x ≤ A}, ∫⁻ x' in {x | Qx n x ≤ A}, ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B}, {s : S3p m | Nl s ≤ 8 * B}.indicator G (tri x x' y) = ∫⁻ s, (DD n A B).indicator G s := by
  have mA : MeasurableSet {x | Qx n x ≤ A} := measurableSet_le (measurable_Qx n) measurable_const
  have mBB : MeasurableSet {y : TY m | ∑ t, y t ^ 2 ≤ B} := measurableSet_le (by fun_prop) measurable_const
  rw [← lint_tri (hG.indicator (measurableSet_DD n)), ← lintegral_indicator mA]
  refine lintegral_congr fun x => ?_
  by_cases hx : Qx n x ≤ A
  · rw [Set.indicator_of_mem (show x ∈ {x | Qx n x ≤ A} from hx), ← lintegral_indicator mA]
    refine lintegral_congr fun x' => ?_
    by_cases hx' : Qx n x' ≤ A
    · rw [Set.indicator_of_mem (show x' ∈ {x | Qx n x ≤ A} from hx'), ← lintegral_indicator mBB]
      refine lintegral_congr fun y => ?_
      by_cases hy : ∑ t, y t ^ 2 ≤ B
      · rw [Set.indicator_of_mem (show y ∈ {y : TY m | ∑ t, y t ^ 2 ≤ B} from hy)]
        by_cases hn : Nl (tri x x' y) ≤ 8 * B
        · rw [Set.indicator_of_mem (show tri x x' y ∈ DD n A B from ⟨hx, hx', hy, hn⟩), Set.indicator_of_mem (show tri x x' y ∈ {s : S3p m | Nl s ≤ 8 * B} from hn)]
        · rw [Set.indicator_of_notMem (show tri x x' y ∉ DD n A B from fun h => hn h.2.2.2), Set.indicator_of_notMem (show tri x x' y ∉ {s : S3p m | Nl s ≤ 8 * B} from hn)]
      · rw [Set.indicator_of_notMem (show y ∉ {y : TY m | ∑ t, y t ^ 2 ≤ B} from hy), Set.indicator_of_notMem (show tri x x' y ∉ DD n A B from fun h => hy h.2.2.1)]
    · rw [Set.indicator_of_notMem (show x' ∉ {x | Qx n x ≤ A} from hx')]
      have : ∀ y, (DD n A B).indicator G (tri x x' y) = 0 := fun y => Set.indicator_of_notMem (fun h => hx' h.2.1) _
      simp [this]
  · rw [Set.indicator_of_notMem (show x ∉ {x | Qx n x ≤ A} from hx)]
    have : ∀ x' y, (DD n A B).indicator G (tri x x' y) = 0 := fun x' y => Set.indicator_of_notMem (fun h => hx h.1) _
    simp [this]

end P4
