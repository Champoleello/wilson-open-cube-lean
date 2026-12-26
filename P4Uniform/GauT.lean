import P4Uniform.GauW
import P4Uniform.Cut

/-!
# Tails of the reference Gaussian
-/

open MeasureTheory ENNReal Finset

namespace P4
variable {m : ℕ} (n : NC m) {A B : ℝ}

theorem abs_tail {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ] {μ' : Measure Y} {K : X → X → ℝ≥0∞}
    (mK : Measurable fun q : X × X => K q.1 q.2) (sK : ∀ x y, K x y = K y x) {M : ℝ≥0∞} (hK : ∀ x, ∫⁻ y, K x y ∂μ = M) {F : X → ℝ} (mF : Measurable F)
    {e : Y → ℝ≥0∞} (me : Measurable e) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ∫⁻ x, ∫⁻ x', ∫⁻ y, c * (ENNReal.ofReal |F x * F x'| * K x x') * e y ∂μ' ∂μ ∂μ ≤ c * (∫⁻ y, e y ∂μ') * (M * ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ) := by
  have m1 : Measurable fun q : X × X => ENNReal.ofReal |F q.1 * F q.2| * K q.1 q.2 :=
    ((mF.comp measurable_fst).mul (mF.comp measurable_snd)).abs.ennreal_ofReal.mul mK
  have i1 : ∀ x x', ∫⁻ y, c * (ENNReal.ofReal |F x * F x'| * K x x') * e y ∂μ' = (c * ∫⁻ y, e y ∂μ') * (ENNReal.ofReal |F x * F x'| * K x x') := fun x x' => by
    rw [lintegral_const_mul _ me]; ring
  simp only [i1]
  have i2 : ∀ x, ∫⁻ x', (c * ∫⁻ y, e y ∂μ') * (ENNReal.ofReal |F x * F x'| * K x x') ∂μ = (c * ∫⁻ y, e y ∂μ') * ∫⁻ x', ENNReal.ofReal |F x * F x'| * K x x' ∂μ := fun x => by
    have : Measurable fun x' => ENNReal.ofReal |F x * F x'| * K x x' := m1.comp measurable_prodMk_left
    rw [lintegral_const_mul _ this]
  simp only [i2]
  have m3 : Measurable fun x => ∫⁻ x', ENNReal.ofReal |F x * F x'| * K x x' ∂μ := m1.lintegral_prod_right'
  rw [lintegral_const_mul _ m3]
  exact mul_le_mul_right (schur_sq mK sK hK mF) _

theorem gauss_pi {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b) (x : ι → ℝ) :
    ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (-b * ∑ j, (y j - x j) ^ 2)) = ENNReal.ofReal (√(Real.pi / b) ^ Fintype.card ι) := by
  have tr := lintegral_sub_right_eq_self (μ := (volume : Measure (ι → ℝ))) (fun y : ι → ℝ => ENNReal.ofReal (Real.exp (-b * ∑ j, y j ^ 2))) x
  simp only [Pi.sub_apply] at tr
  rw [tr]
  have e : ∀ y : ι → ℝ, Real.exp (-b * (∑ t, y t ^ 2)) = ∏ t, Real.exp (-b * y t ^ 2) := fun y => by rw [← Real.exp_sum, mul_sum]
  simp only [e]
  have I : Integrable (fun y : ι → ℝ => ∏ t, Real.exp (-b * y t ^ 2)) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (-b * x ^ 2)) fun _ => integrable_exp_neg_mul_sq hb
  rw [← ofReal_integral_eq_lintegral_ofReal I (.of_forall fun y => prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  rw [integral_fintype_prod_volume_eq_prod fun (_ : ι) x => Real.exp (-b * x ^ 2)]
  rw [prod_const, integral_gaussian, card_univ]

/-- The part of the form outside the common domain, for functions in the cut. -/
theorem cut_tail (hB : 0 ≤ B) {f : XX m → ℝ} (mf : Measurable f) (sf : ∀ x, ¬ Qx n x ≤ A → f x = 0) :
    ENNReal.ofReal (Pr n) * ∫⁻ s in (DD n A B)ᶜ, ENNReal.ofReal |f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j)))| ∂nuN n
      ≤ ENNReal.ofReal (Real.exp (-(B / 4)) * √2 ^ Fintype.card (Edge m × Fin 3)) * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂muN n := by
  obtain ⟨F, hF⟩ : ∃ F : XX m → ℝ, F = fun x => OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * f x := ⟨_, rfl⟩
  have mF : Measurable F := by rw [hF]; exact (mOm n).mul mf
  have mD := (measurableSet_DD (A := A) (B := B) n).compl
  have p1 : Measurable fun s : S3p m => (fun j => s (.inl j) : XX m) := by fun_prop
  have p2 : Measurable fun s : S3p m => (fun j => s (.inr (.inl j)) : XX m) := by fun_prop
  obtain ⟨G, hG⟩ : ∃ G : S3p m → ℝ≥0∞, G = (DD n A B)ᶜ.indicator fun s => ENNReal.ofReal |f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j)))| := ⟨_, rfl⟩
  have mG : Measurable G := by rw [hG]; exact ((mf.comp p1).mul (mf.comp p2)).abs.ennreal_ofReal.indicator mD
  rw [← lintegral_indicator mD, ← hG]
  have mH : Measurable fun s => ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s) * G s := (measurable_nuW _ _).ennreal_ofReal.mul mG
  obtain ⟨K, hK⟩ : ∃ K : XX m → XX m → ℝ≥0∞, K = fun x x' => ENNReal.ofReal (Real.exp (-(1 / 4) * ∑ j, (x' j - x j) ^ 2)) := ⟨_, rfl⟩
  have pt : ∀ x x' (y : TY m), ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) (tri x x' y)) * G (tri x x' y)
      ≤ ENNReal.ofReal (Real.exp (-(B / 4))) * (ENNReal.ofReal |F x * F x'| * K x x') * ENNReal.ofReal (Real.exp (-(1 / 4) * ∑ t, y t ^ 2)) := fun x x' y => by
    by_cases h : tri x x' y ∈ (DD n A B)ᶜ
    swap
    · rw [hG, Set.indicator_of_notMem h, mul_zero]; exact zero_le
    rw [hG, Set.indicator_of_mem h]
    change _ * ENNReal.ofReal |f x * f x'| ≤ _
    by_cases hx : Qx n x ≤ A
    swap
    · rw [sf x hx]; simp
    by_cases hx' : Qx n x' ≤ A
    swap
    · rw [sf x' hx']; simp
    have o := Om_pos n x; have o' := Om_pos n x'
    have s0 : 0 ≤ ∑ j, (x' j - x j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have s1 : 0 ≤ ∑ t, y t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have NB : B ≤ ∑ j, (x' j - x j) ^ 2 + ∑ t, y t ^ 2 := by
      by_contra hc
      rw [not_le] at hc
      exact h ⟨hx, hx', (by linarith : ∑ t, y t ^ 2 ≤ B), (by linarith : ∑ j, (x' j - x j) ^ 2 + ∑ t, y t ^ 2 ≤ 8 * B)⟩
    have n1 : 0 ≤ ∑ j : Chord m × Fin 3, n.μ j.1 * x j ^ 2 := sum_nonneg fun j _ => mul_nonneg (n.pos _).le (sq_nonneg _)
    have n2 : 0 ≤ ∑ j : Chord m × Fin 3, n.μ j.1 * x' j ^ 2 := sum_nonneg fun j _ => mul_nonneg (n.pos _).le (sq_nonneg _)
    have w : nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) (tri x x' y)
      = OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * Real.exp (-(∑ j, (x' j - x j) ^ 2 + ∑ t, 1 * y t ^ 2 + (∑ j : Chord m × Fin 3, n.μ j.1 * x j ^ 2 + ∑ j : Chord m × Fin 3, n.μ j.1 * x' j ^ 2) / 2) / 2)
        * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x' := rfl
    rw [w, hK, hF]
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [one_mul]
    have e : Real.exp (-(∑ j, (x' j - x j) ^ 2 + ∑ t, y t ^ 2 + (∑ j : Chord m × Fin 3, n.μ j.1 * x j ^ 2 + ∑ j : Chord m × Fin 3, n.μ j.1 * x' j ^ 2) / 2) / 2)
        ≤ Real.exp (-(B / 4)) * Real.exp (-(1 / 4) * ∑ j, (x' j - x j) ^ 2) * Real.exp (-(1 / 4) * ∑ t, y t ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have a : |OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * f x * (OmP (fun p : Chord m × Fin 3 => n.μ p.1) x' * f x')|
        = OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x' * |f x * f x'| := by
      rw [show OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * f x * (OmP (fun p : Chord m × Fin 3 => n.μ p.1) x' * f x')
        = OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x' * (f x * f x') by ring, abs_mul, abs_of_pos (mul_pos o o')]
    rw [a]
    have := mul_le_mul_of_nonneg_left e (show 0 ≤ OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x' * |f x * f x'| by positivity)
    linarith
  have mK : Measurable fun q : XX m × XX m => K q.1 q.2 := by rw [hK]; fun_prop
  have big := abs_tail (μ := (volume : Measure (XX m))) (μ' := (volume : Measure (TY m))) mK (fun x y => by
      rw [hK]; dsimp only; congr 3; exact sum_congr rfl fun j _ => by ring) (M := ENNReal.ofReal (√(Real.pi / (1 / 4)) ^ Fintype.card (Chord m × Fin 3)))
      (fun x => by rw [hK]; exact gauss_pi (by norm_num) x) mF (e := fun y => ENNReal.ofReal (Real.exp (-(1 / 4) * ∑ t, y t ^ 2))) (by fun_prop) (c := ENNReal.ofReal (Real.exp (-(B / 4)))) ENNReal.ofReal_ne_top
  have all : zN n * ∫⁻ s, G s ∂nuN n ≤ ENNReal.ofReal (Real.exp (-(B / 4))) * ENNReal.ofReal (√(Real.pi / (1 / 4)) ^ Fintype.card (Tl m × Fin 3)) *
      (ENNReal.ofReal (√(Real.pi / (1 / 4)) ^ Fintype.card (Chord m × Fin 3)) * (zO n * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂muN n)) := by
    rw [← lint_nuN n mG, ← lint_tri mH]
    refine (lintegral_mono fun x => lintegral_mono fun x' => lintegral_mono fun y => pt x x' y).trans (big.trans (le_of_eq ?_))
    have t := gT_eq (m := m) (1 / 4) (by norm_num)
    have z := lint_muN n (F := fun x => ENNReal.ofReal (f x ^ 2)) (mf.pow_const 2).ennreal_ofReal
    rw [t, ← z]
    congr 2
    refine lintegral_congr fun x => ?_
    rw [hF, ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; dsimp only; ring
  -- partition functions
  have z := zO_pos n; have p0 := pC_pos (m := m); have P := Pr_pos n
  have tp : (0 : ℝ) < √(2 * Real.pi) := by positivity
  have g : gT m = ENNReal.ofReal (√(2 * Real.pi) ^ Fintype.card (Tl m × Fin 3)) := by
    have := gT_eq (m := m) (1 / 2) (by norm_num)
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at this
    rw [← this]; unfold gT; refine lintegral_congr fun y => ?_; congr 2; ring
  have c : pC m = √(2 * Real.pi) ^ Fintype.card (Chord m × Fin 3) := by
    unfold pC
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have s4 : √(Real.pi / (1 / 4)) = √2 * √(2 * Real.pi) := by rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have cd : Fintype.card (Edge m × Fin 3) = Fintype.card (Tl m × Fin 3) + Fintype.card (Chord m × Fin 3) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ← card_CT m, Fintype.card_sum]; ring
  rw [zN_eq, g, c, s4] at all
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (zO n).toReal * √(2 * Real.pi) ^ Fintype.card (Chord m × Fin 3) * √(2 * Real.pi) ^ Fintype.card (Tl m × Fin 3) := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have l : ENNReal.ofReal ((zO n).toReal * √(2 * Real.pi) ^ Fintype.card (Chord m × Fin 3)) * ENNReal.ofReal (√(2 * Real.pi) ^ Fintype.card (Tl m × Fin 3)) = ENNReal.ofReal Z := by
    rw [← ENNReal.ofReal_mul (by positivity), hZ]
  have r : ENNReal.ofReal (Real.exp (-(B / 4))) * ENNReal.ofReal ((√2 * √(2 * Real.pi)) ^ Fintype.card (Tl m × Fin 3)) *
      (ENNReal.ofReal ((√2 * √(2 * Real.pi)) ^ Fintype.card (Chord m × Fin 3)) * (zO n * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂muN n))
      = ENNReal.ofReal Z * (ENNReal.ofReal (Real.exp (-(B / 4)) * √2 ^ Fintype.card (Edge m × Fin 3)) * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂muN n) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_toReal (zO_ne n).2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hZ, cd]
    congr 1; ring
  rw [l, r, mul_assoc] at all
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 Z0).ne' ENNReal.ofReal_ne_top).1 all

/-- Mass outside the common domain. -/
theorem mass_tail (hAB : A ≤ B) : nuN n (DD n A B)ᶜ ≤ ENNReal.ofReal (Real.exp (-(A / 8)) * 2 ^ Fintype.card ((Chord m × Fin 3) ⊕ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3)))) := by
  have e := exp_N (μ := n.μ) (κ := fun _ : Tl m => (1 : ℝ)) n.pos fun _ => one_pos
  have mD := (measurableSet_DD (A := A) (B := B) n).compl
  have pt : ∀ s ∈ (DD n A B)ᶜ, A / 2 ≤ N3 n s := fun s hs => by
    have a0 : 0 ≤ Qx n (fun j => s (.inl j)) := sum_nonneg fun j _ => mul_nonneg (n.pos _).le (sq_nonneg _)
    have a1 : 0 ≤ Qx n (fun j => s (.inr (.inl j))) := sum_nonneg fun j _ => mul_nonneg (n.pos _).le (sq_nonneg _)
    have a2 : 0 ≤ ∑ t, s (.inr (.inr t)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have a3 : 0 ≤ ∑ j, (s (.inr (.inl j)) - s (.inl j)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have N : N3 n s = Nl s + (Qx n (fun j => s (.inl j)) + Qx n (fun j => s (.inr (.inl j)))) / 2 := by
      unfold N3 Nsq Nl Qx; simp only [one_mul]
    have N' : Nl s = ∑ j, (s (.inr (.inl j)) - s (.inl j)) ^ 2 + ∑ t, s (.inr (.inr t)) ^ 2 := rfl
    by_contra hc
    rw [not_le] at hc
    have A0 : 0 ≤ A := by linarith
    exact hs ⟨by linarith, by linarith, by linarith, by linarith⟩
  calc nuN n (DD n A B)ᶜ = ∫⁻ s in (DD n A B)ᶜ, 1 ∂nuN n := by simp
    _ ≤ ∫⁻ s in (DD n A B)ᶜ, ENNReal.ofReal (Real.exp (-(A / 8))) * ENNReal.ofReal (Real.exp (N3 n s / 4)) ∂nuN n := by
        refine setLIntegral_mono' mD fun s hs => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        linarith [pt s hs]
    _ ≤ ENNReal.ofReal (Real.exp (-(A / 8))) * ∫⁻ s, ENNReal.ofReal (Real.exp (N3 n s / 4)) ∂nuN n := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; exact mul_le_mul_right e _

end P4
