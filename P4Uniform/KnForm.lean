import P4Uniform.KnGau

/-!
# The Wilson form of functions supported near the vacuum
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4
variable {m : ℕ} {g A B : ℝ} (n : NC m)

/-- Transfer of a function to the endpoint Gaussian. -/
noncomputable def Tf (g A C : ℝ) (l : XX m → ℝ) (φ : (Edge m → SU2) → ℝ) (x : XX m) : ℝ :=
  if Qx n x ≤ A then √(zO n).toReal * (√(C * Real.exp (l x)) * φ (sX n g x)) / OmP (fun p : Chord m × Fin 3 => n.μ p.1) x else 0

/-- The scale of the form. -/
noncomputable def L0 (g : ℝ) : ℝ := (jg g / cb g) ^ Fintype.card (Edge m) * ((zN n).toReal / (zO n).toReal)

theorem Om_pos (x : XX m) : 0 < OmP (fun p : Chord m × Fin 3 => n.μ p.1) x := Real.exp_pos _

theorem zO_pos : 0 < (zO n).toReal := ENNReal.toReal_pos (zO_ne n).1 (zO_ne n).2
theorem zN_pos : 0 < (zN n).toReal := ENNReal.toReal_pos (zN_ne n).1 (zN_ne n).2

theorem L0_pos (hg : 0 < g) (hc : 0 < cb g) : 0 < L0 n g := by
  have j0 : 0 < jg g := by unfold jg; positivity
  have := zO_pos n; have := zN_pos n
  unfold L0; positivity

theorem measurable_Tf {C : ℝ} {l : XX m → ℝ} (hl : Measurable l) {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ) : Measurable (Tf n g A C l φ) := by
  have mA : MeasurableSet {x | Qx n x ≤ A} := measurableSet_le (measurable_Qx n) measurable_const
  have : Measurable fun x => φ (sX n g x) := hφ.comp (measurable_sX n)
  exact Measurable.ite mA (((((hl.exp.const_mul C).sqrt).mul this).const_mul _).div (mOm n)) measurable_const

theorem Om_adv (a : SU2) (x : XX m) : OmP (fun p : Chord m × Fin 3 => n.μ p.1) (adv a x) = OmP (fun p : Chord m × Fin 3 => n.μ p.1) x := by
  unfold OmP
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← mul_sum]
  congr 3
  exact sum_congr rfl fun i _ => by rw [show ∑ c, adv a x (i, c) ^ 2 = ∑ c, x (i, c) ^ 2 from Ad_inner a fun c => x (i, c)]

theorem Tf_inv (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hs : 10 ^ 9 * g ^ 2 * m * A ≤ 1) {C : ℝ} {l : XX m → ℝ} (il : ∀ a x, l (adv a x) = l x)
    {φ : (Edge m → SU2) → ℝ} (iφ : ∀ h U, φ (act h U) = φ U) : Inv (Tf n g A C l φ) := fun a x => by
  unfold Tf
  rw [Qx_adv]
  split_ifs with h
  · rw [il, Om_adv, sX_adv n hm hg hA hs h, iφ]
  · rfl

/-- One sign of the form, pointwise. -/
theorem pt_form (hc : 0 < cb g) (hg : 0 < g) {C : ℝ} {l : XX m → ℝ} {φ : (Edge m → SU2) → ℝ} (e : ℝ) {x x' : XX m} {y : TY m}
    (hx : Qx n x ≤ A) (hx' : Qx n x' ≤ A) :
    ENNReal.ofReal (e * (φ (sX n g x) * φ (sX n g x'))) * ENNReal.ofReal (√(C * Real.exp (l x)) * √(C * Real.exp (l x')) *
                ((jg g / cb g) ^ Fintype.card (Edge m) * Real.exp (rhoW n g l (tri x x' y) - N3 n (tri x x' y) / 2)))
    = ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) (tri x x' y)) *
      ENNReal.ofReal (e * ((jg g / cb g) ^ Fintype.card (Edge m) / (zO n).toReal * (Tf n g A C l φ x * Tf n g A C l φ x' * Real.exp (rhoW n g l (tri x x' y))))) := by
  have j0 : 0 < jg g := by unfold jg; positivity
  have z := zO_pos n
  have o := Om_pos n x; have o' := Om_pos n x'
  have q : √(zO n).toReal * √(zO n).toReal = (zO n).toReal := Real.mul_self_sqrt z.le
  have nn : 0 ≤ nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) (tri x x' y) := by unfold nuW OmP; positivity
  rw [mul_comm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul nn]
  congr 1
  have w : nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) (tri x x' y)
      = OmP (fun p : Chord m × Fin 3 => n.μ p.1) x * Real.exp (-N3 n (tri x x' y) / 2) * OmP (fun p : Chord m × Fin 3 => n.μ p.1) x' := rfl
  have ex : Real.exp (rhoW n g l (tri x x' y) - N3 n (tri x x' y) / 2) = Real.exp (rhoW n g l (tri x x' y)) * Real.exp (-N3 n (tri x x' y) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [w, ex]
  unfold Tf
  rw [if_pos hx, if_pos hx']
  obtain ⟨r, hr⟩ : ∃ r, r = √(zO n).toReal := ⟨_, rfl⟩
  rw [← hr] at q ⊢
  have r0 : r ≠ 0 := fun h => by rw [h, zero_mul] at q; exact z.ne q
  rw [← q]
  field_simp

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem ker_ofReal (hc : 0 < cb g) (U V : Edge m → SU2) : ker (kS g) (wS g) U V = ENNReal.ofReal (kR g U V) := by
  unfold kR
  rw [ENNReal.ofReal_toReal]
  unfold ker wS kS
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun e _ => ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top

theorem ker_le_KH (hc : 0 < cb g) (hg : 0 < g) (U V : Edge m → SU2) : ker (kS g) (wS g) U V ≤ KH g U V := by
  have := kS_le_kH hc hg (U := U) (V := V) (b := 0) (by rw [mul_zero]; exact sum_nonneg fun e _ => vS_nonneg _)
  simp only [zero_div, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at this
  unfold ker
  calc _ ≤ 1 * (∏ e, kS g (V e * (U e)⁻¹)) * 1 := by gcongr <;> exact wS_le _
    _ ≤ _ := by rw [one_mul, mul_one]; exact this

theorem set_full {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X} (mS : MeasurableSet S) {f : X → ℝ≥0∞} (h : ∀ x, x ∉ S → f x = 0) :
    ∫⁻ x in S, f x ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← lintegral_indicator mS]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h x hx]

theorem diff_le {M1 M2 R1 R2 r : ℝ≥0∞} (hr : r ≠ ⊤) (h1 : R1 ≤ r) (h2 : R2 ≤ r) (m1 : M1 ≠ ⊤) (m2 : M2 ≠ ⊤) :
    |((M1 + R1).toReal - (M2 + R2).toReal) - (M1.toReal - M2.toReal)| ≤ r.toReal := by
  have t1 := ne_top_of_le_ne_top hr h1; have t2 := ne_top_of_le_ne_top hr h2
  rw [ENNReal.toReal_add m1 t1, ENNReal.toReal_add m2 t2]
  have a1 := ENNReal.toReal_mono hr h1; have a2 := ENNReal.toReal_mono hr h2
  have b1 : 0 ≤ R1.toReal := ENNReal.toReal_nonneg; have b2 : 0 ≤ R2.toReal := ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> linarith

/-- **The Wilson form over the reference Gaussian.** -/
theorem gauss_form (hm : 1 ≤ m) (hg : 0 < g) (hc : 0 < cb g) (hA : 0 < A) (hAB : A ≤ B) (hB : (m : ℝ) ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) :
    MeasurableSet (SA (m := m) g A) ∧
    ∃ (C : ℝ) (l : XX m → ℝ), 0 < C ∧ Measurable l ∧ (∀ a x, l (adv a x) = l x) ∧
      (∀ x, |l x| ≤ 50000000 * g ^ 2 * (∑ j, x j ^ 2 + m ^ 3)) ∧
      ∀ φ : (Edge m → SU2) → ℝ, Measurable φ → (∀ h U, φ (act h U) = φ U) → (∀ U, U ∉ SA g A → φ U = 0) →
        ∫⁻ U, ENNReal.ofReal (φ U ^ 2) ∂hp ν (Edge m) = ∫⁻ x, ENNReal.ofReal (Tf n g A C l φ x ^ 2) ∂muN n ∧
        (∫⁻ U, ENNReal.ofReal (φ U ^ 2) ∂hp ν (Edge m) ≠ ⊤ →
          |(QW m ν g).q φ - L0 n g * ∫ s, (DD n A B).indicator (fun s => Tf n g A C l φ (fun j => s (.inl j)) * Tf n g A C l φ (fun j => s (.inr (.inl j)))
            * Real.exp (rhoW n g l s)) s ∂nuN n|
          ≤ Real.exp (-(B / 16)) * ((cb (√2 * g) / cb g) ^ Fintype.card (Edge m) * ∫ U, φ U ^ 2 ∂hp ν (Edge m))) := by
  obtain ⟨mS, C, l, Cp, ml, il, bl, main, ker⟩ := ker_int n ν hm hg hc hA hAB hB hs
  refine ⟨mS, C, l, Cp, ml, il, bl, fun φ mφ iφ zφ => ?_⟩
  have mA : MeasurableSet {x | Qx n x ≤ A} := measurableSet_le (measurable_Qx n) measurable_const
  have mf := measurable_Tf (g := g) (A := A) (C := C) n ml mφ
  have mφ2 : Measurable fun U => ENNReal.ofReal (φ U ^ 2) := (mφ.pow_const 2).ennreal_ofReal
  have z := zO_pos n
  have norm : ∫⁻ U, ENNReal.ofReal (φ U ^ 2) ∂hp ν (Edge m) = ∫⁻ x, ENNReal.ofReal (Tf n g A C l φ x ^ 2) ∂muN n := by
    rw [← set_full mS fun U hU => by rw [zφ U hU]; simp, main _ mφ2 fun h U => by rw [iφ]]
    have k := lint_muN n (F := fun x => ENNReal.ofReal (Tf n g A C l φ x ^ 2)) (mf.pow_const 2).ennreal_ofReal
    rw [← ENNReal.mul_right_inj (zO_ne n).1 (zO_ne n).2, ← k, ← lintegral_indicator mA, ← lintegral_const_mul' _ _ (zO_ne n).2]
    refine lintegral_congr fun x => ?_
    by_cases hx : Qx n x ≤ A
    · rw [Set.indicator_of_mem (show x ∈ {x | Qx n x ≤ A} from hx)]
      have o := Om_pos n x
      unfold Tf
      rw [if_pos hx, ← ENNReal.ofReal_toReal (zO_ne n).2, ENNReal.toReal_ofReal z.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt z.le, Real.sq_sqrt (by positivity)]
      field_simp
    · rw [Set.indicator_of_notMem (show x ∉ {x | Qx n x ≤ A} from hx)]
      unfold Tf; rw [if_neg hx]; simp
  refine ⟨norm, fun fin => ?_⟩
  have H := haar_right ν
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = (∫⁻ x, kH g x ∂ν) ^ Fintype.card (Edge m) * ∫⁻ U, ENNReal.ofReal (φ U ^ 2) ∂hp ν (Edge m) := ⟨_, rfl⟩
  have r0t : r0 ≠ ⊤ := by
    rw [hr0, int_kH ν hg hc]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) fin
  have K := KH_le (g := g) ν mφ
  rw [← hr0] at K
  have mk := measurable_ker (m := m) g
  have mpp : ∀ e : ℝ, Measurable fun q : (Edge m → SU2) × (Edge m → SU2) => ENNReal.ofReal (e * (φ q.1 * φ q.2)) := fun e =>
    (((mφ.comp measurable_fst).mul (mφ.comp measurable_snd)).const_mul e).ennreal_ofReal
  obtain ⟨F, hF⟩ : ∃ F : S3p m → ℝ, F = (DD n A B).indicator (fun s => Tf n g A C l φ (fun j => s (.inl j)) * Tf n g A C l φ (fun j => s (.inr (.inl j)))
            * Real.exp (rhoW n g l s)) := ⟨_, rfl⟩
  have mF : Measurable F := by
    rw [hF]
    exact (((mf.comp (by fun_prop)).mul (mf.comp (by fun_prop))).mul (measurable_rhoW n ml).exp).indicator (measurableSet_DD n)
  -- both signs
  have sgn : ∀ e : ℝ, |e| = 1 → ∃ R : ℝ≥0∞, R ≤ ENNReal.ofReal (Real.exp (-(B / 16))) * r0 ∧
      ∫⁻ U, ∫⁻ V, ENNReal.ofReal (e * (φ U * φ V)) * P4.ker (kS g) (wS g) U V ∂hp ν (Edge m) ∂hp ν (Edge m) = ∫⁻ s, ENNReal.ofReal (e * (L0 n g * F s)) ∂nuN n + R := fun e he => by
    obtain ⟨R, hR, eq⟩ := ker (fun U V => ENNReal.ofReal (e * (φ U * φ V))) (mpp e) (fun h U V => by rw [iφ]) (fun h U V => by rw [iφ])
    have full : ∀ K : (Edge m → SU2) → (Edge m → SU2) → ℝ≥0∞, ∫⁻ U in SA g A, ∫⁻ V in SA g A, ENNReal.ofReal (e * (φ U * φ V)) * K U V ∂hp ν (Edge m) ∂hp ν (Edge m)
        = ∫⁻ U, ∫⁻ V, ENNReal.ofReal (e * (φ U * φ V)) * K U V ∂hp ν (Edge m) ∂hp ν (Edge m) := fun K => by
      rw [set_full mS fun U hU => by rw [zφ U hU]; simp]
      exact lintegral_congr fun U => set_full mS fun V hV => by rw [zφ V hV]; simp
    rw [full (KH g)] at hR
    rw [full (P4.ker (kS g) (wS g))] at eq
    refine ⟨R, hR.trans (mul_le_mul_right (le_trans (lintegral_mono fun U => lintegral_mono fun V => ?_) K) _), ?_⟩
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)) _
      rw [abs_mul, he, one_mul]
    · rw [eq]
      congr 1
      obtain ⟨G, hG⟩ : ∃ G : S3p m → ℝ≥0∞, G = fun s => ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s) *
          ENNReal.ofReal (e * ((jg g / cb g) ^ Fintype.card (Edge m) / (zO n).toReal * (Tf n g A C l φ (fun j => s (.inl j)) * Tf n g A C l φ (fun j => s (.inr (.inl j))) * Real.exp (rhoW n g l s)))) := ⟨_, rfl⟩
      have mG : Measurable G := by
        rw [hG]
        exact (measurable_nuW _ _).ennreal_ofReal.mul (((((mf.comp (by fun_prop)).mul (mf.comp (by fun_prop))).mul (measurable_rhoW n ml).exp).const_mul _).const_mul e).ennreal_ofReal
      have mBB : MeasurableSet {y : TY m | ∑ t, y t ^ 2 ≤ B} := measurableSet_le (by fun_prop) measurable_const
      have s1 : ∀ x ∈ {x | Qx n x ≤ A}, ∀ x' ∈ {x | Qx n x ≤ A}, ∀ y ∈ {y : TY m | ∑ t, y t ^ 2 ≤ B},
          {s : S3p m | Nl s ≤ 8 * B}.indicator (fun s => ENNReal.ofReal (e * (φ (sX n g fun j => s (.inl j)) * φ (sX n g fun j => s (.inr (.inl j))))) *
                ENNReal.ofReal (√(C * Real.exp (l fun j => s (.inl j))) * √(C * Real.exp (l fun j => s (.inr (.inl j)))) *
                ((jg g / cb g) ^ Fintype.card (Edge m) * Real.exp (rhoW n g l s - N3 n s / 2)))) (tri x x' y)
            = {s : S3p m | Nl s ≤ 8 * B}.indicator G (tri x x' y) := fun x hx x' hx' y hy => by
        by_cases hn : Nl (tri x x' y) ≤ 8 * B
        · rw [Set.indicator_of_mem (show tri x x' y ∈ {s : S3p m | Nl s ≤ 8 * B} from hn), Set.indicator_of_mem (show tri x x' y ∈ {s : S3p m | Nl s ≤ 8 * B} from hn), hG]
          exact pt_form n hc hg e hx hx'
        · rw [Set.indicator_of_notMem (show tri x x' y ∉ {s : S3p m | Nl s ≤ 8 * B} from hn), Set.indicator_of_notMem (show tri x x' y ∉ {s : S3p m | Nl s ≤ 8 * B} from hn)]
      rw [setLIntegral_congr_fun mA fun x hx => setLIntegral_congr_fun mA fun x' hx' => setLIntegral_congr_fun mBB fun y hy => s1 x hx x' hx' y hy, lint_cut n mG]
      have s2 : ∀ s, (DD n A B).indicator G s = ENNReal.ofReal (nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s) *
          ENNReal.ofReal (e * ((jg g / cb g) ^ Fintype.card (Edge m) / (zO n).toReal * F s)) := fun s => by
        by_cases h : s ∈ DD n A B
        · rw [Set.indicator_of_mem h, hF, Set.indicator_of_mem h, hG]
        · rw [Set.indicator_of_notMem h, hF, Set.indicator_of_notMem h]; simp
      have mE : Measurable fun s => ENNReal.ofReal (e * ((jg g / cb g) ^ Fintype.card (Edge m) / (zO n).toReal * F s)) := ((mF.const_mul _).const_mul e).ennreal_ofReal
      simp only [s2]
      rw [lint_nuN n mE, ← lintegral_const_mul' _ _ (zN_ne n).2]
      refine lintegral_congr fun s => ?_
      rw [← ENNReal.ofReal_toReal (zN_ne n).2, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1; unfold L0; ring
  have bdd : ∀ e : ℝ, |e| = 1 → ∫⁻ U, ∫⁻ V, ENNReal.ofReal (e * (φ U * φ V)) * P4.ker (kS g) (wS g) U V ∂hp ν (Edge m) ∂hp ν (Edge m) ≠ ⊤ := fun e he => by
    refine ne_top_of_le_ne_top r0t (le_trans (lintegral_mono fun U => lintegral_mono fun V => ?_) K)
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)) (ker_le_KH hc hg U V)
    rw [abs_mul, he, one_mul]
  have mkR : Measurable fun q : (Edge m → SU2) × (Edge m → SU2) => φ q.1 * kR g q.1 q.2 * φ q.2 :=
    ((mφ.comp measurable_fst).mul (cont_kR hc).measurable).mul (mφ.comp measurable_snd)
  have iter : ∀ e : ℝ, ∫⁻ q, ENNReal.ofReal (e * (φ q.1 * kR g q.1 q.2 * φ q.2)) ∂(hp ν (Edge m)).prod (hp ν (Edge m))
      = ∫⁻ U, ∫⁻ V, ENNReal.ofReal (e * (φ U * φ V)) * P4.ker (kS g) (wS g) U V ∂hp ν (Edge m) ∂hp ν (Edge m) := fun e => by
    have mm : Measurable fun q : (Edge m → SU2) × (Edge m → SU2) => ENNReal.ofReal (e * (φ q.1 * kR g q.1 q.2 * φ q.2)) := (mkR.const_mul e).ennreal_ofReal
    rw [lintegral_prod _ mm.aemeasurable]
    refine lintegral_congr fun U => lintegral_congr fun V => ?_
    rw [ker_ofReal hc, ← ENNReal.ofReal_mul' (kR_pos hc U V).le]
    congr 1; ring
  obtain ⟨R1, hR1, e1⟩ := sgn 1 abs_one
  obtain ⟨R2, hR2, e2⟩ := sgn (-1) (by simp)
  have b1 := bdd 1 abs_one
  have b2 := bdd (-1) (by simp)
  have p1 := iter 1; have p2 := iter (-1)
  have t1 : ∫⁻ s, ENNReal.ofReal (1 * (L0 n g * F s)) ∂nuN n ≠ ⊤ := ne_top_of_le_ne_top b1 (by rw [e1]; exact le_self_add)
  have t2 : ∫⁻ s, ENNReal.ofReal (-1 * (L0 n g * F s)) ∂nuN n ≠ ⊤ := ne_top_of_le_ne_top b2 (by rw [e2]; exact le_self_add)
  rw [← p1] at b1 e1
  rw [← p2] at b2 e2
  simp only [one_mul, neg_one_mul] at b1 b2 e1 e2 t1 t2
  have I1 := (int_parts mkR b1 b2).2
  have I2 := (int_parts (mF.const_mul (L0 n g)) t1 t2).2
  rw [QW_q, I1, e1, e2, ← hF, ← integral_const_mul, I2]
  have rt : ENNReal.ofReal (Real.exp (-(B / 16))) * r0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top r0t
  refine (diff_le rt hR1 hR2 t1 t2).trans (le_of_eq ?_)
  have cc : 0 ≤ cb (√2 * g) / cb g := by
    have : 0 < cb (√2 * g) := cb_pos ν (by positivity)
    positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hr0, ENNReal.toReal_mul, int_kH ν hg hc, ENNReal.toReal_pow, ENNReal.toReal_ofReal cc,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun U => sq_nonneg _) (mφ.pow_const 2).aestronglyMeasurable]

end P4
