import P4Uniform.Probe
import P4Uniform.Curl3b

/-!
# The lowest spatial modes

`IsLow m a` says that `a` is the coefficient vector of `√(2 p_*)` times a real unit direction of the lowest
spatial eigenspace: in chord coordinates `z = Σ^{1/2} x`, the stiffness is `FᵀF` and the covariance is `Σ`.
`lowMode_isLow` gives such vectors by an explicit formula. `modes_of_low` completes any of them to normal
coordinates.
-/

open Finset Matrix

namespace P4

variable {m : ℕ}

/-- The lowest stiffness `μ_* = 2 s₁²`. -/
noncomputable def muStar (m : ℕ) : ℝ := 2 * s1sq m

/-- `p_* = √(μ_* + μ_*²/4)`. -/
noncomputable def pStar (m : ℕ) : ℝ := √(muStar m + muStar m ^ 2 / 4)

/-- `a = √(2p_*) Σ^{-1/2} e` with `e` a unit eigenvector of `Σ^{1/2} FᵀF Σ^{1/2}` for `μ_*`. -/
def IsLow (m : ℕ) (a : Chord m → ℝ) : Prop :=
  (Fr m)ᵀ *ᵥ (Fr m *ᵥ (Sg m *ᵥ a)) = muStar m • a ∧ a ⬝ᵥ (Sg m *ᵥ a) = 2 * pStar m

/-- The three-dimensional space of low fields on the edges. -/
noncomputable def lowF (m : ℕ) (t : Fin 3 → ℝ) (e : Edge m) : ℝ :=
  t 0 * lowU m e + t 1 * lowV m e + t 2 * lowW m e

/-- The explicit coefficients: a low field restricted to the chords and normalized on the edges. -/
noncomputable def lowMode (m : ℕ) (t : Fin 3 → ℝ) (e : Chord m) : ℝ :=
  √(2 * pStar m) / √(∑ e, lowF m t e ^ 2) * lowF m t e.1

theorem muStar_pos (hm : 1 ≤ m) : 0 < muStar m := mul_pos two_pos (s1sq_pos hm)

theorem pStar_pos (hm : 1 ≤ m) : 0 < pStar m := by
  have := muStar_pos hm; unfold pStar; positivity

theorem qq_rr {μ : ℝ} (h : 0 < μ) : qq (rr μ) = √(2 * √(μ + μ ^ 2 / 4)) := by
  unfold qq; congr 1
  have e := rr_eq h.le
  have r0 := rr_pos μ
  have r1 := rr_lt_one h
  have i : (rr μ)⁻¹ * rr μ = 1 := inv_mul_cancel₀ r0.ne'
  have d : 0 ≤ (rr μ)⁻¹ - rr μ := by have := (one_lt_inv₀ r0).2 r1; linarith
  have : μ + μ ^ 2 / 4 = (((rr μ)⁻¹ - rr μ) / 2) ^ 2 := by
    obtain ⟨s, hs⟩ : ∃ s, s = rr μ := ⟨_, rfl⟩
    rw [← hs] at e i ⊢
    rw [← e]; linear_combination (1 : ℝ) * i
  rw [this, Real.sqrt_sq (by linarith)]; ring

/-- A reflection taking a coordinate vector to a given unit vector. -/
theorem rotate {W : Type*} [Fintype W] [DecidableEq W] (v : W → ℝ) (hv : v ⬝ᵥ v = 1) (i0 : W) (P : W → Prop)
    (hP : P i0) (hs : ∀ c, ¬ P c → v c = 0) : ∃ O : Matrix W W ℝ, Oᵀ = O ∧ O * O = 1 ∧ (∀ c, O i0 c = v c) ∧
      ∀ x c, ¬ P c → (O *ᵥ x) c = x c := by
  obtain ⟨w, hw⟩ : ∃ w : W → ℝ, w = Pi.single i0 1 - v := ⟨_, rfl⟩
  have w0 : w i0 = 1 - v i0 := by rw [hw]; simp
  have ww : w ⬝ᵥ w = 2 * w i0 := by
    rw [w0, hw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hv]
    simp; ring
  have kk : 2 / (w ⬝ᵥ w) * (2 / (w ⬝ᵥ w)) * (w ⬝ᵥ w) = 2 * (2 / (w ⬝ᵥ w)) := by
    by_cases h : w ⬝ᵥ w = 0
    · rw [h]; simp
    · field_simp
  have tw : (vecMulVec w w)ᵀ = vecMulVec w w := by ext i j; simp [vecMulVec_apply, mul_comm]
  have sq : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
    ext i j
    simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w, ?_, ?_, fun c => ?_, fun x c hc => ?_⟩
  · rw [transpose_sub, transpose_one, transpose_smul, tw]
  · rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_mul_smul_comm, sq,
      smul_smul, kk, mul_smul, two_smul]
    abel
  · have wc : w c = (1 : Matrix W W ℝ) i0 c - v c := by
      rw [hw, Pi.sub_apply, Pi.single_apply, one_apply]; simp only [eq_comm]
    rw [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    by_cases h : w ⬝ᵥ w = 0
    · have : w = 0 := dotProduct_self_eq_zero.1 h
      rw [this] at wc ⊢; simp at wc ⊢; linarith
    · have : 2 / (w ⬝ᵥ w) * (w i0 * w c) = w c := by
        have : w i0 ≠ 0 := fun h' => h (by rw [ww, h', mul_zero])
        rw [ww]; field_simp
      rw [this, wc]; ring
  · have : w c = 0 := by
      rw [hw, Pi.sub_apply, hs c hc, Pi.single_apply, if_neg (fun h : c = i0 => hc (by rw [h]; exact hP)), sub_zero]
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply]
    have z : (vecMulVec w w *ᵥ x) c = 0 := by
      simp [mulVec, dotProduct, vecMulVec_apply, this]
    rw [z]; simp

theorem dot_Sg {A : Matrix (Chord m) (Chord m) ℝ} (h : A * Aᵀ = Sg m) (y : Chord m → ℝ) :
    (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (Sg m *ᵥ y) := by
  rw [← h, ← mulVec_mulVec, dotProduct_mulVec y, ← mulVec_transpose]

/-- A vector with the lowest energy has no component on the higher modes. -/
theorem low_supp {W : Type*} [Fintype W] {μ x : W → ℝ} {s : ℝ} (lo : ∀ c, s ≤ μ c)
    (h : ∑ c, μ c * x c ^ 2 = s * ∑ c, x c ^ 2) (c : W) (hc : μ c ≠ s) : x c = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => μ i * x i ^ 2 - s * x i ^ 2) (fun i _ => by
      have := lo i; rw [← sub_mul]; exact mul_nonneg (by linarith) (sq_nonneg _))).1
    (by rw [sum_sub_distrib, h, ← mul_sum, sub_self]) c (mem_univ c)
  rw [← sub_mul] at hz
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 hc))

/-- **Any low direction is the first normal mode of suitable normal coordinates.** -/
theorem modes_of_low (hm : 1 ≤ m) {a : Chord m → ℝ} (ha : IsLow m a) : ∃ (n : NC m) (i : Fin 3 → Chord m),
    (∀ c, 2 * s1sq m ≤ n.μ c) ∧ Function.Injective i ∧ (∀ b, n.μ (i b) = 2 * s1sq m)
      ∧ (∀ c, c ∉ Set.range i → 3 * s1sq m ≤ n.μ c) ∧ n.co (i 0) = a := by
  obtain ⟨A, μ, i, n1, n2, n3, n4, n5, n6⟩ := normal_modes3 hm
  obtain ⟨a1, a2⟩ := ha
  have pp := pStar_pos hm
  have hdet : IsUnit A.det := by
    have := (Sg_posDef (m := m)).det_pos
    rw [← n1, det_mul, det_transpose] at this
    exact isUnit_iff_ne_zero.2 fun h => by simp [h] at this
  obtain ⟨q, hq⟩ : ∃ q, q = √(2 * pStar m) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qq2 : q * q = 2 * pStar m := by rw [hq]; exact Real.mul_self_sqrt (by positivity)
  have nn : (Aᵀ *ᵥ a) ⬝ᵥ (Aᵀ *ᵥ a) = q * q := by rw [dot_Sg n1, a2, qq2]
  have en : ∑ c, μ c * (Aᵀ *ᵥ a) c ^ 2 = 2 * s1sq m * ∑ c, (Aᵀ *ᵥ a) c ^ 2 := by
    rw [← n2, mulVec_mulVec a A, n1]
    have h1 : ∑ f, (Fr m *ᵥ (Sg m *ᵥ a)) f ^ 2 = (Fr m *ᵥ (Sg m *ᵥ a)) ⬝ᵥ (Fr m *ᵥ (Sg m *ᵥ a)) :=
      sum_congr rfl fun _ _ => sq _
    have h2 : ∑ c, (Aᵀ *ᵥ a) c ^ 2 = (Aᵀ *ᵥ a) ⬝ᵥ (Aᵀ *ᵥ a) := sum_congr rfl fun _ _ => sq _
    rw [h1, h2, dot_Sg n1, dotProduct_mulVec, ← mulVec_transpose, a1, smul_dotProduct]; rfl
  obtain ⟨v, hv⟩ : ∃ v, v = q⁻¹ • (Aᵀ *ᵥ a) := ⟨_, rfl⟩
  have v1 : v ⬝ᵥ v = 1 := by
    rw [hv, smul_dotProduct, dotProduct_smul, nn, smul_eq_mul, smul_eq_mul]; field_simp
  obtain ⟨O, o1, o2, o3, o4⟩ := rotate v v1 (i 0) (fun c => μ c = 2 * s1sq m) (n5 0) (fun c hc => by
    rw [hv, Pi.smul_apply, low_supp n3 en c hc, smul_zero])
  have iso : ∀ x, ∑ c, (O *ᵥ x) c ^ 2 = ∑ c, x c ^ 2 := fun x => by
    have : (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = x ⬝ᵥ x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, o1, mulVec_mulVec, o2, one_mulVec]
    simpa only [dotProduct, ← sq] using this
  have hμ : ∀ x, ∑ c, μ c * (O *ᵥ x) c ^ 2 = ∑ c, μ c * x c ^ 2 := fun x => by
    have h : ∀ y : Chord m → ℝ, ∑ c, μ c * y c ^ 2
        = ∑ c, (μ c - 2 * s1sq m) * y c ^ 2 + 2 * s1sq m * ∑ c, y c ^ 2 := fun y => by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [h, h x, iso]; congr 1
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : μ c = 2 * s1sq m
    · rw [hc, sub_self, zero_mul, zero_mul]
    · rw [o4 x c hc]
  refine ⟨⟨A * O, μ, ?_, fun x => ?_, fun c => lt_of_lt_of_le (muStar_pos hm) (n3 c)⟩, i, n3, n4, n5, n6, ?_⟩
  · rw [transpose_mul, o1, Matrix.mul_assoc, ← Matrix.mul_assoc O, o2, Matrix.one_mul, n1]
  · rw [← mulVec_mulVec, n2, hμ]
  · funext e
    unfold NC.co
    change qq (rr (μ (i 0))) * (A * O)⁻¹ (i 0) e = a e
    have hO : O⁻¹ = O := inv_eq_left_inv o2
    have hq' : qq (rr (μ (i 0))) = q := by rw [n5, hq]; exact qq_rr (muStar_pos hm)
    have h1 : ((A * O)⁻¹) (i 0) e = (v ᵥ* A⁻¹) e := by
      rw [Matrix.mul_inv_rev, hO, mul_apply]; exact sum_congr rfl fun c _ => by rw [o3]
    have h2 : v ᵥ* A⁻¹ = q⁻¹ • a := by
      rw [hv, smul_vecMul, mulVec_transpose, vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one]
    rw [hq', h1, h2, Pi.smul_apply, smul_eq_mul]; field_simp

/-! ### The explicit low modes -/

theorem lowF_sq (t : Fin 3 → ℝ) : ∑ e, lowF m t e ^ 2
    = t 0 ^ 2 * ∑ e, lowU m e ^ 2 + t 1 ^ 2 * ∑ e, lowV m e ^ 2 + t 2 ^ 2 * ∑ e, lowW m e ^ 2 := by
  have h : ∑ e, lowF m t e ^ 2 = t 0 ^ 2 * ∑ e, lowU m e ^ 2 + t 1 ^ 2 * ∑ e, lowV m e ^ 2
      + t 2 ^ 2 * ∑ e, lowW m e ^ 2 + 2 * t 0 * t 1 * ∑ e, lowU m e * lowV m e
      + 2 * t 0 * t 2 * ∑ e, lowU m e * lowW m e + 2 * t 1 * t 2 * ∑ e, lowV m e * lowW m e := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold lowF; ring
  rw [h, low_UV, low_UW, low_VW]; ring

theorem lowF_pos (hm : 1 ≤ m) {t : Fin 3 → ℝ} (ht : t ≠ 0) : 0 < ∑ e, lowF m t e ^ 2 := by
  have a := lowU_ne hm
  have b := lowV_ne hm
  have c := lowW_ne hm
  rw [lowF_sq]
  have : t 0 ≠ 0 ∨ t 1 ≠ 0 ∨ t 2 ≠ 0 := by
    by_contra h; push Not at h
    exact ht (funext fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
  rcases this with h | h | h <;> positivity

theorem Br_mode {t : Fin 3 → ℝ} : ∃ y : Fin 3 → Chord m → ℝ, lowU m = (Br m)ᵀ *ᵥ y 0 ∧ lowV m = (Br m)ᵀ *ᵥ y 1
    ∧ lowW m = (Br m)ᵀ *ᵥ y 2 ∧ lowF m t = (Br m)ᵀ *ᵥ fun e => lowF m t e.1 := by
  have back : ∀ u : Edge m → ℝ, (∀ v, dvg u v = 0) → u = (Br m)ᵀ *ᵥ fun e => u e.1 := by
    intro u hu
    have hN := Nr_of_dvg hu
    have hJ : (Jr m)ᵀ *ᵥ u = fun e : Chord m => u e.1 := by
      funext e; simp [mulVec, dotProduct, Jr, Jz]
    have : ((Br m)ᵀ * (Jr m)ᵀ + (Tr m)ᵀ * (Nr m)ᵀ) *ᵥ u = u := by
      rw [← transpose_mul, ← transpose_mul, ← transpose_add, JrBr, transpose_one, one_mulVec]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hN, mulVec_zero, add_zero, hJ] at this
    exact this.symm
  have u := back _ (lowU_dvg (m := m))
  have v := back _ (lowV_dvg (m := m))
  have w := back _ (lowW_dvg (m := m))
  refine ⟨![_, _, _], u, v, w, ?_⟩
  have e1 : lowF m t = t 0 • lowU m + t 1 • lowV m + t 2 • lowW m := rfl
  have e2 : (fun e : Chord m => lowF m t e.1) = t 0 • (fun e => lowU m e.1) + t 1 • (fun e => lowV m e.1)
      + t 2 • fun e => lowW m e.1 := rfl
  rw [e2, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, ← u, ← v, ← w, e1]

/-- The explicit coefficients are a normalized direction of the lowest eigenspace. -/
theorem lowMode_isLow (hm : 1 ≤ m) {t : Fin 3 → ℝ} (ht : t ≠ 0) : IsLow m (lowMode m t) := by
  obtain ⟨A, μ, i, n1, n2, n3, n4, n5, n6⟩ := normal_modes3 hm
  obtain ⟨y, hU, hV, hW, hF⟩ := Br_mode (m := m) (t := t)
  have hdet : IsUnit A.det := by
    have := (Sg_posDef (m := m)).det_pos
    rw [← n1, det_mul, det_transpose] at this
    exact isUnit_iff_ne_zero.2 fun h => by simp [h] at this
  have hAt : IsUnit (Aᵀ).det := by rwa [det_transpose]
  have sb : ∀ y, Sg m *ᵥ y = Br m *ᵥ ((Br m)ᵀ *ᵥ y) := fun y => by rw [mulVec_mulVec]; rfl
  have nB : ∀ y, y ⬝ᵥ (Sg m *ᵥ y) = ∑ e, ((Br m)ᵀ *ᵥ y) e ^ 2 := fun y => by
    rw [sb, dotProduct_mulVec y, ← mulVec_transpose]; exact sum_congr rfl fun _ _ => (sq _).symm
  -- low vectors live on the low modes
  have supp : ∀ y, ∑ f, curl ((Br m)ᵀ *ᵥ y) f ^ 2 = 2 * s1sq m * ∑ e, ((Br m)ᵀ *ᵥ y) e ^ 2 →
      ∀ c, μ c ≠ 2 * s1sq m → (Aᵀ *ᵥ y) c = 0 := fun y h => low_supp n3 (by
    have e : ∑ c, (Aᵀ *ᵥ y) c ^ 2 = (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) := sum_congr rfl fun _ _ => sq _
    rw [e, dot_Sg n1, nB, ← h, ← n2, mulVec_mulVec y A, n1, sb]; simp only [Fr_Br])
  obtain ⟨z, hz⟩ : ∃ z : Chord m → ℝ, z = fun e => lowF m t e.1 := ⟨_, rfl⟩
  rw [← hz] at hF
  have yz : z = t 0 • y 0 + t 1 • y 1 + t 2 • y 2 := by
    have inj : ∀ p p' : Chord m → ℝ, (Br m)ᵀ *ᵥ p = (Br m)ᵀ *ᵥ p' → p = p' := fun p p' h => by
      have := congrArg (fun q => (Jr m)ᵀ *ᵥ q) h
      simpa only [mulVec_mulVec, ← transpose_mul, Br_J, transpose_one, one_mulVec] using this
    refine inj _ _ ?_
    rw [← hF, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, ← hU, ← hV, ← hW]; rfl
  have zs : ∀ c, μ c * (Aᵀ *ᵥ z) c = 2 * s1sq m * (Aᵀ *ᵥ z) c := fun c => by
    by_cases hc : μ c = 2 * s1sq m
    · rw [hc]
    · have a := supp (y 0) (by rw [← hU]; exact lowU_curl m) c hc
      have b := supp (y 1) (by rw [← hV]; exact lowV_curl m) c hc
      have d := supp (y 2) (by rw [← hW]; exact lowW_curl m) c hc
      have : (Aᵀ *ᵥ z) c = 0 := by
        rw [yz, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul]
        simp [a, b, d]
      rw [this, mul_zero, mul_zero]
  -- polarization of the curl form
  have pol : ∀ p x : Chord m → ℝ, (Fr m *ᵥ (A *ᵥ p)) ⬝ᵥ (Fr m *ᵥ (A *ᵥ x)) = ∑ c, μ c * (p c * x c) := by
    intro p x
    have h1 := n2 (p + x)
    have h2 := n2 (p - x)
    have l : ∀ f, (Fr m *ᵥ (A *ᵥ (p + x))) f = (Fr m *ᵥ (A *ᵥ p)) f + (Fr m *ᵥ (A *ᵥ x)) f := fun f => by
      rw [mulVec_add, mulVec_add]; rfl
    have l' : ∀ f, (Fr m *ᵥ (A *ᵥ (p - x))) f = (Fr m *ᵥ (A *ᵥ p)) f - (Fr m *ᵥ (A *ᵥ x)) f := fun f => by
      rw [mulVec_sub, mulVec_sub]; rfl
    simp only [l, Pi.add_apply] at h1
    simp only [l', Pi.sub_apply] at h2
    have h3 : 4 * ∑ f, (Fr m *ᵥ (A *ᵥ p)) f * (Fr m *ᵥ (A *ᵥ x)) f = 4 * ∑ c, μ c * (p c * x c) := by
      have a : 4 * ∑ f, (Fr m *ᵥ (A *ᵥ p)) f * (Fr m *ᵥ (A *ᵥ x)) f
          = ∑ f, ((Fr m *ᵥ (A *ᵥ p)) f + (Fr m *ᵥ (A *ᵥ x)) f) ^ 2
            - ∑ f, ((Fr m *ᵥ (A *ᵥ p)) f - (Fr m *ᵥ (A *ᵥ x)) f) ^ 2 := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [a, h1, h2, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    exact mul_left_cancel₀ four_ne_zero h3
  have key : (Fr m)ᵀ *ᵥ (Fr m *ᵥ (Sg m *ᵥ z)) = muStar m • z := by
    have hA : Aᵀ *ᵥ ((Fr m)ᵀ *ᵥ (Fr m *ᵥ (Sg m *ᵥ z))) = Aᵀ *ᵥ (muStar m • z) := by
      refine dotProduct_eq _ _ fun x => ?_
      rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_transpose, ← dotProduct_mulVec, ← n1, ← mulVec_mulVec,
        pol, mulVec_smul, smul_dotProduct, smul_eq_mul, dotProduct, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [← mul_assoc, zs]; unfold muStar; ring
    have := congrArg (fun q => (Aᵀ)⁻¹ *ᵥ q) hA
    simpa only [mulVec_mulVec, nonsing_inv_mul_cancel_left _ _ hAt, nonsing_inv_mul _ hAt, one_mulVec] using this
  have pz := lowF_pos hm ht
  have e : lowMode m t = (√(2 * pStar m) / √(∑ e, lowF m t e ^ 2)) • z := by rw [hz]; rfl
  refine ⟨?_, ?_⟩
  · rw [e, mulVec_smul, mulVec_smul, mulVec_smul, key, smul_comm]
  · rw [e, mulVec_smul, smul_dotProduct, dotProduct_smul, nB, ← hF, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      div_mul_div_comm, Real.mul_self_sqrt (by have := pStar_pos hm; positivity), Real.mul_self_sqrt pz.le]
    field_simp

end P4
