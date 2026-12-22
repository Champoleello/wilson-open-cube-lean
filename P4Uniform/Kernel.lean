import P4Uniform.Fibre
import P4Uniform.Gap

/-!
# The Gaussian kernel in closed form

The integral of the joint Gaussian kernel over the vertex variables is the kernel `K_G` of the
manuscript, with `Σ = B Bᵀ` and `B` the chord part in the decomposition `u = J w + ∇ t`.
-/

open MeasureTheory ENNReal Finset Matrix
open scoped Kronecker

namespace P4

variable {m : ℕ}

instance decEdge : DecidableEq (Edge m) := inferInstance
instance decEdge3 : DecidableEq (Edge m × Fin 3) :=
  @instDecidableEqProd _ _ decEdge inferInstance

noncomputable instance : DecidableEq (Chord m) := Classical.decEq _

theorem cast_mul' {A B C : Type*} [Fintype B] (M : Matrix A B ℤ) (M' : Matrix B C ℤ) :
    (M * M').map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * M'.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

/-! ### The chord and vertex matrices over the integers -/

/-- Extension by zero on the tree. -/
def Jz (m : ℕ) : Matrix (Edge m) (Chord m) ℤ := fun e c => if e = c.1 then 1 else 0

/-- Gradient of a vertex function vanishing at the root, `(∇ t)(uv) = t_u - t_v`. -/
def Nz (m : ℕ) : Matrix (Edge m) (NonRoot m) ℤ :=
  fun e v => (if src e = v.1 then 1 else 0) - (if tgt e = v.1 then 1 else 0)

theorem Jz_mulVec (w : Chord m → ℤ) (e : Edge m) :
    (Jz m *ᵥ w) e = Multiplicative.toAdd (ext (fun c => Multiplicative.ofAdd (w c)) e) := by
  unfold Jz Matrix.mulVec dotProduct ext
  by_cases h : IsTree e
  · have : ∀ c : Chord m, e ≠ c.1 := fun c h' => c.2 (h' ▸ h)
    simp [this, h]
  · simp only [h, not_false_eq_true, dite_true, toAdd_ofAdd]
    rw [sum_eq_single (⟨e, h⟩ : Chord m)]
    · simp
    · intro b _ hb
      rw [if_neg fun h' => hb (Subtype.ext h'.symm), zero_mul]
    · simp

theorem ind_sum (t : NonRoot m → ℤ) (u : Vx m) :
    ∑ v : NonRoot m, (if u = v.1 then 1 else 0) * t v
      = Multiplicative.toAdd (rt (fun v => Multiplicative.ofAdd (t v)) u) := by
  unfold rt
  by_cases h : u = 0
  · have : ∀ v : NonRoot m, u ≠ v.1 := fun v h' => v.2 (h' ▸ h)
    rw [dif_neg (not_not.2 h), toAdd_one]
    exact sum_eq_zero fun v _ => by rw [if_neg (this v), zero_mul]
  · simp only [ne_eq, h, not_false_eq_true, dite_true, toAdd_ofAdd]
    rw [sum_eq_single (⟨u, h⟩ : NonRoot m)]
    · simp
    · intro b _ hb
      rw [if_neg fun h' => hb (Subtype.ext h'.symm), zero_mul]
    · simp

/-- The joint integer map is the gauge action on tree-gauge configurations, written additively. -/
theorem joint_z (w : Chord m → ℤ) (t : NonRoot m → ℤ) (e : Edge m) :
    (Jz m *ᵥ w + Nz m *ᵥ t) e = Multiplicative.toAdd
      (act (rt fun v => Multiplicative.ofAdd (t v)) (ext fun c => Multiplicative.ofAdd (w c)) e) := by
  have h : (Nz m *ᵥ t) e = Multiplicative.toAdd (rt (fun v => Multiplicative.ofAdd (t v)) (src e))
      - Multiplicative.toAdd (rt (fun v => Multiplicative.ofAdd (t v)) (tgt e)) := by
    rw [← ind_sum, ← ind_sum, ← sum_sub_distrib]
    unfold Nz Matrix.mulVec dotProduct
    exact sum_congr rfl fun v _ => by ring
  rw [Pi.add_apply, Jz_mulVec, h, act, toAdd_mul, toAdd_mul, toAdd_inv]; ring

/-- Chord part and vertex part of an edge function. -/
def hz' (u : Edge m → ℤ) : Chord m → ℤ :=
  fun c => Multiplicative.toAdd (hol (fun e => Multiplicative.ofAdd (u e)) c)
def tz (u : Edge m → ℤ) : NonRoot m → ℤ :=
  fun v => -Multiplicative.toAdd (kk (fun e => Multiplicative.ofAdd (u e)) v.1)

theorem joint_right (u : Edge m → ℤ) : Jz m *ᵥ hz' u + Nz m *ᵥ tz u = u := by
  funext e
  rw [joint_z]
  obtain ⟨U, hU⟩ : ∃ U : Edge m → Multiplicative ℤ, U = fun e => Multiplicative.ofAdd (u e) := ⟨_, rfl⟩
  have h1 : (rt fun v : NonRoot m => Multiplicative.ofAdd (tz u v)) = (kk U)⁻¹ := by
    funext v
    by_cases h : v = 0
    · subst h; simp [rt, kk_zero]
    · simp only [rt, ne_eq, h, not_false_eq_true, dite_true, tz, ofAdd_neg, ofAdd_toAdd, hU]; rfl
  have h2 : (fun c : Chord m => Multiplicative.ofAdd (hz' u c)) = hol U := by
    funext c; simp [hz', hU]
  rw [h1, h2, ← act_kk, act_act, inv_mul_cancel, hU]
  simp [act]

theorem joint_left (w : Chord m → ℤ) (t : NonRoot m → ℤ) :
    hz' (Jz m *ᵥ w + Nz m *ᵥ t) = w ∧ tz (Jz m *ᵥ w + Nz m *ᵥ t) = t := by
  obtain ⟨h, hh⟩ : ∃ h : Vx m → Multiplicative ℤ, h = rt fun v => Multiplicative.ofAdd (t v) := ⟨_, rfl⟩
  have e : (fun e => Multiplicative.ofAdd ((Jz m *ᵥ w + Nz m *ᵥ t) e))
      = act h (ext fun c => Multiplicative.ofAdd (w c)) := by
    funext e; rw [joint_z, ofAdd_toAdd, hh]
  constructor
  · funext c
    unfold hz'
    rw [e, hol_act, hol_ext]; simp
  · funext v
    unfold tz
    rw [e, kk_act, kk_ext, hh]
    have := v.2
    simp [rt, this]

theorem joint_inj {w w' : Chord m → ℤ} {t t' : NonRoot m → ℤ}
    (h : Jz m *ᵥ w + Nz m *ᵥ t = Jz m *ᵥ w' + Nz m *ᵥ t') : w = w' ∧ t = t' := by
  have a := joint_left w t
  rw [h] at a
  have b := joint_left w' t'
  exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

/-- Integer inverse matrices. -/
def Bz (m : ℕ) : Matrix (Chord m) (Edge m) ℤ := fun c e => hz' (Pi.single e 1) c
def Tz (m : ℕ) : Matrix (NonRoot m) (Edge m) ℤ := fun v e => tz (Pi.single e 1) v

theorem JB_NT : Jz m * Bz m + Nz m * Tz m = 1 := by
  ext e e'
  have h := congrFun (joint_right (Pi.single e' (1 : ℤ))) e
  rw [Pi.single_apply] at h
  rw [Matrix.one_apply]
  exact h

theorem blocks : Bz m * Jz m = 1 ∧ Bz m * Nz m = 0 ∧ Tz m * Jz m = 0 ∧ Tz m * Nz m = 1 := by
  have a : ∀ w t, Jz m *ᵥ (Bz m *ᵥ (Jz m *ᵥ w + Nz m *ᵥ t)) + Nz m *ᵥ (Tz m *ᵥ (Jz m *ᵥ w + Nz m *ᵥ t))
      = Jz m *ᵥ w + Nz m *ᵥ t := fun w t => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, JB_NT, Matrix.one_mulVec]
  have b := fun w t => joint_inj (a w t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    have := (b (Pi.single i 1) 0).1
    rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] at this
    rw [this, Matrix.one_mulVec]
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    have := (b 0 (Pi.single i 1)).1
    rw [Matrix.mulVec_zero, zero_add, Matrix.mulVec_mulVec] at this
    rw [this, Matrix.zero_mulVec]
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    have := (b (Pi.single i 1) 0).2
    rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] at this
    rw [this, Matrix.zero_mulVec]
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    have := (b 0 (Pi.single i 1)).2
    rw [Matrix.mulVec_zero, zero_add, Matrix.mulVec_mulVec] at this
    rw [this, Matrix.one_mulVec]

/-! ### Three colours, over the reals -/

/-- Real matrix acting equally on the three colours. -/
noncomputable def col3 {A B : Type*} (M : Matrix A B ℤ) : Matrix (A × Fin 3) (B × Fin 3) ℝ :=
  (M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)).map (Int.cast : ℤ → ℝ)

theorem col3_mul {A B C : Type*} [Fintype B] (M : Matrix A B ℤ) (M' : Matrix B C ℤ) :
    col3 (M * M') = col3 M * col3 M' := by
  unfold col3
  rw [← cast_mul', ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem col3_one {A : Type*} [DecidableEq A] : col3 (1 : Matrix A A ℤ) = 1 := by
  unfold col3; rw [Matrix.one_kronecker_one]; simp

theorem col3_mulVec {A B : Type*} [Fintype B] (M : Matrix A B ℤ) (y : B × Fin 3 → ℝ) (a : A)
    (c : Fin 3) : (col3 M *ᵥ y) (a, c) = ∑ b, (M a b : ℝ) * y (b, c) := by
  simp [col3, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- The joint coloured map preserves Lebesgue measure. -/
theorem mp_col3 : MeasurePreserving
    (fun q : XX m × TT m => col3 (Jz m) *ᵥ q.1 + col3 (Nz m) *ᵥ q.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := blocks (m := m)
  have hc : Fintype.card (Edge m × Fin 3) = Fintype.card ((Chord m × Fin 3) ⊕ (NonRoot m × Fin 3)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ← card_chord]; ring
  have e := Fintype.equivOfCardEq hc
  refine mp_joint e ?_
  let kz {A B : Type} (M : Matrix A B ℤ) := M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)
  let Az := (fromCols (kz (Jz m)) (kz (Nz m))).submatrix e.symm id
  let Lz := (fromRows (kz (Bz m)) (kz (Tz m))).submatrix id e.symm
  have hLA : Lz * Az = 1 := by
    rw [Matrix.submatrix_mul_equiv, Matrix.fromRows_mul_fromCols]
    simp only [kz, ← Matrix.mul_kronecker_mul, h1, h2, h3, h4, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.zero_kronecker, Matrix.fromBlocks_one, Matrix.submatrix_id_id]
  have hdet : IsUnit Az.det := by
    refine IsUnit.of_mul_eq_one Lz.det ?_
    rw [mul_comm, ← Matrix.det_mul, hLA, Matrix.det_one]
  have hmap : (fromCols (col3 (Jz m)) (col3 (Nz m))).submatrix e.symm id = Az.map (Int.cast : ℤ → ℝ) := by
    ext i j; rcases j with j | j <;> rfl
  rw [hmap, ← Int.cast_det]
  rcases Int.isUnit_iff.1 hdet with h | h <;> rw [h] <;> simp

/-! ### The kernel -/

/-- The real chord matrix `B`, with `B J = 1` and `B ∇ = 0`. -/
noncomputable def Br (m : ℕ) : Matrix (Chord m) (Edge m) ℝ := (Bz m).map (Int.cast : ℤ → ℝ)
noncomputable def Jr (m : ℕ) : Matrix (Edge m) (Chord m) ℝ := (Jz m).map (Int.cast : ℤ → ℝ)
noncomputable def Nr (m : ℕ) : Matrix (Edge m) (NonRoot m) ℝ := (Nz m).map (Int.cast : ℤ → ℝ)
noncomputable def Tr (m : ℕ) : Matrix (NonRoot m) (Edge m) ℝ := (Tz m).map (Int.cast : ℤ → ℝ)

theorem Br_J : Br m * Jr m = 1 := by
  unfold Br Jr; rw [← cast_mul', blocks.1]; simp
theorem Br_N : Br m * Nr m = 0 := by
  unfold Br Nr; rw [← cast_mul', blocks.2.1]; simp
theorem JrBr : Jr m * Br m + Nr m * Tr m = 1 := by
  unfold Br Jr Nr Tr
  rw [← cast_mul', ← cast_mul', ← Matrix.map_add _ Int.cast_add, JB_NT]; simp

/-- `B` is the only matrix with these two properties. -/
theorem Br_unique {B : Matrix (Chord m) (Edge m) ℝ} (h1 : B * Jr m = 1) (h2 : B * Nr m = 0) :
    B = Br m := by
  calc B = B * (Jr m * Br m + Nr m * Tr m) := by rw [JrBr, Matrix.mul_one]
    _ = Br m := by rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2, Matrix.one_mul,
        Matrix.zero_mul, add_zero]

/-- `Σ = B Bᵀ`. -/
noncomputable def Sg (m : ℕ) : Matrix (Chord m) (Chord m) ℝ := Br m * (Br m)ᵀ

theorem Sg_posDef : (Sg m).PosDef := by
  unfold Sg
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.mul_conjTranspose_self _ fun x y h => ?_
  have := congrArg (fun v => v ᵥ* Jr m) h
  simpa [Matrix.vecMul_vecMul, Br_J] using this

/-- The kernel `K_G` of the manuscript:
`exp(-½ Σ_c (z'-z)_c · Σ⁻¹ (z'-z)_c - ¼(‖F z‖² + ‖F z'‖²)) / ((2π)^{3d/2} (det Σ)^{3/2})`. -/
noncomputable def KG (m : ℕ) (z z' : XX m) : ℝ :=
  Real.exp (-(1 / 2) * (∑ c, (fun e => z' (e, c) - z (e, c)) ⬝ᵥ ((Sg m)⁻¹ *ᵥ fun e => z' (e, c) - z (e, c)))
      - 1 / 4 * (nF1 ((z, z', 0) : Om m) + nF2 ((z, z', 0) : Om m)))
    / ((2 * Real.pi) ^ (3 * (Fintype.card (Chord m) : ℝ) / 2) * (Sg m).det ^ (3 / 2 : ℝ))

theorem xi_mat (z z' : XX m) (t : TT m) (q : Edge m × Fin 3) :
    xi q.1 q.2 ((z, z', t) : Om m) = (col3 (Jz m) *ᵥ (z' - z) + col3 (Nz m) *ᵥ t) q := by
  obtain ⟨e, c⟩ := q
  have j : ∀ y : XX m, ∑ b, (Jz m e b : ℝ) * y (b, c) = if h : ¬ IsTree e then y (⟨e, h⟩, c) else 0 := by
    intro y
    unfold Jz
    by_cases h : IsTree e
    · have : ∀ c : Chord m, e ≠ c.1 := fun c h' => c.2 (h' ▸ h)
      simp [this, h]
    · simp only [h, not_false_eq_true, dite_true]
      rw [sum_eq_single (⟨e, h⟩ : Chord m)]
      · simp
      · intro b _ hb
        rw [if_neg fun h' => hb (Subtype.ext h'.symm)]; simp
      · simp
  have n : ∀ u : Vx m, ∑ v : NonRoot m, (if u = v.1 then (1 : ℝ) else 0) * t (v, c)
      = tt u c ((z, z', t) : Om m) := by
    intro u
    by_cases h : u = 0
    · subst h
      rw [tt_root]
      exact sum_eq_zero fun v _ => by rw [if_neg fun h' => v.2 h'.symm, zero_mul]
    · rw [tt_nonroot ⟨u, h⟩, sum_eq_single (⟨u, h⟩ : NonRoot m)]
      · simp
      · intro b _ hb
        rw [if_neg fun h' => hb (Subtype.ext h'.symm), zero_mul]
      · simp
  have nz : ∑ v, (Nz m e v : ℝ) * t (v, c)
      = tt (src e) c ((z, z', t) : Om m) - tt (tgt e) c ((z, z', t) : Om m) := by
    rw [← n, ← n, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold Nz; push_cast; ring
  rw [Pi.add_apply, col3_mulVec, col3_mulVec, j, nz, xi_eq]
  by_cases h : IsTree e
  · rw [z1_tree h, z2_tree h]; simp [h]
  · rw [z1_chord ⟨e, h⟩, z2_chord ⟨e, h⟩]; simp [h]; ring

theorem col3_Sg : col3 (Bz m) * (col3 (Bz m))ᵀ = Sg m ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have e : col3 (Bz m) = Br m ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext ⟨a, c⟩ ⟨b, c'⟩
    simp [col3, Br, Matrix.one_apply]
  rw [e, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, Matrix.transpose_one,
    Matrix.mul_one]; rfl

/-- **The integral over `t`.** The fibre integral of the joint Gaussian kernel is `K_G`. -/
theorem KG_integral (z z' : XX m) :
    ∫⁻ t : TT m, Gm m (z, z', t) = ENNReal.ofReal (KG m z z') := by
  obtain ⟨h1, h2, h3, h4⟩ := blocks (m := m)
  have hf := fibre (J := col3 (Jz m)) (N := col3 (Nz m)) (B := col3 (Bz m)) (T := col3 (Tz m))
    (by rw [← col3_mul, h1, col3_one]) (by rw [← col3_mul, h2]; ext; simp [col3])
    (by
      rw [← col3_mul, ← col3_mul, ← col3_one, ← JB_NT]
      ext; simp [col3, add_mul]) mp_col3 (z' - z)
  rw [col3_Sg, Matrix.inv_kronecker, inv_one, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin] at hf
  have hS := (Sg_posDef (m := m)).det_pos
  obtain ⟨D, hD⟩ : ∃ D, D = (Sg m).det := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = √(2 * Real.pi) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [← hD] at hf hS
  -- the quadratic form
  have quad : (z' - z) ⬝ᵥ ((Sg m)⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (z' - z)
      = ∑ c, (fun e => z' (e, c) - z (e, c)) ⬝ᵥ ((Sg m)⁻¹ *ᵥ fun e => z' (e, c) - z (e, c)) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pi.sub_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, if_true]
    exact sum_comm
  rw [quad] at hf
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ c, (fun e => z' (e, c) - z (e, c)) ⬝ᵥ
    ((Sg m)⁻¹ *ᵥ fun e => z' (e, c) - z (e, c)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = nF1 ((z, z', 0) : Om m) + nF2 ((z, z', 0) : Om m) := ⟨_, rfl⟩
  have hx : ∀ t : TT m, nxi ((z, z', t) : Om m) = sqn (col3 (Jz m) *ᵥ (z' - z) + col3 (Nz m) *ᵥ t) :=
    fun t => sum_congr rfl fun q _ => by rw [xi_mat]
  have hG : ∀ t : TT m, Gm m (z, z', t) = ENNReal.ofReal ((s ^ (3 * Fintype.card (Edge m)))⁻¹
      * Real.exp (-(1 / 4) * R))
      * ENNReal.ofReal (Real.exp (-(sqn (col3 (Jz m) *ᵥ (z' - z) + col3 (Nz m) *ᵥ t)) / 2)) := by
    intro t
    rw [Gm_eq, gauss_const, hx, ← ENNReal.ofReal_mul (by positivity), ← hs, ← pow_mul, mul_assoc,
      ← Real.exp_add]
    have : nF1 ((z, z', t) : Om m) + nF2 ((z, z', t) : Om m) = R := by rw [hR]; rfl
    rw [this]; congr 3; ring
  simp only [hG]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← hs, ← hQ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← ENNReal.ofReal_pow hs0.le,
    ← ENNReal.ofReal_pow hs0.le, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hf
  obtain ⟨c, hc⟩ : ∃ c, c = √(D ^ 3) * s ^ (Fintype.card (Chord m) * 3) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; have := Real.sqrt_pos.2 (pow_pos hS 3); positivity
  rw [← hc] at hf
  have hf' := (ENNReal.eq_div_iff (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top).2
    ((mul_comm _ _).trans hf)
  rw [hf', ← ENNReal.ofReal_div_of_pos hc0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hK : (2 * Real.pi) ^ (3 * (Fintype.card (Chord m) : ℝ) / 2) * D ^ (3 / 2 : ℝ) = c := by
    rw [hc, hs, mul_comm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast D,
      ← Real.rpow_mul hS.le, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    congr 2 <;> push_cast <;> ring
  rw [KG, ← hQ, ← hR, ← hD, hK]
  have : Real.exp (-(1 / 2) * Q - 1 / 4 * R) = Real.exp (-(1 / 4) * R) * Real.exp (-Q / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this, mul_comm (Fintype.card (Edge m)) 3]
  have := (pow_pos hs0 (3 * Fintype.card (Edge m))).ne'
  field_simp

/-! ### Formula (1) with `K_G` -/

theorem KG_nonneg (z z' : XX m) : 0 ≤ KG m z z' := by
  have := (Sg_posDef (m := m)).det_pos
  unfold KG; positivity

theorem GR_fibre (z z' : XX m) : ∫ t : TT m, GR m (z, z', t) = KG m z z' := by
  have hm : Measurable fun t : TT m => Gm m (z, z', t) :=
    measurable_Gm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [← ENNReal.toReal_ofReal (KG_nonneg z z'), ← KG_integral]
  simp only [← Gm_toReal]
  exact integral_toReal hm.aemeasurable (.of_forall fun t => by rw [Gm_eq_GR]; simp)

/-- The form of the joint kernel is the form of `K_G`. -/
theorem form_KG {f φ : XX m → ℝ≥0∞} (hf : Measurable f) (hφ : Measurable φ) :
    form (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) f φ
      = ∫⁻ z, ∫⁻ z', f z * ENNReal.ofReal (KG m z z') * φ z' := by
  have hG := measurable_Gm (m := m)
  have m1 : Measurable fun p : Om m => f p.1 * Gm m p * φ p.2.1 := by fun_prop
  unfold form
  rw [lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun z => ?_
  have m2 : Measurable fun q : XX m × TT m => f z * Gm m (z, q) * φ q.1 := m1.comp measurable_prodMk_left
  rw [lintegral_prod _ m2.aemeasurable]
  refine lintegral_congr fun z' => ?_
  have m3 : Measurable fun t : TT m => Gm m (z, z', t) :=
    hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  dsimp only
  rw [← KG_integral, ← lintegral_const_mul _ m3, ← lintegral_mul_const _ (m3.const_mul _)]

/-- The real form of the joint kernel is the form of `K_G`. -/
theorem integral_KG (hmN : 1 ≤ m) {F H : XX m → ℝ} (hF : Measurable F) (hH : Measurable H)
    (hF2 : ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1) (hH2 : ∫⁻ z, ENNReal.ofReal |H z| ^ 2 ≤ 1) :
    ∫ p : Om m, F p.1 * GR m p * H p.2.1 = ∫ z, ∫ z', F z * KG m z z' * H z' := by
  have hi := integrable_G hmN hF hH hF2 hH2
  rw [Measure.volume_eq_prod] at hi
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with z hz
  rw [Measure.volume_eq_prod] at hz ⊢
  rw [integral_prod _ hz]
  refine integral_congr_ae (.of_forall fun z' => ?_)
  dsimp only
  rw [← GR_fibre, ← integral_const_mul, ← integral_mul_const]

/-- `Λ`: the norm of the operator with kernel `K_G` on functions invariant under conjugation. -/
noncomputable def LamG (m : ℕ) : ℝ≥0∞ :=
  ⨆ (f : XX m → ℝ≥0∞) (φ : XX m → ℝ≥0∞) (_ : Test volume f) (_ : Test volume φ) (_ : Inv f)
    (_ : Inv φ), ∫⁻ z, ∫⁻ z', f z * ENNReal.ofReal (KG m z z') * φ z'

theorem LamG_eq (m : ℕ) : LamG m = opI (Gm m) := by
  unfold LamG opI
  refine iSup_congr fun f => iSup_congr fun φ => iSup_congr fun hf => iSup_congr fun hφ => ?_
  rw [form_KG hf.1 hφ.1]

/-- **Formula (1) of Theorem 1, with the kernel `K_G` of the manuscript.** Same statement as
`formula_one`, with the Gaussian operator given by `K_G`, which contains `Σ = B Bᵀ`, and `Λ` its norm on
the invariant subspace. -/
theorem formula_one_KG : ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (F H : XX m → ℝ),
    Measurable F → Measurable H → Inv F → Inv H →
    ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1 → ∫⁻ z, ENNReal.ofReal |H z| ^ 2 ≤ 1 →
    ∃ φ ψ : (Edge m → SU2) → ℝ, Measurable φ ∧ Measurable ψ ∧
      (∀ h U, φ (act h U) = φ U) ∧ (∀ h U, ψ (act h U) = ψ U) ∧
      ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1 ∧
      ∫⁻ U, ENNReal.ofReal |ψ U| ^ 2 ∂hp ν (Edge m) ≤ 1 ∧
      hatR (√β)⁻¹ φ = (chX m (√β)⁻¹).indicator F ∧ hatR (√β)⁻¹ ψ = (chX m (√β)⁻¹).indicator H ∧
      Integrable (fun q => φ q.1 * (ker (kS (√β)⁻¹) (wS (√β)⁻¹) q.1 q.2).toReal * ψ q.2)
        ((hp ν (Edge m)).prod (hp ν (Edge m))) ∧
      ‖(∫ q, φ q.1 * (ker (kS (√β)⁻¹) (wS (√β)⁻¹) q.1 q.2).toReal * ψ q.2
            ∂(hp ν (Edge m)).prod (hp ν (Edge m)))
          - ∫ z, ∫ z', F z * KG m z z' * H z'‖ₑ
        ≤ ENNReal.ofReal (C * m ^ 4 / √β
              + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)))
            * LamG m := by
  obtain ⟨C, m₀, hC, main⟩ := formula_one
  refine ⟨C, max m₀ 1, hC, ?_⟩
  intro m hm β hβ ν _ _ F H hF hH hFi hHi hF2 hH2
  have hm1 : (1 : ℝ) ≤ m := (le_max_right _ _).trans hm
  obtain ⟨φ, ψ, a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11⟩ :=
    main m ((le_max_left _ _).trans hm) β hβ ν F H hF hH hFi hHi hF2 hH2
  rw [integral_KG (by exact_mod_cast hm1) hF hH hF2 hH2, ← LamG_eq] at a11
  exact ⟨φ, ψ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩

end P4
