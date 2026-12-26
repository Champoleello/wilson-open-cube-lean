import P4Uniform.ChVol
import P4Uniform.Transport
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthonormal mode coordinates on the link fields

The transverse modes are those of version 1 (indexed by chords, same stiffness), completed by a basis of gradients.
-/

open Quaternion Finset MeasureTheory Matrix

namespace P4
variable {m : ℕ}

/-- Index of the gradient modes. -/
abbrev Tl (m : ℕ) := {e : Edge m // IsTree e}
noncomputable instance : DecidableEq (Tl m) := Classical.decEq _

theorem bl_id {u : Edge m → ℝ} (h : ∀ v, dvg u v = 0) : tl u = 0 ∧ bl u = u :=
  split_unique (t := 0) (by simp) h (by simp)

theorem bl_lin {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Edge m → ℝ) :
    (∀ v, tl (fun e => ∑ a ∈ s, c a * f a e) v = ∑ a ∈ s, c a * tl (f a) v) ∧
    ∀ e, bl (fun e => ∑ a ∈ s, c a * f a e) e = ∑ a ∈ s, c a * bl (f a) e := by
  have a : ∀ v, tl (fun e => ∑ a ∈ s, c a * f a e) v = ∑ a ∈ s, c a * tl (f a) v := fun v => by
    unfold tl; simp only [mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨a, fun e => ?_⟩
  unfold bl; rw [a, a, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Extension of orthonormal columns to a basis. -/
theorem ext_cols {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (W : Matrix ι κ ℝ) (h : Wᵀ * W = 1) (card : Fintype.card (κ ⊕ τ) = Fintype.card ι) :
    ∃ b : κ ⊕ τ → ι → ℝ, (∀ i j, ∑ e, b i e * b j e = if i = j then 1 else 0) ∧ ∀ c, b (.inl c) = fun e => W e c := by
  obtain ⟨v, hv⟩ : ∃ v : κ ⊕ τ → EuclideanSpace ℝ ι, v = Sum.elim (fun c => WithLp.toLp 2 fun e => W e c) fun _ => 0 := ⟨_, rfl⟩
  have ov : Orthonormal ℝ ((Set.range Sum.inl).restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩
    have := congrFun (congrFun h i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Set.restrict_apply, hv, Sum.elim_inl, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp only [transpose_apply] at this
    have e : (if (⟨Sum.inl i, ⟨i, rfl⟩⟩ : Set.range (Sum.inl : κ → κ ⊕ τ)) = ⟨Sum.inl j, ⟨j, rfl⟩⟩ then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      congr 1; simp
    rw [e, ← this]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨B, hB⟩ := ov.exists_orthonormalBasis_extension_of_card_eq (by rw [finrank_euclideanSpace, card])
  refine ⟨fun i => (B i).ofLp, fun i j => ?_, fun c => ?_⟩
  · have := orthonormal_iff_ite.1 B.orthonormal i j
    rw [PiLp.inner_apply] at this
    simp only [RCLike.inner_apply, conj_trivial] at this
    rw [← this]; exact sum_congr rfl fun _ _ => mul_comm _ _
  · dsimp only; rw [hB _ ⟨c, rfl⟩, hv]; rfl

theorem card_CT (m : ℕ) : Fintype.card (Chord m ⊕ Tl m) = Fintype.card (Edge m) := by
  classical
  rw [Fintype.card_sum]
  have := Fintype.card_congr (Equiv.sumCompl (IsTree (m := m)))
  rw [Fintype.card_sum] at this
  rw [← this, add_comm]

/-- The transverse modes. -/
theorem exists_cols (n : NC m) : ∃ W : Matrix (Edge m) (Chord m) ℝ, Wᵀ * W = 1 ∧ (∀ x v, dvg (W *ᵥ x) v = 0) ∧
    (∀ u : Edge m → ℝ, (∀ v, dvg u v = 0) → ∃ x, u = W *ᵥ x) ∧
    ∀ x, ∑ f, curl (W *ᵥ x) f ^ 2 = ∑ c, n.μ c * x c ^ 2 := by
  have hAt : IsUnit (n.Aᵀ).det := by rw [det_transpose]; exact isUnit_iff_ne_zero.2 n.det_ne
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Edge m) (Chord m) ℝ, W = (Br m)ᵀ * (n.Aᵀ)⁻¹ := ⟨_, rfl⟩
  have wx : ∀ x, W *ᵥ x = (Br m)ᵀ *ᵥ ((n.Aᵀ)⁻¹ *ᵥ x) := fun x => by rw [hW, mulVec_mulVec]
  have ax : ∀ x, n.Aᵀ *ᵥ ((n.Aᵀ)⁻¹ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ hAt, one_mulVec]
  have WW1 : Wᵀ * W = 1 := by
    have : Wᵀ * W = ((n.Aᵀ)⁻¹)ᵀ * (n.A * n.Aᵀ) * (n.Aᵀ)⁻¹ := by
      rw [hW, transpose_mul, transpose_transpose, n.sg]; unfold Sg; simp only [Matrix.mul_assoc]
    rw [this, ← Matrix.mul_assoc, transpose_nonsing_inv, transpose_transpose, nonsing_inv_mul _ (by rwa [det_transpose] at hAt),
      Matrix.one_mul, mul_nonsing_inv _ hAt]
  refine ⟨W, WW1, fun x => dvg_of_Nr (by
    rw [wx, mulVec_mulVec, ← transpose_mul, Br_N, transpose_zero, zero_mulVec]), fun u hu => ?_, fun x => ?_⟩
  · have hN := Nr_of_dvg hu
    refine ⟨n.Aᵀ *ᵥ ((Jr m)ᵀ *ᵥ u), ?_⟩
    rw [wx, mulVec_mulVec _ (n.Aᵀ)⁻¹, nonsing_inv_mul _ hAt, one_mulVec]
    have : ((Br m)ᵀ * (Jr m)ᵀ + (Tr m)ᵀ * (Nr m)ᵀ) *ᵥ u = u := by
      rw [← transpose_mul, ← transpose_mul, ← transpose_add, JrBr, transpose_one, one_mulVec]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hN, mulVec_zero, add_zero] at this
    exact this.symm
  · have a : n.A *ᵥ x = Br m *ᵥ (W *ᵥ x) := by
      have h1 : n.A *ᵥ x = n.A *ᵥ (n.Aᵀ *ᵥ ((n.Aᵀ)⁻¹ *ᵥ x)) := by rw [ax]
      rw [h1, mulVec_mulVec _ n.A, n.sg, wx, mulVec_mulVec _ (Br m)]; rfl
    rw [← n.curl, a]; simp only [Fr_Br]

/-- Orthonormal basis of the scalar link fields adapted to the splitting. -/
theorem exists_basis (n : NC m) : ∃ b : Chord m ⊕ Tl m → Edge m → ℝ, (∀ i j, ∑ e, b i e * b j e = if i = j then 1 else 0) ∧
    (∀ c, tl (b (.inl c)) = 0 ∧ bl (b (.inl c)) = b (.inl c)) ∧ (∀ t, bl (b (.inr t)) = 0) ∧
    ∀ x : Chord m → ℝ, ∑ f, curl (fun e => ∑ c, x c * b (.inl c) e) f ^ 2 = ∑ c, n.μ c * x c ^ 2 := by
  obtain ⟨W, w1, dv0, back, cur⟩ := exists_cols n
  obtain ⟨b, on, hb⟩ := ext_cols (τ := Tl m) W w1 (card_CT m)
  have hWx : ∀ x : Chord m → ℝ, (fun e => ∑ c, x c * b (.inl c) e) = W *ᵥ x := fun x => by
    funext e; unfold mulVec dotProduct; exact sum_congr rfl fun c _ => by rw [hb, mul_comm]
  refine ⟨b, on, fun c => bl_id fun v => ?_, fun t => ?_, fun x => ?_⟩
  · have := dv0 (Pi.single c 1) v
    rw [mulVec_single_one] at this
    rw [hb]; exact this
  · obtain ⟨u, hu⟩ : ∃ u, u = b (.inr t) := ⟨_, rfl⟩
    rw [← hu]
    obtain ⟨x, hx⟩ := back (bl u) (bl_dvg u)
    have z : ∑ e, u e * bl u e = 0 := by
      rw [hx, ← hWx]; simp only [mul_sum]; rw [sum_comm]
      refine sum_eq_zero fun c _ => ?_
      have := on (.inr t) (.inl c)
      rw [if_neg (by simp), ← hu] at this
      calc _ = x c * ∑ e, u e * b (.inl c) e := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have o := orth_grad (bl_dvg u) (tl u)
    have : ∑ e, bl u e ^ 2 = 0 := by
      have : ∀ e, u e * bl u e = bl u e ^ 2 + bl u e * (tl u (src e) - tl u (tgt e)) := fun e => by unfold bl; ring
      simp only [this, sum_add_distrib, o, add_zero] at z; exact z
    funext e
    exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg _).1 this e (mem_univ e))
  · rw [hWx]; exact cur x

noncomputable def bs (n : NC m) : Chord m ⊕ Tl m → Edge m → ℝ := (exists_basis n).choose
theorem bs_on (n : NC m) (i j) : ∑ e, bs n i e * bs n j e = if i = j then 1 else 0 := (exists_basis n).choose_spec.1 i j
theorem bs_ch (n : NC m) (c) : tl (bs n (.inl c)) = 0 ∧ bl (bs n (.inl c)) = bs n (.inl c) := (exists_basis n).choose_spec.2.1 c
theorem bs_tr (n : NC m) (t) : bl (bs n (.inr t)) = 0 := (exists_basis n).choose_spec.2.2.1 t
theorem bs_curl (n : NC m) (x : Chord m → ℝ) : ∑ f, curl (fun e => ∑ c, x c * bs n (.inl c) e) f ^ 2 = ∑ c, n.μ c * x c ^ 2 :=
  (exists_basis n).choose_spec.2.2.2 x

/-- Coordinates of the gradient part. -/
abbrev TY (m : ℕ) := Tl m × Fin 3 → ℝ

/-- The field with transverse coordinates `x` and gradient coordinates `y`. -/
noncomputable def Md (n : NC m) (x : XX m) (y : TY m) : WF m :=
  WithLp.toLp 2 fun p => ∑ c, x (c, p.2) * bs n (.inl c) p.1 + ∑ t, y (t, p.2) * bs n (.inr t) p.1

variable (n : NC m)

theorem cc_Md (x : XX m) (y : TY m) (c : Fin 3) : cc c (Md n x y) = fun e => ∑ i, Sum.elim (fun k => x (k, c)) (fun t => y (t, c)) i * bs n i e := by
  funext e; rw [Fintype.sum_sum_type]; rfl

theorem bl_Md (x : XX m) (y : TY m) (c : Fin 3) (e : Edge m) : bl (cc c (Md n x y)) e = ∑ k, x (k, c) * bs n (.inl k) e := by
  rw [cc_Md, (bl_lin _ _ _).2, Fintype.sum_sum_type]
  simp [bs_ch, bs_tr]

theorem tl_Md (x : XX m) (y : TY m) (c : Fin 3) (v : Vx m) : tl (cc c (Md n x y)) v = ∑ t, y (t, c) * tl (bs n (.inr t)) v := by
  rw [cc_Md, (bl_lin _ _ _).1, Fintype.sum_sum_type]
  simp [bs_ch]

theorem bq_Md (x : XX m) (y : TY m) (e : Edge m) : bq (Md n x y) e = bq (Md n x 0) e := by
  unfold bq; congr 1; funext c; rw [bl_Md, bl_Md]

theorem tq_Md (x : XX m) (y : TY m) (v : Vx m) : tq (Md n x y) v = tq (Md n 0 y) v := by
  unfold tq; congr 1; funext c; rw [tl_Md, tl_Md]

theorem Cl_Md (x : XX m) (y : TY m) : Cl (bq (Md n x y)) = ∑ j : Chord m × Fin 3, n.μ j.1 * x j ^ 2 := by
  have e : ∑ j : Chord m × Fin 3, n.μ j.1 * x j ^ 2 = ∑ c : Fin 3, ∑ k, n.μ k * x (k, c) ^ 2 := by
    rw [Fintype.sum_prod_type]; exact sum_comm
  unfold Cl
  rw [e]
  refine sum_congr rfl fun c _ => ?_
  rw [← bs_curl n fun k => x (k, c), cw_bq]
  refine sum_congr rfl fun f _ => ?_
  congr 2; funext e; exact bl_Md n x y c e

theorem sq_comb {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → Edge m → ℝ) (h : ∀ i j, ∑ e, b i e * b j e = if i = j then 1 else 0)
    (s : ι → ℝ) : ∑ e, (∑ i, s i * b i e) ^ 2 = ∑ i, s i ^ 2 := by
  have : ∀ e, (∑ i, s i * b i e) ^ 2 = ∑ i, ∑ j, s i * s j * (b i e * b j e) := fun e => by
    rw [sq, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, h, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, sq]

theorem norm_Md (x : XX m) (y : TY m) : ‖Md n x y‖ ^ 2 = ∑ j, x j ^ 2 + ∑ t, y t ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_comm]
  have : ∀ c : Fin 3, ∑ e, ‖Md n x y (e, c)‖ ^ 2 = ∑ k, x (k, c) ^ 2 + ∑ t, y (t, c) ^ 2 := fun c => by
    have h : ∀ e, ‖Md n x y (e, c)‖ ^ 2 = (∑ i, Sum.elim (fun k => x (k, c)) (fun t => y (t, c)) i * bs n i e) ^ 2 := fun e => by
      rw [Real.norm_eq_abs, sq_abs]; exact congrArg (· ^ 2) (congrFun (cc_Md n x y c) e)
    simp only [h]
    rw [sq_comb _ (fun i j => by rw [bs_on]), Fintype.sum_sum_type]; rfl
  simp only [this]
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, sum_comm (s := univ) (t := univ) (f := fun (c : Fin 3) t => y (t, c) ^ 2)]

theorem N2_Md (x : XX m) (y : TY m) : N2 (bq (Md n x y)) = ∑ j, x j ^ 2 := by
  have a := norm_split (Md n x 0)
  have : ∀ v, tq (Md n x 0) v = 0 := fun v => by unfold tq; simp only [tl_Md]; ext <;> simp [iq]
  have g : Gd (Md n x 0) = 0 := by unfold Gd; simp [this]
  rw [g, norm_Md] at a
  have : N2 (bq (Md n x y)) = N2 (bq (Md n x 0)) := by unfold N2; exact sum_congr rfl fun e _ => by rw [bq_Md]
  rw [this]; simpa using a.symm

theorem Gd_Md (x : XX m) (y : TY m) : Gd (Md n x y) = ∑ t, y t ^ 2 := by
  have a := norm_split (Md n x y)
  rw [norm_Md, N2_Md] at a; linarith

/-- The coordinates preserve volume. -/
theorem mp_Md : MeasurePreserving (fun p : XX m × TY m => Md n p.1 p.2) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3)) →ₗ[ℝ] WF m,
      ∀ s, L s = Md n (fun j => s (.inl j)) fun t => s (.inr t) :=
    ⟨{ toFun := fun s => Md n (fun j => s (.inl j)) fun t => s (.inr t)
       map_add' := fun a b => by
        ext p; simp only [Md, PiLp.add_apply, add_mul, sum_add_distrib]; ring
       map_smul' := fun a b => by
        ext p; simp only [Md, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, RingHom.id_apply]; ring }, fun _ => rfl⟩
  have nL : ∀ s, ‖L s‖ = ‖s‖ := fun s => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hL, norm_Md, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp
  have card : Module.finrank ℝ (EuclideanSpace ℝ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3))) = Module.finrank ℝ (WF m) := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ← add_mul]
    have := Fintype.card_congr (Equiv.sumCompl (IsTree (m := m)))
    rw [Fintype.card_sum] at this
    rw [← this, add_comm]
  obtain ⟨E, hE⟩ : ∃ E : EuclideanSpace ℝ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3)) ≃ₗᵢ[ℝ] WF m, ∀ s, E s = L s :=
    ⟨LinearIsometry.toLinearIsometryEquiv ⟨L, nL⟩ card, fun _ => rfl⟩
  have m1 := E.measurePreserving
  have m2 := PiLp.volume_preserving_toLp ((Chord m × Fin 3) ⊕ (Tl m × Fin 3))
  have m3 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : (Chord m × Fin 3) ⊕ (Tl m × Fin 3) => ℝ)
  have := m1.comp (m2.comp m3)
  have e : (⇑E ∘ (WithLp.toLp 2 : _ → EuclideanSpace ℝ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3))) ∘ ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : (Chord m × Fin 3) ⊕ (Tl m × Fin 3) => ℝ).symm)
      = fun p : XX m × TY m => Md n p.1 p.2 := by
    funext p; simp only [Function.comp_apply, hE, hL]; rfl
  rw [e] at this
  exact this

end P4
