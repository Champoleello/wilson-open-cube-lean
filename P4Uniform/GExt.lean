import P4Uniform.GMin
import P4Uniform.Eigen

/-!
# Extending a small gauge by one layer

A configuration on the cube of side `m + 1` is compared, after a gauge change, with the pull back of its
restriction to the cube of side `m` by the clamp `x ↦ min x m` of each coordinate.
-/

open Quaternion Finset

namespace P4
variable {m : ℕ}

/-- The clamp. -/
def cl (j : Fin (m + 2)) : Fin (m + 1) := (Fin.snoc (fun i : Fin (m + 1) => i) (Fin.last m) : Fin (m + 2) → Fin (m + 1)) j

theorem cl_last : cl (Fin.last (m + 1)) = Fin.last m := by simp [cl]
theorem cl_cast (i : Fin (m + 1)) : cl i.castSucc = i := by simp [cl]

def cv (j : Fin (m + 2)) : Fin (m + 2) := (cl j).castSucc

theorem vS_one : vS 1 = 0 := by simp [vS]

theorem pick {F : Fin (m + 2) → ℝ} {G : Fin (m + 1) → ℝ} (h0 : ∀ i, F (Fin.castSucc i) = 0)
    (h1 : F (Fin.last _) ≤ G (Fin.last m)) (hG : ∀ i, 0 ≤ G i) : ∑ i, F i ≤ ∑ i, G i := by
  rw [Fin.sum_univ_castSucc]; simp only [h0, sum_const_zero, zero_add]
  exact h1.trans (single_le_sum (fun i _ => hG i) (mem_univ _))

theorem pick1 {A B : Type*} [Fintype A] [Fintype B] {F : Fin (m + 2) → A → B → ℝ} {G : Fin (m + 1) → A → B → ℝ}
    (h0 : ∀ i a b, F (Fin.castSucc i) a b = 0) (h1 : ∀ a b, F (Fin.last _) a b ≤ G (Fin.last m) a b)
    (hG : ∀ i a b, 0 ≤ G i a b) : ∑ i, ∑ a, ∑ b, F i a b ≤ ∑ i, ∑ a, ∑ b, G i a b :=
  pick (F := fun i => ∑ a, ∑ b, F i a b) (G := fun i => ∑ a, ∑ b, G i a b) (fun i => by simp [h0])
    (sum_le_sum fun a _ => sum_le_sum fun b _ => h1 a b) fun i => sum_nonneg fun a _ => sum_nonneg fun b _ => hG i a b

theorem pick2 {A B : Type*} [Fintype A] [Fintype B] {F : A → Fin (m + 2) → B → ℝ} {G : A → Fin (m + 1) → B → ℝ}
    (h0 : ∀ a i b, F a (Fin.castSucc i) b = 0) (h1 : ∀ a b, F a (Fin.last _) b ≤ G a (Fin.last m) b)
    (hG : ∀ a i b, 0 ≤ G a i b) : ∑ a, ∑ i, ∑ b, F a i b ≤ ∑ a, ∑ i, ∑ b, G a i b :=
  sum_le_sum fun a _ => pick (F := fun i => ∑ b, F a i b) (G := fun i => ∑ b, G a i b) (fun i => by simp [h0])
    (sum_le_sum fun b _ => h1 a b) fun i => sum_nonneg fun b _ => hG a i b

theorem pick3 {A B : Type*} [Fintype A] [Fintype B] {F : A → B → Fin (m + 2) → ℝ} {G : A → B → Fin (m + 1) → ℝ}
    (h0 : ∀ a b i, F a b (Fin.castSucc i) = 0) (h1 : ∀ a b, F a b (Fin.last _) ≤ G a b (Fin.last m))
    (hG : ∀ a b i, 0 ≤ G a b i) : ∑ a, ∑ b, ∑ i, F a b i ≤ ∑ a, ∑ b, ∑ i, G a b i :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => pick (h0 a b) (h1 a b) (hG a b)

theorem dup {g : Fin (m + 2) → ℝ} (hg : ∀ i, 0 ≤ g i) : ∑ i, g (cv i) ≤ 2 * ∑ i, g i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc g]
  simp only [cv, cl_cast, cl_last]
  have := single_le_sum (f := fun i : Fin (m + 1) => g i.castSucc) (fun i _ => hg _) (mem_univ (Fin.last m))
  have := hg (Fin.last _)
  linarith

theorem dup1 {A B : Type*} [Fintype A] [Fintype B] {g : Fin (m + 2) → A → B → ℝ} (hg : ∀ i a b, 0 ≤ g i a b) :
    ∑ i, ∑ a, ∑ b, g (cv i) a b ≤ 2 * ∑ i, ∑ a, ∑ b, g i a b :=
  dup (g := fun i => ∑ a, ∑ b, g i a b) fun i => sum_nonneg fun a _ => sum_nonneg fun b _ => hg i a b

theorem dup2 {A B : Type*} [Fintype A] [Fintype B] {g : A → Fin (m + 2) → B → ℝ} (hg : ∀ a i b, 0 ≤ g a i b) :
    ∑ a, ∑ i, ∑ b, g a (cv i) b ≤ 2 * ∑ a, ∑ i, ∑ b, g a i b := by
  rw [mul_sum]; exact sum_le_sum fun a _ => dup (g := fun i => ∑ b, g a i b) fun i => sum_nonneg fun b _ => hg a i b

theorem dup3 {A B : Type*} [Fintype A] [Fintype B] {g : A → B → Fin (m + 2) → ℝ} (hg : ∀ a b i, 0 ≤ g a b i) :
    ∑ a, ∑ b, ∑ i, g a b (cv i) ≤ 2 * ∑ a, ∑ b, ∑ i, g a b i := by
  rw [mul_sum]; refine sum_le_sum fun a _ => ?_
  rw [mul_sum]; exact sum_le_sum fun b _ => dup (hg a b)

/-! ### Axis x -/

/-- Pull back by the clamp of the x coordinate. -/
noncomputable def px (U : Edge (m + 1) → SU2) : Edge (m + 1) → SU2
  | Sum.inl (i, j, k) => if i = Fin.last m then 1 else U (ex i j k)
  | Sum.inr (Sum.inl (i, j, k)) => U (ey (cv i) j k)
  | Sum.inr (Sum.inr (i, j, k)) => U (ez (cv i) j k)

/-- Transport along the last x link. -/
noncomputable def kx (U : Edge (m + 1) → SU2) (v : Vx (m + 1)) : SU2 :=
  if v.1 = Fin.last (m + 1) then U (ex (Fin.last m) v.2.1 v.2.2) else 1

theorem dist_x (U : Edge (m + 1) → SU2) : ∑ e, ‖((act (kx U) U e : SU2) : ℍ[ℝ]) - px U e‖ ^ 2 ≤ 2 * Sw U := by
  unfold Sw
  rw [sum_edge, sum_face]
  simp only [Fintype.sum_prod_type, mul_add, mul_sum]
  have z0 : ∑ i, ∑ j, ∑ k, ‖((act (kx U) U (Sum.inl (i, j, k)) : SU2) : ℍ[ℝ]) - px U (Sum.inl (i, j, k))‖ ^ 2 ≤ 0 := by
    refine le_of_eq (sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_)
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp [act, src, tgt, kx, px]
    · simp [act, src, tgt, kx, px, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have b1 : ∑ i, ∑ j, ∑ k, ‖((act (kx U) U (Sum.inr (Sum.inl (i, j, k))) : SU2) : ℍ[ℝ]) - px U (Sum.inr (Sum.inl (i, j, k)))‖ ^ 2
      ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inl (i, j, k))) := by
    refine pick1 (fun i j k => ?_) (fun j k => ?_) fun i j k => mul_nonneg two_pos.le (vS_nonneg _)
    · simp [act, src, tgt, kx, px, cv, cl_cast, (Fin.castSucc_lt_last _).ne]
    · rw [dist_two]
      refine le_of_eq (congrArg (2 * vS ·) ?_)
      simp [act, src, tgt, kx, px, cv, cl_last, face, fedge]
      try group
  have b2 : ∑ i, ∑ j, ∑ k, ‖((act (kx U) U (Sum.inr (Sum.inr (i, j, k))) : SU2) : ℍ[ℝ]) - px U (Sum.inr (Sum.inr (i, j, k)))‖ ^ 2
      ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inr (Sum.inl (i, j, k)))) := by
    refine pick1 (fun i j k => ?_) (fun j k => ?_) fun i j k => mul_nonneg two_pos.le (vS_nonneg _)
    · simp [act, src, tgt, kx, px, cv, cl_cast, (Fin.castSucc_lt_last _).ne]
    · rw [dist_two]
      refine le_of_eq (congrArg (2 * vS ·) ?_)
      simp [act, src, tgt, kx, px, cv, cl_last, face, fedge]
      try group
  have t : 0 ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inr (Sum.inr (i, j, k)))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg two_pos.le (vS_nonneg _)
  linarith

theorem Sw_x (U : Edge (m + 1) → SU2) : Sw (px U) ≤ 2 * Sw U := by
  unfold Sw
  rw [sum_face, sum_face]
  simp only [Fintype.sum_prod_type]
  have b01 : ∑ i, ∑ j, ∑ k, vS (face (px U) (Sum.inl (i, j, k))) ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inl (i, j, k))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    refine Fin.lastCases ?_ (fun l => ?_) i
    · refine le_trans (le_of_eq ?_) (vS_nonneg _)
      simp [face, fedge, px, cv, cl_last, cl_cast, vS_one]
    · refine le_of_eq (congrArg vS ?_)
      simp [face, fedge, px, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have n01 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inl (i, j, k))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  have b02 : ∑ i, ∑ j, ∑ k, vS (face (px U) (Sum.inr (Sum.inl (i, j, k)))) ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inl (i, j, k)))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    refine Fin.lastCases ?_ (fun l => ?_) i
    · refine le_trans (le_of_eq ?_) (vS_nonneg _)
      simp [face, fedge, px, cv, cl_last, cl_cast, vS_one]
    · refine le_of_eq (congrArg vS ?_)
      simp [face, fedge, px, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have n02 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inl (i, j, k)))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  have b12 : ∑ i, ∑ j, ∑ k, vS (face (px U) (Sum.inr (Sum.inr (i, j, k)))) ≤ 2 * ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inr (i, j, k)))) :=
    dup1 (g := fun i j k => vS (face U (Sum.inr (Sum.inr (i, j, k))))) fun _ _ _ => vS_nonneg _
  have n12 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inr (i, j, k)))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  linarith

/-! ### Axis y -/

/-- Pull back by the clamp of the y coordinate. -/
noncomputable def py (U : Edge (m + 1) → SU2) : Edge (m + 1) → SU2
  | Sum.inl (i, j, k) => U (ex i (cv j) k)
  | Sum.inr (Sum.inl (i, j, k)) => if j = Fin.last m then 1 else U (ey i j k)
  | Sum.inr (Sum.inr (i, j, k)) => U (ez i (cv j) k)

/-- Transport along the last y link. -/
noncomputable def ky (U : Edge (m + 1) → SU2) (v : Vx (m + 1)) : SU2 :=
  if v.2.1 = Fin.last (m + 1) then U (ey v.1 (Fin.last m) v.2.2) else 1

theorem dist_y (U : Edge (m + 1) → SU2) : ∑ e, ‖((act (ky U) U e : SU2) : ℍ[ℝ]) - py U e‖ ^ 2 ≤ 2 * Sw U := by
  unfold Sw
  rw [sum_edge, sum_face]
  simp only [Fintype.sum_prod_type, mul_add, mul_sum]
  have z1 : ∑ i, ∑ j, ∑ k, ‖((act (ky U) U (Sum.inr (Sum.inl (i, j, k))) : SU2) : ℍ[ℝ]) - py U (Sum.inr (Sum.inl (i, j, k)))‖ ^ 2 ≤ 0 := by
    refine le_of_eq (sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_)
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [act, src, tgt, ky, py]
    · simp [act, src, tgt, ky, py, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have b0 : ∑ i, ∑ j, ∑ k, ‖((act (ky U) U (Sum.inl (i, j, k)) : SU2) : ℍ[ℝ]) - py U (Sum.inl (i, j, k))‖ ^ 2
      ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inl (i, j, k))) := by
    refine pick2 (fun i j k => ?_) (fun i k => ?_) fun i j k => mul_nonneg two_pos.le (vS_nonneg _)
    · simp [act, src, tgt, ky, py, cv, cl_cast, (Fin.castSucc_lt_last _).ne]
    · rw [dist_two, ← vS_inv]
      refine le_of_eq (congrArg (2 * vS ·) ?_)
      simp [act, src, tgt, ky, py, cv, cl_last, face, fedge]
      try group
  have b2 : ∑ i, ∑ j, ∑ k, ‖((act (ky U) U (Sum.inr (Sum.inr (i, j, k))) : SU2) : ℍ[ℝ]) - py U (Sum.inr (Sum.inr (i, j, k)))‖ ^ 2
      ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inr (Sum.inr (i, j, k)))) := by
    refine pick2 (fun i j k => ?_) (fun i k => ?_) fun i j k => mul_nonneg two_pos.le (vS_nonneg _)
    · simp [act, src, tgt, ky, py, cv, cl_cast, (Fin.castSucc_lt_last _).ne]
    · rw [dist_two]
      refine le_of_eq (congrArg (2 * vS ·) ?_)
      simp [act, src, tgt, ky, py, cv, cl_last, face, fedge]
      try group
  have t : 0 ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inr (Sum.inl (i, j, k)))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg two_pos.le (vS_nonneg _)
  linarith

theorem Sw_y (U : Edge (m + 1) → SU2) : Sw (py U) ≤ 2 * Sw U := by
  unfold Sw
  rw [sum_face, sum_face]
  simp only [Fintype.sum_prod_type]
  have b01 : ∑ i, ∑ j, ∑ k, vS (face (py U) (Sum.inl (i, j, k))) ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inl (i, j, k))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    refine Fin.lastCases ?_ (fun l => ?_) j
    · refine le_trans (le_of_eq ?_) (vS_nonneg _)
      simp [face, fedge, py, cv, cl_last, cl_cast, vS_one]
    · refine le_of_eq (congrArg vS ?_)
      simp [face, fedge, py, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have n01 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inl (i, j, k))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  have b02 : ∑ i, ∑ j, ∑ k, vS (face (py U) (Sum.inr (Sum.inl (i, j, k)))) ≤ 2 * ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inl (i, j, k)))) :=
    dup2 (g := fun i j k => vS (face U (Sum.inr (Sum.inl (i, j, k))))) fun _ _ _ => vS_nonneg _
  have n02 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inl (i, j, k)))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  have b12 : ∑ i, ∑ j, ∑ k, vS (face (py U) (Sum.inr (Sum.inr (i, j, k)))) ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inr (i, j, k)))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    refine Fin.lastCases ?_ (fun l => ?_) j
    · refine le_trans (le_of_eq ?_) (vS_nonneg _)
      simp [face, fedge, py, cv, cl_last, cl_cast, vS_one]
    · refine le_of_eq (congrArg vS ?_)
      simp [face, fedge, py, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have n12 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inr (i, j, k)))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  linarith

/-! ### Axis z -/

/-- Pull back by the clamp of the z coordinate. -/
noncomputable def pz (U : Edge (m + 1) → SU2) : Edge (m + 1) → SU2
  | Sum.inl (i, j, k) => U (ex i j (cv k))
  | Sum.inr (Sum.inl (i, j, k)) => U (ey i j (cv k))
  | Sum.inr (Sum.inr (i, j, k)) => if k = Fin.last m then 1 else U (ez i j k)

/-- Transport along the last z link. -/
noncomputable def kz (U : Edge (m + 1) → SU2) (v : Vx (m + 1)) : SU2 :=
  if v.2.2 = Fin.last (m + 1) then U (ez v.1 v.2.1 (Fin.last m)) else 1

theorem dist_z (U : Edge (m + 1) → SU2) : ∑ e, ‖((act (kz U) U e : SU2) : ℍ[ℝ]) - pz U e‖ ^ 2 ≤ 2 * Sw U := by
  unfold Sw
  rw [sum_edge, sum_face]
  simp only [Fintype.sum_prod_type, mul_add, mul_sum]
  have z2 : ∑ i, ∑ j, ∑ k, ‖((act (kz U) U (Sum.inr (Sum.inr (i, j, k))) : SU2) : ℍ[ℝ]) - pz U (Sum.inr (Sum.inr (i, j, k)))‖ ^ 2 ≤ 0 := by
    refine le_of_eq (sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_)
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp [act, src, tgt, kz, pz]
    · simp [act, src, tgt, kz, pz, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have b0 : ∑ i, ∑ j, ∑ k, ‖((act (kz U) U (Sum.inl (i, j, k)) : SU2) : ℍ[ℝ]) - pz U (Sum.inl (i, j, k))‖ ^ 2
      ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inr (Sum.inl (i, j, k)))) := by
    refine pick3 (fun i j k => ?_) (fun i j => ?_) fun i j k => mul_nonneg two_pos.le (vS_nonneg _)
    · simp [act, src, tgt, kz, pz, cv, cl_cast, (Fin.castSucc_lt_last _).ne]
    · rw [dist_two, ← vS_inv]
      refine le_of_eq (congrArg (2 * vS ·) ?_)
      simp [act, src, tgt, kz, pz, cv, cl_last, face, fedge]
      try group
  have b1 : ∑ i, ∑ j, ∑ k, ‖((act (kz U) U (Sum.inr (Sum.inl (i, j, k))) : SU2) : ℍ[ℝ]) - pz U (Sum.inr (Sum.inl (i, j, k)))‖ ^ 2
      ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inr (Sum.inr (i, j, k)))) := by
    refine pick3 (fun i j k => ?_) (fun i j => ?_) fun i j k => mul_nonneg two_pos.le (vS_nonneg _)
    · simp [act, src, tgt, kz, pz, cv, cl_cast, (Fin.castSucc_lt_last _).ne]
    · rw [dist_two, ← vS_inv]
      refine le_of_eq (congrArg (2 * vS ·) ?_)
      simp [act, src, tgt, kz, pz, cv, cl_last, face, fedge]
      try group
  have t : 0 ≤ ∑ i, ∑ j, ∑ k, 2 * vS (face U (Sum.inl (i, j, k))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg two_pos.le (vS_nonneg _)
  linarith

theorem Sw_z (U : Edge (m + 1) → SU2) : Sw (pz U) ≤ 2 * Sw U := by
  unfold Sw
  rw [sum_face, sum_face]
  simp only [Fintype.sum_prod_type]
  have b01 : ∑ i, ∑ j, ∑ k, vS (face (pz U) (Sum.inl (i, j, k))) ≤ 2 * ∑ i, ∑ j, ∑ k, vS (face U (Sum.inl (i, j, k))) :=
    dup3 (g := fun i j k => vS (face U (Sum.inl (i, j, k)))) fun _ _ _ => vS_nonneg _
  have n01 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inl (i, j, k))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  have b02 : ∑ i, ∑ j, ∑ k, vS (face (pz U) (Sum.inr (Sum.inl (i, j, k)))) ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inl (i, j, k)))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    refine Fin.lastCases ?_ (fun l => ?_) k
    · refine le_trans (le_of_eq ?_) (vS_nonneg _)
      simp [face, fedge, pz, cv, cl_last, cl_cast, vS_one]
    · refine le_of_eq (congrArg vS ?_)
      simp [face, fedge, pz, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have n02 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inl (i, j, k)))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  have b12 : ∑ i, ∑ j, ∑ k, vS (face (pz U) (Sum.inr (Sum.inr (i, j, k)))) ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inr (i, j, k)))) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    refine Fin.lastCases ?_ (fun l => ?_) k
    · refine le_trans (le_of_eq ?_) (vS_nonneg _)
      simp [face, fedge, pz, cv, cl_last, cl_cast, vS_one]
    · refine le_of_eq (congrArg vS ?_)
      simp [face, fedge, pz, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  have n12 : 0 ≤ ∑ i, ∑ j, ∑ k, vS (face U (Sum.inr (Sum.inr (i, j, k)))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => vS_nonneg _
  linarith

end P4
