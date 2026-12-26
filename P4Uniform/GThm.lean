import P4Uniform.GExt

/-!
# The transverse gauge

Small action on a cube of side `m`, `m S ≤ c`, gives a gauge in which the field is divergence-free and
`‖curl w‖² ≤ 8 S`, uniformly in `m`.
-/

open Quaternion Finset

namespace P4
variable {m : ℕ}

/-! ### Energy of the clamped field -/

theorem dupc {g : Fin (m + 1) → ℝ} (hg : ∀ i, 0 ≤ g i) : ∑ i, g (cl i) ≤ 2 * ∑ i, g i := by
  rw [Fin.sum_univ_castSucc]
  simp only [cl_cast, cl_last]
  have := single_le_sum (f := g) (fun i _ => hg _) (mem_univ (Fin.last m))
  linarith

theorem sum_dv_snoc (v : Fin m → ℝ) : ∑ k, dv (Fin.snoc v 0 : Fin (m + 1) → ℝ) k ^ 2 = ∑ k, dv v k ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  have a : ∀ k : Fin (m + 1), dv (Fin.snoc v 0 : Fin (m + 1) → ℝ) k.castSucc = dv v k := fun k => by
    unfold dv
    rw [Fin.snoc_castSucc]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
  have b : dv (Fin.snoc v 0 : Fin (m + 1) → ℝ) (Fin.last _) = 0 := by
    unfold dv
    rw [Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last, sub_zero]
  simp only [a, b]; simp

theorem sum_gr_cl (f : Fin (m + 1) → ℝ) : ∑ k, gr (fun j => f (cl j)) k ^ 2 = ∑ k, gr f k ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  have a : ∀ k : Fin m, gr (fun j => f (cl j)) k.castSucc = gr f k := fun k => by
    unfold gr; dsimp only; rw [Fin.succ_castSucc, cl_cast, cl_cast]
  have b : gr (fun j => f (cl j)) (Fin.last m) = 0 := by
    unfold gr; dsimp only; rw [Fin.succ_last, cl_last, cl_cast, sub_self]
  simp only [a, b]; simp

/-- Energy of one component. -/
def XE (a : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ) : ℝ := ∑ j, ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2
    + ∑ i, (∑ k, ∑ j, gr (fun j => a i j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => a i j k) k ^ 2)

/-- Clamped component. -/
def cp (a : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ) (i : Fin (m + 1)) (j k : Fin (m + 2)) : ℝ :=
  (Fin.snoc (fun l => a l (cl j) (cl k)) 0 : Fin (m + 1) → ℝ) i

theorem XE_cp (a : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ) : XE (cp a) ≤ 4 * XE a := by
  have t1 : ∑ j, ∑ k, ∑ i, dv (fun i => cp a i j k) i ^ 2 ≤ 4 * ∑ j, ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2 := by
    have e : ∀ j k, ∑ i, dv (fun i => cp a i j k) i ^ 2 = ∑ i, dv (fun i => a i (cl j) (cl k)) i ^ 2 := fun j k =>
      sum_dv_snoc fun l => a l (cl j) (cl k)
    simp only [e]
    calc _ ≤ ∑ j : Fin (m + 2), 2 * ∑ k, ∑ i, dv (fun i => a i (cl j) k) i ^ 2 :=
          sum_le_sum fun j _ => dupc (g := fun k => ∑ i, dv (fun i => a i (cl j) k) i ^ 2) fun k => sum_nonneg fun _ _ => sq_nonneg _
      _ ≤ 2 * ∑ j, 2 * ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2 :=
          dupc (g := fun j => 2 * ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2) fun j =>
            mul_nonneg two_pos.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by rw [← mul_sum]; ring
  have t2 : ∀ l : Fin m, ∑ k, ∑ j, gr (fun j => cp a l.castSucc j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => cp a l.castSucc j k) k ^ 2
      ≤ 2 * (∑ k, ∑ j, gr (fun j => a l j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => a l j k) k ^ 2) := fun l => by
    simp only [cp, Fin.snoc_castSucc]
    have e1 : ∀ k : Fin (m + 2), ∑ j, gr (fun j => a l (cl j) (cl k)) j ^ 2 = ∑ j, gr (fun j => a l j (cl k)) j ^ 2 := fun k =>
      sum_gr_cl fun j => a l j (cl k)
    have e2 : ∀ j : Fin (m + 2), ∑ k, gr (fun k => a l (cl j) (cl k)) k ^ 2 = ∑ k, gr (fun k => a l (cl j) k) k ^ 2 := fun j =>
      sum_gr_cl fun k => a l (cl j) k
    simp only [e1, e2]
    rw [mul_add]
    exact add_le_add (dupc (g := fun k => ∑ j, gr (fun j => a l j k) j ^ 2) fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (dupc (g := fun j => ∑ k, gr (fun k => a l j k) k ^ 2) fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  have t3 : ∑ k, ∑ j, gr (fun j => cp a (Fin.last m) j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => cp a (Fin.last m) j k) k ^ 2 = 0 := by
    simp [cp, gr]
  have t4 := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin m))) => t2 l
  rw [← mul_sum] at t4
  have n : 0 ≤ ∑ l : Fin m, (∑ k, ∑ j, gr (fun j => a l j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => a l j k) k ^ 2) :=
    sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  unfold XE
  rw [Fin.sum_univ_castSucc (f := fun i => ∑ k, ∑ j, gr (fun j => cp a i j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => cp a i j k) k ^ 2), t3]
  linarith

theorem HH_XE (u : Edge m → ℝ) : HH u = XE (fun i j k => u (ex i j k)) + XE (fun j i k => u (ey i j k))
    + XE (fun k i j => u (ez i j k)) := weitz u

/-- Pull back of a configuration by the clamp. -/
def pl {G : Type*} (o : G) (A : Edge m → G) : Edge (m + 1) → G
  | Sum.inl (i, j, k) => (Fin.snoc (fun l => A (ex l (cl j) (cl k))) o : Fin (m + 1) → G) i
  | Sum.inr (Sum.inl (i, j, k)) => (Fin.snoc (fun l => A (ey (cl i) l (cl k))) o : Fin (m + 1) → G) j
  | Sum.inr (Sum.inr (i, j, k)) => (Fin.snoc (fun l => A (ez (cl i) (cl j) l)) o : Fin (m + 1) → G) k

theorem HH_pl (u : Edge m → ℝ) : HH (pl 0 u) ≤ 4 * HH u := by
  rw [HH_XE, HH_XE]
  have a := XE_cp fun i j k => u (ex i j k)
  have b := XE_cp fun j i k => u (ey i j k)
  have c := XE_cp fun k i j => u (ez i j k)
  have a' : (fun i j k => pl 0 u (ex i j k)) = cp fun i j k => u (ex i j k) := rfl
  have b' : (fun j i k => pl 0 u (ey i j k)) = cp fun j i k => u (ey i j k) := rfl
  have c' : (fun k i j => pl 0 u (ez i j k)) = cp fun k i j => u (ez i j k) := rfl
  rw [a', b', c']; linarith

theorem pl_map {G H : Type*} (f : G → H) (o : G) (A : Edge m → G) (e : Edge (m + 1)) :
    f (pl o A e) = pl (f o) (fun e => f (A e)) e := by
  rcases e with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩
  · refine Fin.lastCases ?_ (fun l => ?_) i <;> simp [pl]
  · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [pl]
  · refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [pl]

theorem EH_pl (A : Edge m → SU2) : EH (wq (pl 1 A)) ≤ 4 * EH (wq A) := by
  unfold EH; rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  have : cw c (wq (pl 1 A)) = pl 0 (cw c (wq A)) := by
    funext e
    have := pl_map (fun x : SU2 => co c (x : ℍ[ℝ]).im) 1 A e
    have o : co c ((1 : SU2) : ℍ[ℝ]).im = 0 := by rw [co_im]; fin_cases c <;> simp [co]
    rw [o] at this; exact this
  rw [this]; exact HH_pl _

theorem pl_all {G : Type*} {P : G → Prop} {o : G} (ho : P o) {A : Edge m → G} (h : ∀ e, P (A e)) (e : Edge (m + 1)) :
    P (pl o A e) := by
  rcases e with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩
  · refine Fin.lastCases ?_ (fun l => ?_) i <;> simp [pl, ho, h]
  · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [pl, ho, h]
  · refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [pl, ho, h]

/-! ### Restriction to the smaller cube -/

/-- Restriction. -/
def rs (U : Edge (m + 1) → SU2) : Edge m → SU2
  | Sum.inl (i, j, k) => U (ex i.castSucc j.castSucc k.castSucc)
  | Sum.inr (Sum.inl (i, j, k)) => U (ey i.castSucc j.castSucc k.castSucc)
  | Sum.inr (Sum.inr (i, j, k)) => U (ez i.castSucc j.castSucc k.castSucc)

theorem drop1 {g : Fin (m + 1) → ℝ} (hg : ∀ i, 0 ≤ g i) : ∑ i : Fin m, g i.castSucc ≤ ∑ i, g i := by
  rw [Fin.sum_univ_castSucc]; linarith [hg (Fin.last m)]

theorem drop3 {a b c : ℕ} {g : Fin (a + 1) → Fin (b + 1) → Fin (c + 1) → ℝ} (hg : ∀ i j k, 0 ≤ g i j k) :
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, g i.castSucc j.castSucc k.castSucc ≤ ∑ i, ∑ j, ∑ k, g i j k :=
  calc _ ≤ ∑ i : Fin a, ∑ j, ∑ k, g i.castSucc j k := sum_le_sum fun i _ =>
        (sum_le_sum fun j _ => drop1 fun k => hg _ _ k).trans
          (drop1 (g := fun j => ∑ k, g i.castSucc j k) fun j => sum_nonneg fun _ _ => hg _ _ _)
    _ ≤ _ := drop1 (g := fun i => ∑ j, ∑ k, g i j k) fun i => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hg _ _ _

theorem Sw_rs (U : Edge (m + 1) → SU2) : Sw (rs U) ≤ Sw U := by
  unfold Sw
  rw [sum_face, sum_face]
  simp only [Fintype.sum_prod_type]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · exact drop3 (g := fun i j k => vS (face U (Sum.inl (i, j, k)))) fun _ _ _ => vS_nonneg _
  · exact drop3 (g := fun i j k => vS (face U (Sum.inr (Sum.inl (i, j, k))))) fun _ _ _ => vS_nonneg _
  · exact drop3 (g := fun i j k => vS (face U (Sum.inr (Sum.inr (i, j, k))))) fun _ _ _ => vS_nonneg _

theorem act_pl (h : Vx m → SU2) (U : Edge (m + 1) → SU2) :
    act (fun v => h (cl v.1, cl v.2.1, cl v.2.2)) (px (py (pz U))) = pl 1 (act h (rs U)) := by
  funext e
  rcases e with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩
  · refine Fin.lastCases ?_ (fun l => ?_) i
    · simp [act, src, tgt, px, pl, cl_last, cl_cast]
    · simp [act, src, tgt, px, py, pz, pl, rs, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [act, src, tgt, px, py, pl, cl_last, cl_cast]
    · simp [act, src, tgt, px, py, pz, pl, rs, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]
  · refine Fin.lastCases ?_ (fun l => ?_) k
    · simp [act, src, tgt, px, py, pz, pl, cl_last, cl_cast]
    · simp [act, src, tgt, px, py, pz, pl, rs, cv, cl_cast, Fin.succ_castSucc, -Fin.castSucc_succ, (Fin.castSucc_lt_last _).ne]

/-! ### Closeness of configurations -/

/-- Squared distance of configurations. -/
noncomputable def dS (U V : Edge m → SU2) : ℝ := ∑ e, ‖(U e : ℍ[ℝ]) - V e‖ ^ 2

theorem dS_act (h : Vx m → SU2) (U V : Edge m → SU2) : dS (act h U) (act h V) = dS U V := by
  unfold dS
  refine sum_congr rfl fun e _ => ?_
  have : ((act h U e : SU2) : ℍ[ℝ]) - (act h V e : SU2) = h (src e) * ((U e : ℍ[ℝ]) - V e) * star (h (tgt e) : ℍ[ℝ]) := by
    rw [act_coe, act_coe]; noncomm_ring
  rw [this, norm_mul, norm_mul, norm_star, unit_norm, unit_norm, one_mul, mul_one]

theorem dS_tri (U V W X : Edge m → SU2) : dS U X ≤ 3 * (dS U V + dS V W + dS W X) := by
  unfold dS
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun e _ => ?_
  have t : ‖(U e : ℍ[ℝ]) - X e‖ ≤ ‖(U e : ℍ[ℝ]) - V e‖ + ‖(V e : ℍ[ℝ]) - W e‖ + ‖(W e : ℍ[ℝ]) - X e‖ := by
    have : (U e : ℍ[ℝ]) - X e = (U e - V e) + (V e - W e) + (W e - X e) := by abel
    rw [this]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
  nlinarith [sq_nonneg (‖(U e : ℍ[ℝ]) - V e‖ - ‖(V e : ℍ[ℝ]) - W e‖), sq_nonneg (‖(U e : ℍ[ℝ]) - V e‖ - ‖(W e : ℍ[ℝ]) - X e‖),
    sq_nonneg (‖(V e : ℍ[ℝ]) - W e‖ - ‖(W e : ℍ[ℝ]) - X e‖)]

/-- Crude energy bound. -/
theorem HH_crude (u : Edge m → ℝ) : HH u ≤ 60 * ∑ e, u e ^ 2 := by
  have c : ∑ f, curl u f ^ 2 ≤ 48 * ∑ e, u e ^ 2 := by
    have G0 : ∀ e, 0 ≤ u e ^ 2 := fun e => sq_nonneg _
    have pt : ∀ f, curl u f ^ 2 ≤ 4 * (u (fedge f 0) ^ 2 + u (fedge f 1) ^ 2 + u (fedge f 2) ^ 2 + u (fedge f 3) ^ 2) := fun f => by
      rw [curl_eq]
      obtain ⟨a, ha⟩ : ∃ a, a = u (fedge f 0) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ a, a = u (fedge f 1) := ⟨_, rfl⟩
      obtain ⟨c, hc⟩ : ∃ a, a = u (fedge f 2) := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ a, a = u (fedge f 3) := ⟨_, rfl⟩
      rw [← ha, ← hb, ← hc, ← hd]
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d), sq_nonneg (b + c), sq_nonneg (b + d), sq_nonneg (c - d)]
    refine (sum_le_sum fun f _ => pt f).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    linarith [sum_slot G0 0, sum_slot G0 1, sum_slot G0 2, sum_slot G0 3]
  have d1 : ∀ v : Fin m → ℝ, ∑ k, dv v k ^ 2 ≤ 4 * ∑ i, v i ^ 2 := fun v => by
    have a : ∑ k, (Fin.cons 0 v : Fin (m + 1) → ℝ) k ^ 2 = ∑ i, v i ^ 2 := by rw [Fin.sum_univ_succ]; simp
    have b : ∑ k, (Fin.snoc v 0 : Fin (m + 1) → ℝ) k ^ 2 = ∑ i, v i ^ 2 := by rw [Fin.sum_univ_castSucc]; simp
    have : ∑ k, dv v k ^ 2 ≤ ∑ k, (2 * (Fin.cons 0 v : Fin (m + 1) → ℝ) k ^ 2 + 2 * (Fin.snoc v 0 : Fin (m + 1) → ℝ) k ^ 2) :=
      sum_le_sum fun k _ => by
        unfold dv; nlinarith [sq_nonneg ((Fin.cons 0 v : Fin (m + 1) → ℝ) k + (Fin.snoc v 0 : Fin (m + 1) → ℝ) k)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, a, b] at this; linarith
  have d : ∑ v, dvg u v ^ 2 ≤ 12 * ∑ e, u e ^ 2 := by
    have X := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) => sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) =>
      d1 fun i => u (ex i j k)
    have Y := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) =>
      d1 fun j => u (ey i j k)
    have Z := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) =>
      d1 fun k => u (ez i j k)
    simp only [← mul_sum] at X Y Z
    have e0 : ∀ H : Fin (m + 1) → Fin (m + 1) → Fin m → ℝ, ∑ j, ∑ k, ∑ i, H j k i = ∑ i, ∑ j, ∑ k, H j k i := fun H => by
      rw [sum_congr rfl fun j _ => sum_comm]; exact sum_comm
    have e0' : ∀ H : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ, ∑ j, ∑ k, ∑ i, H j k i = ∑ i, ∑ j, ∑ k, H j k i := fun H => by
      rw [sum_congr rfl fun j _ => sum_comm]; exact sum_comm
    have e1 : ∑ i, ∑ k, ∑ j, dv (fun j => u (ey i j k)) j ^ 2 = ∑ i, ∑ j, ∑ k, dv (fun j => u (ey i j k)) j ^ 2 :=
      sum_congr rfl fun i _ => sum_comm
    have e2 : ∑ i, ∑ k, ∑ j, u (ey i j k) ^ 2 = ∑ i, ∑ j, ∑ k, u (ey i j k) ^ 2 := sum_congr rfl fun i _ => sum_comm
    rw [e0', e0 fun j k i => u (ex i j k) ^ 2] at X
    rw [e1, e2] at Y
    have t : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + (b ^ 2 + c ^ 2)) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    rw [sum_vx, sum_edge]
    simp only [Fintype.sum_prod_type]
    have : ∑ i, ∑ j, ∑ k, dvg u (i, j, k) ^ 2 ≤ 3 * (∑ i, ∑ j, ∑ k, dv (fun i => u (ex i j k)) i ^ 2
        + (∑ i, ∑ j, ∑ k, dv (fun j => u (ey i j k)) j ^ 2 + ∑ i, ∑ j, ∑ k, dv (fun k => u (ez i j k)) k ^ 2)) := by
      simp only [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => t _ _ _
    linarith
  unfold HH; linarith

theorem HH_add (u v : Edge m → ℝ) : HH (fun e => u e + v e) ≤ 2 * HH u + 2 * HH v := by
  have c : ∀ f, curl (fun e => u e + v e) f = curl u f + curl v f := fun f => by rw [curl_eq, curl_eq, curl_eq]; ring
  unfold HH
  have a : ∑ f, curl (fun e => u e + v e) f ^ 2 ≤ 2 * ∑ f, curl u f ^ 2 + 2 * ∑ f, curl v f ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun f _ => by rw [c]; nlinarith [sq_nonneg (curl u f - curl v f)]
  have b : ∑ x, dvg (fun e => u e + v e) x ^ 2 ≤ 2 * ∑ x, dvg u x ^ 2 + 2 * ∑ x, dvg v x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun f _ => by rw [dvg_add]; nlinarith [sq_nonneg (dvg u f - dvg v f)]
  linarith

theorem EH_close (U V : Edge m → SU2) : EH (wq U) ≤ 2 * EH (wq V) + 120 * dS U V := by
  have a : ∀ c, HH (cw c (wq U)) ≤ 2 * HH (cw c (wq V)) + 120 * ∑ e, (cw c (wq U) e - cw c (wq V) e) ^ 2 := fun c => by
    have h := HH_add (cw c (wq V)) fun e => cw c (wq U) e - cw c (wq V) e
    have h' := HH_crude fun e => cw c (wq U) e - cw c (wq V) e
    simp only [add_sub_cancel] at h
    linarith
  unfold EH dS
  refine (sum_le_sum fun c _ => a c).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (by norm_num))
  have : ∀ c, cw c (wq U) e - cw c (wq V) e = co c ((U e : ℍ[ℝ]) - V e).im := fun c => by
    unfold cw wq; rw [im_sub', co_sub]
  simp only [this]
  rw [sum_co (by simp)]
  exact pow_le_pow_left₀ (norm_nonneg _) (im_norm_le _) 2

theorem sq_quarter {x : ℝ} (h : x ^ 2 ≤ 1 / 4) : x ≤ 1 / 2 := by nlinarith [sq_nonneg (x - 1 / 2)]

theorem dS_ge (U V : Edge m → SU2) (e : Edge m) : ‖(U e : ℍ[ℝ]) - V e‖ ^ 2 ≤ dS U V := by
  unfold dS
  exact single_le_sum (f := fun e => ‖(U e : ℍ[ℝ]) - V e‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ e)

/-- Configurations close to a clamped small configuration have positive real parts. -/
theorem near_re (A : Edge m → SU2) (V : Edge (m + 1) → SU2) (h1 : ∀ e, 0 ≤ (A e : ℍ[ℝ]).re)
    (hE : EH (wq A) ≤ 1 / 6000) (hd : dS V (pl 1 A) ≤ 1 / 4) (e : Edge (m + 1)) : 0 ≤ (V e : ℍ[ℝ]).re := by
  have sA : ∀ e, ‖(A e : ℍ[ℝ]) - 1‖ ^ 2 ≤ 1 / 4 := fun e => by
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with z | z
      · subst z
        have ee : IsEmpty (Edge 0) := by unfold Edge; infer_instance
        exact ee.elim e
      · exact z
    have a : ‖(A e : ℍ[ℝ]) - 1‖ ^ 2 ≤ 2 * ‖wq A e‖ ^ 2 := dist_one_le (h1 e)
    have b := sup_le hm (wq A) (wq_re A) e
    linarith
  have sB : ‖((pl (1 : SU2) A e : SU2) : ℍ[ℝ]) - 1‖ ^ 2 ≤ 1 / 4 := by
    have o : ‖((1 : SU2) : ℍ[ℝ]) - 1‖ ^ 2 ≤ 1 / 4 := by
      rw [Metric.unitSphere.coe_one, sub_self, norm_zero]; norm_num
    exact pl_all (P := fun x : SU2 => ‖(x : ℍ[ℝ]) - 1‖ ^ 2 ≤ 1 / 4) o sA e
  have sC : ‖(V e : ℍ[ℝ]) - (pl (1 : SU2) A e : SU2)‖ ^ 2 ≤ 1 / 4 :=
    (dS_ge V (pl 1 A) e).trans hd
  have b3 : ‖(V e : ℍ[ℝ]) - 1‖ ≤ 1 := by
    rw [← sub_add_sub_cancel (V e : ℍ[ℝ]) ((pl (1 : SU2) A e : SU2) : ℍ[ℝ]) 1]
    exact (norm_add_le _ _).trans (by linarith [sq_quarter sB, sq_quarter sC])
  have r := (abs_le.1 ((re_le_norm _).trans b3)).1
  simp at r; linarith

/-- **Transverse gauge** (uniform in the side). -/
theorem gauge : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (m : ℕ) (U : Edge m → SU2), m * Sw U ≤ c →
    ∃ h : Vx m → SU2, (∀ e, 0 ≤ ((act h U e : SU2) : ℍ[ℝ]).re) ∧
      (∀ c v, dvg (cw c (wq (act h U))) v = 0) ∧ EH (wq (act h U)) ≤ 8 * Sw U := by
  obtain ⟨ε, ε0, ε1, R⟩ := restore
  refine ⟨ε / 50000, by positivity, by linarith, fun m => ?_⟩
  induction m with
  | zero =>
    intro U _
    have ee : IsEmpty (Edge 0) := by unfold Edge; infer_instance
    have ef : IsEmpty (Face 0) := by unfold Face; infer_instance
    have dz : ∀ (u : Edge 0 → ℝ) v, dvg u v = 0 := fun u v => by
      have : ∀ (a : Fin 0 → ℝ) k, dv a k = 0 := fun a k => by
        unfold dv; have : k = 0 := Fin.ext (by have := k.2; simp)
        subst this
        change (Fin.cons 0 a : Fin 1 → ℝ) 0 - (Fin.snoc a 0 : Fin 1 → ℝ) (Fin.last 0) = 0
        rw [Fin.snoc_last]; simp
      unfold dvg; rw [this, this, this]; simp
    refine ⟨fun _ => 1, fun e => ee.elim e, fun c v => dz _ _, ?_⟩
    have : EH (wq (act (fun _ => 1) U)) = 0 := by unfold EH HH; simp [dz]
    rw [this]; have := Sw_nonneg U; linarith
  | succ m ih =>
    intro U hU
    have S0 := Sw_nonneg U
    have Sr := Sw_rs U
    have Sr0 := Sw_nonneg (rs U)
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast at hU
    have hS : Sw U ≤ ε / 50000 := by nlinarith
    obtain ⟨h, h1, h2, h3⟩ := ih (rs U) (by nlinarith)
    obtain ⟨A, hA⟩ : ∃ A, A = act h (rs U) := ⟨_, rfl⟩
    rw [← hA] at h1 h2 h3
    obtain ⟨H, hH⟩ : ∃ H : Vx (m + 1) → SU2, H = fun v => h (cl v.1, cl v.2.1, cl v.2.2) := ⟨_, rfl⟩
    have W0 : act H (px (py (pz U))) = pl 1 A := by rw [hH, hA]; exact act_pl h U
    obtain ⟨V, hV⟩ : ∃ V, V = act (H * kx (py (pz U)) * ky (pz U) * kz U) U := ⟨_, rfl⟩
    have e1 : dS (act (H * kx (py (pz U)) * ky (pz U)) (act (kz U) U)) (act (H * kx (py (pz U)) * ky (pz U)) (pz U)) ≤ 2 * Sw U := by
      rw [dS_act]; exact dist_z U
    have e2 : dS (act (H * kx (py (pz U))) (act (ky (pz U)) (pz U))) (act (H * kx (py (pz U))) (py (pz U))) ≤ 2 * Sw (pz U) := by
      rw [dS_act]; exact dist_y (pz U)
    have e3 : dS (act H (act (kx (py (pz U))) (py (pz U)))) (act H (px (py (pz U)))) ≤ 2 * Sw (py (pz U)) := by
      rw [dS_act]; exact dist_x (py (pz U))
    rw [act_act] at e1 e2 e3
    rw [← hV] at e1
    rw [W0] at e3
    have s1 := Sw_z U
    have s2 := Sw_y (pz U)
    have d : dS V (pl 1 A) ≤ 42 * Sw U := by
      have := dS_tri V (act (H * kx (py (pz U)) * ky (pz U)) (pz U)) (act (H * kx (py (pz U))) (py (pz U))) (pl 1 A)
      linarith
    have EV : EH (wq V) ≤ 6000 * Sw U := by
      have a := EH_close V (pl 1 A)
      have b := EH_pl A
      linarith
    have reV := near_re A V h1 (by linarith) (by linarith)
    have SV : Sw V = Sw U := by rw [hV, Sw_act]
    have mm : (((m + 1 : ℕ) : ℝ)) * Sw U ≤ ε / 50000 := by push_cast; exact hU
    obtain ⟨k, k1, k2, k3⟩ := R (m + 1) (by omega) V reV
      (by
        have : (((m + 1 : ℕ) : ℝ)) * EH (wq V) ≤ ((m + 1 : ℕ) : ℝ) * (6000 * Sw U) := mul_le_mul_of_nonneg_left EV (by positivity)
        linarith) (by rw [SV]; linarith)
    have eq : act k V = act (k * (H * kx (py (pz U)) * ky (pz U) * kz U)) U := by rw [hV, act_act]
    rw [eq] at k1 k2 k3
    rw [SV] at k3
    exact ⟨_, k1, k2, k3⟩

end P4
