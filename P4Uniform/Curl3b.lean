import P4Uniform.Curl3

/-!
# Three normal modes at the lowest stiffness

`normal_modes3`: exactly three normal modes have `μ = 2 s₁²`, all others have `μ ≥ 3 s₁²`.
-/

open Finset Matrix

namespace P4

variable {m : ℕ}

/-- The low field in the plane `(x, z)`. -/
noncomputable def lowV (m : ℕ) : Edge m → ℝ
  | Sum.inl (i, _, k) => md m i * dv (md m) k
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (i, _, k)) => -(dv (md m) i * md m k)

/-- The low field in the plane `(y, z)`. -/
noncomputable def lowW (m : ℕ) : Edge m → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (_, j, k)) => md m j * dv (md m) k
  | Sum.inr (Sum.inr (_, j, k)) => -(dv (md m) j * md m k)

theorem dv_const0 (k : Fin (m + 1)) : dv (fun _ : Fin m => (0 : ℝ)) k = 0 := by
  simpa using dv_smul 0 (md m) k

theorem lowV_dvg (v : Vx m) : dvg (lowV m) v = 0 := by
  obtain ⟨i, j, k⟩ := v
  have a : dv (fun i => lowV m (ex i j k)) i = dv (md m) k * dv (md m) i := by
    rw [← dv_smul]; congr 1; funext i; simp [lowV, mul_comm]
  have b : dv (fun k => lowV m (ez i j k)) k = -dv (md m) i * dv (md m) k := by
    rw [← dv_smul]; congr 1; funext j; simp [lowV]
  have c : dv (fun j' => lowV m (ey i j' k)) j = 0 := dv_const0 j
  unfold dvg
  rw [a, b, c]; ring

theorem lowW_dvg (v : Vx m) : dvg (lowW m) v = 0 := by
  obtain ⟨i, j, k⟩ := v
  have a : dv (fun j => lowW m (ey i j k)) j = dv (md m) k * dv (md m) j := by
    rw [← dv_smul]; congr 1; funext i; simp [lowW, mul_comm]
  have b : dv (fun k => lowW m (ez i j k)) k = -dv (md m) j * dv (md m) k := by
    rw [← dv_smul]; congr 1; funext j; simp [lowW]
  have c : dv (fun i' => lowW m (ex i' j k)) i = 0 := dv_const0 i
  unfold dvg
  rw [a, b, c]; ring

theorem sum_dv_md_sq (m : ℕ) : ∑ k, dv (md m) k ^ 2 = s1sq m * ∑ i, md m i ^ 2 := by
  have := dv_adj (dv (md m)) (md m)
  simp only [gr_dv_md] at this
  rw [mul_sum]
  calc _ = ∑ k, dv (md m) k * dv (md m) k := sum_congr rfl fun _ _ => sq _
    _ = _ := by rw [this]; exact sum_congr rfl fun _ _ => by ring

theorem dv_md_pos (hm : 1 ≤ m) : 0 < ∑ k, dv (md m) k ^ 2 := by
  rw [sum_dv_md_sq]
  exact mul_pos (s1sq_pos hm) (sum_pos (fun i _ => pow_pos (md_pos i) 2) ⟨⟨0, hm⟩, mem_univ _⟩)

theorem lowV_curl (m : ℕ) : ∑ f, curl (lowV m) f ^ 2 = 2 * s1sq m * ∑ e, lowV m e ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, md m i ^ 2 := ⟨_, rfl⟩
  have hN : ∑ k, dv (md m) k ^ 2 = s1sq m * S := by rw [hS, sum_dv_md_sq]
  have hc1 : ∀ i j k, curl (lowV m) (Sum.inl (i, j, k)) = 0 := by
    intro i j k; rw [curl_eq]; simp [fedge, lowV]
  have hc3 : ∀ i j k, curl (lowV m) (Sum.inr (Sum.inr (i, j, k))) = 0 := by
    intro i j k; rw [curl_eq]; simp [fedge, lowV]
  have hc2 : ∀ i j k, curl (lowV m) (Sum.inr (Sum.inl (i, j, k))) = -(2 * s1sq m) * (md m i * md m k) := by
    intro i j k
    have a := gr_dv_md i
    have b := gr_dv_md k
    unfold gr at a b
    rw [curl_eq]; simp [fedge, lowV]
    linear_combination (-md m k) * a - md m i * b
  rw [sum_face, sum_edge]
  simp only [Fintype.sum_prod_type, hc1, hc2, hc3]
  have q1 : ∑ i, ∑ j, ∑ k, lowV m (Sum.inl (i, j, k)) ^ 2 = (m + 1) * (S * (s1sq m * S)) := by
    simp only [lowV, mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [hN, ← sum_mul, ← hS]; push_cast; ring
  have q3 : ∑ i, ∑ j, ∑ k, lowV m (Sum.inr (Sum.inr (i, j, k))) ^ 2 = (m + 1) * (S * (s1sq m * S)) := by
    simp only [lowV, neg_sq, mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [← hS, ← sum_mul, hN]; push_cast; ring
  have q2 : ∑ i, ∑ j, ∑ k, lowV m (Sum.inr (Sum.inl (i, j, k))) ^ 2 = 0 := by simp [lowV]
  rw [q1, q2, q3]
  simp only [mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, ← hS]
  push_cast; simp; ring

theorem lowW_curl (m : ℕ) : ∑ f, curl (lowW m) f ^ 2 = 2 * s1sq m * ∑ e, lowW m e ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, md m i ^ 2 := ⟨_, rfl⟩
  have hN : ∑ k, dv (md m) k ^ 2 = s1sq m * S := by rw [hS, sum_dv_md_sq]
  have hc1 : ∀ i j k, curl (lowW m) (Sum.inl (i, j, k)) = 0 := by
    intro i j k; rw [curl_eq]; simp [fedge, lowW]
  have hc2 : ∀ i j k, curl (lowW m) (Sum.inr (Sum.inl (i, j, k))) = 0 := by
    intro i j k; rw [curl_eq]; simp [fedge, lowW]
  have hc3 : ∀ i j k, curl (lowW m) (Sum.inr (Sum.inr (i, j, k))) = -(2 * s1sq m) * (md m j * md m k) := by
    intro i j k
    have a := gr_dv_md j
    have b := gr_dv_md k
    unfold gr at a b
    rw [curl_eq]; simp [fedge, lowW]
    linear_combination (-md m k) * a - md m j * b
  rw [sum_face, sum_edge]
  simp only [Fintype.sum_prod_type, hc1, hc2, hc3]
  have q2 : ∑ i, ∑ j, ∑ k, lowW m (Sum.inr (Sum.inl (i, j, k))) ^ 2 = (m + 1) * (S * (s1sq m * S)) := by
    simp only [lowW, mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [hN, ← sum_mul, ← hS]; push_cast; ring
  have q3 : ∑ i, ∑ j, ∑ k, lowW m (Sum.inr (Sum.inr (i, j, k))) ^ 2 = (m + 1) * (S * (s1sq m * S)) := by
    simp only [lowW, neg_sq, mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [← hS, ← sum_mul, hN]; push_cast; ring
  have q1 : ∑ i, ∑ j, ∑ k, lowW m (Sum.inl (i, j, k)) ^ 2 = 0 := by simp [lowW]
  rw [q1, q2, q3]
  simp only [mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, ← hS]
  push_cast; simp; ring

theorem lowV_ne (hm : 1 ≤ m) : 0 < ∑ e, lowV m e ^ 2 := by
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin (m + 1))), 0 < dv (md m) j ^ 2 :=
    exists_lt_of_sum_lt (by simpa using dv_md_pos hm)
  have h2 : 0 < lowV m (ex ⟨0, hm⟩ 0 j) ^ 2 := by
    simp only [lowV, mul_pow]; exact mul_pos (pow_pos (md_pos _) 2) hj
  exact lt_of_lt_of_le h2 (single_le_sum (f := fun e => lowV m e ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _))

theorem lowW_ne (hm : 1 ≤ m) : 0 < ∑ e, lowW m e ^ 2 := by
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin (m + 1))), 0 < dv (md m) j ^ 2 :=
    exists_lt_of_sum_lt (by simpa using dv_md_pos hm)
  have h2 : 0 < lowW m (ey 0 ⟨0, hm⟩ j) ^ 2 := by
    simp only [lowW, mul_pow]; exact mul_pos (pow_pos (md_pos _) 2) hj
  exact lt_of_lt_of_le h2 (single_le_sum (f := fun e => lowW m e ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _))

theorem low_UV (m : ℕ) : ∑ e, lowU m e * lowV m e = 0 := by
  rw [sum_edge3]; simp only [lowU, lowV, zero_mul, mul_zero, sum_const_zero, add_zero]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  simp only [← mul_sum, sum_dv, mul_zero]

theorem low_UW (m : ℕ) : ∑ e, lowU m e * lowW m e = 0 := by
  rw [sum_edge3]; simp only [lowU, lowW, zero_mul, mul_zero, sum_const_zero, add_zero, zero_add]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  simp only [← mul_sum, sum_dv, mul_zero]

theorem low_VW (m : ℕ) : ∑ e, lowV m e * lowW m e = 0 := by
  rw [sum_edge3]; simp only [lowV, lowW, zero_mul, mul_zero, sum_const_zero, zero_add]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  simp only [neg_mul, sum_neg_distrib, mul_assoc, ← sum_mul, sum_dv, zero_mul, neg_zero]

/-- Second gap of the curl. -/
theorem curl_gap3 (hm : 1 ≤ m) (u : Edge m → ℝ) (hd : ∀ v, dvg u v = 0)
    (oU : ∑ e, lowU m e * u e = 0) (oV : ∑ e, lowV m e * u e = 0) (oW : ∑ e, lowW m e * u e = 0) :
    3 * s1sq m * ∑ e, u e ^ 2 ≤ ∑ f, curl u f ^ 2 := by
  have w := weitz u
  simp only [hd] at w
  have sp := s1sq_pos hm
  have z1 : ∀ i, ∑ j, ∑ k, u (ex i j k) = 0 := by
    refine dv_zero hm (A := fun i => ∑ j, ∑ k, u (ex i j k)) fun i => ?_
    rw [dv_sum]
    simp only [dv_sum]
    have := sum_congr rfl fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) =>
      sum_congr rfl fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) => hd (i, j, k)
    simp only [dvg, sum_add_distrib, sum_dv, sum_const_zero, add_zero] at this
    rw [sum_comm (f := fun j k => dv (fun j => u (ey i j k)) j)] at this
    simpa only [sum_dv, sum_const_zero, add_zero] using this
  have z2 : ∀ j, ∑ i, ∑ k, u (ey i j k) = 0 := by
    refine dv_zero hm (A := fun j => ∑ i, ∑ k, u (ey i j k)) fun j => ?_
    rw [dv_sum]
    simp only [dv_sum]
    have := sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) =>
      sum_congr rfl fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) => hd (i, j, k)
    simp only [dvg, sum_add_distrib, sum_dv, sum_const_zero, add_zero] at this
    rw [sum_comm (f := fun i k => dv (fun i => u (ex i j k)) i)] at this
    simpa only [sum_dv, sum_const_zero, zero_add] using this
  have z3 : ∀ k, ∑ i, ∑ j, u (ez i j k) = 0 := by
    refine dv_zero hm (A := fun k => ∑ i, ∑ j, u (ez i j k)) fun k => ?_
    rw [dv_sum]
    simp only [dv_sum]
    have := sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) =>
      sum_congr rfl fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) => hd (i, j, k)
    simp only [dvg, sum_add_distrib, sum_dv, sum_const_zero, add_zero] at this
    rw [sum_comm (f := fun i j => dv (fun i => u (ex i j k)) i)] at this
    simpa only [sum_dv, sum_const_zero, zero_add] using this
  have g : ∀ i : Fin m, dv (md m) i.succ = dv (md m) i.castSucc + s1sq m * md m i := fun i => by
    have := gr_dv_md i; unfold gr at this; linarith
  have xy : ∑ i, ∑ j, ∑ k, md m i * dv (md m) j * u (ex i j k) = 0
      ∧ ∑ i, ∑ j, ∑ k, md m j * dv (md m) i * u (ey i j k) = 0 := by
    have t := grad_adj u fun v => dv (md m) v.1 * dv (md m) v.2.1
    simp only [hd, mul_zero, sum_const_zero, neg_zero] at t
    rw [sum_edge3] at t oU
    have e1 : ∀ i j k, u (ex i j k) * (dv (md m) (src (ex i j k)).1 * dv (md m) (src (ex i j k)).2.1
        - dv (md m) (tgt (ex i j k)).1 * dv (md m) (tgt (ex i j k)).2.1)
        = -s1sq m * (md m i * dv (md m) j * u (ex i j k)) := fun i j k => by
      simp only [src, tgt, g]; ring
    have e2 : ∀ i j k, u (ey i j k) * (dv (md m) (src (ey i j k)).1 * dv (md m) (src (ey i j k)).2.1
        - dv (md m) (tgt (ey i j k)).1 * dv (md m) (tgt (ey i j k)).2.1)
        = -s1sq m * (md m j * dv (md m) i * u (ey i j k)) := fun i j k => by
      simp only [src, tgt, g]; ring
    have e3 : ∀ i j k, u (ez i j k) * (dv (md m) (src (ez i j k)).1 * dv (md m) (src (ez i j k)).2.1
        - dv (md m) (tgt (ez i j k)).1 * dv (md m) (tgt (ez i j k)).2.1) = 0 := fun i j k => by
      simp only [src, tgt]; ring
    have f2 : ∀ i j k, lowU m (ey i j k) * u (ey i j k)
        = -1 * (md m j * dv (md m) i * u (ey i j k)) := fun i j k => by simp only [lowU]; ring
    have f1 : ∀ i j k, lowU m (ex i j k) * u (ex i j k)
        = md m i * dv (md m) j * u (ex i j k) := fun i j k => rfl
    have f3 : ∀ i j k, lowU m (ez i j k) * u (ez i j k) = 0 := fun i j k => zero_mul _
    simp only [e1, e2, e3, sum_const_zero, add_zero] at t
    simp only [f1, f2, f3, sum_const_zero, add_zero] at oU
    simp only [← mul_sum (a := -s1sq m)] at t
    simp only [← mul_sum (a := (-1 : ℝ))] at oU
    constructor <;> refine (mul_eq_zero.1 (?_ : s1sq m * _ = 0)).resolve_left sp.ne' <;>
      nlinarith [t, oU]
  have xz : ∑ i, ∑ j, ∑ k, md m i * dv (md m) k * u (ex i j k) = 0
      ∧ ∑ i, ∑ j, ∑ k, md m k * dv (md m) i * u (ez i j k) = 0 := by
    have t := grad_adj u fun v => dv (md m) v.1 * dv (md m) v.2.2
    simp only [hd, mul_zero, sum_const_zero, neg_zero] at t
    rw [sum_edge3] at t oV
    have e1 : ∀ i j k, u (ex i j k) * (dv (md m) (src (ex i j k)).1 * dv (md m) (src (ex i j k)).2.2
        - dv (md m) (tgt (ex i j k)).1 * dv (md m) (tgt (ex i j k)).2.2)
        = -s1sq m * (md m i * dv (md m) k * u (ex i j k)) := fun i j k => by
      simp only [src, tgt, g]; ring
    have e2 : ∀ i j k, u (ez i j k) * (dv (md m) (src (ez i j k)).1 * dv (md m) (src (ez i j k)).2.2
        - dv (md m) (tgt (ez i j k)).1 * dv (md m) (tgt (ez i j k)).2.2)
        = -s1sq m * (md m k * dv (md m) i * u (ez i j k)) := fun i j k => by
      simp only [src, tgt, g]; ring
    have e3 : ∀ i j k, u (ey i j k) * (dv (md m) (src (ey i j k)).1 * dv (md m) (src (ey i j k)).2.2
        - dv (md m) (tgt (ey i j k)).1 * dv (md m) (tgt (ey i j k)).2.2) = 0 := fun i j k => by
      simp only [src, tgt]; ring
    have f2 : ∀ i j k, lowV m (ez i j k) * u (ez i j k)
        = -1 * (md m k * dv (md m) i * u (ez i j k)) := fun i j k => by simp only [lowV]; ring
    have f1 : ∀ i j k, lowV m (ex i j k) * u (ex i j k)
        = md m i * dv (md m) k * u (ex i j k) := fun i j k => rfl
    have f3 : ∀ i j k, lowV m (ey i j k) * u (ey i j k) = 0 := fun i j k => zero_mul _
    simp only [e1, e2, e3, sum_const_zero, zero_add] at t
    simp only [f1, f2, f3, sum_const_zero, zero_add] at oV
    simp only [← mul_sum (a := -s1sq m)] at t
    simp only [← mul_sum (a := (-1 : ℝ))] at oV
    constructor <;> refine (mul_eq_zero.1 (?_ : s1sq m * _ = 0)).resolve_left sp.ne' <;>
      nlinarith [t, oV]
  have yz : ∑ i, ∑ j, ∑ k, md m j * dv (md m) k * u (ey i j k) = 0
      ∧ ∑ i, ∑ j, ∑ k, md m k * dv (md m) j * u (ez i j k) = 0 := by
    have t := grad_adj u fun v => dv (md m) v.2.1 * dv (md m) v.2.2
    simp only [hd, mul_zero, sum_const_zero, neg_zero] at t
    rw [sum_edge3] at t oW
    have e1 : ∀ i j k, u (ey i j k) * (dv (md m) (src (ey i j k)).2.1 * dv (md m) (src (ey i j k)).2.2
        - dv (md m) (tgt (ey i j k)).2.1 * dv (md m) (tgt (ey i j k)).2.2)
        = -s1sq m * (md m j * dv (md m) k * u (ey i j k)) := fun i j k => by
      simp only [src, tgt, g]; ring
    have e2 : ∀ i j k, u (ez i j k) * (dv (md m) (src (ez i j k)).2.1 * dv (md m) (src (ez i j k)).2.2
        - dv (md m) (tgt (ez i j k)).2.1 * dv (md m) (tgt (ez i j k)).2.2)
        = -s1sq m * (md m k * dv (md m) j * u (ez i j k)) := fun i j k => by
      simp only [src, tgt, g]; ring
    have e3 : ∀ i j k, u (ex i j k) * (dv (md m) (src (ex i j k)).2.1 * dv (md m) (src (ex i j k)).2.2
        - dv (md m) (tgt (ex i j k)).2.1 * dv (md m) (tgt (ex i j k)).2.2) = 0 := fun i j k => by
      simp only [src, tgt]; ring
    have f2 : ∀ i j k, lowW m (ez i j k) * u (ez i j k)
        = -1 * (md m k * dv (md m) j * u (ez i j k)) := fun i j k => by simp only [lowW]; ring
    have f1 : ∀ i j k, lowW m (ey i j k) * u (ey i j k)
        = md m j * dv (md m) k * u (ey i j k) := fun i j k => rfl
    have f3 : ∀ i j k, lowW m (ex i j k) * u (ex i j k) = 0 := fun i j k => zero_mul _
    simp only [e1, e2, e3, sum_const_zero, zero_add] at t
    simp only [f1, f2, f3, sum_const_zero, zero_add] at oW
    simp only [← mul_sum (a := -s1sq m)] at t
    simp only [← mul_sum (a := (-1 : ℝ))] at oW
    constructor <;> refine (mul_eq_zero.1 (?_ : s1sq m * _ = 0)).resolve_left sp.ne' <;>
      nlinarith [t, oW]
  have kij : ∀ {a b c : ℕ} (G : Fin a → Fin b → Fin c → ℝ),
      ∑ k, ∑ i, ∑ j, G i j k = ∑ i, ∑ j, ∑ k, G i j k := fun G => by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
  have a1 := one_dir3 (fun i j k => u (ex i j k)) z1 xy.1 xz.1
  have a2 := one_dir3 (fun j i k => u (ey i j k)) z2 (by rw [sum_comm]; exact xy.2)
    (by rw [sum_comm]; exact yz.1)
  have a3 := one_dir3 (fun k i j => u (ez i j k)) z3
    ((kij fun i j k => md m k * dv (md m) i * u (ez i j k)).trans xz.2)
    ((kij fun i j k => md m k * dv (md m) j * u (ez i j k)).trans yz.2)
  have e : ∑ e, u e ^ 2 = ∑ i, ∑ j, ∑ k, u (ex i j k) ^ 2 + (∑ j, ∑ i, ∑ k, u (ey i j k) ^ 2
      + ∑ k, ∑ i, ∑ j, u (ez i j k) ^ 2) := by
    rw [sum_edge]
    simp only [Fintype.sum_prod_type]
    congr 2
    · exact sum_comm
    · rw [sum_congr rfl fun i _ => sum_comm]; exact sum_comm
  rw [e]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero] at w
  rw [w]
  linarith

/-! ### Counting -/

/-- Three orthogonal low vectors and a gap on their complement. -/
theorem count3 {W : Type*} [Fintype W] [DecidableEq W] {μ : W → ℝ} {s : ℝ} (hs : 0 < s) (x : Fin 3 → W → ℝ)
    (ho : ∀ a b, a ≠ b → ∑ c, x a c * x b c = 0) (hn : ∀ a, 0 < ∑ c, x a c ^ 2)
    (hl : ∀ a, ∑ c, μ c * x a c ^ 2 = 2 * s * ∑ c, x a c ^ 2) (lo : ∀ c, 2 * s ≤ μ c)
    (gap : ∀ z : W → ℝ, (∀ a, ∑ c, x a c * z c = 0) → 3 * s * ∑ c, z c ^ 2 ≤ ∑ c, μ c * z c ^ 2) :
    ∃ i : Fin 3 → W, Function.Injective i ∧ (∀ a, μ (i a) = 2 * s) ∧ ∀ c, c ∉ Set.range i → 3 * s ≤ μ c := by
  have supp : ∀ a c, μ c ≠ 2 * s → x a c = 0 := by
    intro a c hc
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun i => μ i * x a i ^ 2 - 2 * s * x a i ^ 2) (fun i _ => by
        have := lo i; rw [← sub_mul]; exact mul_nonneg (by linarith) (sq_nonneg _))).1
      (by rw [sum_sub_distrib, hl, ← mul_sum, sub_self]) c (mem_univ c)
    rw [← sub_mul] at hz
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 hc))
  have hK : 3 ≤ Fintype.card {c // μ c = 2 * s} := by
    by_contra hlt
    have := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (Matrix.of fun (c : {c // μ c = 2 * s}) a => x a c).mulVecLin) (by simpa using hlt)
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    refine ht0 (funext fun b => ?_)
    have h1 : ∀ c, ∑ a, x a c * t a = 0 := fun c => by
      by_cases hc : μ c = 2 * s
      · exact congrFun (LinearMap.mem_ker.1 ht) ⟨c, hc⟩
      · exact sum_eq_zero fun a _ => by rw [supp a c hc, zero_mul]
    have h2 : ∑ c, x b c * ∑ a, x a c * t a = (∑ c, x b c ^ 2) * t b := by
      simp only [mul_sum]
      rw [sum_comm, sum_eq_single b]
      · rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      · intro a _ hab
        have := ho b a (Ne.symm hab)
        calc _ = (∑ c, x b c * x a c) * t a := by
              rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [this, zero_mul]
      · simp
    simp only [h1, mul_zero, sum_const_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (hn b).ne'
  have hF : Fintype.card {c // μ c < 3 * s} ≤ 3 := by
    by_contra hlt
    have := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (Matrix.of fun a (c : {c // μ c < 3 * s}) => x a c).mulVecLin) (by simpa using hlt)
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    obtain ⟨z, hz⟩ : ∃ z : W → ℝ, z = fun c => if h : μ c < 3 * s then t ⟨c, h⟩ else 0 := ⟨_, rfl⟩
    have zt : ∀ c : {c // μ c < 3 * s}, z c = t c := fun c => by rw [hz]; simp [c.2]
    have zn : ∀ c, ¬ μ c < 3 * s → z c = 0 := fun c h => by rw [hz]; simp [h]
    have g := gap z fun a => by
      have h1 : ∑ c : {c // μ c < 3 * s}, x a c * t c = 0 := congrFun (LinearMap.mem_ker.1 ht) a
      rw [← h1]
      have h2 := Fintype.sum_subtype_add_sum_subtype (fun c => μ c < 3 * s) fun c => x a c * z c
      rw [← h2, sum_eq_zero fun (c : {c // ¬ μ c < 3 * s}) _ => by rw [zn c c.2, mul_zero], add_zero]
      exact sum_congr rfl fun c _ => by rw [zt]
    obtain ⟨c0, hc0⟩ := Function.ne_iff.1 ht0
    have : ∑ c, μ c * z c ^ 2 < ∑ c, 3 * s * z c ^ 2 := by
      refine sum_lt_sum (fun c _ => ?_) ⟨c0, mem_univ _, ?_⟩
      · by_cases h : μ c < 3 * s
        · exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
        · rw [zn c h]; simp
      · rw [zt]
        have : t c0 ≠ 0 := hc0
        exact mul_lt_mul_of_pos_right c0.2 (by positivity)
    rw [← mul_sum] at this
    linarith
  have sub : ∀ c, μ c = 2 * s → μ c < 3 * s := fun c h => by rw [h]; linarith
  have inj : Function.Injective fun c : {c // μ c = 2 * s} => (⟨c, sub c c.2⟩ : {c // μ c < 3 * s}) :=
    fun a b h => Subtype.ext (congrArg (fun z => (z : {c // μ c < 3 * s}).1) h)
  have le := Fintype.card_le_of_injective _ inj
  have c3 : Fintype.card {c // μ c = 2 * s} = 3 := by omega
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by omega⟩
  obtain ⟨E⟩ : Nonempty (Fin 3 ≃ {c // μ c = 2 * s}) := ⟨(Fintype.equivFinOfCardEq c3).symm⟩
  refine ⟨fun a => E a, fun a b h => E.injective (Subtype.ext h), fun a => (E a).2, fun c hc => ?_⟩
  by_contra h
  obtain ⟨d, hd⟩ := bij.2 ⟨c, not_le.1 h⟩
  exact hc ⟨E.symm d, by simpa using congrArg Subtype.val hd⟩

/-- **Normal modes, with multiplicity.** -/
theorem normal_modes3 (hm : 1 ≤ m) : ∃ (A : Matrix (Chord m) (Chord m) ℝ) (μ : Chord m → ℝ)
    (i : Fin 3 → Chord m), A * Aᵀ = Sg m ∧ (∀ x, ∑ f, (Fr m *ᵥ (A *ᵥ x)) f ^ 2 = ∑ i, μ i * x i ^ 2)
      ∧ (∀ i, 2 * s1sq m ≤ μ i) ∧ Function.Injective i ∧ (∀ a, μ (i a) = 2 * s1sq m)
      ∧ ∀ c, c ∉ Set.range i → 3 * s1sq m ≤ μ c := by
  obtain ⟨A, μ, h1, h3, lo, -⟩ := normal_modes hm
  have hdet : IsUnit A.det := by
    have := (Sg_posDef (m := m)).det_pos
    rw [← h1, det_mul, det_transpose] at this
    exact isUnit_iff_ne_zero.2 fun h => by simp [h] at this
  have hAt : IsUnit (Aᵀ).det := by rwa [det_transpose]
  have h5 : ∀ y, A *ᵥ (Aᵀ *ᵥ y) = Sg m *ᵥ y := fun y => by rw [mulVec_mulVec, h1]
  -- divergence-free fields and mode coordinates
  have back : ∀ u : Edge m → ℝ, (∀ v, dvg u v = 0) → ∃ y, u = (Br m)ᵀ *ᵥ y := by
    intro u hu
    have hN := Nr_of_dvg hu
    refine ⟨(Jr m)ᵀ *ᵥ u, ?_⟩
    have : ((Br m)ᵀ * (Jr m)ᵀ + (Tr m)ᵀ * (Nr m)ᵀ) *ᵥ u = u := by
      rw [← transpose_mul, ← transpose_mul, ← transpose_add, JrBr, transpose_one, one_mulVec]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hN, mulVec_zero, add_zero] at this
    exact this.symm
  have iso : ∀ y y' : Chord m → ℝ,
      ∑ c, (Aᵀ *ᵥ y) c * (Aᵀ *ᵥ y') c = ∑ e, ((Br m)ᵀ *ᵥ y) e * ((Br m)ᵀ *ᵥ y') e := by
    intro y y'
    have a : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y') = y ⬝ᵥ Sg m *ᵥ y' := by
      rw [← h5, dotProduct_mulVec y, ← mulVec_transpose]
    have b : ((Br m)ᵀ *ᵥ y) ⬝ᵥ ((Br m)ᵀ *ᵥ y') = y ⬝ᵥ Sg m *ᵥ y' := by
      have : Sg m *ᵥ y' = Br m *ᵥ ((Br m)ᵀ *ᵥ y') := by rw [mulVec_mulVec]; rfl
      rw [this, dotProduct_mulVec y, ← mulVec_transpose]
    exact a.trans b.symm
  have iso2 : ∀ y : Chord m → ℝ, ∑ c, (Aᵀ *ᵥ y) c ^ 2 = ∑ e, ((Br m)ᵀ *ᵥ y) e ^ 2 := fun y => by
    simpa only [sq] using iso y y
  have cur : ∀ y : Chord m → ℝ, ∑ c, μ c * (Aᵀ *ᵥ y) c ^ 2 = ∑ f, curl ((Br m)ᵀ *ᵥ y) f ^ 2 := fun y => by
    have : Sg m *ᵥ y = Br m *ᵥ ((Br m)ᵀ *ᵥ y) := by rw [mulVec_mulVec]; rfl
    rw [← h3, h5, this]; simp only [Fr_Br]
  have dv0 : ∀ y v, dvg ((Br m)ᵀ *ᵥ y) v = 0 := fun y => dvg_of_Nr (by
    rw [mulVec_mulVec, ← transpose_mul, Br_N, transpose_zero, zero_mulVec])
  obtain ⟨yU, hU⟩ := back (lowU m) lowU_dvg
  obtain ⟨yV, hV⟩ := back (lowV m) lowV_dvg
  obtain ⟨yW, hW⟩ := back (lowW m) lowW_dvg
  have sw : ∀ p q : Edge m → ℝ, ∑ e, p e * q e = 0 → ∑ e, q e * p e = 0 := fun p q h => by
    rw [← h]; exact sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨i, a, b, c⟩ := count3 (μ := μ) (s1sq_pos hm) (fun a => Aᵀ *ᵥ (![yU, yV, yW] a))
    (fun a b hab => by
      rw [iso]
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | skip
      · change ∑ e, ((Br m)ᵀ *ᵥ yU) e * ((Br m)ᵀ *ᵥ yV) e = 0; rw [← hU, ← hV]; exact low_UV m
      · change ∑ e, ((Br m)ᵀ *ᵥ yU) e * ((Br m)ᵀ *ᵥ yW) e = 0; rw [← hU, ← hW]; exact low_UW m
      · change ∑ e, ((Br m)ᵀ *ᵥ yV) e * ((Br m)ᵀ *ᵥ yU) e = 0; rw [← hU, ← hV]; exact sw _ _ (low_UV m)
      · change ∑ e, ((Br m)ᵀ *ᵥ yV) e * ((Br m)ᵀ *ᵥ yW) e = 0; rw [← hV, ← hW]; exact low_VW m
      · change ∑ e, ((Br m)ᵀ *ᵥ yW) e * ((Br m)ᵀ *ᵥ yU) e = 0; rw [← hU, ← hW]; exact sw _ _ (low_UW m)
      · change ∑ e, ((Br m)ᵀ *ᵥ yW) e * ((Br m)ᵀ *ᵥ yV) e = 0; rw [← hV, ← hW]; exact sw _ _ (low_VW m))
    (fun a => by
      rw [iso2]
      fin_cases a
      · change 0 < ∑ e, ((Br m)ᵀ *ᵥ yU) e ^ 2; rw [← hU]; exact lowU_ne hm
      · change 0 < ∑ e, ((Br m)ᵀ *ᵥ yV) e ^ 2; rw [← hV]; exact lowV_ne hm
      · change 0 < ∑ e, ((Br m)ᵀ *ᵥ yW) e ^ 2; rw [← hW]; exact lowW_ne hm)
    (fun a => by
      rw [iso2, cur]
      fin_cases a
      · change ∑ f, curl ((Br m)ᵀ *ᵥ yU) f ^ 2 = _ * ∑ e, ((Br m)ᵀ *ᵥ yU) e ^ 2; rw [← hU]; exact lowU_curl m
      · change ∑ f, curl ((Br m)ᵀ *ᵥ yV) f ^ 2 = _ * ∑ e, ((Br m)ᵀ *ᵥ yV) e ^ 2; rw [← hV]; exact lowV_curl m
      · change ∑ f, curl ((Br m)ᵀ *ᵥ yW) f ^ 2 = _ * ∑ e, ((Br m)ᵀ *ᵥ yW) e ^ 2; rw [← hW]; exact lowW_curl m)
    lo
    (fun z hz => by
      obtain ⟨y, rfl⟩ : ∃ y, z = Aᵀ *ᵥ y :=
        ⟨(Aᵀ)⁻¹ *ᵥ z, by rw [mulVec_mulVec, mul_nonsing_inv _ hAt, one_mulVec]⟩
      simp only [iso] at hz
      rw [iso2, cur]
      refine curl_gap3 hm _ (dv0 y) ?_ ?_ ?_
      · rw [hU]; exact hz 0
      · rw [hV]; exact hz 1
      · rw [hW]; exact hz 2)
  exact ⟨A, μ, i, h1, h3, lo, a, b, c⟩

end P4
