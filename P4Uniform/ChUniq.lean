import P4Uniform.ChVol
import P4Uniform.ChHaar

/-!
# Uniqueness of the transverse representative up to constants
-/

open Quaternion Finset

namespace P4
variable {m : ℕ} {g : ℝ}

theorem abs_re_le (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ :=
  abs_le_of_sq_le_sq (by rw [norm_sq_im q]; nlinarith [sq_nonneg ‖q.im‖]) (norm_nonneg _)

/-- Real components of a quaternion. -/
def c4 (i : Fin 4) (q : ℍ[ℝ]) : ℝ := ![q.re, q.imI, q.imJ, q.imK] i

theorem c4_sub (i : Fin 4) (p q : ℍ[ℝ]) : c4 i (p - q) = c4 i p - c4 i q := by fin_cases i <;> simp [c4]
theorem sum_c4 (q : ℍ[ℝ]) : ‖q‖ ^ 2 = ∑ i, c4 i q ^ 2 := by rw [norm_sq_comp, Fin.sum_univ_four]; simp [c4]

/-- Dirichlet form of a quaternion field on the vertices. -/
noncomputable def Dk (k : Vx m → ℍ[ℝ]) : ℝ := ∑ e, ‖k (src e) - k (tgt e)‖ ^ 2

theorem Dk_nonneg (k : Vx m → ℍ[ℝ]) : 0 ≤ Dk k := sum_nonneg fun _ _ => sq_nonneg _

theorem vtx (hm : 1 ≤ m) (k : Vx m → ℍ[ℝ]) (h0 : ∑ v, k v = 0) : (∀ v, ‖k v‖ ^ 2 ≤ 162 * Dk k) ∧
    ∑ v, ‖k v‖ ^ 2 ≤ m ^ 2 * Dk k ∧ ∑ v, ‖k v‖ ^ 4 ≤ 4 * 3 ^ 8 * m * Dk k ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D : Fin 4 → ℝ, D = fun i => ∑ e, (c4 i (k (src e)) - c4 i (k (tgt e))) ^ 2 := ⟨_, rfl⟩
  have D0 : ∀ c, 0 ≤ D c := fun c => by rw [hD]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hG : Dk k = ∑ c, D c := by
    rw [hD, sum_comm]; unfold Dk; exact sum_congr rfl fun e _ => by rw [sum_c4]; simp only [c4_sub]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have z : ∀ i, ∑ v, c4 i (k v) = 0 := fun i => by
    have : ∀ s : Finset (Vx m), ∑ v ∈ s, c4 i (k v) = c4 i (∑ v ∈ s, k v) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => fin_cases i <;> simp [c4]
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih]; fin_cases i <;> simp [c4]
    rw [this, h0]; fin_cases i <;> simp [c4]
  have vb : ∀ c, ∑ v, c4 c (k v) ^ 2 ≤ m ^ 2 * D c ∧ ∑ v, c4 c (k v) ^ 6 ≤ 9 ^ 6 * 8 * D c ^ 3 := fun c => by
    have := vertex_bounds hm (fun v => c4 c (k v)) (z c)
    have e : ∑ e, dgr (fun v => c4 c (k v)) e ^ 2 = D c := by rw [hD]; exact sum_congr rfl fun e _ => by unfold dgr; ring
    rwa [e] at this
  have h2 := fun v => sum_c4 (k v)
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [h2, hG, mul_sum]
    refine sum_le_sum fun c _ => ?_
    have a : c4 c (k v) ^ 6 ≤ _ := (single_le_sum (f := fun v => c4 c (k v) ^ 6) (fun _ _ => by positivity) (mem_univ v)).trans (vb c).2
    refine le_of_pow_le_pow_left₀ three_ne_zero (mul_nonneg (by norm_num) (D0 c)) ?_
    calc (c4 c (k v) ^ 2) ^ 3 = c4 c (k v) ^ 6 := by ring
      _ ≤ _ := a
      _ = _ := by ring
  · simp only [h2]; rw [sum_comm, hG, mul_sum]; exact sum_le_sum fun c _ => (vb c).1
  · have q : ∀ c, ∑ v, c4 c (k v) ^ 4 ≤ 3 ^ 8 * m * D c ^ 2 := fun c => by
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun v => c4 c (k v)) fun v => c4 c (k v) ^ 3
      have e1 : ∑ v, c4 c (k v) * c4 c (k v) ^ 3 = ∑ v, c4 c (k v) ^ 4 := sum_congr rfl fun _ _ => by ring
      have e2 : ∑ v, (c4 c (k v) ^ 3) ^ 2 = ∑ v, c4 c (k v) ^ 6 := sum_congr rfl fun _ _ => by ring
      rw [e1, e2] at cs
      have := D0 c
      refine abs_le_of_sq_le_sq' (cs.trans ?_) (by positivity) |>.2
      calc _ ≤ (m ^ 2 * D c) * (9 ^ 6 * 8 * D c ^ 3) := mul_le_mul (vb c).1 (vb c).2 (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 9 ^ 6 * 8 * (m ^ 2 * D c ^ 4) := by ring
        _ ≤ (3 ^ 8) ^ 2 * (m ^ 2 * D c ^ 4) := by gcongr; norm_num
        _ = _ := by ring
    calc ∑ v, ‖k v‖ ^ 4 ≤ ∑ v, 4 * ∑ c, c4 c (k v) ^ 4 := sum_le_sum fun v _ => by
          have : ‖k v‖ ^ 4 = (∑ c, c4 c (k v) ^ 2) ^ 2 := by rw [← h2]; ring
          rw [this]
          have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4))) (f := fun c => c4 c (k v) ^ 2)
          refine this.trans (le_of_eq ?_)
          rw [card_univ, Fintype.card_fin]; push_cast; congr 1; exact sum_congr rfl fun _ _ => by ring
      _ = 4 * ∑ c, ∑ v, c4 c (k v) ^ 4 := by rw [← mul_sum, sum_comm]
      _ ≤ 4 * ∑ c, 3 ^ 8 * m * D c ^ 2 := by gcongr with c; exact q c
      _ = 4 * 3 ^ 8 * m * ∑ c, D c ^ 2 := by rw [← mul_sum]; ring
      _ ≤ _ := by
          rw [hG]; gcongr
          exact sum_sq_le_sq_sum_of_nonneg fun c _ => D0 c

theorem co_decomp {b : ℍ[ℝ]} (h : b.re = 0) : b = ∑ c, co c b • iq (Pi.single c 1) := by
  rw [Fin.sum_univ_three]; ext <;> simp [iq, co, h, Pi.single_apply]

/-- A transverse field is orthogonal to gradients, also after a constant left multiplication. -/
theorem trans_zero {b : Edge m → ℍ[ℝ]} (b0 : ∀ e, (b e).re = 0) (hb : ∀ c v, dvg (cw c b) v = 0) (a : ℍ[ℝ]) (k : Vx m → ℍ[ℝ]) :
    ∑ e, (b e * (a * (k (src e) - k (tgt e)))).re = 0 := by
  have e1 : ∀ e, (b e * (a * (k (src e) - k (tgt e)))).re
      = ∑ c, cw c b e * ((fun v => (iq (Pi.single c 1) * (a * k v)).re) (src e) - (fun v => (iq (Pi.single c 1) * (a * k v)).re) (tgt e)) := fun e => by
    have d := co_decomp (b0 e)
    conv_lhs => rw [d]
    rw [mul_sub, Fin.sum_univ_three, Fin.sum_univ_three]
    unfold cw
    simp only [add_mul, mul_sub, smul_mul_assoc, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul]
    ring
  simp only [e1]
  rw [sum_comm]
  exact sum_eq_zero fun c _ => orth_grad (hb c) fun v => (iq (Pi.single c 1) * (a * k v)).re

/-- The linear term of a gauge change of a transverse field is quadratically small. -/
theorem trans_lin (hm : 1 ≤ m) {b : Edge m → ℍ[ℝ]} (b0 : ∀ e, (b e).re = 0) (hb : ∀ c v, dvg (cw c b) v = 0) (k : Vx m → ℍ[ℝ]) :
    |∑ e, (b e * (star (k (tgt e)) * (k (src e) - k (tgt e)))).re| ≤ 300 * √(m * Cl b) * Dk k := by
  obtain ⟨a, ha⟩ : ∃ a : ℍ[ℝ], a = ((Fintype.card (Vx m) : ℝ)⁻¹) • ∑ v, k v := ⟨_, rfl⟩
  have hV : (Fintype.card (Vx m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨κ, hκ⟩ : ∃ κ : Vx m → ℍ[ℝ], κ = fun v => k v - a := ⟨_, rfl⟩
  have κ0 : ∑ v, κ v = 0 := by
    rw [hκ, sum_sub_distrib, sum_const, card_univ, ha, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hV, one_smul, sub_self]
  have dκ : ∀ e, k (src e) - k (tgt e) = κ (src e) - κ (tgt e) := fun e => by rw [hκ]; exact (sub_sub_sub_cancel_right _ _ _).symm
  have Dκ : Dk k = Dk κ := by unfold Dk; simp only [dκ]
  have D0 := Dk_nonneg κ
  have C0 := Cl_nonneg b
  have b4 := N4_le hm b b0
  have EC : EH b = Cl b := by rw [EH_eq]; unfold Dv; simp [hb]
  rw [EC] at b4
  have s : ∑ e, (b e * (star (k (tgt e)) * (k (src e) - k (tgt e)))).re = ∑ e, (b e * (star (κ (tgt e)) * (κ (src e) - κ (tgt e)))).re := by
    have z := trans_zero b0 hb (star a) k
    have : ∑ e, (b e * (star (κ (tgt e)) * (κ (src e) - κ (tgt e)))).re = ∑ e, (b e * (star (k (tgt e)) * (k (src e) - k (tgt e)))).re
        - ∑ e, (b e * (star a * (k (src e) - k (tgt e)))).re := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [← Quaternion.re_sub, ← dκ, hκ]; dsimp only
      rw [star_sub, sub_mul, mul_sub]
    rw [this, z, sub_zero]
  rw [s, Dκ]
  have v4 := (vtx hm κ κ0).2.2
  have t4 := (sum_src_tgt (f := fun v => ‖κ v‖ ^ 4) fun _ => by positivity).2
  have sm : (0 : ℝ) ≤ √m := Real.sqrt_nonneg _
  have mm : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (by positivity)
  have c1 : ∑ e, ‖b e‖ ^ 2 * ‖κ (tgt e)‖ ^ 2 ≤ (243 * √m * Cl b) * (281 * √m * Dk κ) := by
    refine cs2 _ _ (by positivity) (by positivity) ?_ ?_
    · calc ∑ e, (‖b e‖ ^ 2) ^ 2 = N4 b := sum_congr rfl fun _ _ => by ring
        _ ≤ _ := b4
        _ = _ := by rw [mul_pow, mul_pow, mm]; ring
    · calc ∑ e, (‖κ (tgt e)‖ ^ 2) ^ 2 = ∑ e, ‖κ (tgt e)‖ ^ 4 := sum_congr rfl fun _ _ => by ring
        _ ≤ 3 * (4 * 3 ^ 8 * m * Dk κ ^ 2) := t4.trans (by gcongr)
        _ ≤ 281 ^ 2 * (m * Dk κ ^ 2) := by have : 0 ≤ (m : ℝ) * Dk κ ^ 2 := by positivity
                                           linarith
        _ = _ := by rw [mul_pow, mul_pow, mm]; ring
  have c2 : (243 * √m * Cl b) * (281 * √m * Dk κ) ≤ (300 * √(m * Cl b) * √(Dk κ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt D0]
    have e : (243 * √(m : ℝ) * Cl b) * (281 * √m * Dk κ) = 68283 * (√m ^ 2 * Cl b * Dk κ) := by ring
    rw [e, mm]
    have : 0 ≤ (m : ℝ) * Cl b * Dk κ := by positivity
    linarith
  have c3 := cs2 (fun e => ‖b e‖ * ‖κ (tgt e)‖) (fun e => ‖κ (src e) - κ (tgt e)‖) (a := 300 * √(m * Cl b) * √(Dk κ)) (by positivity) (Real.sqrt_nonneg (Dk κ))
    (by simp only [mul_pow]; simpa only [mul_pow] using c1.trans c2) (by rw [Real.sq_sqrt D0]; exact le_rfl)
  calc _ ≤ ∑ e, ‖b e‖ * ‖κ (tgt e)‖ * ‖κ (src e) - κ (tgt e)‖ := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun e _ => by
        refine (abs_re_le _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, _root_.norm_star, mul_assoc]
    _ ≤ _ := c3
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt D0]

/-- Total defect from one. -/
noncomputable def df (U : Edge m → SU2) : ℝ := ∑ e, vS (U e)

theorem df_act (hm : 1 ≤ m) (hg : 0 < g) {b : Edge m → ℍ[ℝ]} (b0 : ∀ e, (b e).re = 0) (hb : ∀ c v, dvg (cw c b) v = 0)
    (bs : ∀ e, ‖g • b e‖ ≤ 1 / 2) (hs : 2000 * (g * √(m * Cl b)) ≤ 1) {U : Edge m → SU2} (hU : ∀ e, (U e : ℍ[ℝ]) = qs (g • b e))
    (k : Vx m → SU2) : df U + 1 / 4 * Dk (fun v => (k v : ℍ[ℝ])) ≤ df (act k U) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Vx m → ℍ[ℝ], κ = fun v => (k v : ℍ[ℝ]) := ⟨_, rfl⟩
  have n1 : ∀ v, ‖κ v‖ = 1 := fun v => by rw [hκ]; exact norm_eq_of_mem_sphere (k v)
  have uu : ∀ v, star (κ v) * κ v = 1 := fun v => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, n1]; norm_num
  rw [← hκ]
  have kκ : ∀ v, (k v : ℍ[ℝ]) = κ v := fun v => by rw [hκ]
  have L := trans_lin hm b0 hb κ
  have key : ∀ e, vS (U e) + 2 / 5 * ‖κ (src e) - κ (tgt e)‖ ^ 2 - g * (b e * (star (κ (tgt e)) * (κ (src e) - κ (tgt e)))).re ≤ vS (act k U e) := fun e => by
    obtain ⟨q, hq⟩ : ∃ q, q = star (κ (tgt e)) * κ (src e) := ⟨_, rfl⟩
    have q1 : ‖q‖ = 1 := by rw [hq, norm_mul, _root_.norm_star, n1, n1, one_mul]
    have e1 : ((act k U e : SU2) : ℍ[ℝ]).re = (qs (g • b e) * q).re := by
      rw [act_coe, hU, kκ, kκ]
      have h : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by simp only [Quaternion.re_mul]; ring
      rw [h, hq, ← mul_assoc, h, ← mul_assoc]
    have e2 : star (κ (tgt e)) * (κ (src e) - κ (tgt e)) = q - 1 := by rw [mul_sub, uu, hq]
    have e3 : ‖κ (src e) - κ (tgt e)‖ ^ 2 = 2 * (1 - q.re) := by
      have a : ‖star (κ (tgt e)) * (κ (src e) - κ (tgt e))‖ = ‖κ (src e) - κ (tgt e)‖ := by rw [norm_mul, _root_.norm_star, n1, one_mul]
      rw [← a, e2]
      have := norm_sq_comp q; have := norm_sq_comp (q - 1); rw [q1] at *; simp at *; nlinarith
    have r1 := sg_ge (bs e)
    have b1 := smul_re0 (g := g) (b0 e)
    have q2 : q.re ≤ 1 := by have := abs_re_le q; rw [q1] at this; exact (abs_le.1 this).2
    unfold vS
    rw [e1, e2, e3, hU, qs_re b1]
    have : (qs (g • b e) * q).re = sg (g • b e) * q.re + g * (b e * (q - 1)).re := by
      unfold qs; simp [b0 e]; ring
    rw [this]; nlinarith
  have tot := sum_le_sum fun e (_ : e ∈ univ) => key e
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at tot
  have D0 := Dk_nonneg κ
  have a := (abs_le.1 L).2
  have a2 := mul_le_mul_of_nonneg_left a hg.le
  have a3 : g * (300 * √(m * Cl b) * Dk κ) ≤ 3 / 20 * Dk κ := by
    calc _ = 3 / 20 * (2000 * (g * √(m * Cl b))) * Dk κ := by ring
      _ ≤ 3 / 20 * 1 * Dk κ := by gcongr
      _ = _ := by ring
  have DD : Dk κ = ∑ e, ‖κ (src e) - κ (tgt e)‖ ^ 2 := rfl
  rw [← DD] at tot; unfold df; linarith

theorem const_of_Dk (hm : 1 ≤ m) {k : Vx m → ℍ[ℝ]} (h : Dk k = 0) (v w : Vx m) : k v = k w := by
  obtain ⟨a, ha⟩ : ∃ a : ℍ[ℝ], a = ((Fintype.card (Vx m) : ℝ)⁻¹) • ∑ v, k v := ⟨_, rfl⟩
  have hV : (Fintype.card (Vx m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have κ0 : ∑ v, (k v - a) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, ha, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hV, one_smul, sub_self]
  have D : Dk (fun v => k v - a) = 0 := by rw [← h]; unfold Dk; simp
  have b := (vtx hm _ κ0).1
  rw [D] at b
  have : ∀ v, k v = a := fun v => by
    have := b v
    have : ‖k v - a‖ = 0 := by nlinarith [norm_nonneg (k v - a)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  rw [this v, this w]

/-- **Uniqueness.** Two transverse representatives differ by a constant gauge transformation. -/
theorem trans_unique (hm : 1 ≤ m) (hg : 0 < g) {b b' : Edge m → ℍ[ℝ]} (b0 : ∀ e, (b e).re = 0) (hb : ∀ c v, dvg (cw c b) v = 0)
    (bs : ∀ e, ‖g • b e‖ ≤ 1 / 2) (hs : 2000 * (g * √(m * Cl b)) ≤ 1) (b0' : ∀ e, (b' e).re = 0) (hb' : ∀ c v, dvg (cw c b') v = 0)
    (bs' : ∀ e, ‖g • b' e‖ ≤ 1 / 2) (hs' : 2000 * (g * √(m * Cl b')) ≤ 1) {U U' : Edge m → SU2}
    (hU : ∀ e, (U e : ℍ[ℝ]) = qs (g • b e)) (hU' : ∀ e, (U' e : ℍ[ℝ]) = qs (g • b' e)) {k : Vx m → SU2} (h : act k U = U') (v w : Vx m) : k v = k w := by
  have a := df_act hm hg b0 hb bs hs hU k
  rw [h] at a
  have h' : act k⁻¹ U' = U := by rw [← h]; funext e; simp [act, mul_assoc]
  have a' := df_act hm hg b0' hb' bs' hs' hU' k⁻¹
  rw [h'] at a'
  have D0 := Dk_nonneg fun v => (k v : ℍ[ℝ]); have D0' := Dk_nonneg fun v => ((k⁻¹) v : ℍ[ℝ])
  exact Subtype.ext (const_of_Dk hm (k := fun v => (k v : ℍ[ℝ])) (by linarith) v w)

end P4
