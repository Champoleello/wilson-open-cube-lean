import P4Uniform.KnPt

/-!
# The temporal exponent controls the quadratic form
-/

open Finset Quaternion

namespace P4
variable {m : ℕ} {g A B : ℝ} (n : NC m)

/-- Square of the temporal field. -/
def Nl (s : S3p m) : ℝ := ∑ j, (s (.inr (.inl j)) - s (.inl j)) ^ 2 + ∑ t, s (.inr (.inr t)) ^ 2

theorem Nl_eq (s : S3p m) : Nl s = ∑ e, ∑ c, Zt n (.inr e) (cl3 c s) ^ 2 := by
  rw [sum_comm]
  have : ∀ c, ∑ e, Zt n (.inr e) (cl3 c s) ^ 2 = ∑ k : Chord m, (s (.inr (.inl (k, c))) - s (.inl (k, c))) ^ 2 + ∑ t : Tl m, s (.inr (.inr (t, c))) ^ 2 := fun c => by
    simp only [Zt_link]; exact link_sq n (cl3 c s)
  simp only [this, sum_add_distrib]
  unfold Nl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  congr 1; exact sum_comm

theorem word_low {p1 p2 p3 p4 : ℍ[ℝ]} (h1 : p1.re = 0) (h2 : p2.re = 0) (h3 : p3.re = 0) (h4 : p4.re = 0)
    (b1 : ‖p1‖ ≤ 1) (b2 : ‖p2‖ ≤ 1) (b3 : ‖p3‖ ≤ 1) (b4 : ‖p4‖ ≤ 1) :
    ‖p1 + p2 + p3 + p4‖ ^ 2 / 4 - 49 * (‖p1‖ ^ 4 + ‖p2‖ ^ 4 + ‖p3‖ ^ 4 + ‖p4‖ ^ 4) ≤ 1 - (qs p1 * qs p2 * qs p3 * qs p4).re := by
  have e := (abs_le.1 (word_exp h1 h2 h3 h4 b1 b2 b3 b4)).1
  obtain ⟨z, hz⟩ : ∃ z, z = p1 + p2 + p3 + p4 := ⟨_, rfl⟩
  have z0 : z.re = 0 := by rw [hz]; simp [h1, h2, h3, h4]
  rw [← hz] at e ⊢
  have d := fun {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) => (abs_le.1 (dq_le z0 hp hq)).1
  have d1 := d h1 h2; have d2 := d h1 h3; have d3 := d h1 h4; have d4 := d h2 h3; have d5 := d h2 h4; have d6 := d h3 h4
  have n1 := norm_nonneg p1; have n2 := norm_nonneg p2; have n3 := norm_nonneg p3; have n4 := norm_nonneg p4
  have nz := norm_nonneg z
  generalize ‖p1‖ = a at *; generalize ‖p2‖ = b at *; generalize ‖p3‖ = c at *; generalize ‖p4‖ = f at *; generalize ‖z‖ = w at *
  have s1 : a * b + a * c + a * f + b * c + b * f + c * f ≤ 3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2 + f ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - f), sq_nonneg (b - c), sq_nonneg (b - f), sq_nonneg (c - f)]
  have s2 : (a ^ 2 + b ^ 2 + c ^ 2 + f ^ 2) ^ 2 ≤ 4 * (a ^ 4 + b ^ 4 + c ^ 4 + f ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - f ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (b ^ 2 - f ^ 2), sq_nonneg (c ^ 2 - f ^ 2)]
  have s3 := mul_le_mul_of_nonneg_left s1 nz
  have s4 : w * (3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2 + f ^ 2)) ≤ w ^ 2 / 4 + 9 / 4 * (a ^ 2 + b ^ 2 + c ^ 2 + f ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (w / 2 - 3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2 + f ^ 2))]
  linarith

theorem link_low (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hAB : A ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) {x x' : XX m} {y : TY m}
    (hx : Qx n x ≤ A) (hx' : Qx n x' ≤ A) (hy : ∑ t, y t ^ 2 ≤ B) :
    Nl (tri x x' y) / 4 - B ≤ ∑ e, vS (cfg g (Md n x' y) e * (sX n g x e)⁻¹) / g ^ 2 := by
  have hB : 0 ≤ B := hA.trans hAB
  have hR := (mem_Rg (A := A) (B := B) n x' y).2 ⟨hx', hy⟩
  have hR0 := (mem_Rg (A := A) (B := B) n x 0).2 ⟨hx, by simpa using hB⟩
  have S : Sm g (Md n x 0) := Sm_of hm hg hA hB hs hR0
  have S' : Sm g (Md n x' y) := Sm_of hm hg hA hB hs hR
  have g2 : 0 < g ^ 2 := by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = tq (Md n x' y) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = bq (Md n x' y) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = bq (Md n x 0) := ⟨_, rfl⟩
  have one : ∀ e, (∑ c, Zt n (.inr e) (cl3 c (tri x x' y)) ^ 2) / 4 - 49 * g ^ 2 * (‖t (src e)‖ ^ 4 + ‖b' e‖ ^ 4 + ‖t (tgt e)‖ ^ 4 + ‖b e‖ ^ 4)
      ≤ vS (cfg g (Md n x' y) e * (sX n g x e)⁻¹) / g ^ 2 := fun e => by
    obtain ⟨h0, h1, h2, h3⟩ := qL_link n x x' y e
    have Z := sum_qL n (.inr e) (tri x x' y)
    rw [h0, h1, h2, h3] at Z
    have w := word_low (p1 := g • tq (Md n x' y) (src e)) (p2 := g • bq (Md n x' y) e) (p3 := g • -tq (Md n x' y) (tgt e)) (p4 := g • -bq (Md n x 0) e)
      (smul_re0 (tq_re _ _)) (smul_re0 (bq_re _ _)) (smul_re0 (by simp [tq_re])) (smul_re0 (by simp [bq_re]))
      ((S'.2.1 _).trans (by norm_num)) ((sB_coe hg S' _).1.trans (by norm_num)) (by rw [smul_neg, norm_neg]; exact (S'.2.1 _).trans (by norm_num))
      (by rw [smul_neg, norm_neg]; exact (sB_coe hg S _).1.trans (by norm_num))
    rw [← smul_add, ← smul_add, ← smul_add, Z, smul_neg, smul_neg, qs_neg (smul_re0 (tq_re _ _)), qs_neg (smul_re0 (bq_re _ _)), norm_neg, norm_neg] at w
    simp only [norm_smul, Real.norm_of_nonneg hg.le, mul_pow] at w
    rw [norm_iq] at w
    have v : vS (cfg g (Md n x' y) e * (sX n g x e)⁻¹) = 1 - (qs (g • tq (Md n x' y) (src e)) * qs (g • bq (Md n x' y) e) * star (qs (g • tq (Md n x' y) (tgt e))) * star (qs (g • bq (Md n x 0) e))).re := by
      unfold vS sX
      rw [Metric.unitSphere.coe_mul, coe_inv_star, (cfg_coe hg S' e).1, (sB_coe hg S e).2]; rfl
    rw [← v] at w
    rw [le_div_iff₀ g2, ht, hb', hb]
    refine le_trans (le_of_eq ?_) w
    ring
  have tot := sum_le_sum fun e (_ : e ∈ univ) => one e
  rw [sum_sub_distrib, ← sum_div, ← Nl_eq, ← mul_sum] at tot
  refine le_trans ?_ tot
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have n1 : ∑ e, ‖b' e‖ ^ 4 ≤ 59049 * m * B ^ 2 := by
    have := N4_le hm (bq (Md n x' y)) (bq_re _)
    rw [EH_bq] at this
    rw [hb']
    refine this.trans ?_
    have h : Cl (bq (Md n x' y)) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Cl_nonneg _) (hR.1.trans hAB) 2
    calc _ ≤ 9 ^ 5 * (m : ℝ) * B ^ 2 := by gcongr
      _ = _ := by norm_num
  have n2 : ∑ e, ‖b e‖ ^ 4 ≤ 59049 * m * B ^ 2 := by
    have := N4_le hm (bq (Md n x 0)) (bq_re _)
    rw [EH_bq] at this
    rw [hb]
    refine this.trans ?_
    have h : Cl (bq (Md n x 0)) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Cl_nonneg _) (hR0.1.trans hAB) 2
    calc _ ≤ 9 ^ 5 * (m : ℝ) * B ^ 2 := by gcongr
      _ = _ := by norm_num
  have t4 : ∑ v, ‖t v‖ ^ 4 ≤ 19683 * m * B ^ 2 := by
    rw [ht]
    refine (tq_bounds hm (Md n x' y)).2.2.trans ?_
    have h : Gd (Md n x' y) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Gd_nonneg _) hR.2 2
    calc _ ≤ 3 ^ 9 * (m : ℝ) * B ^ 2 := by gcongr
      _ = _ := by norm_num
  have st := sum_src_tgt (f := fun v => ‖t v‖ ^ 4) fun v => by positivity
  have all : ∑ e, (‖t (src e)‖ ^ 4 + ‖b' e‖ ^ 4 + ‖t (tgt e)‖ ^ 4 + ‖b e‖ ^ 4) ≤ 236196 * m * B ^ 2 := by
    simp only [sum_add_distrib]; linarith [st.1, st.2]
  have fin : 49 * g ^ 2 * ∑ e, (‖t (src e)‖ ^ 4 + ‖b' e‖ ^ 4 + ‖t (tgt e)‖ ^ 4 + ‖b e‖ ^ 4) ≤ B := by
    calc _ ≤ 49 * g ^ 2 * (236196 * m * B ^ 2) := by gcongr
      _ = 11573604 * (g ^ 2 * m * B) * B := by ring
      _ ≤ 1 * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        have : g ^ 2 * m * B ≤ g ^ 2 * m * (A + B) := by gcongr; linarith
        linarith
      _ = B := one_mul B
  linarith

end P4
