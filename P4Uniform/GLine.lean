import P4Uniform.GQuat
import P4Uniform.GSup

/-!
# The nonlinear part of a gauge change along one line of the cube
-/

open Quaternion Finset

namespace P4
variable {m : ℕ}

/-- `dv` with values in the quaternions. -/
noncomputable def dvH (v : Fin m → ℍ[ℝ]) (k : Fin (m + 1)) : ℍ[ℝ] :=
  (Fin.cons 0 v : Fin (m + 1) → ℍ[ℝ]) k - (Fin.snoc v 0 : Fin (m + 1) → ℍ[ℝ]) k

/-- Imaginary components. -/
def co (c : Fin 3) (q : ℍ[ℝ]) : ℝ := ![q.imI, q.imJ, q.imK] c

theorem co_add (c : Fin 3) (p q : ℍ[ℝ]) : co c (p + q) = co c p + co c q := by fin_cases c <;> simp [co]
theorem co_sub (c : Fin 3) (p q : ℍ[ℝ]) : co c (p - q) = co c p - co c q := by fin_cases c <;> simp [co]
theorem co_zero (c : Fin 3) : co c 0 = 0 := by fin_cases c <;> simp [co]
theorem co_im (c : Fin 3) (p : ℍ[ℝ]) : co c p.im = co c p := by fin_cases c <;> simp [co]

theorem sum_co {q : ℍ[ℝ]} (h : q.re = 0) : ∑ c, co c q ^ 2 = ‖q‖ ^ 2 := by
  rw [norm_sq_comp, h, Fin.sum_univ_three]; simp [co]

theorem co_dvH (c : Fin 3) (v : Fin m → ℍ[ℝ]) (k : Fin (m + 1)) : dv (fun i => co c (v i)) k = co c (dvH v k) := by
  unfold dv dvH
  rw [co_sub]
  congr 1
  · refine Fin.cases ?_ (fun i => ?_) k <;> simp [co_zero]
  · refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [co_zero]

theorem dvH_re {v : Fin m → ℍ[ℝ]} (h : ∀ i, (v i).re = 0) (k : Fin (m + 1)) : (dvH v k).re = 0 := by
  unfold dvH
  rw [Quaternion.re_sub]
  have a : ((Fin.cons 0 v : Fin (m + 1) → ℍ[ℝ]) k).re = 0 := by refine Fin.cases ?_ (fun i => ?_) k <;> simp [h]
  have b : ((Fin.snoc v 0 : Fin (m + 1) → ℍ[ℝ]) k).re = 0 := by refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [h]
  rw [a, b, sub_zero]

theorem sum_cons (v : Fin m → ℍ[ℝ]) : ∑ k, ‖(Fin.cons 0 v : Fin (m + 1) → ℍ[ℝ]) k‖ ^ 4 = ∑ i, ‖v i‖ ^ 4 := by
  rw [Fin.sum_univ_succ]; simp

theorem sum_snoc (v : Fin m → ℍ[ℝ]) : ∑ k, ‖(Fin.snoc v 0 : Fin (m + 1) → ℍ[ℝ]) k‖ ^ 4 = ∑ i, ‖v i‖ ^ 4 := by
  rw [Fin.sum_univ_castSucc]; simp

theorem young_line {F a b x y w s D : ℝ} (hs : 0 < s) (h0 : 0 ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (h : D ≤ 12 * (F * (a + b) + (x + y) * (w + x + y))) :
    D ^ 2 ≤ 432 * F ^ 2 * (a ^ 2 + b ^ 2) + 1728 * s * (x ^ 4 + y ^ 4) + 5832 * s⁻¹ * (w ^ 4 + x ^ 4 + y ^ 4) := by
  have h1 : D ^ 2 ≤ 144 * (F * (a + b) + (x + y) * (w + x + y)) ^ 2 := by
    calc D ^ 2 ≤ (12 * (F * (a + b) + (x + y) * (w + x + y))) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = _ := by ring
  have h2 : ∀ u v t : ℝ, (u + v + t) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + t ^ 2) := fun u v t => by
    nlinarith [sq_nonneg (u - v), sq_nonneg (v - t), sq_nonneg (u - t)]
  have h3 := h2 (F * a) (F * b) ((x + y) * (w + x + y))
  have h4 : 2 * ((x + y) ^ 2 * (w + x + y) ^ 2) ≤ s * (x + y) ^ 4 + s⁻¹ * (w + x + y) ^ 4 := by
    have e : s * (x + y) ^ 4 + s⁻¹ * (w + x + y) ^ 4 - 2 * ((x + y) ^ 2 * (w + x + y) ^ 2)
        = s⁻¹ * (s * (x + y) ^ 2 - (w + x + y) ^ 2) ^ 2 := by field_simp; ring
    have : 0 ≤ s⁻¹ * (s * (x + y) ^ 2 - (w + x + y) ^ 2) ^ 2 := by positivity
    linarith
  have h5 : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
    have a1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
    calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) a1 2
      _ ≤ _ := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have h6 : (w + x + y) ^ 4 ≤ 27 * (w ^ 4 + x ^ 4 + y ^ 4) := by
    calc (w + x + y) ^ 4 = ((w + x + y) ^ 2) ^ 2 := by ring
      _ ≤ (3 * (w ^ 2 + x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (h2 w x y) 2
      _ ≤ _ := by have := h2 (w ^ 2) (x ^ 2) (y ^ 2); nlinarith
  have h7 := mul_le_mul_of_nonneg_left h5 hs.le
  have h8 := mul_le_mul_of_nonneg_left h6 (inv_pos.2 hs).le
  rw [show F * a + F * b + (x + y) * (w + x + y) = F * (a + b) + (x + y) * (w + x + y) by ring] at h3
  calc D ^ 2 ≤ _ := h1
    _ ≤ 144 * (3 * ((F * a) ^ 2 + (F * b) ^ 2 + ((x + y) * (w + x + y)) ^ 2)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 432 * F ^ 2 * (a ^ 2 + b ^ 2) + 216 * (2 * ((x + y) ^ 2 * (w + x + y) ^ 2)) := by ring
    _ ≤ 432 * F ^ 2 * (a ^ 2 + b ^ 2) + 216 * (s * (8 * (x ^ 4 + y ^ 4)) + s⁻¹ * (27 * (w ^ 4 + x ^ 4 + y ^ 4))) := by linarith
    _ = _ := by ring

/-- **Divergence of the nonlinear part along one line.** -/
theorem line_J {F s : ℝ} (hF : F ≤ 1 / 2) (hs : 0 < s) (φ : Fin (m + 1) → ℍ[ℝ]) (w : Fin m → ℍ[ℝ])
    (h1 : ∀ k, ‖φ k‖ ≤ F) (h2 : ∀ k, (φ k).re = 0) (h3 : ∀ i, ‖w i‖ ≤ 1 / 2) (h4 : ∀ i, (w i).re = 0) :
    ∑ k, ‖dvH (fun i => Jq (φ i.castSucc) (φ i.succ) (w i)) k‖ ^ 2
      ≤ 12000 * (F ^ 2 * (∑ k, ‖dvH w k‖ ^ 2 + ∑ k, ‖dvH (fun i : Fin m => φ i.castSucc - φ i.succ) k‖ ^ 2)
        + s * ∑ i : Fin m, ‖φ i.castSucc - φ i.succ‖ ^ 4
        + s⁻¹ * (∑ i, ‖w i‖ ^ 4 + ∑ i : Fin m, ‖φ i.castSucc - φ i.succ‖ ^ 4)) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin m → ℍ[ℝ], d = fun i => φ i.castSucc - φ i.succ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin m → ℍ[ℝ], J = fun i => Jq (φ i.castSucc) (φ i.succ) (w i) := ⟨_, rfl⟩
  have key : ∀ k, ‖dvH J k‖ ^ 2 ≤ 432 * F ^ 2 * (‖dvH w k‖ ^ 2 + ‖dvH d k‖ ^ 2)
      + 1728 * s * (‖(Fin.cons 0 d : Fin (m + 1) → ℍ[ℝ]) k‖ ^ 4 + ‖(Fin.snoc d 0 : Fin (m + 1) → ℍ[ℝ]) k‖ ^ 4)
      + 5832 * s⁻¹ * (‖(Fin.snoc w 0 : Fin (m + 1) → ℍ[ℝ]) k‖ ^ 4
        + ‖(Fin.cons 0 d : Fin (m + 1) → ℍ[ℝ]) k‖ ^ 4 + ‖(Fin.snoc d 0 : Fin (m + 1) → ℍ[ℝ]) k‖ ^ 4) := fun k => by
    refine young_line hs (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_
    have L : ∃ p u, ‖p‖ ≤ F ∧ p.re = 0 ∧ ‖u‖ ≤ 1 / 2 ∧ u.re = 0 ∧ (Fin.cons 0 J : Fin (m + 1) → ℍ[ℝ]) k = Jq p (φ k) u
        ∧ (Fin.cons 0 d : Fin (m + 1) → ℍ[ℝ]) k = p - φ k ∧ (Fin.cons 0 w : Fin (m + 1) → ℍ[ℝ]) k = u := by
      refine Fin.cases ?_ (fun i => ?_) k
      · exact ⟨φ 0, 0, h1 _, h2 _, by simp, by simp, by simp [Jq_self (h2 0) ((h1 0).trans hF)], by simp, by simp⟩
      · exact ⟨φ i.castSucc, w i, h1 _, h2 _, h3 _, h4 _, by simp [hJ], by simp [hd], by simp⟩
    have R : ∃ r u, ‖r‖ ≤ F ∧ r.re = 0 ∧ ‖u‖ ≤ 1 / 2 ∧ u.re = 0 ∧ (Fin.snoc J 0 : Fin (m + 1) → ℍ[ℝ]) k = Jq (φ k) r u
        ∧ (Fin.snoc d 0 : Fin (m + 1) → ℍ[ℝ]) k = φ k - r ∧ (Fin.snoc w 0 : Fin (m + 1) → ℍ[ℝ]) k = u := by
      refine Fin.lastCases ?_ (fun i => ?_) k
      · exact ⟨φ (Fin.last m), 0, h1 _, h2 _, by simp, by simp, by simp [Jq_self (h2 _) ((h1 _).trans hF)], by simp, by simp⟩
      · exact ⟨φ i.succ, w i, h1 _, h2 _, h3 _, h4 _, by simp [hJ], by simp [hd], by simp⟩
    obtain ⟨p, u, a1, a2, a3, a4, a5, a6, a7⟩ := L
    obtain ⟨r, u', b1, b2, b3, b4, b5, b6, b7⟩ := R
    unfold dvH
    rw [a5, a6, a7, b5, b6, b7]
    exact Jq_diff hF a1 (h1 k) b1 a3 b3 a2 (h2 k) b2 a4 b4
  rw [← hd, ← hJ]
  have e4 : ∀ i, ‖φ i.castSucc - φ i.succ‖ = ‖d i‖ := fun i => by rw [hd]
  simp only [e4]
  refine (sum_le_sum fun k _ => key k).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [sum_cons, sum_snoc, sum_snoc]
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ k, ‖dvH w k‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ A, A = ∑ k, ‖dvH d k‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ A, A = ∑ i, ‖d i‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ A, A = ∑ i, ‖w i‖ ^ 4 := ⟨_, rfl⟩
  have A0 : 0 ≤ F ^ 2 * A := by rw [hA]; positivity
  have B0 : 0 ≤ F ^ 2 * B := by rw [hB]; positivity
  have D0 : 0 ≤ s * D := by rw [hD]; positivity
  have D1 : 0 ≤ s⁻¹ * D := by rw [hD]; positivity
  have W0 : 0 ≤ s⁻¹ * W := by rw [hW]; positivity
  rw [← hA, ← hB, ← hD, ← hW]
  nlinarith

end P4
