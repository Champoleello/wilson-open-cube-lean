import P4Uniform.ChRot

/-!
# Expansion of a word of four factors in the chart given by the imaginary part
-/

open Quaternion Finset

namespace P4

/-- Scalar product of imaginary parts. -/
def dtq (p q : ℍ[ℝ]) : ℝ := ∑ c, co c p * co c q
/-- Determinant of imaginary parts. -/
def dq (z p q : ℍ[ℝ]) : ℝ := ∑ c : Fin 3, co c z * (co (c + 1) p * co (c + 2) q - co (c + 2) p * co (c + 1) q)

theorem dtq_eq (p q : ℍ[ℝ]) : dtq p q = p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  unfold dtq; simp [Fin.sum_univ_three, co]
theorem dq_eq (z p q : ℍ[ℝ]) : dq z p q = z.imI * (p.imJ * q.imK - p.imK * q.imJ) + z.imJ * (p.imK * q.imI - p.imI * q.imK)
    + z.imK * (p.imI * q.imJ - p.imJ * q.imI) := by
  unfold dq
  rw [Fin.sum_univ_three]
  have h : (1 + 1 : Fin 3) = 2 ∧ (1 + 2 : Fin 3) = 0 ∧ (2 + 1 : Fin 3) = 0 ∧ (2 + 2 : Fin 3) = 1 := by decide
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2, zero_add, zero_add]; simp [co]

theorem im_sq (p : ℍ[ℝ]) (h : p.re = 0) : p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = ‖p‖ ^ 2 := by rw [norm_sq_comp, h]; ring

theorem dtq_le {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) : |dtq p q| ≤ ‖p‖ * ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← im_sq p hp, ← im_sq q hq, dtq_eq]
  nlinarith [sq_nonneg (p.imI * q.imJ - p.imJ * q.imI), sq_nonneg (p.imI * q.imK - p.imK * q.imI), sq_nonneg (p.imJ * q.imK - p.imK * q.imJ)]

theorem dq_le {z p q : ℍ[ℝ]} (hz : z.re = 0) (hp : p.re = 0) (hq : q.re = 0) : |dq z p q| ≤ ‖z‖ * (‖p‖ * ‖q‖) := by
  obtain ⟨v, hv⟩ : ∃ v : ℍ[ℝ], v = ⟨0, p.imJ * q.imK - p.imK * q.imJ, p.imK * q.imI - p.imI * q.imK, p.imI * q.imJ - p.imJ * q.imI⟩ := ⟨_, rfl⟩
  have v0 : v.re = 0 := by rw [hv]
  have e : dq z p q = dtq z v := by rw [dq_eq, dtq_eq, hv]
  have n : ‖v‖ ≤ ‖p‖ * ‖q‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← im_sq p hp, ← im_sq q hq, ← im_sq v v0, hv]
    dsimp only
    nlinarith [sq_nonneg (p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK)]
  rw [e]
  exact (dtq_le hz v0).trans (mul_le_mul_of_nonneg_left n (norm_nonneg _))

/-- Exact real part. -/
theorem word_re {p1 p2 p3 p4 : ℍ[ℝ]} (h1 : p1.re = 0) (h2 : p2.re = 0) (h3 : p3.re = 0) (h4 : p4.re = 0) (s1 s2 s3 s4 : ℝ) :
    1 - ((((s1 : ℍ[ℝ]) + p1) * ((s2 : ℍ[ℝ]) + p2) * ((s3 : ℍ[ℝ]) + p3) * ((s4 : ℍ[ℝ]) + p4)).re)
      = 1 - s1 * s2 * s3 * s4 + (dtq p1 p2 * (s3 * s4) + dtq p1 p3 * (s2 * s4) + dtq p1 p4 * (s2 * s3) + dtq p2 p3 * (s1 * s4) + dtq p2 p4 * (s1 * s3) + dtq p3 p4 * (s1 * s2))
        + (dq p1 p2 p3 * s4 + dq p1 p2 p4 * s3 + dq p1 p3 p4 * s2 + dq p2 p3 p4 * s1) - (p1 * p2 * p3 * p4).re := by
  simp only [dtq_eq, dq_eq, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, h1, h2, h3, h4]
  ring

theorem four_amgm {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a * b - c * d), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a ^ 2), sq_nonneg (b ^ 2), sq_nonneg (c ^ 2), sq_nonneg (d ^ 2)]

theorem two_le' (a b c d : ℝ) : a ^ 2 * b ^ 2 ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2), sq_nonneg (b ^ 2), sq_nonneg (c ^ 2), sq_nonneg (d ^ 2)]

theorem sg_bds {p : ℍ[ℝ]} (h : ‖p‖ ≤ 1) : 0 ≤ sg p ∧ sg p ≤ 1 ∧ 1 - sg p ≤ ‖p‖ ^ 2 ∧ |1 - sg p - ‖p‖ ^ 2 / 2| ≤ ‖p‖ ^ 4 := by
  have n := norm_nonneg p
  have s0 : 0 ≤ sg p := Real.sqrt_nonneg _
  have s2 : sg p ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt (by nlinarith)
  have s1 : sg p ≤ 1 := by nlinarith
  have a : 1 - sg p ≤ ‖p‖ ^ 2 := by nlinarith
  refine ⟨s0, s1, a, ?_⟩
  have e : 1 - sg p - ‖p‖ ^ 2 / 2 = (1 - sg p) ^ 2 / 2 := by linear_combination -s2 / 2
  rw [e, abs_of_nonneg (by positivity)]
  have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - sg p) a 2
  nlinarith [pow_nonneg n 4]

theorem half_prod (a b c d : ℝ) : (a + b) / 2 * (c + d) ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a + b - c - d), sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

theorem scal_prod {n1 n2 n3 n4 s1 s2 s3 s4 R : ℝ} (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3) (h4 : 0 ≤ n4) (a0 : 0 ≤ s1) (a1 : s1 ≤ 1)
    (b0 : 0 ≤ s2) (b1 : s2 ≤ 1) (c0 : 0 ≤ s3) (c1 : s3 ≤ 1) (d0 : 0 ≤ s4) (d1 : s4 ≤ 1) (a2 : 1 - s1 ≤ n1) (b2 : 1 - s2 ≤ n2) (c2 : 1 - s3 ≤ n3)
    (d2 : 1 - s4 ≤ n4) (a3 : |1 - s1 - n1 / 2| ≤ n1 ^ 2) (b3 : |1 - s2 - n2 / 2| ≤ n2 ^ 2) (c3 : |1 - s3 - n3 / 2| ≤ n3 ^ 2)
    (d3 : |1 - s4 - n4 / 2| ≤ n4 ^ 2) (hR : R = n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2) :
    |1 - s1 * s2 * s3 * s4 - (n1 + n2 + n3 + n4) / 2| ≤ 7 * R := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - s1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - s2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - s3 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - s4 := ⟨_, rfl⟩
  rw [← hx] at a2 a3; rw [← hy] at b2 b3; rw [← hz] at c2 c3; rw [← hw] at d2 d3
  have x0 : 0 ≤ x := by linarith
  have y0 : 0 ≤ y := by linarith
  have z0 : 0 ≤ z := by linarith
  have w0 : 0 ≤ w := by linarith
  have x1 : x ≤ 1 := by linarith
  have y1 : y ≤ 1 := by linarith
  have z1 : z ≤ 1 := by linarith
  have w1 : w ≤ 1 := by linarith
  rw [show s1 = 1 - x by linarith, show s2 = 1 - y by linarith, show s3 = 1 - z by linarith, show s4 = 1 - w by linarith]
  have xy : x * y ≤ n1 * n2 := mul_le_mul a2 b2 y0 h1
  have zw : z * w ≤ n3 * n4 := mul_le_mul c2 d2 w0 h3
  have s2' : (x + y) * (z + w) ≤ (n1 + n2) * (n3 + n4) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have s3' : n1 * n2 + n3 * n4 + (n1 + n2) * (n3 + n4) ≤ 3 * R := by
    rw [hR]
    nlinarith [sq_nonneg (n1 - n2), sq_nonneg (n3 - n4), sq_nonneg (n1 - n3), sq_nonneg (n1 - n4), sq_nonneg (n2 - n3), sq_nonneg (n2 - n4)]
  have e : (1 - x) * (1 - y) * (1 - z) * (1 - w) = (1 - (x + y - x * y)) * (1 - (z + w - z * w)) := by ring
  have k3 : 0 ≤ x + y - x * y := by linarith [mul_nonneg y0 (sub_nonneg.2 x1)]
  have k4 : 0 ≤ z + w - z * w := by linarith [mul_nonneg w0 (sub_nonneg.2 z1)]
  have k7 := mul_nonneg x0 y0
  have k8 := mul_nonneg z0 w0
  have k9 := mul_le_mul (by linarith : x + y - x * y ≤ x + y) (by linarith : z + w - z * w ≤ z + w) k4 (by linarith)
  have k10 := mul_nonneg k3 k4
  have k11 : (1 - (x + y - x * y)) * (1 - (z + w - z * w)) = 1 - (x + y - x * y) - (z + w - z * w) + (x + y - x * y) * (z + w - z * w) := by ring
  rw [e, k11]
  have R0 : 0 ≤ R := by rw [hR]; positivity
  rw [abs_le] at *
  constructor <;> linarith [a3.1, a3.2, b3.1, b3.2, c3.1, c3.2, d3.1, d3.2]

theorem two_term {p q : ℍ[ℝ]} {s s' x y R : ℝ} (hp : p.re = 0) (hq : q.re = 0) (s0 : 0 ≤ s) (s1 : s ≤ 1) (s0' : 0 ≤ s') (s1' : s' ≤ 1)
    (hs : 1 - s ≤ x ^ 2) (hs' : 1 - s' ≤ y ^ 2) (hr : ‖p‖ ^ 4 + ‖q‖ ^ 4 + x ^ 4 + y ^ 4 ≤ R) : |dtq p q * (s * s') - dtq p q| ≤ 3 * R := by
  have e : dtq p q * (s * s') - dtq p q = -(dtq p q * (1 - s * s')) := by ring
  have k := mul_nonneg s0 (sub_nonneg.2 s1')
  have k' := mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 s1')
  have a : 0 ≤ 1 - s * s' := by linarith
  have b : 1 - s * s' ≤ x ^ 2 + y ^ 2 := by linarith
  rw [e, abs_neg, abs_mul, abs_of_nonneg a]
  calc _ ≤ ‖p‖ * ‖q‖ * (x ^ 2 + y ^ 2) := mul_le_mul (dtq_le hp hq) b a (by positivity)
    _ ≤ (‖p‖ ^ 2 + ‖q‖ ^ 2) / 2 * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (‖p‖ - ‖q‖), sub_sq ‖p‖ ‖q‖]) (by positivity)
    _ ≤ _ := by
        have := half_prod (‖p‖ ^ 2) (‖q‖ ^ 2) (x ^ 2) (y ^ 2)
        have e4 : ∀ z : ℝ, (z ^ 2) ^ 2 = z ^ 4 := fun z => by ring
        rw [e4, e4, e4, e4] at this; linarith

theorem thr_term {p q r : ℍ[ℝ]} {s x R : ℝ} (hp : p.re = 0) (hq : q.re = 0) (hr : r.re = 0) (s1 : s ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (hs : 1 - s ≤ x ^ 2) (h : ‖p‖ * (‖q‖ * ‖r‖) * x ≤ R) : |dq p q r * s - dq p q r| ≤ R := by
  have e : dq p q r * s - dq p q r = -(dq p q r * (1 - s)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
  exact (mul_le_mul (dq_le hp hq hr) (hs.trans (by nlinarith)) (by linarith) (by positivity)).trans h

/-- **Four-factor word.** -/
theorem word_exp {p1 p2 p3 p4 : ℍ[ℝ]} (h1 : p1.re = 0) (h2 : p2.re = 0) (h3 : p3.re = 0) (h4 : p4.re = 0)
    (n1 : ‖p1‖ ≤ 1) (n2 : ‖p2‖ ≤ 1) (n3 : ‖p3‖ ≤ 1) (n4 : ‖p4‖ ≤ 1) :
    |1 - (qs p1 * qs p2 * qs p3 * qs p4).re - (‖p1 + p2 + p3 + p4‖ ^ 2 / 2
      + (dq (p1 + p2 + p3 + p4) p1 p2 + dq (p1 + p2 + p3 + p4) p1 p3 + dq (p1 + p2 + p3 + p4) p1 p4
        + dq (p1 + p2 + p3 + p4) p2 p3 + dq (p1 + p2 + p3 + p4) p2 p4 + dq (p1 + p2 + p3 + p4) p3 p4))|
      ≤ 40 * (‖p1‖ ^ 4 + ‖p2‖ ^ 4 + ‖p3‖ ^ 4 + ‖p4‖ ^ 4) := by
  have z0 : (p1 + p2 + p3 + p4).re = 0 := by simp [h1, h2, h3, h4]
  have q2 : ‖p1 + p2 + p3 + p4‖ ^ 2 = ‖p1‖ ^ 2 + ‖p2‖ ^ 2 + ‖p3‖ ^ 2 + ‖p4‖ ^ 2
      + 2 * (dtq p1 p2 + dtq p1 p3 + dtq p1 p4 + dtq p2 p3 + dtq p2 p4 + dtq p3 p4) := by
    rw [← im_sq _ z0, ← im_sq _ h1, ← im_sq _ h2, ← im_sq _ h3, ← im_sq _ h4]
    simp only [dtq_eq, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]; ring
  have q3 : dq (p1 + p2 + p3 + p4) p1 p2 + dq (p1 + p2 + p3 + p4) p1 p3 + dq (p1 + p2 + p3 + p4) p1 p4
        + dq (p1 + p2 + p3 + p4) p2 p3 + dq (p1 + p2 + p3 + p4) p2 p4 + dq (p1 + p2 + p3 + p4) p3 p4
      = dq p1 p2 p3 + dq p1 p2 p4 + dq p1 p3 p4 + dq p2 p3 p4 := by
    simp only [dq_eq, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]; ring
  have re4 : |(p1 * p2 * p3 * p4).re| ≤ ‖p1‖ * ‖p2‖ * ‖p3‖ * ‖p4‖ := (abs_re_le _).trans (by rw [norm_mul, norm_mul, norm_mul])
  have main := word_re h1 h2 h3 h4 (sg p1) (sg p2) (sg p3) (sg p4)
  obtain ⟨a0, a1, a2, a3⟩ := sg_bds n1
  obtain ⟨b0, b1, b2, b3⟩ := sg_bds n2
  obtain ⟨c0, c1, c2, c3⟩ := sg_bds n3
  obtain ⟨d0, d1, d2, d3⟩ := sg_bds n4
  have r1 := norm_nonneg p1; have r2 := norm_nonneg p2; have r3 := norm_nonneg p3; have r4 := norm_nonneg p4
  obtain ⟨R, hR⟩ : ∃ R, R = ‖p1‖ ^ 4 + ‖p2‖ ^ 4 + ‖p3‖ ^ 4 + ‖p4‖ ^ 4 := ⟨_, rfl⟩
  have pr := four_amgm r1 r2 r3 r4
  rw [← hR] at pr
  have t12 := two_term (R := R) h1 h2 c0 c1 d0 d1 c2 d2 (by rw [hR])
  have t13 := two_term (R := R) h1 h3 b0 b1 d0 d1 b2 d2 (by rw [hR]; linarith)
  have t14 := two_term (R := R) h1 h4 b0 b1 c0 c1 b2 c2 (by rw [hR]; linarith)
  have t23 := two_term (R := R) h2 h3 a0 a1 d0 d1 a2 d2 (by rw [hR]; linarith)
  have t24 := two_term (R := R) h2 h4 a0 a1 c0 c1 a2 c2 (by rw [hR]; linarith)
  have t34 := two_term (R := R) h3 h4 a0 a1 b0 b1 a2 b2 (by rw [hR]; linarith)
  have u4 := thr_term (R := R) h1 h2 h3 d1 r4 n4 d2 (by linarith)
  have u3 := thr_term (R := R) h1 h2 h4 c1 r3 n3 c2 (by linarith)
  have u2 := thr_term (R := R) h1 h3 h4 b1 r2 n2 b2 (by linarith)
  have u1 := thr_term (R := R) h2 h3 h4 a1 r1 n1 a2 (by linarith)
  -- product of the scalar parts
  have prod := scal_prod (by positivity) (by positivity) (by positivity) (by positivity) a0 a1 b0 b1 c0 c1 d0 d1 a2 b2 c2 d2
    (a3.trans_eq (by ring)) (b3.trans_eq (by ring)) (c3.trans_eq (by ring)) (d3.trans_eq (by ring)) (R := R) (by rw [hR]; ring)
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have M : (qs p1 * qs p2 * qs p3 * qs p4).re = ((((sg p1 : ℍ[ℝ]) + p1) * ((sg p2 : ℍ[ℝ]) + p2) * ((sg p3 : ℍ[ℝ]) + p3) * ((sg p4 : ℍ[ℝ]) + p4)).re) := rfl
  rw [M, main, q2, q3, ← hR]
  rw [abs_le] at *
  constructor <;> linarith [t12.1, t12.2, t13.1, t13.2, t14.1, t14.2, t23.1, t23.2, t24.1, t24.2, t34.1, t34.2, u1.1, u1.2, u2.1, u2.2, u3.1, u3.2, u4.1, u4.2,
    prod.1, prod.2, re4.1, re4.2]

end P4
