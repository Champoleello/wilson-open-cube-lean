import P4Uniform.Group

/-!
# Gauge changes of one link in the chart of imaginary parts

A unit quaternion near one is `√(1 - |w|²) + w` with `w` imaginary. A small gauge change `p, q` at the two ends
moves `w` to `w + (p - q) + J`, and `J` is estimated here together with its difference on consecutive links.
-/

open Quaternion

namespace P4

/-- Real part of the chart. -/
noncomputable def sg (p : ℍ[ℝ]) : ℝ := √(1 - ‖p‖ ^ 2)

/-- The chart. -/
noncomputable def qs (p : ℍ[ℝ]) : ℍ[ℝ] := (sg p : ℍ[ℝ]) + p

variable {p q r w w' : ℍ[ℝ]}

theorem sg_sq (h : ‖p‖ ≤ 1 / 2) : sg p ^ 2 = 1 - ‖p‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg p])

theorem sg_ge (h : ‖p‖ ≤ 1 / 2) : 4 / 5 ≤ sg p :=
  Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg p])

theorem sg_zero : sg 0 = 1 := by simp [sg]

theorem im_norm_le (a : ℍ[ℝ]) : ‖a.im‖ ≤ ‖a‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_sq_comp, norm_sq_comp a]; simp
  nlinarith [sq_nonneg a.re]

theorem norm_sq_im (a : ℍ[ℝ]) : ‖a‖ ^ 2 = a.re ^ 2 + ‖a.im‖ ^ 2 := by
  rw [norm_sq_comp, norm_sq_comp a.im]; simp; ring

theorem im_sub' (a b : ℍ[ℝ]) : (a - b).im = a.im - b.im := by ext <;> simp
theorem im_add' (a b : ℍ[ℝ]) : (a + b).im = a.im + b.im := by ext <;> simp

theorem im_of_re (h : p.re = 0) : p.im = p := by ext <;> simp [h]

theorem qs_im (h : p.re = 0) : (qs p).im = p := by
  unfold qs; rw [im_add', im_of_re h]; ext <;> simp

theorem qs_re (h : p.re = 0) : (qs p).re = sg p := by simp [qs, h]

theorem norm_qs (h : p.re = 0) (hp : ‖p‖ ≤ 1 / 2) : ‖qs p‖ = 1 := by
  have := norm_sq_im (qs p)
  rw [qs_im h, qs_re h, sg_sq hp, sub_add_cancel] at this
  nlinarith [norm_nonneg (qs p)]

/-- A unit quaternion with nonnegative real part is in the chart. -/
theorem qs_of_unit {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (h : 0 ≤ u.re) : qs u.im = u := by
  have e := norm_sq_im u
  rw [hu] at e
  have : sg u.im = u.re := by
    unfold sg; rw [show 1 - ‖u.im‖ ^ 2 = u.re ^ 2 by linarith]; exact Real.sqrt_sq h
  unfold qs; rw [this]; exact u.re_add_im

theorem sg_diff (hp : ‖p‖ ≤ 1 / 2) (hq : ‖q‖ ≤ 1 / 2) : (sg p - sg q) * (sg p + sg q) = ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
  have := sg_sq hp; have := sg_sq hq; nlinarith

theorem sq_diff_le {F : ℝ} (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ F) : |‖q‖ ^ 2 - ‖p‖ ^ 2| ≤ 2 * F * ‖p - q‖ := by
  have h := abs_norm_sub_norm_le q p
  rw [norm_sub_rev] at h
  rw [show ‖q‖ ^ 2 - ‖p‖ ^ 2 = (‖q‖ + ‖p‖) * (‖q‖ - ‖p‖) by ring, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith) h (abs_nonneg _) (by linarith [norm_nonneg p])

theorem sg_lip {F : ℝ} (hF : F ≤ 1 / 2) (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ F) : |sg p - sg q| ≤ 2 * F * ‖p - q‖ := by
  have a := sg_ge (hp.trans hF); have b := sg_ge (hq.trans hF)
  have e := sq_diff_le hp hq
  rw [← sg_diff (hp.trans hF) (hq.trans hF), abs_mul, abs_of_nonneg (by linarith : 0 ≤ sg p + sg q)] at e
  nlinarith [abs_nonneg (sg p - sg q)]

theorem sg_one (hp : ‖p‖ ≤ 1 / 2) : |sg p - 1| ≤ ‖p‖ := by
  have := sg_lip (p := p) (q := 0) le_rfl hp (by simp)
  rw [sg_zero, sub_zero] at this; linarith

theorem qs_lip (hp : ‖p‖ ≤ 1 / 2) (hq : ‖q‖ ≤ 1 / 2) : ‖qs p - qs q‖ ≤ 2 * ‖p - q‖ := by
  have e : qs p - qs q = ((sg p - sg q : ℝ) : ℍ[ℝ]) + (p - q) := by unfold qs; push_cast; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Quaternion.norm_coe]
  have := sg_lip le_rfl hp hq
  rw [Real.norm_eq_abs]; linarith

theorem qs_zero : qs 0 = 1 := by simp [qs, sg_zero]

theorem qs_one (hp : ‖p‖ ≤ 1 / 2) : ‖qs p - 1‖ ≤ 2 * ‖p‖ := by
  have := qs_lip hp (q := 0) (by simp)
  rwa [qs_zero, sub_zero] at this

/-- Second difference of the real part. -/
theorem sg_second {F : ℝ} (hF : F ≤ 1 / 2) (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ F) (hr : ‖r‖ ≤ F) :
    |(sg q - sg p) - (sg r - sg q)| ≤ 3 * ‖(p - q) - (q - r)‖ + 3 * (‖p - q‖ + ‖q - r‖) ^ 2 := by
  have a := sg_ge (hp.trans hF); have b := sg_ge (hq.trans hF); have c := sg_ge (hr.trans hF)
  have e1 := sg_diff (hq.trans hF) (hp.trans hF)
  have e2 := sg_diff (hr.trans hF) (hq.trans hF)
  obtain ⟨x, hx⟩ : ∃ x, x = ‖p - q‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ‖q - r‖ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ‖(p - q) - (q - r)‖ := ⟨_, rfl⟩
  have x0 : 0 ≤ x := hx ▸ norm_nonneg _
  have y0 : 0 ≤ y := hy ▸ norm_nonneg _
  have z0 : 0 ≤ z := hz ▸ norm_nonneg _
  have N : |(‖p‖ ^ 2 - ‖q‖ ^ 2) - (‖q‖ ^ 2 - ‖r‖ ^ 2)| ≤ z + (x ^ 2 + y ^ 2) := by
    have p1 := norm_add_sq_real q (p - q)
    have p2 := norm_sub_sq_real q (q - r)
    rw [add_sub_cancel] at p1; rw [sub_sub_cancel] at p2
    have : (‖p‖ ^ 2 - ‖q‖ ^ 2) - (‖q‖ ^ 2 - ‖r‖ ^ 2) = 2 * inner ℝ q ((p - q) - (q - r)) + (x ^ 2 + y ^ 2) := by
      rw [inner_sub_right (𝕜 := ℝ) q (p - q) (q - r), hx, hy]; linarith
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_of_nonneg (by positivity)).le)
    rw [abs_mul, abs_two]
    have i := abs_real_inner_le_norm q ((p - q) - (q - r))
    rw [← hz] at i
    nlinarith [mul_le_mul_of_nonneg_right (hq.trans hF) z0]
  have L1 := sg_lip hF hp hr
  have L2 := sg_lip hF hr hq
  have t : ‖p - r‖ ≤ x + y := by rw [hx, hy, ← sub_add_sub_cancel p q r]; exact norm_add_le _ _
  have F0 : 0 ≤ F := (norm_nonneg p).trans hp
  rw [norm_sub_rev, ← hy] at L2
  have L1' : |sg p - sg r| ≤ x + y := by nlinarith
  have L2' : |sg r - sg q| ≤ y := by nlinarith
  rw [← hx, ← hy, ← hz]
  obtain ⟨X, hX⟩ : ∃ X, X = (sg q - sg p) - (sg r - sg q) := ⟨_, rfl⟩
  have key : X * (sg q + sg p) = ((‖p‖ ^ 2 - ‖q‖ ^ 2) - (‖q‖ ^ 2 - ‖r‖ ^ 2)) + (sg r - sg q) * (sg r - sg p) := by
    rw [hX, ← e1, ← e2]; ring
  have k2 : |X| * (sg q + sg p) ≤ z + (x ^ 2 + y ^ 2) + y * (x + y) := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ sg q + sg p), ← abs_mul, key]
    refine (abs_add_le _ _).trans (add_le_add N ?_)
    rw [abs_mul, abs_sub_comm (sg r) (sg p)]
    exact mul_le_mul L2' L1' (abs_nonneg _) y0
  rw [← hX]
  nlinarith [abs_nonneg X, mul_nonneg x0 y0, sq_nonneg x, sq_nonneg y]

/-- The nonlinear part of a gauge change. -/
noncomputable def Jq (p q w : ℍ[ℝ]) : ℍ[ℝ] := (qs p * qs w * star (qs q)).im - w - (p - q)

/-- Pure gauge part of `Jq`. -/
noncomputable def J1 (p q : ℍ[ℝ]) : ℍ[ℝ] :=
  ((sg q - 1 : ℝ) : ℍ[ℝ]) * (p - q) + ((sg q - sg p : ℝ) : ℍ[ℝ]) * q - ((p - q) * q).im

/-- Mixed part of `Jq`. -/
noncomputable def J2 (p q w : ℍ[ℝ]) : ℍ[ℝ] :=
  (qs p - 1) * (qs w - 1) + (qs w - 1) * star (qs q - 1) + (qs p - 1) * (qs w - 1) * star (qs q - 1)

theorem Jq_eq (hp : p.re = 0) (hq : q.re = 0) (hw : w.re = 0) : Jq p q w = J1 p q + (J2 p q w).im := by
  have e : qs p * qs w * star (qs q) = qs p * star (qs q) + (qs w - 1) + J2 p q w := by
    unfold J2; rw [star_sub, star_one]; noncomm_ring
  unfold Jq
  rw [e, im_add', im_add', im_sub', qs_im hw]
  have : (qs p * star (qs q)).im = (p - q) + J1 p q := by
    unfold J1 qs
    ext
    · simp [hp, hq]
    · simp [hp, hq]; ring
    · simp [hp, hq]; ring
    · simp [hp, hq]; ring
  rw [this]
  have : (1 : ℍ[ℝ]).im = 0 := by ext <;> simp
  rw [this]; abel

theorem coe_mul_norm (a : ℝ) (x : ℍ[ℝ]) : ‖(a : ℍ[ℝ]) * x‖ = |a| * ‖x‖ := by
  rw [norm_mul, Quaternion.norm_coe, Real.norm_eq_abs]

theorem J1_diff {F : ℝ} (hF : F ≤ 1 / 2) (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ F) (hr : ‖r‖ ≤ F) :
    ‖J1 p q - J1 q r‖ ≤ 5 * F * ‖(p - q) - (q - r)‖ + 5 * (‖p - q‖ + ‖q - r‖) ^ 2 := by
  have F0 : 0 ≤ F := (norm_nonneg p).trans hp
  have e : J1 p q - J1 q r = ((sg q - 1 : ℝ) : ℍ[ℝ]) * ((p - q) - (q - r)) + ((sg q - sg r : ℝ) : ℍ[ℝ]) * (q - r)
      + ((((sg q - sg p) - (sg r - sg q) : ℝ) : ℍ[ℝ]) * q + ((sg r - sg q : ℝ) : ℍ[ℝ]) * (q - r))
      - ((((p - q) - (q - r)) * q).im + ((q - r) * (q - r)).im) := by
    unfold J1
    rw [← im_add', show ((p - q) - (q - r)) * q + (q - r) * (q - r) = (p - q) * q - (q - r) * r by noncomm_ring, im_sub']
    push_cast; noncomm_ring
  have s := sg_second hF hp hq hr
  have l := sg_lip hF hq hr
  have l' := l; rw [abs_sub_comm] at l'
  have o : |sg q - 1| ≤ F := (sg_one (hq.trans hF)).trans hq
  have i1 := (im_norm_le (((p - q) - (q - r)) * q)).trans (norm_mul_le _ _)
  have i2 := (im_norm_le ((q - r) * (q - r))).trans (norm_mul_le _ _)
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)))
    (norm_add_le _ _)).trans ?_)
  simp only [coe_mul_norm]
  obtain ⟨x, hx⟩ : ∃ x, x = ‖p - q‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ‖q - r‖ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ‖(p - q) - (q - r)‖ := ⟨_, rfl⟩
  have x0 : 0 ≤ x := hx ▸ norm_nonneg _
  have y0 : 0 ≤ y := hy ▸ norm_nonneg _
  have z0 : 0 ≤ z := hz ▸ norm_nonneg _
  rw [← hx, ← hy, ← hz] at s ⊢
  rw [← hy] at l l' i2
  rw [← hz] at i1
  have k1 := mul_le_mul_of_nonneg_right o z0
  have k2 := mul_le_mul_of_nonneg_right l y0
  have k3 := mul_le_mul_of_nonneg_right l' y0
  have k4 := mul_le_mul s hq (norm_nonneg _) (by positivity)
  have k5 := mul_le_mul_of_nonneg_left hq z0
  have k6 : 2 * F * y * y ≤ y ^ 2 := by nlinarith [sq_nonneg y]
  have k7 : 3 * (x + y) ^ 2 * F ≤ 3 / 2 * (x + y) ^ 2 := by nlinarith [sq_nonneg (x + y)]
  nlinarith [mul_nonneg x0 y0, sq_nonneg x]

theorem J2_diff {F : ℝ} (hF : F ≤ 1 / 2) (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ F) (hr : ‖r‖ ≤ F) (hw : ‖w‖ ≤ 1 / 2)
    (hw' : ‖w'‖ ≤ 1 / 2) :
    ‖J2 p q w - J2 q r w'‖ ≤ 12 * F * ‖w - w'‖ + 12 * (‖p - q‖ + ‖q - r‖) * ‖w'‖ := by
  have F0 : 0 ≤ F := (norm_nonneg p).trans hp
  have a1 := (qs_one (hp.trans hF)).trans (mul_le_mul_of_nonneg_left hp two_pos.le)
  have c1 := (qs_one (hq.trans hF)).trans (mul_le_mul_of_nonneg_left hq two_pos.le)
  have c2 := (qs_one (hr.trans hF)).trans (mul_le_mul_of_nonneg_left hr two_pos.le)
  have b2 := qs_one hw'
  have da := qs_lip (hp.trans hF) (hq.trans hF)
  have dc := qs_lip (hq.trans hF) (hr.trans hF)
  have db := qs_lip hw hw'
  obtain ⟨a, ha⟩ : ∃ a, a = qs p - 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = qs q - 1 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ a, a = qs r - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = qs w - 1 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ a, a = qs w' - 1 := ⟨_, rfl⟩
  have da : ‖a - c‖ ≤ 2 * ‖p - q‖ := by rw [ha, hc, sub_sub_sub_cancel_right]; exact da
  have dc : ‖c - c'‖ ≤ 2 * ‖q - r‖ := by rw [hc, hc', sub_sub_sub_cancel_right]; exact dc
  have db : ‖b - b'‖ ≤ 2 * ‖w - w'‖ := by rw [hb, hb', sub_sub_sub_cancel_right]; exact db
  unfold J2
  rw [← ha] at a1
  rw [← hc] at c1
  rw [← hc'] at c2
  rw [← hb'] at b2
  rw [← ha, ← hc, ← hc', ← hb, ← hb']
  have e : a * b + b * star c + a * b * star c - (c * b' + b' * star c' + c * b' * star c')
      = (a * (b - b') + (a - c) * b') + ((b - b') * star c + b' * star (c - c'))
        + ((a * (b - b') + (a - c) * b') * star c + c * b' * star (c - c')) := by
    rw [star_sub]; noncomm_ring
  obtain ⟨x, hx⟩ : ∃ x, x = ‖p - q‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ‖q - r‖ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ‖w - w'‖ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ z, z = ‖w'‖ := ⟨_, rfl⟩
  rw [← hx] at da ⊢
  rw [← hy] at dc ⊢
  rw [← hz] at db ⊢
  rw [← ht] at b2 ⊢
  have x0 : 0 ≤ x := hx ▸ norm_nonneg _
  have y0 : 0 ≤ y := hy ▸ norm_nonneg _
  have z0 : 0 ≤ z := hz ▸ norm_nonneg _
  have t0 : 0 ≤ t := ht ▸ norm_nonneg _
  have h1 : ‖a * (b - b') + (a - c) * b'‖ ≤ 4 * F * z + 4 * x * t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul a1 db (norm_nonneg _) (by positivity)
    have := mul_le_mul da b2 (norm_nonneg _) (by positivity)
    linarith
  have h2 : ‖(b - b') * star c + b' * star (c - c')‖ ≤ 4 * F * z + 4 * y * t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_star]
    have := mul_le_mul db c1 (norm_nonneg _) (by positivity)
    have := mul_le_mul b2 dc (norm_nonneg _) (by positivity)
    linarith
  have c1' : ‖c‖ ≤ 1 := by linarith
  have h3 : ‖(a * (b - b') + (a - c) * b') * star c + c * b' * star (c - c')‖ ≤ 4 * F * z + 4 * x * t + 4 * y * t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
    have := mul_le_mul h1 c1' (norm_nonneg _) (by positivity)
    have h := mul_le_mul c1' b2 (norm_nonneg _) zero_le_one
    have := mul_le_mul h dc (norm_nonneg _) (by positivity)
    linarith
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have := mul_nonneg F0 z0; have := mul_nonneg x0 t0; have := mul_nonneg y0 t0
  linarith

/-- **Difference of the nonlinear part on consecutive links.** -/
theorem Jq_diff {F : ℝ} (hF : F ≤ 1 / 2) (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ F) (hr : ‖r‖ ≤ F) (hw : ‖w‖ ≤ 1 / 2)
    (hw' : ‖w'‖ ≤ 1 / 2) (p0 : p.re = 0) (q0 : q.re = 0) (r0 : r.re = 0) (w0 : w.re = 0) (w0' : w'.re = 0) :
    ‖Jq p q w - Jq q r w'‖ ≤ 12 * (F * (‖w - w'‖ + ‖(p - q) - (q - r)‖)
      + (‖p - q‖ + ‖q - r‖) * (‖w'‖ + ‖p - q‖ + ‖q - r‖)) := by
  have F0 : 0 ≤ F := (norm_nonneg p).trans hp
  rw [Jq_eq p0 q0 w0, Jq_eq q0 r0 w0', add_sub_add_comm, ← im_sub']
  refine (norm_add_le _ _).trans ((add_le_add (J1_diff hF hp hq hr)
    ((im_norm_le _).trans (J2_diff hF hp hq hr hw hw'))).trans ?_)
  have := mul_nonneg F0 (norm_nonneg ((p - q) - (q - r)))
  nlinarith [sq_nonneg (‖p - q‖ + ‖q - r‖)]

theorem Jq_self (p0 : p.re = 0) (hp : ‖p‖ ≤ 1 / 2) : Jq p p 0 = 0 := by
  rw [Jq_eq p0 p0 (by simp)]
  have : (0 : ℍ[ℝ]).im = 0 := by ext <;> simp
  unfold J1 J2; simp [qs_zero, this]

/-- Size of the nonlinear part. -/
theorem Jq_le {F : ℝ} (hF : F ≤ 1 / 2) (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ F) (hw : ‖w‖ ≤ 1 / 2)
    (p0 : p.re = 0) (q0 : q.re = 0) (w0 : w.re = 0) :
    ‖Jq p q w‖ ≤ 36 * F * (‖w‖ + ‖p - q‖) := by
  have h := Jq_diff hF hp hq hq hw (w' := 0) (by simp) p0 q0 q0 w0 (by simp)
  rw [Jq_self q0 (hq.trans hF)] at h
  simp only [sub_zero, sub_self, norm_zero, add_zero, zero_add] at h
  refine h.trans ?_
  have d : ‖p - q‖ ≤ 2 * F := (norm_sub_le _ _).trans (by linarith)
  have F0 : 0 ≤ F := (norm_nonneg p).trans hp
  nlinarith [mul_le_mul_of_nonneg_right d (norm_nonneg (p - q)), mul_nonneg F0 (norm_nonneg w)]

end P4
