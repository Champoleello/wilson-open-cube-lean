import P4Uniform.GLine
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cubic remainder of a gauge change in the chart of imaginary parts

`Jq p q w = Bq p q w + Rq p q w` with `Bq` bilinear (a commutator, hence traceless in colour) and `Rq` with
Lipschitz constant of second order.
-/

open Quaternion Finset Filter Topology

namespace P4

/-- Quadratic part of `Jq`. -/
noncomputable def Bq (p q w : ℍ[ℝ]) : ℍ[ℝ] := (p * w - w * q - p * q).im

/-- Remainder. -/
noncomputable def Rq (p q w : ℍ[ℝ]) : ℍ[ℝ] := Jq p q w - Bq p q w

theorem star_im {q : ℍ[ℝ]} (h : q.re = 0) : star q = -q := by ext <;> simp [h]

theorem im_coe (a : ℝ) : ((a : ℍ[ℝ])).im = 0 := by ext <;> simp

theorem Rq_eq {p q w : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) (hw : w.re = 0) : Rq p q w
    = ((sg p - 1 : ℝ) : ℍ[ℝ]) * w + ((sg w - 1 : ℝ) : ℍ[ℝ]) * p - ((sg w - 1 : ℝ) : ℍ[ℝ]) * q + ((sg q - 1 : ℝ) : ℍ[ℝ]) * w
      - ((sg p - 1 : ℝ) : ℍ[ℝ]) * q + ((sg q - 1 : ℝ) : ℍ[ℝ]) * p + ((qs p - 1) * (qs w - 1) * star (qs q - 1)).im := by
  have sq : star (qs q - 1) = ((sg q - 1 : ℝ) : ℍ[ℝ]) - q := by
    unfold qs; rw [star_sub, star_add, star_im hq, star_one, Quaternion.star_coe]; push_cast; abel
  have sq' : star (qs q) = 1 + star (qs q - 1) := by rw [star_sub, star_one]; abel
  have e : qs p * qs w * star (qs q) = 1 + (qs p - 1) + (qs w - 1) + star (qs q - 1) + (qs p - 1) * (qs w - 1)
      + (qs w - 1) * star (qs q - 1) + (qs p - 1) * star (qs q - 1) + (qs p - 1) * (qs w - 1) * star (qs q - 1) := by
    rw [sq']; noncomm_ring
  unfold Rq Jq Bq
  rw [e, sq]
  obtain ⟨T, hT⟩ : ∃ T, T = (qs p - 1) * (qs w - 1) * (((sg q - 1 : ℝ) : ℍ[ℝ]) - q) := ⟨_, rfl⟩
  rw [← hT]
  unfold qs
  ext <;> simp [hp, hq, hw] <;> ring

theorem Rq_lip {F : ℝ} (hF : F ≤ 1 / 2) {p q w p' q' w' : ℍ[ℝ]} (hp : ‖p‖ ≤ F) (hq : ‖q‖ ≤ F) (hw : ‖w‖ ≤ F)
    (hp' : ‖p'‖ ≤ F) (hq' : ‖q'‖ ≤ F) (hw' : ‖w'‖ ≤ F) (p0 : p.re = 0) (q0 : q.re = 0) (w0 : w.re = 0)
    (p0' : p'.re = 0) (q0' : q'.re = 0) (w0' : w'.re = 0) :
    ‖Rq p q w - Rq p' q' w'‖ ≤ 16 * F ^ 2 * (‖p - p'‖ + ‖q - q'‖ + ‖w - w'‖) := by
  have F0 : 0 ≤ F := (norm_nonneg p).trans hp
  -- scalar times vector
  have s1 : ∀ {a : ℍ[ℝ]}, ‖a‖ ≤ F → |sg a - 1| ≤ 2 * F ^ 2 := fun {a} ha => by
    have := sg_lip (p := a) (q := 0) hF ha (by simpa using F0)
    rw [sg_zero, sub_zero] at this
    refine this.trans ?_
    calc _ ≤ 2 * F * F := by gcongr
      _ = _ := by ring
  have sv : ∀ {a a' b b' : ℍ[ℝ]}, ‖a‖ ≤ F → ‖a'‖ ≤ F → ‖b‖ ≤ F → ‖b'‖ ≤ F →
      ‖((sg a - 1 : ℝ) : ℍ[ℝ]) * b - ((sg a' - 1 : ℝ) : ℍ[ℝ]) * b'‖ ≤ 2 * F ^ 2 * (‖a - a'‖ + ‖b - b'‖) := by
    intro a a' b b' h1 h2 h3 h4
    have e : ((sg a - 1 : ℝ) : ℍ[ℝ]) * b - ((sg a' - 1 : ℝ) : ℍ[ℝ]) * b'
        = ((sg a - 1 : ℝ) : ℍ[ℝ]) * (b - b') + ((sg a - sg a' : ℝ) : ℍ[ℝ]) * b' := by push_cast; noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [coe_mul_norm, coe_mul_norm]
    calc _ ≤ 2 * F ^ 2 * ‖b - b'‖ + 2 * F * ‖a - a'‖ * F := by
          gcongr
          · exact s1 h1
          · exact sg_lip hF h1 h2
      _ = _ := by ring
  have qb : ∀ {a : ℍ[ℝ]}, ‖a‖ ≤ F → ‖qs a - 1‖ ≤ 2 * F := fun {a} ha =>
    (qs_one (ha.trans hF)).trans (by linarith)
  have qd : ∀ {a a' : ℍ[ℝ]}, ‖a‖ ≤ F → ‖a'‖ ≤ F → ‖(qs a - 1) - (qs a' - 1)‖ ≤ 2 * ‖a - a'‖ := fun h h' => by
    rw [sub_sub_sub_cancel_right]; exact qs_lip (h.trans hF) (h'.trans hF)
  have trip : ‖((qs p - 1) * (qs w - 1) * star (qs q - 1)).im - ((qs p' - 1) * (qs w' - 1) * star (qs q' - 1)).im‖
      ≤ 8 * F ^ 2 * (‖p - p'‖ + ‖q - q'‖ + ‖w - w'‖) := by
    rw [← im_sub']
    refine (im_norm_le _).trans ?_
    obtain ⟨P, hP⟩ : ∃ P, P = qs p - 1 := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ P, P = qs q - 1 := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ P, P = qs w - 1 := ⟨_, rfl⟩
    obtain ⟨P', hP'⟩ : ∃ P, P = qs p' - 1 := ⟨_, rfl⟩
    obtain ⟨Q', hQ'⟩ : ∃ P, P = qs q' - 1 := ⟨_, rfl⟩
    obtain ⟨W', hW'⟩ : ∃ P, P = qs w' - 1 := ⟨_, rfl⟩
    have a1 := qb hp; have a2 := qb hq; have a3 := qb hw; have a4 := qb hp'; have a5 := qb hq'; have a6 := qb hw'
    have d1 := qd hp hp'; have d2 := qd hq hq'; have d3 := qd hw hw'
    rw [← hP] at a1 d1 ⊢; rw [← hQ] at a2 d2 ⊢; rw [← hW] at a3 d3 ⊢
    rw [← hP'] at a4 d1 ⊢; rw [← hQ'] at a5 d2 ⊢; rw [← hW'] at a6 d3 ⊢
    have e : P * W * star Q - P' * W' * star Q' = (P - P') * W * star Q + P' * (W - W') * star Q + P' * W' * star (Q - Q') := by
      rw [star_sub]; noncomm_ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, norm_star]
    calc _ ≤ 2 * ‖p - p'‖ * (2 * F) * (2 * F) + 2 * F * (2 * ‖w - w'‖) * (2 * F) + 2 * F * (2 * F) * (2 * ‖q - q'‖) := by gcongr
      _ = _ := by ring
  rw [Rq_eq p0 q0 w0, Rq_eq p0' q0' w0']
  have t1 := sv hp hp' hw hw'; have t2 := sv hw hw' hp hp'; have t3 := sv hw hw' hq hq'
  have t4 := sv hq hq' hw hw'; have t5 := sv hp hp' hq hq'; have t6 := sv hq hq' hp hp'
  generalize ((sg p - 1 : ℝ) : ℍ[ℝ]) * w = A1 at *
  generalize ((sg w - 1 : ℝ) : ℍ[ℝ]) * p = A2 at *
  generalize ((sg w - 1 : ℝ) : ℍ[ℝ]) * q = A3 at *
  generalize ((sg q - 1 : ℝ) : ℍ[ℝ]) * w = A4 at *
  generalize ((sg p - 1 : ℝ) : ℍ[ℝ]) * q = A5 at *
  generalize ((sg q - 1 : ℝ) : ℍ[ℝ]) * p = A6 at *
  generalize ((sg p' - 1 : ℝ) : ℍ[ℝ]) * w' = B1 at *
  generalize ((sg w' - 1 : ℝ) : ℍ[ℝ]) * p' = B2 at *
  generalize ((sg w' - 1 : ℝ) : ℍ[ℝ]) * q' = B3 at *
  generalize ((sg q' - 1 : ℝ) : ℍ[ℝ]) * w' = B4 at *
  generalize ((sg p' - 1 : ℝ) : ℍ[ℝ]) * q' = B5 at *
  generalize ((sg q' - 1 : ℝ) : ℍ[ℝ]) * p' = B6 at *
  generalize ((qs p - 1) * (qs w - 1) * star (qs q - 1)).im = A7 at *
  generalize ((qs p' - 1) * (qs w' - 1) * star (qs q' - 1)).im = B7 at *
  have e : A1 + A2 - A3 + A4 - A5 + A6 + A7 - (B1 + B2 - B3 + B4 - B5 + B6 + B7)
      = ((A1 - B1) + (A2 - B2) - (A3 - B3)) + ((A4 - B4) - (A5 - B5) + (A6 - B6)) + (A7 - B7) := by abel
  rw [e]
  have n1 := norm_add₃_le (a := (A1 - B1) + (A2 - B2) - (A3 - B3)) (b := (A4 - B4) - (A5 - B5) + (A6 - B6)) (c := A7 - B7)
  have n2 := norm_sub_le ((A1 - B1) + (A2 - B2)) (A3 - B3)
  have n3 := norm_add_le (A1 - B1) (A2 - B2)
  have n4 := norm_add_le ((A4 - B4) - (A5 - B5)) (A6 - B6)
  have n5 := norm_sub_le (A4 - B4) (A5 - B5)
  linarith

/-- Derivative along a line of a function with a local Lipschitz bound. -/
theorem deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {v : E} (h : HasDerivAt f v 0) {L : ℝ}
    (H : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖f s - f 0‖ ≤ s * L) : ‖v‖ ≤ L := by
  have t := (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => hx.ne') : 𝓝[>] (0 : ℝ) ≤ _)
  refine le_of_tendsto t.norm ?_
  filter_upwards [H, self_mem_nhdsWithin] with s hs h0
  have h0 : 0 < s := h0
  rw [slope_def_module, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
  exact hs

/-- Derivative of the remainder. -/
theorem Rq_deriv {M : ℝ} (hM : M < 1 / 2) {p q w a b c : ℍ[ℝ]} (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) (hw : ‖w‖ ≤ M)
    (p0 : p.re = 0) (q0 : q.re = 0) (w0 : w.re = 0) (a0 : a.re = 0) (b0 : b.re = 0) (c0 : c.re = 0) {v : ℍ[ℝ]}
    (h : HasDerivAt (fun s : ℝ => Rq (p + s • a) (q + s • b) (w + s • c)) v 0) :
    ‖v‖ ≤ 16 * M ^ 2 * (‖a‖ + ‖b‖ + ‖c‖) := by
  have key : ∀ F, M < F → F ≤ 1 / 2 → ‖v‖ ≤ 16 * F ^ 2 * (‖a‖ + ‖b‖ + ‖c‖) := fun F h1 h2 => by
    refine deriv_le h ?_
    have near : ∀ {x y : ℍ[ℝ]}, ‖x‖ ≤ M → ∀ᶠ s : ℝ in 𝓝[>] 0, ‖x + s • y‖ ≤ F := fun {x y} hx => by
      have : ContinuousAt (fun s : ℝ => ‖x + s • y‖) 0 := by fun_prop
      have := this.eventually_lt_const (u := F) (by simpa using hx.trans_lt h1)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
    filter_upwards [near (y := a) hp, near (y := b) hq, near (y := c) hw, self_mem_nhdsWithin] with s x y z s0
    have s0 : 0 < s := s0
    have := Rq_lip h2 x y z (hp.trans h1.le) (hq.trans h1.le) (hw.trans h1.le) (by simp [p0, a0]) (by simp [q0, b0])
      (by simp [w0, c0]) p0 q0 w0
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s0.le] at this
    simp only [zero_smul, add_zero]
    linarith
  have t : Tendsto (fun F => 16 * F ^ 2 * (‖a‖ + ‖b‖ + ‖c‖)) (𝓝[>] M) (𝓝 (16 * M ^ 2 * (‖a‖ + ‖b‖ + ‖c‖))) := by
    have : Continuous fun F => 16 * F ^ 2 * (‖a‖ + ‖b‖ + ‖c‖) := by fun_prop
    exact (this.tendsto M).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsGT hM] with F hF
  exact key F hF.1 hF.2.le

/-- Derivative of the quadratic part. -/
theorem Bq_deriv (p q w a b c : ℍ[ℝ]) : HasDerivAt (fun s : ℝ => Bq (p + s • a) (q + s • b) (w + s • c))
    ((a * w + p * c - c * q - w * b - a * q - p * b).im) 0 := by
  have e : ∀ s : ℝ, Bq (p + s • a) (q + s • b) (w + s • c) = Bq p q w + s • (a * w + p * c - c * q - w * b - a * q - p * b).im
      + (s ^ 2) • (a * c - c * b - a * b).im := fun s => by
    unfold Bq; ext <;> simp <;> ring
  simp only [e]
  obtain ⟨X, hX⟩ : ∃ X, X = (a * w + p * c - c * q - w * b - a * q - p * b).im := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ X, X = (a * c - c * b - a * b).im := ⟨_, rfl⟩
  rw [← hX, ← hY]
  have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add (Bq p q w)
  have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const Y
  have h3 := h1.add h2
  simp at h3
  exact h3

/-- A commutator has no component along its argument. -/
theorem Bq_diag (k : Fin 3) {p q w a b c : ℍ[ℝ]} (p0 : p.re = 0) (q0 : q.re = 0) (w0 : w.re = 0)
    (a0 : a.re = 0) (b0 : b.re = 0) (c0 : c.re = 0) (ha : ∀ j ≠ k, co j a = 0) (hb : ∀ j ≠ k, co j b = 0)
    (hc : ∀ j ≠ k, co j c = 0) : co k ((a * w + p * c - c * q - w * b - a * q - p * b).im) = 0 := by
  have z : ∀ {x : ℍ[ℝ]}, (∀ j ≠ k, co j x = 0) → (k ≠ 0 → x.imI = 0) ∧ (k ≠ 1 → x.imJ = 0) ∧ (k ≠ 2 → x.imK = 0) := fun h =>
    ⟨fun e => h 0 e.symm, fun e => h 1 e.symm, fun e => h 2 e.symm⟩
  have za := z ha; have zb := z hb; have zc := z hc
  rw [co_im]
  fin_cases k <;> simp at za zb zc <;> simp [co, p0, q0, w0, a0, b0, c0, za, zb, zc] 

theorem Bq_deriv_le {M : ℝ} {p q w a b c : ℍ[ℝ]} (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖(a * w + p * c - c * q - w * b - a * q - p * b).im‖ ≤ 2 * M * (‖a‖ + ‖b‖ + ‖c‖) := by
  refine (im_norm_le _).trans ?_
  have n1 := norm_sub_le (a * w + p * c - c * q - w * b - a * q) (p * b)
  have n2 := norm_sub_le (a * w + p * c - c * q - w * b) (a * q)
  have n3 := norm_sub_le (a * w + p * c - c * q) (w * b)
  have n4 := norm_sub_le (a * w + p * c) (c * q)
  have n5 := norm_add_le (a * w) (p * c)
  simp only [norm_mul] at *
  have h1 := mul_le_mul_of_nonneg_left hw (norm_nonneg a); have h2 := mul_le_mul_of_nonneg_left hq (norm_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left hq (norm_nonneg c); have h4 := mul_le_mul_of_nonneg_right hp (norm_nonneg c)
  have h5 := mul_le_mul_of_nonneg_right hw (norm_nonneg b); have h6 := mul_le_mul_of_nonneg_right hp (norm_nonneg b)
  linarith

/-- The chart is differentiable. -/
theorem qs_diff {p : ℍ[ℝ]} (hp : ‖p‖ < 1) : DifferentiableAt ℝ qs p := by
  have h : (1 : ℝ) - ‖p‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg p]
  have a : DifferentiableAt ℝ (fun p : ℍ[ℝ] => ‖p‖ ^ 2) p := (contDiff_norm_sq ℝ (n := 1)).differentiable (by norm_num) p
  have b : DifferentiableAt ℝ sg p := (a.const_sub 1).sqrt h
  have c : DifferentiableAt ℝ (fun p => ((sg p : ℝ) : ℍ[ℝ])) p := by
    have e : (fun p => ((sg p : ℝ) : ℍ[ℝ])) = fun p => sg p • (1 : ℍ[ℝ]) := by
      funext p; ext <;> simp
    rw [e]; exact b.smul_const _
  exact c.add differentiableAt_id

end P4
