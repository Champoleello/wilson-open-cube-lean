import P4Uniform.GLine

/-!
# Quaternion fields on the open cube
-/

open Quaternion Finset

namespace P4
variable {m : ℕ}

/-- One component of a field. -/
def cw (c : Fin 3) (w : Edge m → ℍ[ℝ]) (e : Edge m) : ℝ := co c (w e)

def EH (w : Edge m → ℍ[ℝ]) : ℝ := ∑ c, HH (cw c w)
def Dv (w : Edge m → ℍ[ℝ]) : ℝ := ∑ c, ∑ v, dvg (cw c w) v ^ 2
def Cl (w : Edge m → ℍ[ℝ]) : ℝ := ∑ c, ∑ f, curl (cw c w) f ^ 2
noncomputable def N2 (w : Edge m → ℍ[ℝ]) : ℝ := ∑ e, ‖w e‖ ^ 2
noncomputable def N4 (w : Edge m → ℍ[ℝ]) : ℝ := ∑ e, ‖w e‖ ^ 4
noncomputable def N6 (w : Edge m → ℍ[ℝ]) : ℝ := ∑ e, ‖w e‖ ^ 6

theorem EH_eq (w : Edge m → ℍ[ℝ]) : EH w = Cl w + Dv w := by unfold EH Cl Dv HH; rw [sum_add_distrib]
theorem Dv_nonneg (w : Edge m → ℍ[ℝ]) : 0 ≤ Dv w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
theorem Cl_nonneg (w : Edge m → ℍ[ℝ]) : 0 ≤ Cl w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
theorem EH_nonneg (w : Edge m → ℍ[ℝ]) : 0 ≤ EH w := sum_nonneg fun _ _ => HH_nonneg _
theorem N4_nonneg (w : Edge m → ℍ[ℝ]) : 0 ≤ N4 w := sum_nonneg fun _ _ => by positivity

theorem N2_le (hm : 1 ≤ m) (w : Edge m → ℍ[ℝ]) (h : ∀ e, (w e).re = 0) : N2 w ≤ 3 * m ^ 2 * EH w := by
  unfold N2 EH
  simp only [← sum_co (h _)]
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun c _ => (edge_bounds hm (cw c w)).1

theorem cube_three (a : Fin 3 → ℝ) (h : ∀ c, 0 ≤ a c) : (∑ c, a c) ^ 3 ≤ 9 * ∑ c, a c ^ 3 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [mul_nonneg (add_nonneg h0 h1) (sq_nonneg (a 0 - a 1)), mul_nonneg (add_nonneg h1 h2) (sq_nonneg (a 1 - a 2)),
    mul_nonneg (add_nonneg h0 h2) (sq_nonneg (a 0 - a 2)), mul_nonneg h0 (sq_nonneg (a 1 - a 2)),
    mul_nonneg h1 (sq_nonneg (a 0 - a 2)), mul_nonneg h2 (sq_nonneg (a 0 - a 1))]

theorem N6_le (hm : 1 ≤ m) (w : Edge m → ℍ[ℝ]) (h : ∀ e, (w e).re = 0) : N6 w ≤ 9 ^ 8 * 2 * EH w ^ 3 := by
  have a : N6 w ≤ 9 * ∑ c, ∑ e, cw c w e ^ 6 := by
    unfold N6
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun e _ => ?_
    calc ‖w e‖ ^ 6 = (∑ c, co c (w e) ^ 2) ^ 3 := by rw [sum_co (h e)]; ring
      _ ≤ 9 * ∑ c, (co c (w e) ^ 2) ^ 3 := cube_three _ fun _ => sq_nonneg _
      _ = _ := by congr 1; exact sum_congr rfl fun c _ => by unfold cw; ring
  have b : ∑ c, ∑ e, cw c w e ^ 6 ≤ 9 ^ 7 * 2 * ∑ c, HH (cw c w) ^ 3 := by
    rw [mul_sum]; exact sum_le_sum fun c _ => (edge_bounds hm (cw c w)).2
  have c : ∑ c, HH (cw c w) ^ 3 ≤ EH w ^ 3 := by
    unfold EH
    have h0 := HH_nonneg (cw 0 w); have h1 := HH_nonneg (cw 1 w); have h2 := HH_nonneg (cw 2 w)
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have : 0 ≤ HH (cw 0 w) * HH (cw 1 w) := by positivity
    have : 0 ≤ HH (cw 0 w) * HH (cw 2 w) := by positivity
    have : 0 ≤ HH (cw 1 w) * HH (cw 2 w) := by positivity
    have e : (HH (cw 0 w) + HH (cw 1 w) + HH (cw 2 w)) ^ 3 = HH (cw 0 w) ^ 3 + HH (cw 1 w) ^ 3 + HH (cw 2 w) ^ 3
      + (3 * (HH (cw 0 w) * HH (cw 1 w)) * (HH (cw 0 w) + HH (cw 1 w)) + 3 * (HH (cw 0 w) * HH (cw 2 w)) * (HH (cw 0 w) + HH (cw 2 w))
        + 3 * (HH (cw 1 w) * HH (cw 2 w)) * (HH (cw 1 w) + HH (cw 2 w)) + 6 * (HH (cw 0 w) * HH (cw 1 w)) * HH (cw 2 w)) := by ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  linarith

/-- `ℓ⁴` bound. -/
theorem N4_le (hm : 1 ≤ m) (w : Edge m → ℍ[ℝ]) (h : ∀ e, (w e).re = 0) : N4 w ≤ 9 ^ 5 * m * EH w ^ 2 := by
  have E0 := EH_nonneg w
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun e => ‖w e‖) fun e => ‖w e‖ ^ 3
  have e1 : ∑ e, ‖w e‖ * ‖w e‖ ^ 3 = N4 w := sum_congr rfl fun _ _ => by ring
  have e2 : ∑ e, (‖w e‖ ^ 3) ^ 2 = N6 w := sum_congr rfl fun _ _ => by ring
  rw [e1, e2] at cs
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc N4 w ^ 2 ≤ N2 w * N6 w := cs
    _ ≤ (3 * m ^ 2 * EH w) * (9 ^ 8 * 2 * EH w ^ 3) :=
        mul_le_mul (N2_le hm w h) (N6_le hm w h) (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 3 * 9 ^ 8 * 2 * (m ^ 2 * EH w ^ 4) := by ring
    _ ≤ (9 ^ 5) ^ 2 * (m ^ 2 * EH w ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

theorem sup_le (hm : 1 ≤ m) (w : Edge m → ℍ[ℝ]) (h : ∀ e, (w e).re = 0) (e : Edge m) : ‖w e‖ ^ 2 ≤ 9 ^ 3 * EH w := by
  have E0 := EH_nonneg w
  have a : ‖w e‖ ^ 6 ≤ N6 w := single_le_sum (f := fun e => ‖w e‖ ^ 6) (fun _ _ => by positivity) (mem_univ e)
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  calc (‖w e‖ ^ 2) ^ 3 = ‖w e‖ ^ 6 := by ring
    _ ≤ 9 ^ 8 * 2 * EH w ^ 3 := a.trans (N6_le hm w h)
    _ ≤ 9 ^ 9 * EH w ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- Sum over all lines of the squared differences along the line. -/
noncomputable def Ln (w : Edge m → ℍ[ℝ]) : ℝ := ∑ j, ∑ k, ∑ i, ‖dvH (fun i => w (ex i j k)) i‖ ^ 2
  + (∑ i, ∑ k, ∑ j, ‖dvH (fun j => w (ey i j k)) j‖ ^ 2 + ∑ i, ∑ j, ∑ k, ‖dvH (fun k => w (ez i j k)) k‖ ^ 2)

theorem line_co {w : Fin m → ℍ[ℝ]} (h : ∀ i, (w i).re = 0) (k : Fin (m + 1)) :
    ‖dvH w k‖ ^ 2 = ∑ c, dv (fun i => co c (w i)) k ^ 2 := by
  rw [← sum_co (dvH_re h k)]; exact sum_congr rfl fun c _ => by rw [co_dvH]

theorem swap3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : Fin 3 → A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ x, ∑ c, f c a b x = ∑ c, ∑ a, ∑ b, ∑ x, f c a b x := by
  symm
  rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

theorem Ln_eq (w : Edge m → ℍ[ℝ]) (h : ∀ e, (w e).re = 0) : Ln w = ∑ c, (∑ j, ∑ k, ∑ i, dv (fun i => cw c w (ex i j k)) i ^ 2
    + (∑ i, ∑ k, ∑ j, dv (fun j => cw c w (ey i j k)) j ^ 2 + ∑ i, ∑ j, ∑ k, dv (fun k => cw c w (ez i j k)) k ^ 2)) := by
  unfold Ln
  simp only [line_co (fun _ => h _)]
  rw [swap3, swap3, swap3, sum_add_distrib, sum_add_distrib]; rfl

theorem Ln_le (w : Edge m → ℍ[ℝ]) (h : ∀ e, (w e).re = 0) : Ln w ≤ EH w := by
  rw [Ln_eq w h]
  refine sum_le_sum fun c _ => ?_
  have := weitz (cw c w)
  have z : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ), 0 ≤ ∑ a, ∑ b, ∑ c, f a b c ^ 2 :=
    fun f => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold HH
  rw [this]
  simp only [sum_add_distrib]
  have a1 := z fun i k j => gr (fun j => cw c w (ex i j k)) j
  have a2 := z fun i j k => gr (fun k => cw c w (ex i j k)) k
  have a3 := z fun j k i => gr (fun i => cw c w (ey i j k)) i
  have a4 := z fun j i k => gr (fun k => cw c w (ey i j k)) k
  have a5 := z fun k j i => gr (fun i => cw c w (ez i j k)) i
  have a6 := z fun k i j => gr (fun j => cw c w (ez i j k)) j
  linarith

theorem Dv_le (w : Edge m → ℍ[ℝ]) (h : ∀ e, (w e).re = 0) : Dv w ≤ 3 * Ln w := by
  rw [Ln_eq w h, mul_sum]
  refine sum_le_sum fun c _ => ?_
  have t : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + (b ^ 2 + c ^ 2)) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have e1 : ∑ j, ∑ k, ∑ i, dv (fun i => cw c w (ex i j k)) i ^ 2 = ∑ i, ∑ j, ∑ k, dv (fun i => cw c w (ex i j k)) i ^ 2 := by
    rw [sum_congr rfl fun j _ => sum_comm]; exact sum_comm
  have e2 : ∑ i, ∑ k, ∑ j, dv (fun j => cw c w (ey i j k)) j ^ 2 = ∑ i, ∑ j, ∑ k, dv (fun j => cw c w (ey i j k)) j ^ 2 :=
    sum_congr rfl fun i _ => sum_comm
  rw [e1, e2, sum_vx]
  simp only [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => t _ _ _

/-- Nonlinear part of a gauge change of the whole field. -/
noncomputable def JF (φ : Vx m → ℍ[ℝ]) (w : Edge m → ℍ[ℝ]) (e : Edge m) : ℍ[ℝ] := Jq (φ (src e)) (φ (tgt e)) (w e)

/-- Minus the gradient. -/
noncomputable def dF (φ : Vx m → ℍ[ℝ]) (e : Edge m) : ℍ[ℝ] := φ (src e) - φ (tgt e)

theorem Jq_re (p q w : ℍ[ℝ]) (hp : p.re = 0) (hq : q.re = 0) (hw : w.re = 0) : (Jq p q w).re = 0 := by
  unfold Jq; simp [hp, hq, hw]

theorem split4 (w : Edge m → ℍ[ℝ]) : N4 w = ∑ j, ∑ k, ∑ i, ‖w (ex i j k)‖ ^ 4
    + (∑ i, ∑ k, ∑ j, ‖w (ey i j k)‖ ^ 4 + ∑ i, ∑ j, ∑ k, ‖w (ez i j k)‖ ^ 4) := by
  have e1 : ∑ j, ∑ k, ∑ i, ‖w (ex i j k)‖ ^ 4 = ∑ i, ∑ j, ∑ k, ‖w (ex i j k)‖ ^ 4 := by
    rw [sum_congr rfl fun j _ => sum_comm]; exact sum_comm
  have e2 : ∑ i, ∑ k, ∑ j, ‖w (ey i j k)‖ ^ 4 = ∑ i, ∑ j, ∑ k, ‖w (ey i j k)‖ ^ 4 := sum_congr rfl fun i _ => sum_comm
  rw [e1, e2, N4, sum_edge]; simp only [Fintype.sum_prod_type]

/-- **Divergence of the nonlinear part.** -/
theorem Dv_JF {F s : ℝ} (hF : F ≤ 1 / 2) (hs : 0 < s) (φ : Vx m → ℍ[ℝ]) (w : Edge m → ℍ[ℝ])
    (h1 : ∀ v, ‖φ v‖ ≤ F) (h2 : ∀ v, (φ v).re = 0) (h3 : ∀ e, ‖w e‖ ≤ 1 / 2) (h4 : ∀ e, (w e).re = 0) :
    Dv (JF φ w) ≤ 36000 * (F ^ 2 * (EH w + EH (dF φ)) + s * N4 (dF φ) + s⁻¹ * (N4 w + N4 (dF φ))) := by
  have r1 : ∀ e, (JF φ w e).re = 0 := fun e => Jq_re _ _ _ (h2 _) (h2 _) (h4 _)
  have r2 : ∀ e, (dF φ e).re = 0 := fun e => by unfold dF; simp [h2]
  refine (Dv_le _ r1).trans ?_
  have X := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) => sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) =>
    line_J hF hs (fun i => φ (i, j, k)) (fun i => w (ex i j k)) (fun _ => h1 _) (fun _ => h2 _) (fun _ => h3 _) fun _ => h4 _
  have Y := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) =>
    line_J hF hs (fun j => φ (i, j, k)) (fun j => w (ey i j k)) (fun _ => h1 _) (fun _ => h2 _) (fun _ => h3 _) fun _ => h4 _
  have Z := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) =>
    line_J hF hs (fun k => φ (i, j, k)) (fun k => w (ez i j k)) (fun _ => h1 _) (fun _ => h2 _) (fun _ => h3 _) fun _ => h4 _
  simp only [← mul_sum, sum_add_distrib] at X Y Z
  have T : Ln (JF φ w) ≤ 12000 * (F ^ 2 * (Ln w + Ln (dF φ)) + s * N4 (dF φ) + s⁻¹ * (N4 w + N4 (dF φ))) := by
    rw [split4 w, split4 (dF φ)]
    unfold Ln
    refine (add_le_add X (add_le_add Y Z)).trans (le_of_eq ?_)
    unfold dF
    simp only [src, tgt]
    ring
  have a := Ln_le w h4
  have b := Ln_le _ r2
  have c := mul_le_mul_of_nonneg_left (add_le_add a b) (sq_nonneg F)
  linarith

end P4
