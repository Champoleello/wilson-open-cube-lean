import P4Uniform.GThm
import P4Uniform.Modes

/-!
# Splitting a link field into a gradient and a transverse field

`ζ = b + (t_u - t_v)` with `t` of mean zero and `b` of divergence zero, linear in `ζ`.
-/

open Quaternion Finset

namespace P4
variable {m : ℕ}

theorem dvg_lin {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Edge m → ℝ) (v : Vx m) :
    dvg (fun e => ∑ a ∈ s, c a * f a e) v = ∑ a ∈ s, c a * dvg (f a) v := by
  unfold dvg
  simp only [dv_sum, dv_smul]
  rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem dvg_sub' (a b : Edge m → ℝ) (v : Vx m) : dvg (fun e => a e - b e) v = dvg a v - dvg b v := by
  have := dvg_lin (univ : Finset (Fin 2)) ![1, -1] ![a, b] v
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [show dvg a v - dvg b v = 1 * dvg a v + -1 * dvg b v by ring, ← this]
  congr 1; funext e; ring

/-- Potential of a single link. -/
theorem exists_GK (m : ℕ) : ∃ G : Edge m → Vx m → ℝ, (∀ a, ∑ v, G a v = 0) ∧
    ∀ a v, dvg (fun e => G a (src e) - G a (tgt e)) v = dvg (Pi.single a 1) v := by
  obtain ⟨K, -, h⟩ := poisson
  choose φ h1 h2 using fun a : Edge m => h m (dvg (Pi.single a 1)) (sum_dvg _)
  have hV : (0 : ℝ) < Fintype.card (Vx m) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun a v => (∑ w, φ a w) / Fintype.card (Vx m) - φ a v, fun a => ?_, fun a v => ?_⟩
  · rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
  · rw [← h1]; congr 1; funext e; unfold dgr; ring

noncomputable def GK (m : ℕ) : Edge m → Vx m → ℝ := (exists_GK m).choose
theorem GK_sum (a : Edge m) : ∑ v, GK m a v = 0 := (exists_GK m).choose_spec.1 a
theorem GK_dvg (a : Edge m) (v : Vx m) : dvg (fun e => GK m a (src e) - GK m a (tgt e)) v = dvg (Pi.single a 1) v :=
  (exists_GK m).choose_spec.2 a v

/-- Scalar potential. -/
noncomputable def tl (u : Edge m → ℝ) (v : Vx m) : ℝ := ∑ a, u a * GK m a v
/-- Scalar transverse part. -/
noncomputable def bl (u : Edge m → ℝ) (e : Edge m) : ℝ := u e - (tl u (src e) - tl u (tgt e))

theorem tl_sum (u : Edge m → ℝ) : ∑ v, tl u v = 0 := by
  unfold tl; rw [sum_comm]; simp only [← mul_sum, GK_sum, mul_zero, sum_const_zero]

theorem bl_dvg (u : Edge m → ℝ) (v : Vx m) : dvg (bl u) v = 0 := by
  have e1 : (fun e => tl u (src e) - tl u (tgt e)) = fun e => ∑ a, u a * (GK m a (src e) - GK m a (tgt e)) := by
    funext e; unfold tl; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have e2 : u = fun e => ∑ a, u a * (Pi.single a 1 : Edge m → ℝ) e := by
    funext e; simp [Pi.single_apply]
  have : dvg (bl u) v = dvg u v - dvg (fun e => tl u (src e) - tl u (tgt e)) v := dvg_sub' _ _ v
  rw [this, e1, dvg_lin]
  have e3 : dvg u v = ∑ a, u a * dvg (Pi.single a 1) v := by
    conv_lhs => rw [e2]
    exact dvg_lin _ _ _ _
  rw [e3, ← sum_sub_distrib]
  exact sum_eq_zero fun a _ => by rw [GK_dvg]; ring

theorem orth_grad {b : Edge m → ℝ} (hb : ∀ v, dvg b v = 0) (t : Vx m → ℝ) : ∑ e, b e * (t (src e) - t (tgt e)) = 0 := by
  rw [grad_adj]; simp [hb]

/-- Uniqueness of the splitting. -/
theorem split_unique {u b : Edge m → ℝ} {t : Vx m → ℝ} (ht : ∑ v, t v = 0) (hb : ∀ v, dvg b v = 0)
    (h : ∀ e, u e = b e + (t (src e) - t (tgt e))) : tl u = t ∧ bl u = b := by
  have hd : ∀ v, dvg (fun e => bl u e - b e) v = 0 := fun v => by rw [dvg_sub', bl_dvg, hb, sub_zero]
  have hg : ∀ e, bl u e - b e = (fun v => t v - tl u v) (src e) - (fun v => t v - tl u v) (tgt e) := fun e => by
    unfold bl; rw [h e]; ring
  have o := orth_grad hd fun v => t v - tl u v
  simp only [← hg, ← sq] at o
  have z : ∀ e, bl u e - b e = 0 := fun e => by
    have := (sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg _).1 o e (mem_univ e)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨?_, funext fun e => by linarith [z e]⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · funext v
    have a := tl_sum u
    have : ∀ f : Vx 0 → ℝ, ∑ v, f v = f v := fun f => by
      refine sum_eq_single v (fun w _ h => absurd (Prod.ext ?_ (Prod.ext ?_ ?_)) h) (by simp) <;> exact Subsingleton.elim (α := Fin 1) _ _
    rw [this] at a ht
    rw [a, ht]
  · have P := (vertex_bounds hm (fun v => t v - tl u v) (by rw [sum_sub_distrib, ht, tl_sum, sub_zero])).1
    have : ∀ e, dgr (fun v => t v - tl u v) e = 0 := fun e => by
      have := z e; rw [hg] at this; unfold dgr; linarith
    simp only [this] at P
    funext v
    have := (sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg _).1 (le_antisymm (by simpa using P) (sum_nonneg fun _ _ => sq_nonneg _)) v (mem_univ v)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]

/-- Pythagoras. -/
theorem split_sq (u : Edge m → ℝ) : ∑ e, u e ^ 2 = ∑ e, bl u e ^ 2 + ∑ e, (tl u (src e) - tl u (tgt e)) ^ 2 := by
  have o := orth_grad (bl_dvg u) (tl u)
  have : ∀ e, u e ^ 2 = bl u e ^ 2 + (tl u (src e) - tl u (tgt e)) ^ 2 + 2 * (bl u e * (tl u (src e) - tl u (tgt e))) := fun e => by
    unfold bl; ring
  simp only [this, sum_add_distrib, ← mul_sum, o]; ring

theorem curl_bl (u : Edge m → ℝ) (f : Face m) : curl (bl u) f = curl u f := by
  have := curl_grad (tl u) f
  rw [curl_eq] at this ⊢
  rw [curl_eq]; unfold bl; linarith

/-- Fields on the links, with the euclidean norm. -/
abbrev WF (m : ℕ) := EuclideanSpace ℝ (Edge m × Fin 3)

/-- Imaginary quaternion of a vector. -/
def iq (x : Fin 3 → ℝ) : ℍ[ℝ] := ⟨0, x 0, x 1, x 2⟩

theorem iq_re (x : Fin 3 → ℝ) : (iq x).re = 0 := rfl
theorem co_iq (c : Fin 3) (x : Fin 3 → ℝ) : co c (iq x) = x c := by fin_cases c <;> rfl
theorem iq_co {q : ℍ[ℝ]} (h : q.re = 0) : iq (fun c => co c q) = q := by ext <;> simp [iq, co, h]
theorem iq_add (x y : Fin 3 → ℝ) : iq (fun c => x c + y c) = iq x + iq y := by ext <;> simp [iq]
theorem iq_sub (x y : Fin 3 → ℝ) : iq (fun c => x c - y c) = iq x - iq y := by ext <;> simp [iq]
theorem iq_smul (s : ℝ) (x : Fin 3 → ℝ) : iq (fun c => s * x c) = s • iq x := by ext <;> simp [iq]
theorem norm_iq (x : Fin 3 → ℝ) : ‖iq x‖ ^ 2 = ∑ c, x c ^ 2 := by
  rw [← sum_co (iq_re x)]; exact sum_congr rfl fun c _ => by rw [co_iq]

/-- Component of a field. -/
def cc (c : Fin 3) (ζ : WF m) (e : Edge m) : ℝ := ζ (e, c)

/-- The vertex field `t`. -/
noncomputable def tq (ζ : WF m) (v : Vx m) : ℍ[ℝ] := iq fun c => tl (cc c ζ) v
/-- The transverse field `b`. -/
noncomputable def bq (ζ : WF m) (e : Edge m) : ℍ[ℝ] := iq fun c => bl (cc c ζ) e
def zq (ζ : WF m) (e : Edge m) : ℍ[ℝ] := iq fun c => cc c ζ e

theorem tl_line (u v : Edge m → ℝ) (s : ℝ) (x : Vx m) : tl (fun e => u e + s * v e) x = tl u x + s * tl v x := by
  unfold tl; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem tq_line (ζ h : WF m) (s : ℝ) (v : Vx m) : tq (ζ + s • h) v = tq ζ v + s • tq h v := by
  unfold tq; rw [← iq_smul, ← iq_add]; congr 1; funext c; exact tl_line _ _ _ _

theorem bq_line (ζ h : WF m) (s : ℝ) (e : Edge m) : bq (ζ + s • h) e = bq ζ e + s • bq h e := by
  unfold bq; rw [← iq_smul, ← iq_add]; congr 1; funext c
  have a := tl_line (cc c ζ) (cc c h) s (src e); have b := tl_line (cc c ζ) (cc c h) s (tgt e)
  have x : cc c (ζ + s • h) = fun e => cc c ζ e + s * cc c h e := rfl
  unfold bl; rw [x, a, b]; ring

theorem zq_eq (ζ : WF m) (e : Edge m) : zq ζ e = bq ζ e + (tq ζ (src e) - tq ζ (tgt e)) := by
  unfold zq bq tq; rw [← iq_sub, ← iq_add]; congr 1; funext c; unfold bl; ring

theorem bq_re (ζ : WF m) (e : Edge m) : (bq ζ e).re = 0 := rfl
theorem tq_re (ζ : WF m) (v : Vx m) : (tq ζ v).re = 0 := rfl

theorem cw_bq (c : Fin 3) (ζ : WF m) : cw c (bq ζ) = bl (cc c ζ) := by funext e; exact co_iq c _

theorem bq_dvg (c : Fin 3) (ζ : WF m) (v : Vx m) : dvg (cw c (bq ζ)) v = 0 := by rw [cw_bq]; exact bl_dvg _ v

/-- Size of the gradient part. -/
noncomputable def Gd (ζ : WF m) : ℝ := ∑ e, ‖tq ζ (src e) - tq ζ (tgt e)‖ ^ 2

theorem Gd_nonneg (ζ : WF m) : 0 ≤ Gd ζ := sum_nonneg fun _ _ => sq_nonneg _

theorem Gd_eq (ζ : WF m) : Gd ζ = ∑ c, ∑ e, (tl (cc c ζ) (src e) - tl (cc c ζ) (tgt e)) ^ 2 := by
  unfold Gd; rw [sum_comm]; refine sum_congr rfl fun e _ => ?_
  unfold tq; rw [← iq_sub, norm_iq]

theorem norm_split (ζ : WF m) : ‖ζ‖ ^ 2 = N2 (bq ζ) + Gd ζ := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_comm, Gd_eq]
  have : N2 (bq ζ) = ∑ c, ∑ e, bl (cc c ζ) e ^ 2 := by
    unfold N2; rw [sum_comm]; exact sum_congr rfl fun e _ => norm_iq _
  rw [this, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← split_sq]; exact sum_congr rfl fun e _ => by rw [Real.norm_eq_abs, sq_abs]; rfl

theorem Gd_le (ζ : WF m) : Gd ζ ≤ ‖ζ‖ ^ 2 := by
  rw [norm_split]; have : 0 ≤ N2 (bq ζ) := sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem EH_bq (ζ : WF m) : EH (bq ζ) = Cl (bq ζ) := by
  rw [EH_eq]; unfold Dv; simp [bq_dvg]

/-- Bounds of the vertex field. -/
theorem tq_bounds (hm : 1 ≤ m) (ζ : WF m) : (∀ v, ‖tq ζ v‖ ^ 2 ≤ 162 * Gd ζ) ∧ ∑ v, ‖tq ζ v‖ ^ 2 ≤ m ^ 2 * Gd ζ ∧
    ∑ v, ‖tq ζ v‖ ^ 4 ≤ 3 ^ 9 * m * Gd ζ ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D : Fin 3 → ℝ, D = fun c => ∑ e, (tl (cc c ζ) (src e) - tl (cc c ζ) (tgt e)) ^ 2 := ⟨_, rfl⟩
  have D0 : ∀ c, 0 ≤ D c := fun c => by rw [hD]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hG : Gd ζ = ∑ c, D c := by rw [Gd_eq, hD]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have vb : ∀ c, ∑ v, tl (cc c ζ) v ^ 2 ≤ m ^ 2 * D c ∧ ∑ v, tl (cc c ζ) v ^ 6 ≤ 9 ^ 6 * 8 * D c ^ 3 := fun c => by
    have := vertex_bounds hm (tl (cc c ζ)) (tl_sum _)
    have e : ∑ e, dgr (tl (cc c ζ)) e ^ 2 = D c := by rw [hD]; exact sum_congr rfl fun e _ => by unfold dgr; ring
    rwa [e] at this
  have h2 : ∀ v, ‖tq ζ v‖ ^ 2 = ∑ c, tl (cc c ζ) v ^ 2 := fun v => norm_iq _
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [h2, hG, mul_sum]
    refine sum_le_sum fun c _ => ?_
    have a : tl (cc c ζ) v ^ 6 ≤ _ := (single_le_sum (f := fun v => tl (cc c ζ) v ^ 6) (fun _ _ => by positivity) (mem_univ v)).trans (vb c).2
    refine le_of_pow_le_pow_left₀ three_ne_zero (mul_nonneg (by norm_num) (D0 c)) ?_
    calc (tl (cc c ζ) v ^ 2) ^ 3 = tl (cc c ζ) v ^ 6 := by ring
      _ ≤ _ := a
      _ = _ := by ring
  · simp only [h2]; rw [sum_comm, hG, mul_sum]; exact sum_le_sum fun c _ => (vb c).1
  · have q : ∀ c, ∑ v, tl (cc c ζ) v ^ 4 ≤ 3 ^ 8 * m * D c ^ 2 := fun c => by
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun v => tl (cc c ζ) v) fun v => tl (cc c ζ) v ^ 3
      have e1 : ∑ v, tl (cc c ζ) v * tl (cc c ζ) v ^ 3 = ∑ v, tl (cc c ζ) v ^ 4 := sum_congr rfl fun _ _ => by ring
      have e2 : ∑ v, (tl (cc c ζ) v ^ 3) ^ 2 = ∑ v, tl (cc c ζ) v ^ 6 := sum_congr rfl fun _ _ => by ring
      rw [e1, e2] at cs
      have := D0 c
      refine abs_le_of_sq_le_sq' (cs.trans ?_) (by positivity) |>.2
      calc _ ≤ (m ^ 2 * D c) * (9 ^ 6 * 8 * D c ^ 3) := mul_le_mul (vb c).1 (vb c).2 (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 9 ^ 6 * 8 * (m ^ 2 * D c ^ 4) := by ring
        _ ≤ (3 ^ 8) ^ 2 * (m ^ 2 * D c ^ 4) := by gcongr; norm_num
        _ = _ := by ring
    calc ∑ v, ‖tq ζ v‖ ^ 4 ≤ ∑ v, 3 * ∑ c, tl (cc c ζ) v ^ 4 := sum_le_sum fun v _ => by
          have : ‖tq ζ v‖ ^ 4 = (∑ c, tl (cc c ζ) v ^ 2) ^ 2 := by rw [← h2]; ring
          rw [this, Fin.sum_univ_three, Fin.sum_univ_three]
          nlinarith [sq_nonneg (tl (cc 0 ζ) v ^ 2 - tl (cc 1 ζ) v ^ 2), sq_nonneg (tl (cc 1 ζ) v ^ 2 - tl (cc 2 ζ) v ^ 2),
            sq_nonneg (tl (cc 0 ζ) v ^ 2 - tl (cc 2 ζ) v ^ 2)]
      _ = 3 * ∑ c, ∑ v, tl (cc c ζ) v ^ 4 := by rw [← mul_sum, sum_comm]
      _ ≤ 3 * ∑ c, 3 ^ 8 * m * D c ^ 2 := by gcongr with c; exact q c
      _ = 3 ^ 9 * m * ∑ c, D c ^ 2 := by rw [← mul_sum]; ring
      _ ≤ _ := by
          rw [hG]; gcongr
          exact sum_sq_le_sq_sum_of_nonneg fun c _ => D0 c

theorem sum_src_tgt {f : Vx m → ℝ} (h : ∀ v, 0 ≤ f v) : ∑ e, f (src e) ≤ 3 * ∑ v, f v ∧ ∑ e, f (tgt e) ≤ 3 * ∑ v, f v := by
  have a : ∀ g : Fin (m + 1) → ℝ, (∀ i, 0 ≤ g i) → ∑ i : Fin m, g i.castSucc ≤ ∑ i, g i := fun g hg => by
    rw [Fin.sum_univ_castSucc]; linarith [hg (Fin.last m)]
  have b : ∀ g : Fin (m + 1) → ℝ, (∀ i, 0 ≤ g i) → ∑ i : Fin m, g i.succ ≤ ∑ i, g i := fun g hg => by
    rw [Fin.sum_univ_succ]; linarith [hg 0]
  rw [sum_edge, sum_edge]
  simp only [Fintype.sum_prod_type]
  have n1 : ∀ j k, 0 ≤ f (j, k) := fun j k => h _
  have key : ∀ p : Fin m → Fin (m + 1), (∀ g : Fin (m + 1) → ℝ, (∀ i, 0 ≤ g i) → ∑ i, g (p i) ≤ ∑ i, g i) →
      ∑ x, ∑ y, ∑ z, f (p x, y, z) + (∑ x, ∑ y, ∑ z, f (x, p y, z) + ∑ x, ∑ y, ∑ z, f (x, y, p z)) ≤ 3 * ∑ x, ∑ y, ∑ z, f (x, y, z) := fun p hp => by
    have r1 := hp (fun x => ∑ y, ∑ z, f (x, y, z)) fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _
    have r2 : ∑ x, ∑ y, ∑ z, f (x, p y, z) ≤ ∑ x, ∑ y, ∑ z, f (x, y, z) := sum_le_sum fun x _ =>
      hp (fun y => ∑ z, f (x, y, z)) fun _ => sum_nonneg fun _ _ => h _
    have r3 : ∑ x, ∑ y, ∑ z, f (x, y, p z) ≤ ∑ x, ∑ y, ∑ z, f (x, y, z) := sum_le_sum fun x _ => sum_le_sum fun y _ =>
      hp (fun z => f (x, y, z)) fun _ => h _
    linarith
  exact ⟨key _ a, key _ b⟩

end P4
