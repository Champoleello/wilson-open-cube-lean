import P4Uniform.ChOrb
import P4Uniform.ChUniq

/-!
# The transfer kernel far from the fibre
-/

open Finset Quaternion Metric

namespace P4
variable {m : ℕ} {g A B : ℝ}

theorem re_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by simp only [Quaternion.re_mul]; ring

theorem norm_sq_sub' (p q : ℍ[ℝ]) : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (star p * q).re := by
  rw [norm_sq_comp, norm_sq_comp, norm_sq_comp]; simp; ring

theorem norm_sq_add3 (d r : ℍ[ℝ]) : ‖d‖ ^ 2 + 2 * (star d * r).re ≤ ‖d + r‖ ^ 2 := by
  have : ‖d + r‖ ^ 2 = ‖d‖ ^ 2 + ‖r‖ ^ 2 + 2 * (star d * r).re := by
    rw [norm_sq_comp, norm_sq_comp, norm_sq_comp]; simp; ring
  rw [this]; linarith [sq_nonneg ‖r‖]

/-- Defect of a quotient of units. -/
theorem vS_quot (a b : SU2) : vS (a * b⁻¹) = ‖(a : ℍ[ℝ]) - b‖ ^ 2 / 2 := by
  have na : ‖(a : ℍ[ℝ])‖ = 1 := norm_eq_of_mem_sphere a
  have nb : ‖(b : ℍ[ℝ])‖ = 1 := norm_eq_of_mem_sphere b
  have e : ((a * b⁻¹ : SU2) : ℍ[ℝ]) = a * star (b : ℍ[ℝ]) := by rw [Metric.unitSphere.coe_mul, coe_inv_star]
  unfold vS
  rw [e, norm_sq_sub', na, nb]
  have : ((a : ℍ[ℝ]) * star (b : ℍ[ℝ])).re = (star (a : ℍ[ℝ]) * b).re := by simp [Quaternion.re_mul]
  rw [this]; ring

theorem unit_star_mul (a : SU2) : star (a : ℍ[ℝ]) * a = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere a]; norm_num

/-- **Lower bound** of the temporal defect by the Dirichlet form of the gauge transformation. -/
theorem defect_ge (hm : 1 ≤ m) (hg : 0 < g) {b b' : Edge m → ℍ[ℝ]} (b0 : ∀ e, (b e).re = 0) (hb : ∀ c v, dvg (cw c b) v = 0)
    (bs : ∀ e, ‖g • b e‖ ≤ 1 / 4) (hs : 2000 * (g * √(m * Cl b)) ≤ 1) (b0' : ∀ e, (b' e).re = 0) (hb' : ∀ c v, dvg (cw c b') v = 0)
    (bs' : ∀ e, ‖g • b' e‖ ≤ 1 / 4) (hs' : 2000 * (g * √(m * Cl b')) ≤ 1) {U U' : Edge m → SU2}
    (hU : ∀ e, (U e : ℍ[ℝ]) = qs (g • b e)) (hU' : ∀ e, (U' e : ℍ[ℝ]) = qs (g • b' e)) (k : Vx m → SU2) :
    Dk (fun v => (k v : ℍ[ℝ])) / 8 ≤ ∑ e, vS (act k U' e * (U e)⁻¹) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Vx m → ℍ[ℝ], κ = fun v => (k v : ℍ[ℝ]) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Vx m → ℍ[ℝ], τ = fun v => star (κ v) := ⟨_, rfl⟩
  have n1 : ∀ v, ‖κ v‖ = 1 := fun v => by rw [hκ]; exact norm_eq_of_mem_sphere (k v)
  have uu : ∀ v, star (κ v) * κ v = 1 := fun v => by rw [hκ]; exact unit_star_mul (k v)
  have uu' : ∀ v, κ v * star (κ v) = 1 := fun v => by rw [hκ]; exact unit_mul_star (k v)
  have kκ : ∀ v, (k v : ℍ[ℝ]) = κ v := fun v => by rw [hκ]
  rw [← hκ]
  have L := (abs_le.1 (trans_lin hm b0 hb τ)).2
  have L' := (abs_le.1 (trans_lin hm b0' hb' κ)).2
  have DD : Dk τ = Dk κ := by
    unfold Dk; refine sum_congr rfl fun e _ => ?_
    rw [hτ]; dsimp only; rw [← star_sub, _root_.norm_star]
  rw [DD] at L
  have key : ∀ e, 7 / 8 * ‖κ (src e) - κ (tgt e)‖ ^ 2 - 2 * g * (b' e * (star (κ (tgt e)) * (κ (src e) - κ (tgt e)))).re
      - 2 * g * (b e * (star (τ (tgt e)) * (τ (src e) - τ (tgt e)))).re ≤ 2 * vS (act k U' e * (U e)⁻¹) := fun e => by
    obtain ⟨p, hp⟩ : ∃ p, p = κ (src e) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = κ (tgt e) := ⟨_, rfl⟩
    have np : ‖p‖ = 1 := by rw [hp, n1]
    have nq : ‖q‖ = 1 := by rw [hq, n1]
    have pp : star p * p = 1 := by rw [hp, uu]
    have qq1 : star q * q = 1 := by rw [hq, uu]
    have qq2 : q * star q = 1 := by rw [hq, uu']
    rw [vS_quot, act_coe, hU, hU', kκ, kκ, hτ]
    dsimp only
    rw [← hp, ← hq, star_star]
    have e1 : ‖p * qs (g • b' e) * star q - qs (g • b e)‖ = ‖p * qs (g • b' e) - qs (g • b e) * q‖ := by
      have : (p * qs (g • b' e) * star q - qs (g • b e)) * q = p * qs (g • b' e) - qs (g • b e) * q := by
        rw [sub_mul, mul_assoc _ (star q) q, qq1, mul_one]
      rw [← this, norm_mul, nq, mul_one]
    rw [e1]
    obtain ⟨s, hs1⟩ : ∃ s, s = sg (g • b e) := ⟨_, rfl⟩
    obtain ⟨s', hs1'⟩ : ∃ s', s' = sg (g • b' e) := ⟨_, rfl⟩
    have sB : 15 / 16 ≤ s := by
      have := pow_le_pow_left₀ (norm_nonneg _) (bs e) 2
      rw [hs1]; exact Real.le_sqrt_of_sq_le (by linarith)
    have sB' : 15 / 16 ≤ s' := by
      have := pow_le_pow_left₀ (norm_nonneg _) (bs' e) 2
      rw [hs1']; exact Real.le_sqrt_of_sq_le (by linarith)
    have e2 : p * qs (g • b' e) - qs (g • b e) * q = (p - q) + (p * qs (g • b' e) - qs (g • b e) * q - (p - q)) := by abel
    have e3 : (star (p - q) * (p * qs (g • b' e) - qs (g • b e) * q - (p - q))).re
        = (s + s' - 2) * (‖p - q‖ ^ 2 / 2) - g * (b' e * (star q * (p - q))).re - g * (b e * (q * (star p - star q))).re := by
      have h1 : ‖p - q‖ ^ 2 / 2 = 1 - (star p * q).re := by rw [norm_sq_sub', np, nq]; ring
      have pc := congrArg (fun x : ℍ[ℝ] => x.re) pp
      have qc := congrArg (fun x : ℍ[ℝ] => x.re) qq1
      rw [h1]
      have x1 : qs (g • b' e) = (s' : ℍ[ℝ]) + g • b' e := by rw [hs1']; rfl
      have x2 : qs (g • b e) = (s : ℍ[ℝ]) + g • b e := by rw [hs1]; rfl
      have r1 : (b' e * (star q * (p - q))).re = (b' e * (star q * p)).re := by
        rw [mul_sub, qq1, mul_sub, Quaternion.re_sub, mul_one, b0' e, sub_zero]
      have r2 : (b e * (q * (star p - star q))).re = (b e * (q * star p)).re := by
        rw [mul_sub, qq2, mul_sub, Quaternion.re_sub, mul_one, b0 e, sub_zero]
      have y1 : (star p * p * b' e).re = 0 := by rw [pp, one_mul, b0' e]
      have y2 : (b e * (q * star q)).re = 0 := by rw [qq2, mul_one, b0 e]
      rw [r1, r2, x1, x2]
      simp at pc qc y1 y2 ⊢
      linear_combination (s' - 1) * pc + (s - 1) * qc + g * y1 + g * y2
    have t := norm_sq_add3 (p - q) (p * qs (g • b' e) - qs (g • b e) * q - (p - q))
    rw [← e2, e3] at t
    have pos := sq_nonneg ‖p - q‖
    nlinarith
  have tot := sum_le_sum fun e (_ : e ∈ univ) => key e
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at tot
  have DE : Dk κ = ∑ e, ‖κ (src e) - κ (tgt e)‖ ^ 2 := rfl
  rw [← DE] at tot
  have D0 := Dk_nonneg κ
  have small : ∀ {c : Edge m → ℍ[ℝ]}, 2000 * (g * √(m * Cl c)) ≤ 1 → g * (300 * √(m * Cl c) * Dk κ) ≤ 3 / 20 * Dk κ := fun {c} hc => by
    calc _ = 3 / 20 * (2000 * (g * √(m * Cl c))) * Dk κ := by ring
      _ ≤ 3 / 20 * 1 * Dk κ := by gcongr
      _ = _ := by ring
  have a1 := (mul_le_mul_of_nonneg_left L hg.le).trans (small hs)
  have a2 := (mul_le_mul_of_nonneg_left L' hg.le).trans (small hs')
  linarith

/-- A gauge transformation with small Dirichlet form is, up to a constant, in the fibre of the chart. -/
theorem small_gauge (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) (k : Vx m → SU2)
    (hk : Dk (fun v => (k v : ℍ[ℝ])) ≤ g ^ 2 * B) : ∃ ζ' ∈ Rg m A B, ∃ a : SU2, ∀ v, k v = hT g ζ' v * a := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨a0, ha⟩ : ∃ a : ℍ[ℝ], a = ((Fintype.card (Vx m) : ℝ)⁻¹) • ∑ v, (k v : ℍ[ℝ]) := ⟨_, rfl⟩
  have hV : (Fintype.card (Vx m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have κ0 : ∑ v, ((k v : ℍ[ℝ]) - a0) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, ha, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hV, one_smul, sub_self]
  have D : Dk (fun v => (k v : ℍ[ℝ]) - a0) = Dk (fun v => (k v : ℍ[ℝ])) := by unfold Dk; simp
  have b := (vtx hm _ κ0).1
  rw [D] at b
  have gB : 162 * (g ^ 2 * B) ≤ (1 / 100) ^ 2 := by
    have : g ^ 2 * B ≤ g ^ 2 * m * (A + B) := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg g); nlinarith
    linarith
  have near : ∀ v, ‖(k v : ℍ[ℝ]) - a0‖ ≤ 1 / 100 := fun v => le_of_sq_le_sq ((b v).trans (by linarith)) (by norm_num)
  have nk : ∀ v, ‖(k v : ℍ[ℝ])‖ = 1 := fun v => norm_eq_of_mem_sphere (k v)
  have na : 99 / 100 ≤ ‖a0‖ := by
    have := norm_sub_norm_le (k 0 : ℍ[ℝ]) a0
    have := near 0; have := nk 0; linarith
  have na0 : ‖a0‖ ≠ 0 := by linarith
  obtain ⟨a, haS⟩ : ∃ a : SU2, (a : ℍ[ℝ]) = ‖a0‖⁻¹ • a0 :=
    ⟨⟨‖a0‖⁻¹ • a0, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ na0]⟩, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Vx m → ℍ[ℝ], h = fun v => (k v : ℍ[ℝ]) * star (a : ℍ[ℝ]) := ⟨_, rfl⟩
  have nh : ∀ v, ‖h v‖ = 1 := fun v => by rw [hh]; dsimp only; rw [norm_mul, _root_.norm_star, nk, norm_eq_of_mem_sphere a, one_mul]
  have as : a0 * star (a : ℍ[ℝ]) = (‖a0‖ : ℍ[ℝ]) := by
    rw [haS, Quaternion.star_smul, mul_smul_comm, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← Quaternion.coe_smul, smul_eq_mul,
      inv_mul_cancel_left₀ na0]
  have h0 : ∀ v, h v = (‖a0‖ : ℍ[ℝ]) + ((k v : ℍ[ℝ]) - a0) * star (a : ℍ[ℝ]) := fun v => by rw [hh]; dsimp only; rw [sub_mul, as]; abel
  have hre : ∀ v, 0 ≤ (h v).re := fun v => by
    have x : |(((k v : ℍ[ℝ]) - a0) * star (a : ℍ[ℝ])).re| ≤ 1 / 100 := by
      refine (abs_re_le _).trans ?_
      rw [norm_mul, _root_.norm_star, norm_eq_of_mem_sphere a, mul_one]; exact near v
    rw [h0, Quaternion.re_add, Quaternion.re_coe]; linarith [(abs_le.1 x).1]
  obtain ⟨t, ht⟩ : ∃ t : Vx m → ℍ[ℝ], t = fun v => g⁻¹ • (h v).im := ⟨_, rfl⟩
  have t0 : ∀ v, (t v).re = 0 := fun v => by rw [ht]; simp
  have gt : ∀ v, g • t v = (h v).im := fun v => by rw [ht]; dsimp only; rw [smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  have imsum : ∀ s : Finset (Vx m), ∑ v ∈ s, (h v).im = (∑ v ∈ s, h v).im := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => ext <;> simp
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih]; ext <;> simp
  have ts : ∑ v, t v = 0 := by
    rw [ht]; dsimp only
    rw [← smul_sum, imsum]
    have : ∑ v, h v = ((Fintype.card (Vx m) : ℝ) * ‖a0‖ : ℝ) := by
      simp only [h0]
      rw [sum_add_distrib, ← sum_mul, κ0, zero_mul, add_zero, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← Quaternion.coe_smul, smul_eq_mul]
    rw [this, im_coe, smul_zero]
  obtain ⟨b1, b2⟩ := mk_spec (b := fun _ : Edge m => (0 : ℍ[ℝ])) (t := t) (fun _ => rfl) (fun c v => by
    have := dvg_sub' (cw c fun _ : Edge m => (0 : ℍ[ℝ])) (cw c fun _ : Edge m => (0 : ℍ[ℝ])) v
    unfold cw at *; simpa [co_zero] using this) t0 ts
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = mk (fun _ : Edge m => (0 : ℍ[ℝ])) t := ⟨_, rfl⟩
  rw [← hζ] at b1 b2
  have G : Gd ζ ≤ B := by
    unfold Gd
    rw [b2]
    have : ∀ e : Edge m, ‖t (src e) - t (tgt e)‖ ^ 2 ≤ g⁻¹ ^ 2 * ‖(k (src e) : ℍ[ℝ]) - k (tgt e)‖ ^ 2 := fun e => by
      rw [ht]; dsimp only
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_of_nonneg (inv_pos.2 hg).le]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
      rw [← im_sub']; refine (im_norm_le _).trans (le_of_eq ?_)
      rw [hh]; dsimp only
      rw [← sub_mul, norm_mul, _root_.norm_star, norm_eq_of_mem_sphere a, mul_one]
    refine (sum_le_sum fun e _ => this e).trans ?_
    rw [← mul_sum]
    calc _ ≤ g⁻¹ ^ 2 * (g ^ 2 * B) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = B := by field_simp
  have hR : ζ ∈ Rg m A B := (show _ ∧ _ from ⟨by rw [b1]; unfold Cl cw; simp [co_zero, curl_eq, hA], G⟩)
  refine ⟨ζ, hR, a, fun v => Subtype.ext ?_⟩
  rw [Metric.unitSphere.coe_mul, hT_coe (Sm_of hm hg hA hB hs hR), b2, gt, qs_of_unit (nh v) (hre v), hh]
  dsimp only
  rw [mul_assoc, unit_star_mul, mul_one]

/-- **Fibre tail.** Outside the fibre of the chart the temporal defect is large. -/
theorem fibre_tail (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) {ζ : WF m}
    (hζ : ζ ∈ Rg m A B) {V : Edge m → SU2} (hV : V ∈ SA g A) (hn : V ∉ Or g A B) : g ^ 2 * B / 8 ≤ ∑ e, vS (V e * (sB g ζ e)⁻¹) := by
  obtain ⟨k, ζ', h', e⟩ := hV
  have hz : ζ' ∈ Rg m A B := (show _ ∧ _ from ⟨h'.1, h'.2.trans hB⟩)
  have eV : V = act k⁻¹ (sB g ζ') := by rw [← e]; funext e; simp [act, mul_assoc]
  have S := Sm_of hm hg hA hB hs hζ
  have S' := Sm_of hm hg hA hB hs hz
  have big : g ^ 2 * B ≤ Dk (fun v => ((k⁻¹ : Vx m → SU2) v : ℍ[ℝ])) := by
    by_contra hc
    refine hn ?_
    rw [eV, gauge_set hm hg hA hB hs hz]
    exact small_gauge hm hg hA hB hs _ (not_le.1 hc).le
  have := defect_ge hm hg (bq_re ζ) (fun c => bq_dvg c ζ) (fun e => (sB_coe hg S e).1) S.2.2 (bq_re ζ') (fun c => bq_dvg c ζ')
    (fun e => (sB_coe hg S' e).1) S'.2.2 (fun e => (sB_coe hg S e).2) (fun e => (sB_coe hg S' e).2) k⁻¹
  rw [eV]; linarith

end P4
