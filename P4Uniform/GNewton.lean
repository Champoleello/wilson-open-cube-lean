import P4Uniform.GField
import P4Uniform.Invariant

/-!
# One Newton step towards the transverse gauge, and the curl bound
-/

open Quaternion Finset

namespace P4
variable {m : ℕ}

/-- The field of a configuration: imaginary parts. -/
def wq (U : Edge m → SU2) (e : Edge m) : ℍ[ℝ] := (U e : ℍ[ℝ]).im

theorem wq_re (U : Edge m → SU2) (e : Edge m) : (wq U e).re = 0 := by simp [wq]

theorem unit_norm (x : SU2) : ‖(x : ℍ[ℝ])‖ = 1 := norm_eq_of_mem_sphere x

theorem re_le_norm (a : ℍ[ℝ]) : |a.re| ≤ ‖a‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_im a]; nlinarith [sq_nonneg ‖a.im‖]

/-- Distance to one is controlled by the imaginary part when the real part is nonnegative. -/
theorem dist_one_le {x : SU2} (h : 0 ≤ (x : ℍ[ℝ]).re) : ‖(x : ℍ[ℝ]) - 1‖ ^ 2 ≤ 2 * ‖(x : ℍ[ℝ]).im‖ ^ 2 := by
  have a := norm_sq_im (x : ℍ[ℝ])
  have r := re_le_norm (x : ℍ[ℝ])
  rw [unit_norm] at a r
  have := (abs_le.1 r).2
  rw [dist_one, vS]; nlinarith

theorem dvg_add (u v : Edge m → ℝ) (x : Vx m) : dvg (fun e => u e + v e) x = dvg u x + dvg v x := by
  have d : ∀ (a b : Fin m → ℝ) k, dv (fun i => a i + b i) k = dv a k + dv b k := fun a b k => by
    unfold dv
    have h1 : (Fin.cons 0 (fun i => a i + b i) : Fin (m + 1) → ℝ) k = (Fin.cons 0 a : Fin (m + 1) → ℝ) k + (Fin.cons 0 b : Fin (m + 1) → ℝ) k := by
      refine Fin.cases ?_ (fun i => ?_) k <;> simp
    have h2 : (Fin.snoc (fun i => a i + b i) 0 : Fin (m + 1) → ℝ) k = (Fin.snoc a 0 : Fin (m + 1) → ℝ) k + (Fin.snoc b 0 : Fin (m + 1) → ℝ) k := by
      refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
    rw [h1, h2]; ring
  unfold dvg; rw [d, d, d]; ring

theorem dvg_neg (u : Edge m → ℝ) (x : Vx m) : dvg (fun e => -u e) x = -dvg u x := by
  have : (fun e => -u e) = fun e => (-1) * u e := by funext e; ring
  unfold dvg
  simp only [neg_eq_neg_one_mul (u _), dv_smul]; ring

theorem sum_dvg (u : Edge m → ℝ) : ∑ v, dvg u v = 0 := by
  rw [sum_vx]; unfold dvg
  simp only [sum_add_distrib, sum_dv, sum_const_zero, add_zero]
  rw [sum_congr rfl fun i _ => sum_comm (f := fun j k => dv (fun j => u (ey i j k)) j)]
  simp only [sum_dv, sum_const_zero, add_zero]
  rw [sum_comm, sum_congr rfl fun j _ => sum_comm]
  simp only [sum_dv, sum_const_zero]

theorem curl_dgr (f : Vx m → ℝ) (x : Face m) : curl (fun e => -dgr f e) x = 0 := by
  obtain ⟨a, b, c, d⟩ := fedge_closed x
  rw [curl_eq]; unfold dgr; rw [a, b, c, d]; ring

theorem act_coe (h : Vx m → SU2) (U : Edge m → SU2) (e : Edge m) :
    ((act h U e : SU2) : ℍ[ℝ]) = h (src e) * U e * star (h (tgt e) : ℍ[ℝ]) := by
  unfold act; rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, coe_inv_star]

theorem four_le {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ≤ t * (a + b)) (ht : 0 ≤ t) :
    c ^ 4 ≤ 8 * t ^ 4 * (a ^ 4 + b ^ 4) := by
  have a1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h5 : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) a1 2
      _ ≤ _ := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc c ^ 4 ≤ (t * (a + b)) ^ 4 := pow_le_pow_left₀ hc h 4
    _ = t ^ 4 * (a + b) ^ 4 := by ring
    _ ≤ t ^ 4 * (8 * (a ^ 4 + b ^ 4)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- **One Newton step.** -/
theorem newton : ∃ K : ℝ, 1 ≤ K ∧ ∀ (m : ℕ), 1 ≤ m → ∀ U : Edge m → SU2, (∀ e, 0 ≤ (U e : ℍ[ℝ]).re) →
    K * (m * EH (wq U)) ≤ 1 → ∃ h : Vx m → SU2, (∀ e, 0 ≤ ((act h U e : SU2) : ℍ[ℝ]).re) ∧
      Dv (wq (act h U)) ≤ K * (m * EH (wq U)) * Dv (wq U) ∧ N4 (wq (act h U)) ≤ K * m * EH (wq U) ^ 2 := by
  obtain ⟨K0, K0p, P⟩ := poisson
  refine ⟨36000 * (4 * K0 + 3 * 9 ^ 5) + 2048 * 9 ^ 5 * 2 + 512 * K0 + 9 ^ 3 * 256, by nlinarith, fun m hm U hU hK => ?_⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = 36000 * (4 * K0 + 3 * 9 ^ 5) + 2048 * 9 ^ 5 * 2 + 512 * K0 + 9 ^ 3 * 256 := ⟨_, rfl⟩
  rw [← hKd] at hK ⊢
  have k1 : 36000 * (4 * K0 + 3 * 9 ^ 5) ≤ K := by rw [hKd]; nlinarith
  have k2 : 2048 * 9 ^ 5 * 2 ≤ K := by rw [hKd]; nlinarith
  have k3 : 512 * K0 ≤ K := by rw [hKd]; nlinarith
  have k4 : 9 ^ 3 * 256 ≤ K := by rw [hKd]; nlinarith
  clear hKd
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨w, hw⟩ : ∃ w, w = wq U := ⟨_, rfl⟩
  have wr : ∀ e, (w e).re = 0 := fun e => by rw [hw]; exact wq_re U e
  rw [← hw] at hK ⊢
  obtain ⟨E, hE⟩ : ∃ E, E = EH w := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Dv w := ⟨_, rfl⟩
  have E0 : 0 ≤ E := hE ▸ EH_nonneg w
  have D0 : 0 ≤ D := hD ▸ Dv_nonneg w
  have DE : D ≤ E := by rw [hD, hE, EH_eq]; linarith [Cl_nonneg w]
  have mE : 0 ≤ m * E := by positivity
  have n4w := N4_le hm w wr
  have wsm : ∀ e, ‖w e‖ ≤ 1 / 16 := fun e => by
    have s := sup_le hm w wr e
    rw [← hE] at s hK
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    have : E ≤ m * E := by nlinarith
    have := mul_le_mul_of_nonneg_right k4 mE
    linarith
  rw [← hE] at hK n4w ⊢
  rw [← hD]
  rcases D0.eq_or_lt with z | Dp
  · refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    all_goals have a1 : act (fun _ => 1) U = U := by funext e; simp [act]
    all_goals rw [a1]
    · exact hU
    · rw [← hw, ← hD, ← z]; simp
    · rw [← hw]; exact n4w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (sq_nonneg _))
  have Ep : 0 < E := Dp.trans_le DE
  choose f hf1 hf2 using fun c => P m (dvg (cw c w)) (sum_dvg _)
  obtain ⟨φ, hφ⟩ : ∃ φ : Vx m → ℍ[ℝ], φ = fun v => ⟨0, f 0 v, f 1 v, f 2 v⟩ := ⟨_, rfl⟩
  have φr : ∀ v, (φ v).re = 0 := fun v => by rw [hφ]
  have φc : ∀ c v, co c (φ v) = f c v := fun c v => by rw [hφ]; fin_cases c <;> rfl
  obtain ⟨F, hF⟩ : ∃ F, F = √(2 * K0 * m * D) := ⟨_, rfl⟩
  have F0 : 0 ≤ F := hF ▸ Real.sqrt_nonneg _
  have F2 : F ^ 2 = 2 * K0 * m * D := by rw [hF]; exact Real.sq_sqrt (by positivity)
  have φF : ∀ v, ‖φ v‖ ≤ F := fun v => by
    refine abs_le_of_sq_le_sq' ?_ F0 |>.2
    rw [← sum_co (φr v), F2, hD, Dv, mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [φc]
    refine (hf2 c v).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    nlinarith
  have FS : F ≤ 1 / 16 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [F2]
    have := mul_le_mul_of_nonneg_right k3 mE
    have : K0 * (m * D) ≤ K0 * (m * E) := by gcongr
    nlinarith
  have dc : ∀ c e, cw c (dF φ) e = -dgr (f c) e := fun c e => by
    unfold cw dF dgr; rw [co_sub, φc, φc]; ring
  have dr : ∀ e, (dF φ e).re = 0 := fun e => by unfold dF; simp [φr]
  have Ed : EH (dF φ) = D := by
    have : ∀ c, cw c (dF φ) = fun e => -dgr (f c) e := fun c => funext (dc c)
    rw [EH_eq, Cl, Dv]
    simp only [this, curl_dgr, dvg_neg, hf1]
    rw [hD, Dv]; simp
  have n4d := N4_le hm _ dr
  rw [Ed] at n4d
  have hmem : ∀ v, qs (φ v) ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := fun v =>
    mem_sphere_zero_iff_norm.2 (norm_qs (φr v) ((φF v).trans (by linarith)))
  obtain ⟨h, hh⟩ : ∃ h : Vx m → SU2, h = fun v => ⟨qs (φ v), hmem v⟩ := ⟨_, rfl⟩
  have hc : ∀ v, (h v : ℍ[ℝ]) = qs (φ v) := fun v => by rw [hh]
  have qU : ∀ e, qs (w e) = U e := fun e => by rw [hw]; exact qs_of_unit (unit_norm _) (hU e)
  have ac : ∀ e, ((act h U e : SU2) : ℍ[ℝ]) = qs (φ (src e)) * qs (w e) * star (qs (φ (tgt e))) := fun e => by
    rw [act_coe, hc, hc, qU]
  have w' : ∀ e, wq (act h U) e = w e + dF φ e + JF φ w e := fun e => by
    unfold JF Jq dF wq; rw [ac]; abel
  refine ⟨h, fun e => ?_, ?_, ?_⟩
  · have b1 := (qs_one ((φF (src e)).trans (by linarith))).trans (mul_le_mul_of_nonneg_left (φF (src e)) two_pos.le)
    have b2 := (qs_one ((φF (tgt e)).trans (by linarith))).trans (mul_le_mul_of_nonneg_left (φF (tgt e)) two_pos.le)
    have b3 := qs_one ((wsm e).trans (by norm_num))
    have n1 : ‖qs (φ (src e))‖ = 1 := norm_qs (φr _) ((φF _).trans (by linarith))
    have n2 : ‖qs (w e)‖ = 1 := norm_qs (wr _) ((wsm _).trans (by norm_num))
    have e1 : qs (φ (src e)) * qs (w e) * star (qs (φ (tgt e))) - 1
        = qs (φ (src e)) * qs (w e) * star (qs (φ (tgt e)) - 1) + qs (φ (src e)) * (qs (w e) - 1) + (qs (φ (src e)) - 1) := by
      rw [star_sub, star_one]; noncomm_ring
    have b : ‖((act h U e : SU2) : ℍ[ℝ]) - 1‖ ≤ 1 := by
      rw [ac, e1]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_star, n1, n2]
      have := wsm e; linarith
    have r := (abs_le.1 ((re_le_norm _).trans b)).1
    simp at r; linarith
  · have e1 : Dv (wq (act h U)) = Dv (JF φ w) := by
      unfold Dv
      refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => ?_
      have : cw c (wq (act h U)) = fun e => (cw c w e + -dgr (f c) e) + cw c (JF φ w) e := by
        funext e; rw [← dc]; unfold cw; rw [w', co_add, co_add]
      rw [this, dvg_add, dvg_add, dvg_neg, hf1]; ring
    have a := Dv_JF (s := E / D) (FS.trans (by norm_num)) (by positivity) φ w φF φr (fun e => (wsm e).trans (by norm_num)) wr
    rw [e1]
    refine a.trans ?_
    rw [Ed, ← hE, F2, inv_div]
    have t1 : E / D * N4 (dF φ) ≤ 9 ^ 5 * (m * E * D) := by
      calc _ ≤ E / D * (9 ^ 5 * m * D ^ 2) := mul_le_mul_of_nonneg_left n4d (by positivity)
        _ = _ := by field_simp
    have t2 : D / E * (N4 w + N4 (dF φ)) ≤ 2 * 9 ^ 5 * (m * E * D) := by
      have q : m * D ^ 2 ≤ m * E ^ 2 := by gcongr
      calc _ ≤ D / E * (2 * 9 ^ 5 * m * E ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by field_simp
    have t3 : 2 * K0 * m * D * (E + D) ≤ 4 * K0 * (m * E * D) := by
      calc _ ≤ 2 * K0 * m * D * (E + E) := by gcongr
        _ = _ := by ring
    calc _ ≤ 36000 * (4 * K0 * (m * E * D) + 9 ^ 5 * (m * E * D) + 2 * 9 ^ 5 * (m * E * D)) := by gcongr
      _ = 36000 * (4 * K0 + 3 * 9 ^ 5) * (m * E * D) := by ring
      _ ≤ K * (m * E * D) := mul_le_mul_of_nonneg_right k1 (by positivity)
      _ = _ := by ring
  · have pt : ∀ e, ‖wq (act h U) e‖ ^ 4 ≤ 8 * 4 ^ 4 * (‖w e‖ ^ 4 + ‖dF φ e‖ ^ 4) := fun e => by
      refine four_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_ (by norm_num)
      have j := Jq_le (FS.trans (by norm_num)) (φF (src e)) (φF (tgt e)) ((wsm e).trans (by norm_num)) (φr _) (φr _) (wr e)
      change ‖JF φ w e‖ ≤ 36 * F * (‖w e‖ + ‖dF φ e‖) at j
      rw [w']
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) j).trans ?_)
      have := mul_le_mul_of_nonneg_right FS (add_nonneg (norm_nonneg (w e)) (norm_nonneg (dF φ e)))
      nlinarith [norm_nonneg (w e), norm_nonneg (dF φ e)]
    have : N4 (wq (act h U)) ≤ 8 * 4 ^ 4 * (N4 w + N4 (dF φ)) := by
      unfold N4; rw [← sum_add_distrib, mul_sum]; exact sum_le_sum fun e _ => pt e
    have q : m * D ^ 2 ≤ m * E ^ 2 := by gcongr
    calc _ ≤ _ := this
      _ ≤ 2048 * 9 ^ 5 * 2 * (m * E ^ 2) := by linarith
      _ ≤ K * (m * E ^ 2) := mul_le_mul_of_nonneg_right k2 (by positivity)
      _ = _ := by ring

/-! ### Curl of the field against the action -/

theorem sumE_inj {A : Type*} [Fintype A] (g : A → Edge m) (hg : Function.Injective g) {G : Edge m → ℝ}
    (hG : ∀ e, 0 ≤ G e) : ∑ a, G (g a) ≤ ∑ e, G e := by
  classical
  rw [← sum_image (s := univ) (g := g) (f := G) fun a _ b _ h => hg h]
  exact sum_le_univ_sum_of_nonneg hG

theorem sum_slot {G : Edge m → ℝ} (hG : ∀ e, 0 ≤ G e) (i : Fin 4) : ∑ f, G (fedge f i) ≤ 3 * ∑ e, G e := by
  rw [sum_face]
  have a := sumE_inj (fun p => fedge (m := m) (Sum.inl p) i) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; fin_cases i <;> simpa [fedge] using h) hG
  have b := sumE_inj (fun p => fedge (m := m) (Sum.inr (Sum.inl p)) i) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; fin_cases i <;> simpa [fedge] using h) hG
  have c := sumE_inj (fun p => fedge (m := m) (Sum.inr (Sum.inr p)) i) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; fin_cases i <;> simpa [fedge] using h) hG
  linarith

/-- Wilson action of the box. -/
noncomputable def Sw (U : Edge m → SU2) : ℝ := ∑ f, vS (face U f)

theorem curl_word {x0 x1 x2 x3 : ℍ[ℝ]} (h0 : ‖x0‖ = 1) (h1 : ‖x1‖ = 1) (h2 : ‖x2‖ = 1) :
    ‖x0 * x1 * star x2 * star x3 - 1 - ((x0 - 1) + (x1 - 1) + star (x2 - 1) + star (x3 - 1))‖
      ≤ 3 / 2 * (‖x0 - 1‖ ^ 2 + ‖x1 - 1‖ ^ 2 + ‖x2 - 1‖ ^ 2 + ‖x3 - 1‖ ^ 2) := by
  have e : x0 * x1 * star x2 * star x3 - 1 - ((x0 - 1) + (x1 - 1) + star (x2 - 1) + star (x3 - 1))
      = (x0 - 1) * (x1 - 1) + (x0 * (x1 - 1) + (x0 - 1)) * star (x2 - 1)
        + (x0 * x1 * star (x2 - 1) + x0 * (x1 - 1) + (x0 - 1)) * star (x3 - 1) := by
    simp only [star_sub, star_one]; noncomm_ring
  have n1 : ‖x0 * (x1 - 1) + (x0 - 1)‖ ≤ ‖x1 - 1‖ + ‖x0 - 1‖ :=
    (norm_add_le _ _).trans (by rw [norm_mul, h0, one_mul])
  have n2 : ‖x0 * x1 * star (x2 - 1) + x0 * (x1 - 1) + (x0 - 1)‖ ≤ ‖x2 - 1‖ + ‖x1 - 1‖ + ‖x0 - 1‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, norm_mul, norm_star, h0, h1, one_mul, one_mul, one_mul])) le_rfl)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
  have m1 := mul_le_mul_of_nonneg_right n1 (norm_nonneg (x2 - 1))
  have m2 := mul_le_mul_of_nonneg_right n2 (norm_nonneg (x3 - 1))
  nlinarith [sq_nonneg (‖x0 - 1‖ - ‖x1 - 1‖), sq_nonneg (‖x0 - 1‖ - ‖x2 - 1‖), sq_nonneg (‖x0 - 1‖ - ‖x3 - 1‖),
    sq_nonneg (‖x1 - 1‖ - ‖x2 - 1‖), sq_nonneg (‖x1 - 1‖ - ‖x3 - 1‖), sq_nonneg (‖x2 - 1‖ - ‖x3 - 1‖)]

theorem im_star (a : ℍ[ℝ]) : (star a).im = -a.im := by ext <;> simp

/-- **The curl of the field against the action**, for links with nonnegative real part. -/
theorem curl_post (U : Edge m → SU2) (hU : ∀ e, 0 ≤ (U e : ℍ[ℝ]).re) :
    Cl (wq U) ≤ 4 * Sw U + 864 * N4 (wq U) := by
  have pt : ∀ f, ∑ c, curl (cw c (wq U)) f ^ 2 ≤ 4 * vS (face U f)
      + 72 * (‖wq U (fedge f 0)‖ ^ 4 + ‖wq U (fedge f 1)‖ ^ 4 + ‖wq U (fedge f 2)‖ ^ 4 + ‖wq U (fedge f 3)‖ ^ 4) := fun f => by
    obtain ⟨P, hP⟩ : ∃ P : ℍ[ℝ], P = (face U f : ℍ[ℝ]) := ⟨_, rfl⟩
    have hP' : P = U (fedge f 0) * U (fedge f 1) * star (U (fedge f 2) : ℍ[ℝ]) * star (U (fedge f 3) : ℍ[ℝ]) := by
      rw [hP, face]; simp only [Metric.unitSphere.coe_mul, coe_inv_star]
    have cwd := curl_word (x3 := U (fedge f 3)) (unit_norm (U (fedge f 0))) (unit_norm (U (fedge f 1))) (unit_norm (U (fedge f 2)))
    rw [← hP'] at cwd
    obtain ⟨R, hR⟩ : ∃ R : ℍ[ℝ], R = P - 1 - ((U (fedge f 0) - 1) + (U (fedge f 1) - 1) + star ((U (fedge f 2) : ℍ[ℝ]) - 1)
        + star ((U (fedge f 3) : ℍ[ℝ]) - 1)) := ⟨_, rfl⟩
    rw [← hR] at cwd
    have o : (1 : ℍ[ℝ]).im = 0 := by ext <;> simp
    have lin : wq U (fedge f 0) + wq U (fedge f 1) - wq U (fedge f 2) - wq U (fedge f 3) = (P - 1).im - R.im := by
      rw [hR]; unfold wq
      simp only [im_sub', im_add', im_star, o]; abel
    have s1 : ∑ c, curl (cw c (wq U)) f ^ 2 = ‖(P - 1).im - R.im‖ ^ 2 := by
      rw [← lin, ← sum_co (by simp [wq_re])]
      refine sum_congr rfl fun c _ => ?_
      rw [curl_eq, co_sub, co_sub, co_add]; rfl
    have s2 : ‖(P - 1).im - R.im‖ ≤ ‖P - 1‖ + ‖R‖ := (norm_sub_le _ _).trans (add_le_add (im_norm_le _) (im_norm_le _))
    have s3 : ‖P - 1‖ ^ 2 = 2 * vS (face U f) := by rw [hP]; exact dist_one _
    have b : ∀ e, ‖(U e : ℍ[ℝ]) - 1‖ ^ 2 ≤ 2 * ‖wq U e‖ ^ 2 := fun e => dist_one_le (hU e)
    have s4 : ‖R‖ ≤ 3 * (‖wq U (fedge f 0)‖ ^ 2 + ‖wq U (fedge f 1)‖ ^ 2 + ‖wq U (fedge f 2)‖ ^ 2 + ‖wq U (fedge f 3)‖ ^ 2) := by
      linarith [b (fedge f 0), b (fedge f 1), b (fedge f 2), b (fedge f 3)]
    have s5 := pow_le_pow_left₀ (norm_nonneg _) s4 2
    have s6 : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have s7 := s6 (‖wq U (fedge f 0)‖ ^ 2) (‖wq U (fedge f 1)‖ ^ 2) (‖wq U (fedge f 2)‖ ^ 2) (‖wq U (fedge f 3)‖ ^ 2)
    rw [s1]
    calc _ ≤ (‖P - 1‖ + ‖R‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) s2 2
      _ ≤ 2 * ‖P - 1‖ ^ 2 + 2 * ‖R‖ ^ 2 := by nlinarith [sq_nonneg (‖P - 1‖ - ‖R‖)]
      _ ≤ _ := by rw [s3]; nlinarith
  have G0 : ∀ e, 0 ≤ ‖wq U e‖ ^ 4 := fun e => by positivity
  unfold Cl
  rw [sum_comm]
  refine (sum_le_sum fun f _ => pt f).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have a0 := sum_slot G0 0; have a1 := sum_slot G0 1; have a2 := sum_slot G0 2; have a3 := sum_slot G0 3
  unfold Sw N4; linarith

end P4
