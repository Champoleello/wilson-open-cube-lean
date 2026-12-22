import P4Uniform.Bridge

/-!
# The strip lemma on `SU(2)`, and small action implies the cutoff

Distances are measured by the bi-invariant chordal norm `‖U - 1‖`, with `‖U - 1‖² = 2 v(U)`.
-/

open Finset Quaternion Metric

namespace P4

variable {m : ℕ}

theorem norm_sq_comp (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem dist_one (U : SU2) : ‖(U : ℍ[ℝ]) - 1‖ ^ 2 = 2 * vS U := by
  have h := norm_sq_comp (U : ℍ[ℝ])
  rw [norm_eq_of_mem_sphere] at h
  rw [norm_sq_comp, vS]
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  linarith

theorem vS_nonneg (U : SU2) : 0 ≤ vS U := by
  have := dist_one U
  nlinarith [sq_nonneg ‖(U : ℍ[ℝ]) - 1‖]

theorem dist_two (A B : SU2) : ‖(A : ℍ[ℝ]) - B‖ ^ 2 = 2 * vS (A * B⁻¹) := by
  rw [← dist_one]
  have h : (A : ℍ[ℝ]) - B = (((A * B⁻¹ : SU2) : ℍ[ℝ]) - 1) * B := by
    rw [sub_mul, one_mul, ← Metric.unitSphere.coe_mul, inv_mul_cancel_right]
  rw [h, norm_mul, norm_eq_of_mem_sphere, mul_one]

/-- Telescoping along a line, with values in the quaternions. -/
theorem teleH (a : Fin (m + 1) → ℍ[ℝ]) (k : Fin (m + 1)) :
    ‖a k - a 0‖ ^ 2 ≤ m * ∑ i : Fin m, ‖a i.succ - a i.castSucc‖ ^ 2 := by
  simp only [norm_sq_comp, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, sum_add_distrib, mul_add]
  exact add_le_add (add_le_add (add_le_add (tele (fun i => (a i).re) k) (tele (fun i => (a i).imI) k))
    (tele (fun i => (a i).imJ) k)) (tele (fun i => (a i).imK) k)

/-- **Strip lemma on the group**, maximum bound. -/
theorem strip_group {U : Edge m → SU2} (h0 : ∀ e, IsTree e → U e = 1) (e : Edge m) :
    ‖(U e : ℍ[ℝ]) - 1‖ ^ 2 ≤ 4 * m * ∑ f, vS (face U f) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have n1 : 0 ≤ ∑ p, vS (face U (Sum.inl p)) := sum_nonneg fun _ _ => vS_nonneg _
  have n2 : 0 ≤ ∑ p, vS (face U (Sum.inr (Sum.inl p))) := sum_nonneg fun _ _ => vS_nonneg _
  have n3 : 0 ≤ ∑ p, vS (face U (Sum.inr (Sum.inr p))) := sum_nonneg fun _ _ => vS_nonneg _
  have c1 : ((1 : SU2) : ℍ[ℝ]) = 1 := Metric.unitSphere.coe_one
  have ex1 : ∀ i j k, U (ex i j k) = 1 := fun i j k => h0 _ trivial
  have ey1 : ∀ j k, U (ey 0 j k) = 1 := fun j k => h0 _ rfl
  have ez1 : ∀ k, U (ez 0 0 k) = 1 := fun k => h0 _ ⟨rfl, rfl⟩
  have hy : ∀ i j k, ‖(U (ey i j k) : ℍ[ℝ]) - 1‖ ^ 2
      ≤ 2 * (m * ∑ p, vS (face U (Sum.inl p))) := by
    intro i j k
    have h := teleH (fun i => (U (ey i j k) : ℍ[ℝ])) i
    simp only [ey1, c1, dist_two, ← mul_sum] at h
    have h2 := sum_fst_le (G := fun p => vS (face U (Sum.inl p))) (fun _ => vS_nonneg _) j k
    have e2 : ∀ i' : Fin m, vS (face U (Sum.inl (i', j, k)))
        = vS (U (ey i'.succ j k) * (U (ey i'.castSucc j k))⁻¹) := by
      intro i'; simp [face, fedge, ex1]
    simp only [e2] at h2
    have := mul_le_mul_of_nonneg_left h2 hm
    linarith
  have hz0 : ∀ j k, ‖(U (ez 0 j k) : ℍ[ℝ]) - 1‖ ^ 2
      ≤ 2 * (m * ∑ p, vS (face U (Sum.inr (Sum.inr p)))) := by
    intro j k
    have h := teleH (fun j => (U (ez 0 j k) : ℍ[ℝ])) j
    simp only [ez1, c1, dist_two, ← mul_sum] at h
    have h2 := sum_snd_le (G := fun p => vS (face U (Sum.inr (Sum.inr p)))) (fun _ => vS_nonneg _) 0 k
    have e2 : ∀ i' : Fin m, vS (face U (Sum.inr (Sum.inr (0, i', k))))
        = vS (U (ez 0 i'.succ k) * (U (ez 0 i'.castSucc k))⁻¹) := by
      intro i'; simp [face, fedge, ey1]
    simp only [e2] at h2
    have := mul_le_mul_of_nonneg_left h2 hm
    linarith
  have hz : ∀ i j k, ‖(U (ez i j k) : ℍ[ℝ]) - U (ez 0 j k)‖ ^ 2
      ≤ 2 * (m * ∑ p, vS (face U (Sum.inr (Sum.inl p)))) := by
    intro i j k
    have h := teleH (fun i => (U (ez i j k) : ℍ[ℝ])) i
    simp only [dist_two, ← mul_sum] at h
    rw [dist_two]
    have h2 := sum_fst_le (G := fun p => vS (face U (Sum.inr (Sum.inl p)))) (fun _ => vS_nonneg _) j k
    have e2 : ∀ i' : Fin m, vS (face U (Sum.inr (Sum.inl (i', j, k))))
        = vS (U (ez i'.succ j k) * (U (ez i'.castSucc j k))⁻¹) := by
      intro i'; simp [face, fedge, ex1]
    simp only [e2] at h2
    have := mul_le_mul_of_nonneg_left h2 hm
    linarith
  rw [sum_face]
  have p1 := mul_nonneg hm n1
  have p2 := mul_nonneg hm n2
  have p3 := mul_nonneg hm n3
  rcases e with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩
  · rw [ex1, c1, sub_self, norm_zero]; nlinarith
  · have := hy i j k; nlinarith
  · have a := hz i j k
    have b := hz0 j k
    have t := norm_add_le ((U (ez i j k) : ℍ[ℝ]) - U (ez 0 j k)) ((U (ez 0 j k) : ℍ[ℝ]) - 1)
    rw [sub_add_sub_cancel] at t
    have t2 : ‖(U (ez i j k) : ℍ[ℝ]) - 1‖ ^ 2
        ≤ 2 * ‖(U (ez i j k) : ℍ[ℝ]) - U (ez 0 j k)‖ ^ 2 + 2 * ‖(U (ez 0 j k) : ℍ[ℝ]) - 1‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) t 2
      nlinarith [sq_nonneg (‖(U (ez i j k) : ℍ[ℝ]) - U (ez 0 j k)‖ - ‖(U (ez 0 j k) : ℍ[ℝ]) - 1‖)]
    nlinarith

/-- Root paths on the group. -/
theorem tree_group {h : Vx m → SU2} (h0 : h 0 = 1) {W : Edge m → SU2}
    (hW : ∀ e, IsTree e → W e = h (src e) * (h (tgt e))⁻¹) (v : Vx m) :
    ‖(h v : ℍ[ℝ]) - 1‖ ^ 2 ≤ 6 * m * ∑ e, vS (W e) := by
  have key : ∀ (c : ℍ[ℝ] → ℝ), c 0 = 0 → (∀ a b, c (a - b) = c a - c b) →
      c ((h v : ℍ[ℝ]) - 1) ^ 2 ≤ 3 * m * ∑ e : Edge m,
        (if IsTree e then c ((h (src e) : ℍ[ℝ]) - h (tgt e)) else 0) ^ 2 := by
    intro c c0 cs
    refine tree_bound (t := fun v => c ((h v : ℍ[ℝ]) - 1)) ?_ ?_ v
    · rw [h0, Metric.unitSphere.coe_one, sub_self, c0]
    · intro e he; rw [if_pos he, cs, cs, cs]; ring
  have k1 := key (fun q => q.re) (by simp) (by simp)
  have k2 := key (fun q => q.imI) (by simp) (by simp)
  have k3 := key (fun q => q.imJ) (by simp) (by simp)
  have k4 := key (fun q => q.imK) (by simp) (by simp)
  rw [norm_sq_comp]
  refine (add_le_add (add_le_add (add_le_add k1 k2) k3) k4).trans ?_
  rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    show (6 : ℝ) * m * ∑ e, vS (W e) = 3 * m * ∑ e, 2 * vS (W e) by rw [← mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (by positivity)
  by_cases he : IsTree e
  · simp only [if_pos he]
    rw [← norm_sq_comp, dist_two, hW e he]
  · simp only [if_neg he]
    have := vS_nonneg (W e)
    norm_num; exact this

/-- Principal logarithms are controlled by the chordal distance. -/
theorem log_le {x : Fin 3 → ℝ} (hx : nrm x < Real.pi) : nrm x ^ 2 ≤ 4 * ‖qexp x - 1‖ ^ 2 := by
  have h := dist_one (Exp x)
  change ‖qexp x - 1‖ ^ 2 = 2 * (1 - Real.cos (nrm x)) at h
  have h0 := nrm_nonneg x
  have h1 := Real.cos_le_one_sub_mul_cos_sq (x := nrm x) (by rw [abs_of_nonneg h0]; exact hx.le)
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have h2 : 1 / 8 * nrm x ^ 2 ≤ 2 / Real.pi ^ 2 * nrm x ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [h]; linarith

/-! ### The action pieces -/

/-- Temporal and spatial parts of `β S`. -/
noncomputable def aT (g : ℝ) (p : Om m) : ℝ := (∑ e : Edge m, vw fun i c => g * wd p (Sum.inl e) i c) / g ^ 2
noncomputable def aS (g : ℝ) (p : Om m) : ℝ :=
  (∑ f : Face m, vw fun i c => g * wd p (Sum.inr (Sum.inl f)) i c) / g ^ 2
noncomputable def aS' (g : ℝ) (p : Om m) : ℝ :=
  (∑ f : Face m, vw fun i c => g * wd p (Sum.inr (Sum.inr f)) i c) / g ^ 2

theorem action_split (g : ℝ) (p : Om m) : action g p = aT g p + aS g p / 2 + aS' g p / 2 := by
  unfold action aT aS aS'; ring

theorem abs_trip_nrm (X A B : Fin 3 → ℝ) : |trip X A B| ≤ nrm X * nrm A * nrm B := by
  refine abs_le_of_sq_le_sq ?_ (by have := nrm_nonneg X; have := nrm_nonneg A; have := nrm_nonneg B; positivity)
  rw [mul_pow, mul_pow, nrm_sq, nrm_sq, nrm_sq, trip]
  obtain ⟨c0, h0⟩ : ∃ c, c = A 1 * B 2 - A 2 * B 1 := ⟨_, rfl⟩
  obtain ⟨c1, h1⟩ : ∃ c, c = A 2 * B 0 - A 0 * B 2 := ⟨_, rfl⟩
  obtain ⟨c2, h2⟩ : ∃ c, c = A 0 * B 1 - A 1 * B 0 := ⟨_, rfl⟩
  have k1 : (X 0 * c0 + X 1 * c1 + X 2 * c2) ^ 2
      ≤ (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := by
    nlinarith [sq_nonneg (X 0 * c1 - X 1 * c0), sq_nonneg (X 0 * c2 - X 2 * c0),
      sq_nonneg (X 1 * c2 - X 2 * c1)]
  have k2 : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 ≤ (A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2) * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) := by
    rw [h0, h1, h2]; nlinarith [sq_nonneg (A 0 * B 0 + A 1 * B 1 + A 2 * B 2)]
  rw [← h0, ← h1, ← h2, mul_assoc]
  exact k1.trans (mul_le_mul_of_nonneg_left k2 (by positivity))

/-- The squared sum of a word is controlled by its Wilson weight. -/
theorem word_sq {A : Fin 4 → Fin 3 → ℝ} {g N : ℝ} (hg : 0 < g) (hN : ∀ i, nrm (A i) ^ 2 ≤ N)
    (hgN : g ^ 2 * N ≤ 1) :
    ∑ c, (∑ i, A i c) ^ 2 ≤ 4 * (vw (fun i c => g * A i c) / g ^ 2) + 19344 * (g ^ 2 * N ^ 2) := by
  have hN0 : 0 ≤ N := (sq_nonneg _).trans (hN 0)
  have hA : ∀ i, g * nrm (A i) ≤ 1 := by
    intro i
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, one_pow]
    exact (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans hgN
  have h := (abs_le.1 (word_estimate A hg hA)).1
  obtain ⟨X, hX⟩ : ∃ X : Fin 3 → ℝ, X = fun c => ∑ k, A k c := ⟨_, rfl⟩
  have hXs : ∑ c, (∑ i, A i c) ^ 2 = nrm X ^ 2 := by rw [nrm_sq, Fin.sum_univ_three, hX]
  have h4 : ∑ i, ∑ c, A i c ^ 4 ≤ 4 * N ^ 2 := by
    calc _ ≤ ∑ _i : Fin 4, N ^ 2 := sum_le_sum fun i _ => by
          have h1 := pow_le_pow_left₀ (sq_nonneg _) (hN i) 2
          rw [nrm_sq] at h1
          rw [Fin.sum_univ_three]
          nlinarith [mul_nonneg (sq_nonneg (A i 0)) (sq_nonneg (A i 1)),
            mul_nonneg (sq_nonneg (A i 0)) (sq_nonneg (A i 2)), mul_nonneg (sq_nonneg (A i 1)) (sq_nonneg (A i 2))]
      _ = _ := by simp
  have hpair : ∀ i j, nrm (A i) * nrm (A j) ≤ N := fun i j => by
    nlinarith [hN i, hN j, sq_nonneg (nrm (A i) - nrm (A j))]
  have hXY : |XY A| ≤ 6 * (nrm X * N) := by
    have t : ∀ i j, |trip X (A i) (A j)| ≤ nrm X * N := fun i j =>
      (abs_trip_nrm _ _ _).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpair i j) (nrm_nonneg _))
    have e : XY A = trip X (A 0) (A 1) + trip X (A 0) (A 2) + trip X (A 0) (A 3) + trip X (A 1) (A 2)
        + trip X (A 1) (A 3) + trip X (A 2) (A 3) := by
      rw [hX]; simp [XY, Fin.sum_univ_four]; ring
    rw [e]
    have a1 := abs_le.1 (t 0 1); have a2 := abs_le.1 (t 0 2); have a3 := abs_le.1 (t 0 3)
    have a4 := abs_le.1 (t 1 2); have a5 := abs_le.1 (t 1 3); have a6 := abs_le.1 (t 2 3)
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
  have h5 := mul_le_mul_of_nonneg_left (abs_le.1 hXY).1 hg.le
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1200 * g ^ 2)
  rw [hXs] at h ⊢
  nlinarith [sq_nonneg (nrm X / 2 - 6 * (g * N))]

theorem sum_word_sq {α : Type} [Fintype α] (w : α → Word m) (p : Om m) {g N M n S : ℝ} (hg : 0 < g)
    (hN : ∀ a i, nrm (wd p (w a) i) ^ 2 ≤ N) (hgN : g ^ 2 * N ≤ 1)
    (hn : ∑ a, ∑ c, (∑ i, wd p (w a) i c) ^ 2 = n) (hc : (Fintype.card α : ℝ) ≤ M)
    (hS : (∑ a, vw fun i c => g * wd p (w a) i c) / g ^ 2 ≤ S) :
    n ≤ 4 * S + 19344 * (g ^ 2 * N ^ 2) * M := by
  rw [← hn]
  calc _ ≤ ∑ a, (4 * (vw (fun i c => g * wd p (w a) i c) / g ^ 2) + 19344 * (g ^ 2 * N ^ 2)) :=
        sum_le_sum fun a _ => word_sq hg (hN a) hgN
    _ = 4 * ((∑ a, vw fun i c => g * wd p (w a) i c) / g ^ 2)
        + 19344 * (g ^ 2 * N ^ 2) * Fintype.card α := by
        rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
/-- **Small action implies the cutoff.** In the principal chart, if the temporal and the two spatial
parts of `β S` are at most `κ V`, the point lies in the cutoff set with `K² = H² = 4κ + 1`. -/
theorem Dcut_of_action {κ g : ℝ} (hκ : 0 ≤ κ) (hg : 0 < g) (hm1 : 1 ≤ m)
    (hm : 200000 * (κ + 1) ≤ m) (hgm : g * (m : ℝ) ^ 5 ≤ 1) {p : Om m} (hp : p ∈ chart m g)
    (h1 : aS g p ≤ κ * (m + 1) ^ 3) (h2 : aS' g p ≤ κ * (m + 1) ^ 3) (h3 : aT g p ≤ κ * (m + 1) ^ 3) :
    p ∈ Dcut m (√(4 * κ + 1)) (√(4 * κ + 1)) := by
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have hg2 : 0 < g ^ 2 := by positivity
  have hV : ((m : ℝ) + 1) ^ 3 ≤ 8 * m ^ 3 := by
    calc ((m : ℝ) + 1) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 192 * κ * m ^ 4 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  -- sums of `v` over faces and temporal edges
  have gx : ∀ x : ℝ, g ^ 2 * (x / g ^ 2) = x := fun x => by field_simp
  have f1 : ∑ f, vS (face (ext (EE g p.1)) f) = g ^ 2 * aS g p := by
    simp only [word_face1, aS, gx]
  have f2 : ∑ f, vS (face (ext (EE g p.2.1)) f) = g ^ 2 * aS' g p := by
    simp only [word_face2, aS', gx]
  have f3 : ∑ e, vS (rt (EE g p.2.2) (src e) * ext (EE g p.2.1) e * (rt (EE g p.2.2) (tgt e))⁻¹
      * (ext (EE g p.1) e)⁻¹) = g ^ 2 * aT g p := by
    simp only [word_edge, aT, gx]
  have big : ∀ {s c : ℝ}, 0 ≤ c → c ≤ 6 → s ≤ κ * (m + 1) ^ 3 → 4 * (c * m * (g ^ 2 * s)) ≤ g ^ 2 * N := by
    intro s c hc0 hc hs
    have : s ≤ κ * (8 * m ^ 3) := hs.trans (mul_le_mul_of_nonneg_left hV hκ)
    calc 4 * (c * m * (g ^ 2 * s)) ≤ 4 * (c * m * (g ^ 2 * (κ * (8 * m ^ 3)))) := by gcongr
      _ ≤ 4 * (6 * m * (g ^ 2 * (κ * (8 * m ^ 3)))) := by gcongr
      _ = _ := by rw [hN]; ring
  have unscale : ∀ {a : Fin 3 → ℝ} {s : ℝ}, nrm (g • a) < Real.pi → ‖qexp (g • a) - 1‖ ^ 2 ≤ s →
      4 * s ≤ g ^ 2 * N → nrm a ^ 2 ≤ N := by
    intro a s ha hs h4
    have := (log_le ha).trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans h4)
    rw [nrm_smul' hg, mul_pow] at this
    exact le_of_mul_le_mul_left this hg2
  have tree1 : ∀ (P : Chord m → SU2) (e : Edge m), IsTree e → ext P e = 1 := fun P e he => by simp [ext, he]
  have qz : nrm (fun _ : Fin 3 => (0 : ℝ)) = 0 := by simp [nrm]
  have zb1 : ∀ e : Edge m, nrm (fun c => z1 e c p) ^ 2 ≤ N := by
    intro e
    by_cases he : IsTree e
    · have : (fun c => z1 e c p) = fun _ => 0 := by funext c; exact z1_tree he c p
      rw [this, qz]; simpa using hN0
    · have hs := strip_group (tree1 (EE g p.1)) e
      rw [f1, coe_ext1] at hs
      refine unscale ?_ hs (big (by norm_num) (by norm_num) h1)
      have := hp.1 ⟨e, he⟩
      have e2 : (fun c => z1 e c p) = zv p ⟨e, he⟩ := by funext c; exact z1_chord ⟨e, he⟩ c p
      rw [e2]; exact this
  have zb2 : ∀ e : Edge m, nrm (fun c => z2 e c p) ^ 2 ≤ N := by
    intro e
    by_cases he : IsTree e
    · have : (fun c => z2 e c p) = fun _ => 0 := by funext c; exact z2_tree he c p
      rw [this, qz]; simpa using hN0
    · have hs := strip_group (tree1 (EE g p.2.1)) e
      rw [f2, coe_ext2] at hs
      refine unscale ?_ hs (big (by norm_num) (by norm_num) h2)
      have := hp.2.1 ⟨e, he⟩
      have e2 : (fun c => z2 e c p) = zv' p ⟨e, he⟩ := by funext c; exact z2_chord ⟨e, he⟩ c p
      rw [e2]; exact this
  have tb : ∀ v : Vx m, nrm (fun c => tt v c p) ^ 2 ≤ N := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have : (fun c => tt (0 : Vx m) c p) = fun _ => 0 := by funext c; exact tt_root c p
      rw [this, qz]; simpa using hN0
    · have hs := tree_group (h := rt (EE g p.2.2)) (by simp [rt]) (W := fun e =>
        rt (EE g p.2.2) (src e) * ext (EE g p.2.1) e * (rt (EE g p.2.2) (tgt e))⁻¹ * (ext (EE g p.1) e)⁻¹)
        (fun e he => by simp [tree1 _ e he]) v
      rw [f3, coe_rt] at hs
      refine unscale ?_ hs (big (by norm_num) le_rfl h3)
      have := hp.2.2 ⟨v, hv⟩
      have e2 : (fun c => tt v c p) = tv p ⟨v, hv⟩ := by funext c; exact tt_nonroot ⟨v, hv⟩ c p
      rw [e2]; exact this
  have sg : ∀ (i : Fin 4) (a : Fin 3 → ℝ), nrm (fun c => sgn i * a c) ^ 2 = nrm a ^ 2 := by
    intro i a
    have hs : sgn i ^ 2 = 1 := by fin_cases i <;> simp [sgn]
    simp only [nrm_sq, mul_pow, hs, one_mul]
  -- smallness of the corrections
  have hg10 : g ^ 2 * (m : ℝ) ^ 10 ≤ 1 := by
    have := pow_le_pow_left₀ (by positivity) hgm 2
    calc _ = (g * (m : ℝ) ^ 5) ^ 2 := by ring
      _ ≤ _ := by simpa using this
  have hκm : 200000 * κ ≤ m := by linarith
  have hgN : g ^ 2 * N ≤ 1 := by
    refine le_trans ?_ hg10
    rw [hN]
    have : 192 * κ * (m : ℝ) ^ 4 ≤ m ^ 10 := by
      calc 192 * κ * (m : ℝ) ^ 4 ≤ (m : ℝ) * (m : ℝ) ^ 4 := by gcongr; linarith
        _ = (m : ℝ) ^ 5 := by ring
        _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ hm1' (by norm_num)
    gcongr
  have small : 19344 * (g ^ 2 * N ^ 2) * (12 * m ^ 3) ≤ ((m : ℝ) + 1) ^ 3 := by
    have k1 : 19344 * (g ^ 2 * N ^ 2) * (12 * (m : ℝ) ^ 3)
        = 8557166592 * κ ^ 2 * (g ^ 2 * m ^ 10) * m := by rw [hN]; ring
    have k2 : 40000000000 * κ ^ 2 ≤ (m : ℝ) ^ 2 := by
      calc 40000000000 * κ ^ 2 = (200000 * κ) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hκm 2
    rw [k1]
    calc _ ≤ 8557166592 * κ ^ 2 * 1 * m := by gcongr
      _ ≤ m ^ 2 * m := by gcongr; nlinarith [sq_nonneg κ]
      _ = (m : ℝ) ^ 3 := by ring
      _ ≤ _ := by gcongr; linarith
  have hE : (Fintype.card (Edge m) : ℝ) ≤ 12 * m ^ 3 := card_edge hm1
  have hF : (Fintype.card (Face m) : ℝ) ≤ 12 * m ^ 3 :=
    (card_face hm1).trans (by nlinarith [pow_pos hm0 3])
  have r1 := sum_word_sq (fun f : Face m => Sum.inr (Sum.inl f)) p (N := N) (n := nF1 p) hg
    (fun f i => by
      have : wd p (Sum.inr (Sum.inl f)) i = fun c => sgn i * z1 (fedge f i) c p := by
        funext c; simp [wd, word]
      rw [this, sg i fun c => z1 (fedge f i) c p]; exact zb1 _) hgN
    (by simp only [wd, word_sum_F1, nF1, Fintype.sum_prod_type]) hF h1
  have r2 := sum_word_sq (fun f : Face m => Sum.inr (Sum.inr f)) p (N := N) (n := nF2 p) hg
    (fun f i => by
      have : wd p (Sum.inr (Sum.inr f)) i = fun c => sgn i * z2 (fedge f i) c p := by
        funext c; simp [wd, word]
      rw [this, sg i fun c => z2 (fedge f i) c p]; exact zb2 _) hgN
    (by simp only [wd, word_sum_F2, nF2, Fintype.sum_prod_type]) hF h2
  have r3 := sum_word_sq (fun e : Edge m => Sum.inl e) p (N := N) (n := nxi p) hg
    (fun e i => by
      fin_cases i
      · exact tb (src e)
      · exact zb2 e
      · have := tb (tgt e)
        rw [← nrm_neg] at this; exact this
      · have := zb1 e
        rw [← nrm_neg] at this; exact this) hgN
    (by simp only [wd, word_sum_edge, nxi, Fintype.sum_prod_type]) hE h3
  have hs : √(4 * κ + 1) ^ 2 = 4 * κ + 1 := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩ <;> rw [hs] <;> linarith

end P4
