import P4Uniform.EntLimit

/-!
# The entropy inequality with a cutoff set

`F` is any function bounded on a nonempty set `S`; neither has to be measurable.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset Filter Topology

namespace P4
namespace EntData
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : EntData ι κ)

theorem qb_cs (v w : ι → ℝ) : D.qb v w ^ 2 ≤ D.qb v v * D.qb w w := by
  have n := D.qb_nonneg (D.qb w w • v - D.qb v w • w)
  have e : D.qb (D.qb w w • v - D.qb v w • w) (D.qb w w • v - D.qb v w • w)
      = D.qb w w * (D.qb v v * D.qb w w - D.qb v w ^ 2) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (D.qb v w • w)]
    simp only [D.qb_add_left, D.qb_add_right, D.qb_smul_left, D.qb_smul_right, D.qb_comm w v]; ring
  rw [e] at n
  rcases eq_or_ne w 0 with rfl | h
  · have : D.qb v 0 = 0 := by simp [qb]
    rw [this, D.qb_zero]; simp
  · linarith [(mul_nonneg_iff_of_pos_left (D.qb_pos h)).1 n]

/-- Coercivity and boundedness of the quadratic form. -/
theorem coercive [DecidableEq ι] : ∃ K : ℝ, 1 ≤ K ∧ (∀ v, ‖v‖ ^ 2 ≤ K * D.qb v v) ∧ ∀ v w, |D.qb v w| ≤ K * (‖v‖ * ‖w‖) := by
  obtain ⟨K, K0, hK⟩ := D.solve
  choose w hw hw' using fun i : ι => hK (Pi.single i 1)
  have c1 : ∀ i v, v i ^ 2 ≤ D.qb (w i) (w i) * D.qb v v := fun i v => by
    have := D.qb_cs (w i) v
    rw [hw] at this
    simpa [Pi.single_apply] using this
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = ∑ i, D.qb (w i) (w i) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; exact sum_nonneg fun i _ => D.qb_nonneg _
  have b1 : ∀ v, ‖v‖ ^ 2 ≤ C1 * D.qb v v := fun v => by
    have p : 0 ≤ C1 * D.qb v v := mul_nonneg C10 (D.qb_nonneg v)
    have : ‖v‖ ≤ √(C1 * D.qb v v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      refine Real.abs_le_sqrt ((c1 i v).trans (mul_le_mul_of_nonneg_right ?_ (D.qb_nonneg v)))
      rw [hC1]; exact single_le_sum (f := fun i => D.qb (w i) (w i)) (fun i _ => D.qb_nonneg _) (mem_univ i)
    calc _ ≤ √(C1 * D.qb v v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := Real.sq_sqrt p
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = ∑ i, ∑ j, |D.qb (Pi.single i 1) (Pi.single j 1)| := ⟨_, rfl⟩
  have b2 : ∀ v u, |D.qb v u| ≤ C2 * (‖v‖ * ‖u‖) := fun v u => by
    have e : D.qb v u = ∑ i, ∑ j, v i * u j * D.qb (Pi.single i 1) (Pi.single j 1) := by
      have l : ∀ (s : Finset ι) (f : ι → ι → ℝ) z, D.qb (∑ i ∈ s, f i) z = ∑ i ∈ s, D.qb (f i) z := fun s f z => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [qb]
        | insert a s ha ih => rw [sum_insert ha, sum_insert ha, D.qb_add_left, ih]
      have dec : ∀ v : ι → ℝ, v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) := fun v => by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [dec v, l]
      refine sum_congr rfl fun i _ => ?_
      conv_lhs => rw [dec u, D.qb_comm, l]
      refine sum_congr rfl fun j _ => ?_
      rw [D.qb_smul_left, D.qb_smul_right, D.qb_comm]; ring
    rw [e, hC2, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm u j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  refine ⟨C1 + C2 + 1, by linarith, fun v => (b1 v).trans ?_, fun v u => (b2 v u).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (D.qb_nonneg v)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- `sup_{s ∈ S} (F s - Q (s - y) / 2)`. -/
noncomputable def supS (S : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := ⨆ s : S, (F s - D.qb (s - y) (s - y) / 2)

/-- Lipschitz regularization. -/
noncomputable def reg (S : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ) (j : ℝ) (x : ι → ℝ) : ℝ :=
  max (-j) (⨆ s : S, (F s - j * ‖x - s‖))

variable {S : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ} {B : ℝ}

theorem reg_bdd (b : ∀ s ∈ S, |F s| ≤ B) {j : ℝ} (hj : 0 ≤ j) (x : ι → ℝ) :
    BddAbove (Set.range fun s : S => F s - j * ‖x - s‖) := ⟨B, by
  rintro _ ⟨s, rfl⟩
  have := mul_nonneg hj (norm_nonneg (x - s))
  have := (abs_le.1 (b s s.2)).2
  dsimp only; linarith⟩

theorem supS_bdd (b : ∀ s ∈ S, |F s| ≤ B) (y : ι → ℝ) :
    BddAbove (Set.range fun s : S => F s - D.qb (s - y) (s - y) / 2) := ⟨B, by
  rintro _ ⟨s, rfl⟩
  have := D.qb_nonneg (s - y)
  have := (abs_le.1 (b s s.2)).2
  dsimp only; linarith⟩

theorem le_reg (b : ∀ s ∈ S, |F s| ≤ B) {j : ℝ} (hj : 0 ≤ j) {x : ι → ℝ} (hx : x ∈ S) : F x ≤ reg S F j x := by
  refine le_trans ?_ (le_max_right _ _)
  have h : F x - j * ‖x - x‖ ≤ _ := le_ciSup (reg_bdd b hj x) ⟨x, hx⟩
  simpa using h

theorem reg_le (ne : S.Nonempty) (b : ∀ s ∈ S, |F s| ≤ B) {j : ℝ} (hj : 0 ≤ j) (x : ι → ℝ) : reg S F j x ≤ B := by
  have := ne.to_subtype
  obtain ⟨s, hs⟩ := ne
  have B0 := (abs_nonneg _).trans (b s hs)
  refine max_le (by linarith) (ciSup_le fun s => ?_)
  have := mul_nonneg hj (norm_nonneg (x - s))
  have := (abs_le.1 (b s s.2)).2
  linarith

theorem reg_lip (ne : S.Nonempty) (b : ∀ s ∈ S, |F s| ≤ B) {j : ℝ} (hj : 0 ≤ j) (x x' : ι → ℝ) :
    |reg S F j x - reg S F j x'| ≤ j * ‖x - x'‖ := by
  have := ne.to_subtype
  have key : ∀ x x', reg S F j x ≤ reg S F j x' + j * ‖x - x'‖ := fun x x' => by
    have p : 0 ≤ j * ‖x - x'‖ := by positivity
    have m : -j ≤ reg S F j x' := le_max_left _ _
    refine max_le (by linarith) (ciSup_le fun s => ?_)
    have h : F s - j * ‖x' - s‖ ≤ _ := le_ciSup (reg_bdd b hj x') s
    have h2 := h.trans (le_max_right (-j) _)
    have t : ‖x' - s‖ ≤ ‖x - x'‖ + ‖x - s‖ := by
      have := norm_add_le (x' - x) (x - s)
      rw [sub_add_sub_cancel, norm_sub_rev x' x] at this; exact this
    have := mul_le_mul_of_nonneg_left t hj
    unfold reg; linarith
  rw [abs_le]
  have a := key x x'; have c := key x' x
  rw [norm_sub_rev] at c
  constructor <;> linarith

theorem measurable_reg (ne : S.Nonempty) (b : ∀ s ∈ S, |F s| ≤ B) {j : ℝ} (hj : 0 ≤ j) : Measurable (reg S F j) := by
  have : LipschitzWith ⟨j, hj⟩ (reg S F j) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm]; exact reg_lip ne b hj x y
  exact this.continuous.measurable

theorem measurable_supS (b : ∀ s ∈ S, |F s| ≤ B) : Measurable (D.supS S F) := by
  have : LowerSemicontinuous (D.supS S F) := by
    refine lowerSemicontinuous_ciSup (fun y => D.supS_bdd b y) fun s => ?_
    exact (continuous_const.sub ((D.continuous_qb.comp (continuous_const.sub continuous_id)).div_const _)).lowerSemicontinuous
  exact this.measurable

/-- For each `y` the regularized supremum is eventually below the one on `S`. -/
theorem eventually_reg [DecidableEq ι] (ne : S.Nonempty) (b : ∀ s ∈ S, |F s| ≤ B) (y : ι → ℝ) :
    ∀ᶠ n : ℕ in atTop, D.Gt (reg S F n) 1 y ≤ D.supS S F y := by
  have := ne.to_subtype
  obtain ⟨K, K1, hK, hK'⟩ := D.coercive
  obtain ⟨g, hg⟩ : ∃ g, g = D.supS S F y := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 + 2 * K * (|B| + |g|) := ⟨_, rfl⟩
  have a1 := abs_nonneg B; have a2 := abs_nonneg g
  have a3 := le_abs_self B; have a4 := neg_abs_le g
  have ρ1 : 1 ≤ ρ := by rw [hρ]; have : 0 ≤ 2 * K * (|B| + |g|) := by positivity
                        linarith
  filter_upwards [eventually_ge_atTop ⌈2 * K * ρ + |B| + |g|⌉₊] with n hn
  have hn : 2 * K * ρ + |B| + |g| ≤ n := Nat.ceil_le.1 hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have kr : 0 ≤ 2 * K * ρ := by positivity
  rw [← hg]
  refine ciSup_le fun x => ?_
  have q0 := D.qb_nonneg (x - y)
  rw [mul_one]
  suffices reg S F n x ≤ g + D.qb (x - y) (x - y) / 2 by linarith
  refine max_le (by linarith) (ciSup_le fun s => ?_)
  have d0 := norm_nonneg (x - s)
  have Fs := (abs_le.1 (b s s.2)).2
  have nd : 0 ≤ (n : ℝ) * ‖x - s‖ := by positivity
  by_cases c1 : ρ < ‖x - y‖
  · have : ρ ≤ ‖x - y‖ ^ 2 := by nlinarith
    have := this.trans (hK _)
    rw [hρ] at this
    have : |B| + |g| ≤ D.qb (x - y) (x - y) / 2 := by
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h (show 0 < 2 * K by linarith)
      linarith
    linarith
  · push Not at c1
    by_cases c2 : ρ < ‖x - s‖
    · have : (n : ℝ) * 1 ≤ n * ‖x - s‖ := mul_le_mul_of_nonneg_left (by linarith) n0
      linarith
    · push Not at c2
      have h : F s - D.qb (s - y) (s - y) / 2 ≤ g := by rw [hg]; exact le_ciSup (D.supS_bdd b y) s
      have e : D.qb (s - y) (s - y) = D.qb (x - y) (x - y) + 2 * D.qb (x - y) (s - x) + D.qb (s - x) (s - x) := by
        have : (s : ι → ℝ) - y = (x - y) + (s - x) := by abel
        rw [this]
        simp only [D.qb_add_left, D.qb_add_right, D.qb_comm (s - x) (x - y)]; ring
      have u1 := (abs_le.1 (hK' (x - y) (s - x))).2
      have u2 := (abs_le.1 (hK' (s - x) (s - x))).2
      rw [norm_sub_rev (s : ι → ℝ) x] at u1 u2
      have v1 : K * (‖x - y‖ * ‖x - s‖) ≤ K * (ρ * ‖x - s‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 d0) (by linarith)
      have v2 : K * (‖x - s‖ * ‖x - s‖) ≤ K * (ρ * ‖x - s‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 d0) (by linarith)
      have v3 : 2 * K * ρ * ‖x - s‖ ≤ n * ‖x - s‖ := mul_le_mul_of_nonneg_right (by linarith) d0
      linarith

theorem supS_bound [DecidableEq ι] (ne : S.Nonempty) (b : ∀ s ∈ S, |F s| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, -(C * (1 + ‖y‖ ^ 2) ^ 2) ≤ D.supS S F y ∧ D.supS S F y ≤ B := by
  have := ne.to_subtype
  obtain ⟨K, K1, -, hK'⟩ := D.coercive
  obtain ⟨s, hs⟩ := ne
  have B0 := (abs_nonneg _).trans (b s hs)
  refine ⟨B + K * (1 + ‖s‖) ^ 2, by positivity, fun y => ⟨?_, ciSup_le fun s => ?_⟩⟩
  · have h : F s - D.qb (s - y) (s - y) / 2 ≤ D.supS S F y := le_ciSup (D.supS_bdd b y) ⟨s, hs⟩
    refine le_trans ?_ h
    have f := (abs_le.1 (b s hs)).1
    have q := (abs_le.1 (hK' (s - y) (s - y))).2
    have n1 := norm_sub_le s y
    have n2 : ‖s - y‖ * ‖s - y‖ ≤ 2 * ((1 + ‖s‖) ^ 2 * (1 + ‖y‖ ^ 2)) := by
      have : ‖s - y‖ * ‖s - y‖ ≤ (‖s‖ + ‖y‖) * (‖s‖ + ‖y‖) := mul_le_mul n1 n1 (norm_nonneg _) (by positivity)
      nlinarith [sq_nonneg (‖s‖ - ‖y‖), norm_nonneg s, norm_nonneg y, mul_nonneg (norm_nonneg s) (sq_nonneg ‖y‖), mul_nonneg (sq_nonneg ‖s‖) (sq_nonneg ‖y‖)]
    have n3 : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖y‖, sq_nonneg (‖y‖ ^ 2)]
    have n4 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ K by linarith)
    have n5 := mul_le_mul_of_nonneg_left n3 (show 0 ≤ K * (1 + ‖s‖) ^ 2 by positivity)
    have n6 : B * 1 ≤ B * (1 + ‖y‖ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖y‖]) B0
    nlinarith
  · have := D.qb_nonneg (s - y)
    have := (abs_le.1 (b s s.2)).2
    linarith

/-- **Entropy inequality with a cutoff set.** -/
theorem entropy_cut [DecidableEq ι] (ne : S.Nonempty) (b : ∀ s ∈ S, |F s| ≤ B) {h k : (κ → ℝ) → ℝ≥0∞} (mh : Measurable h) (mk : Measurable k)
    (nh : ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1) (nk : ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1) :
    ∫⁻ z, h (D.L1 z) * k (D.L2 z) * S.indicator (fun z => ENNReal.ofReal (Real.exp (F z))) z ∂gm ι
      ≤ ENNReal.ofReal (Real.exp (∫ y, D.supS S F y ∂gm ι)) := by
  obtain ⟨C, C0, hC⟩ := D.supS_bound ne b
  have mS := D.measurable_supS b
  have B0 : 0 ≤ B := by obtain ⟨s, hs⟩ := ne; exact (abs_nonneg _).trans (b s hs)
  have rb : ∀ n : ℕ, ∀ x, |reg S F n x| ≤ max B n := fun n x => abs_le.2
    ⟨by have := le_max_left (-(n : ℝ)) (⨆ s : S, (F s - n * ‖x - s‖)); have := le_max_right B (n : ℝ); unfold reg; linarith,
      (reg_le ne b n.cast_nonneg x).trans (le_max_left _ _)⟩
  have mG : ∀ n : ℕ, Measurable (D.Gt (reg S F n) 1) := fun n => D.measurable_Gt (rb n) one_pos
  have uG : ∀ (n : ℕ) y, D.Gt (reg S F n) 1 y ≤ B := fun n y => ciSup_le fun s => by
    have := D.qb_nonneg (s - y); have := reg_le ne b n.cast_nonneg s; linarith
  have lim : Tendsto (fun n : ℕ => ∫ y, max (D.Gt (reg S F n) 1 y) (D.supS S F y) ∂gm ι) atTop (𝓝 (∫ y, D.supS S F y ∂gm ι)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => (B + C) * (1 + ‖y‖ ^ 2) ^ 2)
      (fun n => ((mG n).max mS).aestronglyMeasurable) (int_poly.const_mul _) (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
    · have p : 1 ≤ (1 + ‖y‖ ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg ‖y‖])
      have p1 := mul_le_mul_of_nonneg_left p B0
      have p2 : 0 ≤ C * (1 + ‖y‖ ^ 2) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_trans (by linarith) ((hC y).1.trans (le_max_right _ _)), (max_le (uG n y) (hC y).2).trans (by linarith)⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [D.eventually_reg ne b y] with n hn
      exact (max_eq_right hn).symm
  refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp lim)) fun n => ?_
  have := D.at_one (measurable_reg ne b n.cast_nonneg) (rb n) n.cast_nonneg (reg_lip ne b n.cast_nonneg) 0 h k mh mk nh nk
  simp only [Real.sqrt_one, one_smul, zero_add, add_zero, Wg] at this
  refine le_trans (lintegral_mono fun z => mul_le_mul_right ?_ _) (this.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  · by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_reg b n.cast_nonneg hz))
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  · have i1 : Integrable (D.Gt (reg S F n) 1) (gm ι) := int_bdd (mG n) (D.Gt_le (rb n) one_pos)
    have i2 : Integrable (D.supS S F) (gm ι) := (int_poly.const_mul (B + C)).mono' mS.aestronglyMeasurable (.of_forall fun y => by
      have p : 1 ≤ (1 + ‖y‖ ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg ‖y‖])
      have p1 := mul_le_mul_of_nonneg_left p B0
      have p2 : 0 ≤ C * (1 + ‖y‖ ^ 2) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hC y).1], by linarith [(hC y).2]⟩)
    exact integral_mono i1 (i1.sup i2) fun y => le_max_left _ _

end EntData
end P4
