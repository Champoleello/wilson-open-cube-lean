import P4Uniform.ExCub

/-!
# Norm of the Gaussian kernel with an exponential density on the cutoff set
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
set_option linter.unusedSectionVars false

set_option maxHeartbeats 1000000 in
/-- Real inequality near the reference point. -/
theorem sup_near {K A' M c τ σ n l g p u Fs : ℝ} (K1 : 1 ≤ K) (A1 : 1 ≤ A') (M1 : 1 ≤ M) (hc : c = 1 / (1000 * K * A'))
    (hτ : |τ| ≤ c / M ^ 2) (σ0 : 0 ≤ σ) (hσ : σ ≤ c / M ^ 4) (n0 : 0 ≤ n) (l0 : 0 ≤ l) (g0 : 0 ≤ g) {R : ℝ} (R0 : 0 ≤ R)
    (hR : R ^ 2 = A' * M ^ 3) (hn : n ≤ R) (hl : l ≤ 2 * R)
    (h : Fs ≤ τ * p + |τ| * (6 * (√(3 * K * g) * l + K * √M * (3 * n * l ^ 2 + l ^ 3)))
      + σ * (8 * u + 8 * K * M * l ^ 4 + 2 * K * M ^ 2 * l ^ 2 + K * M ^ 3)) :
    Fs - l ^ 2 / 2 ≤ τ * p + (216 * K * τ ^ 2 * g + σ * (8 * u + K * M ^ 3)) := by
  have M0 : 0 < M := by linarith
  have K0 : 0 < K := by linarith
  have A0 : 0 < A' := by linarith
  have c0 : 0 < c := by rw [hc]; positivity
  have cK : 1000 * (c * (K * A')) = 1 := by rw [hc]; field_simp
  have sM := Real.sq_sqrt M0.le
  have sR : √M * R ≤ A' * M ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sM, hR]
    have : A' * M ^ 4 ≤ A' * (A' * M ^ 4) := mul_le_mul_of_nonneg_left (by nlinarith [pow_pos M0 4]) A0.le
    linarith
  have e1 : |τ| * (6 * (√(3 * K * g) * l)) ≤ l ^ 2 / 8 + 216 * K * τ ^ 2 * g := by
    have s := Real.sq_sqrt (by positivity : 0 ≤ 3 * K * g)
    have t := sq_abs τ
    obtain ⟨y, hy⟩ : ∃ y, y = |τ| * √(3 * K * g) := ⟨_, rfl⟩
    have y2 : y ^ 2 = τ ^ 2 * (3 * K * g) := by rw [hy, mul_pow, s, t]
    have : |τ| * (6 * (√(3 * K * g) * l)) = 6 * y * l := by rw [hy]; ring
    rw [this]
    nlinarith [sq_nonneg (l - 24 * y)]
  have e2 : |τ| * (6 * (K * √M * (3 * n * l ^ 2 + l ^ 3))) ≤ 30 / 1000 * l ^ 2 := by
    have a : 3 * n * l ^ 2 + l ^ 3 ≤ 5 * R * l ^ 2 := by nlinarith [sq_nonneg l]
    calc _ ≤ c / M ^ 2 * (6 * (K * √M * (5 * R * l ^ 2))) := by gcongr
      _ = c / M ^ 2 * (30 * K * l ^ 2) * (√M * R) := by ring
      _ ≤ c / M ^ 2 * (30 * K * l ^ 2) * (A' * M ^ 2) := by gcongr
      _ = 30 * (c * (K * A')) * l ^ 2 := by field_simp
      _ = _ := by linear_combination 30 / 1000 * l ^ 2 * cK
  have e3 : σ * (8 * K * M * l ^ 4) ≤ 32 / 1000 * l ^ 2 := by
    have a : l ^ 2 ≤ 4 * (A' * M ^ 3) := by rw [← hR]; nlinarith
    calc _ ≤ c / M ^ 4 * (8 * K * M * (l ^ 2 * (4 * (A' * M ^ 3)))) := by
          rw [show l ^ 4 = l ^ 2 * l ^ 2 by ring]; gcongr
      _ = 32 * (c * (K * A')) * l ^ 2 := by field_simp; ring
      _ = _ := by linear_combination 32 / 1000 * l ^ 2 * cK
  have e4 : σ * (2 * K * M ^ 2 * l ^ 2) ≤ 2 / 1000 * l ^ 2 := by
    have a : c * K ≤ 1 / 1000 := by nlinarith [mul_pos c0 K0]
    calc _ ≤ c / M ^ 4 * (2 * K * M ^ 2 * l ^ 2) := by gcongr
      _ = 2 * (c * K) * l ^ 2 / M ^ 2 := by field_simp
      _ ≤ 2 * (c * K) * l ^ 2 := div_le_self (by positivity) (one_le_pow₀ M1)
      _ ≤ _ := by nlinarith [sq_nonneg l]
  nlinarith [sq_nonneg l]

theorem far_exp {x : ℝ} (hx : 0 ≤ x) : 2 * x + x ^ 2 ≤ 200 * Real.exp (x / 8) := by
  have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x / 8)
  nlinarith

theorem far_w {K A A' M c σ w : ℝ} (K0 : 0 < K) (A0 : 0 < A) (A2 : 1 ≤ A') (hA' : A ^ 2 ≤ A') (M1 : 1 ≤ M) (c0 : 0 < c)
    (cK : 1000 * (c * (K * A')) = 1) (σ0 : 0 ≤ σ) (hσ : σ ≤ c / M ^ 4)
    (hw : w ≤ K * M * (A * M ^ 3) ^ 2 + K * M ^ 2 * (A * M ^ 3) + K * M ^ 3) : σ * w ≤ 1 / 10 * M ^ 3 := by
  have M0 : 0 < M := by linarith
  have A3 : A ≤ A' := by nlinarith [sq_nonneg (A - 1)]
  have A0' : 0 < A' := by linarith
  have a1 : K * M * (A * M ^ 3) ^ 2 ≤ K * A' * M ^ 7 := by
    have := mul_le_mul_of_nonneg_left hA' (by positivity : 0 ≤ K * M ^ 7); nlinarith
  have a2 : K * M ^ 2 * (A * M ^ 3) ≤ K * A' * M ^ 7 := by
    have h1 : M ^ 5 ≤ M ^ 7 := pow_le_pow_right₀ M1 (by norm_num)
    have := mul_le_mul A3 h1 (by positivity) A0'.le
    have := mul_le_mul_of_nonneg_left this K0.le; nlinarith
  have a3 : K * M ^ 3 ≤ K * A' * M ^ 7 := by
    have h1 : M ^ 3 ≤ M ^ 7 := pow_le_pow_right₀ M1 (by norm_num)
    have := mul_le_mul A2 h1 (by positivity) A0'.le
    have := mul_le_mul_of_nonneg_left this K0.le; nlinarith
  have hw' : w ≤ 3 * (K * A' * M ^ 7) := by linarith
  calc σ * w ≤ σ * (3 * (K * A' * M ^ 7)) := mul_le_mul_of_nonneg_left hw' σ0
    _ ≤ c / M ^ 4 * (3 * (K * A' * M ^ 7)) := mul_le_mul_of_nonneg_right hσ (by positivity)
    _ = 3 * (c * (K * A')) * M ^ 3 := by field_simp
    _ ≤ _ := by nlinarith [pow_pos M0 3]

set_option maxHeartbeats 1000000 in
/-- Real inequality far from the reference point. -/
theorem sup_far {K A A' M c τ σ n p Fs : ℝ} (K1 : 1 ≤ K) (A1 : 1 ≤ A) (hA' : A ^ 2 ≤ A') (M1 : 1 ≤ M) (hc : c = 1 / (1000 * K * A'))
    (hτ : |τ| ≤ c / M ^ 2) (σ0 : 0 ≤ σ) (hσ : σ ≤ c / M ^ 4) (n0 : 0 ≤ n) (hn : A' * M ^ 3 < n ^ 2) (hp : |p| ≤ 6 * (K * √M * n ^ 3))
    {q w : ℝ} (hq : |q| ≤ 6 * (K * √M * √(A * M ^ 3) ^ 3)) (hw : w ≤ K * M * (A * M ^ 3) ^ 2 + K * M ^ 2 * (A * M ^ 3) + K * M ^ 3)
    (h : Fs ≤ τ * q + σ * w) :
    Fs ≤ τ * p + 200 * Real.exp (n ^ 2 / 4 - A' * M ^ 3 / 8) := by
  have M0 : 0 < M := by linarith
  have K0 : 0 < K := by linarith
  have A0 : 0 < A := by linarith
  have A2 : 1 ≤ A' := by nlinarith
  have A3 : A ≤ A' := by nlinarith
  have c0 : 0 < c := by rw [hc]; positivity
  have cK : 1000 * (c * (K * A')) = 1 := by rw [hc]; field_simp
  have cK' : c * K ≤ 1 / 1000 := by nlinarith [mul_pos c0 K0]
  have sM := Real.sq_sqrt M0.le
  have sA := Real.sq_sqrt (by positivity : 0 ≤ A * M ^ 3)
  have M3 : 1 ≤ M ^ 3 := one_le_pow₀ M1
  have hx : M ^ 3 ≤ n ^ 2 := by nlinarith
  have n1 : 1 ≤ n := by nlinarith
  have s1 : √M ≤ M ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul]; exact le_self_pow₀ M1 (by norm_num)
  have e1 : -(τ * p) ≤ n ^ 3 := by
    calc _ ≤ |τ| * |p| := by rw [← abs_mul]; exact neg_le_abs _
      _ ≤ c / M ^ 2 * (6 * (K * √M * n ^ 3)) := by gcongr
      _ ≤ c / M ^ 2 * (6 * (K * M ^ 2 * n ^ 3)) := by gcongr
      _ = 6 * (c * K) * n ^ 3 := by field_simp
      _ ≤ _ := by nlinarith [pow_pos (by linarith : 0 < n) 3]
  have e2 : τ * q ≤ 1 / 10 * M ^ 3 := by
    have r : √M * √(A * M ^ 3) ≤ A * M ^ 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sM, sA]
      have : A * M ^ 4 ≤ A * (A * M ^ 4) := mul_le_mul_of_nonneg_left (by nlinarith [pow_pos M0 4]) A0.le
      linarith
    calc _ ≤ |τ| * |q| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ c / M ^ 2 * (6 * (K * √M * √(A * M ^ 3) ^ 3)) := by gcongr
      _ = c / M ^ 2 * (6 * K * (√(A * M ^ 3) ^ 2)) * (√M * √(A * M ^ 3)) := by ring
      _ ≤ c / M ^ 2 * (6 * K * (A * M ^ 3)) * (A * M ^ 2) := by rw [sA]; gcongr
      _ = 6 * (c * (K * A ^ 2)) * M ^ 3 := by field_simp
      _ ≤ 6 * (c * (K * A')) * M ^ 3 := by gcongr
      _ ≤ _ := by nlinarith
  have e3 := far_w K0 A0 A2 hA' M1 c0 cK σ0 hσ hw
  have f := far_exp (sq_nonneg n)
  have g : Real.exp (n ^ 2 / 8) ≤ Real.exp (n ^ 2 / 4 - A' * M ^ 3 / 8) := Real.exp_le_exp.2 (by linarith)
  have : n ^ 3 ≤ n ^ 2 + (n ^ 2) ^ 2 := by nlinarith [pow_pos (by linarith : 0 < n) 3]
  linarith

variable {J T I I' : Type*} [Fintype J] [Fintype T] [Fintype I] [Fintype I']

/-- Functionals that build the remainder. -/
structure Qua (μ : J → ℝ) (κ : T → ℝ) (I' : Type*) [Fintype I'] (K M : ℝ) where
  f : I' → (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] ℝ
  f2 : ∀ i x, f i x ^ 2 ≤ K * Nsq μ κ x
  fs : ∀ x, ∑ i, f i x ^ 2 ≤ K * M ^ 2 * Nsq μ κ x
  f4 : ∀ x, ∑ i, f i x ^ 4 ≤ K * M * Nsq μ κ x ^ 2

namespace Qua
variable {μ : J → ℝ} {κ : T → ℝ} {K M : ℝ} (q : Qua μ κ I' K M)

/-- Quartic plus quadratic form. -/
def U (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ := ∑ c : Fin 3, ∑ i, (q.f i (cl3 c s) ^ 4 + q.f i (cl3 c s) ^ 2)

theorem U_nonneg (s) : 0 ≤ q.U s := by unfold U; positivity

theorem U_le (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M) (s) {r : ℝ}
    (h : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ r) : q.U s ≤ K * M * r ^ 2 + K * M ^ 2 * r := by
  rw [Nsq_cl] at h
  have N0 := fun c => Nsq_nonneg hμ hκ (cl3 c s)
  have a : ∑ c : Fin 3, Nsq μ κ (cl3 c s) ^ 2 ≤ r ^ 2 := by
    refine (sum_sq_le_sq_sum_of_nonneg fun c _ => N0 c).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg fun c _ => N0 c) h 2
  unfold U
  calc _ ≤ ∑ c : Fin 3, (K * M * Nsq μ κ (cl3 c s) ^ 2 + K * M ^ 2 * Nsq μ κ (cl3 c s)) := sum_le_sum fun c _ => by
        rw [sum_add_distrib]; exact add_le_add (q.f4 _) (q.fs _)
    _ = K * M * ∑ c : Fin 3, Nsq μ κ (cl3 c s) ^ 2 + K * M ^ 2 * ∑ c, Nsq μ κ (cl3 c s) := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by gcongr

theorem U_add (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M) (Y d) {l : ℝ}
    (h : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) d ≤ l ^ 2) :
    q.U (Y + d) ≤ 8 * q.U Y + 8 * K * M * l ^ 4 + 2 * K * M ^ 2 * l ^ 2 := by
  rw [Nsq_cl] at h
  have N0 := fun c => Nsq_nonneg hμ hκ (cl3 c d)
  have a : ∑ c : Fin 3, Nsq μ κ (cl3 c d) ^ 2 ≤ (l ^ 2) ^ 2 := by
    refine (sum_sq_le_sq_sum_of_nonneg fun c _ => N0 c).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg fun c _ => N0 c) h 2
  have pt : ∀ x y : ℝ, (x + y) ^ 4 + (x + y) ^ 2 ≤ 8 * (x ^ 4 + x ^ 2) + (8 * y ^ 4 + 2 * y ^ 2) := fun x y => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x + y), sq_nonneg x, sq_nonneg (x * y), mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)),
      mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x - y))]
  calc _ ≤ ∑ c : Fin 3, ∑ i, (8 * (q.f i (cl3 c Y) ^ 4 + q.f i (cl3 c Y) ^ 2) + (8 * q.f i (cl3 c d) ^ 4 + 2 * q.f i (cl3 c d) ^ 2)) := by
        unfold U; exact sum_le_sum fun c _ => sum_le_sum fun i _ => by rw [cl_add, map_add]; exact pt _ _
    _ = 8 * q.U Y + ∑ c : Fin 3, (8 * ∑ i, q.f i (cl3 c d) ^ 4 + 2 * ∑ i, q.f i (cl3 c d) ^ 2) := by
        unfold U; simp only [sum_add_distrib, mul_sum, mul_add]
    _ ≤ 8 * q.U Y + ∑ c : Fin 3, (8 * (K * M * Nsq μ κ (cl3 c d) ^ 2) + 2 * (K * M ^ 2 * Nsq μ κ (cl3 c d))) := by
        gcongr with c _
        · exact q.f4 _
        · exact q.fs _
    _ = 8 * q.U Y + (8 * K * M * ∑ c : Fin 3, Nsq μ κ (cl3 c d) ^ 2 + 2 * K * M ^ 2 * ∑ c, Nsq μ κ (cl3 c d)) := by
        rw [sum_add_distrib, mul_sum, mul_sum]; congr 2 <;> exact sum_congr rfl fun c _ => by ring
    _ ≤ 8 * q.U Y + (8 * K * M * (l ^ 2) ^ 2 + 2 * K * M ^ 2 * l ^ 2) := by gcongr
    _ = _ := by ring

theorem measurable_U : Measurable q.U := by
  have mf : ∀ i, Measurable (q.f i) := fun i => (q.f i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  unfold U; fun_prop

theorem mom_U (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (hK : 0 ≤ K) :
    ∫⁻ s, ENNReal.ofReal (q.U s) ∂nu3 μ κ ≤ ENNReal.ofReal (3 * (Fintype.card I' * (96 * K ^ 2 + 4 * K))) := by
  have mf : ∀ i, Measurable (q.f i) := fun i => (q.f i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  have mm : ∀ (c : Fin 3) (i : I'), Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ =>
      ENNReal.ofReal (q.f i (cl3 c s) ^ 4) + ENNReal.ofReal (q.f i (cl3 c s) ^ 2) := fun c i => by fun_prop
  calc _ = ∑ c : Fin 3, ∑ i, ∫⁻ s, (ENNReal.ofReal (q.f i (cl3 c s) ^ 4) + ENNReal.ofReal (q.f i (cl3 c s) ^ 2)) ∂nu3 μ κ := by
        simp only [← lintegral_finsetSum _ fun i _ => mm _ i]
        rw [← lintegral_finsetSum _ fun c _ => Finset.measurable_sum _ fun i _ => mm c i]
        refine lintegral_congr fun s => ?_
        unfold U
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity]
        refine sum_congr rfl fun c _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity]
        exact sum_congr rfl fun i _ => ENNReal.ofReal_add (by positivity) (by positivity)
    _ ≤ ∑ _c : Fin 3, ∑ _i : I', ENNReal.ofReal (96 * K ^ 2 + 4 * K) := sum_le_sum fun c _ => sum_le_sum fun i _ => by
        rw [lintegral_add_left (by fun_prop), ENNReal.ofReal_add (by positivity) (by positivity)]
        have := mom_lin hμ hκ c (q.f i) hK (q.f2 i)
        exact add_le_add this.2 this.1
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        congr 1; norm_num

end Qua

end P4
