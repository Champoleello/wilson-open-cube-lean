import P4Uniform.ExGau

/-!
# Cubic colour-antisymmetric forms under the reference Gaussian
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
set_option linter.unusedSectionVars false
variable {J T I : Type*} [Fintype J] [Fintype T] [Fintype I]

/-- Functionals that build the cubic term: `z` is square summable, `a` and `b` are bounded one by one and in `ℓ⁴`. -/
structure Cub (μ : J → ℝ) (κ : T → ℝ) (I : Type*) [Fintype I] (K M : ℝ) where
  z : I → (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] ℝ
  a : I → (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] ℝ
  b : I → (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] ℝ
  e : J ⊕ (J ⊕ T) → (J ⊕ (J ⊕ T) → ℝ)
  w : J ⊕ (J ⊕ T) → (J ⊕ (J ⊕ T) → ℝ) → ℝ
  ex : ∀ x, x = ∑ k, w k x • e k
  w2 : ∀ x, ∑ k, w k x ^ 2 ≤ K * Nsq μ κ x
  z2 : ∀ x, ∑ i, z i x ^ 2 ≤ K * Nsq μ κ x
  a2 : ∀ i x, a i x ^ 2 ≤ K * Nsq μ κ x
  b2 : ∀ i x, b i x ^ 2 ≤ K * Nsq μ κ x
  a4 : ∀ x, ∑ i, a i x ^ 4 ≤ K * M * Nsq μ κ x ^ 2
  b4 : ∀ x, ∑ i, b i x ^ 4 ≤ K * M * Nsq μ κ x ^ 2
  ae : ∀ i, ∑ k, a i (e k) ^ 2 ≤ K
  be : ∀ i, ∑ k, b i (e k) ^ 2 ≤ K

namespace Cub
variable {μ : J → ℝ} {κ : T → ℝ} {K M : ℝ} (Q : Cub μ κ I K M)

/-- The trilinear form. -/
def t (x y v : J ⊕ (J ⊕ T) → ℝ) : ℝ := ∑ i, Q.z i x * Q.a i y * Q.b i v

theorem t_sq (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M) (x y v) :
    Q.t x y v ^ 2 ≤ K ^ 2 * M * (Nsq μ κ x * Nsq μ κ y * Nsq μ κ v) := by
  have nx := Nsq_nonneg hμ hκ x; have ny := Nsq_nonneg hμ hκ y; have nv := Nsq_nonneg hμ hκ v
  have c1 : Q.t x y v ^ 2 ≤ (∑ i, Q.z i x ^ 2) * ∑ i, (Q.a i y * Q.b i v) ^ 2 := by
    unfold t; simp only [mul_assoc]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have c2 : (∑ i, (Q.a i y * Q.b i v) ^ 2) ^ 2 ≤ (∑ i, Q.a i y ^ 4) * ∑ i, Q.b i v ^ 4 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun i => Q.a i y ^ 2) fun i => Q.b i v ^ 2
    simp only [mul_pow]
    refine this.trans_eq ?_
    simp only [← pow_mul]
  have c3 : ∑ i, (Q.a i y * Q.b i v) ^ 2 ≤ K * M * (Nsq μ κ y * Nsq μ κ v) := by
    refine le_of_sq_le_sq (c2.trans ((mul_le_mul (Q.a4 y) (Q.b4 v) (by positivity) (by positivity)).trans_eq ?_)) (by positivity)
    ring
  calc _ ≤ _ := c1
    _ ≤ (K * Nsq μ κ x) * (K * M * (Nsq μ κ y * Nsq μ κ v)) := mul_le_mul (Q.z2 x) c3 (by positivity) (by positivity)
    _ = _ := by ring

/-- Random dual norm of the slot `z`. -/
def g1 (y v : J ⊕ (J ⊕ T) → ℝ) : ℝ := ∑ i, Q.a i y ^ 2 * Q.b i v ^ 2
/-- Random dual norm of the slot `a`. -/
def g2 (x v : J ⊕ (J ⊕ T) → ℝ) : ℝ := ∑ k, (∑ i, Q.z i x * (Q.b i v * Q.a i (Q.e k))) ^ 2
/-- Random dual norm of the slot `b`. -/
def g3 (x y : J ⊕ (J ⊕ T) → ℝ) : ℝ := ∑ k, (∑ i, Q.z i x * (Q.a i y * Q.b i (Q.e k))) ^ 2

theorem t1 (d y v) : Q.t d y v ^ 2 ≤ K * Q.g1 y v * Nsq μ κ d := by
  have : Q.t d y v ^ 2 ≤ (∑ i, Q.z i d ^ 2) * ∑ i, (Q.a i y * Q.b i v) ^ 2 := by
    unfold t; simp only [mul_assoc]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h : 0 ≤ Q.g1 y v := by unfold g1; positivity
  have e : ∑ i, (Q.a i y * Q.b i v) ^ 2 = Q.g1 y v := by unfold g1; simp only [mul_pow]
  rw [e] at this
  have := mul_le_mul_of_nonneg_right (Q.z2 d) h
  linarith

theorem dual (l : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] ℝ) (d) : l d ^ 2 ≤ K * (∑ k, l (Q.e k) ^ 2) * Nsq μ κ d := by
  have e : l d = ∑ k, l (Q.e k) * Q.w k d := by
    conv_lhs => rw [Q.ex d, map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [e]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_left (Q.w2 d) (by positivity : 0 ≤ ∑ k, l (Q.e k) ^ 2)
  linarith

theorem t2 (x d v) : Q.t x d v ^ 2 ≤ K * Q.g2 x v * Nsq μ κ d := by
  have := Q.dual (∑ i, (Q.z i x * Q.b i v) • Q.a i) d
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
  unfold t g2
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
  · congr 1; exact sum_congr rfl fun i _ => by ring
  · congr 2; exact sum_congr rfl fun k _ => by congr 1; exact sum_congr rfl fun i _ => by ring

theorem t3 (x y d) : Q.t x y d ^ 2 ≤ K * Q.g3 x y * Nsq μ κ d := by
  have := Q.dual (∑ i, (Q.z i x * Q.a i y) • Q.b i) d
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
  unfold t g3
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
  · rfl
  · congr 2; exact sum_congr rfl fun k _ => by congr 1; exact sum_congr rfl fun i _ => by ring

theorem t_add (x y v x' y' v') : Q.t (x + x') (y + y') (v + v') = Q.t x y v + (Q.t x' y v + Q.t x y' v + Q.t x y v')
    + (Q.t x' y' v + Q.t x' y v' + Q.t x y' v') + Q.t x' y' v' := by
  unfold t
  simp only [map_add, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

section mom
variable (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (hK : 0 ≤ K)
include hμ hκ hK

theorem ml (l : (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] ℝ) : Measurable l := l.continuous_of_finiteDimensional.measurable

theorem mom_z (c : Fin 3) (β : I → ℝ) : ∫⁻ s, ENNReal.ofReal ((∑ i, Q.z i (cl3 c s) * β i) ^ 2) ∂nu3 μ κ ≤ ENNReal.ofReal (4 * (K * ∑ i, β i ^ 2)) := by
  have := (mom_lin hμ hκ c (∑ i, β i • Q.z i) (K := K * ∑ i, β i ^ 2) (by positivity) fun x => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (Q.z2 x) (by positivity : 0 ≤ ∑ i, β i ^ 2)
    linarith).1
  refine le_trans (le_of_eq ?_) this
  refine lintegral_congr fun s => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]

theorem mom_g1 {c c' : Fin 3} (h : c ≠ c') : ∫⁻ s, ENNReal.ofReal (Q.g1 (cl3 c s) (cl3 c' s)) ∂nu3 μ κ
    ≤ ENNReal.ofReal (16 * K ^ 2 * Fintype.card I) := by
  have mb : ∀ i, Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => ENNReal.ofReal (Q.b i (cl3 c' s) ^ 2) := fun i =>
    (((Q.b i).continuous_of_finiteDimensional.measurable.comp (measurable_cl c')).pow_const 2).ennreal_ofReal
  have ma : ∀ i, Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => ENNReal.ofReal (Q.a i (cl3 c s) ^ 2) := fun i =>
    (((Q.a i).continuous_of_finiteDimensional.measurable.comp (measurable_cl c)).pow_const 2).ennreal_ofReal
  have one : ∀ i, ∫⁻ s, ENNReal.ofReal (Q.a i (cl3 c s) ^ 2 * Q.b i (cl3 c' s) ^ 2) ∂nu3 μ κ ≤ ENNReal.ofReal (16 * K ^ 2) := fun i => by
    have a := (Q.a i).continuous_of_finiteDimensional.measurable
    have b := (Q.b i).continuous_of_finiteDimensional.measurable
    have := col_prod hμ hκ h (f := fun p => ENNReal.ofReal (Q.a i p.1 ^ 2 * Q.b i p.2 ^ 2)) (by fun_prop)
    rw [this]
    simp only [ENNReal.ofReal_mul (sq_nonneg _)]
    calc _ = ∫⁻ s', (∫⁻ s, ENNReal.ofReal (Q.a i (cl3 c s) ^ 2) ∂nu3 μ κ) * ENNReal.ofReal (Q.b i (cl3 c' s') ^ 2) ∂nu3 μ κ :=
          lintegral_congr fun s' => lintegral_mul_const _ (ma i)
      _ ≤ ENNReal.ofReal (4 * K) * ENNReal.ofReal (4 * K) := by
          rw [lintegral_const_mul _ (mb i)]
          exact mul_le_mul' (mom_lin hμ hκ c (Q.a i) hK (Q.a2 i)).1 (mom_lin hμ hκ c' (Q.b i) hK (Q.b2 i)).1
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  unfold g1
  calc _ = ∑ i, ∫⁻ s, ENNReal.ofReal (Q.a i (cl3 c s) ^ 2 * Q.b i (cl3 c' s) ^ 2) ∂nu3 μ κ := by
        rw [← lintegral_finsetSum _ fun i _ => by
          simp only [ENNReal.ofReal_mul (sq_nonneg _)]; exact (ma i).mul (mb i)]
        exact lintegral_congr fun s => ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity
    _ ≤ ∑ _i : I, ENNReal.ofReal (16 * K ^ 2) := sum_le_sum fun i _ => one i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_comm]

theorem mom_pair {c c' : Fin 3} (h : c ≠ c') (f : I → (J ⊕ (J ⊕ T) → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ i x, f i x ^ 2 ≤ K * Nsq μ κ x)
    (α : I → J ⊕ (J ⊕ T) → ℝ) (hα : ∀ i, ∑ k, α i k ^ 2 ≤ K) :
    ∫⁻ s, ENNReal.ofReal (∑ k, (∑ i, Q.z i (cl3 c s) * (f i (cl3 c' s) * α i k)) ^ 2) ∂nu3 μ κ ≤ ENNReal.ofReal (16 * K ^ 3 * Fintype.card I) := by
  have mf : ∀ i, Measurable (f i) := fun i => (f i).continuous_of_finiteDimensional.measurable
  have mz : ∀ i, Measurable (Q.z i) := fun i => (Q.z i).continuous_of_finiteDimensional.measurable
  have mc := measurable_cl (J := J) (T := T) c
  have mc' := measurable_cl (J := J) (T := T) c'
  have mfc : ∀ i, Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => ENNReal.ofReal (f i (cl3 c' s) ^ 2) := fun i =>
    (((mf i).comp mc').pow_const 2).ennreal_ofReal
  have one : ∀ k, ∫⁻ s, ENNReal.ofReal ((∑ i, Q.z i (cl3 c s) * (f i (cl3 c' s) * α i k)) ^ 2) ∂nu3 μ κ ≤ ENNReal.ofReal (16 * K ^ 2 * ∑ i, α i k ^ 2) := fun k => by
    have := col_prod hμ hκ h (f := fun p => ENNReal.ofReal ((∑ i, Q.z i p.1 * (f i p.2 * α i k)) ^ 2)) (by fun_prop)
    rw [this]
    calc _ ≤ ∫⁻ s', ENNReal.ofReal (4 * (K * ∑ i, (f i (cl3 c' s') * α i k) ^ 2)) ∂nu3 μ κ :=
          lintegral_mono fun s' => Q.mom_z hμ hκ hK c fun i => f i (cl3 c' s') * α i k
      _ = ∑ i, ∫⁻ s', ENNReal.ofReal (4 * K * α i k ^ 2) * ENNReal.ofReal (f i (cl3 c' s') ^ 2) ∂nu3 μ κ := by
          rw [← lintegral_finsetSum _ fun i _ => (mfc i).const_mul _]
          refine lintegral_congr fun s' => ?_
          rw [← mul_assoc, mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          refine sum_congr rfl fun i _ => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ∑ i, ENNReal.ofReal (16 * K ^ 2 * α i k ^ 2) := sum_le_sum fun i _ => by
          rw [lintegral_const_mul _ (mfc i)]
          refine (mul_le_mul_right (mom_lin hμ hκ c' (f i) hK (hf i)).1 _).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, mul_sum]
  calc _ = ∑ k, ∫⁻ s, ENNReal.ofReal ((∑ i, Q.z i (cl3 c s) * (f i (cl3 c' s) * α i k)) ^ 2) ∂nu3 μ κ := by
        rw [← lintegral_finsetSum _ fun k _ => by fun_prop]
        exact lintegral_congr fun s => ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity
    _ ≤ ∑ k, ENNReal.ofReal (16 * K ^ 2 * ∑ i, α i k ^ 2) := sum_le_sum fun k _ => one k
    _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← mul_sum, sum_comm]
        refine ENNReal.ofReal_le_ofReal ?_
        have := sum_le_sum fun i (_ : i ∈ univ) => hα i
        rw [sum_const, card_univ, nsmul_eq_mul] at this
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 16 * K ^ 2)
        linarith

/-- Total random dual norm for one order of the colours. -/
def G (c1 c2 c3 : Fin 3) (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ :=
  Q.g1 (cl3 c2 s) (cl3 c3 s) + Q.g2 (cl3 c1 s) (cl3 c3 s) + Q.g3 (cl3 c1 s) (cl3 c2 s)

omit hμ hκ hK in
theorem G_nonneg (c1 c2 c3 : Fin 3) (s) : 0 ≤ Q.G c1 c2 c3 s := by unfold G g1 g2 g3; positivity

omit hμ hκ hK in
theorem measurable_G (c1 c2 c3 : Fin 3) : Measurable (Q.G c1 c2 c3) := by
  have ma : ∀ i, Measurable (Q.a i) := fun i => (Q.a i).continuous_of_finiteDimensional.measurable
  have mb : ∀ i, Measurable (Q.b i) := fun i => (Q.b i).continuous_of_finiteDimensional.measurable
  have mz : ∀ i, Measurable (Q.z i) := fun i => (Q.z i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  unfold G g1 g2 g3; fun_prop

theorem mom_G {c1 c2 c3 : Fin 3} (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) :
    ∫⁻ s, ENNReal.ofReal (Q.G c1 c2 c3 s) ∂nu3 μ κ ≤ ENNReal.ofReal ((16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I) := by
  have a := Q.mom_g1 hμ hκ hK h23
  have b := Q.mom_pair hμ hκ hK h13 Q.b Q.b2 (fun i k => Q.a i (Q.e k)) Q.ae
  have c := Q.mom_pair hμ hκ hK h12 Q.a Q.a2 (fun i k => Q.b i (Q.e k)) Q.be
  have ma : ∀ i, Measurable (Q.a i) := fun i => (Q.a i).continuous_of_finiteDimensional.measurable
  have mb : ∀ i, Measurable (Q.b i) := fun i => (Q.b i).continuous_of_finiteDimensional.measurable
  have mz : ∀ i, Measurable (Q.z i) := fun i => (Q.z i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  calc _ = ∫⁻ s, ENNReal.ofReal (Q.g1 (cl3 c2 s) (cl3 c3 s)) + ENNReal.ofReal (Q.g2 (cl3 c1 s) (cl3 c3 s)) + ENNReal.ofReal (Q.g3 (cl3 c1 s) (cl3 c2 s)) ∂nu3 μ κ :=
        lintegral_congr fun s => by
          unfold G
          rw [ENNReal.ofReal_add (by unfold g1 g2; positivity) (by unfold g3; positivity), ENNReal.ofReal_add (by unfold g1; positivity) (by unfold g2; positivity)]
    _ ≤ _ := by
        rw [lintegral_add_right _ (by unfold g3; fun_prop), lintegral_add_right _ (by unfold g2; fun_prop)]
        refine (add_le_add (add_le_add a b) c).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

omit hμ hκ hK in
/-- Increment of the trilinear form for one order of the colours. -/
theorem t_incr (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M) (c1 c2 c3 : Fin 3)
    (Y d : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) {n l : ℝ} (n0 : 0 ≤ n) (l0 : 0 ≤ l)
    (hn : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y ≤ n ^ 2)
    (hl : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) d ≤ l ^ 2) :
    |Q.t (cl3 c1 (Y + d)) (cl3 c2 (Y + d)) (cl3 c3 (Y + d)) - Q.t (cl3 c1 Y) (cl3 c2 Y) (cl3 c3 Y)|
      ≤ √(3 * K * Q.G c1 c2 c3 Y) * l + K * √M * (3 * n * l ^ 2 + l ^ 3) := by
  have col : ∀ c s (r : ℝ), Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ r → Nsq μ κ (cl3 c s) ≤ r := fun c s r h => by
    rw [Nsq_cl] at h
    exact (single_le_sum (f := fun c => Nsq μ κ (cl3 c s)) (fun c _ => Nsq_nonneg hμ hκ _) (mem_univ c)).trans h
  have sM := Real.sq_sqrt hM
  have N0 := fun x => Nsq_nonneg hμ hκ x
  have tri : ∀ x y v (p q r : ℝ), 0 ≤ p → 0 ≤ q → 0 ≤ r → Nsq μ κ x ≤ p ^ 2 → Nsq μ κ y ≤ q ^ 2 → Nsq μ κ v ≤ r ^ 2 →
      |Q.t x y v| ≤ K * √M * (p * q * r) := fun x y v p q r hp hq hr h1 h2 h3 => by
    refine abs_le_of_sq_le_sq ((Q.t_sq hμ hκ hK hM x y v).trans ?_) (by positivity)
    have : Nsq μ κ x * Nsq μ κ y * Nsq μ κ v ≤ p ^ 2 * q ^ 2 * r ^ 2 :=
      mul_le_mul (mul_le_mul h1 h2 (N0 _) (by positivity)) h3 (N0 _) (by positivity)
    calc _ ≤ K ^ 2 * M * (p ^ 2 * q ^ 2 * r ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, sM]; ring
  have g10 : 0 ≤ Q.g1 (cl3 c2 Y) (cl3 c3 Y) := by unfold g1; positivity
  have g20 : 0 ≤ Q.g2 (cl3 c1 Y) (cl3 c3 Y) := by unfold g2; positivity
  have g30 : 0 ≤ Q.g3 (cl3 c1 Y) (cl3 c2 Y) := by unfold g3; positivity
  have lin : |Q.t (cl3 c1 d) (cl3 c2 Y) (cl3 c3 Y) + Q.t (cl3 c1 Y) (cl3 c2 d) (cl3 c3 Y) + Q.t (cl3 c1 Y) (cl3 c2 Y) (cl3 c3 d)|
      ≤ √(3 * K * Q.G c1 c2 c3 Y) * l := by
    have G0 := Q.G_nonneg c1 c2 c3 Y
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := (Q.t1 (cl3 c1 d) (cl3 c2 Y) (cl3 c3 Y)).trans (mul_le_mul_of_nonneg_left (col c1 d _ hl) (by positivity))
    have h2 := (Q.t2 (cl3 c1 Y) (cl3 c2 d) (cl3 c3 Y)).trans (mul_le_mul_of_nonneg_left (col c2 d _ hl) (by positivity))
    have h3 := (Q.t3 (cl3 c1 Y) (cl3 c2 Y) (cl3 c3 d)).trans (mul_le_mul_of_nonneg_left (col c3 d _ hl) (by positivity))
    unfold G
    nlinarith [sq_nonneg (Q.t (cl3 c1 d) (cl3 c2 Y) (cl3 c3 Y) - Q.t (cl3 c1 Y) (cl3 c2 d) (cl3 c3 Y)),
      sq_nonneg (Q.t (cl3 c1 d) (cl3 c2 Y) (cl3 c3 Y) - Q.t (cl3 c1 Y) (cl3 c2 Y) (cl3 c3 d)),
      sq_nonneg (Q.t (cl3 c1 Y) (cl3 c2 d) (cl3 c3 Y) - Q.t (cl3 c1 Y) (cl3 c2 Y) (cl3 c3 d))]
  have q1 := tri (cl3 c1 d) (cl3 c2 d) (cl3 c3 Y) l l n l0 l0 n0 (col _ _ _ hl) (col _ _ _ hl) (col _ _ _ hn)
  have q2 := tri (cl3 c1 d) (cl3 c2 Y) (cl3 c3 d) l n l l0 n0 l0 (col _ _ _ hl) (col _ _ _ hn) (col _ _ _ hl)
  have q3 := tri (cl3 c1 Y) (cl3 c2 d) (cl3 c3 d) n l l n0 l0 l0 (col _ _ _ hn) (col _ _ _ hl) (col _ _ _ hl)
  have q4 := tri (cl3 c1 d) (cl3 c2 d) (cl3 c3 d) l l l l0 l0 l0 (col _ _ _ hl) (col _ _ _ hl) (col _ _ _ hl)
  rw [cl_add, cl_add, cl_add, Q.t_add]
  rw [abs_le] at *
  constructor <;> linarith [lin.1, lin.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]

end mom

/-- The cubic form: a determinant in the three colours. -/
def P (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ :=
  ∑ c : Fin 3, (Q.t (cl3 c s) (cl3 (c + 1) s) (cl3 (c + 2) s) - Q.t (cl3 c s) (cl3 (c + 2) s) (cl3 (c + 1) s))

theorem P_neg (s) : Q.P (-s) = -Q.P s := by
  have h : ∀ x y v, Q.t (-x) (-y) (-v) = -Q.t x y v := fun x y v => by
    unfold t; simp only [map_neg, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  unfold P
  simp only [cl_neg, h, ← sum_neg_distrib]
  exact sum_congr rfl fun c _ => by ring

/-- Sum of the random dual norms. -/
def GG (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ :=
  ∑ c : Fin 3, (Q.G c (c + 1) (c + 2) s + Q.G c (c + 2) (c + 1) s)

theorem GG_nonneg (s) : 0 ≤ Q.GG s := sum_nonneg fun _ _ => add_nonneg (Q.G_nonneg _ _ _ _) (Q.G_nonneg _ _ _ _)

theorem mom_GG (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (hK : 0 ≤ K) :
    ∫⁻ s, ENNReal.ofReal (Q.GG s) ∂nu3 μ κ ≤ ENNReal.ofReal (6 * (16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have m := Q.measurable_G
  calc _ = ∑ c : Fin 3, ∫⁻ s, (ENNReal.ofReal (Q.G c (c + 1) (c + 2) s) + ENNReal.ofReal (Q.G c (c + 2) (c + 1) s)) ∂nu3 μ κ := by
        have mm : ∀ c : Fin 3, Measurable fun s => ENNReal.ofReal (Q.G c (c + 1) (c + 2) s) + ENNReal.ofReal (Q.G c (c + 2) (c + 1) s) := fun c =>
          (m _ _ _).ennreal_ofReal.add (m _ _ _).ennreal_ofReal
        rw [← lintegral_finsetSum _ fun c _ => mm c]
        refine lintegral_congr fun s => ?_
        unfold GG
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ => add_nonneg (Q.G_nonneg _ _ _ _) (Q.G_nonneg _ _ _ _)]
        exact sum_congr rfl fun c _ => ENNReal.ofReal_add (Q.G_nonneg _ _ _ _) (Q.G_nonneg _ _ _ _)
    _ ≤ ∑ _c : Fin 3, (ENNReal.ofReal B + ENNReal.ofReal B) := sum_le_sum fun c _ => by
        rw [lintegral_add_left (m _ _ _).ennreal_ofReal, hB]
        have h : c ≠ c + 1 ∧ c ≠ c + 2 ∧ c + 1 ≠ c + 2 := by fin_cases c <;> decide
        exact add_le_add (Q.mom_G hμ hκ hK h.1 h.2.1 h.2.2) (Q.mom_G hμ hκ hK h.2.1 h.1 h.2.2.symm)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_add B0 B0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), hB]
        congr 1; push_cast; ring

/-- Increment of the cubic form. -/
theorem P_incr (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (Y d : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) {n l : ℝ} (n0 : 0 ≤ n) (l0 : 0 ≤ l)
    (hn : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y ≤ n ^ 2)
    (hl : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) d ≤ l ^ 2) :
    |Q.P (Y + d) - Q.P Y| ≤ 6 * (√(3 * K * Q.GG Y) * l + K * √M * (3 * n * l ^ 2 + l ^ 3)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = √(3 * K * Q.GG Y) * l + K * √M * (3 * n * l ^ 2 + l ^ 3) := ⟨_, rfl⟩
  have one : ∀ c : Fin 3, |Q.t (cl3 c (Y + d)) (cl3 (c + 1) (Y + d)) (cl3 (c + 2) (Y + d)) - Q.t (cl3 c Y) (cl3 (c + 1) Y) (cl3 (c + 2) Y)| ≤ R
      ∧ |Q.t (cl3 c (Y + d)) (cl3 (c + 2) (Y + d)) (cl3 (c + 1) (Y + d)) - Q.t (cl3 c Y) (cl3 (c + 2) Y) (cl3 (c + 1) Y)| ≤ R := fun c => by
    have s := single_le_sum (f := fun c : Fin 3 => Q.G c (c + 1) (c + 2) Y + Q.G c (c + 2) (c + 1) Y)
      (fun _ _ => add_nonneg (Q.G_nonneg _ _ _ _) (Q.G_nonneg _ _ _ _)) (mem_univ c)
    have g1 : Q.G c (c + 1) (c + 2) Y ≤ Q.GG Y := by unfold GG; linarith [Q.G_nonneg c (c + 2) (c + 1) Y]
    have g2 : Q.G c (c + 2) (c + 1) Y ≤ Q.GG Y := by unfold GG; linarith [Q.G_nonneg c (c + 1) (c + 2) Y]
    rw [hR]
    exact ⟨(Q.t_incr hμ hκ hK hM c (c + 1) (c + 2) Y d n0 l0 hn hl).trans (by gcongr),
      (Q.t_incr hμ hκ hK hM c (c + 2) (c + 1) Y d n0 l0 hn hl).trans (by gcongr)⟩
  rw [← hR]
  have a := one 0; have b := one 1; have c := one 2
  unfold P
  simp only [Fin.sum_univ_three, abs_le] at *
  constructor <;> linarith [a.1.1, a.1.2, a.2.1, a.2.2, b.1.1, b.1.2, b.2.1, b.2.2, c.1.1, c.1.2, c.2.1, c.2.2]

end Cub

end P4
