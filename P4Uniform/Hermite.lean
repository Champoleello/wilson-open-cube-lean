import P4Uniform.MehlerForm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# States with at most two quanta in each mode

Products of the first three Hermite functions: orthonormality, action of the Mehler kernel and overlaps with
coherent states and with a Gaussian multiplier.
-/

open MeasureTheory Finset

namespace P4

/-! ### One dimension -/

theorem Gs_pow_int {s : ℝ} (hs : 0 < s) (n : ℕ) : Integrable fun x => Gs 0 s x * x ^ n := by
  have := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * s)) (by positivity) (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)).const_mul (√(2 * Real.pi * s))⁻¹
  refine this.congr (.of_forall fun x => ?_)
  simp only [Real.rpow_natCast, Gs, sub_zero]
  rw [show -(1 / (2 * s)) * x ^ 2 = -x ^ 2 / (2 * s) by ring]; ring

/-- Integration by parts. -/
theorem Gs_step {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∫ x, Gs 0 s x * x ^ (n + 2) = s * (n + 1) * ∫ x, Gs 0 s x * x ^ n := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => Gs 0 s x * x ^ (n + 1))
      ((n + 1) * (Gs 0 s x * x ^ n) - s⁻¹ * (Gs 0 s x * x ^ (n + 2))) x := by
    intro x
    have a : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * s)) (-(2 * x) / (2 * s)) x := by
      have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * s)
      exact this.congr_deriv (by simp)
    have b := (a.exp.const_mul (√(2 * Real.pi * s))⁻¹).mul (hasDerivAt_pow (n + 1) x)
    refine b.congr_deriv ?_
    simp only [Gs, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have i := Gs_pow_int hs
  have z := integral_eq_zero_of_hasDerivAt_of_integrable d
    (((i n).const_mul _).sub ((i (n + 2)).const_mul _)) (i (n + 1))
  rw [integral_sub ((i n).const_mul _) ((i (n + 2)).const_mul _), integral_const_mul, integral_const_mul] at z
  have : ∫ x, Gs 0 s x * x ^ (n + 2) = s * (s⁻¹ * ∫ x, Gs 0 s x * x ^ (n + 2)) := by
    rw [mul_inv_cancel_left₀ hs.ne']
  rw [this]; linear_combination -s * z

/-- The first three normalized Hermite polynomials. -/
noncomputable def ph : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | _, y => (y ^ 2 - 1) / √2

theorem ph_cont (n : ℕ) : Continuous (ph n) := by
  rcases n with _ | _ | n
  · exact continuous_const
  · exact continuous_id
  · change Continuous fun y : ℝ => (y ^ 2 - 1) / √2; fun_prop

/-- One-dimensional states. -/
noncomputable def H1 (r : ℝ) (n : ℕ) (x : ℝ) : ℝ := ph n (qq r * x) * E1 r 0 x

section one
variable {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
include h0 h1

omit h0 h1 in
theorem sq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem H1_orth {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) :
    ∫ x, H1 r a x * H1 r b x = if a = b then 1 else 0 := by
  have hq := qq_pos h0 h1
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / qq r ^ 2 := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have qs : qq r ^ 2 * s = 1 := by rw [hs]; field_simp
  have i := Gs_pow_int s0
  have m0 : ∫ x, Gs 0 s x * x ^ 0 = 1 := by simpa using (Gs_int 0 s0).2
  have m1 : ∫ x, Gs 0 s x * x ^ 1 = 0 := by
    have := (Gs_moments 0 s0 0 1 0).2; simpa using this
  have m2 := Gs_step s0 0
  have m3 := Gs_step s0 1
  have m4 := Gs_step s0 2
  rw [m0] at m2; rw [m1] at m3
  norm_num at m2 m3 m4
  rw [m2] at m4
  have gen : ∀ c0 c1 c2 c3 c4 : ℝ, ∫ x, Gs 0 s x * (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
      = c0 + c2 * s + c4 * (s * 3 * s) := by
    intro c0 c1 c2 c3 c4
    have e : ∀ x, Gs 0 s x * (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
        = ∑ k ∈ range 5, (![c0, c1, c2, c3, c4] : Fin 5 → ℝ) (Fin.ofNat 5 k) * (Gs 0 s x * x ^ k) := by
      intro x; simp [sum_range_succ, Fin.ofNat]; ring
    simp only [e]
    rw [integral_finsetSum _ fun k _ => (i k).const_mul _]
    simp only [integral_const_mul, sum_range_succ, range_zero, sum_empty, m0, m1, m2, m3, m4]
    simp [Fin.ofNat]
  have E : ∀ x, H1 r a x * H1 r b x = Gs 0 s x * (ph a (qq r * x) * ph b (qq r * x)) := by
    intro x
    have := E1_mul h0 h1 0 0 x
    rw [mul_zero, Real.exp_zero, one_mul, add_zero, _root_.zero_div, ← hs] at this
    unfold H1; rw [← this]; ring
  simp only [E]
  have r2 : √2 ≠ 0 := by positivity
  have t2 := sq2
  interval_cases a <;> interval_cases b <;> simp only [ph]
  · have := gen 1 0 0 0 0; simpa using this
  · have := gen 0 (qq r) 0 0 0; simpa using this
  · have := gen (-(1 / √2)) 0 (qq r ^ 2 / √2) 0 0
    rw [show -(1 / √2) + qq r ^ 2 / √2 * s + 0 * (s * 3 * s) = 0 by
      rw [div_mul_eq_mul_div, qs]; ring] at this
    rw [if_neg (by norm_num)]
    refine Eq.trans ?_ this
    exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  · have := gen 0 (qq r) 0 0 0; simpa using this
  · have := gen 0 0 (qq r ^ 2) 0 0
    rw [show (0 : ℝ) + qq r ^ 2 * s + 0 * (s * 3 * s) = 1 by rw [qs]; ring] at this
    simp only [if_true]
    refine Eq.trans ?_ this
    exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  · have := gen 0 (-(qq r / √2)) 0 (qq r ^ 3 / √2) 0
    rw [if_neg (by norm_num)]
    refine Eq.trans ?_ (this.trans (by ring))
    exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  · have := gen (-(1 / √2)) 0 (qq r ^ 2 / √2) 0 0
    rw [show -(1 / √2) + qq r ^ 2 / √2 * s + 0 * (s * 3 * s) = 0 by
      rw [div_mul_eq_mul_div, qs]; ring] at this
    rw [if_neg (by norm_num)]
    refine Eq.trans ?_ this
    exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  · have := gen 0 (-(qq r / √2)) 0 (qq r ^ 3 / √2) 0
    rw [if_neg (by norm_num)]
    refine Eq.trans ?_ (this.trans (by ring))
    exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)
  · have := gen (1 / 2) 0 (-qq r ^ 2) 0 (qq r ^ 4 / 2)
    rw [show 1 / 2 + -qq r ^ 2 * s + qq r ^ 4 / 2 * (s * 3 * s) = 1 by
      linear_combination (3 / 2 * (qq r ^ 2 * s) + 1 / 2) * qs] at this
    simp only [if_true]
    refine Eq.trans ?_ this
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [div_mul_div_comm, t2]; ring

/-- Action of the kernel. -/
theorem k1_H1 {n : ℕ} (hn : n ≤ 2) (x : ℝ) : ∫ y, k1 r x y * H1 r n y = √r * r ^ n * H1 r n x := by
  have e : ∀ y, k1 r x y * E1 r 0 y = √r * E1 r 0 x * Gs (r * x) r y := fun y => by
    have := k1_E1 h0 h1 0 x y; simpa using this
  interval_cases n
  · have := int_k1_E1 h0 h1 0 x
    simpa [H1, ph] using this
  · have e2 : ∀ y, k1 r x y * H1 r 1 y = √r * E1 r 0 x * (Gs (r * x) r y * (0 + qq r * y + 0 * y ^ 2)) := by
      intro y; simp only [H1, ph]; linear_combination (qq r * y) * e y
    simp only [e2]
    rw [integral_const_mul, (Gs_moments _ h0 _ _ _).2]
    simp only [H1, ph]; ring
  · have := int_k1_h1 h0 h1 x
    have e2 : ∀ y, k1 r x y * H1 r 2 y = (√2)⁻¹ * (k1 r x y * ((qq r ^ 2 * y ^ 2 - 1) * E1 r 0 y)) := by
      intro y; simp only [H1, ph]; ring
    simp only [e2]
    rw [integral_const_mul, this]
    simp only [H1, ph]; ring

/-- Coefficients against coherent states. -/
theorem H1_E1 {n : ℕ} (hn : n ≤ 2) (v : ℝ) :
    ∫ x, H1 r n x * E1 r v x = (if n = 2 then (√2)⁻¹ else 1) * v ^ n := by
  have hq := qq_pos h0 h1
  have s0 : 0 < 1 / qq r ^ 2 := by positivity
  have e : ∀ x, E1 r 0 x * E1 r v x = Gs (v / qq r) (1 / qq r ^ 2) x := fun x => by
    have := E1_mul h0 h1 0 v x; simpa using this
  interval_cases n
  · have := (int_E1_mul h0 h1 0 v).2
    simpa [H1, ph] using this
  · have := int_l1 h0 h1 v
    simpa [H1, ph] using this
  · have e2 : ∀ x, H1 r 2 x * E1 r v x = Gs (v / qq r) (1 / qq r ^ 2) x
        * (-(√2)⁻¹ + 0 * x + (√2)⁻¹ * qq r ^ 2 * x ^ 2) := fun x => by
      rw [← e]; simp only [H1, ph]; ring
    simp only [e2]
    rw [(Gs_moments _ s0 _ _ _).2]; simp only [if_true]
    field_simp; ring

/-- The Gaussian multiplier `e^{-y²/2}`. -/
theorem H1_mult {n : ℕ} (hn : n ≤ 2) :
    ∫ x, H1 r n x * (Real.exp (-(qq r * x) ^ 2 / 2) * E1 r 0 x)
      = (√2)⁻¹ * (if n = 0 then 1 else if n = 1 then 0 else -(1 / 2) * (√2)⁻¹) := by
  have hq := qq_pos h0 h1
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / (2 * qq r ^ 2) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have e : ∀ x, E1 r 0 x * (Real.exp (-(qq r * x) ^ 2 / 2) * E1 r 0 x) = (√2)⁻¹ * Gs 0 s x := by
    intro x
    have a := E1_mul h0 h1 0 0 x
    rw [mul_zero, Real.exp_zero, one_mul, add_zero, _root_.zero_div] at a
    rw [mul_left_comm, a]
    unfold Gs
    have b : √(2 * Real.pi * s) = √(2 * Real.pi * (1 / qq r ^ 2)) * (√2)⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), hs]; congr 1; field_simp
    rw [b, mul_inv, inv_inv, mul_left_comm, ← Real.exp_add]
    have c : -(qq r * x) ^ 2 / 2 + -(x - 0) ^ 2 / (2 * (1 / qq r ^ 2)) = -(x - 0) ^ 2 / (2 * s) := by
      rw [hs]; field_simp; ring
    rw [c]
    have : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)
    linear_combination -((√(2 * Real.pi * (1 / qq r ^ 2)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * s))) * this
  have g : ∀ a b c : ℝ, ∫ x, (√2)⁻¹ * (Gs 0 s x * (a + b * x + c * x ^ 2)) = (√2)⁻¹ * (a + c * s) := by
    intro a b c
    rw [integral_const_mul, (Gs_moments 0 s0 a b c).2]; ring
  interval_cases n
  · simp only [if_true]
    refine Eq.trans ?_ ((g 1 0 0).trans (by ring))
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [H1, ph]; linear_combination e x
  · rw [if_neg (by norm_num)]; simp only [if_true]
    refine Eq.trans ?_ ((g 0 (qq r) 0).trans (by ring))
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [H1, ph]; linear_combination (qq r * x) * e x
  · have : -(√2)⁻¹ + (√2)⁻¹ * qq r ^ 2 * s = -(1 / 2) * (√2)⁻¹ := by rw [hs]; field_simp; ring
    rw [if_neg (by norm_num), if_neg (by norm_num), ← this]
    refine Eq.trans ?_ (g (-(√2)⁻¹) 0 ((√2)⁻¹ * qq r ^ 2))
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [H1, ph]; linear_combination ((qq r * x) ^ 2 - 1) / √2 * e x

end one

/-! ### Products -/

variable {J : Type*} [Fintype J]

/-- Product states. -/
noncomputable def HJJ (r : J → ℝ) (α : J → ℕ) : (J → ℝ) → ℝ := PJ fun j => H1 (r j) (α j)

theorem HJJ_eq (r : J → ℝ) (α : J → ℕ) (x : J → ℝ) :
    HJJ r α x = (∏ j, ph (α j) (qq (r j) * x j)) * EJ r 0 x := by
  unfold HJJ PJ H1 EJ PJ; rw [prod_mul_distrib]; rfl

theorem continuous_HJJ (r : J → ℝ) (α : J → ℕ) : Continuous (HJJ r α) := by
  have : HJJ r α = fun x => (∏ j, ph (α j) (qq (r j) * x j)) * EJ r 0 x := funext (HJJ_eq r α)
  rw [this]
  exact (continuous_finsetProd _ fun j _ => (ph_cont _).comp (by fun_prop)).mul (continuous_EJ r 0)

section many
variable {r : J → ℝ} (h0 : ∀ j, 0 < r j) (h1 : ∀ j, r j < 1)
include h0 h1

theorem HJJ_orth {α β : J → ℕ} (ha : ∀ j, α j ≤ 2) (hb : ∀ j, β j ≤ 2) [Decidable (α = β)] :
    ∫ x, HJJ r α x * HJJ r β x = if α = β then 1 else 0 := by
  unfold HJJ
  rw [int_PJ_mul]
  simp only [fun j => H1_orth (h0 j) (h1 j) (ha j) (hb j)]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem memLp_HJJ {α : J → ℕ} (ha : ∀ j, α j ≤ 2) : MemLp (HJJ r α) 2 := by
  classical
  rw [memLp_two_iff_integrable_sq (continuous_HJJ r α).aestronglyMeasurable]
  by_contra h
  have a := HJJ_orth h0 h1 ha ha
  rw [if_pos rfl] at a
  have b := integral_undef h
  simp only [sq] at b
  rw [a] at b; exact one_ne_zero b

theorem kJ_HJJ {α : J → ℕ} (ha : ∀ j, α j ≤ 2) (x : J → ℝ) :
    ∫ y, kJ r x y * HJJ r α y = ((∏ j, √(r j)) * ∏ j, r j ^ α j) * HJJ r α x := by
  unfold HJJ
  rw [← prod_mul_distrib]
  exact int_kJ (fun j x => k1_H1 (h0 j) (h1 j) (ha j) x) x

theorem HJJ_EJ {α : J → ℕ} (ha : ∀ j, α j ≤ 2) (v : J → ℝ) :
    ∫ x, HJJ r α x * EJ r v x = ∏ j, (if α j = 2 then (√2)⁻¹ else 1) * v j ^ α j := by
  unfold HJJ EJ
  rw [int_PJ_mul]
  exact prod_congr rfl fun j _ => H1_E1 (h0 j) (h1 j) (ha j) _

end many

/-! ### Two quanta -/

variable [DecidableEq J]

/-- Occupation numbers of `a` and `b`. -/
def two (a b : J) (j : J) : ℕ := (if j = a then 1 else 0) + if j = b then 1 else 0

omit [Fintype J] in
theorem two_le (a b j : J) : two a b j ≤ 2 := by unfold two; split_ifs <;> norm_num

theorem prod_two (a b : J) (F : J → ℕ → ℝ) (hF : ∀ j, F j 0 = 1) :
    ∏ j, F j (two a b j) = if a = b then F a 2 else F a 1 * F b 1 := by
  split_ifs with h
  · subst h
    rw [prod_eq_single a (fun j _ hj => by simp [two, hj, hF]) (by simp)]
    simp [two]
  · rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase (univ.erase a) _
      (mem_erase.2 ⟨Ne.symm h, mem_univ b⟩), prod_eq_one, mul_one]
    · simp [two, h, Ne.symm h]
    · intro j hj
      simp only [mem_erase, mem_univ, and_true] at hj
      simp [two, hj.1, hj.2, hF]

omit [Fintype J] in
theorem two_inj {a b a' b' : J} (h : two a b = two a' b') : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have h1 := congrFun h a
  have h2 := congrFun h b
  have h3 := congrFun h a'
  have h4 := congrFun h b'
  simp only [two] at h1 h2 h3 h4
  by_cases e1 : a = a' <;> by_cases e2 : b = b' <;> by_cases e3 : a = b' <;> by_cases e4 : b = a' <;>
    by_cases e5 : a = b <;> by_cases e6 : a' = b' <;> simp_all [eq_comm]

/-- The two-quantum state as a polynomial. -/
theorem HJJ_two (r : J → ℝ) (a b : J) (x : J → ℝ) : HJJ r (two a b) x
    = (if a = b then ((qq (r a) * x a) ^ 2 - 1) / √2 else (qq (r a) * x a) * (qq (r b) * x b)) * EJ r 0 x := by
  rw [HJJ_eq, prod_two a b (fun j n => ph n (qq (r j) * x j)) fun _ => rfl]
  split_ifs <;> rfl

end P4
