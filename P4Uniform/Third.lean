import P4Uniform.Hermite
import P4Uniform.Second

/-!
# The Gaussian form beyond two quanta

A bound of the product Mehler form with the vacuum, one-quantum and two-quantum terms split off, and its
version on functions invariant under conjugation, where the lowest three modes carry six singlets.
-/

open MeasureTheory Finset Quaternion

namespace P4

section abstract_
variable {J : Type*} [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

theorem third_level (B : H →L[ℝ] H →L[ℝ] ℝ) (e : (J → ℝ) → H) {L : ℝ} {r : J → ℝ}
    (hd : Dense (Submodule.span ℝ (Set.range e) : Set H)) (hL : 0 ≤ L) {ρ : ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) (hρ : ∀ i j k, r i * r j * r k ≤ ρ)
    (he : ∀ u v, ⟪e u, e v⟫ = Real.exp (∑ j, u j * v j))
    (hB : ∀ u v, B (e u) (e v) = L * Real.exp (∑ j, r j * (u j * v j)))
    (l : J → H) (hl : ∀ j v, ⟪l j, e v⟫ = v j) (q : J → J → H) (hq : ∀ a b v, ⟪q a b, e v⟫ = v a * v b)
    (f : H) : B f f ≤ L * (ρ * ⟪f, f⟫ + (1 - ρ) * ⟪e 0, f⟫ ^ 2 + ∑ j, (r j - ρ) * ⟪l j, f⟫ ^ 2
      + 1 / 2 * ∑ a, ∑ b, (r a * r b - ρ) * ⟪q a b, f⟫ ^ 2) := by
  have hQ : Continuous fun f => L * (ρ * ⟪f, f⟫ + (1 - ρ) * ⟪e 0, f⟫ ^ 2 + ∑ j, (r j - ρ) * ⟪l j, f⟫ ^ 2
      + 1 / 2 * ∑ a, ∑ b, (r a * r b - ρ) * ⟪q a b, f⟫ ^ 2) - B f f := by fun_prop
  refine sub_nonneg.1 (dense_nonneg e hd hQ (fun s c => ?_) f)
  have q0 : ⟪e 0, ∑ a ∈ s, c a • e a⟫ ^ 2 = ∑ a ∈ s, ∑ b ∈ s, c a * c b := by
    simp only [inner_sum, real_inner_smul_right, he, Pi.zero_apply, zero_mul, sum_const_zero,
      Real.exp_zero, mul_one]
    rw [sq, sum_mul_sum]
  have q1 : ∀ j, ⟪l j, ∑ a ∈ s, c a • e a⟫ ^ 2 = ∑ a ∈ s, ∑ b ∈ s, c a * c b * (a j * b j) := by
    intro j
    simp only [inner_sum, real_inner_smul_right, hl]
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have q2 : ∑ j, (r j - ρ) * ⟪l j, ∑ a ∈ s, c a • e a⟫ ^ 2
      = ∑ a ∈ s, ∑ b ∈ s, c a * c b * (∑ j, r j * (a j * b j) - ρ * ∑ j, a j * b j) := by
    simp only [q1, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have q5 : ∑ i, ∑ j, (r i * r j - ρ) * ⟪q i j, ∑ a ∈ s, c a • e a⟫ ^ 2
      = ∑ a ∈ s, ∑ b ∈ s, c a * c b * ((∑ j, r j * (a j * b j)) ^ 2 - ρ * (∑ j, a j * b j) ^ 2) := by
    have t : ∀ i j, ⟪q i j, ∑ a ∈ s, c a • e a⟫ ^ 2
        = ∑ a ∈ s, ∑ b ∈ s, c a * c b * ((a i * a j) * (b i * b j)) := by
      intro i j
      simp only [inner_sum, real_inner_smul_right, hq]
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    have u : ∀ a b : J → ℝ, (∑ j, r j * (a j * b j)) ^ 2 - ρ * (∑ j, a j * b j) ^ 2
        = ∑ i, ∑ j, (r i * r j - ρ) * ((a i * a j) * (b i * b j)) := by
      intro a b
      rw [sq, sq, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp only [t, u, mul_sum]
    calc _ = ∑ i, ∑ a ∈ s, ∑ b ∈ s, ∑ j, (r i * r j - ρ) * (c a * c b * (a i * a j * (b i * b j))) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have q3 : ⟪∑ a ∈ s, c a • e a, ∑ a ∈ s, c a • e a⟫
      = ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, a j * b j) := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, he]
    exact sum_comm.trans <| sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have q4 : B (∑ a ∈ s, c a • e a) (∑ a ∈ s, c a • e a)
      = L * ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, r j * (a j * b j)) := by
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hB, mul_sum]
    exact sum_comm.trans <| sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [q0, q2, q3, q4, q5, ← mul_sub]
  refine mul_nonneg hL ?_
  have e1 : ρ * (∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, a j * b j))
      + (1 - ρ) * (∑ a ∈ s, ∑ b ∈ s, c a * c b)
      + ∑ a ∈ s, ∑ b ∈ s, c a * c b * (∑ j, r j * (a j * b j) - ρ * ∑ j, a j * b j)
      + 1 / 2 * ∑ a ∈ s, ∑ b ∈ s, c a * c b * ((∑ j, r j * (a j * b j)) ^ 2 - ρ * (∑ j, a j * b j) ^ 2)
      - ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (∑ j, r j * (a j * b j))
      = ∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (Real.exp (∑ j, a j * b j) - 1 - ∑ j, a j * b j
            - (∑ j, a j * b j) ^ 2 / 2)
        - (Real.exp (∑ j, r j * (a j * b j)) - 1 - ∑ j, r j * (a j * b j)
            - (∑ j, r j * (a j * b j)) ^ 2 / 2)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  rw [e1]
  have tail : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ (n + 3) / (n + 3).factorial)
      (Real.exp x - 1 - x - x ^ 2 / 2) := by
    intro x
    have := (hasSum_nat_add_iff' 3).2 (exp_hasSum x)
    have g : Real.exp x - ∑ i ∈ range 3, x ^ i / (i.factorial : ℝ) = Real.exp x - 1 - x - x ^ 2 / 2 := by
      simp [sum_range_succ, Nat.factorial]; ring
    rwa [g] at this
  have hs : HasSum (fun n : ℕ => ∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (∑ j, a j * b j) ^ (n + 3)
      - (∑ j, r j * (a j * b j)) ^ (n + 3)) / (n + 3).factorial)
      (∑ a ∈ s, ∑ b ∈ s, c a * c b * (ρ * (Real.exp (∑ j, a j * b j) - 1 - ∑ j, a j * b j
            - (∑ j, a j * b j) ^ 2 / 2)
        - (Real.exp (∑ j, r j * (a j * b j)) - 1 - ∑ j, r j * (a j * b j)
            - (∑ j, r j * (a j * b j)) ^ 2 / 2))) := by
    refine hasSum_sum fun a _ => hasSum_sum fun b _ => ?_
    refine ((((tail _).mul_left ρ).sub (tail _)).mul_left (c a * c b)).congr_fun fun n => ?_
    ring
  refine hs.nonneg fun n => ?_
  simp only [← sum_div]
  refine div_nonneg (order_nonneg s c (fun a => a) r ρ (n + 3) fun p => ?_) (by positivity)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc, ← mul_assoc]
  calc _ ≤ r (p 0) * r (p (Fin.succ 0)) * r (p (Fin.succ (Fin.succ 0))) * 1 :=
        mul_le_mul_of_nonneg_left (prod_le_one (fun i _ => hr0 _) fun i _ => hr1 _)
          (mul_nonneg (mul_nonneg (hr0 _) (hr0 _)) (hr0 _))
    _ ≤ ρ := by rw [mul_one]; exact hρ _ _ _

end abstract_

/-- Normalization of the two-quantum state. -/
noncomputable def kap {J : Type*} [DecidableEq J] (a b : J) : ℝ := if a = b then √2 else 1

/-- The bound for the product form. -/
theorem BJ_third {J : Type*} [Fintype J] [DecidableEq J] {r : J → ℝ} (h0 : ∀ j, 0 < r j) (h1 : ∀ j, r j < 1)
    {ρ : ℝ} (hρ : ∀ i j k, r i * r j * r k ≤ ρ) {f : (J → ℝ) → ℝ} (hf : MemLp f 2) :
    BJ r f f ≤ (∏ j, √(r j)) * (ρ * (∫ x, f x ^ 2) + (1 - ρ) * (∫ x, EJ r 0 x * f x) ^ 2
      + ∑ j, (r j - ρ) * (∫ x, qq (r j) * x j * EJ r 0 x * f x) ^ 2
      + 1 / 2 * ∑ a, ∑ b, (r a * r b - ρ) * (kap a b * ∫ x, HJJ r (two a b) x * f x) ^ 2) := by
  obtain ⟨B, hB⟩ := exists_BL (r := r) h0
  have eB : ∀ {f g : (J → ℝ) → ℝ} (hf : MemLp f 2) (hg : MemLp g 2), B (hf.toLp f) (hg.toLp g) = BJ r f g :=
    fun hf hg => (hB _ _).trans (BJ_congr hf.coeFn_toLp hg.coeFn_toLp)
  have M := fun a b => memLp_HJJ h0 h1 (α := two a b) (two_le a b)
  have := third_level B (fun u => (memLp_EJ h0 h1 u).toLp (EJ r u)) (L := ∏ j, √(r j)) (r := r)
    (dense_EJ h0 h1) (prod_nonneg fun _ _ => Real.sqrt_nonneg _) (fun j => (h0 j).le) (fun j => (h1 j).le) hρ
    (fun u v => by rw [inner_HJ]; exact (int_EJ h0 h1 u v).2)
    (fun u v => by rw [eB]; exact BJ_EJ h0 h1 u v)
    (fun j => (memLp_lJ h0 h1 j).toLp _) (fun j v => by rw [inner_HJ]; exact int_lJ h0 h1 j v)
    (fun a b => kap a b • (M a b).toLp _) (fun a b v => by
      rw [real_inner_smul_left, inner_HJ, HJJ_EJ h0 h1 (two_le a b),
        prod_two a b (fun j n => (if n = 2 then (√2)⁻¹ else 1) * v j ^ n) fun j => by simp]
      unfold kap
      rcases eq_or_ne a b with h | h
      · subst h; rw [if_pos rfl, if_pos rfl, if_pos rfl, ← mul_assoc,
          mul_inv_cancel₀ (by positivity)]; ring
      · rw [if_neg h, if_neg h, if_neg (by norm_num)]; ring)
    (hf.toLp f)
  simp only [eB, inner_HJ, real_inner_smul_left] at this
  simpa only [sq] using this

/-- Rows of the kernel are square integrable. -/
theorem memLp_kJ {J : Type*} [Fintype J] {r : J → ℝ} (h0 : ∀ j, 0 < r j) (x : J → ℝ) :
    MemLp (fun y => kJ r x y) 2 := by
  have hk : Continuous fun y => kJ r x y := by unfold kJ k1; fun_prop
  rw [memLp_two_iff_integrable_sq hk.aestronglyMeasurable]
  have g : Integrable (fun y : J → ℝ => ∏ j, Gs (x j) 1 (y j) * (√(2 * Real.pi))⁻¹) :=
    Integrable.fintype_prod (f := fun j t => Gs (x j) 1 t * (√(2 * Real.pi))⁻¹) fun j =>
      (Gs_int _ one_pos).1.mul_const _
  refine g.mono' (hk.pow 2).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  unfold kJ
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun j _ => mul_nonneg (k1_nonneg _ _ _) (k1_nonneg _ _ _)) fun j _ => ?_
  refine mul_le_mul (k1_le (h0 j) _ _) ((k1_le (h0 j) _ _).trans ?_) (k1_nonneg _ _ _) (Gs_nonneg _ _ _)
  unfold Gs
  rw [mul_one, mul_one]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := sq_nonneg (y j - x j); linarith

/-! ### Rotations of the colours -/

variable {m : ℕ}

theorem exists_keep (c : Fin 3) : ∃ a : SU2, ∀ (x : XX m) i c', adv a x (i, c')
    = (if c' = c then 1 else -1) * x (i, c') := by
  fin_cases c
  · refine ⟨⟨⟨0, 1, 0, 0⟩, mem_sphere_of _ (by norm_num)⟩, fun x i c' => ?_⟩
    change Ad _ (fun c => x (i, c)) c' = _
    fin_cases c' <;> simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨⟨⟨0, 0, 1, 0⟩, mem_sphere_of _ (by norm_num)⟩, fun x i c' => ?_⟩
    change Ad _ (fun c => x (i, c)) c' = _
    fin_cases c' <;> simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨⟨⟨0, 0, 0, 1⟩, mem_sphere_of _ (by norm_num)⟩, fun x i c' => ?_⟩
    change Ad _ (fun c => x (i, c)) c' = _
    fin_cases c' <;> simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem exists_cyc : ∃ a : SU2, ∀ (x : XX m) i c, adv a x (i, c) = x (i, c + 1) := by
  refine ⟨⟨⟨1 / 2, -(1 / 2), -(1 / 2), -(1 / 2)⟩, mem_sphere_of _ (by norm_num)⟩, fun x i c => ?_⟩
  change Ad _ (fun c => x (i, c)) c = _
  fin_cases c <;> simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Conjugation preserves scalar products of colour vectors. -/
theorem adv_dot (a : SU2) (x : XX m) (i j : Chord m) :
    ∑ c, adv a x (i, c) * adv a x (j, c) = ∑ c, x (i, c) * x (j, c) := by
  have h1 := Ad_inner a fun c => x (i, c) + x (j, c)
  have h2 := adv_sq a x i
  have h3 := adv_sq a x j
  have e : ∀ c, Ad a (fun c => x (i, c) + x (j, c)) c = adv a x (i, c) + adv a x (j, c) := fun c => by
    change _ = Ad a (fun c => x (i, c)) c + Ad a (fun c => x (j, c)) c
    simp only [Ad_apply, mul_add, sum_add_distrib]
  simp only [e, add_sq, sum_add_distrib, h2, h3] at h1
  have e2 : ∀ u v : Fin 3 → ℝ, ∑ c, 2 * u c * v c = 2 * ∑ c, u c * v c := fun u v => by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e2, e2] at h1; linarith

/-! ### Six singlets -/

/-- Pairs of low modes. -/
abbrev PP3 := {p : Fin 3 × Fin 3 // p.1 ≤ p.2}

theorem card_PP3 : Fintype.card PP3 = 6 := by decide

section low
variable (μ : Chord m → ℝ) (i : Fin 3 → Chord m)

/-- The two-quantum singlets of the low modes. -/
noncomputable def W3 (p : PP3) (x : XX m) : ℝ :=
  (√3)⁻¹ * ∑ c, HJJ (rJ μ) (two (i p.1.1, c) (i p.1.2, c)) x

theorem continuous_W3 (p : PP3) : Continuous (W3 μ i p) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_HJJ _ _)

theorem W3_inv (p : PP3) : Inv (W3 μ i p) := by
  obtain ⟨⟨k, k'⟩, hp⟩ := p
  intro a x
  unfold W3
  congr 1
  simp only [HJJ_two, EJ0_inv μ a x, ← sum_mul]
  congr 1
  by_cases h : i k = i k'
  · simp only [h, if_true, rJ, mul_pow, sub_div, sum_sub_distrib, ← sum_div, ← mul_sum, adv_sq]
  · have hn : ∀ c : Fin 3, ¬ ((i k, c) = (i k', c)) := fun c h' => h (Prod.ext_iff.1 h').1
    simp only [hn, if_false, rJ]
    have e : ∀ y : XX m, ∑ c, qq (rr (μ (i k))) * y (i k, c) * (qq (rr (μ (i k'))) * y (i k', c))
        = qq (rr (μ (i k))) * qq (rr (μ (i k'))) * ∑ c, y (i k, c) * y (i k', c) := fun y => by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e, e, adv_dot]

variable (hμ : ∀ i, 0 < μ i) (hi : Function.Injective i)
include hμ

theorem memLp_two (a b : Chord m × Fin 3) : MemLp (HJJ (rJ μ) (two a b)) 2 :=
  memLp_HJJ (rJ_pos μ) (rJ_lt μ hμ) (two_le a b)

theorem memLp_W3 (p : PP3) : MemLp (W3 μ i p) 2 := by
  have := (memLp_finsetSum univ fun c _ => memLp_two μ hμ (i p.1.1, c) (i p.1.2, c)).const_mul (√3)⁻¹
  exact this

/-- Integrals against a singlet. -/
theorem int_W3 (p : PP3) {f : XX m → ℝ} (hf : MemLp f 2) : ∫ x, W3 μ i p x * f x
    = (√3)⁻¹ * ∑ c, ∫ x, HJJ (rJ μ) (two (i p.1.1, c) (i p.1.2, c)) x * f x := by
  have e : ∀ x, W3 μ i p x * f x
      = (√3)⁻¹ * ∑ c, HJJ (rJ μ) (two (i p.1.1, c) (i p.1.2, c)) x * f x := fun x => by
    unfold W3; rw [mul_assoc, sum_mul]
  simp only [e]
  rw [integral_const_mul, integral_finsetSum]
  exact fun c _ => (memLp_two μ hμ _ _).integrable_mul hf

include hi in
theorem W3_orth (p p' : PP3) : ∫ x, W3 μ i p x * W3 μ i p' x = if p = p' then 1 else 0 := by
  classical
  have h3 : (√3)⁻¹ * (√3)⁻¹ = (3 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [int_W3 μ i hμ p (memLp_W3 μ i hμ p')]
  have e : ∀ c, ∫ x, HJJ (rJ μ) (two (i p.1.1, c) (i p.1.2, c)) x * W3 μ i p' x
      = (√3)⁻¹ * if p = p' then 1 else 0 := by
    intro c
    simp only [mul_comm (HJJ _ _ _)]
    rw [int_W3 μ i hμ p' (memLp_two μ hμ _ _)]
    congr 1
    simp only [HJJ_orth (rJ_pos μ) (rJ_lt μ hμ) (two_le _ _) (two_le _ _)]
    split_ifs with h
    · subst h
      rw [sum_eq_single c (fun c' _ hc => if_neg fun h => hc ?_) (by simp), if_pos rfl]
      rcases two_inj h with h | h <;> exact (Prod.ext_iff.1 h.1).2
    · refine sum_eq_zero fun c' _ => if_neg fun h' => h (Subtype.ext ?_)
      have hp := p.2
      have hp' := p'.2
      rcases two_inj h' with h' | h'
      · exact Prod.ext (hi (Prod.ext_iff.1 h'.1).1.symm) (hi (Prod.ext_iff.1 h'.2).1.symm)
      · have a1 := hi (Prod.ext_iff.1 h'.1).1
        have a2 := hi (Prod.ext_iff.1 h'.2).1
        rw [a1, a2] at hp'
        have := le_antisymm hp hp'
        exact Prod.ext (this.trans a1.symm) (this.symm.trans a2.symm)
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (√3)⁻¹ * (((3 : ℕ) : ℝ) * ((√3)⁻¹ * if p = p' then (1 : ℝ) else 0))
    = 3 * ((√3)⁻¹ * (√3)⁻¹) * if p = p' then (1 : ℝ) else 0 by push_cast; ring, h3]
  norm_num

theorem BJ_W3 {μ0 : ℝ} (h0 : ∀ k, μ (i k) = μ0) (p : PP3) {f : XX m → ℝ} (hf : MemLp f 2) :
    BJ (rJ μ) (W3 μ i p) f = (∏ j, √(rJ μ j)) * rr μ0 ^ 2 * ∫ x, W3 μ i p x * f x := by
  rw [BJ_symm]
  simp only [mul_comm (W3 μ i p _)]
  refine BJ_iter (rJ_pos μ) hf (memLp_W3 μ i hμ p) fun x => ?_
  have e : ∀ y, kJ (rJ μ) x y * W3 μ i p y
      = (√3)⁻¹ * ∑ c, kJ (rJ μ) x y * HJJ (rJ μ) (two (i p.1.1, c) (i p.1.2, c)) y := fun y => by
    unfold W3; rw [← mul_sum]; ring
  have K : ∀ c, ∫ y, kJ (rJ μ) x y * HJJ (rJ μ) (two (i p.1.1, c) (i p.1.2, c)) y
      = ((∏ j, √(rJ μ j)) * rr μ0 ^ 2) * HJJ (rJ μ) (two (i p.1.1, c) (i p.1.2, c)) x := fun c => by
    rw [kJ_HJJ (rJ_pos μ) (rJ_lt μ hμ) (two_le _ _), prod_two _ _ (fun j n => rJ μ j ^ n) fun j => pow_zero _]
    congr 2
    split_ifs <;> simp only [rJ, h0, pow_one, sq]
  have int : ∀ a b, Integrable fun y => kJ (rJ μ) x y * HJJ (rJ μ) (two a b) y := fun a b => by
    have E := memLp_kJ (rJ_pos μ) x
    exact E.integrable_mul (memLp_two μ hμ a b)
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun c _ => int _ _]
  simp only [K, ← mul_sum]
  unfold W3; ring

/-- The Gaussian multiplier of the mode `i 0`. -/
noncomputable def Fm (μ : Chord m → ℝ) (i0 : Chord m) (x : XX m) : ℝ :=
  Real.exp (-(∑ c, (qq (rr (μ i0)) * x (i0, c)) ^ 2) / 2)

omit hμ in
theorem Fm_inv (i0 : Chord m) : Inv (Fm μ i0) := fun a x => by
  unfold Fm; simp only [mul_pow, ← mul_sum, adv_sq]

include hi in
/-- Overlaps of the multiplier: `-√3/8` for one singlet, zero for the others. -/
theorem W3_mult (p : PP3) : ∫ x, W3 μ i p x * (Fm μ (i 0) x * EJ (rJ μ) 0 x)
    = if p = ⟨(0, 0), le_rfl⟩ then -(√3 / 8) else 0 := by
  have t3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have t2 := sq2
  have hF : ∀ x, Fm μ (i 0) x * EJ (rJ μ) 0 x = PJ (fun j t =>
      if j.1 = i 0 then Real.exp (-(qq (rJ μ j) * t) ^ 2 / 2) * E1 (rJ μ j) 0 t else E1 (rJ μ j) 0 t) x := by
    intro x
    unfold Fm EJ PJ
    have : ∀ j : Chord m × Fin 3, (if j.1 = i 0 then Real.exp (-(qq (rJ μ j) * x j) ^ 2 / 2)
        * E1 (rJ μ j) 0 (x j) else E1 (rJ μ j) 0 (x j))
        = (if j.1 = i 0 then Real.exp (-(qq (rJ μ j) * x j) ^ 2 / 2) else 1) * E1 (rJ μ j) 0 (x j) := by
      intro j; split_ifs <;> simp
    simp only [this]
    rw [prod_mul_distrib]
    congr 1
    rw [Fintype.prod_prod_type, prod_eq_single (i 0) (fun b _ hb => by simp [hb]) (by simp), neg_div, sum_div,
      ← sum_neg_distrib, Real.exp_sum]
    exact prod_congr rfl fun c _ => by rw [if_pos rfl, neg_div]; rfl
  have mF : MemLp (fun x => Fm μ (i 0) x * EJ (rJ μ) 0 x) 2 := by
    refine (memLp_EJ (rJ_pos μ) (rJ_lt μ hμ) 0).mono
      (Continuous.aestronglyMeasurable (Continuous.mul (by unfold Fm; fun_prop) (continuous_EJ _ _)))
      (.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    unfold Fm
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ ∑ c, (qq (rr (μ (i 0))) * x (i 0, c)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  rw [int_W3 μ i hμ p mF]
  -- one-dimensional factors, normalized
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun n => if n = 0 then 1 else if n = 1 then 0 else -(1 / 2) * (√2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun n => if n = 0 then 1 else 0 := ⟨_, rfl⟩
  have K : ∀ a b : Chord m × Fin 3, ∫ x, HJJ (rJ μ) (two a b) x * (Fm μ (i 0) x * EJ (rJ μ) 0 x)
      = ((√2)⁻¹) ^ 3 * ∏ j : Chord m × Fin 3, (if j.1 = i 0 then G (two a b j) else D (two a b j)) := by
    intro a b
    simp only [hF]
    unfold HJJ
    rw [int_PJ_mul]
    have c1 : ((√2)⁻¹ : ℝ) ^ 3 = ∏ j : Chord m × Fin 3, if j.1 = i 0 then (√2)⁻¹ else 1 := by
      rw [Fintype.prod_prod_type, prod_eq_single (i 0) (fun b _ hb => by simp [hb]) (by simp)]; simp
    rw [c1, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [H1_mult (rJ_pos μ j) (rJ_lt μ hμ j) (two_le a b j), hG]
    · have e : ∀ x, E1 (rJ μ j) 0 x = H1 (rJ μ j) 0 x := fun x => by simp [H1, ph]
      simp only [e]
      rw [H1_orth (rJ_pos μ j) (rJ_lt μ hμ j) (two_le a b j) (by norm_num), hD, one_mul]
  simp only [K]
  have P : ∀ c, ∏ j : Chord m × Fin 3, (if j.1 = i 0 then G (two (i p.1.1, c) (i p.1.2, c) j)
      else D (two (i p.1.1, c) (i p.1.2, c) j)) = if p = ⟨(0, 0), le_rfl⟩ then -(1 / 2) * (√2)⁻¹ else 0 := by
    intro c
    rw [prod_two (i p.1.1, c) (i p.1.2, c) (fun (j : Chord m × Fin 3) n => if j.1 = i 0 then G n else D n)
      fun j => by simp [hG, hD]]
    obtain ⟨⟨k, k'⟩, hp⟩ := p
    simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true, hi.eq_iff, hG, hD]
    by_cases a : k = k'
    · subst a
      by_cases b : k = 0 <;> simp [b]
    · have : ¬ (k = 0 ∧ k' = 0) := fun h => a (h.1.trans h.2.symm)
      simp [a, this]
  simp only [P, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs
  · have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, t2]
    have h3 : (√3)⁻¹ = √3 / 3 := by
      have : √3 ≠ 0 := by positivity
      field_simp; nlinarith [t3]
    rw [h3]
    calc _ = -(√3 / 2) * (((√2)⁻¹ * (√2)⁻¹) * ((√2)⁻¹ * (√2)⁻¹)) := by push_cast; ring
      _ = _ := by rw [h2]; ring
  · simp

/-- **The Gaussian form on invariants, with the vacuum and the six singlets split off.** -/
theorem third_inv {μ0 μ1 ρ : ℝ} (hmin : ∀ c, μ0 ≤ μ c)
    (hi : Function.Injective i) (h1 : ∀ c, c ∉ Set.range i → μ1 ≤ μ c) (r3 : rr μ0 ^ 3 ≤ ρ)
    (r01 : rr μ0 * rr μ1 ≤ ρ) {f : XX m → ℝ} (hf : MemLp f 2) (hfi : Inv f) :
    BJ (rJ μ) f f ≤ (∏ j, √(rJ μ j)) * (ρ * (∫ x, f x ^ 2) + (1 - ρ) * (∫ x, EJ (rJ μ) 0 x * f x) ^ 2
      + (rr μ0 ^ 2 - ρ) * ∑ p, (∫ x, W3 μ i p x * f x) ^ 2) := by
  have a := rJ_pos μ
  have b := rJ_lt μ hμ
  have hr : ∀ j, rJ μ j ≤ rr μ0 := fun j => rr_anti (hmin _)
  have rp := rr_pos μ0
  have key := BJ_third a b (ρ := ρ) (fun x y z => by
    refine le_trans ?_ r3
    calc _ ≤ rr μ0 * rr μ0 * rr μ0 := by gcongr <;> first | exact hr _ | exact (a _).le
      _ = _ := by ring) hf
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => Real.sqrt_nonneg _))
  have z1 : ∀ j, ∫ x, qq (rJ μ j) * x j * EJ (rJ μ) 0 x * f x = 0 := fun j => by
    have := inv_orth μ hfi j
    have e : ∀ x : XX m, qq (rJ μ j) * x j * EJ (rJ μ) 0 x * f x
        = qq (rJ μ j) * (x j * EJ (rJ μ) 0 x * f x) := fun x => by ring
    simp only [e]; rw [integral_const_mul, this, mul_zero]
  simp only [z1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero, add_zero]
  gcongr 1
  -- integrals of two-quantum states
  obtain ⟨I, hI⟩ : ∃ I : Chord m × Fin 3 → Chord m × Fin 3 → ℝ, I = fun a b =>
    ∫ x, HJJ (rJ μ) (two a b) x * f x := ⟨_, rfl⟩
  have I0 : ∀ (k k' : Chord m) (c c' : Fin 3), c ≠ c' → I (k, c) (k', c') = 0 := by
    intro k k' c c' hc
    obtain ⟨g, hg⟩ := exists_keep (m := m) c
    have h := integral_adv g (f := fun x : XX m => HJJ (rJ μ) (two (k, c) (k', c')) x * f x)
    have ne : ¬ ((k, c) = (k', c')) := fun h => hc (Prod.ext_iff.1 h).2
    have e : ∀ x : XX m, HJJ (rJ μ) (two (k, c) (k', c')) (adv g x) * f (adv g x)
        = -(HJJ (rJ μ) (two (k, c) (k', c')) x * f x) := fun x => by
      rw [hfi, HJJ_two, HJJ_two, EJ0_inv, if_neg ne, if_neg ne, hg, hg, if_pos rfl, if_neg (Ne.symm hc)]; ring
    simp only [e] at h
    rw [integral_neg] at h; rw [hI]; dsimp only; linarith
  have I1 : ∀ (k k' : Chord m) (c : Fin 3), I (k, c + 1) (k', c + 1) = I (k, c) (k', c) := by
    intro k k' c
    obtain ⟨g, hg⟩ := exists_cyc (m := m)
    have h := integral_adv g (f := fun x : XX m => HJJ (rJ μ) (two (k, c) (k', c)) x * f x)
    rw [hI]; dsimp only
    rw [← h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hfi, HJJ_two, HJJ_two, EJ0_inv, hg, hg]
    simp only [Prod.mk.injEq, and_true, rJ]
  have I2 : ∀ (k k' : Chord m) (c : Fin 3), I (k, c) (k', c) = I (k, 0) (k', 0) := by
    intro k k' c
    have x1 := I1 k k' 0
    have x2 := I1 k k' 1
    fin_cases c
    · rfl
    · exact x1
    · exact x2.trans x1
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 → Fin 3 → ℝ, s = fun k k' => I (i k, 0) (i k', 0) := ⟨_, rfl⟩
  have Wp : ∀ p : PP3, (∫ x, W3 μ i p x * f x) ^ 2 = 3 * s p.1.1 p.1.2 ^ 2 := fun p => by
    rw [int_W3 μ i hμ p hf]
    have : ∀ c, ∫ x, HJJ (rJ μ) (two (i p.1.1, c) (i p.1.2, c)) x * f x = s p.1.1 p.1.2 := fun c => by
      rw [hs]; dsimp only; rw [← I2 _ _ c, hI]
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (√3)⁻¹ ^ 2 = (3 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
    rw [mul_pow, h3]; push_cast; ring
  simp only [Wp]
  have ssym : ∀ k k', s k k' = s k' k := fun k k' => by
    rw [hs, hI]; dsimp only
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    have : two (i k, (0 : Fin 3)) (i k', 0) = two (i k', (0 : Fin 3)) (i k, 0) := by
      funext j; unfold two; exact add_comm _ _
    rw [this]
  -- every pair of modes
  obtain ⟨S, hS⟩ : ∃ S : Finset (Chord m), S = univ.image i := ⟨_, rfl⟩
  have T : ∀ a b : Chord m × Fin 3, (rJ μ a * rJ μ b - ρ) * (kap a b * I a b) ^ 2
      ≤ if a.1 ∈ S ∧ b.1 ∈ S ∧ a.2 = b.2 then (rr μ0 ^ 2 - ρ) * (kap a b * I a b) ^ 2 else 0 := by
    intro x y
    split_ifs with h
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : rJ μ x * rJ μ y ≤ rr μ0 * rr μ0 := mul_le_mul (hr _) (hr _) (a _).le rp.le
      rw [sq]; linarith
    · by_cases hc : x.2 = y.2
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
        have nm : ∀ c, c ∉ S → rr (μ c) ≤ rr μ1 := fun c hc => rr_anti (h1 c fun ⟨k, hk⟩ => hc (by
          rw [hS, ← hk]; exact mem_image_of_mem _ (mem_univ k)))
        have : x.1 ∉ S ∨ y.1 ∉ S := by by_contra hh; push Not at hh; exact h ⟨hh.1, hh.2, hc⟩
        have q : rJ μ x * rJ μ y ≤ rr μ0 * rr μ1 := by
          rcases this with h' | h'
          · rw [mul_comm]; exact mul_le_mul (hr _) (nm _ h') (a _).le rp.le
          · exact mul_le_mul (hr _) (nm _ h') (a _).le rp.le
        linarith
      · have : I x y = 0 := I0 x.1 y.1 x.2 y.2 hc
        rw [this]; simp
  have T2 : 1 / 2 * ∑ a, ∑ b, (rJ μ a * rJ μ b - ρ) * (kap a b * I a b) ^ 2
      ≤ 1 / 2 * ∑ k, ∑ k', ∑ _c : Fin 3, (rr μ0 ^ 2 - ρ) * ((if k = k' then √2 else 1) * s k k') ^ 2 := by
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => sum_le_sum fun y _ => T x y).trans
      (le_of_eq ?_)) (by norm_num)
    have im : ∀ g : Chord m → ℝ, (∀ c, c ∉ S → g c = 0) → ∑ c, g c = ∑ k, g (i k) := fun g hg => by
      rw [← sum_subset (subset_univ S) fun c _ hc => hg c hc, hS, sum_image fun _ _ _ _ h => hi h]
    rw [Fintype.sum_prod_type]
    rw [im _ fun c hc => sum_eq_zero fun c' _ => sum_eq_zero fun y _ => if_neg fun h => hc h.1]
    refine sum_congr rfl fun k _ => ?_
    have mS : ∀ k, i k ∈ S := fun k => by rw [hS]; exact mem_image_of_mem _ (mem_univ k)
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    rw [im _ fun c hc => sum_eq_zero fun c' _ => sum_eq_zero fun y _ => if_neg fun h => hc h.2.1]
    refine sum_congr rfl fun k' _ => sum_congr rfl fun c _ => ?_
    rw [sum_eq_single c (fun c' _ h => if_neg fun h' => h h'.2.2.symm) (by simp), if_pos ⟨mS k, mS k', rfl⟩,
      I2, hs]
    unfold kap
    simp only [Prod.mk.injEq, and_true, hi.eq_iff]
  have hh : 1 / 2 * ∑ a, ∑ b, (rJ μ a * rJ μ b - ρ) * (kap a b * ∫ x, HJJ (rJ μ) (two a b) x * f x) ^ 2
      ≤ 1 / 2 * ∑ k, ∑ k', ∑ _c : Fin 3, (rr μ0 ^ 2 - ρ) * ((if k = k' then √2 else 1) * s k k') ^ 2 := by
    rw [hI] at T2; exact T2
  refine hh.trans (le_of_eq ?_)
  have t2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have sp : ∀ F : Fin 3 → Fin 3 → ℝ, ∑ p : PP3, F p.1.1 p.1.2
      = F 0 0 + F 0 1 + F 0 2 + F 1 1 + F 1 2 + F 2 2 := by
    intro F
    rw [← sum_subtype (univ.filter fun p : Fin 3 × Fin 3 => p.1 ≤ p.2) (by simp) fun p => F p.1 p.2,
      sum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_three]; ring
  rw [sp fun k k' => 3 * s k k' ^ 2]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_three, mul_pow, ite_pow, t2]
  simp
  rw [ssym 1 0, ssym 2 0, ssym 2 1]; ring

end low

end P4
