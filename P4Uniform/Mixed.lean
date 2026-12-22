import P4Uniform.Comparison
import P4Uniform.Insertion

/-!
# The mixed bound for a sum of cubic terms and a sum of quartic terms
-/

open MeasureTheory ENNReal Finset

namespace P4

variable {X T : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup T] [Module ℝ T]
  [MeasurableSpace X] [MeasurableSpace T] {ι : Type*} [Fintype ι]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ T]
  [MeasurableAdd₂ X] [MeasurableAdd₂ T]
  {μ : Measure X} {ν : Measure T} [SFinite μ] [SFinite ν]
  [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]
  {S : X × X × T →ₗ[ℝ] (ι → ℝ)} {c : ℝ}

/-- Expansion of `(∑ |X||Y||Z|)^j (∑ W⁴)^l` in monomials. -/
theorem mixed_sum (hS : Function.Injective S) (hG : Measurable (gker S c))
    {I J : Type*} [Fintype I] [Fintype J] (F : I → Fin 3 → X × X × T →ₗ[ℝ] ℝ)
    (W : J → X × X × T →ₗ[ℝ] ℝ) (hFm : ∀ i a, Measurable (F i a)) (hWm : ∀ i, Measurable (W i))
    {a : Fin 3 → ℝ} {w : ℝ} (ha : ∀ i, 0 < a i) (hw : 0 < w)
    (hF : ∀ i k p, F i k p ^ 2 ≤ a k ^ 2 * qf S p) (hW : ∀ i p, W i p ^ 2 ≤ w ^ 2 * qf S p)
    (j l : ℕ) :
    Bd μ ν (gker S c) (fun p => (∑ i, ∏ k, |F i k p|) ^ j * (∑ i, W i p ^ 4) ^ l)
      ((4 * √((3 * j + 4 * l : ℕ) : ℝ)) ^ (3 * j + 4 * l)
        * (Fintype.card I * ∏ k, a k) ^ j * (Fintype.card J * w ^ 4) ^ l) := by
  classical
  let κ := (Fin j × Fin 3) ⊕ (Fin l × Fin 4)
  let L : (Fin j → I) × (Fin l → J) → κ → X × X × T →ₗ[ℝ] ℝ :=
    fun s => Sum.elim (fun u => F (s.1 u.1) u.2) (fun u => W (s.2 u.1))
  let A : κ → ℝ := Sum.elim (fun u => a u.2) (fun _ => w)
  have h1 : ∀ s ∈ (univ : Finset ((Fin j → I) × (Fin l → J))),
      Bd μ ν (gker S c) (fun p => ∏ i ∈ (univ : Finset κ), |L s i p|)
        ((4 * √(#(univ : Finset κ) : ℝ)) ^ #(univ : Finset κ) * ∏ i ∈ (univ : Finset κ), A i) := by
    intro s _
    refine insertion hS hG univ (L s) ?_ ?_ ?_
    · rintro (u | u)
      · exact hFm _ _
      · exact hWm _
    · rintro (u | u)
      · exact ha _
      · exact hw
    · rintro (u | u) p
      · exact hF _ _ p
      · exact hW _ p
  have h2 := Bd.sum hG _ h1
  have hcard : #(univ : Finset κ) = 3 * j + 4 * l := by
    simp [κ, Fintype.card_sum, Fintype.card_prod]; ring
  have hA : ∏ i ∈ (univ : Finset κ), A i = (∏ k, a k) ^ j * (w ^ 4) ^ l := by
    simp [κ, A, Fintype.prod_sum_type, Fintype.prod_prod_type]
    left; rw [← pow_mul, mul_comm]
  rw [hcard, hA, sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at h2
  have e : (fun p => ∑ s : (Fin j → I) × (Fin l → J), ∏ i ∈ (univ : Finset κ), |L s i p|)
      = fun p => (∑ i, ∏ k, |F i k p|) ^ j * (∑ i, W i p ^ 4) ^ l := by
    ext p
    rw [Fintype.sum_pow, Fintype.sum_pow, sum_mul_sum, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [κ, L, Fintype.prod_sum_type, Fintype.prod_prod_type]
    left; exact prod_congr rfl fun x _ => by rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  rw [e] at h2
  refine h2.weaken (le_of_eq ?_)
  push_cast
  rw [mul_pow, mul_pow]; ring

/-- **Mixed bound.** `P` is dominated by at most `A x³` cubic terms, `U` is `A` times a constant
`V ≤ A x³` plus at most `A x³` fourth powers. -/
theorem mixed_bound (hS : Function.Injective S) (hG : Measurable (gker S c))
    {I J : Type*} [Fintype I] [Fintype J] (F : I → Fin 3 → X × X × T →ₗ[ℝ] ℝ)
    (W : J → X × X × T →ₗ[ℝ] ℝ) (hFm : ∀ i a, Measurable (F i a)) (hWm : ∀ i, Measurable (W i))
    {A x V : ℝ} (hA : 1 ≤ A) (hx : 1 ≤ x) (hV : 0 ≤ V) (hVx : V ≤ A * x ^ 3)
    (hI : (Fintype.card I : ℝ) ≤ A * x ^ 3) (hJ : (Fintype.card J : ℝ) ≤ A * x ^ 3)
    (hF0 : ∀ i p, F i 0 p ^ 2 ≤ A ^ 2 * qf S p)
    (hF1 : ∀ i p, F i 1 p ^ 2 ≤ A ^ 2 * x * qf S p)
    (hF2 : ∀ i p, F i 2 p ^ 2 ≤ A ^ 2 * x * qf S p)
    (hW : ∀ i p, W i p ^ 2 ≤ A ^ 2 * x * qf S p)
    {P U : X × X × T → ℝ} (hPm : Measurable P) (hP : ∀ p, |P p| ≤ ∑ i, ∏ k, |F i k p|)
    (hU : ∀ p, U p = A * (V + ∑ i, W i p ^ 4)) (j l : ℕ) :
    Bd μ ν (gker S c) (fun p => |P p| ^ j * U p ^ l) (mixB (4 * A ^ 6) x j l) := by
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hsx : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have hsx0 : 0 < √x := Real.sqrt_pos.2 hx0
  have base : ∀ l : ℕ, Bd μ ν (gker S c)
      (fun p => (∑ i, ∏ k, |F i k p|) ^ j * (∑ i, W i p ^ 4) ^ l)
      ((4 * √((3 * j + 4 * l : ℕ) : ℝ)) ^ (3 * j + 4 * l)
        * (A ^ 4 * x ^ 4) ^ j * (A ^ 5 * x ^ 5) ^ l) := by
    intro l
    refine (mixed_sum hS hG F W hFm hWm (a := ![A, A * √x, A * √x]) (w := A * √x)
      ?_ (by positivity) ?_ ?_ j l).weaken ?_
    · intro i; fin_cases i <;> simp <;> positivity
    · intro i k p
      fin_cases k
      · simpa using hF0 i p
      · simpa [mul_pow, hsx] using hF1 i p
      · simpa [mul_pow, hsx] using hF2 i p
    · intro i p; simpa [mul_pow, hsx] using hW i p
    · have e1 : ∏ k, (![A, A * √x, A * √x] : Fin 3 → ℝ) k = A ^ 3 * x := by
        rw [Fin.prod_univ_three]; simp; rw [← hsx]; simp; ring
      have e2 : (A * √x) ^ 4 = A ^ 4 * x ^ 2 := by
        rw [mul_pow, show 4 = 2 * 2 by norm_num, pow_mul √x, hsx]
      rw [e1, e2]
      have b1 : (Fintype.card I : ℝ) * (A ^ 3 * x) ≤ A ^ 4 * x ^ 4 := by
        calc _ ≤ A * x ^ 3 * (A ^ 3 * x) := by gcongr
          _ = _ := by ring
      have b2 : (Fintype.card J : ℝ) * (A ^ 4 * x ^ 2) ≤ A ^ 5 * x ^ 5 := by
        calc _ ≤ A * x ^ 3 * (A ^ 4 * x ^ 2) := by gcongr
          _ = _ := by ring
      gcongr
  set r : ℝ := (4 * √(((3 * j + 4 * l : ℕ) : ℝ) + 1)) ^ (3 * j + 4 * l) with hr
  have hr1 : (4 * √((3 * j + 4 * l : ℕ) : ℝ)) ^ (3 * j + 4 * l) ≤ r := by
    rw [hr]; gcongr; linarith
  have hr2 : (4 * √((3 * j + 4 * 0 : ℕ) : ℝ)) ^ (3 * j + 4 * 0) ≤ r := by
    have h1 : 1 ≤ √(((3 * j + 4 * l : ℕ) : ℝ) + 1) :=
      Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg (3 * j + 4 * l) : (0 : ℝ) ≤ _)])
    calc _ ≤ (4 * √(((3 * j + 4 * l : ℕ) : ℝ) + 1)) ^ (3 * j + 4 * 0) := by
          gcongr
          have : ((3 * j + 4 * 0 : ℕ) : ℝ) ≤ ((3 * j + 4 * l : ℕ) : ℝ) := by
            exact_mod_cast (by omega)
          linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hr0 : 0 ≤ r := by positivity
  have hA6 : 1 ≤ A ^ 6 := one_le_pow₀ hA
  have hfin : r * (A ^ 4 * x ^ 4) ^ j * (2 * A ^ 6 * x ^ 5) ^ l ≤ mixB (4 * A ^ 6) x j l := by
    unfold mixB
    rw [hr]
    have h46 : A ^ 4 ≤ 4 * A ^ 6 := by
      have : A ^ 4 ≤ A ^ 6 := pow_le_pow_right₀ hA (by norm_num)
      linarith
    gcongr <;> linarith
  have hUm : Measurable U := by
    rw [show U = fun p => A * (V + ∑ i, W i p ^ 4) from funext hU]
    exact ((Finset.measurable_sum _ fun i _ => (hWm i).pow_const 4).const_add V).const_mul A
  have hU0 : ∀ p, 0 ≤ U p := fun p => by
    rw [hU]
    have : 0 ≤ ∑ i, W i p ^ 4 := sum_nonneg fun i _ => by positivity
    positivity
  have hmeas : Measurable (fun p => |P p| ^ j * U p ^ l) :=
    ((continuous_abs.measurable.comp hPm).pow_const j).mul (hUm.pow_const l)
  have hnn : ∀ p, 0 ≤ |P p| ^ j * U p ^ l := fun p =>
    mul_nonneg (by positivity) (pow_nonneg (hU0 p) l)
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    refine ((base 0).anti hnn hmeas fun p => ?_).weaken (le_trans ?_ hfin)
    · simp only [pow_zero, mul_one]; gcongr; exact hP p
    · simp only [pow_zero, mul_one]; gcongr
  · have hB := (((base 0).smul (c := V ^ l) (by positivity)).add hG (base l)).smul
      (c := A ^ l * 2 ^ (l - 1)) (by positivity)
    refine (hB.anti hnn hmeas fun p => ?_).weaken (le_trans ?_ hfin)
    · set Q := ∑ i, W i p ^ 4 with hQ
      have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => by positivity
      set Sg := ∑ i, ∏ k, |F i k p|
      have hS0 : 0 ≤ Sg := (abs_nonneg _).trans (hP p)
      calc |P p| ^ j * U p ^ l ≤ Sg ^ j * (A ^ l * (2 ^ (l - 1) * (V ^ l + Q ^ l))) := by
            rw [hU, mul_pow]
            have := add_pow_le hV hQ0 l
            have := hP p
            gcongr
        _ = _ := by simp only [pow_zero, mul_one]; ring
    · have b1 : V ^ l ≤ (A ^ 5 * x ^ 5) ^ l := by
        refine pow_le_pow_left₀ hV (hVx.trans ?_) l
        have : A ≤ A ^ 5 := le_self_pow₀ hA (by norm_num)
        have : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
        gcongr
      have h2l : (2 : ℝ) ^ (l - 1) * 2 = 2 ^ l := by
        rw [← pow_succ]; congr 1; omega
      calc _ ≤ A ^ l * 2 ^ (l - 1) * ((A ^ 5 * x ^ 5) ^ l * (r * (A ^ 4 * x ^ 4) ^ j)
              + r * (A ^ 4 * x ^ 4) ^ j * (A ^ 5 * x ^ 5) ^ l) := by
            simp only [pow_zero, mul_one]
            gcongr
        _ = r * (A ^ 4 * x ^ 4) ^ j * (A ^ l * (2 ^ (l - 1) * 2) * (A ^ 5 * x ^ 5) ^ l) := by ring
        _ = _ := by rw [h2l, ← mul_pow, ← mul_pow]; ring_nf

end P4
