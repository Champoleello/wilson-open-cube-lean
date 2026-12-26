import P4Uniform.FormK
import P4Uniform.GauS
import P4Uniform.GauT

/-!
# The Wilson exponent on the common domain: upper and lower estimates
-/

open MeasureTheory ENNReal Finset

namespace P4
variable {m : ℕ} (n : NC m) (i : Fin 3 → Chord m)

/-- Low vectors: a constant plus the six singlets. -/
noncomputable def lw7 (c : ℝ) (b : PP3 → ℝ) (x : XX m) : ℝ := c + ∑ p, b p * w3 n i p x

theorem cont_lw7 (c : ℝ) (b : PP3 → ℝ) : Continuous (lw7 n i c b) :=
  continuous_const.add (continuous_finsetSum _ fun p _ => continuous_const.mul (cont_w3 n i p))

theorem lw7_neg (c : ℝ) (b : PP3 → ℝ) (x : XX m) : lw7 n i c b (-x) = lw7 n i c b x := by
  unfold lw7; simp only [w3_neg]

theorem lw7_inv (c : ℝ) (b : PP3 → ℝ) : Inv (lw7 n i c b) := fun a x => by
  unfold lw7; congr 1; exact sum_congr rfl fun p _ => by rw [w3_inv n i p a x]

theorem memLp_lw7 (c : ℝ) (b : PP3 → ℝ) : MemLp (lw7 n i c b) 2 (muN n) := by
  haveI := prob_muN n
  exact (memLp_const c).add (memLp_finsetSum _ fun p _ => (memLp_w3 n i p).const_mul (b p))

/-- Pairing with a low vector. -/
theorem lw7_pair (c : ℝ) (b : PP3 → ℝ) {f : XX m → ℝ} (f2 : MemLp f 2 (muN n)) :
    ∫ x, lw7 n i c b x * f x ∂muN n = c * ∫ x, f x ∂muN n + ∑ p, b p * ∫ x, w3 n i p x * f x ∂muN n := by
  haveI := prob_muN n
  have If : Integrable f (muN n) := f2.integrable (by norm_num)
  have Ip : ∀ p, Integrable (fun x => b p * (w3 n i p x * f x)) (muN n) := fun p => ((memLp_w3 n i p).integrable_mul f2).const_mul _
  have e : ∀ x, lw7 n i c b x * f x = c * f x + ∑ p, b p * (w3 n i p x * f x) := fun x => by
    unfold lw7; rw [add_mul, sum_mul]; congr 1; exact sum_congr rfl fun p _ => by ring
  simp only [e]
  rw [integral_add (If.const_mul c) (integrable_finsetSum _ fun p _ => Ip p), integral_const_mul, integral_finsetSum _ fun p _ => Ip p]
  congr 1; exact sum_congr rfl fun p _ => integral_const_mul _ _

theorem lw7_mean {μ0 : ℝ} (hμ : 0 < μ0) (h0 : ∀ k, n.μ (i k) = μ0) (c : ℝ) (b : PP3 → ℝ) : ∫ x, lw7 n i c b x ∂muN n = c := by
  haveI := prob_muN n
  have := lw7_pair n i c b (f := fun _ => 1) (memLp_const 1)
  simp only [mul_one, w3_mean n i hμ h0, mul_zero, sum_const_zero, add_zero, integral_const, probReal_univ, smul_eq_mul] at this
  exact this

theorem lw7_w3 {μ0 : ℝ} (hμ : 0 < μ0) (h0 : ∀ k, n.μ (i k) = μ0) (hi : Function.Injective i) (c : ℝ) (b : PP3 → ℝ) (p : PP3) :
    ∫ x, w3 n i p x * lw7 n i c b x ∂muN n = b p := by
  have := lw7_pair n i c b (memLp_w3 n i p)
  simp only [w3_mean n i hμ h0, mul_zero, zero_add, w3_orth n i hi, mul_ite, mul_one, sum_ite_eq', mem_univ, if_true] at this
  rw [← this]; exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)

theorem lw7_sq {μ0 : ℝ} (hμ : 0 < μ0) (h0 : ∀ k, n.μ (i k) = μ0) (hi : Function.Injective i) (c : ℝ) (b : PP3 → ℝ) :
    ∫ x, lw7 n i c b x * lw7 n i c b x ∂muN n = c ^ 2 + ∑ p, b p ^ 2 := by
  rw [lw7_pair n i c b (memLp_lw7 n i c b), lw7_mean n i hμ h0]
  simp only [lw7_w3 n i hμ h0 hi]
  congr 1
  · ring
  · exact sum_congr rfl fun p _ => by ring

theorem lw7_four (c : ℝ) (b : PP3 → ℝ) : Integrable (fun x => lw7 n i c b x ^ 4) (muN n) ∧ ∫ x, lw7 n i c b x ^ 4 ∂muN n ≤ 20000000 * (c ^ 2 + ∑ p, b p ^ 2) ^ 2 := by
  haveI := prob_muN n
  obtain ⟨S, hS⟩ : ∃ S, S = c ^ 2 + ∑ p, b p ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  rw [← hS]
  have pt : ∀ x, lw7 n i c b x ^ 4 ≤ 7 * S ^ 2 * (1 + ∑ p, w3 n i p x ^ 4) := fun x => by
    have cs : lw7 n i c b x ^ 2 ≤ S * (1 + ∑ p, w3 n i p x ^ 2) := by
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Option PP3)) (fun o => o.elim c b) (fun o => o.elim 1 fun p => w3 n i p x)
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_one, one_pow] at h
      rw [hS]; exact h
    have q : (1 + ∑ p, w3 n i p x ^ 2) ^ 2 ≤ 7 * (1 + ∑ p, w3 n i p x ^ 4) := by
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Option PP3))) (f := fun o => o.elim 1 fun p => w3 n i p x ^ 2)
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, one_pow, card_univ, Fintype.card_option, card_PP3] at h
      refine h.trans (le_of_eq ?_)
      push_cast; norm_num
      exact sum_congr rfl fun p _ => by ring
    calc lw7 n i c b x ^ 4 = (lw7 n i c b x ^ 2) ^ 2 := by ring
      _ ≤ (S * (1 + ∑ p, w3 n i p x ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) cs 2
      _ = S ^ 2 * (1 + ∑ p, w3 n i p x ^ 2) ^ 2 := by ring
      _ ≤ S ^ 2 * (7 * (1 + ∑ p, w3 n i p x ^ 4)) := by gcongr
      _ = _ := by ring
  have I1 : Integrable (fun x => ∑ p, w3 n i p x ^ 4) (muN n) := integrable_finsetSum _ fun p _ => (w3_four n i p).1
  have I2 : Integrable (fun x => 7 * S ^ 2 * (1 + ∑ p, w3 n i p x ^ 4)) (muN n) := ((integrable_const (1 : ℝ)).add I1).const_mul _
  have I : Integrable (fun x => lw7 n i c b x ^ 4) (muN n) := I2.mono' ((cont_lw7 n i c b).pow 4).aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pt x)
  refine ⟨I, (integral_mono I I2 pt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) I1, integral_finsetSum _ fun p _ => (w3_four n i p).1]
  have : ∑ p : PP3, ∫ x, w3 n i p x ^ 4 ∂muN n ≤ 6 * 400000 := by
    calc _ ≤ ∑ _p : PP3, (400000 : ℝ) := sum_le_sum fun p _ => (w3_four n i p).2
      _ = _ := by rw [sum_const, card_univ, card_PP3]; norm_num
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  nlinarith [sq_nonneg S]

/-- The Wilson exponent form on the common domain. -/
noncomputable def WF7 (g R : ℝ) (l : XX m → ℝ) (f : XX m → ℝ) : ℝ :=
  ∫ s in DD n R R, f (fun j => s (.inl j)) * f (fun j => s (.inr (.inl j))) * Real.exp (rhoW n g l s) ∂nuN n

theorem DD_neg {A B : ℝ} (s : S3p m) : -s ∈ DD n A B ↔ s ∈ DD n A B := by
  have e : ∀ x : ℝ, (-x) ^ 2 = x ^ 2 := fun x => by ring
  have e2 : ∀ x y : ℝ, (-x - -y) ^ 2 = (x - y) ^ 2 := fun x y => by ring
  unfold DD Qx Nl
  simp only [Set.mem_setOf_eq, Pi.neg_apply, e, e2]

/-- Odd weights vanish on even functions. -/
theorem odd_zero {A B : ℝ} {ψ : XX m → ℝ} (ev : ∀ x, ψ (-x) = ψ x) {k : S3p m → ℝ} (od : ∀ s, k (-s) = -k s) :
    ∫ s in DD n A B, ψ (fun j => s (.inl j)) * ψ (fun j => s (.inr (.inl j))) * k s ∂nuN n = 0 := by
  have mD := measurableSet_DD (A := A) (B := B) n
  rw [← integral_indicator mD]
  obtain ⟨F, hF⟩ : ∃ F : S3p m → ℝ, F = (DD n A B).indicator fun s => ψ (fun j => s (.inl j)) * ψ (fun j => s (.inr (.inl j))) * k s := ⟨_, rfl⟩
  rw [← hF]
  have o : ∀ s, F (-s) = -F s := fun s => by
    rw [hF]
    by_cases h : s ∈ DD n A B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((DD_neg n s).2 h), od]
      have a1 : (fun j => (-s) (.inl j)) = -(fun j => s (.inl j) : XX m) := rfl
      have a2 : (fun j => (-s) (.inr (.inl j))) = -(fun j => s (.inr (.inl j)) : XX m) := rfl
      rw [a1, a2, ev, ev]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((DD_neg n s).1 h'), neg_zero]
  have inv : ∫ s, F (-s) ∂nuN n = ∫ s, F s ∂nuN n := by
    have w : ∀ G : S3p m → ℝ, ∫ s, G s ∂nuN n = (zN n)⁻¹.toReal * ∫ s, nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s * G s := fun G => by
      change ∫ s, G s ∂((zN n)⁻¹ • _) = _
      rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (measurable_nuW _ _).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top), smul_eq_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun s => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (by unfold nuW OmP; positivity), smul_eq_mul]
    rw [w, w, ← integral_neg_eq_self (fun s => nuW (fun p : Chord m × Fin 3 => n.μ p.1) (fun _ : Tl m × Fin 3 => (1 : ℝ)) s * F s)]
    congr 1
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only
    congr 1
    have e : ∀ x : ℝ, (-x) ^ 2 = x ^ 2 := fun x => by ring
    have e2 : ∀ x y : ℝ, (-x - -y) ^ 2 = (x - y) ^ 2 := fun x y => by ring
    unfold nuW OmP Nsq; simp only [Pi.neg_apply, e, e2]
  simp only [o] at inv
  rw [integral_neg] at inv; linarith

end P4
