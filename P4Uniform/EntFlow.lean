import P4Uniform.EntShift

/-!
# The transport functions

`Gt F t y = sup_s (F s - Q(s - y) / (2 t))`, where `Q v = qb v v`.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
namespace EntData
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : EntData ι κ)

noncomputable def Gt (F : (ι → ℝ) → ℝ) (t : ℝ) (y : ι → ℝ) : ℝ := ⨆ s, (F s - D.qb (s - y) (s - y) / (2 * t))

theorem continuous_qb : Continuous fun v : ι → ℝ => D.qb v v := by
  have c1 : Continuous D.L1 := D.L1.continuous_of_finiteDimensional
  have c2 : Continuous D.L2 := D.L2.continuous_of_finiteDimensional
  unfold qb; fun_prop

theorem qb_zero : D.qb 0 0 = 0 := by simp [qb]

theorem qb_young (a b : ι → ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    D.qb (a + b) (a + b) / (2 * (t + u)) ≤ D.qb a a / (2 * t) + D.qb b b / (2 * u) := by
  have n := D.qb_nonneg (u • a - t • b)
  have e : D.qb (u • a - t • b) (u • a - t • b) = u ^ 2 * D.qb a a - 2 * (u * t) * D.qb a b + t ^ 2 * D.qb b b := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (t • b)]
    simp only [D.qb_add_left, D.qb_add_right, D.qb_smul_left, D.qb_smul_right, D.qb_comm b a]; ring
  have e2 : D.qb (a + b) (a + b) = D.qb a a + 2 * D.qb a b + D.qb b b := by
    simp only [D.qb_add_left, D.qb_add_right, D.qb_comm b a]; ring
  rw [e] at n
  have : D.qb a a / (2 * t) + D.qb b b / (2 * u) - D.qb (a + b) (a + b) / (2 * (t + u))
      = (u ^ 2 * D.qb a a - 2 * (u * t) * D.qb a b + t ^ 2 * D.qb b b) / (2 * t * u * (t + u)) := by
    rw [e2]; field_simp; ring
  have := this ▸ div_nonneg n (by positivity : 0 ≤ 2 * t * u * (t + u))
  linarith

variable {F : (ι → ℝ) → ℝ} {B : ℝ}

theorem Gt_bdd (b : ∀ x, |F x| ≤ B) {t : ℝ} (ht : 0 < t) (y : ι → ℝ) :
    BddAbove (Set.range fun s => F s - D.qb (s - y) (s - y) / (2 * t)) := ⟨B, by
  rintro _ ⟨s, rfl⟩
  have := div_nonneg (D.qb_nonneg (s - y)) (by positivity : 0 ≤ 2 * t)
  have := (abs_le.1 (b s)).2
  dsimp only; linarith⟩

theorem le_Gt (b : ∀ x, |F x| ≤ B) {t : ℝ} (ht : 0 < t) (y : ι → ℝ) : F y ≤ D.Gt F t y := by
  have := le_ciSup (D.Gt_bdd b ht y) y
  rw [sub_self, D.qb_zero, zero_div, sub_zero] at this
  exact this

theorem Gt_le (b : ∀ x, |F x| ≤ B) {t : ℝ} (ht : 0 < t) (y : ι → ℝ) : |D.Gt F t y| ≤ B := by
  rw [abs_le]
  refine ⟨(abs_le.1 (b y)).1.trans (D.le_Gt b ht y), ciSup_le fun s => ?_⟩
  have := div_nonneg (D.qb_nonneg (s - y)) (by positivity : 0 ≤ 2 * t)
  have := (abs_le.1 (b s)).2
  linarith

theorem measurable_Gt (b : ∀ x, |F x| ≤ B) {t : ℝ} (ht : 0 < t) : Measurable (D.Gt F t) := by
  have : LowerSemicontinuous (D.Gt F t) := by
    refine lowerSemicontinuous_ciSup (fun y => D.Gt_bdd b ht y) fun s => ?_
    exact (continuous_const.sub ((D.continuous_qb.comp (continuous_const.sub continuous_id)).div_const _)).lowerSemicontinuous
  exact this.measurable

/-- The relation used in one step. -/
theorem Gt_dom (b : ∀ x, |F x| ≤ B) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (y v : ι → ℝ) :
    D.Gt F t (y + u • v) - u * D.qb v v / 2 ≤ D.Gt F (t + u) y := by
  rw [sub_le_iff_le_add]
  refine ciSup_le fun s => ?_
  have h := le_ciSup (D.Gt_bdd b (by positivity : 0 < t + u) y) s
  have q := D.qb_young (s - (y + u • v)) (u • v) ht hu
  have e : s - (y + u • v) + u • v = s - y := by abel
  rw [e, D.qb_smul_left, D.qb_smul_right] at q
  have e2 : u * (u * D.qb v v) / (2 * u) = u * D.qb v v / 2 := by field_simp
  rw [e2] at q
  have h : F s - D.qb (s - y) (s - y) / (2 * (t + u)) ≤ D.Gt F (t + u) y := h
  linarith

end EntData
end P4
