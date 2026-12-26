import P4Uniform.EntSmall
import P4Uniform.EntComp
import P4Uniform.EntBase

/-!
# Sum of the steps and limit

The entropy inequality for bounded Lipschitz functions.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset Filter Topology

namespace P4
namespace EntData
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : EntData ι κ)

/-- The inequality at time `t` with error `e`. -/
def At (F : (ι → ℝ) → ℝ) (t e : ℝ) : Prop := ∀ x, ∀ h k : (κ → ℝ) → ℝ≥0∞, Measurable h → Measurable k →
  ∫⁻ x, h x ^ 2 ∂gm κ ≤ 1 → ∫⁻ x, k x ^ 2 ∂gm κ ≤ 1 →
    ∫⁻ z, h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (F (x + √t • z))) ∂gm ι
      ≤ ENNReal.ofReal (Real.exp (Wg (D.Gt F t) (√t) x + e))

theorem at_step [DecidableEq ι] {F : (ι → ℝ) → ℝ} {B δ : ℝ} (mF : Measurable F) (b : ∀ x, |F x| ≤ B) (hδ : 0 < δ) :
    ∃ A s0 : ℝ, 0 ≤ A ∧ 0 < s0 ∧ ∀ s, 0 < s → s ≤ s0 → ∀ t e, δ ≤ t → t ≤ 1 → D.At F t e →
      D.At F (t + s ^ 2) (e + A * s ^ 3) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (b 0)
  obtain ⟨A, s0, A0, h0, -, st⟩ := D.small B (√δ) B0 (Real.sqrt_pos.2 hδ)
  refine ⟨A, s0, A0, h0, fun s sp hs t e h1 h2 IH x h k mh mk nh nk => ?_⟩
  have t0 : 0 < t := hδ.trans_le h1
  have u0 : 0 < t + s ^ 2 := by positivity
  refine D.compose (r := √t) (s := s) (R := √(t + s ^ 2)) (Real.sqrt_pos.2 u0)
    (by rw [Real.sq_sqrt u0.le, Real.sq_sqrt t0.le]) (f := fun y => ENNReal.ofReal (Real.exp (F y))) mF.exp.ennreal_ofReal
    (M := fun y => ENNReal.ofReal (Real.exp (Wg (D.Gt F t) (√t) y + e)))
    (fun y => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') x IH (fun h k mh mk nh nk => ?_) h k mh mk nh nk
  have q := st s sp hs (√t) (Real.sqrt_le_sqrt h1) (Real.sqrt_le_one.2 h2) (D.Gt F t) (D.Gt F (t + s ^ 2))
    (D.measurable_Gt b t0) (D.measurable_Gt b u0) (D.Gt_le b t0) (D.Gt_le b u0) (fun y v => D.Gt_dom b t0 (pow_pos sp 2) y v)
    x h k mh mk nh nk
  rw [Real.sq_sqrt t0.le] at q
  calc _ = ∫⁻ z, ENNReal.ofReal (Real.exp e) * (h (D.L1 z) * k (D.L2 z) * ENNReal.ofReal (Real.exp (Wg (D.Gt F t) (√t) (x + s • z)))) ∂gm ι := by
        refine lintegral_congr fun z => ?_
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right q _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

theorem at_mono {F : (ι → ℝ) → ℝ} {t e e' : ℝ} (h : e ≤ e') (a : D.At F t e) : D.At F t e' :=
  fun x f k mf mk nf nk => (a x f k mf mk nf nk).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))

theorem at_closed {F : (ι → ℝ) → ℝ} {t e : ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 e)) (a : ∀ᶠ n in atTop, D.At F t (u n)) :
    D.At F t e := fun x h k mh mk nh nk => by
  refine ge_of_tendsto (f := fun n => ENNReal.ofReal (Real.exp (Wg (D.Gt F t) (√t) x + u n))) (x := atTop) ?_
    (a.mono fun n hn => hn x h k mh mk nh nk)
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (hu.const_add _))

/-- The entropy inequality for bounded Lipschitz functions. -/
theorem at_one [DecidableEq ι] {F : (ι → ℝ) → ℝ} {B l : ℝ} (mF : Measurable F) (b : ∀ x, |F x| ≤ B) (l0 : 0 ≤ l)
    (lip : ∀ a a', |F a - F a'| ≤ l * ‖a - a'‖) : D.At F 1 0 := by
  obtain ⟨C, C0, hC⟩ := D.base mF b l0 lip
  have d1 : ∀ δ, 0 < δ → δ < 1 → D.At F 1 (C * √δ) := fun δ h0 h1 => by
    obtain ⟨A, s0, A0, hs0, st⟩ := D.at_step mF b h0
    have start : D.At F δ (C * √δ) := fun x h k mh mk nh nk => by
      have := hC (√δ) (Real.sqrt_pos.2 h0) (Real.sqrt_le_one.2 h1.le) x h k mh mk nh nk
      rwa [Real.sq_sqrt h0.le] at this
    have it : ∀ s, 0 < s → s ≤ s0 → ∀ n : ℕ, δ + n * s ^ 2 ≤ 1 → D.At F (δ + n * s ^ 2) (C * √δ + n * (A * s ^ 3)) := by
      intro s sp hs n
      induction n with
      | zero => intro _; simpa using start
      | succ n ih =>
        intro hn
        push_cast at hn ⊢
        have p := pow_pos sp 2
        have a1 : δ + n * s ^ 2 ≤ 1 := by linarith
        have := st s sp hs _ _ (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) p.le]) a1 (ih a1)
        have e1 : δ + (n + 1) * s ^ 2 = δ + n * s ^ 2 + s ^ 2 := by ring
        have e2 : C * √δ + (n + 1) * (A * s ^ 3) = C * √δ + n * (A * s ^ 3) + A * s ^ 3 := by ring
        rw [e1, e2]; exact this
    have T1 : Tendsto (fun n : ℕ => √((1 - δ) * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - δ)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp this
    refine D.at_closed (u := fun n : ℕ => C * √δ + (1 - δ) * A * √((1 - δ) * (1 / ((n : ℝ) + 1)))) ?_ ?_
    · simpa using (T1.const_mul ((1 - δ) * A)).const_add (C * √δ)
    · filter_upwards [T1.eventually (ge_mem_nhds hs0)] with n hn
      have np : (0 : ℝ) < n + 1 := by positivity
      have pp : 0 < (1 - δ) * (1 / ((n : ℝ) + 1)) := mul_pos (by linarith) (by positivity)
      have sq := Real.sq_sqrt pp.le
      have sp := Real.sqrt_pos.2 pp
      obtain ⟨s, hs⟩ : ∃ s, s = √((1 - δ) * (1 / ((n : ℝ) + 1))) := ⟨_, rfl⟩
      rw [← hs] at hn sq sp ⊢
      have e : ((n + 1 : ℕ) : ℝ) * s ^ 2 = 1 - δ := by rw [sq]; push_cast; field_simp
      have := it s sp hn (n + 1) (by rw [e]; linarith)
      have e1 : δ + ((n + 1 : ℕ) : ℝ) * s ^ 2 = 1 := by rw [e]; ring
      have e2 : ((n + 1 : ℕ) : ℝ) * (A * s ^ 3) = (1 - δ) * A * s := by rw [← e]; ring
      rwa [e1, e2] at this
  refine D.at_closed (u := fun n : ℕ => C * √(1 / ((n : ℝ) + 1))) ?_ ?_
  · have := (Real.continuous_sqrt.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def] using this.const_mul C
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact d1 _ (by positivity) (by rw [div_lt_one (by positivity)]; linarith)

end EntData
end P4
