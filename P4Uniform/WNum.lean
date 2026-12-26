import Mathlib.Analysis.Real.Pi.Bounds
import P4Uniform.CorFive
import P4Uniform.KEnd
import P4Uniform.SpM

/-!
# Numbers: levels of the modes and tails
-/

open Finset MeasureTheory ENNReal Filter Topology

namespace P4
variable {m : ℕ}

theorem mod_real {k x y M : ℝ} (hk : 0 ≤ k) (m20 : 20 ≤ M) (mk : k ≤ M) (x1 : 4.4 / M ≤ x) (x2 : x ≤ 4.5 / M) (y1 : 5.4 / M ≤ y) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    Real.exp (-x) ^ 3 ≤ ρ ∧ Real.exp (-x) * Real.exp (-y) ≤ ρ ∧ ρ + 2 / 5 / M ≤ Real.exp (-x) ^ 2 ∧ 1 - 9 / M ≤ Real.exp (-x) ^ 2 ∧
    1 / 2 ≤ Real.exp (-x) ^ 2 ∧ Real.exp (k / M) - ρ ≤ (2 * k + 10) / M ∧ Real.exp (-x) ^ 2 ≤ 1 - 1 / M ∧ Real.exp (k / M) ≤ 3 ∧
    1 / 2 ≤ ρ ∧ 1 - 10 / M ≤ ρ ∧ ρ + 1 / 5 / M ≤ Real.exp (-(9.4 / M)) := by
  have mp : 0 < M := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / M := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 / 20 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) m20
  have dv : ∀ a : ℝ, a / M = a * t := fun a => by rw [ht]; ring
  have kt : k * t ≤ 1 := by rw [← dv, div_le_one mp]; exact mk
  have kt0 : 0 ≤ k * t := by positivity
  rw [dv] at x1 x2 y1
  simp only [dv]
  clear ht dv mk m20 mp
  have sq : Real.exp (-x) ^ 2 = Real.exp (-(2 * x)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have g1 := exp_gap (x := 9 * t) (y := 9.8 * t)
  have g2 : Real.exp (-(9 * t)) ≤ Real.exp (-(2 * x)) := Real.exp_le_exp.2 (by linarith)
  have g3 := Real.add_one_le_exp (-(9 * t))
  have g4 := Real.add_one_le_exp (-(9.8 * t))
  have g9 := exp_gap (x := 9.4 * t) (y := 9.8 * t)
  have r0 : 1 / 2 ≤ Real.exp (-(9.8 * t)) := by linarith
  have g5 := exp_gap (x := 0) (y := 2 * t)
  have g6 := Real.add_one_le_exp (-(2 * t))
  have g7 : Real.exp (-(2 * x)) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.2 (by linarith)
  have g8 : Real.exp (k * t) ≤ 1 + 2 * (k * t) := by
    have := Real.abs_exp_sub_one_sub_id_le (x := k * t) (by rw [abs_of_nonneg kt0]; exact kt)
    have := (abs_le.1 this).2
    have := mul_le_mul_of_nonneg_left kt kt0
    linarith [sq_nonneg (k * t), pow_two (k * t)]
  have h1 := mul_le_mul_of_nonneg_left r0 (show 0 ≤ 9.8 * t - 9 * t by linarith)
  have h9 := mul_le_mul_of_nonneg_left r0 (show 0 ≤ 9.8 * t - 9.4 * t by linarith)
  have h2 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.exp (-(2 * t)) by linarith) (show 0 ≤ 2 * t - 0 by linarith)
  have h3 : (2 * k + 10) * t = 2 * (k * t) + 10 * t := by ring
  rw [sq, h3]
  simp only [neg_zero, Real.exp_zero] at g5
  refine ⟨Real.exp (-(9.8 * t)), Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r0, ?_, ?_⟩
  · rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_; push_cast; linarith
  · rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  all_goals linarith

/-- Levels for large `m`. -/
theorem mod_num {k : ℝ} (hk : 0 ≤ k) : ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    rr (2 * s1sq m) ^ 3 ≤ ρ ∧ rr (2 * s1sq m) * rr (3 * s1sq m) ≤ ρ ∧ ρ + 2 / 5 / m ≤ rr (2 * s1sq m) ^ 2 ∧ 1 - 9 / m ≤ rr (2 * s1sq m) ^ 2 ∧
    1 / 2 ≤ rr (2 * s1sq m) ^ 2 ∧ Real.exp (k / m) - ρ ≤ (2 * k + 10) / m ∧ rr (2 * s1sq m) ^ 2 ≤ 1 - 1 / m ∧ Real.exp (k / m) ≤ 3 ∧
    1 / 2 ≤ ρ ∧ 1 - 10 / m ≤ ρ ∧ ρ + 1 / 5 / m ≤ Real.exp (-(9.4 / m)) := by
  have p1 := Real.pi_gt_d4; have p2 := Real.pi_lt_d4
  have a2 : (1.4142 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have b2 : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have a3 : (1.732 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have b3 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have e2 := energy_tendsto (c := 2) (by norm_num)
  have e3 := energy_tendsto (c := 3) (by norm_num)
  have l1 := e2.eventually_const_lt (show (4.4 : ℝ) < _ by nlinarith)
  have l2 := e2.eventually_lt_const (show _ < (4.5 : ℝ) by nlinarith)
  have l3 := e3.eventually_const_lt (show (5.4 : ℝ) < _ by nlinarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (l1.and (l2.and l3))
  obtain ⟨M, hM⟩ := exists_nat_ge (max 20 k)
  refine ⟨max N (max M 1), by omega, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN m (by omega)
  have mM : (M : ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
  have m20 : (20 : ℝ) ≤ m := (le_max_left _ _).trans (hM.trans mM)
  have mk : k ≤ m := (le_max_right _ _).trans (hM.trans mM)
  have mp : (0 : ℝ) < m := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * Real.arsinh (√(2 * s1sq m) / 2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * Real.arsinh (√(3 * s1sq m) / 2) := ⟨_, rfl⟩
  have rx : rr (2 * s1sq m) = Real.exp (-x) := by rw [hx]; rfl
  have ry : rr (3 * s1sq m) = Real.exp (-y) := by rw [hy]; rfl
  rw [← hx] at h1 h2; rw [← hy] at h3
  have x1 : 4.4 / m ≤ x := by rw [div_le_iff₀ mp]; linarith
  have x2 : x ≤ 4.5 / m := by rw [le_div_iff₀ mp]; linarith
  have y1 : 5.4 / m ≤ y := by rw [div_le_iff₀ mp]; linarith
  rw [rx, ry]
  exact mod_real hk m20 mk x1 x2 y1

theorem VV_le (hm : 1 ≤ m) : VV m ≤ 8 * (m : ℝ) ^ 3 := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold VV
  calc ((m : ℝ) + 1) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = _ := by ring

theorem Pr_ge (hm : 1 ≤ m) (n : NC m) : Real.exp (-(480 * m ^ 3)) ≤ Pr n := by
  have e : Pr n = Lam m := by
    rw [Lam_formula hm n]; unfold Pr rJ
    rw [Fintype.prod_prod_type]; exact prod_congr rfl fun i _ => by simp
  have k := gauss_lower m
  rw [← ofReal_Lam hm, ENNReal.ofReal_le_ofReal_iff (Lam_pos hm).le] at k
  rw [e]
  exact (Real.exp_le_exp.2 (by linarith [VV_le hm])).trans k

/-- The cut `κ`. -/
theorem tails (hm : 1 ≤ m) (n : NC m) : Tails n 10000 (Real.exp (-(m : ℝ) ^ 3)) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ m1
  have V := VV_le hm
  obtain ⟨u, hu⟩ : ∃ u, u = (m : ℝ) ^ 3 := ⟨_, rfl⟩
  have E := edge_le m
  have e1 := Real.add_one_le_exp (1 : ℝ)
  have pow2 : ∀ N : ℕ, (N : ℝ) ≤ 144 * u → (2 : ℝ) ^ N ≤ Real.exp (144 * u) := fun N hN => by
    calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := pow_le_pow_left₀ (by norm_num) (by linarith) N
      _ = Real.exp (N * 1) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have T0 := card_CT m
  rw [Fintype.card_sum] at T0
  rw [← T0] at E
  push_cast at E
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith), ?_, ?_⟩
  · have h := mass_tail n (A := 10000 * (m : ℝ) ^ 3) (B := 10000 * m ^ 3) le_rfl
    haveI := prob_nuN n
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at h'
    have c := pow2 (Fintype.card ((Chord m × Fin 3) ⊕ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3)))) (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast
      have : (0 : ℝ) ≤ Fintype.card (Tl m) := Nat.cast_nonneg _
      rw [hu]; linarith)
    have num : (20000000 : ℝ) ≤ Real.exp (30 * u) := by
      have a : (2 : ℝ) ^ 30 ≤ Real.exp 1 ^ 30 := pow_le_pow_left₀ (by norm_num) (by linarith) 30
      rw [← Real.exp_nat_mul] at a
      have b : Real.exp ((30 : ℕ) * 1) ≤ Real.exp (30 * u) := Real.exp_le_exp.2 (by push_cast; rw [hu]; linarith)
      exact le_trans (by norm_num) (a.trans b)
    rw [Real.sqrt_le_left (by positivity)]
    rw [← hu] at h' ⊢
    calc 20000000 * ((nuN n) (DD n (10000 * u) (10000 * u))ᶜ).toReal ≤ Real.exp (30 * u) * (Real.exp (-(10000 * u / 8)) * Real.exp (144 * u)) :=
          mul_le_mul num (h'.trans (mul_le_mul_of_nonneg_left c (Real.exp_pos _).le)) ENNReal.toReal_nonneg (Real.exp_pos _).le
      _ = Real.exp (30 * u - 10000 * u / 8 + 144 * u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(4 * u)) := Real.exp_le_exp.2 (by rw [hu]; linarith)
      _ = _ := by rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  · have P := Pr_ge hm n
    have P0 := Pr_pos n
    rw [div_le_iff₀ P0]
    have s2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have c := pow2 (Fintype.card (Edge m × Fin 3)) (by
      rw [Fintype.card_prod, Fintype.card_fin, ← T0]; push_cast; rw [hu]; linarith)
    have c' : √2 ^ Fintype.card (Edge m × Fin 3) ≤ Real.exp (144 * u) := (pow_le_pow_left₀ (Real.sqrt_nonneg _) s2 _).trans c
    rw [← hu] at P ⊢
    calc _ ≤ Real.exp (-(10000 * u / 4)) * Real.exp (144 * u) := by gcongr
      _ = Real.exp (-(10000 * u / 4) + 144 * u) := by rw [Real.exp_add]
      _ ≤ Real.exp (-u + -(480 * u)) := Real.exp_le_exp.2 (by rw [hu]; linarith)
      _ = Real.exp (-u) * Real.exp (-(480 * u)) := Real.exp_add _ _
      _ ≤ _ := by gcongr

theorem form_tail : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (n : NC m) (g : ℝ), 1 ≤ m → 0 < g → K * g ^ 2 ≤ 1 →
    2 * Real.exp (-((10000 * (m : ℝ) ^ 3) / 16)) * (cb (√2 * g) / cb g) ^ Fintype.card (Edge m) ≤ L0 n g * Real.exp (-(m : ℝ) ^ 3) := by
  obtain ⟨K, K0, h⟩ := L0_ge
  obtain ⟨m₀, h2⟩ := cb_ratio
  refine ⟨max K m₀, le_max_of_le_left K0, fun m n g hm hg hs => ?_⟩
  obtain ⟨ν, _, _⟩ := exists_haar
  have hc := cb_pos ν hg
  have hc2 : 0 < cb (√2 * g) := cb_pos ν (by positivity)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ m1
  have V := VV_le hm
  have a := h m n g hm hg (le_trans (by gcongr; exact le_max_left _ _) hs)
  have b := h2 g hg (le_trans (by gcongr; exact le_max_right _ _) hs)
  have e1 := Real.add_one_le_exp (1 : ℝ)
  have c := pow_edge_le (m := m) (a := cb (√2 * g) / cb g) (c := 4) (by positivity) (by
    rw [div_le_iff₀ hc]
    refine b.trans (mul_le_mul_of_nonneg_right ?_ hc.le)
    have : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← Real.exp_nat_mul] at this; norm_num at this; linarith) (by norm_num)
  calc _ ≤ Real.exp 1 * Real.exp (-((10000 * (m : ℝ) ^ 3) / 16)) * Real.exp (3 * 4 * VV m) := by gcongr; linarith
    _ = Real.exp (1 + -((10000 * (m : ℝ) ^ 3) / 16) + 3 * 4 * VV m) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(63 * VV m) + -(m : ℝ) ^ 3) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-(63 * VV m)) * Real.exp (-(m : ℝ) ^ 3) := Real.exp_add _ _
    _ ≤ _ := by gcongr

end P4
