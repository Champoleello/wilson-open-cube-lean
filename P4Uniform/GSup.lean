import P4Uniform.GNorm
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Neumann Laplacian of the open cube

Every mean-zero `g` is `d* d φ` with `|φ|² ≤ K (m+1) ‖g‖²`, `K` independent of the cube.
-/

open Finset Matrix

namespace P4
variable {m : ℕ}

/-- Cosine modes. -/
noncomputable def cn (m : ℕ) (p k : Fin (m + 1)) : ℝ := Real.cos ((p : ℕ) * ((2 * (k : ℕ) + 1) * (th m / 2)))

noncomputable def mu1 (m : ℕ) (p : Fin (m + 1)) : ℝ := 2 - 2 * Real.cos ((p : ℕ) * th m)

theorem dv_gr_cn (p k : Fin (m + 1)) : dv (gr (cn m p)) k = mu1 m p * cn m p k := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => Real.cos ((p : ℕ) * ((2 * x + 1) * (th m / 2))) := ⟨_, rfl⟩
  have hc : ∀ i : Fin (m + 1), cn m p i = F (i : ℕ) := fun i => by rw [hF]; rfl
  have tm : ((m : ℝ) + 1) * th m = Real.pi := by unfold th; field_simp
  have a : (Fin.cons 0 (gr (cn m p)) : Fin (m + 1) → ℝ) k = F (k : ℕ) - F ((k : ℕ) - 1) := by
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Fin.cons_zero, hF]; dsimp only
      rw [eq_comm, sub_eq_zero, ← Real.cos_neg]; congr 1; simp; ring
    · rw [Fin.cons_succ, gr, hc, hc]; simp
  have b : (Fin.snoc (gr (cn m p)) 0 : Fin (m + 1) → ℝ) k = F ((k : ℕ) + 1) - F (k : ℕ) := by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [Fin.snoc_last, hF, eq_comm, sub_eq_zero]; dsimp only
      have e1 : ((p : ℕ) : ℝ) * ((2 * (((Fin.last m : Fin (m + 1)) : ℕ) + 1 : ℝ) + 1) * (th m / 2))
          = (p : ℕ) * th m / 2 + (p : ℕ) * Real.pi := by rw [← tm, Fin.val_last]; ring
      have e2 : ((p : ℕ) : ℝ) * ((2 * (((Fin.last m : Fin (m + 1)) : ℕ) : ℝ) + 1) * (th m / 2))
          = (p : ℕ) * Real.pi - (p : ℕ) * th m / 2 := by rw [← tm, Fin.val_last]; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]; ring
    · rw [Fin.snoc_castSucc, gr, hc, hc]; simp
  unfold dv
  rw [a, b, hc, hF, mu1]; dsimp only
  have x : ((p : ℕ) : ℝ) * ((2 * (((k : ℕ) : ℝ) + 1) + 1) * (th m / 2))
      = (p : ℕ) * ((2 * (k : ℕ) + 1) * (th m / 2)) + (p : ℕ) * th m := by ring
  have y : ((p : ℕ) : ℝ) * ((2 * (((k : ℕ) : ℝ) - 1) + 1) * (th m / 2))
      = (p : ℕ) * ((2 * (k : ℕ) + 1) * (th m / 2)) - (p : ℕ) * th m := by ring
  rw [x, y, Real.cos_add, Real.cos_sub]; ring

theorem ang1 (p : Fin (m + 1)) : ((p : ℕ) : ℝ) * th m ∈ Set.Icc 0 Real.pi := by
  have h0 := (th_pos m).le
  refine ⟨by positivity, ?_⟩
  have h : ((p : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast p.2.le
  calc _ ≤ ((m : ℝ) + 1) * th m := mul_le_mul_of_nonneg_right h h0
    _ = _ := by unfold th; field_simp

theorem mu1_inj {p q : Fin (m + 1)} (h : mu1 m p = mu1 m q) : p = q := by
  unfold mu1 at h
  have := Real.injOn_cos (ang1 p) (ang1 q) (by linarith)
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ (th_pos m).ne' this)

theorem mu1_ge (p : Fin (m + 1)) : 4 * (p : ℕ) ^ 2 / ((m : ℝ) + 1) ^ 2 ≤ mu1 m p := by
  obtain ⟨h0, h1⟩ := ang1 p
  have s := Real.mul_le_sin (x := (p : ℕ) * th m / 2) (by linarith) (by linarith)
  have e : 2 / Real.pi * ((p : ℕ) * th m / 2) = (p : ℕ) / ((m : ℝ) + 1) := by
    unfold th; have := Real.pi_pos.ne'; field_simp
  rw [e] at s
  have c := Real.cos_sq ((p : ℕ) * th m / 2)
  have d := Real.sin_sq_add_cos_sq ((p : ℕ) * th m / 2)
  rw [show 2 * (((p : ℕ) : ℝ) * th m / 2) = (p : ℕ) * th m by ring] at c
  have t := pow_le_pow_left₀ (by positivity) s 2
  rw [div_pow] at t
  unfold mu1
  rw [mul_div_assoc]; linarith

theorem sum_cn_sq (p : Fin (m + 1)) : ((m : ℝ) + 1) / 2 ≤ ∑ k, cn m p k ^ 2 := by
  by_cases h : (p : ℕ) = 0
  · have : ∀ k, cn m p k = 1 := fun k => by unfold cn; rw [h]; simp
    simp only [this]; simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨x, hx⟩ : ∃ x, x = (p : ℕ) * th m / 2 := ⟨_, rfl⟩
  have e : ∀ k, cn m p k ^ 2 = 1 / 2 + Real.cos ((2 * (k : ℕ) + 1) * (2 * x)) / 2 := fun k => by
    unfold cn; rw [Real.cos_sq, hx]; congr 3; ring
  have pp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have pl : ((p : ℕ) : ℝ) < m + 1 := by exact_mod_cast p.2
  have tm : ((m : ℝ) + 1) * th m = Real.pi := by unfold th; field_simp
  have sp : 0 < Real.sin (2 * x) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hx]; have := th_pos m; positivity
    · rw [hx, ← tm]; have := mul_lt_mul_of_pos_right pl (th_pos m); linarith
  have T : ∀ n : ℕ, (∑ k ∈ range n, Real.cos ((2 * (k : ℕ) + 1) * (2 * x))) * (2 * Real.sin (2 * x))
      = Real.sin (2 * n * (2 * x)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih]
      have a : 2 * ((n + 1 : ℕ) : ℝ) * (2 * x) = (2 * n + 1) * (2 * x) + 2 * x := by push_cast; ring
      have b : 2 * (n : ℝ) * (2 * x) = (2 * n + 1) * (2 * x) - 2 * x := by ring
      rw [a, b, Real.sin_add, Real.sin_sub]; ring
  have z : ∑ k : Fin (m + 1), Real.cos ((2 * (k : ℕ) + 1) * (2 * x)) = 0 := by
    have t := T (m + 1)
    have e : 2 * ((m + 1 : ℕ) : ℝ) * (2 * x) = ((2 * (p : ℕ) : ℕ) : ℝ) * Real.pi := by
      rw [← tm, hx]; push_cast; ring
    rw [e, Real.sin_nat_mul_pi, ← Fin.sum_univ_eq_sum_range (fun k => Real.cos ((2 * (k : ℕ) + 1) * (2 * x)))] at t
    exact (mul_eq_zero.1 t).resolve_right (by positivity)
  simp only [e, sum_add_distrib, ← sum_div, z]
  simp [div_eq_mul_inv]

/-- Orthonormal cosine basis with a uniform bound. -/
theorem cos_basis (m : ℕ) : ∃ C : Fin (m + 1) → Fin (m + 1) → ℝ,
    (∀ p q, ∑ k, C p k * C q k = if p = q then 1 else 0) ∧ (∀ p k, dv (gr (C p)) k = mu1 m p * C p k) ∧
    (∀ p k, C p k ^ 2 ≤ 2 / ((m : ℝ) + 1)) ∧ ∃ c, ∀ k, C 0 k = c := by
  have mp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have pos : ∀ p : Fin (m + 1), 0 < ∑ k, cn m p k ^ 2 := fun p => (by positivity : (0 : ℝ) < (m + 1) / 2).trans_le (sum_cn_sq p)
  obtain ⟨N, hN⟩ : ∃ N : Fin (m + 1) → ℝ, N = fun p => (√(∑ k, cn m p k ^ 2))⁻¹ := ⟨_, rfl⟩
  have N2 : ∀ p, N p ^ 2 = (∑ k, cn m p k ^ 2)⁻¹ := fun p => by
    rw [hN]; dsimp only; rw [inv_pow, Real.sq_sqrt (pos p).le]
  refine ⟨fun p k => N p * cn m p k, fun p q => ?_, fun p k => ?_, fun p k => ?_, N 0, fun k => ?_⟩
  · have e : ∀ i, N p * cn m p i * (N q * cn m q i) = N p * N q * (cn m p i * cn m q i) := fun i => by ring
    simp only [e, ← mul_sum]
    split_ifs with h
    · subst h
      simp only [← sq (cn m p _)]
      rw [← sq, N2, inv_mul_cancel₀ (pos p).ne']
    · have s : ∑ k, dv (gr (cn m p)) k * cn m q k = ∑ k, dv (gr (cn m q)) k * cn m p k := by
        simp only [mul_comm (dv _ _)]
        rw [dv_adj, dv_adj]; exact sum_congr rfl fun _ _ => mul_comm _ _
      simp only [dv_gr_cn] at s
      have x1 : ∑ i, mu1 m p * cn m p i * cn m q i = mu1 m p * ∑ i, cn m p i * cn m q i := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have x2 : ∑ i, mu1 m q * cn m q i * cn m p i = mu1 m q * ∑ i, cn m p i * cn m q i := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [x1, x2] at s
      have z : ∑ i, cn m p i * cn m q i = 0 := by
        by_contra hz; exact h (mu1_inj (mul_right_cancel₀ hz s))
      rw [z, mul_zero]
  · have : gr (fun k => N p * cn m p k) = fun i => N p * gr (cn m p) i := by
      funext i; unfold gr; ring
    rw [this, dv_smul, dv_gr_cn]; ring
  · dsimp only
    rw [mul_pow, N2]
    have c1 : cn m p k ^ 2 ≤ 1 := by unfold cn; exact Real.cos_sq_le_one _
    calc _ ≤ (((m : ℝ) + 1) / 2)⁻¹ * 1 :=
          mul_le_mul (inv_anti₀ (by positivity) (sum_cn_sq p)) c1 (sq_nonneg _) (by positivity)
      _ = _ := by rw [mul_one, inv_div]
  · dsimp only; unfold cn; simp

/-! ### The lattice sum -/

noncomputable def wt (n : ℕ) : ℝ := (1 + (n : ℝ) ^ 2) ^ (-(2 / 3) : ℝ)

theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by unfold wt; positivity

theorem wt_summable : Summable wt := by
  have h : Summable fun n : ℕ => (2 : ℝ) ^ (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) :=
    (((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-(4 / 3) : ℝ) < -1)))).mul_left _
  refine Summable.of_nonneg_of_le wt_nonneg (fun n => ?_) h
  have np : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have e : (2 : ℝ) ^ (2 / 3 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) = (((n + 1 : ℕ) : ℝ) ^ 2 / 2) ^ (-(2 / 3) : ℝ) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul np.le]; norm_num
  rw [e]
  unfold wt
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
  push_cast; nlinarith [sq_nonneg ((n : ℝ) - 1)]

theorem lattice_term (p q r : ℕ) (h : 1 ≤ p + q + r) :
    1 / ((p : ℝ) ^ 2 + q ^ 2 + r ^ 2) ^ 2 ≤ 4 * (wt p * wt q * wt r) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (p : ℝ) ^ 2 + q ^ 2 + r ^ 2 := ⟨_, rfl⟩
  have s1 : 1 ≤ s := by
    have : 1 ≤ p ^ 2 + q ^ 2 + r ^ 2 := by
      by_contra hc
      have : p ^ 2 = 0 ∧ q ^ 2 = 0 ∧ r ^ 2 = 0 := by omega
      obtain ⟨a, b, c⟩ := this
      have a := pow_eq_zero_iff two_ne_zero |>.1 a
      have b := pow_eq_zero_iff two_ne_zero |>.1 b
      have c := pow_eq_zero_iff two_ne_zero |>.1 c
      omega
    rw [hs]; exact_mod_cast this
  have w : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ s → (1 + s) ^ (-(2 / 3) : ℝ) ≤ wt n := fun n hn => by
    unfold wt; exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have wp := w p (by rw [hs]; nlinarith [sq_nonneg (q : ℝ), sq_nonneg (r : ℝ)])
  have wq := w q (by rw [hs]; nlinarith [sq_nonneg (p : ℝ), sq_nonneg (r : ℝ)])
  have wr := w r (by rw [hs]; nlinarith [sq_nonneg (q : ℝ), sq_nonneg (p : ℝ)])
  have z : (0 : ℝ) ≤ (1 + s) ^ (-(2 / 3) : ℝ) := by positivity
  have t := mul_le_mul (mul_le_mul wp wq z (wt_nonneg p)) wr z (mul_nonneg (wt_nonneg p) (wt_nonneg q))
  have e : (1 + s) ^ (-(2 / 3) : ℝ) * (1 + s) ^ (-(2 / 3) : ℝ) * (1 + s) ^ (-(2 / 3) : ℝ) = 1 / (1 + s) ^ 2 := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      show (-(2 / 3) + -(2 / 3) + -(2 / 3) : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, one_div]
    rfl
  rw [e] at t
  rw [← hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by norm_num))
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### Solving the Poisson equation -/

theorem lap_eq (f : Vx m → ℝ) (v : Vx m) : dvg (dgr f) v = dv (gr fun i => f (i, v.2.1, v.2.2)) v.1
    + dv (gr fun j => f (v.1, j, v.2.2)) v.2.1 + dv (gr fun k => f (v.1, v.2.1, k)) v.2.2 := rfl

theorem gr_smul (c : ℝ) (f : Fin (m + 1) → ℝ) : gr (fun k => c * f k) = fun i => c * gr f i := by
  funext i; unfold gr; ring

theorem gr_sum {ι : Type*} (s : Finset ι) (f : ι → Fin (m + 1) → ℝ) :
    gr (fun k => ∑ a ∈ s, f a k) = fun i => ∑ a ∈ s, gr (f a) i := by
  funext i; unfold gr; rw [← sum_sub_distrib]

theorem lap_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Vx m → ℝ) (v : Vx m) :
    dvg (dgr fun x => ∑ a ∈ s, c a * f a x) v = ∑ a ∈ s, c a * dvg (dgr (f a)) v := by
  simp only [lap_eq, gr_sum, dv_sum, gr_smul, dv_smul]
  rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

/-- **Poisson equation with a uniform sup bound.** -/
theorem poisson : ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (g : Vx m → ℝ), ∑ v, g v = 0 →
    ∃ φ : Vx m → ℝ, (∀ v, dvg (dgr φ) v = g v) ∧ ∀ v, φ v ^ 2 ≤ K * (m + 1) * ∑ v, g v ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑' n, wt n := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; exact tsum_nonneg wt_nonneg
  refine ⟨2 * T ^ 3 + 1, by positivity, fun m g hg => ?_⟩
  obtain ⟨C, oC, eC, bC, c0, hc0⟩ := cos_basis m
  have mp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Vx m) (Vx m) ℝ, M = fun w v => C w.1 v.1 * (C w.2.1 v.2.1 * C w.2.2 v.2.2) := ⟨_, rfl⟩
  have h1 : M * Mᵀ = 1 := by
    ext w w'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply, hM]
    rw [sum_vx]
    calc _ = (∑ i, C w.1 i * C w'.1 i) * ((∑ j, C w.2.1 j * C w'.2.1 j) * ∑ k, C w.2.2 k * C w'.2.2 k) := by
          rw [sum_mul_sum, sum_mul_sum] ; simp only [mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      _ = _ := by
          rw [oC, oC, oC]
          by_cases a : w.1 = w'.1 <;> by_cases b : w.2.1 = w'.2.1 <;> by_cases c : w.2.2 = w'.2.2 <;>
            simp [a, b, c, Prod.ext_iff]
  have h2 := mul_eq_one_comm.1 h1
  obtain ⟨μ, hμ⟩ : ∃ μ : Vx m → ℝ, μ = fun w => mu1 m w.1 + mu1 m w.2.1 + mu1 m w.2.2 := ⟨_, rfl⟩
  have eM : ∀ w v, dvg (dgr (M w)) v = μ w * M w v := fun w v => by
    have a1 : (fun i => M w (i, v.2.1, v.2.2)) = fun i => (C w.2.1 v.2.1 * C w.2.2 v.2.2) * C w.1 i := by
      funext i; rw [hM]; dsimp only; ring
    have a2 : (fun j => M w (v.1, j, v.2.2)) = fun j => (C w.1 v.1 * C w.2.2 v.2.2) * C w.2.1 j := by
      funext i; rw [hM]; dsimp only; ring
    have a3 : (fun k => M w (v.1, v.2.1, k)) = fun k => (C w.1 v.1 * C w.2.1 v.2.1) * C w.2.2 k := by
      funext i; rw [hM]; dsimp only; ring
    rw [lap_eq, a1, a2, a3]
    simp only [gr_smul, dv_smul, eC]
    rw [hμ, hM]; dsimp only; ring
  obtain ⟨G, hG⟩ : ∃ G : Vx m → ℝ, G = M *ᵥ g := ⟨_, rfl⟩
  have G2 : ∑ w, G w ^ 2 = ∑ v, g v ^ 2 := by
    calc _ = G ⬝ᵥ G := sum_congr rfl fun _ _ => sq _
      _ = g ⬝ᵥ (Mᵀ * M) *ᵥ g := by rw [hG, ← mulVec_mulVec, dotProduct_mulVec g, vecMul_transpose]
      _ = _ := by rw [h2, one_mulVec]; exact sum_congr rfl fun _ _ => (sq _).symm
  have G0 : G 0 = 0 := by
    have : ∀ v, M 0 v = c0 * (c0 * c0) := fun v => by
      rw [hM]; exact congr (congrArg _ (hc0 _)) (congr (congrArg _ (hc0 _)) (hc0 _))
    calc G 0 = ∑ v, M 0 v * g v := by rw [hG]; rfl
      _ = 0 := by simp only [this, ← mul_sum, hg, mul_zero]
  have inv : ∀ v, ∑ w, G w * M w v = g v := fun v => by
    calc _ = (Mᵀ *ᵥ G) v := sum_congr rfl fun w _ => mul_comm _ _
      _ = _ := by rw [hG, mulVec_mulVec, h2, one_mulVec]
  have μge : ∀ w : Vx m, 4 * (((w.1 : ℕ) : ℝ) ^ 2 + ((w.2.1 : ℕ) : ℝ) ^ 2 + ((w.2.2 : ℕ) : ℝ) ^ 2) / ((m : ℝ) + 1) ^ 2 ≤ μ w := fun w => by
    have a := mu1_ge w.1; have b := mu1_ge w.2.1; have c := mu1_ge w.2.2
    rw [hμ]; dsimp only
    calc _ = _ := by rw [mul_add, mul_add, add_div, add_div]
      _ ≤ _ := add_le_add (add_le_add a b) c
  have nz : ∀ w : Vx m, w ≠ 0 → 1 ≤ (w.1 : ℕ) + (w.2.1 : ℕ) + (w.2.2 : ℕ) := fun w hw => by
    by_contra hc
    exact hw (Prod.ext (Fin.ext (show (w.1 : ℕ) = 0 by omega))
      (Prod.ext (Fin.ext (show (w.2.1 : ℕ) = 0 by omega)) (Fin.ext (show (w.2.2 : ℕ) = 0 by omega))))
  have sq1 : ∀ w : Vx m, w ≠ 0 → 0 < ((w.1 : ℕ) : ℝ) ^ 2 + ((w.2.1 : ℕ) : ℝ) ^ 2 + ((w.2.2 : ℕ) : ℝ) ^ 2 := fun w hw => by
    have := nz w hw
    rcases Nat.eq_zero_or_pos (w.1 : ℕ) with a | a
    · rcases Nat.eq_zero_or_pos (w.2.1 : ℕ) with b | b
      · have : 0 < (w.2.2 : ℕ) := by omega
        positivity
      · positivity
    · positivity
  have μpos : ∀ w : Vx m, w ≠ 0 → 0 < μ w := fun w hw => by
    have := sq1 w hw
    exact lt_of_lt_of_le (by positivity) (μge w)
  refine ⟨fun x => ∑ w, (G w / μ w) * M w x, fun v => ?_, fun v => ?_⟩
  · rw [lap_sum, ← inv v]
    refine sum_congr rfl fun w _ => ?_
    rw [eM]
    by_cases hw : w = 0
    · rw [hw, G0]; simp
    · have := (μpos w hw).ne'; field_simp
  · have cs := sum_mul_sq_le_sq_mul_sq univ G fun w => if w = 0 then 0 else M w v / μ w
    have e : ∑ w, G w / μ w * M w v = ∑ w, G w * (if w = 0 then 0 else M w v / μ w) :=
      sum_congr rfl fun w _ => by
        by_cases hw : w = 0
        · rw [hw, G0]; simp
        · rw [if_neg hw]; ring
    dsimp only
    rw [e]
    refine cs.trans ?_
    rw [G2, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    have M2 : ∀ w, M w v ^ 2 ≤ (2 / ((m : ℝ) + 1)) ^ 3 := fun w => by
      rw [hM]; dsimp only
      rw [mul_pow, mul_pow]
      calc _ ≤ 2 / ((m : ℝ) + 1) * (2 / ((m : ℝ) + 1) * (2 / ((m : ℝ) + 1))) :=
            mul_le_mul (bC _ _) (mul_le_mul (bC _ _) (bC _ _) (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    have tm : ∀ w : Vx m, (if w = 0 then 0 else M w v / μ w) ^ 2
        ≤ 2 * ((m : ℝ) + 1) * (wt w.1 * wt w.2.1 * wt w.2.2) := fun w => by
      by_cases hw : w = 0
      · rw [if_pos hw]
        have := wt_nonneg w.1; have := wt_nonneg w.2.1; have := wt_nonneg w.2.2
        rw [zero_pow two_ne_zero]; positivity
      · rw [if_neg hw, div_pow]
        have l := lattice_term w.1 w.2.1 w.2.2 (nz w hw)
        have s0 := sq1 w hw
        have u := μge w
        obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ((w.1 : ℕ) : ℝ) ^ 2 + ((w.2.1 : ℕ) : ℝ) ^ 2 + ((w.2.2 : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
        rw [← hs] at l s0 u
        calc _ ≤ (2 / ((m : ℝ) + 1)) ^ 3 / (4 * s / ((m : ℝ) + 1) ^ 2) ^ 2 :=
              div_le_div₀ (by positivity) (M2 w) (by positivity) (pow_le_pow_left₀ (by positivity) u 2)
          _ = ((m : ℝ) + 1) / 2 * (1 / s ^ 2) := by field_simp; norm_num
          _ ≤ ((m : ℝ) + 1) / 2 * (4 * (wt w.1 * wt w.2.1 * wt w.2.2)) := mul_le_mul_of_nonneg_left l (by positivity)
          _ = _ := by ring
    have st : ∑ i : Fin (m + 1), wt i ≤ T := by
      rw [Fin.sum_univ_eq_sum_range wt, hT]; exact wt_summable.sum_le_tsum _ fun n _ => wt_nonneg n
    have s0 : 0 ≤ ∑ i : Fin (m + 1), wt i := sum_nonneg fun _ _ => wt_nonneg _
    calc _ ≤ ∑ w : Vx m, 2 * ((m : ℝ) + 1) * (wt w.1 * wt w.2.1 * wt w.2.2) := sum_le_sum fun w _ => tm w
      _ = 2 * ((m : ℝ) + 1) * (∑ i : Fin (m + 1), wt i) ^ 3 := by
          rw [← mul_sum, sum_vx]; congr 1
          simp only [← mul_sum, ← sum_mul]; ring
      _ ≤ 2 * ((m : ℝ) + 1) * T ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 st 3) (by positivity)
      _ ≤ _ := by nlinarith

end P4
