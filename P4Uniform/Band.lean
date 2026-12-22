import P4Uniform.TopEig
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stability of a band of rank six

`T` is a compact symmetric operator with approximate eigenvectors `g` (value `1`) and `w j` (value `ρ`,
six of them), and a quadratic bound by `ρ' < ρ` on the rest. Then `T` has exactly six eigenvalues near `ρ`,
counted with multiplicity, and the projection on their eigenvectors is close to the projection on `w`.
No resolvent or functional calculus is used.
-/

open Finset

namespace P4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- An approximate eigenvector gives an eigenvalue nearby. -/
theorem near_eig {T : H →L[ℝ] H} (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (hT : IsCompactOperator T) {c k : ℝ}
    (hk : 0 ≤ k) (hkc : k < c) {w : H} (hw : w ≠ 0) (h : ‖T w - c • w‖ ≤ k * ‖w‖) :
    ∃ (l : ℝ) (f : H), f ≠ 0 ∧ T f = l • f ∧ |l - c| ≤ k := by
  obtain ⟨A, hA⟩ : ∃ A : H →L[ℝ] H, A = (2 * c) • T - T ∘L T := ⟨_, rfl⟩
  have eA : ∀ x, A x = (2 * c) • T x - T (T x) := fun x => by rw [hA]; rfl
  have q : ∀ x, ⟪A x, x⟫ = c ^ 2 * ‖x‖ ^ 2 - ‖T x - c • x‖ ^ 2 := fun x => by
    rw [eA, inner_sub_left, real_inner_smul_left, hs (T x) x, real_inner_self_eq_norm_sq, @norm_sub_sq_real,
      norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have As : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y => by
    rw [eA, eA, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs, hs, hs]
  have Ac : IsCompactOperator A := by
    rw [hA]; exact (hT.smul (2 * c)).sub (hT.comp_clm T)
  have wp : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  have lo : c ^ 2 - k ^ 2 ≤ lev A := by
    have a := lev_bound A w
    rw [q] at a
    have b : ‖T w - c • w‖ ^ 2 ≤ k ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    exact le_of_mul_le_mul_right (by linarith) wp
  have pos : 0 < c ^ 2 - k ^ 2 := by nlinarith
  obtain ⟨f, hf, e⟩ := lev_eig As Ac (pos.trans_le lo)
  have fp : 0 < ‖f‖ ^ 2 := pow_pos (norm_pos_iff.2 hf) 2
  have up : lev A ≤ c ^ 2 := by
    have a := q f
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq] at a
    exact le_of_mul_le_mul_right (by nlinarith [sq_nonneg ‖T f - c • f‖]) fp
  obtain ⟨t, ht⟩ : ∃ t, t = √(c ^ 2 - lev A) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have t2 : t ^ 2 = c ^ 2 - lev A := by rw [ht, Real.sq_sqrt (by linarith)]
  have tk : t ≤ k := by nlinarith
  -- `(T - c)² f = t² f`
  have e2 : T (T f) = (2 * c) • T f - (c ^ 2 - t ^ 2) • f := by
    rw [t2, sub_sub_cancel, ← e, eA]; abel
  by_cases h0 : T f - c • f + t • f = 0
  · refine ⟨c - t, f, hf, ?_, by rw [abs_le]; constructor <;> linarith⟩
    rw [sub_smul, ← sub_eq_zero, ← h0]; abel
  · refine ⟨c + t, _, h0, ?_, by rw [abs_le]; constructor <;> linarith⟩
    simp only [map_add, map_sub, map_smul, e2]
    module

/-- Data of an approximate band. `δ = θ γ`. -/
structure Band (T : H →L[ℝ] H) (V : H → Prop) (g : H) {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → H)
    (r r' γ δ R θ : ℝ) : Prop where
  symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫
  cpt : IsCompactOperator T
  hV : ∀ (l : ℝ) f, l ≠ 0 → T f = l • f → V f
  card : Fintype.card κ = 6
  gn : |‖g‖ ^ 2 - 1| ≤ δ
  wn : ∀ i j, |⟪w i, w j⟫ - if i = j then 1 else 0| ≤ δ
  gT : ‖T g - g‖ ≤ δ
  wT : ∀ j, ‖T (w j) - r • w j‖ ≤ δ
  quad : ∀ f, V f → ⟪T f, f⟫ ≤ (r' + δ) * ‖f‖ ^ 2 + (1 - r') * ⟪g, f⟫ ^ 2 + (r - r') * ∑ j, ⟪w j, f⟫ ^ 2
  hγ : 0 < γ
  g1 : r' + γ ≤ r
  g2 : r + γ ≤ 1
  hr' : 1 / 2 ≤ r'
  hR : 1 - r' ≤ R * γ
  hδ : δ = θ * γ
  hθ : 0 < θ
  small : (3 + 28 * R) * θ ≤ 1 / 100

namespace Band

variable {T : H →L[ℝ] H} {V : H → Prop} {g : H} {κ : Type*} [Fintype κ] [DecidableEq κ] {w : κ → H}
  {r r' γ δ R θ : ℝ} (B : Band T V g w r r' γ δ R θ)
include B

theorem R1 : 2 ≤ R := by have := B.hγ; nlinarith [B.g1, B.g2, B.hR]
theorem th : θ ≤ 1 / 5000 := by nlinarith [B.R1, B.small, B.hθ]
theorem γ1 : γ ≤ 1 / 4 := by linarith [B.g1, B.g2, B.hr']
theorem d0 : 0 < δ := by rw [B.hδ]; exact mul_pos B.hθ B.hγ
theorem dθ : δ ≤ θ := by rw [B.hδ]; nlinarith [B.γ1, B.hθ]
theorem d1 : δ ≤ 1 / 5000 := B.dθ.trans B.th

theorem wsq (j : κ) : ‖w j‖ ^ 2 ≤ 1 + δ := by
  have := (abs_le.1 (B.wn j j)).2
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at this; linarith

theorem wle (j : κ) : ‖w j‖ ≤ 2 := by nlinarith [B.wsq j, B.d1, norm_nonneg (w j)]
theorem gle : ‖g‖ ≤ 2 := by nlinarith [(abs_le.1 B.gn).2, B.d1, norm_nonneg g]

/-- Overlaps of an exact and an approximate eigenvector. -/
theorem ov {f u : H} {l a : ℝ} (hf : ‖f‖ = 1) (h : T f = l • f) (hu : ‖T u - a • u‖ ≤ δ) :
    |(l - a) * ⟪u, f⟫| ≤ δ := by
  have e : (l - a) * ⟪u, f⟫ = ⟪T u - a • u, f⟫ := by
    rw [inner_sub_left, B.symm, h, real_inner_smul_right, real_inner_smul_left]; ring
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hf, mul_one]; exact hu

/-- Eigenvectors in the window lie close to the span of `w`. -/
theorem win {f : H} {l : ℝ} (hf : ‖f‖ = 1) (h : T f = l • f) (h1 : r' + γ / 2 ≤ l) (h2 : l ≤ 1 - γ / 2) :
    1 - (3 + 28 * R) * θ ≤ ∑ j, ⟪w j, f⟫ ^ 2 := by
  have hγ := B.hγ; have hθ := B.hθ; have R1 := B.R1; have th := B.th; have d0 := B.d0
  have hv := B.hV l f (by linarith [B.hr']) h
  have q := B.quad f hv
  rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, hf] at q
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ⟪w j, f⟫ ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact sum_nonneg fun _ _ => sq_nonneg _
  rw [← hS] at q ⊢
  have p : ⟪g, f⟫ ^ 2 ≤ 4 * θ ^ 2 := by
    have := B.ov hf h (u := g) (a := 1) (by rw [one_smul]; exact B.gT)
    rw [B.hδ, abs_mul, abs_of_nonpos (by linarith : l - 1 ≤ 0)] at this
    have a : |⟪g, f⟫| ≤ 2 * θ := by
      have := abs_nonneg ⟪g, f⟫
      refine le_of_mul_le_mul_left ?_ hγ
      nlinarith
    rw [← sq_abs]; nlinarith [abs_nonneg ⟪g, f⟫]
  have rr : r - r' ≤ R * γ := by linarith [B.hR, B.g2]
  have p2 : (1 - r') * ⟪g, f⟫ ^ 2 ≤ R * γ * (4 * θ ^ 2) :=
    mul_le_mul B.hR p (sq_nonneg _) (by positivity)
  have t2 : R * γ * (4 * θ ^ 2) ≤ γ * (1 / 100) := by
    have : R * θ ≤ 1 / 100 := by nlinarith [B.small]
    calc _ = γ * (R * θ * (4 * θ)) := by ring
      _ ≤ γ * (1 / 100 * 1) := by gcongr; linarith
      _ = _ := by ring
  have dg : δ ≤ γ / 5000 := by rw [B.hδ]; nlinarith
  have S1 : 1 ≤ 4 * R * S := by
    have : (r - r') * S ≤ R * γ * S := mul_le_mul_of_nonneg_right rr S0
    refine le_of_mul_le_mul_left ?_ hγ
    nlinarith
  have l2 : (l - r) ^ 2 * S ≤ 6 * δ ^ 2 := by
    rw [hS, mul_sum]
    calc _ ≤ ∑ _j : κ, δ ^ 2 := sum_le_sum fun j _ => by
          rw [← mul_pow, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (B.ov hf h (B.wT j)) 2
      _ = _ := by rw [sum_const, card_univ, B.card]; norm_num
  have l3 : (l - r) ^ 2 ≤ (24 * R) * δ ^ 2 := by
    calc _ ≤ (l - r) ^ 2 * (4 * R * S) := le_mul_of_one_le_right (sq_nonneg _) S1
      _ = 4 * R * ((l - r) ^ 2 * S) := by ring
      _ ≤ 4 * R * (6 * δ ^ 2) := by gcongr
      _ = _ := by ring
  have l4 : r - l ≤ (1 + 24 * R) * δ := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have : (r - l) ^ 2 = (l - r) ^ 2 := by ring
    rw [this, mul_pow]
    refine l3.trans ?_
    gcongr; nlinarith
  have rp : γ ≤ r - r' := by linarith [B.g1]
  have fin : (r - r') * (1 - (3 + 28 * R) * θ) ≤ (r - r') * S := by
    have x1 : γ * ((3 + 28 * R) * θ) ≤ (r - r') * ((3 + 28 * R) * θ) :=
      mul_le_mul_of_nonneg_right rp (by positivity)
    have x2 : R * γ * (4 * θ ^ 2) ≤ γ * (4 * R * θ) := by
      calc _ = γ * (4 * R * θ) * θ := by ring
        _ ≤ γ * (4 * R * θ) * 1 := by gcongr; linarith
        _ = _ := mul_one _
    rw [B.hδ] at q l4
    nlinarith
  exact le_of_mul_le_mul_left fin (by linarith)

/-- At most six orthonormal eigenvectors in the window. -/
theorem upper {f : Fin 7 → H} (ho : Orthonormal ℝ f) (h : ∀ i, ∃ l, T (f i) = l • f i ∧ r' + γ / 2 ≤ l
    ∧ l ≤ 1 - γ / 2) : False := by
  have a : ∀ i, 1 - (3 + 28 * R) * θ ≤ ∑ j, ⟪w j, f i⟫ ^ 2 := fun i => by
    obtain ⟨l, h1, h2, h3⟩ := h i
    exact B.win (ho.1 i) h1 h2 h3
  have b : ∀ j, ∑ i, ⟪w j, f i⟫ ^ 2 ≤ 1 + δ := fun j => by
    have := ho.sum_inner_products_le (w j) (s := univ)
    refine le_trans (le_of_eq ?_) (this.trans (B.wsq j))
    exact sum_congr rfl fun i _ => by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  have c := sum_le_sum fun (i : Fin 7) (_ : i ∈ univ) => a i
  have d := sum_le_sum fun (j : κ) (_ : j ∈ univ) => b j
  rw [sum_comm, ] at d
  simp only [sum_const, card_univ, Fintype.card_fin, B.card, nsmul_eq_mul] at c d
  have := B.small; have := B.d1
  push_cast at c d
  linarith

/-- Combinations of `w`. -/
theorem comb (c : κ → ℝ) : (1 - 6 * δ) * ∑ j, c j ^ 2 ≤ ‖∑ j, c j • w j‖ ^ 2 ∧
    ‖∑ j, c j • w j‖ ^ 2 ≤ (1 + 6 * δ) * ∑ j, c j ^ 2 ∧
    ‖T (∑ j, c j • w j) - r • ∑ j, c j • w j‖ ≤ 3 * δ * √(∑ j, c j ^ 2) := by
  have d0 := B.d0
  have cs : (∑ j, |c j|) ^ 2 ≤ 6 * ∑ j, c j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ)) (f := fun j => |c j|)
    simpa only [sq_abs, card_univ, B.card, Nat.cast_ofNat] using this
  have e : ‖∑ j, c j • w j‖ ^ 2 - ∑ j, c j ^ 2
      = ∑ i, ∑ j, c i * c j * (⟪w i, w j⟫ - if i = j then 1 else 0) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_sub, sum_sub_distrib,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun i _ => sq _
  have a : |‖∑ j, c j • w j‖ ^ 2 - ∑ j, c j ^ 2| ≤ 6 * δ * ∑ j, c j ^ 2 := by
    rw [e]
    calc _ ≤ ∑ i, ∑ j, |c i| * |c j| * δ :=
          (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans <|
            sum_le_sum fun j _ => by rw [abs_mul, abs_mul]; gcongr; exact B.wn i j
      _ = (∑ j, |c j|) ^ 2 * δ := by
          rw [sq, sum_mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by rw [sum_mul]
      _ ≤ 6 * (∑ j, c j ^ 2) * δ := by gcongr
      _ = _ := by ring
  have a' := abs_le.1 a
  refine ⟨by linarith [a'.1], by linarith [a'.2], ?_⟩
  have e2 : T (∑ j, c j • w j) - r • ∑ j, c j • w j = ∑ j, c j • (T (w j) - r • w j) := by
    rw [map_sum, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [map_smul, smul_sub, smul_comm]
  rw [e2]
  have b : ∑ j, |c j| ≤ 3 * √(∑ j, c j ^ 2) := by
    have s0 : 0 ≤ ∑ j, c j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt s0]; linarith
  calc _ ≤ ∑ j, |c j| * δ := (norm_sum_le _ _).trans <| sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_eq_abs]; gcongr; exact B.wT j
    _ = (∑ j, |c j|) * δ := (sum_mul _ _ _).symm
    _ ≤ 3 * √(∑ j, c j ^ 2) * δ := by gcongr
    _ = _ := by ring

/-- One more eigenvector near `r`, orthogonal to fewer than six given ones. -/
theorem step {n : ℕ} (hn : n < 6) {f : Fin n → H} (ho : Orthonormal ℝ f) {l : Fin n → ℝ}
    (h : ∀ i, T (f i) = l i • f i) :
    ∃ (t : ℝ) (u : H), ‖u‖ = 1 ∧ T u = t • u ∧ |t - r| ≤ 4 * δ ∧ ∀ i, ⟪f i, u⟫ = 0 := by
  have d0 := B.d0; have d1 := B.d1
  have r2 : 1 / 2 ≤ r := by linarith [B.hr', B.g1, B.hγ]
  obtain ⟨c, hc0, hc⟩ : ∃ c : κ → ℝ, c ≠ 0 ∧ ∀ i, ⟪f i, ∑ j, c j • w j⟫ = 0 := by
    obtain ⟨L, hL⟩ : ∃ L : (κ → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ c i, L c i = ⟪f i, ∑ j, c j • w j⟫ :=
      ⟨{ toFun := fun c i => ⟪f i, ∑ j, c j • w j⟫
         map_add' := fun a b => by
          funext i; simp only [Pi.add_apply, add_smul, sum_add_distrib, inner_add_right]
         map_smul' := fun a b => by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, real_inner_smul_right,
            RingHom.id_apply] }, fun _ _ => rfl⟩
    have := L.ker_ne_bot_of_finrank_lt (by simp [B.card]; exact hn)
    obtain ⟨c, h1, h2⟩ := (Submodule.ne_bot_iff _).1 this
    exact ⟨c, h2, fun i => by rw [← hL, LinearMap.mem_ker.1 h1]; rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ j, c j • w j := ⟨_, rfl⟩
  obtain ⟨a1, -, a3⟩ := B.comb c
  rw [← hx] at a1 a3 hc
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ j, c j ^ 2 := ⟨_, rfl⟩
  rw [← hs] at a1 a3
  have s0 : 0 < s := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc0
    rw [hs]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ j, by have : c j ≠ 0 := hj; positivity⟩
  have xp : 0 < ‖x‖ := by
    have : 0 < ‖x‖ ^ 2 := lt_of_lt_of_le (mul_pos (by linarith) s0) a1
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at this; norm_num at this
  have a4 : ‖T x - r • x‖ ≤ 4 * δ * ‖x‖ := by
    refine a3.trans ?_
    have : 3 * √s ≤ 4 * ‖x‖ := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, Real.sq_sqrt s0.le, mul_pow]; nlinarith
    nlinarith
  -- deflation
  obtain ⟨P, hP⟩ : ∃ P : H →L[ℝ] H, ∀ y, P y = ∑ i, (l i * ⟪f i, y⟫) • f i :=
    ⟨∑ i, l i • (innerSL ℝ (f i)).smulRight (f i), fun y => by
      simp [smul_smul]⟩
  have Pc : IsCompactOperator P := by
    have e : (P : H → H) = (Fintype.linearCombination ℝ f) ∘ fun y i => l i * ⟪f i, y⟫ := by
      funext y; rw [hP]; rfl
    have cont : Continuous fun y : H => fun i => l i * ⟪f i, y⟫ := by fun_prop
    have L2 : Continuous (Fintype.linearCombination ℝ f) := LinearMap.continuous_of_finiteDimensional _
    have I : IsCompactOperator (id : (Fin n → ℝ) → (Fin n → ℝ)) :=
      ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, Metric.closedBall_mem_nhds _ one_pos⟩
    obtain ⟨K, hK, hK2⟩ := I
    refine ⟨Fintype.linearCombination ℝ f '' K, hK.image L2, ?_⟩
    have : (fun y : H => fun i => l i * ⟪f i, y⟫) ⁻¹' K ∈ nhds (0 : H) := by
      refine cont.continuousAt.preimage_mem_nhds ?_
      have z : (fun i => l i * ⟪f i, (0 : H)⟫) = 0 := by funext i; simp
      rw [z]; exact hK2
    refine Filter.mem_of_superset this fun y hy => ?_
    rw [e]; exact ⟨_, hy, rfl⟩
  have Ps : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫ := fun x y => by
    rw [hP, hP, sum_inner, inner_sum]
    exact sum_congr rfl fun i _ => by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (f i)]; ring
  have Pf : ∀ i, P (f i) = l i • f i := fun i => by
    rw [hP, sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, ho.1 i]; norm_num
    · intro j _ hj; rw [ho.2 hj]; simp
    · simp
  have Px : ∀ y, (∀ i, ⟪f i, y⟫ = 0) → P y = 0 := fun y hy => by rw [hP]; simp [hy]
  obtain ⟨t, u, u0, ue, ut⟩ := near_eig (T := T - P) (fun x y => by
    simp only [_root_.sub_apply, inner_sub_left, inner_sub_right, B.symm, Ps]) (B.cpt.sub Pc)
    (by positivity) (by linarith : 4 * δ < r) (norm_pos_iff.1 xp)
    (by rw [_root_.sub_apply, Px x hc, sub_zero]; exact a4)
  have t0 : t ≠ 0 := fun h => by
    rw [h] at ut; have := (abs_le.1 ut).1; linarith
  have uo : ∀ i, ⟪f i, u⟫ = 0 := fun i => by
    have e : t * ⟪f i, u⟫ = 0 := by
      rw [← real_inner_smul_right, ← ue, _root_.sub_apply, inner_sub_right, ← B.symm, ← Ps, h, Pf, sub_self]
    exact (mul_eq_zero.1 e).resolve_left t0
  rw [_root_.sub_apply, Px u uo, sub_zero] at ue
  have un := norm_pos_iff.2 u0
  refine ⟨t, ‖u‖⁻¹ • u, ?_, ?_, ut, fun i => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ un.ne']
  · rw [map_smul, ue, smul_comm]
  · rw [real_inner_smul_right, uo, mul_zero]

theorem snoc {n : ℕ} {f : Fin n → H} (ho : Orthonormal ℝ f) {u : H} (hu : ‖u‖ = 1)
    (h : ∀ i, ⟪f i, u⟫ = 0) : Orthonormal ℝ (Fin.snoc f u : Fin (n + 1) → H) := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact hu
    · rw [Fin.snoc_castSucc]; exact ho.1 i
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]; exact h j
    · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact h i
    · intro hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ho.2 fun e => hij (by rw [e])

theorem exists_n (n : ℕ) (hn : n ≤ 6) : ∃ (f : Fin n → H) (l : Fin n → ℝ), Orthonormal ℝ f ∧
    ∀ i, T (f i) = l i • f i ∧ |l i - r| ≤ 4 * δ := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨f, l, ho, h⟩ := ih (by omega)
    obtain ⟨t, u, a, b, c, d⟩ := B.step (by omega) ho fun i => (h i).1
    refine ⟨Fin.snoc f u, Fin.snoc l t, B.snoc ho a d, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; exact ⟨b, c⟩
    · simp only [Fin.snoc_castSucc]; exact h i

/-- **Rank six.** -/
theorem rank : ∃ (f : Fin 6 → H) (l : Fin 6 → ℝ), Orthonormal ℝ f ∧
    (∀ i, T (f i) = l i • f i ∧ |l i - r| ≤ 4 * δ) ∧
    ∀ t u, T u = t • u → r' + γ / 2 ≤ t → t ≤ 1 - γ / 2 → u = ∑ i, ⟪f i, u⟫ • f i := by
  obtain ⟨f, l, ho, h⟩ := B.exists_n 6 le_rfl
  refine ⟨f, l, ho, h, fun t u hu h1 h2 => ?_⟩
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, v = u - ∑ i, ⟪f i, u⟫ • f i := ⟨_, rfl⟩
  have v0 : v ≠ 0 := by rw [hv]; exact sub_ne_zero.2 hne
  have vo : ∀ i, ⟪f i, v⟫ = 0 := fun i => by
    rw [hv, inner_sub_right, ho.inner_right_fintype, sub_self]
  have ve : T v = t • v := by
    rw [hv, map_sub, map_sum, hu, smul_sub, smul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have e : (l i - t) * ⟪f i, u⟫ = 0 := by
      have := B.symm (f i) u
      rw [(h i).1, hu, real_inner_smul_left, real_inner_smul_right] at this; linarith
    rw [map_smul, (h i).1, smul_smul, smul_smul]
    congr 1; linarith
  have vn := norm_pos_iff.2 v0
  have d1 := B.d1
  have dg : δ ≤ γ / 5000 := by rw [B.hδ]; nlinarith [B.th, B.hγ]
  have hγ := B.hγ
  refine B.upper (B.snoc ho (u := ‖v‖⁻¹ • v)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ vn.ne'])
    (fun i => by rw [real_inner_smul_right, vo, mul_zero])) fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    exact ⟨t, by rw [map_smul, ve, smul_comm], h1, h2⟩
  · rw [Fin.snoc_castSucc]
    have := abs_le.1 (h i).2
    exact ⟨l i, (h i).1, by linarith [B.g1], by linarith [B.g2]⟩

/-- **Overlap with the band.** -/
theorem overlap {f : Fin 6 → H} {l : Fin 6 → ℝ} (ho : Orthonormal ℝ f)
    (h : ∀ i, T (f i) = l i • f i ∧ |l i - r| ≤ 4 * δ) {x : H} (hx : ‖x‖ ≤ 3) {j0 : κ} {c e : ℝ}
    (hc : |c| ≤ 1) (he : ∀ j, |⟪w j, x⟫ - if j = j0 then c else 0| ≤ e) (he1 : e ≤ 1 / 100) :
    |∑ i, ⟪f i, x⟫ ^ 2 - c ^ 2|
      ≤ 30 * (3 * √((45 + 28 * R) * θ) + 12 * e) + 12 * ((3 + 28 * R) * θ) := by
  have d0 := B.d0; have d1 := B.d1; have hγ := B.hγ; have R1 := B.R1; have hθ := B.hθ; have sm := B.small
  have dg : δ ≤ γ / 5000 := by rw [B.hδ]; nlinarith [B.th]
  have e0 : 0 ≤ e := (abs_nonneg _).trans (he j0)
  obtain ⟨U, hU⟩ : ∃ U : Fin 6 → κ → ℝ, U = fun i j => ⟪w j, f i⟫ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (3 + 28 * R) * θ := ⟨_, rfl⟩
  have a : ∀ i, 1 - σ ≤ ∑ j, U i j ^ 2 := fun i => by
    have := abs_le.1 (h i).2
    rw [hσ, hU]; exact B.win (ho.1 i) (h i).1 (by linarith [B.g1]) (by linarith [B.g2])
  have b : ∀ j, ∑ i, U i j ^ 2 ≤ 1 + δ := fun j => by
    have := ho.sum_inner_products_le (w j) (s := univ)
    refine le_trans (le_of_eq ?_) (this.trans (B.wsq j))
    exact sum_congr rfl fun i _ => by rw [hU, real_inner_comm, Real.norm_eq_abs, sq_abs]
  have U2 : ∀ i j, |U i j| ≤ 2 := fun i j => by
    rw [hU]; refine (abs_real_inner_le_norm _ _).trans ?_
    rw [ho.1 i, mul_one]; exact B.wle j
  have S7 : ∀ i, ∑ j, U i j ^ 2 ≤ 7 := fun i => by
    calc _ ≤ ∑ _j : κ, (1 + δ) := sum_le_sum fun j _ =>
          (single_le_sum (f := fun i => U i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans (b j)
      _ ≤ _ := by rw [sum_const, card_univ, B.card]; norm_num; linarith
  -- `f i` is close to its projection
  have cl : ∀ i, ‖f i - ∑ j, U i j • w j‖ ≤ √((45 + 28 * R) * θ) := fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    have c2 := (B.comb (U i)).2.1
    have ip : ⟪f i, ∑ j, U i j • w j⟫ = ∑ j, U i j ^ 2 := by
      rw [inner_sum]
      exact sum_congr rfl fun j _ => by
        rw [real_inner_smul_right, real_inner_comm, sq]; simp only [hU]
    rw [@norm_sub_sq_real, ho.1 i, ip]
    have := a i; have := S7 i; have := B.dθ
    have : 6 * δ * ∑ j, U i j ^ 2 ≤ 6 * θ * 7 :=
      mul_le_mul (by linarith) (S7 i) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [hσ] at *
    nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * √((45 + 28 * R) * θ) + 12 * e := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have E1 : E ≤ 2 := by
    have : √((45 + 28 * R) * θ) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [B.th]
    rw [hE]; linarith
  have key : ∀ i, |⟪f i, x⟫ - U i j0 * c| ≤ E := fun i => by
    have e1 : ⟪f i, x⟫ - U i j0 * c = ⟪f i - ∑ j, U i j • w j, x⟫
        + ∑ j, U i j * (⟪w j, x⟫ - if j = j0 then c else 0) := by
      rw [inner_sub_left, sum_inner]
      simp only [real_inner_smul_left, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq',
        mem_univ, if_true]
      ring
    rw [e1, hE]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm (3 : ℝ)]
      exact mul_le_mul (cl i) hx (norm_nonneg _) (Real.sqrt_nonneg _)
    · calc _ ≤ ∑ _j : κ, 2 * e := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul (U2 i j) (he j) (abs_nonneg _) (by norm_num)
        _ = _ := by rw [sum_const, card_univ, B.card]; norm_num; ring
  have k2 : |∑ i, ⟪f i, x⟫ ^ 2 - c ^ 2 * ∑ i, U i j0 ^ 2| ≤ 30 * E := by
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ _i : Fin 6, 5 * E := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => by
          obtain ⟨y, hy⟩ : ∃ y, y = ⟪f i, x⟫ - U i j0 * c := ⟨_, rfl⟩
          have k := key i
          rw [← hy] at k
          have : ⟪f i, x⟫ ^ 2 - c ^ 2 * U i j0 ^ 2 = y * (y + 2 * (U i j0 * c)) := by rw [hy]; ring
          rw [this, abs_mul, mul_comm (5 : ℝ)]
          refine mul_le_mul k ?_ (abs_nonneg _) E0
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have q : |U i j0| * |c| ≤ ‖w j0‖ * 1 := by
            refine mul_le_mul ?_ hc (abs_nonneg _) (norm_nonneg _)
            rw [hU]; refine (abs_real_inner_le_norm _ _).trans ?_
            rw [ho.1 i, mul_one]
          have q2 : ‖w j0‖ ≤ 3 / 2 := by nlinarith [B.wsq j0, norm_nonneg (w j0)]
          linarith
      _ = _ := by simp; ring
  have lo : 1 - 6 * σ - 5 * δ ≤ ∑ i, U i j0 ^ 2 := by
    have x1 := sum_le_sum fun (i : Fin 6) (_ : i ∈ univ) => a i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ j0)] at x1
    have x2 := sum_le_sum fun (j : κ) (_ : j ∈ univ.erase j0) => b j
    rw [sum_const, card_erase_of_mem (mem_univ j0), card_univ, B.card] at x2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at x1 x2
    push_cast at x1 x2
    linarith
  have dσ : 5 * δ ≤ 6 * σ := by rw [hσ]; nlinarith [B.dθ]
  have c1 : c ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hc
  have k3 : |c ^ 2 * ∑ i, U i j0 ^ 2 - c ^ 2| ≤ 12 * σ := by
    rw [show c ^ 2 * ∑ i, U i j0 ^ 2 - c ^ 2 = c ^ 2 * (∑ i, U i j0 ^ 2 - 1) by ring, abs_mul,
      abs_of_nonneg (sq_nonneg c)]
    calc _ ≤ 1 * (12 * σ) := by
          refine mul_le_mul c1 ?_ (abs_nonneg _) zero_le_one
          rw [abs_le]; constructor <;> linarith [b j0]
      _ = _ := one_mul _
  rw [← hE, ← hσ]
  calc _ ≤ _ := abs_sub_le _ (c ^ 2 * ∑ i, U i j0 ^ 2) _
    _ ≤ _ := add_le_add k2 k3

/-- **The top vector.** -/
theorem topv {Ω : H} {l : ℝ} (hn : ‖Ω‖ = 1) (h : T Ω = l • Ω) (hm : ∀ f, ⟪T f, f⟫ ≤ l * ‖f‖ ^ 2)
    (hp : 0 ≤ ⟪g, Ω⟫) : |l - 1| ≤ 2 * δ ∧ ‖Ω - g‖ ^ 2 ≤ 3 * ((3 + 28 * R) * θ) := by
  have d0 := B.d0; have d1 := B.d1; have hγ := B.hγ; have R1 := B.R1; have hθ := B.hθ; have sm := B.small
  have dg : δ ≤ γ / 5000 := by rw [B.hδ]; nlinarith [B.th]
  have gn := abs_le.1 B.gn
  have lo : 1 - 2 * δ ≤ l := by
    have a := hm g
    have b : ‖g‖ ^ 2 - δ * ‖g‖ ≤ ⟪T g, g⟫ := by
      have e : ⟪T g, g⟫ = ‖g‖ ^ 2 + ⟪T g - g, g⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have := neg_le_of_abs_le (abs_real_inner_le_norm (T g - g) g)
      have : ‖T g - g‖ * ‖g‖ ≤ δ * ‖g‖ := mul_le_mul_of_nonneg_right B.gT (norm_nonneg _)
      linarith
    have g3 : 1 / 2 ≤ ‖g‖ := by nlinarith [norm_nonneg g]
    have : δ * ‖g‖ ≤ 2 * δ * ‖g‖ ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg d0.le (norm_nonneg g)) (by linarith : 0 ≤ 2 * ‖g‖ - 1)]
    exact le_of_mul_le_mul_right (by linarith : (1 - 2 * δ) * ‖g‖ ^ 2 ≤ l * ‖g‖ ^ 2) (by positivity)
  have hv := B.hV l Ω (by linarith) h
  have q := B.quad Ω hv
  rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at q
  obtain ⟨p, hpp⟩ : ∃ p, p = ⟪g, Ω⟫ := ⟨_, rfl⟩
  rw [← hpp] at q hp
  have w2 : ∀ j, ⟪w j, Ω⟫ ^ 2 ≤ 4 * θ ^ 2 := fun j => by
    have := B.ov hn h (B.wT j)
    rw [abs_mul, abs_of_nonneg (by linarith [B.g2] : 0 ≤ l - r)] at this
    have a : |⟪w j, Ω⟫| ≤ 2 * θ := by
      have a0 := abs_nonneg ⟪w j, Ω⟫
      refine le_of_mul_le_mul_left ?_ hγ
      have : γ / 2 * |⟪w j, Ω⟫| ≤ (l - r) * |⟪w j, Ω⟫| :=
        mul_le_mul_of_nonneg_right (by linarith [B.g2]) a0
      rw [B.hδ] at *
      linarith
    rw [← sq_abs]; nlinarith [abs_nonneg ⟪w j, Ω⟫]
  have S : ∑ j, ⟪w j, Ω⟫ ^ 2 ≤ 24 * θ ^ 2 := by
    calc _ ≤ ∑ _j : κ, 4 * θ ^ 2 := sum_le_sum fun j _ => w2 j
      _ = _ := by rw [sum_const, card_univ, B.card]; norm_num; ring
  have S' : (r - r') * ∑ j, ⟪w j, Ω⟫ ^ 2 ≤ γ * (24 * R * θ) := by
    calc _ ≤ R * γ * (24 * θ ^ 2) := mul_le_mul (by linarith [B.hR, B.g2]) S
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = γ * (24 * R * θ) * θ := by ring
      _ ≤ γ * (24 * R * θ) * 1 := by gcongr; linarith [B.th]
      _ = _ := mul_one _
  have g1 : γ ≤ 1 - r' := by linarith [B.g1, B.g2]
  have p2 : 1 - (3 + 28 * R) * θ ≤ p ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 - r')
    have x1 : γ * ((3 + 28 * R) * θ) ≤ (1 - r') * ((3 + 28 * R) * θ) :=
      mul_le_mul_of_nonneg_right g1 (by positivity)
    have x2 : 3 * δ ≤ γ * (3 * θ) := by rw [B.hδ]; linarith
    nlinarith [mul_nonneg (mul_nonneg hγ.le (by linarith : 0 ≤ R)) hθ.le]
  have p1 : 1 - (3 + 28 * R) * θ ≤ p := by
    rcases le_total p 1 with h | h
    · nlinarith
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 3 + 28 * R) hθ.le]
  constructor
  · have := B.ov hn h (u := g) (a := 1) (by rw [one_smul]; exact B.gT)
    rw [← hpp, abs_mul, abs_of_nonneg hp] at this
    nlinarith [abs_nonneg (l - 1)]
  · rw [@norm_sub_sq_real, hn, real_inner_comm, ← hpp]
    nlinarith [B.dθ]

end Band

end P4
