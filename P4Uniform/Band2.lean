import P4Uniform.Band

/-!
# Stability of a band of rank six under relative form bounds

As `Band`, but only the quadratic form is controlled: from above on the invariant subspace, from below on the span of
the seven test vectors. No bound on `T w - r w` is needed.
-/

open Finset

namespace P4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- One more eigenvector, orthogonal to given ones, above a test value. -/
theorem defl {T : H →L[ℝ] H} (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (hT : IsCompactOperator T) {n : ℕ} {f : Fin n → H}
    (ho : Orthonormal ℝ f) {l : Fin n → ℝ} (h : ∀ i, T (f i) = l i • f i) {x : H} (x0 : x ≠ 0) (xo : ∀ i, ⟪f i, x⟫ = 0)
    {a : ℝ} (a0 : 0 < a) (hx : a * ‖x‖ ^ 2 ≤ ⟪T x, x⟫) :
    ∃ (t : ℝ) (u : H), ‖u‖ = 1 ∧ T u = t • u ∧ a ≤ t ∧ ∀ i, ⟪f i, u⟫ = 0 := by
  obtain ⟨P, hP⟩ : ∃ P : H →L[ℝ] H, ∀ y, P y = ∑ i, (l i * ⟪f i, y⟫) • f i :=
    ⟨∑ i, l i • (innerSL ℝ (f i)).smulRight (f i), fun y => by simp [smul_smul]⟩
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
  have xp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 x0) 2
  have lo : a ≤ lev (T - P) := by
    have b := lev_bound (T - P) x
    rw [_root_.sub_apply, Px x xo, sub_zero] at b
    exact le_of_mul_le_mul_right (hx.trans b) xp
  obtain ⟨u, u0, ue⟩ := lev_eig (T := T - P) (fun x y => by
    simp only [_root_.sub_apply, inner_sub_left, inner_sub_right, hs, Ps]) (hT.sub Pc) (a0.trans_le lo)
  have uo : ∀ i, ⟪f i, u⟫ = 0 := fun i => by
    have e : lev (T - P) * ⟪f i, u⟫ = 0 := by
      rw [← real_inner_smul_right, ← ue, _root_.sub_apply, inner_sub_right, ← hs, ← Ps, h, Pf, sub_self]
    exact (mul_eq_zero.1 e).resolve_left (a0.trans_le lo).ne'
  rw [_root_.sub_apply, Px u uo, sub_zero] at ue
  have un := norm_pos_iff.2 u0
  refine ⟨_, ‖u‖⁻¹ • u, ?_, ?_, lo, fun i => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ un.ne']
  · rw [map_smul, ue, smul_comm]
  · rw [real_inner_smul_right, uo, mul_zero]

theorem snoc_on {n : ℕ} {f : Fin n → H} (ho : Orthonormal ℝ f) {u : H} (hu : ‖u‖ = 1)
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

/-- Data of the band and its top vector. -/
structure Bd2 (T : H →L[ℝ] H) (V : H → Prop) (g : H) {κ : Type*} [Fintype κ] (w : κ → H) (Ω : H) (l : ℝ)
    (r r' γ δ R θ : ℝ) : Prop where
  symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫
  cpt : IsCompactOperator T
  hV : ∀ (l : ℝ) f, l ≠ 0 → T f = l • f → V f
  card : Fintype.card κ = 6
  nrm : ∀ (c : ℝ) (b : κ → ℝ), ‖c • g + ∑ j, b j • w j‖ ^ 2 ≤ c ^ 2 + ∑ j, b j ^ 2
  low : ∀ (c : ℝ) (b : κ → ℝ), c ^ 2 + r * ∑ j, b j ^ 2 - δ * (c ^ 2 + ∑ j, b j ^ 2) ≤ ⟪T (c • g + ∑ j, b j • w j), c • g + ∑ j, b j • w j⟫
  bes : ∀ f, V f → ⟪g, f⟫ ^ 2 + ∑ j, ⟪w j, f⟫ ^ 2 ≤ ‖f‖ ^ 2
  quad : ∀ f, V f → ⟪T f, f⟫ ≤ (r' + δ) * ‖f‖ ^ 2 + (1 - r') * ⟪g, f⟫ ^ 2 + (r - r') * ∑ j, ⟪w j, f⟫ ^ 2
  Ωn : ‖Ω‖ = 1
  ΩT : T Ω = l • Ω
  Ωm : ∀ f, ⟪T f, f⟫ ≤ l * ‖f‖ ^ 2
  Ωg : 0 ≤ ⟪g, Ω⟫
  hγ : 0 < γ
  g1 : r' + γ ≤ r
  g2 : r + γ ≤ 1
  hr' : 1 / 2 ≤ r'
  hR : 1 - r' ≤ R * γ
  hδ : δ = θ * γ
  hθ : 0 < θ
  small : 100 * (1 + 4 * R) * R * θ ≤ 1

namespace Bd2

variable {T : H →L[ℝ] H} {V : H → Prop} {g : H} {κ : Type*} [Fintype κ] {w : κ → H} {Ω : H} {l : ℝ}
  {r r' γ δ R θ : ℝ} (B : Bd2 T V g w Ω l r r' γ δ R θ)
include B

theorem R2 : 2 ≤ R := by have := B.hγ; nlinarith [B.g1, B.g2, B.hR]
theorem sm1 : 200 * ((1 + 4 * R) * θ) ≤ 1 := by
  have := B.R2; have := B.hθ
  have : 0 ≤ 100 * ((1 + 4 * R) * θ) * (R - 2) := by apply mul_nonneg <;> [positivity; linarith]
  linarith [B.small]
theorem sm2 : 1800 * θ ≤ 1 := by
  have := B.R2; have := B.sm1; have := B.hθ; nlinarith
theorem γ1 : γ ≤ 1 / 4 := by linarith [B.g1, B.g2, B.hr']
theorem d0 : 0 < δ := by rw [B.hδ]; exact mul_pos B.hθ B.hγ
theorem Dg : 200 * ((1 + 4 * R) * δ) ≤ γ := by
  have := mul_le_mul_of_nonneg_right B.sm1 B.hγ.le
  rw [B.hδ]; linarith
theorem dD : δ ≤ (1 + 4 * R) * δ := le_mul_of_one_le_left B.d0.le (by linarith [B.R2])

theorem gle : ‖g‖ ^ 2 ≤ 1 := by simpa using B.nrm 1 0
theorem wle [DecidableEq κ] (j : κ) : ‖w j‖ ^ 2 ≤ 1 := by
  have := B.nrm 0 (Pi.single j 1)
  simpa [Pi.single_apply, ite_smul, ite_pow] using this

theorem lΩ : 1 - δ ≤ l := by
  have a := B.low 1 0
  have b := B.Ωm g
  have c := B.gle
  have d0 := B.d0; have := B.γ1; have := B.sm2; have := B.dD; have := B.Dg
  simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero, one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_pow, mul_one] at a
  by_contra h
  rw [not_le] at h
  rcases le_total 0 l with h0 | h0
  · nlinarith [mul_le_mul_of_nonneg_left c h0]
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sq_nonneg ‖g‖)]

/-- **The top vector.** -/
theorem topv : |l - 1| ≤ δ ∧ ‖Ω - g‖ ^ 2 ≤ 4 * θ := by
  have d0 := B.d0; have lo := B.lΩ; have := B.γ1; have := B.dD; have := B.Dg; have hγ := B.hγ; have hθ := B.hθ
  have hv := B.hV l Ω (by linarith) B.ΩT
  have q := B.quad Ω hv
  have b := B.bes Ω hv
  rw [B.ΩT, real_inner_smul_left, real_inner_self_eq_norm_sq, B.Ωn] at q
  rw [B.Ωn] at b
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪g, Ω⟫ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ⟪w j, Ω⟫ ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have p0 := B.Ωg
  rw [← hp, ← hS] at q b; rw [← hp] at p0
  have g1 := B.g1; have g2 := B.g2
  refine ⟨?_, ?_⟩
  · rw [abs_le]; constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ 1 - r' by linarith) (show 0 ≤ 1 - p ^ 2 - S by linarith), mul_nonneg (show 0 ≤ 1 - r by linarith) S0]
  · have k : 1 - 2 * θ ≤ p ^ 2 := by
      have e : (1 - r) * (1 - p ^ 2) ≤ 2 * δ := by
        nlinarith [mul_nonneg (show 0 ≤ r - r' by linarith) (show 0 ≤ 1 - p ^ 2 - S by linarith)]
      have : γ * (1 - p ^ 2) ≤ γ * (2 * θ) := by
        have : γ * (1 - p ^ 2) ≤ (1 - r) * (1 - p ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        rw [B.hδ] at e; linarith
      linarith [le_of_mul_le_mul_left this hγ]
    have p1 : p ≤ 1 := by nlinarith
    have gl := B.gle
    rw [@norm_sub_sq_real, B.Ωn, real_inner_comm, ← hp]
    nlinarith

/-- Upper bound orthogonally to the top vector. -/
theorem perp {f : H} (hf : V f) (o : ⟪Ω, f⟫ = 0) : ⟪T f, f⟫ ≤ (r' + (1 + 4 * R) * δ) * ‖f‖ ^ 2 + (r - r') * ∑ j, ⟪w j, f⟫ ^ 2 := by
  have q := B.quad f hf
  have t := B.topv.2
  have e : ⟪g, f⟫ = -⟪Ω - g, f⟫ := by rw [inner_sub_left, o]; ring
  have a : ⟪g, f⟫ ^ 2 ≤ 4 * θ * ‖f‖ ^ 2 := by
    rw [e, neg_sq, ← sq_abs]
    calc _ ≤ (‖Ω - g‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖Ω - g‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := by gcongr
  have b : (1 - r') * ⟪g, f⟫ ^ 2 ≤ R * γ * (4 * θ * ‖f‖ ^ 2) :=
    mul_le_mul B.hR a (sq_nonneg _) (mul_nonneg (by linarith [B.R2]) B.hγ.le)
  have c : R * γ * (4 * θ * ‖f‖ ^ 2) = 4 * R * δ * ‖f‖ ^ 2 := by rw [B.hδ]; ring
  linarith

/-- Eigenvectors near `r` lie close to the span of `w`. -/
theorem win {f : H} {t : ℝ} (hf : ‖f‖ = 1) (h : T f = t • f) (o : ⟪Ω, f⟫ = 0) (ht : r - (1 + 4 * R) * δ ≤ t) :
    1 - 2 * ((1 + 4 * R) * θ) ≤ ∑ j, ⟪w j, f⟫ ^ 2 := by
  have := B.dD; have := B.Dg; have hγ := B.hγ; have g1 := B.g1; have d0 := B.d0
  have hv := B.hV t f (by linarith [B.hr']) h
  have q := B.perp hv o
  have b := B.bes f hv
  rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, hf] at q
  rw [hf] at b
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ⟪w j, f⟫ ^ 2 := ⟨_, rfl⟩
  rw [← hS] at q b ⊢
  have S1 : S ≤ 1 := by nlinarith [sq_nonneg ⟪g, f⟫]
  have : γ * (1 - S) ≤ γ * (2 * ((1 + 4 * R) * θ)) := by
    have a : γ * (1 - S) ≤ (r - r') * (1 - S) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have c : γ * (2 * ((1 + 4 * R) * θ)) = 2 * ((1 + 4 * R) * δ) := by rw [B.hδ]; ring
    rw [c]; linarith
  linarith [le_of_mul_le_mul_left this hγ]

theorem step {n : ℕ} (hn : n < 6) {f : Fin n → H} (ho : Orthonormal ℝ f) {a : Fin n → ℝ} (h : ∀ i, T (f i) = a i • f i) (o : ∀ i, ⟪f i, Ω⟫ = 0) :
    ∃ (t : ℝ) (u : H), ‖u‖ = 1 ∧ T u = t • u ∧ |t - r| ≤ (1 + 4 * R) * δ ∧ (∀ i, ⟪f i, u⟫ = 0) ∧ ⟪u, Ω⟫ = 0 := by
  have d0 := B.d0; have dD := B.dD; have Dg := B.Dg; have hγ := B.hγ; have g1 := B.g1; have g2 := B.g2; have r2 := B.hr'; have γ1 := B.γ1
  have ho' := snoc_on ho B.Ωn o
  obtain ⟨L, hL⟩ : ∃ L : (Option κ → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ), ∀ c i, L c i = ⟪(Fin.snoc f Ω : Fin (n + 1) → H) i, c none • g + ∑ j, c (some j) • w j⟫ :=
    ⟨{ toFun := fun c i => ⟪(Fin.snoc f Ω : Fin (n + 1) → H) i, c none • g + ∑ j, c (some j) • w j⟫
       map_add' := fun a b => by
        funext i; simp only [Pi.add_apply, add_smul, sum_add_distrib, inner_add_right]; ring
       map_smul' := fun a b => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, ← smul_add, real_inner_smul_right, RingHom.id_apply] }, fun _ _ => rfl⟩
  have := L.ker_ne_bot_of_finrank_lt (by simp [B.card]; omega)
  obtain ⟨c, h1, h2⟩ := (Submodule.ne_bot_iff _).1 this
  obtain ⟨x, hx⟩ : ∃ x, x = c none • g + ∑ j, c (some j) • w j := ⟨_, rfl⟩
  have xo : ∀ i, ⟪(Fin.snoc f Ω : Fin (n + 1) → H) i, x⟫ = 0 := fun i => by rw [hx, ← hL, LinearMap.mem_ker.1 h1]; rfl
  have lo := B.low (c none) fun j => c (some j)
  have nr := B.nrm (c none) fun j => c (some j)
  rw [← hx] at lo nr
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, c (some j) ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  rw [← hS] at lo nr
  have sp : 0 < c none ^ 2 + S := by
    by_contra hh
    have c0 : c none = 0 := by nlinarith [sq_nonneg (c none)]
    have s0 : S = 0 := by nlinarith [sq_nonneg (c none)]
    rw [hS] at s0
    refine h2 (funext fun o => ?_)
    cases o with
    | none => exact c0
    | some j => exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 s0 j (mem_univ _))
  have rδ : 0 < r - δ := by linarith
  have low : (r - δ) * (c none ^ 2 + S) ≤ ⟪T x, x⟫ := by nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (sq_nonneg (c none))]
  have x0 : x ≠ 0 := fun h => by
    rw [h, map_zero, inner_zero_left] at low
    nlinarith [mul_pos rδ sp]
  have h' : ∀ i, T ((Fin.snoc f Ω : Fin (n + 1) → H) i) = (Fin.snoc a l : Fin (n + 1) → ℝ) i • (Fin.snoc f Ω : Fin (n + 1) → H) i := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; exact B.ΩT
    · simp only [Fin.snoc_castSucc]; exact h i
  obtain ⟨t, u, u1, u2, u3, u4⟩ := defl B.symm B.cpt ho' h' x0 xo rδ ((mul_le_mul_of_nonneg_left nr rδ.le).trans low)
  have uΩ : ⟪Ω, u⟫ = 0 := by have := u4 (Fin.last n); rwa [Fin.snoc_last] at this
  refine ⟨t, u, u1, u2, ?_, fun i => ?_, by rw [real_inner_comm]; exact uΩ⟩
  · have hv := B.hV t u (by linarith) u2
    have q := B.perp hv uΩ
    have b := B.bes u hv
    rw [u2, real_inner_smul_left, real_inner_self_eq_norm_sq, u1] at q
    rw [u1] at b
    obtain ⟨S', hS'⟩ : ∃ S, S = ∑ j, ⟪w j, u⟫ ^ 2 := ⟨_, rfl⟩
    rw [← hS'] at q b
    have : (r - r') * S' ≤ (r - r') * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ⟪g, u⟫]) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · have := u4 i.castSucc; rwa [Fin.snoc_castSucc] at this

theorem exists_n (n : ℕ) (hn : n ≤ 6) : ∃ (f : Fin n → H) (a : Fin n → ℝ), Orthonormal ℝ f ∧
    ∀ i, T (f i) = a i • f i ∧ |a i - r| ≤ (1 + 4 * R) * δ ∧ ⟪f i, Ω⟫ = 0 := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨f, a, ho, h⟩ := ih (by omega)
    obtain ⟨t, u, a1, b, c, d, e⟩ := B.step (by omega) ho (fun i => (h i).1) fun i => (h i).2.2
    refine ⟨Fin.snoc f u, Fin.snoc a t, snoc_on ho a1 d, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; exact ⟨b, c, e⟩
    · simp only [Fin.snoc_castSucc]; exact h i

omit B in
theorem colsum {n : ℕ} {f : Fin n → H} (ho : Orthonormal ℝ f) (y : H) : ∑ i, ⟪y, f i⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
  have := ho.sum_inner_products_le y (s := univ)
  refine le_trans (le_of_eq ?_) this
  exact sum_congr rfl fun i _ => by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]

/-- **Rank six.** -/
theorem rank [DecidableEq κ] : ∃ (f : Fin 6 → H) (a : Fin 6 → ℝ), Orthonormal ℝ f ∧
    (∀ i, T (f i) = a i • f i ∧ |a i - r| ≤ (1 + 4 * R) * δ ∧ ⟪f i, Ω⟫ = 0) ∧
    ∀ t u, T u = t • u → r' + γ / 2 ≤ t → t ≤ 1 - γ / 2 → u = ∑ i, ⟪f i, u⟫ • f i := by
  obtain ⟨f, a, ho, h⟩ := B.exists_n 6 le_rfl
  refine ⟨f, a, ho, h, fun t u hu h1 h2 => ?_⟩
  by_contra hne
  have d0 := B.d0; have dD := B.dD; have Dg := B.Dg; have hγ := B.hγ; have g1 := B.g1; have g2 := B.g2; have r2 := B.hr'; have lΩ := B.lΩ
  obtain ⟨v, hv⟩ : ∃ v, v = u - ∑ i, ⟪f i, u⟫ • f i := ⟨_, rfl⟩
  have v0 : v ≠ 0 := by rw [hv]; exact sub_ne_zero.2 hne
  have vo : ∀ i, ⟪f i, v⟫ = 0 := fun i => by
    rw [hv, inner_sub_right, ho.inner_right_fintype, sub_self]
  have ve : T v = t • v := by
    rw [hv, map_sub, map_sum, hu, smul_sub, smul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have e : (a i - t) * ⟪f i, u⟫ = 0 := by
      have := B.symm (f i) u
      rw [(h i).1, hu, real_inner_smul_left, real_inner_smul_right] at this; linarith
    rw [map_smul, (h i).1, smul_smul, smul_smul]
    congr 1; linarith
  have vΩ : ⟪Ω, v⟫ = 0 := by
    have := B.symm Ω v
    rw [B.ΩT, ve, real_inner_smul_left, real_inner_smul_right] at this
    have : (l - t) * ⟪Ω, v⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have vn := norm_pos_iff.2 v0
  obtain ⟨z, hz⟩ : ∃ z, z = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have z1 : ‖z‖ = 1 := by rw [hz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ vn.ne']
  have ze : T z = t • z := by rw [hz, map_smul, ve, smul_comm]
  have zo : ∀ i, ⟪f i, z⟫ = 0 := fun i => by rw [hz, real_inner_smul_right, vo, mul_zero]
  have zΩ : ⟪Ω, z⟫ = 0 := by rw [hz, real_inner_smul_right, vΩ, mul_zero]
  have q := B.perp (B.hV t z (by linarith) ze) zΩ
  rw [ze, real_inner_smul_left, real_inner_self_eq_norm_sq, z1] at q
  have x1 := sum_le_sum fun (i : Fin 6) (_ : i ∈ univ) => B.win (ho.1 i) (h i).1 (by rw [real_inner_comm]; exact (h i).2.2) (by linarith [(abs_le.1 (h i).2.1).1])
  have x2 := sum_le_sum fun (j : κ) (_ : j ∈ univ) => (colsum (snoc_on ho z1 zo) (w j)).trans (B.wle j)
  simp only [Fin.sum_univ_castSucc (n := 6), Fin.snoc_castSucc, Fin.snoc_last, sum_add_distrib] at x2
  rw [sum_comm] at x2
  simp only [sum_const, card_univ, Fintype.card_fin, B.card, nsmul_eq_mul] at x1 x2
  push_cast at x1 x2
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ⟪w j, z⟫ ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  rw [← hS] at q x2
  have S6 : S ≤ 12 * ((1 + 4 * R) * θ) := by linarith
  have k : (r - r') * S ≤ R * γ * (12 * ((1 + 4 * R) * θ)) := mul_le_mul (by linarith [B.hR]) S6 S0 (mul_nonneg (by linarith [B.R2]) hγ.le)
  have k2 : R * γ * (12 * ((1 + 4 * R) * θ)) ≤ γ * (12 / 100) := by
    have := mul_le_mul_of_nonneg_left B.small (show 0 ≤ γ * (12 / 100) by positivity)
    linarith
  linarith

/-- **Overlap with the band.** -/
theorem overlap [DecidableEq κ] {f : Fin 6 → H} {a : Fin 6 → ℝ} (ho : Orthonormal ℝ f)
    (h : ∀ i, T (f i) = a i • f i ∧ |a i - r| ≤ (1 + 4 * R) * δ ∧ ⟪f i, Ω⟫ = 0) {x : H} (hx : ‖x‖ ≤ 3) {j0 : κ} {c e : ℝ}
    (hc : |c| ≤ 1) (he : ∀ j, |⟪w j, x⟫ - if j = j0 then c else 0| ≤ e) (he1 : e ≤ 1 / 100) :
    |∑ i, ⟪f i, x⟫ ^ 2 - c ^ 2| ≤ 24 * (3 * √(2 * ((1 + 4 * R) * θ)) + 6 * e) + 12 * ((1 + 4 * R) * θ) := by
  have hθ := B.hθ; have R2 := B.R2; have sm := B.sm1
  have e0 : 0 ≤ e := (abs_nonneg _).trans (he j0)
  obtain ⟨U, hU⟩ : ∃ U : Fin 6 → κ → ℝ, U = fun i j => ⟪w j, f i⟫ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * ((1 + 4 * R) * θ) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  have a1 : ∀ i, 1 - σ ≤ ∑ j, U i j ^ 2 := fun i => by
    have := abs_le.1 (h i).2.1
    rw [hσ, hU]; exact B.win (ho.1 i) (h i).1 (by rw [real_inner_comm]; exact (h i).2.2) (by linarith)
  have b : ∀ j, ∑ i, U i j ^ 2 ≤ 1 := fun j => by rw [hU]; exact (colsum ho (w j)).trans (B.wle j)
  have U1 : ∀ i j, |U i j| ≤ 1 := fun i j => by
    have : U i j ^ 2 ≤ 1 := (single_le_sum (f := fun i => U i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans (b j)
    rw [← sq_abs] at this
    nlinarith [abs_nonneg (U i j)]
  have cl : ∀ i, ‖f i - ∑ j, U i j • w j‖ ≤ √σ := fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    have c2 := B.nrm 0 (U i)
    rw [zero_smul, zero_add] at c2
    have ip : ⟪f i, ∑ j, U i j • w j⟫ = ∑ j, U i j ^ 2 := by
      rw [inner_sum]
      exact sum_congr rfl fun j _ => by
        rw [real_inner_smul_right, real_inner_comm, sq]; simp only [hU]
    rw [@norm_sub_sq_real, ho.1 i, ip]
    have := a1 i
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * √σ + 6 * e := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have E1 : E ≤ 2 := by
    have : √σ ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; rw [hσ]; linarith
    rw [hE]; linarith
  have key : ∀ i, |⟪f i, x⟫ - U i j0 * c| ≤ E := fun i => by
    have e1 : ⟪f i, x⟫ - U i j0 * c = ⟪f i - ∑ j, U i j • w j, x⟫
        + ∑ j, U i j * (⟪w j, x⟫ - if j = j0 then c else 0) := by
      rw [inner_sub_left, sum_inner]
      simp only [real_inner_smul_left, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
      ring
    rw [e1, hE]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm (3 : ℝ)]
      exact mul_le_mul (cl i) hx (norm_nonneg _) (Real.sqrt_nonneg _)
    · calc _ ≤ ∑ _j : κ, 1 * e := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul (U1 i j) (he j) (abs_nonneg _) (by norm_num)
        _ = _ := by rw [sum_const, card_univ, B.card]; norm_num
  have k2 : |∑ i, ⟪f i, x⟫ ^ 2 - c ^ 2 * ∑ i, U i j0 ^ 2| ≤ 24 * E := by
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ _i : Fin 6, 4 * E := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => by
          obtain ⟨y, hy⟩ : ∃ y, y = ⟪f i, x⟫ - U i j0 * c := ⟨_, rfl⟩
          have k := key i
          rw [← hy] at k
          have : ⟪f i, x⟫ ^ 2 - c ^ 2 * U i j0 ^ 2 = y * (y + 2 * (U i j0 * c)) := by rw [hy]; ring
          rw [this, abs_mul, mul_comm (4 : ℝ)]
          refine mul_le_mul k ?_ (abs_nonneg _) E0
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have q : |U i j0| * |c| ≤ 1 * 1 := mul_le_mul (U1 i j0) hc (abs_nonneg _) zero_le_one
          linarith
      _ = _ := by simp; ring
  have lo : 1 - 6 * σ ≤ ∑ i, U i j0 ^ 2 := by
    have x1 := sum_le_sum fun (i : Fin 6) (_ : i ∈ univ) => a1 i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ j0)] at x1
    have x2 := sum_le_sum fun (j : κ) (_ : j ∈ univ.erase j0) => b j
    rw [sum_const, card_erase_of_mem (mem_univ j0), card_univ, B.card] at x2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at x1 x2
    push_cast at x1 x2
    linarith
  have c1 : c ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hc
  have k3 : |c ^ 2 * ∑ i, U i j0 ^ 2 - c ^ 2| ≤ 6 * σ := by
    rw [show c ^ 2 * ∑ i, U i j0 ^ 2 - c ^ 2 = c ^ 2 * (∑ i, U i j0 ^ 2 - 1) by ring, abs_mul, abs_of_nonneg (sq_nonneg c)]
    calc _ ≤ 1 * (6 * σ) := by
          refine mul_le_mul c1 ?_ (abs_nonneg _) zero_le_one
          rw [abs_le]; constructor <;> linarith [b j0]
      _ = _ := one_mul _
  have e3 : 12 * ((1 + 4 * R) * θ) = 6 * σ := by rw [hσ]; ring
  rw [e3, ← hσ, ← hE]
  calc _ ≤ _ := abs_sub_le _ (c ^ 2 * ∑ i, U i j0 ^ 2) _
    _ ≤ _ := add_le_add k2 k3

end Bd2

end P4
