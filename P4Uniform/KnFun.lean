import P4Uniform.ExNorm
import P4Uniform.ChMode

/-!
# The functionals of the Wilson exponent in the transverse modes
-/

open Finset

namespace P4
variable {m : ℕ}

/-- Points of one colour: endpoint `a`, endpoint `b`, gradient modes. -/
abbrev S0 (m : ℕ) := Chord m ⊕ (Chord m ⊕ Tl m) → ℝ

variable (n : NC m)

/-- Quadratic form of one colour. -/
noncomputable abbrev N0 (s : S0 m) : ℝ := Nsq n.μ (fun _ : Tl m => (1 : ℝ)) s

/-- Transverse scalar field with coordinates `x`. -/
noncomputable def bE (x : Chord m → ℝ) (e : Edge m) : ℝ := ∑ k, x k * bs n (.inl k) e
/-- Vertex function with gradient coordinates `y`. -/
noncomputable def tE (y : Tl m → ℝ) (v : Vx m) : ℝ := ∑ t, y t * tl (bs n (.inr t)) v

noncomputable def LA (e : Edge m) : S0 m →ₗ[ℝ] ℝ where
  toFun s := bE n (fun k => s (.inl k)) e
  map_add' a b := by unfold bE; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r a := by unfold bE; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply, mul_assoc]
noncomputable def LB (e : Edge m) : S0 m →ₗ[ℝ] ℝ where
  toFun s := bE n (fun k => s (.inr (.inl k))) e
  map_add' a b := by unfold bE; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r a := by unfold bE; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply, mul_assoc]
noncomputable def LT (v : Vx m) : S0 m →ₗ[ℝ] ℝ where
  toFun s := tE n (fun k => s (.inr (.inr k))) v
  map_add' a b := by unfold tE; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r a := by unfold tE; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply, mul_assoc]

theorem bE_curl (x : Chord m → ℝ) : ∑ f, curl (bE n x) f ^ 2 = ∑ k, n.μ k * x k ^ 2 := bs_curl n x

theorem bE_bl (x : Chord m → ℝ) : bl (bE n x) = bE n x := by
  have h := (bl_lin univ x fun k => bs n (.inl k)).2
  funext e
  have e1 : bE n x = fun e => ∑ k, x k * bs n (.inl k) e := rfl
  rw [e1, h]; exact sum_congr rfl fun k _ => by rw [(bs_ch n k).2]

theorem bE_HH (x : Chord m → ℝ) : HH (bE n x) = ∑ k, n.μ k * x k ^ 2 := by
  unfold HH
  rw [bE_curl, ← bE_bl]; simp [bl_dvg]

theorem tE_grad (y : Tl m → ℝ) (e : Edge m) : tE n y (src e) - tE n y (tgt e) = ∑ t, y t * bs n (.inr t) e := by
  unfold tE
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have := congrFun (bs_tr n t) e
  unfold bl at this
  have h0 : (0 : Edge m → ℝ) e = 0 := rfl
  rw [h0] at this
  linear_combination -y t * this

theorem tE_sum (y : Tl m → ℝ) : ∑ v, tE n y v = 0 := by
  unfold tE; rw [sum_comm]
  exact sum_eq_zero fun t _ => by rw [← mul_sum, tl_sum, mul_zero]

theorem tE_D (y : Tl m → ℝ) : ∑ e, dgr (tE n y) e ^ 2 = ∑ t, y t ^ 2 := by
  classical
  have : ∀ e, dgr (tE n y) e ^ 2 = (∑ i, Sum.elim (fun _ : Chord m => (0 : ℝ)) y i * bs n i e) ^ 2 := fun e => by
    unfold dgr; rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add]
    rw [← tE_grad]; ring
  simp only [this]
  rw [sq_comb (bs n) (bs_on n)]; simp [Fintype.sum_sum_type]

/-- The link word: `t_u - t_v + b - a`. -/
theorem link_sq (s : S0 m) : ∑ e, (LT n (src e) s - LT n (tgt e) s + LB n e s - LA n e s) ^ 2
    = ∑ k, (s (.inr (.inl k)) - s (.inl k)) ^ 2 + ∑ t, s (.inr (.inr t)) ^ 2 := by
  classical
  have : ∀ e, LT n (src e) s - LT n (tgt e) s + LB n e s - LA n e s
      = ∑ i, Sum.elim (fun k => s (.inr (.inl k)) - s (.inl k)) (fun t => s (.inr (.inr t))) i * bs n i e := fun e => by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, sub_mul, sum_sub_distrib]
    rw [← tE_grad]; simp only [LT, LA, LB, LinearMap.coe_mk, AddHom.coe_mk, bE]; ring
  simp only [this]
  rw [sq_comb (bs n) (bs_on n)]; simp [Fintype.sum_sum_type]

theorem N0_parts (s : S0 m) : ∑ k, (s (.inr (.inl k)) - s (.inl k)) ^ 2 ≤ N0 n s ∧ ∑ t, s (.inr (.inr t)) ^ 2 ≤ N0 n s ∧
    ∑ k, n.μ k * s (.inl k) ^ 2 ≤ 2 * N0 n s ∧ ∑ k, n.μ k * s (.inr (.inl k)) ^ 2 ≤ 2 * N0 n s ∧
    ∑ k, (s (.inr (.inl k)) - s (.inl k)) ^ 2 + ∑ t, s (.inr (.inr t)) ^ 2 ≤ N0 n s := by
  have a := sum_nonneg fun k (_ : k ∈ univ) => mul_nonneg (n.pos k).le (sq_nonneg (s (.inl k)))
  have b := sum_nonneg fun k (_ : k ∈ univ) => mul_nonneg (n.pos k).le (sq_nonneg (s (.inr (.inl k))))
  have c := sum_nonneg fun k (_ : k ∈ (univ : Finset (Chord m))) => sq_nonneg (s (.inr (.inl k)) - s (.inl k))
  have d := sum_nonneg fun k (_ : k ∈ (univ : Finset (Tl m))) => sq_nonneg (s (.inr (.inr k)))
  unfold N0 Nsq
  simp only [one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem six_sup {ι : Type*} [Fintype ι] {f : ι → ℝ} {C K H : ℝ} (H0 : 0 ≤ H) (hK : 0 ≤ K) (h : ∑ i, f i ^ 6 ≤ C * H ^ 3) (hC : C ≤ K ^ 3) (i : ι) :
    f i ^ 2 ≤ K * H := by
  refine le_of_pow_le_pow_left₀ three_ne_zero (mul_nonneg hK H0) ?_
  calc (f i ^ 2) ^ 3 = f i ^ 6 := by ring
    _ ≤ _ := (single_le_sum (f := fun i => f i ^ 6) (fun _ _ => by positivity) (mem_univ i)).trans h
    _ ≤ K ^ 3 * H ^ 3 := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by ring

theorem four_sum {ι : Type*} [Fintype ι] {f : ι → ℝ} {C D K H M : ℝ} (H0 : 0 ≤ H) (hK : 0 ≤ K) (M0 : 0 ≤ M) (hD : 0 ≤ D) (h : ∑ i, f i ^ 6 ≤ C * H ^ 3)
    (h2 : ∑ i, f i ^ 2 ≤ D * M ^ 2 * H) (hC : D * C ≤ K ^ 2) : ∑ i, f i ^ 4 ≤ K * M * H ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have cs := sum_mul_sq_le_sq_mul_sq univ f fun i => f i ^ 3
  have e1 : ∑ i, f i * f i ^ 3 = ∑ i, f i ^ 4 := sum_congr rfl fun _ _ => by ring
  have e2 : ∑ i, (f i ^ 3) ^ 2 = ∑ i, f i ^ 6 := sum_congr rfl fun _ _ => by ring
  rw [e1, e2] at cs
  calc _ ≤ _ := cs
    _ ≤ (D * M ^ 2 * H) * (C * H ^ 3) := mul_le_mul h2 h (by positivity) (by positivity)
    _ = D * C * (M ^ 2 * H ^ 4) := by ring
    _ ≤ K ^ 2 * (M ^ 2 * H ^ 4) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by ring

variable (hm : 1 ≤ m)
include hm

theorem bE_bds (x : Chord m → ℝ) : ∑ e, bE n x e ^ 2 ≤ 3 * m ^ 2 * ∑ k, n.μ k * x k ^ 2 ∧
    (∀ e, bE n x e ^ 2 ≤ 243 * ∑ k, n.μ k * x k ^ 2) ∧ ∑ e, bE n x e ^ 4 ≤ 5400 * m * (∑ k, n.μ k * x k ^ 2) ^ 2 := by
  have h := edge_bounds hm (bE n x)
  rw [bE_HH] at h
  have H0 := sum_nonneg fun k (_ : k ∈ univ) => mul_nonneg (n.pos k).le (sq_nonneg (x k))
  exact ⟨h.1, six_sup H0 (by norm_num) h.2 (by norm_num), four_sum H0 (by norm_num) (Nat.cast_nonneg m) (by norm_num) h.2 h.1 (by norm_num)⟩

theorem tE_bds (y : Tl m → ℝ) : ∑ v, tE n y v ^ 2 ≤ m ^ 2 * ∑ t, y t ^ 2 ∧
    (∀ v, tE n y v ^ 2 ≤ 162 * ∑ t, y t ^ 2) ∧ ∑ v, tE n y v ^ 4 ≤ 2100 * m * (∑ t, y t ^ 2) ^ 2 := by
  have h := vertex_bounds hm (tE n y) (tE_sum n y)
  rw [tE_D] at h
  have H0 := sum_nonneg fun k (_ : k ∈ (univ : Finset (Tl m))) => sq_nonneg (y k)
  exact ⟨h.1, six_sup H0 (by norm_num) h.2 (by norm_num), four_sum (D := 1) H0 (by norm_num) (Nat.cast_nonneg m) (by norm_num) h.2 (by linarith [h.1]) (by norm_num)⟩

/-- Bounds of the site functionals by `N`. -/
theorem site_bds (s : S0 m) : (∀ e, LA n e s ^ 2 ≤ 486 * N0 n s) ∧ (∀ e, LB n e s ^ 2 ≤ 486 * N0 n s) ∧ (∀ v, LT n v s ^ 2 ≤ 486 * N0 n s) ∧
    ∑ e, LA n e s ^ 2 ≤ 6 * m ^ 2 * N0 n s ∧ ∑ e, LB n e s ^ 2 ≤ 6 * m ^ 2 * N0 n s ∧ ∑ v, LT n v s ^ 2 ≤ 6 * m ^ 2 * N0 n s ∧
    ∑ e, LA n e s ^ 4 ≤ 21600 * m * N0 n s ^ 2 ∧ ∑ e, LB n e s ^ 4 ≤ 21600 * m * N0 n s ^ 2 ∧ ∑ v, LT n v s ^ 4 ≤ 21600 * m * N0 n s ^ 2 := by
  obtain ⟨p1, p2, p3, p4, -⟩ := N0_parts n s
  obtain ⟨a1, a2, a3⟩ := bE_bds n hm fun k => s (.inl k)
  obtain ⟨b1, b2, b3⟩ := bE_bds n hm fun k => s (.inr (.inl k))
  obtain ⟨t1, t2, t3⟩ := tE_bds n hm fun k => s (.inr (.inr k))
  have a := sum_nonneg fun k (_ : k ∈ univ) => mul_nonneg (n.pos k).le (sq_nonneg (s (.inl k)))
  have b := sum_nonneg fun k (_ : k ∈ univ) => mul_nonneg (n.pos k).le (sq_nonneg (s (.inr (.inl k))))
  have d := sum_nonneg fun k (_ : k ∈ (univ : Finset (Tl m))) => sq_nonneg (s (.inr (.inr k)))
  have N := d.trans p2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have sa := pow_le_pow_left₀ a p3 2
  have sb := pow_le_pow_left₀ b p4 2
  have sd := pow_le_pow_left₀ d p2 2
  refine ⟨fun e => (a2 e).trans (by linarith), fun e => (b2 e).trans (by linarith), fun e => (t2 e).trans (by linarith),
    a1.trans ?_, b1.trans ?_, t1.trans ?_, a3.trans ?_, b3.trans ?_, t3.trans ?_⟩
  · calc _ ≤ 3 * (m : ℝ) ^ 2 * (2 * N0 n s) := by gcongr
      _ = _ := by ring
  · calc _ ≤ 3 * (m : ℝ) ^ 2 * (2 * N0 n s) := by gcongr
      _ = _ := by ring
  · calc _ ≤ (m : ℝ) ^ 2 * N0 n s := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) N]
  · calc _ ≤ 5400 * (m : ℝ) * (2 * N0 n s) ^ 2 := by gcongr
      _ = _ := by ring
  · calc _ ≤ 5400 * (m : ℝ) * (2 * N0 n s) ^ 2 := by gcongr
      _ = _ := by ring
  · calc _ ≤ 2100 * (m : ℝ) * N0 n s ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg m0 (sq_nonneg (N0 n s))]

end P4
