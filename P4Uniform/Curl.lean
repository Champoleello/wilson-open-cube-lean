import P4Uniform.Strips
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Field

/-!
# The lowest stiffness of the open cube

For an edge field with zero divergence, `‖curl u‖² ≥ 2 s₁² ‖u‖²` with `s₁ = 2 sin(π / (2(m+1)))`, and
equality holds for an explicit nonzero field.
-/

open Finset

namespace P4

variable {m : ℕ}

/-! ### One dimension -/

/-- Difference of a vertex function. -/
def gr (f : Fin (m + 1) → ℝ) (i : Fin m) : ℝ := f i.succ - f i.castSucc

/-- Adjoint of `gr`, with zero boundary values. -/
def dv (v : Fin m → ℝ) (k : Fin (m + 1)) : ℝ :=
  (Fin.cons 0 v : Fin (m + 1) → ℝ) k - (Fin.snoc v 0 : Fin (m + 1) → ℝ) k

theorem dv_adj (f : Fin (m + 1) → ℝ) (v : Fin m → ℝ) : ∑ k, f k * dv v k = ∑ i, gr f i * v i := by
  simp only [dv, mul_sub, sum_sub_distrib, gr, sub_mul]
  congr 1
  · rw [Fin.sum_univ_succ]; simp
  · rw [Fin.sum_univ_castSucc]; simp

/-- The angle `π/(m+1)`. -/
noncomputable def th (m : ℕ) : ℝ := Real.pi / (m + 1)

/-- `s₁² = 2 - 2 cos(π/(m+1)) = 4 sin²(π/(2(m+1)))`. -/
noncomputable def s1sq (m : ℕ) : ℝ := 2 - 2 * Real.cos (th m)

theorem s1sq_eq (m : ℕ) : s1sq m = (2 * Real.sin (Real.pi / (2 * (m + 1)))) ^ 2 := by
  have h : th m = 2 * (Real.pi / (2 * (m + 1))) := by unfold th; field_simp
  rw [s1sq, h, Real.cos_two_mul, mul_pow, Real.sin_sq]; ring

theorem th_pos (m : ℕ) : 0 < th m := by unfold th; positivity

theorem sin_pos_k {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ m) : 0 < Real.sin (k * th m) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast h1
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hk (th_pos m)) ?_
  have : (k : ℝ) < m + 1 := by exact_mod_cast Nat.lt_succ_of_le h2
  unfold th
  rw [mul_div_assoc', div_lt_iff₀ hm, mul_comm]
  exact mul_lt_mul_of_pos_left this Real.pi_pos

/-- Discrete Dirichlet Poincaré inequality, on `ℕ`-indexed sequences. -/
theorem poinc_nat (V : ℕ → ℝ) (h0 : V 0 = 0) (n : ℕ) (hn : n + 1 ≤ m) :
    s1sq m * ∑ k ∈ range (n + 1), V (k + 1) ^ 2
      + V (n + 1) ^ 2 * (Real.sin ((n + 2 : ℕ) * th m) / Real.sin ((n + 1 : ℕ) * th m) - 1)
      ≤ ∑ k ∈ range (n + 1), (V k - V (k + 1)) ^ 2 := by
  have rec_ : ∀ k : ℕ, Real.sin ((k + 2 : ℕ) * th m) + Real.sin (k * th m)
      = 2 * Real.cos (th m) * Real.sin ((k + 1 : ℕ) * th m) := by
    intro k
    have a : ((k + 2 : ℕ) : ℝ) * th m = (k + 1 : ℕ) * th m + th m := by push_cast; ring
    have b : (k : ℝ) * th m = (k + 1 : ℕ) * th m - th m := by push_cast; ring
    rw [a, b, Real.sin_add, Real.sin_sub]; ring
  induction n with
  | zero =>
    have p := sin_pos_k (m := m) (k := 1) le_rfl hn
    have r := rec_ 0
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, add_zero, zero_add] at r
    simp only [zero_add, range_one, sum_singleton, h0]
    rw [r, mul_div_cancel_right₀ _ p.ne', s1sq]
    exact le_of_eq (by ring)
  | succ n ih =>
    have ih := ih (by omega)
    have p1 := sin_pos_k (m := m) (k := n + 1) (by omega) (by omega)
    have p2 := sin_pos_k (m := m) (k := n + 2) (by omega) (by omega)
    have r := rec_ (n + 1)
    rw [sum_range_succ, sum_range_succ (fun k => (V k - V (k + 1)) ^ 2)]
    rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at *
    obtain ⟨S1, e1⟩ : ∃ S, S = Real.sin ((n + 1 : ℕ) * th m) := ⟨_, rfl⟩
    obtain ⟨S2, e2⟩ : ∃ S, S = Real.sin ((n + 2 : ℕ) * th m) := ⟨_, rfl⟩
    obtain ⟨S3, e3⟩ : ∃ S, S = Real.sin ((n + 3 : ℕ) * th m) := ⟨_, rfl⟩
    rw [← e1, ← e2] at ih
    rw [← e2, ← e3]
    rw [← e1, ← e2, ← e3] at r
    rw [← e1] at p1
    rw [← e2] at p2
    have hS : S3 / S2 = 2 * Real.cos (th m) - S1 / S2 := by field_simp; linarith
    rw [hS]
    have amgm : 2 * V (n + 1) * V (n + 2) ≤ V (n + 1) ^ 2 * (S2 / S1) + V (n + 2) ^ 2 * (S1 / S2) := by
      have : 0 ≤ (S2 * V (n + 1) - S1 * V (n + 2)) ^ 2 / (S1 * S2) := by positivity
      have e : (S2 * V (n + 1) - S1 * V (n + 2)) ^ 2 / (S1 * S2)
          = V (n + 1) ^ 2 * (S2 / S1) + V (n + 2) ^ 2 * (S1 / S2) - 2 * V (n + 1) * V (n + 2) := by
        field_simp; ring
      linarith
    unfold s1sq at ih ⊢
    nlinarith

theorem poinc_dv (v : Fin m → ℝ) : s1sq m * ∑ i, v i ^ 2 ≤ ∑ k, dv v k ^ 2 := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun k => if h : 0 < k ∧ k ≤ m then v ⟨k - 1, by omega⟩ else 0 :=
    ⟨_, rfl⟩
  have h0 : V 0 = 0 := by rw [hV]; simp
  have hl : V (m + 1) = 0 := by rw [hV]; simp
  have hs : ∀ i : Fin m, V (i + 1) = v i := fun i => by
    rw [hV]; dsimp only; rw [dif_pos ⟨by omega, by have := i.2; omega⟩]; rfl
  have hd : ∀ k : Fin (m + 1), dv v k = V k - V (k + 1) := by
    intro k
    unfold dv
    congr 1
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp [h0]
      · rw [Fin.cons_succ, Fin.val_succ, hs]
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [hl]
      · rw [Fin.snoc_castSucc, Fin.val_castSucc, hs]
  simp only [hd, ← hs]
  rw [Fin.sum_univ_eq_sum_range (fun k => (V k - V (k + 1)) ^ 2) (m + 1),
    Fin.sum_univ_eq_sum_range (fun k => V (k + 1) ^ 2) m]
  rcases m with _ | n
  · simp [sq_nonneg]
  · have := poinc_nat (m := n + 1) V h0 n le_rfl
    have e : Real.sin ((n + 2 : ℕ) * th (n + 1)) = 0 := by
      have : ((n + 2 : ℕ) : ℝ) * th (n + 1) = Real.pi := by unfold th; push_cast; field_simp; ring
      rw [this, Real.sin_pi]
    rw [e, zero_div] at this
    rw [sum_range_succ (fun k => (V k - V (k + 1)) ^ 2), hl]
    linarith

/-- A mean-zero function is an adjoint difference. -/
theorem exists_dv (f : Fin (m + 1) → ℝ) (hf : ∑ k, f k = 0) : ∃ v : Fin m → ℝ, dv v = f := by
  refine ⟨fun i => -∑ j ∈ range (i + 1), if h : j < m + 1 then f ⟨j, h⟩ else 0, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun j => if h : j < m + 1 then f ⟨j, h⟩ else 0 := ⟨_, rfl⟩
  have hFk : ∀ k : Fin (m + 1), F k = f k := fun k => by
    rw [hF]; dsimp only; rw [dif_pos k.2]
  have tot : ∑ j ∈ range (m + 1), F j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range F (m + 1), ← hf]; exact sum_congr rfl fun k _ => hFk k
  change dv (fun i : Fin m => -∑ j ∈ range (i + 1), (fun j => if h : j < m + 1 then f ⟨j, h⟩ else 0) j) = f
  rw [← hF]
  funext k
  have a : (Fin.cons 0 (fun i : Fin m => -∑ j ∈ range (i + 1), F j) : Fin (m + 1) → ℝ) k
      = -∑ j ∈ range k, F j := by
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · rw [Fin.cons_succ, Fin.val_succ]
  have b : (Fin.snoc (fun i : Fin m => -∑ j ∈ range (i + 1), F j) 0 : Fin (m + 1) → ℝ) k
      = -∑ j ∈ range (k + 1), F j := by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [Fin.snoc_last, Fin.val_last, tot, neg_zero]
    · rw [Fin.snoc_castSucc, Fin.val_castSucc]
  rw [dv, a, b, sum_range_succ, hFk]; ring

theorem s1sq_nonneg (m : ℕ) : 0 ≤ s1sq m := by unfold s1sq; linarith [Real.cos_le_one (th m)]

/-- Neumann Poincaré inequality for mean-zero functions. -/
theorem poinc_gr (f : Fin (m + 1) → ℝ) (hf : ∑ k, f k = 0) :
    s1sq m * ∑ k, f k ^ 2 ≤ ∑ i, gr f i ^ 2 := by
  obtain ⟨v, hv⟩ := exists_dv f hf
  have h1 : ∑ k, f k ^ 2 = ∑ i, gr f i * v i := by
    rw [← dv_adj, hv]; exact sum_congr rfl fun k _ => sq _
  have h2 := poinc_dv v
  rw [hv] at h2
  have h3 := sum_mul_sq_le_sq_mul_sq univ (gr f) v
  rw [← h1] at h3
  have a0 := s1sq_nonneg m
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ k, f k ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ i, gr f i ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ i, v i ^ 2 := ⟨_, rfl⟩
  rw [← hA, ← hD] at h2
  rw [← hA, ← hB, ← hD] at h3
  rw [← hA, ← hB]
  have hA0 : 0 ≤ A := hA ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := hB ▸ sum_nonneg fun _ _ => sq_nonneg _
  rcases hA0.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact hB0
  · refine le_of_mul_le_mul_right ?_ h
    calc s1sq m * A * A = s1sq m * A ^ 2 := by ring
      _ ≤ s1sq m * (B * D) := by gcongr
      _ = B * (s1sq m * D) := by ring
      _ ≤ B * A := by gcongr

/-- Variance form. -/
theorem poinc_var (f : Fin (m + 1) → ℝ) :
    s1sq m * (∑ k, f k ^ 2 - (∑ k, f k) ^ 2 / (m + 1)) ≤ ∑ i, gr f i ^ 2 := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = (∑ k, f k) / (m + 1) := ⟨_, rfl⟩
  have hS : ∑ k, f k = A * (m + 1) := by rw [hA]; field_simp
  have h := poinc_gr (fun k => f k - A) (by
    rw [sum_sub_distrib, hS]; simp [card_univ]; ring)
  have e1 : ∀ i, gr (fun k => f k - A) i = gr f i := fun i => by unfold gr; ring
  have e2 : ∑ k, (f k - A) ^ 2 = ∑ k, f k ^ 2 - (∑ k, f k) ^ 2 / (m + 1) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
    rw [hS]; simp [card_univ]; field_simp; ring
  simp only [e1, e2] at h
  exact h

/-- Two-dimensional Neumann Poincaré inequality for mean-zero functions. -/
theorem poinc_two (f : Fin (m + 1) → Fin (m + 1) → ℝ) (hf : ∑ j, ∑ k, f j k = 0) :
    s1sq m * ∑ j, ∑ k, f j k ^ 2
      ≤ ∑ k, ∑ j, gr (fun j => f j k) j ^ 2 + ∑ j, ∑ k, gr (f j) k ^ 2 := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h1 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) => poinc_var (f j)
  have h2 := poinc_gr (fun j => ∑ k, f j k) hf
  have h3 : ∑ i : Fin m, gr (fun j => ∑ k, f j k) i ^ 2
      ≤ (m + 1) * ∑ k, ∑ i, gr (fun j => f j k) i ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have : gr (fun j => ∑ k, f j k) i = ∑ k, gr (fun j => f j k) i := by
      unfold gr; rw [sum_sub_distrib]
    rw [this]
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => gr (fun j => f j k) i)
    simpa [card_univ] using this
  rw [← mul_sum, sum_sub_distrib, ← sum_div] at h1
  have h4 : s1sq m * ((∑ j, (∑ k, f j k) ^ 2) / (m + 1)) ≤ ∑ k, ∑ i, gr (fun j => f j k) i ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hm, mul_comm _ ((m : ℝ) + 1)]; exact h2.trans h3
  linarith

/-! ### The cube -/

/-- Divergence. -/
def dvg (u : Edge m → ℝ) (v : Vx m) : ℝ :=
  dv (fun i => u (ex i v.2.1 v.2.2)) v.1 + dv (fun j => u (ey v.1 j v.2.2)) v.2.1
    + dv (fun k => u (ez v.1 v.2.1 k)) v.2.2

/-- Mixed terms of `curl` and divergence agree. -/
theorem mixed_terms (A : Fin m → Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin m → ℝ) :
    ∑ i, ∑ j, dv (fun i => A i j) i * dv (B i) j
      = ∑ i, ∑ j, gr (fun i => B i j) i * gr (A i) j := by
  rw [sum_comm]
  have h1 : ∀ j, ∑ i, dv (fun i => A i j) i * dv (B i) j
      = ∑ i, dv (fun j => gr (fun i => B i j) i) j * A i j := by
    intro j
    calc _ = ∑ i, dv (B i) j * dv (fun i => A i j) i := sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ i, gr (fun i => dv (B i) j) i * A i j := dv_adj _ _
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        congr 1
        unfold gr dv
        have c : ∀ x y : Fin m → ℝ, (Fin.cons 0 (fun j => x j - y j) : Fin (m + 1) → ℝ) j
            = (Fin.cons 0 x : Fin (m + 1) → ℝ) j - (Fin.cons 0 y : Fin (m + 1) → ℝ) j := fun x y => by
          refine Fin.cases ?_ (fun i => ?_) j <;> simp
        have d : ∀ x y : Fin m → ℝ, (Fin.snoc (fun j => x j - y j) 0 : Fin (m + 1) → ℝ) j
            = (Fin.snoc x 0 : Fin (m + 1) → ℝ) j - (Fin.snoc y 0 : Fin (m + 1) → ℝ) j := fun x y => by
          refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        rw [c, d]; ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  calc _ = ∑ j, A i j * dv (fun j => gr (fun i => B i j) i) j := sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ j, gr (A i) j * gr (fun i => B i j) i := dv_adj _ _
    _ = _ := sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_dv (v : Fin m → ℝ) : ∑ k, dv v k = 0 := by
  have := dv_adj (fun _ => (1 : ℝ)) v
  simpa [gr] using this

theorem dv_sum {ι : Type*} (s : Finset ι) (v : ι → Fin m → ℝ) (k : Fin (m + 1)) :
    dv (fun i => ∑ a ∈ s, v a i) k = ∑ a ∈ s, dv (v a) k := by
  unfold dv
  rw [sum_sub_distrib]
  congr 1
  · refine Fin.cases ?_ (fun i => ?_) k <;> simp
  · refine Fin.lastCases ?_ (fun i => ?_) k <;> simp

theorem s1sq_pos (hm : 1 ≤ m) : 0 < s1sq m := by
  rw [s1sq_eq]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : 0 < Real.sin (Real.pi / (2 * (m + 1))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  positivity

/-- Sum over the vertices. -/
theorem sum_vx (G : Vx m → ℝ) : ∑ v, G v = ∑ i, ∑ j, ∑ k, G (i, j, k) := by
  simp only [Fintype.sum_prod_type]

/-- Discrete Weitzenböck identity. -/
theorem weitz (u : Edge m → ℝ) :
    ∑ f, curl u f ^ 2 + ∑ v, dvg u v ^ 2
      = (∑ j, ∑ k, ∑ i, dv (fun i => u (ex i j k)) i ^ 2
          + ∑ i, (∑ k, ∑ j, gr (fun j => u (ex i j k)) j ^ 2 + ∑ j, ∑ k, gr (fun k => u (ex i j k)) k ^ 2))
        + (∑ i, ∑ k, ∑ j, dv (fun j => u (ey i j k)) j ^ 2
          + ∑ j, (∑ k, ∑ i, gr (fun i => u (ey i j k)) i ^ 2 + ∑ i, ∑ k, gr (fun k => u (ey i j k)) k ^ 2))
        + (∑ i, ∑ j, ∑ k, dv (fun k => u (ez i j k)) k ^ 2
          + ∑ k, (∑ j, ∑ i, gr (fun i => u (ez i j k)) i ^ 2 + ∑ i, ∑ j, gr (fun j => u (ez i j k)) j ^ 2)) := by
  have hc : ∑ f, curl u f ^ 2
      = (∑ i, ∑ j, ∑ k, (gr (fun i => u (ey i j k)) i - gr (fun j => u (ex i j k)) j) ^ 2)
        + ((∑ i, ∑ j, ∑ k, (gr (fun i => u (ez i j k)) i - gr (fun k => u (ex i j k)) k) ^ 2)
        + ∑ i, ∑ j, ∑ k, (gr (fun j => u (ez i j k)) j - gr (fun k => u (ey i j k)) k) ^ 2) := by
    rw [sum_face]
    simp only [Fintype.sum_prod_type]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_) <;>
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_ <;>
      rw [curl_eq] <;> simp only [fedge, gr] <;> simp <;> ring
  have m1 : ∑ i, ∑ j, ∑ k, dv (fun i => u (ex i j k)) i * dv (fun j => u (ey i j k)) j
      = ∑ i, ∑ j, ∑ k, gr (fun i => u (ey i j k)) i * gr (fun j => u (ex i j k)) j := by
    have := fun k => mixed_terms (fun i j => u (ex i j k)) (fun i j => u (ey i j k))
    calc _ = ∑ k, ∑ i, ∑ j, dv (fun i => u (ex i j k)) i * dv (fun j => u (ey i j k)) j := by
          rw [sum_comm (γ := Fin (m + 1)) (s := univ) (t := univ)
            (f := fun k i => ∑ j, dv (fun i => u (ex i j k)) i * dv (fun j => u (ey i j k)) j)]
          exact sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ j, gr (fun i => u (ey i j k)) i * gr (fun j => u (ex i j k)) j :=
          sum_congr rfl fun k _ => this k
      _ = _ := by rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [sum_comm]
  have m2 : ∑ i, ∑ j, ∑ k, dv (fun i => u (ex i j k)) i * dv (fun k => u (ez i j k)) k
      = ∑ i, ∑ j, ∑ k, gr (fun i => u (ez i j k)) i * gr (fun k => u (ex i j k)) k := by
    have := fun j => mixed_terms (fun i k => u (ex i j k)) (fun i k => u (ez i j k))
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin m)))]
    exact sum_congr rfl fun j _ => this j
  have m3 : ∑ i, ∑ j, ∑ k, dv (fun j => u (ey i j k)) j * dv (fun k => u (ez i j k)) k
      = ∑ i, ∑ j, ∑ k, gr (fun j => u (ez i j k)) j * gr (fun k => u (ey i j k)) k :=
    sum_congr rfl fun i _ => mixed_terms (fun j k => u (ey i j k)) (fun j k => u (ez i j k))
  have hd : ∑ v, dvg u v ^ 2
      = ∑ i, ∑ j, ∑ k, dv (fun i => u (ex i j k)) i ^ 2 + ∑ i, ∑ j, ∑ k, dv (fun j => u (ey i j k)) j ^ 2
        + ∑ i, ∑ j, ∑ k, dv (fun k => u (ez i j k)) k ^ 2
        + 2 * (∑ i, ∑ j, ∑ k, dv (fun i => u (ex i j k)) i * dv (fun j => u (ey i j k)) j)
        + 2 * (∑ i, ∑ j, ∑ k, dv (fun i => u (ex i j k)) i * dv (fun k => u (ez i j k)) k)
        + 2 * (∑ i, ∑ j, ∑ k, dv (fun j => u (ey i j k)) j * dv (fun k => u (ez i j k)) k) := by
    rw [sum_vx]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold dvg; ring
  have sq2 : ∀ a b : ℝ, (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := fun a b => by ring
  rw [hc, hd, m1, m2, m3]
  simp only [sq2, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  -- reorder the sums
  have cyc : ∀ {a b c : ℕ} (G : Fin a → Fin b → Fin c → ℝ),
      ∑ j, ∑ k, ∑ i, G i j k = ∑ i, ∑ j, ∑ k, G i j k := by
    intro a b c G
    rw [sum_congr rfl fun j _ => sum_comm]; exact sum_comm
  have sw : ∀ {a b c : ℕ} (G : Fin a → Fin b → Fin c → ℝ),
      ∑ i, ∑ k, ∑ j, G i j k = ∑ i, ∑ j, ∑ k, G i j k := fun G => sum_congr rfl fun i _ => sum_comm
  have rv : ∀ {a b c : ℕ} (G : Fin a → Fin b → Fin c → ℝ),
      ∑ j, ∑ i, ∑ k, G i j k = ∑ i, ∑ j, ∑ k, G i j k := fun G => sum_comm
  have kji : ∀ {a b c : ℕ} (G : Fin a → Fin b → Fin c → ℝ),
      ∑ k, ∑ j, ∑ i, G i j k = ∑ i, ∑ j, ∑ k, G i j k := fun G => by
    rw [sum_congr rfl fun k _ => sum_comm, sum_comm]; exact sum_congr rfl fun i _ => sum_comm
  have kij : ∀ {a b c : ℕ} (G : Fin a → Fin b → Fin c → ℝ),
      ∑ k, ∑ i, ∑ j, G i j k = ∑ i, ∑ j, ∑ k, G i j k := fun G => by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
  rw [cyc fun i j k => dv (fun i => u (ex i j k)) i ^ 2,
    sw fun i j k => gr (fun j => u (ex i j k)) j ^ 2,
    sw fun i j k => dv (fun j => u (ey i j k)) j ^ 2,
    cyc fun i j k => gr (fun i => u (ey i j k)) i ^ 2,
    rv fun i j k => gr (fun k => u (ey i j k)) k ^ 2,
    kji fun i j k => gr (fun i => u (ez i j k)) i ^ 2,
    kij fun i j k => gr (fun j => u (ez i j k)) j ^ 2]
  ring

/-- One direction: Dirichlet along the edge, Neumann with zero mean across. -/
theorem one_dir (a : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ) (h0 : ∀ i, ∑ j, ∑ k, a i j k = 0) :
    2 * s1sq m * ∑ i, ∑ j, ∑ k, a i j k ^ 2
      ≤ ∑ j, ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2
        + ∑ i, (∑ k, ∑ j, gr (fun j => a i j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => a i j k) k ^ 2) := by
  have h1 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) =>
    sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) => poinc_dv fun i => a i j k
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => poinc_two (a i) (h0 i)
  simp only [← mul_sum] at h1 h2
  have e : ∑ j, ∑ k, ∑ i, a i j k ^ 2 = ∑ i, ∑ j, ∑ k, a i j k ^ 2 := by
    rw [sum_congr rfl fun j _ => sum_comm]; exact sum_comm
  rw [e] at h1
  linarith

/-- A Dirichlet field without divergence vanishes. -/
theorem dv_zero (hm : 1 ≤ m) {A : Fin m → ℝ} (h : ∀ k, dv A k = 0) (i : Fin m) : A i = 0 := by
  have := poinc_dv A
  simp only [h] at this
  have h2 : ∑ i, A i ^ 2 ≤ 0 := by
    have hp := s1sq_pos hm
    by_contra hc
    have := mul_pos hp (not_le.1 hc)
    simp at *; linarith
  have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (A i)).1
    (le_antisymm h2 (sum_nonneg fun _ _ => sq_nonneg _)) i (mem_univ i)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h3

/-- **Lowest stiffness.** On divergence-free fields `‖curl u‖² ≥ 2 s₁² ‖u‖²`. -/
theorem curl_gap (hm : 1 ≤ m) (u : Edge m → ℝ) (hd : ∀ v, dvg u v = 0) :
    2 * s1sq m * ∑ e, u e ^ 2 ≤ ∑ f, curl u f ^ 2 := by
  have w := weitz u
  simp only [hd] at w
  have z1 : ∀ i, ∑ j, ∑ k, u (ex i j k) = 0 := by
    refine dv_zero hm (A := fun i => ∑ j, ∑ k, u (ex i j k)) fun i => ?_
    rw [dv_sum]
    simp only [dv_sum]
    have := sum_congr rfl fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) =>
      sum_congr rfl fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) => hd (i, j, k)
    simp only [dvg, sum_add_distrib, sum_dv, sum_const_zero, add_zero] at this
    rw [sum_comm (f := fun j k => dv (fun j => u (ey i j k)) j)] at this
    simpa only [sum_dv, sum_const_zero, add_zero] using this
  have z2 : ∀ j, ∑ i, ∑ k, u (ey i j k) = 0 := by
    refine dv_zero hm (A := fun j => ∑ i, ∑ k, u (ey i j k)) fun j => ?_
    rw [dv_sum]
    simp only [dv_sum]
    have := sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) =>
      sum_congr rfl fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) => hd (i, j, k)
    simp only [dvg, sum_add_distrib, sum_dv, sum_const_zero, add_zero] at this
    rw [sum_comm (f := fun i k => dv (fun i => u (ex i j k)) i)] at this
    simpa only [sum_dv, sum_const_zero, zero_add] using this
  have z3 : ∀ k, ∑ i, ∑ j, u (ez i j k) = 0 := by
    refine dv_zero hm (A := fun k => ∑ i, ∑ j, u (ez i j k)) fun k => ?_
    rw [dv_sum]
    simp only [dv_sum]
    have := sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) =>
      sum_congr rfl fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) => hd (i, j, k)
    simp only [dvg, sum_add_distrib, sum_dv, sum_const_zero, add_zero] at this
    rw [sum_comm (f := fun i j => dv (fun i => u (ex i j k)) i)] at this
    simpa only [sum_dv, sum_const_zero, zero_add] using this
  have a1 := one_dir (fun i j k => u (ex i j k)) z1
  have a2 := one_dir (fun j i k => u (ey i j k)) z2
  have a3 := one_dir (fun k i j => u (ez i j k)) z3
  have e : ∑ e, u e ^ 2 = ∑ i, ∑ j, ∑ k, u (ex i j k) ^ 2 + (∑ j, ∑ i, ∑ k, u (ey i j k) ^ 2
      + ∑ k, ∑ i, ∑ j, u (ez i j k) ^ 2) := by
    rw [sum_edge]
    simp only [Fintype.sum_prod_type]
    congr 2
    · exact sum_comm
    · rw [sum_congr rfl fun i _ => sum_comm]; exact sum_comm
  rw [e]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero] at w
  rw [w]
  linarith

/-! ### Equality -/

/-- Lowest Dirichlet mode. -/
noncomputable def md (m : ℕ) (i : Fin m) : ℝ := Real.sin ((i + 1 : ℕ) * th m)

theorem md_pos (i : Fin m) : 0 < md m i := sin_pos_k (by omega) (by have := i.2; omega)

theorem gr_dv_md (i : Fin m) : gr (dv (md m)) i = s1sq m * md m i := by
  have a : (Fin.cons 0 (md m) : Fin (m + 1) → ℝ) i.castSucc = Real.sin ((i : ℕ) * th m) := by
    obtain ⟨i, hi⟩ := i
    rcases i with _ | n
    · have : (Fin.castSucc (⟨0, hi⟩ : Fin m)) = 0 := rfl
      rw [this]; simp
    · have : (Fin.castSucc (⟨n + 1, hi⟩ : Fin m)) = Fin.succ (⟨n, by omega⟩ : Fin m) := rfl
      rw [this, Fin.cons_succ]; rfl
  have b : (Fin.snoc (md m) 0 : Fin (m + 1) → ℝ) i.succ = Real.sin ((i + 2 : ℕ) * th m) := by
    by_cases h : (i : ℕ) + 1 < m
    · have : i.succ = Fin.castSucc (⟨i + 1, h⟩ : Fin m) := rfl
      rw [this, Fin.snoc_castSucc]; rfl
    · have h' : (i : ℕ) + 1 = m := by have := i.2; omega
      have : i.succ = Fin.last m := Fin.ext h'
      rw [this, Fin.snoc_last]
      have e : ((i + 2 : ℕ) : ℝ) * th m = Real.pi := by
        have : ((i + 2 : ℕ) : ℝ) = m + 1 := by
          have h'' : ((i : ℕ) : ℝ) + 1 = m := by exact_mod_cast h'
          push_cast; linarith
        rw [this]; unfold th; field_simp
      rw [e, Real.sin_pi]
  unfold gr dv
  rw [Fin.cons_succ, Fin.snoc_castSucc, a, b]
  have x : ((i + 2 : ℕ) : ℝ) * th m = (i + 1 : ℕ) * th m + th m := by push_cast; ring
  have y : ((i : ℕ) : ℝ) * th m = (i + 1 : ℕ) * th m - th m := by push_cast; ring
  rw [x, y, Real.sin_add, Real.sin_sub, md, s1sq]; ring

/-- An explicit field at the lowest stiffness. -/
noncomputable def lowU (m : ℕ) : Edge m → ℝ
  | Sum.inl (i, j, _) => md m i * dv (md m) j
  | Sum.inr (Sum.inl (i, j, _)) => -(dv (md m) i * md m j)
  | Sum.inr (Sum.inr _) => 0

theorem dv_smul (c : ℝ) (v : Fin m → ℝ) (k : Fin (m + 1)) : dv (fun i => c * v i) k = c * dv v k := by
  unfold dv
  rw [mul_sub]
  congr 1
  · refine Fin.cases ?_ (fun i => ?_) k <;> simp
  · refine Fin.lastCases ?_ (fun i => ?_) k <;> simp

theorem lowU_dvg (v : Vx m) : dvg (lowU m) v = 0 := by
  obtain ⟨i, j, k⟩ := v
  have a : dv (fun i => lowU m (ex i j k)) i = dv (md m) j * dv (md m) i := by
    rw [← dv_smul]; congr 1; funext i; simp [lowU, mul_comm]
  have b : dv (fun j => lowU m (ey i j k)) j = -dv (md m) i * dv (md m) j := by
    rw [← dv_smul]; congr 1; funext j; simp [lowU]
  have c : dv (fun k' => lowU m (ez i j k')) k = 0 := by
    have := dv_smul 0 (md m) k
    simpa [lowU] using this
  unfold dvg
  rw [a, b, c]; ring

theorem lowU_curl (m : ℕ) : ∑ f, curl (lowU m) f ^ 2 = 2 * s1sq m * ∑ e, lowU m e ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, md m i ^ 2 := ⟨_, rfl⟩
  have hN : ∑ k, dv (md m) k ^ 2 = s1sq m * S := by
    have := dv_adj (dv (md m)) (md m)
    simp only [gr_dv_md] at this
    rw [hS, mul_sum]
    calc _ = ∑ k, dv (md m) k * dv (md m) k := sum_congr rfl fun _ _ => sq _
      _ = _ := this.trans (sum_congr rfl fun _ _ => by ring)
  have hc1 : ∀ i j k, curl (lowU m) (Sum.inl (i, j, k)) = -(2 * s1sq m) * (md m i * md m j) := by
    intro i j k
    have x := gr_dv_md i
    have y := gr_dv_md j
    unfold gr at x y
    rw [curl_eq]
    simp only [fedge, lowU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-md m j) * x + (-md m i) * y
  have hc2 : ∀ i j k, curl (lowU m) (Sum.inr (Sum.inl (i, j, k))) = 0 := by
    intro i j k; rw [curl_eq]; simp [fedge, lowU]
  have hc3 : ∀ i j k, curl (lowU m) (Sum.inr (Sum.inr (i, j, k))) = 0 := by
    intro i j k; rw [curl_eq]; simp [fedge, lowU]
  have p1 : ∑ i, ∑ j, ∑ _k : Fin (m + 1), (md m i * md m j) ^ 2 = (m + 1) * (S * S) := by
    simp only [mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [← hS, ← sum_mul, ← hS]; push_cast; ring
  rw [sum_face, sum_edge]
  simp only [Fintype.sum_prod_type, hc1, hc2, hc3]
  have q1 : ∑ i, ∑ j, ∑ k, lowU m (Sum.inl (i, j, k)) ^ 2 = (m + 1) * (S * (s1sq m * S)) := by
    simp only [lowU, mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [hN, ← sum_mul, ← hS]; push_cast; ring
  have q2 : ∑ i, ∑ j, ∑ k, lowU m (Sum.inr (Sum.inl (i, j, k))) ^ 2 = (m + 1) * (S * (s1sq m * S)) := by
    simp only [lowU, neg_sq, mul_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [← hS, ← sum_mul, hN]; push_cast; ring
  have q3 : ∑ i, ∑ j, ∑ k, lowU m (Sum.inr (Sum.inr (i, j, k))) ^ 2 = 0 := by simp [lowU]
  rw [q1, q2, q3]
  have p2 : ∑ i, ∑ j, ∑ _k : Fin (m + 1), (-(2 * s1sq m) * (md m i * md m j)) ^ 2
      = (2 * s1sq m) ^ 2 * ((m + 1) * (S * S)) := by
    rw [← p1]; simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [p2]; simp; ring

theorem lowU_ne (hm : 1 ≤ m) : 0 < ∑ e, lowU m e ^ 2 := by
  have h : 0 < ∑ k, dv (md m) k ^ 2 := by
    refine lt_of_lt_of_le ?_ (poinc_dv (md m))
    have : 0 < ∑ i, md m i ^ 2 :=
      sum_pos (fun i _ => pow_pos (md_pos i) 2) ⟨⟨0, hm⟩, mem_univ _⟩
    exact mul_pos (s1sq_pos hm) this
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin (m + 1))), 0 < dv (md m) j ^ 2 :=
    exists_lt_of_sum_lt (by simpa using h)
  have h2 : 0 < lowU m (ex ⟨0, hm⟩ j 0) ^ 2 := by
    simp only [lowU, mul_pow]; exact mul_pos (pow_pos (md_pos _) 2) hj
  exact lt_of_lt_of_le h2 (single_le_sum (f := fun e => lowU m e ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _))

end P4
