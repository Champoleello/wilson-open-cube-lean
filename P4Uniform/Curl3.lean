import P4Uniform.Modes

/-!
# The second stiffness of the open cube

On divergence-free fields orthogonal to three explicit fields `‖curl u‖² ≥ 3 s₁² ‖u‖²`. The three fields are
divergence-free, pairwise orthogonal, and have `‖curl u‖² = 2 s₁² ‖u‖²`.
-/

open Finset Matrix

namespace P4

variable {m : ℕ}

/-! ### Orthonormal bases in one dimension -/

/-- Dirichlet eigenvalues. -/
noncomputable def lam (m : ℕ) (p : Fin m) : ℝ := 2 - 2 * Real.cos ((p + 1 : ℕ) * th m)

noncomputable def sn (m : ℕ) (p i : Fin m) : ℝ := Real.sin ((p + 1 : ℕ) * ((i + 1 : ℕ) * th m))

theorem gr_dv_sn (p i : Fin m) : gr (dv (sn m p)) i = lam m p * sn m p i := by
  have a : (Fin.cons 0 (sn m p) : Fin (m + 1) → ℝ) i.castSucc
      = Real.sin ((p + 1 : ℕ) * ((i : ℕ) * th m)) := by
    obtain ⟨i, hi⟩ := i
    rcases i with _ | n
    · have : (Fin.castSucc (⟨0, hi⟩ : Fin m)) = 0 := rfl
      rw [this]; simp
    · have : (Fin.castSucc (⟨n + 1, hi⟩ : Fin m)) = Fin.succ (⟨n, by omega⟩ : Fin m) := rfl
      rw [this, Fin.cons_succ]; rfl
  have b : (Fin.snoc (sn m p) 0 : Fin (m + 1) → ℝ) i.succ
      = Real.sin ((p + 1 : ℕ) * ((i + 2 : ℕ) * th m)) := by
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
      rw [e, Real.sin_nat_mul_pi]
  unfold gr dv
  rw [Fin.cons_succ, Fin.snoc_castSucc, a, b]
  have x : ((p + 1 : ℕ) : ℝ) * (((i + 2 : ℕ) : ℝ) * th m)
      = (p + 1 : ℕ) * ((i + 1 : ℕ) * th m) + (p + 1 : ℕ) * th m := by push_cast; ring
  have y : ((p + 1 : ℕ) : ℝ) * (((i : ℕ) : ℝ) * th m)
      = (p + 1 : ℕ) * ((i + 1 : ℕ) * th m) - (p + 1 : ℕ) * th m := by push_cast; ring
  rw [x, y, Real.sin_add, Real.sin_sub, sn, lam]; ring

theorem ang_mem (p : Fin m) : ((p + 1 : ℕ) : ℝ) * th m ∈ Set.Icc 0 Real.pi := by
  have h0 := (th_pos m).le
  refine ⟨by positivity, ?_⟩
  have h : ((p + 1 : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ p.2.le
  calc _ ≤ ((m : ℝ) + 1) * th m := mul_le_mul_of_nonneg_right h h0
    _ = _ := by unfold th; field_simp

theorem lam_inj {p q : Fin m} (h : lam m p = lam m q) : p = q := by
  have := Real.injOn_cos (ang_mem p) (ang_mem q) (by unfold lam at h; linarith)
  have h2 := mul_right_cancel₀ (th_pos m).ne' this
  have : (p : ℕ) + 1 = q + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

theorem lam_zero {p : Fin m} (h : (p : ℕ) = 0) : lam m p = s1sq m := by
  unfold lam s1sq; rw [h]; simp

theorem lam_ge {p : Fin m} (h : (p : ℕ) ≠ 0) : 2 * s1sq m ≤ lam m p := by
  have hm : 2 ≤ m := by have := p.2; omega
  have t0 := th_pos m
  have half : th m ≤ Real.pi / 2 := by
    unfold th
    refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ?_
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have c0 : 0 ≤ Real.cos (th m) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) half
  have c1 := Real.cos_le_one (th m)
  have mono : Real.cos ((p + 1 : ℕ) * th m) ≤ Real.cos (2 * th m) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (ang_mem p).2 ?_
    refine mul_le_mul_of_nonneg_right ?_ t0.le
    have : 2 ≤ (p : ℕ) + 1 := by omega
    exact_mod_cast this
  rw [Real.cos_two_mul] at mono
  unfold lam s1sq
  nlinarith

theorem lam_ge1 (p : Fin m) : s1sq m ≤ lam m p := by
  by_cases h : (p : ℕ) = 0
  · exact (lam_zero h).ge
  · have := lam_ge h; have := s1sq_nonneg m; linarith

theorem lam_pos (p : Fin m) : 0 < lam m p :=
  (s1sq_pos (by have := p.2; omega)).trans_le (lam_ge1 p)

theorem gd_symm (u v : Fin m → ℝ) : ∑ i, gr (dv u) i * v i = ∑ i, gr (dv v) i * u i := by
  rw [← dv_adj, ← dv_adj]; exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Parseval for a square matrix with orthonormal rows. -/
theorem pars {n : ℕ} {S : Fin n → Fin n → ℝ} (h : ∀ p q, ∑ i, S p i * S q i = if p = q then 1 else 0)
    (v : Fin n → ℝ) : ∑ p, (∑ i, S p i * v i) ^ 2 = ∑ i, v i ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ, M = Matrix.of S := ⟨_, rfl⟩
  have h1 : M * Mᵀ = 1 := by
    ext p q; rw [Matrix.mul_apply, Matrix.one_apply, ← h p q, hM]; rfl
  have h2 := mul_eq_one_comm.1 h1
  calc _ = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by rw [hM]; exact sum_congr rfl fun _ _ => sq _
    _ = v ⬝ᵥ (Mᵀ * M) *ᵥ v := by
        rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
    _ = _ := by rw [h2, one_mulVec]; exact sum_congr rfl fun _ _ => (sq _).symm

theorem dir_basis (m : ℕ) : ∃ S : Fin m → Fin m → ℝ,
    (∀ p q, ∑ i, S p i * S q i = if p = q then 1 else 0) ∧ (∀ p i, gr (dv (S p)) i = lam m p * S p i) ∧
    ∀ p : Fin m, (p : ℕ) = 0 → ∃ c, ∀ i, S p i = c * md m i := by
  have pos : ∀ p : Fin m, 0 < ∑ i, sn m p i ^ 2 := fun p => by
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0, by have := p.2; omega⟩, mem_univ _, ?_⟩
    have : 0 < sn m p ⟨0, by have := p.2; omega⟩ := by
      unfold sn; simpa using sin_pos_k (m := m) (k := p + 1) (by omega) p.2
    positivity
  obtain ⟨N, hN⟩ : ∃ N : Fin m → ℝ, N = fun p => (√(∑ i, sn m p i ^ 2))⁻¹ := ⟨_, rfl⟩
  refine ⟨fun p i => N p * sn m p i, fun p q => ?_, fun p i => ?_, fun p hp => ⟨N p, fun i => ?_⟩⟩
  · have e : ∀ i, N p * sn m p i * (N q * sn m q i) = N p * N q * (sn m p i * sn m q i) := fun i => by ring
    simp only [e, ← mul_sum]
    split_ifs with h
    · subst h
      have := Real.mul_self_sqrt (pos p).le
      simp only [← sq (sn m p _)]
      have np := Real.sqrt_pos.2 (pos p)
      rw [hN]; dsimp only
      rw [← mul_inv, this, inv_mul_cancel₀ (pos p).ne']
    · have := gd_symm (sn m p) (sn m q)
      simp only [gr_dv_sn] at this
      have x1 : ∑ i, lam m p * sn m p i * sn m q i = lam m p * ∑ i, sn m p i * sn m q i := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have x2 : ∑ i, lam m q * sn m q i * sn m p i = lam m q * ∑ i, sn m p i * sn m q i := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [x1, x2] at this
      have z : ∑ i, sn m p i * sn m q i = 0 := by
        by_contra hz; exact h (lam_inj (mul_right_cancel₀ hz this))
      rw [z, mul_zero]
  · have : gr (dv fun i => N p * sn m p i) i = N p * gr (dv (sn m p)) i := by
      unfold gr; rw [dv_smul, dv_smul]; ring
    rw [this, gr_dv_sn]; ring
  · have : sn m p i = md m i := by
      unfold sn md; rw [hp]; norm_num
    exact congrArg (N p * ·) this

/-- Neumann eigenvalues. -/
noncomputable def lam' (m : ℕ) : Fin (m + 1) → ℝ := Fin.cons 0 (lam m)

/-- Data of the two bases. -/
theorem bases (m : ℕ) : ∃ (S : Fin m → Fin m → ℝ) (C : Fin (m + 1) → Fin (m + 1) → ℝ),
    (∀ v : Fin m → ℝ, ∑ p, (∑ i, S p i * v i) ^ 2 = ∑ i, v i ^ 2) ∧
    (∀ v : Fin (m + 1) → ℝ, ∑ p, (∑ i, C p i * v i) ^ 2 = ∑ i, v i ^ 2) ∧
    (∀ v : Fin m → ℝ, ∑ k, dv v k ^ 2 = ∑ p, lam m p * (∑ i, S p i * v i) ^ 2) ∧
    (∀ f : Fin (m + 1) → ℝ, ∑ i, gr f i ^ 2 = ∑ p, lam' m p * (∑ i, C p i * f i) ^ 2) ∧
    (∃ c, ∀ k, C 0 k = c) ∧ (∀ p : Fin m, (p : ℕ) = 0 → ∃ c, ∀ i, S p i = c * md m i) ∧
    ∀ p : Fin m, (p : ℕ) = 0 → ∃ c, ∀ k, C p.succ k = c * dv (md m) k := by
  obtain ⟨S, h1, h2, h3⟩ := dir_basis m
  obtain ⟨C, hC⟩ : ∃ C : Fin (m + 1) → Fin (m + 1) → ℝ,
    C = Fin.cons (fun _ => (√((m : ℝ) + 1))⁻¹) fun p k => (√(lam m p))⁻¹ * dv (S p) k := ⟨_, rfl⟩
  have C0 : ∀ k, C 0 k = (√((m : ℝ) + 1))⁻¹ := fun k => by rw [hC]; rfl
  have Cs : ∀ p k, C (Fin.succ p) k = (√(lam m p))⁻¹ * dv (S p) k := fun p k => by rw [hC]; rfl
  have sl : ∀ p, 0 < √(lam m p) := fun p => Real.sqrt_pos.2 (lam_pos p)
  have sl2 : ∀ p, √(lam m p) * √(lam m p) = lam m p := fun p => Real.mul_self_sqrt (lam_pos p).le
  have dd : ∀ p (v : Fin m → ℝ), ∑ k, dv (S p) k * dv v k = lam m p * ∑ i, S p i * v i := fun p v => by
    rw [dv_adj, mul_sum]; exact sum_congr rfl fun i _ => by rw [h2]; ring
  have oC : ∀ p q, ∑ k, C p k * C q k = if p = q then 1 else 0 := by
    intro p q
    have mp : (0 : ℝ) < m + 1 := by positivity
    refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
    · simp only [C0, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_inv, Real.mul_self_sqrt mp.le]; push_cast; exact mul_inv_cancel₀ mp.ne'
    · simp only [C0, Cs, ← mul_sum, sum_dv, mul_zero]
      rw [if_neg (Fin.succ_ne_zero q).symm]
    · simp only [C0, Cs, ← sum_mul, ← mul_sum, sum_dv, mul_zero, zero_mul]
      rw [if_neg (Fin.succ_ne_zero p)]
    · have e : ∀ k, C p.succ k * C q.succ k
          = (√(lam m p))⁻¹ * (√(lam m q))⁻¹ * (dv (S p) k * dv (S q) k) := fun k => by rw [Cs, Cs]; ring
      simp only [e, ← mul_sum, dd, h1, Fin.succ_inj]
      split_ifs with h
      · subst h; rw [← mul_inv, sl2, mul_one, inv_mul_cancel₀ (lam_pos p).ne']
      · simp
  refine ⟨S, C, pars h1, pars oC, fun v => ?_, fun f => ?_, ⟨_, C0⟩, h3, fun p hp => ?_⟩
  · rw [← pars oC, Fin.sum_univ_succ]
    simp only [C0, Cs, ← mul_sum, sum_dv, mul_zero, mul_assoc, dd]
    rw [zero_pow two_ne_zero, zero_add]
    refine sum_congr rfl fun p _ => ?_
    have : (√(lam m p))⁻¹ * (lam m p * ∑ i, S p i * v i) = √(lam m p) * ∑ i, S p i * v i := by
      calc _ = (√(lam m p))⁻¹ * (√(lam m p) * √(lam m p)) * ∑ i, S p i * v i := by rw [sl2]; ring
        _ = _ := by rw [inv_mul_cancel_left₀ (sl p).ne']
    rw [this, mul_pow, Real.sq_sqrt (lam_pos p).le]
  · rw [← pars h1, Fin.sum_univ_succ]
    have l0 : lam' m 0 = 0 := rfl
    rw [l0, zero_mul, zero_add]
    refine sum_congr rfl fun p _ => ?_
    have ls : lam' m p.succ = lam m p := rfl
    have a : ∑ i, S p i * gr f i = ∑ k, dv (S p) k * f k := by
      simp only [mul_comm (S p _), mul_comm (dv _ _)]; exact (dv_adj f (S p)).symm
    simp only [ls, Cs, mul_assoc, ← mul_sum]
    rw [a, mul_pow, inv_pow, Real.sq_sqrt (lam_pos p).le, mul_inv_cancel_left₀ (lam_pos p).ne']
  · obtain ⟨c, hc⟩ := h3 p hp
    refine ⟨(√(lam m p))⁻¹ * c, fun k => ?_⟩
    have : S p = fun i => c * md m i := funext hc
    rw [Cs, this, dv_smul]; ring

/-! ### One component of the field -/

theorem gr_lin {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : Fin (m + 1) → ι → ℝ) (i : Fin m) :
    ∑ k ∈ s, c k * gr (fun j => f j k) i = gr (fun j => ∑ k ∈ s, c k * f j k) i := by
  unfold gr; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem dv_lin {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : Fin m → ι → ℝ) (k : Fin (m + 1)) :
    ∑ a ∈ s, c a * dv (fun j => f j a) k = dv (fun j => ∑ a ∈ s, c a * f j a) k := by
  rw [dv_sum]; exact sum_congr rfl fun a _ => (dv_smul _ _ _).symm

/-- Second level for one component. -/
theorem one_dir3 (a : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ) (h0 : ∀ i, ∑ j, ∑ k, a i j k = 0)
    (h1 : ∑ i, ∑ j, ∑ k, md m i * dv (md m) j * a i j k = 0)
    (h2 : ∑ i, ∑ j, ∑ k, md m i * dv (md m) k * a i j k = 0) :
    3 * s1sq m * ∑ i, ∑ j, ∑ k, a i j k ^ 2
      ≤ ∑ j, ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2
        + ∑ i, (∑ k, ∑ j, gr (fun j => a i j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => a i j k) k ^ 2) := by
  obtain ⟨S, C, pS, pC, eD, eN, ⟨c0, hc0⟩, S0, C1⟩ := bases m
  obtain ⟨b, hb⟩ : ∃ b : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ, b = fun i j r => ∑ k, C r k * a i j k :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ, c = fun i q r => ∑ j, C q j * b i j r :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ, d = fun p q r => ∑ i, S p i * c i q r :=
    ⟨_, rfl⟩
  have Pb : ∀ i j, ∑ k, a i j k ^ 2 = ∑ r, b i j r ^ 2 := fun i j => by rw [hb]; exact (pC _).symm
  have Pc : ∀ i r, ∑ j, b i j r ^ 2 = ∑ q, c i q r ^ 2 := fun i r => by
    rw [hc]; exact (pC fun j => b i j r).symm
  have Pd : ∀ q r, ∑ i, c i q r ^ 2 = ∑ p, d p q r ^ 2 := fun q r => by
    rw [hd]; exact (pS fun i => c i q r).symm
  have n0 : ∑ i, ∑ j, ∑ k, a i j k ^ 2 = ∑ p, ∑ q, ∑ r, d p q r ^ 2 := by
    calc _ = ∑ i, ∑ j, ∑ r, b i j r ^ 2 := sum_congr rfl fun i _ => sum_congr rfl fun j _ => Pb i j
      _ = ∑ i, ∑ r, ∑ q, c i q r ^ 2 := sum_congr rfl fun i _ => by
          rw [sum_comm]; exact sum_congr rfl fun r _ => Pc i r
      _ = ∑ r, ∑ q, ∑ p, d p q r ^ 2 := by
          rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun q _ => Pd q r
      _ = _ := by
          rw [sum_congr rfl fun r _ => sum_comm, sum_comm]; exact sum_congr rfl fun p _ => sum_comm
  have nk : ∑ i, ∑ j, ∑ k, gr (fun k => a i j k) k ^ 2 = ∑ p, ∑ q, ∑ r, lam' m r * d p q r ^ 2 := by
    calc _ = ∑ i, ∑ j, ∑ r, lam' m r * b i j r ^ 2 := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          rw [hb]; exact eN _
      _ = ∑ i, ∑ r, lam' m r * ∑ q, c i q r ^ 2 := sum_congr rfl fun i _ => by
          rw [sum_comm]; exact sum_congr rfl fun r _ => by rw [← mul_sum, Pc]
      _ = ∑ r, lam' m r * ∑ q, ∑ p, d p q r ^ 2 := by
          rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
          rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun q _ => Pd q r
      _ = _ := by
          simp only [mul_sum]
          rw [sum_congr rfl fun r _ => sum_comm, sum_comm]; exact sum_congr rfl fun p _ => sum_comm
  have nj : ∑ i, ∑ k, ∑ j, gr (fun j => a i j k) j ^ 2 = ∑ p, ∑ q, ∑ r, lam' m q * d p q r ^ 2 := by
    calc _ = ∑ i, ∑ j, ∑ r, gr (fun j => b i j r) j ^ 2 := sum_congr rfl fun i _ => by
          rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
          rw [← pC]; refine sum_congr rfl fun r _ => ?_
          rw [hb, gr_lin]
      _ = ∑ i, ∑ r, ∑ q, lam' m q * c i q r ^ 2 := sum_congr rfl fun i _ => by
          rw [sum_comm]; exact sum_congr rfl fun r _ => by rw [hc]; exact eN fun j => b i j r
      _ = ∑ r, ∑ q, lam' m q * ∑ p, d p q r ^ 2 := by
          rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun q _ => by rw [← mul_sum, Pd]
      _ = _ := by
          simp only [mul_sum]
          rw [sum_congr rfl fun r _ => sum_comm, sum_comm]; exact sum_congr rfl fun p _ => sum_comm
  have ni : ∑ j, ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2 = ∑ p, ∑ q, ∑ r, lam m p * d p q r ^ 2 := by
    calc _ = ∑ j, ∑ r, ∑ i, dv (fun i => b i j r) i ^ 2 := sum_congr rfl fun j _ => by
          rw [sum_comm, sum_comm (s := (univ : Finset (Fin (m + 1)))) (t := univ)
            (f := fun r i => dv (fun i => b i j r) i ^ 2)]
          refine sum_congr rfl fun i _ => ?_
          rw [← pC]; refine sum_congr rfl fun r _ => ?_
          rw [hb, dv_lin]
      _ = ∑ r, ∑ q, ∑ i, dv (fun i => c i q r) i ^ 2 := by
          rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
          rw [sum_comm, sum_comm (s := (univ : Finset (Fin (m + 1)))) (t := univ)
            (f := fun q i => dv (fun i => c i q r) i ^ 2)]
          refine sum_congr rfl fun i _ => ?_
          rw [← pC]; refine sum_congr rfl fun q _ => ?_
          rw [hc, dv_lin]
      _ = ∑ r, ∑ q, ∑ p, lam m p * d p q r ^ 2 := sum_congr rfl fun r _ => sum_congr rfl fun q _ => by
          rw [hd]; exact eD fun i => c i q r
      _ = _ := by
          rw [sum_congr rfl fun r _ => sum_comm, sum_comm]; exact sum_congr rfl fun p _ => sum_comm
  have full : ∀ p q r, d p q r = ∑ i, ∑ j, ∑ k, S p i * C q j * C r k * a i j k := fun p q r => by
    rw [hd, hc, hb]; simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have z0 : ∀ p, d p 0 0 = 0 := fun p => by
    rw [full]
    refine sum_eq_zero fun i _ => ?_
    simp only [hc0, ← mul_sum, h0, mul_zero]
  have z1 : ∀ (p p' : Fin m), (p : ℕ) = 0 → (p' : ℕ) = 0 → d p p'.succ 0 = 0 := fun p p' hp hp' => by
    obtain ⟨x, hx⟩ := S0 p hp
    obtain ⟨y, hy⟩ := C1 p' hp'
    rw [full]
    simp only [hx, hy, hc0]
    have : ∀ i j k, x * md m i * (y * dv (md m) j) * c0 * a i j k
        = x * y * c0 * (md m i * dv (md m) j * a i j k) := fun i j k => by ring
    simp only [this, ← mul_sum] at h1 ⊢; rw [h1, mul_zero]
  have z2 : ∀ (p p' : Fin m), (p : ℕ) = 0 → (p' : ℕ) = 0 → d p 0 p'.succ = 0 := fun p p' hp hp' => by
    obtain ⟨x, hx⟩ := S0 p hp
    obtain ⟨y, hy⟩ := C1 p' hp'
    rw [full]
    simp only [hx, hy, hc0]
    have : ∀ i j k, x * md m i * c0 * (y * dv (md m) k) * a i j k
        = x * y * c0 * (md m i * dv (md m) k * a i j k) := fun i j k => by ring
    simp only [this, ← mul_sum, h2, mul_zero]
  rw [sum_add_distrib, n0, nk, nj, ni, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  have goal : d p q r = 0 ∨ 3 * s1sq m ≤ lam m p + (lam' m q + lam' m r) := by
    have l0 : lam' m 0 = 0 := rfl
    have ls : ∀ p : Fin m, lam' m p.succ = lam m p := fun _ => rfl
    have g1 := lam_ge1 (m := m)
    have g2 := fun p : Fin m => lam_ge (p := p)
    refine Fin.cases ?_ (fun q => ?_) q <;> refine Fin.cases ?_ (fun r => ?_) r
    · exact Or.inl (z0 p)
    · by_cases h : (r : ℕ) = 0
      · by_cases h' : (p : ℕ) = 0
        · exact Or.inl (z2 p r h' h)
        · right; rw [l0, ls]; linarith [g1 r, g2 p h']
      · right; rw [l0, ls]; linarith [g1 p, g2 r h]
    · by_cases h : (q : ℕ) = 0
      · by_cases h' : (p : ℕ) = 0
        · exact Or.inl (z1 p q h' h)
        · right; rw [l0, ls]; linarith [g1 q, g2 p h']
      · right; rw [l0, ls]; linarith [g1 p, g2 q h]
    · right; rw [ls, ls]; linarith [g1 p, g1 q, g1 r]
  rcases goal with h | h
  · rw [h]; simp
  · calc _ ≤ (lam m p + (lam' m q + lam' m r)) * d p q r ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by ring

end P4
