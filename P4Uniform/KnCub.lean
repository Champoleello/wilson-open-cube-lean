import P4Uniform.KnFun
import P4Uniform.GNewton

/-!
# The cubic term and the remainder of the Wilson exponent as structures of section 8
-/

open Finset

namespace P4
variable {m : ℕ}

/-- The six pairs of positions in a word. -/
def prs : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Words: faces with either endpoint, and links. -/
abbrev Wo (m : ℕ) := (Face m × Fin 2) ⊕ Edge m

variable (n : NC m)

/-- The four letters of a word, for one colour. -/
noncomputable def Lt : Wo m → Fin 4 → S0 m →ₗ[ℝ] ℝ
  | .inl (f, i), j => sgn j • (if i = 0 then LA n (fedge f j) else LB n (fedge f j))
  | .inr e, j => ![LT n (src e), LB n e, -LT n (tgt e), -LA n e] j

/-- Weight of a word in the exponent. -/
noncomputable def ww : Wo m → ℝ
  | .inl _ => 1 / 2
  | .inr _ => 1

/-- Sum of the letters. -/
noncomputable def Zt (w : Wo m) : S0 m →ₗ[ℝ] ℝ := ∑ j, Lt n w j

theorem Zt_face (f : Face m) (i : Fin 2) (s : S0 m) : Zt n (.inl (f, i)) s
    = curl (bE n (if i = 0 then fun k => s (.inl k) else fun k => s (.inr (.inl k)))) f := by
  unfold Zt curl
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  change (sgn j • (if i = 0 then LA n (fedge f j) else LB n (fedge f j)) : S0 m →ₗ[ℝ] ℝ) s = _
  split_ifs <;> rfl

theorem Zt_link (e : Edge m) (s : S0 m) : Zt n (.inr e) s = LT n (src e) s - LT n (tgt e) s + LB n e s - LA n e s := by
  unfold Zt
  rw [LinearMap.sum_apply, Fin.sum_univ_four]
  simp [Lt]; ring

theorem Zt_sum (s : S0 m) : ∑ w, ww w * Zt n w s ^ 2 = N0 n s := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Zt_face, Zt_link, ww, one_mul, if_true, sum_add_distrib, ← mul_sum]
  rw [if_neg (by decide), bE_curl, bE_curl, link_sq]
  unfold N0 Nsq; simp only [one_mul]; ring

variable (hm : 1 ≤ m)
include hm

theorem Lt_sq (w : Wo m) (j : Fin 4) (s : S0 m) : Lt n w j s ^ 2 ≤ 486 * N0 n s := by
  obtain ⟨a, b, t, -⟩ := site_bds n hm s
  have sg2 : ∀ j, sgn j ^ 2 = 1 := fun j => by fin_cases j <;> simp [sgn]
  rcases w with ⟨f, i⟩ | e
  · unfold Lt
    rw [LinearMap.smul_apply, smul_eq_mul, mul_pow, sg2, one_mul]
    split_ifs
    · exact a _
    · exact b _
  · fin_cases j
    · exact t _
    · exact b _
    · simpa [Lt] using t (tgt e)
    · simpa [Lt] using a e

theorem Lt_four (j : Fin 4) (s : S0 m) : ∑ w, Lt n w j s ^ 4 ≤ 194400 * m * N0 n s ^ 2 := by
  obtain ⟨-, -, -, -, -, -, a, b, t⟩ := site_bds n hm s
  have sg2 : ∀ j, sgn j ^ 4 = 1 := fun j => by fin_cases j <;> norm_num [sgn]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have q : 0 ≤ (m : ℝ) * N0 n s ^ 2 := by positivity
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∑ f, ∑ i : Fin 2, Lt n (.inl (f, i)) j s ^ 4 ≤ 129600 * m * N0 n s ^ 2 := by
    simp only [Fin.sum_univ_two, sum_add_distrib]
    have e0 : ∑ f, Lt n (.inl (f, 0)) j s ^ 4 = ∑ f, LA n (fedge f j) s ^ 4 := sum_congr rfl fun f _ => by
      change (sgn j * LA n (fedge f j) s) ^ 4 = _; rw [mul_pow, sg2, one_mul]
    have e1 : ∑ f, Lt n (.inl (f, 1)) j s ^ 4 = ∑ f, LB n (fedge f j) s ^ 4 := sum_congr rfl fun f _ => by
      change (sgn j * LB n (fedge f j) s) ^ 4 = _; rw [mul_pow, sg2, one_mul]
    rw [e0, e1]
    have x := sum_slot (G := fun e => LA n e s ^ 4) (fun e => by positivity) j
    have y := sum_slot (G := fun e => LB n e s ^ 4) (fun e => by positivity) j
    linarith
  have h2 : ∑ e, Lt n (.inr e) j s ^ 4 ≤ 64800 * m * N0 n s ^ 2 := by
    have v := sum_src_tgt (f := fun v => LT n v s ^ 4) fun v => by positivity
    fin_cases j
    · refine v.1.trans ?_; linarith
    · change ∑ e, LB n e s ^ 4 ≤ _; linarith
    · have : ∑ e, Lt n (.inr e) 2 s ^ 4 = ∑ e, LT n (tgt e) s ^ 4 := sum_congr rfl fun e _ => by simp [Lt, Even.neg_pow (by decide : Even 4)]
      refine this.le.trans (v.2.trans ?_); linarith
    · have : ∑ e, Lt n (.inr e) 3 s ^ 4 = ∑ e, LA n e s ^ 4 := sum_congr rfl fun e _ => by simp [Lt, Even.neg_pow (by decide : Even 4)]
      refine this.le.trans ?_; linarith
  linarith

/-- The universal constant of the structures. -/
noncomputable def KK : ℝ := 1200000

omit hm in
/-- Dual basis for `N`. -/
theorem dual_basis : ∃ (e : Chord m ⊕ (Chord m ⊕ Tl m) → S0 m) (w : Chord m ⊕ (Chord m ⊕ Tl m) → S0 m → ℝ),
    (∀ x, x = ∑ k, w k x • e k) ∧ (∀ x, ∑ k, w k x ^ 2 = N0 n x) ∧ ∀ c : Chord m ⊕ (Chord m ⊕ Tl m) → ℝ, N0 n (∑ k, c k • e k) = ∑ k, c k ^ 2 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Chord m → ℝ, p = fun k => √(n.μ k) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Chord m → ℝ, q = fun k => √(1 + n.μ k / 4) := ⟨_, rfl⟩
  have p0 : ∀ k, 0 < p k := fun k => by rw [hp]; exact Real.sqrt_pos.2 (n.pos k)
  have q0 : ∀ k, 0 < q k := fun k => by rw [hq]; have := n.pos k; exact Real.sqrt_pos.2 (by positivity)
  have p2 : ∀ k, p k ^ 2 = n.μ k := fun k => by rw [hp]; exact Real.sq_sqrt (n.pos k).le
  have q2 : ∀ k, q k ^ 2 = 1 + n.μ k / 4 := fun k => by rw [hq]; have := n.pos k; exact Real.sq_sqrt (by positivity)
  obtain ⟨e, he⟩ : ∃ e : Chord m ⊕ (Chord m ⊕ Tl m) → S0 m, e = Sum.elim (fun k => Sum.elim (Pi.single k (p k)⁻¹) (Sum.elim (Pi.single k (p k)⁻¹) 0))
      (Sum.elim (fun k => Sum.elim (Pi.single k (-(2 * q k)⁻¹)) (Sum.elim (Pi.single k (2 * q k)⁻¹) 0)) fun t => Sum.elim 0 (Sum.elim 0 (Pi.single t 1))) := ⟨_, rfl⟩
  have comb : ∀ c : Chord m ⊕ (Chord m ⊕ Tl m) → ℝ, ∑ k, c k • e k = Sum.elim (fun k => c (.inl k) * (p k)⁻¹ - c (.inr (.inl k)) * (2 * q k)⁻¹)
      (Sum.elim (fun k => c (.inl k) * (p k)⁻¹ + c (.inr (.inl k)) * (2 * q k)⁻¹) fun t => c (.inr (.inr t))) := fun c => by
    rw [he]
    ext (k | k | t) <;> simp [Fintype.sum_sum_type, Finset.sum_apply, Pi.single_apply, sub_eq_add_neg]
  have Nc : ∀ c : Chord m ⊕ (Chord m ⊕ Tl m) → ℝ, N0 n (∑ k, c k • e k) = ∑ k, c k ^ 2 := fun c => by
    rw [comb]
    unfold N0 Nsq
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, one_mul]
    have : ∀ k, ((c (.inl k) * (p k)⁻¹ + c (.inr (.inl k)) * (2 * q k)⁻¹) - (c (.inl k) * (p k)⁻¹ - c (.inr (.inl k)) * (2 * q k)⁻¹)) ^ 2
        + (n.μ k * (c (.inl k) * (p k)⁻¹ - c (.inr (.inl k)) * (2 * q k)⁻¹) ^ 2 + n.μ k * (c (.inl k) * (p k)⁻¹ + c (.inr (.inl k)) * (2 * q k)⁻¹) ^ 2) / 2
        = c (.inl k) ^ 2 + c (.inr (.inl k)) ^ 2 := fun k => by
      have a := (p0 k).ne'; have b := (q0 k).ne'
      have e : n.μ k = p k ^ 2 := (p2 k).symm
      have f : p k ^ 2 = 4 * (q k ^ 2 - 1) := by rw [p2, q2]; ring
      rw [e]; field_simp
      linear_combination (2 * p k ^ 2 * c (.inr (.inl k)) ^ 2) * f
    have s := sum_congr (rfl : (univ : Finset (Chord m)) = univ) fun k _ => this k
    simp only [sum_add_distrib, ← sum_div] at s
    linarith
  refine ⟨e, fun k x => Sum.elim (fun k => p k * ((x (.inl k) + x (.inr (.inl k))) / 2)) (Sum.elim (fun k => q k * (x (.inr (.inl k)) - x (.inl k))) fun t => x (.inr (.inr t))) k,
    fun x => ?_, fun x => ?_, Nc⟩
  all_goals
    have ex : x = ∑ k, (Sum.elim (fun k => p k * ((x (.inl k) + x (.inr (.inl k))) / 2)) (Sum.elim (fun k => q k * (x (.inr (.inl k)) - x (.inl k))) fun t => x (.inr (.inr t))) k) • e k := by
      rw [comb]
      ext (k | k | t)
      · have a := (p0 k).ne'; have b := (q0 k).ne'
        simp only [Sum.elim_inl, Sum.elim_inr]; field_simp; ring
      · have a := (p0 k).ne'; have b := (q0 k).ne'
        simp only [Sum.elim_inl, Sum.elim_inr]; field_simp; ring
      · rfl
  · exact ex
  · conv_rhs => rw [ex]
    rw [Nc]

omit hm in
theorem dual_le {e : Chord m ⊕ (Chord m ⊕ Tl m) → S0 m} (he : ∀ c : Chord m ⊕ (Chord m ⊕ Tl m) → ℝ, N0 n (∑ k, c k • e k) = ∑ k, c k ^ 2)
    (l : S0 m →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, l x ^ 2 ≤ K * N0 n x) : ∑ k, l (e k) ^ 2 ≤ K := by
  have := h (∑ k, l (e k) • e k)
  rw [he, map_sum] at this
  simp only [map_smul, smul_eq_mul, ← sq] at this
  have q : 0 ≤ ∑ k, l (e k) ^ 2 := by positivity
  by_contra hh
  nlinarith

/-- The cubic structure. -/
noncomputable def QC : Cub n.μ (fun _ : Tl m => (1 : ℝ)) (Wo m × Fin 6) KK m where
  z i := (-ww i.1) • Zt n i.1
  a i := Lt n i.1 (prs i.2).1
  b i := Lt n i.1 (prs i.2).2
  e := (dual_basis n).choose
  w := (dual_basis n).choose_spec.choose
  ex := (dual_basis n).choose_spec.choose_spec.1
  w2 x := by
    rw [(dual_basis n).choose_spec.choose_spec.2.1 x]
    have : 0 ≤ N0 n x := Nsq_nonneg (fun j => (n.pos j).le) (fun _ => zero_le_one) x
    unfold KK; unfold N0 at this; linarith
  z2 x := by
    have : 0 ≤ N0 n x := Nsq_nonneg (fun j => (n.pos j).le) (fun _ => zero_le_one) x
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, LinearMap.smul_apply, smul_eq_mul]
    have h : ∀ w : Wo m, (-ww w * Zt n w x) ^ 2 ≤ ww w * Zt n w x ^ 2 := fun w => by
      have : 0 ≤ ww w ∧ ww w ≤ 1 := by rcases w with w | w <;> norm_num [ww]
      nlinarith [mul_nonneg (mul_nonneg this.1 (sub_nonneg.2 this.2)) (sq_nonneg (Zt n w x))]
    have := sum_le_sum fun w (_ : w ∈ univ) => h w
    rw [Zt_sum] at this
    rw [← smul_sum, nsmul_eq_mul]; unfold KK; push_cast; unfold N0 at *; linarith
  a2 i x := (Lt_sq n hm i.1 _ x).trans (by
    have : 0 ≤ N0 n x := Nsq_nonneg (fun j => (n.pos j).le) (fun _ => zero_le_one) x
    unfold KK; unfold N0 at *; linarith)
  b2 i x := (Lt_sq n hm i.1 _ x).trans (by
    have : 0 ≤ N0 n x := Nsq_nonneg (fun j => (n.pos j).le) (fun _ => zero_le_one) x
    unfold KK; unfold N0 at *; linarith)
  a4 x := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine (sum_le_sum fun p _ => Lt_four n hm (prs p).1 x).trans ?_
    have : 0 ≤ (m : ℝ) * N0 n x ^ 2 := by positivity
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold KK; push_cast; unfold N0 at *; linarith
  b4 x := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine (sum_le_sum fun p _ => Lt_four n hm (prs p).2 x).trans ?_
    have : 0 ≤ (m : ℝ) * N0 n x ^ 2 := by positivity
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold KK; push_cast; unfold N0 at *; linarith
  ae i := (dual_le n (dual_basis n).choose_spec.choose_spec.2.2 _ (by norm_num) (Lt_sq n hm i.1 _)).trans (by unfold KK; norm_num)
  be i := (dual_le n (dual_basis n).choose_spec.choose_spec.2.2 _ (by norm_num) (Lt_sq n hm i.1 _)).trans (by unfold KK; norm_num)

omit hm in
theorem sum_site (F : Edge m ⊕ (Edge m ⊕ Vx m) → ℝ) : ∑ i, F i = ∑ e, F (.inl e) + (∑ e, F (.inr (.inl e)) + ∑ v, F (.inr (.inr v))) := by
  rw [Fintype.sum_sum_type (α₁ := Edge m), Fintype.sum_sum_type (α₁ := Edge m)]

/-- The structure of the remainder. -/
noncomputable def QR : Qua n.μ (fun _ : Tl m => (1 : ℝ)) (Edge m ⊕ (Edge m ⊕ Vx m)) KK m where
  f := Sum.elim (LA n) (Sum.elim (LB n) (LT n))
  f2 i x := by
    have : 0 ≤ N0 n x := Nsq_nonneg (fun j => (n.pos j).le) (fun _ => zero_le_one) x
    obtain ⟨a, b, t, -⟩ := site_bds n hm x
    have h : 486 * N0 n x ≤ KK * N0 n x := by unfold KK; linarith
    rcases i with i | i | i
    · exact (a i).trans h
    · exact (b i).trans h
    · exact (t i).trans h
  fs x := by
    obtain ⟨-, -, -, a, b, t, -⟩ := site_bds n hm x
    have : 0 ≤ N0 n x := Nsq_nonneg (fun j => (n.pos j).le) (fun _ => zero_le_one) x
    have : 0 ≤ (m : ℝ) ^ 2 * N0 n x := by positivity
    rw [sum_site]; simp only [Sum.elim_inl, Sum.elim_inr]
    unfold KK; unfold N0 at *; linarith
  f4 x := by
    obtain ⟨-, -, -, -, -, -, a, b, t⟩ := site_bds n hm x
    have : 0 ≤ (m : ℝ) * N0 n x ^ 2 := by positivity
    rw [sum_site]; simp only [Sum.elim_inl, Sum.elim_inr]
    unfold KK; unfold N0 at *; linarith

omit n in
theorem cards : (Fintype.card (Wo m × Fin 6) : ℝ) ≤ KK * m ^ 3 ∧ (Fintype.card (Edge m ⊕ (Edge m ⊕ Vx m)) : ℝ) ≤ KK * m ^ 3 ∧
    (Fintype.card ((Chord m × Fin 3) ⊕ ((Chord m × Fin 3) ⊕ (Tl m × Fin 3))) : ℝ) ≤ KK * m ^ 3 ∧ (Fintype.card (Edge m) : ℝ) ≤ 12 * m ^ 3 := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have a1 : (m : ℝ) * ((m + 1) * (m + 1)) ≤ 4 * m ^ 3 := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ m) (mul_nonneg (sub_nonneg.2 m1) (by positivity : (0 : ℝ) ≤ 3 * m + 1))]
  have a2 : (m : ℝ) * (m * (m + 1)) ≤ 2 * m ^ 3 := by nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.2 m1)]
  have a3 : ((m : ℝ) + 1) * ((m + 1) * (m + 1)) ≤ 8 * m ^ 3 := by
    have : ((m : ℝ) + 1) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    nlinarith
  have E : (Fintype.card (Edge m) : ℝ) ≤ 12 * m ^ 3 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have F : (Fintype.card (Face m) : ℝ) ≤ 6 * m ^ 3 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have V : (Fintype.card (Vx m) : ℝ) ≤ 8 * m ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; exact a3
  have C : (Fintype.card (Chord m) : ℝ) + Fintype.card (Tl m) = Fintype.card (Edge m) := by
    rw [← card_CT, Fintype.card_sum]; push_cast; rfl
  have T0 : (0 : ℝ) ≤ Fintype.card (Tl m) := Nat.cast_nonneg _
  have C0 : (0 : ℝ) ≤ Fintype.card (Chord m) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, E⟩
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    unfold KK; push_cast at *; nlinarith
  · have : Fintype.card (Edge m ⊕ (Edge m ⊕ Vx m)) = Fintype.card (Edge m) + (Fintype.card (Edge m) + Fintype.card (Vx m)) := by
      rw [Fintype.card_sum (α := Edge m), Fintype.card_sum (α := Edge m)]
    rw [this]; unfold KK; push_cast at *; linarith
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    unfold KK; push_cast at *; nlinarith

end P4
