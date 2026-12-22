import P4Uniform.Cube
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The uniform comparison on the cutoff set, for the actual cube

`cube_comparison` is the passage from the Taylor expansion to the relative operator error, with
constants independent of the side `m` and of the coupling `β`. `opN_Gm_lt_top` records that the
reference norm is finite, so that the bound has content.
-/

open MeasureTheory ENNReal Finset

namespace P4

variable {m : ℕ}

section signed

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {μ : Measure X} {ν : Measure T}

/-- Bound for a signed joint kernel `h`, tested on arbitrary real functions, by `opN |h|`. -/
theorem abs_integral_le_opN {h : X × X × T → ℝ} {f φ : X → ℝ}
    (hf : Test μ (fun x => ENNReal.ofReal |f x|))
    (hφ : Test μ (fun x => ENNReal.ofReal |φ x|)) :
    ‖∫ p, f p.1 * h p * φ p.2.1 ∂(μ.prod (μ.prod ν))‖ₑ
      ≤ opN μ ν (fun p => ENNReal.ofReal |h p|) := by
  refine le_trans ?_ (form_le_opN _ hf hφ)
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  unfold form
  congr 1; ext p
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]

end signed

/-- The cutoff set: `‖F z‖, ‖F z'‖ ≤ K √V` and `‖ξ‖ ≤ H √V`, with `V = (m+1)³`. -/
def Dcut (m : ℕ) (K H : ℝ) : Set (Om m) :=
  {p | nF1 p ≤ K ^ 2 * (m + 1) ^ 3 ∧ nF2 p ≤ K ^ 2 * (m + 1) ^ 3 ∧ nxi p ≤ H ^ 2 * (m + 1) ^ 3}

/-! ### Pointwise size of `P` and `U` on the cutoff set -/

theorem sum_trip_le {α : Type*} [Fintype α] (X A D : α → Fin 3 → ℝ) {a b M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hX : ∑ q : α × Fin 3, X q.1 q.2 ^ 2 ≤ a ^ 2) (hA : ∑ q : α × Fin 3, A q.1 q.2 ^ 2 ≤ b ^ 2)
    (hD : ∀ w c, |D w c| ≤ M) : |∑ w, trip (X w) (A w) (D w)| ≤ 3 * M * a * b := by
  have h1 : ∀ w, |trip (X w) (A w) (D w)| ≤ M * ((∑ i, |X w i|) * ∑ i, |A w i|) := by
    intro w
    refine (abs_trip_le6 (X w) (A w) (D w)).trans ?_
    have hD' := hD w
    simp only [Fin.sum_univ_three]
    have hx : ∀ i, 0 ≤ |X w i| := fun i => abs_nonneg _
    have hy : ∀ i, 0 ≤ |A w i| := fun i => abs_nonneg _
    have t : ∀ i j k, |X w i| * |A w j| * |D w k| ≤ |X w i| * |A w j| * M := fun i j k =>
      mul_le_mul_of_nonneg_left (hD' k) (mul_nonneg (hx i) (hy j))
    have t0 : ∀ i j, 0 ≤ |X w i| * |A w j| * M := fun i j =>
      mul_nonneg (mul_nonneg (hx i) (hy j)) hM
    linarith [t 0 1 2, t 0 2 1, t 1 2 0, t 1 0 2, t 2 0 1, t 2 1 0, t0 0 0, t0 1 1, t0 2 2]
  have three : ∀ (Y : α → Fin 3 → ℝ) (r : ℝ), 0 ≤ r → ∑ q : α × Fin 3, Y q.1 q.2 ^ 2 ≤ r ^ 2 →
      √(∑ w, (∑ i, |Y w i|) ^ 2) ≤ √3 * r := by
    intro Y r hr h
    rw [← Real.sqrt_sq hr, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    calc ∑ w, (∑ i, |Y w i|) ^ 2 ≤ ∑ w, 3 * ∑ i, Y w i ^ 2 := by
          refine sum_le_sum fun w _ => ?_
          simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 3)))
            (f := fun i => |Y w i|)
      _ = 3 * ∑ q : α × Fin 3, Y q.1 q.2 ^ 2 := by rw [← mul_sum, Fintype.sum_prod_type]
      _ ≤ 3 * r ^ 2 := by gcongr
  calc |∑ w, trip (X w) (A w) (D w)| ≤ ∑ w, |trip (X w) (A w) (D w)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ w, M * ((∑ i, |X w i|) * ∑ i, |A w i|) := sum_le_sum fun w _ => h1 w
    _ = M * ∑ w, (∑ i, |X w i|) * ∑ i, |A w i| := by rw [mul_sum]
    _ ≤ M * (√(∑ w, (∑ i, |X w i|) ^ 2) * √(∑ w, (∑ i, |A w i|) ^ 2)) := by
        gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ M * ((√3 * a) * (√3 * b)) := by gcongr; exacts [three X a ha hX, three A b hb hA]
    _ = _ := by
        have : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
        calc _ = M * (√3 * √3) * a * b := by ring
          _ = _ := by rw [this]; ring

theorem sum_inj_le {α β : Type*} [Fintype α] [Fintype β] {φ : α → β} (h : Function.Injective φ)
    {G : β → ℝ} (hG : ∀ b, 0 ≤ G b) : ∑ a, G (φ a) ≤ ∑ b, G b := by
  have := sum_map (univ : Finset α) ⟨φ, h⟩ G
  simp only [Function.Embedding.coeFn_mk] at this
  rw [← this]
  exact sum_le_univ_sum_of_nonneg hG

/-- Every edge occurs at most three times as the `i`-th side of a square. -/
theorem sum_fedge_le (i : Fin 4) {G : Edge m → ℝ} (hG : ∀ e, 0 ≤ G e) :
    ∑ f, G (fedge f i) ≤ 3 * ∑ e, G e := by
  have k1 : Function.Injective fun p : Fin m × Fin m × Fin (m + 1) => fedge (Sum.inl p) i := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    fin_cases i <;> simpa [fedge] using h
  have k2 : Function.Injective fun p : Fin m × Fin (m + 1) × Fin m =>
      fedge (Sum.inr (Sum.inl p)) i := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    fin_cases i <;> simpa [fedge] using h
  have k3 : Function.Injective fun p : Fin (m + 1) × Fin m × Fin m =>
      fedge (Sum.inr (Sum.inr p)) i := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    fin_cases i <;> simpa [fedge] using h
  rw [sum_face]
  linarith [sum_inj_le k1 hG, sum_inj_le k2 hG, sum_inj_le k3 hG]

theorem six_pairs {S : Fin 4 → Fin 4 → ℝ} {u : ℝ} (h : ∀ i j, |S i j| ≤ u) :
    |∑ i, ∑ j, if i < j then S i j else 0| ≤ 6 * u := by
  have t' := fun i j => abs_le.1 (h i j)
  rw [abs_le]
  simp [Fin.sum_univ_four]
  constructor <;> linarith [(t' 0 1).1, (t' 0 2).1, (t' 0 3).1, (t' 1 2).1, (t' 1 3).1,
    (t' 2 3).1, (t' 0 1).2, (t' 0 2).2, (t' 0 3).2, (t' 1 2).2, (t' 1 3).2, (t' 2 3).2]

/-- Temporal words: the pair `(t_u, t_v)` is reduced to pairs containing a chord variable. -/
theorem XY_edge (e : Edge m) (p : Om m) :
    XY (fun i c => word (Sum.inl e) i c p) =
      -trip (fun c => xi e c p) (fun c => z2 e c p) (fun c => tt (src e) c p)
      + trip (fun c => xi e c p) (fun c => z1 e c p) (fun c => tt (src e) c p)
      - 2 * trip (fun c => xi e c p) (fun c => z1 e c p) (fun c => tt (tgt e) c p)
      - trip (fun c => xi e c p) (fun c => z2 e c p) (fun c => z1 e c p) := by
  unfold XY
  simp only [word_sum_edge]
  simp [Fin.sum_univ_four, word, trip, xi_eq]
  ring

/-- Bound for `P` on the cutoff set, `|P| ≤ C m^{13/2}`, written with `m = y⁸`. -/
theorem PP_sup (hm : 1 ≤ m) {B y : ℝ} (hB : 1 ≤ B) (hy : 0 < y) (hym : y ^ 8 = m) {p : Om m}
    (h1 : nF1 p ≤ 8 * B ^ 2 * m ^ 3) (h2 : nF2 p ≤ 8 * B ^ 2 * m ^ 3)
    (h3 : nxi p ≤ 8 * B ^ 2 * m ^ 3) : |PP p| ≤ 8316 * B ^ 3 * y ^ 52 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB0 : 0 < B := by linarith
  set M := 6 * B * y ^ 16 with hM
  set a := 3 * B * y ^ 12 with ha
  set b := 14 * B * y ^ 24 with hb
  have hM0 : 0 ≤ M := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hNa : 8 * B ^ 2 * (m : ℝ) ^ 3 ≤ a ^ 2 := by
    rw [ha, ← hym]
    have : 0 ≤ B ^ 2 * y ^ 24 := by positivity
    calc _ = 8 * (B ^ 2 * y ^ 24) := by ring
      _ ≤ 9 * (B ^ 2 * y ^ 24) := by linarith
      _ = _ := by ring
  have big : ∀ x : ℝ, x ^ 2 ≤ 4 * m * (8 * B ^ 2 * m ^ 3) → |x| ≤ M := by
    intro x hx
    apply abs_le_of_sq_le_sq _ hM0
    refine hx.trans ?_
    rw [hM, ← hym]
    have : 0 ≤ B ^ 2 * y ^ 32 := by positivity
    calc _ = 32 * (B ^ 2 * y ^ 32) := by ring
      _ ≤ 36 * (B ^ 2 * y ^ 32) := by linarith
      _ = _ := by ring
  have m1 : ∀ e c, |z1 e c p| ≤ M := fun e c => big _ ((z1_max e c p).trans (by gcongr))
  have m2 : ∀ e c, |z2 e c p| ≤ M := fun e c => big _ ((z2_max e c p).trans (by gcongr))
  have m3 : ∀ v c, |tt v c p| ≤ M := fun v c => big _ ((tt_max v c p).trans (by
    have := nxi_nonneg p
    calc 3 * (m : ℝ) * nxi p ≤ 4 * m * nxi p := by gcongr; norm_num
      _ ≤ _ := by gcongr))
  have hbb : 3 * (8 * (m : ℝ) ^ 3 * (8 * B ^ 2 * m ^ 3)) ≤ b ^ 2 := by
    rw [hb, ← hym]
    have : 0 ≤ B ^ 2 * y ^ 48 := by positivity
    calc _ = 192 * (B ^ 2 * y ^ 48) := by ring
      _ ≤ 196 * (B ^ 2 * y ^ 48) := by linarith
      _ = _ := by ring
  have hpos : 0 ≤ 8 * (m : ℝ) ^ 3 * (8 * B ^ 2 * m ^ 3) := by positivity
  have l1' : ∑ q : Edge m × Fin 3, z1 q.1 q.2 p ^ 2 ≤ 8 * (m : ℝ) ^ 3 * (8 * B ^ 2 * m ^ 3) :=
    (z1_l2 hm p).trans (by gcongr)
  have l2' : ∑ q : Edge m × Fin 3, z2 q.1 q.2 p ^ 2 ≤ 8 * (m : ℝ) ^ 3 * (8 * B ^ 2 * m ^ 3) :=
    (z2_l2 hm p).trans (by gcongr)
  have l1 : ∑ q : Edge m × Fin 3, z1 q.1 q.2 p ^ 2 ≤ b ^ 2 := by linarith
  have l2 : ∑ q : Edge m × Fin 3, z2 q.1 q.2 p ^ 2 ≤ b ^ 2 := by linarith
  have lx : ∑ q : Edge m × Fin 3, xi q.1 q.2 p ^ 2 ≤ a ^ 2 := h3.trans hNa
  set u := 3 * M * a * b with hu
  -- temporal words
  have T : |∑ e : Edge m, XY fun i c => word (Sum.inl e) i c p| ≤ 5 * u := by
    have t1 := sum_trip_le (fun e c => xi e c p) (fun e c => z2 e c p) (fun e c => tt (src e) c p)
      ha0 hb0 hM0 lx l2 (fun e c => m3 _ c)
    have t2 := sum_trip_le (fun e c => xi e c p) (fun e c => z1 e c p) (fun e c => tt (src e) c p)
      ha0 hb0 hM0 lx l1 (fun e c => m3 _ c)
    have t3 := sum_trip_le (fun e c => xi e c p) (fun e c => z1 e c p) (fun e c => tt (tgt e) c p)
      ha0 hb0 hM0 lx l1 (fun e c => m3 _ c)
    have t4 := sum_trip_le (fun e c => xi e c p) (fun e c => z2 e c p) (fun e c => z1 e c p)
      ha0 hb0 hM0 lx l2 (fun e c => m1 _ c)
    simp only [XY_edge, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum]
    rw [abs_le] at t1 t2 t3 t4 ⊢
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
  -- spatial words
  have Fc : ∀ (z : Edge m → Fin 3 → ℝ), (∀ e c, |z e c| ≤ M) →
      (∑ q : Edge m × Fin 3, z q.1 q.2 ^ 2 ≤ 8 * (m : ℝ) ^ 3 * (8 * B ^ 2 * m ^ 3)) →
      (∑ q : Face m × Fin 3, (∑ k, sgn k * z (fedge q.1 k) q.2) ^ 2 ≤ a ^ 2) →
      |∑ f : Face m, XY fun i c => sgn i * z (fedge f i) c| ≤ 6 * u := by
    intro z hz hz2 hX
    have hs : ∀ i, |sgn i| = 1 := by intro i; fin_cases i <;> simp [sgn]
    have hs2 : ∀ i, sgn i ^ 2 = 1 := by intro i; fin_cases i <;> simp [sgn]
    have side : ∀ i, ∑ q : Face m × Fin 3, (sgn i * z (fedge q.1 i) q.2) ^ 2 ≤ b ^ 2 := by
      intro i
      simp only [mul_pow, hs2, one_mul]
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hz2 (by norm_num : (0 : ℝ) ≤ 3)).trans hbb)
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, mul_sum]
      exact sum_le_sum fun c _ => sum_fedge_le i (G := fun e => z e c ^ 2) fun _ => sq_nonneg _
    have t : ∀ i j, |∑ f : Face m, trip (fun c => ∑ k, sgn k * z (fedge f k) c)
        (fun c => sgn i * z (fedge f i) c) (fun c => sgn j * z (fedge f j) c)| ≤ u := fun i j =>
      sum_trip_le (fun f c => ∑ k, sgn k * z (fedge f k) c) (fun f c => sgn i * z (fedge f i) c)
        (fun f c => sgn j * z (fedge f j) c) ha0 hb0 hM0 hX (side i)
        (fun f c => by rw [abs_mul, hs, one_mul]; exact hz _ _)
    have e : ∑ f : Face m, XY (fun i c => sgn i * z (fedge f i) c)
        = ∑ i, ∑ j, if i < j then ∑ f : Face m, trip (fun c => ∑ k, sgn k * z (fedge f k) c)
          (fun c => sgn i * z (fedge f i) c) (fun c => sgn j * z (fedge f j) c) else 0 := by
      unfold XY
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [e]
    exact six_pairs t
  have S1 := Fc (fun e c => z1 e c p) m1 l1' (by
    refine le_trans (le_of_eq ?_) (h1.trans hNa)
    simp [nF1, F1, LinearMap.sum_apply])
  have S2 := Fc (fun e c => z2 e c p) m2 l2' (by
    refine le_trans (le_of_eq ?_) (h2.trans hNa)
    simp [nF2, F2, LinearMap.sum_apply])
  have hfin : 11 * u = 8316 * B ^ 3 * y ^ 52 := by rw [hu, hM, ha, hb]; ring
  rw [← hfin]
  unfold PP
  simp only [word, LinearMap.smul_apply, smul_eq_mul] at T ⊢
  rw [abs_le] at T S1 S2 ⊢
  constructor <;> linarith [T.1, T.2, S1.1, S1.2, S2.1, S2.2]

theorem UU_nonneg (p : Om m) : 0 ≤ UU p := by
  unfold UU
  have : 0 ≤ ∑ i : JJ m, quart i p ^ 4 := sum_nonneg fun i _ => by positivity
  positivity

/-- Bound for `U` on the cutoff set, `U ≤ C m^{11}`. -/
theorem UU_sup (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) {p : Om m}
    (h1 : nF1 p ≤ 8 * B ^ 2 * m ^ 3) (h2 : nF2 p ≤ 8 * B ^ 2 * m ^ 3)
    (h3 : nxi p ≤ 8 * B ^ 2 * m ^ 3) : UU p ≤ 10 ^ 6 * B ^ 4 * m ^ 11 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : ∀ i : JJ m, quart i p ^ 4 ≤ 9216 * B ^ 4 * m ^ 8 := by
    intro i
    have h : quart i p ^ 2 ≤ 96 * B ^ 2 * m ^ 4 := (quart_max i p).trans (by
      calc 4 * (m : ℝ) * (nF1 p + nF2 p + nxi p)
          ≤ 4 * m * (8 * B ^ 2 * m ^ 3 + 8 * B ^ 2 * m ^ 3 + 8 * B ^ 2 * m ^ 3) := by gcongr
        _ = _ := by ring)
    calc quart i p ^ 4 = (quart i p ^ 2) ^ 2 := by ring
      _ ≤ (96 * B ^ 2 * m ^ 4) ^ 2 := by gcongr
      _ = _ := by ring
  have hs : ∑ i : JJ m, quart i p ^ 4 ≤ Fintype.card (JJ m) * (9216 * B ^ 4 * m ^ 8) := by
    refine (sum_le_sum fun i _ => hq i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hc := card_JJ hm
  have hV : ((m : ℝ) + 1) ^ 3 ≤ 8 * (B ^ 4 * m ^ 11) := by
    have h4 : 1 ≤ B ^ 4 := one_le_pow₀ hB
    have h5 : (m : ℝ) ^ 3 ≤ m ^ 11 := pow_le_pow_right₀ hm' (by norm_num)
    calc ((m : ℝ) + 1) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := by gcongr; linarith
      _ = 8 * (1 * (m : ℝ) ^ 3) := by ring
      _ ≤ _ := by gcongr
  have : 0 ≤ B ^ 4 * (m : ℝ) ^ 11 := by positivity
  unfold UU
  calc _ ≤ 8 * (B ^ 4 * (m : ℝ) ^ 11) + 96 * m ^ 3 * (9216 * B ^ 4 * m ^ 8) :=
        add_le_add hV (hs.trans (by gcongr))
    _ = 884744 * (B ^ 4 * (m : ℝ) ^ 11) := by ring
    _ ≤ 10 ^ 6 * (B ^ 4 * (m : ℝ) ^ 11) := by linarith
    _ = _ := by ring

/-! ### The main statement -/

/-- **Uniform relative comparison on the cutoff set, for the open cube of side `m`.**

For all cutoffs `K, H` and every constant `C₁` in the remainder bound there are `C` and `m₀`,
independent of `m`, `β` and `R`, such that for `m ≥ m₀` and `β ≥ m¹⁰` the part on the cutoff set of
the joint kernel `G (e^{P/√β + R} - 1)` has operator norm at most
`(C m⁴/√β + C exp(-m^{7/4} log m / 8)) ‖G‖`. -/
theorem cube_comparison {K H C₁ : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hC₁ : 0 ≤ C₁) :
    ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
      ∀ R : Om m → ℝ, (∀ p ∈ Dcut m K H, |R p| ≤ C₁ / β * UU p) →
      opN (volume : Measure (XX m)) (volume : Measure (TT m))
        (fun p => (Dcut m K H).indicator
          (fun p => ENNReal.ofReal |Real.exp (PP p / √β + R p) - 1|) p * Gm m p)
        ≤ ENNReal.ofReal (C * m ^ 4 / √β
            + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)))
          * opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 + K + H + C₁ := ⟨_, rfl⟩
  have hB : 1 ≤ B := by linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 10368 * B := ⟨_, rfl⟩
  have hA : 10368 ≤ A := by linarith
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 4 * A ^ 6 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hQ : 1 ≤ Q := by have : 1 ≤ A ^ 6 := one_le_pow₀ hA1; linarith
  have hQ0 : 0 < Q := by linarith
  refine ⟨14000 * Q ^ 8, (120000 * Q ^ 8) ^ 4, by positivity, ?_⟩
  intro m hm0 β hβ R hR
  have hQ8 : 1 ≤ Q ^ 8 := one_le_pow₀ hQ
  have hm1 : (1 : ℝ) ≤ m := le_trans (one_le_pow₀ (by linarith)) hm0
  have hm : 1 ≤ m := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < m := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (m : ℝ) ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ Real.rpow_pos_of_pos hmpos _
  have hy8 : y ^ 8 = m := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]; norm_num
  have hy2 : 120000 * Q ^ 8 ≤ y ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [← pow_mul]; norm_num; rw [hy8]; exact hm0
  have hy14 : y ^ 14 * Real.log y = 1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m := by
    have h1 : y ^ 14 = (m : ℝ) ^ (7 / 4 : ℝ) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]; norm_num
    rw [h1, hy, Real.log_rpow hmpos]; ring
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (√β)⁻¹ := ⟨_, rfl⟩
  have hsβ : 0 < √β := Real.sqrt_pos.2 hβ0
  have hg0 : 0 < g := hg ▸ inv_pos.2 hsβ
  have hg2 : g ^ 2 = 1 / β := by rw [hg, inv_pow, Real.sq_sqrt hβ0.le, one_div]
  have hgm : g * (y ^ 8) ^ 5 ≤ 1 := by
    rw [hy8, hg, inv_mul_le_iff₀ hsβ, mul_one]
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]; exact hβ
  have cut : ∀ p ∈ Dcut m K H, nF1 p ≤ 8 * B ^ 2 * m ^ 3 ∧ nF2 p ≤ 8 * B ^ 2 * m ^ 3
      ∧ nxi p ≤ 8 * B ^ 2 * m ^ 3 := by
    intro p hp
    have hV : ((m : ℝ) + 1) ^ 3 ≤ 8 * m ^ 3 := by
      calc ((m : ℝ) + 1) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    have k : ∀ L : ℝ, 0 ≤ L → L ≤ B → L ^ 2 * ((m : ℝ) + 1) ^ 3 ≤ 8 * B ^ 2 * m ^ 3 := by
      intro L h0 h1
      calc _ ≤ B ^ 2 * (8 * (m : ℝ) ^ 3) := by gcongr
        _ = _ := by ring
    exact ⟨hp.1.trans (k K hK (by linarith)), hp.2.1.trans (k K hK (by linarith)),
      hp.2.2.trans (k H hH (by linarith))⟩
  have hBA : B ≤ A := by linarith
  have hB0 : 0 < B := by linarith
  have main := comparison (μ := (volume : Measure (XX m))) (ν := (volume : Measure (TT m)))
    (C := Q) (y := y) (g := g) hQ hy0 hy2 hg0 hgm (G := Gm m) measurable_Gm
    (P := PP) (U := fun p => A * UU p) (R := R) (D := Dcut m K H)
    (fun p => mul_nonneg hA0.le (UU_nonneg p))
    (fun j l => by rw [hy8, hQdef]; exact cube_mixed hm hA j l)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := cut p hp
      refine (PP_sup hm hB hy0 hy8 h1 h2 h3).trans ?_
      gcongr
      rw [hQdef]
      calc 8316 * B ^ 3 ≤ A * A ^ 3 := by gcongr; linarith
        _ = 1 * A ^ 4 := by ring
        _ ≤ 4 * A ^ 6 := by gcongr <;> norm_num [hA1])
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := cut p hp
      rw [hy8]
      calc A * UU p ≤ A * (10 ^ 6 * B ^ 4 * m ^ 11) := by gcongr; exact UU_sup hm hB h1 h2 h3
        _ = (A * 10 ^ 6 * B ^ 4) * m ^ 11 := by ring
        _ ≤ Q * m ^ 11 := by
          gcongr
          rw [hQdef]
          have e : A ^ 6 = 10368 ^ 5 * (A * B ^ 5) := by rw [hAdef]; ring
          have : B ^ 4 ≤ B ^ 5 := pow_le_pow_right₀ hB (by norm_num)
          rw [e]
          have h5 : 0 ≤ A * B ^ 5 := by positivity
          calc A * 10 ^ 6 * B ^ 4 = 10 ^ 6 * (A * B ^ 4) := by ring
            _ ≤ 10 ^ 6 * (A * B ^ 5) := by gcongr
            _ ≤ _ := by linarith)
    (fun p hp => by
      refine (hR p hp).trans ?_
      have := UU_nonneg p
      rw [hg2]
      calc C₁ / β * UU p = 1 / β * (C₁ * UU p) := by ring
        _ ≤ 1 / β * (A * UU p) := by gcongr; linarith)
  have e1 : ∀ p : Om m, g * PP p = PP p / √β := fun p => by rw [hg]; field_simp
  simp only [e1] at main
  refine main.trans ?_
  rw [hy8, hy14]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  refine add_le_add (le_of_eq ?_) ?_
  · rw [hg]; field_simp
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : Q ^ 2 ≤ Q ^ 8 := pow_le_pow_right₀ hQ (by norm_num)
    have : 0 ≤ Q ^ 8 := by positivity
    linarith

/-! ### The reference norm is finite -/

theorem lintegral_gauss_lt_top {κ : Type*} [Fintype κ] {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : κ → ℝ, ENNReal.ofReal (Real.exp (-b * ∑ i, x i ^ 2)) < ∞ := by
  have h : Integrable (fun x : κ → ℝ => ∏ i, Real.exp (-b * x i ^ 2)) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hb
  have e : (fun x : κ → ℝ => Real.exp (-b * ∑ i, x i ^ 2))
      = fun x => ∏ i, Real.exp (-b * x i ^ 2) := by
    ext x; rw [mul_sum, Real.exp_sum]
  rw [← e] at h
  exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)).1 h.2

theorem mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · exact (by rw [sq b]; gcongr : a * b ≤ b ^ 2).trans le_add_self
  · exact (by rw [sq a]; gcongr : a * b ≤ a ^ 2).trans le_self_add

theorem opN_Gm_lt_top (hm : 1 ≤ m) :
    opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) < ∞ := by
  classical
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set n : ℝ := ((Fintype.card ({v : Vx m // v ≠ 0} × Fin 3) : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set L : ℝ := 32 * m ^ 3 + n * (3 * m) with hL
  have hL0 : 0 < L := by positivity
  -- the form controls every coordinate
  have hform : ∀ p : Om m, (∑ i, p.1 i ^ 2) + (∑ i, p.2.1 i ^ 2) + (∑ i, p.2.2 i ^ 2)
      ≤ L * qf (SS m) p := by
    intro p
    have a1 := nF1_nonneg p
    have a2 := nF2_nonneg p
    have a3 := nxi_nonneg p
    have inj : Function.Injective
        fun q : {e : Edge m // ¬ IsTree e} × Fin 3 => ((q.1 : Edge m), q.2) := by
      rintro ⟨a, c⟩ ⟨a', c'⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    have b1 : ∑ i, p.1 i ^ 2 ≤ 8 * m ^ 3 * nF1 p := by
      refine le_trans (le_of_eq ?_) ((sum_inj_le inj
        (G := fun a : Edge m × Fin 3 => z1 a.1 a.2 p ^ 2) fun _ => sq_nonneg _).trans (z1_l2 hm p))
      exact sum_congr rfl fun i _ => by rw [z1_chord]
    have b2 : ∑ i, p.2.1 i ^ 2 ≤ 8 * m ^ 3 * nF2 p := by
      refine le_trans (le_of_eq ?_) ((sum_inj_le inj
        (G := fun a : Edge m × Fin 3 => z2 a.1 a.2 p ^ 2) fun _ => sq_nonneg _).trans (z2_l2 hm p))
      exact sum_congr rfl fun i _ => by rw [z2_chord]
    have b3 : ∑ i, p.2.2 i ^ 2 ≤ n * (3 * m * nxi p) := by
      refine (sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i : {v : Vx m // v ≠ 0} × Fin 3,
        3 * m * nxi p).trans (le_of_eq ?_)
      · have := tt_max i.1.1 i.2 p
        rwa [tt_nonroot] at this
      · rw [sum_const, card_univ, nsmul_eq_mul]
    rw [qf_SS, hL]
    have c1 : 0 ≤ (m : ℝ) ^ 3 * nF1 p := by positivity
    have c2 : 0 ≤ (m : ℝ) ^ 3 * nF2 p := by positivity
    have c3 : 0 ≤ (m : ℝ) ^ 3 * nxi p := by positivity
    have c4 : 0 ≤ n * (3 * m) * nF1 p := by positivity
    have c5 : 0 ≤ n * (3 * m) * nF2 p := by positivity
    nlinarith
  set b : ℝ := (2 * L)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  set c : ℝ := (2 * Real.pi) ^ (-(3 * (Fintype.card (Edge m) : ℝ) / 2)) with hc
  have hc0 : 0 ≤ c := by positivity
  let G1 : XX m → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-b * ∑ i, x i ^ 2))
  let G2 : TT m → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-b * ∑ i, x i ^ 2))
  have hG1 : Measurable G1 := by fun_prop
  have hG2 : Measurable G2 := by fun_prop
  have hdom : ∀ p, Gm m p ≤ ENNReal.ofReal c * (G1 p.1 * (G1 p.2.1 * G2 p.2.2)) := by
    intro p
    simp only [G1, G2, Gm, gker]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hc0]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h := mul_le_mul_of_nonneg_left (hform p) hb0.le
    have e : b * (L * qf (SS m) p) = qf (SS m) p / 2 := by rw [hb]; field_simp
    rw [e] at h
    linarith
  have hsq : ∫⁻ x, G1 x ^ 2 < ∞ := by
    have e : ∀ x, G1 x ^ 2 = ENNReal.ofReal (Real.exp (-(2 * b) * ∑ i, x i ^ 2)) := by
      intro x
      simp only [G1]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    simp only [e]
    exact lintegral_gauss_lt_top (by positivity)
  have hG2i : ∫⁻ x, G2 x < ∞ := lintegral_gauss_lt_top hb0
  set I := 1 + ∫⁻ x, G1 x ^ 2 with hI
  have hItop : I < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hsq⟩
  have test : ∀ f, Test (volume : Measure (XX m)) f → ∫⁻ x, f x * G1 x ≤ I := by
    intro f hf
    calc ∫⁻ x, f x * G1 x ≤ ∫⁻ x, (f x ^ 2 + G1 x ^ 2) :=
          lintegral_mono fun x => mul_le_sq_add_sq _ _
      _ = (∫⁻ x, f x ^ 2) + ∫⁻ x, G1 x ^ 2 := lintegral_add_left (hf.1.pow_const 2) _
      _ ≤ I := by rw [hI]; gcongr; exact hf.2
  refine lt_of_le_of_lt (opN_le (b := ENNReal.ofReal c * (I * (I * ∫⁻ x, G2 x))) ?_)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hItop
      (ENNReal.mul_lt_top hItop hG2i)))
  intro f φ hf hφ
  have hf1 := hf.1
  have hφ1 := hφ.1
  calc form volume volume (Gm m) f φ
      ≤ ∫⁻ p : Om m, ENNReal.ofReal c * ((f p.1 * G1 p.1) * ((φ p.2.1 * G1 p.2.1) * G2 p.2.2)) := by
        refine lintegral_mono fun p => ?_
        calc f p.1 * Gm m p * φ p.2.1
            ≤ f p.1 * (ENNReal.ofReal c * (G1 p.1 * (G1 p.2.1 * G2 p.2.2))) * φ p.2.1 := by
              gcongr; exact hdom p
          _ = _ := by ring
    _ = ENNReal.ofReal c * ((∫⁻ x, f x * G1 x) * ((∫⁻ x, φ x * G1 x) * ∫⁻ x, G2 x)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
        rw [lintegral_prod_mul (f := fun x => f x * G1 x)
          (g := fun q : XX m × TT m => (φ q.1 * G1 q.1) * G2 q.2) (by fun_prop) (by fun_prop)]
        congr 1
        exact lintegral_prod_mul (f := fun x => φ x * G1 x) (g := G2) (by fun_prop) (by fun_prop)
    _ ≤ _ := by gcongr; exacts [test f hf, test φ hφ]

end P4
