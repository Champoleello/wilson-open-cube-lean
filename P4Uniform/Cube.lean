import P4Uniform.Mixed
import P4Uniform.Strips
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The concrete Gaussian kernel, the cubic polynomial `P` and the quartic majorant on the cube

`z, z'` are the rooted chord coordinates (three colours) at the two times, `t` the logarithms at the
nonroot vertices. Everything is as in Sections 2 and 5 of the manuscript.
-/

open MeasureTheory ENNReal Finset

namespace P4

variable {m : ℕ}

/-- Chord coordinates, three colours. -/
abbrev XX (m : ℕ) := ({e : Edge m // ¬ IsTree e} × Fin 3) → ℝ
/-- Nonroot vertex coordinates, three colours. -/
abbrev TT (m : ℕ) := ({v : Vx m // v ≠ 0} × Fin 3) → ℝ
/-- Joint space `(z, z', t)`. -/
abbrev Om (m : ℕ) := XX m × XX m × TT m

/-- Extension `J` of chord vectors by zero on the tree. -/
def extL (e : Edge m) (c : Fin 3) : XX m →ₗ[ℝ] ℝ :=
  if h : ¬ IsTree e then LinearMap.proj (⟨e, h⟩, c) else 0

/-- Vertex coordinates, zero at the root. -/
def rootL (v : Vx m) (c : Fin 3) : TT m →ₗ[ℝ] ℝ :=
  if h : v ≠ 0 then LinearMap.proj (⟨v, h⟩, c) else 0

def z1 (e : Edge m) (c : Fin 3) : Om m →ₗ[ℝ] ℝ := extL e c ∘ₗ LinearMap.fst ℝ _ _
def z2 (e : Edge m) (c : Fin 3) : Om m →ₗ[ℝ] ℝ :=
  extL e c ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
def tt (v : Vx m) (c : Fin 3) : Om m →ₗ[ℝ] ℝ :=
  rootL v c ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _

/-- `ξ = J (z' - z) + ∇ t`, with `∇ t (uv) = t_u - t_v`. -/
def xi (e : Edge m) (c : Fin 3) : Om m →ₗ[ℝ] ℝ := z2 e c - z1 e c + tt (src e) c - tt (tgt e) c

/-- Face components of `F z` and `F z'`. -/
def F1 (f : Face m) (c : Fin 3) : Om m →ₗ[ℝ] ℝ := ∑ i, sgn i • z1 (fedge f i) c
def F2 (f : Face m) (c : Fin 3) : Om m →ₗ[ℝ] ℝ := ∑ i, sgn i • z2 (fedge f i) c

theorem measurable_om (L : Om m →ₗ[ℝ] ℝ) : Measurable L :=
  (LinearMap.continuous_of_finiteDimensional L).measurable

theorem z1_tree {e : Edge m} (h : IsTree e) (c : Fin 3) (p : Om m) : z1 e c p = 0 := by
  simp [z1, extL, h]
theorem z2_tree {e : Edge m} (h : IsTree e) (c : Fin 3) (p : Om m) : z2 e c p = 0 := by
  simp [z2, extL, h]
theorem tt_root (c : Fin 3) (p : Om m) : tt (0 : Vx m) c p = 0 := by simp [tt, rootL]
theorem z1_chord (e : {e : Edge m // ¬ IsTree e}) (c : Fin 3) (p : Om m) :
    z1 e.1 c p = p.1 (e, c) := by simp [z1, extL, e.2]
theorem z2_chord (e : {e : Edge m // ¬ IsTree e}) (c : Fin 3) (p : Om m) :
    z2 e.1 c p = p.2.1 (e, c) := by simp [z2, extL, e.2]
theorem tt_nonroot (v : {v : Vx m // v ≠ 0}) (c : Fin 3) (p : Om m) :
    tt v.1 c p = p.2.2 (v, c) := by simp [tt, rootL, v.2]

theorem F1_eq (f : Face m) (c : Fin 3) (p : Om m) : F1 f c p = curl (fun e => z1 e c p) f := by
  simp [F1, curl, LinearMap.sum_apply]
theorem F2_eq (f : Face m) (c : Fin 3) (p : Om m) : F2 f c p = curl (fun e => z2 e c p) f := by
  simp [F2, curl, LinearMap.sum_apply]
theorem xi_eq (e : Edge m) (c : Fin 3) (p : Om m) :
    xi e c p = z2 e c p - z1 e c p + tt (src e) c p - tt (tgt e) c p := by simp [xi]

/-- Squared norms of `F z`, `F z'` and `ξ`. -/
def nF1 (p : Om m) : ℝ := ∑ a : Face m × Fin 3, F1 a.1 a.2 p ^ 2
def nF2 (p : Om m) : ℝ := ∑ a : Face m × Fin 3, F2 a.1 a.2 p ^ 2
def nxi (p : Om m) : ℝ := ∑ a : Edge m × Fin 3, xi a.1 a.2 p ^ 2

theorem nF1_nonneg (p : Om m) : 0 ≤ nF1 p := sum_nonneg fun _ _ => sq_nonneg _
theorem nF2_nonneg (p : Om m) : 0 ≤ nF2 p := sum_nonneg fun _ _ => sq_nonneg _
theorem nxi_nonneg (p : Om m) : 0 ≤ nxi p := sum_nonneg fun _ _ => sq_nonneg _

/-- The linear map whose squared norm is `‖ξ‖² + (‖F z‖² + ‖F z'‖²)/2`. -/
noncomputable def SS (m : ℕ) :
    Om m →ₗ[ℝ] (((Edge m × Fin 3) ⊕ (Face m × Fin 3) ⊕ (Face m × Fin 3)) → ℝ) :=
  LinearMap.pi (Sum.elim (fun a => xi a.1 a.2)
    (Sum.elim (fun a => (√2)⁻¹ • F1 a.1 a.2) (fun a => (√2)⁻¹ • F2 a.1 a.2)))

theorem qf_SS (p : Om m) : qf (SS m) p = nxi p + (nF1 p + nF2 p) / 2 := by
  have h : ((√2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [qf, SS, LinearMap.pi_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    LinearMap.smul_apply, smul_eq_mul, mul_pow, h, nxi, nF1, nF2, ← mul_sum]
  ring

/-- The Gaussian joint kernel of the manuscript: its exponent is
`-‖ξ‖²/2 - (‖F z‖² + ‖F z'‖²)/4`, and its constant is `(2π)^{-3E/2}`. -/
noncomputable def Gm (m : ℕ) : Om m → ℝ≥0∞ :=
  gker (SS m) ((2 * Real.pi) ^ (-(3 * (Fintype.card (Edge m) : ℝ) / 2)))

theorem Gm_eq (p : Om m) : Gm m p = ENNReal.ofReal
    ((2 * Real.pi) ^ (-(3 * (Fintype.card (Edge m) : ℝ) / 2))
      * Real.exp (-(nxi p) / 2 - (nF1 p + nF2 p) / 4)) := by
  rw [Gm, gker, qf_SS]; congr 3; ring

/-! ### Linear bounds -/

theorem colour_le {α : Type*} [Fintype α] (G : α → Fin 3 → ℝ) (c : Fin 3) :
    ∑ a, G a c ^ 2 ≤ ∑ q : α × Fin 3, G q.1 q.2 ^ 2 := by
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun a _ => single_le_sum (f := fun c => G a c ^ 2)
    (fun c _ => sq_nonneg _) (mem_univ c)

theorem z1_max (e : Edge m) (c : Fin 3) (p : Om m) : z1 e c p ^ 2 ≤ 4 * m * nF1 p := by
  refine (strip_max (u := fun e => z1 e c p) (fun e h => z1_tree h c p) e).trans ?_
  gcongr
  simp only [← F1_eq]
  exact colour_le (fun f c => F1 f c p) c

theorem z2_max (e : Edge m) (c : Fin 3) (p : Om m) : z2 e c p ^ 2 ≤ 4 * m * nF2 p := by
  refine (strip_max (u := fun e => z2 e c p) (fun e h => z2_tree h c p) e).trans ?_
  gcongr
  simp only [← F2_eq]
  exact colour_le (fun f c => F2 f c p) c

theorem tt_max (v : Vx m) (c : Fin 3) (p : Om m) : tt v c p ^ 2 ≤ 3 * m * nxi p := by
  refine (tree_bound (t := fun v => tt v c p) (ξ := fun e => xi e c p) (tt_root c p)
    (fun e h => by rw [xi_eq, z1_tree h, z2_tree h]; ring) v).trans ?_
  gcongr
  exact colour_le (fun f c => xi f c p) c

theorem z1_l2 (hm : 1 ≤ m) (p : Om m) :
    ∑ a : Edge m × Fin 3, z1 a.1 a.2 p ^ 2 ≤ 8 * m ^ 3 * nF1 p := by
  rw [Fintype.sum_prod_type_right, nF1, Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun c _ => ?_
  simp only [F1_eq]
  exact strip_l2 hm (fun e h => z1_tree h c p)

theorem z2_l2 (hm : 1 ≤ m) (p : Om m) :
    ∑ a : Edge m × Fin 3, z2 a.1 a.2 p ^ 2 ≤ 8 * m ^ 3 * nF2 p := by
  rw [Fintype.sum_prod_type_right, nF2, Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun c _ => ?_
  simp only [F2_eq]
  exact strip_l2 hm (fun e h => z2_tree h c p)

theorem SS_injective (m : ℕ) : Function.Injective (SS m) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h0 : qf (SS m) p = 0 := by simp [qf, hp]
  rw [qf_SS] at h0
  have a1 := nF1_nonneg p
  have a2 := nF2_nonneg p
  have a3 := nxi_nonneg p
  have b1 : nF1 p = 0 := by linarith
  have b2 : nF2 p = 0 := by linarith
  have b3 : nxi p = 0 := by linarith
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext ⟨e, c⟩
    have := z1_max e.1 c p
    rw [b1, mul_zero, z1_chord] at this
    simpa using le_antisymm this (sq_nonneg _)
  · ext ⟨e, c⟩
    have := z2_max e.1 c p
    rw [b2, mul_zero, z2_chord] at this
    simpa using le_antisymm this (sq_nonneg _)
  · ext ⟨v, c⟩
    have := tt_max v.1 c p
    rw [b3, mul_zero, tt_nonroot] at this
    simpa using le_antisymm this (sq_nonneg _)

/-! ### Words, `P` and `U` -/

/-- Triple product `X · (A × B)`. -/
def trip (X A B : Fin 3 → ℝ) : ℝ :=
  X 0 * (A 1 * B 2 - A 2 * B 1) + X 1 * (A 2 * B 0 - A 0 * B 2) + X 2 * (A 0 * B 1 - A 1 * B 0)

/-- `X · Y` for a word of four factors: `X = ∑ Aᵢ`, `Y = ∑_{i<j} Aᵢ × Aⱼ`. -/
def XY (A : Fin 4 → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then trip (fun c => ∑ k, A k c) (A i) (A j) else 0

/-- Words: temporal edges, faces of `z`, faces of `z'`. -/
abbrev Word (m : ℕ) := Edge m ⊕ Face m ⊕ Face m

/-- The four entries of a word. On a temporal edge `uv` they are `(t_u, z'_e, -t_v, -z_e)`;
around a face, the signed chord variables. -/
def word : Word m → Fin 4 → Fin 3 → Om m →ₗ[ℝ] ℝ
  | Sum.inl e => ![tt (src e), z2 e, fun c => -tt (tgt e) c, fun c => -z1 e c]
  | Sum.inr (Sum.inl f) => fun i c => sgn i • z1 (fedge f i) c
  | Sum.inr (Sum.inr f) => fun i c => sgn i • z2 (fedge f i) c

/-- The cubic polynomial `P`: `-X·Y` on temporal words, `-X·Y/2` on spatial ones. -/
noncomputable def PP (p : Om m) : ℝ :=
  -(∑ e : Edge m, XY fun i c => word (Sum.inl e) i c p)
  - 1 / 2 * ∑ f : Face m, XY (fun i c => word (Sum.inr (Sum.inl f)) i c p)
  - 1 / 2 * ∑ f : Face m, XY (fun i c => word (Sum.inr (Sum.inr f)) i c p)

/-- Index of the quartic terms. -/
abbrev JJ (m : ℕ) := (Edge m × Fin 3) ⊕ (Edge m × Fin 3) ⊕ (Vx m × Fin 3)

def quart : JJ m → Om m →ₗ[ℝ] ℝ
  | Sum.inl a => z1 a.1 a.2
  | Sum.inr (Sum.inl a) => z2 a.1 a.2
  | Sum.inr (Sum.inr a) => tt a.1 a.2

/-- `V + ∑ |z_e|⁴ + ∑ |z'_e|⁴ + ∑ |t_v|⁴`, with fourth powers of components. -/
noncomputable def UU (p : Om m) : ℝ := (m + 1 : ℝ) ^ 3 + ∑ i : JJ m, quart i p ^ 4

theorem word_sum_edge (e : Edge m) (c : Fin 3) (p : Om m) :
    ∑ k, word (Sum.inl e) k c p = xi e c p := by
  rw [xi_eq, Fin.sum_univ_four]; simp [word]; ring
theorem word_sum_F1 (f : Face m) (c : Fin 3) (p : Om m) :
    ∑ k, word (Sum.inr (Sum.inl f)) k c p = F1 f c p := by simp [word, F1, LinearMap.sum_apply]
theorem word_sum_F2 (f : Face m) (c : Fin 3) (p : Om m) :
    ∑ k, word (Sum.inr (Sum.inr f)) k c p = F2 f c p := by simp [word, F2, LinearMap.sum_apply]

/-- Index of the cubic monomials. -/
abbrev II (m : ℕ) := Word m × (Fin 4 × Fin 4) × (Fin 3 × Fin 3 × Fin 3)

/-- The three linear factors of a monomial. The first is a component of `X`. -/
def cub (i : II m) : Fin 3 → Om m →ₗ[ℝ] ℝ :=
  ![∑ k, word i.1 k i.2.2.1, word i.1 i.2.1.1 i.2.2.2.1, word i.1 i.2.1.2 i.2.2.2.2]

/-- Only the six monomials that occur. -/
theorem abs_trip_le6 (X A B : Fin 3 → ℝ) :
    |trip X A B| ≤ |X 0| * |A 1| * |B 2| + |X 0| * |A 2| * |B 1| + |X 1| * |A 2| * |B 0|
      + |X 1| * |A 0| * |B 2| + |X 2| * |A 0| * |B 1| + |X 2| * |A 1| * |B 0| := by
  simp only [trip, ← abs_mul]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (X 0 * A 1 * B 2), le_abs_self (X 0 * A 2 * B 1),
      neg_abs_le (X 1 * A 2 * B 0), le_abs_self (X 1 * A 0 * B 2), neg_abs_le (X 2 * A 0 * B 1),
      le_abs_self (X 2 * A 1 * B 0)]
  · linarith [le_abs_self (X 0 * A 1 * B 2), neg_abs_le (X 0 * A 2 * B 1),
      le_abs_self (X 1 * A 2 * B 0), neg_abs_le (X 1 * A 0 * B 2), le_abs_self (X 2 * A 0 * B 1),
      neg_abs_le (X 2 * A 1 * B 0)]

theorem abs_trip_le (X A B : Fin 3 → ℝ) :
    |trip X A B| ≤ ∑ q : Fin 3 × Fin 3 × Fin 3, |X q.1| * |A q.2.1| * |B q.2.2| := by
  refine (abs_trip_le6 X A B).trans ?_
  have h : ∀ i j k, 0 ≤ |X i| * |A j| * |B k| := fun i j k => by positivity
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  linarith [h 0 0 0, h 0 0 1, h 0 0 2, h 0 1 0, h 0 1 1, h 0 2 0, h 0 2 2, h 1 0 0, h 1 0 1,
    h 1 1 0, h 1 1 1, h 1 1 2, h 1 2 1, h 1 2 2, h 2 0 0, h 2 0 2, h 2 1 1, h 2 1 2, h 2 2 0,
    h 2 2 1, h 2 2 2]

theorem abs_XY_le (w : Word m) (p : Om m) :
    |XY fun i c => word w i c p|
      ≤ ∑ r : (Fin 4 × Fin 4) × (Fin 3 × Fin 3 × Fin 3), ∏ k, |cub (w, r) k p| := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hnn : 0 ≤ ∑ q : Fin 3 × Fin 3 × Fin 3, ∏ k, |cub (w, (i, j), q) k p| :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _
  split_ifs
  · refine (abs_trip_le _ _ _).trans (le_of_eq (sum_congr rfl fun q _ => ?_))
    simp [Fin.prod_univ_three, cub, LinearMap.sum_apply]
  · simpa using hnn

theorem sum_word (G : Word m → ℝ) : ∑ w, G w
    = ∑ e, G (Sum.inl e) + (∑ f, G (Sum.inr (Sum.inl f)) + ∑ f, G (Sum.inr (Sum.inr f))) := by
  rw [Fintype.sum_sum_type]
  congr 1
  exact Fintype.sum_sum_type (fun q : Face m ⊕ Face m => G (Sum.inr q))

theorem comp_le {α : Type*} [Fintype α] (G : α → ℝ) (q : α) : G q ^ 2 ≤ ∑ a, G a ^ 2 :=
  single_le_sum (f := fun a => G a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ q)

theorem abs_PP_le (p : Om m) : |PP p| ≤ ∑ i : II m, ∏ k, |cub i k p| := by
  rw [Fintype.sum_prod_type, sum_word]
  have h1 := (abs_sum_le_sum_abs (fun e : Edge m => XY fun i c => word (Sum.inl e) i c p) univ).trans
    (sum_le_sum fun e _ => abs_XY_le (Sum.inl e) p)
  have h2 := (abs_sum_le_sum_abs
    (fun f : Face m => XY fun i c => word (Sum.inr (Sum.inl f)) i c p) univ).trans
    (sum_le_sum fun f _ => abs_XY_le (Sum.inr (Sum.inl f)) p)
  have h3 := (abs_sum_le_sum_abs
    (fun f : Face m => XY fun i c => word (Sum.inr (Sum.inr f)) i c p) univ).trans
    (sum_le_sum fun f _ => abs_XY_le (Sum.inr (Sum.inr f)) p)
  unfold PP
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### Size of the linear factors against the Gaussian form -/

theorem word_max (w : Word m) (i : Fin 4) (c : Fin 3) (p : Om m) :
    word w i c p ^ 2 ≤ 8 * m * qf (SS m) p := by
  have a1 := nF1_nonneg p
  have a2 := nF2_nonneg p
  have a3 := nxi_nonneg p
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k1 : ∀ e, z1 e c p ^ 2 ≤ 8 * m * qf (SS m) p := fun e => (z1_max e c p).trans (by
    rw [qf_SS]; nlinarith [mul_nonneg hm a1, mul_nonneg hm a2, mul_nonneg hm a3])
  have k2 : ∀ e, z2 e c p ^ 2 ≤ 8 * m * qf (SS m) p := fun e => (z2_max e c p).trans (by
    rw [qf_SS]; nlinarith [mul_nonneg hm a1, mul_nonneg hm a2, mul_nonneg hm a3])
  have k3 : ∀ v, tt v c p ^ 2 ≤ 8 * m * qf (SS m) p := fun v => (tt_max v c p).trans (by
    rw [qf_SS]; nlinarith [mul_nonneg hm a1, mul_nonneg hm a2, mul_nonneg hm a3])
  have hs : ∀ i, sgn i ^ 2 = 1 := by intro i; fin_cases i <;> simp [sgn]
  rcases w with e | f | f
  · fin_cases i
    · simpa [word] using k3 (src e)
    · simpa [word] using k2 e
    · simpa [word] using k3 (tgt e)
    · simpa [word] using k1 e
  · simpa [word, mul_pow, hs] using k1 (fedge f i)
  · simpa [word, mul_pow, hs] using k2 (fedge f i)

theorem word_sum_max (w : Word m) (c : Fin 3) (p : Om m) :
    (∑ k, word w k c) p ^ 2 ≤ 2 * qf (SS m) p := by
  have a1 := nF1_nonneg p
  have a2 := nF2_nonneg p
  have a3 := nxi_nonneg p
  rw [LinearMap.sum_apply, qf_SS]
  rcases w with e | f | f
  · rw [word_sum_edge]
    have : xi e c p ^ 2 ≤ nxi p := comp_le (fun a : Edge m × Fin 3 => xi a.1 a.2 p) (e, c)
    linarith
  · rw [word_sum_F1]
    have : F1 f c p ^ 2 ≤ nF1 p := comp_le (fun a : Face m × Fin 3 => F1 a.1 a.2 p) (f, c)
    linarith
  · rw [word_sum_F2]
    have : F2 f c p ^ 2 ≤ nF2 p := comp_le (fun a : Face m × Fin 3 => F2 a.1 a.2 p) (f, c)
    linarith

theorem quart_max (i : JJ m) (p : Om m) : quart i p ^ 2 ≤ 4 * m * (nF1 p + nF2 p + nxi p) := by
  have a1 := nF1_nonneg p
  have a2 := nF2_nonneg p
  have a3 := nxi_nonneg p
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases i with a | a | a
  · exact (z1_max a.1 a.2 p).trans (by nlinarith [mul_nonneg hm a2, mul_nonneg hm a3])
  · exact (z2_max a.1 a.2 p).trans (by nlinarith [mul_nonneg hm a1, mul_nonneg hm a3])
  · exact (tt_max a.1 a.2 p).trans
      (by nlinarith [mul_nonneg hm a1, mul_nonneg hm a2, mul_nonneg hm a3])

theorem card_II (hm : 1 ≤ m) : (Fintype.card (II m) : ℝ) ≤ 10368 * m ^ 3 := by
  have h1 := card_edge hm
  have h2 := card_face hm
  have : (Fintype.card (II m) : ℝ)
      = (Fintype.card (Edge m) + (Fintype.card (Face m) + Fintype.card (Face m))) * 432 := by
    have hw : Fintype.card (Word m)
        = Fintype.card (Edge m) + (Fintype.card (Face m) + Fintype.card (Face m)) := by
      rw [Fintype.card_sum, Fintype.card_sum (α := Face m) (β := Face m)]
    have hr : Fintype.card ((Fin 4 × Fin 4) × (Fin 3 × Fin 3 × Fin 3)) = 432 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_prod, hr, hw]; push_cast; ring
  rw [this]; linarith

theorem card_JJ (hm : 1 ≤ m) : (Fintype.card (JJ m) : ℝ) ≤ 96 * m ^ 3 := by
  have h1 := card_edge hm
  have h2 := card_vx hm
  have : (Fintype.card (JJ m) : ℝ) = 6 * Fintype.card (Edge m) + 3 * Fintype.card (Vx m) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  rw [this]; linarith

theorem measurable_PP : Measurable (PP (m := m)) := by
  have hw : ∀ w i c, Measurable fun p : Om m => word w i c p := fun w i c => measurable_om _
  have hXY : ∀ w, Measurable fun p : Om m => XY fun i c => word w i c p := by
    intro w
    unfold XY
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · unfold trip; fun_prop
    · exact measurable_const
  unfold PP
  exact (((Finset.measurable_sum _ fun e _ => hXY _).neg).sub
    ((Finset.measurable_sum _ fun e _ => hXY _).const_mul _)).sub
    ((Finset.measurable_sum _ fun e _ => hXY _).const_mul _)

theorem measurable_Gm : Measurable (Gm m) := by
  have : Measurable (qf (SS m)) := by
    unfold qf
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_om (LinearMap.proj i ∘ₗ SS m)).pow_const 2
  unfold Gm gker
  fun_prop

/-- **Mixed operator bound on the cube**, for `P` and `A · U`. -/
theorem cube_mixed (hm : 1 ≤ m) {A : ℝ} (hA : 10368 ≤ A) (j l : ℕ) :
    Bd (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m)
      (fun p => |PP p| ^ j * (A * UU p) ^ l) (mixB (4 * A ^ 6) m j l) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm3 : (0 : ℝ) ≤ m ^ 3 := by positivity
  have hq : ∀ p, 0 ≤ qf (SS m) p := qf_nonneg _
  have h8 : (8 : ℝ) ≤ A ^ 2 := by nlinarith
  have big : ∀ p, 8 * m * qf (SS m) p ≤ A ^ 2 * m * qf (SS m) p := fun p => by
    have := hq p
    gcongr
  refine mixed_bound (SS_injective m) measurable_Gm cub quart
    (fun _ _ => measurable_om _) (fun _ => measurable_om _) (V := (m + 1 : ℝ) ^ 3)
    (by linarith) hm' (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ measurable_PP abs_PP_le
    (fun p => rfl) j l
  · calc ((m : ℝ) + 1) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := by gcongr; linarith
      _ = 8 * (m : ℝ) ^ 3 := by ring
      _ ≤ A * m ^ 3 := by gcongr; linarith
  · exact (card_II hm).trans (by gcongr)
  · exact (card_JJ hm).trans (by gcongr; linarith)
  · intro i p
    refine (word_sum_max i.1 i.2.2.1 p).trans ?_
    have := hq p
    gcongr; linarith
  · intro i p; exact (word_max i.1 i.2.1.1 i.2.2.2.1 p).trans (big p)
  · intro i p; exact (word_max i.1 i.2.1.2 i.2.2.2.2 p).trans (big p)
  · intro i p
    refine le_trans ?_ (big p)
    rcases i with a | a | a
    · simpa [word, quart] using word_max (Sum.inl a.1) 3 a.2 p
    · simpa [word, quart] using word_max (Sum.inl a.1) 1 a.2 p
    · -- every vertex coordinate obeys the same bound
      refine (tt_max a.1 a.2 p).trans ?_
      have a1 := nF1_nonneg p
      have a2 := nF2_nonneg p
      have a3 := nxi_nonneg p
      rw [qf_SS]
      have h0 : (0 : ℝ) ≤ m := by linarith
      nlinarith [mul_nonneg h0 a1, mul_nonneg h0 a2, mul_nonneg h0 a3]

end P4
