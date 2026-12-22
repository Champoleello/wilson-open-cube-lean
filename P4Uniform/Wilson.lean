import P4Uniform.Normalizer

/-!
# The exact Wilson joint kernel in the logarithmic chart

`WW m g` is the integrand of the rooted Wilson transfer in the coordinates of Section 2, on the
principal chart (outside the chart the formula has no meaning for the operator; see `WK`): product
of the half densities of the chords, of the densities of the vertices, of the inverse one-link
normalizers, and of the Wilson weight of all temporal and spatial words. No expansion is made in the
definition. `wilson_comparison` compares it with the Gaussian kernel on the cutoff set, with no
hypothesis on the remainder.
-/

open MeasureTheory ENNReal Finset

namespace P4

variable {m : ℕ}

abbrev Chord (m : ℕ) := {e : Edge m // ¬ IsTree e}
abbrev NonRoot (m : ℕ) := {v : Vx m // v ≠ 0}

/-- Colour vectors of the coordinates of a point. -/
def zv (p : Om m) (e : Chord m) : Fin 3 → ℝ := fun c => p.1 (e, c)
def zv' (p : Om m) (e : Chord m) : Fin 3 → ℝ := fun c => p.2.1 (e, c)
def tv (p : Om m) (v : NonRoot m) : Fin 3 → ℝ := fun c => p.2.2 (v, c)

/-- Entries of a word at a point. -/
def wd (p : Om m) (w : Word m) : Fin 4 → Fin 3 → ℝ := fun i c => word w i c p

/-- `β` times the action: temporal words with weight one, spatial words with weight one half. -/
noncomputable def action (g : ℝ) (p : Om m) : ℝ :=
  (∑ e : Edge m, vw (fun i c => g * wd p (Sum.inl e) i c)
    + 1 / 2 * ∑ f : Face m, vw (fun i c => g * wd p (Sum.inr (Sum.inl f)) i c)
    + 1 / 2 * ∑ f : Face m, vw (fun i c => g * wd p (Sum.inr (Sum.inr f)) i c)) / g ^ 2

/-- Constant of the Haar density in the scaled chart. -/
noncomputable def jg (g : ℝ) : ℝ := g ^ 3 / (2 * Real.pi ^ 2)

/-- The one-link normalizer `c_β`, as an integral over the scaled chart. -/
noncomputable def cb (g : ℝ) : ℝ := jg g * Zg g

/-- The exact Wilson joint kernel, with respect to `dz dz' dt`. -/
noncomputable def WW (m : ℕ) (g : ℝ) (p : Om m) : ℝ :=
  (∏ e : Chord m, √(jg g) * Real.sinc (g * nrm (zv p e)))
  * (∏ e : Chord m, √(jg g) * Real.sinc (g * nrm (zv' p e)))
  * (∏ v : NonRoot m, jg g * Real.sinc (g * nrm (tv p v)) ^ 2)
  * (cb g ^ Fintype.card (Edge m))⁻¹ * Real.exp (-action g p)

/-- The Gaussian joint kernel as a real function. -/
noncomputable def GR (m : ℕ) (p : Om m) : ℝ :=
  (2 * Real.pi) ^ (-(3 * (Fintype.card (Edge m) : ℝ) / 2))
    * Real.exp (-(nxi p) / 2 - (nF1 p + nF2 p) / 4)

theorem Gm_eq_GR (p : Om m) : Gm m p = ENNReal.ofReal (GR m p) := Gm_eq p

/-! ### Counting -/

/-- The tree has `V - 1` edges, so that chords and nonroot vertices are `E` in number. -/
theorem card_chord : Fintype.card (Chord m) + Fintype.card (NonRoot m) = Fintype.card (Edge m) := by
  have h1 : Fintype.card {e : Edge m // IsTree e} = (m + 1) ^ 3 - 1 := by
    have a1 : ∀ x : Fin (m + 1), (∑ _y : Fin m, ∑ _z : Fin (m + 1), if x = 0 then 1 else 0)
        = if x = 0 then m * (m + 1) else 0 := by
      intro x; by_cases h : x = 0 <;> simp [h]
    have a2 : ∀ x y : Fin (m + 1), (∑ _z : Fin m, if x = 0 ∧ y = 0 then 1 else 0)
        = if x = 0 then (if y = 0 then m else 0) else 0 := by
      intro x y; by_cases h : x = 0 <;> by_cases h' : y = 0 <;> simp [h, h']
    have a3 : ∀ x : Fin (m + 1), (∑ y : Fin (m + 1), if x = 0 then (if y = 0 then m else 0) else 0)
        = if x = 0 then m else 0 := by
      intro x; by_cases h : x = 0 <;> simp [h]
    rw [Fintype.card_subtype, card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have b1 : ∀ q : Fin m × Fin (m + 1) × Fin (m + 1),
        (if IsTree (Sum.inl q : Edge m) then 1 else 0) = 1 := fun q => if_pos trivial
    have b2 : ∀ q : Fin (m + 1) × Fin m × Fin (m + 1),
        (if IsTree (Sum.inr (Sum.inl q) : Edge m) then 1 else 0) = if q.1 = 0 then 1 else 0 :=
      fun q => if_congr Iff.rfl rfl rfl
    have b3 : ∀ q : Fin (m + 1) × Fin (m + 1) × Fin m,
        (if IsTree (Sum.inr (Sum.inr q) : Edge m) then 1 else 0)
          = if q.1 = 0 ∧ q.2.1 = 0 then 1 else 0 :=
      fun q => if_congr Iff.rfl rfl rfl
    simp only [b1, b2, b3, Fintype.sum_prod_type, a1, a2, a3]
    simp
    apply Nat.eq_sub_of_add_eq
    ring
  have h2 : Fintype.card (NonRoot m) = (m + 1) ^ 3 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp only [Fintype.card_prod, Fintype.card_fin]
    congr 1; ring
  have h3 := Fintype.card_subtype_compl (fun e : Edge m => IsTree e)
  have h4 := Fintype.card_subtype_le (fun e : Edge m => IsTree e)
  rw [h3, h2, ← h1]
  omega

/-! ### The prefactor -/

/-- The prefactor relative to the Gaussian constant. -/
noncomputable def pref (g : ℝ) (p : Om m) : ℝ :=
  (∏ e : Chord m, Real.sinc (g * nrm (zv p e))) * (∏ e : Chord m, Real.sinc (g * nrm (zv' p e)))
  * (∏ v : NonRoot m, Real.sinc (g * nrm (tv p v)) ^ 2)
  * ((Zg g / √(2 * Real.pi) ^ 3) ^ Fintype.card (Edge m))⁻¹

theorem gauss_const (n : ℕ) :
    (2 * Real.pi) ^ (-(3 * (n : ℝ) / 2)) = ((√(2 * Real.pi) ^ 3) ^ n)⁻¹ := by
  have h : 0 < 2 * Real.pi := by positivity
  rw [Real.rpow_neg h.le, Real.sqrt_eq_rpow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
  congr 2; push_cast; ring

/-- The scale factors of the densities cancel exactly those of the normalizers. -/
theorem WW_eq {g : ℝ} (hg : 0 < g) (hZ : Zg g ≠ 0) (p : Om m) :
    WW m g p = (2 * Real.pi) ^ (-(3 * (Fintype.card (Edge m) : ℝ) / 2)) * pref g p
      * Real.exp (-action g p) := by
  have hj : 0 < jg g := by unfold jg; positivity
  have hs : √(jg g) ^ Fintype.card (Chord m) * √(jg g) ^ Fintype.card (Chord m)
      = jg g ^ Fintype.card (Chord m) := by rw [← mul_pow, Real.mul_self_sqrt hj.le]
  have h2 : (√(2 * Real.pi) ^ 3) ^ Fintype.card (Edge m) ≠ 0 := by positivity
  have hE : jg g ^ Fintype.card (Edge m)
      = √(jg g) ^ Fintype.card (Chord m) * √(jg g) ^ Fintype.card (Chord m)
        * jg g ^ Fintype.card (NonRoot m) := by rw [hs, ← pow_add, card_chord]
  have hs0 : √(jg g) ≠ 0 := (Real.sqrt_pos.2 hj).ne'
  unfold WW pref cb
  rw [gauss_const]
  simp only [prod_mul_distrib, prod_const, card_univ, mul_pow, div_pow]
  rw [hE]
  have hj0 := hj.ne'
  field_simp

theorem sinc_log {s : ℝ} (hs : 4 * s ^ 2 ≤ 1) :
    0 < Real.sinc s ∧ |Real.log (Real.sinc s)| ≤ 4 * s ^ 2 := by
  have h := sinc_quad s
  have h1 : |Real.sinc s - 1| ≤ 1 / 2 := by rw [abs_sub_comm]; linarith
  refine ⟨by linarith [(abs_le.1 h1).1], (abs_log_le h1).trans ?_⟩
  rw [abs_sub_comm]; linarith

/-- Bound on a sum of logarithms of densities. -/
theorem sum_log_le {α : Type*} [Fintype α] {g : ℝ} (a : α → Fin 3 → ℝ)
    (h : ∀ i, 4 * (g * nrm (a i)) ^ 2 ≤ 1) :
    |∑ i, Real.log (Real.sinc (g * nrm (a i)))|
      ≤ 4 * g ^ 2 * (3 * Fintype.card α + ∑ q : α × Fin 3, a q.1 q.2 ^ 4) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have k : ∀ i, |Real.log (Real.sinc (g * nrm (a i)))| ≤ 4 * g ^ 2 * (3 + ∑ c, a i c ^ 4) := by
    intro i
    refine (sinc_log (h i)).2.trans ?_
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [nrm_sq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (a i 0 ^ 2 - 1), sq_nonneg (a i 1 ^ 2 - 1), sq_nonneg (a i 2 ^ 2 - 1)]
  refine (sum_le_sum fun i _ => k i).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.sum_prod_type]
  ring

/-! ### Sums of fourth powers -/

/-- `∑ |z_e|⁴ + ∑ |z'_e|⁴ + ∑ |t_v|⁴`, by components. -/
def Q4 (p : Om m) : ℝ := ∑ i : JJ m, quart i p ^ 4

theorem Q4_eq (p : Om m) : Q4 p = (∑ a : Edge m × Fin 3, z1 a.1 a.2 p ^ 4)
    + ((∑ a : Edge m × Fin 3, z2 a.1 a.2 p ^ 4) + ∑ a : Vx m × Fin 3, tt a.1 a.2 p ^ 4) := by
  unfold Q4
  rw [Fintype.sum_sum_type]
  congr 1
  exact Fintype.sum_sum_type (fun q : (Edge m × Fin 3) ⊕ (Vx m × Fin 3) => quart (Sum.inr q) p ^ 4)

theorem four_nonneg (x : ℝ) : 0 ≤ x ^ 4 := by positivity

/-- Every vertex is the first (or second) end of at most three edges. -/
theorem sum_src_le {G : Vx m → ℝ} (hG : ∀ v, 0 ≤ G v) : ∑ e, G (src e) ≤ 3 * ∑ v, G v := by
  have k1 : Function.Injective fun p : Fin m × Fin (m + 1) × Fin (m + 1) => src (Sum.inl p) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa [src] using h
  have k2 : Function.Injective fun p : Fin (m + 1) × Fin m × Fin (m + 1) =>
      src (Sum.inr (Sum.inl p)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa [src] using h
  have k3 : Function.Injective fun p : Fin (m + 1) × Fin (m + 1) × Fin m =>
      src (Sum.inr (Sum.inr p)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa [src] using h
  rw [sum_edge]
  linarith [sum_inj_le k1 hG, sum_inj_le k2 hG, sum_inj_le k3 hG]

theorem sum_tgt_le {G : Vx m → ℝ} (hG : ∀ v, 0 ≤ G v) : ∑ e, G (tgt e) ≤ 3 * ∑ v, G v := by
  have k1 : Function.Injective fun p : Fin m × Fin (m + 1) × Fin (m + 1) => tgt (Sum.inl p) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa [tgt] using h
  have k2 : Function.Injective fun p : Fin (m + 1) × Fin m × Fin (m + 1) =>
      tgt (Sum.inr (Sum.inl p)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa [tgt] using h
  have k3 : Function.Injective fun p : Fin (m + 1) × Fin (m + 1) × Fin m =>
      tgt (Sum.inr (Sum.inr p)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa [tgt] using h
  rw [sum_edge]
  linarith [sum_inj_le k1 hG, sum_inj_le k2 hG, sum_inj_le k3 hG]

theorem words_edge (p : Om m) :
    ∑ e : Edge m, ∑ i, ∑ c, wd p (Sum.inl e) i c ^ 4 ≤ 6 * Q4 p := by
  have a1 := sum_src_le (m := m) (G := fun v => ∑ c, tt v c p ^ 4)
    fun v => sum_nonneg fun c _ => four_nonneg _
  have a2 := sum_tgt_le (m := m) (G := fun v => ∑ c, tt v c p ^ 4)
    fun v => sum_nonneg fun c _ => four_nonneg _
  have b1 : 0 ≤ ∑ e : Edge m, ∑ c, z1 e c p ^ 4 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => four_nonneg _
  have b2 : 0 ≤ ∑ e : Edge m, ∑ c, z2 e c p ^ 4 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => four_nonneg _
  have e : ∑ e : Edge m, ∑ i, ∑ c, wd p (Sum.inl e) i c ^ 4
      = ∑ e : Edge m, ∑ c, tt (src e) c p ^ 4 + ∑ e : Edge m, ∑ c, z2 e c p ^ 4
        + ∑ e : Edge m, ∑ c, tt (tgt e) c p ^ 4 + ∑ e : Edge m, ∑ c, z1 e c p ^ 4 := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [Fin.sum_univ_four]
    simp [wd, word, Even.neg_pow (by decide : Even 4)]
  rw [e, Q4_eq, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  linarith

theorem words_face (p : Om m) :
    ∑ f : Face m, ∑ i, ∑ c, wd p (Sum.inr (Sum.inl f)) i c ^ 4
      + ∑ f : Face m, ∑ i, ∑ c, wd p (Sum.inr (Sum.inr f)) i c ^ 4 ≤ 12 * Q4 p := by
  have hs : ∀ i, sgn i ^ 4 = 1 := by intro i; fin_cases i <;> norm_num [sgn]
  have gen : ∀ z : Edge m → Fin 3 → ℝ, ∑ f : Face m, ∑ i, ∑ c, (sgn i * z (fedge f i) c) ^ 4
      ≤ 12 * ∑ e, ∑ c, z e c ^ 4 := by
    intro z
    rw [sum_comm]
    simp only [mul_pow, hs, one_mul]
    calc _ ≤ ∑ _i : Fin 4, 3 * ∑ e, ∑ c, z e c ^ 4 := sum_le_sum fun i _ =>
          sum_fedge_le i (G := fun e => ∑ c, z e c ^ 4) fun e => sum_nonneg fun c _ => four_nonneg _
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h1 := gen fun e c => z1 e c p
  have h2 := gen fun e c => z2 e c p
  have b3 : 0 ≤ ∑ a : Vx m × Fin 3, tt a.1 a.2 p ^ 4 := sum_nonneg fun _ _ => four_nonneg _
  rw [Q4_eq, Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun a : Edge m × Fin 3 => z2 a.1 a.2 p ^ 4)]
  have e1 : ∑ f : Face m, ∑ i, ∑ c, wd p (Sum.inr (Sum.inl f)) i c ^ 4
      = ∑ f : Face m, ∑ i, ∑ c, (sgn i * z1 (fedge f i) c p) ^ 4 := by simp [wd, word]
  have e2 : ∑ f : Face m, ∑ i, ∑ c, wd p (Sum.inr (Sum.inr f)) i c ^ 4
      = ∑ f : Face m, ∑ i, ∑ c, (sgn i * z2 (fedge f i) c p) ^ 4 := by simp [wd, word]
  rw [e1, e2]
  linarith

/-! ### The action -/

/-- Taylor expansion of the whole action. -/
theorem action_estimate {g : ℝ} (hg : 0 < g) (p : Om m)
    (hw : ∀ w i, g * nrm (wd p w i) ≤ 1) :
    |action g p - (nxi p / 2 + (nF1 p + nF2 p) / 4) + g * PP p| ≤ 14400 * g ^ 2 * Q4 p := by
  have hsum : ∀ {α : Type} [Fintype α] (w : α → Word m) (n : ℝ),
      ∑ a, ∑ c, (∑ i, wd p (w a) i c) ^ 2 = n →
      |∑ a, vw (fun i c => g * wd p (w a) i c) / g ^ 2 - n / 2 - g * ∑ a, XY (wd p (w a))|
        ≤ 1200 * g ^ 2 * ∑ a, ∑ i, ∑ c, wd p (w a) i c ^ 4 := by
    intro α _ w n hn
    rw [← hn, mul_sum, sum_div, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => word_estimate _ hg (hw _))
  have h1 := hsum (fun e : Edge m => Sum.inl e) (nxi p) (by
    simp only [wd, word_sum_edge, nxi, Fintype.sum_prod_type])
  have h2 := hsum (fun f : Face m => Sum.inr (Sum.inl f)) (nF1 p) (by
    simp only [wd, word_sum_F1, nF1, Fintype.sum_prod_type])
  have h3 := hsum (fun f : Face m => Sum.inr (Sum.inr f)) (nF2 p) (by
    simp only [wd, word_sum_F2, nF2, Fintype.sum_prod_type])
  have k1 := mul_le_mul_of_nonneg_left (words_edge p) (by positivity : 0 ≤ 1200 * g ^ 2)
  have k2 := mul_le_mul_of_nonneg_left (words_face p) (by positivity : 0 ≤ 600 * g ^ 2)
  have e : action g p - (nxi p / 2 + (nF1 p + nF2 p) / 4) + g * PP p
      = (∑ e : Edge m, vw (fun i c => g * wd p (Sum.inl e) i c) / g ^ 2 - nxi p / 2
          - g * ∑ e : Edge m, XY (wd p (Sum.inl e)))
        + 1 / 2 * (∑ f : Face m, vw (fun i c => g * wd p (Sum.inr (Sum.inl f)) i c) / g ^ 2
          - nF1 p / 2 - g * ∑ f : Face m, XY (wd p (Sum.inr (Sum.inl f))))
        + 1 / 2 * (∑ f : Face m, vw (fun i c => g * wd p (Sum.inr (Sum.inr f)) i c) / g ^ 2
          - nF2 p / 2 - g * ∑ f : Face m, XY (wd p (Sum.inr (Sum.inr f)))) := by
    simp only [action, ← sum_div, PP]
    change _ + g * (-(∑ e : Edge m, XY (wd p (Sum.inl e)))
      - 1 / 2 * ∑ f : Face m, XY (wd p (Sum.inr (Sum.inl f)))
      - 1 / 2 * ∑ f : Face m, XY (wd p (Sum.inr (Sum.inr f)))) = _
    ring
  rw [e]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### The remainder and the final comparison -/

/-- The remainder: everything beyond the Gaussian and the cubic term. -/
noncomputable def RR (g : ℝ) (p : Om m) : ℝ :=
  Real.log (pref g p) - (action g p - (nxi p / 2 + (nF1 p + nF2 p) / 4) + g * PP p)

theorem log_pref_le {K g : ℝ} (hK0 : 0 ≤ K) (hg : 0 < g)
    (hK : |Zg g - √(2 * Real.pi) ^ 3| ≤ K * g ^ 2) (hKg : K * g ^ 2 ≤ 1 / 2) (p : Om m)
    (hz : ∀ e, 4 * (g * nrm (zv p e)) ^ 2 ≤ 1) (hz' : ∀ e, 4 * (g * nrm (zv' p e)) ^ 2 ≤ 1)
    (ht : ∀ v, 4 * (g * nrm (tv p v)) ^ 2 ≤ 1) :
    0 < Zg g ∧ 0 < pref g p ∧
      |Real.log (pref g p)| ≤ g ^ 2 * ((48 + 2 * K) * Fintype.card (Edge m) + 8 * Q4 p) := by
  set s := √(2 * Real.pi) ^ 3 with hs
  have hs1 : 1 ≤ s := by
    refine one_le_pow₀ (Real.one_le_sqrt.2 ?_)
    linarith [Real.two_le_pi]
  have hs0 : 0 < s := by linarith
  have hr : |Zg g / s - 1| ≤ K * g ^ 2 := by
    rw [show Zg g / s - 1 = (Zg g - s) / s by field_simp, abs_div, abs_of_pos hs0,
      div_le_iff₀ hs0]
    exact hK.trans (le_mul_of_one_le_right (by positivity) hs1)
  have hr' := abs_le.1 (hr.trans hKg)
  have hρ : 0 < Zg g / s := by linarith [hr'.1]
  have hZ : 0 < Zg g := by
    have := mul_pos hρ hs0
    rwa [div_mul_cancel₀ _ hs0.ne'] at this
  have p1 : ∀ e, 0 < Real.sinc (g * nrm (zv p e)) := fun e => (sinc_log (hz e)).1
  have p2 : ∀ e, 0 < Real.sinc (g * nrm (zv' p e)) := fun e => (sinc_log (hz' e)).1
  have p3 : ∀ v, 0 < Real.sinc (g * nrm (tv p v)) := fun e => (sinc_log (ht e)).1
  have q1 := prod_pos fun e (_ : e ∈ (univ : Finset (Chord m))) => p1 e
  have q2 := prod_pos fun e (_ : e ∈ (univ : Finset (Chord m))) => p2 e
  have q3 := prod_pos fun v (_ : v ∈ (univ : Finset (NonRoot m))) => pow_pos (p3 v) 2
  have q4 : 0 < ((Zg g / s) ^ Fintype.card (Edge m))⁻¹ := by positivity
  refine ⟨hZ, mul_pos (mul_pos (mul_pos q1 q2) q3) q4, ?_⟩
  have e : Real.log (pref g p) = ∑ e, Real.log (Real.sinc (g * nrm (zv p e)))
      + ∑ e, Real.log (Real.sinc (g * nrm (zv' p e)))
      + 2 * ∑ v, Real.log (Real.sinc (g * nrm (tv p v)))
      - Fintype.card (Edge m) * Real.log (Zg g / s) := by
    unfold pref
    rw [← hs, Real.log_mul (mul_pos (mul_pos q1 q2) q3).ne' q4.ne', Real.log_mul (mul_pos q1 q2).ne' q3.ne',
      Real.log_mul q1.ne' q2.ne', Real.log_prod fun e _ => (p1 e).ne',
      Real.log_prod fun e _ => (p2 e).ne', Real.log_prod fun v _ => (pow_pos (p3 v) 2).ne',
      Real.log_inv, Real.log_pow]
    simp only [Real.log_pow, ← mul_sum]
    push_cast; ring
  have l1 := sum_log_le (g := g) (zv p) hz
  have l2 := sum_log_le (g := g) (zv' p) hz'
  have l3 := sum_log_le (g := g) (tv p) ht
  have l4 : |(Fintype.card (Edge m) : ℝ) * Real.log (Zg g / s)|
      ≤ Fintype.card (Edge m) * (2 * (K * g ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have := abs_log_le (hr.trans hKg)
    gcongr; linarith
  -- fourth powers of the coordinates are among those of `Q4`
  have injE : Function.Injective fun q : Chord m × Fin 3 => ((q.1 : Edge m), q.2) := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  have injV : Function.Injective fun q : NonRoot m × Fin 3 => ((q.1 : Vx m), q.2) := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  have s1 : ∑ q : Chord m × Fin 3, zv p q.1 q.2 ^ 4 ≤ ∑ a : Edge m × Fin 3, z1 a.1 a.2 p ^ 4 := by
    refine le_trans (le_of_eq ?_) (sum_inj_le injE
      (G := fun a : Edge m × Fin 3 => z1 a.1 a.2 p ^ 4) fun _ => four_nonneg _)
    exact sum_congr rfl fun i _ => by rw [z1_chord]; rfl
  have s2 : ∑ q : Chord m × Fin 3, zv' p q.1 q.2 ^ 4 ≤ ∑ a : Edge m × Fin 3, z2 a.1 a.2 p ^ 4 := by
    refine le_trans (le_of_eq ?_) (sum_inj_le injE
      (G := fun a : Edge m × Fin 3 => z2 a.1 a.2 p ^ 4) fun _ => four_nonneg _)
    exact sum_congr rfl fun i _ => by rw [z2_chord]; rfl
  have s3 : ∑ q : NonRoot m × Fin 3, tv p q.1 q.2 ^ 4 ≤ ∑ a : Vx m × Fin 3, tt a.1 a.2 p ^ 4 := by
    refine le_trans (le_of_eq ?_) (sum_inj_le injV
      (G := fun a : Vx m × Fin 3 => tt a.1 a.2 p ^ 4) fun _ => four_nonneg _)
    exact sum_congr rfl fun i _ => by rw [tt_nonroot]; rfl
  have b1 : 0 ≤ ∑ a : Edge m × Fin 3, z1 a.1 a.2 p ^ 4 := sum_nonneg fun _ _ => four_nonneg _
  have b2 : 0 ≤ ∑ a : Edge m × Fin 3, z2 a.1 a.2 p ^ 4 := sum_nonneg fun _ _ => four_nonneg _
  have hc : (Fintype.card (Chord m) : ℝ) + Fintype.card (NonRoot m) = Fintype.card (Edge m) := by
    exact_mod_cast card_chord (m := m)
  have hc1 : (0 : ℝ) ≤ Fintype.card (Chord m) := Nat.cast_nonneg _
  have hc2 : (0 : ℝ) ≤ Fintype.card (NonRoot m) := Nat.cast_nonneg _
  have hg2 : 0 ≤ g ^ 2 := by positivity
  have tot : 4 * g ^ 2 * (3 * Fintype.card (Chord m) + ∑ q : Chord m × Fin 3, zv p q.1 q.2 ^ 4)
      + 4 * g ^ 2 * (3 * Fintype.card (Chord m) + ∑ q : Chord m × Fin 3, zv' p q.1 q.2 ^ 4)
      + 2 * (4 * g ^ 2 * (3 * Fintype.card (NonRoot m) + ∑ q : NonRoot m × Fin 3, tv p q.1 q.2 ^ 4))
      + Fintype.card (Edge m) * (2 * (K * g ^ 2))
      ≤ g ^ 2 * ((48 + 2 * K) * Fintype.card (Edge m) + 8 * Q4 p) := by
    rw [Q4_eq, ← hc]
    have : 12 * (Fintype.card (Chord m) : ℝ) + 4 * ∑ q : Chord m × Fin 3, zv p q.1 q.2 ^ 4
        + (12 * Fintype.card (Chord m) + 4 * ∑ q : Chord m × Fin 3, zv' p q.1 q.2 ^ 4)
        + (24 * Fintype.card (NonRoot m) + 8 * ∑ q : NonRoot m × Fin 3, tv p q.1 q.2 ^ 4)
        ≤ 48 * (Fintype.card (Chord m) + Fintype.card (NonRoot m))
          + 8 * ((∑ a : Edge m × Fin 3, z1 a.1 a.2 p ^ 4)
          + ((∑ a : Edge m × Fin 3, z2 a.1 a.2 p ^ 4) + ∑ a : Vx m × Fin 3, tt a.1 a.2 p ^ 4)) := by
      linarith
    have := mul_le_mul_of_nonneg_left this hg2
    linarith
  rw [e]
  refine le_trans ?_ tot
  rw [abs_le] at l1 l2 l3 l4 ⊢
  constructor <;> linarith [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, l4.1, l4.2]

/-- Exact factorization of the Wilson kernel. -/
theorem WW_factor {g : ℝ} (hg : 0 < g) {p : Om m} (hZ : 0 < Zg g) (hp : 0 < pref g p) :
    WW m g p = GR m p * Real.exp (g * PP p + RR g p) := by
  rw [WW_eq hg hZ.ne', GR]
  have : g * PP p + RR g p = Real.log (pref g p)
      + (-action g p - (-(nxi p) / 2 - (nF1 p + nF2 p) / 4)) := by unfold RR; ring
  have h2 := Real.exp_add (-(nxi p) / 2 - (nF1 p + nF2 p) / 4)
    (-action g p - (-(nxi p) / 2 - (nF1 p + nF2 p) / 4))
  rw [add_sub_cancel] at h2
  rw [this, Real.exp_add, Real.exp_log hp, h2]
  ring

/-- **Uniform comparison of the exact Wilson joint kernel with the Gaussian one, on the cutoff set.**

For all cutoffs `K, H` there are `C` and `m₀`, independent of `m` and `β`, such that for `m ≥ m₀`
and `β ≥ m¹⁰` the operator with joint kernel `1_D |W - G|` has norm at most
`(C m⁴/√β + C exp(-m^{7/4} log m / 8)) ‖G‖`. There is no hypothesis on the remainder. -/
theorem wilson_comparison {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
      opN (volume : Measure (XX m)) (volume : Measure (TT m))
        (fun p => (Dcut m K H).indicator
          (fun p => ENNReal.ofReal |WW m (√β)⁻¹ p - GR m p|) p)
        ≤ ENNReal.ofReal (C * m ^ 4 / √β
            + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)))
          * opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) := by
  obtain ⟨K₀, hK₀, hZ⟩ := Zg_bound
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 + K + H := ⟨_, rfl⟩
  have hB : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨C, m₀, hC, main⟩ := cube_comparison hK hH (C₁ := 14408 + 3 * (48 + 2 * K₀)) (by positivity)
  refine ⟨C, max m₀ (max (34 * B) (max 1 (2 * K₀))), hC, ?_⟩
  intro m hm β hβ
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm' := (le_max_right _ _).trans hm
  have hmB : 34 * B ≤ m := (le_max_left _ _).trans hm'
  have hm'' := (le_max_right _ _).trans hm'
  have hm1 : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm''
  have hmK : 2 * K₀ ≤ m := (le_max_right _ _).trans hm''
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < m := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hsβ : 0 < √β := Real.sqrt_pos.2 hβ0
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = (√β)⁻¹ := ⟨_, rfl⟩
  have hg : 0 < g := hgdef ▸ inv_pos.2 hsβ
  have hg2 : g ^ 2 = 1 / β := by rw [hgdef, inv_pow, Real.sq_sqrt hβ0.le, one_div]
  have hgm : g * (m : ℝ) ^ 5 ≤ 1 := by
    rw [hgdef, inv_mul_le_iff₀ hsβ, mul_one]
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]; exact hβ
  have hgm3 : g * (m : ℝ) ^ 3 ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by norm_num)) hg.le) hgm
  have hgm1 : g * m ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hm1 (by norm_num)) hg.le) hgm
  have hg1 : g ≤ 1 := (le_mul_of_one_le_right hg.le hm1).trans hgm1
  have hKg : K₀ * g ^ 2 ≤ 1 / 2 := by
    have h1 : K₀ * g ≤ 1 / 2 := by nlinarith
    calc K₀ * g ^ 2 = K₀ * g * g := by ring
      _ ≤ K₀ * g * 1 := by gcongr
      _ ≤ _ := by linarith
  -- size of all the coordinates on the cutoff set
  have size : ∀ p ∈ Dcut m K H, ∀ a : Fin 3 → ℝ, (∀ c, ∃ i : JJ m, a c ^ 2 = quart i p ^ 2) →
      g * nrm a ≤ 1 / 2 := by
    intro p hp a ha
    have hV : ((m : ℝ) + 1) ^ 3 ≤ 8 * m ^ 3 := by
      calc ((m : ℝ) + 1) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    have k : ∀ L : ℝ, 0 ≤ L → L ≤ B → L ^ 2 * ((m : ℝ) + 1) ^ 3 ≤ 8 * B ^ 2 * m ^ 3 := by
      intro L h0 h1
      calc _ ≤ B ^ 2 * (8 * (m : ℝ) ^ 3) := by gcongr
        _ = _ := by ring
    have h1 := hp.1.trans (k K hK (by linarith))
    have h2 := hp.2.1.trans (k K hK (by linarith))
    have h3 := hp.2.2.trans (k H hH (by linarith))
    have hq : ∀ c, a c ^ 2 ≤ 96 * B ^ 2 * (m : ℝ) ^ 4 := by
      intro c
      obtain ⟨i, hi⟩ := ha c
      rw [hi]
      calc quart i p ^ 2 ≤ 4 * m * (nF1 p + nF2 p + nxi p) := quart_max i p
        _ ≤ 4 * m * (8 * B ^ 2 * m ^ 3 + 8 * B ^ 2 * m ^ 3 + 8 * B ^ 2 * m ^ 3) := by gcongr
        _ = _ := by ring
    have hn : nrm a ≤ 17 * B * (m : ℝ) ^ 2 := by
      refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans' (le_abs_self _)
      rw [nrm_sq]
      have : 0 ≤ B ^ 2 * (m : ℝ) ^ 4 := by positivity
      calc _ ≤ 288 * (B ^ 2 * (m : ℝ) ^ 4) := by linarith [hq 0, hq 1, hq 2]
        _ ≤ 289 * (B ^ 2 * (m : ℝ) ^ 4) := by linarith
        _ = _ := by ring
    have h34 : 17 * B * (m : ℝ) ^ 2 ≤ m ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_right hmB (sq_nonneg (m : ℝ))
      linarith [show (m : ℝ) * m ^ 2 = m ^ 3 by ring]
    calc g * nrm a ≤ g * (m ^ 3 / 2) := by gcongr; exact hn.trans h34
      _ = g * m ^ 3 / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  have good : ∀ p ∈ Dcut m K H, 0 < Zg g ∧ 0 < pref g p ∧
      |RR g p| ≤ (14408 + 3 * (48 + 2 * K₀)) / β * UU p := by
    intro p hp
    have sq1 : ∀ a : Fin 3 → ℝ, (∀ c, ∃ i : JJ m, a c ^ 2 = quart i p ^ 2) →
        4 * (g * nrm a) ^ 2 ≤ 1 := by
      intro a ha
      have h1 := size p hp a ha
      have h0 : 0 ≤ g * nrm a := mul_nonneg hg.le (nrm_nonneg a)
      nlinarith
    have hs : ∀ i, sgn i ^ 2 = 1 := by intro i; fin_cases i <;> simp [sgn]
    have hw : ∀ w i, g * nrm (wd p w i) ≤ 1 := by
      intro w i
      refine (size p hp _ fun c => ?_).trans (by norm_num)
      rcases w with e | f | f
      · fin_cases i
        · exact ⟨Sum.inr (Sum.inr (src e, c)), by simp [wd, word, quart]⟩
        · exact ⟨Sum.inr (Sum.inl (e, c)), by simp [wd, word, quart]⟩
        · exact ⟨Sum.inr (Sum.inr (tgt e, c)), by simp [wd, word, quart]⟩
        · exact ⟨Sum.inl (e, c), by simp [wd, word, quart]⟩
      · exact ⟨Sum.inl (fedge f i, c), by simp [wd, word, quart, mul_pow, hs]⟩
      · exact ⟨Sum.inr (Sum.inl (fedge f i, c)), by simp [wd, word, quart, mul_pow, hs]⟩
    obtain ⟨hZ0, hp0, hl⟩ := log_pref_le hK₀ hg (hZ g hg) hKg p
      (fun e => sq1 _ fun c => ⟨Sum.inl (e.1, c), by simp only [quart, z1_chord]; rfl⟩)
      (fun e => sq1 _ fun c => ⟨Sum.inr (Sum.inl (e.1, c)), by simp only [quart, z2_chord]; rfl⟩)
      (fun v => sq1 _ fun c => ⟨Sum.inr (Sum.inr (v.1, c)), by simp only [quart, tt_nonroot]; rfl⟩)
    refine ⟨hZ0, hp0, ?_⟩
    have ha := action_estimate hg p hw
    have hE : (Fintype.card (Edge m) : ℝ) ≤ 3 * ((m : ℝ) + 1) ^ 3 := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith [sq_nonneg ((m : ℝ) + 1)]
    have hQ : 0 ≤ Q4 p := sum_nonneg fun _ _ => four_nonneg _
    have hV0 : 0 ≤ ((m : ℝ) + 1) ^ 3 := by positivity
    have hU : UU p = ((m : ℝ) + 1) ^ 3 + Q4 p := rfl
    have t1 : |RR g p| ≤ g ^ 2 * ((48 + 2 * K₀) * Fintype.card (Edge m) + 8 * Q4 p)
        + 14400 * g ^ 2 * Q4 p := by
      unfold RR
      exact (abs_sub _ _).trans (add_le_add hl ha)
    refine t1.trans ?_
    have t2 : (48 + 2 * K₀) * (Fintype.card (Edge m) : ℝ) ≤ (48 + 2 * K₀) * (3 * ((m : ℝ) + 1) ^ 3) := by
      gcongr
    have t3 : 0 ≤ (48 + 2 * K₀) * Q4 p := by positivity
    rw [hU]
    calc _ = g ^ 2 * ((48 + 2 * K₀) * Fintype.card (Edge m) + 14408 * Q4 p) := by ring
      _ ≤ g ^ 2 * ((14408 + 3 * (48 + 2 * K₀)) * (((m : ℝ) + 1) ^ 3 + Q4 p)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = _ := by rw [hg2]; ring
  refine le_trans (opN_mono fun p => ?_) (main m hm₀ β hβ (RR g) fun p hp => (good p hp).2.2)
  by_cases hp : p ∈ Dcut m K H
  swap
  · simp [hp]
  rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, ← hgdef, Gm_eq_GR,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨hZ0, hp0, -⟩ := good p hp
  have hG : 0 ≤ GR m p := by unfold GR; positivity
  rw [WW_factor hg hZ0 hp0, show PP p / √β = g * PP p by rw [hgdef]; field_simp]
  rw [show GR m p * Real.exp (g * PP p + RR g p) - GR m p
    = (Real.exp (g * PP p + RR g p) - 1) * GR m p by ring, abs_mul, abs_of_nonneg hG]

end P4
