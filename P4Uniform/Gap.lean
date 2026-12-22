import P4Uniform.Invariant

/-!
# The two top levels, by min-max

`top` and `sec` are the first two min-max values of a quadratic form on a space of functions. For a
compact positive operator they are its two largest eigenvalues; that identification is not proved here.
The values of the Wilson transfer on gauge-invariant functions are compared with those of the Gaussian
operator on functions invariant under conjugation.
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4

set_option linter.unusedSectionVars false

variable {m : ℕ}

/-! ### Min-max values -/

/-- Data of a quadratic form: the admissible functions, their squared norm, inner product and form. -/
structure QF (A : Type*) where
  adm : A → Prop
  nsq : A → ℝ≥0∞
  inn : A → A → ℝ
  q : A → ℝ

/-- Upper bounds `c ≥ 0` of the form on the unit ball, orthogonally to `ω`. -/
def QF.Bd {A : Type*} (S : QF A) (ω : A) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f, S.adm f → S.nsq f ≤ 1 → S.inn f ω = 0 → S.q f ≤ c

/-- First level: the least upper bound of the form on the unit ball. -/
noncomputable def QF.top {A : Type*} (S : QF A) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ f, S.adm f → S.nsq f ≤ 1 → S.q f ≤ c}

/-- Second level: `min` over one constraint `ω` of the least upper bound orthogonally to `ω`. -/
noncomputable def QF.sec {A : Type*} (S : QF A) : ℝ :=
  sInf {c | ∃ ω, S.adm ω ∧ S.nsq ω < ⊤ ∧ S.Bd ω c}

/-- The Gaussian form on the functions invariant under conjugation. -/
noncomputable def QG (m : ℕ) : QF (XX m → ℝ) where
  adm F := Measurable F ∧ Inv F
  nsq F := ∫⁻ z, ENNReal.ofReal |F z| ^ 2
  inn F H := ∫ z, F z * H z
  q F := ∫ p : Om m, F p.1 * GR m p * F p.2.1

/-- The form `⟨φ, M D M φ⟩` of the Wilson transfer on gauge-invariant functions, `g = β^{-1/2}`. -/
noncomputable def QW (m : ℕ) (ν : Measure SU2) (g : ℝ) : QF ((Edge m → SU2) → ℝ) where
  adm φ := Measurable φ ∧ ∀ h U, φ (act h U) = φ U
  nsq φ := ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m)
  inn φ ψ := ∫ U, φ U * ψ U ∂hp ν (Edge m)
  q φ := ∫ x, φ x.1 * (ker (kS g) (wS g) x.1 x.2).toReal * φ x.2 ∂(hp ν (Edge m)).prod (hp ν (Edge m))

/-- Two forms related by a map of functions have close levels. -/
theorem level_le {A B : Type*} {S : QF A} {T : QF B} {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∃ c, 0 ≤ c ∧ ∀ f, T.adm f → T.nsq f ≤ 1 → T.q f ≤ c)
    (R : B → A → Prop)
    (h1 : ∀ f, S.adm f → S.nsq f ≤ 1 → ∃ h, R h f ∧ T.adm h ∧ T.nsq h ≤ 1 ∧ S.q f ≤ T.q h + δ)
    (h2 : ∀ ω, T.adm ω → T.nsq ω < ⊤ → ∃ ω', S.adm ω' ∧ S.nsq ω' < ⊤ ∧
      ∀ h f, R h f → T.adm h → S.adm f → T.nsq h ≤ 1 → S.nsq f ≤ 1 → S.inn f ω' = 0 → T.inn h ω = 0)
    (hz : ∃ ω, T.adm ω ∧ T.nsq ω < ⊤) :
    S.top ≤ T.top + δ ∧ S.sec ≤ T.sec + δ := by
  constructor
  · rw [← sub_le_iff_le_add]
    refine le_csInf hT fun c hc => ?_
    rw [sub_le_iff_le_add]
    refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨by linarith [hc.1], fun f hf hn => ?_⟩
    obtain ⟨h, _, a, b, e⟩ := h1 f hf hn
    linarith [hc.2 h a b]
  · rw [← sub_le_iff_le_add]
    have ne : {c | ∃ ω, T.adm ω ∧ T.nsq ω < ⊤ ∧ T.Bd ω c}.Nonempty := by
      obtain ⟨c, h0, hc⟩ := hT
      obtain ⟨ω, a, b⟩ := hz
      exact ⟨c, ω, a, b, h0, fun f hf hn _ => hc f hf hn⟩
    refine le_csInf ne fun c hc => ?_
    obtain ⟨ω, a, b, c0, hc⟩ := hc
    obtain ⟨ω', a', b', ho⟩ := h2 ω a b
    rw [sub_le_iff_le_add]
    refine csInf_le ⟨0, fun _ h => by obtain ⟨_, _, _, h, _⟩ := h; exact h⟩
      ⟨ω', a', b', by linarith, fun f hf hn hfo => ?_⟩
    obtain ⟨h, r, a, b, e⟩ := h1 f hf hn
    linarith [hc h a b (ho h f r a hf b hn hfo)]

/-! ### Inner products in the chart -/

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem prod_dg {g : ℝ} (hg : 0 < g) (z : XX m) :
    (∏ e : Chord m, dg g fun c => z (e, c))
      = ENNReal.ofReal ((∏ e : Chord m, hdR g fun c => z (e, c)) * ∏ e : Chord m, hdR g fun c => z (e, c)) := by
  rw [← prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun e _ =>
    mul_nonneg (hdR_nonneg hg _) (hdR_nonneg hg _)]
  refine prod_congr rfl fun e _ => ?_
  rw [← hd_sq hg, ENNReal.ofReal_mul (hdR_nonneg hg _)]
  have : ∀ x, hd g x = ENNReal.ofReal (hdR g x) := fun x => by
    unfold hd hdR; split_ifs <;> simp
  rw [this]

theorem lint_mul {g : ℝ} (hg : 0 < g) {φ ω : (Edge m → SU2) → ℝ} (hφ : Measurable φ)
    (hω : Measurable ω) (hφi : ∀ h U, φ (act h U) = φ U) (hωi : ∀ h U, ω (act h U) = ω U) :
    ∫⁻ U, ENNReal.ofReal (φ U * ω U) ∂hp ν (Edge m)
      = ∫⁻ z, ENNReal.ofReal (hatR g φ z * hatR g ω z) := by
  haveI := haar_right ν
  have hm : Measurable fun U => ENNReal.ofReal (φ U * ω U) := by fun_prop
  rw [lintegral_tree_inv ν (H := fun U => ENNReal.ofReal (φ U * ω U)) hm fun h U => by rw [hφi, hωi],
    haar_pi_chart ν hg (F := fun P => ENNReal.ofReal (φ (ext P) * ω (ext P))) (hm.comp measurable_ext)]
  refine lintegral_congr fun z => ?_
  rw [prod_dg hg, ← ENNReal.ofReal_mul (mul_self_nonneg _)]
  congr 1
  unfold hatR; ring

/-- `hatR` preserves inner products. -/
theorem inner_hatR {g : ℝ} (hg : 0 < g) {φ ω : (Edge m → SU2) → ℝ} (hφ : Measurable φ)
    (hω : Measurable ω) (hφi : ∀ h U, φ (act h U) = φ U) (hωi : ∀ h U, ω (act h U) = ω U) :
    ∫ U, φ U * ω U ∂hp ν (Edge m) = ∫ z, hatR g φ z * hatR g ω z := by
  have a := lint_mul ν hg hφ hω hφi hωi
  have b := lint_mul ν hg (φ := fun U => -φ U) hφ.neg hω (fun h U => by rw [hφi]) hωi
  have c := lint_mul ν hg (φ := fun U => |φ U|) (ω := fun U => |ω U|) (by fun_prop) (by fun_prop)
    (fun h U => by rw [hφi]) (fun h U => by rw [hωi])
  have m1 : Measurable fun U => φ U * ω U := hφ.mul hω
  have m2 : Measurable fun z => hatR g φ z * hatR g ω z :=
    (measurable_hatR g hφ).mul (measurable_hatR g hω)
  simp only [hatR_abs hg, ← abs_mul, ← Real.enorm_eq_ofReal_abs] at c
  simp only [hatR_neg, neg_mul] at b
  by_cases hi : Integrable (fun U => φ U * ω U) (hp ν (Edge m))
  · have hi2 : Integrable fun z => hatR g φ z * hatR g ω z :=
      ⟨m2.aestronglyMeasurable, by rw [HasFiniteIntegral, ← c]; exact hi.2⟩
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi2, a, b]
  · have hi2 : ¬ Integrable fun z => hatR g φ z * hatR g ω z := fun h => hi
      ⟨m1.aestronglyMeasurable, by rw [HasFiniteIntegral, c]; exact h.2⟩
    rw [integral_undef hi, integral_undef hi2]

theorem nsq_hatR {g : ℝ} (hg : 0 < g) {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ)
    (hφi : ∀ h U, φ (act h U) = φ U) :
    ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) = ∫⁻ z, ENNReal.ofReal |hatR g φ z| ^ 2 := by
  rw [hat_isometry ν hg (φ := fun U => ENNReal.ofReal |φ U|) (by fun_prop) fun h U => by rw [hφi]]
  simp only [hat_ofReal hg, hatR_abs hg]

theorem hatR_zero (g : ℝ) (φ : (Edge m → SU2) → ℝ) {z : XX m} (hz : z ∉ chX m g) : hatR g φ z = 0 := by
  obtain ⟨e, he⟩ : ∃ e : Chord m, ¬ nrm (g • fun c => z (e, c)) < Real.pi := by
    by_contra hc; exact hz fun e => by_contra fun he => hc ⟨e, he⟩
  unfold hatR
  rw [prod_eq_zero (mem_univ e) (if_neg he), zero_mul]

theorem chX_adv (g : ℝ) (a : SU2) (z : XX m) : adv a z ∈ chX m g ↔ z ∈ chX m g := by
  refine forall_congr' fun e => ?_
  change nrm (g • Ad a fun c => z (e, c)) < _ ↔ _
  rw [← Ad_smul, nrm_Ad]

/-- A lift of the restriction to the chart. -/
theorem lift_chart {g : ℝ} (hg : 0 < g) {F : XX m → ℝ} (hF : Measurable F) (hFi : Inv F) :
    ∃ φ : (Edge m → SU2) → ℝ, Measurable φ ∧ (∀ h U, φ (act h U) = φ U) ∧
      hatR g φ = (chX m g).indicator F :=
  hatR_surj hg (hF.indicator (measurableSet_chX g))
    (fun a z => by
      by_cases h : z ∈ chX m g
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((chX_adv g a z).2 h), hFi]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((chX_adv g a z).1 h')])
    (fun z hz => Set.indicator_of_notMem hz F)

theorem nsq_indicator_le (g : ℝ) (F : XX m → ℝ) :
    ∫⁻ z, ENNReal.ofReal |(chX m g).indicator F z| ^ 2 ≤ ∫⁻ z, ENNReal.ofReal |F z| ^ 2 := by
  refine lintegral_mono fun z => ?_
  by_cases h : z ∈ chX m g
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; simp

theorem GR_nonneg (p : Om m) : 0 ≤ GR m p := by unfold GR; positivity

theorem Gm_toReal (p : Om m) : (Gm m p).toReal = GR m p := by
  rw [Gm_eq_GR, ENNReal.toReal_ofReal (GR_nonneg p)]

theorem integrable_G (hmN : 1 ≤ m) {F H : XX m → ℝ} (hF : Measurable F) (hH : Measurable H)
    (hF2 : ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1) (hH2 : ∫⁻ z, ENNReal.ofReal |H z| ^ 2 ≤ 1) :
    Integrable (fun p : Om m => F p.1 * GR m p * H p.2.1) := by
  have t1 : Test volume fun z => ENNReal.ofReal |F z| := ⟨by fun_prop, hF2⟩
  have t2 : Test volume fun z => ENNReal.ofReal |H z| := ⟨by fun_prop, hH2⟩
  have := integrable_of_triple (μ := (volume : Measure (Om m))) (a := fun p : Om m => F p.1)
    (b := fun p : Om m => H p.2.1) (k := Gm m) (by fun_prop) (by fun_prop) measurable_Gm
    (fun p => by rw [Gm_eq_GR]; simp)
    (lt_of_le_of_lt (form_le_opN (Gm m) t1 t2) (opN_Gm_lt_top hmN))
  simpa only [Gm_toReal] using this

/-- The Wilson form of a lift against the Gaussian form of the function itself. -/
theorem forms_close (hmN : 1 ≤ m) {g : ℝ} (hg : 0 < g) {F : XX m → ℝ} (hF : Measurable F)
    (hF2 : ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1) {φ : (Edge m → SU2) → ℝ} (hφ : Measurable φ)
    (hφi : ∀ h U, φ (act h U) = φ U) (he : hatR g φ = (chX m g).indicator F) :
    ‖(QW m ν g).q φ - (QG m).q F‖ₑ ≤ opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal |(WK m g p).toReal - GR m p|) := by
  have hφ2 : ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1 := by
    rw [nsq_hatR ν hg hφ hφi, he]; exact (nsq_indicator_le g F).trans hF2
  obtain ⟨-, hi, e⟩ := transfer_real ν hg hφ hφ hφi hφi hφ2 hφ2
  have hW : ∀ p : Om m, hatR g φ p.1 * (WK m g p).toReal * hatR g φ p.2.1
      = F p.1 * (WK m g p).toReal * F p.2.1 := by
    intro p
    by_cases hp : p ∈ chart m g
    · have c1 : p.1 ∈ chX m g := hp.1
      have c2 : p.2.1 ∈ chX m g := hp.2.1
      rw [he, Set.indicator_of_mem c1, Set.indicator_of_mem c2]
    · have : WK m g p = 0 := Set.indicator_of_notMem hp _
      rw [this]; simp
  simp only [hW] at hi e
  have t1 : Test volume fun z => ENNReal.ofReal |F z| := ⟨by fun_prop, hF2⟩
  have hi2 := integrable_G hmN hF hF hF2 hF2
  change ‖(∫ x, _ ∂_) - ∫ p, _‖ₑ ≤ _
  rw [e, ← integral_sub hi hi2]
  have e2 : ∀ p : Om m, F p.1 * (WK m g p).toReal * F p.2.1 - F p.1 * GR m p * F p.2.1
      = F p.1 * ((WK m g p).toReal - GR m p) * F p.2.1 := fun p => by ring
  simp only [e2]
  exact abs_integral_le_opN (h := fun p : Om m => (WK m g p).toReal - GR m p) t1 t1

/-! ### The first Gaussian level is the norm -/

/-- `Λ` as a real number. -/
noncomputable def Lam (m : ℕ) : ℝ :=
  (opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m)).toReal

theorem Lam_pos (hmN : 1 ≤ m) : 0 < Lam m :=
  ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (gauss_lower m)))
    (opN_Gm_lt_top hmN).ne

theorem ofReal_Lam (hmN : 1 ≤ m) : ENNReal.ofReal (Lam m)
    = opN (volume : Measure (XX m)) (volume : Measure (TT m)) (Gm m) :=
  ENNReal.ofReal_toReal (opN_Gm_lt_top hmN).ne

theorem QG_le_Lam (hmN : 1 ≤ m) {F : XX m → ℝ} (hF : Measurable F)
    (hF2 : ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1) : (QG m).q F ≤ Lam m := by
  have t1 : Test volume fun z => ENNReal.ofReal |F z| := ⟨by fun_prop, hF2⟩
  have h := abs_integral_le_opN (μ := (volume : Measure (XX m))) (ν := (volume : Measure (TT m)))
    (h := GR m) t1 t1
  simp only [abs_of_nonneg (GR_nonneg _), ← Gm_eq_GR] at h
  rw [← ofReal_Lam hmN, Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_le_ofReal_iff (Lam_pos hmN).le] at h
  exact (le_abs_self _).trans h

/-- Homogeneity of a quadratic bound. -/
theorem QG_scale {c s : ℝ} (hs : 0 < s)
    (hc : ∀ f, (QG m).adm f → (QG m).nsq f ≤ 1 → (QG m).q f ≤ c) {u : XX m → ℝ} (hu : Measurable u)
    (hui : Inv u) (hn : ∫⁻ z, ENNReal.ofReal |u z| ^ 2 ≤ ENNReal.ofReal s) :
    (QG m).q u ≤ c * s := by
  have hs' := Real.sqrt_pos.2 hs
  have h := hc (fun z => (√s)⁻¹ * u z) ⟨hu.const_mul _, fun a z => by simp only [hui a z]⟩ (by
    have e : ∀ z, ENNReal.ofReal |(√s)⁻¹ * u z| ^ 2 = ENNReal.ofReal s⁻¹ * ENNReal.ofReal |u z| ^ 2 := by
      intro z
      rw [abs_mul, abs_of_pos (inv_pos.2 hs'), ENNReal.ofReal_mul (by positivity), mul_pow,
        ← ENNReal.ofReal_pow (by positivity), inv_pow, Real.sq_sqrt hs.le]
    change ∫⁻ z, ENNReal.ofReal |(√s)⁻¹ * u z| ^ 2 ≤ 1
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal s := by gcongr
      _ = 1 := by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one])
  have e : (QG m).q (fun z => (√s)⁻¹ * u z) = s⁻¹ * (QG m).q u := by
    change ∫ p : Om m, (√s)⁻¹ * u p.1 * GR m p * ((√s)⁻¹ * u p.2.1) = s⁻¹ * ∫ p : Om m, u p.1 * GR m p * u p.2.1
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have : (√s)⁻¹ * (√s)⁻¹ = s⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hs.le]
    dsimp only
    rw [← this]; ring
  rw [e, inv_mul_le_iff₀ hs] at h
  linarith

/-- The Gaussian kernel is symmetric, after `(z, z', t) ↦ (z', z, -t)`. -/
theorem GR_symm (z z' : XX m) (t : TT m) : GR m (z', z, -t) = GR m (z, z', t) := by
  have a1 : ∀ e c, z1 e c ((z', z, -t) : Om m) = z2 e c ((z, z', t) : Om m) := fun e c => rfl
  have a2 : ∀ e c, z2 e c ((z', z, -t) : Om m) = z1 e c ((z, z', t) : Om m) := fun e c => rfl
  have a3 : ∀ v c, tt v c ((z', z, -t) : Om m) = -tt v c ((z, z', t) : Om m) := by
    intro v c; simp [tt]
  have h1 : nxi ((z', z, -t) : Om m) = nxi ((z, z', t) : Om m) := by
    unfold nxi
    refine sum_congr rfl fun a _ => ?_
    rw [xi_eq, xi_eq, a1, a2, a3, a3]; ring
  have h2 : nF1 ((z', z, -t) : Om m) = nF2 ((z, z', t) : Om m) := by
    unfold nF1 nF2; refine sum_congr rfl fun a _ => ?_
    rw [F1_eq, F2_eq]; rfl
  have h3 : nF2 ((z', z, -t) : Om m) = nF1 ((z, z', t) : Om m) := by
    unfold nF1 nF2; refine sum_congr rfl fun a _ => ?_
    rw [F1_eq, F2_eq]; rfl
  unfold GR
  rw [h1, h2, h3, add_comm (nF2 _)]

theorem QG_symm (F H : XX m → ℝ) :
    ∫ p : Om m, F p.1 * GR m p * H p.2.1 = ∫ p : Om m, H p.1 * GR m p * F p.2.1 := by
  have mp : MeasurePreserving (fun p : Om m => ((p.2.1, p.1, -p.2.2) : Om m)) := by
    have s1 : MeasurePreserving (fun p : Om m => (((p.1, p.2.1), p.2.2) : (XX m × XX m) × TT m)) :=
      (measurePreserving_prodAssoc (volume : Measure (XX m)) (volume : Measure (XX m))
        (volume : Measure (TT m))).symm
    have s2 : MeasurePreserving (fun q : (XX m × XX m) × TT m => ((q.1.swap, -q.2) : (XX m × XX m) × TT m)) :=
      (Measure.measurePreserving_swap (μ := (volume : Measure (XX m))) (ν := (volume : Measure (XX m)))).prod
        (Measure.measurePreserving_neg (volume : Measure (TT m)))
    exact (measurePreserving_prodAssoc (volume : Measure (XX m)) (volume : Measure (XX m))
        (volume : Measure (TT m))).comp (s2.comp s1)
  have me : MeasurableEmbedding (fun p : Om m => ((p.2.1, p.1, -p.2.2) : Om m)) :=
    (MeasurableEquiv.mk ⟨fun p : Om m => ((p.2.1, p.1, -p.2.2) : Om m), fun p => (p.2.1, p.1, -p.2.2),
      fun p => by simp, fun p => by simp⟩ mp.measurable mp.measurable).measurableEmbedding
  rw [← mp.integral_comp me]
  refine integral_congr_ae (.of_forall fun p => ?_)
  obtain ⟨z, z', t⟩ := p
  dsimp only
  rw [GR_symm]; ring

/-- A quadratic bound on invariants gives the bilinear bound. -/
theorem bilinear_le (hmN : 1 ≤ m) {c : ℝ}
    (h0 : 0 ≤ c) (hc : ∀ f, (QG m).adm f → (QG m).nsq f ≤ 1 → (QG m).q f ≤ c) {F H : XX m → ℝ}
    (hF : Measurable F) (hH : Measurable H) (hFi : Inv F) (hHi : Inv H)
    (hF2 : ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1) (hH2 : ∫⁻ z, ENNReal.ofReal |H z| ^ 2 ≤ 1) :
    ∫ p : Om m, F p.1 * GR m p * H p.2.1 ≤ c := by
  obtain ⟨u, hu⟩ : ∃ u : XX m → ℝ, u = fun z => (F z + H z) / 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : XX m → ℝ, v = fun z => (F z - H z) / 2 := ⟨_, rfl⟩
  have mu : Measurable u := by rw [hu]; fun_prop
  have mv : Measurable v := by rw [hv]; fun_prop
  have sq : ∀ x : ℝ, ENNReal.ofReal |x| ^ 2 = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
  have hsum : (∫⁻ z, ENNReal.ofReal |u z| ^ 2) + (∫⁻ z, ENNReal.ofReal |v z| ^ 2) ≤ 1 := by
    rw [← lintegral_add_left (by fun_prop)]
    have e : ∀ z, ENNReal.ofReal |u z| ^ 2 + ENNReal.ofReal |v z| ^ 2
        = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal |F z| ^ 2 + ENNReal.ofReal |H z| ^ 2) := by
      intro z
      rw [sq, sq, sq, sq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num), hu, hv]
      congr 1; ring
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
    calc _ ≤ ENNReal.ofReal (1 / 2) * (1 + 1) := by gcongr
      _ = 1 := by
        rw [show (1 + 1 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
  have nu : ∫⁻ z, ENNReal.ofReal |u z| ^ 2 ≤ 1 := le_self_add.trans hsum
  have nv : ∫⁻ z, ENNReal.ofReal |v z| ^ 2 ≤ 1 := le_add_self.trans hsum
  have nv' : ∫⁻ z, ENNReal.ofReal |(|v z|)| ^ 2 ≤ 1 := by simpa only [abs_abs] using nv
  have pol : ∫ p : Om m, F p.1 * GR m p * H p.2.1 = (QG m).q u - (QG m).q v := by
    have i1 := integrable_G hmN hF hH hF2 hH2
    have i2 := integrable_G hmN hH hF hH2 hF2
    have e1 : (QG m).q u - (QG m).q v
        = ∫ p : Om m, (1 / 2 * (F p.1 * GR m p * H p.2.1) + 1 / 2 * (H p.1 * GR m p * F p.2.1)) := by
      change (∫ p : Om m, u p.1 * GR m p * u p.2.1) - (∫ p : Om m, v p.1 * GR m p * v p.2.1) = _
      rw [← integral_sub (integrable_G hmN mu mu nu nu) (integrable_G hmN mv mv nv nv)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [hu, hv]; ring
    rw [e1, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      ← QG_symm F H]
    ring
  have neg : -(QG m).q v ≤ (QG m).q fun z => |v z| := by
    change -(∫ p : Om m, v p.1 * GR m p * v p.2.1) ≤ ∫ p : Om m, |v p.1| * GR m p * |v p.2.1|
    rw [← integral_neg]
    refine integral_mono (integrable_G hmN mv mv nv nv).neg
      (integrable_G hmN (F := fun z => |v z|) (H := fun z => |v z|) (by fun_prop) (by fun_prop) nv' nv')
      fun p => ?_
    have := neg_abs_le (v p.1 * GR m p * v p.2.1)
    rw [abs_mul, abs_mul, abs_of_nonneg (GR_nonneg p)] at this
    dsimp only [Pi.neg_apply]; linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨η, hη⟩ : ∃ η, η = δ / (2 * (c + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have ub : ∀ {A : ℝ≥0∞}, A ≤ 1 → A ≤ ENNReal.ofReal (A.toReal + η) := fun {A} hA => by
    conv_lhs => rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hA)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have b1 := QG_scale (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hη0) hc mu
    (fun a z => by rw [hu]; simp only [hFi a z, hHi a z]) (ub nu)
  have b2 := QG_scale (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hη0) hc
    (u := fun z => |v z|) (by fun_prop) (fun a z => by rw [hv]; simp only [hFi a z, hHi a z]) (ub nv')
  simp only [abs_abs] at b2
  have hs : (∫⁻ z, ENNReal.ofReal |u z| ^ 2).toReal + (∫⁻ z, ENNReal.ofReal |v z| ^ 2).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top nu)
      (ne_top_of_le_ne_top ENNReal.one_ne_top nv)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum)
  have hη2 : 2 * (c * η) ≤ δ := by
    have : η * (2 * (c + 1)) = δ := by rw [hη]; field_simp
    nlinarith
  rw [pol]
  nlinarith [mul_le_mul_of_nonneg_left hs h0]

/-- The first min-max level of the Gaussian form on invariants is `Λ`. -/
theorem QG_top (hmN : 1 ≤ m) : (QG m).top = Lam m := by
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ ⟨(Lam_pos hmN).le, fun f hf hn =>
    QG_le_Lam hmN hf.1 hn⟩) (le_csInf ⟨Lam m, (Lam_pos hmN).le, fun f hf hn =>
    QG_le_Lam hmN hf.1 hn⟩ fun c hc => ?_)
  refine ENNReal.toReal_le_of_le_ofReal hc.1 ?_
  rw [Lam_inv]
  refine iSup_le fun f => iSup_le fun φ => iSup_le fun hf => iSup_le fun hφ => iSup_le fun hfi =>
    iSup_le fun hφi => ?_
  have fin : ∀ {f : XX m → ℝ≥0∞}, Test volume f → ∀ᵐ z, ENNReal.ofReal (f z).toReal = f z := by
    intro f hf
    have := ae_lt_top (hf.1.pow_const 2) (ne_top_of_le_ne_top ENNReal.one_ne_top hf.2)
    filter_upwards [this] with z hz
    exact ENNReal.ofReal_toReal fun h => by simp [h] at hz
  have n : ∀ {f : XX m → ℝ≥0∞}, Test volume f →
      ∫⁻ z, ENNReal.ofReal |(f z).toReal| ^ 2 ≤ 1 := by
    intro f hf
    refine (lintegral_mono fun z => ?_).trans hf.2
    rw [abs_of_nonneg ENNReal.toReal_nonneg]; gcongr; exact ENNReal.ofReal_toReal_le
  have mf := hf.1.ennreal_toReal
  have mφ := hφ.1.ennreal_toReal
  have b := bilinear_le hmN hc.1 hc.2 mf mφ (fun a z => by rw [hfi a z]) (fun a z => by rw [hφi a z])
    (n hf) (n hφ)
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal b)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_G hmN mf mφ (n hf) (n hφ))
    (.of_forall fun p => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (GR_nonneg p)) ENNReal.toReal_nonneg)]
  have q1 : ∀ᵐ p : Om m, ENNReal.ofReal (f p.1).toReal = f p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (fin hf)
  have q2 : ∀ᵐ p : Om m, ENNReal.ofReal (φ p.2.1).toReal = φ p.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (p := fun q : XX m × TT m => ENNReal.ofReal (φ q.1).toReal = φ q.1)
      (Measure.quasiMeasurePreserving_fst.ae (fin hφ))
  refine lintegral_congr_ae ?_
  filter_upwards [q1, q2] with p h1 h2
  rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (GR_nonneg p)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, h1, h2, Gm_eq_GR]

/-! ### Comparison of the levels -/

theorem sec_mem {A : Type*} {S : QF A} : 0 ≤ S.sec :=
  Real.sInf_nonneg fun _ h => by obtain ⟨_, _, _, h, _⟩ := h; exact h

theorem sec_le_top {A : Type*} {S : QF A} (hz : ∃ ω, S.adm ω ∧ S.nsq ω < ⊤)
    (hb : ∃ c, 0 ≤ c ∧ ∀ f, S.adm f → S.nsq f ≤ 1 → S.q f ≤ c) : S.sec ≤ S.top :=
  le_csInf hb fun c hc => csInf_le ⟨0, fun _ h => by obtain ⟨_, _, _, h, _⟩ := h; exact h⟩ (by
    obtain ⟨ω, a, b⟩ := hz
    exact ⟨ω, a, b, hc.1, fun f hf hn _ => hc.2 f hf hn⟩)

/-- Levels of the two forms, from a bound of the kernel difference. -/
theorem levels_close (hmN : 1 ≤ m) {g : ℝ} (hg : 0 < g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : opN (volume : Measure (XX m)) (volume : Measure (TT m))
      (fun p => ENNReal.ofReal |(WK m g p).toReal - GR m p|) ≤ ENNReal.ofReal δ) :
    |(QW m ν g).top - (QG m).top| ≤ δ ∧ |(QW m ν g).sec - (QG m).sec| ≤ δ
      ∧ (QW m ν g).sec ≤ (QW m ν g).top ∧ (QG m).sec ≤ (QG m).top := by
  have close : ∀ {F : XX m → ℝ}, Measurable F → ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1 →
      ∀ {φ : (Edge m → SU2) → ℝ}, Measurable φ → (∀ h U, φ (act h U) = φ U) →
      hatR g φ = (chX m g).indicator F → |(QW m ν g).q φ - (QG m).q F| ≤ δ := by
    intro F hF hF2 φ hφ hφi he
    have := (forms_close ν hmN hg hF hF2 hφ hφi he).trans hM
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hδ] at this
  have ind : ∀ φ : (Edge m → SU2) → ℝ, (chX m g).indicator (hatR g φ) = hatR g φ := fun φ => by
    funext z
    by_cases h : z ∈ chX m g
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hatR_zero g φ h]
  have zG : ∃ ω, (QG m).adm ω ∧ (QG m).nsq ω < ⊤ :=
    ⟨fun _ => 0, ⟨measurable_const, fun _ _ => rfl⟩, by simp [QG]⟩
  have zW : ∃ ω, (QW m ν g).adm ω ∧ (QW m ν g).nsq ω < ⊤ :=
    ⟨fun _ => 0, ⟨measurable_const, fun _ _ => rfl⟩, by simp [QW]⟩
  have bG : ∃ c, 0 ≤ c ∧ ∀ f, (QG m).adm f → (QG m).nsq f ≤ 1 → (QG m).q f ≤ c :=
    ⟨Lam m, (Lam_pos hmN).le, fun f hf hn => QG_le_Lam hmN hf.1 hn⟩
  have toG : ∀ φ, (QW m ν g).adm φ → (QW m ν g).nsq φ ≤ 1 →
      (QG m).adm (hatR g φ) ∧ (QG m).nsq (hatR g φ) ≤ 1 ∧ (QW m ν g).q φ ≤ (QG m).q (hatR g φ) + δ := by
    intro φ hφ hn
    have h2 : ∫⁻ z, ENNReal.ofReal |hatR g φ z| ^ 2 ≤ 1 := by
      rw [← nsq_hatR ν hg hφ.1 hφ.2]; exact hn
    have h1 := measurable_hatR g hφ.1
    refine ⟨⟨h1, hatR_inv g hφ.2⟩, h2, ?_⟩
    have := (abs_le.1 (close h1 h2 hφ.1 hφ.2 (ind φ).symm)).2
    linarith
  have bW : ∃ c, 0 ≤ c ∧ ∀ f, (QW m ν g).adm f → (QW m ν g).nsq f ≤ 1 → (QW m ν g).q f ≤ c :=
    ⟨Lam m + δ, add_nonneg (Lam_pos hmN).le hδ, fun f hf hn => by
      obtain ⟨a, b, c⟩ := toG f hf hn
      linarith [QG_le_Lam hmN a.1 b]⟩
  have up := level_le (S := QW m ν g) (T := QG m) hδ bG (fun F φ => hatR g φ = F)
    (fun φ hφ hn => by
      obtain ⟨a, b, c⟩ := toG φ hφ hn
      exact ⟨hatR g φ, rfl, a, b, c⟩)
    (fun ω hω hn => by
      obtain ⟨ω', a, b, c⟩ := lift_chart hg hω.1 hω.2
      refine ⟨ω', ⟨a, b⟩, ?_, ?_⟩
      · change ∫⁻ U, ENNReal.ofReal |ω' U| ^ 2 ∂hp ν (Edge m) < ⊤
        rw [nsq_hatR ν hg a b, c]; exact (nsq_indicator_le g ω).trans_lt hn
      · intro F φ hR _ hφ _ _ ho
        change ∫ U, φ U * ω' U ∂hp ν (Edge m) = 0 at ho
        change ∫ z, F z * ω z = 0
        rw [inner_hatR ν hg hφ.1 a hφ.2 b, c] at ho
        rw [← ho, ← hR]
        refine integral_congr_ae (.of_forall fun z => ?_)
        by_cases h : z ∈ chX m g
        · simp only [Set.indicator_of_mem h]
        · simp only [hatR_zero g φ h, zero_mul])
    zG
  have dn := level_le (S := QG m) (T := QW m ν g) hδ bW (fun φ F => hatR g φ = (chX m g).indicator F)
    (fun F hF hn => by
      obtain ⟨φ, a, b, c⟩ := lift_chart hg hF.1 hF.2
      refine ⟨φ, c, ⟨a, b⟩, ?_, ?_⟩
      · change ∫⁻ U, ENNReal.ofReal |φ U| ^ 2 ∂hp ν (Edge m) ≤ 1
        rw [nsq_hatR ν hg a b, c]; exact (nsq_indicator_le g F).trans hn
      · have := (abs_le.1 (close hF.1 hn a b c)).1
        linarith)
    (fun ω hω hn => by
      refine ⟨hatR g ω, ⟨measurable_hatR g hω.1, hatR_inv g hω.2⟩, ?_, ?_⟩
      · change ∫⁻ z, ENNReal.ofReal |hatR g ω z| ^ 2 < ⊤
        rw [← nsq_hatR ν hg hω.1 hω.2]; exact hn
      · intro φ F hR hφ _ _ _ ho
        change ∫ z, F z * hatR g ω z = 0 at ho
        change ∫ U, φ U * ω U ∂hp ν (Edge m) = 0
        rw [inner_hatR ν hg hφ.1 hω.1 hφ.2 hω.2, ← ho, hR]
        refine integral_congr_ae (.of_forall fun z => ?_)
        by_cases h : z ∈ chX m g
        · simp only [Set.indicator_of_mem h]
        · simp only [hatR_zero g ω h, mul_zero])
    zW
  exact ⟨abs_le.2 ⟨by linarith [dn.1], by linarith [up.1]⟩,
    abs_le.2 ⟨by linarith [dn.2], by linarith [up.2]⟩, sec_le_top zW bW, sec_le_top zG bG⟩

theorem ratio_close {w0 w1 L g1 ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) (h0 : |w0 - L| ≤ ε * L)
    (h1 : |w1 - g1| ≤ ε * L) (a : 0 ≤ w1) (b : w1 ≤ w0) (c : 0 ≤ g1) (d : g1 ≤ L) :
    |w1 / w0 - g1 / L| ≤ 4 * ε := by
  have r0 : 0 ≤ g1 / L := by positivity
  have r1 : g1 / L ≤ 1 := (div_le_one hL).2 d
  have s0 : 0 ≤ w1 / w0 := div_nonneg a (a.trans b)
  have s1 : w1 / w0 ≤ 1 := div_le_one_of_le₀ b (a.trans b)
  rcases le_or_gt (1 / 2) ε with h | h
  · rw [abs_le]; constructor <;> linarith
  · have hw : L / 2 ≤ w0 := by have := (abs_le.1 h0).1; nlinarith
    have hw0 : 0 < w0 := by linarith
    obtain ⟨r, hr⟩ : ∃ r, r = g1 / L := ⟨_, rfl⟩
    have hg : g1 = r * L := by rw [hr]; field_simp
    rw [← hr] at r0 r1 ⊢
    rw [show w1 / w0 - r = ((w1 - g1) + r * (L - w0)) / w0 by rw [hg]; field_simp; ring, abs_div,
      abs_of_pos hw0, div_le_iff₀ hw0]
    calc _ ≤ |w1 - g1| + |r * (L - w0)| := abs_add_le _ _
      _ ≤ ε * L + 1 * (ε * L) := by
          rw [abs_mul, abs_of_nonneg r0, abs_sub_comm L w0]; gcongr
      _ ≤ 4 * ε * w0 := by nlinarith

/-- **The Wilson levels against the Gaussian levels.** There are `C, m₀`, independent of `m` and `β`, such
that for `m ≥ m₀` and `β ≥ m¹⁰`, with `ε = C m⁴/√β + C exp(-m^{7/4} log m / 8)`: the first two min-max
levels of the Wilson transfer on gauge-invariant functions differ from those of the Gaussian operator on
invariants by at most `ε Λ`, and the ratios second over first differ by at most `4 ε`. The Gaussian
ratio is not computed here. -/
theorem wilson_levels : ∃ C m₀ : ℝ, 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β : ℝ, (m : ℝ) ^ 10 ≤ β →
    ∀ (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (ε : ℝ),
    ε = C * m ^ 4 / √β + C * Real.exp (-(1 / 8 * (m : ℝ) ^ (7 / 4 : ℝ) * Real.log m)) →
    0 < Lam m ∧ (QG m).top = Lam m ∧ |(QW m ν (√β)⁻¹).top - Lam m| ≤ ε * Lam m
      ∧ |(QW m ν (√β)⁻¹).sec - (QG m).sec| ≤ ε * Lam m
      ∧ |(QW m ν (√β)⁻¹).sec / (QW m ν (√β)⁻¹).top - (QG m).sec / Lam m| ≤ 4 * ε := by
  obtain ⟨C, m₀, hC, main⟩ := kernel_main
  refine ⟨C, max m₀ 1, hC, ?_⟩
  intro m hm β hβ ν _ _ ε hε
  have hm1 : (1 : ℝ) ≤ m := (le_max_right _ _).trans hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hM := main m ((le_max_left _ _).trans hm) β hβ
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hL := Lam_pos hmN
  rw [← hε, ← ofReal_Lam hmN, ← ENNReal.ofReal_mul hε0] at hM
  obtain ⟨h1, h2, h3, h4⟩ := levels_close ν hmN (inv_pos.2 (Real.sqrt_pos.2 hβ0))
    (mul_nonneg hε0 hL.le) hM
  rw [QG_top hmN] at h1 h4
  exact ⟨hL, QG_top hmN, h1, h2, ratio_close hL hε0 h1 h2 sec_mem h3 sec_mem h4⟩

end P4
