import P4Uniform.Transport

/-!
# The two Gaussian levels

`Λ = ∏ √r` and the second min-max level on invariants is `Λ r*²`, `r* = e^{-ω*}`, `ω* = 2 arsinh(s₁/√2)`.
-/

open MeasureTheory ENNReal Finset Matrix Quaternion

namespace P4

variable {m : ℕ}

/-! ### Squared norms -/

theorem ofReal_abs_sq (x : ℝ) : ENNReal.ofReal |x| ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

section gen
variable {ι : Type*} [Fintype ι]

theorem memLp_of_nsq {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (h : ∫⁻ x, ENNReal.ofReal |f x| ^ 2 < ⊤) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
  simpa only [ofReal_abs_sq] using h

theorem nsq_of_memLp {f : (ι → ℝ) → ℝ} (hf : MemLp f 2) :
    ∫⁻ x, ENNReal.ofReal |f x| ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2) := by
  simp only [ofReal_abs_sq]
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun x => sq_nonneg _)]

end gen

/-- The product form on functions invariant under conjugation. -/
noncomputable def QJ (r : Chord m × Fin 3 → ℝ) : QF (XX m → ℝ) where
  adm F := Measurable F ∧ Inv F
  nsq F := ∫⁻ z, ENNReal.ofReal |F z| ^ 2
  inn F H := ∫ z, F z * H z
  q F := BJ r F F

theorem BJ_iterated {r : Chord m × Fin 3 → ℝ} (h0 : ∀ j, 0 < r j) {f g : XX m → ℝ} (hf : MemLp f 2)
    (hg : MemLp g 2) : BJ r f g = ∫ x, ∫ y, f x * kJ r x y * g y := by
  have i := integrable_BJ h0 hf hg
  unfold BJ
  rw [Measure.volume_eq_prod] at i ⊢
  exact integral_prod _ i

namespace NC
variable (n : NC m)

theorem rpos (j : Chord m × Fin 3) : 0 < rJ n.μ j := rr_pos _
theorem rlt (j : Chord m × Fin 3) : rJ n.μ j < 1 := rr_lt_one (n.pos _)

/-- Pull-back to normal coordinates. -/
noncomputable def pb (F : XX m → ℝ) (x : XX m) : ℝ := √n.d * F (n.M *ᵥ x)

theorem measurable_pb {F : XX m → ℝ} (hF : Measurable F) : Measurable (n.pb F) :=
  (hF.comp (mE n.MN n.NM).measurable).const_mul _

theorem inv_pb {F : XX m → ℝ} (hF : Inv F) : Inv (n.pb F) := fun a x => by
  unfold pb M; rw [c3_adv]; congr 1; exact hF a _

theorem sd : √n.d * √n.d = n.d := Real.mul_self_sqrt n.d_pos.le

theorem inn_pb (F H : XX m → ℝ) : ∫ x, n.pb F x * n.pb H x = ∫ z, F z * H z := by
  have e : ∀ x, n.pb F x * n.pb H x = n.d * (fun z => F z * H z) (n.M *ᵥ x) := fun x => by
    unfold pb
    calc _ = (√n.d * √n.d) * (F (n.M *ᵥ x) * H (n.M *ᵥ x)) := by ring
      _ = _ := by rw [n.sd]
  simp only [e]
  rw [integral_const_mul, integral_mE n.MN n.NM fun z => F z * H z, n.abs_det_N,
    mul_inv_cancel_left₀ n.d_pos.ne']

theorem nsq_pb (F : XX m → ℝ) :
    ∫⁻ x, ENNReal.ofReal |n.pb F x| ^ 2 = ∫⁻ z, ENNReal.ofReal |F z| ^ 2 := by
  have e : ∀ x, ENNReal.ofReal |n.pb F x| ^ 2
      = ENNReal.ofReal n.d * (fun z => ENNReal.ofReal |F z| ^ 2) (n.M *ᵥ x) := fun x => by
    unfold pb; dsimp only
    rw [ofReal_abs_sq, ofReal_abs_sq, mul_pow, Real.sq_sqrt n.d_pos.le, ENNReal.ofReal_mul n.d_pos.le]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mE n.MN n.NM fun z =>
    ENNReal.ofReal |F z| ^ 2, n.abs_det_N, ← mul_assoc, ← ENNReal.ofReal_mul n.d_pos.le,
    mul_inv_cancel₀ n.d_pos.ne', ENNReal.ofReal_one, one_mul]

theorem q_pb (hm : 1 ≤ m) {F : XX m → ℝ} (hF : Measurable F)
    (hF2 : ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1) : BJ (rJ n.μ) (n.pb F) (n.pb F) = (QG m).q F := by
  have h2 : MemLp (n.pb F) 2 := memLp_of_nsq (n.measurable_pb hF)
    (by rw [n.nsq_pb]; exact hF2.trans_lt ENNReal.one_lt_top)
  change _ = ∫ p : Om m, F p.1 * GR m p * F p.2.1
  rw [integral_KG hm hF hF hF2 hF2, BJ_iterated n.rpos h2 h2]
  have e : ∀ x y, n.pb F x * kJ (rJ n.μ) x y * n.pb F y
      = n.d * (n.d * (F (n.M *ᵥ x) * KG m (n.M *ᵥ x) (n.M *ᵥ y) * F (n.M *ᵥ y))) := by
    intro x y
    have hd := n.d_pos.ne'
    rw [n.KG_M]
    unfold pb
    calc _ = (√n.d * √n.d) * (F (n.M *ᵥ x) * kJ (rJ n.μ) x y * F (n.M *ᵥ y)) := by ring
      _ = _ := by rw [n.sd]; field_simp
  simp only [e, integral_const_mul]
  have i1 : ∀ x, ∫ y, F (n.M *ᵥ x) * KG m (n.M *ᵥ x) (n.M *ᵥ y) * F (n.M *ᵥ y)
      = n.d⁻¹ * ∫ z', F (n.M *ᵥ x) * KG m (n.M *ᵥ x) z' * F z' := fun x => by
    rw [integral_mE n.MN n.NM fun z' => F (n.M *ᵥ x) * KG m (n.M *ᵥ x) z' * F z', n.abs_det_N]
  simp only [i1, integral_const_mul]
  rw [integral_mE n.MN n.NM fun z => ∫ z', F z * KG m z z' * F z', n.abs_det_N,
    mul_inv_cancel_left₀ n.d_pos.ne', mul_inv_cancel_left₀ n.d_pos.ne']

theorem pb_surj (G : XX m → ℝ) (hG : Measurable G) (hGi : Inv G) :
    ∃ F, Measurable F ∧ Inv F ∧ n.pb F = G := by
  have hs : √n.d ≠ 0 := (Real.sqrt_pos.2 n.d_pos).ne'
  refine ⟨fun z => (√n.d)⁻¹ * G (n.N *ᵥ z), (hG.comp (mE n.NM n.MN).measurable).const_mul _, ?_, ?_⟩
  · intro a z
    dsimp only
    unfold N; rw [c3_adv]; congr 1; exact hGi a _
  · funext x
    unfold pb
    dsimp only
    rw [mulVec_mulVec, n.NM, one_mulVec, mul_inv_cancel_left₀ hs]

theorem QG_eq_QJ (hm : 1 ≤ m) :
    (QG m).top = (QJ (rJ n.μ)).top ∧ (QG m).sec = (QJ (rJ n.μ)).sec := by
  have bG : ∃ c, 0 ≤ c ∧ ∀ f, (QG m).adm f → (QG m).nsq f ≤ 1 → (QG m).q f ≤ c :=
    ⟨Lam m, (Lam_pos hm).le, fun f hf hn => QG_le_Lam hm hf.1 hn⟩
  have toF : ∀ G, (QJ (rJ n.μ)).adm G → (QJ (rJ n.μ)).nsq G ≤ 1 → ∃ F, n.pb F = G ∧ (QG m).adm F ∧
      (QG m).nsq F ≤ 1 ∧ (QJ (rJ n.μ)).q G ≤ (QG m).q F + 0 := by
    intro G hG hn
    obtain ⟨F, a, b, c⟩ := n.pb_surj G hG.1 hG.2
    have h2 : ∫⁻ z, ENNReal.ofReal |F z| ^ 2 ≤ 1 := by rw [← n.nsq_pb, c]; exact hn
    exact ⟨F, c, ⟨a, b⟩, h2, by rw [add_zero, ← n.q_pb hm a h2, c]; exact le_rfl⟩
  have bJ : ∃ c, 0 ≤ c ∧ ∀ f, (QJ (rJ n.μ)).adm f → (QJ (rJ n.μ)).nsq f ≤ 1 → (QJ (rJ n.μ)).q f ≤ c :=
    ⟨Lam m, (Lam_pos hm).le, fun f hf hn => by
      obtain ⟨F, a, b, c, e⟩ := toF f hf hn
      linarith [QG_le_Lam hm b.1 c]⟩
  have z : ∀ S : QF (XX m → ℝ), (S = QG m ∨ S = QJ (rJ n.μ)) → ∃ ω, S.adm ω ∧ S.nsq ω < ⊤ := by
    rintro S (rfl | rfl)
    · exact ⟨fun _ => 0, ⟨measurable_const, fun _ _ => rfl⟩, by simp [QG]⟩
    · exact ⟨fun _ => 0, ⟨measurable_const, fun _ _ => rfl⟩, by simp [QJ]⟩
  have u := level_le (S := QG m) (T := QJ (rJ n.μ)) le_rfl bJ (fun G F => n.pb F = G)
    (fun F hF hn => ⟨n.pb F, rfl, ⟨n.measurable_pb hF.1, n.inv_pb hF.2⟩, (n.nsq_pb F).trans_le hn, by
      rw [add_zero]; exact (n.q_pb hm hF.1 hn).ge⟩)
    (fun ω hω hn => by
      obtain ⟨F, a, b, c⟩ := n.pb_surj ω hω.1 hω.2
      refine ⟨F, ⟨a, b⟩, ?_, fun G H hR _ _ _ _ ho => ?_⟩
      · change ∫⁻ z, ENNReal.ofReal |F z| ^ 2 < ⊤
        rw [← n.nsq_pb, c]; exact hn
      · change ∫ x, G x * ω x = 0
        rw [← hR, ← c, n.inn_pb]; exact ho)
    (z _ (Or.inr rfl))
  have v := level_le (S := QJ (rJ n.μ)) (T := QG m) le_rfl bG (fun F G => n.pb F = G) toF
    (fun ω hω hn => ⟨n.pb ω, ⟨n.measurable_pb hω.1, n.inv_pb hω.2⟩, (n.nsq_pb ω).trans_lt hn,
      fun F G hR _ _ _ _ ho => by
        change ∫ x, G x * n.pb ω x = 0 at ho
        change ∫ z, F z * ω z = 0
        rwa [← hR, n.inn_pb] at ho⟩)
    (z _ (Or.inl rfl))
  simp only [add_zero] at u v
  exact ⟨le_antisymm u.1 v.1, le_antisymm u.2 v.2⟩

end NC

/-! ### Invariance -/

theorem adv_sq (a : SU2) (x : XX m) (i : Chord m) : ∑ c, adv a x (i, c) ^ 2 = ∑ c, x (i, c) ^ 2 :=
  Ad_inner a fun c => x (i, c)

theorem EJ0_inv (μ : Chord m → ℝ) : Inv (EJ (rJ μ) 0 : XX m → ℝ) := by
  have e : ∀ x : XX m, EJ (rJ μ) 0 x = (∏ j : Chord m × Fin 3, √(qq (rJ μ j) / √(2 * Real.pi)))
      * Real.exp (∑ i, -(qq (rr (μ i)) ^ 2 / 4) * ∑ c, x (i, c) ^ 2) := by
    intro x
    unfold EJ PJ E1
    rw [prod_mul_distrib, ← Real.exp_sum, Fintype.sum_prod_type]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [Pi.zero_apply, rJ]; ring
  intro a z
  rw [e, e]; simp only [adv_sq]

theorem mem_sphere_of (q : ℍ[ℝ]) (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
  have := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def', h] at this
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg q]

/-- For each colour a rotation by `π` reverses it. -/
theorem exists_flip (c : Fin 3) : ∃ a : SU2, ∀ (x : XX m) i, adv a x (i, c) = -x (i, c) := by
  fin_cases c
  · refine ⟨⟨⟨0, 0, 1, 0⟩, mem_sphere_of _ (by norm_num)⟩, fun x i => ?_⟩
    change Ad _ (fun c => x (i, c)) 0 = _
    simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨⟨⟨0, 1, 0, 0⟩, mem_sphere_of _ (by norm_num)⟩, fun x i => ?_⟩
    change Ad _ (fun c => x (i, c)) 1 = _
    simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨⟨⟨0, 1, 0, 0⟩, mem_sphere_of _ (by norm_num)⟩, fun x i => ?_⟩
    change Ad _ (fun c => x (i, c)) 2 = _
    simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem adv_one (x : XX m) : adv 1 x = x := by
  funext ⟨i, c⟩
  change Ad 1 (fun c => x (i, c)) c = _
  fin_cases c <;> simp [Ad, rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem integral_adv (a : SU2) {f : XX m → ℝ} : ∫ x, f (adv a x) = ∫ x, f x := by
  have h1 : ∀ x : XX m, adv a⁻¹ (adv a x) = x := fun x => by rw [← adv_mul, inv_mul_cancel, adv_one]
  have h2 : ∀ x : XX m, adv a (adv a⁻¹ x) = x := fun x => by rw [← adv_mul, mul_inv_cancel, adv_one]
  exact (mp_adv a).integral_comp (MeasurableEquiv.mk ⟨adv a, adv a⁻¹, h1, h2⟩ (measurable_adv a)
    (measurable_adv a⁻¹)).measurableEmbedding f

theorem inv_orth (μ : Chord m → ℝ) {f : XX m → ℝ} (hf : Inv f) (j : Chord m × Fin 3) :
    ∫ x, (x j * EJ (rJ μ) 0 x) * f x = 0 := by
  obtain ⟨a, ha⟩ := exists_flip (m := m) j.2
  have h := integral_adv a (f := fun x : XX m => (x j * EJ (rJ μ) 0 x) * f x)
  have e : ∀ x : XX m, (adv a x j * EJ (rJ μ) 0 (adv a x)) * f (adv a x)
      = -((x j * EJ (rJ μ) 0 x) * f x) := fun x => by
    rw [EJ0_inv, hf, show adv a x j = -x j from ha x j.1]; ring
  simp only [e] at h
  rw [integral_neg] at h; linarith

/-! ### The levels of the product form -/

section levels
variable (μ : Chord m → ℝ) (hμ : ∀ i, 0 < μ i) (i0 : Chord m)

/-- The quadratic singlet of one mode. -/
noncomputable def Psi (x : XX m) : ℝ :=
  hJ (rJ μ) (i0, 0) x + hJ (rJ μ) (i0, 1) x + hJ (rJ μ) (i0, 2) x

theorem Psi_eq (x : XX m) :
    Psi μ i0 x = (qq (rr (μ i0)) ^ 2 * ∑ c, x (i0, c) ^ 2 - 3) * EJ (rJ μ) 0 x := by
  unfold Psi hJ rJ; rw [Fin.sum_univ_three]; ring

theorem Psi_inv : Inv (Psi μ i0) := fun a z => by
  rw [Psi_eq, Psi_eq, adv_sq, EJ0_inv]

theorem continuous_Psi : Continuous (Psi μ i0) := by
  have h := continuous_EJ (rJ μ) (0 : Chord m × Fin 3 → ℝ)
  have e : Psi μ i0 = fun x => (qq (rr (μ i0)) ^ 2 * ∑ c, x (i0, c) ^ 2 - 3) * EJ (rJ μ) 0 x :=
    funext (Psi_eq μ i0)
  rw [e]; fun_prop

include hμ

omit hμ in
theorem rJ_pos (j : Chord m × Fin 3) : 0 < rJ μ j := rr_pos _
theorem rJ_lt (j : Chord m × Fin 3) : rJ μ j < 1 := rr_lt_one (hμ _)

theorem memLp_Psi : MemLp (Psi μ i0) 2 :=
  ((memLp_hJ ((rJ_pos μ)) (rJ_lt μ hμ) (i0, 0)).add (memLp_hJ ((rJ_pos μ)) (rJ_lt μ hμ) (i0, 1))).add
    (memLp_hJ ((rJ_pos μ)) (rJ_lt μ hμ) (i0, 2))

theorem Psi_orth : ∫ x, EJ (rJ μ) 0 x * Psi μ i0 x = 0 := by
  have a := (rJ_pos μ)
  have b := rJ_lt μ hμ
  have E := memLp_EJ a b 0
  have i := fun c => E.integrable_mul (memLp_hJ a b (i0, c))
  have e : ∀ x, EJ (rJ μ) 0 x * Psi μ i0 x = (EJ (rJ μ) 0 x * hJ (rJ μ) (i0, 0) x
      + EJ (rJ μ) 0 x * hJ (rJ μ) (i0, 1) x) + EJ (rJ μ) 0 x * hJ (rJ μ) (i0, 2) x := fun x => by
    unfold Psi; ring
  simp only [e]
  have s1 := integral_add ((i 0).add (i 1)) (i 2)
  have s2 := integral_add (i 0) (i 1)
  simp only [Pi.add_apply, Pi.mul_apply] at s1 s2
  rw [s1, s2, int_hJ a b, int_hJ a b, int_hJ a b]; norm_num

theorem BJ_Psi {f : XX m → ℝ} (hf : MemLp f 2) : BJ (rJ μ) (Psi μ i0) f
    = (∏ j, √(rJ μ j)) * rr (μ i0) ^ 2 * ∫ x, f x * Psi μ i0 x := by
  have a := (rJ_pos μ)
  have b := rJ_lt μ hμ
  have H := fun c => memLp_hJ a b (i0, c)
  have h1 : ∀ c, BJ (rJ μ) (hJ (rJ μ) (i0, c)) f
      = (∏ j, √(rJ μ j)) * rr (μ i0) ^ 2 * ∫ x, f x * hJ (rJ μ) (i0, c) x := fun c => by
    rw [BJ_symm]; exact BJ_iter a hf (H c) (kJ_hJ a b (i0, c))
  have e0 : Psi μ i0 = (hJ (rJ μ) (i0, 0) + hJ (rJ μ) (i0, 1)) + hJ (rJ μ) (i0, 2) := rfl
  have i := fun c => hf.integrable_mul (H c)
  have e : ∀ x, f x * Psi μ i0 x = (f x * hJ (rJ μ) (i0, 0) x
      + f x * hJ (rJ μ) (i0, 1) x) + f x * hJ (rJ μ) (i0, 2) x := fun x => by
    unfold Psi; ring
  simp only [e]
  have s1 := integral_add ((i 0).add (i 1)) (i 2)
  have s2 := integral_add (i 0) (i 1)
  simp only [Pi.add_apply, Pi.mul_apply] at s1 s2
  rw [s1, s2, e0, BJ_add a ((H 0).add (H 1)) (H 2) hf, BJ_add a (H 0) (H 1) hf, h1, h1, h1]; ring

theorem Psi_pos : 0 < ∫ x, Psi μ i0 x ^ 2 := by
  refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) (memLp_Psi μ hμ i0).integrable_sq).2 ?_
  have ho : IsOpen (Function.support fun x => Psi μ i0 x ^ 2) :=
    ((continuous_Psi μ i0).pow 2).isOpen_support
  refine ho.measure_pos _ ⟨0, ?_⟩
  have := EJ_pos ((rJ_pos μ)) (rJ_lt μ hμ) 0 0
  simp only [Function.mem_support, Psi_eq]
  simp [this.ne']

omit hμ in
theorem QJ_scale {c : ℝ} {ω : XX m → ℝ} (h : (QJ (rJ μ)).Bd ω c) {f : XX m → ℝ} (hf : Measurable f)
    (hfi : Inv f) (h2 : MemLp f 2) (hp : 0 < ∫ x, f x ^ 2) (ho : ∫ x, f x * ω x = 0) :
    BJ (rJ μ) f f ≤ c * ∫ x, f x ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∫ x, f x ^ 2 := ⟨_, rfl⟩
  rw [← hs] at hp ⊢
  have hr := Real.sqrt_pos.2 hp
  have h1 : (√s)⁻¹ * (√s)⁻¹ = s⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hp.le]
  have g2 : MemLp ((√s)⁻¹ • f) 2 := h2.const_smul _
  have := h.2 ((√s)⁻¹ • f) ⟨hf.const_smul _, fun a z => by simp only [Pi.smul_apply, hfi a z]⟩ (by
    change ∫⁻ z, ENNReal.ofReal |((√s)⁻¹ • f) z| ^ 2 ≤ 1
    rw [nsq_of_memLp g2]
    have e : ∀ x, ((√s)⁻¹ • f) x ^ 2 = s⁻¹ * f x ^ 2 := fun x => by
      rw [← h1, Pi.smul_apply, smul_eq_mul]; ring
    simp only [e]
    rw [integral_const_mul, ← hs, inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]) (by
    change ∫ z, ((√s)⁻¹ • f) z * ω z = 0
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, ho, mul_zero])
  change BJ (rJ μ) ((√s)⁻¹ • f) ((√s)⁻¹ • f) ≤ c at this
  rw [BJ_smul, BJ_symm, BJ_smul, ← mul_assoc, h1, inv_mul_le_iff₀ hp] at this
  linarith

theorem EJ0_norm : ∫ x : XX m, EJ (rJ μ) 0 x ^ 2 = 1 := by
  have := (int_EJ ((rJ_pos μ)) (rJ_lt μ hμ) 0 0).2
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, Real.exp_zero] at this
  simpa only [sq] using this

theorem BJ_EJ0 {f : XX m → ℝ} (hf : MemLp f 2) : BJ (rJ μ) (EJ (rJ μ) 0) f
    = (∏ j, √(rJ μ j)) * ∫ x, f x * EJ (rJ μ) 0 x := by
  have a := (rJ_pos μ)
  have b := rJ_lt μ hμ
  rw [BJ_symm]
  refine BJ_iter a hf (memLp_EJ a b 0) fun x => ?_
  have := kJ_EJ a b 0 x
  simp only [Pi.zero_apply, mul_zero] at this
  exact this

/-- **First level of the product form.** -/
theorem QJ_top : (QJ (rJ μ)).top = ∏ j, √(rJ μ j) := by
  have a := (rJ_pos μ)
  have b := rJ_lt μ hμ
  have hL : 0 ≤ ∏ j, √(rJ μ j) := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have E := memLp_EJ a b 0
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ ⟨hL, fun f hf hn => ?_⟩)
    (le_csInf ⟨∏ j, √(rJ μ j), hL, fun f hf hn => ?_⟩ fun c hc => ?_)
  iterate 2
    have h2 : MemLp f 2 := memLp_of_nsq hf.1 (lt_of_le_of_lt hn ENNReal.one_lt_top)
    have h1 : ∫ x, f x ^ 2 ≤ 1 := by
      have : ∫⁻ x, ENNReal.ofReal |f x| ^ 2 ≤ 1 := hn
      rw [nsq_of_memLp h2] at this
      simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).1 this
    exact (BJ_top a b h2).trans (mul_le_of_le_one_right hL h1)
  have := hc.2 (EJ (rJ μ) 0) ⟨(continuous_EJ _ _).measurable, EJ0_inv μ⟩ (by
    change ∫⁻ x, ENNReal.ofReal |EJ (rJ μ) 0 x| ^ 2 ≤ 1
    rw [nsq_of_memLp E, EJ0_norm μ hμ, ENNReal.ofReal_one])
  change BJ (rJ μ) (EJ (rJ μ) 0) (EJ (rJ μ) 0) ≤ c at this
  rw [BJ_EJ0 μ hμ E] at this
  simp only [← sq] at this
  rwa [EJ0_norm μ hμ, mul_one] at this

/-- **Second level of the product form.** -/
theorem QJ_sec (hmin : ∀ i, μ i0 ≤ μ i) :
    (QJ (rJ μ)).sec = (∏ j, √(rJ μ j)) * rr (μ i0) ^ 2 := by
  have a := (rJ_pos μ)
  have b := rJ_lt μ hμ
  obtain ⟨L, hLd⟩ : ∃ L, L = ∏ j, √(rJ μ j) := ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hLd]; exact prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hr := rr_pos (μ i0)
  have hr1 := rr_lt_one (hμ i0)
  have hρ : 0 ≤ L * rr (μ i0) ^ 2 := by positivity
  have E := memLp_EJ a b 0
  have P := memLp_Psi μ hμ i0
  rw [← hLd]
  have up : ∃ ω, (QJ (rJ μ)).adm ω ∧ (QJ (rJ μ)).nsq ω < ⊤ ∧ (QJ (rJ μ)).Bd ω (L * rr (μ i0) ^ 2) := by
    refine ⟨EJ (rJ μ) 0, ⟨(continuous_EJ _ _).measurable, EJ0_inv μ⟩, ?_, hρ, fun f hf hn ho => ?_⟩
    · change ∫⁻ x, ENNReal.ofReal |EJ (rJ μ) 0 x| ^ 2 < ⊤
      rw [nsq_of_memLp E]; exact ENNReal.ofReal_lt_top
    · have h2 : MemLp f 2 := memLp_of_nsq hf.1 (lt_of_le_of_lt hn ENNReal.one_lt_top)
      have h1 : ∫ x, f x ^ 2 ≤ 1 := by
        have : ∫⁻ x, ENNReal.ofReal |f x| ^ 2 ≤ 1 := hn
        rw [nsq_of_memLp h2] at this
        simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).1 this
      have := BJ_sec a b (ρ := rr (μ i0) ^ 2) (fun i j => by
        rw [sq]; exact mul_le_mul (rr_anti (hmin _)) (rr_anti (hmin _)) (rr_pos _).le hr.le) h2
        (by simp only [mul_comm (EJ (rJ μ) 0 _)]; exact ho) (inv_orth μ hf.2)
      rw [← hLd] at this
      exact this.trans (mul_le_of_le_one_right hρ h1)
  refine le_antisymm (csInf_le ⟨0, fun _ h => by obtain ⟨_, _, _, h, _⟩ := h; exact h⟩ up)
    (le_csInf ⟨_, up⟩ fun c hc => ?_)
  obtain ⟨ω, hω, hn, hB⟩ := hc
  have W : MemLp ω 2 := memLp_of_nsq hω.1 hn
  obtain ⟨p, hp⟩ : ∃ p, p = ∫ x, Psi μ i0 x ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Psi_pos μ hμ i0
  have orth := Psi_orth μ hμ i0
  -- combinations of the vacuum and the singlet
  have comb : ∀ s t : ℝ, 0 < s ^ 2 + t ^ 2 * p →
      s * (∫ x, EJ (rJ μ) 0 x * ω x) + t * (∫ x, Psi μ i0 x * ω x) = 0 → L * rr (μ i0) ^ 2 ≤ c := by
    intro s t hst ho
    have F : MemLp (s • EJ (rJ μ) 0 + t • Psi μ i0) 2 := (E.const_smul s).add (P.const_smul t)
    have in1 : ∀ {g : XX m → ℝ}, MemLp g 2 → ∫ x, (s • EJ (rJ μ) 0 + t • Psi μ i0) x * g x
        = s * (∫ x, EJ (rJ μ) 0 x * g x) + t * ∫ x, Psi μ i0 x * g x := by
      intro g hg
      have i1 : Integrable fun x => EJ (rJ μ) 0 x * g x := E.integrable_mul hg
      have i2 : Integrable fun x => Psi μ i0 x * g x := P.integrable_mul hg
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul s) (i2.const_mul t)]
      exact integral_congr_ae (.of_forall fun x => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    have orth' : ∫ x, Psi μ i0 x * EJ (rJ μ) 0 x = 0 := by
      rw [← orth]; exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
    have E1' := EJ0_norm μ hμ
    simp only [sq] at E1' hp
    have f1 : ∫ x, (s • EJ (rJ μ) 0 + t • Psi μ i0) x * EJ (rJ μ) 0 x = s := by
      rw [in1 E, E1', orth']; ring
    have f2 : ∫ x, (s • EJ (rJ μ) 0 + t • Psi μ i0) x * Psi μ i0 x = t * p := by
      rw [in1 P, orth, ← hp]; ring
    have n2 : ∫ x, (s • EJ (rJ μ) 0 + t • Psi μ i0) x ^ 2 = s ^ 2 + t ^ 2 * p := by
      have h := in1 F
      have g1 : ∫ x, EJ (rJ μ) 0 x * (s • EJ (rJ μ) 0 + t • Psi μ i0) x = s := by
        exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans f1
      have g2 : ∫ x, Psi μ i0 x * (s • EJ (rJ μ) 0 + t • Psi μ i0) x = t * p := by
        exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans f2
      rw [g1, g2] at h
      simp only [sq (((s • EJ (rJ μ) 0 + t • Psi μ i0) : XX m → ℝ) _)]
      rw [h]; ring
    have b := QJ_scale μ hB (f := s • EJ (rJ μ) 0 + t • Psi μ i0)
      (((continuous_EJ _ _).const_smul s).add ((continuous_Psi μ i0).const_smul t)).measurable
      (fun a z => by simp only [Pi.add_apply, Pi.smul_apply, EJ0_inv μ a z, Psi_inv μ i0 a z]) F
      (by rw [n2]; exact hst) (by rw [in1 W]; exact ho)
    have q : BJ (rJ μ) (s • EJ (rJ μ) 0 + t • Psi μ i0) (s • EJ (rJ μ) 0 + t • Psi μ i0)
        = L * s ^ 2 + L * rr (μ i0) ^ 2 * (t ^ 2 * p) := by
      rw [BJ_add a (E.const_smul s) (P.const_smul t) F, BJ_smul, BJ_smul, BJ_EJ0 μ hμ F,
        BJ_Psi μ hμ i0 F, f1, f2, ← hLd]; ring
    rw [q, n2] at b
    have h3 : L * rr (μ i0) ^ 2 * (s ^ 2 + t ^ 2 * p) ≤ c * (s ^ 2 + t ^ 2 * p) := by
      refine le_trans ?_ b
      have : rr (μ i0) ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1.le
      nlinarith [mul_nonneg (mul_nonneg hL (sq_nonneg s)) (sub_nonneg.2 this)]
    exact le_of_mul_le_mul_right h3 hst
  by_cases h : ∫ x, EJ (rJ μ) 0 x * ω x = 0
  · exact comb 1 0 (by norm_num) (by rw [h]; ring)
  · refine comb (-(∫ x, Psi μ i0 x * ω x)) (∫ x, EJ (rJ μ) 0 x * ω x) ?_ (by ring)
    have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    positivity

end levels

/-! ### The Gaussian levels of `K_G` -/

/-- `Λ` as a product over the normal modes, three colours each. -/
theorem Lam_formula (hm : 1 ≤ m) (n : NC m) : Lam m = ∏ i, √(rr (n.μ i)) ^ 3 := by
  have t := (n.QG_eq_QJ hm).1
  rw [QG_top hm, QJ_top n.μ n.pos] at t
  rw [t, Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => by simp [rJ]

/-- **The Gaussian gap.** For `m ≥ 1` the second min-max level of the Gaussian form on invariants is
`Λ e^{-2ω*}`, `2ω* = 4 arsinh(√2 sin(π/(2(m+1))))`. -/
theorem gauss_second (hm : 1 ≤ m) : (QG m).sec
    = Lam m * Real.exp (-(4 * Real.arsinh (√2 * Real.sin (Real.pi / (2 * (m + 1)))))) := by
  obtain ⟨A, μ, h1, h2, h3, i0, h4⟩ := normal_modes hm
  have hμ : ∀ i, 0 < μ i := fun i => lt_of_lt_of_le (by have := s1sq_pos hm; positivity) (h3 i)
  obtain ⟨n, hn⟩ : ∃ n : NC m, n.μ = μ := ⟨⟨A, μ, h1, h2, hμ⟩, rfl⟩
  obtain ⟨t, s⟩ := n.QG_eq_QJ hm
  rw [hn] at t s
  rw [QG_top hm, QJ_top μ hμ] at t
  rw [s, QJ_sec μ hμ i0 (fun i => by rw [h4]; exact h3 i), ← t]
  congr 1
  have hs : 0 ≤ Real.sin (Real.pi / (2 * (m + 1))) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e : √(μ i0) / 2 = √2 * Real.sin (Real.pi / (2 * (m + 1))) := by
    rw [h4, s1sq_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
  unfold rr
  rw [e, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

end P4
