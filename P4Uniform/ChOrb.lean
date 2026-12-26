import P4Uniform.ChRot
import P4Uniform.ChOcc

/-!
# Integration over gauge orbits in the transverse chart
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4
variable {m : ℕ} {g A B : ℝ}

theorem measurable_link (e : Edge m) : Measurable fun U : Edge m → SU2 => (U e : ℍ[ℝ]) :=
  (continuous_subtype_val.measurable : Measurable fun U : SU2 => (U : ℍ[ℝ])).comp (measurable_pi_apply e)

theorem co_cont (c : Fin 3) : Continuous (co c) := by
  obtain ⟨L, hL⟩ : ∃ L : ℍ[ℝ] →ₗ[ℝ] ℝ, ∀ q, L q = co c q := ⟨{ toFun := co c, map_add' := co_add c, map_smul' := fun s q => co_smul c s q }, fun _ => rfl⟩
  exact L.continuous_of_finiteDimensional.congr hL

/-- Coordinates of a configuration. -/
noncomputable def crd (g : ℝ) (U : Edge m → SU2) : WF m := WithLp.toLp 2 fun p => g⁻¹ * co p.2 (U p.1)

theorem measurable_crd : Measurable (crd (m := m) g) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun p => ?_)
  exact ((co_cont p.2).measurable.comp (measurable_link p.1)).const_mul _

/-- Image of the chart. -/
def Or (g A B : ℝ) : Set (Edge m → SU2) := {U | (∀ e, 0 < (U e : ℍ[ℝ]).re) ∧ crd g U ∈ Pz g '' Rg m A B}

/-- Density of Haar measure on the fields. -/
noncomputable def rh (g : ℝ) (ζ : WF m) : ℝ≥0∞ := ENNReal.ofReal (Dj g ζ) * ∏ i, dgi g fun c => Pz g ζ (i, c)

theorem QQ_crd (hg : 0 < g) {U : Edge m → SU2} (h : ∀ e, 0 < (U e : ℍ[ℝ]).re) : QQ g (crd g U).ofLp = U := by
  funext e; apply Subtype.ext
  have n1 : ‖(U e : ℍ[ℝ])‖ = 1 := norm_eq_of_mem_sphere _
  have x : iq (g • fun c => (crd g U).ofLp (e, c)) = (U e : ℍ[ℝ]).im := by
    rw [← iq_co (q := (U e : ℍ[ℝ]).im) rfl]; congr 1; funext c
    change g * (g⁻¹ * co c (U e : ℍ[ℝ])) = _
    rw [mul_inv_cancel_left₀ hg.ne', co_im]
  unfold QQ
  rw [Qs_coe (by rw [← norm_iq', x]; exact (im_norm_le _).trans n1.le)]
  exact (congrArg qs x).trans (qs_of_unit n1 (h e).le)

theorem crd_cfg (hg : 0 < g) {ζ : WF m} (h : Sm g ζ) : crd g (cfg g ζ) = Pz g ζ := by
  ext ⟨e, c⟩
  change g⁻¹ * co c (cfg g ζ e : ℍ[ℝ]) = g⁻¹ * co c (Pw g ζ e)
  rw [(cfg_coe hg h e).1]

section small
variable (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1)
include hm hg hA hB hs

theorem mem_Or {U : Edge m → SU2} : U ∈ Or g A B ↔ ∃ ζ ∈ Rg m A B, U = cfg g ζ := by
  constructor
  · rintro ⟨h1, ζ, hζ, h2⟩
    exact ⟨ζ, hζ, by rw [← QQ_crd hg h1, ← h2]; rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    have S := Sm_of hm hg hA hB hs hζ
    exact ⟨fun e => by rw [(cfg_coe hg S e).1]; linarith [(Pw_near hg S e).2.2], ζ, hζ, (crd_cfg hg S).symm⟩

theorem measurableSet_Or : MeasurableSet (Or (m := m) g A B) := by
  refine MeasurableSet.inter ?_ (measurable_crd (chart_vol hm hg hA hB hs).2.1)
  have : {U : Edge m → SU2 | ∀ e, 0 < (U e : ℍ[ℝ]).re} = ⋂ e, {U | 0 < (U e : ℍ[ℝ]).re} := by ext; simp
  change MeasurableSet {U : Edge m → SU2 | ∀ e, 0 < (U e : ℍ[ℝ]).re}
  rw [this]
  exact MeasurableSet.iInter fun e => (continuous_re.measurable.comp (measurable_link e)) measurableSet_Ioi

theorem chart_int (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {F : (Edge m → SU2) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ U in Or g A B, F U ∂hp ν (Edge m) = ∫⁻ ζ in Rg m A B, rh g ζ * F (cfg g ζ) := by
  obtain ⟨-, mI, -, cv⟩ := chart_vol hm hg hA hB hs
  have mO := measurableSet_Or hm hg hA hB hs
  rw [← lintegral_indicator mO, haar_pi_im ν hg (hF.indicator mO) fun U hU =>
    Set.indicator_of_notMem (fun h => by obtain ⟨i, hi⟩ := hU; exact absurd (h.1 i) (not_lt.2 hi)) _]
  have mp := PiLp.volume_preserving_ofLp (Edge m × Fin 3)
  have mf : Measurable fun y : Edge m × Fin 3 → ℝ => (∏ i, dgi g fun c => y (i, c)) * (Or g A B).indicator F (QQ g y) :=
    (Finset.measurable_prod _ fun i _ => (measurable_dgi g).comp (by fun_prop)).mul ((hF.indicator mO).comp (measurable_QQ g))
  rw [← mp.lintegral_comp mf]
  have e : ∀ x : WF m, (∏ i, dgi g fun c => x.ofLp (i, c)) * (Or g A B).indicator F (QQ g x.ofLp)
      = (Pz g '' Rg m A B).indicator (fun x => (∏ i, dgi g fun c => x.ofLp (i, c)) * F (QQ g x.ofLp)) x := fun x => by
    by_cases hx : x ∈ Pz g '' Rg m A B
    · rw [Set.indicator_of_mem hx]
      obtain ⟨ζ, hζ, rfl⟩ := hx
      have k : QQ g (Pz g ζ).ofLp ∈ Or g A B := (mem_Or hm hg hA hB hs).2 ⟨ζ, hζ, rfl⟩
      rw [Set.indicator_of_mem k]
    · rw [Set.indicator_of_notMem hx]
      by_cases n : ∀ i, nrm (g • fun c => x.ofLp (i, c)) < 1
      · rw [Set.indicator_of_notMem, mul_zero]
        rintro ⟨-, h2⟩
        refine hx ?_
        have : crd g (QQ g x.ofLp) = x := by
          ext ⟨e, c⟩
          change g⁻¹ * co c (QQ g x.ofLp e : ℍ[ℝ]) = _
          unfold QQ; rw [Qs_coe (n e).le, ← co_im, qs_im (iq_re _), co_iq]
          change g⁻¹ * (g * x.ofLp (e, c)) = _
          rw [inv_mul_cancel_left₀ hg.ne']
        rwa [this] at h2
      · obtain ⟨i, hi⟩ := not_forall.1 n
        rw [prod_eq_zero (mem_univ i) (by unfold dgi di; rw [if_neg hi, mul_zero]), zero_mul]
  simp only [e]
  rw [lintegral_indicator mI, cv]
  refine lintegral_congr fun ζ => ?_
  unfold rh; rw [mul_assoc]; rfl

/-- Gauge transformations between two parts of the image. -/
theorem gauge_set {ζ : WF m} (hζ : ζ ∈ Rg m A B) (k : Vx m → SU2) : act k (sB g ζ) ∈ Or g A B ↔
    ∃ ζ' ∈ Rg m A B, ∃ a : SU2, ∀ v, k v = hT g ζ' v * a := by
  have S := Sm_of hm hg hA hB hs hζ
  rw [mem_Or hm hg hA hB hs]
  constructor
  · rintro ⟨ζ', h', e⟩
    have S' := Sm_of hm hg hA hB hs h'
    rw [cfg_eq hg S'] at e
    have : act (fun v => (hT g ζ' v)⁻¹ * k v) (sB g ζ) = sB g ζ' := by
      have : act (fun v => (hT g ζ' v)⁻¹ * k v) (sB g ζ) = act (fun v => (hT g ζ' v)⁻¹) (act k (sB g ζ)) := by
        funext e; simp [act, mul_assoc]
      rw [this, e]; funext e; simp [act, mul_assoc]
    have u := sB_unique hm hg S S' this
    exact ⟨ζ', h', (hT g ζ' 0)⁻¹ * k 0, fun v => by rw [u 0 v]; group⟩
  · rintro ⟨ζ', h', a, hk⟩
    have S' := Sm_of hm hg hA hB hs h'
    obtain ⟨b1, b2⟩ := mk_spec (b := fun e => rq a (bq ζ e)) (t := tq ζ') (fun e => rq_re a (bq_re ζ e))
      (rq_dvg a (bq_re ζ) fun c => bq_dvg c ζ) (tq_re ζ') (tq_sum ζ')
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = mk (fun e => rq a (bq ζ e)) (tq ζ') := ⟨_, rfl⟩
    rw [← hξ] at b1 b2
    have hx : ξ ∈ Rg m A B := by
      refine ⟨by rw [b1, Cl_rq a (bq_re ζ)]; exact hζ.1, ?_⟩
      have : Gd ξ = Gd ζ' := by unfold Gd; rw [b2]
      rw [this]; exact h'.2
    have Sx := Sm_of hm hg hA hB hs hx
    refine ⟨ξ, hx, ?_⟩
    rw [cfg_eq hg Sx, ← sB_rot hg S Sx a fun e => by rw [b1]]
    have : hT g ξ = hT g ζ' := by unfold hT; rw [b2]
    rw [this]; funext e; simp [act, hk, mul_assoc]

end small

/-- Configurations with a transverse representative of energy at most `A`. -/
def SA (g A : ℝ) : Set (Edge m → SU2) := {U | ∃ k : Vx m → SU2, ∃ ζ ∈ Rg m A 0, act k U = sB g ζ}

theorem zero_mem_Rg (hA : 0 ≤ A) (hB : 0 ≤ B) : (0 : WF m) ∈ Rg m A B := by
  have b : bq (0 : WF m) = fun _ => 0 := by
    funext e; have := bq_line (0 : WF m) 0 (-1) e; simpa using this
  have t : tq (0 : WF m) = fun _ => 0 := by
    funext e; have := tq_line (0 : WF m) 0 (-1) e; simpa using this
  refine ⟨?_, ?_⟩
  · rw [b]; unfold Cl cw; simp [co_zero, curl_eq, hA]
  · unfold Gd; rw [t]; simp [hB]

theorem flat (ζ : WF m) : ∃ ξ : WF m, bq ξ = bq ζ ∧ Gd ξ = 0 := by
  obtain ⟨b1, b2⟩ := mk_spec (b := bq ζ) (t := fun _ => 0) (bq_re ζ) (fun c => bq_dvg c ζ) (by simp) (by simp)
  exact ⟨_, b1, by unfold Gd; rw [b2]; simp⟩

theorem measurable_rh : Measurable (rh (m := m) g) := by
  unfold rh
  refine measurable_Dj.ennreal_ofReal.mul (Finset.measurable_prod _ fun i _ => ?_)
  have cPs : Measurable fun ζ : WF m => fun c => Pz g ζ (i, c) := by
    refine measurable_pi_lambda _ fun c => ?_
    have ct : ∀ v, Continuous fun ζ : WF m => tq ζ v := fun v => by
      obtain ⟨L, h⟩ := lin_of_line (fun ζ : WF m => tq ζ v) fun ζ h s => tq_line ζ h s v
      exact L.continuous.congr h
    have cb : ∀ v, Continuous fun ζ : WF m => bq ζ v := fun v => by
      obtain ⟨L, h⟩ := lin_of_line (fun ζ : WF m => bq ζ v) fun ζ h s => bq_line ζ h s v
      exact L.continuous.congr h
    have : Continuous fun ζ : WF m => Pw g ζ i := by
      unfold Pw
      exact ((continuous_qs.comp ((ct _).const_smul g)).mul (continuous_qs.comp ((cb _).const_smul g))).mul
        (continuous_star.comp (continuous_qs.comp ((ct _).const_smul g)))
    exact (((co_cont c).comp this).measurable).const_mul _
  exact (measurable_dgi g).comp cPs

theorem rh_pos (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) {ζ : WF m} (hζ : ζ ∈ Rg m A B) :
    rh g ζ ≠ 0 := by
  have S := Sm_of hm hg hA hB hs hζ
  have a := ((chart_vol hm hg hA hB hs).2.2.1 ζ hζ).1
  unfold rh
  refine mul_ne_zero (by simpa using a) (prod_ne_zero_iff.2 fun e _ => ?_)
  have n := (cfg_coe hg S e).2
  have n' : nrm (g • fun c => Pz g ζ (e, c)) < 1 := by linarith [S.1 e]
  unfold dgi di
  rw [if_pos n']
  have j : 0 < jg g := by unfold jg; positivity
  refine mul_ne_zero (by simpa using j) ?_
  have : 0 < √(1 - nrm (g • fun c => Pz g ζ (e, c)) ^ 2) := Real.sqrt_pos.2 (by nlinarith [nrm_nonneg (g • fun c => Pz g ζ (e, c))])
  simpa using this

theorem Or_pos (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1)
    (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] : hp ν (Edge m) (Or g A B) ≠ 0 := by
  have c := chart_int hm hg hA.le hB.le hs ν (F := fun _ => 1) measurable_const
  rw [setLIntegral_one] at c
  rw [c]
  simp only [mul_one]
  rw [Ne, setLIntegral_eq_zero_iff Rg_closed.measurableSet measurable_rh]
  intro h
  have nul : volume (Rg m A B) = 0 := by
    refine measure_mono_null (fun ζ hζ => ?_) (ae_iff.1 h)
    simp only [Set.mem_setOf_eq, Classical.not_imp]
    exact ⟨hζ, rh_pos hm hg hA.le hB.le hs hζ⟩
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := exists_forms m
  have op : IsOpen {ζ : WF m | Cl (bq ζ) < A ∧ Gd ζ < B} := by
    simp only [hL, hL']
    have c1 : Continuous fun ζ : WF m => ∑ i, L i ζ ^ 2 := by fun_prop
    have c2 : Continuous fun ζ : WF m => ∑ i, L' i ζ ^ 2 := by fun_prop
    exact (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  have z := zero_mem_Rg (m := m) (A := 0) (B := 0) le_rfl le_rfl
  have : 0 < volume {ζ : WF m | Cl (bq ζ) < A ∧ Gd ζ < B} := op.measure_pos _ ⟨(0 : WF m), (show _ ∧ _ from ⟨z.1.trans_lt hA, z.2.trans_lt hB⟩)⟩
  exact this.ne' (measure_mono_null (fun ζ (hζ : Cl (bq ζ) < A ∧ Gd ζ < B) => (show _ ∧ _ from ⟨hζ.1.le, hζ.2.le⟩)) nul)


theorem Or_sub (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) :
    Or g A B ⊆ SA (m := m) g A := fun U hU => by
  obtain ⟨ζ, hζ, rfl⟩ := (mem_Or hm hg hA hB hs).1 hU
  obtain ⟨ξ, h1, h2⟩ := flat ζ
  have : sB g ζ = sB g ξ := by unfold sB; rw [h1]
  refine ⟨fun w => (hT g ζ w)⁻¹, ξ, (show _ ∧ _ from ⟨by rw [h1]; exact hζ.1, h2.le⟩), ?_⟩
  rw [cfg_eq hg (Sm_of hm hg hA hB hs hζ), act_mul', ← this]
  funext e; simp [act]

/-- **Integration over orbits.** -/
theorem orbit_int (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1)
    (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] : MeasurableSet (SA (m := m) g A) ∧
    ∃ v : ℝ≥0∞, v ≠ 0 ∧ v ≠ ⊤ ∧ ∀ F : (Edge m → SU2) → ℝ≥0∞, Measurable F → (∀ h U, F (act h U) = F U) →
      v * ∫⁻ U in SA g A, F U ∂hp ν (Edge m) = ∫⁻ ζ in Rg m A B, rh g ζ * F (sB g ζ) := by
  haveI := haar_right ν
  have mO := measurableSet_Or (m := m) hm hg hA.le hB.le hs
  have pv : ∀ ζ ∈ Rg m A B, oc ν (Or g A B) (sB g ζ) = oc ν (Or g A B) (sB g (0 : WF m)) := fun ζ hζ => by
    unfold oc
    refine lintegral_congr fun k => ?_
    have rep : act k (sB g ζ) ∈ Or g A B ↔ act k (sB g (0 : WF m)) ∈ Or g A B := by
      rw [gauge_set hm hg hA.le hB.le hs hζ, gauge_set hm hg hA.le hB.le hs (zero_mem_Rg hA.le hB.le)]
    by_cases h : act k (sB g ζ) ∈ Or g A B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (rep.1 h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (rep.2 h')]
  have pS : ∀ U ∈ SA (m := m) g A, oc ν (Or g A B) U = oc ν (Or g A B) (sB g (0 : WF m)) := by
    rintro U ⟨k, ζ, hζ, e⟩
    rw [← oc_inv ν mO k, e]; exact pv ζ (show _ ∧ _ from ⟨hζ.1, hζ.2.trans hB.le⟩)
  have pO : ∀ U : Edge m → SU2, U ∉ SA g A → oc ν (Or g A B) U = 0 := fun U hU => by
    unfold oc
    have : ∀ k, (Or g A B).indicator (1 : (Edge m → SU2) → ℝ≥0∞) (act k U) = 0 := fun k =>
      Set.indicator_of_notMem (fun h => by
        obtain ⟨k', ζ, hζ, e⟩ := Or_sub hm hg hA.le hB.le hs h
        exact hU ⟨_, ζ, hζ, by rw [act_mul'] at e; exact e⟩) _
    simp [this]
  obtain ⟨mS, v0, vt, main⟩ := oc_main ν mO pS pO (Or_pos hm hg hA hB hs ν)
  refine ⟨mS, _, v0, vt, fun F mF iF => ?_⟩
  rw [main F mF iF, chart_int hm hg hA.le hB.le hs ν mF]
  refine setLIntegral_congr_fun Rg_closed.measurableSet fun ζ hζ => ?_
  rw [cfg_eq hg (Sm_of hm hg hA.le hB.le hs hζ), iF]

end P4
