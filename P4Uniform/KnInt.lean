import P4Uniform.KnLnk
import P4Uniform.Eigen

/-!
# The Wilson transfer in the transverse chart: integral formula
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4
variable {m : ℕ} {g A B : ℝ} (n : NC m)

theorem SA_act (h : Vx m → SU2) (U : Edge m → SU2) : act h U ∈ SA g A ↔ U ∈ SA g A := by
  constructor
  · rintro ⟨k, ζ, hζ, e⟩; exact ⟨_, ζ, hζ, by rw [act_mul'] at e; exact e⟩
  · rintro ⟨k, ζ, hζ, e⟩
    refine ⟨fun v => k v * (h v)⁻¹, ζ, hζ, ?_⟩
    rw [act_mul', ← e]; congr 1; funext v; simp

theorem measurable_Pz : Measurable (Pz (m := m) g) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun p => ?_)
  have ct : ∀ v, Continuous fun ζ : WF m => tq ζ v := fun v => by
    obtain ⟨L, h⟩ := lin_of_line (fun ζ : WF m => tq ζ v) fun ζ h s => tq_line ζ h s v
    exact L.continuous.congr h
  have cb : ∀ v, Continuous fun ζ : WF m => bq ζ v := fun v => by
    obtain ⟨L, h⟩ := lin_of_line (fun ζ : WF m => bq ζ v) fun ζ h s => bq_line ζ h s v
    exact L.continuous.congr h
  have : Continuous fun ζ : WF m => Pw g ζ p.1 := by
    unfold Pw
    exact ((continuous_qs.comp ((ct _).const_smul g)).mul (continuous_qs.comp ((cb _).const_smul g))).mul
      (continuous_star.comp (continuous_qs.comp ((ct _).const_smul g)))
  exact (((co_cont p.2).comp this).measurable).const_mul _

/-- One-link kernel at half the coupling, with the normalizer of the full coupling. -/
noncomputable def kH (g : ℝ) (U : SU2) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(vS U / (2 * g ^ 2))) / cb g)

theorem measurable_kH (g : ℝ) : Measurable (kH g) := by
  unfold kH
  exact ((Real.measurable_exp.comp (measurable_vS.div_const _).neg).div_const _).ennreal_ofReal

theorem conj_link (h : Vx m → SU2) (U V : Edge m → SU2) (e : Edge m) :
    act h V e * (act h U e)⁻¹ = h (src e) * (V e * (U e)⁻¹) * (h (src e))⁻¹ := by simp [act, mul_assoc]

theorem ker_inv (h : Vx m → SU2) (U V : Edge m → SU2) : ker (kS g) (wS g) (act h U) (act h V) = ker (kS g) (wS g) U V := by
  have kk : ∀ x, kS g x = ENNReal.ofReal (Real.exp (-(vS x / g ^ 2)) / cb g) := fun x => rfl
  unfold ker
  simp only [wS_act, conj_link, kk, vS_conj]

/-- Product of the kernels at half the coupling. -/
noncomputable def KH (g : ℝ) (U V : Edge m → SU2) : ℝ≥0∞ := ∏ e, kH g (V e * (U e)⁻¹)

theorem KH_inv (h : Vx m → SU2) (U V : Edge m → SU2) : KH g (act h U) (act h V) = KH g U V := by
  unfold KH kH; simp only [conj_link, vS_conj]

theorem measurable_KH : Measurable fun q : (Edge m → SU2) × (Edge m → SU2) => KH g q.1 q.2 :=
  Finset.measurable_prod _ fun e _ => (measurable_kH g).comp (by fun_prop)

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Integrating an invariant kernel in one variable gives an invariant function. -/
theorem inner_inv {K : (Edge m → SU2) → (Edge m → SU2) → ℝ≥0∞} (mK : Measurable fun q : (Edge m → SU2) × (Edge m → SU2) => K q.1 q.2)
    (iK : ∀ h U V, K (act h U) (act h V) = K U V) {S : Set (Edge m → SU2)} (mS : MeasurableSet S) (iS : ∀ h U, act h U ∈ S ↔ U ∈ S) (h) (U) :
    ∫⁻ V in S, K (act h U) V ∂hp ν (Edge m) = ∫⁻ V in S, K U V ∂hp ν (Edge m) := by
  haveI := haar_right ν
  have mi : Measurable (S.indicator fun V => K (act h U) V) := (mK.comp measurable_prodMk_left).indicator mS
  rw [← lintegral_indicator mS, ← lintegral_indicator mS, ← (mp_act ν h).lintegral_comp mi]
  refine lintegral_congr fun V => ?_
  by_cases hV : V ∈ S
  · rw [Set.indicator_of_mem ((iS h V).2 hV), Set.indicator_of_mem hV, iK]
  · rw [Set.indicator_of_notMem fun h' => hV ((iS h V).1 h'), Set.indicator_of_notMem hV]

theorem kS_le_kH (hc : 0 < cb g) (hg : 0 < g) {U V : Edge m → SU2} {b : ℝ} (h : g ^ 2 * b ≤ ∑ e, vS (V e * (U e)⁻¹)) :
    ∏ e, kS g (V e * (U e)⁻¹) ≤ ENNReal.ofReal (Real.exp (-(b / 2))) * KH g U V := by
  have kk : ∀ x, kS g x = ENNReal.ofReal (Real.exp (-(vS x / g ^ 2)) / cb g) := fun x => rfl
  unfold KH kH
  simp only [kk]
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ => by positivity, ← ENNReal.ofReal_prod_of_nonneg fun e _ => by positivity,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [div_eq_mul_inv _ (cb g), prod_mul_distrib]
  rw [← mul_assoc, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  rw [sum_neg_distrib, sum_neg_distrib, ← sum_div, ← sum_div]
  have g2 : 0 < g ^ 2 := by positivity
  have : b ≤ (∑ e, vS (V e * (U e)⁻¹)) / g ^ 2 := by rw [le_div_iff₀ g2]; linarith
  have e : (∑ e, vS (V e * (U e)⁻¹)) / (2 * g ^ 2) = (∑ e, vS (V e * (U e)⁻¹)) / g ^ 2 / 2 := by field_simp
  rw [e]; linarith

theorem wS_le (U : Edge m → SU2) : wS g U ≤ 1 := by
  unfold wS
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ ∑ f, vS (face U f) := sum_nonneg fun f _ => vS_nonneg _
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg g)

theorem measurable_cfg : Measurable fun ζ : WF m => cfg g ζ := by
  unfold cfg
  exact (measurable_QQ g).comp ((WithLp.measurable_ofLp 2 _).comp measurable_Pz)

theorem split_dbl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {μ' : Measure Y} [SFinite μ'] {p : X → Y → Prop} [∀ x y, Decidable (p x y)]
    (mp : MeasurableSet {q : X × Y | p q.1 q.2}) {F : X → Y → ℝ≥0∞} (mF : Measurable fun q : X × Y => F q.1 q.2) :
    ∫⁻ x, ∫⁻ y, F x y ∂μ' ∂μ = ∫⁻ x, ∫⁻ y, (if p x y then F x y else 0) ∂μ' ∂μ + ∫⁻ x, ∫⁻ y, (if p x y then 0 else F x y) ∂μ' ∂μ := by
  have mI : Measurable fun q : X × Y => if p q.1 q.2 then F q.1 q.2 else 0 := Measurable.ite mp mF measurable_const
  have mI1 : Measurable fun x => ∫⁻ y, (if p x y then F x y else 0) ∂μ' := mI.lintegral_prod_right'
  rw [← lintegral_add_left mI1]
  refine lintegral_congr fun x => ?_
  have mI2 : Measurable fun y => if p x y then F x y else 0 := mI.comp measurable_prodMk_left
  rw [← lintegral_add_left mI2]
  refine lintegral_congr fun y => ?_
  split_ifs <;> simp

/-- Splitting of the integral in the second variable. -/
theorem fib_split (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) (mS : MeasurableSet (SA (m := m) g A)) (x : XX m) {P H : (Edge m → SU2) → ℝ≥0∞}
    (mP : Measurable P) (mH : Measurable H) {e : ℝ≥0∞} (he : e ≠ ⊤) (h1 : ∀ V ∈ SA (m := m) g A \ Or g A B, P V ≤ e * H V)
    (h2 : ∀ x' y, Qx n x' ≤ A → ∑ t, y t ^ 2 ≤ B → ¬ Nl (tri x x' y) ≤ 8 * B → P (cfg g (Md n x' y)) ≤ e * H (cfg g (Md n x' y))) :
    ∃ T, T ≤ e * ∫⁻ V in SA g A, H V ∂hp ν (Edge m) ∧ ∫⁻ V in SA g A, P V ∂hp ν (Edge m) =
      (∫⁻ x' in {x | Qx n x ≤ A}, ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B}, if Nl (tri x x' y) ≤ 8 * B then rh g (Md n x' y) * P (cfg g (Md n x' y)) else 0) + T := by
  have mO : MeasurableSet (Or (m := m) g A B) := measurableSet_Or hm hg hA hB hs
  have sub : Or (m := m) g A B ⊆ SA g A := Or_sub hm hg hA hB hs
  have mA : MeasurableSet {x | Qx n x ≤ A} := measurableSet_le (measurable_Qx n) measurable_const
  have mBB : MeasurableSet {y : TY m | ∑ t, y t ^ 2 ≤ B} := measurableSet_le (by fun_prop) measurable_const
  have ch : ∀ {K : (Edge m → SU2) → ℝ≥0∞}, Measurable K → ∫⁻ V in Or g A B, K V ∂hp ν (Edge m)
      = ∫⁻ x' in {x | Qx n x ≤ A}, ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B}, rh g (Md n x' y) * K (cfg g (Md n x' y)) := fun {K} mK => by
    have mt : Measurable fun ζ : WF m => rh g ζ * K (cfg g ζ) := measurable_rh.mul (mK.comp measurable_cfg)
    rw [chart_int hm hg hA hB hs ν mK, int_Md n mt]
  have sp : ∀ K : (Edge m → SU2) → ℝ≥0∞, ∫⁻ V in SA g A, K V ∂hp ν (Edge m) = ∫⁻ V in Or g A B, K V ∂hp ν (Edge m) + ∫⁻ V in SA g A \ Or g A B, K V ∂hp ν (Edge m) := fun K => by
    have := lintegral_inter_add_diff (μ := hp ν (Edge m)) K (SA g A) mO
    rw [← this, Set.inter_eq_self_of_subset_right sub]
  have mN : MeasurableSet {q : XX m × TY m | Nl (tri x q.1 q.2) ≤ 8 * B} := by
    refine measurableSet_le ?_ measurable_const
    unfold Nl tri; dsimp only [Sum.elim_inl, Sum.elim_inr]; fun_prop
  have mPq : Measurable fun q : XX m × TY m => rh g (Md n q.1 q.2) * P (cfg g (Md n q.1 q.2)) :=
    (measurable_rh.mul (mP.comp measurable_cfg)).comp (cont_Md n).measurable
  refine ⟨(∫⁻ x' in {x | Qx n x ≤ A}, ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B}, if Nl (tri x x' y) ≤ 8 * B then 0 else rh g (Md n x' y) * P (cfg g (Md n x' y)))
    + ∫⁻ V in SA g A \ Or g A B, P V ∂hp ν (Edge m), ?_, ?_⟩
  · rw [sp H, mul_add]
    refine add_le_add ?_ ?_
    · rw [ch mH, ← lintegral_const_mul' _ _ he]
      refine setLIntegral_mono' mA fun x' hx' => ?_
      rw [← lintegral_const_mul' _ _ he]
      refine setLIntegral_mono' mBB fun y hy => ?_
      split_ifs with h
      · exact zero_le
      · rw [mul_left_comm]; exact mul_le_mul_right (h2 x' y hx' hy h) _
    · rw [← lintegral_const_mul' _ _ he]
      exact setLIntegral_mono' (mS.diff mO) h1
  · rw [sp P, ch mP, ← add_assoc]
    congr 1
    exact split_dbl mN mPq

/-- **Integral formula.** The transfer on functions supported on `SA` is the kernel of the chart up to an exponentially small part. -/
theorem ker_int (hm : 1 ≤ m) (hg : 0 < g) (hc : 0 < cb g) (hA : 0 < A) (hAB : A ≤ B) (hB : (m : ℝ) ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) :
    MeasurableSet (SA (m := m) g A) ∧
    ∃ (C : ℝ) (l : XX m → ℝ), 0 < C ∧ Measurable l ∧ (∀ a x, l (adv a x) = l x) ∧
      (∀ x, |l x| ≤ 50000000 * g ^ 2 * (∑ j, x j ^ 2 + m ^ 3)) ∧
      (∀ F : (Edge m → SU2) → ℝ≥0∞, Measurable F → (∀ h U, F (act h U) = F U) →
        ∫⁻ U in SA g A, F U ∂hp ν (Edge m) = ∫⁻ x in {x | Qx n x ≤ A}, ENNReal.ofReal (C * Real.exp (l x)) * F (sX n g x)) ∧
      ∀ Φ : (Edge m → SU2) → (Edge m → SU2) → ℝ≥0∞, Measurable (fun q : (Edge m → SU2) × (Edge m → SU2) => Φ q.1 q.2) →
        (∀ h U V, Φ (act h U) V = Φ U V) → (∀ h U V, Φ U (act h V) = Φ U V) →
        ∃ R : ℝ≥0∞, R ≤ ENNReal.ofReal (Real.exp (-(B / 16))) * ∫⁻ U in SA g A, ∫⁻ V in SA g A, Φ U V * KH g U V ∂hp ν (Edge m) ∂hp ν (Edge m) ∧
          ∫⁻ U in SA g A, ∫⁻ V in SA g A, Φ U V * ker (kS g) (wS g) U V ∂hp ν (Edge m) ∂hp ν (Edge m)
          = (∫⁻ x in {x | Qx n x ≤ A}, ∫⁻ x' in {x | Qx n x ≤ A}, ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B},
              {s : S3p m | Nl s ≤ 8 * B}.indicator (fun s => Φ (sX n g fun j => s (.inl j)) (sX n g fun j => s (.inr (.inl j))) *
                ENNReal.ofReal (√(C * Real.exp (l fun j => s (.inl j))) * √(C * Real.exp (l fun j => s (.inr (.inl j)))) *
                ((jg g / cb g) ^ Fintype.card (Edge m) * Real.exp (rhoW n g l s - N3 n s / 2)))) (tri x x' y)) + R := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB0 : 0 ≤ B := m0.le.trans hB
  have hs' : 10 ^ 9 * g ^ 2 * m * (A + m) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hs
  have hsA : 10 ^ 9 * g ^ 2 * m * A ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hs
  obtain ⟨mS, C, l, Cp, ml, il, bl, main⟩ := orbit_mode n hm hg hA hs' ν
  refine ⟨mS, C, l, Cp, ml, il, bl, main, fun Φ mΦ i1 i2 => ?_⟩
  have mA : MeasurableSet {x | Qx n x ≤ A} := measurableSet_le (measurable_Qx n) measurable_const
  have mBB : MeasurableSet {y : TY m | ∑ t, y t ^ 2 ≤ B} := measurableSet_le (by fun_prop) measurable_const
  have mK := measurable_ker (m := m) g
  have mP : Measurable fun q : (Edge m → SU2) × (Edge m → SU2) => Φ q.1 q.2 * ker (kS g) (wS g) q.1 q.2 := mΦ.mul mK
  have mH : Measurable fun q : (Edge m → SU2) × (Edge m → SU2) => Φ q.1 q.2 * KH g q.1 q.2 := mΦ.mul measurable_KH
  have inv1 : ∀ h U V, Φ (act h U) (act h V) * ker (kS g) (wS g) (act h U) (act h V) = Φ U V * ker (kS g) (wS g) U V := fun h U V => by
    rw [i1, i2, ker_inv]
  have inv2 : ∀ h U V, Φ (act h U) (act h V) * KH g (act h U) (act h V) = Φ U V * KH g U V := fun h U V => by
    rw [i1, i2, KH_inv]
  have mI : ∀ {K : (Edge m → SU2) × (Edge m → SU2) → ℝ≥0∞}, Measurable K → ∀ S : Set (Edge m → SU2), Measurable fun U => ∫⁻ V in S, K (U, V) ∂hp ν (Edge m) :=
    fun mK S => mK.lintegral_prod_right'
  have msX := measurable_sX (g := g) n
  -- far points
  have far : ∀ U V, g ^ 2 * (B / 8) ≤ ∑ e, vS (V e * (U e)⁻¹) → Φ U V * ker (kS g) (wS g) U V ≤ ENNReal.ofReal (Real.exp (-(B / 16))) * (Φ U V * KH g U V) := fun U V h => by
    have := kS_le_kH hc hg h
    rw [show B / 8 / 2 = B / 16 by ring] at this
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    unfold ker
    calc _ ≤ 1 * (∏ e, kS g (V e * (U e)⁻¹)) * 1 := by gcongr <;> exact wS_le _
      _ ≤ _ := by rw [one_mul, mul_one]; exact this
  have ex : ∀ x : XX m, ∃ T, Qx n x ≤ A → T ≤ ENNReal.ofReal (Real.exp (-(B / 16))) * ∫⁻ V in SA g A, Φ (sX n g x) V * KH g (sX n g x) V ∂hp ν (Edge m) ∧
      ∫⁻ V in SA g A, Φ (sX n g x) V * ker (kS g) (wS g) (sX n g x) V ∂hp ν (Edge m) =
      (∫⁻ x' in {x | Qx n x ≤ A}, ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B}, if Nl (tri x x' y) ≤ 8 * B then
        rh g (Md n x' y) * (Φ (sX n g x) (cfg g (Md n x' y)) * ker (kS g) (wS g) (sX n g x) (cfg g (Md n x' y))) else 0) + T := fun x => by
    by_cases hx : Qx n x ≤ A
    · obtain ⟨T, h1, h2⟩ := fib_split n ν hm hg hA.le hB0 hs mS x (P := fun V => Φ (sX n g x) V * ker (kS g) (wS g) (sX n g x) V)
        (H := fun V => Φ (sX n g x) V * KH g (sX n g x) V) (mP.comp measurable_prodMk_left) (mH.comp measurable_prodMk_left)
        (e := ENNReal.ofReal (Real.exp (-(B / 16)))) ENNReal.ofReal_ne_top (fun V hV => by
          have hz : Md n x 0 ∈ Rg m A B := (mem_Rg n x 0).2 ⟨hx, by simpa using hB0⟩
          have t := fibre_tail hm hg hA.le hB0 hs hz hV.1 hV.2
          exact far _ _ (by unfold sX; linarith)) (fun x' y hx' hy hn => by
          have t := link_low n hm hg hA.le hAB hs hx hx' hy
          refine far _ _ ?_
          rw [← sum_div, le_div_iff₀ (by positivity)] at t
          have : g ^ 2 * (B / 8) ≤ g ^ 2 * (Nl (tri x x' y) / 4 - B) := mul_le_mul_of_nonneg_left (by linarith [not_le.1 hn]) (by positivity)
          linarith)
      exact ⟨T, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose T hT using ex
  refine ⟨∫⁻ x in {x | Qx n x ≤ A}, ENNReal.ofReal (C * Real.exp (l x)) * T x, ?_, ?_⟩
  · rw [main _ (mI mH _) (fun h U => inner_inv ν (K := fun U V => Φ U V * KH g U V) mH inv2 mS SA_act h U), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' mA fun x hx => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (hT x hx).1 _
  · rw [main _ (mI mP _) (fun h U => inner_inv ν (K := fun U V => Φ U V * ker (kS g) (wS g) U V) mP inv1 mS SA_act h U)]
    obtain ⟨G, hG⟩ : ∃ G : S3p m → ℝ≥0∞, G = {s : S3p m | Nl s ≤ 8 * B}.indicator (fun s => Φ (sX n g fun j => s (.inl j)) (sX n g fun j => s (.inr (.inl j))) *
                ENNReal.ofReal (√(C * Real.exp (l fun j => s (.inl j))) * √(C * Real.exp (l fun j => s (.inr (.inl j)))) *
                ((jg g / cb g) ^ Fintype.card (Edge m) * Real.exp (rhoW n g l s - N3 n s / 2)))) := ⟨_, rfl⟩
    have p1 : Measurable fun s : S3p m => (fun j => s (.inl j) : XX m) := by fun_prop
    have p2 : Measurable fun s : S3p m => (fun j => s (.inr (.inl j)) : XX m) := by fun_prop
    have mG : Measurable G := by
      rw [hG]
      refine Measurable.indicator ?_ (measurableSet_le (by unfold Nl; fun_prop) measurable_const)
      have mN : Measurable (N3 n) := by unfold N3 Nsq; fun_prop
      have a1 : Measurable fun s : S3p m => Φ (sX n g fun j => s (.inl j)) (sX n g fun j => s (.inr (.inl j))) :=
        mΦ.comp ((msX.comp p1).prodMk (msX.comp p2))
      exact a1.mul (((((ml.comp p1).exp.const_mul C).sqrt.mul ((ml.comp p2).exp.const_mul C).sqrt).mul
        (((measurable_rhoW n ml).sub (mN.div_const 2)).exp.const_mul _)).ennreal_ofReal)
    have mM : Measurable fun x => ∫⁻ x' in {x | Qx n x ≤ A}, ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B}, G (tri x x' y) := by
      have t : Measurable fun q : (XX m × XX m) × TY m => tri q.1.1 q.1.2 q.2 := by
        refine measurable_pi_lambda _ ?_
        rintro (j | j | j)
        · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
        · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
        · exact (measurable_pi_apply j).comp measurable_snd
      have h1 : Measurable fun q : XX m × XX m => ∫⁻ y in {y : TY m | ∑ t, y t ^ 2 ≤ B}, G (tri q.1 q.2 y) := (mG.comp t).lintegral_prod_right'
      exact h1.lintegral_prod_right'
    rw [← hG, ← lintegral_add_left mM]
    refine setLIntegral_congr_fun mA fun x hx => ?_
    have hx' : Qx n x ≤ A := hx
    dsimp only
    rw [(hT x hx).2, mul_add]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun mA fun x' hx2 => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun mBB fun y hy => ?_
    rw [hG, Set.indicator_apply]
    change _ = if Nl (tri x x' y) ≤ 8 * B then _ else _
    by_cases hn : Nl (tri x x' y) ≤ 8 * B
    swap
    · rw [if_neg hn, if_neg hn, mul_zero]
    rw [if_pos hn, if_pos hn]
    change _ = Φ (sX n g x) (sX n g x') * ENNReal.ofReal (√(C * Real.exp (l x)) * √(C * Real.exp (l x')) *
                ((jg g / cb g) ^ Fintype.card (Edge m) * Real.exp (rhoW n g l (tri x x' y) - N3 n (tri x x' y) / 2)))
    have hR := (mem_Rg (A := A) (B := B) n x' y).2 ⟨hx2, hy⟩
    have S := Sm_of hm hg hA.le hB0 hs hR
    rw [ker_chart n hm hg hA.le hB0 hs hc hx' hx2 hy, cfg_eq hg S, i2, sX_eq, (rh_lr hm hg hA.le hB0 hs hR).1]
    have j0 : 0 < jg g := by unfold jg; positivity
    rw [mul_left_comm (ENNReal.ofReal _) (Φ _ _), mul_left_comm (ENNReal.ofReal _) (Φ _ _)]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have q1 : √(C * Real.exp (l x)) * √(C * Real.exp (l x')) = C * Real.exp ((l x + l x') / 2) := by
      rw [← Real.sqrt_mul (by positivity), show C * Real.exp (l x) * (C * Real.exp (l x')) = (C * Real.exp ((l x + l x') / 2)) ^ 2 by
        rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((l x + l x') / 2) = l x + l x' by push_cast; ring, Real.exp_add]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [q1, div_pow]
    have q2 : rhoW n g l (tri x x' y) - N3 n (tri x x' y) / 2 = (l x - l x') / 2 + lr g (Md n x' y) - ∑ w, ww w * (wv n g w (tri x x' y) / g ^ 2) := by
      unfold rhoW; dsimp only [tri, Sum.elim_inl, Sum.elim_inr]; ring
    rw [q2]
    have q3 : Real.exp (l x) * Real.exp (lr g (Md n x' y)) * Real.exp (-∑ w, ww w * (wv n g w (tri x x' y) / g ^ 2))
        = Real.exp ((l x + l x') / 2) * Real.exp ((l x - l x') / 2 + lr g (Md n x' y) - ∑ w, ww w * (wv n g w (tri x x' y) / g ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = C * jg g ^ Fintype.card (Edge m) * (cb g ^ Fintype.card (Edge m))⁻¹ * (Real.exp (l x) * Real.exp (lr g (Md n x' y)) * Real.exp (-∑ w, ww w * (wv n g w (tri x x' y) / g ^ 2))) := by ring
      _ = _ := by rw [q3]; ring

end P4
