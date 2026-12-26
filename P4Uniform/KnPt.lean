import P4Uniform.KnExp
import P4Uniform.KnDen
import P4Uniform.KnTail

/-!
# The Wilson kernel in the transverse chart, pointwise
-/

open MeasureTheory ENNReal Finset Quaternion Metric

namespace P4
variable {m : ℕ} {g A B : ℝ} (n : NC m)

/-- The point with the given coordinates. -/
def tri (x x' : XX m) (y : TY m) : S3p m := Sum.elim x (Sum.elim x' y)

theorem qA (x x' : XX m) (y : TY m) (e : Edge m) : (iq fun c => LA n e (cl3 c (tri x x' y))) = bq (Md n x 0) e := by
  unfold bq; congr 1; funext c; rw [bl_Md]; rfl
theorem qB (x x' : XX m) (y : TY m) (e : Edge m) : (iq fun c => LB n e (cl3 c (tri x x' y))) = bq (Md n x' y) e := by
  unfold bq; congr 1; funext c; rw [bl_Md]; rfl
theorem qT (x x' : XX m) (y : TY m) (v : Vx m) : (iq fun c => LT n v (cl3 c (tri x x' y))) = tq (Md n x' y) v := by
  unfold tq; congr 1; funext c; rw [tl_Md]; rfl

theorem iq_neg (x : Fin 3 → ℝ) : (iq fun c => -x c) = -iq x := by ext <;> simp [iq]

theorem qs_neg {p : ℍ[ℝ]} (h : p.re = 0) : qs (-p) = star (qs p) := by
  unfold qs sg; rw [norm_neg]; ext <;> simp [h]

/-- Field of a slot of a face. -/
theorem qL_face (x x' : XX m) (y : TY m) (f : Face m) (i : Fin 2) (j : Fin 4) : qL n (.inl (f, i)) j (tri x x' y)
    = sgn j • (if i = 0 then bq (Md n x 0) (fedge f j) else bq (Md n x' y) (fedge f j)) := by
  unfold qL
  have : (fun c => Lt n (.inl (f, i)) j (cl3 c (tri x x' y))) = fun c => sgn j * (if i = 0 then LA n (fedge f j) else LB n (fedge f j)) (cl3 c (tri x x' y)) := rfl
  rw [this, iq_smul]
  split_ifs
  · rw [qA]
  · rw [qB]

theorem qL_link (x x' : XX m) (y : TY m) (e : Edge m) : qL n (.inr e) 0 (tri x x' y) = tq (Md n x' y) (src e)
    ∧ qL n (.inr e) 1 (tri x x' y) = bq (Md n x' y) e ∧ qL n (.inr e) 2 (tri x x' y) = -tq (Md n x' y) (tgt e)
    ∧ qL n (.inr e) 3 (tri x x' y) = -bq (Md n x 0) e :=
  ⟨qT n x x' y _, qB n x x' y _, by rw [← qT n x x' y, ← iq_neg]; rfl, by rw [← qA n x x' y, ← iq_neg]; rfl⟩

theorem face_word {ζ : WF m} (hg : 0 < g) (S : Sm g ζ) (f : Face m) : vS (face (sB g ζ) f)
    = 1 - (qs (g • sgn 0 • bq ζ (fedge f 0)) * qs (g • sgn 1 • bq ζ (fedge f 1)) * qs (g • sgn 2 • bq ζ (fedge f 2)) * qs (g • sgn 3 • bq ζ (fedge f 3))).re := by
  have c := fun e => (sB_coe hg S e).2
  have r := fun e => smul_re0 (g := g) (bq_re ζ e)
  unfold vS face
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, coe_inv_star, coe_inv_star, c, c, c, c]
  have s0 : sgn 0 = 1 := rfl
  have s1 : sgn 1 = 1 := rfl
  have s2 : sgn 2 = -1 := rfl
  have s3 : sgn 3 = -1 := rfl
  rw [s0, s1, s2, s3, one_smul, one_smul, neg_one_smul, neg_one_smul, smul_neg, smul_neg, qs_neg (r _), qs_neg (r _)]

theorem wS_act (h : Vx m → SU2) (U : Edge m → SU2) : wS g (act h U) = wS g U := wS_inv g h U

theorem sum_Wo (F : Wo m → ℝ) : ∑ w, F w = ∑ f, (F (.inl (f, 0)) + F (.inl (f, 1))) + ∑ e, F (.inr e) := by
  rw [Fintype.sum_sum_type (α₁ := Face m × Fin 2), Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]

variable (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1)
include hm hg hA hB hs

/-- The kernel in the chart. -/
theorem ker_chart (hc : 0 < cb g) {x x' : XX m} {y : TY m} (hx : Qx n x ≤ A) (hx' : Qx n x' ≤ A) (hy : ∑ t, y t ^ 2 ≤ B) :
    ker (kS g) (wS g) (sX n g x) (cfg g (Md n x' y))
      = ENNReal.ofReal ((cb g ^ Fintype.card (Edge m))⁻¹ * Real.exp (-∑ w, ww w * (wv n g w (tri x x' y) / g ^ 2))) := by
  have S : Sm g (Md n x 0) := Sm_of hm hg hA hB hs ((mem_Rg n x 0).2 ⟨hx, by simpa using hB⟩)
  have S' : Sm g (Md n x' y) := Sm_of hm hg hA hB hs ((mem_Rg n x' y).2 ⟨hx', hy⟩)
  have a1 : ∀ f, vS (face (sX n g x) f) = wv n g (.inl (f, 0)) (tri x x' y) := fun f => by
    unfold sX wv; rw [face_word hg S]; simp only [qL_face, if_true]
  have a2 : ∀ f, vS (face (sB g (Md n x' y)) f) = wv n g (.inl (f, 1)) (tri x x' y) := fun f => by
    unfold wv; rw [face_word hg S']; simp only [qL_face]; rfl
  have a3 : ∀ e, vS (cfg g (Md n x' y) e * (sX n g x e)⁻¹) = wv n g (.inr e) (tri x x' y) := fun e => by
    obtain ⟨h0, h1, h2, h3⟩ := qL_link n x x' y e
    unfold wv vS sX
    rw [h0, h1, h2, h3, Metric.unitSphere.coe_mul, coe_inv_star, (cfg_coe hg S' e).1, (sB_coe hg S e).2, smul_neg, smul_neg,
      qs_neg (smul_re0 (tq_re _ _)), qs_neg (smul_re0 (bq_re _ _))]
    rfl
  have k1 : ∀ e, kS g (cfg g (Md n x' y) e * (sX n g x e)⁻¹) = ENNReal.ofReal ((cb g)⁻¹ * Real.exp (-(wv n g (.inr e) (tri x x' y) / g ^ 2))) := fun e => by
    rw [← a3]; unfold kS lw vS; congr 1; rw [div_eq_inv_mul]
  unfold ker
  rw [show wS g (cfg g (Md n x' y)) = wS g (sB g (Md n x' y)) by rw [cfg_eq hg S', wS_act]]
  unfold wS
  simp only [k1, a1, a2]
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ => by positivity, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, inv_pow]
  have : ∀ a b c d : ℝ, Real.exp a * (d * Real.exp b) * Real.exp c = d * Real.exp (a + b + c) := fun a b c d => by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [this]
  congr 2
  rw [sum_Wo]
  simp only [sum_add_distrib, ww, one_mul, sum_neg_distrib, ← mul_sum, ← sum_div]
  ring

omit hm hg hA hB hs in
/-- Logarithm of the relative density of the chart. -/
noncomputable def lr (g : ℝ) (ζ : WF m) : ℝ := Real.log ((rh g ζ).toReal / jg g ^ Fintype.card (Edge m))

omit hm hg hA hB hs in
theorem measurable_lr : Measurable (lr (m := m) g) := Real.measurable_log.comp (measurable_rh.ennreal_toReal.div_const _)

theorem rh_lr {ζ : WF m} (hζ : ζ ∈ Rg m A B) : rh g ζ = ENNReal.ofReal (jg g ^ Fintype.card (Edge m) * Real.exp (lr g ζ)) ∧
      |lr g ζ| ≤ 50000000 * g ^ 2 * T2 ζ := by
  obtain ⟨l, h1, h2⟩ := rh_den hm hg hA hB hs hζ
  have j0 : 0 < jg g ^ Fintype.card (Edge m) := by unfold jg; positivity
  have : lr g ζ = l := by
    unfold lr
    rw [h1, ENNReal.toReal_ofReal (by positivity), mul_div_cancel_left₀ _ j0.ne', Real.log_exp]
  rw [this]; exact ⟨h1, h2⟩

omit hm hg hA hB hs in
/-- The logarithm of the kernel relative to the Gaussian one; `l` is the logarithm of the orbit density. -/
noncomputable def rhoW (g : ℝ) (l : XX m → ℝ) (s : S3p m) : ℝ :=
  (l (fun j => s (.inl j)) - l (fun j => s (.inr (.inl j)))) / 2 + lr g (Md n (fun j => s (.inr (.inl j))) fun t => s (.inr (.inr t)))
    + (N3 n s / 2 - ∑ w, ww w * (wv n g w s / g ^ 2))

/-- **The exponent**: cubic term and remainder. -/
theorem rhoW_exp {l : XX m → ℝ} (hl : ∀ x, |l x| ≤ 50000000 * g ^ 2 * (∑ j, x j ^ 2 + m ^ 3)) {x x' : XX m} {y : TY m}
    (hx : Qx n x ≤ A) (hx' : Qx n x' ≤ A) (hy : ∑ t, y t ^ 2 ≤ B) :
    |rhoW n g l (tri x x' y) - g * (QC n hm).P (tri x x' y)| ≤ 200000000 * g ^ 2 * ((QR n hm).U (tri x x' y) + KK * m ^ 3) := by
  have S : Sm g (Md n x 0) := Sm_of hm hg hA hB hs ((mem_Rg n x 0).2 ⟨hx, by simpa using hB⟩)
  have hR := (mem_Rg n x' y).2 ⟨hx', hy⟩
  have S' : Sm g (Md n x' y) := Sm_of hm hg hA hB hs hR
  have sq : ∀ j, ‖sgn j‖ = 1 := fun j => by fin_cases j <;> simp [sgn]
  have small : ∀ w j, ‖g • qL n w j (tri x x' y)‖ ≤ 1 := by
    rintro (⟨f, i⟩ | e) j
    · rw [qL_face, smul_comm, norm_smul, sq, one_mul]
      split_ifs
      · exact (sB_coe hg S _).1.trans (by norm_num)
      · exact (sB_coe hg S' _).1.trans (by norm_num)
    · obtain ⟨h0, h1, h2, h3⟩ := qL_link n x x' y e
      fin_cases j
      · exact (congrArg _ (congrArg _ h0)).trans_le ((S'.2.1 _).trans (by norm_num))
      · exact (congrArg _ (congrArg _ h1)).trans_le ((sB_coe hg S' _).1.trans (by norm_num))
      · refine (congrArg _ (congrArg _ h2)).trans_le ?_
        rw [smul_neg, norm_neg]; exact (S'.2.1 _).trans (by norm_num)
      · refine (congrArg _ (congrArg _ h3)).trans_le ?_
        rw [smul_neg, norm_neg]; exact (sB_coe hg S _).1.trans (by norm_num)
  have E := expo n hm hg (tri x x' y) small
  have L := (rh_lr hm hg hA hB hs hR).2
  -- the squares are part of `U`
  have UU : ∑ j, x j ^ 2 + (∑ j, x' j ^ 2 + ∑ v, ‖tq (Md n x' y) v‖ ^ 2) ≤ (QR n hm).U (tri x x' y) := by
    have a1 : ∑ j, x j ^ 2 = ∑ c, ∑ e, LA n e (cl3 c (tri x x' y)) ^ 2 := by
      rw [← N2_Md n x 0, sum_comm]; unfold N2; exact sum_congr rfl fun e _ => by rw [← qA n x x' y, norm_iq]
    have a2 : ∑ j, x' j ^ 2 = ∑ c, ∑ e, LB n e (cl3 c (tri x x' y)) ^ 2 := by
      rw [← N2_Md n x' y, sum_comm]; unfold N2; exact sum_congr rfl fun e _ => by rw [← qB n x x' y, norm_iq]
    have a3 : ∑ v, ‖tq (Md n x' y) v‖ ^ 2 = ∑ c, ∑ v, LT n v (cl3 c (tri x x' y)) ^ 2 := by
      rw [sum_comm]; exact sum_congr rfl fun e _ => by rw [← qT n x x' y, norm_iq]
    rw [a1, a2, a3, ← sum_add_distrib, ← sum_add_distrib]
    unfold Qua.U
    refine sum_le_sum fun c _ => ?_
    rw [sum_site]
    have z : ∀ F : ℝ, F ^ 2 ≤ F ^ 4 + F ^ 2 := fun F => le_add_of_nonneg_left (by positivity)
    exact add_le_add (sum_le_sum fun e _ => z _) (add_le_add (sum_le_sum fun e _ => z _) (sum_le_sum fun e _ => z _))
  have T : T2 (Md n x' y) = ∑ v, ‖tq (Md n x' y) v‖ ^ 2 + ∑ j, x' j ^ 2 := by unfold T2; rw [N2_Md]
  have l1 := hl x
  have l2 := hl x'
  rw [T] at L
  have p1 : 0 ≤ ∑ j, x j ^ 2 := by positivity
  have p2 : 0 ≤ ∑ j, x' j ^ 2 := by positivity
  have p3 : 0 ≤ ∑ v, ‖tq (Md n x' y) v‖ ^ 2 := by positivity
  have p4 : (0 : ℝ) ≤ m ^ 3 := by positivity
  have g2 : 0 ≤ g ^ 2 := sq_nonneg g
  have tot : |l x| / 2 + |l x'| / 2 + |lr g (Md n x' y)| + 1560 * g ^ 2 * (QR n hm).U (tri x x' y)
      ≤ 200000000 * g ^ 2 * ((QR n hm).U (tri x x' y) + KK * m ^ 3) := by
    have k : (1 : ℝ) ≤ KK := by unfold KK; norm_num
    have : (m : ℝ) ^ 3 ≤ KK * m ^ 3 := le_mul_of_one_le_left p4 k
    have q1 : g ^ 2 * (m : ℝ) ^ 3 ≤ g ^ 2 * (KK * m ^ 3) := mul_le_mul_of_nonneg_left this g2
    have q2 := mul_le_mul_of_nonneg_left UU g2
    have r1 := mul_nonneg g2 p1; have r2 := mul_nonneg g2 p2; have r3 := mul_nonneg g2 p3
    have r4 := mul_nonneg g2 p4
    nlinarith
  refine le_trans ?_ tot
  have e : rhoW n g l (tri x x' y) - g * (QC n hm).P (tri x x' y) = l x / 2 - l x' / 2 + lr g (Md n x' y)
      - (∑ w, ww w * (wv n g w (tri x x' y) / g ^ 2) - (N3 n (tri x x' y) / 2 - g * (QC n hm).P (tri x x' y))) := by
    unfold rhoW; dsimp only [tri, Sum.elim_inl, Sum.elim_inr]; ring
  rw [e]
  have u1 := abs_le.1 (le_refl |l x|); have u2 := abs_le.1 (le_refl |l x'|); have u3 := abs_le.1 (le_refl |lr g (Md n x' y)|)
  have u4 := abs_le.1 E
  rw [abs_le]; constructor <;> linarith [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2, u4.1, u4.2]

omit hm hg hA hB hs in
theorem measurable_rhoW {l : XX m → ℝ} (hl : Measurable l) : Measurable (rhoW n g l) := by
  have q : ∀ w j, Continuous fun s : S3p m => qL n w j s := fun w j => by
    have : ∀ c, Continuous fun s : S3p m => Lt n w j (cl3 c s) := fun c =>
      (LinearMap.continuous_of_finiteDimensional _).comp (continuous_pi fun i => by rcases i with i | i | i <;> exact continuous_apply _)
    exact continuous_iq.comp (continuous_pi this)
  have w : ∀ w, Measurable fun s : S3p m => wv n g w s := fun w => by
    have k : ∀ j, Continuous fun s => qs (g • qL n w j s) := fun j => continuous_qs.comp ((q w j).const_smul g)
    exact (continuous_const.sub (continuous_re.comp ((((k 0).mul (k 1)).mul (k 2)).mul (k 3)))).measurable
  have mM : Measurable fun s : S3p m => Md n (fun j => s (.inr (.inl j))) fun t => s (.inr (.inr t)) :=
    ((cont_Md n).comp (by fun_prop : Continuous fun s : S3p m => ((fun j => s (.inr (.inl j)) : XX m), (fun t => s (.inr (.inr t)) : TY m)))).measurable
  have mN : Measurable (N3 n) := by unfold N3 Nsq; fun_prop
  unfold rhoW
  exact (((hl.comp (by fun_prop)).sub (hl.comp (by fun_prop))).div_const 2 |>.add (measurable_lr.comp mM)).add
    ((mN.div_const 2).sub (Finset.measurable_sum _ fun i _ => ((w i).div_const _).const_mul _))

end P4
