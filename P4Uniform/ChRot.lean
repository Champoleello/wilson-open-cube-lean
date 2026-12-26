import P4Uniform.ChUniq

/-!
# Constant rotations and construction of fields; the configuration of a field
-/

open Quaternion Finset

namespace P4
variable {m : ℕ} {g A B : ℝ}

/-- Field with given transverse and vertex parts. -/
noncomputable def mk (b : Edge m → ℍ[ℝ]) (t : Vx m → ℍ[ℝ]) : WF m :=
  WithLp.toLp 2 fun p => co p.2 (b p.1 + (t (src p.1) - t (tgt p.1)))

theorem co_sum {ι : Type*} (c : Fin 3) (s : Finset ι) (f : ι → ℍ[ℝ]) : co c (∑ i ∈ s, f i) = ∑ i ∈ s, co c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [co_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, co_add, ih]

theorem mk_spec {b : Edge m → ℍ[ℝ]} {t : Vx m → ℍ[ℝ]} (b0 : ∀ e, (b e).re = 0) (hb : ∀ c v, dvg (cw c b) v = 0)
    (t0 : ∀ v, (t v).re = 0) (ht : ∑ v, t v = 0) : bq (mk b t) = b ∧ tq (mk b t) = t := by
  have s : ∀ c, tl (cc c (mk b t)) = (fun v => co c (t v)) ∧ bl (cc c (mk b t)) = cw c b := fun c =>
    split_unique (by rw [← co_sum, ht, co_zero]) (hb c) fun e => by
      change co c (b e + (t (src e) - t (tgt e))) = _
      rw [co_add, co_sub]; rfl
  constructor
  · funext e; unfold bq; rw [← iq_co (b0 e)]; congr 1; funext c; rw [(s c).2]; rfl
  · funext v; unfold tq; rw [← iq_co (t0 v)]; congr 1; funext c; rw [(s c).1]

/-- Conjugation. -/
noncomputable def rq (a : SU2) (q : ℍ[ℝ]) : ℍ[ℝ] := a * q * star (a : ℍ[ℝ])

theorem rq_add (a : SU2) (p q : ℍ[ℝ]) : rq a (p + q) = rq a p + rq a q := by unfold rq; noncomm_ring
theorem rq_sub (a : SU2) (p q : ℍ[ℝ]) : rq a (p - q) = rq a p - rq a q := by unfold rq; noncomm_ring
theorem rq_smul (a : SU2) (s : ℝ) (q : ℍ[ℝ]) : rq a (s • q) = s • rq a q := by unfold rq; simp
theorem rq_zero (a : SU2) : rq a 0 = 0 := by unfold rq; simp
theorem rq_sum {ι : Type*} (a : SU2) (s : Finset ι) (f : ι → ℍ[ℝ]) : rq a (∑ i ∈ s, f i) = ∑ i ∈ s, rq a (f i) := by
  unfold rq; rw [mul_sum, sum_mul]
theorem unit_mul_star (a : SU2) : (a : ℍ[ℝ]) * star (a : ℍ[ℝ]) = 1 := by
  rw [← coe_inv_star, ← Metric.unitSphere.coe_mul, mul_inv_cancel]; rfl
theorem norm_rq (a : SU2) (q : ℍ[ℝ]) : ‖rq a q‖ = ‖q‖ := by
  have : ‖(a : ℍ[ℝ])‖ = 1 := norm_eq_of_mem_sphere a
  unfold rq; rw [norm_mul, norm_mul, _root_.norm_star, this]; ring
theorem rq_coe (a : SU2) (x : ℝ) : rq a (x : ℍ[ℝ]) = x := by
  unfold rq; rw [← Quaternion.coe_commutes, mul_assoc, unit_mul_star, mul_one]
theorem rq_re (a : SU2) {q : ℍ[ℝ]} (h : q.re = 0) : (rq a q).re = 0 := by
  have n : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by simp only [Quaternion.re_mul]; ring
  have s : star (a : ℍ[ℝ]) * a = 1 := by rw [← coe_inv_star, ← Metric.unitSphere.coe_mul, inv_mul_cancel]; rfl
  unfold rq; rw [n, ← mul_assoc, s, one_mul, h]
theorem rq_qs (a : SU2) (q : ℍ[ℝ]) : rq a (qs q) = qs (rq a q) := by
  unfold qs; rw [rq_add, rq_coe]; unfold sg; rw [norm_rq]

theorem rq_dvg (a : SU2) {b : Edge m → ℍ[ℝ]} (b0 : ∀ e, (b e).re = 0) (hb : ∀ c v, dvg (cw c b) v = 0) (c : Fin 3) (v : Vx m) :
    dvg (cw c fun e => rq a (b e)) v = 0 := by
  have : (cw c fun e => rq a (b e)) = fun e => ∑ j, co c (rq a (iq (Pi.single j 1))) * cw j b e := by
    funext e; unfold cw; dsimp only
    conv_lhs => rw [co_decomp (b0 e)]
    rw [rq_sum, co_sum]
    exact sum_congr rfl fun j _ => by rw [rq_smul, co_smul, mul_comm]
  rw [this, dvg_lin]; simp [hb]

/-- Oriented sum around a face of a quaternion field. -/
noncomputable def cuH (w : Edge m → ℍ[ℝ]) (f : Face m) : ℍ[ℝ] := w (fedge f 0) + w (fedge f 1) - w (fedge f 2) - w (fedge f 3)

theorem co_cuH (c : Fin 3) (w : Edge m → ℍ[ℝ]) (f : Face m) : curl (cw c w) f = co c (cuH w f) := by
  rw [curl_eq]; unfold cuH cw; rw [co_sub, co_sub, co_add]

theorem Cl_cuH {w : Edge m → ℍ[ℝ]} (h : ∀ e, (w e).re = 0) : Cl w = ∑ f, ‖cuH w f‖ ^ 2 := by
  unfold Cl; rw [sum_comm]; refine sum_congr rfl fun f _ => ?_
  rw [← sum_co (by unfold cuH; simp [h])]; exact sum_congr rfl fun c _ => by rw [co_cuH]

theorem Cl_rq (a : SU2) {b : Edge m → ℍ[ℝ]} (b0 : ∀ e, (b e).re = 0) : Cl (fun e => rq a (b e)) = Cl b := by
  rw [Cl_cuH fun e => rq_re a (b0 e), Cl_cuH b0]
  refine sum_congr rfl fun f _ => ?_
  have : cuH (fun e => rq a (b e)) f = rq a (cuH b f) := by unfold cuH; rw [rq_sub, rq_sub, rq_add]
  rw [this, norm_rq]

theorem tq_sum (ζ : WF m) : ∑ v, tq ζ v = 0 := by
  have : ∀ s : Finset (Vx m), ∑ v ∈ s, tq ζ v = iq fun c => ∑ v ∈ s, tl (cc c ζ) v := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => ext <;> simp [iq]
    | insert a s ha ih => simp only [sum_insert ha]; rw [ih, iq_add]; rfl
  rw [this]; simp only [tl_sum]; ext <;> simp [iq]

/-- Group element with a given imaginary part. -/
noncomputable def QU (p : ℍ[ℝ]) : SU2 := Qs fun c => co c p

theorem QU_coe {p : ℍ[ℝ]} (h : p.re = 0) (hp : ‖p‖ ≤ 1) : (QU p : ℍ[ℝ]) = qs p := by
  unfold QU; rw [Qs_coe (by rw [← norm_iq', iq_co h]; exact hp), iq_co h]

/-- Transverse configuration. -/
noncomputable def sB (g : ℝ) (ζ : WF m) : Edge m → SU2 := fun e => QU (g • bq ζ e)
/-- Gauge transformation. -/
noncomputable def hT (g : ℝ) (ζ : WF m) : Vx m → SU2 := fun v => QU (g • tq ζ v)
/-- Configuration of a field. -/
noncomputable def cfg (g : ℝ) (ζ : WF m) : Edge m → SU2 := QQ g (Pz g ζ).ofLp

/-- Common smallness of the fields. -/
def Sm (g : ℝ) (ζ : WF m) : Prop := (∀ e, g * S3 ζ e ≤ 1 / 4) ∧ (∀ v, ‖g • tq ζ v‖ ≤ 1 / 4) ∧ 2000 * (g * √(m * Cl (bq ζ))) ≤ 1

theorem Sm_of (hm : 1 ≤ m) (hg : 0 < g) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 10 ^ 9 * g ^ 2 * m * (A + B) ≤ 1) {ζ : WF m} (hζ : ζ ∈ Rg m A B) :
    Sm g ζ := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨(Rg_small hm hg hA hB hs hζ).1, fun v => ?_, ?_⟩
  · have t := (tq_bounds hm ζ).1 v
    rw [sq_smul hg]
    refine le_of_sq_le_sq ?_ (by norm_num)
    have : A + B ≤ m * (A + B) := le_mul_of_one_le_left (by positivity) m1
    have a : ‖tq ζ v‖ ^ 2 ≤ 162 * (m * (A + B)) := by have := hζ.2; linarith
    have := mul_le_mul_of_nonneg_left a (sq_nonneg g)
    rw [mul_pow]; linarith
  · have C0 := Cl_nonneg (bq ζ)
    have h1 := hζ.1
    have : (g * √(m * Cl (bq ζ))) ^ 2 ≤ (1 / 2000) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have a : (m : ℝ) * Cl (bq ζ) ≤ m * (A + B) := by gcongr; linarith
      have := mul_le_mul_of_nonneg_left a (sq_nonneg g)
      linarith
    have := le_of_sq_le_sq this (by norm_num); linarith

theorem sB_coe (hg : 0 < g) {ζ : WF m} (h : Sm g ζ) (e : Edge m) : ‖g • bq ζ e‖ ≤ 1 / 4 ∧ (sB g ζ e : ℍ[ℝ]) = qs (g • bq ζ e) := by
  have := (three_le hg (h.1 e)).2.2
  exact ⟨this, QU_coe (smul_re0 (bq_re _ _)) (by linarith)⟩

theorem hT_coe {ζ : WF m} (h : Sm g ζ) (v : Vx m) : (hT g ζ v : ℍ[ℝ]) = qs (g • tq ζ v) :=
  QU_coe (smul_re0 (tq_re _ _)) ((h.2.1 v).trans (by norm_num))

theorem word_near {a b c : ℍ[ℝ]} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) : ‖a * b * star c - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖ + ‖c - 1‖ := by
  have cs : ‖star c - 1‖ = ‖c - 1‖ := by
    rw [← _root_.norm_star (c - 1), star_sub, star_one]
  have e : a * b * star c - 1 = (a - 1) * b * star c + (b - 1) * star c + (star c - 1) := by noncomm_ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, _root_.norm_star, hb, hc, cs]; linarith

/-- The word is close to one. -/
theorem Pw_near (hg : 0 < g) {ζ : WF m} (h : Sm g ζ) (e : Edge m) : ‖Pw g ζ e‖ = 1 ∧ ‖Pw g ζ e - 1‖ ≤ 2 * (g * S3 ζ e) ∧ 1 / 2 ≤ (Pw g ζ e).re := by
  obtain ⟨a, b, c⟩ := three_le hg (h.1 e)
  have n1 := norm_qs (smul_re0 (g := g) (tq_re ζ (src e))) (by linarith)
  have n2 := norm_qs (smul_re0 (g := g) (tq_re ζ (tgt e))) (by linarith)
  have n3 := norm_qs (smul_re0 (g := g) (bq_re ζ e)) (by linarith)
  have q1 := qs_one (p := g • tq ζ (src e)) (by linarith)
  have q2 := qs_one (p := g • tq ζ (tgt e)) (by linarith)
  have q3 := qs_one (p := g • bq ζ e) (by linarith)
  have w := word_near (a := qs (g • tq ζ (src e))) n3 n2
  have b2 : ‖Pw g ζ e - 1‖ ≤ 2 * (g * S3 ζ e) := by
    unfold Pw S3; rw [sq_smul hg] at q1 q2 q3; linarith
  refine ⟨by unfold Pw; rw [norm_mul, norm_mul, _root_.norm_star, n1, n2, n3]; norm_num, b2, ?_⟩
  have := (abs_le.1 (abs_re_le (Pw g ζ e - 1))).1
  rw [Quaternion.re_sub, Quaternion.re_one] at this
  linarith [h.1 e]

theorem cfg_coe (hg : 0 < g) {ζ : WF m} (h : Sm g ζ) (e : Edge m) : (cfg g ζ e : ℍ[ℝ]) = Pw g ζ e ∧
    nrm (g • fun c => Pz g ζ (e, c)) ≤ 2 * (g * S3 ζ e) := by
  obtain ⟨n1, n2, n3⟩ := Pw_near hg h e
  have x : iq (g • fun c => Pz g ζ (e, c)) = (Pw g ζ e).im := by
    rw [← iq_co (q := (Pw g ζ e).im) rfl]; congr 1; funext c
    change g * (g⁻¹ * co c (Pw g ζ e)) = _
    rw [mul_inv_cancel_left₀ hg.ne', co_im]
  have k : nrm (g • fun c => Pz g ζ (e, c)) ≤ 2 * (g * S3 ζ e) := by
    rw [← norm_iq', x]
    have : (Pw g ζ e).im = (Pw g ζ e - 1).im := by rw [im_sub']; ext <;> simp
    rw [this]; exact (im_norm_le _).trans n2
  refine ⟨?_, k⟩
  unfold cfg QQ
  rw [Qs_coe (k.trans (by linarith [h.1 e]))]
  exact (congrArg qs x).trans (qs_of_unit n1 (by linarith))

theorem cfg_eq (hg : 0 < g) {ζ : WF m} (h : Sm g ζ) : cfg g ζ = act (hT g ζ) (sB g ζ) := by
  funext e; apply Subtype.ext
  rw [(cfg_coe hg h e).1, act_coe, hT_coe h, hT_coe h, (sB_coe hg h e).2]; rfl

theorem sB_rot (hg : 0 < g) {ζ ζ' : WF m} (h : Sm g ζ) (h' : Sm g ζ') (a : SU2) (hb : ∀ e, bq ζ' e = rq a (bq ζ e)) :
    act (fun _ => a) (sB g ζ) = sB g ζ' := by
  funext e; apply Subtype.ext
  rw [act_coe, (sB_coe hg h e).2, (sB_coe hg h' e).2, hb, ← rq_smul, ← rq_qs]; rfl

theorem sB_unique (hm : 1 ≤ m) (hg : 0 < g) {ζ ζ' : WF m} (h : Sm g ζ) (h' : Sm g ζ') {k : Vx m → SU2}
    (e : act k (sB g ζ) = sB g ζ') (v w : Vx m) : k v = k w :=
  trans_unique hm hg (bq_re ζ) (fun c => bq_dvg c ζ) (fun e => (sB_coe hg h e).1.trans (by norm_num)) h.2.2
    (bq_re ζ') (fun c => bq_dvg c ζ') (fun e => (sB_coe hg h' e).1.trans (by norm_num)) h'.2.2
    (fun e => (sB_coe hg h e).2) (fun e => (sB_coe hg h' e).2) e v w

end P4
