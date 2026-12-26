import P4Uniform.GNewton

/-!
# Restoring the transverse gauge by minimization
-/

open Quaternion Finset

namespace P4
variable {m : ℕ}

theorem Sw_act (h : Vx m → SU2) (U : Edge m → SU2) : Sw (act h U) = Sw U := by
  unfold Sw
  refine sum_congr rfl fun f _ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := fedge_closed f
  rw [← vS_conj (h (src (fedge f 0))) (face U f)]
  congr 1
  simp only [face, act, h2, h3, h4, ← h1]
  group

theorem Sw_nonneg (U : Edge m → SU2) : 0 ≤ Sw U := sum_nonneg fun _ _ => vS_nonneg _

theorem continuous_co (c : Fin 3) : Continuous fun x : SU2 => co c (x : ℍ[ℝ]).im := by
  simp only [co_im]
  fin_cases c
  · exact Quaternion.continuous_imI.comp continuous_subtype_val
  · exact Quaternion.continuous_imJ.comp continuous_subtype_val
  · exact Quaternion.continuous_imK.comp continuous_subtype_val

theorem continuous_acth (U : Edge m → SU2) : Continuous fun h : Vx m → SU2 => act h U := by
  unfold act; fun_prop

theorem continuous_cw (c : Fin 3) (e : Edge m) : Continuous fun U : Edge m → SU2 => cw c (wq U) e :=
  (continuous_co c).comp (continuous_apply e)

theorem continuous_dv' {X : Type*} [TopologicalSpace X] {f : X → Fin m → ℝ} (h : ∀ i, Continuous fun x => f x i)
    (k : Fin (m + 1)) : Continuous fun x => dv (f x) k := by
  unfold dv
  refine Continuous.sub ?_ ?_
  · refine Fin.cases ?_ (fun i => ?_) k
    · simpa using continuous_const
    · simpa using h i
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa using continuous_const
    · simpa using h i

theorem continuous_Dv : Continuous fun U : Edge m → SU2 => Dv (wq U) := by
  unfold Dv dvg
  refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun v _ => Continuous.pow ?_ 2
  exact ((continuous_dv' (fun i => continuous_cw c _) _).add (continuous_dv' (fun i => continuous_cw c _) _)).add
    (continuous_dv' (fun i => continuous_cw c _) _)

theorem continuous_Cl : Continuous fun U : Edge m → SU2 => Cl (wq U) := by
  unfold Cl curl
  exact continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun f _ =>
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_cw c _)).pow 2

/-- **Restoring the transverse gauge**, with a constant that does not depend on the starting gauge. -/
theorem restore : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (m : ℕ), 1 ≤ m → ∀ U : Edge m → SU2, (∀ e, 0 ≤ (U e : ℍ[ℝ]).re) →
    m * EH (wq U) ≤ ε → m * Sw U ≤ ε / 8 → ∃ h : Vx m → SU2, (∀ e, 0 ≤ ((act h U e : SU2) : ℍ[ℝ]).re) ∧
      (∀ c v, dvg (cw c (wq (act h U))) v = 0) ∧ EH (wq (act h U)) ≤ 8 * Sw U := by
  obtain ⟨K, K1, N⟩ := newton
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (864 * K + K) + 2 * 864 * 9 ^ 5) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε2 : ε * (2 * (864 * K + K) + 2 * 864 * 9 ^ 5) = 1 := by rw [hε]; field_simp
  have ε3 : (864 * K + K) * ε ≤ 1 / 2 := by nlinarith
  have ε4 : 864 * 9 ^ 5 * ε ≤ 1 / 2 := by nlinarith
  have ε5 : K * ε < 1 := by nlinarith
  refine ⟨ε, ε0, by nlinarith, fun m hm U hU hE hS => ?_⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨A, hA⟩ : ∃ A : Set (Vx m → SU2), A = {h | (∀ e, 0 ≤ ((act h U e : SU2) : ℍ[ℝ]).re) ∧ m * EH (wq (act h U)) ≤ ε} := ⟨_, rfl⟩
  have cl : IsClosed A := by
    have : A = (⋂ e, {h | 0 ≤ ((act h U e : SU2) : ℍ[ℝ]).re}) ∩ {h | m * EH (wq (act h U)) ≤ ε} := by
      rw [hA]; ext h; simp
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun e => ?_) ?_
    · exact isClosed_le continuous_const (Quaternion.continuous_re.comp (continuous_subtype_val.comp
        ((continuous_apply e).comp (continuous_acth U))))
    · refine isClosed_le (continuous_const.mul ?_) continuous_const
      simp only [EH_eq]
      exact (continuous_Cl.comp (continuous_acth U)).add (continuous_Dv.comp (continuous_acth U))
  have ne : A.Nonempty := ⟨fun _ => 1, by
    have : act (fun _ => 1) U = U := by funext e; simp [act]
    rw [hA]; exact ⟨by rw [this]; exact hU, by rw [this]; exact hE⟩⟩
  obtain ⟨h, hhA, hmin⟩ := cl.isCompact.exists_isMinOn ne (continuous_Dv.comp (continuous_acth U)).continuousOn
  have hh := hhA
  rw [hA] at hh
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨V, hV⟩ : ∃ V, V = act h U := ⟨_, rfl⟩
  have SV : Sw V = Sw U := by rw [hV, Sw_act]
  rw [← hV] at h1 h2
  have E0 := EH_nonneg (wq V)
  have mE0 : 0 ≤ m * EH (wq V) := by positivity
  have D0 : Dv (wq V) = 0 := by
    by_contra hne
    have Dp : 0 < Dv (wq V) := lt_of_le_of_ne (Dv_nonneg _) (Ne.symm hne)
    obtain ⟨k, k1, k2, k3⟩ := N m hm V h1 (by nlinarith)
    have DE : Dv (wq V) ≤ EH (wq V) := by rw [EH_eq]; linarith [Cl_nonneg (wq V)]
    have eq : act k V = act (k * h) U := by rw [hV, act_act]
    have cp := curl_post (act k V) k1
    rw [Sw_act, SV] at cp
    have mem : k * h ∈ A := by
      rw [hA]
      refine ⟨fun e => by rw [← eq]; exact k1 e, ?_⟩
      rw [← eq, EH_eq]
      obtain ⟨x, hx⟩ : ∃ x, x = m * EH (wq V) := ⟨_, rfl⟩
      rw [← hx] at h2 mE0 k2
      have xx : x * x ≤ ε * ε := mul_le_mul h2 h2 mE0 ε0.le
      have t1 : m * Dv (wq (act k V)) ≤ K * (x * x) := by
        calc _ ≤ m * (K * x * Dv (wq V)) := mul_le_mul_of_nonneg_left k2 (by linarith)
          _ ≤ m * (K * x * EH (wq V)) := by gcongr
          _ = _ := by rw [hx]; ring
      have t2 : m * N4 (wq (act k V)) ≤ K * (x * x) := by
        calc _ ≤ m * (K * m * EH (wq V) ^ 2) := mul_le_mul_of_nonneg_left k3 (by linarith)
          _ = _ := by rw [hx]; ring
      have t3 := mul_le_mul_of_nonneg_left cp (by linarith : (0 : ℝ) ≤ m)
      have t4 : (864 * K + K) * (x * x) ≤ (864 * K + K) * (ε * ε) := mul_le_mul_of_nonneg_left xx (by positivity)
      have t5 := mul_le_mul_of_nonneg_right ε3 ε0.le
      nlinarith
    have q : Dv (wq (act h U)) ≤ Dv (wq (act (k * h) U)) := hmin mem
    rw [← hV, ← eq] at q
    have : K * (m * EH (wq V)) * Dv (wq V) ≤ K * ε * Dv (wq V) := by gcongr
    nlinarith
  refine ⟨h, fun e => by rw [← hV]; exact h1 e, fun c v => ?_, ?_⟩
  · rw [← hV]
    have a := (sum_eq_zero_iff_of_nonneg fun c _ => sum_nonneg fun v _ => sq_nonneg _).1 D0 c (mem_univ _)
    have b := (sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg _).1 a v (mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.1 b
  · rw [← hV]
    have cp := curl_post V h1
    have n := N4_le hm (wq V) (wq_re V)
    have e := EH_eq (wq V)
    rw [D0, add_zero] at e
    rw [SV, ← e] at cp
    have : 864 * 9 ^ 5 * (m * EH (wq V)) * EH (wq V) ≤ 864 * 9 ^ 5 * ε * EH (wq V) := by gcongr
    nlinarith

end P4
