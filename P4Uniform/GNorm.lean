import P4Uniform.GSob

/-!
# The energy norm of link fields

`HH u = ‖curl u‖² + ‖d* u‖²` controls the discrete gradient, the `ℓ²` norm and the `ℓ⁶` norm.
-/

open Finset

namespace P4
variable {m : ℕ}

/-- Energy of a link field. -/
def HH (u : Edge m → ℝ) : ℝ := ∑ f, curl u f ^ 2 + ∑ v, dvg u v ^ 2

theorem HH_nonneg (u : Edge m → ℝ) : 0 ≤ HH u := by unfold HH; positivity

/-- Vertex gradient on the edges, `f (tgt) - f (src)`. -/
def dgr (f : Vx m → ℝ) (e : Edge m) : ℝ := f (tgt e) - f (src e)

theorem s1sq_ge (hm : 1 ≤ m) : 1 / (m : ℝ) ^ 2 ≤ s1sq m := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [s1sq_eq]
  have p := Real.pi_pos
  have h := Real.mul_le_sin (x := Real.pi / (2 * ((m : ℝ) + 1))) (by positivity) (by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith)
  have e : 2 / Real.pi * (Real.pi / (2 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by field_simp
  rw [e] at h
  have : 1 / (m : ℝ) ≤ 2 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h two_pos.le)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  calc 1 / (m : ℝ) ^ 2 = (1 / (m : ℝ)) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) this 2

/-- One component: Dirichlet along the first axis, free along the others. -/
theorem comp_bounds (hm : 1 ≤ m) (a : Fin m → Fin (m + 1) → Fin (m + 1) → ℝ) {N : ℝ}
    (hN : ∑ j, ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2
        + ∑ i, (∑ k, ∑ j, gr (fun j => a i j k) j ^ 2 + ∑ j, ∑ k, gr (fun k => a i j k) k ^ 2) ≤ N) :
    ∑ i, ∑ j, ∑ k, a i j k ^ 2 ≤ m ^ 2 * N ∧ ∑ i, ∑ j, ∑ k, a i j k ^ 6 ≤ 9 ^ 6 * 4 * N ^ 3 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨D1, d1⟩ : ∃ D, D = ∑ j, ∑ k, ∑ i, dv (fun i => a i j k) i ^ 2 := ⟨_, rfl⟩
  obtain ⟨D2, d2⟩ : ∃ D, D = ∑ i, ∑ k, ∑ j, gr (fun j => a i j k) j ^ 2 := ⟨_, rfl⟩
  obtain ⟨D3, d3⟩ : ∃ D, D = ∑ i, ∑ j, ∑ k, gr (fun k => a i j k) k ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, ∑ j, ∑ k, a i j k ^ 2 := ⟨_, rfl⟩
  have p1 : 0 ≤ D1 := by rw [d1]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ D2 := by rw [d2]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have p3 : 0 ≤ D3 := by rw [d3]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have pA : 0 ≤ A := by rw [hA]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hN : D1 + (D2 + D3) ≤ N := by rw [d1, d2, d3, ← sum_add_distrib]; exact hN
  have l2 : A ≤ m ^ 2 * D1 := by
    have h := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) =>
      sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin (m + 1)))) => poinc_dv fun i => a i j k
    simp only [← mul_sum] at h
    have e : ∑ j, ∑ k, ∑ i, a i j k ^ 2 = A := by
      rw [hA, sum_congr rfl fun j _ => sum_comm]; exact sum_comm
    rw [e, ← d1] at h
    have := (mul_le_mul_of_nonneg_right (s1sq_ge hm) pA).trans h
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at this
    exact this
  have pm : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
  have l3 : A / ((m : ℝ) + 1) ^ 2 ≤ D1 := by
    rw [div_le_iff₀ pm]
    nlinarith [mul_nonneg p1 (by linarith : (0 : ℝ) ≤ 2 * m + 1)]
  refine ⟨hA ▸ l2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)), ?_⟩
  have S := sob_abstract (f := a) (k := 9) (by norm_num) (N1 := fun j k => ∑ i, dv (fun i => a i j k) i ^ 2)
    (N2 := fun i k => ∑ j, gr (fun j => a i j k) j ^ 2 + (∑ j, a i j k ^ 2) / ((m : ℝ) + 1) ^ 2)
    (N3 := fun i j => ∑ k, gr (fun k => a i j k) k ^ 2 + (∑ k, a i j k ^ 2) / ((m : ℝ) + 1) ^ 2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun i j k => one_dir4 (fun i => a i j k) i) (fun i j k => one_free (fun j => a i j k) j)
    (fun i j k => one_free (fun k => a i j k) k)
  refine S.trans ?_
  simp only [sum_add_distrib, ← sum_div]
  have e : ∑ i, ∑ k, ∑ j, a i j k ^ 2 = A := by rw [hA]; exact sum_congr rfl fun i _ => sum_comm
  rw [e, ← hA, ← d1, ← d2, ← d3]
  rw [mul_assoc (9 ^ 6 : ℝ) 4]
  refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 9 ^ 6 by norm_num)
  have q := div_nonneg pA pm.le
  have b2 : D2 + A / ((m : ℝ) + 1) ^ 2 ≤ N := by linarith
  have b3 : D3 + A / ((m : ℝ) + 1) ^ 2 ≤ N := by linarith
  have N0 : 0 ≤ N := by linarith
  calc _ ≤ N * N * N := mul_le_mul (mul_le_mul (by linarith) b2 (by linarith) N0) b3 (by linarith) (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ N ^ 3 by positivity]

/-- **`ℓ²` and `ℓ⁶` bounds of a link field by its energy.** -/
theorem edge_bounds (hm : 1 ≤ m) (u : Edge m → ℝ) :
    ∑ e, u e ^ 2 ≤ 3 * m ^ 2 * HH u ∧ ∑ e, u e ^ 6 ≤ 9 ^ 7 * 2 * HH u ^ 3 := by
  have w := weitz u
  obtain ⟨W1, w1⟩ : ∃ W, W = ∑ j, ∑ k, ∑ i, dv (fun i => u (ex i j k)) i ^ 2
          + ∑ i, (∑ k, ∑ j, gr (fun j => u (ex i j k)) j ^ 2 + ∑ j, ∑ k, gr (fun k => u (ex i j k)) k ^ 2) := ⟨_, rfl⟩
  obtain ⟨W2, w2⟩ : ∃ W, W = ∑ i, ∑ k, ∑ j, dv (fun j => u (ey i j k)) j ^ 2
          + ∑ j, (∑ k, ∑ i, gr (fun i => u (ey i j k)) i ^ 2 + ∑ i, ∑ k, gr (fun k => u (ey i j k)) k ^ 2) := ⟨_, rfl⟩
  obtain ⟨W3, w3⟩ : ∃ W, W = ∑ i, ∑ j, ∑ k, dv (fun k => u (ez i j k)) k ^ 2
          + ∑ k, (∑ j, ∑ i, gr (fun i => u (ez i j k)) i ^ 2 + ∑ i, ∑ j, gr (fun j => u (ez i j k)) j ^ 2) := ⟨_, rfl⟩
  have p1 : 0 ≤ W1 := by rw [w1]; exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have p2 : 0 ≤ W2 := by rw [w2]; exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have p3 : 0 ≤ W3 := by rw [w3]; exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have hw : HH u = W1 + W2 + W3 := by rw [w1, w2, w3]; exact w
  have a1 := comp_bounds hm (fun i j k => u (ex i j k)) (N := HH u) (by rw [← w1, hw]; linarith)
  have a2 := comp_bounds hm (fun j i k => u (ey i j k)) (N := HH u) (by rw [← w2, hw]; linarith)
  have a3 := comp_bounds hm (fun k i j => u (ez i j k)) (N := HH u) (by rw [← w3, hw]; linarith)
  have e : ∀ G : ℝ → ℝ, ∑ e, G (u e) = ∑ i, ∑ j, ∑ k, G (u (ex i j k)) + (∑ j, ∑ i, ∑ k, G (u (ey i j k))
      + ∑ k, ∑ i, ∑ j, G (u (ez i j k))) := fun G => by
    rw [sum_edge]
    simp only [Fintype.sum_prod_type]
    congr 2
    · exact sum_comm
    · rw [sum_congr rfl fun i _ => sum_comm]; exact sum_comm
  rw [e fun x => x ^ 2, e fun x => x ^ 6]
  constructor
  · linarith [a1.1, a2.1, a3.1]
  · have : 0 ≤ HH u ^ 3 := by have := HH_nonneg u; positivity
    linarith [a1.2, a2.2, a3.2]

/-- Three-dimensional Neumann Poincaré inequality for mean-zero functions. -/
theorem poinc_three (f : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ) (hf : ∑ i, ∑ j, ∑ k, f i j k = 0) :
    s1sq m * ∑ i, ∑ j, ∑ k, f i j k ^ 2 ≤ ∑ j, ∑ k, ∑ i, gr (fun i => f i j k) i ^ 2
      + ∑ i, (∑ k, ∑ j, gr (fun j => f i j k) j ^ 2 + ∑ j, ∑ k, gr (f i j) k ^ 2) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : Fin (m + 1) → ℝ, M = fun i => (∑ j, ∑ k, f i j k) / ((m : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have eM : ∀ i, ∑ j, ∑ k, f i j k = M i * ((m : ℝ) + 1) ^ 2 := fun i => by rw [hM]; field_simp
  have h1 := fun i => poinc_two (fun j k => f i j k - M i) (by
    simp only [sum_sub_distrib, eM]; simp [card_univ]; ring)
  have e1 : ∀ i, ∑ j, ∑ k, (f i j k - M i) ^ 2 = ∑ j, ∑ k, f i j k ^ 2 - M i ^ 2 * ((m : ℝ) + 1) ^ 2 := fun i => by
    have : ∀ j k, (f i j k - M i) ^ 2 = f i j k ^ 2 - 2 * M i * f i j k + M i ^ 2 := fun j k => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, eM]
    simp [card_univ]; ring
  have g1 : ∀ i j k, gr (fun j => f i j k - M i) j = gr (fun j => f i j k) j := fun i j k => by unfold gr; ring
  have g2 : ∀ i j k, gr (fun k => f i j k - M i) k = gr (f i j) k := fun i j k => by unfold gr; ring
  simp only [e1, g1, g2] at h1
  have h2 := poinc_gr M (by
    have : (∑ i, M i) * ((m : ℝ) + 1) ^ 2 = 0 := by rw [sum_mul, ← hf]; exact sum_congr rfl fun i _ => (eM i).symm
    exact (mul_eq_zero.1 this).resolve_right (by positivity))
  have h3 : (∑ i, gr M i ^ 2) * ((m : ℝ) + 1) ^ 2 ≤ ∑ j, ∑ k, ∑ i, gr (fun i => f i j k) i ^ 2 := by
    have e : ∑ j, ∑ k, ∑ i, gr (fun i => f i j k) i ^ 2 = ∑ i, ∑ j, ∑ k, gr (fun i => f i j k) i ^ 2 := by
      rw [sum_congr rfl fun j _ => sum_comm]; exact sum_comm
    rw [e, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have a : gr M i * ((m : ℝ) + 1) ^ 2 = ∑ x : Fin (m + 1) × Fin (m + 1), gr (fun i => f i x.1 x.2) i := by
      rw [Fintype.sum_prod_type]; unfold gr; simp only [sum_sub_distrib]; rw [sub_mul, eM, eM]
    have b := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x : Fin (m + 1) × Fin (m + 1) => gr (fun i => f i x.1 x.2) i)
    rw [← a, Fintype.sum_prod_type] at b
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at b
    push_cast at b
    have pm : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ pm
    linarith
  have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => h1 i
  rw [← mul_sum, sum_sub_distrib, ← sum_mul] at h4
  have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ((m : ℝ) + 1))
  linarith

theorem sum_dgr (f : Vx m → ℝ) (G : ℝ → ℝ) : ∑ e, G (dgr f e) = ∑ j, ∑ k, ∑ i, G (gr (fun i => f (i, j, k)) i)
    + (∑ i, ∑ k, ∑ j, G (gr (fun j => f (i, j, k)) j) + ∑ i, ∑ j, ∑ k, G (gr (fun k => f (i, j, k)) k)) := by
  rw [sum_edge]
  simp only [Fintype.sum_prod_type]
  have e : ∑ j, ∑ k, ∑ i, G (gr (fun i => f (i, j, k)) i) = ∑ i, ∑ j, ∑ k, G (gr (fun i => f (i, j, k)) i) := by
    rw [sum_congr rfl fun j _ => sum_comm]; exact sum_comm
  rw [e, sum_congr rfl fun i _ => sum_comm (f := fun k j => G (gr (fun j => f (i, j, k)) j))]
  rfl

/-- **`ℓ²` and `ℓ⁶` bounds of a mean-zero vertex function.** -/
theorem vertex_bounds (hm : 1 ≤ m) (f : Vx m → ℝ) (hf : ∑ v, f v = 0) :
    ∑ v, f v ^ 2 ≤ m ^ 2 * ∑ e, dgr f e ^ 2 ∧ ∑ v, f v ^ 6 ≤ 9 ^ 6 * 8 * (∑ e, dgr f e ^ 2) ^ 3 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [sum_vx] at hf
  have P := poinc_three (fun i j k => f (i, j, k)) hf
  have E := sum_dgr f fun x => x ^ 2
  obtain ⟨D1, d1⟩ : ∃ D, D = ∑ j, ∑ k, ∑ i, gr (fun i => f (i, j, k)) i ^ 2 := ⟨_, rfl⟩
  obtain ⟨D2, d2⟩ : ∃ D, D = ∑ i, ∑ k, ∑ j, gr (fun j => f (i, j, k)) j ^ 2 := ⟨_, rfl⟩
  obtain ⟨D3, d3⟩ : ∃ D, D = ∑ i, ∑ j, ∑ k, gr (fun k => f (i, j, k)) k ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, ∑ j, ∑ k, f (i, j, k) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ e, dgr f e ^ 2 := ⟨_, rfl⟩
  have p1 : 0 ≤ D1 := by rw [d1]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ D2 := by rw [d2]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have p3 : 0 ≤ D3 := by rw [d3]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have pA : 0 ≤ A := by rw [hA]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_add_distrib, ← hA, ← d1, ← d2, ← d3] at P
  rw [← hN, ← d1, ← d2, ← d3] at E
  rw [← E] at P
  have l2 : A ≤ m ^ 2 * N := by
    have := (mul_le_mul_of_nonneg_right (s1sq_ge hm) pA).trans P
    rwa [one_div, inv_mul_le_iff₀ (by positivity)] at this
  have pm : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
  have N0 : 0 ≤ N := by rw [E]; positivity
  have l3 : A / ((m : ℝ) + 1) ^ 2 ≤ N := by
    rw [div_le_iff₀ pm]
    nlinarith [mul_nonneg N0 (by linarith : (0 : ℝ) ≤ 2 * m + 1)]
  rw [sum_vx fun v => f v ^ 2, sum_vx fun v => f v ^ 6, ← hA, ← hN]
  refine ⟨l2, ?_⟩
  have S := sob_abstract (f := fun i j k => f (i, j, k)) (k := 9) (by norm_num)
    (N1 := fun j k => ∑ i, gr (fun i => f (i, j, k)) i ^ 2 + (∑ i, f (i, j, k) ^ 2) / ((m : ℝ) + 1) ^ 2)
    (N2 := fun i k => ∑ j, gr (fun j => f (i, j, k)) j ^ 2 + (∑ j, f (i, j, k) ^ 2) / ((m : ℝ) + 1) ^ 2)
    (N3 := fun i j => ∑ k, gr (fun k => f (i, j, k)) k ^ 2 + (∑ k, f (i, j, k) ^ 2) / ((m : ℝ) + 1) ^ 2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun i j k => one_free (fun i => f (i, j, k)) i) (fun i j k => one_free (fun j => f (i, j, k)) j)
    (fun i j k => one_free (fun k => f (i, j, k)) k)
  refine S.trans ?_
  simp only [sum_add_distrib, ← sum_div]
  have e1 : ∑ j, ∑ k, ∑ i, f (i, j, k) ^ 2 = A := by
    rw [hA, sum_congr rfl fun j _ => sum_comm]; exact sum_comm
  have e2 : ∑ i, ∑ k, ∑ j, f (i, j, k) ^ 2 = A := by rw [hA]; exact sum_congr rfl fun i _ => sum_comm
  rw [e1, e2, ← hA, ← d1, ← d2, ← d3]
  rw [mul_assoc (9 ^ 6 : ℝ) 8]
  refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 9 ^ 6 by norm_num)
  have q := div_nonneg pA pm.le
  calc _ ≤ (2 * N) * (2 * N) * (2 * N) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) (by linarith) (by linarith) (by positivity)
    _ = _ := by ring

end P4
