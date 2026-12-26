import P4Uniform.Curl

/-!
# Discrete Sobolev inequality on the open cube

Loomis-Whitney applied to the fourth power, with one-dimensional bounds along each axis. Dirichlet and free
boundary conditions are both allowed.
-/

open Finset

namespace P4

/-- Cauchy-Schwarz with square roots. -/
theorem sum_sqrt_mul {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ s, √(f i) * √(g i) ≤ √(∑ i ∈ s, f i) * √(∑ i ∈ s, g i) :=
  Real.sum_sqrt_mul_sqrt_le s hf hg

/-- Loomis-Whitney inequality. -/
theorem loomis {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {f : A → B → C → ℝ} {P : B → C → ℝ}
    {Q : A → C → ℝ} {R : A → B → ℝ} (hP : ∀ b c, 0 ≤ P b c) (hQ : ∀ a c, 0 ≤ Q a c) (hR : ∀ a b, 0 ≤ R a b)
    (h : ∀ a b c, f a b c ≤ √(R a b) * (√(P b c) * √(Q a c))) :
    ∑ a, ∑ b, ∑ c, f a b c ≤ √(∑ a, ∑ b, R a b) * (√(∑ b, ∑ c, P b c) * √(∑ a, ∑ c, Q a c)) := by
  have p1 : ∀ b, 0 ≤ ∑ c, P b c := fun b => sum_nonneg fun c _ => hP b c
  have q1 : ∀ a, 0 ≤ ∑ c, Q a c := fun a => sum_nonneg fun c _ => hQ a c
  have s1 : ∀ a b, ∑ c, f a b c ≤ √(R a b) * √((∑ c, P b c) * ∑ c, Q a c) := fun a b => by
    refine (sum_le_sum fun c _ => h a b c).trans ?_
    rw [← mul_sum, Real.sqrt_mul (p1 b)]
    exact mul_le_mul_of_nonneg_left (sum_sqrt_mul _ (hP b) (hQ a)) (Real.sqrt_nonneg _)
  calc _ ≤ ∑ a, ∑ b, √(R a b) * √((∑ c, P b c) * ∑ c, Q a c) := sum_le_sum fun a _ => sum_le_sum fun b _ => s1 a b
    _ = ∑ x : A × B, √(R x.1 x.2) * √((∑ c, P x.2 c) * ∑ c, Q x.1 c) := by rw [Fintype.sum_prod_type]
    _ ≤ √(∑ x : A × B, R x.1 x.2) * √(∑ x : A × B, (∑ c, P x.2 c) * ∑ c, Q x.1 c) :=
        sum_sqrt_mul _ (fun x => hR _ _) fun x => mul_nonneg (p1 _) (q1 _)
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1
      have : ∑ a, ∑ b, (∑ c, P b c) * ∑ c, Q a c = (∑ b, ∑ c, P b c) * ∑ a, ∑ c, Q a c := by
        rw [sum_mul_sum, sum_comm]
      dsimp only
      rw [this, Real.sqrt_mul (sum_nonneg fun b _ => p1 b)]

theorem sum_two {X Y : Type*} [Fintype X] [Fintype Y] {k : ℝ} (hk : 0 ≤ k) (u v : X → Y → ℝ) (hu : ∀ x y, 0 ≤ u x y)
    (hv : ∀ x y, 0 ≤ v x y) :
    ∑ x, ∑ y, k * (√(u x y) * √(v x y)) ≤ k * (√(∑ x, ∑ y, u x y) * √(∑ x, ∑ y, v x y)) := by
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hk
  have := sum_sqrt_mul (univ : Finset (X × Y)) (f := fun x => u x.1 x.2) (g := fun x => v x.1 x.2) (fun _ => hu _ _) fun _ => hv _ _
  simpa only [Fintype.sum_prod_type] using this

/-- Sobolev from one-dimensional bounds. -/
theorem sob_abstract {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {f : A → B → C → ℝ} {k : ℝ} (hk : 0 ≤ k)
    {N1 : B → C → ℝ} {N2 : A → C → ℝ} {N3 : A → B → ℝ} (h1 : ∀ b c, 0 ≤ N1 b c) (h2 : ∀ a c, 0 ≤ N2 a c)
    (h3 : ∀ a b, 0 ≤ N3 a b) (b1 : ∀ a b c, f a b c ^ 4 ≤ k * (√(N1 b c) * √(∑ a, f a b c ^ 6)))
    (b2 : ∀ a b c, f a b c ^ 4 ≤ k * (√(N2 a c) * √(∑ b, f a b c ^ 6)))
    (b3 : ∀ a b c, f a b c ^ 4 ≤ k * (√(N3 a b) * √(∑ c, f a b c ^ 6))) :
    ∑ a, ∑ b, ∑ c, f a b c ^ 6 ≤ k ^ 6 * ((∑ b, ∑ c, N1 b c) * (∑ a, ∑ c, N2 a c) * ∑ a, ∑ b, N3 a b) := by
  have six : ∀ x : ℝ, 0 ≤ x ^ 6 := fun x => by positivity
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ a, ∑ b, ∑ c, f a b c ^ 6 := ⟨_, rfl⟩
  obtain ⟨n1, e1⟩ : ∃ n, n = ∑ b, ∑ c, N1 b c := ⟨_, rfl⟩
  obtain ⟨n2, e2⟩ : ∃ n, n = ∑ a, ∑ c, N2 a c := ⟨_, rfl⟩
  obtain ⟨n3, e3⟩ : ∃ n, n = ∑ a, ∑ b, N3 a b := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => six _
  have n10 : 0 ≤ n1 := by rw [e1]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => h1 _ _
  have n20 : 0 ≤ n2 := by rw [e2]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => h2 _ _
  have n30 : 0 ≤ n3 := by rw [e3]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => h3 _ _
  have x0 : ∀ u v : ℝ, 0 ≤ k * (√u * √v) := fun u v => by positivity
  have L := loomis (f := fun a b c => f a b c ^ 6) (P := fun b c => k * (√(N1 b c) * √(∑ a, f a b c ^ 6)))
    (Q := fun a c => k * (√(N2 a c) * √(∑ b, f a b c ^ 6))) (R := fun a b => k * (√(N3 a b) * √(∑ c, f a b c ^ 6)))
    (fun _ _ => x0 _ _) (fun _ _ => x0 _ _) (fun _ _ => x0 _ _) (fun a b c => by
      have f0 : 0 ≤ f a b c ^ 4 := by positivity
      rw [← Real.sqrt_mul (x0 _ _), ← Real.sqrt_mul (x0 _ _)]
      refine Real.le_sqrt_of_sq_le ?_
      calc (f a b c ^ 6) ^ 2 = f a b c ^ 4 * (f a b c ^ 4 * f a b c ^ 4) := by ring
        _ ≤ _ := mul_le_mul (b3 a b c) (mul_le_mul (b1 a b c) (b2 a b c) f0 (x0 _ _)) (by positivity) (x0 _ _))
  have t1 := sum_two hk N1 (fun b c => ∑ a, f a b c ^ 6) h1 fun _ _ => sum_nonneg fun _ _ => six _
  have t2 := sum_two hk N2 (fun a c => ∑ b, f a b c ^ 6) h2 fun _ _ => sum_nonneg fun _ _ => six _
  have t3 := sum_two hk N3 (fun a b => ∑ c, f a b c ^ 6) h3 fun _ _ => sum_nonneg fun _ _ => six _
  have g1 : ∑ b, ∑ c, ∑ a, f a b c ^ 6 = G := by
    rw [hG, sum_congr rfl fun b _ => sum_comm]; exact sum_comm
  have g2 : ∑ a, ∑ c, ∑ b, f a b c ^ 6 = G := by
    rw [hG]; exact sum_congr rfl fun a _ => sum_comm
  rw [g1, ← e1] at t1; rw [g2, ← e2] at t2; rw [← hG, ← e3] at t3
  rw [← hG] at L
  have L' : G ≤ √(k * (√n3 * √G)) * (√(k * (√n1 * √G)) * √(k * (√n2 * √G))) :=
    L.trans (mul_le_mul (Real.sqrt_le_sqrt t3) (mul_le_mul (Real.sqrt_le_sqrt t1) (Real.sqrt_le_sqrt t2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (Real.sqrt_nonneg _))
  have sq1 := pow_le_pow_left₀ G0 L' 4
  have e : (√(k * (√n3 * √G)) * (√(k * (√n1 * √G)) * √(k * (√n2 * √G)))) ^ 4 = k ^ 6 * (n1 * n2 * n3) * G ^ 3 := by
    have s4 : ∀ n, 0 ≤ n → √(k * (√n * √G)) ^ 4 = k ^ 2 * (n * G) := fun n hn => by
      calc _ = (√(k * (√n * √G)) ^ 2) ^ 2 := by ring
        _ = (k * (√n * √G)) ^ 2 := by rw [Real.sq_sqrt (x0 _ _)]
        _ = k ^ 2 * (√n ^ 2 * √G ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt hn, Real.sq_sqrt G0]
    rw [mul_pow, mul_pow, s4 n3 n30, s4 n1 n10, s4 n2 n20]; ring
  rw [e] at sq1
  rw [← hG, ← e1, ← e2, ← e3]
  rcases G0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have : G * G ^ 3 ≤ k ^ 6 * (n1 * n2 * n3) * G ^ 3 := by linarith [sq1, (by ring : G * G ^ 3 = G ^ 4)]
    exact le_of_mul_le_mul_right this (by positivity)

/-! ### One dimension -/

theorem four_diff (x y : ℝ) : |x ^ 4 - y ^ 4| ≤ √((x - y) ^ 2) * √(16 * (x ^ 6 + y ^ 6)) := by
  rw [← Real.sqrt_mul (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have : (x ^ 4 - y ^ 4) ^ 2 = (x - y) ^ 2 * ((x + y) * (x ^ 2 + y ^ 2)) ^ 2 := by ring
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have a : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have b : 0 ≤ (x ^ 2 + y ^ 2) ^ 2 := by positivity
  have c : (x ^ 2 + y ^ 2) ^ 3 ≤ 4 * (x ^ 6 + y ^ 6) := by
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg (x ^ 2 - y ^ 2))]
  calc _ = (x + y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 2 * (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) ^ 2 := mul_le_mul_of_nonneg_right a b
    _ ≤ _ := by nlinarith [show 0 ≤ x ^ 6 by positivity, show 0 ≤ y ^ 6 by positivity]

theorem abs_sub_tele {n : ℕ} (a : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : a i ≤ a j + ∑ k : Fin n, |gr a k| := by
  have key : ∀ i : Fin (n + 1), a i - a 0 = ∑ k : Fin n, if k.castSucc < i then gr a k else 0 := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have : a i.succ - a 0 = gr a i + (a i.castSucc - a 0) := by unfold gr; ring
      rw [this, ih]
      have e : ∀ k : Fin n, (if k.castSucc < i.succ then gr a k else 0)
          = (if k = i then gr a k else 0) + if k.castSucc < i.castSucc then gr a k else 0 := fun k => by
        by_cases h1 : k = i
        · subst h1; simp
        · have : k.castSucc < i.succ ↔ k.castSucc < i.castSucc := by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            have : (k : ℕ) ≠ i := fun h => h1 (Fin.ext h)
            omega
          simp [h1, this]
      simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  have : a i - a j = ∑ k : Fin n, ((if k.castSucc < i then gr a k else 0) - if k.castSucc < j then gr a k else 0) := by
    rw [sum_sub_distrib, ← key, ← key]; ring
  have h2 : a i - a j ≤ ∑ k : Fin n, |gr a k| := by
    rw [this]
    refine sum_le_sum fun k _ => ?_
    have h0 := abs_nonneg (gr a k); have h1 := le_abs_self (gr a k); have h3 := neg_abs_le (gr a k)
    split_ifs <;> linarith
  linarith

theorem sum_six_gr {n : ℕ} (g : Fin (n + 1) → ℝ) : ∑ k : Fin n, (g k.succ ^ 6 + g k.castSucc ^ 6) ≤ 2 * ∑ k, g k ^ 6 := by
  have six : ∀ x : ℝ, 0 ≤ x ^ 6 := fun x => by positivity
  have a := Fin.sum_univ_succ fun k => g k ^ 6
  have b := Fin.sum_univ_castSucc fun k => g k ^ 6
  rw [sum_add_distrib]
  linarith [six (g 0), six (g (Fin.last n))]

theorem var_four {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, |gr (fun i => g i ^ 4) k| ≤ 6 * (√(∑ k, gr g k ^ 2) * √(∑ k, g k ^ 6)) := by
  have six : ∀ x : ℝ, 0 ≤ x ^ 6 := fun x => by positivity
  calc _ ≤ ∑ k : Fin n, √(gr g k ^ 2) * √(16 * (g k.succ ^ 6 + g k.castSucc ^ 6)) := sum_le_sum fun k _ => four_diff _ _
    _ ≤ √(∑ k, gr g k ^ 2) * √(∑ k : Fin n, 16 * (g k.succ ^ 6 + g k.castSucc ^ 6)) :=
        sum_sqrt_mul _ (fun _ => sq_nonneg _) fun k => by have := six (g k.succ); have := six (g k.castSucc); positivity
    _ ≤ √(∑ k, gr g k ^ 2) * (6 * √(∑ k, g k ^ 6)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [← mul_sum]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => six _)]
        have := sum_six_gr g
        have : 0 ≤ ∑ k, g k ^ 6 := sum_nonneg fun _ _ => six _
        linarith
    _ = _ := by ring

/-- Free boundary. -/
theorem one_free {n : ℕ} (g : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    g i ^ 4 ≤ 9 * (√(∑ k, gr g k ^ 2 + (∑ k, g k ^ 2) / ((n : ℝ) + 1) ^ 2) * √(∑ k, g k ^ 6)) := by
  have six : ∀ x : ℝ, 0 ≤ x ^ 6 := fun x => by positivity
  have np : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ k : Fin n, |gr (fun i => g i ^ 4) k| := ⟨_, rfl⟩
  have h1 : ∀ j, g i ^ 4 ≤ g j ^ 4 + V := fun j => by rw [hV]; exact abs_sub_tele (fun i => g i ^ 4) i j
  have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (n + 1)))) => h1 j
  rw [sum_add_distrib] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  have h3 : ∑ j, g j ^ 4 ≤ √(∑ k, g k ^ 2) * √(∑ k, g k ^ 6) := by
    refine le_trans (le_of_eq ?_) (sum_sqrt_mul _ (fun _ => sq_nonneg _) fun _ => six _)
    refine sum_congr rfl fun j _ => ?_
    rw [← Real.sqrt_mul (sq_nonneg _), show g j ^ 2 * g j ^ 6 = (g j ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h4 := var_four g
  rw [← hV] at h4
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ k, gr g k ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ k, g k ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = √(∑ k, g k ^ 6) := ⟨_, rfl⟩
  rw [← ha, ← hG] at h4; rw [← hb, ← hG] at h3; rw [← ha, ← hb, ← hG]
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have s1 : √a ≤ √(a + b / ((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by linarith [div_nonneg b0 (sq_nonneg ((n : ℝ) + 1))])
  have s2 : √b / ((n : ℝ) + 1) ≤ √(a + b / ((n : ℝ) + 1) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt b0]; linarith
  have h5 : g i ^ 4 ≤ √b / ((n : ℝ) + 1) * G + V := by
    rw [div_mul_eq_mul_div]
    have : g i ^ 4 * ((n : ℝ) + 1) ≤ √b * G + V * ((n : ℝ) + 1) := by linarith
    rw [← sub_le_iff_le_add, le_div_iff₀ np]; linarith
  have r1 := mul_le_mul_of_nonneg_right s1 G0
  have r2 := mul_le_mul_of_nonneg_right s2 G0
  have : 0 ≤ √(a + b / ((n : ℝ) + 1) ^ 2) * G := by positivity
  linarith

/-- Zero boundary. -/
theorem one_dir4 {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    v i ^ 4 ≤ 9 * (√(∑ k, dv v k ^ 2) * √(∑ k, v k ^ 6)) := by
  obtain ⟨g, hg⟩ : ∃ g : Fin (n + 2) → ℝ, g = Fin.cons 0 (Fin.snoc v 0) := ⟨_, rfl⟩
  have g0 : g 0 = 0 := by rw [hg]; rfl
  have gs : ∀ k : Fin n, g k.succ.castSucc = v k := fun k => by
    rw [hg, show k.succ.castSucc = k.castSucc.succ from rfl, Fin.cons_succ, Fin.snoc_castSucc]
  have gl : g (Fin.last (n + 1)) = 0 := by
    rw [hg, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  have e1 : ∀ k : Fin (n + 1), gr g k ^ 2 = dv v k ^ 2 := fun k => by
    have a : g k.succ = (Fin.snoc v 0 : Fin (n + 1) → ℝ) k := by rw [hg, Fin.cons_succ]
    have b : g k.castSucc = (Fin.cons 0 v : Fin (n + 1) → ℝ) k := by
      refine Fin.cases ?_ (fun j => ?_) k
      · exact g0
      · rw [gs, Fin.cons_succ]
    unfold gr dv; rw [a, b]; ring
  have e2 : ∑ k, g k ^ 6 = ∑ k, v k ^ 6 := by
    rw [Fin.sum_univ_castSucc, gl, Fin.sum_univ_succ]
    have : g (Fin.castSucc 0) = 0 := g0
    rw [this]; simp only [gs]; norm_num
  have h1 := abs_sub_tele (fun i => g i ^ 4) i.succ.castSucc 0
  have h2 := var_four g
  simp only [e1, e2] at h2
  rw [gs, g0] at h1
  have : 0 ≤ √(∑ k, dv v k ^ 2) * √(∑ k, v k ^ 6) := by positivity
  linarith [(by norm_num : (0 : ℝ) ^ 4 = 0)]

end P4
