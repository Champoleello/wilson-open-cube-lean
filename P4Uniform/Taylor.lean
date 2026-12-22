import P4Uniform.Cube
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourth order remainder of the Wilson action on a word of four factors

`SU(2)` is the group of unit quaternions and `v(U) = 1 - re U`.
-/

open Finset Quaternion

namespace P4

/-- Euclidean norm of a colour vector. -/
noncomputable def nrm (a : Fin 3 → ℝ) : ℝ := √(∑ c, a c ^ 2)

theorem nrm_nonneg (a : Fin 3 → ℝ) : 0 ≤ nrm a := Real.sqrt_nonneg _
theorem nrm_sq (a : Fin 3 → ℝ) : nrm a ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [nrm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three]
theorem abs_le_nrm (a : Fin 3 → ℝ) (c : Fin 3) : |a c| ≤ nrm a := by
  apply abs_le_of_sq_le_sq _ (nrm_nonneg a)
  rw [nrm_sq]; fin_cases c <;> simp <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]

/-- Exponential of a purely imaginary quaternion: `cos |a| + (sin |a| / |a|) a`. -/
noncomputable def qexp (a : Fin 3 → ℝ) : ℍ[ℝ] :=
  ⟨Real.cos (nrm a), Real.sinc (nrm a) * a 0, Real.sinc (nrm a) * a 1, Real.sinc (nrm a) * a 2⟩

theorem nrm_neg (a : Fin 3 → ℝ) : nrm (fun c => -a c) = nrm a := by simp [nrm]

/-- Inverse group elements correspond to opposite logarithms. -/
theorem qexp_neg (a : Fin 3 → ℝ) : qexp (fun c => -a c) = star (qexp a) := by
  ext <;> simp [qexp, nrm_neg]

/-- `qexp a` is a unit quaternion. -/
theorem qexp_unit (a : Fin 3 → ℝ) : normSq (qexp a) = 1 := by
  have h := nrm_sq a
  rw [normSq_def']
  simp only [qexp]
  have : Real.sinc (nrm a) * nrm a = Real.sin (nrm a) := by
    by_cases h0 : nrm a = 0
    · simp [h0]
    · rw [Real.sinc_of_ne_zero h0]; field_simp
  have h2 := Real.sin_sq_add_cos_sq (nrm a)
  rw [← this, mul_pow, h] at h2
  linarith [show Real.cos (nrm a) ^ 2 + (Real.sinc (nrm a) * a 0) ^ 2
    + (Real.sinc (nrm a) * a 1) ^ 2 + (Real.sinc (nrm a) * a 2) ^ 2
    = Real.sinc (nrm a) ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + Real.cos (nrm a) ^ 2 by ring]

/-- `v` of an ordered product of four exponentials. -/
noncomputable def vw (A : Fin 4 → Fin 3 → ℝ) : ℝ :=
  1 - (qexp (A 0) * qexp (A 1) * qexp (A 2) * qexp (A 3)).re

/-! ### Trigonometric bounds -/

theorem cos_quad (n : ℝ) : |1 - Real.cos n - n ^ 2 / 2| ≤ 3 * n ^ 4 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := n)
  rcases le_or_gt |n| 1 with h | h
  · have h2 := Real.cos_bound h
    rw [show |n| ^ 4 = n ^ 4 by rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]] at h2
    have : 0 ≤ n ^ 4 := by positivity
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2]
  · have h3 : 1 ≤ n ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h.le
    have h4 := Real.cos_le_one n
    rw [abs_le]
    constructor <;> nlinarith

theorem sinc_quad (n : ℝ) : |1 - Real.sinc n| ≤ 2 * n ^ 2 := by
  rw [← sq_abs n, show Real.sinc n = Real.sinc |n| by
    rcases abs_cases n with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; rw [Real.sinc_neg]]
  have hx := abs_nonneg n
  generalize |n| = x at hx ⊢
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hle := Real.sinc_le_one x
  rw [abs_of_nonneg (by linarith)]
  rcases le_or_gt x 1 with h | h
  · have h2 := Real.sin_gt_sub_cube h0
    rw [Real.sinc_of_ne_zero h0.ne']
    have : 1 - x ^ 2 / 4 ≤ Real.sin x / x := by
      rw [le_div_iff₀ h0]
      have : 0 ≤ x ^ 3 := by positivity
      nlinarith
    nlinarith
  · have := Real.neg_one_le_sinc x
    nlinarith

/-! ### The word estimate -/

theorem prod4 {x y z w e : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hx' : |1 - x| ≤ e) (hy' : |1 - y| ≤ e) (hz' : |1 - z| ≤ e) (hw' : |1 - w| ≤ e) :
    |x * y * z * w - 1| ≤ 4 * e := by
  have hxy : |x * y| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hy
  have hxyz : |x * y * z| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hxy (abs_nonneg _) hz
  have e0 : x * y * z * w - 1
      = -(1 - x) - x * (1 - y) - x * y * (1 - z) - x * y * z * (1 - w) := by ring
  have m : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ e → |a * b| ≤ e := fun {a b} ha hb => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  have h1 := abs_le.1 hx'
  have h2 := abs_le.1 (m hx hy')
  have h3 := abs_le.1 (m hxy hz')
  have h4 := abs_le.1 (m hxyz hw')
  rw [e0, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

def dt (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem abs_mul_le' {a b s r : ℝ} (ha : |a| ≤ s) (hb : |b| ≤ r) : |a * b| ≤ s * r := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem dt_le {a b : Fin 3 → ℝ} {t : ℝ} (ha : ∀ c, |a c| ≤ t) (hb : ∀ c, |b c| ≤ t) :
    |dt a b| ≤ 3 * t ^ 2 := by
  have h := fun c => abs_le.1 (abs_mul_le' (ha c) (hb c))
  unfold dt
  rw [abs_le]
  constructor <;> nlinarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]

theorem trip_le {a b d : Fin 3 → ℝ} {t : ℝ} (ha : ∀ c, |a c| ≤ t) (hb : ∀ c, |b c| ≤ t)
    (hd : ∀ c, |d c| ≤ t) : |trip a b d| ≤ 6 * t ^ 3 := by
  refine (abs_trip_le6 a b d).trans ?_
  have h : ∀ i j k, |a i| * |b j| * |d k| ≤ t * t * t := fun i j k =>
    mul_le_mul (mul_le_mul (ha i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (ha i))) (hd k)
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (ha i)) ((abs_nonneg _).trans (ha i)))
  linarith [h 0 1 2, h 0 2 1, h 1 2 0, h 1 0 2, h 2 0 1, h 2 1 0, show t * t * t = t ^ 3 by ring]

/-- Exact decomposition of the word, for arbitrary values of the cosines and sincs. -/
theorem word_identity (a b d e : Fin 3 → ℝ) (c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ : ℝ) :
    1 - ((⟨c₁, s₁ * a 0, s₁ * a 1, s₁ * a 2⟩ : ℍ[ℝ]) * ⟨c₂, s₂ * b 0, s₂ * b 1, s₂ * b 2⟩
        * ⟨c₃, s₃ * d 0, s₃ * d 1, s₃ * d 2⟩ * ⟨c₄, s₄ * e 0, s₄ * e 1, s₄ * e 2⟩).re
      - (∑ c, (a c + b c + d c + e c) ^ 2) / 2 - XY ![a, b, d, e]
    = (1 - c₁ * c₂ * c₃ * c₄ - (dt a a + dt b b + dt d d + dt e e) / 2)
      + ((s₁ * s₂ * c₃ * c₄ - 1) * dt a b + (s₁ * c₂ * s₃ * c₄ - 1) * dt a d
        + (s₁ * c₂ * c₃ * s₄ - 1) * dt a e + (c₁ * s₂ * s₃ * c₄ - 1) * dt b d
        + (c₁ * s₂ * c₃ * s₄ - 1) * dt b e + (c₁ * c₂ * s₃ * s₄ - 1) * dt d e)
      + ((s₁ * s₂ * s₃ * c₄ - 1) * trip a b d + (s₁ * s₂ * c₃ * s₄ - 1) * trip a b e
        + (s₁ * c₂ * s₃ * s₄ - 1) * trip a d e + (c₁ * s₂ * s₃ * s₄ - 1) * trip b d e)
      - s₁ * s₂ * s₃ * s₄ * (dt a b * dt d e - dt a d * dt b e + dt a e * dt b d) := by
  simp [XY, trip, dt, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

theorem cos4 {c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄ t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (h₁ : |1 - c₁ - n₁ / 2| ≤ 3 * t ^ 4) (h₂ : |1 - c₂ - n₂ / 2| ≤ 3 * t ^ 4)
    (h₃ : |1 - c₃ - n₃ / 2| ≤ 3 * t ^ 4) (h₄ : |1 - c₄ - n₄ / 2| ≤ 3 * t ^ 4)
    (p₁ : |1 - c₁| ≤ t ^ 2) (p₂ : |1 - c₂| ≤ t ^ 2) (p₃ : |1 - c₃| ≤ t ^ 2)
    (p₄ : |1 - c₄| ≤ t ^ 2) :
    |1 - c₁ * c₂ * c₃ * c₄ - (n₁ + n₂ + n₃ + n₄) / 2| ≤ 23 * t ^ 4 := by
  obtain ⟨u, hu⟩ : ∃ u, u = t ^ 2 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ sq_nonneg t
  have hu1 : u ≤ 1 := hu ▸ pow_le_one₀ ht0 ht
  have h4 : t ^ 4 = u * u := by rw [hu]; ring
  rw [← hu] at p₁ p₂ p₃ p₄
  rw [h4] at h₁ h₂ h₃ h₄ ⊢
  have q := fun {a b : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ u) => abs_mul_le' ha hb
  have q12 := q p₁ p₂
  have q13 := q p₁ p₃
  have q14 := q p₁ p₄
  have q23 := q p₂ p₃
  have q24 := q p₂ p₄
  have q34 := q p₃ p₄
  have lift : ∀ {a b : ℝ}, |a| ≤ u * u → |b| ≤ u → |a * b| ≤ u * u := fun {a b} ha hb =>
    (abs_mul_le' ha hb).trans (mul_le_of_le_one_right (mul_nonneg hu0 hu0) hu1)
  have r1 := lift q12 p₃
  have r2 := lift q12 p₄
  have r3 := lift q13 p₄
  have r4 := lift q23 p₄
  have r5 := lift r1 p₄
  have e : 1 - c₁ * c₂ * c₃ * c₄ - (n₁ + n₂ + n₃ + n₄) / 2
      = (1 - c₁ - n₁ / 2) + (1 - c₂ - n₂ / 2) + (1 - c₃ - n₃ / 2) + (1 - c₄ - n₄ / 2)
        - ((1 - c₁) * (1 - c₂) + (1 - c₁) * (1 - c₃) + (1 - c₁) * (1 - c₄)
          + (1 - c₂) * (1 - c₃) + (1 - c₂) * (1 - c₄) + (1 - c₃) * (1 - c₄))
        + ((1 - c₁) * (1 - c₂) * (1 - c₃) + (1 - c₁) * (1 - c₂) * (1 - c₄)
          + (1 - c₁) * (1 - c₃) * (1 - c₄) + (1 - c₂) * (1 - c₃) * (1 - c₄))
        - (1 - c₁) * (1 - c₂) * (1 - c₃) * (1 - c₄) := by ring
  rw [e]
  rw [abs_le] at *
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, q12.1, q12.2, q13.1,
    q13.2, q14.1, q14.2, q23.1, q23.2, q24.1, q24.2, q34.1, q34.2, r1.1, r1.2, r2.1, r2.2, r3.1,
    r3.2, r4.1, r4.2, r5.1, r5.2]

/-- **Word estimate**, unscaled. -/
theorem word_unscaled (A : Fin 4 → Fin 3 → ℝ) {t : ℝ} (ht : t ≤ 1) (hA : ∀ i, nrm (A i) ≤ t) :
    |vw A - (∑ c, (∑ i, A i c) ^ 2) / 2 - XY A| ≤ 400 * t ^ 4 := by
  have ht0 : 0 ≤ t := (nrm_nonneg _).trans (hA 0)
  have hA' : A = ![A 0, A 1, A 2, A 3] := by ext i; fin_cases i <;> rfl
  have hc : ∀ i c, |A i c| ≤ t := fun i c => (abs_le_nrm _ c).trans (hA i)
  have n2 : ∀ i, nrm (A i) ^ 2 ≤ t ^ 2 := fun i => pow_le_pow_left₀ (nrm_nonneg _) (hA i) 2
  have n4 : ∀ i, nrm (A i) ^ 4 ≤ t ^ 4 := fun i => pow_le_pow_left₀ (nrm_nonneg _) (hA i) 4
  have cb : ∀ i, |Real.cos (nrm (A i))| ≤ 1 := fun i => Real.abs_cos_le_one _
  have sb : ∀ i, |Real.sinc (nrm (A i))| ≤ 1 := fun i => Real.abs_sinc_le_one _
  have c1 : ∀ i, |1 - Real.cos (nrm (A i))| ≤ t ^ 2 := fun i => by
    have h := Real.one_sub_sq_div_two_le_cos (x := nrm (A i))
    rw [abs_of_nonneg (by linarith [Real.cos_le_one (nrm (A i))])]
    nlinarith [n2 i, sq_nonneg (nrm (A i))]
  have ht2 := sq_nonneg t
  have c2 : ∀ i, |1 - Real.cos (nrm (A i))| ≤ 2 * t ^ 2 := fun i => (c1 i).trans (by linarith)
  have s2 : ∀ i, |1 - Real.sinc (nrm (A i))| ≤ 2 * t ^ 2 := fun i =>
    (sinc_quad _).trans (by linarith [n2 i])
  have hdd : ∀ i, dt (A i) (A i) = nrm (A i) ^ 2 := fun i => by rw [nrm_sq, dt]; ring
  have c4 : ∀ i, |1 - Real.cos (nrm (A i)) - dt (A i) (A i) / 2| ≤ 3 * t ^ 4 := fun i => by
    rw [hdd]; exact (cos_quad _).trans (by linarith [n4 i])
  have id := word_identity (A 0) (A 1) (A 2) (A 3) (Real.cos (nrm (A 0))) (Real.cos (nrm (A 1)))
    (Real.cos (nrm (A 2))) (Real.cos (nrm (A 3))) (Real.sinc (nrm (A 0))) (Real.sinc (nrm (A 1)))
    (Real.sinc (nrm (A 2))) (Real.sinc (nrm (A 3)))
  rw [← hA'] at id
  change vw A - (∑ c, (A 0 c + A 1 c + A 2 c + A 3 c) ^ 2) / 2 - XY A = _ at id
  simp only [Fin.sum_univ_four]
  rw [id]
  have k0 := cos4 ht0 ht (c4 0) (c4 1) (c4 2) (c4 3) (c1 0) (c1 1) (c1 2) (c1 3)
  have P2 : ∀ {x i j}, |x| ≤ 4 * (2 * t ^ 2) → |x * dt (A i) (A j)| ≤ 24 * t ^ 4 := fun {x i j} hx =>
    (abs_mul_le' hx (dt_le (hc i) (hc j))).trans (le_of_eq (by ring))
  have t5 : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one ht0 ht (by norm_num)
  have P3 : ∀ {x i j k}, |x| ≤ 4 * (2 * t ^ 2) → |x * trip (A i) (A j) (A k)| ≤ 48 * t ^ 4 :=
    fun {x i j k} hx => (abs_mul_le' hx (trip_le (hc i) (hc j) (hc k))).trans (by
      have : 4 * (2 * t ^ 2) * (6 * t ^ 3) = 48 * t ^ 5 := by ring
      linarith)
  have a1 := P2 (i := 0) (j := 1) (prod4 (sb 0) (sb 1) (cb 2) (s2 0) (s2 1) (c2 2) (c2 3))
  have a2 := P2 (i := 0) (j := 2) (prod4 (sb 0) (cb 1) (sb 2) (s2 0) (c2 1) (s2 2) (c2 3))
  have a3 := P2 (i := 0) (j := 3) (prod4 (sb 0) (cb 1) (cb 2) (s2 0) (c2 1) (c2 2) (s2 3))
  have a4 := P2 (i := 1) (j := 2) (prod4 (cb 0) (sb 1) (sb 2) (c2 0) (s2 1) (s2 2) (c2 3))
  have a5 := P2 (i := 1) (j := 3) (prod4 (cb 0) (sb 1) (cb 2) (c2 0) (s2 1) (c2 2) (s2 3))
  have a6 := P2 (i := 2) (j := 3) (prod4 (cb 0) (cb 1) (sb 2) (c2 0) (c2 1) (s2 2) (s2 3))
  have b1 := P3 (i := 0) (j := 1) (k := 2) (prod4 (sb 0) (sb 1) (sb 2) (s2 0) (s2 1) (s2 2) (c2 3))
  have b2 := P3 (i := 0) (j := 1) (k := 3) (prod4 (sb 0) (sb 1) (cb 2) (s2 0) (s2 1) (c2 2) (s2 3))
  have b3 := P3 (i := 0) (j := 2) (k := 3) (prod4 (sb 0) (cb 1) (sb 2) (s2 0) (c2 1) (s2 2) (s2 3))
  have b4 := P3 (i := 1) (j := 2) (k := 3) (prod4 (cb 0) (sb 1) (sb 2) (c2 0) (s2 1) (s2 2) (s2 3))
  have D := fun i j => dt_le (hc i) (hc j)
  have g1 := abs_le.1 (abs_mul_le' (D 0 1) (D 2 3))
  have g2 := abs_le.1 (abs_mul_le' (D 0 2) (D 1 3))
  have g3 := abs_le.1 (abs_mul_le' (D 0 3) (D 1 2))
  have g : |dt (A 0) (A 1) * dt (A 2) (A 3) - dt (A 0) (A 2) * dt (A 1) (A 3)
      + dt (A 0) (A 3) * dt (A 1) (A 2)| ≤ 27 * t ^ 4 := by
    have : 3 * t ^ 2 * (3 * t ^ 2) = 9 * t ^ 4 := by ring
    rw [this] at g1 g2 g3
    rw [abs_le]; constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
  have hs : |Real.sinc (nrm (A 0)) * Real.sinc (nrm (A 1)) * Real.sinc (nrm (A 2))
      * Real.sinc (nrm (A 3))| ≤ 1 := by
    simp only [abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (sb 0) (abs_nonneg _) (sb 1)) (abs_nonneg _) (sb 2))
      (abs_nonneg _) (sb 3)
  have g' := abs_mul_le' hs g
  rw [one_mul] at g'
  have t4 : 0 ≤ t ^ 4 := by positivity
  rw [abs_le] at k0 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 g' ⊢
  constructor <;> linarith [k0.1, k0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2,
    a6.1, a6.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, g'.1, g'.2]

theorem nrm_four (a : Fin 3 → ℝ) : nrm a ^ 4 ≤ 3 * ∑ c, a c ^ 4 := by
  rw [show nrm a ^ 4 = (nrm a ^ 2) ^ 2 by ring, nrm_sq, Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 ^ 2 - a 1 ^ 2), sq_nonneg (a 0 ^ 2 - a 2 ^ 2),
    sq_nonneg (a 1 ^ 2 - a 2 ^ 2)]

theorem nrm_smul {g : ℝ} (hg : 0 ≤ g) (a : Fin 3 → ℝ) : nrm (fun c => g * a c) = g * nrm a := by
  rw [nrm, nrm, ← Real.sqrt_sq hg, ← Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg, mul_sum]
  simp only [mul_pow]

/-- **Word estimate** at scale `g`, as used in Section 5 of the manuscript. -/
theorem word_estimate (A : Fin 4 → Fin 3 → ℝ) {g : ℝ} (hg : 0 < g) (hA : ∀ i, g * nrm (A i) ≤ 1) :
    |vw (fun i c => g * A i c) / g ^ 2 - (∑ c, (∑ i, A i c) ^ 2) / 2 - g * XY A|
      ≤ 1200 * g ^ 2 * ∑ i, ∑ c, A i c ^ 4 := by
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => nrm (A i)
  have h := word_unscaled (fun i c => g * A i c) (t := g * nrm (A i₀)) (hA i₀) fun i => by
    rw [nrm_smul hg.le]; exact mul_le_mul_of_nonneg_left (hi i) hg.le
  have e1 : ∑ c, (∑ i, g * A i c) ^ 2 = g ^ 2 * ∑ c, (∑ i, A i c) ^ 2 := by
    simp only [← mul_sum, mul_pow]
  have e2 : XY (fun i c => g * A i c) = g ^ 3 * XY A := by
    simp [XY, trip, Fin.sum_univ_four]; ring
  rw [e1, e2] at h
  have hg2 : 0 < g ^ 2 := by positivity
  have e3 : vw (fun i c => g * A i c) / g ^ 2 - (∑ c, (∑ i, A i c) ^ 2) / 2 - g * XY A
      = (vw (fun i c => g * A i c) - (g ^ 2 * ∑ c, (∑ i, A i c) ^ 2) / 2 - g ^ 3 * XY A) / g ^ 2 := by
    field_simp
  rw [e3, abs_div, abs_of_pos hg2, div_le_iff₀ hg2]
  refine h.trans ?_
  have h1 : ∑ c, A i₀ c ^ 4 ≤ ∑ i, ∑ c, A i c ^ 4 :=
    single_le_sum (f := fun i => ∑ c, A i c ^ 4)
      (fun i _ => sum_nonneg fun c _ => by positivity) (mem_univ i₀)
  calc 400 * (g * nrm (A i₀)) ^ 4 = 400 * g ^ 4 * nrm (A i₀) ^ 4 := by ring
    _ ≤ 400 * g ^ 4 * (3 * ∑ i, ∑ c, A i c ^ 4) := by
        gcongr; exact (nrm_four _).trans (by linarith)
    _ = _ := by ring

end P4
