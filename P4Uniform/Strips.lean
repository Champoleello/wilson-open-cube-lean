import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The open cube `{0,…,m}³`, its rooted tree, and the linear strip estimates
-/

open Finset

namespace P4

/-- Vertices of the cube of side `m`. -/
abbrev Vx (m : ℕ) := Fin (m + 1) × Fin (m + 1) × Fin (m + 1)

/-- Positively oriented edges, in the `x`, `y`, `z` directions. -/
abbrev Edge (m : ℕ) :=
  (Fin m × Fin (m + 1) × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin m × Fin (m + 1))
    ⊕ (Fin (m + 1) × Fin (m + 1) × Fin m)

/-- Elementary squares, in the `xy`, `xz`, `yz` planes. -/
abbrev Face (m : ℕ) :=
  (Fin m × Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1) × Fin m) ⊕ (Fin (m + 1) × Fin m × Fin m)

variable {m : ℕ}

abbrev ex (i : Fin m) (j k : Fin (m + 1)) : Edge m := Sum.inl (i, j, k)
abbrev ey (i : Fin (m + 1)) (j : Fin m) (k : Fin (m + 1)) : Edge m := Sum.inr (Sum.inl (i, j, k))
abbrev ez (i j : Fin (m + 1)) (k : Fin m) : Edge m := Sum.inr (Sum.inr (i, j, k))

/-- First vertex of an edge. -/
def src : Edge m → Vx m
  | Sum.inl (i, j, k) => (i.castSucc, j, k)
  | Sum.inr (Sum.inl (i, j, k)) => (i, j.castSucc, k)
  | Sum.inr (Sum.inr (i, j, k)) => (i, j, k.castSucc)

/-- Second vertex of an edge. -/
def tgt : Edge m → Vx m
  | Sum.inl (i, j, k) => (i.succ, j, k)
  | Sum.inr (Sum.inl (i, j, k)) => (i, j.succ, k)
  | Sum.inr (Sum.inr (i, j, k)) => (i, j, k.succ)

/-- The tree: all `x` edges, the `y` edges in `x = 0`, the `z` edges in `x = y = 0`. -/
def IsTree : Edge m → Prop
  | Sum.inl _ => True
  | Sum.inr (Sum.inl (i, _, _)) => i = 0
  | Sum.inr (Sum.inr (i, j, _)) => i = 0 ∧ j = 0

instance : DecidablePred (IsTree (m := m)) := fun e => by
  rcases e with e | ⟨i, j, k⟩ | ⟨i, j, k⟩ <;> unfold IsTree <;> infer_instance

/-- The four edges around a square, in cyclic order. The last two are traversed backwards. -/
def fedge : Face m → Fin 4 → Edge m
  | Sum.inl (i, j, k) =>
      ![ex i j.castSucc k, ey i.succ j k, ex i j.succ k, ey i.castSucc j k]
  | Sum.inr (Sum.inl (i, j, k)) =>
      ![ex i j k.castSucc, ez i.succ j k, ex i j k.succ, ez i.castSucc j k]
  | Sum.inr (Sum.inr (i, j, k)) =>
      ![ey i j k.castSucc, ez i j.succ k, ey i j k.succ, ez i j.castSucc k]

/-- Orientation signs around a square. -/
def sgn : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- Oriented sum around a square. -/
def curl (u : Edge m → ℝ) (f : Face m) : ℝ := ∑ i, sgn i * u (fedge f i)

theorem curl_eq (u : Edge m → ℝ) (f : Face m) :
    curl u f = u (fedge f 0) + u (fedge f 1) - u (fedge f 2) - u (fedge f 3) := by
  simp [curl, Fin.sum_univ_four, sgn]; ring

/-- The boundary word closes up: consecutive edges share the right vertices. -/
theorem fedge_closed (f : Face m) :
    src (fedge f 0) = src (fedge f 3) ∧ tgt (fedge f 0) = src (fedge f 1) ∧
    tgt (fedge f 1) = tgt (fedge f 2) ∧ src (fedge f 2) = tgt (fedge f 3) := by
  rcases f with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩ <;> simp [fedge, src, tgt]

/-- A telescoping sum along a line of `m` steps. -/
theorem tele (a : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    (a k - a 0) ^ 2 ≤ m * ∑ i : Fin m, (a i.succ - a i.castSucc) ^ 2 := by
  have h1 : ∀ k : Fin (m + 1), |a k - a 0|
      ≤ ∑ i : Fin m with i.castSucc < k, |a i.succ - a i.castSucc| := by
    intro k
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      have e : (univ.filter fun j : Fin m => j.castSucc < i.succ)
          = insert i (univ.filter fun j : Fin m => j.castSucc < i.castSucc) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff,
          Fin.val_succ, Fin.val_castSucc]
        omega
      rw [e, sum_insert (by simp)]
      calc |a i.succ - a 0| = |(a i.succ - a i.castSucc) + (a i.castSucc - a 0)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have h2 : |a k - a 0| ≤ ∑ i : Fin m, |a i.succ - a i.castSucc| :=
    (h1 k).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)
  calc (a k - a 0) ^ 2 = |a k - a 0| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i : Fin m, |a i.succ - a i.castSucc|) ^ 2 := by gcongr
    _ ≤ m * ∑ i : Fin m, |a i.succ - a i.castSucc| ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m)))
          (f := fun i => |a i.succ - a i.castSucc|)
    _ = _ := by simp only [sq_abs]

section partial_sums

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem sum_fst_le {G : α × β × γ → ℝ} (hG : ∀ p, 0 ≤ G p) (b : β) (c : γ) :
    ∑ a, G (a, b, c) ≤ ∑ p, G p := by
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => ?_
  exact single_le_sum (f := fun q => G (a, q)) (fun q _ => hG _) (mem_univ (b, c))

theorem sum_snd_le {G : α × β × γ → ℝ} (hG : ∀ p, 0 ≤ G p) (a : α) (c : γ) :
    ∑ b, G (a, b, c) ≤ ∑ p, G p := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ q, G (a, q))
    (fun a _ => sum_nonneg fun q _ => hG _) (mem_univ a))
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun b _ => single_le_sum (f := fun c => G (a, b, c)) (fun c _ => hG _) (mem_univ c)

theorem sum_thd_le {G : α × β × γ → ℝ} (hG : ∀ p, 0 ≤ G p) (a : α) (b : β) :
    ∑ c, G (a, b, c) ≤ ∑ p, G p := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ q, G (a, q))
    (fun a _ => sum_nonneg fun q _ => hG _) (mem_univ a))
  rw [Fintype.sum_prod_type]
  exact single_le_sum (f := fun b => ∑ c, G (a, b, c))
    (fun b _ => sum_nonneg fun c _ => hG _) (mem_univ b)

end partial_sums

section strips

variable {u : Edge m → ℝ}

theorem strip_y (h0 : ∀ e, IsTree e → u e = 0) (i : Fin (m + 1)) (j : Fin m) (k : Fin (m + 1)) :
    u (ey i j k) ^ 2 ≤ m * ∑ i' : Fin m, curl u (Sum.inl (i', j, k)) ^ 2 := by
  have h := tele (fun i => u (ey i j k)) i
  have e0 : u (ey 0 j k) = 0 := h0 _ rfl
  simp only [e0, sub_zero] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun i' _ => ?_
  rw [curl_eq]
  have e1 : ∀ l, u (ex i' l k) = 0 := fun l => h0 _ trivial
  simp [fedge, e1]

theorem strip_z0 (h0 : ∀ e, IsTree e → u e = 0) (j : Fin (m + 1)) (k : Fin m) :
    u (ez 0 j k) ^ 2 ≤ m * ∑ j' : Fin m, curl u (Sum.inr (Sum.inr (0, j', k))) ^ 2 := by
  have h := tele (fun j => u (ez 0 j k)) j
  have e0 : u (ez 0 0 k) = 0 := h0 _ ⟨rfl, rfl⟩
  simp only [e0, sub_zero] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun j' _ => ?_
  rw [curl_eq]
  have e1 : ∀ l, u (ey 0 j' l) = 0 := fun l => h0 _ rfl
  simp [fedge, e1]

theorem strip_z (h0 : ∀ e, IsTree e → u e = 0) (i j : Fin (m + 1)) (k : Fin m) :
    u (ez i j k) ^ 2 ≤ 2 * (m * ∑ i' : Fin m, curl u (Sum.inr (Sum.inl (i', j, k))) ^ 2)
      + 2 * (m * ∑ j' : Fin m, curl u (Sum.inr (Sum.inr (0, j', k))) ^ 2) := by
  have h := tele (fun i => u (ez i j k)) i
  have h2 := strip_z0 h0 j k
  have h3 : ∑ i' : Fin m, (u (ez i'.succ j k) - u (ez i'.castSucc j k)) ^ 2
      = ∑ i' : Fin m, curl u (Sum.inr (Sum.inl (i', j, k))) ^ 2 := by
    refine sum_congr rfl fun i' _ => ?_
    rw [curl_eq]
    have e1 : ∀ l, u (ex i' j l) = 0 := fun l => h0 _ trivial
    simp [fedge, e1]
  rw [h3] at h
  nlinarith [sq_nonneg (u (ez i j k) - 2 * u (ez 0 j k))]

theorem sum_face (G : Face m → ℝ) :
    ∑ f, G f = ∑ p, G (Sum.inl p) + (∑ p, G (Sum.inr (Sum.inl p)) + ∑ p, G (Sum.inr (Sum.inr p))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

theorem sum_edge (G : Edge m → ℝ) :
    ∑ f, G f = ∑ p, G (Sum.inl p) + (∑ p, G (Sum.inr (Sum.inl p)) + ∑ p, G (Sum.inr (Sum.inr p))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

/-- Maximum bound of the strip lemma. -/
theorem strip_max (h0 : ∀ e, IsTree e → u e = 0) (e : Edge m) :
    u e ^ 2 ≤ 4 * m * ∑ f, curl u f ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a1 : 0 ≤ ∑ p, curl u (Sum.inl p) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have a2 : 0 ≤ ∑ p, curl u (Sum.inr (Sum.inl p)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have a3 : 0 ≤ ∑ p, curl u (Sum.inr (Sum.inr p)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_face]
  rcases e with e | ⟨i, j, k⟩ | ⟨i, j, k⟩
  · rw [h0 (Sum.inl e) trivial, zero_pow two_ne_zero]; positivity
  · have h1 := strip_y h0 i j k
    have h2 := sum_fst_le (G := fun p => curl u (Sum.inl p) ^ 2) (fun _ => sq_nonneg _) j k
    have h3 := mul_le_mul_of_nonneg_left h2 hm
    nlinarith [mul_nonneg hm a1, mul_nonneg hm a2, mul_nonneg hm a3]
  · have h1 := strip_z h0 i j k
    have h2 := sum_fst_le (G := fun p => curl u (Sum.inr (Sum.inl p)) ^ 2) (fun _ => sq_nonneg _) j k
    have h4 := sum_snd_le (G := fun p => curl u (Sum.inr (Sum.inr p)) ^ 2) (fun _ => sq_nonneg _) 0 k
    have h3 := mul_le_mul_of_nonneg_left h2 hm
    have h5 := mul_le_mul_of_nonneg_left h4 hm
    nlinarith [mul_nonneg hm a1, mul_nonneg hm a2, mul_nonneg hm a3]

/-- `ℓ²` bound of the strip lemma. -/
theorem strip_l2 (hm1 : 1 ≤ m) (h0 : ∀ e, IsTree e → u e = 0) :
    ∑ e, u e ^ 2 ≤ 8 * m ^ 3 * ∑ f, curl u f ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set A1 := ∑ p, curl u (Sum.inl p) ^ 2 with hA1
  set A2 := ∑ p, curl u (Sum.inr (Sum.inl p)) ^ 2 with hA2
  set A3 := ∑ p, curl u (Sum.inr (Sum.inr p)) ^ 2 with hA3
  have a1 : 0 ≤ A1 := sum_nonneg fun _ _ => sq_nonneg _
  have a2 : 0 ≤ A2 := sum_nonneg fun _ _ => sq_nonneg _
  have a3 : 0 ≤ A3 := sum_nonneg fun _ _ => sq_nonneg _
  have b0 : ∑ p, u (Sum.inl p) ^ 2 = 0 := sum_eq_zero fun p _ => by
    rw [h0 (Sum.inl p) trivial]; norm_num
  have b1 : ∑ p, u (Sum.inr (Sum.inl p)) ^ 2 ≤ (m + 1) * m * A1 := by
    calc ∑ p, u (Sum.inr (Sum.inl p)) ^ 2
        = ∑ i, ∑ q : Fin m × Fin (m + 1), u (ey i q.1 q.2) ^ 2 := Fintype.sum_prod_type _
      _ ≤ ∑ _i : Fin (m + 1), ∑ q : Fin m × Fin (m + 1),
            m * ∑ i' : Fin m, curl u (Sum.inl (i', q.1, q.2)) ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun q _ => strip_y h0 i q.1 q.2
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, ← mul_sum, sum_comm, hA1,
            Fintype.sum_prod_type, nsmul_eq_mul]
          push_cast; ring
  have b2 : ∑ p, u (Sum.inr (Sum.inr p)) ^ 2
      ≤ 2 * ((m + 1) * m * A2) + 2 * ((m + 1) * (m + 1) * m * A3) := by
    calc ∑ p, u (Sum.inr (Sum.inr p)) ^ 2
        = ∑ i, ∑ q : Fin (m + 1) × Fin m, u (ez i q.1 q.2) ^ 2 := Fintype.sum_prod_type _
      _ ≤ ∑ _i : Fin (m + 1), ∑ q : Fin (m + 1) × Fin m,
            (2 * (m * ∑ i' : Fin m, curl u (Sum.inr (Sum.inl (i', q.1, q.2))) ^ 2)
            + 2 * (m * ∑ j' : Fin m, curl u (Sum.inr (Sum.inr (0, j', q.2))) ^ 2)) :=
          sum_le_sum fun i _ => sum_le_sum fun q _ => strip_z h0 i q.1 q.2
      _ = 2 * ((m + 1) * m * A2) + 2 * ((m + 1) * (m + 1) * m
            * ∑ q : Fin m × Fin m, curl u (Sum.inr (Sum.inr (0, q.1, q.2))) ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, sum_add_distrib, ← mul_sum, ← mul_sum,
            ← mul_sum, ← mul_sum, sum_comm, nsmul_eq_mul]
          have e2 : ∑ q : Fin (m + 1) × Fin m, ∑ j' : Fin m,
              curl u (Sum.inr (Sum.inr (0, j', q.2))) ^ 2
              = (m + 1) * ∑ q : Fin m × Fin m, curl u (Sum.inr (Sum.inr (0, q.1, q.2))) ^ 2 := by
            rw [Fintype.sum_prod_type]
            simp only
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm,
              Fintype.sum_prod_type]
            push_cast; ring
          rw [e2, hA2, Fintype.sum_prod_type (f := fun p : Fin m × Fin (m + 1) × Fin m =>
            curl u (Sum.inr (Sum.inl p)) ^ 2)]
          push_cast; ring
      _ ≤ _ := by
          have : ∑ q : Fin m × Fin m, curl u (Sum.inr (Sum.inr (0, q.1, q.2))) ^ 2 ≤ A3 := by
            rw [hA3, Fintype.sum_prod_type (f := fun p : Fin (m + 1) × Fin m × Fin m =>
              curl u (Sum.inr (Sum.inr p)) ^ 2)]
            exact single_le_sum (f := fun a : Fin (m + 1) => ∑ q : Fin m × Fin m,
              curl u (Sum.inr (Sum.inr (a, q))) ^ 2)
              (fun a _ => sum_nonneg fun q _ => sq_nonneg _) (mem_univ 0)
          gcongr
  rw [sum_edge, sum_face, b0]
  have c1 : ((m : ℝ) + 1) * m ≤ 2 * m ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hm) (sq_nonneg (m : ℝ))]
  have c2 : ((m : ℝ) + 1) * (m + 1) * m ≤ 4 * m ^ 3 := by
    have : ((m : ℝ) + 1) * (m + 1) ≤ 4 * m ^ 2 := by nlinarith
    calc _ ≤ 4 * (m : ℝ) ^ 2 * m := by gcongr
      _ = _ := by ring
  have d1 := mul_le_mul_of_nonneg_right c1 a1
  have d2 := mul_le_mul_of_nonneg_right c1 a2
  have d3 := mul_le_mul_of_nonneg_right c2 a3
  have : (0 : ℝ) ≤ m ^ 3 := by positivity
  nlinarith [mul_nonneg this a1, mul_nonneg this a2, mul_nonneg this a3]

end strips

/-- Root paths: a vertex field vanishing at the root is controlled by its tree increments. -/
theorem tree_bound {t : Vx m → ℝ} {ξ : Edge m → ℝ} (t0 : t 0 = 0)
    (h : ∀ e, IsTree e → ξ e = t (src e) - t (tgt e)) (v : Vx m) :
    t v ^ 2 ≤ 3 * m * ∑ e, ξ e ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨i, j, k⟩ := v
  have a1 : 0 ≤ ∑ p, ξ (Sum.inl p) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have a2 : 0 ≤ ∑ p, ξ (Sum.inr (Sum.inl p)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have a3 : 0 ≤ ∑ p, ξ (Sum.inr (Sum.inr p)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (t (i, j, k) - t (0, j, k)) ^ 2 ≤ m * ∑ p, ξ (Sum.inl p) ^ 2 := by
    refine (tele (fun i => t (i, j, k)) i).trans (mul_le_mul_of_nonneg_left ?_ hm)
    refine le_trans (le_of_eq (sum_congr rfl fun i' _ => ?_))
      (sum_fst_le (G := fun p => ξ (Sum.inl p) ^ 2) (fun _ => sq_nonneg _) j k)
    simp only [h (ex i' j k) trivial, src, tgt]; ring
  have h2 : (t (0, j, k) - t (0, 0, k)) ^ 2 ≤ m * ∑ p, ξ (Sum.inr (Sum.inl p)) ^ 2 := by
    refine (tele (fun j => t (0, j, k)) j).trans (mul_le_mul_of_nonneg_left ?_ hm)
    refine le_trans (le_of_eq (sum_congr rfl fun i' _ => ?_))
      (sum_snd_le (G := fun p => ξ (Sum.inr (Sum.inl p)) ^ 2) (fun _ => sq_nonneg _) 0 k)
    simp only [h (ey 0 i' k) rfl, src, tgt]; ring
  have h3 : (t (0, 0, k) - t (0, 0, 0)) ^ 2 ≤ m * ∑ p, ξ (Sum.inr (Sum.inr p)) ^ 2 := by
    refine (tele (fun k => t (0, 0, k)) k).trans (mul_le_mul_of_nonneg_left ?_ hm)
    refine le_trans (le_of_eq (sum_congr rfl fun i' _ => ?_))
      (sum_thd_le (G := fun p => ξ (Sum.inr (Sum.inr p)) ^ 2) (fun _ => sq_nonneg _) 0 0)
    simp only [h (ez 0 0 i') ⟨rfl, rfl⟩, src, tgt]; ring
  have t0' : t (0, 0, 0) = 0 := t0
  rw [t0', sub_zero] at h3
  rw [sum_edge]
  set a := t (i, j, k)
  set b := t (0, j, k)
  set c := t (0, 0, k)
  have h4 : a ^ 2 ≤ 3 * ((a - b) ^ 2 + (b - c) ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b - (b - c)), sq_nonneg (b - c - c), sq_nonneg (a - b - c)]
  nlinarith [mul_nonneg hm a1, mul_nonneg hm a2, mul_nonneg hm a3]

theorem card_edge (hm : 1 ≤ m) : (Fintype.card (Edge m) : ℝ) ≤ 12 * m ^ 3 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (m : ℝ)), sq_nonneg ((m : ℝ) - 1)]

theorem card_face (hm : 1 ≤ m) : (Fintype.card (Face m) : ℝ) ≤ 6 * m ^ 3 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (m : ℝ))]

theorem card_vx (hm : 1 ≤ m) : (Fintype.card (Vx m) : ℝ) ≤ 8 * m ^ 3 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (m : ℝ)), sq_nonneg ((m : ℝ) - 1)]

end P4
