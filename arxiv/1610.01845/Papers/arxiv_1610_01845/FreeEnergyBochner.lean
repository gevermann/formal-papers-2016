module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_01845.FreeEnergyBasic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Discrete Bochner Log-Concave Variance Bounds (`arXiv:1610.01845v4`)

Formalization of the discrete Bochner / Brascamp-Lieb log-concave variance bounds for the
single-cell cumulant variance `phi₂ a v x p` used in the formalization of Yu. V. Kozitsky,
M. P. Kozlovskii, and O. A. Dobush, *A phase transition in a Curie-Weiss system with binary
interactions* (`arXiv:1610.01845v4`).

## Main declarations

- `Papers.arxiv_1610_01845.phi₂_le_inv_two_one_sub_exp`:
  discrete Bochner variance bound `phi₂ a v x p ≤ 1 / (2 * (1 - exp (-a*p/2)))`.
- `Papers.arxiv_1610_01845.phi₂_le_inv_add_half`:
  linearized variance bound `phi₂ a v x p ≤ 1 / (a * p) + 1 / 2`.

## Source correspondence

- `Dobush_cor.tex` (§2.4):
  - Uniform log-concave cell variance upper bound supporting Theorem 2.1:
    `phi₂_le_inv_two_one_sub_exp`, `phi₂_le_inv_add_half`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Nat

namespace Papers.arxiv_1610_01845

/-! ### 1. Cell-weight ratio helpers -/

private noncomputable def cellWeight (a v x p : ℝ) (n : ℕ) : ℝ :=
  v ^ n / (n.factorial : ℝ) * Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)

private lemma cellWeight_pos {a v p : ℝ} (hv : 0 < v) (x : ℝ) (n : ℕ) :
    0 < cellWeight a v x p n := by simp only [cellWeight]; positivity

private lemma cellWeight_succ_div_cellWeight {v : ℝ} (hv : 0 < v) (a x p : ℝ) (n : ℕ) :
    cellWeight a v x p (n + 1) / cellWeight a v x p n =
      v / (n + 1 : ℝ) * Real.exp (x - (a * p) * ((n : ℝ) + 1 / 2)) := by
  have hn_pos : (n.factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (x * ((n + 1 : ℕ) : ℝ) - (a * p / 2) * ((n + 1 : ℕ) : ℝ) ^ 2) /
      Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) =
      Real.exp (x - (a * p) * ((n : ℝ) + 1 / 2)) := by
    rw [← Real.exp_sub]; congr 1; push_cast; ring
  simp only [cellWeight]
  rw [← div_mul_div_comm, ← Nat.cast_succ, hexp, pow_succ, Nat.factorial_succ]
  push_cast; field_simp [hn_pos, hv.ne']

/-! ### 2. Discrete Bochner edge inequality and telescoping identity -/

private lemma bochner_edge_coeff_ge {Q : ℕ → ℝ} {α : ℝ} (hα : 0 < α) (hQ : ∀ k, 0 < Q k)
    (hstep : ∀ k, Q (k + 2) / Q (k + 1) ≤ Real.exp (-α) * (Q (k + 1) / Q k))
    (N n : ℕ) (hn : n ≤ N) :
    2 * (1 - Real.exp (-α / 2)) * Real.sqrt (Q n * Q (n + 1)) ≤
      (if n = 0 then Q 1 else 0) + (if n = N then Q N else 0) +
        (if n < N then Q n - Real.sqrt (Q n * Q (n + 2)) else 0) +
        (if 0 < n then Q (n + 1) - Real.sqrt (Q (n - 1) * Q (n + 1)) else 0) := by
  let e : ℝ := Real.exp (-α / 2)
  have he_pos : 0 < e := Real.exp_pos _
  have h1e_pos : 0 < 1 - e := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1e_le_sqrt : 1 - e ≤ Real.sqrt (1 - e) := by
    have h1 : (1 - e) ^ 2 ≤ 1 - e := by nlinarith [show 1 - e ≤ 1 by linarith]
    calc 1 - e = Real.sqrt ((1 - e) ^ 2) := (Real.sqrt_sq h1e_pos.le).symm
      _ ≤ Real.sqrt (1 - e) := Real.sqrt_le_sqrt h1
  have hamgm : ∀ t : ℝ, 0 < t → 2 ≤ t + t⁻¹ := fun t ht ↦ by
    have hsq : 0 ≤ (t - 1) ^ 2 / t := by positivity
    linarith [show t + t⁻¹ - 2 = (t - 1) ^ 2 / t by field_simp [ht.ne']; ring]
  have hamgm_left : ∀ t : ℝ, 0 < t → 2 * (1 - e) ≤ t * (1 - e) + t⁻¹ := fun t ht ↦ by
    let s := Real.sqrt (1 - e); have hs : 0 < s := Real.sqrt_pos.mpr h1e_pos
    have hid : t * (1 - e) + t⁻¹ = s * (t * s + (t * s)⁻¹) := by
      rw [← Real.sq_sqrt h1e_pos.le]; field_simp [ht.ne', hs.ne']; ring
    rw [hid]
    calc 2 * (1 - e) ≤ 2 * s := by nlinarith
      _ ≤ s * (t * s + (t * s)⁻¹) := by nlinarith [hamgm (t * s) (mul_pos ht hs)]
  have hamgm_right : ∀ t : ℝ, 0 < t → 2 * (1 - e) ≤ t + t⁻¹ * (1 - e) := fun t ht ↦ by
    simpa [inv_inv, add_comm] using hamgm_left t⁻¹ (inv_pos.mpr ht)
  let we : ℕ → ℝ := fun k ↦ Real.sqrt (Q k * Q (k + 1))
  let r : ℕ → ℝ := fun k ↦ Real.sqrt (Q (k + 1) / Q k)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ Real.sqrt_pos.mpr (div_pos (hQ (k + 1)) (hQ k))
  have hwe_pos : ∀ k, 0 < we k := fun k ↦ Real.sqrt_pos.mpr (mul_pos (hQ k) (hQ (k + 1)))
  have hQ0 : ∀ k, Q k = we k * (r k)⁻¹ := fun k ↦ by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (mul_pos (hQ k) (hQ (k + 1))).le]
    rw [show Q k * Q (k + 1) * (Q (k + 1) / Q k)⁻¹ = Q k ^ 2 by
      field_simp [(hQ k).ne', (hQ (k + 1)).ne'], Real.sqrt_sq (hQ k).le]
  have hQ1 : ∀ k, Q (k + 1) = we k * r k := fun k ↦ by
    rw [← Real.sqrt_mul (mul_pos (hQ k) (hQ (k + 1))).le]
    rw [show Q k * Q (k + 1) * (Q (k + 1) / Q k) = Q (k + 1) ^ 2 by
      field_simp [(hQ k).ne'], Real.sqrt_sq (hQ (k + 1)).le]
  have hQ02 : ∀ k, Real.sqrt (Q k * Q (k + 2)) = we k * r (k + 1) := fun k ↦ by
    rw [← Real.sqrt_mul (mul_pos (hQ k) (hQ (k + 1))).le]; congr 1; field_simp [(hQ (k + 1)).ne']
  have hQ_prev : ∀ k, 0 < k → Real.sqrt (Q (k - 1) * Q (k + 1)) = we k * (r (k - 1))⁻¹ := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_sub_one, ← Real.sqrt_inv, ← Real.sqrt_mul (mul_pos (hQ (m + 1)) (hQ (m + 2))).le]
    congr 1; field_simp [(hQ m).ne', (hQ (m + 1)).ne']
  have hr_step : ∀ k, r (k + 1) ≤ e * r k := fun k ↦ by
    have hsq : Q (k + 2) / Q (k + 1) ≤ (e * r k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos (hQ (k + 1)) (hQ k)).le,
        show e ^ 2 = Real.exp (-α) by simp only [e, ← Real.exp_nat_mul]; congr 1; ring]
      exact hstep k
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg he_pos.le (hr_pos k).le))
  have hr_inv_step : ∀ k, 0 < k → (r (k - 1))⁻¹ ≤ e * (r k)⁻¹ := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hmul : (r m)⁻¹ * r (m + 1) ≤ e :=
      (inv_mul_le_iff₀ (hr_pos m)).mpr (by linarith [hr_step m])
    calc (r (m + 1 - 1))⁻¹ = ((r m)⁻¹ * r (m + 1)) * (r (m + 1))⁻¹ := by
          simp only [Nat.succ_sub_one]; field_simp [(hr_pos (m + 1)).ne']
      _ ≤ e * (r (m + 1))⁻¹ := by gcongr
  change 2 * (1 - e) * we n ≤ _
  by_cases hn0 : n = 0 <;> by_cases hnN : n = N
  · subst hn0; subst hnN; simp only [↓reduceIte, lt_self_iff_false, add_zero]
    rw [hQ1 0, hQ0 0, ← mul_add]
    have h1 := hamgm (r 0) (hr_pos 0)
    have h2 : 2 * (1 - e) ≤ r 0 + (r 0)⁻¹ := by linarith
    exact (mul_le_mul_of_nonneg_right h2 (hwe_pos 0).le).trans_eq (mul_comm _ _)
  · subst hn0; have h0N : 0 < N := Nat.pos_of_ne_zero (Ne.symm hnN)
    simp only [↓reduceIte, hnN, h0N, lt_self_iff_false, add_zero]
    rw [hQ02 0, hQ1 0, hQ0 0]
    have h1 := mul_le_mul_of_nonneg_right (hamgm_left (r 0) (hr_pos 0)) (hwe_pos 0).le
    have h2 : (r 0 * (1 - e) + (r 0)⁻¹) * we 0 ≤ (r 0 + ((r 0)⁻¹ - r 1)) * we 0 :=
      mul_le_mul_of_nonneg_right (by linarith [hr_step 0]) (hwe_pos 0).le
    linarith
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    subst hnN; simp only [hn0, ↓reduceIte, lt_self_iff_false, hpos, zero_add, add_zero]
    rw [hQ_prev n hpos, hQ0 n, hQ1 n]
    have h1 := mul_le_mul_of_nonneg_right (hamgm_right (r n) (hr_pos n)) (hwe_pos n).le
    have h2 : (r n + (r n)⁻¹ * (1 - e)) * we n ≤
        ((r n)⁻¹ + (r n - (r (n - 1))⁻¹)) * we n :=
      mul_le_mul_of_nonneg_right (by linarith [hr_inv_step n hpos]) (hwe_pos n).le
    linarith
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hlt : n < N := lt_of_le_of_ne hn hnN
    simp only [hn0, ↓reduceIte, hnN, hlt, hpos, zero_add]
    rw [hQ02 n, hQ_prev n hpos, hQ0 n, hQ1 n]
    have h1 : 2 * (1 - e) ≤ (1 - e) * (r n + (r n)⁻¹) := by
      have := mul_le_mul_of_nonneg_left (hamgm (r n) (hr_pos n)) h1e_pos.le; linarith
    have h2 : (1 - e) * (r n + (r n)⁻¹) ≤ ((r n)⁻¹ - r (n + 1)) + (r n - (r (n - 1))⁻¹) := by
      linarith [hr_step n, hr_inv_step n hpos]
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (hwe_pos n).le
    linarith

private lemma bochner_var_telescoping (N : ℕ) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (hQ_sum : ∑ k ∈ Finset.range (N + 2), Q k = 1) :
    let m := ∑ k ∈ Finset.range (N + 2), (k : ℝ) * Q k
    let Var := ∑ k ∈ Finset.range (N + 2), ((k : ℝ) - m) ^ 2 * Q k
    let T : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Ico (n + 1) (N + 2), Q k * ((k : ℝ) - m)
    Var = ∑ n ∈ Finset.range (N + 1), T n ∧
      Var = T 0 ^ 2 / Q 0 + (∑ n ∈ Finset.range N, (T n - T (n + 1)) ^ 2 / Q (n + 1)) +
        T N ^ 2 / Q (N + 1) := by
  intro m Var T
  have hsum0 : ∑ k ∈ Finset.range (N + 2), Q k * ((k : ℝ) - m) = 0 := by
    have heq : ∑ k ∈ Finset.range (N + 2), Q k * ((k : ℝ) - m) =
        (∑ k ∈ Finset.range (N + 2), (k : ℝ) * Q k) -
          m * (∑ k ∈ Finset.range (N + 2), Q k) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq, hQ_sum, mul_one]; exact sub_self m
  have hT_last : T (N + 1) = 0 := by simp [T]
  have hT_step : ∀ n ≤ N, T n - T (n + 1) = Q (n + 1) * ((n + 1 : ℝ) - m) := fun n hn ↦ by
    dsimp only [T]; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : n + 1 < N + 2)]; push_cast; ring
  have hT_zero : T 0 = -(Q 0 * ((0 : ℝ) - m)) := by
    have hsplit : ∑ k ∈ Finset.range (N + 2), Q k * ((k : ℝ) - m) = Q 0 * ((0 : ℝ) - m) + T 0 := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 2)]; simp [T]
    linarith
  have hVar_sumT : Var = ∑ n ∈ Finset.range (N + 1), T n := by
    have hrew : ∑ n ∈ Finset.range (N + 1), T n =
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 2),
          if n < k then Q k * ((k : ℝ) - m) else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := Finset.mem_range.mp hn
      dsimp only [T]; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hrew, Finset.sum_comm]
    have hinner : ∑ k ∈ Finset.range (N + 2), ∑ n ∈ Finset.range (N + 1),
          (if n < k then Q k * ((k : ℝ) - m) else 0) =
        ∑ k ∈ Finset.range (N + 2), (k : ℝ) * (Q k * ((k : ℝ) - m)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      have hfilt : (Finset.range (N + 1)).filter (fun n ↦ n < k) = Finset.range k := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hinner]
    have hdiff : (∑ k ∈ Finset.range (N + 2), (k : ℝ) * (Q k * ((k : ℝ) - m))) - Var =
        m * ∑ k ∈ Finset.range (N + 2), Q k * ((k : ℝ) - m) := by
      simp only [Var, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum0, mul_zero] at hdiff; linarith
  refine ⟨hVar_sumT, ?_⟩
  let prevT : ℕ → ℝ := fun n ↦ if n = 0 then 0 else T (n - 1)
  have hunit : ∀ n ∈ Finset.range (N + 1),
      (T n - prevT n) / Q n + (T n - T (n + 1)) / Q (n + 1) = 1 := fun n hn ↦ by
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 : (T n - prevT n) / Q n = -((n : ℝ) - m) := by
      rcases eq_or_ne n 0 with rfl | hne
      · dsimp only [prevT]; rw [ite_eq_left rfl, sub_zero, hT_zero, Nat.cast_zero]
        field_simp [(hQ 0).ne']
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        dsimp only [prevT]; rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one]
        have heq : T k.succ - T k = -(Q k.succ * ((k.succ : ℝ) - m)) := by
          have := hT_step k (by omega); rw [← Nat.add_one]; push_cast; linarith
        rw [heq]; field_simp [(hQ k.succ).ne']
    have h2 : (T n - T (n + 1)) / Q (n + 1) = (n + 1 : ℝ) - m := by
      rw [hT_step n hn']; field_simp [(hQ (n + 1)).ne']
    rw [h1, h2]; ring
  have hboch1 : Var = (∑ n ∈ Finset.range (N + 1), T n * (T n - prevT n) / Q n) +
      (∑ n ∈ Finset.range (N + 1), T n * (T n - T (n + 1)) / Q (n + 1)) := by
    rw [hVar_sumT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    calc T n = T n * ((T n - prevT n) / Q n + (T n - T (n + 1)) / Q (n + 1)) := by
          rw [hunit n hn, mul_one]
      _ = _ := by ring
  have hpart1 : ∑ n ∈ Finset.range (N + 1), T n * (T n - prevT n) / Q n =
      T 0 ^ 2 / Q 0 + ∑ n ∈ Finset.range N, T (n + 1) * (T (n + 1) - T n) / Q (n + 1) := by
    rw [Finset.sum_range_succ']
    have h0 : T 0 * (T 0 - prevT 0) / Q 0 = T 0 ^ 2 / Q 0 := by
      dsimp only [prevT]; rw [ite_eq_left rfl, sub_zero, sq]
    rw [h0, add_comm _ (T 0 ^ 2 / Q 0)]
    refine congrArg (T 0 ^ 2 / Q 0 + ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
    dsimp only [prevT]; rw [ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_one]
  have hpart2 : ∑ n ∈ Finset.range (N + 1), T n * (T n - T (n + 1)) / Q (n + 1) =
      (∑ n ∈ Finset.range N, T n * (T n - T (n + 1)) / Q (n + 1)) + T N ^ 2 / Q (N + 1) := by
    rw [Finset.sum_range_succ, hT_last, sub_zero, sq]
  rw [hboch1, hpart1, hpart2]
  have hcomb : (∑ n ∈ Finset.range N, T (n + 1) * (T (n + 1) - T n) / Q (n + 1)) +
      (∑ n ∈ Finset.range N, T n * (T n - T (n + 1)) / Q (n + 1)) =
      ∑ n ∈ Finset.range N, (T n - T (n + 1)) ^ 2 / Q (n + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  linarith

/-! ### 3. Finite truncation bound and limiting variance inequalities -/

private lemma bochner_truncation_le {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (x : ℝ)
    (N : ℕ) :
    let w := cellWeight a v x p
    let Z := ∑ k ∈ Finset.range (N + 2), w k
    (∑ k ∈ Finset.range (N + 2), (k : ℝ) ^ 2 * w k) / Z -
        ((∑ k ∈ Finset.range (N + 2), (k : ℝ) * w k) / Z) ^ 2 ≤
      1 / (2 * (1 - Real.exp (-(a * p) / 2))) := by
  intro w Z
  have hw_pos : ∀ k, 0 < w k := fun k ↦ cellWeight_pos hv x k
  have hZ_pos : 0 < Z := Finset.sum_pos (fun k _ ↦ hw_pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  let Q : ℕ → ℝ := fun k ↦ w k / Z
  have hQ_pos : ∀ k, 0 < Q k := fun k ↦ div_pos (hw_pos k) hZ_pos
  have hQ_sum : ∑ k ∈ Finset.range (N + 2), Q k = 1 := by
    simp only [Q, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  let m := ∑ k ∈ Finset.range (N + 2), (k : ℝ) * Q k
  let Var := ∑ k ∈ Finset.range (N + 2), ((k : ℝ) - m) ^ 2 * Q k
  have hVar_eq : Var = (∑ k ∈ Finset.range (N + 2), (k : ℝ) ^ 2 * w k) / Z -
      ((∑ k ∈ Finset.range (N + 2), (k : ℝ) * w k) / Z) ^ 2 := by
    have hsplit : Var = (∑ k ∈ Finset.range (N + 2), (k : ℝ) ^ 2 * Q k) -
        2 * m * (∑ k ∈ Finset.range (N + 2), (k : ℝ) * Q k) +
        m ^ 2 * (∑ k ∈ Finset.range (N + 2), Q k) := by
      simp only [Var, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hQ_sum, mul_one]
    have hm_eq : m = (∑ k ∈ Finset.range (N + 2), (k : ℝ) * w k) / Z := by
      simp only [m, Q, mul_div_assoc', ← Finset.sum_div]
    have hk2 : ∑ k ∈ Finset.range (N + 2), (k : ℝ) ^ 2 * Q k =
        (∑ k ∈ Finset.range (N + 2), (k : ℝ) ^ 2 * w k) / Z := by
      simp only [Q, mul_div_assoc', ← Finset.sum_div]
    rw [show ∑ k ∈ Finset.range (N + 2), (k : ℝ) * Q k = m from rfl, hk2, hm_eq]; ring
  rw [← hVar_eq]
  have hVar_nonneg : 0 ≤ Var :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hQ_pos k).le
  obtain ⟨hVar_sumT, hboch2⟩ := bochner_var_telescoping N Q hQ_pos hQ_sum
  let T : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Ico (n + 1) (N + 2), Q k * ((k : ℝ) - m)
  let we : ℕ → ℝ := fun n ↦ Real.sqrt (Q n * Q (n + 1))
  let d : ℕ → ℝ := fun n ↦ T n / we n
  have hwe_pos : ∀ n, 0 < we n := fun n ↦ Real.sqrt_pos.mpr (mul_pos (hQ_pos n) (hQ_pos (n + 1)))
  have hTd : ∀ n, T n = we n * d n := fun n ↦ by simp only [d, mul_div_cancel₀ _ (hwe_pos n).ne']
  have hT0 : T 0 ^ 2 / Q 0 = Q 1 * d 0 ^ 2 := by
    rw [hTd 0, mul_pow, Real.sq_sqrt (mul_pos (hQ_pos 0) (hQ_pos 1)).le]
    field_simp [(hQ_pos 0).ne']
  have hTN : T N ^ 2 / Q (N + 1) = Q N * d N ^ 2 := by
    rw [hTd N, mul_pow, Real.sq_sqrt (mul_pos (hQ_pos N) (hQ_pos (N + 1))).le]
    field_simp [(hQ_pos (N + 1)).ne']
  have hmid : ∀ n, (T n - T (n + 1)) ^ 2 / Q (n + 1) =
      Real.sqrt (Q n * Q (n + 2)) * (d (n + 1) - d n) ^ 2 +
        (Q n - Real.sqrt (Q n * Q (n + 2))) * d n ^ 2 +
        (Q (n + 2) - Real.sqrt (Q n * Q (n + 2))) * d (n + 1) ^ 2 := fun n ↦ by
    rw [hTd n, hTd (n + 1)]
    have hwe01 : we n * we (n + 1) = Q (n + 1) * Real.sqrt (Q n * Q (n + 2)) := by
      simp only [we, ← Real.sqrt_mul (mul_pos (hQ_pos n) (hQ_pos (n + 1))).le]
      rw [show Q n * Q (n + 1) * (Q (n + 1) * Q (n + 2)) =
        Q (n + 1) ^ 2 * (Q n * Q (n + 2)) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (hQ_pos (n + 1)).le]
    have hexp : (we n * d n - we (n + 1) * d (n + 1)) ^ 2 =
        we n ^ 2 * d n ^ 2 - 2 * (we n * we (n + 1)) * (d n * d (n + 1)) +
          we (n + 1) ^ 2 * d (n + 1) ^ 2 := by ring
    rw [hexp, Real.sq_sqrt (mul_pos (hQ_pos n) (hQ_pos (n + 1))).le,
      Real.sq_sqrt (mul_pos (hQ_pos (n + 1)) (hQ_pos (n + 2))).le, hwe01]
    field_simp [(hQ_pos (n + 1)).ne']; ring
  have hstep : ∀ k, Q (k + 2) / Q (k + 1) ≤ Real.exp (-(a * p)) * (Q (k + 1) / Q k) := fun k ↦ by
    have hrat : ∀ j, Q (j + 1) / Q j = w (j + 1) / w j := fun j ↦ by
      simp only [Q]; field_simp [hZ_pos.ne']
    rw [hrat (k + 1), hrat k, cellWeight_succ_div_cellWeight hv, cellWeight_succ_div_cellWeight hv,
      show Real.exp (x - a * p * (((k + 1 : ℕ) : ℝ) + 1 / 2)) =
        Real.exp (-(a * p)) * Real.exp (x - a * p * ((k : ℝ) + 1 / 2)) by
        rw [← Real.exp_add]; congr 1; push_cast; ring]
    have hk1 : v / ((k + 1 : ℕ) + 1 : ℝ) ≤ v / ((k : ℝ) + 1) := by
      gcongr; exact_mod_cast (by omega : k ≤ k + 1)
    calc v / ((k + 1 : ℕ) + 1 : ℝ) *
          (Real.exp (-(a * p)) * Real.exp (x - a * p * ((k : ℝ) + 1 / 2)))
        ≤ v / ((k : ℝ) + 1) * (Real.exp (-(a * p)) * Real.exp (x - a * p * ((k : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ = _ := by ring
  have hboch_ge : 2 * (1 - Real.exp (-(a * p) / 2)) *
      ∑ n ∈ Finset.range (N + 1), we n * d n ^ 2 ≤ Var := by
    have hnonneg_grad : 0 ≤ ∑ n ∈ Finset.range N,
        Real.sqrt (Q n * Q (n + 2)) * (d (n + 1) - d n) ^ 2 :=
      Finset.sum_nonneg fun n _ ↦ by positivity
    have hshift1 : ∑ n ∈ Finset.range N, (Q n - Real.sqrt (Q n * Q (n + 2))) * d n ^ 2 =
        ∑ n ∈ Finset.range (N + 1),
          (if n < N then Q n - Real.sqrt (Q n * Q (n + 2)) else 0) * d n ^ 2 := by
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl N), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left (Finset.mem_range.mp hn)]
    have hshift2 : ∑ n ∈ Finset.range N,
          (Q (n + 2) - Real.sqrt (Q n * Q (n + 2))) * d (n + 1) ^ 2 =
        ∑ n ∈ Finset.range (N + 1),
          (if 0 < n then Q (n + 1) - Real.sqrt (Q (n - 1) * Q (n + 1)) else 0) * d n ^ 2 := by
      rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [ite_eq_left (Nat.succ_pos n), Nat.succ_sub_one]
    have hbd1 : Q 1 * d 0 ^ 2 =
        ∑ n ∈ Finset.range (N + 1), (if n = 0 then Q 1 else 0) * d n ^ 2 := by
      rw [Finset.sum_range_succ', ite_eq_left rfl]
      rw [Finset.sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right (Nat.succ_ne_zero x), zero_mul], zero_add]
    have hbd2 : Q N * d N ^ 2 =
        ∑ n ∈ Finset.range (N + 1), (if n = N then Q N else 0) * d n ^ 2 := by
      rw [Finset.sum_range_succ, ite_eq_left rfl]
      rw [Finset.sum_eq_zero fun x hx ↦ by rw [ite_eq_right (Finset.mem_range.mp hx).ne, zero_mul],
        zero_add]
    have hcoeff : ∑ n ∈ Finset.range (N + 1), 2 * (1 - Real.exp (-(a * p) / 2)) * (we n * d n ^ 2) ≤
        ∑ n ∈ Finset.range (N + 1),
          ((if n = 0 then Q 1 else 0) + (if n = N then Q N else 0) +
            (if n < N then Q n - Real.sqrt (Q n * Q (n + 2)) else 0) +
            (if 0 < n then Q (n + 1) - Real.sqrt (Q (n - 1) * Q (n + 1)) else 0)) * d n ^ 2 :=
      Finset.sum_le_sum fun n hn ↦ by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (bochner_edge_coeff_ge (mul_pos ha hp) hQ_pos hstep N n
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) (sq_nonneg (d n))
    rw [← Finset.mul_sum] at hcoeff
    have hsum_all : Var = (∑ n ∈ Finset.range N,
          Real.sqrt (Q n * Q (n + 2)) * (d (n + 1) - d n) ^ 2) +
        ∑ n ∈ Finset.range (N + 1),
          ((if n = 0 then Q 1 else 0) + (if n = N then Q N else 0) +
            (if n < N then Q n - Real.sqrt (Q n * Q (n + 2)) else 0) +
            (if 0 < n then Q (n + 1) - Real.sqrt (Q (n - 1) * Q (n + 1)) else 0)) * d n ^ 2 := by
      rw [show Var = T 0 ^ 2 / Q 0 + (∑ n ∈ Finset.range N, (T n - T (n + 1)) ^ 2 / Q (n + 1)) +
        T N ^ 2 / Q (N + 1) from hboch2, hT0, hTN]
      simp_rw [hmid, Finset.sum_add_distrib]
      rw [hshift1, hshift2, hbd1, hbd2]; simp only [add_mul, Finset.sum_add_distrib]; ring
    linarith
  have hwe_sum_le : ∑ n ∈ Finset.range (N + 1), we n ≤ 1 := by
    have hpt : ∀ n, we n ≤ (Q n + Q (n + 1)) / 2 := fun n ↦ by
      have hsq : 0 ≤ (Real.sqrt (Q n) - Real.sqrt (Q (n + 1))) ^ 2 := sq_nonneg _
      have hw : we n = Real.sqrt (Q n) * Real.sqrt (Q (n + 1)) :=
        Real.sqrt_mul (hQ_pos n).le _
      rw [hw] at *; nlinarith [Real.sq_sqrt (hQ_pos n).le, Real.sq_sqrt (hQ_pos (n + 1)).le]
    calc ∑ n ∈ Finset.range (N + 1), we n
        ≤ ∑ n ∈ Finset.range (N + 1), (Q n + Q (n + 1)) / 2 := Finset.sum_le_sum fun n _ ↦ hpt n
      _ = ((∑ n ∈ Finset.range (N + 1), Q n) + (∑ n ∈ Finset.range (N + 1), Q (n + 1))) / 2 := by
          simp only [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 + 1) / 2 := by
          have hs1 : ∑ n ∈ Finset.range (N + 1), Q n ≤ 1 := by
            rw [← hQ_sum, Finset.sum_range_succ (f := Q) (N + 1)]; linarith [hQ_pos (N + 1)]
          have hs2 : ∑ n ∈ Finset.range (N + 1), Q (n + 1) ≤ 1 := by
            rw [← hQ_sum, Finset.sum_range_succ' Q (N + 1)]; linarith [hQ_pos 0]
          linarith
      _ = 1 := by norm_num
  have hcs : Var ^ 2 ≤ (∑ n ∈ Finset.range (N + 1), we n) *
      (∑ n ∈ Finset.range (N + 1), we n * d n ^ 2) := by
    have hsq_eq : Var =
        ∑ n ∈ Finset.range (N + 1), Real.sqrt (we n) * (Real.sqrt (we n) * d n) := by
      rw [show Var = ∑ n ∈ Finset.range (N + 1), T n from hVar_sumT]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [hTd n, ← mul_assoc, Real.mul_self_sqrt (hwe_pos n).le]
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1))
      (fun n ↦ Real.sqrt (we n)) (fun n ↦ Real.sqrt (we n) * d n)
    rw [← hsq_eq] at hcs0
    exact hcs0.trans_eq (congr_arg₂ (· * ·)
      (Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (hwe_pos n).le)
      (Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow, Real.sq_sqrt (hwe_pos n).le]))
  have hden_pos : 0 < 2 * (1 - Real.exp (-(a * p) / 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos ha hp] : -(a * p) / 2 < 0)]
  have hvar2 : Var ^ 2 ≤ Var / (2 * (1 - Real.exp (-(a * p) / 2))) := by
    have hsum_d_nonneg : 0 ≤ ∑ n ∈ Finset.range (N + 1), we n * d n ^ 2 :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (hwe_pos n).le (sq_nonneg (d n))
    have h1 : (∑ n ∈ Finset.range (N + 1), we n) *
        (∑ n ∈ Finset.range (N + 1), we n * d n ^ 2) ≤
        1 * ∑ n ∈ Finset.range (N + 1), we n * d n ^ 2 :=
      mul_le_mul_of_nonneg_right hwe_sum_le hsum_d_nonneg
    have h2 : ∑ n ∈ Finset.range (N + 1), we n * d n ^ 2 ≤
        Var / (2 * (1 - Real.exp (-(a * p) / 2))) := (le_div_iff₀' hden_pos).mpr hboch_ge
    linarith [hcs.trans h1]
  rcases eq_or_lt_of_le hVar_nonneg with h0 | hpos
  · rw [← h0]; exact div_nonneg zero_le_one hden_pos.le
  · exact le_of_mul_le_mul_left (by nlinarith [show Var / (2 * (1 - Real.exp (-(a * p) / 2))) =
      Var * (1 / (2 * (1 - Real.exp (-(a * p) / 2)))) by ring]) hpos

/-- Discrete Bochner log-concave variance bound: `φ₂(x, p) ≤ 1 / (2 * (1 - exp (-a*p/2)))`. -/
theorem phi₂_le_inv_two_one_sub_exp {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (x : ℝ) :
    phi₂ a v x p ≤ 1 / (2 * (1 - Real.exp (-(a * p) / 2))) := by
  have hap := (mul_pos ha hp).le
  have hshift := Filter.tendsto_add_atTop_nat 2
  have ht0 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 2), cellWeight a v x p k) atTop
      (𝓝 (cellMomentSum 0 a v x p)) := by
    rw [show cellMomentSum 0 a v x p = ∑' n : ℕ, cellWeight a v x p n from
      tsum_congr fun n ↦ by simp [cellWeight]]
    have hsum0 : Summable (cellWeight a v x p) :=
      (summable_cellMomentSum 0 hap x (v := v)).congr fun k ↦ by simp [cellWeight]
    exact hsum0.tendsto_sum_tsum_nat.comp hshift
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 2), (k : ℝ) * cellWeight a v x p k)
      atTop (𝓝 (cellMomentSum 1 a v x p)) := by
    rw [show cellMomentSum 1 a v x p = ∑' n : ℕ, (n : ℝ) * cellWeight a v x p n from
      tsum_congr fun n ↦ by simp [cellWeight]; ring]
    have hsum1 : Summable fun k : ℕ ↦ (k : ℝ) * cellWeight a v x p k :=
      (summable_cellMomentSum 1 hap x (v := v)).congr fun k ↦ by simp [cellWeight]; ring
    exact hsum1.tendsto_sum_tsum_nat.comp hshift
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 2), (k : ℝ) ^ 2 * cellWeight a v x p k)
      atTop (𝓝 (cellMomentSum 2 a v x p)) := by
    rw [show cellMomentSum 2 a v x p = ∑' n : ℕ, (n : ℝ) ^ 2 * cellWeight a v x p n from
      tsum_congr fun n ↦ by simp [cellWeight]; ring]
    have hsum2 : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * cellWeight a v x p k :=
      (summable_cellMomentSum 2 hap x (v := v)).congr fun k ↦ by simp [cellWeight]; ring
    exact hsum2.tendsto_sum_tsum_nat.comp hshift
  have hZne := (lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv.le hap x)).ne'
  have htvar : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range (N + 2), (k : ℝ) ^ 2 * cellWeight a v x p k) /
          (∑ k ∈ Finset.range (N + 2), cellWeight a v x p k) -
        ((∑ k ∈ Finset.range (N + 2), (k : ℝ) * cellWeight a v x p k) /
          (∑ k ∈ Finset.range (N + 2), cellWeight a v x p k)) ^ 2)
      atTop (𝓝 (phi₂ a v x p)) :=
    (ht2.div ht0 hZne).sub ((ht1.div ht0 hZne).pow 2)
  exact le_of_tendsto htvar (Filter.Eventually.of_forall fun N ↦ bochner_truncation_le ha hv hp x N)

/-- Linearized Bochner variance bound: `φ₂(x, p) ≤ 1 / (a * p) + 1 / 2`. -/
theorem phi₂_le_inv_add_half {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (x : ℝ) :
    phi₂ a v x p ≤ 1 / (a * p) + 1 / 2 := by
  have hbase := phi₂_le_inv_two_one_sub_exp ha hv hp x
  let t : ℝ := a * p / 2
  have ht : 0 < t := by positivity
  have hmul_exp : (1 + t) * Real.exp (-t) ≤ 1 := by
    simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp t] : 1 + t ≤ Real.exp t) (Real.exp_pos (-t)).le
  have hden1 : 0 < 2 * (1 - Real.exp (-t)) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]
  have hineq : 1 / (2 * (1 - Real.exp (-t))) ≤ 1 / (2 * t) + 1 / 2 := by
    rw [show 1 / (2 * t) + 1 / 2 = (1 + t) / (2 * t) by field_simp [ht.ne'],
      div_le_div_iff₀ hden1 (by positivity)]
    nlinarith
  have hrewrite : 1 / (a * p) + 1 / 2 = 1 / (2 * t) + 1 / 2 := by simp only [t]; ring
  have hrewrite2 : 1 / (2 * (1 - Real.exp (-(a * p) / 2))) = 1 / (2 * (1 - Real.exp (-t))) := by
    simp only [t, neg_div]
  linarith [hbase, hineq]

end Papers.arxiv_1610_01845
