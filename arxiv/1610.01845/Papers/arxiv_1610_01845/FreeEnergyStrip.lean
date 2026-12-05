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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Complex Strip Zero-Freeness and Holomorphic Continuation (`arXiv:1610.01845v4`)

Formalization of the uniform zero-free and positive-real-part complex strip theorem for the
single-cell partition sum `cellMomentSumC` and complex variance `phi₂C` for Yu. V. Kozitsky,
M. P. Kozlovskii, and O. A. Dobush, *A phase transition in a Curie-Weiss system with binary
interactions* (`arXiv:1610.01845v4`).

## Main declarations

- `Papers.arxiv_1610_01845.exists_pos_strip_cellMomentSumC_ne_zero_and_re_phi₂C_pos`:
  uniform complex strip `{z : ℂ | |z.im| < δ}` on which `cellMomentSumC 0 a v z p ≠ 0`,
  `phi₁C` and `phi₂C` are holomorphic, and `0 < (phi₂C a v z p).re`.

## Source correspondence

- `Dobush_cor.tex` (§2.3):
  - Analytic continuation and complex strip (lines 539–549, Propositions 2.1 and 2.2):
    `exists_pos_strip_cellMomentSumC_ne_zero_and_re_phi₂C_pos`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Nat

namespace Papers.arxiv_1610_01845

/-! ### 1. Local cell-weight helpers and quadratic tail decay -/

private noncomputable def stripTerm (a v x p : ℝ) (n : ℕ) : ℝ :=
  v ^ n / (n.factorial : ℝ) * Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)

private lemma stripTerm_pos {a v p : ℝ} (hv : 0 < v) (x : ℝ) (n : ℕ) :
    0 < stripTerm a v x p n := by simp only [stripTerm]; positivity

private lemma summable_stripTerm {a v p : ℝ} (hap : 0 ≤ a * p) (x : ℝ) :
    Summable (stripTerm a v x p) :=
  (summable_cellMomentSum 0 hap x (v := v)).congr fun n ↦ by simp [stripTerm]

private lemma cellMomentSum_zero_eq_tsum_stripTerm (a v x p : ℝ) :
    cellMomentSum 0 a v x p = ∑' n : ℕ, stripTerm a v x p n := by
  rw [cellMomentSum_def]
  exact tsum_congr fun n ↦ by simp [stripTerm]

private lemma cellMomentSum_one_eq_tsum_stripTerm (a v x p : ℝ) :
    cellMomentSum 1 a v x p = ∑' n : ℕ, (n : ℝ) * stripTerm a v x p n := by
  rw [cellMomentSum_def]
  exact tsum_congr fun n ↦ by simp [stripTerm]; ring

private lemma cellMomentSum_two_eq_tsum_stripTerm (a v x p : ℝ) :
    cellMomentSum 2 a v x p = ∑' n : ℕ, (n : ℝ) ^ 2 * stripTerm a v x p n := by
  rw [cellMomentSum_def]
  exact tsum_congr fun n ↦ by simp [stripTerm]; ring

private lemma summable_stripDoubleTerm {a v p : ℝ} (hap : 0 ≤ a * p) (x : ℝ) :
    Summable fun q : ℕ × ℕ ↦
      v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
        Real.exp (x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2)) := by
  have hw0 : Summable fun n : ℕ ↦ ‖stripTerm a v x p n‖ :=
    (summable_stripTerm hap x).abs
  have hw1 : Summable fun n : ℕ ↦ ‖(n : ℝ) * stripTerm a v x p n‖ :=
    (summable_cellMomentSum 1 (v := v) hap x).abs.congr fun n ↦ by
      simp only [stripTerm, Real.norm_eq_abs]; ring_nf
  have hw2 : Summable fun n : ℕ ↦ ‖(n : ℝ) ^ 2 * stripTerm a v x p n‖ :=
    (summable_cellMomentSum 2 (v := v) hap x).abs.congr fun n ↦ by
      simp only [stripTerm, Real.norm_eq_abs]; ring_nf
  refine (((summable_mul_of_summable_norm hw2 hw0).add
    (summable_mul_of_summable_norm hw0 hw2)).sub
    ((summable_mul_of_summable_norm hw1 hw1).mul_left 2)).congr fun q ↦ ?_
  have harg : x * ((q.1 : ℝ) + q.2) - a * p / 2 * ((q.1 : ℝ) ^ 2 + q.2 ^ 2) =
      (x * q.1 - a * p / 2 * (q.1 : ℝ) ^ 2) + (x * q.2 - a * p / 2 * (q.2 : ℝ) ^ 2) := by ring
  simp only [stripTerm, pow_add]
  rw [harg, Real.exp_add]
  ring

private lemma stripTerm_succ_div_stripTerm {v : ℝ} (hv : 0 < v) (a x p : ℝ) (n : ℕ) :
    stripTerm a v x p (n + 1) / stripTerm a v x p n =
      v / (n + 1 : ℝ) * Real.exp (x - (a * p) * ((n : ℝ) + 1 / 2)) := by
  have hn_pos : (n.factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (x * ((n + 1 : ℕ) : ℝ) - (a * p / 2) * ((n + 1 : ℕ) : ℝ) ^ 2) /
      Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) =
      Real.exp (x - (a * p) * ((n : ℝ) + 1 / 2)) := by
    rw [← Real.exp_sub]; congr 1; push_cast; ring
  simp only [stripTerm]
  rw [← div_mul_div_comm, ← Nat.cast_succ, hexp, pow_succ, Nat.factorial_succ]
  push_cast; field_simp [hn_pos, hv.ne']

private lemma exists_mode_stripTerm {a v p : ℝ} (hv : 0 < v) (hap : 0 ≤ a * p) (x : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, stripTerm a v x p n ≤ stripTerm a v x p n₀ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (summable_stripTerm hap x (v := v)).tendsto_atTop_zero
    1 zero_lt_one
  obtain ⟨n₀, _, hn₀⟩ := Finset.exists_max_image (Finset.range (N + 1)) (stripTerm a v x p)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨n₀, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact hn₀ n (Finset.mem_range.mpr hn)
  · have hlt : stripTerm a v x p n < 1 := by
      simpa [Real.dist_eq, abs_of_nonneg (stripTerm_pos hv x n).le] using hN n (by omega)
    exact hlt.le.trans (by simpa [stripTerm] using hn₀ 0 (Finset.mem_range.mpr (Nat.succ_pos N)))

private lemma stripTerm_add_le_mode {a v p : ℝ} (hv : 0 < v) (x : ℝ) {n₀ : ℕ}
    (hmode : ∀ n, stripTerm a v x p n ≤ stripTerm a v x p n₀) (m : ℕ) :
    stripTerm a v x p (n₀ + m) ≤
      stripTerm a v x p n₀ * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdiv : stripTerm a v x p (n₀ + m + 1) / stripTerm a v x p (n₀ + m) =
        (stripTerm a v x p (n₀ + 1) / stripTerm a v x p n₀) *
          ((n₀ + 1 : ℝ) / ((n₀ + m + 1 : ℕ) : ℝ)) * Real.exp (-(a * p) * (m : ℝ)) := by
      rw [stripTerm_succ_div_stripTerm hv, stripTerm_succ_div_stripTerm hv]
      have hexp : Real.exp (x - a * p * (((n₀ + m : ℕ) : ℝ) + 1 / 2)) =
          Real.exp (x - a * p * ((n₀ : ℝ) + 1 / 2)) * Real.exp (-(a * p) * (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      push_cast at hexp ⊢; rw [hexp]
      field_simp [hv.ne', show (n₀ + 1 : ℝ) ≠ 0 by positivity,
        show (n₀ + (m : ℝ) + 1) ≠ 0 by positivity]
    have h1 := (div_le_one (stripTerm_pos hv x n₀)).mpr (hmode (n₀ + 1))
    have h2 : (n₀ + 1 : ℝ) / ((n₀ + m + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : n₀ + 1 ≤ n₀ + m + 1))
    have h12 : (stripTerm a v x p (n₀ + 1) / stripTerm a v x p n₀) *
        ((n₀ + 1 : ℝ) / ((n₀ + m + 1 : ℕ) : ℝ)) ≤ 1 := by
      calc _ ≤ 1 * ((n₀ + 1 : ℝ) / ((n₀ + m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 1 := by linarith
    have hle : stripTerm a v x p (n₀ + m + 1) / stripTerm a v x p (n₀ + m) ≤
        Real.exp (-(a * p) * (m : ℝ)) := by
      rw [hdiv]
      exact (mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq (one_mul _)
    have hstep := (div_le_iff₀ (stripTerm_pos hv x (n₀ + m))).mp hle
    calc stripTerm a v x p (n₀ + (m + 1)) = stripTerm a v x p (n₀ + m + 1) := by ring_nf
      _ ≤ stripTerm a v x p (n₀ + m) * Real.exp (-(a * p) * (m : ℝ)) := by linarith [hstep]
      _ ≤ (stripTerm a v x p n₀ * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) *
            Real.exp (-(a * p) * (m : ℝ)) := by gcongr
      _ = stripTerm a v x p n₀ *
            Real.exp (-(a * p / 2) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

private lemma stripTerm_sub_le_mode {a v p : ℝ} (hv : 0 < v) (x : ℝ) {n₀ : ℕ}
    (hmode : ∀ n, stripTerm a v x p n ≤ stripTerm a v x p n₀) {m : ℕ} (hm : m ≤ n₀) :
    stripTerm a v x p (n₀ - m) ≤
      stripTerm a v x p n₀ * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have hk_sub : n₀ - (m + 1) = k := by omega
    have hsucc_sub : n₀ - m = k + 1 := by omega
    have hn1 : 1 ≤ n₀ := by omega
    have hn_id : stripTerm a v x p (n₀ - 1) / stripTerm a v x p n₀ =
        (stripTerm a v x p (n₀ - 1 + 1) / stripTerm a v x p (n₀ - 1))⁻¹ := by
      rw [Nat.sub_add_cancel hn1, inv_div]
    have hdiv : stripTerm a v x p k / stripTerm a v x p (k + 1) =
        (stripTerm a v x p (n₀ - 1) / stripTerm a v x p n₀) * ((k + 1 : ℝ) / (n₀ : ℝ)) *
          Real.exp (-(a * p) * (m : ℝ)) := by
      rw [← inv_div (stripTerm a v x p (k + 1)), hn_id,
        stripTerm_succ_div_stripTerm hv, stripTerm_succ_div_stripTerm hv,
        mul_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg]
      have hexp : Real.exp (-(x - a * p * ((k : ℝ) + 1 / 2))) =
          Real.exp (-(x - a * p * (((n₀ - 1 : ℕ) : ℝ) + 1 / 2))) *
            Real.exp (-(a * p) * (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1
        rw [show ((n₀ - 1 : ℕ) : ℝ) = (k : ℝ) + (m : ℝ) by
          exact_mod_cast (by omega : n₀ - 1 = k + m)]
        ring
      rw [hexp, inv_div, inv_div,
        ← (by exact_mod_cast (by omega : n₀ = (n₀ - 1) + 1) :
          (n₀ : ℝ) = ((n₀ - 1 : ℕ) : ℝ) + 1)]
      field_simp [hv.ne', show (n₀ : ℝ) ≠ 0 by positivity, show (k + 1 : ℝ) ≠ 0 by positivity]
    have h1 := (div_le_one (stripTerm_pos hv x n₀)).mpr (hmode (n₀ - 1))
    have h2 : (k + 1 : ℝ) / (n₀ : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : k + 1 ≤ n₀))
    have h12 : (stripTerm a v x p (n₀ - 1) / stripTerm a v x p n₀) *
        ((k + 1 : ℝ) / (n₀ : ℝ)) ≤ 1 := by
      calc _ ≤ 1 * ((k + 1 : ℝ) / (n₀ : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 1 := by linarith
    have hle : stripTerm a v x p k / stripTerm a v x p (k + 1) ≤ Real.exp (-(a * p) * (m : ℝ)) := by
      rw [hdiv]
      exact (mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq (one_mul _)
    have hstep := (div_le_iff₀ (stripTerm_pos hv x (k + 1))).mp hle
    rw [hk_sub]
    calc stripTerm a v x p k ≤ stripTerm a v x p (k + 1) * Real.exp (-(a * p) * (m : ℝ)) := by
          linarith [hstep]
      _ = stripTerm a v x p (n₀ - m) * Real.exp (-(a * p) * (m : ℝ)) := by rw [hsucc_sub]
      _ ≤ (stripTerm a v x p n₀ * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) *
            Real.exp (-(a * p) * (m : ℝ)) := by gcongr; exact ih (Nat.le_of_succ_le hm)
      _ = stripTerm a v x p n₀ *
            Real.exp (-(a * p / 2) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

private lemma summable_quadDecay (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℕ ↦ (m : ℝ) ^ k * Real.exp (-(c / 2) * (m : ℝ) * ((m : ℝ) - 1)) := by
  have hnorm : ‖Real.exp (-(c / 2))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  refine .of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one k hnorm).mul_left (Real.exp (c / 2)))
  have hexp : Real.exp (c / 2) * ((m : ℝ) ^ k * (Real.exp (-(c / 2))) ^ m) =
      (m : ℝ) ^ k * Real.exp (-(c / 2) * ((m : ℝ) - 1)) := by
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hexp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rcases m with _ | m
  · simp; linarith
  · have h1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by simp
    have h2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hmul : ((m + 1 : ℕ) : ℝ) - 1 ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) :=
      le_mul_of_one_le_left h1 h2
    nlinarith

private lemma summable_factorial_sq : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 / (n.factorial : ℝ) := by
  have h : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 : ℝ) ^ n / (n.factorial : ℝ) *
      Real.exp (0 * n) := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Real.exp 1)).mul_left 2)
    have h1 : (n : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ Real.exp (n : ℝ) :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) 3)
    rw [div_le_iff₀ (by positivity), show Real.exp (n : ℝ) = (Real.exp 1) ^ n by
      rw [← Real.exp_nat_mul, mul_one]] at h1
    simp only [one_pow, mul_one, zero_mul, Real.exp_zero, Nat.factorial_two, Nat.cast_ofNat] at h1 ⊢
    calc (n : ℝ) ^ 2 / (n.factorial : ℝ) ≤ ((Real.exp 1) ^ n * 2) / (n.factorial : ℝ) := by gcongr
      _ = 2 * ((Real.exp 1) ^ n / (n.factorial : ℝ)) := by ring
  simpa using h

/-! ### 2. Centered complex moments and uniform zero-free strip -/

private noncomputable def centeredMomentC (k : ℕ) (a v x θ p : ℝ) (n₀ : ℕ) : ℂ :=
  ∑' n : ℕ, ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
    Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I)

private lemma summable_centeredMomentC (k : ℕ) {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p)
    (x θ : ℝ) (n₀ : ℕ) : Summable fun n : ℕ ↦ ((n : ℂ) - n₀) ^ k *
      (stripTerm a v x p n : ℂ) * Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I) := by
  have hk := (summable_cellMomentSum k (v := v) hap x).mul_left ((2 : ℝ) ^ k)
  have h0 := ((summable_cellMomentSum 0 (v := v) hap x).mul_left ((n₀ : ℝ) ^ k)).mul_left
    ((2 : ℝ) ^ k)
  refine .of_norm_bounded (hk.add h0) fun n ↦ ?_
  have hexp1 : ‖Complex.exp ((((n : ℝ) - n₀ : ℝ) * θ : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hsub : ‖(n : ℂ) - n₀‖ ≤ (n : ℝ) + n₀ := (norm_sub_le _ _).trans_eq (by simp)
  have hpow : ((n : ℝ) + n₀) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + (n₀ : ℝ) ^ k) := by
    have hle : (n : ℝ) + n₀ ≤ 2 * max (n : ℝ) n₀ := by
      linarith [le_max_left (n : ℝ) n₀, le_max_right (n : ℝ) n₀]
    calc ((n : ℝ) + n₀) ^ k ≤ (2 * max (n : ℝ) n₀) ^ k :=
          pow_le_pow_left₀ (by positivity) hle k
      _ = (2 : ℝ) ^ k * (max (n : ℝ) n₀) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + (n₀ : ℝ) ^ k) := by
          gcongr; rcases le_total (n : ℝ) n₀ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k]
          · rw [max_eq_left h]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n₀) k]
  have hw : 0 ≤ stripTerm a v x p n := by simp only [stripTerm]; positivity
  have hnorm_term : ‖((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
      Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I)‖ =
      ‖(n : ℂ) - n₀‖ ^ k * stripTerm a v x p n := by
    rw [norm_mul, norm_mul, norm_pow, show (((n : ℝ) - n₀ : ℝ) * θ : ℂ) * Complex.I =
      ((((n : ℝ) - n₀ : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      hexp1, mul_one, Complex.norm_real, Real.norm_of_nonneg hw]
  rw [hnorm_term]
  calc ‖(n : ℂ) - n₀‖ ^ k * stripTerm a v x p n
      ≤ ((n : ℝ) + n₀) ^ k * stripTerm a v x p n := by gcongr
    _ ≤ ((2 : ℝ) ^ k * ((n : ℝ) ^ k + (n₀ : ℝ) ^ k)) * stripTerm a v x p n := by gcongr
    _ = 2 ^ k * ((n : ℝ) ^ k * v ^ n / (n.factorial : ℝ) *
          Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)) +
        2 ^ k * ((n₀ : ℝ) ^ k * ((n : ℝ) ^ 0 * v ^ n / (n.factorial : ℝ) *
          Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2))) := by
        simp only [stripTerm, pow_zero, one_mul]; ring

private lemma cellMomentSumC_eq_exp_mul {a v p : ℝ} (hap : 0 ≤ a * p) (x θ : ℝ)
    (n₀ : ℕ) :
    (cellMomentSumC 0 a v (x + θ * Complex.I) p =
        Complex.exp ((n₀ : ℂ) * θ * Complex.I) * centeredMomentC 0 a v x θ p n₀) ∧
      (centeredMomentC 0 a v x θ p n₀ =
        Complex.exp (-(n₀ : ℂ) * θ * Complex.I) * cellMomentSumC 0 a v (x + θ * Complex.I) p) := by
  let z : ℂ := x + θ * Complex.I
  have hs := summable_cellMomentSumC 0 hap z (a := a) (v := v)
  have hterm : ∀ n : ℕ, Complex.exp (-(n₀ : ℂ) * θ * Complex.I) *
      ((n : ℂ) ^ 0 * (v : ℂ) ^ n / (n.factorial : ℂ) *
        Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2)) =
      ((n : ℂ) - n₀) ^ 0 * (stripTerm a v x p n : ℂ) *
        Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I) := fun n ↦ by
    have hexp : Complex.exp (-(n₀ : ℂ) * θ * Complex.I) *
        Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) =
        Complex.exp ((x * n - (a * p / 2) * (n : ℝ) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [z]; push_cast; ring
    simp only [pow_zero, one_mul, stripTerm]; rw [mul_left_comm, hexp]; push_cast; ring
  have h2 : centeredMomentC 0 a v x θ p n₀ =
      Complex.exp (-(n₀ : ℂ) * θ * Complex.I) * cellMomentSumC 0 a v (x + θ * Complex.I) p := by
    change centeredMomentC 0 a v x θ p n₀ = Complex.exp (-(n₀ : ℂ) * θ * Complex.I) *
      cellMomentSumC 0 a v z p
    rw [centeredMomentC, cellMomentSumC_def, ← hs.tsum_mul_left]
    exact tsum_congr fun n ↦ (hterm n).symm
  refine ⟨?_, h2⟩
  rw [h2, ← mul_assoc, ← Complex.exp_add]
  simp

private lemma phi₂C_eq_centeredMomentC {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (x θ : ℝ)
    (n₀ : ℕ) (hne : cellMomentSumC 0 a v (x + θ * Complex.I) p ≠ 0) :
    phi₂C a v (x + θ * Complex.I) p =
      centeredMomentC 2 a v x θ p n₀ / centeredMomentC 0 a v x θ p n₀ -
        (centeredMomentC 1 a v x θ p n₀ / centeredMomentC 0 a v x θ p n₀) ^ 2 := by
  let z : ℂ := x + θ * Complex.I
  let f : ℕ → ℂ := fun n ↦ (stripTerm a v x p n : ℂ) * Complex.exp ((n : ℂ) * θ * Complex.I)
  have hf_eq : ∀ (k : ℕ) (n : ℕ), (n : ℂ) ^ k * f n =
      (n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
        Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) := fun k n ↦ by
    have hexp : Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) =
        Complex.exp ((x * n - (a * p / 2) * (n : ℝ) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((n : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; simp only [z]; push_cast; ring
    simp only [f, stripTerm]; rw [hexp]; push_cast; ring
  have hs : ∀ k, Summable fun n : ℕ ↦ (n : ℂ) ^ k * f n := fun k ↦
    (summable_cellMomentSumC k hap z (a := a) (v := v)).congr fun n ↦ (hf_eq k n).symm
  have hK : ∀ k, cellMomentSumC k a v z p = ∑' n : ℕ, (n : ℂ) ^ k * f n := fun k ↦
    tsum_congr fun n ↦ (hf_eq k n).symm
  have hshift : ∀ k, centeredMomentC k a v x θ p n₀ = Complex.exp (-(n₀ : ℂ) * θ * Complex.I) *
      ∑' n : ℕ, ((n : ℂ) - n₀) ^ k * f n := fun k ↦ by
    have hsf : Summable fun n : ℕ ↦ ((n : ℂ) - n₀) ^ k * f n := by
      refine ((summable_centeredMomentC k hv hap x θ n₀).mul_left
        (Complex.exp ((n₀ : ℂ) * θ * Complex.I))).congr fun n ↦ ?_
      have hexp : Complex.exp ((n₀ : ℂ) * θ * Complex.I) *
          Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I) =
          Complex.exp ((n : ℂ) * θ * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hreord : Complex.exp ((n₀ : ℂ) * θ * Complex.I) * (((n : ℂ) - n₀) ^ k *
            (stripTerm a v x p n : ℂ) * Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I)) =
          ((n : ℂ) - n₀) ^ k * ((stripTerm a v x p n : ℂ) *
            (Complex.exp ((n₀ : ℂ) * θ * Complex.I) *
              Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I))) := by ring
      rw [hreord, hexp]
    rw [centeredMomentC, ← hsf.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp : Complex.exp (-(n₀ : ℂ) * θ * Complex.I) * Complex.exp ((n : ℂ) * θ * Complex.I) =
        Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hreord : ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
          Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I) =
        ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
          (Complex.exp (-(n₀ : ℂ) * θ * Complex.I) * Complex.exp ((n : ℂ) * θ * Complex.I)) := by
      rw [hexp]
    rw [hreord]; simp only [f]; ring
  have h0 : centeredMomentC 0 a v x θ p n₀ =
      Complex.exp (-(n₀ : ℂ) * θ * Complex.I) * cellMomentSumC 0 a v z p :=
    (cellMomentSumC_eq_exp_mul hap x θ n₀).2
  have h1 : centeredMomentC 1 a v x θ p n₀ = Complex.exp (-(n₀ : ℂ) * θ * Complex.I) *
      (cellMomentSumC 1 a v z p - n₀ * cellMomentSumC 0 a v z p) := by
    rw [hshift 1, hK 1, hK 0]
    have hcongr : (∑' n : ℕ, ((n : ℂ) - n₀) ^ 1 * f n) =
        ∑' n : ℕ, ((n : ℂ) ^ 1 * f n - (n₀ : ℂ) * ((n : ℂ) ^ 0 * f n)) :=
      tsum_congr fun n ↦ by simp; ring
    rw [hcongr, Summable.tsum_sub (hs 1) ((hs 0).mul_left _), tsum_mul_left]
  have h2 : centeredMomentC 2 a v x θ p n₀ = Complex.exp (-(n₀ : ℂ) * θ * Complex.I) *
      (cellMomentSumC 2 a v z p - 2 * n₀ * cellMomentSumC 1 a v z p +
        n₀ ^ 2 * cellMomentSumC 0 a v z p) := by
    rw [hshift 2, hK 2, hK 1, hK 0]
    have hcongr : (∑' n : ℕ, ((n : ℂ) - n₀) ^ 2 * f n) =
        ∑' n : ℕ, ((n : ℂ) ^ 2 * f n - (2 * (n₀ : ℂ)) * ((n : ℂ) ^ 1 * f n) +
          (n₀ : ℂ) ^ 2 * ((n : ℂ) ^ 0 * f n)) :=
      tsum_congr fun n ↦ by simp; ring
    rw [hcongr, Summable.tsum_add ((hs 2).sub ((hs 1).mul_left _)) ((hs 0).mul_left _),
      Summable.tsum_sub (hs 2) ((hs 1).mul_left _), tsum_mul_left, tsum_mul_left]
  change phi₂C a v z p = _
  rw [phi₂C_def, h0, h1, h2]
  have he : Complex.exp (-(n₀ : ℂ) * θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hne' : cellMomentSumC 0 a v z p ≠ 0 := hne
  field_simp [he, hne']
  ring

private lemma norm_tsum_le_two_mul_of_mode {F : ℕ → ℂ} {A : ℕ → ℝ} (hA : Summable A)
    (hA_nonneg : ∀ m, 0 ≤ A m) (n₀ : ℕ)
    (h_left : ∀ m < n₀, ‖F (n₀ - (m + 1))‖ ≤ A (m + 1))
    (h_right : ∀ m, ‖F (n₀ + m)‖ ≤ A m) : ‖∑' n, F n‖ ≤ 2 * ∑' m, A m := by
  have hsumN : Summable fun n : ℕ ↦ ‖F n‖ :=
    (summable_nat_add_iff n₀).mp (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simpa [add_comm] using h_right m) hA)
  calc ‖∑' n, F n‖ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hsumN
    _ = (∑ n ∈ Finset.range n₀, ‖F n‖) + ∑' m, ‖F (n₀ + m)‖ := by
        simpa [add_comm] using (hsumN.sum_add_tsum_nat_add n₀).symm
    _ = (∑ j ∈ Finset.range n₀, ‖F (n₀ - (j + 1))‖) + ∑' m, ‖F (n₀ + m)‖ := by
        congr 1; rw [← Finset.sum_range_reflect (fun n ↦ ‖F n‖) n₀]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < n₀ := Finset.mem_range.mp hj
        rw [Nat.sub_sub, add_comm 1 j]
    _ ≤ (∑ j ∈ Finset.range n₀, A (j + 1)) + ∑' m, A m :=
        add_le_add (Finset.sum_le_sum fun j hj ↦ h_left j (Finset.mem_range.mp hj))
          (Summable.tsum_le_tsum h_right
            (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_right hA) hA)
    _ ≤ (∑' m, A m) + ∑' m, A m := by
        gcongr
        have hsub : ∑ j ∈ Finset.range n₀, A (j + 1) ≤ ∑ m ∈ Finset.range (n₀ + 1), A m := by
          rw [Finset.sum_range_succ']; linarith [hA_nonneg 0]
        exact hsub.trans (hA.sum_le_tsum _ fun m _ ↦ hA_nonneg m)
    _ = 2 * ∑' m, A m := by ring

private lemma norm_centeredMoment_bound {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p)
    (x : ℝ) {n₀ : ℕ} (hmode : ∀ n, stripTerm a v x p n ≤ stripTerm a v x p n₀)
    (k : ℕ) {F : ℕ → ℂ} (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, ‖F n‖ ≤ C * |(n : ℝ) - n₀| ^ k * stripTerm a v x p n) :
    ‖∑' n : ℕ, F n‖ ≤
      C * (2 * ∑' m : ℕ, (m : ℝ) ^ k * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) *
        stripTerm a v x p n₀ := by
  have hg := (summable_quadDecay k (mul_pos ha hp)).mul_left (C * stripTerm a v x p n₀)
  have hle := norm_tsum_le_two_mul_of_mode hg
    (fun m ↦ mul_nonneg (mul_nonneg hC (stripTerm_pos hv x n₀).le) (by positivity)) n₀
    (fun m hm ↦ (hF _).trans (by
      have hcast : |((n₀ - (m + 1) : ℕ) : ℝ) - n₀| = ((m + 1 : ℕ) : ℝ) := by
        rw [abs_of_nonpos (by exact_mod_cast (by omega : ((n₀ - (m + 1) : ℕ) : ℤ) - n₀ ≤ 0)),
          Nat.cast_sub (by omega)]; ring
      rw [hcast]
      have := stripTerm_sub_le_mode hv x hmode (by omega : m + 1 ≤ n₀)
      calc C * ((m + 1 : ℕ) : ℝ) ^ k * stripTerm a v x p (n₀ - (m + 1))
          ≤ C * ((m + 1 : ℕ) : ℝ) ^ k * (stripTerm a v x p n₀ *
              Real.exp (-(a * p / 2) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) := by gcongr
        _ = _ := by ring))
    (fun m ↦ (hF _).trans (by
      have hcast : |((n₀ + m : ℕ) : ℝ) - n₀| = (m : ℝ) := by push_cast; simp
      rw [hcast]
      have := stripTerm_add_le_mode hv x hmode m
      calc C * (m : ℝ) ^ k * stripTerm a v x p (n₀ + m)
          ≤ C * (m : ℝ) ^ k * (stripTerm a v x p n₀ *
              Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) := by gcongr
        _ = _ := by ring))
  calc ‖∑' n : ℕ, F n‖
      ≤ 2 * ∑' m : ℕ, C * stripTerm a v x p n₀ *
          ((m : ℝ) ^ k * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) := hle
    _ = 2 * (C * stripTerm a v x p n₀ *
          ∑' m : ℕ, (m : ℝ) ^ k * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) := by
        rw [tsum_mul_left]
    _ = C * (2 * ∑' m : ℕ, (m : ℝ) ^ k * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) *
          stripTerm a v x p n₀ := by ring

private lemma norm_centeredMomentC_le (k : ℕ) {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p)
    (x θ : ℝ) {n₀ : ℕ} (hmode : ∀ n, stripTerm a v x p n ≤ stripTerm a v x p n₀) :
    ‖centeredMomentC k a v x θ p n₀‖ ≤
      (2 * ∑' m : ℕ, (m : ℝ) ^ k * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) *
        stripTerm a v x p n₀ := by
  have hbd := norm_centeredMoment_bound ha hv hp x hmode k 1 zero_le_one (F := fun n : ℕ ↦
    ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
      Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I)) (fun n ↦ by
    have hsub : ‖(n : ℂ) - n₀‖ = |(n : ℝ) - n₀| := by
      rw [show ((n : ℂ) - n₀) = (((n : ℝ) - n₀ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_pow, show (((n : ℝ) - n₀ : ℝ) * θ : ℂ) * Complex.I =
      ((((n : ℝ) - n₀ : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I, mul_one, hsub, Complex.norm_real,
      Real.norm_of_nonneg (stripTerm_pos hv x n).le, one_mul])
  simpa only [centeredMomentC, one_mul] using hbd

private lemma norm_centeredMomentC_sub_zero_le (k : ℕ) {a v p : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hp : 0 < p) (x θ : ℝ) {n₀ : ℕ} (hmode : ∀ n, stripTerm a v x p n ≤ stripTerm a v x p n₀) :
    ‖centeredMomentC k a v x θ p n₀ - centeredMomentC k a v x 0 p n₀‖ ≤
      (2 * ∑' m : ℕ, (m : ℝ) ^ (k + 1) * Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))) *
        stripTerm a v x p n₀ * |θ| := by
  have hap := (mul_pos ha hp).le
  rw [centeredMomentC, centeredMomentC,
    ← (summable_centeredMomentC k hv.le hap x θ n₀).tsum_sub
      (summable_centeredMomentC k hv.le hap x 0 n₀)]
  have hbd := norm_centeredMoment_bound ha hv hp x hmode (k + 1) |θ| (abs_nonneg θ)
    (F := fun n : ℕ ↦
      ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
        Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I) -
      ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
        Complex.exp (((n : ℝ) - n₀ : ℝ) * (0 : ℝ) * Complex.I))
    (fun n ↦ by
      have hfac : ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
            Complex.exp (((n : ℝ) - n₀ : ℝ) * θ * Complex.I) -
          ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
            Complex.exp (((n : ℝ) - n₀ : ℝ) * (0 : ℝ) * Complex.I) =
          ((n : ℂ) - n₀) ^ k * (stripTerm a v x p n : ℂ) *
            (Complex.exp (Complex.I * ((((n : ℝ) - n₀ : ℝ) * θ : ℝ) : ℂ)) - 1) := by
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        push_cast; simp only [mul_sub, sub_mul, mul_assoc]; ring_nf
      have hexp_le : ‖Complex.exp (Complex.I * ((((n : ℝ) - n₀ : ℝ) * θ : ℝ) : ℂ)) - 1‖ ≤
          |(n : ℝ) - n₀| * |θ| := by
        simpa [Real.norm_eq_abs, abs_mul] using
          (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ((n : ℝ) - n₀ : ℝ) * θ))
      have hsub : ‖(n : ℂ) - n₀‖ = |(n : ℝ) - n₀| := by
        rw [show ((n : ℂ) - n₀) = (((n : ℝ) - n₀ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
      have hkn : 0 ≤ |(n : ℝ) - n₀| ^ k * stripTerm a v x p n :=
        mul_nonneg (pow_nonneg (abs_nonneg _) k) (stripTerm_pos hv x n).le
      rw [hfac, norm_mul, norm_mul, norm_pow, hsub, Complex.norm_real,
        Real.norm_of_nonneg (stripTerm_pos hv x n).le]
      calc |(n : ℝ) - n₀| ^ k * stripTerm a v x p n *
            ‖Complex.exp (Complex.I * ((((n : ℝ) - n₀ : ℝ) * θ : ℝ) : ℂ)) - 1‖
          ≤ |(n : ℝ) - n₀| ^ k * stripTerm a v x p n * (|(n : ℝ) - n₀| * |θ|) :=
            mul_le_mul_of_nonneg_left hexp_le hkn
        _ = |θ| * |(n : ℝ) - n₀| ^ (k + 1) * stripTerm a v x p n := by rw [pow_succ]; ring)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hbd

private lemma exists_strip_zero_free {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    ∃ δ₁ > 0, ∀ x θ : ℝ, |θ| < δ₁ → ∀ {n₀ : ℕ},
      (∀ n, stripTerm a v x p n ≤ stripTerm a v x p n₀) →
      (3 / 4 : ℝ) * stripTerm a v x p n₀ ≤ (centeredMomentC 0 a v x θ p n₀).re := by
  let g : ℕ → ℝ := fun m ↦ Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))
  have hg : Summable g := by simpa [g] using summable_quadDecay 0 (mul_pos ha hp)
  have htail : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, g (m + (K + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ (∑' m : ℕ, g m) - ∑ m ∈ Finset.range (K + 1), g m)
        atTop (𝓝 0) := by
      have ht := hg.tendsto_sum_tsum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      simpa using (tendsto_const_nhds (x := ∑' m : ℕ, g m)).sub ht
    exact h1.congr fun K ↦ by linarith [hg.sum_add_tsum_nat_add (K + 1)]
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail (1 / 8) (by norm_num)
  let K : ℕ := K₀ + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.succ_pos K₀
  have hK_tail : ∑' m : ℕ, g (m + (K + 1)) ≤ 1 / 8 := by
    have h1 := hK₀ K (Nat.le_succ K₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at h1
    exact h1.le
  refine ⟨Real.pi / (2 * (K : ℝ)), by positivity, fun x θ hθ n₀ hmode ↦ ?_⟩
  have hap := (mul_pos ha hp).le
  have hre : (centeredMomentC 0 a v x θ p n₀).re =
      ∑' n : ℕ, stripTerm a v x p n * Real.cos (((n : ℝ) - n₀) * θ) := by
    change Complex.reCLM (centeredMomentC 0 a v x θ p n₀) = _
    rw [centeredMomentC, Complex.reCLM.map_tsum (summable_centeredMomentC 0 hv.le hap x θ n₀)]
    refine tsum_congr fun n ↦ ?_
    simp only [Complex.reCLM_apply, pow_zero, one_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (((n : ℝ) - n₀ : ℝ) : ℂ) * θ * Complex.I =
      ((((n : ℝ) - n₀ : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      Complex.exp_ofReal_mul_I_re]
  have hsum_cos : Summable fun n : ℕ ↦ stripTerm a v x p n * Real.cos (((n : ℝ) - n₀) * θ) :=
    .of_norm_bounded (summable_stripTerm hap x) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stripTerm_pos hv x n).le]
      exact mul_le_of_le_one_right (stripTerm_pos hv x n).le (Real.abs_cos_le_one _)
  have hsplit : (∑' n : ℕ, stripTerm a v x p n * Real.cos (((n : ℝ) - n₀) * θ)) =
      (∑ n ∈ Finset.range n₀, stripTerm a v x p n * Real.cos (((n : ℝ) - n₀) * θ)) +
        stripTerm a v x p n₀ +
        ∑' m : ℕ, stripTerm a v x p (n₀ + (m + 1)) *
          Real.cos ((((n₀ + (m + 1) : ℕ) : ℝ) - n₀) * θ) := by
    rw [← hsum_cos.sum_add_tsum_nat_add n₀,
      ((summable_nat_add_iff n₀).mpr hsum_cos).tsum_eq_zero_add]
    simp only [Nat.cast_add, zero_add, sub_self, zero_mul, Real.cos_zero, mul_one]
    rw [← add_assoc]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [show m + 1 + n₀ = n₀ + (m + 1) by omega]
    push_cast; ring_nf
  let tailTerm : ℕ → ℝ := fun m ↦ if m + 1 ≤ K then 0 else stripTerm a v x p n₀ * g (m + 1)
  have htail_nonneg : ∀ m, 0 ≤ tailTerm m := fun m ↦ by
    dsimp only [tailTerm]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (stripTerm_pos hv x n₀).le (Real.exp_pos _).le
  have htail_sum : Summable tailTerm := by
    refine .of_nonneg_of_le htail_nonneg (fun m ↦ ?_)
      ((hg.comp_injective Nat.succ_injective).mul_left (stripTerm a v x p n₀))
    dsimp only [tailTerm]; split_ifs
    · exact mul_nonneg (stripTerm_pos hv x n₀).le (Real.exp_pos _).le
    · rfl
  have htail_val : ∑' m : ℕ, tailTerm m ≤ (1 / 8) * stripTerm a v x p n₀ := by
    rw [← htail_sum.sum_add_tsum_nat_add K]
    have h0 : ∑ m ∈ Finset.range K, tailTerm m = 0 := Finset.sum_eq_zero fun m hm ↦ by
      dsimp only [tailTerm]; rw [ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hm))]
    have h1 : ∑' m : ℕ, tailTerm (m + K) = stripTerm a v x p n₀ * ∑' m : ℕ, g (m + (K + 1)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m ↦ by dsimp only [tailTerm]; rw [ite_eq_right (by omega)]; ring_nf
    rw [h0, zero_add, h1]; nlinarith [(stripTerm_pos hv x n₀ (a := a) (p := p)).le]
  have hpt : ∀ d : ℕ, ∀ w : ℝ, 0 ≤ w → w ≤ stripTerm a v x p n₀ * g (d + 1) →
      -tailTerm d ≤ w * Real.cos (((d + 1 : ℕ) : ℝ) * θ) := fun d w hw hle ↦ by
    by_cases hd : d + 1 ≤ K
    · dsimp only [tailTerm]; rw [ite_eq_left hd, neg_zero]
      have hbd : |((d + 1 : ℕ) : ℝ) * θ| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc ((d + 1 : ℕ) : ℝ) * |θ| ≤ (K : ℝ) * (Real.pi / (2 * (K : ℝ))) :=
              mul_le_mul (by exact_mod_cast hd) hθ.le (abs_nonneg _) (by positivity)
          _ = Real.pi / 2 := by field_simp [hK_pos.ne']
      exact mul_nonneg hw (Real.cos_nonneg_of_mem_Icc (abs_le.mp hbd))
    · dsimp only [tailTerm]; rw [ite_eq_right hd]
      have h2 : -w ≤ w * Real.cos (((d + 1 : ℕ) : ℝ) * θ) := by
        nlinarith [Real.neg_one_le_cos (((d + 1 : ℕ) : ℝ) * θ)]
      linarith
  have hleft : -(∑' m : ℕ, tailTerm m) ≤
      ∑ n ∈ Finset.range n₀, stripTerm a v x p n * Real.cos (((n : ℝ) - n₀) * θ) := by
    rw [← Finset.sum_range_reflect
      (fun n ↦ stripTerm a v x p n * Real.cos (((n : ℝ) - n₀) * θ)) n₀]
    refine (neg_le_neg (htail_sum.sum_le_tsum (Finset.range n₀)
      fun m _ ↦ htail_nonneg m)).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : j < n₀ := Finset.mem_range.mp hj
    have hsub1 : n₀ - 1 - j = n₀ - (j + 1) := by omega
    have hsub2 : (((n₀ - 1 - j : ℕ) : ℝ) - n₀) * θ = -(((j + 1 : ℕ) : ℝ) * θ) := by
      rw [hsub1, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub2, Real.cos_neg, hsub1]
    exact hpt j _ (stripTerm_pos hv x _).le (stripTerm_sub_le_mode hv x hmode (by omega))
  have hright : -(∑' m : ℕ, tailTerm m) ≤
      ∑' m : ℕ, stripTerm a v x p (n₀ + (m + 1)) *
        Real.cos ((((n₀ + (m + 1) : ℕ) : ℝ) - n₀) * θ) := by
    have hrew : (fun m : ℕ ↦ stripTerm a v x p (n₀ + (m + 1)) *
          Real.cos ((((n₀ + (m + 1) : ℕ) : ℝ) - n₀) * θ)) =
        fun m : ℕ ↦ stripTerm a v x p (n₀ + (m + 1)) *
          Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
      ext m; congr 2; push_cast; ring
    have hsumR : Summable fun m : ℕ ↦ stripTerm a v x p (n₀ + (m + 1)) *
        Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
      have hs := (summable_nat_add_iff 1).mpr ((summable_nat_add_iff n₀).mpr hsum_cos)
      exact hs.congr fun m ↦ by
        rw [show m + 1 + n₀ = n₀ + (m + 1) by omega]
        congr 2; push_cast; ring
    rw [← tsum_neg, hrew]
    exact (htail_sum.neg).tsum_le_tsum (fun m ↦ hpt m _ (stripTerm_pos hv x _).le <| by
      simpa only [add_assoc] using stripTerm_add_le_mode hv x hmode (m + 1)) hsumR
  rw [hre, hsplit]
  linarith

/-! ### 3. Left tail (`x ≤ -M₀`) and compact/right-half-line lower bound (`-M₀ ≤ x`) -/

private lemma re_phi₂C_pos_of_le_neg {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    ∃ M₀ > 0, ∀ x : ℝ, x ≤ -M₀ → ∀ θ : ℝ, |θ| < Real.pi / 4 →
      cellMomentSumC 0 a v (x + θ * Complex.I) p ≠ 0 ∧
      0 < (phi₂C a v (x + θ * Complex.I) p).re := by
  have hap := (mul_pos ha hp).le
  let S : ℝ := ∑' n : ℕ, (n : ℝ) ^ 2 / (n.factorial : ℝ)
  have hS_ge : 1 ≤ S := by simpa [S] using summable_factorial_sq.le_tsum 1 fun n _ ↦ by positivity
  let u₀ : ℝ := min (1 / 2) (1 / (32 * S ^ 2 + 32 * S + 16))
  have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (by positivity)
  let M₀ : ℝ := max 1 (Real.log (v / u₀) - a * p / 2)
  refine ⟨M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx θ hθ ↦ ?_⟩
  let u : ℝ := v * Real.exp (x - a * p / 2)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ u₀ := by
    have hx_le : x - a * p / 2 ≤ -Real.log (v / u₀) := by
      linarith [le_max_right 1 (Real.log (v / u₀) - a * p / 2)]
    calc u = v * Real.exp (x - a * p / 2) := rfl
      _ ≤ v * Real.exp (-Real.log (v / u₀)) := by gcongr
      _ = v * (u₀ / v) := by rw [Real.exp_neg, Real.exp_log (div_pos hv hu₀_pos), inv_div]
      _ = u₀ := by field_simp [hv.ne']
  have hu_one : u ≤ 1 := (hu_le.trans (min_le_left _ _)).trans (by norm_num)
  have hterm_le : ∀ m : ℕ, stripTerm a v x p (m + 2) ≤
      u ^ 2 / ((m + 2 : ℕ).factorial : ℝ) := fun m ↦ by
    have heq : stripTerm a v x p (m + 2) = u ^ (m + 2) / ((m + 2 : ℕ).factorial : ℝ) *
        Real.exp ((a * p / 2) * (((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) ^ 2)) := by
      simp only [stripTerm, u, mul_pow, ← Real.exp_nat_mul]
      have hexp : Real.exp (x * ((m + 2 : ℕ) : ℝ) - (a * p / 2) * ((m + 2 : ℕ) : ℝ) ^ 2) =
          Real.exp (((m + 2 : ℕ) : ℝ) * (x - a * p / 2)) *
            Real.exp ((a * p / 2) * (((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      ring
    have hexp_le : Real.exp ((a * p / 2) * (((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonneg_of_nonpos (by positivity) <| by
        have hm2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
        nlinarith
    have hpow_le : u ^ (m + 2) ≤ u ^ 2 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg hu_pos.le 2) (pow_le_one₀ hu_pos.le hu_one)
    rw [heq]
    calc u ^ (m + 2) / ((m + 2 : ℕ).factorial : ℝ) *
          Real.exp ((a * p / 2) * (((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) ^ 2))
        ≤ u ^ (m + 2) / ((m + 2 : ℕ).factorial : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = u ^ (m + 2) / ((m + 2 : ℕ).factorial : ℝ) := mul_one _
      _ ≤ u ^ 2 / ((m + 2 : ℕ).factorial : ℝ) := by gcongr
  let z : ℂ := x + θ * Complex.I
  let f : ℕ → ℕ → ℂ := fun k n ↦
    (n : ℂ) ^ k * (stripTerm a v x p n : ℂ) * Complex.exp ((n : ℂ) * θ * Complex.I)
  have hf_eq : ∀ (k n : ℕ), f k n = (n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
      Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) := fun k n ↦ by
    have hexp : Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) =
        Complex.exp ((x * n - (a * p / 2) * (n : ℝ) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((n : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; simp only [z]; push_cast; ring
    simp only [f, stripTerm]; rw [hexp]; push_cast; ring
  have hs : ∀ k, Summable (f k) := fun k ↦
    (summable_cellMomentSumC k hap z (a := a) (v := v)).congr fun n ↦ (hf_eq k n).symm
  have hK : ∀ k, cellMomentSumC k a v z p = ∑' n : ℕ, f k n := fun k ↦
    tsum_congr fun n ↦ (hf_eq k n).symm
  let R : ℕ → ℂ := fun k ↦ ∑' m : ℕ, f k (m + 2)
  have hR_bound : ∀ k ≤ 2, ‖R k‖ ≤ S * u ^ 2 := fun k hk ↦ by
    have hpt_le : ∀ m : ℕ, ‖f k (m + 2)‖ ≤
        u ^ 2 * (((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2 : ℕ).factorial : ℝ)) := fun m ↦ by
      have hfn : ‖f k (m + 2)‖ = ((m + 2 : ℕ) : ℝ) ^ k * stripTerm a v x p (m + 2) := by
        simp only [f, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (stripTerm_pos hv x _).le]
        rw [show ((m + 2 : ℕ) : ℂ) * θ * Complex.I =
          ((((m + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hfn]
      have hpow := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m + 2) :
        (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ)) hk
      calc ((m + 2 : ℕ) : ℝ) ^ k * stripTerm a v x p (m + 2)
          ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (u ^ 2 / ((m + 2 : ℕ).factorial : ℝ)) :=
            mul_le_mul hpow (hterm_le m) (stripTerm_pos hv x _).le (by positivity)
        _ = u ^ 2 * (((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2 : ℕ).factorial : ℝ)) := by ring
    have hS_shift : Summable fun m : ℕ ↦
        u ^ 2 * (((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2 : ℕ).factorial : ℝ)) :=
      ((summable_nat_add_iff 2).mpr summable_factorial_sq).mul_left (u ^ 2)
    have hnorm_sum : Summable fun m : ℕ ↦ ‖f k (m + 2)‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_le hS_shift
    calc ‖R k‖ ≤ ∑' m : ℕ, ‖f k (m + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' m : ℕ, u ^ 2 * (((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2 : ℕ).factorial : ℝ)) :=
          hnorm_sum.tsum_le_tsum hpt_le hS_shift
      _ = u ^ 2 * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2 : ℕ).factorial : ℝ) := tsum_mul_left
      _ ≤ u ^ 2 * S := by
          have htsum_le : ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2 : ℕ).factorial : ℝ) ≤ S := by
            have hsum2 := summable_factorial_sq.sum_add_tsum_nat_add 2
            have h0 : 0 ≤ ∑ n ∈ Finset.range 2, (n : ℝ) ^ 2 / (n.factorial : ℝ) :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            linarith [show ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2 : ℕ).factorial : ℝ) =
              ∑' i : ℕ, ((i + 2 : ℕ) : ℝ) ^ 2 / ((i + 2 : ℕ).factorial : ℝ) from rfl]
          exact mul_le_mul_of_nonneg_left htsum_le (sq_nonneg u)
      _ = S * u ^ 2 := by ring
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hf0 : f 0 0 = 1 := by simp [f, stripTerm]
  have hf1 : ∀ k, f k 1 = (u : ℂ) * e := fun k ↦ by
    simp only [f, Nat.cast_one, one_pow, one_mul, stripTerm, pow_one, Nat.factorial_one, div_one,
      u, e]; push_cast; simp only [mul_one]
  have hK0 : cellMomentSumC 0 a v z p = 1 + (u : ℂ) * e + R 0 := by
    rw [hK 0, ← (hs 0).sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
      hf0, hf1 0]
  have hK1 : cellMomentSumC 1 a v z p = (u : ℂ) * e + R 1 := by
    rw [hK 1, ← (hs 1).sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have hf10 : f 1 0 = 0 := by simp [f]
    rw [hf10, zero_add, hf1 1]
  have hK2 : cellMomentSumC 2 a v z p = (u : ℂ) * e + R 2 := by
    rw [hK 2, ← (hs 2).sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have hf20 : f 2 0 = 0 := by simp [f]
    rw [hf20, zero_add, hf1 2]
  let δK : ℂ := (u : ℂ) * e + R 0
  have hS_prod : (1 + S) * u ≤ 1 / 4 := by
    have hle1 : u ≤ 1 / (32 * S ^ 2 + 32 * S + 16) := hu_le.trans (min_le_right _ _)
    have hpos_d : 0 < 32 * S ^ 2 + 32 * S + 16 := by positivity
    calc (1 + S) * u ≤ (1 + S) * (1 / (32 * S ^ 2 + 32 * S + 16)) := by gcongr
      _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ hpos_d (by norm_num)]; nlinarith
  have hδK : ‖δK‖ ≤ (1 + S) * u := by
    calc ‖δK‖ ≤ ‖(u : ℂ) * e‖ + ‖R 0‖ := norm_add_le _ _
      _ ≤ u + S * u ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, he_norm, mul_one]
          linarith [hR_bound 0 (by omega)]
      _ ≤ (1 + S) * u := by nlinarith [sq_nonneg u]
  have hK0_norm : 3 / 4 ≤ ‖cellMomentSumC 0 a v z p‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖-δK‖ ≤ ‖(1 : ℂ) - (-δK)‖ := norm_sub_norm_le 1 (-δK)
    rw [norm_neg, norm_one, sub_neg_eq_add] at h1
    rw [hK0, add_assoc]
    change 3 / 4 ≤ ‖1 + δK‖
    linarith [hδK, hS_prod]
  have hK0_ne : cellMomentSumC 0 a v z p ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hK0_norm; linarith
  refine ⟨hK0_ne, ?_⟩
  have hdiff_id : phi₂C a v z p / (u : ℂ) - e =
      (R 0 * e + (1 + δK) * (R 2 / (u : ℂ)) - 2 * e * R 1 - R 1 * (R 1 / (u : ℂ)) -
        e * (2 * δK + δK ^ 2)) / (cellMomentSumC 0 a v z p) ^ 2 := by
    have hK0' : cellMomentSumC 0 a v z p = 1 + δK := by rw [hK0, add_assoc]
    have h1δ : 1 + δK ≠ 0 := hK0' ▸ hK0_ne
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    rw [phi₂C_def, hK0', hK1, hK2]
    field_simp [h1δ, huC]; simp only [δK]; ring
  have hR_le_u : ∀ k ≤ 2, ‖R k‖ ≤ S * u := fun k hk ↦
    (hR_bound k hk).trans (by nlinarith [sq_nonneg u])
  have hR_div_u : ∀ k ≤ 2, ‖R k / (u : ℂ)‖ ≤ S * u := fun k hk ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, div_le_iff₀ hu_pos]
    exact (hR_bound k hk).trans_eq (by ring)
  have hnum : ‖R 0 * e + (1 + δK) * (R 2 / (u : ℂ)) - 2 * e * R 1 - R 1 * (R 1 / (u : ℂ)) -
      e * (2 * δK + δK ^ 2)‖ ≤ (S ^ 2 + 8 * S + 3) * u := by
    have h1d : ‖1 + δK‖ ≤ 2 := (norm_add_le _ _).trans (by norm_num; linarith [hδK, hS_prod])
    have hδ2 : ‖2 * δK + δK ^ 2‖ ≤ 3 * (1 + S) * u := by
      have hδ1 : ‖δK‖ ≤ 1 := hδK.trans (hS_prod.trans (by norm_num))
      have hsq : ‖δK‖ ^ 2 ≤ ((1 + S) * u) * 1 := by
        simpa [sq] using mul_le_mul hδK hδ1 (norm_nonneg _) (by positivity)
      calc ‖2 * δK + δK ^ 2‖ ≤ ‖2 * δK‖ + ‖δK ^ 2‖ := norm_add_le _ _
        _ = 2 * ‖δK‖ + ‖δK‖ ^ 2 := by rw [norm_mul, Complex.norm_ofNat, norm_pow]
        _ ≤ 2 * ((1 + S) * u) + ((1 + S) * u) * 1 := by linarith
        _ = 3 * (1 + S) * u := by ring
    calc ‖R 0 * e + (1 + δK) * (R 2 / (u : ℂ)) - 2 * e * R 1 - R 1 * (R 1 / (u : ℂ)) -
          e * (2 * δK + δK ^ 2)‖
        ≤ ‖R 0 * e‖ + ‖(1 + δK) * (R 2 / (u : ℂ))‖ + ‖2 * e * R 1‖ +
            ‖R 1 * (R 1 / (u : ℂ))‖ + ‖e * (2 * δK + δK ^ 2)‖ := by
          linarith [norm_sub_le (R 0 * e + (1 + δK) * (R 2 / (u : ℂ)) - 2 * e * R 1 -
            R 1 * (R 1 / (u : ℂ))) (e * (2 * δK + δK ^ 2)),
            norm_sub_le (R 0 * e + (1 + δK) * (R 2 / (u : ℂ)) - 2 * e * R 1)
              (R 1 * (R 1 / (u : ℂ))),
            norm_sub_le (R 0 * e + (1 + δK) * (R 2 / (u : ℂ))) (2 * e * R 1),
            norm_add_le (R 0 * e) ((1 + δK) * (R 2 / (u : ℂ)))]
      _ = ‖R 0‖ * ‖e‖ + ‖1 + δK‖ * ‖R 2 / (u : ℂ)‖ + 2 * ‖e‖ * ‖R 1‖ +
            ‖R 1‖ * ‖R 1 / (u : ℂ)‖ + ‖e‖ * ‖2 * δK + δK ^ 2‖ := by
          simp only [norm_mul, Complex.norm_ofNat]
      _ ≤ S * u * 1 + 2 * (S * u) + 2 * 1 * (S * u) + (S * u) * (S * u) +
            1 * (3 * (1 + S) * u) := by
          rw [he_norm]
          gcongr
          · exact hR_le_u 0 (by omega)
          · exact hR_div_u 2 (by omega)
          · exact hR_le_u 1 (by omega)
          · exact hR_le_u 1 (by omega)
          · exact hR_div_u 1 (by omega)
      _ ≤ (S ^ 2 + 8 * S + 3) * u := by
          have hu_sq : u ^ 2 ≤ u := by nlinarith [hu_pos, hu_one]
          nlinarith [sq_nonneg S]
  have hdiff_le : ‖phi₂C a v z p / (u : ℂ) - e‖ ≤ 1 / 2 := by
    rw [hdiff_id, norm_div, norm_pow]
    have hden : (1 / 2 : ℝ) ≤ ‖cellMomentSumC 0 a v z p‖ ^ 2 := by nlinarith [hK0_norm]
    have hule : u ≤ 1 / (32 * S ^ 2 + 32 * S + 16) := hu_le.trans (min_le_right _ _)
    calc ‖_‖ / ‖cellMomentSumC 0 a v z p‖ ^ 2
        ≤ (S ^ 2 + 8 * S + 3) * u / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = 2 * (S ^ 2 + 8 * S + 3) * u := by ring
      _ ≤ 2 * (S ^ 2 + 8 * S + 3) * (1 / (32 * S ^ 2 + 32 * S + 16)) := by gcongr
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hcos : (1 / 2 : ℝ) < e.re := by
    have he_re : e.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, hθ.le.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.le
    have hsqrt : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    rw [he_re]; linarith [Real.cos_pi_div_four]
  have hre_div : 0 < (phi₂C a v z p / (u : ℂ)).re := by
    have hre_sub : e.re - (phi₂C a v z p / (u : ℂ)).re ≤ ‖phi₂C a v z p / (u : ℂ) - e‖ := by
      have := Complex.abs_re_le_norm (e - phi₂C a v z p / (u : ℂ))
      rw [Complex.sub_re, norm_sub_rev] at this
      linarith [le_abs_self (e.re - (phi₂C a v z p / (u : ℂ)).re)]
    linarith
  have heq_mul : (phi₂C a v z p).re = u * (phi₂C a v z p / (u : ℂ)).re := by
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    conv_lhs => rw [← mul_div_cancel₀ (phi₂C a v z p) huC]
    simp
  rw [heq_mul]
  exact mul_pos hu_pos hre_div

private lemma phi₂_ge_of_ge_neg {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (M₀ : ℝ) :
    ∃ η > 0, ∀ x : ℝ, -M₀ ≤ x → η ≤ phi₂ a v x p := by
  have hap := (mul_pos ha hp).le
  let C₀ : ℝ := 2 * ∑' m : ℕ, Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))
  have hC₀_pos : 0 < C₀ := by
    have hterm : (0 : ℝ) < Real.exp (-(a * p / 2) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1)) :=
      Real.exp_pos _
    have hsum : 0 < ∑' m : ℕ, Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1)) := by
      have hle := (summable_quadDecay 0 (mul_pos ha hp)).le_tsum 0 fun _ _ ↦ by positivity
      exact hterm.trans_le (by simpa only [pow_zero, one_mul] using hle)
    exact mul_pos two_pos hsum
  let B : ℝ := a * p / 2 - Real.log v
  have hη₁ : ∃ η₁ > 0, ∀ x ∈ Set.Icc (-M₀) B, η₁ ≤ phi₂ a v x p := by
    by_cases hMB : -M₀ ≤ B
    · have hcont : ContinuousOn (fun x ↦ phi₂ a v x p) (Set.Icc (-M₀) B) := by
        refine fun x _ ↦ ContinuousAt.continuousWithinAt ?_
        have hcomp : ContinuousAt (fun q : ℝ × ℝ ↦ phi₂ a v q.1 q.2) (x, p) :=
          (analyticOnNhd_phi₂ ha.le hv.le (x, p) ⟨trivial, hp⟩).continuousAt
        exact ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ phi₂ a v q.1 q.2)
          (f := fun t : ℝ ↦ (t, p)) hcomp (continuousAt_id.prodMk continuousAt_const)
      obtain ⟨xm, _, hmin⟩ := isCompact_Icc.exists_isMinOn
        ⟨-M₀, Set.left_mem_Icc.mpr hMB⟩ hcont
      exact ⟨phi₂ a v xm p, pos_phi₂ ha hv hp xm, fun x hx ↦ hmin hx⟩
    · exact ⟨1, one_pos, fun x hx ↦ False.elim (hMB (hx.1.trans hx.2))⟩
  obtain ⟨η₁, hη₁_pos, hη₁_le⟩ := hη₁
  let η₂ : ℝ := 2 * (1 / C₀) ^ 2 * Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2)
  have hη₂_pos : 0 < η₂ := mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (one_div_pos.mpr
    hC₀_pos))) (Real.sqrt_pos.mpr (by norm_num))) (Real.exp_pos _)
  refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun x hx ↦ ?_⟩
  obtain ⟨n₀, hmode⟩ := exists_mode_stripTerm hv hap x
  rcases eq_or_ne n₀ 0 with rfl | hn₀
  · refine (min_le_left _ _).trans (hη₁_le x ⟨hx, ?_⟩)
    have h10 : v * Real.exp (x - a * p / 2) ≤ 1 := by simpa [stripTerm] using hmode 1
    have hle1 : Real.exp (x - a * p / 2) ≤ Real.exp (-Real.log v) := by
      rw [Real.exp_neg, Real.exp_log hv, ← one_div]
      exact (le_div_iff₀' hv).mpr (by linarith)
    have hle2 : x - a * p / 2 ≤ -Real.log v := Real.exp_le_exp.mp hle1
    change x ≤ a * p / 2 - Real.log v
    linarith
  · refine (min_le_right _ _).trans ?_
    have hn1 : 1 ≤ n₀ := Nat.pos_of_ne_zero hn₀
    have hK_le : cellMomentSum 0 a v x p ≤ C₀ * stripTerm a v x p n₀ := by
      have hc0 : (cellMomentSum 0 a v x p : ℂ) = centeredMomentC 0 a v x 0 p n₀ := by
        rw [← cellMomentSumC_ofReal, centeredMomentC, cellMomentSumC_def]
        exact tsum_congr fun n ↦ by simp [stripTerm]
      have hnorm := norm_centeredMomentC_le 0 ha hv hp x 0 hmode
      rw [← hc0, Complex.norm_real, Real.norm_of_nonneg (pos_cellMomentSum 0 hv hap x).le] at hnorm
      simpa [C₀] using hnorm
    have hq0 : 1 / C₀ ≤ stripTerm a v x p n₀ / cellMomentSum 0 a v x p :=
      (div_le_div_iff₀ hC₀_pos (pos_cellMomentSum 0 hv hap x)).mpr (by linarith)
    rw [phi₂_eq_doubleSum hv.le hap x]
    let f : ℕ × ℕ → ℝ := fun q ↦ v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) *
      ((q.1 : ℝ) - q.2) ^ 2 * Real.exp (x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2))
    let S₄ : Finset (ℕ × ℕ) := {(n₀, n₀ - 1), (n₀ - 1, n₀), (n₀, n₀ + 1), (n₀ + 1, n₀)}
    have hsum4 : ∑ q ∈ S₄, f q ≤ ∑' q : ℕ × ℕ, f q :=
      (summable_stripDoubleTerm hap x (v := v)).sum_le_tsum S₄ fun q _ ↦ by
        dsimp only [f]; positivity
    have hS4_eq : ∑ q ∈ S₄, f q =
        2 * stripTerm a v x p n₀ * (stripTerm a v x p (n₀ - 1) + stripTerm a v x p (n₀ + 1)) := by
      have hd1 : (n₀, n₀ - 1) ∉ ({(n₀ - 1, n₀), (n₀, n₀ + 1), (n₀ + 1, n₀)} : Finset (ℕ × ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
      have hd2 : (n₀ - 1, n₀) ∉ ({(n₀, n₀ + 1), (n₀ + 1, n₀)} : Finset (ℕ × ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
      have hd3 : (n₀, n₀ + 1) ∉ ({(n₀ + 1, n₀)} : Finset (ℕ × ℕ)) := by
        simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
      have hf_pair : ∀ j k : ℕ, (j : ℝ) - k = 1 ∨ (k : ℝ) - j = 1 →
          f (j, k) = stripTerm a v x p j * stripTerm a v x p k := fun j k hjk ↦ by
        have hsq : ((j : ℝ) - k) ^ 2 = 1 := by
          rcases hjk with h | h
          · rw [h]; ring
          · rw [show (j : ℝ) - k = -((k : ℝ) - j) by ring, h]; ring
        dsimp only [f, stripTerm]
        have harg : x * ((j : ℝ) + k) - a * p / 2 * ((j : ℝ) ^ 2 + k ^ 2) =
            (x * j - a * p / 2 * (j : ℝ) ^ 2) + (x * k - a * p / 2 * (k : ℝ) ^ 2) := by ring
        rw [hsq, mul_one, harg, Real.exp_add, pow_add]; ring
      rw [hf_pair n₀ (n₀ - 1) (Or.inl (by rw [Nat.cast_sub hn1]; ring)),
        hf_pair (n₀ - 1) n₀ (Or.inr (by rw [Nat.cast_sub hn1]; ring)),
        hf_pair n₀ (n₀ + 1) (Or.inr (by push_cast; ring)),
        hf_pair (n₀ + 1) n₀ (Or.inl (by push_cast; ring))]
      ring
    have hamgm : 2 * Real.sqrt (stripTerm a v x p (n₀ - 1) * stripTerm a v x p (n₀ + 1)) ≤
        stripTerm a v x p (n₀ - 1) + stripTerm a v x p (n₀ + 1) := by
      have hsq : 0 ≤ (Real.sqrt (stripTerm a v x p (n₀ - 1)) -
          Real.sqrt (stripTerm a v x p (n₀ + 1))) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (stripTerm a v x p (n₀ - 1)) ^ 2 = stripTerm a v x p (n₀ - 1) :=
        Real.sq_sqrt (stripTerm_pos hv x (n₀ - 1)).le
      have h2 : Real.sqrt (stripTerm a v x p (n₀ + 1)) ^ 2 = stripTerm a v x p (n₀ + 1) :=
        Real.sq_sqrt (stripTerm_pos hv x (n₀ + 1)).le
      rw [Real.sqrt_mul (stripTerm_pos hv x (n₀ - 1)).le]
      nlinarith
    have hprod_ge : (1 / 2 : ℝ) * Real.exp (-(a * p)) * stripTerm a v x p n₀ ^ 2 ≤
        stripTerm a v x p (n₀ - 1) * stripTerm a v x p (n₀ + 1) := by
      have hrat : (stripTerm a v x p (n₀ - 1) * stripTerm a v x p (n₀ + 1)) /
            stripTerm a v x p n₀ ^ 2 = (n₀ : ℝ) / (n₀ + 1 : ℝ) * Real.exp (-(a * p)) := by
        have hrew : stripTerm a v x p (n₀ - 1) * stripTerm a v x p (n₀ + 1) /
              stripTerm a v x p n₀ ^ 2 =
            (stripTerm a v x p (n₀ + 1) / stripTerm a v x p n₀) *
              (stripTerm a v x p (n₀ - 1 + 1) / stripTerm a v x p (n₀ - 1))⁻¹ := by
          rw [Nat.sub_add_cancel hn1]
          field_simp [(stripTerm_pos hv x (n₀ - 1)).ne', (stripTerm_pos hv x n₀).ne']
        rw [hrew, stripTerm_succ_div_stripTerm hv, stripTerm_succ_div_stripTerm hv,
          mul_inv, ← Real.exp_neg]
        have harg : x - a * p * ((n₀ : ℝ) + 1 / 2) +
            -(x - a * p * (((n₀ - 1 : ℕ) : ℝ) + 1 / 2)) = -(a * p) := by
          rw [Nat.cast_sub hn1]; push_cast; ring
        have hexp2 : Real.exp (x - a * p * ((n₀ : ℝ) + 1 / 2)) *
            Real.exp (-(x - a * p * (((n₀ - 1 : ℕ) : ℝ) + 1 / 2))) = Real.exp (-(a * p)) := by
          rw [← Real.exp_add, harg]
        have hcast0 : ((n₀ - 1 : ℕ) : ℝ) + 1 = (n₀ : ℝ) := by
          rw [Nat.cast_sub hn1]; push_cast; ring
        calc v / (↑n₀ + 1) * Real.exp (x - a * p * (↑n₀ + 1 / 2)) *
              ((v / (↑(n₀ - 1) + 1))⁻¹ * Real.exp (-(x - a * p * (↑(n₀ - 1) + 1 / 2))))
            = v / (↑n₀ + 1) * (v / (↑(n₀ - 1) + 1))⁻¹ *
                (Real.exp (x - a * p * (↑n₀ + 1 / 2)) *
                  Real.exp (-(x - a * p * (↑(n₀ - 1) + 1 / 2)))) := by ring
          _ = v / (↑n₀ + 1) * (v / ↑n₀)⁻¹ * Real.exp (-(a * p)) := by rw [hcast0, hexp2]
          _ = (n₀ : ℝ) / (n₀ + 1 : ℝ) * Real.exp (-(a * p)) := by
              field_simp [hv.ne', show (n₀ : ℝ) + 1 ≠ 0 by positivity]
      have hn_half : (1 / 2 : ℝ) ≤ (n₀ : ℝ) / (n₀ + 1 : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith [show (1 : ℝ) ≤ n₀ by exact_mod_cast hn1]
      exact (le_div_iff₀ (sq_pos_of_pos (stripTerm_pos hv x n₀))).mp (by rw [hrat]; gcongr)
    have hsqrt_ge : Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2) * stripTerm a v x p n₀ ≤
        Real.sqrt (stripTerm a v x p (n₀ - 1) * stripTerm a v x p (n₀ + 1)) := by
      have hsq : (Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2) * stripTerm a v x p n₀) ^ 2 ≤
          stripTerm a v x p (n₀ - 1) * stripTerm a v x p (n₀ + 1) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
        simpa [show (2 : ℝ) * (-(a * p) / 2) = -(a * p) by ring] using hprod_ge
      have harg_sq : 0 ≤ Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2) * stripTerm a v x p n₀ :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          (stripTerm_pos hv x n₀).le
      calc Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2) * stripTerm a v x p n₀
          = Real.sqrt ((Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2) *
              stripTerm a v x p n₀) ^ 2) := (Real.sqrt_sq harg_sq).symm
        _ ≤ Real.sqrt (stripTerm a v x p (n₀ - 1) * stripTerm a v x p (n₀ + 1)) :=
            Real.sqrt_le_sqrt hsq
    have hK_pos := pos_cellMomentSum 0 hv hap x
    have hterm_pos : 0 ≤ 2 * stripTerm a v x p n₀ :=
      mul_nonneg two_pos.le (stripTerm_pos hv x n₀).le
    have hinv_pos : 0 ≤ 1 / (2 * cellMomentSum 0 a v x p ^ 2) :=
      one_div_nonneg.mpr (mul_nonneg two_pos.le (sq_nonneg _))
    have hsq_le : 2 * stripTerm a v x p n₀ * (2 * (Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2) *
        stripTerm a v x p n₀)) ≤ 2 * stripTerm a v x p n₀ *
          (stripTerm a v x p (n₀ - 1) + stripTerm a v x p (n₀ + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [hamgm, hsqrt_ge]) hterm_pos
    calc η₂ = 2 * (1 / C₀) ^ 2 * Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2) := rfl
      _ ≤ 2 * (stripTerm a v x p n₀ / cellMomentSum 0 a v x p) ^ 2 *
            Real.sqrt (1 / 2) * Real.exp (-(a * p) / 2) := by gcongr
      _ = 1 / (2 * cellMomentSum 0 a v x p ^ 2) *
            (2 * stripTerm a v x p n₀ * (2 * (Real.sqrt (1 / 2) *
              Real.exp (-(a * p) / 2) * stripTerm a v x p n₀))) := by
          field_simp [hK_pos.ne']
      _ ≤ 1 / (2 * cellMomentSum 0 a v x p ^ 2) *
            (2 * stripTerm a v x p n₀ *
              (stripTerm a v x p (n₀ - 1) + stripTerm a v x p (n₀ + 1))) :=
          mul_le_mul_of_nonneg_left hsq_le hinv_pos
      _ = 1 / (2 * cellMomentSum 0 a v x p ^ 2) * ∑ q ∈ S₄, f q := by rw [hS4_eq]
      _ ≤ 1 / (2 * cellMomentSum 0 a v x p ^ 2) * ∑' q : ℕ × ℕ, f q :=
          mul_le_mul_of_nonneg_left hsum4 hinv_pos

/-! ### 4. Main uniform complex strip theorem -/

private lemma complex_div_sub_div_norm_le {A B A₀ B₀ : ℂ} {w M_A D_A D_B b₀ θ : ℝ}
    (hw : 0 < w) (hb : 0 < b₀) (hDA : 0 ≤ D_A) (hDB : 0 ≤ D_B)
    (hA₀ : ‖A₀‖ ≤ M_A * w) (hB : b₀ * w ≤ ‖B‖) (hB₀ : b₀ * w ≤ ‖B₀‖)
    (hAd : ‖A - A₀‖ ≤ D_A * w * |θ|) (hBd : ‖B - B₀‖ ≤ D_B * w * |θ|) :
    ‖A / B - A₀ / B₀‖ ≤ ((D_A * b₀ + M_A * D_B) / b₀ ^ 2) * |θ| := by
  have hBne : B ≠ 0 := fun h ↦ by rw [h, norm_zero] at hB; nlinarith
  have hB₀ne : B₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hB₀; nlinarith
  have hid : A / B - A₀ / B₀ = (A - A₀) / B - (A₀ / B₀) * ((B - B₀) / B) := by
    field_simp [hBne, hB₀ne]; ring
  have h1 : ‖(A - A₀) / B‖ ≤ (D_A / b₀) * |θ| := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hBne)]
    calc ‖A - A₀‖ ≤ D_A * w * |θ| := hAd
      _ = (D_A / b₀) * |θ| * (b₀ * w) := by field_simp [hb.ne']
      _ ≤ (D_A / b₀) * |θ| * ‖B‖ := by gcongr
  have hMA : 0 ≤ M_A := by nlinarith [norm_nonneg A₀]
  have hA₀B₀ : ‖A₀ / B₀‖ ≤ M_A / b₀ := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hB₀ne)]
    calc ‖A₀‖ ≤ M_A * w := hA₀
      _ = (M_A / b₀) * (b₀ * w) := by field_simp [hb.ne']
      _ ≤ (M_A / b₀) * ‖B₀‖ :=
          mul_le_mul_of_nonneg_left hB₀ (div_nonneg hMA hb.le)
  have hBd' : ‖(B - B₀) / B‖ ≤ (D_B / b₀) * |θ| := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hBne)]
    calc ‖B - B₀‖ ≤ D_B * w * |θ| := hBd
      _ = (D_B / b₀) * |θ| * (b₀ * w) := by field_simp [hb.ne']
      _ ≤ (D_B / b₀) * |θ| * ‖B‖ := by gcongr
  calc ‖A / B - A₀ / B₀‖ = ‖(A - A₀) / B - (A₀ / B₀) * ((B - B₀) / B)‖ := by rw [hid]
    _ ≤ ‖(A - A₀) / B‖ + ‖(A₀ / B₀) * ((B - B₀) / B)‖ := norm_sub_le _ _
    _ ≤ (D_A / b₀) * |θ| + (M_A / b₀) * ((D_B / b₀) * |θ|) := by rw [norm_mul]; gcongr
    _ = ((D_A * b₀ + M_A * D_B) / b₀ ^ 2) * |θ| := by field_simp [hb.ne']

/-- Uniform zero-free and positive-real-part complex strip theorem: for any `a > 0, v > 0, p > 0`,
there exists `δ > 0` such that on `{z : ℂ | |z.im| < δ}`, `cellMomentSumC 0 a v z p ≠ 0`,
`phi₁C` and `phi₂C` are complex analytic, and `0 < (phi₂C a v z p).re`. -/
theorem exists_pos_strip_cellMomentSumC_ne_zero_and_re_phi₂C_pos {a v p : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) :
    ∃ δ > 0,
      (∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p ≠ 0) ∧
      AnalyticOnNhd ℂ (fun z ↦ phi₁C a v z p) {z : ℂ | |z.im| < δ} ∧
      AnalyticOnNhd ℂ (fun z ↦ phi₂C a v z p) {z : ℂ | |z.im| < δ} ∧
      (∀ z : ℂ, |z.im| < δ → 0 < (phi₂C a v z p).re) := by
  have hap := (mul_pos ha hp).le
  obtain ⟨δ₁, hδ₁, hre₁⟩ := exists_strip_zero_free ha hv hp
  obtain ⟨M₀, _, htail_neg⟩ := re_phi₂C_pos_of_le_neg ha hv hp
  obtain ⟨η, hη, hge_neg⟩ := phi₂_ge_of_ge_neg ha hv hp M₀
  let C : ℕ → ℝ := fun k ↦ 2 * ∑' m : ℕ, (m : ℝ) ^ k *
    Real.exp (-(a * p / 2) * (m : ℝ) * ((m : ℝ) - 1))
  have hC_pos : ∀ k, 0 < C k := fun k ↦ by
    have hterm : 0 < ((1 : ℕ) : ℝ) ^ k * Real.exp (-(a * p / 2) * ((1 : ℕ) : ℝ) *
        (((1 : ℕ) : ℝ) - 1)) := by positivity
    have hsum := hterm.trans_le ((summable_quadDecay k (mul_pos ha hp)).le_tsum 1 fun _ _ ↦ by
      positivity)
    positivity
  let K₁ : ℝ := (C 2 * (3 / 4) + C 1 * C 1) / (3 / 4) ^ 2
  let K₂ : ℝ := (C 3 * (3 / 4) + C 2 * C 1) / (3 / 4) ^ 2
  let B₂ : ℝ := K₂ + 2 * (C 1 / (3 / 4) + K₁) * K₁
  have hB₂_pos : 0 < B₂ := by
    have h1 := hC_pos 1; have h2 := hC_pos 2; have h3 := hC_pos 3; positivity
  let δ : ℝ := min δ₁ (min (Real.pi / 4) (η / (2 * B₂)))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (by positivity) (by positivity))
  have hne : ∀ z : ℂ, |z.im| < δ → cellMomentSumC 0 a v z p ≠ 0 := by
    intro z hz
    obtain ⟨n₀, hmode⟩ := exists_mode_stripTerm hv hap z.re
    have hre := hre₁ z.re z.im (hz.trans_le (min_le_left _ _)) hmode
    have hzeq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have h0eq := (cellMomentSumC_eq_exp_mul hap z.re z.im n₀ (a := a) (v := v)).2
    rw [← hzeq] at h0eq
    intro hzero
    rw [hzero, mul_zero] at h0eq
    rw [h0eq, Complex.zero_re] at hre
    linarith [stripTerm_pos hv z.re n₀ (a := a) (p := p)]
  refine ⟨δ, hδ, hne,
    fun z hz ↦ (analyticOnNhd_cellMomentSumC 1 a v hap z trivial).div
      (analyticOnNhd_cellMomentSumC 0 a v hap z trivial) (hne z hz),
    fun z hz ↦ ((analyticOnNhd_cellMomentSumC 2 a v hap z trivial).div
      (analyticOnNhd_cellMomentSumC 0 a v hap z trivial) (hne z hz)).sub
      (((analyticOnNhd_cellMomentSumC 1 a v hap z trivial).div
        (analyticOnNhd_cellMomentSumC 0 a v hap z trivial) (hne z hz)).pow 2),
    fun z hz ↦ ?_⟩
  have hzeq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  by_cases hx : z.re ≤ -M₀
  · rw [hzeq]
    exact (htail_neg z.re hx z.im (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2
  · have hx' : -M₀ ≤ z.re := by linarith
    obtain ⟨n₀, hmode⟩ := exists_mode_stripTerm hv hap z.re
    have hw_pos : 0 < stripTerm a v z.re p n₀ := stripTerm_pos hv z.re n₀
    have hm0_θ : (3 / 4 : ℝ) * stripTerm a v z.re p n₀ ≤
        ‖centeredMomentC 0 a v z.re z.im p n₀‖ :=
      (hre₁ z.re z.im (hz.trans_le (min_le_left _ _)) hmode).trans (Complex.re_le_norm _)
    have hm0_0 : (3 / 4 : ℝ) * stripTerm a v z.re p n₀ ≤
        ‖centeredMomentC 0 a v z.re 0 p n₀‖ :=
      (hre₁ z.re 0 (by simpa using hδ₁) hmode).trans (Complex.re_le_norm _)
    have hK0_ne_r : cellMomentSumC 0 a v (z.re : ℂ) p ≠ 0 := by
      simpa using (pos_cellMomentSum 0 hv hap z.re).ne'
    have hr1 : ‖centeredMomentC 1 a v z.re z.im p n₀ / centeredMomentC 0 a v z.re z.im p n₀ -
        centeredMomentC 1 a v z.re 0 p n₀ / centeredMomentC 0 a v z.re 0 p n₀‖ ≤ K₁ * |z.im| :=
      complex_div_sub_div_norm_le hw_pos (by norm_num) (hC_pos 2).le (hC_pos 1).le
        (norm_centeredMomentC_le 1 ha hv hp z.re 0 hmode) hm0_θ hm0_0
        (norm_centeredMomentC_sub_zero_le 1 ha hv hp z.re z.im hmode)
        (norm_centeredMomentC_sub_zero_le 0 ha hv hp z.re z.im hmode)
    have hr2 : ‖centeredMomentC 2 a v z.re z.im p n₀ / centeredMomentC 0 a v z.re z.im p n₀ -
        centeredMomentC 2 a v z.re 0 p n₀ / centeredMomentC 0 a v z.re 0 p n₀‖ ≤ K₂ * |z.im| :=
      complex_div_sub_div_norm_le hw_pos (by norm_num) (hC_pos 3).le (hC_pos 1).le
        (norm_centeredMomentC_le 2 ha hv hp z.re 0 hmode) hm0_θ hm0_0
        (norm_centeredMomentC_sub_zero_le 2 ha hv hp z.re z.im hmode)
        (norm_centeredMomentC_sub_zero_le 0 ha hv hp z.re z.im hmode)
    let r₁ := centeredMomentC 1 a v z.re z.im p n₀ / centeredMomentC 0 a v z.re z.im p n₀
    let r₁₀ := centeredMomentC 1 a v z.re 0 p n₀ / centeredMomentC 0 a v z.re 0 p n₀
    have hr10_le : ‖r₁₀‖ ≤ C 1 / (3 / 4) := by
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hm0_0)]
      calc ‖centeredMomentC 1 a v z.re 0 p n₀‖ ≤ C 1 * stripTerm a v z.re p n₀ :=
            norm_centeredMomentC_le 1 ha hv hp z.re 0 hmode
        _ = (C 1 / (3 / 4)) * ((3 / 4) * stripTerm a v z.re p n₀) := by ring
        _ ≤ (C 1 / (3 / 4)) * ‖centeredMomentC 0 a v z.re 0 p n₀‖ :=
            mul_le_mul_of_nonneg_left hm0_0 (div_nonneg (hC_pos 1).le (by norm_num))
    have hδ_le : |z.im| ≤ 1 := (hz.le.trans (min_le_right _ _)).trans
      ((min_le_left _ _).trans (by linarith [Real.pi_le_four]))
    have hr1_le : ‖r₁‖ ≤ C 1 / (3 / 4) + K₁ := by
      have hK1 : 0 ≤ K₁ := by
        have h1 := hC_pos 1; have h2 := hC_pos 2; positivity
      calc ‖r₁‖ ≤ ‖r₁₀‖ + ‖r₁ - r₁₀‖ := by simpa using norm_add_le r₁₀ (r₁ - r₁₀)
        _ ≤ C 1 / (3 / 4) + K₁ * |z.im| := add_le_add hr10_le hr1
        _ ≤ C 1 / (3 / 4) + K₁ * 1 := by gcongr
        _ = C 1 / (3 / 4) + K₁ := by ring
    have hphi_eq : phi₂C a v z p - (phi₂ a v z.re p : ℂ) =
        (centeredMomentC 2 a v z.re z.im p n₀ / centeredMomentC 0 a v z.re z.im p n₀ -
          centeredMomentC 2 a v z.re 0 p n₀ / centeredMomentC 0 a v z.re 0 p n₀) -
          (r₁ + r₁₀) * (r₁ - r₁₀) := by
      have hne0 : cellMomentSumC 0 a v (z.re + (0 : ℝ) * Complex.I) p ≠ 0 := by
        simpa using hK0_ne_r
      have hz0 : phi₂C a v (z.re + (0 : ℝ) * Complex.I) p = (phi₂ a v z.re p : ℂ) := by
        simp [phi₂C_ofReal]
      have h1 := phi₂C_eq_centeredMomentC hv.le hap z.re z.im n₀ (hzeq ▸ hne z hz)
      have h2 := phi₂C_eq_centeredMomentC hv.le hap z.re 0 n₀ hne0
      rw [← hzeq] at h1
      rw [← hz0, h1, h2]
      simp only [r₁, r₁₀]; ring
    have hdiff_le : ‖phi₂C a v z p - (phi₂ a v z.re p : ℂ)‖ ≤ B₂ * |z.im| := by
      rw [hphi_eq]
      have hK1 : 0 ≤ K₁ := by have h1 := hC_pos 1; have h2 := hC_pos 2; positivity
      have hsum_r : ‖r₁‖ + ‖r₁₀‖ ≤ 2 * (C 1 / (3 / 4) + K₁) := by linarith [hr1_le, hr10_le]
      calc ‖_‖ ≤ ‖centeredMomentC 2 a v z.re z.im p n₀ / centeredMomentC 0 a v z.re z.im p n₀ -
            centeredMomentC 2 a v z.re 0 p n₀ / centeredMomentC 0 a v z.re 0 p n₀‖ +
            ‖(r₁ + r₁₀) * (r₁ - r₁₀)‖ := norm_sub_le _ _
        _ ≤ K₂ * |z.im| + (‖r₁‖ + ‖r₁₀‖) * (K₁ * |z.im|) := by
            rw [norm_mul]; gcongr; exact norm_add_le _ _
        _ ≤ K₂ * |z.im| + (2 * (C 1 / (3 / 4) + K₁)) * (K₁ * |z.im|) := by gcongr
        _ = B₂ * |z.im| := by simp only [B₂]; ring
    have hre_sub : phi₂ a v z.re p - (phi₂C a v z p).re ≤
        ‖phi₂C a v z p - (phi₂ a v z.re p : ℂ)‖ := by
      have := Complex.abs_re_le_norm ((phi₂ a v z.re p : ℂ) - phi₂C a v z p)
      rw [Complex.sub_re, Complex.ofReal_re, norm_sub_rev] at this
      linarith [le_abs_self (phi₂ a v z.re p - (phi₂C a v z p).re)]
    have him : B₂ * |z.im| < η / 2 := by
      have hlt : |z.im| < η / (2 * B₂) := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc B₂ * |z.im| < B₂ * (η / (2 * B₂)) := mul_lt_mul_of_pos_left hlt hB₂_pos
        _ = η / 2 := by field_simp [hB₂_pos.ne']
    linarith [hge_neg z.re hx']

end Papers.arxiv_1610_01845
