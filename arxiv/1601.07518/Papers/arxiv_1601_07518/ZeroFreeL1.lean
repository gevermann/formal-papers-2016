module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Approximating
   permanents and hafnians", arXiv:1601.07518 (Discrete Analysis, 2017:2, DOI 10.19086/da.1244),
   https://arxiv.org/abs/1601.07518. Original paper copyright (c) 2017 Alexander Barvinok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SzegoSchur
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Combinatorics.Hypergraph.MatchingPoly
public import PaperLib.LinearAlgebra.Permanent.Multidimensional

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Free $\ell^1$ Regions for Permanents and Multidimensional Permanents

This module formalizes the hypergraph matching-polynomial zero-free bound, the truncated
exponential zero-free disk, Szegő's Schur-product zero-freeness theorem, and the resulting $\ell^1$
non-vanishing theorems for multidimensional permanents and matrix permanents, strictly under
standard Lean axioms.

## Main declarations

- **Hypergraph matching-polynomial zero-freeness**: `matchingEval_ne_zero_of_inc_bound`.
- **Barvinok constant and truncated exponential polynomials**: `alphaBarvinok`, `alphaBarvinok_def`,
  `alphaBarvinok_pos`, `alphaBarvinok_mul_exp`, `alphaBarvinok_unique`, `alphaBarvinok_bounds`,
  `expTruncPoly`, `expTruncPoly_def`, `coeff_expTruncPoly`, `eval_expTruncPoly`,
  `natDegree_expTruncPoly_le`, `expTruncPoly_eval_ne_zero`.
- **Szegő's Schur-product zero-freeness**: `schurProduct_eval_ne_zero_disk`.
- **Complete $d$-partite hypergraph and $\ell^1$ multi-permanent non-vanishing**: `etaL1`,
  `etaL1_def`, `etaL1_eq_mul_pow`, `etaL1_pos`, `etaL1_two`, `multipartiteEdge`,
  `multipartiteEdge_def`, `mem_multipartiteEdge_iff`, `card_multipartiteEdge`,
  `multipartiteEdge_injective`, `completeMultipartiteHypergraph`,
  `completeMultipartiteHypergraph_def`, `edges_completeMultipartiteHypergraph`,
  `mem_completeMultipartiteHypergraph_edges_iff`, `multipartiteDiffWeight`,
  `multipartiteDiffWeight_def`, `multipartiteDiffWeight_apply`,
  `multiperm_eq_sum_matchingPoly_coeff`, `multiperm_ne_zero_of_slice_l1`.
- **Matrix permanent $\ell^1$ non-vanishing**: `permanent_ne_zero_of_row_col_l1`.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):
- Lemma 6.1: `matchingEval_ne_zero_of_inc_bound`.
- Lemma 6.2: `alphaBarvinok`, `expTruncPoly`, `expTruncPoly_eval_ne_zero`.
- Theorem 6.1: `schurProduct_eval_ne_zero_disk`.
- Section 6.2 and Theorem 3.5: `etaL1`, `multipartiteEdge`,
  `completeMultipartiteHypergraph`, `multipartiteDiffWeight`,
  `multiperm_eq_sum_matchingPoly_coeff`, `multiperm_ne_zero_of_slice_l1`.
- Theorem 1.5: `permanent_ne_zero_of_row_col_l1`.
-/

@[expose] public section

namespace Papers.arxiv_1601_07518

/-! ### 1. Hypergraph matching-polynomial zero-freeness -/

section MatchingPolyZeroFree

/-- A `d`-uniform hypergraph (`d ≥ 2`) on a finite vertex type has non-vanishing weighted matching
evaluation whenever the sum of edge-weight norms incident to every vertex is at most
`(d - 1) ^ (d - 1) / d ^ d`. -/
theorem matchingEval_ne_zero_of_inc_bound {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    (hd : 2 ≤ d) (H : TauCeti.UniformHypergraph d V) (w : Finset V → ℂ)
    (hw : ∀ v : V, ∑ e ∈ H.incEdges v, ‖w e‖ ≤ ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d) :
    H.matchingEval w ≠ 0 :=
  TauCeti.UniformHypergraph.matchingEval_ne_zero_of_finite hd H w hw

end MatchingPolyZeroFree

/-! ### 2. Barvinok constant and truncated exponential polynomial -/

section ExpTruncPoly

/-- The unique real solution `α = W₀(e⁻¹)` to `α * exp (1 + α) = 1`. -/
noncomputable def alphaBarvinok : ℝ :=
  Real.lambertW (Real.exp (-1))

/-- Definitional unfolding of `alphaBarvinok`. -/
theorem alphaBarvinok_def : alphaBarvinok = Real.lambertW (Real.exp (-1)) :=
  rfl

/-- `alphaBarvinok` is strictly positive. -/
theorem alphaBarvinok_pos : 0 < alphaBarvinok := by
  rw [alphaBarvinok_def]
  exact Real.lambertW_pos (Real.exp_pos (-1))

/-- Defining equation `alphaBarvinok * exp (1 + alphaBarvinok) = 1`. -/
theorem alphaBarvinok_mul_exp : alphaBarvinok * Real.exp (1 + alphaBarvinok) = 1 := by
  rw [alphaBarvinok_def]
  have hge : -Real.exp (-1) ≤ Real.exp (-1) := by linarith [Real.exp_pos (-1)]
  have hW : Real.lambertW (Real.exp (-1)) * Real.exp (Real.lambertW (Real.exp (-1))) =
      Real.exp (-1) := Real.lambertW_mul_exp hge
  rw [Real.exp_add]
  calc
    Real.lambertW (Real.exp (-1)) * (Real.exp 1 * Real.exp (Real.lambertW (Real.exp (-1)))) =
        Real.exp 1 *
          (Real.lambertW (Real.exp (-1)) * Real.exp (Real.lambertW (Real.exp (-1)))) := by
      ring
    _ = Real.exp 1 * Real.exp (-1) := by rw [hW]
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- `alphaBarvinok` is the unique real number satisfying `x * exp (1 + x) = 1`. -/
theorem alphaBarvinok_unique (x : ℝ) : x * Real.exp (1 + x) = 1 ↔ x = alphaBarvinok := by
  constructor
  · intro hx
    have hxpos : 0 < x := by
      by_contra hle
      push Not at hle
      have hnp : x * Real.exp (1 + x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
      linarith
    have hx_ge : (-1 : ℝ) ≤ x := by linarith
    have hge : -Real.exp (-1) ≤ Real.exp (-1) := by linarith [Real.exp_pos (-1)]
    have hmul : x * Real.exp x = Real.exp (-1) := by
      have h1 : Real.exp 1 * (x * Real.exp x) = 1 := by
        calc
          Real.exp 1 * (x * Real.exp x) = x * (Real.exp 1 * Real.exp x) := by ring
          _ = x * Real.exp (1 + x) := by rw [← Real.exp_add]
          _ = 1 := hx
      calc
        x * Real.exp x = Real.exp (-1) * (Real.exp 1 * (x * Real.exp x)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-1) * 1 := by rw [h1]
        _ = Real.exp (-1) := mul_one _
    rw [alphaBarvinok_def]
    exact ((Real.lambertW_eq_iff hge hx_ge).mpr hmul).symm
  · rintro rfl
    exact alphaBarvinok_mul_exp

/-- Tight decimal bounds `0.278 < alphaBarvinok < 0.279`. -/
theorem alphaBarvinok_bounds : 0.278 < alphaBarvinok ∧ alphaBarvinok < 0.279 := by
  have he1_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hge : -Real.exp (-1) ≤ Real.exp (-1) := by linarith [Real.exp_pos (-1)]
  have hlow_exp : Real.exp (0.278 : ℝ) ≤
      (∑ m ∈ Finset.range 4, (0.278 : ℝ) ^ m / (m.factorial : ℝ)) +
        (0.278 : ℝ) ^ 4 * (4 + 1) / ((4 : ℕ).factorial * (4 : ℝ)) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
  have hlow_sum : Real.exp (0.278 : ℝ) ≤ 1.32054 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hlow_exp
    linarith
  have hlow_prod : (0.278 : ℝ) * Real.exp (0.278 : ℝ) < Real.exp (-1) := by
    have hmul : (0.278 : ℝ) * Real.exp (0.278 : ℝ) * Real.exp 1 < 1 := by
      have h1 : (0.278 : ℝ) * Real.exp (0.278 : ℝ) < 0.278 * 1.32054 := by nlinarith
      nlinarith [Real.exp_pos (0.278 : ℝ)]
    have h2 : (0.278 : ℝ) * Real.exp (0.278 : ℝ) =
        ((0.278 : ℝ) * Real.exp (0.278 : ℝ) * Real.exp 1) * Real.exp (-1) := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h2]
    nlinarith [Real.exp_pos (-1)]
  have hhigh_sum : ∑ m ∈ Finset.range 4, (0.279 : ℝ) ^ m / (m.factorial : ℝ) ≤
      Real.exp (0.279 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hhigh_prod : Real.exp (-1) < (0.279 : ℝ) * Real.exp (0.279 : ℝ) := by
    have hlow_val : (1.32154 : ℝ) ≤ Real.exp (0.279 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial] at hhigh_sum
      linarith
    have hmul : (1 : ℝ) < (0.279 : ℝ) * Real.exp (0.279 : ℝ) * Real.exp 1 := by
      have h1 : (0.279 : ℝ) * 1.32154 ≤ (0.279 : ℝ) * Real.exp (0.279 : ℝ) := by nlinarith
      nlinarith [Real.exp_pos (0.279 : ℝ)]
    have h2 : (0.279 : ℝ) * Real.exp (0.279 : ℝ) =
        ((0.279 : ℝ) * Real.exp (0.279 : ℝ) * Real.exp 1) * Real.exp (-1) := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h2]
    nlinarith [Real.exp_pos (-1)]
  have hleft : (0.278 : ℝ) < alphaBarvinok := by
    have hmem1 : (0.278 : ℝ) * Real.exp (0.278 : ℝ) ∈ Set.Ici (-Real.exp (-1)) := by
      change -Real.exp (-1) ≤ (0.278 : ℝ) * Real.exp (0.278 : ℝ)
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.278) (Real.exp_pos (0.278 : ℝ)).le,
        Real.exp_pos (-1)]
    have hmem2 : Real.exp (-1) ∈ Set.Ici (-Real.exp (-1)) := hge
    have hlt := Real.lambertW_strictMonoOn hmem1 hmem2 hlow_prod
    rwa [Real.lambertW_mul_exp_self (by norm_num), ← alphaBarvinok_def] at hlt
  have hright : alphaBarvinok < (0.279 : ℝ) := by
    have hmem1 : Real.exp (-1) ∈ Set.Ici (-Real.exp (-1)) := hge
    have hmem2 : (0.279 : ℝ) * Real.exp (0.279 : ℝ) ∈ Set.Ici (-Real.exp (-1)) := by
      change -Real.exp (-1) ≤ (0.279 : ℝ) * Real.exp (0.279 : ℝ)
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.279) (Real.exp_pos (0.279 : ℝ)).le,
        Real.exp_pos (-1)]
    have hlt := Real.lambertW_strictMonoOn hmem1 hmem2 hhigh_prod
    rwa [Real.lambertW_mul_exp_self (by norm_num), ← alphaBarvinok_def] at hlt
  exact ⟨hleft, hright⟩

/-- The `n`-th Taylor truncation `∑ k ≤ n, (k!)⁻¹ X ^ k` of the complex exponential function. -/
noncomputable def expTruncPoly (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((k.factorial : ℂ)⁻¹) * Polynomial.X ^ k

/-- Definitional unfolding of `expTruncPoly`. -/
theorem expTruncPoly_def (n : ℕ) :
    expTruncPoly n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((k.factorial : ℂ)⁻¹) * Polynomial.X ^ k :=
  rfl

/-- Coefficient formula for `expTruncPoly n`. -/
@[simp, grind =]
theorem coeff_expTruncPoly (n k : ℕ) :
    (expTruncPoly n).coeff k = if k ≤ n then (k.factorial : ℂ)⁻¹ else 0 := by
  rw [expTruncPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right hjk.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot),
      ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hkj ↦ ?_
    exact hkn (hkj ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Evaluation formula for `expTruncPoly n`. -/
theorem eval_expTruncPoly (n : ℕ) (z : ℂ) :
    (expTruncPoly n).eval z = ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ) := by
  rw [expTruncPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    div_eq_inv_mul]

/-- The degree of `expTruncPoly n` is at most `n`. -/
theorem natDegree_expTruncPoly_le (n : ℕ) : (expTruncPoly n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_expTruncPoly, ite_eq_right (not_le_of_gt hk)]

/-- The truncated exponential polynomial `expTruncPoly n` has no zeros on `{z : ℂ | ‖z‖ ≤ α * n}`.
-/
theorem expTruncPoly_eval_ne_zero (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ alphaBarvinok * (n : ℝ)) :
    (expTruncPoly n).eval z ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eval_expTruncPoly]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let w : ℂ := z / (n : ℂ)
    have hzw : z = (n : ℂ) * w := by
      dsimp [w]; field_simp [hn_ne]
    have hw_le_alpha : ‖w‖ ≤ alphaBarvinok := by
      dsimp [w]
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn_pos]
      exact hz
    have hw_lt_one : ‖w‖ < 1 := lt_of_le_of_lt hw_le_alpha (by linarith [alphaBarvinok_bounds.2])
    have hw_le_one : ‖w‖ ≤ 1 := hw_lt_one.le
    have hsumC : Summable (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) :=
      NormedSpace.expSeries_div_summable z
    have hexpC : Complex.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    have hsplitC := hsumC.sum_add_tsum_nat_add (n + 1)
    rw [← hexpC, ← eval_expTruncPoly n z] at hsplitC
    have hdiffC : Complex.exp z - (expTruncPoly n).eval z =
        ∑' j : ℕ, z ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℂ) :=
      (eq_sub_of_add_eq' hsplitC).symm
    have hrem : 1 - Complex.exp (-z) * (expTruncPoly n).eval z =
        Complex.exp (-z) * (Complex.exp z - (expTruncPoly n).eval z) := by
      rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hsumR_full : Summable (fun k : ℕ ↦ (n : ℝ) ^ k / (k.factorial : ℝ)) :=
      NormedSpace.expSeries_div_summable (n : ℝ)
    have hsumR_tail : Summable (fun j : ℕ ↦
        (n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ)) :=
      hsumR_full.comp_injective (add_left_injective (n + 1))
    let tailTerm : ℕ → ℂ := fun j ↦
      (n : ℂ) ^ (j + (n + 1)) * w ^ (j + 1) / ((j + (n + 1)).factorial : ℂ)
    have htail_bound : ∀ j : ℕ,
        ‖tailTerm j‖ ≤ (n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) := fun j ↦ by
      dsimp [tailTerm]
      rw [norm_div, norm_mul, Complex.norm_pow, Complex.norm_pow, Complex.norm_natCast,
        Complex.norm_natCast]
      have hw_pow : ‖w‖ ^ (j + 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw_le_one
      have hnum : (n : ℝ) ^ (j + (n + 1)) * ‖w‖ ^ (j + 1) ≤ (n : ℝ) ^ (j + (n + 1)) :=
        mul_le_of_le_one_right (pow_nonneg hn_pos.le _) hw_pow
      exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    have hsumC_tail : Summable tailTerm := Summable.of_norm_bounded hsumR_tail htail_bound
    have hterm_eq : ∀ j : ℕ,
        z ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℂ) = w ^ n * tailTerm j := fun j ↦ by
      dsimp [tailTerm]
      rw [hzw, mul_pow]
      have hpow : w ^ (j + (n + 1)) = w ^ n * w ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      ring
    have htsum_eq : Complex.exp z - (expTruncPoly n).eval z = w ^ n * ∑' j : ℕ, tailTerm j := by
      rw [hdiffC, tsum_congr hterm_eq, tsum_mul_left]
    have hpref : Complex.exp (-z) * w ^ n =
        (w * Complex.exp (1 - w)) ^ n * Complex.exp (-(n : ℂ)) := by
      rw [hzw, mul_pow, ← Complex.exp_nat_mul, mul_comm (Complex.exp _), mul_assoc,
        ← Complex.exp_add]
      congr 2
      ring
    have hwexp : ‖w * Complex.exp (1 - w)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.one_re]
      have hre : 1 - w.re ≤ 1 + ‖w‖ := by
        have habs : -w.re ≤ ‖w‖ := (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)
        linarith
      calc
        ‖w‖ * Real.exp (1 - w.re) ≤ ‖w‖ * Real.exp (1 + ‖w‖) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg w)
        _ ≤ alphaBarvinok * Real.exp (1 + alphaBarvinok) := by
          gcongr
          exact alphaBarvinok_pos.le
        _ = 1 := alphaBarvinok_mul_exp
    have htail_lt : ∑' j : ℕ, (n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) <
        Real.exp (n : ℝ) := by
      have hexpR : Real.exp (n : ℝ) = ∑' k : ℕ, (n : ℝ) ^ k / (k.factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      have hsplitR := hsumR_full.sum_add_tsum_nat_add (n + 1)
      rw [← hexpR] at hsplitR
      have hsum_pos : (0 : ℝ) < ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) := by
        have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) := by
          calc
            (1 : ℝ) = (n : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) := by simp
            _ ≤ ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
              Finset.single_le_sum (f := fun k : ℕ ↦ (n : ℝ) ^ k / (k.factorial : ℝ))
                (fun k _ ↦ by positivity) h0
        linarith
      linarith
    have htail_norm : ‖∑' j : ℕ, tailTerm j‖ ≤
        ∑' j : ℕ, (n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) := by
      calc
        ‖∑' j : ℕ, tailTerm j‖ ≤ ∑' j : ℕ, ‖tailTerm j‖ :=
          norm_tsum_le_tsum_norm hsumC_tail.norm
        _ ≤ ∑' j : ℕ, (n : ℝ) ^ (j + (n + 1)) / ((j + (n + 1)).factorial : ℝ) :=
          hsumC_tail.norm.tsum_le_tsum htail_bound hsumR_tail
    have hlt_one : ‖1 - Complex.exp (-z) * (expTruncPoly n).eval z‖ < 1 := by
      rw [hrem, htsum_eq, ← mul_assoc, hpref, norm_mul, norm_mul, norm_pow, Complex.norm_exp,
        Complex.neg_re, Complex.natCast_re]
      have hpow_le : ‖w * Complex.exp (1 - w)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hwexp
      have hexp_pos : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
      calc
        ‖w * Complex.exp (1 - w)‖ ^ n * Real.exp (-(n : ℝ)) * ‖∑' j : ℕ, tailTerm j‖ ≤
            1 * Real.exp (-(n : ℝ)) * ‖∑' j : ℕ, tailTerm j‖ := by
          gcongr
        _ < Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) := by
          rw [one_mul]
          exact mul_lt_mul_of_pos_left (lt_of_le_of_lt htail_norm htail_lt) hexp_pos
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    intro hzero
    rw [hzero, mul_zero, sub_zero, norm_one] at hlt_one
    exact lt_irrefl 1 hlt_one

end ExpTruncPoly

/-! ### 3. Szegő's Schur-product zero-freeness on closed disks -/

section SzegoSchurDisk

/-- Szegő's Schur product zero-freeness theorem on closed disks: if `f` and `g` have degree at
most `n` and avoid zeros on `{z : ℂ | ‖z‖ ≤ r₁}` and `{z : ℂ | ‖z‖ ≤ r₂}` respectively (`0 < r₁`,
`0 < r₂`), then `Polynomial.schurProduct n f g` has no zeros on `{w : ℂ | ‖w‖ ≤ r₁ * r₂}`. -/
theorem schurProduct_eval_ne_zero_disk {n : ℕ} {f g : Polynomial ℂ} {r₁ r₂ : ℝ}
    (hf_deg : f.natDegree ≤ n) (hg_deg : g.natDegree ≤ n)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : ∀ z : ℂ, ‖z‖ ≤ r₁ → f.eval z ≠ 0)
    (hg : ∀ z : ℂ, ‖z‖ ≤ r₂ → g.eval z ≠ 0) :
    ∀ w : ℂ, ‖w‖ ≤ r₁ * r₂ → (Polynomial.schurProduct n f g).eval w ≠ 0 :=
  Polynomial.schurProduct_eval_ne_zero hf_deg hg_deg hr₁ hr₂ hf hg

end SzegoSchurDisk

/-! ### 4. Complete $d$-partite hypergraph and $\ell^1$ multi-permanent non-vanishing -/

section SliceL1

/-- The dimension-dependent $\ell^1$ slice threshold `α ^ (d - 1) * (d - 1) ^ (d - 1) / d ^ d`.
-/
noncomputable def etaL1 (d : ℕ) : ℝ :=
  alphaBarvinok ^ (d - 1) * ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d

/-- Definitional unfolding of `etaL1`. -/
theorem etaL1_def (d : ℕ) :
    etaL1 d = alphaBarvinok ^ (d - 1) * ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d :=
  rfl

/-- Alternative factored expression `(alphaBarvinok * (d - 1)) ^ (d - 1) / d ^ d` for `etaL1`. -/
theorem etaL1_eq_mul_pow (d : ℕ) :
    etaL1 d = (alphaBarvinok * ((d : ℝ) - 1)) ^ (d - 1) / (d : ℝ) ^ d := by
  rw [etaL1_def, mul_pow]

/-- `etaL1 d` is strictly positive for every `d ≥ 2`. -/
theorem etaL1_pos {d : ℕ} (hd : 2 ≤ d) : 0 < etaL1 d := by
  rw [etaL1_def]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (d : ℝ) := by linarith
  exact div_pos (mul_pos (pow_pos alphaBarvinok_pos _) (pow_pos h1 _)) (pow_pos h2 _)

/-- At `d = 2`, `etaL1 2 = alphaBarvinok / 4`. -/
theorem etaL1_two : etaL1 2 = alphaBarvinok / 4 := by
  rw [etaL1_def]
  norm_num

/-- The hyperedge `{ (k, idx k) | k : Fin d }` in the vertex set `Fin d × Fin n` associated to a
tensor index tuple `idx : Fin d → Fin n`. -/
def multipartiteEdge {d n : ℕ} (idx : Fin d → Fin n) : Finset (Fin d × Fin n) :=
  Finset.univ.image fun k : Fin d ↦ (k, idx k)

/-- Definitional unfolding of `multipartiteEdge`. -/
theorem multipartiteEdge_def {d n : ℕ} (idx : Fin d → Fin n) :
    multipartiteEdge idx = Finset.univ.image fun k : Fin d ↦ (k, idx k) :=
  rfl

/-- Membership characterization for `multipartiteEdge idx`. -/
@[simp, grind =]
theorem mem_multipartiteEdge_iff {d n : ℕ} (idx : Fin d → Fin n) (v : Fin d × Fin n) :
    v ∈ multipartiteEdge idx ↔ v.2 = idx v.1 := by
  rw [multipartiteEdge_def, Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩; rfl
  · intro hv
    refine ⟨v.1, Finset.mem_univ _, ?_⟩
    exact Prod.ext rfl hv.symm

/-- Every `multipartiteEdge idx` has cardinality `d`. -/
theorem card_multipartiteEdge {d n : ℕ} (idx : Fin d → Fin n) :
    (multipartiteEdge idx).card = d := by
  rw [multipartiteEdge_def, Finset.card_image_of_injective _ fun a b h ↦ (Prod.ext_iff.mp h).1,
    Finset.card_univ, Fintype.card_fin]

/-- The map `idx ↦ multipartiteEdge idx` is injective. -/
theorem multipartiteEdge_injective {d n : ℕ} :
    Function.Injective (multipartiteEdge (d := d) (n := n)) := fun idx₁ idx₂ h ↦ by
  funext k
  have hk : (k, idx₁ k) ∈ multipartiteEdge idx₂ :=
    h ▸ (mem_multipartiteEdge_iff idx₁ (k, idx₁ k)).mpr rfl
  simpa using (mem_multipartiteEdge_iff idx₂ (k, idx₁ k)).mp hk

/-- The complete `d`-partite `d`-uniform hypergraph on `Fin d × Fin n`, whose edges pick one
vertex from each part `{k} × Fin n`. -/
def completeMultipartiteHypergraph (d n : ℕ) : TauCeti.UniformHypergraph d (Fin d × Fin n) where
  edges := Finset.univ.image (multipartiteEdge (d := d) (n := n))
  edge_card e he := by
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he
    exact card_multipartiteEdge idx

/-- Definitional unfolding of `completeMultipartiteHypergraph`. -/
theorem completeMultipartiteHypergraph_def (d n : ℕ) :
    completeMultipartiteHypergraph d n =
      ⟨Finset.univ.image (multipartiteEdge (d := d) (n := n)), by
        intro e he
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he
        exact card_multipartiteEdge idx⟩ :=
  rfl

/-- Hyperedge set of `completeMultipartiteHypergraph d n`. -/
@[simp, grind =]
theorem edges_completeMultipartiteHypergraph (d n : ℕ) :
    (completeMultipartiteHypergraph d n).edges =
      Finset.univ.image (multipartiteEdge (d := d) (n := n)) :=
  rfl

/-- Membership characterization for `(completeMultipartiteHypergraph d n).edges`. -/
@[grind =]
theorem mem_completeMultipartiteHypergraph_edges_iff {d n : ℕ} {e : Finset (Fin d × Fin n)} :
    e ∈ (completeMultipartiteHypergraph d n).edges ↔
      ∃ idx : Fin d → Fin n, multipartiteEdge idx = e := by
  simp [edges_completeMultipartiteHypergraph]

/-- The shifted edge-weight function `Z idx - 1` on `Finset (Fin d × Fin n)`. -/
def multipartiteDiffWeight {d n : ℕ} (Z : (Fin d → Fin n) → ℂ)
    (e : Finset (Fin d × Fin n)) : ℂ :=
  ∑ idx : Fin d → Fin n, if multipartiteEdge idx = e then Z idx - 1 else 0

/-- Definitional unfolding of `multipartiteDiffWeight`. -/
theorem multipartiteDiffWeight_def {d n : ℕ} (Z : (Fin d → Fin n) → ℂ)
    (e : Finset (Fin d × Fin n)) :
    multipartiteDiffWeight Z e =
      ∑ idx : Fin d → Fin n, if multipartiteEdge idx = e then Z idx - 1 else 0 :=
  rfl

/-- On any edge `multipartiteEdge idx`, `multipartiteDiffWeight Z` evaluates to `Z idx - 1`. -/
@[simp, grind =]
theorem multipartiteDiffWeight_apply {d n : ℕ} (Z : (Fin d → Fin n) → ℂ) (idx : Fin d → Fin n) :
    multipartiteDiffWeight Z (multipartiteEdge idx) = Z idx - 1 := by
  rw [multipartiteDiffWeight_def]
  have hcongr : ∀ idx' : Fin d → Fin n,
      (if multipartiteEdge idx' = multipartiteEdge idx then Z idx' - 1 else 0) =
        if idx' = idx then Z idx' - 1 else 0 := fun idx' ↦ by
    simp only [multipartiteEdge_injective.eq_iff]
  rw [Finset.sum_congr rfl fun idx' _ ↦ hcongr idx', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ idx)]

private lemma sum_incEdges_completeMultipartite {d n : ℕ} {M : Type*} [AddCommMonoid M]
    (k : Fin d) (c : Fin n) (f : Finset (Fin d × Fin n) → M) :
    ∑ e ∈ (completeMultipartiteHypergraph d n).incEdges (k, c), f e =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c),
        f (multipartiteEdge idx) := by
  symm
  refine Finset.sum_bij (fun idx _ ↦ multipartiteEdge idx) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro idx hidx
    rw [Finset.mem_filter] at hidx
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff, mem_completeMultipartiteHypergraph_edges_iff,
      mem_multipartiteEdge_iff]
    exact ⟨⟨idx, rfl⟩, hidx.2.symm⟩
  · intro _ _ _ _ h
    exact multipartiteEdge_injective h
  · intro e he
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff,
      mem_completeMultipartiteHypergraph_edges_iff] at he
    obtain ⟨⟨idx, rfl⟩, hmem⟩ := he
    rw [mem_multipartiteEdge_iff] at hmem
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.symm⟩, rfl⟩

private lemma card_perm_filter_eq_on {n : ℕ} {S : Finset (Fin n)} {g : Fin n → Fin n}
    (hg : Set.InjOn g S) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, π i = g i).card =
      (n - S.card).factorial := by
  classical
  let T : Finset (Fin n) := S.image g
  have hT_card : T.card = S.card := Finset.card_image_of_injOn hg
  have heS_bij : Function.Bijective (fun i : {x : Fin n // x ∈ S} ↦
      (⟨g i.1, Finset.mem_image_of_mem g i.2⟩ : {y : Fin n // y ∈ T})) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (hg a.2 b.2 (congrArg Subtype.val hab))
    · simp only [Fintype.card_coe, hT_card]
  let eS : {x : Fin n // x ∈ S} ≃ {y : Fin n // y ∈ T} := Equiv.ofBijective _ heS_bij
  have hC_card : Fintype.card {x : Fin n // x ∉ S} = Fintype.card {y : Fin n // y ∉ T} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hT_card]
  let eC : {x : Fin n // x ∉ S} ≃ {y : Fin n // y ∉ T} := Fintype.equivOfCardEq hC_card
  let π₀ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eS eC).trans (Equiv.sumCompl (· ∈ T)))
  have hπ₀ : ∀ i ∈ S, π₀ i = g i := fun i hi ↦ by
    have heq : (Equiv.sumCompl (· ∈ S)).symm i = Sum.inl ⟨i, hi⟩ :=
      Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ S)) hi
    simp [π₀, heq, eS]
  let extendId : Equiv.Perm {x : Fin n // x ∉ S} → Equiv.Perm (Fin n) := fun ρ ↦
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr (Equiv.refl _) ρ).trans (Equiv.sumCompl (· ∈ S)))
  have hext_fix : ∀ ρ (i : Fin n), i ∈ S → extendId ρ i = i := fun ρ i hi ↦ by
    have heq : (Equiv.sumCompl (· ∈ S)).symm i = Sum.inl ⟨i, hi⟩ :=
      Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ S)) hi
    simp [extendId, heq]
  have hext_compl : ∀ ρ (x : {i : Fin n // i ∉ S}), extendId ρ x.1 = (ρ x).1 := fun ρ x ↦ by
    have heq : (Equiv.sumCompl (· ∈ S)).symm x.1 = Sum.inr x :=
      Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ S)) x.2
    simp [extendId, heq]
  have hcard_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, π i = g i).card =
      Fintype.card (Equiv.Perm {x : Fin n // x ∉ S}) := by
    rw [← Finset.card_univ]
    refine (Finset.card_bij (fun ρ _ ↦ π₀ * extendId ρ) ?_ ?_ ?_).symm
    · intro ρ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
      change π₀ (extendId ρ i) = g i
      rw [hext_fix ρ i hi, hπ₀ i hi]
    · intro ρ₁ _ ρ₂ _ hEq
      refine Equiv.ext fun x ↦ Subtype.ext ?_
      have hx := congrArg (fun π : Equiv.Perm (Fin n) ↦ (π₀⁻¹ * π) x.1) hEq
      simp only [← mul_assoc, inv_mul_cancel, one_mul] at hx
      rw [hext_compl ρ₁ x, hext_compl ρ₂ x] at hx
      exact hx
    · intro π hπ
      have hπS : ∀ i ∈ S, π i = g i := (Finset.mem_filter.mp hπ).2
      let τ : Equiv.Perm (Fin n) := π₀⁻¹ * π
      have hτ_fix : ∀ i ∈ S, τ i = i := fun i hi ↦ by
        dsimp [τ]
        rw [hπS i hi, ← hπ₀ i hi]
        exact π₀.symm_apply_apply i
      have hτ_compl : ∀ x : {i : Fin n // i ∉ S}, τ x.1 ∉ S := fun x hmem ↦ by
        have hfix := hτ_fix (τ x.1) hmem
        exact x.2 ((τ.injective hfix).symm ▸ hmem)
      let fC : {i : Fin n // i ∉ S} → {i : Fin n // i ∉ S} := fun x ↦ ⟨τ x.1, hτ_compl x⟩
      have hfC_inj : Function.Injective fC := fun x y hxy ↦
        Subtype.ext (τ.injective (congrArg Subtype.val hxy))
      let ρ : Equiv.Perm {i : Fin n // i ∉ S} :=
        Equiv.ofBijective fC (Finite.injective_iff_bijective.mp hfC_inj)
      refine ⟨ρ, Finset.mem_univ _, ?_⟩
      refine Equiv.ext fun i ↦ ?_
      rw [Equiv.Perm.mul_apply]
      by_cases hi : i ∈ S
      · rw [hext_fix ρ i hi, hπ₀ i hi, (hπS i hi).symm]
      · have heq : extendId ρ i = τ i := hext_compl ρ ⟨i, hi⟩
        rw [heq]
        dsimp [τ]
        exact π₀.apply_symm_apply (π i)
  rw [hcard_eq, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Exact combinatorial identity expressing `Z.permanent` in terms of the coefficients of
the matching polynomial of `completeMultipartiteHypergraph d n` with shifted edge weights
`multipartiteDiffWeight Z`. -/
theorem multiperm_eq_sum_matchingPoly_coeff {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    (Z : Hypermatrix d (Fin n) ℂ) :
    Z.permanent =
      ∑ k ∈ Finset.range (n + 1),
        ((n - k).factorial : ℂ) ^ (d - 1) *
          ((completeMultipartiteHypergraph d n).matchingPoly
            (multipartiteDiffWeight Z)).coeff k := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Hypermatrix.permanent_fin_zero, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.factorial_zero, Nat.cast_one, one_pow, one_mul,
      TauCeti.UniformHypergraph.coeff_matchingPoly]
    have hfilt : (completeMultipartiteHypergraph d 0).matchings.filter (fun M ↦ M.card = 0) =
        {∅} := by
      ext M
      rw [Finset.mem_filter, Finset.mem_singleton, TauCeti.UniformHypergraph.mem_matchings_iff]
      refine ⟨fun h ↦ Finset.card_eq_zero.mp h.2, fun h ↦ ?_⟩
      subst h
      exact ⟨TauCeti.UniformHypergraph.isMatching_iff_forall.mpr
        ⟨Finset.empty_subset _, by simp⟩, rfl⟩
    rw [hfilt]
    simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel, Hypermatrix.permanent_succ_eq_sum_perm]
  let H := completeMultipartiteHypergraph (m + 1) n
  let w := multipartiteDiffWeight Z
  let consPerm : (Fin m → Equiv.Perm (Fin n)) → (Fin (m + 1) → Equiv.Perm (Fin n)) :=
    fun τ ↦ Fin.cons (α := fun _ ↦ Equiv.Perm (Fin n)) 1 τ
  have hcons_eval : ∀ (τ : Fin m → Equiv.Perm (Fin n)) (i : Fin n),
      (Fin.cons i fun k ↦ τ k i) = fun r ↦ consPerm τ r i := fun τ i ↦ by
    funext r
    refine Fin.cases rfl (fun _ ↦ rfl) r
  have hprod_expand : ∀ τ : Fin m → Equiv.Perm (Fin n),
      (∏ i : Fin n, Z (Fin.cons i fun k ↦ τ k i)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ i ∈ S, (Z (fun r ↦ consPerm τ r i) - 1) := fun τ ↦ by
    have h1 : (∏ i : Fin n, Z (Fin.cons i fun k ↦ τ k i)) =
        ∏ i : Fin n, (1 + (Z (fun r ↦ consPerm τ r i) - 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hcons_eval τ i]; ring
    rw [h1, Finset.prod_one_add, Finset.powerset_univ]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := Finset.card)
      (fun S _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt]
  rw [Finset.sum_congr rfl fun τ _ ↦ hprod_expand τ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_comm, TauCeti.UniformHypergraph.coeff_matchingPoly]
  have hreidx :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ τ : Fin m → Equiv.Perm (Fin n), ∏ i ∈ S, (Z (fun r ↦ consPerm τ r i) - 1) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
          (Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))),
        ∏ i ∈ p.1, (Z (fun r ↦ consPerm p.2 r i) - 1) := by
    rw [Finset.sum_product]
  rw [hreidx]
  let mkMatching : Finset (Fin n) → (Fin m → Equiv.Perm (Fin n)) →
      Finset (Finset (Fin (m + 1) × Fin n)) := fun S τ ↦
    S.image fun i ↦ multipartiteEdge (fun r ↦ consPerm τ r i)
  have hmk_disj : ∀ (τ : Fin m → Equiv.Perm (Fin n)) {i₁ i₂ : Fin n}, i₁ ≠ i₂ →
      Disjoint (multipartiteEdge (fun r ↦ consPerm τ r i₁))
        (multipartiteEdge (fun r ↦ consPerm τ r i₂)) := by
    intro τ i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_multipartiteEdge_iff] at hv₁ hv₂
    exact hne ((consPerm τ v.1).injective (hv₁.symm.trans hv₂))
  have hmk_inj : ∀ τ : Fin m → Equiv.Perm (Fin n),
      Function.Injective (fun i : Fin n ↦ multipartiteEdge (fun r ↦ consPerm τ r i)) := by
    intro τ i₁ i₂ h
    have h0 := congr_fun (multipartiteEdge_injective h) 0
    simpa [consPerm] using h0
  have hmk_mem : ∀ p ∈ (Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
        (Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))),
      mkMatching p.1 p.2 ∈ H.matchings.filter (fun M ↦ M.card = k) := by
    rintro ⟨S, τ⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hS, _⟩
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    refine Finset.mem_filter.mpr ⟨TauCeti.UniformHypergraph.mem_matchings_iff.mpr
      (TauCeti.UniformHypergraph.isMatching_iff_forall.mpr ⟨?_, ?_⟩), ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact mem_completeMultipartiteHypergraph_edges_iff.mpr ⟨_, rfl⟩
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp he₂
      exact hmk_disj τ fun h ↦
        hne (congrArg (fun i ↦ multipartiteEdge (fun r ↦ consPerm τ r i)) h)
    · rw [Finset.card_image_of_injective _ (hmk_inj τ), hScard]
  have hprod_eq : ∀ (S : Finset (Fin n)) (τ : Fin m → Equiv.Perm (Fin n)),
      (∏ i ∈ S, (Z (fun r ↦ consPerm τ r i) - 1)) =
        ∏ e ∈ mkMatching S τ, w e := fun S τ ↦ by
    symm
    rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hmk_inj τ h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact multipartiteDiffWeight_apply Z (fun r ↦ consPerm τ r i)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
      (Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))))
    (t := H.matchings.filter (fun M ↦ M.card = k))
    (g := fun p ↦ mkMatching p.1 p.2) hmk_mem
    (f := fun p ↦ ∏ i ∈ p.1, (Z (fun r ↦ consPerm p.2 r i) - 1))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hM_match : H.IsMatching M :=
    TauCeti.UniformHypergraph.mem_matchings_iff.mp (Finset.mem_filter.mp hM).1
  have hM_card : M.card = k := (Finset.mem_filter.mp hM).2
  have hM_sub : M ⊆ H.edges := (TauCeti.UniformHypergraph.isMatching_iff_forall.mp hM_match).1
  have hM_pw : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ :=
    (TauCeti.UniformHypergraph.isMatching_iff_forall.mp hM_match).2
  have hconst : ∀ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
        (Finset.univ : Finset (Fin m → Equiv.Perm (Fin n)))).filter
        (fun p ↦ mkMatching p.1 p.2 = M),
      (∏ i ∈ p.1, (Z (fun r ↦ consPerm p.2 r i) - 1)) = ∏ e ∈ M, w e := by
    rintro ⟨S, τ⟩ hp
    rw [hprod_eq, (Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let chooseIdx : Finset (Fin (m + 1) × Fin n) → (Fin (m + 1) → Fin n) := fun e ↦
    if h : ∃ idx : Fin (m + 1) → Fin n, multipartiteEdge idx = e then Classical.choose h
    else fun _ ↦ ⟨0, hn⟩
  have hchooseIdx : ∀ e ∈ M, multipartiteEdge (chooseIdx e) = e := fun e he ↦ by
    have hex : ∃ idx : Fin (m + 1) → Fin n, multipartiteEdge idx = e :=
      mem_completeMultipartiteHypergraph_edges_iff.mp (hM_sub he)
    dsimp [chooseIdx]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hmem_e : ∀ e ∈ M, ∀ (r : Fin (m + 1)) (c : Fin n),
      (r, c) ∈ e ↔ c = chooseIdx e r := fun e he r c ↦ by
    conv_lhs => rw [← hchooseIdx e he]
    exact mem_multipartiteEdge_iff (chooseIdx e) (r, c)
  let S_M : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ∃ e ∈ M, (0, i) ∈ e
  have hSM_card : S_M.card = k := by
    rw [← hM_card]
    symm
    refine Finset.card_bij (fun e _ ↦ chooseIdx e 0) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e, he, (hmem_e e he 0 (chooseIdx e 0)).mpr rfl⟩
    · intro e₁ he₁ e₂ he₂ h0
      by_contra hne
      have hdisj := hM_pw e₁ he₁ e₂ he₂ hne
      exact Finset.disjoint_left.mp hdisj ((hmem_e e₁ he₁ 0 (chooseIdx e₁ 0)).mpr rfl)
        ((hmem_e e₂ he₂ 0 (chooseIdx e₁ 0)).mpr h0)
    · intro i hi
      obtain ⟨e, he, hmem0⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨e, he, ((hmem_e e he 0 i).mp hmem0).symm⟩
  have hfib_iff : ∀ (S : Finset (Fin n)) (τ : Fin m → Equiv.Perm (Fin n)),
      mkMatching S τ = M ↔
        S = S_M ∧ ∀ j : Fin m, ∀ e ∈ M, τ j (chooseIdx e 0) = chooseIdx e j.succ := by
    intro S τ
    constructor
    · intro hEq
      have hS_eq : S = S_M := by
        ext i
        rw [Finset.mem_filter]
        constructor
        · intro hi
          refine ⟨Finset.mem_univ _, multipartiteEdge (fun r ↦ consPerm τ r i), ?_, ?_⟩
          · rw [← hEq]; exact Finset.mem_image_of_mem _ hi
          · rw [mem_multipartiteEdge_iff]; simp [consPerm]
        · rintro ⟨_, e, he, hmem0⟩
          rw [← hEq, Finset.mem_image] at he
          obtain ⟨i', hi', rfl⟩ := he
          rw [mem_multipartiteEdge_iff] at hmem0
          have hieq : i = i' := by simpa [consPerm] using hmem0
          exact hieq ▸ hi'
      refine ⟨hS_eq, fun j e he ↦ ?_⟩
      have he_img : e ∈ mkMatching S τ := hEq.symm ▸ he
      rw [Finset.mem_image] at he_img
      obtain ⟨i, _, hie⟩ := he_img
      have hid := multipartiteEdge_injective ((hchooseIdx e he).trans hie.symm)
      have h0 : chooseIdx e 0 = i := by simpa [consPerm] using congr_fun hid 0
      have hjs : chooseIdx e j.succ = τ j i := by simpa [consPerm] using congr_fun hid j.succ
      rw [h0, hjs]
    · rintro ⟨rfl, hτ⟩
      ext e
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨e₀, he₀, hmem0⟩ := (Finset.mem_filter.mp hi).2
        have hi0 : i = chooseIdx e₀ 0 := (hmem_e e₀ he₀ 0 i).mp hmem0
        have heq_idx : (fun r ↦ consPerm τ r i) = chooseIdx e₀ := by
          funext r
          refine Fin.cases ?_ (fun j ↦ ?_) r
          · simp [consPerm, hi0]
          · simp [consPerm, hi0, hτ j e₀ he₀]
        rwa [heq_idx, hchooseIdx e₀ he₀]
      · intro he
        refine ⟨chooseIdx e 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he,
          (hmem_e e he 0 (chooseIdx e 0)).mpr rfl⟩, ?_⟩
        have heq_idx : (fun r ↦ consPerm τ r (chooseIdx e 0)) = chooseIdx e := by
          funext r
          refine Fin.cases ?_ (fun j ↦ ?_) r
          · simp [consPerm]
          · simp [consPerm, hτ j e he]
        rw [heq_idx, hchooseIdx e he]
  let edgeOf : Fin n → Finset (Fin (m + 1) × Fin n) := fun i ↦
    if h : ∃ e ∈ M, (0, i) ∈ e then Classical.choose h else ∅
  have hedgeOf : ∀ i ∈ S_M, edgeOf i ∈ M ∧ (0, i) ∈ edgeOf i := fun i hi ↦ by
    have hex : ∃ e ∈ M, (0, i) ∈ e := (Finset.mem_filter.mp hi).2
    dsimp [edgeOf]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hedgeOf_eq : ∀ e ∈ M, edgeOf (chooseIdx e 0) = e := fun e he ↦ by
    have hi : chooseIdx e 0 ∈ S_M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, (hmem_e e he 0 (chooseIdx e 0)).mpr rfl⟩
    obtain ⟨he', hmem'⟩ := hedgeOf (chooseIdx e 0) hi
    by_contra hne
    exact Finset.disjoint_left.mp (hM_pw _ he' _ he hne) hmem'
      ((hmem_e e he 0 (chooseIdx e 0)).mpr rfl)
  let targ : Fin m → Fin n → Fin n := fun j i ↦ chooseIdx (edgeOf i) j.succ
  have htarg_inj : ∀ j : Fin m, Set.InjOn (targ j) S_M := fun j i₁ hi₁ i₂ hi₂ heq ↦ by
    obtain ⟨he₁, hmem₁⟩ := hedgeOf i₁ hi₁
    obtain ⟨he₂, hmem₂⟩ := hedgeOf i₂ hi₂
    have hsame : edgeOf i₁ = edgeOf i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hM_pw _ he₁ _ he₂ hne)
        ((hmem_e _ he₁ j.succ (targ j i₁)).mpr rfl)
        ((hmem_e _ he₂ j.succ (targ j i₁)).mpr heq)
    have h0₁ : i₁ = chooseIdx (edgeOf i₁) 0 := (hmem_e _ he₁ 0 i₁).mp hmem₁
    have h0₂ : i₂ = chooseIdx (edgeOf i₂) 0 := (hmem_e _ he₂ 0 i₂).mp hmem₂
    rw [h0₁, h0₂, hsame]
  have hτ_iff : ∀ (τ : Fin m → Equiv.Perm (Fin n)) (j : Fin m),
      (∀ e ∈ M, τ j (chooseIdx e 0) = chooseIdx e j.succ) ↔
        ∀ i ∈ S_M, τ j i = targ j i := fun τ j ↦ by
    constructor
    · intro h i hi
      obtain ⟨he, hmem⟩ := hedgeOf i hi
      have hi0 : i = chooseIdx (edgeOf i) 0 := (hmem_e _ he 0 i).mp hmem
      nth_rw 1 [hi0]
      exact h (edgeOf i) he
    · intro h e he
      have hi : chooseIdx e 0 ∈ S_M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, (hmem_e e he 0 (chooseIdx e 0)).mpr rfl⟩
      have h1 := h (chooseIdx e 0) hi
      dsimp [targ] at h1
      rwa [hedgeOf_eq e he] at h1
  let permFib : Fin m → Finset (Equiv.Perm (Fin n)) := fun j ↦
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ S_M, π i = targ j i
  have hfib_card :
      (((Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
          (Finset.univ : Finset (Fin m → Equiv.Perm (Fin n)))).filter
          (fun p ↦ mkMatching p.1 p.2 = M)).card =
        (Fintype.piFinset permFib).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨S, τ⟩ hp
      rw [Finset.mem_filter] at hp
      obtain ⟨_, hτ⟩ := (hfib_iff S τ).mp hp.2
      exact Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hτ_iff τ j).mp (hτ j)⟩
    · rintro ⟨S₁, τ₁⟩ hp₁ ⟨S₂, τ₂⟩ hp₂ hτeq
      rw [Finset.mem_filter] at hp₁ hp₂
      have h1 := ((hfib_iff S₁ τ₁).mp hp₁.2).1
      have h2 := ((hfib_iff S₂ τ₂).mp hp₂.2).1
      exact Prod.ext (h1.trans h2.symm) hτeq
    · intro τ hτ
      have hτ' : ∀ j : Fin m, ∀ e ∈ M, τ j (chooseIdx e 0) = chooseIdx e j.succ := fun j ↦
        (hτ_iff τ j).mpr (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hτ j)).2
      refine ⟨(S_M, τ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSM_card⟩, Finset.mem_univ _⟩,
        (hfib_iff S_M τ).mpr ⟨rfl, hτ'⟩⟩, rfl⟩
  rw [hfib_card, Fintype.card_piFinset]
  have hprod_card : ∏ j : Fin m, (permFib j).card = (n - k).factorial ^ m := by
    have hfac : ∀ j : Fin m, (permFib j).card = (n - k).factorial := fun j ↦ by
      rw [← hSM_card]
      exact card_perm_filter_eq_on (htarg_inj j)
    rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hprod_card]
  norm_cast

/-- **Multidimensional permanent $\ell^1$ zero-free theorem**: for `d ≥ 2`, a `d`-dimensional
`n × ⋯ × n` complex hypermatrix `Z` whose slicewise $\ell^1$-distance to the all-ones hypermatrix
is at most `etaL1 d * n ^ (d - 1)` has `Z.permanent ≠ 0`. -/
theorem multiperm_ne_zero_of_slice_l1 {d n : ℕ} (hd : 2 ≤ d) (Z : Hypermatrix d (Fin n) ℂ)
    (hZ : ∀ (k : Fin d) (c : Fin n),
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
        etaL1 d * (n : ℝ) ^ (d - 1)) :
    Z.permanent ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Hypermatrix.permanent_fin_zero]
    exact one_ne_zero
  · have hd1 : 1 ≤ d := by omega
    have hd_pos : 0 < d := hd1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hα_pos : 0 < alphaBarvinok := alphaBarvinok_pos
    let H := completeMultipartiteHypergraph d n
    let w := multipartiteDiffWeight Z
    let f : Polynomial ℂ := H.matchingPoly w
    have hf_deg : f.natDegree ≤ n := by
      have hmul : f.natDegree * d ≤ Fintype.card (Fin d × Fin n) :=
        TauCeti.UniformHypergraph.natDegree_matchingPoly_mul_le_card H w
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm d n] at hmul
      exact Nat.le_of_mul_le_mul_right hmul hd_pos
    let r₁ : ℝ := (alphaBarvinok * (n : ℝ))⁻¹ ^ (d - 1)
    let r₂ : ℝ := alphaBarvinok * (n : ℝ)
    have hr₁_pos : 0 < r₁ := pow_pos (inv_pos.mpr (mul_pos hα_pos hn_pos)) _
    have hr₂_pos : 0 < r₂ := mul_pos hα_pos hn_pos
    have hf_nz : ∀ z : ℂ, ‖z‖ ≤ r₁ → f.eval z ≠ 0 := fun z hz ↦ by
      refine TauCeti.UniformHypergraph.eval_matchingPoly_ne_zero_of_finite hd H w fun v ↦ ?_
      rcases v with ⟨k, c⟩
      have hsum_w : ∑ e ∈ H.incEdges (k, c), ‖w e‖ =
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ := by
        rw [sum_incEdges_completeMultipartite k c fun e ↦ ‖w e‖]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        dsimp [w]
        rw [multipartiteDiffWeight_apply, norm_sub_rev]
      rw [hsum_w]
      have hmul_le : ‖z‖ *
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
          r₁ * (etaL1 d * (n : ℝ) ^ (d - 1)) :=
        mul_le_mul hz (hZ k c) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hr₁_pos.le
      refine hmul_le.trans_eq ?_
      dsimp [r₁]
      rw [etaL1_def, inv_pow, mul_pow]
      have hα_ne : alphaBarvinok ^ (d - 1) ≠ 0 := pow_ne_zero _ hα_pos.ne'
      have hn_ne : (n : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
      field_simp [hα_ne, hn_ne]
    let g : Polynomial ℂ := expTruncPoly n
    have hg_deg : g.natDegree ≤ n := natDegree_expTruncPoly_le n
    have hg_nz : ∀ z : ℂ, ‖z‖ ≤ r₂ → g.eval z ≠ 0 := fun z hz ↦ expTruncPoly_eval_ne_zero n hz
    obtain ⟨hh_deg, hh_nz⟩ := Polynomial.natIterate_schurProduct_eval_ne_zero (k := d - 1)
      hf_deg hg_deg hr₁_pos hr₂_pos hf_nz hg_nz
    let h : Polynomial ℂ := (fun p ↦ Polynomial.schurProduct n p g)^[d - 1] f
    have h1_le : ‖(1 : ℂ)‖ ≤ r₁ * r₂ ^ (d - 1) := by
      rw [norm_one]
      dsimp [r₁, r₂]
      rw [← mul_pow, inv_mul_cancel₀ (mul_pos hα_pos hn_pos).ne', one_pow]
    have hh1_ne : h.eval 1 ≠ 0 := hh_nz 1 h1_le
    have hh1_eq : h.eval 1 =
        ((n.factorial : ℂ)⁻¹) ^ (d - 1) * Z.permanent := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hh_deg)]
      simp_rw [one_pow, mul_one]
      rw [multiperm_eq_sum_matchingPoly_coeff hd1 n Z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_natIterate_schurProduct n (d - 1) f g hkn]
      dsimp [g]
      rw [coeff_expTruncPoly, ite_eq_left hkn]
      have hch_nat : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial hkn
      have hch_C : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
          (n.factorial : ℂ) := by exact_mod_cast hch_nat
      have hch_ne : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hratio : (k.factorial : ℂ)⁻¹ / (n.choose k : ℂ) =
          ((n - k).factorial : ℂ) / (n.factorial : ℂ) := by
        field_simp [hch_ne, hkf_ne, hnf_ne]
        linear_combination -hch_C
      rw [div_eq_mul_inv (f.coeff k * ((k.factorial : ℂ)⁻¹) ^ (d - 1)), ← inv_pow, mul_assoc,
        ← mul_pow, ← div_eq_mul_inv, hratio, div_pow, inv_pow]
      ring
    rw [hh1_eq] at hh1_ne
    exact right_ne_zero_of_mul hh1_ne

end SliceL1

/-! ### 5. Matrix permanent $\ell^1$ non-vanishing -/

section MatrixPermanentL1

/-- **Matrix permanent $\ell^1$ zero-free theorem**: an `n × n` complex matrix `Z` whose rows
and columns each lie within $\ell^1$-distance `alphaBarvinok * n / 4` of the all-ones vector has
`Z.permanent ≠ 0`. -/
theorem permanent_ne_zero_of_row_col_l1 {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) :
    Z.permanent ≠ 0 := by
  let A : Hypermatrix 2 (Fin n) ℂ := fun idx ↦ Z (idx 0) (idx 1)
  rw [← Hypermatrix.permanent_fin_two Z]
  refine multiperm_ne_zero_of_slice_l1 (le_refl 2) A fun k c ↦ ?_
  rw [etaL1_two, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  have hbound : alphaBarvinok / 4 * (n : ℝ) = alphaBarvinok * (n : ℝ) / 4 := by ring
  rw [hbound]
  fin_cases k
  · change ∑ idx ∈ Finset.univ.filter (fun idx : Fin 2 → Fin n ↦ idx 0 = c), ‖1 - A idx‖ ≤
      alphaBarvinok * (n : ℝ) / 4
    have hsum :
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin 2 → Fin n ↦ idx 0 = c), ‖1 - A idx‖ =
          ∑ j : Fin n, ‖1 - Z c j‖ := by
      symm
      refine Finset.sum_bij (fun j _ r ↦ if r = 0 then c else j) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro j₁ _ j₂ _ heq
        simpa using congr_fun heq 1
      · intro idx hidx
        have hid0 : idx 0 = c := (Finset.mem_filter.mp hidx).2
        refine ⟨idx 1, Finset.mem_univ _, funext fun r ↦ ?_⟩
        fin_cases r
        · simpa using hid0.symm
        · rfl
      · intro j _
        rfl
    rw [hsum]
    exact hrow c
  · change ∑ idx ∈ Finset.univ.filter (fun idx : Fin 2 → Fin n ↦ idx 1 = c), ‖1 - A idx‖ ≤
      alphaBarvinok * (n : ℝ) / 4
    have hsum :
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin 2 → Fin n ↦ idx 1 = c), ‖1 - A idx‖ =
          ∑ i : Fin n, ‖1 - Z i c‖ := by
      symm
      refine Finset.sum_bij (fun i _ r ↦ if r = 0 then i else c) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro i₁ _ i₂ _ heq
        simpa using congr_fun heq 0
      · intro idx hidx
        have hid1 : idx 1 = c := (Finset.mem_filter.mp hidx).2
        refine ⟨idx 0, Finset.mem_univ _, funext fun r ↦ ?_⟩
        fin_cases r
        · rfl
        · simpa using hid1.symm
      · intro i _
        rfl
    rw [hsum]
    exact hcol c

end MatrixPermanentL1

end Papers.arxiv_1601_07518
