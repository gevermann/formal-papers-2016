module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, G Naga Raju, "An Improved
   Non-linear Weights for Seventh-Order WENO Scheme", arXiv:1611.06755v1,
   https://arxiv.org/abs/1611.06755v1. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_1611_06755.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seventh-Order WENO Reconstruction and Sufficient Accuracy Conditions

Formalization of Section 2 and Subsection 2.1 of Rathan and Naga Raju (`arXiv:1611.06755v1`):

1. **Shu–Osher implicit flux relation (Eq. (4))**: `hasDerivAt_cellAvg_flux` differentiates the
   sliding cell average `NumericalAnalysis.weno5CellAvg` to recover
   `(h(x + Δx/2) - h(x - Δx/2)) / Δx`.
2. **Cubic sub-stencil reconstruction polynomials, ideal weights, and convex reconstruction
   (Eqs. (6)–(8))**: `intervalIntegral_weno7SubPoly`, `weno7SubPoly_eval_half`,
   `sum_weno7IdealWeight_mul_fluxCand`, `weno7Recon_idealWeight`, constant reproduction, shift
   equivariance (`weno7FluxCand_const`, `weno7FluxCand_add_const`, `weno7LinearFlux_const`,
   `weno7LinearFlux_add_const`, `weno7Recon_const`, `weno7Recon_add_const`), exact deviation
   identity `weno7Recon_sub_linearFlux`, and degree-`≤ 7` polynomial derivative recovery
   `weno7LinearFlux_diff_poly`.
3. **Asymptotic accuracy and sufficient weight condition (Eq. (9))**:
   quartic candidate cell-average expansions `weno7FluxCand_cellAvg_taylor_isBigO`, seventh-order
   optimal linear cell-average expansion `weno7LinearFlux_cellAvg_taylor_isBigO`, seventh-order
   point-value flux difference accuracy `weno7LinearFlux_diff_taylor_isBigO`, and the fourth-order
   weight convergence sufficient condition `weno7_sufficient_cond`.

## Main declarations

- `Papers.arxiv_1611_06755.hasDerivAt_cellAvg_flux`
- `Papers.arxiv_1611_06755.intervalIntegral_weno7SubPoly`
- `Papers.arxiv_1611_06755.weno7SubPoly_eval_half`
- `Papers.arxiv_1611_06755.sum_weno7IdealWeight_mul_fluxCand`
- `Papers.arxiv_1611_06755.weno7Recon_idealWeight`
- `Papers.arxiv_1611_06755.weno7FluxCand_const`, `weno7FluxCand_add_const`
- `Papers.arxiv_1611_06755.weno7LinearFlux_const`, `weno7LinearFlux_add_const`
- `Papers.arxiv_1611_06755.weno7Recon_const`, `weno7Recon_add_const`
- `Papers.arxiv_1611_06755.weno7Recon_sub_linearFlux`
- `Papers.arxiv_1611_06755.weno7LinearFlux_diff_poly`
- `Papers.arxiv_1611_06755.weno7FluxCand_cellAvg_taylor_isBigO`
- `Papers.arxiv_1611_06755.weno7LinearFlux_cellAvg_taylor_isBigO`
- `Papers.arxiv_1611_06755.weno7LinearFlux_diff_taylor_isBigO`
- `Papers.arxiv_1611_06755.weno7_sufficient_cond`

## Source correspondence

- `arxiv.tex` (`arXiv:1611.06755v1`): Section 2 and Subsection 2.1 (lines 254–369,
  Eqs. (4)–(9)).
-/

public section

noncomputable section

namespace Papers.arxiv_1611_06755

open Filter Topology Polynomial NumericalAnalysis

/-! ### 1. Shu–Osher Implicit Flux Derivative (Eq. (4)) -/

/-- **Shu–Osher Lemma 2.1** (Eq. (4)): if `h : ℝ → ℝ` is continuous and `dx ≠ 0`, then the sliding
cell average `y ↦ NumericalAnalysis.weno5CellAvg h y dx` has derivative
`(h (x + dx / 2) - h (x - dx / 2)) / dx` at `x`. -/
theorem hasDerivAt_cellAvg_flux {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    HasDerivAt (fun y ↦ weno5CellAvg h y dx) ((h (x + dx / 2) - h (x - dx / 2)) / dx) x :=
  hasDerivAt_weno5CellAvg hh x hdx

/-! ### 2. Cubic Sub-Stencil Polynomials, Ideal Weights, and Polynomial Consistency -/

private theorem integral_cubic_eval (c₀ c₁ c₂ c₃ a b : ℝ) :
    ∫ η in a..b, (c₀ + c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4) -
        (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4) := by
  let F : ℝ → ℝ := fun η ↦ c₀ * η + c₁ / 2 * η ^ 2 + c₂ / 3 * η ^ 3 + c₃ / 4 * η ^ 4
  have hderiv : ∀ η ∈ Set.uIcc a b,
      HasDerivAt F (c₀ + c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3) η := fun η _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ c₀ * t) (c₀ * 1) η :=
      (hasDerivAt_id η).const_mul c₀
    have hd2 : HasDerivAt (fun t : ℝ ↦ c₁ / 2 * t ^ 2) (c₁ / 2 * (2 * η ^ 1)) η :=
      (hasDerivAt_pow 2 η).const_mul (c₁ / 2)
    have hd3 : HasDerivAt (fun t : ℝ ↦ c₂ / 3 * t ^ 3) (c₂ / 3 * (3 * η ^ 2)) η :=
      (hasDerivAt_pow 3 η).const_mul (c₂ / 3)
    have hd4 : HasDerivAt (fun t : ℝ ↦ c₃ / 4 * t ^ 4) (c₃ / 4 * (4 * η ^ 3)) η :=
      (hasDerivAt_pow 4 η).const_mul (c₃ / 4)
    convert ((hd1.add hd2).add hd3).add hd4 using 1
    ring
  have hint : IntervalIntegrable (fun η : ℝ ↦ c₀ + c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3)
      MeasureTheory.volume a b := by
    have hc0 : Continuous (fun _ : ℝ ↦ c₀) := continuous_const
    have hc1 : Continuous (fun η : ℝ ↦ c₁ * η) := continuous_const.mul continuous_id
    have hc2 : Continuous (fun η : ℝ ↦ c₂ * η ^ 2) := continuous_const.mul (continuous_pow 2)
    have hc3 : Continuous (fun η : ℝ ↦ c₃ * η ^ 3) := continuous_const.mul (continuous_pow 3)
    exact (((hc0.add hc1).add hc2).add hc3).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact cell-average interpolation of `weno7SubPoly`: for each sub-stencil `k : Fin 4` and each
of its four cells `q : Fin 4` (offset `k + q - 3`), integrating `(weno7SubPoly k v).eval η` over
`[(k + q - 3) - 1 / 2, (k + q - 3) + 1 / 2]` equals `v ⟨k.1 + q.1, _⟩`. -/
theorem intervalIntegral_weno7SubPoly (k q : Fin 4) (v : Fin 7 → ℝ) :
    ∫ η in (((k : ℝ) + (q : ℝ) - 3) - 1 / 2)..(((k : ℝ) + (q : ℝ) - 3) + 1 / 2),
      (weno7SubPoly k v).eval η = v ⟨k.1 + q.1, by omega⟩ := by
  have heq : ∀ c₀ c₁ c₂ c₃ : ℝ,
      (fun η : ℝ ↦ (1 / 24 : ℝ) * (c₀ + c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3)) =
        fun η ↦ (1 / 24 * c₀) + (1 / 24 * c₁) * η + (1 / 24 * c₂) * η ^ 2 +
          (1 / 24 * c₃) * η ^ 3 := fun c₀ c₁ c₂ c₃ ↦ by
    ext η; ring
  fin_cases k <;> dsimp only
  · simp only [Fin.zero_eta]; rw [weno7SubPoly_zero_def]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]
    rw [heq, integral_cubic_eval]
    fin_cases q <;> norm_num <;> ring
  · simp only [Fin.mk_one]; rw [weno7SubPoly_one_def]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]
    rw [heq, integral_cubic_eval]
    fin_cases q <;> norm_num <;> ring
  · simp only [Fin.reduceFinMk]; rw [weno7SubPoly_two_def]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]
    rw [heq, integral_cubic_eval]
    fin_cases q <;> norm_num <;> ring
  · simp only [Fin.reduceFinMk]; rw [weno7SubPoly_three_def]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]
    rw [heq, integral_cubic_eval]
    fin_cases q <;> norm_num <;> ring

/-- Evaluating `weno7SubPoly k v` at the right cell interface `η = 1 / 2` yields the candidate
interface flux `weno7FluxCand k v` (Eq. (6)). -/
theorem weno7SubPoly_eval_half (k : Fin 4) (v : Fin 7 → ℝ) :
    (weno7SubPoly k v).eval (1 / 2) = weno7FluxCand k v := by
  fin_cases k <;> dsimp only
  · simp only [Fin.zero_eta]; rw [weno7SubPoly_zero_def, weno7FluxCand_zero]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]; ring
  · simp only [Fin.mk_one]; rw [weno7SubPoly_one_def, weno7FluxCand_one]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]; ring
  · simp only [Fin.reduceFinMk]; rw [weno7SubPoly_two_def, weno7FluxCand_two]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]; ring
  · simp only [Fin.reduceFinMk]; rw [weno7SubPoly_three_def, weno7FluxCand_three]
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow]; ring

/-- The ideal-weight convex combination of the four candidate interface fluxes recovers the
seventh-order linear central flux `weno7LinearFlux` (Eq. (8)). -/
@[simp] theorem sum_weno7IdealWeight_mul_fluxCand (v : Fin 7 → ℝ) :
    ∑ k : Fin 4, weno7IdealWeight k * weno7FluxCand k v = weno7LinearFlux v := by
  rw [Fin.sum_univ_four]
  simp only [weno7IdealWeight_zero, weno7IdealWeight_one, weno7IdealWeight_two,
    weno7IdealWeight_three, weno7FluxCand_zero, weno7FluxCand_one, weno7FluxCand_two,
    weno7FluxCand_three, weno7LinearFlux_def]
  ring

/-- Evaluating `weno7Recon` at the ideal linear weights recovers `weno7LinearFlux`. -/
@[simp] theorem weno7Recon_idealWeight (v : Fin 7 → ℝ) :
    weno7Recon weno7IdealWeight v = weno7LinearFlux v := by
  rw [weno7Recon_def, sum_weno7IdealWeight_mul_fluxCand]

/-- Every candidate interface flux `weno7FluxCand k` reproduces constant stencils. -/
@[simp] theorem weno7FluxCand_const (k : Fin 4) (c : ℝ) :
    weno7FluxCand k (fun _ ↦ c) = c := by
  rw [weno7FluxCand_def]; fin_cases k <;> simp <;> ring

/-- Shift equivariance of each candidate interface flux `weno7FluxCand k`. -/
@[simp] theorem weno7FluxCand_add_const (k : Fin 4) (v : Fin 7 → ℝ) (c : ℝ) :
    weno7FluxCand k (fun j ↦ v j + c) = weno7FluxCand k v + c := by
  rw [weno7FluxCand_def]; fin_cases k <;> simp <;> ring

/-- Constant reproduction of the seventh-order linear central flux `weno7LinearFlux`. -/
@[simp] theorem weno7LinearFlux_const (c : ℝ) :
    weno7LinearFlux (fun _ ↦ c) = c := by
  rw [weno7LinearFlux_def]; ring

/-- Shift equivariance of the seventh-order linear central flux `weno7LinearFlux`. -/
@[simp] theorem weno7LinearFlux_add_const (v : Fin 7 → ℝ) (c : ℝ) :
    weno7LinearFlux (fun j ↦ v j + c) = weno7LinearFlux v + c := by
  rw [weno7LinearFlux_def, weno7LinearFlux_def]; ring

/-- Constant reproduction of `weno7Recon` whenever the weights sum to `1`. -/
theorem weno7Recon_const {w : Fin 4 → ℝ} (hw : ∑ k : Fin 4, w k = 1) (c : ℝ) :
    weno7Recon w (fun _ ↦ c) = c := by
  rw [weno7Recon_def]
  simp only [weno7FluxCand_const, ← Finset.sum_mul, hw, one_mul]

/-- Shift equivariance of `weno7Recon` whenever the weights sum to `1`. -/
theorem weno7Recon_add_const {w : Fin 4 → ℝ} (hw : ∑ k : Fin 4, w k = 1)
    (v : Fin 7 → ℝ) (c : ℝ) :
    weno7Recon w (fun j ↦ v j + c) = weno7Recon w v + c := by
  rw [weno7Recon_def, weno7Recon_def]
  simp only [weno7FluxCand_add_const, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw,
    one_mul]

/-- Exact algebraic deviation identity between `weno7Recon w v` and `weno7LinearFlux v`, allowing
subtraction of an arbitrary reference scalar `c` from each candidate flux whenever
`∑ k, w k = 1`. -/
theorem weno7Recon_sub_linearFlux {w : Fin 4 → ℝ} (hw : ∑ k : Fin 4, w k = 1)
    (v : Fin 7 → ℝ) (c : ℝ) :
    weno7Recon w v - weno7LinearFlux v =
      ∑ k : Fin 4, (w k - weno7IdealWeight k) * (weno7FluxCand k v - c) := by
  rw [weno7Recon_def, ← sum_weno7IdealWeight_mul_fluxCand]
  have hzero : ∑ k : Fin 4, (w k - weno7IdealWeight k) * c = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw, sum_weno7IdealWeight_eq_one, sub_self,
      zero_mul]
  rw [← Finset.sum_sub_distrib]
  calc ∑ k : Fin 4, (w k * weno7FluxCand k v - weno7IdealWeight k * weno7FluxCand k v)
      = (∑ k : Fin 4, (w k - weno7IdealWeight k) * weno7FluxCand k v) -
          ∑ k : Fin 4, (w k - weno7IdealWeight k) * c := by
        rw [hzero, sub_zero]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin 4, (w k - weno7IdealWeight k) * (weno7FluxCand k v - c) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact polynomial consistency of the seventh-order linear flux-difference operator: for any
polynomial `p : Polynomial ℝ` of degree `≤ 7` and `h ≠ 0`,
`(weno7LinearFlux (weno7Stencil p.eval x h) - weno7LinearFlux (weno7Stencil p.eval (x - h) h)) / h
= (Polynomial.derivative p).eval x`. -/
theorem weno7LinearFlux_diff_poly {p : Polynomial ℝ} (hp : p.natDegree ≤ 7) (x : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    (weno7LinearFlux (weno7Stencil (fun y ↦ p.eval y) x h) -
        weno7LinearFlux (weno7Stencil (fun y ↦ p.eval y) (x - h) h)) / h =
      (Polynomial.derivative p).eval x := by
  have hp_eq : p = ∑ i ∈ Finset.range 8, C (p.coeff i) * X ^ i :=
    p.as_sum_range_C_mul_X_pow' (by omega)
  have hpeval : ∀ y : ℝ, p.eval y =
      p.coeff 0 + p.coeff 1 * y + p.coeff 2 * y ^ 2 + p.coeff 3 * y ^ 3 +
        p.coeff 4 * y ^ 4 + p.coeff 5 * y ^ 5 + p.coeff 6 * y ^ 6 + p.coeff 7 * y ^ 7 :=
    fun y ↦ by
      conv_lhs => rw [hp_eq]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring
  have hpderiv : (Polynomial.derivative p).eval x =
      p.coeff 1 + 2 * p.coeff 2 * x + 3 * p.coeff 3 * x ^ 2 + 4 * p.coeff 4 * x ^ 3 +
        5 * p.coeff 5 * x ^ 4 + 6 * p.coeff 6 * x ^ 5 + 7 * p.coeff 7 * x ^ 6 := by
    conv_lhs => rw [hp_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, map_add,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    norm_num; ring
  rw [hpderiv, weno7LinearFlux_def, weno7LinearFlux_def]
  simp only [weno7Stencil_zero, weno7Stencil_one, weno7Stencil_two, weno7Stencil_three,
    weno7Stencil_four, weno7Stencil_five, weno7Stencil_six, hpeval]
  field_simp [hh]; ring

/-! ### 3. Taylor Expansions and Seventh-Order Sufficient Condition (Eq. (9)) -/

private theorem taylor_shift_isBigO_punctured {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) -
        ∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) * (c * h) ^ k)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n) :=
  (taylor_shift_isBigO hf c).mono nhdsWithin_le_nhds

/-- Leading quartic coefficient `A_4^k` (`-1/5, 1/20, -1/30, 1/20`) of candidate flux `k`. -/
private def weno7CandQuarticCoeff : Fin 4 → ℝ
  | 0 => -(1 / 5)
  | 1 => 1 / 20
  | 2 => -(1 / 30)
  | 3 => 1 / 20

/-- Fourth-order cell-average Taylor expansions of the four candidate fluxes `weno7FluxCand k`
for `ContDiffAt ℝ 5 g x` (`arxiv.tex:323`). -/
theorem weno7FluxCand_cellAvg_taylor_isBigO {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 5 g x) (k : Fin 4) :
    (fun h : ℝ ↦
        weno7FluxCand k (weno7Stencil (fun y ↦ weno5CellAvg g y h) x h) -
          (g (x + h / 2) +
            (match k with
              | 0 => -(1 / 5 : ℝ)
              | 1 => 1 / 20
              | 2 => -(1 / 30 : ℝ)
              | 3 => 1 / 20) *
              iteratedDeriv 4 g x * h ^ 4))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hm3 := taylor_cellAvg_isBigO hg (-3)
  have hm2 := taylor_cellAvg_isBigO hg (-2)
  have hm1 := taylor_cellAvg_isBigO hg (-1)
  have h0 := taylor_cellAvg_isBigO hg 0
  have hp1 := taylor_cellAvg_isBigO hg 1
  have hp2 := taylor_cellAvg_isBigO hg 2
  have hp3 := taylor_cellAvg_isBigO hg 3
  have hhalf := taylor_shift_isBigO_punctured hg (1 / 2)
  fin_cases k
  · refine (((((hm3.const_mul_left (-3 / 12 : ℝ)).add (hm2.const_mul_left (13 / 12 : ℝ))).add
      (hm1.const_mul_left (-23 / 12 : ℝ))).add (h0.const_mul_left (25 / 12 : ℝ))).sub
      hhalf).congr_left fun h ↦ ?_
    simp only [Fin.zero_eta, weno7FluxCand_zero, weno7Stencil_zero, weno7Stencil_one,
      weno7Stencil_two, weno7Stencil_three, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (-3 : ℝ) * h = x - 3 * h by ring, show x + (-2 : ℝ) * h = x - 2 * h by ring,
      show x + (-1 : ℝ) * h = x - h by ring, show x + (0 : ℝ) * h = x by ring,
      show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]; ring
  · refine (((((hm2.const_mul_left (1 / 12 : ℝ)).add (hm1.const_mul_left (-5 / 12 : ℝ))).add
      (h0.const_mul_left (13 / 12 : ℝ))).add (hp1.const_mul_left (3 / 12 : ℝ))).sub
      hhalf).congr_left fun h ↦ ?_
    simp only [Fin.mk_one, weno7FluxCand_one, weno7Stencil_one, weno7Stencil_two,
      weno7Stencil_three, weno7Stencil_four, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (-2 : ℝ) * h = x - 2 * h by ring, show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x by ring, show x + (1 : ℝ) * h = x + h by ring,
      show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]; ring
  · refine (((((hm1.const_mul_left (-1 / 12 : ℝ)).add (h0.const_mul_left (7 / 12 : ℝ))).add
      (hp1.const_mul_left (7 / 12 : ℝ))).add (hp2.const_mul_left (-1 / 12 : ℝ))).sub
      hhalf).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, weno7FluxCand_two, weno7Stencil_two, weno7Stencil_three,
      weno7Stencil_four, weno7Stencil_five, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (-1 : ℝ) * h = x - h by ring, show x + (0 : ℝ) * h = x by ring,
      show x + (1 : ℝ) * h = x + h by ring, show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]; ring
  · refine (((((h0.const_mul_left (3 / 12 : ℝ)).add (hp1.const_mul_left (13 / 12 : ℝ))).add
      (hp2.const_mul_left (-5 / 12 : ℝ))).add (hp3.const_mul_left (1 / 12 : ℝ))).sub
      hhalf).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, weno7FluxCand_three, weno7Stencil_three, weno7Stencil_four,
      weno7Stencil_five, weno7Stencil_six, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (0 : ℝ) * h = x by ring, show x + (1 : ℝ) * h = x + h by ring,
      show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]; ring

/-- Seventh-order cell-average Taylor expansion of the optimal linear flux `weno7LinearFlux` for
`ContDiffAt ℝ 8 g x` (`arxiv.tex:343`). -/
theorem weno7LinearFlux_cellAvg_taylor_isBigO {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 8 g x) :
    (fun h : ℝ ↦
        weno7LinearFlux (weno7Stencil (fun y ↦ weno5CellAvg g y h) x h) -
          (g (x + h / 2) + (1 / 280 : ℝ) * iteratedDeriv 7 g x * h ^ 7))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8) := by
  have hm3 := taylor_cellAvg_isBigO hg (-3)
  have hm2 := taylor_cellAvg_isBigO hg (-2)
  have hm1 := taylor_cellAvg_isBigO hg (-1)
  have h0 := taylor_cellAvg_isBigO hg 0
  have hp1 := taylor_cellAvg_isBigO hg 1
  have hp2 := taylor_cellAvg_isBigO hg 2
  have hp3 := taylor_cellAvg_isBigO hg 3
  have hhalf := taylor_shift_isBigO_punctured hg (1 / 2)
  refine ((((((((hm3.const_mul_left (-3 / 420 : ℝ)).add (hm2.const_mul_left (25 / 420 : ℝ))).add
    (hm1.const_mul_left (-101 / 420 : ℝ))).add (h0.const_mul_left (319 / 420 : ℝ))).add
    (hp1.const_mul_left (214 / 420 : ℝ))).add (hp2.const_mul_left (-38 / 420 : ℝ))).add
    (hp3.const_mul_left (4 / 420 : ℝ))).sub hhalf).congr_left fun h ↦ ?_
  simp only [weno7LinearFlux_def, weno7Stencil_zero, weno7Stencil_one, weno7Stencil_two,
    weno7Stencil_three, weno7Stencil_four, weno7Stencil_five, weno7Stencil_six,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    Nat.cast_mul, Nat.cast_one, show x + (-3 : ℝ) * h = x - 3 * h by ring,
    show x + (-2 : ℝ) * h = x - 2 * h by ring, show x + (-1 : ℝ) * h = x - h by ring,
    show x + (0 : ℝ) * h = x by ring, show x + (1 : ℝ) * h = x + h by ring,
    show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]
  ring

private theorem isBigO_div_self_pow_eight {φ : ℝ → ℝ}
    (hφ : φ =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8)) :
    (fun h : ℝ ↦ φ h / h) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 7) := by
  rw [Asymptotics.isBigO_iff] at hφ ⊢
  obtain ⟨C, hC⟩ := hφ; refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh hne
  simp only [Real.norm_eq_abs, abs_div, abs_pow] at hh ⊢
  rw [div_le_iff₀ (abs_pos.mpr hne)]
  calc |φ h| ≤ C * |h| ^ 8 := hh
    _ = C * |h| ^ 7 * |h| := by ring

/-- Seventh-order accuracy of the linear flux-difference operator on point values of a `C^8`
function `f` (`arxiv.tex:354`). -/
theorem weno7LinearFlux_diff_taylor_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 8 f x) :
    (fun h : ℝ ↦
        (weno7LinearFlux (weno7Stencil f x h) -
            weno7LinearFlux (weno7Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 7) := by
  have hm4 := taylor_shift_isBigO_punctured hf (-4)
  have hm3 := taylor_shift_isBigO_punctured hf (-3)
  have hm2 := taylor_shift_isBigO_punctured hf (-2)
  have hm1 := taylor_shift_isBigO_punctured hf (-1)
  have h0 := taylor_shift_isBigO_punctured hf 0
  have hp1 := taylor_shift_isBigO_punctured hf 1
  have hp2 := taylor_shift_isBigO_punctured hf 2
  have hp3 := taylor_shift_isBigO_punctured hf 3
  have hnum : (fun h : ℝ ↦ (weno7LinearFlux (weno7Stencil f x h) -
        weno7LinearFlux (weno7Stencil f (x - h) h)) - deriv f x * h)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8) := by
    refine ((((((((hm4.const_mul_left (3 / 420 : ℝ)).add (hm3.const_mul_left (-28 / 420 : ℝ))).add
      (hm2.const_mul_left (126 / 420 : ℝ))).add (hm1.const_mul_left (-420 / 420 : ℝ))).add
      (h0.const_mul_left (105 / 420 : ℝ))).add (hp1.const_mul_left (252 / 420 : ℝ))).add
      (hp2.const_mul_left (-42 / 420 : ℝ))).add
      (hp3.const_mul_left (4 / 420 : ℝ))).congr_left fun h ↦ ?_
    simp only [weno7LinearFlux_def, weno7Stencil_zero, weno7Stencil_one, weno7Stencil_two,
      weno7Stencil_three, weno7Stencil_four, weno7Stencil_five, weno7Stencil_six,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
      Nat.cast_mul, Nat.cast_one, iteratedDeriv_one,
      show x + (-4 : ℝ) * h = x - h - 3 * h by ring, show x + (-3 : ℝ) * h = x - 3 * h by ring,
      show x - h - 2 * h = x - 3 * h by ring, show x + (-2 : ℝ) * h = x - 2 * h by ring,
      show x - h - h = x - 2 * h by ring, show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x by ring, show x - h + h = x by ring,
      show x + (1 : ℝ) * h = x + h by ring, show x - h + 2 * h = x + h by ring,
      show x - h + 3 * h = x + 2 * h by ring]; ring
  refine (isBigO_div_self_pow_eight hnum).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hne
  have hne' : h ≠ 0 := hne
  field_simp [hne']

private theorem weno7FluxCand_sub_linearFlux_taylor {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 5 f x) (k : Fin 4) (s : ℝ) :
    (fun h : ℝ ↦
        weno7FluxCand k (weno7Stencil f (x + s * h) h) -
          weno7LinearFlux (weno7Stencil f (x + s * h) h) -
          weno7CandQuarticCoeff k * iteratedDeriv 4 f x * h ^ 4)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hm3 := taylor_shift_isBigO_punctured hf (s - 3)
  have hm2 := taylor_shift_isBigO_punctured hf (s - 2)
  have hm1 := taylor_shift_isBigO_punctured hf (s - 1)
  have h0 := taylor_shift_isBigO_punctured hf s
  have hp1 := taylor_shift_isBigO_punctured hf (s + 1)
  have hp2 := taylor_shift_isBigO_punctured hf (s + 2)
  have hp3 := taylor_shift_isBigO_punctured hf (s + 3)
  fin_cases k
  · refine (((((((hm3.const_mul_left (-102 / 420 : ℝ)).add (hm2.const_mul_left (430 / 420 : ℝ))).add
      (hm1.const_mul_left (-704 / 420 : ℝ))).add (h0.const_mul_left (556 / 420 : ℝ))).add
      (hp1.const_mul_left (-214 / 420 : ℝ))).add (hp2.const_mul_left (38 / 420 : ℝ))).add
      (hp3.const_mul_left (-4 / 420 : ℝ))).congr_left fun h ↦ ?_
    simp only [Fin.zero_eta, weno7CandQuarticCoeff, weno7FluxCand_zero, weno7LinearFlux_def,
      weno7Stencil_zero, weno7Stencil_one, weno7Stencil_two, weno7Stencil_three,
      weno7Stencil_four, weno7Stencil_five, weno7Stencil_six, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (s - 3) * h = x + s * h - 3 * h by ring,
      show x + (s - 2) * h = x + s * h - 2 * h by ring,
      show x + (s - 1) * h = x + s * h - h by ring, show x + (s + 1) * h = x + s * h + h by ring,
      show x + (s + 2) * h = x + s * h + 2 * h by ring,
      show x + (s + 3) * h = x + s * h + 3 * h by ring]; ring
  · refine (((((((hm3.const_mul_left (3 / 420 : ℝ)).add (hm2.const_mul_left (10 / 420 : ℝ))).add
      (hm1.const_mul_left (-74 / 420 : ℝ))).add (h0.const_mul_left (136 / 420 : ℝ))).add
      (hp1.const_mul_left (-109 / 420 : ℝ))).add (hp2.const_mul_left (38 / 420 : ℝ))).add
      (hp3.const_mul_left (-4 / 420 : ℝ))).congr_left fun h ↦ ?_
    simp only [Fin.mk_one, weno7CandQuarticCoeff, weno7FluxCand_one, weno7LinearFlux_def,
      weno7Stencil_zero, weno7Stencil_one, weno7Stencil_two, weno7Stencil_three,
      weno7Stencil_four, weno7Stencil_five, weno7Stencil_six, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (s - 3) * h = x + s * h - 3 * h by ring,
      show x + (s - 2) * h = x + s * h - 2 * h by ring,
      show x + (s - 1) * h = x + s * h - h by ring, show x + (s + 1) * h = x + s * h + h by ring,
      show x + (s + 2) * h = x + s * h + 2 * h by ring,
      show x + (s + 3) * h = x + s * h + 3 * h by ring]; ring
  · refine (((((((hm3.const_mul_left (3 / 420 : ℝ)).add (hm2.const_mul_left (-25 / 420 : ℝ))).add
      (hm1.const_mul_left (66 / 420 : ℝ))).add (h0.const_mul_left (-74 / 420 : ℝ))).add
      (hp1.const_mul_left (31 / 420 : ℝ))).add (hp2.const_mul_left (3 / 420 : ℝ))).add
      (hp3.const_mul_left (-4 / 420 : ℝ))).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, weno7CandQuarticCoeff, weno7FluxCand_two, weno7LinearFlux_def,
      weno7Stencil_zero, weno7Stencil_one, weno7Stencil_two, weno7Stencil_three,
      weno7Stencil_four, weno7Stencil_five, weno7Stencil_six, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (s - 3) * h = x + s * h - 3 * h by ring,
      show x + (s - 2) * h = x + s * h - 2 * h by ring,
      show x + (s - 1) * h = x + s * h - h by ring, show x + (s + 1) * h = x + s * h + h by ring,
      show x + (s + 2) * h = x + s * h + 2 * h by ring,
      show x + (s + 3) * h = x + s * h + 3 * h by ring]; ring
  · refine (((((((hm3.const_mul_left (3 / 420 : ℝ)).add (hm2.const_mul_left (-25 / 420 : ℝ))).add
      (hm1.const_mul_left (101 / 420 : ℝ))).add (h0.const_mul_left (-214 / 420 : ℝ))).add
      (hp1.const_mul_left (241 / 420 : ℝ))).add (hp2.const_mul_left (-137 / 420 : ℝ))).add
      (hp3.const_mul_left (31 / 420 : ℝ))).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, weno7CandQuarticCoeff, weno7FluxCand_three, weno7LinearFlux_def,
      weno7Stencil_zero, weno7Stencil_one, weno7Stencil_two, weno7Stencil_three,
      weno7Stencil_four, weno7Stencil_five, weno7Stencil_six, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (s - 3) * h = x + s * h - 3 * h by ring,
      show x + (s - 2) * h = x + s * h - 2 * h by ring,
      show x + (s - 1) * h = x + s * h - h by ring, show x + (s + 1) * h = x + s * h + h by ring,
      show x + (s + 2) * h = x + s * h + 2 * h by ring,
      show x + (s + 3) * h = x + s * h + 3 * h by ring]; ring

private theorem isBigO_mul_pow_eight {a b : ℝ → ℝ}
    (ha : a =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4)) (hb : b =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4)) :
    (fun h : ℝ ↦ a h * b h) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8) := by
  refine (ha.mul hb).trans (Asymptotics.isBigO_of_le _ fun h ↦ ?_)
  simp only [← pow_add, show (4 : ℕ) + 4 = 8 by omega, le_refl]

private theorem isBigO_sum_fin4 {F : Fin 4 → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ k : Fin 4, F k =O[𝓝[≠] 0] g) :
    (fun h : ℝ ↦ ∑ k : Fin 4, F k h) =O[𝓝[≠] 0] g :=
  ((((hF 0).add (hF 1)).add (hF 2)).add (hF 3)).congr_left fun h ↦
    (Fin.sum_univ_four (fun k ↦ F k h)).symm

/-- **Sufficient Condition for Seventh-Order Accuracy** (Eq. (9), `arxiv.tex:361`): if `f` is `C^8`
at `x` and the nonlinear weights `ωPos, ωNeg` sum to `1` near `0` and satisfy
`ωPos h k - d_k = O(h^4)` and `ωNeg h k - d_k = O(h^4)` for all `k : Fin 4`, then the nonlinear
seventh-order WENO flux difference approximates `deriv f x` to order `O(h^7)`. -/
theorem weno7_sufficient_cond {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 8 f x)
    {ωPos ωNeg : ℝ → Fin 4 → ℝ}
    (hsumPos : ∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 4, ωPos h k = 1)
    (hsumNeg : ∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 4, ωNeg h k = 1)
    (hPos : ∀ k : Fin 4, (fun h : ℝ ↦ ωPos h k - weno7IdealWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 4))
    (hNeg : ∀ k : Fin 4,
      (fun h : ℝ ↦ ωNeg h k - weno7IdealWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 4)) :
    (fun h : ℝ ↦
        (weno7Recon (ωPos h) (weno7Stencil f x h) -
            weno7Recon (ωNeg h) (weno7Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 7) := by
  have hf5 : ContDiffAt ℝ 5 f x := hf.of_le (by norm_cast)
  have h5to4 : (fun h : ℝ ↦ h ^ 5) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self zero_lt_one))] with h hh
    have hlt : |h| < 1 := by simpa [Real.dist_eq] using hh
    simp only [Real.norm_eq_abs, one_mul, abs_pow]
    nlinarith [pow_nonneg (abs_nonneg h) 4, show |h| ^ 5 = |h| ^ 4 * |h| by ring]
  have hcand : ∀ (s : ℝ) (k : Fin 4),
      (fun h : ℝ ↦ weno7FluxCand k (weno7Stencil f (x + s * h) h) -
          weno7LinearFlux (weno7Stencil f (x + s * h) h)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) :=
    fun s k ↦ (((weno7FluxCand_sub_linearFlux_taylor hf5 k s).trans h5to4).add
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 4) (𝓝[≠] 0)).const_mul_left
        (weno7CandQuarticCoeff k * iteratedDeriv 4 f x))).congr_left fun h ↦ by ring
  have hdev : ∀ (ω : ℝ → Fin 4 → ℝ) (s : ℝ),
      (∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 4, ω h k = 1) →
      (∀ k : Fin 4, (fun h : ℝ ↦ ω h k - weno7IdealWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 4)) →
      (fun h : ℝ ↦ weno7Recon (ω h) (weno7Stencil f (x + s * h) h) -
          weno7LinearFlux (weno7Stencil f (x + s * h) h)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8) :=
    fun ω s hsum hω ↦ (isBigO_sum_fin4 fun k ↦ isBigO_mul_pow_eight (hω k) (hcand s k)).congr'
      (by filter_upwards [hsum] with h hh; exact (weno7Recon_sub_linearFlux hh _ _).symm)
      EventuallyEq.rfl
  have hdevPos : (fun h : ℝ ↦ weno7Recon (ωPos h) (weno7Stencil f x h) -
      weno7LinearFlux (weno7Stencil f x h)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8) :=
    (hdev ωPos 0 hsumPos hPos).congr_left fun h ↦ by simp only [zero_mul, add_zero]
  have hdevNeg : (fun h : ℝ ↦ weno7Recon (ωNeg h) (weno7Stencil f (x - h) h) -
      weno7LinearFlux (weno7Stencil f (x - h) h)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8) :=
    (hdev ωNeg (-1) hsumNeg hNeg).congr_left fun h ↦ by
      rw [show x + (-1 : ℝ) * h = x - h by ring]
  refine ((weno7LinearFlux_diff_taylor_isBigO hf).add
    (isBigO_div_self_pow_eight (hdevPos.sub hdevNeg))).congr_left fun h ↦ by ring

end Papers.arxiv_1611_06755
