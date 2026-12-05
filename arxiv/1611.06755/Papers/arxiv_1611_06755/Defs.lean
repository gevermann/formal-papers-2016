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

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for the Seventh-Order WENO-NS7 Scheme

Core definitions for the seventh-order weighted essentially non-oscillatory finite-difference
scheme (`WENO-NS7`) of Rathan and Naga Raju (`arXiv:1611.06755v1`), together with the time-marching
schemes (`lSSPRK(8,7)` and `SSPRK(5,4)`), scalar and Euler benchmark data, and the comparison
schemes (`WENO-BS` and `WENO-Z`).

## Main declarations

- `Papers.arxiv_1611_06755.weno7Stencil`, `weno7SubStencil`, `weno7SubPoly`, `weno7FluxCand`:
  seven-point global stencil, four-point sub-stencils, degree-3 reconstruction polynomials,
  and candidate cell-interface fluxes.
- `Papers.arxiv_1611_06755.weno7IdealWeight`, `weno7LinearFlux`, `weno7Recon`:
  ideal seventh-order linear weights `(1/35, 12/35, 18/35, 4/35)` and convex flux combination.
- `Papers.arxiv_1611_06755.weno7Vandermonde`, `wenoNS7DiffOp`:
  local stencil Vandermonde matrix and generalized undivided difference operators `L_{s,k} f`.
- `Papers.arxiv_1611_06755.wenoNS7LocalBeta`, `wenoNS7GlobalZeta`, `wenoNS7Alpha`,
  `wenoNS7Weight`: `L_1`-based local smoothness indicators, global smoothness indicator
  `ζ = |β_0 - β_3|^2`, and nonlinear weights of `WENO-NS7`.
- `Papers.arxiv_1611_06755.lSSPRK87Step`, `ssprk54Step`:
  seventh-order eight-stage linear SSPRK and fourth-order five-stage nonlinear SSPRK steps.
- `Papers.arxiv_1611_06755.wenoBSBeta`, `wenoBSWeight`, `wenoZTau7Castro`,
  `wenoZTau7DonBorges`, `wenoZWeight`: comparison smoothness indicators and nonlinear weights.

## Source correspondence

- `arxiv.tex` (`arXiv:1611.06755v1`): Sections 2, 2.1, 3, 3.1, 4, and Appendix
  (Eqs. (6)–(8), (10)–(14), (20)–(35), (37)–(40)).

## Formalization notes

- In Section 3 (`arxiv.tex:426`), the formula for `L_{2,1} f` prints `-3 f_{j-2}` instead of
  `-f_{j-2}`; `wenoNS7DiffOp` uses the exact Vandermonde-system coefficient `-1`.
- In Appendix 6.1 (Eq. (37), `arxiv.tex:1078-1095`), the overall factor `1/240` is omitted and
  `547 f_{j-2}` is a typo for `547 f_{j-3}`; `wenoBSBeta` records the normalized `L_2` integral
  value.
-/

public section

noncomputable section

namespace Papers.arxiv_1611_06755

open Polynomial Real

/-! ### Seventh-Order WENO Stencils and Candidate Fluxes -/

/-- Seven-point symmetric stencil `(f(x - 3h), f(x - 2h), f(x - h), f(x), f(x + h),
f(x + 2h), f(x + 3h))` centered at `x` with grid spacing `h`. -/
def weno7Stencil (f : ℝ → ℝ) (x h : ℝ) : Fin 7 → ℝ :=
  ![f (x - 3 * h), f (x - 2 * h), f (x - h), f x, f (x + h), f (x + 2 * h), f (x + 3 * h)]

/-- Definitional unfolding of `weno7Stencil`. -/
lemma weno7Stencil_def (f : ℝ → ℝ) (x h : ℝ) :
    weno7Stencil f x h =
      ![f (x - 3 * h), f (x - 2 * h), f (x - h), f x, f (x + h), f (x + 2 * h), f (x + 3 * h)] := by
  rw [weno7Stencil]

@[simp] lemma weno7Stencil_zero (f : ℝ → ℝ) (x h : ℝ) :
    weno7Stencil f x h 0 = f (x - 3 * h) := by rw [weno7Stencil]; rfl

@[simp] lemma weno7Stencil_one (f : ℝ → ℝ) (x h : ℝ) :
    weno7Stencil f x h 1 = f (x - 2 * h) := by rw [weno7Stencil]; rfl

@[simp] lemma weno7Stencil_two (f : ℝ → ℝ) (x h : ℝ) :
    weno7Stencil f x h 2 = f (x - h) := by rw [weno7Stencil]; rfl

@[simp] lemma weno7Stencil_three (f : ℝ → ℝ) (x h : ℝ) :
    weno7Stencil f x h 3 = f x := by rw [weno7Stencil]; rfl

@[simp] lemma weno7Stencil_four (f : ℝ → ℝ) (x h : ℝ) :
    weno7Stencil f x h 4 = f (x + h) := by rw [weno7Stencil]; rfl

@[simp] lemma weno7Stencil_five (f : ℝ → ℝ) (x h : ℝ) :
    weno7Stencil f x h 5 = f (x + 2 * h) := by rw [weno7Stencil]; rfl

@[simp] lemma weno7Stencil_six (f : ℝ → ℝ) (x h : ℝ) :
    weno7Stencil f x h 6 = f (x + 3 * h) := by rw [weno7Stencil]; rfl

/-- Four-point sub-stencil `S^k(j) = (v_k, v_{k+1}, v_{k+2}, v_{k+3})` for `k ∈ {0, 1, 2, 3}`. -/
def weno7SubStencil (k : Fin 4) (v : Fin 7 → ℝ) : Fin 4 → ℝ :=
  fun q ↦ v ⟨k.1 + q.1, by omega⟩

/-- Definitional unfolding of `weno7SubStencil`. -/
lemma weno7SubStencil_def (k : Fin 4) (v : Fin 7 → ℝ) :
    weno7SubStencil k v = fun q ↦ v ⟨k.1 + q.1, by omega⟩ := by
  ext q; rw [weno7SubStencil]

@[simp] lemma weno7SubStencil_apply (k q : Fin 4) (v : Fin 7 → ℝ) :
    weno7SubStencil k v q = v ⟨k.1 + q.1, by omega⟩ := by
  rw [weno7SubStencil]

/-- Degree-3 reconstruction polynomial `p_k(η)` in normalized cell coordinates `η = (ξ - x_j) / Δx`
whose cell averages over `[k - 3 + q - 1/2, k - 3 + q + 1/2]` equal `v_{k + q}`
for `q = 0, 1, 2, 3`. -/
def weno7SubPoly (k : Fin 4) (v : Fin 7 → ℝ) : Polynomial ℝ :=
  match k with
  | 0 => C (1 / 24 : ℝ) *
      (C (v 0 - 4 * v 1 + 5 * v 2 + 22 * v 3) +
        C (-7 * v 0 + 33 * v 1 - 69 * v 2 + 43 * v 3) * X +
        C (-12 * v 0 + 48 * v 1 - 60 * v 2 + 24 * v 3) * X ^ 2 +
        C (-4 * v 0 + 12 * v 1 - 12 * v 2 + 4 * v 3) * X ^ 3)
  | 1 => C (1 / 24 : ℝ) *
      (C (-v 2 + 26 * v 3 - v 4) +
        C (5 * v 1 - 27 * v 2 + 15 * v 3 + 7 * v 4) * X +
        C (12 * v 2 - 24 * v 3 + 12 * v 4) * X ^ 2 +
        C (-4 * v 1 + 12 * v 2 - 12 * v 3 + 4 * v 4) * X ^ 3)
  | 2 => C (1 / 24 : ℝ) *
      (C (-v 2 + 26 * v 3 - v 4) +
        C (-7 * v 2 - 15 * v 3 + 27 * v 4 - 5 * v 5) * X +
        C (12 * v 2 - 24 * v 3 + 12 * v 4) * X ^ 2 +
        C (-4 * v 2 + 12 * v 3 - 12 * v 4 + 4 * v 5) * X ^ 3)
  | 3 => C (1 / 24 : ℝ) *
      (C (22 * v 3 + 5 * v 4 - 4 * v 5 + v 6) +
        C (-43 * v 3 + 69 * v 4 - 33 * v 5 + 7 * v 6) * X +
        C (24 * v 3 - 60 * v 4 + 48 * v 5 - 12 * v 6) * X ^ 2 +
        C (-4 * v 3 + 12 * v 4 - 12 * v 5 + 4 * v 6) * X ^ 3)

/-- Definitional unfolding of `weno7SubPoly` at `k = 0`. -/
lemma weno7SubPoly_zero_def (v : Fin 7 → ℝ) :
    weno7SubPoly 0 v = C (1 / 24 : ℝ) *
      (C (v 0 - 4 * v 1 + 5 * v 2 + 22 * v 3) +
        C (-7 * v 0 + 33 * v 1 - 69 * v 2 + 43 * v 3) * X +
        C (-12 * v 0 + 48 * v 1 - 60 * v 2 + 24 * v 3) * X ^ 2 +
        C (-4 * v 0 + 12 * v 1 - 12 * v 2 + 4 * v 3) * X ^ 3) := by
  rw [weno7SubPoly]

/-- Definitional unfolding of `weno7SubPoly` at `k = 1`. -/
lemma weno7SubPoly_one_def (v : Fin 7 → ℝ) :
    weno7SubPoly 1 v = C (1 / 24 : ℝ) *
      (C (-v 2 + 26 * v 3 - v 4) +
        C (5 * v 1 - 27 * v 2 + 15 * v 3 + 7 * v 4) * X +
        C (12 * v 2 - 24 * v 3 + 12 * v 4) * X ^ 2 +
        C (-4 * v 1 + 12 * v 2 - 12 * v 3 + 4 * v 4) * X ^ 3) := by
  rw [weno7SubPoly]

/-- Definitional unfolding of `weno7SubPoly` at `k = 2`. -/
lemma weno7SubPoly_two_def (v : Fin 7 → ℝ) :
    weno7SubPoly 2 v = C (1 / 24 : ℝ) *
      (C (-v 2 + 26 * v 3 - v 4) +
        C (-7 * v 2 - 15 * v 3 + 27 * v 4 - 5 * v 5) * X +
        C (12 * v 2 - 24 * v 3 + 12 * v 4) * X ^ 2 +
        C (-4 * v 2 + 12 * v 3 - 12 * v 4 + 4 * v 5) * X ^ 3) := by
  rw [weno7SubPoly]

/-- Definitional unfolding of `weno7SubPoly` at `k = 3`. -/
lemma weno7SubPoly_three_def (v : Fin 7 → ℝ) :
    weno7SubPoly 3 v = C (1 / 24 : ℝ) *
      (C (22 * v 3 + 5 * v 4 - 4 * v 5 + v 6) +
        C (-43 * v 3 + 69 * v 4 - 33 * v 5 + 7 * v 6) * X +
        C (24 * v 3 - 60 * v 4 + 48 * v 5 - 12 * v 6) * X ^ 2 +
        C (-4 * v 3 + 12 * v 4 - 12 * v 5 + 4 * v 6) * X ^ 3) := by
  rw [weno7SubPoly]

/-- Candidate interface flux `f̂^k_{j+1/2}` on sub-stencil `S^k(j)` (Eq. (6)). -/
def weno7FluxCand (k : Fin 4) (v : Fin 7 → ℝ) : ℝ :=
  match k with
  | 0 => (-3 * v 0 + 13 * v 1 - 23 * v 2 + 25 * v 3) / 12
  | 1 => (v 1 - 5 * v 2 + 13 * v 3 + 3 * v 4) / 12
  | 2 => (-v 2 + 7 * v 3 + 7 * v 4 - v 5) / 12
  | 3 => (3 * v 3 + 13 * v 4 - 5 * v 5 + v 6) / 12

/-- Definitional unfolding of `weno7FluxCand`. -/
lemma weno7FluxCand_def (k : Fin 4) (v : Fin 7 → ℝ) :
    weno7FluxCand k v = match k with
      | 0 => (-3 * v 0 + 13 * v 1 - 23 * v 2 + 25 * v 3) / 12
      | 1 => (v 1 - 5 * v 2 + 13 * v 3 + 3 * v 4) / 12
      | 2 => (-v 2 + 7 * v 3 + 7 * v 4 - v 5) / 12
      | 3 => (3 * v 3 + 13 * v 4 - 5 * v 5 + v 6) / 12 := by
  rw [weno7FluxCand.eq_def]; fin_cases k <;> rfl

@[simp] lemma weno7FluxCand_zero (v : Fin 7 → ℝ) :
    weno7FluxCand 0 v = (-3 * v 0 + 13 * v 1 - 23 * v 2 + 25 * v 3) / 12 := by
  rw [weno7FluxCand]

@[simp] lemma weno7FluxCand_one (v : Fin 7 → ℝ) :
    weno7FluxCand 1 v = (v 1 - 5 * v 2 + 13 * v 3 + 3 * v 4) / 12 := by
  rw [weno7FluxCand]

@[simp] lemma weno7FluxCand_two (v : Fin 7 → ℝ) :
    weno7FluxCand 2 v = (-v 2 + 7 * v 3 + 7 * v 4 - v 5) / 12 := by
  rw [weno7FluxCand]

@[simp] lemma weno7FluxCand_three (v : Fin 7 → ℝ) :
    weno7FluxCand 3 v = (3 * v 3 + 13 * v 4 - 5 * v 5 + v 6) / 12 := by
  rw [weno7FluxCand]

/-- Ideal linear weights `(d_0, d_1, d_2, d_3) = (1/35, 12/35, 18/35, 4/35)` (Eq. (8)). -/
def weno7IdealWeight (k : Fin 4) : ℝ :=
  match k with
  | 0 => 1 / 35
  | 1 => 12 / 35
  | 2 => 18 / 35
  | 3 => 4 / 35

/-- Definitional unfolding of `weno7IdealWeight`. -/
lemma weno7IdealWeight_def (k : Fin 4) :
    weno7IdealWeight k = match k with
      | 0 => 1 / 35
      | 1 => 12 / 35
      | 2 => 18 / 35
      | 3 => 4 / 35 := by
  rw [weno7IdealWeight.eq_def]; fin_cases k <;> rfl

@[simp] lemma weno7IdealWeight_zero : weno7IdealWeight 0 = 1 / 35 := by rw [weno7IdealWeight]
@[simp] lemma weno7IdealWeight_one : weno7IdealWeight 1 = 12 / 35 := by rw [weno7IdealWeight]
@[simp] lemma weno7IdealWeight_two : weno7IdealWeight 2 = 18 / 35 := by rw [weno7IdealWeight]
@[simp] lemma weno7IdealWeight_three : weno7IdealWeight 3 = 4 / 35 := by rw [weno7IdealWeight]

/-- Every ideal weight `d_k` is strictly positive. -/
lemma weno7IdealWeight_pos (k : Fin 4) : 0 < weno7IdealWeight k := by
  fin_cases k <;> norm_num

/-- Every ideal weight `d_k` is non-negative. -/
lemma weno7IdealWeight_nonneg (k : Fin 4) : 0 ≤ weno7IdealWeight k :=
  (weno7IdealWeight_pos k).le

/-- The ideal weights sum to `1`. -/
@[simp] lemma sum_weno7IdealWeight_eq_one : ∑ k : Fin 4, weno7IdealWeight k = 1 := by
  rw [Fin.sum_univ_four]; norm_num

/-- Upstream seventh-order linear central flux on a 7-point stencil. -/
def weno7LinearFlux (v : Fin 7 → ℝ) : ℝ :=
  (-3 * v 0 + 25 * v 1 - 101 * v 2 + 319 * v 3 + 214 * v 4 - 38 * v 5 + 4 * v 6) / 420

/-- Definitional unfolding of `weno7LinearFlux`. -/
lemma weno7LinearFlux_def (v : Fin 7 → ℝ) :
    weno7LinearFlux v =
      (-3 * v 0 + 25 * v 1 - 101 * v 2 + 319 * v 3 + 214 * v 4 - 38 * v 5 + 4 * v 6) / 420 := by
  rw [weno7LinearFlux]

/-- Weighted seventh-order WENO flux reconstruction `∑_{k=0}^3 ω_k f̂^k_{j+1/2}` (Eq. (7)). -/
def weno7Recon (w : Fin 4 → ℝ) (v : Fin 7 → ℝ) : ℝ :=
  ∑ k : Fin 4, w k * weno7FluxCand k v

/-- Definitional unfolding of `weno7Recon`. -/
lemma weno7Recon_def (w : Fin 4 → ℝ) (v : Fin 7 → ℝ) :
    weno7Recon w v = ∑ k : Fin 4, w k * weno7FluxCand k v := by
  rw [weno7Recon]

/-! ### Generalized Undivided Difference Operators and WENO-NS7 Weights -/

/-- Normalized offset `(x_{j+k-3+q} - x_{j+1/2}) / Δx = k + q - 7/2` for sub-stencil `k` and
node `q ∈ {0, 1, 2, 3}`. -/
def weno7Offset (k q : Fin 4) : ℝ :=
  (k.1 : ℝ) + (q.1 : ℝ) - 7 / 2

/-- Definitional unfolding of `weno7Offset`. -/
lemma weno7Offset_def (k q : Fin 4) :
    weno7Offset k q = (k.1 : ℝ) + (q.1 : ℝ) - 7 / 2 := by
  rw [weno7Offset]

/-- Local `4 × 4` Vandermonde-type matrix `M_{k,j}` with `(m, q)` entry
`((x_{j+k-3+q} - x_{j+1/2}) / Δx)^m / m!` (Eq. (12)). -/
def weno7Vandermonde (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun m q : Fin 4 ↦ weno7Offset k q ^ m.1 / (m.1.factorial : ℝ)

/-- Definitional unfolding of `weno7Vandermonde`. -/
lemma weno7Vandermonde_def (k : Fin 4) :
    weno7Vandermonde k =
      Matrix.of fun m q : Fin 4 ↦ weno7Offset k q ^ m.1 / (m.1.factorial : ℝ) := by
  rw [weno7Vandermonde]

@[simp] lemma weno7Vandermonde_apply (k m q : Fin 4) :
    weno7Vandermonde k m q = weno7Offset k q ^ m.1 / (m.1.factorial : ℝ) := by
  rw [weno7Vandermonde]; rfl

/-- Generalized undivided difference operators `L_{s,k} f` (`s ∈ {1, 2, 3}`, encoded by
`s : Fin 3` corresponding to derivative order `s.1 + 1`, and sub-stencil `k : Fin 4`) (Eq. (11)).
Uses the exact Vandermonde-system coefficients (`-1` on `f_{j-2}` for `L_{2,1}`). -/
def wenoNS7DiffOp (s : Fin 3) (k : Fin 4) (v : Fin 7 → ℝ) : ℝ :=
  match s, k with
  | 0, 0 => (-23 * v 0 + 93 * v 1 - 141 * v 2 + 71 * v 3) / 24
  | 0, 1 => (v 1 - 3 * v 2 - 21 * v 3 + 23 * v 4) / 24
  | 0, 2 => (v 2 - 27 * v 3 + 27 * v 4 - v 5) / 24
  | 0, 3 => (-23 * v 3 + 21 * v 4 + 3 * v 5 - v 6) / 24
  | 1, 0 => (-3 * v 0 + 11 * v 1 - 13 * v 2 + 5 * v 3) / 2
  | 1, 1 => (-v 1 + 5 * v 2 - 7 * v 3 + 3 * v 4) / 2
  | 1, 2 => (v 2 - v 3 - v 4 + v 5) / 2
  | 1, 3 => (3 * v 3 - 7 * v 4 + 5 * v 5 - v 6) / 2
  | 2, 0 => -v 0 + 3 * v 1 - 3 * v 2 + v 3
  | 2, 1 => -v 1 + 3 * v 2 - 3 * v 3 + v 4
  | 2, 2 => -v 2 + 3 * v 3 - 3 * v 4 + v 5
  | 2, 3 => -v 3 + 3 * v 4 - 3 * v 5 + v 6

/-- Definitional unfolding of `wenoNS7DiffOp`. -/
lemma wenoNS7DiffOp_def (s : Fin 3) (k : Fin 4) (v : Fin 7 → ℝ) :
    wenoNS7DiffOp s k v = match s, k with
      | 0, 0 => (-23 * v 0 + 93 * v 1 - 141 * v 2 + 71 * v 3) / 24
      | 0, 1 => (v 1 - 3 * v 2 - 21 * v 3 + 23 * v 4) / 24
      | 0, 2 => (v 2 - 27 * v 3 + 27 * v 4 - v 5) / 24
      | 0, 3 => (-23 * v 3 + 21 * v 4 + 3 * v 5 - v 6) / 24
      | 1, 0 => (-3 * v 0 + 11 * v 1 - 13 * v 2 + 5 * v 3) / 2
      | 1, 1 => (-v 1 + 5 * v 2 - 7 * v 3 + 3 * v 4) / 2
      | 1, 2 => (v 2 - v 3 - v 4 + v 5) / 2
      | 1, 3 => (3 * v 3 - 7 * v 4 + 5 * v 5 - v 6) / 2
      | 2, 0 => -v 0 + 3 * v 1 - 3 * v 2 + v 3
      | 2, 1 => -v 1 + 3 * v 2 - 3 * v 3 + v 4
      | 2, 2 => -v 2 + 3 * v 3 - 3 * v 4 + v 5
      | 2, 3 => -v 3 + 3 * v 4 - 3 * v 5 + v 6 := by
  rw [wenoNS7DiffOp.eq_def]; fin_cases s <;> fin_cases k <;> rfl

@[simp] lemma wenoNS7DiffOp_zero_zero (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 0 0 v = (-23 * v 0 + 93 * v 1 - 141 * v 2 + 71 * v 3) / 24 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_zero_one (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 0 1 v = (v 1 - 3 * v 2 - 21 * v 3 + 23 * v 4) / 24 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_zero_two (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 0 2 v = (v 2 - 27 * v 3 + 27 * v 4 - v 5) / 24 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_zero_three (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 0 3 v = (-23 * v 3 + 21 * v 4 + 3 * v 5 - v 6) / 24 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_one_zero (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 1 0 v = (-3 * v 0 + 11 * v 1 - 13 * v 2 + 5 * v 3) / 2 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_one_one (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 1 1 v = (-v 1 + 5 * v 2 - 7 * v 3 + 3 * v 4) / 2 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_one_two (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 1 2 v = (v 2 - v 3 - v 4 + v 5) / 2 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_one_three (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 1 3 v = (3 * v 3 - 7 * v 4 + 5 * v 5 - v 6) / 2 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_two_zero (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 2 0 v = -v 0 + 3 * v 1 - 3 * v 2 + v 3 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_two_one (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 2 1 v = -v 1 + 3 * v 2 - 3 * v 3 + v 4 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_two_two (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 2 2 v = -v 2 + 3 * v 3 - 3 * v 4 + v 5 := by
  rw [wenoNS7DiffOp]

@[simp] lemma wenoNS7DiffOp_two_three (v : Fin 7 → ℝ) :
    wenoNS7DiffOp 2 3 v = -v 3 + 3 * v 4 - 3 * v 5 + v 6 := by
  rw [wenoNS7DiffOp]

/-- Local `L_1`-norm smoothness indicator `β_k = ξ_1 |L_{1,k} f| + ξ_2 |L_{2,k} f| + |L_{3,k} f|`
(Eq. (10)). -/
def wenoNS7LocalBeta (ξ₁ ξ₂ : ℝ) (k : Fin 4) (v : Fin 7 → ℝ) : ℝ :=
  ξ₁ * |wenoNS7DiffOp 0 k v| + ξ₂ * |wenoNS7DiffOp 1 k v| + |wenoNS7DiffOp 2 k v|

/-- Definitional unfolding of `wenoNS7LocalBeta`. -/
lemma wenoNS7LocalBeta_def (ξ₁ ξ₂ : ℝ) (k : Fin 4) (v : Fin 7 → ℝ) :
    wenoNS7LocalBeta ξ₁ ξ₂ k v =
      ξ₁ * |wenoNS7DiffOp 0 k v| + ξ₂ * |wenoNS7DiffOp 1 k v| + |wenoNS7DiffOp 2 k v| := by
  rw [wenoNS7LocalBeta]

/-- Global smoothness indicator `ζ = |β_0 - β_3|^2` of `WENO-NS7` (Eq. (14)). -/
def wenoNS7GlobalZeta (ξ₁ ξ₂ : ℝ) (v : Fin 7 → ℝ) : ℝ :=
  |wenoNS7LocalBeta ξ₁ ξ₂ 0 v - wenoNS7LocalBeta ξ₁ ξ₂ 3 v| ^ 2

/-- Definitional unfolding of `wenoNS7GlobalZeta`. -/
lemma wenoNS7GlobalZeta_def (ξ₁ ξ₂ : ℝ) (v : Fin 7 → ℝ) :
    wenoNS7GlobalZeta ξ₁ ξ₂ v =
      |wenoNS7LocalBeta ξ₁ ξ₂ 0 v - wenoNS7LocalBeta ξ₁ ξ₂ 3 v| ^ 2 := by
  rw [wenoNS7GlobalZeta]

/-- Unnormalized nonlinear weight `α_k^{NS7} = d_k (1 + (ζ / (β_k + ε)^2)^s)` (Eq. (20)). -/
def wenoNS7Alpha (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) : ℝ :=
  weno7IdealWeight k *
    (1 + (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ k v + ε) ^ 2) ^ s)

/-- Definitional unfolding of `wenoNS7Alpha`. -/
lemma wenoNS7Alpha_def (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) :
    wenoNS7Alpha ξ₁ ξ₂ ε s v k =
      weno7IdealWeight k *
        (1 + (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ k v + ε) ^ 2) ^ s) := by
  rw [wenoNS7Alpha]

/-- Normalized `WENO-NS7` nonlinear weight `ω_k^{NS7} = α_k^{NS7} / ∑_{q=0}^3 α_q^{NS7}`
(Eq. (20)). -/
def wenoNS7Weight (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) : ℝ :=
  wenoNS7Alpha ξ₁ ξ₂ ε s v k / ∑ q : Fin 4, wenoNS7Alpha ξ₁ ξ₂ ε s v q

/-- Definitional unfolding of `wenoNS7Weight`. -/
lemma wenoNS7Weight_def (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) :
    wenoNS7Weight ξ₁ ξ₂ ε s v k =
      wenoNS7Alpha ξ₁ ξ₂ ε s v k / ∑ q : Fin 4, wenoNS7Alpha ξ₁ ξ₂ ε s v q := by
  rw [wenoNS7Weight]

/-! ### Time-Stepping Schemes (`lSSPRK(8,7)` and `SSPRK(5,4)`) -/

/-- Final-stage convex combination coefficients `α_{8,k}` of the 8-stage 7th-order linear
SSPRK method `lSSPRK(8,7)` (`arxiv.tex:581`). -/
def lSSPRK87FinalCoeff (k : Fin 8) : ℝ :=
  match k with
  | 0 => 2 / 15
  | 1 => 2 / 7
  | 2 => 2 / 9
  | 3 => 4 / 15
  | 4 => 0
  | 5 => 4 / 45
  | 6 => 0
  | 7 => 1 / 315

/-- Definitional unfolding of `lSSPRK87FinalCoeff`. -/
lemma lSSPRK87FinalCoeff_def (k : Fin 8) :
    lSSPRK87FinalCoeff k = match k with
      | 0 => 2 / 15
      | 1 => 2 / 7
      | 2 => 2 / 9
      | 3 => 4 / 15
      | 4 => 0
      | 5 => 4 / 45
      | 6 => 0
      | 7 => 1 / 315 := by
  rw [lSSPRK87FinalCoeff.eq_def]; fin_cases k <;> rfl

/-- Shu–Osher `α_{i,k}` array for the 8-stage 7th-order linear SSPRK scheme `lSSPRK(8,7)`
(`arxiv.tex:573-582`). -/
def lSSPRK87Alpha : ℕ → ℕ → ℝ
  | 1, 0 => 1
  | 2, 1 => 1
  | 3, 2 => 1
  | 4, 3 => 1
  | 5, 4 => 1
  | 6, 5 => 1
  | 7, 6 => 1
  | 8, 0 => 2 / 15
  | 8, 1 => 2 / 7
  | 8, 2 => 2 / 9
  | 8, 3 => 4 / 15
  | 8, 5 => 4 / 45
  | 8, 7 => 1 / 315
  | _, _ => 0

/-- Definitional unfolding of `lSSPRK87Alpha`. -/
lemma lSSPRK87Alpha_def :
    lSSPRK87Alpha = fun i k ↦ match i, k with
      | 1, 0 => 1
      | 2, 1 => 1
      | 3, 2 => 1
      | 4, 3 => 1
      | 5, 4 => 1
      | 6, 5 => 1
      | 7, 6 => 1
      | 8, 0 => 2 / 15
      | 8, 1 => 2 / 7
      | 8, 2 => 2 / 9
      | 8, 3 => 4 / 15
      | 8, 5 => 4 / 45
      | 8, 7 => 1 / 315
      | _, _ => 0 := by
  ext i k; rw [lSSPRK87Alpha.eq_def]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Shu–Osher `β_{i,k}` array for `lSSPRK(8,7)` (`arxiv.tex:575-582`). -/
def lSSPRK87Beta : ℕ → ℕ → ℝ
  | 1, 0 => 1 / 2
  | 2, 1 => 1 / 2
  | 3, 2 => 1 / 2
  | 4, 3 => 1 / 2
  | 5, 4 => 1 / 2
  | 6, 5 => 1 / 2
  | 7, 6 => 1 / 2
  | 8, 7 => 1 / 630
  | _, _ => 0

/-- Definitional unfolding of `lSSPRK87Beta`. -/
lemma lSSPRK87Beta_def :
    lSSPRK87Beta = fun i k ↦ match i, k with
      | 1, 0 => 1 / 2
      | 2, 1 => 1 / 2
      | 3, 2 => 1 / 2
      | 4, 3 => 1 / 2
      | 5, 4 => 1 / 2
      | 6, 5 => 1 / 2
      | 7, 6 => 1 / 2
      | 8, 7 => 1 / 630
      | _, _ => 0 := by
  ext i k; rw [lSSPRK87Beta.eq_def]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- One time step of the 8-stage 7th-order linear SSPRK method `lSSPRK(8,7)` via
`shuOsherStages`. -/
def lSSPRK87Step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) : V :=
  shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ 8

/-- Definitional unfolding of `lSSPRK87Step`. -/
lemma lSSPRK87Step_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) :
    lSSPRK87Step L Δt u₀ =
      shuOsherStages lSSPRK87Alpha lSSPRK87Beta L Δt u₀ 8 := by
  rw [lSSPRK87Step]

/-- One time step of the 5-stage 4th-order nonlinear SSPRK method `SSPRK(5,4)`
(`arxiv.tex:590-596`). -/
def ssprk54Step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) : V :=
  let u₁ := u₀ + (0.39175222 * Δt) • L u₀
  let u₂ := (0.444370494 : ℝ) • u₀ + (0.5556295 : ℝ) • u₁ + (0.36841059 * Δt) • L u₁
  let u₃ := (0.62010185 : ℝ) • u₀ + (0.379898 : ℝ) • u₂ + (0.25189177 * Δt) • L u₂
  let u₄ := (0.17807995 : ℝ) • u₀ + (0.82192004 : ℝ) • u₃ + (0.5449747 * Δt) • L u₃
  (0.517231 : ℝ) • u₂ + (0.0960597 : ℝ) • u₃ + (0.3867086 : ℝ) • u₄ +
    (0.063692 * Δt) • L u₃ + (0.22600748 * Δt) • L u₄

/-- Definitional unfolding of `ssprk54Step`. -/
lemma ssprk54Step_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) :
    ssprk54Step L Δt u₀ =
      let u₁ := u₀ + (0.39175222 * Δt) • L u₀
      let u₂ := (0.444370494 : ℝ) • u₀ + (0.5556295 : ℝ) • u₁ + (0.36841059 * Δt) • L u₁
      let u₃ := (0.62010185 : ℝ) • u₀ + (0.379898 : ℝ) • u₂ + (0.25189177 * Δt) • L u₂
      let u₄ := (0.17807995 : ℝ) • u₀ + (0.82192004 : ℝ) • u₃ + (0.5449747 * Δt) • L u₃
      (0.517231 : ℝ) • u₂ + (0.0960597 : ℝ) • u₃ + (0.3867086 : ℝ) • u₄ +
        (0.063692 * Δt) • L u₃ + (0.22600748 * Δt) • L u₄ := by
  rw [ssprk54Step]

/-! ### Benchmark Initial Profiles and Euler Fluxes (Section 4) -/

/-- Smooth sinusoidal initial condition `u_0(x) = sin(π x)` (Eq. (23)). -/
def advectionSmoothInit (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x)

/-- Definitional unfolding of `advectionSmoothInit`. -/
lemma advectionSmoothInit_def (x : ℝ) :
    advectionSmoothInit x = Real.sin (Real.pi * x) := by
  rw [advectionSmoothInit]

/-- First-order critical-point initial condition `u_0(x) = sin(π x - sin(π x) / π)` (Eq. (24)). -/
def advectionCrit1Init (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x - Real.sin (Real.pi * x) / Real.pi)

/-- Definitional unfolding of `advectionCrit1Init`. -/
lemma advectionCrit1Init_def (x : ℝ) :
    advectionCrit1Init x = Real.sin (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) := by
  rw [advectionCrit1Init]

/-- Second-order critical-point initial condition `u_0(x) = sin(π x)^3` (Eq. (25)). -/
def advectionCrit2Init (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x)) ^ 3

/-- Definitional unfolding of `advectionCrit2Init`. -/
lemma advectionCrit2Init_def (x : ℝ) :
    advectionCrit2Init x = (Real.sin (Real.pi * x)) ^ 3 := by
  rw [advectionCrit2Init]

/-- Piecewise continuous initial condition with jump discontinuity at `x = 0` (Eq. (21)). -/
def advectionJumpInit (x : ℝ) : ℝ :=
  if x < 0 then -Real.sin (Real.pi * x) - x ^ 3 / 2
  else -Real.sin (Real.pi * x) - x ^ 3 / 2 + 1

/-- Definitional unfolding of `advectionJumpInit`. -/
lemma advectionJumpInit_def (x : ℝ) :
    advectionJumpInit x =
      if x < 0 then -Real.sin (Real.pi * x) - x ^ 3 / 2
      else -Real.sin (Real.pi * x) - x ^ 3 / 2 + 1 := by
  rw [advectionJumpInit]

/-- Composite initial profile combining Gaussian, square, triangle, and half-ellipse waves
(Eq. (26)). -/
def advectionCompositeInit (x : ℝ) : ℝ :=
  let δ : ℝ := 0.005
  let a : ℝ := 0.5
  let z : ℝ := -0.7
  let α : ℝ := 10
  let β : ℝ := Real.log 2 / (36 * δ ^ 2)
  let G := fun y c ↦ Real.exp (-β * (y - c) ^ 2)
  let F := fun y c ↦ Real.sqrt (max (1 - α ^ 2 * (y - c) ^ 2) 0)
  if -0.8 ≤ x ∧ x ≤ -0.6 then (G x (z - δ) + G x (z + δ) + 4 * G x z) / 6
  else if -0.4 ≤ x ∧ x ≤ -0.2 then 1
  else if 0 ≤ x ∧ x ≤ 0.2 then 1 - |10 * (x - 0.1)|
  else if 0.4 ≤ x ∧ x ≤ 0.6 then (F x (a - δ) + F x (a + δ) + 4 * F x a) / 6
  else 0

/-- Definitional unfolding of `advectionCompositeInit`. -/
lemma advectionCompositeInit_def (x : ℝ) :
    advectionCompositeInit x =
      let δ : ℝ := 0.005
      let a : ℝ := 0.5
      let z : ℝ := -0.7
      let α : ℝ := 10
      let β : ℝ := Real.log 2 / (36 * δ ^ 2)
      let G := fun y c ↦ Real.exp (-β * (y - c) ^ 2)
      let F := fun y c ↦ Real.sqrt (max (1 - α ^ 2 * (y - c) ^ 2) 0)
      if -0.8 ≤ x ∧ x ≤ -0.6 then (G x (z - δ) + G x (z + δ) + 4 * G x z) / 6
      else if -0.4 ≤ x ∧ x ≤ -0.2 then 1
      else if 0 ≤ x ∧ x ≤ 0.2 then 1 - |10 * (x - 0.1)|
      else if 0.4 ≤ x ∧ x ≤ 0.6 then (F x (a - δ) + F x (a + δ) + 4 * F x a) / 6
      else 0 := by
  rw [advectionCompositeInit]

/-- 1D ideal-gas equation of state for total energy `E = p / (γ - 1) + (1 / 2) ρ u^2`
(`arxiv.tex:879`). -/
def euler1DTotalEnergy (γ ρ u p : ℝ) : ℝ :=
  p / (γ - 1) + (1 / 2) * ρ * u ^ 2

/-- Definitional unfolding of `euler1DTotalEnergy`. -/
lemma euler1DTotalEnergy_def (γ ρ u p : ℝ) :
    euler1DTotalEnergy γ ρ u p = p / (γ - 1) + (1 / 2) * ρ * u ^ 2 := by
  rw [euler1DTotalEnergy]

/-- 1D ideal-gas pressure recovered from conserved variables `(ρ, m, E)` where `m = ρ u`. -/
def euler1DPressure (γ ρ m E : ℝ) : ℝ :=
  (γ - 1) * (E - (1 / 2) * (m ^ 2 / ρ))

/-- Definitional unfolding of `euler1DPressure`. -/
lemma euler1DPressure_def (γ ρ m E : ℝ) :
    euler1DPressure γ ρ m E = (γ - 1) * (E - (1 / 2) * (m ^ 2 / ρ)) := by
  rw [euler1DPressure]

/-- 1D compressible Euler physical flux `F(ρ, m, E)` (Eq. (30)). -/
def euler1DFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ρ := U 0
  let m := U 1
  let E := U 2
  let p := euler1DPressure γ ρ m E
  ![m, m ^ 2 / ρ + p, (m / ρ) * (E + p)]

/-- Definitional unfolding of `euler1DFlux`. -/
lemma euler1DFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U =
      let ρ := U 0
      let m := U 1
      let E := U 2
      let p := euler1DPressure γ ρ m E
      ![m, m ^ 2 / ρ + p, (m / ρ) * (E + p)] := by
  rw [euler1DFlux]

/-- 2D ideal-gas equation of state for total energy `E = p / (γ - 1) + (1 / 2) ρ (u^2 + v^2)`
(`arxiv.tex:1002`). -/
def euler2DTotalEnergy (γ ρ u v p : ℝ) : ℝ :=
  p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)

/-- Definitional unfolding of `euler2DTotalEnergy`. -/
lemma euler2DTotalEnergy_def (γ ρ u v p : ℝ) :
    euler2DTotalEnergy γ ρ u v p = p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2) := by
  rw [euler2DTotalEnergy]

/-- 2D ideal-gas pressure recovered from conserved variables `(ρ, m_x, m_y, E)`. -/
def euler2DPressure (γ ρ mx my E : ℝ) : ℝ :=
  (γ - 1) * (E - (1 / 2) * ((mx ^ 2 + my ^ 2) / ρ))

/-- Definitional unfolding of `euler2DPressure`. -/
lemma euler2DPressure_def (γ ρ mx my E : ℝ) :
    euler2DPressure γ ρ mx my E = (γ - 1) * (E - (1 / 2) * ((mx ^ 2 + my ^ 2) / ρ)) := by
  rw [euler2DPressure]

/-! ### Comparison Schemes: WENO-BS and WENO-Z (Appendix) -/

/-- Balsara–Shu seventh-order `L_2`-norm smoothness indicator `β_k^{BS}` (Eq. (37)). -/
def wenoBSBeta (k : Fin 4) (v : Fin 7 → ℝ) : ℝ :=
  match k with
  | 0 => (v 0 * (547 * v 0 - 3882 * v 1 + 4642 * v 2 - 1854 * v 3) +
      v 1 * (7043 * v 1 - 17246 * v 2 + 7042 * v 3) +
      v 2 * (11003 * v 2 - 9402 * v 3) + 2107 * v 3 ^ 2) / 240
  | 1 => (v 1 * (267 * v 1 - 1642 * v 2 + 1602 * v 3 - 494 * v 4) +
      v 2 * (2843 * v 2 - 5966 * v 3 + 1922 * v 4) +
      v 3 * (3443 * v 3 - 2522 * v 4) + 547 * v 4 ^ 2) / 240
  | 2 => (v 2 * (547 * v 2 - 2522 * v 3 + 1922 * v 4 - 494 * v 5) +
      v 3 * (3443 * v 3 - 5966 * v 4 + 1602 * v 5) +
      v 4 * (2843 * v 4 - 1642 * v 5) + 267 * v 5 ^ 2) / 240
  | 3 => (v 3 * (2107 * v 3 - 9402 * v 4 + 7042 * v 5 - 1854 * v 6) +
      v 4 * (11003 * v 4 - 17246 * v 5 + 4642 * v 6) +
      v 5 * (7043 * v 5 - 3882 * v 6) + 547 * v 6 ^ 2) / 240

/-- Definitional unfolding of `wenoBSBeta`. -/
lemma wenoBSBeta_def (k : Fin 4) (v : Fin 7 → ℝ) :
    wenoBSBeta k v = match k with
      | 0 => (v 0 * (547 * v 0 - 3882 * v 1 + 4642 * v 2 - 1854 * v 3) +
          v 1 * (7043 * v 1 - 17246 * v 2 + 7042 * v 3) +
          v 2 * (11003 * v 2 - 9402 * v 3) + 2107 * v 3 ^ 2) / 240
      | 1 => (v 1 * (267 * v 1 - 1642 * v 2 + 1602 * v 3 - 494 * v 4) +
          v 2 * (2843 * v 2 - 5966 * v 3 + 1922 * v 4) +
          v 3 * (3443 * v 3 - 2522 * v 4) + 547 * v 4 ^ 2) / 240
      | 2 => (v 2 * (547 * v 2 - 2522 * v 3 + 1922 * v 4 - 494 * v 5) +
          v 3 * (3443 * v 3 - 5966 * v 4 + 1602 * v 5) +
          v 4 * (2843 * v 4 - 1642 * v 5) + 267 * v 5 ^ 2) / 240
      | 3 => (v 3 * (2107 * v 3 - 9402 * v 4 + 7042 * v 5 - 1854 * v 6) +
          v 4 * (11003 * v 4 - 17246 * v 5 + 4642 * v 6) +
          v 5 * (7043 * v 5 - 3882 * v 6) + 547 * v 6 ^ 2) / 240 := by
  rw [wenoBSBeta.eq_def]; fin_cases k <;> rfl

/-- Unnormalized `WENO-BS` weight `α_k^{BS} = d_k / (ε + β_k)^p` (`arxiv.tex:1063`). -/
def wenoBSAlpha (ε : ℝ) (p : ℕ) (β : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  weno7IdealWeight k / (ε + β k) ^ p

/-- Definitional unfolding of `wenoBSAlpha`. -/
lemma wenoBSAlpha_def (ε : ℝ) (p : ℕ) (β : Fin 4 → ℝ) (k : Fin 4) :
    wenoBSAlpha ε p β k = weno7IdealWeight k / (ε + β k) ^ p := by
  rw [wenoBSAlpha]

/-- Normalized `WENO-BS` nonlinear weight (`arxiv.tex:1063`). -/
def wenoBSWeight (ε : ℝ) (p : ℕ) (β : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  wenoBSAlpha ε p β k / ∑ q : Fin 4, wenoBSAlpha ε p β q

/-- Definitional unfolding of `wenoBSWeight`. -/
lemma wenoBSWeight_def (ε : ℝ) (p : ℕ) (β : Fin 4 → ℝ) (k : Fin 4) :
    wenoBSWeight ε p β k = wenoBSAlpha ε p β k / ∑ q : Fin 4, wenoBSAlpha ε p β q := by
  rw [wenoBSWeight]

/-- Castro et al. seventh-order global smoothness indicator `τ_7 = |β_0 - β_1 - β_2 + β_3|`
(Eq. (39)). -/
def wenoZTau7Castro (β : Fin 4 → ℝ) : ℝ :=
  |β 0 - β 1 - β 2 + β 3|

/-- Definitional unfolding of `wenoZTau7Castro`. -/
lemma wenoZTau7Castro_def (β : Fin 4 → ℝ) :
    wenoZTau7Castro β = |β 0 - β 1 - β 2 + β 3| := by
  rw [wenoZTau7Castro]

/-- Don–Borges seventh-order global smoothness indicator `τ_7 = |β_0 + 3 β_1 - 3 β_2 - β_3|`
(Eq. (40)). -/
def wenoZTau7DonBorges (β : Fin 4 → ℝ) : ℝ :=
  |β 0 + 3 * β 1 - 3 * β 2 - β 3|

/-- Definitional unfolding of `wenoZTau7DonBorges`. -/
lemma wenoZTau7DonBorges_def (β : Fin 4 → ℝ) :
    wenoZTau7DonBorges β = |β 0 + 3 * β 1 - 3 * β 2 - β 3| := by
  rw [wenoZTau7DonBorges]

/-- Unnormalized `WENO-Z` weight `α_k^z = d_k (1 + (τ / (β_k + ε))^p)` (Eq. (38)). -/
def wenoZAlpha (ε τ : ℝ) (p : ℕ) (β : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  weno7IdealWeight k * (1 + (τ / (β k + ε)) ^ p)

/-- Definitional unfolding of `wenoZAlpha`. -/
lemma wenoZAlpha_def (ε τ : ℝ) (p : ℕ) (β : Fin 4 → ℝ) (k : Fin 4) :
    wenoZAlpha ε τ p β k = weno7IdealWeight k * (1 + (τ / (β k + ε)) ^ p) := by
  rw [wenoZAlpha]

/-- Normalized `WENO-Z` nonlinear weight (Eq. (38)). -/
def wenoZWeight (ε τ : ℝ) (p : ℕ) (β : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  wenoZAlpha ε τ p β k / ∑ q : Fin 4, wenoZAlpha ε τ p β q

/-- Definitional unfolding of `wenoZWeight`. -/
lemma wenoZWeight_def (ε τ : ℝ) (p : ℕ) (β : Fin 4 → ℝ) (k : Fin 4) :
    wenoZWeight ε τ p β k = wenoZAlpha ε τ p β k / ∑ q : Fin 4, wenoZAlpha ε τ p β q := by
  rw [wenoZWeight]

end Papers.arxiv_1611_06755
