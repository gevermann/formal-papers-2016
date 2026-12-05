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
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_1611_06755.Defs

/-!
# Generalized Undivided Difference Operators and WENO-NS7 Smoothness Weights

Formalization of Section 3 of Rathan and Naga Raju (`arXiv:1611.06755v1`): invertibility of the
local `4 × 4` Vandermonde system, exact stencil coefficients of the generalized undivided
difference operators `L_{s,k}`, Theorem 3.1 (`O(Δx^4)` derivative approximation), exact `O(Δx^5)`
Taylor expansions with explicit fourth-derivative error coefficients, and positivity, partition-of-
unity, and perturbation bounds for the `WENO-NS7` nonlinear weights.

## Main declarations

- `Papers.arxiv_1611_06755.det_weno7Vandermonde_ne_zero`, `isUnit_weno7Vandermonde`:
  invertibility of the local `4 × 4` Vandermonde-type matrix `weno7Vandermonde k`.
- `Papers.arxiv_1611_06755.wenoNS7DiffCoeff`, `wenoNS7DiffOp_eq_sum_coeff`,
  `wenoNS7DiffCoeff_vandermonde_eq`: exact solution of the Vandermonde linear system for `L_{s,k}`.
- `Papers.arxiv_1611_06755.wenoNS7_printed_L21_fails_const`: counterexample documenting the
  `arxiv.tex:426` coefficient typo (`-3 f_{j-2}` vs `-f_{j-2}`).
- `Papers.arxiv_1611_06755.wenoNS7LocalBeta_nonneg`, `wenoNS7GlobalZeta_nonneg`,
  `wenoNS7Weight_pos`, `wenoNS7Weight_lt_one`, `sum_wenoNS7Weight_eq_one`,
  `wenoNS7Weight_of_eq_beta`, `wenoNS7Weight_sub_ideal`, `abs_wenoNS7Weight_sub_ideal_le`:
  invariance, convexity, and perturbation bounds for the `WENO-NS7` indicators and weights.
- `Papers.arxiv_1611_06755.wenoNS7DiffOp_taylor_isBigO_four`: Theorem 3.1 (`O(Δx^4)` accuracy of
  `L_{s,k} f(x_{j+1/2})` for `C^4` functions).
- `Papers.arxiv_1611_06755.wenoNS7DiffOpFourthCoeff`, `wenoNS7DiffOp_taylor_isBigO_five`:
  exact `O(Δx^5)` Taylor expansions of `L_{s,k} f(x_{j+1/2})` for `C^5` functions.

## Source correspondence

- `arxiv.tex` (`arXiv:1611.06755v1`): Section 3 (lines 370–489, Eqs. (10)–(14), and Theorem 3.1).

## Formalization notes

- In Section 3 (`arxiv.tex:426`), `L_{2,1} f` is printed with `-3 f_{j-2}` instead of `-f_{j-2}`;
  `wenoNS7_printed_L21_fails_const` verifies that the printed formula does not annihilate
  constants.
- In Section 3 (`arxiv.tex:469`), the `O(Δx^4)` coefficient of `L_{3,3} f` is printed as `-1`
  instead of `+1` (`wenoNS7DiffOpFourthCoeff 2 3 = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_1611_06755

open Asymptotics Filter
open scoped Matrix Topology

/-! ### Local Vandermonde System and Generalized Undivided Difference Coefficients -/

/-- Stencil coefficient vector `c_k^{[s]} = (c_{k,0}^{[s]}, ..., c_{k,3}^{[s]})` solving the
`4 × 4` Vandermonde system (Eq. (12)) for derivative order `s.1 + 1` (`s ∈ {0, 1, 2}`) on
sub-stencil `S^k(j)` (`k ∈ {0, 1, 2, 3}`). -/
def wenoNS7DiffCoeff (s : Fin 3) (k : Fin 4) : Fin 4 → ℝ :=
  match s, k with
  | 0, 0 => ![-23 / 24, 93 / 24, -141 / 24, 71 / 24]
  | 0, 1 => ![1 / 24, -3 / 24, -21 / 24, 23 / 24]
  | 0, 2 => ![1 / 24, -27 / 24, 27 / 24, -1 / 24]
  | 0, 3 => ![-23 / 24, 21 / 24, 3 / 24, -1 / 24]
  | 1, 0 => ![-3 / 2, 11 / 2, -13 / 2, 5 / 2]
  | 1, 1 => ![-1 / 2, 5 / 2, -7 / 2, 3 / 2]
  | 1, 2 => ![1 / 2, -1 / 2, -1 / 2, 1 / 2]
  | 1, 3 => ![3 / 2, -7 / 2, 5 / 2, -1 / 2]
  | 2, 0 => ![-1, 3, -3, 1]
  | 2, 1 => ![-1, 3, -3, 1]
  | 2, 2 => ![-1, 3, -3, 1]
  | 2, 3 => ![-1, 3, -3, 1]

/-- Definitional unfolding of `wenoNS7DiffCoeff`. -/
lemma wenoNS7DiffCoeff_def (s : Fin 3) (k : Fin 4) :
    wenoNS7DiffCoeff s k = match s, k with
      | 0, 0 => ![-23 / 24, 93 / 24, -141 / 24, 71 / 24]
      | 0, 1 => ![1 / 24, -3 / 24, -21 / 24, 23 / 24]
      | 0, 2 => ![1 / 24, -27 / 24, 27 / 24, -1 / 24]
      | 0, 3 => ![-23 / 24, 21 / 24, 3 / 24, -1 / 24]
      | 1, 0 => ![-3 / 2, 11 / 2, -13 / 2, 5 / 2]
      | 1, 1 => ![-1 / 2, 5 / 2, -7 / 2, 3 / 2]
      | 1, 2 => ![1 / 2, -1 / 2, -1 / 2, 1 / 2]
      | 1, 3 => ![3 / 2, -7 / 2, 5 / 2, -1 / 2]
      | 2, 0 => ![-1, 3, -3, 1]
      | 2, 1 => ![-1, 3, -3, 1]
      | 2, 2 => ![-1, 3, -3, 1]
      | 2, 3 => ![-1, 3, -3, 1] := by
  rw [wenoNS7DiffCoeff.eq_def]; fin_cases s <;> fin_cases k <;> rfl

/-- The normalized offsets `weno7Offset k q = k + q - 7/2` on sub-stencil `k` are distinct. -/
lemma weno7Offset_injective (k : Fin 4) : Function.Injective (weno7Offset k) := by
  intro q₁ q₂ hq
  rw [weno7Offset_def, weno7Offset_def] at hq
  have hcast : (q₁.1 : ℝ) = (q₂.1 : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hcast)

private lemma weno7Vandermonde_eq_diagonal_mul_transpose (k : Fin 4) :
    weno7Vandermonde k =
      Matrix.diagonal (fun m : Fin 4 ↦ ((m.1.factorial : ℝ))⁻¹) *
        (Matrix.vandermonde (fun q : Fin 4 ↦ weno7Offset k q))ᵀ := by
  ext m q
  simp only [weno7Vandermonde_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [Finset.sum_eq_single m]
  · simp [div_eq_inv_mul]
  · intro i _ him
    simp [him.symm]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- The local `4 × 4` Vandermonde-type matrix `weno7Vandermonde k` has nonzero determinant
(Eq. (12)). -/
theorem det_weno7Vandermonde_ne_zero (k : Fin 4) : (weno7Vandermonde k).det ≠ 0 := by
  rw [weno7Vandermonde_eq_diagonal_mul_transpose, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_transpose]
  refine mul_ne_zero ?_ ?_
  · rw [Fin.prod_univ_four]
    norm_num
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    exact weno7Offset_injective k

/-- The local `4 × 4` Vandermonde-type matrix `weno7Vandermonde k` is invertible (Eq. (12)). -/
theorem isUnit_weno7Vandermonde (k : Fin 4) : IsUnit (weno7Vandermonde k) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_weno7Vandermonde_ne_zero k))

/-- Expression of `wenoNS7DiffOp s k v` as the linear combination of sub-stencil values with
coefficients `wenoNS7DiffCoeff s k` (Eq. (11)). -/
theorem wenoNS7DiffOp_eq_sum_coeff (s : Fin 3) (k : Fin 4) (v : Fin 7 → ℝ) :
    wenoNS7DiffOp s k v =
      ∑ q : Fin 4, wenoNS7DiffCoeff s k q * v ⟨k.1 + q.1, by omega⟩ := by
  rw [wenoNS7DiffOp_def, wenoNS7DiffCoeff_def, Fin.sum_univ_four]
  fin_cases s <;> fin_cases k <;> dsimp <;> ring

/-- The coefficient vector `wenoNS7DiffCoeff s k` solves the normalized Vandermonde linear
system `M_{k,j} c_k^{[s]} = e_{s+1}` (Eq. (12), `arxiv.tex:405-419`). -/
theorem wenoNS7DiffCoeff_vandermonde_eq (s : Fin 3) (k m : Fin 4) :
    ∑ q : Fin 4, weno7Vandermonde k m q * wenoNS7DiffCoeff s k q =
      if m.1 = s.1 + 1 then 1 else 0 := by
  fin_cases s <;> fin_cases k <;> fin_cases m <;>
    simp [Fin.sum_univ_four, weno7Vandermonde_apply, weno7Offset_def, wenoNS7DiffCoeff_def] <;>
    norm_num

/-- Matrix-vector form `M_{k,j} c_k^{[s]} = e_{s+1}` of `wenoNS7DiffCoeff_vandermonde_eq`. -/
theorem weno7Vandermonde_mulVec_diffCoeff (s : Fin 3) (k : Fin 4) :
    (weno7Vandermonde k).mulVec (wenoNS7DiffCoeff s k) =
      fun m : Fin 4 ↦ if m.1 = s.1 + 1 then 1 else 0 := by
  funext m
  exact wenoNS7DiffCoeff_vandermonde_eq s k m

/-- Counterexample showing that the formula for `L_{2,1} f` printed in `arxiv.tex:426`
(`(-3 f_{j-2} + 5 f_{j-1} - 7 f_j + 3 f_{j+1}) / 2`) fails to vanish on the constant sequence
`f ≡ 1`, confirming the typo for `-f_{j-2}`. -/
theorem wenoNS7_printed_L21_fails_const :
    (-3 * (1 : ℝ) + 5 * 1 - 7 * 1 + 3 * 1) / 2 ≠ 0 := by
  norm_num

/-! ### Algebraic Invariance, Positivity, and Weight Perturbation Bounds -/

/-- Each generalized undivided difference operator `L_{s,k}` vanishes on constant stencils. -/
theorem wenoNS7DiffOp_const (s : Fin 3) (k : Fin 4) (c : ℝ) :
    wenoNS7DiffOp s k (fun _ ↦ c) = 0 := by
  rw [wenoNS7DiffOp_def]
  fin_cases s <;> fin_cases k <;> dsimp <;> ring

/-- Each generalized undivided difference operator `L_{s,k}` is invariant under adding a
constant to every stencil entry. -/
theorem wenoNS7DiffOp_add_const (s : Fin 3) (k : Fin 4) (v : Fin 7 → ℝ) (c : ℝ) :
    wenoNS7DiffOp s k (fun i ↦ v i + c) = wenoNS7DiffOp s k v := by
  rw [wenoNS7DiffOp_def, wenoNS7DiffOp_def]
  fin_cases s <;> fin_cases k <;> dsimp <;> ring

/-- Non-negativity of the local `L_1`-based smoothness indicator `β_k` when `0 ≤ ξ₁` and `0 ≤ ξ₂`
(Eq. (10)). -/
theorem wenoNS7LocalBeta_nonneg {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂)
    (k : Fin 4) (v : Fin 7 → ℝ) : 0 ≤ wenoNS7LocalBeta ξ₁ ξ₂ k v := by
  rw [wenoNS7LocalBeta_def]
  positivity

/-- Every local smoothness indicator `β_k` vanishes on constant stencils. -/
theorem wenoNS7LocalBeta_const (ξ₁ ξ₂ c : ℝ) (k : Fin 4) :
    wenoNS7LocalBeta ξ₁ ξ₂ k (fun _ ↦ c) = 0 := by
  simp [wenoNS7LocalBeta_def, wenoNS7DiffOp_const]

/-- Every local smoothness indicator `β_k` is invariant under additive constants. -/
theorem wenoNS7LocalBeta_add_const (ξ₁ ξ₂ : ℝ) (k : Fin 4) (v : Fin 7 → ℝ) (c : ℝ) :
    wenoNS7LocalBeta ξ₁ ξ₂ k (fun i ↦ v i + c) = wenoNS7LocalBeta ξ₁ ξ₂ k v := by
  simp [wenoNS7LocalBeta_def, wenoNS7DiffOp_add_const]

/-- Non-negativity of the global smoothness indicator `ζ = |β_0 - β_3|^2` (Eq. (14)). -/
theorem wenoNS7GlobalZeta_nonneg (ξ₁ ξ₂ : ℝ) (v : Fin 7 → ℝ) :
    0 ≤ wenoNS7GlobalZeta ξ₁ ξ₂ v := by
  rw [wenoNS7GlobalZeta_def]
  positivity

/-- The global smoothness indicator `ζ` vanishes on constant stencils. -/
theorem wenoNS7GlobalZeta_const (ξ₁ ξ₂ c : ℝ) :
    wenoNS7GlobalZeta ξ₁ ξ₂ (fun _ ↦ c) = 0 := by
  simp [wenoNS7GlobalZeta_def, wenoNS7LocalBeta_const]

/-- The global smoothness indicator `ζ` is invariant under additive constants. -/
theorem wenoNS7GlobalZeta_add_const (ξ₁ ξ₂ : ℝ) (v : Fin 7 → ℝ) (c : ℝ) :
    wenoNS7GlobalZeta ξ₁ ξ₂ (fun i ↦ v i + c) = wenoNS7GlobalZeta ξ₁ ξ₂ v := by
  simp [wenoNS7GlobalZeta_def, wenoNS7LocalBeta_add_const]

private lemma wenoNS7Ratio_nonneg (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) :
    0 ≤ (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ k v + ε) ^ 2) ^ s := by
  have hζ := wenoNS7GlobalZeta_nonneg ξ₁ ξ₂ v
  positivity

/-- Strict positivity of the unnormalized `WENO-NS7` weight `α_k^{NS7}` (Eq. (13)). -/
theorem wenoNS7Alpha_pos (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) :
    0 < wenoNS7Alpha ξ₁ ξ₂ ε s v k := by
  rw [wenoNS7Alpha_def]
  have hr := wenoNS7Ratio_nonneg ξ₁ ξ₂ ε s v k
  have hd := weno7IdealWeight_pos k
  nlinarith

/-- Lower bound `1 ≤ ∑_{k=0}^3 α_k^{NS7}` on the sum of unnormalized `WENO-NS7` weights. -/
theorem one_le_sum_wenoNS7Alpha (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) :
    1 ≤ ∑ k : Fin 4, wenoNS7Alpha ξ₁ ξ₂ ε s v k := by
  have hle : ∀ k : Fin 4, weno7IdealWeight k ≤ wenoNS7Alpha ξ₁ ξ₂ ε s v k := fun k ↦ by
    rw [wenoNS7Alpha_def]
    have hr := wenoNS7Ratio_nonneg ξ₁ ξ₂ ε s v k
    nlinarith [weno7IdealWeight_pos k]
  calc (1 : ℝ) = ∑ k : Fin 4, weno7IdealWeight k := sum_weno7IdealWeight_eq_one.symm
    _ ≤ ∑ k : Fin 4, wenoNS7Alpha ξ₁ ξ₂ ε s v k := Finset.sum_le_sum fun k _ ↦ hle k

/-- Strict positivity of the normalized `WENO-NS7` nonlinear weight `ω_k^{NS7}` (Eq. (13)). -/
theorem wenoNS7Weight_pos (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) :
    0 < wenoNS7Weight ξ₁ ξ₂ ε s v k := by
  rw [wenoNS7Weight_def]
  exact div_pos (wenoNS7Alpha_pos ξ₁ ξ₂ ε s v k)
    (lt_of_lt_of_le zero_lt_one (one_le_sum_wenoNS7Alpha ξ₁ ξ₂ ε s v))

/-- Partition of unity `∑_{k=0}^3 ω_k^{NS7} = 1` for the `WENO-NS7` nonlinear weights. -/
theorem sum_wenoNS7Weight_eq_one (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) :
    ∑ k : Fin 4, wenoNS7Weight ξ₁ ξ₂ ε s v k = 1 := by
  simp only [wenoNS7Weight_def, ← Finset.sum_div]
  exact div_self (lt_of_lt_of_le zero_lt_one (one_le_sum_wenoNS7Alpha ξ₁ ξ₂ ε s v)).ne'

/-- Strict upper bound `ω_k^{NS7} < 1` for each normalized `WENO-NS7` nonlinear weight. -/
theorem wenoNS7Weight_lt_one (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) :
    wenoNS7Weight ξ₁ ξ₂ ε s v k < 1 := by
  have hsum := sum_wenoNS7Weight_eq_one ξ₁ ξ₂ ε s v
  have hpos := fun l ↦ wenoNS7Weight_pos ξ₁ ξ₂ ε s v l
  rw [Fin.sum_univ_four] at hsum
  fin_cases k
  · exact (by linarith [hpos 1, hpos 2, hpos 3] : wenoNS7Weight ξ₁ ξ₂ ε s v 0 < 1)
  · exact (by linarith [hpos 0, hpos 2, hpos 3] : wenoNS7Weight ξ₁ ξ₂ ε s v 1 < 1)
  · exact (by linarith [hpos 0, hpos 1, hpos 3] : wenoNS7Weight ξ₁ ξ₂ ε s v 2 < 1)
  · exact (by linarith [hpos 0, hpos 1, hpos 2] : wenoNS7Weight ξ₁ ξ₂ ε s v 3 < 1)

/-- Equal local smoothness indicators `β_0 = β_1 = β_2 = β_3 = c` recover the ideal linear
weights `d_k` for `WENO-NS7`. -/
theorem wenoNS7Weight_of_eq_beta {ξ₁ ξ₂ ε c : ℝ} {s : ℕ} {v : Fin 7 → ℝ}
    (hβ : ∀ l : Fin 4, wenoNS7LocalBeta ξ₁ ξ₂ l v = c) (k : Fin 4) :
    wenoNS7Weight ξ₁ ξ₂ ε s v k = weno7IdealWeight k := by
  have hfac : 0 < 1 + (wenoNS7GlobalZeta ξ₁ ξ₂ v / (c + ε) ^ 2) ^ s := by
    have hζ := wenoNS7GlobalZeta_nonneg ξ₁ ξ₂ v
    positivity
  rw [wenoNS7Weight_def]
  simp only [wenoNS7Alpha_def, hβ, ← Finset.sum_mul, sum_weno7IdealWeight_eq_one, one_mul]
  field_simp [hfac.ne']

/-- On constant stencils, the normalized `WENO-NS7` nonlinear weights equal the ideal linear
weights `d_k`. -/
theorem wenoNS7Weight_const (ξ₁ ξ₂ ε c : ℝ) (s : ℕ) (k : Fin 4) :
    wenoNS7Weight ξ₁ ξ₂ ε s (fun _ ↦ c) k = weno7IdealWeight k :=
  wenoNS7Weight_of_eq_beta (fun l ↦ wenoNS7LocalBeta_const ξ₁ ξ₂ c l) k

/-- Exact deviation identity expressing `ω_k^{NS7} - d_k` in terms of the ratios
`r_l = (ζ / (β_l + ε)^2)^s`. -/
theorem wenoNS7Weight_sub_ideal (ξ₁ ξ₂ ε : ℝ) (s : ℕ) (v : Fin 7 → ℝ) (k : Fin 4) :
    wenoNS7Weight ξ₁ ξ₂ ε s v k - weno7IdealWeight k =
      weno7IdealWeight k *
        ((wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ k v + ε) ^ 2) ^ s -
          ∑ l : Fin 4, weno7IdealWeight l *
            (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ l v + ε) ^ 2) ^ s) /
        (1 + ∑ l : Fin 4, weno7IdealWeight l *
          (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ l v + ε) ^ 2) ^ s) := by
  have hsum : ∑ l : Fin 4, wenoNS7Alpha ξ₁ ξ₂ ε s v l =
      1 + ∑ l : Fin 4, weno7IdealWeight l *
        (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ l v + ε) ^ 2) ^ s := by
    simp only [wenoNS7Alpha_def, mul_add, mul_one, Finset.sum_add_distrib,
      sum_weno7IdealWeight_eq_one]
  have hpos : 0 < 1 + ∑ l : Fin 4, weno7IdealWeight l *
      (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ l v + ε) ^ 2) ^ s := by
    rw [← hsum]
    exact lt_of_lt_of_le zero_lt_one (one_le_sum_wenoNS7Alpha ξ₁ ξ₂ ε s v)
  rw [wenoNS7Weight_def, hsum, wenoNS7Alpha_def]
  field_simp [hpos.ne']
  ring

/-- Sharp perturbation bound for `WENO-NS7`: if `0 ≤ M ≤ β_l` for all `l : Fin 4` and `0 < ε`,
then `|ω_k^{NS7} - d_k| ≤ d_k * (ζ / (M + ε)^2)^s`. -/
theorem abs_wenoNS7Weight_sub_ideal_le_of_le {ξ₁ ξ₂ ε M : ℝ} {s : ℕ} {v : Fin 7 → ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hβ : ∀ l : Fin 4, M ≤ wenoNS7LocalBeta ξ₁ ξ₂ l v) (k : Fin 4) :
    |wenoNS7Weight ξ₁ ξ₂ ε s v k - weno7IdealWeight k| ≤
      weno7IdealWeight k * (wenoNS7GlobalZeta ξ₁ ξ₂ v / (M + ε) ^ 2) ^ s := by
  rw [wenoNS7Weight_sub_ideal]
  set r : Fin 4 → ℝ := fun l ↦
    (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ l v + ε) ^ 2) ^ s
  set B : ℝ := (wenoNS7GlobalZeta ξ₁ ξ₂ v / (M + ε) ^ 2) ^ s
  have hζ := wenoNS7GlobalZeta_nonneg ξ₁ ξ₂ v
  have hr_nonneg : ∀ l, 0 ≤ r l := fun l ↦ wenoNS7Ratio_nonneg ξ₁ ξ₂ ε s v l
  have hr_le : ∀ l, r l ≤ B := fun l ↦ by
    refine pow_le_pow_left₀ (div_nonneg hζ (sq_nonneg _)) ?_ s
    refine div_le_div_of_nonneg_left hζ (sq_pos_of_pos (by linarith)) ?_
    exact sq_le_sq.mpr
      (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hβ l])]; linarith [hβ l])
  have havg_nonneg : 0 ≤ ∑ l : Fin 4, weno7IdealWeight l * r l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (weno7IdealWeight_nonneg l) (hr_nonneg l)
  have havg_le : ∑ l : Fin 4, weno7IdealWeight l * r l ≤ B := by
    calc ∑ l : Fin 4, weno7IdealWeight l * r l
        ≤ ∑ l : Fin 4, weno7IdealWeight l * B :=
          Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (hr_le l) (weno7IdealWeight_nonneg l)
      _ = B := by rw [← Finset.sum_mul, sum_weno7IdealWeight_eq_one, one_mul]
  have hdiff : |r k - ∑ l : Fin 4, weno7IdealWeight l * r l| ≤ B :=
    abs_sub_le_iff.mpr ⟨by linarith [hr_le k, havg_nonneg], by linarith [hr_nonneg k, havg_le]⟩
  have hden_ge : 1 ≤ 1 + ∑ l : Fin 4, weno7IdealWeight l * r l := by linarith
  have hden_pos : 0 < 1 + ∑ l : Fin 4, weno7IdealWeight l * r l := by linarith
  rw [abs_div, abs_mul, abs_of_pos (weno7IdealWeight_pos k), abs_of_pos hden_pos]
  calc weno7IdealWeight k * |r k - ∑ l : Fin 4, weno7IdealWeight l * r l| /
        (1 + ∑ l : Fin 4, weno7IdealWeight l * r l)
      ≤ weno7IdealWeight k * |r k - ∑ l : Fin 4, weno7IdealWeight l * r l| / 1 :=
        div_le_div_of_nonneg_left (mul_nonneg (weno7IdealWeight_nonneg k) (abs_nonneg _))
          zero_lt_one hden_ge
    _ ≤ weno7IdealWeight k * B := by
        rw [div_one]
        exact mul_le_mul_of_nonneg_left hdiff (weno7IdealWeight_nonneg k)

/-- Global perturbation bound `|ω_k^{NS7} - d_k| ≤ d_k * (ζ / ε^2)^s` for `0 ≤ ξ₁, ξ₂` and
`0 < ε`. -/
theorem abs_wenoNS7Weight_sub_ideal_le {ξ₁ ξ₂ ε : ℝ} {s : ℕ} {v : Fin 7 → ℝ}
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hε : 0 < ε) (k : Fin 4) :
    |wenoNS7Weight ξ₁ ξ₂ ε s v k - weno7IdealWeight k| ≤
      weno7IdealWeight k * (wenoNS7GlobalZeta ξ₁ ξ₂ v / ε ^ 2) ^ s := by
  simpa using abs_wenoNS7Weight_sub_ideal_le_of_le (v := v) (s := s) hε le_rfl
    (fun l ↦ wenoNS7LocalBeta_nonneg hξ₁ hξ₂ l v) k

/-! ### Theorem 3.1 and Exact `O(Δx^5)` Taylor Expansions -/

private lemma weno7Stencil_sub_half_apply (f : ℝ → ℝ) (x₀ h : ℝ) (k q : Fin 4) :
    weno7Stencil f (x₀ - h / 2) h ⟨k.1 + q.1, by omega⟩ =
      f (x₀ + weno7Offset k q * h) := by
  fin_cases k <;> fin_cases q <;> simp [weno7Offset_def] <;> congr 1 <;> ring

private lemma sum_coeff_taylor_range_four (f : ℝ → ℝ) (x₀ h : ℝ) (s : Fin 3) (k : Fin 4) :
    ∑ q : Fin 4, wenoNS7DiffCoeff s k q *
      (∑ m ∈ Finset.range 4,
        (iteratedDeriv m f x₀ / (m.factorial : ℝ)) * (weno7Offset k q * h) ^ m) =
      iteratedDeriv (s.1 + 1) f x₀ * h ^ (s.1 + 1) := by
  have hswap :
      ∑ q : Fin 4, wenoNS7DiffCoeff s k q *
        (∑ m ∈ Finset.range 4,
          (iteratedDeriv m f x₀ / (m.factorial : ℝ)) * (weno7Offset k q * h) ^ m) =
      ∑ m : Fin 4,
        (∑ q : Fin 4, weno7Vandermonde k m q * wenoNS7DiffCoeff s k q) *
          iteratedDeriv m.1 f x₀ * h ^ m.1 := by
    simp_rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [weno7Vandermonde_apply, mul_pow]
    ring
  rw [hswap]
  simp_rw [wenoNS7DiffCoeff_vandermonde_eq]
  rw [Fin.sum_univ_four]
  fin_cases s <;> simp

/-- **Theorem 3.1 (`arxiv.tex:444-454`)**: if `f` is `C^4` at the cell interface `x₀ = x_{j+1/2}`,
then for each `s ∈ {0, 1, 2}` (derivative order `s.1 + 1 ∈ {1, 2, 3}`) and each sub-stencil
`k ∈ {0, 1, 2, 3}`,
`L_{s,k} f(x_{j+1/2}) = f^{(s+1)}(x_{j+1/2}) Δx^{s+1} + O(Δx^4)` as `Δx → 0`. -/
theorem wenoNS7DiffOp_taylor_isBigO_four {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 4 f x₀) (s : Fin 3) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7DiffOp s k (weno7Stencil f (x₀ - h / 2) h) -
          iteratedDeriv (s.1 + 1) f x₀ * h ^ (s.1 + 1)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 4) := by
  have hq : ∀ q : Fin 4,
      (fun h : ℝ ↦ wenoNS7DiffCoeff s k q *
        (f (x₀ + weno7Offset k q * h) -
          ∑ m ∈ Finset.range 4,
            (iteratedDeriv m f x₀ / (m.factorial : ℝ)) * (weno7Offset k q * h) ^ m))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := fun q ↦
    (NumericalAnalysis.taylor_shift_isBigO hf (weno7Offset k q)).const_mul_left
      (wenoNS7DiffCoeff s k q)
  have hsum :
      (fun h : ℝ ↦ ∑ q : Fin 4, wenoNS7DiffCoeff s k q *
        (f (x₀ + weno7Offset k q * h) -
          ∑ m ∈ Finset.range 4,
            (iteratedDeriv m f x₀ / (m.factorial : ℝ)) * (weno7Offset k q * h) ^ m))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    simpa only [Fin.sum_univ_four] using (((hq 0).add (hq 1)).add (hq 2)).add (hq 3)
  refine hsum.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun h ↦ ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← weno7Stencil_sub_half_apply f x₀ h k,
    ← wenoNS7DiffOp_eq_sum_coeff, sum_coeff_taylor_range_four]

/-- Exact fourth-derivative error coefficients `c_{s,k}^{[4]}` in the `O(Δx^5)` Taylor expansion
`L_{s,k} f(x_{j+1/2}) = Δx^{s+1} f^{(s+1)}(x_{j+1/2}) + c_{s,k}^{[4]} Δx^4 f^{(4)}(x_{j+1/2}) +`
`O(Δx^5)` (`arxiv.tex:458-470`, with the exact `+1` sign for `(s, k) = (2, 3)`). -/
def wenoNS7DiffOpFourthCoeff (s : Fin 3) (k : Fin 4) : ℝ :=
  match s, k with
  | 0, 0 => -22 / 24
  | 0, 1 => 1 / 24
  | 0, 2 => 0
  | 0, 3 => -1 / 24
  | 1, 0 => -43 / 24
  | 1, 1 => -7 / 24
  | 1, 2 => 5 / 24
  | 1, 3 => -7 / 24
  | 2, 0 => -2
  | 2, 1 => -1
  | 2, 2 => 0
  | 2, 3 => 1

/-- Definitional unfolding of `wenoNS7DiffOpFourthCoeff`. -/
lemma wenoNS7DiffOpFourthCoeff_def (s : Fin 3) (k : Fin 4) :
    wenoNS7DiffOpFourthCoeff s k = match s, k with
      | 0, 0 => -22 / 24
      | 0, 1 => 1 / 24
      | 0, 2 => 0
      | 0, 3 => -1 / 24
      | 1, 0 => -43 / 24
      | 1, 1 => -7 / 24
      | 1, 2 => 5 / 24
      | 1, 3 => -7 / 24
      | 2, 0 => -2
      | 2, 1 => -1
      | 2, 2 => 0
      | 2, 3 => 1 := by
  rw [wenoNS7DiffOpFourthCoeff.eq_def]; fin_cases s <;> fin_cases k <;> rfl

private lemma sum_coeff_fourth_moment (s : Fin 3) (k : Fin 4) :
    ∑ q : Fin 4, wenoNS7DiffCoeff s k q * (weno7Offset k q ^ 4 / ((4 : ℕ).factorial : ℝ)) =
      wenoNS7DiffOpFourthCoeff s k := by
  fin_cases s <;> fin_cases k <;>
    simp [Fin.sum_univ_four, wenoNS7DiffCoeff_def, weno7Offset_def,
      wenoNS7DiffOpFourthCoeff_def] <;>
    norm_num

/-- Exact `O(Δx^5)` Taylor expansion (`arxiv.tex:458-470`): if `f` is `C^5` at `x₀ = x_{j+1/2}`,
then for each `s ∈ {0, 1, 2}` and `k ∈ {0, 1, 2, 3}`,
`L_{s,k} f(x_{j+1/2}) = f^{(s+1)}(x_{j+1/2}) Δx^{s+1} + c_{s,k}^{[4]} f^{(4)}(x_{j+1/2}) Δx^4 +`
`O(Δx^5)`. -/
theorem wenoNS7DiffOp_taylor_isBigO_five {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 5 f x₀) (s : Fin 3) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7DiffOp s k (weno7Stencil f (x₀ - h / 2) h) -
          (iteratedDeriv (s.1 + 1) f x₀ * h ^ (s.1 + 1) +
            wenoNS7DiffOpFourthCoeff s k * iteratedDeriv 4 f x₀ * h ^ 4)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 5) := by
  have hq : ∀ q : Fin 4,
      (fun h : ℝ ↦ wenoNS7DiffCoeff s k q *
        (f (x₀ + weno7Offset k q * h) -
          ∑ m ∈ Finset.range 5,
            (iteratedDeriv m f x₀ / (m.factorial : ℝ)) * (weno7Offset k q * h) ^ m))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := fun q ↦
    (NumericalAnalysis.taylor_shift_isBigO hf (weno7Offset k q)).const_mul_left
      (wenoNS7DiffCoeff s k q)
  have hsum :
      (fun h : ℝ ↦ ∑ q : Fin 4, wenoNS7DiffCoeff s k q *
        (f (x₀ + weno7Offset k q * h) -
          ∑ m ∈ Finset.range 5,
            (iteratedDeriv m f x₀ / (m.factorial : ℝ)) * (weno7Offset k q * h) ^ m))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    simpa only [Fin.sum_univ_four] using (((hq 0).add (hq 1)).add (hq 2)).add (hq 3)
  refine hsum.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun h ↦ ?_
  dsimp only
  have h5 :
      (∑ q : Fin 4, wenoNS7DiffCoeff s k q *
        (f (x₀ + weno7Offset k q * h) -
          ∑ m ∈ Finset.range 5,
            (iteratedDeriv m f x₀ / (m.factorial : ℝ)) * (weno7Offset k q * h) ^ m)) =
      (∑ q : Fin 4, wenoNS7DiffCoeff s k q *
        (f (x₀ + weno7Offset k q * h) -
          ((∑ m ∈ Finset.range 4,
            (iteratedDeriv m f x₀ / (m.factorial : ℝ)) * (weno7Offset k q * h) ^ m) +
            (iteratedDeriv 4 f x₀ / ((4 : ℕ).factorial : ℝ)) * (weno7Offset k q * h) ^ 4))) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_range_succ]
  rw [h5]
  simp only [mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← weno7Stencil_sub_half_apply f x₀ h k, ← wenoNS7DiffOp_eq_sum_coeff,
    sum_coeff_taylor_range_four]
  have hfour :
      (∑ q : Fin 4, wenoNS7DiffCoeff s k q *
        ((iteratedDeriv 4 f x₀ / ((4 : ℕ).factorial : ℝ)) * (weno7Offset k q * h) ^ 4)) =
      wenoNS7DiffOpFourthCoeff s k * iteratedDeriv 4 f x₀ * h ^ 4 := by
    rw [← sum_coeff_fourth_moment s k, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hfour]

/-- Leading-order `O(Δx^{s+1})` bound for `L_{s,k} f(x_{j+1/2})` when `f` is `C^4` at `x₀`. -/
theorem wenoNS7DiffOp_isBigO_pow {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 4 f x₀) (s : Fin 3) (k : Fin 4) :
    (fun h : ℝ ↦ wenoNS7DiffOp s k (weno7Stencil f (x₀ - h / 2) h)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ (s.1 + 1)) := by
  have h4 : (fun h : ℝ ↦ h ^ (4 : ℕ)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (s.1 + 1)) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_pow, one_mul] at hh ⊢
    have hsplit : (4 : ℕ) = (3 - s.1) + (s.1 + 1) := by omega
    rw [hsplit, pow_add]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg h) _) (pow_le_one₀ (abs_nonneg h) hh.le)
  have h1 := (wenoNS7DiffOp_taylor_isBigO_four hf s k).trans h4
  have h2 : (fun h : ℝ ↦ iteratedDeriv (s.1 + 1) f x₀ * h ^ (s.1 + 1)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ (s.1 + 1)) :=
    (isBigO_refl _ _).const_mul_left _
  simpa using h1.add h2

end Papers.arxiv_1611_06755
