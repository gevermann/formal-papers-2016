module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. El Hamyani, A. Ghanmi, and A. Intissar,
   "Generalized Zernike polynomials: Integral representation and Cauchy transform",
   arXiv:1605.00281 (v1), https://arxiv.org/abs/1605.00281 (2016). Original paper copyright (c)
   2016 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Rodrigues
public import Papers.arxiv_1605_00281.CauchyMonomials

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Pompeiu.Basic

/-!
# Weighted Planar Cauchy Transform of Generalized Zernike Polynomials

Formalizes Theorem 4.1 and Remark 4.3 of El Hamyani, Ghanmi, and Intissar, *Generalized Zernike
polynomials: Integral representation and Cauchy transform*
(`main.tex`, `arXiv:1605.00281v1`, Section 4):

1. **Brychkov's finite `₂F₁` summation and NIST `15.8.6` reciprocal inversion**: proves Brychkov's
   finite `₂F₁` summation formula `Hypergeometric.brychkov_sum_ordinaryHypergeometric` and
   terminating reciprocal-argument inversion
   `Hypergeometric.ordinaryHypergeometric_neg_natCast_inv`.
2. **Explicit hypergeometric action of `C_γ` on `Z_{m,n}^γ` (`1 ≤ n ≤ m`)**: combines the mixed
   monomial expansion of `Complex.zernikePoly`, Lemma 4.2
   (`Complex.weightedDiskCauchyTransform_monomial`),
   Brychkov's summation, reciprocal `₂F₁` inversion, and Dunkl's `₂F₁` representation to prove
   `Complex.weightedDiskCauchyTransform_zernikePoly_of_ge`.
3. **General `(m, n)` evaluation (`1 ≤ n`) and boundary sector (`n = 0`)**: proves the unrestricted
   `1 ≤ n` formula `Complex.weightedDiskCauchyTransform_zernikePoly` across all `m, n : ℕ`
   (making explicit the tacit index guard `1 ≤ n` required for `Z_{m,n-1}^{γ+1}` to have a
   nonnegative second index) via smooth radial cutoff, the antiholomorphic lowering identity
   `Complex.planarWirtingerDerivBar_weight_mul_zernikePoly`, and the Cauchy–Pompeiu left-inverse
   formula `HasCompactSupport.cauchyTransform_conjWirtingerDeriv`; also evaluates the
   antiholomorphic boundary sector `[C_γ(Z_{m,0}^γ)](z)` in closed `₂F₁` form
   (`Complex.weightedDiskCauchyTransform_zernikePoly_zero_right`).
4. **Sharp `m ≤ n` evaluation and conjugation-symmetry counterexamples**: applies
   `Complex.weightedDiskCauchyTransform_zernikePoly` to `m ≤ n, 1 ≤ n` and exhibits concrete
   counterexamples at `γ = 0 > -1, m = 1, n = 2, z = 1 / 2` where
   `[C_0(Z_{1,2}^0)](1 / 2) = -9 / 16` whereas both `conj ([C_0(Z_{2,1}^0)](conj (1 / 2)))` and
   `(1 - ‖1 / 2‖²) Z_{2,0}^1(1 / 2)` equal `9 / 8`.

## Main declarations

* `Hypergeometric.brychkov_sum_ordinaryHypergeometric`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_inv`.
* `Complex.weightedDiskCauchyTransform_zernikePoly_of_ge`,
  `Complex.weightedDiskCauchyTransform_zernikePoly`,
  `Complex.weightedDiskCauchyTransform_zernikePoly_zero_right`.
* `Complex.weightedDiskCauchyTransform_zernikePoly_zero_one_two_half`,
  `Complex.conj_weightedDiskCauchyTransform_zernikePoly_zero_two_one_half`,
  `Complex.swapped_zernikePoly_zero_one_two_half`,
  `Complex.weightedDiskCauchyTransform_zernikePoly_ne_conj_swap_one_two_half`,
  `Complex.weightedDiskCauchyTransform_zernikePoly_ne_swapped_zernike_one_two_half`,
  `Complex.not_forall_weightedDiskCauchyTransform_zernikePoly_eq_swapped`.

## Source correspondence

* `main.tex` (`arXiv:1605.00281v1`):
  - Section 4, Theorem 4.1 (Eq. (9), `lines 258–263`, `326–384`):
    `Hypergeometric.brychkov_sum_ordinaryHypergeometric`,
    `Hypergeometric.ordinaryHypergeometric_neg_natCast_inv`,
    `Complex.weightedDiskCauchyTransform_zernikePoly_of_ge`,
    `Complex.weightedDiskCauchyTransform_zernikePoly`,
    `Complex.weightedDiskCauchyTransform_zernikePoly_zero_right`.
  - Section 4, Remark 4.3 (`lines 386–399`):
    `Complex.weightedDiskCauchyTransform_zernikePoly`,
    `Complex.weightedDiskCauchyTransform_zernikePoly_zero_one_two_half` through
    `Complex.not_forall_weightedDiskCauchyTransform_zernikePoly_eq_swapped`.

## Formalization notes

* In Section 4, Remark 4.3 (`main.tex` lines 386–399, `arXiv:1605.00281v1`), the conjugation-based
  derivation for `n ≥ m` writes `[C_γ(Z_{m,n}^γ)](z) = \overline{[C_γ(Z_{n,m}^γ)](\bar z)}`
  (line 390) and concludes `[C_γ(Z_{m,n}^γ)](z) = (1 - |z|^2)^{γ+1} Z_{n,m-1}^{γ+1}(z, \bar z)`
  (line 396). Because `C_γ` integrates against `(w - z)⁻¹ dμ_γ(w)`, substituting `w = \bar u`
  maps `\overline{Z_{m,n}^γ(\bar u)} = Z_{n,m}^γ(\bar u) = Z_{m,n}^γ(u)` rather than `Z_{n,m}^γ(u)`
  (`Complex.conj_weightedDiskCauchyTransform`). Consequently, for all `m, n : ℕ` with `1 ≤ n`
  (including `m ≤ n`), the sharp identity remains
  `[C_γ(Z_{m,n}^γ)](z) = (1 - |z|^2)^{γ+1} Z_{m,n-1}^{γ+1}(z, \bar z)`
  (`Complex.weightedDiskCauchyTransform_zernikePoly`), whereas at `γ = 0, m = 1, n = 2`,
  `z = 1 / 2`, `[C_0(Z_{1,2}^0)](1 / 2) = -9 / 16` while both printed expressions in Remark 4.3
  evaluate to `9 / 8` (`Complex.weightedDiskCauchyTransform_zernikePoly_ne_conj_swap_one_two_half`,
  `Complex.weightedDiskCauchyTransform_zernikePoly_ne_swapped_zernike_one_two_half`).
  See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_00281

noncomputable section

open Filter Finset Function MeasureTheory Metric Polynomial Set
open scoped ContDiff ENNReal Interval Nat _root_.Real ComplexConjugate Topology

/-! ### 1. Hypergeometric Summation and Reciprocal Inversion Identities -/

namespace Hypergeometric

open _root_.Hypergeometric

/-- Single-step contiguous identity underlying Brychkov's finite `₂F₁` summation on `‖x‖ < 1`:
`(b - c + 1) * x * ₂F₁(a, b; c; x) + (1 - c) * (1 - x) * ₂F₁(a, b; c - 1; x) =
  (1 - c) * ₂F₁(a - 1, b; c - 1; x)` whenever `c - 1 + k ≠ 0` for all `k : ℕ`. -/
private lemma brychkov_step_ordinaryHypergeometric {a b c x : ℂ}
    (hc1 : ∀ k : ℕ, c - 1 + (k : ℂ) ≠ 0) (hx : ‖x‖ < 1) :
    (b - c + 1) * x * ordinaryHypergeometric a b c x +
        (1 - c) * (1 - x) * ordinaryHypergeometric a b (c - 1) x =
      (1 - c) * ordinaryHypergeometric (a - 1) b (c - 1) x := by
  have hs1 := (hasSum_ordinaryHypergeometric a b c hx).mul_left ((b - c + 1) * x)
  have hs1_shift : HasSum
      (fun k : ℕ ↦ if k = 0 then 0 else
        (b - c + 1) * ordinaryHypergeometricCoefficient a b c (k - 1) * x ^ k)
      ((b - c + 1) * x * ordinaryHypergeometric a b c x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact hs1.congr_fun fun m ↦ by rw [pow_succ]; ring
  have hs2 := (hasSum_ordinaryHypergeometric a b (c - 1) hx).mul_left (1 - c)
  have hs3 := (hasSum_ordinaryHypergeometric a b (c - 1) hx).mul_left ((1 - c) * x)
  have hs3_shift : HasSum
      (fun k : ℕ ↦ if k = 0 then 0 else
        (1 - c) * ordinaryHypergeometricCoefficient a b (c - 1) (k - 1) * x ^ k)
      ((1 - c) * x * ordinaryHypergeometric a b (c - 1) x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact hs3.congr_fun fun m ↦ by rw [pow_succ]; ring
  have hs_rhs := (hasSum_ordinaryHypergeometric (a - 1) b (c - 1) hx).mul_left (1 - c)
  have hcomb := (hs1_shift.add hs2).sub hs3_shift
  have heq : (b - c + 1) * x * ordinaryHypergeometric a b c x +
      (1 - c) * ordinaryHypergeometric a b (c - 1) x -
      (1 - c) * x * ordinaryHypergeometric a b (c - 1) x =
      (1 - c) * ordinaryHypergeometric (a - 1) b (c - 1) x := by
    refine hcomb.unique (hs_rhs.congr_fun fun k ↦ ?_)
    cases k with
    | zero =>
      simp [ordinaryHypergeometricCoefficient]
    | succ m =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hc1_m1_ne : (ascPochhammer ℂ (m + 1)).eval (c - 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨l, _, hl⟩; exact hc1 l (by linear_combination hl)
      have hm_fac_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1_fac : ((m + 1)! : ℂ) = ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hpoch_c1 : (ascPochhammer ℂ (m + 1)).eval (c - 1) =
          (c - 1) * (ascPochhammer ℂ m).eval c := by
        simpa [sub_add_cancel] using ascPochhammer_eval_succ_left m (c - 1)
      have hpoch_c1_succ : (ascPochhammer ℂ (m + 1)).eval (c - 1) =
          (ascPochhammer ℂ m).eval (c - 1) * (c - 1 + (m : ℂ)) :=
        ascPochhammer_succ_eval m (c - 1)
      have hpoch_a1 : (ascPochhammer ℂ (m + 1)).eval (a - 1) =
          (a - 1) * (ascPochhammer ℂ m).eval a := by
        simpa [sub_add_cancel] using ascPochhammer_eval_succ_left m (a - 1)
      have hpoch_a : (ascPochhammer ℂ (m + 1)).eval a =
          (ascPochhammer ℂ m).eval a * (a + (m : ℂ)) :=
        ascPochhammer_succ_eval m a
      have hpoch_b : (ascPochhammer ℂ (m + 1)).eval b =
          (ascPochhammer ℂ m).eval b * (b + (m : ℂ)) :=
        ascPochhammer_succ_eval m b
      simp only [ordinaryHypergeometricCoefficient, hm1_fac, hpoch_a1, hpoch_a, hpoch_b]
      have hc1_zero : c - 1 ≠ 0 := fun h0 ↦ hc1 0 (by simpa using h0)
      have hc1m_ne : c - 1 + (m : ℂ) ≠ 0 := hc1 m
      have hcm_from_c1 : (ascPochhammer ℂ m).eval c =
          (ascPochhammer ℂ (m + 1)).eval (c - 1) / (c - 1) := by
        rw [hpoch_c1, mul_div_cancel_left₀ _ hc1_zero]
      have hcm1_from_c1 : (ascPochhammer ℂ m).eval (c - 1) =
          (ascPochhammer ℂ (m + 1)).eval (c - 1) / (c - 1 + (m : ℂ)) := by
        rw [hpoch_c1_succ, mul_div_cancel_right₀ _ hc1m_ne]
      rw [hcm_from_c1, hcm1_from_c1]
      field_simp [hm_fac_ne, hm1_ne, hc1_m1_ne, hc1_zero, hc1m_ne]
      push_cast
      ring
  linear_combination heq

/-- **Brychkov's finite `₂F₁` summation formula** (`Brichkov2008`, p. 415):
for `n : ℕ` and `a b c x : ℂ` with `(b - c + 1)_n ≠ 0`, `c - j + k ≠ 0` (`∀ j ≤ n, ∀ k : ℕ`), and
`0 < ‖x‖ < 1`,
`n! * ∑_{j = 0}^n ((1 - c)_j / (b - c + 1)_j) * (((1 - x) / x)^j / (j! * (n - j)!)) *
  ₂F₁(a, b; c - j; x) = ((1 - c)_n / (b - c + 1)_n) * (x^n)⁻¹ * ₂F₁(a - n, b; c - n; x)`. -/
theorem brychkov_sum_ordinaryHypergeometric (n : ℕ) (a b c x : ℂ)
    (hbc : (ascPochhammer ℂ n).eval (b - c + 1) ≠ 0)
    (hc : ∀ j ≤ n, ∀ k : ℕ, c - (j : ℂ) + (k : ℂ) ≠ 0)
    (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ < 1) :
    (n ! : ℂ) * ∑ j ∈ range (n + 1),
        ((ascPochhammer ℂ j).eval (1 - c) / (ascPochhammer ℂ j).eval (b - c + 1)) *
          (((1 - x) / x) ^ j / ((j ! : ℂ) * ((n - j)! : ℂ))) *
          ordinaryHypergeometric a b (c - (j : ℂ)) x =
      ((ascPochhammer ℂ n).eval (1 - c) / (ascPochhammer ℂ n).eval (b - c + 1)) *
        (x ^ n)⁻¹ * ordinaryHypergeometric (a - (n : ℂ)) b (c - (n : ℂ)) x := by
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx0
  have hbinom_form : ∀ (m : ℕ) (α γ : ℂ),
      (m ! : ℂ) * ∑ j ∈ range (m + 1),
          ((ascPochhammer ℂ j).eval (1 - γ) / (ascPochhammer ℂ j).eval (b - γ + 1)) *
            (((1 - x) / x) ^ j / ((j ! : ℂ) * ((m - j)! : ℂ))) *
            ordinaryHypergeometric α b (γ - (j : ℂ)) x =
        ∑ j ∈ range (m + 1), (m.choose j : ℂ) *
          ((ascPochhammer ℂ j).eval (1 - γ) / (ascPochhammer ℂ j).eval (b - γ + 1)) *
          ((1 - x) / x) ^ j * ordinaryHypergeometric α b (γ - (j : ℂ)) x := by
    intro m α γ
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hch : (m.choose j : ℂ) * ((j ! : ℂ) * ((m - j)! : ℂ)) = (m ! : ℂ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hmj_ne : ((m - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    rw [← hch]; field_simp [hj_ne, hmj_ne]
  rw [hbinom_form]
  induction n generalizing a c with
  | zero => simp
  | succ m ih =>
    have hbc_m : (ascPochhammer ℂ m).eval (b - c + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le (Nat.le_succ m) hbc
    have hbc_first : b - c + 1 ≠ 0 := by
      have h1 : (ascPochhammer ℂ 1).eval (b - c + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)) hbc
      simpa using h1
    have hbc_shift : (ascPochhammer ℂ m).eval (b - (c - 1) + 1) ≠ 0 := by
      have hpeel := ascPochhammer_eval_succ_left m (b - c + 1)
      rw [show b - c + 1 + 1 = b - (c - 1) + 1 by ring] at hpeel
      exact right_ne_zero_of_mul (hpeel ▸ hbc)
    have hc_m : ∀ j ≤ m, ∀ k : ℕ, c - (j : ℂ) + (k : ℂ) ≠ 0 :=
      fun j hj k ↦ hc j (hj.trans (Nat.le_succ m)) k
    have hc_shift : ∀ j ≤ m, ∀ k : ℕ, (c - 1) - (j : ℂ) + (k : ℂ) ≠ 0 := fun j hj k ↦ by
      simpa [show (c - 1 : ℂ) - (j : ℂ) = c - ((j + 1 : ℕ) : ℂ) by push_cast; ring] using
        hc (j + 1) (Nat.succ_le_succ hj) k
    let T : ℕ → ℂ := fun j ↦
      ((ascPochhammer ℂ j).eval (1 - c) / (ascPochhammer ℂ j).eval (b - c + 1)) *
        ((1 - x) / x) ^ j * ordinaryHypergeometric a b (c - (j : ℂ)) x
    have hsplit : ∑ j ∈ range (m + 1 + 1), ((m + 1).choose j : ℂ) * T j =
        (∑ j ∈ range (m + 1), (m.choose j : ℂ) * T j) +
          ∑ j ∈ range (m + 1), (m.choose j : ℂ) * T (j + 1) := by
      rw [sum_range_succ' _ (m + 1)]
      simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one,
        add_mul, sum_add_distrib, one_mul]
      rw [sum_range_succ (fun k ↦ (m.choose (k + 1) : ℂ) * T (k + 1)) m]
      simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      rw [sum_range_succ' (fun k ↦ (m.choose k : ℂ) * T k) m]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
      abel
    have hlhs_T : (∑ j ∈ range (m + 1 + 1), ((m + 1).choose j : ℂ) *
        ((ascPochhammer ℂ j).eval (1 - c) / (ascPochhammer ℂ j).eval (b - c + 1)) *
        ((1 - x) / x) ^ j * ordinaryHypergeometric a b (c - (j : ℂ)) x) =
        ∑ j ∈ range (m + 1 + 1), ((m + 1).choose j : ℂ) * T j :=
      sum_congr rfl fun j _ ↦ by dsimp only [T]; ring
    rw [hlhs_T, hsplit]
    have hsum1 : (∑ j ∈ range (m + 1), (m.choose j : ℂ) * T j) =
        ((ascPochhammer ℂ m).eval (1 - c) / (ascPochhammer ℂ m).eval (b - c + 1)) *
          (x ^ m)⁻¹ * ordinaryHypergeometric (a - (m : ℂ)) b (c - (m : ℂ)) x := by
      rw [← ih a c hbc_m hc_m]
      exact sum_congr rfl fun j _ ↦ by dsimp only [T]; ring
    have hsum2_raw := ih a (c - 1) hbc_shift hc_shift
    have hT_succ : ∀ j ∈ range (m + 1),
        (m.choose j : ℂ) * T (j + 1) =
          (((1 - c) / (b - c + 1)) * ((1 - x) / x)) *
            ((m.choose j : ℂ) *
              ((ascPochhammer ℂ j).eval (1 - (c - 1)) /
                (ascPochhammer ℂ j).eval (b - (c - 1) + 1)) *
              ((1 - x) / x) ^ j * ordinaryHypergeometric a b ((c - 1) - (j : ℂ)) x) := by
      intro j hj
      dsimp only [T]
      have h1 : (ascPochhammer ℂ (j + 1)).eval (1 - c) =
          (1 - c) * (ascPochhammer ℂ j).eval (1 - (c - 1)) := by
        simpa [show 1 - c + 1 = 1 - (c - 1) by ring] using ascPochhammer_eval_succ_left j (1 - c)
      have h2 : (ascPochhammer ℂ (j + 1)).eval (b - c + 1) =
          (b - c + 1) * (ascPochhammer ℂ j).eval (b - (c - 1) + 1) := by
        simpa [show b - c + 1 + 1 = b - (c - 1) + 1 by ring] using
          ascPochhammer_eval_succ_left j (b - c + 1)
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hden_j : (ascPochhammer ℂ j).eval (b - (c - 1) + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_le hjm hbc_shift
      rw [h1, h2, pow_succ, show c - ((j + 1 : ℕ) : ℂ) = (c - 1) - (j : ℂ) by push_cast; ring]
      field_simp [hbc_first, hden_j]
    rw [sum_congr rfl hT_succ, ← mul_sum, hsum1, hsum2_raw]
    have hpoch1 : (ascPochhammer ℂ (m + 1)).eval (1 - c) =
        (ascPochhammer ℂ m).eval (1 - c) * (1 - c + (m : ℂ)) :=
      ascPochhammer_succ_eval m (1 - c)
    have hpoch1_left : (1 - c) * (ascPochhammer ℂ m).eval (1 - (c - 1)) =
        (ascPochhammer ℂ (m + 1)).eval (1 - c) := by
      simpa [show 1 - c + 1 = 1 - (c - 1) by ring] using
        (ascPochhammer_eval_succ_left m (1 - c)).symm
    have hpoch2 : (ascPochhammer ℂ (m + 1)).eval (b - c + 1) =
        (ascPochhammer ℂ m).eval (b - c + 1) * (b - c + 1 + (m : ℂ)) :=
      ascPochhammer_succ_eval m (b - c + 1)
    have hpoch2_left : (b - c + 1) * (ascPochhammer ℂ m).eval (b - (c - 1) + 1) =
        (ascPochhammer ℂ (m + 1)).eval (b - c + 1) := by
      simpa [show b - c + 1 + 1 = b - (c - 1) + 1 by ring] using
        (ascPochhammer_eval_succ_left m (b - c + 1)).symm
    have hstep := brychkov_step_ordinaryHypergeometric (a := a - (m : ℂ)) (b := b)
      (c := c - (m : ℂ))
      (fun k ↦ by
        simpa [show c - (m : ℂ) - 1 = c - ((m + 1 : ℕ) : ℂ) by push_cast; ring] using
          hc (m + 1) le_rfl k) hx1
    have hxm_ne : x ^ m ≠ 0 := pow_ne_zero m hx_ne
    have htail_ne : b - c + 1 + (m : ℂ) ≠ 0 := right_ne_zero_of_mul (hpoch2 ▸ hbc)
    rw [show (c - 1 : ℂ) - (m : ℂ) = c - (m : ℂ) - 1 by ring,
      show a - ((m + 1 : ℕ) : ℂ) = (a - (m : ℂ)) - 1 by push_cast; ring,
      show c - ((m + 1 : ℕ) : ℂ) = (c - (m : ℂ)) - 1 by push_cast; ring]
    have hratio1 : (ascPochhammer ℂ m).eval (1 - c) / (ascPochhammer ℂ m).eval (b - c + 1) =
        (ascPochhammer ℂ m).eval (1 - c) * (b - (c - (m : ℂ)) + 1) /
          (ascPochhammer ℂ (m + 1)).eval (b - c + 1) := by
      rw [hpoch2, show b - (c - (m : ℂ)) + 1 = b - c + 1 + (m : ℂ) by ring]
      field_simp [hbc_m, htail_ne]
    have hratio2 : ((1 - c) / (b - c + 1)) *
        ((ascPochhammer ℂ m).eval (1 - (c - 1)) / (ascPochhammer ℂ m).eval (b - (c - 1) + 1)) =
        (ascPochhammer ℂ m).eval (1 - c) * (1 - (c - (m : ℂ))) /
          (ascPochhammer ℂ (m + 1)).eval (b - c + 1) := by
      rw [div_mul_div_comm, hpoch1_left, hpoch2_left, hpoch1,
        show 1 - (c - (m : ℂ)) = 1 - c + (m : ℂ) by ring]
    rw [hratio1, pow_succ x m]
    have hlhs : ((ascPochhammer ℂ m).eval (1 - c) * (b - (c - (m : ℂ)) + 1) /
          (ascPochhammer ℂ (m + 1)).eval (b - c + 1)) * (x ^ m)⁻¹ *
          ordinaryHypergeometric (a - (m : ℂ)) b (c - (m : ℂ)) x +
        ((1 - c) / (b - c + 1) * ((1 - x) / x)) *
          (((ascPochhammer ℂ m).eval (1 - (c - 1)) /
            (ascPochhammer ℂ m).eval (b - (c - 1) + 1)) *
            (x ^ m)⁻¹ * ordinaryHypergeometric (a - (m : ℂ)) b (c - (m : ℂ) - 1) x) =
        ((ascPochhammer ℂ m).eval (1 - c) /
          ((ascPochhammer ℂ (m + 1)).eval (b - c + 1) * (x ^ m * x))) *
          ((b - (c - (m : ℂ)) + 1) * x *
              ordinaryHypergeometric (a - (m : ℂ)) b (c - (m : ℂ)) x +
            (1 - (c - (m : ℂ))) * (1 - x) *
              ordinaryHypergeometric (a - (m : ℂ)) b (c - (m : ℂ) - 1) x) := by
      have hr2 := hratio2
      field_simp [hbc, hbc_first, hbc_shift, hx_ne, hxm_ne] at hr2 ⊢
      linear_combination (1 - x) * ordinaryHypergeometric (a - (m : ℂ)) b (c - (m : ℂ) - 1) x * hr2
    rw [hlhs, hstep, hpoch1]
    field_simp [hbc, hx_ne, hxm_ne]
    ring

/-- **Reciprocal-argument inversion for terminating `₂F₁`** (NIST DLMF `15.8.6`):
for `k : ℕ` and `b c x : ℂ` with `(c)_k ≠ 0`, `(1 - b - k)_k ≠ 0`, and `x ≠ 0`,
`₂F₁(-k, b; c; x) = ((b)_k / (c)_k) * (-x)^k * ₂F₁(-k, 1 - c - k; 1 - b - k; x⁻¹)`. -/
theorem ordinaryHypergeometric_neg_natCast_inv (k : ℕ) (b c x : ℂ)
    (hc : (ascPochhammer ℂ k).eval c ≠ 0)
    (hb : (ascPochhammer ℂ k).eval (1 - b - (k : ℂ)) ≠ 0)
    (hx : x ≠ 0) :
    ordinaryHypergeometric (-(k : ℂ)) b c x =
      ((ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c) * (-x) ^ k *
        ordinaryHypergeometric (-(k : ℂ)) (1 - c - (k : ℂ)) (1 - b - (k : ℂ)) x⁻¹ := by
  rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose,
    ordinaryHypergeometric_neg_natCast_eq_sum_choose,
    ← sum_range_reflect _ (k + 1), mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show k + 1 - 1 - j = k - j by omega, Nat.choose_symm hjk]
  have hcj : (ascPochhammer ℂ (k - j)).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le (Nat.sub_le k j) hc
  have hbj_ref : (ascPochhammer ℂ j).eval (1 - b - (k : ℂ)) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le hjk hb
  have hm1_sq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsplit_b : (ascPochhammer ℂ k).eval b =
      (-1 : ℂ) ^ j * ((ascPochhammer ℂ j).eval (1 - b - (k : ℂ)) *
        (ascPochhammer ℂ (k - j)).eval b) := by
    have h1 := ascPochhammer_eval_one_sub_sub_nat j (b + ((k - j : ℕ) : ℂ))
    rw [show 1 - (b + ((k - j : ℕ) : ℂ)) - (j : ℂ) = 1 - b - (k : ℂ) by
      rw [Nat.cast_sub hjk]; ring] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, hm1_sq, one_mul, mul_comm,
      ← ascPochhammer_eval_add (k - j) j b, Nat.sub_add_cancel hjk]
  have hsplit_c : (ascPochhammer ℂ k).eval c =
      (-1 : ℂ) ^ j * ((ascPochhammer ℂ j).eval (1 - c - (k : ℂ)) *
        (ascPochhammer ℂ (k - j)).eval c) := by
    have h1 := ascPochhammer_eval_one_sub_sub_nat j (c + ((k - j : ℕ) : ℂ))
    rw [show 1 - (c + ((k - j : ℕ) : ℂ)) - (j : ℂ) = 1 - c - (k : ℂ) by
      rw [Nat.cast_sub hjk]; ring] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, hm1_sq, one_mul, mul_comm,
      ← ascPochhammer_eval_add (k - j) j c, Nat.sub_add_cancel hjk]
  have hcj_ref : (ascPochhammer ℂ j).eval (1 - c - (k : ℂ)) ≠ 0 := fun h0 ↦
    hc (by rw [hsplit_c, h0, zero_mul, mul_zero])
  have hx_pow : (-x) ^ k * (x⁻¹) ^ j = (-1 : ℂ) ^ k * x ^ (k - j) := by
    have hx_split : x ^ k = x ^ (k - j) * x ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [neg_eq_neg_one_mul x, mul_pow, hx_split, inv_pow]
    field_simp [pow_ne_zero j hx]
  have hsign : (-1 : ℂ) ^ (k - j) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ j := by
    have h1 : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k - j) * (-1 : ℂ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [h1, mul_assoc, hm1_sq, mul_one]
  have hm1 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  calc (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) *
        ((ascPochhammer ℂ (k - j)).eval b / (ascPochhammer ℂ (k - j)).eval c) * x ^ (k - j)
      = (k.choose j : ℂ) * (-1 : ℂ) ^ j * ((-1 : ℂ) ^ k * x ^ (k - j)) *
          ((ascPochhammer ℂ (k - j)).eval b / (ascPochhammer ℂ (k - j)).eval c) := by
        rw [hsign]; ring
    _ = ((ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c) * (-x) ^ k *
          ((-1 : ℂ) ^ j * (k.choose j : ℂ) *
            ((ascPochhammer ℂ j).eval (1 - c - (k : ℂ)) /
              (ascPochhammer ℂ j).eval (1 - b - (k : ℂ))) * (x⁻¹) ^ j) := by
        rw [← hx_pow]
        nth_rw 1 [hsplit_b, hsplit_c]
        field_simp [hc, hcj, hbj_ref, hcj_ref, hm1]

end Hypergeometric

/-! ### 2. Explicit Hypergeometric Action of `C_γ` on `Z_{m,n}^γ` (`1 ≤ n ≤ m`) -/

namespace Complex

open _root_.Complex _root_.Papers.arxiv_1605_00281.Hypergeometric

section Helpers

private lemma ascPochhammer_eval_pos_of_pos {n : ℕ} {a : ℝ} (ha : 0 < a) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma map_eval_ascPochhammer_real_complex (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ofReal_mul, ih]; push_cast; rfl

end Helpers

/-- **Weighted planar Cauchy transform of `Z_{m,n}^γ` for `1 ≤ n ≤ m`**
(explicit hypergeometric derivation):
for `-1 < γ`, `1 ≤ n ≤ m`, and `z ∈ Metric.ball (0 : ℂ) 1`,
`[C_γ(Z_{m,n}^γ)](z) = (1 - ‖z‖²)^{γ + 1} Z_{m, n - 1}^{γ + 1}(z)`. -/
theorem weightedDiskCauchyTransform_zernikePoly_of_ge {γ : ℝ} (hγ : -1 < γ)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    weightedDiskCauchyTransform γ (zernikePoly γ m n) z =
      (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m (n - 1) z := by
  let M_fn : ℕ → ℂ → ℂ := fun j w ↦
    conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ)
  let c_fn : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ j /
      ((((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) * (j ! : ℂ) *
        ((m - j)! : ℂ) * ((n - j)! : ℂ))
  have hZ_exp : zernikePoly γ m n = fun w : ℂ ↦
      ((m ! : ℂ) * (n ! : ℂ) * (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ)) *
        ∑ j ∈ range (n + 1), c_fn j * M_fn j w := by
    ext w
    rw [zernikePoly_eq_ascPochhammer_sum_of_gt_neg_one hγ m n w, min_eq_right hnm]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [c_fn, M_fn]; ring
  have hM_int : ∀ j ∈ range (n + 1),
      Integrable (fun w : ℂ ↦ (c_fn j * M_fn j w) / (w - z)) (zernikeDiskMeasure γ) := by
    intro j _
    have hcont : ContinuousOn (fun w : ℂ ↦ c_fn j * M_fn j w) (closedBall (0 : ℂ) 1) := by
      dsimp only [M_fn]
      exact (continuous_const.mul
        (((continuous_conj.pow (m - j)).mul (continuous_id.pow (n - j))).mul
          (Complex.continuous_ofReal.comp
            ((continuous_const.sub (continuous_norm.pow 2)).pow j)))).continuousOn
    exact integrable_div_sub_zernikeDiskMeasure_of_continuousOn hγ hcont hz
  rw [hZ_exp, weightedDiskCauchyTransform_const_mul,
    weightedDiskCauchyTransform_sum γ (range (n + 1)) (fun j w ↦ c_fn j * M_fn j w) hM_int]
  have hsum_lin : ∑ j ∈ range (n + 1),
        weightedDiskCauchyTransform γ (fun w ↦ c_fn j * M_fn j w) z =
      ∑ j ∈ range (n + 1), c_fn j * weightedDiskCauchyTransform γ (M_fn j) z :=
    sum_congr rfl fun j _ ↦ weightedDiskCauchyTransform_const_mul γ (c_fn j) (M_fn j) z
  rw [hsum_lin]
  by_cases hz0 : z = 0
  · subst hz0
    have hterm0 : ∀ j ∈ range (n + 1), weightedDiskCauchyTransform γ (M_fn j) 0 = 0 := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      dsimp only [M_fn]
      rw [weightedDiskCauchyTransform_monomial_poleFree hγ hjn hnm hz]
      simp [zero_pow (Nat.succ_ne_zero (m - j))]
    have hm_ne_n1 : m ≠ n - 1 := by omega
    rw [sum_eq_zero fun j hj ↦ by rw [hterm0 j hj, mul_zero], mul_zero,
      zernikePoly_apply_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne_n1, mul_zero]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set x : ℂ := ((‖z‖ ^ 2 : ℝ) : ℂ)
    have hx_norm_pos : 0 < ‖x‖ := by
      dsimp only [x]; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
      exact sq_pos_of_pos hz_pos
    have hx_norm_lt : ‖x‖ < 1 := by
      dsimp only [x]; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
      nlinarith [norm_nonneg z]
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_norm_pos
    have hstep1 : ∀ j ∈ range (n + 1),
        (m ! : ℂ) * (c_fn j * weightedDiskCauchyTransform γ (M_fn j) z) =
          (-z ^ n * conj z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
            (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) *
            (((ascPochhammer ℂ j).eval (1 - ((m + 2 : ℕ) : ℂ)) /
              (ascPochhammer ℂ j).eval (((γ + (m : ℝ) + 2 : ℝ) : ℂ) - ((m + 2 : ℕ) : ℂ) + 1)) *
              (((1 - x) / x) ^ j / ((j ! : ℂ) * ((n - j)! : ℂ))) *
              ordinaryHypergeometric 1 ((γ + (m : ℝ) + 2 : ℝ) : ℂ)
                (((m + 2 : ℕ) : ℂ) - (j : ℂ)) x) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjm : j ≤ m := hjn.trans hnm
      dsimp only [M_fn, c_fn]
      rw [weightedDiskCauchyTransform_monomial hγ hjn hnm hz hz0]
      have hpoch_neg : (ascPochhammer ℂ j).eval (1 - ((m + 2 : ℕ) : ℂ)) =
          (-1 : ℂ) ^ j * (((m + 1)! : ℂ) / ((m + 1 - j)! : ℂ)) := by
        rw [show (1 : ℂ) - ((m + 2 : ℕ) : ℂ) = -((m + 1 : ℕ) : ℂ) by push_cast; ring]
        have h1 := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) (m + 1) j
        have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        have hm1j_ne : ((m + 1 - j)! : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (m + 1 - j).factorial_ne_zero
        have hch : ((m + 1).choose j : ℂ) * (j ! : ℂ) * ((m + 1 - j)! : ℂ) = ((m + 1)! : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m + 1)
        rw [(div_eq_iff hj_ne).mp h1, ← hch]
        field_simp [hj_ne, hm1j_ne]
      have hm1_fac : ((m + 1)! : ℂ) = ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hmj1_fac : ((m + 1 - j)! : ℂ) = ((m - j + 1 : ℕ) : ℂ) * ((m - j)! : ℂ) := by
        rw [show m + 1 - j = (m - j) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      have hpoch_den : (ascPochhammer ℂ j).eval
          (((γ + (m : ℝ) + 2 : ℝ) : ℂ) - ((m + 2 : ℕ) : ℂ) + 1) =
          (((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) := by
        rw [show ((γ + (m : ℝ) + 2 : ℝ) : ℂ) - ((m + 2 : ℕ) : ℂ) + 1 = ((γ + 1 : ℝ) : ℂ) by
          push_cast; ring, map_eval_ascPochhammer_real_complex]
      have hx_quot : ((((1 - ‖z‖ ^ 2) / ‖z‖ ^ 2) ^ j : ℝ) : ℂ) = ((1 - x) / x) ^ j := by
        dsimp only [x]; push_cast; rfl
      have hm2j : (((m - j + 2 : ℕ) : ℝ) : ℂ) = ((m + 2 : ℕ) : ℂ) - (j : ℂ) := by
        rw [show m - j + 2 = m + 2 - j by omega, Nat.cast_sub (by omega : j ≤ m + 2)]
        push_cast; rfl
      rw [hpoch_neg, hm1_fac, hmj1_fac, hpoch_den, hx_quot, hm2j,
        show ((‖z‖ ^ 2 : ℝ) : ℂ) = x from rfl]
      have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hmj_ne : ((m - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
      have hnj_ne : ((n - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
      have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmj1_ne : ((m - j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hγj_ne : (((ascPochhammer ℝ j).eval (γ + 1) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
      field_simp [hj_ne, hmj_ne, hnj_ne, hm1_ne, hmj1_ne, hγj_ne]
    set P_mn : ℂ := (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ)
    have hlhs_rew : ((m ! : ℂ) * (n ! : ℂ) * P_mn) *
          ∑ j ∈ range (n + 1), c_fn j * weightedDiskCauchyTransform γ (M_fn j) z =
        P_mn * ((-z ^ n * conj z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
            (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)) *
          ((n ! : ℂ) * ∑ j ∈ range (n + 1),
            ((ascPochhammer ℂ j).eval (1 - ((m + 2 : ℕ) : ℂ)) /
              (ascPochhammer ℂ j).eval
                (((γ + (m : ℝ) + 2 : ℝ) : ℂ) - ((m + 2 : ℕ) : ℂ) + 1)) *
              (((1 - x) / x) ^ j / ((j ! : ℂ) * ((n - j)! : ℂ))) *
              ordinaryHypergeometric 1 ((γ + (m : ℝ) + 2 : ℝ) : ℂ)
                (((m + 2 : ℕ) : ℂ) - (j : ℂ)) x) := by
      have hpull : ((m ! : ℂ) * (n ! : ℂ) * P_mn) *
            ∑ j ∈ range (n + 1), c_fn j * weightedDiskCauchyTransform γ (M_fn j) z =
          (P_mn * (n ! : ℂ)) *
            ∑ j ∈ range (n + 1), (m ! : ℂ) *
              (c_fn j * weightedDiskCauchyTransform γ (M_fn j) z) := by
        rw [show (m ! : ℂ) * (n ! : ℂ) * P_mn = (P_mn * (n ! : ℂ)) * (m ! : ℂ) by ring,
          mul_assoc, mul_sum]
      rw [hpull, sum_congr rfl hstep1, ← mul_sum]
      ring
    rw [hlhs_rew]
    have hbc_ne : (ascPochhammer ℂ n).eval
        (((γ + (m : ℝ) + 2 : ℝ) : ℂ) - ((m + 2 : ℕ) : ℂ) + 1) ≠ 0 := by
      rw [show ((γ + (m : ℝ) + 2 : ℝ) : ℂ) - ((m + 2 : ℕ) : ℂ) + 1 = ((γ + 1 : ℝ) : ℂ) by
        push_cast; ring, ← map_eval_ascPochhammer_real_complex]
      exact ofReal_ne_zero.mpr (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
    have hc_bry : ∀ j ≤ n, ∀ k : ℕ, ((m + 2 : ℕ) : ℂ) - (j : ℂ) + (k : ℂ) ≠ 0 := by
      intro j hj k
      have hjm : j ≤ m := hj.trans hnm
      have hpos : (0 : ℕ) < m + 2 - j + k := by omega
      have hcast : ((m + 2 : ℕ) : ℂ) - (j : ℂ) + (k : ℂ) = ((m + 2 - j + k : ℕ) : ℂ) := by
        rw [Nat.cast_add (m + 2 - j) k, Nat.cast_sub (by omega : j ≤ m + 2)]
      rw [hcast]
      exact Nat.cast_ne_zero.mpr hpos.ne'
    rw [Hypergeometric.brychkov_sum_ordinaryHypergeometric n 1 ((γ + (m : ℝ) + 2 : ℝ) : ℂ)
      ((m + 2 : ℕ) : ℂ) x hbc_ne hc_bry hx_norm_pos hx_norm_lt]
    set k : ℕ := n - 1
    have hnk : n = k + 1 := (Nat.sub_add_cancel hn).symm
    have hkm : k ≤ m := by omega
    have ha_eq : (1 : ℂ) - (n : ℂ) = -(k : ℂ) := by rw [hnk]; push_cast; ring
    have hc_eq : ((m + 2 : ℕ) : ℂ) - (n : ℂ) = ((m - k + 1 : ℕ) : ℂ) := by
      rw [hnk, show m - k + 1 = m + 2 - (k + 1) by omega,
        Nat.cast_sub (by omega : k + 1 ≤ m + 2)]
    have hc_inv_ne : (ascPochhammer ℂ k).eval ((m - k + 1 : ℕ) : ℂ) ≠ 0 := by
      have hcast : ((m - k + 1 : ℕ) : ℂ) = (((m - k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← map_eval_ascPochhammer_real_complex]
      exact ofReal_ne_zero.mpr (ascPochhammer_eval_pos_of_pos (by positivity)).ne'
    have hb_inv_ne : (ascPochhammer ℂ k).eval
        (1 - ((γ + (m : ℝ) + 2 : ℝ) : ℂ) - (k : ℂ)) ≠ 0 := by
      have hcast : 1 - ((γ + (m : ℝ) + 2 : ℝ) : ℂ) - (k : ℂ) =
          ((1 - (γ + 2 + (m : ℝ)) - (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← map_eval_ascPochhammer_real_complex,
        Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
      exact ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero k (by norm_num))
        (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne')
    rw [ha_eq, hc_eq,
      Hypergeometric.ordinaryHypergeometric_neg_natCast_inv k
        ((γ + (m : ℝ) + 2 : ℝ) : ℂ) ((m - k + 1 : ℕ) : ℂ) x hc_inv_ne hb_inv_ne hx_ne]
    have h1ck : 1 - ((m - k + 1 : ℕ) : ℂ) - (k : ℂ) = -(m : ℂ) := by
      rw [Nat.cast_add, Nat.cast_sub hkm]; push_cast; ring
    have h1bk : 1 - ((γ + (m : ℝ) + 2 : ℝ) : ℂ) - (k : ℂ) =
        -((γ + 1 : ℝ) : ℂ) - (m : ℂ) - (k : ℂ) := by push_cast; ring
    rw [h1ck, h1bk, ordinaryHypergeometric_symm (-(k : ℂ)) (-(m : ℂ))]
    have hγ1 : -1 < γ + 1 := by linarith
    have hZ_rhs := zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq_of_gt_neg_one hγ1 m k hz0
    rw [hZ_rhs]
    have hp_neg_m : (ascPochhammer ℂ n).eval (1 - ((m + 2 : ℕ) : ℂ)) =
        (-1 : ℂ) ^ n * ((m + 1 : ℕ) : ℂ) * (ascPochhammer ℂ k).eval ((m - k + 1 : ℕ) : ℂ) := by
      have harg1 : (1 : ℂ) - ((m + 2 : ℕ) : ℂ) = 1 - ((m - k + 1 : ℕ) : ℂ) - (n : ℂ) := by
        rw [hnk, Nat.cast_add, Nat.cast_add, Nat.cast_sub hkm]; push_cast; ring
      have harg2 : ((m - k + 1 : ℕ) : ℂ) + (k : ℂ) = ((m + 1 : ℕ) : ℂ) := by
        rw [Nat.cast_add, Nat.cast_sub hkm]; push_cast; ring
      rw [harg1, Hypergeometric.ascPochhammer_eval_one_sub_sub_nat,
        hnk, Hypergeometric.ascPochhammer_eval_add k 1 ((m - k + 1 : ℕ) : ℂ)]
      simp only [ascPochhammer_one, eval_X]
      rw [harg2]
      ring
    have hp_den_n : (ascPochhammer ℂ n).eval
        (((γ + (m : ℝ) + 2 : ℝ) : ℂ) - ((m + 2 : ℕ) : ℂ) + 1) =
        ((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ k).eval ((γ + 1) + 1) : ℝ) : ℂ) := by
      rw [show ((γ + (m : ℝ) + 2 : ℝ) : ℂ) - ((m + 2 : ℕ) : ℂ) + 1 = ((γ + 1 : ℝ) : ℂ) by
          push_cast; ring,
        ← map_eval_ascPochhammer_real_complex, hnk,
        Hypergeometric.ascPochhammer_eval_succ_left k (γ + 1), ofReal_mul]
    have hp_b_k : (ascPochhammer ℂ k).eval ((γ + (m : ℝ) + 2 : ℝ) : ℂ) =
        P_mn / (((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ)) := by
      have hreal : (ascPochhammer ℝ (m + n)).eval (γ + 1) =
          (γ + 1) * (ascPochhammer ℝ m).eval ((γ + 1) + 1) *
            (ascPochhammer ℝ k).eval (γ + (m : ℝ) + 2) := by
        rw [hnk, show m + (k + 1) = 1 + (m + k) by omega,
          Hypergeometric.ascPochhammer_eval_add 1 (m + k) (γ + 1),
          show (γ + 1) + ((1 : ℕ) : ℝ) = (γ + 1) + 1 by norm_num,
          Hypergeometric.ascPochhammer_eval_add m k ((γ + 1) + 1)]
        simp only [ascPochhammer_one, eval_X]
        rw [show (γ + 1) + 1 + (m : ℝ) = γ + (m : ℝ) + 2 by ring]
        ring
      have h1_ne : ((γ + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
      have hm_ne : (((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
      rw [← map_eval_ascPochhammer_real_complex, eq_div_iff (mul_ne_zero h1_ne hm_ne)]
      dsimp only [P_mn]
      exact_mod_cast (by linarith [hreal] :
        (ascPochhammer ℝ k).eval (γ + (m : ℝ) + 2) *
          ((γ + 1) * (ascPochhammer ℝ m).eval (γ + 1 + 1)) =
          (ascPochhammer ℝ (m + n)).eval (γ + 1))
    have hp_mn_step : P_mn =
        ((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ) := by
      dsimp only [P_mn]
      rw [hnk, show m + (k + 1) = 1 + (m + k) by omega,
        Hypergeometric.ascPochhammer_eval_add 1 (m + k) (γ + 1)]
      simp [ofReal_mul]
    have hx_z_conj : x = z * conj z := by
      dsimp only [x]; rw [← normSq_eq_norm_sq, mul_conj]
    have hz_powers : (-z ^ n * conj z ^ (m + 1)) * (x ^ n)⁻¹ * (-x) ^ k =
        (-1 : ℂ) ^ n * conj z ^ m * z ^ k := by
      rw [hnk, hx_z_conj, mul_pow z (conj z) (k + 1), neg_eq_neg_one_mul (z * conj z),
        mul_pow (-1 : ℂ) (z * conj z) k, mul_pow z (conj z) k, pow_succ z k,
        pow_succ (conj z) k, pow_succ (conj z) m, pow_succ (-1 : ℂ) k]
      have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz0
      have hcz_ne : conj z ≠ 0 := star_ne_zero.mpr hz0
      have hczk_ne : conj z ^ k ≠ 0 := pow_ne_zero k hcz_ne
      field_simp [hz0, hzk_ne, hcz_ne, hczk_ne]
    rw [hp_neg_m, hp_den_n, hp_b_k, hp_mn_step]
    have hm1_c_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hpm_ne : (((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
    have hpk_ne : (((ascPochhammer ℝ k).eval ((γ + 1) + 1) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
    have hm1_pow_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hx_inv_eq : (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) = x⁻¹ := rfl
    have hP_cast : ((((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1)) ^ 2 /
          ((ascPochhammer ℝ m).eval ((γ + 1) + 1) *
            (ascPochhammer ℝ k).eval ((γ + 1) + 1)) : ℝ) : ℂ) =
        (((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ) ^ 2 /
          ((((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ) *
            (((ascPochhammer ℝ k).eval ((γ + 1) + 1) : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hx_inv_eq, hP_cast]
    set F_val : ℂ := ordinaryHypergeometric (-(m : ℂ)) (-(k : ℂ))
      (-((γ + 1 : ℝ) : ℂ) - (m : ℂ) - (k : ℂ)) x⁻¹
    have hγ1_c_ne : ((γ + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hcoeff : (((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ)) *
          ((-z ^ n * conj z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
            (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)) *
          (((-1 : ℂ) ^ n * ((m + 1 : ℕ) : ℂ) * (ascPochhammer ℂ k).eval ((m - k + 1 : ℕ) : ℂ) /
              (((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ k).eval ((γ + 1) + 1) : ℝ) : ℂ))) *
            (x ^ n)⁻¹ *
            (((((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ)) /
                (((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ)) /
                (ascPochhammer ℂ k).eval ((m - k + 1 : ℕ) : ℂ)) * (-x) ^ k)) =
        (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) *
          ((((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ) ^ 2 /
            ((((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ) *
              (((ascPochhammer ℝ k).eval ((γ + 1) + 1) : ℝ) : ℂ)) *
            conj z ^ m * z ^ k) := by
      calc (((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ)) *
            ((-z ^ n * conj z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
              (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)) *
            (((-1 : ℂ) ^ n * ((m + 1 : ℕ) : ℂ) * (ascPochhammer ℂ k).eval ((m - k + 1 : ℕ) : ℂ) /
                (((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ k).eval ((γ + 1) + 1) : ℝ) : ℂ))) *
              (x ^ n)⁻¹ *
              (((((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ)) /
                  (((γ + 1 : ℝ) : ℂ) * (((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ)) /
                  (ascPochhammer ℂ k).eval ((m - k + 1 : ℕ) : ℂ)) * (-x) ^ k))
          = (((-z ^ n * conj z ^ (m + 1)) * (x ^ n)⁻¹ * (-x) ^ k) * (-1 : ℂ) ^ n) *
              ((((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ) ^ 2 /
                ((((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ) *
                  (((ascPochhammer ℝ k).eval ((γ + 1) + 1) : ℝ) : ℂ))) *
              (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) := by
            field_simp [hγ1_c_ne, hm1_c_ne, hpm_ne, hpk_ne, hc_inv_ne]
        _ = (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) *
              ((((ascPochhammer ℝ (m + k)).eval ((γ + 1) + 1) : ℝ) : ℂ) ^ 2 /
                ((((ascPochhammer ℝ m).eval ((γ + 1) + 1) : ℝ) : ℂ) *
                  (((ascPochhammer ℝ k).eval ((γ + 1) + 1) : ℝ) : ℂ)) *
                conj z ^ m * z ^ k) := by
            rw [hz_powers,
              show (-1 : ℂ) ^ n * conj z ^ m * z ^ k * (-1 : ℂ) ^ n =
                ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (conj z ^ m * z ^ k) by ring,
              hm1_pow_sq, one_mul]
            ring
    linear_combination F_val * hcoeff

/-! ### 3. General `(m, n)` Formula (`1 ≤ n`) via Cauchy–Pompeiu and `n = 0` Boundary Sector -/

/-- Smooth radial cutoff `χ_{r₁, r₂}(w) = smoothTransition ((r₂ - ‖w‖) / (r₂ - r₁))` equal to `1`
on `closedBall 0 r₁`, vanishing outside `ball 0 r₂`, and with bounded `∂_{\bar w} χ`. -/
private def radialNormCutoff (r₁ r₂ : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition ((r₂ - ‖w‖) / (r₂ - r₁))

private lemma contDiff_radialNormCutoff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ < r₂) :
    ContDiff ℝ ∞ (radialNormCutoff r₁ r₂) := by
  refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
  by_cases hw : ‖w‖ < r₁
  · have hopen : IsOpen {v : ℂ | ‖v‖ < r₁} := isOpen_lt continuous_norm continuous_const
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hw] with v hv
    dsimp only [radialNormCutoff]
    have hv' : ‖v‖ < r₁ := hv
    have hden : 0 < r₂ - r₁ := sub_pos.mpr hrr
    have hge : 1 ≤ (r₂ - ‖v‖) / (r₂ - r₁) := (one_le_div hden).mpr (by linarith)
    exact Real.smoothTransition.one_of_one_le hge
  · have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hr₁ (not_lt.mp hw)
    have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ℂ ↦ ‖v‖) w := by
      have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℂ ↦ ‖v‖ ^ 2) := by
        have heq : (fun v : ℂ ↦ ‖v‖ ^ 2) = fun v : ℂ ↦ v.re * v.re + v.im * v.im := by
          ext v; rw [← normSq_eq_norm_sq, normSq_apply]
        rw [heq]
        exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
          (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
      have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ℂ ↦ Real.sqrt (‖v‖ ^ 2)) w :=
        (hsq.contDiffAt).sqrt (sq_pos_of_pos hw_pos).ne'
      refine hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
      exact (Real.sqrt_sq (norm_nonneg v)).symm
    exact ((Real.smoothTransition.contDiffAt (n := (⊤ : ℕ∞))).comp w
      ((contDiffAt_const.sub hnorm_cd).div_const _)).of_le (by simp)

private lemma radialNormCutoff_mem_Icc (r₁ r₂ : ℝ) (w : ℂ) :
    radialNormCutoff r₁ r₂ w ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma radialNormCutoff_eq_one_of_le {r₁ r₂ : ℝ} (hrr : r₁ < r₂) {w : ℂ} (hw : ‖w‖ ≤ r₁) :
    radialNormCutoff r₁ r₂ w = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hrr)).mpr (by linarith))

private lemma radialNormCutoff_eq_zero_of_ge {r₁ r₂ : ℝ} (hrr : r₁ < r₂) {w : ℂ} (hw : r₂ ≤ ‖w‖) :
    radialNormCutoff r₁ r₂ w = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hrr).le)

private lemma exists_bound_deriv_smoothTransition :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ L := by
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun t ht ↦ ?_
    rw [mem_support] at ht
    by_contra hmem
    rcases not_and_or.mp hmem with h0 | h1
    · rw [not_le] at h0
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h0] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      exact ht (by rw [hev.deriv_eq, deriv_const])
    · rw [not_le] at h1
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      exact ht (by rw [hev.deriv_eq, deriv_const])
  obtain ⟨L, hL⟩ := hsupp.exists_bound_of_continuous
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
  exact ⟨max L 0, le_max_right _ _, fun t ↦ (hL t).trans (le_max_left _ _)⟩

private lemma norm_planarWirtingerDerivBar_radialNormCutoff_le
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ L)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ < r₂) (w : ℂ) :
    ‖planarWirtingerDerivBar (fun v : ℂ ↦ (radialNormCutoff r₁ r₂ v : ℂ)) w‖ ≤
      L / (r₂ - r₁) := by
  have hden_pos : 0 < r₂ - r₁ := sub_pos.mpr hrr
  by_cases hw_lt : ‖w‖ < r₁
  · have hopen : IsOpen {v : ℂ | ‖v‖ < r₁} := isOpen_lt continuous_norm continuous_const
    have hev : (fun v : ℂ ↦ (radialNormCutoff r₁ r₂ v : ℂ)) =ᶠ[𝓝 w] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hopen.mem_nhds hw_lt] with v hv
      have hv' : ‖v‖ < r₁ := hv
      rw [radialNormCutoff_eq_one_of_le hrr hv'.le, ofReal_one]
    rw [hev.planarWirtingerDerivBar, planarWirtingerDerivBar_of_differentiableAt
      (differentiableAt_const _), norm_zero]
    exact div_nonneg hL0 hden_pos.le
  · have hw_ge : r₁ ≤ ‖w‖ := not_lt.mp hw_lt
    have hw_pos : 0 < ‖w‖ := hr₁.trans_le hw_ge
    let g : ℝ → ℝ := fun s ↦ Real.smoothTransition ((r₂ - Real.sqrt s) / (r₂ - r₁))
    have heq_g : (fun v : ℂ ↦ (radialNormCutoff r₁ r₂ v : ℂ)) = fun v : ℂ ↦ (g (‖v‖ ^ 2) : ℂ) := by
      ext v; dsimp only [radialNormCutoff, g]
      rw [Real.sqrt_sq (norm_nonneg v)]
    have hs_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
    have hderiv_g : HasDerivAt g
        (deriv Real.smoothTransition ((r₂ - ‖w‖) / (r₂ - r₁)) *
          (-(1 / (2 * ‖w‖)) / (r₂ - r₁))) (‖w‖ ^ 2) := by
      have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt s) (1 / (2 * Real.sqrt (‖w‖ ^ 2))) (‖w‖ ^ 2) :=
        Real.hasDerivAt_sqrt hs_pos.ne'
      rw [Real.sqrt_sq (norm_nonneg w)] at hsqrt
      have hinner : HasDerivAt (fun s : ℝ ↦ (r₂ - Real.sqrt s) / (r₂ - r₁))
          (-(1 / (2 * ‖w‖)) / (r₂ - r₁)) (‖w‖ ^ 2) := by
        simpa using ((hasDerivAt_const (‖w‖ ^ 2) r₂).sub hsqrt).div_const (r₂ - r₁)
      have houter : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((r₂ - ‖w‖) / (r₂ - r₁)))
          ((r₂ - Real.sqrt (‖w‖ ^ 2)) / (r₂ - r₁)) := by
        have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable
          one_ne_zero ((r₂ - Real.sqrt (‖w‖ ^ 2)) / (r₂ - r₁))).hasDerivAt
        rw [Real.sqrt_sq (norm_nonneg w)] at hd ⊢
        exact hd
      have hcomp := houter.comp (‖w‖ ^ 2) hinner
      change HasDerivAt g _ (‖w‖ ^ 2)
      exact hcomp
    rw [heq_g, planarWirtingerDerivBar_ofReal_comp_norm_sq hderiv_g, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_div,
      abs_of_pos one_pos, abs_of_pos (mul_pos two_pos hw_pos), abs_of_pos hden_pos,
      ← Real.norm_eq_abs]
    calc ‖deriv Real.smoothTransition ((r₂ - ‖w‖) / (r₂ - r₁))‖ *
            (1 / (2 * ‖w‖) / (r₂ - r₁)) * ‖w‖
        = ‖deriv Real.smoothTransition ((r₂ - ‖w‖) / (r₂ - r₁))‖ / (2 * (r₂ - r₁)) := by
          field_simp [hw_pos.ne', hden_pos.ne']
      _ ≤ L / (2 * (r₂ - r₁)) := by gcongr; exact hL _
      _ ≤ L / (r₂ - r₁) := div_le_div_of_nonneg_left hL0 hden_pos (by linarith)

/-- **Unrestricted weighted planar Cauchy transform of `Z_{m,n}^γ` for all `m, n : ℕ` with `1 ≤ n`**
(across both `n ≤ m` and `m ≤ n`):
for `-1 < γ`, `m, n : ℕ` with `1 ≤ n`, and `z ∈ Metric.ball (0 : ℂ) 1`,
`[C_γ(Z_{m,n}^γ)](z) = (1 - ‖z‖²)^{γ + 1} Z_{m, n - 1}^{γ + 1}(z)`. -/
theorem weightedDiskCauchyTransform_zernikePoly {γ : ℝ} (hγ : -1 < γ)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    weightedDiskCauchyTransform γ (zernikePoly γ m n) z =
      (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m (n - 1) z := by
  have : Fact (-1 < γ) := ⟨hγ⟩
  set k : ℕ := n - 1
  have hnk : n = k + 1 := (Nat.sub_add_cancel hn).symm
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set δ₀ : ℝ := (1 - ‖z‖) / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  let ε : ℕ → ℝ := fun N ↦ δ₀ / ((N : ℝ) + 1)
  let r₁ : ℕ → ℝ := fun N ↦ 1 - 2 * ε N
  let r₂ : ℕ → ℝ := fun N ↦ 1 - ε N
  have hε_pos : ∀ N : ℕ, 0 < ε N := fun N ↦ div_pos hδ₀_pos (by positivity)
  have hε_le : ∀ N : ℕ, ε N ≤ δ₀ := fun N ↦
    div_le_self hδ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hr₁_gt_z : ∀ N : ℕ, ‖z‖ + δ₀ ≤ r₁ N := fun N ↦ by
    dsimp only [r₁, δ₀] at *; linarith [hε_le N]
  have hr₁_pos : ∀ N : ℕ, 0 < r₁ N := fun N ↦ by linarith [norm_nonneg z, hr₁_gt_z N]
  have hr₁_lt_r₂ : ∀ N : ℕ, r₁ N < r₂ N := fun N ↦ by dsimp only [r₁, r₂]; linarith [hε_pos N]
  have hr₂_lt_one : ∀ N : ℕ, r₂ N < 1 := fun N ↦ by dsimp only [r₂]; linarith [hε_pos N]
  have hr₁_lim : Tendsto r₁ atTop (𝓝 1) := by
    have h0 : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [r₁] using tendsto_const_nhds.sub (h0.const_mul 2)
  let χ : ℕ → ℂ → ℝ := fun N ↦ radialNormCutoff (r₁ N) (r₂ N)
  let uN : ℕ → ℂ → ℂ := fun N w ↦
    if ‖w‖ < (1 + r₂ N) / 2 then
      (χ N w : ℂ) * (((1 - ‖w‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k w
    else 0
  have huN_supp : ∀ N, HasCompactSupport (uN N) := fun N ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (r₂ N))
      fun w hw ↦ ?_
    rw [mem_support] at hw; rw [mem_closedBall_zero_iff]
    by_contra hlt; rw [not_le] at hlt
    apply hw; dsimp only [uN]
    split_ifs with h1
    · have hzero : χ N w = 0 := radialNormCutoff_eq_zero_of_ge (hr₁_lt_r₂ N) hlt.le
      rw [hzero, ofReal_zero, zero_mul, zero_mul]
    · rfl
  have huN_smooth : ∀ N, ContDiff ℝ 1 (uN N) := fun N ↦ by
    refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
    by_cases hw : ‖w‖ < (1 + r₂ N) / 2
    · have hopen : IsOpen {v : ℂ | ‖v‖ < (1 + r₂ N) / 2} :=
        isOpen_lt continuous_norm continuous_const
      have hv_ball : ∀ v, ‖v‖ < (1 + r₂ N) / 2 → v ∈ ball (0 : ℂ) 1 := fun v hv ↦ by
        rw [mem_ball_zero_iff]; linarith [hr₂_lt_one N]
      have hχ_c : ContDiff ℝ ∞ (fun v : ℂ ↦ (χ N v : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_radialNormCutoff (hr₁_pos N) (hr₁_lt_r₂ N))
      have hprod : ContDiffAt ℝ 1
          (fun v : ℂ ↦ (χ N v : ℂ) *
            ((((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v)) w :=
        (hχ_c.contDiffAt.mul
          (((contDiffOn_one_sub_norm_sq_rpow (γ + 1)).mul
            (contDiff_zernikePoly (γ + 1) m k).contDiffOn).contDiffAt
            (isOpen_ball.mem_nhds (hv_ball w hw)))).of_le (by simp)
      refine hprod.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hw] with v hv
      have hv' : ‖v‖ < (1 + r₂ N) / 2 := hv
      dsimp only [uN]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hv' h, mul_assoc]
    · have hopen : IsOpen {v : ℂ | r₂ N < ‖v‖} := isOpen_lt continuous_const continuous_norm
      have hw_gt : r₂ N < ‖w‖ := by linarith [hr₂_lt_one N]
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hw_gt] with v hv
      have hv' : r₂ N < ‖v‖ := hv
      dsimp only [uN]
      split_ifs with h1
      · have hzero : χ N v = 0 := radialNormCutoff_eq_zero_of_ge (hr₁_lt_r₂ N) hv'.le
        rw [hzero, ofReal_zero, zero_mul, zero_mul]
      · rfl
  have huN_at_z : ∀ N, uN N z =
      (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k z := fun N ↦ by
    have hz_r1 : ‖z‖ ≤ r₁ N := by linarith [hr₁_gt_z N]
    have hz_mid : ‖z‖ < (1 + r₂ N) / 2 := by linarith [hr₁_lt_r₂ N, hr₂_lt_one N]
    have hone : χ N z = 1 := radialNormCutoff_eq_one_of_le (hr₁_lt_r₂ N) hz_r1
    dsimp only [uN]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz_mid h, hone, ofReal_one, one_mul]
  let A_term : ℕ → ℂ → ℂ := fun N w ↦
    (ball (0 : ℂ) 1).indicator
      (fun v ↦ (χ N v : ℂ) * (((1 - ‖v‖ ^ 2) ^ γ : ℝ) : ℂ) * zernikePoly γ m n v / (v - z)) w
  let B_term : ℕ → ℂ → ℂ := fun N w ↦
    (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)).indicator
      (fun v ↦ planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v *
        (((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v / (v - z)) w
  have hdbar_uN : ∀ N w, (z - w)⁻¹ • TauCeti.conjWirtingerDeriv (uN N) w 1 =
      A_term N w - B_term N w := fun N w ↦ by
    rw [← planarWirtingerDerivBar_apply]
    by_cases hw_ball : w ∈ ball (0 : ℂ) 1
    · have hev_uN : uN N =ᶠ[𝓝 w] fun v ↦
          (χ N v : ℂ) * ((((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v) := by
        by_cases hw_mid : ‖w‖ < (1 + r₂ N) / 2
        · have hopen : IsOpen {v : ℂ | ‖v‖ < (1 + r₂ N) / 2} :=
            isOpen_lt continuous_norm continuous_const
          filter_upwards [hopen.mem_nhds hw_mid] with v hv
          have hv' : ‖v‖ < (1 + r₂ N) / 2 := hv
          dsimp only [uN]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hv' h, mul_assoc]
        · have hopen : IsOpen {v : ℂ | r₂ N < ‖v‖} := isOpen_lt continuous_const continuous_norm
          have hw_gt : r₂ N < ‖w‖ := by linarith [hr₂_lt_one N]
          filter_upwards [hopen.mem_nhds hw_gt] with v hv
          have hv' : r₂ N < ‖v‖ := hv
          dsimp only [uN]
          have hzero_χ : χ N v = 0 := radialNormCutoff_eq_zero_of_ge (hr₁_lt_r₂ N) hv'.le
          rw [hzero_χ, ofReal_zero, zero_mul]
          split_ifs <;> simp
      have hdiff_χ : DifferentiableAt ℝ (fun v : ℂ ↦ (χ N v : ℂ)) w :=
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_radialNormCutoff (hr₁_pos N) (hr₁_lt_r₂ N))).differentiable
            (by simp)) w
      have hdiff_u : DifferentiableAt ℝ
          (fun v : ℂ ↦ (((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v) w :=
        ((((contDiffOn_one_sub_norm_sq_rpow (γ + 1)).mul
          (contDiff_zernikePoly (γ + 1) m k).contDiffOn).contDiffAt
            (isOpen_ball.mem_nhds hw_ball)).differentiableAt (by simp))
      rw [hev_uN.planarWirtingerDerivBar, planarWirtingerDerivBar_fun_mul hdiff_χ hdiff_u,
        planarWirtingerDerivBar_weight_mul_zernikePoly γ m k hw_ball, ← hnk]
      dsimp only [A_term, B_term]
      rw [indicator_of_mem hw_ball]
      by_cases hwz : w = z
      · have hz_mem : w ∈ closedBall (0 : ℂ) (r₁ N) := by
          rw [hwz, mem_closedBall_zero_iff]; linarith [hr₁_gt_z N]
        have hnot_diff : w ∉ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N) :=
          fun hm ↦ hm.2 hz_mem
        rw [indicator_of_notMem hnot_diff, hwz, sub_self, inv_zero, zero_smul, div_zero, sub_zero]
      · have hsub_ne : w - z ≠ 0 := sub_ne_zero.mpr hwz
        by_cases hw_r1 : w ∈ closedBall (0 : ℂ) (r₁ N)
        · have hnot_diff : w ∉ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N) :=
            fun hm ↦ hm.2 hw_r1
          rw [indicator_of_notMem hnot_diff, sub_zero]
          have hdbar_zero : planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) w = 0 := by
            have hw_le : ‖w‖ ≤ r₁ N := mem_closedBall_zero_iff.mp hw_r1
            rcases hw_le.lt_or_eq with hw_lt | hw_eq
            · have hopen : IsOpen {v : ℂ | ‖v‖ < r₁ N} :=
                isOpen_lt continuous_norm continuous_const
              have hev : (fun x : ℂ ↦ (χ N x : ℂ)) =ᶠ[𝓝 w] fun _ ↦ (1 : ℂ) := by
                filter_upwards [hopen.mem_nhds hw_lt] with v hv
                have hv' : ‖v‖ < r₁ N := hv
                have hone : χ N v = 1 := radialNormCutoff_eq_one_of_le (hr₁_lt_r₂ N) hv'.le
                rw [hone, ofReal_one]
              rw [hev.planarWirtingerDerivBar, planarWirtingerDerivBar_of_differentiableAt
                (differentiableAt_const _)]
            · have hderiv_1 : deriv Real.smoothTransition 1 = 0 := by
                have hcont_d : Continuous (deriv Real.smoothTransition) :=
                  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
                have htend : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / ((j : ℝ) + 1)) atTop (𝓝 1) := by
                  have h0 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
                    tendsto_const_nhds.div_atTop
                      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
                  simpa using tendsto_const_nhds.add h0
                have hd_seq : ∀ j : ℕ,
                    deriv Real.smoothTransition ((1 : ℝ) + 1 / ((j : ℝ) + 1)) = 0 := fun j ↦ by
                  have hgt : 1 < (1 : ℝ) + 1 / ((j : ℝ) + 1) := by
                    have hp : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
                    linarith
                  have hev : Real.smoothTransition =ᶠ[𝓝 ((1 : ℝ) + 1 / ((j : ℝ) + 1))]
                      fun _ ↦ (1 : ℝ) := by
                    filter_upwards [lt_mem_nhds hgt] with s hs
                    exact Real.smoothTransition.one_of_one_le hs.le
                  rw [hev.deriv_eq, deriv_const]
                exact tendsto_nhds_unique (hcont_d.continuousAt.tendsto.comp htend)
                  (tendsto_const_nhds.congr fun j ↦ (hd_seq j).symm)
              have hw_pos : 0 < ‖w‖ := by rw [hw_eq]; exact hr₁_pos N
              let g : ℝ → ℝ := fun s ↦
                Real.smoothTransition ((r₂ N - Real.sqrt s) / (r₂ N - r₁ N))
              have heq_g : (fun x : ℂ ↦ (χ N x : ℂ)) = fun x : ℂ ↦ (g (‖x‖ ^ 2) : ℂ) := by
                ext x; dsimp only [χ, radialNormCutoff, g]
                rw [Real.sqrt_sq (norm_nonneg x)]
              have hs_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
              have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt s)
                  (1 / (2 * Real.sqrt (‖w‖ ^ 2))) (‖w‖ ^ 2) :=
                Real.hasDerivAt_sqrt hs_pos.ne'
              rw [Real.sqrt_sq (norm_nonneg w)] at hsqrt
              have hinner : HasDerivAt (fun s : ℝ ↦ (r₂ N - Real.sqrt s) / (r₂ N - r₁ N))
                  (-(1 / (2 * ‖w‖)) / (r₂ N - r₁ N)) (‖w‖ ^ 2) := by
                simpa using ((hasDerivAt_const (‖w‖ ^ 2) (r₂ N)).sub hsqrt).div_const
                  (r₂ N - r₁ N)
              have harg1 : (r₂ N - Real.sqrt (‖w‖ ^ 2)) / (r₂ N - r₁ N) = 1 := by
                rw [Real.sqrt_sq (norm_nonneg w), hw_eq,
                  div_self (sub_pos.mpr (hr₁_lt_r₂ N)).ne']
              have houter : HasDerivAt Real.smoothTransition 0
                  ((r₂ N - Real.sqrt (‖w‖ ^ 2)) / (r₂ N - r₁ N)) := by
                have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable
                  one_ne_zero ((r₂ N - Real.sqrt (‖w‖ ^ 2)) / (r₂ N - r₁ N))).hasDerivAt
                rw [harg1, hderiv_1] at hd; rw [harg1]; exact hd
              have hderiv_g : HasDerivAt g 0 (‖w‖ ^ 2) := by
                have hcomp := houter.comp (‖w‖ ^ 2) hinner; rw [zero_mul] at hcomp; exact hcomp
              rw [heq_g, planarWirtingerDerivBar_ofReal_comp_norm_sq hderiv_g,
                ofReal_zero, zero_mul]
          rw [hdbar_zero, zero_mul, zero_add, smul_eq_mul,
            show (z - w)⁻¹ = -(w - z)⁻¹ by rw [← inv_neg, neg_sub], div_eq_mul_inv]
          ring
        · have hmem_diff : w ∈ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N) := ⟨hw_ball, hw_r1⟩
          rw [indicator_of_mem hmem_diff, smul_eq_mul,
            show (z - w)⁻¹ = -(w - z)⁻¹ by rw [← inv_neg, neg_sub],
            div_eq_mul_inv, div_eq_mul_inv]
          ring
    · have hw_ge_one : 1 ≤ ‖w‖ := not_lt.mp (mem_ball_zero_iff.not.mp hw_ball)
      have hw_gt_r2 : r₂ N < ‖w‖ := (hr₂_lt_one N).trans_le hw_ge_one
      have hopen : IsOpen {v : ℂ | r₂ N < ‖v‖} := isOpen_lt continuous_const continuous_norm
      have hev0 : uN N =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hw_gt_r2] with v hv
        have hv' : r₂ N < ‖v‖ := hv
        dsimp only [uN]
        split_ifs with h1
        · have hzero : χ N v = 0 := radialNormCutoff_eq_zero_of_ge (hr₁_lt_r₂ N) hv'.le
          rw [hzero, ofReal_zero, zero_mul, zero_mul]
        · rfl
      have hnot_diff : w ∉ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N) := fun hm ↦ hw_ball hm.1
      dsimp only [A_term, B_term]
      rw [hev0.planarWirtingerDerivBar,
        planarWirtingerDerivBar_of_differentiableAt (differentiableAt_const _),
        smul_zero, indicator_of_notMem hw_ball, indicator_of_notMem hnot_diff, sub_zero]
  have hCP : ∀ N,
      (Real.pi : ℂ)⁻¹ * ∫ w, A_term N w - B_term N w =
        (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k z := fun N ↦ by
    have h1 := (huN_supp N).cauchyTransform_conjWirtingerDeriv (huN_smooth N) z
    rw [TauCeti.cauchyTransform_apply, huN_at_z N, smul_eq_mul] at h1
    rw [← h1]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun w ↦ (hdbar_uN N w).symm)
  obtain ⟨CZ, hCZ⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (contDiff_zernikePoly (γ + 1) m k).continuous.continuousOn
  have hCZ_nn : 0 ≤ CZ := (norm_nonneg _).trans (hCZ 0 (mem_closedBall_self zero_le_one))
  obtain ⟨L, hL_nn, hL_bound⟩ := exists_bound_deriv_smoothTransition
  have hA_eq_zernike : ∀ N,
      (Real.pi : ℂ)⁻¹ * ∫ w, A_term N w =
        (Real.pi : ℂ)⁻¹ *
          ∫ w, (χ N w : ℂ) * (zernikePoly γ m n w / (w - z)) ∂zernikeDiskMeasure γ := fun N ↦ by
    dsimp only [A_term]
    rw [integral_indicator isOpen_ball.measurableSet, integral_zernikeDiskMeasure_eq]
    congr 1
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ ?_
    rw [Complex.real_smul]; ring
  have hZ_int : Integrable (fun w : ℂ ↦ zernikePoly γ m n w / (w - z)) (zernikeDiskMeasure γ) :=
    integrable_div_sub_zernikeDiskMeasure_of_continuousOn hγ
      (contDiff_zernikePoly γ m n).continuous.continuousOn hz
  have hA_int_vol : ∀ N, Integrable (A_term N) volume := fun N ↦ by
    dsimp only [A_term]
    rw [integrable_indicator_iff isOpen_ball.measurableSet]
    have h1 : Integrable
        (fun w : ℂ ↦ (χ N w : ℂ) * (zernikePoly γ m n w / (w - z)))
        (zernikeDiskMeasure γ) := by
      have hχ_meas : AEStronglyMeasurable (fun w : ℂ ↦ (χ N w : ℂ)) (zernikeDiskMeasure γ) :=
        (Complex.continuous_ofReal.comp
          (contDiff_radialNormCutoff (hr₁_pos N) (hr₁_lt_r₂ N)).continuous).aestronglyMeasurable
      refine hZ_int.norm.mono (hχ_meas.mul hZ_int.1) ?_
      filter_upwards with w
      have hχ01 := radialNormCutoff_mem_Icc (r₁ N) (r₂ N) w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ01.1, norm_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) hχ01.2
    rw [zernikeDiskMeasure_def] at h1
    have hmeas_dens : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ γ)) :=
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const γ).ennreal_ofReal
    have h1' : Integrable
        (fun w : ℂ ↦ ((ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ γ)).toReal) •
          ((χ N w : ℂ) * (zernikePoly γ m n w / (w - z))))
        (volume.restrict (ball (0 : ℂ) 1)) :=
      (integrable_withDensity_iff_integrable_smul' hmeas_dens
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
    refine h1'.congr ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
      (ae_of_all _ fun w hw ↦ ?_))
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg w]
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hw_pos.le γ), Complex.real_smul]
    ring
  have hB_int_vol : ∀ N, Integrable (B_term N) volume := fun N ↦ by
    dsimp only [B_term]
    have hmeas_set : MeasurableSet (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) :=
      isOpen_ball.measurableSet.diff measurableSet_closedBall
    rw [integrable_indicator_iff hmeas_set]
    have hmeas_fn : AEStronglyMeasurable
        (fun v : ℂ ↦ planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v *
          (((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v / (v - z))
        (volume.restrict (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N))) := by
      have hc1 : Continuous (planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ))) := by
        have hcd : ContDiff ℝ ∞ (fun x : ℂ ↦ (χ N x : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (contDiff_radialNormCutoff (hr₁_pos N) (hr₁_lt_r₂ N))
        exact hcd.planarWirtingerDerivBar.continuous
      have hc2 : ContinuousOn
          (fun v : ℂ ↦ (((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v)
          (ball (0 : ℂ) 1) :=
        ((contDiffOn_one_sub_norm_sq_rpow (γ + 1)).mul
          (contDiff_zernikePoly (γ + 1) m k).contDiffOn).continuousOn
      have hnum : ContinuousOn
          (fun v : ℂ ↦ planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v *
            (((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v)
          (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) := by
        have hmul : ContinuousOn
            (fun v : ℂ ↦ planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v *
              ((((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v))
            (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) :=
          (hc1.continuousOn.mono Set.sdiff_subset).mul (hc2.mono Set.sdiff_subset)
        refine hmul.congr fun v _ ↦ ?_
        ring
      have hquot : ContinuousOn
          (fun v : ℂ ↦ planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v *
            (((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v / (v - z))
          (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) :=
        hnum.div (continuous_id.sub continuous_const).continuousOn fun v hv ↦ by
          have hv_gt : r₁ N < ‖v‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hv.2)
          exact sub_ne_zero.mpr fun hEq ↦ by linarith [hr₁_gt_z N, hEq ▸ hv_gt]
      exact hquot.aestronglyMeasurable hmeas_set
    have : IsFiniteMeasure
        (volume.restrict (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N))) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top⟩
    refine Integrable.of_bound hmeas_fn
      ((L / (r₂ N - r₁ N)) * ((4 * ε N) ^ (γ + 1) * CZ / δ₀)) ?_
    filter_upwards [ae_restrict_mem hmeas_set] with v ⟨hv_ball, hv_not_r1⟩
    have hv_gt_r1 : r₁ N < ‖v‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hv_not_r1)
    have hv_lt_1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv_ball
    have hvz : δ₀ ≤ ‖v - z‖ := by
      have htri := norm_sub_norm_le v z
      linarith [hr₁_gt_z N]
    have h1mv_pos : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have h1mv_le : 1 - ‖v‖ ^ 2 ≤ 4 * ε N := by
      have hsq : (r₁ N) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (hr₁_pos N).le hv_gt_r1.le 2
      have hr1_def : r₁ N = 1 - 2 * ε N := rfl
      nlinarith [hε_pos N]
    have hγ1_pos : 0 < γ + 1 := by linarith
    have hw_le : ‖(((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)‖ ≤ (4 * ε N) ^ (γ + 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1mv_pos.le _)]
      exact Real.rpow_le_rpow h1mv_pos.le h1mv_le hγ1_pos.le
    have hZ_le : ‖zernikePoly (γ + 1) m k v‖ ≤ CZ := hCZ v (ball_subset_closedBall hv_ball)
    have hdχ_le := norm_planarWirtingerDerivBar_radialNormCutoff_le hL_nn hL_bound
      (hr₁_pos N) (hr₁_lt_r₂ N) v
    have hden_pos : 0 < r₂ N - r₁ N := sub_pos.mpr (hr₁_lt_r₂ N)
    have hpow_nn : 0 ≤ (4 * ε N) ^ (γ + 1) := Real.rpow_nonneg (by linarith [hε_pos N]) _
    have hLdiv_nn : 0 ≤ L / (r₂ N - r₁ N) := div_nonneg hL_nn hden_pos.le
    rw [norm_div, norm_mul, norm_mul]
    calc ‖planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v‖ *
            ‖(((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)‖ * ‖zernikePoly (γ + 1) m k v‖ / ‖v - z‖
        ≤ (L / (r₂ N - r₁ N)) * (4 * ε N) ^ (γ + 1) * CZ / δ₀ := by
          have hnum_le :
              ‖planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v‖ *
                ‖(((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)‖ * ‖zernikePoly (γ + 1) m k v‖ ≤
              (L / (r₂ N - r₁ N)) * (4 * ε N) ^ (γ + 1) * CZ := by
            refine mul_le_mul (mul_le_mul hdχ_le hw_le (norm_nonneg _) hLdiv_nn) hZ_le
              (norm_nonneg _) (mul_nonneg hLdiv_nn hpow_nn)
          exact div_le_div₀ (by positivity) hnum_le hδ₀_pos hvz
      _ = (L / (r₂ N - r₁ N)) * ((4 * ε N) ^ (γ + 1) * CZ / δ₀) := by ring
  have hA_lim : Tendsto (fun N : ℕ ↦ (Real.pi : ℂ)⁻¹ * ∫ w, A_term N w) atTop
      (𝓝 (weightedDiskCauchyTransform γ (zernikePoly γ m n) z)) := by
    simp_rw [hA_eq_zernike]
    rw [weightedDiskCauchyTransform_apply]
    refine Tendsto.const_mul (Real.pi : ℂ)⁻¹ ?_
    refine tendsto_integral_of_dominated_convergence
      (fun w ↦ ‖zernikePoly γ m n w / (w - z)‖) ?_ hZ_int.norm ?_ ?_
    · intro N
      exact ((Complex.continuous_ofReal.comp
        (contDiff_radialNormCutoff (hr₁_pos N) (hr₁_lt_r₂ N)).continuous).aestronglyMeasurable).mul
          hZ_int.1
    · intro N
      filter_upwards with w
      have hχ01 := radialNormCutoff_mem_Icc (r₁ N) (r₂ N) w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ01.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hχ01.2
    · filter_upwards [ae_mem_ball_zernikeDiskMeasure γ] with w hw
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr₁_lim).1 ‖w‖ hw_lt)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hone : χ N w = 1 := radialNormCutoff_eq_one_of_le (hr₁_lt_r₂ N) (hN₀ N hN).le
      rw [hone, ofReal_one, one_mul]
  have hB_lim : Tendsto (fun N : ℕ ↦ (Real.pi : ℂ)⁻¹ * ∫ w, B_term N w) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = (Real.pi : ℂ)⁻¹ * 0 by simp]
    refine Tendsto.const_mul (Real.pi : ℂ)⁻¹ ?_
    have hγ1_pos : 0 < γ + 1 := by linarith
    have hB_norm_le : ∀ N : ℕ,
        ‖∫ w, B_term N w‖ ≤ (4 * Real.pi * L * CZ / δ₀) * (4 * ε N) ^ (γ + 1) := fun N ↦ by
      have hmeas_set : MeasurableSet (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) :=
        isOpen_ball.measurableSet.diff measurableSet_closedBall
      have hann_vol : volume.real (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) ≤
          4 * Real.pi * ε N := by
        let ind_fn : ℂ → ℝ := (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)).indicator fun _ ↦ 1
        have hind_int : Integrable ind_fn (zernikeDiskMeasure 0) := by
          rw [zernikeDiskMeasure_zero]
          exact (integrableOn_const (hs := lt_of_le_of_lt (measure_mono Set.sdiff_subset)
            measure_ball_lt_top |>.ne)).integrable_indicator hmeas_set
        have hvol_eq : volume.real (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) =
            ∫ w, ind_fn w ∂zernikeDiskMeasure 0 := by
          dsimp only [ind_fn]
          rw [zernikeDiskMeasure_zero, integral_indicator hmeas_set, setIntegral_const, smul_eq_mul,
            mul_one, Measure.real_def, Measure.real_def, Measure.restrict_apply hmeas_set,
            inter_eq_self_of_subset_left Set.sdiff_subset]
        rw [hvol_eq, integral_zernikeDiskMeasure_eq_integral_circleAverage hind_int]
        have hca_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
            (2 * Real.pi * r * (1 - r ^ 2) ^ (0 : ℝ)) • Real.circleAverage ind_fn 0 r =
              (Ioo (r₁ N) 1).indicator (fun s : ℝ ↦ 2 * Real.pi * s) r := fun r ⟨hr0, hr1⟩ ↦ by
          rw [Real.rpow_zero, mul_one, smul_eq_mul]
          by_cases hgt : r₁ N < r
          · have hmem : r ∈ Ioo (r₁ N) 1 := ⟨hgt, hr1⟩
            have hca1 : Real.circleAverage ind_fn 0 r = 1 := by
              rw [Real.circleAverage_def]
              have hc : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
                  ind_fn (circleMap 0 r θ) = 1 := fun θ _ ↦ by
                have hn : ‖circleMap 0 r θ‖ = r := by
                  rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
                    norm_exp_ofReal_mul_I, mul_one]
                have hmem_c : circleMap 0 r θ ∈ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N) :=
                  ⟨mem_ball_zero_iff.mpr (hn.symm ▸ hr1),
                    fun hm ↦ not_le.mpr (hn.symm ▸ hgt) (mem_closedBall_zero_iff.mp hm)⟩
                exact indicator_of_mem hmem_c _
              rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, sub_zero,
                smul_eq_mul, smul_eq_mul, mul_one,
                inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
            rw [hca1, mul_one, indicator_of_mem hmem]
          · have hnot : r ∉ Ioo (r₁ N) 1 := fun hm ↦ hgt hm.1
            have hle : r ≤ r₁ N := not_lt.mp hgt
            have hca0 : Real.circleAverage ind_fn 0 r = 0 := by
              rw [Real.circleAverage_def]
              have hc : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
                  ind_fn (circleMap 0 r θ) = 0 := fun θ _ ↦ by
                have hn : ‖circleMap 0 r θ‖ = r := by
                  rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
                    norm_exp_ofReal_mul_I, mul_one]
                have hnot_c : circleMap 0 r θ ∉ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N) := by
                  intro hm
                  have hle' : ‖circleMap 0 r θ‖ ≤ r₁ N := hn.symm ▸ hle
                  have hgt' : r₁ N < ‖circleMap 0 r θ‖ := not_le.mp
                    fun hc' ↦ hm.2 (mem_closedBall_zero_iff.mpr hc')
                  linarith
                exact indicator_of_notMem hnot_c _
              rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero, smul_zero]
            rw [hca0, mul_zero, indicator_of_notMem hnot]
        rw [setIntegral_congr_fun measurableSet_Ioo hca_eq, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (Ioo_subset_Ioo_left (hr₁_pos N).le),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (hr₁_lt_r₂ N |>.trans (hr₂_lt_one N)).le]
        have hftc : ∫ s in r₁ N..1, 2 * Real.pi * s = Real.pi * (1 - (r₁ N) ^ 2) := by
          have hd : ∀ s ∈ uIcc (r₁ N) 1,
              HasDerivAt (fun t : ℝ ↦ Real.pi * t ^ 2) (2 * Real.pi * s) s := fun s _ ↦
            ((hasDerivAt_pow 2 s).const_mul Real.pi).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
          ring
        rw [hftc]
        have hr1_def : r₁ N = 1 - 2 * ε N := rfl
        have h1mr1 : 1 - (r₁ N) ^ 2 ≤ 4 * ε N := by rw [hr1_def]; nlinarith [hε_pos N]
        nlinarith [Real.pi_pos]
      dsimp only [B_term]
      rw [integral_indicator hmeas_set]
      have hpt : ∀ v ∈ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N),
          ‖planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v *
            (((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v / (v - z)‖ ≤
          (L / ε N) * ((4 * ε N) ^ (γ + 1) * CZ / δ₀) := by
        intro v ⟨hv_ball, hv_not_r1⟩
        have hv_gt_r1 : r₁ N < ‖v‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hv_not_r1)
        have hv_lt_1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv_ball
        have hvz : δ₀ ≤ ‖v - z‖ := by
          have htri := norm_sub_norm_le v z
          linarith [hr₁_gt_z N]
        have h1mv_pos : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
        have h1mv_le : 1 - ‖v‖ ^ 2 ≤ 4 * ε N := by
          have hsq : (r₁ N) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (hr₁_pos N).le hv_gt_r1.le 2
          have hr1_def : r₁ N = 1 - 2 * ε N := rfl
          nlinarith [hε_pos N]
        have hw_le : ‖(((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)‖ ≤ (4 * ε N) ^ (γ + 1) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1mv_pos.le _)]
          exact Real.rpow_le_rpow h1mv_pos.le h1mv_le hγ1_pos.le
        have hZ_le : ‖zernikePoly (γ + 1) m k v‖ ≤ CZ := hCZ v (ball_subset_closedBall hv_ball)
        have hdχ_le : ‖planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v‖ ≤ L / ε N := by
          have hdiff_r : r₂ N - r₁ N = ε N := by dsimp only [r₁, r₂]; ring
          simpa only [hdiff_r] using norm_planarWirtingerDerivBar_radialNormCutoff_le hL_nn hL_bound
            (hr₁_pos N) (hr₁_lt_r₂ N) v
        rw [norm_div, norm_mul, norm_mul]
        calc ‖planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v‖ *
                ‖(((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)‖ * ‖zernikePoly (γ + 1) m k v‖ / ‖v - z‖
            ≤ (L / ε N) * (4 * ε N) ^ (γ + 1) * CZ / δ₀ := by
              have hnum_le :
                  ‖planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v‖ *
                    ‖(((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ)‖ * ‖zernikePoly (γ + 1) m k v‖ ≤
                  (L / ε N) * (4 * ε N) ^ (γ + 1) * CZ := by
                gcongr
              exact div_le_div₀ (by positivity) hnum_le hδ₀_pos hvz
          _ = (L / ε N) * ((4 * ε N) ^ (γ + 1) * CZ / δ₀) := by ring
      have hmeas_lt : volume (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top
      have hset_le := norm_setIntegral_le_of_norm_le_const hmeas_lt hpt
      have hε_ne : ε N ≠ 0 := (hε_pos N).ne'
      calc ‖∫ v in ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N),
              planarWirtingerDerivBar (fun x ↦ (χ N x : ℂ)) v *
                (((1 - ‖v‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k v / (v - z)‖
          ≤ (L / ε N) * ((4 * ε N) ^ (γ + 1) * CZ / δ₀) *
              volume.real (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (r₁ N)) := hset_le
        _ ≤ (L / ε N) * ((4 * ε N) ^ (γ + 1) * CZ / δ₀) * (4 * Real.pi * ε N) := by
            have hpos_c : 0 ≤ (L / ε N) * ((4 * ε N) ^ (γ + 1) * CZ / δ₀) := by
              have := hε_pos N; positivity
            exact mul_le_mul_of_nonneg_left hann_vol hpos_c
        _ = (4 * Real.pi * L * CZ / δ₀) * (4 * ε N) ^ (γ + 1) := by
            field_simp [hε_ne, hδ₀_pos.ne']
    have h4ε_lim : Tendsto (fun N : ℕ ↦ (4 * ε N) ^ (γ + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ 4 * ε N) atTop (𝓝 0) := by
        have hε0 : Tendsto ε atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa using hε0.const_mul 4
      rw [← Real.zero_rpow hγ1_pos.ne']
      exact (Real.continuousAt_rpow_const 0 (γ + 1) (Or.inr hγ1_pos.le)).tendsto.comp h0
    have hrhs_lim : Tendsto
        (fun N : ℕ ↦ (4 * Real.pi * L * CZ / δ₀) * (4 * ε N) ^ (γ + 1)) atTop (𝓝 0) := by
      simpa using h4ε_lim.const_mul (4 * Real.pi * L * CZ / δ₀)
    exact squeeze_zero_norm hB_norm_le hrhs_lim
  have hdiff_lim : Tendsto
      (fun N : ℕ ↦ (Real.pi : ℂ)⁻¹ * ∫ w, A_term N w - B_term N w) atTop
      (𝓝 (weightedDiskCauchyTransform γ (zernikePoly γ m n) z)) := by
    have hsplit_int : ∀ N : ℕ,
        (Real.pi : ℂ)⁻¹ * ∫ w, A_term N w - B_term N w =
          ((Real.pi : ℂ)⁻¹ * ∫ w, A_term N w) - ((Real.pi : ℂ)⁻¹ * ∫ w, B_term N w) := fun N ↦ by
      rw [integral_sub (hA_int_vol N) (hB_int_vol N), mul_sub]
    simp_rw [hsplit_int]
    simpa using hA_lim.sub hB_lim
  have hconst_lim : Tendsto
      (fun N : ℕ ↦ (Real.pi : ℂ)⁻¹ * ∫ w, A_term N w - B_term N w) atTop
      (𝓝 ((((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) m k z)) := by
    simp_rw [hCP]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hdiff_lim hconst_lim

/-- **Antiholomorphic boundary sector (`n = 0`) of `Complex.weightedDiskCauchyTransform`**:
for `-1 < γ`, `m : ℕ`, and `z ∈ Metric.ball (0 : ℂ) 1`,
`[C_γ(Z_{m,0}^γ)](z) = -(γ + 1)_m (\bar z^{m + 1} / (m + 1)) (1 - ‖z‖²)^{γ + 1}
  ₂F₁(1, γ + m + 2; m + 2; ‖z‖²)`. -/
theorem weightedDiskCauchyTransform_zernikePoly_zero_right {γ : ℝ} (hγ : -1 < γ)
    (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    weightedDiskCauchyTransform γ (zernikePoly γ m 0) z =
      -(((ascPochhammer ℝ m).eval (γ + 1) : ℝ) : ℂ) *
        (conj z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
        (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) *
        ordinaryHypergeometric 1 ((γ + (m : ℝ) + 2 : ℝ) : ℂ)
          (((m + 2 : ℕ) : ℝ) : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hZ : zernikePoly γ m 0 = fun w : ℂ ↦
      (((ascPochhammer ℝ m).eval (γ + 1) : ℝ) : ℂ) *
        (conj w ^ (m - 0) * w ^ (0 - 0) * (((1 - ‖w‖ ^ 2) ^ 0 : ℝ) : ℂ)) := by
    ext w
    rw [zernikePoly_zero_right]
    simp
  rw [hZ, weightedDiskCauchyTransform_const_mul,
    weightedDiskCauchyTransform_monomial_poleFree hγ (le_refl 0) (Nat.zero_le m) hz]
  simp only [Nat.sub_zero, pow_zero, neg_one_mul, Nat.cast_zero, add_zero]
  ring

/-! ### 4. Conjugation-Symmetry Counterexamples for `m ≤ n` (Remark 4.3) -/

/-- Concrete interior evaluation `[C_0(Z_{1,2}^0)](1 / 2) = -9 / 16` at non-degenerate parameters
`γ = 0 > -1`, `m = 1 ≤ n = 2`, and `z = 1 / 2 ∈ Metric.ball (0 : ℂ) 1`. -/
theorem weightedDiskCauchyTransform_zernikePoly_zero_one_two_half :
    weightedDiskCauchyTransform 0 (zernikePoly 0 1 2) (1 / 2 : ℂ) = -9 / 16 := by
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [weightedDiskCauchyTransform_zernikePoly (by norm_num : (-1 : ℝ) < 0) 1 (by omega : 1 ≤ 2) hz,
    show (2 - 1 : ℕ) = 1 by omega, show (0 : ℝ) + 1 = 1 by norm_num,
    zernikePoly_eq_jacobiPoly_of_le 1 (le_refl 1) (1 / 2 : ℂ), hnorm]
  simp only [Nat.sub_self, pow_zero, mul_one, Real.rpow_one, Nat.factorial_one, Nat.cast_one,
    one_mul, Polynomial.jacobiPoly_one, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one,
    eval_add, eval_mul, eval_C, eval_X]
  norm_num

/-- At `γ = 0, m = 1, n = 2, z = 1 / 2`, the conjugated swapped Cauchy transform
`conj ([C_0(Z_{2,1}^0)](conj (1 / 2)))` evaluates to `9 / 8`. -/
theorem conj_weightedDiskCauchyTransform_zernikePoly_zero_two_one_half :
    conj (weightedDiskCauchyTransform 0 (zernikePoly 0 2 1) (conj (1 / 2 : ℂ))) = 9 / 8 := by
  have hconj : conj (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hconj, weightedDiskCauchyTransform_zernikePoly_of_ge (by norm_num : (-1 : ℝ) < 0)
    (le_refl 1) (by omega : 1 ≤ 2) hz, show (1 - 1 : ℕ) = 0 by omega,
    show (0 : ℝ) + 1 = 1 by norm_num, zernikePoly_zero_right, hnorm, hconj]
  simp only [Real.rpow_one, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul,
    map_mul, conj_ofReal, map_pow, hconj]
  norm_num

/-- At `γ = 0, m = 1, n = 2, z = 1 / 2`, the index-swapped Zernike expression
`(1 - ‖1 / 2‖²)^{0 + 1} Z_{2, 1 - 1}^{0 + 1}(1 / 2)` evaluates to `9 / 8`. -/
theorem swapped_zernikePoly_zero_one_two_half :
    (((1 - ‖(1 / 2 : ℂ)‖ ^ 2) ^ ((0 : ℝ) + 1) : ℝ) : ℂ) *
      zernikePoly ((0 : ℝ) + 1) 2 (1 - 1) (1 / 2 : ℂ) = 9 / 8 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hconj : conj (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
  rw [hnorm, show (1 - 1 : ℕ) = 0 by omega, show (0 : ℝ) + 1 = 1 by norm_num,
    zernikePoly_zero_right, hconj]
  simp only [Real.rpow_one, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul]
  norm_num

/-- Explicit inequality at `γ = 0, m = 1, n = 2, z = 1 / 2` refuting the conjugation-swap identity
`[C_γ(Z_{m,n}^γ)](z) = conj ([C_γ(Z_{n,m}^γ)](conj z))`. -/
theorem weightedDiskCauchyTransform_zernikePoly_ne_conj_swap_one_two_half :
    weightedDiskCauchyTransform 0 (zernikePoly 0 1 2) (1 / 2 : ℂ) ≠
      conj (weightedDiskCauchyTransform 0 (zernikePoly 0 2 1) (conj (1 / 2 : ℂ))) := by
  rw [weightedDiskCauchyTransform_zernikePoly_zero_one_two_half,
    conj_weightedDiskCauchyTransform_zernikePoly_zero_two_one_half]
  norm_num

/-- Explicit inequality at `γ = 0, m = 1, n = 2, z = 1 / 2` refuting the index-swapped expression
`[C_γ(Z_{m,n}^γ)](z) = (1 - ‖z‖²)^{γ + 1} Z_{n, m - 1}^{γ + 1}(z)`. -/
theorem weightedDiskCauchyTransform_zernikePoly_ne_swapped_zernike_one_two_half :
    weightedDiskCauchyTransform 0 (zernikePoly 0 1 2) (1 / 2 : ℂ) ≠
      (((1 - ‖(1 / 2 : ℂ)‖ ^ 2) ^ ((0 : ℝ) + 1) : ℝ) : ℂ) *
        zernikePoly ((0 : ℝ) + 1) 2 (1 - 1) (1 / 2 : ℂ) := by
  rw [weightedDiskCauchyTransform_zernikePoly_zero_one_two_half,
    swapped_zernikePoly_zero_one_two_half]
  norm_num

/-- The index-swapped formula `[C_γ(Z_{m,n}^γ)](z) = (1 - ‖z‖²)^{γ + 1} Z_{n, m - 1}^{γ + 1}(z)`
does not hold universally on non-degenerate parameters `-1 < γ`, `1 ≤ m ≤ n`, and nonzero interior
points `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem not_forall_weightedDiskCauchyTransform_zernikePoly_eq_swapped :
    ¬ ∀ (γ : ℝ) (m n : ℕ) (z : ℂ),
      -1 < γ → 1 ≤ m → m ≤ n → z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 →
        weightedDiskCauchyTransform γ (zernikePoly γ m n) z =
          (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) * zernikePoly (γ + 1) n (m - 1) z := fun h ↦
  weightedDiskCauchyTransform_zernikePoly_ne_swapped_zernike_one_two_half
    (h 0 1 2 (1 / 2 : ℂ) (by norm_num) (le_refl 1) (by omega)
      (by rw [mem_ball_zero_iff]; norm_num) (by norm_num))

end Complex

end

end Papers.arxiv_1605_00281
