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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_1611_06755.Defs
public import Papers.arxiv_1611_06755.SeventhOrderReconstruction
public import Papers.arxiv_1611_06755.SmoothnessOperators

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence Analysis of the Seventh-Order WENO-NS7 Scheme

Formalization of Subsection 3.1 ("Convergence order of WENO-NS7 scheme") of Rathan and Naga
Raju (`arXiv:1611.06755v1`):

1. **Asymptotic smoothness indicator expansions (Eqs. (15)–(16))**:
   `wenoNS7LocalBeta_taylor_isBigO` proves `β_k = ξ_1 |f'(x) Δx| + ξ_2 |f''(x) Δx^2| +
   |f'''(x) Δx^3| + O(Δx^4)` for `C^4` functions; `wenoNS7GlobalZeta_isBigO` proves
   `ζ = |β_0 - β_3|^2 = O(Δx^8)` for `C^5` functions; and `wenoNS7GlobalZeta_same_sign_coeff`
   establishes the exact leading constant `((21 ξ_1 + 36 ξ_2 + 72) / 24 * f^{(4)}(x))^2` when
   `f'(x), f''(x), f'''(x) > 0` and `Δx → 0+` (documenting `129/24` vs `81/24` at `ξ_1 = ξ_2 = 1`).
2. **Critical-point lower bounds (Eqs. (17)–(19))**:
   `wenoNS7LocalBeta_lower_noncrit`, `wenoNS7LocalBeta_lower_crit1`, and
   `wenoNS7LocalBeta_lower_crit2` bound `β_k` below by `c |Δx|`, `c |Δx|^2`, and `c |Δx|^3` in
   the non-critical, first-order critical, and second-order critical regimes.
3. **Nonlinear weight convergence rates (Eq. (20)) and seventh-order spatial accuracy**:
   `wenoNS7Weight_sub_ideal_noncrit`, `wenoNS7Weight_sub_ideal_crit1`,
   `wenoNS7Weight_sub_ideal_crit2`, `wenoNS7Weight_sub_ideal_fourth_order`, and the main spatial
   accuracy theorem `wenoNS7_seventh_order_accuracy` proving seventh-order `O(Δx^7)` flux-difference
   convergence for `C^8` functions when `s ≥ 1` at non-critical or first-order critical points and
   `s ≥ 2` at second-order critical points.

## Main declarations

- `Papers.arxiv_1611_06755.wenoNS7LocalBeta_taylor_isBigO`
- `Papers.arxiv_1611_06755.wenoNS7GlobalZeta_isBigO`
- `Papers.arxiv_1611_06755.wenoNS7GlobalZeta_same_sign_coeff`
- `Papers.arxiv_1611_06755.wenoNS7LocalBeta_lower_noncrit`
- `Papers.arxiv_1611_06755.wenoNS7LocalBeta_lower_crit1`
- `Papers.arxiv_1611_06755.wenoNS7LocalBeta_lower_crit2`
- `Papers.arxiv_1611_06755.wenoNS7Weight_sub_ideal_noncrit`
- `Papers.arxiv_1611_06755.wenoNS7Weight_sub_ideal_crit1`
- `Papers.arxiv_1611_06755.wenoNS7Weight_sub_ideal_crit2`
- `Papers.arxiv_1611_06755.wenoNS7Weight_sub_ideal_fourth_order`
- `Papers.arxiv_1611_06755.wenoNS7_seventh_order_accuracy`

## Source correspondence

- `arxiv.tex` (`arXiv:1611.06755v1`): Subsection 3.1 (lines 490–555, Eqs. (15)–(20)).

## Formalization notes

- In Subsection 3.1 (Eq. (16), `arxiv.tex:501`), the leading coefficient of `Δx^4 f^{(4)}_{j+1/2}`
  inside `ζ = [...]^2` is printed as `81/24` (evaluating `21 ξ_1 + 36 ξ_2 + 24` at `ξ_1 = ξ_2 = 1`
  due to the `-1` sign typo on `L_{3,3}` at `arxiv.tex:469`); `wenoNS7GlobalZeta_same_sign_coeff`
  proves the exact coefficient `(21 ξ_1 + 36 ξ_2 + 72) / 24` (`129/24` at `ξ_1 = ξ_2 = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_1611_06755

open Asymptotics Filter
open scoped Topology

/-! ### 1. Asymptotic Taylor Expansions of `β_k` and `ζ` (Eqs. (15)–(16)) -/

private theorem isBigO_abs_sub_abs {l : Filter ℝ} {a b g : ℝ → ℝ}
    (h : (fun x ↦ a x - b x) =O[l] g) :
    (fun x ↦ |a x| - |b x|) =O[l] g := by
  refine (Asymptotics.isBigO_of_le l fun x ↦ ?_).trans h
  simpa only [Real.norm_eq_abs] using abs_abs_sub_abs_le_abs_sub (a x) (b x)

private theorem isBigO_pow_le_of_le {l : Filter ℝ} (hl : l ≤ 𝓝 0) {p q : ℕ} (hpq : q ≤ p) :
    (fun h : ℝ ↦ h ^ p) =O[l] (fun h : ℝ ↦ h ^ q) := by
  rw [isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [hl (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_pow, one_mul] at hh ⊢
  have hsplit : p = (p - q) + q := by omega
  rw [hsplit, pow_add]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg h) q) (pow_le_one₀ (abs_nonneg h) hh.le)

/-- **Local smoothness indicator expansion (Eq. (15))**: for `f` of class `C^4` at the
cell interface `x` and `0 < ξ₁, ξ₂`,
`β_k = ξ_1 |f'(x) Δx| + ξ_2 |f''(x) Δx^2| + |f'''(x) Δx^3| + O(Δx^4)` as `Δx → 0`. -/
theorem wenoNS7LocalBeta_taylor_isBigO {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (_hξ₁ : 0 < ξ₁) (_hξ₂ : 0 < ξ₂) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7LocalBeta ξ₁ ξ₂ k (weno7Stencil f (x - h / 2) h) -
          (ξ₁ * |deriv f x * h| + ξ₂ * |iteratedDeriv 2 f x * h ^ 2| +
            |iteratedDeriv 3 f x * h ^ 3|))
      =O[𝓝 0] (fun h ↦ h ^ 4) := by
  have h0 : (fun h : ℝ ↦
      |wenoNS7DiffOp 0 k (weno7Stencil f (x - h / 2) h)| - |deriv f x * h|)
      =O[𝓝 0] (fun h ↦ h ^ 4) := by
    have hraw := isBigO_abs_sub_abs (wenoNS7DiffOp_taylor_isBigO_four hf 0 k)
    simpa only [Fin.val_zero, zero_add, iteratedDeriv_one, pow_one] using hraw
  have h1 : (fun h : ℝ ↦
      |wenoNS7DiffOp 1 k (weno7Stencil f (x - h / 2) h)| - |iteratedDeriv 2 f x * h ^ 2|)
      =O[𝓝 0] (fun h ↦ h ^ 4) :=
    isBigO_abs_sub_abs (wenoNS7DiffOp_taylor_isBigO_four hf 1 k)
  have h2 : (fun h : ℝ ↦
      |wenoNS7DiffOp 2 k (weno7Stencil f (x - h / 2) h)| - |iteratedDeriv 3 f x * h ^ 3|)
      =O[𝓝 0] (fun h ↦ h ^ 4) :=
    isBigO_abs_sub_abs (wenoNS7DiffOp_taylor_isBigO_four hf 2 k)
  refine (((h0.const_mul_left ξ₁).add (h1.const_mul_left ξ₂)).add h2).congr_left fun h ↦ ?_
  rw [wenoNS7LocalBeta_def]; ring

private theorem wenoNS7GlobalZeta_of_diffOp_sub {ξ₁ ξ₂ : ℝ} {v : ℝ → Fin 7 → ℝ}
    (hdiff : ∀ s : Fin 3,
      (fun h : ℝ ↦ wenoNS7DiffOp s 0 (v h) - wenoNS7DiffOp s 3 (v h)) =O[𝓝 0] (fun h ↦ h ^ 4)) :
    (fun h : ℝ ↦ wenoNS7GlobalZeta ξ₁ ξ₂ (v h)) =O[𝓝 0] (fun h ↦ h ^ 8) := by
  have h0 := isBigO_abs_sub_abs (hdiff 0)
  have h1 := isBigO_abs_sub_abs (hdiff 1)
  have h2 := isBigO_abs_sub_abs (hdiff 2)
  have hβ : (fun h : ℝ ↦
      wenoNS7LocalBeta ξ₁ ξ₂ 0 (v h) - wenoNS7LocalBeta ξ₁ ξ₂ 3 (v h))
      =O[𝓝 0] (fun h ↦ h ^ 4) := by
    refine (((h0.const_mul_left ξ₁).add (h1.const_mul_left ξ₂)).add h2).congr_left fun h ↦ ?_
    rw [wenoNS7LocalBeta_def, wenoNS7LocalBeta_def]; ring
  refine ((hβ.mul hβ).congr'
    (Eventually.of_forall fun h ↦ by rw [wenoNS7GlobalZeta_def, sq_abs, sq])
    EventuallyEq.rfl).trans (isBigO_of_le _ fun h ↦ ?_)
  simp only [Real.norm_eq_abs, ← pow_add, show (4 : ℕ) + 4 = 8 by omega, le_refl]

/-- **Global smoothness indicator order bound (Eq. (16))**: for `f` of class `C^5` at `x`,
`ζ = |β_0 - β_3|^2 = O(Δx^8)` as `Δx → 0`. -/
theorem wenoNS7GlobalZeta_isBigO {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 5 f x) :
    (fun h : ℝ ↦ wenoNS7GlobalZeta ξ₁ ξ₂ (weno7Stencil f (x - h / 2) h))
      =O[𝓝 0] (fun h ↦ h ^ 8) := by
  refine wenoNS7GlobalZeta_of_diffOp_sub fun s ↦ ?_
  have hdiff := ((wenoNS7DiffOp_taylor_isBigO_five hf s 0).sub
    (wenoNS7DiffOp_taylor_isBigO_five hf s 3)).trans
    (isBigO_pow_le_of_le (p := 5) (q := 4) le_rfl (by omega))
  have hcoeff :
      (fun h : ℝ ↦
          (wenoNS7DiffOpFourthCoeff s 0 - wenoNS7DiffOpFourthCoeff s 3) *
            iteratedDeriv 4 f x * h ^ 4)
        =O[𝓝 0] (fun h ↦ h ^ 4) :=
    (isBigO_refl _ _).const_mul_left _
  refine (hdiff.add hcoeff).congr_left fun h ↦ ?_; ring

private theorem wenoNS7DiffOp_eventually_pos_nhdsGT {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (s : Fin 3) (k : Fin 4)
    (hpos : 0 < iteratedDeriv (s.1 + 1) f x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < wenoNS7DiffOp s k (weno7Stencil f (x - h / 2) h) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp ((wenoNS7DiffOp_taylor_isBigO_four hf s k).mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  set C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right _ _
  set δ : ℝ := min 1 (iteratedDeriv (s.1 + 1) f x / (2 * (C₀ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hpos (by linarith))
  filter_upwards [hC, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h hrem_h hgt hball
  have hh_pos : 0 < h := hgt
  have hh_lt : h < δ := by
    have : |h| < δ := by simpa [Metric.mem_ball, dist_zero_right] using hball
    rwa [abs_of_pos hh_pos] at this
  have hh_lt1 : h < 1 := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_lt2 : h < iteratedDeriv (s.1 + 1) f x / (2 * (C₀ + 1)) :=
    lt_of_lt_of_le hh_lt (min_le_right _ _)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hrem_h
  have hrem_le :
      |wenoNS7DiffOp s k (weno7Stencil f (x - h / 2) h) -
        iteratedDeriv (s.1 + 1) f x * h ^ (s.1 + 1)| ≤ C₀ * h ^ 4 :=
    le_trans hrem_h (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh_pos.le 4))
  have h4_le : h ^ 4 ≤ h * h ^ (s.1 + 1) := by
    have hsplit : (4 : ℕ) = 1 + (2 - s.1) + (s.1 + 1) := by fin_cases s <;> simp
    rw [hsplit, pow_add, pow_add, pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (pow_nonneg hh_pos.le _) (pow_le_one₀ hh_pos.le hh_lt1.le))
      hh_pos.le
  have hCh : C₀ * h ≤ iteratedDeriv (s.1 + 1) f x / 2 := by
    have hmul : C₀ * h ≤ C₀ * (iteratedDeriv (s.1 + 1) f x / (2 * (C₀ + 1))) :=
      mul_le_mul_of_nonneg_left hh_lt2.le hC₀_nonneg
    have hle1 : C₀ / (C₀ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C₀ * h ≤ C₀ * (iteratedDeriv (s.1 + 1) f x / (2 * (C₀ + 1))) := hmul
      _ = (C₀ / (C₀ + 1)) * (iteratedDeriv (s.1 + 1) f x / 2) := by field_simp
      _ ≤ 1 * (iteratedDeriv (s.1 + 1) f x / 2) :=
          mul_le_mul_of_nonneg_right hle1 (by linarith)
      _ = iteratedDeriv (s.1 + 1) f x / 2 := one_mul _
  have habs_bound :
      |wenoNS7DiffOp s k (weno7Stencil f (x - h / 2) h) -
        iteratedDeriv (s.1 + 1) f x * h ^ (s.1 + 1)| ≤
      (iteratedDeriv (s.1 + 1) f x / 2) * h ^ (s.1 + 1) := by
    calc |wenoNS7DiffOp s k (weno7Stencil f (x - h / 2) h) -
          iteratedDeriv (s.1 + 1) f x * h ^ (s.1 + 1)|
        ≤ C₀ * h ^ 4 := hrem_le
      _ ≤ C₀ * (h * h ^ (s.1 + 1)) := mul_le_mul_of_nonneg_left h4_le hC₀_nonneg
      _ = (C₀ * h) * h ^ (s.1 + 1) := by ring
      _ ≤ (iteratedDeriv (s.1 + 1) f x / 2) * h ^ (s.1 + 1) :=
          mul_le_mul_of_nonneg_right hCh (pow_nonneg hh_pos.le _)
  have hlow := (abs_sub_le_iff.mp habs_bound).2
  have hhalf_pos : 0 < (iteratedDeriv (s.1 + 1) f x / 2) * h ^ (s.1 + 1) :=
    mul_pos (by linarith) (pow_pos hh_pos _)
  linarith

/-- **Exact leading coefficient of `ζ` in the same-sign regime (Eq. (16))**: when
`f'(x), f''(x), f'''(x) > 0` and `0 < ξ₁, ξ₂`,
`ζ(Δx) = ((21 ξ_1 + 36 ξ_2 + 72) / 24 * f^{(4)}(x))^2 Δx^8 + O(Δx^9)` as `Δx → 0+`.
At `ξ_1 = ξ_2 = 1`, the inner factor equals `129 / 24` (correcting `81 / 24` in `arxiv.tex:501`). -/
theorem wenoNS7GlobalZeta_same_sign_coeff {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 5 f x) (_hξ₁ : 0 < ξ₁) (_hξ₂ : 0 < ξ₂)
    (hd1 : 0 < deriv f x) (hd2 : 0 < iteratedDeriv 2 f x) (hd3 : 0 < iteratedDeriv 3 f x) :
    (fun h : ℝ ↦
        wenoNS7GlobalZeta ξ₁ ξ₂ (weno7Stencil f (x - h / 2) h) -
          ((21 * ξ₁ + 36 * ξ₂ + 72) / 24 * iteratedDeriv 4 f x) ^ 2 * h ^ 8)
      =O[𝓝[>] 0] (fun h ↦ h ^ 9) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  have hd1' : 0 < iteratedDeriv (0 + 1) f x := by simpa only [zero_add, iteratedDeriv_one] using hd1
  have hgt : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hp00 := wenoNS7DiffOp_eventually_pos_nhdsGT hf4 0 0 hd1'
  have hp10 := wenoNS7DiffOp_eventually_pos_nhdsGT hf4 1 0 hd2
  have hp20 := wenoNS7DiffOp_eventually_pos_nhdsGT hf4 2 0 hd3
  have hp03 := wenoNS7DiffOp_eventually_pos_nhdsGT hf4 0 3 hd1'
  have hp13 := wenoNS7DiffOp_eventually_pos_nhdsGT hf4 1 3 hd2
  have hp23 := wenoNS7DiffOp_eventually_pos_nhdsGT hf4 2 3 hd3
  set A : ℝ := (21 * ξ₁ + 36 * ξ₂ + 72) / 24 * iteratedDeriv 4 f x
  have h5_00 := (wenoNS7DiffOp_taylor_isBigO_five hf 0 0).mono hgt
  have h5_10 := (wenoNS7DiffOp_taylor_isBigO_five hf 1 0).mono hgt
  have h5_20 := (wenoNS7DiffOp_taylor_isBigO_five hf 2 0).mono hgt
  have h5_03 := (wenoNS7DiffOp_taylor_isBigO_five hf 0 3).mono hgt
  have h5_13 := (wenoNS7DiffOp_taylor_isBigO_five hf 1 3).mono hgt
  have h5_23 := (wenoNS7DiffOp_taylor_isBigO_five hf 2 3).mono hgt
  have hlin : (fun h : ℝ ↦
      wenoNS7LocalBeta ξ₁ ξ₂ 0 (weno7Stencil f (x - h / 2) h) -
        wenoNS7LocalBeta ξ₁ ξ₂ 3 (weno7Stencil f (x - h / 2) h) + A * h ^ 4)
      =O[𝓝[>] 0] (fun h ↦ h ^ 5) := by
    refine (((((h5_00.sub h5_03).const_mul_left ξ₁).add
      ((h5_10.sub h5_13).const_mul_left ξ₂)).add (h5_20.sub h5_23))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hp00, hp10, hp20, hp03, hp13, hp23] with h h00 h10 h20 h03 h13 h23
    rw [wenoNS7LocalBeta_def, wenoNS7LocalBeta_def,
      abs_of_pos h00, abs_of_pos h10, abs_of_pos h20,
      abs_of_pos h03, abs_of_pos h13, abs_of_pos h23]
    simp only [A, wenoNS7DiffOpFourthCoeff_def]; ring
  have hsub : (fun h : ℝ ↦
      wenoNS7LocalBeta ξ₁ ξ₂ 0 (weno7Stencil f (x - h / 2) h) -
        wenoNS7LocalBeta ξ₁ ξ₂ 3 (weno7Stencil f (x - h / 2) h) - A * h ^ 4)
      =O[𝓝[>] 0] (fun h ↦ h ^ 4) := by
    refine ((hlin.trans (isBigO_pow_le_of_le (p := 5) (q := 4) hgt (by omega))).sub
      ((isBigO_refl (fun h : ℝ ↦ h ^ 4) _).const_mul_left (2 * A))).congr_left fun h ↦ by ring
  refine (hlin.mul hsub).congr' ?_ (Eventually.of_forall fun h ↦ by ring)
  filter_upwards with h
  rw [wenoNS7GlobalZeta_def, sq_abs]; ring

/-! ### 2. Shifted Taylor Expansions and Critical-Point Lower Bounds (Eqs. (17)–(19)) -/

private def shiftDiffOpModel (f : ℝ → ℝ) (x σ h : ℝ) (r : Fin 3) : ℝ :=
  let α : ℝ := σ + 1 / 2
  match r with
  | 0 => deriv f x * h + α * iteratedDeriv 2 f x * h ^ 2 +
      (α ^ 2 / 2) * iteratedDeriv 3 f x * h ^ 3
  | 1 => iteratedDeriv 2 f x * h ^ 2 + α * iteratedDeriv 3 f x * h ^ 3
  | 2 => iteratedDeriv 3 f x * h ^ 3

private lemma weno7Stencil_shift_apply (f : ℝ → ℝ) (x σ h : ℝ) (k q : Fin 4) :
    weno7Stencil f (x + σ * h) h ⟨k.1 + q.1, by omega⟩ =
      f (x + (weno7Offset k q + (σ + 1 / 2)) * h) := by
  fin_cases k <;> fin_cases q <;> simp [weno7Offset_def] <;> congr 1 <;> ring

private lemma sum_coeff_shift_taylor_range_four (f : ℝ → ℝ) (x σ h : ℝ) (r : Fin 3) (k : Fin 4) :
    ∑ q : Fin 4, wenoNS7DiffCoeff r k q *
      (∑ m ∈ Finset.range 4,
        (iteratedDeriv m f x / (m.factorial : ℝ)) *
          ((weno7Offset k q + (σ + 1 / 2)) * h) ^ m) =
      shiftDiffOpModel f x σ h r := by
  fin_cases r <;> fin_cases k <;>
    simp [shiftDiffOpModel, wenoNS7DiffCoeff_def, weno7Offset_def,
      Fin.sum_univ_four, Finset.sum_range_succ, iteratedDeriv_one] <;>
    ring

private theorem wenoNS7DiffOp_shift_taylor_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (σ : ℝ) (r : Fin 3) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7DiffOp r k (weno7Stencil f (x + σ * h) h) - shiftDiffOpModel f x σ h r)
      =O[𝓝 0] (fun h ↦ h ^ 4) := by
  have hq : ∀ q : Fin 4,
      (fun h : ℝ ↦ wenoNS7DiffCoeff r k q *
        (f (x + (weno7Offset k q + (σ + 1 / 2)) * h) -
          ∑ m ∈ Finset.range 4,
            (iteratedDeriv m f x / (m.factorial : ℝ)) *
              ((weno7Offset k q + (σ + 1 / 2)) * h) ^ m))
      =O[𝓝 0] (fun h ↦ h ^ 4) := fun q ↦
    (NumericalAnalysis.taylor_shift_isBigO hf (weno7Offset k q + (σ + 1 / 2))).const_mul_left
      (wenoNS7DiffCoeff r k q)
  have hsum :
      (fun h : ℝ ↦ ∑ q : Fin 4, wenoNS7DiffCoeff r k q *
        (f (x + (weno7Offset k q + (σ + 1 / 2)) * h) -
          ∑ m ∈ Finset.range 4,
            (iteratedDeriv m f x / (m.factorial : ℝ)) *
              ((weno7Offset k q + (σ + 1 / 2)) * h) ^ m))
      =O[𝓝 0] (fun h ↦ h ^ 4) := by
    simpa only [Fin.sum_univ_four] using (((hq 0).add (hq 1)).add (hq 2)).add (hq 3)
  refine hsum.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun h ↦ ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← weno7Stencil_shift_apply f x σ h k,
    ← wenoNS7DiffOp_eq_sum_coeff, sum_coeff_shift_taylor_range_four]

private theorem eventually_lower_bound_of_isBigO_succ {φ : ℝ → ℝ} {a : ℝ} {m : ℕ}
    (ha : a ≠ 0) (hφ : φ =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (m + 1))) :
    ∃ c > 0, ∀ᶠ h in 𝓝[≠] 0, c * |h| ^ m ≤ |a * h ^ m + φ h| := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hφ
  set C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right _ _
  set δ : ℝ := min 1 (|a| / (2 * (C₀ + 1)))
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos ha_pos (by linarith))
  refine ⟨|a| / 2, half_pos ha_pos, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h hφ_h hne hball
  have hh_pos : 0 < |h| := abs_pos.mpr hne
  have hh_lt : |h| < δ := by simpa [Metric.mem_ball, dist_zero_right] using hball
  have hh_lt2 : |h| < |a| / (2 * (C₀ + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
  simp only [Real.norm_eq_abs, abs_pow] at hφ_h
  have hCh : C₀ * |h| ≤ |a| / 2 := by
    have hmul : C₀ * |h| ≤ C₀ * (|a| / (2 * (C₀ + 1))) :=
      mul_le_mul_of_nonneg_left hh_lt2.le hC₀_nonneg
    have hle1 : C₀ / (C₀ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C₀ * |h| ≤ C₀ * (|a| / (2 * (C₀ + 1))) := hmul
      _ = (C₀ / (C₀ + 1)) * (|a| / 2) := by field_simp
      _ ≤ 1 * (|a| / 2) := mul_le_mul_of_nonneg_right hle1 (by linarith)
      _ = |a| / 2 := one_mul _
  have hφ_bound : |φ h| ≤ (|a| / 2) * |h| ^ m := by
    calc |φ h| ≤ C₀ * |h| ^ (m + 1) :=
          le_trans hφ_h (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh_pos.le _))
      _ = (C₀ * |h|) * |h| ^ m := by rw [pow_succ']; ring
      _ ≤ (|a| / 2) * |h| ^ m := mul_le_mul_of_nonneg_right hCh (pow_nonneg hh_pos.le m)
  have htri : |a| * |h| ^ m ≤ |a * h ^ m + φ h| + |φ h| := by
    calc |a| * |h| ^ m = |a * h ^ m| := by rw [abs_mul, abs_pow]
      _ = |(a * h ^ m + φ h) - φ h| := by ring_nf
      _ ≤ |a * h ^ m + φ h| + |φ h| := abs_sub _ _
  linarith

private theorem wenoNS7LocalBeta_shift_lower_noncrit {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (σ : ℝ)
    (hd1 : deriv f x ≠ 0) (k : Fin 4) :
    ∃ c > 0, ∀ᶠ h in 𝓝[≠] 0,
      c * |h| ≤ wenoNS7LocalBeta ξ₁ ξ₂ k (weno7Stencil f (x + σ * h) h) := by
  have hsub : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hquad : (fun h : ℝ ↦
      (σ + 1 / 2) * iteratedDeriv 2 f x * h ^ 2 +
        ((σ + 1 / 2) ^ 2 / 2) * iteratedDeriv 3 f x * h ^ 3) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) :=
    (((isBigO_refl (fun h : ℝ ↦ h ^ 2) _).const_mul_left
      ((σ + 1 / 2) * iteratedDeriv 2 f x)).add
      ((isBigO_pow_le_of_le (p := 3) (q := 2) hsub (by omega)).const_mul_left
        (((σ + 1 / 2) ^ 2 / 2) * iteratedDeriv 3 f x))).congr_left fun h ↦ by ring
  have hrem2 : (fun h : ℝ ↦
      wenoNS7DiffOp 0 k (weno7Stencil f (x + σ * h) h) - deriv f x * h ^ 1)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
    refine (((wenoNS7DiffOp_shift_taylor_isBigO hf σ 0 k).mono hsub).trans
      (isBigO_pow_le_of_le (p := 4) (q := 2) hsub (by omega)) |>.add hquad).congr_left
      fun h ↦ ?_
    simp only [shiftDiffOpModel, pow_one]; ring
  obtain ⟨c₀, hc₀, hbound⟩ := eventually_lower_bound_of_isBigO_succ (m := 1) hd1 hrem2
  refine ⟨ξ₁ * c₀, mul_pos hξ₁ hc₀, ?_⟩
  filter_upwards [hbound] with h hh
  rw [wenoNS7LocalBeta_def, mul_assoc]
  have h1 : c₀ * |h| ≤ |wenoNS7DiffOp 0 k (weno7Stencil f (x + σ * h) h)| := by
    simpa only [pow_one, add_sub_cancel] using hh
  have hrest : 0 ≤ ξ₂ * |wenoNS7DiffOp 1 k (weno7Stencil f (x + σ * h) h)| +
      |wenoNS7DiffOp 2 k (weno7Stencil f (x + σ * h) h)| := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 hξ₁.le]

private theorem wenoNS7LocalBeta_shift_lower_crit1 {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (σ : ℝ)
    (hd2 : iteratedDeriv 2 f x ≠ 0) (k : Fin 4) :
    ∃ c > 0, ∀ᶠ h in 𝓝[≠] 0,
      c * |h| ^ 2 ≤ wenoNS7LocalBeta ξ₁ ξ₂ k (weno7Stencil f (x + σ * h) h) := by
  have hsub : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hrem3 : (fun h : ℝ ↦
      wenoNS7DiffOp 1 k (weno7Stencil f (x + σ * h) h) - iteratedDeriv 2 f x * h ^ 2)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
    refine (((wenoNS7DiffOp_shift_taylor_isBigO hf σ 1 k).mono hsub).trans
      (isBigO_pow_le_of_le (p := 4) (q := 3) hsub (by omega)) |>.add
      ((isBigO_refl (fun h : ℝ ↦ h ^ 3) _).const_mul_left
        ((σ + 1 / 2) * iteratedDeriv 3 f x))).congr_left fun h ↦ ?_
    simp only [shiftDiffOpModel]; ring
  obtain ⟨c₀, hc₀, hbound⟩ := eventually_lower_bound_of_isBigO_succ (m := 2) hd2 hrem3
  refine ⟨ξ₂ * c₀, mul_pos hξ₂ hc₀, ?_⟩
  filter_upwards [hbound] with h hh
  rw [wenoNS7LocalBeta_def, mul_assoc]
  have h1 : c₀ * |h| ^ 2 ≤ |wenoNS7DiffOp 1 k (weno7Stencil f (x + σ * h) h)| := by
    simpa only [add_sub_cancel] using hh
  have hrest : 0 ≤ ξ₁ * |wenoNS7DiffOp 0 k (weno7Stencil f (x + σ * h) h)| +
      |wenoNS7DiffOp 2 k (weno7Stencil f (x + σ * h) h)| := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 hξ₂.le]

private theorem wenoNS7LocalBeta_shift_lower_crit2 {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (σ : ℝ)
    (hd3 : iteratedDeriv 3 f x ≠ 0) (k : Fin 4) :
    ∃ c > 0, ∀ᶠ h in 𝓝[≠] 0,
      c * |h| ^ 3 ≤ wenoNS7LocalBeta ξ₁ ξ₂ k (weno7Stencil f (x + σ * h) h) := by
  have hsub : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hrem4 : (fun h : ℝ ↦
      wenoNS7DiffOp 2 k (weno7Stencil f (x + σ * h) h) - iteratedDeriv 3 f x * h ^ 3)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 4) :=
    ((wenoNS7DiffOp_shift_taylor_isBigO hf σ 2 k).mono hsub).congr_left fun h ↦ by
      simp only [shiftDiffOpModel]
  obtain ⟨c₀, hc₀, hbound⟩ := eventually_lower_bound_of_isBigO_succ (m := 3) hd3 hrem4
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hbound] with h hh
  rw [wenoNS7LocalBeta_def]
  have h1 : c₀ * |h| ^ 3 ≤ |wenoNS7DiffOp 2 k (weno7Stencil f (x + σ * h) h)| := by
    simpa only [add_sub_cancel] using hh
  have hrest : 0 ≤ ξ₁ * |wenoNS7DiffOp 0 k (weno7Stencil f (x + σ * h) h)| +
      ξ₂ * |wenoNS7DiffOp 1 k (weno7Stencil f (x + σ * h) h)| := by positivity
  linarith

/-- **Non-critical lower bound (Eq. (17))**: if `f'(x) ≠ 0`, then `β_k ≥ c |Δx|` near `Δx = 0`. -/
theorem wenoNS7LocalBeta_lower_noncrit {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hd1 : deriv f x ≠ 0) (k : Fin 4) :
    ∃ c > 0, ∀ᶠ h in 𝓝[≠] 0,
      c * |h| ≤ wenoNS7LocalBeta ξ₁ ξ₂ k (weno7Stencil f (x - h / 2) h) := by
  obtain ⟨c, hc, hb⟩ := wenoNS7LocalBeta_shift_lower_noncrit hf hξ₁ hξ₂ (-(1 / 2)) hd1 k
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb] with h hh
  rwa [show x + (-(1 / 2 : ℝ)) * h = x - h / 2 by ring] at hh

/-- **First-order critical-point lower bound (Eq. (18))**: if `f'(x) = 0` and `f''(x) ≠ 0`, then
`β_k ≥ c |Δx|^2` near `Δx = 0`. -/
theorem wenoNS7LocalBeta_lower_crit1 {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (_hd1 : deriv f x = 0) (hd2 : iteratedDeriv 2 f x ≠ 0) (k : Fin 4) :
    ∃ c > 0, ∀ᶠ h in 𝓝[≠] 0,
      c * |h| ^ 2 ≤ wenoNS7LocalBeta ξ₁ ξ₂ k (weno7Stencil f (x - h / 2) h) := by
  obtain ⟨c, hc, hb⟩ := wenoNS7LocalBeta_shift_lower_crit1 hf hξ₁ hξ₂ (-(1 / 2)) hd2 k
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb] with h hh
  rwa [show x + (-(1 / 2 : ℝ)) * h = x - h / 2 by ring] at hh

/-- **Second-order critical-point lower bound (Eq. (19))**: if `f'(x) = f''(x) = 0` and
`f'''(x) ≠ 0`, then `β_k ≥ c |Δx|^3` near `Δx = 0`. -/
theorem wenoNS7LocalBeta_lower_crit2 {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (_hd1 : deriv f x = 0) (_hd2 : iteratedDeriv 2 f x = 0)
    (hd3 : iteratedDeriv 3 f x ≠ 0) (k : Fin 4) :
    ∃ c > 0, ∀ᶠ h in 𝓝[≠] 0,
      c * |h| ^ 3 ≤ wenoNS7LocalBeta ξ₁ ξ₂ k (weno7Stencil f (x - h / 2) h) := by
  obtain ⟨c, hc, hb⟩ := wenoNS7LocalBeta_shift_lower_crit2 hf hξ₁ hξ₂ (-(1 / 2)) hd3 k
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb] with h hh
  rwa [show x + (-(1 / 2 : ℝ)) * h = x - h / 2 by ring] at hh

/-! ### 3. Nonlinear Weight Convergence Rates (Eq. (20)) and Seventh-Order Accuracy -/

private theorem abs_wenoNS7Weight_sub_ideal_le_of_pos_lower {ξ₁ ξ₂ ε M : ℝ} {s : ℕ}
    {v : Fin 7 → ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hβ : ∀ l : Fin 4, M ≤ wenoNS7LocalBeta ξ₁ ξ₂ l v) (k : Fin 4) :
    |wenoNS7Weight ξ₁ ξ₂ ε s v k - weno7IdealWeight k| ≤
      weno7IdealWeight k * (wenoNS7GlobalZeta ξ₁ ξ₂ v / M ^ 2) ^ s := by
  rw [wenoNS7Weight_sub_ideal]
  set r : Fin 4 → ℝ := fun l ↦
    (wenoNS7GlobalZeta ξ₁ ξ₂ v / (wenoNS7LocalBeta ξ₁ ξ₂ l v + ε) ^ 2) ^ s
  set B : ℝ := (wenoNS7GlobalZeta ξ₁ ξ₂ v / M ^ 2) ^ s
  have hζ := wenoNS7GlobalZeta_nonneg ξ₁ ξ₂ v
  have hr_nonneg : ∀ l, 0 ≤ r l := fun l ↦ pow_nonneg (div_nonneg hζ (sq_nonneg _)) s
  have hr_le : ∀ l, r l ≤ B := fun l ↦ by
    refine pow_le_pow_left₀ (div_nonneg hζ (sq_nonneg _)) ?_ s
    refine div_le_div_of_nonneg_left hζ (sq_pos_of_pos hM) ?_
    exact sq_le_sq.mpr
      (by rw [abs_of_pos hM, abs_of_pos (by linarith [hβ l])]; linarith [hβ l])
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
        rw [div_one]; exact mul_le_mul_of_nonneg_left hdiff (weno7IdealWeight_nonneg k)

private theorem weight_isBigO_of_zeta_and_beta_lower {ξ₁ ξ₂ : ℝ} {s m : ℕ}
    {v : ℝ → Fin 7 → ℝ} {ε : ℝ → ℝ} (hm : 2 * m ≤ 8)
    (hε : ∀ᶠ h in 𝓝[≠] 0, 0 ≤ ε h)
    (hζ : (fun h : ℝ ↦ wenoNS7GlobalZeta ξ₁ ξ₂ (v h)) =O[𝓝[≠] 0] (fun h ↦ h ^ 8))
    (hβ : ∀ l : Fin 4, ∃ c > 0, ∀ᶠ h in 𝓝[≠] 0, c * |h| ^ m ≤ wenoNS7LocalBeta ξ₁ ξ₂ l (v h))
    (k : Fin 4) :
    (fun h : ℝ ↦ wenoNS7Weight ξ₁ ξ₂ (ε h) s (v h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ ((8 - 2 * m) * s)) := by
  obtain ⟨c₀, hc₀, hb0⟩ := hβ 0
  obtain ⟨c₁, hc₁, hb1⟩ := hβ 1
  obtain ⟨c₂, hc₂, hb2⟩ := hβ 2
  obtain ⟨c₃, hc₃, hb3⟩ := hβ 3
  set c : ℝ := min (min c₀ c₁) (min c₂ c₃)
  have hc : 0 < c := lt_min (lt_min hc₀ hc₁) (lt_min hc₂ hc₃)
  obtain ⟨Cζ, hCζ⟩ := isBigO_iff.mp hζ
  rw [isBigO_iff]
  refine ⟨weno7IdealWeight k * (max Cζ 0 / c ^ 2) ^ s, ?_⟩
  filter_upwards [hε, hb0, hb1, hb2, hb3, hCζ, self_mem_nhdsWithin] with
    h hε_h h0 h1 h2 h3 hζ_h hne
  have hh_pos : 0 < |h| := abs_pos.mpr hne
  have hall : ∀ l : Fin 4, c * |h| ^ m ≤ wenoNS7LocalBeta ξ₁ ξ₂ l (v h) := fun l ↦ by
    fin_cases l
    · exact le_trans (mul_le_mul_of_nonneg_right
        (le_trans (min_le_left _ _) (min_le_left _ _)) (pow_nonneg hh_pos.le m)) h0
    · exact le_trans (mul_le_mul_of_nonneg_right
        (le_trans (min_le_left _ _) (min_le_right _ _)) (pow_nonneg hh_pos.le m)) h1
    · exact le_trans (mul_le_mul_of_nonneg_right
        (le_trans (min_le_right _ _) (min_le_left _ _)) (pow_nonneg hh_pos.le m)) h2
    · exact le_trans (mul_le_mul_of_nonneg_right
        (le_trans (min_le_right _ _) (min_le_right _ _)) (pow_nonneg hh_pos.le m)) h3
  have hM : 0 < c * |h| ^ m := mul_pos hc (pow_pos hh_pos m)
  have hζ_nonneg : 0 ≤ wenoNS7GlobalZeta ξ₁ ξ₂ (v h) := wenoNS7GlobalZeta_nonneg ξ₁ ξ₂ (v h)
  have hζ_le : wenoNS7GlobalZeta ξ₁ ξ₂ (v h) ≤ max Cζ 0 * |h| ^ 8 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hζ_nonneg, Real.norm_eq_abs, abs_pow] at hζ_h
    exact le_trans hζ_h (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh_pos.le 8))
  have hdiv :
      wenoNS7GlobalZeta ξ₁ ξ₂ (v h) / (c * |h| ^ m) ^ 2 ≤
        (max Cζ 0 / c ^ 2) * |h| ^ (8 - 2 * m) := by
    have hsplit : (8 : ℕ) = (8 - 2 * m) + 2 * m := by omega
    calc wenoNS7GlobalZeta ξ₁ ξ₂ (v h) / (c * |h| ^ m) ^ 2
        ≤ (max Cζ 0 * |h| ^ 8) / (c * |h| ^ m) ^ 2 :=
          div_le_div_of_nonneg_right hζ_le (sq_nonneg _)
      _ = (max Cζ 0 / c ^ 2) * |h| ^ (8 - 2 * m) := by
          conv_lhs => rw [hsplit]
          rw [pow_add, mul_pow, ← pow_mul, mul_comm m 2]
          field_simp [hc.ne', hh_pos.ne']
  have hpow :
      (wenoNS7GlobalZeta ξ₁ ξ₂ (v h) / (c * |h| ^ m) ^ 2) ^ s ≤
        (max Cζ 0 / c ^ 2) ^ s * |h| ^ ((8 - 2 * m) * s) := by
    calc (wenoNS7GlobalZeta ξ₁ ξ₂ (v h) / (c * |h| ^ m) ^ 2) ^ s
        ≤ ((max Cζ 0 / c ^ 2) * |h| ^ (8 - 2 * m)) ^ s :=
          pow_le_pow_left₀ (div_nonneg hζ_nonneg (sq_nonneg _)) hdiv s
      _ = (max Cζ 0 / c ^ 2) ^ s * |h| ^ ((8 - 2 * m) * s) := by rw [mul_pow, ← pow_mul]
  have hw := abs_wenoNS7Weight_sub_ideal_le_of_pos_lower (s := s) hε_h hM hall k
  simpa only [Real.norm_eq_abs, abs_pow] using
    le_trans hw (le_trans (mul_le_mul_of_nonneg_left hpow (weno7IdealWeight_nonneg k))
      (le_of_eq (by ring)))

/-- **Non-critical weight convergence rate (Eq. (20))**: when `f'(x) ≠ 0` and `0 ≤ ε(Δx)`,
`ω_k^{NS7} - d_k = O(Δx^{6s})` as `Δx → 0` (`Δx ≠ 0`). -/
theorem wenoNS7Weight_sub_ideal_noncrit_of_nonneg_eps {f ε : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 5 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hε : ∀ᶠ h in 𝓝[≠] 0, 0 ≤ ε h) (hd1 : deriv f x ≠ 0) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7Weight ξ₁ ξ₂ (ε h) s (weno7Stencil f (x - h / 2) h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (6 * s)) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  exact weight_isBigO_of_zeta_and_beta_lower (m := 1) (by omega) hε
    ((wenoNS7GlobalZeta_isBigO hf).mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (fun l ↦ by simpa only [pow_one] using wenoNS7LocalBeta_lower_noncrit hf4 hξ₁ hξ₂ hd1 l) k

/-- **Non-critical weight convergence rate (Eq. (20), `ε = 0`)**: when `f'(x) ≠ 0`,
`ω_k^{NS7} - d_k = O(Δx^{6s})` as `Δx → 0` (`Δx ≠ 0`). -/
theorem wenoNS7Weight_sub_ideal_noncrit {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 5 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hd1 : deriv f x ≠ 0) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f (x - h / 2) h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (6 * s)) :=
  wenoNS7Weight_sub_ideal_noncrit_of_nonneg_eps hf hξ₁ hξ₂ (Eventually.of_forall fun _ ↦ le_rfl)
    hd1 k

/-- **First-order critical-point weight convergence rate (Eq. (20))**: when `f'(x) = 0`,
`f''(x) ≠ 0`, and `0 ≤ ε(Δx)`, `ω_k^{NS7} - d_k = O(Δx^{4s})` as `Δx → 0` (`Δx ≠ 0`). -/
theorem wenoNS7Weight_sub_ideal_crit1_of_nonneg_eps {f ε : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 5 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hε : ∀ᶠ h in 𝓝[≠] 0, 0 ≤ ε h) (hd1 : deriv f x = 0)
    (hd2 : iteratedDeriv 2 f x ≠ 0) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7Weight ξ₁ ξ₂ (ε h) s (weno7Stencil f (x - h / 2) h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (4 * s)) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  exact weight_isBigO_of_zeta_and_beta_lower (m := 2) (by omega) hε
    ((wenoNS7GlobalZeta_isBigO hf).mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (fun l ↦ wenoNS7LocalBeta_lower_crit1 hf4 hξ₁ hξ₂ hd1 hd2 l) k

/-- **First-order critical-point weight convergence rate (Eq. (20), `ε = 0`)**: when `f'(x) = 0`
and `f''(x) ≠ 0`, `ω_k^{NS7} - d_k = O(Δx^{4s})` as `Δx → 0` (`Δx ≠ 0`). -/
theorem wenoNS7Weight_sub_ideal_crit1 {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 5 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hd1 : deriv f x = 0) (hd2 : iteratedDeriv 2 f x ≠ 0) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f (x - h / 2) h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (4 * s)) :=
  wenoNS7Weight_sub_ideal_crit1_of_nonneg_eps hf hξ₁ hξ₂ (Eventually.of_forall fun _ ↦ le_rfl)
    hd1 hd2 k

/-- **Second-order critical-point weight convergence rate (Eq. (20))**: when
`f'(x) = f''(x) = 0`, `f'''(x) ≠ 0`, and `0 ≤ ε(Δx)`, `ω_k^{NS7} - d_k = O(Δx^{2s})` as
`Δx → 0` (`Δx ≠ 0`). -/
theorem wenoNS7Weight_sub_ideal_crit2_of_nonneg_eps {f ε : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 5 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hε : ∀ᶠ h in 𝓝[≠] 0, 0 ≤ ε h) (hd1 : deriv f x = 0)
    (hd2 : iteratedDeriv 2 f x = 0) (hd3 : iteratedDeriv 3 f x ≠ 0) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7Weight ξ₁ ξ₂ (ε h) s (weno7Stencil f (x - h / 2) h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (2 * s)) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  exact weight_isBigO_of_zeta_and_beta_lower (m := 3) (by omega) hε
    ((wenoNS7GlobalZeta_isBigO hf).mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (fun l ↦ wenoNS7LocalBeta_lower_crit2 hf4 hξ₁ hξ₂ hd1 hd2 hd3 l) k

/-- **Second-order critical-point weight convergence rate (Eq. (20), `ε = 0`)**: when
`f'(x) = f''(x) = 0` and `f'''(x) ≠ 0`, `ω_k^{NS7} - d_k = O(Δx^{2s})` as `Δx → 0`
(`Δx ≠ 0`). -/
theorem wenoNS7Weight_sub_ideal_crit2 {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 5 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hd1 : deriv f x = 0) (hd2 : iteratedDeriv 2 f x = 0)
    (hd3 : iteratedDeriv 3 f x ≠ 0) (k : Fin 4) :
    (fun h : ℝ ↦
        wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f (x - h / 2) h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (2 * s)) :=
  wenoNS7Weight_sub_ideal_crit2_of_nonneg_eps hf hξ₁ hξ₂ (Eventually.of_forall fun _ ↦ le_rfl)
    hd1 hd2 hd3 k

private theorem wenoNS7Weight_shift_isBigO_fourth {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 4 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (σ : ℝ)
    (hs : (deriv f x ≠ 0 ∧ 1 ≤ s) ∨
      (deriv f x = 0 ∧ iteratedDeriv 2 f x ≠ 0 ∧ 1 ≤ s) ∨
      (deriv f x = 0 ∧ iteratedDeriv 2 f x = 0 ∧ iteratedDeriv 3 f x ≠ 0 ∧ 2 ≤ s))
    (k : Fin 4) :
    (fun h : ℝ ↦ wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f (x + σ * h) h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 4) := by
  have hsub : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hζ : (fun h : ℝ ↦ wenoNS7GlobalZeta ξ₁ ξ₂ (weno7Stencil f (x + σ * h) h))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 8) :=
    (wenoNS7GlobalZeta_of_diffOp_sub fun r ↦
      ((wenoNS7DiffOp_shift_taylor_isBigO hf σ r 0).sub
        (wenoNS7DiffOp_shift_taylor_isBigO hf σ r 3)).congr_left fun h ↦ by ring).mono hsub
  have hε : ∀ᶠ h : ℝ in 𝓝[≠] 0, (0 : ℝ) ≤ 0 := Eventually.of_forall fun _ ↦ le_rfl
  rcases hs with ⟨hd1, hs1⟩ | ⟨_hd1, hd2, hs1⟩ | ⟨_hd1, _hd2, hd3, hs2⟩
  · exact (weight_isBigO_of_zeta_and_beta_lower (m := 1) (by omega) hε hζ
      (fun l ↦ by simpa only [pow_one] using
        wenoNS7LocalBeta_shift_lower_noncrit hf hξ₁ hξ₂ σ hd1 l) k).trans
      (isBigO_pow_le_of_le (p := 6 * s) (q := 4) hsub (by omega))
  · exact (weight_isBigO_of_zeta_and_beta_lower (m := 2) (by omega) hε hζ
      (fun l ↦ wenoNS7LocalBeta_shift_lower_crit1 hf hξ₁ hξ₂ σ hd2 l) k).trans
      (isBigO_pow_le_of_le (p := 4 * s) (q := 4) hsub (by omega))
  · exact (weight_isBigO_of_zeta_and_beta_lower (m := 3) (by omega) hε hζ
      (fun l ↦ wenoNS7LocalBeta_shift_lower_crit2 hf hξ₁ hξ₂ σ hd3 l) k).trans
      (isBigO_pow_le_of_le (p := 2 * s) (q := 4) hsub (by omega))

/-- **Fourth-order weight convergence at both cell interfaces (Eqs. (9), (20))**: under the
critical-point exponent conditions (`s ≥ 1` when `f'(x) ≠ 0` or `f'(x) = 0, f''(x) ≠ 0`; `s ≥ 2`
when `f'(x) = f''(x) = 0, f'''(x) ≠ 0`), both the right-interface stencil `weno7Stencil f x h`
(at `x + h/2`) and the left-interface stencil `weno7Stencil f (x - h) h` (at `x - h/2`) satisfy
`ω_k^{NS7} - d_k = O(Δx^4)` as `Δx → 0` (`Δx ≠ 0`). -/
theorem wenoNS7Weight_sub_ideal_fourth_order {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 5 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hs : (deriv f x ≠ 0 ∧ 1 ≤ s) ∨
      (deriv f x = 0 ∧ iteratedDeriv 2 f x ≠ 0 ∧ 1 ≤ s) ∨
      (deriv f x = 0 ∧ iteratedDeriv 2 f x = 0 ∧ iteratedDeriv 3 f x ≠ 0 ∧ 2 ≤ s))
    (k : Fin 4) :
    (fun h : ℝ ↦ wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f x h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 4) ∧
    (fun h : ℝ ↦ wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f (x - h) h) k - weno7IdealWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 4) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  refine ⟨?_, ?_⟩
  · exact (wenoNS7Weight_shift_isBigO_fourth hf4 hξ₁ hξ₂ 0 hs k).congr_left fun h ↦ by
      simp only [zero_mul, add_zero]
  · exact (wenoNS7Weight_shift_isBigO_fourth hf4 hξ₁ hξ₂ (-1) hs k).congr_left fun h ↦ by
      rw [show x + (-1 : ℝ) * h = x - h by ring]

/-- **Main Spatial Convergence Theorem for `WENO-NS7` (Subsection 3.1)**: if `f` is `C^8` at `x`,
`0 < ξ₁, ξ₂`, and `s` satisfies the critical-point order condition (`s ≥ 1` if `f'(x) ≠ 0` or
`f'(x) = 0, f''(x) ≠ 0`; `s ≥ 2` if `f'(x) = f''(x) = 0, f'''(x) ≠ 0`), then the nonlinear
`WENO-NS7` flux difference `(f̂_{j+1/2}^{NS7} - f̂_{j-1/2}^{NS7}) / Δx` approximates `f'(x)` to
seventh order `O(Δx^7)` as `Δx → 0` (`Δx ≠ 0`). -/
theorem wenoNS7_seventh_order_accuracy {f : ℝ → ℝ} {x ξ₁ ξ₂ : ℝ} {s : ℕ}
    (hf : ContDiffAt ℝ 8 f x) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hs : (deriv f x ≠ 0 ∧ 1 ≤ s) ∨
      (deriv f x = 0 ∧ iteratedDeriv 2 f x ≠ 0 ∧ 1 ≤ s) ∨
      (deriv f x = 0 ∧ iteratedDeriv 2 f x = 0 ∧ iteratedDeriv 3 f x ≠ 0 ∧ 2 ≤ s)) :
    (fun h : ℝ ↦
        (weno7Recon (wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f x h)) (weno7Stencil f x h) -
            weno7Recon (wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f (x - h) h))
              (weno7Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 7) := by
  have hf5 : ContDiffAt ℝ 5 f x := hf.of_le (by norm_cast)
  have hsumPos : ∀ᶠ h in 𝓝[≠] 0,
      ∑ k : Fin 4, wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f x h) k = 1 :=
    Eventually.of_forall fun h ↦ sum_wenoNS7Weight_eq_one ξ₁ ξ₂ 0 s _
  have hsumNeg : ∀ᶠ h in 𝓝[≠] 0,
      ∑ k : Fin 4, wenoNS7Weight ξ₁ ξ₂ 0 s (weno7Stencil f (x - h) h) k = 1 :=
    Eventually.of_forall fun h ↦ sum_wenoNS7Weight_eq_one ξ₁ ξ₂ 0 s _
  exact weno7_sufficient_cond hf hsumPos hsumNeg
    (fun k ↦ (wenoNS7Weight_sub_ideal_fourth_order hf5 hξ₁ hξ₂ hs k).1)
    (fun k ↦ (wenoNS7Weight_sub_ideal_fourth_order hf5 hξ₁ hξ₂ hs k).2)

end Papers.arxiv_1611_06755
