module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Chao, Ben W. Reichardt, Chris
   Sutherland, Thomas Vidick, "Test for a large amount of entanglement, using few measurements",
   arXiv:1610.00771, https://arxiv.org/abs/1610.00771, DOI:
   https://doi.org/10.22331/q-2018-09-03-92. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_00771.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Appendix A.2 (Part 1): Tilted CHSH Operator, Bounds, Counterexamples & `X̂_D`

Formalizes Appendix A.2 (`\label{s:sbasic}`, `main.tex:811–849`) of
Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`): the tilted CHSH operator
`B_α = α A_0 ⊗ 1 + A_0 ⊗ (B_0 + B_1) + A_1 ⊗ (B_0 - B_1)` (`0 < α < 2`), its exact Tsirelson bound
`b_α = √(8 + 2 α²)` and achievability on `|ψ_θ⟩` at the repaired angle
`tan(2θ) = √((4 - α²) / (2 α²))`, **Repaired Theorem A.5**, the repaired
`X̂_D` approximate swap and anti-commutation bounds Eq. (A.8)–(A.9) (L834–848), and three compiling
public counterexamples to literal typos in `main.tex` (L816 `tan θ` vs `tan(2θ)`, L825 swapped
`X_A = A_0, Z_A = A_1`, and L836 minus sign / repeated `(1 - Z_D)` in `X̂_D`).

## Main definitions

* `Papers.arxiv_1610_00771.tiltedCHSHOp`: tilted CHSH Bell operator `B_α` (L816).
* `Papers.arxiv_1610_00771.tiltedCHSHBound`: optimal quantum value `b_α = √(8 + 2 α²)` (L816).
* `Papers.arxiv_1610_00771.tiltedAngle`: repaired angle `θ ∈ (0, π/4)` with
  `tan(2θ) = √((4 - α²) / (2 α²))`.
* `Papers.arxiv_1610_00771.xHatLiteral`, `Papers.arxiv_1610_00771.xHat`: literal (L836) and
  repaired `X̂_D` operators for the Appendix A.2 anti-commutation derivation.

## Main results

* `Papers.arxiv_1610_00771.tiltedCHSH_le_bound`: Tsirelson upper bound `⟨ψ | B_α | ψ⟩ ≤ b_α`.
* `Papers.arxiv_1610_00771.tiltedCHSH_achievable`: exact achievability of `b_α` on
  `|ψ_{tiltedAngle α}⟩`.
* `Papers.arxiv_1610_00771.psi_test_literal_tan_theta_counterexample`: public counterexample
  showing literal L816 (`tan θ = √((4 - α²)/(2 α²))`) cannot achieve `b_α` on `|ψ_θ⟩`.
* `Papers.arxiv_1610_00771.psi_test_literal_swapped_XZ_counterexample`: public counterexample
  showing literal L825 (`X_A = A_0, Z_A = A_1`) violates Eq. `(eq:s-z-close)` at `ε = 0`.
* `Papers.arxiv_1610_00771.xHat_literal_counterexample`: public counterexample showing literal
  L836 (`X̂_D` with minus sign and repeated `1 - Z_D`) vanishes identically at `θ = π/4`.
* `Papers.arxiv_1610_00771.xHat_approx_swap_and_anticomm`: repaired Eq. (A.8)–(A.9) (L839–847).
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker

/-! ### Tilted CHSH operator, Tsirelson bound, and repaired angle -/

/-- The tilted CHSH Bell operator `B_α = α (A_0 ⊗ 1) + A_0 ⊗ (B_0 + B_1) + A_1 ⊗ (B_0 - B_1)`
(Appendix A.2, Theorem A.5, L816). -/
@[expose] noncomputable def tiltedCHSHOp {ιA ιB : Type*} [DecidableEq ιB]
    (α : ℝ) (A₀ A₁ : Matrix ιA ιA ℂ) (B₀ B₁ : Matrix ιB ιB ℂ) :
    Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  (α : ℂ) • (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) + A₀ ⊗ₖ (B₀ + B₁) + A₁ ⊗ₖ (B₀ - B₁)

/-- Expansion of the tilted CHSH operator `B_α` into its three tensor terms. -/
theorem tiltedCHSHOp_eq {ιA ιB : Type*} [DecidableEq ιB]
    (α : ℝ) (A₀ A₁ : Matrix ιA ιA ℂ) (B₀ B₁ : Matrix ιB ιB ℂ) :
    tiltedCHSHOp α A₀ A₁ B₀ B₁ =
      (α : ℂ) • (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) + A₀ ⊗ₖ (B₀ + B₁) + A₁ ⊗ₖ (B₀ - B₁) := by
  rw [tiltedCHSHOp]

/-- Optimal quantum violation `b_α = √(8 + 2 α²)` of `B_α` (Theorem A.5, L816). -/
@[expose] noncomputable def tiltedCHSHBound (α : ℝ) : ℝ :=
  Real.sqrt (8 + 2 * α ^ 2)

/-- Repaired state angle `θ ∈ (0, π/4)` satisfying `tan(2θ) = √((4 - α²) / (2 α²))`
(repairing the literal `tan θ` typo at L816). -/
@[expose] noncomputable def tiltedAngle (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arctan (Real.sqrt ((4 - α ^ 2) / (2 * α ^ 2)))

/-- Literal operator `X̂_D` printed at `main.tex:836` (with minus sign and repeated `1 - Z_D`). -/
@[expose] noncomputable def xHatLiteral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) (X Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) • (X * (1 - Z)) -
    ((Real.sin θ / (2 * Real.cos θ) : ℝ) : ℂ) • (X * (1 - Z))

/-- Repaired operator `X̂_D = (cos θ / (2 sin θ)) X (1 - Z) + (sin θ / (2 cos θ)) X (1 + Z)`
(repairing the sign and `(1 + Z)` factor at `main.tex:836`). -/
@[expose] noncomputable def xHat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) (X Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) • (X * (1 - Z)) +
    ((Real.sin θ / (2 * Real.cos θ) : ℝ) : ℂ) • (X * (1 + Z))

private theorem anticommutator_eq_proj_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Z : Matrix ι ι ℂ) :
    (2 : ℂ) • anticommutator X Z = (1 + Z) * X * (1 + Z) - (1 - Z) * X * (1 - Z) := by
  simp only [anticommutator_eq, add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul,
    Matrix.mul_one, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  abel

private theorem sub_kronecker {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem kronecker_sub {l m n p : Type*} (A : Matrix l m ℂ) (B C : Matrix n p ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem add_kronecker {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem kronecker_add {l m n p : Type*} (A : Matrix l m ℂ) (B C : Matrix n p ℂ) :
    A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem neg_kronecker {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

private theorem kronecker_neg {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

theorem tiltedCHSHBound_pos (α : ℝ) : 0 < tiltedCHSHBound α := by
  rw [tiltedCHSHBound]
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg α])

theorem tiltedCHSHBound_sq (α : ℝ) : tiltedCHSHBound α ^ 2 = 8 + 2 * α ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg α])

theorem tiltedCHSHBound_lt_four {α : ℝ} (hα2 : α < 2) (hα0 : 0 < α) :
    tiltedCHSHBound α < 4 := by
  rw [tiltedCHSHBound, Real.sqrt_lt' (by norm_num)]
  nlinarith

theorem two_sqrt_two_lt_tiltedCHSHBound {α : ℝ} (hα0 : 0 < α) :
    2 * Real.sqrt 2 < tiltedCHSHBound α := by
  rw [tiltedCHSHBound]
  have h1 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_pos_of_pos hα0])

/-- Trigonometric identities for the repaired angle `θ = tiltedAngle α` (`0 < α < 2`). -/
theorem tiltedAngle_props {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < tiltedAngle α ∧ tiltedAngle α < Real.pi / 4 ∧
      Real.tan (2 * tiltedAngle α) = Real.sqrt ((4 - α ^ 2) / (2 * α ^ 2)) ∧
      Real.cos (2 * tiltedAngle α) = 2 * α / tiltedCHSHBound α ∧
      Real.sin (2 * tiltedAngle α) = Real.sqrt ((4 - α ^ 2) / (4 + α ^ 2)) ∧
      0 < Real.sin (tiltedAngle α) ∧ 0 < Real.cos (tiltedAngle α) := by
  have h4ma : 0 < 4 - α ^ 2 := by nlinarith
  have h4pa : 0 < 4 + α ^ 2 := by positivity
  have h2a2 : 0 < 2 * α ^ 2 := by positivity
  set t : ℝ := Real.sqrt ((4 - α ^ 2) / (2 * α ^ 2))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos h4ma h2a2)
  have ht_sq : t ^ 2 = (4 - α ^ 2) / (2 * α ^ 2) := Real.sq_sqrt (le_of_lt (div_pos h4ma h2a2))
  have h2θ : 2 * tiltedAngle α = Real.arctan t := by rw [tiltedAngle]; ring
  have hθ_pos : 0 < tiltedAngle α := by
    have ha : 0 < Real.arctan t := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono ht_pos
    rw [tiltedAngle]; linarith
  have hθ_lt : tiltedAngle α < Real.pi / 4 := by
    have ha : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
    rw [tiltedAngle]; linarith
  have htan : Real.tan (2 * tiltedAngle α) = t := by rw [h2θ, Real.tan_arctan]
  have h1pt2 : 1 + t ^ 2 = (4 + α ^ 2) / (2 * α ^ 2) := by
    rw [ht_sq]; field_simp [h2a2.ne']; ring
  have hcos2 : Real.cos (2 * tiltedAngle α) = 2 * α / tiltedCHSHBound α := by
    rw [h2θ, Real.cos_arctan, h1pt2, Real.sqrt_div (le_of_lt h4pa), tiltedCHSHBound]
    have hsq_2a2 : Real.sqrt (2 * α ^ 2) = Real.sqrt 2 * α := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hα0.le]
    have hsq_b : Real.sqrt (8 + 2 * α ^ 2) = Real.sqrt 2 * Real.sqrt (4 + α ^ 2) := by
      rw [show 8 + 2 * α ^ 2 = 2 * (4 + α ^ 2) by ring, Real.sqrt_mul zero_le_two]
    rw [hsq_2a2, hsq_b]
    have h1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 : Real.sqrt (4 + α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h4pa).ne'
    have h3 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [h1, h2, hα0.ne']
    ring_nf
    rw [h3]
  have hsin2 : Real.sin (2 * tiltedAngle α) = Real.sqrt ((4 - α ^ 2) / (4 + α ^ 2)) := by
    rw [h2θ, Real.sin_arctan, h1pt2, Real.sqrt_div (le_of_lt h4pa)]
    dsimp only [t]
    rw [Real.sqrt_div (le_of_lt h4ma), Real.sqrt_div (le_of_lt h4ma)]
    have h1 : Real.sqrt (2 * α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2a2).ne'
    have h2 : Real.sqrt (4 + α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h4pa).ne'
    field_simp [h1, h2]
  have hsin_pos : 0 < Real.sin (tiltedAngle α) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (tiltedAngle α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨hθ_pos, hθ_lt, htan, hcos2, hsin2, hsin_pos, hcos_pos⟩

/-! ### Exact algebraic identities for `B_α` and Tsirelson bound -/

theorem tiltedCHSHOp_isHermitian {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (α : ℝ)
    {A₀ A₁ : Matrix ιA ιA ℂ} {B₀ B₁ : Matrix ιB ιB ℂ}
    (hA₀ : IsReflection A₀) (hA₁ : IsReflection A₁)
    (hB₀ : IsReflection B₀) (hB₁ : IsReflection B₁) :
    (tiltedCHSHOp α A₀ A₁ B₀ B₁).IsHermitian := by
  rw [tiltedCHSHOp, IsHermitian, conjTranspose_add, conjTranspose_add, conjTranspose_smul,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_add, conjTranspose_sub, hA₀.conjTranspose_eq, hA₁.conjTranspose_eq,
    hB₀.conjTranspose_eq, hB₁.conjTranspose_eq, Complex.star_def, Complex.conj_ofReal]

/-- Exact 1-square identity `(8 + 2 α²) I - B_α² = Kᴴ K` where `K = 2 α I - B_α (A₀ ⊗ 1)`. -/
theorem tiltedCHSH_sq_add_K {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (α : ℝ)
    {A₀ A₁ : Matrix ιA ιA ℂ} {B₀ B₁ : Matrix ιB ιB ℂ}
    (hA₀ : IsReflection A₀) (hA₁ : IsReflection A₁)
    (hB₀ : IsReflection B₀) (hB₁ : IsReflection B₁) :
    let B := tiltedCHSHOp α A₀ A₁ B₀ B₁
    let K := ((2 * α : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
      B * (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ))
    ((8 + 2 * α ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) - B * B = Kᴴ * K ∧
      B * B = ((4 + α ^ 2 : ℝ) : ℂ) • 1 +
        ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B₀ + B₁)) +
        (α : ℂ) • (anticommutator A₀ A₁ ⊗ₖ (B₀ - B₁)) -
        commutator A₀ A₁ ⊗ₖ commutator B₀ B₁ := by
  intro B K
  set Bp := B₀ + B₁
  set Bm := B₀ - B₁
  have hBp_sq_add_Bm_sq : Bp * Bp + Bm * Bm = (4 : ℂ) • (1 : Matrix ιB ιB ℂ) := by
    simp only [Bp, Bm, add_mul, mul_add, sub_mul, mul_sub, hB₀.mul_self, hB₁.mul_self]
    ext p q; simp; ring
  have hBp_Bm : Bp * Bm = -commutator B₀ B₁ := by
    simp only [Bp, Bm, commutator_eq, add_mul, mul_sub, hB₀.mul_self, hB₁.mul_self]; abel
  have hBm_Bp : Bm * Bp = commutator B₀ B₁ := by
    simp only [Bp, Bm, commutator_eq, sub_mul, mul_add, hB₀.mul_self, hB₁.mul_self]; abel
  have hB_sq : B * B = ((4 + α ^ 2 : ℝ) : ℂ) • 1 +
      ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp) +
      (α : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Bm) -
      commutator A₀ A₁ ⊗ₖ commutator B₀ B₁ := by
    dsimp only [B, tiltedCHSHOp]
    rw [show B₀ + B₁ = Bp from rfl, show B₀ - B₁ = Bm from rfl]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_kronecker_mul,
      hA₀.mul_self, hA₁.mul_self, Matrix.one_mul, Matrix.mul_one, hBp_Bm, hBm_Bp]
    have h1 : (1 : Matrix ιA ιA ℂ) ⊗ₖ (Bp * Bp) + (1 : Matrix ιA ιA ℂ) ⊗ₖ (Bm * Bm) =
        (4 : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
      rw [← kronecker_add, hBp_sq_add_Bm_sq, kronecker_smul, one_kronecker_one]
    have h2 : ((α : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp)) +
        ((α : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp)) =
        ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp) := by
      rw [← add_smul]; congr 1; push_cast; ring
    have h3 : (α : ℂ) • ((A₀ * A₁) ⊗ₖ Bm) + (α : ℂ) • ((A₁ * A₀) ⊗ₖ Bm) =
        (α : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Bm) := by
      rw [← smul_add, ← add_kronecker, anticommutator_eq]
    have h4 : (A₀ * A₁) ⊗ₖ (-commutator B₀ B₁) + (A₁ * A₀) ⊗ₖ commutator B₀ B₁ =
        -(commutator A₀ A₁ ⊗ₖ commutator B₀ B₁) := by
      rw [kronecker_neg, commutator_eq A₀ A₁, sub_kronecker]; abel
    have h5 : ((α : ℂ) * (α : ℂ)) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 : Matrix ιB ιB ℂ)) +
        (4 : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) =
        ((4 + α ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
      rw [one_kronecker_one, ← add_smul]; congr 1; push_cast; ring
    rw [sub_eq_add_neg, ← h4, ← h3, ← h2, ← h5, ← h1]; abel
  have hK_eq : K = (α : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
      (1 : Matrix ιA ιA ℂ) ⊗ₖ Bp - (A₁ * A₀) ⊗ₖ Bm := by
    dsimp only [K, B, tiltedCHSHOp]
    rw [show B₀ + B₁ = Bp from rfl, show B₀ - B₁ = Bm from rfl]
    simp only [add_mul, Matrix.smul_mul, ← mul_kronecker_mul, hA₀.mul_self, Matrix.mul_one,
      one_kronecker_one]
    have h2a : ((2 * α : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) - (α : ℂ) • 1 =
        (α : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
      rw [← sub_smul]; congr 1; push_cast; ring
    rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, h2a]
  have hKh_eq : Kᴴ = (α : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
      (1 : Matrix ιA ιA ℂ) ⊗ₖ Bp - (A₀ * A₁) ⊗ₖ Bm := by
    rw [hK_eq, conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul,
      hA₀.conjTranspose_eq, hA₁.conjTranspose_eq, Complex.star_def, Complex.conj_ofReal]
    have hBpH : Bpᴴ = Bp := by
      simp only [Bp, conjTranspose_add, hB₀.conjTranspose_eq, hB₁.conjTranspose_eq]
    have hBmH : Bmᴴ = Bm := by
      simp only [Bm, conjTranspose_sub, hB₀.conjTranspose_eq, hB₁.conjTranspose_eq]
    rw [hBpH, hBmH]
  have hKhK : Kᴴ * K = ((4 + α ^ 2 : ℝ) : ℂ) • 1 -
      ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp) -
      (α : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Bm) +
      commutator A₀ A₁ ⊗ₖ commutator B₀ B₁ := by
    rw [hKh_eq, hK_eq]
    have hA0110 : (A₀ * A₁) * (A₁ * A₀) = 1 := by
      calc (A₀ * A₁) * (A₁ * A₀) = A₀ * (A₁ * A₁) * A₀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hA₁.mul_self, Matrix.mul_one, hA₀.mul_self]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.mul_one, ← mul_kronecker_mul, hA0110, hBp_Bm, hBm_Bp]
    have h1 : (1 : Matrix ιA ιA ℂ) ⊗ₖ (Bp * Bp) + (1 : Matrix ιA ιA ℂ) ⊗ₖ (Bm * Bm) =
        (4 : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
      rw [← kronecker_add, hBp_sq_add_Bm_sq, kronecker_smul, one_kronecker_one]
    have h2 : ((α : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp)) +
        ((α : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp)) =
        ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp) := by
      rw [← add_smul]; congr 1; push_cast; ring
    have h3 : (α : ℂ) • ((A₀ * A₁) ⊗ₖ Bm) + (α : ℂ) • ((A₁ * A₀) ⊗ₖ Bm) =
        (α : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Bm) := by
      rw [← smul_add, ← add_kronecker, anticommutator_eq]
    have h4 : (A₀ * A₁) ⊗ₖ commutator B₀ B₁ + (A₁ * A₀) ⊗ₖ (-commutator B₀ B₁) =
        commutator A₀ A₁ ⊗ₖ commutator B₀ B₁ := by
      rw [kronecker_neg, commutator_eq A₀ A₁, sub_kronecker]; abel
    have h5 : ((α : ℂ) * (α : ℂ)) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) +
        (4 : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) =
        ((4 + α ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
      rw [← add_smul]; congr 1; push_cast; ring
    rw [← h4, ← h3, ← h2, ← h5, ← h1]; abel
  refine ⟨?_, hB_sq⟩
  rw [hB_sq, hKhK]
  have h8 : ((8 + 2 * α ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
      ((4 + α ^ 2 : ℝ) : ℂ) • 1 = ((4 + α ^ 2 : ℝ) : ℂ) • 1 := by
    rw [← sub_smul]; congr 1; push_cast; ring
  calc ((8 + 2 * α ^ 2 : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
        (((4 + α ^ 2 : ℝ) : ℂ) • 1 + ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp) +
          (α : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Bm) - commutator A₀ A₁ ⊗ₖ commutator B₀ B₁)
      = (((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 - ((4 + α ^ 2 : ℝ) : ℂ) • 1) -
          ((2 * α : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ Bp) -
          (α : ℂ) • (anticommutator A₀ A₁ ⊗ₖ Bm) + commutator A₀ A₁ ⊗ₖ commutator B₀ B₁ := by abel
    _ = _ := by rw [h8]

/-- Exact 2-square linear SOS: `b_α I - B_α = (1/(2 b_α)) [(b_α I - B_α)² + Kᴴ K]`. -/
theorem tiltedCHSH_sos_expectation {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (α : ℝ)
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    {A₀ A₁ : Matrix ιA ιA ℂ} {B₀ B₁ : Matrix ιB ιB ℂ}
    (hA₀ : IsReflection A₀) (hA₁ : IsReflection A₁)
    (hB₀ : IsReflection B₀) (hB₁ : IsReflection B₁) :
    let B := tiltedCHSHOp α A₀ A₁ B₀ B₁
    let b := tiltedCHSHBound α
    let K := ((2 * α : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) -
      B * (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ))
    b - (star ψ.ofLp ⬝ᵥ (applyOp B ψ).ofLp).re =
      (2 * b)⁻¹ * (‖applyOp ((b : ℂ) • 1 - B) ψ‖ ^ 2 + ‖applyOp K ψ‖ ^ 2) := by
  intro B b K
  have hb_pos : 0 < b := tiltedCHSHBound_pos α
  have hb_sq : b ^ 2 = 8 + 2 * α ^ 2 := tiltedCHSHBound_sq α
  have hB_herm : B.IsHermitian := tiltedCHSHOp_isHermitian α hA₀ hA₁ hB₀ hB₁
  have hKK := (tiltedCHSH_sq_add_K α hA₀ hA₁ hB₀ hB₁).1
  have hmat : ((2 * b : ℝ) : ℂ) • ((b : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) - B) =
      ((b : ℂ) • 1 - B)ᴴ * ((b : ℂ) • 1 - B) + Kᴴ * K := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hB_herm.eq, Complex.star_def,
      Complex.conj_ofReal, ← hKK]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub]
    have hbb : ((b : ℂ) * (b : ℂ)) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) +
        ((8 + 2 * α ^ 2 : ℝ) : ℂ) • 1 = (((2 * b : ℝ) : ℂ) * (b : ℂ)) • 1 := by
      rw [← add_smul]; congr 1
      norm_cast; nlinarith [hb_sq]
    have h2b : (b : ℂ) • B + (b : ℂ) • B = ((2 * b : ℝ) : ℂ) • B := by
      rw [← add_smul]; congr 1; push_cast; ring
    rw [← hbb, ← h2b]; abel
  have hself : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    have h := inner_eq_star_dotProduct ψ ψ
    rw [inner_self_eq_norm_sq_to_K, hψ] at h; simpa using h.symm
  have hvec (M : Matrix (ιA × ιB) (ιA × ιB) ℂ) : (applyOp M ψ).ofLp = M *ᵥ ψ.ofLp := by
    ext p; exact applyOp_apply M ψ p
  have hre_eq : (2 * b) * (b - (star ψ.ofLp ⬝ᵥ (applyOp B ψ).ofLp).re) =
      ‖applyOp ((b : ℂ) • 1 - B) ψ‖ ^ 2 + ‖applyOp K ψ‖ ^ 2 := by
    rw [norm_applyOp_sq_eq, norm_applyOp_sq_eq, ← Complex.add_re, ← dotProduct_add,
      ← Matrix.add_mulVec, ← hmat, smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hself, mul_one, ← hvec]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      zero_mul, sub_zero]
  have h2b_ne : 2 * b ≠ 0 := by positivity
  rw [← hre_eq, inv_mul_cancel_left₀ h2b_ne]

/-- **Tsirelson upper bound** (Theorem A.5, L816): `⟨ψ | B_α | ψ⟩ ≤ b_α = √(8 + 2 α²)` for all
reflections `A₀, A₁, B₀, B₁` and every unit bipartite state `|ψ⟩`. -/
theorem tiltedCHSH_le_bound {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (α : ℝ)
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    {A₀ A₁ : Matrix ιA ιA ℂ} {B₀ B₁ : Matrix ιB ιB ℂ}
    (hA₀ : IsReflection A₀) (hA₁ : IsReflection A₁)
    (hB₀ : IsReflection B₀) (hB₁ : IsReflection B₁) :
    (star ψ.ofLp ⬝ᵥ (applyOp (tiltedCHSHOp α A₀ A₁ B₀ B₁) ψ).ofLp).re ≤ tiltedCHSHBound α := by
  have hsos := tiltedCHSH_sos_expectation α hψ hA₀ hA₁ hB₀ hB₁
  have hb_pos : 0 < tiltedCHSHBound α := tiltedCHSHBound_pos α
  have hnn : 0 ≤ (2 * tiltedCHSHBound α)⁻¹ *
      (‖applyOp ((tiltedCHSHBound α : ℂ) • 1 - tiltedCHSHOp α A₀ A₁ B₀ B₁) ψ‖ ^ 2 +
        ‖applyOp (((2 * α : ℝ) : ℂ) • 1 -
          tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ‖ ^ 2) := by
    positivity
  linarith

/-- **Exact achievability** (Theorem A.5, L816, repaired angle `tan(2θ) = √((4-α²)/(2α²))`):
`b_α` is achieved on `|ψ_{tiltedAngle α}⟩` with `A₀ = σ^z`, `A₁ = σ^x`, and
`B_0 = cos μ σ^z + sin μ σ^x`, `B_1 = cos μ σ^z - sin μ σ^x`. -/
theorem tiltedCHSH_achievable {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ (B₀ B₁ : Matrix Bool Bool ℂ),
      IsReflection B₀ ∧ IsReflection B₁ ∧
      (star (psiTheta (tiltedAngle α)).ofLp ⬝ᵥ
        (applyOp (tiltedCHSHOp α pauliZ pauliX B₀ B₁)
          (psiTheta (tiltedAngle α))).ofLp).re = tiltedCHSHBound α := by
  set θ := tiltedAngle α
  set b := tiltedCHSHBound α
  set cμ : ℝ := b / 4
  set sμ : ℝ := Real.sqrt ((4 - α ^ 2) / 8)
  have h4ma : 0 < 4 - α ^ 2 := by nlinarith
  have hcs_sq : cμ ^ 2 + sμ ^ 2 = 1 := by
    have hb2 := tiltedCHSHBound_sq α
    have hs2 : sμ ^ 2 = (4 - α ^ 2) / 8 := Real.sq_sqrt (by positivity)
    dsimp only [cμ]
    nlinarith
  let B₀ : Matrix Bool Bool ℂ := (cμ : ℂ) • pauliZ + (sμ : ℂ) • pauliX
  let B₁ : Matrix Bool Bool ℂ := (cμ : ℂ) • pauliZ - (sμ : ℂ) • pauliX
  have hrefl (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      IsReflection ((cμ : ℂ) • pauliZ + ((sgn * sμ : ℝ) : ℂ) • pauliX) := by
    refine IsReflection.of_parts ?_ ?_
    · rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
        pauliZ_isReflection.conjTranspose_eq, pauliX_isReflection.conjTranspose_eq,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    · simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        pauliZ_isReflection.mul_self, pauliX_isReflection.mul_self, pauliX_mul_pauliZ, smul_neg]
      rw [mul_comm (((sgn * sμ : ℝ) : ℂ)) (cμ : ℂ)]
      have hsum : ((cμ : ℂ) * (cμ : ℂ)) • (1 : Matrix Bool Bool ℂ) +
          (((sgn * sμ : ℝ) : ℂ) * ((sgn * sμ : ℝ) : ℂ)) • 1 = 1 := by
        rw [← add_smul, show (cμ : ℂ) * (cμ : ℂ) +
            ((sgn * sμ : ℝ) : ℂ) * ((sgn * sμ : ℝ) : ℂ) = 1 by
          norm_cast; nlinarith [hcs_sq, hsgn], one_smul]
      refine Eq.trans ?_ hsum
      abel
  have hB₀ : IsReflection B₀ := by simpa [B₀] using hrefl 1 (by norm_num)
  have hB₁ : IsReflection B₁ := by
    have h := hrefl (-1) (by norm_num)
    simpa [B₁, sub_eq_add_neg, neg_smul] using h
  refine ⟨B₀, B₁, hB₀, hB₁, ?_⟩
  have hBp : B₀ + B₁ = ((2 * cμ : ℝ) : ℂ) • pauliZ := by
    dsimp only [B₀, B₁]
    rw [show (cμ : ℂ) • pauliZ + (sμ : ℂ) • pauliX + ((cμ : ℂ) • pauliZ - (sμ : ℂ) • pauliX) =
      (cμ : ℂ) • pauliZ + (cμ : ℂ) • pauliZ by abel, ← add_smul]
    congr 1; push_cast; ring
  have hBm : B₀ - B₁ = ((2 * sμ : ℝ) : ℂ) • pauliX := by
    dsimp only [B₀, B₁]
    rw [show (cμ : ℂ) • pauliZ + (sμ : ℂ) • pauliX - ((cμ : ℂ) • pauliZ - (sμ : ℂ) • pauliX) =
      (sμ : ℂ) • pauliX + (sμ : ℂ) • pauliX by abel, ← add_smul]
    congr 1; push_cast; ring
  have hexp_Z1 : (star (psiTheta θ).ofLp ⬝ᵥ
      (applyOp (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp).re = Real.cos (2 * θ) := by
    rw [Real.cos_two_mul', dotProduct, Fintype.sum_prod_type]
    simp [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      psiTheta_apply]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
    ring
  have hexp_ZZ : (star (psiTheta θ).ofLp ⬝ᵥ
      (applyOp (pauliZ ⊗ₖ pauliZ) (psiTheta θ)).ofLp).re = 1 := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      psiTheta_apply]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
    have hsc := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hexp_XX : (star (psiTheta θ).ofLp ⬝ᵥ
      (applyOp (pauliX ⊗ₖ pauliX) (psiTheta θ)).ofLp).re = Real.sin (2 * θ) := by
    rw [Real.sin_two_mul, dotProduct, Fintype.sum_prod_type]
    simp [applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      psiTheta_apply]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
    ring
  rw [tiltedCHSHOp, hBp, hBm, kronecker_smul, kronecker_smul, applyOp_add, applyOp_add,
    applyOp_smul, applyOp_smul, applyOp_smul]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hexp_Z1, hexp_ZZ, hexp_XX]
  obtain ⟨_, _, _, hcos2, hsin2, _, _⟩ := tiltedAngle_props hα0 hα2
  rw [hcos2, hsin2]
  have hb_pos : 0 < b := tiltedCHSHBound_pos α
  have hb2 : b ^ 2 = 8 + 2 * α ^ 2 := tiltedCHSHBound_sq α
  have hprod : 2 * sμ * Real.sqrt ((4 - α ^ 2) / (4 + α ^ 2)) = (4 - α ^ 2) / b := by
    have h4pa : 0 < 4 + α ^ 2 := by positivity
    have h1 : sμ * Real.sqrt ((4 - α ^ 2) / (4 + α ^ 2)) =
        (4 - α ^ 2) / (2 * b) := by
      have hlhs_nn : 0 ≤ sμ * Real.sqrt ((4 - α ^ 2) / (4 + α ^ 2)) := by positivity
      have hrhs_nn : 0 ≤ (4 - α ^ 2) / (2 * b) := by positivity
      apply (sq_eq_sq₀ hlhs_nn hrhs_nn).mp
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        hb2]
      field_simp [h4pa.ne', show (8 + 2 * α ^ 2 : ℝ) ≠ 0 by positivity]
      ring
    rw [mul_assoc, h1]
    field_simp [hb_pos.ne']
  rw [hprod]
  dsimp only [cμ]
  rw [show tiltedCHSHBound α = b from rfl]
  field_simp [hb_pos.ne']
  nlinarith [hb2]

/-! ### Public counterexamples to literal typos in Appendix A.2 (`main.tex:816, 825, 836`) -/

/-- **Counterexample to literal Theorem A.5 L816 (`tan θ` vs `tan(2θ)`)**:
At `α = 1`, `θ = arctan(√(3/2))` satisfies the literal equation `tan θ = √((4 - α²)/(2 α²))`,
yet NO one-qubit reflection strategy `(A₀, A₁, B₀, B₁)` on `|ψ_θ⟩` achieves `b_1 = √10`. -/
theorem psi_test_literal_tan_theta_counterexample :
    let α : ℝ := 1
    let θ : ℝ := Real.arctan (Real.sqrt ((4 - α ^ 2) / (2 * α ^ 2)))
    0 < α ∧ α < 2 ∧ 0 < θ ∧ θ < Real.pi / 2 ∧
      Real.tan θ = Real.sqrt ((4 - α ^ 2) / (2 * α ^ 2)) ∧
      ∀ (A₀ A₁ B₀ B₁ : Matrix Bool Bool ℂ),
        IsReflection A₀ → IsReflection A₁ → IsReflection B₀ → IsReflection B₁ →
        (star (psiTheta θ).ofLp ⬝ᵥ
          (applyOp (tiltedCHSHOp α A₀ A₁ B₀ B₁) (psiTheta θ)).ofLp).re < tiltedCHSHBound α := by
  intro α θ
  have htan : Real.tan θ = Real.sqrt ((4 - α ^ 2) / (2 * α ^ 2)) := Real.tan_arctan _
  have hθ_pos : 0 < θ := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (Real.sqrt_pos.mpr (by norm_num [α]))
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  refine ⟨by norm_num [α], by norm_num [α], hθ_pos, hθ_lt, htan, ?_⟩
  intro A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
  have hle := tiltedCHSH_le_bound α (norm_psiTheta θ) hA₀ hA₁ hB₀ hB₁
  refine lt_of_le_of_ne hle ?_
  intro heq
  -- From equality in the 2-square SOS, both (b_1 I - B_1)|ψ_θ⟩ = 0 and K|ψ_θ⟩ = 0!
  have hsos := tiltedCHSH_sos_expectation α (norm_psiTheta θ) hA₀ hA₁ hB₀ hB₁
  dsimp only at hsos
  rw [heq, sub_self] at hsos
  have hb_pos : 0 < tiltedCHSHBound α := tiltedCHSHBound_pos α
  have hsum0 : ‖applyOp ((tiltedCHSHBound α : ℂ) • 1 - tiltedCHSHOp α A₀ A₁ B₀ B₁)
        (psiTheta θ)‖ ^ 2 +
      ‖applyOp (((2 * α : ℝ) : ℂ) • 1 -
        tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ))) (psiTheta θ)‖ ^ 2 = 0 := by
    have hinv_ne : (2 * tiltedCHSHBound α)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp hsos.symm).resolve_left hinv_ne
  have hB_eig : applyOp (tiltedCHSHOp α A₀ A₁ B₀ B₁) (psiTheta θ) =
      (tiltedCHSHBound α : ℂ) • psiTheta θ := by
    have h0 : ‖applyOp ((tiltedCHSHBound α : ℂ) • 1 - tiltedCHSHOp α A₀ A₁ B₀ B₁)
        (psiTheta θ)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖applyOp ((tiltedCHSHBound α : ℂ) • 1 - tiltedCHSHOp α A₀ A₁ B₀ B₁)
          (psiTheta θ)‖,
        sq_nonneg ‖applyOp (((2 * α : ℝ) : ℂ) • 1 -
          tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ))) (psiTheta θ)‖]
    have hsub : applyOp ((tiltedCHSHBound α : ℂ) • 1 - tiltedCHSHOp α A₀ A₁ B₀ B₁)
        (psiTheta θ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [applyOp_sub, applyOp_smul, applyOp_one, sub_eq_zero] at hsub
    exact hsub.symm
  have hK_zero : applyOp (tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ)))
      (psiTheta θ) = ((2 * α : ℝ) : ℂ) • psiTheta θ := by
    have h0 : ‖applyOp (((2 * α : ℝ) : ℂ) • 1 -
        tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ))) (psiTheta θ)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖applyOp ((tiltedCHSHBound α : ℂ) • 1 - tiltedCHSHOp α A₀ A₁ B₀ B₁)
          (psiTheta θ)‖,
        sq_nonneg ‖applyOp (((2 * α : ℝ) : ℂ) • 1 -
          tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ))) (psiTheta θ)‖]
    have hsub : applyOp (((2 * α : ℝ) : ℂ) • 1 -
        tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ))) (psiTheta θ) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [applyOp_sub, applyOp_smul, applyOp_one, sub_eq_zero] at hsub
    exact hsub.symm
  -- Take inner product with ⟨ψ_θ| to get ⟨ψ_θ | A₀ ⊗ 1 | ψ_θ⟩ = 2 α / b_α = 2 / √10!
  have hA0_exp : (star (psiTheta θ).ofLp ⬝ᵥ
      (applyOp (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp).re = 2 / Real.sqrt 10 := by
    have hB_herm := tiltedCHSHOp_isHermitian α hA₀ hA₁ hB₀ hB₁
    have hself : star (psiTheta θ).ofLp ⬝ᵥ (psiTheta θ).ofLp = 1 := by
      have h := inner_eq_star_dotProduct (psiTheta θ) (psiTheta θ)
      rw [inner_self_eq_norm_sq_to_K, norm_psiTheta] at h; simpa using h.symm
    have hvec (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (v : EuclideanSpace ℂ (Bool × Bool)) :
        (applyOp M v).ofLp = M *ᵥ v.ofLp := by ext p; exact applyOp_apply M v p
    have hdot : (tiltedCHSHBound α : ℂ) * (star (psiTheta θ).ofLp ⬝ᵥ
          (applyOp (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp) = ((2 * α : ℝ) : ℂ) := by
      calc (tiltedCHSHBound α : ℂ) * (star (psiTheta θ).ofLp ⬝ᵥ
              (applyOp (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp)
          = star ((tiltedCHSHBound α : ℂ) • (psiTheta θ)).ofLp ⬝ᵥ
              (applyOp (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp := by
            simp
        _ = star (applyOp (tiltedCHSHOp α A₀ A₁ B₀ B₁) (psiTheta θ)).ofLp ⬝ᵥ
              (applyOp (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp := by rw [hB_eig]
        _ = star (psiTheta θ).ofLp ⬝ᵥ
              (applyOp (tiltedCHSHOp α A₀ A₁ B₀ B₁ * (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ)))
                (psiTheta θ)).ofLp := by
            rw [hvec, hvec, hvec, ← mulVec_mulVec, Matrix.star_mulVec, hB_herm.eq,
              ← dotProduct_mulVec]
        _ = ((2 * α : ℝ) : ℂ) := by
            rw [hK_zero, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, hself, mul_one]
    have hre := congrArg Complex.re hdot
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hb10 : tiltedCHSHBound α = Real.sqrt 10 := by
      rw [tiltedCHSHBound]; norm_num [α]
    rw [hb10] at hre
    have h10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h21 : (2 * α : ℝ) = 2 := by norm_num [α]
    rw [h21] at hre
    exact eq_div_of_mul_eq h10 (by linarith)
  -- Yet on |ψ_θ⟩ with cos² θ = 2/5, sin² θ = 3/5, ANY 1-qubit reflection A₀ has expectation
  -- either ±1 (if A₀ = ±1) or in [-1/5, 1/5] (if tr(A₀) = 0), NEVER 2 / √10!
  have hcos2 : Real.cos θ ^ 2 = 2 / 5 := by
    have h1 : 1 + Real.tan θ ^ 2 = 5 / 2 := by
      rw [htan, Real.sq_sqrt (by norm_num [α])]; norm_num [α]
    have hsec : (Real.cos θ)⁻¹ ^ 2 = 1 + Real.tan θ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, inv_pow]
      have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).ne'
      field_simp [hc]; linarith [Real.sin_sq_add_cos_sq θ]
    rw [inv_pow] at hsec
    have hc2 : Real.cos θ ^ 2 ≠ 0 := by
      have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).ne'
      exact pow_ne_zero 2 hc
    have : (Real.cos θ ^ 2)⁻¹ = 5 / 2 := by linarith
    have := congrArg Inv.inv this
    simpa using this
  have hsin2 : Real.sin θ ^ 2 = 3 / 5 := by linarith [Real.sin_sq_add_cos_sq θ]
  -- Compute ⟨ψ_θ | A₀ ⊗ 1 | ψ_θ⟩ = (2/5) (A₀ 0 0).re + (3/5) (A₀ 1 1).re
  have hformula : (star (psiTheta θ).ofLp ⬝ᵥ
      (applyOp (A₀ ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp).re =
      (2 / 5 : ℝ) * (A₀ false false).re + (3 / 5 : ℝ) * (A₀ true true).re := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Pi.star_apply, applyOp_apply, mulVec, dotProduct,
      Fintype.sum_prod_type, kroneckerMap_apply, psiTheta_apply, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero,
      zero_add, Complex.star_def, map_zero, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linear_combination (A₀ false false).re * hcos2 + (A₀ true true).re * hsin2
  -- For any 2x2 reflection A₀: (A₀ 0 0).re^2 + |A₀ 0 1|^2 = 1 and (A₀ 1 1).re^2 + |A₀ 0 1|^2 = 1
  -- and ((A₀ 0 0) + (A₀ 1 1)) * (A₀ 0 1) = 0!
  have h00_im : (A₀ false false).im = 0 := by
    have h := congrFun (congrFun hA₀.conjTranspose_eq false) false
    simp only [conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at h
    linarith [h.2]
  have h11_im : (A₀ true true).im = 0 := by
    have h := congrFun (congrFun hA₀.conjTranspose_eq true) true
    simp only [conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at h
    linarith [h.2]
  have h10 : A₀ true false = star (A₀ false true) := by
    have h := congrFun (congrFun hA₀.conjTranspose_eq true) false
    simpa [conjTranspose_apply] using h.symm
  have hsq00 : (A₀ false false).re ^ 2 + ‖A₀ false true‖ ^ 2 = 1 := by
    have h := congrFun (congrFun hA₀.mul_self false) false
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_eq, h10] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      h00_im, Complex.one_re, Complex.normSq_apply, Complex.sq_norm] at hre ⊢
    nlinarith
  have hsq11 : (A₀ true true).re ^ 2 + ‖A₀ false true‖ ^ 2 = 1 := by
    have h := congrFun (congrFun hA₀.mul_self true) true
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_eq, h10] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      h11_im, Complex.one_re] at hre
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hsq01 : (A₀ false false + A₀ true true) * A₀ false true = 0 := by
    have h := congrFun (congrFun hA₀.mul_self false) true
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_ne Bool.false_ne_true] at h
    linear_combination h
  have h2_sqrt10_sq : (2 / Real.sqrt 10) ^ 2 = 2 / 5 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  by_cases hoff : A₀ false true = 0
  · -- Diagonal reflection: A₀ 0 0 ∈ {±1}, A₀ 1 1 ∈ {±1}, so expectation ∈ {±1, ±1/5}!
    rw [hoff, norm_zero, zero_pow two_ne_zero, add_zero] at hsq00 hsq11
    have ha : (A₀ false false).re = 1 ∨ (A₀ false false).re = -1 := sq_eq_one_iff.mp hsq00
    have hb : (A₀ true true).re = 1 ∨ (A₀ true true).re = -1 := sq_eq_one_iff.mp hsq11
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      · rw [hA0_exp, ha, hb] at hformula
        have hsq_eq := congrArg (fun x : ℝ => x ^ 2) hformula
        rw [h2_sqrt10_sq] at hsq_eq; norm_num at hsq_eq
  · -- Off-diagonal nonzero: A₀ 0 0 + A₀ 1 1 = 0, so |expectation| = |(A₀ 0 0).re| / 5 ≤ 1/5!
    have htr0 : (A₀ false false).re + (A₀ true true).re = 0 := by
      have hc := (mul_eq_zero.mp hsq01).resolve_right hoff
      simpa [Complex.add_re] using congrArg Complex.re hc
    have hbound :
        |(2 / 5 : ℝ) * (A₀ false false).re + (3 / 5 : ℝ) * (A₀ true true).re| ≤ 1 / 5 := by
      have heq1 : (2 / 5 : ℝ) * (A₀ false false).re + (3 / 5 : ℝ) * (A₀ true true).re =
          -(1 / 5 : ℝ) * (A₀ false false).re := by linarith
      rw [heq1, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      have hle1 : |(A₀ false false).re| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        exact le_trans (le_add_of_nonneg_right (sq_nonneg ‖A₀ false true‖)) hsq00.le
      linarith
    rw [hA0_exp] at hformula
    rw [← hformula, abs_of_nonneg (by positivity)] at hbound
    have hsq_le : (2 / Real.sqrt 10) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbound 2
    rw [h2_sqrt10_sq] at hsq_le
    norm_num at hsq_le

/-- **Counterexample to literal Theorem A.5 L825 (swapped `X_A = A_0, Z_A = A_1`)**:
At `α = 1`, `θ = tiltedAngle 1`, on the exact optimal strategy achieving `b_1` (`ε = 0`) with
`A₀ = σ^z, A₁ = σ^x`, taking literal `Z_A = A₁ = σ^x` gives
`‖(Z_A ⊗ 1 - 1 ⊗ Z_B) |ψ_θ⟩‖ > 0` for EVERY one-qubit reflection `Z_B`. -/
theorem psi_test_literal_swapped_XZ_counterexample :
    let α : ℝ := 1
    let θ : ℝ := tiltedAngle α
    ∃ (B₀ B₁ : Matrix Bool Bool ℂ),
      IsReflection B₀ ∧ IsReflection B₁ ∧
      (star (psiTheta θ).ofLp ⬝ᵥ
        (applyOp (tiltedCHSHOp α pauliZ pauliX B₀ B₁) (psiTheta θ)).ofLp).re =
        tiltedCHSHBound α ∧
      ∀ (Z_B : Matrix Bool Bool ℂ), IsReflection Z_B →
        0 < ‖applyOp (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ) - 1 ⊗ₖ Z_B) (psiTheta θ)‖ := by
  intro α θ
  obtain ⟨B₀, B₁, hB₀, hB₁, hach⟩ := tiltedCHSH_achievable (α := 1) (by norm_num) (by norm_num)
  refine ⟨B₀, B₁, hB₀, hB₁, hach, ?_⟩
  intro Z_B hZB
  have hsq : ‖applyOp (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ) - 1 ⊗ₖ Z_B) (psiTheta θ)‖ ^ 2 =
      2 - 2 * (star (psiTheta θ).ofLp ⬝ᵥ (applyOp (pauliX ⊗ₖ Z_B) (psiTheta θ)).ofLp).re := by
    have hmul : (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ) - 1 ⊗ₖ Z_B)ᴴ *
        (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ) - 1 ⊗ₖ Z_B) =
        (2 : ℂ) • (1 - pauliX ⊗ₖ Z_B) := by
      rw [conjTranspose_sub, conjTranspose_kronecker, conjTranspose_kronecker,
        pauliX_isReflection.conjTranspose_eq, conjTranspose_one, hZB.conjTranspose_eq]
      simp only [sub_mul, mul_sub, ← mul_kronecker_mul, pauliX_isReflection.mul_self,
        hZB.mul_self, Matrix.one_mul, Matrix.mul_one, one_kronecker_one]
      ext p q; simp; ring
    have hself : star (psiTheta θ).ofLp ⬝ᵥ (psiTheta θ).ofLp = 1 := by
      have h := inner_eq_star_dotProduct (psiTheta θ) (psiTheta θ)
      rw [inner_self_eq_norm_sq_to_K, norm_psiTheta] at h; simpa using h.symm
    have hvec : (applyOp (pauliX ⊗ₖ Z_B) (psiTheta θ)).ofLp =
        (pauliX ⊗ₖ Z_B) *ᵥ (psiTheta θ).ofLp := by ext p; exact applyOp_apply _ _ p
    rw [norm_applyOp_sq_eq, hmul, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
      one_mulVec, dotProduct_sub, hself, ← hvec]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.one_re,
      zero_mul, sub_zero]
    ring
  -- Compute ⟨ψ_θ | σ^x ⊗ Z_B | ψ_θ⟩.re = sin(2θ) * (Z_B false true).re
  have hexp : (star (psiTheta θ).ofLp ⬝ᵥ (applyOp (pauliX ⊗ₖ Z_B) (psiTheta θ)).ofLp).re =
      Real.sin (2 * θ) * (Z_B false true).re := by
    have h10 : Z_B true false = star (Z_B false true) := by
      have h := congrFun (congrFun hZB.conjTranspose_eq true) false
      simpa [conjTranspose_apply] using h.symm
    rw [Real.sin_two_mul, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Pi.star_apply, applyOp_apply, mulVec, dotProduct,
      Fintype.sum_prod_type, kroneckerMap_apply, psiTheta_apply, pauliX_apply, h10,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero,
      zero_mul, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, sub_zero, neg_zero]
    ring
  have hZB_re_le : (Z_B false true).re ≤ 1 := by
    have h := congrFun (congrFun hZB.mul_self false) false
    have h10 : Z_B true false = star (Z_B false true) := by
      have hh := congrFun (congrFun hZB.conjTranspose_eq true) false
      simpa [conjTranspose_apply] using hh.symm
    have h00_im : (Z_B false false).im = 0 := by
      have hh := congrFun (congrFun hZB.conjTranspose_eq false) false
      simp only [conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at hh
      linarith [hh.2]
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_eq, h10] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      h00_im, Complex.one_re] at hre
    nlinarith [sq_nonneg (Z_B false false).re, sq_nonneg (Z_B false true).im,
      sq_nonneg ((Z_B false true).re - 1)]
  have hsin2 : Real.sin (2 * θ) = Real.sqrt (3 / 5) := by
    have hp := (tiltedAngle_props (α := 1) (by norm_num) (by norm_num)).2.2.2.2.1
    dsimp only [θ, α]
    rw [hp]
    norm_num
  have hsin_lt : Real.sin (2 * θ) < 1 := by
    rw [hsin2, Real.sqrt_lt' zero_lt_one]; norm_num
  have hsin_pos : 0 < Real.sin (2 * θ) := by rw [hsin2]; positivity
  have hsq_pos :
      0 < ‖applyOp (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ) - 1 ⊗ₖ Z_B) (psiTheta θ)‖ ^ 2 := by
    rw [hsq, hexp]; nlinarith
  exact lt_of_le_of_ne (norm_nonneg _)
    (fun h0 => by rw [← h0, zero_pow two_ne_zero] at hsq_pos; linarith)

/-- **Counterexample to literal `X̂_D` at `main.tex:836`**:
With the literal minus sign and repeated `(1 - Z_D)` factor, `xHatLiteral (π/4) X Z = 0`, so on
the exact maximally entangled EPR state (`ε = 0`), `‖(X_A ⊗ 1 - 1 ⊗ xHatLiteral) |ψ⟩‖ = 1`. -/
theorem xHat_literal_counterexample :
    xHatLiteral (Real.pi / 4) pauliX pauliZ = 0 ∧
      ‖applyOp (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ) -
        1 ⊗ₖ xHatLiteral (Real.pi / 4) pauliX pauliZ) (psiTheta (Real.pi / 4))‖ = 1 := by
  have h0 : xHatLiteral (Real.pi / 4) pauliX pauliZ = 0 := by
    rw [xHatLiteral, Real.sin_pi_div_four, Real.cos_pi_div_four, sub_self]
  refine ⟨h0, ?_⟩
  rw [h0, kronecker_zero, sub_zero,
    norm_applyOp_reflection (pauliX_isReflection.kronecker IsReflection.one), norm_psiTheta]

/-! ### Repaired Appendix A.2 `X̂_D` swap and approximate anti-commutation (Eq. A.8–A.9) -/

/-- Operator norm bound for repaired `xHat θ X Z` (L839: `O(tan θ + tan⁻¹ θ)`). -/
theorem norm_applyOp_xHat_le {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {θ : ℝ} (hsin : 0 < Real.sin θ) (hcos : 0 < Real.cos θ)
    {X Z : Matrix ιA ιA ℂ} (hX : IsReflection X) (hZ : IsReflection Z)
    (v : EuclideanSpace ℂ (ιA × ιB)) :
    ‖applyOp (xHat θ X Z ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ ≤
      (Real.cos θ / Real.sin θ + Real.sin θ / Real.cos θ) * ‖v‖ := by
  rw [xHat, add_kronecker, smul_kronecker, smul_kronecker, applyOp_add, applyOp_smul, applyOp_smul]
  have h1 : ‖applyOp ((X * (1 - Z)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ ≤ 2 * ‖v‖ := by
    rw [show (X * (1 - Z)) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
        (X ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ((1 - Z) ⊗ₖ (1 : Matrix ιB ιB ℂ)) by
        rw [← mul_kronecker_mul, Matrix.mul_one], applyOp_mul,
      norm_applyOp_reflection (hX.kronecker IsReflection.one), sub_kronecker, one_kronecker_one,
      applyOp_sub, applyOp_one]
    calc ‖v - applyOp (Z ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖
        ≤ ‖v‖ + ‖applyOp (Z ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ := norm_sub_le _ _
      _ = 2 * ‖v‖ := by rw [norm_applyOp_reflection (hZ.kronecker IsReflection.one)]; ring
  have h2 : ‖applyOp ((X * (1 + Z)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ ≤ 2 * ‖v‖ := by
    rw [show (X * (1 + Z)) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
        (X ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ((1 + Z) ⊗ₖ (1 : Matrix ιB ιB ℂ)) by
        rw [← mul_kronecker_mul, Matrix.mul_one], applyOp_mul,
      norm_applyOp_reflection (hX.kronecker IsReflection.one), add_kronecker, one_kronecker_one,
      applyOp_add, applyOp_one]
    calc ‖v + applyOp (Z ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖
        ≤ ‖v‖ + ‖applyOp (Z ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ := norm_add_le _ _
      _ = 2 * ‖v‖ := by rw [norm_applyOp_reflection (hZ.kronecker IsReflection.one)]; ring
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have hc1 : Real.cos θ / (2 * Real.sin θ) * (2 * ‖v‖) = (Real.cos θ / Real.sin θ) * ‖v‖ := by
    field_simp [hsin.ne']
  have hc2 : Real.sin θ / (2 * Real.cos θ) * (2 * ‖v‖) = (Real.sin θ / Real.cos θ) * ‖v‖ := by
    field_simp [hcos.ne']
  have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt (show 0 < Real.cos θ / (2 * Real.sin θ) by
    positivity))
  have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt (show 0 < Real.sin θ / (2 * Real.cos θ) by
    positivity))
  linarith

/-- **Repaired Appendix A.2 Eq. (A.8)–(A.9)** (`main.tex:834–847`):
From Eq. `(eq:s-z-close)` and Eq. `(eq:s-x-close-1)` with bound `δ`, the repaired operators
`X̂_A = xHat θ X_A Z_A` and `X̂_B = xHat θ X_B Z_B` satisfy:
1. Eq. (A.8): `‖(X_A ⊗ 1 - 1 ⊗ X̂_B) |ψ⟩‖ ≤ ((sin θ)⁻¹ + (cos θ)⁻¹) δ` and
   `‖(1 ⊗ X_B - X̂_A ⊗ 1) |ψ⟩‖ ≤ ((sin θ)⁻¹ + (cos θ)⁻¹) δ`;
2. Eq. (A.9): `‖({X_A, Z_A} ⊗ 1) |ψ⟩‖ ≤ 2 ((sin θ)⁻¹ + (cos θ)⁻¹) δ` and
   `‖(1 ⊗ {X_B, Z_B}) |ψ⟩‖ ≤ 2 ((sin θ)⁻¹ + (cos θ)⁻¹) δ`. -/
theorem xHat_approx_swap_and_anticomm {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {θ : ℝ} (hsin : 0 < Real.sin θ) (hcos : 0 < Real.cos θ)
    {ψ : EuclideanSpace ℂ (ιA × ιB)}
    {X_A Z_A : Matrix ιA ιA ℂ} {X_B Z_B : Matrix ιB ιB ℂ}
    (hXA : IsReflection X_A) (hZA : IsReflection Z_A)
    (hXB : IsReflection X_B) (hZB : IsReflection Z_B)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ : ‖applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ‖ ≤ δ)
    (hX : ‖applyOp ((Real.sin θ : ℂ) • (X_A ⊗ₖ (1 + Z_B)) -
      (Real.cos θ : ℂ) • ((1 - Z_A) ⊗ₖ X_B)) ψ‖ ≤ δ) :
    ‖applyOp (X_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ xHat θ X_B Z_B) ψ‖ ≤
      ((Real.sin θ)⁻¹ + (Real.cos θ)⁻¹) * δ ∧
    ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B - xHat θ X_A Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤
      ((Real.sin θ)⁻¹ + (Real.cos θ)⁻¹) * δ ∧
    ‖applyOp (anticommutator X_A Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤
      2 * ((Real.sin θ)⁻¹ + (Real.cos θ)⁻¹) * δ ∧
    ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ anticommutator X_B Z_B) ψ‖ ≤
      2 * ((Real.sin θ)⁻¹ + (Real.cos θ)⁻¹) * δ := by
  have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  -- Conjugated Eq. (eq:s-x-close-1) by X_A ⊗ X_B:
  -- ‖(sin θ (1 ⊗ X_B(1 + Z_B)) - cos θ (X_A(1 - Z_A) ⊗ 1)) ψ‖ ≤ δ
  have hX_conj : ‖applyOp ((Real.sin θ : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (X_B * (1 + Z_B))) -
      (Real.cos θ : ℂ) • ((X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ))) ψ‖ ≤ δ := by
    have heq : (Real.sin θ : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (X_B * (1 + Z_B))) -
        (Real.cos θ : ℂ) • ((X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) =
        (X_A ⊗ₖ X_B) * ((Real.sin θ : ℂ) • (X_A ⊗ₖ (1 + Z_B)) -
          (Real.cos θ : ℂ) • ((1 - Z_A) ⊗ₖ X_B)) := by
      simp only [Matrix.mul_sub, Matrix.mul_smul, ← mul_kronecker_mul, hXA.mul_self, hXB.mul_self]
    rw [heq, applyOp_mul, norm_applyOp_reflection (hXA.kronecker hXB)]
    exact hX
  -- Helper: ‖((1 - Z_A) ⊗ (1 + Z_B)) ψ‖ ≤ 2 δ
  have h1mA_1pB : ‖applyOp ((1 - Z_A) ⊗ₖ (1 + Z_B)) ψ‖ ≤ 2 * δ := by
    have heq : (1 - Z_A) ⊗ₖ (1 + Z_B) = -(((1 - Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *
        (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B)) := by
      simp only [Matrix.mul_sub, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, sub_mul,
        hZA.mul_self, kronecker_add, sub_kronecker, one_kronecker_one]
      abel
    rw [heq, applyOp_neg, norm_neg, applyOp_mul, sub_kronecker, one_kronecker_one, applyOp_sub,
      applyOp_one]
    calc ‖applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ -
            applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ))
              (applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ)‖
        ≤ ‖applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ‖ +
            ‖applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ))
              (applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * δ := by
          rw [norm_applyOp_reflection (hZA.kronecker IsReflection.one)]; linarith
  -- Part 1: Eq. (A.8) for Alice X_A vs Bob X̂_B
  have hA8_A : ‖applyOp (X_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ xHat θ X_B Z_B) ψ‖ ≤
      ((Real.sin θ)⁻¹ + (Real.cos θ)⁻¹) * δ := by
    have hsplit : X_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ xHat θ X_B Z_B =
        (((2 * Real.sin θ)⁻¹ : ℝ) : ℂ) •
          ((Real.sin θ : ℂ) • (X_A ⊗ₖ (1 + Z_B)) - (Real.cos θ : ℂ) • ((1 - Z_A) ⊗ₖ X_B)) -
        ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) •
          (((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B) *
            (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B)) -
        (((2 * Real.cos θ)⁻¹ : ℝ) : ℂ) •
          ((Real.sin θ : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (X_B * (1 + Z_B))) -
            (Real.cos θ : ℂ) • ((X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ))) +
        ((2 : ℂ)⁻¹) • ((X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) *
          (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B)) := by
      dsimp only [xHat]
      simp only [kronecker_add, kronecker_sub, kronecker_smul, sub_kronecker, smul_sub, smul_add,
        smul_smul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, mul_sub, mul_add]
      have hs1 : (((2 * Real.sin θ)⁻¹ : ℝ) : ℂ) * (Real.sin θ : ℂ) = (2 : ℂ)⁻¹ := by
        norm_cast; field_simp [hsin.ne']; norm_num
      have hs2 : (((2 * Real.sin θ)⁻¹ : ℝ) : ℂ) * (Real.cos θ : ℂ) =
          ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) := by
        norm_cast; field_simp [hsin.ne']
      have hc1 : (((2 * Real.cos θ)⁻¹ : ℝ) : ℂ) * (Real.sin θ : ℂ) =
          ((Real.sin θ / (2 * Real.cos θ) : ℝ) : ℂ) := by
        norm_cast; field_simp [hcos.ne']
      have hc2 : (((2 * Real.cos θ)⁻¹ : ℝ) : ℂ) * (Real.cos θ : ℂ) = (2 : ℂ)⁻¹ := by
        norm_cast; field_simp [hcos.ne']; norm_num
      have hhalf : (2 : ℂ)⁻¹ • (X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) +
          (2 : ℂ)⁻¹ • (X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) = X_A ⊗ₖ (1 : Matrix ιB ιB ℂ) := by
        rw [← add_smul]; norm_num
      rw [hs1, hs2, hc1, hc2]
      conv_lhs => rw [← hhalf]
      abel
    rw [hsplit, applyOp_add, applyOp_sub, applyOp_sub, applyOp_smul, applyOp_smul, applyOp_smul,
      applyOp_smul, applyOp_mul, applyOp_mul]
    refine le_trans (le_trans (norm_add_le _ _)
      (add_le_add (le_trans (norm_sub_le _ _) (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) ?_
    simp only [norm_smul, norm_applyOp_reflection (IsReflection.one.kronecker hXB),
      norm_applyOp_reflection (hXA.kronecker IsReflection.one), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (show 0 < (2 * Real.sin θ)⁻¹ by positivity),
      abs_of_pos (show 0 < Real.cos θ / (2 * Real.sin θ) by positivity),
      abs_of_pos (show 0 < (2 * Real.cos θ)⁻¹ by positivity),
      show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
    have h1 : (2 * Real.sin θ)⁻¹ + Real.cos θ / (2 * Real.sin θ) ≤ (Real.sin θ)⁻¹ := by
      have : (2 * Real.sin θ)⁻¹ + Real.cos θ / (2 * Real.sin θ) =
          (1 + Real.cos θ) / (2 * Real.sin θ) := by ring
      rw [this, div_le_iff₀ (by positivity)]
      have : (Real.sin θ)⁻¹ * (2 * Real.sin θ) = 2 := by field_simp [hsin.ne']
      linarith
    have h2 : (2 * Real.cos θ)⁻¹ + (2 : ℝ)⁻¹ ≤ (Real.cos θ)⁻¹ := by
      have : (2 * Real.cos θ)⁻¹ + (2 : ℝ)⁻¹ = (1 + Real.cos θ) / (2 * Real.cos θ) := by
        field_simp [hcos.ne']
      rw [this, div_le_iff₀ (by positivity)]
      have : (Real.cos θ)⁻¹ * (2 * Real.cos θ) = 2 := by field_simp [hcos.ne']
      linarith
    nlinarith [hX, hZ, hX_conj, show 0 < (2 * Real.sin θ)⁻¹ by positivity,
      show 0 < Real.cos θ / (2 * Real.sin θ) by positivity,
      show 0 < (2 * Real.cos θ)⁻¹ by positivity]
  -- Part 2: Eq. (A.8) for Bob X_B vs Alice X̂_A
  have hA8_B : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B - xHat θ X_A Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤
      ((Real.sin θ)⁻¹ + (Real.cos θ)⁻¹) * δ := by
    have hsplit : (1 : Matrix ιA ιA ℂ) ⊗ₖ X_B - xHat θ X_A Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) =
        (((2 * Real.sin θ)⁻¹ : ℝ) : ℂ) •
          ((Real.sin θ : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (X_B * (1 + Z_B))) -
            (Real.cos θ : ℂ) • ((X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ))) +
        ((2 : ℂ)⁻¹) • (((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B) *
          (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B)) -
        (((2 * Real.cos θ)⁻¹ : ℝ) : ℂ) •
          ((Real.sin θ : ℂ) • (X_A ⊗ₖ (1 + Z_B)) - (Real.cos θ : ℂ) • ((1 - Z_A) ⊗ₖ X_B)) -
        ((Real.sin θ / (2 * Real.cos θ) : ℝ) : ℂ) •
          ((X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) *
            (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B)) := by
      dsimp only [xHat]
      simp only [add_kronecker, sub_kronecker, smul_kronecker, kronecker_add, smul_sub, smul_add,
        smul_smul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, mul_sub, mul_add]
      have hs1 : (((2 * Real.sin θ)⁻¹ : ℝ) : ℂ) * (Real.sin θ : ℂ) = (2 : ℂ)⁻¹ := by
        norm_cast; field_simp [hsin.ne']; norm_num
      have hs2 : (((2 * Real.sin θ)⁻¹ : ℝ) : ℂ) * (Real.cos θ : ℂ) =
          ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) := by
        norm_cast; field_simp [hsin.ne']
      have hc1 : (((2 * Real.cos θ)⁻¹ : ℝ) : ℂ) * (Real.sin θ : ℂ) =
          ((Real.sin θ / (2 * Real.cos θ) : ℝ) : ℂ) := by
        norm_cast; field_simp [hcos.ne']
      have hc2 : (((2 * Real.cos θ)⁻¹ : ℝ) : ℂ) * (Real.cos θ : ℂ) = (2 : ℂ)⁻¹ := by
        norm_cast; field_simp [hcos.ne']; norm_num
      have hhalf : (2 : ℂ)⁻¹ • ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B) +
          (2 : ℂ)⁻¹ • ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B) = (1 : Matrix ιA ιA ℂ) ⊗ₖ X_B := by
        rw [← add_smul]; norm_num
      rw [hs1, hs2, hc1, hc2]
      conv_lhs => rw [← hhalf]
      abel
    rw [hsplit, applyOp_sub, applyOp_sub, applyOp_add, applyOp_smul, applyOp_smul, applyOp_smul,
      applyOp_smul, applyOp_mul, applyOp_mul]
    refine le_trans (le_trans (norm_sub_le _ _)
      (add_le_add (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) ?_
    simp only [norm_smul, norm_applyOp_reflection (IsReflection.one.kronecker hXB),
      norm_applyOp_reflection (hXA.kronecker IsReflection.one), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (show 0 < (2 * Real.sin θ)⁻¹ by positivity),
      abs_of_pos (show 0 < Real.sin θ / (2 * Real.cos θ) by positivity),
      abs_of_pos (show 0 < (2 * Real.cos θ)⁻¹ by positivity),
      show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
    have h1 : (2 * Real.sin θ)⁻¹ + (2 : ℝ)⁻¹ ≤ (Real.sin θ)⁻¹ := by
      have : (2 * Real.sin θ)⁻¹ + (2 : ℝ)⁻¹ = (1 + Real.sin θ) / (2 * Real.sin θ) := by
        field_simp [hsin.ne']
      rw [this, div_le_iff₀ (by positivity)]
      have : (Real.sin θ)⁻¹ * (2 * Real.sin θ) = 2 := by field_simp [hsin.ne']
      linarith
    have h2 : (2 * Real.cos θ)⁻¹ + Real.sin θ / (2 * Real.cos θ) ≤ (Real.cos θ)⁻¹ := by
      have : (2 * Real.cos θ)⁻¹ + Real.sin θ / (2 * Real.cos θ) =
          (1 + Real.sin θ) / (2 * Real.cos θ) := by ring
      rw [this, div_le_iff₀ (by positivity)]
      have : (Real.cos θ)⁻¹ * (2 * Real.cos θ) = 2 := by field_simp [hcos.ne']
      linarith
    nlinarith [hX, hZ, hX_conj, show 0 < (2 * Real.sin θ)⁻¹ by positivity,
      show 0 < Real.sin θ / (2 * Real.cos θ) by positivity,
      show 0 < (2 * Real.cos θ)⁻¹ by positivity]
  -- Part 3 & 4: Eq. (A.9) via 2 {X, Z} = (1 + Z) X (1 + Z) - (1 - Z) X (1 - Z)!
  have h1pA_op (v : EuclideanSpace ℂ (ιA × ιB)) :
      ‖applyOp ((1 + Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ ≤ 2 * ‖v‖ := by
    rw [add_kronecker, one_kronecker_one, applyOp_add, applyOp_one]
    calc ‖v + applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖
        ≤ ‖v‖ + ‖applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ := norm_add_le _ _
      _ = 2 * ‖v‖ := by rw [norm_applyOp_reflection (hZA.kronecker IsReflection.one)]; ring
  have h1mA_op (v : EuclideanSpace ℂ (ιA × ιB)) :
      ‖applyOp ((1 - Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ ≤ 2 * ‖v‖ := by
    rw [sub_kronecker, one_kronecker_one, applyOp_sub, applyOp_one]
    calc ‖v - applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖
        ≤ ‖v‖ + ‖applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) v‖ := norm_sub_le _ _
      _ = 2 * ‖v‖ := by rw [norm_applyOp_reflection (hZA.kronecker IsReflection.one)]; ring
  have h1pB_op (v : EuclideanSpace ℂ (ιA × ιB)) :
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 + Z_B)) v‖ ≤ 2 * ‖v‖ := by
    rw [kronecker_add, one_kronecker_one, applyOp_add, applyOp_one]
    calc ‖v + applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) v‖
        ≤ ‖v‖ + ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) v‖ := norm_add_le _ _
      _ = 2 * ‖v‖ := by rw [norm_applyOp_reflection (IsReflection.one.kronecker hZB)]; ring
  have h1mB_op (v : EuclideanSpace ℂ (ιA × ιB)) :
      ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 - Z_B)) v‖ ≤ 2 * ‖v‖ := by
    rw [kronecker_sub, one_kronecker_one, applyOp_sub, applyOp_one]
    calc ‖v - applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) v‖
        ≤ ‖v‖ + ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) v‖ := norm_sub_le _ _
      _ = 2 * ‖v‖ := by rw [norm_applyOp_reflection (IsReflection.one.kronecker hZB)]; ring
  have hA_pp : ‖applyOp (((1 + Z_A) * X_A * (1 + Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤
      4 * (Real.sin θ)⁻¹ * δ := by
    have hid : (Real.sin θ : ℂ) • (((1 + Z_A) * X_A * (1 + Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) =
        ((1 + Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *
          ((Real.sin θ : ℂ) • (X_A ⊗ₖ (1 + Z_B)) - (Real.cos θ : ℂ) • ((1 - Z_A) ⊗ₖ X_B)) +
        (Real.sin θ : ℂ) • ((((1 + Z_A) * X_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *
          (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B)) := by
      have hkill : (1 + Z_A) * (1 - Z_A) = 0 := by
        simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hZA.mul_self]; abel
      simp only [Matrix.mul_sub, Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, hkill, zero_kronecker, smul_zero, sub_zero]
      simp only [mul_add, Matrix.mul_one, add_kronecker, kronecker_add, smul_add, smul_sub]
      abel
    have hnorm : Real.sin θ * ‖applyOp (((1 + Z_A) * X_A * (1 + Z_A)) ⊗ₖ
        (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ 4 * δ := by
      rw [← abs_of_pos hsin, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul, ← applyOp_smul,
        hid, applyOp_add, applyOp_mul, applyOp_smul, applyOp_mul]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin,
        show ((1 + Z_A) * X_A) ⊗ₖ (1 : Matrix ιB ιB ℂ) =
          ((1 + Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) * (X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) by
          rw [← mul_kronecker_mul, Matrix.mul_one], applyOp_mul]
      have h1 := le_trans (h1pA_op _) (mul_le_mul_of_nonneg_left hX zero_le_two)
      have h2 := h1pA_op (applyOp (X_A ⊗ₖ (1 : Matrix ιB ιB ℂ))
        (applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ))
      rw [norm_applyOp_reflection (hXA.kronecker IsReflection.one)] at h2
      nlinarith [hZ, hsin_le1]
    have := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hsin.le)
    rw [← mul_assoc, inv_mul_cancel₀ hsin.ne', one_mul] at this
    linarith
  have hA_mm : ‖applyOp (((1 - Z_A) * X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤
      4 * (Real.cos θ)⁻¹ * δ := by
    have hid : (Real.cos θ : ℂ) • (((1 - Z_A) * X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) =
        -(((1 - Z_A) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *
          ((Real.sin θ : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (X_B * (1 + Z_B))) -
            (Real.cos θ : ℂ) • ((X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)))) +
        (Real.sin θ : ℂ) • (((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B) * ((1 - Z_A) ⊗ₖ (1 + Z_B))) := by
      simp only [Matrix.mul_sub, Matrix.mul_smul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hnorm : Real.cos θ * ‖applyOp (((1 - Z_A) * X_A * (1 - Z_A)) ⊗ₖ
        (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ 4 * δ := by
      rw [← abs_of_pos hcos, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul, ← applyOp_smul,
        hid, applyOp_add, applyOp_neg, applyOp_mul, applyOp_smul, applyOp_mul]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin,
        norm_applyOp_reflection (IsReflection.one.kronecker hXB)]
      have h1 := le_trans (h1mA_op _) (mul_le_mul_of_nonneg_left hX_conj zero_le_two)
      nlinarith [h1mA_1pB, hsin_le1]
    have := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hcos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hcos.ne', one_mul] at this
    linarith
  have hB_mm : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 - Z_B) * X_B * (1 - Z_B))) ψ‖ ≤
      4 * (Real.cos θ)⁻¹ * δ := by
    have hid : (Real.cos θ : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 - Z_B) * X_B * (1 - Z_B))) =
        -(((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 - Z_B)) *
          ((Real.sin θ : ℂ) • (X_A ⊗ₖ (1 + Z_B)) - (Real.cos θ : ℂ) • ((1 - Z_A) ⊗ₖ X_B))) +
        (Real.cos θ : ℂ) • (((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 - Z_B) * X_B)) *
          (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B)) := by
      have hkill : (1 - Z_B) * (1 + Z_B) = 0 := by
        simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hZB.mul_self]; abel
      simp only [Matrix.mul_sub, Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, hkill, kronecker_zero, smul_zero, zero_sub, neg_neg]
      simp only [sub_kronecker, kronecker_sub, smul_sub]
      abel
    have hnorm : Real.cos θ * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ
        ((1 - Z_B) * X_B * (1 - Z_B))) ψ‖ ≤ 4 * δ := by
      rw [← abs_of_pos hcos, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul, ← applyOp_smul,
        hid, applyOp_add, applyOp_neg, applyOp_mul, applyOp_smul, applyOp_mul]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcos,
        show (1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 - Z_B) * X_B) =
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 - Z_B)) * ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B) by
          rw [← mul_kronecker_mul, Matrix.mul_one], applyOp_mul]
      have h1 := le_trans (h1mB_op _) (mul_le_mul_of_nonneg_left hX zero_le_two)
      have h2 := h1mB_op (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ X_B)
        (applyOp (Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ) - (1 : Matrix ιA ιA ℂ) ⊗ₖ Z_B) ψ))
      rw [norm_applyOp_reflection (IsReflection.one.kronecker hXB)] at h2
      nlinarith [hZ, hcos_le1]
    have := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hcos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hcos.ne', one_mul] at this
    linarith
  have hB_pp : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 + Z_B) * X_B * (1 + Z_B))) ψ‖ ≤
      4 * (Real.sin θ)⁻¹ * δ := by
    have hid : (Real.sin θ : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 + Z_B) * X_B * (1 + Z_B))) =
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ (1 + Z_B)) *
          ((Real.sin θ : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ (X_B * (1 + Z_B))) -
            (Real.cos θ : ℂ) • ((X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ))) +
        (Real.cos θ : ℂ) • ((X_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ((1 - Z_A) ⊗ₖ (1 + Z_B))) := by
      simp only [Matrix.mul_sub, Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hnorm : Real.sin θ * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ
        ((1 + Z_B) * X_B * (1 + Z_B))) ψ‖ ≤ 4 * δ := by
      rw [← abs_of_pos hsin, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul, ← applyOp_smul,
        hid, applyOp_add, applyOp_mul, applyOp_smul, applyOp_mul]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcos,
        norm_applyOp_reflection (hXA.kronecker IsReflection.one)]
      have h1 := le_trans (h1pB_op _) (mul_le_mul_of_nonneg_left hX_conj zero_le_two)
      nlinarith [h1mA_1pB, hcos_le1]
    have := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hsin.le)
    rw [← mul_assoc, inv_mul_cancel₀ hsin.ne', one_mul] at this
    linarith
  have hA9_A : ‖applyOp (anticommutator X_A Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤
      2 * ((Real.sin θ)⁻¹ + (Real.cos θ)⁻¹) * δ := by
    have h2 : (2 : ℝ) * ‖applyOp (anticommutator X_A Z_A ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ =
        ‖applyOp (((1 + Z_A) * X_A * (1 + Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ -
          applyOp (((1 - Z_A) * X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ := by
      rw [← applyOp_sub, ← sub_kronecker, ← anticommutator_eq_proj_diff X_A Z_A, smul_kronecker,
        applyOp_smul, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have htri := norm_sub_le
      (applyOp (((1 + Z_A) * X_A * (1 + Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ)
      (applyOp (((1 - Z_A) * X_A * (1 - Z_A)) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ)
    linarith
  have hA9_B : ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ anticommutator X_B Z_B) ψ‖ ≤
      2 * ((Real.sin θ)⁻¹ + (Real.cos θ)⁻¹) * δ := by
    have h2 : (2 : ℝ) * ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ anticommutator X_B Z_B) ψ‖ =
        ‖applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 + Z_B) * X_B * (1 + Z_B))) ψ -
          applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 - Z_B) * X_B * (1 - Z_B))) ψ‖ := by
      rw [← applyOp_sub, ← kronecker_sub, ← anticommutator_eq_proj_diff X_B Z_B, kronecker_smul,
        applyOp_smul, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have htri := norm_sub_le
      (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 + Z_B) * X_B * (1 + Z_B))) ψ)
      (applyOp ((1 : Matrix ιA ιA ℂ) ⊗ₖ ((1 - Z_B) * X_B * (1 - Z_B))) ψ)
    linarith
  exact ⟨hA8_A, hA8_B, hA9_A, hA9_B⟩

end Papers.arxiv_1610_00771
