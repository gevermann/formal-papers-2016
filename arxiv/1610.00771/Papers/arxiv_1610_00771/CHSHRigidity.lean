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

public import Papers.arxiv_1610_00771.EPRClaims
import CslibFrontier.Foundations.Quantum.Algebra.CHSHRigidity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Section 3.1: CHSH Game and Rigidity (Lemma 3.1)

Formalizes Section 3.1 of Chao–Reichardt–Sutherland–Vidick
(`arXiv:1610.00771`): the CHSH winning probability for reflection strategies, Tsirelson's
`cos²(π/8)` bound, optimal strategy verification, the polar-decomposition local basis construction
depending solely on `(R₀, R₁)`, and Lemma 3.1 (`\label{t:eprlemma}`, citing RUV12 Lemma 4.2),
proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1610_00771.chshCorrelation`, `Papers.arxiv_1610_00771.chshWinProb`:
  CHSH correlation and winning probability formula (L510).
* `Papers.arxiv_1610_00771.HasBalancedEigenspaces`: equal-dimension `±1` eigenspace condition
  (`R.trace = 0`).
* `Papers.arxiv_1610_00771.polarBasisAncilla`, `Papers.arxiv_1610_00771.polarBasisUnitary`:
  canonical local isomorphism `H ≃ ℂ² ⊗ Ĥ` depending solely on `(R₀, R₁)`.
* `Papers.arxiv_1610_00771.chshGMatrix`, `Papers.arxiv_1610_00771.chshHGMatrix`:
  the `2 × 2` rotation `G = exp(-i (π/8) σ^y)` and symmetric reflection `H G`.

## Main results

* `Papers.arxiv_1610_00771.chshWinProb_le_cos_sq_pi_div_eight`: Tsirelson upper bound
  `≤ cos²(π/8)`.
* `Papers.arxiv_1610_00771.chshWinProb_optimal`: optimal strategy achieves `cos²(π/8)`.
* `Papers.arxiv_1610_00771.epr_lemma`: **Lemma 3.1**.
* `Papers.arxiv_1610_00771.chsh_hadamard_stabilizer`: Hadamard-basis stabilizer bound
  used in Theorem 3.2.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Trigonometric identities at `π / 8` -/

theorem cos_sq_pi_div_eight : Real.cos (Real.pi / 8) ^ 2 = 1 / 2 + Real.sqrt 2 / 4 := by
  have h1 : Real.cos (2 * (Real.pi / 8)) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 :=
    Real.cos_two_mul (Real.pi / 8)
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h2, Real.cos_pi_div_four] at h1
  linarith

theorem sin_sq_pi_div_eight : Real.sin (Real.pi / 8) ^ 2 = 1 / 2 - Real.sqrt 2 / 4 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 8)
  rw [cos_sq_pi_div_eight] at h
  linarith

theorem two_mul_sin_mul_cos_pi_div_eight :
    2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 2 := by
  have h := Real.sin_two_mul (Real.pi / 8)
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h2, Real.sin_pi_div_four] at h
  linarith

/-! ### CHSH winning probability and Tsirelson bound -/

/-- CHSH correlation `⟨ψ | R₁₀ ⊗ R₂₀ + R₁₀ ⊗ R₂₁ + R₁₁ ⊗ R₂₀ - R₁₁ ⊗ R₂₁ | ψ⟩.re`. -/
noncomputable def chshCorrelation {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ψ : EuclideanSpace ℂ (ι₁ × ι₂))
    (R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ) (R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ) : ℝ :=
  (star ψ.ofLp ⬝ᵥ
    (applyOp (R₁₀ ⊗ₖ R₂₀ + R₁₀ ⊗ₖ R₂₁ + R₁₁ ⊗ₖ R₂₀ - R₁₁ ⊗ₖ R₂₁) ψ).ofLp).re

theorem chshCorrelation_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ψ : EuclideanSpace ℂ (ι₁ × ι₂)) (R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ) (R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ) :
    chshCorrelation ψ R₁₀ R₁₁ R₂₀ R₂₁ =
      (star ψ.ofLp ⬝ᵥ
        (applyOp (R₁₀ ⊗ₖ R₂₀ + R₁₀ ⊗ₖ R₂₁ + R₁₁ ⊗ₖ R₂₀ - R₁₁ ⊗ₖ R₂₁) ψ).ofLp).re := by rfl

/-- Winning probability of a reflection strategy in the CHSH game (Section 3.1, L510):
`1/2 + (1/8) ⟨ψ | R₁₀ ⊗ R₂₀ + R₁₀ ⊗ R₂₁ + R₁₁ ⊗ R₂₀ - R₁₁ ⊗ R₂₁ | ψ⟩`. -/
noncomputable def chshWinProb {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ψ : EuclideanSpace ℂ (ι₁ × ι₂))
    (R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ) (R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ) : ℝ :=
  1 / 2 + (1 / 8) * chshCorrelation ψ R₁₀ R₁₁ R₂₀ R₂₁

theorem chshWinProb_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ψ : EuclideanSpace ℂ (ι₁ × ι₂)) (R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ) (R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ) :
    chshWinProb ψ R₁₀ R₁₁ R₂₀ R₂₁ = 1 / 2 + (1 / 8) * chshCorrelation ψ R₁₀ R₁₁ R₂₀ R₂₁ := by rfl

private theorem chshCorrelation_eq_algState {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ψ : EuclideanSpace ℂ (ι₁ × ι₂)} (hψ : ‖ψ‖ = 1)
    (R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ) (R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ) :
    chshCorrelation ψ R₁₀ R₁₁ R₂₀ R₂₁ =
      (AlgState.vector ψ hψ
        (AlgState.chshExpr (R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) (R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ))
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁))).re := by
  simp only [chshCorrelation, AlgState.vector_apply, AlgState.chshExpr,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 2; ext i; exact applyOp_apply _ _ i

private theorem chsh_algState_setup {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ} {R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ}
    (hR₁₀ : IsReflection R₁₀) (hR₁₁ : IsReflection R₁₁)
    (hR₂₀ : IsReflection R₂₀) (hR₂₁ : IsReflection R₂₁) :
    IsReflection (R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ∧
    IsReflection (R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ∧
    IsReflection ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀) ∧
    IsReflection ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁) :=
  ⟨hR₁₀.kronecker (IsReflection.one (ι := ι₂)),
   hR₁₁.kronecker (IsReflection.one (ι := ι₂)),
   (IsReflection.one (ι := ι₁)).kronecker hR₂₀,
   (IsReflection.one (ι := ι₁)).kronecker hR₂₁⟩

private theorem chsh_algState_corr_ge {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ψ : EuclideanSpace ℂ (ι₁ × ι₂)} (hψ : ‖ψ‖ = 1)
    {R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ} {R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ} {γ : ℝ}
    (hwin : Real.cos (Real.pi / 8) ^ 2 - γ ≤ chshWinProb ψ R₁₀ R₁₁ R₂₀ R₂₁) :
    2 * Real.sqrt 2 - 8 * γ ≤
      (AlgState.vector ψ hψ
        (AlgState.chshExpr (R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) (R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ))
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁))).re := by
  rw [chshWinProb_eq, chshCorrelation_eq_algState hψ, cos_sq_pi_div_eight] at hwin
  linarith

/-- **Tsirelson's bound** for reflection strategies: `chshWinProb ≤ cos²(π / 8)` (L514). -/
theorem chshWinProb_le_cos_sq_pi_div_eight {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ψ : EuclideanSpace ℂ (ι₁ × ι₂)} (hψ : ‖ψ‖ = 1)
    {R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ} {R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ}
    (hR₁₀ : IsReflection R₁₀) (hR₁₁ : IsReflection R₁₁)
    (hR₂₀ : IsReflection R₂₀) (hR₂₁ : IsReflection R₂₁) :
    chshWinProb ψ R₁₀ R₁₁ R₂₀ R₂₁ ≤ Real.cos (Real.pi / 8) ^ 2 := by
  obtain ⟨hA₀, hA₁, hB₀, hB₁⟩ := chsh_algState_setup hR₁₀ hR₁₁ hR₂₀ hR₂₁
  let φ := AlgState.vector ψ hψ
  have hnorm {M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ} (hM : IsReflection M) : φ.norm M ^ 2 ≤ 1 :=
    pow_le_one₀ (φ.norm_nonneg _) (φ.norm_le_one hM.star_mul_self_le_one)
  have hrig := φ.chsh_rigidity hA₀.isSelfAdjoint hA₁.isSelfAdjoint
    (B₀ := (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀) (B₁ := (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁)
    (η := 2 * Real.sqrt 2 - (φ (AlgState.chshExpr (R₁₀ ⊗ₖ 1) (R₁₁ ⊗ₖ 1)
      ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁))).re) (by linarith)
  have h0 : 0 ≤ Real.sqrt 2 * (2 * Real.sqrt 2 - (φ (AlgState.chshExpr (R₁₀ ⊗ₖ 1) (R₁₁ ⊗ₖ 1)
      ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁))).re) := by
    have hnA₀ := hnorm hA₀; have hnA₁ := hnorm hA₁; have hnB₀ := hnorm hB₀; have hnB₁ := hnorm hB₁
    nlinarith [sq_nonneg (φ.norm (R₁₀ ⊗ₖ 1 - ((Real.sqrt 2)⁻¹ : ℂ) • (1 ⊗ₖ R₂₀ + 1 ⊗ₖ R₂₁))),
      sq_nonneg (φ.norm (R₁₁ ⊗ₖ 1 - ((Real.sqrt 2)⁻¹ : ℂ) • (1 ⊗ₖ R₂₀ - 1 ⊗ₖ R₂₁)))]
  have hcorr : (φ (AlgState.chshExpr (R₁₀ ⊗ₖ 1) (R₁₁ ⊗ₖ 1)
      ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁))).re ≤ 2 * Real.sqrt 2 := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    nlinarith
  rw [chshWinProb_eq, chshCorrelation_eq_algState hψ, cos_sq_pi_div_eight]
  linarith

/-- Optimal Bob observable `R₂₁ = -σ^x H σ^x = (1/√2)(σ^z - σ^x)` (L514). -/
noncomputable def chshOptBob1 : Matrix Bool Bool ℂ :=
  -(pauliX * Gate.hadamardMatrix * pauliX)

theorem chshOptBob1_isReflection : IsReflection chshOptBob1 := by
  have hH := hadamardMatrix_isReflection
  have hX := pauliX_isReflection
  have h1 := hH.conj_unitary hX.conjTranspose_mul_self hX.mul_conjTranspose_self
  rw [hX.conjTranspose_eq] at h1
  exact h1.neg

theorem hadamardMatrix_eq_lincomb :
    Gate.hadamardMatrix = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (pauliZ + pauliX) := by
  ext a b
  cases a <;> cases b <;> simp [Gate.hadamardMatrix]

theorem chshOptBob1_eq_lincomb :
    chshOptBob1 = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (pauliZ - pauliX) := by
  rw [chshOptBob1, hadamardMatrix_eq_lincomb, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  congr 1
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Optimal CHSH strategy achieves winning probability `cos²(π / 8)` (L514). -/
theorem chshWinProb_optimal :
    chshWinProb bell pauliZ pauliX Gate.hadamardMatrix chshOptBob1 =
      Real.cos (Real.pi / 8) ^ 2 := by
  rw [chshWinProb_eq, chshCorrelation, cos_sq_pi_div_eight]
  have hH := hadamardMatrix_eq_lincomb
  have hB1 := chshOptBob1_eq_lincomb
  have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    field_simp [hs2]
    linear_combination -hsq
  have hsum : Gate.hadamardMatrix + chshOptBob1 = ((Real.sqrt 2 : ℝ) : ℂ) • pauliZ := by
    rw [hH, hB1, ← smul_add]
    ext a b
    cases a <;> cases b <;> simp
    · linear_combination hinv2
    · linear_combination -hinv2
  have hdiff : Gate.hadamardMatrix - chshOptBob1 = ((Real.sqrt 2 : ℝ) : ℂ) • pauliX := by
    rw [hH, hB1, ← smul_sub]
    ext a b
    cases a <;> cases b <;> simp
    · linear_combination hinv2
    · linear_combination hinv2
  have hop : pauliZ ⊗ₖ Gate.hadamardMatrix + pauliZ ⊗ₖ chshOptBob1 +
      pauliX ⊗ₖ Gate.hadamardMatrix - pauliX ⊗ₖ chshOptBob1 =
      ((Real.sqrt 2 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliZ + pauliX ⊗ₖ pauliX) := by
    have hsub : pauliX ⊗ₖ Gate.hadamardMatrix - pauliX ⊗ₖ chshOptBob1 =
        pauliX ⊗ₖ (Gate.hadamardMatrix - chshOptBob1) := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]; split_ifs <;> ring
    calc pauliZ ⊗ₖ Gate.hadamardMatrix + pauliZ ⊗ₖ chshOptBob1 +
          pauliX ⊗ₖ Gate.hadamardMatrix - pauliX ⊗ₖ chshOptBob1
        = (pauliZ ⊗ₖ Gate.hadamardMatrix + pauliZ ⊗ₖ chshOptBob1) +
            (pauliX ⊗ₖ Gate.hadamardMatrix - pauliX ⊗ₖ chshOptBob1) := by abel
      _ = pauliZ ⊗ₖ (Gate.hadamardMatrix + chshOptBob1) +
            pauliX ⊗ₖ (Gate.hadamardMatrix - chshOptBob1) := by rw [← kronecker_add, hsub]
      _ = ((Real.sqrt 2 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliZ + pauliX ⊗ₖ pauliX) := by
          rw [hsum, hdiff, kronecker_smul, kronecker_smul, ← smul_add]
  have hZZ : applyOp (pauliZ ⊗ₖ pauliZ) bell = bell := by
    rw [show pauliZ ⊗ₖ pauliZ = (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (1 ⊗ₖ pauliZ) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], applyOp_mul,
      ← applyOp_pauliZ_kronecker_bell, ← applyOp_mul, ← mul_kronecker_mul,
      pauliZ_isReflection.mul_self, Matrix.mul_one, one_kronecker_one, applyOp_one]
  have hXX : applyOp (pauliX ⊗ₖ pauliX) bell = bell := by
    rw [show pauliX ⊗ₖ pauliX = (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (1 ⊗ₖ pauliX) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], applyOp_mul,
      ← applyOp_pauliX_kronecker_bell, ← applyOp_mul, ← mul_kronecker_mul,
      pauliX_isReflection.mul_self, Matrix.mul_one, one_kronecker_one, applyOp_one]
  rw [hop, applyOp_smul, applyOp_add, hZZ, hXX]
  have hdot : star bell.ofLp ⬝ᵥ (bell + bell).ofLp = 2 := by
    have h1 : star bell.ofLp ⬝ᵥ bell.ofLp = 1 := by
      have h := inner_eq_star_dotProduct bell bell
      rw [inner_self_eq_norm_sq_to_K, norm_bell] at h
      simpa using h.symm
    simp only [WithLp.ofLp_add, dotProduct_add, h1]
    norm_num
  rw [WithLp.ofLp_smul, dotProduct_smul, hdot, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofNat]
  ring

/-! ### Balanced eigenspaces and canonical polar-decomposition basis -/

/-- A reflection `R` has balanced `±1` eigenspaces (`dim ker(R - 1) = dim ker(R + 1)`)
if and only if `R.trace = 0`. -/
def HasBalancedEigenspaces {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) : Prop :=
  R.trace = 0

theorem hasBalancedEigenspaces_iff_trace_eq_zero {ι : Type*} [Fintype ι]
    (R : Matrix ι ι ℂ) :
    HasBalancedEigenspaces R ↔ R.trace = 0 := Iff.rfl

theorem hasBalancedEigenspaces_pauliZ_kronecker {ι : Type*} [Fintype ι]
    (R : Matrix ι ι ℂ) :
    HasBalancedEigenspaces (pauliZ ⊗ₖ R) := by
  rw [HasBalancedEigenspaces, trace_kronecker]
  have hz : pauliZ.trace = 0 := by simp [Matrix.trace]
  rw [hz, zero_mul]

/-- Operator inequality `0 ≤ H ≤ 1 → (1 - H)² ≤ 1 - H²` for Hermitian matrices. -/
private theorem sq_one_sub_le_one_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH0 : H.PosSemidef) (hH1 : H ≤ 1) :
    (1 - H) * (1 - H) ≤ 1 - H * H := by
  set U : Matrix ι ι ℂ := (hH0.1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  set lam := hH0.1.eigenvalues
  have hHU : H = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    conv_lhs => rw [hH0.1.spectral_theorem]
    simp [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  have hlam0 : ∀ k, 0 ≤ lam k := hH0.eigenvalues_nonneg
  have hlam1 : ∀ k, lam k ≤ 1 := fun k => by
    have hd : (1 - diagonal (fun j => (lam j : ℂ))).PosSemidef := by
      have h := (Matrix.le_iff.mp hH1).conjTranspose_mul_mul_same U
      rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1, hHU,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
        Matrix.mul_assoc, hU1, Matrix.mul_one] at h
    have h' := hd.diag_nonneg (i := k)
    rw [Matrix.sub_apply, one_apply_eq, diagonal_apply_eq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.zero_le_real] at h'
    linarith
  rw [Matrix.le_iff]
  have hdiff : (1 - H * H) - (1 - H) * (1 - H) =
      U * diagonal (fun k => ((2 * lam k * (1 - lam k) : ℝ) : ℂ)) * Uᴴ := by
    have hH2 : H * H = U * diagonal (fun k => ((lam k * lam k : ℝ) : ℂ)) * Uᴴ := by
      rw [hHU]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
        diagonal_mul_diagonal]
      congr 3; ext k; rw [Complex.ofReal_mul]
    have halg : (1 - H * H) - (1 - H) * (1 - H) = (2 : ℂ) • H - (2 : ℂ) • (H * H) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul]
      abel
    rw [halg, hH2, hHU]
    have hd : diagonal (fun k => ((2 * lam k * (1 - lam k) : ℝ) : ℂ)) =
        (2 : ℂ) • diagonal (fun k => (lam k : ℂ)) -
          (2 : ℂ) • diagonal (fun k => ((lam k * lam k : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hdiff]
  refine (posSemidef_diagonal_iff.mpr fun k =>
    Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same U
  have h0 := hlam0 k
  have h1 := hlam1 k
  nlinarith

/-- Core existence theorem for the canonical local basis of `(R₀, R₁)` with `R₀.trace = 0`:
there exists an ancilla index finset `L` and a unitary `U : (Bool × L) × ι` such that
`U R₀ Uᴴ = σ^z ⊗ 1` and `(U R₁ Uᴴ - σ^x ⊗ 1) = Δ_diag + Δ_off` with
`Δ_diag = (1/2)(σ^z ⊗ 1){σ^z ⊗ 1, U R₁ Uᴴ}` and `Δ_offᴴ Δ_off ≤ Δ_diagᴴ Δ_diag`. -/
private theorem exists_polar_basis_of_reflections {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) :
    ∃ (L : Finset ι) (U : Matrix (Bool × L) ι ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      U * R₀ * Uᴴ = pauliZ ⊗ₖ (1 : Matrix L L ℂ) ∧
      ∃ (Δ_diag Δ_off : Matrix (Bool × L) (Bool × L) ℂ),
        U * R₁ * Uᴴ - pauliX ⊗ₖ (1 : Matrix L L ℂ) = Δ_diag + Δ_off ∧
        Δ_diag = ((2 : ℂ)⁻¹) • ((pauliZ ⊗ₖ (1 : Matrix L L ℂ)) *
          anticommutator (pauliZ ⊗ₖ (1 : Matrix L L ℂ)) (U * R₁ * Uᴴ)) ∧
        Δ_offᴴ * Δ_off ≤ Δ_diagᴴ * Δ_diag := by
  let Pp : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • (1 + R₀)
  let Pm : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • (1 - R₀)
  have hPp_herm : Pp.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      hR₀.conjTranspose_eq, Complex.star_def, map_inv₀, map_ofNat]
  have hPm_herm : Pm.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      hR₀.conjTranspose_eq, Complex.star_def, map_inv₀, map_ofNat]
  have hPp_sq : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hR₀.mul_self]
    have h2 : (1 + R₀) + (R₀ + 1) = (2 : ℂ) • (1 + R₀) := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hPm_sq : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hR₀.mul_self]
    have h2 : (1 - R₀) - (R₀ - 1) = (2 : ℂ) • (1 - R₀) := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hP_sum : Pp + Pm = 1 := by
    simp only [Pp, Pm, ← smul_add]
    have h2 : (1 + R₀) + (1 - R₀) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hP_diff : Pp - Pm = R₀ := by
    simp only [Pp, Pm, ← smul_sub]
    have h2 : (1 + R₀) - (1 - R₀) = (2 : ℂ) • R₀ := by
      rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hP_orth : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hR₀.mul_self]
    have h0 : (1 + R₀) - (R₀ + 1) = (0 : Matrix ι ι ℂ) := by abel
    rw [h0, smul_zero]
  obtain ⟨Lp, Ep, hEp1, hEp2⟩ := hPp_herm.exists_isometry_of_mul_self hPp_sq
  obtain ⟨Lm, Em, hEm1, hEm2⟩ := hPm_herm.exists_isometry_of_mul_self hPm_sq
  have hEpEm : Epᴴ * Em = 0 := by
    calc Epᴴ * Em = Epᴴ * (Ep * Epᴴ) * (Em * Emᴴ) * Em := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Epᴴ Ep, hEp1, Matrix.one_mul, hEm1,
            Matrix.mul_one]
      _ = Epᴴ * (Pp * Pm) * Em := by rw [hEp2, hEm2]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP_orth, Matrix.mul_zero, Matrix.zero_mul]
  have hEmEp : Emᴴ * Ep = 0 := by
    have := congrArg Matrix.conjTranspose hEpEm
    simpa [conjTranspose_mul, conjTranspose_conjTranspose] using this
  have hcard : Fintype.card Lp = Fintype.card Lm := by
    have htrp : Pp.trace = (Fintype.card Lp : ℂ) := by
      rw [← hEp2, Matrix.trace_mul_comm, hEp1, Matrix.trace_one]
    have htrm : Pm.trace = (Fintype.card Lm : ℂ) := by
      rw [← hEm2, Matrix.trace_mul_comm, hEm1, Matrix.trace_one]
    have htr0 : Pp.trace - Pm.trace = 0 := by
      rw [← Matrix.trace_sub, hP_diff]; exact hbal
    rw [htrp, htrm, sub_eq_zero] at htr0
    exact_mod_cast htr0
  let B : Matrix Lp Lm ℂ := Epᴴ * R₁ * Em
  let A : Matrix Lp Lp ℂ := Epᴴ * R₁ * Ep
  let D : Matrix Lm Lm ℂ := Emᴴ * R₁ * Em
  have hA_herm : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hR₁.conjTranspose_eq, ← Matrix.mul_assoc]
  have hD_herm : D.IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hR₁.conjTranspose_eq, ← Matrix.mul_assoc]
  have hDD_BB : D * D + Bᴴ * B = 1 := by
    have hBh : Bᴴ = Emᴴ * R₁ * Ep := by
      simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, hR₁.conjTranspose_eq,
        Matrix.mul_assoc]
    calc D * D + Bᴴ * B
        = Emᴴ * R₁ * (Em * Emᴴ + Ep * Epᴴ) * R₁ * Em := by
          rw [hBh]; simp only [D, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Emᴴ * R₁ * (Pm + Pp) * R₁ * Em := by rw [hEm2, hEp2]
      _ = Emᴴ * (R₁ * R₁) * Em := by
          rw [add_comm, hP_sum, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR₁.mul_self, Matrix.mul_one, hEm1]
  have hAA_BBh : A * A + B * Bᴴ = 1 := by
    have hBh : Bᴴ = Emᴴ * R₁ * Ep := by
      simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, hR₁.conjTranspose_eq,
        Matrix.mul_assoc]
    calc A * A + B * Bᴴ
        = Epᴴ * R₁ * (Ep * Epᴴ + Em * Emᴴ) * R₁ * Ep := by
          rw [hBh]; simp only [A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Epᴴ * R₁ * (Pp + Pm) * R₁ * Ep := by rw [hEp2, hEm2]
      _ = Epᴴ * (R₁ * R₁) * Ep := by rw [hP_sum, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR₁.mul_self, Matrix.mul_one, hEp1]
  have hBB_le_one : Bᴴ * B ≤ 1 := by
    rw [Matrix.le_iff]
    have heq : 1 - Bᴴ * B = Dᴴ * D := by
      rw [hD_herm.eq]; exact (eq_sub_of_add_eq hDD_BB).symm
    rw [heq]
    exact posSemidef_conjTranspose_mul_self D
  obtain ⟨W, H, hW1, hW2, hH0, hHsq, hB_eq, hH_le1_imp⟩ := Matrix.exists_polar B hcard
  have hH1 : H ≤ 1 := hH_le1_imp hBB_le_one
  let E0 : Matrix ι Lm ℂ := Ep * W
  have hE01 : E0ᴴ * E0 = 1 := by
    simp only [E0, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Epᴴ Ep, hEp1, Matrix.one_mul, hW1]
  have hE02 : E0 * E0ᴴ = Pp := by
    simp only [E0, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul, hEp2]
  have hE0Em : E0ᴴ * Em = 0 := by
    simp only [E0, conjTranspose_mul, Matrix.mul_assoc, hEpEm, Matrix.mul_zero]
  have hEmE0 : Emᴴ * E0 = 0 := by
    simp only [E0, ← Matrix.mul_assoc, hEmEp, Matrix.zero_mul]
  let U : Matrix (Bool × Lm) ι ℂ := fun p i =>
    match p.1 with
    | false => E0ᴴ p.2 i
    | true => Emᴴ p.2 i
  have hU_apply (a : Bool) (k : Lm) (i : ι) :
      U (a, k) i = match a with | false => E0ᴴ k i | true => Emᴴ k i := rfl
  have hUh_apply (i : ι) (a : Bool) (k : Lm) :
      Uᴴ i (a, k) = match a with | false => E0 i k | true => Em i k := by
    rw [conjTranspose_apply, hU_apply]
    cases a <;> simp [conjTranspose_apply]
  have hU_mul_Uh : U * Uᴴ = 1 := by
    ext ⟨a, k⟩ ⟨b, l⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hU_apply, hUh_apply]
    cases a <;> cases b
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hE01 k) l
    · simpa [Matrix.mul_apply] using congrFun (congrFun hE0Em k) l
    · simpa [Matrix.mul_apply] using congrFun (congrFun hEmE0 k) l
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hEm1 k) l
  have hUh_mul_U : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hUh_apply, hU_apply]
    have h0 : ∑ k : Lm, E0 i k * E0ᴴ k j = Pp i j := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hE02 i) j
    have h1 : ∑ k : Lm, Em i k * Emᴴ k j = Pm i j := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hEm2 i) j
    rw [h0, h1, add_comm]
    simpa [Matrix.add_apply] using congrFun (congrFun hP_sum i) j
  have hU_conj_block (M : Matrix ι ι ℂ) (a b : Bool) (k l : Lm) :
      (U * M * Uᴴ) (a, k) (b, l) =
        match a, b with
        | false, false => (E0ᴴ * M * E0) k l
        | false, true => (E0ᴴ * M * Em) k l
        | true, false => (Emᴴ * M * E0) k l
        | true, true => (Emᴴ * M * Em) k l := by
    simp only [Matrix.mul_apply, hU_apply, hUh_apply]
    cases a <;> cases b <;> rfl
  have hUR0 : U * R₀ * Uᴴ = pauliZ ⊗ₖ (1 : Matrix Lm Lm ℂ) := by
    have hR0_E0 : R₀ * E0 = E0 := by
      calc R₀ * E0 = (Pp - Pm) * (E0 * E0ᴴ) * E0 := by
            rw [hP_diff, hE02]; simp only [Matrix.mul_assoc, ← hE02, hE01, Matrix.mul_one]
        _ = (Pp * Pp - Pm * Pp) * E0 := by rw [hE02, sub_mul]
        _ = Pp * E0 := by
            have hPmPp : Pm * Pp = 0 := by
              have := congrArg Matrix.conjTranspose hP_orth
              rwa [conjTranspose_mul, hPm_herm.eq, hPp_herm.eq, conjTranspose_zero] at this
            rw [hPp_sq, hPmPp, sub_zero]
        _ = E0 := by rw [← hE02, Matrix.mul_assoc, hE01, Matrix.mul_one]
    have hR0_Em : R₀ * Em = -Em := by
      calc R₀ * Em = (Pp - Pm) * (Em * Emᴴ) * Em := by
            rw [hP_diff, hEm2]; simp only [Matrix.mul_assoc, ← hEm2, hEm1, Matrix.mul_one]
        _ = (Pp * Pm - Pm * Pm) * Em := by rw [hEm2, sub_mul]
        _ = -(Pm * Em) := by rw [hP_orth, hPm_sq, zero_sub, Matrix.neg_mul]
        _ = -Em := by rw [← hEm2, Matrix.mul_assoc, hEm1, Matrix.mul_one]
    ext ⟨a, k⟩ ⟨b, l⟩
    rw [hU_conj_block]
    cases a <;> cases b <;> dsimp only
    · rw [Matrix.mul_assoc, hR0_E0, hE01]; simp [kroneckerMap_apply]
    · rw [Matrix.mul_assoc, hR0_Em, Matrix.mul_neg, hE0Em]; simp [kroneckerMap_apply]
    · rw [Matrix.mul_assoc, hR0_E0, hEmE0]; simp [kroneckerMap_apply]
    · rw [Matrix.mul_assoc, hR0_Em, Matrix.mul_neg, hEm1]; simp [kroneckerMap_apply]
  -- Compute blocks of R̃₁ := U * R₁ * Uᴴ
  let A' : Matrix Lm Lm ℂ := Wᴴ * A * W
  have hA'_sq : A' * A' = 1 - H * H := by
    have hBBh : Wᴴ * (B * Bᴴ) * W = H * H := by
      rw [hB_eq, conjTranspose_mul, hH0.1.eq]
      calc Wᴴ * (W * H * (H * Wᴴ)) * W
          = (Wᴴ * W) * H * H * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = H * H := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
    calc A' * A' = Wᴴ * A * (W * Wᴴ) * A * W := by simp only [A', Matrix.mul_assoc]
      _ = Wᴴ * (A * A) * W := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * (1 - B * Bᴴ) * W := by rw [eq_sub_of_add_eq hAA_BBh]
      _ = 1 - H * H := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW1, hBBh]
  have hD_sq : D * D = 1 - H * H := by
    rw [hHsq]; exact eq_sub_of_add_eq hDD_BB
  have hUR1_block (a b : Bool) (k l : Lm) :
      (U * R₁ * Uᴴ) (a, k) (b, l) =
        match a, b with
        | false, false => A' k l
        | false, true => H k l
        | true, false => H k l
        | true, true => D k l := by
    rw [hU_conj_block]
    cases a <;> cases b <;> dsimp only
    · have : E0ᴴ * R₁ * E0 = A' := by
        simp only [E0, A', A, conjTranspose_mul, Matrix.mul_assoc]
      rw [this]
    · have : E0ᴴ * R₁ * Em = H := by
        calc E0ᴴ * R₁ * Em = Wᴴ * B := by
              simp only [E0, B, conjTranspose_mul, Matrix.mul_assoc]
          _ = H := by rw [hB_eq, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
      rw [this]
    · have : Emᴴ * R₁ * E0 = H := by
        have h1 : E0ᴴ * R₁ * Em = H := by
          calc E0ᴴ * R₁ * Em = Wᴴ * B := by
                simp only [E0, B, conjTranspose_mul, Matrix.mul_assoc]
            _ = H := by rw [hB_eq, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
        have hct := congrArg Matrix.conjTranspose h1
        simpa [conjTranspose_mul, conjTranspose_conjTranspose, hR₁.conjTranspose_eq,
          hH0.1.eq, Matrix.mul_assoc] using hct
      rw [this]
  let Δ_diag : Matrix (Bool × Lm) (Bool × Lm) ℂ := fun p q =>
    match p.1, q.1 with
    | false, false => A' p.2 q.2
    | true, true => D p.2 q.2
    | _, _ => 0
  have hΔ_diag (a b : Bool) (k l : Lm) :
      Δ_diag (a, k) (b, l) = match a, b with
        | false, false => A' k l | true, true => D k l | _, _ => 0 := rfl
  let Δ_off : Matrix (Bool × Lm) (Bool × Lm) ℂ := pauliX ⊗ₖ (H - 1)
  refine ⟨Lm, U, hUh_mul_U, hU_mul_Uh, hUR0, Δ_diag, Δ_off, ?_, ?_, ?_⟩
  · ext ⟨a, k⟩ ⟨b, l⟩
    rw [Matrix.sub_apply, Matrix.add_apply, hUR1_block, hΔ_diag]
    cases a <;> cases b <;> simp [Δ_off, kroneckerMap_apply]
  · let Z₁ : Matrix (Bool × Lm) (Bool × Lm) ℂ := pauliZ ⊗ₖ (1 : Matrix Lm Lm ℂ)
    have hZ₁_sq : Z₁ * Z₁ = 1 := by
      rw [show Z₁ = pauliZ ⊗ₖ (1 : Matrix Lm Lm ℂ) from rfl, ← mul_kronecker_mul,
        pauliZ_isReflection.mul_self, Matrix.mul_one, one_kronecker_one]
    have hZ₁_mul (M : Matrix (Bool × Lm) (Bool × Lm) ℂ) (a b : Bool) (k l : Lm) :
        (Z₁ * M * Z₁) (a, k) (b, l) = pauliZ a a * M (a, k) (b, l) * pauliZ b b := by
      have hleft (c : Bool) (m : Lm) :
          (Z₁ * M) (a, k) (c, m) = pauliZ a a * M (a, k) (c, m) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single k]
          · simp [Z₁, kroneckerMap_apply]
          · intro k' _ hk'; simp [Z₁, kroneckerMap_apply, Ne.symm hk']
          · intro hn; exact absurd (Finset.mem_univ k) hn
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun k' _ => by
            cases a <;> cases a' <;> simp_all [Z₁, kroneckerMap_apply]
        · intro hn; exact absurd (Finset.mem_univ a) hn
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single l]
        · rw [hleft]; simp [Z₁, kroneckerMap_apply]
        · intro l' _ hl'; simp [Z₁, kroneckerMap_apply, hl']
        · intro hn; exact absurd (Finset.mem_univ l) hn
      · intro b' _ hb'
        exact Finset.sum_eq_zero fun l' _ => by
          cases b <;> cases b' <;> simp_all [Z₁, kroneckerMap_apply]
      · intro hn; exact absurd (Finset.mem_univ b) hn
    have halg : Z₁ * anticommutator Z₁ (U * R₁ * Uᴴ) =
        U * R₁ * Uᴴ + Z₁ * (U * R₁ * Uᴴ) * Z₁ := by
      rw [anticommutator_eq, Matrix.mul_add, ← Matrix.mul_assoc, hZ₁_sq, Matrix.one_mul,
        ← Matrix.mul_assoc]
    change Δ_diag = ((2 : ℂ)⁻¹) • (Z₁ * anticommutator Z₁ (U * R₁ * Uᴴ))
    rw [halg]
    ext ⟨a, k⟩ ⟨b, l⟩
    rw [hΔ_diag, Matrix.smul_apply, Matrix.add_apply, hZ₁_mul, hUR1_block]
    cases a <;> cases b <;> simp [smul_eq_mul, pauliZ_apply] <;> ring
  · -- Prove Δ_offᴴ * Δ_off ≤ Δ_diagᴴ * Δ_diag
    have hOff : Δ_offᴴ * Δ_off = (1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 - H) * (1 - H)) := by
      have hHh : (H - 1)ᴴ = H - 1 := by
        rw [conjTranspose_sub, hH0.1.eq, conjTranspose_one]
      have hneg : (H - 1) * (H - 1) = (1 - H) * (1 - H) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      rw [show Δ_off = pauliX ⊗ₖ (H - 1) from rfl, conjTranspose_kronecker,
        pauliX_isReflection.conjTranspose_eq, hHh, ← mul_kronecker_mul,
        pauliX_isReflection.mul_self, hneg]
    have hA'_herm : A'ᴴ = A' := by
      simp only [A', conjTranspose_mul, conjTranspose_conjTranspose, hA_herm.eq, Matrix.mul_assoc]
    have hΔ_diag_h (a b : Bool) (k l : Lm) :
        Δ_diagᴴ (a, k) (b, l) = match a, b with
          | false, false => A' k l | true, true => D k l | _, _ => 0 := by
      rw [conjTranspose_apply, hΔ_diag]
      cases a <;> cases b <;> dsimp only
      · simpa [conjTranspose_apply] using congrFun (congrFun hA'_herm k) l
      · simp
      · simp
      · simpa [conjTranspose_apply] using congrFun (congrFun hD_herm.eq k) l
    have hDiag : Δ_diagᴴ * Δ_diag = (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - H * H) := by
      ext ⟨a, k⟩ ⟨b, l⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [hΔ_diag_h, hΔ_diag]
      cases a <;> cases b
      · simpa [Matrix.mul_apply, kroneckerMap_apply] using congrFun (congrFun hA'_sq k) l
      · simp [kroneckerMap_apply]
      · simp [kroneckerMap_apply]
      · simpa [Matrix.mul_apply, kroneckerMap_apply] using congrFun (congrFun hD_sq k) l
    have hkr : (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - H * H) -
        (1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 - H) * (1 - H)) =
        (1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 - H * H) - (1 - H) * (1 - H)) := by
      ext ⟨a, k⟩ ⟨b, l⟩; simp [kroneckerMap_apply]; ring
    rw [hOff, hDiag, Matrix.le_iff, hkr]
    exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp (sq_one_sub_le_one_sub_sq hH0 hH1))

/-- Canonical ancilla index finset `Ĥ` for a pair of reflections `(R₀, R₁)` with balanced
`R₀`-eigenspaces. Depends ONLY on `(R₀, R₁)`. -/
noncomputable def polarBasisAncilla {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) : Finset ι :=
  (exists_polar_basis_of_reflections R₀ R₁ hR₀ hR₁ hbal).choose

/-- Canonical local unitary isomorphism `U : H → ℂ² ⊗ Ĥ` mapping `R₀ ↦ σ^z ⊗ 1` and `R₁` to a
real-nonnegative off-diagonal block form. Depends ONLY on `(R₀, R₁)`. -/
noncomputable def polarBasisUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) :
    Matrix (Bool × polarBasisAncilla R₀ R₁ hR₀ hR₁ hbal) ι ℂ :=
  (exists_polar_basis_of_reflections R₀ R₁ hR₀ hR₁ hbal).choose_spec.choose

theorem polarBasisUnitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) :
    (polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal)ᴴ * polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal = 1 :=
  (exists_polar_basis_of_reflections R₀ R₁ hR₀ hR₁ hbal).choose_spec.choose_spec.1

theorem polarBasisUnitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) :
    polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal * (polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal)ᴴ = 1 :=
  (exists_polar_basis_of_reflections R₀ R₁ hR₀ hR₁ hbal).choose_spec.choose_spec.2.1

theorem polarBasisUnitary_conj_R0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) :
    polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal * R₀ * (polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal)ᴴ =
      pauliZ ⊗ₖ (1 : Matrix (polarBasisAncilla R₀ R₁ hR₀ hR₁ hbal) _ ℂ) :=
  (exists_polar_basis_of_reflections R₀ R₁ hR₀ hR₁ hbal).choose_spec.choose_spec.2.2.1

private theorem polarBasisUnitary_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) :
    let L := polarBasisAncilla R₀ R₁ hR₀ hR₁ hbal
    let U := polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal
    ∃ (Δ_diag Δ_off : Matrix (Bool × L) (Bool × L) ℂ),
      U * R₁ * Uᴴ - pauliX ⊗ₖ (1 : Matrix L L ℂ) = Δ_diag + Δ_off ∧
      Δ_diag = ((2 : ℂ)⁻¹) • ((pauliZ ⊗ₖ (1 : Matrix L L ℂ)) *
        anticommutator (pauliZ ⊗ₖ (1 : Matrix L L ℂ)) (U * R₁ * Uᴴ)) ∧
      Δ_offᴴ * Δ_off ≤ Δ_diagᴴ * Δ_diag :=
  (exists_polar_basis_of_reflections R₀ R₁ hR₀ hR₁ hbal).choose_spec.choose_spec.2.2.2

/-- Canonical anticommuting reflection `X̄ := Uᴴ (σ^x ⊗ 1) U` associated with `(R₀, R₁)`.
Depends ONLY on `(R₀, R₁)`. -/
noncomputable def polarBasisXBar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) : Matrix ι ι ℂ :=
  (polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal)ᴴ *
    (pauliX ⊗ₖ (1 : Matrix (polarBasisAncilla R₀ R₁ hR₀ hR₁ hbal) _ ℂ)) *
    polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal

theorem polarBasisXBar_isReflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) :
    IsReflection (polarBasisXBar R₀ R₁ hR₀ hR₁ hbal) := by
  have hU1 := polarBasisUnitary_conjTranspose_mul R₀ R₁ hR₀ hR₁ hbal
  have hU2 := polarBasisUnitary_mul_conjTranspose R₀ R₁ hR₀ hR₁ hbal
  rw [polarBasisXBar]
  have := (pauliX_isReflection.kronecker (IsReflection.one
    (ι := polarBasisAncilla R₀ R₁ hR₀ hR₁ hbal))).conj_unitary
    (U := (polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal)ᴴ)
    (by rw [conjTranspose_conjTranspose]; exact hU2)
    (by rw [conjTranspose_conjTranspose]; exact hU1)
  simpa [conjTranspose_conjTranspose] using this

theorem polarBasisXBar_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) :
    anticommutator R₀ (polarBasisXBar R₀ R₁ hR₀ hR₁ hbal) = 0 := by
  set L := polarBasisAncilla R₀ R₁ hR₀ hR₁ hbal
  set U := polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal
  set Xb := polarBasisXBar R₀ R₁ hR₀ hR₁ hbal
  have hU1 : Uᴴ * U = 1 := polarBasisUnitary_conjTranspose_mul R₀ R₁ hR₀ hR₁ hbal
  have hU2 : U * Uᴴ = 1 := polarBasisUnitary_mul_conjTranspose R₀ R₁ hR₀ hR₁ hbal
  have hUR0 : U * R₀ * Uᴴ = pauliZ ⊗ₖ (1 : Matrix L L ℂ) :=
    polarBasisUnitary_conj_R0 R₀ R₁ hR₀ hR₁ hbal
  have hUXb : U * Xb * Uᴴ = pauliX ⊗ₖ (1 : Matrix L L ℂ) := by
    change U * (Uᴴ * (pauliX ⊗ₖ (1 : Matrix L L ℂ)) * U) * Uᴴ = _
    calc U * (Uᴴ * (pauliX ⊗ₖ (1 : Matrix L L ℂ)) * U) * Uᴴ
        = (U * Uᴴ) * (pauliX ⊗ₖ (1 : Matrix L L ℂ)) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = pauliX ⊗ₖ (1 : Matrix L L ℂ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have hXZ : pauliZ * pauliX + pauliX * pauliZ = 0 := by
    rw [pauliX_mul_pauliZ, add_neg_cancel]
  have hconj : U * anticommutator R₀ Xb * Uᴴ = 0 := by
    rw [anticommutator_eq, Matrix.mul_add, Matrix.add_mul]
    calc U * (R₀ * Xb) * Uᴴ + U * (Xb * R₀) * Uᴴ
        = (U * R₀ * (Uᴴ * U) * Xb * Uᴴ) + (U * Xb * (Uᴴ * U) * R₀ * Uᴴ) := by
          rw [hU1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * R₀ * Uᴴ) * (U * Xb * Uᴴ) + (U * Xb * Uᴴ) * (U * R₀ * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (pauliZ * pauliX + pauliX * pauliZ) ⊗ₖ (1 : Matrix L L ℂ) := by
          rw [hUR0, hUXb, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, add_kronecker]
      _ = 0 := by rw [hXZ, zero_kronecker]
  calc anticommutator R₀ Xb
      = (Uᴴ * U) * anticommutator R₀ Xb * (Uᴴ * U) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    _ = Uᴴ * (U * anticommutator R₀ Xb * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hconj, Matrix.mul_zero, Matrix.zero_mul]

/-- Distance bound (left player): `‖((R₁ - X̄) ⊗ 1) ψ‖ ≤ ‖({R₀, R₁} ⊗ 1) ψ‖` with constant `1`! -/
theorem norm_sub_polarBasisXBar_left_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) (ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖applyOp ((R₁ - polarBasisXBar R₀ R₁ hR₀ hR₁ hbal) ⊗ₖ (1 : Matrix κ κ ℂ)) ψ‖ ≤
      ‖applyOp (anticommutator R₀ R₁ ⊗ₖ (1 : Matrix κ κ ℂ)) ψ‖ := by
  set L := polarBasisAncilla R₀ R₁ hR₀ hR₁ hbal
  set U := polarBasisUnitary R₀ R₁ hR₀ hR₁ hbal
  have hU1 : Uᴴ * U = 1 := polarBasisUnitary_conjTranspose_mul R₀ R₁ hR₀ hR₁ hbal
  have hU2 : U * Uᴴ = 1 := polarBasisUnitary_mul_conjTranspose R₀ R₁ hR₀ hR₁ hbal
  have hUR0 : U * R₀ * Uᴴ = pauliZ ⊗ₖ (1 : Matrix L L ℂ) :=
    polarBasisUnitary_conj_R0 R₀ R₁ hR₀ hR₁ hbal
  obtain ⟨Δ_diag, Δ_off, hdecomp, hdiag_eq, hoff_le⟩ :=
    polarBasisUnitary_decomp R₀ R₁ hR₀ hR₁ hbal
  have hU_iso : (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (U ⊗ₖ (1 : Matrix κ κ ℂ)) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU1, conjTranspose_one, Matrix.one_mul,
      one_kronecker_one]
  let ψ' := applyOp (U ⊗ₖ (1 : Matrix κ κ ℂ)) ψ
  have hLHS :
      ‖applyOp ((R₁ - polarBasisXBar R₀ R₁ hR₀ hR₁ hbal) ⊗ₖ (1 : Matrix κ κ ℂ)) ψ‖ =
        ‖applyOp ((U * R₁ * Uᴴ - pauliX ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) ψ'‖ := by
    rw [← norm_applyOp_of_isometry hU_iso, ← applyOp_mul]
    have hconj : (U ⊗ₖ (1 : Matrix κ κ ℂ)) *
        ((R₁ - polarBasisXBar R₀ R₁ hR₀ hR₁ hbal) ⊗ₖ (1 : Matrix κ κ ℂ)) =
        ((U * R₁ * Uᴴ - pauliX ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *
          (U ⊗ₖ (1 : Matrix κ κ ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
      congr 1
      rw [Matrix.mul_sub, Matrix.sub_mul]
      change U * R₁ - U * (Uᴴ * (pauliX ⊗ₖ (1 : Matrix L L ℂ)) * U) =
        U * R₁ * Uᴴ * U - (pauliX ⊗ₖ (1 : Matrix L L ℂ)) * U
      congr 1
      · calc U * R₁ = U * R₁ * (Uᴴ * U) := by rw [hU1, Matrix.mul_one]
          _ = U * R₁ * Uᴴ * U := by simp only [Matrix.mul_assoc]
      · calc U * (Uᴴ * (pauliX ⊗ₖ (1 : Matrix L L ℂ)) * U)
            = (U * Uᴴ) * (pauliX ⊗ₖ (1 : Matrix L L ℂ)) * U := by simp only [Matrix.mul_assoc]
          _ = (pauliX ⊗ₖ (1 : Matrix L L ℂ)) * U := by rw [hU2, Matrix.one_mul]
    rw [hconj, applyOp_mul]
  have hRHS :
      ‖applyOp (anticommutator R₀ R₁ ⊗ₖ (1 : Matrix κ κ ℂ)) ψ‖ =
        ‖applyOp (anticommutator (pauliZ ⊗ₖ (1 : Matrix L L ℂ)) (U * R₁ * Uᴴ) ⊗ₖ
          (1 : Matrix κ κ ℂ)) ψ'‖ := by
    rw [← norm_applyOp_of_isometry hU_iso, ← applyOp_mul]
    have hconj : (U ⊗ₖ (1 : Matrix κ κ ℂ)) * (anticommutator R₀ R₁ ⊗ₖ (1 : Matrix κ κ ℂ)) =
        (anticommutator (pauliZ ⊗ₖ (1 : Matrix L L ℂ)) (U * R₁ * Uᴴ) ⊗ₖ (1 : Matrix κ κ ℂ)) *
          (U ⊗ₖ (1 : Matrix κ κ ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
      congr 1
      rw [anticommutator_eq, anticommutator_eq, ← hUR0, Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc U * (R₀ * R₁) = U * R₀ * (Uᴴ * U) * R₁ * (Uᴴ * U) := by
              rw [hU1, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
          _ = U * R₀ * Uᴴ * (U * R₁ * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      · calc U * (R₁ * R₀) = U * R₁ * (Uᴴ * U) * R₀ * (Uᴴ * U) := by
              rw [hU1, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
          _ = U * R₁ * Uᴴ * (U * R₀ * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    rw [hconj, applyOp_mul]
  rw [hLHS, hRHS, hdecomp, add_kronecker, applyOp_add]
  have hdiag_norm :
      ‖applyOp (Δ_diag ⊗ₖ (1 : Matrix κ κ ℂ)) ψ'‖ =
        (2 : ℝ)⁻¹ *
          ‖applyOp (anticommutator (pauliZ ⊗ₖ (1 : Matrix L L ℂ)) (U * R₁ * Uᴴ) ⊗ₖ
            (1 : Matrix κ κ ℂ)) ψ'‖ := by
    rw [hdiag_eq, smul_kronecker, applyOp_smul, norm_smul]
    have h2 : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by simp
    rw [h2]
    congr 1
    rw [show ((pauliZ ⊗ₖ (1 : Matrix L L ℂ)) *
        anticommutator (pauliZ ⊗ₖ (1 : Matrix L L ℂ)) (U * R₁ * Uᴴ)) ⊗ₖ (1 : Matrix κ κ ℂ) =
        ((pauliZ ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *
          (anticommutator (pauliZ ⊗ₖ (1 : Matrix L L ℂ)) (U * R₁ * Uᴴ) ⊗ₖ
            (1 : Matrix κ κ ℂ)) by
        rw [← mul_kronecker_mul, Matrix.mul_one],
      applyOp_mul,
      norm_applyOp_reflection
        ((pauliZ_isReflection.kronecker (IsReflection.one (ι := L))).kronecker
          (IsReflection.one (ι := κ)))]
  have hoff_norm :
      ‖applyOp (Δ_off ⊗ₖ (1 : Matrix κ κ ℂ)) ψ'‖ ≤
        ‖applyOp (Δ_diag ⊗ₖ (1 : Matrix κ κ ℂ)) ψ'‖ := by
    apply norm_applyOp_le_of_conjTranspose_mul_le
    have hsub : (Δ_diagᴴ * Δ_diag) ⊗ₖ (1 : Matrix κ κ ℂ) -
        (Δ_offᴴ * Δ_off) ⊗ₖ (1 : Matrix κ κ ℂ) =
        (Δ_diagᴴ * Δ_diag - Δ_offᴴ * Δ_off) ⊗ₖ (1 : Matrix κ κ ℂ) := by
      ext ⟨a, k⟩ ⟨b, l⟩; simp [kroneckerMap_apply]; ring
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.le_iff, hsub]
    exact (Matrix.le_iff.mp hoff_le).kronecker Matrix.PosSemidef.one
  calc ‖applyOp (Δ_diag ⊗ₖ (1 : Matrix κ κ ℂ)) ψ' + applyOp (Δ_off ⊗ₖ (1 : Matrix κ κ ℂ)) ψ'‖
      ≤ ‖applyOp (Δ_diag ⊗ₖ (1 : Matrix κ κ ℂ)) ψ'‖ +
          ‖applyOp (Δ_off ⊗ₖ (1 : Matrix κ κ ℂ)) ψ'‖ := norm_add_le _ _
    _ ≤ 2 * ‖applyOp (Δ_diag ⊗ₖ (1 : Matrix κ κ ℂ)) ψ'‖ := by linarith
    _ = _ := by rw [hdiag_norm]; ring

/-- Distance bound (right player): `‖(1 ⊗ (R₁ - X̄)) ψ‖ ≤ ‖(1 ⊗ {R₀, R₁}) ψ‖`. -/
theorem norm_sub_polarBasisXBar_right_le {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (R₀ R₁ : Matrix ι ι ℂ) (hR₀ : IsReflection R₀) (hR₁ : IsReflection R₁)
    (hbal : HasBalancedEigenspaces R₀) (ψ : EuclideanSpace ℂ (κ × ι)) :
    ‖applyOp ((1 : Matrix κ κ ℂ) ⊗ₖ (R₁ - polarBasisXBar R₀ R₁ hR₀ hR₁ hbal)) ψ‖ ≤
      ‖applyOp ((1 : Matrix κ κ ℂ) ⊗ₖ anticommutator R₀ R₁) ψ‖ := by
  let e := Equiv.prodComm κ ι
  have hswap (M : Matrix ι ι ℂ) :
      ‖applyOp ((1 : Matrix κ κ ℂ) ⊗ₖ M) ψ‖ =
        ‖applyOp (M ⊗ₖ (1 : Matrix κ κ ℂ)) (reindexVec e ψ)‖ := by
    rw [← norm_reindexVec e]
    congr 1
    ext ⟨i, k⟩
    simp only [reindexVec_apply, applyOp_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      kroneckerMap_apply, e, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun k' _ => by ring
  rw [hswap, hswap]
  exact norm_sub_polarBasisXBar_left_le R₀ R₁ hR₀ hR₁ hbal (reindexVec e ψ)

/-! ### The `2 × 2` rotation `G = exp(-i (π/8) σ^y)` and symmetric reflection `H G` -/

/-- The `2 × 2` real orthogonal rotation `G = exp(-i (π/8) σ^y)` (Section 3.1, L524). -/
noncomputable def chshGMatrix : Matrix Bool Bool ℂ :=
  fun a b =>
    match a, b with
    | false, false => (Real.cos (Real.pi / 8) : ℂ)
    | false, true => -(Real.sin (Real.pi / 8) : ℂ)
    | true, false => (Real.sin (Real.pi / 8) : ℂ)
    | true, true => (Real.cos (Real.pi / 8) : ℂ)

/-- The product `H G = Hadamard · exp(-i (π/8) σ^y)` appearing in Lemma 3.1 (L526). -/
noncomputable def chshHGMatrix : Matrix Bool Bool ℂ :=
  Gate.hadamardMatrix * chshGMatrix

theorem chshGMatrix_unitary : chshGMatrixᴴ * chshGMatrix = 1 ∧ chshGMatrix * chshGMatrixᴴ = 1 := by
  have hsc : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  constructor <;>
  · ext a b
    cases a <;> cases b <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, chshGMatrix,
        Complex.star_def, Complex.conj_ofReal, map_neg, Matrix.one_apply, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, neg_mul, mul_neg, neg_neg]
    all_goals first
      | (rw [← sq, ← sq]; exact hsc)
      | (rw [← sq, ← sq, add_comm]; exact hsc)
      | ring

theorem chshHGMatrix_isReflection : IsReflection chshHGMatrix := by
  have hsc : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hherm : chshHGMatrix.IsHermitian := by
    ext a b
    cases a <;> cases b <;>
      simp [chshHGMatrix, Gate.hadamardMatrix, chshGMatrix, Matrix.mul_apply,
        conjTranspose_apply, Complex.conj_ofReal] <;> ring
  refine IsReflection.of_parts hherm ?_
  calc chshHGMatrix * chshHGMatrix
      = chshHGMatrix * chshHGMatrixᴴ := by rw [hherm.eq]
    _ = Gate.hadamardMatrix * (chshGMatrix * chshGMatrixᴴ) * Gate.hadamardMatrixᴴ := by
        simp only [chshHGMatrix, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
        rw [chshGMatrix_unitary.2, Matrix.mul_one,
          hadamardMatrix_isReflection.mul_conjTranspose_self]

private theorem chshG_c2_sub_s2 :
    (Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2 =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  have h1 := congrArg (fun x : ℝ => (x : ℂ)) cos_sq_pi_div_eight
  have h2 := congrArg (fun x : ℝ => (x : ℂ)) sin_sq_pi_div_eight
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_ofNat] at h1
  rw [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_ofNat] at h2
  rw [h1, h2]
  field_simp [hs2]
  linear_combination 4 * hsq

private theorem chshG_two_sc :
    2 * (Real.sin (Real.pi / 8) : ℂ) * (Real.cos (Real.pi / 8) : ℂ) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) two_mul_sin_mul_cos_pi_div_eight
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at h
  rw [h]
  field_simp [hs2]
  linear_combination hsq

private theorem chshGMatrix_conj_pauliZ :
    chshGMatrix * pauliZ * chshGMatrixᴴ = Gate.hadamardMatrix := by
  ext a b
  cases a <;> cases b <;>
    simp only [chshGMatrix, Gate.hadamardMatrix, Matrix.mul_apply, Fintype.sum_bool,
      conjTranspose_apply, pauliZ_apply, Complex.star_def, Complex.conj_ofReal, map_neg,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_neg,
      Complex.ofReal_inv]
  · linear_combination chshG_c2_sub_s2
  · linear_combination chshG_two_sc
  · linear_combination chshG_two_sc
  · linear_combination -chshG_c2_sub_s2

private theorem chshGMatrix_conj_pauliX :
    chshGMatrix * pauliX * chshGMatrixᴴ =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (pauliX - pauliZ) := by
  ext a b
  cases a <;> cases b <;>
    simp only [chshGMatrix, Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply,
      Matrix.smul_apply, Matrix.sub_apply, pauliZ_apply, pauliX_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, map_neg, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, zero_add,
      mul_one, mul_neg, neg_mul, neg_neg, sub_zero, zero_sub, Complex.ofReal_inv]
  · linear_combination -chshG_two_sc
  · linear_combination chshG_c2_sub_s2
  · linear_combination chshG_c2_sub_s2
  · linear_combination chshG_two_sc

theorem chshHGMatrix_conj_pauliZ :
    chshHGMatrix * pauliZ * chshHGMatrix =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (pauliZ + pauliX) := by
  calc chshHGMatrix * pauliZ * chshHGMatrix
      = chshHGMatrix * pauliZ * chshHGMatrixᴴ := by
        rw [chshHGMatrix_isReflection.conjTranspose_eq]
    _ = Gate.hadamardMatrix * (chshGMatrix * pauliZ * chshGMatrixᴴ) * Gate.hadamardMatrixᴴ := by
        simp only [chshHGMatrix, conjTranspose_mul, Matrix.mul_assoc]
    _ = Gate.hadamardMatrix * Gate.hadamardMatrix * Gate.hadamardMatrixᴴ := by
        rw [chshGMatrix_conj_pauliZ]
    _ = Gate.hadamardMatrix := by
        rw [hadamardMatrix_isReflection.mul_self, Matrix.one_mul,
          hadamardMatrix_isReflection.conjTranspose_eq]
    _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (pauliZ + pauliX) := hadamardMatrix_eq_lincomb

theorem chshHGMatrix_conj_pauliX :
    chshHGMatrix * pauliX * chshHGMatrix =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (pauliZ - pauliX) := by
  have hHX : Gate.hadamardMatrix * (pauliX - pauliZ) * Gate.hadamardMatrixᴴ =
      pauliZ - pauliX := by
    rw [hadamardMatrix_isReflection.conjTranspose_eq, hadamardMatrix_eq_lincomb,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have h2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
    rw [h2]
    ext a b
    cases a <;> cases b <;> simp [Matrix.mul_apply] <;> ring
  calc chshHGMatrix * pauliX * chshHGMatrix
      = chshHGMatrix * pauliX * chshHGMatrixᴴ := by
        rw [chshHGMatrix_isReflection.conjTranspose_eq]
    _ = Gate.hadamardMatrix * (chshGMatrix * pauliX * chshGMatrixᴴ) * Gate.hadamardMatrixᴴ := by
        simp only [chshHGMatrix, conjTranspose_mul, Matrix.mul_assoc]
    _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
          (Gate.hadamardMatrix * (pauliX - pauliZ) * Gate.hadamardMatrixᴴ) := by
        rw [chshGMatrix_conj_pauliX, Matrix.mul_smul, Matrix.smul_mul]
    _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (pauliZ - pauliX) := by rw [hHX]

/-! ### Numeric helper bounds for CHSH constants -/

private theorem chsh_delta_bound {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.sqrt (Real.sqrt 2 * (8 * γ)) ≤ (34 / 10 : ℝ) * Real.sqrt γ := by
  have hs2 : Real.sqrt 2 ≤ 142 / 100 := by
    rw [Real.sqrt_le_iff]; norm_num
  have h1 : Real.sqrt 2 * (8 * γ) ≤ (34 / 10 : ℝ) ^ 2 * γ := by nlinarith
  calc Real.sqrt (Real.sqrt 2 * (8 * γ))
      ≤ Real.sqrt ((34 / 10 : ℝ) ^ 2 * γ) := Real.sqrt_le_sqrt h1
    _ = (34 / 10 : ℝ) * Real.sqrt γ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem chsh_anticomm_const_bound {γ : ℝ} (hγ : 0 ≤ γ) :
    (4 + 2 * Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * (8 * γ)) ≤ 24 * Real.sqrt γ := by
  have hs2 : Real.sqrt 2 ≤ 142 / 100 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hd := chsh_delta_bound hγ
  have h4 : 0 ≤ 4 + 2 * Real.sqrt 2 := by positivity
  have hsq : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  nlinarith

/-! ### Lemma 3.1 (`t:eprlemma`) and Hadamard-basis stabilizer bound -/

/-- Anticommutation bound for both players in a near-optimal CHSH strategy:
`‖({R₁₀, R₁₁} ⊗ 1) ψ‖ ≤ 24 √γ` and `‖(1 ⊗ {R₂₀, R₂₁}) ψ‖ ≤ 24 √γ`. -/
theorem chsh_anticomm_both {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ψ : EuclideanSpace ℂ (ι₁ × ι₂)} (hψ : ‖ψ‖ = 1)
    {R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ} {R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ}
    (hR₁₀ : IsReflection R₁₀) (hR₁₁ : IsReflection R₁₁)
    (hR₂₀ : IsReflection R₂₀) (hR₂₁ : IsReflection R₂₁)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hwin : Real.cos (Real.pi / 8) ^ 2 - γ ≤ chshWinProb ψ R₁₀ R₁₁ R₂₀ R₂₁) :
    ‖applyOp (anticommutator R₁₀ R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ‖ ≤ 24 * Real.sqrt γ ∧
    ‖applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ anticommutator R₂₀ R₂₁) ψ‖ ≤ 24 * Real.sqrt γ := by
  obtain ⟨hA₀, hA₁, hB₀, hB₁⟩ := chsh_algState_setup hR₁₀ hR₁₁ hR₂₀ hR₂₁
  have hcorr := chsh_algState_corr_ge hψ hwin
  have hcomm (X : Matrix ι₁ ι₁ ℂ) (Y : Matrix ι₂ ι₂ ℂ) :
      Commute (X ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ Y) := by
    change (X ⊗ₖ 1) * (1 ⊗ₖ Y) = (1 ⊗ₖ Y) * (X ⊗ₖ 1)
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hantiA := (AlgState.vector ψ hψ).chsh_anticomm hA₀.isSelfAdjoint hA₁.isSelfAdjoint
    hB₀.isSelfAdjoint hB₁.isSelfAdjoint hA₀.star_mul_self_le_one hA₁.star_mul_self_le_one
    hB₀.star_mul_self_le_one hB₁.star_mul_self_le_one
    (hcomm R₁₀ R₂₀) (hcomm R₁₀ R₂₁) (hcomm R₁₁ R₂₀) (hcomm R₁₁ R₂₁) hcorr
  have hcorr_sym : 2 * Real.sqrt 2 - 8 * γ ≤
      (AlgState.vector ψ hψ (AlgState.chshExpr ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀)
        ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁) (R₁₀ ⊗ₖ 1) (R₁₁ ⊗ₖ 1))).re := by
    have heq : AlgState.chshExpr ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁)
          (R₁₀ ⊗ₖ 1) (R₁₁ ⊗ₖ 1) =
        AlgState.chshExpr (R₁₀ ⊗ₖ 1) (R₁₁ ⊗ₖ 1) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀)
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁) := by
      simp only [AlgState.chshExpr, (hcomm R₁₀ R₂₀).eq, (hcomm R₁₀ R₂₁).eq,
        (hcomm R₁₁ R₂₀).eq, (hcomm R₁₁ R₂₁).eq]; abel
    rw [heq]; exact hcorr
  have hantiB := (AlgState.vector ψ hψ).chsh_anticomm hB₀.isSelfAdjoint hB₁.isSelfAdjoint
    hA₀.isSelfAdjoint hA₁.isSelfAdjoint hB₀.star_mul_self_le_one hB₁.star_mul_self_le_one
    hA₀.star_mul_self_le_one hA₁.star_mul_self_le_one
    (hcomm R₁₀ R₂₀).symm (hcomm R₁₁ R₂₀).symm (hcomm R₁₀ R₂₁).symm (hcomm R₁₁ R₂₁).symm hcorr_sym
  constructor
  · have heq : anticommutator R₁₀ R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) =
        (R₁₀ ⊗ₖ 1) * (R₁₁ ⊗ₖ 1) + (R₁₁ ⊗ₖ 1) * (R₁₀ ⊗ₖ 1) := by
      rw [anticommutator_eq, add_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one]
    rw [heq, norm_applyOp_eq_algState ψ hψ]
    exact le_trans (by simpa [AlgState.approx_iff] using hantiA) (chsh_anticomm_const_bound hγ)
  · have heq : (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ anticommutator R₂₀ R₂₁ =
        (1 ⊗ₖ R₂₀) * (1 ⊗ₖ R₂₁) + (1 ⊗ₖ R₂₁) * (1 ⊗ₖ R₂₀) := by
      rw [anticommutator_eq, kronecker_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one]
    rw [heq, norm_applyOp_eq_algState ψ hψ]
    exact le_trans (by simpa [AlgState.approx_iff] using hantiB) (chsh_anticomm_const_bound hγ)

private theorem chsh_approx_pair {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ψ : EuclideanSpace ℂ (ι₁ × ι₂)} (hψ : ‖ψ‖ = 1)
    {R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ} {R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ}
    (hR₁₀ : IsReflection R₁₀) (hR₁₁ : IsReflection R₁₁)
    (hR₂₀ : IsReflection R₂₀) (hR₂₁ : IsReflection R₂₁)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hwin : Real.cos (Real.pi / 8) ^ 2 - γ ≤ chshWinProb ψ R₁₀ R₁₁ R₂₀ R₂₁) :
    let A₀ := R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
    let A₁ := R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
    let B₀ := (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀
    let B₁ := (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁
    ‖applyOp (A₀ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) ψ‖ ≤
      (34 / 10 : ℝ) * Real.sqrt γ ∧
    ‖applyOp (A₁ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ψ‖ ≤
      (34 / 10 : ℝ) * Real.sqrt γ := by
  obtain ⟨hA₀, hA₁, hB₀, hB₁⟩ := chsh_algState_setup hR₁₀ hR₁₁ hR₂₀ hR₂₁
  have hcorr := chsh_algState_corr_ge hψ hwin
  obtain ⟨hap0, hap1, _, _⟩ :=
    (AlgState.vector ψ hψ).chsh_approx hA₀.isSelfAdjoint hA₁.isSelfAdjoint hB₀.isSelfAdjoint
      hB₁.isSelfAdjoint hA₀.star_mul_self_le_one hA₁.star_mul_self_le_one
      hB₀.star_mul_self_le_one hB₁.star_mul_self_le_one hcorr
  constructor
  · have h1 : (AlgState.vector ψ hψ).norm
        (R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) - ((Real.sqrt 2)⁻¹ : ℂ) •
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀ + (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁)) ≤
        Real.sqrt (Real.sqrt 2 * (8 * γ)) := by simpa [AlgState.approx_iff] using hap0
    rw [norm_applyOp_eq_algState ψ hψ]
    simpa [Complex.ofReal_inv] using le_trans h1 (chsh_delta_bound hγ)
  · have h1 : (AlgState.vector ψ hψ).norm
        (R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) - ((Real.sqrt 2)⁻¹ : ℂ) •
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀ - (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁)) ≤
        Real.sqrt (Real.sqrt 2 * (8 * γ)) := by simpa [AlgState.approx_iff] using hap1
    rw [norm_applyOp_eq_algState ψ hψ]
    simpa [Complex.ofReal_inv] using le_trans h1 (chsh_delta_bound hγ)

private theorem inv_sqrt_two_norm_le : ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ 71 / 100 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hs2 : (100 / 71 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) zero_le_two]; norm_num
  exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hs2)

/-- **Lemma 3.1** (`\label{t:eprlemma}`, citing RUV12 Lemma 4.2):
For any CHSH strategy winning with probability `≥ cos²(π/8) - γ` (`γ ≥ 0`) whose `R₁₀, R₂₀`
reflections have balanced `±1` eigenspaces (hence in particular whenever all four observables do):
1. Under the canonical local isomorphisms `U₁ := polarBasisUnitary R₁₀ R₁₁ ...` (depending ONLY on
   `R₁₀, R₁₁`) and `U₂ := polarBasisUnitary R₂₀ R₂₁ ...` (depending ONLY on `R₂₀, R₂₁`),
   `U_D (R_0)_D U_Dᴴ = σ^z ⊗ I` exactly and `‖(U_D (R_1)_D U_Dᴴ - σ^x ⊗ I) (U₁ ⊗ U₂) |ψ⟩‖ ≤ 24 √γ`.
2. There exists a unit vector `|ψ̂⟩ ∈ Ĥ₁ ⊗ Ĥ₂` such that for `G = exp(-i (π/8) σ^y)`,
   `‖(U₁ ⊗ U₂) |ψ⟩ - ((I ⊗ H G) |EPR⟩) ⊗ |ψ̂⟩‖ ≤ 46 √γ`. -/
theorem epr_lemma {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ψ : EuclideanSpace ℂ (ι₁ × ι₂)} (hψ : ‖ψ‖ = 1)
    {R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ} {R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ}
    (hR₁₀ : IsReflection R₁₀) (hR₁₁ : IsReflection R₁₁)
    (hR₂₀ : IsReflection R₂₀) (hR₂₁ : IsReflection R₂₁)
    (hbal₁₀ : HasBalancedEigenspaces R₁₀) (hbal₂₀ : HasBalancedEigenspaces R₂₀)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hwin : Real.cos (Real.pi / 8) ^ 2 - γ ≤ chshWinProb ψ R₁₀ R₁₁ R₂₀ R₂₁) :
    let L₁ := polarBasisAncilla R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
    let L₂ := polarBasisAncilla R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀
    let U₁ := polarBasisUnitary R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
    let U₂ := polarBasisUnitary R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀
    U₁ᴴ * U₁ = 1 ∧ U₁ * U₁ᴴ = 1 ∧ U₂ᴴ * U₂ = 1 ∧ U₂ * U₂ᴴ = 1 ∧
    U₁ * R₁₀ * U₁ᴴ = pauliZ ⊗ₖ (1 : Matrix L₁ L₁ ℂ) ∧
    U₂ * R₂₀ * U₂ᴴ = pauliZ ⊗ₖ (1 : Matrix L₂ L₂ ℂ) ∧
    ‖applyOp ((U₁ * R₁₁ * U₁ᴴ - pauliX ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ
        (1 : Matrix (Bool × L₂) (Bool × L₂) ℂ)) (applyOp (U₁ ⊗ₖ U₂) ψ)‖ ≤ 24 * Real.sqrt γ ∧
    ‖applyOp ((1 : Matrix (Bool × L₁) (Bool × L₁) ℂ) ⊗ₖ
        (U₂ * R₂₁ * U₂ᴴ - pauliX ⊗ₖ (1 : Matrix L₂ L₂ ℂ))) (applyOp (U₁ ⊗ₖ U₂) ψ)‖ ≤
      24 * Real.sqrt γ ∧
    ∃ ψ_hat : EuclideanSpace ℂ (L₁ × L₂), ‖ψ_hat‖ = 1 ∧
      ‖applyOp (U₁ ⊗ₖ U₂) ψ -
        reindexVec (Equiv.prodProdProdComm Bool L₁ Bool L₂).symm
          (tensorVec (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ chshHGMatrix) bell) ψ_hat)‖ ≤
        46 * Real.sqrt γ := by
  classical
  dsimp only
  set L₁ := polarBasisAncilla R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
  set L₂ := polarBasisAncilla R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀
  set U₁ := polarBasisUnitary R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
  set U₂ := polarBasisUnitary R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀
  have hU₁1 : U₁ᴴ * U₁ = 1 := polarBasisUnitary_conjTranspose_mul R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
  have hU₁2 : U₁ * U₁ᴴ = 1 := polarBasisUnitary_mul_conjTranspose R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
  have hU₂1 : U₂ᴴ * U₂ = 1 := polarBasisUnitary_conjTranspose_mul R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀
  have hU₂2 : U₂ * U₂ᴴ = 1 := polarBasisUnitary_mul_conjTranspose R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀
  have hU₁R0 : U₁ * R₁₀ * U₁ᴴ = pauliZ ⊗ₖ (1 : Matrix L₁ L₁ ℂ) :=
    polarBasisUnitary_conj_R0 R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
  have hU₂R0 : U₂ * R₂₀ * U₂ᴴ = pauliZ ⊗ₖ (1 : Matrix L₂ L₂ ℂ) :=
    polarBasisUnitary_conj_R0 R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀
  have hU12_iso : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU₁1, hU₂1, one_kronecker_one]
  obtain ⟨hantiA, hantiB⟩ := chsh_anticomm_both hψ hR₁₀ hR₁₁ hR₂₀ hR₂₁ hγ hwin
  set X1 := polarBasisXBar R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
  set X2 := polarBasisXBar R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀
  have hX1_close : ‖applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ‖ ≤ 24 * Real.sqrt γ :=
    le_trans (norm_sub_polarBasisXBar_left_le R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀ ψ) hantiA
  have hX2_close : ‖applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (R₂₁ - X2)) ψ‖ ≤ 24 * Real.sqrt γ :=
    le_trans (norm_sub_polarBasisXBar_right_le R₂₀ R₂₁ hR₂₀ hR₂₁ hbal₂₀ ψ) hantiB
  have hUX1 : U₁ * X1 * U₁ᴴ = pauliX ⊗ₖ (1 : Matrix L₁ L₁ ℂ) := by
    simp only [X1, polarBasisXBar, U₁, L₁]
    calc U₁ * (U₁ᴴ * (pauliX ⊗ₖ 1) * U₁) * U₁ᴴ
        = (U₁ * U₁ᴴ) * (pauliX ⊗ₖ 1) * (U₁ * U₁ᴴ) := by simp only [Matrix.mul_assoc]
      _ = pauliX ⊗ₖ 1 := by rw [hU₁2, Matrix.one_mul, Matrix.mul_one]
  have hUX2 : U₂ * X2 * U₂ᴴ = pauliX ⊗ₖ (1 : Matrix L₂ L₂ ℂ) := by
    simp only [X2, polarBasisXBar, U₂, L₂]
    calc U₂ * (U₂ᴴ * (pauliX ⊗ₖ 1) * U₂) * U₂ᴴ
        = (U₂ * U₂ᴴ) * (pauliX ⊗ₖ 1) * (U₂ * U₂ᴴ) := by simp only [Matrix.mul_assoc]
      _ = pauliX ⊗ₖ 1 := by rw [hU₂2, Matrix.one_mul, Matrix.mul_one]
  let ψ' := applyOp (U₁ ⊗ₖ U₂) ψ
  have hR11_rot :
      ‖applyOp ((U₁ * R₁₁ * U₁ᴴ - pauliX ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ
          (1 : Matrix (Bool × L₂) (Bool × L₂) ℂ)) ψ'‖ ≤ 24 * Real.sqrt γ := by
    rw [← hUX1, show (U₁ * R₁₁ * U₁ᴴ - U₁ * X1 * U₁ᴴ) ⊗ₖ (1 : Matrix (Bool × L₂) _ ℂ) =
        (U₁ ⊗ₖ U₂) * ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) * (U₁ ⊗ₖ U₂)ᴴ by
        rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU₂2],
      applyOp_mul, applyOp_mul, ← applyOp_mul (U₁ ⊗ₖ U₂)ᴴ (U₁ ⊗ₖ U₂), hU12_iso, applyOp_one,
      norm_applyOp_of_isometry hU12_iso]
    exact hX1_close
  have hR21_rot :
      ‖applyOp ((1 : Matrix (Bool × L₁) (Bool × L₁) ℂ) ⊗ₖ
          (U₂ * R₂₁ * U₂ᴴ - pauliX ⊗ₖ (1 : Matrix L₂ L₂ ℂ))) ψ'‖ ≤ 24 * Real.sqrt γ := by
    rw [← hUX2, show (1 : Matrix (Bool × L₁) _ ℂ) ⊗ₖ (U₂ * R₂₁ * U₂ᴴ - U₂ * X2 * U₂ᴴ) =
        (U₁ ⊗ₖ U₂) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (R₂₁ - X2)) * (U₁ ⊗ₖ U₂)ᴴ by
        rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU₁2],
      applyOp_mul, applyOp_mul, ← applyOp_mul (U₁ ⊗ₖ U₂)ᴴ (U₁ ⊗ₖ U₂), hU12_iso, applyOp_one,
      norm_applyOp_of_isometry hU12_iso]
    exact hX2_close
  refine ⟨hU₁1, hU₁2, hU₂1, hU₂2, hU₁R0, hU₂R0, hR11_rot, hR21_rot, ?_⟩
  -- Bullet 2: use chsh_approx_pair + Claim 2.3 on (1 ⊗ HG) ψ'
  let A₀ := R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
  let A₁ := R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
  let B₀ := (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀
  let B₁ := (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁
  obtain ⟨hA0_ap, hA1_ap⟩ := chsh_approx_pair hψ hR₁₀ hR₁₁ hR₂₀ hR₂₁ hγ hwin
  have hB_diff_scaled :
      ‖applyOp ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (R₂₁ - X2))) ψ‖ ≤ 18 * Real.sqrt γ := by
    rw [applyOp_smul, norm_smul]
    have hnn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    nlinarith [inv_sqrt_two_norm_le, hX2_close,
      norm_nonneg (applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (R₂₁ - X2)) ψ)]
  have hkr_subL (M N : Matrix ι₁ ι₁ ℂ) : (M - N) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) = M ⊗ₖ 1 - N ⊗ₖ 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]; ring
  have hkr_subR (M N : Matrix ι₂ ι₂ ℂ) : (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (M - N) = 1 ⊗ₖ M - 1 ⊗ₖ N := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]; ring
  have hZ_stab_orig :
      ‖applyOp (R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ -
        applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ
          ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (R₂₀ + X2))) ψ‖ ≤ 46 * Real.sqrt γ := by
    have hdecomp :
        applyOp (R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ -
          applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ
            ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (R₂₀ + X2))) ψ =
        applyOp (A₀ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) ψ +
          applyOp ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
            ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (R₂₁ - X2))) ψ := by
      simp only [A₀, B₀, B₁, hkr_subR, kronecker_smul, kronecker_add, applyOp_sub, applyOp_smul,
        applyOp_add, smul_add, smul_sub]
      abel
    rw [hdecomp]
    have hnn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    linarith [norm_add_le
      (applyOp (A₀ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) ψ)
      (applyOp ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (R₂₁ - X2))) ψ)]
  have hX_stab_orig :
      ‖applyOp (X1 ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ -
        applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ
          ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (R₂₀ - X2))) ψ‖ ≤ 46 * Real.sqrt γ := by
    have hdecomp :
        applyOp (X1 ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ -
          applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ
            ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (R₂₀ - X2))) ψ =
        -applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ +
          applyOp (A₁ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ψ -
          applyOp ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
            ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (R₂₁ - X2))) ψ := by
      rw [kronecker_smul, hkr_subL, hkr_subR, hkr_subR]
      simp only [A₁, B₀, B₁, applyOp_sub, applyOp_smul, smul_sub]
      abel
    rw [hdecomp]
    have hnn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    have htri1 := norm_sub_le
      (-applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ +
        applyOp (A₁ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ψ)
      (applyOp ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (R₂₁ - X2))) ψ)
    have htri2 := norm_add_le
      (-applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ)
      (applyOp (A₁ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ψ)
    rw [norm_neg] at htri2
    linarith
  -- Rotate by (U₁ ⊗ U₂) then (1 ⊗ (HG ⊗ 1)) and reindex to (Bool × Bool) × (L₁ × L₂)
  let e := Equiv.prodProdProdComm Bool L₁ Bool L₂
  let HG_ext : Matrix ((Bool × L₁) × (Bool × L₂)) ((Bool × L₁) × (Bool × L₂)) ℂ :=
    (1 : Matrix (Bool × L₁) (Bool × L₁) ℂ) ⊗ₖ (chshHGMatrix ⊗ₖ (1 : Matrix L₂ L₂ ℂ))
  have hHG_refl : IsReflection HG_ext :=
    (IsReflection.one (ι := Bool × L₁)).kronecker
      (chshHGMatrix_isReflection.kronecker (IsReflection.one (ι := L₂)))
  let φ_epr : EuclideanSpace ℂ ((Bool × Bool) × (L₁ × L₂)) :=
    reindexVec e (applyOp HG_ext ψ')
  have hφ_epr : ‖φ_epr‖ = 1 := by
    rw [norm_reindexVec, norm_applyOp_reflection hHG_refl, norm_applyOp_of_isometry hU12_iso, hψ]
  have hpauli_reindex (M : Matrix Bool Bool ℂ) (v : EuclideanSpace ℂ ((Bool × L₁) × (Bool × L₂))) :
      applyOp ((M ⊗ₖ M) ⊗ₖ (1 : Matrix (L₁ × L₂) (L₁ × L₂) ℂ)) (reindexVec e v) =
        reindexVec e (applyOp ((M ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ (M ⊗ₖ (1 : Matrix L₂ L₂ ℂ))) v) := by
    ext ⟨⟨a, b⟩, ⟨l1, l2⟩⟩
    simp only [applyOp_apply, reindexVec_apply, mulVec, dotProduct]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hL :
        ∑ p : Bool × Bool, ∑ q : L₁ × L₂,
            (((M ⊗ₖ M) ⊗ₖ (1 : Matrix (L₁ × L₂) (L₁ × L₂) ℂ)) ((a, b), (l1, l2)) (p, q)) *
              v.ofLp (e.symm (p, q)) =
          ∑ a' : Bool, ∑ b' : Bool, M a a' * M b b' * v.ofLp ((a', l1), (b', l2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single (l1, l2)]
      · simp [kroneckerMap_apply, e]
      · intro q _ hq
        rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq), mul_zero, zero_mul]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have hR :
        ∑ p1 : Bool × L₁, ∑ p2 : Bool × L₂,
            (((M ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ (M ⊗ₖ (1 : Matrix L₂ L₂ ℂ)))
              (e.symm ((a, b), (l1, l2))) (p1, p2)) * v.ofLp (p1, p2) =
          ∑ a' : Bool, ∑ b' : Bool, M a a' * M b b' * v.ofLp ((a', l1), (b', l2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single l1]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single l2]
        · simp [kroneckerMap_apply, e]
        · intro l2' _ hl2'
          simp [kroneckerMap_apply, e, Ne.symm hl2']
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro l1' _ hl1'
        refine Finset.sum_eq_zero fun p2 _ => ?_
        simp [kroneckerMap_apply, e, Ne.symm hl1']
      · intro hn; exact absurd (Finset.mem_univ _) hn
    exact hL.trans hR.symm
  have hstab_epr (P : Matrix Bool Bool ℂ) (X_l : Matrix ι₁ ι₁ ℂ) (B_r : Matrix ι₂ ι₂ ℂ)
      (hX_l : IsReflection X_l)
      (hU1_P : U₁ * X_l * U₁ᴴ = P ⊗ₖ (1 : Matrix L₁ L₁ ℂ))
      (hU2_B : U₂ * B_r * U₂ᴴ = (chshHGMatrix * P * chshHGMatrix) ⊗ₖ (1 : Matrix L₂ L₂ ℂ))
      (hstab_orig : ‖applyOp (X_l ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ -
        applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B_r) ψ‖ ≤ 46 * Real.sqrt γ) :
      ‖applyOp ((P ⊗ₖ P) ⊗ₖ (1 : Matrix (L₁ × L₂) (L₁ × L₂) ℂ)) φ_epr - φ_epr‖ ≤
        46 * Real.sqrt γ := by
    have hconj_eq :
        ((P ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ (P ⊗ₖ (1 : Matrix L₂ L₂ ℂ))) * HG_ext * (U₁ ⊗ₖ U₂) =
          HG_ext * (U₁ ⊗ₖ U₂) * (X_l ⊗ₖ B_r) := by
      have hU2_rhs :
          (P ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * (chshHGMatrix ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * U₂ =
            (chshHGMatrix ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * U₂ * B_r := by
        calc (P ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * (chshHGMatrix ⊗ₖ 1) * U₂
            = ((chshHGMatrix * chshHGMatrix * P * chshHGMatrix) ⊗ₖ 1) * U₂ := by
              rw [chshHGMatrix_isReflection.mul_self, Matrix.one_mul, ← mul_kronecker_mul,
                Matrix.mul_one]
          _ = (chshHGMatrix ⊗ₖ 1) * ((chshHGMatrix * P * chshHGMatrix) ⊗ₖ 1) * U₂ := by
              rw [← mul_kronecker_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (chshHGMatrix ⊗ₖ 1) * (U₂ * B_r * (U₂ᴴ * U₂)) := by
              rw [← hU2_B]; simp only [Matrix.mul_assoc]
          _ = (chshHGMatrix ⊗ₖ 1) * U₂ * B_r := by
              rw [hU₂1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hU1_rhs : (P ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * U₁ = U₁ * X_l := by
        rw [← hU1_P, Matrix.mul_assoc, hU₁1, Matrix.mul_one]
      have hL1 : ((P ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ (P ⊗ₖ (1 : Matrix L₂ L₂ ℂ))) * HG_ext *
          (U₁ ⊗ₖ U₂) = ((P ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * U₁) ⊗ₖ
          ((P ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * (chshHGMatrix ⊗ₖ 1) * U₂) := by
        simp only [HG_ext, ← mul_kronecker_mul, Matrix.mul_one]
      have hR1 : HG_ext * (U₁ ⊗ₖ U₂) * (X_l ⊗ₖ B_r) =
          (U₁ * X_l) ⊗ₖ ((chshHGMatrix ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * U₂ * B_r) := by
        simp only [HG_ext, ← mul_kronecker_mul, Matrix.one_mul]
      rw [hL1, hR1, hU1_rhs, hU2_rhs]
    rw [show φ_epr = reindexVec e (applyOp HG_ext ψ') from rfl, hpauli_reindex, ← reindexVec_sub,
      norm_reindexVec, show ψ' = applyOp (U₁ ⊗ₖ U₂) ψ from rfl, ← applyOp_mul, ← applyOp_mul,
      ← applyOp_mul, hconj_eq, applyOp_mul (HG_ext * (U₁ ⊗ₖ U₂)), ← applyOp_map_sub]
    have hHU_iso : (HG_ext * (U₁ ⊗ₖ U₂))ᴴ * (HG_ext * (U₁ ⊗ₖ U₂)) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc HG_extᴴ HG_ext,
        hHG_refl.conjTranspose_mul_self, Matrix.one_mul, hU12_iso]
    rw [norm_applyOp_of_isometry hHU_iso,
      show X_l ⊗ₖ B_r = (X_l ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B_r) by
        rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      applyOp_mul, norm_applyOp_sub_reflection_eq (hX_l.kronecker (IsReflection.one (ι := ι₂))),
      norm_sub_rev]
    exact hstab_orig
  have hZ_epr := hstab_epr pauliZ R₁₀ ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (R₂₀ + X2)) hR₁₀ hU₁R0
    (by rw [chshHGMatrix_conj_pauliZ, smul_kronecker, add_kronecker, ← hU₂R0, ← hUX2,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul])
    hZ_stab_orig
  have hX_epr := hstab_epr pauliX X1 ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (R₂₀ - X2))
    (polarBasisXBar_isReflection R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀) hUX1
    (by
      have hsub : (pauliZ - pauliX) ⊗ₖ (1 : Matrix L₂ L₂ ℂ) = pauliZ ⊗ₖ 1 - pauliX ⊗ₖ 1 := by
        ext ⟨a, k⟩ ⟨b, l⟩; simp [kroneckerMap_apply]; split_ifs <;> ring
      rw [chshHGMatrix_conj_pauliX, smul_kronecker, hsub, ← hU₂R0, ← hUX2,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul])
    hX_stab_orig
  obtain ⟨ψ_hat, hψ_hat, hclose⟩ := epr_state_stabilized hφ_epr hX_epr hZ_epr
  refine ⟨ψ_hat, hψ_hat, ?_⟩
  have htarget_eq :
      applyOp HG_ext (reindexVec e.symm (tensorVec bell ψ_hat)) =
        reindexVec e.symm
          (tensorVec (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ chshHGMatrix) bell) ψ_hat) := by
    ext ⟨⟨a, l1⟩, ⟨b, l2⟩⟩
    simp only [HG_ext, applyOp_apply, reindexVec_apply, mulVec, dotProduct]
    conv_lhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (a, l1)]
    · rw [Fintype.sum_prod_type]
      simp only [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, e]
      rw [Finset.sum_comm, Finset.sum_eq_single l2]
      · simp only [Matrix.one_apply_eq, mul_one, Equiv.symm_symm, Equiv.prodProdProdComm_apply,
          tensorVec_apply, applyOp_apply, mulVec, dotProduct]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        symm
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b' _ => by simp [kroneckerMap_apply]
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => by simp [kroneckerMap_apply, Ne.symm ha']
        · intro hn; exact absurd (Finset.mem_univ a) hn
      · intro l2' _ hl2'
        refine Finset.sum_eq_zero fun b' _ => by simp [Ne.symm hl2']
      · intro hn; exact absurd (Finset.mem_univ l2) hn
    · intro p1 _ hp1
      refine Finset.sum_eq_zero fun p2 _ => ?_
      rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp1), zero_mul, zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hHG_cancel :
      applyOp HG_ext (applyOp HG_ext (reindexVec e.symm (tensorVec bell ψ_hat))) =
        reindexVec e.symm (tensorVec bell ψ_hat) := by
    rw [← applyOp_mul, hHG_refl.mul_self, applyOp_one]
  rw [← htarget_eq, ← norm_applyOp_reflection hHG_refl, applyOp_map_sub, hHG_cancel,
    ← norm_reindexVec e, reindexVec_sub]
  have hre_cancel : reindexVec e (reindexVec e.symm (tensorVec bell ψ_hat)) =
      tensorVec bell ψ_hat := by
    ext p; simp [reindexVec_apply]
  rw [hre_cancel]
  exact hclose

/-- Hadamard-basis stabilizer bound for a near-optimal CHSH strategy (used in Theorem 3.2,
Eq. `(\ref{e:hadamardstabilizedEPR})`):
for `b ∈ {false, true}` (`±1` sign),
`‖((1/√2)(R₁₀ + (-1)^b X̄₁) ⊗ R₂_b) |ψ⟩ - |ψ⟩‖ ≤ 23 √γ`. -/
theorem chsh_hadamard_stabilizer {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ψ : EuclideanSpace ℂ (ι₁ × ι₂)} (hψ : ‖ψ‖ = 1)
    {R₁₀ R₁₁ : Matrix ι₁ ι₁ ℂ} {R₂₀ R₂₁ : Matrix ι₂ ι₂ ℂ}
    (hR₁₀ : IsReflection R₁₀) (hR₁₁ : IsReflection R₁₁)
    (hR₂₀ : IsReflection R₂₀) (hR₂₁ : IsReflection R₂₁)
    (hbal₁₀ : HasBalancedEigenspaces R₁₀)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hwin : Real.cos (Real.pi / 8) ^ 2 - γ ≤ chshWinProb ψ R₁₀ R₁₁ R₂₀ R₂₁) (b : Bool) :
    let X1 := polarBasisXBar R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
    let H_b : Matrix ι₁ ι₁ ℂ :=
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (R₁₀ + (if b then (-1 : ℂ) else 1) • X1)
    let R2_b : Matrix ι₂ ι₂ ℂ := if b then R₂₁ else R₂₀
    ‖applyOp (H_b ⊗ₖ R2_b) ψ - ψ‖ ≤ 23 * Real.sqrt γ := by
  dsimp only
  set X1 := polarBasisXBar R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀
  set H_b : Matrix ι₁ ι₁ ℂ :=
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (R₁₀ + (if b then (-1 : ℂ) else 1) • X1)
  set R2_b : Matrix ι₂ ι₂ ℂ := if b then R₂₁ else R₂₀
  have hR2b : IsReflection R2_b := by cases b <;> assumption
  let A₀ := R₁₀ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
  let A₁ := R₁₁ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
  let B₀ := (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₀
  let B₁ := (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R₂₁
  obtain ⟨hA0_ap, hA1_ap⟩ := chsh_approx_pair hψ hR₁₀ hR₁₁ hR₂₀ hR₂₁ hγ hwin
  obtain ⟨hantiA, _⟩ := chsh_anticomm_both hψ hR₁₀ hR₁₁ hR₂₀ hR₂₁ hγ hwin
  have hX1_close : ‖applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ‖ ≤ 24 * Real.sqrt γ :=
    le_trans (norm_sub_polarBasisXBar_left_le R₁₀ R₁₁ hR₁₀ hR₁₁ hbal₁₀ ψ) hantiA
  have hcc : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [show H_b ⊗ₖ R2_b = ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R2_b) * (H_b ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    applyOp_mul,
    norm_applyOp_sub_reflection_eq ((IsReflection.one (ι := ι₁)).kronecker hR2b)]
  have hdecomp :
      applyOp (H_b ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ - applyOp ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ R2_b) ψ =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
          (applyOp (A₀ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) ψ +
            (if b then (-1 : ℂ) else 1) •
              (applyOp (A₁ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ψ -
                applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ)) := by
    have hsubA : (R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) = A₁ - X1 ⊗ₖ 1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_kronecker, ← neg_one_smul ℂ X1,
        smul_kronecker, neg_one_smul]
    have hneg_kr (M : Matrix ι₁ ι₁ ℂ) : (-M) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) = -(M ⊗ₖ 1) := by
      rw [← neg_one_smul ℂ M, smul_kronecker, neg_one_smul]
    have hcc2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [sq]; exact hcc
    cases b
    · simp only [H_b, R2_b, A₀, A₁, B₀, B₁, hsubA, Bool.false_eq_true, ↓reduceIte,
        smul_kronecker, add_kronecker, applyOp_smul, applyOp_add, applyOp_sub, one_smul,
        smul_add, smul_sub, smul_smul, hcc]
      ext p
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring_nf; rw [hcc2]; ring
    · simp only [H_b, R2_b, A₀, A₁, B₀, B₁, hsubA, ↓reduceIte, neg_one_smul, smul_kronecker,
        add_kronecker, hneg_kr, applyOp_smul, applyOp_add, applyOp_sub, applyOp_neg,
        smul_add, smul_sub, smul_neg, smul_smul, hcc]
      ext p
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring_nf; rw [hcc2]; ring
  rw [hdecomp, norm_smul]
  have hsign : ‖(if b then (-1 : ℂ) else 1)‖ = 1 := by cases b <;> simp
  have hinner :
      ‖applyOp (A₀ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) ψ +
        (if b then (-1 : ℂ) else 1) •
          (applyOp (A₁ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ψ -
            applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ)‖ ≤
        (34 / 10 + 34 / 10 + 24 : ℝ) * Real.sqrt γ := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, hsign, one_mul]
    have hsub := norm_sub_le
      (applyOp (A₁ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ψ)
      (applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ)
    linarith [hA0_ap, hA1_ap, hX1_close]
  have hnn : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  nlinarith [inv_sqrt_two_norm_le, hinner, norm_nonneg
    (applyOp (A₀ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) ψ +
      (if b then (-1 : ℂ) else 1) •
        (applyOp (A₁ - (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ψ -
          applyOp ((R₁₁ - X1) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ψ))]

end Papers.arxiv_1610_00771


