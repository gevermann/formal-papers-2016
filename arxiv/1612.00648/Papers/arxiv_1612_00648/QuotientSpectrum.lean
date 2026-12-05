module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua You, Man Yang, JInxi Li, Liyong Ren,
   "Spectrum of a class of matrices and its applications", arXiv:1612.00648,
   https://arxiv.org/abs/1612.00648. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Quotient Matrices, Equitable Block Spectra, and Symmetric Eigenvalue Interlacing

Formalizes Section 3 (excluding the concrete graph examples in `Examples.lean`) of Lihua You,
Man Yang, Jinxi Li, and Liyong Ren, *Spectrum of a class of matrices and its applications*,
arXiv:1612.00648, in Lean under standard Lean axioms: block quotient matrices and equitable
partitions, eigenvector lifting and characteristic polynomial divisibility, affine all-ones block
matrices (`M_{ii} = l_i J + p_i I`, `M_{ij} = s_{ij} J`) with full complex root multiplicities,
formal statement and unconditional resolution of the equitable quotient largest-eigenvalue
conjecture, Haemers's descending interlacing and tight-interlacing equitability theorem, and the
symmetric quotient-spectrum theorem with counterexamples refuting its literal converse and sharp
repairs.

## Main declarations

- `quotientMatrix`, `sigmaQuotientMatrix`, `IsEquitableBlockPartition`, `IsEquitableSigmaBlocks`.
- `IsEquitableBlockPartition.charpoly_quotientMatrix_dvd`, `mulVec_comp_eq_smul`,
  `mulVec_map_complex_comp_eq_smul`, `realSpectralRadius_quotientMatrix_le`.
- `affineOnesBlocks`, `affineOnesBlockMatrix`, `charpoly_affineOnesBlockMatrix`,
  `roots_charpoly_map_complex_affineOnesBlockMatrix`,
  `realSpectralRadius_affineOnesBlockMatrix_eq_of_abs_le`.
- `EquitableQuotientSpectralRadiusConjecture`, `equitableQuotientSpectralRadiusConjecture_holds`,
  `IsEquitableBlockPartition.realSpectralRadius_quotientMatrix_eq`,
  `IsEquitableBlockPartition.sSup_spectrum_quotientMatrix_eq`.
- `InterlacesDesc`, `TightlyInterlacesDesc`, `TightlyInterlacesDescPos`, `normalizedCharMatrix`,
  `symmetrizedQuotientMatrix`, `quotientEigenvaluesDesc`, `interlacesDesc_quotientEigenvaluesDesc`,
  `isEquitableBlockPartition_of_tightlyInterlacesDesc`,
  `exists_isSymm_quotient_eigenvalues_mem_not_equitable`,
  `exists_connected_simpleGraph_quotient_eigenvalues_mem_not_equitable`,
  `isEquitableBlockPartition_iff_mul_normalizedCharMatrix`,
  `isEquitableBlockPartition_iff_trace_sq_eq`,
  `isEquitableBlockPartition_iff_exists_blockConst_eigenvectors`.

## Source correspondence

- `\label{defn31}`, `\label{eq31}`: `quotientMatrix`, `sigmaQuotientMatrix`,
  `IsEquitableBlockPartition`, `IsEquitableSigmaBlocks`.
- `\label{lem32}`: `IsEquitableBlockPartition.mulVec_comp_eq_smul`,
  `charpoly_quotientMatrix_dvd`, `mem_spectrum_complex`.
- `\label{lem34}`, `\label{lem32}` (affine all-ones blocks): `affineOnesBlocks`,
  `affineOnesBlockMatrix`, `charpoly_affineOnesBlockMatrix`,
  `roots_charpoly_map_complex_affineOnesBlockMatrix`,
  `realSpectralRadius_affineOnesBlockMatrix_eq_of_abs_le`.
- `\label{con31}`: `EquitableQuotientSpectralRadiusConjecture`,
  `equitableQuotientSpectralRadiusConjecture_holds`,
  `IsEquitableBlockPartition.realSpectralRadius_quotientMatrix_eq`.
- `\label{lem33}`: `InterlacesDesc`, `TightlyInterlacesDesc`, `TightlyInterlacesDescPos`,
  `interlacesDesc_quotientEigenvaluesDesc`, `isEquitableBlockPartition_of_tightlyInterlacesDesc`.
- `\label{thm34}`: `IsEquitableBlockPartition.quotientEigenvaluesDesc_mem_spectrum`,
  `exists_isSymm_quotient_eigenvalues_mem_not_equitable`,
  `exists_connected_simpleGraph_quotient_eigenvalues_mem_not_equitable`,
  `isEquitableBlockPartition_iff_mul_normalizedCharMatrix`,
  `isEquitableBlockPartition_iff_trace_sq_eq`,
  `isEquitableBlockPartition_iff_exists_blockConst_eigenvectors`.

## Formalization Notes

In `arXiv:1612.00648v1`, the converse of `\label{thm34}` claims that if all eigenvalues of `B(M)`
for a symmetric block matrix `M` are eigenvalues of `M`, then `B(M)` is equitable. Both a `4 × 4`
diagonal symmetric matrix (`exists_isSymm_quotient_eigenvalues_mem_not_equitable`) and the
connected `6`-cycle (`exists_connected_simpleGraph_quotient_eigenvalues_mem_not_equitable`) satisfy
`B(M).charpoly ∣ M.charpoly` with non-equitable partition; exact equivalences hold via
block-constant eigenvectors or `trace (Uᵀ * (M * M) * U) = trace (S * S)`.
-/

@[expose] public section

open scoped Polynomial Matrix InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_1612_00648

/-! ### 1. Block Matrices, Average-Row-Sum Quotient Matrices, and Equitable Partitions -/

section SigmaQuotient

variable {I : Type*} {β : I → Type*} [∀ i, Fintype (β i)]

/-- The **sigma-block quotient matrix** of `B : ∀ i j : I, Matrix (β i) (β j) ℝ`. -/
noncomputable def sigmaQuotientMatrix (B : ∀ i j : I, Matrix (β i) (β j) ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ (∑ x : β i, ∑ y : β j, B i j x y) / (Fintype.card (β i) : ℝ)

theorem sigmaQuotientMatrix_def (B : ∀ i j : I, Matrix (β i) (β j) ℝ) :
    sigmaQuotientMatrix B =
      Matrix.of fun i j ↦ (∑ x : β i, ∑ y : β j, B i j x y) / (Fintype.card (β i) : ℝ) := rfl

@[simp, grind =]
theorem sigmaQuotientMatrix_apply (B : ∀ i j : I, Matrix (β i) (β j) ℝ) (i j : I) :
    sigmaQuotientMatrix B i j =
      (∑ x : β i, ∑ y : β j, B i j x y) / (Fintype.card (β i) : ℝ) := rfl

/-- Dependent block equitability predicate: nonempty fibers and constant row sum per block. -/
def IsEquitableSigmaBlocks (B : ∀ i j : I, Matrix (β i) (β j) ℝ) : Prop :=
  (∀ i : I, Nonempty (β i)) ∧
    ∀ (i j : I) (x₁ x₂ : β i), ∑ y : β j, B i j x₁ y = ∑ y : β j, B i j x₂ y

theorem isEquitableSigmaBlocks_def (B : ∀ i j : I, Matrix (β i) (β j) ℝ) :
    IsEquitableSigmaBlocks B ↔ (∀ i : I, Nonempty (β i)) ∧
      ∀ (i j : I) (x₁ x₂ : β i), ∑ y : β j, B i j x₁ y = ∑ y : β j, B i j x₂ y := Iff.rfl

end SigmaQuotient

section QuotientMatrix

variable {V I : Type*} [Fintype V] [DecidableEq I]

/-- The **average-row-sum quotient matrix** `B(M)` for `π : V → I` and `M : Matrix V V ℝ`. -/
noncomputable def quotientMatrix (π : V → I) (M : Matrix V V ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦
    (∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u v) /
      ((Finset.univ.filter (fun u : V ↦ π u = i)).card : ℝ)

theorem quotientMatrix_def (π : V → I) (M : Matrix V V ℝ) :
    quotientMatrix π M = Matrix.of fun i j ↦
      (∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u v) /
        ((Finset.univ.filter (fun u : V ↦ π u = i)).card : ℝ) := rfl

@[simp, grind =]
theorem quotientMatrix_apply (π : V → I) (M : Matrix V V ℝ) (i j : I) :
    quotientMatrix π M i j =
      (∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u v) /
        ((Finset.univ.filter (fun u : V ↦ π u = i)).card : ℝ) := rfl

private lemma filter_sigma_fst_card {β : I → Type*} [Fintype I] [∀ i, Fintype (β i)] (i : I) :
    (Finset.univ.filter (fun u : Σ a : I, β a ↦ u.1 = i)).card = Fintype.card (β i) := by
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro a _ hai; simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_filter_sigma_fst {β : I → Type*} [Fintype I] [∀ i, Fintype (β i)]
    {α : Type*} [AddCommMonoid α] (i : I) (f : (Σ a : I, β a) → α) :
    ∑ u ∈ Finset.univ.filter (fun u : Σ a : I, β a ↦ u.1 = i), f u = ∑ x : β i, f ⟨i, x⟩ := by
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro a _ hai; simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The quotient matrix of `Matrix.fromSigmaBlocks B` along `Sigma.fst` is `sigmaQuotientMatrix B`.
-/
@[simp]
theorem quotientMatrix_fromSigmaBlocks {β : I → Type*} [Fintype I] [∀ i, Fintype (β i)]
    (B : ∀ i j : I, Matrix (β i) (β j) ℝ) :
    quotientMatrix Sigma.fst (Matrix.fromSigmaBlocks B) = sigmaQuotientMatrix B := by
  ext i j; simp only [quotientMatrix_apply, sigmaQuotientMatrix_apply, filter_sigma_fst_card]
  congr 1; rw [sum_filter_sigma_fst]
  exact Finset.sum_congr rfl fun x _ ↦ sum_filter_sigma_fst j _

/-- Canonical equivalence `(Σ i : I, {u : V // π u = i}) ≃ V` decomposing `V` into `π`-fibers. -/
def sigmaFiberEquiv (π : V → I) : (Σ i : I, {u : V // π u = i}) ≃ V := Equiv.sigmaFiberEquiv π

/-- Expressing `quotientMatrix π M` as the `sigmaQuotientMatrix` of the fiber blocks of `M`. -/
theorem quotientMatrix_eq_sigmaQuotientMatrix_fiber (π : V → I) (M : Matrix V V ℝ) :
    quotientMatrix π M = sigmaQuotientMatrix (fun i j : I ↦
      Matrix.of fun (x : {u : V // π u = i}) (y : {v : V // π v = j}) ↦ M x.1 y.1) := by
  ext i j
  simp only [quotientMatrix_apply, sigmaQuotientMatrix_apply, Matrix.of_apply, Fintype.card_subtype]
  congr 1
  have h1 : ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = i),
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u v =
      ∑ x : {u : V // π u = i}, ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M x.1 v :=
    (Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [h1]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact (Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- A partition `π : V → I` is an **equitable block partition** of `M : Matrix V V ℝ` if every
block is nonempty and for each `i, j : I`, all rows in block `i` have equal sum in block `j`. -/
def IsEquitableBlockPartition (π : V → I) (M : Matrix V V ℝ) : Prop :=
  Function.Surjective π ∧ ∀ (i j : I) (u₁ u₂ : V), π u₁ = i → π u₂ = i →
    ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u₁ v =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u₂ v

theorem isEquitableBlockPartition_def (π : V → I) (M : Matrix V V ℝ) :
    IsEquitableBlockPartition π M ↔ Function.Surjective π ∧
      ∀ (i j : I) (u₁ u₂ : V), π u₁ = i → π u₂ = i →
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u₁ v =
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u₂ v := Iff.rfl

/-- Equivalence with `Function.Surjective π ∧ Matrix.IsEquitablePartition π (quotientMatrix π M) M`.
-/
@[simp, grind =]
theorem isEquitableBlockPartition_iff_isEquitablePartition (π : V → I) (M : Matrix V V ℝ) :
    IsEquitableBlockPartition π M ↔
      Function.Surjective π ∧ Matrix.IsEquitablePartition π (quotientMatrix π M) M := by
  refine ⟨fun ⟨hπ, hconst⟩ ↦ ⟨hπ, fun u j ↦ ?_⟩, fun ⟨hπ, heq⟩ ↦ ⟨hπ, fun i j u₁ u₂ hu₁ hu₂ ↦ ?_⟩⟩
  · set S := Finset.univ.filter (fun u' : V ↦ π u' = π u)
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u, huS⟩).ne'
    have hsum : ∑ u' ∈ S, ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u' v =
        (S.card : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u v := by
      rw [Finset.sum_congr rfl fun u' hu' ↦ hconst (π u) j u' u (Finset.mem_filter.mp hu').2 rfl,
        Finset.sum_const, nsmul_eq_mul]
    rw [quotientMatrix_apply, hsum, mul_div_cancel_left₀ _ hcard_ne]
  · rw [heq u₁ j, heq u₂ j, hu₁, hu₂]

/-- Under a surjective partition `π`, any `Q` with `Matrix.IsEquitablePartition π Q M` equals
`quotientMatrix π M`. -/
theorem quotientMatrix_eq_of_isEquitablePartition {π : V → I} (hπ : Function.Surjective π)
    {Q : Matrix I I ℝ} {M : Matrix V V ℝ} (hQ : Matrix.IsEquitablePartition π Q M) :
    quotientMatrix π M = Q := by
  ext i j; obtain ⟨u₀, hu₀⟩ := hπ i
  set S := Finset.univ.filter (fun u : V ↦ π u = i)
  have huS : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u₀, huS⟩).ne'
  have hsum : ∑ u ∈ S, ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = j), M u v =
      (S.card : ℝ) * Q i j := by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [hQ u j, (Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [quotientMatrix_apply, hsum, mul_div_cancel_left₀ _ hcard_ne]

theorem IsEquitableBlockPartition.surjective {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) : Function.Surjective π := h.1

theorem IsEquitableBlockPartition.isEquitablePartition {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) : Matrix.IsEquitablePartition π (quotientMatrix π M) M :=
  (isEquitableBlockPartition_iff_isEquitablePartition π M).mp h |>.2

/-- `IsEquitableSigmaBlocks B` holds iff `Sigma.fst` is equitable for `Matrix.fromSigmaBlocks B`. -/
@[simp, grind =]
theorem isEquitableSigmaBlocks_iff_fromSigmaBlocks {β : I → Type*} [Fintype I]
    [∀ i, Fintype (β i)] (B : ∀ i j : I, Matrix (β i) (β j) ℝ) :
    IsEquitableSigmaBlocks B ↔
      IsEquitableBlockPartition Sigma.fst (Matrix.fromSigmaBlocks B) := by
  refine ⟨fun ⟨hne, hrow⟩ ↦ ⟨fun i ↦ let ⟨x⟩ := hne i; ⟨⟨i, x⟩, rfl⟩, ?_⟩,
    fun ⟨hπ, hrow⟩ ↦ ⟨fun i ↦ let ⟨u, hu⟩ := hπ i; ⟨hu ▸ u.2⟩, fun i j x₁ x₂ ↦ ?_⟩⟩
  · intro i j u₁ u₂ ha₁ ha₂
    rcases u₁ with ⟨a₁, x₁⟩; rcases u₂ with ⟨a₂, x₂⟩
    dsimp only at ha₁ ha₂; subst ha₁; subst ha₂
    rw [sum_filter_sigma_fst, sum_filter_sigma_fst]; exact hrow _ _ x₁ x₂
  · simpa only [sum_filter_sigma_fst, Matrix.fromSigmaBlocks_apply] using
      hrow i j ⟨i, x₁⟩ ⟨i, x₂⟩ rfl rfl

end QuotientMatrix

/-! ### 2. Eigenvalue and Eigenvector Lifting for Equitable Quotient Matrices -/

section EquitableSpectrum

private lemma isEquitablePartition_map_complex {V I : Type*} [Fintype V] [DecidableEq I]
    {π : V → I} {Q : Matrix I I ℝ} {M : Matrix V V ℝ} (h : Matrix.IsEquitablePartition π Q M) :
    Matrix.IsEquitablePartition π (Q.map Complex.ofRealHom) (M.map Complex.ofRealHom) :=
  fun u b ↦ by
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe]; rw [← Complex.ofReal_sum, h u b]

section MulVecLift

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

/-- Lifting `y : I → ℝ` along an equitable partition intertwines `quotientMatrix π M` with `M`. -/
theorem IsEquitableBlockPartition.mulVec_comp {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) (y : I → ℝ) :
    M *ᵥ (y ∘ π) = ((quotientMatrix π M) *ᵥ y) ∘ π := h.isEquitablePartition.mulVec_comp y

/-- **Real eigenvector lift**: if `quotientMatrix π M *ᵥ y = μ • y` (`y ≠ 0`), then `y ∘ π` is a
nonzero real eigenvector of `M` for `μ`. -/
theorem IsEquitableBlockPartition.mulVec_comp_eq_smul {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) {y : I → ℝ} {μ : ℝ}
    (hy : y ≠ 0) (heig : quotientMatrix π M *ᵥ y = μ • y) :
    y ∘ π ≠ 0 ∧ M *ᵥ (y ∘ π) = μ • (y ∘ π) :=
  ⟨fun h0 ↦ hy (funext fun i ↦ let ⟨u, hu⟩ := h.surjective i; hu ▸ congrFun h0 u),
   by rw [h.mulVec_comp y, heig]; rfl⟩

/-- Lifting `y : I → ℂ` along an equitable partition intertwines the complexified matrices. -/
theorem IsEquitableBlockPartition.mulVec_map_complex_comp {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) (y : I → ℂ) :
    (M.map Complex.ofRealHom) *ᵥ (y ∘ π) =
      (((quotientMatrix π M).map Complex.ofRealHom) *ᵥ y) ∘ π :=
  (isEquitablePartition_map_complex h.isEquitablePartition).mulVec_comp y

/-- **Complex eigenvector lift**: if `(quotientMatrix π M).map Complex.ofRealHom *ᵥ y = μ • y`
(`y ≠ 0`), then `y ∘ π` is a nonzero complex eigenvector of `M.map Complex.ofRealHom` for `μ`. -/
theorem IsEquitableBlockPartition.mulVec_map_complex_comp_eq_smul {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) {y : I → ℂ} {μ : ℂ}
    (hy : y ≠ 0) (heig : (quotientMatrix π M).map Complex.ofRealHom *ᵥ y = μ • y) :
    y ∘ π ≠ 0 ∧ (M.map Complex.ofRealHom) *ᵥ (y ∘ π) = μ • (y ∘ π) :=
  ⟨fun h0 ↦ hy (funext fun i ↦ let ⟨u, hu⟩ := h.surjective i; hu ▸ congrFun h0 u),
   by rw [h.mulVec_map_complex_comp y, heig]; rfl⟩

/-- Spectral radius monotonicity for an equitable partition:
`(quotientMatrix π M).realSpectralRadius ≤ M.realSpectralRadius`. -/
theorem IsEquitableBlockPartition.realSpectralRadius_quotientMatrix_le {π : V → I}
    {M : Matrix V V ℝ} (h : IsEquitableBlockPartition π M) :
    (quotientMatrix π M).realSpectralRadius ≤ M.realSpectralRadius := by
  classical
  have hof : ENNReal.ofReal (quotientMatrix π M).realSpectralRadius ≤
      ENNReal.ofReal M.realSpectralRadius := by
    rw [(quotientMatrix π M).ofReal_realSpectralRadius_eq, M.ofReal_realSpectralRadius_eq,
      spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ ?_ le_rfl
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
    exact (isEquitablePartition_map_complex h.isEquitablePartition).isRoot_charpoly h.surjective hμ
  exact (ENNReal.ofReal_le_ofReal_iff M.realSpectralRadius_nonneg).mp hof

end MulVecLift

section CharpolyAndSpectrum

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- **Characteristic polynomial divisibility over `ℝ`** for an equitable block partition. -/
theorem IsEquitableBlockPartition.charpoly_quotientMatrix_dvd {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) : (quotientMatrix π M).charpoly ∣ M.charpoly :=
  h.isEquitablePartition.charpoly_dvd h.surjective

/-- **Characteristic polynomial divisibility over `ℂ`** for an equitable block partition. -/
theorem IsEquitableBlockPartition.charpoly_map_complex_dvd {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) :
    ((quotientMatrix π M).map Complex.ofRealHom).charpoly ∣ (M.map Complex.ofRealHom).charpoly :=
  (isEquitablePartition_map_complex h.isEquitablePartition).charpoly_dvd h.surjective

/-- **Real spectrum inclusion** for an equitable block partition. -/
theorem IsEquitableBlockPartition.mem_spectrum_real {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (quotientMatrix π M)) :
    μ ∈ spectrum ℝ M := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
  exact h.isEquitablePartition.isRoot_charpoly h.surjective hμ

/-- **Complex spectrum inclusion** for an equitable block partition. -/
theorem IsEquitableBlockPartition.mem_spectrum_complex {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((quotientMatrix π M).map Complex.ofRealHom)) :
    μ ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
  exact (isEquitablePartition_map_complex h.isEquitablePartition).isRoot_charpoly h.surjective hμ

/-- Complex spectrum inclusion for equitable sigma-block matrices `Matrix.fromSigmaBlocks B`. -/
theorem IsEquitableSigmaBlocks.mem_spectrum_complex {β : I → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {B : ∀ i j : I, Matrix (β i) (β j) ℝ} (h : IsEquitableSigmaBlocks B) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((sigmaQuotientMatrix B).map Complex.ofRealHom)) :
    μ ∈ spectrum ℂ ((Matrix.fromSigmaBlocks B).map Complex.ofRealHom) := by
  rw [← quotientMatrix_fromSigmaBlocks] at hμ
  exact ((isEquitableSigmaBlocks_iff_fromSigmaBlocks B).mp h).mem_spectrum_complex hμ

end CharpolyAndSpectrum

end EquitableSpectrum

/-! ### 3. Affine All-Ones Block Matrices and Full Eigenvalue Multiplicities -/

section AffineOnesBlocks

section GeneralBlocks

variable {I : Type*} [DecidableEq I]

/-- The block family `(M_{ij})` on `β : I → Type*` with diagonal blocks
`l i • J_{β i, β i} + p i • I_{β i}` and off-diagonal blocks `s i j • J_{β i, β j}` (`i ≠ j`). -/
def affineOnesBlocks (β : I → Type*) [∀ i, DecidableEq (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) (i j : I) : Matrix (β i) (β j) ℝ :=
  if h : i = j then
    h ▸ (l i • (Matrix.allOnesMatrix (β i) (β i) : Matrix (β i) (β i) ℝ) +
      p i • (1 : Matrix (β i) (β i) ℝ))
  else s i j • (Matrix.allOnesMatrix (β i) (β j) : Matrix (β i) (β j) ℝ)

theorem affineOnesBlocks_def (β : I → Type*) [∀ i, DecidableEq (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) (i j : I) :
    affineOnesBlocks β l p s i j =
      if h : i = j then
        h ▸ (l i • (Matrix.allOnesMatrix (β i) (β i) : Matrix (β i) (β i) ℝ) +
          p i • (1 : Matrix (β i) (β i) ℝ))
      else s i j • (Matrix.allOnesMatrix (β i) (β j) : Matrix (β i) (β j) ℝ) := rfl

@[simp]
theorem affineOnesBlocks_diag (β : I → Type*) [∀ i, DecidableEq (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) (i : I) :
    affineOnesBlocks β l p s i i =
      l i • (Matrix.allOnesMatrix (β i) (β i) : Matrix (β i) (β i) ℝ) +
        p i • (1 : Matrix (β i) (β i) ℝ) := by
  simp [affineOnesBlocks_def]

theorem affineOnesBlocks_of_ne (β : I → Type*) [∀ i, DecidableEq (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) {i j : I} (hij : i ≠ j) :
    affineOnesBlocks β l p s i j =
      s i j • (Matrix.allOnesMatrix (β i) (β j) : Matrix (β i) (β j) ℝ) := by
  simp [affineOnesBlocks_def, hij]

/-- The **affine all-ones block matrix** on `Σ i : I, β i` assembled from `affineOnesBlocks`. -/
def affineOnesBlockMatrix (β : I → Type*) [∀ i, DecidableEq (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) : Matrix (Σ i : I, β i) (Σ i : I, β i) ℝ :=
  Matrix.fromSigmaBlocks (affineOnesBlocks β l p s)

theorem affineOnesBlockMatrix_def (β : I → Type*) [∀ i, DecidableEq (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    affineOnesBlockMatrix β l p s = Matrix.fromSigmaBlocks (affineOnesBlocks β l p s) := rfl

@[simp, grind =]
theorem affineOnesBlockMatrix_apply (β : I → Type*) [∀ i, DecidableEq (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) (u v : Σ i : I, β i) :
    affineOnesBlockMatrix β l p s u v =
      if u = v then l u.1 + p u.1 else if u.1 = v.1 then l u.1 else s u.1 v.1 := by
  rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; by_cases hxy : x = y
    · subst hxy; simp [affineOnesBlockMatrix_def]
    · have hne : (⟨i, x⟩ : Σ a : I, β a) ≠ ⟨i, y⟩ := fun h ↦ hxy (eq_of_heq (Sigma.mk.inj h).2)
      simp [affineOnesBlockMatrix_def, hxy, hne]
  · have hne : (⟨i, x⟩ : Σ a : I, β a) ≠ ⟨j, y⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    simp [affineOnesBlockMatrix_def, affineOnesBlocks_of_ne _ _ _ _ hij, hij, hne]

/-- Specialization of `affineOnesBlockMatrix` to `Fin (n i)` blocks. -/
abbrev affineOnesFinBlockMatrix (n : I → ℕ) (l p : I → ℝ) (s : Matrix I I ℝ) :
    Matrix (Σ i : I, Fin (n i)) (Σ i : I, Fin (n i)) ℝ :=
  affineOnesBlockMatrix (fun i ↦ Fin (n i)) l p s

/-- Identity between `affineOnesFinBlockMatrix` and `Matrix.shiftedBlockEquitableMatrix`. -/
theorem affineOnesFinBlockMatrix_eq_shiftedBlockEquitableMatrix
    (n : I → ℕ) (l p : I → ℝ) (s : Matrix I I ℝ) :
    affineOnesFinBlockMatrix n l p s =
      Matrix.shiftedBlockEquitableMatrix n (fun i ↦ l i + p i) l s := by ext u v; simp

private noncomputable def sigmaCardEquiv (β : I → Type*) [∀ i, Fintype (β i)] :
    (Σ i : I, β i) ≃ Σ i : I, Fin (Fintype.card (β i)) :=
  Equiv.sigmaCongrRight fun i ↦ Fintype.equivFin (β i)

private lemma reindex_affineOnesBlockMatrix (β : I → Type*) [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (l p : I → ℝ) (s : Matrix I I ℝ) :
    Matrix.reindex (sigmaCardEquiv β) (sigmaCardEquiv β) (affineOnesBlockMatrix β l p s) =
      Matrix.shiftedBlockEquitableMatrix (fun i ↦ Fintype.card (β i)) (fun i ↦ l i + p i) l s := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, affineOnesBlockMatrix_apply,
    Matrix.shiftedBlockEquitableMatrix_apply, (sigmaCardEquiv β).symm.injective.eq_iff]; rfl

/-- Every block of `affineOnesBlocks` has constant row sum. -/
theorem isEquitableSigmaBlocks_affineOnesBlocks (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) : IsEquitableSigmaBlocks (affineOnesBlocks β l p s) := by
  refine ⟨inferInstance, fun i j x₁ x₂ ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [Finset.sum_add_distrib, Matrix.one_apply]
  · simp [affineOnesBlocks_of_ne _ _ _ _ hij]

/-- When all blocks are nonempty, `Sigma.fst` is equitable for `affineOnesBlockMatrix β l p s`. -/
theorem isEquitableBlockPartition_affineOnesBlockMatrix [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    IsEquitableBlockPartition Sigma.fst (affineOnesBlockMatrix β l p s) :=
  (isEquitableSigmaBlocks_iff_fromSigmaBlocks _).mp
    (isEquitableSigmaBlocks_affineOnesBlocks β l p s)

/-- Explicit quotient matrix formula for `affineOnesBlockMatrix β l p s`: diagonal entries
`l i * |β i| + p i` and off-diagonal entries `s i j * |β j|`. -/
theorem quotientMatrix_affineOnesBlockMatrix [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s) =
      Matrix.of fun i j ↦
        if i = j then l i * (Fintype.card (β i) : ℝ) + p i
        else s i j * (Fintype.card (β j) : ℝ) := by
  rw [affineOnesBlockMatrix_def, quotientMatrix_fromSigmaBlocks]; ext i j
  have hci : (Fintype.card (β i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hij : i = j
  · subst hij
    simp only [sigmaQuotientMatrix_apply, affineOnesBlocks_diag, Matrix.of_apply, ↓reduceIte,
      Matrix.add_apply, Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one,
      Matrix.one_apply, mul_ite, mul_zero]
    have hrow : ∀ x : β i,
        ∑ y : β i, (l i + if x = y then p i else 0) = l i * (Fintype.card (β i) : ℝ) + p i :=
      fun x ↦ by simp [Finset.sum_add_distrib, mul_comm]
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ (l i * (Fintype.card (β i) : ℝ) + p i) hci
  · simp only [sigmaQuotientMatrix_apply, affineOnesBlocks_of_ne _ _ _ _ hij, Matrix.of_apply,
      hij, ↓reduceIte, Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm (Fintype.card (β j) : ℝ), mul_div_cancel_left₀ _ hci]

/-- Quotient matrix identity against `Matrix.shiftedBlockEquitableQuotient`. -/
theorem quotientMatrix_affineOnesBlockMatrix_eq_shifted [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s) =
      Matrix.shiftedBlockEquitableQuotient (fun i ↦ Fintype.card (β i))
        (fun i ↦ l i + p i) l s := by
  rw [quotientMatrix_affineOnesBlockMatrix]; ext i j
  by_cases hij : i = j
  · subst hij; have hpos : 1 ≤ Fintype.card (β i) := Fintype.card_pos
    simp only [Matrix.of_apply, ↓reduceIte, Matrix.shiftedBlockEquitableQuotient_apply,
      Nat.cast_sub hpos, Nat.cast_one]; ring
  · simp [hij, mul_comm]

/-- **Characteristic polynomial factorization for `affineOnesBlockMatrix`**:
`M.charpoly = B(M).charpoly * ∏ i, (X - C (p i)) ^ (|β i| - 1)`. -/
theorem charpoly_affineOnesBlockMatrix [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    (affineOnesBlockMatrix β l p s).charpoly =
      (quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s)).charpoly *
        ∏ i : I, (Polynomial.X - Polynomial.C (p i)) ^ (Fintype.card (β i) - 1) := by
  have hp : ∀ i : I, 1 ≤ Fintype.card (β i) := fun _ ↦ Fintype.card_pos
  have hchar := Matrix.charpoly_reindex (sigmaCardEquiv β) (affineOnesBlockMatrix β l p s)
  rw [reindex_affineOnesBlockMatrix] at hchar
  rw [← hchar, Matrix.charpoly_shiftedBlockEquitableMatrix _ hp,
    quotientMatrix_affineOnesBlockMatrix_eq_shifted]; simp only [add_sub_cancel_left]

/-- Complex characteristic polynomial factorization for `affineOnesBlockMatrix`. -/
theorem charpoly_map_complex_affineOnesBlockMatrix [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    ((affineOnesBlockMatrix β l p s).map Complex.ofRealHom).charpoly =
      ((quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s)).map Complex.ofRealHom).charpoly *
        ∏ i : I, (Polynomial.X - Polynomial.C (p i : ℂ)) ^ (Fintype.card (β i) - 1) := by
  rw [Matrix.charpoly_map, Matrix.charpoly_map, charpoly_affineOnesBlockMatrix,
    Polynomial.map_mul, Polynomial.map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by simp)

/-- **Real root-multiset decomposition** for `affineOnesBlockMatrix`. -/
theorem roots_charpoly_affineOnesBlockMatrix [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    (affineOnesBlockMatrix β l p s).charpoly.roots =
      (quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s)).charpoly.roots +
        ∑ i : I, Multiset.replicate (Fintype.card (β i) - 1) (p i) := by
  have hp : ∀ i : I, 1 ≤ Fintype.card (β i) := fun _ ↦ Fintype.card_pos
  have hchar := Matrix.charpoly_reindex (sigmaCardEquiv β) (affineOnesBlockMatrix β l p s)
  rw [reindex_affineOnesBlockMatrix] at hchar
  rw [← hchar, Matrix.roots_charpoly_shiftedBlockEquitableMatrix _ hp,
    quotientMatrix_affineOnesBlockMatrix_eq_shifted]; simp only [add_sub_cancel_left]

/-- **Full complex eigenvalue multiset decomposition** for `affineOnesBlockMatrix` over `ℂ`. -/
theorem roots_charpoly_map_complex_affineOnesBlockMatrix [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    ((affineOnesBlockMatrix β l p s).map Complex.ofRealHom).charpoly.roots =
      ((quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s)).map
          Complex.ofRealHom).charpoly.roots +
        ∑ i : I, Multiset.replicate (Fintype.card (β i) - 1) (p i : ℂ) := by
  set B := quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s)
  have hB_monic : (B.map Complex.ofRealHom).charpoly.Monic := Matrix.charpoly_monic _
  have hprod_monic :
      (∏ i : I, (Polynomial.X - Polynomial.C (p i : ℂ)) ^ (Fintype.card (β i) - 1)).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
      (Polynomial.monic_X_sub_C (p i : ℂ)).pow _
  rw [charpoly_map_complex_affineOnesBlockMatrix,
    Polynomial.roots_mul (mul_ne_zero hB_monic.ne_zero hprod_monic.ne_zero)]
  congr 1
  have hne : ∀ i ∈ (Finset.univ : Finset I),
      (Polynomial.X - Polynomial.C (p i : ℂ)) ^ (Fintype.card (β i) - 1) ≠ 0 := fun i _ ↦
    ((Polynomial.monic_X_sub_C (p i : ℂ)).pow _).ne_zero
  rw [Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr hne)]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]; rfl

/-- Over `ℂ`, the eigenvalue multiset of `affineOnesBlockMatrix` has size `∑ i, |β i|`. -/
theorem card_roots_charpoly_map_complex_affineOnesBlockMatrix [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (l p : I → ℝ) (s : Matrix I I ℝ) :
    ((affineOnesBlockMatrix β l p s).map Complex.ofRealHom).charpoly.roots.card =
      Fintype.card (Σ i : I, β i) := by
  let P := ((affineOnesBlockMatrix β l p s).map Complex.ofRealHom).charpoly
  rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

/-- Exact complex spectrum decomposition of `affineOnesBlockMatrix β l p s`. -/
theorem spectrum_complex_affineOnesBlockMatrix [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ) :
    spectrum ℂ ((affineOnesBlockMatrix β l p s).map Complex.ofRealHom) =
      spectrum ℂ ((quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s)).map
          Complex.ofRealHom) ∪
        {μ : ℂ | ∃ i : I, 2 ≤ Fintype.card (β i) ∧ μ = (p i : ℂ)} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_map_complex_affineOnesBlockMatrix, Polynomial.eval_mul, mul_eq_zero,
    ← Polynomial.IsRoot.def, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_univ, true_and, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine or_congr_right ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hcard, hμ⟩ ↦ ⟨i, ?_⟩⟩
  · by_cases h2 : 2 ≤ Fintype.card (β i)
    · exact ⟨i, h2, sub_eq_zero.mp (pow_eq_zero_iff'.mp hi).1⟩
    · have hc1 : Fintype.card (β i) = 1 := by have := @Fintype.card_pos (β i) _ _; omega
      rw [hc1, Nat.sub_self, pow_zero] at hi; exact absurd hi one_ne_zero
  · rw [hμ, sub_self, zero_pow (by omega)]

/-- Spectral radius bound for `affineOnesBlockMatrix`: if `|p i| ≤ B(M).realSpectralRadius` whenever
`2 ≤ |β i|`, then `M.realSpectralRadius = B(M).realSpectralRadius`. -/
theorem realSpectralRadius_affineOnesBlockMatrix_eq_of_abs_le [Fintype I] (β : I → Type*)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    (l p : I → ℝ) (s : Matrix I I ℝ)
    (hp : ∀ i : I, 2 ≤ Fintype.card (β i) →
      |p i| ≤ (quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s)).realSpectralRadius) :
    (affineOnesBlockMatrix β l p s).realSpectralRadius =
      (quotientMatrix Sigma.fst (affineOnesBlockMatrix β l p s)).realSpectralRadius := by
  set M := affineOnesBlockMatrix β l p s; set B := quotientMatrix Sigma.fst M
  refine le_antisymm ?_
    (isEquitableBlockPartition_affineOnesBlockMatrix β l p s).realSpectralRadius_quotientMatrix_le
  have hof : ENNReal.ofReal M.realSpectralRadius ≤ ENNReal.ofReal B.realSpectralRadius := by
    rw [M.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    rw [spectrum_complex_affineOnesBlockMatrix] at hμ
    rcases hμ with hμB | ⟨i, h2, rfl⟩
    · rw [B.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le μ hμB le_rfl
    · have hof_abs : (‖(p i : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |p i| := by
        rw [Complex.nnNorm_real, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs]
      rw [hof_abs]; exact ENNReal.ofReal_le_ofReal (hp i h2)
  exact (ENNReal.ofReal_le_ofReal_iff B.realSpectralRadius_nonneg).mp hof

/-- Specialization of `realSpectralRadius_affineOnesBlockMatrix_eq_of_abs_le` to `Fin (n i)`. -/
theorem realSpectralRadius_affineOnesFinBlockMatrix_eq_of_abs_le [Fintype I]
    {n : I → ℕ} (hn : ∀ i, 1 ≤ n i) (l p : I → ℝ) (s : Matrix I I ℝ)
    (hp : ∀ i : I, 2 ≤ n i →
      |p i| ≤ (quotientMatrix Sigma.fst (affineOnesFinBlockMatrix n l p s)).realSpectralRadius) :
    (affineOnesFinBlockMatrix n l p s).realSpectralRadius =
      (quotientMatrix Sigma.fst (affineOnesFinBlockMatrix n l p s)).realSpectralRadius := by
  let _ : ∀ i : I, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  exact realSpectralRadius_affineOnesBlockMatrix_eq_of_abs_le (fun i ↦ Fin (n i)) l p s
    (fun i h2 ↦ hp i (by simpa using h2))

end GeneralBlocks

end AffineOnesBlocks

/-! ### 4. Equitable Quotient Spectral Radius Conjecture and Unconditional Resolution -/

section EquitableSpectralRadiusConjecture

/-- For an entrywise nonnegative real matrix `A` on a nonempty finite index type,
`A.realSpectralRadius` is the greatest real eigenvalue of `A`. -/
theorem isGreatest_spectrum_realSpectralRadius_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ u v, 0 ≤ A u v) :
    IsGreatest (spectrum ℝ A) A.realSpectralRadius := by
  obtain ⟨r, hr0, hρ, v, -, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : A.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (A.map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  refine ⟨hr_eq ▸ Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hAv⟩, fun μ hμ ↦ ?_⟩
  obtain ⟨w, hw_ne, hAw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact (le_abs_self μ).trans (Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hw_ne hAw)

/-- Entrywise nonnegativity is preserved by `quotientMatrix`. -/
theorem quotientMatrix_nonneg {V I : Type*} [Fintype V] [DecidableEq I]
    (π : V → I) {M : Matrix V V ℝ} (hM : ∀ u v, 0 ≤ M u v) (a b : I) :
    0 ≤ quotientMatrix π M a b :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM _ _) (Nat.cast_nonneg _)

/-- **Unconditional equitable quotient spectral radius theorem**: for every finite entrywise
nonnegative real matrix `M` with an equitable block partition `π : V → I`, the spectral radius of
`quotientMatrix π M` equals the spectral radius of `M`. -/
theorem IsEquitableBlockPartition.realSpectralRadius_quotientMatrix_eq {V I : Type*}
    [Fintype V] [Fintype I] [DecidableEq I] {π : V → I} {M : Matrix V V ℝ}
    (h : IsEquitableBlockPartition π M) (hM : ∀ u v, 0 ≤ M u v) :
    (quotientMatrix π M).realSpectralRadius = M.realSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty I := ⟨fun i ↦ let ⟨u, _⟩ := h.surjective i; isEmptyElim u⟩
    rw [Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty]
  · refine le_antisymm h.realSpectralRadius_quotientMatrix_le ?_
    obtain ⟨r, hr0, hρ, x, hx_nn, hx_ne, hMx⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM
    have hr_eq : M.realSpectralRadius = r := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (M.map (↑) : Matrix V V ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    let fib : I → Finset V := fun a ↦ Finset.univ.filter (fun u : V ↦ π u = a)
    have hfib : ∀ a : I, (fib a).Nonempty := fun a ↦
      let ⟨u, hu⟩ := h.surjective a; ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    let y : I → ℝ := fun a ↦ (fib a).sup' (hfib a) x
    have hy_nn : 0 ≤ y := fun a ↦ let ⟨u, hu⟩ := hfib a; (hx_nn u).trans ((fib a).le_sup' x hu)
    have hy_ne : y ≠ 0 := by
      obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx_ne
      have hpos : 0 < x u₀ := lt_of_le_of_ne (hx_nn u₀) (Ne.symm hu₀)
      have hmem : u₀ ∈ fib (π u₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, rfl⟩
      exact Function.ne_iff.mpr ⟨π u₀, (lt_of_lt_of_le hpos ((fib (π u₀)).le_sup' x hmem)).ne'⟩
    set B := quotientMatrix π M
    have hcollatz : r • y ≤ B *ᵥ y := fun a ↦ by
      obtain ⟨u, hu_mem, hxu⟩ := (fib a).exists_mem_eq_sup' (hfib a) x
      have hπu : π u = a := (Finset.mem_filter.mp hu_mem).2
      have hrow : ∑ v : V, M u v * x v = r * x u := by
        simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hMx u
      change r * y a ≤ ∑ b : I, B a b * y b
      have hya : y a = x u := hxu
      rw [hya, ← hrow]
      calc ∑ v : V, M u v * x v = ∑ b : I, ∑ v ∈ fib b, M u v * x v :=
            (Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset I))
              (fun v _ ↦ Finset.mem_univ (π v)) _).symm
        _ ≤ ∑ b : I, ∑ v ∈ fib b, M u v * y b :=
            Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun v hv ↦
              mul_le_mul_of_nonneg_left ((fib b).le_sup' x hv) (hM u v)
        _ = ∑ b : I, (∑ v ∈ fib b, M u v) * y b :=
            Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ b : I, B a b * y b :=
            Finset.sum_congr rfl fun b _ ↦ by rw [h.isEquitablePartition u b, hπu]
    have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec
      (quotientMatrix_nonneg π hM) hy_nn hy_ne hcollatz
    have hB_eq : spectralRadius ℂ (B.map (↑) : Matrix I I ℂ) =
        ENNReal.ofReal B.realSpectralRadius := B.ofReal_realSpectralRadius_eq.symm
    rw [hB_eq, ← hr_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff B.realSpectralRadius_nonneg).mp hle

/-- Greatest-real-eigenvalue formulation: `sSup (spectrum ℝ (quotientMatrix π M)) =
sSup (spectrum ℝ M)`. -/
theorem IsEquitableBlockPartition.sSup_spectrum_quotientMatrix_eq {V I : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I] [DecidableEq I]
    {π : V → I} {M : Matrix V V ℝ} (h : IsEquitableBlockPartition π M) (hM : ∀ u v, 0 ≤ M u v) :
    sSup (spectrum ℝ (quotientMatrix π M)) = sSup (spectrum ℝ M) := by
  have : Nonempty I := Nonempty.map π ‹Nonempty V›
  rw [(isGreatest_spectrum_realSpectralRadius_of_nonneg (quotientMatrix_nonneg π hM)).csSup_eq,
    (isGreatest_spectrum_realSpectralRadius_of_nonneg hM).csSup_eq,
    h.realSpectralRadius_quotientMatrix_eq hM]

/-- Formal statement of the paper's equitable quotient largest-eigenvalue conjecture. -/
def EquitableQuotientSpectralRadiusConjecture : Prop :=
  ∀ ⦃n t : ℕ⦄ [NeZero n] (π : Fin n → Fin t) (M : Matrix (Fin n) (Fin n) ℝ),
    (∀ u v, 0 ≤ M u v) → IsEquitableBlockPartition π M →
      (quotientMatrix π M).realSpectralRadius = M.realSpectralRadius

theorem equitableQuotientSpectralRadiusConjecture_def :
    EquitableQuotientSpectralRadiusConjecture ↔
      ∀ ⦃n t : ℕ⦄ [NeZero n] (π : Fin n → Fin t) (M : Matrix (Fin n) (Fin n) ℝ),
        (∀ u v, 0 ≤ M u v) → IsEquitableBlockPartition π M →
          (quotientMatrix π M).realSpectralRadius = M.realSpectralRadius := Iff.rfl

/-- Equivalence with the greatest-real-eigenvalue formulation via Perron–Frobenius. -/
theorem equitableQuotientSpectralRadiusConjecture_iff_sSup_spectrum :
    EquitableQuotientSpectralRadiusConjecture ↔
      ∀ ⦃n t : ℕ⦄ [NeZero n] (π : Fin n → Fin t) (M : Matrix (Fin n) (Fin n) ℝ),
        (∀ u v, 0 ≤ M u v) → IsEquitableBlockPartition π M →
          sSup (spectrum ℝ (quotientMatrix π M)) = sSup (spectrum ℝ M) := by
  refine forall_congr' fun n ↦ forall_congr' fun t ↦ forall_congr' fun _ ↦
    forall_congr' fun π ↦ forall_congr' fun M ↦ imp_congr_right fun hM ↦
      imp_congr_right fun h ↦ ?_
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have : Nonempty (Fin t) := Nonempty.map π ‹Nonempty (Fin n)›
  rw [(isGreatest_spectrum_realSpectralRadius_of_nonneg (quotientMatrix_nonneg π hM)).csSup_eq,
    (isGreatest_spectrum_realSpectralRadius_of_nonneg hM).csSup_eq]

/-- **Unconditional resolution of `EquitableQuotientSpectralRadiusConjecture`** in Lean under
standard Lean axioms. -/
theorem equitableQuotientSpectralRadiusConjecture_holds :
    EquitableQuotientSpectralRadiusConjecture :=
  fun _ _ _ _ _ hM h ↦ h.realSpectralRadius_quotientMatrix_eq hM

end EquitableSpectralRadiusConjecture

/-! ### 5. Descending Interlacing, Tight Interlacing, and Symmetric Quotient Characterizations -/

section InterlacingAndHaemers

/-- **Descending sequence interlacing**: `m ≤ n` and `λ_i ≥ μ_i ≥ λ_{n - m + i}` for `i : Fin m`. -/
def InterlacesDesc {n m : ℕ} (hm : m ≤ n) (lam : Fin n → ℝ) (mu : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, lam ⟨i.1, by omega⟩ ≥ mu i ∧ mu i ≥ lam ⟨n - m + i.1, by omega⟩

theorem interlacesDesc_def {n m : ℕ} (hm : m ≤ n) (lam : Fin n → ℝ) (mu : Fin m → ℝ) :
    InterlacesDesc hm lam mu ↔
      ∀ i : Fin m, lam ⟨i.1, by omega⟩ ≥ mu i ∧ mu i ≥ lam ⟨n - m + i.1, by omega⟩ := Iff.rfl

@[simp, grind =]
theorem interlacesDesc_iff {n m : ℕ} (hm : m ≤ n) (lam : Fin n → ℝ) (mu : Fin m → ℝ) :
    InterlacesDesc hm lam mu ↔
      ∀ i : Fin m, mu i ≤ lam ⟨i.1, by omega⟩ ∧ lam ⟨n - m + i.1, by omega⟩ ≤ mu i := Iff.rfl

/-- **Tight descending interlacing** (`0 ≤ k ≤ m`): `λ_i = μ_i` (`i < k`), `λ_{n - m + i} = μ_i`
(`k ≤ i`). -/
def TightlyInterlacesDesc {n m : ℕ} (hm : m ≤ n) (lam : Fin n → ℝ) (mu : Fin m → ℝ) : Prop :=
  ∃ k : ℕ, k ≤ m ∧ (∀ i : Fin m, i.1 < k → lam ⟨i.1, by omega⟩ = mu i) ∧
    (∀ i : Fin m, k ≤ i.1 → lam ⟨n - m + i.1, by omega⟩ = mu i)

theorem tightlyInterlacesDesc_def {n m : ℕ} (hm : m ≤ n) (lam : Fin n → ℝ) (mu : Fin m → ℝ) :
    TightlyInterlacesDesc hm lam mu ↔ ∃ k : ℕ, k ≤ m ∧
      (∀ i : Fin m, i.1 < k → lam ⟨i.1, by omega⟩ = mu i) ∧
      (∀ i : Fin m, k ≤ i.1 → lam ⟨n - m + i.1, by omega⟩ = mu i) := Iff.rfl

/-- Positive-cutoff variant `1 ≤ k ≤ m` of tight descending interlacing (`k ∈ [1, m]`). -/
def TightlyInterlacesDescPos {n m : ℕ} (hm : m ≤ n) (lam : Fin n → ℝ) (mu : Fin m → ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (∀ i : Fin m, i.1 < k → lam ⟨i.1, by omega⟩ = mu i) ∧
    (∀ i : Fin m, k ≤ i.1 → lam ⟨n - m + i.1, by omega⟩ = mu i)

theorem tightlyInterlacesDescPos_def {n m : ℕ} (hm : m ≤ n) (lam : Fin n → ℝ) (mu : Fin m → ℝ) :
    TightlyInterlacesDescPos hm lam mu ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
      (∀ i : Fin m, i.1 < k → lam ⟨i.1, by omega⟩ = mu i) ∧
      (∀ i : Fin m, k ≤ i.1 → lam ⟨n - m + i.1, by omega⟩ = mu i) := Iff.rfl

theorem TightlyInterlacesDescPos.tightlyInterlacesDesc {n m : ℕ} {hm : m ≤ n}
    {lam : Fin n → ℝ} {mu : Fin m → ℝ} (h : TightlyInterlacesDescPos hm lam mu) :
    TightlyInterlacesDesc hm lam mu := let ⟨k, _, hkm, h1, h2⟩ := h; ⟨k, hkm, h1, h2⟩

theorem TightlyInterlacesDesc.interlacesDesc {n m : ℕ} {hm : m ≤ n}
    {lam : Fin n → ℝ} {mu : Fin m → ℝ} (hlam : Antitone lam)
    (h : TightlyInterlacesDesc hm lam mu) : InterlacesDesc hm lam mu := by
  obtain ⟨k, _, h1, h2⟩ := h; intro i
  have hle : lam ⟨n - m + i.1, by omega⟩ ≤ lam ⟨i.1, by omega⟩ :=
    hlam (by simp only [Fin.le_def]; omega)
  by_cases hik : i.1 < k
  · have heq := h1 i hik; exact ⟨heq.symm.le, heq ▸ hle⟩
  · have heq := h2 i (Nat.le_of_not_lt hik); exact ⟨heq.symm ▸ hle, heq.le⟩

section NormalizedCharacteristicMatrix

variable {V I : Type*} [Fintype V] [DecidableEq I]

/-- The **normalized characteristic matrix** `U : Matrix V I ℝ` of `π : V → I`, with entries
`|π⁻¹(a)|^{-1/2}` on `π⁻¹(a)` and `0` elsewhere. -/
noncomputable def normalizedCharMatrix (π : V → I) : Matrix V I ℝ := Matrix.of fun u a ↦
  if π u = a then (Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = a)).card : ℝ))⁻¹ else 0

theorem normalizedCharMatrix_def (π : V → I) : normalizedCharMatrix π = Matrix.of fun u a ↦
    if π u = a then (Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = a)).card : ℝ))⁻¹ else 0 :=
  rfl

@[simp, grind =]
theorem normalizedCharMatrix_apply (π : V → I) (u : V) (a : I) :
    normalizedCharMatrix π u a = if π u = a then
      (Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = a)).card : ℝ))⁻¹ else 0 := rfl

/-- Orthonormality of the columns of `normalizedCharMatrix π` for surjective `π : V → I`. -/
theorem transpose_normalizedCharMatrix_mul_self {π : V → I} (hπ : Function.Surjective π) :
    (normalizedCharMatrix π)ᵀ * normalizedCharMatrix π = (1 : Matrix I I ℝ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, normalizedCharMatrix_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; obtain ⟨u₀, hu₀⟩ := hπ a
    set S := Finset.univ.filter (fun w : V ↦ π w = a)
    have hc_pos : (0 : ℝ) < S.card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩)
    have hsum : ∑ u : V, (if π u = a then (Real.sqrt (S.card : ℝ))⁻¹ else 0) *
          (if π u = a then (Real.sqrt (S.card : ℝ))⁻¹ else 0) =
        ∑ _u ∈ S, ((Real.sqrt (S.card : ℝ))⁻¹ * (Real.sqrt (S.card : ℝ))⁻¹) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h : π u = a <;> simp [h]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_inv, Real.mul_self_sqrt hc_pos.le,
      mul_inv_cancel₀ hc_pos.ne']; simp
  · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hua : π u = a
    · simp [hua, hab]
    · simp [hua]

/-- The **symmetrized quotient matrix** `D^{1/2} B(M) D^{-1/2}` of `M` under `π`. -/
noncomputable abbrev symmetrizedQuotientMatrix (π : V → I) (M : Matrix V V ℝ) : Matrix I I ℝ :=
  Matrix.symmetrizedEquitableQuotient π (quotientMatrix π M)

/-- When `π` is surjective, `(Uᵀ * M * U) = symmetrizedQuotientMatrix π M`. -/
theorem transpose_normalizedCharMatrix_mul_mul {π : V → I}
    (hπ : Function.Surjective π) (M : Matrix V V ℝ) :
    (normalizedCharMatrix π)ᵀ * M * normalizedCharMatrix π = symmetrizedQuotientMatrix π M := by
  have _ : Fintype I := Fintype.ofSurjective π hπ
  ext a b; obtain ⟨u₀, hu₀⟩ := hπ a
  set Sa := Finset.univ.filter (fun w : V ↦ π w = a)
  set Sb := Finset.univ.filter (fun w : V ↦ π w = b)
  have hca_pos : (0 : ℝ) < Sa.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩)
  have hsa_ne : Real.sqrt (Sa.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hca_pos).ne'
  rw [Matrix.mul_apply]
  change ∑ j : V, ((normalizedCharMatrix π)ᵀ * M) a j * normalizedCharMatrix π j b =
    Matrix.symmetrizedEquitableQuotient π (quotientMatrix π M) a b
  rw [Matrix.symmetrizedEquitableQuotient_apply, quotientMatrix_apply]
  have h1 : ∀ v : V, ((normalizedCharMatrix π)ᵀ * M) a v =
      (Real.sqrt (Sa.card : ℝ))⁻¹ * ∑ u ∈ Sa, M u v := fun v ↦ by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.transpose_apply, normalizedCharMatrix_apply]
    by_cases h : π u = a
    · simp only [h, ↓reduceIte]; rfl
    · simp [h]
  simp_rw [h1, normalizedCharMatrix_apply]
  have h2 : ∑ v : V, ((Real.sqrt (Sa.card : ℝ))⁻¹ * ∑ u ∈ Sa, M u v) *
        (if π v = b then (Real.sqrt (Sb.card : ℝ))⁻¹ else 0) =
      ∑ v ∈ Sb, ((Real.sqrt (Sa.card : ℝ))⁻¹ * ∑ u ∈ Sa, M u v) * (Real.sqrt (Sb.card : ℝ))⁻¹ := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : π v = b
    · simp only [h, ↓reduceIte]
    · simp [h]
  rw [h2, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
  set total : ℝ := ∑ u ∈ Sa, ∑ v ∈ Sb, M u v
  set sa : ℝ := Real.sqrt (Sa.card : ℝ); set sb : ℝ := Real.sqrt (Sb.card : ℝ)
  rw [(Real.mul_self_sqrt hca_pos.le).symm]
  calc sa⁻¹ * total * sb⁻¹ = (sa * (total / (sa * sa))) * sb⁻¹ := by field_simp [hsa_ne]
    _ = sa * (total / (sa * sa)) / sb := (div_eq_mul_inv _ _).symm

/-- **Isometric intertwining characterization of equitability**: `IsEquitableBlockPartition π M`
holds iff `M * normalizedCharMatrix π = normalizedCharMatrix π * symmetrizedQuotientMatrix π M`. -/
theorem isEquitableBlockPartition_iff_mul_normalizedCharMatrix [Fintype I] {π : V → I}
    (hπ : Function.Surjective π) (M : Matrix V V ℝ) :
    IsEquitableBlockPartition π M ↔
      M * normalizedCharMatrix π = normalizedCharMatrix π * symmetrizedQuotientMatrix π M := by
  have hs_ne : ∀ b : I, Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = b)).card : ℝ) ≠ 0 :=
    fun b ↦ let ⟨u₀, hu₀⟩ := hπ b; (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩))).ne'
  have hlhs : ∀ (u : V) (b : I), (M * normalizedCharMatrix π) u b =
      (Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = b)).card : ℝ))⁻¹ *
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = b), M u v := fun u b ↦ by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [normalizedCharMatrix_apply]; by_cases h : π v = b <;> simp [h, mul_comm]
  have hrhs : ∀ (u : V) (b : I),
      (normalizedCharMatrix π * symmetrizedQuotientMatrix π M) u b =
        (Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = b)).card : ℝ))⁻¹ *
          quotientMatrix π M (π u) b := fun u b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π u)]
    · rw [normalizedCharMatrix_apply]; split_ifs with h0
      · change _ * Matrix.symmetrizedEquitableQuotient π (quotientMatrix π M) (π u) b = _
        rw [Matrix.symmetrizedEquitableQuotient_apply]
        set su := Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = π u)).card : ℝ)
        set sb := Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = b)).card : ℝ)
        set q := quotientMatrix π M (π u) b
        calc su⁻¹ * (su * q / sb) = (su⁻¹ * su) * (q * sb⁻¹) := by rw [div_eq_mul_inv]; ring
          _ = sb⁻¹ * q := by rw [inv_mul_cancel₀ (hs_ne (π u)), one_mul, mul_comm]
      · exact absurd rfl h0
    · intro a _ hau; rw [normalizedCharMatrix_apply]; split_ifs with h0
      · exact absurd h0.symm hau
      · rw [zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ (π u)) hmem
  rw [isEquitableBlockPartition_iff_isEquitablePartition]
  refine ⟨fun ⟨_, heq⟩ ↦ Matrix.ext fun u b ↦ by rw [hlhs, hrhs, heq u b],
    fun hmul ↦ ⟨hπ, fun u b ↦ ?_⟩⟩
  have hub := congrFun (congrFun hmul u) b; rw [hlhs, hrhs] at hub
  exact mul_left_cancel₀ (inv_ne_zero (hs_ne b)) hub

/-- For symmetric `M` and surjective `π`, `symmetrizedQuotientMatrix π M` is symmetric. -/
theorem isSymm_symmetrizedQuotientMatrix {π : V → I} (hπ : Function.Surjective π)
    {M : Matrix V V ℝ} (hM : M.IsSymm) : (symmetrizedQuotientMatrix π M).IsSymm := by
  rw [← transpose_normalizedCharMatrix_mul_mul hπ M, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]

/-- For symmetric `M` and surjective `π`, `symmetrizedQuotientMatrix π M` is Hermitian. -/
theorem isHermitian_symmetrizedQuotientMatrix {π : V → I} (hπ : Function.Surjective π)
    {M : Matrix V V ℝ} (hM : M.IsSymm) : (symmetrizedQuotientMatrix π M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmetrizedQuotientMatrix hπ hM)

/-- `symmetrizedQuotientMatrix π M` and `quotientMatrix π M` share the same charpoly. -/
theorem charpoly_symmetrizedQuotientMatrix [Fintype I] {π : V → I} (hπ : Function.Surjective π)
    (M : Matrix V V ℝ) :
    (symmetrizedQuotientMatrix π M).charpoly = (quotientMatrix π M).charpoly :=
  Matrix.charpoly_symmetrizedEquitableQuotient hπ (quotientMatrix π M)

/-- For symmetric `M` and surjective `π`, `(quotientMatrix π M).charpoly` splits over `ℝ`. -/
theorem splits_charpoly_quotientMatrix_of_isSymm [Fintype I] {π : V → I}
    (hπ : Function.Surjective π) {M : Matrix V V ℝ} (hM : M.IsSymm) :
    (quotientMatrix π M).charpoly.Splits := by
  rw [← charpoly_symmetrizedQuotientMatrix hπ M]
  exact (isHermitian_symmetrizedQuotientMatrix hπ hM).splits_charpoly

/-- Descending enumeration `μ_1 ≥ μ_2 ≥ … ≥ μ_m` of eigenvalues of `quotientMatrix π M`. -/
noncomputable def quotientEigenvaluesDesc [Fintype I] {π : V → I} (hπ : Function.Surjective π)
    {M : Matrix V V ℝ} (hM : M.IsSymm) : Fin (Fintype.card I) → ℝ :=
  (isHermitian_symmetrizedQuotientMatrix hπ hM).eigenvalues₀

theorem quotientEigenvaluesDesc_def [Fintype I] {π : V → I} (hπ : Function.Surjective π)
    {M : Matrix V V ℝ} (hM : M.IsSymm) :
    quotientEigenvaluesDesc hπ hM =
      (isHermitian_symmetrizedQuotientMatrix hπ hM).eigenvalues₀ := rfl

theorem antitone_quotientEigenvaluesDesc [Fintype I] {π : V → I} (hπ : Function.Surjective π)
    {M : Matrix V V ℝ} (hM : M.IsSymm) : Antitone (quotientEigenvaluesDesc hπ hM) :=
  (isHermitian_symmetrizedQuotientMatrix hπ hM).eigenvalues₀_antitone

/-- Linear factorization of `(quotientMatrix π M).charpoly` at `quotientEigenvaluesDesc hπ hM`. -/
theorem charpoly_quotientMatrix_eq_prod_quotientEigenvaluesDesc [Fintype I] {π : V → I}
    (hπ : Function.Surjective π) {M : Matrix V V ℝ} (hM : M.IsSymm) :
    (quotientMatrix π M).charpoly =
      ∏ i : Fin (Fintype.card I),
        (Polynomial.X - Polynomial.C (quotientEigenvaluesDesc hπ hM i)) := by
  let hSH := isHermitian_symmetrizedQuotientMatrix hπ hM
  rw [← charpoly_symmetrizedQuotientMatrix hπ M, hSH.charpoly_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
  rw [← e.prod_comp]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hSH i]; rfl

/-- Every entry of `quotientEigenvaluesDesc hπ hM` lies in `spectrum ℝ (quotientMatrix π M)`. -/
theorem quotientEigenvaluesDesc_mem_spectrum_quotientMatrix [Fintype I] {π : V → I}
    (hπ : Function.Surjective π) {M : Matrix V V ℝ} (hM : M.IsSymm) (i : Fin (Fintype.card I)) :
    quotientEigenvaluesDesc hπ hM i ∈ spectrum ℝ (quotientMatrix π M) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_quotientMatrix_eq_prod_quotientEigenvaluesDesc hπ hM, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  exact ⟨i, Finset.mem_univ i, by simp⟩

/-- **Squared-Frobenius trace characterization of equitability**: for symmetric `M` and surjective
`π : V → I`, `π` is equitable iff `(Uᵀ * (M * M) * U).trace = (S * S).trace`. -/
theorem isEquitableBlockPartition_iff_trace_sq_eq [Fintype I] {π : V → I}
    (hπ : Function.Surjective π) {M : Matrix V V ℝ} (hM : M.IsSymm) :
    IsEquitableBlockPartition π M ↔
      ((normalizedCharMatrix π)ᵀ * (M * M) * normalizedCharMatrix π).trace =
        (symmetrizedQuotientMatrix π M * symmetrizedQuotientMatrix π M).trace := by
  let U := normalizedCharMatrix π; let S := symmetrizedQuotientMatrix π M
  have hUTU : Uᵀ * U = 1 := transpose_normalizedCharMatrix_mul_self hπ
  have hUMS : Uᵀ * M * U = S := transpose_normalizedCharMatrix_mul_mul hπ M
  have hS : S.IsSymm := isSymm_symmetrizedQuotientMatrix hπ hM
  let D : Matrix V I ℝ := M * U - U * S
  have hDTD : Dᵀ * D = Uᵀ * (M * M) * U - S * S := by
    have hDT : Dᵀ = Uᵀ * M - S * Uᵀ := by
      simp only [D, Matrix.transpose_sub, Matrix.transpose_mul, hM.eq, hS.eq]
    calc Dᵀ * D = (Uᵀ * M - S * Uᵀ) * (M * U - U * S) := by rw [hDT]
      _ = Uᵀ * M * (M * U) - Uᵀ * M * (U * S) - S * Uᵀ * (M * U) + S * Uᵀ * (U * S) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = Uᵀ * (M * M) * U - S * S - S * S + S * S := by
            rw [show Uᵀ * M * (M * U) = Uᵀ * (M * M) * U by simp only [Matrix.mul_assoc],
              show Uᵀ * M * (U * S) = S * S by rw [← Matrix.mul_assoc (Uᵀ * M), hUMS],
              show S * Uᵀ * (M * U) = S * S by rw [Matrix.mul_assoc S, ← Matrix.mul_assoc Uᵀ, hUMS],
              show S * Uᵀ * (U * S) = S * S by
                rw [Matrix.mul_assoc S, ← Matrix.mul_assoc Uᵀ, hUTU, Matrix.one_mul]]
      _ = Uᵀ * (M * M) * U - S * S := by abel
  have htrace_diff :
      (Uᵀ * (M * M) * U).trace - (S * S).trace = ∑ b : I, ∑ u : V, (D u b) ^ 2 := by
    rw [← Matrix.trace_sub, ← hDTD, Matrix.trace]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [isEquitableBlockPartition_iff_mul_normalizedCharMatrix hπ M]
  refine ⟨fun hMU ↦ sub_eq_zero.mp (by
    rw [htrace_diff]; exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun u _ ↦ by
      have : D u b = 0 := congrFun (congrFun (sub_eq_zero.mpr hMU) u) b; simp [this]),
    fun htr ↦ ?_⟩
  have hsum0 : ∑ b : I, ∑ u : V, (D u b) ^ 2 = 0 := by rw [← htrace_diff, sub_eq_zero.mpr htr]
  have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    Finset.sum_nonneg fun u _ ↦ sq_nonneg (D u b)).mp hsum0
  exact sub_eq_zero.mp <| Matrix.ext fun u b ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦ sq_nonneg (D u' b)).mp
      (hb0 b (Finset.mem_univ b)) u (Finset.mem_univ u)

/-- **Block-constant eigenvector basis characterization of equitability**: `π` is equitable for
symmetric `M` iff `I → ℝ` admits a basis of vectors `v_i` whose block-constant lifts `v_i ∘ π` are
eigenvectors of `M` for `quotientEigenvaluesDesc hπ hM i`. -/
theorem isEquitableBlockPartition_iff_exists_blockConst_eigenvectors [Fintype I] {π : V → I}
    (hπ : Function.Surjective π) {M : Matrix V V ℝ} (hM : M.IsSymm) :
    IsEquitableBlockPartition π M ↔
      ∃ v : Fin (Fintype.card I) → I → ℝ, LinearIndependent ℝ v ∧
        ∀ i : Fin (Fintype.card I),
          M *ᵥ (v i ∘ π) = quotientEigenvaluesDesc hπ hM i • (v i ∘ π) := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv_lin, hv_eig⟩ ↦ ?_⟩
  · let S := symmetrizedQuotientMatrix π M
    let hSH := isHermitian_symmetrizedQuotientMatrix hπ hM
    let hSop := Matrix.isSymmetric_toEuclideanLin_iff.mpr hSH
    let f := hSop.eigenvectorBasis (finrank_euclideanSpace :
      Module.finrank ℝ (EuclideanSpace ℝ I) = Fintype.card I)
    have hs_ne : ∀ a : I,
        Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = a)).card : ℝ) ≠ 0 := fun a ↦
      let ⟨u₀, hu₀⟩ := hπ a
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩))).ne'
    let d : I → ℝ := fun a ↦
      (Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = a)).card : ℝ))⁻¹
    let D : Matrix I I ℝ := Matrix.diagonal d
    have hBD : quotientMatrix π M * D = D * S := by
      ext a b
      change (quotientMatrix π M * Matrix.diagonal d) a b = (Matrix.diagonal d * S) a b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      change _ = d a * Matrix.symmetrizedEquitableQuotient π (quotientMatrix π M) a b
      rw [Matrix.symmetrizedEquitableQuotient_apply]
      dsimp only [d]
      set sa := Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = a)).card : ℝ)
      set sb := Real.sqrt ((Finset.univ.filter (fun w : V ↦ π w = b)).card : ℝ)
      set q := quotientMatrix π M a b
      calc q * sb⁻¹ = (sa⁻¹ * sa) * (q * sb⁻¹) := by rw [inv_mul_cancel₀ (hs_ne a), one_mul]
        _ = sa⁻¹ * (sa * q / sb) := by rw [div_eq_mul_inv]; ring
    let v : Fin (Fintype.card I) → I → ℝ := fun i ↦ D *ᵥ (f i).ofLp
    have hD_inj : Function.Injective D.mulVecLin := fun x y hxy ↦ by
      ext a
      have ha : (Matrix.diagonal d *ᵥ x) a = (Matrix.diagonal d *ᵥ y) a := congrFun hxy a
      rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at ha
      exact mul_left_cancel₀ (inv_ne_zero (hs_ne a)) ha
    let g : EuclideanSpace ℝ I →ₗ[ℝ] (I → ℝ) :=
      D.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap
    refine ⟨v, f.orthonormal.linearIndependent.map' g
      (LinearMap.ker_eq_bot.mpr (hD_inj.comp (WithLp.linearEquiv 2 ℝ (I → ℝ)).injective)),
      fun i ↦ ?_⟩
    have hSf : S *ᵥ (f i).ofLp = quotientEigenvaluesDesc hπ hM i • (f i).ofLp :=
      congrArg (WithLp.ofLp (p := 2)) (hSop.apply_eigenvectorBasis
        (finrank_euclideanSpace : Module.finrank ℝ (EuclideanSpace ℝ I) = Fintype.card I) i)
    have hBv : quotientMatrix π M *ᵥ v i = quotientEigenvaluesDesc hπ hM i • v i := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hBD, ← Matrix.mulVec_mulVec, hSf, Matrix.mulVec_smul]
    rw [h.mulVec_comp (v i), hBv]; rfl
  · have hspan : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hv_lin, Fintype.card_fin, Module.finrank_pi])
    let lift : (I → ℝ) →ₗ[ℝ] (V → ℝ) :=
      { toFun := fun w ↦ w ∘ π, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinv : ∀ w : I → ℝ, M *ᵥ lift w ∈ LinearMap.range lift := fun w ↦ by
      have hw : w ∈ Submodule.span ℝ (Set.range v) := hspan ▸ Submodule.mem_top
      induction hw using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨i, rfl⟩ := hz; exact ⟨quotientEigenvaluesDesc hπ hM i • v i, (hv_eig i).symm⟩
      | zero => exact ⟨0, by change lift 0 = M *ᵥ lift 0; simp [lift]⟩
      | add x y _ _ hx hy =>
          obtain ⟨qx, hqx⟩ := hx; obtain ⟨qy, hqy⟩ := hy
          exact ⟨qx + qy, by
            change lift (qx + qy) = M *ᵥ lift (x + y)
            rw [map_add, map_add, Matrix.mulVec_add, ← hqx, ← hqy]⟩
      | smul c x _ hx =>
          obtain ⟨qx, hqx⟩ := hx
          exact ⟨c • qx, by
            change lift (c • qx) = M *ᵥ lift (c • x)
            rw [map_smul, map_smul, Matrix.mulVec_smul, ← hqx]⟩
    refine ⟨hπ, fun i j u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    obtain ⟨q, hq⟩ := hinv (Pi.single j 1)
    have hrow : ∀ u : V,
        ∑ w ∈ Finset.univ.filter (fun w : V ↦ π w = j), M u w = q (π u) := fun u ↦ by
      have hu_eq := congrFun hq.symm u
      simp only [Matrix.mulVec, dotProduct, lift, LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply, Pi.single_apply] at hu_eq
      rw [← hu_eq, Finset.sum_filter]
      exact Finset.sum_congr rfl fun w _ ↦ by by_cases hw : π w = j <;> simp [hw]
    rw [hrow u₁, hrow u₂, hu₁, hu₂]

end NormalizedCharacteristicMatrix

section HaemersInterlacing

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- **Haemers's quotient interlacing theorem (part 1)**: for any real symmetric matrix `M` and
surjective block partition `π : V → I`, the eigenvalues of `quotientMatrix π M` interlace the
eigenvalues of `M` in descending order. -/
theorem interlacesDesc_quotientEigenvaluesDesc {π : V → I} (hπ : Function.Surjective π)
    {M : Matrix V V ℝ} (hM : M.IsSymm) :
    InterlacesDesc (Fintype.card_le_of_surjective π hπ)
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (quotientEigenvaluesDesc hπ hM) := by
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let U := normalizedCharMatrix π
  have hU : Uᴴ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      transpose_normalizedCharMatrix_mul_self hπ
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hMH hU
  have hUS : Uᴴ * M * U = symmetrizedQuotientMatrix π M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      transpose_normalizedCharMatrix_mul_mul hπ M
  have heig_congr :
      (Matrix.isHermitian_conjTranspose_mul_mul U hMH).eigenvaluesInc =
        (isHermitian_symmetrizedQuotientMatrix hπ hM).eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr hUS _ _
  intro i
  have hlo := hinter.le_eigenvaluesInc i.rev; have hhi := hinter.eigenvaluesInc_le i.rev
  rw [heig_congr, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
    Matrix.IsHermitian.eigenvaluesInc_def] at hlo hhi
  refine ⟨?_, ?_⟩
  · refine (quotientEigenvaluesDesc_def hπ hM ▸ hhi).trans (le_of_eq (congrArg hMH.eigenvalues₀ ?_))
    ext; simp only [Fin.val_rev]; have := i.2; have := hinter.card_le; omega
  · refine (le_of_eq (congrArg hMH.eigenvalues₀ ?_)).trans (quotientEigenvaluesDesc_def hπ hM ▸ hlo)
    ext; simp only [Fin.val_rev, Fin.val_castLE]; have := i.2; have := hinter.card_le; omega

private lemma top_rayleigh_eigenvectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n m : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) (hm : m ≤ n) {u : Fin m → E} (hu : Orthonormal ℝ u)
    {k : ℕ} (hk : k ≤ m)
    (htop : ∀ i : Fin m, i.1 < k → ⟪T (u i), u i⟫_ℝ = hT.eigenvalues hn ⟨i.1, by omega⟩) :
    ∀ i : Fin m, i.1 < k → T (u i) = hT.eigenvalues hn ⟨i.1, by omega⟩ • u i := by
  set b := hT.eigenvectorBasis hn; set lam := hT.eigenvalues hn
  have hlam : Antitone lam := hT.eigenvalues_antitone hn
  have hmain : ∀ idx : ℕ, ∀ (hidx : idx < k),
      let i : Fin m := ⟨idx, lt_of_lt_of_le hidx hk⟩
      T (u i) = lam ⟨idx, by omega⟩ • u i := fun idx ↦ by
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      let i : Fin m := ⟨idx, lt_of_lt_of_le hidx hk⟩; let i_n : Fin n := ⟨idx, by omega⟩
      set S_gt : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ lam i_n < lam r)
      have hS_lt_idx : ∀ r ∈ S_gt, r.1 < idx := fun r hr ↦ by
        by_contra hge; exact not_lt_of_ge (hlam (Nat.not_lt.mp hge)) (Finset.mem_filter.mp hr).2
      set J : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ lam i_n < lam ⟨j.1, by omega⟩)
      have hJ_lt_idx : ∀ j ∈ J, j.1 < idx := fun j hj ↦ by
        by_contra hge
        exact not_lt_of_ge (hlam (Nat.not_lt.mp hge : i_n ≤ ⟨j.1, by omega⟩))
          (Finset.mem_filter.mp hj).2
      have hJ_card : J.card = S_gt.card :=
        Finset.card_bij (fun (j : Fin m) (_ : j ∈ J) ↦ (⟨j.1, by omega⟩ : Fin n))
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          fun r hr ↦ ⟨⟨r.1, lt_of_lt_of_le (hS_lt_idx r hr) (le_of_lt (lt_of_lt_of_le hidx hk))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, rfl⟩
      set W : Submodule ℝ E := b.spanIndices (S_gt : Set (Fin n))
      have hu_mem_W : ∀ j ∈ J, u j ∈ W := fun j hj ↦ by
        have heig_j : T (u j) = lam ⟨j.1, by omega⟩ • u j :=
          ih j.1 (hJ_lt_idx j hj) (lt_trans (hJ_lt_idx j hj) hidx)
        rw [b.mem_spanIndices_iff]; intro r hr_not
        have hrepr_T := b.repr_apply_of_eigenbasis T (hT.apply_eigenvectorBasis hn) (u j) r
        rw [heig_j, map_smul, PiLp.smul_apply, smul_eq_mul] at hrepr_T
        change lam ⟨j.1, by omega⟩ * b.repr (u j) r = lam r * b.repr (u j) r at hrepr_T
        have hne_lam : lam ⟨j.1, by omega⟩ ≠ lam r := fun heq ↦ hr_not <| Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq ▸ (Finset.mem_filter.mp hj).2⟩)
        have hdiff : (lam ⟨j.1, by omega⟩ - lam r) * b.repr (u j) r = 0 := by
          rw [sub_mul, hrepr_T, sub_self]
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_lam)
      set U_sub : Submodule ℝ E := Submodule.span ℝ (u '' (J : Set (Fin m)))
      have hU_dim : Module.finrank ℝ U_sub = J.card := by
        have hlin : LinearIndependent ℝ (fun j : ↥J ↦ u j.1) :=
          hu.linearIndependent.comp _ Subtype.val_injective
        have himg : u '' (J : Set (Fin m)) = Set.range (fun j : ↥J ↦ u j.1) := by ext z; simp
        change Module.finrank ℝ (Submodule.span ℝ (u '' (J : Set (Fin m)))) = J.card
        rw [himg, finrank_span_eq_card hlin, Fintype.card_coe]
      have hU_eq_W : U_sub = W := Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr fun _ ⟨j, hj, hju⟩ ↦ hju ▸ hu_mem_W j hj)
        (by rw [hU_dim, b.finrank_spanIndices S_gt, hJ_card])
      have hui_orth_W : ∀ r ∈ S_gt, b.repr (u i) r = 0 := fun r hr ↦ by
        have hbr_W : b r ∈ U_sub := hU_eq_W.symm ▸ b.mem_spanIndices_of_mem hr
        rw [b.repr_apply_apply]
        exact Submodule.span_induction
          (fun _ ⟨j, hj, hju⟩ ↦ hju ▸ hu.2 (ne_of_lt (hJ_lt_idx j hj))) (by simp)
          (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]) hbr_W
      have hnorm_ui : ∑ r : Fin n, (b.repr (u i) r) ^ 2 = 1 := by
        have h1 := b.sum_sq_norm_inner_right (u i)
        simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at h1; rw [h1, hu.1 i, one_pow]
      have hquad_ui : ∑ r : Fin n, lam r * (b.repr (u i) r) ^ 2 = lam i_n := by
        have hq := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn (u i)
        simp only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] at hq; rw [← hq]; exact htop i hidx
      have hdiff_zero : ∑ r : Fin n, (lam i_n - lam r) * (b.repr (u i) r) ^ 2 = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm_ui, mul_one, hquad_ui,
          sub_self]
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by
        by_cases hgt : lam i_n < lam r
        · simp [hui_orth_W r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgt⟩)]
        · exact mul_nonneg (sub_nonneg.mpr (not_lt.mp hgt)) (sq_nonneg _)).mp hdiff_zero
      refine b.repr.injective (PiLp.ext fun r ↦ ?_)
      have hrepr_T := b.repr_apply_of_eigenbasis T (hT.apply_eigenvectorBasis hn) (u i) r
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      change _ = lam i_n * b.repr (u i) r; rw [hrepr_T]
      change lam r * b.repr (u i) r = lam i_n * b.repr (u i) r
      rcases mul_eq_zero.mp (hterm_zero r (Finset.mem_univ r)) with hsub | hsq
      · rw [sub_eq_zero.mp hsub]
      · rw [sq_eq_zero_iff.mp hsq, mul_zero, mul_zero]
  exact fun i hi ↦ hmain i.1 hi

/-- **Haemers's tight-interlacing equitability theorem (part 2, general `0 ≤ k ≤ m`)**: if `M` is
symmetric, `π : V → I` is surjective, and the eigenvalues of `quotientMatrix π M` tightly interlace
the eigenvalues of `M`, then `π` is an equitable block partition of `M`. -/
theorem isEquitableBlockPartition_of_tightlyInterlacesDesc {π : V → I}
    (hπ : Function.Surjective π) {M : Matrix V V ℝ} (hM : M.IsSymm)
    (htight : TightlyInterlacesDesc (Fintype.card_le_of_surjective π hπ)
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (quotientEigenvaluesDesc hπ hM)) :
    IsEquitableBlockPartition π M := by
  set n := Fintype.card V; set m := Fintype.card I
  have hm : m ≤ n := Fintype.card_le_of_surjective π hπ
  let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let S := symmetrizedQuotientMatrix π M
  let hSH : S.IsHermitian := isHermitian_symmetrizedQuotientMatrix hπ hM
  let U := normalizedCharMatrix π
  have hUTU : Uᵀ * U = 1 := transpose_normalizedCharMatrix_mul_self hπ
  have hUMS : Uᵀ * M * U = S := transpose_normalizedCharMatrix_mul_mul hπ M
  let E := EuclideanSpace ℝ V; let F := EuclideanSpace ℝ I
  have hE : Module.finrank ℝ E = n := finrank_euclideanSpace
  have hF : Module.finrank ℝ F = m := finrank_euclideanSpace
  let T : E →ₗ[ℝ] E := M.toEuclideanLin; let Sop : F →ₗ[ℝ] F := S.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hMH
  have hSop : Sop.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hSH
  let ι : F →ₗ[ℝ] E := U.toEuclideanLin
  have hι_inner : ∀ x y : F, ⟪ι x, ι y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change ⟪(Uᵀ.toEuclideanLin ∘ₗ U.toEuclideanLin) x, y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hUTU,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hT_comp : ∀ x : F, ⟪T (ι x), ι x⟫_ℝ = ⟪Sop x, x⟫_ℝ := fun x ↦ by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change ⟪(Uᵀ.toEuclideanLin ∘ₗ (M.toEuclideanLin ∘ₗ U.toEuclideanLin)) x, x⟫_ℝ = ⟪Sop x, x⟫_ℝ
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, hUMS]
  let f : OrthonormalBasis (Fin m) ℝ F := hSop.eigenvectorBasis hF
  let u : Fin m → E := fun i ↦ ι (f i)
  have hu : Orthonormal ℝ u :=
    ⟨fun i ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [← real_inner_self_eq_norm_sq, hι_inner (f i) (f i), real_inner_self_eq_norm_sq,
          f.orthonormal.1 i]),
     fun {i j} hij ↦ by change ⟪ι (f i), ι (f j)⟫_ℝ = 0; rw [hι_inner, f.orthonormal.2 hij]⟩
  have hu_ray : ∀ i : Fin m, ⟪T (u i), u i⟫_ℝ = quotientEigenvaluesDesc hπ hM i := fun i ↦ by
    dsimp only [u]; rw [hT_comp (f i), hSop.apply_eigenvectorBasis hF i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, f.orthonormal.1 i, one_pow, mul_one]; rfl
  obtain ⟨k, hkm, htop_eq, hbot_eq⟩ := htight
  have hu_top : ∀ i : Fin m, i.1 < k → T (u i) = quotientEigenvaluesDesc hπ hM i • u i := by
    have h1 := top_rayleigh_eigenvectors hT hE hm hu hkm (fun i hi ↦ by
      rw [hu_ray i, ← htop_eq i hi]; rfl)
    intro i hi; rw [h1 i hi, ← htop_eq i hi]; rfl
  have hu_bot : ∀ i : Fin m, k ≤ i.1 → T (u i) = quotientEigenvaluesDesc hπ hM i • u i := by
    have hnegT : (-T).IsSymmetric := fun x y ↦ by
      simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT x y]
    have hnegT_eigs : ∀ r : Fin n, hnegT.eigenvalues hE r = -hMH.eigenvalues₀ r.rev := fun r ↦ by
      have hinc := hMH.eigenvaluesInc_neg r.rev
      simp only [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
        Matrix.IsHermitian.eigenvalues₀] at hinc
      have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
        (show (-M).toEuclideanLin = -T from map_neg Matrix.toEuclideanLin M)
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hMH.neg) hnegT hE
      exact (congrFun hcongr r).symm.trans hinc
    let u' : Fin m → E := fun j ↦ u j.rev
    have htop' : ∀ j : Fin m, j.1 < m - k →
        ⟪(-T) (u' j), u' j⟫_ℝ = hnegT.eigenvalues hE ⟨j.1, by omega⟩ := fun j hj ↦ by
      have hj_rev : k ≤ j.rev.1 := by simp only [Fin.val_rev]; have := j.2; omega
      simp only [u', LinearMap.neg_apply, inner_neg_left, hu_ray, hnegT_eigs]
      rw [← hbot_eq j.rev hj_rev]; congr 2; ext; simp only [Fin.val_rev]; have := j.2; omega
    have h2 := top_rayleigh_eigenvectors hnegT hE hm (hu.comp Fin.rev Fin.rev_injective)
      (Nat.sub_le m k) htop'
    intro i hik
    have hirev : i.rev.1 < m - k := by simp only [Fin.val_rev]; have := i.2; omega
    have hi_eq := h2 i.rev hirev
    simp only [LinearMap.neg_apply, hnegT_eigs] at hi_eq
    change -T (u i.rev.rev) = -hMH.eigenvalues₀ (⟨i.rev.1, by omega⟩ : Fin n).rev • u i.rev.rev
      at hi_eq
    have hrev_idx : (⟨i.rev.1, by omega⟩ : Fin n).rev = ⟨n - m + i.1, by omega⟩ := by
      ext; simp only [Fin.val_rev]; have := i.2; omega
    rw [Fin.rev_rev, hrev_idx, hbot_eq i hik, neg_smul] at hi_eq; exact neg_inj.mp hi_eq
  have hcomm_op : T ∘ₗ ι = ι ∘ₗ Sop := f.toBasis.ext fun i ↦ by
    simp only [LinearMap.comp_apply, f.coe_toBasis]
    have hi_eig : T (u i) = quotientEigenvaluesDesc hπ hM i • u i :=
      if hik : i.1 < k then hu_top i hik else hu_bot i (Nat.le_of_not_lt hik)
    rw [show T (ι (f i)) = quotientEigenvaluesDesc hπ hM i • ι (f i) from hi_eig,
      ← ι.map_smul, hSop.apply_eigenvectorBasis hF i]; rfl
  refine (isEquitableBlockPartition_iff_mul_normalizedCharMatrix hπ M).mpr (Matrix.ext fun v b ↦ ?_)
  have hcol := congrArg (fun x : E ↦ x.ofLp v)
    (LinearMap.congr_fun hcomm_op (EuclideanSpace.single b (1 : ℝ)))
  have hleft : (T (ι (EuclideanSpace.single b 1))).ofLp = (M * U) *ᵥ Pi.single b 1 := by
    change ((M.toEuclideanLin ∘ₗ U.toEuclideanLin) (EuclideanSpace.single b 1)).ofLp = _
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
      Matrix.toLpLin_apply, EuclideanSpace.single]; rfl
  have hright : (ι (Sop (EuclideanSpace.single b 1))).ofLp = (U * S) *ᵥ Pi.single b 1 := by
    change ((U.toEuclideanLin ∘ₗ S.toEuclideanLin) (EuclideanSpace.single b 1)).ofLp = _
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
      Matrix.toLpLin_apply, EuclideanSpace.single]; rfl
  have hcol' : ((M * U) *ᵥ Pi.single b (1 : ℝ)) v = ((U * S) *ᵥ Pi.single b (1 : ℝ)) v := by
    rw [← hleft, ← hright]; exact hcol
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hcol'

/-- Specialization of `isEquitableBlockPartition_of_tightlyInterlacesDesc` to
`TightlyInterlacesDescPos` (`1 ≤ k ≤ m`). -/
theorem isEquitableBlockPartition_of_tightlyInterlacesDescPos {π : V → I}
    (hπ : Function.Surjective π) {M : Matrix V V ℝ} (hM : M.IsSymm)
    (htight : TightlyInterlacesDescPos (Fintype.card_le_of_surjective π hπ)
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (quotientEigenvaluesDesc hπ hM)) :
    IsEquitableBlockPartition π M :=
  isEquitableBlockPartition_of_tightlyInterlacesDesc hπ hM htight.tightlyInterlacesDesc

/-! ### 6. Symmetric Quotient Eigenvalue Inclusion: Forward Direction and Counterexamples -/

/-- **Forward direction of the symmetric quotient-spectrum theorem**: if `M` is symmetric and `π`
is equitable for `M`, then `(quotientMatrix π M).charpoly ∣ M.charpoly` and every `μ_i` belongs to
`spectrum ℝ M`. -/
theorem IsEquitableBlockPartition.quotientEigenvaluesDesc_mem_spectrum {π : V → I}
    {M : Matrix V V ℝ} (h : IsEquitableBlockPartition π M) (hM : M.IsSymm) :
    (quotientMatrix π M).charpoly ∣ M.charpoly ∧
      ∀ i : Fin (Fintype.card I), quotientEigenvaluesDesc h.surjective hM i ∈ spectrum ℝ M :=
  ⟨h.charpoly_quotientMatrix_dvd, fun i ↦
    h.mem_spectrum_real (quotientEigenvaluesDesc_mem_spectrum_quotientMatrix h.surjective hM i)⟩

/-- **Counterexample 1 to the literal converse**: on `Fin 4` partitioned into `{0, 1, 2}` and
`{3}`, `M = diag(2, 0, -2, 3)` is symmetric and `(quotientMatrix π M).charpoly ∣ M.charpoly`, yet
`π` is not equitable for `M`. -/
theorem exists_isSymm_quotient_eigenvalues_mem_not_equitable :
    ∃ (π : Fin 4 → Fin 2) (hπ : Function.Surjective π)
      (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.IsSymm),
      (quotientMatrix π M).charpoly ∣ M.charpoly ∧
      (∀ i : Fin (Fintype.card (Fin 2)), quotientEigenvaluesDesc hπ hM i ∈ spectrum ℝ M) ∧
      ¬ IsEquitableBlockPartition π M := by
  let π : Fin 4 → Fin 2 := ![0, 0, 0, 1]
  have hπ : Function.Surjective π := fun b ↦ by fin_cases b; exacts [⟨0, rfl⟩, ⟨3, rfl⟩]
  let d : Fin 4 → ℝ := ![2, 0, -2, 3]; let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
  have hM : M.IsSymm := Matrix.isSymm_diagonal d
  have hB : quotientMatrix π M = Matrix.diagonal ![0, 3] := by
    ext i j; rw [quotientMatrix_apply]
    simp only [Finset.sum_filter, Finset.card_filter, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> norm_num [π, M, d, Matrix.diagonal_apply]
  have hdvd : (quotientMatrix π M).charpoly ∣ M.charpoly := by
    rw [hB, Matrix.charpoly_diagonal, Fin.prod_univ_two, Matrix.charpoly_diagonal,
      Fin.prod_univ_four]
    refine ⟨(Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-2)), ?_⟩
    have hd0 : d 0 = 2 := rfl; have hd1 : d 1 = 0 := rfl
    have hd2 : d 2 = -2 := rfl; have hd3 : d 3 = 3 := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd0, hd1, hd2, hd3]; ring
  refine ⟨π, hπ, M, hM, hdvd, fun i ↦ ?_, ?_⟩
  · have hmemB := quotientEigenvaluesDesc_mem_spectrum_quotientMatrix hπ hM i
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hmemB ⊢
    obtain ⟨q, hq⟩ := hdvd; rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hmemB.eq_zero]
    exact zero_mul _
  · rintro ⟨_, hconst⟩; have h01 := hconst 0 0 0 1 rfl rfl
    simp only [Finset.sum_filter, Fin.sum_univ_four] at h01
    norm_num [π, M, d, Matrix.diagonal_apply] at h01

private def cycleSixAdj (u v : Fin 6) : Bool :=
  ((u.1 + 1) % 6 == v.1) || ((v.1 + 1) % 6 == u.1)

private def cycleSixGraph : SimpleGraph (Fin 6) where
  Adj u v := cycleSixAdj u v = true
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private instance : DecidableRel cycleSixGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (cycleSixAdj u v = true))

private lemma connected_cycleSixGraph : cycleSixGraph.Connected := by
  have h01 : cycleSixGraph.Adj 0 1 := by decide
  have h12 : cycleSixGraph.Adj 1 2 := by decide
  have h23 : cycleSixGraph.Adj 2 3 := by decide
  have h34 : cycleSixGraph.Adj 3 4 := by decide
  have h05 : cycleSixGraph.Adj 0 5 := by decide
  have hreach0 : ∀ v : Fin 6, cycleSixGraph.Reachable 0 v
    | 0 => .refl 0 | 1 => h01.reachable | 2 => h01.reachable.trans h12.reachable
    | 3 => (h01.reachable.trans h12.reachable).trans h23.reachable
    | 4 => ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
    | 5 => h05.reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- **Counterexample 2 (connected simple graph `0-1` adjacency matrix)**: on the `6`-cycle graph
`G` partitioned into `{0, 2}` and `{1, 3, 4, 5}`, `G` is connected and
`(quotientMatrix π (G.adjMatrix ℝ)).charpoly ∣ (G.adjMatrix ℝ).charpoly`, yet `π` is not equitable.
-/
theorem exists_connected_simpleGraph_quotient_eigenvalues_mem_not_equitable :
    ∃ (G : SimpleGraph (Fin 6)) (dG : DecidableRel G.Adj)
      (π : Fin 6 → Fin 2) (hπ : Function.Surjective π),
      G.Connected ∧
      (quotientMatrix π (@SimpleGraph.adjMatrix ℝ (Fin 6) G dG _ _)).charpoly ∣
        (@SimpleGraph.adjMatrix ℝ (Fin 6) G dG _ _).charpoly ∧
      (∀ i : Fin (Fintype.card (Fin 2)),
        quotientEigenvaluesDesc hπ (@SimpleGraph.isSymm_adjMatrix ℝ (Fin 6) G dG _ _) i ∈
          spectrum ℝ (@SimpleGraph.adjMatrix ℝ (Fin 6) G dG _ _)) ∧
      ¬ IsEquitableBlockPartition π (@SimpleGraph.adjMatrix ℝ (Fin 6) G dG _ _) := by
  let π : Fin 6 → Fin 2 := ![0, 1, 0, 1, 1, 1]
  have hπ : Function.Surjective π := fun b ↦ by fin_cases b; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  let A : Matrix (Fin 6) (Fin 6) ℝ := cycleSixGraph.adjMatrix ℝ
  have hB : quotientMatrix π A = !![0, 2; 1, 1] := by
    ext i j; rw [quotientMatrix_apply]
    simp only [Finset.sum_filter, Finset.card_filter, Fin.sum_univ_six, A,
      SimpleGraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;> norm_num [π, cycleSixGraph, cycleSixAdj]
  have hB_charpoly :
      (quotientMatrix π A).charpoly = (Polynomial.X - Polynomial.C 2) * (Polynomial.X + 1) := by
    rw [hB, Matrix.charpoly_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    have hC1 : (Polynomial.C (0 + 1 : ℝ) : ℝ[X]) = Polynomial.C 1 := by norm_num
    have hCm2 : (Polynomial.C (0 * 1 - 2 * 1 : ℝ) : ℝ[X]) = Polynomial.C (-2) := by norm_num
    rw [hC1, hCm2, map_one, map_neg, Polynomial.C_ofNat]; ring
  have h2_mem : (2 : ℝ) ∈ spectrum ℝ A := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 1, 1, 1, 1, 1], fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
    ext u; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, A, SimpleGraph.adjMatrix_apply,
      Pi.smul_apply, smul_eq_mul]; fin_cases u <;> norm_num [cycleSixGraph, cycleSixAdj]
  have hm1_mem : (-1 : ℝ) ∈ spectrum ℝ A := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 0, -1, 1, 0, -1], fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
    ext u; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, A, SimpleGraph.adjMatrix_apply,
      Pi.smul_apply, smul_eq_mul]; fin_cases u <;> norm_num [cycleSixGraph, cycleSixAdj]
  have hdvd : (quotientMatrix π A).charpoly ∣ A.charpoly := by
    rw [hB_charpoly]
    have hd1 : Polynomial.X - Polynomial.C (2 : ℝ) ∣ A.charpoly :=
      Polynomial.dvd_iff_isRoot.mpr (Matrix.mem_spectrum_iff_isRoot_charpoly.mp h2_mem)
    have hd2 : Polynomial.X + 1 ∣ A.charpoly := by
      rw [show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) by
        simp [sub_neg_eq_add]]
      exact Polynomial.dvd_iff_isRoot.mpr (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hm1_mem)
    have hcop : IsCoprime (Polynomial.X - Polynomial.C (2 : ℝ)) (Polynomial.X + 1) := by
      refine ⟨Polynomial.C (-1 / 3 : ℝ), Polynomial.C (1 / 3 : ℝ), ?_⟩
      calc Polynomial.C (-1 / 3 : ℝ) * (Polynomial.X - Polynomial.C 2) +
            Polynomial.C (1 / 3 : ℝ) * (Polynomial.X + 1)
          = (Polynomial.C (-1 / 3 : ℝ) + Polynomial.C (1 / 3 : ℝ)) * Polynomial.X +
              (Polynomial.C (1 / 3 : ℝ) - Polynomial.C (-1 / 3 : ℝ) * Polynomial.C 2) := by ring
        _ = 1 := by rw [← map_add, ← map_mul, ← map_sub]; norm_num
    exact hcop.mul_dvd hd1 hd2
  refine ⟨cycleSixGraph, inferInstance, π, hπ, connected_cycleSixGraph, hdvd, fun i ↦ ?_, ?_⟩
  · have hmemB := quotientEigenvaluesDesc_mem_spectrum_quotientMatrix hπ
      (cycleSixGraph.isSymm_adjMatrix (α := ℝ)) i
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hmemB ⊢
    obtain ⟨q, hq⟩ := hdvd; rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hmemB.eq_zero]
    exact zero_mul _
  · rintro ⟨_, hconst⟩; have h14 := hconst 1 0 1 4 rfl rfl
    simp only [Finset.sum_filter, Fin.sum_univ_six, SimpleGraph.adjMatrix_apply] at h14
    norm_num [π, cycleSixGraph, cycleSixAdj] at h14

end HaemersInterlacing

end InterlacingAndHaemers

end Papers.arxiv_1612_00648
