module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Complex
   Hadamard matrices attached to even orthogonal schemes of class 4", arXiv:1612.00926v1
   (2016-12-03), https://arxiv.org/abs/1612.00926. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Design.HadamardMatrix.NomuraAlgebra
public import PaperLib.Combinatorics.HadamardMatrix.TypeII
public import Papers.arxiv_1612_00926.Defs
public import Papers.arxiv_1612_00926.IdealElimination
public import Papers.arxiv_1612_00926.NomuraClassification
public import Papers.arxiv_1612_00926.SymplecticTrace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unified Theorem 2 and Joint Non-Vacuity Witnesses (`arXiv:1612.00926v1`)

Unifies Cases (i) and (ii) of Theorem 2 into `theorem2` and `theorem2_of_theorem1`,
and constructs concrete `255 × 255` complex Hadamard matrices in both Case (i) and Case (ii) on
`SympVertex (GaloisField 2 2) 2` (`(q, m) = (4, 2)`), verifying joint satisfiability of all
standing and theorem hypotheses under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_1612_00926

open AssociationScheme Matrix
open scoped BigOperators

/-! ### Section 1: Unified Theorem 2 -/

section TheoremTwo

/-- Theorem 2: for every complex Hadamard matrix $W = \sum_{j=0}^4 w_j A_j$
given in Theorem 1(i) or Theorem 1(ii), the Nomura algebra $N(W)$ equals
$\mathrm{span}_{\mathbb{C}}\{I, J\}$ (dimension $2$), and $W$ is neither Hadamard-equivalent nor
Type-II-equivalent to any nontrivial generalized tensor product. -/
theorem theorem2 {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw₀ : w 0 = 1) (hw₄ : w 4 = 1) (hW : (schemeMatrix w A).IsHadamard)
    (hcase :
      (w 1 = 1 ∧
        w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0 ∧
        w 3 = 1) ∨
      (pairRatioSum w 0 1 = paramA01 q m ∧ w 2 = paramW2 q m (w 1) ∧ w 3 = 1)) :
    let W := schemeMatrix w A
    W.nomuraSubalgebra.toSubmodule =
        Submodule.span ℂ {(1 : Matrix X X ℂ), AssociationScheme.allOnes X ℂ} ∧
      Module.finrank ℂ W.nomuraSubalgebra.toSubmodule = 2 ∧
      (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
        2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
        ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
          (∀ α, (A' α).IsHadamard) → (∀ j, (B' j).IsHadamard) →
          ¬ W.IsHadamardEquiv (Matrix.genTensorProd A' B') ∧
            ¬ W.IsHadamardEquiv (Matrix.genTensorProdLeft A' B')) ∧
      (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
        2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
        ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
          (∀ α, (A' α).IsTypeII) → (∀ j, (B' j).IsTypeII) →
          ¬ W.IsTypeIIEquiv (Matrix.genTensorProd A' B') ∧
            ¬ W.IsTypeIIEquiv (Matrix.genTensorProdLeft A' B')) := by
  rcases hcase with ⟨hw₁, hw₂, hw₃⟩ | ⟨ha₀₁, hw₂, hw₃⟩
  · exact theorem2_caseOne hS hE hq hm hP hw₀ hw₁ hw₃ hw₄ hw₂ hW
  · exact theorem2_caseTwo hS hE hq hm hP hw₀ hw₃ hw₄ ha₀₁ hw₂ hW

/-- Branch-hypothesized form of Theorem 2, deducing the explicit weight
relations directly from `theorem1` and `(schemeMatrix w A).IsHadamard`. -/
theorem theorem2_of_theorem1 {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) {w : Fin 5 → ℂ}
    (hw₀ : w 0 = 1) (hw_ne : ∀ i, w i ≠ 0) (hw₄ : w 4 = 1)
    (hW : (schemeMatrix w A).IsHadamard)
    (hbranch : w 1 = 1 ∨ pairRatioSum w 0 1 = paramA01 q m) :
    let W := schemeMatrix w A
    W.nomuraSubalgebra.toSubmodule =
        Submodule.span ℂ {(1 : Matrix X X ℂ), AssociationScheme.allOnes X ℂ} ∧
      Module.finrank ℂ W.nomuraSubalgebra.toSubmodule = 2 ∧
      (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
        2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
        ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
          (∀ α, (A' α).IsHadamard) → (∀ j, (B' j).IsHadamard) →
          ¬ W.IsHadamardEquiv (Matrix.genTensorProd A' B') ∧
            ¬ W.IsHadamardEquiv (Matrix.genTensorProdLeft A' B')) ∧
      (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
        2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
        ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
          (∀ α, (A' α).IsTypeII) → (∀ j, (B' j).IsTypeII) →
          ¬ W.IsTypeIIEquiv (Matrix.genTensorProd A' B') ∧
            ¬ W.IsTypeIIEquiv (Matrix.genTensorProdLeft A' B')) := by
  have ht := theorem1 hS hE hq hm hP hw₀ hw_ne hw₄
  rcases hbranch with hw₁ | ha₀₁
  · exact theorem2 hS hE hq hm hP hw₀ hw₄ hW (Or.inl ⟨hw₁, (ht.1 hw₁).mp hW⟩)
  · exact theorem2 hS hE hq hm hP hw₀ hw₄ hW (Or.inr ⟨ha₀₁, (ht.2 ha₀₁).mp hW⟩)

end TheoremTwo

/-! ### Section 2: Joint Non-Vacuity Witnesses on `SympVertex (GaloisField 2 2) 2` (`|X| = 255`) -/

section ConcreteWitnesses

/-- Concrete Case (i) witness on `SympVertex (GaloisField 2 2) 2` (`(q, m) = (4, 2)`, `|X| = 255`):
constructs a genuine `255 × 255` complex Hadamard matrix satisfying every standing hypothesis and
conclusion of Theorem 1(i) and Theorem 2. -/
theorem schemeWitness_caseOne_f4_two :
    ∃ (_ : Fintype (SympVertex (GaloisField 2 2) 2))
      (_ : DecidableEq (SympVertex (GaloisField 2 2) 2)),
      Fintype.card (SympVertex (GaloisField 2 2) 2) = 255 ∧
        ∃ (A : Fin 5 → Matrix (SympVertex (GaloisField 2 2) 2)
            (SympVertex (GaloisField 2 2) 2) ℂ)
          (h : IsSymmAssociationScheme (0 : Fin 5) A)
          (E : Fin 5 → Matrix (SympVertex (GaloisField 2 2) 2)
            (SympVertex (GaloisField 2 2) 2) ℂ)
          (w : Fin 5 → ℂ),
          h.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E ∧
            firstEigenmatrix A E = sympTraceEigenmatrix 4 2 ∧
            w 0 = 1 ∧ (∀ i, w i ≠ 0) ∧ w 4 = 1 ∧ w 1 = 1 ∧
            (w 2 ^ 2 + (2 * ((4 : ℂ) ^ (2 * 2) - 2) / (4 : ℂ) ^ (2 * 2)) * w 2 + 1 = 0 ∧
              w 3 = 1) ∧
            (schemeMatrix w A).IsHadamard ∧
            (schemeMatrix w A).nomuraSubalgebra.toSubmodule =
              Submodule.span ℂ {(1 : Matrix (SympVertex (GaloisField 2 2) 2)
                (SympVertex (GaloisField 2 2) 2) ℂ),
                AssociationScheme.allOnes (SympVertex (GaloisField 2 2) 2) ℂ} ∧
            Module.finrank ℂ (schemeMatrix w A).nomuraSubalgebra.toSubmodule = 2 ∧
            (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
              2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
              ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
                (∀ α, (A' α).IsHadamard) → (∀ j, (B' j).IsHadamard) →
                ¬ (schemeMatrix w A).IsHadamardEquiv (Matrix.genTensorProd A' B') ∧
                  ¬ (schemeMatrix w A).IsHadamardEquiv (Matrix.genTensorProdLeft A' B')) ∧
            (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
              2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
              ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
                (∀ α, (A' α).IsTypeII) → (∀ j, (B' j).IsTypeII) →
                ¬ (schemeMatrix w A).IsTypeIIEquiv (Matrix.genTensorProd A' B') ∧
                  ¬ (schemeMatrix w A).IsTypeIIEquiv (Matrix.genTensorProdLeft A' B')) := by
  obtain ⟨instF, instD, hcard, A, hS, E, hE, hP⟩ := exists_sympTraceAdj_f4_two
  let w₂ : ℂ := (-127 / 128 : ℂ) + (Real.sqrt 255 / 128 : ℂ) * Complex.I
  let w : Fin 5 → ℂ := ![1, 1, w₂, 1, 1]
  have hsq : (Real.sqrt 255 : ℂ) ^ 2 = 255 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hroot : w 2 ^ 2 + (2 * ((4 : ℂ) ^ (2 * 2) - 2) / (4 : ℂ) ^ (2 * 2)) * w 2 + 1 = 0 := by
    change w₂ ^ 2 + (2 * ((4 : ℂ) ^ (2 * 2) - 2) / (4 : ℂ) ^ (2 * 2)) * w₂ + 1 = 0
    dsimp only [w₂]
    calc ((-127 / 128 : ℂ) + (Real.sqrt 255 / 128 : ℂ) * Complex.I) ^ 2 +
          (2 * ((4 : ℂ) ^ (2 * 2) - 2) / (4 : ℂ) ^ (2 * 2)) *
            ((-127 / 128 : ℂ) + (Real.sqrt 255 / 128 : ℂ) * Complex.I) + 1
        = ((127 ^ 2 - (Real.sqrt 255 : ℂ) ^ 2 - 2 * 127 * 127 + 128 ^ 2 : ℂ) +
            (2 * 127 * (Real.sqrt 255 : ℂ) - 2 * 127 * (Real.sqrt 255 : ℂ)) * Complex.I) /
            (128 ^ 2 : ℂ) := by
          ring_nf
          rw [Complex.I_sq]
          norm_num
      _ = 0 := by rw [hsq]; norm_num
  have hW : (schemeMatrix w A).IsHadamard :=
    isHadamard_of_caseOne hS hE (by decide) (by decide) hP rfl rfl rfl hroot rfl
  have hw_ne : ∀ i : Fin 5, w i ≠ 0 := fun i ↦ by
    have hn := norm_eq_one_of_isHadamard_schemeMatrix hS.isAssociationScheme hW i
    exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have h2 := theorem2 hS hE (by decide) (by decide) hP rfl rfl hW (Or.inl ⟨rfl, hroot, rfl⟩)
  exact ⟨instF, instD, hcard, A, hS, E, w, hE, hP, rfl, hw_ne, rfl, rfl, ⟨hroot, rfl⟩, hW, h2⟩

/-- Concrete Case (ii) witness on `SympVertex (GaloisField 2 2) 2` (`(q, m) = (4, 2)`, `|X| = 255`):
constructs a genuine `255 × 255` complex Hadamard matrix with `w 1 ≠ 1` satisfying every standing
hypothesis and conclusion of Theorem 1(ii) and Theorem 2. -/
theorem schemeWitness_caseTwo_f4_two :
    ∃ (_ : Fintype (SympVertex (GaloisField 2 2) 2))
      (_ : DecidableEq (SympVertex (GaloisField 2 2) 2)),
      Fintype.card (SympVertex (GaloisField 2 2) 2) = 255 ∧
        ∃ (A : Fin 5 → Matrix (SympVertex (GaloisField 2 2) 2)
            (SympVertex (GaloisField 2 2) 2) ℂ)
          (h : IsSymmAssociationScheme (0 : Fin 5) A)
          (E : Fin 5 → Matrix (SympVertex (GaloisField 2 2) 2)
            (SympVertex (GaloisField 2 2) 2) ℂ)
          (w : Fin 5 → ℂ),
          h.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E ∧
            firstEigenmatrix A E = sympTraceEigenmatrix 4 2 ∧
            w 0 = 1 ∧ (∀ i, w i ≠ 0) ∧ w 4 = 1 ∧ w 1 ≠ 1 ∧
            pairRatioSum w 0 1 = paramA01 4 2 ∧
            (w 2 = paramW2 4 2 (w 1) ∧ w 3 = 1) ∧
            (schemeMatrix w A).IsHadamard ∧
            (schemeMatrix w A).nomuraSubalgebra.toSubmodule =
              Submodule.span ℂ {(1 : Matrix (SympVertex (GaloisField 2 2) 2)
                (SympVertex (GaloisField 2 2) 2) ℂ),
                AssociationScheme.allOnes (SympVertex (GaloisField 2 2) 2) ℂ} ∧
            Module.finrank ℂ (schemeMatrix w A).nomuraSubalgebra.toSubmodule = 2 ∧
            (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
              2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
              ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
                (∀ α, (A' α).IsHadamard) → (∀ j, (B' j).IsHadamard) →
                ¬ (schemeMatrix w A).IsHadamardEquiv (Matrix.genTensorProd A' B') ∧
                  ¬ (schemeMatrix w A).IsHadamardEquiv (Matrix.genTensorProdLeft A' B')) ∧
            (∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
              2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
              ∀ (A' : Λ → Matrix I I ℂ) (B' : I → Matrix Λ Λ ℂ),
                (∀ α, (A' α).IsTypeII) → (∀ j, (B' j).IsTypeII) →
                ¬ (schemeMatrix w A).IsTypeIIEquiv (Matrix.genTensorProd A' B') ∧
                  ¬ (schemeMatrix w A).IsTypeIIEquiv (Matrix.genTensorProdLeft A' B')) := by
  obtain ⟨instF, instD, hcard, A, hS, E, hE, hP⟩ := exists_sympTraceAdj_f4_two
  let w₁ : ℂ := (619 / 704 : ℂ) + (Real.sqrt 112455 / 704 : ℂ) * Complex.I
  let w : Fin 5 → ℂ := ![1, w₁, paramW2 4 2 w₁, 1, 1]
  have ha01_val : paramA01 4 2 = (619 / 352 : ℂ) := by
    rw [paramA01_def]; norm_num
  have hsq : (Real.sqrt 112455 : ℂ) ^ 2 = 112455 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hroot : w 1 ^ 2 - paramA01 4 2 * w 1 + 1 = 0 := by
    change w₁ ^ 2 - paramA01 4 2 * w₁ + 1 = 0
    rw [ha01_val]
    dsimp only [w₁]
    calc ((619 / 704 : ℂ) + (Real.sqrt 112455 / 704 : ℂ) * Complex.I) ^ 2 -
          (619 / 352 : ℂ) * ((619 / 704 : ℂ) + (Real.sqrt 112455 / 704 : ℂ) * Complex.I) + 1
        = ((619 ^ 2 - (Real.sqrt 112455 : ℂ) ^ 2 - 2 * 619 ^ 2 + 704 ^ 2 : ℂ) +
            (2 * 619 * (Real.sqrt 112455 : ℂ) - 2 * 619 * (Real.sqrt 112455 : ℂ)) * Complex.I) /
            (704 ^ 2 : ℂ) := by
          ring_nf
          rw [Complex.I_sq]
          norm_num
      _ = 0 := by rw [hsq]; norm_num
  have hW : (schemeMatrix w A).IsHadamard :=
    isHadamard_of_caseTwo hS hE (by decide) (by decide) hP rfl rfl hroot rfl rfl
  have hw_ne : ∀ i : Fin 5, w i ≠ 0 := fun i ↦ by
    have hn := norm_eq_one_of_isHadamard_schemeMatrix hS.isAssociationScheme hW i
    exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hw1_ne_one : w 1 ≠ 1 := by
    intro h1
    rw [h1, ha01_val] at hroot
    norm_num at hroot
  have ha01 : pairRatioSum w 0 1 = paramA01 4 2 := by
    rw [pairRatioSum_apply, show w 0 = 1 from rfl, one_div, div_one]
    field_simp [hw_ne 1]
    linear_combination hroot
  have h2 := theorem2 hS hE (by decide) (by decide) hP rfl rfl hW (Or.inr ⟨ha01, rfl, rfl⟩)
  exact ⟨instF, instD, hcard, A, hS, E, w, hE, hP, rfl, hw_ne, rfl, hw1_ne_one, ha01,
    ⟨rfl, rfl⟩, hW, h2⟩

end ConcreteWitnesses

end Papers.arxiv_1612_00926
