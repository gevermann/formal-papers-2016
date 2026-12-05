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

public import Papers.arxiv_1612_00648.Preliminaries

/-!
# Directed Graph Matrices, Spectral Radii, and Spanning-Subdigraph Monotonicity

This module formalizes directed graph matrices, Perron–Frobenius irreducibility, and
spanning-subdigraph monotonicity from Sections 1 and 2 of Lihua You, Man Yang, Jinxi Li, and
Liyong Ren, *Spectrum of a class of matrices and its applications* (`arXiv:1612.00648v1`),
under standard Lean axioms. Extremal bounds for complete symmetric digraphs and directed cycles
live in `Papers/arxiv_1612_00648/DigraphExtremal.lean`.

## Main declarations

- **Directed graph matrices and spectral radii**:
  `digraphDegMatrix`, `digraphSignlessLapMatrix`, `digraphLapMatrix`, `digraphTransmission`,
  `digraphTransmissionMatrix`, `digraphDistMatrix`, `digraphDistSignlessLapMatrix`,
  `digraphDistLapMatrix`, `digraphAdjSpectralRadius`, `digraphSignlessLapSpectralRadius`,
  `digraphLapSpectralRadius`, `digraphDistSpectralRadius`, `digraphDistSignlessLapSpectralRadius`,
  `digraphDistLapSpectralRadius`, and isomorphism invariance.
- **Perron–Frobenius irreducibility and spanning-subdigraph monotonicity**:
  `isIrreducible_digraphAdjMatrix`, `isIrreducible_digraphSignlessLapMatrix`,
  `isIrreducible_digraphDistMatrix`, `isIrreducible_digraphDistSignlessLapMatrix`,
  `digraph_perron_frobenius`, `digraph_adj_signlessLap_mono`, `digraph_adj_signlessLap_lt_of_lt`,
  `digraph_dist_distSignlessLap_anti`, `digraph_dist_distSignlessLap_lt_of_lt`, and equality
  characterizations under spanning inclusion.

## Source correspondence

All references below correspond to `main.tex` (`arXiv:1612.00648v1`,
lines 127–238):
- Section 1 (lines 127–188): directed adjacency, (signless) Laplacian, distance, and distance
  (signless) Laplacian matrices and spectral radii, together with Perron–Frobenius irreducibility
  and positive unit eigenvectors (`[Nontrivial V]` is included when strict positivity or
  irreducibility is asserted, since a 1-vertex loopless digraph has zero matrix).
- Corollary 2.3: `digraph_adj_signlessLap_mono`,
  `digraph_adj_signlessLap_lt_of_lt`, `digraph_dist_distSignlessLap_anti`,
  `digraph_dist_distSignlessLap_lt_of_lt` (carrying `H.IsStronglyConnected` from part `(iii)` into
  part `(iv)`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_1612_00648

/-! ### 1. Directed Graph Matrices, Spectral Radii, and Spanning-Subdigraph Monotonicity -/

section DirectedGraphSpectra

variable {V W : Type*}

/-- Out-degree diagonal matrix `diag(D)` of a finite digraph `D`, with `(v, v)`-entry
`(D.outDegree v : ℝ)`. -/
noncomputable def digraphDegMatrix [Fintype V] (D : Digraph V) : Matrix V V ℝ := by
  classical exact Matrix.diagonal fun v ↦ (D.outDegree v : ℝ)

/-- Definitional unfolding of `digraphDegMatrix` for any `[DecidableEq V]`. -/
theorem digraphDegMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    digraphDegMatrix D = Matrix.diagonal fun v ↦ (D.outDegree v : ℝ) := by
  unfold digraphDegMatrix
  ext u v
  by_cases huv : u = v <;> simp [huv]

/-- Diagonal entry evaluation of `digraphDegMatrix`. -/
@[simp, grind =]
theorem digraphDegMatrix_apply_eq [Fintype V] (D : Digraph V) (v : V) :
    digraphDegMatrix D v v = (D.outDegree v : ℝ) := by
  classical simp [digraphDegMatrix_def]

/-- Off-diagonal entry evaluation of `digraphDegMatrix`. -/
@[simp, grind =]
theorem digraphDegMatrix_apply_ne [Fintype V] (D : Digraph V) {u v : V} (h : u ≠ v) :
    digraphDegMatrix D u v = 0 := by
  classical simp [digraphDegMatrix_def, h]

/-- Signless Laplacian matrix `Q(D) = diag(D) + A(D)` of a finite digraph `D`. -/
noncomputable def digraphSignlessLapMatrix [Fintype V] (D : Digraph V) : Matrix V V ℝ :=
  digraphDegMatrix D + D.adjMatrix ℝ

/-- Definitional unfolding of `digraphSignlessLapMatrix`. -/
theorem digraphSignlessLapMatrix_def [Fintype V] (D : Digraph V) :
    digraphSignlessLapMatrix D = digraphDegMatrix D + D.adjMatrix ℝ := rfl

/-- Diagonal entry of `digraphSignlessLapMatrix` on a loopless digraph. -/
theorem digraphSignlessLapMatrix_apply_eq_of_isLoopless [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (v : V) :
    digraphSignlessLapMatrix D v v = (D.outDegree v : ℝ) := by
  rw [digraphSignlessLapMatrix_def, Matrix.add_apply, digraphDegMatrix_apply_eq,
    D.adjMatrix_apply_of_not_adj (hD v), add_zero]

/-- Off-diagonal entry of `digraphSignlessLapMatrix`. -/
@[simp, grind =]
theorem digraphSignlessLapMatrix_apply_ne [Fintype V] (D : Digraph V) {u v : V} (h : u ≠ v) :
    digraphSignlessLapMatrix D u v = D.adjMatrix ℝ u v := by
  rw [digraphSignlessLapMatrix_def, Matrix.add_apply, digraphDegMatrix_apply_ne D h, zero_add]

/-- Every entry of `digraphSignlessLapMatrix D` is nonnegative. -/
theorem digraphSignlessLapMatrix_nonneg [Fintype V] (D : Digraph V) (u v : V) :
    0 ≤ digraphSignlessLapMatrix D u v := by
  classical
  rw [digraphSignlessLapMatrix_def, Matrix.add_apply]
  refine add_nonneg ?_ ?_
  · by_cases huv : u = v
    · subst huv
      simp
    · simp [huv]
  · simp only [Digraph.adjMatrix_apply]
    split_ifs <;> norm_num

/-- Each row sum of `digraphSignlessLapMatrix D` equals `2 * D.outDegree u`. -/
theorem matrixRowSum_digraphSignlessLapMatrix [Fintype V] (D : Digraph V) (u : V) :
    matrixRowSum (digraphSignlessLapMatrix D) u = 2 * (D.outDegree u : ℝ) := by
  classical
  rw [matrixRowSum_def]
  simp only [digraphSignlessLapMatrix_def, Matrix.add_apply, Finset.sum_add_distrib,
    digraphDegMatrix_def, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    D.sum_adjMatrix_row ℝ u]
  ring

/-- Laplacian matrix `L(D) = diag(D) - A(D)` of a finite digraph `D`. -/
noncomputable def digraphLapMatrix [Fintype V] (D : Digraph V) : Matrix V V ℝ :=
  digraphDegMatrix D - D.adjMatrix ℝ

/-- Definitional unfolding of `digraphLapMatrix`. -/
theorem digraphLapMatrix_def [Fintype V] (D : Digraph V) :
    digraphLapMatrix D = digraphDegMatrix D - D.adjMatrix ℝ := rfl

/-- Directed vertex transmission `Tr_D(u) = ∑ v, D.dist u v` of `u` in a finite digraph `D`. -/
noncomputable def digraphTransmission [Fintype V] (D : Digraph V) (u : V) : ℕ :=
  ∑ v : V, D.dist u v

/-- Definitional unfolding of `digraphTransmission`. -/
theorem digraphTransmission_def [Fintype V] (D : Digraph V) (u : V) :
    digraphTransmission D u = ∑ v : V, D.dist u v := rfl

/-- Digraph isomorphisms preserve `digraphTransmission`. -/
theorem digraphTransmission_eq_of_iso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (u : V) :
    digraphTransmission E (φ u) = digraphTransmission D u :=
  (Fintype.sum_equiv φ.toEquiv (fun v ↦ D.dist u v) (fun w ↦ E.dist (φ u) w)
    fun v ↦ (φ.dist_eq u v).symm).symm

/-- Directed distance matrix `D(D)` of a digraph `D`, with `(u, v)`-entry `(D.dist u v : ℝ)`. -/
noncomputable def digraphDistMatrix (D : Digraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ (D.dist u v : ℝ)

/-- Definitional unfolding of `digraphDistMatrix`. -/
theorem digraphDistMatrix_def (D : Digraph V) :
    digraphDistMatrix D = Matrix.of fun u v ↦ (D.dist u v : ℝ) := rfl

/-- Entrywise evaluation of `digraphDistMatrix`. -/
@[simp, grind =]
theorem digraphDistMatrix_apply (D : Digraph V) (u v : V) :
    digraphDistMatrix D u v = (D.dist u v : ℝ) := rfl

/-- Every entry of `digraphDistMatrix D` is nonnegative. -/
theorem digraphDistMatrix_nonneg (D : Digraph V) (u v : V) :
    0 ≤ digraphDistMatrix D u v :=
  Nat.cast_nonneg _

/-- Each row sum of `digraphDistMatrix D` equals `(digraphTransmission D u : ℝ)`. -/
theorem matrixRowSum_digraphDistMatrix [Fintype V] (D : Digraph V) (u : V) :
    matrixRowSum (digraphDistMatrix D) u = (digraphTransmission D u : ℝ) := by
  rw [matrixRowSum_def, digraphTransmission_def, Nat.cast_sum]
  rfl

/-- Diagonal vertex-transmission matrix `Tr(D)` of a finite digraph `D`. -/
noncomputable def digraphTransmissionMatrix [Fintype V] (D : Digraph V) : Matrix V V ℝ := by
  classical exact Matrix.diagonal fun u ↦ (digraphTransmission D u : ℝ)

/-- Definitional unfolding of `digraphTransmissionMatrix` for any `[DecidableEq V]`. -/
theorem digraphTransmissionMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    digraphTransmissionMatrix D = Matrix.diagonal fun u ↦ (digraphTransmission D u : ℝ) := by
  unfold digraphTransmissionMatrix
  ext u v
  by_cases huv : u = v <;> simp [huv]

/-- Diagonal entry evaluation of `digraphTransmissionMatrix`. -/
@[simp, grind =]
theorem digraphTransmissionMatrix_apply_eq [Fintype V] (D : Digraph V) (u : V) :
    digraphTransmissionMatrix D u u = (digraphTransmission D u : ℝ) := by
  classical simp [digraphTransmissionMatrix_def]

/-- Off-diagonal entry evaluation of `digraphTransmissionMatrix`. -/
@[simp, grind =]
theorem digraphTransmissionMatrix_apply_ne [Fintype V] (D : Digraph V) {u v : V} (h : u ≠ v) :
    digraphTransmissionMatrix D u v = 0 := by
  classical simp [digraphTransmissionMatrix_def, h]

/-- Directed distance signless Laplacian matrix `Q_D(D) = Tr(D) + D(D)`. -/
noncomputable def digraphDistSignlessLapMatrix [Fintype V] (D : Digraph V) : Matrix V V ℝ :=
  digraphTransmissionMatrix D + digraphDistMatrix D

/-- Definitional unfolding of `digraphDistSignlessLapMatrix`. -/
theorem digraphDistSignlessLapMatrix_def [Fintype V] (D : Digraph V) :
    digraphDistSignlessLapMatrix D = digraphTransmissionMatrix D + digraphDistMatrix D := rfl

/-- Diagonal entry evaluation of `digraphDistSignlessLapMatrix`. -/
@[simp, grind =]
theorem digraphDistSignlessLapMatrix_apply_eq [Fintype V] (D : Digraph V) (u : V) :
    digraphDistSignlessLapMatrix D u u = (digraphTransmission D u : ℝ) := by
  simp [digraphDistSignlessLapMatrix_def]

/-- Off-diagonal entry evaluation of `digraphDistSignlessLapMatrix`. -/
@[simp, grind =]
theorem digraphDistSignlessLapMatrix_apply_ne [Fintype V] (D : Digraph V) {u v : V} (h : u ≠ v) :
    digraphDistSignlessLapMatrix D u v = (D.dist u v : ℝ) := by
  simp [digraphDistSignlessLapMatrix_def, h]

/-- Every entry of `digraphDistSignlessLapMatrix D` is nonnegative. -/
theorem digraphDistSignlessLapMatrix_nonneg [Fintype V] (D : Digraph V) (u v : V) :
    0 ≤ digraphDistSignlessLapMatrix D u v := by
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv]

/-- Each row sum of `digraphDistSignlessLapMatrix D` equals `2 * digraphTransmission D u`. -/
theorem matrixRowSum_digraphDistSignlessLapMatrix [Fintype V] (D : Digraph V) (u : V) :
    matrixRowSum (digraphDistSignlessLapMatrix D) u = 2 * (digraphTransmission D u : ℝ) := by
  classical
  rw [matrixRowSum_def]
  simp only [digraphDistSignlessLapMatrix_def, Matrix.add_apply, Finset.sum_add_distrib,
    digraphTransmissionMatrix_def, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ← matrixRowSum_def, matrixRowSum_digraphDistMatrix]
  ring

/-- Directed distance Laplacian matrix `L_D(D) = Tr(D) - D(D)`. -/
noncomputable def digraphDistLapMatrix [Fintype V] (D : Digraph V) : Matrix V V ℝ :=
  digraphTransmissionMatrix D - digraphDistMatrix D

/-- Definitional unfolding of `digraphDistLapMatrix`. -/
theorem digraphDistLapMatrix_def [Fintype V] (D : Digraph V) :
    digraphDistLapMatrix D = digraphTransmissionMatrix D - digraphDistMatrix D := rfl

/-- Adjacency spectral radius `ρ(D)` of a finite digraph `D`. -/
noncomputable def digraphAdjSpectralRadius [Fintype V] (D : Digraph V) : ℝ :=
  (D.adjMatrix ℝ).realSpectralRadius

/-- Definitional unfolding of `digraphAdjSpectralRadius`. -/
theorem digraphAdjSpectralRadius_def [Fintype V] (D : Digraph V) :
    digraphAdjSpectralRadius D = (D.adjMatrix ℝ).realSpectralRadius := rfl

/-- Signless Laplacian spectral radius `q(D)` of a finite digraph `D`. -/
noncomputable def digraphSignlessLapSpectralRadius [Fintype V] (D : Digraph V) : ℝ :=
  (digraphSignlessLapMatrix D).realSpectralRadius

/-- Definitional unfolding of `digraphSignlessLapSpectralRadius`. -/
theorem digraphSignlessLapSpectralRadius_def [Fintype V] (D : Digraph V) :
    digraphSignlessLapSpectralRadius D = (digraphSignlessLapMatrix D).realSpectralRadius := rfl

/-- Laplacian spectral radius `μ(D)` of a finite digraph `D`. -/
noncomputable def digraphLapSpectralRadius [Fintype V] (D : Digraph V) : ℝ :=
  (digraphLapMatrix D).realSpectralRadius

/-- Definitional unfolding of `digraphLapSpectralRadius`. -/
theorem digraphLapSpectralRadius_def [Fintype V] (D : Digraph V) :
    digraphLapSpectralRadius D = (digraphLapMatrix D).realSpectralRadius := rfl

/-- Distance spectral radius `ρ^D(D)` of a finite digraph `D`. -/
noncomputable def digraphDistSpectralRadius [Fintype V] (D : Digraph V) : ℝ :=
  (digraphDistMatrix D).realSpectralRadius

/-- Definitional unfolding of `digraphDistSpectralRadius`. -/
theorem digraphDistSpectralRadius_def [Fintype V] (D : Digraph V) :
    digraphDistSpectralRadius D = (digraphDistMatrix D).realSpectralRadius := rfl

/-- Distance signless Laplacian spectral radius `q^D(D)` of a finite digraph `D`. -/
noncomputable def digraphDistSignlessLapSpectralRadius [Fintype V] (D : Digraph V) : ℝ :=
  (digraphDistSignlessLapMatrix D).realSpectralRadius

/-- Definitional unfolding of `digraphDistSignlessLapSpectralRadius`. -/
theorem digraphDistSignlessLapSpectralRadius_def [Fintype V] (D : Digraph V) :
    digraphDistSignlessLapSpectralRadius D =
      (digraphDistSignlessLapMatrix D).realSpectralRadius := rfl

/-- Distance Laplacian spectral radius `μ^D(D)` of a finite digraph `D`. -/
noncomputable def digraphDistLapSpectralRadius [Fintype V] (D : Digraph V) : ℝ :=
  (digraphDistLapMatrix D).realSpectralRadius

/-- Definitional unfolding of `digraphDistLapSpectralRadius`. -/
theorem digraphDistLapSpectralRadius_def [Fintype V] (D : Digraph V) :
    digraphDistLapSpectralRadius D = (digraphDistLapMatrix D).realSpectralRadius := rfl

/-- Reindexing `D.adjMatrix ℝ` along a digraph isomorphism `φ : D.Iso E` yields `E.adjMatrix ℝ`. -/
theorem reindex_digraphAdjMatrix {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (D.adjMatrix ℝ).reindex φ.toEquiv φ.toEquiv = E.adjMatrix ℝ := by
  classical
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Digraph.adjMatrix_apply,
    Digraph.adjMatrix_apply]
  have hadj : D.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) ↔ E.Adj u v := by
    change D.Adj (φ.symm u) (φ.symm v) ↔ E.Adj u v
    simpa only [φ.apply_symm_apply] using (φ.map_rel_iff (a := φ.symm u) (b := φ.symm v)).symm
  by_cases h1 : D.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v)
  · have h2 : E.Adj u v := hadj.mp h1
    simp [h1, h2]
  · have h2 : ¬ E.Adj u v := mt hadj.mpr h1
    simp [h1, h2]

/-- Reindexing `digraphDegMatrix D` along `φ : D.Iso E` yields `digraphDegMatrix E`. -/
theorem reindex_digraphDegMatrix [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    (digraphDegMatrix D).reindex φ.toEquiv φ.toEquiv = digraphDegMatrix E := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change digraphDegMatrix D (φ.symm u) (φ.symm v) = digraphDegMatrix E u v
  by_cases huv : u = v
  · subst huv
    have hd := φ.outDegree_eq (φ.symm u)
    rw [φ.apply_symm_apply] at hd
    simp [hd]
  · simp [huv, φ.symm.injective.ne huv]

/-- Reindexing `digraphSignlessLapMatrix D` along `φ : D.Iso E`. -/
theorem reindex_digraphSignlessLapMatrix [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    (digraphSignlessLapMatrix D).reindex φ.toEquiv φ.toEquiv = digraphSignlessLapMatrix E := by
  ext u v
  simpa only [digraphSignlessLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply] using
    congrArg₂ (· + ·) (congrFun (congrFun (reindex_digraphDegMatrix φ) u) v)
      (congrFun (congrFun (reindex_digraphAdjMatrix φ) u) v)

/-- Reindexing `digraphLapMatrix D` along `φ : D.Iso E`. -/
theorem reindex_digraphLapMatrix [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    (digraphLapMatrix D).reindex φ.toEquiv φ.toEquiv = digraphLapMatrix E := by
  ext u v
  simpa only [digraphLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sub_apply] using
    congrArg₂ (· - ·) (congrFun (congrFun (reindex_digraphDegMatrix φ) u) v)
      (congrFun (congrFun (reindex_digraphAdjMatrix φ) u) v)

/-- Reindexing `digraphDistMatrix D` along `φ : D.Iso E`. -/
theorem reindex_digraphDistMatrix {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (digraphDistMatrix D).reindex φ.toEquiv φ.toEquiv = digraphDistMatrix E := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, digraphDistMatrix_apply,
    digraphDistMatrix_apply]
  have hd := φ.dist_eq (φ.symm u) (φ.symm v)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at hd
  exact congrArg Nat.cast hd.symm

/-- Reindexing `digraphTransmissionMatrix D` along `φ : D.Iso E`. -/
theorem reindex_digraphTransmissionMatrix [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    (digraphTransmissionMatrix D).reindex φ.toEquiv φ.toEquiv = digraphTransmissionMatrix E := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change digraphTransmissionMatrix D (φ.symm u) (φ.symm v) = digraphTransmissionMatrix E u v
  by_cases huv : u = v
  · subst huv
    have ht := digraphTransmission_eq_of_iso φ (φ.symm u)
    rw [φ.apply_symm_apply] at ht
    simp [ht]
  · simp [huv, φ.symm.injective.ne huv]

/-- Reindexing `digraphDistSignlessLapMatrix D` along `φ : D.Iso E`. -/
theorem reindex_digraphDistSignlessLapMatrix [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) :
    (digraphDistSignlessLapMatrix D).reindex φ.toEquiv φ.toEquiv =
      digraphDistSignlessLapMatrix E := by
  ext u v
  simpa only [digraphDistSignlessLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply] using
    congrArg₂ (· + ·) (congrFun (congrFun (reindex_digraphTransmissionMatrix φ) u) v)
      (congrFun (congrFun (reindex_digraphDistMatrix φ) u) v)

/-- Reindexing `digraphDistLapMatrix D` along `φ : D.Iso E`. -/
theorem reindex_digraphDistLapMatrix [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    (digraphDistLapMatrix D).reindex φ.toEquiv φ.toEquiv = digraphDistLapMatrix E := by
  ext u v
  simpa only [digraphDistLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sub_apply] using
    congrArg₂ (· - ·) (congrFun (congrFun (reindex_digraphTransmissionMatrix φ) u) v)
      (congrFun (congrFun (reindex_digraphDistMatrix φ) u) v)

/-- Isomorphic finite digraphs have equal `digraphAdjSpectralRadius`. -/
theorem digraphAdjSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    digraphAdjSpectralRadius D = digraphAdjSpectralRadius E := by
  rw [digraphAdjSpectralRadius_def, digraphAdjSpectralRadius_def, ← reindex_digraphAdjMatrix φ,
    realSpectralRadius_reindex]

/-- Isomorphic finite digraphs have equal `digraphSignlessLapSpectralRadius`. -/
theorem digraphSignlessLapSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) :
    digraphSignlessLapSpectralRadius D = digraphSignlessLapSpectralRadius E := by
  rw [digraphSignlessLapSpectralRadius_def, digraphSignlessLapSpectralRadius_def,
    ← reindex_digraphSignlessLapMatrix φ, realSpectralRadius_reindex]

/-- Isomorphic finite digraphs have equal `digraphLapSpectralRadius`. -/
theorem digraphLapSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    digraphLapSpectralRadius D = digraphLapSpectralRadius E := by
  rw [digraphLapSpectralRadius_def, digraphLapSpectralRadius_def, ← reindex_digraphLapMatrix φ,
    realSpectralRadius_reindex]

/-- Isomorphic finite digraphs have equal `digraphDistSpectralRadius`. -/
theorem digraphDistSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    digraphDistSpectralRadius D = digraphDistSpectralRadius E := by
  rw [digraphDistSpectralRadius_def, digraphDistSpectralRadius_def, ← reindex_digraphDistMatrix φ,
    realSpectralRadius_reindex]

/-- Isomorphic finite digraphs have equal `digraphDistSignlessLapSpectralRadius`. -/
theorem digraphDistSignlessLapSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) :
    digraphDistSignlessLapSpectralRadius D = digraphDistSignlessLapSpectralRadius E := by
  rw [digraphDistSignlessLapSpectralRadius_def, digraphDistSignlessLapSpectralRadius_def,
    ← reindex_digraphDistSignlessLapMatrix φ, realSpectralRadius_reindex]

/-- Isomorphic finite digraphs have equal `digraphDistLapSpectralRadius`. -/
theorem digraphDistLapSpectralRadius_eq_of_iso [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) :
    digraphDistLapSpectralRadius D = digraphDistLapSpectralRadius E := by
  rw [digraphDistLapSpectralRadius_def, digraphDistLapSpectralRadius_def,
    ← reindex_digraphDistLapMatrix φ, realSpectralRadius_reindex]

lemma digraphAdjMatrix_nonneg (D : Digraph V) (u v : V) :
    0 ≤ D.adjMatrix ℝ u v := by
  classical
  simp only [Digraph.adjMatrix_apply]
  split_ifs <;> norm_num

/-- For any strongly connected digraph `D` on a nontrivial vertex type, `D.adjMatrix ℝ` is
irreducible. -/
theorem isIrreducible_digraphAdjMatrix [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    (D.adjMatrix ℝ).IsIrreducible := by
  refine ⟨digraphAdjMatrix_nonneg D, fun i j ↦ ?_⟩
  let F : @Prefunctor V ⟨D.AdjHom⟩ V (D.adjMatrix ℝ).toQuiver :=
    @Prefunctor.mk V ⟨D.AdjHom⟩ V (D.adjMatrix ℝ).toQuiver id fun {u v} e ↦
      ⟨by change 0 < D.adjMatrix ℝ u v; rw [D.adjMatrix_apply_of_adj e.down]; exact zero_lt_one⟩
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨p₁, -, hp₁⟩ := hD.exists_isPath_length_eq_dist i k
  obtain ⟨p₂, -, _⟩ := hD.exists_isPath_length_eq_dist k j
  have hp₁_pos : 0 < p₁.length := hp₁ ▸ hD.dist_pos_of_ne hki.symm
  let p : TauCeti.ArrowWalk D.AdjHom i j := p₁.comp p₂
  refine ⟨@Prefunctor.mapPath V ⟨D.AdjHom⟩ V (D.adjMatrix ℝ).toQuiver F i j p, ?_⟩
  rw [@Prefunctor.length_mapPath V V ⟨D.AdjHom⟩ (D.adjMatrix ℝ).toQuiver F i j p]
  have hplen : p.length = p₁.length + p₂.length :=
    @Quiver.Path.length_comp V ⟨D.AdjHom⟩ i k p₁ j p₂
  change 0 < p.length
  omega

/-- For any strongly connected finite digraph `D` on a nontrivial vertex type,
`digraphSignlessLapMatrix D` is irreducible. -/
theorem isIrreducible_digraphSignlessLapMatrix [Fintype V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    (digraphSignlessLapMatrix D).IsIrreducible := by
  refine isIrreducible_of_matrixLe (isIrreducible_digraphAdjMatrix hD) fun u v ↦ ?_
  rw [digraphSignlessLapMatrix_def, Matrix.add_apply]
  refine le_add_of_nonneg_left ?_
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv]

/-- For any loopless strongly connected digraph `D` on a nontrivial vertex type,
`digraphDistMatrix D` is irreducible. -/
theorem isIrreducible_digraphDistMatrix [Nontrivial V] {D : Digraph V} (hloop : D.IsLoopless)
    (hD : D.IsStronglyConnected) :
    (digraphDistMatrix D).IsIrreducible := by
  refine isIrreducible_of_matrixLe (isIrreducible_digraphAdjMatrix hD) fun u v ↦ ?_
  classical
  simp only [Digraph.adjMatrix_apply, digraphDistMatrix_apply]
  split_ifs with huv
  · exact_mod_cast hD.dist_pos_of_ne (hloop.ne_of_adj huv)
  · exact Nat.cast_nonneg _

/-- For any loopless strongly connected finite digraph `D` on a nontrivial vertex type,
`digraphDistSignlessLapMatrix D` is irreducible. -/
theorem isIrreducible_digraphDistSignlessLapMatrix [Fintype V] [Nontrivial V] {D : Digraph V}
    (hloop : D.IsLoopless) (hD : D.IsStronglyConnected) :
    (digraphDistSignlessLapMatrix D).IsIrreducible := by
  refine isIrreducible_of_matrixLe (isIrreducible_digraphDistMatrix hloop hD) fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv]

/-- Perron–Frobenius positivity and positive unit eigenvectors for `A(D)`, `Q(D)`, `D(D)`, and
`Q_D(D)` of a loopless strongly connected finite digraph on a nontrivial vertex type. -/
theorem digraph_perron_frobenius [Fintype V] [Nontrivial V] {D : Digraph V}
    (hloop : D.IsLoopless) (hD : D.IsStronglyConnected) :
    (0 < digraphAdjSpectralRadius D ∧
      ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
        D.adjMatrix ℝ *ᵥ v = digraphAdjSpectralRadius D • v) ∧
    (0 < digraphSignlessLapSpectralRadius D ∧
      ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
        digraphSignlessLapMatrix D *ᵥ v = digraphSignlessLapSpectralRadius D • v) ∧
    (0 < digraphDistSpectralRadius D ∧
      ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
        digraphDistMatrix D *ᵥ v = digraphDistSpectralRadius D • v) ∧
    (0 < digraphDistSignlessLapSpectralRadius D ∧
      ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
        digraphDistSignlessLapMatrix D *ᵥ v = digraphDistSignlessLapSpectralRadius D • v) :=
  ⟨exists_pos_unit_eigenvector_of_isIrreducible (isIrreducible_digraphAdjMatrix hD),
    exists_pos_unit_eigenvector_of_isIrreducible (isIrreducible_digraphSignlessLapMatrix hD),
    exists_pos_unit_eigenvector_of_isIrreducible (isIrreducible_digraphDistMatrix hloop hD),
    exists_pos_unit_eigenvector_of_isIrreducible
      (isIrreducible_digraphDistSignlessLapMatrix hloop hD)⟩

private lemma digraphAdjMatrix_le_of_le {H G : Digraph V} (hHG : H ≤ G) :
    matrixLe (H.adjMatrix ℝ) (G.adjMatrix ℝ) := fun u v ↦ by
  classical
  simp only [Digraph.adjMatrix_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hHG h1) h2
  · exact zero_le_one
  · exact le_rfl

private lemma digraphSignlessLapMatrix_le_of_le [Fintype V] {H G : Digraph V} (hHG : H ≤ G) :
    matrixLe (digraphSignlessLapMatrix H) (digraphSignlessLapMatrix G) := fun u v ↦ by
  rw [digraphSignlessLapMatrix_def, digraphSignlessLapMatrix_def, Matrix.add_apply,
    Matrix.add_apply]
  refine add_le_add ?_ (digraphAdjMatrix_le_of_le hHG u v)
  by_cases huv : u = v
  · subst huv
    simpa only [digraphDegMatrix_apply_eq] using
      Nat.cast_le (α := ℝ).mpr (Digraph.outDegree_mono hHG u)
  · simp [huv]

private lemma nontrivial_of_lt_digraph {H G : Digraph V} (hG : G.IsLoopless) (hHG : H < G) :
    Nontrivial V := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  apply hHG.ne
  ext u v
  cases Subsingleton.elim u v
  exact ⟨fun h ↦ hHG.le h, fun h ↦ absurd h (hG u)⟩

/-- Spanning-subdigraph monotonicity for `ρ(D)` and `q(D)`: if `H ≤ G`, then `ρ(H) ≤ ρ(G)` and
`q(H) ≤ q(G)`. -/
theorem digraph_adj_signlessLap_mono [Fintype V] {H G : Digraph V} (hHG : H ≤ G) :
    digraphAdjSpectralRadius H ≤ digraphAdjSpectralRadius G ∧
      digraphSignlessLapSpectralRadius H ≤ digraphSignlessLapSpectralRadius G :=
  ⟨realSpectralRadius_mono (digraphAdjMatrix_nonneg H) (digraphAdjMatrix_le_of_le hHG),
    realSpectralRadius_mono (digraphSignlessLapMatrix_nonneg H)
      (digraphSignlessLapMatrix_le_of_le hHG)⟩

/-- Strict spanning-subdigraph monotonicity for `ρ(D)` and `q(D)` when `G` is loopless and strongly
connected and `H < G`. -/
theorem digraph_adj_signlessLap_lt_of_lt [Fintype V] {H G : Digraph V} (hG_loop : G.IsLoopless)
    (hG : G.IsStronglyConnected) (hHG : H < G) :
    digraphAdjSpectralRadius H < digraphAdjSpectralRadius G ∧
      digraphSignlessLapSpectralRadius H < digraphSignlessLapSpectralRadius G := by
  have : Nontrivial V := nontrivial_of_lt_digraph hG_loop hHG
  obtain ⟨u, v, huvG, huvH⟩ : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra! hall
    exact hHG.ne (Digraph.ext (funext₂ fun a b ↦ propext ⟨fun h ↦ hHG.le h, hall a b⟩))
  have hne : u ≠ v := hG_loop.ne_of_adj huvG
  refine ⟨realSpectralRadius_lt_of_matrixLt (isIrreducible_digraphAdjMatrix hG)
      (digraphAdjMatrix_nonneg H) ⟨digraphAdjMatrix_le_of_le hHG.le, fun hEq ↦ ?_⟩,
    realSpectralRadius_lt_of_matrixLt (isIrreducible_digraphSignlessLapMatrix hG)
      (digraphSignlessLapMatrix_nonneg H) ⟨digraphSignlessLapMatrix_le_of_le hHG.le, fun hEq ↦ ?_⟩⟩
  · have hij := congrFun (congrFun hEq u) v
    rw [H.adjMatrix_apply_of_not_adj huvH, G.adjMatrix_apply_of_adj huvG] at hij
    norm_num at hij
  · have hij := congrFun (congrFun hEq u) v
    rw [digraphSignlessLapMatrix_apply_ne H hne, digraphSignlessLapMatrix_apply_ne G hne,
      H.adjMatrix_apply_of_not_adj huvH, G.adjMatrix_apply_of_adj huvG] at hij
    norm_num at hij

private lemma digraph_dist_le_of_le {H G : Digraph V} (hH : H.IsStronglyConnected) (hHG : H ≤ G)
    (u v : V) : G.dist u v ≤ H.dist u v := by
  obtain ⟨p, -, hp⟩ := hH.exists_isPath_length_eq_dist u v
  let hom : H.Hom G := ⟨id, fun {a b} hab ↦ hHG hab⟩
  have hlen : (hom.mapArrowWalk p).length = H.dist u v :=
    (hom.length_mapArrowWalk p).trans hp
  rw [← hlen]
  exact (hH.mono hHG).dist_le_length (hom.mapArrowWalk p)

/-- Spanning-subdigraph antitonicity for `ρ^D(D)` and `q^D(D)` on strongly connected finite
digraphs: if `H` is strongly connected and `H ≤ G`, then `ρ^D(G) ≤ ρ^D(H)` and
`q^D(G) ≤ q^D(H)`. -/
theorem digraph_dist_distSignlessLap_anti [Fintype V] {H G : Digraph V}
    (hH : H.IsStronglyConnected) (hHG : H ≤ G) :
    digraphDistSpectralRadius G ≤ digraphDistSpectralRadius H ∧
      digraphDistSignlessLapSpectralRadius G ≤ digraphDistSignlessLapSpectralRadius H := by
  have hdist : ∀ u v, G.dist u v ≤ H.dist u v := digraph_dist_le_of_le hH hHG
  have htr : ∀ u, digraphTransmission G u ≤ digraphTransmission H u := fun u ↦
    Finset.sum_le_sum fun v _ ↦ hdist u v
  refine ⟨realSpectralRadius_mono (digraphDistMatrix_nonneg G) fun u v ↦ ?_,
    realSpectralRadius_mono (digraphDistSignlessLapMatrix_nonneg G) fun u v ↦ ?_⟩
  · simpa only [digraphDistMatrix_apply] using Nat.cast_le (α := ℝ).mpr (hdist u v)
  · by_cases huv : u = v
    · subst huv
      simpa only [digraphDistSignlessLapMatrix_apply_eq] using Nat.cast_le (α := ℝ).mpr (htr u)
    · simpa only [digraphDistSignlessLapMatrix_apply_ne _ huv] using
        Nat.cast_le (α := ℝ).mpr (hdist u v)

/-- Strict spanning-subdigraph antitonicity for `ρ^D(D)` and `q^D(D)` when `G` is loopless, `H` is
strongly connected, and `H < G`. -/
theorem digraph_dist_distSignlessLap_lt_of_lt [Fintype V] {H G : Digraph V}
    (hG_loop : G.IsLoopless) (hH : H.IsStronglyConnected) (hHG : H < G) :
    digraphDistSpectralRadius G < digraphDistSpectralRadius H ∧
      digraphDistSignlessLapSpectralRadius G < digraphDistSignlessLapSpectralRadius H := by
  have : Nontrivial V := nontrivial_of_lt_digraph hG_loop hHG
  have hH_loop : H.IsLoopless := hG_loop.anti hHG.le
  have hG : G.IsStronglyConnected := hH.mono hHG.le
  have hdist : ∀ u v, G.dist u v ≤ H.dist u v := digraph_dist_le_of_le hH hHG.le
  have htr : ∀ u, digraphTransmission G u ≤ digraphTransmission H u := fun u ↦
    Finset.sum_le_sum fun v _ ↦ hdist u v
  obtain ⟨u, v, huvG, huvH⟩ : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra! hall
    exact hHG.ne (Digraph.ext (funext₂ fun a b ↦ propext ⟨fun h ↦ hHG.le h, hall a b⟩))
  have hne : u ≠ v := hG_loop.ne_of_adj huvG
  have hdG : G.dist u v = 1 := hG.dist_eq_one_of_adj_of_ne huvG hne
  have hdH_ne1 : H.dist u v ≠ 1 := fun h1 ↦ huvH (hH.dist_eq_one_iff.mp h1).1
  have hdH_gt : 1 < H.dist u v := lt_of_le_of_ne (hH.dist_pos_of_ne hne) hdH_ne1.symm
  refine ⟨realSpectralRadius_lt_of_matrixLt (isIrreducible_digraphDistMatrix hH_loop hH)
      (digraphDistMatrix_nonneg G) ⟨fun a b ↦ ?_, fun hEq ↦ ?_⟩,
    realSpectralRadius_lt_of_matrixLt (isIrreducible_digraphDistSignlessLapMatrix hH_loop hH)
      (digraphDistSignlessLapMatrix_nonneg G) ⟨fun a b ↦ ?_, fun hEq ↦ ?_⟩⟩
  · simpa only [digraphDistMatrix_apply] using Nat.cast_le (α := ℝ).mpr (hdist a b)
  · have hij : (G.dist u v : ℝ) = (H.dist u v : ℝ) := congrFun (congrFun hEq u) v
    have hij_nat : G.dist u v = H.dist u v := Nat.cast_injective hij
    omega
  · by_cases hab : a = b
    · subst hab
      simpa only [digraphDistSignlessLapMatrix_apply_eq] using Nat.cast_le (α := ℝ).mpr (htr a)
    · simpa only [digraphDistSignlessLapMatrix_apply_ne _ hab] using
        Nat.cast_le (α := ℝ).mpr (hdist a b)
  · have hij := congrFun (congrFun hEq u) v
    simp only [digraphDistSignlessLapMatrix_apply_ne _ hne, Nat.cast_inj] at hij
    omega

/-- Equality characterization for `ρ(H) = ρ(G)` under `H ≤ G` when `G` is loopless and strongly
connected. -/
theorem digraphAdjSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : Digraph V}
    (hG_loop : G.IsLoopless) (hG : G.IsStronglyConnected) (hHG : H ≤ G) :
    digraphAdjSpectralRadius H = digraphAdjSpectralRadius G ↔ H = G :=
  ⟨fun h ↦ by_contra fun hne ↦
      (digraph_adj_signlessLap_lt_of_lt hG_loop hG (lt_of_le_of_ne hHG hne)).1.ne h,
    fun h ↦ h ▸ rfl⟩

/-- Equality characterization for `q(H) = q(G)` under `H ≤ G` when `G` is loopless and strongly
connected. -/
theorem digraphSignlessLapSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : Digraph V}
    (hG_loop : G.IsLoopless) (hG : G.IsStronglyConnected) (hHG : H ≤ G) :
    digraphSignlessLapSpectralRadius H = digraphSignlessLapSpectralRadius G ↔ H = G :=
  ⟨fun h ↦ by_contra fun hne ↦
      (digraph_adj_signlessLap_lt_of_lt hG_loop hG (lt_of_le_of_ne hHG hne)).2.ne h,
    fun h ↦ h ▸ rfl⟩

/-- Equality characterization for `ρ^D(G) = ρ^D(H)` under `H ≤ G` when `G` is loopless and `H` is
strongly connected. -/
theorem digraphDistSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : Digraph V}
    (hG_loop : G.IsLoopless) (hH : H.IsStronglyConnected) (hHG : H ≤ G) :
    digraphDistSpectralRadius G = digraphDistSpectralRadius H ↔ H = G :=
  ⟨fun h ↦ by_contra fun hne ↦
      (digraph_dist_distSignlessLap_lt_of_lt hG_loop hH (lt_of_le_of_ne hHG hne)).1.ne h,
    fun h ↦ h ▸ rfl⟩

/-- Equality characterization for `q^D(G) = q^D(H)` under `H ≤ G` when `G` is loopless and `H` is
strongly connected. -/
theorem digraphDistSignlessLapSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : Digraph V}
    (hG_loop : G.IsLoopless) (hH : H.IsStronglyConnected) (hHG : H ≤ G) :
    digraphDistSignlessLapSpectralRadius G = digraphDistSignlessLapSpectralRadius H ↔ H = G :=
  ⟨fun h ↦ by_contra fun hne ↦
      (digraph_dist_distSignlessLap_lt_of_lt hG_loop hH (lt_of_le_of_ne hHG hne)).2.ne h,
    fun h ↦ h ▸ rfl⟩

end DirectedGraphSpectra

end Papers.arxiv_1612_00648
