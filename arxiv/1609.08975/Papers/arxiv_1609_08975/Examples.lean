module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "From observables and
   states to Hilbert space and back: a 2-categorical adjunction", arXiv:1609.08975 (v2),
   https://arxiv.org/abs/1609.08975, DOI: https://doi.org/10.1007/s10485-018-9522-6. Original
   paper copyright (c) 2016 Arthur J. Parzygnat, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_1609_08975.Adjunction

/-!
# Qubit and EPR Singlet Examples for the GNS Adjunction

Formalization of Section 6 and the Section 4 same-algebra GNS intertwiner counterexample of
Arthur J. Parzygnat, *"From observables and states to Hilbert space and back: a 2-categorical
adjunction"* (`arXiv:1609.08975v2`), under standard Lean axioms, with non-vacuity checks for
`gnsAdjunctionAt` and `gnsCounitModification`.

## Main declarations

* `Papers.arxiv_1609_08975.QubitSpace`, `QubitAlg`, `qubitPointedRep`, `qubitState`, `qubitUnit`,
  `qubitState_nullIdeal_eq_span`, `gnsClass_qubitState_inner`, `segalMap_qubitPointedRep_unitary`.
* `Papers.arxiv_1609_08975.EPRSpace`, `EPRAlg`, `eprTensorStarAlgHom`, `eprSinglet`, `eprState`,
  `obs1Embed`, `eprReducedState`, `eprReducedState_nullIdeal_eq_bot`, `eprReducedIntertwiner`,
  `eprReducedIntertwiner_unitary`.
* `Papers.arxiv_1609_08975.nonCyclicProductRep`, `not_isCyclic_nonCyclicProductRep`,
  `not_surjective_segalMap_nonCyclicProductRep`, `gnsAdjunctionAt_qubit_homEquiv_segalMap`,
  `gnsAdjunctionAt_epr_homEquiv_symm_id`, `gnsCounitModification_eval_qubit`,
  `gnsCounitModification_obs1Embed_eprPointedRep`.
* `Papers.arxiv_1609_08975.pauliX`, `pauliXAut`, `pauliXStatesMor`,
  `statesWithMorGnsIntertwiner_pauliX_not_same_rep`.

## Source correspondence

* Section 6: Example 6.1, Eq. (6.2) (`qubitState`, `qubitUnit`, `qubitState_nullIdeal_eq_span`,
  `segalMap_qubitPointedRep_unitary`); Example 6.8, Eqs. (6.9), (6.11), (6.13), (6.22)
  (`eprTensorStarAlgHom`, `eprSinglet`, `eprReducedState`, `eprReducedIntertwiner_unitary`).
* Section 4 (lines 1550–1554): `pauliX`, `pauliXAut`, `pauliXStatesMor`,
  `statesWithMorGnsIntertwiner_pauliX_not_same_rep`.

## Formalization notes

* Section 4 (lines 1550–1554 of `arXiv:1609.08975v2`): a passing motivational sentence mentions
  defining a functor `states(A) → Rep(A)` via `GNS_φ` on morphisms `φ : ω ⟶ μ` (`μ ∘ φ = ω`).
  While `statesWithMorGnsIntertwiner` intertwines `π_ω` with `π_μ ∘ φ`,
  `statesWithMorGnsIntertwiner_pauliX_not_same_rep` shows on `eprReducedState` and `pauliXAut` that
  it does not intertwine `π_ω` with `π_μ`; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1609_08975

open CategoryTheory CategoryTheory.Bicategory
open scoped ComplexOrder CStarAlgebra InnerProductSpace TensorProduct
  CategoryTheory.Bicategory CategoryTheory.Oplax.OplaxTrans
  CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

/-! ### Qubit space, matrix units, and the pure spin-up state -/

/-- Two-dimensional complex Hilbert space $\mathbb{C}^2$ of a spin-1/2 qubit. -/
abbrev QubitSpace : Type := EuclideanSpace ℂ (Fin 2)
/-- Observable $C^*$-algebra $B(\mathbb{C}^2)$ of bounded linear operators on `QubitSpace`. -/
abbrev QubitAlg : Type := QubitSpace →L[ℂ] QubitSpace
/-- Canonical $*$-algebra equivalence between $2 \times 2$ complex matrices and `QubitAlg`. -/
noncomputable abbrev qubitCLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] QubitAlg := Matrix.toEuclideanCLM
/-- Spin-up orthonormal basis vector $|\uparrow\rangle \in \mathbb{C}^2$. -/
noncomputable def spinUp : QubitSpace := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
/-- Spin-down orthonormal basis vector $|\downarrow\rangle \in \mathbb{C}^2$. -/
noncomputable def spinDown : QubitSpace := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)

lemma spinUp_def : spinUp = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := (rfl)
lemma spinDown_def : spinDown = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := (rfl)
private lemma spinUp_eq_basisFun : spinUp = EuclideanSpace.basisFun (Fin 2) ℂ 0 := by
  rw [spinUp_def, EuclideanSpace.basisFun_apply]
private lemma spinDown_eq_basisFun : spinDown = EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
  rw [spinDown_def, EuclideanSpace.basisFun_apply]
@[simp] lemma spinUp_apply_zero : spinUp 0 = 1 := by rw [spinUp_def]; simp
@[simp] lemma spinUp_apply_one : spinUp 1 = 0 := by rw [spinUp_def]; simp
@[simp] lemma spinDown_apply_zero : spinDown 0 = 0 := by rw [spinDown_def]; simp
@[simp] lemma spinDown_apply_one : spinDown 1 = 1 := by rw [spinDown_def]; simp
@[simp] theorem norm_spinUp : ‖spinUp‖ = 1 := by
  rw [spinUp_eq_basisFun, (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one]
@[simp] theorem norm_spinDown : ‖spinDown‖ = 1 := by
  rw [spinDown_eq_basisFun, (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one]
theorem inner_spinUp_spinUp : ⟪spinUp, spinUp⟫_ℂ = 1 := by
  rw [spinUp_eq_basisFun, (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_one]
theorem inner_spinDown_spinDown : ⟪spinDown, spinDown⟫_ℂ = 1 := by
  rw [spinDown_eq_basisFun, (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_one]
theorem inner_spinUp_spinDown : ⟪spinUp, spinDown⟫_ℂ = 0 := by
  rw [spinUp_eq_basisFun, spinDown_eq_basisFun,
    (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_zero (by decide)]
theorem inner_spinDown_spinUp : ⟪spinDown, spinUp⟫_ℂ = 0 := by
  rw [spinUp_eq_basisFun, spinDown_eq_basisFun,
    (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_zero (by decide)]
private lemma inner_spinUp_left (ψ : QubitSpace) : ⟪spinUp, ψ⟫_ℂ = ψ 0 := by
  rw [spinUp_eq_basisFun, EuclideanSpace.basisFun_inner]
private lemma inner_spinDown_left (ψ : QubitSpace) : ⟪spinDown, ψ⟫_ℂ = ψ 1 := by
  rw [spinDown_eq_basisFun, EuclideanSpace.basisFun_inner]

/-- Every vector in `QubitSpace` decomposes uniquely in the `{spinUp, spinDown}` basis. -/
theorem qubitSpace_eq_smul_spinUp_add_smul_spinDown (ψ : QubitSpace) :
    ψ = ψ 0 • spinUp + ψ 1 • spinDown := by
  simpa [Fin.sum_univ_two, spinUp_eq_basisFun, spinDown_eq_basisFun] using
    ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr ψ).symm

private lemma toEuclideanCLM_apply_basisFun (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    qubitCLM M (EuclideanSpace.basisFun (Fin 2) ℂ j) = M 0 j • spinUp + M 1 j • spinDown := by
  ext i; rw [show (qubitCLM M (EuclideanSpace.basisFun (Fin 2) ℂ j)) i = M i j from by
    rw [EuclideanSpace.basisFun_apply]
    change (qubitCLM M (WithLp.toLp 2 (Pi.single j (1 : ℂ)))) i = M i j
    rw [Matrix.toEuclideanCLM_toLp]; fin_cases j <;> simp [Matrix.mulVec, dotProduct]]
  fin_cases i <;> simp

lemma qubitAlg_apply_spinUp (a : QubitAlg) :
    a spinUp = qubitCLM.symm a 0 0 • spinUp + qubitCLM.symm a 1 0 • spinDown := by
  conv_lhs => rw [← qubitCLM.apply_symm_apply a, spinUp_eq_basisFun, toEuclideanCLM_apply_basisFun]
lemma qubitAlg_apply_spinDown (a : QubitAlg) :
    a spinDown = qubitCLM.symm a 0 1 • spinUp + qubitCLM.symm a 1 1 • spinDown := by
  conv_lhs =>
    rw [← qubitCLM.apply_symm_apply a, spinDown_eq_basisFun, toEuclideanCLM_apply_basisFun]

/-- Identity representation of `QubitAlg` on `QubitSpace`. -/
@[expose] noncomputable def qubitRep : RepObj QubitAlg := ⟨QubitSpace, StarAlgHom.id ℂ QubitAlg⟩
/-- Identity representation of `QubitAlg` pointed at `spinUp`. -/
@[expose] noncomputable def qubitPointedRep : PointedRepObj QubitAlg :=
  ⟨qubitRep, spinUp, norm_spinUp⟩
/-- Pure spin-up vector state $\omega_\uparrow(a) = \langle \uparrow | a | \uparrow \rangle$. -/
@[expose] noncomputable def qubitState : State QubitAlg := restObj qubitPointedRep
lemma qubitState_def : qubitState = restObj qubitPointedRep := (rfl)
theorem qubitState_apply (a : QubitAlg) : qubitState a = ⟪spinUp, a spinUp⟫_ℂ :=
  restObj_apply qubitPointedRep a
theorem qubitState_apply_entry (a : QubitAlg) : qubitState a = qubitCLM.symm a 0 0 := by
  rw [qubitState_apply, qubitAlg_apply_spinUp, inner_add_right, inner_smul_right,
    inner_smul_right, inner_spinUp_spinUp, inner_spinUp_spinDown]; ring

/-- Standard matrix units $e_{ij} \in B(\mathbb{C}^2)$ indexed by `i j : Fin 2`. -/
noncomputable def qubitUnit (i j : Fin 2) : QubitAlg := qubitCLM (Matrix.single i j (1 : ℂ))
lemma qubitUnit_def (i j : Fin 2) : qubitUnit i j = qubitCLM (Matrix.single i j (1 : ℂ)) := (rfl)
@[simp] lemma qubitCLM_symm_qubitUnit (i j : Fin 2) :
    qubitCLM.symm (qubitUnit i j) = Matrix.single i j (1 : ℂ) := by
  rw [qubitUnit_def]; exact qubitCLM.symm_apply_apply _
theorem qubitUnit_apply_basisFun (i j k : Fin 2) :
    qubitUnit i j (EuclideanSpace.basisFun (Fin 2) ℂ k) =
      if j = k then EuclideanSpace.basisFun (Fin 2) ℂ i else 0 := by
  rw [qubitUnit_def, toEuclideanCLM_apply_basisFun]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [spinUp_eq_basisFun, spinDown_eq_basisFun]
@[simp] theorem star_qubitUnit (i j : Fin 2) : star (qubitUnit i j) = qubitUnit j i := by
  suffices h : qubitCLM.symm (star (qubitUnit i j)) = qubitCLM.symm (qubitUnit j i) from
    qubitCLM.symm.injective h
  rw [map_star, qubitCLM_symm_qubitUnit, qubitCLM_symm_qubitUnit]
  ext r c; simp only [Matrix.star_apply, Matrix.single_apply]; split_ifs <;> simp_all
@[simp] theorem qubitUnit_mul_qubitUnit (i j k l : Fin 2) :
    qubitUnit i j * qubitUnit k l = if j = k then qubitUnit i l else 0 := by
  suffices h : qubitCLM.symm (qubitUnit i j * qubitUnit k l) =
      qubitCLM.symm (if j = k then qubitUnit i l else 0) from qubitCLM.symm.injective h
  rw [map_mul, qubitCLM_symm_qubitUnit, qubitCLM_symm_qubitUnit]
  split_ifs with hjk
  · subst hjk; simp
  · rw [map_zero]; exact Matrix.single_mul_single_of_ne (1 : ℂ) i j k hjk 1

theorem qubitState_qubitUnit (i j : Fin 2) :
    qubitState (qubitUnit i j) = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [qubitState_apply_entry, qubitCLM_symm_qubitUnit, Matrix.single_apply]
@[simp] theorem qubitState_qubitUnit_zero_zero : qubitState (qubitUnit 0 0) = 1 := by
  rw [qubitState_qubitUnit]; simp
@[simp] theorem qubitState_qubitUnit_zero_one : qubitState (qubitUnit 0 1) = 0 := by
  rw [qubitState_qubitUnit]; simp
@[simp] theorem qubitState_qubitUnit_one_zero : qubitState (qubitUnit 1 0) = 0 := by
  rw [qubitState_qubitUnit]; simp
@[simp] theorem qubitState_qubitUnit_one_one : qubitState (qubitUnit 1 1) = 0 := by
  rw [qubitState_qubitUnit]; simp
theorem star_qubitUnit_01_mul_self : star (qubitUnit 0 1) * qubitUnit 0 1 = qubitUnit 1 1 := by simp
theorem star_qubitUnit_11_mul_self : star (qubitUnit 1 1) * qubitUnit 1 1 = qubitUnit 1 1 := by simp

/-- Expansion of any operator in `QubitAlg` in the matrix-unit basis `qubitUnit`. -/
theorem qubitAlg_eq_sum_qubitUnit (a : QubitAlg) :
    a = ∑ i : Fin 2, ∑ j : Fin 2, qubitCLM.symm a i j • qubitUnit i j := by
  suffices h : qubitCLM.symm a =
      qubitCLM.symm (∑ i : Fin 2, ∑ j : Fin 2, qubitCLM.symm a i j • qubitUnit i j) from
    qubitCLM.symm.injective h
  simp_rw [map_sum, map_smul, qubitCLM_symm_qubitUnit, Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single (qubitCLM.symm a)

/-- An operator belongs to `qubitState.nullIdeal` iff it annihilates `spinUp`. -/
theorem mem_nullIdeal_qubitState_iff (a : QubitAlg) :
    a ∈ qubitState.nullIdeal ↔ a spinUp = 0 := by
  rw [State.mem_nullIdeal_iff, qubitState_apply]
  change ⟪spinUp, (a.adjoint ∘L a) spinUp⟫_ℂ = 0 ↔ a spinUp = 0
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero]

/-- An operator belongs to `qubitState.nullIdeal` iff its first matrix column vanishes. -/
theorem mem_nullIdeal_qubitState_iff_entries (a : QubitAlg) :
    a ∈ qubitState.nullIdeal ↔ qubitCLM.symm a 0 0 = 0 ∧ qubitCLM.symm a 1 0 = 0 := by
  rw [mem_nullIdeal_qubitState_iff, qubitAlg_apply_spinUp]
  exact ⟨fun h ↦ ⟨by simpa using congrArg (fun v : QubitSpace ↦ v 0) h,
      by simpa using congrArg (fun v : QubitSpace ↦ v 1) h⟩,
    fun ⟨h0, h1⟩ ↦ by rw [h0, h1, zero_smul, zero_smul, add_zero]⟩

/-- The Gelfand null ideal of `qubitState` equals `span {qubitUnit 0 1, qubitUnit 1 1}`. -/
theorem qubitState_nullIdeal_eq_span :
    qubitState.nullIdeal = Submodule.span ℂ {qubitUnit 0 1, qubitUnit 1 1} := by
  refine le_antisymm (fun a ha ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [mem_nullIdeal_qubitState_iff_entries] at ha
    have hM : a = (qubitCLM.symm a 0 0 • qubitUnit 0 0 + qubitCLM.symm a 0 1 • qubitUnit 0 1) +
        (qubitCLM.symm a 1 0 • qubitUnit 1 0 + qubitCLM.symm a 1 1 • qubitUnit 1 1) := by
      simpa [Fin.sum_univ_two] using qubitAlg_eq_sum_qubitUnit a
    have h00 : qubitCLM.symm a 0 0 • qubitUnit 0 0 = 0 :=
      (congrArg (· • qubitUnit 0 0) ha.1).trans (zero_smul ℂ _)
    have h10 : qubitCLM.symm a 1 0 • qubitUnit 1 0 = 0 :=
      (congrArg (· • qubitUnit 1 0) ha.2).trans (zero_smul ℂ _)
    rw [h00, h10, zero_add, zero_add] at hM; rw [hM]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro x (rfl | rfl) <;>
      · change _ ∈ qubitState.nullIdeal; rw [mem_nullIdeal_qubitState_iff_entries]; simp

/-- Two operators in `QubitAlg` define equal GNS classes iff their first columns agree. -/
theorem gnsClass_qubitState_eq_iff (a b : QubitAlg) :
    gnsClass qubitState a = gnsClass qubitState b ↔
      qubitCLM.symm (b - a) 0 0 = 0 ∧ qubitCLM.symm (b - a) 1 0 = 0 := by
  rw [eq_comm, gnsClass_eq_iff, mem_nullIdeal_qubitState_iff_entries]

/-- Explicit GNS inner product formula for `qubitState` in terms of first-column entries. -/
theorem gnsClass_qubitState_inner (a b : QubitAlg) :
    ⟪gnsClass qubitState a, gnsClass qubitState b⟫_ℂ =
      star (qubitCLM.symm a 0 0) * qubitCLM.symm b 0 0 +
        star (qubitCLM.symm a 1 0) * qubitCLM.symm b 1 0 := by
  rw [gnsClass_inner, qubitState_apply_entry, map_mul, map_star]
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

/-- The spin-up vector is cyclic for the identity representation of `QubitAlg`. -/
theorem qubitPointedRep_isCyclic : qubitPointedRep.IsCyclic := by
  rw [PointedRepObj.isCyclic_iff]
  refine Function.Surjective.denseRange fun (ψ : QubitSpace) ↦
    ⟨ψ 0 • qubitUnit 0 0 + ψ 1 • qubitUnit 1 0, ?_⟩
  change (ψ 0 • qubitUnit 0 0 + ψ 1 • qubitUnit 1 0) spinUp = ψ
  rw [add_apply, smul_apply, smul_apply, spinUp_eq_basisFun, qubitUnit_apply_basisFun,
    qubitUnit_apply_basisFun]
  simp only [↓reduceIte, ← spinUp_eq_basisFun, ← spinDown_eq_basisFun]
  exact (qubitSpace_eq_smul_spinUp_add_smul_spinDown ψ).symm

/-- Canonical unitary intertwiner from the GNS representation of `qubitState` to `QubitSpace`. -/
@[expose] noncomputable def segalMap_qubitPointedRep_unitary :
    (pointedGnsObj qubitState).Space ≃ₗᵢ[ℂ] QubitSpace :=
  segalMap_toLinearIsometryEquiv_of_cyclic qubitPointedRep_isCyclic
@[simp] theorem coe_segalMap_qubitPointedRep_unitary :
    (segalMap_qubitPointedRep_unitary : (pointedGnsObj qubitState).Space → QubitSpace) =
      segalMap qubitPointedRep :=
  coe_segalMap_toLinearIsometryEquiv_of_cyclic qubitPointedRep_isCyclic
@[simp] theorem segalMap_qubitPointedRep_unitary_apply_gnsClass (a : QubitAlg) :
    segalMap_qubitPointedRep_unitary (gnsClass qubitState a) = a spinUp := by
  rw [coe_segalMap_qubitPointedRep_unitary]; exact segalMap_apply_gnsClass qubitPointedRep a
theorem segalMap_qubitPointedRep_unitary_intertwines (a : QubitAlg)
    (v : (pointedGnsObj qubitState).Space) :
    segalMap_qubitPointedRep_unitary ((pointedGnsObj qubitState).rep a v) =
      a (segalMap_qubitPointedRep_unitary v) := by
  have h := congrFun coe_segalMap_qubitPointedRep_unitary
  exact (h _).trans (((segalMap qubitPointedRep).intertwines_apply a v).trans
    (congrArg a (h v).symm))
theorem segalMap_qubitPointedRep_isIso : IsIso (segalMap qubitPointedRep) :=
  segalMap_isIso_of_cyclic qubitPointedRep_isCyclic

/-! ### EPR singlet state and observer restriction -/

/-- Two-qubit Hilbert space $\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
abbrev EPRSpace : Type := TensorProduct ℂ QubitSpace QubitSpace
/-- Scoped completeness instance for `EPRSpace` from finite-dimensionality. -/
scoped instance instCompleteSpaceEPRSpace : CompleteSpace EPRSpace :=
  FiniteDimensional.completeSpace ℂ EPRSpace
/-- Bounded operator $C^*$-algebra $B(\mathbb{C}^2 \otimes \mathbb{C}^2)$. -/
abbrev EPRAlg : Type := EPRSpace →L[ℂ] EPRSpace
/-- Tensor action of two single-qubit operators on `EPRSpace`: $a \otimes b$. -/
noncomputable def eprElemAct (a b : QubitAlg) : EPRAlg := TensorProduct.mapL a b
lemma eprElemAct_def (a b : QubitAlg) : eprElemAct a b = TensorProduct.mapL a b := (rfl)
@[simp] lemma eprElemAct_tmul (a b : QubitAlg) (ψ φ : QubitSpace) :
    eprElemAct a b (ψ ⊗ₜ[ℂ] φ) = a ψ ⊗ₜ[ℂ] b φ := (rfl)

/-- Embedding $i_1 : B(\mathbb{C}^2) \to B(\mathbb{C}^2 \otimes \mathbb{C}^2)$, $a \mapsto a
\otimes 1$. -/
noncomputable def obs1Embed : QubitAlg →⋆ₐ[ℂ] EPRAlg where
  toFun a := a.rTensor QubitSpace; map_one' := (by simp); map_zero' := (by simp)
  map_mul' := ContinuousLinearMap.rTensor_mul QubitSpace; map_add' _ _ := (by simp)
  commutes' _ := by ext; simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.rTensor_smul]
  map_star' _ := by
    simp_rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor]
lemma obs1Embed_apply (a : QubitAlg) : obs1Embed a = a.rTensor QubitSpace := (rfl)
@[simp] lemma obs1Embed_tmul (a : QubitAlg) (ψ φ : QubitSpace) :
    obs1Embed a (ψ ⊗ₜ[ℂ] φ) = a ψ ⊗ₜ[ℂ] φ := (rfl)

/-- Embedding $i_2 : B(\mathbb{C}^2) \to B(\mathbb{C}^2 \otimes \mathbb{C}^2)$, $b \mapsto 1
\otimes b$. -/
noncomputable def obs2Embed : QubitAlg →⋆ₐ[ℂ] EPRAlg where
  toFun b := b.lTensor QubitSpace; map_one' := (by simp); map_zero' := (by simp)
  map_mul' := ContinuousLinearMap.lTensor_mul QubitSpace; map_add' _ _ := (by simp)
  commutes' _ := by ext; simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.lTensor_smul]
  map_star' _ := by
    simp_rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_lTensor]
lemma obs2Embed_apply (b : QubitAlg) : obs2Embed b = b.lTensor QubitSpace := (rfl)
@[simp] lemma obs2Embed_tmul (b : QubitAlg) (ψ φ : QubitSpace) :
    obs2Embed b (ψ ⊗ₜ[ℂ] φ) = ψ ⊗ₜ[ℂ] b φ := (rfl)
lemma obs1Embed_commute_obs2Embed (a b : QubitAlg) : Commute (obs1Embed a) (obs2Embed b) := by
  change a.rTensor QubitSpace ∘L b.lTensor QubitSpace =
    b.lTensor QubitSpace ∘L a.rTensor QubitSpace
  rw [ContinuousLinearMap.rTensor_comp_lTensor, ContinuousLinearMap.lTensor_comp_rTensor]

/-- Unital $*$-algebra homomorphism from $B(\mathbb{C}^2) \otimes B(\mathbb{C}^2)$ into `EPRAlg`
sending $a \otimes b \mapsto a \otimes_{\mathrm{op}} b$. -/
noncomputable def eprTensorStarAlgHom : (QubitAlg ⊗[ℂ] QubitAlg) →⋆ₐ[ℂ] EPRAlg :=
  let φ : (QubitAlg ⊗[ℂ] QubitAlg) →ₐ[ℂ] EPRAlg :=
    Algebra.TensorProduct.lift obs1Embed.toAlgHom obs2Embed.toAlgHom obs1Embed_commute_obs2Embed
  { toAlgHom := φ
    map_star' := fun x ↦ by
      change φ (star x) = star (φ x)
      refine x.inductionOn (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [TensorProduct.star_tmul]
        have h (c d : QubitAlg) : φ (c ⊗ₜ[ℂ] d) = TensorProduct.mapL c d := by
          rw [Algebra.TensorProduct.lift_tmul]
          exact ContinuousLinearMap.rTensor_comp_lTensor c d
        rw [h, h]; simp_rw [ContinuousLinearMap.star_eq_adjoint]
        exact (TensorProduct.adjoint_mapL a b).symm
      · have hstar : star (x + y) = star x + star y :=
          map_add (TensorProduct.congr (starLinearEquiv ℂ) (starLinearEquiv ℂ)) x y
        have hstarE (S T : EPRAlg) : star (S + T) = star S + star T := by
          simp_rw [ContinuousLinearMap.star_eq_adjoint, map_add]
        rw [hstar, map_add, map_add, hstarE, hx, hy] }

lemma eprTensorStarAlgHom_toAlgHom :
    eprTensorStarAlgHom.toAlgHom =
      Algebra.TensorProduct.lift obs1Embed.toAlgHom obs2Embed.toAlgHom
        obs1Embed_commute_obs2Embed := (rfl)
@[simp] theorem eprTensorStarAlgHom_tmul (a b : QubitAlg) :
    eprTensorStarAlgHom (a ⊗ₜ[ℂ] b) = TensorProduct.mapL a b := by
  change eprTensorStarAlgHom.toAlgHom (a ⊗ₜ[ℂ] b) = TensorProduct.mapL a b
  rw [eprTensorStarAlgHom_toAlgHom, Algebra.TensorProduct.lift_tmul]
  exact ContinuousLinearMap.rTensor_comp_lTensor a b
theorem eprTensorStarAlgHom_includeLeft (a : QubitAlg) :
    eprTensorStarAlgHom (a ⊗ₜ[ℂ] 1) = obs1Embed a := by
  rw [eprTensorStarAlgHom_tmul, ContinuousLinearMap.one_def,
    ← ContinuousLinearMap.rTensor_eq_mapL, obs1Embed_apply]

/-- Entangled EPR singlet vector $|\Psi\rangle = \frac{1}{\sqrt{2}}(|\uparrow\downarrow\rangle -
|\downarrow\uparrow\rangle)$. -/
noncomputable def eprSinglet : EPRSpace :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (spinUp ⊗ₜ[ℂ] spinDown - spinDown ⊗ₜ[ℂ] spinUp)
lemma eprSinglet_def :
    eprSinglet =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (spinUp ⊗ₜ[ℂ] spinDown - spinDown ⊗ₜ[ℂ] spinUp) := (rfl)
theorem inner_eprSinglet_self : ⟪eprSinglet, eprSinglet⟫_ℂ = 1 := by
  let r : ℝ := 1 / Real.sqrt 2
  let w : EPRSpace := spinUp ⊗ₜ[ℂ] spinDown - spinDown ⊗ₜ[ℂ] spinUp
  change inner ℂ ((r : ℂ) • w) ((r : ℂ) • w) = 1
  rw [inner_smul_left w ((r : ℂ) • w) (r : ℂ), inner_smul_right w w (r : ℂ), Complex.conj_ofReal]
  have hw : inner ℂ w w = 2 := by
    dsimp [w]; rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [TensorProduct.inner_tmul, inner_spinUp_spinUp, inner_spinDown_spinDown,
      inner_spinUp_spinDown, inner_spinDown_spinUp]; norm_num
  have hr : (r : ℂ) * (r : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, show r * r = 1 / 2 from by
      dsimp [r]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]]; norm_num
  rw [hw, ← mul_assoc, hr]; norm_num
@[simp] theorem norm_eprSinglet : ‖eprSinglet‖ = 1 := by
  have hsq : ‖eprSinglet‖ ^ 2 = 1 := by
    rw [← @inner_self_eq_norm_sq ℂ EPRSpace, inner_eprSinglet_self]; norm_num
  nlinarith [norm_nonneg eprSinglet]

/-- Canonical `CStarAlgebra` instance on `EPRAlg` pinned to `instCompleteSpaceEPRSpace`. -/
noncomputable abbrev instCStarAlgebraEPRAlg : CStarAlgebra EPRAlg := inferInstance
/-- Identity representation of `EPRAlg` on `EPRSpace`. -/
@[expose] noncomputable def eprRep : @RepObj EPRAlg instCStarAlgebraEPRAlg :=
  ⟨EPRSpace, StarAlgHom.id ℂ EPRAlg⟩
/-- Identity representation of `EPRAlg` pointed at `eprSinglet`. -/
@[expose] noncomputable def eprPointedRep : @PointedRepObj EPRAlg instCStarAlgebraEPRAlg :=
  ⟨eprRep, eprSinglet, norm_eprSinglet⟩
/-- Vector state on `EPRAlg` induced by `eprSinglet`. -/
@[expose] noncomputable def eprState : @State EPRAlg instCStarAlgebraEPRAlg :=
  @restObj EPRAlg instCStarAlgebraEPRAlg eprPointedRep
lemma eprState_def : eprState = @restObj EPRAlg instCStarAlgebraEPRAlg eprPointedRep := (rfl)
@[simp] theorem eprState_apply (T : EPRAlg) : eprState T = ⟪eprSinglet, T eprSinglet⟫_ℂ :=
  @restObj_apply EPRAlg instCStarAlgebraEPRAlg eprPointedRep T

/-- The EPR singlet is cyclic for `EPRAlg`. -/
theorem eprPointedRep_isCyclic : eprPointedRep.IsCyclic := by
  rw [PointedRepObj.isCyclic_iff]
  refine Function.Surjective.denseRange fun w ↦ ⟨InnerProductSpace.rankOne ℂ w eprSinglet, ?_⟩
  change InnerProductSpace.rankOne ℂ w eprSinglet eprSinglet = w
  rw [InnerProductSpace.rankOne_apply, inner_eprSinglet_self, one_smul]

/-- Unitary Segal intertwiner for the EPR singlet representation. -/
@[expose] noncomputable def segalMap_eprPointedRep_unitary :
    (pointedGnsObj eprState).Space ≃ₗᵢ[ℂ] EPRSpace :=
  segalMap_toLinearIsometryEquiv_of_cyclic eprPointedRep_isCyclic
@[simp] theorem coe_segalMap_eprPointedRep_unitary :
    (segalMap_eprPointedRep_unitary : (pointedGnsObj eprState).Space → EPRSpace) =
      segalMap eprPointedRep :=
  coe_segalMap_toLinearIsometryEquiv_of_cyclic eprPointedRep_isCyclic
@[simp] theorem segalMap_eprPointedRep_unitary_apply_gnsClass (T : EPRAlg) :
    segalMap_eprPointedRep_unitary (gnsClass eprState T) = T eprSinglet := by
  rw [coe_segalMap_eprPointedRep_unitary]; exact segalMap_apply_gnsClass eprPointedRep T

/-- Explicit formula for `eprState` on elementary tensor operators `TensorProduct.mapL a b`. -/
theorem eprState_mapL (a b : QubitAlg) :
    eprState (TensorProduct.mapL a b) = (1 / 2 : ℂ) *
      (qubitCLM.symm a 0 0 * qubitCLM.symm b 1 1 - qubitCLM.symm a 0 1 * qubitCLM.symm b 1 0 -
      qubitCLM.symm a 1 0 * qubitCLM.symm b 0 1 + qubitCLM.symm a 1 1 * qubitCLM.symm b 0 0) := by
  rw [eprState_apply, eprSinglet_def]
  let r : ℝ := 1 / Real.sqrt 2
  let w : EPRSpace := spinUp ⊗ₜ[ℂ] spinDown - spinDown ⊗ₜ[ℂ] spinUp
  let z : EPRSpace := a spinUp ⊗ₜ[ℂ] b spinDown - a spinDown ⊗ₜ[ℂ] b spinUp
  have hm : TensorProduct.mapL a b ((r : ℂ) • w) = (r : ℂ) • z := by
    rw [(TensorProduct.mapL a b).map_smul (r : ℂ) w]; dsimp [w, z]
    rw [map_sub, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul]
  change inner ℂ ((r : ℂ) • w) (TensorProduct.mapL a b ((r : ℂ) • w)) = _
  rw [hm, inner_smul_left w ((r : ℂ) • z) (r : ℂ), inner_smul_right w z (r : ℂ),
    Complex.conj_ofReal]
  have hu (x : QubitAlg) : ⟪spinUp, x spinUp⟫_ℂ = qubitCLM.symm x 0 0 ∧
      ⟪spinDown, x spinUp⟫_ℂ = qubitCLM.symm x 1 0 ∧
      ⟪spinUp, x spinDown⟫_ℂ = qubitCLM.symm x 0 1 ∧
      ⟪spinDown, x spinDown⟫_ℂ = qubitCLM.symm x 1 1 := by
    simp [inner_spinUp_left, inner_spinDown_left, qubitAlg_apply_spinUp, qubitAlg_apply_spinDown]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := hu a; obtain ⟨hb0, hb1, hb2, hb3⟩ := hu b
  have hwz : inner ℂ w z = qubitCLM.symm a 0 0 * qubitCLM.symm b 1 1 -
      qubitCLM.symm a 0 1 * qubitCLM.symm b 1 0 - qubitCLM.symm a 1 0 * qubitCLM.symm b 0 1 +
      qubitCLM.symm a 1 1 * qubitCLM.symm b 0 0 := by
    dsimp [w, z]; rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [TensorProduct.inner_tmul, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; ring
  have hr : (r : ℂ) * (r : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, show r * r = 1 / 2 from by
      dsimp [r]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]]; norm_num
  rw [hwz, ← mul_assoc, hr]

theorem eprState_eprTensorStarAlgHom_tmul (a b : QubitAlg) :
    eprState (eprTensorStarAlgHom (a ⊗ₜ[ℂ] b)) = (1 / 2 : ℂ) *
      (qubitCLM.symm a 0 0 * qubitCLM.symm b 1 1 - qubitCLM.symm a 0 1 * qubitCLM.symm b 1 0 -
      qubitCLM.symm a 1 0 * qubitCLM.symm b 0 1 + qubitCLM.symm a 1 1 * qubitCLM.symm b 0 0) := by
  rw [eprTensorStarAlgHom_tmul]; exact eprState_mapL a b

/-- Reduced state $\omega_1 = \omega \circ i_1$ seen by observer 1 on `QubitAlg`. -/
@[expose] noncomputable def eprReducedState : State QubitAlg := eprState.pullback obs1Embed
lemma eprReducedState_def : eprReducedState = eprState.pullback obs1Embed := (rfl)
/-- Explicit density-matrix trace formula $\omega_1(a) = \frac{1}{2} \mathrm{tr}(a)$. -/
@[simp] theorem eprReducedState_apply (a : QubitAlg) :
    eprReducedState a = (1 / 2 : ℂ) * (qubitCLM.symm a 0 0 + qubitCLM.symm a 1 1) := by
  rw [eprReducedState_def, State.pullback_apply, obs1Embed_apply,
    ContinuousLinearMap.rTensor_eq_mapL]
  change eprState (TensorProduct.mapL a (1 : QubitAlg)) = _
  rw [eprState_mapL a 1, map_one]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero]
theorem eprReducedState_apply_trace (a : QubitAlg) :
    eprReducedState a = (1 / 2 : ℂ) * Matrix.trace (qubitCLM.symm a) := by
  rw [eprReducedState_apply, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]

/-- Squared norm under the reduced state $\omega_1(a^\dagger a) = \frac{1}{2} \sum |a_{jk}|^2$. -/
theorem eprReducedState_star_mul_self (a : QubitAlg) :
    eprReducedState (star a * a) =
      (1 / 2 : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2, ((‖qubitCLM.symm a i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [eprReducedState_apply, map_mul, map_star]
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  have hnorm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def]; simpa [sq, Complex.normSq_eq_norm_sq] using Complex.conj_mul' z
  simp only [hnorm]; ring

/-- The reduced state `eprReducedState` is faithful: $\omega_1(a^\dagger a) = 0 \iff a = 0$. -/
theorem eprReducedState_star_mul_self_eq_zero_iff (a : QubitAlg) :
    eprReducedState (star a * a) = 0 ↔ a = 0 := by
  rw [eprReducedState_star_mul_self]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ‖qubitCLM.symm a i j‖ ^ 2 = 0 := by
    have h0 : ((∑ i : Fin 2, ∑ j : Fin 2, ‖qubitCLM.symm a i j‖ ^ 2 : ℝ) : ℂ) = 0 := by
      simpa [show (1 / 2 : ℂ) ≠ 0 by norm_num] using mul_eq_zero.mp h
    exact_mod_cast h0
  refine qubitCLM.symm.injective (Matrix.ext fun i j ↦ ?_)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)))

/-- The Gelfand null ideal of the observer 1 reduced state is trivial (`⊥`). -/
@[simp] theorem eprReducedState_nullIdeal_eq_bot : eprReducedState.nullIdeal = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun a ha ↦
    (eprReducedState_star_mul_self_eq_zero_iff a).mp ((State.mem_nullIdeal_iff _ _).mp ha)
/-- The GNS class map `gnsClass eprReducedState` is injective. -/
theorem gnsClass_eprReducedState_injective : Function.Injective (gnsClass eprReducedState) := by
  rw [injective_iff_map_eq_zero]
  intro a ha; rwa [gnsClass_eq_zero_iff, eprReducedState_nullIdeal_eq_bot] at ha
/-- The GNS inner product for `eprReducedState` is half the Hilbert–Schmidt inner product. -/
theorem gnsClass_eprReducedState_inner (a b : QubitAlg) :
    ⟪gnsClass eprReducedState a, gnsClass eprReducedState b⟫_ℂ =
      (1 / 2 : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2,
        star (qubitCLM.symm a i j) * qubitCLM.symm b i j := by
  rw [gnsClass_inner, eprReducedState_apply, map_mul, map_star]
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]; ring
theorem gnsClass_eprReducedState_inner_trace (a b : QubitAlg) :
    ⟪gnsClass eprReducedState a, gnsClass eprReducedState b⟫_ℂ =
      (1 / 2 : ℂ) * Matrix.trace (star (qubitCLM.symm a) * qubitCLM.symm b) := by
  rw [gnsClass_inner, eprReducedState_apply_trace, map_mul, map_star]

/-- Pullback of the EPR singlet pointed representation along `obs1Embed`. -/
@[expose] noncomputable def eprReducedPointedRep : PointedRepObj QubitAlg :=
  (@pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed).obj eprPointedRep
lemma eprReducedPointedRep_def :
    eprReducedPointedRep =
      (@pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed).obj
        eprPointedRep := (rfl)

/-- Canonical composite intertwiner from `pointedGnsObj eprReducedState` to
`eprReducedPointedRep`. -/
noncomputable def eprReducedIntertwiner :
    PointedRepHom (pointedGnsObj eprReducedState) eprReducedPointedRep :=
  (@PointedRepObj.instCategory QubitAlg _).comp
    (@pointedGnsIntertwiner QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed eprState)
    ((@pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed).map
      (@segalMap EPRAlg instCStarAlgebraEPRAlg eprPointedRep))
theorem eprReducedIntertwiner_eq_comp :
    (eprReducedIntertwiner : pointedGnsObj eprReducedState ⟶ eprReducedPointedRep) =
      (@PointedRepObj.instCategory QubitAlg _).comp
        (@pointedGnsIntertwiner QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed eprState)
        ((@pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed).map
          (@segalMap EPRAlg instCStarAlgebraEPRAlg eprPointedRep)) := (rfl)
/-- `eprReducedIntertwiner` agrees with the Segal map of `eprReducedPointedRep`. -/
theorem eprReducedIntertwiner_eq_segalMap :
    (eprReducedIntertwiner : pointedGnsObj eprReducedState ⟶ eprReducedPointedRep) =
      (@PointedRepObj.instCategory QubitAlg _).comp
        (eqToHom (congrArg pointedGnsObj
          (@restObj_pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg
            obs1Embed eprPointedRep).symm))
        (segalMap eprReducedPointedRep) :=
  @segalMap_naturality QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed eprPointedRep

@[simp] theorem eprReducedIntertwiner_apply_gnsClass (a : QubitAlg) :
    eprReducedIntertwiner (gnsClass eprReducedState a) = obs1Embed a eprSinglet := by
  let L₁ : PointedRepHom _ _ :=
    @pointedGnsIntertwiner QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed eprState
  let L₂ : PointedRepHom _ eprReducedPointedRep :=
    (@pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed).map
      (@segalMap EPRAlg instCStarAlgebraEPRAlg eprPointedRep)
  have hcomp : eprReducedIntertwiner (gnsClass eprReducedState a) =
      L₂ (L₁ (gnsClass eprReducedState a)) := (rfl)
  have h1 : L₁ (gnsClass eprReducedState a) = gnsClass eprState (obs1Embed a) :=
    @pointedGnsIntertwiner_apply_gnsClass QubitAlg EPRAlg _ instCStarAlgebraEPRAlg
      obs1Embed eprState a
  rw [hcomp, h1]
  exact @segalMap_apply_gnsClass EPRAlg instCStarAlgebraEPRAlg eprPointedRep (obs1Embed a)

/-- Explicit expansion of `eprReducedIntertwiner` on `[a]` in the spin basis. -/
theorem eprReducedIntertwiner_apply_gnsClass_explicit (a : QubitAlg) :
    eprReducedIntertwiner (gnsClass eprReducedState a) = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (qubitCLM.symm a 0 0 • (spinUp ⊗ₜ[ℂ] spinDown) +
        qubitCLM.symm a 1 0 • (spinDown ⊗ₜ[ℂ] spinDown) -
        qubitCLM.symm a 0 1 • (spinUp ⊗ₜ[ℂ] spinUp) -
        qubitCLM.symm a 1 1 • (spinDown ⊗ₜ[ℂ] spinUp)) := by
  rw [eprReducedIntertwiner_apply_gnsClass, eprSinglet_def, map_smul, map_sub,
    obs1Embed_tmul, obs1Embed_tmul, qubitAlg_apply_spinUp a, qubitAlg_apply_spinDown a]
  simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul', smul_add, smul_sub]; abel

/-- `eprReducedIntertwiner` is surjective onto `EPRSpace`. -/
theorem eprReducedIntertwiner_surjective : Function.Surjective eprReducedIntertwiner := by
  let f : (gnsRep eprReducedState).Space →ₗ[ℂ] EPRSpace :=
    eprReducedIntertwiner.toContinuousLinearMap.toLinearMap
  change Function.Surjective f
  rw [← LinearMap.range_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    norm_cast; exact mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hit (c : ℂ) (i j : Fin 2) : f (c • gnsClass eprReducedState (qubitUnit i j)) =
      (c * ((1 / Real.sqrt 2 : ℝ) : ℂ)) •
        (obs1Embed (qubitUnit i j) (spinUp ⊗ₜ[ℂ] spinDown) -
          obs1Embed (qubitUnit i j) (spinDown ⊗ₜ[ℂ] spinUp)) := by
    rw [f.map_smul, show f _ = eprReducedIntertwiner _ from rfl,
      eprReducedIntertwiner_apply_gnsClass, eprSinglet_def, map_smul, map_sub]
    exact smul_smul c ((1 / Real.sqrt 2 : ℝ) : ℂ) _
  have hcol0 (i : Fin 2) :
      EuclideanSpace.basisFun (Fin 2) ℂ i ⊗ₜ[ℂ] spinDown ∈ LinearMap.range f := by
    refine ⟨((Real.sqrt 2 : ℝ) : ℂ) • gnsClass eprReducedState (qubitUnit i 0), ?_⟩
    rw [hit, hs, one_smul, obs1Embed_tmul, obs1Embed_tmul, spinUp_eq_basisFun,
      spinDown_eq_basisFun, qubitUnit_apply_basisFun, qubitUnit_apply_basisFun]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, TensorProduct.zero_tmul, sub_zero,
      ← spinDown_eq_basisFun]
  have hcol1 (i : Fin 2) :
      EuclideanSpace.basisFun (Fin 2) ℂ i ⊗ₜ[ℂ] spinUp ∈ LinearMap.range f := by
    refine ⟨(-((Real.sqrt 2 : ℝ) : ℂ)) • gnsClass eprReducedState (qubitUnit i 1), ?_⟩
    rw [hit, neg_mul, hs, obs1Embed_tmul, obs1Embed_tmul, spinUp_eq_basisFun,
      spinDown_eq_basisFun, qubitUnit_apply_basisFun, qubitUnit_apply_basisFun]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, TensorProduct.zero_tmul, zero_sub,
      ← spinUp_eq_basisFun, neg_smul, one_smul, neg_neg]
  have h01 : spinUp ⊗ₜ[ℂ] spinDown ∈ LinearMap.range f := spinUp_eq_basisFun ▸ hcol0 0
  have h11 : spinDown ⊗ₜ[ℂ] spinDown ∈ LinearMap.range f := spinDown_eq_basisFun ▸ hcol0 1
  have h00 : spinUp ⊗ₜ[ℂ] spinUp ∈ LinearMap.range f := spinUp_eq_basisFun ▸ hcol1 0
  have h10 : spinDown ⊗ₜ[ℂ] spinUp ∈ LinearMap.range f := spinDown_eq_basisFun ▸ hcol1 1
  refine Submodule.span_le.mpr fun x ⟨ψ, φ, hx⟩ ↦ hx ▸ ?_
  rw [qubitSpace_eq_smul_spinUp_add_smul_spinDown ψ,
    qubitSpace_eq_smul_spinUp_add_smul_spinDown φ]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  exact add_mem
    (Submodule.smul_mem _ _ (add_mem
      (TensorProduct.smul_tmul' (R := ℂ) (ψ 0) spinUp spinUp ▸ Submodule.smul_mem _ _ h00)
      (TensorProduct.smul_tmul' (R := ℂ) (ψ 1) spinDown spinUp ▸ Submodule.smul_mem _ _ h10)))
    (Submodule.smul_mem _ _ (add_mem
      (TensorProduct.smul_tmul' (R := ℂ) (ψ 0) spinUp spinDown ▸ Submodule.smul_mem _ _ h01)
      (TensorProduct.smul_tmul' (R := ℂ) (ψ 1) spinDown spinDown ▸ Submodule.smul_mem _ _ h11)))

/-- The singlet `eprSinglet` remains cyclic under the observer 1 subalgebra `obs1Embed`. -/
theorem eprReducedPointedRep_isCyclic : eprReducedPointedRep.IsCyclic := by
  rw [PointedRepObj.isCyclic_iff, show (fun a : QubitAlg ↦
      eprReducedPointedRep.rep a eprReducedPointedRep.vec) =
    fun a ↦ eprReducedIntertwiner (gnsClass eprReducedState a) from
    funext fun a ↦ (eprReducedIntertwiner_apply_gnsClass a).symm]
  exact eprReducedIntertwiner_surjective.denseRange.comp (gnsClass_denseRange eprReducedState)
    (map_continuous eprReducedIntertwiner)

theorem norm_eprReducedIntertwiner_apply (v : (pointedGnsObj eprReducedState).Space) :
    ‖eprReducedIntertwiner v‖ = ‖v‖ := eprReducedIntertwiner.norm_map v
theorem norm_sq_obs1Embed_eprSinglet (a : QubitAlg) :
    ‖obs1Embed a eprSinglet‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, ‖qubitCLM.symm a i j‖ ^ 2 := by
  have hnorm : ‖obs1Embed a eprSinglet‖ = ‖gnsClass eprReducedState a‖ :=
    (congrArg norm (eprReducedIntertwiner_apply_gnsClass a).symm).trans
      (norm_eprReducedIntertwiner_apply _)
  rw [hnorm]
  have h := congrArg Complex.re (gnsClass_norm_sq eprReducedState a)
  rw [eprReducedState_star_mul_self] at h; simpa [← Complex.ofReal_pow] using h
theorem eprReducedIntertwiner_isIso :
    @IsIso (PointedRepObj QubitAlg) PointedRepObj.instCategory
      (pointedGnsObj eprReducedState) eprReducedPointedRep eprReducedIntertwiner :=
  PointedRepHom.isIso_of_cyclic eprReducedPointedRep_isCyclic eprReducedIntertwiner

/-- Unitary equivalence between the observer 1 GNS space and the two-qubit EPR Hilbert space. -/
@[expose] noncomputable def eprReducedIntertwiner_unitary :
    (pointedGnsObj eprReducedState).Space ≃ₗᵢ[ℂ] EPRSpace :=
  eprReducedIntertwiner.toLinearIsometryEquiv_of_cyclic eprReducedPointedRep_isCyclic
@[simp] theorem coe_eprReducedIntertwiner_unitary :
    (eprReducedIntertwiner_unitary : (pointedGnsObj eprReducedState).Space → EPRSpace) =
      eprReducedIntertwiner :=
  PointedRepHom.coe_toLinearIsometryEquiv_of_cyclic eprReducedPointedRep_isCyclic
    eprReducedIntertwiner
@[simp] theorem eprReducedIntertwiner_unitary_apply_gnsClass (a : QubitAlg) :
    eprReducedIntertwiner_unitary (gnsClass eprReducedState a) = obs1Embed a eprSinglet :=
  (congrFun coe_eprReducedIntertwiner_unitary _).trans (eprReducedIntertwiner_apply_gnsClass a)
theorem eprReducedIntertwiner_unitary_intertwines (a : QubitAlg)
    (v : (pointedGnsObj eprReducedState).Space) :
    eprReducedIntertwiner_unitary ((pointedGnsObj eprReducedState).rep a v) =
      obs1Embed a (eprReducedIntertwiner_unitary v) := by
  have h := congrFun coe_eprReducedIntertwiner_unitary
  exact (h _).trans ((eprReducedIntertwiner.intertwines_apply a v).trans
    (congrArg (obs1Embed a) (h v).symm))

/-! ### Non-vacuity checks: non-cyclic product state, adjunction, and modification -/

/-- Unentangled product unit vector $|\uparrow\uparrow\rangle$ in `EPRSpace`. -/
noncomputable def productUpVec : EPRSpace := spinUp ⊗ₜ[ℂ] spinUp
lemma productUpVec_def : productUpVec = spinUp ⊗ₜ[ℂ] spinUp := (rfl)
@[simp] theorem norm_productUpVec : ‖productUpVec‖ = 1 := by
  rw [productUpVec_def, TensorProduct.norm_tmul, norm_spinUp, mul_one]
/-- Identity representation of `EPRAlg` pointed at `productUpVec`. -/
@[expose] noncomputable def eprProductUpPointedRep :
    @PointedRepObj EPRAlg instCStarAlgebraEPRAlg :=
  ⟨eprRep, productUpVec, norm_productUpVec⟩
/-- Pullback representation of `QubitAlg` along `obs1Embed` pointed at `productUpVec`. -/
@[expose] noncomputable def nonCyclicProductRep : PointedRepObj QubitAlg :=
  (@pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed).obj
    eprProductUpPointedRep
lemma nonCyclicProductRep_def :
    nonCyclicProductRep =
      (@pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg obs1Embed).obj
        eprProductUpPointedRep := (rfl)

/-- Restricting `nonCyclicProductRep` yields the pure spin-up state `qubitState`. -/
@[simp] theorem restObj_nonCyclicProductRep : restObj nonCyclicProductRep = qubitState := by
  refine State.ext_apply fun a ↦ ?_
  rw [restObj_apply, qubitState_apply]
  change ⟪productUpVec, obs1Embed a productUpVec⟫_ℂ = ⟪spinUp, a spinUp⟫_ℂ
  rw [productUpVec_def, obs1Embed_tmul, TensorProduct.inner_tmul, inner_spinUp_spinUp, mul_one]

private lemma inner_spinUpDown_nonCyclicProductRep_orbit (a : QubitAlg) :
    ⟪spinUp ⊗ₜ[ℂ] spinDown, nonCyclicProductRep.rep a nonCyclicProductRep.vec⟫_ℂ = 0 := by
  change ⟪spinUp ⊗ₜ[ℂ] spinDown, obs1Embed a productUpVec⟫_ℂ = 0
  rw [productUpVec_def, obs1Embed_tmul, TensorProduct.inner_tmul, inner_spinDown_spinUp, mul_zero]

/-- `nonCyclicProductRep` is genuinely non-cyclic: its orbit misses `spinUp ⊗ₜ spinDown`. -/
theorem not_isCyclic_nonCyclicProductRep : ¬ nonCyclicProductRep.IsCyclic := by
  intro hcyc
  let f : EPRSpace →L[ℂ] ℂ := innerSL ℂ (spinUp ⊗ₜ[ℂ] spinDown)
  have hconst : Set.EqOn f 0 (Set.range fun a : QubitAlg ↦
      nonCyclicProductRep.rep a nonCyclicProductRep.vec) := by
    rintro _ ⟨a, rfl⟩; exact inner_spinUpDown_nonCyclicProductRep_orbit a
  have hzero : f (spinUp ⊗ₜ[ℂ] spinDown) = 0 :=
    hconst.closure f.continuous continuous_zero
      (((nonCyclicProductRep.isCyclic_iff).mp hcyc).closure_range ▸ Set.mem_univ _)
  have hone : f (spinUp ⊗ₜ[ℂ] spinDown) = 1 := by
    change ⟪spinUp ⊗ₜ[ℂ] spinDown, spinUp ⊗ₜ[ℂ] spinDown⟫_ℂ = 1
    rw [TensorProduct.inner_tmul, inner_spinUp_spinUp, inner_spinDown_spinDown, mul_one]
  exact one_ne_zero (hone.symm.trans hzero)

/-- The Segal map for `nonCyclicProductRep` is a strict proper isometric embedding. -/
theorem not_surjective_segalMap_nonCyclicProductRep :
    ¬ Function.Surjective (segalMap nonCyclicProductRep) := by
  rintro hsurj
  obtain ⟨v, hv⟩ := hsurj (spinUp ⊗ₜ[ℂ] spinDown)
  let M : PointedRepHom (pointedGnsObj (restObj nonCyclicProductRep)) nonCyclicProductRep :=
    segalMap nonCyclicProductRep
  have horth (w : (pointedGnsObj (restObj nonCyclicProductRep)).Space) :
      ⟪spinUp ⊗ₜ[ℂ] spinDown, M w⟫_ℂ = 0 :=
    (gnsClass_denseRange (restObj nonCyclicProductRep)).induction_on w
      (isClosed_eq ((innerSL ℂ (spinUp ⊗ₜ[ℂ] spinDown)).continuous.comp (map_continuous M))
        continuous_const)
      fun a ↦ by
        change ⟪spinUp ⊗ₜ[ℂ] spinDown, segalMap nonCyclicProductRep
          (gnsClass (restObj nonCyclicProductRep) a)⟫_ℂ = 0
        rw [segalMap_apply_gnsClass]; exact inner_spinUpDown_nonCyclicProductRep_orbit a
  have h0 := horth v
  rw [show M v = spinUp ⊗ₜ[ℂ] spinDown from hv, TensorProduct.inner_tmul,
    inner_spinUp_spinUp, inner_spinDown_spinDown, mul_one] at h0
  exact one_ne_zero h0

theorem not_isIso_segalMap_nonCyclicProductRep : ¬ IsIso (segalMap nonCyclicProductRep) := by
  rintro ⟨inv, _, hinv⟩
  exact not_surjective_segalMap_nonCyclicProductRep fun y ↦
    ⟨inv y, congrArg (fun f : nonCyclicProductRep ⟶ nonCyclicProductRep ↦ f y) hinv⟩
theorem segalMap_nonCyclicProductRep_isometry : Isometry (segalMap nonCyclicProductRep) :=
  segalMap_isometry nonCyclicProductRep
theorem segalMap_nonCyclicProductRep_injective :
    Function.Injective (segalMap nonCyclicProductRep) :=
  (segalMap nonCyclicProductRep).injective

/-- No pointed representation morphism exists from `nonCyclicProductRep` to `qubitPointedRep`. -/
theorem isEmpty_hom_nonCyclicProductRep_qubitPointedRep :
    IsEmpty (nonCyclicProductRep ⟶ qubitPointedRep) := by
  refine ⟨fun L ↦ ?_⟩
  let f : EPRSpace →ₗ[ℂ] QubitSpace :=
    (L : PointedRepHom nonCyclicProductRep qubitPointedRep).toContinuousLinearMap.toLinearMap
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f) L.injective
  have h4 : Module.finrank ℂ EPRSpace = 4 := by
    rw [Module.finrank_tensorProduct, finrank_euclideanSpace_fin]
  have h2 : Module.finrank ℂ QubitSpace = 2 := finrank_euclideanSpace_fin
  omega

/-- `gnsAdjunctionAt QubitAlg` sends `segalMap qubitPointedRep` to `𝟙 (DiscreteLift.of
qubitState)`. -/
theorem gnsAdjunctionAt_qubit_homEquiv_segalMap :
    (gnsAdjunctionAt QubitAlg).homEquiv (DiscreteLift.of qubitState) qubitPointedRep
      (segalMap qubitPointedRep) = 𝟙 (DiscreteLift.of qubitState) := DiscreteLift.hom_eq

/-- `gnsAdjunctionAt EPRAlg` realizes `segalMap eprPointedRep` as partner of `𝟙 (DiscreteLift.of
eprState)`. -/
theorem gnsAdjunctionAt_epr_homEquiv_symm_id :
    ((@gnsAdjunctionAt EPRAlg instCStarAlgebraEPRAlg).homEquiv (DiscreteLift.of eprState)
        eprPointedRep).symm
      (𝟙 (DiscreteLift.of eprState)) = segalMap eprPointedRep :=
  @Subsingleton.elim _
    (PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic eprState)) _ _

/-- `gnsCounitModification` at `QubitAlg` is an isomorphism on `qubitPointedRep` but not on
`nonCyclicProductRep`. -/
theorem gnsCounitModification_eval_qubit :
    IsIso ((gnsCounitModification.{0}.as.app
        ⟨Opposite.op (UnitalCStarAlgCat.of QubitAlg)⟩).toNatTrans.app qubitPointedRep) ∧
      ¬ IsIso ((gnsCounitModification.{0}.as.app
        ⟨Opposite.op (UnitalCStarAlgCat.of QubitAlg)⟩).toNatTrans.app nonCyclicProductRep) := by
  have h1 := gnsCounitModification_app_toNatTrans_app
    ⟨Opposite.op (UnitalCStarAlgCat.of QubitAlg)⟩ qubitPointedRep
  have h2 := gnsCounitModification_app_toNatTrans_app
    ⟨Opposite.op (UnitalCStarAlgCat.of QubitAlg)⟩ nonCyclicProductRep
  rw [h1, h2]; exact ⟨segalMap_qubitPointedRep_isIso, not_isIso_segalMap_nonCyclicProductRep⟩

/-- Evaluating `gnsCounitModification` along `obs1Embed` at `eprPointedRep` recovers
`eprReducedIntertwiner`. -/
theorem gnsCounitModification_obs1Embed_eprPointedRep :
    let f : Opposite.op (@UnitalCStarAlgCat.of EPRAlg instCStarAlgebraEPRAlg) ⟶
        Opposite.op (UnitalCStarAlgCat.of QubitAlg) :=
      Quiver.Hom.op (X := UnitalCStarAlgCat.of QubitAlg)
        (Y := @UnitalCStarAlgCat.of EPRAlg instCStarAlgebraEPRAlg) obs1Embed
    let r₀ : pointedRepPrestack.{0}.obj
        (Opposite.op (@UnitalCStarAlgCat.of EPRAlg instCStarAlgebraEPRAlg)) := eprPointedRep
    ((gnsCounitModification.{0}.as.app
        ⟨Opposite.op (UnitalCStarAlgCat.of QubitAlg)⟩).toNatTrans.app
          ((pointedRepPrestack.{0}.map f).toFunctor.obj r₀) :
      PointedRepHom (pointedGnsObj (restObj eprReducedPointedRep)) eprReducedPointedRep) =
      (@PointedRepObj.instCategory QubitAlg _).comp
        (eqToHom (congrArg pointedGnsObj
          (@restObj_pointedRepPullback QubitAlg EPRAlg _ instCStarAlgebraEPRAlg
            obs1Embed eprPointedRep)))
        eprReducedIntertwiner := by
  intro f r₀; exact @Subsingleton.elim _
    (PointedRepHom.subsingleton_of_cyclic (pointedGnsObj_isCyclic (restObj eprReducedPointedRep)))
    _ _

/-! ### Pauli-$X$ spin-flip counterexample for same-algebra GNS intertwiners -/

/-- Pauli-$X$ spin-flip operator $\sigma_x = e_{\uparrow\downarrow} + e_{\downarrow\uparrow}$. -/
noncomputable def pauliX : QubitAlg := qubitUnit 0 1 + qubitUnit 1 0
lemma pauliX_def : pauliX = qubitUnit 0 1 + qubitUnit 1 0 := (rfl)
@[simp] theorem star_pauliX : star pauliX = pauliX := by
  rw [pauliX_def, star_add, star_qubitUnit, star_qubitUnit, add_comm]
@[simp] theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  have h1 : qubitUnit 0 0 + qubitUnit 1 1 = 1 := qubitCLM.symm.injective <| by
    rw [map_add, map_one]; change qubitCLM.symm (qubitUnit 0 0) + qubitCLM.symm (qubitUnit 1 1) = 1
    simp_rw [qubitCLM_symm_qubitUnit]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [pauliX_def, mul_add, add_mul, add_mul]; simpa [add_comm] using h1

/-- Inner $*$-automorphism of `QubitAlg` given by conjugation with `pauliX`. -/
noncomputable def pauliXAut : QubitAlg →⋆ₐ[ℂ] QubitAlg where
  toFun a := pauliX * a * pauliX; map_one' := (by rw [mul_one, pauliX_mul_self])
  map_mul' a b := by
    calc pauliX * (a * b) * pauliX = pauliX * a * 1 * b * pauliX := by
          simp only [mul_one, mul_assoc]
      _ = (pauliX * a * pauliX) * (pauliX * b * pauliX) := by
          rw [← pauliX_mul_self]; simp only [mul_assoc]
  map_zero' := (by simp); map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, pauliX_mul_self]
  map_star' a := by simp [star_mul, star_pauliX, mul_assoc]
@[simp] lemma pauliXAut_apply (a : QubitAlg) : pauliXAut a = pauliX * a * pauliX := (rfl)

/-- `eprReducedState` is invariant under `pauliXAut`. -/
@[simp] theorem eprReducedState_pullback_pauliXAut :
    eprReducedState.pullback pauliXAut = eprReducedState := by
  refine State.ext_apply fun a ↦ ?_
  rw [State.pullback_apply, pauliXAut_apply, eprReducedState_apply_trace,
    eprReducedState_apply_trace, map_mul, map_mul, mul_assoc, Matrix.trace_mul_comm,
    mul_assoc, ← map_mul, pauliX_mul_self, map_one, mul_one]

/-- `pauliXAut` packaged as an endomorphism of `eprReducedState` in `StatesWithMor QubitAlg`. -/
@[expose] noncomputable def pauliXStatesMor :
    StatesWithMor.of eprReducedState ⟶ StatesWithMor.of eprReducedState :=
  ⟨pauliXAut, eprReducedState_pullback_pauliXAut⟩

/-- For the Pauli-$X$ automorphism of `eprReducedState`, `statesWithMorGnsIntertwiner` does not
intertwine `(gnsRep eprReducedState).rep` with itself in `RepObj QubitAlg`. -/
theorem statesWithMorGnsIntertwiner_pauliX_not_same_rep :
    ∃ (a : QubitAlg) (v : (gnsRep eprReducedState).Space),
      statesWithMorGnsIntertwiner pauliXStatesMor ((gnsRep eprReducedState).rep a v) ≠
        (gnsRep eprReducedState).rep a (statesWithMorGnsIntertwiner pauliXStatesMor v) := by
  refine ⟨qubitUnit 0 0, gnsVector eprReducedState, fun h ↦ ?_⟩
  have hlhs : statesWithMorGnsIntertwiner pauliXStatesMor
      ((gnsRep eprReducedState).rep (qubitUnit 0 0) (gnsVector eprReducedState)) =
      gnsClass eprReducedState (qubitUnit 1 1) :=
    (congrArg (statesWithMorGnsIntertwiner pauliXStatesMor)
      (gnsRep_apply_gnsVector eprReducedState (qubitUnit 0 0))).trans <|
      (statesWithMorGnsIntertwiner_apply_gnsClass pauliXStatesMor (qubitUnit 0 0)).trans <|
        congrArg (gnsClass eprReducedState)
          (by change pauliXAut (qubitUnit 0 0) = _; simp [pauliX_def, add_mul, mul_add])
  have hrhs : (gnsRep eprReducedState).rep (qubitUnit 0 0)
      (statesWithMorGnsIntertwiner pauliXStatesMor (gnsVector eprReducedState)) =
      gnsClass eprReducedState (qubitUnit 0 0) :=
    (congrArg ((gnsRep eprReducedState).rep (qubitUnit 0 0))
      (statesWithMorGnsIntertwiner_apply_gnsVector pauliXStatesMor)).trans
      (gnsRep_apply_gnsVector eprReducedState (qubitUnit 0 0))
  have h01 := congrArg (fun x : QubitAlg ↦ qubitCLM.symm x 0 0)
    (gnsClass_eprReducedState_injective (hlhs.symm.trans (h.trans hrhs)))
  simp at h01

end Papers.arxiv_1609_08975
