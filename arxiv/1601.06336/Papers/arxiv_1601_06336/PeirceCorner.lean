module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyun Liu, Jinchuan Hou, "Strong
   $3$-Commutativity Preserving Maps on Standard Operator Algebras", arXiv:1601.06336,
   https://arxiv.org/abs/1601.06336v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1601_06336.Lemmas

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Peirce Corner Algebra Reduction and Claim 3.1

This module establishes the Peirce-corner foundations for Step 3 of Meiyun Liu and Jinchuan Hou,
*"Strong $3$-Commutativity Preserving Maps on Standard Operator Algebras"* (`arXiv:1601.06336v1`):

1. **Uniqueness and non-degeneracy of idempotent decompositions**:
   Proves that no nontrivial idempotent over characteristic zero lies in
   `𝕜 · 1 + squareZeroSet 𝒜` (`isIdempotentElem_not_add_squareZero`) and that any diagonalization
   `λ • P + algebraMap 𝕜 𝒜 μ + N` with `P * N = N * P` and `N ^ 2 = 0` is unique
   (`peirce_decomp_unique`).
2. **Corner standard operator algebra reduction (`lemma_2_3_corner`)**:
   Identifies the corner algebra `P 𝒜 P` of a standard operator algebra `𝒜` with a standard
   operator algebra on `LinearMap.range P` and transfers Lemma 2.3 to `P 𝒜 P`.
3. **Off-diagonal `3`-commutator localization (`claim_3_1`) and block power identities**:
   Proves Claim 3.1 (`[A, Φ P]_3 ∈ P 𝒜 (1 - P) + (1 - P) 𝒜 P`) together with the `2 × 2` Peirce
   block expansions of `S`, `S ^ 2`, and `S ^ 3` and the single-off-diagonal reduction
   `peirce_triangular_eq` used to close the `S₁₂ = 0` and `S₂₁ = 0` edge cases of Claim 3.2.

## Main declarations

* `Papers.arxiv_1601_06336.isIdempotentElem_not_add_squareZero`,
  `Papers.arxiv_1601_06336.peirce_decomp_unique`.
* `Papers.arxiv_1601_06336.lemma_2_3_corner`.
* `Papers.arxiv_1601_06336.claim_3_1`.
* `Papers.arxiv_1601_06336.peirce_sum_four`,
  `Papers.arxiv_1601_06336.peirce_sq_blocks`,
  `Papers.arxiv_1601_06336.peirce_cube_blocks`,
  `Papers.arxiv_1601_06336.peirce_triangular_eq`.

## Source correspondence

* `main.tex` (`arXiv:1601.06336v1`):
  * Claim 3.1 (`main.tex:303-315`) — `claim_3_1`.
  * Step 3 corner reduction (`main.tex:452-457`) — `lemma_2_3_corner`.
  * Claim 3.2 single-corner edge-case helper (`main.tex:336-341`) — `peirce_triangular_eq`.
-/

public section

namespace Papers.arxiv_1601_06336

/-! ### 1. Algebraic preliminaries for idempotents and Peirce corners -/

section PeircePrelims

private lemma ringHom_map_kCommutator {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) (k : ℕ) :
    kCommutator (f a) (f b) k = f (kCommutator a b k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [kCommutator_succ, ih, map_sub, map_mul]

/-- A nontrivial idempotent in an algebra over a field of characteristic zero cannot lie in
`𝕜 · 1 + squareZeroSet 𝒜`. -/
theorem isIdempotentElem_not_add_squareZero
    {𝕜 𝒜 : Type*} [Field 𝕜] [CharZero 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜]
    {P : 𝒜} (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (hP1 : P ≠ 1)
    (lam : 𝕜) {N : 𝒜} (hN : N ∈ squareZeroSet 𝒜) :
    P ≠ algebraMap 𝕜 𝒜 lam + N := by
  intro heq
  have hN_eq : N = P - algebraMap 𝕜 𝒜 lam := by rw [heq]; abel
  have hsq : (P - algebraMap 𝕜 𝒜 lam) ^ 2 = 0 := by
    rw [← hN_eq]
    exact mem_squareZeroSet_iff.mp hN
  have hexp : (1 - 2 * lam) • P + algebraMap 𝕜 𝒜 (lam ^ 2) = 0 := by
    calc (1 - 2 * lam) • P + algebraMap 𝕜 𝒜 (lam ^ 2)
      _ = P * P - (2 * lam) • P + algebraMap 𝕜 𝒜 lam * algebraMap 𝕜 𝒜 lam := by
          rw [hP.eq, sub_smul, one_smul, ← map_mul, ← sq]
      _ = (P - algebraMap 𝕜 𝒜 lam) ^ 2 := by
          rw [sq, sub_mul, mul_sub, mul_sub, ← Algebra.smul_def,
            (Algebra.commutes lam P).symm, ← Algebra.smul_def, two_mul, add_smul]
          abel
      _ = 0 := hsq
  have h1_ne : (1 : 𝒜) ≠ 0 := by
    intro h1
    apply hP0
    rw [← mul_one P, h1, mul_zero]
  by_cases h2lam : 1 - 2 * lam = 0
  · rw [h2lam, zero_smul, zero_add] at hexp
    have hlam2 : lam ^ 2 = 0 := by
      by_contra hne
      have h1z : (1 : 𝒜) = 0 := by
        have h := congrArg (fun x : 𝒜 ↦ (lam ^ 2)⁻¹ • x) hexp
        simpa [Algebra.algebraMap_eq_smul_one, smul_smul, hne] using h
      exact h1_ne h1z
    have hlam0 : lam = 0 := sq_eq_zero_iff.mp hlam2
    rw [hlam0, mul_zero, sub_zero] at h2lam
    exact one_ne_zero h2lam
  · let c : 𝕜 := -((1 - 2 * lam)⁻¹ * lam ^ 2)
    have hPc : P = c • (1 : 𝒜) := by
      have h1 : (1 - 2 * lam) • P = -(algebraMap 𝕜 𝒜 (lam ^ 2)) :=
        eq_neg_of_add_eq_zero_left hexp
      have h2 := congrArg (fun x : 𝒜 ↦ (1 - 2 * lam)⁻¹ • x) h1
      rw [inv_smul_smul₀ h2lam, smul_neg, Algebra.algebraMap_eq_smul_one, smul_smul,
        ← neg_smul] at h2
      exact h2
    have hP2 : P * P = P := hP.eq
    rw [hPc, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul] at hP2
    have hc_eq : c ^ 2 - c = 0 := by
      have hdiff : (c ^ 2 - c) • (1 : 𝒜) = 0 := by
        rw [sub_smul, sq, sub_eq_zero]
        exact hP2
      by_contra hne
      have h := congrArg (fun x : 𝒜 ↦ (c ^ 2 - c)⁻¹ • x) hdiff
      rw [inv_smul_smul₀ hne, smul_zero] at h
      exact h1_ne h
    have hfac : c * (c - 1) = 0 := by ring_nf at hc_eq ⊢; exact hc_eq
    rcases mul_eq_zero.mp hfac with hc0 | hc1
    · rw [hc0, zero_smul] at hPc
      exact hP0 hPc
    · rw [sub_eq_zero.mp hc1, one_smul] at hPc
      exact hP1 hPc

private lemma corner_sq_zero_unique {𝕜 𝒜 : Type*} [Field 𝕜] [CharZero 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜]
    {E : 𝒜} (hE : IsIdempotentElem E) (hE0 : E ≠ 0)
    {M₁ M₂ : 𝒜} (hEM₁ : E * M₁ = M₁) (hM₁E : M₁ * E = M₁)
    (hM₁sq : M₁ ^ 2 = 0) (hM₂sq : M₂ ^ 2 = 0) {c : 𝕜} (hdiff : M₂ - M₁ = c • E) :
    c = 0 := by
  by_contra hc
  have hM₂ : M₂ = M₁ + c • E := by rw [← hdiff]; abel
  have h0 : (2 * c) • M₁ + (c ^ 2) • E = 0 := by
    calc (2 * c) • M₁ + (c ^ 2) • E
      _ = M₁ ^ 2 + c • (M₁ * E) + c • (E * M₁) + (c * c) • (E * E) := by
          rw [hM₁sq, zero_add, hM₁E, hEM₁, hE.eq, ← sq, two_mul, add_smul]
      _ = (M₁ + c • E) * (M₁ + c • E) := by
          rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
            smul_mul_assoc, smul_smul, ← sq (M₁ : 𝒜)]
          abel
      _ = M₂ ^ 2 := by rw [← hM₂, sq]
      _ = 0 := hM₂sq
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  have hM₁_eq : M₁ = (-(c / 2)) • E := by
    have h1 : (2 * c) • M₁ = -((c ^ 2) • E) := eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg (fun x : 𝒜 ↦ (2 * c)⁻¹ • x) h1
    rw [inv_smul_smul₀ h2c, smul_neg, smul_smul, ← neg_smul] at h2
    have hcoef : -((2 * c)⁻¹ * c ^ 2) = -(c / 2) := by
      field_simp [hc]
    rwa [hcoef] at h2
  have hsqE : ((c / 2) ^ 2) • E = 0 := by
    calc ((c / 2) ^ 2) • E
      _ = ((-(c / 2)) * (-(c / 2))) • (E * E) := by
          rw [show (c / 2) ^ 2 = (-(c / 2)) * (-(c / 2)) by ring, hE.eq]
      _ = M₁ ^ 2 := by rw [hM₁_eq, sq, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 0 := hM₁sq
  have hcoef_ne : (c / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hc two_ne_zero)
  have hE_z := congrArg (fun x : 𝒜 ↦ ((c / 2) ^ 2)⁻¹ • x) hsqE
  rw [inv_smul_smul₀ hcoef_ne, smul_zero] at hE_z
  exact hE0 hE_z

/-- Uniqueness of the Peirce diagonalization `λ • P + algebraMap 𝕜 𝒜 μ + N` for a nontrivial
idempotent `P` when `N` commutes with `P` and `N ^ 2 = 0`. -/
theorem peirce_decomp_unique
    {𝕜 𝒜 : Type*} [Field 𝕜] [CharZero 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜]
    {P : 𝒜} (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (hP1 : P ≠ 1)
    {lam₁ mu₁ lam₂ mu₂ : 𝕜} {N₁ N₂ : 𝒜}
    (hPN₁ : P * N₁ = N₁ * P) (hPN₂ : P * N₂ = N₂ * P)
    (hN₁ : N₁ ∈ squareZeroSet 𝒜) (hN₂ : N₂ ∈ squareZeroSet 𝒜)
    (heq : lam₁ • P + algebraMap 𝕜 𝒜 mu₁ + N₁ = lam₂ • P + algebraMap 𝕜 𝒜 mu₂ + N₂) :
    lam₁ = lam₂ ∧ mu₁ = mu₂ ∧ N₁ = N₂ := by
  have hdiff : N₂ - N₁ = (lam₁ - lam₂) • P + algebraMap 𝕜 𝒜 (mu₁ - mu₂) := by
    have h := sub_eq_zero.mpr heq
    simp only [Algebra.algebraMap_eq_smul_one] at h ⊢
    rw [sub_smul, sub_smul]
    calc N₂ - N₁
      _ = (lam₁ • P + mu₁ • (1 : 𝒜) + N₁) - (lam₂ • P + mu₂ • (1 : 𝒜) + N₂) + (N₂ - N₁) := by
          rw [h, zero_add]
      _ = (lam₁ • P - lam₂ • P) + (mu₁ • (1 : 𝒜) - mu₂ • (1 : 𝒜)) := by abel
  have hPsq : ∀ {N : 𝒜}, P * N = N * P → N ∈ squareZeroSet 𝒜 → (P * N) ^ 2 = 0 := by
    intro N hPN hN
    calc (P * N) ^ 2
      _ = P * (N * P) * N := by rw [sq]; simp only [mul_assoc]
      _ = P * (P * N) * N := by rw [hPN]
      _ = (P * P) * (N * N) := by simp only [mul_assoc]
      _ = P * N ^ 2 := by rw [hP.eq, sq]
      _ = 0 := by rw [mem_squareZeroSet_iff.mp hN, mul_zero]
  have hsum_zero : (lam₁ - lam₂) + (mu₁ - mu₂) = 0 := by
    refine corner_sq_zero_unique hP hP0 (M₁ := P * N₁) (M₂ := P * N₂)
      (by rw [← mul_assoc, hP.eq]) (by rw [mul_assoc, ← hPN₁, ← mul_assoc, hP.eq])
      (hPsq hPN₁ hN₁) (hPsq hPN₂ hN₂) ?_
    calc P * N₂ - P * N₁
      _ = P * (N₂ - N₁) := by rw [mul_sub]
      _ = P * ((lam₁ - lam₂) • P + algebraMap 𝕜 𝒜 (mu₁ - mu₂)) := by rw [hdiff]
      _ = ((lam₁ - lam₂) + (mu₁ - mu₂)) • P := by
          rw [mul_add, mul_smul_comm, hP.eq, Algebra.algebraMap_eq_smul_one,
            mul_smul_comm, mul_one, add_smul]
  have hP2_ne : 1 - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hQ_comm : ∀ {N : 𝒜}, P * N = N * P → (1 - P) * N = N * (1 - P) := by
    intro N hPN
    rw [sub_mul, mul_sub, one_mul, mul_one, hPN]
  have hQsq : ∀ {N : 𝒜}, P * N = N * P → N ∈ squareZeroSet 𝒜 → ((1 - P) * N) ^ 2 = 0 := by
    intro N hPN hN
    calc ((1 - P) * N) ^ 2
      _ = (1 - P) * (N * (1 - P)) * N := by rw [sq]; simp only [mul_assoc]
      _ = (1 - P) * ((1 - P) * N) * N := by rw [hQ_comm hPN]
      _ = ((1 - P) * (1 - P)) * (N * N) := by simp only [mul_assoc]
      _ = (1 - P) * N ^ 2 := by rw [hP.one_sub.eq, sq]
      _ = 0 := by rw [mem_squareZeroSet_iff.mp hN, mul_zero]
  have hmu_diff : mu₁ - mu₂ = 0 := by
    refine corner_sq_zero_unique hP.one_sub hP2_ne (M₁ := (1 - P) * N₁) (M₂ := (1 - P) * N₂)
      (by rw [← mul_assoc, hP.one_sub.eq])
      (by rw [mul_assoc, ← hQ_comm hPN₁, ← mul_assoc, hP.one_sub.eq])
      (hQsq hPN₁ hN₁) (hQsq hPN₂ hN₂) ?_
    calc (1 - P) * N₂ - (1 - P) * N₁
      _ = (1 - P) * (N₂ - N₁) := by rw [mul_sub]
      _ = (1 - P) * ((lam₁ - lam₂) • P + algebraMap 𝕜 𝒜 (mu₁ - mu₂)) := by rw [hdiff]
      _ = (mu₁ - mu₂) • (1 - P) := by
          rw [mul_add, mul_smul_comm, hP.one_sub_mul_self, smul_zero, zero_add,
            Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have hmu : mu₁ = mu₂ := sub_eq_zero.mp hmu_diff
  have hlam : lam₁ = lam₂ := by
    rw [hmu_diff, add_zero] at hsum_zero
    exact sub_eq_zero.mp hsum_zero
  have hN : N₁ = N₂ := by
    rw [hlam, hmu, sub_self, sub_self, zero_smul, map_zero, add_zero] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  exact ⟨hlam, hmu, hN⟩

private lemma kCommutator_two_of_isIdempotentElem {R : Type*} [Ring R] (B : R) {P : R}
    (hP : IsIdempotentElem P) :
    kCommutator B P 2 = P * B * (1 - P) + (1 - P) * B * P := by
  rw [kCommutator_two, sq, hP.eq]
  noncomm_ring

private lemma linearIndependent_idempotent_of_sq_zero
    {𝕜 𝒜 : Type*} [Field 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜]
    {E M : 𝒜} (hME : M * E = M) (hM0 : M ≠ 0) (hMsq : M ^ 2 = 0) :
    LinearIndependent 𝕜 (![E, M] : Fin 2 → 𝒜) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hmul := congrArg (fun x : 𝒜 ↦ M * x) hc
  simp only [mul_add, mul_smul_comm, hME, ← sq, hMsq, smul_zero, add_zero, mul_zero] at hmul
  have hc0 : c 0 = 0 := by
    by_contra h0
    have h := congrArg (fun x : 𝒜 ↦ (c 0)⁻¹ • x) hmul
    rw [inv_smul_smul₀ h0, smul_zero] at h
    exact hM0 h
  rw [hc0, zero_smul, zero_add] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    have h := congrArg (fun x : 𝒜 ↦ (c 1)⁻¹ • x) hc
    rw [inv_smul_smul₀ h1, smul_zero] at h
    exact hM0 h
  intro i
  fin_cases i <;> assumption

end PeircePrelims

/-! ### 2. Corner standard operator algebra reduction of Lemma 2.3 -/

section CornerLemma23

/-- Corner reduction of Lemma 2.3: if `P : 𝒜` is an idempotent in a standard operator algebra `𝒜`
over characteristic zero and `S ∈ P 𝒜 P` satisfies `[P * A * P, S]_3 = 0` for all `A : 𝒜`, then
`S = lam • P + N` for some `lam : 𝕜` and `N ∈ P 𝒜 P` with `N ^ 2 = 0`. -/
theorem lemma_2_3_corner
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {P S : 𝒜} (hP : IsIdempotentElem P) (hSP : P * S * P = S)
    (hcomm : ∀ A : 𝒜, kCommutator (P * A * P) S 3 = 0) :
    ∃ (lam : 𝕜) (N : 𝒜), P * N * P = N ∧ N ∈ squareZeroSet 𝒜 ∧ S = lam • P + N := by
  by_cases hP0 : P = 0
  · refine ⟨0, 0, by simp [hP0], zero_mem_squareZeroSet 𝒜, ?_⟩
    rw [← hSP, hP0]
    simp
  let X₁ : Submodule 𝕜 X := LinearMap.range ((P : X →L[𝕜] X) : X →ₗ[𝕜] X)
  let ι : X₁ →L[𝕜] X := X₁.subtypeL
  let π : X →L[𝕜] X₁ := (P : X →L[𝕜] X).codRestrict X₁ fun x ↦ ⟨x, rfl⟩
  have hP_clm : (P : X →L[𝕜] X) * (P : X →L[𝕜] X) = (P : X →L[𝕜] X) :=
    congrArg Subtype.val hP.eq
  have hP_fix : ∀ v : X₁, (P : X →L[𝕜] X) (v : X) = v := fun v ↦ by
    obtain ⟨y, hy⟩ := v.2
    have hpy := congrArg (fun T : X →L[𝕜] X ↦ T y) hP_clm
    change (P : X →L[𝕜] X) ((P : X →L[𝕜] X) y) = (P : X →L[𝕜] X) y at hpy
    change (P : X →L[𝕜] X) y = v at hy
    rw [hy] at hpy
    exact hpy
  have hπ_ι : ∀ v : X₁, π (ι v) = v := fun v ↦ Subtype.ext (hP_fix v)
  have hι_π : ∀ x : X, ι (π x) = (P : X →L[𝕜] X) x := fun _ ↦ rfl
  have : SeparatingDual 𝕜 X₁ := ⟨fun v hv ↦ by
    obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) (Subtype.coe_ne_coe.mpr hv)
    exact ⟨f.comp ι, hf⟩⟩
  let Ψ : hP.Corner →ₐ[𝕜] (X₁ →L[𝕜] X₁) :=
    { toFun := fun B ↦ π.comp ((B.1 : X →L[𝕜] X).comp ι)
      map_one' := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self]
        have h1 : ((1 : hP.Corner).1 : X →L[𝕜] X) = (P : X →L[𝕜] X) := by
          rw [IsIdempotentElem.Corner.val_one]
        change (P : X →L[𝕜] X) (((1 : hP.Corner).1 : X →L[𝕜] X) (v : X)) = (v : X)
        rw [h1, hP_fix v, hP_fix v]
      map_mul' := fun B₁ B₂ ↦ by
        ext v
        simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
        rw [IsIdempotentElem.Corner.val_mul]
        simp only [Subalgebra.coe_mul, mul_apply_eq_comp]
        have hPB₂ : (P * B₂.1 : 𝒜) = B₂.1 := hP.mul_corner_val B₂
        have hPB₂' := congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) (ι v)) hPB₂
        simp only [Subalgebra.coe_mul, mul_apply_eq_comp] at hPB₂'
        change (P : X →L[𝕜] X) ((B₁.1 : X →L[𝕜] X) ((B₂.1 : X →L[𝕜] X) (ι v))) =
          (P : X →L[𝕜] X) ((B₁.1 : X →L[𝕜] X) ((ι (π ((B₂.1 : X →L[𝕜] X) (ι v)))) : X))
        rw [hι_π, hPB₂']
      map_zero' := by
        ext v
        simp [IsIdempotentElem.Corner.val_zero]
      map_add' := fun B₁ B₂ ↦ by
        ext v
        simp [IsIdempotentElem.Corner.val_add]
      commutes' := fun r ↦ by
        ext v
        rw [IsIdempotentElem.Corner.val_algebraMap, Algebra.algebraMap_eq_smul_one]
        simp only [ContinuousLinearMap.comp_apply, Subalgebra.coe_smul, FunLike.coe_smul,
          Pi.smul_apply, one_apply_eq_self]
        change (P : X →L[𝕜] X) (r • (P : X →L[𝕜] X) (v : X)) = r • (v : X)
        rw [hP_fix v, map_smul, hP_fix v] }
  have hΨ_inj : Function.Injective Ψ := by
    intro B₁ B₂ hB
    apply Subtype.ext
    apply Subtype.ext
    ext x
    have hL : (P * B₁.1 * P : 𝒜) = B₁.1 := by rw [hP.mul_corner_val B₁, hP.corner_val_mul B₁]
    have hR : (P * B₂.1 * P : 𝒜) = B₂.1 := by rw [hP.mul_corner_val B₂, hP.corner_val_mul B₂]
    have hx₁ : (B₁.1 : X →L[𝕜] X) x =
        (P : X →L[𝕜] X) ((B₁.1 : X →L[𝕜] X) ((P : X →L[𝕜] X) x)) := by
      have h := (congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) x) hL).symm
      simpa only [Subalgebra.coe_mul, mul_apply_eq_comp, Function.comp_apply] using h
    have hx₂ : (B₂.1 : X →L[𝕜] X) x =
        (P : X →L[𝕜] X) ((B₂.1 : X →L[𝕜] X) ((P : X →L[𝕜] X) x)) := by
      have h := (congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) x) hR).symm
      simpa only [Subalgebra.coe_mul, mul_apply_eq_comp, Function.comp_apply] using h
    have hΨ_eq := congrArg (fun T : X₁ →L[𝕜] X₁ ↦ (T (π x) : X)) hB
    simpa [Ψ, hι_π] using hx₁.trans (hΨ_eq.trans hx₂.symm)
  let 𝒜₁ : Subalgebra 𝕜 (X₁ →L[𝕜] X₁) := Ψ.range
  have h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁ := by
    intro T₁ hT₁
    rw [SetLike.mem_coe, ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff] at hT₁
    let T₀ : X →L[𝕜] X := ι.comp (T₁.comp π)
    have hT₀_fin : (T₀ : X →ₗ[𝕜] X).HasFiniteRange := by
      have hle : LinearMap.range (T₀ : X →ₗ[𝕜] X) ≤
          (LinearMap.range (T₁ : X₁ →ₗ[𝕜] X₁)).map X₁.subtype := by
        rintro _ ⟨x, rfl⟩
        exact ⟨T₁ (π x), ⟨π x, rfl⟩, rfl⟩
      have hfd1 : FiniteDimensional 𝕜 (LinearMap.range (T₁ : X₁ →ₗ[𝕜] X₁)) := .of_fg hT₁
      have hfd2 : FiniteDimensional 𝕜 ((LinearMap.range (T₁ : X₁ →ₗ[𝕜] X₁)).map X₁.subtype) :=
        Module.Finite.map _ _
      have hfd0 : FiniteDimensional 𝕜 (LinearMap.range (T₀ : X →ₗ[𝕜] X)) :=
        Submodule.finiteDimensional_of_le hle
      exact Module.Finite.iff_fg.mp hfd0
    have hT₀_mem : T₀ ∈ 𝒜 :=
      h𝒜 (ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mpr hT₀_fin)
    let T_𝒜 : 𝒜 := ⟨T₀, hT₀_mem⟩
    have hPT_𝒜P : P * T_𝒜 * P = T_𝒜 := by
      apply Subtype.ext
      ext x
      simp only [Subalgebra.coe_mul, mul_apply_eq_comp, T_𝒜, T₀, ι, π]
      have hπP : π ((P : X →L[𝕜] X) x) = π x := by
        rw [← hι_π x, hπ_ι (π x)]
      change (P : X →L[𝕜] X) ((T₁ (π ((P : X →L[𝕜] X) x)) : X₁) : X) = (T₁ (π x) : X)
      rw [hπP, hP_fix]
    refine ⟨hP.compress T_𝒜, ?_⟩
    ext v
    have hval : (hP.compress T_𝒜).1 = T_𝒜 := by
      rw [IsIdempotentElem.val_compress, hPT_𝒜P]
    simp only [Ψ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      ContinuousLinearMap.comp_apply, hval, T_𝒜, T₀]
    rw [hπ_ι, hπ_ι]
  let Sc : hP.Corner := hP.compress S
  have hSc_val : Sc.1 = S := by
    rw [IsIdempotentElem.val_compress, hSP]
  let Sc₁ : 𝒜₁ := ⟨Ψ Sc, AlgHom.mem_range_self Ψ Sc⟩
  have hcomm₁ : ∀ A₁ : 𝒜₁, kCommutator A₁ Sc₁ 3 = 0 := by
    intro A₁
    obtain ⟨B, hB⟩ := A₁.2
    have hB' : (A₁ : X₁ →L[𝕜] X₁) = Ψ B := hB.symm
    apply Subtype.ext
    have hcoe : ((kCommutator A₁ Sc₁ 3 : 𝒜₁) : X₁ →L[𝕜] X₁) =
        kCommutator (Ψ B) (Ψ Sc) 3 := by
      have hmap := (ringHom_map_kCommutator 𝒜₁.val A₁ Sc₁ 3).symm
      change ((kCommutator A₁ Sc₁ 3 : 𝒜₁) : X₁ →L[𝕜] X₁) =
        kCommutator (A₁ : X₁ →L[𝕜] X₁) (Ψ Sc) 3 at hmap
      rw [hmap, hB']
    rw [hcoe, ringHom_map_kCommutator Ψ]
    have hBc : (kCommutator B Sc 3).1 = kCommutator B.1 Sc.1 3 := by
      have hk : ∀ k : ℕ, (kCommutator B Sc k).1 = kCommutator B.1 Sc.1 k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
            simp only [kCommutator_succ, IsIdempotentElem.Corner.val_sub,
              IsIdempotentElem.Corner.val_mul, ih]
      exact hk 3
    have hzero : kCommutator B Sc 3 = 0 := by
      apply Subtype.ext
      rw [hBc, hSc_val, IsIdempotentElem.Corner.val_zero]
      have hPB : P * B.1 * P = B.1 := by rw [hP.mul_corner_val B, hP.corner_val_mul B]
      rw [← hPB]
      exact hcomm B.1
    rw [hzero, map_zero, ZeroMemClass.coe_zero]
  obtain ⟨lam, N₁, hN₁_sq, hS₁_eq⟩ := (lemma_2_3 h𝒜₁ Sc₁).mp hcomm₁
  obtain ⟨Nc, hNc⟩ := N₁.2
  have hNc' : Ψ Nc = (N₁ : X₁ →L[𝕜] X₁) := hNc
  have hNc_sq : Nc ^ 2 = 0 := by
    apply hΨ_inj
    rw [map_pow, hNc', map_zero]
    exact congrArg Subtype.val (mem_squareZeroSet_iff.mp hN₁_sq)
  have hSc_eq : Sc = algebraMap 𝕜 hP.Corner lam + Nc := by
    apply hΨ_inj
    rw [map_add, AlgHom.commutes, hNc']
    have heq' := congrArg Subtype.val hS₁_eq
    simpa [𝒜₁] using heq'
  refine ⟨lam, Nc.1, ?_, ?_, ?_⟩
  · rw [hP.mul_corner_val Nc, hP.corner_val_mul Nc]
  · rw [mem_squareZeroSet_iff]
    have := congrArg Subtype.val hNc_sq
    simpa [sq, IsIdempotentElem.Corner.val_mul] using this
  · have := congrArg Subtype.val hSc_eq
    simpa [hSc_val, IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_algebraMap]
      using this

end CornerLemma23

/-! ### 3. Peirce diagonalization of `Φ(P)` and `Φ(1 - P)` (Claims 3.1–3.3 and Step 3) -/

section StepThree

/-- **Claim 3.1**: For any idempotent `P : 𝒜` and any `A : 𝒜`, `[A, Φ P]_3` belongs to the
off-diagonal Peirce sum `P 𝒜 (1 - P) + (1 - P) 𝒜 P`; equivalently, `[A, Φ P]_3 = [[A, Φ P]_3, P]_2`
and both diagonal corners `P * [A, Φ P]_3 * P` and `(1 - P) * [A, Φ P]_3 * (1 - P)` vanish. -/
theorem claim_3_1
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)}
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P : 𝒜} (hP : IsIdempotentElem P) (A : 𝒜) :
    kCommutator (kCommutator A (Φ P) 3) P 2 = kCommutator A (Φ P) 3 ∧
      P * kCommutator A (Φ P) 3 * P = 0 ∧
      (1 - P) * kCommutator A (Φ P) 3 * (1 - P) = 0 := by
  obtain ⟨T, rfl⟩ := hsurj A
  have hid : kCommutator (kCommutator (Φ T) (Φ P) 3) P 2 = kCommutator (Φ T) (Φ P) 3 := by
    rw [hΦ T P, kCommutator_three_of_isIdempotentElem T hP,
      kCommutator_two_of_isIdempotentElem _ hP]
    calc P * (T * P - P * T) * (1 - P) + (1 - P) * (T * P - P * T) * P
      _ = P * T * P - P * (P * T) - P * T * (P * P) + P * (P * T) * P +
            (T * (P * P) - P * T * P - (P * T) * (P * P) + P * (P * T) * P) := by
          noncomm_ring
      _ = P * T * P - P * T - P * T * P + P * T * P +
            (T * P - P * T * P - P * T * P + P * T * P) := by
          rw [hP.eq, ← mul_assoc P P T, hP.eq]
      _ = T * P - P * T := by abel
  refine ⟨hid, ?_, ?_⟩
  · have h2 := congrArg (fun B : 𝒜 ↦ P * B * P) hid
    rw [kCommutator_two_of_isIdempotentElem _ hP] at h2
    calc P * kCommutator (Φ T) (Φ P) 3 * P
      _ = P * (P * kCommutator (Φ T) (Φ P) 3 * (1 - P) +
            (1 - P) * kCommutator (Φ T) (Φ P) 3 * P) * P := h2.symm
      _ = P * (P * kCommutator (Φ T) (Φ P) 3 * ((1 - P) * P)) +
            (P * (1 - P)) * kCommutator (Φ T) (Φ P) 3 * P * P := by
          noncomm_ring
      _ = 0 := by rw [hP.one_sub_mul_self, hP.mul_one_sub_self]; simp
  · have h2 := congrArg (fun B : 𝒜 ↦ (1 - P) * B * (1 - P)) hid
    rw [kCommutator_two_of_isIdempotentElem _ hP] at h2
    calc (1 - P) * kCommutator (Φ T) (Φ P) 3 * (1 - P)
      _ = (1 - P) * (P * kCommutator (Φ T) (Φ P) 3 * (1 - P) +
            (1 - P) * kCommutator (Φ T) (Φ P) 3 * P) * (1 - P) := h2.symm
      _ = ((1 - P) * P) * kCommutator (Φ T) (Φ P) 3 * (1 - P) * (1 - P) +
            (1 - P) * ((1 - P) * kCommutator (Φ T) (Φ P) 3 * (P * (1 - P))) := by
          noncomm_ring
      _ = 0 := by rw [hP.one_sub_mul_self, hP.mul_one_sub_self]; simp

section Claim32Helpers

/-- Four-block two-sided Peirce decomposition `S = P S P + P S (1 - P) + (1 - P) S P +
(1 - P) S (1 - P)` in any ring. -/
theorem peirce_sum_four {R : Type*} [Ring R] (P S : R) :
    S = P * S * P + P * S * (1 - P) + (1 - P) * S * P + (1 - P) * S * (1 - P) := by
  noncomm_ring

/-- Four-block Peirce expansion of `S ^ 2` along an idempotent `P`. -/
theorem peirce_sq_blocks {R : Type*} [Ring R] {P : R} (hP : IsIdempotentElem P) (S : R) :
    let S₁₁ := P * S * P
    let S₁₂ := P * S * (1 - P)
    let S₂₁ := (1 - P) * S * P
    let S₂₂ := (1 - P) * S * (1 - P)
    S ^ 2 = (S₁₁ ^ 2 + S₁₂ * S₂₁) + (S₁₁ * S₁₂ + S₁₂ * S₂₂) +
      (S₂₁ * S₁₁ + S₂₂ * S₂₁) + (S₂₂ ^ 2 + S₂₁ * S₁₂) := by
  intro S₁₁ S₁₂ S₂₁ S₂₂
  have hPQ : P * (1 - P) = 0 := hP.mul_one_sub_self
  have hQP : (1 - P) * P = 0 := hP.one_sub_mul_self
  have hS1122 : S₁₁ * S₂₂ = 0 := by
    simp only [S₁₁, S₂₂, mul_assoc, ← mul_assoc P (1 - P), hPQ, zero_mul, mul_zero]
  have hS1121 : S₁₁ * S₂₁ = 0 := by
    simp only [S₁₁, S₂₁, mul_assoc, ← mul_assoc P (1 - P), hPQ, zero_mul, mul_zero]
  have hS1211 : S₁₂ * S₁₁ = 0 := by
    simp only [S₁₂, S₁₁, mul_assoc, ← mul_assoc (1 - P) P, hQP, zero_mul, mul_zero]
  have hS1212 : S₁₂ * S₁₂ = 0 := by
    simp only [S₁₂, mul_assoc, ← mul_assoc (1 - P) P, hQP, zero_mul, mul_zero]
  have hS2121 : S₂₁ * S₂₁ = 0 := by
    simp only [S₂₁, mul_assoc, ← mul_assoc P (1 - P), hPQ, zero_mul, mul_zero]
  have hS2122 : S₂₁ * S₂₂ = 0 := by
    simp only [S₂₁, S₂₂, mul_assoc, ← mul_assoc P (1 - P), hPQ, zero_mul, mul_zero]
  have hS2211 : S₂₂ * S₁₁ = 0 := by
    simp only [S₂₂, S₁₁, mul_assoc, ← mul_assoc (1 - P) P, hQP, zero_mul, mul_zero]
  have hS2212 : S₂₂ * S₁₂ = 0 := by
    simp only [S₂₂, S₁₂, mul_assoc, ← mul_assoc (1 - P) P, hQP, zero_mul, mul_zero]
  have h1 : S = S₁₁ + S₁₂ + S₂₁ + S₂₂ := peirce_sum_four P S
  have hmul : S ^ 2 = (S₁₁ + S₁₂ + S₂₁ + S₂₂) * (S₁₁ + S₁₂ + S₂₁ + S₂₂) :=
    (sq S).trans (congrArg₂ (· * ·) h1 h1)
  rw [hmul]
  simp only [mul_add, add_mul, hS1122, hS1121, hS1211, hS1212, hS2121, hS2122, hS2211, hS2212,
    add_zero, zero_add]
  simp only [← sq]
  abel

/-- Four-block Peirce expansion of `S ^ 3` along an idempotent `P`. -/
theorem peirce_cube_blocks {R : Type*} [Ring R] {P : R} (hP : IsIdempotentElem P) (S : R) :
    let S₁₁ := P * S * P
    let S₁₂ := P * S * (1 - P)
    let S₂₁ := (1 - P) * S * P
    let S₂₂ := (1 - P) * S * (1 - P)
    let T₁₁ := S₁₁ ^ 2 + S₁₂ * S₂₁
    let T₁₂ := S₁₁ * S₁₂ + S₁₂ * S₂₂
    let T₂₁ := S₂₁ * S₁₁ + S₂₂ * S₂₁
    let T₂₂ := S₂₂ ^ 2 + S₂₁ * S₁₂
    S ^ 3 = (S₁₁ * T₁₁ + S₁₂ * T₂₁) + (S₁₁ * T₁₂ + S₁₂ * T₂₂) +
      (S₂₁ * T₁₁ + S₂₂ * T₂₁) + (S₂₁ * T₁₂ + S₂₂ * T₂₂) := by
  intro S₁₁ S₁₂ S₂₁ S₂₂ T₁₁ T₁₂ T₂₁ T₂₂
  have hPQ : P * (1 - P) = 0 := hP.mul_one_sub_self
  have hQP : (1 - P) * P = 0 := hP.one_sub_mul_self
  have hT11_left : P * T₁₁ = T₁₁ := by
    simp only [T₁₁, sq, mul_add, S₁₁, S₁₂, ← mul_assoc, hP.eq]
  have hT12_left : P * T₁₂ = T₁₂ := by
    simp only [T₁₂, mul_add, S₁₁, S₁₂, ← mul_assoc, hP.eq]
  have hT21_left : (1 - P) * T₂₁ = T₂₁ := by
    simp only [T₂₁, mul_add, S₂₁, S₂₂, ← mul_assoc, hP.one_sub.eq]
  have hT22_left : (1 - P) * T₂₂ = T₂₂ := by
    simp only [T₂₂, sq, mul_add, S₂₂, S₂₁, ← mul_assoc, hP.one_sub.eq]
  have hS11_T21 : S₁₁ * T₂₁ = 0 := by
    rw [← hT21_left]; simp only [S₁₁, mul_assoc, ← mul_assoc P (1 - P), hPQ, zero_mul, mul_zero]
  have hS11_T22 : S₁₁ * T₂₂ = 0 := by
    rw [← hT22_left]; simp only [S₁₁, mul_assoc, ← mul_assoc P (1 - P), hPQ, zero_mul, mul_zero]
  have hS12_T11 : S₁₂ * T₁₁ = 0 := by
    rw [← hT11_left]; simp only [S₁₂, mul_assoc, ← mul_assoc (1 - P) P, hQP, zero_mul, mul_zero]
  have hS12_T12 : S₁₂ * T₁₂ = 0 := by
    rw [← hT12_left]; simp only [S₁₂, mul_assoc, ← mul_assoc (1 - P) P, hQP, zero_mul, mul_zero]
  have hS21_T21 : S₂₁ * T₂₁ = 0 := by
    rw [← hT21_left]; simp only [S₂₁, mul_assoc, ← mul_assoc P (1 - P), hPQ, zero_mul, mul_zero]
  have hS21_T22 : S₂₁ * T₂₂ = 0 := by
    rw [← hT22_left]; simp only [S₂₁, mul_assoc, ← mul_assoc P (1 - P), hPQ, zero_mul, mul_zero]
  have hS22_T11 : S₂₂ * T₁₁ = 0 := by
    rw [← hT11_left]; simp only [S₂₂, mul_assoc, ← mul_assoc (1 - P) P, hQP, zero_mul, mul_zero]
  have hS22_T12 : S₂₂ * T₁₂ = 0 := by
    rw [← hT12_left]; simp only [S₂₂, mul_assoc, ← mul_assoc (1 - P) P, hQP, zero_mul, mul_zero]
  have h1 : S = S₁₁ + S₁₂ + S₂₁ + S₂₂ := peirce_sum_four P S
  have h2 : S ^ 2 = T₁₁ + T₁₂ + T₂₁ + T₂₂ := peirce_sq_blocks hP S
  have h3 : S ^ 3 = (S₁₁ + S₁₂ + S₂₁ + S₂₂) * (T₁₁ + T₁₂ + T₂₁ + T₂₂) := by
    rw [pow_succ' S 2, h2]
    exact congrArg (fun x ↦ x * (T₁₁ + T₁₂ + T₂₁ + T₂₂)) h1
  rw [h3]
  simp only [mul_add, add_mul, hS11_T21, hS11_T22, hS12_T11, hS12_T12,
    hS21_T21, hS21_T22, hS22_T11, hS22_T12, add_zero, zero_add]
  abel

/-- Triangular off-diagonal corner rigidity: if `D₁ = lam₁ • E₁ + M₁` and `D₂ = lam₂ • E₂ + M₂`
with orthogonal nonzero idempotents `E₁, E₂`, square-zero corner nilpotents `M₁, M₂`, and a
nonzero off-diagonal element `X₁₂ ∈ E₁ 𝒜 E₂` satisfy the `3`-commutator corner identities, then
`lam₁ = lam₂` and `M₁ * X₁₂ + X₁₂ * M₂ = 0`. -/
theorem peirce_triangular_eq
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {E₁ E₂ : 𝒜} (hE₁ : IsIdempotentElem E₁) (hE₂ : IsIdempotentElem E₂)
    (hE₁0 : E₁ ≠ 0) (hE₂0 : E₂ ≠ 0)
    {X₁₂ M₁ M₂ : 𝒜} (hX₁ : E₁ * X₁₂ = X₁₂) (hX₂ : X₁₂ * E₂ = X₁₂) (hX0 : X₁₂ ≠ 0)
    (hM₁l : E₁ * M₁ = M₁) (hM₁r : M₁ * E₁ = M₁) (hM₁sq : M₁ ^ 2 = 0)
    (hM₂l : E₂ * M₂ = M₂) (hM₂r : M₂ * E₂ = M₂) (hM₂sq : M₂ ^ 2 = 0)
    (lam₁ lam₂ : 𝕜)
    (heq1 : ∀ A : 𝒜,
      let D₁ := lam₁ • E₁ + M₁
      let D₂ := lam₂ • E₂ + M₂
      let T := D₁ * X₁₂ + X₁₂ * D₂
      let U := D₁ * T + X₁₂ * D₂ ^ 2
      U * A * E₁ - 3 * T * A * D₁ + 3 * X₁₂ * A * D₁ ^ 2 = 0)
    (heq2 : ∀ A : 𝒜,
      let D₁ := lam₁ • E₁ + M₁
      let D₂ := lam₂ • E₂ + M₂
      let T := D₁ * X₁₂ + X₁₂ * D₂
      let U := D₁ * T + X₁₂ * D₂ ^ 2
      E₂ * A * U - 3 * D₂ * A * T + 3 * D₂ ^ 2 * A * X₁₂ = 0) :
    lam₁ = lam₂ ∧ M₁ * X₁₂ + X₁₂ * M₂ = 0 := by
  have : Nontrivial X := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp (show (E₁ : X →L[𝕜] X) ≠ 0 from
      fun h ↦ hE₁0 (Subtype.ext h))
    exact ⟨⟨(E₁ : X →L[𝕜] X) x, 0, hx⟩⟩
  let D₁ := lam₁ • E₁ + M₁
  let D₂ := lam₂ • E₂ + M₂
  let T := D₁ * X₁₂ + X₁₂ * D₂
  let U := D₁ * T + X₁₂ * D₂ ^ 2
  have hD₁sq : D₁ ^ 2 = lam₁ ^ 2 • E₁ + (2 * lam₁) • M₁ := by
    calc D₁ ^ 2
      _ = (lam₁ • E₁ + M₁) * (lam₁ • E₁ + M₁) := sq D₁
      _ = (lam₁ * lam₁) • (E₁ * E₁) + lam₁ • (E₁ * M₁) + lam₁ • (M₁ * E₁) + M₁ ^ 2 := by
          rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
            mul_smul_comm, smul_smul, ← sq (M₁ : 𝒜)]
          abel
      _ = lam₁ ^ 2 • E₁ + (2 * lam₁) • M₁ := by
          rw [hE₁.eq, hM₁l, hM₁r, hM₁sq, add_zero, ← sq, two_mul, add_smul]
          abel
  have hD₂sq : D₂ ^ 2 = lam₂ ^ 2 • E₂ + (2 * lam₂) • M₂ := by
    calc D₂ ^ 2
      _ = (lam₂ • E₂ + M₂) * (lam₂ • E₂ + M₂) := sq D₂
      _ = (lam₂ * lam₂) • (E₂ * E₂) + lam₂ • (E₂ * M₂) + lam₂ • (M₂ * E₂) + M₂ ^ 2 := by
          rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
            mul_smul_comm, smul_smul, ← sq (M₂ : 𝒜)]
          abel
      _ = lam₂ ^ 2 • E₂ + (2 * lam₂) • M₂ := by
          rw [hE₂.eq, hM₂l, hM₂r, hM₂sq, add_zero, ← sq, two_mul, add_smul]
          abel
  have hT_exp : T = (lam₁ + lam₂) • X₁₂ + (M₁ * X₁₂ + X₁₂ * M₂) := by
    calc T
      _ = (lam₁ • E₁ + M₁) * X₁₂ + X₁₂ * (lam₂ • E₂ + M₂) := rfl
      _ = (lam₁ + lam₂) • X₁₂ + (M₁ * X₁₂ + X₁₂ * M₂) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hX₁, hX₂, add_smul]
          abel
  have hU_M10 : M₁ = 0 → U = (lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2) • X₁₂ +
      (lam₁ + 2 * lam₂) • (X₁₂ * M₂) := by
    intro hM₁0
    have hD₁ : D₁ = lam₁ • E₁ := by simp [D₁, hM₁0]
    have hT' : T = (lam₁ + lam₂) • X₁₂ + X₁₂ * M₂ := by simp [hT_exp, hM₁0]
    calc U
      _ = (lam₁ • E₁) * ((lam₁ + lam₂) • X₁₂ + X₁₂ * M₂) +
            X₁₂ * (lam₂ ^ 2 • E₂ + (2 * lam₂) • M₂) := by
          simp only [U, hD₁, hT', hD₂sq]
      _ = ((lam₁ + lam₂) * lam₁) • (E₁ * X₁₂) + lam₁ • ((E₁ * X₁₂) * M₂) +
            (lam₂ ^ 2 • (X₁₂ * E₂) + (2 * lam₂) • (X₁₂ * M₂)) := by
          simp only [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc E₁ X₁₂ M₂]
      _ = (lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2) • X₁₂ + (lam₁ + 2 * lam₂) • (X₁₂ * M₂) := by
          rw [hX₁, hX₂]
          module
  have hU_M20 : M₂ = 0 → U = (lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2) • X₁₂ +
      (2 * lam₁ + lam₂) • (M₁ * X₁₂) := by
    intro hM₂0
    have hD₂ : D₂ = lam₂ • E₂ := by simp [D₂, hM₂0]
    have hT' : T = (lam₁ + lam₂) • X₁₂ + M₁ * X₁₂ := by simp [hT_exp, hM₂0]
    have hD₂_sq' : (lam₂ • E₂) ^ 2 = lam₂ ^ 2 • E₂ := by
      rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hE₂.eq]
    calc U
      _ = (lam₁ • E₁ + M₁) * ((lam₁ + lam₂) • X₁₂ + M₁ * X₁₂) +
            X₁₂ * (lam₂ ^ 2 • E₂) := by
          simp only [U, D₁, hT', hD₂, hD₂_sq']
      _ = (lam₁ + lam₂) • (lam₁ • (E₁ * X₁₂) + M₁ * X₁₂) +
            (lam₁ • ((E₁ * M₁) * X₁₂) + (M₁ * M₁) * X₁₂) + lam₂ ^ 2 • (X₁₂ * E₂) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            ← mul_assoc E₁ M₁ X₁₂, ← mul_assoc M₁ M₁ X₁₂]
      _ = (lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2) • X₁₂ + (2 * lam₁ + lam₂) • (M₁ * X₁₂) := by
          rw [hX₁, hX₂, hM₁l, ← sq (M₁ : 𝒜), hM₁sq, zero_mul, add_zero]
          module
  let L_E := U - (3 * lam₁) • T + (3 * lam₁ ^ 2) • X₁₂
  let L_M := (-3 : 𝕜) • T + (6 * lam₁) • X₁₂
  have heq1_rew : ∀ A : 𝒜, L_E * A * E₁ + L_M * A * M₁ = 0 := by
    intro A
    have h0 := heq1 A
    dsimp only at h0
    change U * A * E₁ - 3 * T * A * (lam₁ • E₁ + M₁) + 3 * X₁₂ * A * D₁ ^ 2 = 0 at h0
    have h3 : (3 : 𝒜) = (3 : 𝕜) • (1 : 𝒜) := by rw [Algebra.smul_def, mul_one, map_ofNat]
    rw [hD₁sq, h3] at h0
    calc L_E * A * E₁ + L_M * A * M₁
      _ = (U * A * E₁ - (3 * lam₁) • (T * A * E₁) + (3 * lam₁ ^ 2) • (X₁₂ * A * E₁)) +
            ((-3 : 𝕜) • (T * A * M₁) + (6 * lam₁) • (X₁₂ * A * M₁)) := by
          simp only [L_E, L_M, sub_mul, add_mul, smul_mul_assoc]
      _ = U * A * E₁ - (3 : 𝕜) • 1 * T * A * (lam₁ • E₁ + M₁) +
            (3 : 𝕜) • 1 * X₁₂ * A * (lam₁ ^ 2 • E₁ + (2 * lam₁) • M₁) := by
          simp only [mul_add, smul_mul_assoc, mul_smul_comm, one_mul]
          module
      _ = 0 := h0
  let R_E := U - (3 * lam₂) • T + (3 * lam₂ ^ 2) • X₁₂
  let R_M := (-3 : 𝕜) • T + (6 * lam₂) • X₁₂
  have heq2_rew : ∀ A : 𝒜, E₂ * A * R_E + M₂ * A * R_M = 0 := by
    intro A
    have h0 := heq2 A
    dsimp only at h0
    change E₂ * A * U - 3 * (lam₂ • E₂ + M₂) * A * T + 3 * D₂ ^ 2 * A * X₁₂ = 0 at h0
    have h3 : (3 : 𝒜) = (3 : 𝕜) • (1 : 𝒜) := by rw [Algebra.smul_def, mul_one, map_ofNat]
    rw [hD₂sq, h3] at h0
    calc E₂ * A * R_E + M₂ * A * R_M
      _ = (E₂ * A * U - (3 * lam₂) • (E₂ * A * T) + (3 * lam₂ ^ 2) • (E₂ * A * X₁₂)) +
            ((-3 : 𝕜) • (M₂ * A * T) + (6 * lam₂) • (M₂ * A * X₁₂)) := by
          simp only [R_E, R_M, mul_sub, mul_add, mul_smul_comm]
      _ = E₂ * A * U - (3 : 𝕜) • 1 * (lam₂ • E₂ + M₂) * A * T +
            (3 : 𝕜) • 1 * (lam₂ ^ 2 • E₂ + (2 * lam₂) • M₂) * A * X₁₂ := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul]
          module
      _ = 0 := h0
  have hLeft : (M₁ = 0 → L_E = 0) ∧ (M₁ ≠ 0 → L_E = 0 ∧ L_M = 0) := by
    refine ⟨fun hM₁0 ↦ ?_, fun hM₁_ne ↦ ?_⟩
    · have h0 : ∀ A : 𝒜, L_E * A * E₁ = 0 := fun A ↦ by
        have h := heq1_rew A
        rw [hM₁0, mul_zero, add_zero] at h
        exact h
      exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp h𝒜.isPrimeRing).2 L_E E₁ h0).resolve_right
        hE₁0
    · have hli := linearIndependent_idempotent_of_sq_zero (𝕜 := 𝕜) hM₁r hM₁_ne hM₁sq
      have hmem := lemma_2_1_left h𝒜 ![L_E, L_M] ![E₁, M₁] (Fin.elim0) (Fin.elim0) hli
        (fun A ↦ by simpa [Fin.sum_univ_two] using heq1_rew A)
      simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
      have h0 := hmem 0
      have h1 := hmem 1
      exact ⟨h0, h1⟩
  have hRight : (M₂ = 0 → R_E = 0) ∧ (M₂ ≠ 0 → R_E = 0 ∧ R_M = 0) := by
    refine ⟨fun hM₂0 ↦ ?_, fun hM₂_ne ↦ ?_⟩
    · have h0 : ∀ A : 𝒜, E₂ * A * R_E = 0 := fun A ↦ by
        have h := heq2_rew A
        rw [hM₂0, zero_mul, zero_mul, add_zero] at h
        exact h
      exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp h𝒜.isPrimeRing).2 E₂ R_E h0).resolve_left
        hE₂0
    · have hli := linearIndependent_idempotent_of_sq_zero (𝕜 := 𝕜) hM₂r hM₂_ne hM₂sq
      have hmem := lemma_2_1_right h𝒜 ![E₂, M₂] ![R_E, R_M] (Fin.elim0) (Fin.elim0) hli
        (fun A ↦ by simpa [Fin.sum_univ_two] using heq2_rew A)
      simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
      exact ⟨hmem 0, hmem 1⟩
  have cancel_nonzero_smul : ∀ c : 𝕜, c • X₁₂ = 0 → c = 0 := fun c hc ↦ by
    by_contra hc_ne
    have h := congrArg (fun x : 𝒜 ↦ c⁻¹ • x) hc
    rw [inv_smul_smul₀ hc_ne, smul_zero] at h
    exact hX0 h
  have hT_eq_of_LM : L_M = 0 → T = (2 * lam₁) • X₁₂ := fun hLM ↦ by
    have h3 : (3 : 𝕜) • T = (6 * lam₁) • X₁₂ := by
      have h0 : (-3 : 𝕜) • T + (6 * lam₁) • X₁₂ = 0 := hLM
      calc (3 : 𝕜) • T
        _ = (3 : 𝕜) • T + ((-3 : 𝕜) • T + (6 * lam₁) • X₁₂) := by rw [h0, add_zero]
        _ = (6 * lam₁) • X₁₂ := by module
    have h3ne : (3 : 𝕜) ≠ 0 := by norm_num
    have h4 := congrArg (fun x : 𝒜 ↦ (3 : 𝕜)⁻¹ • x) h3
    simp only [smul_smul, inv_mul_cancel₀ h3ne, one_smul] at h4
    rwa [show (3 : 𝕜)⁻¹ * (6 * lam₁) = 2 * lam₁ by ring] at h4
  have hT_eq_of_RM : R_M = 0 → T = (2 * lam₂) • X₁₂ := fun hRM ↦ by
    have h3 : (3 : 𝕜) • T = (6 * lam₂) • X₁₂ := by
      have h0 : (-3 : 𝕜) • T + (6 * lam₂) • X₁₂ = 0 := hRM
      calc (3 : 𝕜) • T
        _ = (3 : 𝕜) • T + ((-3 : 𝕜) • T + (6 * lam₂) • X₁₂) := by rw [h0, add_zero]
        _ = (6 * lam₂) • X₁₂ := by module
    have h3ne : (3 : 𝕜) ≠ 0 := by norm_num
    have h4 := congrArg (fun x : 𝒜 ↦ (3 : 𝕜)⁻¹ • x) h3
    simp only [smul_smul, inv_mul_cancel₀ h3ne, one_smul] at h4
    rwa [show (3 : 𝕜)⁻¹ * (6 * lam₂) = 2 * lam₂ by ring] at h4
  by_cases hM1 : M₁ = 0 <;> by_cases hM2 : M₂ = 0
  · have hRE := hRight.1 hM2
    have hU : U = (lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2) • X₁₂ := by
      rw [hU_M10 hM1, hM2, mul_zero, smul_zero, add_zero]
    have hT' : T = (lam₁ + lam₂) • X₁₂ := by simp [hT_exp, hM1, hM2]
    have h0 : ((lam₁ - lam₂) ^ 2) • X₁₂ = 0 := by
      calc ((lam₁ - lam₂) ^ 2) • X₁₂
        _ = U - (3 * lam₂) • T + (3 * lam₂ ^ 2) • X₁₂ := by
            rw [hU, hT']
            module
        _ = 0 := hRE
    have hlam : lam₁ = lam₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp (cancel_nonzero_smul _ h0))
    exact ⟨hlam, by simp [hM1, hM2]⟩
  · have hLE := hLeft.1 hM1
    obtain ⟨_, hRM⟩ := hRight.2 hM2
    have hT' := hT_eq_of_RM hRM
    have hXM2 : X₁₂ * M₂ = (lam₂ - lam₁) • X₁₂ := by
      have hdiff : (lam₁ + lam₂) • X₁₂ + X₁₂ * M₂ = (2 * lam₂) • X₁₂ := by
        simpa [hT_exp, hM1] using hT'
      calc X₁₂ * M₂
        _ = (lam₁ + lam₂) • X₁₂ + X₁₂ * M₂ - (lam₁ + lam₂) • X₁₂ := by abel
        _ = (2 * lam₂) • X₁₂ - (lam₁ + lam₂) • X₁₂ := by rw [hdiff]
        _ = (lam₂ - lam₁) • X₁₂ := by module
    have hU : U = (3 * lam₂ ^ 2) • X₁₂ := by
      rw [hU_M10 hM1, hXM2]
      module
    have h0 : (3 * (lam₁ - lam₂) ^ 2) • X₁₂ = 0 := by
      calc (3 * (lam₁ - lam₂) ^ 2) • X₁₂
        _ = U - (3 * lam₁) • T + (3 * lam₁ ^ 2) • X₁₂ := by
            rw [hU, hT']
            module
        _ = 0 := hLE
    have h3ne : (3 : 𝕜) ≠ 0 := by norm_num
    have hlam : lam₁ = lam₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (cancel_nonzero_smul _ h0)).resolve_left h3ne))
    refine ⟨hlam, ?_⟩
    rw [hM1, zero_mul, zero_add, hXM2, hlam, sub_self, zero_smul]
  · obtain ⟨_, hLM⟩ := hLeft.2 hM1
    have hRE := hRight.1 hM2
    have hT' := hT_eq_of_LM hLM
    have hM1X : M₁ * X₁₂ = (lam₁ - lam₂) • X₁₂ := by
      have hdiff : (lam₁ + lam₂) • X₁₂ + M₁ * X₁₂ = (2 * lam₁) • X₁₂ := by
        simpa [hT_exp, hM2] using hT'
      calc M₁ * X₁₂
        _ = (lam₁ + lam₂) • X₁₂ + M₁ * X₁₂ - (lam₁ + lam₂) • X₁₂ := by abel
        _ = (2 * lam₁) • X₁₂ - (lam₁ + lam₂) • X₁₂ := by rw [hdiff]
        _ = (lam₁ - lam₂) • X₁₂ := by module
    have hU : U = (3 * lam₁ ^ 2) • X₁₂ := by
      rw [hU_M20 hM2, hM1X]
      module
    have h0 : (3 * (lam₁ - lam₂) ^ 2) • X₁₂ = 0 := by
      calc (3 * (lam₁ - lam₂) ^ 2) • X₁₂
        _ = U - (3 * lam₂) • T + (3 * lam₂ ^ 2) • X₁₂ := by
            rw [hU, hT']
            module
        _ = 0 := hRE
    have h3ne : (3 : 𝕜) ≠ 0 := by norm_num
    have hlam : lam₁ = lam₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (cancel_nonzero_smul _ h0)).resolve_left h3ne))
    refine ⟨hlam, ?_⟩
    rw [hM2, mul_zero, add_zero, hM1X, hlam, sub_self, zero_smul]
  · obtain ⟨_, hLM⟩ := hLeft.2 hM1
    obtain ⟨_, hRM⟩ := hRight.2 hM2
    have hT1 := hT_eq_of_LM hLM
    have hT2 := hT_eq_of_RM hRM
    have h0 : (2 * (lam₁ - lam₂)) • X₁₂ = 0 := by
      calc (2 * (lam₁ - lam₂)) • X₁₂
        _ = (2 * lam₁) • X₁₂ - (2 * lam₂) • X₁₂ := by module
        _ = T - T := by rw [← hT1, ← hT2]
        _ = 0 := sub_self T
    have hlam : lam₁ = lam₂ := sub_eq_zero.mp
      ((mul_eq_zero.mp (cancel_nonzero_smul _ h0)).resolve_left two_ne_zero)
    refine ⟨hlam, ?_⟩
    have hdiff : (lam₁ + lam₂) • X₁₂ + (M₁ * X₁₂ + X₁₂ * M₂) = (2 * lam₁) • X₁₂ := by
      rw [← hT_exp, hT1]
    calc M₁ * X₁₂ + X₁₂ * M₂
      _ = (lam₁ + lam₂) • X₁₂ + (M₁ * X₁₂ + X₁₂ * M₂) - (lam₁ + lam₂) • X₁₂ := by abel
      _ = (2 * lam₁) • X₁₂ - (lam₁ + lam₂) • X₁₂ := by rw [hdiff]
      _ = (lam₁ - lam₂) • X₁₂ := by module
      _ = 0 := by rw [hlam, sub_self, zero_smul]

end Claim32Helpers


end StepThree

end Papers.arxiv_1601_06336

end
