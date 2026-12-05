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

public import Papers.arxiv_1601_06336.PeirceDiagonalization

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Action on Low-Rank Idempotents and Orthogonal Rank-One Pairs (Step 4)

This module proves Step 4 of Meiyun Liu and Jinchuan Hou, *"Strong $3$-Commutativity Preserving
Maps on Standard Operator Algebras"* (`arXiv:1601.06336v1`):

1. **Vanishing of the square-zero part on rank-one idempotents (`step_4_rankOne`)**:
   For every rank-one idempotent `P : 𝒜` on a space of rank at least `2`, `idempNil P = 0`, so
   `Φ P = λ_P • P + algebraMap 𝕜 𝒜 μ_P`.
2. **Equality of scalar coefficients for orthogonal rank-one idempotents (`step_4_ortho`)**:
   For any orthogonal rank-one idempotents `P, Q : 𝒜` (`P * Q = 0` and `Q * P = 0`),
   `λ_P = λ_Q` (handling both `P + Q = 1` via Claim 3.3 and `P + Q ≠ 1` via Step 3 applied to
   `P + Q`).
3. **Vanishing of the square-zero part on rank-`≤ 2` idempotents (`step_4_rankLeTwo`)**:
   Every nontrivial idempotent `P : 𝒜` whose range has finite dimension at most `2` satisfies
   `idempNil P = 0`.

## Main declarations

* `Papers.arxiv_1601_06336.step_4_rankOne`.
* `Papers.arxiv_1601_06336.step_4_ortho`.
* `Papers.arxiv_1601_06336.step_4_rankTwo`.
* `Papers.arxiv_1601_06336.step_4_rankLeTwo`.

## Source correspondence

* `main.tex` (`arXiv:1601.06336v1`):
  * Step 4 (`main.tex:517-630`) — `step_4_rankOne`, `step_4_ortho`, `step_4_rankTwo`,
    `step_4_rankLeTwo`.
-/

public section

namespace Papers.arxiv_1601_06336

section StepFour

private lemma corner_rankOne_sqZero_eq_zero
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} {P N : 𝒜}
    (hP : IsRankOneIdempotent (P : X →L[𝕜] X))
    (hPNP : P * N = N * P) (hN : N ∈ squareZeroSet 𝒜) :
    P * N = 0 ∧ N * P = 0 := by
  obtain ⟨f, x, hfx, hP_eq⟩ := hP
  have hP_idem : P * P = P := Subtype.ext (by
    rw [Subalgebra.coe_mul, hP_eq]
    exact (ContinuousLinearMap.isIdempotentElem_smulRight_of_apply_eq_one hfx).eq)
  have hPN_eq : P * N = f ((N : X →L[𝕜] X) x) • P := by
    have hPN_r : (P * N) * P = P * N := by
      rw [mul_assoc, ← hPNP, ← mul_assoc, hP_idem]
    apply Subtype.ext
    ext z
    have hz := congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) z) hPN_r.symm
    simp only [Subalgebra.coe_mul, mul_apply_eq_comp, hP_eq,
      ContinuousLinearMap.smulRight_apply, map_smul] at hz
    change ((P : X →L[𝕜] X) ((N : X →L[𝕜] X) z)) = f ((N : X →L[𝕜] X) x) • (P : X →L[𝕜] X) z
    rw [hP_eq]
    simp only [ContinuousLinearMap.smulRight_apply]
    rw [hz, smul_comm]
  have hP_ne : P ≠ 0 := fun h0 ↦
    (IsRankOneIdempotent.ne_zero ⟨f, x, hfx, hP_eq⟩) (congrArg Subtype.val h0)
  have hPN_sq : (P * N) ^ 2 = 0 := by
    calc (P * N) ^ 2
      _ = P * (N * P) * N := by rw [sq]; simp only [mul_assoc]
      _ = P * (P * N) * N := by rw [hPNP]
      _ = (P * P) * (N * N) := by simp only [mul_assoc]
      _ = P * N ^ 2 := by rw [hP_idem, sq]
      _ = 0 := by rw [mem_squareZeroSet_iff.mp hN, mul_zero]
  rw [hPN_eq, sq, smul_mul_assoc, mul_smul_comm, hP_idem, smul_smul] at hPN_sq
  have hc2 : f ((N : X →L[𝕜] X) x) * f ((N : X →L[𝕜] X) x) = 0 := by
    by_contra hne
    have hz := congrArg
      (fun T : 𝒜 ↦ (f ((N : X →L[𝕜] X) x) * f ((N : X →L[𝕜] X) x))⁻¹ • T) hPN_sq
    rw [inv_smul_smul₀ hne, smul_zero] at hz
    exact hP_ne hz
  have hc : f ((N : X →L[𝕜] X) x) = 0 := mul_self_eq_zero.mp hc2
  rw [hc, zero_smul] at hPN_eq
  exact ⟨hPN_eq, hPNP.symm.trans hPN_eq⟩

private lemma ortho_sum_nontrivial_eq
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P₁ P₂ : 𝒜}
    (hP₁ : IsRankOneIdempotent (P₁ : X →L[𝕜] X))
    (hP₂ : IsRankOneIdempotent (P₂ : X →L[𝕜] X))
    (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0)
    (hQ1 : P₁ + P₂ ≠ 1) :
    have hP₁_idem : IsIdempotentElem P₁ := Subtype.ext hP₁.isIdempotentElem.eq
    have hP₂_idem : IsIdempotentElem P₂ := Subtype.ext hP₂.isIdempotentElem.eq
    have hP₁0 : P₁ ≠ 0 := fun h ↦ hP₁.ne_zero (congrArg Subtype.val h)
    have hP₂0 : P₂ ≠ 0 := fun h ↦ hP₂.ne_zero (congrArg Subtype.val h)
    have hP₁1 : P₁ ≠ 1 := fun h ↦ by
      rw [h, one_mul] at h12; exact hP₂0 h12
    have hP₂1 : P₂ ≠ 1 := fun h ↦ by
      rw [h, mul_one] at h12; exact hP₁0 h12
    have hQ_idem : IsIdempotentElem (P₁ + P₂) := by
      change (P₁ + P₂) * (P₁ + P₂) = P₁ + P₂
      rw [add_mul, mul_add, mul_add, hP₁_idem.eq, hP₂_idem.eq, h12, h21, add_zero, zero_add]
    have hQ0 : P₁ + P₂ ≠ 0 := fun h ↦ by
      have hm := congrArg (fun T : 𝒜 ↦ P₁ * T) h
      rw [mul_add, hP₁_idem.eq, h12, add_zero, mul_zero] at hm
      exact hP₁0 hm
    P₂ * idempNil h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1 = 0 ∧
      idempNil h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1 * P₂ = 0 ∧
      P₁ * idempNil h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1 = 0 ∧
      idempNil h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1 * P₁ = 0 ∧
      P₁ * idempNil h𝒜 hsurj hΦ hQ_idem hQ0 hQ1 = 0 ∧
      P₂ * idempNil h𝒜 hsurj hΦ hQ_idem hQ0 hQ1 = 0 ∧
      idempScalar h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1 =
        idempScalar h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1 := by
  intro hP₁_idem hP₂_idem hP₁0 hP₂0 hP₁1 hP₂1 hQ_idem hQ0
  let Q := P₁ + P₂
  let P₃ := 1 - Q
  have hP₁₃ : P₁ * P₃ = 0 := by
    simp only [P₃, Q, mul_sub, mul_one, mul_add, hP₁_idem.eq, h12, add_zero, sub_self]
  have h₃P₁ : P₃ * P₁ = 0 := by
    simp only [P₃, Q, sub_mul, one_mul, add_mul, hP₁_idem.eq, h21, add_zero, sub_self]
  have hP₂₃ : P₂ * P₃ = 0 := by
    simp only [P₃, Q, mul_sub, mul_one, mul_add, hP₂_idem.eq, h21, zero_add, sub_self]
  have h₃P₂ : P₃ * P₂ = 0 := by
    simp only [P₃, Q, sub_mul, one_mul, add_mul, hP₂_idem.eq, h12, zero_add, sub_self]
  have hsum_one : P₁ + P₂ + P₃ = 1 := add_sub_cancel Q 1
  let lam₁ := idempScalar h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1
  let mu₁ := idempShift h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1
  let N₁ := idempNil h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1
  let lam₂ := idempScalar h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1
  let mu₂ := idempShift h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1
  let N₂ := idempNil h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1
  let lamQ := idempScalar h𝒜 hsurj hΦ hQ_idem hQ0 hQ1
  let muQ := idempShift h𝒜 hsurj hΦ hQ_idem hQ0 hQ1
  let NQ := idempNil h𝒜 hsurj hΦ hQ_idem hQ0 hQ1
  have hN₁_sq : N₁ ∈ squareZeroSet 𝒜 := idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1
  have hN₂_sq : N₂ ∈ squareZeroSet 𝒜 := idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1
  have hNQ_sq : NQ ∈ squareZeroSet 𝒜 := idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hQ_idem hQ0 hQ1
  obtain ⟨hP₁_N₁, hN₁_P₁⟩ := corner_rankOne_sqZero_eq_zero hP₁
    (idempNil_comm h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1) hN₁_sq
  obtain ⟨hP₂_N₂, hN₂_P₂⟩ := corner_rankOne_sqZero_eq_zero hP₂
    (idempNil_comm h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1) hN₂_sq
  have hQNQ : Q * NQ = NQ * Q := idempNil_comm h𝒜 hsurj hΦ hQ_idem hQ0 hQ1
  obtain ⟨c, hc⟩ := step_1 h𝒜 hsurj hΦ P₁ P₂
  have hEq : lamQ • Q + algebraMap 𝕜 𝒜 muQ + NQ =
      lam₁ • P₁ + lam₂ • P₂ + algebraMap 𝕜 𝒜 (mu₁ + mu₂ + c) + (N₁ + N₂) := by
    have h1 := (idemp_eq h𝒜 hsurj hΦ hQ_idem hQ0 hQ1).symm.trans hc
    rw [idemp_eq h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1,
      idemp_eq h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1] at h1
    simp only [map_add] at h1 ⊢
    calc lamQ • Q + algebraMap 𝕜 𝒜 muQ + NQ
      _ = (lam₁ • P₁ + algebraMap 𝕜 𝒜 mu₁ + N₁) +
            (lam₂ • P₂ + algebraMap 𝕜 𝒜 mu₂ + N₂) + algebraMap 𝕜 𝒜 c := h1
      _ = lam₁ • P₁ + lam₂ • P₂ +
            (algebraMap 𝕜 𝒜 mu₁ + algebraMap 𝕜 𝒜 mu₂ + algebraMap 𝕜 𝒜 c) + (N₁ + N₂) := by abel
  have hQP₁ : Q * P₁ = P₁ := by simp [Q, add_mul, hP₁_idem.eq, h21]
  have hP₁Q : P₁ * Q = P₁ := by simp [Q, mul_add, hP₁_idem.eq, h12]
  have hQP₂ : Q * P₂ = P₂ := by simp [Q, add_mul, hP₂_idem.eq, h12]
  have hP₂Q : P₂ * Q = P₂ := by simp [Q, mul_add, hP₂_idem.eq, h21]
  have hQP₃ : Q * P₃ = 0 := hQ_idem.mul_one_sub_self
  have h₃Q : P₃ * Q = 0 := hQ_idem.one_sub_mul_self
  have hN₁₂ : P₁ * NQ * P₂ = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ P₁ * T * P₂) hEq
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Algebra.algebraMap_eq_smul_one,
      mul_one, hP₁Q, hP₁_idem.eq, h12, smul_zero, zero_add] at h
    rwa [hP₁_N₁, zero_mul, mul_assoc P₁ N₂ P₂, hN₂_P₂, mul_zero, add_zero, add_zero] at h
  have hN₂₁ : P₂ * NQ * P₁ = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ P₂ * T * P₁) hEq
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Algebra.algebraMap_eq_smul_one,
      mul_one, hP₂Q, hP₂_idem.eq, h21, smul_zero, zero_add] at h
    rw [mul_assoc P₂ N₁ P₁, hN₁_P₁, mul_zero, hP₂_N₂, zero_mul, add_zero] at h
    exact h
  have hNQ_₁₃ : P₁ * NQ * P₃ = 0 := by
    calc P₁ * NQ * P₃ = P₁ * (Q * NQ) * P₃ := by rw [← mul_assoc, hP₁Q]
      _ = P₁ * (NQ * Q) * P₃ := by rw [hQNQ]
      _ = P₁ * NQ * (Q * P₃) := by simp only [mul_assoc]
      _ = 0 := by rw [hQP₃, mul_zero]
  have hNQ_₃₁ : P₃ * NQ * P₁ = 0 := by
    calc P₃ * NQ * P₁ = P₃ * (NQ * Q) * P₁ := by simp only [mul_assoc, hQP₁]
      _ = P₃ * (Q * NQ) * P₁ := by rw [hQNQ]
      _ = (P₃ * Q) * NQ * P₁ := by simp only [mul_assoc]
      _ = 0 := by rw [h₃Q, zero_mul, zero_mul]
  have hNQ_₂₃ : P₂ * NQ * P₃ = 0 := by
    calc P₂ * NQ * P₃ = P₂ * (Q * NQ) * P₃ := by rw [← mul_assoc, hP₂Q]
      _ = P₂ * (NQ * Q) * P₃ := by rw [hQNQ]
      _ = P₂ * NQ * (Q * P₃) := by simp only [mul_assoc]
      _ = 0 := by rw [hQP₃, mul_zero]
  have hNQ_₃₂ : P₃ * NQ * P₂ = 0 := by
    calc P₃ * NQ * P₂ = P₃ * (NQ * Q) * P₂ := by simp only [mul_assoc, hQP₂]
      _ = P₃ * (Q * NQ) * P₂ := by rw [hQNQ]
      _ = (P₃ * Q) * NQ * P₂ := by simp only [mul_assoc]
      _ = 0 := by rw [h₃Q, zero_mul, zero_mul]
  have hR₁₃ : P₁ * N₂ * P₃ = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ P₁ * T * P₃) hEq
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Algebra.algebraMap_eq_smul_one,
      mul_one, hP₁Q, hP₁_idem.eq, hP₁₃, h12, hNQ_₁₃, smul_zero, zero_mul, zero_add] at h
    rw [hP₁_N₁, zero_mul, zero_add] at h
    exact h.symm
  have hR₃₁ : P₃ * N₂ * P₁ = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ P₃ * T * P₁) hEq
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Algebra.algebraMap_eq_smul_one,
      mul_one, h₃Q, h₃P₁, h₃P₂, hNQ_₃₁, smul_zero, zero_add] at h
    rw [mul_assoc P₃ N₁ P₁, hN₁_P₁, mul_zero, zero_add] at h
    exact h.symm
  have hS₂₃ : P₂ * N₁ * P₃ = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ P₂ * T * P₃) hEq
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Algebra.algebraMap_eq_smul_one,
      mul_one, hP₂Q, hP₂_idem.eq, hP₂₃, h21, hNQ_₂₃, smul_zero, zero_add] at h
    rw [hP₂_N₂, zero_mul, add_zero] at h
    exact h.symm
  have hS₃₂ : P₃ * N₁ * P₂ = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ P₃ * T * P₂) hEq
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Algebra.algebraMap_eq_smul_one,
      mul_one, h₃Q, h₃P₁, h₃P₂, hNQ_₃₂, smul_zero, zero_add] at h
    rw [mul_assoc P₃ N₂ P₂, hN₂_P₂, mul_zero, add_zero] at h
    exact h.symm
  have hP₁_NQ : P₁ * NQ = P₁ * NQ * P₁ := by
    have h := congrArg (fun T : 𝒜 ↦ P₁ * NQ * T) hsum_one
    rw [mul_one, mul_add, mul_add, hN₁₂, hNQ_₁₃, add_zero, add_zero] at h
    exact h.symm
  have hNQ_P₁ : NQ * P₁ = P₁ * NQ * P₁ := by
    have h := congrArg (fun T : 𝒜 ↦ T * (NQ * P₁)) hsum_one
    rw [one_mul, add_mul, add_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      hN₂₁, hNQ_₃₁, add_zero, add_zero] at h
    exact h.symm
  have hP₂_NQ : P₂ * NQ = P₂ * NQ * P₂ := by
    have h := congrArg (fun T : 𝒜 ↦ P₂ * NQ * T) hsum_one
    rw [mul_one, mul_add, mul_add, hN₂₁, hNQ_₂₃, zero_add, add_zero] at h
    exact h.symm
  have hNQ_P₂ : NQ * P₂ = P₂ * NQ * P₂ := by
    have h := congrArg (fun T : 𝒜 ↦ T * (NQ * P₂)) hsum_one
    rw [one_mul, add_mul, add_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      hN₁₂, hNQ_₃₂, zero_add, add_zero] at h
    exact h.symm
  have ht₁₁ : P₁ * NQ = 0 :=
    (corner_rankOne_sqZero_eq_zero hP₁ (hP₁_NQ.trans hNQ_P₁.symm) hNQ_sq).1
  have ht₂₂ : P₂ * NQ = 0 :=
    (corner_rankOne_sqZero_eq_zero hP₂ (hP₂_NQ.trans hNQ_P₂.symm) hNQ_sq).1
  have hP₁_N₂ : P₁ * N₂ = P₁ * N₂ * P₁ := by
    have h := congrArg (fun T : 𝒜 ↦ P₁ * N₂ * T) hsum_one
    rw [mul_one, mul_add, mul_add, mul_assoc P₁ N₂ P₂, hN₂_P₂, mul_zero,
      hR₁₃, add_zero, add_zero] at h
    exact h.symm
  have hN₂_P₁ : N₂ * P₁ = P₁ * N₂ * P₁ := by
    have h := congrArg (fun T : 𝒜 ↦ T * (N₂ * P₁)) hsum_one
    rw [one_mul, add_mul, add_mul, ← mul_assoc, ← mul_assoc P₂ N₂ P₁, hP₂_N₂, zero_mul,
      ← mul_assoc P₃ N₂ P₁, hR₃₁, add_zero, add_zero] at h
    exact h.symm
  have hr₁₁ : P₁ * N₂ = 0 ∧ N₂ * P₁ = 0 :=
    corner_rankOne_sqZero_eq_zero hP₁ (hP₁_N₂.trans hN₂_P₁.symm) hN₂_sq
  have hP₂_N₁ : P₂ * N₁ = P₂ * N₁ * P₂ := by
    have h := congrArg (fun T : 𝒜 ↦ P₂ * N₁ * T) hsum_one
    rw [mul_one, mul_add, mul_add, mul_assoc P₂ N₁ P₁, hN₁_P₁, mul_zero,
      hS₂₃, zero_add, add_zero] at h
    exact h.symm
  have hN₁_P₂ : N₁ * P₂ = P₂ * N₁ * P₂ := by
    have h := congrArg (fun T : 𝒜 ↦ T * (N₁ * P₂)) hsum_one
    rw [one_mul, add_mul, add_mul, ← mul_assoc P₁ N₁ P₂, hP₁_N₁, zero_mul,
      ← mul_assoc P₂ N₁ P₂, ← mul_assoc P₃ N₁ P₂, hS₃₂, zero_add, add_zero] at h
    exact h.symm
  have hs₂₂ : P₂ * N₁ = 0 ∧ N₁ * P₂ = 0 :=
    corner_rankOne_sqZero_eq_zero hP₂ (hP₂_N₁.trans hN₁_P₂.symm) hN₁_sq
  have hdiag1 : (lamQ + muQ - (lam₁ + mu₁ + mu₂ + c)) • P₁ = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ P₁ * T) hEq
    simp only [mul_add, mul_smul_comm, Algebra.algebraMap_eq_smul_one, mul_one,
      hP₁Q, hP₁_idem.eq, h12, ht₁₁, hr₁₁.1, smul_zero, add_zero] at h
    rw [hP₁_N₁, add_zero] at h
    calc (lamQ + muQ - (lam₁ + mu₁ + mu₂ + c)) • P₁
      _ = (lamQ • P₁ + muQ • P₁) - (lam₁ • P₁ + (mu₁ + mu₂ + c) • P₁) := by module
      _ = 0 := sub_eq_zero.mpr h
  have hdiag2 : (lamQ + muQ - (lam₂ + mu₁ + mu₂ + c)) • P₂ = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ P₂ * T) hEq
    simp only [mul_add, mul_smul_comm, Algebra.algebraMap_eq_smul_one, mul_one,
      hP₂Q, hP₂_idem.eq, h21, ht₂₂, hs₂₂.1, smul_zero, zero_add, add_zero] at h
    rw [hP₂_N₂, add_zero] at h
    calc (lamQ + muQ - (lam₂ + mu₁ + mu₂ + c)) • P₂
      _ = (lamQ • P₂ + muQ • P₂) - (lam₂ • P₂ + (mu₁ + mu₂ + c) • P₂) := by module
      _ = 0 := sub_eq_zero.mpr h
  have hsc1 : lamQ + muQ = lam₁ + mu₁ + mu₂ + c := by
    by_contra hne
    have hne' : lamQ + muQ - (lam₁ + mu₁ + mu₂ + c) ≠ 0 := sub_ne_zero.mpr hne
    have hz := congrArg (fun T : 𝒜 ↦ (lamQ + muQ - (lam₁ + mu₁ + mu₂ + c))⁻¹ • T) hdiag1
    rw [inv_smul_smul₀ hne', smul_zero] at hz
    exact hP₁0 hz
  have hsc2 : lamQ + muQ = lam₂ + mu₁ + mu₂ + c := by
    by_contra hne
    have hne' : lamQ + muQ - (lam₂ + mu₁ + mu₂ + c) ≠ 0 := sub_ne_zero.mpr hne
    have hz := congrArg (fun T : 𝒜 ↦ (lamQ + muQ - (lam₂ + mu₁ + mu₂ + c))⁻¹ • T) hdiag2
    rw [inv_smul_smul₀ hne', smul_zero] at hz
    exact hP₂0 hz
  have hlam_eq : lam₁ = lam₂ := by
    have h12_eq : lam₁ + mu₁ + mu₂ + c = lam₂ + mu₁ + mu₂ + c := hsc1.symm.trans hsc2
    exact sub_eq_zero.mp (by calc lam₁ - lam₂
      _ = (lam₁ + mu₁ + mu₂ + c) - (lam₂ + mu₁ + mu₂ + c) := by ring
      _ = 0 := sub_eq_zero.mpr h12_eq)
  exact ⟨hs₂₂.1, hs₂₂.2, hr₁₁.1, hr₁₁.2, ht₁₁, ht₂₂, hlam_eq⟩

/-- **Step 4 (rank-one nilpotent vanishing)**: On a space `X` of rank at least `2`, every rank-one
idempotent `P : 𝒜` has `idempNil P = 0`, so
`Φ P = idempScalar P • P + algebraMap 𝕜 𝒜 (idempShift P)`. -/
theorem step_4_rankOne
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (hrank : 2 ≤ Module.rank 𝕜 X)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P : 𝒜} (hP : IsRankOneIdempotent (P : X →L[𝕜] X)) :
    have hP_idem : IsIdempotentElem P := Subtype.ext hP.isIdempotentElem.eq
    have hP0 : P ≠ 0 := fun h ↦ hP.ne_zero (congrArg Subtype.val h)
    have hP1 : P ≠ 1 := fun h ↦ hP.ne_one_of_two_le_rank hrank (congrArg Subtype.val h)
    idempNil h𝒜 hsurj hΦ hP_idem hP0 hP1 = 0 := by
  intro hP_idem hP0 hP1
  let N₁ := idempNil h𝒜 hsurj hΦ hP_idem hP0 hP1
  have hN₁_comm : P * N₁ = N₁ * P := idempNil_comm h𝒜 hsurj hΦ hP_idem hP0 hP1
  have hN₁_sq : N₁ ∈ squareZeroSet 𝒜 := idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hP_idem hP0 hP1
  obtain ⟨hPN₁, hN₁P⟩ := corner_rankOne_sqZero_eq_zero hP hN₁_comm hN₁_sq
  by_contra hN₁_ne
  have hN₁_clm_ne : (N₁ : X →L[𝕜] X) ≠ 0 := fun h ↦ hN₁_ne (Subtype.ext h)
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hN₁_clm_ne
  let v : X := (N₁ : X →L[𝕜] X) y
  have hv_ne : v ≠ 0 := hy
  have hPv : (P : X →L[𝕜] X) v = 0 := by
    have h := congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) y) hPN₁
    simpa [Subalgebra.coe_mul, mul_apply_eq_comp, v] using h
  have hQv : ((1 - P : 𝒜) : X →L[𝕜] X) v = v := by
    simp [hPv]
  obtain ⟨g₀, hg₀v⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hv_ne
  let g : StrongDual 𝕜 X := g₀.comp ((1 - P : 𝒜) : X →L[𝕜] X)
  have hgv : g v = 1 := by
    change g₀ (((1 - P : 𝒜) : X →L[𝕜] X) v) = 1
    rw [hQv, hg₀v]
  let P₂ : 𝒜 := ⟨g.smulRight v, h𝒜.smulRight_mem g v⟩
  have hP₂_r1 : IsRankOneIdempotent (P₂ : X →L[𝕜] X) := ⟨g, v, hgv, rfl⟩
  have hPP₂ : P * P₂ = 0 := by
    apply Subtype.ext
    ext z
    simp [P₂, Subalgebra.coe_mul, mul_apply_eq_comp, map_smul, hPv]
  have hP₂P : P₂ * P = 0 := by
    apply Subtype.ext
    ext z
    have hQP : (1 - P) * P = 0 := hP_idem.one_sub_mul_self
    have hQPz := congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) z) hQP
    change ((1 - P : 𝒜) : X →L[𝕜] X) ((P : X →L[𝕜] X) z) = 0 at hQPz
    change (g ((P : X →L[𝕜] X) z)) • v = 0
    have hgz : g ((P : X →L[𝕜] X) z) = 0 := by
      change g₀ (((1 - P : 𝒜) : X →L[𝕜] X) ((P : X →L[𝕜] X) z)) = 0
      rw [hQPz, map_zero]
    rw [hgz, zero_smul]
  have hP₂N₁_ne : P₂ * N₁ ≠ 0 := by
    intro h0
    have heval := congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) y) h0
    simp only [P₂, Subalgebra.coe_mul, mul_apply_eq_comp,
      ContinuousLinearMap.smulRight_apply, ZeroMemClass.coe_zero, zero_apply] at heval
    change g v • v = 0 at heval
    rw [hgv, one_smul] at heval
    exact hv_ne heval
  by_cases hsum : P + P₂ = 1
  · have hP₂_eq : P₂ = 1 - P := by rw [← hsum, add_sub_cancel_left]
    have hQN₁_comm : P₂ * N₁ = N₁ * P₂ := by
      rw [hP₂_eq, sub_mul, mul_sub, one_mul, mul_one, hN₁_comm]
    have hP₂N₁_zero := (corner_rankOne_sqZero_eq_zero hP₂_r1 hQN₁_comm hN₁_sq).1
    exact hP₂N₁_ne hP₂N₁_zero
  · exact hP₂N₁_ne (ortho_sum_nontrivial_eq h𝒜 hsurj hΦ hP hP₂_r1 hPP₂ hP₂P hsum).1

/-- **Step 4 (orthogonal rank-one scalar equality)**: On a space `X` of rank at least `2`, any two
orthogonal rank-one idempotents `P₁, P₂ : 𝒜` (`P₁ * P₂ = 0` and `P₂ * P₁ = 0`) have equal scalar
coefficients `idempScalar P₁ = idempScalar P₂`. -/
theorem step_4_ortho
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (hrank : 2 ≤ Module.rank 𝕜 X)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P₁ P₂ : 𝒜}
    (hP₁ : IsRankOneIdempotent (P₁ : X →L[𝕜] X))
    (hP₂ : IsRankOneIdempotent (P₂ : X →L[𝕜] X))
    (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0) :
    have hP₁_idem : IsIdempotentElem P₁ := Subtype.ext hP₁.isIdempotentElem.eq
    have hP₂_idem : IsIdempotentElem P₂ := Subtype.ext hP₂.isIdempotentElem.eq
    have hP₁0 : P₁ ≠ 0 := fun h ↦ hP₁.ne_zero (congrArg Subtype.val h)
    have hP₂0 : P₂ ≠ 0 := fun h ↦ hP₂.ne_zero (congrArg Subtype.val h)
    have hP₁1 : P₁ ≠ 1 := fun h ↦ hP₁.ne_one_of_two_le_rank hrank (congrArg Subtype.val h)
    have hP₂1 : P₂ ≠ 1 := fun h ↦ hP₂.ne_one_of_two_le_rank hrank (congrArg Subtype.val h)
    idempScalar h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1 =
      idempScalar h𝒜 hsurj hΦ hP₂_idem hP₂0 hP₂1 := by
  intro hP₁_idem hP₂_idem hP₁0 hP₂0 hP₁1 hP₂1
  by_cases hsum : P₁ + P₂ = 1
  · have hP₂_eq : P₂ = 1 - P₁ := by rw [← hsum, add_sub_cancel_left]
    subst hP₂_eq
    exact (idempScalar_one_sub h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1).symm
  · exact (ortho_sum_nontrivial_eq h𝒜 hsurj hΦ hP₁ hP₂ h12 h21 hsum).2.2.2.2.2.2

/-- **Step 4 (rank-two nilpotent vanishing)**: Every nontrivial idempotent `Q : 𝒜` whose range has
`Module.finrank` equal to `2` has `idempNil Q = 0`. -/
theorem step_4_rankTwo
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {Q : 𝒜} (hQ : IsIdempotentElem Q) (hQ0 : Q ≠ 0) (hQ1 : Q ≠ 1)
    (hfin2 : Module.finrank 𝕜 (LinearMap.range ((Q : X →L[𝕜] X) : X →ₗ[𝕜] X)) = 2) :
    idempNil h𝒜 hsurj hΦ hQ hQ0 hQ1 = 0 := by
  let R : Submodule 𝕜 X := LinearMap.range ((Q : X →L[𝕜] X) : X →ₗ[𝕜] X)
  have hpos : 0 < Module.finrank 𝕜 R := by
    change 0 < Module.finrank 𝕜 (LinearMap.range ((Q : X →L[𝕜] X) : X →ₗ[𝕜] X))
    rw [hfin2]; exact Nat.zero_lt_two
  have : FiniteDimensional 𝕜 R := Module.finite_of_finrank_pos hpos
  have hrank : 2 ≤ Module.rank 𝕜 X := by
    have hrR : Module.rank 𝕜 R = 2 := by
      rw [← Module.finrank_eq_rank 𝕜 R]
      exact_mod_cast hfin2
    exact hrR ▸ Submodule.rank_le R
  let b : Module.Basis (Fin 2) 𝕜 R := Module.finBasisOfFinrankEq 𝕜 R hfin2
  let w : Fin 2 → X := fun i ↦ (b i : X)
  have hw_li : LinearIndependent 𝕜 ((⊥ : Submodule 𝕜 X).mkQ ∘ w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcX : ∑ j : Fin 2, c j • (b j : X) = 0 := by
      have hm : (⊥ : Submodule 𝕜 X).mkQ (∑ j : Fin 2, c j • (b j : X)) = 0 := by
        rw [map_sum]
        simpa only [Function.comp_apply, map_smul, w] using hc
      exact (Submodule.Quotient.mk_eq_zero _).mp hm
    have hcR : ∑ j : Fin 2, c j • b j = 0 := by
      apply Subtype.ext
      simpa using hcX
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c hcR i
  obtain ⟨g, hbg, -⟩ :=
    SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero (⊥ : Submodule 𝕜 X) w hw_li
  have hQ_fix : ∀ v : R, (Q : X →L[𝕜] X) (v : X) = v := fun v ↦ by
    obtain ⟨y, hy⟩ := v.2
    have hqy := congrArg (fun T : X →L[𝕜] X ↦ T y) (congrArg Subtype.val hQ.eq)
    change (Q : X →L[𝕜] X) ((Q : X →L[𝕜] X) y) = (Q : X →L[𝕜] X) y at hqy
    change (Q : X →L[𝕜] X) y = v at hy
    rwa [hy] at hqy
  let f : Fin 2 → StrongDual 𝕜 X := fun i ↦ (g i).comp (Q : X →L[𝕜] X)
  have hfb : ∀ i j : Fin 2, f i (b j : X) = if i = j then 1 else 0 := fun i j ↦ by
    change g i ((Q : X →L[𝕜] X) (b j : X)) = if i = j then 1 else 0
    rw [hQ_fix (b j)]
    exact hbg i j
  have hfrepr : ∀ (v : R) (i : Fin 2), g i (v : X) = b.repr v i := fun v i ↦ by
    have hv : (v : X) = b.repr v 0 • (b 0 : X) + b.repr v 1 • (b 1 : X) := by
      have h := congrArg Subtype.val (b.sum_repr v)
      rw [Fin.sum_univ_two] at h
      exact h.symm
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hg0 : g i (b 0 : X) = if i = 0 then 1 else 0 := hbg i 0
    have hg1 : g i (b 1 : X) = if i = 1 then 1 else 0 := hbg i 1
    rw [hg0, hg1]
    fin_cases i <;> simp
  let P₀ : 𝒜 := ⟨(f 0).smulRight (b 0 : X), h𝒜.smulRight_mem (f 0) (b 0 : X)⟩
  let P₁ : 𝒜 := ⟨(f 1).smulRight (b 1 : X), h𝒜.smulRight_mem (f 1) (b 1 : X)⟩
  have hP₀_r1 : IsRankOneIdempotent (P₀ : X →L[𝕜] X) := ⟨f 0, (b 0 : X), by simp [hfb], rfl⟩
  have hP₁_r1 : IsRankOneIdempotent (P₁ : X →L[𝕜] X) := ⟨f 1, (b 1 : X), by simp [hfb], rfl⟩
  have h01 : P₀ * P₁ = 0 := by
    apply Subtype.ext; ext x
    simp [P₀, P₁, mul_apply_eq_comp, map_smul, hfb]
  have h10 : P₁ * P₀ = 0 := by
    apply Subtype.ext; ext x
    simp [P₀, P₁, mul_apply_eq_comp, map_smul, hfb]
  have hQ_sum : Q = P₀ + P₁ := by
    apply Subtype.ext; ext x
    let qx : R := ⟨(Q : X →L[𝕜] X) x, ⟨x, rfl⟩⟩
    have hrepr := congrArg Subtype.val (b.sum_repr qx)
    rw [Fin.sum_univ_two] at hrepr
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at hrepr
    change (qx : X) = ((P₀ : X →L[𝕜] X) + (P₁ : X →L[𝕜] X)) x
    rw [add_apply]
    change (qx : X) = (f 0 x) • (b 0 : X) + (f 1 x) • (b 1 : X)
    have hf0 : f 0 x = b.repr qx 0 := hfrepr qx 0
    have hf1 : f 1 x = b.repr qx 1 := hfrepr qx 1
    rw [hf0, hf1]
    exact hrepr.symm
  have hsum_ne_one : P₀ + P₁ ≠ 1 := hQ_sum ▸ hQ1
  obtain ⟨-, -, -, -, ht₀, ht₁, -⟩ :=
    ortho_sum_nontrivial_eq h𝒜 hsurj hΦ hP₀_r1 hP₁_r1 h01 h10 hsum_ne_one
  have hP₀_idem : IsIdempotentElem P₀ := Subtype.ext hP₀_r1.isIdempotentElem.eq
  have hP₁_idem : IsIdempotentElem P₁ := Subtype.ext hP₁_r1.isIdempotentElem.eq
  have hP₀0 : P₀ ≠ 0 := fun h ↦ hP₀_r1.ne_zero (congrArg Subtype.val h)
  have hP₁0 : P₁ ≠ 0 := fun h ↦ hP₁_r1.ne_zero (congrArg Subtype.val h)
  have hP₀1 : P₀ ≠ 1 := fun h ↦ hP₀_r1.ne_one_of_two_le_rank hrank (congrArg Subtype.val h)
  have hP₁1 : P₁ ≠ 1 := fun h ↦ hP₁_r1.ne_one_of_two_le_rank hrank (congrArg Subtype.val h)
  have hN₀ : idempNil h𝒜 hsurj hΦ hP₀_idem hP₀0 hP₀1 = 0 :=
    step_4_rankOne hrank h𝒜 hsurj hΦ hP₀_r1
  have hN₁ : idempNil h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1 = 0 :=
    step_4_rankOne hrank h𝒜 hsurj hΦ hP₁_r1
  let NQ := idempNil h𝒜 hsurj hΦ hQ hQ0 hQ1
  have hNQ_eq_sum : ∀ (hQ_i : IsIdempotentElem (P₀ + P₁)) (hQ_z : P₀ + P₁ ≠ 0)
      (hQ_o : P₀ + P₁ ≠ 1),
      NQ = idempNil h𝒜 hsurj hΦ hQ_i hQ_z hQ_o := by
    intro hQ_i hQ_z hQ_o
    have hPNQ : (P₀ + P₁) * NQ = NQ * (P₀ + P₁) :=
      hQ_sum ▸ idempNil_comm h𝒜 hsurj hΦ hQ hQ0 hQ1
    have hPhi_sum : Φ (P₀ + P₁) = idempScalar h𝒜 hsurj hΦ hQ hQ0 hQ1 • (P₀ + P₁) +
        algebraMap 𝕜 𝒜 (idempShift h𝒜 hsurj hΦ hQ hQ0 hQ1) + NQ := by
      simpa [← hQ_sum] using idemp_eq h𝒜 hsurj hΦ hQ hQ0 hQ1
    exact (idemp_eq_unique h𝒜 hsurj hΦ hQ_i hQ_z hQ_o hPNQ
      (idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hQ hQ0 hQ1) hPhi_sum).2.2
  have hQNQ_zero : Q * NQ = 0 := by
    rw [hQ_sum, add_mul, hNQ_eq_sum (hQ_sum ▸ hQ) (hQ_sum ▸ hQ0) hsum_ne_one, ht₀, ht₁, add_zero]
  let P₃ := 1 - Q
  have hP₃0 : P₃ ≠ 0 := sub_ne_zero.mpr hQ1.symm
  have hP₃_idem : IsIdempotentElem P₃ := hQ.one_sub
  have hP₃_NQ : P₃ * NQ = NQ := by simp only [P₃, sub_mul, one_mul, hQNQ_zero, sub_zero]
  obtain ⟨c, hc⟩ := step_1 h𝒜 hsurj hΦ P₀ P₁
  rw [← hQ_sum] at hc
  have hPhiQ := idemp_eq h𝒜 hsurj hΦ hQ hQ0 hQ1
  have hPhi0 := idemp_eq h𝒜 hsurj hΦ hP₀_idem hP₀0 hP₀1
  have hPhi1 := idemp_eq h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1
  rw [hN₀, add_zero] at hPhi0
  rw [hN₁, add_zero] at hPhi1
  have hEq : idempScalar h𝒜 hsurj hΦ hQ hQ0 hQ1 • Q +
      algebraMap 𝕜 𝒜 (idempShift h𝒜 hsurj hΦ hQ hQ0 hQ1) + NQ =
      (idempScalar h𝒜 hsurj hΦ hP₀_idem hP₀0 hP₀1 • P₀ +
        algebraMap 𝕜 𝒜 (idempShift h𝒜 hsurj hΦ hP₀_idem hP₀0 hP₀1)) +
      (idempScalar h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1 • P₁ +
        algebraMap 𝕜 𝒜 (idempShift h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1)) +
      algebraMap 𝕜 𝒜 c := by
    rw [← hPhiQ, ← hPhi0, ← hPhi1, hc]
  have hP₃_P₀ : P₃ * P₀ = 0 := by
    simp only [P₃, hQ_sum, sub_mul, one_mul, add_mul, hP₀_idem.eq, h10, add_zero, sub_self]
  have hP₃_P₁ : P₃ * P₁ = 0 := by
    simp only [P₃, hQ_sum, sub_mul, one_mul, add_mul, hP₁_idem.eq, h01, zero_add, sub_self]
  have hP₃Q : P₃ * Q = 0 := hQ.one_sub_mul_self
  have hmul3 := congrArg (fun T : 𝒜 ↦ P₃ * T) hEq
  simp only [mul_add, mul_smul_comm, Algebra.algebraMap_eq_smul_one, mul_one,
    hP₃Q, hP₃_NQ, hP₃_P₀, hP₃_P₁, smul_zero, zero_add] at hmul3
  let α : 𝕜 := idempShift h𝒜 hsurj hΦ hP₀_idem hP₀0 hP₀1 +
    idempShift h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1 + c -
    idempShift h𝒜 hsurj hΦ hQ hQ0 hQ1
  have hNQ_smul : NQ = α • P₃ := by
    calc NQ
      _ = (idempShift h𝒜 hsurj hΦ hQ hQ0 hQ1 • P₃ + NQ) -
            idempShift h𝒜 hsurj hΦ hQ hQ0 hQ1 • P₃ := by abel
      _ = (idempShift h𝒜 hsurj hΦ hP₀_idem hP₀0 hP₀1 • P₃ +
            idempShift h𝒜 hsurj hΦ hP₁_idem hP₁0 hP₁1 • P₃ + c • P₃) -
            idempShift h𝒜 hsurj hΦ hQ hQ0 hQ1 • P₃ := by rw [hmul3]
      _ = α • P₃ := by dsimp only [α]; module
  have hNQ_sq : NQ ^ 2 = 0 :=
    mem_squareZeroSet_iff.mp (idempNil_mem_squareZeroSet h𝒜 hsurj hΦ hQ hQ0 hQ1)
  rw [hNQ_smul, sq, smul_mul_assoc, mul_smul_comm, hP₃_idem.eq, smul_smul, ← sq] at hNQ_sq
  have hα0 : α = 0 := by
    by_contra hα_ne
    have h2ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_ne
    have hz := congrArg (fun T : 𝒜 ↦ (α ^ 2)⁻¹ • T) hNQ_sq
    rw [inv_smul_smul₀ h2ne, smul_zero] at hz
    exact hP₃0 hz
  change NQ = 0
  rw [hNQ_smul, hα0, zero_smul]

/-- **Step 4 (rank-`≤ 2` nilpotent vanishing)**: Every nontrivial finite-rank idempotent `Q : 𝒜`
on a space of rank at least `2` with `Module.finrank 𝕜 (range Q) ≤ 2` satisfies
`idempNil Q = 0`. -/
theorem step_4_rankLeTwo
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (hrank : 2 ≤ Module.rank 𝕜 X)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {Q : 𝒜} (hQ : IsIdempotentElem Q) (hQ0 : Q ≠ 0) (hQ1 : Q ≠ 1)
    (hfin : ((Q : X →L[𝕜] X) : X →ₗ[𝕜] X).HasFiniteRange)
    (hle : Module.finrank 𝕜 (LinearMap.range ((Q : X →L[𝕜] X) : X →ₗ[𝕜] X)) ≤ 2) :
    idempNil h𝒜 hsurj hΦ hQ hQ0 hQ1 = 0 := by
  let R := LinearMap.range ((Q : X →L[𝕜] X) : X →ₗ[𝕜] X)
  have : FiniteDimensional 𝕜 R := .of_fg hfin
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp (show (Q : X →L[𝕜] X) ≠ 0 from fun h ↦ hQ0 (Subtype.ext h))
  have : Nontrivial R := ⟨⟨⟨(Q : X →L[𝕜] X) x, ⟨x, rfl⟩⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  have hpos : 1 ≤ Module.finrank 𝕜 R := Module.finrank_pos
  have hle' : Module.finrank 𝕜 R ≤ 2 := hle
  have hcases : Module.finrank 𝕜 R = 1 ∨ Module.finrank 𝕜 R = 2 := by omega
  rcases hcases with h1 | h2
  · have hQr1 : IsRankOneIdempotent (Q : X →L[𝕜] X) :=
      (isRankOneIdempotent_iff_isIdempotentElem_finrank_eq_one (Q : X →L[𝕜] X)).mpr
        ⟨Subtype.ext_iff.mp hQ.eq, h1⟩
    exact step_4_rankOne hrank h𝒜 hsurj hΦ hQr1
  · exact step_4_rankTwo h𝒜 hsurj hΦ hQ hQ0 hQ1 h2

end StepFour

end Papers.arxiv_1601_06336

end
