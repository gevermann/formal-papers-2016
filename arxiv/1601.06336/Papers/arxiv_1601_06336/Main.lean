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

public import Papers.arxiv_1601_06336.DimGeThree
public import Papers.arxiv_1601_06336.DimTwo

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Main Theorem and Non-Vacuity Witnesses (Theorem 1.1)

This module proves Theorem 1.1 of Meiyun Liu and Jinchuan Hou, *"Strong $3$-Commutativity
Preserving Maps on Standard Operator Algebras"* (`arXiv:1601.06336v1`), together with concrete
intended-domain non-vacuity witnesses:

1. **Main theorem (`theorem_1_1`, `theorem_1_1_general`)**:
   Let `X` be a real or complex Banach space (`[RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
   [CompleteSpace X]`) of dimension `2 ≤ Module.rank 𝕜 X`, let `𝒜` be a standard operator algebra
   in `X →L[𝕜] X`, and let `Φ : 𝒜 → 𝒜` be surjective. Then `Φ` is strong `3`-commutativity
   preserving if and only if there exist a scalar `lam : 𝕜` with `lam ^ 4 = 1` and a functional
   `h : 𝒜 → 𝕜` such that `Φ A = lam • A + algebraMap 𝕜 𝒜 (h A)` for all `A : 𝒜`. The general
   form `theorem_1_1_general` proves the same equivalence without `[CompleteSpace X]` over any
   topological field `𝕜` of characteristic zero with `SeparatingDual 𝕜 X`.
2. **Intended-domain non-vacuity witnesses (`witness_l2NatComplex_properSubalgebra`,
   `witness_fin2_real`)**:
   - `witness_l2NatComplex_properSubalgebra` verifies all hypotheses of `theorem_1_1` jointly on
     the infinite-dimensional complex Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`, the proper standard
     operator subalgebra `ℂ·1 + F(ℓ²)` from
     `ContinuousLinearMap.l2NatComplex_properSubalgebra_witness`, and the surjective preserver
     `T ↦ Complex.I • T + algebraMap ℂ S (h T)`.
   - `witness_fin2_real` verifies all hypotheses of `theorem_1_1` jointly on the `2`-dimensional
     real Banach space `Fin 2 → ℝ`, the full algebra `⊤`, and the surjective preserver
     `T ↦ (-T) + algebraMap ℝ ⊤ (h T)`.

## Main declarations

* `Papers.arxiv_1601_06336.theorem_1_1_general`,
  `Papers.arxiv_1601_06336.theorem_1_1`.
* `Papers.arxiv_1601_06336.witness_l2NatComplex_properSubalgebra`,
  `Papers.arxiv_1601_06336.witness_fin2_real`.

## Source correspondence

* `main.tex` (`arXiv:1601.06336v1`):
  * Theorem 1.1 (`main.tex:126-133`, proof `main.tex:237-241, 675-676, 853`) — `theorem_1_1`,
    `theorem_1_1_general`.

## Formalization notes

* `main.tex:650-652` (`arXiv:1601.06336v1`) in the Step 5 proof of Theorem 1.1; see
  `Papers/arxiv_1601_06336/DimGeThree.lean` (`not_single_orthogonal_rankOneIdempotent_fin3`,
  `exists_rankOneIdempotent_chain_of_three_le_rank`) and `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1601_06336

section MainTheorem

/-- **Theorem 1.1 (generalized topological-field form)**: Let `X` be a topological `𝕜`-vector
space with separating dual and `2 ≤ Module.rank 𝕜 X` over a topological field `𝕜` of
characteristic zero, let `𝒜` be a standard operator algebra in `X →L[𝕜] X`, and let
`Φ : 𝒜 → 𝒜` be surjective. Then `Φ` is strong `3`-commutativity preserving if and only if there
exist a scalar `lam : 𝕜` with `lam ^ 4 = 1` and a functional `h : 𝒜 → 𝕜` such that
`Φ A = lam • A + algebraMap 𝕜 𝒜 (h A)` for all `A : 𝒜`. -/
theorem theorem_1_1_general
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (hrank : 2 ≤ Module.rank 𝕜 X)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ) :
    IsStrongThreeCommutativityPreserving Φ ↔
      ∃ (lam : 𝕜) (h : 𝒜 → 𝕜), lam ^ 4 = 1 ∧
        ∀ A : 𝒜, Φ A = lam • A + algebraMap 𝕜 𝒜 (h A) := by
  refine ⟨fun hΦ ↦ ?_, ?_⟩
  · by_cases h3 : 3 ≤ Module.rank 𝕜 X
    · exact step_5 h3 h𝒜 hsurj hΦ
    · have hlt3 : Module.rank 𝕜 X < 3 := lt_of_not_ge h3
      rcases lt_or_eq_of_le hrank with h2lt | h2eq
      · have hfin2 : ∃ n : ℕ, Module.rank 𝕜 X = n :=
          Cardinal.lt_aleph0.mp (lt_of_lt_of_le hlt3 (Cardinal.ofNat_lt_aleph0 (n := 3)).le)
        obtain ⟨n, hn⟩ := hfin2
        rw [hn] at h2lt hlt3
        have hn2 : (2 : ℕ) < n := by exact_mod_cast h2lt
        have hn3 : n < 3 := by exact_mod_cast hlt3
        omega
      · exact step_6 h2eq.symm h𝒜 hsurj hΦ
  · rintro ⟨lam, h, hlam4, hPhi⟩
    exact isStrongThreeCommutativityPreserving_of_smul_add_algebraMap hlam4 hPhi

/-- **Theorem 1.1**: Let `X` be a real or complex Banach space with `2 ≤ Module.rank 𝕜 X`, let
`𝒜` be a standard operator algebra in `X →L[𝕜] X`, and let `Φ : 𝒜 → 𝒜` be surjective. Then `Φ`
is strong `3`-commutativity preserving if and only if there exist a scalar `lam : 𝕜` with
`lam ^ 4 = 1` and a functional `h : 𝒜 → 𝕜` such that
`Φ A = lam • A + algebraMap 𝕜 𝒜 (h A)` for all `A : 𝒜`. -/
theorem theorem_1_1
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hrank : 2 ≤ Module.rank 𝕜 X)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ) :
    IsStrongThreeCommutativityPreserving Φ ↔
      ∃ (lam : 𝕜) (h : 𝒜 → 𝕜), lam ^ 4 = 1 ∧
        ∀ A : 𝒜, Φ A = lam • A + algebraMap 𝕜 𝒜 (h A) := by
  let _ : CompleteSpace X := inferInstance
  exact theorem_1_1_general hrank h𝒜 hsurj

end MainTheorem

section Witnesses

/-- Infinite-dimensional proper-subalgebra non-vacuity witness for `theorem_1_1`: on the complex
Banach space `ℓ²(ℕ, ℂ)` with proper standard operator subalgebra `ℂ·1 + F(ℓ²)`, there exist a
standard operator algebra `S ≠ ⊤` and a surjective nonlinear strong `3`-commutativity preserving
map `Φ : S → S` (using `Complex.I • T + h(T) • 1`). -/
theorem witness_l2NatComplex_properSubalgebra :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (S : Subalgebra ℂ (H →L[ℂ] H)) (Φ : S → S),
      S ≠ ⊤ ∧
      2 ≤ Module.rank ℂ H ∧
      IsStandardOperatorAlgebra S ∧
      Function.Surjective Φ ∧
      IsStrongThreeCommutativityPreserving Φ ∧
      (∃ (lam : ℂ) (h : S → ℂ), lam ^ 4 = 1 ∧
        ∀ A : S, Φ A = lam • A + algebraMap ℂ S (h A)) := by
  intro H
  obtain ⟨S, hSne, hSincl, -, -, -⟩ := ContinuousLinearMap.l2NatComplex_properSubalgebra_witness
  have hS : IsStandardOperatorAlgebra S := hSincl
  have hnotfin : ¬ FiniteDimensional ℂ H := lp.not_finiteDimensional_l2_nat_complex
  have hrank : 2 ≤ Module.rank ℂ H := by
    by_contra hlt
    have hlt' : Module.rank ℂ H < 2 := lt_of_not_ge hlt
    have halt : Module.rank ℂ H < Cardinal.aleph0 :=
      lt_of_lt_of_le hlt' (Cardinal.ofNat_lt_aleph0 (n := 2)).le
    have hfin : Module.Finite ℂ H := Module.rank_lt_aleph0_iff.mp halt
    exact hnotfin hfin
  classical
  let e : S := algebraMap ℂ S (-Complex.I)
  have he_ne0 : e ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : S ↦ Complex.I • T) h0
    simp only [e, Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul, smul_zero] at h1
    have h1x := congrArg (fun T : S ↦ (T : H →L[ℂ] H) (lp.single 2 0 (1 : ℂ)) 0) h1
    simp [lp.single_apply] at h1x
  have hIe : Complex.I • e = (1 : S) := by
    simp [e, Algebra.algebraMap_eq_smul_one, smul_smul]
  let h : S → ℂ := fun A ↦ if A = 0 then 1 else if A = e then -1 else 0
  let Φ : S → S := fun A ↦ Complex.I • A + algebraMap ℂ S (h A)
  have hlam4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hΦ_pres : IsStrongThreeCommutativityPreserving Φ :=
    isStrongThreeCommutativityPreserving_of_smul_add_algebraMap hlam4 (fun _ ↦ rfl)
  have hsurj : Function.Surjective Φ := by
    intro B
    by_cases hB1 : B = 1
    · refine ⟨0, ?_⟩
      have hif0 : h 0 = 1 := by simp only [h, ↓reduceIte]
      simp only [Φ, hif0, smul_zero, RingHom.map_one, zero_add, hB1]
    · by_cases hB0 : B = 0
      · refine ⟨e, ?_⟩
        have hif : h e = -1 := by simp only [h, he_ne0, ↓reduceIte]
        dsimp only [Φ]
        rw [hif, RingHom.map_neg, RingHom.map_one, hIe, add_neg_cancel, hB0]
      · refine ⟨(-Complex.I) • B, ?_⟩
        have hA0 : (-Complex.I) • B ≠ 0 := by
          intro h0
          apply hB0
          have hz := congrArg (fun T : S ↦ Complex.I • T) h0
          simpa [smul_smul] using hz
        have hAe : (-Complex.I) • B ≠ e := by
          intro he
          apply hB1
          have hz := congrArg (fun T : S ↦ Complex.I • T) he
          simpa [smul_smul, hIe] using hz
        have hif : h ((-Complex.I) • B) = 0 := by simp only [h, hA0, hAe, ↓reduceIte]
        simp only [Φ, hif, RingHom.map_zero, add_zero, smul_smul]
        simp
  exact ⟨S, Φ, hSne, hrank, hS, hsurj, hΦ_pres, Complex.I, h, hlam4, fun _ ↦ rfl⟩

/-- Two-dimensional real Banach space non-vacuity witness for `theorem_1_1` on `Fin 2 → ℝ` and
`⊤`, exhibiting an explicit surjective strong `3`-commutativity preserving map
`Φ T = -T + h(T) • 1`. -/
theorem witness_fin2_real :
    ∃ Φ : (⊤ : Subalgebra ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) →
        (⊤ : Subalgebra ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))),
      CompleteSpace (Fin 2 → ℝ) ∧
      Module.rank ℝ (Fin 2 → ℝ) = 2 ∧
      IsStandardOperatorAlgebra (⊤ : Subalgebra ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) ∧
      Function.Surjective Φ ∧
      IsStrongThreeCommutativityPreserving Φ ∧
      (∃ (lam : ℝ) (h : (⊤ : Subalgebra ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) → ℝ),
        lam ^ 4 = 1 ∧ ∀ A, Φ A = lam • A + algebraMap ℝ _ (h A)) := by
  let 𝒜 : Subalgebra ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := ⊤
  classical
  let h : 𝒜 → ℝ := fun A ↦ if A = 0 then 1 else if A = (-1 : 𝒜) then -1 else 0
  let Φ : 𝒜 → 𝒜 := fun A ↦ (-1 : ℝ) • A + algebraMap ℝ 𝒜 (h A)
  have h1ne0 : (1 : 𝒜) ≠ 0 := by
    intro h0
    have hev :=
      congrArg (fun T : 𝒜 ↦ (T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (fun _ ↦ (1 : ℝ)) 0) h0
    simp at hev
  have hneg1ne0 : (-1 : 𝒜) ≠ 0 := neg_ne_zero.mpr h1ne0
  have hlam4 : (-1 : ℝ) ^ 4 = 1 := by norm_num
  have hΦ_pres : IsStrongThreeCommutativityPreserving Φ :=
    isStrongThreeCommutativityPreserving_of_smul_add_algebraMap hlam4 (fun _ ↦ rfl)
  have hsurj : Function.Surjective Φ := by
    intro B
    by_cases hB1 : B = 1
    · refine ⟨0, ?_⟩
      simp [Φ, h, hB1]
    · by_cases hB0 : B = 0
      · refine ⟨(-1 : 𝒜), ?_⟩
        have hif : h (-1 : 𝒜) = -1 := by simp [h, hneg1ne0]
        simp only [Φ, hif, neg_smul, one_smul, neg_neg, map_neg, map_one, add_neg_cancel, hB0]
      · refine ⟨-B, ?_⟩
        have hA0 : -B ≠ 0 := neg_ne_zero.mpr hB0
        have hA1 : -B ≠ (-1 : 𝒜) := fun h1 ↦ hB1 (neg_inj.mp h1)
        have hif : h (-B) = 0 := by simp [h, hA0, hA1]
        simp [Φ, hif]
  refine ⟨Φ, inferInstance, ?_, isStandardOperatorAlgebra_top, hsurj, hΦ_pres, -1, h, hlam4,
    fun _ ↦ rfl⟩
  simp

end Witnesses

end Papers.arxiv_1601_06336

end
