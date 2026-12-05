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

public import Papers.arxiv_1601_06336.Idempotents

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Case `dim X ≥ 3` and Scalar-Identity Rigidity (Step 5)

This module proves Step 5 of Meiyun Liu and Jinchuan Hou, *"Strong $3$-Commutativity Preserving
Maps on Standard Operator Algebras"* (`arXiv:1601.06336v1`), together with a finite-dimensional
counterexample and two-step repair for the orthogonal rank-one chain argument used in Step 5:

1. **Counterexample to single intermediate orthogonal rank-one idempotent
   (`not_single_orthogonal_rankOneIdempotent_fin3`)**:
   On the `3`-dimensional real Banach space `Fin 3 → ℝ` and the full operator algebra `⊤`, there
   exist rank-one idempotents `P` and `Q` admitting no single rank-one idempotent `R` orthogonal
   to both `P` and `Q` on both sides.
2. **Two-step orthogonal rank-one idempotent chain
   (`exists_rankOneIdempotent_chain_of_three_le_rank`)**:
   Whenever `3 ≤ Module.rank 𝕜 X`, any two rank-one idempotents `P, Q : 𝒜` are linked by
   rank-one idempotents `R₁, R₂ : 𝒜` satisfying `P ⊥ R₁ ⊥ R₂ ⊥ Q`.
3. **Global equality of rank-one idempotent scalars (`idempScalar_eq_of_three_le_rank`)**:
   Whenever `3 ≤ Module.rank 𝕜 X`, `idempScalar P = idempScalar Q` for all rank-one idempotents
   `P, Q : 𝒜`.
4. **Step 5 (`step_5`)**:
   When `3 ≤ Module.rank 𝕜 X`, every surjective strong `3`-commutativity preserver `Φ : 𝒜 → 𝒜`
   satisfies `Φ A = lam • A + algebraMap 𝕜 𝒜 (h A)` with `lam ^ 4 = 1`.

## Main declarations

* `Papers.arxiv_1601_06336.not_single_orthogonal_rankOneIdempotent_fin3`.
* `Papers.arxiv_1601_06336.exists_rankOneIdempotent_chain_of_three_le_rank`.
* `Papers.arxiv_1601_06336.idempScalar_eq_of_three_le_rank`.
* `Papers.arxiv_1601_06336.step_5`.

## Source correspondence

* `main.tex` (`arXiv:1601.06336v1`):
  * Step 5 (`main.tex:641-676`) — `exists_rankOneIdempotent_chain_of_three_le_rank`,
    `idempScalar_eq_of_three_le_rank`, `step_5`.

## Formalization notes

* `main.tex:650-652` (`arXiv:1601.06336v1`): The proof of Step 5 asserts that when
  `\dim X \ge 3`, any two rank-one idempotents `P, Q \in \mathcal{A}` admit a single rank-one
  idempotent `R \in \mathcal{A}` satisfying `PR = RP = QR = RQ = 0`. This claim is false even on
  the `3`-dimensional real Banach space `Fin 3 → ℝ` (formalized in
  `not_single_orthogonal_rankOneIdempotent_fin3`): when `\ker P \cap \ker Q` is contained in the
  sum of the ranges of `P` and `Q`, any `R` with `PR = QR = 0` and `RP = RQ = 0` has range
  contained in its kernel and cannot be a nonzero idempotent. The desired scalar equality
  `idempScalar P = idempScalar Q` remains valid and is repaired by
  `exists_rankOneIdempotent_chain_of_three_le_rank`, which constructs a two-step orthogonal chain
  `P ⊥ R₁ ⊥ R₂ ⊥ Q` of rank-one idempotents whenever `3 ≤ Module.rank 𝕜 X` and deduces
  `λ_P = λ_{R₁} = λ_{R₂} = λ_Q` via three applications of `step_4_ortho`. See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1601_06336

section DimGeThree

/-! ### 1. Finite-dimensional counterexample to a single orthogonal intermediate idempotent -/

/-- On the `3`-dimensional real Banach space `Fin 3 → ℝ` with standard operator algebra `⊤`, there
exist explicit rank-one idempotents `P` and `Q` admitting no single rank-one idempotent `R`
satisfying `P * R = 0`, `R * P = 0`, `Q * R = 0`, and `R * Q = 0`. -/
theorem not_single_orthogonal_rankOneIdempotent_fin3 :
    CompleteSpace (Fin 3 → ℝ) ∧
    Module.rank ℝ (Fin 3 → ℝ) = 3 ∧
    IsStandardOperatorAlgebra (⊤ : Subalgebra ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) ∧
    ∃ P Q : (⊤ : Subalgebra ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))),
      IsRankOneIdempotent (P : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) ∧
      IsRankOneIdempotent (Q : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) ∧
      ¬ ∃ R : (⊤ : Subalgebra ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))),
        IsRankOneIdempotent (R : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) ∧
        P * R = 0 ∧ R * P = 0 ∧ Q * R = 0 ∧ R * Q = 0 := by
  let 𝒜 : Subalgebra ℝ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := ⊤
  refine ⟨inferInstance, ?_, isStandardOperatorAlgebra_top, ?_⟩
  · simp
  · let e₀ : Fin 3 → ℝ := ![1, 0, 0]
    let e₁ : Fin 3 → ℝ := ![0, 1, 0]
    let fP : StrongDual ℝ (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    let fQ : StrongDual ℝ (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
      (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    have hfPe₀ : fP e₀ = 1 := by
      simp [fP, e₀]
    have hfQe₁ : fQ e₁ = 1 := by
      simp [fQ, e₁]
    let P : 𝒜 := ⟨fP.smulRight e₀, trivial⟩
    let Q : 𝒜 := ⟨fQ.smulRight e₁, trivial⟩
    refine ⟨P, Q, ⟨fP, e₀, hfPe₀, rfl⟩, ⟨fQ, e₁, hfQe₁, rfl⟩, ?_⟩
    rintro ⟨R, ⟨g, w, hgw, hR⟩, hPR, hRP, hQR, hRQ⟩
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, map_zero] at hgw
      exact zero_ne_one hgw
    have hfPw : fP w = 0 := by
      have hev := congrArg (fun T : 𝒜 ↦ (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) w 0) hPR
      simp only [P, Subalgebra.coe_mul, mul_apply_eq_comp, hR,
        ContinuousLinearMap.smulRight_apply, hgw, one_smul, ZeroMemClass.coe_zero,
        zero_apply, Pi.zero_apply] at hev
      simpa [e₀] using hev
    have hfQw : fQ w = 0 := by
      have hev := congrArg (fun T : 𝒜 ↦ (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) w 1) hQR
      simp only [Q, Subalgebra.coe_mul, mul_apply_eq_comp, hR,
        ContinuousLinearMap.smulRight_apply, hgw, one_smul, ZeroMemClass.coe_zero,
        zero_apply, Pi.zero_apply] at hev
      simpa [e₁] using hev
    have hfPw_eq : w 0 + w 1 + w 2 = 0 := by
      simpa [fP] using hfPw
    have hfQw_eq : w 0 + w 1 + 2 * w 2 = 0 := by
      simpa [fQ, smul_eq_mul] using hfQw
    have hw2 : w 2 = 0 := by linarith
    have hge₀ : g e₀ = 0 := by
      have hev := congrArg (fun T : 𝒜 ↦ (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) e₀) hRP
      simp only [P, Subalgebra.coe_mul, mul_apply_eq_comp, hR,
        ContinuousLinearMap.smulRight_apply, hfPe₀, one_smul, ZeroMemClass.coe_zero,
        zero_apply] at hev
      exact (smul_eq_zero.mp hev).resolve_right hw_ne
    have hge₁ : g e₁ = 0 := by
      have hev := congrArg (fun T : 𝒜 ↦ (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) e₁) hRQ
      simp only [Q, Subalgebra.coe_mul, mul_apply_eq_comp, hR,
        ContinuousLinearMap.smulRight_apply, hfQe₁, one_smul, ZeroMemClass.coe_zero,
        zero_apply] at hev
      exact (smul_eq_zero.mp hev).resolve_right hw_ne
    have hw_comb : w = w 0 • e₀ + w 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁, hw2]
    have hgw_zero : g w = 0 := by
      rw [hw_comb, map_add, map_smul, map_smul, hge₀, hge₁]
      simp
    rw [hgw_zero] at hgw
    exact zero_ne_one hgw

/-! ### 2. Two-step orthogonal rank-one idempotent chain for `rank X ≥ 3` -/

private lemma exists_ne_zero_ker_pair.{u, v}
    {𝕜 : Type u} {X : Type v} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    (hrank : 3 ≤ Module.rank 𝕜 X) (f g : StrongDual 𝕜 X) :
    ∃ u : X, u ≠ 0 ∧ f u = 0 ∧ g u = 0 := by
  let L : X →ₗ[𝕜] 𝕜 × 𝕜 :=
    { toFun := fun x ↦ (f x, g x)
      map_add' := fun x y ↦ by simp [Prod.mk_add_mk]
      map_smul' := fun c x ↦ by simp [Prod.smul_mk] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hnull := LinearMap.lift_rank_range_add_rank_ker L
    rw [hbot, rank_bot, Cardinal.lift_zero, add_zero] at hnull
    have hrng_le : Module.rank 𝕜 (LinearMap.range L) ≤ 2 := by
      have h1 : Module.rank 𝕜 (LinearMap.range L) ≤ Module.rank 𝕜 (𝕜 × 𝕜) :=
        Submodule.rank_le (LinearMap.range L)
      have h2 : Module.rank 𝕜 (𝕜 × 𝕜) = 2 := by
        rw [rank_prod', Module.rank_self]
        norm_num
      exact h1.trans_eq h2
    have hle : Cardinal.lift.{u, v} (Module.rank 𝕜 X) ≤ 2 := by
      rw [← hnull]
      exact (Cardinal.lift_le.{v, u}.mpr hrng_le).trans_eq (Cardinal.lift_ofNat (n := 2))
    have hge : (3 : Cardinal.{max u v}) ≤ Cardinal.lift.{u, v} (Module.rank 𝕜 X) :=
      (Cardinal.lift_ofNat (n := 3)).symm.trans_le (Cardinal.lift_le.{u, v}.mpr hrank)
    have hcontr : (3 : Cardinal.{max u v}) ≤ 2 := hge.trans hle
    norm_num at hcontr
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker, Prod.ext_iff] at hu_mem
  exact ⟨u, hu_ne, hu_mem.1, hu_mem.2⟩

private lemma exists_not_mem_of_rank_lt
    {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (U : Submodule 𝕜 X) (hlt : Module.rank 𝕜 U < Module.rank 𝕜 X) :
    ∃ z : X, z ∉ U := by
  by_contra! h
  have htop : U = ⊤ := eq_top_iff.mpr fun x _ ↦ h x
  rw [htop, rank_top] at hlt
  exact (lt_irrefl _) hlt

private lemma exists_dual_eq_one_eq_zero_of_not_mem
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [SeparatingDual 𝕜 X]
    (U : Submodule 𝕜 X) [FiniteDimensional 𝕜 U] {v : X} (hv : v ∉ U) :
    ∃ g : StrongDual 𝕜 X, g v = 1 ∧ ∀ u ∈ U, g u = 0 := by
  let w : Fin 1 → X := fun _ ↦ v
  have hw_ne : U.mkQ v ≠ 0 := (Submodule.Quotient.mk_eq_zero U).not.mpr hv
  have hw : LinearIndependent 𝕜 (U.mkQ ∘ w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rw [Fin.sum_univ_one] at hc
    exact (smul_eq_zero.mp hc).resolve_right hw_ne
  obtain ⟨g, hbg, hvan⟩ := SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero U w hw
  have hg0 : g 0 v = 1 := by
    have h0 := hbg 0 0
    simp only [w, ↓reduceIte] at h0
    exact h0
  exact ⟨g 0, hg0, hvan 0⟩

private lemma smulRight_mul_smulRight_eq_zero
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)}
    {P Q : 𝒜} {f₁ f₂ : StrongDual 𝕜 X} {x₁ x₂ : X}
    (hP : (P : X →L[𝕜] X) = f₁.smulRight x₁)
    (hQ : (Q : X →L[𝕜] X) = f₂.smulRight x₂)
    (hf : f₁ x₂ = 0) : P * Q = 0 := by
  apply Subtype.ext
  ext z
  simp [Subalgebra.coe_mul, mul_apply_eq_comp, hP, hQ, map_smul, hf]

/-- On a space `X` of rank at least `3`, any two rank-one idempotents `P, Q : 𝒜` are connected by
a two-step orthogonal chain `P ⊥ R₁ ⊥ R₂ ⊥ Q` of rank-one idempotents in `𝒜`. -/
theorem exists_rankOneIdempotent_chain_of_three_le_rank
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (hrank : 3 ≤ Module.rank 𝕜 X)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {P Q : 𝒜}
    (hP : IsRankOneIdempotent (P : X →L[𝕜] X))
    (hQ : IsRankOneIdempotent (Q : X →L[𝕜] X)) :
    ∃ R₁ R₂ : 𝒜,
      IsRankOneIdempotent (R₁ : X →L[𝕜] X) ∧
      IsRankOneIdempotent (R₂ : X →L[𝕜] X) ∧
      P * R₁ = 0 ∧ R₁ * P = 0 ∧
      R₁ * R₂ = 0 ∧ R₂ * R₁ = 0 ∧
      R₂ * Q = 0 ∧ Q * R₂ = 0 := by
  obtain ⟨fP, xP, hfP, hP_eq⟩ := hP
  obtain ⟨fQ, xQ, hfQ, hQ_eq⟩ := hQ
  obtain ⟨u, hu_ne, hfPu, hfQu⟩ := exists_ne_zero_ker_pair hrank fP fQ
  by_cases hu : u ∈ Submodule.span 𝕜 ({xP, xQ} : Set X)
  · let U₀ : Submodule 𝕜 X := Submodule.span 𝕜 ({xP, xQ} : Set X)
    have : FiniteDimensional 𝕜 U₀ := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    have hr0 : Module.rank 𝕜 U₀ ≤ 2 := by
      refine (rank_span_le ({xP, xQ} : Set X)).trans ?_
      refine Cardinal.mk_insert_le.trans ?_
      simp
      norm_num
    have hlt0 : Module.rank 𝕜 U₀ < Module.rank 𝕜 X :=
      lt_of_le_of_lt hr0 (lt_of_lt_of_le (by norm_num) hrank)
    obtain ⟨z, hz⟩ := exists_not_mem_of_rank_lt U₀ hlt0
    let y₁ : X := z - fP z • xP
    have hy₁_not0 : y₁ ∉ U₀ := by
      intro hy₁
      apply hz
      have hxP_mem : fP z • xP ∈ U₀ := U₀.smul_mem _ (Submodule.subset_span (by simp))
      simpa [y₁] using U₀.add_mem hy₁ hxP_mem
    have hfPy₁ : fP y₁ = 0 := by
      simp [y₁, map_sub, map_smul, smul_eq_mul, hfP]
    let U₁ : Submodule 𝕜 X := Submodule.span 𝕜 ({xP, u} : Set X)
    have : FiniteDimensional 𝕜 U₁ := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    have hU₁_le : U₁ ≤ U₀ := Submodule.span_le.mpr (by
      rintro v (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact hu)
    have hy₁_not1 : y₁ ∉ U₁ := fun h ↦ hy₁_not0 (hU₁_le h)
    obtain ⟨g₁, hg₁y₁, hg₁U₁⟩ := exists_dual_eq_one_eq_zero_of_not_mem U₁ hy₁_not1
    have hg₁xP : g₁ xP = 0 := hg₁U₁ xP (Submodule.subset_span (by simp))
    have hg₁u : g₁ u = 0 := hg₁U₁ u (Submodule.subset_span (by simp))
    let R₁ : 𝒜 := ⟨g₁.smulRight y₁, h𝒜.smulRight_mem g₁ y₁⟩
    have hu_not2 : u ∉ Submodule.span 𝕜 ({y₁, xQ} : Set X) := by
      intro hmem
      obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hmem
      have hc : c = 0 := by
        by_contra hc_ne
        apply hy₁_not0
        have hy_eq : y₁ = c⁻¹ • (u - d • xQ) := by
          rw [← hcd, add_sub_cancel_right, inv_smul_smul₀ hc_ne]
        rw [hy_eq]
        exact U₀.smul_mem _ (U₀.sub_mem hu (U₀.smul_mem _ (Submodule.subset_span (by simp))))
      have hd : d = 0 := by
        have h2 := congrArg fQ hcd
        rw [hc, zero_smul, zero_add, map_smul, smul_eq_mul, hfQ, mul_one, hfQu] at h2
        exact h2
      apply hu_ne
      rw [← hcd, hc, hd, zero_smul, zero_smul, add_zero]
    let U₂ : Submodule 𝕜 X := Submodule.span 𝕜 ({y₁, xQ} : Set X)
    have : FiniteDimensional 𝕜 U₂ := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    obtain ⟨g₂, hg₂u, hg₂U₂⟩ := exists_dual_eq_one_eq_zero_of_not_mem U₂ hu_not2
    have hg₂y₁ : g₂ y₁ = 0 := hg₂U₂ y₁ (Submodule.subset_span (by simp))
    have hg₂xQ : g₂ xQ = 0 := hg₂U₂ xQ (Submodule.subset_span (by simp))
    let R₂ : 𝒜 := ⟨g₂.smulRight u, h𝒜.smulRight_mem g₂ u⟩
    refine ⟨R₁, R₂, ⟨g₁, y₁, hg₁y₁, rfl⟩, ⟨g₂, u, hg₂u, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact smulRight_mul_smulRight_eq_zero hP_eq rfl hfPy₁
    · exact smulRight_mul_smulRight_eq_zero rfl hP_eq hg₁xP
    · exact smulRight_mul_smulRight_eq_zero rfl rfl hg₁u
    · exact smulRight_mul_smulRight_eq_zero rfl rfl hg₂y₁
    · exact smulRight_mul_smulRight_eq_zero rfl hQ_eq hg₂xQ
    · exact smulRight_mul_smulRight_eq_zero hQ_eq rfl hfQu
  · let U₂ : Submodule 𝕜 X := Submodule.span 𝕜 ({xP, xQ} : Set X)
    have : FiniteDimensional 𝕜 U₂ := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    obtain ⟨g₂, hg₂u, hg₂U₂⟩ := exists_dual_eq_one_eq_zero_of_not_mem U₂ hu
    have hg₂xP : g₂ xP = 0 := hg₂U₂ xP (Submodule.subset_span (by simp))
    have hg₂xQ : g₂ xQ = 0 := hg₂U₂ xQ (Submodule.subset_span (by simp))
    let R₂ : 𝒜 := ⟨g₂.smulRight u, h𝒜.smulRight_mem g₂ u⟩
    obtain ⟨w, hw_ne, hfPw, hg₂w⟩ := exists_ne_zero_ker_pair hrank fP g₂
    have hw_not1 : w ∉ Submodule.span 𝕜 ({xP, u} : Set X) := by
      intro hmem
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
      have ha : a = 0 := by
        have h1 := congrArg fP hab
        simp only [map_add, map_smul, smul_eq_mul, hfP, hfPu, mul_one, mul_zero, add_zero,
          hfPw] at h1
        exact h1
      have hb : b = 0 := by
        have h2 := congrArg g₂ hab
        simp only [map_add, map_smul, smul_eq_mul, hg₂xP, hg₂u, mul_zero, mul_one, zero_add,
          hg₂w] at h2
        exact h2
      apply hw_ne
      rw [← hab, ha, hb, zero_smul, zero_smul, add_zero]
    let U₁ : Submodule 𝕜 X := Submodule.span 𝕜 ({xP, u} : Set X)
    have : FiniteDimensional 𝕜 U₁ := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    obtain ⟨g₁, hg₁w, hg₁U₁⟩ := exists_dual_eq_one_eq_zero_of_not_mem U₁ hw_not1
    have hg₁xP : g₁ xP = 0 := hg₁U₁ xP (Submodule.subset_span (by simp))
    have hg₁u : g₁ u = 0 := hg₁U₁ u (Submodule.subset_span (by simp))
    let R₁ : 𝒜 := ⟨g₁.smulRight w, h𝒜.smulRight_mem g₁ w⟩
    refine ⟨R₁, R₂, ⟨g₁, w, hg₁w, rfl⟩, ⟨g₂, u, hg₂u, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact smulRight_mul_smulRight_eq_zero hP_eq rfl hfPw
    · exact smulRight_mul_smulRight_eq_zero rfl hP_eq hg₁xP
    · exact smulRight_mul_smulRight_eq_zero rfl rfl hg₁u
    · exact smulRight_mul_smulRight_eq_zero rfl rfl hg₂w
    · exact smulRight_mul_smulRight_eq_zero rfl hQ_eq hg₂xQ
    · exact smulRight_mul_smulRight_eq_zero hQ_eq rfl hfQu

/-! ### 3. Global scalar invariance and Step 5 -/

/-- On a space `X` of rank at least `3`, all rank-one idempotents `P, Q : 𝒜` have equal scalar
coefficients `idempScalar P = idempScalar Q`. -/
theorem idempScalar_eq_of_three_le_rank
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (hrank : 3 ≤ Module.rank 𝕜 X)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    {P Q : 𝒜}
    (hP : IsRankOneIdempotent (P : X →L[𝕜] X))
    (hQ : IsRankOneIdempotent (Q : X →L[𝕜] X)) :
    have hrank2 : 2 ≤ Module.rank 𝕜 X := (by norm_num : (2 : Cardinal) ≤ 3).trans hrank
    have hP_idem : IsIdempotentElem P := Subtype.ext hP.isIdempotentElem.eq
    have hQ_idem : IsIdempotentElem Q := Subtype.ext hQ.isIdempotentElem.eq
    have hP0 : P ≠ 0 := fun h ↦ hP.ne_zero (congrArg Subtype.val h)
    have hQ0 : Q ≠ 0 := fun h ↦ hQ.ne_zero (congrArg Subtype.val h)
    have hP1 : P ≠ 1 := fun h ↦ hP.ne_one_of_two_le_rank hrank2 (congrArg Subtype.val h)
    have hQ1 : Q ≠ 1 := fun h ↦ hQ.ne_one_of_two_le_rank hrank2 (congrArg Subtype.val h)
    idempScalar h𝒜 hsurj hΦ hP_idem hP0 hP1 =
      idempScalar h𝒜 hsurj hΦ hQ_idem hQ0 hQ1 := by
  intro hrank2 hP_idem hQ_idem hP0 hQ0 hP1 hQ1
  obtain ⟨R₁, R₂, hR₁, hR₂, hPR₁, hR₁P, hR₁₂, hR₂₁, hR₂Q, hQR₂⟩ :=
    exists_rankOneIdempotent_chain_of_three_le_rank hrank h𝒜 hP hQ
  have h1 := step_4_ortho hrank2 h𝒜 hsurj hΦ hP hR₁ hPR₁ hR₁P
  have h2 := step_4_ortho hrank2 h𝒜 hsurj hΦ hR₁ hR₂ hR₁₂ hR₂₁
  have h3 := step_4_ortho hrank2 h𝒜 hsurj hΦ hR₂ hQ hR₂Q hQR₂
  exact h1.trans (h2.trans h3)

/-- **Step 5 (`dim X ≥ 3`)**: On a space `X` of rank at least `3` over characteristic zero, every
surjective strong `3`-commutativity preserver `Φ : 𝒜 → 𝒜` has the form
`Φ A = lam • A + algebraMap 𝕜 𝒜 (h A)` for some scalar `lam : 𝕜` with `lam ^ 4 = 1` and some
functional `h : 𝒜 → 𝕜`. -/
theorem step_5
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (hrank : 3 ≤ Module.rank 𝕜 X)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ) :
    ∃ (lam : 𝕜) (h : 𝒜 → 𝕜), lam ^ 4 = 1 ∧
      ∀ A : 𝒜, Φ A = lam • A + algebraMap 𝕜 𝒜 (h A) := by
  have hrank2 : 2 ≤ Module.rank 𝕜 X := (by norm_num : (2 : Cardinal) ≤ 3).trans hrank
  have hX_nt : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.rank 𝕜 X = 0 := rank_subsingleton' 𝕜 X
    rw [h0] at hrank
    norm_num at hrank
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : X)
  let U₁ : Submodule 𝕜 X := Submodule.span 𝕜 ({e₁} : Set X)
  have : FiniteDimensional 𝕜 U₁ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton e₁)
  have hr1 : Module.rank 𝕜 U₁ ≤ 1 := by
    refine (rank_span_le ({e₁} : Set X)).trans ?_
    simp
  have hlt1 : Module.rank 𝕜 U₁ < Module.rank 𝕜 X :=
    lt_of_le_of_lt hr1 (lt_of_lt_of_le (by norm_num) hrank)
  obtain ⟨e₂, he₂⟩ := exists_not_mem_of_rank_lt U₁ hlt1
  obtain ⟨f₂, hf₂e₂, hf₂U₁⟩ := exists_dual_eq_one_eq_zero_of_not_mem U₁ he₂
  have hf₂e₁ : f₂ e₁ = 0 := hf₂U₁ e₁ (Submodule.subset_span rfl)
  let P₀ : 𝒜 := ⟨f₂.smulRight e₂, h𝒜.smulRight_mem f₂ e₂⟩
  let Q₀ : 𝒜 := ⟨f₂.smulRight (e₂ + e₁), h𝒜.smulRight_mem f₂ (e₂ + e₁)⟩
  have hP₀_r1 : IsRankOneIdempotent (P₀ : X →L[𝕜] X) := ⟨f₂, e₂, hf₂e₂, rfl⟩
  have hf₂_sum : f₂ (e₂ + e₁) = 1 := by simp [hf₂e₂, hf₂e₁]
  have hQ₀_r1 : IsRankOneIdempotent (Q₀ : X →L[𝕜] X) := ⟨f₂, e₂ + e₁, hf₂_sum, rfl⟩
  have hP₀_idem : IsIdempotentElem P₀ := Subtype.ext hP₀_r1.isIdempotentElem.eq
  have hQ₀_idem : IsIdempotentElem Q₀ := Subtype.ext hQ₀_r1.isIdempotentElem.eq
  have hP₀0 : P₀ ≠ 0 := fun h ↦ hP₀_r1.ne_zero (congrArg Subtype.val h)
  have hP₀1 : P₀ ≠ 1 := fun h ↦ hP₀_r1.ne_one_of_two_le_rank hrank2 (congrArg Subtype.val h)
  let lam : 𝕜 := idempScalar h𝒜 hsurj hΦ hP₀_idem hP₀0 hP₀1
  have hPhi_r1 : ∀ P : 𝒜, IsRankOneIdempotent (P : X →L[𝕜] X) →
      ∃ mu : 𝕜, Φ P = lam • P + algebraMap 𝕜 𝒜 mu := by
    intro P hP
    have hP_idem : IsIdempotentElem P := Subtype.ext hP.isIdempotentElem.eq
    have hP0 : P ≠ 0 := fun h ↦ hP.ne_zero (congrArg Subtype.val h)
    have hP1 : P ≠ 1 := fun h ↦ hP.ne_one_of_two_le_rank hrank2 (congrArg Subtype.val h)
    have hsc := idempScalar_eq_of_three_le_rank hrank h𝒜 hsurj hΦ hP hP₀_r1
    have hnil := step_4_rankOne hrank2 h𝒜 hsurj hΦ hP
    refine ⟨idempShift h𝒜 hsurj hΦ hP_idem hP0 hP1, ?_⟩
    have heq := idemp_eq h𝒜 hsurj hΦ hP_idem hP0 hP1
    rw [hsc, hnil, add_zero] at heq
    exact heq
  have hcomm_ne : kCommutator P₀ Q₀ 3 ≠ 0 := by
    rw [kCommutator_three_of_isIdempotentElem P₀ hQ₀_idem]
    intro h0
    have hev := congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) e₂) h0
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, sub_apply,
      mul_apply_eq_comp, P₀, Q₀, ContinuousLinearMap.smulRight_apply, hf₂e₂, one_smul, hf₂_sum,
      ZeroMemClass.coe_zero, zero_apply] at hev
    have hneg : -e₁ = 0 := by
      have : e₂ - (e₂ + e₁) = -e₁ := by abel
      rwa [this] at hev
    exact he₁ (neg_eq_zero.mp hneg)
  obtain ⟨μP₀, hPhiP₀⟩ := hPhi_r1 P₀ hP₀_r1
  obtain ⟨μQ₀, hPhiQ₀⟩ := hPhi_r1 Q₀ hQ₀_r1
  have hcomm_eq : kCommutator P₀ Q₀ 3 = (lam ^ 4) • kCommutator P₀ Q₀ 3 := by
    calc kCommutator P₀ Q₀ 3
      _ = kCommutator (Φ P₀) (Φ Q₀) 3 := (hΦ P₀ Q₀).symm
      _ = kCommutator (lam • P₀ + algebraMap 𝕜 𝒜 μP₀)
            (lam • Q₀ + algebraMap 𝕜 𝒜 μQ₀) 3 := by rw [hPhiP₀, hPhiQ₀]
      _ = kCommutator (lam • P₀) (lam • Q₀) 3 := by
          rw [kCommutator_add_algebraMap_left _ _ _ (by decide),
            kCommutator_add_algebraMap_right]
      _ = (lam ^ 4) • kCommutator P₀ Q₀ 3 := by
          rw [kCommutator_smul_left, kCommutator_smul_right, smul_smul, ← pow_succ']
  have hlam4 : lam ^ 4 = 1 := by
    have hsub : (lam ^ 4 - 1) • kCommutator P₀ Q₀ 3 = 0 := by
      rw [sub_smul, one_smul, ← hcomm_eq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hcomm_ne)
  have hscalar_all : ∀ A : 𝒜, ∃ mu : 𝕜, Φ A - lam • A = algebraMap 𝕜 𝒜 mu := by
    intro A
    refine lemma_2_2 h𝒜 (Φ A - lam • A) fun P hP ↦ ?_
    obtain ⟨μP, hPhiP⟩ := hPhi_r1 P hP
    have h1 : kCommutator A P 3 = (lam ^ 3) • kCommutator (Φ A) P 3 := by
      calc kCommutator A P 3
        _ = kCommutator (Φ A) (Φ P) 3 := (hΦ A P).symm
        _ = kCommutator (Φ A) (lam • P + algebraMap 𝕜 𝒜 μP) 3 := by rw [hPhiP]
        _ = (lam ^ 3) • kCommutator (Φ A) P 3 := by
            rw [kCommutator_add_algebraMap_right, kCommutator_smul_right]
    have h2 : kCommutator (lam • A) P 3 = kCommutator (Φ A) P 3 := by
      rw [kCommutator_smul_left, h1, smul_smul, ← pow_succ', hlam4, one_smul]
    rw [kCommutator_sub_left, h2, sub_self]
  choose h hh using hscalar_all
  refine ⟨lam, h, hlam4, fun A ↦ ?_⟩
  rw [← hh A]
  abel

end DimGeThree

end Papers.arxiv_1601_06336

end
