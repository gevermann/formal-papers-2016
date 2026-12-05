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

public import Papers.arxiv_1601_06336.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Auxiliary Lemmas and Initial Reductions (Lemma 2.1–2.3, Steps 1–2)

This module proves the foundational operator-equation lemmas and first two reduction steps of
Meiyun Liu and Jinchuan Hou, *"Strong $3$-Commutativity Preserving Maps on Standard Operator
Algebras"* (`arXiv:1601.06336v1`):

1. **Fong–Sourour operator equation (`lemma_2_1_right`, `lemma_2_1_left`, `lemma_2_1_two_term`)**:
   If `\sum_{i=1}^n A_i T B_i = \sum_{j=1}^m C_j T D_j` holds for all `T` in a standard operator
   algebra `𝒜`, then linear independence of `(A_i)` implies each `B_i` lies in the linear span of
   `(D_j)`, and symmetrically linear independence of `(B_i)` implies each `A_i` lies in the linear
   span of `(C_j)`. In particular, `A * T * B = B * T * A` for all `T ∈ 𝒜` implies `A` and `B`
   are linearly dependent.
2. **Rank-one idempotent `3`-commutator center test (`lemma_2_2`)**:
   Any `A ∈ 𝒜` satisfying `[A, P]_3 = 0` for every rank-one idempotent `P ∈ 𝒜` is a scalar
   multiple of the identity.
3. **`3`-commutator nullspace characterization (`lemma_2_3`)**:
   Over characteristic zero, `[A, S]_3 = 0` holds for all `A ∈ 𝒜` if and only if
   `S = \lambda I + N` for some scalar `\lambda` and some `N ∈ \mathcal{N}_2(\mathcal{A})`.
4. **Additivity modulo scalars and preservation of `\mathbb{F} I + \mathcal{N}_2(\mathcal{A})`
   (`step_1`, `step_2_center`, `step_2_squareZero`)**:
   Every surjective strong `3`-commutativity preserver `\Phi : 𝒜 → 𝒜` satisfies
   `\Phi(A + B) - \Phi(A) - \Phi(B) ∈ \mathbb{F} I` and preserves both `\mathbb{F} I` and
   `\mathbb{F} I + \mathcal{N}_2(\mathcal{A})`.

## Main declarations

* `Papers.arxiv_1601_06336.lemma_2_1_clm_right`,
  `Papers.arxiv_1601_06336.lemma_2_1_clm_left`,
  `Papers.arxiv_1601_06336.lemma_2_1_clm_two_term`,
  `Papers.arxiv_1601_06336.lemma_2_1_right`,
  `Papers.arxiv_1601_06336.lemma_2_1_left`,
  `Papers.arxiv_1601_06336.lemma_2_1_two_term`.
* `Papers.arxiv_1601_06336.lemma_2_2`.
* `Papers.arxiv_1601_06336.lemma_2_3`.
* `Papers.arxiv_1601_06336.step_1`,
  `Papers.arxiv_1601_06336.step_2_center`,
  `Papers.arxiv_1601_06336.step_2_squareZero`.

## Source correspondence

* `main.tex` (`arXiv:1601.06336v1`):
  * Lemma 2.1 (`main.tex:152-161`) — `lemma_2_1_right`, `lemma_2_1_left`, `lemma_2_1_two_term`
    (and `lemma_2_1_clm_right`, `lemma_2_1_clm_left`, `lemma_2_1_clm_two_term`).
  * Lemma 2.2 (`main.tex:164-178`) — `lemma_2_2`.
  * Lemma 2.3 (`main.tex:187-232`) — `lemma_2_3`.
  * Step 1 (`main.tex:244-257`) — `step_1`.
  * Step 2 (`main.tex:260-282`) — `step_2_center`, `step_2_squareZero`.
-/

@[expose] public section

namespace Papers.arxiv_1601_06336

/-! ### 1. Fong–Sourour operator equation (Lemma 2.1) -/

section FongSourour

private lemma exists_dual_eq_one_eq_zero_of_not_mem_span
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [SeparatingDual 𝕜 X]
    {u v : X} (hv : v ∉ Submodule.span 𝕜 ({u} : Set X)) :
    ∃ g : StrongDual 𝕜 X, g v = 1 ∧ g u = 0 := by
  let U : Submodule 𝕜 X := Submodule.span 𝕜 ({u} : Set X)
  have : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton u)
  let w : Fin 1 → X := fun _ ↦ v
  have hw_ne : U.mkQ v ≠ 0 := (Submodule.Quotient.mk_eq_zero U).not.mpr hv
  have hw : LinearIndependent 𝕜 (U.mkQ ∘ w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rw [Fin.sum_univ_one] at hc
    exact (smul_eq_zero.mp hc).resolve_right hw_ne
  obtain ⟨g, hbg, hvan⟩ := SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero U w hw
  refine ⟨g 0, ?_, hvan 0 u (Submodule.subset_span rfl)⟩
  simpa [w] using hbg 0 0

private lemma fong_sourour_hom_right
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {n : ℕ} {U V : Fin n → (X →L[𝕜] X)}
    (hU : LinearIndependent 𝕜 U)
    (heq : ∀ (f : StrongDual 𝕜 X) (x : X),
      ∑ i : Fin n, U i * f.smulRight x * V i = 0) :
    ∀ i : Fin n, V i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have hV0 : V 0 = 0 := by
      by_contra hV0_ne
      obtain ⟨y₀, hy₀⟩ := DFunLike.ne_iff.mp hV0_ne
      have heval : ∀ (f : StrongDual 𝕜 X) (x : X),
          ∑ i : Fin (n + 1), f (V i y₀) • U i x = 0 := by
        intro f x
        have h0 := congrArg (fun T : X →L[𝕜] X ↦ T y₀) (heq f x)
        simp only [FunLike.coe_sum, Finset.sum_apply,
          mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, map_smul, zero_apply] at h0
        exact h0
      have hU_succ : LinearIndependent 𝕜 (U ∘ Fin.succ) :=
        hU.comp Fin.succ (Fin.succ_injective n)
      have hspan : ∀ j : Fin n, V j.succ y₀ ∈ Submodule.span 𝕜 ({V 0 y₀} : Set X) := by
        intro j
        by_contra hnot
        obtain ⟨g, hgj, hg0⟩ := exists_dual_eq_one_eq_zero_of_not_mem_span hnot
        have hlin : ∑ k : Fin n, g (V k.succ y₀) • (U ∘ Fin.succ) k = 0 := by
          ext x
          have h0 := heval g x
          rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at h0
          simpa using h0
        have hc := Fintype.linearIndependent_iff.mp hU_succ (fun k ↦ g (V k.succ y₀)) hlin j
        rw [hgj] at hc
        exact one_ne_zero hc
      have hcoeff : ∀ j : Fin n, ∃ c : 𝕜, V j.succ y₀ = c • V 0 y₀ := by
        intro j
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan j)
        exact ⟨c, hc.symm⟩
      choose c hc using hcoeff
      obtain ⟨g₀, hg₀⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hy₀
      have hlin0 : ∑ i : Fin (n + 1), (Fin.cases (1 : 𝕜) c : Fin (n + 1) → 𝕜) i • U i = 0 := by
        ext x
        have h0 := heval g₀ x
        rw [Fin.sum_univ_succ] at h0 ⊢
        simp only [Fin.cases_zero, one_smul, Fin.cases_succ, add_apply,
          FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
          Pi.smul_apply]
        simpa [hg₀, hc, map_smul, smul_eq_mul, mul_one] using h0
      have h0_eq := Fintype.linearIndependent_iff.mp hU (Fin.cases (1 : 𝕜) c) hlin0 0
      simp only [Fin.cases_zero] at h0_eq
      exact one_ne_zero h0_eq
    have hsucc : ∀ j : Fin n, V j.succ = 0 := by
      refine ih (hU.comp Fin.succ (Fin.succ_injective n)) fun f x ↦ ?_
      have h0 := heq f x
      rw [Fin.sum_univ_succ, hV0, mul_zero, zero_add] at h0
      exact h0
    intro i
    exact Fin.cases hV0 hsucc i

private lemma fong_sourour_hom_left
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {n : ℕ} {U V : Fin n → (X →L[𝕜] X)}
    (hV : LinearIndependent 𝕜 V)
    (heq : ∀ (f : StrongDual 𝕜 X) (x : X),
      ∑ i : Fin n, U i * f.smulRight x * V i = 0) :
    ∀ i : Fin n, U i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have hU0 : U 0 = 0 := by
      by_contra hU0_ne
      obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hU0_ne
      have hV_succ : LinearIndependent 𝕜 (V ∘ Fin.succ) :=
        hV.comp Fin.succ (Fin.succ_injective n)
      have hspan : ∀ j : Fin n, U j.succ x₀ ∈ Submodule.span 𝕜 ({U 0 x₀} : Set X) := by
        intro j
        by_contra hnot
        obtain ⟨g, hgj, hg0⟩ := exists_dual_eq_one_eq_zero_of_not_mem_span hnot
        have hlin : ∑ k : Fin n, g (U k.succ x₀) • (V ∘ Fin.succ) k = 0 := by
          ext y
          have h0 : ∀ f : StrongDual 𝕜 X,
              f ((∑ k : Fin n, g (U k.succ x₀) • (V ∘ Fin.succ) k) y) = 0 := by
            intro f
            have hT := congrArg (fun T : X →L[𝕜] X ↦ g (T y)) (heq f x₀)
            simp only [FunLike.coe_sum, Finset.sum_apply,
              mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, map_sum, map_smul,
              smul_eq_mul, zero_apply, map_zero] at hT
            rw [Fin.sum_univ_succ, hg0, mul_zero, zero_add] at hT
            simp only [FunLike.coe_sum, Finset.sum_apply,
              FunLike.coe_smul, Pi.smul_apply, Function.comp_apply,
              map_sum, map_smul, smul_eq_mul]
            simpa [mul_comm] using hT
          by_contra hy_ne
          obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hy_ne
          rw [h0 f] at hf
          exact zero_ne_one hf
        have hc := Fintype.linearIndependent_iff.mp hV_succ (fun k ↦ g (U k.succ x₀)) hlin j
        rw [hgj] at hc
        exact one_ne_zero hc
      have hcoeff : ∀ j : Fin n, ∃ c : 𝕜, U j.succ x₀ = c • U 0 x₀ := by
        intro j
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan j)
        exact ⟨c, hc.symm⟩
      choose c hc using hcoeff
      obtain ⟨g₀, hg₀⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hx₀
      have hlin0 : ∑ i : Fin (n + 1), (Fin.cases (1 : 𝕜) c : Fin (n + 1) → 𝕜) i • V i = 0 := by
        ext y
        have h0 : ∀ f : StrongDual 𝕜 X,
            f ((∑ i : Fin (n + 1), (Fin.cases (1 : 𝕜) c : Fin (n + 1) → 𝕜) i • V i) y) = 0 := by
          intro f
          have hT := congrArg (fun T : X →L[𝕜] X ↦ g₀ (T y)) (heq f x₀)
          simp only [FunLike.coe_sum, Finset.sum_apply,
            mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, map_sum, map_smul,
            smul_eq_mul, zero_apply, map_zero] at hT
          rw [Fin.sum_univ_succ] at hT ⊢
          simp only [Fin.cases_zero, one_smul, Fin.cases_succ, add_apply,
            FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
            Pi.smul_apply, map_add, map_sum, map_smul, smul_eq_mul]
          simpa [hg₀, hc, map_smul, smul_eq_mul, mul_one, mul_comm] using hT
        by_contra hy_ne
        obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hy_ne
        rw [h0 f] at hf
        exact zero_ne_one hf
      have h0_eq := Fintype.linearIndependent_iff.mp hV (Fin.cases (1 : 𝕜) c) hlin0 0
      simp only [Fin.cases_zero] at h0_eq
      exact one_ne_zero h0_eq
    have hsucc : ∀ j : Fin n, U j.succ = 0 := by
      refine ih (hV.comp Fin.succ (Fin.succ_injective n)) fun f x ↦ ?_
      have h0 := heq f x
      rw [Fin.sum_univ_succ, hU0, zero_mul, zero_mul, zero_add] at h0
      exact h0
    intro i
    exact Fin.cases hU0 hsucc i

/-- **Fong–Sourour operator equation (right conclusion, operator form)**: if
`\sum_{i=1}^n A_i T B_i = \sum_{j=1}^m C_j T D_j` for all `T ∈ 𝒜` in a standard operator algebra
`𝒜` and `(A_i)` is linearly independent, then each `B_i` lies in
`Submodule.span 𝕜 (Set.range D)`. -/
theorem lemma_2_1_clm_right
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {n m : ℕ} (A B : Fin n → (X →L[𝕜] X)) (C D : Fin m → (X →L[𝕜] X))
    (hA : LinearIndependent 𝕜 A)
    (heq : ∀ T ∈ 𝒜, ∑ i : Fin n, A i * T * B i = ∑ j : Fin m, C j * T * D j) :
    ∀ i : Fin n, B i ∈ Submodule.span 𝕜 (Set.range D) := by
  let U : Submodule 𝕜 (X →L[𝕜] X) := Submodule.span 𝕜 (Set.range A)
  let Q : Submodule 𝕜 ((X →L[𝕜] X) ⧸ U) := (Submodule.span 𝕜 (Set.range C)).map U.mkQ
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range C)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range C)
  have : FiniteDimensional 𝕜 Q := Module.Finite.map _ _
  let q : ℕ := Module.finrank 𝕜 Q
  let bQ : Module.Basis (Fin q) 𝕜 Q := Module.finBasis 𝕜 Q
  have hlift : ∀ s : Fin q, ∃ F_s : X →L[𝕜] X, U.mkQ F_s = (bQ s : (X →L[𝕜] X) ⧸ U) :=
    fun s ↦ Submodule.Quotient.mk_surjective U (bQ s : (X →L[𝕜] X) ⧸ U)
  choose F hF using hlift
  let E : Fin (n + q) → (X →L[𝕜] X) := Fin.append A F
  have hE : LinearIndependent 𝕜 E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_add] at hc
    have hq_zero : ∑ s : Fin q, c (Fin.natAdd n s) • (bQ s : (X →L[𝕜] X) ⧸ U) = 0 := by
      have hmk := congrArg U.mkQ hc
      rw [map_add, map_sum, map_sum, map_zero] at hmk
      have hU_zero : ∑ i : Fin n, U.mkQ (c (Fin.castAdd q i) • A i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
      have hmk' : (∑ i : Fin n, U.mkQ (c (Fin.castAdd q i) • A i)) +
          ∑ s : Fin q, U.mkQ (c (Fin.natAdd n s) • F s) = 0 := by
        simpa [E] using hmk
      rw [hU_zero, zero_add] at hmk'
      simpa [map_smul, hF] using hmk'
    have hq_sub : ∑ s : Fin q, c (Fin.natAdd n s) • bQ s = 0 :=
      Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hq_zero)
    have hd : ∀ s : Fin q, c (Fin.natAdd n s) = 0 :=
      Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun s ↦ c (Fin.natAdd n s)) hq_sub
    have ha_sum : ∑ i : Fin n, c (Fin.castAdd q i) • A i = 0 := by
      simpa [E, hd] using hc
    have ha : ∀ i : Fin n, c (Fin.castAdd q i) = 0 :=
      Fintype.linearIndependent_iff.mp hA (fun i ↦ c (Fin.castAdd q i)) ha_sum
    intro idx
    refine Fin.addCases ha hd idx
  have hexp_C : ∀ j : Fin m, ∃ (α : Fin n → 𝕜) (β : Fin q → 𝕜),
      C j = ∑ i : Fin n, α i • A i + ∑ s : Fin q, β s • F s := by
    intro j
    have hjQ : U.mkQ (C j) ∈ Q := Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
    let qj : Q := ⟨U.mkQ (C j), hjQ⟩
    let β : Fin q → 𝕜 := fun s ↦ bQ.repr qj s
    have hdiff_U : C j - ∑ s : Fin q, β s • F s ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U, ← Submodule.mkQ_apply, map_sub, map_sum]
      have hsum_qj : ∑ s : Fin q, β s • (bQ s : (X →L[𝕜] X) ⧸ U) = (qj : (X →L[𝕜] X) ⧸ U) := by
        have h1 := congrArg Subtype.val (bQ.sum_repr qj)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
        exact h1
      simp only [map_smul, hF, hsum_qj, qj, sub_self]
    let bA : Module.Basis (Fin n) 𝕜 U := Module.Basis.span hA
    let α : Fin n → 𝕜 := fun i ↦ bA.repr ⟨C j - ∑ s : Fin q, β s • F s, hdiff_U⟩ i
    have hbA : ∀ i : Fin n, (bA i : X →L[𝕜] X) = A i := fun i ↦
      congrArg Subtype.val (Module.Basis.span_apply hA i)
    have hsum_A : ∑ i : Fin n, α i • A i = C j - ∑ s : Fin q, β s • F s := by
      have h1 := congrArg Subtype.val (bA.sum_repr ⟨C j - ∑ s : Fin q, β s • F s, hdiff_U⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbA] at h1
      exact h1
    exact ⟨α, β, by rw [hsum_A, sub_add_cancel]⟩
  choose α β hC_exp using hexp_C
  let V : Fin (n + q) → (X →L[𝕜] X) :=
    Fin.append (fun i ↦ B i - ∑ j : Fin m, α j i • D j)
      (fun s ↦ - ∑ j : Fin m, β j s • D j)
  have hhom : ∀ (f : StrongDual 𝕜 X) (x : X),
      ∑ k : Fin (n + q), E k * f.smulRight x * V k = 0 := by
    intro f x
    let T : X →L[𝕜] X := f.smulRight x
    have h0 : ∑ i : Fin n, A i * T * B i - ∑ j : Fin m, C j * T * D j = 0 :=
      sub_eq_zero.mpr (heq T (h𝒜.smulRight_mem f x))
    rw [Fin.sum_univ_add]
    have h_expand_C : ∑ j : Fin m, C j * T * D j =
        ∑ i : Fin n, A i * T * (∑ j : Fin m, α j i • D j) +
          ∑ s : Fin q, F s * T * (∑ j : Fin m, β j s • D j) := by
      calc ∑ j : Fin m, C j * T * D j
        _ = ∑ j : Fin m, ((∑ i : Fin n, α j i • A i + ∑ s : Fin q, β j s • F s) * T * D j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hC_exp j]
        _ = ∑ j : Fin m, ((∑ i : Fin n, α j i • (A i * T * D j)) +
              (∑ s : Fin q, β j s • (F s * T * D j))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [add_mul, Finset.sum_mul, smul_mul_assoc]
        _ = (∑ j : Fin m, ∑ i : Fin n, α j i • (A i * T * D j)) +
              (∑ j : Fin m, ∑ s : Fin q, β j s • (F s * T * D j)) := Finset.sum_add_distrib
        _ = (∑ i : Fin n, ∑ j : Fin m, α j i • (A i * T * D j)) +
              (∑ s : Fin q, ∑ j : Fin m, β j s • (F s * T * D j)) := by
            congr 1 <;> exact Finset.sum_comm
        _ = ∑ i : Fin n, A i * T * (∑ j : Fin m, α j i • D j) +
              ∑ s : Fin q, F s * T * (∑ j : Fin m, β j s • D j) := by
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
              simp only [Finset.mul_sum, mul_smul_comm]
    have h_rew : ∑ i : Fin n, E (Fin.castAdd q i) * T * V (Fin.castAdd q i) +
        ∑ s : Fin q, E (Fin.natAdd n s) * T * V (Fin.natAdd n s) =
        ∑ i : Fin n, A i * T * B i - ∑ j : Fin m, C j * T * D j := by
      simp only [E, V, Fin.append_left, Fin.append_right, mul_sub, mul_neg, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, h_expand_C]
      abel
    rw [h_rew, h0]
  have hV_zero := fong_sourour_hom_right hE hhom
  intro i
  have hi := hV_zero (Fin.castAdd q i)
  simp only [V, Fin.append_left, sub_eq_zero] at hi
  rw [hi]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Fong–Sourour operator equation (left conclusion, operator form)**: if
`\sum_{i=1}^n A_i T B_i = \sum_{j=1}^m C_j T D_j` for all `T ∈ 𝒜` in a standard operator algebra
`𝒜` and `(B_i)` is linearly independent, then each `A_i` lies in
`Submodule.span 𝕜 (Set.range C)`. -/
theorem lemma_2_1_clm_left
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {n m : ℕ} (A B : Fin n → (X →L[𝕜] X)) (C D : Fin m → (X →L[𝕜] X))
    (hB : LinearIndependent 𝕜 B)
    (heq : ∀ T ∈ 𝒜, ∑ i : Fin n, A i * T * B i = ∑ j : Fin m, C j * T * D j) :
    ∀ i : Fin n, A i ∈ Submodule.span 𝕜 (Set.range C) := by
  let U : Submodule 𝕜 (X →L[𝕜] X) := Submodule.span 𝕜 (Set.range B)
  let Q : Submodule 𝕜 ((X →L[𝕜] X) ⧸ U) := (Submodule.span 𝕜 (Set.range D)).map U.mkQ
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range D)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range D)
  have : FiniteDimensional 𝕜 Q := Module.Finite.map _ _
  let q : ℕ := Module.finrank 𝕜 Q
  let bQ : Module.Basis (Fin q) 𝕜 Q := Module.finBasis 𝕜 Q
  have hlift : ∀ s : Fin q, ∃ F_s : X →L[𝕜] X, U.mkQ F_s = (bQ s : (X →L[𝕜] X) ⧸ U) :=
    fun s ↦ Submodule.Quotient.mk_surjective U (bQ s : (X →L[𝕜] X) ⧸ U)
  choose F hF using hlift
  let E : Fin (n + q) → (X →L[𝕜] X) := Fin.append B F
  have hE : LinearIndependent 𝕜 E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_add] at hc
    have hq_zero : ∑ s : Fin q, c (Fin.natAdd n s) • (bQ s : (X →L[𝕜] X) ⧸ U) = 0 := by
      have hmk := congrArg U.mkQ hc
      rw [map_add, map_sum, map_sum, map_zero] at hmk
      have hU_zero : ∑ i : Fin n, U.mkQ (c (Fin.castAdd q i) • B i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
      have hmk' : (∑ i : Fin n, U.mkQ (c (Fin.castAdd q i) • B i)) +
          ∑ s : Fin q, U.mkQ (c (Fin.natAdd n s) • F s) = 0 := by
        simpa [E] using hmk
      rw [hU_zero, zero_add] at hmk'
      simpa [map_smul, hF] using hmk'
    have hq_sub : ∑ s : Fin q, c (Fin.natAdd n s) • bQ s = 0 :=
      Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hq_zero)
    have hd : ∀ s : Fin q, c (Fin.natAdd n s) = 0 :=
      Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun s ↦ c (Fin.natAdd n s)) hq_sub
    have ha_sum : ∑ i : Fin n, c (Fin.castAdd q i) • B i = 0 := by
      simpa [E, hd] using hc
    have ha : ∀ i : Fin n, c (Fin.castAdd q i) = 0 :=
      Fintype.linearIndependent_iff.mp hB (fun i ↦ c (Fin.castAdd q i)) ha_sum
    intro idx
    refine Fin.addCases ha hd idx
  have hexp_D : ∀ j : Fin m, ∃ (α : Fin n → 𝕜) (β : Fin q → 𝕜),
      D j = ∑ i : Fin n, α i • B i + ∑ s : Fin q, β s • F s := by
    intro j
    have hjQ : U.mkQ (D j) ∈ Q := Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
    let qj : Q := ⟨U.mkQ (D j), hjQ⟩
    let β : Fin q → 𝕜 := fun s ↦ bQ.repr qj s
    have hdiff_U : D j - ∑ s : Fin q, β s • F s ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U, ← Submodule.mkQ_apply, map_sub, map_sum]
      have hsum_qj : ∑ s : Fin q, β s • (bQ s : (X →L[𝕜] X) ⧸ U) = (qj : (X →L[𝕜] X) ⧸ U) := by
        have h1 := congrArg Subtype.val (bQ.sum_repr qj)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
        exact h1
      simp only [map_smul, hF, hsum_qj, qj, sub_self]
    let bB : Module.Basis (Fin n) 𝕜 U := Module.Basis.span hB
    let α : Fin n → 𝕜 := fun i ↦ bB.repr ⟨D j - ∑ s : Fin q, β s • F s, hdiff_U⟩ i
    have hbB : ∀ i : Fin n, (bB i : X →L[𝕜] X) = B i := fun i ↦
      congrArg Subtype.val (Module.Basis.span_apply hB i)
    have hsum_B : ∑ i : Fin n, α i • B i = D j - ∑ s : Fin q, β s • F s := by
      have h1 := congrArg Subtype.val (bB.sum_repr ⟨D j - ∑ s : Fin q, β s • F s, hdiff_U⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbB] at h1
      exact h1
    exact ⟨α, β, by rw [hsum_B, sub_add_cancel]⟩
  choose α β hD_exp using hexp_D
  let V : Fin (n + q) → (X →L[𝕜] X) :=
    Fin.append (fun i ↦ A i - ∑ j : Fin m, α j i • C j)
      (fun s ↦ - ∑ j : Fin m, β j s • C j)
  have hhom : ∀ (f : StrongDual 𝕜 X) (x : X),
      ∑ k : Fin (n + q), V k * f.smulRight x * E k = 0 := by
    intro f x
    let T : X →L[𝕜] X := f.smulRight x
    have h0 : ∑ i : Fin n, A i * T * B i - ∑ j : Fin m, C j * T * D j = 0 :=
      sub_eq_zero.mpr (heq T (h𝒜.smulRight_mem f x))
    rw [Fin.sum_univ_add]
    have h_expand_D : ∑ j : Fin m, C j * T * D j =
        ∑ i : Fin n, (∑ j : Fin m, α j i • C j) * T * B i +
          ∑ s : Fin q, (∑ j : Fin m, β j s • C j) * T * F s := by
      calc ∑ j : Fin m, C j * T * D j
        _ = ∑ j : Fin m, (C j * T * (∑ i : Fin n, α j i • B i + ∑ s : Fin q, β j s • F s)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hD_exp j]
        _ = ∑ j : Fin m, ((∑ i : Fin n, α j i • (C j * T * B i)) +
              (∑ s : Fin q, β j s • (C j * T * F s))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [mul_add, Finset.mul_sum, mul_smul_comm]
        _ = (∑ j : Fin m, ∑ i : Fin n, α j i • (C j * T * B i)) +
              (∑ j : Fin m, ∑ s : Fin q, β j s • (C j * T * F s)) := Finset.sum_add_distrib
        _ = (∑ i : Fin n, ∑ j : Fin m, α j i • (C j * T * B i)) +
              (∑ s : Fin q, ∑ j : Fin m, β j s • (C j * T * F s)) := by
            congr 1 <;> exact Finset.sum_comm
        _ = ∑ i : Fin n, (∑ j : Fin m, α j i • C j) * T * B i +
              ∑ s : Fin q, (∑ j : Fin m, β j s • C j) * T * F s := by
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
              simp only [Finset.sum_mul, smul_mul_assoc]
    have h_rew : ∑ i : Fin n, V (Fin.castAdd q i) * T * E (Fin.castAdd q i) +
        ∑ s : Fin q, V (Fin.natAdd n s) * T * E (Fin.natAdd n s) =
        ∑ i : Fin n, A i * T * B i - ∑ j : Fin m, C j * T * D j := by
      simp only [E, V, Fin.append_left, Fin.append_right, sub_mul, neg_mul, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, h_expand_D]
      abel
    rw [h_rew, h0]
  have hV_zero := fong_sourour_hom_left hE hhom
  intro i
  have hi := hV_zero (Fin.castAdd q i)
  simp only [V, Fin.append_left, sub_eq_zero] at hi
  rw [hi]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Fong–Sourour two-term corollary (operator form)**: if `A * T * B = B * T * A` for all
`T ∈ 𝒜` in a standard operator algebra `𝒜`, then `A` and `B` are linearly dependent over `𝕜`. -/
theorem lemma_2_1_clm_two_term
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (A B : X →L[𝕜] X) (heq : ∀ T ∈ 𝒜, A * T * B = B * T * A) :
    ¬ LinearIndependent 𝕜 ![A, B] := by
  intro hli
  have hA_li : LinearIndependent 𝕜 (fun _ : Fin 1 ↦ A) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have hc0 := Fintype.linearIndependent_iff.mp hli ![c 0, 0] (by simpa using hc) 0
    simpa using hc0
  have hmem := lemma_2_1_clm_right h𝒜 (fun _ : Fin 1 ↦ A) (fun _ : Fin 1 ↦ B)
    (fun _ : Fin 1 ↦ B) (fun _ : Fin 1 ↦ A) hA_li (fun T hT ↦ by simpa using heq T hT) 0
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 := Fintype.linearIndependent_iff.mp hli ![c, -1]
    (by simp [Fin.sum_univ_two, hc]) 1
  simp at h0

/-- **Fong–Sourour operator equation (right conclusion)**: if
`\sum_{i=1}^n A_i T B_i = \sum_{j=1}^m C_j T D_j` for all `T : 𝒜` in a standard operator algebra
`𝒜` and `(A_i)` is linearly independent, then each `B_i` lies in
`Submodule.span 𝕜 (Set.range D)`. -/
theorem lemma_2_1_right
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {n m : ℕ} (A B : Fin n → 𝒜) (C D : Fin m → 𝒜)
    (hA : LinearIndependent 𝕜 A)
    (heq : ∀ T : 𝒜, ∑ i : Fin n, A i * T * B i = ∑ j : Fin m, C j * T * D j) :
    ∀ i : Fin n, B i ∈ Submodule.span 𝕜 (Set.range D) := by
  have hA' : LinearIndependent 𝕜 (fun i ↦ (A i : X →L[𝕜] X)) :=
    hA.map' 𝒜.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hmem := lemma_2_1_clm_right h𝒜 (fun i ↦ (A i : X →L[𝕜] X)) (fun i ↦ (B i : X →L[𝕜] X))
    (fun j ↦ (C j : X →L[𝕜] X)) (fun j ↦ (D j : X →L[𝕜] X)) hA' fun T hT ↦ by
      simpa using congrArg Subtype.val (heq ⟨T, hT⟩)
  intro i
  have hspan_map : (Submodule.span 𝕜 (Set.range D)).map 𝒜.val.toLinearMap =
      Submodule.span 𝕜 (Set.range fun j ↦ (D j : X →L[𝕜] X)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨y, hy, hy_eq⟩ := hspan_map ▸ hmem i
  have hyB : y = B i := Subtype.ext hy_eq
  exact hyB ▸ hy

/-- **Fong–Sourour operator equation (left conclusion)**: if
`\sum_{i=1}^n A_i T B_i = \sum_{j=1}^m C_j T D_j` for all `T : 𝒜` in a standard operator algebra
`𝒜` and `(B_i)` is linearly independent, then each `A_i` lies in
`Submodule.span 𝕜 (Set.range C)`. -/
theorem lemma_2_1_left
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {n m : ℕ} (A B : Fin n → 𝒜) (C D : Fin m → 𝒜)
    (hB : LinearIndependent 𝕜 B)
    (heq : ∀ T : 𝒜, ∑ i : Fin n, A i * T * B i = ∑ j : Fin m, C j * T * D j) :
    ∀ i : Fin n, A i ∈ Submodule.span 𝕜 (Set.range C) := by
  have hB' : LinearIndependent 𝕜 (fun i ↦ (B i : X →L[𝕜] X)) :=
    hB.map' 𝒜.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hmem := lemma_2_1_clm_left h𝒜 (fun i ↦ (A i : X →L[𝕜] X)) (fun i ↦ (B i : X →L[𝕜] X))
    (fun j ↦ (C j : X →L[𝕜] X)) (fun j ↦ (D j : X →L[𝕜] X)) hB' fun T hT ↦ by
      simpa using congrArg Subtype.val (heq ⟨T, hT⟩)
  intro i
  have hspan_map : (Submodule.span 𝕜 (Set.range C)).map 𝒜.val.toLinearMap =
      Submodule.span 𝕜 (Set.range fun j ↦ (C j : X →L[𝕜] X)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨y, hy, hy_eq⟩ := hspan_map ▸ hmem i
  have hyA : y = A i := Subtype.ext hy_eq
  exact hyA ▸ hy

/-- **Fong–Sourour two-term corollary**: if `A * T * B = B * T * A` for all `T : 𝒜` in a standard
operator algebra `𝒜`, then `A` and `B` are linearly dependent over `𝕜`. -/
theorem lemma_2_1_two_term
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (A B : 𝒜) (heq : ∀ T : 𝒜, A * T * B = B * T * A) :
    ¬ LinearIndependent 𝕜 ![A, B] := by
  intro hli
  have hli' : LinearIndependent 𝕜 ![(A : X →L[𝕜] X), (B : X →L[𝕜] X)] := by
    have hcomp : (𝒜.val.toLinearMap ∘ ![A, B]) =
        ![(A : X →L[𝕜] X), (B : X →L[𝕜] X)] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact hli.map' 𝒜.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact lemma_2_1_clm_two_term h𝒜 (A : X →L[𝕜] X) (B : X →L[𝕜] X)
    (fun T hT ↦ congrArg Subtype.val (heq ⟨T, hT⟩)) hli'

end FongSourour

/-! ### 2. Rank-one idempotent `3`-commutator center characterization (Lemma 2.2) -/

section Lemma22

/-- **Lemma 2.2**: If `A : 𝒜` in a standard operator algebra `𝒜` satisfies `[A, P]_3 = 0` for
every rank-one idempotent `P : 𝒜`, then `A = algebraMap 𝕜 𝒜 lam` for some scalar `lam : 𝕜`. -/
theorem lemma_2_2
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (A : 𝒜)
    (hcomm : ∀ P : 𝒜, IsRankOneIdempotent (P : X →L[𝕜] X) → kCommutator A P 3 = 0) :
    ∃ lam : 𝕜, A = algebraMap 𝕜 𝒜 lam := by
  have heig : ∀ x : X, ∃ c : 𝕜, (A : X →L[𝕜] X) x = c • x := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hx
      let P₀ : X →L[𝕜] X := f.smulRight x
      have hP₀_mem : P₀ ∈ 𝒜 := h𝒜.smulRight_mem f x
      have hP₀_r1 : IsRankOneIdempotent P₀ := ⟨f, x, hf, rfl⟩
      have hP₀_idem : IsIdempotentElem (⟨P₀, hP₀_mem⟩ : 𝒜) :=
        Subtype.ext hP₀_r1.isIdempotentElem.eq
      have h3 := hcomm ⟨P₀, hP₀_mem⟩ hP₀_r1
      rw [kCommutator_three_of_isIdempotentElem A hP₀_idem, sub_eq_zero] at h3
      have heval := congrArg (fun T : 𝒜 ↦ (T : X →L[𝕜] X) x) h3
      simp only [Subalgebra.coe_mul, mul_apply_eq_comp, P₀,
        ContinuousLinearMap.smulRight_apply, hf, one_smul] at heval
      exact ⟨f ((A : X →L[𝕜] X) x), heval⟩
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · refine ⟨0, Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)⟩
    exact Subsingleton.elim _ _
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨lam, hlam⟩ := heig x₀
    refine ⟨lam, Subtype.ext (ContinuousLinearMap.ext fun y ↦ ?_)⟩
    rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, FunLike.coe_smul,
      Pi.smul_apply, one_apply_eq_self]
    by_cases hy_span : y ∈ Submodule.span 𝕜 ({x₀} : Set X)
    · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
      rw [map_smul, hlam, smul_comm]
    · obtain ⟨cy, hcy⟩ := heig y
      obtain ⟨cxy, hcxy⟩ := heig (x₀ + y)
      have hcomb : (cxy - lam) • x₀ + (cxy - cy) • y = 0 := by
        have hlin : (A : X →L[𝕜] X) (x₀ + y) =
            (A : X →L[𝕜] X) x₀ + (A : X →L[𝕜] X) y := map_add _ _ _
        rw [hcxy, hlam, hcy, smul_add] at hlin
        have hdiff : (cxy • x₀ + cxy • y) - (lam • x₀ + cy • y) = 0 := sub_eq_zero.mpr hlin
        calc (cxy - lam) • x₀ + (cxy - cy) • y
          _ = (cxy • x₀ + cxy • y) - (lam • x₀ + cy • y) := by
              simp only [sub_smul]; abel
          _ = 0 := hdiff
      have hcy_eq : cxy - cy = 0 := by
        by_contra hne
        have hy_eq : y = (-((cxy - cy)⁻¹ * (cxy - lam))) • x₀ := by
          have h1 : (cxy - cy) • y = -((cxy - lam) • x₀) := eq_neg_of_add_eq_zero_right hcomb
          have h2 := congrArg (fun v : X ↦ (cxy - cy)⁻¹ • v) h1
          rw [inv_smul_smul₀ hne, smul_neg, smul_smul, ← neg_smul] at h2
          exact h2
        exact hy_span (Submodule.mem_span_singleton.mpr ⟨_, hy_eq.symm⟩)
      have hlam_eq : cxy - lam = 0 := by
        rw [hcy_eq, zero_smul, add_zero] at hcomb
        exact (smul_eq_zero.mp hcomb).resolve_right hx₀
      have hcy_lam : cy = lam := by
        rw [← sub_eq_zero.mp hcy_eq, sub_eq_zero.mp hlam_eq]
      rw [hcy, hcy_lam]

end Lemma22

/-! ### 3. `3`-commutator nullspace characterization (Lemma 2.3) -/

section Lemma23

private lemma exists_not_commute_of_not_mem_range_algebraMap
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {S : 𝒜} (hS : ∀ lam : 𝕜, S ≠ algebraMap 𝕜 𝒜 lam) :
    ∃ A : 𝒜, A * S - S * A ≠ 0 := by
  have hcent : Algebra.IsCentral 𝕜 𝒜 := h𝒜.isCentral
  have hnot_cent : S ∉ Subalgebra.center 𝕜 𝒜 := by
    intro hmem
    obtain ⟨lam, hlam⟩ := Algebra.IsCentral.mem_center_iff (K := 𝕜).mp hmem
    exact hS lam hlam
  rw [Subalgebra.mem_center_iff] at hnot_cent
  push Not at hnot_cent
  obtain ⟨A, hAS⟩ := hnot_cent
  exact ⟨A, sub_ne_zero.mpr hAS⟩

/-- **Lemma 2.3**: Let `𝒜` be a standard operator algebra over a field `𝕜` of characteristic zero
and `S : 𝒜`. Then `[A, S]_3 = 0` holds for all `A : 𝒜` if and only if there exist a scalar
`lam : 𝕜` and a square-zero element `N ∈ squareZeroSet 𝒜` such that
`S = algebraMap 𝕜 𝒜 lam + N`. -/
theorem lemma_2_3
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (S : 𝒜) :
    (∀ A : 𝒜, kCommutator A S 3 = 0) ↔
      ∃ (lam : 𝕜) (N : 𝒜), N ∈ squareZeroSet 𝒜 ∧ S = algebraMap 𝕜 𝒜 lam + N := by
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · by_cases hscalar : ∃ lam : 𝕜, S = algebraMap 𝕜 𝒜 lam
    · obtain ⟨lam, rfl⟩ := hscalar
      exact ⟨lam, 0, zero_mem_squareZeroSet 𝒜, by simp⟩
    · push Not at hscalar
      have hli01 : LinearIndependent 𝕜 (![1, S] : Fin 2 → 𝒜) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_two] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hc1 : c 1 = 0 := by
          by_contra h1
          have hS_eq : S = algebraMap 𝕜 𝒜 (-(c 1)⁻¹ * c 0) := by
            have hstep : c 1 • S = -(c 0 • (1 : 𝒜)) := eq_neg_of_add_eq_zero_right hc
            have hstep2 := congrArg (fun T : 𝒜 ↦ (c 1)⁻¹ • T) hstep
            rw [inv_smul_smul₀ h1, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at hstep2
            rw [hstep2, Algebra.algebraMap_eq_smul_one]
          exact hscalar _ hS_eq
        have hc0 : c 0 = 0 := by
          rw [hc1, zero_smul, add_zero] at hc
          by_contra h0
          have h1_zero : (1 : 𝒜) = 0 := (smul_eq_zero.mp hc).resolve_left h0
          have hS0 : S = algebraMap 𝕜 𝒜 0 := by
            rw [map_zero, ← one_mul S, h1_zero, zero_mul]
          exact hscalar 0 hS0
        intro i
        fin_cases i <;> assumption
      have hdep012 : ¬ LinearIndependent 𝕜 (![1, S, S ^ 2] : Fin 3 → 𝒜) := by
        intro hli012
        let A_vec : Fin 3 → 𝒜 := fun | 0 => 1 | 1 => S | 2 => S ^ 2
        let B_vec : Fin 3 → 𝒜 := fun | 0 => S ^ 3 | 1 => (-3 : 𝕜) • S ^ 2 | 2 => (3 : 𝕜) • S
        have hli_Avec : LinearIndependent 𝕜 A_vec := by
          have hAeq : A_vec = ![1, S, S ^ 2] := by
            ext i; fin_cases i <;> rfl
          rw [hAeq]
          exact hli012
        have heq_op : ∀ T : 𝒜,
            ∑ i : Fin 3, A_vec i * T * B_vec i =
              ∑ j : Fin 1, (S ^ 3) * T * (1 : 𝒜) := by
          intro T
          rw [Fin.sum_univ_three, Fin.sum_univ_one]
          dsimp only [A_vec, B_vec]
          rw [one_mul, mul_one, mul_smul_comm, mul_smul_comm]
          have hT := hcomm T
          rw [kCommutator_three] at hT
          have h3cast : (3 : 𝒜) = (3 : 𝕜) • (1 : 𝒜) := by
            rw [Algebra.smul_def, mul_one, map_ofNat]
          have h3 : (3 : 𝒜) * S * T * S ^ 2 = (3 : 𝕜) • (S * T * S ^ 2) := by
            rw [h3cast, smul_mul_assoc, one_mul, smul_mul_assoc, smul_mul_assoc]
          have h3' : (3 : 𝒜) * S ^ 2 * T * S = (3 : 𝕜) • (S ^ 2 * T * S) := by
            rw [h3cast, smul_mul_assoc, one_mul, smul_mul_assoc, smul_mul_assoc]
          rw [h3, h3'] at hT
          rw [← sub_eq_zero]
          calc T * S ^ 3 + (-3 : 𝕜) • (S * T * S ^ 2) + (3 : 𝕜) • (S ^ 2 * T * S) - S ^ 3 * T
            _ = T * S ^ 3 - (3 : 𝕜) • (S * T * S ^ 2) + (3 : 𝕜) • (S ^ 2 * T * S) - S ^ 3 * T := by
                rw [neg_smul, ← sub_eq_add_neg]
            _ = 0 := hT
        have hmem_S := lemma_2_1_right h𝒜 A_vec B_vec (fun _ : Fin 1 ↦ S ^ 3) (fun _ : Fin 1 ↦ 1)
          hli_Avec heq_op 2
        rw [Set.range_const, Submodule.mem_span_singleton] at hmem_S
        obtain ⟨c, hc⟩ := hmem_S
        have h3_ne : (3 : 𝕜) ≠ 0 := by norm_num
        dsimp only [B_vec] at hc
        have hS_eq : S = algebraMap 𝕜 𝒜 ((3 : 𝕜)⁻¹ * c) := by
          have hstep := congrArg (fun T : 𝒜 ↦ (3 : 𝕜)⁻¹ • T) hc
          simp only [smul_smul] at hstep
          rw [inv_mul_cancel₀ h3_ne, one_smul] at hstep
          rw [← hstep, Algebra.algebraMap_eq_smul_one]
        exact hscalar _ hS_eq
      rw [Fintype.linearIndependent_iff] at hdep012
      push Not at hdep012
      obtain ⟨c, hc_sum, idx, hidx_ne⟩ := hdep012
      rw [Fin.sum_univ_three] at hc_sum
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at hc_sum
      have hc2_ne : c 2 ≠ 0 := by
        intro hc2
        rw [hc2, zero_smul, add_zero] at hc_sum
        have h01 := Fintype.linearIndependent_iff.mp hli01 ![c 0, c 1]
          (by simpa [Fin.sum_univ_two] using hc_sum)
        fin_cases idx
        · exact hidx_ne (h01 0)
        · exact hidx_ne (h01 1)
        · exact hidx_ne hc2
      let α : 𝕜 := -(c 2)⁻¹ * c 0
      let β : 𝕜 := -(c 2)⁻¹ * c 1
      have hS2 : S ^ 2 = algebraMap 𝕜 𝒜 α + β • S := by
        have hstep : c 2 • S ^ 2 = -(c 0 • (1 : 𝒜) + c 1 • S) := eq_neg_of_add_eq_zero_right hc_sum
        have hstep2 := congrArg (fun T : 𝒜 ↦ (c 2)⁻¹ • T) hstep
        simp only [inv_smul_smul₀ hc2_ne, smul_neg, smul_add, smul_smul, neg_add_rev] at hstep2
        rw [hstep2, Algebra.algebraMap_eq_smul_one, add_comm]
        simp [α, β, neg_mul]
      have hS3 : S ^ 3 = algebraMap 𝕜 𝒜 (α * β) + (α + β ^ 2) • S := by
        calc S ^ 3
          _ = S * S ^ 2 := by rw [pow_succ']
          _ = S * (algebraMap 𝕜 𝒜 α + β • S) := by rw [hS2]
          _ = α • S + β • S ^ 2 := by
              rw [mul_add, (Algebra.commutes α S).symm, ← Algebra.smul_def, mul_smul_comm, ← sq]
          _ = α • S + β • (algebraMap 𝕜 𝒜 α + β • S) := by rw [hS2]
          _ = algebraMap 𝕜 𝒜 (α * β) + (α + β ^ 2) • S := by
              rw [smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul,
                Algebra.algebraMap_eq_smul_one, add_smul, sq, mul_comm β α]
              abel
      have hquad_comm : ∀ A : 𝒜, (4 * α + β ^ 2) • (A * S - S * A) = 0 := by
        intro A
        have h0 := hcomm A
        rw [kCommutator_three, hS2, hS3] at h0
        have h3cast : (3 : 𝒜) = (3 : 𝕜) • (1 : 𝒜) := by
          rw [Algebra.smul_def, mul_one, map_ofNat]
        have h3 : (3 : 𝒜) * S * A * (algebraMap 𝕜 𝒜 α + β • S) =
            (3 * α) • (S * A) + (3 * β) • (S * A * S) := by
          rw [h3cast, smul_mul_assoc, one_mul, mul_add]
          simp only [smul_mul_assoc, mul_smul_comm, ← Algebra.smul_def,
            ← Algebra.commutes α (S * A), smul_smul, mul_assoc]
          module
        have h3' : (3 : 𝒜) * (algebraMap 𝕜 𝒜 α + β • S) * A * S =
            (3 * α) • (A * S) + (3 * β) • (S * A * S) := by
          rw [h3cast, smul_mul_assoc, one_mul]
          simp only [smul_add, add_mul, smul_mul_assoc, ← Algebra.smul_def, smul_smul, mul_assoc]
        rw [h3, h3'] at h0
        have hleft : A * (algebraMap 𝕜 𝒜 (α * β) + (α + β ^ 2) • S) =
            (α * β) • A + (α + β ^ 2) • (A * S) := by
          rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm]
        have hright : (algebraMap 𝕜 𝒜 (α * β) + (α + β ^ 2) • S) * A =
            (α * β) • A + (α + β ^ 2) • (S * A) := by
          rw [add_mul, ← Algebra.smul_def, smul_mul_assoc]
        rw [hleft, hright] at h0
        have hcomb : (4 * α + β ^ 2) • (A * S - S * A) =
            (α * β) • A + (α + β ^ 2) • (A * S) -
              ((3 * α) • (S * A) + (3 * β) • (S * A * S)) +
              ((3 * α) • (A * S) + (3 * β) • (S * A * S)) -
              ((α * β) • A + (α + β ^ 2) • (S * A)) := by
          module
        rw [hcomb, h0]
      obtain ⟨A₀, hA₀⟩ := exists_not_commute_of_not_mem_range_algebraMap h𝒜 hscalar
      have hdisc : 4 * α + β ^ 2 = 0 :=
        (smul_eq_zero.mp (hquad_comm A₀)).resolve_right hA₀
      have h2_ne : (2 : 𝕜) ≠ 0 := two_ne_zero
      let lam : 𝕜 := β / 2
      let N : 𝒜 := S - algebraMap 𝕜 𝒜 lam
      have hlam_sq : lam ^ 2 = -α := by
        have h4 : 4 * (lam ^ 2 + α) = 4 * α + β ^ 2 := by
          dsimp [lam]
          ring
        rw [hdisc] at h4
        have h4_ne : (4 : 𝕜) ≠ 0 := by norm_num
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h4).resolve_left h4_ne)
      have hN_sq : N ∈ squareZeroSet 𝒜 := by
        rw [mem_squareZeroSet_iff]
        have h2lam : (2 : 𝕜) * lam = β := mul_div_cancel₀ β h2_ne
        calc N ^ 2
          _ = (S - algebraMap 𝕜 𝒜 lam) * (S - algebraMap 𝕜 𝒜 lam) := sq N
          _ = S ^ 2 - (2 * lam) • S + algebraMap 𝕜 𝒜 (lam ^ 2) := by
              rw [sub_mul, mul_sub, mul_sub, ← sq, ← Algebra.smul_def,
                (Algebra.commutes lam S).symm, ← Algebra.smul_def, ← map_mul, ← sq,
                two_mul, add_smul]
              abel
          _ = (algebraMap 𝕜 𝒜 α + β • S) - β • S + algebraMap 𝕜 𝒜 (-α) := by
              rw [hS2, h2lam, hlam_sq]
          _ = 0 := by
              rw [map_neg]
              abel
      exact ⟨lam, N, hN_sq, by simp [N]⟩
  · rintro ⟨lam, N, hN, rfl⟩ A
    rw [add_comm, kCommutator_add_algebraMap_right, kCommutator_three_of_sq_eq_zero A hN]

end Lemma23

/-! ### 4. Additivity modulo scalars and preservation of `\mathbb{F}I + \mathcal{N}_2(\mathcal{A})`
(Steps 1–2) -/

section StepsOneTwo

/-- **Step 1**: For any surjective strong `3`-commutativity preserver `Φ : 𝒜 → 𝒜` and any
`A, B : 𝒜`, `Φ (A + B) - Φ A - Φ B = algebraMap 𝕜 𝒜 c` for some scalar `c : 𝕜`. -/
theorem step_1
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    (A B : 𝒜) :
    ∃ c : 𝕜, Φ (A + B) = Φ A + Φ B + algebraMap 𝕜 𝒜 c := by
  have hcomm : ∀ P : 𝒜, IsRankOneIdempotent (P : X →L[𝕜] X) →
      kCommutator (Φ (A + B) - Φ A - Φ B) P 3 = 0 := by
    intro P _
    obtain ⟨T, rfl⟩ := hsurj P
    rw [kCommutator_sub_left, kCommutator_sub_left,
      hΦ (A + B) T, hΦ A T, hΦ B T, kCommutator_add_left]
    abel
  obtain ⟨c, hc⟩ := lemma_2_2 h𝒜 (Φ (A + B) - Φ A - Φ B) hcomm
  exact ⟨c, by rw [← hc]; abel⟩

/-- **Step 2 (scalar multiples of identity)**: Any surjective strong `3`-commutativity preserver
`Φ : 𝒜 → 𝒜` maps `Set.range (algebraMap 𝕜 𝒜)` bijectively onto itself. -/
theorem step_2_center
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ) :
    (∀ lam : 𝕜, ∃ mu : 𝕜, Φ (algebraMap 𝕜 𝒜 lam) = algebraMap 𝕜 𝒜 mu) ∧
      (∀ mu : 𝕜, ∃ lam : 𝕜, Φ (algebraMap 𝕜 𝒜 lam) = algebraMap 𝕜 𝒜 mu) := by
  refine ⟨fun lam ↦ ?_, fun mu ↦ ?_⟩
  · refine lemma_2_2 h𝒜 (Φ (algebraMap 𝕜 𝒜 lam)) fun P _ ↦ ?_
    obtain ⟨T, rfl⟩ := hsurj P
    rw [hΦ (algebraMap 𝕜 𝒜 lam) T]
    have h0 : (0 : 𝒜) + algebraMap 𝕜 𝒜 lam = algebraMap 𝕜 𝒜 lam := zero_add _
    rw [← h0, kCommutator_add_algebraMap_left _ _ _ (by decide), kCommutator_zero_left]
  · obtain ⟨B, hB⟩ := hsurj (algebraMap 𝕜 𝒜 mu)
    obtain ⟨lam, rfl⟩ := lemma_2_2 h𝒜 B (fun P _ ↦ by
      rw [← hΦ B P, hB]
      have h0 : (0 : 𝒜) + algebraMap 𝕜 𝒜 mu = algebraMap 𝕜 𝒜 mu := zero_add _
      rw [← h0, kCommutator_add_algebraMap_left _ _ _ (by decide), kCommutator_zero_left])
    exact ⟨lam, hB⟩

/-- **Step 2 (`\mathbb{F}I + \mathcal{N}_2(\mathcal{A})` invariance)**: For any surjective strong
`3`-commutativity preserver `Φ : 𝒜 → 𝒜` over characteristic zero and any `S : 𝒜`, `Φ S` lies in
`\mathbb{F}I + \mathcal{N}_2(\mathcal{A})` if and only if `S` lies in
`\mathbb{F}I + \mathcal{N}_2(\mathcal{A})`. -/
theorem step_2_squareZero
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    (S : 𝒜) :
    (∃ (mu : 𝕜) (M : 𝒜), M ∈ squareZeroSet 𝒜 ∧ Φ S = algebraMap 𝕜 𝒜 mu + M) ↔
      ∃ (lam : 𝕜) (N : 𝒜), N ∈ squareZeroSet 𝒜 ∧ S = algebraMap 𝕜 𝒜 lam + N := by
  rw [← lemma_2_3 h𝒜 (Φ S), ← lemma_2_3 h𝒜 S]
  refine ⟨fun h A ↦ ?_, fun h B ↦ ?_⟩
  · rw [← hΦ A S]
    exact h (Φ A)
  · obtain ⟨A, rfl⟩ := hsurj B
    rw [hΦ A S]
    exact h A

end StepsOneTwo

end Papers.arxiv_1601_06336

end
