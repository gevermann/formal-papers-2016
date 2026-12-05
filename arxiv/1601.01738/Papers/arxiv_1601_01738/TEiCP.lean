module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Gaohang Yu, Yisheng Song, Yi Xu, and Zefeng Yu, "Spectral projected gradient
methods for generalized tensor eigenvalue complementarity problem",
arXiv:1601.01738v1 (2016-01-07), https://arxiv.org/abs/1601.01738v1.
Original paper copyright (c) 2016 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, examples, and proofs
translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity
public import PaperLib.Optimization.Complementarity.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Tensor Eigenvalue Complementarity Problems, Semi-Symmetrization, and Principal Sub-Tensors

Formalization of the foundational definitions and structural characterizations of the generalized
tensor eigenvalue complementarity problem (TEiCP) from Yu–Song–Xu–Yu (`arXiv:1601.01738v1`,
Sections 1 and 2, lines 1–901 of `ProjectedGradientmethods.tex`).

## Main declarations

* **Symmetrization & CPZ Z-Identity Tensor**:
  `symmetrize`, `isSymmetric_symmetrize`,
  `symmetrize_eq_self`, `homogForm_symmetrize`,
  `cpzIdentityRaw`, `cpzIdentityTensor`,
  `isSymmetric_cpzIdentityTensor`, `homogForm_cpzIdentityTensor`,
  `vecContract_cpzIdentityTensor`, `isPosDef_cpzIdentityTensor`,
  `isStrictlyCopositive_cpzIdentityTensor`.
* **Generalized Eigenpairs & Specializations**:
  `IsGeneralizedEigenpair`, `IsGeneralizedEigenpair.smul`,
  `IsGeneralizedEigenpair.homogForm_eq`,
  `IsGeneralizedEigenpair.eq_rayleigh_of_ne_zero`,
  `isZEigenpair_iff_isGeneralizedEigenpair`,
  `isZEigenvalue_iff_exists_isGeneralizedEigenpair`,
  `isHEigenpair_iff_isGeneralizedEigenpair`.
* **TEiCP & Pareto Eigenpairs**:
  `IsTEiCPSolution`, `isTEiCPSolution_iff_isNCPSolution`,
  `IsTEiCPSolution.smul`, `IsTEiCPSolution.homogForm_eq`,
  `IsTEiCPSolution.eq_div_of_homogForm_ne_zero`,
  `teicpSolutionSet`, `teicpEigenvalueSet`,
  `mem_teicpEigenvalueSet_iff_l2UnitSphere`,
  `IsParetoZEigenpair`, `IsParetoHEigenpair`,
  `isParetoZEigenpair_iff_of_mem_l2UnitSphere`,
  `exists_isParetoZEigenpair_iff_l2UnitSphere`,
  `isParetoHEigenpair_iff_powVec`,
  `isParetoHEigenpair_iff_of_mem_lpNonnegSphere`,
  `exists_isParetoHEigenpair_iff_lpNonnegSphere`,
  `exists_isParetoHEigenpair_iff_l2UnitSphere`.
* **Semi-Symmetrization & Uniqueness**:
  `IsSemiSymmetric`, `semiSymmetrize`,
  `isSemiSymmetric_semiSymmetrize`, `IsSymmetric.isSemiSymmetric`,
  `IsSemiSymmetric.semiSymmetrize_eq`, `vecContract_semiSymmetrize`,
  `eq_of_isSymmetric_homogForm_eq`, `eq_semiSymmetrize_of_vecContract_eq`,
  `teicpSolutionSet_semiSymmetrize`, `teicpEigenvalueSet_semiSymmetrize`.
* **Principal Sub-Tensors & Active-Support Decomposition**:
  `principalSubtensor`, `principalSubvec`,
  `restrictedRowContract`, `vecContract_principalSubtensor`,
  `vecContract_eq_restrictedRowContract_of_eq_zero`,
  `isTEiCPSolution_iff_exists_principalSubtensor`.
* **Non-Vacuity and Separation Witnesses on `Fin 2`**:
  `exists_isTEiCPSolution_fin2`, `exists_not_isTEiCPSolution_fin2`,
  `exists_isSemiSymmetric_not_isSymmetric_fin2`,
  `exists_isParetoZEigenpair_fin2`, `exists_isParetoHEigenpair_fin2`.

## Source correspondence

* `ProjectedGradientmethods.tex` (Section 1 & Section 2,
  lines 114–173):
  - Eq. `(1)` (lines 114–135) -> `IsGeneralizedEigenpair`,
    `cpzIdentityTensor`, `isZEigenpair_iff_isGeneralizedEigenpair`,
    `isHEigenpair_iff_isGeneralizedEigenpair`.
  - Eq. `(2)` and $\sigma(\mathcal{A}, \mathcal{B})$ (lines 140–154, 170–172) ->
    `IsTEiCPSolution`, `teicpSolutionSet`, `teicpEigenvalueSet`, `IsParetoZEigenpair`,
    `IsParetoHEigenpair`, `IsTEiCPSolution.smul`, unit-sphere characterizations.
  - Principal sub-tensor and Proposition 1 (lines 158, 162–166) -> `principalSubtensor`,
    `principalSubvec`, `restrictedRowContract`, `isTEiCPSolution_iff_exists_principalSubtensor`.
  - Semi-symmetrization and uniqueness (line 172) -> `IsSemiSymmetric`, `semiSymmetrize`,
    `vecContract_semiSymmetrize`, `eq_semiSymmetrize_of_vecContract_eq`,
    `teicpSolutionSet_semiSymmetrize`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

open CubicTensor

namespace Papers.arxiv_1601_01738

/-! ### Private combinatorial and analytic helpers -/

private def permIdxEquiv {m n : ℕ} (π : Equiv.Perm (Fin m)) :
    (Fin m → Fin n) ≃ (Fin m → Fin n) where
  toFun := (· ∘ π)
  invFun := (· ∘ π.symm)
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp

private def evenFinSumEquiv {m : ℕ} (hm : Even m) : Fin (m / 2) ⊕ Fin (m / 2) ≃ Fin m where
  toFun
    | Sum.inl r => ⟨2 * r.1, by have := r.isLt; omega⟩
    | Sum.inr r => ⟨2 * r.1 + 1, by have := r.isLt; have := hm.two_dvd; omega⟩
  invFun t :=
    if t.1 % 2 = 0 then Sum.inl ⟨t.1 / 2, by have := t.isLt; have := hm.two_dvd; omega⟩
    else Sum.inr ⟨t.1 / 2, by have := t.isLt; have := hm.two_dvd; omega⟩
  left_inv u := by
    cases u with
    | inl r =>
      have hr := r.isLt
      simp only [Nat.mul_mod_right, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    | inr r =>
      have hr := r.isLt
      simp only [show (2 * r.1 + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  right_inv t := by
    have ht := t.isLt
    by_cases h : t.1 % 2 = 0
    · simp only [h, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceIte]; exact Fin.ext (by dsimp; omega)

private def evenIdxPairEquiv {m n : ℕ} (hm : Even m) :
    (Fin (m / 2) → Fin n) × (Fin (m / 2) → Fin n) ≃ (Fin m → Fin n) where
  toFun p := Sum.elim p.1 p.2 ∘ (evenFinSumEquiv hm).symm
  invFun idx :=
    (fun r ↦ idx ⟨2 * r.1, by have := r.isLt; omega⟩,
     fun r ↦ idx ⟨2 * r.1 + 1, by have := r.isLt; have := hm.two_dvd; omega⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
    · exact congrArg (Sum.elim a b) ((evenFinSumEquiv hm).symm_apply_apply (Sum.inl r))
    · exact congrArg (Sum.elim a b) ((evenFinSumEquiv hm).symm_apply_apply (Sum.inr r))
  right_inv idx := by
    funext t
    have ht := (evenFinSumEquiv hm).apply_symm_apply t
    cases h : (evenFinSumEquiv hm).symm t with
    | inl r =>
      simp only [Function.comp_apply, h, Sum.elim_inl]
      rw [h] at ht; rw [← ht]; rfl
    | inr r =>
      simp only [Function.comp_apply, h, Sum.elim_inr]
      rw [h] at ht; rw [← ht]; rfl

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_dot_self {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y ⬝ᵥ y)
      ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2)
      ((2 : ℝ) • ∑ i : Fin n, (x i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_coord i x).pow 2).congr_fderiv ?_
    ext v; simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [show (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2) = fun y ↦ y ⬝ᵥ y from
    funext fun y ↦ by simp [dotProduct, sq]] at hsum
  exact hsum

private lemma dot_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i, hi⟩ := hne
  rw [show x ⬝ᵥ x = ∑ j : Fin n, x j ^ 2 by simp [dotProduct, sq]]
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma zNormalize_mem_l2UnitSphere {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    (Real.sqrt (x ⬝ᵥ x))⁻¹ • x ∈ l2UnitSphere n := by
  have hpos := dot_self_pos_of_ne_zero hx
  rw [mem_l2UnitSphere_iff, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hmul : (Real.sqrt (x ⬝ᵥ x))⁻¹ * ((Real.sqrt (x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ x)) =
      (Real.sqrt (x ⬝ᵥ x) ^ 2)⁻¹ * (x ⬝ᵥ x) := by ring
  rw [hmul, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-! ### Section 1: Symmetrization and the Chang–Pearson–Zhang Z-identity tensor -/

section Symmetrization
variable {m n : ℕ}

/-- Mode symmetrization of a cubic tensor, averaging entries over all permutations of modes. -/
noncomputable def symmetrize (A : CubicTensor m n ℝ) : CubicTensor m n ℝ :=
  (Nat.factorial m : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin m), fun idx ↦ A (idx ∘ π)

theorem symmetrize_def (A : CubicTensor m n ℝ) :
    symmetrize A =
      (Nat.factorial m : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin m), fun idx ↦ A (idx ∘ π) := rfl

@[simp, grind =] theorem symmetrize_apply (A : CubicTensor m n ℝ) (idx : Fin m → Fin n) :
    symmetrize A idx = (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), A (idx ∘ π) := by
  simp [symmetrize]

/-- The mode symmetrization `symmetrize A` is symmetric. -/
theorem isSymmetric_symmetrize (A : CubicTensor m n ℝ) : (symmetrize A).IsSymmetric := by
  rw [isSymmetric_iff]; intro σ idx
  simp only [symmetrize_apply]
  congr 1
  have hcomp : (fun π : Equiv.Perm (Fin m) ↦ A ((idx ∘ σ) ∘ π)) =
      fun π : Equiv.Perm (Fin m) ↦ A (idx ∘ ⇑((Equiv.mulLeft σ) π)) := by
    funext π; rfl
  rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π ↦ A (idx ∘ π))

/-- Symmetrizing an already symmetric cubic tensor leaves it unchanged. -/
theorem symmetrize_eq_self {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    symmetrize A = A := by
  funext idx; rw [symmetrize_apply]
  have hterm : ∑ π : Equiv.Perm (Fin m), A (idx ∘ π) = (Nat.factorial m : ℝ) * A idx := by
    simp only [hA _ idx, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hterm, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

/-- Mode symmetrization preserves the homogeneous polynomial `homogForm`. -/
theorem homogForm_symmetrize (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (symmetrize A).homogForm x = A.homogForm x := by
  rw [homogForm_def, homogForm_def]
  simp_rw [symmetrize_apply, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hpi (π : Equiv.Perm (Fin m)) :
      (∑ idx : Fin m → Fin n, A (idx ∘ π) * ∏ k : Fin m, x (idx k)) =
        ∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, x (jdx k) := by
    rw [← Equiv.sum_comp (permIdxEquiv π.symm)]
    refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    have hcomp : permIdxEquiv π.symm jdx ∘ π = jdx := by
      funext k; simp [permIdxEquiv]
    rw [hcomp]; congr 1
    exact Equiv.prod_comp π.symm (fun k ↦ x (jdx k))
  simp_rw [hpi, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

/-- Unsymmetrized indicator tensor whose symmetrization defines the CPZ Z-identity tensor. -/
def cpzIdentityRaw (m n : ℕ) : CubicTensor m n ℝ :=
  fun idx ↦ if Even m ∧ ∀ r : Fin (m / 2),
      idx ⟨2 * r.1, by have := r.isLt; omega⟩ =
        idx ⟨2 * r.1 + 1, by have := r.isLt; omega⟩
    then 1 else 0

theorem cpzIdentityRaw_def (m n : ℕ) :
    cpzIdentityRaw m n = fun idx ↦ if Even m ∧ ∀ r : Fin (m / 2),
      idx ⟨2 * r.1, by have := r.isLt; omega⟩ =
        idx ⟨2 * r.1 + 1, by have := r.isLt; omega⟩
    then 1 else 0 := rfl

@[simp, grind =] theorem cpzIdentityRaw_apply (m n : ℕ) (idx : Fin m → Fin n) :
    cpzIdentityRaw m n idx = if Even m ∧ ∀ r : Fin (m / 2),
      idx ⟨2 * r.1, by have := r.isLt; omega⟩ =
        idx ⟨2 * r.1 + 1, by have := r.isLt; omega⟩
    then 1 else 0 := rfl

/-- The symmetric Chang–Pearson–Zhang (CPZ) Z-identity tensor of order `m` and dimension `n`. -/
noncomputable def cpzIdentityTensor (m n : ℕ) : CubicTensor m n ℝ :=
  symmetrize (cpzIdentityRaw m n)

theorem cpzIdentityTensor_def (m n : ℕ) :
    cpzIdentityTensor m n = symmetrize (cpzIdentityRaw m n) := rfl

@[simp, grind =] theorem cpzIdentityTensor_apply (m n : ℕ) (idx : Fin m → Fin n) :
    cpzIdentityTensor m n idx = (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
      if Even m ∧ ∀ r : Fin (m / 2),
        idx (π ⟨2 * r.1, by have := r.isLt; omega⟩) =
          idx (π ⟨2 * r.1 + 1, by have := r.isLt; omega⟩)
      then (1 : ℝ) else 0 := by
  rw [cpzIdentityTensor_def, symmetrize_apply]
  simp only [cpzIdentityRaw_apply, Function.comp_apply]

/-- The CPZ Z-identity tensor is symmetric for every order `m` and dimension `n`. -/
theorem isSymmetric_cpzIdentityTensor (m n : ℕ) :
    (cpzIdentityTensor m n).IsSymmetric :=
  isSymmetric_symmetrize _

/-- For even `m`, the homogeneous form of `cpzIdentityTensor m n` is `(x ⬝ᵥ x) ^ (m / 2)`. -/
theorem homogForm_cpzIdentityTensor (hm_even : Even m) (x : Fin n → ℝ) :
    (cpzIdentityTensor m n).homogForm x = (x ⬝ᵥ x) ^ (m / 2) := by
  rw [cpzIdentityTensor_def, homogForm_symmetrize, homogForm_def]
  rw [← Equiv.sum_comp (evenIdxPairEquiv hm_even), Fintype.sum_prod_type]
  have hterm (a b : Fin (m / 2) → Fin n) :
      cpzIdentityRaw m n (evenIdxPairEquiv hm_even (a, b)) *
        ∏ k : Fin m, x (evenIdxPairEquiv hm_even (a, b) k) =
      if b = a then (∏ r : Fin (m / 2), x (a r) * x (a r)) else 0 := by
    have hraw : cpzIdentityRaw m n (evenIdxPairEquiv hm_even (a, b)) =
        if b = a then (1 : ℝ) else 0 := by
      rw [cpzIdentityRaw_apply]
      have hiff : (Even m ∧ ∀ r : Fin (m / 2),
          evenIdxPairEquiv hm_even (a, b) ⟨2 * r.1, by have := r.isLt; omega⟩ =
            evenIdxPairEquiv hm_even (a, b) ⟨2 * r.1 + 1, by have := r.isLt; omega⟩) ↔
          b = a := by
        simp only [hm_even, true_and]
        have h1 (r : Fin (m / 2)) :
            evenIdxPairEquiv hm_even (a, b) ⟨2 * r.1, by have := r.isLt; omega⟩ = a r := by
          have := (evenIdxPairEquiv hm_even).left_inv (a, b)
          exact congrFun (congrArg Prod.fst this) r
        have h2 (r : Fin (m / 2)) :
            evenIdxPairEquiv hm_even (a, b) ⟨2 * r.1 + 1, by have := r.isLt; omega⟩ = b r := by
          have := (evenIdxPairEquiv hm_even).left_inv (a, b)
          exact congrFun (congrArg Prod.snd this) r
        simp_rw [h1, h2]
        exact ⟨fun h ↦ funext fun r ↦ (h r).symm, fun h r ↦ (congrFun h r).symm⟩
      simp only [hiff]
    rw [hraw]
    split_ifs with hba
    · subst hba; rw [one_mul]
      have hprod : ∏ k : Fin m, x (evenIdxPairEquiv hm_even (b, b) k) =
          ∏ u : Fin (m / 2) ⊕ Fin (m / 2), x (Sum.elim b b u) := by
        change ∏ k : Fin m, x (Sum.elim b b ((evenFinSumEquiv hm_even).symm k)) = _
        exact Equiv.prod_comp (evenFinSumEquiv hm_even).symm (fun u ↦ x (Sum.elim b b u))
      rw [hprod, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by simp
    · rw [zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hps : (∑ a : Fin (m / 2) → Fin n, ∏ r : Fin (m / 2), x (a r) * x (a r)) =
      ∏ _r : Fin (m / 2), ∑ i : Fin n, x i * x i := by
    simpa [Fintype.piFinset_univ] using (Fintype.prod_sum fun (_ : Fin (m / 2)) (i : Fin n) ↦
      x i * x i).symm
  rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- For even `m ≥ 2`, the vector contraction of `cpzIdentityTensor m n` at `x` is
`(x ⬝ᵥ x) ^ (m / 2 - 1) • x`. -/
theorem vecContract_cpzIdentityTensor (hm_even : Even m) (hm : 2 ≤ m) (x : Fin n → ℝ) :
    (cpzIdentityTensor m n).vecContract x = (x ⬝ᵥ x) ^ (m / 2 - 1) • x := by
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  have h1 : HasFDerivAt (cpzIdentityTensor m n).homogForm
      ((cpzIdentityTensor m n).homogFormFDeriv x) x :=
    (isSymmetric_cpzIdentityTensor m n).hasFDerivAt_homogForm hm0 x
  have hfun : (cpzIdentityTensor m n).homogForm = fun y ↦ (y ⬝ᵥ y) ^ (m / 2) :=
    funext (homogForm_cpzIdentityTensor hm_even)
  rw [hfun] at h1
  have h2 := (hasFDerivAt_dot_self x).pow (m / 2)
  have hdf := h1.unique h2
  funext i
  have hv := DFunLike.congr_fun hdf (Pi.single i (1 : ℝ))
  simp only [homogFormFDeriv_apply, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct_single, mul_one,
    nsmul_eq_mul] at hv
  have hsum : (∑ j : Fin n, x j * Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j) = x i := by
    change x ⬝ᵥ Pi.single i (1 : ℝ) = x i
    simp [dotProduct_single]
  rw [hsum] at hv
  have hcast : ((m / 2 : ℕ) : ℝ) * 2 = (m : ℝ) := by
    have hm2 : 2 * (m / 2) = m := Nat.mul_div_cancel' hm_even.two_dvd
    have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hmul : (m : ℝ) * (cpzIdentityTensor m n).vecContract x i =
      (m : ℝ) * ((x ⬝ᵥ x) ^ (m / 2 - 1) * x i) := by
    calc (m : ℝ) * (cpzIdentityTensor m n).vecContract x i
        = ((m / 2 : ℕ) : ℝ) * (x ⬝ᵥ x) ^ (m / 2 - 1) * (2 * x i) := hv
      _ = (((m / 2 : ℕ) : ℝ) * 2) * ((x ⬝ᵥ x) ^ (m / 2 - 1) * x i) := by ring
      _ = (m : ℝ) * ((x ⬝ᵥ x) ^ (m / 2 - 1) * x i) := by rw [hcast]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm0.ne') hmul

/-- For even `m ≥ 2`, the CPZ Z-identity tensor `cpzIdentityTensor m n` is positive definite. -/
theorem isPosDef_cpzIdentityTensor (hm_even : Even m) (hm : 2 ≤ m) :
    (cpzIdentityTensor m n).IsPosDef := by
  rw [isPosDef_iff]; intro x hx
  rw [← dotProduct_vecContract (Nat.zero_lt_two.trans_le hm),
    vecContract_cpzIdentityTensor hm_even hm, dotProduct_smul, smul_eq_mul]
  have hpos := dot_self_pos_of_ne_zero hx
  exact mul_pos (pow_pos hpos _) hpos

/-- For even `m ≥ 2`, the CPZ Z-identity tensor `cpzIdentityTensor m n` is strictly
copositive. -/
theorem isStrictlyCopositive_cpzIdentityTensor (hm_even : Even m) (hm : 2 ≤ m) :
    (cpzIdentityTensor m n).IsStrictlyCopositive :=
  (isPosDef_cpzIdentityTensor hm_even hm).isStrictlyCopositive

end Symmetrization

/-! ### Section 2: Generalized eigenpairs and Z- and H-eigenpair specializations -/

section GeneralizedEigenpair
variable {m n : ℕ}

/-- `(lam, x)` is a generalized eigenpair of `(A, B)` if `x ≠ 0` and
`A.vecContract x = lam • B.vecContract x`. -/
def IsGeneralizedEigenpair (A B : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ A.vecContract x = lam • B.vecContract x

theorem isGeneralizedEigenpair_def (A B : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsGeneralizedEigenpair A B lam x =
      (x ≠ 0 ∧ A.vecContract x = lam • B.vecContract x) := rfl

@[simp, grind =] theorem isGeneralizedEigenpair_iff (A B : CubicTensor m n ℝ)
    (lam : ℝ) (x : Fin n → ℝ) :
    IsGeneralizedEigenpair A B lam x ↔
      x ≠ 0 ∧ A.vecContract x = lam • B.vecContract x := Iff.rfl

/-- The eigenvector of a generalized eigenpair is nonzero. -/
theorem IsGeneralizedEigenpair.ne_zero {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsGeneralizedEigenpair A B lam x) : x ≠ 0 := h.1

/-- The vector contraction equation `A.vecContract x = lam • B.vecContract x` of a
generalized eigenpair. -/
theorem IsGeneralizedEigenpair.vecContract_eq {A B : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : IsGeneralizedEigenpair A B lam x) :
    A.vecContract x = lam • B.vecContract x := h.2

/-- Nonzero scalar multiples of a generalized eigenvector remain generalized eigenvectors for the
same generalized eigenvalue. -/
theorem IsGeneralizedEigenpair.smul {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    {c : ℝ} (hc : c ≠ 0) (h : IsGeneralizedEigenpair A B lam x) :
    IsGeneralizedEigenpair A B lam (c • x) :=
  ⟨smul_ne_zero hc h.1, by rw [vecContract_smul, vecContract_smul, h.2, smul_comm]⟩

/-- Contracting `A.vecContract x = lam • B.vecContract x` against `x` yields
`A.homogForm x = lam * B.homogForm x` for `0 < m`. -/
theorem IsGeneralizedEigenpair.homogForm_eq (hm : 0 < m) {A B : CubicTensor m n ℝ}
    {lam : ℝ} {x : Fin n → ℝ} (h : IsGeneralizedEigenpair A B lam x) :
    A.homogForm x = lam * B.homogForm x := by
  rw [← dotProduct_vecContract hm, ← dotProduct_vecContract hm, h.2, dotProduct_smul,
    smul_eq_mul]

/-- Generalized Rayleigh quotient identity when `B.homogForm x ≠ 0` and `0 < m`. -/
theorem IsGeneralizedEigenpair.eq_rayleigh_of_ne_zero (hm : 0 < m) {A B : CubicTensor m n ℝ}
    {lam : ℝ} {x : Fin n → ℝ} (h : IsGeneralizedEigenpair A B lam x)
    (hB : B.homogForm x ≠ 0) : lam = A.homogForm x / B.homogForm x :=
  (eq_div_iff hB).mpr (h.homogForm_eq hm).symm

/-- For even `m ≥ 2`, a Z-eigenpair is a unit-norm generalized eigenpair relative to
`cpzIdentityTensor m n`. -/
theorem isZEigenpair_iff_isGeneralizedEigenpair (hm_even : Even m) (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    A.IsZEigenpair lam x ↔
      x ⬝ᵥ x = 1 ∧ IsGeneralizedEigenpair A (cpzIdentityTensor m n) lam x := by
  rw [isZEigenpair_iff, isGeneralizedEigenpair_iff]
  constructor
  · rintro ⟨hdot, hvec⟩
    have hne : x ≠ 0 := ne_zero_of_mem_l2UnitSphere ((mem_l2UnitSphere_iff).mpr hdot)
    refine ⟨hdot, hne, ?_⟩
    rw [vecContract_cpzIdentityTensor hm_even hm, hdot, one_pow, one_smul]
    exact hvec
  · rintro ⟨hdot, _, hvec⟩
    rw [vecContract_cpzIdentityTensor hm_even hm, hdot, one_pow, one_smul] at hvec
    exact ⟨hdot, hvec⟩

/-- For even `m ≥ 2`, `lam` is a Z-eigenvalue of `A` iff `(A, cpzIdentityTensor m n)` has a
generalized eigenvector for `lam`. -/
theorem isZEigenvalue_iff_exists_isGeneralizedEigenpair (hm_even : Even m) (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (lam : ℝ) :
    A.IsZEigenvalue lam ↔
      ∃ x : Fin n → ℝ, IsGeneralizedEigenpair A (cpzIdentityTensor m n) lam x := by
  rw [isZEigenvalue_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, ((isZEigenpair_iff_isGeneralizedEigenpair hm_even hm A lam x).mp hx).2⟩
  · rintro ⟨x, hx⟩
    have hr : (Real.sqrt (x ⬝ᵥ x))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero hx.ne_zero)).ne'
    have hu := mem_l2UnitSphere_iff.mp (zNormalize_mem_l2UnitSphere hx.ne_zero)
    exact ⟨_, (isZEigenpair_iff_isGeneralizedEigenpair hm_even hm A lam _).mpr
      ⟨hu, hx.smul hr⟩⟩

/-- For `0 < m`, H-eigenpairs of `A` coincide with generalized eigenpairs of `(A, identity m n)`. -/
theorem isHEigenpair_iff_isGeneralizedEigenpair (hm : 0 < m)
    (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    A.IsHEigenpair lam x ↔ IsGeneralizedEigenpair A (identity m n) lam x := by
  rw [isHEigenpair_iff, isGeneralizedEigenpair_iff, vecContract_identity hm]

end GeneralizedEigenpair

/-! ### Section 3: Tensor eigenvalue complementarity problem (TEiCP) and Pareto eigenpairs -/

section TEiCP
variable {m n : ℕ}

/-- `(lam, x)` is a solution to the tensor eigenvalue complementarity problem `TEiCP(A, B)` if
`x ≠ 0`, `x ≥ 0`, `(lam • B.vecContract x - A.vecContract x) ≥ 0`, and
`x ⬝ᵥ (lam • B.vecContract x - A.vecContract x) = 0`. -/
def IsTEiCPSolution (A B : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
    (∀ i, 0 ≤ (lam • B.vecContract x - A.vecContract x) i) ∧
    x ⬝ᵥ (lam • B.vecContract x - A.vecContract x) = 0

theorem isTEiCPSolution_def (A B : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsTEiCPSolution A B lam x =
      (x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
        (∀ i, 0 ≤ (lam • B.vecContract x - A.vecContract x) i) ∧
        x ⬝ᵥ (lam • B.vecContract x - A.vecContract x) = 0) := rfl

@[simp, grind =] theorem isTEiCPSolution_iff (A B : CubicTensor m n ℝ)
    (lam : ℝ) (x : Fin n → ℝ) :
    IsTEiCPSolution A B lam x ↔
      x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
        (∀ i, 0 ≤ (lam • B.vecContract x - A.vecContract x) i) ∧
        x ⬝ᵥ (lam • B.vecContract x - A.vecContract x) = 0 := Iff.rfl

/-- A TEiCP eigenvector is nonzero. -/
theorem IsTEiCPSolution.ne_zero {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsTEiCPSolution A B lam x) : x ≠ 0 := h.1

/-- Every coordinate of a TEiCP eigenvector is nonnegative. -/
theorem IsTEiCPSolution.nonneg {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsTEiCPSolution A B lam x) (i : Fin n) : 0 ≤ x i := h.2.1 i

/-- Every coordinate of the dual residual `lam • B.vecContract x - A.vecContract x` is
nonnegative. -/
theorem IsTEiCPSolution.dual_nonneg {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsTEiCPSolution A B lam x) (i : Fin n) :
    0 ≤ (lam • B.vecContract x - A.vecContract x) i := h.2.2.1 i

/-- Orthogonality of `x` and `lam • B.vecContract x - A.vecContract x` for a TEiCP solution. -/
theorem IsTEiCPSolution.dotProduct_eq_zero {A B : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : IsTEiCPSolution A B lam x) :
    x ⬝ᵥ (lam • B.vecContract x - A.vecContract x) = 0 := h.2.2.2

/-- Exact equivalence between `IsTEiCPSolution` and a nonzero solution of the nonlinear
complementarity problem `NCP(v ↦ lam • B.vecContract v - A.vecContract v)`. -/
theorem isTEiCPSolution_iff_isNCPSolution (A B : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsTEiCPSolution A B lam x ↔
      x ≠ 0 ∧ Complementarity.IsNCPSolution (fun v ↦ lam • B.vecContract v - A.vecContract v) x :=
  and_congr_right fun _ ↦ (Complementarity.isNCPSolution_iff_dotProduct_eq_zero
    (f := fun v ↦ lam • B.vecContract v - A.vecContract v) (x := x)).symm

/-- Componentwise complementarity product vanishes at each coordinate of a TEiCP solution. -/
theorem IsTEiCPSolution.mul_eq_zero {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsTEiCPSolution A B lam x) (i : Fin n) :
    x i * (lam • B.vecContract x - A.vecContract x) i = 0 :=
  ((isTEiCPSolution_iff_isNCPSolution A B lam x).mp h).2.mul_eq_zero i

/-- Positive cone invariance: if `(lam, x)` solves `TEiCP(A, B)` and `0 < s`, then `(lam, s • x)`
also solves `TEiCP(A, B)`. -/
theorem IsTEiCPSolution.smul {A B : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    {s : ℝ} (hs : 0 < s) (h : IsTEiCPSolution A B lam x) :
    IsTEiCPSolution A B lam (s • x) := by
  have hres : lam • B.vecContract (s • x) - A.vecContract (s • x) =
      s ^ (m - 1) • (lam • B.vecContract x - A.vecContract x) := by
    rw [vecContract_smul, vecContract_smul, smul_comm lam, ← smul_sub]
  refine ⟨smul_ne_zero hs.ne' h.ne_zero, fun i ↦ mul_nonneg hs.le (h.nonneg i), ?_, ?_⟩
  · intro i; rw [hres, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (pow_nonneg hs.le _) (h.dual_nonneg i)
  · rw [hres, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      h.dotProduct_eq_zero, mul_zero, mul_zero]

/-- Homogeneous-form eigenvalue relation `A.homogForm x = lam * B.homogForm x` for any TEiCP
solution when `0 < m`. -/
theorem IsTEiCPSolution.homogForm_eq (hm : 0 < m) {A B : CubicTensor m n ℝ} {lam : ℝ}
    {x : Fin n → ℝ} (h : IsTEiCPSolution A B lam x) :
    A.homogForm x = lam * B.homogForm x := by
  have hdot := h.dotProduct_eq_zero
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_vecContract hm,
    dotProduct_vecContract hm] at hdot
  linarith

/-- Rayleigh quotient formula `lam = A.homogForm x / B.homogForm x` for a TEiCP solution when
`0 < m` and `B.homogForm x ≠ 0`. -/
theorem IsTEiCPSolution.eq_div_of_homogForm_ne_zero (hm : 0 < m) {A B : CubicTensor m n ℝ}
    {lam : ℝ} {x : Fin n → ℝ} (h : IsTEiCPSolution A B lam x) (hB : B.homogForm x ≠ 0) :
    lam = A.homogForm x / B.homogForm x :=
  (eq_div_iff hB).mpr (h.homogForm_eq hm).symm

/-- The solution set `\sigma(A, B)` of `TEiCP(A, B)`. -/
def teicpSolutionSet (A B : CubicTensor m n ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | IsTEiCPSolution A B p.1 p.2}

theorem teicpSolutionSet_def (A B : CubicTensor m n ℝ) :
    teicpSolutionSet A B = {p | IsTEiCPSolution A B p.1 p.2} := rfl

@[simp, grind =] theorem mem_teicpSolutionSet_iff (A B : CubicTensor m n ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    p ∈ teicpSolutionSet A B ↔ IsTEiCPSolution A B p.1 p.2 := Iff.rfl

/-- The set of Pareto eigenvalues of `(A, B)`, i.e., scalars `lam` admitting a TEiCP eigenvector. -/
def teicpEigenvalueSet (A B : CubicTensor m n ℝ) : Set ℝ :=
  {lam | ∃ x : Fin n → ℝ, IsTEiCPSolution A B lam x}

theorem teicpEigenvalueSet_def (A B : CubicTensor m n ℝ) :
    teicpEigenvalueSet A B = {lam | ∃ x : Fin n → ℝ, IsTEiCPSolution A B lam x} := rfl

@[simp, grind =] theorem mem_teicpEigenvalueSet_iff (A B : CubicTensor m n ℝ) (lam : ℝ) :
    lam ∈ teicpEigenvalueSet A B ↔ ∃ x : Fin n → ℝ, IsTEiCPSolution A B lam x := Iff.rfl

/-- Normalization to the Euclidean unit sphere: `lam ∈ teicpEigenvalueSet A B` iff `TEiCP(A, B)`
admits a solution on `l2UnitSphere n`. -/
theorem mem_teicpEigenvalueSet_iff_l2UnitSphere (A B : CubicTensor m n ℝ) (lam : ℝ) :
    lam ∈ teicpEigenvalueSet A B ↔ ∃ x ∈ l2UnitSphere n, IsTEiCPSolution A B lam x := by
  rw [mem_teicpEigenvalueSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  have hs : 0 < (Real.sqrt (x ⬝ᵥ x))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero hx.ne_zero))
  exact ⟨_, zNormalize_mem_l2UnitSphere hx.ne_zero, hx.smul hs⟩

/-- `(lam, x)` is a Pareto Z-eigenpair of `A` if it solves `TEiCP(A, cpzIdentityTensor m n)`. -/
def IsParetoZEigenpair (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  IsTEiCPSolution A (cpzIdentityTensor m n) lam x

theorem isParetoZEigenpair_def (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsParetoZEigenpair A lam x = IsTEiCPSolution A (cpzIdentityTensor m n) lam x := rfl

@[simp, grind =] theorem isParetoZEigenpair_iff (A : CubicTensor m n ℝ) (lam : ℝ)
    (x : Fin n → ℝ) :
    IsParetoZEigenpair A lam x ↔ IsTEiCPSolution A (cpzIdentityTensor m n) lam x := Iff.rfl

/-- `(lam, x)` is a Pareto H-eigenpair of `A` if it solves `TEiCP(A, identity m n)`. -/
def IsParetoHEigenpair (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  IsTEiCPSolution A (identity m n) lam x

theorem isParetoHEigenpair_def (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsParetoHEigenpair A lam x = IsTEiCPSolution A (identity m n) lam x := rfl

@[simp, grind =] theorem isParetoHEigenpair_iff (A : CubicTensor m n ℝ) (lam : ℝ)
    (x : Fin n → ℝ) :
    IsParetoHEigenpair A lam x ↔ IsTEiCPSolution A (identity m n) lam x := Iff.rfl

/-- Unit-sphere characterization of Pareto Z-eigenpairs for even `m ≥ 2` on `l2UnitSphere n`. -/
theorem isParetoZEigenpair_iff_of_mem_l2UnitSphere (hm_even : Even m) (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (lam : ℝ) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) :
    IsParetoZEigenpair A lam x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (lam • x - A.vecContract x) i) ∧
        x ⬝ᵥ (lam • x - A.vecContract x) = 0 := by
  have hne : x ≠ 0 := ne_zero_of_mem_l2UnitSphere hx
  have hdot : x ⬝ᵥ x = 1 := mem_l2UnitSphere_iff.mp hx
  rw [isParetoZEigenpair_iff, isTEiCPSolution_iff, vecContract_cpzIdentityTensor hm_even hm,
    hdot, one_pow, one_smul]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hne, h⟩⟩

/-- Existence of a Pareto Z-eigenvector for `lam` reduces to the nonnegative Euclidean unit
sphere when `m ≥ 2` is even. -/
theorem exists_isParetoZEigenpair_iff_l2UnitSphere (hm_even : Even m) (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (lam : ℝ) :
    (∃ x : Fin n → ℝ, IsParetoZEigenpair A lam x) ↔
      ∃ x ∈ l2UnitSphere n,
        (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (lam • x - A.vecContract x) i) ∧
          x ⬝ᵥ (lam • x - A.vecContract x) = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : ∃ y ∈ l2UnitSphere n, IsTEiCPSolution A (cpzIdentityTensor m n) lam y :=
      (mem_teicpEigenvalueSet_iff_l2UnitSphere A (cpzIdentityTensor m n) lam).mp ⟨x, hx⟩
    obtain ⟨y, hy, hy_sol⟩ := hx'
    exact ⟨y, hy, (isParetoZEigenpair_iff_of_mem_l2UnitSphere hm_even hm A lam hy).mp hy_sol⟩
  · rintro ⟨x, hx, hcond⟩
    exact ⟨x, (isParetoZEigenpair_iff_of_mem_l2UnitSphere hm_even hm A lam hx).mpr hcond⟩

/-- Explicit power-vector characterization of Pareto H-eigenpairs when `0 < m`. -/
theorem isParetoHEigenpair_iff_powVec (hm : 0 < m) (A : CubicTensor m n ℝ) (lam : ℝ)
    (x : Fin n → ℝ) :
    IsParetoHEigenpair A lam x ↔
      x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
        (∀ i, 0 ≤ (lam • powVec (m - 1) x - A.vecContract x) i) ∧
        x ⬝ᵥ (lam • powVec (m - 1) x - A.vecContract x) = 0 := by
  rw [isParetoHEigenpair_iff, isTEiCPSolution_iff, vecContract_identity hm]

/-- On the nonnegative `ℓₘ`-sphere `lpNonnegSphere m n` (`0 < m`), Pareto H-eigenpairs simplify
to dual nonnegativity and orthogonality. -/
theorem isParetoHEigenpair_iff_of_mem_lpNonnegSphere (hm : 0 < m) (A : CubicTensor m n ℝ)
    (lam : ℝ) {x : Fin n → ℝ} (hx : x ∈ lpNonnegSphere m n) :
    IsParetoHEigenpair A lam x ↔
      (∀ i, 0 ≤ (lam • powVec (m - 1) x - A.vecContract x) i) ∧
        x ⬝ᵥ (lam • powVec (m - 1) x - A.vecContract x) = 0 := by
  rw [isParetoHEigenpair_iff_powVec hm]
  have hne : x ≠ 0 := ne_zero_of_mem_lpNonnegSphere hm hx
  have hnn : ∀ i, 0 ≤ x i := (mem_lpNonnegSphere.mp hx).1
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hne, hnn, h⟩⟩

/-- Existence of a Pareto H-eigenvector reduces to `lpNonnegSphere m n` when `0 < m`. -/
theorem exists_isParetoHEigenpair_iff_lpNonnegSphere (hm : 0 < m) (A : CubicTensor m n ℝ)
    (lam : ℝ) :
    (∃ x : Fin n → ℝ, IsParetoHEigenpair A lam x) ↔
      ∃ x ∈ lpNonnegSphere m n, IsParetoHEigenpair A lam x := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  obtain ⟨r, hr, _, hrx⟩ := exists_pos_smul_mem_lpNonnegSphere hm hx.nonneg hx.ne_zero
  exact ⟨r • x, hrx, hx.smul hr⟩

/-- Existence of a Pareto H-eigenvector reduces to `l2UnitSphere n`. -/
theorem exists_isParetoHEigenpair_iff_l2UnitSphere (A : CubicTensor m n ℝ) (lam : ℝ) :
    (∃ x : Fin n → ℝ, IsParetoHEigenpair A lam x) ↔
      ∃ x ∈ l2UnitSphere n, IsParetoHEigenpair A lam x :=
  mem_teicpEigenvalueSet_iff_l2UnitSphere A (identity m n) lam

end TEiCP

/-! ### Section 4: Semi-symmetrization and uniqueness -/

section SemiSymmetrization
variable {m n : ℕ}

private lemma fin_pred_lt {m : ℕ} (k : Fin m) (hk : k.1 ≠ 0) : k.1 - 1 < m - 1 := by
  have := k.isLt; omega

private lemma fin_succ_lt {m : ℕ} (hm : 0 < m) (r : Fin (m - 1)) : r.1 + 1 < m := by
  have := r.isLt; omega

private def extendPermFun {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m - 1)))
    (k : Fin m) : Fin m :=
  if hk : k.1 = 0 then ⟨0, hm⟩ else ⟨(π ⟨k.1 - 1, fin_pred_lt k hk⟩).1 + 1, fin_succ_lt hm _⟩

private lemma extendPermFun_zero {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m - 1))) :
    extendPermFun hm π ⟨0, hm⟩ = ⟨0, hm⟩ := by simp [extendPermFun]

private lemma extendPermFun_val_ne {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m - 1)))
    {k : Fin m} (hk : k.1 ≠ 0) :
    (extendPermFun hm π k).1 = (π ⟨k.1 - 1, fin_pred_lt k hk⟩).1 + 1 := by
  simp [extendPermFun, hk]

private lemma extendPermFun_inv {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m - 1)))
    (k : Fin m) : extendPermFun hm π.symm (extendPermFun hm π k) = k := by
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, hm⟩ := Fin.ext hk
    subst hk0; rw [extendPermFun_zero, extendPermFun_zero]
  · have hk1 : (extendPermFun hm π k).1 ≠ 0 := by
      rw [extendPermFun_val_ne hm π hk]; exact Nat.succ_ne_zero _
    apply Fin.ext
    rw [extendPermFun_val_ne hm π.symm hk1]
    have harg : (⟨(extendPermFun hm π k).1 - 1, fin_pred_lt _ hk1⟩ : Fin (m - 1)) =
        π ⟨k.1 - 1, fin_pred_lt k hk⟩ :=
      Fin.ext (by dsimp; rw [extendPermFun_val_ne hm π hk]; exact Nat.add_sub_cancel _ 1)
    rw [harg, Equiv.symm_apply_apply]
    have hklt := k.isLt; dsimp; omega

private def extendPermZero {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m - 1))) :
    Equiv.Perm (Fin m) where
  toFun := extendPermFun hm π
  invFun := extendPermFun hm π.symm
  left_inv := extendPermFun_inv hm π
  right_inv := fun k ↦ by simpa using extendPermFun_inv hm π.symm k

private lemma extendPermZero_apply {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m - 1)))
    (k : Fin m) :
    extendPermZero hm π k =
      if hk : k.1 = 0 then ⟨0, hm⟩ else
        ⟨(π ⟨k.1 - 1, fin_pred_lt k hk⟩).1 + 1, fin_succ_lt hm _⟩ := rfl

private lemma extendPermZero_zero {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m - 1))) :
    extendPermZero hm π ⟨0, hm⟩ = ⟨0, hm⟩ := extendPermFun_zero hm π

private lemma perm_succ_ne_zero {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m))
    (hσ : σ ⟨0, hm⟩ = ⟨0, hm⟩) (r : Fin (m - 1)) :
    (σ ⟨r.1 + 1, fin_succ_lt hm r⟩).1 ≠ 0 := by
  intro h0
  have hne : σ ⟨r.1 + 1, fin_succ_lt hm r⟩ ≠ ⟨0, hm⟩ := fun h ↦ by
    have hv := congrArg Fin.val (σ.injective (h.trans hσ.symm))
    simp at hv
  exact hne (Fin.ext h0)

private def restrictPermFun {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m))
    (hσ : σ ⟨0, hm⟩ = ⟨0, hm⟩) (r : Fin (m - 1)) : Fin (m - 1) :=
  ⟨(σ ⟨r.1 + 1, fin_succ_lt hm r⟩).1 - 1, fin_pred_lt _ (perm_succ_ne_zero hm σ hσ r)⟩

private lemma restrictPermFun_inv {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m))
    (hσ : σ ⟨0, hm⟩ = ⟨0, hm⟩) (r : Fin (m - 1)) :
    restrictPermFun hm σ.symm ((Equiv.symm_apply_eq σ).mpr hσ.symm)
      (restrictPermFun hm σ hσ r) = r := by
  have hv := perm_succ_ne_zero hm σ hσ r
  have harg : (⟨(restrictPermFun hm σ hσ r).1 + 1,
      fin_succ_lt hm (restrictPermFun hm σ hσ r)⟩ : Fin m) =
      σ ⟨r.1 + 1, fin_succ_lt hm r⟩ :=
    Fin.ext (by dsimp [restrictPermFun]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hv))
  apply Fin.ext
  change (σ.symm ⟨(restrictPermFun hm σ hσ r).1 + 1, _⟩).1 - 1 = r.1
  rw [harg, Equiv.symm_apply_apply]
  rfl

private def restrictPermZero {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m))
    (hσ : σ ⟨0, hm⟩ = ⟨0, hm⟩) : Equiv.Perm (Fin (m - 1)) where
  toFun := restrictPermFun hm σ hσ
  invFun := restrictPermFun hm σ.symm ((Equiv.symm_apply_eq σ).mpr hσ.symm)
  left_inv := restrictPermFun_inv hm σ hσ
  right_inv r := by
    have h := restrictPermFun_inv hm σ.symm ((Equiv.symm_apply_eq σ).mpr hσ.symm) r
    simpa using h

private lemma extendPermZero_restrictPermZero {m : ℕ} (hm : 0 < m)
    (σ : Equiv.Perm (Fin m)) (hσ : σ ⟨0, hm⟩ = ⟨0, hm⟩) :
    extendPermZero hm (restrictPermZero hm σ hσ) = σ := by
  ext k
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, hm⟩ := Fin.ext hk
    subst hk0; rw [extendPermZero_zero, hσ]
  · change (extendPermFun hm (restrictPermZero hm σ hσ) k).1 = (σ k).1
    rw [extendPermFun_val_ne hm _ hk]
    dsimp [restrictPermZero, restrictPermFun]
    have harg : (⟨k.1 - 1 + 1, fin_succ_lt hm ⟨k.1 - 1, fin_pred_lt k hk⟩⟩ : Fin m) = k :=
      Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk))
    rw [harg]
    have hne : σ k ≠ ⟨0, hm⟩ := fun h ↦ hk (congrArg Fin.val (σ.injective (h.trans hσ.symm)))
    have hv : (σ k).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hv)

private lemma extendPermZero_mul {m : ℕ} (hm : 0 < m)
    (π₁ π₂ : Equiv.Perm (Fin (m - 1))) :
    extendPermZero hm (π₁ * π₂) = extendPermZero hm π₁ * extendPermZero hm π₂ := by
  ext k
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, hm⟩ := Fin.ext hk
    subst hk0; simp [Equiv.Perm.mul_apply, extendPermZero_zero]
  · simp [Equiv.Perm.mul_apply, extendPermZero_apply, hk]

private def sliceTensor {k n : ℕ} (A : CubicTensor (k + 1) n ℝ) (i : Fin n) :
    CubicTensor k n ℝ :=
  fun jdx ↦ A (Fin.cons i jdx)

/-- A cubic tensor is semi-symmetric if its entries are invariant under every permutation of its
last `m - 1` modes (fixing mode `0` when `0 < m`). -/
def IsSemiSymmetric (A : CubicTensor m n ℝ) : Prop :=
  ∀ (hm : 0 < m) (π : Equiv.Perm (Fin m)), π ⟨0, hm⟩ = ⟨0, hm⟩ →
    ∀ idx : Fin m → Fin n, A (idx ∘ π) = A idx

theorem isSemiSymmetric_def (A : CubicTensor m n ℝ) :
    IsSemiSymmetric A = (∀ (hm : 0 < m) (π : Equiv.Perm (Fin m)), π ⟨0, hm⟩ = ⟨0, hm⟩ →
      ∀ idx : Fin m → Fin n, A (idx ∘ π) = A idx) := rfl

@[simp, grind =] theorem isSemiSymmetric_iff (A : CubicTensor m n ℝ) :
    IsSemiSymmetric A ↔ ∀ (hm : 0 < m) (π : Equiv.Perm (Fin m)), π ⟨0, hm⟩ = ⟨0, hm⟩ →
      ∀ idx : Fin m → Fin n, A (idx ∘ π) = A idx := Iff.rfl

/-- Semi-symmetrization of a cubic tensor, averaging over permutations of indices `1 .. m - 1`
while fixing mode `0` when `0 < m`. -/
noncomputable def semiSymmetrize (A : CubicTensor m n ℝ) : CubicTensor m n ℝ :=
  if hm : 0 < m then
    (Nat.factorial (m - 1) : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin (m - 1)), fun idx ↦
      A fun k ↦ idx (if hk : k.1 = 0 then ⟨0, hm⟩ else
        ⟨(π ⟨k.1 - 1, by have := k.isLt; omega⟩).1 + 1,
          by have := (π ⟨k.1 - 1, by have := k.isLt; omega⟩).isLt; omega⟩)
  else A

theorem semiSymmetrize_def (A : CubicTensor m n ℝ) :
    semiSymmetrize A = if hm : 0 < m then
      (Nat.factorial (m - 1) : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin (m - 1)), fun idx ↦
        A fun k ↦ idx (if hk : k.1 = 0 then ⟨0, hm⟩ else
          ⟨(π ⟨k.1 - 1, by have := k.isLt; omega⟩).1 + 1,
            by have := (π ⟨k.1 - 1, by have := k.isLt; omega⟩).isLt; omega⟩)
    else A := rfl

@[simp, grind =] theorem semiSymmetrize_apply (A : CubicTensor m n ℝ) (idx : Fin m → Fin n) :
    semiSymmetrize A idx = if hm : 0 < m then
      (Nat.factorial (m - 1) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin (m - 1)),
        A fun k ↦ idx (if hk : k.1 = 0 then ⟨0, hm⟩ else
          ⟨(π ⟨k.1 - 1, by have := k.isLt; omega⟩).1 + 1,
            by have := (π ⟨k.1 - 1, by have := k.isLt; omega⟩).isLt; omega⟩)
    else A idx := by
  by_cases hm : 0 < m <;> simp [semiSymmetrize, hm]

/-- The semi-symmetrization `semiSymmetrize A` is semi-symmetric. -/
theorem isSemiSymmetric_semiSymmetrize (A : CubicTensor m n ℝ) :
    IsSemiSymmetric (semiSymmetrize A) := by
  rw [isSemiSymmetric_iff]; intro hm σ hσ idx
  simp only [semiSymmetrize_apply, hm, ↓reduceDIte]
  congr 1
  let τ : Equiv.Perm (Fin (m - 1)) := restrictPermZero hm σ hσ
  have hσ_eq : extendPermZero hm τ = σ := extendPermZero_restrictPermZero hm σ hσ
  have hterm (π : Equiv.Perm (Fin (m - 1))) :
      A (fun k ↦ (idx ∘ σ) (if hk : k.1 = 0 then ⟨0, hm⟩ else
        ⟨(π ⟨k.1 - 1, fin_pred_lt k hk⟩).1 + 1, fin_succ_lt hm _⟩)) =
      A (fun k ↦ idx (if hk : k.1 = 0 then ⟨0, hm⟩ else
        ⟨((τ * π) ⟨k.1 - 1, fin_pred_lt k hk⟩).1 + 1, fin_succ_lt hm _⟩)) := by
    congr 1; funext k
    change idx (σ (extendPermZero hm π k)) = idx (extendPermZero hm (τ * π) k)
    rw [← hσ_eq, extendPermZero_mul]; rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun π ↦ A fun k ↦ idx (if hk : k.1 = 0 then ⟨0, hm⟩ else
      ⟨(π ⟨k.1 - 1, fin_pred_lt k hk⟩).1 + 1, fin_succ_lt hm _⟩))

/-- Every symmetric cubic tensor is semi-symmetric. -/
theorem IsSymmetric.isSemiSymmetric {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    IsSemiSymmetric A := by
  rw [isSemiSymmetric_iff]; intro _ π _ idx; exact hA π idx

/-- Semi-symmetrizing an already semi-symmetric tensor leaves it unchanged. -/
theorem IsSemiSymmetric.semiSymmetrize_eq {A : CubicTensor m n ℝ} (hA : IsSemiSymmetric A) :
    semiSymmetrize A = A := by
  funext idx; rw [semiSymmetrize_apply]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    have hterm (π : Equiv.Perm (Fin (m - 1))) :
        A (fun k ↦ idx (if hk : k.1 = 0 then ⟨0, hm⟩ else
          ⟨(π ⟨k.1 - 1, fin_pred_lt k hk⟩).1 + 1, fin_succ_lt hm _⟩)) = A idx :=
      hA hm (extendPermZero hm π) (extendPermZero_zero hm π) idx
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))),
      one_mul]
  · simp [hm]

private lemma sliceTensor_isSymmetric {k n : ℕ} {A : CubicTensor (k + 1) n ℝ}
    (hA : IsSemiSymmetric A) (i : Fin n) : (sliceTensor A i).IsSymmetric := by
  rw [isSymmetric_iff]; intro π jdx
  have hpi := hA (Nat.succ_pos k) (extendPermZero (Nat.succ_pos k) π)
    (extendPermZero_zero (Nat.succ_pos k) π) (Fin.cons i jdx)
  have hcomp : (Fin.cons i jdx) ∘ (extendPermZero (Nat.succ_pos k) π) = Fin.cons i (jdx ∘ π) := by
    funext t
    refine Fin.cases ?_ ?_ t
    · simp [extendPermZero_apply]
    · intro r
      simp only [Function.comp_apply, extendPermZero_apply, Fin.val_succ, Nat.succ_ne_zero,
        ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      rfl
  simpa only [sliceTensor, hcomp] using hpi

private lemma vecContract_eq_homogForm_slice {k n : ℕ} (A : CubicTensor (k + 1) n ℝ)
    (x : Fin n → ℝ) (i : Fin n) : A.vecContract x i = (sliceTensor A i).homogForm x := by
  rw [vecContract_apply_of_pos (Nat.succ_pos k), homogForm_def]
  let e : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun idx ↦ (idx 0, idx ∘ Fin.succ),
      fun p ↦ Prod.ext rfl (funext fun r ↦ by simp),
      fun idx ↦ funext (Fin.cases rfl (fun _ ↦ rfl))⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hprod (a : Fin n) (jdx : Fin k → Fin n) :
      ∏ t ∈ Finset.univ.erase (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)), x (e (a, jdx) t) =
        ∏ r : Fin k, x (jdx r) := by
    refine (Finset.prod_bij (fun (r : Fin k) _ ↦ r.succ)
      (fun r _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun t ht ↦ ?_) (fun _ _ ↦ rfl)).symm
    have ht0 : t ≠ ⟨0, Nat.succ_pos k⟩ := (Finset.mem_erase.mp ht).1
    cases t using Fin.cases with
    | zero => exact absurd rfl ht0
    | succ r => exact ⟨r, Finset.mem_univ r, rfl⟩
  have hterm (a : Fin n) (jdx : Fin k → Fin n) :
      (if e (a, jdx) ⟨0, Nat.succ_pos k⟩ = i then
        A (e (a, jdx)) *
          ∏ t ∈ Finset.univ.erase (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)), x (e (a, jdx) t) else 0) =
      if a = i then sliceTensor A i jdx * ∏ r : Fin k, x (jdx r) else 0 := by
    have he0 : e (a, jdx) ⟨0, Nat.succ_pos k⟩ = a := rfl
    rw [he0]
    split_ifs with ha
    · subst ha; rw [hprod]; rfl
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro a _ hai; simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sliceTensor_semiSymmetrize {k n : ℕ} (A : CubicTensor (k + 1) n ℝ) (i : Fin n) :
    sliceTensor (semiSymmetrize A) i = symmetrize (sliceTensor A i) := by
  funext jdx
  simp only [sliceTensor, semiSymmetrize_apply, Nat.zero_lt_succ, ↓reduceDIte,
    Nat.add_sub_cancel, symmetrize_apply]
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
  congr 1; funext t
  refine Fin.cases ?_ ?_ t
  · rfl
  · intro r
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    rfl

/-- Semi-symmetrization preserves the vector contraction `vecContract` identically. -/
theorem vecContract_semiSymmetrize (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (semiSymmetrize A).vecContract x = A.vecContract x := by
  cases m with
  | zero =>
    have hA : semiSymmetrize A = A := by funext idx; simp [semiSymmetrize_apply]
    rw [hA]
  | succ k =>
    funext i
    rw [vecContract_eq_homogForm_slice, sliceTensor_semiSymmetrize, homogForm_symmetrize,
      ← vecContract_eq_homogForm_slice]

/-- Semi-symmetrization preserves the homogeneous polynomial `homogForm`. -/
theorem homogForm_semiSymmetrize (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (semiSymmetrize A).homogForm x = A.homogForm x := by
  cases m with
  | zero =>
    have hA : semiSymmetrize A = A := by funext idx; simp [semiSymmetrize_apply]
    rw [hA]
  | succ k =>
    rw [← dotProduct_vecContract (Nat.succ_pos k), vecContract_semiSymmetrize,
      dotProduct_vecContract (Nat.succ_pos k)]

/-- A symmetric real cubic tensor is uniquely determined by its homogeneous polynomial
`homogForm`. -/
theorem eq_of_isSymmetric_homogForm_eq :
    ∀ {k n : ℕ} {S₁ S₂ : CubicTensor k n ℝ},
      S₁.IsSymmetric → S₂.IsSymmetric →
      (∀ x : Fin n → ℝ, S₁.homogForm x = S₂.homogForm x) → S₁ = S₂
  | 0, n, S₁, S₂, _, _, hhom => by
    have h0 := hhom 0
    simp only [homogForm_def] at h0
    have huniq : ∀ idx : Fin 0 → Fin n, idx = Fin.elim0 := fun idx ↦ funext fun k ↦ Fin.elim0 k
    have hs1 : ∑ idx : Fin 0 → Fin n, S₁ idx * ∏ k : Fin 0, (0 : Fin n → ℝ) (idx k) =
        S₁ Fin.elim0 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro idx _ hne; exact absurd (huniq idx) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : ∑ idx : Fin 0 → Fin n, S₂ idx * ∏ k : Fin 0, (0 : Fin n → ℝ) (idx k) =
        S₂ Fin.elim0 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro idx _ hne; exact absurd (huniq idx) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2] at h0
    funext idx; rw [huniq idx, h0]
  | k + 1, n, S₁, S₂, hS₁, hS₂, hhom => by
    have hfun : S₁.homogForm = S₂.homogForm := funext hhom
    have hvec : ∀ (i : Fin n) (x : Fin n → ℝ), S₁.vecContract x i = S₂.vecContract x i := by
      intro i x
      have hd1 := hS₁.hasFDerivAt_homogForm (Nat.succ_pos k) x
      have hd2 := hS₂.hasFDerivAt_homogForm (Nat.succ_pos k) x
      rw [hfun] at hd1
      have hv := DFunLike.congr_fun (hd1.unique hd2) (Pi.single i (1 : ℝ))
      simp only [homogFormFDeriv_apply, dotProduct_single, mul_one] at hv
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hv
    have hslice : ∀ i : Fin n, sliceTensor S₁ i = sliceTensor S₂ i := by
      intro i
      refine eq_of_isSymmetric_homogForm_eq
        (sliceTensor_isSymmetric (IsSymmetric.isSemiSymmetric hS₁) i)
        (sliceTensor_isSymmetric (IsSymmetric.isSemiSymmetric hS₂) i) fun x ↦ ?_
      rw [← vecContract_eq_homogForm_slice, ← vecContract_eq_homogForm_slice]
      exact hvec i x
    funext idx
    have hidx : idx = Fin.cons (idx 0) (idx ∘ Fin.succ) :=
      funext (Fin.cases rfl (fun _ ↦ rfl))
    rw [hidx]
    exact congrFun (hslice (idx 0)) (idx ∘ Fin.succ)

/-- **Uniqueness of semi-symmetrization**: for `0 < m`, `semiSymmetrize A` is the unique
semi-symmetric tensor having the same vector contraction `vecContract` as `A`. -/
theorem eq_semiSymmetrize_of_vecContract_eq (hm : 0 < m) {Abar A : CubicTensor m n ℝ}
    (hsemi : IsSemiSymmetric Abar)
    (hvec : ∀ x : Fin n → ℝ, Abar.vecContract x = A.vecContract x) :
    Abar = semiSymmetrize A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hslice : ∀ i : Fin n, sliceTensor Abar i = sliceTensor (semiSymmetrize A) i := by
    intro i
    refine eq_of_isSymmetric_homogForm_eq (sliceTensor_isSymmetric hsemi i)
      (sliceTensor_isSymmetric (isSemiSymmetric_semiSymmetrize A) i) fun x ↦ ?_
    rw [← vecContract_eq_homogForm_slice, ← vecContract_eq_homogForm_slice,
      vecContract_semiSymmetrize]
    exact congrFun (hvec x) i
  funext idx
  have hidx : idx = Fin.cons (idx 0) (idx ∘ Fin.succ) :=
    funext (Fin.cases rfl (fun _ ↦ rfl))
  rw [hidx]
  exact congrFun (hslice (idx 0)) (idx ∘ Fin.succ)

/-- Replacing `A` by `semiSymmetrize A` leaves the TEiCP solution set `\sigma(A, B)`
invariant. -/
theorem teicpSolutionSet_semiSymmetrize (A B : CubicTensor m n ℝ) :
    teicpSolutionSet (semiSymmetrize A) B = teicpSolutionSet A B := by
  ext p
  simp only [mem_teicpSolutionSet_iff, isTEiCPSolution_iff, vecContract_semiSymmetrize]

/-- Replacing `A` by `semiSymmetrize A` leaves the Pareto eigenvalue set `teicpEigenvalueSet A B`
invariant. -/
theorem teicpEigenvalueSet_semiSymmetrize (A B : CubicTensor m n ℝ) :
    teicpEigenvalueSet (semiSymmetrize A) B = teicpEigenvalueSet A B := by
  ext lam
  simp only [mem_teicpEigenvalueSet_iff, isTEiCPSolution_iff, vecContract_semiSymmetrize]

end SemiSymmetrization

/-! ### Section 5: Principal sub-tensors and active-support decomposition -/

section PrincipalSubtensor
variable {m n : ℕ}

private def splitZeroEquiv {m : ℕ} (hm : 0 < m) {α : Type*} :
    (α × (Fin (m - 1) → α)) ≃ (Fin m → α) where
  toFun p t := if ht : t.1 = 0 then p.1 else p.2 ⟨t.1 - 1, fin_pred_lt t ht⟩
  invFun f := (f ⟨0, hm⟩, fun r ↦ f ⟨r.1 + 1, fin_succ_lt hm r⟩)
  left_inv p := by
    rcases p with ⟨a, f⟩
    refine Prod.ext (by simp) (funext fun r ↦ ?_)
    simp
  right_inv f := by
    funext t
    by_cases ht : t.1 = 0
    · simp only [ht, ↓reduceDIte]; congr 1; exact Fin.ext ht.symm
    · simp only [ht, ↓reduceDIte]; congr 1
      exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ht))

private lemma prod_erase_zero_splitZero {m : ℕ} (hm : 0 < m) {α : Type*}
    (a : α) (f : Fin (m - 1) → α) (g : α → ℝ) :
    ∏ t ∈ Finset.univ.erase ⟨0, hm⟩, g (splitZeroEquiv hm (a, f) t) =
      ∏ r : Fin (m - 1), g (f r) := by
  refine (Finset.prod_bij (fun (r : Fin (m - 1)) _ ↦ (⟨r.1 + 1, fin_succ_lt hm r⟩ : Fin m))
    (fun r _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero r.1), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; exact Nat.succ.inj hv))
    (fun t ht ↦ ?_) (fun r _ ↦ ?_)).symm
  · have ht0 : t.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h0)
    exact ⟨⟨t.1 - 1, fin_pred_lt t ht0⟩, Finset.mem_univ _,
      Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0))⟩
  · simp [splitZeroEquiv]

/-- Principal sub-tensor `A_I` of `A` restricted to the index subset `I : Finset (Fin n)`,
ordered canonically via `I.orderEmbOfFin rfl`. -/
def principalSubtensor (A : CubicTensor m n ℝ) (I : Finset (Fin n)) :
    CubicTensor m I.card ℝ :=
  fun idx ↦ A (I.orderEmbOfFin rfl ∘ idx)

theorem principalSubtensor_def (A : CubicTensor m n ℝ) (I : Finset (Fin n)) :
    principalSubtensor A I = fun idx ↦ A (I.orderEmbOfFin rfl ∘ idx) := rfl

@[simp, grind =] theorem principalSubtensor_apply (A : CubicTensor m n ℝ)
    (I : Finset (Fin n)) (idx : Fin m → Fin I.card) :
    principalSubtensor A I idx = A (I.orderEmbOfFin rfl ∘ idx) := rfl

/-- Principal sub-vector `x_I` obtained by restricting `x : Fin n → ℝ` to `I : Finset (Fin n)`. -/
def principalSubvec (I : Finset (Fin n)) (x : Fin n → ℝ) : Fin I.card → ℝ :=
  fun k ↦ x (I.orderEmbOfFin rfl k)

theorem principalSubvec_def (I : Finset (Fin n)) (x : Fin n → ℝ) :
    principalSubvec I x = fun k ↦ x (I.orderEmbOfFin rfl k) := rfl

@[simp, grind =] theorem principalSubvec_apply (I : Finset (Fin n)) (x : Fin n → ℝ)
    (k : Fin I.card) : principalSubvec I x k = x (I.orderEmbOfFin rfl k) := rfl

/-- Restricted row contraction `\sum_{i_2,\dots,i_m \in I} a_{i i_2 \cdots i_m} x_{i_2} \cdots`
`x_{i_m}` for `0 < m` (and `0` when `m = 0`). -/
def restrictedRowContract (A : CubicTensor m n ℝ) (I : Finset (Fin n))
    (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  if hm : 0 < m then
    ∑ idx : Fin (m - 1) → Fin I.card,
      A (fun t : Fin m ↦ if ht : t.1 = 0 then i else
        I.orderEmbOfFin rfl (idx ⟨t.1 - 1, by omega⟩)) *
      ∏ k : Fin (m - 1), principalSubvec I x (idx k)
  else 0

theorem restrictedRowContract_def (A : CubicTensor m n ℝ) (I : Finset (Fin n))
    (i : Fin n) (x : Fin n → ℝ) :
    restrictedRowContract A I i x = if hm : 0 < m then
      ∑ idx : Fin (m - 1) → Fin I.card,
        A (fun t : Fin m ↦ if ht : t.1 = 0 then i else
          I.orderEmbOfFin rfl (idx ⟨t.1 - 1, by omega⟩)) *
        ∏ k : Fin (m - 1), principalSubvec I x (idx k)
    else 0 := rfl

/-- Explicit entry formula for `restrictedRowContract` when `0 < m`. -/
theorem restrictedRowContract_of_pos (hm : 0 < m) (A : CubicTensor m n ℝ)
    (I : Finset (Fin n)) (i : Fin n) (x : Fin n → ℝ) :
    restrictedRowContract A I i x = ∑ idx : Fin (m - 1) → Fin I.card,
      A (fun t : Fin m ↦ if ht : t.1 = 0 then i else
        I.orderEmbOfFin rfl (idx ⟨t.1 - 1, by omega⟩)) *
      ∏ k : Fin (m - 1), principalSubvec I x (idx k) := by
  simp only [restrictedRowContract_def, hm, ↓reduceDIte]

@[simp] theorem restrictedRowContract_zero_left (I : Finset (Fin n)) (i : Fin n)
    (x : Fin n → ℝ) : restrictedRowContract (0 : CubicTensor m n ℝ) I i x = 0 := by
  by_cases hm : 0 < m
  · simp [restrictedRowContract_of_pos hm]
  · simp [restrictedRowContract_def, hm]

/-- On an index `k : Fin I.card`, the vector contraction of `principalSubtensor A I` agrees with
`restrictedRowContract A I (I.orderEmbOfFin rfl k) x`. -/
theorem vecContract_principalSubtensor (hm : 0 < m) (A : CubicTensor m n ℝ)
    (I : Finset (Fin n)) (x : Fin n → ℝ) (k : Fin I.card) :
    (principalSubtensor A I).vecContract (principalSubvec I x) k =
      restrictedRowContract A I (I.orderEmbOfFin rfl k) x := by
  rw [vecContract_apply_of_pos hm, restrictedRowContract_of_pos hm]
  rw [← Equiv.sum_comp (splitZeroEquiv hm), Fintype.sum_prod_type]
  have hterm (a : Fin I.card) (idx : Fin (m - 1) → Fin I.card) :
      (if splitZeroEquiv hm (a, idx) ⟨0, hm⟩ = k then
        principalSubtensor A I (splitZeroEquiv hm (a, idx)) *
          ∏ t ∈ Finset.univ.erase ⟨0, hm⟩, principalSubvec I x (splitZeroEquiv hm (a, idx) t)
      else 0) =
      if a = k then
        A (fun t : Fin m ↦ if ht : t.1 = 0 then I.orderEmbOfFin rfl k else
          I.orderEmbOfFin rfl (idx ⟨t.1 - 1, by omega⟩)) *
        ∏ r : Fin (m - 1), principalSubvec I x (idx r)
      else 0 := by
    have h0 : splitZeroEquiv hm (a, idx) ⟨0, hm⟩ = a := by simp [splitZeroEquiv]
    rw [h0]
    split_ifs with hak
    · subst hak
      rw [prod_erase_zero_splitZero hm a idx (principalSubvec I x), principalSubtensor_apply]
      refine congrArg₂ (· * ·) (congrArg A (funext fun t ↦ ?_)) rfl
      by_cases ht : t.1 = 0 <;> simp [splitZeroEquiv, ht]
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
  · intro a _ hak; simp [hak]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- When `x` vanishes outside `I`, the full vector contraction `A.vecContract x i` equals
`restrictedRowContract A I i x` for every `i : Fin n`. -/
theorem vecContract_eq_restrictedRowContract_of_eq_zero (hm : 0 < m)
    (A : CubicTensor m n ℝ) {I : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : ∀ j ∉ I, x j = 0) (i : Fin n) :
    A.vecContract x i = restrictedRowContract A I i x := by
  classical
  rw [vecContract_apply_of_pos hm, restrictedRowContract_of_pos hm]
  rw [← Equiv.sum_comp (splitZeroEquiv hm), Fintype.sum_prod_type]
  have hterm (a : Fin n) (jdx : Fin (m - 1) → Fin n) :
      (if splitZeroEquiv hm (a, jdx) ⟨0, hm⟩ = i then
        A (splitZeroEquiv hm (a, jdx)) *
          ∏ t ∈ Finset.univ.erase ⟨0, hm⟩, x (splitZeroEquiv hm (a, jdx) t)
      else 0) =
      if a = i then A (splitZeroEquiv hm (i, jdx)) * ∏ r : Fin (m - 1), x (jdx r) else 0 := by
    have h0 : splitZeroEquiv hm (a, jdx) ⟨0, hm⟩ = a := by simp [splitZeroEquiv]
    rw [h0]
    split_ifs with hai
    · subst hai; rw [prod_erase_zero_splitZero hm a jdx x]
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    let S : Finset (Fin (m - 1) → Fin n) := Finset.univ.filter fun jdx ↦ ∀ r, jdx r ∈ I
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine (Finset.sum_bij (fun (idx : Fin (m - 1) → Fin I.card) _ ↦ I.orderEmbOfFin rfl ∘ idx)
        (fun idx _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun r ↦ Finset.orderEmbOfFin_mem I rfl _⟩)
        (fun idx₁ _ idx₂ _ h ↦ funext fun r ↦
          (I.orderEmbOfFin rfl).injective (congrFun h r))
        (fun jdx hjdx ↦ ?_) (fun idx _ ↦ rfl)).symm
      have hjmem : ∀ r, jdx r ∈ I := (Finset.mem_filter.mp hjdx).2
      have hex : ∀ r : Fin (m - 1), ∃ k : Fin I.card, I.orderEmbOfFin rfl k = jdx r := by
        intro r
        have hr : jdx r ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hjmem r
        exact hr
      refine ⟨fun r ↦ Classical.choose (hex r), Finset.mem_univ _,
        funext fun r ↦ Classical.choose_spec (hex r)⟩
    · intro jdx _ hjdx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hjdx
      obtain ⟨r, hr⟩ := hjdx
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (hx _ hr), mul_zero]
  · intro a _ hai; simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Principal sub-tensor characterization of TEiCP solutions**: for `0 < m`, `(lam, x)` solves
`TEiCP(A, B)` iff there exists a nonempty active index subset `I ⊆ Fin n` such that
`(lam, x_I)` is a strictly positive generalized eigenpair of `(A_I, B_I)`, `x` vanishes off `I`,
and the restricted dual residual `(lam * B_I - A_I)_i x_I^{m-1}` is nonnegative for `i ∉ I`. -/
theorem isTEiCPSolution_iff_exists_principalSubtensor (hm : 0 < m)
    (A B : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsTEiCPSolution A B lam x ↔
      ∃ I : Finset (Fin n),
        I.Nonempty ∧
        IsGeneralizedEigenpair (principalSubtensor A I) (principalSubtensor B I)
          lam (principalSubvec I x) ∧
        (∀ k : Fin I.card, 0 < principalSubvec I x k) ∧
        (∀ i ∉ I, x i = 0) ∧
        (∀ i ∉ I, 0 ≤ lam * restrictedRowContract B I i x - restrictedRowContract A I i x) := by
  classical
  constructor
  · intro h
    let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < x i
    have hI_nonempty : I.Nonempty := by
      have hex : ∃ i : Fin n, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact h.ne_zero (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (h.nonneg i) hi.symm⟩⟩
    have hpos : ∀ k : Fin I.card, 0 < principalSubvec I x k := by
      intro k
      have hk := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I rfl k)).2
      simpa [principalSubvec_apply] using hk
    have hzero : ∀ i ∉ I, x i = 0 := by
      intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (h.nonneg i)
    have hcard : 0 < I.card := Finset.Nonempty.card_pos hI_nonempty
    have hsub_ne : principalSubvec I x ≠ 0 := fun h0 ↦
      (hpos ⟨0, hcard⟩).ne' (congrFun h0 ⟨0, hcard⟩)
    have hsub_vec : (principalSubtensor A I).vecContract (principalSubvec I x) =
        lam • (principalSubtensor B I).vecContract (principalSubvec I x) := by
      funext k
      have hkmem := Finset.orderEmbOfFin_mem I rfl k
      have hkpos : 0 < x (I.orderEmbOfFin rfl k) := (Finset.mem_filter.mp hkmem).2
      have hmul := h.mul_eq_zero (I.orderEmbOfFin rfl k)
      have hres : (lam • B.vecContract x - A.vecContract x) (I.orderEmbOfFin rfl k) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hkpos.ne'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hres
      rw [vecContract_principalSubtensor hm A I x k,
        ← vecContract_eq_restrictedRowContract_of_eq_zero hm A hzero, Pi.smul_apply, smul_eq_mul,
        vecContract_principalSubtensor hm B I x k,
        ← vecContract_eq_restrictedRowContract_of_eq_zero hm B hzero]
      linarith
    have hdual : ∀ i ∉ I,
        0 ≤ lam * restrictedRowContract B I i x - restrictedRowContract A I i x := by
      intro i _
      rw [← vecContract_eq_restrictedRowContract_of_eq_zero hm B hzero i,
        ← vecContract_eq_restrictedRowContract_of_eq_zero hm A hzero i]
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h.dual_nonneg i
    exact ⟨I, hI_nonempty, ⟨hsub_ne, hsub_vec⟩, hpos, hzero, hdual⟩
  · rintro ⟨I, hI, hgeig, hpos, hzero, hdual⟩
    have hmem_emb : ∀ i ∈ I, ∃ k : Fin I.card, I.orderEmbOfFin rfl k = i := by
      intro i hi
      have hrange : i ∈ Set.range (I.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      exact hrange
    have hx_ne : x ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hI
      obtain ⟨k₀, hk₀⟩ := hmem_emb i₀ hi₀
      intro h0
      have hk := hpos k₀
      rw [principalSubvec_apply, hk₀, h0] at hk
      exact lt_irrefl 0 hk
    have hx_nn : ∀ i, 0 ≤ x i := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨k, hk⟩ := hmem_emb i hi
        have hkp := hpos k
        rw [principalSubvec_apply, hk] at hkp
        exact hkp.le
      · rw [hzero i hi]
    have hres_eq : ∀ i ∈ I, (lam • B.vecContract x - A.vecContract x) i = 0 := by
      intro i hi
      obtain ⟨k, hk⟩ := hmem_emb i hi
      have heq := congrFun hgeig.vecContract_eq k
      rw [vecContract_principalSubtensor hm A I x k, hk,
        ← vecContract_eq_restrictedRowContract_of_eq_zero hm A hzero i,
        Pi.smul_apply, smul_eq_mul, vecContract_principalSubtensor hm B I x k, hk,
        ← vecContract_eq_restrictedRowContract_of_eq_zero hm B hzero i] at heq
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hdual_nn : ∀ i, 0 ≤ (lam • B.vecContract x - A.vecContract x) i := by
      intro i
      by_cases hi : i ∈ I
      · rw [hres_eq i hi]
      · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          vecContract_eq_restrictedRowContract_of_eq_zero hm B hzero i,
          vecContract_eq_restrictedRowContract_of_eq_zero hm A hzero i]
        exact hdual i hi
    have hdot : x ⬝ᵥ (lam • B.vecContract x - A.vecContract x) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · rw [hres_eq i hi, mul_zero]
      · rw [hzero i hi, zero_mul]
    exact ⟨hx_ne, hx_nn, hdual_nn, hdot⟩

end PrincipalSubtensor

/-! ### Section 6: Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

private def fin2WitnessTensorA : CubicTensor 4 2 ℝ :=
  fun idx ↦ if countModeIdx idx 0 = 4 then 3 else if countModeIdx idx 0 = 3 then -1 else 0

private lemma isSymmetric_fin2WitnessTensorA : fin2WitnessTensorA.IsSymmetric := by
  rw [isSymmetric_iff]; intro π idx
  simp [fin2WitnessTensorA]

private lemma not_isDiagonal_fin2WitnessTensorA : ¬ fin2WitnessTensorA.IsDiagonal := by
  intro hdiag
  let idx₁ : Fin 4 → Fin 2 := fun k ↦ if k = 0 then 1 else 0
  have h0 := (isDiagonal_iff fin2WitnessTensorA).mp hdiag idx₁ 0 1 (by decide)
  have hcnt : countModeIdx idx₁ 0 = 3 := by
    rw [countModeIdx_def]
    simp [idx₁, Fin.sum_univ_four]
  simp [fin2WitnessTensorA, hcnt] at h0

private lemma vecContract_fin2WitnessTensorA_e0 :
    fin2WitnessTensorA.vecContract ![1, 0] = ![3, -1] := by
  funext i
  rw [vecContract_apply_of_pos (show 0 < 4 by decide)]
  let idx0 : Fin 4 → Fin 2 := fun k ↦ if k = 0 then i else 0
  rw [Finset.sum_eq_single idx0]
  · have hprod : ∏ k ∈ Finset.univ.erase (0 : Fin 4), (![(1 : ℝ), 0]) (idx0 k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      simp [idx0, hk0]
    simp only [Fin.zero_eta, idx0, ↓reduceIte, hprod, mul_one]
    fin_cases i
    · simp [fin2WitnessTensorA]
    · have hcnt : countModeIdx (fun k : Fin 4 ↦ if k = 0 then (1 : Fin 2) else 0) 0 = 3 := by
        rw [countModeIdx_def]; simp [Fin.sum_univ_four]
      simp [fin2WitnessTensorA, hcnt]
  · intro idx _ hne
    by_cases hi0 : idx 0 = i
    · have hk : ∃ k : Fin 4, k ≠ 0 ∧ idx k = 1 := by
        by_contra hall; push Not at hall
        apply hne; funext k
        by_cases hk0 : k = 0
        · subst hk0; simp [idx0, hi0]
        · have hne1 : idx k ≠ 1 := fun h1 ↦ hall k hk0 h1
          have h0 : idx k = 0 := by omega
          simp [idx0, hk0, h0]
      obtain ⟨k, hk0, hk1⟩ := hk
      have hprod0 : ∏ l ∈ Finset.univ.erase (0 : Fin 4), (![(1 : ℝ), 0]) (idx l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩) (by simp [hk1])
      simp [hi0, hprod0]
    · simp [hi0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete non-vacuity witness for `IsTEiCPSolution` on nontrivial symmetric order-4
tensors in `Fin 2` (`B = cpzIdentityTensor 4 2` positive definite, `A` non-diagonal), exhibiting
both an active coordinate `0 < x 0` and an inactive coordinate `x 1 = 0`. -/
theorem exists_isTEiCPSolution_fin2 :
    ∃ (A B : CubicTensor 4 2 ℝ) (lam : ℝ) (x : Fin 2 → ℝ),
      A.IsSymmetric ∧ B.IsSymmetric ∧ B.IsPosDef ∧ ¬ A.IsDiagonal ∧
        IsTEiCPSolution A B lam x ∧ 0 < x 0 ∧
        (lam • B.vecContract x - A.vecContract x) 0 = 0 ∧
        x 1 = 0 ∧ 0 < (lam • B.vecContract x - A.vecContract x) 1 := by
  let B : CubicTensor 4 2 ℝ := cpzIdentityTensor 4 2
  let x : Fin 2 → ℝ := ![1, 0]
  let lam : ℝ := 3
  have hBvec : B.vecContract x = x := by
    rw [vecContract_cpzIdentityTensor (by decide) (by decide) x]
    simp [x, dotProduct, Fin.sum_univ_two]
  have hres : lam • B.vecContract x - fin2WitnessTensorA.vecContract x = ![0, 1] := by
    rw [hBvec, vecContract_fin2WitnessTensorA_e0]
    ext i; fin_cases i <;> norm_num [lam, x]
  have hxne : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  have hsol : IsTEiCPSolution fin2WitnessTensorA B lam x := by
    rw [isTEiCPSolution_iff, hres]
    refine ⟨hxne, fun i ↦ by fin_cases i <;> norm_num [x],
      fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [x, dotProduct, Fin.sum_univ_two]
  refine ⟨fin2WitnessTensorA, B, lam, x, isSymmetric_fin2WitnessTensorA,
    isSymmetric_cpzIdentityTensor 4 2, isPosDef_cpzIdentityTensor (by decide) (by decide),
    not_isDiagonal_fin2WitnessTensorA, hsol, by norm_num [x], ?_, by norm_num [x], ?_⟩
  · rw [hres]; norm_num
  · rw [hres]; norm_num

/-- Negative `Fin 2` witness: `(2, ![1, 0])` fails `IsTEiCPSolution` on `(fin2WitnessTensorA,
cpzIdentityTensor 4 2)` because the dual residual at coordinate `0` is `-1 < 0`. -/
theorem exists_not_isTEiCPSolution_fin2 :
    ∃ (A B : CubicTensor 4 2 ℝ) (lam : ℝ) (x : Fin 2 → ℝ),
      A.IsSymmetric ∧ B.IsPosDef ∧ ¬ IsTEiCPSolution A B lam x := by
  let B : CubicTensor 4 2 ℝ := cpzIdentityTensor 4 2
  let x : Fin 2 → ℝ := ![1, 0]
  refine ⟨fin2WitnessTensorA, B, 2, x, isSymmetric_fin2WitnessTensorA,
    isPosDef_cpzIdentityTensor (by decide) (by decide), fun h ↦ ?_⟩
  have h0 := h.dual_nonneg 0
  have hBvec : B.vecContract x = x := by
    rw [vecContract_cpzIdentityTensor (by decide) (by decide) x]
    simp [x, dotProduct, Fin.sum_univ_two]
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBvec, vecContract_fin2WitnessTensorA_e0] at h0
  norm_num [x] at h0

/-- Strict separation witness on `CubicTensor 3 2 ℝ`: a semi-symmetric tensor that is not
symmetric. -/
theorem exists_isSemiSymmetric_not_isSymmetric_fin2 :
    ∃ A : CubicTensor 3 2 ℝ, IsSemiSymmetric A ∧ ¬ A.IsSymmetric := by
  let A : CubicTensor 3 2 ℝ := fun idx ↦ if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 1 then 1 else 0
  have hsemi : IsSemiSymmetric A := by
    rw [isSemiSymmetric_iff]; intro _ π hπ0 idx
    have h0' : π 0 = 0 := hπ0
    have h12 : (π 1 = 1 ∧ π 2 = 2) ∨ (π 1 = 2 ∧ π 2 = 1) := by
      have h10 : (π 1).1 ≠ 0 :=
        fun h ↦ absurd (π.injective ((Fin.ext h).trans h0'.symm)) (by decide)
      have h20 : (π 2).1 ≠ 0 :=
        fun h ↦ absurd (π.injective ((Fin.ext h).trans h0'.symm)) (by decide)
      have h12' : (π 1).1 ≠ (π 2).1 :=
        fun h ↦ absurd (π.injective (Fin.ext h)) (by decide)
      have h1lt := (π 1).isLt
      have h2lt := (π 2).isLt
      rcases (by omega : ((π 1).1 = 1 ∧ (π 2).1 = 2) ∨ ((π 1).1 = 2 ∧ (π 2).1 = 1)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [A, Function.comp_apply, h0', h1, h2]
    · simp [A, Function.comp_apply, h0', h1, h2, and_comm]
  have hnot : ¬ A.IsSymmetric := by
    intro h
    have heq := h (Equiv.swap (0 : Fin 3) 1) ![0, 1, 1]
    simp [A] at heq
  exact ⟨A, hsemi, hnot⟩

/-- Positive non-vacuity witness for `IsParetoZEigenpair` on `l2UnitSphere 2`. -/
theorem exists_isParetoZEigenpair_fin2 :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ) (x : Fin 2 → ℝ),
      x ∈ l2UnitSphere 2 ∧ IsParetoZEigenpair A lam x := by
  let x : Fin 2 → ℝ := ![1, 0]
  have hx : x ∈ l2UnitSphere 2 := by
    rw [mem_l2UnitSphere_iff]
    norm_num [x, dotProduct, Fin.sum_univ_two]
  have hres : (3 : ℝ) • x - fin2WitnessTensorA.vecContract x = ![0, 1] := by
    rw [vecContract_fin2WitnessTensorA_e0]
    ext i; fin_cases i <;> norm_num [x]
  refine ⟨fin2WitnessTensorA, 3, x, hx,
    (isParetoZEigenpair_iff_of_mem_l2UnitSphere (by decide) (by decide) _ 3 hx).mpr ?_⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [x],
    fun i ↦ by rw [hres]; fin_cases i <;> norm_num, ?_⟩
  rw [hres]; norm_num [x, dotProduct, Fin.sum_univ_two]

/-- Positive non-vacuity witness for `IsParetoHEigenpair` on `lpNonnegSphere 4 2`. -/
theorem exists_isParetoHEigenpair_fin2 :
    ∃ (A : CubicTensor 4 2 ℝ) (lam : ℝ) (x : Fin 2 → ℝ),
      x ∈ lpNonnegSphere 4 2 ∧ IsParetoHEigenpair A lam x := by
  let x : Fin 2 → ℝ := ![1, 0]
  have hx : x ∈ lpNonnegSphere 4 2 := by
    rw [mem_lpNonnegSphere]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [x], by norm_num [x, Fin.sum_univ_two]⟩
  have hpow : powVec (4 - 1) x = x := by
    ext i; rw [powVec_apply]; fin_cases i <;> norm_num [x]
  have hres : (3 : ℝ) • powVec (4 - 1) x - fin2WitnessTensorA.vecContract x = ![0, 1] := by
    rw [hpow, vecContract_fin2WitnessTensorA_e0]
    ext i; fin_cases i <;> norm_num [x]
  refine ⟨fin2WitnessTensorA, 3, x, hx,
    (isParetoHEigenpair_iff_of_mem_lpNonnegSphere (by decide) _ 3 hx).mpr ?_⟩
  refine ⟨fun i ↦ by rw [hres]; fin_cases i <;> norm_num, ?_⟩
  rw [hres]; norm_num [x, dotProduct, Fin.sum_univ_two]

end Witnesses

end Papers.arxiv_1601_01738
