module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akihiro Munemasa and Pritta Etriana Putri, "Transforming a matrix into a standard form",
arXiv:1610.07389 (v1), https://arxiv.org/abs/1610.07389. Original paper copyright (c) 2016
Akihiro Munemasa and Pritta Etriana Putri, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Monomial
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Papers.arxiv_1610_07389.Defs

import Mathlib.Order.Prod.Lex.Basic

/-!
# Unit Weighing, Unit Hadamard, and Classical Weighing Matrices over $\mathbb{C}$

Complex unit-circle specialization $T = \{z \in \mathbb{C} : |z| = 1\} \le \mathbb{C}^\times$,
unit weighing matrices ($W W^* = w I_n$), unit Hadamard matrices ($w = n$, bridged to
`Matrix.IsHadamard`), classical $\{0, \pm 1\}$ weighing matrices, unitary monomial invariance, and
row-orthogonality injectivity (`arXiv:1610.07389v1`, Section 1, lines 87–89).

## Main declarations

All declarations live in `namespace Papers.arxiv_1610_07389`:

- **Unit-circle subgroup and monomial unitarity**:
  - `unitCircleSubgroup`: $S^1 = \{u \in \mathbb{C}^\times : \|u\| = 1\}$.
  - `mem_monomialTMatrices_unitCircleSubgroup_iff_isGeneralizedPermutation`:
    bridge to `PaperLib.Matrix.IsGeneralizedPermutation`.
  - `mul_conjTranspose_eq_one_of_mem_monomialTMatrices_unitCircleSubgroup`.
- **Constructive linear order on $S^1 \cup \{0\}$**:
  - `unitCircleLinearOrder`, `isTZeroLinearOrder_unitCircle`.
- **Unit weighing, unit Hadamard, and classical weighing matrices**:
  - `IsUnitWeighingMatrix`: $W \in (S^1 \cup \{0\})^{n \times n}$ with $W W^* = w I_n$.
  - `IsUnitWeighingMatrix.card_row_support_eq`, `IsUnitWeighingMatrix.weight_le`,
    `IsUnitWeighingMatrix.ne_zero_iff_pos_weight`, `IsUnitWeighingMatrix.conjTranspose_mul`,
    `IsUnitWeighingMatrix.row_injective_of_pos_weight`, `IsUnitWeighingMatrix.of_isMonomialEquiv`.
  - `IsUnitHadamardMatrix`, `isUnitHadamardMatrix_iff_isHadamard`, `IsClassicalWeighingMatrix`.

## Source correspondence

- `main.tex` (`arXiv:1610.07389v1`):
  - Section 1, lines 87–89 ($T = \{z \in \mathbb{C} : |z| = 1\}$, unit weighing matrices, unit
    Hadamard matrices $w = n$, classical $\{0, \pm 1\}$ weighing matrices):
    `unitCircleSubgroup`, `IsUnitWeighingMatrix`, `IsUnitHadamardMatrix`,
    `isUnitHadamardMatrix_iff_isHadamard`, `IsClassicalWeighingMatrix`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1610_07389

/-- The unit-circle subgroup $T = \{z \in \mathbb{C} : |z| = 1\} \le \mathbb{C}^\times$. -/
def unitCircleSubgroup : Subgroup ℂˣ where
  carrier := {u : ℂˣ | ‖(u : ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ‖(a : ℂ)‖ = 1 at ha
    change ‖(b : ℂ)‖ = 1 at hb
    change ‖((a * b : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change ‖(a : ℂ)‖ = 1 at ha
    change ‖((a⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]

@[simp]
theorem mem_unitCircleSubgroup_iff {u : ℂˣ} :
    u ∈ unitCircleSubgroup ↔ ‖(u : ℂ)‖ = 1 := Iff.rfl

@[simp, grind =]
theorem mem_unitSubgroupWithZero_unitCircleSubgroup_iff {z : ℂ} :
    z ∈ unitSubgroupWithZero unitCircleSubgroup ↔ ‖z‖ = 1 ∨ z = 0 := by
  rw [mem_unitSubgroupWithZero_iff]
  constructor
  · rintro (⟨u, hu, rfl⟩ | rfl)
    · exact Or.inl hu
    · exact Or.inr rfl
  · rintro (hz | rfl)
    · have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
      exact Or.inl ⟨Units.mk0 z hne, by simpa using hz, rfl⟩
    · exact Or.inr rfl

/-- Bridge to `PaperLib.Matrix.IsGeneralizedPermutation` (`PaperLib.LinearAlgebra.Matrix.Monomial`):
the monomial matrices over `unitCircleSubgroup` are precisely the complex generalized permutation
matrices. -/
theorem mem_monomialTMatrices_unitCircleSubgroup_iff_isGeneralizedPermutation {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℂ} :
    M ∈ monomialTMatrices unitCircleSubgroup m ↔ Matrix.IsGeneralizedPermutation M := by
  rw [mem_monomialTMatrices_iff, Matrix.isGeneralizedPermutation_iff]
  constructor
  · rintro ⟨σ, u, hu, hM⟩
    refine ⟨σ.symm, fun i ↦ (u i : ℂ), fun i ↦ hu i, fun i j ↦ ?_⟩
    rw [hM i j]
    by_cases h : σ.symm j = i
    · have h' : σ i = j := by rw [← h]; exact σ.apply_symm_apply j
      simp [h, h']
    · have h' : σ i ≠ j := fun hc ↦ h (by rw [← hc]; exact σ.symm_apply_apply i)
      simp [h, h']
  · rintro ⟨σ, w, hw, hM⟩
    have hne : ∀ i, w i ≠ 0 := fun i h0 ↦ by simpa [h0] using hw i
    refine ⟨σ.symm, fun i ↦ Units.mk0 (w i) (hne i), fun i ↦ by simpa using hw i, fun i j ↦ ?_⟩
    rw [hM i j]
    by_cases h : σ j = i
    · have h' : σ.symm i = j := by rw [← h]; exact σ.symm_apply_apply j
      simp [h, h']
    · have h' : σ.symm i ≠ j := fun hc ↦ h (by rw [← hc]; exact σ.apply_symm_apply i)
      simp [h, h']

/-- Every monomial matrix over `unitCircleSubgroup` is unitary (`M * Mᴴ = 1`). -/
theorem mul_conjTranspose_eq_one_of_mem_monomialTMatrices_unitCircleSubgroup {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M ∈ monomialTMatrices unitCircleSubgroup m) :
    M * Mᴴ = 1 := by
  have hgp : Matrix.IsGeneralizedPermutation M :=
    mem_monomialTMatrices_unitCircleSubgroup_iff_isGeneralizedPermutation.mp hM
  exact Matrix.mem_unitaryGroup_iff.mp hgp.mem_unitaryGroup

/-- A matrix `W : Matrix (Fin n) (Fin n) ℂ` is a *unit weighing matrix* of order `n` with weight
`w : ℕ` if every entry lies in $S^1 \cup \{0\}$ and $W W^* = w I_n$ (`main.tex`, line 87). -/
def IsUnitWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  W ∈ tZeroMatrices unitCircleSubgroup n n ∧
    W * Wᴴ = (w : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

theorem isUnitWeighingMatrix_def {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) :
    IsUnitWeighingMatrix w W =
      (W ∈ tZeroMatrices unitCircleSubgroup n n ∧
        W * Wᴴ = (w : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := rfl

@[simp, grind =]
theorem isUnitWeighingMatrix_iff {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} :
    IsUnitWeighingMatrix w W ↔
      W ∈ tZeroMatrices unitCircleSubgroup n n ∧
        W * Wᴴ = (w : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := Iff.rfl

private lemma mul_star_self_eq_one_of_mem_unitCircleZero {z : ℂ}
    (hz : z ∈ unitSubgroupWithZero unitCircleSubgroup) (hne : z ≠ 0) :
    z * star z = 1 := by
  have hnorm : ‖z‖ = 1 := (mem_unitSubgroupWithZero_unitCircleSubgroup_iff.mp hz).resolve_right hne
  rw [mul_comm, RCLike.star_def, RCLike.conj_mul, hnorm, RCLike.ofReal_one, one_pow]

/-- Every row of a unit weighing matrix of weight `w` has exactly `w` nonzero entries. -/
theorem IsUnitWeighingMatrix.card_row_support_eq {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    [DecidableEq ℂ] (hW : IsUnitWeighingMatrix w W) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ W i j ≠ 0).card = w := by
  have hdiag : (W * Wᴴ) i i = (w : ℂ) := by
    rw [hW.2]
    simp
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ j : Fin n, W i j * Wᴴ j i =
      (((Finset.univ.filter fun j : Fin n ↦ W i j ≠ 0).card : ℕ) : ℂ) := by
    calc
      ∑ j : Fin n, W i j * Wᴴ j i = ∑ j : Fin n, (if W i j ≠ 0 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.conjTranspose_apply]
        by_cases h0 : W i j = 0
        · simp [h0]
        · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h0).elim]
          exact mul_star_self_eq_one_of_mem_unitCircleZero (hW.1 i j) h0
      _ = (((Finset.univ.filter fun j : Fin n ↦ W i j ≠ 0).card : ℕ) : ℂ) := by
        rw [Finset.sum_boole]
  exact Nat.cast_injective (hsum.symm.trans hdiag)

/-- For `0 < n`, the weight `w` of an order-`n` unit weighing matrix satisfies `w ≤ n`. -/
theorem IsUnitWeighingMatrix.weight_le {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hn : 0 < n) (hW : IsUnitWeighingMatrix w W) : w ≤ n := by
  classical
  rw [← hW.card_row_support_eq ⟨0, hn⟩]
  exact (Finset.card_le_univ _).trans (by simp)

/-- For `0 < n`, an order-`n` unit weighing matrix is nonzero if and only if its weight is
positive. -/
theorem IsUnitWeighingMatrix.ne_zero_iff_pos_weight {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hn : 0 < n) (hW : IsUnitWeighingMatrix w W) : W ≠ 0 ↔ 0 < w := by
  classical
  constructor
  · intro hne
    by_contra hw0
    have hw : w = 0 := Nat.eq_zero_of_not_pos hw0
    apply hne
    ext i j
    have hcard : (Finset.univ.filter fun k : Fin n ↦ W i k ≠ 0).card = 0 := by
      rw [hW.card_row_support_eq i, hw]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    exact not_not.mp (hcard (Finset.mem_univ j))
  · intro hw h0
    subst h0
    have hcard := hW.card_row_support_eq ⟨0, hn⟩
    simp at hcard
    omega

/-- Two-sided orthogonality $W^* W = w I_n$ for any unit weighing matrix. -/
theorem IsUnitWeighingMatrix.conjTranspose_mul {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsUnitWeighingMatrix w W) :
    Wᴴ * W = (w : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  by_cases hn : n = 0
  · subst hn
    ext i
    exact i.elim0
  · by_cases hw : w = 0
    · subst hw
      have hW0 : W = 0 := by
        by_contra hne
        exact Nat.lt_irrefl 0
          ((hW.ne_zero_iff_pos_weight (Nat.pos_of_ne_zero hn)).mp hne)
      simp [hW0]
    · have hwc : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw
      have hright : W * ((w : ℂ)⁻¹ • Wᴴ) = 1 := by
        rw [Matrix.mul_smul, hW.2, smul_smul, inv_mul_cancel₀ hwc, one_smul]
      have hleft : ((w : ℂ)⁻¹ • Wᴴ) * W = 1 := mul_eq_one_comm.mp hright
      calc
        Wᴴ * W = (w : ℂ) • (((w : ℂ)⁻¹ • Wᴴ) * W) := by
          rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hwc, one_smul]
        _ = (w : ℂ) • 1 := by rw [hleft]

/-- Distinct rows of a positive-weight unit weighing matrix are unequal (`W i₁ ≠ W i₂`). -/
theorem IsUnitWeighingMatrix.row_injective_of_pos_weight {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsUnitWeighingMatrix w W) (hw : 0 < w) :
    Function.Injective (fun i : Fin n ↦ W i) := by
  intro i₁ i₂ heq
  by_contra hne
  have hoff : (W * Wᴴ) i₁ i₂ = 0 := by
    rw [hW.2]
    simp [hne]
  have hdiag : (W * Wᴴ) i₁ i₁ = (w : ℂ) := by
    rw [hW.2]
    simp
  have heq_mul : (W * Wᴴ) i₁ i₂ = (W * Wᴴ) i₁ i₁ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : W i₁ j = W i₂ j := congrFun heq j
    rw [hij]
  have hw0 : (w : ℂ) = 0 := hdiag.symm.trans (heq_mul.symm.trans hoff)
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)) hw0

/-- Monomial equivalence over `unitCircleSubgroup` preserves `IsUnitWeighingMatrix w`. -/
theorem IsUnitWeighingMatrix.of_isMonomialEquiv {n w : ℕ} {W B : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsUnitWeighingMatrix w W) (heq : IsMonomialEquiv unitCircleSubgroup W B) :
    IsUnitWeighingMatrix w B := by
  rcases heq with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  refine ⟨mul_mem_tZeroMatrices_right (mul_mem_tZeroMatrices_left hM₁ hW.1) hM₂, ?_⟩
  have hU₁ : M₁ * M₁ᴴ = 1 :=
    mul_conjTranspose_eq_one_of_mem_monomialTMatrices_unitCircleSubgroup hM₁
  have hU₂ : M₂ * M₂ᴴ = 1 :=
    mul_conjTranspose_eq_one_of_mem_monomialTMatrices_unitCircleSubgroup hM₂
  calc
    (M₁ * W * M₂) * (M₁ * W * M₂)ᴴ
      = M₁ * W * (M₂ * M₂ᴴ) * Wᴴ * M₁ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = M₁ * (W * Wᴴ) * M₁ᴴ := by
          rw [hU₂, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (w : ℂ) • (M₁ * M₁ᴴ) := by
          rw [hW.2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = (w : ℂ) • 1 := by rw [hU₁]

/-- A *unit Hadamard matrix* of order `n` is a unit weighing matrix of order `n` with weight
`w = n`. -/
def IsUnitHadamardMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsUnitWeighingMatrix n W

theorem isUnitHadamardMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    IsUnitHadamardMatrix W = IsUnitWeighingMatrix n W := rfl

@[simp, grind =]
theorem isUnitHadamardMatrix_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} :
    IsUnitHadamardMatrix W ↔ IsUnitWeighingMatrix n W := Iff.rfl

/-- Exact equivalence between `IsUnitHadamardMatrix` and Mathlib's `Matrix.IsHadamard` over `ℂ`. -/
theorem isUnitHadamardMatrix_iff_isHadamard {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} :
    IsUnitHadamardMatrix W ↔ W.IsHadamard := by
  classical
  rw [IsUnitHadamardMatrix, IsUnitWeighingMatrix, Matrix.isHadamard_iff]
  constructor
  · intro hW
    have hW_Typed : IsUnitWeighingMatrix n W := hW
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · have hcard : (Finset.univ.filter fun k : Fin n ↦ W i k ≠ 0).card = n :=
        hW_Typed.card_row_support_eq i
      have hall : Finset.univ.filter (fun k : Fin n ↦ W i k ≠ 0) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard])
      have hne : W i j ≠ 0 := by
        have hmem : j ∈ Finset.univ.filter (fun k : Fin n ↦ W i k ≠ 0) := by
          rw [hall]
          exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hmem).2
      have h1 : W i j * star (W i j) = 1 :=
        mul_star_self_eq_one_of_mem_unitCircleZero (hW.1 i j) hne
      rw [Unitary.mem_iff]
      exact ⟨mul_comm (W i j) (star (W i j)) ▸ h1, h1⟩
    · simpa using hW.2
    · simpa using hW_Typed.conjTranspose_mul
  · rintro ⟨hmem, hmul, _⟩
    refine ⟨fun i j ↦ ?_, by simpa using hmul⟩
    rw [mem_unitSubgroupWithZero_unitCircleSubgroup_iff]
    have h1 : star (W i j) * W i j = 1 := (Unitary.mem_iff.mp (hmem i j)).1
    have hnorm_mul : ‖star (W i j) * W i j‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, norm_star] at hnorm_mul
    have hnn : 0 ≤ ‖W i j‖ := norm_nonneg _
    exact Or.inl (by nlinarith)

/-- A classical *weighing matrix* of order `n` and weight `w` is a unit weighing matrix whose
entries all lie in `{0, 1, -1}`. -/
def IsClassicalWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsUnitWeighingMatrix w W ∧ ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1

theorem isClassicalWeighingMatrix_def {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) :
    IsClassicalWeighingMatrix w W =
      (IsUnitWeighingMatrix w W ∧ ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) := rfl

@[simp, grind =]
theorem isClassicalWeighingMatrix_iff {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} :
    IsClassicalWeighingMatrix w W ↔
      IsUnitWeighingMatrix w W ∧ ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1 := Iff.rfl

end Papers.arxiv_1610_07389

end

public section

namespace Papers.arxiv_1610_07389

private noncomputable local instance instDecidableEqUnitCircleEmbed :
    DecidableEq (WithBot (WithTop (ℝ ×ₗ ℝ))) :=
  Classical.decEq _

private noncomputable def unitCircleOrderEmbed (x : TZero unitCircleSubgroup) :
    WithBot (WithTop (ℝ ×ₗ ℝ)) :=
  @ite _ (x = 1) (Classical.propDecidable _) ⊥
    (@ite _ (x = 0) (Classical.propDecidable _) (WithBot.some (⊤ : WithTop (ℝ ×ₗ ℝ)))
      (WithBot.some (WithTop.some (toLex (-x.val.re, -x.val.im)))))

private lemma unitCircleOrderEmbed_one :
    unitCircleOrderEmbed 1 = ⊥ :=
  (@ite_eq_left_iff _ ((1 : TZero unitCircleSubgroup) = 1) (Classical.propDecidable _) _ _).mpr
    fun h ↦ (h rfl).elim

private lemma unitCircleOrderEmbed_zero :
    unitCircleOrderEmbed 0 = WithBot.some (⊤ : WithTop (ℝ ×ₗ ℝ)) := by
  have h01 : (0 : TZero unitCircleSubgroup) ≠ 1 := (TZero.one_ne_zero unitCircleSubgroup).symm
  dsimp only [unitCircleOrderEmbed]
  rw [(@ite_eq_right_iff _ ((0 : TZero unitCircleSubgroup) = 1) (Classical.propDecidable _) _ _).mpr
    fun h ↦ (h01 h).elim]
  exact (@ite_eq_left_iff _ ((0 : TZero unitCircleSubgroup) = 0)
    (Classical.propDecidable _) _ _).mpr fun h ↦ (h rfl).elim

private lemma unitCircleOrderEmbed_of_ne {x : TZero unitCircleSubgroup}
    (hx1 : x ≠ 1) (hx0 : x ≠ 0) :
    unitCircleOrderEmbed x =
      WithBot.some (WithTop.some (toLex (-x.val.re, -x.val.im))) := by
  dsimp only [unitCircleOrderEmbed]
  rw [(@ite_eq_right_iff _ (x = 1) (Classical.propDecidable _) _ _).mpr fun h ↦ (hx1 h).elim]
  exact (@ite_eq_right_iff _ (x = 0) (Classical.propDecidable _) _ _).mpr fun h ↦ (hx0 h).elim

private lemma unitCircleOrderEmbed_injective :
    Function.Injective unitCircleOrderEmbed := by
  intro x y hxy
  by_cases hx1 : x = 1
  · subst hx1
    rw [unitCircleOrderEmbed_one] at hxy
    by_cases hy1 : y = 1
    · exact hy1.symm
    · by_cases hy0 : y = 0
      · subst hy0
        rw [unitCircleOrderEmbed_zero] at hxy
        cases hxy
      · rw [unitCircleOrderEmbed_of_ne hy1 hy0] at hxy
        cases hxy
  · by_cases hx0 : x = 0
    · subst hx0
      rw [unitCircleOrderEmbed_zero] at hxy
      by_cases hy1 : y = 1
      · subst hy1
        rw [unitCircleOrderEmbed_one] at hxy
        cases hxy
      · by_cases hy0 : y = 0
        · exact hy0.symm
        · rw [unitCircleOrderEmbed_of_ne hy1 hy0] at hxy
          cases WithBot.coe_inj.mp hxy
    · rw [unitCircleOrderEmbed_of_ne hx1 hx0] at hxy
      by_cases hy1 : y = 1
      · subst hy1
        rw [unitCircleOrderEmbed_one] at hxy
        cases hxy
      · by_cases hy0 : y = 0
        · subst hy0
          rw [unitCircleOrderEmbed_zero] at hxy
          cases WithBot.coe_inj.mp hxy
        · rw [unitCircleOrderEmbed_of_ne hy1 hy0] at hxy
          have hp := Prod.ext_iff.mp (ofLex_inj.mpr (WithTop.coe_inj.mp (WithBot.coe_inj.mp hxy)))
          exact TZero.ext (Complex.ext (neg_inj.mp hp.1) (neg_inj.mp hp.2))

/-- Explicit intended-domain linear order on `TZero unitCircleSubgroup` ($S^1 \cup \{0\}$) placing
`1` at the minimum and `0` at the maximum. -/
@[instance_reducible]
noncomputable def unitCircleLinearOrder : LinearOrder (TZero unitCircleSubgroup) :=
  LinearOrder.lift' unitCircleOrderEmbed unitCircleOrderEmbed_injective

/-- `unitCircleLinearOrder` satisfies `IsTZeroLinearOrder unitCircleSubgroup`. -/
theorem isTZeroLinearOrder_unitCircle :
    @IsTZeroLinearOrder ℂ _ unitCircleSubgroup unitCircleLinearOrder := by
  let _ : LinearOrder (TZero unitCircleSubgroup) := unitCircleLinearOrder
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change unitCircleOrderEmbed 1 ≤ unitCircleOrderEmbed x
    rw [unitCircleOrderEmbed_one]
    exact bot_le
  · change unitCircleOrderEmbed x ≤ unitCircleOrderEmbed 0
    rw [unitCircleOrderEmbed_zero]
    by_cases hx1 : x = 1
    · rw [hx1, unitCircleOrderEmbed_one]
      exact bot_le
    · by_cases hx0 : x = 0
      · rw [hx0, unitCircleOrderEmbed_zero]
      · rw [unitCircleOrderEmbed_of_ne hx1 hx0]
        exact WithBot.coe_le_coe.mpr le_top

end Papers.arxiv_1610_07389

end
