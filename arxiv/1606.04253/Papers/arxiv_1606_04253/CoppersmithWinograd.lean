module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Vladimir Lysikov,
"On degeneration of tensors and algebras", arXiv:1606.04253 (arXiv:1606.04253v1),
https://arxiv.org/abs/1606.04253 (MFCS 2016, LIPIcs vol. 58, pp. 19:1–19:11, 2016,
DOI: 10.4230/LIPIcs.MFCS.2016.19). Copyright © 2016 Markus Bläser and Vladimir Lysikov,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_1606_04253.AssociativeAlgebras

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Coppersmith–Winograd Tensor, Approximate Decomposition, and Binding

This module formalizes the first part of Section 3.4 (lines 341–395) of Bläser and Lysikov
(`arXiv:1606.04253v1`), defining the Coppersmith–Winograd tensor `T_CW`, its printed literal
variant `cwTensorLit`, the approximate polyadic decomposition Eq. (2) of border rank `q + 2`,
and the binding property recovering the unital bilinear map `cwUnitalBilin`.

## Main declarations

* `Papers.arxiv_1606_04253.cw0`, `Papers.arxiv_1606_04253.cw1`,
  `Papers.arxiv_1606_04253.cw2`, `cwVec₀`, `cwVec₁`, `cwVec₂`, `cwDual₀`, `cwDual₁`, `cwDual₂`,
  `Papers.arxiv_1606_04253.cwTensor`, `Papers.arxiv_1606_04253.cwTensorLit`:
  Coppersmith–Winograd basis, dual basis, `T_CW`, and printed literal tensor `cwTensorLit`.
* `Papers.arxiv_1606_04253.cwApproxCoeff`, `Papers.arxiv_1606_04253.cwApproxVec`,
  `Papers.arxiv_1606_04253.cwApproxTensor`,
  `Papers.arxiv_1606_04253.hasTensorLimitAtZero_cwApproxTensor`,
  `Papers.arxiv_1606_04253.borderRank_cwTensor_le`: approximate decomposition (Eq. (2)) and
  border rank bound `R̲(T_CW) ≤ q + 2`.
* `Papers.arxiv_1606_04253.cwUnitalBilin`, `Papers.arxiv_1606_04253.cwBilinLit`,
  `Papers.arxiv_1606_04253.isBindingOfFormat_cwTensor`,
  `Papers.arxiv_1606_04253.isBinding_cwTensor`,
  `Papers.arxiv_1606_04253.unitalBilinOfFullRankSlices_cwTensor_eq`,
  `Papers.arxiv_1606_04253.isEquivalent_cwTensor_cwUnitalBilin`,
  `Papers.arxiv_1606_04253.hasMinimalBorderRank_cwTensor`,
  `Papers.arxiv_1606_04253.borderRank_cwTensor_eq`: binding, unital map, and minimal border
  rank `R̲(T_CW) = q + 2`.

## Source correspondence

* Section 3.4 (lines 341–395, Eq. (2)) of `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`).

## Formalization Notes

In `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`), the display for `T_CW` (line 354) prints the
final term as `e^{[2]} \otimes e^{[2]} \otimes e^{[0]}` instead of `e^{[0]}` in mode 2, and the
display for the bilinear map (lines 389–390) prints `\alpha^{[0]} \otimes \alpha^{[0]} \otimes
e^{[0]}` instead of `\alpha^{[0]} \otimes \alpha^{[2]} \otimes e^{[0]}`. Both literal variants
(`cwTensorLit`, `cwBilinLit`) are defined here and refuted in `CoppersmithWinogradAlgebra`; see
`README.md` (`## Formalization Notes`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1606_04253

/-! ### Basis indices, basis/dual vectors, and `T_CW` vs `T_CW^lit` -/
section BasisAndTensor

/-- Index `0` in `Fin (q + 2)`, corresponding to `e^{[0]}` in `T_CW`. -/
def cw0 (q : ℕ) : Fin (q + 2) := 0
/-- Index `i + 1` in `Fin (q + 2)` for `i : Fin q`, corresponding to `e^{[1]}_i` in `T_CW`. -/
def cw1 {q : ℕ} (i : Fin q) : Fin (q + 2) := i.succ.castSucc
/-- Index `q + 1` in `Fin (q + 2)`, corresponding to `e^{[2]}` in `T_CW`. -/
def cw2 (q : ℕ) : Fin (q + 2) := Fin.last (q + 1)
theorem cw0_def (q : ℕ) : cw0 q = 0 := by rfl
theorem cw1_def {q : ℕ} (i : Fin q) : cw1 i = i.succ.castSucc := by rfl
theorem cw2_def (q : ℕ) : cw2 q = Fin.last (q + 1) := by rfl
@[simp] theorem cw0_val (q : ℕ) : (cw0 q : ℕ) = 0 := by rfl
@[simp] theorem cw1_val {q : ℕ} (i : Fin q) : (cw1 i : ℕ) = i.1 + 1 := by rfl
@[simp] theorem cw2_val (q : ℕ) : (cw2 q : ℕ) = q + 1 := by rfl
theorem cw0_eq_castSucc (q : ℕ) : cw0 q = Fin.castSucc (0 : Fin (q + 1)) := by rfl
theorem cw1_eq_castSucc {q : ℕ} (i : Fin q) : cw1 i = Fin.castSucc i.succ := by rfl
theorem cw2_eq_last (q : ℕ) : cw2 q = Fin.last (q + 1) := by rfl
@[simp] theorem cw0_ne_cw1 (q : ℕ) (i : Fin q) : cw0 q ≠ cw1 i := by simp [Fin.ext_iff]
@[simp] theorem cw1_ne_cw0 (q : ℕ) (i : Fin q) : cw1 i ≠ cw0 q := (cw0_ne_cw1 q i).symm
@[simp] theorem cw0_ne_cw2 (q : ℕ) : cw0 q ≠ cw2 q := by simp [Fin.ext_iff]
@[simp] theorem cw2_ne_cw0 (q : ℕ) : cw2 q ≠ cw0 q := (cw0_ne_cw2 q).symm
@[simp] theorem cw1_ne_cw2 {q : ℕ} (i : Fin q) : cw1 i ≠ cw2 q := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [cw1_val, cw2_val] at hv; omega
@[simp] theorem cw2_ne_cw1 {q : ℕ} (i : Fin q) : cw2 q ≠ cw1 i := (cw1_ne_cw2 i).symm
theorem cw1_injective {q : ℕ} : Function.Injective (cw1 (q := q)) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [cw1_val] at hv; omega)
@[simp] theorem cw1_inj {q : ℕ} {i j : Fin q} : cw1 i = cw1 j ↔ i = j := cw1_injective.eq_iff

/-- Decomposition of a sum over `Fin (q + 2)` into `cw0 q`, `cw1 i`, and `cw2 q`. -/
theorem cwSum_eq {M : Type*} [AddCommMonoid M] (q : ℕ) (f : Fin (q + 2) → M) :
    (∑ x : Fin (q + 2), f x) = f (cw0 q) + (∑ i : Fin q, f (cw1 i)) + f (cw2 q) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]; rfl
private lemma cwRowSum_eq {M : Type*} [AddCommMonoid M] (q : ℕ) (f : Fin (q + 2) → M) :
    (∑ x : Fin (q + 2), f x) = (∑ i : Fin q, f i.castSucc.castSucc) +
      f (Fin.last q).castSucc + f (Fin.last (q + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

/-- Case split on `Fin (q + 2)` in column-basis order `{cw0 q, cw1 i, cw2 q}`. -/
@[elab_as_elim] theorem cwCol_cases {q : ℕ} {P : Fin (q + 2) → Prop}
    (h0 : P (cw0 q)) (h1 : ∀ i : Fin q, P (cw1 i)) (h2 : P (cw2 q))
    (c : Fin (q + 2)) : P c := Fin.lastCases h2 (Fin.cases h0 h1) c

/-- Universal quantifier equivalence on `Fin (q + 2)` in column-basis order. -/
theorem cwCol_forall {q : ℕ} {P : Fin (q + 2) → Prop} :
    (∀ c : Fin (q + 2), P c) ↔ P (cw0 q) ∧ (∀ j : Fin q, P (cw1 j)) ∧ P (cw2 q) :=
  ⟨fun h ↦ ⟨h _, fun _ ↦ h _, h _⟩, fun ⟨h0, h1, h2⟩ c ↦ cwCol_cases h0 h1 h2 c⟩

section Vectors
variable (k : Type*) [CommRing k]

/-- Standard basis vector `e^{[0]}` in `Fin (q + 2) → k`. -/
def cwVec₀ (q : ℕ) : Fin (q + 2) → k := Pi.single (cw0 q) 1
/-- Standard basis vector `e^{[1]}_i` in `Fin (q + 2) → k`. -/
def cwVec₁ {q : ℕ} (i : Fin q) : Fin (q + 2) → k := Pi.single (cw1 i) 1
/-- Standard basis vector `e^{[2]}` in `Fin (q + 2) → k`. -/
def cwVec₂ (q : ℕ) : Fin (q + 2) → k := Pi.single (cw2 q) 1
theorem cwVec₀_def (q : ℕ) : cwVec₀ k q = Pi.single (cw0 q) 1 := by rfl
theorem cwVec₁_def {q : ℕ} (i : Fin q) : cwVec₁ k i = Pi.single (cw1 i) 1 := by rfl
theorem cwVec₂_def (q : ℕ) : cwVec₂ k q = Pi.single (cw2 q) 1 := by rfl
@[simp] theorem cwVec₀_apply (q : ℕ) (j : Fin (q + 2)) :
    cwVec₀ k q j = if j = cw0 q then 1 else 0 := by simp [cwVec₀_def, Pi.single_apply]
@[simp] theorem cwVec₁_apply {q : ℕ} (i : Fin q) (j : Fin (q + 2)) :
    cwVec₁ k i j = if j = cw1 i then 1 else 0 := by simp [cwVec₁_def, Pi.single_apply]
@[simp] theorem cwVec₂_apply (q : ℕ) (j : Fin (q + 2)) :
    cwVec₂ k q j = if j = cw2 q then 1 else 0 := by simp [cwVec₂_def, Pi.single_apply]

/-- Dual basis vector `α^{[0]}` in `Module.Dual k (Fin (q + 2) → k)`. -/
def cwDual₀ (q : ℕ) : Module.Dual k (Fin (q + 2) → k) := LinearMap.proj (cw0 q)
/-- Dual basis vector `α^{[1]}_i` in `Module.Dual k (Fin (q + 2) → k)`. -/
def cwDual₁ {q : ℕ} (i : Fin q) : Module.Dual k (Fin (q + 2) → k) := LinearMap.proj (cw1 i)
/-- Dual basis vector `α^{[2]}` in `Module.Dual k (Fin (q + 2) → k)`. -/
def cwDual₂ (q : ℕ) : Module.Dual k (Fin (q + 2) → k) := LinearMap.proj (cw2 q)
theorem cwDual₀_def (q : ℕ) : cwDual₀ k q = LinearMap.proj (cw0 q) := by rfl
theorem cwDual₁_def {q : ℕ} (i : Fin q) : cwDual₁ k i = LinearMap.proj (cw1 i) := by rfl
theorem cwDual₂_def (q : ℕ) : cwDual₂ k q = LinearMap.proj (cw2 q) := by rfl
@[simp] theorem cwDual₀_apply (q : ℕ) (v : Fin (q + 2) → k) : cwDual₀ k q v = v (cw0 q) := by rfl
@[simp] theorem cwDual₁_apply {q : ℕ} (i : Fin q) (v : Fin (q + 2) → k) :
    cwDual₁ k i v = v (cw1 i) := by rfl
@[simp] theorem cwDual₂_apply (q : ℕ) (v : Fin (q + 2) → k) : cwDual₂ k q v = v (cw2 q) := by rfl

/-- Expansion of any vector `v : Fin (q + 2) → k` in the Coppersmith–Winograd basis. -/
theorem cwVec_eq_sum {q : ℕ} (v : Fin (q + 2) → k) :
    v = cwDual₀ k q v • cwVec₀ k q + (∑ i : Fin q, cwDual₁ k i v • cwVec₁ k i) +
      cwDual₂ k q v • cwVec₂ k q := by ext x; refine cwCol_cases ?_ ?_ ?_ x <;> simp

/-- Expansion of any linear form `α : Module.Dual k (Fin (q + 2) → k)` in the dual basis. -/
theorem cwDual_eq_sum {q : ℕ} (α : Module.Dual k (Fin (q + 2) → k)) :
    α = α (cwVec₀ k q) • cwDual₀ k q + (∑ i : Fin q, α (cwVec₁ k i) • cwDual₁ k i) +
      α (cwVec₂ k q) • cwDual₂ k q := LinearMap.ext fun v ↦ by
  conv_lhs => rw [cwVec_eq_sum k v]
  simp [LinearMap.sum_apply, mul_comm]

/-- The intended symmetric Coppersmith–Winograd tensor `T_CW` of format `(q + 2)^3`. -/
def cwTensor (q : ℕ) : Tensor3 k (Fin (q + 2) → k) (Fin (q + 2) → k) (Fin (q + 2) → k) :=
  (∑ i : Fin q, (pureTensor3 (cwVec₀ k q) (cwVec₁ k i) (cwVec₁ k i) +
    pureTensor3 (cwVec₁ k i) (cwVec₀ k q) (cwVec₁ k i) + pureTensor3 (cwVec₁ k i) (cwVec₁ k i)
    (cwVec₀ k q))) + pureTensor3 (cwVec₀ k q) (cwVec₀ k q) (cwVec₂ k q) + pureTensor3
    (cwVec₀ k q) (cwVec₂ k q) (cwVec₀ k q) + pureTensor3 (cwVec₂ k q) (cwVec₀ k q) (cwVec₀ k q)
theorem cwTensor_def (q : ℕ) : cwTensor k q = (∑ i : Fin q, (pureTensor3 (cwVec₀ k q)
    (cwVec₁ k i) (cwVec₁ k i) + pureTensor3 (cwVec₁ k i) (cwVec₀ k q) (cwVec₁ k i) +
    pureTensor3 (cwVec₁ k i) (cwVec₁ k i) (cwVec₀ k q))) + pureTensor3 (cwVec₀ k q) (cwVec₀ k q)
    (cwVec₂ k q) + pureTensor3 (cwVec₀ k q) (cwVec₂ k q) (cwVec₀ k q) +
    pureTensor3 (cwVec₂ k q) (cwVec₀ k q) (cwVec₀ k q) := by rfl

/-- The literal Coppersmith–Winograd tensor printed on lines 348–355 of `20-blaeser-lysikov.tex`,
with `e^{[2]} ⊗ e^{[2]} ⊗ e^{[0]}` as the final term. -/
def cwTensorLit (q : ℕ) : Tensor3 k (Fin (q + 2) → k) (Fin (q + 2) → k) (Fin (q + 2) → k) :=
  (∑ i : Fin q, (pureTensor3 (cwVec₀ k q) (cwVec₁ k i) (cwVec₁ k i) +
    pureTensor3 (cwVec₁ k i) (cwVec₀ k q) (cwVec₁ k i) + pureTensor3 (cwVec₁ k i) (cwVec₁ k i)
    (cwVec₀ k q))) + pureTensor3 (cwVec₀ k q) (cwVec₀ k q) (cwVec₂ k q) + pureTensor3
    (cwVec₀ k q) (cwVec₂ k q) (cwVec₀ k q) + pureTensor3 (cwVec₂ k q) (cwVec₂ k q) (cwVec₀ k q)
theorem cwTensorLit_def (q : ℕ) : cwTensorLit k q = (∑ i : Fin q, (pureTensor3 (cwVec₀ k q)
    (cwVec₁ k i) (cwVec₁ k i) + pureTensor3 (cwVec₁ k i) (cwVec₀ k q) (cwVec₁ k i) +
    pureTensor3 (cwVec₁ k i) (cwVec₁ k i) (cwVec₀ k q))) + pureTensor3 (cwVec₀ k q) (cwVec₀ k q)
    (cwVec₂ k q) + pureTensor3 (cwVec₀ k q) (cwVec₂ k q) (cwVec₀ k q) +
    pureTensor3 (cwVec₂ k q) (cwVec₂ k q) (cwVec₀ k q) := by rfl
end Vectors
end BasisAndTensor

/-! ### Approximate polyadic decomposition (Eq. (2)) and border rank bound -/
section ApproxDecomp
variable (k : Type*) [Field k]

/-- Scalar coefficients in the approximate polyadic decomposition (Eq. (2)) of `T_CW`. -/
noncomputable def cwApproxCoeff (q : ℕ) : Fin (q + 2) → RatFunc k :=
  Fin.lastCases ((RatFunc.X : RatFunc k)⁻¹ ^ 3 - (q : RatFunc k) * (RatFunc.X : RatFunc k)⁻¹ ^ 2)
    (Fin.lastCases (-(RatFunc.X : RatFunc k)⁻¹ ^ 3) fun _ : Fin q ↦ (RatFunc.X : RatFunc k)⁻¹ ^ 2)
theorem cwApproxCoeff_def (q : ℕ) : cwApproxCoeff k q = Fin.lastCases ((RatFunc.X : RatFunc k)⁻¹
    ^ 3 - (q : RatFunc k) * (RatFunc.X : RatFunc k)⁻¹ ^ 2) (Fin.lastCases
      (-(RatFunc.X : RatFunc k)⁻¹ ^ 3) fun _ : Fin q ↦ (RatFunc.X : RatFunc k)⁻¹ ^ 2) := by rfl
@[simp] theorem cwApproxCoeff_castSucc {q : ℕ} (i : Fin q) : cwApproxCoeff k q
    i.castSucc.castSucc = (RatFunc.X : RatFunc k)⁻¹ ^ 2 := by simp [cwApproxCoeff_def]
@[simp] theorem cwApproxCoeff_penult (q : ℕ) : cwApproxCoeff k q (Fin.last q).castSucc =
    -(RatFunc.X : RatFunc k)⁻¹ ^ 3 := by simp [cwApproxCoeff_def]
@[simp] theorem cwApproxCoeff_last (q : ℕ) : cwApproxCoeff k q (Fin.last (q + 1)) =
    (RatFunc.X : RatFunc k)⁻¹ ^ 3 - (q : RatFunc k) * (RatFunc.X : RatFunc k)⁻¹ ^ 2 := by
  simp [cwApproxCoeff_def]

/-- Vector factors in the approximate polyadic decomposition (Eq. (2)) of `T_CW`. -/
noncomputable def cwApproxVec (q : ℕ) : Fin (q + 2) → EpsSpace k (Fin (q + 2) → k) :=
  Fin.lastCases (toEps k (cwVec₀ k q) + (RatFunc.X : RatFunc k) ^ 3 • toEps k (cwVec₂ k q))
    (Fin.lastCases
      (toEps k (cwVec₀ k q) + (RatFunc.X : RatFunc k) ^ 2 • ∑ i : Fin q, toEps k (cwVec₁ k i))
      fun i : Fin q ↦ toEps k (cwVec₀ k q) + (RatFunc.X : RatFunc k) • toEps k (cwVec₁ k i))
theorem cwApproxVec_def (q : ℕ) : cwApproxVec k q = Fin.lastCases (toEps k (cwVec₀ k q) +
    (RatFunc.X : RatFunc k) ^ 3 • toEps k (cwVec₂ k q)) (Fin.lastCases (toEps k (cwVec₀ k q) +
      (RatFunc.X : RatFunc k) ^ 2 • ∑ i : Fin q, toEps k (cwVec₁ k i)) fun i : Fin q ↦
      toEps k (cwVec₀ k q) + (RatFunc.X : RatFunc k) • toEps k (cwVec₁ k i)) := by rfl
@[simp] theorem cwApproxVec_castSucc {q : ℕ} (i : Fin q) : cwApproxVec k q i.castSucc.castSucc =
    toEps k (cwVec₀ k q) + (RatFunc.X : RatFunc k) • toEps k (cwVec₁ k i) := by
  simp [cwApproxVec_def]
@[simp] theorem cwApproxVec_penult (q : ℕ) : cwApproxVec k q (Fin.last q).castSucc =
    toEps k (cwVec₀ k q) + (RatFunc.X : RatFunc k) ^ 2 • ∑ i : Fin q, toEps k (cwVec₁ k i) := by
  simp [cwApproxVec_def]
@[simp] theorem cwApproxVec_last (q : ℕ) : cwApproxVec k q (Fin.last (q + 1)) =
    toEps k (cwVec₀ k q) + (RatFunc.X : RatFunc k) ^ 3 • toEps k (cwVec₂ k q) := by
  simp [cwApproxVec_def]

/-- Approximate rank-`(q + 2)` polyadic decomposition `cwApproxTensor k q` (Eq. (2)). -/
noncomputable def cwApproxTensor (q : ℕ) : Tensor3 (RatFunc k) (EpsSpace k (Fin (q + 2) → k))
    (EpsSpace k (Fin (q + 2) → k)) (EpsSpace k (Fin (q + 2) → k)) :=
  ∑ s : Fin (q + 2),
    pureTensor3 (cwApproxCoeff k q s • cwApproxVec k q s) (cwApproxVec k q s) (cwApproxVec k q s)
theorem cwApproxTensor_def (q : ℕ) : cwApproxTensor k q = ∑ s : Fin (q + 2), pureTensor3
    (cwApproxCoeff k q s • cwApproxVec k q s) (cwApproxVec k q s) (cwApproxVec k q s) := by rfl

private lemma pureTensor3_add_smul_cube {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (a b : V) (c t : R) : pureTensor3 (k := R) (c • (a + t • b)) (a + t • b) (a + t • b) =
      c • pureTensor3 (k := R) a a a + (c * t) • (pureTensor3 (k := R) a a b +
        pureTensor3 (k := R) a b a + pureTensor3 (k := R) b a a) +
        (c * t ^ 2) • (pureTensor3 (k := R) a b b + pureTensor3 (k := R) b a b +
          pureTensor3 (k := R) b b a) + (c * t ^ 3) • pureTensor3 (k := R) b b b := by
  simp only [pureTensor3_add_left, pureTensor3_add_mid, pureTensor3_add_right,
    pureTensor3_smul_left, pureTensor3_smul_mid, pureTensor3_smul_right, smul_add, smul_smul]
  module
private lemma hasTensorLimitAtZero_X_mul_toEps {V₁ V₂ V₃ : Type*} [AddCommGroup V₁]
    [AddCommGroup V₂] [AddCommGroup V₃] [Module k V₁] [Module k V₂] [Module k V₃]
    {q : RatFunc k} (hq : IsRegularAtZero q) (T : Tensor3 k V₁ V₂ V₃) :
    HasTensorLimitAtZero (((RatFunc.X : RatFunc k) * q) • toEpsTensor3 T) 0 := by
  simpa [evalAtZero_mul isRegularAtZero_X hq] using
    (hasTensorLimitAtZero_toEpsTensor3 T).smul_ratFunc (isRegularAtZero_X.mul hq)
private lemma cwApprox_sum_cancel {R M : Type*} [CommRing R] (X Y : R) (q : ℕ) [AddCommGroup M]
    [Module R M] (a₀ a₁ a₂ b₁ b₂ b₃ b₄ b₅ b₆ : M) :
    (((q : R) * Y ^ 2) • a₀ + Y • a₁ + a₂ + X • b₁) +
      ((-(Y ^ 3)) • a₀ + (-Y) • a₁ + (-X) • b₂ + (-(X ^ 3)) • b₃) +
      ((Y ^ 3 - (q : R) * Y ^ 2) • a₀ + (1 - (q : R) * X) • b₄ +
        (X ^ 3 - (q : R) * X ^ 4) • b₅ + (X ^ 6 - (q : R) * X ^ 7) • b₆) =
      (a₂ + b₄) + ((X * 1) • b₁ + (X * (-1)) • b₂ + (X * (-(X ^ 2))) • b₃ +
        (X * (-(q : R))) • b₄ + (X * (X ^ 2 - (q : R) * X ^ 3)) • b₅ +
        (X * (X ^ 5 - (q : R) * X ^ 6)) • b₆) := by module

/-- The approximate polyadic decomposition `cwApproxTensor k q` (Eq. (2)) converges to
`cwTensor k q` at `ε = 0` over any field `k`. -/
theorem hasTensorLimitAtZero_cwApproxTensor (q : ℕ) :
    HasTensorLimitAtZero (cwApproxTensor k q) (cwTensor k q) := by
  let e₀ := cwVec₀ k q; let e₁ := cwVec₁ k (q := q); let e₂ := cwVec₂ k q; let S := ∑ i, e₁ i
  let X : RatFunc k := RatFunc.X; have hX : X ≠ 0 := RatFunc.X_ne_zero
  let E₀ := toEps k e₀; let E₁ i := toEps k (e₁ i); let E₂ := toEps k e₂
  let ES := ∑ i : Fin q, E₁ i; have hES : ES = toEps k S := by simp [ES, S, map_sum, E₁]
  let P3 (a b c : EpsSpace k (Fin (q + 2) → k)) := pureTensor3 (k := RatFunc k) a b c
  let s1 (a b : EpsSpace k (Fin (q + 2) → k)) := P3 a a b + P3 a b a + P3 b a a
  let s2 (a b : EpsSpace k (Fin (q + 2) → k)) := P3 a b b + P3 b a b + P3 b b a
  let pk (a b c : Fin (q + 2) → k) := pureTensor3 (k := k) a b c
  let T₁ := ∑ i : Fin q, pk (e₁ i) (e₁ i) (e₁ i); let T₃ := pk S S S; let T₆ := pk e₂ e₂ e₂
  let T₂ := pk e₀ S S + pk S e₀ S + pk S S e₀
  let T₄ := pk e₀ e₀ e₂ + pk e₀ e₂ e₀ + pk e₂ e₀ e₀
  let T₅ := pk e₀ e₂ e₂ + pk e₂ e₀ e₂ + pk e₂ e₂ e₀
  let rem := (X * 1) • toEpsTensor3 T₁ + (X * (-1)) • toEpsTensor3 T₂ +
    (X * (-(X ^ 2))) • toEpsTensor3 T₃ + (X * (-(q : RatFunc k))) • toEpsTensor3 T₄ +
    (X * (X ^ 2 - (q : RatFunc k) * X ^ 3)) • toEpsTensor3 T₅ +
    (X * (X ^ 5 - (q : RatFunc k) * X ^ 6)) • toEpsTensor3 T₆
  let f s := P3 (cwApproxCoeff k q s • cwApproxVec k q s) (cwApproxVec k q s) (cwApproxVec k q s)
  have hdecomp : cwApproxTensor k q = toEpsTensor3 (cwTensor k q) + rem := by
    rw [cwApproxTensor_def, cwRowSum_eq]
    obtain ⟨p1, p2, p3, q1, q2, q3, r1, r2, r3⟩ : X⁻¹ ^ 2 * X = X⁻¹ ∧ X⁻¹ ^ 2 * X ^ 2 = 1 ∧
        X⁻¹ ^ 2 * X ^ 3 = X ∧ -(X⁻¹ ^ 3) * X ^ 2 = -X⁻¹ ∧ -(X⁻¹ ^ 3) * (X ^ 2) ^ 2 = -X ∧
        -(X⁻¹ ^ 3) * (X ^ 2) ^ 3 = -(X ^ 3) ∧
        (X⁻¹ ^ 3 - (q : RatFunc k) * X⁻¹ ^ 2) * X ^ 3 = 1 - (q : RatFunc k) * X ∧
        (X⁻¹ ^ 3 - (q : RatFunc k) * X⁻¹ ^ 2) * (X ^ 3) ^ 2 = X ^ 3 - (q : RatFunc k) * X ^ 4 ∧
        (X⁻¹ ^ 3 - (q : RatFunc k) * X⁻¹ ^ 2) * (X ^ 3) ^ 3 =
          X ^ 6 - (q : RatFunc k) * X ^ 7 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hX]
    have hterm (i : Fin q) : f i.castSucc.castSucc = X⁻¹ ^ 2 • P3 E₀ E₀ E₀ +
        X⁻¹ • s1 E₀ (E₁ i) + s2 E₀ (E₁ i) + X • P3 (E₁ i) (E₁ i) (E₁ i) := by
      dsimp only [f, P3, s1, s2]; rw [cwApproxCoeff_castSucc, cwApproxVec_castSucc]
      change pureTensor3 (X⁻¹ ^ 2 • (E₀ + X • E₁ i)) (E₀ + X • E₁ i) (E₀ + X • E₁ i) = _
      rw [pureTensor3_add_smul_cube, p1, p2, p3, one_smul]
    have hsi : ∑ i : Fin q, f i.castSucc.castSucc = ((q : RatFunc k) * X⁻¹ ^ 2) • P3 E₀ E₀ E₀ +
        X⁻¹ • (∑ i : Fin q, s1 E₀ (E₁ i)) + (∑ i : Fin q, s2 E₀ (E₁ i)) +
        X • ∑ i : Fin q, P3 (E₁ i) (E₁ i) (E₁ i) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, ← Finset.smul_sum,
        ← Nat.cast_smul_eq_nsmul (RatFunc k), smul_smul]
    have hexp_q : f (Fin.last q).castSucc = (-(X⁻¹ ^ 3)) • P3 E₀ E₀ E₀ +
        (-X⁻¹) • s1 E₀ ES + (-X) • s2 E₀ ES + (-(X ^ 3)) • P3 ES ES ES := by
      dsimp only [f, P3, s1, s2]; rw [cwApproxCoeff_penult, cwApproxVec_penult]
      change pureTensor3 ((-(X⁻¹ ^ 3)) • (E₀ + X ^ 2 • ES))
        (E₀ + X ^ 2 • ES) (E₀ + X ^ 2 • ES) = _
      rw [pureTensor3_add_smul_cube, q1, q2, q3]
    have hexp_last : f (Fin.last (q + 1)) = (X⁻¹ ^ 3 - (q : RatFunc k) * X⁻¹ ^ 2) • P3 E₀ E₀ E₀
        + (1 - (q : RatFunc k) * X) • s1 E₀ E₂ + (X ^ 3 - (q : RatFunc k) * X ^ 4) • s2 E₀ E₂
        + (X ^ 6 - (q : RatFunc k) * X ^ 7) • P3 E₂ E₂ E₂ := by
      dsimp only [f, P3, s1, s2]; rw [cwApproxCoeff_last, cwApproxVec_last]
      change pureTensor3 ((X⁻¹ ^ 3 - (q : RatFunc k) * X⁻¹ ^ 2) • (E₀ + X ^ 3 • E₂))
        (E₀ + X ^ 3 • E₂) (E₀ + X ^ 3 • E₂) = _
      rw [pureTensor3_add_smul_cube, r1, r2, r3]
    change (∑ i : Fin q, f i.castSucc.castSucc) + f (Fin.last q).castSucc +
        f (Fin.last (q + 1)) = _
    rw [hsi, hexp_q, hexp_last, show s1 E₀ ES = ∑ i : Fin q, s1 E₀ (E₁ i) by
        simp only [s1, P3, ES, pureTensor3_def, TensorProduct.tmul_sum, TensorProduct.sum_tmul,
          Finset.sum_add_distrib],
      show toEpsTensor3 (cwTensor k q) = (∑ i : Fin q, s2 E₀ (E₁ i)) + s1 E₀ E₂ by
        simp [s1, s2, P3, cwTensor_def, e₀, e₁, e₂, E₀, E₁, E₂, map_sum, add_assoc]]
    dsimp only [rem, s1, s2]
    simp only [T₁, T₂, T₃, T₄, T₅, T₆, pk, map_sum, map_add, toEpsTensor3_pureTensor3, ← hES]
    exact cwApprox_sum_cancel (M := Tensor3 (RatFunc k) (EpsSpace k (Fin (q + 2) → k))
      (EpsSpace k (Fin (q + 2) → k)) (EpsSpace k (Fin (q + 2) → k))) X X⁻¹ q
      _ _ _ _ _ _ _ _ _
  have hXr := isRegularAtZero_X (k := k); have hqr := isRegularAtZero_natCast (k := k) q
  have h (r : RatFunc k) (hr : IsRegularAtZero r) (T : Tensor3 k (Fin (q + 2) → k)
      (Fin (q + 2) → k) (Fin (q + 2) → k)) := hasTensorLimitAtZero_X_mul_toEps k hr T
  simpa [hdecomp, rem] using (hasTensorLimitAtZero_toEpsTensor3 (cwTensor k q)).add
    ((((((h _ isRegularAtZero_one T₁).add (h _ isRegularAtZero_one.neg T₂)).add
      (h _ (hXr.pow 2).neg T₃)).add (h _ hqr.neg T₄)).add
      (h _ ((hXr.pow 2).sub (hqr.mul (hXr.pow 3))) T₅)).add
      (h _ ((hXr.pow 5).sub (hqr.mul (hXr.pow 6))) T₆))

/-- Over any infinite field `k`, `borderRank (cwTensor k q) ≤ q + 2`. -/
theorem borderRank_cwTensor_le [Infinite k] (q : ℕ) : borderRank (cwTensor k q) ≤ q + 2 :=
  borderRank_le_of_approxPolyadicDecomp
    (fun s ↦ cwApproxCoeff k q s • cwApproxVec k q s) (cwApproxVec k q) (cwApproxVec k q)
    (hasTensorLimitAtZero_cwApproxTensor k q)
end ApproxDecomp

/-! ### Binding property, `cwUnitalBilin`, and minimal border rank -/
section BindingAndBilin
section CommRing
variable (k : Type*) [CommRing k]

/-- Mode-1 slice of `cwTensor k q` along `cwDual₀ k q`. -/
@[simp] theorem flatten₁_cwTensor_cwDual₀ (q : ℕ) :
    flatten₁ (cwTensor k q) (cwDual₀ k q) = (∑ i : Fin q, cwVec₁ k i ⊗ₜ[k] cwVec₁ k i) +
      cwVec₀ k q ⊗ₜ[k] cwVec₂ k q + cwVec₂ k q ⊗ₜ[k] cwVec₀ k q := by
  simp [cwTensor_def, map_sum, LinearMap.sum_apply, add_assoc]
/-- Mode-2 slice of `cwTensor k q` along `cwDual₀ k q`. -/
@[simp] theorem flatten₂_cwTensor_cwDual₀ (q : ℕ) :
    flatten₂ (cwTensor k q) (cwDual₀ k q) = (∑ i : Fin q, cwVec₁ k i ⊗ₜ[k] cwVec₁ k i) +
      cwVec₀ k q ⊗ₜ[k] cwVec₂ k q + cwVec₂ k q ⊗ₜ[k] cwVec₀ k q := by
  simp [cwTensor_def, map_sum, LinearMap.sum_apply, add_assoc]

/-- The intended unital bilinear map associated to `cwTensor k q` via Lemma 3.5,
having two-sided unit `cwVec₂ k q`. -/
def cwUnitalBilin (q : ℕ) : (Fin (q + 2) → k) →ₗ[k] (Fin (q + 2) → k) →ₗ[k] (Fin (q + 2) → k) :=
  tensorToBilin ((∑ i : Fin q, (pureTensor3 (cwDual₂ k q) (cwDual₁ k i) (cwVec₁ k i) +
    pureTensor3 (cwDual₁ k i) (cwDual₂ k q) (cwVec₁ k i) + pureTensor3 (cwDual₁ k i) (cwDual₁ k i)
    (cwVec₀ k q))) + pureTensor3 (cwDual₂ k q) (cwDual₂ k q) (cwVec₂ k q) + pureTensor3
    (cwDual₂ k q) (cwDual₀ k q) (cwVec₀ k q) +
    pureTensor3 (cwDual₀ k q) (cwDual₂ k q) (cwVec₀ k q))
theorem cwUnitalBilin_def (q : ℕ) : cwUnitalBilin k q = tensorToBilin ((∑ i : Fin q, (pureTensor3
    (cwDual₂ k q) (cwDual₁ k i) (cwVec₁ k i) + pureTensor3 (cwDual₁ k i) (cwDual₂ k q)
    (cwVec₁ k i) + pureTensor3 (cwDual₁ k i) (cwDual₁ k i) (cwVec₀ k q))) + pureTensor3
    (cwDual₂ k q) (cwDual₂ k q) (cwVec₂ k q) + pureTensor3 (cwDual₂ k q) (cwDual₀ k q)
    (cwVec₀ k q) + pureTensor3 (cwDual₀ k q) (cwDual₂ k q) (cwVec₀ k q)) := by rfl

/-- Printed literal bilinear map from lines 386–391 of `20-blaeser-lysikov.tex`, with
`α^{[0]} ⊗ α^{[0]} ⊗ e^{[0]}` as the final term. -/
def cwBilinLit (q : ℕ) : (Fin (q + 2) → k) →ₗ[k] (Fin (q + 2) → k) →ₗ[k] (Fin (q + 2) → k) :=
  tensorToBilin ((∑ i : Fin q, (pureTensor3 (cwDual₂ k q) (cwDual₁ k i) (cwVec₁ k i) +
    pureTensor3 (cwDual₁ k i) (cwDual₂ k q) (cwVec₁ k i) + pureTensor3 (cwDual₁ k i) (cwDual₁ k i)
    (cwVec₀ k q))) + pureTensor3 (cwDual₂ k q) (cwDual₂ k q) (cwVec₂ k q) + pureTensor3
    (cwDual₂ k q) (cwDual₀ k q) (cwVec₀ k q) +
    pureTensor3 (cwDual₀ k q) (cwDual₀ k q) (cwVec₀ k q))
theorem cwBilinLit_def (q : ℕ) : cwBilinLit k q = tensorToBilin ((∑ i : Fin q, (pureTensor3
    (cwDual₂ k q) (cwDual₁ k i) (cwVec₁ k i) + pureTensor3 (cwDual₁ k i) (cwDual₂ k q)
    (cwVec₁ k i) + pureTensor3 (cwDual₁ k i) (cwDual₁ k i) (cwVec₀ k q))) + pureTensor3
    (cwDual₂ k q) (cwDual₂ k q) (cwVec₂ k q) + pureTensor3 (cwDual₂ k q) (cwDual₀ k q)
    (cwVec₀ k q) + pureTensor3 (cwDual₀ k q) (cwDual₀ k q) (cwVec₀ k q)) := by rfl

@[simp] theorem cwUnitalBilin_apply_cw0 {q : ℕ} (x y : Fin (q + 2) → k) :
    cwUnitalBilin k q x y (cw0 q) = (∑ i : Fin q, x (cw1 i) * y (cw1 i)) +
      x (cw2 q) * y (cw0 q) + x (cw0 q) * y (cw2 q) := by
  simp [cwUnitalBilin_def, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_add_distrib]
@[simp] theorem cwUnitalBilin_apply_cw1 {q : ℕ} (x y : Fin (q + 2) → k) (i : Fin q) :
    cwUnitalBilin k q x y (cw1 i) = x (cw2 q) * y (cw1 i) + x (cw1 i) * y (cw2 q) := by
  simp [cwUnitalBilin_def, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_add_distrib]
@[simp] theorem cwUnitalBilin_apply_cw2 {q : ℕ} (x y : Fin (q + 2) → k) :
    cwUnitalBilin k q x y (cw2 q) = x (cw2 q) * y (cw2 q) := by
  simp [cwUnitalBilin_def, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_add_distrib]
theorem cwUnitalBilin_apply {q : ℕ} (x y : Fin (q + 2) → k) : cwUnitalBilin k q x y =
    ((∑ i : Fin q, x (cw1 i) * y (cw1 i)) + x (cw2 q) * y (cw0 q) + x (cw0 q) * y (cw2 q)) •
      cwVec₀ k q + (∑ i : Fin q, (x (cw2 q) * y (cw1 i) + x (cw1 i) * y (cw2 q)) • cwVec₁ k i) +
      (x (cw2 q) * y (cw2 q)) • cwVec₂ k q := by
  ext j; refine cwCol_cases ?_ ?_ ?_ j <;> simp [Finset.sum_apply]
@[simp] theorem cwBilinLit_apply_cw0 {q : ℕ} (x y : Fin (q + 2) → k) :
    cwBilinLit k q x y (cw0 q) = (∑ i : Fin q, x (cw1 i) * y (cw1 i)) +
      x (cw2 q) * y (cw0 q) + x (cw0 q) * y (cw0 q) := by
  simp [cwBilinLit_def, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_add_distrib]
@[simp] theorem cwBilinLit_apply_cw1 {q : ℕ} (x y : Fin (q + 2) → k) (i : Fin q) :
    cwBilinLit k q x y (cw1 i) = x (cw2 q) * y (cw1 i) + x (cw1 i) * y (cw2 q) := by
  simp [cwBilinLit_def, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_add_distrib]
@[simp] theorem cwBilinLit_apply_cw2 {q : ℕ} (x y : Fin (q + 2) → k) :
    cwBilinLit k q x y (cw2 q) = x (cw2 q) * y (cw2 q) := by
  simp [cwBilinLit_def, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_add_distrib]
theorem cwUnitalBilin_comm {q : ℕ} (x y : Fin (q + 2) → k) : cwUnitalBilin k q x y =
    cwUnitalBilin k q y x := by
  ext j; refine cwCol_cases ?_ ?_ ?_ j <;> simp [mul_comm, add_comm, add_left_comm]
theorem cwUnitalBilin_assoc {q : ℕ} (x y z : Fin (q + 2) → k) : cwUnitalBilin k q
    (cwUnitalBilin k q x y) z = cwUnitalBilin k q x (cwUnitalBilin k q y z) := by
  ext j; refine cwCol_cases ?_ (fun i ↦ by simp; ring) (by simp; ring) j
  simp only [cwUnitalBilin_apply_cw0, cwUnitalBilin_apply_cw1, cwUnitalBilin_apply_cw2,
    mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun i _ ↦ (by ring :
    x (cw1 i) * (y (cw1 i) * z (cw2 q)) = z (cw2 q) * (x (cw1 i) * y (cw1 i)))]; ring
theorem cwUnitalBilin_one_left {q : ℕ} (x : Fin (q + 2) → k) :
    cwUnitalBilin k q (cwVec₂ k q) x = x := by ext j; refine cwCol_cases ?_ ?_ ?_ j <;> simp
theorem cwUnitalBilin_one_right {q : ℕ} (x : Fin (q + 2) → k) :
    cwUnitalBilin k q x (cwVec₂ k q) = x := by rw [cwUnitalBilin_comm, cwUnitalBilin_one_left]

/-- `cwUnitalBilin k q` is unital with two-sided identity `cwVec₂ k q`. -/
theorem isUnitalBilinWith_cwUnitalBilin (q : ℕ) : IsUnitalBilinWith (cwUnitalBilin k q)
    (cwVec₂ k q) := (isUnitalBilinWith_def _ _).mpr fun x ↦
  ⟨cwUnitalBilin_one_left k x, cwUnitalBilin_one_right k x⟩
/-- `cwUnitalBilin k q` is a unital bilinear map. -/
theorem isUnitalBilin_cwUnitalBilin (q : ℕ) : IsUnitalBilin (cwUnitalBilin k q) :=
  (isUnitalBilin_def _).mpr ⟨cwVec₂ k q, isUnitalBilinWith_cwUnitalBilin k q⟩
end CommRing

section FieldBinding
variable (k : Type*) [Field k]
private lemma cwSlice_matToLin_apply {q : ℕ} (γ : Module.Dual k (Fin (q + 2) → k)) :
    matToLin ((∑ i : Fin q, cwVec₁ k i ⊗ₜ[k] cwVec₁ k i) +
        cwVec₀ k q ⊗ₜ[k] cwVec₂ k q + cwVec₂ k q ⊗ₜ[k] cwVec₀ k q) γ =
      γ (cwVec₀ k q) • cwVec₂ k q + (∑ i : Fin q, γ (cwVec₁ k i) • cwVec₁ k i) +
        γ (cwVec₂ k q) • cwVec₀ k q := by
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, matToLin_tmul]
  ext j; refine cwCol_cases ?_ ?_ ?_ j <;> simp [Finset.sum_apply]

/-- The linear map induced by the `α^{[0]}`-slice of `cwTensor k q` is surjective. -/
theorem matToLin_cwSlice_eq_top (q : ℕ) :
    LinearMap.range (matToLin ((∑ i : Fin q, cwVec₁ k i ⊗ₜ[k] cwVec₁ k i) +
      cwVec₀ k q ⊗ₜ[k] cwVec₂ k q + cwVec₂ k q ⊗ₜ[k] cwVec₀ k q)) = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ by
    rw [cwVec_eq_sum k v]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ ⟨cwDual₂ k q, by simp⟩)
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ⟨cwDual₁ k i, by simp⟩))
      (Submodule.smul_mem _ _ ⟨cwDual₀ k q, by simp⟩)
theorem tensor2Rank_flatten₁_cwTensor (q : ℕ) :
    tensor2Rank (flatten₁ (cwTensor k q) (cwDual₀ k q)) = q + 2 := by
  rw [tensor2Rank_eq_finrank_range_matToLin, flatten₁_cwTensor_cwDual₀,
    matToLin_cwSlice_eq_top k q, finrank_top, Module.finrank_fin_fun]
theorem tensor2Rank_flatten₂_cwTensor (q : ℕ) :
    tensor2Rank (flatten₂ (cwTensor k q) (cwDual₀ k q)) = q + 2 := by
  rw [tensor2Rank_eq_finrank_range_matToLin, flatten₂_cwTensor_cwDual₀,
    matToLin_cwSlice_eq_top k q, finrank_top, Module.finrank_fin_fun]
theorem isBindingOfFormat_cwTensor (q : ℕ) : IsBindingOfFormat (cwTensor k q) (q + 2) :=
  (isBindingOfFormat_def _ _).mpr ⟨hasFormat_iff_finrank.mpr ⟨by simp, by simp, by simp⟩,
    cwDual₀ k q, cwDual₀ k q, tensor2Rank_flatten₁_cwTensor k q,
    tensor2Rank_flatten₂_cwTensor k q⟩
theorem isBinding_cwTensor (q : ℕ) : IsBinding (cwTensor k q) :=
  (isBinding_def _).mpr ⟨q + 2, isBindingOfFormat_cwTensor k q⟩

/-- Lemma 3.5 at slices `cwDual₀` recovers `cwUnitalBilin`. -/
theorem unitalBilinOfFullRankSlices_cwTensor_eq (q : ℕ) : unitalBilinOfFullRankSlices (n := q + 2)
    (hasFormat_iff_finrank.mpr ⟨by simp, by simp, by simp⟩) (tensor2Rank_flatten₁_cwTensor k q)
    (tensor2Rank_flatten₂_cwTensor k q) = cwUnitalBilin k q := by
  let hfmt : HasFormat k (Fin (q + 2) → k) (Fin (q + 2) → k) (Fin (q + 2) → k)
      (q + 2) (q + 2) (q + 2) := hasFormat_iff_finrank.mpr ⟨by simp, by simp, by simp⟩
  have hL (P : Module.Dual k (Fin (q + 2) → k) ≃ₗ[k] Fin (q + 2) → k) (hP : ∀ α, P α =
      α (cwVec₀ k q) • cwVec₂ k q + (∑ i : Fin q, α (cwVec₁ k i) • cwVec₁ k i) +
        α (cwVec₂ k q) • cwVec₀ k q) :
      let F := (Module.evalEquiv k (Fin (q + 2) → k)).trans P.symm.dualMap
      F (cwVec₀ k q) = cwDual₂ k q ∧ (∀ i : Fin q, F (cwVec₁ k i) = cwDual₁ k i) ∧
        F (cwVec₂ k q) = cwDual₀ k q :=
    ⟨(evalEquiv_trans_symm_dualMap_eq_iff P _ _).mpr fun α ↦ by simp [hP α], fun i ↦
      (evalEquiv_trans_symm_dualMap_eq_iff P _ _).mpr fun α ↦ by simp [hP α, Finset.sum_apply],
     (evalEquiv_trans_symm_dualMap_eq_iff P _ _).mpr fun α ↦ by simp [hP α]⟩
  obtain ⟨hL₁_0, hL₁_1, hL₁_2⟩ := hL (sliceEquiv₁ hfmt (tensor2Rank_flatten₁_cwTensor k q))
    fun _ ↦ by rw [sliceEquiv₁_apply, flatten₁_cwTensor_cwDual₀, cwSlice_matToLin_apply]
  obtain ⟨hL₂_0, hL₂_1, hL₂_2⟩ := hL (sliceEquiv₂ hfmt (tensor2Rank_flatten₂_cwTensor k q))
    fun _ ↦ by rw [sliceEquiv₂_apply, flatten₂_cwTensor_cwDual₀, cwSlice_matToLin_apply]
  rw [unitalBilinOfFullRankSlices_def]; dsimp only
  rw [congrArg (equivTensor3 _ _ (LinearEquiv.refl k _)) (cwTensor_def k q), cwUnitalBilin_def]
  congr 1; simp only [map_add, map_sum, equivTensor3_pureTensor3, LinearEquiv.refl_apply,
    hL₂_0, hL₂_2, hL₁_0, hL₁_2, hL₂_1, hL₁_1]

theorem isEquivalent_cwTensor_cwUnitalBilin (q : ℕ) :
    IsEquivalent (cwTensor k q) (bilinEquivTensor (cwUnitalBilin k q)) :=
  unitalBilinOfFullRankSlices_cwTensor_eq k q ▸
    isEquivalent_bilinEquivTensor_unitalBilinOfFullRankSlices _ _ _
/-- Over any infinite field `k`, `cwTensor k q` has minimal border rank `q + 2`. -/
theorem hasMinimalBorderRank_cwTensor_of_infinite [Infinite k] (q : ℕ) :
    HasMinimalBorderRank (cwTensor k q) :=
  hasMinimalBorderRank_iff_borderRank_le.mpr ⟨(isBinding_cwTensor k q).isConcise,
    by simpa [Module.finrank_fin_fun] using borderRank_cwTensor_le k q⟩
/-- Over any algebraically closed field `k`, `cwTensor k q` has minimal border rank `q + 2`. -/
theorem hasMinimalBorderRank_cwTensor [IsAlgClosed k] (q : ℕ) :
    HasMinimalBorderRank (cwTensor k q) := hasMinimalBorderRank_cwTensor_of_infinite k q
/-- Over any infinite field `k`, `borderRank (cwTensor k q) = q + 2`. -/
theorem borderRank_cwTensor_eq_of_infinite [Infinite k] (q : ℕ) :
    borderRank (cwTensor k q) = q + 2 := by
  simpa [Module.finrank_fin_fun] using ((hasMinimalBorderRank_def (cwTensor k q)).mp
    (hasMinimalBorderRank_cwTensor_of_infinite k q)).2
/-- Over any algebraically closed field `k`, `borderRank (cwTensor k q) = q + 2`. -/
theorem borderRank_cwTensor_eq [IsAlgClosed k] (q : ℕ) :
    borderRank (cwTensor k q) = q + 2 := borderRank_cwTensor_eq_of_infinite k q
end FieldBinding
end BindingAndBilin
end Papers.arxiv_1606_04253
