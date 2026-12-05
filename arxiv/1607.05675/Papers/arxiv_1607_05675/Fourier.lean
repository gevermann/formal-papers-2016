module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Set Reconstruction on the
   Hypercube", arXiv:1607.05675 (v2), https://arxiv.org/abs/1607.05675 (DOI:
   https://doi.org/10.19086/da.2108; Discrete Analysis 2017:17, 10 pp.). Original paper copyright
   (c) 2016-2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1607_05675.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-!
# Set Reconstruction on the Hypercube: The Fourier Transform

This file formalizes Section 3 (The Fourier Transform) of Luke Pebody's paper
*Set Reconstruction on the Hypercube* (`arXiv:1607.05675v2`, Discrete Analysis 2017:17).

## Main declarations

- `Papers.arxiv_1607_05675.hypercubePair`: the sign character `(-1)^{<x, y>} ∈ ℤ` on `Hypercube n`
  (where `<x, y> = x₁ y₁ + ⋯ + x_n y_n`), with bilinearity, orthogonality
  (`sum_hypercubePair_eq_ite`), and standard-basis evaluation identities
  (`one_sub_hypercubePair_single`, `one_add_hypercubePair_single`).
- `Papers.arxiv_1607_05675.fourierTransform`, `Papers.arxiv_1607_05675.multisetFourier`: the
  integer-valued Fourier transform `f̂(x) = ∑_{y} f(y) (-1)^{<x, y>}` on `Hypercube n`, with double
  Fourier inversion (`fourierTransform_fourierTransform`) and injectivity
  (`fourierTransform_injective`).
- `Papers.arxiv_1607_05675.pushforwardMultiset`: the pushforward `θ f` of a multiset along a map
  `θ`, together with `pushforwardMultiset_translateMultiset` and `pushforwardMultiset_comp`.
- `Papers.arxiv_1607_05675.dualMap`, `Papers.arxiv_1607_05675.dualEquiv`,
  `Papers.arxiv_1607_05675.addMonoidHomEquivLinearMap`,
  `Papers.arxiv_1607_05675.addEquivEquivLinearEquiv`: the transpose dual linear map `θ*` on
  `Hypercube` satisfying `<θ x, y> = <x, θ* y>` and `dualMap (dualMap θ) = θ`, plus
  `ZMod 2`-linearity bridges.
- `Papers.arxiv_1607_05675.multisetFourier_pushforwardMultiset`: `̂(θ f)(x) = f̂(θ* x)`.
- `Papers.arxiv_1607_05675.multisetFourier_translateMultiset`: `̂(z + f)(x) = f̂(x) (-1)^{<x, z>}`.
- `Papers.arxiv_1607_05675.multisetDeck_eq_sum_zeroSum_prod_multisetFourier`,
  `Papers.arxiv_1607_05675.prod_multisetFourier_eq_of_sum_eq_zero`,
  `Papers.arxiv_1607_05675.multisetDeck_eq_iff_prod_multisetFourier_eq`,
  `Papers.arxiv_1607_05675.isMultisetIndistinguishable_iff_prod_multisetFourier_eq`,
  `Papers.arxiv_1607_05675.multisetDistinguishingNumber_eq_coe_iff_prod_multisetFourier`:
  equivalence between the `k`-deck of a multiset on `Hypercube n` and all zero-sum `k`-fold
  Fourier products.
- `Papers.arxiv_1607_05675.isMultisetIndistinguishable_pushforwardMultiset`,
  `Papers.arxiv_1607_05675.exists_linearMap_isMultisetDistinguishable_pushforwardMultiset`,
  `Papers.arxiv_1607_05675.linearMap_distinguishability_dichotomy`,
  `Papers.arxiv_1607_05675.exists_linearMap_multisetDistinguishingNumber_eq`:
  preservation of `k`-indistinguishability under arbitrary linear pushforwards and existence of a
  linear map `θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1)` preserving `k`-distinguishability
  (and distinguishing number `k`).

## Source correspondence

- Section 3 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 382–494):
  - Lines 383–387: `hypercubePair`, `fourierTransform`, `multisetFourier`,
    `fourierTransform_fourierTransform`, `fourierTransform_injective`.
  - Lines 389–398: `pushforwardMultiset`, `dualMap`, `hypercubePair_apply_eq_hypercubePair_dualMap`.
  - Lemma 6 (lines 400–416): `multisetFourier_pushforwardMultiset`.
  - Lemma 7 (lines 420–437): `multisetFourier_translateMultiset`.
  - Theorem 8 (lines 442–446):
    `multisetDeck_eq_sum_zeroSum_prod_multisetFourier`,
    `prod_multisetFourier_eq_of_sum_eq_zero`,
    `multisetDeck_eq_iff_prod_multisetFourier_eq`,
    `isMultisetIndistinguishable_iff_prod_multisetFourier_eq`,
    `isMultisetDistinguishable_iff_exists_prod_multisetFourier_ne`,
    `multisetDistinguishingNumber_eq_coe_iff_prod_multisetFourier`.
  - Theorem 9 (lines 450–494):
    `isMultisetIndistinguishable_pushforwardMultiset`,
    `isMultisetIndistinguishable_pushforwardMultiset_hypercube`,
    `exists_linearMap_isMultisetDistinguishable_pushforwardMultiset`,
    `linearMap_distinguishability_dichotomy`,
    `exists_linearMap_multisetDistinguishingNumber_eq`.
-/

public section

namespace Papers.arxiv_1607_05675

open scoped BigOperators

/-! ### Private `ZMod 2` helpers -/

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  have h2 : ((1 : ZMod 2) + 1) • x = 0 := by
    have h0 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h0, zero_smul]
  simpa [add_smul] using h2

private lemma zmod2_neg_eq_self {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    -x = x :=
  neg_eq_of_add_eq_zero_right (zmod2_add_self x)

private lemma hypercube_card (n : ℕ) : Fintype.card (Hypercube n) = 2 ^ n := by
  simp [ZMod.card]

private lemma hypercube_eq_sum_single {n : ℕ} (x : Hypercube n) :
    x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-! ### Sign pairing on the hypercube -/

/-- The integer-valued dot-product sign pairing `<x, y> = (-1)^{x · y}` on `Hypercube n`. -/
def hypercubePair {n : ℕ} (x y : Hypercube n) : ℤ :=
  if dotProduct x y = 0 then 1 else -1

section HypercubePair

theorem hypercubePair_def {n : ℕ} (x y : Hypercube n) :
    hypercubePair x y = if dotProduct x y = 0 then 1 else -1 := by
  rfl

theorem hypercubePair_comm {n : ℕ} (x y : Hypercube n) :
    hypercubePair x y = hypercubePair y x := by
  simp only [hypercubePair_def, dotProduct_comm]

@[simp, grind =]
theorem hypercubePair_zero_left {n : ℕ} (y : Hypercube n) :
    hypercubePair (0 : Hypercube n) y = 1 := by
  simp [hypercubePair_def]

@[simp, grind =]
theorem hypercubePair_zero_right {n : ℕ} (x : Hypercube n) :
    hypercubePair x (0 : Hypercube n) = 1 := by
  simp [hypercubePair_def]

theorem hypercubePair_eq_one_or_neg_one {n : ℕ} (x y : Hypercube n) :
    hypercubePair x y = 1 ∨ hypercubePair x y = -1 := by
  by_cases h : dotProduct x y = 0 <;> simp [hypercubePair_def, h]

theorem hypercubePair_add_left {n : ℕ} (x₁ x₂ y : Hypercube n) :
    hypercubePair (x₁ + x₂) y = hypercubePair x₁ y * hypercubePair x₂ y := by
  simp only [hypercubePair_def, add_dotProduct]
  rcases zmod2_eq_zero_or_one (dotProduct x₁ y) with h₁ | h₁ <;>
    rcases zmod2_eq_zero_or_one (dotProduct x₂ y) with h₂ | h₂ <;>
    rw [h₁, h₂] <;> decide

theorem hypercubePair_add_right {n : ℕ} (x y₁ y₂ : Hypercube n) :
    hypercubePair x (y₁ + y₂) = hypercubePair x y₁ * hypercubePair x y₂ := by
  rw [hypercubePair_comm, hypercubePair_add_left, hypercubePair_comm, hypercubePair_comm y₂ x]

@[simp, grind =]
theorem hypercubePair_mul_self {n : ℕ} (x y : Hypercube n) :
    hypercubePair x y * hypercubePair x y = 1 := by
  rcases hypercubePair_eq_one_or_neg_one x y with h | h <;> rw [h] <;> decide

theorem prod_hypercubePair_left {n : ℕ} {ι : Type*} (s : Finset ι) (x : ι → Hypercube n)
    (y : Hypercube n) :
    (∏ i ∈ s, hypercubePair (x i) y) = hypercubePair (∑ i ∈ s, x i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, hypercubePair_add_left]

theorem prod_hypercubePair_right {n : ℕ} {ι : Type*} (s : Finset ι) (x : Hypercube n)
    (y : ι → Hypercube n) :
    (∏ i ∈ s, hypercubePair x (y i)) = hypercubePair x (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, hypercubePair_add_right]

@[simp, grind =]
theorem hypercubePair_single_left {n : ℕ} (i : Fin n) (y : Hypercube n) :
    hypercubePair (Pi.single i (1 : ZMod 2)) y = if y i = 0 then 1 else -1 := by
  simp [hypercubePair_def, single_dotProduct]

@[simp, grind =]
theorem hypercubePair_single_right {n : ℕ} (x : Hypercube n) (i : Fin n) :
    hypercubePair x (Pi.single i (1 : ZMod 2)) = if x i = 0 then 1 else -1 := by
  rw [hypercubePair_comm, hypercubePair_single_left]

/-- Standard-basis coordinate identity `1 - <x, e_i> = 2 * (x i).val` in `ℤ`. -/
theorem one_sub_hypercubePair_single {n : ℕ} (x : Hypercube n) (i : Fin n) :
    1 - hypercubePair x (Pi.single i (1 : ZMod 2)) = 2 * ((x i).val : ℤ) := by
  rw [hypercubePair_single_right]
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide

/-- Complementary standard-basis coordinate identity `1 + <x, e_i> = 2 * (1 - (x i).val)` in `ℤ`. -/
theorem one_add_hypercubePair_single {n : ℕ} (x : Hypercube n) (i : Fin n) :
    1 + hypercubePair x (Pi.single i (1 : ZMod 2)) = 2 * (1 - ((x i).val : ℤ)) := by
  rw [hypercubePair_single_right]
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide

/-- Character orthogonality on `Hypercube n`: `∑ y, <x, y>` equals `2^n` if `x = 0`, and `0`
otherwise. -/
theorem sum_hypercubePair_eq_ite {n : ℕ} (x : Hypercube n) :
    (∑ y : Hypercube n, hypercubePair x y) = if x = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [hypercubePair_zero_left, Finset.sum_const, Finset.card_univ, hypercube_card,
      nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hex with ⟨i, hi⟩
    have hi1 : x i = 1 := (zmod2_eq_zero_or_one (x i)).resolve_left hi
    let e : Hypercube n := Pi.single i (1 : ZMod 2)
    have hxe : hypercubePair x e = -1 := by
      rw [hypercubePair_single_right, hi1]
      decide
    have hshift : (∑ y : Hypercube n, hypercubePair x (y + e)) =
        ∑ y : Hypercube n, hypercubePair x y :=
      Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl
    have hneg : (∑ y : Hypercube n, hypercubePair x (y + e)) =
        -(∑ y : Hypercube n, hypercubePair x y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hypercubePair_add_right, hxe, mul_neg_one]
    have h2 : (∑ y : Hypercube n, hypercubePair x y) +
        (∑ y : Hypercube n, hypercubePair x y) = 0 := by
      calc
        (∑ y : Hypercube n, hypercubePair x y) + (∑ y : Hypercube n, hypercubePair x y)
            = (∑ y : Hypercube n, hypercubePair x y) +
                (∑ y : Hypercube n, hypercubePair x (y + e)) := by rw [hshift]
        _ = (∑ y : Hypercube n, hypercubePair x y) +
                (-(∑ y : Hypercube n, hypercubePair x y)) := by rw [hneg]
        _ = 0 := add_neg_cancel _
    omega

/-- Character orthogonality on `Hypercube n` (left sum): `∑ x, <x, y>` equals `2^n` if `y = 0`,
and `0` otherwise. -/
theorem sum_hypercubePair_eq_ite_left {n : ℕ} (y : Hypercube n) :
    (∑ x : Hypercube n, hypercubePair x y) = if y = 0 then (2 : ℤ) ^ n else 0 := by
  simp_rw [hypercubePair_comm _ y]
  exact sum_hypercubePair_eq_ite y

end HypercubePair

/-! ### Integer-valued Fourier transform and inversion -/

/-- The integer-valued Fourier transform `f̂ : Hypercube n → ℤ` of a map `f : Hypercube n → ℤ`,
defined by `f̂(x) = ∑_{y ∈ ℤ₂ⁿ} f(y) <x, y>`. -/
def fourierTransform {n : ℕ} (f : Hypercube n → ℤ) (x : Hypercube n) : ℤ :=
  ∑ y : Hypercube n, f y * hypercubePair x y

/-- The integer-valued Fourier transform `f̂ : Hypercube n → ℤ` of a multiset
`f : Hypercube n → ℕ`, defined via the natural coercion `ℕ → ℤ`. -/
def multisetFourier {n : ℕ} (f : Hypercube n → ℕ) (x : Hypercube n) : ℤ :=
  fourierTransform (fun y ↦ (f y : ℤ)) x

section FourierTransform

theorem fourierTransform_def {n : ℕ} (f : Hypercube n → ℤ) :
    fourierTransform f = fun x ↦ ∑ y : Hypercube n, f y * hypercubePair x y := by
  rfl

theorem fourierTransform_apply {n : ℕ} (f : Hypercube n → ℤ) (x : Hypercube n) :
    fourierTransform f x = ∑ y : Hypercube n, f y * hypercubePair x y := by
  rfl

theorem multisetFourier_def {n : ℕ} (f : Hypercube n → ℕ) :
    multisetFourier f = fourierTransform (fun y ↦ (f y : ℤ)) := by
  rfl

theorem multisetFourier_apply {n : ℕ} (f : Hypercube n → ℕ) (x : Hypercube n) :
    multisetFourier f x = ∑ y : Hypercube n, (f y : ℤ) * hypercubePair x y := by
  rfl

theorem multisetFourier_eq_fourierTransform {n : ℕ} (f : Hypercube n → ℕ) (x : Hypercube n) :
    multisetFourier f x = fourierTransform (fun y ↦ (f y : ℤ)) x := by
  rfl

@[simp, grind =]
theorem fourierTransform_zero_map {n : ℕ} :
    fourierTransform (0 : Hypercube n → ℤ) = 0 := by
  funext x
  simp [fourierTransform_apply]

theorem fourierTransform_add {n : ℕ} (f g : Hypercube n → ℤ) (x : Hypercube n) :
    fourierTransform (f + g) x = fourierTransform f x + fourierTransform g x := by
  simp only [fourierTransform_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem fourierTransform_smul {n : ℕ} (c : ℤ) (f : Hypercube n → ℤ) (x : Hypercube n) :
    fourierTransform (fun y ↦ c * f y) x = c * fourierTransform f x := by
  simp only [fourierTransform_apply, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem fourierTransform_eval_zero {n : ℕ} (f : Hypercube n → ℤ) :
    fourierTransform f 0 = ∑ y : Hypercube n, f y := by
  simp [fourierTransform_apply]

@[simp, grind =]
theorem multisetFourier_eval_zero {n : ℕ} (f : Hypercube n → ℕ) :
    multisetFourier f 0 = ∑ y : Hypercube n, (f y : ℤ) := by
  simp [multisetFourier_apply]

/-- Double Fourier inversion on `Hypercube n`: applying `fourierTransform` twice multiplies `f`
by `2^n`. -/
@[simp, grind =]
theorem fourierTransform_fourierTransform {n : ℕ} (f : Hypercube n → ℤ) (x : Hypercube n) :
    fourierTransform (fourierTransform f) x = (2 : ℤ) ^ n * f x := by
  calc
    fourierTransform (fourierTransform f) x
        = ∑ y : Hypercube n, (∑ z : Hypercube n, f z * hypercubePair y z) * hypercubePair x y := by
          simp only [fourierTransform_apply]
    _ = ∑ y : Hypercube n, ∑ z : Hypercube n, f z * (hypercubePair y z * hypercubePair x y) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [mul_assoc]
    _ = ∑ z : Hypercube n, ∑ y : Hypercube n, f z * (hypercubePair y z * hypercubePair x y) :=
          Finset.sum_comm
    _ = ∑ z : Hypercube n, f z * (∑ y : Hypercube n, hypercubePair (z + x) y) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hypercubePair_add_left, hypercubePair_comm z y]
    _ = ∑ z : Hypercube n, f z * (if z + x = 0 then (2 : ℤ) ^ n else 0) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [sum_hypercubePair_eq_ite]
    _ = ∑ z : Hypercube n, if z = x then (2 : ℤ) ^ n * f z else 0 := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hiff : z + x = 0 ↔ z = x := by
            constructor
            · intro h
              have := eq_neg_of_add_eq_zero_left h
              rwa [zmod2_neg_eq_self] at this
            · rintro rfl
              exact zmod2_add_self z
          by_cases hzx : z = x
          · rw [ite_eq_left (hiff.mpr hzx), ite_eq_left hzx, mul_comm]
          · rw [ite_eq_right (mt hiff.mp hzx), ite_eq_right hzx, mul_zero]
    _ = (2 : ℤ) ^ n * f x := by simp

/-- The Fourier transform on `Hypercube n → ℤ` is injective. -/
theorem fourierTransform_injective {n : ℕ} :
    Function.Injective (fourierTransform (n := n)) := by
  intro f g hfg
  funext x
  have hinv : fourierTransform (fourierTransform f) x =
      fourierTransform (fourierTransform g) x := by
    rw [hfg]
  rw [fourierTransform_fourierTransform, fourierTransform_fourierTransform] at hinv
  have hpow : (2 : ℤ) ^ n ≠ 0 := by positivity
  exact mul_left_cancel₀ hpow hinv

/-- Double Fourier inversion for multisets `f : Hypercube n → ℕ`. -/
@[simp, grind =]
theorem fourierTransform_multisetFourier {n : ℕ} (f : Hypercube n → ℕ) (x : Hypercube n) :
    fourierTransform (multisetFourier f) x = (2 : ℤ) ^ n * (f x : ℤ) :=
  fourierTransform_fourierTransform (fun y ↦ (f y : ℤ)) x

/-- The multiset Fourier transform is injective on `Hypercube n → ℕ`. -/
theorem multisetFourier_injective {n : ℕ} :
    Function.Injective (multisetFourier (n := n)) := by
  intro f g hfg
  have hcast : (fun y ↦ (f y : ℤ)) = (fun y ↦ (g y : ℤ)) :=
    fourierTransform_injective hfg
  funext x
  exact Int.ofNat.inj (congrFun hcast x)

end FourierTransform

/-! ### Pushforward of multisets and `ZMod 2`-linear dual maps -/

/-- The pushforward multiset `θ f : S₂ → ℕ` of a multiset `f : S₁ → ℕ` along a map `θ : S₁ → S₂`,
defined by `(θ f)(x) = ∑_{z : θ z = x} f(z)`. -/
noncomputable def pushforwardMultiset {S₁ S₂ : Type*} [Fintype S₁]
    (θ : S₁ → S₂) (f : S₁ → ℕ) (x : S₂) : ℕ := by
  classical
  exact ∑ z ∈ Finset.univ.filter (fun z ↦ θ z = x), f z

section PushforwardMultiset

theorem pushforwardMultiset_def {S₁ S₂ : Type*} [Fintype S₁] (θ : S₁ → S₂) (f : S₁ → ℕ) :
    pushforwardMultiset θ f = fun x ↦ by
      classical
      exact ∑ z ∈ Finset.univ.filter (fun z ↦ θ z = x), f z := by
  rfl

theorem pushforwardMultiset_apply {S₁ S₂ : Type*} [Fintype S₁] [DecidableEq S₂]
    (θ : S₁ → S₂) (f : S₁ → ℕ) (x : S₂) :
    pushforwardMultiset θ f x = ∑ z ∈ Finset.univ.filter (fun z ↦ θ z = x), f z := by
  rw [pushforwardMultiset_def]
  dsimp only
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext z
  simp

/-- Summing a weighted pushforward multiset over the codomain equals pulling the weight back to the
domain. -/
theorem sum_pushforwardMultiset_mul {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    {R : Type*} [Semiring R] (θ : S₁ → S₂) (f : S₁ → ℕ) (w : S₂ → R) :
    (∑ y : S₂, (pushforwardMultiset θ f y : R) * w y) = ∑ z : S₁, (f z : R) * w (θ z) := by
  classical
  have h1 : (∑ y : S₂, (pushforwardMultiset θ f y : R) * w y) =
      ∑ y : S₂, ∑ z ∈ Finset.univ.filter (fun z ↦ θ z = y), (f z : R) * w y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pushforwardMultiset_apply, Nat.cast_sum, Finset.sum_mul]
  rw [h1]
  have h2 : (∑ y : S₂, ∑ z ∈ Finset.univ.filter (fun z ↦ θ z = y), (f z : R) * w y) =
      ∑ y : S₂, ∑ z ∈ Finset.univ.filter (fun z ↦ θ z = y), (f z : R) * w (θ z) := by
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    rw [(Finset.mem_filter.mp hz).2]
  rw [h2]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Total multiplicity is preserved by pushforward of a multiset. -/
theorem sum_pushforwardMultiset {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (θ : S₁ → S₂) (f : S₁ → ℕ) :
    (∑ y : S₂, pushforwardMultiset θ f y) = ∑ z : S₁, f z := by
  simpa using sum_pushforwardMultiset_mul (R := ℕ) θ f (fun _ ↦ 1)

@[simp, grind =]
theorem pushforwardMultiset_id {S : Type*} [Fintype S] (f : S → ℕ) :
    pushforwardMultiset (id : S → S) f = f := by
  classical
  funext x
  rw [pushforwardMultiset_apply]
  have hfilt : Finset.univ.filter (fun z : S ↦ id z = x) = {x} := by
    ext z
    simp
  rw [hfilt, Finset.sum_singleton]

theorem pushforwardMultiset_comp {S₁ S₂ S₃ : Type*} [Fintype S₁] [Fintype S₂]
    (θ₂ : S₂ → S₃) (θ₁ : S₁ → S₂) (f : S₁ → ℕ) :
    pushforwardMultiset (θ₂ ∘ θ₁) f = pushforwardMultiset θ₂ (pushforwardMultiset θ₁ f) := by
  classical
  funext x
  rw [pushforwardMultiset_apply, pushforwardMultiset_apply]
  simp_rw [pushforwardMultiset_apply]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext z
    simp
  · intro a _ b _ hab
    change Disjoint (Finset.univ.filter fun z ↦ θ₁ z = a) (Finset.univ.filter fun z ↦ θ₁ z = b)
    rw [Finset.disjoint_left]
    intro z hza hzb
    exact hab ((Finset.mem_filter.mp hza).2.symm.trans (Finset.mem_filter.mp hzb).2)

/-- For a bijection `e`, the pushforward of `f` along `e` is `(e f)(x) = f(e⁻¹ x)`. -/
@[simp, grind =]
theorem pushforwardMultiset_equiv {S₁ S₂ : Type*} [Fintype S₁]
    (e : S₁ ≃ S₂) (f : S₁ → ℕ) (x : S₂) :
    pushforwardMultiset e f x = f (e.symm x) := by
  classical
  rw [pushforwardMultiset_apply]
  have hfilt : Finset.univ.filter (fun z : S₁ ↦ e z = x) = {e.symm x} := by
    ext z
    simp [← Equiv.eq_symm_apply]
  rw [hfilt, Finset.sum_singleton]

/-- Pushing forward a translate of a multiset along an additive group homomorphism commutes with
translation: `θ (z + f) = θ z + θ f`. -/
@[simp, grind =]
theorem pushforwardMultiset_translateMultiset {G₁ G₂ : Type*}
    [AddGroup G₁] [AddGroup G₂] [Fintype G₁]
    (θ : G₁ →+ G₂) (z : G₁) (f : G₁ → ℕ) :
    pushforwardMultiset θ (translateMultiset z f) =
      translateMultiset (θ z) (pushforwardMultiset θ f) := by
  classical
  funext y
  rw [pushforwardMultiset_apply, translateMultiset_apply, pushforwardMultiset_apply]
  refine Finset.sum_bij (fun w _ ↦ (-z) + w) ?_ ?_ ?_ ?_
  · intro w hw
    have hθw : θ w = y := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, map_neg, hθw]
    rfl
  · intro w₁ _ w₂ _ h
    exact add_left_cancel h
  · intro u hu
    have hθu : θ u = (-θ z) +ᵥ y := (Finset.mem_filter.mp hu).2
    refine ⟨z + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rw [map_add, hθu]
    change θ z + (-θ z + y) = y
    simp
  · intro w _
    rw [translateMultiset_apply]
    rfl

end PushforwardMultiset

/-! ### `ZMod 2`-linearity bridges and dual linear map `θ*` -/

/-- Over `ZMod 2`, every additive group homomorphism between `ZMod 2`-modules is canonically
`ZMod 2`-linear. -/
def addMonoidHomEquivLinearMap {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] :
    (V →+ W) ≃ (V →ₗ[ZMod 2] W) where
  toFun θ :=
    { toFun := θ
      map_add' := θ.map_add
      map_smul' := fun c x ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  invFun θ := θ.toAddMonoidHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over `ZMod 2`, every additive group isomorphism between `ZMod 2`-modules is canonically a
`ZMod 2`-linear equivalence. -/
def addEquivEquivLinearEquiv {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] :
    (V ≃+ W) ≃ (V ≃ₗ[ZMod 2] W) where
  toFun e :=
    { e with
      map_smul' := fun c x ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  invFun e := e.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl

section ZMod2LinearBridges

@[simp, grind =]
theorem addMonoidHomEquivLinearMap_apply {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (θ : V →+ W) (x : V) :
    addMonoidHomEquivLinearMap θ x = θ x := by
  rfl

@[simp, grind =]
theorem addMonoidHomEquivLinearMap_symm_apply {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (θ : V →ₗ[ZMod 2] W) (x : V) :
    addMonoidHomEquivLinearMap.symm θ x = θ x := by
  rfl

@[simp, grind =]
theorem addEquivEquivLinearEquiv_apply {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (e : V ≃+ W) (x : V) :
    addEquivEquivLinearEquiv e x = e x := by
  rfl

@[simp, grind =]
theorem addEquivEquivLinearEquiv_symm_apply {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (e : V ≃ₗ[ZMod 2] W) (x : V) :
    addEquivEquivLinearEquiv.symm e x = e x := by
  rfl

end ZMod2LinearBridges

/-- The dual (transpose) linear map `θ* : Hypercube k →ₗ[ZMod 2] Hypercube n` of a linear map
`θ : Hypercube n →ₗ[ZMod 2] Hypercube k`, satisfying `dotProduct (θ x) y = dotProduct x (θ* y)`
and `<θ x, y> = <x, θ* y>`. -/
def dualMap {n k : ℕ} (θ : Hypercube n →ₗ[ZMod 2] Hypercube k) :
    Hypercube k →ₗ[ZMod 2] Hypercube n where
  toFun y i := dotProduct (θ (Pi.single i (1 : ZMod 2))) y
  map_add' y₁ y₂ := by
    ext i
    exact dotProduct_add _ y₁ y₂
  map_smul' c y := by
    ext i
    simp [dotProduct_smul]

section DualMap

theorem dualMap_def {n k : ℕ} (θ : Hypercube n →ₗ[ZMod 2] Hypercube k) (y : Hypercube k) :
    dualMap θ y = fun i ↦ dotProduct (θ (Pi.single i (1 : ZMod 2))) y := by
  rfl

@[simp, grind =]
theorem dualMap_apply {n k : ℕ} (θ : Hypercube n →ₗ[ZMod 2] Hypercube k) (y : Hypercube k)
    (i : Fin n) :
    dualMap θ y i = dotProduct (θ (Pi.single i (1 : ZMod 2))) y := by
  rfl

/-- Adjointness of `dualMap` for the `ZMod 2`-dot product: `(θ x) · y = x · (θ* y)`. -/
theorem dotProduct_apply_eq_dotProduct_dualMap {n k : ℕ}
    (θ : Hypercube n →ₗ[ZMod 2] Hypercube k) (x : Hypercube n) (y : Hypercube k) :
    dotProduct (θ x) y = dotProduct x (dualMap θ y) := by
  have h1 : dotProduct (θ x) y =
      dotProduct (∑ i : Fin n, x i • θ (Pi.single i (1 : ZMod 2))) y := by
    conv_lhs => rw [hypercube_eq_sum_single x, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  rw [h1, sum_dotProduct]
  have h2 : (∑ i : Fin n, dotProduct (x i • θ (Pi.single i (1 : ZMod 2))) y) =
      ∑ i : Fin n, x i * dualMap θ y i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, dualMap_apply]
  exact h2

/-- Adjointness of `dualMap` for the sign pairing: `<θ x, y> = <x, θ* y>`. -/
theorem hypercubePair_apply_eq_hypercubePair_dualMap {n k : ℕ}
    (θ : Hypercube n →ₗ[ZMod 2] Hypercube k) (x : Hypercube n) (y : Hypercube k) :
    hypercubePair (θ x) y = hypercubePair x (dualMap θ y) := by
  simp only [hypercubePair_def, dotProduct_apply_eq_dotProduct_dualMap]

/-- Taking the dual linear map is involutive: `(θ*)* = θ`. -/
@[simp, grind =]
theorem dualMap_dualMap {n k : ℕ} (θ : Hypercube n →ₗ[ZMod 2] Hypercube k) :
    dualMap (dualMap θ) = θ := by
  apply LinearMap.ext
  intro x
  funext j
  rw [dualMap_apply, dotProduct_comm, ← dotProduct_apply_eq_dotProduct_dualMap, dotProduct_single,
    mul_one]

@[simp, grind =]
theorem dualMap_id {n : ℕ} :
    dualMap (LinearMap.id : Hypercube n →ₗ[ZMod 2] Hypercube n) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  funext i
  simp [single_dotProduct]

@[simp, grind =]
theorem dualMap_comp {n k m : ℕ}
    (θ₂ : Hypercube k →ₗ[ZMod 2] Hypercube m) (θ₁ : Hypercube n →ₗ[ZMod 2] Hypercube k) :
    dualMap (θ₂.comp θ₁) = (dualMap θ₁).comp (dualMap θ₂) := by
  apply LinearMap.ext
  intro y
  funext i
  simp only [dualMap_apply, LinearMap.comp_apply]
  exact dotProduct_apply_eq_dotProduct_dualMap θ₂ (θ₁ (Pi.single i (1 : ZMod 2))) y

/-- The dual linear equivalence `e* : Hypercube k ≃ₗ[ZMod 2] Hypercube n` of a linear equivalence
`e : Hypercube n ≃ₗ[ZMod 2] Hypercube k`. -/
def dualEquiv {n k : ℕ} (e : Hypercube n ≃ₗ[ZMod 2] Hypercube k) :
    Hypercube k ≃ₗ[ZMod 2] Hypercube n :=
  LinearEquiv.ofLinearMap (dualMap e.toLinearMap) (dualMap e.symm.toLinearMap)
    (by rw [← dualMap_comp, LinearEquiv.symm_comp, dualMap_id])
    (by rw [← dualMap_comp, LinearEquiv.comp_symm, dualMap_id])

@[simp, grind =]
theorem dualEquiv_toLinearMap {n k : ℕ} (e : Hypercube n ≃ₗ[ZMod 2] Hypercube k) :
    (dualEquiv e).toLinearMap = dualMap e.toLinearMap := by
  rfl

@[simp, grind =]
theorem dualEquiv_apply {n k : ℕ} (e : Hypercube n ≃ₗ[ZMod 2] Hypercube k) (y : Hypercube k) :
    dualEquiv e y = dualMap e.toLinearMap y := by
  rfl

/-- A linear map between hypercubes is bijective if and only if its dual is bijective. -/
theorem bijective_dualMap_iff {n k : ℕ} (θ : Hypercube n →ₗ[ZMod 2] Hypercube k) :
    Function.Bijective (dualMap θ) ↔ Function.Bijective θ := by
  constructor
  · intro h
    let e : Hypercube k ≃ₗ[ZMod 2] Hypercube n := LinearEquiv.ofBijective (dualMap θ) h
    have hθ : θ = (dualEquiv e).toLinearMap := by
      change θ = dualMap (dualMap θ)
      exact (dualMap_dualMap θ).symm
    rw [hθ]
    exact (dualEquiv e).bijective
  · intro h
    let e : Hypercube n ≃ₗ[ZMod 2] Hypercube k := LinearEquiv.ofBijective θ h
    exact (dualEquiv e).bijective

end DualMap

/-! ### Lemmas on Fourier transforms of pushforwards and translates -/

/-- The Fourier transform of the linear pushforward `θ f` of a multiset `f : Hypercube n → ℕ`
equals `f̂` composed with the dual map `θ*`: `(θ f)̂(x) = f̂(θ* x)`. -/
@[simp, grind =]
theorem multisetFourier_pushforwardMultiset {n k : ℕ} (f : Hypercube n → ℕ)
    (θ : Hypercube n →ₗ[ZMod 2] Hypercube k) (x : Hypercube k) :
    multisetFourier (pushforwardMultiset θ f) x = multisetFourier f (dualMap θ x) := by
  rw [multisetFourier_apply, multisetFourier_apply]
  rw [sum_pushforwardMultiset_mul (R := ℤ) (θ := θ) (f := f) (w := fun y ↦ hypercubePair x y)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hypercubePair_comm x (θ z), hypercubePair_apply_eq_hypercubePair_dualMap,
    hypercubePair_comm z (dualMap θ x)]

/-- Translating a function `f : Hypercube n → ℤ` by `z` multiplies its Fourier transform at `x`
by `<x, z>`. -/
theorem fourierTransform_translate {n : ℕ} (f : Hypercube n → ℤ) (z x : Hypercube n) :
    fourierTransform (fun y ↦ f (z + y)) x = fourierTransform f x * hypercubePair x z := by
  rw [fourierTransform_apply, fourierTransform_apply, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun y ↦ ?_
  have hpair : hypercubePair x y = hypercubePair x (z + y) * hypercubePair x z := by
    rw [hypercubePair_add_right, mul_comm (hypercubePair x z), mul_assoc,
      hypercubePair_mul_self, mul_one]
  change f (z + y) * hypercubePair x y = f (z + y) * hypercubePair x (z + y) * hypercubePair x z
  rw [hpair, mul_assoc]

/-- Translating a multiset `f : Hypercube n → ℕ` by `z ∈ Hypercube n` multiplies its Fourier
transform at `x` by `<x, z>`: `(z + f)̂(x) = f̂(x) <x, z>`. -/
@[simp, grind =]
theorem multisetFourier_translateMultiset {n : ℕ} (f : Hypercube n → ℕ) (z x : Hypercube n) :
    multisetFourier (translateMultiset z f) x = multisetFourier f x * hypercubePair x z := by
  have hfun : (fun y ↦ (translateMultiset z f y : ℤ)) = fun y ↦ (f (z + y) : ℤ) := by
    funext y
    rw [translateMultiset_eq_add]
  rw [multisetFourier_eq_fourierTransform, hfun]
  simpa [multisetFourier_eq_fourierTransform] using
    fourierTransform_translate (fun y ↦ (f y : ℤ)) z x

/-- Equivalent left-multiplication form of `multisetFourier_translateMultiset`. -/
theorem multisetFourier_translateMultiset_comm {n : ℕ} (f : Hypercube n → ℕ) (z x : Hypercube n) :
    multisetFourier (translateMultiset z f) x = hypercubePair x z * multisetFourier f x := by
  rw [multisetFourier_translateMultiset, mul_comm]

/-! ### Fourier characterization of multiset `k`-decks -/

/-- Explicit Fourier expansion of the `k`-deck of a multiset `f : Hypercube n → ℕ`:
`2^{n k} · deck_k(f)(s) = 2^n · ∑_{x₁+⋯+x_k = 0} (∏_j f̂(x_j)) (∏_j <x_j, s_j>)`. -/
theorem multisetDeck_eq_sum_zeroSum_prod_multisetFourier {n k : ℕ}
    (f : Hypercube n → ℕ) (s : Fin k → Hypercube n) :
    (2 : ℤ) ^ (n * k) * (multisetDeck (Hypercube n) k f s : ℤ) =
      (2 : ℤ) ^ n *
        ∑ x ∈ Finset.univ.filter (fun x : Fin k → Hypercube n ↦ ∑ j : Fin k, x j = 0),
          (∏ j : Fin k, multisetFourier f (x j)) * (∏ j : Fin k, hypercubePair (x j) (s j)) := by
  have hlhs : (2 : ℤ) ^ (n * k) * (multisetDeck (Hypercube n) k f s : ℤ) =
      ∑ g : Hypercube n, ∏ j : Fin k, ((2 : ℤ) ^ n * (f (g + s j) : ℤ)) := by
    rw [multisetDeck_apply, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
    rfl
  rw [hlhs]
  have hinv : ∀ g : Hypercube n,
      (∏ j : Fin k, ((2 : ℤ) ^ n * (f (g + s j) : ℤ))) =
        ∑ x : Fin k → Hypercube n,
          ((∏ j : Fin k, multisetFourier f (x j)) * (∏ j : Fin k, hypercubePair (x j) (s j))) *
            hypercubePair (∑ j : Fin k, x j) g := by
    intro g
    have hstep : ∀ j : Fin k, (2 : ℤ) ^ n * (f (g + s j) : ℤ) =
        ∑ x : Hypercube n, multisetFourier f x * hypercubePair x (g + s j) := by
      intro j
      rw [← fourierTransform_multisetFourier, fourierTransform_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hypercubePair_comm]
    simp_rw [hstep]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc
      (∏ j : Fin k, multisetFourier f (x j) * hypercubePair (x j) (g + s j))
          = ∏ j : Fin k, ((multisetFourier f (x j) * hypercubePair (x j) (s j)) *
              hypercubePair (x j) g) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [hypercubePair_add_right]
            ring
      _ = (∏ j : Fin k, (multisetFourier f (x j) * hypercubePair (x j) (s j))) *
            (∏ j : Fin k, hypercubePair (x j) g) := Finset.prod_mul_distrib
      _ = ((∏ j : Fin k, multisetFourier f (x j)) * (∏ j : Fin k, hypercubePair (x j) (s j))) *
            hypercubePair (∑ j : Fin k, x j) g := by
            rw [Finset.prod_mul_distrib, prod_hypercubePair_left]
  simp_rw [hinv]
  rw [Finset.sum_comm]
  calc
    (∑ x : Fin k → Hypercube n, ∑ g : Hypercube n,
        ((∏ j : Fin k, multisetFourier f (x j)) * (∏ j : Fin k, hypercubePair (x j) (s j))) *
          hypercubePair (∑ j : Fin k, x j) g)
        = ∑ x : Fin k → Hypercube n,
            ((∏ j : Fin k, multisetFourier f (x j)) * (∏ j : Fin k, hypercubePair (x j) (s j))) *
              (∑ g : Hypercube n, hypercubePair (∑ j : Fin k, x j) g) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ x : Fin k → Hypercube n,
          if ∑ j : Fin k, x j = 0 then
            (2 : ℤ) ^ n * ((∏ j : Fin k, multisetFourier f (x j)) *
              (∏ j : Fin k, hypercubePair (x j) (s j)))
          else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [sum_hypercubePair_eq_ite]
          split_ifs <;> ring
    _ = (2 : ℤ) ^ n *
          ∑ x ∈ Finset.univ.filter (fun x : Fin k → Hypercube n ↦ ∑ j : Fin k, x j = 0),
            (∏ j : Fin k, multisetFourier f (x j)) * (∏ j : Fin k, hypercubePair (x j) (s j)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]

/-- Explicit inversion formula recovering any zero-sum `k`-fold Fourier product from the `k`-deck:
if `∑ j, x j = 0`, then
`2^n · ∏_j f̂(x_j) = ∑_s deck_k(f)(s) · ∏_j <x_j, s_j>`. -/
theorem prod_multisetFourier_eq_of_sum_eq_zero {n k : ℕ}
    (f : Hypercube n → ℕ) (x : Fin k → Hypercube n) (hx : ∑ j : Fin k, x j = 0) :
    (2 : ℤ) ^ n * (∏ j : Fin k, multisetFourier f (x j)) =
      ∑ s : Fin k → Hypercube n,
        (multisetDeck (Hypercube n) k f s : ℤ) * (∏ j : Fin k, hypercubePair (x j) (s j)) := by
  have hexp :
      (∑ s : Fin k → Hypercube n,
        (multisetDeck (Hypercube n) k f s : ℤ) * (∏ j : Fin k, hypercubePair (x j) (s j))) =
        ∑ g : Hypercube n, ∑ s : Fin k → Hypercube n,
          (∏ j : Fin k, (f (g + s j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (s j)) := by
    calc
      (∑ s : Fin k → Hypercube n,
          (multisetDeck (Hypercube n) k f s : ℤ) * (∏ j : Fin k, hypercubePair (x j) (s j)))
          = ∑ s : Fin k → Hypercube n, ∑ g : Hypercube n,
              (∏ j : Fin k, (f (g + s j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (s j)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [multisetDeck_apply, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [Nat.cast_prod]
            rfl
      _ = ∑ g : Hypercube n, ∑ s : Fin k → Hypercube n,
            (∏ j : Fin k, (f (g + s j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (s j)) :=
          Finset.sum_comm
  rw [hexp]
  have hinner : ∀ g : Hypercube n,
      (∑ s : Fin k → Hypercube n,
        (∏ j : Fin k, (f (g + s j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (s j))) =
        ∏ j : Fin k, multisetFourier f (x j) := by
    intro g
    let shift : (Fin k → Hypercube n) ≃ (Fin k → Hypercube n) :=
      Equiv.addLeft (fun _ : Fin k ↦ g)
    have hshift :
        (∑ s : Fin k → Hypercube n,
          (∏ j : Fin k, (f (g + s j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (s j))) =
          ∑ y : Fin k → Hypercube n,
            (∏ j : Fin k, (f (y j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (y j)) := by
      refine Fintype.sum_equiv shift _ _ fun s ↦ ?_
      have hpair : (∏ j : Fin k, hypercubePair (x j) (g + s j)) =
          ∏ j : Fin k, hypercubePair (x j) (s j) := by
        calc
          (∏ j : Fin k, hypercubePair (x j) (g + s j))
              = ∏ j : Fin k, (hypercubePair (x j) g * hypercubePair (x j) (s j)) := by
                refine Finset.prod_congr rfl fun j _ ↦ hypercubePair_add_right _ _ _
          _ = (∏ j : Fin k, hypercubePair (x j) g) * (∏ j : Fin k, hypercubePair (x j) (s j)) :=
              Finset.prod_mul_distrib
          _ = hypercubePair (∑ j : Fin k, x j) g * (∏ j : Fin k, hypercubePair (x j) (s j)) := by
              rw [prod_hypercubePair_left]
          _ = ∏ j : Fin k, hypercubePair (x j) (s j) := by
              rw [hx, hypercubePair_zero_left, one_mul]
      change (∏ j : Fin k, (f (g + s j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (s j)) =
        (∏ j : Fin k, (f (g + s j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (g + s j))
      rw [hpair]
    rw [hshift]
    calc
      (∑ y : Fin k → Hypercube n,
          (∏ j : Fin k, (f (y j) : ℤ)) * (∏ j : Fin k, hypercubePair (x j) (y j)))
          = ∑ y : Fin k → Hypercube n,
              ∏ j : Fin k, ((f (y j) : ℤ) * hypercubePair (x j) (y j)) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.prod_mul_distrib]
      _ = ∏ j : Fin k, ∑ z : Hypercube n, (f z : ℤ) * hypercubePair (x j) z :=
          (Fintype.prod_sum (fun j z ↦ (f z : ℤ) * hypercubePair (x j) z)).symm
      _ = ∏ j : Fin k, multisetFourier f (x j) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [multisetFourier_apply]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, hypercube_card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Two multisets on `Hypercube n` have the same `k`-deck if and only if all zero-sum `k`-fold
products of their Fourier transforms coincide. -/
theorem multisetDeck_eq_iff_prod_multisetFourier_eq {n k : ℕ} (f g : Hypercube n → ℕ) :
    multisetDeck (Hypercube n) k f = multisetDeck (Hypercube n) k g ↔
      ∀ x : Fin k → Hypercube n, ∑ j : Fin k, x j = 0 →
        (∏ j : Fin k, multisetFourier f (x j)) = ∏ j : Fin k, multisetFourier g (x j) := by
  constructor
  · intro hdeck x hx
    have hpow : (2 : ℤ) ^ n ≠ 0 := by positivity
    apply mul_left_cancel₀ hpow
    rw [prod_multisetFourier_eq_of_sum_eq_zero f x hx,
      prod_multisetFourier_eq_of_sum_eq_zero g x hx, hdeck]
  · intro hprod
    funext s
    have hpow : (2 : ℤ) ^ (n * k) ≠ 0 := by positivity
    have hcast : (multisetDeck (Hypercube n) k f s : ℤ) =
        (multisetDeck (Hypercube n) k g s : ℤ) := by
      apply mul_left_cancel₀ hpow
      rw [multisetDeck_eq_sum_zeroSum_prod_multisetFourier f s,
        multisetDeck_eq_sum_zeroSum_prod_multisetFourier g s]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hprod x (Finset.mem_filter.mp hx).2]
    exact Int.ofNat.inj hcast

/-- Two multisets on `Hypercube n` are `k`-indistinguishable if and only if for every `i ≤ k` and
every zero-sum `i`-tuple `x : Fin i → Hypercube n`, the `i`-fold Fourier products agree. -/
theorem isMultisetIndistinguishable_iff_prod_multisetFourier_eq {n k : ℕ}
    (f g : Hypercube n → ℕ) :
    IsMultisetIndistinguishable (Hypercube n) k f g ↔
      ∀ i ≤ k, ∀ x : Fin i → Hypercube n, ∑ j : Fin i, x j = 0 →
        (∏ j : Fin i, multisetFourier f (x j)) = ∏ j : Fin i, multisetFourier g (x j) := by
  simp only [isMultisetIndistinguishable_def, multisetDeck_eq_iff_prod_multisetFourier_eq]

/-- Two multisets on `Hypercube n` are `k`-distinguishable if and only if there exist `i ≤ k` and
a zero-sum `i`-tuple `x : Fin i → Hypercube n` whose `i`-fold Fourier products differ. -/
theorem isMultisetDistinguishable_iff_exists_prod_multisetFourier_ne {n k : ℕ}
    (f g : Hypercube n → ℕ) :
    IsMultisetDistinguishable (Hypercube n) k f g ↔
      ∃ i ≤ k, ∃ x : Fin i → Hypercube n, ∑ j : Fin i, x j = 0 ∧
        (∏ j : Fin i, multisetFourier f (x j)) ≠ ∏ j : Fin i, multisetFourier g (x j) := by
  rw [isMultisetDistinguishable_iff, isMultisetIndistinguishable_iff_prod_multisetFourier_eq]
  push Not
  rfl

/-- Two multisets on `Hypercube n` have distinguishing number `k` if and only if there is a
zero-sum `k`-tuple where their Fourier products differ and all strictly shorter zero-sum tuples
have equal Fourier products. -/
theorem multisetDistinguishingNumber_eq_coe_iff_prod_multisetFourier {n k : ℕ}
    (f g : Hypercube n → ℕ) :
    multisetDistinguishingNumber (Hypercube n) f g = (k : ℕ∞) ↔
      (∃ x : Fin k → Hypercube n, ∑ j : Fin k, x j = 0 ∧
        (∏ j : Fin k, multisetFourier f (x j)) ≠ ∏ j : Fin k, multisetFourier g (x j)) ∧
      ∀ i < k, ∀ x : Fin i → Hypercube n, ∑ j : Fin i, x j = 0 →
        (∏ j : Fin i, multisetFourier f (x j)) = ∏ j : Fin i, multisetFourier g (x j) := by
  rw [multisetDistinguishingNumber_eq_coe_iff,
    isMultisetDistinguishable_iff_exists_prod_multisetFourier_ne]
  constructor
  · rintro ⟨⟨i, hik, x, hsum, hne⟩, hlt⟩
    have hall : ∀ m < k, ∀ y : Fin m → Hypercube n, ∑ j : Fin m, y j = 0 →
        (∏ j : Fin m, multisetFourier f (y j)) = ∏ j : Fin m, multisetFourier g (y j) := by
      intro m hm y hy
      exact (isMultisetIndistinguishable_iff_prod_multisetFourier_eq f g).mp (hlt m hm)
        m le_rfl y hy
    have hik_eq : i = k := by
      by_contra hne_ik
      have hlt_ik : i < k := lt_of_le_of_ne hik hne_ik
      exact hne (hall i hlt_ik x hsum)
    subst hik_eq
    exact ⟨⟨x, hsum, hne⟩, hall⟩
  · rintro ⟨⟨x, hsum, hne⟩, hall⟩
    refine ⟨⟨k, le_rfl, x, hsum, hne⟩, fun j hj ↦ ?_⟩
    rw [isMultisetIndistinguishable_iff_prod_multisetFourier_eq]
    intro m hm y hy
    exact hall m (lt_of_le_of_lt hm hj) y hy

/-! ### Effect of linear maps on distinguishability -/

/-- Pushing forward a multiset along an additive group equivalence preserves `k`-decks up to
reindexing. -/
private lemma isMultisetIndistinguishable_pushforwardMultiset_addEquiv
    {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂] [Fintype G₁] [Fintype G₂]
    (e : G₁ ≃+ G₂) {k : ℕ} {f g : G₁ → ℕ}
    (h : IsMultisetIndistinguishable G₁ k f g) :
    IsMultisetIndistinguishable G₂ k (pushforwardMultiset e f) (pushforwardMultiset e g) := by
  rw [isMultisetIndistinguishable_def] at h ⊢
  intro i hi
  funext s
  rw [multisetDeck_apply, multisetDeck_apply]
  have heq : ∀ φ : G₁ → ℕ,
      (∑ y : G₂, ∏ j : Fin i, pushforwardMultiset e φ (y +ᵥ s j)) =
        multisetDeck G₁ i φ (fun j ↦ e.symm (s j)) := by
    intro φ
    rw [multisetDeck_apply]
    refine Fintype.sum_equiv e.symm.toEquiv _ _ fun y ↦ ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change pushforwardMultiset e.toEquiv φ (y +ᵥ s j) = φ (e.symm y +ᵥ e.symm (s j))
    rw [pushforwardMultiset_equiv e.toEquiv]
    change φ (e.symm (y + s j)) = φ (e.symm y + e.symm (s j))
    rw [map_add]
  rw [heq f, heq g, h i hi]

/-- Linear pushforward preserves `k`-indistinguishability between hypercubes `Hypercube n` and
`Hypercube p`. -/
theorem isMultisetIndistinguishable_pushforwardMultiset_hypercube {n p k : ℕ}
    {f g : Hypercube n → ℕ}
    (h : IsMultisetIndistinguishable (Hypercube n) k f g)
    (θ : Hypercube n →ₗ[ZMod 2] Hypercube p) :
    IsMultisetIndistinguishable (Hypercube p) k
      (pushforwardMultiset θ f) (pushforwardMultiset θ g) := by
  rw [isMultisetIndistinguishable_iff_prod_multisetFourier_eq] at h ⊢
  intro i hi x hx
  simp_rw [multisetFourier_pushforwardMultiset]
  refine h i hi (fun j ↦ dualMap θ (x j)) ?_
  rw [← map_sum, hx, map_zero]

/-- Linear pushforward preserves `k`-indistinguishability into any finite `ZMod 2`-vector space
`V`. -/
theorem isMultisetIndistinguishable_pushforwardMultiset {n k : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {f g : Hypercube n → ℕ}
    (h : IsMultisetIndistinguishable (Hypercube n) k f g)
    (θ : Hypercube n →ₗ[ZMod 2] V) :
    IsMultisetIndistinguishable V k
      (pushforwardMultiset θ f) (pushforwardMultiset θ g) := by
  let p := Module.finrank (ZMod 2) V
  let e : V ≃ₗ[ZMod 2] Hypercube p := (Module.finBasis (ZMod 2) V).equivFun
  let θ' : Hypercube n →ₗ[ZMod 2] Hypercube p := e.toLinearMap.comp θ
  have hind' : IsMultisetIndistinguishable (Hypercube p) k
      (pushforwardMultiset θ' f) (pushforwardMultiset θ' g) :=
    isMultisetIndistinguishable_pushforwardMultiset_hypercube h θ'
  have hback := isMultisetIndistinguishable_pushforwardMultiset_addEquiv e.symm.toAddEquiv hind'
  have hcomp : ∀ φ : Hypercube n → ℕ,
      pushforwardMultiset e.symm.toAddEquiv (pushforwardMultiset θ' φ) =
        pushforwardMultiset θ φ := by
    intro φ
    rw [← pushforwardMultiset_comp]
    have heq : (e.symm.toAddEquiv : Hypercube p → V) ∘ (θ' : Hypercube n → Hypercube p) = θ := by
      funext x
      exact e.symm_apply_apply (θ x)
    rw [heq]
  rwa [hcomp f, hcomp g] at hback

/-- If `k ≥ 2` and `f, g : Hypercube n → ℕ` are `k`-distinguishable, then there exists a linear
map `θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1)` such that `θ f` and `θ g` are
`k`-distinguishable. -/
theorem exists_linearMap_isMultisetDistinguishable_pushforwardMultiset {n k : ℕ}
    (hk : 2 ≤ k) {f g : Hypercube n → ℕ}
    (hdist : IsMultisetDistinguishable (Hypercube n) k f g) :
    ∃ θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1),
      IsMultisetDistinguishable (Hypercube (k - 1)) k
        (pushforwardMultiset θ f) (pushforwardMultiset θ g) := by
  obtain ⟨i, hik, x, hsum, hne⟩ :=
    (isMultisetDistinguishable_iff_exists_prod_multisetFourier_ne f g).mp hdist
  have hi_pos : 1 ≤ i := by
    by_contra hi0
    have hiz : i = 0 := by omega
    subst hiz
    exact hne (by simp)
  let ψ : Hypercube (k - 1) →ₗ[ZMod 2] Hypercube n :=
    { toFun := fun z ↦ ∑ m : Fin (k - 1),
        if hm : m.1 < i - 1 then z m • x ⟨m.1, by omega⟩ else 0
      map_add' := fun z₁ z₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hm
        · rw [Pi.add_apply, add_smul]
        · rw [add_zero]
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hm
        · rw [Pi.smul_apply, smul_eq_mul, mul_smul]
        · rw [smul_zero] }
  let θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1) := dualMap ψ
  have hdual : dualMap θ = ψ := dualMap_dualMap ψ
  have hψ_single : ∀ (m : Fin (k - 1)) (hm : m.1 < i - 1),
      ψ (Pi.single m (1 : ZMod 2)) = x ⟨m.1, by omega⟩ := by
    intro m hm
    change (∑ r : Fin (k - 1),
      if hr : r.1 < i - 1 then (Pi.single m (1 : ZMod 2) : Hypercube (k - 1)) r • x ⟨r.1, by omega⟩
      else 0) = x ⟨m.1, by omega⟩
    rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro r _ hrm
      split_ifs with hr
      · rw [Pi.single_eq_of_ne hrm, zero_smul]
      · rfl
    · intro hnot
      exact (hnot (Finset.mem_univ m)).elim
  let y : Fin i → Hypercube (k - 1) := fun j ↦
    if hj : j.1 < i - 1 then
      Pi.single ⟨j.1, by omega⟩ (1 : ZMod 2)
    else
      ∑ m : Fin (i - 1), Pi.single ⟨m.1, by omega⟩ (1 : ZMod 2)
  have hdual_y : ∀ j : Fin i, dualMap θ (y j) = x j := by
    intro j
    rw [hdual]
    dsimp only [y]
    split_ifs with hj
    · exact hψ_single ⟨j.1, by omega⟩ hj
    · have hi1 : i - 1 < i := by omega
      have hj_last : j = ⟨i - 1, hi1⟩ := by
        apply Fin.ext
        have hjlt : j.1 < i := j.2
        change j.1 = i - 1
        omega
      rw [map_sum]
      have hterm : (∑ m : Fin (i - 1), ψ (Pi.single ⟨m.1, by omega⟩ (1 : ZMod 2))) =
          ∑ m : Fin (i - 1), x ⟨m.1, by omega⟩ := by
        refine Finset.sum_congr rfl fun m _ ↦ hψ_single ⟨m.1, by omega⟩ m.2
      rw [hterm]
      have hsplit : (∑ r : Fin i, x r) =
          (∑ m : Fin (i - 1), x ⟨m.1, by omega⟩) + x ⟨i - 1, hi1⟩ := by
        have hsucc : i = (i - 1) + 1 := by omega
        have heq : (∑ r : Fin i, x r) = ∑ r : Fin ((i - 1) + 1), x ⟨r.1, by omega⟩ :=
          Fintype.sum_equiv (finCongr hsucc) _ _ fun r ↦ rfl
        rw [heq, Fin.sum_univ_castSucc]
        rfl
      rw [hsum] at hsplit
      have hxeq : (∑ m : Fin (i - 1), x ⟨m.1, by omega⟩) = x ⟨i - 1, hi1⟩ := by
        have := eq_neg_of_add_eq_zero_left hsplit.symm
        rwa [zmod2_neg_eq_self] at this
      exact hxeq.trans (congrArg x hj_last.symm)
  have hysum : ∑ j : Fin i, y j = 0 := by
    have hsucc : i = (i - 1) + 1 := by omega
    have heq : (∑ j : Fin i, y j) = ∑ r : Fin ((i - 1) + 1), y ⟨r.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr hsucc) _ _ fun r ↦ rfl
    rw [heq, Fin.sum_univ_castSucc]
    have hfront : (∑ m : Fin (i - 1), y ⟨(m.castSucc : Fin ((i - 1) + 1)).1, by omega⟩) =
        ∑ m : Fin (i - 1), Pi.single ⟨m.1, by omega⟩ (1 : ZMod 2) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [y]
      rw [dite_eq_left (by simp)]
      rfl
    have hback : y ⟨(Fin.last (i - 1)).1, by omega⟩ =
        ∑ m : Fin (i - 1), Pi.single ⟨m.1, by omega⟩ (1 : ZMod 2) := by
      dsimp only [y]
      rw [dite_eq_right (by simp)]
    rw [hfront, hback, zmod2_add_self]
  refine ⟨θ, ?_⟩
  rw [isMultisetDistinguishable_iff_exists_prod_multisetFourier_ne]
  refine ⟨i, hik, y, hysum, ?_⟩
  simp_rw [multisetFourier_pushforwardMultiset, hdual_y]
  exact hne

/-- Combined dichotomy for `k ≥ 2` and multisets `f, g : Hypercube n → ℕ`:
(1) `k`-indistinguishability is preserved under every linear map from `Hypercube n` into any
finite `ZMod 2`-vector space;
(2) `k`-distinguishability is witnessed by a linear map `Hypercube n →ₗ[ZMod 2] Hypercube (k - 1)`.
-/
theorem linearMap_distinguishability_dichotomy {n k : ℕ} (hk : 2 ≤ k) (f g : Hypercube n → ℕ) :
    (IsMultisetIndistinguishable (Hypercube n) k f g →
      ∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
        (θ : Hypercube n →ₗ[ZMod 2] V),
        IsMultisetIndistinguishable V k
          (pushforwardMultiset θ f) (pushforwardMultiset θ g)) ∧
    (IsMultisetDistinguishable (Hypercube n) k f g →
      ∃ θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1),
        IsMultisetDistinguishable (Hypercube (k - 1)) k
          (pushforwardMultiset θ f) (pushforwardMultiset θ g)) :=
  ⟨fun h _ _ _ _ θ ↦ isMultisetIndistinguishable_pushforwardMultiset h θ,
    fun hdist ↦ exists_linearMap_isMultisetDistinguishable_pushforwardMultiset hk hdist⟩

/-- If `k ≥ 2` and `f, g : Hypercube n → ℕ` have distinguishing number `k`, then there exists a
linear map `θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1)` such that `θ f` and `θ g` also have
distinguishing number `k`. -/
theorem exists_linearMap_multisetDistinguishingNumber_eq {n k : ℕ} (hk : 2 ≤ k)
    {f g : Hypercube n → ℕ}
    (hdist : multisetDistinguishingNumber (Hypercube n) f g = (k : ℕ∞)) :
    ∃ θ : Hypercube n →ₗ[ZMod 2] Hypercube (k - 1),
      multisetDistinguishingNumber (Hypercube (k - 1))
        (pushforwardMultiset θ f) (pushforwardMultiset θ g) = (k : ℕ∞) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hdk, hind⟩ := (multisetDistinguishingNumber_eq_coe_iff_of_pos hk1 f g).mp hdist
  obtain ⟨θ, hθ⟩ := exists_linearMap_isMultisetDistinguishable_pushforwardMultiset hk hdk
  refine ⟨θ, (multisetDistinguishingNumber_eq_coe_iff_of_pos hk1 _ _).mpr ⟨hθ, ?_⟩⟩
  exact isMultisetIndistinguishable_pushforwardMultiset_hypercube hind θ

end Papers.arxiv_1607_05675

end
