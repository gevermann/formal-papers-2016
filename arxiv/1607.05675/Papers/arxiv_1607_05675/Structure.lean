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

public import Papers.arxiv_1607_05675.Fourier
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set Reconstruction on the Hypercube: Structure of Maximally Indistinguishable Multisets

This file formalizes Section 4 (Structure of maximally indistinguishable multisets on `ℤ₂^{k-1}`)
of Luke Pebody's paper *Set Reconstruction on the Hypercube* (`arXiv:1607.05675v2`, Discrete
Analysis 2017:17).

## Main declarations

- `Papers.arxiv_1607_05675.allOnes`: the all-ones vector `h = (1, ..., 1) ∈ Hypercube m`, with
  pairing identities (`hypercubePair_allOnes_right`, `hypercubePair_allOnes_left`), sum identities
  (`sum_single_eq_allOnes`, `sum_single_add_allOnes`), and distinctness from `0` and standard
  basis vectors (`allOnes_ne_zero`, `allOnes_ne_single`).
- `Papers.arxiv_1607_05675.standardMultiset`: the standard-form multiset `f_{(a, b), w}` on
  `Hypercube m`, with evaluation lemmas at `0`, `e_i`, and `h`.
- `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_eq_sum`,
  `Papers.arxiv_1607_05675.multisetFourier_standardMultiset`: the exact Fourier transform of
  `standardMultiset a b w`, valid uniformly for `1 ≤ m` and in four-case form for `3 ≤ k`.
- `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_single_ne_pos_two_pow_mul`,
  `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_sign_counterexample`,
  `Papers.arxiv_1607_05675.multisetFourier_standardMultiset_fin_one_counterexample`: witnesses to
  the sign and `k = 2` overlap discrepancies in the printed statement of Theorem 10.
- `Papers.arxiv_1607_05675.multisetDistinguishingNumber_standardMultiset`: for `1 ≤ k`, distinct
  `a, b : ℕ`, and positive weights `w`, the pair `standardMultiset a b w` and
  `standardMultiset b a w` on `Hypercube (k - 1)` has distinguishing number `k`.
- `Papers.arxiv_1607_05675.IsInStandardPosition`: standard position of two multisets on
  `Hypercube m`, with translation invariance (`isInStandardPosition_translateMultiset_left`,
  `isInStandardPosition_translateMultiset_right`).
- `Papers.arxiv_1607_05675.exists_addEquiv_isInStandardPosition`,
  `Papers.arxiv_1607_05675.exists_linearEquiv_isInStandardPosition`: for `k ≥ 3`, every pair of
  multisets on `Hypercube (k - 1)` of distinguishing number `k` can be pushed forward by a
  bijective group homomorphism (or `ZMod 2`-linear equivalence) into standard position.
- `Papers.arxiv_1607_05675.exists_translateMultiset_eq_standardMultiset`: for `k ≥ 3`, every pair
  of multisets on `Hypercube (k - 1)` of distinguishing number `k` in standard position translates
  to a standard-form pair `standardMultiset a b w` and `standardMultiset b a w`.
- `Papers.arxiv_1607_05675.exists_ge_of_multisetDistinguishingNumber_eq`: for `k ≥ 2`, if two
  multisets on `Hypercube (k - 1)` have distinguishing number `k`, some element has multiplicity
  at least `k` in one of them.

## Source correspondence

- Section 4 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 496–696):
  - Lines 502–516: `allOnes`, `standardMultiset`.
  - Theorem 10 (lines 518–552):
    `multisetFourier_standardMultiset_eq_sum`, `multisetFourier_standardMultiset`, plus
    counterexamples `multisetFourier_standardMultiset_single_ne_pos_two_pow_mul`,
    `multisetFourier_standardMultiset_sign_counterexample`, and
    `multisetFourier_standardMultiset_fin_one_counterexample`.
  - Corollary 11 (lines 557–581): `multisetDistinguishingNumber_standardMultiset`.
  - Lines 584–588: `IsInStandardPosition`.
  - Theorem 12 (lines 590–614):
    `exists_addEquiv_isInStandardPosition`, `exists_linearEquiv_isInStandardPosition`.
  - Theorem 13 (lines 616–678):
    `exists_translateMultiset_eq_standardMultiset`.
  - Theorem 14 (lines 683–696):
    `exists_ge_of_multisetDistinguishingNumber_eq`.

## Formalization notes

In Theorem 10 (`arXiv:1607.05675v2`, `pebody2017.tex`, lines 518–552), the Fourier coefficient of
`f_{(a, b), (a_1, ..., a_{k-1})}` at `x = e_i` is stated as `+2^{k-2} a_i` (line 523), and the
proof writes on line 549: "For `z = 0` or `e_i`, the Fourier Transform is clearly `2^{k-2}`."
Under the paper's pairing `<x, y> = x_1 y_1 + ⋯ + x_{k-1} y_{k-1}` (line 385) and Fourier
transform `f̂(x) = ∑_{y} f(y) (-1)^{<x, y>}` (line 387), every term with `y_i = 1` satisfies
`(-1)^{<e_i, y>} = -1`, so `∑_{y} y_i (-1)^{<e_i, y>} = -2^{k-2}`. Hence for `k ≥ 3`, the actual
Fourier coefficient at `x = e_i` is `-2^{k-2} a_i` (see
`multisetFourier_standardMultiset_single_ne_pos_two_pow_mul` and
`multisetFourier_standardMultiset_sign_counterexample`); correspondingly, in the proof of
Theorem 13 (`pebody2017.tex`, lines 665–677), the translates `x₁, x₂` are chosen to make the
translated Fourier coefficients at `e_i` negative rather than positive, and `w_i > 0` is proved
via Fourier inversion (fixing the typographical subscript `b_{k-1}` to `a_{k-1}` on line 625).
Additionally, when `k = 2` (`k - 1 = 1`), the cases `x = e_1` and `x = h` coincide and the
Fourier coefficient at `(1)` is `(a - b) - a_1` (see
`multisetFourier_standardMultiset_fin_one_counterexample`). The repaired formula holds uniformly
for all `1 ≤ m` (`multisetFourier_standardMultiset_eq_sum`) and in disjoint four-case form for
`3 ≤ k` (`multisetFourier_standardMultiset`). See `README.md` for full details.
-/

public section

namespace Papers.arxiv_1607_05675

open scoped BigOperators

/-! ### Private `ZMod 2` and `Finset` helpers -/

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

private lemma zmod2_val_one : ((1 : ZMod 2).val) = 1 := rfl

private lemma zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma zmod2_natCast_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rcases zmod2_eq_zero_or_one (n : ZMod 2) with h | h
  · have hev : Even n := (zmod2_natCast_eq_zero_iff n).mp h
    rw [h]
    exact ⟨fun h01 ↦ absurd h01 (by decide), fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hev)⟩
  · have hodd : Odd n := by
      rw [← Nat.not_even_iff_odd, ← zmod2_natCast_eq_zero_iff, h]
      decide
    simp [h, hodd]

/-- If all zero-sum tuples of length `< k` have equal Fourier products for `f₁` and `f₂`, then any
subset `A : Finset ι` of cardinality `< k` on which `∑ j ∈ A, y j = 0` has equal Fourier
products. -/
private lemma prod_multisetFourier_finset_eq_of_lt {m k : ℕ} {ι : Type*}
    {f₁ f₂ : Hypercube m → ℕ}
    (hlt : ∀ i < k, ∀ x : Fin i → Hypercube m, ∑ j : Fin i, x j = 0 →
      (∏ j : Fin i, multisetFourier f₁ (x j)) = ∏ j : Fin i, multisetFourier f₂ (x j))
    (A : Finset ι) (y : ι → Hypercube m) (hcard : A.card < k) (hsum : ∑ j ∈ A, y j = 0) :
    (∏ j ∈ A, multisetFourier f₁ (y j)) = ∏ j ∈ A, multisetFourier f₂ (y j) := by
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have hsum_eA : ∑ r : Fin A.card, y (eA r).1 = 0 :=
    (Fintype.sum_equiv eA _ _ fun _ ↦ rfl).trans ((Finset.sum_coe_sort A y).trans hsum)
  have hprod_eA := hlt A.card hcard (fun r ↦ y (eA r).1) hsum_eA
  have hrew : ∀ φ : Hypercube m → ℕ,
      (∏ r : Fin A.card, multisetFourier φ (y (eA r).1)) = ∏ j ∈ A, multisetFourier φ (y j) :=
    fun φ ↦ (Fintype.prod_equiv eA _ _ fun _ ↦ rfl).trans
      (Finset.prod_coe_sort A (fun j ↦ multisetFourier φ (y j)))
  rwa [hrew f₁, hrew f₂] at hprod_eA

/-! ### All-ones vector `h` and distinctness of `{0, e_i, h}` -/

/-- The all-ones vector `h = (1, ..., 1) ∈ Hypercube m`. -/
def allOnes (m : ℕ) : Hypercube m :=
  fun _ ↦ 1

section AllOnes

theorem allOnes_def (m : ℕ) : allOnes m = fun _ ↦ (1 : ZMod 2) := by rfl

@[simp, grind =]
theorem allOnes_apply (m : ℕ) (i : Fin m) : allOnes m i = 1 := by rfl

/-- The sum of the standard basis vectors equals `allOnes m`: `e₁ + ⋯ + e_m = h`. -/
theorem sum_single_eq_allOnes (m : ℕ) :
    (∑ i : Fin m, Pi.single i (1 : ZMod 2)) = allOnes m := by
  funext j; simp [Finset.sum_apply, Pi.single_apply]

/-- The standard basis vectors together with `allOnes m` sum to `0`: `e₁ + ⋯ + e_m + h = 0`. -/
theorem sum_single_add_allOnes (m : ℕ) :
    (∑ i : Fin m, Pi.single i (1 : ZMod 2)) + allOnes m = 0 := by
  rw [sum_single_eq_allOnes, zmod2_add_self]

/-- The sign pairing `<x, h>` with the all-ones vector equals `1` if `∑ i, (x i).val` is even and
`-1` if it is odd. -/
@[simp, grind =]
theorem hypercubePair_allOnes_right {m : ℕ} (x : Hypercube m) :
    hypercubePair x (allOnes m) = if Even (∑ i : Fin m, (x i).val) then 1 else -1 := by
  rw [hypercubePair_def]
  have hdot : dotProduct x (allOnes m) = ((∑ i : Fin m, (x i).val : ℕ) : ZMod 2) := by
    simp only [dotProduct, allOnes_apply, mul_one, Nat.cast_sum, ZMod.natCast_zmod_val]
  rw [hdot]
  simp only [zmod2_natCast_eq_zero_iff]

/-- The sign pairing `<h, y>` with the all-ones vector equals `1` if `∑ i, (y i).val` is even and
`-1` if it is odd. -/
@[simp, grind =]
theorem hypercubePair_allOnes_left {m : ℕ} (y : Hypercube m) :
    hypercubePair (allOnes m) y = if Even (∑ i : Fin m, (y i).val) then 1 else -1 := by
  rw [hypercubePair_comm, hypercubePair_allOnes_right]

/-- Every standard basis vector `Pi.single i 1` in `Hypercube m` is nonzero. -/
theorem single_ne_zero {m : ℕ} (i : Fin m) :
    Pi.single i (1 : ZMod 2) ≠ (0 : Hypercube m) := by
  intro h; have hi := congrFun h i; simp at hi

/-- The map `i ↦ Pi.single i 1` into `Hypercube m` is injective. -/
theorem single_injective {m : ℕ} :
    Function.Injective (fun i : Fin m ↦ Pi.single i (1 : ZMod 2)) := by
  intro i j h; by_contra hij; have hi := congrFun h i; simp [Ne.symm hij] at hi

/-- For `1 ≤ m`, the all-ones vector `allOnes m` is nonzero. -/
theorem allOnes_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    allOnes m ≠ 0 := by
  intro h; have h0 := congrFun h ⟨0, by omega⟩; simp at h0

/-- For `2 ≤ m`, `allOnes m` is distinct from every standard basis vector `Pi.single i 1`. -/
theorem allOnes_ne_single {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    allOnes m ≠ Pi.single i (1 : ZMod 2) := by
  intro h
  let j : Fin m := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by
    intro hjeq
    have hval := congrArg Fin.val hjeq
    dsimp only [j] at hval
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0] at hval
      change 1 = i.1 at hval
      omega
    · rw [ite_eq_right hi0] at hval
      exact hi0 hval.symm
  have hj := congrFun h j
  simp [hji] at hj

/-- Symmetric form of `allOnes_ne_single`: `Pi.single i 1 ≠ allOnes m` for `2 ≤ m`. -/
theorem single_ne_allOnes {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    Pi.single i (1 : ZMod 2) ≠ allOnes m :=
  (allOnes_ne_single hm i).symm

end AllOnes

/-! ### Standard-form multisets `f_{(a, b), w}` -/

/-- The standard-form multiset `f_{(a, b), w}` on `Hypercube m`, taking value
`a + ∑ i, w i * (x i).val` when `∑ i, (x i).val` is even and
`b + ∑ i, w i * (x i).val` when `∑ i, (x i).val` is odd. -/
def standardMultiset {m : ℕ} (a b : ℕ) (w : Fin m → ℕ) (x : Hypercube m) : ℕ :=
  (if Even (∑ i : Fin m, (x i).val) then a else b) + ∑ i : Fin m, w i * (x i).val

section StandardMultiset

theorem standardMultiset_def {m : ℕ} (a b : ℕ) (w : Fin m → ℕ) :
    standardMultiset a b w =
      fun x ↦ (if Even (∑ i : Fin m, (x i).val) then a else b) +
        ∑ i : Fin m, w i * (x i).val := by
  rfl

theorem standardMultiset_apply {m : ℕ} (a b : ℕ) (w : Fin m → ℕ) (x : Hypercube m) :
    standardMultiset a b w x =
      (if Even (∑ i : Fin m, (x i).val) then a else b) + ∑ i : Fin m, w i * (x i).val := by
  rfl

@[simp, grind =]
theorem standardMultiset_zero {m : ℕ} (a b : ℕ) (w : Fin m → ℕ) :
    standardMultiset a b w 0 = a := by
  simp [standardMultiset_apply]

@[simp, grind =]
theorem standardMultiset_single {m : ℕ} (a b : ℕ) (w : Fin m → ℕ) (i : Fin m) :
    standardMultiset a b w (Pi.single i (1 : ZMod 2)) = b + w i := by
  let e : Hypercube m := Pi.single i (1 : ZMod 2)
  change standardMultiset a b w e = b + w i
  rw [standardMultiset_apply]
  have hsum1 : (∑ j : Fin m, (e j).val) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [e, zmod2_val_one]
    · intro j _ hji; simp [e, hji]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hsum2 : (∑ j : Fin m, w j * (e j).val) = w i := by
    rw [Finset.sum_eq_single i]
    · simp [e, zmod2_val_one]
    · intro j _ hji; simp [e, hji]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [hsum1, hsum2]; simp

@[simp, grind =]
theorem standardMultiset_allOnes {m : ℕ} (a b : ℕ) (w : Fin m → ℕ) :
    standardMultiset a b w (allOnes m) = (if Even m then a else b) + ∑ i : Fin m, w i := by
  simp [standardMultiset_apply, zmod2_val_one]

/-- Regardless of the parity of `m`, evaluating `standardMultiset a b w` and
`standardMultiset b a w` at `allOnes m` yields `{a + ∑ i, w i, b + ∑ i, w i}`. -/
theorem standardMultiset_allOnes_eq_or {m : ℕ} (a b : ℕ) (w : Fin m → ℕ) :
    (standardMultiset a b w (allOnes m) = a + ∑ i : Fin m, w i ∧
      standardMultiset b a w (allOnes m) = b + ∑ i : Fin m, w i) ∨
    (standardMultiset a b w (allOnes m) = b + ∑ i : Fin m, w i ∧
      standardMultiset b a w (allOnes m) = a + ∑ i : Fin m, w i) := by
  by_cases hm : Even m
  · exact Or.inl ⟨by simp [hm], by simp [hm]⟩
  · exact Or.inr ⟨by simp [hm], by simp [hm]⟩

end StandardMultiset

/-! ### Fourier transform of standard-form multisets -/

/-- General additive formula for the Fourier transform of `standardMultiset a b w` on `Hypercube m`
for `1 ≤ m`:
`f̂(x) = 2^{m-1}(a + b + ∑ w_i) · 1_{x=0} - ∑_i 2^{m-1} w_i · 1_{x=e_i} + 2^{m-1}(a - b) · 1_{x=h}`.
This formula holds uniformly for all `1 ≤ m`, including `m = 1` where `e_0 = h`. -/
theorem multisetFourier_standardMultiset_eq_sum {m : ℕ} (hm : 1 ≤ m)
    (a b : ℕ) (w : Fin m → ℕ) (x : Hypercube m) :
    multisetFourier (standardMultiset a b w) x =
      (if x = 0 then (2 : ℤ) ^ (m - 1) * ((a : ℤ) + (b : ℤ) + ∑ i : Fin m, (w i : ℤ)) else 0) -
        (∑ i : Fin m,
          if x = Pi.single i (1 : ZMod 2) then (2 : ℤ) ^ (m - 1) * (w i : ℤ) else 0) +
        (if x = allOnes m then (2 : ℤ) ^ (m - 1) * ((a : ℤ) - (b : ℤ)) else 0) := by
  let g : Hypercube m → ℤ := fun z ↦
    (if z = 0 then (2 : ℤ) ^ (m - 1) * ((a : ℤ) + (b : ℤ) + ∑ i : Fin m, (w i : ℤ)) else 0) -
      (∑ i : Fin m,
        if z = Pi.single i (1 : ZMod 2) then (2 : ℤ) ^ (m - 1) * (w i : ℤ) else 0) +
      (if z = allOnes m then (2 : ℤ) ^ (m - 1) * ((a : ℤ) - (b : ℤ)) else 0)
  have hfg : fourierTransform g = fourierTransform (multisetFourier (standardMultiset a b w)) := by
    funext y
    rw [fourierTransform_multisetFourier, fourierTransform_apply]
    simp only [g, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht0 :
        (∑ z : Hypercube m,
          (if z = 0 then (2 : ℤ) ^ (m - 1) * ((a : ℤ) + (b : ℤ) + ∑ i : Fin m, (w i : ℤ))
            else 0) * hypercubePair y z) =
          (2 : ℤ) ^ (m - 1) * ((a : ℤ) + (b : ℤ) + ∑ i : Fin m, (w i : ℤ)) := by
      rw [Finset.sum_eq_single (0 : Hypercube m)]
      · simp
      · intro z _ hz0; simp [hz0]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hte :
        (∑ z : Hypercube m,
          (∑ i : Fin m,
            if z = Pi.single i (1 : ZMod 2) then (2 : ℤ) ^ (m - 1) * (w i : ℤ) else 0) *
            hypercubePair y z) =
          (2 : ℤ) ^ (m - 1) *
            ∑ i : Fin m, (w i : ℤ) * hypercubePair y (Pi.single i (1 : ZMod 2)) := by
      calc
        _ = ∑ z : Hypercube m, ∑ i : Fin m,
              (if z = Pi.single i (1 : ZMod 2) then (2 : ℤ) ^ (m - 1) * (w i : ℤ) else 0) *
                hypercubePair y z := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
        _ = ∑ i : Fin m, ∑ z : Hypercube m,
              (if z = Pi.single i (1 : ZMod 2) then (2 : ℤ) ^ (m - 1) * (w i : ℤ) else 0) *
                hypercubePair y z := Finset.sum_comm
        _ = ∑ i : Fin m, (2 : ℤ) ^ (m - 1) * ((w i : ℤ) *
              hypercubePair y (Pi.single i (1 : ZMod 2))) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single (Pi.single i (1 : ZMod 2))]
              · rw [ite_eq_left rfl, mul_assoc]
              · intro z _ hzi; simp [hzi]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        _ = (2 : ℤ) ^ (m - 1) *
              ∑ i : Fin m, (w i : ℤ) * hypercubePair y (Pi.single i (1 : ZMod 2)) :=
            (Finset.mul_sum _ _ _).symm
    have hth :
        (∑ z : Hypercube m,
          (if z = allOnes m then (2 : ℤ) ^ (m - 1) * ((a : ℤ) - (b : ℤ)) else 0) *
            hypercubePair y z) =
          (2 : ℤ) ^ (m - 1) * (((a : ℤ) - (b : ℤ)) * hypercubePair y (allOnes m)) := by
      rw [Finset.sum_eq_single (allOnes m)]
      · rw [ite_eq_left rfl, mul_assoc]
      · intro z _ hzh; simp [hzh]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [ht0, hte, hth]
    have hlin : (∑ i : Fin m, (w i : ℤ)) -
        (∑ i : Fin m, (w i : ℤ) * hypercubePair y (Pi.single i (1 : ZMod 2))) =
        2 * ∑ i : Fin m, (w i : ℤ) * ((y i).val : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord := one_sub_hypercubePair_single y i
      calc
        (w i : ℤ) - (w i : ℤ) * hypercubePair y (Pi.single i (1 : ZMod 2))
            = (w i : ℤ) * (1 - hypercubePair y (Pi.single i (1 : ZMod 2))) := by ring
        _ = (w i : ℤ) * (2 * ((y i).val : ℤ)) := by rw [hcoord]
        _ = 2 * ((w i : ℤ) * ((y i).val : ℤ)) := by ring
    have hpar : ((a : ℤ) + (b : ℤ)) + ((a : ℤ) - (b : ℤ)) * hypercubePair y (allOnes m) =
        2 * (if Even (∑ i : Fin m, (y i).val) then (a : ℤ) else (b : ℤ)) := by
      rw [hypercubePair_allOnes_right]; split_ifs <;> ring
    have hpow : (2 : ℤ) ^ (m - 1) * 2 = (2 : ℤ) ^ m := by
      have hm1 : (m - 1) + 1 = m := by omega
      rw [← pow_succ, hm1]
    have hcast : (standardMultiset a b w y : ℤ) =
        (if Even (∑ i : Fin m, (y i).val) then (a : ℤ) else (b : ℤ)) +
          ∑ i : Fin m, (w i : ℤ) * ((y i).val : ℤ) := by
      rw [standardMultiset_apply]; push_cast; split_ifs <;> rfl
    rw [hcast, ← hpow]
    calc
      (2 : ℤ) ^ (m - 1) * ((a : ℤ) + (b : ℤ) + ∑ i : Fin m, (w i : ℤ)) -
          (2 : ℤ) ^ (m - 1) *
            (∑ i : Fin m, (w i : ℤ) * hypercubePair y (Pi.single i (1 : ZMod 2))) +
          (2 : ℤ) ^ (m - 1) * (((a : ℤ) - (b : ℤ)) * hypercubePair y (allOnes m))
          = (2 : ℤ) ^ (m - 1) *
              ((((a : ℤ) + (b : ℤ)) + ((a : ℤ) - (b : ℤ)) * hypercubePair y (allOnes m)) +
                ((∑ i : Fin m, (w i : ℤ)) -
                  (∑ i : Fin m, (w i : ℤ) * hypercubePair y (Pi.single i (1 : ZMod 2))))) := by
            ring
      _ = (2 : ℤ) ^ (m - 1) * 2 *
            ((if Even (∑ i : Fin m, (y i).val) then (a : ℤ) else (b : ℤ)) +
              ∑ i : Fin m, (w i : ℤ) * ((y i).val : ℤ)) := by
            rw [hpar, hlin]; ring
  exact congrFun (fourierTransform_injective hfg).symm x

/-- Fourier coefficient of `standardMultiset a b w` at `0` for `1 ≤ m`. -/
theorem multisetFourier_standardMultiset_zero {m : ℕ} (hm : 1 ≤ m)
    (a b : ℕ) (w : Fin m → ℕ) :
    multisetFourier (standardMultiset a b w) 0 =
      (2 : ℤ) ^ (m - 1) * ((a : ℤ) + (b : ℤ) + ∑ i : Fin m, (w i : ℤ)) := by
  rw [multisetFourier_standardMultiset_eq_sum hm]
  simp [fun i : Fin m ↦ (single_ne_zero i).symm, (allOnes_ne_zero hm).symm]

/-- Fourier coefficient of `standardMultiset a b w` at a standard basis vector `e_i` for `2 ≤ m`.
Note the negative sign `-2^{m-1} w_i`. -/
theorem multisetFourier_standardMultiset_single {m : ℕ} (hm : 2 ≤ m)
    (a b : ℕ) (w : Fin m → ℕ) (i : Fin m) :
    multisetFourier (standardMultiset a b w) (Pi.single i (1 : ZMod 2)) =
      -((2 : ℤ) ^ (m - 1) * (w i : ℤ)) := by
  rw [multisetFourier_standardMultiset_eq_sum (by omega)]
  have hsum :
      (∑ j : Fin m,
        if (Pi.single i (1 : ZMod 2) : Hypercube m) = Pi.single j (1 : ZMod 2) then
          (2 : ℤ) ^ (m - 1) * (w j : ℤ)
        else 0) = (2 : ℤ) ^ (m - 1) * (w i : ℤ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [show (Pi.single i (1 : ZMod 2) : Hypercube m) ≠ Pi.single j (1 : ZMod 2) from
        fun h ↦ hji (single_injective h).symm]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [hsum]
  simp [single_ne_zero i, single_ne_allOnes hm i]

/-- Fourier coefficient of `standardMultiset a b w` at `allOnes m` for `2 ≤ m`. -/
theorem multisetFourier_standardMultiset_allOnes {m : ℕ} (hm : 2 ≤ m)
    (a b : ℕ) (w : Fin m → ℕ) :
    multisetFourier (standardMultiset a b w) (allOnes m) =
      (2 : ℤ) ^ (m - 1) * ((a : ℤ) - (b : ℤ)) := by
  rw [multisetFourier_standardMultiset_eq_sum (by omega)]
  simp [allOnes_ne_zero (by omega : 1 ≤ m), fun i : Fin m ↦ allOnes_ne_single hm i]

/-- Fourier coefficient of `standardMultiset a b w` vanishes outside `{0, e_i, h}` for `2 ≤ m`. -/
theorem multisetFourier_standardMultiset_of_other {m : ℕ} (hm : 2 ≤ m)
    (a b : ℕ) (w : Fin m → ℕ) {x : Hypercube m}
    (hx0 : x ≠ 0) (hxe : ∀ i : Fin m, x ≠ Pi.single i (1 : ZMod 2)) (hxh : x ≠ allOnes m) :
    multisetFourier (standardMultiset a b w) x = 0 := by
  rw [multisetFourier_standardMultiset_eq_sum (by omega)]
  simp [hx0, hxe, hxh]

/-- Fourier transform of `standardMultiset a b w` on `Hypercube (k - 1)` for `3 ≤ k`, in disjoint
four-case form (the repaired statement of Theorem 10 with `-2^{k-2} w_i` at `x = e_i`). -/
theorem multisetFourier_standardMultiset {k : ℕ} (hk : 3 ≤ k)
    (a b : ℕ) (w : Fin (k - 1) → ℕ) (x : Hypercube (k - 1)) :
    multisetFourier (standardMultiset a b w) x =
      if x = 0 then
        (2 : ℤ) ^ (k - 2) * ((a : ℤ) + (b : ℤ) + ∑ i : Fin (k - 1), (w i : ℤ))
      else if h : ∃ i : Fin (k - 1), x = Pi.single i (1 : ZMod 2) then
        -((2 : ℤ) ^ (k - 2) * (w h.choose : ℤ))
      else if x = allOnes (k - 1) then
        (2 : ℤ) ^ (k - 2) * ((a : ℤ) - (b : ℤ))
      else 0 := by
  have hm : 2 ≤ k - 1 := by omega
  have hsub : (k - 1) - 1 = k - 2 := by omega
  by_cases hx0 : x = 0
  · subst hx0; rw [ite_eq_left rfl, multisetFourier_standardMultiset_zero (by omega), hsub]
  · rw [ite_eq_right hx0]
    by_cases hxe : ∃ i : Fin (k - 1), x = Pi.single i (1 : ZMod 2)
    · rw [dite_eq_left hxe, congrArg (multisetFourier (standardMultiset a b w)) hxe.choose_spec,
        multisetFourier_standardMultiset_single hm, hsub]
    · rw [dite_eq_right hxe]
      by_cases hxh : x = allOnes (k - 1)
      · subst hxh; rw [ite_eq_left rfl, multisetFourier_standardMultiset_allOnes hm, hsub]
      · rw [ite_eq_right hxh]; push Not at hxe
        exact multisetFourier_standardMultiset_of_other hm a b w hx0 hxe hxh

/-- In dimension `1` (`k = 2`), where `e_0 = h = allOnes 1`, the Fourier coefficient of
`standardMultiset a b w` at `allOnes 1` combines the `e_0` and `h` terms as `(a - b) - w 0`. -/
theorem multisetFourier_standardMultiset_fin_one (a b : ℕ) (w : Fin 1 → ℕ) :
    multisetFourier (standardMultiset a b w) (allOnes 1) = (a : ℤ) - (b : ℤ) - (w 0 : ℤ) := by
  have heq : allOnes 1 = Pi.single (0 : Fin 1) (1 : ZMod 2) := by funext i; fin_cases i; simp
  rw [multisetFourier_standardMultiset_eq_sum le_rfl, ite_eq_right (allOnes_ne_zero le_rfl),
    ite_eq_left rfl, Fin.sum_univ_one, ite_eq_left heq]
  norm_num
  ring

/-! ### Counterexamples to the printed statement of Theorem 10 -/

/-- For every `k ≥ 3`, every `a, b : ℕ`, every positive weight family `w : Fin (k - 1) → ℕ`, and
every coordinate `i : Fin (k - 1)`, the Fourier coefficient at `e_i` does not equal
`+2^{k-2} w_i` (it equals `-2^{k-2} w_i < 0`). -/
theorem multisetFourier_standardMultiset_single_ne_pos_two_pow_mul {k : ℕ} (hk : 3 ≤ k)
    (a b : ℕ) {w : Fin (k - 1) → ℕ} (hw : ∀ i, 0 < w i) (i : Fin (k - 1)) :
    multisetFourier (standardMultiset a b w) (Pi.single i (1 : ZMod 2)) ≠
      (2 : ℤ) ^ (k - 2) * (w i : ℤ) := by
  have hm : 2 ≤ k - 1 := by omega
  have hsub : (k - 1) - 1 = k - 2 := by omega
  rw [multisetFourier_standardMultiset_single hm, hsub]
  have hwpos : (0 : ℤ) < (w i : ℤ) := Int.natCast_pos.mpr (hw i)
  have hpos : 0 < (2 : ℤ) ^ (k - 2) * (w i : ℤ) := by positivity
  omega

/-- Concrete counterexample to the positive sign `+2^{k-2} a_i` in Theorem 10
at `k = 3`, `a = 0`, `b = 1`, `w = (1, 1)`: `f̂(e_0) = -2 ≠ 2`. -/
theorem multisetFourier_standardMultiset_sign_counterexample :
    multisetFourier (standardMultiset 0 1 (fun _ : Fin 2 ↦ 1)) (Pi.single 0 (1 : ZMod 2)) = -2 ∧
    multisetFourier (standardMultiset 0 1 (fun _ : Fin 2 ↦ 1)) (Pi.single 0 (1 : ZMod 2)) ≠
      (2 : ℤ) ^ (3 - 2) * ((1 : ℕ) : ℤ) := by
  have hval :
      multisetFourier (standardMultiset 0 1 (fun _ : Fin 2 ↦ 1)) (Pi.single 0 (1 : ZMod 2)) =
        -2 := by
    rw [multisetFourier_standardMultiset_single (by omega : 2 ≤ 2)]; norm_num
  exact ⟨hval, by rw [hval]; decide⟩

/-- Concrete counterexample at `k = 2` (`m = 1`), `a = 0`, `b = 1`, `w = (1)`: here `e_0 = h`
coincide and `f̂(h) = -2`, differing from `+2^0 w_0 = 1`, `-2^0 w_0 = -1`, and `2^0(a - b) = -1`. -/
theorem multisetFourier_standardMultiset_fin_one_counterexample :
    Pi.single (0 : Fin 1) (1 : ZMod 2) = allOnes 1 ∧
    multisetFourier (standardMultiset 0 1 (fun _ : Fin 1 ↦ 1)) (allOnes 1) = -2 ∧
    multisetFourier (standardMultiset 0 1 (fun _ : Fin 1 ↦ 1)) (allOnes 1) ≠
      (2 : ℤ) ^ (2 - 2) * ((1 : ℕ) : ℤ) ∧
    multisetFourier (standardMultiset 0 1 (fun _ : Fin 1 ↦ 1)) (allOnes 1) ≠
      -((2 : ℤ) ^ (2 - 2) * ((1 : ℕ) : ℤ)) ∧
    multisetFourier (standardMultiset 0 1 (fun _ : Fin 1 ↦ 1)) (allOnes 1) ≠
      (2 : ℤ) ^ (2 - 2) * ((0 : ℤ) - (1 : ℤ)) := by
  have heq : Pi.single (0 : Fin 1) (1 : ZMod 2) = allOnes 1 := by funext i; fin_cases i; simp
  have hval : multisetFourier (standardMultiset 0 1 (fun _ : Fin 1 ↦ 1)) (allOnes 1) = -2 := by
    rw [multisetFourier_standardMultiset_fin_one]; norm_num
  refine ⟨heq, hval, ?_, ?_, ?_⟩ <;> (rw [hval]; decide)

/-! ### Distinguishing number of standard-form twin multisets -/

/-- Helper for `multisetDistinguishingNumber_standardMultiset` when `3 ≤ k`: no zero-sum sequence
of length `< k` separates `standardMultiset a b w` and `standardMultiset b a w`. -/
private lemma prod_multisetFourier_standardMultiset_eq_of_lt {k : ℕ} (hk3 : 3 ≤ k)
    (a b : ℕ) (w : Fin (k - 1) → ℕ) {i : ℕ} (hi : i < k)
    (x : Fin i → Hypercube (k - 1)) (hsum : ∑ j : Fin i, x j = 0) :
    (∏ j : Fin i, multisetFourier (standardMultiset a b w) (x j)) =
      ∏ j : Fin i, multisetFourier (standardMultiset b a w) (x j) := by
  have hm : 2 ≤ k - 1 := by omega
  let f₁ : Hypercube (k - 1) → ℕ := standardMultiset a b w
  let f₂ : Hypercube (k - 1) → ℕ := standardMultiset b a w
  have hrel : ∀ y : Hypercube (k - 1),
      multisetFourier f₂ y = (if y = allOnes (k - 1) then -1 else 1) * multisetFourier f₁ y := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      simp only [f₁, f₂, ite_eq_right (allOnes_ne_zero (by omega : 1 ≤ k - 1)).symm, one_mul,
        multisetFourier_standardMultiset_zero (by omega : 1 ≤ k - 1)]
      ring
    · by_cases hye : ∃ c : Fin (k - 1), y = Pi.single c (1 : ZMod 2)
      · rcases hye with ⟨c, rfl⟩
        simp only [f₁, f₂, ite_eq_right (single_ne_allOnes hm c), one_mul,
          multisetFourier_standardMultiset_single hm]
      · by_cases hyh : y = allOnes (k - 1)
        · subst hyh; simp only [f₁, f₂, ite_true, multisetFourier_standardMultiset_allOnes hm]; ring
        · push Not at hye
          rw [ite_eq_right hyh, one_mul]
          dsimp only [f₁, f₂]
          rw [multisetFourier_standardMultiset_of_other hm b a w hy0 hye hyh,
            multisetFourier_standardMultiset_of_other hm a b w hy0 hye hyh]
  by_contra hne
  have hsupp : ∀ j : Fin i,
      x j = 0 ∨ (∃ c : Fin (k - 1), x j = Pi.single c (1 : ZMod 2)) ∨
        x j = allOnes (k - 1) := by
    intro j; by_contra hnot; push Not at hnot
    rcases hnot with ⟨hx0, hxe, hxh⟩
    apply hne
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (multisetFourier_standardMultiset_of_other hm a b w hx0 hxe hxh),
      Finset.prod_eq_zero (Finset.mem_univ j)
        (multisetFourier_standardMultiset_of_other hm b a w hx0 hxe hxh)]
  let H : Finset (Fin i) := Finset.univ.filter (fun j ↦ x j = allOnes (k - 1))
  have hprod_rel : (∏ j : Fin i, multisetFourier f₂ (x j)) =
      (-1 : ℤ) ^ H.card * (∏ j : Fin i, multisetFourier f₁ (x j)) := by
    calc
      (∏ j : Fin i, multisetFourier f₂ (x j))
          = ∏ j : Fin i,
              ((if x j = allOnes (k - 1) then (-1 : ℤ) else 1) * multisetFourier f₁ (x j)) :=
            Finset.prod_congr rfl fun j _ ↦ hrel (x j)
      _ = (∏ j : Fin i, if x j = allOnes (k - 1) then (-1 : ℤ) else 1) *
            (∏ j : Fin i, multisetFourier f₁ (x j)) := Finset.prod_mul_distrib
      _ = (-1 : ℤ) ^ H.card * (∏ j : Fin i, multisetFourier f₁ (x j)) := by
            congr 1; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hH_odd : Odd H.card := by
    by_contra hnotodd
    rw [(Nat.not_odd_iff_even.mp hnotodd).neg_one_pow, one_mul] at hprod_rel
    exact hne hprod_rel.symm
  have hH_nonempty : H.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hempty
    rw [hempty, Finset.card_empty] at hH_odd; exact absurd hH_odd (by decide)
  have hE_nonempty : ∀ c : Fin (k - 1),
      (Finset.univ.filter (fun j : Fin i ↦ x j = Pi.single c (1 : ZMod 2))).Nonempty := by
    intro c
    let Ec : Finset (Fin i) := Finset.univ.filter (fun j : Fin i ↦ x j = Pi.single c (1 : ZMod 2))
    have hcoord : ∀ j : Fin i,
        x j c = (if x j = allOnes (k - 1) then (1 : ZMod 2) else 0) +
          (if x j = Pi.single c (1 : ZMod 2) then (1 : ZMod 2) else 0) := by
      intro j
      rcases hsupp j with hj0 | ⟨c', hjc'⟩ | hjh
      · simp [hj0, (allOnes_ne_zero (by omega : 1 ≤ k - 1)).symm, (single_ne_zero c).symm]
      · rw [hjc']
        by_cases hcc' : c' = c
        · subst hcc'; simp [single_ne_allOnes hm c']
        · simp [single_ne_allOnes hm c',
            show (Pi.single c' (1 : ZMod 2) : Hypercube (k - 1)) ≠ Pi.single c (1 : ZMod 2) from
              fun h ↦ hcc' (single_injective h), Ne.symm hcc']
      · rw [hjh]; simp [allOnes_ne_single hm c]
    have hsum_c : (0 : ZMod 2) = (H.card : ZMod 2) + (Ec.card : ZMod 2) := by
      have h0 : (∑ j : Fin i, x j) c = 0 := by rw [hsum]; rfl
      rw [Finset.sum_apply] at h0; rw [← h0]; simp_rw [hcoord]
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    rw [(zmod2_natCast_eq_one_iff H.card).mpr hH_odd] at hsum_c
    have hE1 : (Ec.card : ZMod 2) = 1 := by
      rcases zmod2_eq_zero_or_one (Ec.card : ZMod 2) with h0 | h1
      · rw [h0, add_zero] at hsum_c; exact absurd hsum_c (by decide)
      · exact h1
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.cast_zero] at hE1; exact absurd hE1 (by decide))
  let idx : Option (Fin (k - 1)) → Fin i
    | none => hH_nonempty.choose
    | some c => (hE_nonempty c).choose
  have hidx_inj : Function.Injective idx := by
    intro o₁ o₂ h
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some c₂ =>
        have h1 : x (idx none) = allOnes (k - 1) := (Finset.mem_filter.mp hH_nonempty.choose_spec).2
        have h2 : x (idx (some c₂)) = Pi.single c₂ (1 : ZMod 2) :=
          (Finset.mem_filter.mp (hE_nonempty c₂).choose_spec).2
        rw [h] at h1; exact absurd (h1.symm.trans h2) (allOnes_ne_single hm c₂)
    | some c₁ =>
      cases o₂ with
      | none =>
        have h1 : x (idx (some c₁)) = Pi.single c₁ (1 : ZMod 2) :=
          (Finset.mem_filter.mp (hE_nonempty c₁).choose_spec).2
        have h2 : x (idx none) = allOnes (k - 1) := (Finset.mem_filter.mp hH_nonempty.choose_spec).2
        rw [h] at h1; exact absurd (h1.symm.trans h2) (single_ne_allOnes hm c₁)
      | some c₂ =>
        have h1 : x (idx (some c₁)) = Pi.single c₁ (1 : ZMod 2) :=
          (Finset.mem_filter.mp (hE_nonempty c₁).choose_spec).2
        have h2 : x (idx (some c₂)) = Pi.single c₂ (1 : ZMod 2) :=
          (Finset.mem_filter.mp (hE_nonempty c₂).choose_spec).2
        rw [h] at h1; exact congrArg some (single_injective (h1.symm.trans h2))
  have hle := Fintype.card_le_of_injective idx hidx_inj
  simp only [Fintype.card_option, Fintype.card_fin] at hle
  omega

/-- For `1 ≤ k`, distinct `a, b : ℕ`, and positive weights `w : Fin (k - 1) → ℕ`, the standard-form
multisets `standardMultiset a b w` and `standardMultiset b a w` on `Hypercube (k - 1)` have
distinguishing number `k`. -/
theorem multisetDistinguishingNumber_standardMultiset {k : ℕ} (hk : 1 ≤ k)
    {a b : ℕ} (hab : a ≠ b) {w : Fin (k - 1) → ℕ} (hw : ∀ i, 0 < w i) :
    multisetDistinguishingNumber (Hypercube (k - 1))
      (standardMultiset a b w) (standardMultiset b a w) = (k : ℕ∞) := by
  rw [multisetDistinguishingNumber_eq_coe_iff_prod_multisetFourier]
  by_cases hk1 : k = 1
  · subst hk1
    constructor
    · refine ⟨fun _ ↦ 0, by simp, ?_⟩
      simp only [Fin.prod_univ_one, multisetFourier_eval_zero]
      have hsum : ∀ u v : ℕ, (∑ y : Hypercube 0, (standardMultiset u v w y : ℤ)) = (u : ℤ) := by
        intro u v
        have huniv : (Finset.univ : Finset (Hypercube 0)) = {0} := by
          ext y
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim y 0
        rw [huniv, Finset.sum_singleton, standardMultiset_zero]
      rw [hsum a b, hsum b a]; exact_mod_cast hab
    · intro i hi _ _; have hi0 : i = 0 := by omega
      subst hi0; simp
  · by_cases hk2 : k = 2
    · subst hk2
      constructor
      · refine ⟨fun _ ↦ allOnes 1, by rw [Fin.sum_univ_two, zmod2_add_self], ?_⟩
        rw [Fin.prod_univ_two, Fin.prod_univ_two,
          multisetFourier_standardMultiset_fin_one, multisetFourier_standardMultiset_fin_one]
        intro hsq
        have hfac : -4 * ((a : ℤ) - (b : ℤ)) * (w 0 : ℤ) = 0 := by linarith
        have hne_ab : (a : ℤ) - (b : ℤ) ≠ 0 := fun h0 ↦ hab (Int.ofNat.inj (sub_eq_zero.mp h0))
        have hne_w : (w 0 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hw 0))
        exact mul_ne_zero (mul_ne_zero (by decide) hne_ab) hne_w hfac
      · intro i hi x hsum
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · simp
        · simp only [Fin.sum_univ_one] at hsum
          simp only [Fin.prod_univ_one, hsum, multisetFourier_standardMultiset_zero le_rfl]
          ring
    · have hk3 : 3 ≤ k := by omega
      have hm : 2 ≤ k - 1 := by omega
      refine ⟨?_, fun i hi x hsum ↦
        prod_multisetFourier_standardMultiset_eq_of_lt hk3 a b w hi x hsum⟩
      let x : Fin k → Hypercube (k - 1) := fun j ↦
        if hj : j.1 < k - 1 then Pi.single ⟨j.1, hj⟩ (1 : ZMod 2) else allOnes (k - 1)
      have hsucc : k = (k - 1) + 1 := by omega
      have hsum_x : ∑ j : Fin k, x j = 0 := by
        rw [Fintype.sum_equiv (finCongr hsucc) x (fun r ↦ x ⟨r.1, by omega⟩) fun _ ↦ rfl,
          Fin.sum_univ_castSucc]
        have hfront : (∑ i : Fin (k - 1), x ⟨(i.castSucc : Fin ((k - 1) + 1)).1, by omega⟩) =
            ∑ i : Fin (k - 1), Pi.single i (1 : ZMod 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [x]; rw [dite_eq_left (by simp)]; rfl
        have hback : x ⟨(Fin.last (k - 1)).1, by omega⟩ = allOnes (k - 1) := by
          dsimp only [x]; rw [dite_eq_right (by simp)]
        rw [hfront, hback, sum_single_add_allOnes]
      refine ⟨x, hsum_x, ?_⟩
      have hprod_eq : ∀ φ : Hypercube (k - 1) → ℕ,
          (∏ j : Fin k, multisetFourier φ (x j)) =
            (∏ i : Fin (k - 1), multisetFourier φ (Pi.single i (1 : ZMod 2))) *
              multisetFourier φ (allOnes (k - 1)) := by
        intro φ
        have heq : (∏ j : Fin k, multisetFourier φ (x j)) =
            ∏ r : Fin ((k - 1) + 1), multisetFourier φ (x ⟨r.1, by omega⟩) :=
          Fintype.prod_equiv (finCongr hsucc) _ _ fun _ ↦ rfl
        rw [heq, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          dsimp only [x]; rw [dite_eq_left (by simp)]; rfl
        · dsimp only [x]; rw [dite_eq_right (by simp)]
      rw [hprod_eq (standardMultiset a b w), hprod_eq (standardMultiset b a w)]
      have hsing :
          (∏ i : Fin (k - 1),
              multisetFourier (standardMultiset b a w) (Pi.single i (1 : ZMod 2))) =
            ∏ i : Fin (k - 1),
              multisetFourier (standardMultiset a b w) (Pi.single i (1 : ZMod 2)) :=
        Finset.prod_congr rfl fun i _ ↦ by simp only [multisetFourier_standardMultiset_single hm]
      rw [hsing, multisetFourier_standardMultiset_allOnes hm a b w,
        multisetFourier_standardMultiset_allOnes hm b a w]
      have hprod_ne :
          (∏ i : Fin (k - 1),
              multisetFourier (standardMultiset a b w) (Pi.single i (1 : ZMod 2))) *
            ((2 : ℤ) ^ ((k - 1) - 1) * ((a : ℤ) - (b : ℤ))) ≠ 0 := by
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) ?_
        · rw [multisetFourier_standardMultiset_single hm]
          have hpow : (2 : ℤ) ^ ((k - 1) - 1) ≠ 0 := by positivity
          have hwi : (w i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hw i))
          exact neg_ne_zero.mpr (mul_ne_zero hpow hwi)
        · have hpow : (2 : ℤ) ^ ((k - 1) - 1) ≠ 0 := by positivity
          have hne_ab : (a : ℤ) - (b : ℤ) ≠ 0 := fun h0 ↦ hab (Int.ofNat.inj (sub_eq_zero.mp h0))
          exact mul_ne_zero hpow hne_ab
      intro heq_prod; apply hprod_ne; linarith

/-! ### Standard position and reduction by group automorphisms -/

/-- Two multisets `f₁, f₂ : Hypercube m → ℕ` are in *standard position* if their Fourier products
along `(e₁, ..., e_m, h)` differ:
`f̂₁(e₁) ⋯ f̂₁(e_m) f̂₁(h) ≠ f̂₂(e₁) ⋯ f̂₂(e_m) f̂₂(h)`. -/
def IsInStandardPosition {m : ℕ} (f₁ f₂ : Hypercube m → ℕ) : Prop :=
  (∏ i : Fin m, multisetFourier f₁ (Pi.single i (1 : ZMod 2))) *
      multisetFourier f₁ (allOnes m) ≠
    (∏ i : Fin m, multisetFourier f₂ (Pi.single i (1 : ZMod 2))) *
      multisetFourier f₂ (allOnes m)

section StandardPosition

theorem isInStandardPosition_def {m : ℕ} (f₁ f₂ : Hypercube m → ℕ) :
    IsInStandardPosition f₁ f₂ ↔
      (∏ i : Fin m, multisetFourier f₁ (Pi.single i (1 : ZMod 2))) *
          multisetFourier f₁ (allOnes m) ≠
        (∏ i : Fin m, multisetFourier f₂ (Pi.single i (1 : ZMod 2))) *
          multisetFourier f₂ (allOnes m) := by
  rfl

/-- Symmetry of `IsInStandardPosition`. -/
theorem isInStandardPosition_symm {m : ℕ} {f₁ f₂ : Hypercube m → ℕ}
    (h : IsInStandardPosition f₁ f₂) :
    IsInStandardPosition f₂ f₁ :=
  h.symm

/-- Translating a multiset leaves its Fourier product along `(e₁, ..., e_m, h)` unchanged, since
`e₁ + ⋯ + e_m + h = 0`. -/
@[grind =]
theorem prod_single_mul_allOnes_multisetFourier_translateMultiset {m : ℕ}
    (z : Hypercube m) (f : Hypercube m → ℕ) :
    (∏ i : Fin m, multisetFourier (translateMultiset z f) (Pi.single i (1 : ZMod 2))) *
        multisetFourier (translateMultiset z f) (allOnes m) =
      (∏ i : Fin m, multisetFourier f (Pi.single i (1 : ZMod 2))) *
        multisetFourier f (allOnes m) := by
  simp_rw [multisetFourier_translateMultiset]
  rw [Finset.prod_mul_distrib]
  have hpair :
      (∏ i : Fin m, hypercubePair (Pi.single i (1 : ZMod 2)) z) *
        hypercubePair (allOnes m) z = 1 := by
    rw [prod_hypercubePair_left, ← hypercubePair_add_left, sum_single_add_allOnes,
      hypercubePair_zero_left]
  calc
    (∏ i : Fin m, multisetFourier f (Pi.single i (1 : ZMod 2))) *
        (∏ i : Fin m, hypercubePair (Pi.single i (1 : ZMod 2)) z) *
        (multisetFourier f (allOnes m) * hypercubePair (allOnes m) z)
        = ((∏ i : Fin m, multisetFourier f (Pi.single i (1 : ZMod 2))) *
            multisetFourier f (allOnes m)) *
          ((∏ i : Fin m, hypercubePair (Pi.single i (1 : ZMod 2)) z) *
            hypercubePair (allOnes m) z) := by ring
    _ = (∏ i : Fin m, multisetFourier f (Pi.single i (1 : ZMod 2))) *
          multisetFourier f (allOnes m) := by rw [hpair, mul_one]

@[simp, grind =]
theorem isInStandardPosition_translateMultiset_left {m : ℕ}
    (z : Hypercube m) (f₁ f₂ : Hypercube m → ℕ) :
    IsInStandardPosition (translateMultiset z f₁) f₂ ↔ IsInStandardPosition f₁ f₂ := by
  simp only [isInStandardPosition_def, prod_single_mul_allOnes_multisetFourier_translateMultiset]

@[simp, grind =]
theorem isInStandardPosition_translateMultiset_right {m : ℕ}
    (z : Hypercube m) (f₁ f₂ : Hypercube m → ℕ) :
    IsInStandardPosition f₁ (translateMultiset z f₂) ↔ IsInStandardPosition f₁ f₂ := by
  simp only [isInStandardPosition_def, prod_single_mul_allOnes_multisetFourier_translateMultiset]

/-- Pushing forward two multisets on `Hypercube m` along an additive group automorphism preserves
their distinguishing number. -/
theorem multisetDistinguishingNumber_pushforwardMultiset_addEquiv {m : ℕ}
    (θ : Hypercube m ≃+ Hypercube m) (f₁ f₂ : Hypercube m → ℕ) :
    multisetDistinguishingNumber (Hypercube m)
        (pushforwardMultiset θ f₁) (pushforwardMultiset θ f₂) =
      multisetDistinguishingNumber (Hypercube m) f₁ f₂ := by
  let θL : Hypercube m ≃ₗ[ZMod 2] Hypercube m := addEquivEquivLinearEquiv θ
  have hcoe : (θL.toLinearMap : Hypercube m → Hypercube m) = (θ : Hypercube m → Hypercube m) :=
    funext fun x ↦ addEquivEquivLinearEquiv_apply θ x
  have hcoe_symm :
      (θL.symm.toLinearMap : Hypercube m → Hypercube m) = (θ.symm : Hypercube m → Hypercube m) := by
    funext x; apply θ.injective
    calc
      θ (θL.symm.toLinearMap x) = θL (θL.symm x) := (addEquivEquivLinearEquiv_apply θ _).symm
      _ = x := θL.apply_symm_apply x
      _ = θ (θ.symm x) := (θ.apply_symm_apply x).symm
  have hind : ∀ j : ℕ,
      IsMultisetIndistinguishable (Hypercube m) j
          (pushforwardMultiset θ f₁) (pushforwardMultiset θ f₂) ↔
        IsMultisetIndistinguishable (Hypercube m) j f₁ f₂ := by
    intro j; constructor
    · intro h
      have hback := isMultisetIndistinguishable_pushforwardMultiset_hypercube h θL.symm.toLinearMap
      have hcomp : ∀ φ : Hypercube m → ℕ,
          pushforwardMultiset θL.symm.toLinearMap (pushforwardMultiset θ φ) = φ := by
        intro φ; rw [← pushforwardMultiset_comp, hcoe_symm]
        have hid : (θ.symm : Hypercube m → Hypercube m) ∘ (θ : Hypercube m → Hypercube m) = id :=
          funext fun x ↦ θ.symm_apply_apply x
        rw [hid, pushforwardMultiset_id]
      rwa [hcomp f₁, hcomp f₂] at hback
    · intro h
      have hfw := isMultisetIndistinguishable_pushforwardMultiset_hypercube h θL.toLinearMap
      rwa [hcoe] at hfw
  have hdist_iff : ∀ j : ℕ,
      IsMultisetDistinguishable (Hypercube m) j
          (pushforwardMultiset θ f₁) (pushforwardMultiset θ f₂) ↔
        IsMultisetDistinguishable (Hypercube m) j f₁ f₂ :=
    fun j ↦ by simp only [isMultisetDistinguishable_iff, hind]
  simp only [multisetDistinguishingNumber_def, hdist_iff]

end StandardPosition

/-- For `k ≥ 3`, if `f₁, f₂ : Hypercube (k - 1) → ℕ` have distinguishing number `k`, then there
exists a bijective group homomorphism `θ : Hypercube (k - 1) ≃+ Hypercube (k - 1)` such that
`θ f₁` and `θ f₂` have distinguishing number `k` and are in standard position. -/
theorem exists_addEquiv_isInStandardPosition {k : ℕ} (hk : 3 ≤ k)
    {f₁ f₂ : Hypercube (k - 1) → ℕ}
    (hdist : multisetDistinguishingNumber (Hypercube (k - 1)) f₁ f₂ = (k : ℕ∞)) :
    ∃ θ : Hypercube (k - 1) ≃+ Hypercube (k - 1),
      multisetDistinguishingNumber (Hypercube (k - 1))
          (pushforwardMultiset θ f₁) (pushforwardMultiset θ f₂) = (k : ℕ∞) ∧
        IsInStandardPosition (pushforwardMultiset θ f₁) (pushforwardMultiset θ f₂) := by
  obtain ⟨⟨x, hsum, hne⟩, hlt⟩ :=
    (multisetDistinguishingNumber_eq_coe_iff_prod_multisetFourier f₁ f₂).mp hdist
  have hsucc : (k - 1) + 1 = k := by omega
  let eFin : Fin ((k - 1) + 1) ≃ Fin k := finCongr hsucc
  let y : Fin ((k - 1) + 1) → Hypercube (k - 1) := fun j ↦ x (eFin j)
  have hsum_y : ∑ j : Fin ((k - 1) + 1), y j = 0 :=
    (Fintype.sum_equiv eFin _ _ fun _ ↦ rfl).trans hsum
  have hne_y :
      (∏ j : Fin ((k - 1) + 1), multisetFourier f₁ (y j)) ≠
        ∏ j : Fin ((k - 1) + 1), multisetFourier f₂ (y j) := by
    have h1 : (∏ j : Fin ((k - 1) + 1), multisetFourier f₁ (y j)) =
        ∏ j : Fin k, multisetFourier f₁ (x j) := Fintype.prod_equiv eFin _ _ fun _ ↦ rfl
    have h2 : (∏ j : Fin ((k - 1) + 1), multisetFourier f₂ (y j)) =
        ∏ j : Fin k, multisetFourier f₂ (x j) := Fintype.prod_equiv eFin _ _ fun _ ↦ rfl
    rwa [h1, h2]
  let ψ : Hypercube (k - 1) →ₗ[ZMod 2] Hypercube (k - 1) :=
    { toFun := fun z ↦ ∑ i : Fin (k - 1), z i • y i.castSucc
      map_add' := fun z₁ z₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, add_smul]
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hψ_single : ∀ i : Fin (k - 1), ψ (Pi.single i (1 : ZMod 2)) = y i.castSucc := by
    intro i
    change (∑ r : Fin (k - 1),
      (Pi.single i (1 : ZMod 2) : Hypercube (k - 1)) r • y r.castSucc) = y i.castSucc
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri; rw [Pi.single_eq_of_ne hri, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hψ_allOnes : ψ (allOnes (k - 1)) = y (Fin.last (k - 1)) := by
    change (∑ i : Fin (k - 1), allOnes (k - 1) i • y i.castSucc) = y (Fin.last (k - 1))
    simp only [allOnes_apply, one_smul]
    rw [Fin.sum_univ_castSucc] at hsum_y
    have hneg := eq_neg_of_add_eq_zero_left hsum_y
    rwa [zmod2_neg_eq_self] at hneg
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz; by_contra hz0
    have hex : ∃ i : Fin (k - 1), z i = 1 := by
      have hex0 : ∃ i : Fin (k - 1), z i ≠ 0 := by
        by_contra hall; push Not at hall; exact hz0 (funext hall)
      rcases hex0 with ⟨i, hi⟩
      exact ⟨i, (zmod2_eq_zero_or_one (z i)).resolve_left hi⟩
    let I : Finset (Fin (k - 1)) := Finset.univ.filter (fun i ↦ z i = 1)
    let S : Finset (Fin ((k - 1) + 1)) :=
      I.map ⟨Fin.castSucc, Fin.castSucc_injective (k - 1)⟩
    have hS_pos : 1 ≤ S.card := by
      rcases hex with ⟨i, hi⟩
      exact Finset.card_pos.mpr
        ⟨i.castSucc, Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩⟩
    have hlast_not : Fin.last (k - 1) ∉ S := by
      intro hmem; rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    have hS_lt : S.card < k := by
      have hlt' := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun hEq ↦ hlast_not (hEq ▸ Finset.mem_univ _)⟩)
      simp only [Finset.card_univ, Fintype.card_fin] at hlt'; omega
    have hcompl_lt : Sᶜ.card < k := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hsumS : ∑ j ∈ S, y j = 0 := by
      calc
        (∑ j ∈ S, y j) = ∑ i ∈ I, y i.castSucc := Finset.sum_map _ _ _
        _ = ∑ i : Fin (k - 1), z i • y i.castSucc := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rcases zmod2_eq_zero_or_one (z i) with h0 | h1
              · simp [h0]
              · simp [h1]
        _ = ψ z := rfl
        _ = 0 := hz
    have hsumC : ∑ j ∈ Sᶜ, y j = 0 := by
      have hadd := Finset.sum_add_sum_compl S y
      rwa [hsumS, zero_add, hsum_y] at hadd
    apply hne_y
    rw [← Finset.prod_mul_prod_compl S (fun j ↦ multisetFourier f₁ (y j)),
      ← Finset.prod_mul_prod_compl S (fun j ↦ multisetFourier f₂ (y j)),
      prod_multisetFourier_finset_eq_of_lt hlt S y hS_lt hsumS,
      prod_multisetFourier_finset_eq_of_lt hlt Sᶜ y hcompl_lt hsumC]
  let ePsi : Hypercube (k - 1) ≃ₗ[ZMod 2] Hypercube (k - 1) :=
    LinearEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
  let θL : Hypercube (k - 1) ≃ₗ[ZMod 2] Hypercube (k - 1) := dualEquiv ePsi
  let θ : Hypercube (k - 1) ≃+ Hypercube (k - 1) := θL.toAddEquiv
  have hdual : dualMap θL.toLinearMap = ψ := by rw [dualEquiv_toLinearMap, dualMap_dualMap]; rfl
  refine ⟨θ, ?_, ?_⟩
  · rw [multisetDistinguishingNumber_pushforwardMultiset_addEquiv, hdist]
  · rw [isInStandardPosition_def]
    have hprod_θ : ∀ φ : Hypercube (k - 1) → ℕ,
        (∏ i : Fin (k - 1), multisetFourier (pushforwardMultiset θ φ) (Pi.single i (1 : ZMod 2))) *
            multisetFourier (pushforwardMultiset θ φ) (allOnes (k - 1)) =
          ∏ j : Fin ((k - 1) + 1), multisetFourier φ (y j) := by
      intro φ
      have hcoe : (θ : Hypercube (k - 1) → Hypercube (k - 1)) = θL.toLinearMap := rfl
      rw [hcoe]
      simp_rw [multisetFourier_pushforwardMultiset, hdual, hψ_single, hψ_allOnes]
      rw [Fin.prod_univ_castSucc]
    rw [hprod_θ f₁, hprod_θ f₂]
    exact hne_y

/-- `ZMod 2`-linear equivalence version of `exists_addEquiv_isInStandardPosition`. -/
theorem exists_linearEquiv_isInStandardPosition {k : ℕ} (hk : 3 ≤ k)
    {f₁ f₂ : Hypercube (k - 1) → ℕ}
    (hdist : multisetDistinguishingNumber (Hypercube (k - 1)) f₁ f₂ = (k : ℕ∞)) :
    ∃ θ : Hypercube (k - 1) ≃ₗ[ZMod 2] Hypercube (k - 1),
      multisetDistinguishingNumber (Hypercube (k - 1))
          (pushforwardMultiset θ f₁) (pushforwardMultiset θ f₂) = (k : ℕ∞) ∧
        IsInStandardPosition (pushforwardMultiset θ f₁) (pushforwardMultiset θ f₂) := by
  obtain ⟨θ, hdistθ, hstdθ⟩ := exists_addEquiv_isInStandardPosition hk hdist
  have hcoe : (addEquivEquivLinearEquiv θ : Hypercube (k - 1) → Hypercube (k - 1)) = θ :=
    funext fun x ↦ addEquivEquivLinearEquiv_apply θ x
  exact ⟨addEquivEquivLinearEquiv θ, by rwa [hcoe], by rwa [hcoe]⟩

/-! ### Structure theorem for multisets in standard position -/

/-- Expanding `fourierTransform F y` when `F : Hypercube m → ℤ` (`2 ≤ m`) vanishes outside
`{0, e_i, h}`. -/
private lemma fourierTransform_eq_of_support_subset {m : ℕ} (hm : 2 ≤ m)
    {F : Hypercube m → ℤ}
    (hsupp : ∀ x : Hypercube m, x ≠ 0 → (∀ i : Fin m, x ≠ Pi.single i (1 : ZMod 2)) →
      x ≠ allOnes m → F x = 0) (y : Hypercube m) :
    fourierTransform F y =
      F 0 + (∑ i : Fin m, F (Pi.single i (1 : ZMod 2)) *
        hypercubePair y (Pi.single i (1 : ZMod 2))) +
        F (allOnes m) * hypercubePair y (allOnes m) := by
  classical
  let E : Finset (Hypercube m) := Finset.univ.image (fun i : Fin m ↦ Pi.single i (1 : ZMod 2))
  let S : Finset (Hypercube m) := insert 0 (insert (allOnes m) E)
  rw [fourierTransform_apply]
  have hsub : (∑ x : Hypercube m, F x * hypercubePair y x) =
      ∑ x ∈ S, F x * hypercubePair y x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ hxS (by simp [S, h])
    have hxh : x ≠ allOnes m := fun h ↦ hxS (by simp [S, h])
    have hxe : ∀ i : Fin m, x ≠ Pi.single i (1 : ZMod 2) := fun i hi ↦
      hxS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)))
    rw [hsupp x hx0 hxe hxh, zero_mul]
  have h0_not : (0 : Hypercube m) ∉ insert (allOnes m) E := by
    intro hmem; rcases Finset.mem_insert.mp hmem with h0h | h0E
    · exact (allOnes_ne_zero (by omega)).symm h0h
    · rcases Finset.mem_image.mp h0E with ⟨i, _, hi⟩; exact single_ne_zero i hi
  have hh_not : allOnes m ∉ E := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩; exact single_ne_allOnes hm i hi
  rw [hsub, Finset.sum_insert h0_not, Finset.sum_insert hh_not, hypercubePair_zero_right, mul_one,
    Finset.sum_image fun i _ j _ hij ↦ single_injective hij]
  ring

/-- Helper for `exists_translateMultiset_eq_standardMultiset`: if `f₁, f₂` have distinguishing
number `k ≥ 3` and are in standard position, both `multisetFourier f₁` and `multisetFourier f₂`
vanish outside `{0, e_i, h}`. -/
private lemma multisetFourier_eq_zero_of_isInStandardPosition {k : ℕ} (hk : 3 ≤ k)
    {f₁ f₂ : Hypercube (k - 1) → ℕ}
    (hlt : ∀ i < k, ∀ x : Fin i → Hypercube (k - 1), ∑ j : Fin i, x j = 0 →
      (∏ j : Fin i, multisetFourier f₁ (x j)) = ∏ j : Fin i, multisetFourier f₂ (x j))
    (hsq : ∀ z : Hypercube (k - 1), (multisetFourier f₁ z) ^ 2 = (multisetFourier f₂ z) ^ 2)
    (hstd : IsInStandardPosition f₁ f₂)
    {x : Hypercube (k - 1)} (hx0 : x ≠ 0)
    (hxe : ∀ i : Fin (k - 1), x ≠ Pi.single i (1 : ZMod 2)) (hxh : x ≠ allOnes (k - 1)) :
    multisetFourier f₁ x = 0 ∧ multisetFourier f₂ x = 0 := by
  let I : Finset (Fin (k - 1)) := Finset.univ.filter (fun i ↦ x i = 1)
  have hsumI : ∑ i ∈ I, Pi.single i (1 : ZMod 2) = x := by
    funext j; rw [Finset.sum_apply]
    by_cases hj : x j = 1
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hij; simp [Ne.symm hij]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim
    · rw [(zmod2_eq_zero_or_one (x j)).resolve_right hj]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [Ne.symm (show i ≠ j from fun hij ↦ hj (hij ▸ (Finset.mem_filter.mp hi).2))]
  have hsumIc : ∑ i ∈ Iᶜ, Pi.single i (1 : ZMod 2) = allOnes (k - 1) + x := by
    have htot : (∑ i ∈ I, Pi.single i (1 : ZMod 2)) + ∑ i ∈ Iᶜ, Pi.single i (1 : ZMod 2) =
        allOnes (k - 1) := by rw [Finset.sum_add_sum_compl, sum_single_eq_allOnes]
    rw [hsumI] at htot
    calc
      (∑ i ∈ Iᶜ, Pi.single i (1 : ZMod 2))
          = x + (x + ∑ i ∈ Iᶜ, Pi.single i (1 : ZMod 2)) := by
            rw [← add_assoc, zmod2_add_self, zero_add]
      _ = allOnes (k - 1) + x := by rw [htot, add_comm]
  have hI_ge2 : 2 ≤ I.card := by
    by_contra hlt2
    rcases (by omega : I.card = 0 ∨ I.card = 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsumI; exact hx0 hsumI.symm
    · rcases Finset.card_eq_one.mp h1 with ⟨i₀, hi₀⟩
      rw [hi₀, Finset.sum_singleton] at hsumI; exact hxe i₀ hsumI.symm
  have hI_le : I.card ≤ k - 2 := by
    have hex : ∃ i : Fin (k - 1), x i ≠ 1 := by
      by_contra hall; push Not at hall; exact hxh (funext hall)
    rcases hex with ⟨i, hi⟩
    have hnot : i ∉ I := fun hmem ↦ hi (Finset.mem_filter.mp hmem).2
    have hlt' := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ I, fun hEq ↦ hnot (hEq.symm ▸ Finset.mem_univ i)⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hlt'; omega
  let A₁ : Finset (Option (Fin (k - 1))) :=
    insert none (I.map ⟨some, Option.some_injective _⟩)
  let y₁ : Option (Fin (k - 1)) → Hypercube (k - 1)
    | none => x
    | some i => Pi.single i (1 : ZMod 2)
  have hnone₁ : (none : Option (Fin (k - 1))) ∉ I.map ⟨some, Option.some_injective _⟩ := by simp
  have hcard₁ : A₁.card < k := by
    rw [Finset.card_insert_of_notMem hnone₁, Finset.card_map]; omega
  have hsum₁ : ∑ o ∈ A₁, y₁ o = 0 := by
    rw [Finset.sum_insert hnone₁, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk, y₁]
    rw [hsumI, zmod2_add_self]
  have heq1 := prod_multisetFourier_finset_eq_of_lt hlt A₁ y₁ hcard₁ hsum₁
  simp only [A₁, Finset.prod_insert hnone₁, Finset.prod_map, Function.Embedding.coeFn_mk, y₁]
    at heq1
  let A₂ : Finset (Option (Option (Fin (k - 1)))) :=
    insert none (insert (some none)
      (Iᶜ.map ⟨fun i ↦ some (some i),
        (Option.some_injective _).comp (Option.some_injective _)⟩))
  let y₂ : Option (Option (Fin (k - 1))) → Hypercube (k - 1)
    | none => x
    | some none => allOnes (k - 1)
    | some (some i) => Pi.single i (1 : ZMod 2)
  have hn₂a : (none : Option (Option (Fin (k - 1)))) ∉
      insert (some none) (Iᶜ.map ⟨fun i ↦ some (some i),
        (Option.some_injective _).comp (Option.some_injective _)⟩) := by simp
  have hn₂b : (some none : Option (Option (Fin (k - 1)))) ∉
      Iᶜ.map ⟨fun i ↦ some (some i),
        (Option.some_injective _).comp (Option.some_injective _)⟩ := by simp
  have hcard₂ : A₂.card < k := by
    rw [Finset.card_insert_of_notMem hn₂a, Finset.card_insert_of_notMem hn₂b, Finset.card_map,
      Finset.card_compl, Fintype.card_fin]
    omega
  have hsum₂ : ∑ o ∈ A₂, y₂ o = 0 := by
    rw [Finset.sum_insert hn₂a, Finset.sum_insert hn₂b, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk, y₂]
    rw [hsumIc]
    calc
      x + (allOnes (k - 1) + (allOnes (k - 1) + x))
          = (allOnes (k - 1) + x) + (allOnes (k - 1) + x) := by abel
      _ = 0 := zmod2_add_self _
  have heq2 := prod_multisetFourier_finset_eq_of_lt hlt A₂ y₂ hcard₂ hsum₂
  simp only [A₂, Finset.prod_insert hn₂a, Finset.prod_insert hn₂b, Finset.prod_map,
    Function.Embedding.coeFn_mk, y₂] at heq2
  have hmul :
      ((∏ i : Fin (k - 1), multisetFourier f₁ (Pi.single i (1 : ZMod 2))) *
          multisetFourier f₁ (allOnes (k - 1))) * (multisetFourier f₁ x) ^ 2 =
        ((∏ i : Fin (k - 1), multisetFourier f₂ (Pi.single i (1 : ZMod 2))) *
          multisetFourier f₂ (allOnes (k - 1))) * (multisetFourier f₂ x) ^ 2 := by
    have h12 := congrArg₂ (· * ·) heq1 heq2
    have hc1 := Finset.prod_mul_prod_compl I (fun i ↦ multisetFourier f₁ (Pi.single i (1 : ZMod 2)))
    have hc2 := Finset.prod_mul_prod_compl I (fun i ↦ multisetFourier f₂ (Pi.single i (1 : ZMod 2)))
    calc
      ((∏ i : Fin (k - 1), multisetFourier f₁ (Pi.single i (1 : ZMod 2))) *
          multisetFourier f₁ (allOnes (k - 1))) * (multisetFourier f₁ x) ^ 2
          = (multisetFourier f₁ x * ∏ i ∈ I, multisetFourier f₁ (Pi.single i (1 : ZMod 2))) *
              (multisetFourier f₁ x * (multisetFourier f₁ (allOnes (k - 1)) *
                ∏ i ∈ Iᶜ, multisetFourier f₁ (Pi.single i (1 : ZMod 2)))) := by
            rw [← hc1]; ring
      _ = (multisetFourier f₂ x * ∏ i ∈ I, multisetFourier f₂ (Pi.single i (1 : ZMod 2))) *
              (multisetFourier f₂ x * (multisetFourier f₂ (allOnes (k - 1)) *
                ∏ i ∈ Iᶜ, multisetFourier f₂ (Pi.single i (1 : ZMod 2)))) := h12
      _ = ((∏ i : Fin (k - 1), multisetFourier f₂ (Pi.single i (1 : ZMod 2))) *
          multisetFourier f₂ (allOnes (k - 1))) * (multisetFourier f₂ x) ^ 2 := by
            rw [← hc2]; ring
  rw [← hsq x] at hmul
  have hdiff :
      (((∏ i : Fin (k - 1), multisetFourier f₁ (Pi.single i (1 : ZMod 2))) *
          multisetFourier f₁ (allOnes (k - 1))) -
        ((∏ i : Fin (k - 1), multisetFourier f₂ (Pi.single i (1 : ZMod 2))) *
          multisetFourier f₂ (allOnes (k - 1)))) * (multisetFourier f₁ x) ^ 2 = 0 := by linarith
  have hsq0 : (multisetFourier f₁ x) ^ 2 = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hstd)
  exact ⟨sq_eq_zero_iff.mp hsq0, sq_eq_zero_iff.mp ((hsq x).symm.trans hsq0)⟩

/-- For `k ≥ 3`, if `f₁, f₂ : Hypercube (k - 1) → ℕ` have distinguishing number `k` and are in
standard position, then there exist distinct `a, b : ℕ`, positive weights `w : Fin (k - 1) → ℕ`,
and translates `x₁, x₂ : Hypercube (k - 1)` such that
`translateMultiset x₁ f₁ = standardMultiset a b w` and
`translateMultiset x₂ f₂ = standardMultiset b a w`. -/
theorem exists_translateMultiset_eq_standardMultiset {k : ℕ} (hk : 3 ≤ k)
    {f₁ f₂ : Hypercube (k - 1) → ℕ}
    (hdist : multisetDistinguishingNumber (Hypercube (k - 1)) f₁ f₂ = (k : ℕ∞))
    (hstd : IsInStandardPosition f₁ f₂) :
    ∃ (a b : ℕ) (w : Fin (k - 1) → ℕ) (x₁ x₂ : Hypercube (k - 1)),
      a ≠ b ∧ (∀ i, 0 < w i) ∧
      translateMultiset x₁ f₁ = standardMultiset a b w ∧
      translateMultiset x₂ f₂ = standardMultiset b a w := by
  have hm : 2 ≤ k - 1 := by omega
  obtain ⟨_, hlt⟩ :=
    (multisetDistinguishingNumber_eq_coe_iff_prod_multisetFourier f₁ f₂).mp hdist
  have hf0 : multisetFourier f₁ 0 = multisetFourier f₂ 0 := by
    simpa using hlt 1 (by omega) (fun _ ↦ 0) (by simp)
  have hsq : ∀ z : Hypercube (k - 1),
      (multisetFourier f₁ z) ^ 2 = (multisetFourier f₂ z) ^ 2 := by
    intro z
    have h2 := hlt 2 (by omega) (fun _ ↦ z) (by rw [Fin.sum_univ_two, zmod2_add_self])
    simpa [Fin.prod_univ_two, sq] using h2
  have hvanish : ∀ x : Hypercube (k - 1),
      x ≠ 0 → (∀ i : Fin (k - 1), x ≠ Pi.single i (1 : ZMod 2)) → x ≠ allOnes (k - 1) →
      multisetFourier f₁ x = 0 ∧ multisetFourier f₂ x = 0 :=
    fun _ hx0 hxe hxh ↦ multisetFourier_eq_zero_of_isInStandardPosition hk hlt hsq hstd hx0 hxe hxh
  have hsingle_ne : ∀ i : Fin (k - 1),
      multisetFourier f₁ (Pi.single i (1 : ZMod 2)) ≠ 0 ∧
        multisetFourier f₂ (Pi.single i (1 : ZMod 2)) ≠ 0 := by
    intro i
    have h1 : multisetFourier f₁ (Pi.single i (1 : ZMod 2)) ≠ 0 := by
      intro hz1
      have hz2 : multisetFourier f₂ (Pi.single i (1 : ZMod 2)) = 0 := by
        have hs := hsq (Pi.single i (1 : ZMod 2)); rw [hz1, zero_pow (by decide)] at hs
        exact sq_eq_zero_iff.mp hs.symm
      apply hstd
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz1, zero_mul,
        Finset.prod_eq_zero (Finset.mem_univ i) hz2, zero_mul]
    have h2 : multisetFourier f₂ (Pi.single i (1 : ZMod 2)) ≠ 0 := by
      intro hz2
      have hs := hsq (Pi.single i (1 : ZMod 2)); rw [hz2, zero_pow (by decide)] at hs
      exact h1 (sq_eq_zero_iff.mp hs)
    exact ⟨h1, h2⟩
  let x₁ : Hypercube (k - 1) := fun i ↦
    if 0 < multisetFourier f₁ (Pi.single i (1 : ZMod 2)) then 1 else 0
  let x₂ : Hypercube (k - 1) := fun i ↦
    if 0 < multisetFourier f₂ (Pi.single i (1 : ZMod 2)) then 1 else 0
  let g₁ : Hypercube (k - 1) → ℕ := translateMultiset x₁ f₁
  let g₂ : Hypercube (k - 1) → ℕ := translateMultiset x₂ f₂
  have hg_std : IsInStandardPosition g₁ g₂ := by
    dsimp only [g₁, g₂]
    rwa [isInStandardPosition_translateMultiset_left, isInStandardPosition_translateMultiset_right]
  have hg_sq : ∀ z : Hypercube (k - 1),
      (multisetFourier g₁ z) ^ 2 = (multisetFourier g₂ z) ^ 2 := by
    intro z; dsimp only [g₁, g₂]
    rw [multisetFourier_translateMultiset, multisetFourier_translateMultiset, mul_pow, mul_pow]
    have hp1 : (hypercubePair z x₁) ^ 2 = 1 := by rw [sq, hypercubePair_mul_self]
    have hp2 : (hypercubePair z x₂) ^ 2 = 1 := by rw [sq, hypercubePair_mul_self]
    rw [hp1, hp2, mul_one, mul_one, hsq z]
  have hg_zero : multisetFourier g₁ 0 = multisetFourier g₂ 0 := by
    dsimp only [g₁, g₂]
    rw [multisetFourier_translateMultiset, multisetFourier_translateMultiset,
      hypercubePair_zero_left, hypercubePair_zero_left, mul_one, mul_one, hf0]
  have hg_single_neg : ∀ i : Fin (k - 1),
      multisetFourier g₁ (Pi.single i (1 : ZMod 2)) < 0 ∧
        multisetFourier g₂ (Pi.single i (1 : ZMod 2)) < 0 := by
    intro i
    have hne1 := (hsingle_ne i).1; have hne2 := (hsingle_ne i).2
    constructor
    · dsimp only [g₁]; rw [multisetFourier_translateMultiset, hypercubePair_single_left]
      by_cases hpos : 0 < multisetFourier f₁ (Pi.single i (1 : ZMod 2))
      · have hx1 : x₁ i ≠ 0 := by dsimp only [x₁]; rw [ite_eq_left hpos]; decide
        rw [ite_eq_right hx1]; omega
      · have hx1 : x₁ i = 0 := by dsimp only [x₁]; rw [ite_eq_right hpos]
        rw [ite_eq_left hx1]; omega
    · dsimp only [g₂]; rw [multisetFourier_translateMultiset, hypercubePair_single_left]
      by_cases hpos : 0 < multisetFourier f₂ (Pi.single i (1 : ZMod 2))
      · have hx2 : x₂ i ≠ 0 := by dsimp only [x₂]; rw [ite_eq_left hpos]; decide
        rw [ite_eq_right hx2]; omega
      · have hx2 : x₂ i = 0 := by dsimp only [x₂]; rw [ite_eq_right hpos]
        rw [ite_eq_left hx2]; omega
  have hg_single_eq : ∀ i : Fin (k - 1),
      multisetFourier g₁ (Pi.single i (1 : ZMod 2)) =
        multisetFourier g₂ (Pi.single i (1 : ZMod 2)) := by
    intro i
    have h1 := (hg_single_neg i).1; have h2 := (hg_single_neg i).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hg_sq (Pi.single i (1 : ZMod 2))) with h | h
    · exact h
    · omega
  have hg_allOnes_neg :
      multisetFourier g₂ (allOnes (k - 1)) = -multisetFourier g₁ (allOnes (k - 1)) ∧
        multisetFourier g₁ (allOnes (k - 1)) ≠ 0 := by
    have hne_h : multisetFourier g₁ (allOnes (k - 1)) ≠ multisetFourier g₂ (allOnes (k - 1)) := by
      intro heq_h; apply hg_std
      rw [Finset.prod_congr rfl fun i _ ↦ hg_single_eq i, heq_h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hg_sq (allOnes (k - 1))) with heq | hneg
    · exact absurd heq hne_h
    · omega
  have hg_vanish : ∀ x : Hypercube (k - 1),
      x ≠ 0 → (∀ i : Fin (k - 1), x ≠ Pi.single i (1 : ZMod 2)) → x ≠ allOnes (k - 1) →
      multisetFourier g₁ x = 0 ∧ multisetFourier g₂ x = 0 := by
    intro x hx0 hxe hxh; obtain ⟨h1, h2⟩ := hvanish x hx0 hxe hxh
    dsimp only [g₁, g₂]
    rw [multisetFourier_translateMultiset, multisetFourier_translateMultiset, h1, h2]; simp
  have hg1_zero_inv : (2 : ℤ) ^ (k - 1) * (g₁ 0 : ℤ) =
      multisetFourier g₁ 0 +
        (∑ i : Fin (k - 1), multisetFourier g₁ (Pi.single i (1 : ZMod 2))) +
        multisetFourier g₁ (allOnes (k - 1)) := by
    have hinv := fourierTransform_multisetFourier g₁ 0
    rw [fourierTransform_eq_of_support_subset hm (fun x hx0 hxe hxh ↦ (hg_vanish x hx0 hxe hxh).1)]
      at hinv
    simpa using hinv.symm
  have hg2_zero_inv : (2 : ℤ) ^ (k - 1) * (g₂ 0 : ℤ) =
      multisetFourier g₁ 0 +
        (∑ i : Fin (k - 1), multisetFourier g₁ (Pi.single i (1 : ZMod 2))) -
        multisetFourier g₁ (allOnes (k - 1)) := by
    have hinv := fourierTransform_multisetFourier g₂ 0
    rw [fourierTransform_eq_of_support_subset hm (fun x hx0 hxe hxh ↦ (hg_vanish x hx0 hxe hxh).2)]
      at hinv
    simp only [hypercubePair_zero_left, mul_one] at hinv
    rw [← hg_zero, Finset.sum_congr rfl fun i _ ↦ (hg_single_eq i).symm, hg_allOnes_neg.1] at hinv
    linarith
  have hg1_single_inv : ∀ i : Fin (k - 1),
      (2 : ℤ) ^ (k - 1) * (g₁ (Pi.single i (1 : ZMod 2)) : ℤ) =
        (2 : ℤ) ^ (k - 1) * (g₂ 0 : ℤ) -
          2 * multisetFourier g₁ (Pi.single i (1 : ZMod 2)) := by
    intro i
    have hinv := fourierTransform_multisetFourier g₁ (Pi.single i (1 : ZMod 2))
    rw [fourierTransform_eq_of_support_subset hm (fun x hx0 hxe hxh ↦ (hg_vanish x hx0 hxe hxh).1)]
      at hinv
    have hpair_h : hypercubePair (Pi.single i (1 : ZMod 2)) (allOnes (k - 1)) = -1 := by
      rw [hypercubePair_single_left]; simp
    have hsum_e :
        (∑ j : Fin (k - 1),
          multisetFourier g₁ (Pi.single j (1 : ZMod 2)) *
            hypercubePair (Pi.single i (1 : ZMod 2)) (Pi.single j (1 : ZMod 2))) =
          (∑ j : Fin (k - 1), multisetFourier g₁ (Pi.single j (1 : ZMod 2))) -
            2 * multisetFourier g₁ (Pi.single i (1 : ZMod 2)) := by
      have hterm : ∀ j : Fin (k - 1),
          multisetFourier g₁ (Pi.single j (1 : ZMod 2)) *
              hypercubePair (Pi.single i (1 : ZMod 2)) (Pi.single j (1 : ZMod 2)) =
            multisetFourier g₁ (Pi.single j (1 : ZMod 2)) -
              if j = i then 2 * multisetFourier g₁ (Pi.single j (1 : ZMod 2)) else 0 := by
        intro j; rw [hypercubePair_single_left]
        by_cases hji : j = i
        · subst hji; simp; ring
        · rw [ite_eq_right hji, sub_zero, Pi.single_eq_of_ne (Ne.symm hji), ite_eq_left rfl,
            mul_one]
      simp_rw [hterm]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
    rw [hpair_h, hsum_e] at hinv; linarith
  let a : ℕ := g₁ 0
  let b : ℕ := g₂ 0
  let w : Fin (k - 1) → ℕ := fun i ↦ g₁ (Pi.single i (1 : ZMod 2)) - b
  have hpow_split : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
  have hg1_h : multisetFourier g₁ (allOnes (k - 1)) =
      (2 : ℤ) ^ (k - 2) * ((a : ℤ) - (b : ℤ)) := by
    have hsub : (2 : ℤ) ^ (k - 1) * ((a : ℤ) - (b : ℤ)) =
        2 * multisetFourier g₁ (allOnes (k - 1)) := by dsimp only [a, b]; linarith
    rw [hpow_split] at hsub; linarith
  have hab : a ≠ b :=
    fun heq ↦ hg_allOnes_neg.2 (by rw [heq, sub_self, mul_zero] at hg1_h; exact hg1_h)
  have hb_lt : ∀ i : Fin (k - 1), b < g₁ (Pi.single i (1 : ZMod 2)) := by
    intro i
    have hsi := hg1_single_inv i; have hneg := (hg_single_neg i).1
    have hprod_pos :
        (0 : ℤ) < (2 : ℤ) ^ (k - 1) * ((g₁ (Pi.single i (1 : ZMod 2)) : ℤ) - (b : ℤ)) := by
      dsimp only [b]; linarith
    have := pos_of_mul_pos_right hprod_pos hpow_pos.le
    omega
  have hw_pos : ∀ i : Fin (k - 1), 0 < w i := fun i ↦ by have := hb_lt i; dsimp only [w]; omega
  have hg1_e : ∀ i : Fin (k - 1),
      multisetFourier g₁ (Pi.single i (1 : ZMod 2)) = -((2 : ℤ) ^ (k - 2) * (w i : ℤ)) := by
    intro i
    have hsi := hg1_single_inv i
    have hw_cast : (w i : ℤ) = (g₁ (Pi.single i (1 : ZMod 2)) : ℤ) - (b : ℤ) := by
      dsimp only [w]; have := (hb_lt i).le; omega
    have hmul : (2 : ℤ) ^ (k - 1) * (w i : ℤ) =
        -2 * multisetFourier g₁ (Pi.single i (1 : ZMod 2)) := by
      rw [hw_cast]; dsimp only [b]; linarith
    rw [hpow_split] at hmul; linarith
  have hg1_0 : multisetFourier g₁ 0 =
      (2 : ℤ) ^ (k - 2) * ((a : ℤ) + (b : ℤ) + ∑ i : Fin (k - 1), (w i : ℤ)) := by
    have hsum_e : (∑ i : Fin (k - 1), multisetFourier g₁ (Pi.single i (1 : ZMod 2))) =
        -((2 : ℤ) ^ (k - 2) * ∑ i : Fin (k - 1), (w i : ℤ)) := by
      simp_rw [hg1_e, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hadd : (2 : ℤ) ^ (k - 1) * ((a : ℤ) + (b : ℤ)) =
        2 * multisetFourier g₁ 0 +
          2 * (∑ i : Fin (k - 1), multisetFourier g₁ (Pi.single i (1 : ZMod 2))) := by
      dsimp only [a, b]; linarith
    rw [hsum_e, hpow_split] at hadd; linarith
  have hsub_m : (k - 1) - 1 = k - 2 := by omega
  have hg1_eq : g₁ = standardMultiset a b w := by
    apply multisetFourier_injective; funext x
    by_cases hx0 : x = 0
    · subst hx0; rw [hg1_0, multisetFourier_standardMultiset_zero (by omega), hsub_m]
    · by_cases hxe : ∃ i : Fin (k - 1), x = Pi.single i (1 : ZMod 2)
      · rcases hxe with ⟨i, rfl⟩
        rw [hg1_e i, multisetFourier_standardMultiset_single hm, hsub_m]
      · by_cases hxh : x = allOnes (k - 1)
        · subst hxh; rw [hg1_h, multisetFourier_standardMultiset_allOnes hm, hsub_m]
        · push Not at hxe
          rw [(hg_vanish x hx0 hxe hxh).1,
            multisetFourier_standardMultiset_of_other hm a b w hx0 hxe hxh]
  have hg2_eq : g₂ = standardMultiset b a w := by
    apply multisetFourier_injective; funext x
    by_cases hx0 : x = 0
    · subst hx0
      rw [← hg_zero, hg1_0, multisetFourier_standardMultiset_zero (by omega), hsub_m]; ring
    · by_cases hxe : ∃ i : Fin (k - 1), x = Pi.single i (1 : ZMod 2)
      · rcases hxe with ⟨i, rfl⟩
        rw [← hg_single_eq i, hg1_e i, multisetFourier_standardMultiset_single hm, hsub_m]
      · by_cases hxh : x = allOnes (k - 1)
        · subst hxh
          rw [hg_allOnes_neg.1, hg1_h, multisetFourier_standardMultiset_allOnes hm, hsub_m]; ring
        · push Not at hxe
          rw [(hg_vanish x hx0 hxe hxh).2,
            multisetFourier_standardMultiset_of_other hm b a w hx0 hxe hxh]
  exact ⟨a, b, w, x₁, x₂, hab, hw_pos, hg1_eq, hg2_eq⟩

/-! ### High-multiplicity consequence (Theorem 14) -/

/-- For `k ≥ 2`, if two multisets `f, g : Hypercube (k - 1) → ℕ` have distinguishing number `k`,
then some element appears with multiplicity at least `k` in `f` or `g`. -/
theorem exists_ge_of_multisetDistinguishingNumber_eq {k : ℕ} (hk : 2 ≤ k)
    {f g : Hypercube (k - 1) → ℕ}
    (hdist : multisetDistinguishingNumber (Hypercube (k - 1)) f g = (k : ℕ∞)) :
    ∃ x : Hypercube (k - 1), k ≤ f x ∨ k ≤ g x := by
  by_cases hk2 : k = 2
  · subst hk2
    by_contra hnot; push Not at hnot
    have hf0 : f 0 ≤ 1 := by have := (hnot 0).1; omega
    have hf1 : f (allOnes 1) ≤ 1 := by have := (hnot (allOnes 1)).1; omega
    have hg0 : g 0 ≤ 1 := by have := (hnot 0).2; omega
    have hg1 : g (allOnes 1) ≤ 1 := by have := (hnot (allOnes 1)).2; omega
    obtain ⟨_, hlt⟩ :=
      (multisetDistinguishingNumber_eq_coe_iff_prod_multisetFourier f g).mp hdist
    have h0eq : multisetFourier f 0 = multisetFourier g 0 := by
      simpa using hlt 1 (by omega) (fun _ ↦ 0) (by simp)
    have huniv : (Finset.univ : Finset (Hypercube 1)) = {0, allOnes 1} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases zmod2_eq_zero_or_one (y 0) with h | h
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
    have hne01 : (0 : Hypercube 1) ≠ allOnes 1 := (allOnes_ne_zero le_rfl).symm
    have hsum_eq : f 0 + f (allOnes 1) = g 0 + g (allOnes 1) := by
      simp only [multisetFourier_eval_zero, huniv, Finset.sum_pair hne01] at h0eq
      exact_mod_cast h0eq
    have hcase : (f 0 = g 0 ∧ f (allOnes 1) = g (allOnes 1)) ∨
        (f 0 = g (allOnes 1) ∧ f (allOnes 1) = g 0) := by omega
    have hdk : IsMultisetDistinguishable (Hypercube 1) 2 f g :=
      (multisetDistinguishingNumber_le_coe_iff 2 f g).mp hdist.le
    have hmem_pair : ∀ y : Hypercube 1, y = 0 ∨ y = allOnes 1 := fun y ↦ by
      have hy : y ∈ ({0, allOnes 1} : Finset (Hypercube 1)) := huniv ▸ Finset.mem_univ y
      simpa using hy
    rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hfg : f = g := by funext y; rcases hmem_pair y with rfl | rfl <;> assumption
      subst hfg
      exact (isMultisetDistinguishable_iff 2 f f).mp hdk (isMultisetIndistinguishable_refl 2 f)
    · have hfg : f = translateMultiset (allOnes 1) g := by
        funext y; rw [translateMultiset_eq_add]
        rcases hmem_pair y with rfl | rfl
        · simpa using h0
        · simpa [zmod2_add_self] using h1
      rw [hfg] at hdk
      exact (isMultisetDistinguishable_iff 2 _ g).mp hdk
        ((isMultisetIndistinguishable_translateMultiset_left 2 (allOnes 1) g g).mpr
          (isMultisetIndistinguishable_refl 2 g))
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨θ, hdistθ, hstdθ⟩ := exists_addEquiv_isInStandardPosition hk3 hdist
    obtain ⟨a, b, w, x₁, x₂, hab, hw, hf₁, hf₂⟩ :=
      exists_translateMultiset_eq_standardMultiset hk3 hdistθ hstdθ
    have hsum_w : k - 1 ≤ ∑ i : Fin (k - 1), w i := by
      calc
        k - 1 = ∑ _i : Fin (k - 1), (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin (k - 1), w i := Finset.sum_le_sum fun i _ ↦ hw i
    have hbig :
        k ≤ standardMultiset a b w (allOnes (k - 1)) ∨
          k ≤ standardMultiset b a w (allOnes (k - 1)) := by
      rcases standardMultiset_allOnes_eq_or a b w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; omega)
    rcases hbig with h1 | h2
    · refine ⟨θ.symm (x₁ + allOnes (k - 1)), Or.inl ?_⟩
      have hval : standardMultiset a b w (allOnes (k - 1)) = f (θ.symm (x₁ + allOnes (k - 1))) := by
        rw [← hf₁, translateMultiset_eq_add]
        exact pushforwardMultiset_equiv θ.toEquiv f (x₁ + allOnes (k - 1))
      rwa [← hval]
    · refine ⟨θ.symm (x₂ + allOnes (k - 1)), Or.inr ?_⟩
      have hval : standardMultiset b a w (allOnes (k - 1)) = g (θ.symm (x₂ + allOnes (k - 1))) := by
        rw [← hf₂, translateMultiset_eq_add]
        exact pushforwardMultiset_equiv θ.toEquiv g (x₂ + allOnes (k - 1))
      rwa [← hval]

end Papers.arxiv_1607_05675

end
