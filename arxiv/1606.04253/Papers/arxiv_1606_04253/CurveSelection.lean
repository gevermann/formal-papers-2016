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

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite

/-!
# Rational Functions Regular at Zero, Base Extension, and Curve Selection

This module develops the valuation-theoretic and linear-algebraic infrastructure over the rational
function field `k(ε)` (`RatFunc k`) underlying the `ε → 0` degeneration theory of tensors and
algebras over an algebraically closed field `k`:

1. **Regularity and evaluation on `RatFunc k`**: `IsRegularAt t r`, `evalAt t r`, and their `t = 0`
   specializations `IsRegularAtZero` and `evalAtZero`, together with cofiniteness of poles, the
   local subalgebra `regularAtZeroSubring k` with evaluation homomorphism `evalAtZeroAlgHom k`,
   compatibility with `MvPolynomial.aeval`, and the `ε`-adic uniformizer factorization
   `exists_X_zpow_mul_unit`.
2. **Base extension and `ε → 0` limits**: `EpsSpace k V := RatFunc k ⊗[k] V`, the scalar-extension
   inclusion `toEps k : V →ₗ[k] EpsSpace k V`, vector limits `HasLimitAtZero` (`x = x₀ + O(ε)`),
   basis-coordinate characterizations, operator limits `IsOpLimitAtZero`, and invertibility of
   `id + O(ε)` operators (`exists_linearEquiv_of_isOpLimitAtZero_id`).
3. **Rational curve selection**: `exists_ratFunc_curve_of_mem_zariskiClosure`, showing that every
   point in the Zariski closure of the image of a polynomial map `k^M → k^N` over an algebraically
   closed field `k` is attained at `ε = 0` along a `RatFunc k`-valued curve.

## Main declarations

* `Papers.arxiv_1606_04253.IsRegularAt`, `Papers.arxiv_1606_04253.evalAt`: regularity and
  evaluation of `RatFunc k` at `t : k`.
* `Papers.arxiv_1606_04253.IsRegularAtZero`, `Papers.arxiv_1606_04253.evalAtZero`: regularity
  and evaluation at `ε = 0`.
* `Papers.arxiv_1606_04253.regularAtZeroSubring`, `Papers.arxiv_1606_04253.evalAtZeroAlgHom`:
  the `k`-subalgebra of rational functions regular at `0` and its evaluation homomorphism to `k`.
* `Papers.arxiv_1606_04253.exists_X_zpow_mul_unit`: factorization `r = X ^ m * u` of a nonzero
  rational function into an integer power of `X` times a unit of `regularAtZeroSubring k`.
* `Papers.arxiv_1606_04253.EpsSpace`, `Papers.arxiv_1606_04253.toEps`: base extension
  `V(ε) = k(ε) ⊗_k V` and canonical `k`-linear embedding `v ↦ 1 ⊗ₜ v`.
* `Papers.arxiv_1606_04253.HasLimitAtZero`: vector limit relation `x|_{ε = 0} = x₀`
  (`x = x₀ + O(ε)`).
* `Papers.arxiv_1606_04253.IsOpLimitAtZero`,
  `Papers.arxiv_1606_04253.exists_linearEquiv_of_isOpLimitAtZero_id`: operator limits and
  invertibility of `id + O(ε)` endomorphisms on finite-dimensional spaces.
* `Papers.arxiv_1606_04253.exists_ratFunc_curve_of_mem_zariskiClosure`: rational curve selection
  for Zariski closures of polynomial images over algebraically closed fields.

## Source correspondence

* §2.2 (base extension `V(ε) = V ⊗ k(ε)`, evaluation `|_{ε = 0}`, and `T + O(ε)`):
  `IsRegularAtZero`, `evalAtZero`, `regularAtZeroSubring`, `evalAtZeroAlgHom`, `EpsSpace`, `toEps`,
  `HasLimitAtZero`, `exists_ratFunc_curve_of_mem_zariskiClosure` (Lemma 2.2).
* §2.3 (Zariski-open specialization at `ε = t`): `IsRegularAt`, `evalAt`, `finite_not_isRegularAt`
  (Lemma 2.4).
* §3.1 (`id + O(ε)` transformations): `IsOpLimitAtZero`,
  `exists_linearEquiv_of_isOpLimitAtZero_id`.
* §4 (valuation order at `ε = 0`): `exists_X_zpow_mul_unit`.
-/

public section

namespace Papers.arxiv_1606_04253

/-! ### Section 1: Evaluation and regularity of `RatFunc k` -/

section RatFuncEval

variable {k : Type*} [Field k]

/-- A rational function `r : RatFunc k` is regular at `t : k` if its reduced monic denominator
does not vanish at `t`. -/
def IsRegularAt (t : k) (r : RatFunc k) : Prop := (RatFunc.denom r).eval t ≠ 0
theorem isRegularAt_def (t : k) (r : RatFunc k) :
    IsRegularAt t r = ((RatFunc.denom r).eval t ≠ 0) := by rfl
@[grind =] theorem isRegularAt_iff {t : k} {r : RatFunc k} :
    IsRegularAt t r ↔ (RatFunc.denom r).eval t ≠ 0 := by rfl

/-- Evaluation of a rational function `r : RatFunc k` at `t : k`, defined as the quotient of the
evaluations of its reduced numerator and denominator at `t`. -/
noncomputable def evalAt (t : k) (r : RatFunc k) : k :=
  (RatFunc.num r).eval t / (RatFunc.denom r).eval t
theorem evalAt_def (t : k) (r : RatFunc k) :
    evalAt t r = (RatFunc.num r).eval t / (RatFunc.denom r).eval t := by rfl

/-- A rational function `r : RatFunc k` is regular at `ε = 0`. -/
def IsRegularAtZero (r : RatFunc k) : Prop := IsRegularAt 0 r
theorem isRegularAtZero_def (r : RatFunc k) : IsRegularAtZero r = IsRegularAt 0 r := by rfl
theorem isRegularAtZero_iff {r : RatFunc k} : IsRegularAtZero r ↔ IsRegularAt 0 r := by rfl

/-- Evaluation of a rational function `r : RatFunc k` at `ε = 0`. -/
noncomputable def evalAtZero (r : RatFunc k) : k := evalAt 0 r
theorem evalAtZero_def (r : RatFunc k) : evalAtZero r = evalAt 0 r := by rfl

/-- If `r` is represented as `p / q` with `q.eval t ≠ 0`, then `r` is regular at `t` and
`evalAt t r = p.eval t / q.eval t`. -/
theorem isRegularAt_and_evalAt_of_eq_div {t : k} {r : RatFunc k} {p q : Polynomial k}
    (hq : q.eval t ≠ 0)
    (hr : r = algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q) :
    IsRegularAt t r ∧ evalAt t r = p.eval t / q.eval t := by
  have hq0 : q ≠ 0 := by rintro rfl; exact hq Polynomial.eval_zero
  obtain ⟨c, hc⟩ := hr ▸ RatFunc.denom_div_dvd p q
  have hd : (r.denom).eval t ≠ 0 := fun h0 ↦ hq (by rw [hc, Polynomial.eval_mul, h0, zero_mul])
  have heval := congrArg (Polynomial.eval t) ((RatFunc.num_mul_eq_mul_denom_iff hq0).mpr hr)
  simp only [Polynomial.eval_mul] at heval
  exact ⟨hd, (div_eq_div_iff hd hq).mpr heval⟩
theorem isRegularAt_div_algebraMap {t : k} (p : Polynomial k) {q : Polynomial k}
    (hq : q.eval t ≠ 0) :
    IsRegularAt t
      (algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q) :=
  (isRegularAt_and_evalAt_of_eq_div hq rfl).1
theorem evalAt_div_algebraMap {t : k} (p : Polynomial k) {q : Polynomial k} (hq : q.eval t ≠ 0) :
    evalAt t (algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q) =
      p.eval t / q.eval t :=
  (isRegularAt_and_evalAt_of_eq_div hq rfl).2

@[simp] theorem isRegularAt_algebraMap (t : k) (p : Polynomial k) :
    IsRegularAt t (algebraMap (Polynomial k) (RatFunc k) p) := by simp [IsRegularAt]
@[simp, grind =] theorem evalAt_algebraMap (t : k) (p : Polynomial k) :
    evalAt t (algebraMap (Polynomial k) (RatFunc k) p) = p.eval t := by simp [evalAt]
@[simp] theorem isRegularAt_zero (t : k) : IsRegularAt t (0 : RatFunc k) := by
  simpa using isRegularAt_algebraMap t 0
@[simp, grind =] theorem evalAt_zero (t : k) : evalAt t (0 : RatFunc k) = 0 := by
  simpa using evalAt_algebraMap t 0
@[simp] theorem isRegularAt_one (t : k) : IsRegularAt t (1 : RatFunc k) := by
  simpa using isRegularAt_algebraMap t 1
@[simp, grind =] theorem evalAt_one (t : k) : evalAt t (1 : RatFunc k) = 1 := by
  simpa using evalAt_algebraMap t 1
@[simp] theorem isRegularAt_natCast (t : k) (n : ℕ) : IsRegularAt t (n : RatFunc k) := by
  simpa using isRegularAt_algebraMap t (n : Polynomial k)
@[simp, grind =] theorem evalAt_natCast (t : k) (n : ℕ) : evalAt t (n : RatFunc k) = n := by
  simpa using evalAt_algebraMap t (n : Polynomial k)
@[simp] theorem isRegularAt_intCast (t : k) (n : ℤ) : IsRegularAt t (n : RatFunc k) := by
  simpa using isRegularAt_algebraMap t (n : Polynomial k)
@[simp, grind =] theorem evalAt_intCast (t : k) (n : ℤ) : evalAt t (n : RatFunc k) = n := by
  simpa using evalAt_algebraMap t (n : Polynomial k)
@[simp] theorem isRegularAt_C (t c : k) : IsRegularAt t (RatFunc.C c) := by
  simpa using isRegularAt_algebraMap t (Polynomial.C c)
@[simp, grind =] theorem evalAt_C (t c : k) : evalAt t (RatFunc.C c) = c := by
  simpa using evalAt_algebraMap t (Polynomial.C c)
@[simp] theorem isRegularAt_X (t : k) : IsRegularAt t (RatFunc.X : RatFunc k) := by
  simpa using isRegularAt_algebraMap t Polynomial.X
@[simp, grind =] theorem evalAt_X (t : k) : evalAt t (RatFunc.X : RatFunc k) = t := by
  simpa using evalAt_algebraMap t Polynomial.X

theorem IsRegularAt.add {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s) :
    IsRegularAt t (r + s) := by
  intro h0; obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd r s
  exact mul_ne_zero hr hs (by rw [← Polynomial.eval_mul, hc, Polynomial.eval_mul, h0, zero_mul])

theorem evalAt_add {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s) :
    evalAt t (r + s) = evalAt t r + evalAt t s := by
  have hq : (r.denom * s.denom).eval t ≠ 0 := by rw [Polynomial.eval_mul]; exact mul_ne_zero hr hs
  have heq : r + s = algebraMap (Polynomial k) (RatFunc k) (r.num * s.denom + r.denom * s.num) /
      algebraMap (Polynomial k) (RatFunc k) (r.denom * s.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom s]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero s)), map_add, map_mul, map_mul, map_mul]
  rw [(isRegularAt_and_evalAt_of_eq_div hq heq).2, evalAt_def, evalAt_def, div_add_div _ _ hr hs]
  simp [Polynomial.eval_add, Polynomial.eval_mul]

theorem IsRegularAt.neg {t : k} {r : RatFunc k} (hr : IsRegularAt t r) : IsRegularAt t (-r) := by
  have heq : -r = algebraMap (Polynomial k) (RatFunc k) (-r.num) /
      algebraMap (Polynomial k) (RatFunc k) r.denom := by
    rw [map_neg, neg_div, RatFunc.num_div_denom]
  exact (isRegularAt_and_evalAt_of_eq_div hr heq).1
@[simp, grind =] theorem isRegularAt_neg_iff {t : k} {r : RatFunc k} :
    IsRegularAt t (-r) ↔ IsRegularAt t r := ⟨fun h ↦ neg_neg r ▸ h.neg, IsRegularAt.neg⟩
@[simp, grind =] theorem evalAt_neg (t : k) (r : RatFunc k) : evalAt t (-r) = -evalAt t r := by
  by_cases hr : IsRegularAt t r
  · have heq : -r = algebraMap (Polynomial k) (RatFunc k) (-r.num) /
        algebraMap (Polynomial k) (RatFunc k) r.denom := by
      rw [map_neg, neg_div, RatFunc.num_div_denom]
    rw [(isRegularAt_and_evalAt_of_eq_div hr heq).2, Polynomial.eval_neg, neg_div, evalAt_def]
  · have hnr : ¬ IsRegularAt t (-r) := by rwa [isRegularAt_neg_iff]
    rw [IsRegularAt, not_not] at hr hnr; simp [evalAt, hr, hnr]

theorem IsRegularAt.sub {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s) :
    IsRegularAt t (r - s) := sub_eq_add_neg r s ▸ hr.add hs.neg
theorem evalAt_sub {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s) :
    evalAt t (r - s) = evalAt t r - evalAt t s := by
  rw [sub_eq_add_neg, evalAt_add hr hs.neg, evalAt_neg, ← sub_eq_add_neg]

theorem IsRegularAt.mul {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s) :
    IsRegularAt t (r * s) := by
  intro h0; obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd r s
  exact mul_ne_zero hr hs (by rw [← Polynomial.eval_mul, hc, Polynomial.eval_mul, h0, zero_mul])

theorem evalAt_mul {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s) :
    evalAt t (r * s) = evalAt t r * evalAt t s := by
  have hq : (r.denom * s.denom).eval t ≠ 0 := by rw [Polynomial.eval_mul]; exact mul_ne_zero hr hs
  have heq : r * s = algebraMap (Polynomial k) (RatFunc k) (r.num * s.num) /
      algebraMap (Polynomial k) (RatFunc k) (r.denom * s.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom r, ← RatFunc.num_div_denom s]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [(isRegularAt_and_evalAt_of_eq_div hq heq).2, evalAt_def, evalAt_def, div_mul_div_comm]
  simp [Polynomial.eval_mul]

theorem IsRegularAt.pow {t : k} {r : RatFunc k} (hr : IsRegularAt t r) (n : ℕ) :
    IsRegularAt t (r ^ n) := by
  induction n with | zero => simp | succ n ih => rw [pow_succ]; exact ih.mul hr
theorem evalAt_pow {t : k} {r : RatFunc k} (hr : IsRegularAt t r) (n : ℕ) :
    evalAt t (r ^ n) = evalAt t r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, evalAt_mul (hr.pow n) hr, ih, pow_succ]

theorem isRegularAt_sum {ι : Type*} (s : Finset ι) {f : ι → RatFunc k} {t : k}
    (hf : ∀ i ∈ s, IsRegularAt t (f i)) : IsRegularAt t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem evalAt_sum {ι : Type*} (s : Finset ι) {f : ι → RatFunc k} {t : k}
    (hf : ∀ i ∈ s, IsRegularAt t (f i)) : evalAt t (∑ i ∈ s, f i) = ∑ i ∈ s, evalAt t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, IsRegularAt t (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, evalAt_add (hf a (Finset.mem_insert_self a s))
      (isRegularAt_sum s hfs), ih hfs, Finset.sum_insert ha]

theorem isRegularAt_prod {ι : Type*} (s : Finset ι) {f : ι → RatFunc k} {t : k}
    (hf : ∀ i ∈ s, IsRegularAt t (f i)) : IsRegularAt t (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem evalAt_prod {ι : Type*} (s : Finset ι) {f : ι → RatFunc k} {t : k}
    (hf : ∀ i ∈ s, IsRegularAt t (f i)) : evalAt t (∏ i ∈ s, f i) = ∏ i ∈ s, evalAt t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, IsRegularAt t (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, evalAt_mul (hf a (Finset.mem_insert_self a s))
      (isRegularAt_prod s hfs), ih hfs, Finset.prod_insert ha]

theorem IsRegularAt.smul_scalar {t : k} (c : k) {r : RatFunc k} (hr : IsRegularAt t r) :
    IsRegularAt t (c • r) := by
  rw [RatFunc.smul_eq_C_mul]; exact (isRegularAt_C t c).mul hr
@[simp, grind =] theorem evalAt_smul_scalar (t c : k) (r : RatFunc k) :
    evalAt t (c • r) = c • evalAt t r := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hr : IsRegularAt t r
    · rw [RatFunc.smul_eq_C_mul, evalAt_mul (isRegularAt_C t c) hr, evalAt_C, smul_eq_mul]
    · have hcr : ¬ IsRegularAt t (c • r) := fun h ↦
        hr (by simpa [inv_smul_smul₀ hc] using IsRegularAt.smul_scalar c⁻¹ h)
      rw [IsRegularAt, not_not] at hr hcr; simp [evalAt, hr, hcr]

theorem IsRegularAt.smul {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s) :
    IsRegularAt t (r • s) := hr.mul hs
theorem evalAt_smul {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s) :
    evalAt t (r • s) = evalAt t r * evalAt t s := evalAt_mul hr hs
theorem ne_zero_of_evalAt_ne_zero {t : k} {r : RatFunc k} (h : evalAt t r ≠ 0) : r ≠ 0 := by
  rintro rfl; exact h (evalAt_zero t)

theorem IsRegularAt.inv {t : k} {r : RatFunc k} (hr : IsRegularAt t r) (hne : evalAt t r ≠ 0) :
    IsRegularAt t r⁻¹ := by
  have hnum : (r.num).eval t ≠ 0 := by
    rw [← div_mul_cancel₀ ((r.num).eval t) hr]; exact mul_ne_zero hne hr
  have heq : r⁻¹ = algebraMap (Polynomial k) (RatFunc k) r.denom /
      algebraMap (Polynomial k) (RatFunc k) r.num := by
    conv_lhs => rw [← RatFunc.num_div_denom r, inv_div]
  exact (isRegularAt_and_evalAt_of_eq_div hnum heq).1

theorem evalAt_inv {t : k} {r : RatFunc k} (hr : IsRegularAt t r) (hne : evalAt t r ≠ 0) :
    evalAt t r⁻¹ = (evalAt t r)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← evalAt_mul hr (hr.inv hne), mul_inv_cancel₀ (ne_zero_of_evalAt_ne_zero hne), evalAt_one]

theorem IsRegularAt.div {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s)
    (hs0 : evalAt t s ≠ 0) : IsRegularAt t (r / s) := div_eq_mul_inv r s ▸ hr.mul (hs.inv hs0)
theorem evalAt_div {t : k} {r s : RatFunc k} (hr : IsRegularAt t r) (hs : IsRegularAt t s)
    (hs0 : evalAt t s ≠ 0) : evalAt t (r / s) = evalAt t r / evalAt t s := by
  rw [div_eq_mul_inv, evalAt_mul hr (hs.inv hs0), evalAt_inv hs hs0, ← div_eq_mul_inv]

theorem isRegularAtZero_and_evalAtZero_of_eq_div {r : RatFunc k} {p q : Polynomial k}
    (hq : q.eval 0 ≠ 0)
    (hr : r = algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q) :
    IsRegularAtZero r ∧ evalAtZero r = p.eval 0 / q.eval 0 :=
  isRegularAt_and_evalAt_of_eq_div hq hr

@[simp] theorem isRegularAtZero_algebraMap (p : Polynomial k) :
    IsRegularAtZero (algebraMap (Polynomial k) (RatFunc k) p) := isRegularAt_algebraMap 0 p
@[simp, grind =] theorem evalAtZero_algebraMap (p : Polynomial k) :
    evalAtZero (algebraMap (Polynomial k) (RatFunc k) p) = p.eval 0 := evalAt_algebraMap 0 p
@[simp] theorem isRegularAtZero_zero : IsRegularAtZero (0 : RatFunc k) := isRegularAt_zero 0
@[simp, grind =] theorem evalAtZero_zero : evalAtZero (0 : RatFunc k) = 0 := evalAt_zero 0
@[simp] theorem isRegularAtZero_one : IsRegularAtZero (1 : RatFunc k) := isRegularAt_one 0
@[simp, grind =] theorem evalAtZero_one : evalAtZero (1 : RatFunc k) = 1 := evalAt_one 0
@[simp] theorem isRegularAtZero_natCast (n : ℕ) : IsRegularAtZero (n : RatFunc k) :=
  isRegularAt_natCast 0 n
@[simp, grind =] theorem evalAtZero_natCast (n : ℕ) : evalAtZero (n : RatFunc k) = n :=
  evalAt_natCast 0 n
@[simp] theorem isRegularAtZero_intCast (n : ℤ) : IsRegularAtZero (n : RatFunc k) :=
  isRegularAt_intCast 0 n
@[simp, grind =] theorem evalAtZero_intCast (n : ℤ) : evalAtZero (n : RatFunc k) = n :=
  evalAt_intCast 0 n
@[simp] theorem isRegularAtZero_C (c : k) : IsRegularAtZero (RatFunc.C c) := isRegularAt_C 0 c
@[simp, grind =] theorem evalAtZero_C (c : k) : evalAtZero (RatFunc.C c) = c := evalAt_C 0 c
@[simp] theorem isRegularAtZero_X : IsRegularAtZero (RatFunc.X : RatFunc k) := isRegularAt_X 0
@[simp, grind =] theorem evalAtZero_X : evalAtZero (RatFunc.X : RatFunc k) = 0 := evalAt_X 0
theorem IsRegularAtZero.add {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s) :
    IsRegularAtZero (r + s) := IsRegularAt.add hr hs
theorem evalAtZero_add {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s) :
    evalAtZero (r + s) = evalAtZero r + evalAtZero s := evalAt_add hr hs
theorem IsRegularAtZero.neg {r : RatFunc k} (hr : IsRegularAtZero r) : IsRegularAtZero (-r) :=
  IsRegularAt.neg hr
@[simp, grind =] theorem isRegularAtZero_neg_iff {r : RatFunc k} :
    IsRegularAtZero (-r) ↔ IsRegularAtZero r := isRegularAt_neg_iff
@[simp, grind =] theorem evalAtZero_neg (r : RatFunc k) : evalAtZero (-r) = -evalAtZero r :=
  evalAt_neg 0 r
theorem IsRegularAtZero.sub {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s) :
    IsRegularAtZero (r - s) := IsRegularAt.sub hr hs
theorem evalAtZero_sub {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s) :
    evalAtZero (r - s) = evalAtZero r - evalAtZero s := evalAt_sub hr hs
theorem IsRegularAtZero.mul {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s) :
    IsRegularAtZero (r * s) := IsRegularAt.mul hr hs
theorem evalAtZero_mul {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s) :
    evalAtZero (r * s) = evalAtZero r * evalAtZero s := evalAt_mul hr hs
theorem IsRegularAtZero.pow {r : RatFunc k} (hr : IsRegularAtZero r) (n : ℕ) :
    IsRegularAtZero (r ^ n) := IsRegularAt.pow hr n
theorem evalAtZero_pow {r : RatFunc k} (hr : IsRegularAtZero r) (n : ℕ) :
    evalAtZero (r ^ n) = evalAtZero r ^ n := evalAt_pow hr n
theorem isRegularAtZero_sum {ι : Type*} (s : Finset ι) {f : ι → RatFunc k}
    (hf : ∀ i ∈ s, IsRegularAtZero (f i)) : IsRegularAtZero (∑ i ∈ s, f i) :=
  isRegularAt_sum s hf
theorem evalAtZero_sum {ι : Type*} (s : Finset ι) {f : ι → RatFunc k}
    (hf : ∀ i ∈ s, IsRegularAtZero (f i)) :
    evalAtZero (∑ i ∈ s, f i) = ∑ i ∈ s, evalAtZero (f i) := evalAt_sum s hf
theorem isRegularAtZero_prod {ι : Type*} (s : Finset ι) {f : ι → RatFunc k}
    (hf : ∀ i ∈ s, IsRegularAtZero (f i)) : IsRegularAtZero (∏ i ∈ s, f i) :=
  isRegularAt_prod s hf
theorem evalAtZero_prod {ι : Type*} (s : Finset ι) {f : ι → RatFunc k}
    (hf : ∀ i ∈ s, IsRegularAtZero (f i)) :
    evalAtZero (∏ i ∈ s, f i) = ∏ i ∈ s, evalAtZero (f i) := evalAt_prod s hf
theorem IsRegularAtZero.smul_scalar (c : k) {r : RatFunc k} (hr : IsRegularAtZero r) :
    IsRegularAtZero (c • r) := IsRegularAt.smul_scalar c hr
@[simp, grind =] theorem evalAtZero_smul_scalar (c : k) (r : RatFunc k) :
    evalAtZero (c • r) = c • evalAtZero r := evalAt_smul_scalar 0 c r
theorem IsRegularAtZero.smul {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s) :
    IsRegularAtZero (r • s) := IsRegularAt.smul hr hs
theorem evalAtZero_smul {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s) :
    evalAtZero (r • s) = evalAtZero r * evalAtZero s := evalAt_smul hr hs
theorem ne_zero_of_evalAtZero_ne_zero {r : RatFunc k} (h : evalAtZero r ≠ 0) : r ≠ 0 :=
  ne_zero_of_evalAt_ne_zero h
theorem IsRegularAtZero.inv {r : RatFunc k} (hr : IsRegularAtZero r) (hne : evalAtZero r ≠ 0) :
    IsRegularAtZero r⁻¹ := IsRegularAt.inv hr hne
theorem evalAtZero_inv {r : RatFunc k} (hr : IsRegularAtZero r) (hne : evalAtZero r ≠ 0) :
    evalAtZero r⁻¹ = (evalAtZero r)⁻¹ := evalAt_inv hr hne
theorem IsRegularAtZero.div {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s)
    (hs0 : evalAtZero s ≠ 0) : IsRegularAtZero (r / s) := IsRegularAt.div hr hs hs0
theorem evalAtZero_div {r s : RatFunc k} (hr : IsRegularAtZero r) (hs : IsRegularAtZero s)
    (hs0 : evalAtZero s ≠ 0) : evalAtZero (r / s) = evalAtZero r / evalAtZero s :=
  evalAt_div hr hs hs0

/-- A rational function `r : RatFunc k` has only finitely many poles in `k`. -/
theorem finite_not_isRegularAt (r : RatFunc k) : {t : k | ¬ IsRegularAt t r}.Finite := by
  classical
  refine (r.denom.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq, IsRegularAt, not_not] at ht
  simp [Polynomial.mem_roots (RatFunc.denom_ne_zero r), ht]

/-- Evaluating a multivariate polynomial over `k` at rational functions regular at `t` produces a
rational function regular at `t`. -/
theorem isRegularAt_mvPolynomial_aeval {M : Type*} {t : k} {x : M → RatFunc k}
    (hx : ∀ m, IsRegularAt t (x m)) (P : MvPolynomial M k) :
    IsRegularAt t (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p m hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hx m)

/-- Evaluating `MvPolynomial.aeval x P` at `t` commutes with `evalAt t` whenever every coordinate
`x m` is regular at `t`. -/
theorem evalAt_mvPolynomial_aeval {M : Type*} {t : k} {x : M → RatFunc k}
    (hx : ∀ m, IsRegularAt t (x m)) (P : MvPolynomial M k) :
    evalAt t (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun m ↦ evalAt t (x m)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, evalAt_add (isRegularAt_mvPolynomial_aeval hx p)
      (isRegularAt_mvPolynomial_aeval hx q), hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      evalAt_mul (isRegularAt_mvPolynomial_aeval hx p) (hx m), hp]

/-- Evaluating a multivariate polynomial over `k` at rational functions regular at `0` produces a
rational function regular at `0`. -/
theorem isRegularAtZero_mvPolynomial_aeval {M : Type*} {x : M → RatFunc k}
    (hx : ∀ m, IsRegularAtZero (x m)) (P : MvPolynomial M k) :
    IsRegularAtZero (MvPolynomial.aeval x P) :=
  isRegularAt_mvPolynomial_aeval hx P

/-- Evaluating `MvPolynomial.aeval x P` at `ε = 0` commutes with `evalAtZero` whenever every
coordinate `x m` is regular at `0`. -/
theorem evalAtZero_mvPolynomial_aeval {M : Type*} {x : M → RatFunc k}
    (hx : ∀ m, IsRegularAtZero (x m)) (P : MvPolynomial M k) :
    evalAtZero (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun m ↦ evalAtZero (x m)) P :=
  evalAt_mvPolynomial_aeval hx P

variable (k) in
/-- The `k`-subalgebra of `RatFunc k` consisting of rational functions regular at `ε = 0`
(the local ring `k[ε]_{(ε)}` inside `k(ε)`). -/
def regularAtZeroSubring : Subalgebra k (RatFunc k) where
  carrier := {r : RatFunc k | IsRegularAtZero r}
  mul_mem' ha hb := ha.mul hb
  one_mem' := isRegularAtZero_one
  add_mem' ha hb := ha.add hb
  zero_mem' := isRegularAtZero_zero
  algebraMap_mem' c := RatFunc.algebraMap_eq_C (K := k) ▸ isRegularAtZero_C c

@[simp, grind =] theorem mem_regularAtZeroSubring_iff {r : RatFunc k} :
    r ∈ regularAtZeroSubring k ↔ IsRegularAtZero r := by rfl

variable (k) in
/-- Evaluation at `ε = 0` as a `k`-algebra homomorphism on `regularAtZeroSubring k`. -/
noncomputable def evalAtZeroAlgHom : regularAtZeroSubring k →ₐ[k] k where
  toFun x := evalAtZero x.1
  map_one' := evalAtZero_one
  map_mul' x y := evalAtZero_mul x.2 y.2
  map_zero' := evalAtZero_zero
  map_add' x y := evalAtZero_add x.2 y.2
  commutes' c := by change evalAtZero (algebraMap k (RatFunc k) c) = algebraMap k k c; simp

@[simp, grind =] theorem evalAtZeroAlgHom_apply (x : regularAtZeroSubring k) :
    evalAtZeroAlgHom k x = evalAtZero x.1 := by rfl

/-- Every nonzero rational function `r : RatFunc k` factors as `X ^ m * u` for an integer `m : ℤ`
and a rational function `u` regular at `0` with `evalAtZero u ≠ 0`. -/
theorem exists_X_zpow_mul_unit {r : RatFunc k} (hr : r ≠ 0) :
    ∃ (m : ℤ) (u : RatFunc k),
      r = (RatFunc.X : RatFunc k) ^ m * u ∧ IsRegularAtZero u ∧ evalAtZero u ≠ 0 := by
  obtain ⟨p₀, hp₀, hp₀_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r.num (RatFunc.num_ne_zero hr) 0
  obtain ⟨q₀, hq₀, hq₀_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r.denom (RatFunc.denom_ne_zero r) 0
  have hp₀_eval : p₀.eval 0 ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hp₀_ndvd
  have hq₀_eval : q₀.eval 0 ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hq₀_ndvd
  simp only [map_zero, sub_zero] at hp₀ hq₀
  set u : RatFunc k :=
    algebraMap (Polynomial k) (RatFunc k) p₀ / algebraMap (Polynomial k) (RatFunc k) q₀
  obtain ⟨hu_reg, hu_eval⟩ := isRegularAtZero_and_evalAtZero_of_eq_div hq₀_eval (r := u) rfl
  refine ⟨(r.num.rootMultiplicity 0 : ℤ) - (r.denom.rootMultiplicity 0 : ℤ), u, ?_, hu_reg,
    hu_eval ▸ div_ne_zero hp₀_eval hq₀_eval⟩
  conv_lhs => rw [← RatFunc.num_div_denom r, hp₀, hq₀]
  rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, mul_div_mul_comm,
    zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast, zpow_natCast]

/-- For `u` regular and nonvanishing at `0`, `X ^ m * u` is regular at `0` iff `0 ≤ m`. -/
theorem isRegularAtZero_X_zpow_mul_iff {m : ℤ} {u : RatFunc k}
    (hu : IsRegularAtZero u) (hu0 : evalAtZero u ≠ 0) :
    IsRegularAtZero ((RatFunc.X : RatFunc k) ^ m * u) ↔ 0 ≤ m := by
  refine ⟨fun h ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hm
    push Not at hm
    obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hm
    have hXn : IsRegularAtZero ((RatFunc.X : RatFunc k) ^ Int.negSucc n) := by
      have hmul : (RatFunc.X : RatFunc k) ^ Int.negSucc n =
          ((RatFunc.X : RatFunc k) ^ Int.negSucc n * u) * u⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (ne_zero_of_evalAtZero_ne_zero hu0), mul_one]
      exact hmul ▸ h.mul (hu.inv hu0)
    have h1 : (1 : RatFunc k) =
        (RatFunc.X : RatFunc k) ^ (n + 1) * (RatFunc.X : RatFunc k) ^ Int.negSucc n := by
      rw [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
    have hev := congrArg evalAtZero h1
    rw [evalAtZero_one, evalAtZero_mul (isRegularAtZero_X.pow (n + 1)) hXn,
      evalAtZero_pow isRegularAtZero_X, evalAtZero_X, zero_pow (Nat.succ_ne_zero n),
      zero_mul] at hev
    exact one_ne_zero hev
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [zpow_natCast]
    exact (isRegularAtZero_X.pow n).mul hu

end RatFuncEval

/-! ### Section 2: Base extension `EpsSpace`, vector limits, and `id + O(ε)` operators -/

section EpsSpace

/-- Base extension `V(ε) = k(ε) ⊗_k V` of a `k`-vector space `V` to the rational function field
`RatFunc k`. -/
abbrev EpsSpace (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] : Type _ :=
  TensorProduct k (RatFunc k) V

variable {k : Type*} [Field k]
variable {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

variable (k) in
/-- Canonical `k`-linear inclusion `V →ₗ[k] EpsSpace k V` sending `v ↦ 1 ⊗ₜ[k] v`. -/
noncomputable def toEps : V →ₗ[k] EpsSpace k V := TensorProduct.mk k (RatFunc k) V 1
theorem toEps_def : toEps k (V := V) = TensorProduct.mk k (RatFunc k) V 1 := by rfl
@[simp, grind =] theorem toEps_apply (v : V) : toEps k v = (1 : RatFunc k) ⊗ₜ[k] v := by rfl
theorem smul_toEps (r : RatFunc k) (v : V) : r • toEps k v = r ⊗ₜ[k] v := by
  rw [toEps_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
theorem baseChange_toEps (f : V →ₗ[k] W) (v : V) :
    f.baseChange (RatFunc k) (toEps k v) = toEps k (f v) := by simp

private lemma rTensor_injective_of_injective {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {f : A →ₗ[k] B} (hf : Function.Injective f) :
    Function.Injective (LinearMap.rTensor V f) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have hcomp : (LinearMap.rTensor V g).comp (LinearMap.rTensor V f) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hg, LinearMap.rTensor_id]
  have hx : LinearMap.rTensor V g (LinearMap.rTensor V f x) = x := DFunLike.congr_fun hcomp x
  have hy : LinearMap.rTensor V g (LinearMap.rTensor V f y) = y := DFunLike.congr_fun hcomp y
  rw [← hx, ← hy, hxy]

variable (k) in
/-- The scalar-extension embedding `toEps k : V →ₗ[k] EpsSpace k V` is injective. -/
theorem toEps_injective : Function.Injective (toEps k (V := V)) := by
  intro x y hxy
  have hinj : Function.Injective (Algebra.linearMap k (RatFunc k)) :=
    (algebraMap k (RatFunc k)).injective
  have htmul : (LinearMap.rTensor V (Algebra.linearMap k (RatFunc k))) ((1 : k) ⊗ₜ[k] x) =
      (LinearMap.rTensor V (Algebra.linearMap k (RatFunc k))) ((1 : k) ⊗ₜ[k] y) := by
    simpa using hxy
  simpa using congrArg (TensorProduct.lid k V) (rTensor_injective_of_injective (V := V) hinj htmul)

/-- A vector `x : EpsSpace k V` has limit `x₀ : V` at `ε = 0` (`x|_{ε = 0} = x₀`, written
`x = x₀ + O(ε)` in the source) if `x` lies in the image of `regularAtZeroSubring k ⊗_k V` and
evaluates to `x₀` under `evalAtZeroAlgHom k`. -/
def HasLimitAtZero (x : EpsSpace k V) (x₀ : V) : Prop :=
  ∃ w : TensorProduct k (regularAtZeroSubring k) V,
    LinearMap.rTensor V (regularAtZeroSubring k).val.toLinearMap w = x ∧
    (TensorProduct.lid k V) (LinearMap.rTensor V (evalAtZeroAlgHom k).toLinearMap w) = x₀
theorem hasLimitAtZero_def (x : EpsSpace k V) (x₀ : V) :
    HasLimitAtZero x x₀ = ∃ w : TensorProduct k (regularAtZeroSubring k) V,
      LinearMap.rTensor V (regularAtZeroSubring k).val.toLinearMap w = x ∧
      (TensorProduct.lid k V) (LinearMap.rTensor V (evalAtZeroAlgHom k).toLinearMap w) = x₀ := by
  rfl
theorem hasLimitAtZero_iff {x : EpsSpace k V} {x₀ : V} :
    HasLimitAtZero x x₀ ↔ ∃ w : TensorProduct k (regularAtZeroSubring k) V,
      LinearMap.rTensor V (regularAtZeroSubring k).val.toLinearMap w = x ∧
      (TensorProduct.lid k V) (LinearMap.rTensor V (evalAtZeroAlgHom k).toLinearMap w) = x₀ := by
  rfl

/-- Limits at `ε = 0` in `EpsSpace k V` are unique. -/
theorem HasLimitAtZero.unique {x : EpsSpace k V} {x₀ y₀ : V}
    (hx : HasLimitAtZero x x₀) (hy : HasLimitAtZero x y₀) : x₀ = y₀ := by
  obtain ⟨w₁, hw₁, rfl⟩ := hx; obtain ⟨w₂, hw₂, rfl⟩ := hy
  rw [rTensor_injective_of_injective Subtype.val_injective (hw₁.trans hw₂.symm)]

@[simp] theorem hasLimitAtZero_zero : HasLimitAtZero (0 : EpsSpace k V) (0 : V) :=
  ⟨0, by simp, by simp⟩
theorem hasLimitAtZero_tmul {r : RatFunc k} (hr : IsRegularAtZero r) (v : V) :
    HasLimitAtZero (r ⊗ₜ[k] v) (evalAtZero r • v) :=
  ⟨(⟨r, hr⟩ : regularAtZeroSubring k) ⊗ₜ[k] v, rfl, by simp⟩
theorem hasLimitAtZero_toEps (v : V) : HasLimitAtZero (toEps k v) v := by
  simpa using hasLimitAtZero_tmul (k := k) isRegularAtZero_one v
theorem hasLimitAtZero_smul_toEps {r : RatFunc k} (hr : IsRegularAtZero r) (v : V) :
    HasLimitAtZero (r • toEps k v) (evalAtZero r • v) :=
  smul_toEps r v ▸ hasLimitAtZero_tmul hr v
theorem HasLimitAtZero.add {x y : EpsSpace k V} {x₀ y₀ : V}
    (hx : HasLimitAtZero x x₀) (hy : HasLimitAtZero y y₀) :
    HasLimitAtZero (x + y) (x₀ + y₀) := by
  obtain ⟨w₁, rfl, rfl⟩ := hx; obtain ⟨w₂, rfl, rfl⟩ := hy
  exact ⟨w₁ + w₂, map_add _ w₁ w₂, by simp⟩
theorem HasLimitAtZero.neg {x : EpsSpace k V} {x₀ : V} (hx : HasLimitAtZero x x₀) :
    HasLimitAtZero (-x) (-x₀) := by
  obtain ⟨w, rfl, rfl⟩ := hx; exact ⟨-w, map_neg _ w, by simp⟩
theorem HasLimitAtZero.sub {x y : EpsSpace k V} {x₀ y₀ : V}
    (hx : HasLimitAtZero x x₀) (hy : HasLimitAtZero y y₀) :
    HasLimitAtZero (x - y) (x₀ - y₀) :=
  sub_eq_add_neg x y ▸ sub_eq_add_neg x₀ y₀ ▸ hx.add hy.neg
theorem HasLimitAtZero.smul_scalar (c : k) {x : EpsSpace k V} {x₀ : V}
    (hx : HasLimitAtZero x x₀) : HasLimitAtZero (c • x) (c • x₀) := by
  obtain ⟨w, rfl, rfl⟩ := hx; exact ⟨c • w, map_smul _ c w, by simp⟩

theorem HasLimitAtZero.smul_ratFunc {r : RatFunc k} (hr : IsRegularAtZero r)
    {x : EpsSpace k V} {x₀ : V} (hx : HasLimitAtZero x x₀) :
    HasLimitAtZero (r • x) (evalAtZero r • x₀) := by
  obtain ⟨w, rfl, rfl⟩ := hx
  set r₀ : regularAtZeroSubring k := ⟨r, hr⟩
  refine ⟨r₀ • w, ?_, ?_⟩
  · induction w using TensorProduct.inductionOn with
    | tmul s v =>
      simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]; rfl
    | add w₁ w₂ ih₁ ih₂ => simp [smul_add, ih₁, ih₂]
  · induction w using TensorProduct.inductionOn with
    | tmul s v =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, evalAtZeroAlgHom_apply, TensorProduct.lid_tmul]
      rw [Subalgebra.coe_mul, evalAtZero_mul hr s.2, mul_smul]
    | add w₁ w₂ ih₁ ih₂ => simp [smul_add, ih₁, ih₂]

theorem HasLimitAtZero.sum {ι : Type*} (s : Finset ι) {f : ι → EpsSpace k V} {f₀ : ι → V}
    (hf : ∀ i ∈ s, HasLimitAtZero (f i) (f₀ i)) :
    HasLimitAtZero (∑ i ∈ s, f i) (∑ i ∈ s, f₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem HasLimitAtZero.baseChange (f : V →ₗ[k] W) {x : EpsSpace k V} {x₀ : V}
    (hx : HasLimitAtZero x x₀) : HasLimitAtZero (f.baseChange (RatFunc k) x) (f x₀) := by
  obtain ⟨w, rfl, rfl⟩ := hx
  refine ⟨LinearMap.lTensor (regularAtZeroSubring k) f w, ?_, ?_⟩
  · induction w using TensorProduct.inductionOn with
    | tmul s v => simp
    | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
  · induction w using TensorProduct.inductionOn with
    | tmul s v => simp
    | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Every element of `EpsSpace k V` expands along a finite `k`-basis `b` of `V` as
`∑ i, c i • toEps k (b i)`. -/
theorem exists_basis_coords_epsSpace {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (x : EpsSpace k V) : ∃ c : ι → RatFunc k, x = ∑ i, c i • toEps k (b i) := by
  refine ⟨fun i ↦ (b.baseChange (RatFunc k)).repr x i, ?_⟩
  conv_lhs => rw [← (b.baseChange (RatFunc k)).sum_repr x]
  simp

/-- Coordinate characterization of `HasLimitAtZero` with respect to a finite `k`-basis `b` of `V`:
`∑ i, c i • toEps k (b i)` has limit `v₀` iff every `c i` is regular at `0` and
`v₀ = ∑ i, evalAtZero (c i) • b i`. -/
theorem hasLimitAtZero_basis_sum_iff {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    {c : ι → RatFunc k} {v₀ : V} :
    HasLimitAtZero (∑ i, c i • toEps k (b i)) v₀ ↔
      (∀ i, IsRegularAtZero (c i)) ∧ v₀ = ∑ i, evalAtZero (c i) • b i := by
  classical
  constructor
  · rintro ⟨w, hw, rfl⟩
    let b₀ := b.baseChange (regularAtZeroSubring k)
    let b' := b.baseChange (RatFunc k)
    have hw_exp : w = ∑ i, (b₀.repr w i) ⊗ₜ[k] b i := by
      conv_lhs => rw [← b₀.sum_repr w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hval : ∑ i, (b₀.repr w i).1 • b' i = ∑ i, c i • b' i := by
      calc ∑ i, (b₀.repr w i).1 • b' i
          = LinearMap.rTensor V (regularAtZeroSubring k).val.toLinearMap w := by
            conv_rhs => rw [hw_exp]
            simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
              Subalgebra.coe_val]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = ∑ i, c i • b' i := by simpa [b'] using hw
    have hc_eq : ∀ i, c i = (b₀.repr w i).1 := fun i ↦ by
      let proj : EpsSpace k V →ₗ[RatFunc k] RatFunc k :=
        (Finsupp.lapply i).comp b'.repr.toLinearMap
      have hproj := congrArg proj hval
      simpa [proj, Finsupp.single_apply] using hproj.symm
    refine ⟨fun i ↦ hc_eq i ▸ (b₀.repr w i).2, ?_⟩
    rw [hw_exp]; simp [hc_eq]
  · rintro ⟨hc, rfl⟩
    exact HasLimitAtZero.sum Finset.univ fun i _ ↦ hasLimitAtZero_smul_toEps (hc i) (b i)

/-- A `RatFunc k`-linear map `F : EpsSpace k V →ₗ[RatFunc k] EpsSpace k W` has operator limit
`f₀ : V →ₗ[k] W` at `ε = 0` (`F = f₀ + O(ε)`) if `F (toEps k v)` has limit `f₀ v` for all
`v : V`. -/
def IsOpLimitAtZero (F : EpsSpace k V →ₗ[RatFunc k] EpsSpace k W) (f₀ : V →ₗ[k] W) : Prop :=
  ∀ v : V, HasLimitAtZero (F (toEps k v)) (f₀ v)
theorem isOpLimitAtZero_def (F : EpsSpace k V →ₗ[RatFunc k] EpsSpace k W) (f₀ : V →ₗ[k] W) :
    IsOpLimitAtZero F f₀ = ∀ v : V, HasLimitAtZero (F (toEps k v)) (f₀ v) := by rfl
theorem isOpLimitAtZero_iff {F : EpsSpace k V →ₗ[RatFunc k] EpsSpace k W} {f₀ : V →ₗ[k] W} :
    IsOpLimitAtZero F f₀ ↔ ∀ v : V, HasLimitAtZero (F (toEps k v)) (f₀ v) := by rfl
theorem IsOpLimitAtZero.unique {F : EpsSpace k V →ₗ[RatFunc k] EpsSpace k W} {f₀ g₀ : V →ₗ[k] W}
    (hf : IsOpLimitAtZero F f₀) (hg : IsOpLimitAtZero F g₀) : f₀ = g₀ := by
  ext v; exact (hf v).unique (hg v)
theorem isOpLimitAtZero_id :
    IsOpLimitAtZero (LinearMap.id : EpsSpace k V →ₗ[RatFunc k] EpsSpace k V)
      (LinearMap.id : V →ₗ[k] V) := fun v ↦ hasLimitAtZero_toEps v
theorem isOpLimitAtZero_baseChange (f : V →ₗ[k] W) :
    IsOpLimitAtZero (f.baseChange (RatFunc k)) f := fun v ↦
  baseChange_toEps f v ▸ hasLimitAtZero_toEps (f v)

/-- If `F` has operator limit `f₀` at `ε = 0` and `x` has vector limit `x₀` at `ε = 0`, then `F x`
has vector limit `f₀ x₀` at `ε = 0`. -/
theorem IsOpLimitAtZero.apply_hasLimitAtZero {F : EpsSpace k V →ₗ[RatFunc k] EpsSpace k W}
    {f₀ : V →ₗ[k] W} (hF : IsOpLimitAtZero F f₀) {x : EpsSpace k V} {x₀ : V}
    (hx : HasLimitAtZero x x₀) : HasLimitAtZero (F x) (f₀ x₀) := by
  obtain ⟨w, rfl, rfl⟩ := hx
  induction w using TensorProduct.inductionOn with
  | tmul s v =>
    have hsmul : LinearMap.rTensor V (regularAtZeroSubring k).val.toLinearMap (s ⊗ₜ[k] v) =
        s.1 • toEps k v := by rw [smul_toEps]; rfl
    rw [hsmul, F.map_smul]; simpa using (hF v).smul_ratFunc s.2
  | add w₁ w₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
theorem IsOpLimitAtZero.comp {G : EpsSpace k V →ₗ[RatFunc k] EpsSpace k W} {g₀ : V →ₗ[k] W}
    {F : EpsSpace k U →ₗ[RatFunc k] EpsSpace k V} {f₀ : U →ₗ[k] V}
    (hG : IsOpLimitAtZero G g₀) (hF : IsOpLimitAtZero F f₀) :
    IsOpLimitAtZero (G.comp F) (g₀.comp f₀) := fun u ↦ hG.apply_hasLimitAtZero (hF u)

/-- Any `RatFunc k`-linear endomorphism `Q` of `EpsSpace k V` over a finite-dimensional `k`-vector
space `V` satisfying `Q = id + O(ε)` is invertible, and its inverse also satisfies
`Q⁻¹ = id + O(ε)`. -/
theorem exists_linearEquiv_of_isOpLimitAtZero_id [FiniteDimensional k V]
    {Q : EpsSpace k V →ₗ[RatFunc k] EpsSpace k V} (hQ : IsOpLimitAtZero Q LinearMap.id) :
    ∃ Qequiv : EpsSpace k V ≃ₗ[RatFunc k] EpsSpace k V,
      Qequiv.toLinearMap = Q ∧ IsOpLimitAtZero Qequiv.symm.toLinearMap LinearMap.id := by
  classical
  let b := Module.finBasis k V
  let b' := b.baseChange (RatFunc k)
  let M := LinearMap.toMatrix b' b' Q
  have hQ_col : ∀ j, HasLimitAtZero (∑ i, M i j • toEps k (b i)) (b j) := fun j ↦ by
    have hcol : Q (toEps k (b j)) = ∑ i, M i j • toEps k (b i) := by
      calc Q (toEps k (b j)) = Matrix.toLin b' b' M (b' j) := by simp [b', M]
        _ = ∑ i, M i j • toEps k (b i) := by rw [Matrix.toLin_self]; simp [b']
    exact hcol ▸ hQ (b j)
  have hM_reg : ∀ i j, IsRegularAtZero (M i j) :=
    fun i j ↦ ((hasLimitAtZero_basis_sum_iff b).mp (hQ_col j)).1 i
  have hM_eval : ∀ i j, evalAtZero (M i j) = (1 : Matrix _ _ k) i j := fun i j ↦ by
    have hsum := ((hasLimitAtZero_basis_sum_iff b).mp (hQ_col j)).2
    let proj : V →ₗ[k] k := (Finsupp.lapply i).comp b.repr.toLinearMap
    simpa [proj, Finsupp.single_apply, Matrix.one_apply, eq_comm] using (congrArg proj hsum).symm
  let M₀ : Matrix _ _ (regularAtZeroSubring k) := Matrix.of fun i j ↦ ⟨M i j, hM_reg i j⟩
  let valHom : regularAtZeroSubring k →+* RatFunc k := (regularAtZeroSubring k).val.toRingHom
  let evHom : regularAtZeroSubring k →+* k := (evalAtZeroAlgHom k).toRingHom
  have hM₀_val : M₀.map valHom = M := by ext i j; rfl
  have hM₀_ev : M₀.map evHom = 1 := by ext i j; exact hM_eval i j
  have hdet_ev : evalAtZero M₀.det.1 = 1 := by
    change evHom M₀.det = 1; rw [evHom.map_det M₀, RingHom.mapMatrix_apply, hM₀_ev, Matrix.det_one]
  have hdet_ne : evalAtZero M₀.det.1 ≠ 0 := hdet_ev ▸ one_ne_zero
  have hdet_nz : M₀.det.1 ≠ 0 := ne_zero_of_evalAtZero_ne_zero hdet_ne
  have hdet_unit : IsUnit M₀.det :=
    ⟨⟨M₀.det, ⟨(M₀.det.1)⁻¹, M₀.det.2.inv hdet_ne⟩,
      Subtype.ext (mul_inv_cancel₀ hdet_nz), Subtype.ext (inv_mul_cancel₀ hdet_nz)⟩, rfl⟩
  let N₀ := M₀⁻¹
  have hM₀N₀ : M₀ * N₀ = 1 := Matrix.mul_nonsing_inv M₀ hdet_unit
  have hN₀M₀ : N₀ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ hdet_unit
  let N := N₀.map valHom
  have hMN : M * N = 1 := by
    rw [← hM₀_val, ← Matrix.map_mul, hM₀N₀, Matrix.map_one valHom (map_zero _) (map_one _)]
  have hNM : N * M = 1 := by
    rw [← hM₀_val, ← Matrix.map_mul, hN₀M₀, Matrix.map_one valHom (map_zero _) (map_one _)]
  have hN₀_ev : N₀.map evHom = 1 := by
    have hmul := congrArg (Matrix.map · evHom) hM₀N₀
    rwa [Matrix.map_mul, hM₀_ev, Matrix.one_mul,
      Matrix.map_one evHom (map_zero _) (map_one _)] at hmul
  let Qinv := Matrix.toLin b' b' N
  have hQ_Qinv : Q.comp Qinv = LinearMap.id := by
    rw [← Matrix.toLin_toMatrix b' b' Q, ← Matrix.toLin_mul b' b' b', hMN, Matrix.toLin_one]
  have hQinv_Q : Qinv.comp Q = LinearMap.id := by
    rw [← Matrix.toLin_toMatrix b' b' Q, ← Matrix.toLin_mul b' b' b', hNM, Matrix.toLin_one]
  refine ⟨LinearEquiv.ofLinearMap Q Qinv hQ_Qinv hQinv_Q, rfl, fun v ↦ ?_⟩
  rw [← b.sum_repr v, map_sum, map_sum, LinearMap.id_apply]
  refine HasLimitAtZero.sum Finset.univ fun j _ ↦ ?_
  have hsmul : Qinv (toEps k (b.repr v j • b j)) = b.repr v j • Qinv (b' j) := by
    rw [(toEps k).map_smul, LinearMap.map_smul_of_tower]; simp [b']
  change HasLimitAtZero (Qinv (toEps k (b.repr v j • b j))) _
  rw [hsmul]
  refine HasLimitAtZero.smul_scalar (b.repr v j) ?_
  have hQinv_col : Qinv (b' j) = ∑ i, N i j • toEps k (b i) := by rw [Matrix.toLin_self]; simp [b']
  rw [hQinv_col, hasLimitAtZero_basis_sum_iff b]
  have hNev : ∀ i, evalAtZero (N i j) = (1 : Matrix _ _ k) i j := fun i ↦
    congrArg (fun A ↦ A i j) hN₀_ev
  exact ⟨fun i ↦ (N₀ i j).2, by simp [hNev, Matrix.one_apply]⟩

end EpsSpace

/-! ### Section 3: Rational curve selection over algebraically closed fields -/

section CurveSelection

private lemma dimensionLEOne_of_away_isField {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] {s : R} (hs0 : s ≠ 0)
    (hsm : s ∈ IsLocalRing.maximalIdeal R) (hField : IsField (Localization.Away s)) :
    Ring.DimensionLEOne R := by
  have hs_mem : ∀ (Q : Ideal R), Q.IsPrime → Q ≠ ⊥ → s ∈ Q := by
    intro Q hQ hQ0
    by_contra hsQ
    have hdisj : Disjoint (Submonoid.powers s : Set R) (Q : Set R) :=
      Set.disjoint_left.mpr fun x ⟨n, hn⟩ hxQ ↦
        hsQ (hQ.mem_of_pow_mem n (by simpa [← hn] using hxQ))
    let Q' : Ideal (Localization.Away s) := Ideal.map (algebraMap R (Localization.Away s)) Q
    have hQ'_prime : Q'.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) _ Q hQ hdisj
    have hQ'_bot : Q' = ⊥ := le_bot_iff.mp fun z hz ↦ by
      rw [Ideal.mem_bot]
      by_contra hz0
      obtain ⟨w, hw⟩ := hField.mul_inv_cancel hz0
      exact hQ'_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q' hz (isUnit_iff_exists_inv.mpr ⟨w, hw⟩))
    have hinj : Function.Injective (algebraMap R (Localization.Away s)) :=
      IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs0))
    have hQ_eq : Q = Q'.under R :=
      (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) _ hQ hdisj).symm
    exact hQ0 (by rw [hQ_eq, hQ'_bot]; exact Ideal.comap_bot_of_injective _ hinj)
  let mR := IsLocalRing.maximalIdeal R
  have hmR_min : mR ∈ (Ideal.span {s}).minimalPrimes := by
    by_contra hnot_min
    have hs_le : Ideal.span {s} ≤ mR := (Ideal.span_singleton_le_iff_mem (I := mR)).mpr hsm
    obtain ⟨P₀, hP₀_min, _⟩ := Ideal.exists_minimalPrimes_le hs_le
    have hfin : (Ideal.span {s}).minimalPrimes.Finite :=
      Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {s})
    have hnsub : ¬ ((mR : Set R) ⊆ ⋃ P ∈ (Ideal.span {s}).minimalPrimes, (P : Set R)) := by
      rwa [Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite hfin ⊥ ⊥
        (fun P hP _ _ ↦ hP.1.1) bot_ne_top bot_ne_top]
    obtain ⟨t, htmR, ht_not⟩ := Set.not_subset.mp hnsub
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at ht_not
    have ht0 : t ≠ 0 := fun h0 ↦ ht_not P₀ hP₀_min (h0 ▸ P₀.zero_mem)
    obtain ⟨Q, hQ_min, _⟩ :=
      Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem (I := mR)).mpr htmR)
    have hQ_prime : Q.IsPrime := hQ_min.1.1
    have htQ : t ∈ Q := hQ_min.1.2 (Ideal.subset_span (Set.mem_singleton t))
    have hQ_ne_bot : Q ≠ ⊥ := fun h ↦ ht0 (Ideal.mem_bot.mp (h ▸ htQ))
    have hsQ : s ∈ Q := hs_mem Q hQ_prime hQ_ne_bot
    obtain ⟨P, hP_min, hPQ⟩ :=
      Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem (I := Q)).mpr hsQ)
    have hP_prime : P.IsPrime := hP_min.1.1
    have hsP : s ∈ P := hP_min.1.2 (Ideal.subset_span (Set.mem_singleton s))
    have hP_pos : (⊥ : Ideal R) < P :=
      bot_lt_iff_ne_bot.mpr fun h ↦ hs0 (Ideal.mem_bot.mp (h ▸ hsP))
    have hQ_ht : Q.height ≤ (1 : ℕ) :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {t}) Q hQ_min
    have hPQ_eq : P = Q := by
      by_contra hne
      have hP1 : P.height < (1 : ℕ) :=
        (Ideal.height_le_iff.mp hQ_ht) P hP_prime (lt_of_le_of_ne hPQ hne)
      have hP0 : P.height ≤ (0 : ℕ) := Order.le_of_lt_add_one hP1
      have hbot_p : (⊥ : Ideal R).IsPrime :=
        ⟨bot_ne_top, fun {a b} hab ↦ by simpa using mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩
      exact absurd ((Ideal.height_le_iff.mp hP0) ⊥ hbot_p hP_pos) (by simp)
    exact ht_not P hP_min (hPQ_eq ▸ htQ)
  refine ⟨fun {Q} hQ0 hQ ↦ ?_⟩
  have hsQ : Ideal.span {s} ≤ Q :=
    (Ideal.span_singleton_le_iff_mem (I := Q)).mpr (hs_mem Q hQ hQ0)
  have hQmR : Q ≤ mR := IsLocalRing.le_maximalIdeal hQ.ne_top
  rw [le_antisymm hQmR (hmR_min.2 ⟨hQ, hsQ⟩ hQmR)]
  exact IsLocalRing.maximalIdeal.isMaximal R

private lemma dvr_poly_approx {k V : Type*} [Field k] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra k V] {π : V} (hπ : Irreducible π)
    (hres : ∀ y : V, ∃ c : k, y - algebraMap k V c ∈ IsLocalRing.maximalIdeal V) :
    ∀ (K : ℕ) (y : V), ∃ g : Polynomial k, π ^ K ∣ (y - Polynomial.aeval π g) := by
  have hmax : IsLocalRing.maximalIdeal V = Ideal.span {π} := hπ.maximalIdeal_eq
  intro K
  induction K with
  | zero => exact fun y ↦ ⟨0, by simp⟩
  | succ K ih =>
    intro y
    obtain ⟨c, hc⟩ := hres y
    rw [hmax, Ideal.mem_span_singleton] at hc
    obtain ⟨y', hy'⟩ := hc
    obtain ⟨g', z, hz⟩ := ih y'
    refine ⟨Polynomial.C c + Polynomial.X * g', z, ?_⟩
    rw [eq_add_of_sub_eq' hy', eq_add_of_sub_eq' hz, map_add, Polynomial.aeval_C, map_mul,
      Polynomial.aeval_X]
    ring

private lemma dvr_pow_dvd_aeval_iff {k V : Type*} [Field k] [CommRing V] [IsDomain V]
    [Algebra k V] {π : V} (hπ : Irreducible π) :
    ∀ (K : ℕ) (q : Polynomial k), π ^ K ∣ Polynomial.aeval π q ↔ Polynomial.X ^ K ∣ q := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    intro q
    have hroot : (q - Polynomial.C (q.eval 0)).IsRoot 0 := by simp
    obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    simp only [map_zero, sub_zero] at hq₁
    have hq_eq : q = Polynomial.C (q.eval 0) + Polynomial.X * q₁ := eq_add_of_sub_eq' hq₁
    refine ⟨fun hdvd ↦ ?_, ?_⟩
    · have hπ_dvd : π ∣ Polynomial.aeval π q :=
        (dvd_pow_self π (Nat.succ_ne_zero K)).trans hdvd
      rw [hq_eq, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X,
        dvd_add_left (dvd_mul_right π _)] at hπ_dvd
      have hq0 : q.eval 0 = 0 := by
        by_contra hne
        exact hπ.not_isUnit (isUnit_of_dvd_unit hπ_dvd ((Ne.isUnit hne).map (algebraMap k V)))
      have hq_mul : q = Polynomial.X * q₁ := by simpa [hq0] using hq_eq
      rw [hq_mul, map_mul, Polynomial.aeval_X, pow_succ',
        mul_dvd_mul_iff_left hπ.ne_zero, ih] at hdvd
      rw [hq_mul, pow_succ']
      exact mul_dvd_mul_left Polynomial.X hdvd
    · rintro ⟨r, rfl⟩
      exact ⟨Polynomial.aeval π r, by simp [map_mul, map_pow]⟩

private noncomputable def homogEval {k M A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (e d : ℕ) (t : A) (y : M → A) (F : MvPolynomial M k) : A :=
  ∑ μ ∈ F.support, algebraMap k A (F.coeff μ) * t ^ (e * d - e * (μ.sum fun _ n ↦ n)) *
    ∏ m ∈ μ.support, y m ^ μ m

private lemma map_homogEval {k M A A' : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] (φ : A →ₐ[k] A') (e d : ℕ) (t : A) (y : M → A)
    (F : MvPolynomial M k) :
    φ (homogEval e d t y F) = homogEval e d (φ t) (fun m ↦ φ (y m)) F := by
  simp [homogEval, map_sum, map_mul, map_pow, map_prod, AlgHom.commutes]

private lemma homogEval_sub_mem_ideal {k M A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (I : Ideal A) (e d : ℕ) (t : A) {y₁ y₂ : M → A} (hy : ∀ m, y₁ m - y₂ m ∈ I)
    (F : MvPolynomial M k) : homogEval e d t y₁ F - homogEval e d t y₂ F ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  change Ideal.Quotient.mkₐ k I (homogEval e d t y₁ F) =
    Ideal.Quotient.mkₐ k I (homogEval e d t y₂ F)
  have hmk : (fun m ↦ Ideal.Quotient.mkₐ k I (y₁ m)) = fun m ↦ Ideal.Quotient.mkₐ k I (y₂ m) :=
    funext fun m ↦ Ideal.Quotient.eq.mpr (hy m)
  rw [map_homogEval, map_homogEval, hmk]

private lemma homogEval_eq_pow_mul_aeval_div {k M L : Type*} [CommRing k] [Field L] [Algebra k L]
    (e d : ℕ) {t : L} (ht : t ≠ 0) (y : M → L) {F : MvPolynomial M k} (hdeg : F.totalDegree ≤ d) :
    homogEval e d t y F = t ^ (e * d) * MvPolynomial.aeval (fun m ↦ y m / t ^ e) F := by
  rw [homogEval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμ_le : e * (μ.sum fun _ n ↦ n) ≤ e * d :=
    Nat.mul_le_mul_left e ((MvPolynomial.le_totalDegree hμ).trans hdeg)
  have hprod : (∏ m ∈ μ.support, (y m / t ^ e) ^ μ m) =
      (∏ m ∈ μ.support, y m ^ μ m) / t ^ (e * (μ.sum fun _ n ↦ n)) := by
    calc ∏ m ∈ μ.support, (y m / t ^ e) ^ μ m
        = ∏ m ∈ μ.support, (y m ^ μ m / (t ^ e) ^ μ m) :=
            Finset.prod_congr rfl fun m _ ↦ div_pow _ _ _
      _ = (∏ m ∈ μ.support, y m ^ μ m) / ∏ m ∈ μ.support, (t ^ e) ^ μ m :=
            Finset.prod_div_distrib _ _
      _ = (∏ m ∈ μ.support, y m ^ μ m) / t ^ (e * (μ.sum fun _ n ↦ n)) := by
            congr 1
            calc ∏ m ∈ μ.support, (t ^ e) ^ μ m
                = ∏ m ∈ μ.support, t ^ (e * μ m) :=
                    Finset.prod_congr rfl fun m _ ↦ (pow_mul t e _).symm
              _ = t ^ (∑ m ∈ μ.support, e * μ m) := by
                    classical
                    induction μ.support using Finset.induction_on with
                    | empty => simp
                    | insert a s ha ih =>
                      simp [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
              _ = t ^ (e * (μ.sum fun _ n ↦ n)) := by rw [← Finset.mul_sum]; rfl
  have hpow : t ^ (e * d) =
      t ^ (e * d - e * (μ.sum fun _ n ↦ n)) * t ^ (e * (μ.sum fun _ n ↦ n)) := by
    rw [← pow_add, Nat.sub_add_cancel hμ_le]
  have ht_pow : t ^ (e * (μ.sum fun _ n ↦ n)) ≠ 0 := pow_ne_zero _ ht
  rw [hprod, hpow]
  field_simp [ht_pow]

private lemma dvr_residue_surjective {k R₀ C : Type*} [Field k] [IsAlgClosed k]
    [CommRing R₀] [IsLocalRing R₀] [Algebra k R₀] [CommRing C]
    [Algebra R₀ C] [Algebra.IsIntegral R₀ C] [Algebra k C] [IsScalarTower k R₀ C]
    (vSpec : IsDedekindDomain.HeightOneSpectrum C)
    (hn_comap : Ideal.comap (algebraMap R₀ C) vSpec.asIdeal = IsLocalRing.maximalIdeal R₀)
    (hR₀_mod : ∀ r : R₀, ∃ α : k, r - algebraMap k R₀ α ∈ IsLocalRing.maximalIdeal R₀) :
    ∀ y : Localization.AtPrime vSpec.asIdeal,
      ∃ c : k, y - algebraMap k (Localization.AtPrime vSpec.asIdeal) c ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime vSpec.asIdeal) := by
  let V := Localization.AtPrime vSpec.asIdeal
  let L := IsLocalRing.ResidueField V
  let qV : V →+* L := IsLocalRing.residue V
  let _ : Algebra k L := (qV.comp (algebraMap k V)).toAlgebra
  have hkL_inj : Function.Injective (algebraMap k L) := (algebraMap k L).injective
  have hR₀_L : ∀ r : R₀, ∃ α : k, qV (algebraMap C V (algebraMap R₀ C r)) = algebraMap k L α := by
    intro r
    obtain ⟨α, hα⟩ := hR₀_mod r
    refine ⟨α, ?_⟩
    have hn_mem : algebraMap R₀ C (r - algebraMap k R₀ α) ∈ vSpec.asIdeal := by
      rwa [← Ideal.mem_comap, hn_comap]
    have hmV_mem : algebraMap C V (algebraMap R₀ C (r - algebraMap k R₀ α)) ∈
        IsLocalRing.maximalIdeal V :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff V vSpec.asIdeal _).mpr hn_mem
    have hqV0 : qV (algebraMap C V (algebraMap R₀ C (r - algebraMap k R₀ α))) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hmV_mem
    rw [map_sub, map_sub, map_sub, sub_eq_zero] at hqV0
    rw [hqV0, ← IsScalarTower.algebraMap_apply k R₀ C, ← IsScalarTower.algebraMap_apply k C V]
    rfl
  let ρ_fn : R₀ → k := fun r ↦ (hR₀_L r).choose
  have hρ : ∀ r : R₀, algebraMap k L (ρ_fn r) = qV (algebraMap C V (algebraMap R₀ C r)) :=
    fun r ↦ ((hR₀_L r).choose_spec).symm
  let ρ : R₀ →+* k :=
    { toFun := ρ_fn
      map_one' := hkL_inj (by rw [hρ, map_one, map_one, map_one, map_one])
      map_mul' := fun x y ↦ hkL_inj (by rw [map_mul, hρ, hρ, hρ, map_mul, map_mul, map_mul])
      map_zero' := hkL_inj (by rw [hρ, map_zero, map_zero, map_zero, map_zero])
      map_add' := fun x y ↦ hkL_inj (by rw [map_add, hρ, hρ, hρ, map_add, map_add, map_add]) }
  have hC_k : ∀ c : C, ∃ α : k, qV (algebraMap C V c) = algebraMap k L α := fun c ↦ by
    obtain ⟨Pc, hPc_monic, hPc_eval⟩ := Algebra.IsIntegral.isIntegral (R := R₀) c
    have hQc_eval : Polynomial.aeval (qV (algebraMap C V c)) (Pc.map ρ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap k L).comp ρ = qV.comp ((algebraMap C V).comp (algebraMap R₀ C)) := by
        ext r; exact hρ r
      have hev := congrArg (fun x ↦ qV (algebraMap C V x)) hPc_eval
      rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, map_zero] at hev
      rwa [hcomp]
    have hint : IsIntegral k (qV (algebraMap C V c)) := ⟨Pc.map ρ, hPc_monic.map ρ, hQc_eval⟩
    have hq_lc : (minpoly k (qV (algebraMap C V c))).leadingCoeff = 1 := minpoly.monic hint
    have hdeg1 : (minpoly k (qV (algebraMap C V c))).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
    have haeval : Polynomial.aeval (qV (algebraMap C V c)) (minpoly k (qV (algebraMap C V c))) =
        0 := minpoly.aeval k _
    rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg1, hq_lc, map_one, one_mul, map_add,
      Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at haeval
    exact ⟨-(minpoly k (qV (algebraMap C V c))).coeff 0, by rw [map_neg]; exact haeval⟩
  intro y
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := IsLocalization.mk'_surjective vSpec.asIdeal.primeCompl y
  obtain ⟨α₁, hα₁⟩ := hC_k c₁
  obtain ⟨α₂, hα₂⟩ := hC_k c₂.1
  have hc₂_unit : IsUnit (algebraMap C V c₂.1) := IsLocalization.map_units V c₂
  have hα₂_ne : α₂ ≠ 0 := fun h0 ↦
    (IsLocalRing.notMem_maximalIdeal.mpr hc₂_unit)
      ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [hα₂, h0, map_zero]))
  refine ⟨α₁ / α₂, (IsLocalRing.residue_eq_zero_iff _).mp ?_⟩
  change qV (IsLocalization.mk' V c₁ c₂ - algebraMap k V (α₁ / α₂)) = 0
  rw [map_sub, sub_eq_zero]
  have hmk : qV (IsLocalization.mk' V c₁ c₂) * qV (algebraMap C V c₂.1) =
      qV (algebraMap C V c₁) := by rw [← map_mul, IsLocalization.mk'_spec]
  rw [hα₁, hα₂] at hmk
  change _ = algebraMap k L (α₁ / α₂)
  have hα₂L : algebraMap k L α₂ ≠ 0 := (map_ne_zero_iff (algebraMap k L) hkL_inj).mpr hα₂_ne
  rw [map_div₀, eq_div_iff hα₂L]
  exact hmk

private lemma exists_curve_from_dvr {k V B₀ M N : Type*} [Field k] [Finite M] [Finite N]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra k V]
    [Field B₀] [Algebra k B₀] [Algebra V B₀] [IsFractionRing V B₀] [IsScalarTower k V B₀]
    (hres : ∀ y : V, ∃ c : k, y - algebraMap k V c ∈ IsLocalRing.maximalIdeal V)
    (P : N → MvPolynomial M k) (b : M → B₀)
    (hb_val : ∀ i : N, ∃ v_i ∈ IsLocalRing.maximalIdeal V,
      MvPolynomial.aeval b (P i) = algebraMap V B₀ v_i) :
    ∃ x : M → RatFunc k,
      (∀ i : N, IsRegularAtZero (MvPolynomial.aeval x (P i))) ∧
      (∀ i : N, evalAtZero (MvPolynomial.aeval x (P i)) = 0) := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite N
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπ_B₀_ne : algebraMap V B₀ π ≠ 0 :=
    (map_ne_zero_iff (algebraMap V B₀) (IsFractionRing.injective V B₀)).mpr hπ.ne_zero
  have hb_frac : ∀ m : M, ∃ (em : ℕ) (gm : V),
      b m * (algebraMap V B₀ π) ^ em = algebraMap V B₀ gm := fun m ↦ by
    obtain ⟨⟨num_m, den_m⟩, hden_m⟩ := IsLocalization.surj (nonZeroDivisors V) (b m)
    obtain ⟨em, um, hden_eq⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero den_m.2) hπ
    refine ⟨em, ↑um⁻¹ * num_m, ((um.isUnit).map (algebraMap V B₀)).mul_left_cancel ?_⟩
    calc algebraMap V B₀ ↑um * (b m * algebraMap V B₀ π ^ em)
        = algebraMap V B₀ (↑um * π ^ em) * b m := by rw [map_mul, map_pow]; ring
      _ = algebraMap V B₀ den_m.1 * b m := by rw [← hden_eq]
      _ = algebraMap V B₀ num_m := by rw [mul_comm, hden_m]
      _ = algebraMap V B₀ ↑um * algebraMap V B₀ (↑um⁻¹ * num_m) := by
          rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  let em_fn : M → ℕ := fun m ↦ (hb_frac m).choose
  let gm_fn : M → V := fun m ↦ (hb_frac m).choose_spec.choose
  let e : ℕ := Finset.univ.sup em_fn
  let g : M → V := fun m ↦ gm_fn m * π ^ (e - em_fn m)
  have hg_div : ∀ m : M, b m = algebraMap V B₀ (g m) / (algebraMap V B₀ π) ^ e := fun m ↦ by
    have hle : em_fn m ≤ e := Finset.le_sup (f := em_fn) (Finset.mem_univ m)
    rw [eq_div_iff (pow_ne_zero e hπ_B₀_ne)]
    calc b m * algebraMap V B₀ π ^ e
        = (b m * algebraMap V B₀ π ^ em_fn m) * algebraMap V B₀ π ^ (e - em_fn m) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
      _ = algebraMap V B₀ (gm_fn m) * algebraMap V B₀ π ^ (e - em_fn m) := by
            rw [(hb_frac m).choose_spec.choose_spec]
      _ = algebraMap V B₀ (g m) := by simp [g]
  let d : ℕ := Finset.univ.sup fun i : N ↦ (P i).totalDegree
  let gtilde : M → Polynomial k := fun m ↦ (dvr_poly_approx hπ hres (e * d + 1) (g m)).choose
  have hgtilde_dvd : ∀ m : M, π ^ (e * d + 1) ∣ (g m - Polynomial.aeval π (gtilde m)) :=
    fun m ↦ (dvr_poly_approx hπ hres (e * d + 1) (g m)).choose_spec
  let x : M → RatFunc k := fun m ↦
    algebraMap (Polynomial k) (RatFunc k) (gtilde m) / (RatFunc.X : RatFunc k) ^ e
  have haeval_mul_X : ∀ i : N, ∃ Ri : Polynomial k,
      MvPolynomial.aeval x (P i) = RatFunc.X * algebraMap (Polynomial k) (RatFunc k) Ri := by
    intro i
    have hdeg_i : (P i).totalDegree ≤ d :=
      Finset.le_sup (f := fun j : N ↦ (P j).totalDegree) (Finset.mem_univ i)
    have hX_dvd : Polynomial.X ^ (e * d + 1) ∣ homogEval e d Polynomial.X gtilde (P i) := by
      rw [← dvr_pow_dvd_aeval_iff hπ (e * d + 1)]
      have hmap_ev : Polynomial.aeval π (homogEval e d Polynomial.X gtilde (P i)) =
          homogEval e d π (fun m ↦ Polynomial.aeval π (gtilde m)) (P i) := by
        simpa using map_homogEval (Polynomial.aeval π) e d Polynomial.X gtilde (P i)
      rw [hmap_ev]
      obtain ⟨v_i, hv_i_mV, haeval_b⟩ := hb_val i
      obtain ⟨u_vi, hu_vi⟩ : π ∣ v_i := by
        rwa [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hv_i_mV
      have hhomog_B₀ : algebraMap V B₀ (homogEval e d π g (P i)) =
          algebraMap V B₀ (π ^ (e * d) * v_i) := by
        have h1 := map_homogEval (IsScalarTower.toAlgHom k V B₀) e d π g (P i)
        have h2 := homogEval_eq_pow_mul_aeval_div e d hπ_B₀_ne
          (fun m ↦ algebraMap V B₀ (g m)) hdeg_i
        have hfun : (fun m ↦ algebraMap V B₀ (g m) / algebraMap V B₀ π ^ e) = b :=
          funext fun m ↦ (hg_div m).symm
        rw [hfun, haeval_b] at h2
        exact (h1.trans h2).trans (by rw [map_mul, map_pow])
      have hhomog_V : homogEval e d π g (P i) = π ^ (e * d) * v_i :=
        IsFractionRing.injective V B₀ hhomog_B₀
      have hdvd_g : π ^ (e * d + 1) ∣ homogEval e d π g (P i) :=
        ⟨u_vi, by rw [hhomog_V, hu_vi, pow_succ]; ring⟩
      have hdvd_diff : π ^ (e * d + 1) ∣
          (homogEval e d π g (P i) -
            homogEval e d π (fun m ↦ Polynomial.aeval π (gtilde m)) (P i)) := by
        rw [← Ideal.mem_span_singleton]
        exact homogEval_sub_mem_ideal (Ideal.span {π ^ (e * d + 1)}) e d π
          (fun m ↦ Ideal.mem_span_singleton.mpr (hgtilde_dvd m)) (P i)
      exact sub_sub_self (homogEval e d π g (P i))
        (homogEval e d π (fun m ↦ Polynomial.aeval π (gtilde m)) (P i)) ▸ dvd_sub hdvd_g hdvd_diff
    obtain ⟨Ri, hRi⟩ := hX_dvd
    have hrat := homogEval_eq_pow_mul_aeval_div e d (RatFunc.X_ne_zero (K := k))
      (fun m ↦ algebraMap (Polynomial k) (RatFunc k) (gtilde m)) hdeg_i
    have hmap_rat : algebraMap (Polynomial k) (RatFunc k)
        (homogEval e d Polynomial.X gtilde (P i)) =
        homogEval e d (RatFunc.X : RatFunc k)
          (fun m ↦ algebraMap (Polynomial k) (RatFunc k) (gtilde m)) (P i) := by
      simpa using map_homogEval (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))
        e d Polynomial.X gtilde (P i)
    have hmul_eq : (RatFunc.X : RatFunc k) ^ (e * d) * MvPolynomial.aeval x (P i) =
        (RatFunc.X : RatFunc k) ^ (e * d) *
          (RatFunc.X * algebraMap (Polynomial k) (RatFunc k) Ri) := by
      rw [← hrat, ← hmap_rat, hRi, map_mul, map_pow, RatFunc.algebraMap_X, pow_succ, mul_assoc]
    exact ⟨Ri, mul_left_cancel₀ (pow_ne_zero (e * d) RatFunc.X_ne_zero) hmul_eq⟩
  refine ⟨x, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨Ri, hRi⟩ := haeval_mul_X i
    exact hRi ▸ isRegularAtZero_X.mul (isRegularAtZero_algebraMap Ri)
  · obtain ⟨Ri, hRi⟩ := haeval_mul_X i
    rw [hRi, evalAtZero_mul isRegularAtZero_X (isRegularAtZero_algebraMap Ri), evalAtZero_X,
      zero_mul]

private lemma exists_curve_from_local_domain {k R₀ B₀ M N : Type*} [Field k] [IsAlgClosed k]
    [Finite M] [Finite N] [CommRing R₀] [IsDomain R₀] [IsNoetherianRing R₀] [IsLocalRing R₀]
    [Algebra k R₀] [Field B₀] [Algebra k B₀] [Algebra R₀ B₀] [IsScalarTower k R₀ B₀]
    (hinj_R₀ : Function.Injective (algebraMap R₀ B₀))
    (hm_ne_bot : IsLocalRing.maximalIdeal R₀ ≠ ⊥)
    (hR₀_mod : ∀ r : R₀, ∃ α : k, r - algebraMap k R₀ α ∈ IsLocalRing.maximalIdeal R₀)
    (b : M → B₀) (hadj_R₀ : Algebra.adjoin R₀ (Set.range b) = ⊤)
    (P : N → MvPolynomial M k)
    (hb_val : ∀ i : N, ∃ r_i ∈ IsLocalRing.maximalIdeal R₀,
      MvPolynomial.aeval b (P i) = algebraMap R₀ B₀ r_i) :
    ∃ x : M → RatFunc k,
      (∀ i : N, IsRegularAtZero (MvPolynomial.aeval x (P i))) ∧
      (∀ i : N, evalAtZero (MvPolynomial.aeval x (P i)) = 0) := by
  classical
  let := Fintype.ofFinite M
  let K₀ := FractionRing R₀
  have hR₀_units : ∀ y : nonZeroDivisors R₀, IsUnit (algebraMap R₀ B₀ y) := fun y ↦
    ((map_ne_zero_iff (algebraMap R₀ B₀) hinj_R₀).mpr (nonZeroDivisors.ne_zero y.2)).isUnit
  let : Algebra K₀ B₀ := (IsLocalization.lift hR₀_units).toAlgebra
  have : IsScalarTower R₀ K₀ B₀ :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq hR₀_units r).symm
  have : Algebra.FiniteType K₀ B₀ := by
    refine ⟨Finset.univ.image b, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin R₀ (Set.range b) :=
      hadj_R₀ ▸ (show z ∈ (⊤ : Subalgebra R₀ B₀) from trivial)
    exact Algebra.adjoin_induction (fun x hx ↦ Algebra.subset_adjoin hx)
      (fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R₀ K₀ B₀]
        exact Subalgebra.algebraMap_mem (Algebra.adjoin K₀ (Set.range b)) _)
      (fun _ _ _ _ hx hy ↦ add_mem hx hy) (fun _ _ _ _ hx hy ↦ mul_mem hx hy) hz
  have : Module.Finite K₀ B₀ := finite_of_finite_type_of_isJacobsonRing K₀ B₀
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne_bot
  have : Algebra.IsAlgebraic R₀ K₀ := ⟨fun z ↦ by
    obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R₀) z
    refine ⟨Polynomial.C u.1 * Polynomial.X - Polynomial.C r, fun h0 ↦ ?_, ?_⟩
    · exact nonZeroDivisors.ne_zero u.2 (by simpa using congrArg (fun Q ↦ Q.coeff 1) h0)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change algebraMap R₀ K₀ u.1 * IsLocalization.mk' K₀ r u - algebraMap R₀ K₀ r = 0
      rw [IsLocalization.mk'_spec', sub_self]⟩
  have : Algebra.IsAlgebraic K₀ B₀ := Algebra.IsAlgebraic.of_finite K₀ B₀
  have : Algebra.IsAlgebraic R₀ B₀ := Algebra.IsAlgebraic.trans R₀ K₀ B₀
  obtain ⟨d, hd0, hd_int⟩ := Algebra.IsAlgebraic.exists_integral_multiples R₀ (Finset.univ.image b)
  let s : R₀ := s₀ * d
  have hs0 : s ≠ 0 := mul_ne_zero hs₀_ne hd0
  have hsm : s ∈ IsLocalRing.maximalIdeal R₀ := Ideal.mul_mem_right d _ hs₀_mem
  have hFieldRs : IsField (Localization.Away s) := by
    let Rs := Localization.Away s
    have : IsDomain Rs := IsLocalization.isDomain_of_le_nonZeroDivisors Rs
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs0))
    have hs_unit : IsUnit (algebraMap R₀ B₀ s) :=
      ((map_ne_zero_iff (algebraMap R₀ B₀) hinj_R₀).mpr hs0).isUnit
    let : Algebra Rs B₀ := (IsLocalization.Away.lift s hs_unit).toAlgebra
    have : IsScalarTower R₀ Rs B₀ :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.Away.lift_eq s hs_unit r).symm
    have hinj_Rs : Function.Injective (algebraMap Rs B₀) := by
      rw [RingHom.injective_iff_ker_eq_bot]
      refine le_bot_iff.mp fun z hz ↦ ?_
      obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) z
      rw [RingHom.mem_ker] at hz
      have hr0 : algebraMap R₀ B₀ r = 0 := by
        rw [IsScalarTower.algebraMap_apply R₀ Rs B₀, ← IsLocalization.mk'_spec' Rs r u, map_mul,
          hz, mul_zero]
      rw [(map_eq_zero_iff _ hinj_R₀).mp hr0, IsLocalization.mk'_zero, Ideal.mem_bot]
    have hb_int : ∀ m : M, IsIntegral Rs (b m) := fun m ↦ by
      have hdm : IsIntegral R₀ (d • b m) :=
        hd_int (b m) (Finset.mem_image_of_mem b (Finset.mem_univ m))
      have hsm_Rs : IsIntegral Rs (s • b m) :=
        (show IsIntegral R₀ (s • b m) from mul_smul s₀ d (b m) ▸ hdm.smul s₀).tower_top
      obtain ⟨us, hus⟩ := IsLocalization.Away.algebraMap_isUnit (S := Rs) s
      have heq : b m = (↑us⁻¹ : Rs) • (s • b m) := by
        rw [← IsScalarTower.algebraMap_smul Rs s (b m), ← hus, smul_smul, Units.inv_mul, one_smul]
      exact heq ▸ hsm_Rs.smul (↑us⁻¹ : Rs)
    have : Algebra.IsIntegral Rs B₀ := ⟨fun z ↦ by
      have hz : z ∈ Algebra.adjoin R₀ (Set.range b) :=
        hadj_R₀ ▸ (show z ∈ (⊤ : Subalgebra R₀ B₀) from trivial)
      exact Algebra.adjoin_induction (fun x ⟨m, hm⟩ ↦ hm ▸ hb_int m)
        (fun r ↦ by rw [IsScalarTower.algebraMap_apply R₀ Rs B₀]; exact isIntegral_algebraMap)
        (fun _ _ _ _ hx hy ↦ hx.add hy) (fun _ _ _ _ hx hy ↦ hx.mul hy) hz⟩
    exact isField_of_isIntegral_of_isField hinj_Rs (Field.toIsField B₀)
  have : Ring.DimensionLEOne R₀ := dimensionLEOne_of_away_isField hs0 hsm hFieldRs
  let C := integralClosure R₀ B₀
  have : IsFractionRing C B₀ := integralClosure.isFractionRing_of_finite_extension K₀ B₀
  have : IsDedekindDomain C := (isDedekindDomain_iff (A := C) B₀).mpr
    ⟨inferInstance, TauCeti.integralClosure.isNoetherianRing K₀,
      Ring.DimensionLEOne.integralClosure R₀ B₀, fun hx ↦ (isIntegrallyClosed_iff B₀).mp
        (integralClosure.isIntegrallyClosedOfFiniteExtension K₀) hx⟩
  have hinj_RC : Function.Injective (algebraMap R₀ C) :=
    fun x y h ↦ hinj_R₀ (congrArg Subtype.val h)
  have hker_RC : RingHom.ker (algebraMap R₀ C) ≤ IsLocalRing.maximalIdeal R₀ := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj_RC]; exact bot_le
  obtain ⟨n, hn_max, hn_comap⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) (IsLocalRing.maximalIdeal R₀) hker_RC
  have hn_ne_bot : n ≠ ⊥ := by
    intro hbot; subst hbot
    change Ideal.comap (algebraMap R₀ C) ⊥ = _ at hn_comap
    rw [Ideal.comap_bot_of_injective _ hinj_RC] at hn_comap
    exact hm_ne_bot hn_comap.symm
  let vSpec : IsDedekindDomain.HeightOneSpectrum C := ⟨n, hn_max.isPrime, hn_ne_bot⟩
  let V := Localization.AtPrime vSpec.asIdeal
  have : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C vSpec.ne_bot V
  let : Algebra k C := ((algebraMap R₀ C).comp (algebraMap k R₀)).toAlgebra
  have : IsScalarTower k R₀ C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k C V := IsScalarTower.of_algebraMap_eq' rfl
  have hkB₀_eq : ∀ c : k, algebraMap V B₀ (algebraMap k V c) = algebraMap k B₀ c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k C V, ← IsScalarTower.algebraMap_apply C V B₀]
    exact IsScalarTower.algebraMap_apply k R₀ B₀ c ▸ rfl
  have : IsScalarTower k V B₀ := IsScalarTower.of_algebraMap_eq fun c ↦ (hkB₀_eq c).symm
  refine exists_curve_from_dvr (dvr_residue_surjective vSpec hn_comap hR₀_mod) P b fun i ↦ ?_
  obtain ⟨r_i, hr_i_mR, haeval_i⟩ := hb_val i
  have hc_i_n : algebraMap R₀ C r_i ∈ vSpec.asIdeal := by
    change r_i ∈ n.under R₀; rwa [hn_comap]
  refine ⟨algebraMap C V (algebraMap R₀ C r_i),
    (IsLocalization.AtPrime.to_map_mem_maximal_iff V vSpec.asIdeal _).mpr hc_i_n, ?_⟩
  rw [haeval_i, ← IsScalarTower.algebraMap_apply C V B₀]; rfl

private lemma isField_localization_of_bot_of_disjoint {B : Type*} [CommRing B] [IsDomain B]
    {T : Submonoid B} (hT : T ≤ nonZeroDivisors B)
    (hbot : ∀ Q : Ideal B, Q.IsPrime → Disjoint (T : Set B) (Q : Set B) → Q = ⊥) :
    IsField (Localization T) := by
  let B₀ := Localization T
  have : IsDomain B₀ := IsLocalization.isDomain_localization hT
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ isUnit_iff_exists_inv.mp ?_⟩
  by_contra hnu
  obtain ⟨M₀, hM₀, hxM₀⟩ :=
    Ideal.exists_le_maximal (Ideal.span ({x} : Set B₀)) (by rwa [Ne, Ideal.span_singleton_eq_top])
  have : M₀.IsPrime := hM₀.isPrime
  have hdisj : Disjoint (T : Set B) (M₀.under B : Set B) :=
    Set.disjoint_left.mpr fun t ht htM₀ ↦
      hM₀.ne_top (Ideal.eq_top_of_isUnit_mem M₀ htM₀ (IsLocalization.map_units B₀ ⟨t, ht⟩))
  have hM₀_bot : M₀ = ⊥ := by
    rw [← IsLocalization.map_under T B₀ M₀, hbot (M₀.under B) (Ideal.IsPrime.under B M₀) hdisj,
      Ideal.map_bot]
  exact hx (Ideal.mem_bot.mp (hM₀_bot ▸ hxM₀ (Ideal.subset_span (Set.mem_singleton x))))

private theorem exists_ratFunc_curve_zero {k : Type*} [Field k] [IsAlgClosed k]
    {M N : Type*} [Finite M] [Finite N] (P : N → MvPolynomial M k)
    (h0_cl : (0 : N → k) ∈ MvPolynomial.zariskiClosure k
      (Set.range fun (x : M → k) (i : N) ↦ MvPolynomial.aeval x (P i)))
    (h0_nmem : (0 : N → k) ∉ Set.range fun (x : M → k) (i : N) ↦ MvPolynomial.aeval x (P i)) :
    ∃ x : M → RatFunc k,
      (∀ i : N, IsRegularAtZero (MvPolynomial.aeval x (P i))) ∧
      (∀ i : N, evalAtZero (MvPolynomial.aeval x (P i)) = 0) := by
  classical
  let φ : MvPolynomial N k →ₐ[k] MvPolynomial M k := MvPolynomial.bind₁ P
  let ev0 : MvPolynomial N k →ₐ[k] k := MvPolynomial.aeval (0 : N → k)
  let m₀ : Ideal (MvPolynomial N k) := RingHom.ker ev0.toRingHom
  have hker_le : RingHom.ker φ.toRingHom ≤ m₀ := fun Q hQ ↦
    (MvPolynomial.mem_zariskiClosure_iff.mp h0_cl) Q <| by
      rintro _ ⟨x, rfl⟩; have hφQ : φ Q = 0 := hQ
      rw [← MvPolynomial.aeval_bind₁ x P Q, show MvPolynomial.bind₁ P Q = 0 from hφQ, map_zero]
  have hker_lt : RingHom.ker φ.toRingHom < m₀ :=
    lt_of_le_of_ne hker_le fun heq ↦ h0_nmem ⟨0, funext fun i ↦ by
      have hXi : MvPolynomial.X i ∈ m₀ := by change ev0 (MvPolynomial.X i) = 0; simp [ev0]
      rw [← heq] at hXi; have hPi : P i = 0 := by simpa [φ] using hXi
      simp [hPi]⟩
  let S : Set (Ideal (MvPolynomial M k)) := {q | q.IsPrime ∧ Ideal.comap φ.toRingHom q < m₀}
  have hbot_S : (⊥ : Ideal (MvPolynomial M k)) ∈ S :=
    ⟨⟨bot_ne_top, fun {a b} hab ↦ by simpa using mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩,
      by rwa [← RingHom.ker_eq_comap_bot]⟩
  obtain ⟨q : Ideal (MvPolynomial M k), ⟨hq_prime, hp_lt⟩, hq_max⟩ :=
    (set_has_maximal_iff_noetherian.mpr inferInstance) S ⟨⊥, hbot_S⟩
  let p : Ideal (MvPolynomial N k) := Ideal.comap φ.toRingHom q
  have : p.IsPrime := hq_prime.comap φ.toRingHom
  let A₁ := MvPolynomial N k ⧸ p
  let B := MvPolynomial M k ⧸ q
  let j : A₁ →ₐ[k] B := Ideal.Quotient.liftₐ p ((Ideal.Quotient.mkₐ k q).comp φ) fun a ha ↦
    show Ideal.Quotient.mk q (φ a) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hj_inj : Function.Injective j := injective_iff_map_eq_zero _ |>.mpr fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk q (φ a) = 0 at hx
    exact (Ideal.Quotient.eq_zero_iff_mem (I := p)).mpr
      ((Ideal.Quotient.eq_zero_iff_mem (I := q)).mp hx)
  let ev₁ : A₁ →ₐ[k] k := Ideal.Quotient.liftₐ p ev0 fun a ha ↦ hp_lt.le ha
  let m₁ : Ideal A₁ := RingHom.ker ev₁.toRingHom
  have hm₁_max : m₁.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev₁.toRingHom fun c ↦ ⟨algebraMap k A₁ c, ev₁.commutes c⟩
  have : m₁.IsPrime := hm₁_max.isPrime
  have hm₁_ne_bot : m₁ ≠ ⊥ := fun hbot ↦ hp_lt.ne <| by
    calc p = Ideal.comap (Ideal.Quotient.mk p) ⊥ := by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      _ = m₀ := by rw [← hbot]; rfl
  have hno_over : ∀ (Q : Ideal B), Q.IsPrime → Ideal.comap j.toRingHom Q ≠ m₁ :=
    fun Q hQ hcomap ↦ by
      let Qtilde : Ideal (MvPolynomial M k) := Ideal.comap (Ideal.Quotient.mk q) Q
      obtain ⟨Mmax, hMmax, hle_Mmax⟩ :=
        Ideal.exists_le_maximal Qtilde (hQ.comap (Ideal.Quotient.mk q)).ne_top
      obtain ⟨x₀, hx₀⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hMmax
      refine h0_nmem ⟨x₀, funext fun i ↦ ?_⟩
      have hXi_m₁ : Ideal.Quotient.mk p (MvPolynomial.X i) ∈ m₁ := by
        change ev0 (MvPolynomial.X i) = 0; simp [ev0]
      rw [← hcomap] at hXi_m₁
      have hjX : j (Ideal.Quotient.mk p (MvPolynomial.X i)) = Ideal.Quotient.mk q (P i) := by
        change Ideal.Quotient.mk q (φ (MvPolynomial.X i)) = _; simp [φ]
      have hPi_Qt : P i ∈ Qtilde := by change Ideal.Quotient.mk q (P i) ∈ Q; exact hjX ▸ hXi_m₁
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x₀ (P i)).mp (hx₀ ▸ hle_Mmax hPi_Qt)
  let T : Submonoid B := Submonoid.map j.toMonoidHom m₁.primeCompl
  have hT_nzd : T ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun hja ↦
      ha (((map_eq_zero_iff j hj_inj).mp hja) ▸ m₁.zero_mem)
  let B₀ := Localization T
  have : IsDomain B := (Ideal.Quotient.isDomain_iff_prime q).mpr hq_prime
  have hFieldB₀ : IsField B₀ := isField_localization_of_bot_of_disjoint hT_nzd fun Q hQ hdisj ↦ by
    have hQj_le : Ideal.comap j.toRingHom Q ≤ m₁ := fun a ha ↦ by_contra fun ham₁ ↦
      Set.disjoint_left.mp hdisj
        (Submonoid.mem_map_of_mem j.toMonoidHom (show a ∈ m₁.primeCompl from ham₁)) ha
    have hQj_lt : Ideal.comap j.toRingHom Q < m₁ := lt_of_le_of_ne hQj_le (hno_over Q hQ)
    let q' : Ideal (MvPolynomial M k) := Ideal.comap (Ideal.Quotient.mk q) Q
    have hq'_S : q' ∈ S := by
      refine ⟨hQ.comap _, ?_⟩
      have hcomap_eq : Ideal.comap φ.toRingHom q' =
          Ideal.comap (Ideal.Quotient.mk p) (Ideal.comap j.toRingHom Q) := rfl
      rw [hcomap_eq]
      refine lt_of_le_of_ne (Ideal.comap_mono hQj_lt.le) fun heq ↦
        hQj_lt.ne <| le_antisymm hQj_lt.le fun y hy ↦ ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have ha : a ∈ m₀ := hy; rw [← heq] at ha; exact ha
    have hq_le_q' : q ≤ q' := fun f hf ↦ by
      change Ideal.Quotient.mk q f ∈ Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]; exact Q.zero_mem
    have hq'_eq : q' = q := le_antisymm
      (by_contra fun hne ↦ hq_max q' hq'_S (lt_of_le_of_ne hq_le_q' fun h ↦ hne (h ▸ le_rfl)))
      hq_le_q'
    refine le_bot_iff.mp fun y hy ↦ ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hq'_eq ▸ hy))
  let : Field B₀ := hFieldB₀.toField
  let R₀ := Localization.AtPrime m₁
  let jB₀ : A₁ →ₐ[k] B₀ := (IsScalarTower.toAlgHom k B B₀).comp j
  have hjB₀_units : ∀ y : m₁.primeCompl, IsUnit (jB₀.toRingHom y) := fun y ↦
    IsLocalization.map_units B₀ ⟨j y.1, Submonoid.mem_map_of_mem j.toMonoidHom y.2⟩
  let : Algebra R₀ B₀ := (IsLocalization.lift hjB₀_units).toAlgebra
  have hi₀_alg : ∀ a : A₁, algebraMap R₀ B₀ (algebraMap A₁ R₀ a) = jB₀ a :=
    IsLocalization.lift_eq hjB₀_units
  have : IsScalarTower k A₁ R₀ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k R₀ B₀ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k A₁ R₀, hi₀_alg]; exact (jB₀.commutes c).symm
  have hinj_jB₀ : Function.Injective jB₀ := (IsLocalization.injective B₀ hT_nzd).comp hj_inj
  have hinj_R₀ : Function.Injective (algebraMap R₀ B₀) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine le_bot_iff.mp fun z hz ↦ ?_
    obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq m₁.primeCompl z
    have hja : jB₀ a = 0 := by
      rw [← hi₀_alg, ← IsLocalization.mk'_spec R₀ a u, map_mul, RingHom.mem_ker.mp hz, zero_mul]
    rw [(map_eq_zero_iff jB₀ hinj_jB₀).mp hja, IsLocalization.mk'_zero, Ideal.mem_bot]
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm₁_ne_bot
  have hmR₀_ne_bot : IsLocalRing.maximalIdeal R₀ ≠ ⊥ := fun hbot ↦ ha₀_ne <| by
    have hm0 : algebraMap A₁ R₀ a₀ ∈ (⊥ : Ideal R₀) :=
      hbot ▸ (IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ m₁ a₀).mpr ha₀_mem
    exact (map_eq_zero_iff (algebraMap A₁ R₀)
      (IsLocalization.injective R₀ m₁.primeCompl_le_nonZeroDivisors)).mp (Ideal.mem_bot.mp hm0)
  have hR₀_mod : ∀ r : R₀, ∃ α : k, r - algebraMap k R₀ α ∈ IsLocalRing.maximalIdeal R₀ :=
    fun r ↦ by
    obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq m₁.primeCompl r
    let α : k := ev₁ a / ev₁ u.1
    refine ⟨α, (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units R₀ u)).mp ?_⟩
    have hdiff_m₁ : a - algebraMap k A₁ α * u.1 ∈ m₁ := by
      change ev₁ (a - algebraMap k A₁ α * u.1) = 0
      simp [α, div_mul_cancel₀ _ (show ev₁ u.1 ≠ 0 from u.2)]
    have hmul : algebraMap A₁ R₀ u.1 * (IsLocalization.mk' R₀ a u - algebraMap k R₀ α) =
        algebraMap A₁ R₀ (a - algebraMap k A₁ α * u.1) := by
      rw [mul_sub, IsLocalization.mk'_spec', map_sub, map_mul, mul_comm (algebraMap A₁ R₀ u.1),
        IsScalarTower.algebraMap_apply k A₁ R₀]
    exact hmul ▸ (IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ m₁ _).mpr hdiff_m₁
  let b : M → B₀ := fun m ↦ algebraMap B B₀ (Ideal.Quotient.mk q (MvPolynomial.X m))
  have hf_adjoin : ∀ f : MvPolynomial M k,
      algebraMap B B₀ (Ideal.Quotient.mk q f) ∈ Algebra.adjoin R₀ (Set.range b) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap B B₀ (Ideal.Quotient.mk q (MvPolynomial.C c)) =
          algebraMap R₀ B₀ (algebraMap k R₀ c) := by
        rw [← IsScalarTower.algebraMap_apply k R₀ B₀]; rfl
      exact hc ▸ Subalgebra.algebraMap_mem _ _
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add]; exact add_mem ih₁ ih₂
    | mul_X f₁ m ih => rw [map_mul, map_mul]; exact mul_mem ih (Algebra.subset_adjoin ⟨m, rfl⟩)
  have hadj_R₀ : Algebra.adjoin R₀ (Set.range b) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq T z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha, hja⟩ := t.2
    have ht_inv : IsLocalization.mk' B₀ (Ideal.Quotient.mk q f) t =
        algebraMap B B₀ (Ideal.Quotient.mk q f) *
          algebraMap R₀ B₀ (IsLocalization.mk' R₀ 1 ⟨a, ha⟩) := by
      refine (IsLocalization.map_units B₀ t).mul_left_cancel ?_
      have hta : algebraMap B B₀ t = algebraMap R₀ B₀ (algebraMap A₁ R₀ a) := by
        rw [hi₀_alg]; exact congrArg (algebraMap B B₀) hja.symm
      have ha_mk : algebraMap A₁ R₀ a * IsLocalization.mk' R₀ 1 ⟨a, ha⟩ = 1 := by
        simpa only [map_one] using IsLocalization.mk'_spec' R₀ 1 (⟨a, ha⟩ : m₁.primeCompl)
      rw [IsLocalization.mk'_spec', mul_left_comm, hta, ← map_mul, ha_mk, map_one, mul_one]
    exact ht_inv ▸ mul_mem (hf_adjoin f) (Subalgebra.algebraMap_mem _ _)
  refine exists_curve_from_local_domain hinj_R₀ hmR₀_ne_bot hR₀_mod b hadj_R₀ P fun i ↦ ?_
  let r_i : R₀ := algebraMap A₁ R₀ (Ideal.Quotient.mk p (MvPolynomial.X i))
  have hr_i_mR : r_i ∈ IsLocalRing.maximalIdeal R₀ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ m₁ _).mpr
      (by change ev0 (MvPolynomial.X i) = 0; simp [ev0])
  refine ⟨r_i, hr_i_mR, ?_⟩
  have hcomp_b : MvPolynomial.aeval b =
      (IsScalarTower.toAlgHom k B B₀).comp (Ideal.Quotient.mkₐ k q) := by
    ext m; simp only [MvPolynomial.aeval_X, b]; rfl
  have hPi : Ideal.Quotient.mk q (P i) = j (Ideal.Quotient.mk p (MvPolynomial.X i)) := by
    change Ideal.Quotient.mk q (P i) = Ideal.Quotient.mk q (φ (MvPolynomial.X i)); simp [φ]
  calc MvPolynomial.aeval b (P i)
      = algebraMap B B₀ (Ideal.Quotient.mk q (P i)) := by rw [hcomp_b]; rfl
    _ = jB₀ (Ideal.Quotient.mk p (MvPolynomial.X i)) := by rw [hPi]; rfl
    _ = algebraMap R₀ B₀ r_i := (hi₀_alg _).symm

/-- **Rational curve selection over an algebraically closed field**: if `y₀ : N → k` lies in the
Zariski closure of the image of a polynomial map `x ↦ (MvPolynomial.aeval x (P i))_i` between
finite-dimensional affine spaces over an algebraically closed field `k`, then there exists a
rational curve `x : M → RatFunc k` along which every coordinate `MvPolynomial.aeval x (P i)` is
regular at `ε = 0` and evaluates at `ε = 0` to `y₀ i`. -/
theorem exists_ratFunc_curve_of_mem_zariskiClosure {k : Type*} [Field k] [IsAlgClosed k]
    {M N : Type*} [Finite M] [Finite N] (P : N → MvPolynomial M k) {y₀ : N → k}
    (hy₀ : y₀ ∈ MvPolynomial.zariskiClosure k
      (Set.range fun (x : M → k) (i : N) ↦ MvPolynomial.aeval x (P i))) :
    ∃ x : M → RatFunc k,
      (∀ i : N, IsRegularAtZero (MvPolynomial.aeval x (P i))) ∧
      (∀ i : N, evalAtZero (MvPolynomial.aeval x (P i)) = y₀ i) := by
  by_cases hmem : y₀ ∈ Set.range fun (x : M → k) (i : N) ↦ MvPolynomial.aeval x (P i)
  · obtain ⟨x₀, rfl⟩ := hmem
    refine ⟨fun m ↦ RatFunc.C (x₀ m),
      fun i ↦ isRegularAtZero_mvPolynomial_aeval (fun m ↦ isRegularAtZero_C (x₀ m)) (P i),
      fun i ↦ ?_⟩
    rw [evalAtZero_mvPolynomial_aeval (fun m ↦ isRegularAtZero_C (x₀ m)) (P i)]; simp
  · let P' : N → MvPolynomial M k := fun i ↦ P i - MvPolynomial.C (y₀ i)
    have h0_cl : (0 : N → k) ∈ MvPolynomial.zariskiClosure k
        (Set.range fun (x : M → k) (i : N) ↦ MvPolynomial.aeval x (P' i)) := by
      rw [MvPolynomial.mem_zariskiClosure_iff]
      intro Q hQ
      let Qshift : MvPolynomial N k :=
        MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i - MvPolynomial.C (y₀ i)) Q
      have hQshift : ∀ z ∈ Set.range (fun (x : M → k) (i : N) ↦ MvPolynomial.aeval x (P i)),
          MvPolynomial.aeval z Qshift = 0 := by
        rintro _ ⟨x, rfl⟩
        rw [MvPolynomial.aeval_bind₁]; simpa [P'] using hQ _ ⟨x, rfl⟩
      have hy₀_Q := (MvPolynomial.mem_zariskiClosure_iff.mp hy₀) Qshift hQshift
      rw [MvPolynomial.aeval_bind₁] at hy₀_Q
      simpa using hy₀_Q
    have h0_nmem : (0 : N → k) ∉
        Set.range fun (x : M → k) (i : N) ↦ MvPolynomial.aeval x (P' i) := by
      rintro ⟨x₀, hx₀⟩
      refine hmem ⟨x₀, funext fun i ↦ ?_⟩
      have hi := congr_fun hx₀ i
      simpa [P', sub_eq_zero] using hi
    obtain ⟨x, hx_reg, hx_ev⟩ := exists_ratFunc_curve_zero P' h0_cl h0_nmem
    have hP_eq : ∀ i : N, MvPolynomial.aeval x (P i) =
        MvPolynomial.aeval x (P' i) + RatFunc.C (y₀ i) := fun i ↦ by
      have hi : P i = P' i + MvPolynomial.C (y₀ i) := by simp [P']
      rw [hi, map_add, MvPolynomial.aeval_C, RatFunc.algebraMap_eq_C]
    refine ⟨x, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hP_eq i]; exact (hx_reg i).add (isRegularAtZero_C (y₀ i))
    · rw [hP_eq i, evalAtZero_add (hx_reg i) (isRegularAtZero_C (y₀ i)), hx_ev i,
        evalAtZero_C, zero_add]

end CurveSelection

end Papers.arxiv_1606_04253
