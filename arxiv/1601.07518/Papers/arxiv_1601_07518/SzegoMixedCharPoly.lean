module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Approximating
   permanents and hafnians", arXiv:1601.07518 (Discrete Analysis, 2017:2, DOI 10.19086/da.1244),
   https://arxiv.org/abs/1601.07518. Original paper copyright (c) 2017 Alexander Barvinok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import PaperLib.Combinatorics.Hypergraph.MatchingPoly
public import Papers.arxiv_1601_07518.InterpPolys
public import Papers.arxiv_1601_07518.ZeroFreeL1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Szegő Curve Rational Identities and Mixed Characteristic Polynomials

Algebraic identities from Barvinok's concluding remarks connecting interpolation permanents to
truncated exponential polynomials along the Szegő curve ($A = n I_n$) and to mixed characteristic
polynomials, submatrix permanents, bipartite matching polynomials, and mixed discriminants,
strictly under standard Lean axioms.

## Main declarations

* Szegő curve ($A = n I_n$): `permInterpPoly_nat_mul_one_eval`,
  `permInterpPoly_nat_mul_one_eval_eq_expTruncPoly`, `permInterpPoly_nat_mul_one_eval_ne_zero`.
* Mixed characteristic polynomial & discriminant: `sumSubmatrixPermanent`, `oneSubPDeriv`,
  `applyOneSubPDeriv`, `mixedCharPoly`, `mixedDiscriminant`, `mixedCharPoly_diagonal`,
  `mixedCharPoly_diagonal_comp_neg_X`, `mixedCharPoly_diagonal_eval_neg`,
  `permInterpPoly_eval_eq_sumSubmatrixPermanent`,
  `permInterpPoly_eval_eq_div_sumSubmatrixPermanent`, `mixedCharPoly_eval_zero`,
  `coeff_matchingPoly_completeMultipartite_two`, `mixedCharPoly_diagonal_eval_eq_matchingPoly`.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):
Section 9.2 (Szegő-curve identities) and Section 9.3 (mixed characteristic polynomial, submatrix
permanents, bipartite matching polynomial, and mixed discriminant).
-/

public section

namespace Papers.arxiv_1601_07518

open scoped Nat

private lemma finset_powerset_filter_card {α : Type*} (s : Finset α) (k : ℕ) :
    s.powerset.filter (fun T ↦ T.card = k) = s.powersetCard k := by
  classical
  ext T; simp [Finset.mem_powersetCard]

private lemma finset_univ_filter_card {α : Type*} [Fintype α] (k : ℕ) :
    (Finset.univ : Finset (Finset α)).filter (fun T ↦ T.card = k) = Finset.univ.powersetCard k := by
  classical
  ext T; simp [Finset.mem_powersetCard]

/-! ### 1. Connections to the Szegő Curve -/

section SzegoCurve

private lemma card_perm_fixing_finset {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, σ i = i).card =
      (n - S.card).factorial := by
  classical
  let extendId : Equiv.Perm {x : Fin n // x ∉ S} → Equiv.Perm (Fin n) := fun ρ ↦
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr (Equiv.refl _) ρ).trans (Equiv.sumCompl (· ∈ S)))
  have hext_fix : ∀ ρ (i : Fin n), i ∈ S → extendId ρ i = i := fun ρ i hi ↦ by
    simp [extendId, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ S)) hi]
  have hext_compl : ∀ ρ (x : {i : Fin n // i ∉ S}), extendId ρ x.1 = (ρ x).1 := fun ρ x ↦ by
    simp [extendId, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ S)) x.2]
  have hcard_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, σ i = i).card =
      Fintype.card (Equiv.Perm {x : Fin n // x ∉ S}) := by
    rw [← Finset.card_univ]; refine (Finset.card_bij (fun ρ _ ↦ extendId ρ) ?_ ?_ ?_).symm
    · exact fun ρ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ hext_fix ρ i hi⟩
    · intro ρ₁ _ ρ₂ _ hEq; refine Equiv.ext fun x ↦ Subtype.ext ?_
      have hx := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ x.1) hEq
      rwa [hext_compl ρ₁ x, hext_compl ρ₂ x] at hx
    · intro σ hσ; have hσS := (Finset.mem_filter.mp hσ).2
      let fC : {i : Fin n // i ∉ S} → {i : Fin n // i ∉ S} := fun x ↦
        ⟨σ x.1, fun hm ↦ x.2 ((σ.injective (hσS (σ x.1) hm)).symm ▸ hm)⟩
      let ρ := Equiv.ofBijective fC (Finite.injective_iff_bijective.mp fun x y hxy ↦
        Subtype.ext (σ.injective (congrArg Subtype.val hxy)))
      refine ⟨ρ, Finset.mem_univ _, Equiv.ext fun i ↦ ?_⟩
      by_cases hi : i ∈ S <;> [rw [hext_fix ρ i hi, hσS i hi]; exact hext_compl ρ ⟨i, hi⟩]
  rw [hcard_eq, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Exact polynomial identity for `r(z) = per (J_n + z (n I_n - J_n))`, valid for all `z : ℂ`.
-/
theorem permInterpPoly_nat_mul_one_eval (n : ℕ) (z : ℂ) :
    (allOnesMatrix n +
        z • ((n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - allOnesMatrix n)).permanent =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((n - k).factorial : ℂ) * (1 - z) ^ (n - k) * ((n : ℂ) * z) ^ k := by
  classical
  rw [Matrix.permanent]
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (allOnesMatrix n +
            z • ((n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - allOnesMatrix n)) (σ i) i) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (1 - z) ^ (n - S.card) * ∏ i ∈ S, (if σ i = i then (n : ℂ) * z else 0) := fun σ ↦ by
    have hent : ∀ i : Fin n, (allOnesMatrix n + z • ((n : ℂ) •
        (1 : Matrix (Fin n) (Fin n) ℂ) - allOnesMatrix n)) (σ i) i =
        (if σ i = i then (n : ℂ) * z else 0) + (1 - z) := fun i ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul, allOnesMatrix_apply]; split_ifs <;> ring
    simp_rw [hent, Finset.prod_add]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
      mul_comm]
  rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ, Finset.sum_comm]
  have hS_sum : ∀ S : Finset (Fin n), (∑ σ : Equiv.Perm (Fin n),
        (1 - z) ^ (n - S.card) * ∏ i ∈ S, (if σ i = i then (n : ℂ) * z else 0)) =
      ((n - S.card).factorial : ℂ) * (1 - z) ^ (n - S.card) * ((n : ℂ) * z) ^ S.card := by
    intro S; rw [← Finset.mul_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin n), (∏ i ∈ S, (if σ i = i then (n : ℂ) * z else 0)) =
        if ∀ i ∈ S, σ i = i then ((n : ℂ) * z) ^ S.card else 0 := fun σ ↦ by
      split_ifs with hfix
      · rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (hfix i hi), Finset.prod_const]
      · push Not at hfix; obtain ⟨i, hi, hne⟩ := hfix
        exact Finset.prod_eq_zero hi (ite_eq_right hne)
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_perm_fixing_finset S]; ring
  rw [Finset.sum_congr rfl fun S _ ↦ hS_sum S, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (n + 1)) (g := Finset.card) (fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [finset_powerset_filter_card, Finset.sum_congr rfl (fun S hS ↦ by
    rw [(Finset.mem_powersetCard.mp hS).2]), Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Szegő-curve rational identity: for `z ≠ 1`, `per (J_n + z (n I_n - J_n))` equals
`(1 - z) ^ n * n! * (expTruncPoly n).eval (n * (z / (1 - z)))`. -/
theorem permInterpPoly_nat_mul_one_eval_eq_expTruncPoly (n : ℕ) {z : ℂ} (hz : z ≠ 1) :
    (allOnesMatrix n +
        z • ((n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - allOnesMatrix n)).permanent =
      (1 - z) ^ n * (n.factorial : ℂ) * (expTruncPoly n).eval ((n : ℂ) * (z / (1 - z))) ∧
      (allOnesMatrix n +
        z • ((n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - allOnesMatrix n)).permanent =
      (1 - z) ^ n * (n.factorial : ℂ) *
        ∑ k ∈ Finset.range (n + 1), ((n : ℂ) * (z / (1 - z))) ^ k / (k.factorial : ℂ) := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hid : (allOnesMatrix n + z • ((n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        allOnesMatrix n)).permanent = (1 - z) ^ n * (n.factorial : ℂ) *
        ∑ k ∈ Finset.range (n + 1), ((n : ℂ) * (z / (1 - z))) ^ k / (k.factorial : ℂ) := by
    rw [permInterpPoly_nat_mul_one_eval n z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
        (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show (1 - z) ^ n = (1 - z) ^ (n - k) * (1 - z) ^ k by rw [← pow_add,
      Nat.sub_add_cancel hkn], ← hch, mul_pow, mul_pow, div_pow]; field_simp [hz1, hkf]
  exact ⟨hid.trans (by rw [eval_expTruncPoly]), hid⟩

/-- Nonvanishing corollary via the Szegő-curve representation: for `z ≠ 1` and
`‖z / (1 - z)‖ ≤ alphaBarvinok`, `per (J_n + z (n I_n - J_n)) ≠ 0`. -/
theorem permInterpPoly_nat_mul_one_eval_ne_zero {n : ℕ} {z : ℂ} (hz : z ≠ 1)
    (halpha : ‖z / (1 - z)‖ ≤ alphaBarvinok) :
    (allOnesMatrix n +
        z • ((n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - allOnesMatrix n)).permanent ≠ 0 := by
  rw [(permInterpPoly_nat_mul_one_eval_eq_expTruncPoly n hz).1]
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hexp_ne : (expTruncPoly n).eval ((n : ℂ) * (z / (1 - z))) ≠ 0 := by
    refine expTruncPoly_eval_ne_zero n ?_
    rw [norm_mul, Complex.norm_natCast, mul_comm alphaBarvinok (n : ℝ)]
    exact mul_le_mul_of_nonneg_left halpha (Nat.cast_nonneg n)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero n hz1) hnf) hexp_ne

end SzegoCurve

/-! ### 2. Mixed Characteristic Polynomial, Submatrix Permanents, and Mixed Discriminant -/

section MixedCharPoly

/-- Sum of permanents of all `k × k` submatrices of an `n × n` matrix `A`. -/
def sumSubmatrixPermanent {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : R :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      if h : S.card = k ∧ T.card = k then
        (A.submatrix (S.orderEmbOfFin h.1) (T.orderEmbOfFin h.2)).permanent else 0

/-- Definitional unfolding of `sumSubmatrixPermanent`. -/
theorem sumSubmatrixPermanent_def {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    sumSubmatrixPermanent A k =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          if h : S.card = k ∧ T.card = k then
            (A.submatrix (S.orderEmbOfFin h.1) (T.orderEmbOfFin h.2)).permanent else 0 := by rfl

/-- Order-independent expression for `sumSubmatrixPermanent A k` via bijections `↥T ≃ ↥S`. -/
theorem sumSubmatrixPermanent_eq_sum_equiv {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    sumSubmatrixPermanent A k = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ e : ↥T ≃ ↥S, ∏ j : ↥T, A (e j).1 j.1 := by
  classical
  rw [sumSubmatrixPermanent_def]
  refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun T hT ↦ ?_
  have hSc := (Finset.mem_powersetCard.mp hS).2; have hTc := (Finset.mem_powersetCard.mp hT).2
  rw [dite_eq_left ⟨hSc, hTc⟩, Matrix.permanent]
  let eS := (S.orderIsoOfFin hSc).toEquiv; let eT := (T.orderIsoOfFin hTc).toEquiv
  let hbij : (Equiv.Perm (Fin k)) ≃ (↥T ≃ ↥S) :=
    { toFun := fun σ ↦ (eT.symm.trans σ).trans eS, invFun := fun f ↦ (eT.trans f).trans eS.symm,
      left_inv := fun σ ↦ by ext i; simp, right_inv := fun f ↦ by ext j; simp }
  refine Fintype.sum_equiv hbij _ _ fun σ ↦ Fintype.prod_equiv eT _ _ fun i ↦ ?_
  simp only [Matrix.submatrix_apply, hbij, Equiv.coe_fn_mk, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rw [← Finset.coe_orderIsoOfFin_apply S hSc (σ i), ← Finset.coe_orderIsoOfFin_apply T hTc i]; rfl

/-- At `k = 0`, `sumSubmatrixPermanent A 0 = 1`. -/
@[simp]
theorem sumSubmatrixPermanent_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) : sumSubmatrixPermanent A 0 = 1 := by
  rw [sumSubmatrixPermanent_def, Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.sum_singleton, dite_eq_left ⟨Finset.card_empty, Finset.card_empty⟩]
  exact Matrix.permanent_isEmpty

/-- At `k = n`, `sumSubmatrixPermanent A n = A.permanent`. -/
@[simp]
theorem sumSubmatrixPermanent_self {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) : sumSubmatrixPermanent A n = A.permanent := by
  classical
  rw [sumSubmatrixPermanent_def]
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ by subst h; simp⟩
  have hcn : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  rw [hpow, Finset.sum_singleton, Finset.sum_singleton, dite_eq_left ⟨hcn, hcn⟩]
  have hord : Finset.univ.orderEmbOfFin hcn = RelEmbedding.refl (· ≤ ·) :=
    (Finset.orderEmbOfFin_unique' hcn fun _ ↦ Finset.mem_univ _).symm
  rw [show A.submatrix (Finset.univ.orderEmbOfFin hcn) (Finset.univ.orderEmbOfFin hcn) = A by
    ext i j; rw [Matrix.submatrix_apply, hord]; rfl]

/-- For `n < k`, `sumSubmatrixPermanent A k = 0`. -/
theorem sumSubmatrixPermanent_of_lt {n k : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hk : n < k) : sumSubmatrixPermanent A k = 0 := by
  rw [sumSubmatrixPermanent_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk)]; simp

/-- The linear operator `p ↦ p - ∂p/∂z_i` on `MvPolynomial (Fin n) R`. -/
noncomputable def oneSubPDeriv {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    Module.End R (MvPolynomial (Fin n) R) := LinearMap.id - (MvPolynomial.pderiv i).toLinearMap

/-- Definitional unfolding of `oneSubPDeriv`. -/
theorem oneSubPDeriv_def {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    oneSubPDeriv (n := n) (R := R) i = LinearMap.id - (MvPolynomial.pderiv i).toLinearMap := by rfl

/-- Evaluation of `oneSubPDeriv i p`. -/
@[simp]
theorem oneSubPDeriv_apply {n : ℕ} {R : Type*} [CommRing R] (i : Fin n)
    (p : MvPolynomial (Fin n) R) : oneSubPDeriv i p = p - MvPolynomial.pderiv i p := by rfl

/-- The operators `1 - ∂/∂z_i` pairwise commute by `MvPolynomial.pderiv_comm`. -/
theorem commute_oneSubPDeriv {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    Commute (oneSubPDeriv (n := n) (R := R) i) (oneSubPDeriv j) := by
  refine LinearMap.ext fun p ↦ ?_
  change (p - MvPolynomial.pderiv j p) - MvPolynomial.pderiv i (p - MvPolynomial.pderiv j p) =
    (p - MvPolynomial.pderiv i p) - MvPolynomial.pderiv j (p - MvPolynomial.pderiv i p)
  rw [map_sub, map_sub, MvPolynomial.pderiv_comm i j p]; ring

/-- Application of the commuting product `∏ i, (1 - ∂/∂z_i)` to `MvPolynomial (Fin n) R`. -/
noncomputable def applyOneSubPDeriv {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ((Finset.univ : Finset (Fin n)).noncommProd (oneSubPDeriv (n := n) (R := R))
    fun i _ j _ _ ↦ commute_oneSubPDeriv i j) p

/-- Definitional unfolding of `applyOneSubPDeriv`. -/
theorem applyOneSubPDeriv_def {n : ℕ} {R : Type*} [CommRing R] (p : MvPolynomial (Fin n) R) :
    applyOneSubPDeriv p = ((Finset.univ : Finset (Fin n)).noncommProd
      (oneSubPDeriv (n := n) (R := R)) fun i _ j _ _ ↦ commute_oneSubPDeriv i j) p := by rfl

/-- Order-independence of `applyOneSubPDeriv` along any duplicate-free enumeration of `Fin n`. -/
theorem applyOneSubPDeriv_eq_list_prod {n : ℕ} {R : Type*} [CommRing R] (l : List (Fin n))
    (hl_nodup : l.Nodup) (hl_univ : l.toFinset = Finset.univ) (p : MvPolynomial (Fin n) R) :
    applyOneSubPDeriv p = (l.map (oneSubPDeriv (n := n) (R := R))).prod p := by
  rw [applyOneSubPDeriv_def]
  have hprod := Finset.noncommProd_toFinset l (oneSubPDeriv (n := n) (R := R))
    (fun i _ j _ _ ↦ commute_oneSubPDeriv i j) hl_nodup
  congr 1; exact (Finset.noncommProd_congr hl_univ.symm (fun _ _ ↦ rfl) _).trans hprod

private lemma list_prod_oneSubPDeriv_eq_foldr {n : ℕ} {R : Type*} [CommRing R]
    (l : List (Fin n)) (p : MvPolynomial (Fin n) R) :
    (l.map (oneSubPDeriv (n := n) (R := R))).prod p =
      l.foldr (fun i q ↦ q - MvPolynomial.pderiv i q) p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons]
    change oneSubPDeriv a ((t.map (oneSubPDeriv (n := n) (R := R))).prod p) = _
    rw [ih, oneSubPDeriv_apply]

/-- Sequential `foldr` form of `applyOneSubPDeriv` along any enumeration of `Fin n`. -/
theorem applyOneSubPDeriv_eq_foldr {n : ℕ} {R : Type*} [CommRing R] (l : List (Fin n))
    (hl_nodup : l.Nodup) (hl_univ : l.toFinset = Finset.univ) (p : MvPolynomial (Fin n) R) :
    applyOneSubPDeriv p = l.foldr (fun i q ↦ q - MvPolynomial.pderiv i q) p :=
  (applyOneSubPDeriv_eq_list_prod l hl_nodup hl_univ p).trans (list_prod_oneSubPDeriv_eq_foldr l p)

private noncomputable def applyOneSubPDerivSet {n : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  (S.noncommProd (oneSubPDeriv (n := n) (R := R)) fun i _ j _ _ ↦ commute_oneSubPDeriv i j) p

private lemma coeff_applyOneSubPDerivSet {n : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin n)) :
    ∀ (m : Fin n →₀ ℕ), (∀ i ∈ S, m i = 0) → ∀ (p : MvPolynomial (Fin n) R),
      (applyOneSubPDerivSet S p).coeff m =
        ∑ T ∈ S.powerset, (-1 : R) ^ T.card * p.coeff (m + ∑ i ∈ T, Finsupp.single i 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro m _ p
    have h1 : (∅ : Finset (Fin n)).noncommProd (oneSubPDeriv (n := n) (R := R))
        (fun i _ j _ _ ↦ commute_oneSubPDeriv i j) = 1 := Finset.noncommProd_empty _ _
    have hempty : applyOneSubPDerivSet ∅ p = p := by dsimp [applyOneSubPDerivSet]; rw [h1]; rfl
    rw [hempty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      Finset.sum_empty, add_zero]
  | insert a S ha ih =>
    intro m hm p
    have hma := hm a (Finset.mem_insert_self a S)
    have hmS : ∀ i ∈ S, m i = 0 := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    have hmSa : ∀ i ∈ S, (m + Finsupp.single a (1 : ℕ)) i = 0 := fun i hi ↦ by
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi); simp [hmS i hi, hne.symm]
    have hins : (insert a S).noncommProd (oneSubPDeriv (n := n) (R := R))
          (fun i _ j _ _ ↦ commute_oneSubPDeriv i j) =
        oneSubPDeriv (n := n) (R := R) a * S.noncommProd (oneSubPDeriv (n := n) (R := R))
          (fun i _ j _ _ ↦ commute_oneSubPDeriv i j) :=
      Finset.noncommProd_insert_of_notMem S a (oneSubPDeriv (n := n) (R := R)) _ ha
    have hstep : applyOneSubPDerivSet (insert a S) p =
        applyOneSubPDerivSet S p - MvPolynomial.pderiv a (applyOneSubPDerivSet S p) := by
      dsimp [applyOneSubPDerivSet]; rw [hins]; rfl
    rw [hstep, MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, hma, Nat.cast_zero, zero_add,
      mul_one, ih m hmS p, ih (m + Finsupp.single a (1 : ℕ)) hmSa p, Finset.powerset_insert,
      Finset.sum_union]
    · rw [Finset.sum_image]
      · simp_rw [sub_eq_add_neg]; congr 1; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have haT : a ∉ T := fun hmem ↦ ha (Finset.mem_powerset.mp hT hmem)
        rw [Finset.card_insert_of_notMem haT, Finset.sum_insert haT, pow_succ, mul_neg, mul_one,
          neg_mul, add_assoc]
      · intro T₁ hT₁ T₂ hT₂ heq; ext x; by_cases hx : x = a
        · subst hx; exact iff_of_false (fun h ↦ ha (Finset.mem_powerset.mp hT₁ h))
            (fun h ↦ ha (Finset.mem_powerset.mp hT₂ h))
        · simpa [Finset.mem_insert, hx] using congrArg (fun U : Finset (Fin n) ↦ x ∈ U) heq
    · rw [Finset.disjoint_left]; intro T hT himg; obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp himg
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))

/-- Evaluating `applyOneSubPDeriv p` at `0` extracts the signed sum of squarefree multilinear
coefficients `∑ T, (-1) ^ T.card * p.coeff (∑ i ∈ T, single i 1)`. -/
theorem eval_zero_applyOneSubPDeriv {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval 0 (applyOneSubPDeriv p) =
      ∑ T : Finset (Fin n), (-1 : R) ^ T.card * p.coeff (∑ i ∈ T, Finsupp.single i 1) := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, applyOneSubPDeriv_def]
  change (applyOneSubPDerivSet Finset.univ p).coeff 0 = _
  rw [coeff_applyOneSubPDerivSet Finset.univ 0 (fun _ _ ↦ rfl) p]; simp [Finset.powerset_univ]

/-- The mixed characteristic polynomial of `n` square matrices
`Q : Fin n → Matrix (Fin n) (Fin n) R` over a commutative ring `R`. -/
noncomputable def mixedCharPoly {n : ℕ} {R : Type*} [CommRing R]
    (Q : Fin n → Matrix (Fin n) (Fin n) R) : Polynomial R :=
  MvPolynomial.eval 0 (applyOneSubPDeriv (Matrix.det
    ((MvPolynomial.C (σ := Fin n) (Polynomial.X : Polynomial R)) •
        (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (Polynomial R))) +
      ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial R)) •
        (Q i).map (fun r : R ↦ MvPolynomial.C (Polynomial.C r)))))

/-- Definitional unfolding of `mixedCharPoly`. -/
theorem mixedCharPoly_def {n : ℕ} {R : Type*} [CommRing R]
    (Q : Fin n → Matrix (Fin n) (Fin n) R) :
    mixedCharPoly Q = MvPolynomial.eval 0 (applyOneSubPDeriv (Matrix.det
      ((MvPolynomial.C (σ := Fin n) (Polynomial.X : Polynomial R)) •
          (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (Polynomial R))) +
        ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial R)) •
          (Q i).map (fun r : R ↦ MvPolynomial.C (Polynomial.C r))))) := by rfl

/-- The mixed discriminant of `n` square matrices `Q : Fin n → Matrix (Fin n) (Fin n) R`. -/
def mixedDiscriminant {n : ℕ} {R : Type*} [CommRing R]
    (Q : Fin n → Matrix (Fin n) (Fin n) R) : R :=
  ∑ τ : Equiv.Perm (Fin n), (Matrix.of fun i j ↦ Q (τ i) i j).det

/-- Definitional unfolding of `mixedDiscriminant`. -/
theorem mixedDiscriminant_def {n : ℕ} {R : Type*} [CommRing R]
    (Q : Fin n → Matrix (Fin n) (Fin n) R) :
    mixedDiscriminant Q = ∑ τ : Equiv.Perm (Fin n), (Matrix.of fun i j ↦ Q (τ i) i j).det := by rfl

private lemma prod_X_eq_monomial {n : ℕ} {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Fin n) :
    (∏ j ∈ s, (MvPolynomial.X (f j) : MvPolynomial (Fin n) R)) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (f j) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma sum_single_eq_sum_single_iff {n : ℕ} (S T : Finset (Fin n)) (f : ↥T → Fin n) :
    (∑ j : ↥T, Finsupp.single (f j) 1) = (∑ i ∈ S, Finsupp.single i 1) ↔
      ∃ e : ↥T ≃ ↥S, ∀ j : ↥T, (e j).1 = f j := by
  classical
  constructor
  · intro heq
    have hval : ∀ x : Fin n,
        (Finset.univ.filter fun j : ↥T ↦ f j = x).card = if x ∈ S then 1 else 0 := fun x ↦ by
      have hx := congrArg (fun d : Fin n →₀ ℕ ↦ d x) heq; simp only [Finset.sum_apply'] at hx
      have hL : (∑ j : ↥T, (Finsupp.single (f j) 1) x) =
          (Finset.univ.filter fun j : ↥T ↦ f j = x).card := by
        rw [Finset.sum_congr rfl fun j _ ↦ Finsupp.single_apply, ← Finset.sum_filter,
          Finset.sum_const, smul_eq_mul, mul_one]
      have hR : (∑ i ∈ S, (Finsupp.single i 1) x) = if x ∈ S then 1 else 0 := by
        simp [Finsupp.single_apply, Finset.sum_ite_eq']
      exact hL.symm.trans (hx.trans hR)
    have hmem : ∀ j : ↥T, f j ∈ S := fun j ↦ by
      have hcard := hval (f j)
      have hj : 0 < (Finset.univ.filter fun k : ↥T ↦ f k = f j).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      by_contra hn; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn] at hcard; omega
    have hcard_eq : T.card = S.card := by
      have h1 : (∑ x : Fin n, (Finset.univ.filter fun j : ↥T ↦ f j = x).card) = T.card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
          (t := Finset.univ) fun j _ ↦ Finset.mem_univ (f j)).symm
      rw [← h1, ← show (∑ x : Fin n, if x ∈ S then 1 else 0) = S.card by simp [Finset.sum_ite_mem]]
      exact Finset.sum_congr rfl fun x _ ↦ hval x
    have hginj : Function.Injective (fun j : ↥T ↦ (⟨f j, hmem j⟩ : ↥S)) := fun j₁ j₂ h12 ↦ by
      have hcard := hval (f j₁); rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem j₁) h] at hcard
      exact Finset.card_le_one.mp hcard.le j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Subtype.val h12).symm⟩)
    exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hginj, by simp [hcard_eq]⟩), fun _ ↦ rfl⟩
  · rintro ⟨e, he⟩
    rw [Fintype.sum_equiv e (fun j ↦ Finsupp.single (f j) 1)
      (fun y : ↥S ↦ Finsupp.single y.1 1) fun j ↦ by rw [he j]]
    exact Finset.sum_coe_sort S (fun i ↦ Finsupp.single i 1)

private lemma sum_fun_single_eq_sum_equiv {n : ℕ} {M : Type*} [AddCommMonoid M]
    (S T : Finset (Fin n)) (g : (↥T → Fin n) → M) :
    (∑ f : ↥T → Fin n,
        if (∑ j : ↥T, Finsupp.single (f j) 1) = (∑ i ∈ S, Finsupp.single i 1) then g f else 0) =
      if S.card = T.card then ∑ e : ↥T ≃ ↥S, g (fun j ↦ (e j).1) else 0 := by
  classical
  rw [← Finset.sum_filter]; split_ifs with hST
  · symm; refine Finset.sum_bij (fun e _ j ↦ (e j).1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · exact fun e _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (sum_single_eq_sum_single_iff S T _).mpr ⟨e, fun _ ↦ rfl⟩⟩
    · exact fun _ _ _ _ heq ↦ Equiv.ext fun j ↦ Subtype.ext (congrFun heq j)
    · intro f hf
      obtain ⟨e, he⟩ := (sum_single_eq_sum_single_iff S T f).mp (Finset.mem_filter.mp hf).2
      exact ⟨e, Finset.mem_univ _, funext he⟩
  · refine Finset.sum_eq_zero fun f hf ↦ ?_
    obtain ⟨e, _⟩ := (sum_single_eq_sum_single_iff S T f).mp (Finset.mem_filter.mp hf).2
    exact absurd (by simpa using Fintype.card_congr e : T.card = S.card).symm hST

/-- Explicit expansion of `mixedCharPoly` for `Q i = Matrix.diagonal (A i)`. -/
theorem mixedCharPoly_diagonal {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    mixedCharPoly (fun i ↦ Matrix.diagonal (A i)) =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : Polynomial R) ^ m * Polynomial.C (sumSubmatrixPermanent A m) *
          Polynomial.X ^ (n - m) := by
  classical
  rw [mixedCharPoly_def, eval_zero_applyOneSubPDeriv]
  let L : Fin n → MvPolynomial (Fin n) (Polynomial R) := fun j ↦
    ∑ i : Fin n, MvPolynomial.C (Polynomial.C (A i j)) * MvPolynomial.X i
  have hM_diag :
      ((MvPolynomial.C (σ := Fin n) (Polynomial.X : Polynomial R)) •
          (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (Polynomial R))) +
        ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial R)) •
          (Matrix.diagonal (A i)).map (fun r : R ↦ MvPolynomial.C (Polynomial.C r))) =
        Matrix.diagonal fun j ↦ MvPolynomial.C (Polynomial.X : Polynomial R) + L j := by
    refine Matrix.ext fun r c ↦ ?_; by_cases hrc : r = c
    · subst hrc; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.one_apply_eq, Matrix.map_apply, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one, L]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦
        mul_comm (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial R)) _
    · simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply_ne hrc, hrc]
  have hprod : (∏ j : Fin n, (MvPolynomial.C (Polynomial.X : Polynomial R) + L j)) =
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
        MvPolynomial.C (Polynomial.X ^ (n - U.card)) * ∏ j ∈ U, L j := by
    rw [show (∏ j : Fin n, (MvPolynomial.C (Polynomial.X : Polynomial R) + L j)) =
        ∏ j : Fin n, (L j + MvPolynomial.C (Polynomial.X : Polynomial R)) from
      Finset.prod_congr rfl fun _ _ ↦ add_comm _ _, Finset.prod_add]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
      map_pow, mul_comm]
  rw [hM_diag, Matrix.det_diagonal, hprod]
  have hterm : ∀ (S U : Finset (Fin n)),
      (MvPolynomial.C (Polynomial.X ^ (n - U.card)) * ∏ j ∈ U, L j).coeff
          (∑ i ∈ S, Finsupp.single i 1) =
        if S.card = U.card then Polynomial.X ^ (n - U.card) *
          Polynomial.C (∑ e : ↥U ≃ ↥S, ∏ j : ↥U, A (e j).1 j.1) else 0 := fun S U ↦ by
    rw [MvPolynomial.coeff_C_mul]
    have hU : (∏ j ∈ U, L j) = ∑ f : ↥U → Fin n,
        MvPolynomial.monomial (∑ j : ↥U, Finsupp.single (f j) 1)
          (Polynomial.C (∏ j : ↥U, A (f j) j.1)) := by
      rw [← Finset.prod_coe_sort U L]
      change (∏ j : ↥U, ∑ i : Fin n, MvPolynomial.C (Polynomial.C (A i j.1)) *
        MvPolynomial.X i) = _
      rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, ← map_prod Polynomial.C,
        prod_X_eq_monomial Finset.univ f, MvPolynomial.C_mul_monomial, mul_one]
    rw [hU, MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
    rw [sum_fun_single_eq_sum_equiv S U (fun f ↦ Polynomial.C (∏ j : ↥U, A (f j) j.1))]
    split_ifs <;> simp [map_sum]
  simp_rw [MvPolynomial.coeff_sum, hterm]
  have hS_sum : ∀ S : Finset (Fin n),
      (∑ U ∈ (Finset.univ : Finset (Fin n)).powerset, if S.card = U.card then
          Polynomial.X ^ (n - U.card) * Polynomial.C (∑ e : ↥U ≃ ↥S, ∏ j : ↥U, A (e j).1 j.1)
        else 0) = Polynomial.X ^ (n - S.card) * Polynomial.C (∑ U ∈ (Finset.univ :
          Finset (Fin n)).powersetCard S.card, ∑ e : ↥U ≃ ↥S, ∏ j : ↥U, A (e j).1 j.1) := by
    intro S; rw [Finset.powerset_univ, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ S.card = U.card) =
        Finset.univ.powersetCard S.card := by ext U; simp [Finset.mem_powersetCard, eq_comm]
    rw [hfilt, Finset.sum_congr rfl (fun U hU ↦ by rw [(Finset.mem_powersetCard.mp hU).2]),
      ← Finset.mul_sum, ← map_sum]
  simp_rw [hS_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := Finset.card) (fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [finset_univ_filter_card, sumSubmatrixPermanent_eq_sum_equiv A m, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS ↦ ?_; rw [(Finset.mem_powersetCard.mp hS).2]; ring

/-- Diagonal row-matrix specialization of `mixedCharPoly`:
`(mixedCharPoly (fun i ↦ Matrix.diagonal (A i))).comp (-Polynomial.X)` equals
`(-1) ^ n * ∑ k, W_{n-k}(A) X^k`. -/
theorem mixedCharPoly_diagonal_comp_neg_X {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (mixedCharPoly (fun i ↦ Matrix.diagonal (A i))).comp (-Polynomial.X) =
      (-1 : Polynomial R) ^ n * ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (sumSubmatrixPermanent A (n - k)) * Polynomial.X ^ k := by
  rw [mixedCharPoly_diagonal]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.neg_comp,
    Polynomial.one_comp, Polynomial.C_comp, Polynomial.X_comp]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (-1 : Polynomial R) ^ m * Polynomial.C (sumSubmatrixPermanent A m) *
          (-Polynomial.X) ^ (n - m) = (-1 : Polynomial R) ^ n *
        (Polynomial.C (sumSubmatrixPermanent A m) * Polynomial.X ^ (n - m)) := fun m hm ↦ by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show (-Polynomial.X : Polynomial R) = (-1 : Polynomial R) * Polynomial.X by ring, mul_pow,
      show (-1 : Polynomial R) ^ m * Polynomial.C (sumSubmatrixPermanent A m) *
        ((-1 : Polynomial R) ^ (n - m) * Polynomial.X ^ (n - m)) =
        ((-1 : Polynomial R) ^ m * (-1 : Polynomial R) ^ (n - m)) *
          (Polynomial.C (sumSubmatrixPermanent A m) * Polynomial.X ^ (n - m)) by ring,
      ← pow_add, Nat.add_sub_cancel' hmn]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_range_reflect
    (fun m ↦ Polynomial.C (sumSubmatrixPermanent A m) * Polynomial.X ^ (n - m)) (n + 1)]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_sub_self hkn]

/-- Pointwise evaluation form of `mixedCharPoly_diagonal_comp_neg_X` at `-x`. -/
theorem mixedCharPoly_diagonal_eval_neg {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (x : R) :
    (mixedCharPoly (fun i ↦ Matrix.diagonal (A i))).eval (-x) =
      (-1 : R) ^ n * ∑ k ∈ Finset.range (n + 1), sumSubmatrixPermanent A (n - k) * x ^ k := by
  have h := congrArg (fun p : Polynomial R ↦ p.eval x) (mixedCharPoly_diagonal_comp_neg_X A)
  simpa [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_C] using h

private lemma sum_perm_prod_sub_eq_sumSubmatrixPermanent {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (T : Finset (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i ∈ T, A (σ i) i) = ((n - T.card).factorial : R) *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard T.card,
        ∑ e : ↥T ≃ ↥S, ∏ j : ↥T, A (e j).1 j.1 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)).powersetCard T.card)
    (g := fun σ : Equiv.Perm (Fin n) ↦ T.image σ) (fun σ _ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_image_of_injective T σ.injective⟩), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSc := (Finset.mem_powersetCard.mp hS).2
  have hcc : Fintype.card {x : Fin n // x ∉ T} = Fintype.card {y : Fin n // y ∉ S} := by
    simp [Fintype.card_subtype_compl, hSc]
  let eC := Fintype.equivOfCardEq hcc
  have hpc :
      Fintype.card ({x : Fin n // x ∉ T} ≃ {y : Fin n // y ∉ S}) = (n - T.card).factorial := by
    let heq : ({x : Fin n // x ∉ T} ≃ {y : Fin n // y ∉ S}) ≃ Equiv.Perm {x : Fin n // x ∉ T} :=
      { toFun := fun g ↦ g.trans eC.symm, invFun := fun ρ ↦ ρ.trans eC,
        left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp }
    rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  let mkP : (↥T ≃ ↥S) × ({x : Fin n // x ∉ T} ≃ {y : Fin n // y ∉ S}) → Equiv.Perm (Fin n) :=
    fun ⟨e₁, e₂⟩ ↦
      (Equiv.sumCompl (· ∈ T)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
  have hmkT : ∀ e₁ e₂ (x : ↥T), mkP (e₁, e₂) x.1 = (e₁ x).1 := fun _ _ x ↦ by
    simp [mkP, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ T)) x.2]
  have hmkC : ∀ e₁ e₂ (x : {i : Fin n // i ∉ T}), mkP (e₁, e₂) x.1 = (e₂ x).1 := fun _ _ x ↦ by
    simp [mkP, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ T)) x.2]
  have hbij : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ T.image σ = S),
        ∏ i ∈ T, A (σ i) i) = ∑ p : (↥T ≃ ↥S) × ({x : Fin n // x ∉ T} ≃ {y : Fin n // y ∉ S}),
        ∏ j : ↥T, A (p.1 j).1 j.1 := by
    symm; refine Finset.sum_bij (fun p _ ↦ mkP p) ?_ ?_ ?_ ?_
    · rintro ⟨e₁, e₂⟩ _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y; rw [Finset.mem_image]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun hy ↦ ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩⟩
      · rw [← heq, hmkT e₁ e₂ ⟨i, hi⟩]; exact (e₁ ⟨i, hi⟩).2
      · rw [hmkT e₁ e₂ (e₁.symm ⟨y, hy⟩), e₁.apply_symm_apply ⟨y, hy⟩]
    · rintro ⟨e₁, e₂⟩ _ ⟨e₁', e₂'⟩ _ heq
      refine Prod.ext (Equiv.ext fun x ↦ Subtype.ext ?_) (Equiv.ext fun x ↦ Subtype.ext ?_)
      · exact (hmkT e₁ e₂ x).symm.trans
          ((congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ x.1) heq).trans (hmkT e₁' e₂' x))
      · exact (hmkC e₁ e₂ x).symm.trans
          ((congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ x.1) heq).trans (hmkC e₁' e₂' x))
    · intro σ hσ; have himg := (Finset.mem_filter.mp hσ).2
      let f₁ : ↥T → ↥S := fun x ↦ ⟨σ x.1, himg ▸ Finset.mem_image_of_mem σ x.2⟩
      let f₂ : {i : Fin n // i ∉ T} → {j : Fin n // j ∉ S} := fun x ↦ ⟨σ x.1, fun hm ↦ by
        rw [← himg, Finset.mem_image] at hm; obtain ⟨y, hy, hyx⟩ := hm
        exact x.2 ((σ.injective hyx) ▸ hy)⟩
      let e₁ := Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).mpr
        ⟨fun _ _ hab ↦ Subtype.ext (σ.injective (congrArg Subtype.val hab)), by simp [hSc]⟩)
      let e₂ := Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card f₂).mpr
        ⟨fun _ _ hab ↦ Subtype.ext (σ.injective (congrArg Subtype.val hab)), hcc⟩)
      refine ⟨(e₁, e₂), Finset.mem_univ _, Equiv.ext fun i ↦ ?_⟩
      by_cases hi : i ∈ T <;> [exact hmkT e₁ e₂ ⟨i, hi⟩; exact hmkC e₁ e₂ ⟨i, hi⟩]
    · rintro ⟨e₁, e₂⟩ _; symm; rw [← Finset.prod_coe_sort T (fun i ↦ A (mkP (e₁, e₂) i) i)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hmkT e₁ e₂ j]
  rw [hbij, Fintype.sum_prod_type_right]; dsimp only
  rw [Finset.sum_const, Finset.card_univ, hpc, nsmul_eq_mul]

/-- Interpolation permanent expansion in terms of `sumSubmatrixPermanent` for all `z : ℂ`. -/
theorem permInterpPoly_eval_eq_sumSubmatrixPermanent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (permInterpPoly A).eval z = ∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℂ) * sumSubmatrixPermanent A (n - k) * z ^ (n - k) * (1 - z) ^ k := by
  classical
  rw [permInterpPoly_eval, Matrix.permanent]
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (allOnesMatrix n + z • (A - allOnesMatrix n)) (σ i) i) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          (1 - z) ^ (n - T.card) * z ^ T.card * ∏ i ∈ T, A (σ i) i := fun σ ↦ by
    have hent : ∀ i : Fin n, (allOnesMatrix n + z • (A - allOnesMatrix n)) (σ i) i =
        z * A (σ i) i + (1 - z) := fun i ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        allOnesMatrix_apply]; ring
    simp_rw [hent, Finset.prod_add]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_const]; ring
  rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ, Finset.sum_comm]
  have hT_sum : ∀ T : Finset (Fin n),
      (∑ σ : Equiv.Perm (Fin n), (1 - z) ^ (n - T.card) * z ^ T.card * ∏ i ∈ T, A (σ i) i) =
        ((n - T.card).factorial : ℂ) * z ^ T.card * (1 - z) ^ (n - T.card) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard T.card,
            ∑ e : ↥T ≃ ↥S, ∏ j : ↥T, A (e j).1 j.1 := fun T ↦ by
    rw [← Finset.mul_sum, sum_perm_prod_sub_eq_sumSubmatrixPermanent]; ring
  rw [Finset.sum_congr rfl fun T _ ↦ hT_sum T, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.powerset) (t := Finset.range (n + 1)) (g := Finset.card) (fun T _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))))]
  have hm_sum : ∀ m ∈ Finset.range (n + 1),
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T ↦ T.card = m),
          ((n - T.card).factorial : ℂ) * z ^ T.card * (1 - z) ^ (n - T.card) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard T.card,
              ∑ e : ↥T ≃ ↥S, ∏ j : ↥T, A (e j).1 j.1) =
        ((n - m).factorial : ℂ) * sumSubmatrixPermanent A m * z ^ m * (1 - z) ^ (n - m) := by
    intro m _; rw [finset_powerset_filter_card, sumSubmatrixPermanent_eq_sum_equiv A m]
    rw [show (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((n - T.card).factorial : ℂ) * z ^ T.card * (1 - z) ^ (n - T.card) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard T.card,
            ∑ e : ↥T ≃ ↥S, ∏ j : ↥T, A (e j).1 j.1) =
      ((n - m).factorial : ℂ) * z ^ m * (1 - z) ^ (n - m) *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ∑ e : ↥T ≃ ↥S, ∏ j : ↥T, A (e j).1 j.1 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T hT ↦ by
        rw [(Finset.mem_powersetCard.mp hT).2], Finset.sum_comm]; ring
  rw [Finset.sum_congr rfl hm_sum, ← Finset.sum_range_reflect (fun m ↦
    ((n - m).factorial : ℂ) * sumSubmatrixPermanent A m * z ^ m * (1 - z) ^ (n - m)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_sub_self hkn]

/-- Rational interpolation permanent expansion for `z ≠ 0`:
`(permInterpPoly A).eval z = z ^ n * ∑ k, k! * sumSubmatrixPermanent A (n - k) * ((1 - z) / z) ^ k`.
-/
theorem permInterpPoly_eval_eq_div_sumSubmatrixPermanent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {z : ℂ} (hz : z ≠ 0) :
    (permInterpPoly A).eval z = z ^ n * ∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℂ) * sumSubmatrixPermanent A (n - k) * ((1 - z) / z) ^ k := by
  rw [permInterpPoly_eval_eq_sumSubmatrixPermanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show z ^ n = z ^ (n - k) * z ^ k by rw [← pow_add, Nat.sub_add_cancel hkn], div_pow]
  field_simp [hz]

/-- Constant-term formula for the mixed characteristic polynomial:
`(mixedCharPoly Q).eval 0 = (-1) ^ n * mixedDiscriminant Q`. -/
theorem mixedCharPoly_eval_zero {n : ℕ} {R : Type*} [CommRing R]
    (Q : Fin n → Matrix (Fin n) (Fin n) R) :
    (mixedCharPoly Q).eval 0 = (-1 : R) ^ n * mixedDiscriminant Q := by
  classical
  rw [mixedCharPoly_def, eval_zero_applyOneSubPDeriv, Polynomial.eval_finsetSum]
  let ev0 : Polynomial R →+* R := Polynomial.evalRingHom 0
  let hMap : MvPolynomial (Fin n) (Polynomial R) →+* MvPolynomial (Fin n) R := MvPolynomial.map ev0
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (Polynomial R)) :=
    (MvPolynomial.C (σ := Fin n) (Polynomial.X : Polynomial R)) •
        (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (Polynomial R))) +
      ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial R)) •
        (Q i).map (fun r : R ↦ MvPolynomial.C (Polynomial.C r))
  let N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
    ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) •
      (Q i).map (MvPolynomial.C : R → MvPolynomial (Fin n) R)
  have hmat : hMap.mapMatrix M = N := by
    refine Matrix.ext fun r c ↦ ?_; by_cases hrc : r = c <;>
    simp [M, N, hMap, ev0, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, hrc]
  have hterm : ∀ T : Finset (Fin n),
      ((-1 : Polynomial R) ^ T.card * M.det.coeff (∑ i ∈ T, Finsupp.single i 1)).eval 0 =
        (-1 : R) ^ T.card * N.det.coeff (∑ i ∈ T, Finsupp.single i 1) := fun T ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]; congr 1
    change ev0 (M.det.coeff _) = _; rw [← MvPolynomial.coeff_map]; change (hMap M.det).coeff _ = _
    rw [RingHom.map_det]; change (hMap.mapMatrix M).det.coeff _ = _; rw [hmat]
  have hN_det : N.det = ∑ σ : Equiv.Perm (Fin n), ∑ f : Fin n → Fin n,
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1)
        ((Equiv.Perm.sign σ : R) * ∏ i : Fin n, Q (f i) (σ i) i) := by
    rw [Matrix.det_apply']; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hent : ∀ i : Fin n,
        N (σ i) i = ∑ k : Fin n, MvPolynomial.C (Q k (σ i) i) * MvPolynomial.X k := fun i ↦ by
      simp only [N, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp_rw [hent, Fintype.prod_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, prod_X_eq_monomial Finset.univ f,
      MvPolynomial.C_mul_monomial, mul_one,
      ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin n) R), MvPolynomial.C_mul_monomial]
  change (∑ T : Finset (Fin n),
    ((-1 : Polynomial R) ^ T.card * M.det.coeff (∑ i ∈ T, Finsupp.single i 1)).eval 0) = _
  rw [Finset.sum_congr rfl fun T _ ↦ hterm T, hN_det]
  have hT_coeff : ∀ T : Finset (Fin n), (-1 : R) ^ T.card * (∑ σ : Equiv.Perm (Fin n),
        ∑ f : Fin n → Fin n, MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1)
          ((Equiv.Perm.sign σ : R) * ∏ i : Fin n, Q (f i) (σ i) i)).coeff
          (∑ i ∈ T, Finsupp.single i 1) =
        if T = Finset.univ then (-1 : R) ^ n * mixedDiscriminant Q else 0 := fun T ↦ by
    rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    let eU : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hinner : ∀ σ : Equiv.Perm (Fin n), (∑ f : Fin n → Fin n,
          if (∑ i : Fin n, Finsupp.single (f i) 1) = (∑ i ∈ T, Finsupp.single i 1) then
            (Equiv.Perm.sign σ : R) * ∏ i : Fin n, Q (f i) (σ i) i else 0) = if T = Finset.univ then
          ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) * ∏ i : Fin n, Q (τ i) (σ i) i
        else 0 := fun σ ↦ by
      have hreidx : (∑ f : Fin n → Fin n,
            if (∑ i : Fin n, Finsupp.single (f i) 1) = (∑ i ∈ T, Finsupp.single i 1) then
              (Equiv.Perm.sign σ : R) * ∏ i : Fin n, Q (f i) (σ i) i else 0) =
          ∑ g : ↥(Finset.univ : Finset (Fin n)) → Fin n,
            if (∑ j : ↥(Finset.univ : Finset (Fin n)), Finsupp.single (g j) 1) =
                (∑ i ∈ T, Finsupp.single i 1) then
              (Equiv.Perm.sign σ : R) * ∏ j : Fin n, Q (g (eU.symm j)) (σ j) j else 0 := by
        refine (Fintype.sum_equiv (Equiv.arrowCongr eU (Equiv.refl (Fin n))) _ _ fun g ↦ ?_).symm
        have hsum : (∑ i : Fin n, Finsupp.single (g (eU.symm i)) 1) =
            ∑ j : ↥(Finset.univ : Finset (Fin n)), Finsupp.single (g j) 1 :=
          Fintype.sum_equiv eU.symm _ _ (fun _ ↦ rfl)
        simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]; rw [hsum]
      rw [hreidx, sum_fun_single_eq_sum_equiv T Finset.univ
        (fun g ↦ (Equiv.Perm.sign σ : R) * ∏ j : Fin n, Q (g (eU.symm j)) (σ j) j)]
      by_cases hTu : T = Finset.univ
      · subst hTu; rw [ite_eq_left rfl, ite_eq_left rfl]
        let bij : (↥(Finset.univ : Finset (Fin n)) ≃ ↥(Finset.univ : Finset (Fin n))) ≃
            Equiv.Perm (Fin n) :=
          { toFun := fun g ↦ (eU.symm.trans g).trans eU,
            invFun := fun τ ↦ (eU.trans τ).trans eU.symm,
            left_inv := fun g ↦ by ext x; simp, right_inv := fun τ ↦ by ext i; simp }
        exact Fintype.sum_equiv bij _ _ fun g ↦ by simp [bij, eU]
      · exact (ite_eq_right fun heq ↦ hTu (Finset.eq_univ_of_card T (by simpa using heq))).trans
          (ite_eq_right hTu).symm
    rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ]; split_ifs with hTu
    · subst hTu; rw [mixedDiscriminant_def]
      have hreidx_σ : ∀ σ : Equiv.Perm (Fin n),
          (∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) * ∏ i : Fin n, Q (τ i) (σ i) i) =
            ∑ τ : Equiv.Perm (Fin n),
              (Equiv.Perm.sign σ : R) * ∏ i : Fin n, Q (τ (σ i)) (σ i) i := fun σ ↦
        (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ ↦ rfl).symm
      rw [Finset.sum_congr rfl fun σ _ ↦ hreidx_σ σ, Finset.sum_comm]; congr 1
      · simp
      · refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [Matrix.det_apply']; rfl
    · simp
  rw [Finset.sum_congr rfl fun T _ ↦ hT_coeff T, Finset.sum_ite_eq']; simp

private lemma card_partSet_eq {n k : ℕ} (M : Finset (Finset (Fin 2 × Fin n))) (hcard : M.card = k)
    (b : Fin 2) (hsub : ∀ e ∈ M, ∃ i : Fin 2 → Fin n, e = multipartiteEdge i)
    (hpw : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) :
    (Finset.univ.filter fun x : Fin n ↦ ∃ e ∈ M, (b, x) ∈ e).card = k := by
  classical
  rw [← hcard]; symm; refine Finset.card_bij (fun e he ↦ Classical.choose (hsub e he) b) ?_ ?_ ?_
  · intro e he; have hm : (b, Classical.choose (hsub e he) b) ∈
        multipartiteEdge (Classical.choose (hsub e he)) := (mem_multipartiteEdge_iff _ _).mpr rfl
    rw [← Classical.choose_spec (hsub e he)] at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hm⟩
  · intro e₁ he₁ e₂ he₂ heq; by_contra hne
    have hm₁ : (b, Classical.choose (hsub e₁ he₁) b) ∈ e₁ := by
      have hm : (b, Classical.choose (hsub e₁ he₁) b) ∈ multipartiteEdge
          (Classical.choose (hsub e₁ he₁)) := (mem_multipartiteEdge_iff _ _).mpr rfl
      rwa [← Classical.choose_spec (hsub e₁ he₁)] at hm
    have hm₂ : (b, Classical.choose (hsub e₁ he₁) b) ∈ e₂ := by
      have hm : (b, Classical.choose (hsub e₂ he₂) b) ∈ multipartiteEdge
          (Classical.choose (hsub e₂ he₂)) := (mem_multipartiteEdge_iff _ _).mpr rfl
      rw [← Classical.choose_spec (hsub e₂ he₂), ← heq] at hm; exact hm
    exact Finset.disjoint_left.mp (hpw e₁ he₁ e₂ he₂ hne) hm₁ hm₂
  · intro x hx; obtain ⟨e, he, hmem⟩ := (Finset.mem_filter.mp hx).2
    rw [Classical.choose_spec (hsub e he), mem_multipartiteEdge_iff] at hmem
    exact ⟨e, he, hmem.symm⟩

/-- The `k`-th coefficient of the weighted matching polynomial of
`completeMultipartiteHypergraph 2 n` with edge weight `A i j` equals `sumSubmatrixPermanent A k`.
-/
theorem coeff_matchingPoly_completeMultipartite_two {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ((completeMultipartiteHypergraph 2 n).matchingPoly
        (multipartiteDiffWeight (fun idx : Fin 2 → Fin n ↦ 1 + A (idx 0) (idx 1)))).coeff k =
      sumSubmatrixPermanent A k := by
  classical
  let H := completeMultipartiteHypergraph 2 n
  rw [TauCeti.UniformHypergraph.coeff_matchingPoly, sumSubmatrixPermanent_eq_sum_equiv]
  let rSet : Finset (Finset (Fin 2 × Fin n)) → Finset (Fin n) := fun M ↦
    Finset.univ.filter fun i ↦ ∃ e ∈ M, (0, i) ∈ e
  let cSet : Finset (Finset (Fin 2 × Fin n)) → Finset (Fin n) := fun M ↦
    Finset.univ.filter fun j ↦ ∃ e ∈ M, (1, j) ∈ e
  have hedge : ∀ e ∈ H.edges, ∃ i j : Fin n, e = multipartiteEdge ![i, j] := fun e he ↦ by
    obtain ⟨idx, rfl⟩ := mem_completeMultipartiteHypergraph_edges_iff.mp he
    refine ⟨idx 0, idx 1, congrArg multipartiteEdge (funext fun r ↦ ?_)⟩; fin_cases r <;> rfl
  have hm0 : ∀ i j : Fin n, (0, i) ∈ multipartiteEdge ![i, j] := fun _ _ ↦
    (mem_multipartiteEdge_iff _ _).mpr rfl
  have hm1 : ∀ i j : Fin n, (1, j) ∈ multipartiteEdge ![i, j] := fun _ _ ↦
    (mem_multipartiteEdge_iff _ _).mpr rfl
  have hmaps : ∀ M ∈ H.matchings.filter (fun M ↦ M.card = k),
      (rSet M, cSet M) ∈ (Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard k := fun M hM ↦ by
    rw [Finset.mem_filter] at hM
    have hMm := TauCeti.UniformHypergraph.mem_matchings_iff.mp hM.1
    have hMs := (TauCeti.UniformHypergraph.isMatching_iff_forall.mp hMm).1
    have hMp := (TauCeti.UniformHypergraph.isMatching_iff_forall.mp hMm).2
    have hsub' : ∀ e ∈ M, ∃ idx : Fin 2 → Fin n, e = multipartiteEdge idx := fun e he ↦
      (mem_completeMultipartiteHypergraph_edges_iff.mp (hMs he)).imp fun _ h ↦ h.symm
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_partSet_eq M hM.2 0 hsub' hMp⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_partSet_eq M hM.2 1 hsub' hMp⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases p with ⟨S, T⟩; rcases Finset.mem_product.mp hp with ⟨hS, hT⟩
  have hSc := (Finset.mem_powersetCard.mp hS).2; have hTc := (Finset.mem_powersetCard.mp hT).2
  let mkM : (↥T ≃ ↥S) → Finset (Finset (Fin 2 × Fin n)) := fun eMap ↦
    Finset.univ.image fun j : ↥T ↦ multipartiteEdge ![(eMap j).1, j.1]
  have hmk_inj : ∀ eMap : ↥T ≃ ↥S,
      Function.Injective (fun j : ↥T ↦ multipartiteEdge ![(eMap j).1, j.1]) := fun _ _ _ h ↦
    Subtype.ext (by simpa using congr_fun (multipartiteEdge_injective h) 1)
  symm; refine Finset.sum_bij (fun eMap _ ↦ mkM eMap) ?_ ?_ ?_ ?_
  · intro eMap _; refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨TauCeti.UniformHypergraph.mem_matchings_iff.mpr
        (TauCeti.UniformHypergraph.isMatching_iff_forall.mpr ⟨?_, ?_⟩), ?_⟩, ?_⟩
    · intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact mem_completeMultipartiteHypergraph_edges_iff.mpr ⟨_, rfl⟩
    · intro e₁ he₁ e₂ he₂ hne; obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg (fun j : ↥T ↦
        multipartiteEdge ![(eMap j).1, j.1]) h)
      rw [Finset.disjoint_left]; rintro ⟨r, c⟩ hv₁ hv₂; rw [mem_multipartiteEdge_iff] at hv₁ hv₂
      fin_cases r <;> [exact hjne (eMap.injective (Subtype.ext (hv₁.symm.trans hv₂)));
        exact hjne (Subtype.ext (hv₁.symm.trans hv₂))]
    · rw [Finset.card_image_of_injective _ (hmk_inj eMap), Finset.card_univ, Fintype.card_coe, hTc]
    · ext1
      · ext i; simp only [rSet, Finset.mem_filter, Finset.mem_univ, true_and, mkM, Finset.mem_image]
        refine ⟨fun ⟨e, ⟨j, hj⟩, hi⟩ ↦ ?_, fun hi ↦ ⟨multipartiteEdge ![i, (eMap.symm ⟨i, hi⟩).1],
          ⟨eMap.symm ⟨i, hi⟩, by simp⟩, hm0 _ _⟩⟩
        rw [← hj, mem_multipartiteEdge_iff] at hi
        rw [show i = (eMap j).1 by simpa using hi]; exact (eMap j).2
      · ext i; simp only [cSet, Finset.mem_filter, Finset.mem_univ, true_and, mkM, Finset.mem_image]
        refine ⟨fun ⟨e, ⟨j, hj⟩, hi⟩ ↦ ?_, fun hj ↦ ⟨multipartiteEdge ![(eMap ⟨i, hj⟩).1, i],
          ⟨⟨i, hj⟩, rfl⟩, hm1 _ _⟩⟩
        rw [← hj, mem_multipartiteEdge_iff] at hi
        rw [show i = j.1 by simpa using hi]; exact j.2
  · intro e₁ _ e₂ _ heq; refine Equiv.ext fun j ↦ Subtype.ext ?_
    have hmem : multipartiteEdge ![(e₁ j).1, j.1] ∈ mkM e₂ := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hmem
    have hid := multipartiteEdge_injective hj₂
    have hj_eq : j₂ = j := Subtype.ext (by simpa using congr_fun hid 1)
    subst hj_eq; simpa only [Matrix.cons_val_zero] using (congr_fun hid 0).symm
  · intro M hM; rw [Finset.mem_filter] at hM
    have hMm := TauCeti.UniformHypergraph.mem_matchings_iff.mp (Finset.mem_filter.mp hM.1).1
    have hMs := (TauCeti.UniformHypergraph.isMatching_iff_forall.mp hMm).1
    have hMp := (TauCeti.UniformHypergraph.isMatching_iff_forall.mp hMm).2
    have hSeq : rSet M = S := congrArg Prod.fst hM.2
    have hTeq : cSet M = T := congrArg Prod.snd hM.2
    have hex_row : ∀ j : ↥T, ∃ i : ↥S, multipartiteEdge ![i.1, j.1] ∈ M := fun j ↦ by
      obtain ⟨e, he, hmem⟩ := (Finset.mem_filter.mp (hTeq.symm ▸ j.2 : j.1 ∈ cSet M)).2
      obtain ⟨i₀, j₀, rfl⟩ := hedge e (hMs he)
      rw [mem_multipartiteEdge_iff] at hmem; have hj0 : j.1 = j₀ := hmem; subst hj0
      exact ⟨⟨i₀, hSeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he, hm0 i₀ j.1⟩⟩, he⟩
    let g : ↥T → ↥S := fun j ↦ Classical.choose (hex_row j)
    have hg : ∀ j : ↥T, multipartiteEdge ![(g j).1, j.1] ∈ M :=
      fun j ↦ Classical.choose_spec (hex_row j)
    have hginj : Function.Injective g := fun j₁ j₂ heq ↦ by
      by_contra hne
      have he_ne : multipartiteEdge ![(g j₁).1, j₁.1] ≠ multipartiteEdge ![(g j₂).1, j₂.1] :=
        fun h ↦ hne (Subtype.ext (by simpa using congr_fun (multipartiteEdge_injective h) 1))
      exact Finset.disjoint_left.mp (hMp _ (hg j₁) _ (hg j₂) he_ne)
        (hm0 _ _) (by rw [← heq]; exact hm0 _ _)
    refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hginj, by simp [hSc, hTc]⟩), Finset.mem_univ _, ?_⟩
    ext e; rw [Finset.mem_image]
    refine ⟨fun ⟨j, _, hj⟩ ↦ hj ▸ hg j, fun heM ↦ ?_⟩
    obtain ⟨i₀, j₀, rfl⟩ := hedge e (hMs heM)
    have hj₀ : j₀ ∈ T := hTeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, heM, hm1 i₀ j₀⟩
    refine ⟨⟨j₀, hj₀⟩, Finset.mem_univ _, ?_⟩; by_contra hne
    exact Finset.disjoint_left.mp (hMp _ (hg ⟨j₀, hj₀⟩) _ heM hne) (hm1 _ _) (hm1 _ _)
  · intro eMap _; dsimp [mkM]
    rw [Finset.prod_image (fun j₁ _ j₂ _ heq ↦ hmk_inj eMap heq)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [multipartiteDiffWeight_apply]; simp

/-- Connection between the diagonal mixed characteristic polynomial and the weighted matching
polynomial of `completeMultipartiteHypergraph 2 n`: for `x ≠ 0`,
`(mixedCharPoly (fun i ↦ Matrix.diagonal (A i))).eval x = x ^ n * matchingPoly.eval (-x⁻¹)`. -/
theorem mixedCharPoly_diagonal_eval_eq_matchingPoly {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {x : ℂ} (hx : x ≠ 0) :
    (mixedCharPoly (fun i ↦ Matrix.diagonal (A i))).eval x =
      x ^ n * ((completeMultipartiteHypergraph 2 n).matchingPoly
        (multipartiteDiffWeight (fun idx : Fin 2 → Fin n ↦ 1 + A (idx 0) (idx 1)))).eval
          (-x⁻¹) := by
  let w := multipartiteDiffWeight (fun idx : Fin 2 → Fin n ↦ 1 + A (idx 0) (idx 1))
  rw [mixedCharPoly_diagonal, Polynomial.eval_finsetSum]
  have hdeg : ((completeMultipartiteHypergraph 2 n).matchingPoly w).natDegree ≤ n := by
    have hmul := TauCeti.UniformHypergraph.natDegree_matchingPoly_mul_le_card
      (completeMultipartiteHypergraph 2 n) w
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm 2 n] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [coeff_matchingPoly_completeMultipartite_two]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [show x ^ n = x ^ (n - m) * x ^ m by rw [← pow_add, Nat.sub_add_cancel hmn],
    show (-x⁻¹ : ℂ) ^ m = (-1 : ℂ) ^ m * (x⁻¹) ^ m by rw [← mul_pow]; ring, inv_pow]
  field_simp [hx]

end MixedCharPoly

end Papers.arxiv_1601_07518
