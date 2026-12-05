module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Pfister, Dorin Popescu,
   "Construction of Neron Desingularization for Two Dimensional Rings", arXiv:1612.01827v1,
   https://arxiv.org/abs/1612.01827. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Papers.arxiv_1612_01827.ElkikIdeal

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Extension.Cotangent.LocalizationAway
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.Smooth.Basic

/-!
# Cotangent Reductions and Completed Jacobian Minors

Formalizes the conormal module reduction via variable doubling, the extraction of Elkik multiplier
Jacobian minors from a locally free conormal module, and the completion of rectangular Jacobian
matrices to square matrices using `{0, 1}` rows from Section 2 of Gerhard Pfister and Dorin
Popescu, *Construction of Neron Desingularization for Two Dimensional Rings* (`arXiv:1612.01827v1`),
under standard Lean axioms.

## Main declarations

- `quotientGenerators`, `quotientGeneratorsCotangentEquiv`: canonical `n`-variable polynomial
  presentation of `B = A[Y_1, ..., Y_n] / I` and `B`-linear identification of its cotangent
  module with `I / I^2`.
- `doubleVarsIdeal`, `doubleVarsAlgEquiv`: the ideal `I' = (I, Y'_1, ..., Y'_n)` in
  `A[Y_1, ..., Y_n, Y'_1, ..., Y'_n]` and the canonical `A`-algebra isomorphism
  `A[Y, Y'] / I' ≃ₐ[A] A[Y] / I`.
- `elkikIdeal_map_doubleVarsAlgEquiv_symm_le`: compatibility of the Elkik ideal under adjoining
  killed variables.
- `free_cotangent_doubleVarsIdeal_localizationAway`: if `γ ∈ H_{B/A}` and `Ω[B_γ / A]` is free
  over `B_γ`, then `(I' / I'^2)_{γ'}` is free over `(A[Y, Y'] / I')_{γ'}`.
- `exists_pow_mem_multiplierMinorIdeal_of_free_cotangent`,
  `exists_pow_mem_multiplierMinorIdeal_of_free_cotangent_of_isNoetherianRing`: if `I` is finitely
  generated, `γ ∈ H_{B/A}`, and `(I / I^2)_γ` is free over `B_γ`, then a positive power `γ^k`
  belongs to `((g) : I) Δ_g B` for some system `g : Fin r → I` with `r ≤ n`.
- `exists_completed_jacobian_matrices`: completion of `r × n` Jacobian matrices of `f : Fin r → I`
  with `{0, 1}` rows into `n × n` matrices `H_i` representing `d ∈ ((f) : I) Δ_f B` modulo `I`.

## Source correspondence

- `main.tex` (`arXiv:1612.01827v1`, Section 2):
  - Lemma 3 (2) (Swan 1998, Proposition 4.6; lines 264 and 279–280):
    `doubleVarsIdeal`, `doubleVarsAlgEquiv`, `elkikIdeal_map_doubleVarsAlgEquiv_symm_le`,
    `free_cotangent_doubleVarsIdeal_localizationAway`.
  - Lemma 3 (3) (Popescu 2000, Corollary 5.10; lines 267 and 282):
    `exists_pow_mem_multiplierMinorIdeal_of_free_cotangent`,
    `exists_pow_mem_multiplierMinorIdeal_of_free_cotangent_of_isNoetherianRing`.
  - Completed square Jacobian matrices (lines 285–292):
    `exists_completed_jacobian_matrices`.

## Formalization notes

1. In `main.tex` (`arXiv:1612.01827v1`), standalone Lemma 3 (2) (line 264) and Lemma 3 (3)
   (line 267) omit restating `γ ∈ H_{B/A}` (established in the proof of Theorem 2 at line 254 and
   stated in Lemma 3 (1) at line 261); without `γ ∈ H_{B/A}`, both fail in characteristic `2`
   (see `ErrataCounterexample.lean` and `README.md`, section `Formalization Notes`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1612_01827

section QuotientGenerators

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The canonical `n`-generator `A`-presentation of `B = A[Y_1, ..., Y_n] / I` sending the
`j`-th coordinate variable to the residue class of `X j`. -/
noncomputable def quotientGenerators (I : Ideal (MvPolynomial (Fin n) A)) :
    Algebra.Generators A (MvPolynomial (Fin n) A ⧸ I) (Fin n) :=
  Algebra.Generators.naive

/-- Defining equation for `quotientGenerators`. -/
theorem quotientGenerators_def (I : Ideal (MvPolynomial (Fin n) A)) :
    quotientGenerators I = Algebra.Generators.naive := by
  rfl

/-- `quotientGenerators I` evaluates index `j` to `Ideal.Quotient.mk I (MvPolynomial.X j)`. -/
@[simp]
theorem quotientGenerators_val (I : Ideal (MvPolynomial (Fin n) A)) (j : Fin n) :
    (quotientGenerators I).val j = Ideal.Quotient.mk I (MvPolynomial.X j) := by
  rfl

/-- The kernel of `quotientGenerators I` is `I`. -/
@[simp]
theorem quotientGenerators_ker (I : Ideal (MvPolynomial (Fin n) A)) :
    (quotientGenerators I).ker = I :=
  Algebra.Generators.ker_naive _ _

private lemma quotientGenerators_algebraMap (I : Ideal (MvPolynomial (Fin n) A))
    (r : (quotientGenerators I).Ring) :
    algebraMap (quotientGenerators I).Ring (MvPolynomial (Fin n) A ⧸ I) r =
      Ideal.Quotient.mk I r := by
  rw [(quotientGenerators I).algebraMap_apply]
  change MvPolynomial.aeval (quotientGenerators I).val r = Ideal.Quotient.mk I r
  conv_rhs => rw [← Ideal.Quotient.mkₐ_eq_mk A I]
  rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ A I)]
  rfl

/-- The `B`-linear isomorphism identifying `(quotientGenerators I).toExtension.Cotangent` with the
conormal module `I.Cotangent` (`I / I^2`). -/
noncomputable def quotientGeneratorsCotangentEquiv (I : Ideal (MvPolynomial (Fin n) A)) :
    (quotientGenerators I).toExtension.Cotangent ≃ₗ[MvPolynomial (Fin n) A ⧸ I] I.Cotangent :=
  let P := quotientGenerators I
  let e1 : P.toExtension.Cotangent ≃ₗ[P.toExtension.Ring] P.toExtension.ker.Cotangent :=
    P.toExtension.cotangentEquivCotangentKer
  let e2 : P.ker.Cotangent ≃ₗ[P.Ring] I.Cotangent :=
    Ideal.Cotangent.equivOfEq P.ker I (quotientGenerators_ker I)
  let fwd : P.toExtension.Cotangent → I.Cotangent := fun x ↦ e2 (e1 x)
  let bwd : I.Cotangent → P.toExtension.Cotangent := fun y ↦ e1.symm (e2.symm y)
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      dsimp only [fwd, bwd]
      exact (congrArg e1.symm (e2.symm_apply_apply (e1 x))).trans (e1.symm_apply_apply x)
    right_inv := fun y ↦ by
      dsimp only [fwd, bwd]
      exact (congrArg e2 (e1.apply_symm_apply (e2.symm y))).trans (e2.apply_symm_apply y)
    map_add' := fun x y ↦ by
      dsimp only [fwd]
      exact (congrArg e2 (e1.map_add x y)).trans (e2.map_add (e1 x) (e1 y))
    map_smul' := fun b x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      have h1 : Ideal.Quotient.mk I r • x = (r : P.toExtension.Ring) • x := by
        rw [← quotientGenerators_algebraMap I r]
        exact IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) A ⧸ I)
          (r : P.toExtension.Ring) x
      have h2 : Ideal.Quotient.mk I r • fwd x = r • fwd x :=
        IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) A ⧸ I) r (fwd x)
      have he1 := e1.map_smul (r : P.toExtension.Ring) x
      have he2 : e2 (@HSMul.hSMul P.Ring P.ker.Cotangent P.ker.Cotangent _ r (e1 x)) =
          r • e2 (e1 x) := e2.map_smul r (e1 x)
      have hs : @HSMul.hSMul P.toExtension.Ring P.toExtension.ker.Cotangent
            P.toExtension.ker.Cotangent _ (r : P.toExtension.Ring) (e1 x) =
          @HSMul.hSMul P.Ring P.ker.Cotangent P.ker.Cotangent _ r (e1 x) := rfl
      dsimp only [fwd] at h2 ⊢; rw [RingHom.id_apply, h1, h2]
      exact (congrArg e2 (he1.trans hs)).trans he2 }

/-- `quotientGeneratorsCotangentEquiv I` sends `Cotangent.mk ⟨p, hp⟩` to `I.toCotangent ⟨p, hp⟩`.
-/
@[simp]
theorem quotientGeneratorsCotangentEquiv_mk (I : Ideal (MvPolynomial (Fin n) A))
    (p : MvPolynomial (Fin n) A) (hp : p ∈ (quotientGenerators I).toExtension.ker) :
    quotientGeneratorsCotangentEquiv I (Algebra.Extension.Cotangent.mk ⟨p, hp⟩) =
      I.toCotangent ⟨p, (quotientGenerators_ker I).symm ▸ hp⟩ := by
  change Ideal.Cotangent.equivOfEq (quotientGenerators I).ker I (quotientGenerators_ker I)
      (Algebra.Extension.Cotangent.mk (P := (quotientGenerators I).toExtension) ⟨p, hp⟩).val = _
  rw [Algebra.Extension.Cotangent.val_mk]
  exact Ideal.Cotangent.equivOfEq_toCotangent _ I (quotientGenerators_ker I) ⟨p, hp⟩

end QuotientGenerators

section ConormalSplitting

variable {A : Type*} [CommRing A] {n : ℕ}

private lemma pderiv_rename_of_notMem_range {σ τ R : Type*} [CommSemiring R]
    {g : σ → τ} {y : τ} (hy : y ∉ Set.range g) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv y (MvPolynomial.rename g p) = 0 := by
  classical
  refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem ↦ hy ?_
  rcases Finset.mem_image.mp (MvPolynomial.vars_rename g p hmem) with ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

private lemma localized_conormal_split {I : Ideal (MvPolynomial (Fin n) A)}
    {γ : MvPolynomial (Fin n) A ⧸ I} (hγ : γ ∈ elkikIdeal I) :
    let B := MvPolynomial (Fin n) A ⧸ I
    let Sγ := Localization.Away γ
    let P := quotientGenerators I
    let coord : (Sγ ⊗[B] P.toExtension.CotangentSpace) ≃ₗ[Sγ] (Fin n → Sγ) :=
      (P.cotangentSpaceBasis.baseChange Sγ).equivFun
    let f : (Sγ ⊗[B] P.toExtension.Cotangent) →ₗ[Sγ] (Fin n → Sγ) :=
      coord.toLinearMap ∘ₗ P.toExtension.cotangentComplex.baseChange Sγ
    (∃ l : (Fin n → Sγ) →ₗ[Sγ] (Sγ ⊗[B] P.toExtension.Cotangent), l ∘ₗ f = LinearMap.id) ∧
      Nonempty (((Sγ ⊗[B] P.toExtension.Cotangent) × Ω[Sγ⁄A]) ≃ₗ[Sγ] (Fin n → Sγ)) := by
  intro B Sγ P coord f
  have hsm : Algebra.Smooth A Sγ := smooth_localizationAway_of_mem_elkikIdeal hγ
  have hfe : Algebra.FormallyEtale B Sγ :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Sγ) (Submonoid.powers γ)
  let Q := Algebra.Generators.localizationAway Sγ γ
  obtain ⟨x, hx⟩ := Algebra.Generators.Cotangent.surjective_map_ofComp (Q := Q) (P := P)
    (Algebra.Generators.cMulXSubOneCotangent Sγ γ)
  let eCot := Algebra.Generators.cotangentCompLocalizationAwayEquiv γ P hx
  have hfs_ring : Algebra.FormallySmooth A (Q.comp P).toExtension.Ring :=
    Algebra.instFormallySmoothMvPolynomial (Unit ⊕ Fin n)
  obtain ⟨l₀, hl₀⟩ :=
    (Algebra.Extension.formallySmooth_iff_split_injection (Q.comp P).toExtension).mp
      (inferInstanceAs (Algebra.FormallySmooth A Sγ))
  let iCot := LinearMap.liftBaseChange Sγ
    (Algebra.Extension.Cotangent.map (Q.toComp P).toExtensionHom)
  let iSpace := LinearMap.liftBaseChange Sγ
    (Algebra.Extension.CotangentSpace.map (Q.toComp P).toExtensionHom)
  let l₁ := LinearMap.fst Sγ (Sγ ⊗[B] P.toExtension.Cotangent) Q.toExtension.Cotangent ∘ₗ
    eCot.toLinearMap ∘ₗ l₀ ∘ₗ iSpace
  have hl₁ : l₁ ∘ₗ P.toExtension.cotangentComplex.baseChange Sγ = LinearMap.id := by
    refine LinearMap.ext fun a ↦ ?_
    change LinearMap.fst Sγ (Sγ ⊗[B] P.toExtension.Cotangent) Q.toExtension.Cotangent
      (eCot (l₀ (iSpace (P.toExtension.cotangentComplex.baseChange Sγ a)))) = a
    have hcomm := LinearMap.congr_fun
      (Algebra.Generators.H1Cotangent.map_comp_cotangentComplex_baseChange (Q := Q) (P := P)) a
    simp only [LinearMap.coe_comp, Function.comp_apply] at hcomm
    change iSpace (P.toExtension.cotangentComplex.baseChange Sγ a) =
      (Q.comp P).toExtension.cotangentComplex (iCot a) at hcomm
    have hl₀_apply := LinearMap.congr_fun hl₀ (iCot a)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at hl₀_apply
    have hinl := (Algebra.Generators.cotangentCompLocalizationAwayEquiv_symm_inl γ P hx a).symm
    change iCot a = eCot.symm (a, 0) at hinl
    rw [hcomm, hl₀_apply, hinl, eCot.apply_symm_apply]; rfl
  let l : (Fin n → Sγ) →ₗ[Sγ] (Sγ ⊗[B] P.toExtension.Cotangent) := l₁ ∘ₗ coord.symm.toLinearMap
  have hlf : l ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun a ↦ ?_
    change l₁ (coord.symm (coord (P.toExtension.cotangentComplex.baseChange Sγ a))) = a
    rw [coord.symm_apply_apply]; exact LinearMap.congr_fun hl₁ a
  refine ⟨⟨l, hlf⟩, ?_⟩
  let eKaehler : (Sγ ⊗[B] Ω[B⁄A]) ≃ₗ[Sγ] Ω[Sγ⁄A] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B Sγ
  let g₀ : (Sγ ⊗[B] P.toExtension.CotangentSpace) →ₗ[Sγ] Ω[Sγ⁄A] :=
    eKaehler.toLinearMap ∘ₗ P.toExtension.toKaehler.baseChange Sγ
  have hg₀_surj : Function.Surjective g₀ :=
    eKaehler.surjective.comp (LinearMap.baseChange_surjective Sγ P.toExtension.toKaehler_surjective)
  have hexact₀ : Function.Exact (P.toExtension.cotangentComplex.baseChange Sγ) g₀ :=
    (LinearEquiv.postcomp_exact_iff_exact (e := eKaehler)).mpr
      (lTensor_exact Sγ P.toExtension.exact_cotangentComplex_toKaehler
        P.toExtension.toKaehler_surjective)
  have hg_surj : Function.Surjective (g₀ ∘ₗ coord.symm.toLinearMap) :=
    hg₀_surj.comp coord.symm.surjective
  have hexact : Function.Exact f (g₀ ∘ₗ coord.symm.toLinearMap) :=
    (LinearEquiv.conj_exact_iff_exact _ _ coord).mpr hexact₀
  exact ⟨(hexact.splitInjectiveEquiv hg_surj ⟨l, hlf⟩).1.symm⟩

end ConormalSplitting

section DoubleVarsReduction

variable {A : Type*} [CommRing A] {n : ℕ}

private abbrev firstVarIncl (n : ℕ) : Fin n → Fin (2 * n) := Fin.castLE (by omega)
private abbrev secondVarIncl (n : ℕ) (j : Fin n) : Fin (2 * n) := ⟨n + j.1, by omega⟩

private lemma secondVarIncl_injective (n : ℕ) : Function.Injective (secondVarIncl n) := by
  intro i j hij; ext; have hval : n + i.1 = n + j.1 := congrArg Fin.val hij; omega

/-- The ideal `I' = (I, Y'_1, ..., Y'_n)` in `A[Y_1, ..., Y_n, Y'_1, ..., Y'_n]` generated by the
image of `I ⊆ A[Y_1, ..., Y_n]` in the first `n` variables together with the last `n` coordinate
variables. -/
noncomputable def doubleVarsIdeal (I : Ideal (MvPolynomial (Fin n) A)) :
    Ideal (MvPolynomial (Fin (2 * n)) A) :=
  I.map (MvPolynomial.rename (Fin.castLE (by omega) : Fin n → Fin (2 * n))) ⊔
    Ideal.span (Set.range fun j : Fin n ↦ MvPolynomial.X (⟨n + j.1, by omega⟩ : Fin (2 * n)))

/-- Defining equation for `doubleVarsIdeal`. -/
theorem doubleVarsIdeal_def (I : Ideal (MvPolynomial (Fin n) A)) :
    doubleVarsIdeal I =
      I.map (MvPolynomial.rename (Fin.castLE (by omega) : Fin n → Fin (2 * n))) ⊔
        Ideal.span
          (Set.range fun j : Fin n ↦ MvPolynomial.X (⟨n + j.1, by omega⟩ : Fin (2 * n))) := by
  rfl

/-- Renaming a polynomial in `I` into the first `n` variables places it in `doubleVarsIdeal I`.
-/
theorem rename_mem_doubleVarsIdeal {I : Ideal (MvPolynomial (Fin n) A)}
    {p : MvPolynomial (Fin n) A} (hp : p ∈ I) :
    MvPolynomial.rename (Fin.castLE (by omega) : Fin n → Fin (2 * n)) p ∈ doubleVarsIdeal I :=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp)

/-- Every extra variable `X ⟨n + j, _⟩` belongs to `doubleVarsIdeal I`. -/
theorem X_add_mem_doubleVarsIdeal (I : Ideal (MvPolynomial (Fin n) A)) (j : Fin n) :
    MvPolynomial.X (⟨n + j.1, by omega⟩ : Fin (2 * n)) ∈ doubleVarsIdeal I :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)

private noncomputable def doubleVarsRetract :
    MvPolynomial (Fin (2 * n)) A →ₐ[A] MvPolynomial (Fin n) A :=
  MvPolynomial.aeval fun k : Fin (2 * n) ↦
    if hk : k.1 < n then MvPolynomial.X ⟨k.1, hk⟩ else 0

private lemma doubleVarsRetract_comp_rename :
    (doubleVarsRetract (A := A) (n := n)).comp (MvPolynomial.rename (firstVarIncl n)) =
      AlgHom.id A (MvPolynomial (Fin n) A) := by
  ext j; simp [doubleVarsRetract, firstVarIncl, j.2]

private lemma doubleVarsRetract_rename (p : MvPolynomial (Fin n) A) :
    doubleVarsRetract (MvPolynomial.rename (firstVarIncl n) p) = p :=
  AlgHom.congr_fun doubleVarsRetract_comp_rename p

private lemma doubleVarsRetract_X_second (j : Fin n) :
    doubleVarsRetract (A := A) (MvPolynomial.X (secondVarIncl n j)) = 0 := by
  have hlt : ¬ (secondVarIncl n j).1 < n := by simp
  simp [doubleVarsRetract, hlt]

private lemma sub_rename_retract_mem_span_extra (q : MvPolynomial (Fin (2 * n)) A) :
    q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q) ∈
      Ideal.span (Set.range fun j : Fin n ↦ MvPolynomial.X (secondVarIncl n j)) := by
  set E : Ideal (MvPolynomial (Fin (2 * n)) A) :=
    Ideal.span (Set.range fun j : Fin n ↦ MvPolynomial.X (secondVarIncl n j))
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q₁ q₂ h₁ h₂ =>
    have hid : q₁ + q₂ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract (q₁ + q₂)) =
        (q₁ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q₁)) +
          (q₂ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q₂)) := by
      simp only [map_add]; ring
    rw [hid]; exact E.add_mem h₁ h₂
  | mul_X q k ih =>
    by_cases hk : k.1 < n
    · have hk_eq : MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract (MvPolynomial.X k)) =
          (MvPolynomial.X k : MvPolynomial (Fin (2 * n)) A) := by
        simp [doubleVarsRetract, hk, firstVarIncl]
      have hid : q * MvPolynomial.X k -
            MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract (q * MvPolynomial.X k)) =
          (q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q)) * MvPolynomial.X k := by
        rw [map_mul, map_mul, hk_eq]; ring
      rw [hid]; exact E.mul_mem_right _ ih
    · let j : Fin n := ⟨k.1 - n, by omega⟩
      have hkj : k = secondVarIncl n j := by ext; simp [j]; omega
      rw [hkj, map_mul, doubleVarsRetract_X_second, mul_zero, map_zero, sub_zero]
      exact E.mul_mem_left q (Ideal.subset_span ⟨j, rfl⟩)

private lemma mem_doubleVarsIdeal_iff {I : Ideal (MvPolynomial (Fin n) A)}
    {q : MvPolynomial (Fin (2 * n)) A} :
    q ∈ doubleVarsIdeal I ↔ doubleVarsRetract q ∈ I := by
  constructor
  · intro hq
    have hle : doubleVarsIdeal I ≤ I.comap (doubleVarsRetract (A := A) (n := n)).toRingHom := by
      rw [doubleVarsIdeal_def, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le,
        Set.range_subset_iff]
      refine ⟨fun p hp ↦ ?_, fun j ↦ ?_⟩
      · change doubleVarsRetract (MvPolynomial.rename (firstVarIncl n) p) ∈ I
        rwa [doubleVarsRetract_rename]
      · change doubleVarsRetract (MvPolynomial.X (secondVarIncl n j)) ∈ I
        rw [doubleVarsRetract_X_second]; exact I.zero_mem
    exact hle hq
  · intro hret
    simpa using (doubleVarsIdeal I).add_mem (rename_mem_doubleVarsIdeal hret)
      (Ideal.mem_sup_right (sub_rename_retract_mem_span_extra q))

/-- The canonical `A`-algebra isomorphism `(A[Y, Y'] / (I, Y')) ≃ₐ[A] (A[Y] / I)` sending the
first `n` variables to `Y_1, ..., Y_n` and killing the last `n` variables `Y'_1, ..., Y'_n`. -/
noncomputable def doubleVarsAlgEquiv (I : Ideal (MvPolynomial (Fin n) A)) :
    (MvPolynomial (Fin (2 * n)) A ⧸ doubleVarsIdeal I) ≃ₐ[A] (MvPolynomial (Fin n) A ⧸ I) := by
  let toQuot : MvPolynomial (Fin (2 * n)) A →ₐ[A] (MvPolynomial (Fin n) A ⧸ I) :=
    (Ideal.Quotient.mkₐ A I).comp doubleVarsRetract
  have hker_to : doubleVarsIdeal I ≤ RingHom.ker toQuot := fun q hq ↦ by
    rw [RingHom.mem_ker]; change Ideal.Quotient.mk I (doubleVarsRetract q) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_doubleVarsIdeal_iff.mp hq)
  let fwd := Ideal.Quotient.liftₐ (doubleVarsIdeal I) toQuot hker_to
  let fromPoly : MvPolynomial (Fin n) A →ₐ[A]
      (MvPolynomial (Fin (2 * n)) A ⧸ doubleVarsIdeal I) :=
    (Ideal.Quotient.mkₐ A (doubleVarsIdeal I)).comp (MvPolynomial.rename (firstVarIncl n))
  have hker_from : I ≤ RingHom.ker fromPoly := fun p hp ↦ by
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (doubleVarsIdeal I) (MvPolynomial.rename (firstVarIncl n) p) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (rename_mem_doubleVarsIdeal hp)
  let bwd := Ideal.Quotient.liftₐ I fromPoly hker_from
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext; ext j
    change Ideal.Quotient.mk I (doubleVarsRetract
      (MvPolynomial.rename (firstVarIncl n) (MvPolynomial.X j))) =
      Ideal.Quotient.mk I (MvPolynomial.X j)
    rw [doubleVarsRetract_rename]
  · apply Ideal.Quotient.algHom_ext; ext k
    change Ideal.Quotient.mk (doubleVarsIdeal I)
      (MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract (MvPolynomial.X k))) =
      Ideal.Quotient.mk (doubleVarsIdeal I) (MvPolynomial.X k)
    symm; rw [Ideal.Quotient.eq]
    exact Ideal.mem_sup_right (sub_rename_retract_mem_span_extra (MvPolynomial.X k))

/-- `(doubleVarsAlgEquiv I).symm` sends `Ideal.Quotient.mk I p` to the residue class of `p`
renamed into the first `n` variables. -/
@[simp]
theorem doubleVarsAlgEquiv_symm_mk (I : Ideal (MvPolynomial (Fin n) A))
    (p : MvPolynomial (Fin n) A) :
    (doubleVarsAlgEquiv I).symm (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (doubleVarsIdeal I)
        (MvPolynomial.rename (Fin.castLE (by omega) : Fin n → Fin (2 * n)) p) := by
  rfl

private lemma doubleVarsAlgEquiv_mk (I : Ideal (MvPolynomial (Fin n) A))
    (q : MvPolynomial (Fin (2 * n)) A) :
    doubleVarsAlgEquiv I (Ideal.Quotient.mk (doubleVarsIdeal I) q) =
      Ideal.Quotient.mk I (doubleVarsRetract q) := by
  rfl

/-- `doubleVarsAlgEquiv I` sends a polynomial in the first `n` variables to its residue class
modulo `I`. -/
@[simp]
theorem doubleVarsAlgEquiv_mk_rename (I : Ideal (MvPolynomial (Fin n) A))
    (p : MvPolynomial (Fin n) A) :
    doubleVarsAlgEquiv I
        (Ideal.Quotient.mk (doubleVarsIdeal I)
          (MvPolynomial.rename (Fin.castLE (by omega) : Fin n → Fin (2 * n)) p)) =
      Ideal.Quotient.mk I p := by
  rw [doubleVarsAlgEquiv_mk, doubleVarsRetract_rename]

/-- `doubleVarsAlgEquiv I` kills the residue class of each extra variable `X ⟨n + j, _⟩`. -/
@[simp]
theorem doubleVarsAlgEquiv_mk_X_add (I : Ideal (MvPolynomial (Fin n) A)) (j : Fin n) :
    doubleVarsAlgEquiv I
        (Ideal.Quotient.mk (doubleVarsIdeal I)
          (MvPolynomial.X (⟨n + j.1, by omega⟩ : Fin (2 * n)))) = 0 := by
  rw [doubleVarsAlgEquiv_mk, doubleVarsRetract_X_second, map_zero]

/-- Under `(doubleVarsAlgEquiv I).symm`, the Elkik ideal of `I` maps into the Elkik ideal of
`doubleVarsIdeal I`. -/
theorem elkikIdeal_map_doubleVarsAlgEquiv_symm_le (I : Ideal (MvPolynomial (Fin n) A)) :
    (elkikIdeal I).map (doubleVarsAlgEquiv I).symm.toRingHom ≤
      elkikIdeal (doubleVarsIdeal I) := by
  rw [Ideal.map_le_iff_le_comap, elkikIdeal_def]
  refine (isRadical_elkikIdeal (doubleVarsIdeal I) |>.comap
    (doubleVarsAlgEquiv I).symm.toRingHom).radical_le_iff.mpr ?_
  rw [rawElkikIdeal_le_iff]; intro r hr f
  rw [Ideal.map_le_iff_le_comap, multiplierMinorIdeal_le_iff]; intro L hL μ
  change (doubleVarsAlgEquiv I).symm (Ideal.Quotient.mk I _) ∈ elkikIdeal (doubleVarsIdeal I)
  rw [doubleVarsAlgEquiv_symm_mk]
  let f' : Fin r → MvPolynomial (Fin n) A := fun a ↦ (f a : MvPolynomial (Fin n) A)
  let g : Fin (r + n) → doubleVarsIdeal I := Fin.addCases
    (fun a : Fin r ↦ ⟨MvPolynomial.rename (firstVarIncl n) (f' a),
      rename_mem_doubleVarsIdeal (f a).2⟩)
    (fun j : Fin n ↦ ⟨MvPolynomial.X (secondVarIncl n j), X_add_mem_doubleVarsIdeal I j⟩)
  let g' : Fin (r + n) → MvPolynomial (Fin (2 * n)) A := fun k ↦ (g k : MvPolynomial _ A)
  have hcolon :
      MvPolynomial.rename (firstVarIncl n) L ∈
        (Ideal.span (Set.range g') : Submodule _ _).colon (doubleVarsIdeal I) := by
    rw [Submodule.mem_colon]; intro q hq
    have hL_ret := Submodule.mem_colon.mp hL _ (mem_doubleVarsIdeal_iff.mp hq)
    have hspan_f : (Ideal.span (Set.range f')).map (MvPolynomial.rename (firstVarIncl n)) ≤
        Ideal.span (Set.range g') := by
      rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨Fin.castAdd n a, by simp [g', g]⟩
    have hspan_extra :
        Ideal.span (Set.range fun j : Fin n ↦ MvPolynomial.X (secondVarIncl n j)) ≤
          Ideal.span (Set.range g') := by
      rw [Ideal.span_le, Set.range_subset_iff]; intro j
      exact Ideal.subset_span ⟨Fin.natAdd r j, by simp [g', g]⟩
    have h1 := hspan_f (Ideal.mem_map_of_mem (MvPolynomial.rename (firstVarIncl n)).toRingHom
      hL_ret)
    have h2 : MvPolynomial.rename (firstVarIncl n) L *
          (q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q)) ∈
        Ideal.span (Set.range g') :=
      (Ideal.span (Set.range g')).mul_mem_left _
        (hspan_extra (sub_rename_retract_mem_span_extra q))
    have hid : MvPolynomial.rename (firstVarIncl n) L • q =
        MvPolynomial.rename (firstVarIncl n) (L * doubleVarsRetract q) +
          MvPolynomial.rename (firstVarIncl n) L *
            (q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q)) := by
      rw [smul_eq_mul, map_mul]; ring
    rw [hid]; exact (Ideal.span (Set.range g')).add_mem h1 h2
  let μ'Fun : Fin (r + n) → Fin (2 * n) :=
    Fin.addCases (fun a : Fin r ↦ firstVarIncl n (μ a)) (fun j : Fin n ↦ secondVarIncl n j)
  have hμ'_inj : Function.Injective μ'Fun := by
    intro u v huv
    induction u using Fin.addCases <;> induction v using Fin.addCases
    · simp only [μ'Fun, Fin.addCases_left] at huv
      exact congrArg (Fin.castAdd n) (μ.injective (Fin.castLE_injective _ huv))
    · simp only [μ'Fun, Fin.addCases_left, Fin.addCases_right] at huv
      have hval := congrArg Fin.val huv; simp only [firstVarIncl, Fin.val_castLE] at hval; omega
    · simp only [μ'Fun, Fin.addCases_left, Fin.addCases_right] at huv
      have hval := congrArg Fin.val huv; simp only [firstVarIncl, Fin.val_castLE] at hval; omega
    · simp only [μ'Fun, Fin.addCases_right] at huv
      exact congrArg (Fin.natAdd r) (secondVarIncl_injective n huv)
  let μ' : Fin (r + n) ↪ Fin (2 * n) := ⟨μ'Fun, hμ'_inj⟩
  have hdet : ((jacobianMatrix g').submatrix id μ').det =
      MvPolynomial.rename (firstVarIncl n) (((jacobianMatrix f').submatrix id μ).det) := by
    let J' : Matrix (Fin (r + n)) (Fin (r + n)) (MvPolynomial (Fin (2 * n)) A) :=
      (jacobianMatrix g').submatrix id μ'
    let B : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) (MvPolynomial (Fin (2 * n)) A) :=
      Matrix.fromBlocks ((MvPolynomial.rename (firstVarIncl n)).toRingHom.mapMatrix
        ((jacobianMatrix f').submatrix id μ)) 0 0 1
    have hblocks : J'.submatrix finSumFinEquiv finSumFinEquiv = B := by
      apply Matrix.ext; rintro (a | i) (b | j) <;>
        simp only [J', g', g, μ', μ'Fun, B, jacobianMatrix_def, Matrix.submatrix_apply,
          Matrix.of_apply, id_eq, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Function.Embedding.coeFn_mk, Fin.addCases_left, Fin.addCases_right,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.zero_apply, Matrix.one_apply]
      · exact MvPolynomial.pderiv_rename (Fin.castLE_injective _) (μ b) (f' a)
      · exact pderiv_rename_of_notMem_range
          (fun ⟨x, hx⟩ ↦ by have h := congrArg Fin.val hx; simp at h; omega) (f' a)
      · exact MvPolynomial.pderiv_X_of_ne
          (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
      · rw [MvPolynomial.pderiv_X]; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, (secondVarIncl_injective n).ne hij]
    have hreidx : J'.det = (J'.submatrix finSumFinEquiv finSumFinEquiv).det := by
      rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm]
      congr 1; apply Matrix.ext; intro i j; simp
    rw [hreidx, hblocks]; dsimp only [B]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, ← RingHom.map_det]; rfl
  rw [map_mul, ← hdet]; exact mk_mul_submatrix_det_mem_elkikIdeal (by omega) g hcolon μ'

private lemma taylor_extra_mem_sq_doubleVarsIdeal (I : Ideal (MvPolynomial (Fin n) A))
    (q : MvPolynomial (Fin (2 * n)) A) :
    q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q) -
        ∑ j : Fin n,
          MvPolynomial.pderiv (secondVarIncl n j) q * MvPolynomial.X (secondVarIncl n j) ∈
      doubleVarsIdeal I ^ 2 := by
  set I' := doubleVarsIdeal I
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q₁ q₂ h₁ h₂ =>
    have hid : (q₁ + q₂) - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract (q₁ + q₂)) -
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) (q₁ + q₂) *
            MvPolynomial.X (secondVarIncl n j) =
        (q₁ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q₁) -
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q₁ *
            MvPolynomial.X (secondVarIncl n j)) +
        (q₂ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q₂) -
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q₂ *
            MvPolynomial.X (secondVarIncl n j)) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [hid]; exact (I' ^ 2).add_mem h₁ h₂
  | mul_X q k ih =>
    by_cases hk : k.1 < n
    · have hk_ret : MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract (MvPolynomial.X k)) =
          (MvPolynomial.X k : MvPolynomial (Fin (2 * n)) A) := by
        simp [doubleVarsRetract, hk, firstVarIncl]
      have hk_pderiv : ∀ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j)
            (MvPolynomial.X k : MvPolynomial (Fin (2 * n)) A) = 0 := fun j ↦
        MvPolynomial.pderiv_X_of_ne (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
      have hsum :
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) (q * MvPolynomial.X k) *
              MvPolynomial.X (secondVarIncl n j) =
            (∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q *
              MvPolynomial.X (secondVarIncl n j)) * MvPolynomial.X k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Derivation.leibniz, hk_pderiv j, smul_zero, zero_add, smul_eq_mul]; ring
      have hid : q * MvPolynomial.X k -
            MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract (q * MvPolynomial.X k)) -
            ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) (q * MvPolynomial.X k) *
              MvPolynomial.X (secondVarIncl n j) =
          (q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q) -
            ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q *
              MvPolynomial.X (secondVarIncl n j)) * MvPolynomial.X k := by
        rw [map_mul, map_mul, hk_ret, hsum]; ring
      rw [hid]; exact (I' ^ 2).mul_mem_right _ ih
    · let j₀ : Fin n := ⟨k.1 - n, by omega⟩
      have hkj : k = secondVarIncl n j₀ := by ext; simp [j₀]; omega
      rw [hkj, map_mul, doubleVarsRetract_X_second, mul_zero, map_zero, sub_zero]
      have hsplit : ∀ j : Fin n,
          MvPolynomial.pderiv (secondVarIncl n j) (q * MvPolynomial.X (secondVarIncl n j₀)) *
              MvPolynomial.X (secondVarIncl n j) =
            (if j = j₀ then q * MvPolynomial.X (secondVarIncl n j₀) else 0) +
              MvPolynomial.pderiv (secondVarIncl n j) q *
                (MvPolynomial.X (secondVarIncl n j₀) * MvPolynomial.X (secondVarIncl n j)) := by
        intro j; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        by_cases hjj : j = j₀
        · subst hjj; simp [MvPolynomial.pderiv_X]; ring
        · rw [MvPolynomial.pderiv_X_of_ne (fun h ↦ hjj (secondVarIncl_injective n h).symm)]
          simp [hjj]; ring
      have hsum :
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j)
              (q * MvPolynomial.X (secondVarIncl n j₀)) * MvPolynomial.X (secondVarIncl n j) =
            q * MvPolynomial.X (secondVarIncl n j₀) +
              ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q *
                (MvPolynomial.X (secondVarIncl n j₀) * MvPolynomial.X (secondVarIncl n j)) := by
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, sub_add_eq_sub_sub, sub_self, zero_sub]
      refine (I' ^ 2).neg_mem (Submodule.sum_mem (I' ^ 2) fun j _ ↦ (I' ^ 2).mul_mem_left _ ?_)
      rw [sq]; exact Ideal.mul_mem_mul (X_add_mem_doubleVarsIdeal I j₀)
        (X_add_mem_doubleVarsIdeal I j)

private noncomputable def cotangentOfAlgEquivDoubleVars (I : Ideal (MvPolynomial (Fin n) A)) :
    let P := quotientGenerators I
    let P'' := (quotientGenerators (doubleVarsIdeal I)).ofAlgEquiv (doubleVarsAlgEquiv I)
    P''.toExtension.Cotangent ≃ₗ[MvPolynomial (Fin n) A ⧸ I]
      P.toExtension.Cotangent × (Fin n → MvPolynomial (Fin n) A ⧸ I) := by
  intro P P''
  let B := MvPolynomial (Fin n) A ⧸ I
  let P' := quotientGenerators (doubleVarsIdeal I)
  have hkerP'' : P''.ker = doubleVarsIdeal I :=
    (P'.ker_ofAlgEquiv (doubleVarsAlgEquiv I)).trans (quotientGenerators_ker (doubleVarsIdeal I))
  let homInc : P.Hom P'' :=
    { val := fun j ↦ MvPolynomial.X (firstVarIncl n j)
      aeval_val := fun j ↦ by
        change MvPolynomial.aeval (⇑(doubleVarsAlgEquiv I) ∘ P'.val)
            (MvPolynomial.X (firstVarIncl n j)) = AlgHom.id A B (P.val j)
        rw [MvPolynomial.aeval_X, Function.comp_apply, quotientGenerators_val,
          quotientGenerators_val, AlgHom.id_apply, ← MvPolynomial.rename_X (firstVarIncl n) j]
        exact doubleVarsAlgEquiv_mk_rename I (MvPolynomial.X j) }
  have hInc_alg : homInc.toAlgHom = MvPolynomial.rename (firstVarIncl n) := by ext j; simp [homInc]
  let homRet : P''.Hom P :=
    { val := fun k ↦ if hk : k.1 < n then MvPolynomial.X ⟨k.1, hk⟩ else 0
      aeval_val := fun k ↦ by
        change MvPolynomial.aeval P.val (if hk : k.1 < n then MvPolynomial.X ⟨k.1, hk⟩ else 0) =
          doubleVarsAlgEquiv I (Ideal.Quotient.mk (doubleVarsIdeal I) (MvPolynomial.X k))
        rw [doubleVarsAlgEquiv_mk]
        by_cases hk : k.1 < n <;> simp [doubleVarsRetract, hk, P] }
  have hRet_alg : homRet.toAlgHom = doubleVarsRetract := by
    ext k; simp [homRet, doubleVarsRetract]
  have hRet_app : ∀ q : P''.toExtension.Ring,
      (homRet.toExtensionHom.toAlgHom q : MvPolynomial (Fin n) A) =
        doubleVarsRetract (q : MvPolynomial (Fin (2 * n)) A) := fun q ↦
    (Algebra.Generators.Hom.toExtensionHom_toAlgHom_apply P'' P homRet q).trans
      (AlgHom.congr_fun hRet_alg q)
  have hInc_app : ∀ p : P.toExtension.Ring,
      (homInc.toExtensionHom.toAlgHom p : MvPolynomial (Fin (2 * n)) A) =
        MvPolynomial.rename (firstVarIncl n) (p : MvPolynomial (Fin n) A) := fun p ↦
    (Algebra.Generators.Hom.toExtensionHom_toAlgHom_apply P P'' homInc p).trans
      (AlgHom.congr_fun hInc_alg p)
  let fstMap : P''.toExtension.Cotangent →ₗ[B] P.toExtension.Cotangent :=
    Algebra.Extension.Cotangent.map homRet.toExtensionHom
  let sndMap : P''.toExtension.Cotangent →ₗ[B] (Fin n → B) :=
    (Finsupp.linearEquivFunOnFinite B B (Fin n)).toLinearMap ∘ₗ
      P''.cotangentRestrict (secondVarIncl_injective n)
  let xExtra : Fin n → P''.toExtension.Cotangent := fun j ↦
    Algebra.Extension.Cotangent.mk ⟨(MvPolynomial.X (secondVarIncl n j) : P''.toExtension.Ring),
      by rw [show P''.toExtension.ker = P''.ker from rfl, hkerP'']
         exact X_add_mem_doubleVarsIdeal I j⟩
  refine LinearEquiv.ofLinearMap (fstMap.prod sndMap)
    ((Algebra.Extension.Cotangent.map homInc.toExtensionHom).coprod
      (Fintype.linearCombination B xExtra)) ?_ ?_
  · refine LinearMap.ext fun z ↦ ?_
    rcases z with ⟨x, v⟩
    obtain ⟨⟨(p : P.toExtension.Ring), hp⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
    ext1
    · change fstMap ((Algebra.Extension.Cotangent.map homInc.toExtensionHom).coprod
        (Fintype.linearCombination B xExtra) (Algebra.Extension.Cotangent.mk ⟨p, hp⟩, v)) = _
      dsimp only [fstMap]
      rw [LinearMap.coprod_apply, map_add, Algebra.Extension.Cotangent.map_mk,
        Algebra.Extension.Cotangent.map_mk]
      have hv_zero : Algebra.Extension.Cotangent.map homRet.toExtensionHom
          (Fintype.linearCombination B xExtra v) = 0 := by
        rw [Fintype.linearCombination_apply, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [LinearMap.map_smul, Algebra.Extension.Cotangent.map_mk]
        let xS : P''.toExtension.Ring := MvPolynomial.X (secondVarIncl n j)
        have hx0_val : (homRet.toExtensionHom.toAlgHom xS : MvPolynomial (Fin n) A) = 0 :=
          (hRet_app xS).trans (doubleVarsRetract_X_second j)
        have hx0 : Algebra.Extension.Cotangent.mk (P := P.toExtension)
            ⟨homRet.toExtensionHom.toAlgHom xS, by
              rw [show (homRet.toExtensionHom.toAlgHom xS : P.toExtension.Ring) = 0 from hx0_val]
              exact zero_mem _⟩ = 0 := by
          refine (Algebra.Extension.Cotangent.mk_eq_zero_iff _).mpr ?_
          change homRet.toExtensionHom.toAlgHom xS ∈ P.toExtension.ker ^ 2
          rw [show (homRet.toExtensionHom.toAlgHom xS : P.toExtension.Ring) = 0 from hx0_val]
          exact zero_mem _
        rw [hx0, smul_zero]
      rw [hv_zero, add_zero]
      refine (Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem _ _).mpr ?_
      change homRet.toExtensionHom.toAlgHom (homInc.toExtensionHom.toAlgHom p) - p ∈
        P.toExtension.ker ^ 2
      have hsub : homRet.toExtensionHom.toAlgHom (homInc.toExtensionHom.toAlgHom p) = p := by
        rw [hRet_app, hInc_app]; exact doubleVarsRetract_rename p
      rw [hsub, sub_self]; exact zero_mem _
    · ext j
      change sndMap ((Algebra.Extension.Cotangent.map homInc.toExtensionHom).coprod
        (Fintype.linearCombination B xExtra) (Algebra.Extension.Cotangent.mk ⟨p, hp⟩, v)) j = v j
      dsimp only [sndMap]
      rw [LinearMap.coprod_apply, map_add, LinearMap.coe_comp, Function.comp_apply,
        Pi.add_apply, Algebra.Extension.Cotangent.map_mk]
      have hinc_mem : homInc.toExtensionHom.toAlgHom p ∈ P''.toExtension.ker := by
        rw [hInc_app, show P''.toExtension.ker = P''.ker from rfl, hkerP'']
        exact rename_mem_doubleVarsIdeal ((quotientGenerators_ker I).symm ▸ hp)
      let yInc : P''.ker := ⟨homInc.toExtensionHom.toAlgHom p, hinc_mem⟩
      have hterm0 : (Finsupp.linearEquivFunOnFinite B B (Fin n))
          (P''.cotangentRestrict (secondVarIncl_injective n)
            (Algebra.Extension.Cotangent.mk (P := P''.toExtension) yInc)) j = 0 := by
        rw [Finsupp.linearEquivFunOnFinite_apply,
          congrFun (P''.cotangentRestrict_mk (secondVarIncl_injective n) yInc) j]
        have hpderiv0 : MvPolynomial.pderiv (secondVarIncl n j) (yInc : P''.Ring) = 0 := by
          rw [show (yInc : P''.Ring) = MvPolynomial.rename (firstVarIncl n) p from hInc_app p]
          refine pderiv_rename_of_notMem_range (fun ⟨i, hi⟩ ↦ ?_) p
          have hval := congrArg Fin.val hi; simp at hval; omega
        change MvPolynomial.aeval P''.val
          (MvPolynomial.pderiv (secondVarIncl n j) (yInc : P''.Ring)) = 0
        rw [hpderiv0, map_zero]
      change (Finsupp.linearEquivFunOnFinite B B (Fin n))
            (P''.cotangentRestrict (secondVarIncl_injective n)
              (Algebra.Extension.Cotangent.mk (P := P''.toExtension) yInc)) j +
          (Finsupp.linearEquivFunOnFinite B B (Fin n))
            (P''.cotangentRestrict (secondVarIncl_injective n)
              (Fintype.linearCombination B xExtra v)) j = v j
      rw [hterm0, zero_add, Fintype.linearCombination_apply, map_sum, map_sum, Finset.sum_apply]
      have hterm : ∀ j₀ : Fin n, (Finsupp.linearEquivFunOnFinite B B (Fin n))
            (P''.cotangentRestrict (secondVarIncl_injective n) (v j₀ • xExtra j₀)) j =
          if j₀ = j then v j else 0 := fun j₀ ↦ by
        rw [LinearMap.map_smul, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
          Finsupp.linearEquivFunOnFinite_apply]
        let xSec₀ : P''.ker := ⟨MvPolynomial.X (secondVarIncl n j₀),
          by rw [hkerP'']; exact X_add_mem_doubleVarsIdeal I j₀⟩
        have hcr := congrFun (P''.cotangentRestrict_mk (secondVarIncl_injective n) xSec₀) j
        change (P''.cotangentRestrict (secondVarIncl_injective n) (xExtra j₀)) j = _ at hcr
        rw [hcr, MvPolynomial.pderiv_X]; by_cases hjj : j₀ = j
        · subst hjj; simp
        · rw [Pi.single_eq_of_ne (fun h ↦ hjj (secondVarIncl_injective n h)), map_zero, mul_zero]
          simp [hjj]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · refine LinearMap.ext fun y ↦ ?_
    obtain ⟨⟨(q : P''.toExtension.Ring), hq⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective y
    change Algebra.Extension.Cotangent.map homInc.toExtensionHom
        (fstMap (Algebra.Extension.Cotangent.mk (P := P''.toExtension) ⟨q, hq⟩)) +
        Fintype.linearCombination B xExtra
          (sndMap (Algebra.Extension.Cotangent.mk (P := P''.toExtension) ⟨q, hq⟩)) =
      Algebra.Extension.Cotangent.mk (P := P''.toExtension) ⟨q, hq⟩
    rw [Fintype.linearCombination_apply]
    have hsmul_xExtra : ∀ j : Fin n,
        (sndMap (Algebra.Extension.Cotangent.mk (P := P''.toExtension) ⟨q, hq⟩) j) • xExtra j =
          Algebra.Extension.Cotangent.mk (P := P''.toExtension)
            ⟨(MvPolynomial.pderiv (secondVarIncl n j) (q : MvPolynomial (Fin (2 * n)) A) *
                MvPolynomial.X (secondVarIncl n j) : P''.toExtension.Ring),
              by rw [show P''.toExtension.ker = P''.ker from rfl, hkerP'']
                 exact (doubleVarsIdeal I).mul_mem_left _ (X_add_mem_doubleVarsIdeal I j)⟩ := by
      intro j; dsimp only [sndMap]
      let qCot : P''.ker := ⟨q, hq⟩
      change (Finsupp.linearEquivFunOnFinite B B (Fin n))
          (P''.cotangentRestrict (secondVarIncl_injective n)
            (Algebra.Extension.Cotangent.mk qCot)) j • xExtra j = _
      rw [Finsupp.linearEquivFunOnFinite_apply,
        congrFun (P''.cotangentRestrict_mk (secondVarIncl_injective n) qCot) j,
        ← P''.algebraMap_apply]
      let pDeriv : P''.toExtension.Ring :=
        MvPolynomial.pderiv (secondVarIncl n j) (q : MvPolynomial (Fin (2 * n)) A)
      let xSec : P''.toExtension.ker := ⟨MvPolynomial.X (secondVarIncl n j),
        by rw [show P''.toExtension.ker = P''.ker from rfl, hkerP'']
           exact X_add_mem_doubleVarsIdeal I j⟩
      exact (IsScalarTower.algebraMap_smul B pDeriv (xExtra j)).trans
        ((Algebra.Extension.Cotangent.mk (P := P''.toExtension)).map_smul pDeriv xSec).symm
    dsimp only [fstMap]; rw [Algebra.Extension.Cotangent.map_mk, Algebra.Extension.Cotangent.map_mk]
    simp_rw [hsmul_xExtra, ← map_sum, ← map_add]
    refine (Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem _ _).mpr ?_
    let q₀ : MvPolynomial (Fin (2 * n)) A := q
    have hmem_inc : homInc.toExtensionHom.toAlgHom (homRet.toExtensionHom.toAlgHom q) ∈
        P''.toExtension.ker := by
      have hret_mem : doubleVarsRetract q₀ ∈ I := mem_doubleVarsIdeal_iff.mp (hkerP'' ▸ hq)
      change (homInc.toExtensionHom.toAlgHom
        (homRet.toExtensionHom.toAlgHom q) : MvPolynomial (Fin (2 * n)) A) ∈ P''.toExtension.ker
      rw [hInc_app, hRet_app, show P''.toExtension.ker = P''.ker from rfl, hkerP'']
      exact rename_mem_doubleVarsIdeal hret_mem
    have hmem_term : ∀ j : Fin n,
        (MvPolynomial.pderiv (secondVarIncl n j) q₀ * MvPolynomial.X (secondVarIncl n j) :
          P''.toExtension.Ring) ∈ P''.toExtension.ker := fun j ↦ by
      rw [show P''.toExtension.ker = P''.ker from rfl, hkerP'']
      exact (doubleVarsIdeal I).mul_mem_left _ (X_add_mem_doubleVarsIdeal I j)
    let lhsKer : P''.toExtension.ker :=
      ⟨homInc.toExtensionHom.toAlgHom (homRet.toExtensionHom.toAlgHom q), hmem_inc⟩ +
        ∑ j : Fin n, ⟨MvPolynomial.pderiv (secondVarIncl n j) q₀ *
          MvPolynomial.X (secondVarIncl n j), hmem_term j⟩
    let lhsPoly : MvPolynomial (Fin (2 * n)) A := (lhsKer : P''.toExtension.Ring)
    have hsum_coe : lhsPoly - q₀ =
        -(q₀ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q₀) -
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q₀ *
            MvPolynomial.X (secondVarIncl n j)) := by
      have h1 : (homInc.toExtensionHom.toAlgHom (homRet.toExtensionHom.toAlgHom q) :
          MvPolynomial (Fin (2 * n)) A) =
          MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q₀) := by rw [hInc_app, hRet_app]
      have hlhs : lhsPoly = MvPolynomial.rename (firstVarIncl n) (doubleVarsRetract q₀) +
            ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q₀ *
              MvPolynomial.X (secondVarIncl n j) := by
        dsimp only [lhsPoly, lhsKer]; rw [Submodule.coe_add, Submodule.coe_sum]
        exact congrArg₂ (· + ·) h1 rfl
      rw [hlhs]; ring
    have hmem_poly : lhsPoly - q₀ ∈ doubleVarsIdeal I ^ 2 := by
      rw [hsum_coe]
      exact (doubleVarsIdeal I ^ 2).neg_mem (taylor_extra_mem_sq_doubleVarsIdeal I q₀)
    change (lhsPoly - q₀ : P''.toExtension.Ring) ∈ P''.toExtension.ker ^ 2
    rw [show P''.toExtension.ker = P''.ker from rfl, hkerP'']; exact hmem_poly

private noncomputable def tensorSemilinearEquiv {B₁ B₂ S₁ S₂ M₁ M₂ : Type*}
    [CommRing B₁] [CommRing B₂] [CommRing S₁] [CommRing S₂] [Algebra B₁ S₁] [Algebra B₂ S₂]
    [AddCommGroup M₁] [Module B₁ M₁] [AddCommGroup M₂] [Module B₂ M₂]
    (eB : B₁ ≃+* B₂) (eS : S₁ ≃+* S₂)
    [RingHomInvPair eS.toRingHom eS.symm.toRingHom]
    [RingHomInvPair eS.symm.toRingHom eS.toRingHom]
    (hcomp : ∀ b : B₁, eS (algebraMap B₁ S₁ b) = algebraMap B₂ S₂ (eB b))
    (fwdM : M₁ → M₂) (bwdM : M₂ → M₁)
    (haddM : ∀ x y, fwdM (x + y) = fwdM x + fwdM y)
    (hsmulM : ∀ b x, fwdM (b • x) = eB b • fwdM x)
    (hleftM : Function.LeftInverse bwdM fwdM) (hrightM : Function.RightInverse bwdM fwdM) :
    (S₁ ⊗[B₁] M₁) ≃ₛₗ[eS.toRingHom] (S₂ ⊗[B₂] M₂) := by
  let _instB₁ : RingHomInvPair eB.toRingHom eB.symm.toRingHom := RingHomInvPair.of_ringEquiv eB
  let _instB₂ : RingHomInvPair eB.symm.toRingHom eB.toRingHom := RingHomInvPair.of_ringEquiv_symm eB
  have hcomp_symm : ∀ b₂ : B₂, eS.symm (algebraMap B₂ S₂ b₂) = algebraMap B₁ S₁ (eB.symm b₂) :=
    fun b₂ ↦ by apply eS.injective; rw [eS.apply_symm_apply, hcomp, eB.apply_symm_apply]
  let eM : M₁ ≃ₛₗ[eB.toRingHom] M₂ :=
    { toFun := fwdM, invFun := bwdM, left_inv := hleftM, right_inv := hrightM,
      map_add' := haddM, map_smul' := hsmulM }
  let bil₁ : S₁ →ₛₗ[eB.toRingHom] M₁ →ₛₗ[eB.toRingHom] (S₂ ⊗[B₂] M₂) :=
    { toFun := fun s₁ ↦
        { toFun := fun m₁ ↦ eS s₁ ⊗ₜ[B₂] eM m₁
          map_add' := fun x y ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun b x ↦ by
            have hsm : eM (b • x) = eB b • eM x := eM.map_smulₛₗ b x
            change eS s₁ ⊗ₜ[B₂] eM (b • x) = eB b • (eS s₁ ⊗ₜ[B₂] eM x)
            rw [hsm, TensorProduct.tmul_smul] }
      map_add' := fun s t ↦ LinearMap.ext fun m₁ ↦ by
        change eS (s + t) ⊗ₜ[B₂] eM m₁ = eS s ⊗ₜ[B₂] eM m₁ + eS t ⊗ₜ[B₂] eM m₁
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun b s ↦ LinearMap.ext fun m₁ ↦ by
        change eS (b • s) ⊗ₜ[B₂] eM m₁ = eB b • (eS s ⊗ₜ[B₂] eM m₁)
        rw [Algebra.smul_def, map_mul, hcomp, ← Algebra.smul_def, ← TensorProduct.smul_tmul'] }
  let bil₂ : S₂ →ₛₗ[eB.symm.toRingHom] M₂ →ₛₗ[eB.symm.toRingHom] (S₁ ⊗[B₁] M₁) :=
    { toFun := fun s₂ ↦
        { toFun := fun m₂ ↦ eS.symm s₂ ⊗ₜ[B₁] eM.symm m₂
          map_add' := fun x y ↦ by
            have hadd := eM.symm.map_add x y
            change eS.symm s₂ ⊗ₜ[B₁] eM.symm (x + y) =
              eS.symm s₂ ⊗ₜ[B₁] eM.symm x + eS.symm s₂ ⊗ₜ[B₁] eM.symm y
            rw [hadd, TensorProduct.tmul_add]
          map_smul' := fun b₂ x ↦ by
            have hsm : eM.symm (b₂ • x) = eB.symm b₂ • eM.symm x := eM.symm.map_smulₛₗ b₂ x
            change eS.symm s₂ ⊗ₜ[B₁] eM.symm (b₂ • x) =
              eB.symm b₂ • (eS.symm s₂ ⊗ₜ[B₁] eM.symm x)
            rw [hsm, TensorProduct.tmul_smul] }
      map_add' := fun s t ↦ LinearMap.ext fun m₂ ↦ by
        change eS.symm (s + t) ⊗ₜ[B₁] eM.symm m₂ =
          eS.symm s ⊗ₜ[B₁] eM.symm m₂ + eS.symm t ⊗ₜ[B₁] eM.symm m₂
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun b₂ s ↦ LinearMap.ext fun m₂ ↦ by
        change eS.symm (b₂ • s) ⊗ₜ[B₁] eM.symm m₂ = eB.symm b₂ • (eS.symm s ⊗ₜ[B₁] eM.symm m₂)
        rw [Algebra.smul_def, map_mul, hcomp_symm, ← Algebra.smul_def, ← TensorProduct.smul_tmul'] }
  let fwd : (S₁ ⊗[B₁] M₁) →+ (S₂ ⊗[B₂] M₂) := (TensorProduct.lift bil₁).toAddMonoidHom
  let bwd : (S₂ ⊗[B₂] M₂) →+ (S₁ ⊗[B₁] M₁) := (TensorProduct.lift bil₂).toAddMonoidHom
  refine
    { toFun := fwd, invFun := bwd
      left_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul s₁ m₁ =>
          change TensorProduct.lift bil₂ (TensorProduct.lift bil₁ (s₁ ⊗ₜ[B₁] m₁)) = _
          rw [TensorProduct.lift.tmul]; change TensorProduct.lift bil₂ (eS s₁ ⊗ₜ[B₂] eM m₁) = _
          rw [TensorProduct.lift.tmul]; change eS.symm (eS s₁) ⊗ₜ[B₁] eM.symm (eM m₁) = _
          rw [eS.symm_apply_apply, eM.symm_apply_apply]
        | add x y hx hy => simp [map_add, hx, hy]
      right_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul s₂ m₂ =>
          change TensorProduct.lift bil₁ (TensorProduct.lift bil₂ (s₂ ⊗ₜ[B₂] m₂)) = _
          rw [TensorProduct.lift.tmul]
          change TensorProduct.lift bil₁ (eS.symm s₂ ⊗ₜ[B₁] eM.symm m₂) = _
          rw [TensorProduct.lift.tmul]; change eS (eS.symm s₂) ⊗ₜ[B₂] eM (eM.symm m₂) = _
          rw [eS.apply_symm_apply, eM.apply_symm_apply]
        | add x y hx hy => simp [map_add, hx, hy]
      map_add' := fwd.map_add
      map_smul' := fun c z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul s₁ m₁ =>
          change fwd (c • (s₁ ⊗ₜ[B₁] m₁)) = eS c • fwd (s₁ ⊗ₜ[B₁] m₁)
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change TensorProduct.lift bil₁ ((c * s₁) ⊗ₜ[B₁] m₁) =
            eS c • TensorProduct.lift bil₁ (s₁ ⊗ₜ[B₁] m₁)
          rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          change eS (c * s₁) ⊗ₜ[B₂] eM m₁ = eS c • (eS s₁ ⊗ₜ[B₂] eM m₁)
          rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

/-- If `γ ∈ elkikIdeal I` and `Ω[B_γ / A]` is a free `B_γ`-module (`B = A[Y_1, ..., Y_n] / I`),
then for `I' = doubleVarsIdeal I` and `γ' = (doubleVarsAlgEquiv I).symm γ`, the localized conormal
module `(I' / I'^2)_{γ'}` is a free `(A[Y, Y'] / I')_{γ'}`-module. -/
theorem free_cotangent_doubleVarsIdeal_localizationAway
    {I : Ideal (MvPolynomial (Fin n) A)} {γ : MvPolynomial (Fin n) A ⧸ I}
    (hγ : γ ∈ elkikIdeal I)
    (hfree : Module.Free (Localization.Away γ) Ω[Localization.Away γ⁄A]) :
    Module.Free (Localization.Away ((doubleVarsAlgEquiv I).symm γ))
      (Localization.Away ((doubleVarsAlgEquiv I).symm γ) ⊗[
        MvPolynomial (Fin (2 * n)) A ⧸ doubleVarsIdeal I]
        (quotientGenerators (doubleVarsIdeal I)).toExtension.Cotangent) := by
  classical
  let B := MvPolynomial (Fin n) A ⧸ I
  let B' := MvPolynomial (Fin (2 * n)) A ⧸ doubleVarsIdeal I
  let eAlg : B' ≃ₐ[A] B := doubleVarsAlgEquiv I
  let γ' : B' := eAlg.symm γ
  let Sγ := Localization.Away γ
  let Sγ' := Localization.Away γ'
  let P := quotientGenerators I
  let P' := quotientGenerators (doubleVarsIdeal I)
  let P'' := P'.ofAlgEquiv eAlg
  have hfree_Sγ : Module.Free Sγ (Sγ ⊗[B] P''.toExtension.Cotangent) := by
    rcases subsingleton_or_nontrivial Sγ with _ | _
    · exact Module.Free.of_subsingleton' _ _
    · obtain ⟨_, ⟨eCon⟩⟩ := localized_conormal_split hγ
      have hfin_K : Module.Finite Sγ Ω[Sγ⁄A] := Module.Finite.of_surjective
        (LinearMap.snd Sγ (Sγ ⊗[B] P.toExtension.Cotangent) Ω[Sγ⁄A] ∘ₗ eCon.symm.toLinearMap)
        (Prod.snd_surjective.comp eCon.symm.surjective)
      let d := Fintype.card (Module.Free.ChooseBasisIndex Sγ Ω[Sγ⁄A])
      let bK : Module.Basis (Fin d) Sγ Ω[Sγ⁄A] := (Module.Free.chooseBasis Sγ Ω[Sγ⁄A]).reindex
        (Fintype.equivFin (Module.Free.ChooseBasisIndex Sγ Ω[Sγ⁄A]))
      let emb : (Fin d → Sγ) →ₗ[Sγ] (Fin n → Sγ) :=
        eCon.toLinearMap ∘ₗ LinearMap.inr Sγ (Sγ ⊗[B] P.toExtension.Cotangent) Ω[Sγ⁄A] ∘ₗ
          bK.equivFun.symm.toLinearMap
      have hd_le : d ≤ n := StrongRankCondition.le_of_fin_injective emb
        (eCon.injective.comp (LinearMap.inr_injective.comp bK.equivFun.symm.injective))
      let eFinN : (Fin n → Sγ) ≃ₗ[Sγ] (Fin d → Sγ) × (Fin (n - d) → Sγ) :=
        (LinearEquiv.piCongrLeft Sγ (fun _ ↦ Sγ)
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd_le)))).symm.trans
          (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin (n - d)) Sγ Sγ)
      let eProd₁ : (Sγ ⊗[B] P''.toExtension.Cotangent) ≃ₗ[Sγ]
          (Sγ ⊗[B] P.toExtension.Cotangent) × (Sγ ⊗[B] (Fin n → B)) :=
        ((cotangentOfAlgEquivDoubleVars I).baseChange B Sγ _ _).trans
          (TensorProduct.prodRight B Sγ Sγ P.toExtension.Cotangent (Fin n → B))
      let eFreeN : (Sγ ⊗[B] (Fin n → B)) ≃ₗ[Sγ] (Fin n → Sγ) :=
        ((Pi.basisFun B (Fin n)).baseChange Sγ).equivFun
      let eTotal : (Sγ ⊗[B] P''.toExtension.Cotangent) ≃ₗ[Sγ]
          (Fin n → Sγ) × (Fin (n - d) → Sγ) :=
        eProd₁.trans <|
          (LinearEquiv.prodCongr (LinearEquiv.refl Sγ _) (eFreeN.trans eFinN)).trans <|
          (LinearEquiv.prodAssoc Sγ _ _ _).symm.trans <| LinearEquiv.prodCongr
            ((LinearEquiv.prodCongr (LinearEquiv.refl Sγ _) bK.equivFun.symm).trans eCon)
            (LinearEquiv.refl Sγ _)
      exact Module.Free.of_equiv' (Module.Free.of_basis (Pi.basisFun Sγ (Fin n ⊕ Fin (n - d))))
        (eTotal.trans
          (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin (n - d)) Sγ Sγ).symm).symm
  have hmap_sub : (Submonoid.powers γ').map eAlg.toRingEquiv.toMonoidHom = Submonoid.powers γ := by
    ext x; simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    exact ⟨by rintro ⟨y, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by simp [γ', map_pow]⟩,
      by rintro ⟨k, rfl⟩; exact ⟨γ' ^ k, ⟨k, rfl⟩, by simp [γ', map_pow]⟩⟩
  let eLoc : Sγ' ≃+* Sγ := IsLocalization.ringEquivOfRingEquiv Sγ' Sγ eAlg.toRingEquiv hmap_sub
  have hcomp_loc : ∀ b' : B', eLoc (algebraMap B' Sγ' b') = algebraMap B Sγ (eAlg b') :=
    fun b' ↦ IsLocalization.ringEquivOfRingEquiv_eq hmap_sub b'
  let _instLoc₁ : RingHomInvPair eLoc.toRingHom eLoc.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv eLoc
  let _instLoc₂ : RingHomInvPair eLoc.symm.toRingHom eLoc.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm eLoc
  have hker_eq : P'.ker = P''.ker := (P'.ker_ofAlgEquiv eAlg).symm
  let e1 := P'.toExtension.cotangentEquivCotangentKer
  let e2 : P'.ker.Cotangent ≃ₗ[P'.Ring] P''.ker.Cotangent :=
    Ideal.Cotangent.equivOfEq P'.ker P''.ker hker_eq
  let e3 := P''.toExtension.cotangentEquivCotangentKer
  let fwdM : P'.toExtension.Cotangent → P''.toExtension.Cotangent := fun x ↦ e3.symm (e2 (e1 x))
  let bwdM : P''.toExtension.Cotangent → P'.toExtension.Cotangent :=
    fun y ↦ e1.symm (e2.symm (e3 y))
  have haddM : ∀ x y, fwdM (x + y) = fwdM x + fwdM y := fun x y ↦ by
    dsimp only [fwdM]
    exact (congrArg e3.symm ((congrArg e2 (e1.map_add x y)).trans (e2.map_add (e1 x) (e1 y)))).trans
      (e3.symm.map_add (e2 (e1 x)) (e2 (e1 y)))
  have hleftM : Function.LeftInverse bwdM fwdM := fun x ↦ by
    dsimp only [fwdM, bwdM]
    exact (congrArg e1.symm ((congrArg e2.symm (e3.apply_symm_apply (e2 (e1 x)))).trans
      (e2.symm_apply_apply (e1 x)))).trans (e1.symm_apply_apply x)
  have hrightM : Function.RightInverse bwdM fwdM := fun y ↦ by
    dsimp only [fwdM, bwdM]
    exact (congrArg e3.symm ((congrArg e2 (e1.apply_symm_apply (e2.symm (e3 y)))).trans
      (e2.apply_symm_apply (e3 y)))).trans (e3.symm_apply_apply y)
  have hsmulM : ∀ (b' : B') (x : P'.toExtension.Cotangent),
      fwdM (b' • x) = eAlg.toRingEquiv b' • fwdM x := fun b' x ↦ by
    obtain ⟨(r : P'.Ring), rfl⟩ := P'.algebraMap_surjective b'
    have hr_eq : eAlg (algebraMap P'.Ring B' r) = algebraMap P''.Ring B r := by
      rw [P'.algebraMap_apply, P''.algebraMap_apply, P'.ofAlgEquiv_val,
        ← AlgHom.coe_ofClass eAlg, MvPolynomial.comp_aeval_apply]; rfl
    have h1 : algebraMap P'.Ring B' r • x = (r : P'.toExtension.Ring) • x :=
      IsScalarTower.algebraMap_smul B' (r : P'.toExtension.Ring) x
    let r'' : P''.toExtension.Ring := r
    have h2 : eAlg.toRingEquiv (algebraMap P'.Ring B' r) • fwdM x = r'' • fwdM x := by
      change eAlg (algebraMap P'.Ring B' r) • fwdM x = r'' • fwdM x
      rw [hr_eq]; exact IsScalarTower.algebraMap_smul B r'' (fwdM x)
    have he1 := e1.map_smul (r : P'.toExtension.Ring) x
    have he2 : e2 (@HSMul.hSMul P'.Ring P'.ker.Cotangent P'.ker.Cotangent _ r (e1 x)) =
        @HSMul.hSMul P'.Ring P''.ker.Cotangent P''.ker.Cotangent _ r (e2 (e1 x)) :=
      e2.map_smul r (e1 x)
    have he3 : e3.symm (@HSMul.hSMul P''.toExtension.Ring P''.toExtension.ker.Cotangent
          P''.toExtension.ker.Cotangent _ r'' (e2 (e1 x))) = r'' • e3.symm (e2 (e1 x)) :=
      e3.symm.map_smul r'' (e2 (e1 x))
    have hs1 : @HSMul.hSMul P'.toExtension.Ring P'.toExtension.ker.Cotangent
          P'.toExtension.ker.Cotangent _ (r : P'.toExtension.Ring) (e1 x) =
        @HSMul.hSMul P'.Ring P'.ker.Cotangent P'.ker.Cotangent _ r (e1 x) := rfl
    have hs2 : @HSMul.hSMul P'.Ring P''.ker.Cotangent P''.ker.Cotangent _ r (e2 (e1 x)) =
        @HSMul.hSMul P''.toExtension.Ring P''.toExtension.ker.Cotangent
          P''.toExtension.ker.Cotangent _ r'' (e2 (e1 x)) := rfl
    dsimp only [fwdM] at h2 ⊢; rw [h1, h2]
    exact (congrArg e3.symm ((congrArg e2 (he1.trans hs1)).trans (he2.trans hs2))).trans he3
  exact Module.Free.of_equiv (tensorSemilinearEquiv eAlg.toRingEquiv eLoc hcomp_loc
    fwdM bwdM haddM hsmulM hleftM hrightM).symm

end DoubleVarsReduction

section FreeCotangentToMultiplierMinor

variable {A : Type*} [CommRing A] {n : ℕ}

private lemma exists_pow_smul_eq_one_tmul {B S M : Type*} [CommRing B] [CommRing S] [Algebra B S]
    [AddCommGroup M] [Module B M] (γ : B) [IsLocalization.Away γ S] (z : S ⊗[B] M) :
    ∃ (m : ℕ) (x : M), (algebraMap B S γ) ^ m • z = (1 : S) ⊗ₜ[B] x := by
  induction z using TensorProduct.inductionOn with
  | tmul s y =>
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj γ s
    refine ⟨m, b • y, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hb, ← mul_one (algebraMap B S b),
      ← Algebra.smul_def, ← TensorProduct.smul_tmul]
  | add z₁ z₂ h₁ h₂ =>
    rcases h₁ with ⟨m₁, x₁, hx₁⟩; rcases h₂ with ⟨m₂, x₂, hx₂⟩
    refine ⟨m₁ + m₂, (γ ^ m₂) • x₁ + (γ ^ m₁) • x₂, ?_⟩
    have h1 : (algebraMap B S γ) ^ (m₁ + m₂) • z₁ = (1 : S) ⊗ₜ[B] ((γ ^ m₂) • x₁) := by
      rw [pow_add, mul_comm, mul_smul, hx₁, ← map_pow, TensorProduct.tmul_smul,
        IsScalarTower.algebraMap_smul]
    have h2 : (algebraMap B S γ) ^ (m₁ + m₂) • z₂ = (1 : S) ⊗ₜ[B] ((γ ^ m₁) • x₂) := by
      rw [pow_add, mul_smul, hx₂, ← map_pow, TensorProduct.tmul_smul,
        IsScalarTower.algebraMap_smul]
    rw [smul_add, h1, h2, TensorProduct.tmul_add]

private lemma det_mul_eq_sum_submatrix_det {S : Type*} [CommRing S] {r m : ℕ}
    (J : Matrix (Fin r) (Fin m) S) (C : Matrix (Fin m) (Fin r) S) :
    (J * C).det = ∑ p : Fin r → Fin m, (∏ i : Fin r, C (p i) i) * (J.submatrix id p).det := by
  classical
  rw [Matrix.det_apply']; simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.det_apply', Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.prod_mul_distrib]; simp only [Matrix.submatrix_apply, id_eq]; ring

/-- If `I` is finitely generated, `γ ∈ elkikIdeal I`, and the localized conormal module
`(I / I^2)_γ` is free over `B_γ` (`B = A[Y_1, ..., Y_n] / I`), then a positive power `γ^k` lies in
`((g) : I) Δ_g B` for some `r ≤ n` and `g : Fin r → I`. -/
theorem exists_pow_mem_multiplierMinorIdeal_of_free_cotangent
    {I : Ideal (MvPolynomial (Fin n) A)} (hI : I.FG)
    {γ : MvPolynomial (Fin n) A ⧸ I} (hγ : γ ∈ elkikIdeal I)
    (hfree : Module.Free (Localization.Away γ)
      (Localization.Away γ ⊗[MvPolynomial (Fin n) A ⧸ I]
        (quotientGenerators I).toExtension.Cotangent)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ r : ℕ, r ≤ n ∧ ∃ g : Fin r → I,
      γ ^ k ∈ (multiplierMinorIdeal I (fun i ↦ (g i : MvPolynomial (Fin n) A))).map
        (Ideal.Quotient.mk I) := by
  classical
  let R := MvPolynomial (Fin n) A
  let B := R ⧸ I
  let Sγ := Localization.Away γ
  let P := quotientGenerators I
  have hkerP : P.ker = I := quotientGenerators_ker I
  suffices hex0 : ∃ (k : ℕ) (r : ℕ), r ≤ n ∧ ∃ g : Fin r → I,
      γ ^ k ∈ (multiplierMinorIdeal I (fun i ↦ (g i : R))).map (Ideal.Quotient.mk I) by
    rcases hex0 with ⟨k, r, hr, g, hgk⟩
    refine ⟨k + 1, by omega, r, hr, g, ?_⟩
    rw [pow_succ]; exact Ideal.mul_mem_right γ _ hgk
  rcases subsingleton_or_nontrivial Sγ with hsub | hnontriv
  · have hzero_one : algebraMap B Sγ 1 = algebraMap B Sγ 0 := Subsingleton.elim _ _
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq γ hzero_one
    rw [mul_one, mul_zero] at hm
    refine ⟨m, 0, Nat.zero_le n, Fin.elim0, ?_⟩; rw [hm]; exact Ideal.zero_mem _
  · obtain ⟨⟨l, hlf⟩, _⟩ := localized_conormal_split hγ
    let coord : (Sγ ⊗[B] P.toExtension.CotangentSpace) ≃ₗ[Sγ] (Fin n → Sγ) :=
      (P.cotangentSpaceBasis.baseChange Sγ).equivFun
    let f : (Sγ ⊗[B] P.toExtension.Cotangent) →ₗ[Sγ] (Fin n → Sγ) :=
      coord.toLinearMap ∘ₗ P.toExtension.cotangentComplex.baseChange Sγ
    have hl_surj : Function.Surjective l :=
      Function.LeftInverse.surjective (LinearMap.congr_fun hlf)
    have hf_inj : Function.Injective f := Function.LeftInverse.injective (LinearMap.congr_fun hlf)
    have hfin_M : Module.Finite Sγ (Sγ ⊗[B] P.toExtension.Cotangent) :=
      Module.Finite.of_surjective l hl_surj
    let r := Fintype.card (Module.Free.ChooseBasisIndex Sγ (Sγ ⊗[B] P.toExtension.Cotangent))
    let b₀ : Module.Basis (Fin r) Sγ (Sγ ⊗[B] P.toExtension.Cotangent) :=
      (Module.Free.chooseBasis Sγ (Sγ ⊗[B] P.toExtension.Cotangent)).reindex
        (Fintype.equivFin (Module.Free.ChooseBasisIndex Sγ (Sγ ⊗[B] P.toExtension.Cotangent)))
    have hr_le : r ≤ n := StrongRankCondition.le_of_fin_injective
      (f ∘ₗ b₀.equivFun.symm.toLinearMap) (hf_inj.comp b₀.equivFun.symm.injective)
    have hclear : ∀ i : Fin r, ∃ (m : ℕ) (gi : I),
        (algebraMap B Sγ γ) ^ m • b₀ i = (1 : Sγ) ⊗ₜ[B]
          Algebra.Extension.Cotangent.mk (P := P.toExtension)
            ⟨(gi.1 : P.Ring), by
              rw [show P.toExtension.ker = P.ker from rfl, hkerP]; exact gi.2⟩ := by
      intro i; obtain ⟨m, x, hx⟩ := exists_pow_smul_eq_one_tmul γ (b₀ i)
      obtain ⟨⟨(p : R), hp⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
      exact ⟨m, ⟨p, by rw [← hkerP]; exact hp⟩, hx⟩
    choose mExp g hg_eq using hclear
    let g' : Fin r → R := fun i ↦ (g i : R)
    let uScale : Fin r → Sγˣ := fun i ↦
      ((IsLocalization.Away.algebraMap_isUnit γ).pow (mExp i)).unit
    let b : Module.Basis (Fin r) Sγ (Sγ ⊗[B] P.toExtension.Cotangent) := b₀.unitsSMul uScale
    have hb_apply : ∀ i : Fin r, b i = (1 : Sγ) ⊗ₜ[B]
        Algebra.Extension.Cotangent.mk (P := P.toExtension)
          ⟨(g' i : P.Ring), by
            rw [show P.toExtension.ker = P.ker from rfl, hkerP]; exact (g i).2⟩ :=
      fun i ↦ by rw [Module.Basis.unitsSMul_apply]; exact hg_eq i
    obtain ⟨γ₀, hγ₀⟩ := Ideal.Quotient.mk_surjective γ
    let R₀ := Localization.Away γ₀
    let I₀ : Ideal R₀ := I.map (algebraMap R R₀)
    let G₀ : Ideal R₀ := (Ideal.span (Set.range g')).map (algebraMap R R₀)
    have hsmul_cot :
        ∀ (a y : P.Ring) (hy : y ∈ P.ker),
          Ideal.Quotient.mk I a • Algebra.Extension.Cotangent.mk (P := P.toExtension) ⟨y, hy⟩ =
            Algebra.Extension.Cotangent.mk (P := P.toExtension)
              ⟨a * y, P.ker.mul_mem_left a hy⟩ := by
      intro a y hy
      have hr : Ideal.Quotient.mk I a = algebraMap P.Ring B a :=
        (quotientGenerators_algebraMap I a).symm
      let a' : P.toExtension.Ring := a
      let x' : P.toExtension.ker := ⟨y, hy⟩
      have hs : a' • Algebra.Extension.Cotangent.mk (P := P.toExtension) x' =
          Algebra.Extension.Cotangent.mk (P := P.toExtension) (a' • x') :=
        ((Algebra.Extension.Cotangent.mk (P := P.toExtension)).map_smul a' x').symm
      have hsm : Ideal.Quotient.mk I a • Algebra.Extension.Cotangent.mk (P := P.toExtension) x' =
          a' • Algebra.Extension.Cotangent.mk (P := P.toExtension) x' := by
        rw [hr]; exact IsScalarTower.algebraMap_smul B a' _
      exact hsm.trans hs
    have halg_tmul : ∀ (c : B) (z : P.toExtension.Cotangent),
        algebraMap B Sγ c • ((1 : Sγ) ⊗ₜ[B] z) = (1 : Sγ) ⊗ₜ[B] (c • z) := fun c z ↦ by
      rw [IsScalarTower.algebraMap_smul Sγ c ((1 : Sγ) ⊗ₜ[B] z), ← TensorProduct.tmul_smul]
    have hI₀_le : I₀ ≤ G₀ ⊔ I₀ • I₀ := by
      rw [Ideal.map_le_iff_le_comap]; intro p hp; rw [Ideal.mem_comap]
      let xp : P.toExtension.Cotangent :=
        Algebra.Extension.Cotangent.mk (P := P.toExtension)
          ⟨(p : P.Ring), by rw [show P.toExtension.ker = P.ker from rfl, hkerP]; exact hp⟩
      let c : Fin r → Sγ := fun i ↦ b.repr ((1 : Sγ) ⊗ₜ[B] xp) i
      have hexp_b : (1 : Sγ) ⊗ₜ[B] xp = ∑ i : Fin r, c i • b i :=
        (b.sum_repr ((1 : Sγ) ⊗ₜ[B] xp)).symm
      choose dExp bNum hbNum using fun i : Fin r ↦ IsLocalization.Away.surj γ (c i)
      let D : ℕ := ∑ i : Fin r, dExp i
      have hd_le : ∀ i : Fin r, dExp i ≤ D := fun i ↦
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      choose qLift hqLift using fun i : Fin r ↦
        Ideal.Quotient.mk_surjective (bNum i * γ ^ (D - dExp i))
      have hscale_c : ∀ i : Fin r,
          (algebraMap B Sγ γ) ^ D * c i = algebraMap B Sγ (Ideal.Quotient.mk I (qLift i)) := by
        intro i; rw [hqLift, map_mul, map_pow, ← hbNum i]
        have hpow : (algebraMap B Sγ γ) ^ D =
            (algebraMap B Sγ γ) ^ dExp i * (algebraMap B Sγ γ) ^ (D - dExp i) := by
          rw [← pow_add, Nat.add_sub_of_le (hd_le i)]
        rw [hpow]; ring
      let wPoly : R := γ₀ ^ D * p - ∑ i : Fin r, qLift i * g' i
      have hwPoly_mem : wPoly ∈ I :=
        I.sub_mem (I.mul_mem_left _ hp) (Submodule.sum_mem I fun i _ ↦ I.mul_mem_left _ (g i).2)
      let wCot : P.toExtension.Cotangent := Algebra.Extension.Cotangent.mk (P := P.toExtension)
        ⟨(wPoly : P.Ring),
          by rw [show P.toExtension.ker = P.ker from rfl, hkerP]; exact hwPoly_mem⟩
      have htmul_zero : (1 : Sγ) ⊗ₜ[B] wCot = 0 := by
        let xL_ker : P.toExtension.ker := ⟨(γ₀ ^ D * p : P.Ring),
          by rw [show P.toExtension.ker = P.ker from rfl, hkerP]; exact I.mul_mem_left _ hp⟩
        let xR_ker : P.toExtension.ker := ⟨(∑ i : Fin r, qLift i * g' i : P.Ring),
          by rw [show P.toExtension.ker = P.ker from rfl, hkerP]
             exact Submodule.sum_mem I fun i _ ↦ I.mul_mem_left _ (g i).2⟩
        let xL : P.toExtension.Cotangent := Algebra.Extension.Cotangent.mk xL_ker
        let xR : P.toExtension.Cotangent := Algebra.Extension.Cotangent.mk xR_ker
        have hD_xp : (algebraMap B Sγ γ) ^ D • ((1 : Sγ) ⊗ₜ[B] xp) = (1 : Sγ) ⊗ₜ[B] xL := by
          rw [← map_pow, halg_tmul]; congr 1
          have hγD : γ ^ D = Ideal.Quotient.mk I (γ₀ ^ D) := by rw [← hγ₀, map_pow]
          rw [hγD]; exact hsmul_cot (γ₀ ^ D) p _
        have hD_rhs :
            (algebraMap B Sγ γ) ^ D • (∑ i : Fin r, c i • b i) = (1 : Sγ) ⊗ₜ[B] xR := by
          rw [Finset.smul_sum]
          have hterm : ∀ i : Fin r,
              (algebraMap B Sγ γ) ^ D • (c i • b i) =
                (1 : Sγ) ⊗ₜ[B] Algebra.Extension.Cotangent.mk (P := P.toExtension)
                  ⟨(qLift i * g' i : P.Ring),
                    by rw [show P.toExtension.ker = P.ker from rfl, hkerP]
                       exact I.mul_mem_left _ (g i).2⟩ := by
            intro i; have hbi := hb_apply i; rw [smul_smul, hscale_c i, hbi, halg_tmul]
            exact congrArg ((1 : Sγ) ⊗ₜ[B] ·) (hsmul_cot (qLift i) (g' i) _)
          simp_rw [hterm, ← TensorProduct.tmul_sum, ← map_sum]
          have hxR_eq : (∑ i : Fin r, (⟨(qLift i * g' i : P.Ring),
              by rw [show P.toExtension.ker = P.ker from rfl, hkerP]
                 exact I.mul_mem_left _ (g i).2⟩ : P.toExtension.ker)) = xR_ker := by
            ext1; exact Submodule.coe_sum P.toExtension.ker _ _
          exact congrArg ((1 : Sγ) ⊗ₜ[B] Algebra.Extension.Cotangent.mk ·) hxR_eq
        have hw_diff : xL - xR = wCot := by dsimp only [xL, xR, wCot]; rw [← map_sub]; congr 1
        have heq_tmul : (1 : Sγ) ⊗ₜ[B] xL = (1 : Sγ) ⊗ₜ[B] xR := by
          rw [← hD_xp, ← hD_rhs, hexp_b]
        rw [← sub_eq_zero, ← TensorProduct.tmul_sub, hw_diff] at heq_tmul; exact heq_tmul
      obtain ⟨⟨_, t, rfl⟩, ht_zero⟩ :=
        (IsLocalizedModule.eq_zero_iff (Submonoid.powers γ)
          (TensorProduct.mk B Sγ P.toExtension.Cotangent 1)).mp htmul_zero
      change (γ ^ t) • wCot = 0 at ht_zero
      rw [← hγ₀, ← map_pow, hsmul_cot (γ₀ ^ t) wPoly _] at ht_zero
      have hmem_sq : γ₀ ^ t * wPoly ∈ I ^ 2 := by
        rw [← hkerP]; exact (Algebra.Extension.Cotangent.mk_eq_zero_iff _).mp ht_zero
      have huR₀ : IsUnit (algebraMap R R₀ γ₀ ^ (t + D)) :=
        (IsLocalization.Away.algebraMap_isUnit γ₀).pow (t + D)
      have hG_part : algebraMap R R₀ (∑ i : Fin r, (γ₀ ^ t * qLift i) * g' i) ∈ G₀ :=
        Ideal.mem_map_of_mem _ (Submodule.sum_mem _ fun i _ ↦
          (Ideal.span (Set.range g')).mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩))
      have hI2_part : algebraMap R R₀ (γ₀ ^ t * wPoly) ∈ I₀ • I₀ := by
        rw [smul_eq_mul, ← sq, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hmem_sq
      have hsum_mem : algebraMap R R₀ (γ₀ ^ (t + D) * p) ∈ G₀ ⊔ I₀ • I₀ := by
        have hid : γ₀ ^ (t + D) * p =
            (∑ i : Fin r, (γ₀ ^ t * qLift i) * g' i) + γ₀ ^ t * wPoly := by
          dsimp only [wPoly]; rw [pow_add, mul_assoc, mul_sub, Finset.mul_sum]
          simp_rw [mul_assoc]; abel
        rw [hid, map_add]; exact Submodule.add_mem_sup hG_part hI2_part
      rw [map_mul, map_pow] at hsum_mem
      have hinv := (G₀ ⊔ I₀ • I₀).mul_mem_left (↑huR₀.unit⁻¹ : R₀) hsum_mem
      rw [← mul_assoc] at hinv; rwa [huR₀.val_inv_mul, one_mul] at hinv
    have hI₀_fg : I₀.FG := hI.map (algebraMap R R₀)
    obtain ⟨u, hu_sub, hu_smul⟩ :=
      Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hI₀_fg le_rfl hI₀_le
    obtain ⟨m₁, a₀, ha₀⟩ := IsLocalization.Away.surj γ₀ u
    have ha₀_diff_map : algebraMap R R₀ (a₀ - γ₀ ^ m₁) ∈ I₀ := by
      have hid : algebraMap R R₀ (a₀ - γ₀ ^ m₁) = (u - 1) * algebraMap R R₀ γ₀ ^ m₁ := by
        rw [map_sub, map_pow, ← ha₀]; ring
      rw [hid]; exact I₀.mul_mem_right _ hu_sub
    rcases (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers γ₀) R₀).mp ha₀_diff_map with
      ⟨⟨yI, ⟨_, m₂, rfl⟩⟩, hyI⟩
    dsimp only at hyI; rw [← map_mul] at hyI
    obtain ⟨m₃, hm₃⟩ := IsLocalization.Away.exists_of_eq γ₀ hyI
    let a₁ : R := γ₀ ^ (m₂ + m₃) * a₀
    let e₁ : ℕ := m₁ + m₂ + m₃
    have ha₁_mod : a₁ - γ₀ ^ e₁ ∈ I := by
      have hid : a₁ - γ₀ ^ e₁ = γ₀ ^ m₃ * ((a₀ - γ₀ ^ m₁) * γ₀ ^ m₂) := by
        dsimp only [a₁, e₁]; simp only [pow_add]; ring
      rw [hid, hm₃]; exact I.mul_mem_left _ yI.2
    have ha₁_loc : algebraMap R R₀ a₁ = u * algebraMap R R₀ γ₀ ^ e₁ := by
      dsimp only [a₁, e₁]
      rw [map_mul, pow_add γ₀ m₂ m₃, map_mul, map_pow, map_pow, ← ha₀,
        pow_add (algebraMap R R₀ γ₀), pow_add (algebraMap R R₀ γ₀)]; ring
    rcases hI with ⟨S₀, hS₀⟩
    have hS₀_colon : ∀ s : S₀, ∃ t : ℕ, γ₀ ^ t * (a₁ * s.1) ∈ Ideal.span (Set.range g') := by
      intro s
      have hs_G₀ : algebraMap R R₀ (a₁ * s.1) ∈ G₀ := by
        rw [map_mul, ha₁_loc, mul_right_comm]
        exact G₀.mul_mem_right _ (hu_smul (Submodule.smul_mem_pointwise_smul _ u I₀
          (Ideal.mem_map_of_mem _ (hS₀ ▸ Ideal.subset_span s.2))))
      rcases (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers γ₀) R₀).mp hs_G₀ with
        ⟨⟨yG, ⟨_, t₁, rfl⟩⟩, hyG⟩
      dsimp only at hyG; rw [← map_mul] at hyG
      obtain ⟨t₂, ht₂⟩ := IsLocalization.Away.exists_of_eq γ₀ hyG
      refine ⟨t₁ + t₂, ?_⟩
      have hid : γ₀ ^ (t₁ + t₂) * (a₁ * s.1) = γ₀ ^ t₂ * (a₁ * s.1 * γ₀ ^ t₁) := by
        rw [pow_add]; ring
      rw [hid, ht₂]; exact (Ideal.span (Set.range g')).mul_mem_left _ yG.2
    choose tExp htExp using hS₀_colon
    let T : ℕ := ∑ s : S₀, tExp s
    let L' : R := γ₀ ^ T * a₁
    have hL'_colon : L' ∈ (Ideal.span (Set.range g') : Submodule R R).colon I := by
      rw [Submodule.mem_colon, ← hS₀]; intro p hp
      refine Submodule.span_induction (fun s hs ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [smul_add]; exact (Ideal.span (Set.range g')).add_mem hx hy)
        (fun c x _ hx ↦ by rw [smul_comm]; exact (Ideal.span (Set.range g')).smul_mem c hx) hp
      have hts_le : tExp ⟨s, hs⟩ ≤ T :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨s, hs⟩ : S₀))
      have hid : L' • s = γ₀ ^ (T - tExp ⟨s, hs⟩) * (γ₀ ^ tExp ⟨s, hs⟩ * (a₁ * s)) := by
        change (γ₀ ^ T * a₁) * s = _
        calc
          γ₀ ^ T * a₁ * s = (γ₀ ^ (T - tExp ⟨s, hs⟩) * γ₀ ^ tExp ⟨s, hs⟩) * (a₁ * s) := by
            rw [← pow_add, Nat.sub_add_cancel hts_le, mul_assoc]
          _ = γ₀ ^ (T - tExp ⟨s, hs⟩) * (γ₀ ^ tExp ⟨s, hs⟩ * (a₁ * s)) := by ring
      rw [hid]; exact (Ideal.span (Set.range g')).mul_mem_left _ (htExp ⟨s, hs⟩)
    have hL'_mk : Ideal.Quotient.mk I L' = γ ^ (T + e₁) := by
      dsimp only [L']
      rw [map_mul, map_pow, hγ₀, Ideal.Quotient.eq.mpr ha₁_mod, map_pow, hγ₀, ← pow_add]
    let φJ : (Fin r → Sγ) →ₗ[Sγ] (Fin n → Sγ) := f ∘ₗ b.equivFun.symm.toLinearMap
    let ψJ : (Fin n → Sγ) →ₗ[Sγ] (Fin r → Sγ) := b.equivFun.toLinearMap ∘ₗ l
    have hψφ : ψJ ∘ₗ φJ = LinearMap.id := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      simp only [ψJ, φJ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      change b.equivFun (l (f (b.equivFun.symm v))) i = v i
      have hlf_v := LinearMap.congr_fun hlf (b.equivFun.symm v)
      change l (f (b.equivFun.symm v)) = b.equivFun.symm v at hlf_v
      rw [hlf_v, b.equivFun.apply_symm_apply]
    have hφJ_entry : ∀ (i : Fin r) (j : Fin n),
        φJ (Pi.single i 1) j = algebraMap R Sγ (jacobianMatrix g' i j) := by
      intro i j
      simp only [φJ, f, coord, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.equivFun_symm_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hb_apply i]
      let gi : P.toExtension.ker := ⟨(g' i : P.Ring),
        by rw [show P.toExtension.ker = P.ker from rfl, hkerP]; exact (g i).2⟩
      change (P.cotangentSpaceBasis.baseChange Sγ).equivFun
          (P.toExtension.cotangentComplex.baseChange Sγ
            ((1 : Sγ) ⊗ₜ[B] Algebra.Extension.Cotangent.mk gi)) j = _
      rw [LinearMap.baseChange_tmul, Algebra.Extension.cotangentComplex_mk,
        Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
        Algebra.Generators.cotangentSpaceBasis_repr_one_tmul]
      dsimp only [gi]
      rw [Algebra.smul_def, mul_one, ← P.algebraMap_apply, quotientGenerators_algebraMap,
        jacobianMatrix_apply]; rfl
    let Jγ : Matrix (Fin r) (Fin n) Sγ :=
      Matrix.of fun i j ↦ algebraMap R Sγ (jacobianMatrix g' i j)
    let Cmat : Matrix (Fin n) (Fin r) Sγ := Matrix.of fun j k ↦ ψJ (Pi.single j 1) k
    have hJC : Jγ * Cmat = 1 := by
      ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : ∑ j : Fin n, Jγ i j * Cmat j k = ψJ (φJ (Pi.single i 1)) k := by
        have hvec : φJ (Pi.single i 1) = ∑ j : Fin n, Jγ i j • Pi.single j (1 : Sγ) := by
          ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, hφJ_entry, Jγ, Matrix.of_apply]
          rw [Finset.sum_ite_eq]; simp
        rw [hvec, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]; rfl
      rw [hsum]
      have hid := LinearMap.congr_fun hψφ (Pi.single i 1)
      change ψJ (φJ (Pi.single i 1)) = Pi.single i 1 at hid
      rw [hid]; by_cases hik : i = k <;> simp [hik]
    have hone_minor :
        (1 : Sγ) ∈ ((jacobianMinorIdeal g').map (Ideal.Quotient.mk I)).map (algebraMap B Sγ) := by
      have hdet1 : (1 : Sγ) = (Jγ * Cmat).det := by rw [hJC, Matrix.det_one]
      rw [hdet1, det_mul_eq_sum_submatrix_det]; refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hp : Function.Injective p
      · let μ : Fin r ↪ Fin n := ⟨p, hp⟩
        refine Ideal.mul_mem_left _ _ ?_
        have hsub : (Jγ.submatrix id p).det =
            algebraMap B Sγ (Ideal.Quotient.mk I (((jacobianMatrix g').submatrix id μ).det)) := by
          have hcomp : algebraMap R Sγ = (algebraMap B Sγ).comp (Ideal.Quotient.mk I) := rfl
          have hmat : Jγ.submatrix id p =
              (algebraMap R Sγ).mapMatrix ((jacobianMatrix g').submatrix id μ) := by
            ext i k; simp [Jγ, μ]
          rw [hmat, ← RingHom.map_det, hcomp, RingHom.comp_apply]
        rw [hsub]
        exact Ideal.mem_map_of_mem _
          (Ideal.mem_map_of_mem _ (submatrix_det_mem_jacobianMinorIdeal g' μ))
      · have hnot : ∃ j₁ j₂ : Fin r, p j₁ = p j₂ ∧ j₁ ≠ j₂ := by simpa [Function.Injective] using hp
        rcases hnot with ⟨j₁, j₂, hpj, hjne⟩
        rw [Matrix.det_zero_of_column_eq hjne (fun k ↦ by simp [hpj]), mul_zero]
        exact Ideal.zero_mem _
    rcases (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers γ) Sγ).mp hone_minor with
      ⟨⟨yM, ⟨_, s₁, rfl⟩⟩, hyM⟩
    dsimp only at hyM; rw [one_mul] at hyM
    obtain ⟨s₂, hs₂⟩ := IsLocalization.Away.exists_of_eq γ hyM.symm
    have hpow_minor : γ ^ (s₂ + s₁) ∈ (jacobianMinorIdeal g').map (Ideal.Quotient.mk I) := by
      rw [pow_add, ← hs₂]
      exact (Ideal.map (Ideal.Quotient.mk I) (jacobianMinorIdeal g')).mul_mem_left (γ ^ s₂) yM.2
    obtain ⟨M', hM'_mem, hM'_mk⟩ :=
      (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).mp
        hpow_minor
    refine ⟨(T + e₁) + (s₂ + s₁), r, hr_le, g, ?_⟩
    rw [pow_add, ← hL'_mk, ← hM'_mk, ← map_mul]
    exact Ideal.mem_map_of_mem _ (mul_mem_multiplierMinorIdeal hL'_colon hM'_mem)

/-- Over a Noetherian base ring `A`, if `γ ∈ elkikIdeal I` and `(I / I^2)_γ` is free over `B_γ`
(`B = A[Y_1, ..., Y_n] / I`), then a positive power `γ^k` lies in `((g) : I) Δ_g B` for some
`r ≤ n` and `g : Fin r → I`. -/
theorem exists_pow_mem_multiplierMinorIdeal_of_free_cotangent_of_isNoetherianRing
    [IsNoetherianRing A] {I : Ideal (MvPolynomial (Fin n) A)}
    {γ : MvPolynomial (Fin n) A ⧸ I} (hγ : γ ∈ elkikIdeal I)
    (hfree : Module.Free (Localization.Away γ)
      (Localization.Away γ ⊗[MvPolynomial (Fin n) A ⧸ I]
        (quotientGenerators I).toExtension.Cotangent)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ r : ℕ, r ≤ n ∧ ∃ g : Fin r → I,
      γ ^ k ∈ (multiplierMinorIdeal I (fun i ↦ (g i : MvPolynomial (Fin n) A))).map
        (Ideal.Quotient.mk I) :=
  exists_pow_mem_multiplierMinorIdeal_of_free_cotangent (Ideal.fg_of_isNoetherianRing I) hγ hfree

end FreeCotangentToMultiplierMinor

section CompletedJacobianMatrices

variable {A : Type*} [CommRing A] {n r : ℕ}

private lemma exists_completed_single_minor {I : Ideal (MvPolynomial (Fin n) A)}
    (hr : r ≤ n) (f : Fin r → I) {L₀ : MvPolynomial (Fin n) A}
    (hL₀ : L₀ ∈ (Ideal.span (Set.range fun a ↦ (f a : MvPolynomial (Fin n) A)) :
      Submodule _ _).colon I)
    (μ : Fin r ↪ Fin n) :
    ∃ (L₁ : MvPolynomial (Fin n) A) (H₀ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A)),
      L₁ ∈ (Ideal.span (Set.range fun a ↦ (f a : MvPolynomial (Fin n) A)) :
        Submodule _ _).colon I ∧
      (∀ (a : Fin r) (j : Fin n),
        H₀ (Fin.castLE hr a) j = MvPolynomial.pderiv j (f a : MvPolynomial (Fin n) A)) ∧
      (∀ k : Fin n, r ≤ k.1 → ∀ j : Fin n, H₀ k j = 0 ∨ H₀ k j = 1) ∧
      H₀.det * L₁ =
        L₀ * ((jacobianMatrix fun a ↦ (f a : MvPolynomial (Fin n) A)).submatrix id μ).det := by
  classical
  let f' : Fin r → MvPolynomial (Fin n) A := fun a ↦ (f a : MvPolynomial (Fin n) A)
  let complSet : Finset (Fin n) := (Finset.univ.map μ)ᶜ
  have hcard_compl : complSet.card = n - r := by simp [complSet, Finset.card_compl, Finset.card_map]
  let ν : Fin (n - r) ≃ complSet := (complSet.equivFin.trans (finCongr hcard_compl)).symm
  let H₀ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A) :=
    Matrix.of fun k j ↦
      if hk : k.1 < r then MvPolynomial.pderiv j (f' ⟨k.1, hk⟩)
      else if j = (ν ⟨k.1 - r, by omega⟩).1 then 1 else 0
  have htop : ∀ (a : Fin r) (j : Fin n),
      H₀ (Fin.castLE hr a) j = MvPolynomial.pderiv j (f' a) := fun a j ↦ by simp [H₀, a.2]
  have hbot : ∀ k : Fin n, r ≤ k.1 → ∀ j : Fin n, H₀ k j = 0 ∨ H₀ k j = 1 := by
    intro k hk j; have hnot : ¬ k.1 < r := by omega
    simp only [H₀, Matrix.of_apply, hnot, ↓reduceDIte]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  let rowEquiv : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let colFun : Fin r ⊕ Fin (n - r) → Fin n := Sum.elim μ (fun b ↦ (ν b).1)
  have hcol_inj : Function.Injective colFun := by
    rintro (a | b) (c | d) h
    · exact congrArg Sum.inl (μ.injective h)
    · exfalso
      have hmem : μ a ∈ complSet := by have h' : μ a = (ν d).1 := h; rw [h']; exact (ν d).2
      exact (Finset.mem_compl.mp hmem) (Finset.mem_map_of_mem μ (Finset.mem_univ a))
    · exfalso
      have hmem : μ c ∈ complSet := by have h' : μ c = (ν b).1 := h.symm; rw [h']; exact (ν b).2
      exact (Finset.mem_compl.mp hmem) (Finset.mem_map_of_mem μ (Finset.mem_univ c))
    · exact congrArg Sum.inr (ν.injective (Subtype.ext h))
  let colEquiv : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    Equiv.ofBijective colFun ((Fintype.bijective_iff_injective_and_card colFun).mpr
      ⟨hcol_inj, by simp [Nat.add_sub_of_le hr]⟩)
  have hsub_blocks :
      H₀.submatrix rowEquiv colEquiv =
        Matrix.fromBlocks ((jacobianMatrix f').submatrix id μ)
          (Matrix.of fun (a : Fin r) (b : Fin (n - r)) ↦ MvPolynomial.pderiv (ν b).1 (f' a))
          0 1 := by
    apply Matrix.ext; rintro (a | c) (b | d)
    · simp [rowEquiv, colEquiv, colFun, H₀, a.2]
    · simp [rowEquiv, colEquiv, colFun, H₀, a.2]
    · have hne : μ b ≠ (ν c).1 := fun h ↦
        (Finset.mem_compl.mp (h ▸ (ν c).2)) (Finset.mem_map_of_mem μ (Finset.mem_univ b))
      simp [rowEquiv, colEquiv, colFun, H₀, hne]
    · have hnot : ¬ (rowEquiv (Sum.inr c)).1 < r := by simp [rowEquiv]
      have hidx : (⟨(rowEquiv (Sum.inr c)).1 - r, by omega⟩ : Fin (n - r)) = c := by
        ext; simp [rowEquiv]
      simp [colEquiv, colFun, H₀, hnot, hidx, Matrix.one_apply, Subtype.ext_iff.symm,
        ν.injective.eq_iff, eq_comm]
  have hdet_sub :
      (H₀.submatrix rowEquiv colEquiv).det = ((jacobianMatrix f').submatrix id μ).det := by
    rw [hsub_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  let σ : Equiv.Perm (Fin n) := colEquiv.symm.trans rowEquiv
  have hsub_perm :
      H₀.submatrix rowEquiv colEquiv = (H₀.submatrix σ id).submatrix colEquiv colEquiv := by
    apply Matrix.ext; intro u v; simp [σ]
  rw [hsub_perm, Matrix.det_submatrix_equiv_self, Matrix.det_permute] at hdet_sub
  let s : MvPolynomial (Fin n) A := (Equiv.Perm.sign σ : ℤ)
  refine ⟨s * L₀, H₀, Ideal.mul_mem_left _ s hL₀, htop, hbot, ?_⟩
  have hdet_eq : H₀.det * s = ((jacobianMatrix f').submatrix id μ).det := by
    have hs_det : s * H₀.det = ((jacobianMatrix f').submatrix id μ).det := by
      simpa [s, Units.smul_def, zsmul_eq_mul] using hdet_sub
    rw [mul_comm, hs_det]
  calc
    H₀.det * (s * L₀) = L₀ * (H₀.det * s) := by ring
    _ = L₀ * ((jacobianMatrix f').submatrix id μ).det := by rw [hdet_eq]

/-- Given `r ≤ n`, a family `f : Fin r → I`, and `d : A` whose image in `B = A[Y_1, ..., Y_n] / I`
belongs to `((f) : I) Δ_f B`, there exist finitely many `n × n` polynomial matrices `H_i` (having
rows `0..r-1` equal to the Jacobian `(∂f_a / ∂Y_j)` and remaining rows in `{0, 1}`) and colon
multipliers `L_i ∈ ((f) : I)` such that `∑ i, (H i).det * L i - MvPolynomial.C d ∈ I`. -/
theorem exists_completed_jacobian_matrices
    {I : Ideal (MvPolynomial (Fin n) A)} {d : A} (hr : r ≤ n) (f : Fin r → I)
    (hd : algebraMap A (MvPolynomial (Fin n) A ⧸ I) d ∈
      (multiplierMinorIdeal I (fun a ↦ (f a : MvPolynomial (Fin n) A))).map
        (Ideal.Quotient.mk I)) :
    ∃ (q : ℕ) (L : Fin q → MvPolynomial (Fin n) A)
      (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A)),
      (∀ i : Fin q, L i ∈
        (Ideal.span (Set.range fun a ↦ (f a : MvPolynomial (Fin n) A)) :
          Submodule _ _).colon I) ∧
      (∀ (i : Fin q) (a : Fin r) (j : Fin n),
        H i (Fin.castLE hr a) j = MvPolynomial.pderiv j (f a : MvPolynomial (Fin n) A)) ∧
      (∀ (i : Fin q) (k : Fin n), r ≤ k.1 → ∀ j : Fin n, H i k j = 0 ∨ H i k j = 1) ∧
      ∑ i : Fin q, (H i).det * L i - MvPolynomial.C d ∈ I := by
  classical
  let f' : Fin r → MvPolynomial (Fin n) A := fun a ↦ (f a : MvPolynomial (Fin n) A)
  obtain ⟨P, hP_mem, hP_mk⟩ :=
    (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).mp hd
  have hP_sub : P - MvPolynomial.C d ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hP_mk]
    change algebraMap A (MvPolynomial (Fin n) A ⧸ I) d -
        Ideal.Quotient.mk I (MvPolynomial.C d) = 0
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) A ⧸ I)]
    exact sub_self _
  let colonI : Ideal (MvPolynomial (Fin n) A) :=
    (Ideal.span (Set.range f') : Submodule _ _).colon I
  let Good (x : MvPolynomial (Fin n) A) : Prop :=
    ∃ (q : ℕ) (L : Fin q → MvPolynomial (Fin n) A)
      (H : Fin q → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A)),
      (∀ i : Fin q, L i ∈ colonI) ∧
      (∀ (i : Fin q) (a : Fin r) (j : Fin n),
        H i (Fin.castLE hr a) j = MvPolynomial.pderiv j (f' a)) ∧
      (∀ (i : Fin q) (k : Fin n), r ≤ k.1 → ∀ j : Fin n, H i k j = 0 ∨ H i k j = 1) ∧
      ∑ i : Fin q, (H i).det * L i = x
  let J : Ideal (MvPolynomial (Fin n) A) :=
    { carrier := {x | Good x}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, by simp⟩
      add_mem' := by
        rintro x y ⟨q₁, L₁, H₁, hL₁, htop₁, hbot₁, hsum₁⟩
          ⟨q₂, L₂, H₂, hL₂, htop₂, hbot₂, hsum₂⟩
        refine ⟨q₁ + q₂, Fin.addCases L₁ L₂, Fin.addCases H₁ H₂, ?_, ?_, ?_, ?_⟩
        · intro i; induction i using Fin.addCases <;> simp [hL₁, hL₂]
        · intro i a j; induction i using Fin.addCases <;> simp [htop₁, htop₂]
        · intro i k hk j; induction i using Fin.addCases <;> simp [hbot₁, hbot₂, hk]
        · rw [Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right, hsum₁, hsum₂]
      smul_mem' := by
        rintro c x ⟨q, L, H, hL, htop, hbot, hsum⟩
        refine ⟨q, fun i ↦ c * L i, H, fun i ↦ colonI.mul_mem_left c (hL i), htop, hbot, ?_⟩
        change ∑ i : Fin q, (H i).det * (c * L i) = c * x
        simp_rw [mul_left_comm _ c _, ← Finset.mul_sum, hsum] }
  have hS_ideal : multiplierMinorIdeal I f' ≤ J := by
    rw [multiplierMinorIdeal_le_iff]; intro L₀ hL₀ μ
    obtain ⟨L₁, H₀, hL₁, htop, hbot, heq⟩ := exists_completed_single_minor hr f hL₀ μ
    exact ⟨1, fun _ ↦ L₁, fun _ ↦ H₀, fun _ ↦ hL₁, fun _ ↦ htop, fun _ ↦ hbot, by simpa using heq⟩
  obtain ⟨q, L, H, hL, htop, hbot, hsum⟩ := hS_ideal hP_mem
  exact ⟨q, L, H, hL, htop, hbot, hsum.symm ▸ hP_sub⟩

end CompletedJacobianMatrices

end Papers.arxiv_1612_01827
