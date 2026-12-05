module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Pfister, Dorin Popescu,
   "Construction of Neron Desingularization for Two Dimensional Rings", arXiv:1612.01827v1,
   https://arxiv.org/abs/1612.01827. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPopescu
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Papers.arxiv_1612_01827.CotangentReductions
public import Papers.arxiv_1612_01827.ErrataCounterexample
public import Papers.arxiv_1612_01827.RegularSequenceReduction
public import Papers.arxiv_1612_01827.SymmetricCotangent
public import Papers.arxiv_1612_01827.TaylorSmoothing

import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Ideal.IsPrimary

/-!
# Constructive General Néron Desingularization for Two-Dimensional Rings

Assembles the complete formalization of Gerhard Pfister and Dorin Popescu,
*Construction of Neron Desingularization for Two Dimensional Rings* (`arXiv:1612.01827v1`),
under standard Lean axioms.

## Main declarations

- `generalNeronDesingularization`: Section 1 General Néron Desingularization (Theorem 1),
  deduced from `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPopescu`.
- `free_cotangent_doubleVarsIdeal_localizationAway_of_free`: preservation of localized conormal
  freeness under variable doubling `I ↦ (I, Y')` (`doubleVarsIdeal`).
- `exists_step7_powers_and_jacobian_data`: combined Steps B–D and matrix-completion reduction
  yielding `(B_3, I_3, d, d')` with completed Jacobian decompositions.
- `neronDesingularization_twoDim_of_surjective_adicCompletion_map`,
  `neronDesingularization_twoDim`, `neronDesingularization_twoDim_of_isPrimary`: Section 2 main
  theorem (Theorem 2), factoring `v : A[Y_1, ..., Y_n] / I →ₐ[A] A'` through a standard smooth
  `A`-algebra `B'` whenever `v(H_{B/A}) A'` is `𝔪_{A'}`-primary (or `⊤`).
- `algorithm_neronDesingularization_step2`, `algorithm_neronDesingularization_steps3to5`,
  `exists_sufficient_jet_bound`: Section 3 constructive jet-approximation correctness theorems for
  Algorithm Neron Desingularization.
- `sourceAlgebra_nonSmooth_primary_witness`, `sourceAlgebra_twoDim_desingularization_witness`:
  intended-domain non-vacuity witnesses on the genuinely non-smooth algebra `SourceAlgebra` over
  `MvPowerSeries (Fin 2) ℚ`.

## Source correspondence

- `main.tex` (`arXiv:1612.01827v1`):
  - Section 1, Theorem 1 (lines 228–229): `generalNeronDesingularization`.
  - Section 2, Theorem 2 (lines 236–247, proof lines 249–395):
    `neronDesingularization_twoDim_of_surjective_adicCompletion_map`,
    `neronDesingularization_twoDim`, `neronDesingularization_twoDim_of_isPrimary`.
  - Section 3, Algorithm Neron Desingularization (lines 399–492):
    `exists_step7_powers_and_jacobian_data`, `algorithm_neronDesingularization_step2`,
    `algorithm_neronDesingularization_steps3to5`, `exists_sufficient_jet_bound`.

## Formalization notes

1. `main.tex` lines 347–348 (proof of Lemma 4) and line 464 (Step 15) include `I(Y')` in the
   defining ideal of `D`; the constructive proof uses `(h, g)` as formalized in `TaylorSmoothing`
   and proven necessary in `ErrataCounterexample` (Part 1).
2. `main.tex` standalone Lemma 3 (2) and (3) (lines 264, 267) omit the hypothesis `γ ∈ H_{B/A}`
   established at line 254; the pipeline carries `γ, γ' ∈ H_{B/A}` explicitly and
   `ErrataCounterexample` (Part 2) proves necessity.
-/

public section

namespace Papers.arxiv_1612_01827

open TensorProduct

universe u

section SectionOne

/-- **General Néron Desingularization** (André, Popescu, Swan): let `A → A'` be a regular
morphism of Noetherian commutative rings and `B` an `A`-algebra of finite type. Then every
`A`-algebra homomorphism `v : B →ₐ[A] A'` factors through a smooth `A`-algebra `C`. -/
theorem generalNeronDesingularization {A A' B : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] [IsNoetherianRing A] [IsNoetherianRing A']
    [TauCeti.Excellence.RegularAlgebraMap A A'] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (v : B →ₐ[A] A') :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (g : B →ₐ[A] C) (k : C →ₐ[A] A'),
      Algebra.Smooth A C ∧ k.comp g = v := by
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.exists_smooth_factorization_of_finitePresentation v

end SectionOne

section TransportAndDoubleVars

private lemma isScalarTower_of_algMap_eq {R S T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra S T] [Algebra R T]
    (h : ∀ r : R, algebraMap S T (algebraMap R S r) = algebraMap R T r) :
    IsScalarTower R S T :=
  ⟨fun r s t ↦ by simp only [Algebra.smul_def, map_mul, mul_assoc, h]⟩

private noncomputable def localizationAwayAlgEquiv {A B₁ B₂ : Type*} [CommRing A] [CommRing B₁]
    [CommRing B₂] [Algebra A B₁] [Algebra A B₂] (e : B₁ ≃ₐ[A] B₂) (x₁ : B₁) (x₂ : B₂)
    (hx : e x₁ = x₂) : Localization.Away x₁ ≃ₐ[A] Localization.Away x₂ := by
  have hsub : (Submonoid.powers x₁).map e.toRingEquiv.toMonoidHom = Submonoid.powers x₂ := by
    ext y
    simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by change x₂ ^ k = e (x₁ ^ k); rw [map_pow, hx]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨x₁ ^ k, ⟨k, rfl⟩, by change e (x₁ ^ k) = x₂ ^ k; rw [map_pow, hx]⟩
  let eRing : Localization.Away x₁ ≃+* Localization.Away x₂ :=
    IsLocalization.ringEquivOfRingEquiv (Localization.Away x₁) (Localization.Away x₂)
      e.toRingEquiv hsub
  refine AlgEquiv.ofRingEquiv (f := eRing) fun a ↦ ?_
  change eRing (algebraMap B₁ (Localization.Away x₁) (algebraMap A B₁ a)) =
    algebraMap B₂ (Localization.Away x₂) (algebraMap A B₂ a)
  rw [IsLocalization.ringEquivOfRingEquiv_eq hsub, AlgEquiv.coe_toRingEquiv, e.commutes]

private lemma moduleFree_kaehlerDifferential_of_algEquiv {A R₁ R₂ : Type*} [CommRing A]
    [CommRing R₁] [CommRing R₂] [Algebra A R₁] [Algebra A R₂] (e : R₁ ≃ₐ[A] R₂)
    [Module.Free R₁ Ω[R₁⁄A]] : Module.Free R₂ Ω[R₂⁄A] := by
  let φ : R₁ →+* R₂ := e.toRingHom
  algebraize [φ]
  have hst : IsScalarTower A R₁ R₂ := isScalarTower_of_algMap_eq fun a ↦ e.commutes a
  let eR₁ : R₁ ≃ₐ[R₁] R₂ := { __ := e.toRingEquiv, commutes' := fun _ ↦ rfl }
  have het : Algebra.FormallyEtale R₁ R₂ := Algebra.FormallyEtale.of_equiv eR₁
  exact Module.Free.of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A R₁ R₂)

private lemma moduleFree_kaehlerDifferential_localizationAway_of_algEquiv {A B₁ B₂ : Type*}
    [CommRing A] [CommRing B₁] [CommRing B₂] [Algebra A B₁] [Algebra A B₂] (e : B₁ ≃ₐ[A] B₂)
    (x₁ : B₁) (x₂ : B₂) (hx : e x₁ = x₂)
    [Module.Free (Localization.Away x₂) Ω[Localization.Away x₂⁄A]] :
    Module.Free (Localization.Away x₁) Ω[Localization.Away x₁⁄A] :=
  moduleFree_kaehlerDifferential_of_algEquiv (localizationAwayAlgEquiv e x₁ x₂ hx).symm

private def firstVarIncl (n : ℕ) : Fin n → Fin (2 * n) := Fin.castLE (by omega)

private def secondVarIncl (n : ℕ) : Fin n → Fin (2 * n) := fun j ↦ ⟨n + j.1, by omega⟩

private lemma firstVarIncl_injective (n : ℕ) : Function.Injective (firstVarIncl n) :=
  Fin.castLE_injective (by omega)

private lemma secondVarIncl_injective (n : ℕ) : Function.Injective (secondVarIncl n) :=
  fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [secondVarIncl] at hv; omega)

private noncomputable def doubleVarsRetractPoly {A : Type*} [CommRing A] {n : ℕ} :
    MvPolynomial (Fin (2 * n)) A →ₐ[A] MvPolynomial (Fin n) A :=
  MvPolynomial.aeval fun k : Fin (2 * n) ↦ if hk : k.1 < n then MvPolynomial.X ⟨k.1, hk⟩ else 0

private lemma doubleVarsRetractPoly_rename {A : Type*} [CommRing A] {n : ℕ}
    (p : MvPolynomial (Fin n) A) :
    doubleVarsRetractPoly (MvPolynomial.rename (firstVarIncl n) p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [doubleVarsRetractPoly]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p j h =>
    simp only [map_mul, h, MvPolynomial.rename_X]
    congr 1
    simp [doubleVarsRetractPoly, firstVarIncl, j.2]

private lemma doubleVarsRetractPoly_X_second {A : Type*} [CommRing A] {n : ℕ} (j : Fin n) :
    doubleVarsRetractPoly (A := A) (MvPolynomial.X (secondVarIncl n j)) = 0 := by
  have hlt : ¬ (secondVarIncl n j).1 < n := by dsimp [secondVarIncl]; omega
  simp [doubleVarsRetractPoly, hlt]

private lemma pderiv_rename_of_notMem_range {σ τ R : Type*} [CommSemiring R]
    {g : σ → τ} {y : τ} (hy : y ∉ Set.range g) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv y (MvPolynomial.rename g p) = 0 := by
  classical
  refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem ↦ hy ?_
  rcases Finset.mem_image.mp (MvPolynomial.vars_rename g p hmem) with ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

private lemma sub_rename_retract_mem_span_extra {A : Type*} [CommRing A] {n : ℕ}
    (q : MvPolynomial (Fin (2 * n)) A) :
    q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q) ∈
      Ideal.span (Set.range fun j : Fin n ↦ MvPolynomial.X (secondVarIncl n j)) := by
  set E : Ideal (MvPolynomial (Fin (2 * n)) A) :=
    Ideal.span (Set.range fun j : Fin n ↦ MvPolynomial.X (secondVarIncl n j))
  induction q using MvPolynomial.induction_on with
  | C a => simp [doubleVarsRetractPoly]
  | add q₁ q₂ h₁ h₂ =>
    have hid : q₁ + q₂ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly (q₁ + q₂)) =
        (q₁ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q₁)) +
          (q₂ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q₂)) := by
      simp only [map_add]; ring
    rw [hid]; exact E.add_mem h₁ h₂
  | mul_X q k ih =>
    by_cases hk : k.1 < n
    · have hk_eq : MvPolynomial.rename (firstVarIncl n)
          (doubleVarsRetractPoly (MvPolynomial.X k)) =
          (MvPolynomial.X k : MvPolynomial (Fin (2 * n)) A) := by
        simp [doubleVarsRetractPoly, hk, firstVarIncl]
      have hid : q * MvPolynomial.X k -
            MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly (q * MvPolynomial.X k)) =
          (q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q)) *
            MvPolynomial.X k := by
        rw [map_mul, map_mul, hk_eq]; ring
      rw [hid]; exact E.mul_mem_right _ ih
    · let j : Fin n := ⟨k.1 - n, by omega⟩
      have hkj : k = secondVarIncl n j := by ext; dsimp [j, secondVarIncl]; omega
      rw [hkj, map_mul, doubleVarsRetractPoly_X_second, mul_zero, map_zero, sub_zero]
      exact E.mul_mem_left q (Ideal.subset_span ⟨j, rfl⟩)

private lemma mem_doubleVarsIdeal_of_retract {A : Type*} [CommRing A] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) A)} {q : MvPolynomial (Fin (2 * n)) A}
    (hq : q ∈ doubleVarsIdeal I) : doubleVarsRetractPoly q ∈ I := by
  have hle : doubleVarsIdeal I ≤ I.comap (doubleVarsRetractPoly (A := A) (n := n)).toRingHom := by
    rw [doubleVarsIdeal_def, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le,
      Set.range_subset_iff]
    refine ⟨fun p hp ↦ ?_, fun j ↦ ?_⟩
    · change doubleVarsRetractPoly (MvPolynomial.rename (Fin.castLE (by omega)) p) ∈ I
      change doubleVarsRetractPoly (MvPolynomial.rename (firstVarIncl n) p) ∈ I
      rwa [doubleVarsRetractPoly_rename]
    · change doubleVarsRetractPoly (MvPolynomial.X (⟨n + j.1, by omega⟩ : Fin (2 * n))) ∈ I
      change doubleVarsRetractPoly (MvPolynomial.X (secondVarIncl n j)) ∈ I
      rw [doubleVarsRetractPoly_X_second]; exact I.zero_mem
  exact hle hq

private lemma taylor_extra_mem_sq_doubleVars {A : Type*} [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) (q : MvPolynomial (Fin (2 * n)) A) :
    q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q) -
        ∑ j : Fin n,
          MvPolynomial.pderiv (secondVarIncl n j) q * MvPolynomial.X (secondVarIncl n j) ∈
      doubleVarsIdeal I ^ 2 := by
  set I' := doubleVarsIdeal I
  induction q using MvPolynomial.induction_on with
  | C a => simp [doubleVarsRetractPoly]
  | add q₁ q₂ h₁ h₂ =>
    have hid : (q₁ + q₂) -
          MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly (q₁ + q₂)) -
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) (q₁ + q₂) *
            MvPolynomial.X (secondVarIncl n j) =
        (q₁ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q₁) -
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q₁ *
            MvPolynomial.X (secondVarIncl n j)) +
        (q₂ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q₂) -
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q₂ *
            MvPolynomial.X (secondVarIncl n j)) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [hid]; exact (I' ^ 2).add_mem h₁ h₂
  | mul_X q k ih =>
    by_cases hk : k.1 < n
    · have hk_ret : MvPolynomial.rename (firstVarIncl n)
          (doubleVarsRetractPoly (MvPolynomial.X k)) =
          (MvPolynomial.X k : MvPolynomial (Fin (2 * n)) A) := by
        simp [doubleVarsRetractPoly, hk, firstVarIncl]
      have hk_pderiv : ∀ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j)
            (MvPolynomial.X k : MvPolynomial (Fin (2 * n)) A) = 0 := fun j ↦
        MvPolynomial.pderiv_X_of_ne (fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [secondVarIncl] at hv; omega)
      have hsum :
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) (q * MvPolynomial.X k) *
              MvPolynomial.X (secondVarIncl n j) =
            (∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q *
              MvPolynomial.X (secondVarIncl n j)) * MvPolynomial.X k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Derivation.leibniz, hk_pderiv j, smul_zero, zero_add, smul_eq_mul]; ring
      have hid : q * MvPolynomial.X k -
            MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly (q * MvPolynomial.X k)) -
            ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) (q * MvPolynomial.X k) *
              MvPolynomial.X (secondVarIncl n j) =
          (q - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q) -
            ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q *
              MvPolynomial.X (secondVarIncl n j)) * MvPolynomial.X k := by
        rw [map_mul, map_mul, hk_ret, hsum]; ring
      rw [hid]; exact (I' ^ 2).mul_mem_right _ ih
    · let j₀ : Fin n := ⟨k.1 - n, by omega⟩
      have hkj : k = secondVarIncl n j₀ := by ext; dsimp [j₀, secondVarIncl]; omega
      rw [hkj, map_mul, doubleVarsRetractPoly_X_second, mul_zero, map_zero, sub_zero]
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

private noncomputable def cotangentDoubleVarsEquiv {A : Type*} [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) :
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
        change MvPolynomial.aeval P.val
            (if hk : k.1 < n then (MvPolynomial.X ⟨k.1, hk⟩ : MvPolynomial (Fin n) A) else 0) =
          AlgHom.id A B (doubleVarsAlgEquiv I (P'.val k))
        rw [AlgHom.id_apply, quotientGenerators_val]
        by_cases hk : k.1 < n
        · have hk_eq : k = firstVarIncl n ⟨k.1, hk⟩ := by ext; rfl
          split_ifs
          rw [MvPolynomial.aeval_X, quotientGenerators_val]
          conv_rhs => rw [hk_eq, ← MvPolynomial.rename_X (firstVarIncl n)]
          exact (doubleVarsAlgEquiv_mk_rename I _).symm
        · let j : Fin n := ⟨k.1 - n, by omega⟩
          have hk_eq : k = (⟨n + j.1, by omega⟩ : Fin (2 * n)) := by ext; dsimp [j]; omega
          split_ifs
          rw [map_zero, hk_eq, doubleVarsAlgEquiv_mk_X_add] }
  have hRet_alg : homRet.toAlgHom = doubleVarsRetractPoly := by
    ext k; simp [homRet, doubleVarsRetractPoly]
  have hRet_app : ∀ q : P''.toExtension.Ring,
      (homRet.toExtensionHom.toAlgHom q : MvPolynomial (Fin n) A) =
        doubleVarsRetractPoly (q : MvPolynomial (Fin (2 * n)) A) := fun q ↦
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
          (hRet_app xS).trans (doubleVarsRetractPoly_X_second j)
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
        rw [hRet_app, hInc_app]; exact doubleVarsRetractPoly_rename p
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
          have hval := congrArg Fin.val hi; dsimp [firstVarIncl, secondVarIncl] at hval; omega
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
      have hret_mem : doubleVarsRetractPoly q₀ ∈ I := mem_doubleVarsIdeal_of_retract (hkerP'' ▸ hq)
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
        -(q₀ - MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q₀) -
          ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q₀ *
            MvPolynomial.X (secondVarIncl n j)) := by
      have h1 : (homInc.toExtensionHom.toAlgHom (homRet.toExtensionHom.toAlgHom q) :
          MvPolynomial (Fin (2 * n)) A) =
          MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q₀) := by
        rw [hInc_app, hRet_app]
      have hlhs : lhsPoly = MvPolynomial.rename (firstVarIncl n) (doubleVarsRetractPoly q₀) +
            ∑ j : Fin n, MvPolynomial.pderiv (secondVarIncl n j) q₀ *
              MvPolynomial.X (secondVarIncl n j) := by
        dsimp only [lhsPoly, lhsKer]; rw [Submodule.coe_add, Submodule.coe_sum]
        exact congrArg₂ (· + ·) h1 rfl
      rw [hlhs]; ring
    have hmem_poly : lhsPoly - q₀ ∈ doubleVarsIdeal I ^ 2 := by
      rw [hsum_coe]; exact (doubleVarsIdeal I ^ 2).neg_mem (taylor_extra_mem_sq_doubleVars I q₀)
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

/-- If `(I / I^2)_γ` is already free over `B_γ` (`B = A[Y_1, ..., Y_n] / I`), then adjoining `n`
killed variables `I' = doubleVarsIdeal I` preserves freeness of the localized conormal module
`(I' / I'^2)_{γ'}` at `γ' = (doubleVarsAlgEquiv I).symm γ`. -/
theorem free_cotangent_doubleVarsIdeal_localizationAway_of_free {A : Type*} [CommRing A] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) A)} {γ : MvPolynomial (Fin n) A ⧸ I}
    (hfree : Module.Free (Localization.Away γ)
      (Localization.Away γ ⊗[MvPolynomial (Fin n) A ⧸ I]
        (quotientGenerators I).toExtension.Cotangent)) :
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
    let eProd₁ : (Sγ ⊗[B] P''.toExtension.Cotangent) ≃ₗ[Sγ]
        (Sγ ⊗[B] P.toExtension.Cotangent) × (Sγ ⊗[B] (Fin n → B)) :=
      ((cotangentDoubleVarsEquiv I).baseChange B Sγ _ _).trans
        (TensorProduct.prodRight B Sγ Sγ P.toExtension.Cotangent (Fin n → B))
    let eFreeN : (Sγ ⊗[B] (Fin n → B)) ≃ₗ[Sγ] (Fin n → Sγ) :=
      ((Pi.basisFun B (Fin n)).baseChange Sγ).equivFun
    let eTotal : (Sγ ⊗[B] P''.toExtension.Cotangent) ≃ₗ[Sγ]
        (Sγ ⊗[B] P.toExtension.Cotangent) × (Fin n → Sγ) :=
      eProd₁.trans (LinearEquiv.prodCongr (LinearEquiv.refl Sγ _) eFreeN)
    have : Module.Free Sγ ((Sγ ⊗[B] P.toExtension.Cotangent) × (Fin n → Sγ)) := inferInstance
    exact Module.Free.of_equiv eTotal.symm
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

end TransportAndDoubleVars

section StepSevenAndMainTheorem

/-- **Steps B–D and completed Jacobian matrices**: over a Noetherian ring `A`, any presentation
`B_0 = A[Y_1, ..., Y_{n_0}] / I_0` with `γ, γ' ∈ elkikIdeal I_0` reduces via `S_{B_0}(I_0 / I_0^2)`
and two variable doublings (with retraction `w_3.comp ι_3 = id`) to a presentation
`B_3 = A[Y_1, ..., Y_{n_3}] / I_3` in which positive powers `d = γ ^ k` and `d' = γ' ^ k'` admit
completed square Jacobian minor decompositions `(f, L, H)` and `(f', L', H')`. -/
theorem exists_step7_powers_and_jacobian_data {A : Type u} [CommRing A] [IsNoetherianRing A]
    {n₀ : ℕ} (I₀ : Ideal (MvPolynomial (Fin n₀) A)) {γ γ' : A}
    (hγ₀ : algebraMap A (MvPolynomial (Fin n₀) A ⧸ I₀) γ ∈ elkikIdeal I₀)
    (hγ'₀ : algebraMap A (MvPolynomial (Fin n₀) A ⧸ I₀) γ' ∈ elkikIdeal I₀) :
    ∃ (n₃ : ℕ) (I₃ : Ideal (MvPolynomial (Fin n₃) A))
      (ι₃ : (MvPolynomial (Fin n₀) A ⧸ I₀) →ₐ[A] (MvPolynomial (Fin n₃) A ⧸ I₃))
      (w₃ : (MvPolynomial (Fin n₃) A ⧸ I₃) →ₐ[A] (MvPolynomial (Fin n₀) A ⧸ I₀))
      (k k' r r' q q' : ℕ) (hr : r ≤ n₃) (hr' : r' ≤ n₃)
      (f : Fin r → MvPolynomial (Fin n₃) A) (L : Fin q → MvPolynomial (Fin n₃) A)
      (H : Fin q → Matrix (Fin n₃) (Fin n₃) (MvPolynomial (Fin n₃) A))
      (f' : Fin r' → MvPolynomial (Fin n₃) A) (L' : Fin q' → MvPolynomial (Fin n₃) A)
      (H' : Fin q' → Matrix (Fin n₃) (Fin n₃) (MvPolynomial (Fin n₃) A)),
      w₃.comp ι₃ = AlgHom.id A (MvPolynomial (Fin n₀) A ⧸ I₀) ∧
      1 ≤ k ∧ 1 ≤ k' ∧
      (∀ a : Fin r, f a ∈ I₃) ∧
      (∀ i : Fin q,
        L i ∈ (Ideal.span (Set.range f)).colon (I₃ : Set (MvPolynomial (Fin n₃) A))) ∧
      (∀ (i : Fin q) (a : Fin r) (j : Fin n₃),
        H i (Fin.castLE hr a) j = MvPolynomial.pderiv j (f a)) ∧
      (∀ (i : Fin q) (u : Fin n₃), r ≤ u.1 → ∀ j : Fin n₃, H i u j = 0 ∨ H i u j = 1) ∧
      (∑ i : Fin q, (H i).det * L i) - MvPolynomial.C (γ ^ k) ∈ I₃ ∧
      (∀ a : Fin r', f' a ∈ I₃) ∧
      (∀ i : Fin q',
        L' i ∈ (Ideal.span (Set.range f')).colon (I₃ : Set (MvPolynomial (Fin n₃) A))) ∧
      (∀ (i : Fin q') (a : Fin r') (j : Fin n₃),
        H' i (Fin.castLE hr' a) j = MvPolynomial.pderiv j (f' a)) ∧
      (∀ (i : Fin q') (u : Fin n₃), r' ≤ u.1 → ∀ j : Fin n₃, H' i u j = 0 ∨ H' i u j = 1) ∧
      (∑ i : Fin q', (H' i).det * L' i) - MvPolynomial.C (γ' ^ k') ∈ I₃ := by
  let B₀ := MvPolynomial (Fin n₀) A ⧸ I₀
  obtain ⟨n₁, I₁, _, ι₁, w₁, _, _, hw₁ι₁, hElkik₁, hFreeΩ₁⟩ :=
    exists_symmetricCotangent_presentation I₀
  let B₁ := MvPolynomial (Fin n₁) A ⧸ I₁
  have hγ₁ : algebraMap A B₁ γ ∈ elkikIdeal I₁ := by
    rw [← ι₁.commutes γ]; exact hElkik₁ (Ideal.mem_map_of_mem ι₁.toRingHom hγ₀)
  have hγ'₁ : algebraMap A B₁ γ' ∈ elkikIdeal I₁ := by
    rw [← ι₁.commutes γ']; exact hElkik₁ (Ideal.mem_map_of_mem ι₁.toRingHom hγ'₀)
  have hFreeΩ_γ₁ : Module.Free (Localization.Away (algebraMap A B₁ γ))
      Ω[Localization.Away (algebraMap A B₁ γ)⁄A] := by
    rw [← ι₁.commutes γ]; exact hFreeΩ₁ _ hγ₀
  have hFreeΩ_γ'₁ : Module.Free (Localization.Away (algebraMap A B₁ γ'))
      Ω[Localization.Away (algebraMap A B₁ γ')⁄A] := by
    rw [← ι₁.commutes γ']; exact hFreeΩ₁ _ hγ'₀
  let I₂ := doubleVarsIdeal I₁
  let e₂ := doubleVarsAlgEquiv I₁
  let B₂ := MvPolynomial (Fin (2 * n₁)) A ⧸ I₂
  have he₂_γ : e₂ (algebraMap A B₂ γ) = algebraMap A B₁ γ := e₂.commutes γ
  have he₂_γ' : e₂ (algebraMap A B₂ γ') = algebraMap A B₁ γ' := e₂.commutes γ'
  have hγ₂_eq : e₂.symm (algebraMap A B₁ γ) = algebraMap A B₂ γ := by
    rw [← he₂_γ, AlgEquiv.symm_apply_apply]
  have hγ'₂_eq : e₂.symm (algebraMap A B₁ γ') = algebraMap A B₂ γ' := by
    rw [← he₂_γ', AlgEquiv.symm_apply_apply]
  have hγ₂ : algebraMap A B₂ γ ∈ elkikIdeal I₂ := by
    rw [← hγ₂_eq]
    exact elkikIdeal_map_doubleVarsAlgEquiv_symm_le I₁ (Ideal.mem_map_of_mem _ hγ₁)
  have hγ'₂ : algebraMap A B₂ γ' ∈ elkikIdeal I₂ := by
    rw [← hγ'₂_eq]
    exact elkikIdeal_map_doubleVarsAlgEquiv_symm_le I₁ (Ideal.mem_map_of_mem _ hγ'₁)
  have hFreeCot_γ₂ : Module.Free (Localization.Away (algebraMap A B₂ γ))
      (Localization.Away (algebraMap A B₂ γ) ⊗[B₂]
        (quotientGenerators I₂).toExtension.Cotangent) := by
    rw [← hγ₂_eq]
    exact free_cotangent_doubleVarsIdeal_localizationAway hγ₁ hFreeΩ_γ₁
  have hFreeΩ_γ'₂ : Module.Free (Localization.Away (algebraMap A B₂ γ'))
      Ω[Localization.Away (algebraMap A B₂ γ')⁄A] := by
    have := hFreeΩ_γ'₁
    exact moduleFree_kaehlerDifferential_localizationAway_of_algEquiv e₂
      (algebraMap A B₂ γ') (algebraMap A B₁ γ') he₂_γ'
  let n₃ := 2 * (2 * n₁)
  let I₃ := doubleVarsIdeal I₂
  let e₃ := doubleVarsAlgEquiv I₂
  let B₃ := MvPolynomial (Fin n₃) A ⧸ I₃
  have he₃_γ : e₃ (algebraMap A B₃ γ) = algebraMap A B₂ γ := e₃.commutes γ
  have he₃_γ' : e₃ (algebraMap A B₃ γ') = algebraMap A B₂ γ' := e₃.commutes γ'
  have hγ₃_eq : e₃.symm (algebraMap A B₂ γ) = algebraMap A B₃ γ := by
    rw [← he₃_γ, AlgEquiv.symm_apply_apply]
  have hγ'₃_eq : e₃.symm (algebraMap A B₂ γ') = algebraMap A B₃ γ' := by
    rw [← he₃_γ', AlgEquiv.symm_apply_apply]
  have hγ₃ : algebraMap A B₃ γ ∈ elkikIdeal I₃ := by
    rw [← hγ₃_eq]
    exact elkikIdeal_map_doubleVarsAlgEquiv_symm_le I₂ (Ideal.mem_map_of_mem _ hγ₂)
  have hγ'₃ : algebraMap A B₃ γ' ∈ elkikIdeal I₃ := by
    rw [← hγ'₃_eq]
    exact elkikIdeal_map_doubleVarsAlgEquiv_symm_le I₂ (Ideal.mem_map_of_mem _ hγ'₂)
  have hFreeCot_γ₃ : Module.Free (Localization.Away (algebraMap A B₃ γ))
      (Localization.Away (algebraMap A B₃ γ) ⊗[B₃]
        (quotientGenerators I₃).toExtension.Cotangent) := by
    rw [← hγ₃_eq]
    exact free_cotangent_doubleVarsIdeal_localizationAway_of_free hFreeCot_γ₂
  have hFreeCot_γ'₃ : Module.Free (Localization.Away (algebraMap A B₃ γ'))
      (Localization.Away (algebraMap A B₃ γ') ⊗[B₃]
        (quotientGenerators I₃).toExtension.Cotangent) := by
    rw [← hγ'₃_eq]
    exact free_cotangent_doubleVarsIdeal_localizationAway hγ'₂ hFreeΩ_γ'₂
  obtain ⟨k, hk, r, hr, fSub, hpow_γ⟩ :=
    exists_pow_mem_multiplierMinorIdeal_of_free_cotangent_of_isNoetherianRing hγ₃ hFreeCot_γ₃
  obtain ⟨k', hk', r', hr', fSub', hpow_γ'⟩ :=
    exists_pow_mem_multiplierMinorIdeal_of_free_cotangent_of_isNoetherianRing hγ'₃ hFreeCot_γ'₃
  rw [← map_pow] at hpow_γ hpow_γ'
  obtain ⟨q, L, H, hL, htop, hbot, hP⟩ := exists_completed_jacobian_matrices hr fSub hpow_γ
  obtain ⟨q', L', H', hL', htop', hbot', hP'⟩ :=
    exists_completed_jacobian_matrices hr' fSub' hpow_γ'
  let ι₃ : B₀ →ₐ[A] B₃ := e₃.symm.toAlgHom.comp (e₂.symm.toAlgHom.comp ι₁)
  let w₃ : B₃ →ₐ[A] B₀ := w₁.comp (e₂.toAlgHom.comp e₃.toAlgHom)
  have hw₃ι₃ : w₃.comp ι₃ = AlgHom.id A B₀ := by
    ext x
    change w₁ (e₂ (e₃ (e₃.symm (e₂.symm (ι₁ x))))) = x
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact AlgHom.congr_fun hw₁ι₁ x
  refine ⟨n₃, I₃, ι₃, w₃, k, k', r, r', q, q', hr, hr',
    (fun a ↦ (fSub a : MvPolynomial (Fin n₃) A)), L, H,
    (fun a ↦ (fSub' a : MvPolynomial (Fin n₃) A)), L', H',
    hw₃ι₃, hk, hk', fun a ↦ (fSub a).2, ?_, htop, hbot, hP, fun a ↦ (fSub' a).2, ?_, htop',
    hbot', hP'⟩
  · intro i
    have hi := hL i
    rw [Submodule.mem_colon] at hi ⊢
    exact hi
  · intro i
    have hi := hL' i
    rw [Submodule.mem_colon] at hi ⊢
    exact hi

private lemma exists_lift_approx_along_algHom {A A' : Type*} [CommRing A] [CommRing A']
    [Algebra A A'] {n₀ n₃ : ℕ} {I₀ : Ideal (MvPolynomial (Fin n₀) A)}
    {I₃ : Ideal (MvPolynomial (Fin n₃) A)}
    (w : (MvPolynomial (Fin n₃) A ⧸ I₃) →ₐ[A] (MvPolynomial (Fin n₀) A ⧸ I₀))
    (v₀ : (MvPolynomial (Fin n₀) A ⧸ I₀) →ₐ[A] A') (K : Ideal A) (y'₀ : Fin n₀ → A)
    (hy'₀ : ∀ j : Fin n₀,
      v₀ (Ideal.Quotient.mk I₀ (MvPolynomial.X j)) - algebraMap A A' (y'₀ j) ∈
        K.map (algebraMap A A')) :
    ∃ y'₃ : Fin n₃ → A, ∀ j : Fin n₃,
      (v₀.comp w) (Ideal.Quotient.mk I₃ (MvPolynomial.X j)) - algebraMap A A' (y'₃ j) ∈
        K.map (algebraMap A A') := by
  classical
  let K' : Ideal A' := K.map (algebraMap A A')
  have hp_exists : ∀ j : Fin n₃, ∃ p : MvPolynomial (Fin n₀) A,
      Ideal.Quotient.mk I₀ p = w (Ideal.Quotient.mk I₃ (MvPolynomial.X j)) := fun j ↦
    Ideal.Quotient.mk_surjective _
  choose p hp using hp_exists
  refine ⟨fun j ↦ MvPolynomial.eval y'₀ (p j), fun j ↦ ?_⟩
  rw [AlgHom.comp_apply, ← hp j]
  let φ₁ : MvPolynomial (Fin n₀) A →ₐ[A] A' ⧸ K' :=
    (Ideal.Quotient.mkₐ A K').comp (v₀.comp (Ideal.Quotient.mkₐ A I₀))
  let φ₂ : MvPolynomial (Fin n₀) A →ₐ[A] A' ⧸ K' :=
    (Ideal.Quotient.mkₐ A K').comp ((Algebra.ofId A A').comp (MvPolynomial.aeval y'₀))
  have hφ : φ₁ = φ₂ := by
    ext i
    simp only [φ₁, φ₂, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply,
      MvPolynomial.aeval_X]
    exact Ideal.Quotient.eq.mpr (hy'₀ i)
  have hval := AlgHom.congr_fun hφ (p j)
  simp only [φ₁, φ₂, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply,
    MvPolynomial.aeval_def, Algebra.algebraMap_self] at hval
  change Ideal.Quotient.mk K' (v₀ (Ideal.Quotient.mk I₀ (p j))) =
    Ideal.Quotient.mk K' (algebraMap A A' (MvPolynomial.eval y'₀ (p j))) at hval
  exact Ideal.Quotient.eq.mp hval

private lemma exists_standardSmooth_from_elkik_pair_of_surjective_adicCompletion_map
    {A A' : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hdimA : ringKrullDim A = 2) [CommRing A'] [HenselianLocalRing A'] [Algebra A A']
    [Module.Flat A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    (hsurj : Function.Surjective
      (AdicCompletion.mapₐ (Algebra.ofId A A') (maximalIdeal_le_comap_of_map_eq hmax)))
    {n₀ : ℕ} (I₀ : Ideal (MvPolynomial (Fin n₀) A))
    (v₀ : (MvPolynomial (Fin n₀) A ⧸ I₀) →ₐ[A] A') {γ γ' : A}
    (hreg : RingTheory.Sequence.IsRegular A [γ, γ'])
    (hγ₀ : algebraMap A (MvPolynomial (Fin n₀) A ⧸ I₀) γ ∈ elkikIdeal I₀)
    (hγ'₀ : algebraMap A (MvPolynomial (Fin n₀) A ⧸ I₀) γ' ∈ elkikIdeal I₀) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra A B')
      (α : (MvPolynomial (Fin n₀) A ⧸ I₀) →ₐ[A] B') (β : B' →ₐ[A] A'),
      Algebra.IsStandardSmooth A B' ∧ β.comp α = v₀ := by
  have : IsLocalHom (algebraMap A A') := isLocalHom_of_maximalIdeal_map_eq hmax
  obtain ⟨n₃, I₃, ι₃, w₃, k, k', r, r', q, q', hr, hr', f, L, H, f', L', H',
    hw₃ι₃, hk, hk', hf, hL, htop, hbot, hP, hf', hL', htop', hbot', hP'⟩ :=
    exists_step7_powers_and_jacobian_data I₀ hγ₀ hγ'₀
  let d : A := γ ^ k
  let d' : A := γ' ^ k'
  have hreg_pow : RingTheory.Sequence.IsRegular A [d, d'] :=
    isRegular_pair_pow hreg hk hk'
  obtain ⟨hd_mem, hd'_mem⟩ := mem_maximalIdeal_of_isRegular_pair hreg_pow
  have hd_reg : IsSMulRegular A d := isSMulRegular_fst_of_isRegular_pair hreg_pow
  have hd'_reg : ∀ x : A, d' * x ∈ Ideal.span {d ^ 3} → x ∈ Ideal.span {d ^ 3} := by
    have hreg_cubes : RingTheory.Sequence.IsRegular A [d ^ 3, d' ^ 1] :=
      isRegular_pair_pow hreg_pow (by decide) (by decide)
    simpa [pow_one] using forall_mem_span_of_mul_mem_span hreg_cubes
  let v₃ : (MvPolynomial (Fin n₃) A ⧸ I₃) →ₐ[A] A' := v₀.comp w₃
  obtain ⟨y'₃, hy'₃⟩ :=
    exists_approx_mod_span_cubes hdimA hmax hsurj hreg hk hk'
      (fun j ↦ v₃ (Ideal.Quotient.mk I₃ (MvPolynomial.X j)))
  obtain ⟨B', instRingB', instAlgAB', α₃, β, hSmB', hβα₃⟩ :=
    exists_standardSmooth_factorization_of_completedJacobian I₃ v₃ d d'
      hd_mem hd'_mem hd_reg hd'_reg y'₃ hy'₃ hr' f' hf' L' hL' H' htop' hP'
      hr f hf L hL H htop hP
  refine ⟨B', instRingB', instAlgAB', α₃.comp ι₃, β, hSmB', ?_⟩
  ext x
  have h1 := AlgHom.congr_fun hβα₃ (ι₃ x)
  rw [AlgHom.comp_apply] at h1
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h1]
  change v₀ (w₃ (ι₃ x)) = v₀ x
  have h2 := AlgHom.congr_fun hw₃ι₃ x
  rw [AlgHom.comp_apply] at h2
  rw [h2, AlgHom.id_apply]

/-- **Constructive General Néron Desingularization in dimension 2 (surjective completion map)**:
under the local, flatness, Cohen–Macaulay dimension-`2`, Henselianity, and completion-surjectivity
hypotheses of Section 2, any `A`-algebra morphism `v : A[Y_1, ..., Y_n] / I →ₐ[A] A'` such that
`v(H_{B/A}) A'` is `𝔪_{A'}`-primary (or `⊤`) factors through a standard smooth `A`-algebra `B'`. -/
theorem neronDesingularization_twoDim_of_surjective_adicCompletion_map
    {A A' : Type u} [CommRing A] [IsLocalRing A] [TauCeti.Ring.IsCohenMacaulay A]
    (hdimA : ringKrullDim A = 2) [CommRing A'] [HenselianLocalRing A'] [Algebra A A']
    [Module.Flat A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    (hsurj : Function.Surjective
      (AdicCompletion.mapₐ (Algebra.ofId A A') (maximalIdeal_le_comap_of_map_eq hmax)))
    {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (hprim : (elkikIdeal I).map v.toRingHom = ⊤ ∨
      ((elkikIdeal I).map v.toRingHom).IsPrimary ∧
        ((elkikIdeal I).map v.toRingHom).radical = IsLocalRing.maximalIdeal A') :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra A B')
      (α : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B') (β : B' →ₐ[A] A'),
      Algebra.IsStandardSmooth A B' ∧ β.comp α = v := by
  have : IsLocalHom (algebraMap A A') := isLocalHom_of_maximalIdeal_map_eq hmax
  obtain ⟨γ, γ', hreg, hγ_mem, hγ'_mem⟩ :=
    exists_isRegular_pair_of_isPrimary_map_elkikIdeal hdimA v hprim
  obtain ⟨q, b, v₀, _, hv₀_comp, hγ₀, hγ'₀⟩ :=
    exists_adjoinLinearPair_reduction I v hγ_mem hγ'_mem
  obtain ⟨B', instRingB', instAlgAB', α₀, β, hSmB', hβα₀⟩ :=
    exists_standardSmooth_from_elkik_pair_of_surjective_adicCompletion_map
      hdimA hmax hsurj (adjoinLinearPairIdeal I γ γ' b) v₀ hreg hγ₀ hγ'₀
  refine ⟨B', instRingB', instAlgAB', α₀.comp (adjoinLinearPairIncl I γ γ' b), β, hSmB', ?_⟩
  rw [← AlgHom.comp_assoc, hβα₀, hv₀_comp]

/-- **Constructive General Néron Desingularization in dimension 2** (Theorem 2):
let `A → A'` be a flat homomorphism from a `2`-dimensional Noetherian Cohen–Macaulay local ring `A`
to a Henselian local ring `A'` such that `𝔪_A A' = 𝔪_{A'}` and the `𝔪`-adic completions of `A`
and `A'` are isomorphic via `A → A'`. Then every `A`-morphism `v : A[Y_1, ..., Y_n] / I →ₐ[A] A'`
such that `v(H_{B/A}) A'` is `𝔪_{A'}`-primary (or `⊤`) factors through a standard smooth `A`-algebra
`B'`. -/
theorem neronDesingularization_twoDim
    {A A' : Type u} [CommRing A] [IsLocalRing A] [TauCeti.Ring.IsCohenMacaulay A]
    (hdimA : ringKrullDim A = 2) [CommRing A'] [HenselianLocalRing A'] [Algebra A A']
    [Module.Flat A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    (hcomp : Function.Bijective
      (AdicCompletion.mapₐ (Algebra.ofId A A') (maximalIdeal_le_comap_of_map_eq hmax)))
    {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (hprim : (elkikIdeal I).map v.toRingHom = ⊤ ∨
      ((elkikIdeal I).map v.toRingHom).IsPrimary ∧
        ((elkikIdeal I).map v.toRingHom).radical = IsLocalRing.maximalIdeal A') :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra A B')
      (α : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B') (β : B' →ₐ[A] A'),
      Algebra.IsStandardSmooth A B' ∧ β.comp α = v :=
  neronDesingularization_twoDim_of_surjective_adicCompletion_map hdimA hmax hcomp.2 I v hprim

/-- Specialization of `neronDesingularization_twoDim` when `v(H_{B/A}) A'` is strictly
`𝔪_{A'}`-primary (`IsPrimary` with radical `maximalIdeal A'`). -/
theorem neronDesingularization_twoDim_of_isPrimary
    {A A' : Type u} [CommRing A] [IsLocalRing A] [TauCeti.Ring.IsCohenMacaulay A]
    (hdimA : ringKrullDim A = 2) [CommRing A'] [HenselianLocalRing A'] [Algebra A A']
    [Module.Flat A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    (hcomp : Function.Bijective
      (AdicCompletion.mapₐ (Algebra.ofId A A') (maximalIdeal_le_comap_of_map_eq hmax)))
    {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
    (hprim : ((elkikIdeal I).map v.toRingHom).IsPrimary ∧
      ((elkikIdeal I).map v.toRingHom).radical = IsLocalRing.maximalIdeal A') :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra A B')
      (α : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B') (β : B' →ₐ[A] A'),
      Algebra.IsStandardSmooth A B' ∧ β.comp α = v :=
  neronDesingularization_twoDim hdimA hmax hcomp I v (Or.inr hprim)

end StepSevenAndMainTheorem

section SectionThreeAlgorithm

/-- **Section 3 Algorithm correctness (Step 2 branch, `γ, γ' ∈ H_{B/A} ∩ A`)**: given a regular
sequence `γ, γ' ∈ A` lying in `elkikIdeal I`, the Step 6–7 reduction yields `B_3 = A[Y_3] / I_3`,
`ι_3 : B → B_3`, `w_3 : B_3 → B` (`w_3.comp ι_3 = id`), and exponents `k, k' ≥ 1` with `d = γ ^ k`,
`d' = γ' ^ k'` such that for any flat local Henselian `A`-algebra `A'`, any `A`-morphism
`v : B →ₐ[A] A'`, and any `N`-jet approximation `y' : Fin n → A` to `v(Y)` modulo `𝔪_A^N A'`
where `(𝔪_A)^N ≤ (d^3, d'^3)`, `v` factors through a standard smooth `A`-algebra `B'`. -/
theorem algorithm_neronDesingularization_step2 {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A)) {γ γ' : A}
    (hreg : RingTheory.Sequence.IsRegular A [γ, γ'])
    (hγ : algebraMap A (MvPolynomial (Fin n) A ⧸ I) γ ∈ elkikIdeal I)
    (hγ' : algebraMap A (MvPolynomial (Fin n) A ⧸ I) γ' ∈ elkikIdeal I) :
    ∃ k k' : ℕ, 1 ≤ k ∧ 1 ≤ k' ∧
      ∀ {A' : Type u} [CommRing A'] [HenselianLocalRing A'] [Algebra A A'] [Module.Flat A A']
        [IsLocalHom (algebraMap A A')] (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A')
        (N : ℕ) (y' : Fin n → A),
        (IsLocalRing.maximalIdeal A) ^ N ≤ Ideal.span {(γ ^ k) ^ 3, (γ' ^ k') ^ 3} →
        (∀ j : Fin n,
          v (Ideal.Quotient.mk I (MvPolynomial.X j)) - algebraMap A A' (y' j) ∈
            ((IsLocalRing.maximalIdeal A) ^ N).map (algebraMap A A')) →
        ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra A B')
          (α : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B') (β : B' →ₐ[A] A'),
          Algebra.IsStandardSmooth A B' ∧ β.comp α = v := by
  obtain ⟨n₃, I₃, ι₃, w₃, k, k', r, r', q, q', hr, hr', f, L, H, f', L', H',
    hw₃ι₃, hk, hk', hf, hL, htop, hbot, hP, hf', hL', htop', hbot', hP'⟩ :=
    exists_step7_powers_and_jacobian_data I hγ hγ'
  let d : A := γ ^ k
  let d' : A := γ' ^ k'
  have hreg_pow : RingTheory.Sequence.IsRegular A [d, d'] := isRegular_pair_pow hreg hk hk'
  obtain ⟨hd_mem, hd'_mem⟩ := mem_maximalIdeal_of_isRegular_pair hreg_pow
  have hd_reg : IsSMulRegular A d := isSMulRegular_fst_of_isRegular_pair hreg_pow
  have hd'_reg : ∀ x : A, d' * x ∈ Ideal.span {d ^ 3} → x ∈ Ideal.span {d ^ 3} := by
    have hreg_cubes : RingTheory.Sequence.IsRegular A [d ^ 3, d' ^ 1] :=
      isRegular_pair_pow hreg_pow (by decide) (by decide)
    simpa [pow_one] using forall_mem_span_of_mul_mem_span hreg_cubes
  refine ⟨k, k', hk, hk', ?_⟩
  intro A' _ _ _ _ _ v N y' hbound hy'
  let v₃ : (MvPolynomial (Fin n₃) A ⧸ I₃) →ₐ[A] A' := v.comp w₃
  obtain ⟨y'₃, hy'₃⟩ :=
    exists_lift_approx_along_algHom w₃ v ((IsLocalRing.maximalIdeal A) ^ N) y' hy'
  have hy'₃_cubes : ∀ j : Fin n₃,
      v₃ (Ideal.Quotient.mk I₃ (MvPolynomial.X j)) - algebraMap A A' (y'₃ j) ∈
        (Ideal.span {d ^ 3, d' ^ 3} : Ideal A).map (algebraMap A A') :=
    fun j ↦ Ideal.map_mono hbound (hy'₃ j)
  obtain ⟨B', instRingB', instAlgAB', α₃, β, hSmB', hβα₃⟩ :=
    exists_standardSmooth_factorization_of_completedJacobian I₃ v₃ d d'
      hd_mem hd'_mem hd_reg hd'_reg y'₃ hy'₃_cubes hr' f' hf' L' hL' H' htop' hP'
      hr f hf L hL H htop hP
  refine ⟨B', instRingB', instAlgAB', α₃.comp ι₃, β, hSmB', ?_⟩
  ext x
  have h1 := AlgHom.congr_fun hβα₃ (ι₃ x)
  rw [AlgHom.comp_apply] at h1
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h1]
  change v (w₃ (ι₃ x)) = v x
  have h2 := AlgHom.congr_fun hw₃ι₃ x
  rw [AlgHom.comp_apply] at h2
  rw [h2, AlgHom.id_apply]

/-- **Existence of a sufficient jet bound in Step 7**: over a `2`-dimensional Noetherian local
ring `A`, for any length-`2` regular sequence `[γ, γ']` and exponents `k, k' ≥ 1`, there exists
`N₀ ≥ 1` such that `(maximalIdeal A) ^ N ≤ Ideal.span {(γ ^ k) ^ 3, (γ' ^ k') ^ 3}` for all
`N ≥ N₀`. -/
theorem exists_sufficient_jet_bound {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hdim : ringKrullDim A = 2) {γ γ' : A} (hreg : RingTheory.Sequence.IsRegular A [γ, γ'])
    {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (IsLocalRing.maximalIdeal A) ^ N ≤ Ideal.span {(γ ^ k) ^ 3, (γ' ^ k') ^ 3} := by
  have hreg_cubes : RingTheory.Sequence.IsRegular A [(γ ^ k) ^ 3, (γ' ^ k') ^ 3] := by
    have hpow : RingTheory.Sequence.IsRegular A [γ ^ k, γ' ^ k'] :=
      isRegular_pair_pow hreg hk hk'
    exact isRegular_pair_pow hpow (by decide) (by decide)
  obtain ⟨N₀, hN₀⟩ := exists_maximalIdeal_pow_le_span_pair_of_isRegular hdim hreg_cubes
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun N hN ↦ ?_⟩
  exact (Ideal.pow_le_pow_right ((le_max_left N₀ 1).trans hN)).trans hN₀

/-- **Section 3 Algorithm correctness (Steps 3–5 modular branch)**: given a regular sequence
`γ, γ' ∈ maximalIdeal A`, polynomials `b : Fin q → MvPolynomial (Fin n) A` mapping into
`elkikIdeal I`, `t ≥ 2`, an `N`-jet approximation `y'` to `v(Y)` modulo `𝔪_A^N A'` with
`𝔪_A^N ≤ (γ^t, γ'^t)`, and `A`-coefficients `z₀, z₀'` satisfying
`γ ≡ ∑ b_i(y') z₀_i`, `γ' ≡ ∑ b_i(y') z₀'_i (mod (γ^t, γ'^t))`, Steps 4–5 produce an `A`-algebra
lift `v_0 : B_0 →ₐ[A] A'` extending `v` with `γ, γ' ∈ H_{B_0/A}`. Under completion surjectivity,
Steps 6–21 then factor `v` through a standard smooth `A`-algebra `B'`. -/
theorem algorithm_neronDesingularization_steps3to5 {A A' : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (hdimA : ringKrullDim A = 2) [CommRing A'] [HenselianLocalRing A']
    [Algebra A A'] [Module.Flat A A']
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A A') = IsLocalRing.maximalIdeal A')
    (hsurj : Function.Surjective
      (AdicCompletion.mapₐ (Algebra.ofId A A') (maximalIdeal_le_comap_of_map_eq hmax)))
    {n q : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    {γ γ' : A} (hreg : RingTheory.Sequence.IsRegular A [γ, γ'])
    (b : Fin q → MvPolynomial (Fin n) A)
    (hb : ∀ i : Fin q, Ideal.Quotient.mk I (b i) ∈ elkikIdeal I)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A') {t N : ℕ} (ht : 2 ≤ t)
    (hbound_t : (IsLocalRing.maximalIdeal A) ^ N ≤ Ideal.span {γ ^ t, γ' ^ t})
    (y' : Fin n → A) (z₀ z₀' : Fin q → A)
    (hγ_mod : γ - ∑ i : Fin q, MvPolynomial.eval y' (b i) * z₀ i ∈ Ideal.span {γ ^ t, γ' ^ t})
    (hγ'_mod : γ' - ∑ i : Fin q, MvPolynomial.eval y' (b i) * z₀' i ∈ Ideal.span {γ ^ t, γ' ^ t})
    (hy' : ∀ j : Fin n,
      v (Ideal.Quotient.mk I (MvPolynomial.X j)) - algebraMap A A' (y' j) ∈
        ((IsLocalRing.maximalIdeal A) ^ N).map (algebraMap A A')) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra A B')
      (α : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] B') (β : B' →ₐ[A] A'),
      Algebra.IsStandardSmooth A B' ∧ β.comp α = v := by
  have : IsLocalHom (algebraMap A A') := isLocalHom_of_maximalIdeal_map_eq hmax
  obtain ⟨hγ_max, hγ'_max⟩ := mem_maximalIdeal_of_isRegular_pair hreg
  have hy_pow : ∀ j : Fin n,
      v (Ideal.Quotient.mk I (MvPolynomial.X j)) - algebraMap A A' (y' j) ∈
        (Ideal.span {γ ^ t, γ' ^ t} : Ideal A).map (algebraMap A A') :=
    fun j ↦ Ideal.map_mono hbound_t (hy' j)
  obtain ⟨v₀, hv₀_comp⟩ :=
    exists_adjoinLinearPair_of_approx_mod_pow I hγ_max hγ'_max b v ht y' z₀ z₀'
      hγ_mod hγ'_mod hy_pow
  obtain ⟨hγ₀, hγ'₀⟩ := elkikIdeal_adjoinLinearPair I γ γ' b hb
  obtain ⟨B', instRingB', instAlgAB', α₀, β, hSmB', hβα₀⟩ :=
    exists_standardSmooth_from_elkik_pair_of_surjective_adicCompletion_map
      hdimA hmax hsurj (adjoinLinearPairIdeal I γ γ' b) v₀ hreg hγ₀ hγ'₀
  refine ⟨B', instRingB', instAlgAB', α₀.comp (adjoinLinearPairIncl I γ γ' b), β, hSmB', ?_⟩
  rw [← AlgHom.comp_assoc, hβα₀, hv₀_comp]

end SectionThreeAlgorithm

section NonVacuityWitness

private noncomputable def counterexampleMaximalPolyIdeal : Ideal BasePolyRing :=
  (IsLocalRing.maximalIdeal CounterexampleBaseRing).map MvPolynomial.C ⊔
    Ideal.span {yVar}

private lemma sourceIdeal_le_sq_maximalPolyIdeal :
    sourceIdeal ≤ counterexampleMaximalPolyIdeal ^ 2 := by
  rw [sourceIdeal_def, Ideal.span_le]
  intro p hp
  have hx0 : MvPolynomial.C xZero ∈ counterexampleMaximalPolyIdeal :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (xZero_def ▸ MvPowerSeries.X_mem_maximalIdeal ℚ 0))
  have hx1 : MvPolynomial.C xOne ∈ counterexampleMaximalPolyIdeal :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (xOne_def ▸ MvPowerSeries.X_mem_maximalIdeal ℚ 1))
  have hy : yVar ∈ counterexampleMaximalPolyIdeal :=
    Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hsub : yVar - MvPolynomial.C xOne ∈ counterexampleMaximalPolyIdeal :=
    counterexampleMaximalPolyIdeal.sub_mem hy hx1
  rw [sq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [genFPrime_def]
    exact Ideal.mul_mem_mul hy hsub
  · rw [genF_def]
    have hx0_cube : MvPolynomial.C (xZero ^ 3) ∈ counterexampleMaximalPolyIdeal := by
      rw [map_pow, pow_three]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hx0)
    exact Ideal.mul_mem_mul hx0_cube hsub
  · rw [genF3_def]
    exact Ideal.mul_mem_mul hx1 hsub

private lemma pderiv_mem_maximalPolyIdeal_of_mem_sq {p : BasePolyRing}
    (hp : p ∈ counterexampleMaximalPolyIdeal ^ 2) :
    MvPolynomial.pderiv (0 : Fin 1) p ∈ counterexampleMaximalPolyIdeal := by
  rw [sq] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact counterexampleMaximalPolyIdeal.add_mem
      (counterexampleMaximalPolyIdeal.mul_mem_right _ ha)
      (counterexampleMaximalPolyIdeal.mul_mem_right _ hb)
  · intro x y hx hy
    rw [map_add]
    exact counterexampleMaximalPolyIdeal.add_mem hx hy

private lemma colon_empty_sourceIdeal_eq_bot :
    ((Ideal.span (Set.range fun i : Fin 0 ↦ (Fin.elim0 i : BasePolyRing)) :
      Submodule BasePolyRing BasePolyRing).colon (sourceIdeal : Set BasePolyRing)) = ⊥ := by
  have hrange : (Set.range fun i : Fin 0 ↦ (Fin.elim0 i : BasePolyRing)) = ∅ :=
    Set.range_eq_empty_iff.mpr inferInstance
  rw [hrange, Ideal.span_empty, eq_bot_iff]
  intro L hL
  rw [Submodule.mem_colon] at hL
  have hgenF3 : genF3 ∈ sourceIdeal := by
    rw [sourceIdeal_def]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hmul : L * genF3 = 0 :=
    (Submodule.mem_bot BasePolyRing).mp (hL genF3 hgenF3)
  have hne : genF3 ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : BasePolyRing ↦ p.coeff (Finsupp.single (0 : Fin 1) 1)) h0
    have hneq : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h
      have h' := DFunLike.congr_fun h 0
      simp at h'
    have hc_lhs : genF3.coeff (Finsupp.single (0 : Fin 1) 1) = xOne := by
      have hyc : yVar.coeff (Finsupp.single (0 : Fin 1) 1) = 1 := by
        rw [yVar_def, MvPolynomial.coeff_X]; simp
      have hcc :
          (MvPolynomial.C xOne : BasePolyRing).coeff (Finsupp.single (0 : Fin 1) 1) = 0 := by
        rw [MvPolynomial.coeff_C]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hneq h)
      calc
        genF3.coeff (Finsupp.single (0 : Fin 1) 1)
          = (MvPolynomial.C xOne * yVar - MvPolynomial.C xOne * MvPolynomial.C xOne).coeff
              (Finsupp.single (0 : Fin 1) 1) := by rw [genF3_def, mul_sub]
        _ = xOne * yVar.coeff (Finsupp.single (0 : Fin 1) 1) -
              xOne * (MvPolynomial.C xOne : BasePolyRing).coeff
                (Finsupp.single (0 : Fin 1) 1) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
        _ = xOne := by rw [hyc, hcc, mul_one, mul_zero, sub_zero]
    have hc_rhs : (0 : BasePolyRing).coeff (Finsupp.single (0 : Fin 1) 1) = 0 := by
      rw [AddMonoidAlgebra.coeff_zero]
      rfl
    rw [hc_lhs, hc_rhs] at hc
    exact (xOne_def ▸ MvPowerSeries.prime_X ℚ (σ := Fin 2) 1).ne_zero hc
  exact (Submodule.mem_bot BasePolyRing).mpr ((mul_eq_zero.mp hmul).resolve_right hne)

private lemma sourceAlgebraMaximalPrime_isPrime :
    (counterexampleMaximalPolyIdeal.map (Ideal.Quotient.mk sourceIdeal)).IsPrime := by
  let P : Ideal SourceAlgebra :=
    counterexampleMaximalPolyIdeal.map (Ideal.Quotient.mk sourceIdeal)
  let ψ : BasePolyRing →+* ℚ :=
    (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℚ)).comp
      (MvPolynomial.eval₂Hom (RingHom.id _) (fun _ : Fin 1 ↦ (0 : CounterexampleBaseRing)))
  have hkerψ : RingHom.ker ψ = counterexampleMaximalPolyIdeal := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hconst : MvPowerSeries.constantCoeff (p.eval 0) = 0 := by
        simpa [ψ, MvPolynomial.eval₂Hom_eq_bind₂, MvPolynomial.eval] using hp
      have heval_max : p.eval 0 ∈ IsLocalRing.maximalIdeal CounterexampleBaseRing :=
        MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mpr
          (hconst.symm ▸ (IsLocalRing.maximalIdeal ℚ).zero_mem)
      have hsub : p - MvPolynomial.C (p.eval 0) ∈ Ideal.span {yVar} := by
        clear hp hconst heval_max
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ h₁ h₂ =>
          rw [map_add, map_add, show p₁ + p₂ - (MvPolynomial.C (p₁.eval 0) +
              MvPolynomial.C (p₂.eval 0)) =
            (p₁ - MvPolynomial.C (p₁.eval 0)) + (p₂ - MvPolynomial.C (p₂.eval 0)) by ring]
          exact Ideal.add_mem _ h₁ h₂
        | mul_X p j _ =>
          fin_cases j
          rw [yVar_def, Ideal.mem_span_singleton]
          exact ⟨p, by simp [mul_comm]⟩
      have hsum := counterexampleMaximalPolyIdeal.add_mem
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ heval_max))
        (Ideal.mem_sup_right hsub)
      simpa using hsum
    · dsimp only [counterexampleMaximalPolyIdeal]
      rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
      refine ⟨fun a ha ↦ ?_, ?_⟩
      · rw [Ideal.mem_comap, RingHom.mem_ker]
        have hconst := MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp ha
        have hzero : MvPowerSeries.constantCoeff a = 0 := by
          by_contra hne
          exact (IsLocalRing.mem_maximalIdeal _).mp hconst (Ne.isUnit hne)
        simpa [ψ] using hzero
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [ψ, yVar_def]
  have hle_ker : ∀ a ∈ sourceIdeal, ψ a = 0 := fun a ha ↦ by
    have ha' : a ∈ RingHom.ker ψ := by
      rw [hkerψ]
      exact (sourceIdeal_le_sq_maximalPolyIdeal.trans (Ideal.pow_le_self (by decide))) ha
    exact RingHom.mem_ker.mp ha'
  let ψQ : SourceAlgebra →+* ℚ := Ideal.Quotient.lift sourceIdeal ψ hle_ker
  have hkerQ : RingHom.ker ψQ = P := by
    ext b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    change ψ p = 0 ↔ Ideal.Quotient.mk sourceIdeal p ∈ P
    rw [← RingHom.mem_ker, hkerψ]
    constructor
    · intro hp; exact Ideal.mem_map_of_mem _ hp
    · intro hp
      obtain ⟨q, hq, hqp⟩ :=
        (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk sourceIdeal)
          Ideal.Quotient.mk_surjective).mp hp
      have hdiff : p - q ∈ sourceIdeal := Ideal.Quotient.eq.mp hqp.symm
      have hdiff_m :=
        sourceIdeal_le_sq_maximalPolyIdeal.trans (Ideal.pow_le_self (by decide)) hdiff
      simpa using counterexampleMaximalPolyIdeal.add_mem hq hdiff_m
  change P.IsPrime
  rw [← hkerQ]
  exact RingHom.ker_isPrime ψQ

private lemma elkikIdeal_sourceIdeal_le_prime :
    let P : Ideal SourceAlgebra :=
      counterexampleMaximalPolyIdeal.map (Ideal.Quotient.mk sourceIdeal)
    elkikIdeal sourceIdeal ≤ P := by
  intro P
  have hprimeP : P.IsPrime := sourceAlgebraMaximalPrime_isPrime
  rw [elkikIdeal_def]
  refine hprimeP.isRadical.radical_le_iff.mpr ?_
  rw [rawElkikIdeal_le_iff]
  intro r hr f
  rw [Ideal.map_le_iff_le_comap, multiplierMinorIdeal_le_iff]
  intro L hL μ
  rw [Ideal.mem_comap]
  refine Ideal.mem_map_of_mem _ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · have hcolon : ((Ideal.span (Set.range fun i : Fin 0 ↦ (f i : BasePolyRing)) :
        Submodule BasePolyRing BasePolyRing).colon (sourceIdeal : Set BasePolyRing)) = ⊥ := by
      have hrange : (Set.range fun i : Fin 0 ↦ (f i : BasePolyRing)) = ∅ :=
        Set.range_eq_empty_iff.mpr inferInstance
      rw [hrange]
      simpa using colon_empty_sourceIdeal_eq_bot
    have hL0 : L = 0 := (Submodule.mem_bot BasePolyRing).mp (hcolon ▸ hL)
    rw [hL0, zero_mul]
    exact counterexampleMaximalPolyIdeal.zero_mem
  · have hdet_mem : ((jacobianMatrix fun i : Fin 1 ↦ (f i : BasePolyRing)).submatrix id μ).det ∈
        counterexampleMaximalPolyIdeal := by
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, id_eq, jacobianMatrix_apply]
      have hf0 : (f 0 : BasePolyRing) ∈ counterexampleMaximalPolyIdeal ^ 2 :=
        sourceIdeal_le_sq_maximalPolyIdeal (f 0).2
      have hp := pderiv_mem_maximalPolyIdeal_of_mem_sq hf0
      rwa [Fin.eq_zero (μ 0)]
    exact counterexampleMaximalPolyIdeal.mul_mem_left L hdet_mem

/-- **Non-smoothness and `𝔪`-primarity on an intended 2-dimensional singularity**:
over `CounterexampleBaseRing = ℚ⟦X_0, X_1⟧`, the algebra `SourceAlgebra = A[Y_0] / I` from
`ErrataCounterexample` is **not** smooth over `A`, while `(elkikIdeal sourceIdeal).map sourceMor`
is a proper `𝔪_A`-primary ideal. -/
theorem sourceAlgebra_nonSmooth_primary_witness :
    ¬ Algebra.Smooth CounterexampleBaseRing SourceAlgebra ∧
      (elkikIdeal sourceIdeal).map sourceMor.toRingHom ≠ ⊤ ∧
      ((elkikIdeal sourceIdeal).map sourceMor.toRingHom).IsPrimary ∧
      ((elkikIdeal sourceIdeal).map sourceMor.toRingHom).radical =
        IsLocalRing.maximalIdeal CounterexampleBaseRing := by
  have hstanding := counterexampleBaseRing_standing_hypotheses
  let P : Ideal SourceAlgebra :=
    counterexampleMaximalPolyIdeal.map (Ideal.Quotient.mk sourceIdeal)
  have hP_prime : P.IsPrime := sourceAlgebraMaximalPrime_isPrime
  have helk_le : elkikIdeal sourceIdeal ≤ P := elkikIdeal_sourceIdeal_le_prime
  have hnotSm : ¬ Algebra.Smooth CounterexampleBaseRing SourceAlgebra := by
    intro hsm
    have hsmAt : Algebra.IsSmoothAt CounterexampleBaseRing (A := SourceAlgebra) P := inferInstance
    exact (isSmoothAt_iff_not_elkikIdeal_le_of_isNoetherianRing.mp hsmAt) helk_le
  have hmap_le : (elkikIdeal sourceIdeal).map sourceMor.toRingHom ≤
      IsLocalRing.maximalIdeal CounterexampleBaseRing := by
    rw [Ideal.map_le_iff_le_comap]
    refine helk_le.trans ?_
    rw [Ideal.map_le_iff_le_comap]
    dsimp only [counterexampleMaximalPolyIdeal]
    rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [Ideal.mem_comap, Ideal.mem_comap]
      change sourceMor (Ideal.Quotient.mk sourceIdeal (MvPolynomial.C a)) ∈
        IsLocalRing.maximalIdeal CounterexampleBaseRing
      rw [← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
      simpa using ha
    · rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap]
      change sourceMor (Ideal.Quotient.mk sourceIdeal yVar) ∈
        IsLocalRing.maximalIdeal CounterexampleBaseRing
      rw [sourceMor_mk_yVar, xOne_def]
      exact MvPowerSeries.X_mem_maximalIdeal ℚ 1
  have hne_top : (elkikIdeal sourceIdeal).map sourceMor.toRingHom ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hmap_le
  have hcol := sourceIdeal_colon_membership_and_congruence
  have hd_mem_elk : algebraMap CounterexampleBaseRing SourceAlgebra dElem ∈
      elkikIdeal sourceIdeal := by
    have hgenF_mem : genF ∈ sourceIdeal := by
      rw [sourceIdeal_def]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    let f2 : Fin 1 → sourceIdeal := fun _ ↦ ⟨genF, hgenF_mem⟩
    have hL : MvPolynomial.C (xZero ^ 3) ∈
        (Ideal.span (Set.range fun i : Fin 1 ↦ (f2 i : BasePolyRing)) :
          Submodule BasePolyRing BasePolyRing).colon sourceIdeal := by
      rw [Submodule.mem_colon]
      have hspan : (Set.range fun i : Fin 1 ↦ (f2 i : BasePolyRing)) = {genF} := by
        ext x; simp [f2]
      rw [hspan]
      intro p hp
      rw [sourceIdeal_def] at hp
      refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [smul_add]; exact Ideal.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c ha) hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact hcol.2.2.1.1
      · exact hcol.2.2.1.2.1
      · exact hcol.2.2.1.2.2
    have hpderiv : MvPolynomial.pderiv (0 : Fin 1) genF = MvPolynomial.C (xZero ^ 3) := by
      simp [genF_def, yVar_def]
    have hdet :
        ((jacobianMatrix fun i : Fin 1 ↦ (f2 i : BasePolyRing)).submatrix id
          (Equiv.refl (Fin 1)).toEmbedding).det = MvPolynomial.C (xZero ^ 3) := by
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, id_eq, jacobianMatrix_apply]
      simpa [f2] using hpderiv
    have hm := mk_mul_submatrix_det_mem_elkikIdeal (by decide) f2 hL
      (Equiv.refl (Fin 1)).toEmbedding
    rw [hdet, hcol.2.2.2] at hm
    simpa [IsScalarTower.algebraMap_apply CounterexampleBaseRing BasePolyRing SourceAlgebra]
      using hm
  have hd'_mem_elk : algebraMap CounterexampleBaseRing SourceAlgebra dPrimeElem ∈
      elkikIdeal sourceIdeal := by
    have hgenFP_mem : genFPrime ∈ sourceIdeal := by
      rw [sourceIdeal_def]
      exact Ideal.subset_span (Set.mem_insert _ _)
    let f1 : Fin 1 → sourceIdeal := fun _ ↦ ⟨genFPrime, hgenFP_mem⟩
    have hL : yVar ∈
        (Ideal.span (Set.range fun i : Fin 1 ↦ (f1 i : BasePolyRing)) :
          Submodule BasePolyRing BasePolyRing).colon sourceIdeal := by
      rw [Submodule.mem_colon]
      have hspan : (Set.range fun i : Fin 1 ↦ (f1 i : BasePolyRing)) = {genFPrime} := by
        ext x; simp [f1]
      rw [hspan]
      intro p hp
      rw [sourceIdeal_def] at hp
      refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [smul_add]; exact Ideal.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c ha) hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact hcol.1.1
      · exact hcol.1.2.1
      · exact hcol.1.2.2
    have hpderiv : MvPolynomial.pderiv (0 : Fin 1) genFPrime = 2 * yVar - MvPolynomial.C xOne := by
      simp only [genFPrime_def, yVar_def, map_sub, Derivation.leibniz, MvPolynomial.pderiv_X,
        Pi.single_eq_same, MvPolynomial.pderiv_C, sub_zero, smul_eq_mul, mul_one]
      ring
    have hdet :
        ((jacobianMatrix fun i : Fin 1 ↦ (f1 i : BasePolyRing)).submatrix id
          (Equiv.refl (Fin 1)).toEmbedding).det = 2 * yVar - MvPolynomial.C xOne := by
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, id_eq, jacobianMatrix_apply]
      simpa [f1] using hpderiv
    have hm := mk_mul_submatrix_det_mem_elkikIdeal (by decide) f1 hL
      (Equiv.refl (Fin 1)).toEmbedding
    rw [hdet, mul_comm yVar _] at hm
    have heq : Ideal.Quotient.mk sourceIdeal ((2 * yVar - MvPolynomial.C xOne) * yVar) =
        algebraMap CounterexampleBaseRing SourceAlgebra dPrimeElem := by
      rw [IsScalarTower.algebraMap_apply CounterexampleBaseRing BasePolyRing SourceAlgebra,
        MvPolynomial.algebraMap_eq, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
      exact hcol.2.1
    rwa [heq] at hm
  have hspan_le :
      Ideal.span {dElem, dPrimeElem} ≤ (elkikIdeal sourceIdeal).map sourceMor.toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simpa [AlgHom.commutes] using Ideal.mem_map_of_mem sourceMor.toRingHom hd_mem_elk
    · simpa [AlgHom.commutes] using Ideal.mem_map_of_mem sourceMor.toRingHom hd'_mem_elk
  have hrad_eq : ((elkikIdeal sourceIdeal).map sourceMor.toRingHom).radical =
      IsLocalRing.maximalIdeal CounterexampleBaseRing := by
    apply le_antisymm
    · exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.isRadical.radical_le_iff.mpr hmap_le
    · rw [← hstanding.2.2.2.2.2.1]
      exact Ideal.radical_mono hspan_le
  have hprim : ((elkikIdeal sourceIdeal).map sourceMor.toRingHom).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical
      (hrad_eq ▸ IsLocalRing.maximalIdeal.isMaximal CounterexampleBaseRing)
  exact ⟨hnotSm, hne_top, hprim, hrad_eq⟩

/-- **Joint intended-domain desingularization witness**: `CounterexampleBaseRing` and
`sourceMor : SourceAlgebra →ₐ[CounterexampleBaseRing] CounterexampleBaseRing` jointly satisfy
every hypothesis of `neronDesingularization_twoDim_of_isPrimary`, yielding a concrete standard
smooth `CounterexampleBaseRing`-algebra `B'` through which `sourceMor` factors. -/
theorem sourceAlgebra_twoDim_desingularization_witness :
    ∃ (B' : Type) (_ : CommRing B') (_ : Algebra CounterexampleBaseRing B')
      (α : SourceAlgebra →ₐ[CounterexampleBaseRing] B')
      (β : B' →ₐ[CounterexampleBaseRing] CounterexampleBaseRing),
      Algebra.IsStandardSmooth CounterexampleBaseRing B' ∧ β.comp α = sourceMor := by
  have hprops := counterexampleBaseRing_properties
  have hwit := sourceAlgebra_nonSmooth_primary_witness
  have : IsLocalRing CounterexampleBaseRing := hprops.1
  have : IsNoetherianRing CounterexampleBaseRing := hprops.2.1
  have : TauCeti.Ring.IsCohenMacaulay CounterexampleBaseRing := hprops.2.2.2.1
  have : HenselianLocalRing CounterexampleBaseRing := hprops.2.2.2.2.1
  have hmax : (IsLocalRing.maximalIdeal CounterexampleBaseRing).map
        (algebraMap CounterexampleBaseRing CounterexampleBaseRing) =
      IsLocalRing.maximalIdeal CounterexampleBaseRing := by
    simp
  have hcomp : Function.Bijective
      (AdicCompletion.mapₐ (Algebra.ofId CounterexampleBaseRing CounterexampleBaseRing)
        (maximalIdeal_le_comap_of_map_eq hmax)) := by
    simpa [AdicCompletion.mapₐ_id] using Function.bijective_id
  exact neronDesingularization_twoDim_of_isPrimary hprops.2.2.2.2.2.1 hmax hcomp
    sourceIdeal sourceMor ⟨hwit.2.2.1, hwit.2.2.2⟩

end NonVacuityWitness

end Papers.arxiv_1612_01827
