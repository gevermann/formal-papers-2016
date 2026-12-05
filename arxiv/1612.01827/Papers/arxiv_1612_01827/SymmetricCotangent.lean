module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Pfister, Dorin Popescu,
   "Construction of Neron Desingularization for Two Dimensional Rings", arXiv:1612.01827v1,
   https://arxiv.org/abs/1612.01827. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Papers.arxiv_1612_01827.ElkikIdeal

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality

/-!
# Symmetric Algebra of the Conormal Module and Kähler Freeness

Formalizes the symmetric algebra `S_B(I / I^2)` of the conormal module over
`B = A[Y_1, ..., Y_n] / I`, its explicit polynomial presentation, its retraction onto `B`, the
freeness of localized Kähler differentials `(Ω_{B_1 / A})_γ` for `γ ∈ H_{B / A}`, and the Elkik
ideal inclusion `H_{B / A} B_1 ⊆ H_{B_1 / A}` from Section 2 of Gerhard Pfister and Dorin Popescu,
*Construction of Neron Desingularization for Two Dimensional Rings* (`arXiv:1612.01827v1`), under
standard Lean axioms.

## Main declarations

- `canonicalGenerators`, `canonicalCotangentEquiv`: canonical `A`-algebra generators of
  `B = A[Y_1, ..., Y_n] / I` and linear identification of `(canonicalGenerators I).toExtension`
  cotangent module with `I / I^2`.
- `cotangentSymAlg`, `cotangentSymAlgIncl`, `cotangentSymAlgRetract`,
  `cotangentSymAlgRetract_comp_incl`: the symmetric algebra `B_1 = S_B(I / I^2)`, the canonical
  `A`-algebra inclusion `B → B_1`, and the retraction `w : B_1 → B` vanishing on `I / I^2`.
- `symmetricAlgebraPresentationEquiv`: polynomial presentation
  `S_B(M) ≃ₐ[B] B[T_1, ..., T_n] / (∑_i a_{ij} T_i)` associated to a finite presentation
  `B^m → B^n → M → 0`.
- `free_kaehlerDifferential_localizationAway_cotangentSymAlg`: freeness of
  `Ω[(B_1)_γ⁄A]` over `(B_1)_γ` for every `γ ∈ H_{B / A}` over an arbitrary commutative ring `A`.
- `elkikIdeal_map_le_of_algEquiv_cotangentSymAlg`, `exists_symmetricCotangent_presentation`:
  polynomial quotient presentation `B_1 = A[Y_1, ..., Y_{n_1}] / I_1 ≃ₐ[A] S_B(I / I^2)` over a
  Noetherian base ring `A` satisfying `H_{B / A} B_1 ⊆ H_{B_1 / A}`, retraction compatibility,
  and freeness of localized Kähler differentials.

## Source correspondence

- `main.tex` (Section 2, Lemma 3 (1), lines 260–262 & 271–273, `arXiv:1612.01827v1`):
  - Symmetric algebra of a finitely presented module (Footnote 2):
    `symmetricAlgebraPresentationEquiv`.
  - Freeness of `(Ω_{B_1 / A})_γ` over `(B_1)_γ` for `γ ∈ H_{B / A}`:
    `free_kaehlerDifferential_localizationAway_cotangentSymAlg`.
  - Inclusion `H_{B / A} B_1 ⊆ H_{B_1 / A}` and retraction reduction `w : B_1 → B`:
    `cotangentSymAlgIncl`, `cotangentSymAlgRetract`, `cotangentSymAlgRetract_comp_incl`,
    `elkikIdeal_map_le_of_algEquiv_cotangentSymAlg`, `exists_symmetricCotangent_presentation`.
-/

public section

namespace Papers.arxiv_1612_01827

open TensorProduct

section CotangentSymAlgDefs

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The canonical `A`-algebra generators `Y_1, ..., Y_n` of `B = A[Y_1, ..., Y_n] / I`, preserving
the definitional quotient algebra structure from `MvPolynomial (Fin n) A`. -/
@[expose]
noncomputable def canonicalGenerators (I : Ideal (MvPolynomial (Fin n) A)) :
    Algebra.Generators A (MvPolynomial (Fin n) A ⧸ I) (Fin n) :=
  Algebra.Generators.naive

/-- Defining equation for `canonicalGenerators`. -/
theorem canonicalGenerators_def (I : Ideal (MvPolynomial (Fin n) A)) :
    canonicalGenerators I = Algebra.Generators.naive := by
  rfl

@[simp]
theorem canonicalGenerators_val (I : Ideal (MvPolynomial (Fin n) A)) (j : Fin n) :
    (canonicalGenerators I).val j = Ideal.Quotient.mk I (MvPolynomial.X j) := by
  rfl

@[simp]
theorem canonicalGenerators_toExtension_ker (I : Ideal (MvPolynomial (Fin n) A)) :
    (canonicalGenerators I).toExtension.ker = I := by
  ext p
  change Ideal.Quotient.mk I p = 0 ↔ p ∈ I
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Canonical `A[Y_1, ..., Y_n]`-linear isomorphism between the extension cotangent module of
`canonicalGenerators I` and the conormal module `I.Cotangent` (`I / I^2`). -/
noncomputable def canonicalCotangentEquiv (I : Ideal (MvPolynomial (Fin n) A)) :
    (canonicalGenerators I).toExtension.Cotangent ≃ₗ[MvPolynomial (Fin n) A] I.Cotangent := by
  let P := (canonicalGenerators I).toExtension
  let J : Ideal (MvPolynomial (Fin n) A) := P.ker
  let eKer : J.Cotangent ≃ₗ[MvPolynomial (Fin n) A] I.Cotangent :=
    Ideal.Cotangent.equivOfEq J I (canonicalGenerators_toExtension_ker I)
  exact
    { __ := P.cotangentEquivCotangentKer.toAddEquiv.trans eKer.toAddEquiv
      map_smul' := fun r x ↦ by
        let r' : P.Ring := r
        let y : J.Cotangent := P.cotangentEquivCotangentKer x
        have h₁ : P.cotangentEquivCotangentKer (r' • x) = r' • P.cotangentEquivCotangentKer x :=
          P.cotangentEquivCotangentKer.map_smul r' x
        have h₂ : eKer (r • y) = r • eKer y := eKer.map_smul r y
        exact (congrArg eKer h₁).trans h₂ }

@[simp]
theorem canonicalCotangentEquiv_mk (I : Ideal (MvPolynomial (Fin n) A))
    (x : MvPolynomial (Fin n) A) (hx : x ∈ I) :
    canonicalCotangentEquiv I
      (Algebra.Extension.Cotangent.mk ⟨x, (canonicalGenerators_toExtension_ker I).symm ▸ hx⟩) =
      I.toCotangent ⟨x, hx⟩ := by
  let J : Ideal (MvPolynomial (Fin n) A) := (canonicalGenerators I).toExtension.ker
  have hJI : J = I := canonicalGenerators_toExtension_ker I
  have hxJ : x ∈ J := hJI.symm ▸ hx
  exact Ideal.Cotangent.equivOfEq_toCotangent J I hJI ⟨x, hxJ⟩

/-- The symmetric algebra `B_1 = S_B(I / I^2)` of the conormal module of
`B = A[Y_1, ..., Y_n] / I` over `B`. -/
noncomputable abbrev cotangentSymAlg (I : Ideal (MvPolynomial (Fin n) A)) : Type _ :=
  SymmetricAlgebra (MvPolynomial (Fin n) A ⧸ I) (canonicalGenerators I).toExtension.Cotangent

/-- The canonical `A`-algebra inclusion `B → B_1 = S_B(I / I^2)`. -/
noncomputable def cotangentSymAlgIncl (I : Ideal (MvPolynomial (Fin n) A)) :
    (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] cotangentSymAlg I :=
  IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A ⧸ I) (cotangentSymAlg I)

/-- Defining equation for `cotangentSymAlgIncl`. -/
theorem cotangentSymAlgIncl_def (I : Ideal (MvPolynomial (Fin n) A)) :
    cotangentSymAlgIncl I =
      IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A ⧸ I) (cotangentSymAlg I) := by
  rfl

@[simp]
theorem cotangentSymAlgIncl_apply (I : Ideal (MvPolynomial (Fin n) A))
    (b : MvPolynomial (Fin n) A ⧸ I) :
    cotangentSymAlgIncl I b = algebraMap (MvPolynomial (Fin n) A ⧸ I) (cotangentSymAlg I) b := by
  rfl

/-- The `A`-algebra retraction `w : S_B(I / I^2) → B` mapping `I / I^2` to `0`. -/
noncomputable def cotangentSymAlgRetract (I : Ideal (MvPolynomial (Fin n) A)) :
    cotangentSymAlg I →ₐ[A] (MvPolynomial (Fin n) A ⧸ I) :=
  (SymmetricAlgebra.lift
    (0 : (canonicalGenerators I).toExtension.Cotangent →ₗ[MvPolynomial (Fin n) A ⧸ I]
      (MvPolynomial (Fin n) A ⧸ I))).restrictScalars A

/-- Defining equation for `cotangentSymAlgRetract`. -/
theorem cotangentSymAlgRetract_def (I : Ideal (MvPolynomial (Fin n) A)) :
    cotangentSymAlgRetract I =
      (SymmetricAlgebra.lift
        (0 : (canonicalGenerators I).toExtension.Cotangent →ₗ[MvPolynomial (Fin n) A ⧸ I]
          (MvPolynomial (Fin n) A ⧸ I))).restrictScalars A := by
  rfl

@[simp]
theorem cotangentSymAlgRetract_ι (I : Ideal (MvPolynomial (Fin n) A))
    (x : (canonicalGenerators I).toExtension.Cotangent) :
    cotangentSymAlgRetract I
      (SymmetricAlgebra.ι (MvPolynomial (Fin n) A ⧸ I)
        (canonicalGenerators I).toExtension.Cotangent x) = 0 := by
  simp [cotangentSymAlgRetract_def]

@[simp]
theorem cotangentSymAlgRetract_algebraMap (I : Ideal (MvPolynomial (Fin n) A))
    (b : MvPolynomial (Fin n) A ⧸ I) :
    cotangentSymAlgRetract I
      (algebraMap (MvPolynomial (Fin n) A ⧸ I) (cotangentSymAlg I) b) = b := by
  rw [cotangentSymAlgRetract_def]
  exact AlgHom.commutes _ b

/-- The retraction `cotangentSymAlgRetract I` is a left inverse to `cotangentSymAlgIncl I`. -/
@[simp]
theorem cotangentSymAlgRetract_comp_incl (I : Ideal (MvPolynomial (Fin n) A)) :
    (cotangentSymAlgRetract I).comp (cotangentSymAlgIncl I) =
      AlgHom.id A (MvPolynomial (Fin n) A ⧸ I) := by
  ext b
  simp

end CotangentSymAlgDefs

section SymmetricAlgebraPresentation

/-- **Explicit polynomial presentation of a symmetric algebra**: given a finite presentation
`B^m →[α] B^n →[π] M → 0` of a `B`-module `M` (`π` surjective and `Exact α π`), the symmetric
algebra `S_B(M)` is `B`-algebra isomorphic to `B[T_1, ..., T_n] / J`, where `J` is generated by
the linear forms `∑_{i=1}^n α(e_j)_i T_i` for `j = 1, ..., m`. -/
noncomputable def symmetricAlgebraPresentationEquiv {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M] {m n : ℕ} (α : (Fin m → B) →ₗ[B] (Fin n → B)) (π : (Fin n → B) →ₗ[B] M)
    (hπ : Function.Surjective π) (hexact : Function.Exact α π) :
    SymmetricAlgebra B M ≃ₐ[B]
      (MvPolynomial (Fin n) B ⧸
        Ideal.span
          (Set.range fun j : Fin m ↦
            ∑ i : Fin n, MvPolynomial.C (α (Pi.single j 1) i) * MvPolynomial.X i)) := by
  classical
  let b : Module.Basis (Fin n) B (Fin n → B) := Pi.basisFun B (Fin n)
  let ePoly : SymmetricAlgebra B (Fin n → B) ≃ₐ[B] MvPolynomial (Fin n) B :=
    SymmetricAlgebra.equivMvPolynomial b
  let ψ : MvPolynomial (Fin n) B →ₐ[B] SymmetricAlgebra B M :=
    (SymmetricAlgebra.map B π).comp ePoly.symm.toAlgHom
  have hψ_surj : Function.Surjective ψ :=
    (SymmetricAlgebra.map_surjective B π hπ).comp ePoly.symm.surjective
  let linForm : (Fin n → B) →ₗ[B] MvPolynomial (Fin n) B :=
    ePoly.toLinearMap ∘ₗ SymmetricAlgebra.ι B (Fin n → B)
  have hlinForm : ∀ v : Fin n → B,
      linForm v = ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i := by
    intro v
    dsimp only [linForm]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.map_smul, AlgEquiv.toLinearMap_apply, map_smul,
      SymmetricAlgebra.equivMvPolynomial_ι_apply, Pi.basisFun_repr, MvPolynomial.smul_eq_C_mul]
  let J : Ideal (MvPolynomial (Fin n) B) :=
    Ideal.span (Set.range fun j : Fin m ↦ linForm (α (Pi.single j 1)))
  have hJ_eq : J =
      Ideal.span
        (Set.range fun j : Fin m ↦
          ∑ i : Fin n, MvPolynomial.C (α (Pi.single j 1) i) * MvPolynomial.X i) := by
    dsimp only [J]
    congr 1; ext p; simp [hlinForm]
  have hker : RingHom.ker ψ.toRingHom = J := by
    have hker_map : RingHom.ker (SymmetricAlgebra.map B π).toRingHom =
        Ideal.span (SymmetricAlgebra.ι B (Fin n → B) '' (LinearMap.ker π : Set (Fin n → B))) :=
      SymmetricAlgebra.ker_map_of_surjective π hπ
    have hker_π : LinearMap.ker π =
        Submodule.span B (Set.range fun j : Fin m ↦ α (Pi.single j 1)) := by
      rw [LinearMap.exact_iff.mp hexact]
      have htop : (⊤ : Submodule B (Fin m → B)) =
          Submodule.span B (Set.range fun j : Fin m ↦ Pi.single j (1 : B)) := by
        rw [← (Pi.basisFun B (Fin m)).span_eq]
        congr 1; ext v; simp
      rw [LinearMap.range_eq_map, htop, Submodule.map_span, ← Set.range_comp]
      rfl
    have hker_ψ : RingHom.ker ψ.toRingHom =
        (RingHom.ker (SymmetricAlgebra.map B π).toRingHom).map ePoly.toAlgHom.toRingHom := by
      ext p
      rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective ePoly.toAlgHom.toRingHom
        ePoly.surjective]
      constructor
      · intro hp
        exact ⟨ePoly.symm p, hp, ePoly.apply_symm_apply p⟩
      · rintro ⟨q, hq, rfl⟩
        change SymmetricAlgebra.map B π (ePoly.symm (ePoly q)) = 0
        rw [ePoly.symm_apply_apply]
        exact hq
    rw [hker_ψ, hker_map, Ideal.map_span, ← Set.image_comp]
    have himg : (ePoly.toAlgHom.toRingHom ∘ SymmetricAlgebra.ι B (Fin n → B)) ''
        (LinearMap.ker π : Set (Fin n → B)) =
        ((LinearMap.ker π).map linForm : Set (MvPolynomial (Fin n) B)) := by
      rfl
    rw [himg, hker_π, Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro p hp
      refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ Ideal.subset_span ⟨j, rfl⟩) (by simp)
        (fun _ _ _ _ hx hy ↦ J.add_mem hx hy)
        (fun c x _ hx ↦ by rw [← MvPolynomial.C_mul']; exact J.mul_mem_left _ hx) hp
    · exact Ideal.span_mono Submodule.subset_span
  exact (Ideal.quotientKerAlgEquivOfSurjective hψ_surj).symm.trans
    (Ideal.quotientEquivAlgOfEq B (hker.trans hJ_eq))

@[simp]
theorem symmetricAlgebraPresentationEquiv_symm_mk_X {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M] {m n : ℕ} (α : (Fin m → B) →ₗ[B] (Fin n → B)) (π : (Fin n → B) →ₗ[B] M)
    (hπ : Function.Surjective π) (hexact : Function.Exact α π) (i : Fin n) :
    (symmetricAlgebraPresentationEquiv α π hπ hexact).symm
      (Ideal.Quotient.mk
        (Ideal.span
          (Set.range fun j : Fin m ↦
            ∑ k : Fin n, MvPolynomial.C (α (Pi.single j 1) k) * MvPolynomial.X k))
        (MvPolynomial.X i)) =
      SymmetricAlgebra.ι B M (π (Pi.single i 1)) := by
  classical
  change (SymmetricAlgebra.map B π)
    ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun B (Fin n))).symm (MvPolynomial.X i)) = _
  rw [SymmetricAlgebra.equivMvPolynomial_symm_X, SymmetricAlgebra.map_apply_ι,
    Pi.basisFun_apply]

@[simp]
theorem symmetricAlgebraPresentationEquiv_ι_pi_single {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M] {m n : ℕ} (α : (Fin m → B) →ₗ[B] (Fin n → B)) (π : (Fin n → B) →ₗ[B] M)
    (hπ : Function.Surjective π) (hexact : Function.Exact α π) (i : Fin n) :
    symmetricAlgebraPresentationEquiv α π hπ hexact
      (SymmetricAlgebra.ι B M (π (Pi.single i 1))) =
      Ideal.Quotient.mk
        (Ideal.span
          (Set.range fun j : Fin m ↦
            ∑ k : Fin n, MvPolynomial.C (α (Pi.single j 1) k) * MvPolynomial.X k))
        (MvPolynomial.X i) := by
  rw [← symmetricAlgebraPresentationEquiv_symm_mk_X α π hπ hexact i,
    AlgEquiv.apply_symm_apply]

end SymmetricAlgebraPresentation

section KaehlerFreeness

variable {A : Type*} [CommRing A] {n : ℕ}

private lemma isScalarTower_of_algebraMap_apply {R S T : Type*} [CommSemiring R]
    [CommSemiring S] [CommSemiring T] [Algebra R S] [Algebra S T] [Algebra R T]
    (h : ∀ r : R, algebraMap S T (algebraMap R S r) = algebraMap R T r) :
    IsScalarTower R S T :=
  ⟨fun x y z ↦ by simp only [Algebra.smul_def, map_mul, mul_assoc, h]⟩

private noncomputable def splitShortExactOfProjective {S K E Q : Type*} [CommRing S]
    [AddCommGroup K] [Module S K] [AddCommGroup E] [Module S E] [AddCommGroup Q] [Module S Q]
    [Module.Projective S Q] (i : K →ₗ[S] E) (π : E →ₗ[S] Q) (hi : Function.Injective i)
    (hπ : Function.Surjective π) (hexact : Function.Exact i π) :
    { r : E →ₗ[S] K // r ∘ₗ i = LinearMap.id } × ((K × Q) ≃ₗ[S] E) := by
  let hlift := Module.projective_lifting_property π LinearMap.id hπ
  let s : Q →ₗ[S] E := hlift.choose
  have hπs : ∀ q : Q, π (s q) = q := fun q ↦ LinearMap.congr_fun hlift.choose_spec q
  have hmem : ∀ e : E, e - s (π e) ∈ LinearMap.range i := fun e ↦
    (hexact _).mp (by rw [map_sub, hπs, sub_self])
  let proj : E →ₗ[S] LinearMap.range i :=
    LinearMap.codRestrict (LinearMap.range i) (LinearMap.id - s ∘ₗ π) hmem
  let r : E →ₗ[S] K := (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ proj
  have hir : ∀ e : E, i (r e) = e - s (π e) := fun e ↦ by
    have heq := (LinearEquiv.ofInjective i hi).apply_symm_apply (proj e)
    exact congrArg Subtype.val heq
  have hri : r ∘ₗ i = LinearMap.id := by
    ext k
    apply hi
    rw [LinearMap.comp_apply, LinearMap.id_apply, hir (i k), hexact.apply_apply_eq_zero k,
      map_zero, sub_zero]
  have hrik : ∀ k : K, r (i k) = k := fun k ↦ LinearMap.congr_fun hri k
  have hrs : ∀ q : Q, r (s q) = 0 := fun q ↦ by
    apply hi
    rw [map_zero, hir (s q), hπs, sub_self]
  let eqv : (K × Q) ≃ₗ[S] E :=
    { __ := i.coprod s
      invFun := r.prod π
      left_inv := fun ⟨k, q⟩ ↦ by
        ext
        · simp [hrik k, hrs q]
        · simp [hexact.apply_apply_eq_zero k, hπs q]
      right_inv := fun e ↦ by simp [hir e] }
  exact (⟨r, hri⟩, eqv)

private noncomputable def kaehlerDifferentialSymmetricAlgebraEquiv {S P : Type*} [CommRing S]
    [AddCommGroup P] [Module S P] :
    Ω[SymmetricAlgebra S P⁄S] ≃ₗ[SymmetricAlgebra S P]
      SymmetricAlgebra S P ⊗[S] P := by
  let R := SymmetricAlgebra S P
  let M := R ⊗[S] P
  let l : P →ₗ[S] TrivSqZeroExt R M :=
    ((TrivSqZeroExt.inlAlgHom S R M).toLinearMap ∘ₗ SymmetricAlgebra.ι S P) +
      ((TrivSqZeroExt.inrHom R M).restrictScalars S ∘ₗ TensorProduct.mk S R P 1)
  let Φ : R →ₐ[S] TrivSqZeroExt R M := SymmetricAlgebra.lift l
  have hfst_comp : (TrivSqZeroExt.fstHom S R M).comp Φ = AlgHom.id S R := by
    apply SymmetricAlgebra.algHom_ext
    ext p
    change (Φ (SymmetricAlgebra.ι S P p)).fst = SymmetricAlgebra.ι S P p
    rw [SymmetricAlgebra.lift_ι_apply]
    simp [l]
  have hfst : ∀ x : R, (Φ x).fst = x := fun x ↦ AlgHom.congr_fun hfst_comp x
  let der : Derivation S R M :=
    Derivation.mk' ((TrivSqZeroExt.sndHom R M).restrictScalars S ∘ₗ Φ.toLinearMap) fun a b ↦ by
      change (Φ (a * b)).snd = a • (Φ b).snd + b • (Φ a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst a, hfst b, op_smul_eq_smul]
  have hder_ι : ∀ p : P, der (SymmetricAlgebra.ι S P p) = (1 : R) ⊗ₜ[S] p := fun p ↦ by
    change (Φ (SymmetricAlgebra.ι S P p)).snd = (1 : R) ⊗ₜ[S] p
    rw [SymmetricAlgebra.lift_ι_apply]
    simp [l]
    rfl
  let toFun : Ω[R⁄S] →ₗ[R] M := der.liftKaehlerDifferential
  let invFun : M →ₗ[R] Ω[R⁄S] :=
    ((KaehlerDifferential.D S R).toLinearMap ∘ₗ SymmetricAlgebra.ι S P).liftBaseChange R
  exact
    { __ := toFun
      invFun := invFun
      left_inv := fun ω ↦ by
        have hid : invFun ∘ₗ toFun = LinearMap.id := by
          refine Derivation.liftKaehlerDifferential_unique _ _ ?_
          ext x
          change invFun (toFun (KaehlerDifferential.D S R x)) = KaehlerDifferential.D S R x
          refine SymmetricAlgebra.induction (R := S) (M := P)
            (fun s ↦ by rw [(KaehlerDifferential.D S R).map_algebraMap, map_zero, map_zero])
            (fun p ↦ by
              dsimp only [toFun, invFun]
              rw [Derivation.liftKaehlerDifferential_comp_D, hder_ι p,
                LinearMap.liftBaseChange_tmul, one_smul]
              rfl)
            (fun a b ha hb ↦ by
              rw [Derivation.leibniz, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
                ha, hb])
            (fun a b ha hb ↦ by rw [map_add, map_add, map_add, ha, hb]) x
        exact LinearMap.congr_fun hid ω
      right_inv := fun m ↦ by
        have hid : toFun ∘ₗ invFun = LinearMap.id := by
          ext p
          simp [toFun, invFun, hder_ι p]
        exact LinearMap.congr_fun hid m }

private lemma formallySmooth_of_retract {S R P : Type*} [CommRing S] [CommRing R] [CommRing P]
    [Algebra S R] [Algebra S P] [Algebra.FormallySmooth S P]
    (i : R →ₐ[S] P) (r : P →ₐ[S] R) (hri : r.comp i = AlgHom.id S R) :
    Algebra.FormallySmooth S R := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ J hJ g ↦ ?_
  obtain ⟨F, hF⟩ :=
    Algebra.FormallySmooth.comp_surjective (R := S) (A := P) (B := B) J hJ (g.comp r)
  refine ⟨F.comp i, ?_⟩
  rw [← AlgHom.comp_assoc, hF, AlgHom.comp_assoc, hri, AlgHom.comp_id]

private noncomputable def localizationAwaySymmetricAlgebraEquiv {B M : Type*} [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] (γ : B) :
    Localization.Away (algebraMap B (SymmetricAlgebra B M) γ) ≃ₐ[A]
      SymmetricAlgebra (Localization.Away γ) (Localization.Away γ ⊗[B] M) := by
  let S := Localization.Away γ
  let R := SymmetricAlgebra B M
  let γR : R := algebraMap B R γ
  let C := Localization.Away γR
  let T := SymmetricAlgebra S (S ⊗[B] M)
  have hstABC : IsScalarTower A B C :=
    isScalarTower_of_algebraMap_apply fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A R C, IsScalarTower.algebraMap_apply B R C,
        ← IsScalarTower.algebraMap_apply A B R]
  let l₁ : M →ₗ[B] T :=
    (SymmetricAlgebra.ι S (S ⊗[B] M)).restrictScalars B ∘ₗ TensorProduct.mk B S M 1
  let rToT : R →ₐ[B] T := SymmetricAlgebra.lift l₁
  have huT : ∀ y : Submonoid.powers γR, IsUnit (rToT y.1) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, show rToT γR = algebraMap S T (algebraMap B S γ) by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply B S T]]
    exact ((IsLocalization.Away.algebraMap_isUnit γ).map (algebraMap S T)).pow k
  let φ : C →ₐ[B] T := IsLocalization.liftAlgHom (M := Submonoid.powers γR) (f := rToT) huT
  have huC : ∀ y : Submonoid.powers γ, IsUnit (Algebra.ofId B C y.1) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, Algebra.ofId_apply, IsScalarTower.algebraMap_apply B R C]
    exact (IsLocalization.Away.algebraMap_isUnit γR).pow k
  let sToC : S →ₐ[B] C :=
    IsLocalization.liftAlgHom (M := Submonoid.powers γ) (f := Algebra.ofId B C) huC
  let algSC : Algebra S C := sToC.toRingHom.toAlgebra
  have hstSC : IsScalarTower B S C :=
    isScalarTower_of_algebraMap_apply fun b ↦ by
      change sToC (algebraMap B S b) = algebraMap B C b
      simp [sToC]
  let mToC : M →ₗ[B] C :=
    (IsScalarTower.toAlgHom B R C).toLinearMap ∘ₗ SymmetricAlgebra.ι B M
  let smToC : S ⊗[B] M →ₗ[S] C := mToC.liftBaseChange S
  let ψ : T →ₐ[B] C := (SymmetricAlgebra.lift smToC).restrictScalars B
  have hψ_alg : ∀ s : S, ψ (algebraMap S T s) = sToC s :=
    fun s ↦ (SymmetricAlgebra.lift smToC).commutes s
  have hψ_ι_tmul : ∀ (s : S) (m : M),
      ψ (SymmetricAlgebra.ι S (S ⊗[B] M) (s ⊗ₜ[B] m)) =
        sToC s * algebraMap R C (SymmetricAlgebra.ι B M m) := by
    intro s m
    change SymmetricAlgebra.lift smToC (SymmetricAlgebra.ι S (S ⊗[B] M) (s ⊗ₜ[B] m)) = _
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.liftBaseChange_tmul]
    rfl
  have hφ_sToC : ∀ s : S, φ (sToC s) = algebraMap S T s := by
    have hext : (φ.comp sToC).toRingHom = algebraMap S T := by
      refine IsLocalization.ringHom_ext (Submonoid.powers γ) ?_
      ext b
      change φ (sToC (algebraMap B S b)) = algebraMap S T (algebraMap B S b)
      rw [← IsScalarTower.algebraMap_apply B S T]
      simp [sToC, φ]
    exact fun s ↦ RingHom.congr_fun hext s
  have hφ_ι : ∀ m : M,
      φ (algebraMap R C (SymmetricAlgebra.ι B M m)) =
        SymmetricAlgebra.ι S (S ⊗[B] M) ((1 : S) ⊗ₜ[B] m) := by
    intro m
    change IsLocalization.lift huT (algebraMap R C (SymmetricAlgebra.ι B M m)) = _
    rw [IsLocalization.lift_eq]
    exact SymmetricAlgebra.lift_ι_apply l₁ m
  let eB : C ≃ₐ[B] T :=
    AlgEquiv.ofAlgHom φ ψ
      (by
        ext t
        change φ (ψ t) = t
        refine SymmetricAlgebra.induction (R := S) (M := S ⊗[B] M)
          (fun s ↦ by rw [hψ_alg, hφ_sToC])
          (fun x ↦ by
            induction x using TensorProduct.inductionOn with
            | tmul s m =>
              rw [hψ_ι_tmul, map_mul, hφ_sToC, hφ_ι, ← Algebra.smul_def, ← LinearMap.map_smul,
                smul_tmul', smul_eq_mul, mul_one]
            | add x y hx hy => rw [LinearMap.map_add, map_add, map_add, hx, hy])
          (fun x y hx hy ↦ by rw [map_mul, map_mul, hx, hy])
          (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]) t)
      (by
        apply AlgHom.toRingHom_injective
        refine IsLocalization.ringHom_ext (Submonoid.powers γR) ?_
        have halg :
            (ψ.comp φ).comp (IsScalarTower.toAlgHom B R C) = IsScalarTower.toAlgHom B R C := by
          apply SymmetricAlgebra.algHom_ext
          ext m
          change ψ (φ (algebraMap R C (SymmetricAlgebra.ι B M m))) =
            algebraMap R C (SymmetricAlgebra.ι B M m)
          rw [hφ_ι, hψ_ι_tmul, map_one, one_mul]
        ext r
        exact AlgHom.congr_fun halg r)
  exact eB.restrictScalars A

private noncomputable def localizationAwayAlgEquivOfAlgEquiv {R₁ R₂ : Type*} [CommRing R₁]
    [CommRing R₂] [Algebra A R₁] [Algebra A R₂] (e : R₁ ≃ₐ[A] R₂) (x₁ : R₁) (x₂ : R₂)
    (hx : e x₁ = x₂) :
    Localization.Away x₁ ≃ₐ[A] Localization.Away x₂ := by
  have hu₁ : ∀ y : Submonoid.powers x₁,
      IsUnit (((IsScalarTower.toAlgHom A R₂ (Localization.Away x₂)).comp e.toAlgHom) y.1) := by
    rintro ⟨_, k, rfl⟩
    simp only [map_pow, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hx,
      IsScalarTower.toAlgHom_apply]
    exact (IsLocalization.Away.algebraMap_isUnit x₂).pow k
  have hu₂ : ∀ y : Submonoid.powers x₂,
      IsUnit (((IsScalarTower.toAlgHom A R₁ (Localization.Away x₁)).comp e.symm.toAlgHom) y.1) := by
    rintro ⟨_, k, rfl⟩
    simp only [map_pow, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hx, e.symm_apply_apply,
      IsScalarTower.toAlgHom_apply]
    exact (IsLocalization.Away.algebraMap_isUnit x₁).pow k
  let f₁₂ : Localization.Away x₁ →ₐ[A] Localization.Away x₂ :=
    IsLocalization.liftAlgHom (M := Submonoid.powers x₁)
      (f := (IsScalarTower.toAlgHom A R₂ (Localization.Away x₂)).comp e.toAlgHom) hu₁
  let f₂₁ : Localization.Away x₂ →ₐ[A] Localization.Away x₁ :=
    IsLocalization.liftAlgHom (M := Submonoid.powers x₂)
      (f := (IsScalarTower.toAlgHom A R₁ (Localization.Away x₁)).comp e.symm.toAlgHom) hu₂
  refine AlgEquiv.ofAlgHom f₁₂ f₂₁ ?_ ?_
  · apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers x₂) ?_
    ext r₂
    change f₁₂ (f₂₁ (algebraMap R₂ (Localization.Away x₂) r₂)) =
      algebraMap R₂ (Localization.Away x₂) r₂
    simp [f₁₂, f₂₁]
  · apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers x₁) ?_
    ext r₁
    change f₂₁ (f₁₂ (algebraMap R₁ (Localization.Away x₁) r₁)) =
      algebraMap R₁ (Localization.Away x₁) r₁
    simp [f₁₂, f₂₁]

private lemma moduleFree_kaehlerDifferential_of_algEquiv {R₁ R₂ : Type*} [CommRing R₁]
    [CommRing R₂] [Algebra A R₁] [Algebra A R₂] (e : R₁ ≃ₐ[A] R₂) [Module.Free R₁ Ω[R₁⁄A]] :
    Module.Free R₂ Ω[R₂⁄A] := by
  let φ : R₁ →+* R₂ := e.toRingHom
  algebraize [φ]
  have hst : IsScalarTower A R₁ R₂ :=
    isScalarTower_of_algebraMap_apply fun a ↦ e.commutes a
  let eR₁ : R₁ ≃ₐ[R₁] R₂ := { __ := e.toRingEquiv, commutes' := fun _ ↦ rfl }
  have het : Algebra.FormallyEtale R₁ R₂ := Algebra.FormallyEtale.of_equiv eR₁
  exact Module.Free.of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A R₁ R₂)

private lemma smooth_and_free_kaehler_symmetricCotangent_model
    {I : Ideal (MvPolynomial (Fin n) A)} {γ : MvPolynomial (Fin n) A ⧸ I}
    (hγ : γ ∈ elkikIdeal I) :
    let B := MvPolynomial (Fin n) A ⧸ I
    let S := Localization.Away γ
    let Pγ := S ⊗[B] (canonicalGenerators I).toExtension.Cotangent
    let Rγ := SymmetricAlgebra S Pγ
    Algebra.FormallySmooth S Rγ ∧
      (∃ f : MvPolynomial (Fin n) S →ₐ[S] Rγ, Function.Surjective f) ∧
      Module.Free Rγ Ω[Rγ⁄A] := by
  let B := MvPolynomial (Fin n) A ⧸ I
  let G := canonicalGenerators I
  let extB := G.toExtension
  let M := extB.Cotangent
  let S := Localization.Away γ
  let Pγ := S ⊗[B] M
  let Rγ := SymmetricAlgebra S Pγ
  have hsmS : Algebra.Smooth A S := smooth_localizationAway_of_mem_elkikIdeal hγ
  have hfsS : Algebra.FormallySmooth A S := hsmS.formallySmooth
  have hflatBS : Module.Flat B S := IsLocalization.flat S (Submonoid.powers γ)
  have hetBS : Algebra.FormallyEtale B S :=
    Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers γ)
  have hsubH1 : Subsingleton (S ⊗[B] extB.H1Cotangent) := by
    let eH1 : (S ⊗[B] extB.H1Cotangent) ≃ₗ[S] Algebra.H1Cotangent A S :=
      (G.equivH1Cotangent.baseChange B S _ _).trans
        (Algebra.tensorH1CotangentOfIsLocalization A S (Submonoid.powers γ))
    exact eH1.toEquiv.subsingleton
  have hexact0 : Function.Exact (extB.h1Cotangentι.baseChange S)
      (extB.cotangentComplex.baseChange S) :=
    Module.Flat.lTensor_exact S extB.exact_hCotangentι_cotangentComplex
  have hinj_cc : Function.Injective (extB.cotangentComplex.baseChange S) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨w, rfl⟩ := (hexact0 x).mp hx
    rw [Subsingleton.elim w 0, map_zero]
  have hexact1 : Function.Exact (extB.cotangentComplex.baseChange S)
      (extB.toKaehler.baseChange S) :=
    Module.Flat.lTensor_exact S extB.exact_cotangentComplex_toKaehler
  have hsurj_tk : Function.Surjective (extB.toKaehler.baseChange S) :=
    LinearMap.lTensor_surjective S extB.toKaehler_surjective
  let eSpace : (S ⊗[B] extB.CotangentSpace) ≃ₗ[S] (Fin n → S) :=
    (G.cotangentSpaceBasis.equivFun.baseChange B S _ _).trans
      (TensorProduct.piScalarRight B S S (Fin n))
  let eKaehlerS : (S ⊗[B] Ω[B⁄A]) ≃ₗ[S] Ω[S⁄A] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B S
  let i₁ : Pγ →ₗ[S] (Fin n → S) := eSpace.toLinearMap ∘ₗ extB.cotangentComplex.baseChange S
  let π₁ : (Fin n → S) →ₗ[S] Ω[S⁄A] :=
    eKaehlerS.toLinearMap ∘ₗ extB.toKaehler.baseChange S ∘ₗ eSpace.symm.toLinearMap
  have hi₁ : Function.Injective i₁ := eSpace.injective.comp hinj_cc
  have hπ₁ : Function.Surjective π₁ :=
    eKaehlerS.surjective.comp (hsurj_tk.comp eSpace.symm.surjective)
  have hexact₁ : Function.Exact i₁ π₁ := by
    intro v
    simp only [i₁, π₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_eq_zero_iff _
      eKaehlerS.injective]
    rw [hexact1 (eSpace.symm v)]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      simpa using congrArg eSpace hx
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      simpa using congrArg eSpace.symm hx
  have hprojΩS : Module.Projective S Ω[S⁄A] :=
    Algebra.FormallySmooth.projective_kaehlerDifferential
  let split₁ := splitShortExactOfProjective i₁ π₁ hi₁ hπ₁ hexact₁
  let r₁ : (Fin n → S) →ₗ[S] Pγ := split₁.1.1
  have hr₁i₁ : r₁ ∘ₗ i₁ = LinearMap.id := split₁.1.2
  let eSplit₁ : (Pγ × Ω[S⁄A]) ≃ₗ[S] (Fin n → S) := split₁.2
  have hprojPγ : Module.Projective S Pγ := Module.Projective.of_split i₁ r₁ hr₁i₁
  let ePolyS : SymmetricAlgebra S (Fin n → S) ≃ₐ[S] MvPolynomial (Fin n) S :=
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun S (Fin n))
  have hfsSymFree : Algebra.FormallySmooth S (SymmetricAlgebra S (Fin n → S)) :=
    Algebra.FormallySmooth.of_equiv ePolyS.symm
  let iAlg : Rγ →ₐ[S] SymmetricAlgebra S (Fin n → S) := SymmetricAlgebra.map S i₁
  let rAlg : SymmetricAlgebra S (Fin n → S) →ₐ[S] Rγ := SymmetricAlgebra.map S r₁
  have hrAlgiAlg : rAlg.comp iAlg = AlgHom.id S Rγ := by
    rw [SymmetricAlgebra.map_comp_map, hr₁i₁, SymmetricAlgebra.map_id]
  have hfsRγ : Algebra.FormallySmooth S Rγ := formallySmooth_of_retract iAlg rAlg hrAlgiAlg
  have hsurjPoly : Function.Surjective (rAlg.comp ePolyS.symm.toAlgHom) :=
    (Function.HasRightInverse.surjective ⟨iAlg, fun x ↦ AlgHom.congr_fun hrAlgiAlg x⟩).comp
      ePolyS.symm.surjective
  let u₂ : Rγ ⊗[S] Ω[S⁄A] →ₗ[Rγ] Ω[Rγ⁄A] := KaehlerDifferential.mapBaseChange A S Rγ
  let v₂ : Ω[Rγ⁄A] →ₗ[Rγ] Ω[Rγ⁄S] := KaehlerDifferential.map A S Rγ Rγ
  have hu₂ : Function.Injective u₂ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange A S Rγ z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  have hv₂ : Function.Surjective v₂ := KaehlerDifferential.map_surjective A S Rγ
  have hexact₂ : Function.Exact u₂ v₂ := KaehlerDifferential.exact_mapBaseChange_map A S Rγ
  let eRel : Ω[Rγ⁄S] ≃ₗ[Rγ] Rγ ⊗[S] Pγ := kaehlerDifferentialSymmetricAlgebraEquiv
  have hprojΩRel : Module.Projective Rγ Ω[Rγ⁄S] := by
    have : Module.Projective Rγ (Rγ ⊗[S] Pγ) := Module.Projective.tensorProduct
    exact Module.Projective.of_equiv eRel.symm
  let eSplit₂ : ((Rγ ⊗[S] Ω[S⁄A]) × Ω[Rγ⁄S]) ≃ₗ[Rγ] Ω[Rγ⁄A] :=
    (splitShortExactOfProjective u₂ v₂ hu₂ hv₂ hexact₂).2
  let eFree : Ω[Rγ⁄A] ≃ₗ[Rγ] (Fin n → Rγ) :=
    eSplit₂.symm.trans <|
      (LinearEquiv.prodCongr (LinearEquiv.refl Rγ _) eRel).trans <|
        (LinearEquiv.prodComm Rγ _ _).trans <|
          (TensorProduct.prodRight S Rγ Rγ Pγ Ω[S⁄A]).symm.trans <|
            (eSplit₁.baseChange S Rγ _ _).trans
              (TensorProduct.piScalarRight S Rγ Rγ (Fin n))
  have hfreeRγ : Module.Free Rγ Ω[Rγ⁄A] := Module.Free.of_equiv eFree.symm
  exact ⟨hfsRγ, ⟨rAlg.comp ePolyS.symm.toAlgHom, hsurjPoly⟩, hfreeRγ⟩

/-- **Freeness of localized Kähler differentials of `S_B(I / I^2)`**: for any ideal `I` of
`A[Y_1, ..., Y_n]` and any `γ ∈ elkikIdeal I`, the Kähler differential module
`Ω[(B_1)_γ⁄A]` of the localized symmetric algebra `(B_1)_γ` (`B_1 = S_B(I / I^2)`) is free over
`(B_1)_γ`. -/
theorem free_kaehlerDifferential_localizationAway_cotangentSymAlg
    {I : Ideal (MvPolynomial (Fin n) A)} {γ : MvPolynomial (Fin n) A ⧸ I}
    (hγ : γ ∈ elkikIdeal I) :
    Module.Free (Localization.Away (cotangentSymAlgIncl I γ))
      Ω[Localization.Away (cotangentSymAlgIncl I γ)⁄A] := by
  obtain ⟨_, _, hfreeRγ⟩ := smooth_and_free_kaehler_symmetricCotangent_model hγ
  let eLoc : Localization.Away (cotangentSymAlgIncl I γ) ≃ₐ[A]
      SymmetricAlgebra (Localization.Away γ)
        (Localization.Away γ ⊗[MvPolynomial (Fin n) A ⧸ I]
          (canonicalGenerators I).toExtension.Cotangent) :=
    localizationAwaySymmetricAlgebraEquiv (A := A)
      (M := (canonicalGenerators I).toExtension.Cotangent) γ
  exact moduleFree_kaehlerDifferential_of_algEquiv eLoc.symm

end KaehlerFreeness

section ElkikInclusionAndPresentation

variable {A : Type*} [CommRing A] {n : ℕ}

/-- **Elkik ideal inclusion for any polynomial presentation of `S_B(I / I^2)`**: over a Noetherian
base ring `A`, for any `A`-algebra isomorphism `e₁ : A[Y_1, ..., Y_{n_1}] / I_1 ≃ₐ[A] S_B(I / I^2)`
with induced inclusion `ι₁ : B → A[Y_1, ..., Y_{n_1}] / I_1`, the extended ideal `H_{B / A} B_1`
is contained in `H_{B_1 / A}`. -/
theorem elkikIdeal_map_le_of_algEquiv_cotangentSymAlg [IsNoetherianRing A]
    {I : Ideal (MvPolynomial (Fin n) A)} {n₁ : ℕ} {I₁ : Ideal (MvPolynomial (Fin n₁) A)}
    (e₁ : (MvPolynomial (Fin n₁) A ⧸ I₁) ≃ₐ[A] cotangentSymAlg I) :
    (elkikIdeal I).map (e₁.symm.toAlgHom.comp (cotangentSymAlgIncl I)).toRingHom ≤
      elkikIdeal I₁ := by
  let B := MvPolynomial (Fin n) A ⧸ I
  let B₁ := MvPolynomial (Fin n₁) A ⧸ I₁
  let ι₁ : B →ₐ[A] B₁ := e₁.symm.toAlgHom.comp (cotangentSymAlgIncl I)
  rw [← elkikIdeal_radical I₁, Ideal.radical_eq_sInf, le_sInf_iff]
  rintro Q ⟨hQ_le, hQ_prime⟩
  rw [Ideal.map_le_iff_le_comap]
  intro γ hγ
  change ι₁ γ ∈ Q
  by_contra hγQ
  let S := Localization.Away γ
  let Pγ := S ⊗[B] (canonicalGenerators I).toExtension.Cotangent
  let Rγ := SymmetricAlgebra S Pγ
  have hsmS : Algebra.Smooth A S := smooth_localizationAway_of_mem_elkikIdeal hγ
  obtain ⟨hfsRγ, ⟨fPoly, hfPoly⟩, _⟩ := smooth_and_free_kaehler_symmetricCotangent_model hγ
  have hnoethB : IsNoetherianRing B := inferInstance
  have hnoethS : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers γ) S hnoethB
  have hftRγ : Algebra.FiniteType S Rγ := Algebra.FiniteType.of_surjective fPoly hfPoly
  have hfpRγ : Algebra.FinitePresentation S Rγ := Algebra.FinitePresentation.of_finiteType.mp hftRγ
  have hsmSRγ : Algebra.Smooth S Rγ := { formallySmooth := hfsRγ, finitePresentation := hfpRγ }
  have hsmARγ : Algebra.Smooth A Rγ := Algebra.Smooth.comp A S Rγ
  have he₁_ι₁ : e₁ (ι₁ γ) = cotangentSymAlgIncl I γ := e₁.apply_symm_apply _
  let eAway : Localization.Away (ι₁ γ) ≃ₐ[A] Rγ :=
    (localizationAwayAlgEquivOfAlgEquiv e₁ (ι₁ γ) (cotangentSymAlgIncl I γ) he₁_ι₁).trans
      (localizationAwaySymmetricAlgebraEquiv (A := A)
        (M := (canonicalGenerators I).toExtension.Cotangent) γ)
  have hsmAway : Algebra.Smooth A (Localization.Away (ι₁ γ)) :=
    Algebra.Smooth.of_equiv eAway.symm
  have hmem : (⟨Q, hQ_prime⟩ : PrimeSpectrum B₁) ∈ (PrimeSpectrum.basicOpen (ι₁ γ) : Set _) := hγQ
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (ι₁ γ)) (ι₁ γ)] at hmem
  rcases hmem with ⟨q, hq⟩
  have hquniv : q ∈ Algebra.smoothLocus A (Localization.Away (ι₁ γ)) := by
    rw [Algebra.smoothLocus_eq_univ]; trivial
  rw [← Algebra.smoothLocus_comap_of_isLocalization (ι₁ γ), Set.mem_preimage, hq] at hquniv
  have hsmAt : Algebra.IsSmoothAt A Q := hquniv
  exact (isSmoothAt_iff_not_elkikIdeal_le_of_isNoetherianRing.mp hsmAt) hQ_le

/-- **Polynomial presentation and retraction reduction for `S_B(I / I^2)`**: over a Noetherian base
ring `A`, for any ideal `I` of `A[Y_1, ..., Y_n]` (`B = A[Y_1, ..., Y_n] / I`), there exist `n₁`,
an ideal `I₁` of `A[Y_1, ..., Y_{n_1}]` (`B_1 = A[Y_1, ..., Y_{n_1}] / I_1`), an `A`-algebra
isomorphism `e₁ : B_1 ≃ₐ[A] S_B(I / I^2)`, and `A`-algebra homomorphisms `ι₁ : B → B_1` and
`w₁ : B_1 → B` compatible with `cotangentSymAlgIncl I` and `cotangentSymAlgRetract I` such that:
1. `w₁.comp ι₁ = AlgHom.id A B`,
2. `H_{B / A} B_1 ⊆ H_{B_1 / A}`, and
3. `Ω[(B_1)_{ι₁(γ)}⁄A]` is free over `(B_1)_{ι₁(γ)}` for every `γ ∈ H_{B / A}`. -/
theorem exists_symmetricCotangent_presentation [IsNoetherianRing A]
    (I : Ideal (MvPolynomial (Fin n) A)) :
    ∃ (n₁ : ℕ) (I₁ : Ideal (MvPolynomial (Fin n₁) A))
      (e₁ : (MvPolynomial (Fin n₁) A ⧸ I₁) ≃ₐ[A] cotangentSymAlg I)
      (ι₁ : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] (MvPolynomial (Fin n₁) A ⧸ I₁))
      (w₁ : (MvPolynomial (Fin n₁) A ⧸ I₁) →ₐ[A] (MvPolynomial (Fin n) A ⧸ I)),
      e₁.toAlgHom.comp ι₁ = cotangentSymAlgIncl I ∧
      (cotangentSymAlgRetract I).comp e₁.toAlgHom = w₁ ∧
      w₁.comp ι₁ = AlgHom.id A (MvPolynomial (Fin n) A ⧸ I) ∧
      (elkikIdeal I).map ι₁.toRingHom ≤ elkikIdeal I₁ ∧
      ∀ γ ∈ elkikIdeal I,
        Module.Free (Localization.Away (ι₁ γ)) Ω[Localization.Away (ι₁ γ)⁄A] := by
  classical
  let B := MvPolynomial (Fin n) A ⧸ I
  let M := (canonicalGenerators I).toExtension.Cotangent
  have hker_fg : (canonicalGenerators I).toExtension.ker.FG := by
    rw [canonicalGenerators_toExtension_ker]
    exact Ideal.fg_of_isNoetherianRing I
  have hM_fin : Module.Finite B M := Algebra.Extension.Cotangent.finite hker_fg
  obtain ⟨m, fspan, hfspan⟩ := Module.Finite.exists_fin' B M
  let val : Fin (n + m) → cotangentSymAlg I :=
    (Sum.elim
      (fun j : Fin n ↦ cotangentSymAlgIncl I (Ideal.Quotient.mk I (MvPolynomial.X j)))
      (fun k : Fin m ↦ SymmetricAlgebra.ι B M (fspan (Pi.single k 1)))) ∘
      finSumFinEquiv.symm
  let Φ : MvPolynomial (Fin (n + m)) A →ₐ[A] cotangentSymAlg I := MvPolynomial.aeval val
  have hΦ_ren : ∀ p : MvPolynomial (Fin n) A,
      Φ (MvPolynomial.rename (finSumFinEquiv ∘ Sum.inl) p) =
        algebraMap B (cotangentSymAlg I) (Ideal.Quotient.mk I p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      dsimp only [Φ]
      rw [MvPolynomial.rename_C, MvPolynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply A B (cotangentSymAlg I) a).symm
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, map_add, map_add]
    | mul_X p₁ j h₁ =>
      rw [map_mul, map_mul, h₁, MvPolynomial.rename_X, map_mul, map_mul]
      congr 1
      change MvPolynomial.aeval val (MvPolynomial.X (finSumFinEquiv (Sum.inl j))) = _
      simp only [MvPolynomial.aeval_X, val, Function.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inl, cotangentSymAlgIncl_apply]
      rfl
  have hΦ_incl : ∀ b : B, algebraMap B (cotangentSymAlg I) b ∈ Φ.range := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨MvPolynomial.rename (finSumFinEquiv ∘ Sum.inl) p, hΦ_ren p⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro x
    change x ∈ Φ.range
    refine SymmetricAlgebra.induction (R := B) (M := M)
      (fun b ↦ hΦ_incl b)
      (fun u ↦ ?_)
      (fun x₁ x₂ h₁ h₂ ↦ Φ.range.mul_mem h₁ h₂)
      (fun x₁ x₂ h₁ h₂ ↦ Φ.range.add_mem h₁ h₂) x
    obtain ⟨v, rfl⟩ := hfspan u
    have hv : v = ∑ k : Fin m, v k • Pi.single k (1 : B) := by
      ext k; simp [Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Subalgebra.sum_mem Φ.range fun k _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, Algebra.smul_def]
    refine Φ.range.mul_mem (hΦ_incl (v k)) ?_
    refine ⟨MvPolynomial.X (finSumFinEquiv (Sum.inr k)), ?_⟩
    change MvPolynomial.aeval val (MvPolynomial.X (finSumFinEquiv (Sum.inr k))) = _
    simp [val]
  let I₁ : Ideal (MvPolynomial (Fin (n + m)) A) := RingHom.ker Φ.toRingHom
  let e₁ : (MvPolynomial (Fin (n + m)) A ⧸ I₁) ≃ₐ[A] cotangentSymAlg I :=
    Ideal.quotientKerAlgEquivOfSurjective hΦ_surj
  let ι₁ : B →ₐ[A] (MvPolynomial (Fin (n + m)) A ⧸ I₁) :=
    e₁.symm.toAlgHom.comp (cotangentSymAlgIncl I)
  let w₁ : (MvPolynomial (Fin (n + m)) A ⧸ I₁) →ₐ[A] B :=
    (cotangentSymAlgRetract I).comp e₁.toAlgHom
  refine ⟨n + m, I₁, e₁, ι₁, w₁, ?_, rfl, ?_, ?_, ?_⟩
  · ext b
    simp [ι₁]
  · ext b
    simp [ι₁, w₁]
  · exact elkikIdeal_map_le_of_algEquiv_cotangentSymAlg e₁
  · intro γ hγ
    have hfreeSym := free_kaehlerDifferential_localizationAway_cotangentSymAlg hγ
    have he₁_ι₁ : e₁ (ι₁ γ) = cotangentSymAlgIncl I γ := e₁.apply_symm_apply _
    let eAway := localizationAwayAlgEquivOfAlgEquiv e₁ (ι₁ γ) (cotangentSymAlgIncl I γ) he₁_ι₁
    exact moduleFree_kaehlerDifferential_of_algEquiv eAway.symm

end ElkikInclusionAndPresentation

end Papers.arxiv_1612_01827
