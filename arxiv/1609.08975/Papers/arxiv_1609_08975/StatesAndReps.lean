module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "From observables and
   states to Hilbert space and back: a 2-categorical adjunction", arXiv:1609.08975 (v2),
   https://arxiv.org/abs/1609.08975, DOI: https://doi.org/10.1007/s10485-018-9522-6. Original
   paper copyright (c) 2016 Arthur J. Parzygnat, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.CategoryTheory.Category.Cat
public import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# States and Representations of Unital $C^*$-Algebras

This module formalizes Section 2 and the Section 4 non-functoriality counterexample of
Arthur J. Parzygnat, *"From observables and states to Hilbert space and back: a 2-categorical
adjunction"* (`arXiv:1609.08975v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1609_08975.UnitalCStarAlgCat`: the category of unital complex $C^*$-algebras
  and unital $*$-algebra homomorphisms, with automatic contractivity and continuity helpers
  `IsCStarIsometry`, `starAlgHomToCLM`, `opNorm_starAlgHomToCLM_le`, and
  `opNorm_starAlgHomToCLM_eq_one`.
* `Papers.arxiv_1609_08975.State`: states on a unital complex $C^*$-algebra `A`, equipped with
  `State.map_star`, `State.map_nonneg`, `State.opNorm_eq_one`, `State.equivStateSpace` (identifying
  states with `TauCeti.stateSpace A`), `State.ofLinearMap` (automatic continuity of positive unital
  linear functionals), and pullback `State.pullback`.
* `Papers.arxiv_1609_08975.statesPresheaf`: the contravariant presheaf of states
  `UnitalCStarAlgCatᵒᵖ ⥤ Type u`.
* `Papers.arxiv_1609_08975.DiscreteLift`, `Papers.arxiv_1609_08975.discreteCatFunctor`,
  `Papers.arxiv_1609_08975.StatesCat`, and `Papers.arxiv_1609_08975.statesPrestack`:
  universe-lifted discrete categories and the states pre-stack `UnitalCStarAlgCatᵒᵖ ⥤ Cat`.
* `Papers.arxiv_1609_08975.RepObj`, `Papers.arxiv_1609_08975.RepHom`,
  `Papers.arxiv_1609_08975.repPullback`, and `Papers.arxiv_1609_08975.repPrestack`: the
  category of Hilbert-space representations and bounded intertwiners, pullback functors, and the
  representation pre-stack `UnitalCStarAlgCatᵒᵖ ⥤ Cat`.
* `Papers.arxiv_1609_08975.StatesWithMor`,
  `Papers.arxiv_1609_08975.exists_statesWithMor_hom_pullback_isEmpty`,
  `Papers.arxiv_1609_08975.not_exists_statesWithMor_pullbackFunctor`, and
  `Papers.arxiv_1609_08975.not_exists_statesWithMorPrestack`: the naive category of states with
  state-preserving $*$-endomorphisms and the universe-polymorphic counterexample along
  `(z₁, z₂) ↦ (z₁, z₁, z₂)` showing that pullback fails to form a contravariant pre-stack.

## Source correspondence

* Section 2:
  - Definitions 2.2–2.4: `UnitalCStarAlgCat`, `IsCStarIsometry`,
    `mem_unitary_iff_isCStarIsometry`, `starAlgHomToCLM`, `opNorm_starAlgHomToCLM_le`,
    `opNorm_starAlgHomToCLM_eq_one`.
  - Definition 2.5: `State`, `State.map_star`, `State.map_nonneg`, `State.opNorm_eq_one`,
    `State.equivStateSpace`, `State.ofLinearMap`.
  - Definition 2.6, Eq. (2.7): `RepObj`, `RepHom`, `RepObj.instCategory`.
  - Proposition 2.10: `State.pullback`, `State.pullback_apply`, `State.pullback_id`,
    `State.pullback_comp`, `statesPresheaf`.
  - Eq. (2.17): `DiscreteLift`, `discreteCatFunctor`, `StatesCat`, `statesPrestack`.
  - Proposition 2.18, Eq. (2.19): `repPullback`, `repPrestack`.
* Section 4:
  - `StatesWithMor`, `statesCounterexampleEmbed`,
    `exists_statesWithMor_hom_pullback_isEmpty`, `not_exists_statesWithMor_pullbackFunctor`,
    `not_exists_statesWithMorPrestack`.
-/

@[expose] public section

namespace Papers.arxiv_1609_08975

open CategoryTheory
open scoped ComplexOrder CStarAlgebra

universe u

/-! ### Unital $C^*$-algebras, elements, and morphisms -/

/-- An element $a$ of a unital $*$-monoid is an isometry if $a^* a = 1$. -/
def IsCStarIsometry {A : Type*} [Monoid A] [Star A] (a : A) : Prop :=
  star a * a = 1

@[simp, grind =]
lemma isCStarIsometry_iff {A : Type*} [Monoid A] [Star A] {a : A} :
    IsCStarIsometry a ↔ star a * a = 1 :=
  Iff.rfl

/-- An isometry in a nontrivial unital $C^*$-algebra has norm `1`. -/
lemma IsCStarIsometry.norm_eq_one {A : Type*} [CStarAlgebra A] [Nontrivial A] {a : A}
    (ha : IsCStarIsometry a) : ‖a‖ = 1 := by
  have hsq : ‖a‖ ^ 2 = 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self, isCStarIsometry_iff.mp ha, CStarRing.norm_one]
  nlinarith [norm_nonneg a]

/-- An element $u$ of a unital $*$-monoid is unitary if and only if both $u$ and $u^*$ are
isometries. -/
lemma mem_unitary_iff_isCStarIsometry {A : Type*} [Monoid A] [StarMul A] {u : A} :
    u ∈ unitary A ↔ IsCStarIsometry u ∧ IsCStarIsometry (star u) := by
  simp [Unitary.mem_iff, isCStarIsometry_iff]

/-- Every unital $*$-algebra homomorphism between unital complex $C^*$-algebras is automatically
continuous and promotes to a continuous linear map. -/
noncomputable def starAlgHomToCLM {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) :
    A →L[ℂ] B where
  toLinearMap := f.toLinearMap
  cont := map_continuous f

@[simp]
lemma starAlgHomToCLM_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (a : A) :
    starAlgHomToCLM f a = f a :=
  rfl

/-- Any unital $*$-algebra homomorphism between unital complex $C^*$-algebras is automatically
contractive, having operator norm at most `1`. -/
theorem opNorm_starAlgHomToCLM_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) :
    ‖starAlgHomToCLM f‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    simpa only [one_mul, starAlgHomToCLM_apply] using NonUnitalStarAlgHom.norm_apply_le f a

/-- Any unital $*$-algebra homomorphism into a nontrivial unital complex $C^*$-algebra has operator
norm equal to `1`. -/
theorem opNorm_starAlgHomToCLM_eq_one {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [Nontrivial B] (f : A →⋆ₐ[ℂ] B) :
    ‖starAlgHomToCLM f‖ = 1 := by
  refine le_antisymm (opNorm_starAlgHomToCLM_le f) ?_
  have hnontriv : Nontrivial A :=
    nontrivial_iff.mpr ⟨0, 1, fun h01 ↦ zero_ne_one (by rw [← map_zero f, h01, map_one f])⟩
  have h1 : ‖(1 : A)‖ = 1 := CStarRing.norm_one
  calc
    (1 : ℝ) = ‖(1 : B)‖ := CStarRing.norm_one.symm
    _ = ‖starAlgHomToCLM f 1‖ := by simp
    _ ≤ ‖starAlgHomToCLM f‖ * ‖(1 : A)‖ := (starAlgHomToCLM f).le_opNorm 1
    _ = ‖starAlgHomToCLM f‖ := by rw [h1, mul_one]

/-- A bundled unital complex $C^*$-algebra, forming the objects of `UnitalCStarAlgCat`. -/
structure UnitalCStarAlgCat : Type (u + 1) where
  /-- Underlying carrier type of the unital complex $C^*$-algebra. -/
  Carrier : Type u
  /-- Unital complex $C^*$-algebra structure on `Carrier`. -/
  [cstarAlgebra : CStarAlgebra Carrier]

/-- Typeclass instance exposing the `CStarAlgebra` structure on `A.Carrier`. -/
instance UnitalCStarAlgCat.instCStarAlgebra (A : UnitalCStarAlgCat.{u}) :
    CStarAlgebra A.Carrier :=
  A.cstarAlgebra

namespace UnitalCStarAlgCat

/-- Package a unital complex $C^*$-algebra `A : Type u` as an object of `UnitalCStarAlgCat`. -/
def of (A : Type u) [CStarAlgebra A] : UnitalCStarAlgCat.{u} :=
  ⟨A⟩

@[simp]
lemma of_Carrier (A : Type u) [CStarAlgebra A] : (of A).Carrier = A :=
  rfl

/-- Morphisms in `UnitalCStarAlgCat` are unital $*$-algebra homomorphisms over `ℂ`. -/
abbrev Hom (A B : UnitalCStarAlgCat.{u}) : Type u :=
  A.Carrier →⋆ₐ[ℂ] B.Carrier

/-- Category instance on `UnitalCStarAlgCat` with unital $*$-algebra homomorphisms. -/
instance instCategory : Category.{u, u + 1} UnitalCStarAlgCat.{u} where
  Hom A B := Hom A B
  id A := StarAlgHom.id ℂ A.Carrier
  comp f g := g.comp f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Concrete category instance on `UnitalCStarAlgCat` realizing morphisms as unital $*$-algebra
homomorphisms. -/
instance instConcreteCategory : ConcreteCategory.{u} UnitalCStarAlgCat.{u}
    (fun A B ↦ A.Carrier →⋆ₐ[ℂ] B.Carrier) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

@[ext]
lemma hom_ext {A B : UnitalCStarAlgCat.{u}} {f g : A ⟶ B}
    (h : ∀ a : A.Carrier, f a = g a) : f = g :=
  ConcreteCategory.hom_ext f g h

lemma id_def (A : UnitalCStarAlgCat.{u}) :
    (𝟙 A : A ⟶ A) = StarAlgHom.id ℂ A.Carrier :=
  rfl

lemma comp_def {A B C : UnitalCStarAlgCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g : A ⟶ C) =
      (ConcreteCategory.hom g).comp (ConcreteCategory.hom f) :=
  rfl

lemma id_apply (A : UnitalCStarAlgCat.{u}) (a : A.Carrier) : (𝟙 A : A ⟶ A) a = a :=
  rfl

lemma comp_apply {A B C : UnitalCStarAlgCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A.Carrier) :
    (f ≫ g) a = g (f a) :=
  rfl

/-- A morphism in `UnitalCStarAlgCat` preserves self-adjointness. -/
lemma map_isSelfAdjoint {A B : UnitalCStarAlgCat.{u}} (f : A ⟶ B) {a : A.Carrier}
    (ha : IsSelfAdjoint a) : IsSelfAdjoint (f a) :=
  ha.map (ConcreteCategory.hom f)

/-- A morphism in `UnitalCStarAlgCat` preserves isometries. -/
lemma map_isCStarIsometry {A B : UnitalCStarAlgCat.{u}} (f : A ⟶ B) {a : A.Carrier}
    (ha : IsCStarIsometry a) : IsCStarIsometry (f a) := by
  let φ : A.Carrier →⋆ₐ[ℂ] B.Carrier := ConcreteCategory.hom f
  change IsCStarIsometry (φ a)
  rw [isCStarIsometry_iff, ← StarHomClass.map_star, ← map_mul,
    isCStarIsometry_iff.mp ha, map_one]

/-- A morphism in `UnitalCStarAlgCat` preserves unitaries. -/
lemma map_mem_unitary {A B : UnitalCStarAlgCat.{u}} (f : A ⟶ B) {u : A.Carrier}
    (hu : u ∈ unitary A.Carrier) : f u ∈ unitary B.Carrier := by
  let φ : A.Carrier →⋆ₐ[ℂ] B.Carrier := ConcreteCategory.hom f
  change φ u ∈ unitary B.Carrier
  exact mem_unitary_iff_isCStarIsometry.mpr
    ⟨map_isCStarIsometry f (mem_unitary_iff_isCStarIsometry.mp hu).1,
      by simpa [StarHomClass.map_star] using
        map_isCStarIsometry f (mem_unitary_iff_isCStarIsometry.mp hu).2⟩

end UnitalCStarAlgCat

/-! ### States and the states presheaf -/

/-- A state on a unital complex $C^*$-algebra `A` is a bounded $\mathbb{C}$-linear functional
$\omega : A \to \mathbb{C}$ satisfying $\omega(1) = 1$ and $\omega(a^* a) \ge 0$ for all
$a \in A$. -/
@[ext]
structure State (A : Type u) [CStarAlgebra A] : Type u where
  /-- Underlying bounded $\mathbb{C}$-linear functional of the state. -/
  toContinuousLinearMap : A →L[ℂ] ℂ
  /-- Normalization on the multiplicative unit: $\omega(1) = 1$. -/
  map_one' : toContinuousLinearMap 1 = 1
  /-- Positivity on elements $a^* a$: $\omega(a^* a) \ge 0$ for all $a \in A$. -/
  map_star_mul_self_nonneg' : ∀ a : A, 0 ≤ toContinuousLinearMap (star a * a)

namespace State

section Basic

variable {A : Type u} [CStarAlgebra A]

/-- Coercion from `State A` to underlying functions `A → ℂ`. -/
instance : FunLike (State.{u} A) A ℂ where
  coe ω := ω.toContinuousLinearMap
  coe_injective ω₁ ω₂ h := by
    cases ω₁
    cases ω₂
    congr
    exact DFunLike.coe_injective h

/-- Continuous $\mathbb{C}$-linear map class instance for `State A`. -/
instance : ContinuousLinearMapClass (State.{u} A) ℂ A ℂ where
  map_add ω := map_add ω.toContinuousLinearMap
  map_smulₛₗ ω := ω.toContinuousLinearMap.map_smul'
  map_continuous ω := ω.toContinuousLinearMap.continuous

lemma ext_apply {ω₁ ω₂ : State.{u} A} (h : ∀ a : A, ω₁ a = ω₂ a) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

@[simp]
lemma coe_toContinuousLinearMap (ω : State.{u} A) :
    (ω.toContinuousLinearMap : A → ℂ) = ω :=
  rfl

@[simp]
lemma map_one (ω : State.{u} A) : ω 1 = 1 :=
  ω.map_one'

@[simp]
lemma map_star_mul_self_nonneg (ω : State.{u} A) (a : A) : 0 ≤ ω (star a * a) :=
  ω.map_star_mul_self_nonneg' a

/-- A state maps nonnegative elements of `A` (with respect to a compatible star order) to
nonnegative elements of `ℂ`. -/
theorem map_nonneg [PartialOrder A] [StarOrderedRing A] (ω : State.{u} A) {a : A}
    (ha : 0 ≤ a) : 0 ≤ ω a := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  exact ω.map_star_mul_self_nonneg b

/-- A state preserves the involution: $\omega(a^*) = \overline{\omega(a)}$. -/
@[simp]
theorem map_star (ω : State.{u} A) (a : A) : ω (star a) = star (ω a) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let pω : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ω.toContinuousLinearMap.toLinearMap
    fun x hx ↦ ω.map_nonneg hx
  exact StarHomClass.map_star pω a

/-- Every state has operator norm equal to `1`. -/
theorem opNorm_eq_one (ω : State.{u} A) : ‖ω.toContinuousLinearMap‖ = 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hmono : Monotone ω.toContinuousLinearMap :=
    (monotone_iff_map_nonneg _).mpr fun a ha ↦ ω.map_nonneg ha
  have h := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hmono
  rw [ω.coe_toContinuousLinearMap, ω.map_one] at h
  exact Complex.ofReal_injective h

/-- Every state is norm-contractive: `‖ω a‖ ≤ ‖a‖` for all `a : A`. -/
theorem norm_apply_le (ω : State.{u} A) (a : A) : ‖ω a‖ ≤ ‖a‖ := by
  simpa [ω.opNorm_eq_one] using ω.toContinuousLinearMap.le_opNorm a

/-- When `A` carries a compatible star order, `State A` is canonically equivalent to
`TauCeti.stateSpace A`. -/
noncomputable def equivStateSpace [PartialOrder A] [StarOrderedRing A] :
    State.{u} A ≃ TauCeti.stateSpace A where
  toFun ω :=
    ⟨StrongDual.toWeakDual ω.toContinuousLinearMap,
      TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ ω.map_nonneg ha, ω.map_one⟩⟩
  invFun φ :=
    { toContinuousLinearMap := WeakDual.toStrongDual φ.1
      map_one' := TauCeti.map_one_of_mem_stateSpace φ.2
      map_star_mul_self_nonneg' := fun a ↦
        TauCeti.map_nonneg_of_mem_stateSpace φ.2 (star_mul_self_nonneg a) }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp]
lemma equivStateSpace_apply [PartialOrder A] [StarOrderedRing A] (ω : State.{u} A) (a : A) :
    (equivStateSpace ω : WeakDual ℂ A) a = ω a :=
  rfl

@[simp]
lemma equivStateSpace_symm_apply [PartialOrder A] [StarOrderedRing A]
    (φ : TauCeti.stateSpace A) (a : A) :
    equivStateSpace.symm φ a = φ.1 a :=
  rfl

/-- Any $\mathbb{C}$-linear functional $f : A \to \mathbb{C}$ satisfying $f(1) = 1$ and
$f(a^* a) \ge 0$ for all $a \in A$ is automatically bounded (with respect to the spectral order on
`A`) and promotes to a `State A`. -/
noncomputable def ofLinearMap (f : A →ₗ[ℂ] ℂ) (hf1 : f 1 = 1)
    (hf_pos : ∀ a : A, 0 ≤ f (star a * a)) : State.{u} A :=
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let pf : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ f fun a ha ↦ by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact hf_pos b
  have hbound : ∃ C : ℝ, ∀ a : A, ‖f a‖ ≤ C * ‖a‖ := by
    obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le pf
    exact ⟨C, hC⟩
  { toContinuousLinearMap := LinearMap.mkContinuousOfExistsBound f hbound
    map_one' := hf1
    map_star_mul_self_nonneg' := hf_pos }

@[simp]
lemma ofLinearMap_apply (f : A →ₗ[ℂ] ℂ) (hf1 : f 1 = 1)
    (hf_pos : ∀ a : A, 0 ≤ f (star a * a)) (a : A) :
    ofLinearMap f hf1 hf_pos a = f a :=
  rfl

end Basic

section Pullback

/-- Pull back a state `ω : State A` along a unital $*$-algebra homomorphism
`f : A' →⋆ₐ[ℂ] A`. -/
noncomputable def pullback {A' : Type*} {A : Type*} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) (ω : State A) : State A' where
  toContinuousLinearMap := ω.toContinuousLinearMap.comp (starAlgHomToCLM f)
  map_one' := by simp
  map_star_mul_self_nonneg' := fun a' ↦ by
    change 0 ≤ ω (f (star a' * a'))
    rw [map_mul, StarHomClass.map_star]
    exact ω.map_star_mul_self_nonneg (f a')

/-- Evaluating a pulled-back state `ω.pullback f` at `a'` equals `ω (f a')`. -/
@[simp]
lemma pullback_apply {A' : Type*} {A : Type*} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) (ω : State A) (a' : A') :
    ω.pullback f a' = ω (f a') :=
  rfl

/-- Pulling back a state along the identity $*$-homomorphism fixes the state. -/
@[simp]
lemma pullback_id {A : Type*} [CStarAlgebra A] (ω : State A) :
    ω.pullback (StarAlgHom.id ℂ A) = ω := by
  ext a
  rfl

/-- Pulling back a state along a composition of $*$-homomorphisms equals iterated pullback. -/
@[simp]
lemma pullback_comp {A : Type*} {A' : Type*} {A'' : Type*}
    [CStarAlgebra A] [CStarAlgebra A'] [CStarAlgebra A'']
    (f : A' →⋆ₐ[ℂ] A) (g : A'' →⋆ₐ[ℂ] A') (ω : State A) :
    ω.pullback (f.comp g) = (ω.pullback f).pullback g := by
  ext a''
  rfl

end Pullback

end State

/-- The contravariant states presheaf sending a unital $C^*$-algebra `A` to `State A` and a
morphism $f : A' \to A$ to pullback $\omega \mapsto \omega \circ f$. -/
noncomputable def statesPresheaf : UnitalCStarAlgCat.{u}ᵒᵖ ⥤ Type u where
  obj A := State.{u} A.unop.Carrier
  map f := ↾(fun ω ↦ ω.pullback f.unop)
  map_id _ := by
    ext ω x
    rfl
  map_comp f g := by
    ext ω x
    rfl

lemma statesPresheaf_obj (A : UnitalCStarAlgCat.{u}ᵒᵖ) :
    statesPresheaf.obj A = State.{u} A.unop.Carrier :=
  rfl

@[simp]
lemma statesPresheaf_map_apply {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B)
    (ω : State.{u} A.unop.Carrier) :
    statesPresheaf.map f ω = ω.pullback f.unop :=
  rfl

/-! ### Discrete lift and the states pre-stack -/

/-- A wrapper promoting a type `X : Type u` to a discrete category in `Type (u + 1)` while keeping
morphism types in `Type u`, so that `Cat.of (DiscreteLift X)` lives in `Cat.{u, u + 1}`. -/
structure DiscreteLift (X : Type u) : Type (u + 1) where
  /-- Underlying universe-lifted element of `X`. -/
  down : ULift.{u + 1} X

namespace DiscreteLift

/-- Wrap an element `x : X` as an object of `DiscreteLift X`. -/
def of {X : Type u} (x : X) : DiscreteLift.{u} X :=
  ⟨ULift.up x⟩

/-- Unwrap an object `x : DiscreteLift X` to `X`. -/
def as {X : Type u} (x : DiscreteLift.{u} X) : X :=
  x.down.down

@[simp]
lemma as_of {X : Type u} (x : X) : (of x).as = x :=
  rfl

@[simp]
lemma of_as {X : Type u} (x : DiscreteLift.{u} X) : of x.as = x :=
  rfl

@[ext]
lemma ext {X : Type u} {x y : DiscreteLift.{u} X} (h : x.as = y.as) : x = y := by
  cases x
  cases y
  congr
  exact ULift.ext h

/-- Discrete category instance on `DiscreteLift X` with morphisms `Discrete.Hom x.as y.as`. -/
instance instCategory (X : Type u) : Category.{u, u + 1} (DiscreteLift.{u} X) where
  Hom x y := Discrete.Hom x.as y.as
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩

/-- Any two morphisms between the same objects of `DiscreteLift X` are equal. -/
instance instSubsingletonHom {X : Type u} (x y : DiscreteLift.{u} X) :
    Subsingleton (x ⟶ y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ congrArg Discrete.Hom.mk rfl⟩

lemma hom_eq {X : Type u} {x y : DiscreteLift.{u} X} {f g : x ⟶ y} : f = g :=
  Subsingleton.elim f g

lemma eq_of_hom {X : Type u} {x y : DiscreteLift.{u} X} (f : x ⟶ y) : x.as = y.as :=
  f.eq

/-- Promote an equality `x.as = y.as` to a morphism in `DiscreteLift X`. -/
def eqToHom {X : Type u} {x y : DiscreteLift.{u} X} (h : x.as = y.as) : x ⟶ y :=
  ⟨h⟩

/-- `DiscreteLift X` is a discrete category. -/
instance instIsDiscrete (X : Type u) : IsDiscrete (DiscreteLift.{u} X) where
  eq_of_hom f := ext (eq_of_hom f)

/-- Promote a function `f : X → Y` to a functor between discrete categories
`DiscreteLift X ⥤ DiscreteLift Y`. -/
def mapFunctor {X Y : Type u} (f : X → Y) : DiscreteLift.{u} X ⥤ DiscreteLift.{u} Y where
  obj x := of (f x.as)
  map {x y} h := ⟨congrArg f h.eq⟩

@[simp]
lemma mapFunctor_obj {X Y : Type u} (f : X → Y) (x : DiscreteLift.{u} X) :
    (mapFunctor f).obj x = of (f x.as) :=
  rfl

end DiscreteLift

/-- The functor sending a type `X : Type u` to the universe-lifted discrete category
`Cat.of (DiscreteLift X)` in `Cat.{u, u + 1}`. -/
def discreteCatFunctor : Type u ⥤ Cat.{u, u + 1} where
  obj X := Cat.of (DiscreteLift.{u} X)
  map f := (DiscreteLift.mapFunctor f).toCatHom
  map_id X := by
    apply Cat.ext
    simp only [Cat.of_α, Functor.toCatHom_toFunctor, Cat.Hom.id_toFunctor]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ DiscreteLift.hom_eq
  map_comp f g := by
    apply Cat.ext
    simp only [Cat.of_α, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor]
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ DiscreteLift.hom_eq

lemma discreteCatFunctor_obj (X : Type u) :
    discreteCatFunctor.obj X = Cat.of (DiscreteLift.{u} X) :=
  rfl

lemma discreteCatFunctor_map {X Y : Type u} (f : X ⟶ Y) :
    discreteCatFunctor.map f = (DiscreteLift.mapFunctor f).toCatHom :=
  rfl

/-- The discrete category of states of a unital complex $C^*$-algebra `A`. -/
abbrev StatesCat (A : Type u) [CStarAlgebra A] : Type (u + 1) :=
  DiscreteLift.{u} (State.{u} A)

/-- The states pre-stack `UnitalCStarAlgCatᵒᵖ ⥤ Cat` assigning to each unital $C^*$-algebra `A`
its discrete category of states `StatesCat A`. -/
noncomputable def statesPrestack : UnitalCStarAlgCat.{u}ᵒᵖ ⥤ Cat.{u, u + 1} :=
  statesPresheaf.{u} ⋙ discreteCatFunctor.{u}

lemma statesPrestack_def :
    statesPrestack.{u} = statesPresheaf.{u} ⋙ discreteCatFunctor.{u} :=
  rfl

lemma statesPrestack_obj (A : UnitalCStarAlgCat.{u}ᵒᵖ) :
    statesPrestack.obj A = Cat.of (StatesCat A.unop.Carrier) :=
  rfl

lemma statesPrestack_map {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B) :
    statesPrestack.map f =
      (DiscreteLift.mapFunctor (fun ω : State.{u} A.unop.Carrier ↦ ω.pullback f.unop)).toCatHom :=
  rfl

@[simp]
lemma statesPrestack_map_obj {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B)
    (ω : StatesCat A.unop.Carrier) :
    (statesPrestack.map f).toFunctor.obj ω = DiscreteLift.of (ω.as.pullback f.unop) :=
  rfl

/-! ### Hilbert-space representations, intertwiners, and the representation pre-stack -/

/-- A Hilbert-space representation of a unital complex $C^*$-algebra `A`: a complex Hilbert space
`Space` together with a unital $*$-algebra homomorphism `rep : A →⋆ₐ[ℂ] (Space →L[ℂ] Space)`. -/
structure RepObj (A : Type u) [CStarAlgebra A] : Type (u + 1) where
  /-- Underlying complex Hilbert space of the representation. -/
  Space : Type u
  /-- Normed additive commutative group structure on `Space`. -/
  [instNormedAddCommGroup : NormedAddCommGroup Space]
  /-- Complex inner product space structure on `Space`. -/
  [instInnerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness of `Space`. -/
  [instCompleteSpace : CompleteSpace Space]
  /-- Unital $*$-representation of `A` by bounded linear operators on `Space`. -/
  rep : A →⋆ₐ[ℂ] (Space →L[ℂ] Space)

/-- Typeclass instance exposing `NormedAddCommGroup` on `r.Space`. -/
instance RepObj.normedAddCommGroup {A : Type u} [CStarAlgebra A] (r : RepObj.{u} A) :
    NormedAddCommGroup r.Space :=
  r.instNormedAddCommGroup

/-- Typeclass instance exposing `InnerProductSpace ℂ` on `r.Space`. -/
instance RepObj.innerProductSpace {A : Type u} [CStarAlgebra A] (r : RepObj.{u} A) :
    InnerProductSpace ℂ r.Space :=
  r.instInnerProductSpace

/-- Typeclass instance exposing `CompleteSpace` on `r.Space`. -/
instance RepObj.completeSpace {A : Type u} [CStarAlgebra A] (r : RepObj.{u} A) :
    CompleteSpace r.Space :=
  r.instCompleteSpace

/-- An intertwiner between two representations `r₁` and `r₂` of `A` is a bounded linear operator
`toContinuousLinearMap : r₁.Space →L[ℂ] r₂.Space` satisfying $L \circ \pi_1(a) = \pi_2(a) \circ L$
for all $a \in A$. -/
@[ext]
structure RepHom {A : Type u} [CStarAlgebra A] (r₁ r₂ : RepObj.{u} A) : Type u where
  /-- Underlying bounded linear operator between representation Hilbert spaces. -/
  toContinuousLinearMap : r₁.Space →L[ℂ] r₂.Space
  /-- Intertwining property $L \circ \pi_1(a) = \pi_2(a) \circ L$ for all $a \in A$. -/
  intertwines' : ∀ a : A,
    toContinuousLinearMap.comp (r₁.rep a) = (r₂.rep a).comp toContinuousLinearMap

namespace RepHom

variable {A : Type u} [CStarAlgebra A] {r₁ r₂ : RepObj.{u} A}

/-- Coercion from an intertwiner `RepHom r₁ r₂` to bounded linear maps `r₁.Space → r₂.Space`. -/
instance : FunLike (RepHom r₁ r₂) r₁.Space r₂.Space where
  coe L := L.toContinuousLinearMap
  coe_injective L₁ L₂ h := by
    cases L₁
    cases L₂
    congr
    exact DFunLike.coe_injective h

/-- Continuous $\mathbb{C}$-linear map class instance for intertwiners `RepHom r₁ r₂`. -/
instance : ContinuousLinearMapClass (RepHom r₁ r₂) ℂ r₁.Space r₂.Space where
  map_add L := map_add L.toContinuousLinearMap
  map_smulₛₗ L := L.toContinuousLinearMap.map_smul'
  map_continuous L := L.toContinuousLinearMap.continuous

lemma ext_apply {L₁ L₂ : RepHom r₁ r₂} (h : ∀ x : r₁.Space, L₁ x = L₂ x) : L₁ = L₂ :=
  DFunLike.ext L₁ L₂ h

@[simp]
lemma coe_toContinuousLinearMap (L : RepHom r₁ r₂) :
    (L.toContinuousLinearMap : r₁.Space → r₂.Space) = L :=
  rfl

/-- Operator-level intertwining identity for `L : RepHom r₁ r₂`. -/
lemma intertwines (L : RepHom r₁ r₂) (a : A) :
    L.toContinuousLinearMap.comp (r₁.rep a) = (r₂.rep a).comp L.toContinuousLinearMap :=
  L.intertwines' a

/-- Pointwise intertwining identity: $L(\pi_1(a)\xi) = \pi_2(a)(L\xi)$. -/
lemma intertwines_apply (L : RepHom r₁ r₂) (a : A) (x : r₁.Space) :
    L (r₁.rep a x) = r₂.rep a (L x) :=
  congr($(L.intertwines' a) x)

end RepHom

namespace RepObj

variable {A : Type u} [CStarAlgebra A]

/-- Category instance on `RepObj A` with bounded intertwiners as morphisms. -/
noncomputable instance instCategory : Category.{u, u + 1} (RepObj.{u} A) where
  Hom r₁ r₂ := RepHom r₁ r₂
  id r :=
    { toContinuousLinearMap := ContinuousLinearMap.id ℂ r.Space
      intertwines' := fun _ ↦ rfl }
  comp L₁ L₂ :=
    { toContinuousLinearMap := L₂.toContinuousLinearMap.comp L₁.toContinuousLinearMap
      intertwines' := fun a ↦ by
        rw [ContinuousLinearMap.comp_assoc, L₁.intertwines',
          ← ContinuousLinearMap.comp_assoc, L₂.intertwines',
          ContinuousLinearMap.comp_assoc] }
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Concrete category instance on `RepObj A` realizing intertwiners as bounded operators. -/
noncomputable instance instConcreteCategory :
    ConcreteCategory.{u} (RepObj.{u} A) (fun r₁ r₂ ↦ RepHom r₁ r₂) where
  hom L := L
  ofHom L := L
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

@[ext]
lemma hom_ext {r₁ r₂ : RepObj.{u} A} {L₁ L₂ : r₁ ⟶ r₂}
    (h : L₁.toContinuousLinearMap = L₂.toContinuousLinearMap) : L₁ = L₂ :=
  RepHom.ext h

lemma id_def (r : RepObj.{u} A) :
    (𝟙 r : r ⟶ r) =
      { toContinuousLinearMap := ContinuousLinearMap.id ℂ r.Space
        intertwines' := fun _ ↦ rfl } :=
  rfl

lemma comp_def {r₁ r₂ r₃ : RepObj.{u} A} (L₁ : r₁ ⟶ r₂) (L₂ : r₂ ⟶ r₃) :
    (L₁ ≫ L₂ : r₁ ⟶ r₃) =
      { toContinuousLinearMap := L₂.toContinuousLinearMap.comp L₁.toContinuousLinearMap
        intertwines' := (L₁ ≫ L₂).intertwines' } :=
  rfl

@[simp]
lemma id_toContinuousLinearMap (r : RepObj.{u} A) :
    (𝟙 r : r ⟶ r).toContinuousLinearMap = ContinuousLinearMap.id ℂ r.Space :=
  rfl

@[simp]
lemma comp_toContinuousLinearMap {r₁ r₂ r₃ : RepObj.{u} A} (L₁ : r₁ ⟶ r₂) (L₂ : r₂ ⟶ r₃) :
    (L₁ ≫ L₂).toContinuousLinearMap =
      L₂.toContinuousLinearMap.comp L₁.toContinuousLinearMap :=
  rfl

lemma id_apply (r : RepObj.{u} A) (x : r.Space) : (𝟙 r : r ⟶ r) x = x :=
  rfl

lemma comp_apply {r₁ r₂ r₃ : RepObj.{u} A} (L₁ : r₁ ⟶ r₂) (L₂ : r₂ ⟶ r₃) (x : r₁.Space) :
    (L₁ ≫ L₂) x = L₂ (L₁ x) :=
  rfl

end RepObj

/-- Pull back representations of `A` along a unital $*$-algebra homomorphism `f : A' →⋆ₐ[ℂ] A`. -/
noncomputable def repPullback {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) :
    RepObj.{u} A ⥤ RepObj.{u} A' where
  obj r :=
    { Space := r.Space
      rep := r.rep.comp f }
  map L :=
    { toContinuousLinearMap := L.toContinuousLinearMap
      intertwines' := fun a' ↦ L.intertwines' (f a') }

@[simp]
lemma repPullback_obj_Space {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) (r : RepObj.{u} A) :
    ((repPullback f).obj r).Space = r.Space :=
  rfl

@[simp]
lemma repPullback_obj_rep {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) (r : RepObj.{u} A) :
    ((repPullback f).obj r).rep = r.rep.comp f :=
  rfl

@[simp]
lemma repPullback_map_toContinuousLinearMap {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
    (f : A' →⋆ₐ[ℂ] A) {r₁ r₂ : RepObj.{u} A} (L : r₁ ⟶ r₂) :
    ((repPullback f).map L).toContinuousLinearMap = L.toContinuousLinearMap :=
  rfl

lemma repPullback_id (A : Type u) [CStarAlgebra A] :
    repPullback (StarAlgHom.id ℂ A) = 𝟭 (RepObj.{u} A) :=
  CategoryTheory.Functor.ext (fun r ↦ by cases r; rfl) fun r₁ r₂ L ↦ by
    cases r₁
    cases r₂
    apply RepObj.hom_ext
    ext x
    rfl

lemma repPullback_comp {A'' A' A : Type u} [CStarAlgebra A''] [CStarAlgebra A'] [CStarAlgebra A]
    (g : A'' →⋆ₐ[ℂ] A') (f : A' →⋆ₐ[ℂ] A) :
    repPullback (f.comp g) = repPullback f ⋙ repPullback g :=
  CategoryTheory.Functor.ext (fun r ↦ by cases r; rfl) fun r₁ r₂ L ↦ by
    cases r₁
    cases r₂
    apply RepObj.hom_ext
    ext x
    rfl

/-- The representation pre-stack `UnitalCStarAlgCatᵒᵖ ⥤ Cat` assigning to each unital
$C^*$-algebra `A` its category of Hilbert-space representations `RepObj A`. -/
noncomputable def repPrestack : UnitalCStarAlgCat.{u}ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj A := Cat.of (RepObj.{u} A.unop.Carrier)
  map f := (repPullback f.unop).toCatHom
  map_id A := by
    apply Cat.ext
    exact repPullback_id A.unop.Carrier
  map_comp f g := by
    apply Cat.ext
    exact repPullback_comp g.unop f.unop

lemma repPrestack_obj (A : UnitalCStarAlgCat.{u}ᵒᵖ) :
    repPrestack.obj A = Cat.of (RepObj.{u} A.unop.Carrier) :=
  rfl

lemma repPrestack_map {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B) :
    repPrestack.map f = (repPullback f.unop).toCatHom :=
  rfl

@[simp]
lemma repPrestack_map_obj {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B)
    (r : RepObj.{u} A.unop.Carrier) :
    (repPrestack.map f).toFunctor.obj r = (repPullback f.unop).obj r :=
  rfl

@[simp]
lemma repPrestack_map_map {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B)
    {r₁ r₂ : RepObj.{u} A.unop.Carrier} (L : r₁ ⟶ r₂) :
    (repPrestack.map f).toFunctor.map L = (repPullback f.unop).map L :=
  rfl

/-! ### Non-functoriality of the naive category of states with morphisms -/

/-- The naive category of states on a unital $C^*$-algebra `A` whose morphisms $\omega \to \mu$
are unital $*$-algebra endomorphisms $\varphi : A \to A$ satisfying $\mu \circ \varphi = \omega$. -/
structure StatesWithMor (A : Type u) [CStarAlgebra A] : Type (u + 1) where
  /-- Underlying universe-lifted state on `A`. -/
  down : ULift.{u + 1} (State.{u} A)

namespace StatesWithMor

/-- Wrap a state `ω : State A` as an object of `StatesWithMor A`. -/
def of {A : Type u} [CStarAlgebra A] (ω : State.{u} A) : StatesWithMor.{u} A :=
  ⟨ULift.up ω⟩

/-- Extract the underlying state `ω.as : State A` from `ω : StatesWithMor A`. -/
def as {A : Type u} [CStarAlgebra A] (ω : StatesWithMor.{u} A) : State.{u} A :=
  ω.down.down

@[simp]
lemma as_of {A : Type u} [CStarAlgebra A] (ω : State.{u} A) : (of ω).as = ω :=
  rfl

@[simp]
lemma of_as {A : Type u} [CStarAlgebra A] (ω : StatesWithMor.{u} A) : of ω.as = ω :=
  rfl

@[ext]
lemma ext {A : Type u} [CStarAlgebra A] {ω μ : StatesWithMor.{u} A} (h : ω.as = μ.as) :
    ω = μ := by
  cases ω
  cases μ
  congr
  exact ULift.ext h

/-- Category instance on `StatesWithMor A` whose morphisms `ω ⟶ μ` are unital $*$-endomorphisms
$\varphi : A \to A$ satisfying $\mu \circ \varphi = \omega$. -/
instance instCategory (A : Type u) [CStarAlgebra A] :
    Category.{u, u + 1} (StatesWithMor.{u} A) where
  Hom ω μ := {φ : A →⋆ₐ[ℂ] A // μ.as.pullback φ = ω.as}
  id ω := ⟨StarAlgHom.id ℂ A, State.pullback_id ω.as⟩
  comp {ω₁ ω₂ ω₃} φ ψ := ⟨ψ.1.comp φ.1, by rw [State.pullback_comp, ψ.2, φ.2]⟩
  id_comp _ := Subtype.ext (StarAlgHom.comp_id _)
  comp_id _ := Subtype.ext (StarAlgHom.id_comp _)
  assoc _ _ _ := Subtype.ext (StarAlgHom.comp_assoc _ _ _)

end StatesWithMor

/-- The unital $*$-algebra embedding `ℂ × ℂ →⋆ₐ[ℂ] ℂ × ℂ × ℂ` given by
`(z₁, z₂) ↦ (z₁, z₁, z₂)`. -/
def statesCounterexampleEmbed : ℂ × ℂ →⋆ₐ[ℂ] ℂ × ℂ × ℂ where
  toFun z := (z.1, z.1, z.2)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
lemma statesCounterexampleEmbed_apply (z : ℂ × ℂ) :
    statesCounterexampleEmbed z = (z.1, z.1, z.2) :=
  rfl

private def statesCounterexampleSwap : ℂ × ℂ × ℂ →⋆ₐ[ℂ] ℂ × ℂ × ℂ where
  toFun x := (x.1, x.2.2, x.2.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private lemma statesCounterexampleSwap_apply (x : ℂ × ℂ × ℂ) :
    statesCounterexampleSwap x = (x.1, x.2.2, x.2.1) :=
  rfl

private noncomputable def statesCounterexampleMu : State (ℂ × ℂ × ℂ) :=
  State.ofLinearMap
    { toFun := fun x ↦ (2⁻¹ : ℂ) * x.1 + (2⁻¹ : ℂ) * x.2.1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun c x ↦ by simp; ring }
    (by norm_num)
    (fun x ↦ by
      have h1 : (0 : ℂ) ≤ star x.1 * x.1 := star_mul_self_nonneg x.1
      have h2 : (0 : ℂ) ≤ star x.2.1 * x.2.1 := star_mul_self_nonneg x.2.1
      have hhalf : (0 : ℂ) ≤ (2⁻¹ : ℂ) := by
        rw [Complex.nonneg_iff]
        norm_num
      simpa [Prod.fst_mul, Prod.fst_star, Prod.snd_mul, Prod.snd_star] using
        add_nonneg (mul_nonneg hhalf h1) (mul_nonneg hhalf h2))

private lemma statesCounterexampleMu_apply (x : ℂ × ℂ × ℂ) :
    statesCounterexampleMu x = (2⁻¹ : ℂ) * x.1 + (2⁻¹ : ℂ) * x.2.1 := by
  rw [statesCounterexampleMu, State.ofLinearMap_apply]
  rfl

private noncomputable def statesCounterexampleOmega : State (ℂ × ℂ × ℂ) :=
  statesCounterexampleMu.pullback statesCounterexampleSwap

private lemma statesCounterexampleMu_pullback_eval (z : ℂ × ℂ) :
    (statesCounterexampleMu.pullback statesCounterexampleEmbed) z = z.1 := by
  rw [State.pullback_apply, statesCounterexampleEmbed_apply, statesCounterexampleMu_apply]
  ring

private lemma statesCounterexampleMu_pullback_mul (a b : ℂ × ℂ) :
    (statesCounterexampleMu.pullback statesCounterexampleEmbed) (a * b) =
      (statesCounterexampleMu.pullback statesCounterexampleEmbed) a *
        (statesCounterexampleMu.pullback statesCounterexampleEmbed) b := by
  rw [statesCounterexampleMu_pullback_eval, statesCounterexampleMu_pullback_eval,
    statesCounterexampleMu_pullback_eval]
  rfl

private lemma statesCounterexampleOmega_pullback_eval (z : ℂ × ℂ) :
    (statesCounterexampleOmega.pullback statesCounterexampleEmbed) z =
      (2⁻¹ : ℂ) * z.1 + (2⁻¹ : ℂ) * z.2 := by
  rw [State.pullback_apply, statesCounterexampleOmega, State.pullback_apply,
    statesCounterexampleEmbed_apply, statesCounterexampleSwap_apply,
    statesCounterexampleMu_apply]

/-- There exist states `ω, μ : State (ℂ × ℂ × ℂ)` and a morphism
`StatesWithMor.of ω ⟶ StatesWithMor.of μ` in `StatesWithMor (ℂ × ℂ × ℂ)` whose pullbacks along
`statesCounterexampleEmbed` admit no morphism in `StatesWithMor (ℂ × ℂ)`. -/
theorem exists_statesWithMor_hom_pullback_isEmpty :
    ∃ (ω μ : State (ℂ × ℂ × ℂ)),
      Nonempty (StatesWithMor.of ω ⟶ StatesWithMor.of μ) ∧
      IsEmpty
        (StatesWithMor.of (ω.pullback statesCounterexampleEmbed) ⟶
          StatesWithMor.of (μ.pullback statesCounterexampleEmbed)) := by
  refine ⟨statesCounterexampleOmega, statesCounterexampleMu,
    ⟨⟨statesCounterexampleSwap, rfl⟩⟩, ⟨fun φ' ↦ ?_⟩⟩
  have h1 : (statesCounterexampleOmega.pullback statesCounterexampleEmbed)
      (((1 : ℂ), (0 : ℂ)) * ((0 : ℂ), (1 : ℂ))) = 0 := by
    rw [Prod.mk_mul_mk, mul_zero, zero_mul, statesCounterexampleOmega_pullback_eval]
    norm_num
  have h2 : (statesCounterexampleOmega.pullback statesCounterexampleEmbed) ((1 : ℂ), (0 : ℂ)) *
      (statesCounterexampleOmega.pullback statesCounterexampleEmbed) ((0 : ℂ), (1 : ℂ)) =
      (4⁻¹ : ℂ) := by
    rw [statesCounterexampleOmega_pullback_eval, statesCounterexampleOmega_pullback_eval]
    norm_num
  have hcompat : ∀ z : ℂ × ℂ,
      (statesCounterexampleMu.pullback statesCounterexampleEmbed) (φ'.1 z) =
        (statesCounterexampleOmega.pullback statesCounterexampleEmbed) z := fun z ↦
    congrArg (fun (s : State (ℂ × ℂ)) ↦ s z) φ'.2
  have hmul : (statesCounterexampleOmega.pullback statesCounterexampleEmbed)
      (((1 : ℂ), (0 : ℂ)) * ((0 : ℂ), (1 : ℂ))) =
      (statesCounterexampleOmega.pullback statesCounterexampleEmbed) ((1 : ℂ), (0 : ℂ)) *
        (statesCounterexampleOmega.pullback statesCounterexampleEmbed) ((0 : ℂ), (1 : ℂ)) := by
    calc
      (statesCounterexampleOmega.pullback statesCounterexampleEmbed)
          (((1 : ℂ), (0 : ℂ)) * ((0 : ℂ), (1 : ℂ)))
        = (statesCounterexampleMu.pullback statesCounterexampleEmbed)
            (φ'.1 (((1 : ℂ), (0 : ℂ)) * ((0 : ℂ), (1 : ℂ)))) := (hcompat _).symm
      _ = (statesCounterexampleMu.pullback statesCounterexampleEmbed)
            (φ'.1 ((1 : ℂ), (0 : ℂ)) * φ'.1 ((0 : ℂ), (1 : ℂ))) := by rw [map_mul]
      _ = (statesCounterexampleMu.pullback statesCounterexampleEmbed) (φ'.1 ((1 : ℂ), (0 : ℂ))) *
            (statesCounterexampleMu.pullback statesCounterexampleEmbed)
              (φ'.1 ((0 : ℂ), (1 : ℂ))) := statesCounterexampleMu_pullback_mul _ _
      _ = (statesCounterexampleOmega.pullback statesCounterexampleEmbed) ((1 : ℂ), (0 : ℂ)) *
            (statesCounterexampleOmega.pullback statesCounterexampleEmbed) ((0 : ℂ), (1 : ℂ)) := by
          rw [hcompat, hcompat]
  rw [h1, h2] at hmul
  norm_num at hmul

/-- There is no functor `StatesWithMor (ℂ × ℂ × ℂ) ⥤ StatesWithMor (ℂ × ℂ)` acting on objects by
pullback along `statesCounterexampleEmbed`. -/
theorem not_exists_statesWithMor_pullbackFunctor :
    ¬ ∃ G : StatesWithMor (ℂ × ℂ × ℂ) ⥤ StatesWithMor (ℂ × ℂ),
      ∀ ω : State (ℂ × ℂ × ℂ),
        (G.obj (StatesWithMor.of ω)).as = ω.pullback statesCounterexampleEmbed := by
  rintro ⟨G, hG⟩
  obtain ⟨ω, μ, ⟨α⟩, hempty⟩ := exists_statesWithMor_hom_pullback_isEmpty
  have hω : StatesWithMor.of (ω.pullback statesCounterexampleEmbed) =
      G.obj (StatesWithMor.of ω) :=
    StatesWithMor.ext (hG ω).symm
  have hμ : G.obj (StatesWithMor.of μ) =
      StatesWithMor.of (μ.pullback statesCounterexampleEmbed) :=
    StatesWithMor.ext (hG μ)
  exact hempty.false (eqToHom hω ≫ G.map α ≫ eqToHom hμ)

private def punitEvalStarAlgHom (X : Type) [CStarAlgebra X] :
    (PUnit.{u + 1} → X) →⋆ₐ[ℂ] X where
  toFun g := g PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private def punitConstStarAlgHom (X : Type) [CStarAlgebra X] :
    X →⋆ₐ[ℂ] (PUnit.{u + 1} → X) where
  toFun x _ := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- There is no contravariant functor `UnitalCStarAlgCat.{u}ᵒᵖ ⥤ Cat.{u, u + 1}` whose object
categories are `StatesWithMor` and whose morphism functors act on objects by `State.pullback`. -/
theorem not_exists_statesWithMorPrestack :
    ¬ ∃ F : UnitalCStarAlgCat.{u}ᵒᵖ ⥤ Cat.{u, u + 1},
      ∃ hobj : ∀ A : UnitalCStarAlgCat.{u}ᵒᵖ,
        F.obj A = Cat.of (StatesWithMor.{u} A.unop.Carrier),
        ∀ {A B : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ B) (ω : State.{u} A.unop.Carrier),
          ((eqToHom (hobj A).symm ≫ F.map f ≫ eqToHom (hobj B)).toFunctor.obj
            (StatesWithMor.of ω)).as = ω.pullback f.unop := by
  rintro ⟨F, hobj, hmap⟩
  obtain ⟨ω₀, μ₀, ⟨α₀⟩, hempty⟩ := exists_statesWithMor_hom_pullback_isEmpty
  let eA := punitEvalStarAlgHom.{u} (ℂ × ℂ × ℂ)
  let cA := punitConstStarAlgHom.{u} (ℂ × ℂ × ℂ)
  let eB := punitEvalStarAlgHom.{u} (ℂ × ℂ)
  let cB := punitConstStarAlgHom.{u} (ℂ × ℂ)
  let f : (PUnit.{u + 1} → ℂ × ℂ) →⋆ₐ[ℂ] (PUnit.{u + 1} → ℂ × ℂ × ℂ) :=
    cA.comp (statesCounterexampleEmbed.comp eB)
  let fHom : UnitalCStarAlgCat.of (PUnit.{u + 1} → ℂ × ℂ) ⟶
      UnitalCStarAlgCat.of (PUnit.{u + 1} → ℂ × ℂ × ℂ) := f
  let G : StatesWithMor.{u} (PUnit.{u + 1} → ℂ × ℂ × ℂ) ⥤
      StatesWithMor.{u} (PUnit.{u + 1} → ℂ × ℂ) :=
    (eqToHom (hobj (Opposite.op (UnitalCStarAlgCat.of (PUnit.{u + 1} → ℂ × ℂ × ℂ)))).symm ≫
      F.map fHom.op ≫
      eqToHom (hobj (Opposite.op (UnitalCStarAlgCat.of (PUnit.{u + 1} → ℂ × ℂ))))).toFunctor
  let ω : State.{u} (PUnit.{u + 1} → ℂ × ℂ × ℂ) := ω₀.pullback eA
  let μ : State.{u} (PUnit.{u + 1} → ℂ × ℂ × ℂ) := μ₀.pullback eA
  let φ₀ : (ℂ × ℂ × ℂ) →⋆ₐ[ℂ] (ℂ × ℂ × ℂ) := α₀.1
  have hα₀ : μ₀.pullback φ₀ = ω₀ := α₀.2
  have hα : μ.pullback (cA.comp (φ₀.comp eA)) = ω := by
    calc
      (μ₀.pullback eA).pullback (cA.comp (φ₀.comp eA))
        = μ₀.pullback (eA.comp (cA.comp (φ₀.comp eA))) := (State.pullback_comp _ _ _).symm
      _ = μ₀.pullback (φ₀.comp eA) := by congr 1
      _ = (μ₀.pullback φ₀).pullback eA := State.pullback_comp _ _ _
      _ = ω₀.pullback eA := by rw [hα₀]
  let α : StatesWithMor.of ω ⟶ StatesWithMor.of μ := ⟨cA.comp (φ₀.comp eA), hα⟩
  let β : StatesWithMor.of (ω.pullback f) ⟶ StatesWithMor.of (μ.pullback f) :=
    eqToHom (StatesWithMor.ext (hmap fHom.op ω).symm) ≫ G.map α ≫
      eqToHom (StatesWithMor.ext (hmap fHom.op μ))
  let φ : (PUnit.{u + 1} → ℂ × ℂ) →⋆ₐ[ℂ] (PUnit.{u + 1} → ℂ × ℂ) := β.1
  have hφ : (μ.pullback f).pullback φ = ω.pullback f := β.2
  have hβ : (μ₀.pullback statesCounterexampleEmbed).pullback (eB.comp (φ.comp cB)) =
      ω₀.pullback statesCounterexampleEmbed := by
    calc
      (μ₀.pullback statesCounterexampleEmbed).pullback (eB.comp (φ.comp cB))
        = μ₀.pullback (statesCounterexampleEmbed.comp (eB.comp (φ.comp cB))) :=
          (State.pullback_comp _ _ _).symm
      _ = μ₀.pullback (((eA.comp f).comp φ).comp cB) := by congr 1
      _ = (((μ₀.pullback eA).pullback f).pullback φ).pullback cB := by
          simp only [State.pullback_comp]
      _ = ((ω₀.pullback eA).pullback f).pullback cB := congrArg (State.pullback cB) hφ
      _ = ω₀.pullback ((eA.comp f).comp cB) := by simp only [State.pullback_comp]
      _ = ω₀.pullback statesCounterexampleEmbed := by congr 1
  exact hempty.false ⟨eB.comp (φ.comp cB), hβ⟩

end Papers.arxiv_1609_08975
