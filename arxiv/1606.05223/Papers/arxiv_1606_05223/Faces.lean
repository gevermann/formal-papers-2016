module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Birkedal, Aleš Bizjak, Ranald
   Clouston, Hans Bugge Grathwohl, Bas Spitters, Andrea Vezzosi, "Guarded Cubical Type Theory:
   Path Equality for Guarded Recursion", arXiv:1606.05223, https://arxiv.org/abs/1606.05223.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Topos.Sheaf
public import Papers.arxiv_1606_05223.DeMorgan

/-!
# Internal De Morgan Algebras and the Face Lattice in Presheaf Toposes

This module formalizes the face lattice `𝔽 ⊆ Ω` in a presheaf topos `Bᵒᵖ ⥤ Type (max u v)`
equipped with an internal De Morgan algebra `𝕀` satisfying the finitary disjunction property,
following Section 3.1 of Birkedal et al., *Guarded Cubical Type Theory: Path Equality for
Guarded Recursion* (`arXiv:1606.05223`, lines 807–845).

## Main definitions

- `InternalDeMorganAlgebra`: an internal De Morgan algebra object in `Bᵒᵖ ⥤ Type (max u v)`.
- `InternalDeMorganAlgebra.IsDisjunctive`: the internal finitary disjunction property
  `(i ⊔ j = ⊤ → i = ⊤ ∨ j = ⊤) ∧ ⊥ ≠ ⊤` at every stage.
- `InternalDeMorganAlgebra.eqOne`: the classifying map `· = 1 : 𝕀 ⟶ Ω` into the subobject
  classifier `Functor.sieves B` of the presheaf topos.
- `InternalDeMorganAlgebra.faceSubfunctor` / `facePresheaf`: the image subobject
  `𝔽 = { p : Ω | ∃ i : 𝕀, p = (i = 1) }`.
- `InternalDeMorganAlgebra.eqOneToFace`: the corestriction `· = 1 : 𝕀 ⟶ 𝔽`.

## Main results

- `InternalDeMorganAlgebra.eqOne_eq_presheaf_χ`: `eqOne` equals `Presheaf.χ topSection`.
- `InternalDeMorganAlgebra.facePresheafDistribLattice`, `facePresheafBoundedOrder`,
  `faceInclusionHom`, `eqOneToFaceHom`, `eqOneToFace_not_injective_in_general`:
  Lemma (Section 3.1, lines 828–834): `𝔽` is a bounded distributive lattice for operations
  inherited from `Ω`, the corestriction `· = 1 : 𝕀 → 𝔽` is a bounded lattice homomorphism,
  and it is not injective in general.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory

universe u v

/-- An internal De Morgan algebra in the presheaf topos `Bᵒᵖ ⥤ Type (max u v)`: a presheaf
equipped with pointwise De Morgan algebra structures preserved by all restriction maps. -/
structure InternalDeMorganAlgebra (B : Type u) [Category.{v} B] where
  /-- The underlying presheaf `𝕀 : Bᵒᵖ ⥤ Type (max u v)`. -/
  carrier : Bᵒᵖ ⥤ Type (max u v)
  /-- Pointwise De Morgan algebra structure on each fiber `𝕀(X)`. -/
  algebra : ∀ X : Bᵒᵖ, DeMorganAlgebra (carrier.obj X)
  /-- Each restriction map is a De Morgan algebra homomorphism. -/
  mapHom : ∀ {X Y : Bᵒᵖ}, (X ⟶ Y) →
    @DeMorganHom _ _ (algebra X) (algebra Y)
  /-- Compatibility of `mapHom` with `carrier.map`. -/
  map_eq : ∀ {X Y : Bᵒᵖ} (f : X ⟶ Y) (r : carrier.obj X),
    carrier.map f r = (mapHom f) r

namespace InternalDeMorganAlgebra

variable {B : Type u} [Category.{v} B]

/-- Pointwise `DeMorganAlgebra` instance on `I.carrier.obj X`. -/
local instance instDeMorganObj (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

/-- An internal De Morgan algebra satisfies the finitary disjunction property if every fiber
satisfies `(a ⊔ b = ⊤ → a = ⊤ ∨ b = ⊤) ∧ ⊥ ≠ ⊤`. -/
@[expose]
def IsDisjunctive (I : InternalDeMorganAlgebra B) : Prop :=
  ∀ X : Bᵒᵖ, @HasDisjunctionProperty (I.carrier.obj X) (I.algebra X)

theorem map_top (I : InternalDeMorganAlgebra B) {X Y : Bᵒᵖ} (f : X ⟶ Y) :
    I.carrier.map f (⊤ : I.carrier.obj X) = (⊤ : I.carrier.obj Y) := by
  rw [I.map_eq f]
  exact (I.mapHom f).map_top

theorem map_bot (I : InternalDeMorganAlgebra B) {X Y : Bᵒᵖ} (f : X ⟶ Y) :
    I.carrier.map f (⊥ : I.carrier.obj X) = (⊥ : I.carrier.obj Y) := by
  rw [I.map_eq f]
  exact (I.mapHom f).map_bot

theorem map_sup (I : InternalDeMorganAlgebra B) {X Y : Bᵒᵖ} (f : X ⟶ Y)
    (r s : I.carrier.obj X) :
    I.carrier.map f (r ⊔ s) = I.carrier.map f r ⊔ I.carrier.map f s := by
  rw [I.map_eq f, I.map_eq f, I.map_eq f]
  exact (I.mapHom f).map_sup r s

theorem map_inf (I : InternalDeMorganAlgebra B) {X Y : Bᵒᵖ} (f : X ⟶ Y)
    (r s : I.carrier.obj X) :
    I.carrier.map f (r ⊓ s) = I.carrier.map f r ⊓ I.carrier.map f s := by
  rw [I.map_eq f, I.map_eq f, I.map_eq f]
  exact (I.mapHom f).map_inf r s

theorem map_dmRev (I : InternalDeMorganAlgebra B) {X Y : Bᵒᵖ} (f : X ⟶ Y)
    (r : I.carrier.obj X) :
    I.carrier.map f (dmRev r) = dmRev (I.carrier.map f r) := by
  rw [I.map_eq f, I.map_eq f]
  exact (I.mapHom f).map_dmRev r

/-- The global section `1 : 1 ⟶ 𝕀` picking out `⊤` at each stage. -/
@[expose]
def topSection (I : InternalDeMorganAlgebra B) :
    (Functor.const Bᵒᵖ).obj PUnit ⟶ I.carrier where
  app X := TypeCat.ofHom fun _ ↦ (⊤ : I.carrier.obj X)
  naturality _ _ f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ (I.map_top f).symm

/-- The sieve `(r = 1)` on `X.unop` associated to `r : I.carrier.obj X`. -/
@[expose]
def eqOneSieve (I : InternalDeMorganAlgebra B) {X : Bᵒᵖ} (r : I.carrier.obj X) :
    Sieve X.unop where
  arrows Y f := I.carrier.map f.op r = (⊤ : I.carrier.obj (.op Y))
  downward_closed {_ _ f} hf g := by
    change I.carrier.map (g ≫ f).op r = ⊤
    rw [op_comp, Functor.map_comp]
    change I.carrier.map g.op (I.carrier.map f.op r) = ⊤
    rw [hf, I.map_top]

/-- The morphism `· = 1 : 𝕀 ⟶ Ω` into the presheaf subobject classifier `Functor.sieves B`,
sending `r ∈ 𝕀(X)` to the sieve `{ f : Y ⟶ X | 𝕀(f)(r) = ⊤ }`. -/
@[expose]
def eqOne (I : InternalDeMorganAlgebra B) : I.carrier ⟶ Functor.sieves B where
  app X := TypeCat.ofHom (I.eqOneSieve (X := X))
  naturality X Y f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun r ↦
    Sieve.ext fun Z g ↦ by
      change I.carrier.map g.op (I.carrier.map f r) = ⊤ ↔
        I.carrier.map (g ≫ f.unop).op r = ⊤
      have hcomp : (g ≫ f.unop).op = f ≫ g.op := by simp
      rw [hcomp, Functor.map_comp]
      rfl

theorem eqOne_apply (I : InternalDeMorganAlgebra B) {X : Bᵒᵖ} (r : I.carrier.obj X) :
    (I.eqOne.app X r : Sieve X.unop) = I.eqOneSieve r := rfl

theorem eqOne_apply_arrows (I : InternalDeMorganAlgebra B) {X : Bᵒᵖ} (r : I.carrier.obj X)
    {Y : B} (f : Y ⟶ X.unop) :
    (I.eqOneSieve r) f ↔ I.carrier.map f.op r = (⊤ : I.carrier.obj (.op Y)) :=
  Iff.rfl

/-- `eqOne` coincides with the subobject-classifier characteristic map `Presheaf.χ` of the
global section `1 : 1 ⟶ 𝕀`. -/
theorem eqOne_eq_presheaf_χ (I : InternalDeMorganAlgebra B) :
    I.eqOne = Presheaf.χ I.topSection := by
  refine NatTrans.ext (funext fun X ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun r ↦ ?_)
  refine Sieve.ext fun Y f ↦ ?_
  change I.carrier.map f.op r = ⊤ ↔ ∃ _ : PUnit, I.carrier.map f.op r = ⊤
  exact ⟨fun h ↦ ⟨PUnit.unit, h⟩, fun ⟨_, h⟩ ↦ h⟩

theorem eqOneSieve_top (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    I.eqOneSieve (⊤ : I.carrier.obj X) = (⊤ : Sieve X.unop) :=
  Sieve.ext fun _ f ↦ by simp [eqOneSieve, I.map_top f.op]

theorem eqOneSieve_bot (I : InternalDeMorganAlgebra B) (hI : I.IsDisjunctive) (X : Bᵒᵖ) :
    I.eqOneSieve (⊥ : I.carrier.obj X) = (⊥ : Sieve X.unop) :=
  Sieve.ext fun Y f ↦ by
    change I.carrier.map f.op ⊥ = ⊤ ↔ False
    rw [I.map_bot]
    exact iff_false_intro (hI (.op Y)).bot_ne_top

theorem eqOneSieve_inf (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) (r s : I.carrier.obj X) :
    I.eqOneSieve (r ⊓ s) = I.eqOneSieve r ⊓ I.eqOneSieve s :=
  Sieve.ext fun _ f ↦ by
    change I.carrier.map f.op (r ⊓ s) = ⊤ ↔
      I.carrier.map f.op r = ⊤ ∧ I.carrier.map f.op s = ⊤
    rw [I.map_inf, inf_eq_top_iff]

theorem eqOneSieve_sup (I : InternalDeMorganAlgebra B) (hI : I.IsDisjunctive) (X : Bᵒᵖ)
    (r s : I.carrier.obj X) :
    I.eqOneSieve (r ⊔ s) = I.eqOneSieve r ⊔ I.eqOneSieve s :=
  Sieve.ext fun Y f ↦ by
    change I.carrier.map f.op (r ⊔ s) = ⊤ ↔
      I.carrier.map f.op r = ⊤ ∨ I.carrier.map f.op s = ⊤
    rw [I.map_sup]
    constructor
    · exact (hI (.op Y)).sup_eq_top
    · rintro (h | h)
      · rw [h, top_sup_eq]
      · rw [h, sup_top_eq]

theorem eqOneSieve_eq_top_iff (I : InternalDeMorganAlgebra B) {X : Bᵒᵖ} (r : I.carrier.obj X) :
    I.eqOneSieve r = (⊤ : Sieve X.unop) ↔ r = (⊤ : I.carrier.obj X) := by
  constructor
  · intro h
    have h1 : (I.eqOneSieve r) (𝟙 X.unop) := by
      rw [h]
      exact Sieve.top_apply (𝟙 X.unop)
    change I.carrier.map (𝟙 X.unop).op r = ⊤ at h1
    simpa using h1
  · intro h
    rw [h, I.eqOneSieve_top]

/-- The subfunctor `𝔽 ⊆ Ω` of faces: the image of `· = 1 : 𝕀 ⟶ Ω` (Section 3.1, line 823). -/
@[expose]
def faceSubfunctor (I : InternalDeMorganAlgebra B) : Subfunctor (Functor.sieves B) where
  obj X := Set.range (I.eqOneSieve (X := X))
  map {X Y} f := by
    rintro _ ⟨r, rfl⟩
    exact ⟨I.carrier.map f r, NatTrans.naturality_apply I.eqOne f r⟩

/-- The presheaf of faces `𝔽 : Bᵒᵖ ⥤ Type (max u v)`. -/
abbrev facePresheaf (I : InternalDeMorganAlgebra B) : Bᵒᵖ ⥤ Type (max u v) :=
  I.faceSubfunctor.toFunctor

/-- Underlying `Sieve X.unop` of a face `φ : I.facePresheaf.obj X`. -/
@[expose]
def faceSieve (I : InternalDeMorganAlgebra B) {X : Bᵒᵖ} (φ : I.facePresheaf.obj X) :
    Sieve X.unop :=
  φ.1

/-- `Sieve X` is a distributive lattice (inherited from pointwise `Prop` operations). -/
@[expose, instance_reducible]
def sieveDistribLattice (X : B) : DistribLattice (Sieve X) where
  le_sup_inf S T U _ f := by
    change (S f ∨ T f) ∧ (S f ∨ U f) → S f ∨ (T f ∧ U f)
    rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩

/-- Lemma (Section 3.1, line 830): `𝔽(X)` is a distributive lattice for the operations inherited
from `Ω(X) = Sieve X`. -/
@[expose, instance_reducible]
def facePresheafDistribLattice (I : InternalDeMorganAlgebra B) (hI : I.IsDisjunctive)
    (X : Bᵒᵖ) : DistribLattice (I.facePresheaf.obj X) where
  le a b := I.faceSieve a ≤ I.faceSieve b
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm (α := Sieve X.unop) h1 h2)
  sup a b :=
    let s : Sieve X.unop := I.faceSieve a ⊔ I.faceSieve b
    ⟨s, by
      obtain ⟨r, hr⟩ := a.2
      obtain ⟨t, ht⟩ := b.2
      exact ⟨r ⊔ t, by rw [I.eqOneSieve_sup hI, hr, ht]; rfl⟩⟩
  le_sup_left _ _ := le_sup_left (α := Sieve X.unop)
  le_sup_right _ _ := le_sup_right (α := Sieve X.unop)
  sup_le _ _ _ h1 h2 := sup_le (α := Sieve X.unop) h1 h2
  inf a b :=
    let s : Sieve X.unop := I.faceSieve a ⊓ I.faceSieve b
    ⟨s, by
      obtain ⟨r, hr⟩ := a.2
      obtain ⟨t, ht⟩ := b.2
      exact ⟨r ⊓ t, by rw [I.eqOneSieve_inf, hr, ht]; rfl⟩⟩
  inf_le_left _ _ := inf_le_left (α := Sieve X.unop)
  inf_le_right _ _ := inf_le_right (α := Sieve X.unop)
  le_inf _ _ _ h1 h2 := le_inf (α := Sieve X.unop) h1 h2
  le_sup_inf a b c :=
    (sieveDistribLattice X.unop).le_sup_inf (I.faceSieve a) (I.faceSieve b) (I.faceSieve c)

/-- Lemma (Section 3.1, line 830): `𝔽(X)` is a bounded order with `⊥` and `⊤` inherited from
`Ω(X) = Sieve X`. -/
@[expose, instance_reducible]
def facePresheafBoundedOrder (I : InternalDeMorganAlgebra B) (hI : I.IsDisjunctive)
    (X : Bᵒᵖ) :
    let _ := I.facePresheafDistribLattice hI X
    BoundedOrder (I.facePresheaf.obj X) :=
  let _ := I.facePresheafDistribLattice hI X
  { bot := ⟨(⊥ : Sieve X.unop), ⟨⊥, I.eqOneSieve_bot hI X⟩⟩
    bot_le := fun _ ↦ bot_le (α := Sieve X.unop)
    top := ⟨(⊤ : Sieve X.unop), ⟨⊤, I.eqOneSieve_top X⟩⟩
    le_top := fun _ ↦ le_top (α := Sieve X.unop) }

/-- Lemma (Section 3.1, lines 826 & 830): the inclusion `𝔽(X) ↪ Ω(X)` is a bounded lattice
homomorphism (justifying treating `𝔽` as a sublattice of `Ω`). -/
def faceInclusionHom (I : InternalDeMorganAlgebra B) (hI : I.IsDisjunctive) (X : Bᵒᵖ) :
    let _ := I.facePresheafDistribLattice hI X
    let _ := I.facePresheafBoundedOrder hI X
    BoundedLatticeHom (I.facePresheaf.obj X) (Sieve X.unop) :=
  let _ := I.facePresheafDistribLattice hI X
  let _ := I.facePresheafBoundedOrder hI X
  { toFun := I.faceSieve
    map_sup' := fun _ _ ↦ rfl
    map_inf' := fun _ _ ↦ rfl
    map_top' := rfl
    map_bot' := rfl }

/-- Restriction maps of `𝔽` are bounded lattice homomorphisms. -/
def facePresheafMapHom (I : InternalDeMorganAlgebra B) (hI : I.IsDisjunctive)
    {X Y : Bᵒᵖ} (f : X ⟶ Y) :
    let _ := I.facePresheafDistribLattice hI X
    let _ := I.facePresheafDistribLattice hI Y
    let _ := I.facePresheafBoundedOrder hI X
    let _ := I.facePresheafBoundedOrder hI Y
    BoundedLatticeHom (I.facePresheaf.obj X) (I.facePresheaf.obj Y) :=
  let _ := I.facePresheafDistribLattice hI X
  let _ := I.facePresheafDistribLattice hI Y
  let _ := I.facePresheafBoundedOrder hI X
  let _ := I.facePresheafBoundedOrder hI Y
  { toFun := I.facePresheaf.map f
    map_sup' := fun _ _ ↦ Subtype.ext (Sieve.ext fun _ _ ↦ Iff.rfl)
    map_inf' := fun _ _ ↦ Subtype.ext (Sieve.ext fun _ _ ↦ Iff.rfl)
    map_top' := Subtype.ext (Sieve.ext fun _ _ ↦ Iff.rfl)
    map_bot' := Subtype.ext (Sieve.ext fun _ _ ↦ Iff.rfl) }

/-- The corestriction `· = 1 : 𝕀 ⟶ 𝔽` as a morphism of presheaves. -/
@[expose]
def eqOneToFace (I : InternalDeMorganAlgebra B) : I.carrier ⟶ I.facePresheaf where
  app X := TypeCat.ofHom fun r ↦ ⟨I.eqOneSieve r, ⟨r, rfl⟩⟩
  naturality _ _ f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun r ↦
    Subtype.ext (by exact NatTrans.naturality_apply I.eqOne f r)

/-- Lemma (Section 3.1, line 831): the corestriction `· = 1 : 𝕀(X) → 𝔽(X)` is a bounded lattice
homomorphism at every stage `X`. -/
def eqOneToFaceHom (I : InternalDeMorganAlgebra B) (hI : I.IsDisjunctive) (X : Bᵒᵖ) :
    let _ := I.algebra X
    let _ := I.facePresheafDistribLattice hI X
    let _ := I.facePresheafBoundedOrder hI X
    BoundedLatticeHom (I.carrier.obj X) (I.facePresheaf.obj X) :=
  let _ := I.algebra X
  let _ := I.facePresheafDistribLattice hI X
  let _ := I.facePresheafBoundedOrder hI X
  { toFun := I.eqOneToFace.app X
    map_sup' := fun r s ↦ Subtype.ext (I.eqOneSieve_sup hI X r s)
    map_inf' := fun r s ↦ Subtype.ext (I.eqOneSieve_inf X r s)
    map_top' := Subtype.ext (I.eqOneSieve_top X)
    map_bot' := Subtype.ext (I.eqOneSieve_bot hI X) }

/-- The face `(r = 0)` defined as `(1 - r = 1)`. -/
@[expose]
def eqZeroToFace (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) (r : I.carrier.obj X) :
    I.facePresheaf.obj X :=
  I.eqOneToFace.app X (dmRev r)

/-- The fundamental face-lattice relation `(r = 0) ⊓ (r = 1) = 0_𝔽` holds in `𝔽(X)`. -/
theorem eqZero_inf_eqOne (I : InternalDeMorganAlgebra B) (hI : I.IsDisjunctive)
    (X : Bᵒᵖ) (r : I.carrier.obj X) :
    I.faceSieve (I.eqZeroToFace X r) ⊓ I.faceSieve (I.eqOneToFace.app X r) =
      (⊥ : Sieve X.unop) := by
  refine Sieve.ext fun Y f ↦ ?_
  change (I.carrier.map f.op (dmRev r) = ⊤ ∧ I.carrier.map f.op r = ⊤) ↔ False
  simp only [iff_false, not_and]
  intro h0 h1
  rw [I.map_dmRev, h1, dmRev_top] at h0
  exact (hI (.op Y)).bot_ne_top h0

end InternalDeMorganAlgebra

/-! ### The Cubical Interval as an Internal De Morgan Algebra and Non-Injectivity -/

/-- The cubical interval `cubeInterval` packaged as an `InternalDeMorganAlgebra Cube`. -/
@[expose]
def cubeInternalDeMorgan : InternalDeMorganAlgebra Cube where
  carrier := cubeInterval
  algebra I := (inferInstance : DeMorganAlgebra (FreeDeMorgan I.unop.names))
  mapHom f := FreeDeMorgan.subst f.unop.toFun
  map_eq _ _ := rfl

/-- The cubical interval `cubeInterval` satisfies the finitary disjunction property
(Section 3.1, line 885). -/
theorem cubeInternalDeMorgan_isDisjunctive : cubeInternalDeMorgan.IsDisjunctive :=
  fun I ↦ FreeDeMorgan.hasDisjunctionProperty I.unop.names

/-- Lemma (Section 3.1, line 832): the corestriction `· = 1 : 𝕀 → 𝔽` is not injective in general,
witnessed by `cubeInternalDeMorgan` at the 1-cube `Cube.singleton 0` via `i ⊓ (1 - i) ≠ ⊥`
having the same face `(i ⊓ (1 - i) = 1) = ⊥ = (⊥ = 1)`. -/
theorem eqOneToFace_not_injective_in_general :
    ¬ Function.Injective
      (cubeInternalDeMorgan.eqOneToFace.app (.op (Cube.singleton 0))) := by
  intro hinj
  let i0 : (Cube.singleton 0).names := ⟨0, Finset.mem_singleton_self 0⟩
  let r : cubeInternalDeMorgan.carrier.obj (.op (Cube.singleton 0)) :=
    (FreeDeMorgan.gen i0 ⊓ dmRev (FreeDeMorgan.gen i0) : FreeDeMorgan (Cube.singleton 0).names)
  let b : cubeInternalDeMorgan.carrier.obj (.op (Cube.singleton 0)) :=
    (⊥ : FreeDeMorgan (Cube.singleton 0).names)
  have hne : r ≠ b := FreeDeMorgan.gen_inf_dmRev_ne_bot i0
  have heq :
      cubeInternalDeMorgan.eqOneToFace.app (.op (Cube.singleton 0)) r =
      cubeInternalDeMorgan.eqOneToFace.app (.op (Cube.singleton 0)) b := by
    apply Subtype.ext
    refine Sieve.ext fun Y f ↦ ?_
    change FreeDeMorgan.subst f.toFun (FreeDeMorgan.gen i0 ⊓ dmRev (FreeDeMorgan.gen i0)) = ⊤ ↔
      FreeDeMorgan.subst f.toFun ⊥ = ⊤
    rw [(FreeDeMorgan.subst f.toFun).map_inf, (FreeDeMorgan.subst f.toFun).map_dmRev,
      (FreeDeMorgan.subst f.toFun).map_bot, inf_eq_top_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, dmRev_top] at h2
      exact h2
    · intro hbot
      exact absurd hbot (FreeDeMorgan.hasDisjunctionProperty Y.names).bot_ne_top
  exact hne (hinj heq)

end Papers.arxiv_1606_05223
