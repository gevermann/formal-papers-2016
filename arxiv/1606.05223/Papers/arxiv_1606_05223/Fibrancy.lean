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

public import Papers.arxiv_1606_05223.PresheafCwF

/-!
# Composition Structures, Fibrant Types, and Kan Filling

This module formalizes the type of compositions `Φ(Γ; A)` (`CompStruct`), fibrant types
`FibTy`, the interpretation of the composition term (Section 3.1, lines 846–882), Kan filling
(`fillVal`), and composition preservation for reindexing, constant/discrete types (including
`Nat`), and `Σ`-types in Birkedal et al., *Guarded Cubical Type Theory: Path Equality for
Guarded Recursion* (`arXiv:1606.05223`).

## Main definitions

- `CtxPath`: semantic paths `γ : y(X) × 𝕀 ⟶ Γ` in context `Γ`.
- `PartialLine`: partial lines `u : Π(i : 𝕀). (A(γ i))^φ` of extent `φ`.
- `CompStruct`: composition structures `Φ(Γ; A)` (Section 3.1, lines 850–856).
- `FibTy`: fibrant types `(A, c_A)` in context `Γ`.
- `compTm`: interpretation of the cubical composition operation (lines 863–882).
- `fillVal`: Kan filling derived from `CompStruct` via De Morgan meets.
- `IsIntervalConnected`: interval connectedness property.

## Main results

- `substCompStruct`, `constCompStruct`, `sigmaCompStruct`: reindexing, constant types (under
  interval connectedness), and `Σ`-types preserve composition structures.
- `fillVal_natural`, `fillVal_bot`, `fillVal_face`, `fillVal_restrict`: naturality, base, face,
  and restriction equations for Kan filling.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory

universe u v w w₁ w₂

section CompDefs

variable {B : Type u} [Category.{v} B]

/-- Local De Morgan instance for fibers of `I.carrier`. -/
local instance instDM (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

/-- A semantic path `γ : y(X) × 𝕀 ⟶ Γ` at stage `X : Bᵒᵖ`. -/
@[ext]
structure CtxPath (I : InternalDeMorganAlgebra B) (Γ : PshCtx.{u, v, w} B) (X : Bᵒᵖ) where
  /-- Evaluation of the path at stage `f : X ⟶ Y` and interval element `r : 𝕀(Y)`. -/
  atI : ∀ {Y : Bᵒᵖ}, (X ⟶ Y) → I.carrier.obj Y → Γ.obj Y
  /-- Naturality in `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (r : I.carrier.obj Y),
    Γ.map g (atI f r) = atI (f ≫ g) (I.carrier.map g r)

namespace CtxPath

variable {I : InternalDeMorganAlgebra B} {Γ Δ : PshCtx.{u, v, w} B} {X Y Z : Bᵒᵖ}

/-- Element of `Γ.Elements` obtained by evaluating `γ` at `(f, r)`. -/
abbrev elem (γ : CtxPath I Γ X) (f : X ⟶ Y) (r : I.carrier.obj Y) : Γ.Elements :=
  elMk Y (γ.atI f r)

/-- Morphism in `Γ.Elements` witnessing naturality of `γ` along `g : Y ⟶ Z`. -/
@[expose]
def homComp (γ : CtxPath I Γ X) (f : X ⟶ Y) (g : Y ⟶ Z) (r : I.carrier.obj Y) :
    γ.elem f r ⟶ γ.elem (f ≫ g) (I.carrier.map g r) :=
  elHom g (γ.natural f g r)

/-- Morphism `γ.elem (𝟙 X) ⊥ ⟶ γ.elem f ⊥` in `Γ.Elements`. -/
@[expose]
def homBot (γ : CtxPath I Γ X) (f : X ⟶ Y) :
    γ.elem (𝟙 X) ⊥ ⟶ γ.elem f ⊥ :=
  elHom f (by
    change Γ.map f (γ.atI (𝟙 X) ⊥) = γ.atI f ⊥
    rw [γ.natural (𝟙 X) f ⊥, Category.id_comp, I.map_bot f])

/-- Morphism `γ.elem (𝟙 X) ⊤ ⟶ γ.elem f ⊤` in `Γ.Elements`. -/
@[expose]
def homTop (γ : CtxPath I Γ X) (f : X ⟶ Y) :
    γ.elem (𝟙 X) ⊤ ⟶ γ.elem f ⊤ :=
  elHom f (by
    change Γ.map f (γ.atI (𝟙 X) ⊤) = γ.atI f ⊤
    rw [γ.natural (𝟙 X) f ⊤, Category.id_comp, I.map_top f])

/-- Restrict a path `γ : CtxPath I Γ X` along `h : X ⟶ Y`. -/
@[expose]
def restrict (γ : CtxPath I Γ X) (h : X ⟶ Y) : CtxPath I Γ Y where
  atI f r := γ.atI (h ≫ f) r
  natural f g r := by
    rw [γ.natural (h ≫ f) g r, Category.assoc]

/-- Morphism `γ.elem (𝟙 X) ⊥ ⟶ (γ.restrict h).elem (𝟙 Y) ⊥`. -/
@[expose]
def homBotRestrict (γ : CtxPath I Γ X) (h : X ⟶ Y) :
    γ.elem (𝟙 X) ⊥ ⟶ (γ.restrict h).elem (𝟙 Y) ⊥ :=
  elHom h (by
    change Γ.map h (γ.atI (𝟙 X) ⊥) = γ.atI (h ≫ 𝟙 Y) ⊥
    rw [γ.natural (𝟙 X) h ⊥, Category.id_comp, Category.comp_id, I.map_bot h])

/-- Morphism `γ.elem (𝟙 X) ⊤ ⟶ (γ.restrict h).elem (𝟙 Y) ⊤`. -/
@[expose]
def homTopRestrict (γ : CtxPath I Γ X) (h : X ⟶ Y) :
    γ.elem (𝟙 X) ⊤ ⟶ (γ.restrict h).elem (𝟙 Y) ⊤ :=
  elHom h (by
    change Γ.map h (γ.atI (𝟙 X) ⊤) = γ.atI (h ≫ 𝟙 Y) ⊤
    rw [γ.natural (𝟙 X) h ⊤, Category.id_comp, Category.comp_id, I.map_top h])

/-- Postcompose a path `γ : CtxPath I Δ X` with a context morphism `σ : Δ ⟶ Γ`. -/
@[expose]
def postcomp (σ : Δ ⟶ Γ) (γ : CtxPath I Δ X) : CtxPath I Γ X where
  atI f r := σ.app _ (γ.atI f r)
  natural f g r := by
    have hnat := NatTrans.naturality_apply σ g (γ.atI f r)
    change Γ.map g (σ.app _ (γ.atI f r)) = σ.app _ (γ.atI (f ≫ g) (I.carrier.map g r))
    rw [← γ.natural f g r]
    exact hnat.symm

/-- Reversed path `r ↦ γ(1 - r)`. -/
@[expose]
def rev (γ : CtxPath I Γ X) : CtxPath I Γ X where
  atI f r := γ.atI f (dmRev r)
  natural f g r := by
    rw [γ.natural f g (dmRev r), I.map_dmRev]

/-- Connection-restricted path `r ↦ γ(k ⊓ r)` at stage `h : X ⟶ Y` for Kan filling. -/
@[expose]
def connInf (γ : CtxPath I Γ X) (h : X ⟶ Y) (k : I.carrier.obj Y) : CtxPath I Γ Y where
  atI f r := γ.atI (h ≫ f) (I.carrier.map f k ⊓ r)
  natural f g r := by
    rw [γ.natural (h ≫ f) g (I.carrier.map f k ⊓ r), Category.assoc, I.map_inf,
      ← map_comp_apply I.carrier]

theorem homComp_hom (γ : CtxPath I Γ X) (f : X ⟶ Y) (g : Y ⟶ Z) (r : I.carrier.obj Y) :
    (γ.homComp f g r).hom = g := rfl

theorem homBot_hom (γ : CtxPath I Γ X) (f : X ⟶ Y) : (γ.homBot f).hom = f := rfl

theorem homTop_hom (γ : CtxPath I Γ X) (f : X ⟶ Y) : (γ.homTop f).hom = f := rfl

theorem restrict_atI (γ : CtxPath I Γ X) (h : X ⟶ Y) {Z : Bᵒᵖ} (f : Y ⟶ Z)
    (r : I.carrier.obj Z) : (γ.restrict h).atI f r = γ.atI (h ≫ f) r := rfl

theorem homBotRestrict_hom (γ : CtxPath I Γ X) (h : X ⟶ Y) :
    (γ.homBotRestrict h).hom = h := rfl

theorem homTopRestrict_hom (γ : CtxPath I Γ X) (h : X ⟶ Y) :
    (γ.homTopRestrict h).hom = h := rfl

theorem postcomp_atI (σ : Δ ⟶ Γ) (γ : CtxPath I Δ X) {Y : Bᵒᵖ} (f : X ⟶ Y)
    (r : I.carrier.obj Y) : (γ.postcomp σ).atI f r = σ.app Y (γ.atI f r) := rfl

end CtxPath

/-- A partial line `u : Π(i : 𝕀). (A(γ i))^φ` of extent `φ` along `γ : CtxPath I Γ X`. -/
@[ext]
structure PartialLine (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, w} B}
    (A : PshTy.{u, v, w, w₁} Γ) {X : Bᵒᵖ} (γ : CtxPath I Γ X)
    (φ : I.facePresheaf.obj X) where
  /-- Value at restriction `f : X ⟶ Y`, interval element `r : 𝕀(Y)`, and proof `f ∈ φ`. -/
  atI : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (r : I.carrier.obj Y), (I.faceSieve φ).arrows f.unop →
    A.obj (γ.elem f r)
  /-- Naturality in `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (r : I.carrier.obj Y)
    (hf : (I.faceSieve φ).arrows f.unop),
    A.map (γ.homComp f g r) (atI f r hf) =
      atI (f ≫ g) (I.carrier.map g r) ((I.faceSieve φ).downward_closed hf g.unop)

namespace PartialLine

variable {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
  {A : PshTy.{u, v, w, w₁} Γ} {X Y : Bᵒᵖ}

/-- Restrict a partial line along `h : X ⟶ Y`. -/
@[expose]
def restrict {γ : CtxPath I Γ X} {φ : I.facePresheaf.obj X}
    (u : PartialLine I A γ φ) (h : X ⟶ Y) :
    PartialLine I A (γ.restrict h) (I.facePresheaf.map h φ) where
  atI f r hf := u.atI (h ≫ f) r hf
  natural f g r hf := by
    have hu := u.natural (h ≫ f) g r hf
    have hstep : ∀ (k₁ k₂ : X ⟶ _) (hk : k₁ = k₂)
        (h₁ : (I.faceSieve φ).arrows k₁.unop) (h₂ : (I.faceSieve φ).arrows k₂.unop)
        (m₁ : γ.elem (h ≫ f) r ⟶ γ.elem k₁ (I.carrier.map g r))
        (m₂ : γ.elem (h ≫ f) r ⟶ γ.elem k₂ (I.carrier.map g r))
        (hm : m₁.hom = m₂.hom),
        A.map m₁ (u.atI (h ≫ f) r hf) = u.atI k₁ (I.carrier.map g r) h₁ →
        A.map m₂ (u.atI (h ≫ f) r hf) = u.atI k₂ (I.carrier.map g r) h₂ := by
      rintro k₁ _ rfl _ _ m₁ m₂ hm hmain
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [← this]; exact hmain
    exact hstep ((h ≫ f) ≫ g) (h ≫ (f ≫ g)) (Category.assoc h f g) _ _ _ _ rfl hu

/-- Pointwise evaluation of a restricted partial line. -/
theorem restrict_atI {γ : CtxPath I Γ X} {φ : I.facePresheaf.obj X}
    (u : PartialLine I A γ φ) (h : X ⟶ Y) {Z : Bᵒᵖ} (f : Y ⟶ Z) (r : I.carrier.obj Z)
    (hf : (I.faceSieve (I.facePresheaf.map h φ)).arrows f.unop) :
    (u.restrict h).atI f r hf = u.atI (h ≫ f) r hf := rfl

/-- Heterogeneous equality of partial lines from pointwise `HEq` of `atI`. -/
theorem heq_of_atI_heq {γ₁ γ₂ : CtxPath I Γ X} (hγ : γ₁ = γ₂)
    {φ₁ φ₂ : I.facePresheaf.obj X} (hφ : φ₁ = φ₂)
    {u₁ : PartialLine I A γ₁ φ₁} {u₂ : PartialLine I A γ₂ φ₂}
    (hat : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (r : I.carrier.obj Y)
      (h₁ : (I.faceSieve φ₁).arrows f.unop) (h₂ : (I.faceSieve φ₂).arrows f.unop),
      HEq (u₁.atI f r h₁) (u₂.atI f r h₂)) :
    HEq u₁ u₂ := by
  subst hγ; subst hφ
  apply heq_of_eq; apply PartialLine.ext
  funext Y f r hf
  exact eq_of_heq (hat f r hf hf)

end PartialLine

/-- A composition structure `c : Φ(Γ; A)` for a type `A` in context `Γ`
(Section 3.1, lines 850–856 of `arXiv:1606.05223`). -/
@[ext]
structure CompStruct (I : InternalDeMorganAlgebra B) (Γ : PshCtx.{u, v, w} B)
    (A : PshTy.{u, v, w, w₁} Γ) where
  /-- The composition operation mapping `(γ, φ, u, a₀)` to `a₁ : A(γ(1))`. -/
  comp : ∀ {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥)),
    (∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf) →
    A.obj (γ.elem (𝟙 X) ⊤)
  /-- Boundary equation: `comp γ φ u a₀ = u(1)` on the face `φ`. -/
  comp_face : ∀ {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
    A.map (γ.homTop f) (comp γ φ u a₀ ha₀) = u.atI f ⊤ hf
  /-- Naturality of composition under base change `h : X ⟶ Y`. -/
  comp_natural : ∀ {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : Bᵒᵖ} (f : X ⟶ Z) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    (h : X ⟶ Y),
    A.map (γ.homTopRestrict h) (comp γ φ u a₀ ha₀) =
      comp (γ.restrict h) (I.facePresheaf.map h φ) (u.restrict h)
        (A.map (γ.homBotRestrict h) a₀) (fun {Z} f hf ↦ by
          have hcomp : γ.homBotRestrict h ≫ (γ.restrict h).homBot f = γ.homBot (h ≫ f) :=
            Functor.Elements.Hom.ext (by simp [CtxPath.homBotRestrict, CtxPath.homBot])
          rw [← map_comp_apply, hcomp]
          exact ha₀ (h ≫ f) hf)

/-- Dependent congruence for `CompStruct.comp`. -/
theorem CompStruct.comp_congr {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A) {X : Bᵒᵖ}
    {γ₁ γ₂ : CtxPath I Γ X} (hγ : γ₁ = γ₂)
    {φ₁ φ₂ : I.facePresheaf.obj X} (hφ : φ₁ = φ₂)
    {u₁ : PartialLine I A γ₁ φ₁} {u₂ : PartialLine I A γ₂ φ₂} (hu : HEq u₁ u₂)
    {a₁ : A.obj (γ₁.elem (𝟙 X) ⊥)} {a₂ : A.obj (γ₂.elem (𝟙 X) ⊥)} (ha : HEq a₁ a₂)
    (ha₁ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ₁).arrows f.unop),
      A.map (γ₁.homBot f) a₁ = u₁.atI f ⊥ hf)
    (ha₂ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ₂).arrows f.unop),
      A.map (γ₂.homBot f) a₂ = u₂.atI f ⊥ hf) :
    HEq (c.comp γ₁ φ₁ u₁ a₁ ha₁) (c.comp γ₂ φ₂ u₂ a₂ ha₂) := by
  subst hγ; subst hφ; subst hu; subst ha; rfl

/-- Dependent congruence for `A.map m (c.comp ...)`. -/
theorem CompStruct.map_comp_congr {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A) {X : Bᵒᵖ} {e : Γ.Elements}
    {γ₁ γ₂ : CtxPath I Γ X} (hγ : γ₁ = γ₂)
    {φ₁ φ₂ : I.facePresheaf.obj X} (hφ : φ₁ = φ₂)
    {u₁ : PartialLine I A γ₁ φ₁} {u₂ : PartialLine I A γ₂ φ₂} (hu : HEq u₁ u₂)
    {a₁ : A.obj (γ₁.elem (𝟙 X) ⊥)} {a₂ : A.obj (γ₂.elem (𝟙 X) ⊥)} (ha : HEq a₁ a₂)
    (ha₁ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ₁).arrows f.unop),
      A.map (γ₁.homBot f) a₁ = u₁.atI f ⊥ hf)
    (ha₂ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ₂).arrows f.unop),
      A.map (γ₂.homBot f) a₂ = u₂.atI f ⊥ hf)
    (m₁ : γ₁.elem (𝟙 X) ⊤ ⟶ e) (m₂ : γ₂.elem (𝟙 X) ⊤ ⟶ e) (hm : m₁.hom = m₂.hom) :
    A.map m₁ (c.comp γ₁ φ₁ u₁ a₁ ha₁) = A.map m₂ (c.comp γ₂ φ₂ u₂ a₂ ha₂) := by
  subst hγ; subst hφ; subst hu; subst ha
  have : m₁ = m₂ := Functor.Elements.Hom.ext hm
  rw [this]

/-- A fibrant type `(A, c_A)` in context `Γ` (Section 3, line 784). -/
@[ext]
structure FibTy (I : InternalDeMorganAlgebra B) (Γ : PshCtx.{u, v, w} B) where
  /-- The underlying presheaf type `A : Γ.Elements ⥤ Type w₁`. -/
  ty : PshTy.{u, v, w, w₁} Γ
  /-- The composition structure `c_A : Φ(Γ; A)`. -/
  comp : CompStruct I Γ ty

/-- Reindexing a composition structure along a context morphism `σ : Δ ⟶ Γ`. -/
@[expose]
def substCompStruct {I : InternalDeMorganAlgebra B} {Δ Γ : PshCtx.{u, v, w} B}
    (σ : Δ ⟶ Γ) {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A) :
    CompStruct I Δ (substTy σ A) where
  comp γ φ u a₀ ha₀ :=
    c.comp (γ.postcomp σ) φ
      { atI := fun f r hf ↦ u.atI f r hf
        natural := fun f g r hf ↦ u.natural f g r hf }
      a₀ (fun f hf ↦ ha₀ f hf)
  comp_face {_X} γ φ u a₀ ha₀ {_Y} f hf :=
    c.comp_face (γ.postcomp σ) φ
      { atI := fun f' r hf' ↦ u.atI f' r hf'
        natural := fun f' g' r hf' ↦ u.natural f' g' r hf' }
      a₀ (fun f' hf' ↦ ha₀ f' hf') f hf
  comp_natural γ φ u a₀ ha₀ h :=
    c.comp_natural (γ.postcomp σ) φ
      { atI := fun f' r hf' ↦ u.atI f' r hf'
        natural := fun f' g' r hf' ↦ u.natural f' g' r hf' }
      a₀ (fun f' hf' ↦ ha₀ f' hf') h

/-- Reindexing a fibrant type along a context morphism `σ : Δ ⟶ Γ`. -/
@[expose]
def substFibTy {I : InternalDeMorganAlgebra B} {Δ Γ : PshCtx.{u, v, w} B}
    (σ : Δ ⟶ Γ) (A : FibTy.{u, v, w, w₁} I Γ) : FibTy.{u, v, w, w₁} I Δ :=
  ⟨substTy σ A.ty, substCompStruct σ A.comp⟩

theorem substCompStruct_comp {I : InternalDeMorganAlgebra B} {Δ Γ : PshCtx.{u, v, w} B}
    (σ : Δ ⟶ Γ) {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A)
    {X : Bᵒᵖ} (γ : CtxPath I Δ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (substTy σ A) γ φ) (a₀ : (substTy σ A).obj (γ.elem (𝟙 X) ⊥)) (ha₀) :
    (substCompStruct σ c).comp γ φ u a₀ ha₀ =
      c.comp (γ.postcomp σ) φ ⟨fun f r hf ↦ u.atI f r hf, fun f g r hf ↦ u.natural f g r hf⟩
        a₀ (fun f hf ↦ ha₀ f hf) := rfl

theorem substFibTy_comp_eq {I : InternalDeMorganAlgebra B} {Δ Γ : PshCtx.{u, v, w} B}
    (σ : Δ ⟶ Γ) (A : FibTy.{u, v, w, w₁} I Γ) :
    (substFibTy σ A).comp = substCompStruct σ A.comp := rfl

private theorem compStruct_heq_of_ty_eq {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A₁ A₂ : PshTy.{u, v, w, w₁} Γ} (hA : A₁ = A₂)
    {c₁ : CompStruct I Γ A₁} {c₂ : CompStruct I Γ A₂}
    (hcomp : ∀ {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
      (u₁ : PartialLine I A₁ γ φ) (u₂ : PartialLine I A₂ γ φ)
      (a₁ : A₁.obj (γ.elem (𝟙 X) ⊥)) (a₂ : A₂.obj (γ.elem (𝟙 X) ⊥))
      (ha₁ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
        A₁.map (γ.homBot f) a₁ = u₁.atI f ⊥ hf)
      (ha₂ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
        A₂.map (γ.homBot f) a₂ = u₂.atI f ⊥ hf),
      HEq u₁ u₂ → HEq a₁ a₂ → HEq (c₁.comp γ φ u₁ a₁ ha₁) (c₂.comp γ φ u₂ a₂ ha₂)) :
    HEq c₁ c₂ := by
  subst hA
  apply heq_of_eq; apply CompStruct.ext
  funext X γ φ u a₀ ha₀
  exact eq_of_heq (hcomp γ φ u u a₀ a₀ ha₀ ha₀ HEq.rfl HEq.rfl)

@[simp]
theorem substFibTy_id {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (A : FibTy.{u, v, w, w₁} I Γ) :
    substFibTy (𝟙 Γ) A = A := by
  cases A with | mk ty comp =>
  refine FibTy.ext (substTy_id ty) ?_
  refine compStruct_heq_of_ty_eq (substTy_id ty)
    fun γ φ u₁ u₂ a₁ a₂ ha₁ ha₂ hu ha ↦ ?_
  have hγ : γ.postcomp (𝟙 Γ) = γ := by
    apply CtxPath.ext; funext Y f r; rfl
  dsimp only [substFibTy, substCompStruct]
  refine comp.comp_congr hγ rfl ?_ ha _ _
  refine PartialLine.heq_of_atI_heq hγ rfl fun f r h₁ h₂ ↦ ?_
  have hA : substTy (𝟙 Γ) ty = ty := substTy_id ty
  have hu' : ∀ {F₁ F₂ : PshTy Γ} (hF : F₁ = F₂)
      (v₁ : PartialLine I F₁ γ φ) (v₂ : PartialLine I F₂ γ φ),
      HEq v₁ v₂ → HEq (v₁.atI f r h₁) (v₂.atI f r h₂) := by
    rintro F₁ _ rfl v₁ _ rfl; rfl
  exact hu' hA u₁ u₂ hu

@[simp]
theorem substFibTy_comp {I : InternalDeMorganAlgebra B} {Θ Δ Γ : PshCtx.{u, v, w} B}
    (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (A : FibTy.{u, v, w, w₁} I Γ) :
    substFibTy (τ ≫ σ) A = substFibTy τ (substFibTy σ A) := by
  cases A with | mk ty comp =>
  refine FibTy.ext (substTy_comp τ σ ty) ?_
  refine compStruct_heq_of_ty_eq (substTy_comp τ σ ty)
    fun γ φ u₁ u₂ a₁ a₂ ha₁ ha₂ hu ha ↦ ?_
  have hγ : γ.postcomp (τ ≫ σ) = (γ.postcomp τ).postcomp σ := by
    apply CtxPath.ext; funext Y f r; rfl
  dsimp only [substFibTy, substCompStruct]
  refine comp.comp_congr hγ rfl ?_ ha _ _
  refine PartialLine.heq_of_atI_heq hγ rfl fun f r h₁ h₂ ↦ ?_
  have hA : substTy (τ ≫ σ) ty = substTy τ (substTy σ ty) := substTy_comp τ σ ty
  have hu' : ∀ {F₁ F₂ : PshTy Θ} (hF : F₁ = F₂)
      (v₁ : PartialLine I F₁ γ φ) (v₂ : PartialLine I F₂ γ φ),
      HEq v₁ v₂ → HEq (v₁.atI f r h₁) (v₂.atI f r h₂) := by
    rintro F₁ _ rfl v₁ _ rfl; rfl
  exact hu' hA u₁ u₂ hu

/-! ### Interpretation of the Composition Term (Section 3.1, Lines 863–882) -/

/-- Endpoint substitution `⟨id, 0⟩ : Γ ⟶ (Γ ▷ 𝕀)`. -/
@[expose]
def substZero (I : InternalDeMorganAlgebra B) (Γ : PshCtx.{u, v, max u v w} B) :
    Γ ⟶ extCtx Γ (intervalTy I Γ) :=
  extSubst (𝟙 Γ)
    { eval := fun e ↦ (⊥ : I.carrier.obj e.obj)
      naturality := fun f ↦ I.map_bot f.hom }

/-- Endpoint substitution `⟨id, 1⟩ : Γ ⟶ (Γ ▷ 𝕀)`. -/
@[expose]
def substOne (I : InternalDeMorganAlgebra B) (Γ : PshCtx.{u, v, max u v w} B) :
    Γ ⟶ extCtx Γ (intervalTy I Γ) :=
  extSubst (𝟙 Γ)
    { eval := fun e ↦ (⊤ : I.carrier.obj e.obj)
      naturality := fun f ↦ I.map_top f.hom }

theorem substZero_mapElements_hom (I : InternalDeMorganAlgebra B)
    (Γ : PshCtx.{u, v, max u v w} B) {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) :
    ((substZero I Γ).mapElements.map f).hom = f.hom := rfl

theorem substOne_mapElements_hom (I : InternalDeMorganAlgebra B)
    (Γ : PshCtx.{u, v, max u v w} B) {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) :
    ((substOne I Γ).mapElements.map f).hom = f.hom := rfl

/-- Semantic path `r ↦ (e|_f, r)` in `Γ ▷ 𝕀` associated to `e : Γ.Elements`. -/
@[expose]
def intervalCtxPath (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, max u v w} B}
    (e : Γ.Elements) : CtxPath I (extCtx Γ (intervalTy I Γ)) e.obj where
  atI f r := extPair (intervalTy I Γ) (Γ.map f e.val) r
  natural f g r := by
    change extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (I.carrier.map g r) =
      extPair (intervalTy I Γ) (Γ.map (f ≫ g) e.val) (I.carrier.map g r)
    rw [map_comp_apply]

private def compTmLine {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (A : PshTy.{u, v, max u v w, w₁} (extCtx Γ (intervalTy I Γ)))
    (φ : PshTm Γ (faceTy I Γ))
    (u : PshTm (extCtx Γ (intervalTy I Γ))
      (partialTy (substTm (projCtx Γ (intervalTy I Γ)) φ) A))
    (e : Γ.Elements) : PartialLine I A (intervalCtxPath I e) (φ.eval e) where
  atI {Y} f r hf :=
    let eY : (extCtx Γ (intervalTy I Γ)).Elements := extEl Y (Γ.map f e.val) r
    have hfY : (I.faceSieve ((substTm (projCtx Γ (intervalTy I Γ)) φ).eval eY)).arrows
        (𝟙 Y.unop) := by
      have hnat : (I.faceSieve (φ.eval e)).pullback f.unop =
          I.faceSieve (φ.eval (elemRestrict e f)) :=
        congrArg Subtype.val (φ.naturality (homRestrict e f))
      change (I.faceSieve (φ.eval (elemRestrict e f))).arrows (𝟙 Y.unop)
      rw [← hnat]
      simpa using hf
    A.map (elHom (𝟙 Y) (by
      rw [map_id_apply]
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (I.carrier.map (𝟙 Y) r) =
        extPair (intervalTy I Γ) (Γ.map f e.val) r
      rw [map_id_apply, map_id_apply])) ((u.eval eY).val (𝟙 Y) hfY)
  natural {Y Z} f g r hf := by
    let eY : (extCtx Γ (intervalTy I Γ)).Elements := extEl Y (Γ.map f e.val) r
    let eZ : (extCtx Γ (intervalTy I Γ)).Elements :=
      extEl Z (Γ.map (f ≫ g) e.val) (I.carrier.map g r)
    have hfY : (I.faceSieve ((substTm (projCtx Γ (intervalTy I Γ)) φ).eval eY)).arrows
        (𝟙 Y.unop) := by
      have hnat : (I.faceSieve (φ.eval e)).pullback f.unop =
          I.faceSieve (φ.eval (elemRestrict e f)) :=
        congrArg Subtype.val (φ.naturality (homRestrict e f))
      change (I.faceSieve (φ.eval (elemRestrict e f))).arrows (𝟙 Y.unop)
      rw [← hnat]; simpa using hf
    have hfZ : (I.faceSieve ((substTm (projCtx Γ (intervalTy I Γ)) φ).eval eZ)).arrows
        (𝟙 Z.unop) := by
      have hnat : (I.faceSieve (φ.eval e)).pullback (f ≫ g).unop =
          I.faceSieve (φ.eval (elemRestrict e (f ≫ g))) :=
        congrArg Subtype.val (φ.naturality (homRestrict e (f ≫ g)))
      change (I.faceSieve (φ.eval (elemRestrict e (f ≫ g)))).arrows (𝟙 Z.unop)
      rw [← hnat]
      simpa using (I.faceSieve (φ.eval e)).downward_closed hf g.unop
    let hstep : eY ⟶ eZ := (intervalCtxPath I e).homComp f g r
    have hfZ' : (I.faceSieve ((substTm (projCtx Γ (intervalTy I Γ)) φ).eval eY)).arrows
        (hstep.hom ≫ 𝟙 Z).unop := by
      have hnat : (I.faceSieve (φ.eval (elemRestrict e f))).pullback g.unop =
          I.faceSieve (φ.eval (elemRestrict e (f ≫ g))) :=
        congrArg Subtype.val (φ.naturality (homRestrictComp e f g))
      have hfZ0 : (I.faceSieve (φ.eval (elemRestrict e (f ≫ g)))).arrows (𝟙 Z.unop) := hfZ
      rw [← hnat] at hfZ0
      change (I.faceSieve (φ.eval (elemRestrict e f))).arrows (g ≫ 𝟙 Z).unop
      simpa using hfZ0
    let pY : PartialElem (substTm (projCtx Γ (intervalTy I Γ)) φ) A eY := u.eval eY
    let pZ : PartialElem (substTm (projCtx Γ (intervalTy I Γ)) φ) A eZ := u.eval eZ
    have hval : A.map (homRestrictShift hstep (𝟙 Z)) (pY.val (hstep.hom ≫ 𝟙 Z) hfZ') =
        pZ.val (𝟙 Z) hfZ := by
      have h1 := congrArg (fun p : PartialElem _ A eZ ↦ p.val (𝟙 Z) hfZ) (u.naturality hstep)
      rw [partialTy_map_val hstep pY (𝟙 Z) hfZ hfZ'] at h1
      exact h1
    let mY : elemRestrict eY (𝟙 Y) ⟶ eY := elHom (𝟙 Y) (by
      rw [map_id_apply]
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (I.carrier.map (𝟙 Y) r) =
        extPair (intervalTy I Γ) (Γ.map f e.val) r
      rw [map_id_apply, map_id_apply])
    let mZ : elemRestrict eZ (𝟙 Z) ⟶ eZ := elHom (𝟙 Z) (by
      rw [map_id_apply]
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
          (I.carrier.map (𝟙 Z) (I.carrier.map g r)) =
        extPair (intervalTy I Γ) (Γ.map (f ≫ g) e.val) (I.carrier.map g r)
      rw [map_id_apply, map_id_apply])
    change A.map hstep (A.map mY (pY.val (𝟙 Y) hfY)) = A.map mZ (pZ.val (𝟙 Z) hfZ)
    rw [← hval]
    have hnatU := pY.natural (𝟙 Y) g hfY
    let mZ' : elemRestrict eY (𝟙 Y ≫ g) ⟶ eZ := elHom (𝟙 Z) (by
      rw [map_id_apply]
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Y ≫ g) (Γ.map f e.val))
          (I.carrier.map (𝟙 Y ≫ g) r) =
        extPair (intervalTy I Γ) (Γ.map (f ≫ g) e.val) (I.carrier.map g r)
      rw [Category.id_comp, map_comp_apply])
    have hcast :
        A.map mZ (A.map (homRestrictShift hstep (𝟙 Z)) (pY.val (hstep.hom ≫ 𝟙 Z) hfZ')) =
        A.map mZ' (pY.val (𝟙 Y ≫ g)
          ((I.faceSieve (φ.eval (elemRestrict e f))).downward_closed hfY g.unop)) := by
      rw [← map_comp_apply]
      have he : ∀ (k₁ k₂ : Y ⟶ Z) (hk : k₁ = k₂)
          (hp1 : (I.faceSieve (φ.eval (elemRestrict e f))).arrows k₁.unop)
          (hp2 : (I.faceSieve (φ.eval (elemRestrict e f))).arrows k₂.unop)
          (m₁ : elemRestrict eY k₁ ⟶ eZ) (m₂ : elemRestrict eY k₂ ⟶ eZ)
          (hm : m₁.hom = m₂.hom),
          A.map m₁ (pY.val k₁ hp1) = A.map m₂ (pY.val k₂ hp2) := by
        rintro k₁ _ rfl _ _ m₁ m₂ hm
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm
        rw [this]
      exact he (g ≫ 𝟙 Z) (𝟙 Y ≫ g) (by simp) _ _ _ _ (by simp [homRestrictShift_hom, mZ, mZ'])
    rw [hcast, ← hnatU, ← map_comp_apply, ← map_comp_apply]
    exact map_eq_of_hom_eq _ (by
      change 𝟙 Y ≫ g = g ≫ 𝟙 Z
      simp) _

private def compTmBase {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    {A : PshTy.{u, v, max u v w, w₁} (extCtx Γ (intervalTy I Γ))}
    (a₀ : PshTm Γ (substTy (substZero I Γ) A)) (e : Γ.Elements) :
    A.obj ((intervalCtxPath I e).elem (𝟙 e.obj) ⊥) :=
  A.map (elHom (𝟙 e.obj) (by
    change extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) e.val)
        (I.carrier.map (𝟙 e.obj) (⊥ : I.carrier.obj e.obj)) =
      extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) e.val) (⊥ : I.carrier.obj e.obj)
    rw [I.map_bot])) (a₀.eval e)

private theorem compTmBase_face {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (A : PshTy.{u, v, max u v w, w₁} (extCtx Γ (intervalTy I Γ)))
    (φ : PshTm Γ (faceTy I Γ))
    (u : PshTm (extCtx Γ (intervalTy I Γ))
      (partialTy (substTm (projCtx Γ (intervalTy I Γ)) φ) A))
    (a₀ : PshTm Γ (substTy (substZero I Γ) A))
    (ha₀ : ∀ (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y)
      (hf : (I.faceSieve (φ.eval e)).arrows f.unop),
      A.map (elHom f rfl) (a₀.eval e) =
      (u.eval (extEl e.obj e.val (⊥ : I.carrier.obj e.obj))).val f hf)
    (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve (φ.eval e)).arrows f.unop) :
    A.map ((intervalCtxPath I e).homBot f) (compTmBase a₀ e) =
      (compTmLine A φ u e).atI f ⊥ hf := by
  have hbase := ha₀ e f hf
  let e0 : (extCtx Γ (intervalTy I Γ)).Elements := extEl e.obj e.val (⊥ : I.carrier.obj e.obj)
  let eY : (extCtx Γ (intervalTy I Γ)).Elements :=
    extEl Y (Γ.map f e.val) (⊥ : I.carrier.obj Y)
  let hstep : e0 ⟶ eY := elHom f (by
    change extPair (intervalTy I Γ) (Γ.map f e.val) (I.carrier.map f (⊥ : I.carrier.obj e.obj)) =
      extPair (intervalTy I Γ) (Γ.map f e.val) (⊥ : I.carrier.obj Y)
    rw [I.map_bot])
  have hfY : (I.faceSieve ((substTm (projCtx Γ (intervalTy I Γ)) φ).eval eY)).arrows
      (𝟙 Y.unop) := by
    have hnat : (I.faceSieve (φ.eval e)).pullback f.unop =
        I.faceSieve (φ.eval (elemRestrict e f)) :=
      congrArg Subtype.val (φ.naturality (homRestrict e f))
    change (I.faceSieve (φ.eval (elemRestrict e f))).arrows (𝟙 Y.unop)
    rw [← hnat]; simpa using hf
  have hfY' : (I.faceSieve ((substTm (projCtx Γ (intervalTy I Γ)) φ).eval e0)).arrows
      (hstep.hom ≫ 𝟙 Y).unop := by
    change (I.faceSieve (φ.eval e)).arrows (f ≫ 𝟙 Y).unop
    simpa using hf
  let pY : PartialElem (substTm (projCtx Γ (intervalTy I Γ)) φ) A eY := u.eval eY
  let p0 : PartialElem (substTm (projCtx Γ (intervalTy I Γ)) φ) A e0 := u.eval e0
  have hval : A.map (homRestrictShift hstep (𝟙 Y)) (p0.val (hstep.hom ≫ 𝟙 Y) hfY') =
      pY.val (𝟙 Y) hfY := by
    have h1 := congrArg (fun p : PartialElem _ A eY ↦ p.val (𝟙 Y) hfY) (u.naturality hstep)
    rw [partialTy_map_val hstep p0 (𝟙 Y) hfY hfY'] at h1
    exact h1
  let mY : elemRestrict eY (𝟙 Y) ⟶ (intervalCtxPath I e).elem f ⊥ := elHom (𝟙 Y) (by
    rw [map_id_apply]
    change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val))
        (I.carrier.map (𝟙 Y) (⊥ : I.carrier.obj Y)) =
      extPair (intervalTy I Γ) (Γ.map f e.val) (⊥ : I.carrier.obj Y)
    rw [map_id_apply, I.map_bot])
  let m0 : elemRestrict e0 f ⟶ (intervalCtxPath I e).elem f ⊥ := elHom (𝟙 Y) (by
    rw [map_id_apply]
    change extPair (intervalTy I Γ) (Γ.map f e.val)
        (I.carrier.map f (⊥ : I.carrier.obj e.obj)) =
      extPair (intervalTy I Γ) (Γ.map f e.val) (⊥ : I.carrier.obj Y)
    rw [I.map_bot])
  change A.map ((intervalCtxPath I e).homBot f) (compTmBase a₀ e) = A.map mY (pY.val (𝟙 Y) hfY)
  rw [← hval]
  have hcast :
      A.map mY (A.map (homRestrictShift hstep (𝟙 Y)) (p0.val (hstep.hom ≫ 𝟙 Y) hfY')) =
      A.map m0 (p0.val f hf) := by
    rw [← map_comp_apply]
    have he : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
        (hp1 : (I.faceSieve (φ.eval e)).arrows k₁.unop)
        (hp2 : (I.faceSieve (φ.eval e)).arrows k₂.unop)
        (m₁ : elemRestrict e0 k₁ ⟶ (intervalCtxPath I e).elem f ⊥)
        (m₂ : elemRestrict e0 k₂ ⟶ (intervalCtxPath I e).elem f ⊥)
        (hm : m₁.hom = m₂.hom),
        A.map m₁ (p0.val k₁ hp1) = A.map m₂ (p0.val k₂ hp2) := by
      rintro k₁ _ rfl _ _ m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    exact he (f ≫ 𝟙 Y) f (Category.comp_id f) _ hf _ _ (by simp [homRestrictShift_hom, mY, m0])
  rw [hcast, ← hbase]
  dsimp only [compTmBase]
  rw [← map_comp_apply, ← map_comp_apply]
  exact map_eq_of_hom_eq _ (by simp [CtxPath.homBot, m0]) _

/-- Semantic interpretation of the composition term `comp^i A [φ ↦ u] a₀` in a fibrant type
`A` over `Γ ▷ 𝕀` (Section 3.1, lines 863–882). -/
def compTm {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (A : FibTy.{u, v, max u v w, w₁} I (extCtx Γ (intervalTy I Γ)))
    (φ : PshTm Γ (faceTy I Γ))
    (u : PshTm (extCtx Γ (intervalTy I Γ))
      (partialTy (substTm (projCtx Γ (intervalTy I Γ)) φ) A.ty))
    (a₀ : PshTm Γ (substTy (substZero I Γ) A.ty))
    (ha₀ : ∀ (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y)
      (hf : (I.faceSieve (φ.eval e)).arrows f.unop),
      A.ty.map (elHom f rfl) (a₀.eval e) =
      (u.eval (extEl e.obj e.val (⊥ : I.carrier.obj e.obj))).val f hf) :
    PshTm Γ (substTy (substOne I Γ) A.ty) where
  eval e :=
    A.ty.map (elHom (𝟙 e.obj) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val))
          (I.carrier.map (𝟙 e.obj) (⊤ : I.carrier.obj e.obj)) =
        extPair (intervalTy I Γ) e.val (⊤ : I.carrier.obj e.obj)
      rw [map_id_apply, map_id_apply, I.map_top]))
      (A.comp.comp (intervalCtxPath I e) (φ.eval e) (compTmLine A.ty φ u e) (compTmBase a₀ e)
        (fun f hf ↦ compTmBase_face A.ty φ u a₀ ha₀ e f hf))
  naturality {e₁ e₂} h := by
    have hγ : (intervalCtxPath I e₁).restrict h.hom = intervalCtxPath I e₂ := by
      apply CtxPath.ext
      funext Y f r
      change extPair (intervalTy I Γ) (Γ.map (h.hom ≫ f) e₁.val) r =
        extPair (intervalTy I Γ) (Γ.map f e₂.val) r
      rw [map_comp_apply, h.map_val]
    have hφ : I.facePresheaf.map h.hom (φ.eval e₁) = φ.eval e₂ := φ.naturality h
    let c₁ := A.comp.comp (intervalCtxPath I e₁) (φ.eval e₁) (compTmLine A.ty φ u e₁)
      (compTmBase a₀ e₁) (fun f hf ↦ compTmBase_face A.ty φ u a₀ ha₀ e₁ f hf)
    let m₁ : (intervalCtxPath I e₁).elem (𝟙 e₁.obj) ⊤ ⟶ (substOne I Γ).mapElements.obj e₁ :=
      elHom (𝟙 e₁.obj) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 e₁.obj) (Γ.map (𝟙 e₁.obj) e₁.val))
            (I.carrier.map (𝟙 e₁.obj) (⊤ : I.carrier.obj e₁.obj)) =
          extPair (intervalTy I Γ) e₁.val (⊤ : I.carrier.obj e₁.obj)
        rw [map_id_apply, map_id_apply, I.map_top])
    let m₂ : (intervalCtxPath I e₂).elem (𝟙 e₂.obj) ⊤ ⟶ (substOne I Γ).mapElements.obj e₂ :=
      elHom (𝟙 e₂.obj) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₂.obj) e₂.val))
            (I.carrier.map (𝟙 e₂.obj) (⊤ : I.carrier.obj e₂.obj)) =
          extPair (intervalTy I Γ) e₂.val (⊤ : I.carrier.obj e₂.obj)
        rw [map_id_apply, map_id_apply, I.map_top])
    let m₁₂ : ((intervalCtxPath I e₁).restrict h.hom).elem (𝟙 e₂.obj) ⊤ ⟶
        (substOne I Γ).mapElements.obj e₂ :=
      elHom (𝟙 e₂.obj) (by
        change (extCtx Γ (intervalTy I Γ)).map (𝟙 e₂.obj)
            (((intervalCtxPath I e₁).restrict h.hom).elem (𝟙 e₂.obj) ⊤).val =
          extPair (intervalTy I Γ) e₂.val (⊤ : I.carrier.obj e₂.obj)
        rw [hγ, map_id_apply]
        change extPair (intervalTy I Γ) (Γ.map (𝟙 e₂.obj) e₂.val) (⊤ : I.carrier.obj e₂.obj) =
          extPair (intervalTy I Γ) e₂.val (⊤ : I.carrier.obj e₂.obj)
        rw [map_id_apply])
    change A.ty.map ((substOne I Γ).mapElements.map h) (A.ty.map m₁ c₁) =
      A.ty.map m₂ (A.comp.comp (intervalCtxPath I e₂) (φ.eval e₂) (compTmLine A.ty φ u e₂)
        (compTmBase a₀ e₂) (fun f hf ↦ compTmBase_face A.ty φ u a₀ ha₀ e₂ f hf))
    have hlhs :
        A.ty.map ((substOne I Γ).mapElements.map h) (A.ty.map m₁ c₁) =
        A.ty.map m₁₂ (A.ty.map ((intervalCtxPath I e₁).homTopRestrict h.hom) c₁) := by
      rw [← map_comp_apply, ← map_comp_apply]
      exact map_eq_of_hom_eq _ (by simp [CtxPath.homTopRestrict, substOne, m₁, m₁₂]) _
    rw [hlhs]
    dsimp only [c₁]
    rw [A.comp.comp_natural]
    refine A.comp.map_comp_congr hγ hφ ?_ ?_ _ _ m₁₂ m₂ rfl
    · refine PartialLine.heq_of_atI_heq hγ hφ fun {Z} f r h₁ h₂ ↦ ?_
      have he : ∀ (ρ₁ ρ₂ : Γ.obj Z) (hρ : ρ₁ = ρ₂)
          (p1 : (I.faceSieve ((substTm (projCtx Γ (intervalTy I Γ)) φ).eval
            (extEl Z ρ₁ r))).arrows (𝟙 Z.unop))
          (p2 : (I.faceSieve ((substTm (projCtx Γ (intervalTy I Γ)) φ).eval
            (extEl Z ρ₂ r))).arrows (𝟙 Z.unop))
          (n₁ : elemRestrict (extEl Z ρ₁ r) (𝟙 Z) ⟶ extEl Z ρ₁ r)
          (n₂ : elemRestrict (extEl Z ρ₂ r) (𝟙 Z) ⟶ extEl Z ρ₂ r)
          (hn₁ : n₁.hom = 𝟙 Z) (hn₂ : n₂.hom = 𝟙 Z),
          HEq (A.ty.map n₁ ((u.eval (extEl Z ρ₁ r)).val (𝟙 Z) p1))
            (A.ty.map n₂ ((u.eval (extEl Z ρ₂ r)).val (𝟙 Z) p2)) := by
        rintro ρ₁ _ rfl _ _ n₁ n₂ hn₁ hn₂
        have : n₁ = n₂ := Functor.Elements.Hom.ext (hn₁.trans hn₂.symm)
        rw [this]
      exact he (Γ.map (h.hom ≫ f) e₁.val) (Γ.map f e₂.val)
        (by rw [map_comp_apply, h.map_val]) _ _ _ _ rfl rfl
    · have ha : a₀.eval e₂ = A.ty.map ((substZero I Γ).mapElements.map h) (a₀.eval e₁) :=
        (a₀.naturality h).symm
      have heq : ((intervalCtxPath I e₁).restrict h.hom).elem (𝟙 e₂.obj) ⊥ =
          (intervalCtxPath I e₂).elem (𝟙 e₂.obj) ⊥ :=
        congrArg (fun p : CtxPath I (extCtx Γ (intervalTy I Γ)) e₂.obj ↦ p.elem (𝟙 e₂.obj) ⊥) hγ
      refine heq_of_map_eqToHom A.ty heq ?_
      dsimp only [compTmBase]
      rw [ha, ← map_comp_apply, ← map_comp_apply, ← map_comp_apply]
      refine map_eq_of_hom_eq _ ?_ _
      change 𝟙 e₁.obj ≫ (h.hom ≫ (eqToHom heq).hom) = h.hom ≫ 𝟙 e₂.obj
      rw [el_eqToHom_hom heq]
      simp

end CompDefs

/-! ### Kan Filling, Constant Types, and `Σ`-Types -/

section FibrancyCore

variable {B : Type u} [Category.{v} B]

/-- Local De Morgan algebra instance on the interval presheaf. -/
local instance instDM' (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

/-- Auxiliary face `(φ|_h) ⊔ (k = 0)` used in Kan filling. -/
@[expose]
def fillFace {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive) {X Y : Bᵒᵖ}
    (φ : I.facePresheaf.obj X) (h : X ⟶ Y) (k : I.carrier.obj Y) :
    I.facePresheaf.obj Y :=
  @Max.max _ (I.facePresheafDistribLattice hI Y).toMax
    (I.facePresheaf.map h φ) (I.eqZeroToFace Y k)

/-- Auxiliary partial line on `(φ|_h) ⊔ (k = 0)` used in Kan filling: agrees with `u(k ⊓ r)` on
`φ` and with `a₀` on `(k = 0)`. -/
noncomputable def fillLine {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} {X Y : Bᵒᵖ}
    (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X) (u : PartialLine I A γ φ)
    (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : Bᵒᵖ} (f : X ⟶ Z) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    (h : X ⟶ Y) (k : I.carrier.obj Y) :
    PartialLine I A (γ.connInf h k) (fillFace hI φ h k) where
  atI {Z} f r hf := by
    classical
    by_cases hφ : (I.faceSieve φ).arrows (h ≫ f).unop
    · exact u.atI (h ≫ f) (I.carrier.map f k ⊓ r) hφ
    · have hk0 : I.carrier.map f (dmRev k) = (⊤ : I.carrier.obj Z) := hf.resolve_left hφ
      have hkbot : I.carrier.map f k = (⊥ : I.carrier.obj Z) := by
        have := congrArg dmRev hk0
        rw [I.map_dmRev, dmRev_dmRev, dmRev_top] at this
        exact this
      have hinf : I.carrier.map f k ⊓ r = (⊥ : I.carrier.obj Z) := by
        rw [hkbot, bot_inf_eq]
      exact A.map (elHom (h ≫ f) (by
        change Γ.map (h ≫ f) (γ.atI (𝟙 X) ⊥) = γ.atI (h ≫ f) (I.carrier.map f k ⊓ r)
        rw [γ.natural (𝟙 X) (h ≫ f) ⊥, Category.id_comp, I.map_bot, hinf])) a₀
  natural {Z W} f g r hf := by
    classical
    by_cases hφ : (I.faceSieve φ).arrows (h ≫ f).unop
    · have hφ' : (I.faceSieve φ).arrows (h ≫ (f ≫ g)).unop := by
        rw [← Category.assoc]
        exact (I.faceSieve φ).downward_closed hφ g.unop
      simp only [hφ, hφ', ↓reduceDIte]
      have hu := u.natural (h ≫ f) g (I.carrier.map f k ⊓ r) hφ
      have hcast : ∀ (k₁ k₂ : X ⟶ W) (hk : k₁ = k₂)
          (r₁ r₂ : I.carrier.obj W) (hr : r₁ = r₂)
          (h1 : (I.faceSieve φ).arrows k₁.unop) (h2 : (I.faceSieve φ).arrows k₂.unop)
          (m₁ : γ.elem (h ≫ f) (I.carrier.map f k ⊓ r) ⟶ γ.elem k₁ r₁)
          (m₂ : γ.elem (h ≫ f) (I.carrier.map f k ⊓ r) ⟶ γ.elem k₂ r₂)
          (hm : m₁.hom = m₂.hom),
          A.map m₁ (u.atI (h ≫ f) (I.carrier.map f k ⊓ r) hφ) = u.atI k₁ r₁ h1 →
          A.map m₂ (u.atI (h ≫ f) (I.carrier.map f k ⊓ r) hφ) = u.atI k₂ r₂ h2 := by
        rintro k₁ _ rfl r₁ _ rfl _ _ m₁ m₂ hm hmain
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm
        rw [← this]; exact hmain
      exact hcast ((h ≫ f) ≫ g) (h ≫ (f ≫ g)) (Category.assoc h f g)
        (I.carrier.map g (I.carrier.map f k ⊓ r))
        (I.carrier.map (f ≫ g) k ⊓ I.carrier.map g r)
        (by rw [I.map_inf, map_comp_apply]) _ _ _ _ rfl hu
    · have hk0 : I.carrier.map f (dmRev k) = (⊤ : I.carrier.obj Z) := hf.resolve_left hφ
      have hk0' : I.carrier.map (f ≫ g) (dmRev k) = (⊤ : I.carrier.obj W) := by
        rw [map_comp_apply, hk0, I.map_top]
      have hkbot' : I.carrier.map (f ≫ g) k = (⊥ : I.carrier.obj W) := by
        have := congrArg dmRev hk0'
        rw [I.map_dmRev, dmRev_dmRev, dmRev_top] at this
        exact this
      have hinf' : I.carrier.map (f ≫ g) k ⊓ I.carrier.map g r = (⊥ : I.carrier.obj W) := by
        rw [hkbot', bot_inf_eq]
      simp only [hφ, ↓reduceDIte]
      by_cases hφ' : (I.faceSieve φ).arrows (h ≫ (f ≫ g)).unop
      · simp only [hφ', ↓reduceDIte]
        have hbot := ha₀ (h ≫ (f ≫ g)) hφ'
        have hstep : ∀ (r₁ r₂ : I.carrier.obj W) (hr : r₁ = r₂)
            (m₁ : γ.elem (𝟙 X) ⊥ ⟶ γ.elem (h ≫ (f ≫ g)) r₁)
            (m₂ : γ.elem (𝟙 X) ⊥ ⟶ γ.elem (h ≫ (f ≫ g)) r₂)
            (hm : m₁.hom = m₂.hom),
            A.map m₁ a₀ = u.atI (h ≫ (f ≫ g)) r₁ hφ' →
            A.map m₂ a₀ = u.atI (h ≫ (f ≫ g)) r₂ hφ' := by
          rintro r₁ _ rfl m₁ m₂ hm hmain
          have : m₁ = m₂ := Functor.Elements.Hom.ext hm
          rw [← this]; exact hmain
        rw [← map_comp_apply]
        exact hstep ⊥ (I.carrier.map (f ≫ g) k ⊓ I.carrier.map g r) hinf'.symm _ _
          (by simp [CtxPath.homBot, CtxPath.homComp]) hbot
      · simp only [hφ', ↓reduceDIte]
        rw [← map_comp_apply]
        exact map_eq_of_hom_eq _ (by simp [CtxPath.homComp]) _

/-- Kan filling `fillVal`: produces an element of `A(γ(k))` for any `k : 𝕀(Y)` from a
composition structure `c : CompStruct I Γ A`, interpolating from `a₀` (at `k = 0`) to `comp`
(at `k = 1`) and agreeing with `u(k)` on `φ`. -/
noncomputable def fillVal {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : Bᵒᵖ} (f : X ⟶ Z) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    (h : X ⟶ Y) (k : I.carrier.obj Y) :
    A.obj (γ.elem h k) :=
  let a₀' : A.obj ((γ.connInf h k).elem (𝟙 Y) ⊥) :=
    A.map (elHom h (by
      change Γ.map h (γ.atI (𝟙 X) ⊥) = γ.atI (h ≫ 𝟙 Y) (I.carrier.map (𝟙 Y) k ⊓ ⊥)
      rw [γ.natural (𝟙 X) h ⊥, Category.id_comp, Category.comp_id, I.map_bot, inf_bot_eq])) a₀
  have ha₀' : ∀ {Z : Bᵒᵖ} (f : Y ⟶ Z) (hf : (I.faceSieve (fillFace hI φ h k)).arrows f.unop),
      A.map ((γ.connInf h k).homBot f) a₀' = (fillLine hI γ φ u a₀ ha₀ h k).atI f ⊥ hf := by
    classical
    intro Z f hf
    dsimp only [fillLine]
    by_cases hφ : (I.faceSieve φ).arrows (h ≫ f).unop
    · simp only [hφ, ↓reduceDIte]
      have hbot := ha₀ (h ≫ f) hφ
      have hinf : I.carrier.map f k ⊓ (⊥ : I.carrier.obj Z) = ⊥ := inf_bot_eq _
      have hstep : ∀ (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
          (m₁ : γ.elem (𝟙 X) ⊥ ⟶ γ.elem (h ≫ f) r₁)
          (m₂ : γ.elem (𝟙 X) ⊥ ⟶ γ.elem (h ≫ f) r₂)
          (hm : m₁.hom = m₂.hom),
          A.map m₁ a₀ = u.atI (h ≫ f) r₁ hφ →
          A.map m₂ a₀ = u.atI (h ≫ f) r₂ hφ := by
        rintro r₁ _ rfl m₁ m₂ hm hmain
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm
        rw [← this]; exact hmain
      rw [← map_comp_apply]
      exact hstep ⊥ (I.carrier.map f k ⊓ ⊥) hinf.symm _ _ (by simp [CtxPath.homBot]) hbot
    · simp only [hφ, ↓reduceDIte]
      rw [← map_comp_apply]
      exact map_eq_of_hom_eq _ (by simp [CtxPath.homBot]) _
  A.map (elHom (𝟙 Y) (by
    change Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) (I.carrier.map (𝟙 Y) k ⊓ ⊤)) = γ.atI h k
    rw [map_id_apply, Category.comp_id, map_id_apply, inf_top_eq]))
    (c.comp (γ.connInf h k) (fillFace hI φ h k) (fillLine hI γ φ u a₀ ha₀ h k) a₀' ha₀')

/-- Kan filler naturality in `g : Y ⟶ Z`. -/
theorem fillVal_natural {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A)
    {X Y Z : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : Bᵒᵖ} (f : X ⟶ W) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    (h : X ⟶ Y) (g : Y ⟶ Z) (k : I.carrier.obj Y) :
    A.map (γ.homComp h g k) (fillVal hI c γ φ u a₀ ha₀ h k) =
      fillVal hI c γ φ u a₀ ha₀ (h ≫ g) (I.carrier.map g k) := by
  have hγ : (γ.connInf h k).restrict g = γ.connInf (h ≫ g) (I.carrier.map g k) := by
    apply CtxPath.ext
    funext W f r
    change γ.atI (h ≫ (g ≫ f)) (I.carrier.map (g ≫ f) k ⊓ r) =
      γ.atI ((h ≫ g) ≫ f) (I.carrier.map f (I.carrier.map g k) ⊓ r)
    rw [Category.assoc, map_comp_apply]
  have hφ : I.facePresheaf.map g (fillFace hI φ h k) =
      fillFace hI φ (h ≫ g) (I.carrier.map g k) := by
    apply Subtype.ext
    refine Sieve.ext fun W f ↦ ?_
    change ((I.faceSieve φ).arrows ((f ≫ g.unop) ≫ h.unop) ∨
        I.carrier.map (g ≫ f.op) (dmRev k) = ⊤) ↔
      ((I.faceSieve φ).arrows (f ≫ (g.unop ≫ h.unop)) ∨
        I.carrier.map f.op (dmRev (I.carrier.map g k)) = ⊤)
    rw [Category.assoc, ← I.map_dmRev, map_comp_apply]
  dsimp only [fillVal]
  have hlhs : ∀ x : A.obj ((γ.connInf h k).elem (𝟙 Y) ⊤),
      A.map (γ.homComp h g k)
        (A.map (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) (I.carrier.map (𝟙 Y) k ⊓ ⊤)) = γ.atI h k
          rw [map_id_apply, Category.comp_id, map_id_apply, inf_top_eq])) x) =
      A.map (elHom (𝟙 Z) (by
        rw [hγ]
        change Γ.map (𝟙 Z) (γ.atI ((h ≫ g) ≫ 𝟙 Z)
          (I.carrier.map (𝟙 Z) (I.carrier.map g k) ⊓ ⊤)) = γ.atI (h ≫ g) (I.carrier.map g k)
        rw [map_id_apply, Category.comp_id, map_id_apply, inf_top_eq]))
        (A.map ((γ.connInf h k).homTopRestrict g) x) := fun x ↦ by
    rw [← map_comp_apply, ← map_comp_apply]
    exact map_eq_of_hom_eq _ (by simp [CtxPath.homComp, CtxPath.homTopRestrict]) _
  rw [hlhs, c.comp_natural]
  refine c.map_comp_congr hγ hφ ?_ ?_ _ _ _ _ rfl
  · refine PartialLine.heq_of_atI_heq hγ hφ fun {W} f r h₁ h₂ ↦ ?_
    classical
    dsimp only [PartialLine.restrict, fillLine]
    have hassoc : h ≫ (g ≫ f) = (h ≫ g) ≫ f := (Category.assoc h g f).symm
    have hmap : I.carrier.map (g ≫ f) k = I.carrier.map f (I.carrier.map g k) :=
      map_comp_apply I.carrier g f k
    have he : ∀ (k₁ k₂ : X ⟶ W) (hk : k₁ = k₂)
        (s₁ : I.carrier.obj W) (hs : s₁ = I.carrier.map f (I.carrier.map g k))
        (hb1 : (I.faceSieve φ).arrows k₁.unop ∨ I.carrier.map f (dmRev (I.carrier.map g k)) = ⊤)
        (hb2 : (I.faceSieve φ).arrows k₂.unop ∨ I.carrier.map f (dmRev (I.carrier.map g k)) = ⊤),
        HEq
          (if hp : (I.faceSieve φ).arrows k₁.unop then u.atI k₁ (s₁ ⊓ r) hp else
            A.map (elHom k₁ (by
              have hk0 : I.carrier.map f (dmRev (I.carrier.map g k)) = ⊤ := hb1.resolve_left hp
              have hkb : s₁ = ⊥ := by
                rw [hs]; have :=
                  congrArg dmRev hk0; rw [I.map_dmRev, dmRev_dmRev, dmRev_top] at this
                exact this
              change Γ.map k₁ (γ.atI (𝟙 X) ⊥) = γ.atI k₁ (s₁ ⊓ r)
              rw [γ.natural (𝟙 X) k₁ ⊥, Category.id_comp, I.map_bot, hkb, bot_inf_eq])) a₀)
          (if hp : (I.faceSieve φ).arrows k₂.unop then
            u.atI k₂ (I.carrier.map f (I.carrier.map g k) ⊓ r) hp else
            A.map (elHom k₂ (by
              have hk0 : I.carrier.map f (dmRev (I.carrier.map g k)) = ⊤ := hb2.resolve_left hp
              have hkb : I.carrier.map f (I.carrier.map g k) = ⊥ := by
                have := congrArg dmRev hk0; rw [I.map_dmRev, dmRev_dmRev, dmRev_top] at this
                exact this
              change Γ.map k₂ (γ.atI (𝟙 X) ⊥) = γ.atI k₂ (I.carrier.map f (I.carrier.map g k) ⊓ r)
              rw [γ.natural (𝟙 X) k₂ ⊥, Category.id_comp, I.map_bot, hkb, bot_inf_eq])) a₀) := by
      rintro k₁ _ rfl s₁ rfl _ _
      rfl
    exact he (h ≫ (g ≫ f)) ((h ≫ g) ≫ f) hassoc
      (I.carrier.map (g ≫ f) k) hmap
      (by
        rcases h₁ with hL | hR
        · exact Or.inl (show (I.faceSieve φ).arrows ((g ≫ f).unop ≫ h.unop) from hL)
        · right; rw [← I.map_dmRev, ← map_comp_apply]; exact hR)
      (by
        rcases h₂ with hL | hR
        · exact Or.inl hL
        · right; exact hR)
  · have heq : ((γ.connInf h k).restrict g).elem (𝟙 Z) ⊥ =
        (γ.connInf (h ≫ g) (I.carrier.map g k)).elem (𝟙 Z) ⊥ :=
      congrArg (fun p : CtxPath I Γ Z ↦ p.elem (𝟙 Z) ⊥) hγ
    refine heq_of_map_eqToHom A heq ?_
    rw [← map_comp_apply, ← map_comp_apply]
    refine map_eq_of_hom_eq _ ?_ _
    change h ≫ (g ≫ (eqToHom heq).hom) = h ≫ g
    rw [el_eqToHom_hom heq]
    simp

/-- Kan filler at `k = 0` (`⊥`) equals `a₀|_h`. -/
theorem fillVal_bot {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : Bᵒᵖ} (f : X ⟶ Z) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    (h : X ⟶ Y) :
    fillVal hI c γ φ u a₀ ha₀ h ⊥ = A.map (γ.homBot h) a₀ := by
  classical
  dsimp only [fillVal]
  have hmem : (I.faceSieve (fillFace hI φ h ⊥)).arrows (𝟙 Y.unop) := Or.inr (by
    change I.carrier.map (𝟙 Y) (dmRev ⊥) = ⊤
    rw [dmRev_bot, I.map_top])
  have hm :
      (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) (I.carrier.map (𝟙 Y) ⊥ ⊓ ⊤)) = γ.atI h ⊥
          rw [map_id_apply, Category.comp_id, I.map_bot, bot_inf_eq]) :
        (γ.connInf h ⊥).elem (𝟙 Y) ⊤ ⟶ γ.elem h ⊥) =
      (γ.connInf h ⊥).homTop (𝟙 Y) ≫
        elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) (I.carrier.map (𝟙 Y) ⊥ ⊓ ⊤)) = γ.atI h ⊥
          rw [map_id_apply, Category.comp_id, I.map_bot, bot_inf_eq]) :=
    Functor.Elements.Hom.ext (by simp [CtxPath.homTop])
  rw [hm, map_comp_apply, c.comp_face _ _ _ _ _ (𝟙 Y) hmem]
  dsimp only [fillLine]
  by_cases hφ : (I.faceSieve φ).arrows (h ≫ 𝟙 Y).unop
  · simp only [hφ, ↓reduceDIte]
    have hφ' : (I.faceSieve φ).arrows h.unop := by simpa using hφ
    have hbot := ha₀ h hφ'
    have hinf : I.carrier.map (𝟙 Y) (⊥ : I.carrier.obj Y) ⊓ ⊤ = ⊥ := by rw [I.map_bot, bot_inf_eq]
    have hcast : ∀ (k₁ k₂ : X ⟶ Y) (hk : k₁ = k₂)
        (r₁ r₂ : I.carrier.obj Y) (hr : r₁ = r₂)
        (h1 : (I.faceSieve φ).arrows k₁.unop) (h2 : (I.faceSieve φ).arrows k₂.unop)
        (m : γ.elem k₁ r₁ ⟶ γ.elem k₂ r₂) (hm' : m.hom = 𝟙 Y),
        A.map m (u.atI k₁ r₁ h1) = u.atI k₂ r₂ h2 := by
      rintro k₁ _ rfl r₁ _ rfl _ _ m hm'
      have : m = 𝟙 _ := Functor.Elements.Hom.ext hm'
      rw [this, map_id_apply]
    exact (hcast (h ≫ 𝟙 Y) h (Category.comp_id h) _ ⊥ hinf hφ hφ' _ rfl).trans hbot.symm
  · simp only [hφ, ↓reduceDIte]
    rw [← map_comp_apply]
    exact map_eq_of_hom_eq _ (by simp [CtxPath.homBot]) _

/-- Kan filler at `h = 𝟙 X` and `k = 1` (`⊤`) equals `c.comp γ φ u a₀ ha₀`. -/
theorem fillVal_top {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A)
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : Bᵒᵖ} (f : X ⟶ Z) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf) :
    fillVal hI c γ φ u a₀ ha₀ (𝟙 X) ⊤ = c.comp γ φ u a₀ ha₀ := by
  have hγ : γ.connInf (𝟙 X) ⊤ = γ := by
    apply CtxPath.ext
    funext Z f r
    change γ.atI (𝟙 X ≫ f) (I.carrier.map f ⊤ ⊓ r) = γ.atI f r
    rw [Category.id_comp, I.map_top, top_inf_eq]
  have hφ : fillFace hI φ (𝟙 X) ⊤ = φ := by
    apply Subtype.ext
    refine Sieve.ext fun W f ↦ ?_
    change ((I.faceSieve φ).arrows (f ≫ 𝟙 X.unop) ∨ I.carrier.map f.op (dmRev ⊤) = ⊤) ↔
      (I.faceSieve φ).arrows f
    rw [Category.comp_id, dmRev_top, I.map_bot]
    exact ⟨fun h ↦ h.elim id fun hbot ↦ absurd hbot (hI (.op W)).bot_ne_top, Or.inl⟩
  dsimp only [fillVal]
  have heqTop : (γ.connInf (𝟙 X) ⊤).elem (𝟙 X) ⊤ = γ.elem (𝟙 X) ⊤ :=
    congrArg (fun p : CtxPath I Γ X ↦ p.elem (𝟙 X) ⊤) hγ
  have hmap : ∀ x : A.obj ((γ.connInf (𝟙 X) ⊤).elem (𝟙 X) ⊤),
      A.map (elHom (𝟙 X) (by
          change Γ.map (𝟙 X) (γ.atI (𝟙 X ≫ 𝟙 X) (I.carrier.map (𝟙 X) ⊤ ⊓ ⊤)) = γ.atI (𝟙 X) ⊤
          rw [map_id_apply, Category.comp_id, map_id_apply, inf_top_eq])) x =
        A.map (eqToHom heqTop) x := fun x ↦
    map_eq_of_hom_eq A (by rw [el_eqToHom_hom heqTop]; simp) x
  rw [hmap]
  refine map_eqToHom_eq_of_heq A heqTop ?_
  refine c.comp_congr hγ hφ ?_ ?_ _ _
  · refine PartialLine.heq_of_atI_heq hγ hφ fun {Z} f r _ h₂ ↦ ?_
    classical
    dsimp only [fillLine]
    have hφ' : (I.faceSieve φ).arrows (𝟙 X ≫ f).unop := by simpa using h₂
    simp only [hφ', ↓reduceDIte]
    have hcast : ∀ (k₁ k₂ : X ⟶ Z) (hk : k₁ = k₂)
        (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
        (ha : (I.faceSieve φ).arrows k₁.unop) (hb : (I.faceSieve φ).arrows k₂.unop),
        HEq (u.atI k₁ r₁ ha) (u.atI k₂ r₂ hb) := by
      rintro k₁ _ rfl r₁ _ rfl _ _
      rfl
    exact hcast (𝟙 X ≫ f) f (Category.id_comp f) (I.carrier.map f ⊤ ⊓ r) r
      (by rw [I.map_top, top_inf_eq]) hφ' h₂
  · have heqBot : (γ.connInf (𝟙 X) ⊤).elem (𝟙 X) ⊥ = γ.elem (𝟙 X) ⊥ :=
      congrArg (fun p : CtxPath I Γ X ↦ p.elem (𝟙 X) ⊥) hγ
    refine heq_of_map_eqToHom A heqBot ?_
    rw [← map_comp_apply]
    refine (map_eq_of_hom_eq A ?_ a₀).trans (map_id_apply A a₀)
    change 𝟙 X ≫ (eqToHom heqBot).hom = 𝟙 X
    rw [el_eqToHom_hom heqBot]; simp

/-- Kan filler on the face `φ` agrees with `u`. -/
theorem fillVal_face {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : Bᵒᵖ} (f : X ⟶ Z) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    (h : X ⟶ Y) (k : I.carrier.obj Y) (hf : (I.faceSieve φ).arrows h.unop) :
    fillVal hI c γ φ u a₀ ha₀ h k = u.atI h k hf := by
  classical
  dsimp only [fillVal]
  have hmem : (I.faceSieve (fillFace hI φ h k)).arrows (𝟙 Y.unop) :=
    Or.inl (show (I.faceSieve φ).arrows (𝟙 Y.unop ≫ h.unop) by rw [Category.id_comp]; exact hf)
  have hm :
      (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) (I.carrier.map (𝟙 Y) k ⊓ ⊤)) = γ.atI h k
          rw [map_id_apply, Category.comp_id, map_id_apply, inf_top_eq]) :
        (γ.connInf h k).elem (𝟙 Y) ⊤ ⟶ γ.elem h k) =
      (γ.connInf h k).homTop (𝟙 Y) ≫
        elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) (I.carrier.map (𝟙 Y) k ⊓ ⊤)) = γ.atI h k
          rw [map_id_apply, Category.comp_id, map_id_apply, inf_top_eq]) :=
    Functor.Elements.Hom.ext (by simp [CtxPath.homTop])
  rw [hm, map_comp_apply, c.comp_face _ _ _ _ _ (𝟙 Y) hmem]
  have hφ : (I.faceSieve φ).arrows (h ≫ 𝟙 Y).unop := by simpa using hf
  dsimp only [fillLine]
  simp only [hφ, ↓reduceDIte]
  have hinf : I.carrier.map (𝟙 Y) k ⊓ ⊤ = k := by rw [map_id_apply, inf_top_eq]
  have hcast : ∀ (k₁ k₂ : X ⟶ Y) (hk : k₁ = k₂)
      (r₁ r₂ : I.carrier.obj Y) (hr : r₁ = r₂)
      (h1 : (I.faceSieve φ).arrows k₁.unop) (h2 : (I.faceSieve φ).arrows k₂.unop)
      (m : γ.elem k₁ r₁ ⟶ γ.elem k₂ r₂) (hm' : m.hom = 𝟙 Y),
      A.map m (u.atI k₁ r₁ h1) = u.atI k₂ r₂ h2 := by
    rintro k₁ _ rfl r₁ _ rfl _ _ m hm'
    have : m = 𝟙 _ := Functor.Elements.Hom.ext hm'
    rw [this, map_id_apply]
  exact hcast (h ≫ 𝟙 Y) h (Category.comp_id h) _ k hinf hφ hf _ rfl

/-- Kan filler commutes with restricting the base path along `h : X ⟶ Y`. -/
theorem fillVal_restrict {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A)
    {X Y Z : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A γ φ) (a₀ : A.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : Bᵒᵖ} (f : X ⟶ W) (hf : (I.faceSieve φ).arrows f.unop),
      A.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    (h : X ⟶ Y) (f : Y ⟶ Z) (k : I.carrier.obj Z)
    (ha₀' : ∀ {W : Bᵒᵖ} (g : Y ⟶ W) (hg : (I.faceSieve (I.facePresheaf.map h φ)).arrows g.unop),
      A.map ((γ.restrict h).homBot g) (A.map (γ.homBotRestrict h) a₀) =
        (u.restrict h).atI g ⊥ hg) :
    fillVal hI c γ φ u a₀ ha₀ (h ≫ f) k =
      fillVal hI c (γ.restrict h) (I.facePresheaf.map h φ) (u.restrict h)
        (A.map (γ.homBotRestrict h) a₀) ha₀' f k := by
  dsimp only [fillVal]
  have hγ : γ.connInf (h ≫ f) k = (γ.restrict h).connInf f k := by
    apply CtxPath.ext; funext W g r; simp [CtxPath.connInf, CtxPath.restrict, Category.assoc]
  have hφ : fillFace hI φ (h ≫ f) k = fillFace hI (I.facePresheaf.map h φ) f k := by
    apply Subtype.ext; refine Sieve.ext fun W g ↦ ?_
    change ((I.faceSieve φ).arrows (g ≫ (f.unop ≫ h.unop)) ∨ _) ↔
      ((I.faceSieve φ).arrows ((g ≫ f.unop) ≫ h.unop) ∨ _)
    rw [Category.assoc]
  refine c.map_comp_congr hγ hφ ?_ ?_ _ _ _ _ rfl
  · refine PartialLine.heq_of_atI_heq hγ hφ fun {W} g r hg₁ hg₂ ↦ ?_
    classical
    dsimp only [fillLine, PartialLine.restrict]
    have he : ∀ (k₁ : X ⟶ W) (hk : k₁ = h ≫ (f ≫ g))
        (hg1 : (I.faceSieve φ).arrows k₁.unop ∨ I.carrier.map g (dmRev k) = ⊤)
        (hg2 : (I.faceSieve φ).arrows (h ≫ (f ≫ g)).unop ∨ I.carrier.map g (dmRev k) = ⊤),
        HEq
          (if hp : (I.faceSieve φ).arrows k₁.unop then u.atI k₁ (I.carrier.map g k ⊓ r) hp else
            A.map (elHom k₁ (by
              have hk0 := hg1.resolve_left hp
              have hkb : I.carrier.map g k = ⊥ := by
                have := congrArg dmRev hk0; rw [I.map_dmRev, dmRev_dmRev, dmRev_top] at this
                exact this
              change Γ.map k₁ (γ.atI (𝟙 X) ⊥) = γ.atI k₁ (I.carrier.map g k ⊓ r)
              rw [γ.natural (𝟙 X) k₁ ⊥, Category.id_comp, I.map_bot, hkb, bot_inf_eq])) a₀)
          (if hp : (I.faceSieve φ).arrows (h ≫ (f ≫ g)).unop then
            u.atI (h ≫ (f ≫ g)) (I.carrier.map g k ⊓ r) hp else
            A.map (elHom (f ≫ g) (by
              have hk0 := hg2.resolve_left hp
              have hkb : I.carrier.map g k = ⊥ := by
                have := congrArg dmRev hk0; rw [I.map_dmRev, dmRev_dmRev, dmRev_top] at this
                exact this
              change Γ.map (f ≫ g) (γ.atI (h ≫ 𝟙 Y) ⊥) = γ.atI (h ≫ (f ≫ g)) (I.carrier.map g k ⊓ r)
              rw [γ.natural (h ≫ 𝟙 Y) (f ≫ g) ⊥, Category.comp_id, I.map_bot, hkb,
                bot_inf_eq])) (A.map (γ.homBotRestrict h) a₀)) := by
      rintro k₁ rfl _ _
      by_cases hp : (I.faceSieve φ).arrows (h ≫ (f ≫ g)).unop
      · simp only [hp, ↓reduceDIte]; rfl
      · simp only [hp, ↓reduceDIte]
        apply heq_of_eq
        rw [← map_comp_apply]
        exact map_eq_of_hom_eq _ (by simp [CtxPath.homBotRestrict]) _
    exact he ((h ≫ f) ≫ g) (Category.assoc h f g) hg₁
      (by
        rcases hg₂ with hL | hR
        · exact Or.inl (show (I.faceSieve φ).arrows ((g.unop ≫ f.unop) ≫ h.unop) from hL)
        · exact Or.inr hR)
  · have heq : (γ.connInf (h ≫ f) k).elem (𝟙 Z) ⊥ =
        ((γ.restrict h).connInf f k).elem (𝟙 Z) ⊥ :=
      congrArg (fun p : CtxPath I Γ Z ↦ p.elem (𝟙 Z) ⊥) hγ
    refine heq_of_map_eqToHom A heq ?_
    rw [← map_comp_apply, ← map_comp_apply]
    refine map_eq_of_hom_eq _ ?_ _
    change ((h ≫ f) ≫ (eqToHom heq).hom) = _
    rw [el_eqToHom_hom heq]
    simp [CtxPath.homBotRestrict]

/-- Dependent congruence for `fillVal`. -/
theorem fillVal_congr {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A)
    {X Y : Bᵒᵖ} {γ₁ γ₂ : CtxPath I Γ X} (hγ : γ₁ = γ₂)
    {φ₁ φ₂ : I.facePresheaf.obj X} (hφ : φ₁ = φ₂)
    {u₁ : PartialLine I A γ₁ φ₁} {u₂ : PartialLine I A γ₂ φ₂} (hu : HEq u₁ u₂)
    {a₁ : A.obj (γ₁.elem (𝟙 X) ⊥)} {a₂ : A.obj (γ₂.elem (𝟙 X) ⊥)} (ha : HEq a₁ a₂)
    (ha₁ : ∀ {W : Bᵒᵖ} (f : X ⟶ W) (hf : (I.faceSieve φ₁).arrows f.unop),
      A.map (γ₁.homBot f) a₁ = u₁.atI f ⊥ hf)
    (ha₂ : ∀ {W : Bᵒᵖ} (f : X ⟶ W) (hf : (I.faceSieve φ₂).arrows f.unop),
      A.map (γ₂.homBot f) a₂ = u₂.atI f ⊥ hf)
    (h : X ⟶ Y) (k : I.carrier.obj Y) :
    HEq (fillVal hI c γ₁ φ₁ u₁ a₁ ha₁ h k) (fillVal hI c γ₂ φ₂ u₂ a₂ ha₂ h k) := by
  subst hγ; subst hφ; subst hu; subst ha; rfl

private def sigmaFstLine {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    {X : Bᵒᵖ} {γ : CtxPath I Γ X} {φ : I.facePresheaf.obj X}
    (u : PartialLine I (sigmaTy A Bty) γ φ) : PartialLine I A γ φ where
  atI f r hf := (u.atI f r hf).1
  natural f g r hf := congrArg Sigma.fst (u.natural f g r hf)

private noncomputable def sigmaPath {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)} (cA : CompStruct I Γ A)
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (sigmaTy A Bty) γ φ) (p₀ : (sigmaTy A Bty).obj (γ.elem (𝟙 X) ⊥))
    (hp₀ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
      (sigmaTy A Bty).map (γ.homBot f) p₀ = u.atI f ⊥ hf) :
    CtxPath I (extCtx Γ A) X where
  atI f r :=
    extPair A (γ.atI f r)
      (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 (fun f' hf' ↦ congrArg Sigma.fst (hp₀ f' hf')) f r)
  natural f g r := by
    refine Sigma.ext (γ.natural f g r) ?_
    have heq : elMk _ (Γ.map g (γ.atI f r)) = γ.elem (f ≫ g) (I.carrier.map g r) :=
      el_ext_rfl (γ.natural f g r)
    refine heq_of_map_eqToHom A heq ?_
    change A.map (eqToHom heq) (A.map (elHom g rfl)
      (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 _ f r)) =
      fillVal hI cA γ φ (sigmaFstLine u) p₀.1 _ (f ≫ g) (I.carrier.map g r)
    rw [← map_comp_apply]
    have hhom : (elHom g rfl : γ.elem f r ⟶ elMk _ (Γ.map g (γ.atI f r))) ≫ eqToHom heq =
        γ.homComp f g r := by
      refine Functor.Elements.Hom.ext ?_
      change g ≫ (eqToHom heq).hom = g
      rw [el_eqToHom_hom heq]
      simp
    rw [hhom]
    exact fillVal_natural hI cA γ φ (sigmaFstLine u) p₀.1 _ f g r

private noncomputable def sigmaSndLine {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)} (cA : CompStruct I Γ A)
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (sigmaTy A Bty) γ φ) (p₀ : (sigmaTy A Bty).obj (γ.elem (𝟙 X) ⊥))
    (hp₀ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
      (sigmaTy A Bty).map (γ.homBot f) p₀ = u.atI f ⊥ hf) :
    PartialLine I Bty (sigmaPath hI cA γ φ u p₀ hp₀) φ where
  atI {Z} f r hf :=
    Bty.map (elHom (𝟙 Z) (by
      have hfill := fillVal_face hI cA γ φ (sigmaFstLine u) p₀.1
        (fun f' hf' ↦ congrArg Sigma.fst (hp₀ f' hf')) f r hf
      rw [map_id_apply]
      exact Sigma.ext rfl (heq_of_eq hfill.symm))) (u.atI f r hf).2
  natural {Z W} f g r hf := by
    have hun := u.natural f g r hf
    have hsnd := (Sigma.mk.inj_iff.mp hun).2
    have heq : extEl W (γ.atI (f ≫ g) (I.carrier.map g r))
          (A.map (γ.homComp f g r) (u.atI f r hf).1) =
        extEl W (γ.atI (f ≫ g) (I.carrier.map g r))
          (u.atI (f ≫ g) (I.carrier.map g r) ((I.faceSieve φ).downward_closed hf g.unop)).1 :=
      el_ext_rfl (Sigma.ext rfl (heq_of_eq (congrArg Sigma.fst hun)))
    rw [← map_eqToHom_eq_of_heq Bty heq hsnd, ← map_comp_apply, ← map_comp_apply, ← map_comp_apply]
    refine map_eq_of_hom_eq Bty ?_ _
    change 𝟙 Z ≫ g = g ≫ ((eqToHom heq).hom ≫ 𝟙 W)
    rw [el_eqToHom_hom heq]
    simp

private noncomputable def sigmaSndBase {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)} (cA : CompStruct I Γ A)
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (sigmaTy A Bty) γ φ) (p₀ : (sigmaTy A Bty).obj (γ.elem (𝟙 X) ⊥))
    (hp₀ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
      (sigmaTy A Bty).map (γ.homBot f) p₀ = u.atI f ⊥ hf) :
    Bty.obj ((sigmaPath hI cA γ φ u p₀ hp₀).elem (𝟙 X) ⊥) :=
  Bty.map (elHom (𝟙 X) (by
    have hbot := fillVal_bot hI cA γ φ (sigmaFstLine u) p₀.1
      (fun f' hf' ↦ congrArg Sigma.fst (hp₀ f' hf')) (𝟙 X)
    rw [map_id_apply]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change p₀.1 = fillVal hI cA γ φ (sigmaFstLine u) p₀.1 _ (𝟙 X) ⊥
    rw [hbot]
    have h1 : γ.homBot (𝟙 X) = 𝟙 _ := Functor.Elements.Hom.ext (by simp [CtxPath.homBot])
    rw [h1, map_id_apply])) p₀.2

private theorem sigmaSndBase_face {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)} (cA : CompStruct I Γ A)
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (sigmaTy A Bty) γ φ) (p₀ : (sigmaTy A Bty).obj (γ.elem (𝟙 X) ⊥))
    (hp₀ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
      (sigmaTy A Bty).map (γ.homBot f) p₀ = u.atI f ⊥ hf)
    {Z : Bᵒᵖ} (f : X ⟶ Z) (hf : (I.faceSieve φ).arrows f.unop) :
    Bty.map ((sigmaPath hI cA γ φ u p₀ hp₀).homBot f) (sigmaSndBase hI cA γ φ u p₀ hp₀) =
      (sigmaSndLine hI cA γ φ u p₀ hp₀).atI f ⊥ hf := by
  have hp := hp₀ f hf
  have hsnd := (Sigma.mk.inj_iff.mp hp).2
  have heq : extEl Z (γ.atI f ⊥) (A.map (γ.homBot f) p₀.1) =
      extEl Z (γ.atI f ⊥) (u.atI f ⊥ hf).1 :=
    el_ext_rfl (Sigma.ext rfl (heq_of_eq (congrArg Sigma.fst hp)))
  dsimp only [sigmaSndBase, sigmaSndLine]
  rw [← map_eqToHom_eq_of_heq Bty heq hsnd, ← map_comp_apply, ← map_comp_apply, ← map_comp_apply]
  refine map_eq_of_hom_eq Bty ?_ _
  change 𝟙 X ≫ f = f ≫ ((eqToHom heq).hom ≫ 𝟙 Z)
  rw [el_eqToHom_hom heq]
  simp

/-- `Σ`-types preserve composition structures. -/
noncomputable def sigmaCompStruct {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    (cA : CompStruct I Γ A) (cB : CompStruct I (extCtx Γ A) Bty) :
    CompStruct I Γ (sigmaTy A Bty) where
  comp {X} γ φ u p₀ hp₀ :=
    sigmaPair A Bty
      (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 (fun f hf ↦ congrArg Sigma.fst (hp₀ f hf)) (𝟙 X) ⊤)
      (cB.comp (sigmaPath hI cA γ φ u p₀ hp₀) φ (sigmaSndLine hI cA γ φ u p₀ hp₀)
        (sigmaSndBase hI cA γ φ u p₀ hp₀) (sigmaSndBase_face hI cA γ φ u p₀ hp₀))
  comp_face {X} γ φ u p₀ hp₀ {Y} f hf := by
    have hp₁ : ∀ {Z : Bᵒᵖ} (f' : X ⟶ Z) (hf' : (I.faceSieve φ).arrows f'.unop),
        A.map (γ.homBot f') p₀.1 = (sigmaFstLine u).atI f' ⊥ hf' :=
      fun f' hf' ↦ congrArg Sigma.fst (hp₀ f' hf')
    have hfst : A.map (γ.homTop f)
        (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤) = (u.atI f ⊤ hf).1 := by
      have hfn := fillVal_natural hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) f ⊤
      have hff := fillVal_face hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ f ⊤ hf
      have he : ∀ (k₁ k₂ : X ⟶ Y) (hk : k₁ = k₂)
          (r₁ r₂ : I.carrier.obj Y) (hr : r₁ = r₂)
          (m₁ : γ.elem (𝟙 X) ⊤ ⟶ γ.elem k₁ r₁)
          (m₂ : γ.elem (𝟙 X) ⊤ ⟶ γ.elem k₂ r₂) (hm : m₁.hom = m₂.hom),
          A.map m₁ (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤) =
            fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ k₁ r₁ →
          A.map m₂ (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤) =
            fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ k₂ r₂ := by
        rintro k₁ _ rfl r₁ _ rfl m₁ m₂ hm hmain
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm
        rw [← this]; exact hmain
      exact (he (𝟙 X ≫ f) f (Category.id_comp f)
        (I.carrier.map f ⊤) ⊤ (I.map_top f) _ _ rfl hfn).trans
        hff
    let γAB := sigmaPath hI cA γ φ u p₀ hp₀
    let u₂ := sigmaSndLine hI cA γ φ u p₀ hp₀
    let b₀ := sigmaSndBase hI cA γ φ u p₀ hp₀
    have hb₀ : ∀ {Z : Bᵒᵖ} (f' : X ⟶ Z) (hf' : (I.faceSieve φ).arrows f'.unop),
        Bty.map (γAB.homBot f') b₀ = u₂.atI f' ⊥ hf' :=
      fun f' hf' ↦ sigmaSndBase_face hI cA γ φ u p₀ hp₀ f' hf'
    change sigmaPair A Bty
        (A.map (γ.homTop f) (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤))
        (Bty.map (extMapHom (γ.homTop f) _) (cB.comp γAB φ u₂ b₀ hb₀)) = u.atI f ⊤ hf
    refine Sigma.ext hfst ?_
    have hfaceB := cB.comp_face γAB φ u₂ b₀ hb₀ f hf
    have heq : extEl Y (γ.atI f ⊤)
          (A.map (γ.homTop f) (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤)) =
        extEl Y (γ.atI f ⊤) (u.atI f ⊤ hf).1 :=
      el_ext_rfl (Sigma.ext rfl (heq_of_eq hfst))
    have heq2 : extEl Y (γ.atI f ⊤) (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ f ⊤) =
        extEl Y (γ.atI f ⊤) (u.atI f ⊤ hf).1 :=
      el_ext_rfl (Sigma.ext rfl
        (heq_of_eq (fillVal_face hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ f ⊤ hf)))
    refine heq_of_map_eqToHom Bty heq ?_
    have hhom : extMapHom (γ.homTop f) _ ≫ eqToHom heq =
        γAB.homTop f ≫ eqToHom heq2 := by
      refine Functor.Elements.Hom.ext ?_
      change f ≫ (eqToHom heq).hom = f ≫ (eqToHom heq2).hom
      rw [el_eqToHom_hom heq, el_eqToHom_hom heq2]
    let cval : Bty.obj (γAB.elem (𝟙 X) ⊤) := cB.comp γAB φ u₂ b₀ hb₀
    let uF : Σ a : A.obj (γ.elem f ⊤), Bty.obj (extEl Y (γ.atI f ⊤) a) := u.atI f ⊤ hf
    change Bty.map (eqToHom heq) (Bty.map (extMapHom (γ.homTop f) _) cval) = uF.2
    have hstep1 : Bty.map (eqToHom heq) (Bty.map (extMapHom (γ.homTop f) _) cval) =
        Bty.map (eqToHom heq2) (Bty.map (γAB.homTop f) cval) := by
      exact (map_comp_apply Bty (extMapHom (γ.homTop f) _) (eqToHom heq) cval).symm.trans
        ((congrArg (fun m ↦ Bty.map m cval) hhom).trans
          (map_comp_apply Bty (γAB.homTop f) (eqToHom heq2) cval))
    have hstep2 : Bty.map (eqToHom heq2) (Bty.map (γAB.homTop f) cval) =
        Bty.map (eqToHom heq2) (u₂.atI f ⊤ hf) :=
      congrArg (Bty.map (eqToHom heq2)) hfaceB
    have hstep3 : Bty.map (eqToHom heq2) (u₂.atI f ⊤ hf) = uF.2 := by
      have hid : elHom (𝟙 Y) (by
          have hfill := fillVal_face hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ f ⊤ hf
          rw [map_id_apply]
          exact Sigma.ext rfl (heq_of_eq hfill.symm)) ≫ eqToHom heq2 = 𝟙 _ := by
        refine Functor.Elements.Hom.ext ?_
        change 𝟙 Y ≫ (eqToHom heq2).hom = 𝟙 Y
        rw [el_eqToHom_hom heq2]
        simp
      exact (map_comp_apply Bty _ (eqToHom heq2) uF.2).symm.trans
        ((congrArg (fun m ↦ Bty.map m uF.2) hid).trans (map_id_apply Bty uF.2))
    exact hstep1.trans (hstep2.trans hstep3)
  comp_natural {X Y} γ φ u p₀ hp₀ h := by
    have hp₁ : ∀ {Z : Bᵒᵖ} (f' : X ⟶ Z) (hf' : (I.faceSieve φ).arrows f'.unop),
        A.map (γ.homBot f') p₀.1 = (sigmaFstLine u).atI f' ⊥ hf' :=
      fun f' hf' ↦ congrArg Sigma.fst (hp₀ f' hf')
    have hp₀' : ∀ {Z : Bᵒᵖ} (f' : Y ⟶ Z)
      (hf' : (I.faceSieve (I.facePresheaf.map h φ)).arrows f'.unop),
        (sigmaTy A Bty).map ((γ.restrict h).homBot f')
          ((sigmaTy A Bty).map (γ.homBotRestrict h) p₀) = (u.restrict h).atI f' ⊥ hf' :=
            fun f' hf' ↦ by
      have hcomp : γ.homBotRestrict h ≫ (γ.restrict h).homBot f' = γ.homBot (h ≫ f') :=
        Functor.Elements.Hom.ext (by simp [CtxPath.homBotRestrict, CtxPath.homBot])
      rw [← map_comp_apply, hcomp]
      exact hp₀ (h ≫ f') hf'
    let γAB := sigmaPath hI cA γ φ u p₀ hp₀
    let u₂ := sigmaSndLine hI cA γ φ u p₀ hp₀
    let b₀ := sigmaSndBase hI cA γ φ u p₀ hp₀
    have hb₀ : ∀ {Z : Bᵒᵖ} (f' : X ⟶ Z) (hf' : (I.faceSieve φ).arrows f'.unop),
        Bty.map (γAB.homBot f') b₀ = u₂.atI f' ⊥ hf' :=
      fun f' hf' ↦ sigmaSndBase_face hI cA γ φ u p₀ hp₀ f' hf'
    let γAB' := sigmaPath hI cA (γ.restrict h) (I.facePresheaf.map h φ) (u.restrict h)
      ((sigmaTy A Bty).map (γ.homBotRestrict h) p₀) hp₀'
    let u₂' := sigmaSndLine hI cA (γ.restrict h) (I.facePresheaf.map h φ) (u.restrict h)
      ((sigmaTy A Bty).map (γ.homBotRestrict h) p₀) hp₀'
    let b₀' := sigmaSndBase hI cA (γ.restrict h) (I.facePresheaf.map h φ) (u.restrict h)
      ((sigmaTy A Bty).map (γ.homBotRestrict h) p₀) hp₀'
    have hb₀' : ∀ {Z : Bᵒᵖ} (f' : Y ⟶ Z)
        (hf' : (I.faceSieve (I.facePresheaf.map h φ)).arrows f'.unop),
        Bty.map (γAB'.homBot f') b₀' = u₂'.atI f' ⊥ hf' :=
      fun f' hf' ↦ sigmaSndBase_face hI cA (γ.restrict h) (I.facePresheaf.map h φ) (u.restrict h)
        ((sigmaTy A Bty).map (γ.homBotRestrict h) p₀) hp₀' f' hf'
    have hfst :
        A.map (γ.homTopRestrict h) (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤) =
        fillVal hI cA (γ.restrict h) (I.facePresheaf.map h φ) (sigmaFstLine (u.restrict h))
          ((sigmaTy A Bty).map (γ.homBotRestrict h) p₀).1
          (fun f' hf' ↦ congrArg Sigma.fst (hp₀' f' hf')) (𝟙 Y) ⊤ := by
      have hfn := fillVal_natural hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) h ⊤
      have he : ∀ (k₁ k₂ : X ⟶ Y) (hk : k₁ = k₂)
          (r₁ r₂ : I.carrier.obj Y) (hr : r₁ = r₂)
          (m₁ : γ.elem (𝟙 X) ⊤ ⟶ γ.elem k₁ r₁)
          (m₂ : γ.elem (𝟙 X) ⊤ ⟶ γ.elem k₂ r₂) (hm : m₁.hom = m₂.hom),
          A.map m₁ (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤) =
            fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ k₁ r₁ →
          A.map m₂ (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤) =
            fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ k₂ r₂ := by
        rintro k₁ _ rfl r₁ _ rfl m₁ m₂ hm hmain
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm
        rw [← this]; exact hmain
      exact (he (𝟙 X ≫ h) (h ≫ 𝟙 Y) (by simp) (I.carrier.map h ⊤) ⊤ (I.map_top h) _ _ rfl hfn).trans
        (fillVal_restrict hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ h (𝟙 Y) ⊤ _)
    change sigmaPair A Bty
        (A.map (γ.homTopRestrict h) (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤))
        (Bty.map (extMapHom (γ.homTopRestrict h) _) (cB.comp γAB φ u₂ b₀ hb₀)) =
      sigmaPair A Bty _ (cB.comp γAB' (I.facePresheaf.map h φ) u₂' b₀' hb₀')
    refine Sigma.ext hfst ?_
    have hnatB := cB.comp_natural γAB φ u₂ b₀ hb₀ h
    have heq : extEl Y (γ.atI (h ≫ 𝟙 Y) ⊤)
          (A.map (γ.homTopRestrict h) (fillVal hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ (𝟙 X) ⊤)) =
        extEl Y (γ.atI (h ≫ 𝟙 Y) ⊤)
          (fillVal hI cA (γ.restrict h) (I.facePresheaf.map h φ) (sigmaFstLine (u.restrict h))
            ((sigmaTy A Bty).map (γ.homBotRestrict h) p₀).1
            (fun f' hf' ↦ congrArg Sigma.fst (hp₀' f' hf')) (𝟙 Y) ⊤) :=
      el_ext_rfl (Sigma.ext rfl (heq_of_eq hfst))
    have hγeq : γAB.restrict h = γAB' := by
      apply CtxPath.ext
      funext Z f r
      exact Sigma.ext rfl (heq_of_eq (fillVal_restrict hI cA γ φ (sigmaFstLine u) p₀.1 hp₁ h f r
        (fun g hg ↦ congrArg Sigma.fst (hp₀' g hg))))
    have hact : HEq (Bty.map (extMapHom (γ.homTopRestrict h) _) (cB.comp γAB φ u₂ b₀ hb₀))
        (Bty.map (γAB.homTopRestrict h) (cB.comp γAB φ u₂ b₀ hb₀)) := by
      have hE2 := congrArg (fun g : CtxPath I (extCtx Γ A) Y ↦ g.elem (𝟙 Y) ⊤) hγeq
      have hhom : extMapHom (γ.homTopRestrict h) _ ≫ eqToHom heq =
          γAB.homTopRestrict h ≫ eqToHom hE2 := by
        refine Functor.Elements.Hom.ext ?_
        change h ≫ (eqToHom heq).hom = h ≫ (eqToHom hE2).hom
        rw [el_eqToHom_hom heq, el_eqToHom_hom hE2]
      let cval : Bty.obj (γAB.elem (𝟙 X) ⊤) := cB.comp γAB φ u₂ b₀ hb₀
      have h1 : Bty.map (eqToHom heq) (Bty.map (extMapHom (γ.homTopRestrict h) _) cval) =
          Bty.map (eqToHom hE2) (Bty.map (γAB.homTopRestrict h) cval) :=
        (map_comp_apply Bty (extMapHom (γ.homTopRestrict h) _) (eqToHom heq) cval).symm.trans
          ((congrArg (fun m ↦ Bty.map m cval) hhom).trans
            (map_comp_apply Bty (γAB.homTopRestrict h) (eqToHom hE2) cval))
      exact (heq_of_map_eqToHom Bty heq h1).trans (heq_of_map_eqToHom Bty hE2 rfl).symm
    refine hact.trans ((heq_of_eq hnatB).trans (cB.comp_congr hγeq rfl ?_ ?_ _ _))
    · refine PartialLine.heq_of_atI_heq hγeq rfl fun {Z} f r h₁ h₂ ↦ ?_
      have heqZ := congrArg (fun g : CtxPath I (extCtx Γ A) Y ↦ g.elem f r) hγeq
      refine heq_of_map_eqToHom Bty heqZ ?_
      let h1' : (I.faceSieve φ).arrows (h ≫ f).unop := h₁
      let uZ : Σ a : A.obj (γ.elem (h ≫ f) r), Bty.obj (extEl Z (γ.atI (h ≫ f) r) a) :=
        u.atI (h ≫ f) r h1'
      exact (map_comp_apply Bty _ (eqToHom heqZ) uZ.2).symm.trans
        (map_eq_of_hom_eq Bty (by
          change 𝟙 Z ≫ (eqToHom heqZ).hom = 𝟙 Z
          rw [el_eqToHom_hom heqZ]
          simp) uZ.2)
    · have heqB := congrArg (fun g : CtxPath I (extCtx Γ A) Y ↦ g.elem (𝟙 Y) ⊥) hγeq
      refine heq_of_map_eqToHom Bty heqB ?_
      let p₀' : Σ a : A.obj (γ.elem (𝟙 X) ⊥), Bty.obj (extEl X (γ.atI (𝟙 X) ⊥) a) := p₀
      exact (congrArg (Bty.map (eqToHom heqB))
        (map_comp_apply Bty _ (γAB.homBotRestrict h) p₀'.2).symm).trans
        ((map_comp_apply Bty _ (eqToHom heqB) p₀'.2).symm.trans
          ((map_eq_of_hom_eq Bty (by
            change (𝟙 X ≫ h) ≫ (eqToHom heqB).hom = h ≫ 𝟙 Y
            rw [el_eqToHom_hom heqB]
            simp) p₀'.2).trans
            (map_comp_apply Bty (extMapHom (γ.homBotRestrict h) p₀'.1) _ p₀'.2)))

/-- Interval connectedness: every natural map `y(X) × 𝕀 ⟶ const α` agrees on `⊥` and `⊤`. -/
@[expose]
def IsIntervalConnected (I : InternalDeMorganAlgebra B) : Prop :=
  ∀ {α : Type w₁} {X : Bᵒᵖ}
    (u : ∀ {Y : Bᵒᵖ}, (X ⟶ Y) → I.carrier.obj Y → α),
    (∀ {Y Z : Bᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (r : I.carrier.obj Y),
      u (f ≫ g) (I.carrier.map g r) = u f r) →
    u (𝟙 X) ⊥ = u (𝟙 X) ⊤

/-- Any constant type `constTy Γ α` (in particular `natTy Γ`) admits a composition structure
whenever `I` is connected. -/
def constCompStruct {I : InternalDeMorganAlgebra B} (hconn : IsIntervalConnected.{u, v, w₁} I)
    (Γ : PshCtx.{u, v, w} B) (α : Type w₁) : CompStruct I Γ (constTy Γ α) where
  comp _ _ _ a₀ _ := a₀
  comp_face {X} γ φ u a₀ ha₀ {Y} f hf := by
    have h0 : (a₀ : α) = (u.atI f ⊥ hf : α) := ha₀ f hf
    have hcast : ∀ {Z : Bᵒᵖ} (m₁ m₂ : X ⟶ Z) (hm : m₁ = m₂) (r : I.carrier.obj Z)
        (h1 : (I.faceSieve φ).arrows m₁.unop) (h2 : (I.faceSieve φ).arrows m₂.unop),
        (u.atI m₁ r h1 : α) = (u.atI m₂ r h2 : α) := by
      rintro Z m₁ _ rfl r _ _; rfl
    have hconst : (u.atI f ⊥ hf : α) = (u.atI f ⊤ hf : α) := by
      let v : ∀ {Y' : Bᵒᵖ}, (Y ⟶ Y') → I.carrier.obj Y' → α :=
        fun g r ↦ u.atI (f ≫ g) r ((I.faceSieve φ).downward_closed hf g.unop)
      have hv : v (𝟙 Y) ⊥ = v (𝟙 Y) ⊤ := hconn (X := Y) v (fun {Y' Z'} g k r ↦ by
        have hn : (u.atI (f ≫ g) r _ : α) =
            (u.atI ((f ≫ g) ≫ k) (I.carrier.map k r) _ : α) :=
          u.natural (f ≫ g) k r ((I.faceSieve φ).downward_closed hf g.unop)
        exact (hcast (f ≫ (g ≫ k)) ((f ≫ g) ≫ k) (Category.assoc f g k).symm _ _ _).trans hn.symm)
      exact (hcast f (f ≫ 𝟙 Y) (Category.comp_id f).symm ⊥ hf _).trans
        (hv.trans (hcast (f ≫ 𝟙 Y) f (Category.comp_id f) ⊤ _ hf))
    exact h0.trans hconst
  comp_natural _ _ _ _ _ _ := rfl

end FibrancyCore

end Papers.arxiv_1606_05223
