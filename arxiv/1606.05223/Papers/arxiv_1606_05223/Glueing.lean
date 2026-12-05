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

public import Papers.arxiv_1606_05223.Fibrancy

/-!
# Glueing, Strictification, and Equivalence Structure

This module formalizes the glueing type and general strictification lemma from Section 3.2
(lines 900–916) of Birkedal et al., *Guarded Cubical Type Theory: Path Equality for Guarded
Recursion* (`arXiv:1606.05223`), together with composition transport along type isomorphisms,
universe lifting for presheaf types, and the cubical contractible-fiber equivalence structure
used for glueing fibrancy.

## Main definitions

- `transportCompStruct`: transport of composition structures along isomorphisms of presheaf types.
- `uliftTy`, `uliftCompStruct`, `uliftFibTy`: universe-level lifting of presheaf and fibrant types.
- `strictifyTy`: general strictification along a face isomorphism `T ≅ G|_{[φ]}` (lines 913–915).
- `gluePrimeTy`: the pre-strictified glueing type `Glue'_Γ(φ, T, A, w)` (line 910).
- `glueTy`: the strictified glueing type `Glue [φ ↦ (T, w)] A` (lines 907–915).
- `FiberPath`, `PartialPoint`, `PartialFiberPath`, `IsEquivMap`: cubical equivalence structure
  (contractible fibers) for a map of presheaf types.

## Main results

- `gluePrimeIsoOfIsTrue`: `Γ, [φ] ⊢ T ≅ Glue'_Γ(φ, T, A, w)` (line 912).
- `substTy_strictifyTy_eq` and `strictifyTyIso`: strict equality on `[φ]` and global isomorphism.
- `substTy_glueTy_eq` and `glueTyIsoGluePrime`: strict equality `Glue = T` on `[φ]`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w w₁ w₂

/-- Local De Morgan algebra instance on the internal interval `I`. -/
local instance instDeMorganAlgebraGlue {B : Type u} [Category.{v} B]
    (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) : DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

/-! ### Transport of Composition Structures and Universe Lifting -/

section CompTransport

variable {B : Type u} [Category.{v} B]

private def transportLine {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A A' : PshTy.{u, v, w, w₁} Γ} (eIso : A ≅ A') {X : Bᵒᵖ} (γ : CtxPath I Γ X)
    (φ : I.facePresheaf.obj X) (u : PartialLine I A' γ φ) : PartialLine I A γ φ where
  atI f r hf := eIso.inv.app _ (u.atI f r hf)
  natural f g r hf := by
    rw [← u.natural f g r hf]
    exact (NatTrans.naturality_apply eIso.inv (γ.homComp f g r) (u.atI f r hf)).symm

private theorem transportBaseFace {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A A' : PshTy.{u, v, w, w₁} Γ} (eIso : A ≅ A') {X : Bᵒᵖ} (γ : CtxPath I Γ X)
    (φ : I.facePresheaf.obj X) (u : PartialLine I A' γ φ)
    (a₀ : A'.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
      A'.map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop) :
    A.map (γ.homBot f) (eIso.inv.app _ a₀) = (transportLine eIso γ φ u).atI f ⊥ hf := by
  dsimp only [transportLine]
  rw [← ha₀ f hf]
  exact (NatTrans.naturality_apply eIso.inv (γ.homBot f) a₀).symm

/-- Transport a composition structure along an isomorphism `eIso : A ≅ A'` of presheaf types. -/
def transportCompStruct {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A A' : PshTy.{u, v, w, w₁} Γ} (eIso : A ≅ A') (c : CompStruct I Γ A) :
    CompStruct I Γ A' where
  comp γ φ u a₀ ha₀ :=
    eIso.hom.app _ (c.comp γ φ (transportLine eIso γ φ u) (eIso.inv.app _ a₀)
      (transportBaseFace eIso γ φ u a₀ ha₀))
  comp_face {_X} γ φ u a₀ ha₀ {_Y} f hf := by
    dsimp only
    rw [← NatTrans.naturality_apply eIso.hom (γ.homTop f), c.comp_face]
    exact congrFun (congrArg TypeCat.Fun.toFun
      (congrArg ConcreteCategory.hom (congrArg (fun α : A' ⟶ A' ↦ α.app _) eIso.inv_hom_id))) _
  comp_natural {_X _Y} γ φ u a₀ ha₀ h := by
    dsimp only
    rw [← NatTrans.naturality_apply eIso.hom (γ.homTopRestrict h), c.comp_natural]
    congr 1
    refine eq_of_heq (c.comp_congr rfl rfl (heq_of_eq (PartialLine.ext (by
      funext Z f r hf; rfl))) (heq_of_eq
        (NatTrans.naturality_apply eIso.inv (γ.homBotRestrict h) a₀).symm) _ _)

/-- Evaluation formula for `transportCompStruct`. -/
theorem transportCompStruct_comp {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A A' : PshTy.{u, v, w, w₁} Γ} (eIso : A ≅ A') (c : CompStruct I Γ A)
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I A' γ φ) (a₀ : A'.obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
      A'.map (γ.homBot f) a₀ = u.atI f ⊥ hf) :
    (transportCompStruct eIso c).comp γ φ u a₀ ha₀ =
      eIso.hom.app (γ.elem (𝟙 X) ⊤)
        (c.comp γ φ
          { atI := fun f r hf ↦ eIso.inv.app (γ.elem f r) (u.atI f r hf)
            natural := fun f g r hf ↦ by
              rw [← u.natural f g r hf]
              exact (NatTrans.naturality_apply eIso.inv (γ.homComp f g r) (u.atI f r hf)).symm }
          (eIso.inv.app (γ.elem (𝟙 X) ⊥) a₀)
          (fun f hf ↦ by
            dsimp only
            rw [← ha₀ f hf]
            exact (NatTrans.naturality_apply eIso.inv (γ.homBot f) a₀).symm)) := by
  rfl

/-- Lift a `Type w₁`-valued presheaf type `A` into `Type (max w₁ w₂)` via `ULift`. -/
@[expose]
def uliftTy {Γ : PshCtx.{u, v, w} B} (A : PshTy.{u, v, w, w₁} Γ) :
    PshTy.{u, v, w, max w₁ w₂} Γ :=
  A ⋙ uliftFunctor.{w₂, w₁}

/-- `uliftTy` commutes strictly with substitution. -/
theorem substTy_uliftTy {Γ Δ : PshCtx.{u, v, w} B} (σ : Δ ⟶ Γ) (A : PshTy.{u, v, w, w₁} Γ) :
    substTy σ (uliftTy.{u, v, w, w₁, w₂} A) = uliftTy.{u, v, w, w₁, w₂} (substTy σ A) := rfl

/-- Lift a composition structure on `A` to `uliftTy A`. -/
@[expose]
def uliftCompStruct {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} (c : CompStruct I Γ A) :
    CompStruct I Γ (uliftTy.{u, v, w, w₁, w₂} A) where
  comp γ φ u a₀ ha₀ :=
    ULift.up (c.comp γ φ
      { atI := fun f r hf ↦ (u.atI f r hf).down
        natural := fun f g r hf ↦ congrArg ULift.down (u.natural f g r hf) }
      a₀.down (fun f hf ↦ congrArg ULift.down (ha₀ f hf)))
  comp_face {_X} γ φ _ a₀ _ {_Y} f hf :=
    ULift.ext (c.comp_face γ φ _ a₀.down _ f hf)
  comp_natural {_X _Y} γ φ _ a₀ _ h :=
    ULift.ext (c.comp_natural γ φ _ a₀.down _ h)

/-- Lift a fibrant type `A` from `Type w₁` to `Type (max w₁ w₂)`. -/
@[expose]
def uliftFibTy {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (A : FibTy.{u, v, w, w₁} I Γ) : FibTy.{u, v, w, max w₁ w₂} I Γ :=
  ⟨uliftTy.{u, v, w, w₁, w₂} A.ty, uliftCompStruct.{u, v, w, w₁, w₂} A.comp⟩

/-- `uliftFibTy` commutes strictly with substitution. -/
theorem substFibTy_uliftFibTy {I : InternalDeMorganAlgebra B} {Γ Δ : PshCtx.{u, v, w} B}
    (σ : Δ ⟶ Γ) (A : FibTy.{u, v, w, w₁} I Γ) :
    substFibTy σ (uliftFibTy.{u, v, w, w₁, w₂} A) =
      uliftFibTy.{u, v, w, w₁, w₂} (substFibTy σ A) := by
  apply FibTy.ext
  · rfl
  · apply heq_of_eq
    apply CompStruct.ext
    funext X γ φ u a₀ ha₀
    rfl

end CompTransport

/-! ### Glueing and General Strictification (Section 3.2, Lines 900–916) -/

section Glueing

variable {B : Type u} [Category.{v} B]

/-- Helper: if `φ(e)` contains `f.unop`, then `φ(elemRestrict e f) = ⊤`. -/
theorem faceSieve_restrict_eq_top {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y)
    (hf : (I.faceSieve (φ.eval e)).arrows f.unop) :
    I.faceSieve (φ.eval (elemRestrict e f)) = (⊤ : Sieve Y.unop) := by
  have hnat : (I.faceSieve (φ.eval e)).pullback f.unop =
      I.faceSieve (φ.eval (elemRestrict e f)) :=
    congrArg Subtype.val (φ.naturality (homRestrict e f))
  rw [← hnat]
  refine Sieve.ext fun Z g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  exact (I.faceSieve (φ.eval e)).downward_closed hf g

private theorem faceSieve_map_eq_top {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂)
    (h₁ : I.faceSieve (φ.eval e₁) = (⊤ : Sieve e₁.obj.unop)) :
    I.faceSieve (φ.eval e₂) = (⊤ : Sieve e₂.obj.unop) := by
  have hnat : (I.faceSieve (φ.eval e₁)).pullback f.hom.unop = I.faceSieve (φ.eval e₂) :=
    congrArg Subtype.val (φ.naturality f)
  rw [← hnat, h₁]
  exact Sieve.ext fun _ _ ↦ Iff.rfl

/-- Helper: pulling back a face membership along `h : e₁ ⟶ e₂`. -/
theorem faceSieve_pullback_mem {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (hf : (I.faceSieve (φ.eval e₂)).arrows f.unop) :
    (I.faceSieve (φ.eval e₁)).arrows (h.hom ≫ f).unop := by
  have hnat : (I.faceSieve (φ.eval e₁)).pullback h.hom.unop = I.faceSieve (φ.eval e₂) :=
    congrArg Subtype.val (φ.naturality h)
  rw [← hnat] at hf
  exact hf

/-- Helper: on `Γ, [φ]`, the pullback of `φ` equals `⊤`. -/
theorem faceProj_isTop {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements) :
    I.faceSieve (φ.eval ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)) =
      (⊤ : Sieve e.obj.unop) :=
  e.val.2.down.down

/-- Element of the face-true context `Γ, [φ]` over `e : Γ.Elements` when `φ(e) = ⊤`. -/
abbrev faceTrueEl {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) (e : Γ.Elements)
    (hφ : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop)) :
    (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements :=
  extEl e.obj e.val (ULift.up (PLift.up hφ))

/-- Morphism in `(Γ, [φ]).Elements` lifting `f : e₁ ⟶ e₂`. -/
@[expose]
def faceTrueHom {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ)) {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂)
    (h₁ : I.faceSieve (φ.eval e₁) = (⊤ : Sieve e₁.obj.unop))
    (h₂ : I.faceSieve (φ.eval e₂) = (⊤ : Sieve e₂.obj.unop)) :
    faceTrueEl φ e₁ h₁ ⟶ faceTrueEl φ e₂ h₂ :=
  elHom f.hom (by
    change extPair (isTrueTy.{u, v, w, 0} φ) (Γ.map f.hom e₁.val) _ =
      extPair (isTrueTy.{u, v, w, 0} φ) e₂.val _
    exact Sigma.ext f.map_val (by
      have heq : elMk e₂.obj (Γ.map f.hom e₁.val) = e₂ := el_ext_rfl f.map_val
      refine heq_of_map_eqToHom (isTrueTy.{u, v, w, 0} φ) heq ?_
      rfl))

private noncomputable def strictifyObj {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ) (e : Γ.Elements) : Type w₁ :=
  let _ := Classical.propDecidable (I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop))
  if h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop) then
    T.obj (faceTrueEl φ e h)
  else G.obj e

private theorem strictifyObj_pos {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ) {e : Γ.Elements}
    (h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop)) :
    strictifyObj φ T G e = T.obj (faceTrueEl φ e h) := by
  dsimp only [strictifyObj]
  exact dite_eq_left h

private theorem strictifyObj_neg {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ) {e : Γ.Elements}
    (h : I.faceSieve (φ.eval e) ≠ (⊤ : Sieve e.obj.unop)) :
    strictifyObj φ T G e = G.obj e := by
  dsimp only [strictifyObj]
  exact dite_eq_right h

private noncomputable def strictifyMap {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (x : strictifyObj φ T G e₁) :
    strictifyObj φ T G e₂ :=
  let _ := Classical.propDecidable (I.faceSieve (φ.eval e₁) = (⊤ : Sieve e₁.obj.unop))
  let _ := Classical.propDecidable (I.faceSieve (φ.eval e₂) = (⊤ : Sieve e₂.obj.unop))
  if h₁ : I.faceSieve (φ.eval e₁) = (⊤ : Sieve e₁.obj.unop) then
    have h₂ := faceSieve_map_eq_top φ f h₁
    cast (strictifyObj_pos φ T G h₂).symm
      (T.map (faceTrueHom φ f h₁ h₂) (cast (strictifyObj_pos φ T G h₁) x))
  else
    if h₂ : I.faceSieve (φ.eval e₂) = (⊤ : Sieve e₂.obj.unop) then
      let gx : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G).obj (faceTrueEl φ e₂ h₂) :=
        G.map f (cast (strictifyObj_neg φ T G h₁) x)
      cast (strictifyObj_pos φ T G h₂).symm (eIso.inv.app (faceTrueEl φ e₂ h₂) gx)
    else
      cast (strictifyObj_neg φ T G h₂).symm (G.map f (cast (strictifyObj_neg φ T G h₁) x))

private theorem strictifyMap_pos {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (x : strictifyObj φ T G e₁)
    (h₁ : I.faceSieve (φ.eval e₁) = (⊤ : Sieve e₁.obj.unop)) :
    strictifyMap φ T G eIso f x =
      cast (strictifyObj_pos φ T G (faceSieve_map_eq_top φ f h₁)).symm
        (T.map (faceTrueHom φ f h₁ (faceSieve_map_eq_top φ f h₁))
          (cast (strictifyObj_pos φ T G h₁) x)) := by
  dsimp only [strictifyMap]
  exact dite_eq_left h₁

private theorem strictifyMap_neg_pos {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (x : strictifyObj φ T G e₁)
    (h₁ : I.faceSieve (φ.eval e₁) ≠ (⊤ : Sieve e₁.obj.unop))
    (h₂ : I.faceSieve (φ.eval e₂) = (⊤ : Sieve e₂.obj.unop)) :
    strictifyMap φ T G eIso f x =
      cast (strictifyObj_pos φ T G h₂).symm
        (eIso.inv.app (faceTrueEl φ e₂ h₂)
          (G.map f (cast (strictifyObj_neg φ T G h₁) x))) := by
  dsimp only [strictifyMap]
  rw [dite_eq_right h₁, dite_eq_left h₂]

private theorem strictifyMap_neg_neg {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (x : strictifyObj φ T G e₁)
    (h₁ : I.faceSieve (φ.eval e₁) ≠ (⊤ : Sieve e₁.obj.unop))
    (h₂ : I.faceSieve (φ.eval e₂) ≠ (⊤ : Sieve e₂.obj.unop)) :
    strictifyMap φ T G eIso f x =
      cast (strictifyObj_neg φ T G h₂).symm
        (G.map f (cast (strictifyObj_neg φ T G h₁) x)) := by
  dsimp only [strictifyMap]
  rw [dite_eq_right h₁, dite_eq_right h₂]

private noncomputable def strictifyIsoHom {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    (e : Γ.Elements) (x : strictifyObj φ T G e) : G.obj e :=
  let _ := Classical.propDecidable (I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop))
  if h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop) then
    eIso.hom.app (faceTrueEl φ e h) (cast (strictifyObj_pos φ T G h) x)
  else cast (strictifyObj_neg φ T G h) x

private noncomputable def strictifyIsoInv {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    (e : Γ.Elements) (x : G.obj e) : strictifyObj φ T G e :=
  let _ := Classical.propDecidable (I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop))
  if h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop) then
    let x' : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G).obj (faceTrueEl φ e h) := x
    cast (strictifyObj_pos φ T G h).symm (eIso.inv.app (faceTrueEl φ e h) x')
  else cast (strictifyObj_neg φ T G h).symm x

private theorem strictifyIsoHom_pos {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    {e : Γ.Elements} (x : strictifyObj φ T G e)
    (h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop)) :
    strictifyIsoHom φ T G eIso e x =
      eIso.hom.app (faceTrueEl φ e h) (cast (strictifyObj_pos φ T G h) x) :=
  dite_eq_left h

private theorem strictifyIsoHom_neg {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    {e : Γ.Elements} (x : strictifyObj φ T G e)
    (h : I.faceSieve (φ.eval e) ≠ (⊤ : Sieve e.obj.unop)) :
    strictifyIsoHom φ T G eIso e x = cast (strictifyObj_neg φ T G h) x :=
  dite_eq_right h

private theorem strictifyIsoInv_pos {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    {e : Γ.Elements} (x : G.obj e)
    (h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop)) :
    strictifyIsoInv φ T G eIso e x =
      cast (strictifyObj_pos φ T G h).symm (eIso.inv.app (faceTrueEl φ e h) x) :=
  dite_eq_left h

private theorem strictifyIsoInv_neg {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    {e : Γ.Elements} (x : G.obj e)
    (h : I.faceSieve (φ.eval e) ≠ (⊤ : Sieve e.obj.unop)) :
    strictifyIsoInv φ T G eIso e x = cast (strictifyObj_neg φ T G h).symm x :=
  dite_eq_right h

/-- General strictification lemma (Section 3.2, lines 913–915): given `Γ, [φ] ⊢ T`, `Γ ⊢ G`, and
an isomorphism `eIso : T ≅ G|_{[φ]}`, there exists a presheaf type `strictifyTy φ T G eIso`
strictly equal to `T` over `[φ]` and globally isomorphic to `G`. -/
noncomputable def strictifyTy {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G) :
    PshTy.{u, v, w, w₁} Γ where
  obj e := strictifyObj φ T G e
  map f := TypeCat.ofHom (strictifyMap φ T G eIso f)
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
    change strictifyMap φ T G eIso (𝟙 e) x = x
    by_cases h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop)
    · rw [strictifyMap_pos φ T G eIso (𝟙 e) x h]
      have hid : faceTrueHom φ (𝟙 e) h (faceSieve_map_eq_top φ (𝟙 e) h) = 𝟙 _ :=
        Functor.Elements.Hom.ext (by simp [faceTrueHom])
      rw [hid, map_id_apply, cast_cast, cast_eq]
    · rw [strictifyMap_neg_neg φ T G eIso (𝟙 e) x h h, map_id_apply, cast_cast, cast_eq]
  map_comp {e₁ e₂ e₃} f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
    change strictifyMap φ T G eIso (f ≫ g) x =
      strictifyMap φ T G eIso g (strictifyMap φ T G eIso f x)
    by_cases h₁ : I.faceSieve (φ.eval e₁) = (⊤ : Sieve e₁.obj.unop)
    · have h₂ := faceSieve_map_eq_top φ f h₁
      rw [strictifyMap_pos φ T G eIso (f ≫ g) x h₁, strictifyMap_pos φ T G eIso f x h₁,
        strictifyMap_pos φ T G eIso g _ h₂, cast_cast, cast_eq]
      congr 1
      refine ((map_comp_apply T _ _ _).symm.trans ?_).symm
      exact map_eq_of_hom_eq T (by simp [faceTrueHom]) _
    · by_cases h₂ : I.faceSieve (φ.eval e₂) = (⊤ : Sieve e₂.obj.unop)
      · have h₃ := faceSieve_map_eq_top φ g h₂
        rw [strictifyMap_neg_pos φ T G eIso (f ≫ g) x h₁ h₃,
          strictifyMap_neg_pos φ T G eIso f x h₁ h₂, strictifyMap_pos φ T G eIso g _ h₂,
          cast_cast, cast_eq]
        congr 1
        have hnat := NatTrans.naturality_apply eIso.inv (faceTrueHom φ g h₂ h₃)
          (G.map f (cast (strictifyObj_neg φ T G h₁) x))
        exact (congrArg (eIso.inv.app (faceTrueEl φ e₃ h₃)) (map_comp_apply G f g _)).trans hnat
      · by_cases h₃ : I.faceSieve (φ.eval e₃) = (⊤ : Sieve e₃.obj.unop)
        · rw [strictifyMap_neg_pos φ T G eIso (f ≫ g) x h₁ h₃,
            strictifyMap_neg_neg φ T G eIso f x h₁ h₂, strictifyMap_neg_pos φ T G eIso g _ h₂ h₃,
            cast_cast, cast_eq]
          congr 2
          exact map_comp_apply G f g _
        · rw [strictifyMap_neg_neg φ T G eIso (f ≫ g) x h₁ h₃,
            strictifyMap_neg_neg φ T G eIso f x h₁ h₂, strictifyMap_neg_neg φ T G eIso g _ h₂ h₃,
            cast_cast, cast_eq]
          congr 1
          exact map_comp_apply G f g _

/-- Strict equality of `strictifyTy φ T G eIso` restricted to `[φ]` with `T` (line 913–915). -/
theorem substTy_strictifyTy_eq {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G) :
    substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) (strictifyTy φ T G eIso) = T := by
  refine CategoryTheory.Functor.ext (fun e ↦ strictifyObj_pos φ T G (faceProj_isTop φ e))
    fun e₁ e₂ f ↦ ?_
  refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
  have h₁ := faceProj_isTop φ e₁
  have h₂ := faceProj_isTop φ e₂
  let x' : strictifyObj φ T G ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e₁) := x
  have hstep : ∀ {α β : Type w₁} (ha : α = T.obj e₁) (hb : β = T.obj e₂) (y : α)
      (f' : e₁ ⟶ e₂), f' = f →
      cast hb.symm (T.map f' (cast ha y)) =
        (ConcreteCategory.hom (eqToHom ha ≫ T.map f ≫ eqToHom hb.symm)) y := by
    rintro _ _ rfl rfl y _ rfl; simp
  exact (strictifyMap_pos φ T G eIso
      ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.map f) x' h₁).trans
    (hstep (strictifyObj_pos φ T G h₁) (strictifyObj_pos φ T G h₂) x'
      (faceTrueHom φ ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.map f) h₁
        (faceSieve_map_eq_top φ ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.map f) h₁))
      (Functor.Elements.Hom.ext rfl))

/-- Global isomorphism `strictifyTy φ T G eIso ≅ G`. -/
noncomputable def strictifyTyIso {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G) :
    strictifyTy φ T G eIso ≅ G where
  hom :=
    { app := fun e ↦ TypeCat.ofHom (strictifyIsoHom φ T G eIso e)
      naturality := fun {e₁ e₂} f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        change strictifyIsoHom φ T G eIso e₂ (strictifyMap φ T G eIso f x) =
          G.map f (strictifyIsoHom φ T G eIso e₁ x)
        by_cases h₁ : I.faceSieve (φ.eval e₁) = (⊤ : Sieve e₁.obj.unop)
        · have h₂ := faceSieve_map_eq_top φ f h₁
          rw [strictifyMap_pos φ T G eIso f x h₁, strictifyIsoHom_pos φ T G eIso _ h₂,
            strictifyIsoHom_pos φ T G eIso x h₁, cast_cast, cast_eq]
          exact NatTrans.naturality_apply eIso.hom (faceTrueHom φ f h₁ h₂)
            (cast (strictifyObj_pos φ T G h₁) x)
        · by_cases h₂ : I.faceSieve (φ.eval e₂) = (⊤ : Sieve e₂.obj.unop)
          · rw [strictifyMap_neg_pos φ T G eIso f x h₁ h₂, strictifyIsoHom_pos φ T G eIso _ h₂,
              strictifyIsoHom_neg φ T G eIso x h₁, cast_cast, cast_eq]
            exact congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
              (congrArg (fun α : substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G ⟶ _ ↦
                α.app (faceTrueEl φ e₂ h₂)) eIso.inv_hom_id)))
              (G.map f (cast (strictifyObj_neg φ T G h₁) x))
          · rw [strictifyMap_neg_neg φ T G eIso f x h₁ h₂, strictifyIsoHom_neg φ T G eIso _ h₂,
              strictifyIsoHom_neg φ T G eIso x h₁, cast_cast, cast_eq] }
  inv :=
    { app := fun e ↦ TypeCat.ofHom (strictifyIsoInv φ T G eIso e)
      naturality := fun {e₁ e₂} f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        change strictifyIsoInv φ T G eIso e₂ (G.map f x) =
          strictifyMap φ T G eIso f (strictifyIsoInv φ T G eIso e₁ x)
        by_cases h₁ : I.faceSieve (φ.eval e₁) = (⊤ : Sieve e₁.obj.unop)
        · have h₂ := faceSieve_map_eq_top φ f h₁
          rw [strictifyIsoInv_pos φ T G eIso _ h₂, strictifyIsoInv_pos φ T G eIso x h₁,
            strictifyMap_pos φ T G eIso f _ h₁, cast_cast, cast_eq]
          congr 1
          exact NatTrans.naturality_apply eIso.inv (faceTrueHom φ f h₁ h₂) x
        · by_cases h₂ : I.faceSieve (φ.eval e₂) = (⊤ : Sieve e₂.obj.unop)
          · rw [strictifyIsoInv_pos φ T G eIso _ h₂, strictifyIsoInv_neg φ T G eIso x h₁,
              strictifyMap_neg_pos φ T G eIso f _ h₁ h₂, cast_cast, cast_eq]
          · rw [strictifyIsoInv_neg φ T G eIso _ h₂, strictifyIsoInv_neg φ T G eIso x h₁,
              strictifyMap_neg_neg φ T G eIso f _ h₁ h₂, cast_cast, cast_eq] }
  hom_inv_id := NatTrans.ext <| funext fun e ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      change strictifyIsoInv φ T G eIso e (strictifyIsoHom φ T G eIso e x) = x
      by_cases h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop)
      · refine (congrArg (strictifyIsoInv φ T G eIso e)
            (strictifyIsoHom_pos φ T G eIso x h)).trans
          ((strictifyIsoInv_pos φ T G eIso _ h).trans ?_)
        have hhi := congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
          (congrArg (fun α : T ⟶ T ↦ α.app (faceTrueEl φ e h)) eIso.hom_inv_id)))
          (cast (strictifyObj_pos φ T G h) x)
        exact (congrArg (cast (strictifyObj_pos φ T G h).symm) hhi).trans
          (by
            have hc : ∀ {α β : Type w₁} (heq : α = β) (y : α),
                cast heq.symm (cast heq y) = y := by rintro _ _ rfl _; rfl
            exact hc (strictifyObj_pos φ T G h) x)
      · refine (congrArg (strictifyIsoInv φ T G eIso e)
            (strictifyIsoHom_neg φ T G eIso x h)).trans
          ((strictifyIsoInv_neg φ T G eIso _ h).trans (by
            have hc : ∀ {α β : Type w₁} (heq : α = β) (y : α),
                cast heq.symm (cast heq y) = y := by rintro _ _ rfl _; rfl
            exact hc (strictifyObj_neg φ T G h) x))
  inv_hom_id := NatTrans.ext <| funext fun e ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      change strictifyIsoHom φ T G eIso e (strictifyIsoInv φ T G eIso e x) = x
      by_cases h : I.faceSieve (φ.eval e) = (⊤ : Sieve e.obj.unop)
      · refine (congrArg (strictifyIsoHom φ T G eIso e)
            (strictifyIsoInv_pos φ T G eIso x h)).trans
          ((strictifyIsoHom_pos φ T G eIso _ h).trans ?_)
        rw [cast_cast, cast_eq]
        exact congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
          (congrArg (fun α : substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G ⟶ _ ↦
            α.app (faceTrueEl φ e h)) eIso.inv_hom_id))) x
      · refine (congrArg (strictifyIsoHom φ T G eIso e)
            (strictifyIsoInv_neg φ T G eIso x h)).trans
          ((strictifyIsoHom_neg φ T G eIso _ h).trans (by rw [cast_cast, cast_eq]))

/-- On `[φ]`, `(strictifyTyIso φ T G eIso).hom` agrees with `eIso.hom`. -/
theorem strictifyTyIso_hom_on_face {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements)
    (x : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) (strictifyTy φ T G eIso)).obj e) :
    (strictifyTyIso φ T G eIso).hom.app ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)
        x =
      eIso.hom.app e (cast (congrArg (fun F : PshTy _ ↦ F.obj e)
        (substTy_strictifyTy_eq φ T G eIso)) x) := by
  have h := faceProj_isTop φ e
  exact strictifyIsoHom_pos φ T G eIso x h

/-- On `[φ]`, `(strictifyTyIso φ T G eIso).inv` agrees with `eIso.inv`. -/
theorem strictifyTyIso_inv_on_face {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (G : PshTy.{u, v, w, w₁} Γ)
    (eIso : T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) G)
    (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements)
    (y : G.obj ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)) :
    HEq ((strictifyTyIso φ T G eIso).inv.app
        ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e) y)
      (eIso.inv.app e y) := by
  have h := faceProj_isTop φ e
  have hinv := strictifyIsoInv_pos φ T G eIso y h
  have hc : ∀ {α β : Type w₁} (heq : α = β) (z : β), HEq (cast heq.symm z) z := by
    rintro _ _ rfl _; rfl
  exact (heq_of_eq hinv).trans (hc (strictifyObj_pos φ T G h) (eIso.inv.app e y))

/-- Partial section of `T` defined over `[φ]` at stage `e : Γ.Elements`. -/
@[ext]
structure PartialFaceElem {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ))) (e : Γ.Elements) where
  /-- Value on any restriction `f : e.obj ⟶ Y` lying in `φ(e)`. -/
  val : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve (φ.eval e)).arrows f.unop),
    T.obj (faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hf))
  /-- Naturality in `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z)
    (hf : (I.faceSieve (φ.eval e)).arrows f.unop),
    T.map (faceTrueHom φ (homRestrictComp e f g) _ _) (val f hf) =
      val (f ≫ g) ((I.faceSieve (φ.eval e)).downward_closed hf g.unop)

/-- Element of the pre-strictified glueing type `Glue'_Γ(φ, T, A, w)` (Section 3.2, line 910):
`Σ(a : A). Σ(t : T^φ). Π(p : [φ]). w p (t p) = a`. -/
@[ext]
structure GluePrimeElem {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A) (e : Γ.Elements) where
  /-- Underlying base element `a : A(e)`. -/
  base : A.obj e
  /-- Partial element `t : T^φ(e)`. -/
  part : PartialFaceElem φ T e
  /-- Compatibility `w(t|_f) = a|_f` on `φ`. -/
  compat : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve (φ.eval e)).arrows f.unop),
    w.app (faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hf))
      (part.val f hf) = A.map (homRestrict e f) base

/-- The pre-strictified glueing type `Glue'_Γ(φ, T, A, w)` (Section 3.2, line 910). -/
@[expose]
def gluePrimeTy {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A) :
    PshTy.{u, v, w, max u v w₁} Γ where
  obj e := GluePrimeElem φ T A w e
  map {e₁ e₂} h := TypeCat.ofHom fun g ↦
    { base := A.map h g.base
      part :=
        { val := fun f hf ↦
            T.map (faceTrueHom φ (homRestrictShift h f) _ _)
              (g.part.val (h.hom ≫ f) (faceSieve_pullback_mem φ h f hf))
          natural := fun {Y Z} f k hf ↦ by
            have hf' := faceSieve_pullback_mem φ h f hf
            have hg := g.part.natural (h.hom ≫ f) k hf'
            have hfk : (I.faceSieve (φ.eval e₁)).arrows ((h.hom ≫ f) ≫ k).unop :=
              (I.faceSieve (φ.eval e₁)).downward_closed hf' k.unop
            have hfk' := faceSieve_pullback_mem φ h (f ≫ k)
              ((I.faceSieve (φ.eval e₂)).downward_closed hf k.unop)
            have hfst : Γ.map ((h.hom ≫ f) ≫ k) e₁.val = Γ.map (h.hom ≫ (f ≫ k)) e₁.val := by
              rw [Category.assoc]
            have hE : faceTrueEl φ (elemRestrict e₁ ((h.hom ≫ f) ≫ k))
                  (faceSieve_restrict_eq_top φ e₁ _ hfk) =
                faceTrueEl φ (elemRestrict e₁ (h.hom ≫ (f ≫ k)))
                  (faceSieve_restrict_eq_top φ e₁ _ hfk') :=
              el_ext_rfl (Sigma.ext hfst (by
                have hE0 : elemRestrict e₁ ((h.hom ≫ f) ≫ k) =
                    elemRestrict e₁ (h.hom ≫ (f ≫ k)) := el_ext_rfl hfst
                exact heq_of_map_eqToHom (isTrueTy.{u, v, w, 0} φ) hE0 rfl))
            have hsq :
                faceTrueHom φ (homRestrictShift h f) (faceSieve_restrict_eq_top φ e₁ _ hf')
                    (faceSieve_restrict_eq_top φ e₂ _ hf) ≫
                  faceTrueHom φ (homRestrictComp e₂ f k) (faceSieve_restrict_eq_top φ e₂ _ hf)
                    (faceSieve_restrict_eq_top φ e₂ _
                      ((I.faceSieve (φ.eval e₂)).downward_closed hf k.unop)) =
                faceTrueHom φ (homRestrictComp e₁ (h.hom ≫ f) k)
                    (faceSieve_restrict_eq_top φ e₁ _ hf')
                    (faceSieve_restrict_eq_top φ e₁ _ hfk) ≫ eqToHom hE ≫
                  faceTrueHom φ (homRestrictShift h (f ≫ k))
                    (faceSieve_restrict_eq_top φ e₁ _ hfk')
                    (faceSieve_restrict_eq_top φ e₂ _
                      ((I.faceSieve (φ.eval e₂)).downward_closed hf k.unop)) :=
              Functor.Elements.Hom.ext (by
                change 𝟙 Y ≫ k = k ≫ (eqToHom hE).hom ≫ 𝟙 Z
                rw [el_eqToHom_hom hE]
                simp)
            refine (map_comp_apply T _ _ _).symm.trans ?_
            rw [hsq, map_comp_apply T, map_comp_apply T, hg]
            congr 1
            have hcast : ∀ (p₁ p₂ : e₁.obj ⟶ Z) (hp : p₁ = p₂)
                (h₁ : (I.faceSieve (φ.eval e₁)).arrows p₁.unop)
                (h₂ : (I.faceSieve (φ.eval e₁)).arrows p₂.unop)
                (hEq : faceTrueEl φ (elemRestrict e₁ p₁)
                    (faceSieve_restrict_eq_top φ e₁ p₁ h₁) =
                  faceTrueEl φ (elemRestrict e₁ p₂)
                    (faceSieve_restrict_eq_top φ e₁ p₂ h₂)),
                T.map (eqToHom hEq) (g.part.val p₁ h₁) = g.part.val p₂ h₂ := by
              rintro p₁ _ rfl _ _ _
              rw [eqToHom_refl, map_id_apply]
            exact hcast _ _ (Category.assoc h.hom f k) _ _ hE }
      compat := fun {Y} f hf ↦ by
        have hf' := faceSieve_pullback_mem φ h f hf
        have hwn := NatTrans.naturality_apply w
          (faceTrueHom φ (homRestrictShift h f)
            (faceSieve_restrict_eq_top φ e₁ _ hf') (faceSieve_restrict_eq_top φ e₂ _ hf))
          (g.part.val (h.hom ≫ f) hf')
        rw [substTy_map_eq] at hwn
        refine hwn.trans ?_
        rw [g.compat (h.hom ≫ f) hf']
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change (h.hom ≫ f) ≫ 𝟙 Y = h.hom ≫ f; simp) g.base }
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun g ↦ by
    apply GluePrimeElem.ext
    · exact map_id_apply A g.base
    · apply PartialFaceElem.ext
      funext Y f hf
      have hcast : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
          (h₁ : (I.faceSieve (φ.eval e)).arrows k₁.unop)
          (h₂ : (I.faceSieve (φ.eval e)).arrows k₂.unop)
          (m : faceTrueEl φ (elemRestrict e k₁) (faceSieve_restrict_eq_top φ e k₁ h₁) ⟶
            faceTrueEl φ (elemRestrict e k₂) (faceSieve_restrict_eq_top φ e k₂ h₂))
          (hm : m.hom = 𝟙 Y),
          T.map m (g.part.val k₁ h₁) = g.part.val k₂ h₂ := by
        rintro k₁ _ rfl _ _ m hm
        have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
        rw [this, map_id_apply]
      exact hcast (𝟙 e.obj ≫ f) f (Category.id_comp f) _ hf _ rfl
  map_comp {e₁ e₂ e₃} h₁ h₂ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun g ↦ by
    apply GluePrimeElem.ext
    · exact map_comp_apply A h₁ h₂ g.base
    · apply PartialFaceElem.ext
      funext Y f hf
      have hcast : ∀ (k₁ k₂ : e₁.obj ⟶ Y) (hk : k₁ = k₂)
          (h₁' : (I.faceSieve (φ.eval e₁)).arrows k₁.unop)
          (h₂' : (I.faceSieve (φ.eval e₁)).arrows k₂.unop)
          (m₁ : faceTrueEl φ (elemRestrict e₁ k₁) (faceSieve_restrict_eq_top φ e₁ k₁ h₁') ⟶
            faceTrueEl φ (elemRestrict e₃ f) (faceSieve_restrict_eq_top φ e₃ f hf))
          (m₂ : faceTrueEl φ (elemRestrict e₁ k₂) (faceSieve_restrict_eq_top φ e₁ k₂ h₂') ⟶
            faceTrueEl φ (elemRestrict e₃ f) (faceSieve_restrict_eq_top φ e₃ f hf))
          (hm : m₁.hom = m₂.hom),
          T.map m₁ (g.part.val k₁ h₁') = T.map m₂ (g.part.val k₂ h₂') := by
        rintro k₁ _ rfl _ _ m₁ m₂ hm
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm
        rw [this]
      change T.map (faceTrueHom φ (homRestrictShift (h₁ ≫ h₂) f) _ _) _ =
        T.map (faceTrueHom φ (homRestrictShift h₂ f) _ _)
          (T.map (faceTrueHom φ (homRestrictShift h₁ (h₂.hom ≫ f)) _ _) _)
      refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
      exact hcast ((h₁ ≫ h₂).hom ≫ f) (h₁.hom ≫ (h₂.hom ≫ f)) (Category.assoc h₁.hom h₂.hom f)
        _ _ _ _ (by change 𝟙 Y = 𝟙 Y ≫ 𝟙 Y; simp)

/-- Base projection of the restriction map on `gluePrimeTy`. -/
theorem gluePrimeTy_map_base {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {φ : PshTm Γ (faceTy I Γ)}
    {T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ))}
    {A : PshTy.{u, v, w, max u v w₁} Γ}
    {w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (g : (gluePrimeTy φ T A w).obj e₁) :
    ((gluePrimeTy φ T A w).map h g).base = A.map h g.base :=
  rfl

/-- Partial-element projection of the restriction map on `gluePrimeTy`. -/
theorem gluePrimeTy_map_part {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {φ : PshTm Γ (faceTy I Γ)}
    {T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ))}
    {A : PshTy.{u, v, w, max u v w₁} Γ}
    {w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (g : (gluePrimeTy φ T A w).obj e₁)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (hf : (I.faceSieve (φ.eval e₂)).arrows f.unop) :
    ((gluePrimeTy φ T A w).map h g).part.val f hf =
      T.map (faceTrueHom φ (homRestrictShift h f) _ _)
        (g.part.val (h.hom ≫ f) (faceSieve_pullback_mem φ h f hf)) :=
  rfl

/-- Section 3.2 (line 912): `Γ, [φ] ⊢ T ≅ Glue'_Γ(φ, T, A, w)`. -/
def gluePrimeIsoOfIsTrue {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A) :
    T ≅ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) (gluePrimeTy φ T A w) where
  hom :=
    { app := fun e ↦ TypeCat.ofHom fun x ↦
        let eΓ := (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e
        { base := w.app e x
          part :=
            { val := fun f hf ↦
                T.map (faceTrueHom φ (homRestrict eΓ f) (faceProj_isTop φ e) _) x
              natural := fun f g hf ↦ by
                refine (map_comp_apply T _ _ _).symm.trans ?_
                exact map_eq_of_hom_eq T rfl x }
          compat := fun {Y} f hf ↦ by
            have hwn := NatTrans.naturality_apply w
              (faceTrueHom φ (homRestrict eΓ f) (faceProj_isTop φ e)
                (faceSieve_restrict_eq_top φ eΓ f hf)) x
            exact hwn }
      naturality := fun {e₁ e₂} h ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        apply GluePrimeElem.ext
        · exact NatTrans.naturality_apply w h x
        · apply PartialFaceElem.ext
          funext Y f hf
          refine ((map_comp_apply T _ _ _).symm.trans ?_).trans (map_comp_apply T _ _ _)
          exact map_eq_of_hom_eq T (by change h.hom ≫ f = (h.hom ≫ f) ≫ 𝟙 Y; simp) x }
  inv :=
    { app := fun e ↦ TypeCat.ofHom fun g ↦
        let eΓ := (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e
        have hmem : (I.faceSieve (φ.eval eΓ)).arrows (𝟙 e.obj.unop) := by
          rw [faceProj_isTop φ e]; trivial
        let mId : elemRestrict eΓ (𝟙 e.obj) ⟶ eΓ :=
          elHom (𝟙 e.obj) (by
            change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val.1) = e.val.1
            rw [map_id_apply, map_id_apply])
        T.map (faceTrueHom φ mId (faceSieve_restrict_eq_top φ eΓ (𝟙 e.obj) hmem)
            (faceProj_isTop φ e))
          (g.part.val (𝟙 e.obj) hmem)
      naturality := fun {e₁ e₂} h ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun g ↦ by
        let e₁Γ := (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e₁
        let e₂Γ := (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e₂
        have hmem₁ : (I.faceSieve (φ.eval e₁Γ)).arrows (𝟙 e₁.obj.unop) := by
          rw [faceProj_isTop φ e₁]; trivial
        have hmem₂ : (I.faceSieve (φ.eval e₂Γ)).arrows (𝟙 e₂.obj.unop) := by
          rw [faceProj_isTop φ e₂]; trivial
        have hnatg := g.part.natural (𝟙 e₁.obj) h.hom hmem₁
        let mId₂ : elemRestrict e₂Γ (𝟙 e₂.obj) ⟶ e₂Γ :=
          elHom (𝟙 e₂.obj) (by
            change Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₂.obj) e₂.val.1) = e₂.val.1
            rw [map_id_apply, map_id_apply])
        refine ((map_comp_apply T _ _ _).symm.trans ?_).trans (map_comp_apply T _ _ _)
        have hcast : ∀ (k₁ k₂ : e₁.obj ⟶ e₂.obj) (hk : k₁ = k₂)
            (h₁ : (I.faceSieve (φ.eval e₁Γ)).arrows k₁.unop)
            (h₂ : (I.faceSieve (φ.eval e₁Γ)).arrows k₂.unop)
            (m₁ : faceTrueEl φ (elemRestrict e₁Γ k₁)
                (faceSieve_restrict_eq_top φ e₁Γ k₁ h₁) ⟶ e₂)
            (m₂ : faceTrueEl φ (elemRestrict e₁Γ k₂)
                (faceSieve_restrict_eq_top φ e₁Γ k₂ h₂) ⟶ e₂)
            (hm : m₁.hom = m₂.hom),
            T.map m₁ (g.part.val k₁ h₁) = T.map m₂ (g.part.val k₂ h₂) := by
          rintro k₁ _ rfl _ _ m₁ m₂ hm
          have : m₁ = m₂ := Functor.Elements.Hom.ext hm
          rw [this]
        let h12 : elemRestrict e₁Γ (𝟙 e₁.obj ≫ h.hom) ⟶ e₂Γ :=
          elHom (𝟙 e₂.obj) (by
            change Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val.1) = e₂.val.1
            rw [map_id_apply, Category.id_comp]
            exact congrArg Sigma.fst h.map_val)
        have ha₁ : (I.faceSieve (φ.eval e₁Γ)).arrows (h.hom ≫ 𝟙 e₂.obj).unop := by
          rw [faceProj_isTop φ e₁]; trivial
        have ha₂ : (I.faceSieve (φ.eval e₁Γ)).arrows (𝟙 e₁.obj ≫ h.hom).unop := by
          rw [faceProj_isTop φ e₁]; trivial
        have hstep := hcast (h.hom ≫ 𝟙 e₂.obj) (𝟙 e₁.obj ≫ h.hom) (by simp) ha₁ ha₂
          (faceTrueHom φ (homRestrictShift ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.map h)
            (𝟙 e₂.obj)) (faceSieve_restrict_eq_top φ e₁Γ _ ha₁)
            (faceSieve_restrict_eq_top φ e₂Γ (𝟙 e₂.obj) hmem₂) ≫
            faceTrueHom φ mId₂ (faceSieve_restrict_eq_top φ e₂Γ (𝟙 e₂.obj) hmem₂)
              (faceProj_isTop φ e₂))
          (faceTrueHom φ h12 (faceSieve_restrict_eq_top φ e₁Γ _ ha₂) (faceProj_isTop φ e₂))
          (Category.id_comp (𝟙 e₂.obj))
        refine hstep.trans ?_
        rw [← hnatg]
        refine (map_comp_apply T _ _ _).symm.trans ?_
        exact map_eq_of_hom_eq T ((Category.comp_id h.hom).trans (Category.id_comp h.hom).symm) _ }
  hom_inv_id := NatTrans.ext <| funext fun e ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      change T.map _ (T.map _ x) = x
      refine (map_comp_apply T _ _ _).symm.trans ?_
      refine (map_eq_of_hom_eq T (m₂ := 𝟙 e)
        (by change 𝟙 e.obj ≫ 𝟙 e.obj = 𝟙 e.obj; simp) x).trans ?_
      exact map_id_apply T x
  inv_hom_id := NatTrans.ext <| funext fun e ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun g ↦ by
      let eΓ := (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e
      have hmem : (I.faceSieve (φ.eval eΓ)).arrows (𝟙 e.obj.unop) := by
        rw [faceProj_isTop φ e]; trivial
      let mId : elemRestrict eΓ (𝟙 e.obj) ⟶ eΓ :=
        elHom (𝟙 e.obj) (by
          change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val.1) = e.val.1
          rw [map_id_apply, map_id_apply])
      apply GluePrimeElem.ext
      · have hwn := NatTrans.naturality_apply w
          (faceTrueHom φ mId (faceSieve_restrict_eq_top φ eΓ (𝟙 e.obj) hmem)
            (faceProj_isTop φ e))
          (g.part.val (𝟙 e.obj) hmem)
        refine hwn.trans ?_
        rw [g.compat (𝟙 e.obj) hmem]
        refine (map_comp_apply A _ _ _).symm.trans ?_
        exact (map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ 𝟙 e.obj = 𝟙 e.obj; simp) g.base).trans
          (map_id_apply A g.base)
      · apply PartialFaceElem.ext
        funext Y f hf
        have hnatg := g.part.natural (𝟙 e.obj) f hmem
        have hcast : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
            (h₁ : (I.faceSieve (φ.eval eΓ)).arrows k₁.unop)
            (h₂ : (I.faceSieve (φ.eval eΓ)).arrows k₂.unop)
            (m : faceTrueEl φ (elemRestrict eΓ k₁) (faceSieve_restrict_eq_top φ eΓ k₁ h₁) ⟶
              faceTrueEl φ (elemRestrict eΓ k₂) (faceSieve_restrict_eq_top φ eΓ k₂ h₂))
            (hm : m.hom = 𝟙 Y),
            T.map m (g.part.val k₁ h₁) = g.part.val k₂ h₂ := by
          rintro k₁ _ rfl _ _ m hm
          have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
          rw [this, map_id_apply]
        have h1f : (I.faceSieve (φ.eval eΓ)).arrows (𝟙 e.obj ≫ f).unop := by
          rw [faceProj_isTop φ e]; trivial
        have hstep := hcast (𝟙 e.obj ≫ f) f (Category.id_comp f) h1f hf
          (faceTrueHom φ (elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (Γ.map (𝟙 e.obj ≫ f) e.val.1) = Γ.map f e.val.1
            rw [map_id_apply, Category.id_comp]))
            (faceSieve_restrict_eq_top φ eΓ (𝟙 e.obj ≫ f) h1f)
            (faceSieve_restrict_eq_top φ eΓ f hf)) rfl
        refine (?_ : _ = _).trans hstep
        rw [← hnatg]
        refine ((map_comp_apply T _ _ _).symm.trans ?_).trans (map_comp_apply T _ _ _)
        exact map_eq_of_hom_eq T (by change 𝟙 e.obj ≫ f = f ≫ 𝟙 Y; simp) _

/-- The strictified glueing type `Glue [φ ↦ (T, w)] A` (Section 3.2, lines 907–915). -/
noncomputable def glueTy {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A) :
    PshTy.{u, v, w, max u v w₁} Γ :=
  strictifyTy φ T (gluePrimeTy φ T A w) (gluePrimeIsoOfIsTrue φ T A w)

/-- Strict equality `Glue [φ ↦ (T, w)] A = T` on `[φ]` (Section 3.2, lines 913–915). -/
theorem substTy_glueTy_eq {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A) :
    substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) (glueTy φ T A w) = T :=
  substTy_strictifyTy_eq φ T (gluePrimeTy φ T A w) (gluePrimeIsoOfIsTrue φ T A w)

/-- Global isomorphism `Glue [φ ↦ (T, w)] A ≅ Glue'_Γ(φ, T, A, w)`. -/
noncomputable def glueTyIsoGluePrime {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A) :
    glueTy φ T A w ≅ gluePrimeTy φ T A w :=
  strictifyTyIso φ T (gluePrimeTy φ T A w) (gluePrimeIsoOfIsTrue φ T A w)

/-- Evaluation of `(gluePrimeIsoOfIsTrue φ T A w).inv` on a `GluePrimeElem`. -/
theorem gluePrimeIsoOfIsTrue_inv_apply {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
    (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements)
    (g : (gluePrimeTy φ T A w).obj ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)) :
    (gluePrimeIsoOfIsTrue φ T A w).inv.app e g =
      T.map (faceTrueHom φ
        (elHom (𝟙 e.obj) (by
          change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val.1) = e.val.1
          rw [map_id_apply, map_id_apply]) :
            elemRestrict ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e) (𝟙 e.obj) ⟶
              (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)
        (faceSieve_restrict_eq_top φ ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)
          (𝟙 e.obj) (by rw [faceProj_isTop φ e]; trivial)) (faceProj_isTop φ e))
        (g.part.val (𝟙 e.obj) (by rw [faceProj_isTop φ e]; trivial)) := by
  rfl

/-- Base projection of `(gluePrimeIsoOfIsTrue φ T A w).hom`. -/
theorem gluePrimeIsoOfIsTrue_hom_base {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
    (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements) (t : T.obj e) :
    ((gluePrimeIsoOfIsTrue φ T A w).hom.app e t).base = w.app e t := by
  rfl

/-- Partial-element projection of `(gluePrimeIsoOfIsTrue φ T A w).hom`. -/
theorem gluePrimeIsoOfIsTrue_hom_part {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
    (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements) (t : T.obj e)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y)
    (hf : (I.faceSieve (φ.eval ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e))).arrows
      f.unop) :
    ((gluePrimeIsoOfIsTrue φ T A w).hom.app e t).part.val f hf =
      T.map (faceTrueHom φ (homRestrict ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e) f)
        (faceProj_isTop φ e)
        (faceSieve_restrict_eq_top φ ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)
          f hf)) t := by
  rfl

/-- On `[φ]`, `(glueTyIsoGluePrime φ T A w).hom` agrees with
`(gluePrimeIsoOfIsTrue φ T A w).hom`. -/
theorem glueTyIsoGluePrime_hom_on_face {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
    (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements)
    (x : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) (glueTy φ T A w)).obj e) :
    (glueTyIsoGluePrime φ T A w).hom.app ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)
        x =
      (gluePrimeIsoOfIsTrue φ T A w).hom.app e (cast (congrArg (fun F : PshTy _ ↦ F.obj e)
        (substTy_glueTy_eq φ T A w)) x) :=
  strictifyTyIso_hom_on_face φ T (gluePrimeTy φ T A w) (gluePrimeIsoOfIsTrue φ T A w) e x

/-- On `[φ]`, `(glueTyIsoGluePrime φ T A w).inv` agrees with
`(gluePrimeIsoOfIsTrue φ T A w).inv`. -/
theorem glueTyIsoGluePrime_inv_on_face {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    (φ : PshTm Γ (faceTy I Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
    (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements)
    (y : (gluePrimeTy φ T A w).obj ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e)) :
    HEq ((glueTyIsoGluePrime φ T A w).inv.app
        ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e) y)
      ((gluePrimeIsoOfIsTrue φ T A w).inv.app e y) :=
  strictifyTyIso_inv_on_face φ T (gluePrimeTy φ T A w) (gluePrimeIsoOfIsTrue φ T A w) e y

end Glueing

/-! ### Pointwise Paths and Cubical Equivalence Structure -/

section EquivStructure

variable {B : Type u} [Category.{v} B]

/-- A path in the fiber of `A` at stage `e : Γ.Elements` from `a₀` to `a₁`. -/
@[ext]
structure FiberPath (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, w} B}
    (A : PshTy.{u, v, w, w₁} Γ) (e : Γ.Elements) (a₀ a₁ : A.obj e) where
  /-- Value along `f : e.obj ⟶ Y` at `r : I(Y)`. -/
  atI : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y), I.carrier.obj Y → A.obj (elemRestrict e f)
  /-- Naturality in `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z) (r : I.carrier.obj Y),
    A.map (homRestrictComp e f g) (atI f r) = atI (f ≫ g) (I.carrier.map g r)
  /-- Left endpoint `atI f ⊥ = a₀|_f`. -/
  at_zero : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y), atI f ⊥ = A.map (homRestrict e f) a₀
  /-- Right endpoint `atI f ⊤ = a₁|_f`. -/
  at_one : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y), atI f ⊤ = A.map (homRestrict e f) a₁

/-- Constant (reflexivity) fiber path at `a : A.obj e`. -/
@[expose]
def FiberPath.refl {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} {e : Γ.Elements} (a : A.obj e) :
    FiberPath I A e a a where
  atI f _ := A.map (homRestrict e f) a
  natural f g _ := by
    rw [← map_comp_apply A]
    exact map_eq_of_hom_eq A (by
      rw [Functor.Elements.comp_hom, homRestrict_hom, homRestrictComp_hom, homRestrict_hom]) a
  at_zero _ := rfl
  at_one _ := rfl

/-- Restriction of a fiber path along `h : e₁ ⟶ e₂`. -/
@[expose]
def FiberPath.restrict {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {a₀ a₁ : A.obj e₁} (p : FiberPath I A e₁ a₀ a₁) :
    FiberPath I A e₂ (A.map h a₀) (A.map h a₁) where
  atI f r := A.map (homRestrictShift h f) (p.atI (h.hom ≫ f) r)
  natural {Y Z} f g r := by
    refine (map_comp_apply A _ _ _).symm.trans ?_
    have he : ∀ (k₁ k₂ : e₁.obj ⟶ Z) (hk : k₁ = k₂)
        (m₁ : elemRestrict e₁ k₁ ⟶ elemRestrict e₂ (f ≫ g))
        (m₂ : elemRestrict e₁ k₂ ⟶ elemRestrict e₂ (f ≫ g)) (hm : m₁.hom = m₂.hom),
        A.map m₁ (p.atI k₁ (I.carrier.map g r)) = A.map m₂ (p.atI k₂ (I.carrier.map g r)) := by
      rintro k₁ _ rfl m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    have hstep := he ((h.hom ≫ f) ≫ g) (h.hom ≫ (f ≫ g)) (Category.assoc h.hom f g)
      (elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map ((h.hom ≫ f) ≫ g) e₁.val) = Γ.map (f ≫ g) e₂.val
        rw [map_id_apply, Category.assoc, map_comp_apply Γ, h.map_val]))
      (homRestrictShift h (f ≫ g)) rfl
    rw [← p.natural (h.hom ≫ f) g r] at hstep
    refine (?_ : _ = _).trans hstep
    refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change 𝟙 Y ≫ g = g ≫ 𝟙 Z; simp) _
  at_zero f := by
    rw [p.at_zero (h.hom ≫ f), ← map_comp_apply A, ← map_comp_apply A]
    exact map_eq_of_hom_eq A (by change (h.hom ≫ f) ≫ 𝟙 _ = h.hom ≫ f; simp) a₀
  at_one f := by
    rw [p.at_one (h.hom ≫ f), ← map_comp_apply A, ← map_comp_apply A]
    exact map_eq_of_hom_eq A (by change (h.hom ≫ f) ≫ 𝟙 _ = h.hom ≫ f; simp) a₁

/-- A partial element of `T` defined over a face `χ` at stage `e : Γ.Elements`. -/
@[ext]
structure PartialPoint (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, w} B}
    (T : PshTy.{u, v, w, w₁} Γ) (e : Γ.Elements) (χ : I.facePresheaf.obj e.obj) where
  /-- Value on `f : e.obj ⟶ Y` in `χ`. -/
  val : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y), (I.faceSieve χ).arrows f.unop →
    T.obj (elemRestrict e f)
  /-- Naturality in `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z)
    (hf : (I.faceSieve χ).arrows f.unop),
    T.map (homRestrictComp e f g) (val f hf) =
      val (f ≫ g) ((I.faceSieve χ).downward_closed hf g.unop)

/-- Restriction of a `PartialPoint` along `h : e₁ ⟶ e₂`. -/
@[expose]
def PartialPoint.restrict {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {T : PshTy.{u, v, w, w₁} Γ} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {χ : I.facePresheaf.obj e₁.obj} (t : PartialPoint I T e₁ χ) :
    PartialPoint I T e₂ (I.facePresheaf.map h.hom χ) where
  val f hf := T.map (homRestrictShift h f) (t.val (h.hom ≫ f) hf)
  natural {Y Z} f g hf := by
    refine (map_comp_apply T _ _ _).symm.trans ?_
    have hf' : (I.faceSieve χ).arrows (h.hom ≫ f).unop := hf
    have hnat := t.natural (h.hom ≫ f) g hf'
    have hfg1 : (I.faceSieve χ).arrows ((h.hom ≫ f) ≫ g).unop :=
      (I.faceSieve χ).downward_closed hf' g.unop
    have hfg2 : (I.faceSieve χ).arrows (h.hom ≫ (f ≫ g)).unop := by
      rw [← Category.assoc]; exact hfg1
    have he : ∀ (k₁ k₂ : e₁.obj ⟶ Z) (hk : k₁ = k₂)
        (h₁ : (I.faceSieve χ).arrows k₁.unop) (h₂ : (I.faceSieve χ).arrows k₂.unop)
        (m₁ : elemRestrict e₁ k₁ ⟶ elemRestrict e₂ (f ≫ g))
        (m₂ : elemRestrict e₁ k₂ ⟶ elemRestrict e₂ (f ≫ g)) (hm : m₁.hom = m₂.hom),
        T.map m₁ (t.val k₁ h₁) = T.map m₂ (t.val k₂ h₂) := by
      rintro k₁ _ rfl _ _ m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    have hstep := he ((h.hom ≫ f) ≫ g) (h.hom ≫ (f ≫ g)) (Category.assoc h.hom f g) hfg1 hfg2
      (elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map ((h.hom ≫ f) ≫ g) e₁.val) = Γ.map (f ≫ g) e₂.val
        rw [map_id_apply, Category.assoc, map_comp_apply Γ, h.map_val]))
      (homRestrictShift h (f ≫ g)) rfl
    rw [← hnat] at hstep
    refine (?_ : _ = _).trans hstep
    refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
    exact map_eq_of_hom_eq T (by change 𝟙 Y ≫ g = g ≫ 𝟙 Z; simp) _

/-- Evaluation of a restricted `PartialPoint`. -/
theorem PartialPoint.restrict_val {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {T : PshTy.{u, v, w, w₁} Γ} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {χ : I.facePresheaf.obj e₁.obj} (t : PartialPoint I T e₁ χ)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (hf : (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows f.unop) :
    (t.restrict h).val f hf = T.map (homRestrictShift h f) (t.val (h.hom ≫ f) hf) :=
  rfl

/-- A partial fiber path in `A` over `χ` from `w(t)` to `a`. -/
@[ext]
structure PartialFiberPath (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, w} B}
    {T A : PshTy.{u, v, w, w₁} Γ} (w : T ⟶ A) (e : Γ.Elements)
    (a : A.obj e) (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I T e χ) where
  /-- Fiber path at each `f ∈ χ` from `w(t f)` to `a|_f`. -/
  path : ∀ {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop),
    FiberPath I A (elemRestrict e f) (w.app _ (t.val f hf)) (A.map (homRestrict e f) a)
  /-- Naturality in `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z)
    (hf : (I.faceSieve χ).arrows f.unop) {W : Bᵒᵖ} (k : Z ⟶ W) (r : I.carrier.obj W),
    A.map (homRestrictShift (homRestrictComp e f g) k) ((path f hf).atI (g ≫ k) r) =
      (path (f ≫ g) ((I.faceSieve χ).downward_closed hf g.unop)).atI k r

/-- Auxiliary shift morphism for restricting a `PartialFiberPath`. -/
@[expose]
def partialFiberPathShift {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y Z : Bᵒᵖ} (f : e₂.obj ⟶ Y) (k : Y ⟶ Z) :
    elemRestrict (elemRestrict e₁ (h.hom ≫ f)) k ⟶ elemRestrict (elemRestrict e₂ f) k :=
  elHom (𝟙 Z) (by
    change Γ.map (𝟙 Z) (Γ.map k (Γ.map (h.hom ≫ f) e₁.val)) = Γ.map k (Γ.map f e₂.val)
    rw [map_id_apply, map_comp_apply Γ, h.map_val])

/-- Underlying base morphism of `partialFiberPathShift`. -/
theorem partialFiberPathShift_hom {Γ : PshCtx.{u, v, w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {Y Z : Bᵒᵖ} (f : e₂.obj ⟶ Y) (k : Y ⟶ Z) :
    (partialFiberPathShift h f k).hom = 𝟙 Z :=
  rfl

/-- Restriction of a `PartialFiberPath` along `h : e₁ ⟶ e₂`. -/
@[expose]
def PartialFiberPath.restrict {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {T A : PshTy.{u, v, w, w₁} Γ} {w : T ⟶ A} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    {a : A.obj e₁} {χ : I.facePresheaf.obj e₁.obj} {t : PartialPoint I T e₁ χ}
    (p : PartialFiberPath I w e₁ a χ t) :
    PartialFiberPath I w e₂ (A.map h a) (I.facePresheaf.map h.hom χ) (t.restrict h) where
  path {Y} f hf :=
    let hf' : (I.faceSieve χ).arrows (h.hom ≫ f).unop := hf
    { atI := fun k r ↦
        A.map (partialFiberPathShift h f k) ((p.path (h.hom ≫ f) hf').atI k r)
      natural := fun {Z W} k l r ↦ by
        refine (map_comp_apply A _ _ _).symm.trans ?_
        rw [← (p.path (h.hom ≫ f) hf').natural k l r]
        refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change 𝟙 Z ≫ l = l ≫ 𝟙 W; simp) _
      at_zero := fun {Z} k ↦ by
        rw [(p.path (h.hom ≫ f) hf').at_zero k]
        refine (map_comp_apply A _ _ _).symm.trans ?_
        have hwn := NatTrans.naturality_apply w (homRestrictShift h f) (t.val (h.hom ≫ f) hf')
        refine (?_ : _ = _).trans (congrArg (A.map (homRestrict (elemRestrict e₂ f) k)) hwn.symm)
        refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change k ≫ 𝟙 Z = 𝟙 Y ≫ k; simp) _
      at_one := fun {Z} k ↦ by
        rw [(p.path (h.hom ≫ f) hf').at_one k]
        refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)).trans
          ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
        exact map_eq_of_hom_eq A (by change (h.hom ≫ f) ≫ k ≫ 𝟙 Z = (h.hom ≫ f) ≫ k; simp) a }
  natural {Y Z} f g hf {W} k r := by
    dsimp only
    refine (map_comp_apply A _ _ _).symm.trans ?_
    have hf' : (I.faceSieve χ).arrows (h.hom ≫ f).unop := hf
    have hpn := p.natural (h.hom ≫ f) g hf' k r
    have hfg1 : (I.faceSieve χ).arrows ((h.hom ≫ f) ≫ g).unop :=
      (I.faceSieve χ).downward_closed hf' g.unop
    have hfg2 : (I.faceSieve χ).arrows (h.hom ≫ (f ≫ g)).unop := by
      rw [← Category.assoc]; exact hfg1
    have he : ∀ (q₁ q₂ : e₁.obj ⟶ Z) (hq : q₁ = q₂)
        (h₁ : (I.faceSieve χ).arrows q₁.unop) (h₂ : (I.faceSieve χ).arrows q₂.unop)
        (m₁ : elemRestrict (elemRestrict e₁ q₁) k ⟶ elemRestrict (elemRestrict e₂ (f ≫ g)) k)
        (m₂ : elemRestrict (elemRestrict e₁ q₂) k ⟶ elemRestrict (elemRestrict e₂ (f ≫ g)) k)
        (hm : m₁.hom = m₂.hom),
        A.map m₁ ((p.path q₁ h₁).atI k r) = A.map m₂ ((p.path q₂ h₂).atI k r) := by
      rintro q₁ _ rfl _ _ m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    have hstep := he ((h.hom ≫ f) ≫ g) (h.hom ≫ (f ≫ g)) (Category.assoc h.hom f g) hfg1 hfg2
      (elHom (𝟙 W) (by
        change Γ.map (𝟙 W) (Γ.map k (Γ.map ((h.hom ≫ f) ≫ g) e₁.val)) =
          Γ.map k (Γ.map (f ≫ g) e₂.val)
        rw [map_id_apply, Category.assoc, map_comp_apply Γ, h.map_val]))
      (partialFiberPathShift h (f ≫ g) k) rfl
    rw [← hpn] at hstep
    refine (?_ : _ = _).trans hstep
    refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change 𝟙 W ≫ 𝟙 W = 𝟙 W ≫ 𝟙 W; rfl) _

/-- Evaluation of a restricted `PartialFiberPath`. -/
theorem PartialFiberPath.restrict_path_atI {I : InternalDeMorganAlgebra B}
    {Γ : PshCtx.{u, v, w} B} {T A : PshTy.{u, v, w, w₁} Γ} {w : T ⟶ A}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) {a : A.obj e₁} {χ : I.facePresheaf.obj e₁.obj}
    {t : PartialPoint I T e₁ χ} (p : PartialFiberPath I w e₁ a χ t)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (hf : (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows f.unop)
    {Z : Bᵒᵖ} (k : Y ⟶ Z) (r : I.carrier.obj Z) :
    ((p.restrict h).path f hf).atI k r =
      A.map (partialFiberPathShift h f k) ((p.path (h.hom ≫ f) hf).atI k r) :=
  rfl

/-- Cubical equivalence (contractible-fiber) structure on a map `w : T ⟶ A` of presheaf types
(Cohen et al. 2016, §6.1). -/
structure IsEquivMap (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, w} B}
    {T A : PshTy.{u, v, w, w₁} Γ} (w : T ⟶ A) where
  /-- Fiber preimage `t' : T(e)` extending `t` on `χ`. -/
  preimage : ∀ {e : Γ.Elements} (a : A.obj e) (χ : I.facePresheaf.obj e.obj)
    (t : PartialPoint I T e χ), PartialFiberPath I w e a χ t → T.obj e
  /-- Witnessing path `w(t') = a` extending `p` on `χ`. -/
  path : ∀ {e : Γ.Elements} (a : A.obj e) (χ : I.facePresheaf.obj e.obj)
    (t : PartialPoint I T e χ) (p : PartialFiberPath I w e a χ t),
    FiberPath I A e (w.app e (preimage a χ t p)) a
  /-- Agreement of `preimage` on `χ`. -/
  preimage_face : ∀ {e : Γ.Elements} (a : A.obj e) (χ : I.facePresheaf.obj e.obj)
    (t : PartialPoint I T e χ) (p : PartialFiberPath I w e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop),
    T.map (homRestrict e f) (preimage a χ t p) = t.val f hf
  /-- Agreement of `path` on `χ`. -/
  path_face : ∀ {e : Γ.Elements} (a : A.obj e) (χ : I.facePresheaf.obj e.obj)
    (t : PartialPoint I T e χ) (p : PartialFiberPath I w e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop)
    {Z : Bᵒᵖ} (g : Y ⟶ Z) (r : I.carrier.obj Z),
    A.map (homRestrictShift (homRestrict e f) g) ((path a χ t p).atI (f ≫ g) r) =
      (p.path f hf).atI g r
  /-- Naturality of `preimage` along `h : e₁ ⟶ e₂`. -/
  preimage_natural : ∀ {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (a : A.obj e₁)
    (χ : I.facePresheaf.obj e₁.obj) (t : PartialPoint I T e₁ χ)
    (p : PartialFiberPath I w e₁ a χ t),
    T.map h (preimage a χ t p) =
      preimage (A.map h a) (I.facePresheaf.map h.hom χ) (t.restrict h) (p.restrict h)
  /-- Naturality of `path` along `h : e₁ ⟶ e₂`. -/
  path_natural : ∀ {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (a : A.obj e₁)
    (χ : I.facePresheaf.obj e₁.obj) (t : PartialPoint I T e₁ χ)
    (p : PartialFiberPath I w e₁ a χ t)
    {Z : Bᵒᵖ} (g : e₂.obj ⟶ Z) (r : I.carrier.obj Z),
    A.map (homRestrictShift h g) ((path a χ t p).atI (h.hom ≫ g) r) =
      (path (A.map h a) (I.facePresheaf.map h.hom χ) (t.restrict h) (p.restrict h)).atI g r

end EquivStructure

end Papers.arxiv_1606_05223
