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

public import Papers.arxiv_1606_05223.Universe

/-!
# Fibrancy of Glueing Types — Steps 1 and 2 (Cohen et al. 2016, §6.2)

This module supplies the helper constructions (`constCtxPath`, `faceSup`, `forallAlongPath`) and
Steps 1 and 2 of the four-step Kan composition algorithm for `Glue'_Γ(φ, T, A, w)` in
`widehat(Cube × D)` (Section 3.2, lines 917–918 of Birkedal et al., `arXiv:1606.05223`).

## Main definitions

- `constCtxPath`, `homRestrictIdInv`, `faceSup`, `forallAlongPath`.
- `glueStep1Path`, `glueStep1Line`, `glueStep1Base`, `glueStep1Fill`, `glueStep1Comp`.
- `glueStep2Val`, `glueStep2Line`, `glueStep2Comp`.

## Main results

- `forallAlongPath_natural`, `forallAlongPath_mem_eval_top`,
  `forallAlongPath_eq_top_of_path_in_face`.
- `glueStep1Fill_natural`, `glueStep1Comp_natural`, `glueStep2Comp_natural`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w w₁

/-- Local De Morgan algebra instance on the internal interval `I`. -/
local instance instDeMorganAlgebraGlueSteps {B : Type u} [Category.{v} B]
    (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) : DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

/-! ### Constant Paths and Face Quantifiers along Paths -/

section GlueFibHelpers

variable {B : Type u} [Category.{v} B]

/-- Constant context path `r ↦ e` at stage `e : Γ.Elements`. -/
@[expose]
def constCtxPath (I : InternalDeMorganAlgebra B) {Γ : PshCtx.{u, v, w} B} (e : Γ.Elements) :
    CtxPath I Γ e.obj where
  atI f _ := Γ.map f e.val
  natural f g _ := (map_comp_apply Γ f g e.val).symm

/-- Canonical isomorphism morphism `elemRestrict e (𝟙 e.obj) ⟶ e`. -/
@[expose]
def homRestrictIdInv {Γ : PshCtx.{u, v, w} B} (e : Γ.Elements) :
    elemRestrict e (𝟙 e.obj) ⟶ e :=
  elHom (𝟙 e.obj) (by
    change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
    rw [map_id_apply, map_id_apply])

variable {D : Type u} [Category.{v} D]

/-- Join `χ₁ ⊔ χ₂` of two faces in `productInterval D`. -/
@[expose]
def faceSup (D : Type u) [Category.{v} D] {X : (Cube × D)ᵒᵖ}
    (χ₁ χ₂ : (productInterval D).facePresheaf.obj X) :
    (productInterval D).facePresheaf.obj X :=
  @Max.max _ ((productInterval D).facePresheafDistribLattice
    (productInterval_isDisjunctive D) X).toMax χ₁ χ₂

/-- Restriction preserves `faceSup`. -/
theorem faceSup_map {X Y : (Cube × D)ᵒᵖ} (h : X ⟶ Y)
    (χ₁ χ₂ : (productInterval D).facePresheaf.obj X) :
    (productInterval D).facePresheaf.map h (faceSup D χ₁ χ₂) =
      faceSup D ((productInterval D).facePresheaf.map h χ₁)
        ((productInterval D).facePresheaf.map h χ₂) :=
  Subtype.ext (Sieve.ext fun _ _ ↦ Iff.rfl)

/-- Universal face `δ = ∀ i. φ(γ i)` along a context path `γ` in `widehat(Cube × D)`. -/
@[expose]
def forallAlongPath {Γ : PshCtx.{u, v, w} (Cube × D)}
    (φ : PshTm Γ (faceTy (productInterval D) Γ)) {X : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) Γ X) : (productInterval D).facePresheaf.obj X :=
  (forallFace D).app X (φ.eval (classifyElem γ))

/-- Naturality of `forallAlongPath` under restriction `h : X ⟶ Y`. -/
theorem forallAlongPath_natural {Γ : PshCtx.{u, v, w} (Cube × D)}
    (φ : PshTm Γ (faceTy (productInterval D) Γ)) {X Y : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) Γ X) (h : X ⟶ Y) :
    (productInterval D).facePresheaf.map h (forallAlongPath φ γ) =
      forallAlongPath φ (γ.restrict h) := by
  have hnat := NatTrans.naturality_apply (forallFace D) h (φ.eval (classifyElem γ))
  exact hnat.symm.trans (congrArg ((forallFace D).app Y) (φ.naturality (classifyRestrictHom γ h)))

/-- Whenever `f ∈ ∀ i. φ(γ i)`, `φ` evaluates to `⊤` at `γ.elem f r` for every `r : 𝕀(Y)`. -/
theorem forallAlongPath_mem_eval_top {Γ : PshCtx.{u, v, w} (Cube × D)}
    (φ : PshTm Γ (faceTy (productInterval D) Γ)) {X Y : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) Γ X) (f : X ⟶ Y)
    (hf : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop)
    (r : (productInterval D).carrier.obj Y) :
    (productInterval D).faceSieve (φ.eval (γ.elem f r)) = ⊤ := by
  let a : Y.unop ⟶ (Y.unop.1.extend, Y.unop.2) := (Cube.extHom (𝟙 Y.unop.1) r.down, 𝟙 Y.unop.2)
  let b : (Y.unop.1.extend, Y.unop.2) ⟶ (X.unop.1.extend, X.unop.2) :=
    (Cube.mapExt f.unop.1, f.unop.2)
  let c : Y.unop ⟶ (X.unop.1.extend, X.unop.2) := (Cube.extHom f.unop.1 r.down, f.unop.2)
  have hmem_ext : ((productInterval D).faceSieve (φ.eval (classifyElem γ))).arrows b := hf
  have hfactor : a ≫ b = c := by
    refine Prod.ext ?_ (Category.id_comp f.unop.2)
    change Cube.extHom (𝟙 Y.unop.1) r.down ≫ Cube.mapExt f.unop.1 = Cube.extHom f.unop.1 r.down
    rw [Cube.extHom_comp_mapExt, Category.id_comp]
  have hmem_r : ((productInterval D).faceSieve (φ.eval (classifyElem γ))).arrows c := by
    rw [← hfactor]
    exact ((productInterval D).faceSieve (φ.eval (classifyElem γ))).downward_closed hmem_ext a
  have hm_val : Γ.map (prodOpHom (Cube.extHom f.unop.1 r.down) f.unop.2) (classifyElem γ).val =
      γ.atI f r :=
    congrFun (congrFun (congrFun (congrArg CtxPath.atI (liftYonedaPath_yonedaPath γ)) Y) f) r
  have hnat := congrArg Subtype.val
    (φ.naturality (elHom (prodOpHom (Cube.extHom f.unop.1 r.down) f.unop.2) hm_val :
      classifyElem γ ⟶ γ.elem f r))
  refine Sieve.ext fun Z g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  change (φ.eval (γ.elem f r)).1.arrows g
  rw [← hnat]
  exact ((productInterval D).faceSieve (φ.eval (classifyElem γ))).downward_closed hmem_r g

/-- If a path `γT` lives in `extCtx Γ [φ]`, then `∀ i. φ(π(γT i)) = ⊤`. -/
theorem forallAlongPath_eq_top_of_path_in_face {Γ : PshCtx.{u, v, w} (Cube × D)}
    (φ : PshTm Γ (faceTy (productInterval D) Γ)) {X : (Cube × D)ᵒᵖ}
    (γT : CtxPath (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) X) :
    ((productInterval D).faceSieve
      (forallAlongPath φ (γT.postcomp (projCtx Γ (isTrueTy.{u, v, w, 0} φ))))).arrows
        (𝟙 X.unop) := by
  have htop : (productInterval D).faceSieve
      (φ.eval (classifyElem (γT.postcomp (projCtx Γ (isTrueTy.{u, v, w, 0} φ))))) = ⊤ :=
    (classifyElem γT).val.2.down.down
  change ((productInterval D).faceSieve
    (φ.eval (classifyElem (γT.postcomp (projCtx Γ (isTrueTy.{u, v, w, 0} φ)))))).arrows _
  rw [htop]
  trivial

/-- Extensionality for pairs in `extCtx Γ (isTrueTy φ)`. -/
theorem extPair_isTrue_ext {Γ : PshCtx.{u, v, w} (Cube × D)}
    (φ : PshTm Γ (faceTy (productInterval D) Γ)) {X : (Cube × D)ᵒᵖ} {ρ₁ ρ₂ : Γ.obj X}
    (hρ : ρ₁ = ρ₂)
    (h₁ : (productInterval D).faceSieve (φ.eval (elMk X ρ₁)) = ⊤)
    (h₂ : (productInterval D).faceSieve (φ.eval (elMk X ρ₂)) = ⊤) :
    extPair (isTrueTy.{u, v, w, 0} φ) ρ₁ (ULift.up (PLift.up h₁)) =
      extPair (isTrueTy.{u, v, w, 0} φ) ρ₂ (ULift.up (PLift.up h₂)) := by
  subst hρ; rfl

end GlueFibHelpers

/-! ### Steps 1 and 2 of Kan Composition on `Glue'_Γ(φ, T, A, w)` -/

section GlueSteps12

variable {D : Type u} [Category.{v} D]
variable {Γ : PshCtx.{u, v, w} (Cube × D)}
variable (φ : PshTm Γ (faceTy (productInterval D) Γ))
variable (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
variable (A : PshTy.{u, v, w, max u v w₁} Γ)
variable (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)

/-! #### Step 1: Filling and Composition in `T` over `δ = ∀ i. φ(γ i)` -/

/-- Lift `γ.restrict f` to `extCtx Γ [φ]` whenever `f ∈ ∀ i. φ(γ i)`. -/
@[expose]
def glueStep1Path {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X) (f : X ⟶ Y)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    CtxPath (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) Y where
  atI g r :=
    extPair (isTrueTy.{u, v, w, 0} φ) (γ.atI (f ≫ g) r)
      (ULift.up (PLift.up (forallAlongPath_mem_eval_top φ γ (f ≫ g)
        (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop) r)))
  natural g k r :=
    extPair_isTrue_ext φ
      ((γ.natural (f ≫ g) k r).trans (congrArg (fun q ↦ γ.atI q _) (Category.assoc f g k)))
      _ _

/-- Partial line in `T` lifted from `u : PartialLine (Glue') γ ψ` over `f ∈ ∀ i. φ(γ i)`. -/
def glueStep1Line {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ) (f : X ⟶ Y)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    PartialLine (productInterval D) T (glueStep1Path φ γ f hfδ)
      ((productInterval D).facePresheaf.map f ψ) where
  atI {Z} g r hg :=
    have htop := forallAlongPath_mem_eval_top φ γ (f ≫ g)
      (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop) r
    have hmem : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) r))).arrows (𝟙 Z.unop) := by
      rw [htop]; trivial
    T.map (faceTrueHom φ (homRestrictIdInv (γ.elem (f ≫ g) r))
        (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) r) (𝟙 Z) hmem) htop)
      ((u.atI (f ≫ g) r hg).part.val (𝟙 Z) hmem)
  natural {Z W} g k r hg := by
    have htopZ := forallAlongPath_mem_eval_top φ γ (f ≫ g)
      (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop) r
    have htopW := forallAlongPath_mem_eval_top φ γ (f ≫ (g ≫ k))
      (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (g ≫ k).unop)
      ((productInterval D).carrier.map k r)
    have hmemZ : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) r))).arrows
        (𝟙 Z.unop) := by rw [htopZ]; trivial
    have hfg1 : ((productInterval D).faceSieve ψ).arrows ((f ≫ g) ≫ k).unop :=
      ((productInterval D).faceSieve ψ).downward_closed hg k.unop
    have hfg2 : ((productInterval D).faceSieve ψ).arrows (f ≫ (g ≫ k)).unop := by
      rw [← Category.assoc]; exact hfg1
    have hun := u.natural (f ≫ g) k r hg
    have hcast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
        (h₁ : ((productInterval D).faceSieve ψ).arrows q₁.unop)
        (h₂ : ((productInterval D).faceSieve ψ).arrows q₂.unop)
        (ht₁ : (productInterval D).faceSieve
          (φ.eval (γ.elem q₁ ((productInterval D).carrier.map k r))) = ⊤)
        (ht₂ : (productInterval D).faceSieve
          (φ.eval (γ.elem q₂ ((productInterval D).carrier.map k r))) = ⊤)
        (m₁ : (glueStep1Path φ γ f hfδ).elem g r ⟶
          faceTrueEl φ (γ.elem q₁ ((productInterval D).carrier.map k r)) ht₁)
        (m₂ : (glueStep1Path φ γ f hfδ).elem g r ⟶
          faceTrueEl φ (γ.elem q₂ ((productInterval D).carrier.map k r)) ht₂)
        (hm : m₁.hom = m₂.hom),
        T.map m₁ (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem (f ≫ g) r))
            (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) r) (𝟙 Z) hmemZ) htopZ)
          ((u.atI (f ≫ g) r hg).part.val (𝟙 Z) hmemZ)) =
        T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₁ _))
            (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₁]; trivial)) ht₁)
          ((u.atI q₁ _ h₁).part.val (𝟙 W) (by rw [ht₁]; trivial)) →
        T.map m₂ (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem (f ≫ g) r))
            (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) r) (𝟙 Z) hmemZ) htopZ)
          ((u.atI (f ≫ g) r hg).part.val (𝟙 Z) hmemZ)) =
        T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₂ _))
            (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₂]; trivial)) ht₂)
          ((u.atI q₂ _ h₂).part.val (𝟙 W) (by rw [ht₂]; trivial)) := by
      rintro q₁ _ rfl _ _ _ _ m₁ m₂ hm hmain
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [← this]; exact hmain
    have htop1 : (productInterval D).faceSieve
        (φ.eval (γ.elem ((f ≫ g) ≫ k) ((productInterval D).carrier.map k r))) = ⊤ := by
      have hq : ((f ≫ g) ≫ k : X ⟶ W) = f ≫ (g ≫ k) := Category.assoc f g k
      rw [hq]; exact htopW
    refine hcast ((f ≫ g) ≫ k) (f ≫ (g ≫ k)) (Category.assoc f g k) hfg1 hfg2 htop1 htopW
      (faceTrueHom φ (γ.homComp (f ≫ g) k r) htopZ htop1) _ rfl ?_
    rw [← hun]
    have hnat_part := (u.atI (f ≫ g) r hg).part.natural (𝟙 Z) k hmemZ
    have hk_mem : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) r))).arrows
        (k ≫ 𝟙 W).unop := by rw [htopZ]; trivial
    have h1k_mem : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) r))).arrows
        (𝟙 Z ≫ k).unop := by rw [htopZ]; trivial
    have hpcast : ∀ (l₁ l₂ : Z ⟶ W) (hl : l₁ = l₂)
        (h₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) r))).arrows l₁.unop)
        (h₂ : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) r))).arrows l₂.unop)
        (m₁ : faceTrueEl φ (elemRestrict (γ.elem (f ≫ g) r) l₁)
          (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) r) l₁ h₁) ⟶
            faceTrueEl φ (γ.elem ((f ≫ g) ≫ k) _) htop1)
        (m₂ : faceTrueEl φ (elemRestrict (γ.elem (f ≫ g) r) l₂)
          (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) r) l₂ h₂) ⟶
            faceTrueEl φ (γ.elem ((f ≫ g) ≫ k) _) htop1)
        (hm : m₁.hom = m₂.hom),
        T.map m₁ ((u.atI (f ≫ g) r hg).part.val l₁ h₁) =
          T.map m₂ ((u.atI (f ≫ g) r hg).part.val l₂ h₂) := by
      rintro l₁ _ rfl _ _ m₁ m₂ hm
      exact map_eq_of_hom_eq T hm _
    refine (map_comp_apply T _ _ _).symm.trans ?_
    refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
    have hmemW1 : ((productInterval D).faceSieve (φ.eval (γ.elem ((f ≫ g) ≫ k)
        ((productInterval D).carrier.map k r)))).arrows (𝟙 W).unop := by
      rw [htop1]; trivial
    have hmid := hpcast (𝟙 Z ≫ k) (k ≫ 𝟙 W) (by simp) h1k_mem hk_mem
      (faceTrueHom φ (elHom (𝟙 W) (by
        change Γ.map (𝟙 W) (Γ.map (𝟙 Z ≫ k) (γ.atI (f ≫ g) r)) =
          γ.atI ((f ≫ g) ≫ k) ((productInterval D).carrier.map k r)
        rw [map_id_apply, Category.id_comp, γ.natural]))
        (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) r) (𝟙 Z ≫ k) h1k_mem) htop1)
      (faceTrueHom φ (homRestrictShift (γ.homComp (f ≫ g) k r) (𝟙 W))
          (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) r) (k ≫ 𝟙 W) hk_mem)
          (faceSieve_restrict_eq_top φ (γ.elem ((f ≫ g) ≫ k) _) (𝟙 W) hmemW1) ≫
        faceTrueHom φ (homRestrictIdInv (γ.elem ((f ≫ g) ≫ k) _))
          (faceSieve_restrict_eq_top φ (γ.elem ((f ≫ g) ≫ k) _) (𝟙 W) hmemW1) htop1)
      (by
        change 𝟙 W = 𝟙 W ≫ 𝟙 W
        simp)
    rw [← hnat_part] at hmid
    refine (?_ : _ = _).trans hmid
    refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
    exact map_eq_of_hom_eq T (by change 𝟙 Z ≫ k = k ≫ 𝟙 W; simp) _

/-- Evaluation formula for `glueStep1Line`. -/
theorem glueStep1Line_atI {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ) (f : X ⟶ Y)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop)
    {Z : (Cube × D)ᵒᵖ} (g : Y ⟶ Z) (r : (productInterval D).carrier.obj Z)
    (hg : ((productInterval D).faceSieve ((productInterval D).facePresheaf.map f ψ)).arrows
      g.unop) :
    (glueStep1Line φ T A w γ ψ u f hfδ).atI g r hg =
      T.map (faceTrueHom φ (homRestrictIdInv (γ.elem (f ≫ g) r))
          (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) r) (𝟙 Z)
            (by rw [forallAlongPath_mem_eval_top φ γ (f ≫ g)
              (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop) r]
                trivial))
          (forallAlongPath_mem_eval_top φ γ (f ≫ g)
            (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop) r))
        ((u.atI (f ≫ g) r hg).part.val (𝟙 Z)
          (by rw [forallAlongPath_mem_eval_top φ γ (f ≫ g)
            (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop) r]
              trivial)) := by
  rfl

/-- If `f ∈ ∀ i. φ(γ i)`, then `f ∈ φ(γ(0))`. -/
theorem glueStep1_mem_bot {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (f : X ⟶ Y) (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).arrows f.unop := by
  have htop := forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
    (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop) ⊥
  have hnat : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).pullback
        (γ.homBot (f ≫ 𝟙 Y)).hom.unop =
      (productInterval D).faceSieve (φ.eval (γ.elem (f ≫ 𝟙 Y) ⊥)) :=
    congrArg Subtype.val (φ.naturality (γ.homBot (f ≫ 𝟙 Y)))
  have hmem1 : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).arrows
      (𝟙 Y.unop ≫ (f ≫ 𝟙 Y).unop) := by
    have : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ 𝟙 Y) ⊥))).arrows (𝟙 Y.unop) := by
      rw [htop]; trivial
    rw [← hnat] at this
    exact this
  simpa using hmem1

/-- Base element in `T` at `0` for Step 1 over `f ∈ ∀ i. φ(γ i)`. -/
def glueStep1Base {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥)) (f : X ⟶ Y)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    T.obj ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊥) :=
  have htop := forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
    (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop) ⊥
  have hmem := glueStep1_mem_bot φ γ f hfδ
  T.map (faceTrueHom φ (elHom (𝟙 Y) (by
      change Γ.map (𝟙 Y) (Γ.map f (γ.atI (𝟙 X) ⊥)) = γ.atI (f ≫ 𝟙 Y) ⊥
      rw [map_id_apply, γ.natural (𝟙 X) f ⊥, Category.id_comp, Category.comp_id,
        (productInterval D).map_bot f]))
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) f hmem) htop)
    (g₀.part.val f hmem)

/-- Evaluation formula for `glueStep1Base`. -/
theorem glueStep1Base_eq {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥)) (f : X ⟶ Y)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    glueStep1Base φ T A w γ g₀ f hfδ =
      T.map (faceTrueHom φ (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (Γ.map f (γ.atI (𝟙 X) ⊥)) = γ.atI (f ≫ 𝟙 Y) ⊥
          rw [map_id_apply, γ.natural (𝟙 X) f ⊥, Category.id_comp, Category.comp_id,
            (productInterval D).map_bot f]))
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) f (glueStep1_mem_bot φ γ f hfδ))
          (forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
            (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop)
            ⊥))
        (g₀.part.val f (glueStep1_mem_bot φ γ f hfδ)) := by
  rfl

/-- Boundary compatibility of `glueStep1Base` with `glueStep1Line` at `r = ⊥`. -/
theorem glueStep1Base_face {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop)
    {Z : (Cube × D)ᵒᵖ} (g : Y ⟶ Z)
    (hg : ((productInterval D).faceSieve ((productInterval D).facePresheaf.map f ψ)).arrows g.unop)
      :
    T.map ((glueStep1Path φ γ f hfδ).homBot g) (glueStep1Base φ T A w γ g₀ f hfδ) =
      (glueStep1Line φ T A w γ ψ u f hfδ).atI g ⊥ hg := by
  dsimp only [glueStep1Line, glueStep1Base]
  have htopZ := forallAlongPath_mem_eval_top φ γ (f ≫ g)
    (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop) ⊥
  have hbot := ha₀ (f ≫ g) hg
  rw [← hbot]
  have hmemf := glueStep1_mem_bot φ γ f hfδ
  have hnatg := g₀.part.natural f g hmemf
  have hfg_mem : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).arrows
      ((f ≫ g) ≫ 𝟙 Z).unop := by
    rw [Category.comp_id]
    exact ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).downward_closed hmemf g.unop
  have hcast : ∀ (l₁ l₂ : X ⟶ Z) (hl : l₁ = l₂)
      (h₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).arrows l₁.unop)
      (h₂ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).arrows l₂.unop)
      (m₁ : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) l₁)
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) l₁ h₁) ⟶
          faceTrueEl φ (γ.elem (f ≫ g) ⊥) htopZ)
      (m₂ : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) l₂)
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) l₂ h₂) ⟶
          faceTrueEl φ (γ.elem (f ≫ g) ⊥) htopZ)
      (hm : m₁.hom = m₂.hom),
      T.map m₁ (g₀.part.val l₁ h₁) = T.map m₂ (g₀.part.val l₂ h₂) := by
    rintro l₁ _ rfl _ _ m₁ m₂ hm
    exact map_eq_of_hom_eq T hm _
  have hmemZ1 : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊥))).arrows (𝟙 Z).unop := by
    rw [htopZ]; trivial
  have hmid := hcast (f ≫ g) ((f ≫ g) ≫ 𝟙 Z) (Category.comp_id (f ≫ g)).symm
    (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).downward_closed hmemf g.unop)
    hfg_mem
    (faceTrueHom φ (elHom (𝟙 Z) (by
      change Γ.map (𝟙 Z) (Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊥)) = γ.atI (f ≫ g) ⊥
      rw [map_id_apply, γ.natural (𝟙 X) (f ≫ g) ⊥, Category.id_comp,
        (productInterval D).map_bot]))
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (f ≫ g)
        (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).downward_closed hmemf g.unop))
      htopZ)
    (faceTrueHom φ (homRestrictShift (γ.homBot (f ≫ g)) (𝟙 Z))
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) ((f ≫ g) ≫ 𝟙 Z) hfg_mem)
        (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) ⊥) (𝟙 Z) hmemZ1) ≫
      faceTrueHom φ (homRestrictIdInv (γ.elem (f ≫ g) ⊥))
        (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) ⊥) (𝟙 Z) hmemZ1) htopZ)
    (by
      change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z
      simp)
  rw [← hnatg] at hmid
  refine (map_comp_apply T _ _ _).symm.trans ?_
  refine (?_ : _ = _).trans (hmid.trans (map_comp_apply T _ _ _))
  refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
  exact map_eq_of_hom_eq T (by change 𝟙 Y ≫ g = g ≫ 𝟙 Z; simp) _

/-- Step 1 filler in `T` over `f ∈ ∀ i. φ(γ i)`. -/
noncomputable def glueStep1Fill
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop)
    (r : (productInterval D).carrier.obj Y) :
    T.obj ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) r) :=
  fillVal (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
    ((productInterval D).facePresheaf.map f ψ)
    (glueStep1Line φ T A w γ ψ u f hfδ) (glueStep1Base φ T A w γ g₀ f hfδ)
    (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ) (𝟙 Y) r

/-- Step 1 composition result in `T` at `r = ⊤` over `f ∈ ∀ i. φ(γ i)`. -/
noncomputable def glueStep1Comp
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    T.obj ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊤) :=
  cT.comp (glueStep1Path φ γ f hfδ) ((productInterval D).facePresheaf.map f ψ)
    (glueStep1Line φ T A w γ ψ u f hfδ) (glueStep1Base φ T A w γ g₀ f hfδ)
    (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ)

/-- Evaluation formula for `glueStep1Comp`. -/
theorem glueStep1Comp_eq
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ f hfδ =
      cT.comp (glueStep1Path φ γ f hfδ) ((productInterval D).facePresheaf.map f ψ)
        (glueStep1Line φ T A w γ ψ u f hfδ) (glueStep1Base φ T A w γ g₀ f hfδ)
        (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ) := by
  rfl

/-- `glueStep1Fill` at `r = ⊤` agrees with `glueStep1Comp`. -/
theorem glueStep1Fill_top
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ ⊤ =
      glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ f hfδ :=
  fillVal_top (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
    ((productInterval D).facePresheaf.map f ψ) (glueStep1Line φ T A w γ ψ u f hfδ)
    (glueStep1Base φ T A w γ g₀ f hfδ) (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ)

/-- Naturality of `glueStep1Fill` under `g : Y ⟶ Z`. -/
theorem glueStep1Fill_natural
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop)
    (r : (productInterval D).carrier.obj Y) :
    let hfgδ := ((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop
    T.map (faceTrueHom φ (elHom g (by
        change Γ.map g (γ.atI (f ≫ 𝟙 Y) r) =
          γ.atI ((f ≫ g) ≫ 𝟙 Z) ((productInterval D).carrier.map g r)
        rw [Category.comp_id, Category.comp_id, γ.natural]))
        (forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
          (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop) r)
        (forallAlongPath_mem_eval_top φ γ ((f ≫ g) ≫ 𝟙 Z)
          (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfgδ (𝟙 Z).unop)
          ((productInterval D).carrier.map g r)) :
        (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r ⟶
          (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) ((productInterval D).carrier.map g r))
      (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r) =
      glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hfgδ ((productInterval D).carrier.map g r) := by
  intro hfgδ
  have hfn := fillVal_natural (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
    ((productInterval D).facePresheaf.map f ψ) (glueStep1Line φ T A w γ ψ u f hfδ)
    (glueStep1Base φ T A w γ g₀ f hfδ) (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ)
    (𝟙 Y) g r
  have ha₁ : ∀ {W : (Cube × D)ᵒᵖ} (k : Z ⟶ W)
      (hk : ((productInterval D).faceSieve
        ((productInterval D).facePresheaf.map g ((productInterval D).facePresheaf.map f ψ))).arrows
        k.unop),
      T.map (((glueStep1Path φ γ f hfδ).restrict g).homBot k)
        (T.map ((glueStep1Path φ γ f hfδ).homBotRestrict g) (glueStep1Base φ T A w γ g₀ f hfδ)) =
      ((glueStep1Line φ T A w γ ψ u f hfδ).restrict g).atI k ⊥ hk := fun {W} k hk ↦ by
    refine ((map_comp_apply T _ _ _).symm.trans ?_).trans
      (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ (g ≫ k) hk)
    exact map_eq_of_hom_eq T (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) _
  have hrec := fillVal_restrict (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
    ((productInterval D).facePresheaf.map f ψ) (glueStep1Line φ T A w γ ψ u f hfδ)
    (glueStep1Base φ T A w γ g₀ f hfδ) (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ)
    g (𝟙 Z) ((productInterval D).carrier.map g r) ha₁
  have hγeq : (glueStep1Path φ γ f hfδ).restrict g = glueStep1Path φ γ (f ≫ g) hfgδ := by
    apply CtxPath.ext; funext W k s
    exact extPair_isTrue_ext φ (by simp [Category.assoc]) _ _
  have hφeq : (productInterval D).facePresheaf.map g ((productInterval D).facePresheaf.map f ψ) =
      (productInterval D).facePresheaf.map (f ≫ g) ψ :=
    (map_comp_apply (productInterval D).facePresheaf f g ψ).symm
  have hcongr := fillVal_congr (productInterval_isDisjunctive D) cT hγeq hφeq
    (u₁ := (glueStep1Line φ T A w γ ψ u f hfδ).restrict g)
    (u₂ := glueStep1Line φ T A w γ ψ u (f ≫ g) hfgδ)
    (a₁ := T.map ((glueStep1Path φ γ f hfδ).homBotRestrict g) (glueStep1Base φ T A w γ g₀ f hfδ))
    (a₂ := glueStep1Base φ T A w γ g₀ (f ≫ g) hfgδ)
    (PartialLine.heq_of_atI_heq hγeq hφeq fun {W} k s h₁ h₂ ↦ by
      have he : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
          (h₁' : ((productInterval D).faceSieve ψ).arrows q₁.unop)
          (h₂' : ((productInterval D).faceSieve ψ).arrows q₂.unop)
          (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ s)) = ⊤)
          (ht₂ : (productInterval D).faceSieve (φ.eval (γ.elem q₂ s)) = ⊤),
          HEq (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₁ s)) _ ht₁)
              ((u.atI q₁ s h₁').part.val (𝟙 W) (by rw [ht₁]; trivial)))
            (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₂ s)) _ ht₂)
              ((u.atI q₂ s h₂').part.val (𝟙 W) (by rw [ht₂]; trivial))) := by
        rintro q₁ _ rfl _ _ _ _; rfl
      exact he (f ≫ (g ≫ k)) ((f ≫ g) ≫ k) (Category.assoc f g k).symm _ _ _ _)
    (by
      have heqB := congrArg (fun p : CtxPath (productInterval D) _ Z ↦ p.elem (𝟙 Z) ⊥) hγeq
      refine heq_of_map_eqToHom T heqB ?_
      have hmemf := glueStep1_mem_bot φ γ f hfδ
      have hnatg := g₀.part.natural f g hmemf
      let mL : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) f)
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) f hmemf) ⟶
          (glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊥ :=
        faceTrueHom φ (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (Γ.map f (γ.atI (𝟙 X) ⊥)) = γ.atI (f ≫ 𝟙 Y) ⊥
          rw [map_id_apply, γ.natural (𝟙 X) f ⊥, Category.id_comp, Category.comp_id,
            (productInterval D).map_bot f]))
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) f hmemf)
          (forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
            (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ
              (𝟙 Y).unop) ⊥)
      let mR1 : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) f)
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) f hmemf) ⟶
          faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) (f ≫ g))
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (f ≫ g)
              (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).downward_closed
                hmemf g.unop)) :=
        faceTrueHom φ (homRestrictComp (γ.elem (𝟙 X) ⊥) f g)
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) f hmemf)
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (f ≫ g)
            (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).downward_closed
              hmemf g.unop))
      let mR2 : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) (f ≫ g))
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (f ≫ g)
              (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).downward_closed
                hmemf g.unop)) ⟶
          (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) ⊥ :=
        faceTrueHom φ (elHom (𝟙 Z) (by
          change Γ.map (𝟙 Z) (Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊥)) = γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊥
          rw [map_id_apply, γ.natural (𝟙 X) (f ≫ g) ⊥, Category.id_comp, Category.comp_id,
            (productInterval D).map_bot (f ≫ g)]))
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (f ≫ g)
            (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).downward_closed
              hmemf g.unop))
          (forallAlongPath_mem_eval_top φ γ ((f ≫ g) ≫ 𝟙 Z)
            (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfgδ
              (𝟙 Z).unop) ⊥)
      change T.map (eqToHom heqB)
          (T.map ((glueStep1Path φ γ f hfδ).homBotRestrict g) (T.map mL (g₀.part.val f hmemf))) =
        T.map mR2 (g₀.part.val (f ≫ g) _)
      refine ((map_comp_apply T _ _ _).symm.trans
        ((map_comp_apply T _ _ _).symm.trans ?_)).trans (congrArg (T.map mR2) hnatg)
      refine (?_ : _ = _).trans (map_comp_apply T mR1 mR2 (g₀.part.val f hmemf))
      refine map_eq_of_hom_eq T ?_ (g₀.part.val f hmemf)
      have h1 : (mL ≫ (glueStep1Path φ γ f hfδ).homBotRestrict g ≫ eqToHom heqB).hom = g := by
        rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, el_eqToHom_hom heqB]
        change 𝟙 Y ≫ g ≫ eqToHom rfl = g
        simp
      have h2 : (mR1 ≫ mR2).hom = g := by
        rw [Functor.Elements.comp_hom]
        change g ≫ 𝟙 Z = g
        simp
      exact h1.trans h2.symm)
    ha₁ (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ (f ≫ g) hfgδ)
    (𝟙 Z) ((productInterval D).carrier.map g r)
  have h1g : (𝟙 Y ≫ g : Y ⟶ Z) = g ≫ 𝟙 Z := by simp
  have hstep1 : HEq (T.map (faceTrueHom φ (elHom g (by
        change Γ.map g (γ.atI (f ≫ 𝟙 Y) r) =
          γ.atI ((f ≫ g) ≫ 𝟙 Z) ((productInterval D).carrier.map g r)
        rw [Category.comp_id, Category.comp_id, γ.natural]))
        (forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
          (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop) r)
        (forallAlongPath_mem_eval_top φ γ ((f ≫ g) ≫ 𝟙 Z)
          (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfgδ (𝟙 Z).unop)
          ((productInterval D).carrier.map g r)) :
        (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r ⟶
          (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) ((productInterval D).carrier.map g r))
        (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r))
      (fillVal (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
        ((productInterval D).facePresheaf.map f ψ) (glueStep1Line φ T A w γ ψ u f hfδ)
        (glueStep1Base φ T A w γ g₀ f hfδ) (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ)
        (g ≫ 𝟙 Z) ((productInterval D).carrier.map g r)) := by
    have he : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
        (m₁ : (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r ⟶
          (glueStep1Path φ γ f hfδ).elem q₁ ((productInterval D).carrier.map g r))
        (m₂ : (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r ⟶
          (glueStep1Path φ γ f hfδ).elem q₂ ((productInterval D).carrier.map g r))
        (hm : HEq m₁.hom m₂.hom),
        T.map m₁ (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r) =
          fillVal (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
            ((productInterval D).facePresheaf.map f ψ) (glueStep1Line φ T A w γ ψ u f hfδ)
            (glueStep1Base φ T A w γ g₀ f hfδ) (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ)
            q₁ ((productInterval D).carrier.map g r) →
        HEq (T.map m₂ (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r))
          (fillVal (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
            ((productInterval D).facePresheaf.map f ψ) (glueStep1Line φ T A w γ ψ u f hfδ)
            (glueStep1Base φ T A w γ g₀ f hfδ) (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ)
            q₂ ((productInterval D).carrier.map g r)) := by
      rintro q₁ _ rfl m₁ m₂ hm hmain
      have : m₁ = m₂ := Functor.Elements.Hom.ext (eq_of_heq hm)
      rw [← this]; exact heq_of_eq hmain
    have hE := congrArg (fun p : CtxPath (productInterval D) _ Z ↦
      p.elem (𝟙 Z) ((productInterval D).carrier.map g r)) hγeq
    have he2 : ∀ (e' : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements)
        (he' : e' = (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z)
          ((productInterval D).carrier.map g r))
        (m₁ : (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r ⟶ e')
        (m₂ : (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r ⟶
          (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) ((productInterval D).carrier.map g r))
        (hm : HEq m₁.hom m₂.hom),
        HEq (T.map m₂ (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r))
          (T.map m₁ (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r)) := by
      rintro _ rfl m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext (eq_of_heq hm)
      rw [this]
    let mMid : (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r ⟶
        ((glueStep1Path φ γ f hfδ).restrict g).elem (𝟙 Z)
          ((productInterval D).carrier.map g r) :=
      faceTrueHom φ (elHom g (by
        change Γ.map g (γ.atI (f ≫ 𝟙 Y) r) =
          γ.atI (f ≫ (g ≫ 𝟙 Z)) ((productInterval D).carrier.map g r)
        rw [Category.comp_id, Category.comp_id, γ.natural]))
        (forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
          (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop) r)
        (forallAlongPath_mem_eval_top φ γ (f ≫ (g ≫ 𝟙 Z))
          (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ
            (g ≫ 𝟙 Z).unop) ((productInterval D).carrier.map g r))
    refine (he2 _ hE mMid _ (heq_of_eq rfl)).trans ?_
    exact he (𝟙 Y ≫ g) (g ≫ 𝟙 Z) h1g ((glueStep1Path φ γ f hfδ).homComp (𝟙 Y) g r) mMid
      (heq_of_eq rfl) hfn
  exact eq_of_heq (hstep1.trans ((heq_of_eq hrec).trans hcongr))

/-- Naturality of `glueStep1Comp` under `g : Y ⟶ Z`. -/
theorem glueStep1Comp_natural
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    let hfgδ := ((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop
    T.map (faceTrueHom φ (elHom g (by
        change Γ.map g (γ.atI (f ≫ 𝟙 Y) ⊤) = γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤
        rw [Category.comp_id, Category.comp_id, γ.natural, (productInterval D).map_top]))
        (forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
          (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop) ⊤)
        (forallAlongPath_mem_eval_top φ γ ((f ≫ g) ≫ 𝟙 Z)
          (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfgδ (𝟙 Z).unop) ⊤)
            :
        (glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊤ ⟶ (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) ⊤)
      (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ f hfδ) =
      glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hfgδ := by
  intro hfgδ
  rw [← glueStep1Fill_top φ T A w cT γ ψ u g₀ ha₀ f hfδ,
    ← glueStep1Fill_top φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hfgδ]
  have hn := glueStep1Fill_natural φ T A w cT γ ψ u g₀ ha₀ f g hfδ ⊤
  have he : ∀ (r₁ r₂ : (productInterval D).carrier.obj Z) (hr : r₁ = r₂)
      (m₁ : (glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊤ ⟶
        (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) r₁)
      (m₂ : (glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊤ ⟶
        (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) r₂) (hm : m₁.hom = m₂.hom),
      T.map m₁ (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ ⊤) =
        glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hfgδ r₁ →
      T.map m₂ (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ ⊤) =
        glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hfgδ r₂ := by
    rintro r₁ _ rfl m₁ m₂ hm hmain
    have : m₁ = m₂ := Functor.Elements.Hom.ext hm
    rw [← this]; exact hmain
  exact he ((productInterval D).carrier.map g ⊤) ⊤ ((productInterval D).map_top g) _ _ rfl hn

/-! #### Step 2: Composition in `A` over `ψ ⊔ δ` -/

/-- Image in `A` of the Step 1 filler `glueStep1Fill` via `w`. -/
noncomputable def glueStep2Val
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (r : (productInterval D).carrier.obj Y)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    A.obj (γ.elem f r) :=
  A.map (elHom (𝟙 Y) (by
      change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) r) = γ.atI f r
      rw [map_id_apply, Category.comp_id]))
    (w.app ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) r)
      (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r))

/-- Evaluation formula for `glueStep2Val`. -/
theorem glueStep2Val_eq
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (r : (productInterval D).carrier.obj Y)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    glueStep2Val φ T A w cT γ ψ u g₀ ha₀ f r hfδ =
      A.map (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) r) = γ.atI f r
          rw [map_id_apply, Category.comp_id]))
        (w.app ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) r)
          (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r)) := by
  rfl

private theorem glueStep2Val_overlap
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (r : (productInterval D).carrier.obj Y)
    (hfψ : ((productInterval D).faceSieve ψ).arrows f.unop)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    glueStep2Val φ T A w cT γ ψ u g₀ ha₀ f r hfδ = (u.atI f r hfψ).base := by
  dsimp only [glueStep2Val, glueStep1Fill]
  have hfψ1 : ((productInterval D).faceSieve ((productInterval D).facePresheaf.map f ψ)).arrows
      (𝟙 Y).unop := by
    change ((productInterval D).faceSieve ψ).arrows (f ≫ 𝟙 Y).unop
    rw [Category.comp_id]; exact hfψ
  have hface := fillVal_face (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
    ((productInterval D).facePresheaf.map f ψ) (glueStep1Line φ T A w γ ψ u f hfδ)
    (glueStep1Base φ T A w γ g₀ f hfδ) (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ)
    (𝟙 Y) r hfψ1
  rw [hface]
  dsimp only [glueStep1Line]
  have hfψ1' : ((productInterval D).faceSieve ψ).arrows (f ≫ 𝟙 Y).unop := hfψ1
  have htopY : (productInterval D).faceSieve (φ.eval (γ.elem (f ≫ 𝟙 Y) r)) = ⊤ :=
    forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
      (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop) r
  have hmemY : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ 𝟙 Y) r))).arrows (𝟙 Y).unop := by
    rw [htopY]; trivial
  have hwn := NatTrans.naturality_apply w
    (faceTrueHom φ (homRestrictIdInv (γ.elem (f ≫ 𝟙 Y) r))
      (faceSieve_restrict_eq_top φ (γ.elem (f ≫ 𝟙 Y) r) (𝟙 Y) hmemY) htopY :
        faceTrueEl φ (elemRestrict (γ.elem (f ≫ 𝟙 Y) r) (𝟙 Y))
          (faceSieve_restrict_eq_top φ (γ.elem (f ≫ 𝟙 Y) r) (𝟙 Y) hmemY) ⟶
          (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r)
    ((u.atI (f ≫ 𝟙 Y) r hfψ1').part.val (𝟙 Y) hmemY)
  have hcompat := (u.atI (f ≫ 𝟙 Y) r hfψ1').compat (𝟙 Y) hmemY
  have hmid : A.map (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) r) = γ.atI f r
          rw [map_id_apply, Category.comp_id]) :
        (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
          ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) r) ⟶ γ.elem f r)
      (w.app ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) r)
        (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem (f ≫ 𝟙 Y) r))
          (faceSieve_restrict_eq_top φ (γ.elem (f ≫ 𝟙 Y) r) (𝟙 Y) hmemY) htopY)
          ((u.atI (f ≫ 𝟙 Y) r hfψ1').part.val (𝟙 Y) hmemY))) =
    A.map (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) r) = γ.atI f r
          rw [map_id_apply, Category.comp_id]) :
        (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
          ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) r) ⟶ γ.elem f r)
      (A.map (homRestrictIdInv (γ.elem (f ≫ 𝟙 Y) r))
        (A.map (homRestrict (γ.elem (f ≫ 𝟙 Y) r) (𝟙 Y)) (u.atI (f ≫ 𝟙 Y) r hfψ1').base)) :=
    congrArg _ (hwn.trans (congrArg _ hcompat))
  refine hmid.trans ?_
  have hcast : ∀ (q₁ q₂ : X ⟶ Y) (hq : q₁ = q₂)
      (h₁ : ((productInterval D).faceSieve ψ).arrows q₁.unop)
      (h₂ : ((productInterval D).faceSieve ψ).arrows q₂.unop)
      (m : γ.elem q₁ r ⟶ γ.elem q₂ r) (hm : m.hom = 𝟙 Y),
      A.map m (u.atI q₁ r h₁).base = (u.atI q₂ r h₂).base := by
    rintro q₁ _ rfl _ _ m hm
    have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
    rw [this, map_id_apply]
  refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)
  exact hcast (f ≫ 𝟙 Y) f (Category.comp_id f) hfψ1' hfψ _
    (by change 𝟙 Y ≫ (𝟙 Y ≫ 𝟙 Y) = 𝟙 Y; simp)

/-- Partial line in `A` over `ψ ⊔ ∀ i. φ(γ i)` used in Step 2. -/
noncomputable def glueStep2Line
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf') :
    PartialLine (productInterval D) A γ (faceSup D ψ (forallAlongPath φ γ)) where
  atI {Y} f r hf := by
    classical
    exact if hψ : ((productInterval D).faceSieve ψ).arrows f.unop then
      (u.atI f r hψ).base
    else
      glueStep2Val φ T A w cT γ ψ u g₀ ha₀ f r (hf.resolve_left hψ)
  natural {Y Z} f g r hf := by
    classical
    by_cases hψ : ((productInterval D).faceSieve ψ).arrows f.unop
    · have hψ' : ((productInterval D).faceSieve ψ).arrows (f ≫ g).unop :=
        ((productInterval D).faceSieve ψ).downward_closed hψ g.unop
      simp only [hψ, hψ', ↓reduceDIte]
      exact congrArg GluePrimeElem.base (u.natural f g r hψ)
    · have hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop :=
        hf.resolve_left hψ
      have hfgδ := ((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ g.unop
      simp only [hψ, ↓reduceDIte]
      have hnat2 : A.map (γ.homComp f g r) (glueStep2Val φ T A w cT γ ψ u g₀ ha₀ f r hfδ) =
          glueStep2Val φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) ((productInterval D).carrier.map g r)
            hfgδ := by
        dsimp only [glueStep2Val]
        rw [← glueStep1Fill_natural φ T A w cT γ ψ u g₀ ha₀ f g hfδ r]
        let mFill : (glueStep1Path φ γ f hfδ).elem (𝟙 Y) r ⟶
            (glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) ((productInterval D).carrier.map g r) :=
          faceTrueHom φ (elHom g (by
              change Γ.map g (γ.atI (f ≫ 𝟙 Y) r) =
                γ.atI ((f ≫ g) ≫ 𝟙 Z) ((productInterval D).carrier.map g r)
              rw [Category.comp_id, Category.comp_id, γ.natural]))
            (forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
              (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ
                (𝟙 Y).unop) r)
            (forallAlongPath_mem_eval_top φ γ ((f ≫ g) ≫ 𝟙 Z)
              (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfgδ
                (𝟙 Z).unop) ((productInterval D).carrier.map g r))
        have hwn := NatTrans.naturality_apply w mFill
          (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r)
        let mAZ : (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
              ((glueStep1Path φ γ (f ≫ g) hfgδ).elem (𝟙 Z) ((productInterval D).carrier.map g r)) ⟶
            γ.elem (f ≫ g) ((productInterval D).carrier.map g r) :=
          elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ((productInterval D).carrier.map g r)) =
              γ.atI (f ≫ g) ((productInterval D).carrier.map g r)
            rw [map_id_apply, Category.comp_id])
        refine (?_ : _ = A.map mAZ ((substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map mFill
            (w.app ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) r)
              (glueStep1Fill φ T A w cT γ ψ u g₀ ha₀ f hfδ r)))).trans
          (congrArg (A.map mAZ) hwn.symm)
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by
          rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom]
          change 𝟙 Y ≫ g = g ≫ 𝟙 Z
          simp) _
      by_cases hψ' : ((productInterval D).faceSieve ψ).arrows (f ≫ g).unop
      · simp only [hψ', ↓reduceDIte]
        exact hnat2.trans (glueStep2Val_overlap φ T A w cT γ ψ u g₀ ha₀ (f ≫ g)
          ((productInterval D).carrier.map g r) hψ' hfgδ)
      · simp only [hψ', ↓reduceDIte]
        exact hnat2

/-- Evaluation of `glueStep2Line` on the `ψ`-branch. -/
theorem glueStep2Line_at_psi
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (r : (productInterval D).carrier.obj Y)
    (hfψ : ((productInterval D).faceSieve ψ).arrows f.unop) :
    (glueStep2Line φ T A w cT γ ψ u g₀ ha₀).atI f r (Or.inl hfψ) = (u.atI f r hfψ).base := by
  classical
  change (if hψ : ((productInterval D).faceSieve ψ).arrows f.unop then _ else _) = _
  simp only [hfψ, ↓reduceDIte]

/-- Evaluation of `glueStep2Line` on the `δ`-branch. -/
theorem glueStep2Line_at_delta
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (r : (productInterval D).carrier.obj Y)
    (hfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows f.unop) :
    (glueStep2Line φ T A w cT γ ψ u g₀ ha₀).atI f r (Or.inr hfδ) =
      glueStep2Val φ T A w cT γ ψ u g₀ ha₀ f r hfδ := by
  classical
  change (if hψ : ((productInterval D).faceSieve ψ).arrows f.unop then _ else _) = _
  by_cases hψ : ((productInterval D).faceSieve ψ).arrows f.unop
  · simp only [hψ, ↓reduceDIte]
    exact (glueStep2Val_overlap φ T A w cT γ ψ u g₀ ha₀ f r hψ hfδ).symm
  · simp only [hψ, ↓reduceDIte]

/-- Boundary compatibility of `g₀.base` with `glueStep2Line` at `r = ⊥`. -/
theorem glueStep2Base_face
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
    (hf : ((productInterval D).faceSieve (faceSup D ψ (forallAlongPath φ γ))).arrows f.unop) :
    A.map (γ.homBot f) g₀.base = (glueStep2Line φ T A w cT γ ψ u g₀ ha₀).atI f ⊥ hf := by
  rcases hf with hfψ | hfδ
  · rw [glueStep2Line_at_psi φ T A w cT γ ψ u g₀ ha₀ f ⊥ hfψ]
    exact congrArg GluePrimeElem.base (ha₀ f hfψ)
  · rw [glueStep2Line_at_delta φ T A w cT γ ψ u g₀ ha₀ f ⊥ hfδ]
    dsimp only [glueStep2Val, glueStep1Fill]
    have hbot := fillVal_bot (productInterval_isDisjunctive D) cT (glueStep1Path φ γ f hfδ)
      ((productInterval D).facePresheaf.map f ψ) (glueStep1Line φ T A w γ ψ u f hfδ)
      (glueStep1Base φ T A w γ g₀ f hfδ) (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ f hfδ) (𝟙 Y)
    rw [hbot]
    dsimp only [glueStep1Base]
    let hmem := glueStep1_mem_bot φ γ f hfδ
    let htop := forallAlongPath_mem_eval_top φ γ (f ≫ 𝟙 Y)
      (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hfδ (𝟙 Y).unop) ⊥
    let m1 : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) f)
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) f hmem) ⟶
        (glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊥ :=
      faceTrueHom φ (elHom (𝟙 Y) (by
        change Γ.map (𝟙 Y) (Γ.map f (γ.atI (𝟙 X) ⊥)) = γ.atI (f ≫ 𝟙 Y) ⊥
        rw [map_id_apply, γ.natural (𝟙 X) f ⊥, Category.id_comp, Category.comp_id,
          (productInterval D).map_bot f]))
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) f hmem) htop
    have hmap_comp := map_comp_apply T m1 ((glueStep1Path φ γ f hfδ).homBot (𝟙 Y))
      (g₀.part.val f hmem)
    have hwn := NatTrans.naturality_apply w (m1 ≫ (glueStep1Path φ γ f hfδ).homBot (𝟙 Y))
      (g₀.part.val f hmem)
    have hcompat := g₀.compat f hmem
    let mA : (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
          ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊥) ⟶ γ.elem f ⊥ :=
      elHom (𝟙 Y) (by
        change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) ⊥) = γ.atI f ⊥
        rw [map_id_apply, Category.comp_id])
    refine Eq.trans ?_
      (congrArg (A.map mA)
        ((congrArg (w.app ((glueStep1Path φ γ f hfδ).elem (𝟙 Y) ⊥)) hmap_comp).symm.trans
          (hwn.trans (congrArg ((substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map
            (m1 ≫ (glueStep1Path φ γ f hfδ).homBot (𝟙 Y))) hcompat))).symm)
    refine (?_ : _ = _).trans ((map_comp_apply A _ _ _).trans
      (congrArg (A.map mA) (map_comp_apply A _ _ _)))
    exact map_eq_of_hom_eq A (by change f = (f ≫ (𝟙 Y ≫ 𝟙 Y)) ≫ 𝟙 Y; simp) _

/-- Step 2 composition in `A` over `ψ ⊔ ∀ i. φ(γ i)`. -/
noncomputable def glueStep2Comp
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf') :
    A.obj (γ.elem (𝟙 X) ⊤) :=
  cA.comp γ (faceSup D ψ (forallAlongPath φ γ)) (glueStep2Line φ T A w cT γ ψ u g₀ ha₀) g₀.base
    (glueStep2Base_face φ T A w cT γ ψ u g₀ ha₀)

/-- Evaluation formula for `glueStep2Comp`. -/
theorem glueStep2Comp_eq
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf') :
    glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀ =
      cA.comp γ (faceSup D ψ (forallAlongPath φ γ)) (glueStep2Line φ T A w cT γ ψ u g₀ ha₀)
        g₀.base (glueStep2Base_face φ T A w cT γ ψ u g₀ ha₀) := by
  rfl

/-- Naturality of `glueStep2Comp` under `h : X ⟶ Y`. -/
theorem glueStep2Comp_natural
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (h : X ⟶ Y) :
    let ha₀' : ∀ {Z : (Cube × D)ᵒᵖ} (f' : Y ⟶ Z)
        (hf' : ((productInterval D).faceSieve ((productInterval D).facePresheaf.map h ψ)).arrows
          f'.unop),
        (gluePrimeTy φ T A w).map ((γ.restrict h).homBot f')
          ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) = (u.restrict h).atI f' ⊥ hf' :=
      fun f' hf' ↦ ((map_comp_apply (gluePrimeTy φ T A w) _ _ _).symm.trans
        (map_eq_of_hom_eq (gluePrimeTy φ T A w)
          (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) g₀)).trans (ha₀ (h ≫ f') hf')
    A.map (γ.homTopRestrict h) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀) =
      glueStep2Comp φ T A w cT cA (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
        (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀' := by
  intro ha₀'
  dsimp only [glueStep2Comp]
  rw [cA.comp_natural γ (faceSup D ψ (forallAlongPath φ γ)) (glueStep2Line φ T A w cT γ ψ u g₀ ha₀)
    g₀.base (glueStep2Base_face φ T A w cT γ ψ u g₀ ha₀) h]
  have hφeq : (productInterval D).facePresheaf.map h (faceSup D ψ (forallAlongPath φ γ)) =
      faceSup D ((productInterval D).facePresheaf.map h ψ) (forallAlongPath φ (γ.restrict h)) := by
    rw [faceSup_map, forallAlongPath_natural]
  have hba₁ : ∀ {Z : (Cube × D)ᵒᵖ} (f : Y ⟶ Z)
      (hf : ((productInterval D).faceSieve
        ((productInterval D).facePresheaf.map h (faceSup D ψ (forallAlongPath φ γ)))).arrows
        f.unop),
      A.map ((γ.restrict h).homBot f) (A.map (γ.homBotRestrict h) g₀.base) =
        ((glueStep2Line φ T A w cT γ ψ u g₀ ha₀).restrict h).atI f ⊥ hf := fun {Z} f hf ↦ by
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
      (glueStep2Base_face φ T A w cT γ ψ u g₀ ha₀ (h ≫ f) hf)
    exact map_eq_of_hom_eq A (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) _
  refine eq_of_heq (cA.comp_congr rfl hφeq
    (u₁ := (glueStep2Line φ T A w cT γ ψ u g₀ ha₀).restrict h)
    (u₂ := glueStep2Line φ T A w cT (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
      (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀')
    (a₁ := A.map (γ.homBotRestrict h) g₀.base)
    (a₂ := ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀).base)
    ?_ (heq_of_eq rfl) hba₁
    (glueStep2Base_face φ T A w cT (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
      (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀'))
  refine PartialLine.heq_of_atI_heq rfl hφeq fun {Z} f r hf₁ hf₂ ↦ ?_
  apply heq_of_eq
  rcases hf₂ with hfψ | hfδ
  · rw [glueStep2Line_at_psi φ T A w cT (γ.restrict h) _ (u.restrict h) _ ha₀' f r hfψ]
    exact glueStep2Line_at_psi φ T A w cT γ ψ u g₀ ha₀ (h ≫ f) r hfψ
  · have hhfδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows (h ≫ f).unop := by
      have hmem := hfδ
      rw [← forallAlongPath_natural φ γ h] at hmem
      exact hmem
    rw [glueStep2Line_at_delta φ T A w cT (γ.restrict h) _ (u.restrict h) _ ha₀' f r hfδ]
    change (glueStep2Line φ T A w cT γ ψ u g₀ ha₀).atI (h ≫ f) r (Or.inr hhfδ) = _
    rw [glueStep2Line_at_delta φ T A w cT γ ψ u g₀ ha₀ (h ≫ f) r hhfδ]
    dsimp only [glueStep2Val, glueStep1Fill]
    have hγeq : glueStep1Path φ γ (h ≫ f) hhfδ = glueStep1Path φ (γ.restrict h) f hfδ := by
      apply CtxPath.ext; funext W k s
      exact extPair_isTrue_ext φ (by simp [CtxPath.restrict_atI, Category.assoc]) _ _
    have hψeq : (productInterval D).facePresheaf.map (h ≫ f) ψ =
        (productInterval D).facePresheaf.map f ((productInterval D).facePresheaf.map h ψ) :=
      map_comp_apply (productInterval D).facePresheaf h f ψ
    have hcongr := fillVal_congr (productInterval_isDisjunctive D) cT hγeq hψeq
      (u₁ := glueStep1Line φ T A w γ ψ u (h ≫ f) hhfδ)
      (u₂ := glueStep1Line φ T A w (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
        (u.restrict h) f hfδ)
      (a₁ := glueStep1Base φ T A w γ g₀ (h ≫ f) hhfδ)
      (a₂ := glueStep1Base φ T A w (γ.restrict h)
        ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) f hfδ)
      (PartialLine.heq_of_atI_heq hγeq hψeq fun {W} k s h₁ h₂ ↦ by
        have he : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
            (h₁' : ((productInterval D).faceSieve ψ).arrows q₁.unop)
            (h₂' : ((productInterval D).faceSieve ψ).arrows q₂.unop)
            (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ s)) = ⊤)
            (ht₂ : (productInterval D).faceSieve (φ.eval (γ.elem q₂ s)) = ⊤),
            HEq (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₁ s)) _ ht₁)
                ((u.atI q₁ s h₁').part.val (𝟙 W) (by rw [ht₁]; trivial)))
              (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₂ s)) _ ht₂)
                ((u.atI q₂ s h₂').part.val (𝟙 W) (by rw [ht₂]; trivial))) := by
          rintro q₁ _ rfl _ _ _ _; rfl
        exact he ((h ≫ f) ≫ k) (h ≫ (f ≫ k)) (Category.assoc h f k) _ _ _ _)
      (by
        have heqB := congrArg (fun p : CtxPath (productInterval D) _ Z ↦ p.elem (𝟙 Z) ⊥) hγeq
        refine heq_of_map_eqToHom T heqB ?_
        dsimp only [glueStep1Base]
        let mL : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ f))
              (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (h ≫ f)
                (glueStep1_mem_bot φ γ (h ≫ f) hhfδ)) ⟶
            (glueStep1Path φ γ (h ≫ f) hhfδ).elem (𝟙 Z) ⊥ :=
          faceTrueHom φ (elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (Γ.map (h ≫ f) (γ.atI (𝟙 X) ⊥)) = γ.atI ((h ≫ f) ≫ 𝟙 Z) ⊥
            rw [map_id_apply, γ.natural (𝟙 X) (h ≫ f) ⊥, Category.id_comp, Category.comp_id,
              (productInterval D).map_bot (h ≫ f)]))
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (h ≫ f)
              (glueStep1_mem_bot φ γ (h ≫ f) hhfδ))
            (forallAlongPath_mem_eval_top φ γ ((h ≫ f) ≫ 𝟙 Z)
              (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hhfδ
                (𝟙 Z).unop) ⊥)
        let mR1 : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ f))
              (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (h ≫ f)
                (glueStep1_mem_bot φ γ (h ≫ f) hhfδ)) ⟶
            faceTrueEl φ (elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊥) f)
              (faceSieve_restrict_eq_top φ ((γ.restrict h).elem (𝟙 Y) ⊥) f
                (glueStep1_mem_bot φ (γ.restrict h) f hfδ)) :=
          faceTrueHom φ (homRestrictShift (γ.homBotRestrict h) f)
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (h ≫ f)
              (glueStep1_mem_bot φ γ (h ≫ f) hhfδ))
            (faceSieve_restrict_eq_top φ ((γ.restrict h).elem (𝟙 Y) ⊥) f
              (glueStep1_mem_bot φ (γ.restrict h) f hfδ))
        let mR2 : faceTrueEl φ (elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊥) f)
              (faceSieve_restrict_eq_top φ ((γ.restrict h).elem (𝟙 Y) ⊥) f
                (glueStep1_mem_bot φ (γ.restrict h) f hfδ)) ⟶
            (glueStep1Path φ (γ.restrict h) f hfδ).elem (𝟙 Z) ⊥ :=
          faceTrueHom φ (elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (Γ.map f ((γ.restrict h).atI (𝟙 Y) ⊥)) =
              (γ.restrict h).atI (f ≫ 𝟙 Z) ⊥
            rw [map_id_apply, (γ.restrict h).natural (𝟙 Y) f ⊥, Category.id_comp, Category.comp_id,
              (productInterval D).map_bot f]))
            (faceSieve_restrict_eq_top φ ((γ.restrict h).elem (𝟙 Y) ⊥) f
              (glueStep1_mem_bot φ (γ.restrict h) f hfδ))
            (forallAlongPath_mem_eval_top φ (γ.restrict h) (f ≫ 𝟙 Z)
              (((productInterval D).faceSieve (forallAlongPath φ (γ.restrict h))).downward_closed
                hfδ (𝟙 Z).unop) ⊥)
        change T.map (eqToHom heqB) (T.map mL _) = T.map mR2 (T.map mR1 _)
        refine ((map_comp_apply T mL (eqToHom heqB) _).symm.trans ?_).trans
          (map_comp_apply T mR1 mR2 _)
        refine map_eq_of_hom_eq T ?_ _
        have h1 : (mL ≫ eqToHom heqB).hom = 𝟙 Z := by
          rw [Functor.Elements.comp_hom, el_eqToHom_hom heqB]
          change 𝟙 Z ≫ eqToHom rfl = 𝟙 Z
          simp
        have h2 : (mR1 ≫ mR2).hom = 𝟙 Z := by
          rw [Functor.Elements.comp_hom]
          exact Category.id_comp (𝟙 Z)
        exact h1.trans h2.symm)
      (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ (h ≫ f) hhfδ)
      (glueStep1Base_face φ T A w (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
        (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀' f hfδ)
      (𝟙 Z) r
    have hstep : ∀ (e₁ e₂ : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements) (he : e₁ = e₂)
        (t₁ : T.obj e₁) (t₂ : T.obj e₂) (ht : HEq t₁ t₂)
        (m₁ : (projCtx Γ _).mapElements.obj e₁ ⟶ γ.elem (h ≫ f) r)
        (m₂ : (projCtx Γ _).mapElements.obj e₂ ⟶ γ.elem (h ≫ f) r)
        (hm : HEq m₁.hom m₂.hom),
        A.map m₁ (w.app e₁ t₁) = A.map m₂ (w.app e₂ t₂) := by
      rintro e₁ _ rfl t₁ _ rfl m₁ m₂ hm
      exact map_eq_of_hom_eq A (eq_of_heq hm) _
    exact hstep _ _ (congrArg (fun p : CtxPath (productInterval D) _ Z ↦ p.elem (𝟙 Z) r) hγeq)
      _ _ hcongr _ _ (heq_of_eq rfl)

end GlueSteps12

end Papers.arxiv_1606_05223
