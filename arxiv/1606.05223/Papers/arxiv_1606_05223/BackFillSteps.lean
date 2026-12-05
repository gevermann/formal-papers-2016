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

public import Papers.arxiv_1606_05223.FibrancyFormers
public import Papers.arxiv_1606_05223.Glueing
public import Papers.arxiv_1606_05223.GlueFibrancySteps

/-!
# Identity Equivalence and Steps 1–2 for Backward Kan Transport

This module constructs cubical equivalence structures (`IsEquivMap`) in any presheaf topos
`Bᵒᵖ ⥤ Type _` equipped with a disjunctive internal De Morgan algebra `I`:

1. The identity map `𝟙 A : A ⟶ A` on any fibrant type carries an `IsEquivMap` structure
   (`idEquivMap`).
2. For any fibrant family `E` over `Γ ▷ 𝕀`, backward Kan transport
   `backFillTransport : E[1/i] ⟶ E[0/i]` is prepared for its `IsEquivMap` structure (assembled in
   `BackFillEquiv.lean`), implementing Steps 1–2 of the 3-step filling/composition construction
   of Cohen et al. (2016, §7.1).

These constructions are key inputs to proving fibrancy and univalence of the fibrant universe
`𝒰^ω_f` in `UniverseFibrancy.lean` and `UnglueEquiv.lean` (Section 3.2 of Birkedal et al.,
`arXiv:1606.05223`, lines 942–943).

## Main definitions

- `idEquivMap`: cubical equivalence structure on `𝟙 A` for any fibrant type `A`.
- `backFillTransport`: backward Kan transport `E[1/i] ⟶ E[0/i]` for a fibrant family `E` over
  `Γ ▷ 𝕀`.
- `backFillStep1`, `backFillStep2`: Steps 1–2 of the backward-transport equivalence witness.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory

universe u v w w₁

/-! ### Identity Equivalence Structure -/

section IdEquiv

variable {B : Type u} [Category.{v} B]

/-- Local De Morgan algebra instance on the internal interval `I` for identity equivalences. -/
local instance instDMIdEquiv (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

private def idEquivLine {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} (e : Γ.Elements) (a : A.obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I A e χ)
    (p : PartialFiberPath I (𝟙 A) e a χ t) :
    PartialLine I A (constCtxPath I e) χ where
  atI {Y} f r hf :=
    A.map (elHom (𝟙 Y) (by
      change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)) = Γ.map f e.val
      rw [map_id_apply, map_id_apply])) ((p.path f hf).atI (𝟙 Y) (dmRev r))
  natural {Y Z} f g r hf := by
    have hnat := p.natural f g hf (𝟙 Z) (dmRev (I.carrier.map g r))
    have hpn := (p.path f hf).natural (𝟙 Y) g (dmRev r)
    have he : ∀ (k₁ k₂ : Y ⟶ Z) (hk : k₁ = k₂)
        (s₁ s₂ : I.carrier.obj Z) (hs : s₁ = s₂)
        (m₁ : elemRestrict (elemRestrict e f) k₁ ⟶ elemRestrict e (f ≫ g))
        (m₂ : elemRestrict (elemRestrict e f) k₂ ⟶ elemRestrict e (f ≫ g))
        (hm : m₁.hom = m₂.hom),
        A.map m₁ ((p.path f hf).atI k₁ s₁) = A.map m₂ ((p.path f hf).atI k₂ s₂) := by
      rintro k₁ _ rfl s₁ _ rfl m₁ m₂ hm
      exact map_eq_of_hom_eq A hm _
    have hstep := he (𝟙 Y ≫ g) (g ≫ 𝟙 Z) (by simp)
      (I.carrier.map g (dmRev r)) (dmRev (I.carrier.map g r)) (I.map_dmRev g r)
      (elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ g) (Γ.map f e.val)) = Γ.map (f ≫ g) e.val
        rw [map_id_apply, Category.id_comp, map_comp_apply]))
      (homRestrictShift (homRestrictComp e f g) (𝟙 Z) ≫ elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)) = Γ.map (f ≫ g) e.val
        rw [map_id_apply, map_id_apply]))
      (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp)
    rw [← hpn] at hstep
    refine (map_comp_apply A _ _ _).symm.trans ?_
    refine (?_ : _ = _).trans (hstep.trans ?_)
    · refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
      exact map_eq_of_hom_eq A (by change 𝟙 Y ≫ g = g ≫ 𝟙 Z; simp) _
    · exact (map_comp_apply A _ _ _).trans (congrArg (A.map _) hnat)

private theorem idEquivBase_face {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} (e : Γ.Elements) (a : A.obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I A e χ)
    (p : PartialFiberPath I (𝟙 A) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) :
    A.map ((constCtxPath I e).homBot f) (A.map (homRestrict e (𝟙 e.obj)) a) =
      (idEquivLine e a χ t p).atI f ⊥ hf := by
  dsimp only [idEquivLine]
  have h1 : (p.path f hf).atI (𝟙 Y) (dmRev (⊥ : I.carrier.obj Y)) =
      A.map (homRestrict (elemRestrict e f) (𝟙 Y)) (A.map (homRestrict e f) a) := by
    rw [dmRev_bot, (p.path f hf).at_one (𝟙 Y)]
  rw [h1]
  refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
    ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
  exact map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ f = (f ≫ 𝟙 Y) ≫ 𝟙 Y; simp) a

private noncomputable def idEquivFill {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    (e : Γ.Elements) (a : A.obj e) (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I A e χ)
    (p : PartialFiberPath I (𝟙 A) e a χ t) {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (r : I.carrier.obj Y) :
    A.obj (elemRestrict e f) :=
  fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p) (A.map (homRestrict e (𝟙 e.obj)) a)
    (idEquivBase_face e a χ t p) f r

private theorem idEquivFill_shift {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (a : A.obj e₁) (χ : I.facePresheaf.obj e₁.obj)
    (t : PartialPoint I A e₁ χ) (p : PartialFiberPath I (𝟙 A) e₁ a χ t)
    {Z : Bᵒᵖ} (g : e₂.obj ⟶ Z) (r : I.carrier.obj Z) :
    A.map (homRestrictShift h g) (idEquivFill hI cA e₁ a χ t p (h.hom ≫ g) r) =
      idEquivFill hI cA e₂ (A.map h a) (I.facePresheaf.map h.hom χ)
        (t.restrict h) (p.restrict h) g r := by
  dsimp only [idEquivFill]
  have hγ : (constCtxPath I e₁).restrict h.hom = constCtxPath I e₂ := by
    apply CtxPath.ext; funext W k _
    change Γ.map (h.hom ≫ k) e₁.val = Γ.map k e₂.val
    rw [map_comp_apply Γ, h.map_val]
  have ha₁ : ∀ {W : Bᵒᵖ} (k : e₂.obj ⟶ W)
      (hk : (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows k.unop),
      A.map (((constCtxPath I e₁).restrict h.hom).homBot k)
        (A.map ((constCtxPath I e₁).homBotRestrict h.hom) (A.map (homRestrict e₁ (𝟙 e₁.obj)) a)) =
      ((idEquivLine e₁ a χ t p).restrict h.hom).atI k ⊥ hk := fun {W} k hk ↦ by
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
      (idEquivBase_face e₁ a χ t p (h.hom ≫ k) hk)
    exact map_eq_of_hom_eq A (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) _
  have hrec := fillVal_restrict hI cA (constCtxPath I e₁) χ (idEquivLine e₁ a χ t p)
    (A.map (homRestrict e₁ (𝟙 e₁.obj)) a) (idEquivBase_face e₁ a χ t p) h.hom g r ha₁
  rw [hrec]
  have hcongr := fillVal_congr hI cA hγ rfl
    (u₁ := (idEquivLine e₁ a χ t p).restrict h.hom)
    (u₂ := idEquivLine e₂ (A.map h a) (I.facePresheaf.map h.hom χ) (t.restrict h) (p.restrict h))
    (a₁ := A.map ((constCtxPath I e₁).homBotRestrict h.hom) (A.map (homRestrict e₁ (𝟙 e₁.obj)) a))
    (a₂ := A.map (homRestrict e₂ (𝟙 e₂.obj)) (A.map h a))
    (PartialLine.heq_of_atI_heq hγ rfl fun {W} k s h₁ h₂ ↦ by
      have heq := congrArg (fun q : CtxPath I Γ e₂.obj ↦ q.elem k s) hγ
      refine heq_of_map_eqToHom A heq ?_
      rw [PartialLine.restrict_atI]
      dsimp only [idEquivLine]
      rw [PartialFiberPath.restrict_path_atI]
      refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
      exact map_eq_of_hom_eq A (by
        change 𝟙 W ≫ (eqToHom heq).hom = 𝟙 W ≫ 𝟙 W
        rw [el_eqToHom_hom heq]; simp) _)
    (by
      have heq := congrArg (fun q : CtxPath I Γ e₂.obj ↦ q.elem (𝟙 e₂.obj) ⊥) hγ
      refine heq_of_map_eqToHom A heq ?_
      refine ((map_comp_apply A _ _ _).symm.trans
        ((map_comp_apply A _ _ _).symm.trans ?_)).trans (map_comp_apply A _ _ _)
      exact map_eq_of_hom_eq A (by
        change 𝟙 e₁.obj ≫ h.hom ≫ (eqToHom heq).hom = h.hom ≫ 𝟙 e₂.obj
        rw [el_eqToHom_hom heq]; simp) a)
    ha₁ (idEquivBase_face e₂ (A.map h a) (I.facePresheaf.map h.hom χ) (t.restrict h) (p.restrict h))
    g r
  have heqG := congrArg (fun q : CtxPath I Γ e₂.obj ↦ q.elem g r) hγ
  have hstep : A.map (homRestrictShift h g)
        (fillVal hI cA ((constCtxPath I e₁).restrict h.hom) (I.facePresheaf.map h.hom χ)
          ((idEquivLine e₁ a χ t p).restrict h.hom)
          (A.map ((constCtxPath I e₁).homBotRestrict h.hom) (A.map (homRestrict e₁ (𝟙 e₁.obj)) a))
          ha₁ g r) =
      A.map (eqToHom heqG)
        (fillVal hI cA ((constCtxPath I e₁).restrict h.hom) (I.facePresheaf.map h.hom χ)
          ((idEquivLine e₁ a χ t p).restrict h.hom)
          (A.map ((constCtxPath I e₁).homBotRestrict h.hom) (A.map (homRestrict e₁ (𝟙 e₁.obj)) a))
          ha₁ g r) :=
    map_eq_of_hom_eq A (by rw [el_eqToHom_hom heqG]; simp [homRestrictShift_hom]) _
  exact hstep.trans (map_eqToHom_eq_of_heq A heqG hcongr)

/-- Cubical equivalence structure `IsEquivMap I (𝟙 A)` on the identity morphism of any fibrant
type `A` (Cohen et al. 2016, §6.1). -/
noncomputable def idEquivMap {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A) :
    IsEquivMap I (𝟙 A) where
  preimage {e} a χ t p := A.map (homRestrictIdInv e) (idEquivFill hI cA e a χ t p (𝟙 e.obj) ⊤)
  path {e} a χ t p :=
    { atI := fun f r ↦ idEquivFill hI cA e a χ t p f (dmRev r)
      natural := fun f g r ↦ by
        have hfn := fillVal_natural hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
          (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) f g (dmRev r)
        change A.map ((constCtxPath I e).homComp f g (dmRev r))
            (fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
              (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) f (dmRev r)) =
          fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
            (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) (f ≫ g)
            (dmRev (I.carrier.map g r))
        rw [hfn, I.map_dmRev g r]
      at_zero := fun {Y} f ↦ by
        dsimp only [idEquivFill]
        have hfn := fillVal_natural hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
          (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) (𝟙 e.obj) f ⊤
        have he : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
            (s₁ s₂ : I.carrier.obj Y) (hs : s₁ = s₂)
            (m : elemRestrict e k₁ ⟶ elemRestrict e k₂) (hm : m.hom = 𝟙 Y),
            A.map m (fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
              (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) k₁ s₁) =
            fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
              (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) k₂ s₂ := by
          rintro k₁ _ rfl s₁ _ rfl m hm
          exact (map_eq_of_hom_eq A (m₂ := 𝟙 _) hm _).trans (map_id_apply A _)
        have h1 := he (𝟙 e.obj ≫ f) f (Category.id_comp f)
          (I.carrier.map f ⊤) (dmRev (⊥ : I.carrier.obj Y))
          (by rw [I.map_top, dmRev_bot])
          (elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (Γ.map (𝟙 e.obj ≫ f) e.val) = Γ.map f e.val
            rw [map_id_apply, Category.id_comp])) rfl
        rw [← hfn] at h1
        refine h1.symm.trans ?_
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change f ≫ 𝟙 Y = 𝟙 e.obj ≫ f; simp) _
      at_one := fun {Y} f ↦ by
        dsimp only [idEquivFill]
        rw [dmRev_top]
        refine (fillVal_bot hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
          (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) f).trans ?_
        refine (map_comp_apply A _ _ _).symm.trans ?_
        exact map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ f = f; simp) a }
  preimage_face {e} a χ t p {Y} f hf := by
    dsimp only [idEquivFill]
    have hfn := fillVal_natural hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
      (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) (𝟙 e.obj) f ⊤
    have he : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
        (s₁ s₂ : I.carrier.obj Y) (hs : s₁ = s₂)
        (m : elemRestrict e k₁ ⟶ elemRestrict e k₂) (hm : m.hom = 𝟙 Y),
        A.map m (fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
          (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) k₁ s₁) =
        fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
          (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) k₂ s₂ := by
      rintro k₁ _ rfl s₁ _ rfl m hm
      exact (map_eq_of_hom_eq A (m₂ := 𝟙 _) hm _).trans (map_id_apply A _)
    have h1 := he (𝟙 e.obj ≫ f) f (Category.id_comp f) (I.carrier.map f ⊤) ⊤ (I.map_top f)
      (elHom (𝟙 Y) (by
        change Γ.map (𝟙 Y) (Γ.map (𝟙 e.obj ≫ f) e.val) = Γ.map f e.val
        rw [map_id_apply, Category.id_comp])) rfl
    rw [← hfn] at h1
    have hlhs : A.map (homRestrict e f) (A.map (homRestrictIdInv e)
          (fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
            (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) (𝟙 e.obj) ⊤)) =
        fillVal hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
          (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) f ⊤ := by
      refine (?_ : _ = _).trans h1
      refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
      exact map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ f = f ≫ 𝟙 Y; simp) _
    refine hlhs.trans ((fillVal_face hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
      (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) f ⊤ hf).trans ?_)
    dsimp only [idEquivLine]
    rw [dmRev_top, (p.path f hf).at_zero (𝟙 Y), ← map_comp_apply A]
    exact (map_eq_of_hom_eq A (m₂ := 𝟙 _) (by change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y; simp) _).trans
      (map_id_apply A _)
  path_face {e} a χ t p {Y} f hf {Z} g r := by
    dsimp only [idEquivFill]
    have hfg : (I.faceSieve χ).arrows (f ≫ g).unop := (I.faceSieve χ).downward_closed hf g.unop
    refine (congrArg (A.map (homRestrictShift (homRestrict e f) g))
      (fillVal_face hI cA (constCtxPath I e) χ (idEquivLine e a χ t p)
        (A.map (homRestrict e (𝟙 e.obj)) a) (idEquivBase_face e a χ t p) (f ≫ g) (dmRev r)
        hfg)).trans ?_
    dsimp only [idEquivLine]
    rw [dmRev_dmRev, ← p.natural f g hf (𝟙 Z) r]
    refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)
    have hstep : ∀ (k₁ k₂ : Y ⟶ Z) (hk : k₁ = k₂)
        (m : elemRestrict (elemRestrict e f) k₁ ⟶ elemRestrict (elemRestrict e f) k₂)
        (hm : m.hom = 𝟙 Z),
        A.map m ((p.path f hf).atI k₁ r) = (p.path f hf).atI k₂ r := by
      rintro k₁ _ rfl m hm
      exact (map_eq_of_hom_eq A (m₂ := 𝟙 _) hm _).trans (map_id_apply A _)
    exact hstep (g ≫ 𝟙 Z) g (Category.comp_id g) _ (by change 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
  preimage_natural {e₁ e₂} h a χ t p := by
    have hsh := idEquivFill_shift hI cA h a χ t p (𝟙 e₂.obj) ⊤
    have hfn := fillVal_natural hI cA (constCtxPath I e₁) χ (idEquivLine e₁ a χ t p)
      (A.map (homRestrict e₁ (𝟙 e₁.obj)) a) (idEquivBase_face e₁ a χ t p) (𝟙 e₁.obj) h.hom ⊤
    have he : ∀ (k₁ k₂ : e₁.obj ⟶ e₂.obj) (hk : k₁ = k₂)
        (s₁ s₂ : I.carrier.obj e₂.obj) (hs : s₁ = s₂)
        (m₁ : elemRestrict e₁ k₁ ⟶ e₂) (m₂ : elemRestrict e₁ k₂ ⟶ e₂) (hm : m₁.hom = m₂.hom),
        A.map m₁ (idEquivFill hI cA e₁ a χ t p k₁ s₁) =
        A.map m₂ (idEquivFill hI cA e₁ a χ t p k₂ s₂) := by
      rintro k₁ _ rfl s₁ _ rfl m₁ m₂ hm
      exact map_eq_of_hom_eq A hm _
    have hmid := he (𝟙 e₁.obj ≫ h.hom) (h.hom ≫ 𝟙 e₂.obj) (by simp)
      (I.carrier.map h.hom ⊤) ⊤ (I.map_top h.hom)
      (elHom (𝟙 e₂.obj) (by
        change Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val) = e₂.val
        rw [map_id_apply, Category.id_comp, h.map_val]))
      (homRestrictShift h (𝟙 e₂.obj) ≫ homRestrictIdInv e₂)
      (by change 𝟙 e₂.obj = 𝟙 e₂.obj ≫ 𝟙 e₂.obj; simp)
    change A.map h (A.map (homRestrictIdInv e₁) (idEquivFill hI cA e₁ a χ t p (𝟙 e₁.obj) ⊤)) =
      A.map (homRestrictIdInv e₂) (idEquivFill hI cA e₂ (A.map h a) (I.facePresheaf.map h.hom χ)
        (t.restrict h) (p.restrict h) (𝟙 e₂.obj) ⊤)
    refine (?_ : _ = A.map (homRestrictIdInv e₂)
        (A.map (homRestrictShift h (𝟙 e₂.obj)) (idEquivFill hI cA e₁ a χ t p (h.hom ≫ 𝟙 e₂.obj) ⊤)))
      |>.trans (congrArg (A.map (homRestrictIdInv e₂)) hsh)
    refine (?_ : _ = _).trans ((hmid.trans (map_comp_apply A _ _ _)))
    dsimp only [idEquivFill]
    rw [← hfn]
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change 𝟙 e₁.obj ≫ h.hom = h.hom ≫ 𝟙 e₂.obj; simp) _
  path_natural {e₁ e₂} h a χ t p {Z} g r := idEquivFill_shift hI cA h a χ t p g (dmRev r)

end IdEquiv

/-! ### Backward Kan Transport and Its Equivalence Structure (CCHM §7.1) -/

section BackFillEquiv

variable {B : Type u} [Category.{v} B]

/-- Local De Morgan algebra instance on the internal interval `I` for backward filling. -/
local instance instDMBackFill (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

/-- Endpoint face `(r = 0) ⊔ (r = 1)` at stage `Y`. -/
@[expose]
def endFace {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive) {Y : Bᵒᵖ}
    (r : I.carrier.obj Y) : I.facePresheaf.obj Y :=
  @Max.max _ (I.facePresheafDistribLattice hI Y).toMax
    (I.eqZeroToFace Y r) (I.eqOneToFace.app Y r)

theorem endFace_map {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive) {Y Z : Bᵒᵖ}
    (g : Y ⟶ Z) (r : I.carrier.obj Y) :
    I.facePresheaf.map g (endFace hI r) = endFace hI (I.carrier.map g r) := by
  apply Subtype.ext
  refine Sieve.ext fun W k ↦ ?_
  change (I.carrier.map (g ≫ k.op) (dmRev r) = ⊤ ∨ I.carrier.map (g ≫ k.op) r = ⊤) ↔
    (I.carrier.map k.op (dmRev (I.carrier.map g r)) = ⊤ ∨
      I.carrier.map k.op (I.carrier.map g r) = ⊤)
  rw [map_comp_apply I.carrier g k.op (dmRev r), map_comp_apply I.carrier g k.op r,
    I.map_dmRev g r]

/-- If `dmRev r = ⊤`, then `r = ⊥`. -/
theorem bot_of_dmRev_eq_top {I : InternalDeMorganAlgebra B} {Y : Bᵒᵖ}
    {r : I.carrier.obj Y} (h : dmRev r = (⊤ : I.carrier.obj Y)) : r = ⊥ := by
  have := congrArg dmRev h
  rw [dmRev_dmRev, dmRev_top] at this
  exact this

/-- Identification of `substZero` with the `0`-endpoint of `intervalCtxPath`. -/
@[expose]
def botToPath {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (e : Γ.Elements) :
    (substZero I Γ).mapElements.obj e ⟶ (intervalCtxPath I e).elem (𝟙 e.obj) ⊥ :=
  elHom (𝟙 e.obj) (by
    change extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) e.val)
        (I.carrier.map (𝟙 e.obj) (⊥ : I.carrier.obj e.obj)) =
      extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) e.val) (⊥ : I.carrier.obj e.obj)
    rw [I.map_bot])

/-- Underlying base morphism of `botToPath`. -/
theorem botToPath_hom {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (e : Γ.Elements) : (botToPath (I := I) e).hom = 𝟙 e.obj :=
  rfl

/-- Identification of the `0`-endpoint of `intervalCtxPath` with `substZero`. -/
@[expose]
def pathToBot {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (e : Γ.Elements) :
    (intervalCtxPath I e).elem (𝟙 e.obj) ⊥ ⟶ (substZero I Γ).mapElements.obj e :=
  elHom (𝟙 e.obj) (by
    change extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val))
        (I.carrier.map (𝟙 e.obj) (⊥ : I.carrier.obj e.obj)) =
      extPair (intervalTy I Γ) e.val (⊥ : I.carrier.obj e.obj)
    rw [map_id_apply, map_id_apply, I.map_bot])

/-- Identification of `substOne` with the `1`-endpoint of `intervalCtxPath`. -/
@[expose]
def topToPath {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (e : Γ.Elements) :
    (substOne I Γ).mapElements.obj e ⟶ (intervalCtxPath I e).elem (𝟙 e.obj) ⊤ :=
  elHom (𝟙 e.obj) (by
    change extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) e.val)
        (I.carrier.map (𝟙 e.obj) (⊤ : I.carrier.obj e.obj)) =
      extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) e.val) (⊤ : I.carrier.obj e.obj)
    rw [I.map_top])

/-- Underlying base morphism of `topToPath`. -/
theorem topToPath_hom {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (e : Γ.Elements) : (topToPath (I := I) e).hom = 𝟙 e.obj :=
  rfl

/-- Identification of the `1`-endpoint of `intervalCtxPath` with `substOne`. -/
@[expose]
def pathToTop {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, max u v w} B}
    (e : Γ.Elements) :
    (intervalCtxPath I e).elem (𝟙 e.obj) ⊤ ⟶ (substOne I Γ).mapElements.obj e :=
  elHom (𝟙 e.obj) (by
    change extPair (intervalTy I Γ) (Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val))
        (I.carrier.map (𝟙 e.obj) (⊤ : I.carrier.obj e.obj)) =
      extPair (intervalTy I Γ) e.val (⊤ : I.carrier.obj e.obj)
    rw [map_id_apply, map_id_apply, I.map_top])

/-- Restriction of `intervalCtxPath` along `h : e₁ ⟶ e₂`. -/
theorem intervalCtxPath_restrict {I : InternalDeMorganAlgebra B}
    {Γ : PshCtx.{u, v, max u v w} B} {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) :
    (intervalCtxPath I e₁).restrict h.hom = intervalCtxPath I e₂ := by
  apply CtxPath.ext; funext Y f r
  change extPair (intervalTy I Γ) (Γ.map (h.hom ≫ f) e₁.val) r =
    extPair (intervalTy I Γ) (Γ.map f e₂.val) r
  rw [map_comp_apply Γ, h.map_val]

/-- Backward Kan transport `E[1/i] ⟶ E[0/i]` for a fibrant family `E` over `Γ ▷ 𝕀`. -/
noncomputable def backFillTransport {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, max u v w} B} {E : PshTy.{u, v, max u v w, w₁} (extCtx Γ (intervalTy I Γ))}
    (cE : CompStruct I (extCtx Γ (intervalTy I Γ)) E) :
    substTy (substOne I Γ) E ⟶ substTy (substZero I Γ) E where
  app e := TypeCat.ofHom fun t ↦
    E.map (pathToBot e)
      (backFill hI cE (intervalCtxPath I e) (E.map (topToPath e) t) (𝟙 e.obj) ⊥)
  naturality {e₁ e₂} h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun t ↦ by
    have hγ := intervalCtxPath_restrict (I := I) h
    have hfn := backFill_natural hI cE (intervalCtxPath I e₁) (E.map (topToPath e₁) t)
      (𝟙 e₁.obj) h.hom ⊥
    have hrec := backFill_restrict hI cE (intervalCtxPath I e₁) (E.map (topToPath e₁) t)
      h.hom (𝟙 e₂.obj) ⊥
    have hcongr : HEq
        (backFill hI cE ((intervalCtxPath I e₁).restrict h.hom)
          (E.map ((intervalCtxPath I e₁).homTopRestrict h.hom) (E.map (topToPath e₁) t))
          (𝟙 e₂.obj) ⊥)
        (backFill hI cE (intervalCtxPath I e₂)
          (E.map (topToPath e₂) ((substTy (substOne I Γ) E).map h t)) (𝟙 e₂.obj) ⊥) := by
      have hstep : ∀ (γ₁ γ₂ : CtxPath I (extCtx Γ (intervalTy I Γ)) e₂.obj) (hγ' : γ₁ = γ₂)
          (x₁ : E.obj (γ₁.elem (𝟙 e₂.obj) ⊤)) (x₂ : E.obj (γ₂.elem (𝟙 e₂.obj) ⊤))
          (hx : HEq x₁ x₂),
          HEq (backFill hI cE γ₁ x₁ (𝟙 e₂.obj) ⊥) (backFill hI cE γ₂ x₂ (𝟙 e₂.obj) ⊥) := by
        rintro γ₁ _ rfl x₁ _ rfl; rfl
      refine hstep _ _ hγ _ _ ?_
      have heqT := congrArg (fun q : CtxPath I _ e₂.obj ↦ q.elem (𝟙 e₂.obj) ⊤) hγ
      refine heq_of_map_eqToHom E heqT ?_
      refine ((map_comp_apply E _ _ _).symm.trans
        ((map_comp_apply E _ _ _).symm.trans ?_)).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by
        rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, el_eqToHom_hom heqT]
        simp [topToPath_hom, CtxPath.homTopRestrict_hom]) t
    have he : ∀ (k₁ k₂ : e₁.obj ⟶ e₂.obj) (hk : k₁ = k₂)
        (r₁ r₂ : I.carrier.obj e₂.obj) (hr : r₁ = r₂)
        (m₁ : (intervalCtxPath I e₁).elem k₁ r₁ ⟶ (substZero I Γ).mapElements.obj e₂)
        (m₂ : (intervalCtxPath I e₁).elem k₂ r₂ ⟶ (substZero I Γ).mapElements.obj e₂)
        (hm : m₁.hom = m₂.hom),
        E.map m₁ (backFill hI cE (intervalCtxPath I e₁) (E.map (topToPath e₁) t) k₁ r₁) =
        E.map m₂ (backFill hI cE (intervalCtxPath I e₁) (E.map (topToPath e₁) t) k₂ r₂) := by
      rintro k₁ _ rfl r₁ _ rfl m₁ m₂ hm
      exact map_eq_of_hom_eq E hm _
    let m1 : (intervalCtxPath I e₁).elem (𝟙 e₁.obj ≫ h.hom) (I.carrier.map h.hom ⊥) ⟶
        (substZero I Γ).mapElements.obj e₂ :=
      elHom (𝟙 e₂.obj) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val))
            (I.carrier.map (𝟙 e₂.obj) (I.carrier.map h.hom ⊥)) =
          extPair (intervalTy I Γ) e₂.val (⊥ : I.carrier.obj e₂.obj)
        rw [map_id_apply, Category.id_comp, h.map_val, I.map_bot, I.map_bot])
    let m2 : ((intervalCtxPath I e₁).restrict h.hom).elem (𝟙 e₂.obj) ⊥ ⟶
        (substZero I Γ).mapElements.obj e₂ :=
      elHom (𝟙 e₂.obj) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 e₂.obj) (Γ.map (h.hom ≫ 𝟙 e₂.obj) e₁.val))
            (I.carrier.map (𝟙 e₂.obj) (⊥ : I.carrier.obj e₂.obj)) =
          extPair (intervalTy I Γ) e₂.val (⊥ : I.carrier.obj e₂.obj)
        rw [map_id_apply, Category.comp_id, h.map_val, I.map_bot])
    have hlhs : (substTy (substZero I Γ) E).map h (E.map (pathToBot e₁)
          (backFill hI cE (intervalCtxPath I e₁) (E.map (topToPath e₁) t) (𝟙 e₁.obj) ⊥)) =
        E.map m1 (backFill hI cE (intervalCtxPath I e₁) (E.map (topToPath e₁) t)
          (𝟙 e₁.obj ≫ h.hom) (I.carrier.map h.hom ⊥)) := by
      rw [← hfn]
      refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by
        simp [pathToBot, CtxPath.homComp_hom, m1]) _
    have heqB := congrArg (fun q : CtxPath I _ e₂.obj ↦ q.elem (𝟙 e₂.obj) ⊥) hγ
    have hmap : E.map m2 (backFill hI cE ((intervalCtxPath I e₁).restrict h.hom)
          (E.map ((intervalCtxPath I e₁).homTopRestrict h.hom) (E.map (topToPath e₁) t))
          (𝟙 e₂.obj) ⊥) =
        E.map (pathToBot e₂) (E.map (eqToHom heqB)
          (backFill hI cE ((intervalCtxPath I e₁).restrict h.hom)
            (E.map ((intervalCtxPath I e₁).homTopRestrict h.hom) (E.map (topToPath e₁) t))
            (𝟙 e₂.obj) ⊥)) := by
      refine (?_ : _ = _).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by
        change 𝟙 e₂.obj = (eqToHom heqB).hom ≫ 𝟙 e₂.obj
        rw [el_eqToHom_hom heqB]; simp) _
    exact (hlhs.trans ((he (𝟙 e₁.obj ≫ h.hom) (h.hom ≫ 𝟙 e₂.obj) (by simp)
      (I.carrier.map h.hom ⊥) ⊥ (I.map_bot h.hom) m1 m2 rfl).trans
      ((congrArg (E.map m2) hrec).trans
        (hmap.trans (congrArg (E.map (pathToBot e₂))
          (map_eqToHom_eq_of_heq E heqB hcongr)))))).symm

/-- Restriction formula for `backFillTransport`. -/
theorem backFillTransport_eval_restrict {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, max u v w} B} {E : PshTy.{u, v, max u v w, w₁} (extCtx Γ (intervalTy I Γ))}
    (cE : CompStruct I (extCtx Γ (intervalTy I Γ)) E)
    (e : Γ.Elements) (t : (substTy (substOne I Γ) E).obj e) {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    (substTy (substZero I Γ) E).map (homRestrict e f) ((backFillTransport hI cE).app e t) =
      backFill hI cE (intervalCtxPath I e) (E.map (topToPath e) t) f ⊥ := by
  have hfn := backFill_natural hI cE (intervalCtxPath I e) (E.map (topToPath e) t) (𝟙 e.obj) f ⊥
  have he : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
      (r₁ r₂ : I.carrier.obj Y) (hr : r₁ = r₂)
      (m : (intervalCtxPath I e).elem k₁ r₁ ⟶ (intervalCtxPath I e).elem k₂ r₂) (hm : m.hom = 𝟙 Y),
      E.map m (backFill hI cE (intervalCtxPath I e) (E.map (topToPath e) t) k₁ r₁) =
        backFill hI cE (intervalCtxPath I e) (E.map (topToPath e) t) k₂ r₂ := by
    rintro k₁ _ rfl r₁ _ rfl m hm
    exact (map_eq_of_hom_eq E (m₂ := 𝟙 _) hm _).trans (map_id_apply E _)
  have h1 := he (𝟙 e.obj ≫ f) f (Category.id_comp f) (I.carrier.map f ⊥) ⊥ (I.map_bot f)
    (elHom (𝟙 Y) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 e.obj ≫ f) e.val))
          (I.carrier.map (𝟙 Y) (I.carrier.map f ⊥)) =
        extPair (intervalTy I Γ) (Γ.map f e.val) (⊥ : I.carrier.obj Y)
      rw [map_id_apply, Category.id_comp, I.map_bot, I.map_bot])) rfl
  rw [← hfn] at h1
  refine (?_ : _ = _).trans h1
  refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
  exact map_eq_of_hom_eq E (by change 𝟙 e.obj ≫ f = f ≫ 𝟙 Y; simp) _

/-! #### Step 1: Filling `b` over `(r = 0) ⊔ (r = 1)` -/

section BFStep1

variable {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
  {Γ : PshCtx.{u, v, max u v w} B} {E : PshTy.{u, v, max u v w, w₁} (extCtx Γ (intervalTy I Γ))}
  (cE : CompStruct I (extCtx Γ (intervalTy I Γ)) E)

/-- Constant path along `(intervalCtxPath I e).elem f r` for Step 1 of `backFillEquiv`. -/
@[expose]
noncomputable def bf1Path (e : Γ.Elements) {Y : Bᵒᵖ} (f : e.obj ⟶ Y)
    (r : I.carrier.obj Y) : CtxPath I (extCtx Γ (intervalTy I Γ)) Y :=
  constCtxPath I ((intervalCtxPath I e).elem f r)

private noncomputable def bf1Line (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) (r : I.carrier.obj Y) :
    PartialLine I E (bf1Path e f r) (endFace hI r) where
  atI {Z} g j hg := by
    classical
    by_cases h0 : I.carrier.map g (dmRev r) = (⊤ : I.carrier.obj Z)
    · have hr0 : I.carrier.map g r = ⊥ :=
        bot_of_dmRev_eq_top (by rw [← I.map_dmRev g r]; exact h0)
      exact E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map g (Γ.map f e.val)))
            (I.carrier.map (𝟙 Z) (⊥ : I.carrier.obj Z)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (I.carrier.map g r)
        rw [map_id_apply, I.map_bot, hr0])) ((p.path f hf).atI g j)
    · have hr1 : I.carrier.map g r = ⊤ := hg.resolve_left h0
      exact E.map (elHom g (by
        change extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val))
            (I.carrier.map g (⊤ : I.carrier.obj Y)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (I.carrier.map g r)
        rw [I.map_top, hr1])) (t.val f hf)
  natural {Z W} g k j hg := by
    classical
    by_cases h0 : I.carrier.map g (dmRev r) = (⊤ : I.carrier.obj Z)
    · have h0' : I.carrier.map (g ≫ k) (dmRev r) = (⊤ : I.carrier.obj W) := by
        rw [map_comp_apply I.carrier, h0, I.map_top]
      simp only [h0, h0', ↓reduceDIte]
      have hpn := (p.path f hf).natural g k j
      rw [← hpn]
      refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by change 𝟙 Z ≫ k = k ≫ 𝟙 W; simp) _
    · have hr1 : I.carrier.map g r = ⊤ := hg.resolve_left h0
      have hr1' : I.carrier.map (g ≫ k) r = ⊤ := by
        rw [map_comp_apply I.carrier, hr1, I.map_top]
      have h0' : ¬ (I.carrier.map (g ≫ k) (dmRev r) = (⊤ : I.carrier.obj W)) := by
        intro hbot
        have hbot' : I.carrier.map (g ≫ k) r = ⊥ :=
          bot_of_dmRev_eq_top (by rw [← I.map_dmRev (g ≫ k) r]; exact hbot)
        exact (hI W).bot_ne_top (hbot'.symm.trans hr1')
      simp only [h0, h0', ↓reduceDIte]
      rw [← map_comp_apply E]
      exact map_eq_of_hom_eq E (by simp [CtxPath.homComp_hom]) _

private noncomputable def bf1Base (e : Γ.Elements)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) (r : I.carrier.obj Y) :
    E.obj ((bf1Path e f r).elem (𝟙 Y) ⊥) :=
  backFill hI cE (intervalCtxPath I (elemRestrict e f))
    (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y) (I.carrier.map (𝟙 Y) r)

private theorem bf1Base_face (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) (r : I.carrier.obj Y)
    {Z : Bᵒᵖ} (g : Y ⟶ Z) (hg : (I.faceSieve (endFace hI r)).arrows g.unop) :
    E.map ((bf1Path e f r).homBot g) (bf1Base hI cE e χ t f hf r) =
      (bf1Line hI cE e a χ t p f hf r).atI g ⊥ hg := by
  classical
  dsimp only [bf1Line, bf1Base]
  have hfn := backFill_natural hI cE (intervalCtxPath I (elemRestrict e f))
    (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y) g (I.carrier.map (𝟙 Y) r)
  have he : ∀ (k₁ k₂ : Y ⟶ Z) (hk : k₁ = k₂)
      (s₁ s₂ : I.carrier.obj Z) (hs : s₁ = s₂)
      (m₁ : (intervalCtxPath I (elemRestrict e f)).elem k₁ s₁ ⟶ (bf1Path e f r).elem g ⊥)
      (m₂ : (intervalCtxPath I (elemRestrict e f)).elem k₂ s₂ ⟶ (bf1Path e f r).elem g ⊥)
      (hm : m₁.hom = m₂.hom),
      E.map m₁ (backFill hI cE (intervalCtxPath I (elemRestrict e f))
        (E.map (topToPath (elemRestrict e f)) (t.val f hf)) k₁ s₁) =
      E.map m₂ (backFill hI cE (intervalCtxPath I (elemRestrict e f))
        (E.map (topToPath (elemRestrict e f)) (t.val f hf)) k₂ s₂) := by
    rintro k₁ _ rfl s₁ _ rfl m₁ m₂ hm
    exact map_eq_of_hom_eq E hm _
  by_cases h0 : I.carrier.map g (dmRev r) = (⊤ : I.carrier.obj Z)
  · simp only [h0, ↓reduceDIte]
    have hr0 : I.carrier.map g r = ⊥ :=
      bot_of_dmRev_eq_top (by rw [← I.map_dmRev g r]; exact h0)
    rw [(p.path f hf).at_zero g, backFillTransport_eval_restrict hI cE (elemRestrict e f)
      (t.val f hf) g]
    have hstep := he (𝟙 Y ≫ g) g (Category.id_comp g)
      (I.carrier.map g (I.carrier.map (𝟙 Y) r)) ⊥
      (by rw [map_id_apply, hr0])
      (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ g) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map g (I.carrier.map (𝟙 Y) r))) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (I.carrier.map g r)
        rw [map_id_apply, map_id_apply, Category.id_comp, map_id_apply]))
      (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map g (Γ.map f e.val)))
            (I.carrier.map (𝟙 Z) (⊥ : I.carrier.obj Z)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (I.carrier.map g r)
        rw [map_id_apply, I.map_bot, hr0])) rfl
    rw [← hfn] at hstep
    refine (?_ : _ = _).trans hstep
    refine (?_ : _ = _).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by change g = g ≫ 𝟙 Z; simp) _
  · simp only [h0, ↓reduceDIte]
    have hr1 : I.carrier.map g r = ⊤ := hg.resolve_left h0
    have htop := backFill_top hI cE (intervalCtxPath I (elemRestrict e f))
      (E.map (topToPath (elemRestrict e f)) (t.val f hf))
    have hfn' := backFill_natural hI cE (intervalCtxPath I (elemRestrict e f))
      (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y) g ⊤
    have he2 : ∀ (s₁ s₂ : I.carrier.obj Z) (hs : s₁ = s₂)
        (m₁ : (intervalCtxPath I (elemRestrict e f)).elem (𝟙 Y ≫ g) s₁ ⟶ (bf1Path e f r).elem g ⊥)
        (m₂ : (intervalCtxPath I (elemRestrict e f)).elem (𝟙 Y ≫ g) s₂ ⟶ (bf1Path e f r).elem g ⊥)
        (hm : m₁.hom = m₂.hom),
        E.map m₁ (backFill hI cE (intervalCtxPath I (elemRestrict e f))
          (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y ≫ g) s₁) =
        E.map m₂ (backFill hI cE (intervalCtxPath I (elemRestrict e f))
          (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y ≫ g) s₂) := by
      rintro s₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
    let m1 : (intervalCtxPath I (elemRestrict e f)).elem (𝟙 Y ≫ g)
          (I.carrier.map g (I.carrier.map (𝟙 Y) r)) ⟶ (bf1Path e f r).elem g ⊥ :=
      elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ g) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map g (I.carrier.map (𝟙 Y) r))) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (I.carrier.map g r)
        rw [map_id_apply, map_id_apply, Category.id_comp, map_id_apply])
    let m2 : (intervalCtxPath I (elemRestrict e f)).elem (𝟙 Y ≫ g) (I.carrier.map g ⊤) ⟶
        (bf1Path e f r).elem g ⊥ :=
      elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ g) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map g ⊤)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (I.carrier.map g r)
        rw [map_id_apply, map_id_apply, Category.id_comp, I.map_top, hr1])
    have hlhs : E.map ((bf1Path e f r).homBot g)
          (backFill hI cE (intervalCtxPath I (elemRestrict e f))
            (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y) (I.carrier.map (𝟙 Y) r)) =
        E.map m1 (backFill hI cE (intervalCtxPath I (elemRestrict e f))
          (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y ≫ g)
          (I.carrier.map g (I.carrier.map (𝟙 Y) r))) := by
      rw [← hfn, ← map_comp_apply E]
      exact map_eq_of_hom_eq E (by simp [CtxPath.homBot_hom, CtxPath.homComp_hom, m1]) _
    rw [hlhs, he2 (I.carrier.map g (I.carrier.map (𝟙 Y) r)) (I.carrier.map g ⊤)
      (by rw [map_id_apply, hr1, I.map_top]) m1 m2 rfl, ← hfn', htop,
      ← map_comp_apply E, ← map_comp_apply E]
    exact map_eq_of_hom_eq E (by simp [m2, CtxPath.homComp_hom, topToPath_hom]) _

/-- Step 1 filler `b` over `(r = 0) ⊔ (r = 1)` for `backFillEquiv`. -/
noncomputable def bf1Val (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) (r : I.carrier.obj Y)
    {Z : Bᵒᵖ} (g : Y ⟶ Z) (j : I.carrier.obj Z) :
    E.obj ((bf1Path e f r).elem g j) :=
  fillVal hI cE (bf1Path e f r) (endFace hI r) (bf1Line hI cE e a χ t p f hf r)
    (bf1Base hI cE e χ t f hf r) (bf1Base_face hI cE e a χ t p f hf r) g j

/-- Evaluation of `bf1Val` at `j = ⊥`. -/
theorem bf1Val_bot (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) (r : I.carrier.obj Y) :
    E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) r)) =
          extPair (intervalTy I Γ) (Γ.map f e.val) r
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply]) :
        (bf1Path e f r).elem (𝟙 Y) ⊥ ⟶ (intervalCtxPath I e).elem f r)
      (bf1Val hI cE e a χ t p f hf r (𝟙 Y) ⊥) =
    E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Y) r) =
          extPair (intervalTy I Γ) (Γ.map f e.val) r
        rw [map_id_apply, map_id_apply, map_id_apply]) :
        (intervalCtxPath I (elemRestrict e f)).elem (𝟙 Y) r ⟶ (intervalCtxPath I e).elem f r)
      (backFill hI cE (intervalCtxPath I (elemRestrict e f))
        (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y) r) := by
  dsimp only [bf1Val]
  rw [fillVal_bot]
  dsimp only [bf1Base]
  have he : ∀ (s₁ s₂ : I.carrier.obj Y) (hs : s₁ = s₂)
      (m₁ : (intervalCtxPath I (elemRestrict e f)).elem (𝟙 Y) s₁ ⟶
        (intervalCtxPath I e).elem f r)
      (m₂ : (intervalCtxPath I (elemRestrict e f)).elem (𝟙 Y) s₂ ⟶
        (intervalCtxPath I e).elem f r) (hm : m₁.hom = m₂.hom),
      E.map m₁ (backFill hI cE (intervalCtxPath I (elemRestrict e f))
        (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y) s₁) =
      E.map m₂ (backFill hI cE (intervalCtxPath I (elemRestrict e f))
        (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y) s₂) := by
    rintro s₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
  refine (map_comp_apply E _ _ _).symm.trans ?_
  exact he (I.carrier.map (𝟙 Y) r) r (map_id_apply I.carrier r) _ _
    (by change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y; simp)

/-- Evaluation of `bf1Val` at `r = ⊥`. -/
theorem bf1Val_at_zero (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) (j : I.carrier.obj Y) :
    E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) (⊥ : I.carrier.obj Y))) =
          extPair (intervalTy I Γ) (Γ.map f e.val) (⊥ : I.carrier.obj Y)
        rw [map_id_apply, map_id_apply, I.map_bot, I.map_bot]) :
        (bf1Path e f ⊥).elem (𝟙 Y) j ⟶ (intervalCtxPath I e).elem f ⊥)
      (bf1Val hI cE e a χ t p f hf ⊥ (𝟙 Y) j) =
    E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Y) (⊥ : I.carrier.obj Y)) =
          extPair (intervalTy I Γ) (Γ.map f e.val) (⊥ : I.carrier.obj Y)
        rw [map_id_apply, map_id_apply, I.map_bot]) :
        (substZero I Γ).mapElements.obj (elemRestrict (elemRestrict e f) (𝟙 Y)) ⟶
          (intervalCtxPath I e).elem f ⊥)
      ((p.path f hf).atI (𝟙 Y) j) := by
  classical
  dsimp only [bf1Val]
  have hmem : (I.faceSieve (endFace hI (⊥ : I.carrier.obj Y))).arrows (𝟙 Y).unop :=
    Or.inl (by change I.carrier.map (𝟙 Y) (dmRev ⊥) = ⊤; rw [dmRev_bot, I.map_top])
  rw [fillVal_face hI cE _ _ _ _ _ (𝟙 Y) j hmem]
  dsimp only [bf1Line]
  have h0 : I.carrier.map (𝟙 Y) (dmRev (⊥ : I.carrier.obj Y)) = (⊤ : I.carrier.obj Y) := by
    rw [dmRev_bot, I.map_top]
  simp only [h0, ↓reduceDIte, ← map_comp_apply E]
  exact map_eq_of_hom_eq E (by simp) _

/-- Evaluation of `bf1Val` at `r = ⊤`. -/
theorem bf1Val_at_one (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) (j : I.carrier.obj Y) :
    E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) (⊤ : I.carrier.obj Y))) =
          extPair (intervalTy I Γ) (Γ.map f e.val) (⊤ : I.carrier.obj Y)
        rw [map_id_apply, map_id_apply, I.map_top, I.map_top]))
      (bf1Val hI cE e a χ t p f hf ⊤ (𝟙 Y) j) = t.val f hf := by
  classical
  dsimp only [bf1Val]
  have hmem : (I.faceSieve (endFace hI (⊤ : I.carrier.obj Y))).arrows (𝟙 Y).unop :=
    Or.inr (by change I.carrier.map (𝟙 Y) (⊤ : I.carrier.obj Y) = ⊤; exact I.map_top _)
  rw [fillVal_face hI cE _ _ _ _ _ (𝟙 Y) j hmem]
  dsimp only [bf1Line]
  have h0 : ¬ (I.carrier.map (𝟙 Y) (dmRev (⊤ : I.carrier.obj Y)) = (⊤ : I.carrier.obj Y)) := by
    rw [dmRev_top, I.map_bot]; exact (hI Y).bot_ne_top
  simp only [h0, ↓reduceDIte, ← map_comp_apply E]
  exact (map_eq_of_hom_eq E (m₂ := 𝟙 _) (by simp) _).trans (map_id_apply E _)

/-- Naturality of `bf1Val` along `k : Y ⟶ Z`. -/
theorem bf1Val_natural (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (k : Y ⟶ Z)
    (hf : (I.faceSieve χ).arrows f.unop) (r j : I.carrier.obj Y) :
    let hfk := (I.faceSieve χ).downward_closed hf k.unop
    E.map (elHom k (by
        change extPair (intervalTy I Γ) (Γ.map k (Γ.map (𝟙 Y) (Γ.map f e.val)))
            (I.carrier.map k (I.carrier.map (𝟙 Y) r)) =
          extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val))
            (I.carrier.map (𝟙 Z) (I.carrier.map k r))
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]))
      (bf1Val hI cE e a χ t p f hf r (𝟙 Y) j) =
    bf1Val hI cE e a χ t p (f ≫ k) hfk (I.carrier.map k r) (𝟙 Z) (I.carrier.map k j) := by
  intro hfk
  dsimp only [bf1Val]
  have hfn := fillVal_natural hI cE (bf1Path e f r) (endFace hI r)
    (bf1Line hI cE e a χ t p f hf r) (bf1Base hI cE e χ t f hf r)
    (bf1Base_face hI cE e a χ t p f hf r) (𝟙 Y) k j
  have hγ : (bf1Path e f r).restrict k = bf1Path e (f ≫ k) (I.carrier.map k r) := by
    apply CtxPath.ext; funext W l _
    change extPair (intervalTy I Γ) (Γ.map (k ≫ l) (Γ.map f e.val)) (I.carrier.map (k ≫ l) r) =
      extPair (intervalTy I Γ) (Γ.map l (Γ.map (f ≫ k) e.val)) (I.carrier.map l (I.carrier.map k r))
    rw [map_comp_apply Γ, map_comp_apply Γ, map_comp_apply I.carrier]
  have hφ := endFace_map hI k r
  have ha₁ : ∀ {W : Bᵒᵖ} (l : Z ⟶ W)
      (hl : (I.faceSieve (I.facePresheaf.map k (endFace hI r))).arrows l.unop),
      E.map (((bf1Path e f r).restrict k).homBot l)
        (E.map ((bf1Path e f r).homBotRestrict k) (bf1Base hI cE e χ t f hf r)) =
      ((bf1Line hI cE e a χ t p f hf r).restrict k).atI l ⊥ hl := fun {W} l hl ↦ by
    refine ((map_comp_apply E _ _ _).symm.trans ?_).trans
      (bf1Base_face hI cE e a χ t p f hf r (k ≫ l) hl)
    exact map_eq_of_hom_eq E (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) _
  have hrec := fillVal_restrict hI cE (bf1Path e f r) (endFace hI r)
    (bf1Line hI cE e a χ t p f hf r) (bf1Base hI cE e χ t f hf r)
    (bf1Base_face hI cE e a χ t p f hf r) k (𝟙 Z) (I.carrier.map k j) ha₁
  have hcongr := fillVal_congr hI cE hγ hφ
    (u₁ := (bf1Line hI cE e a χ t p f hf r).restrict k)
    (u₂ := bf1Line hI cE e a χ t p (f ≫ k) hfk (I.carrier.map k r))
    (a₁ := E.map ((bf1Path e f r).homBotRestrict k) (bf1Base hI cE e χ t f hf r))
    (a₂ := bf1Base hI cE e χ t (f ≫ k) hfk (I.carrier.map k r))
    (PartialLine.heq_of_atI_heq hγ hφ fun {W} l s h₁ h₂ ↦ by
      classical
      have heq := congrArg (fun q : CtxPath I _ Z ↦ q.elem l s) hγ
      refine heq_of_map_eqToHom E heq ?_
      rw [PartialLine.restrict_atI]
      dsimp only [bf1Line]
      have hiff : I.carrier.map (k ≫ l) (dmRev r) = (⊤ : I.carrier.obj W) ↔
          I.carrier.map l (dmRev (I.carrier.map k r)) = (⊤ : I.carrier.obj W) := by
        rw [map_comp_apply I.carrier, I.map_dmRev k r]
      by_cases h0 : I.carrier.map (k ≫ l) (dmRev r) = (⊤ : I.carrier.obj W)
      · have h0' : I.carrier.map l (dmRev (I.carrier.map k r)) = (⊤ : I.carrier.obj W) :=
          hiff.mp h0
        simp only [h0, h0', ↓reduceDIte]
        rw [← p.natural f k hf l s]
        refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
        exact map_eq_of_hom_eq E (by
          change 𝟙 W ≫ (eqToHom heq).hom = 𝟙 W ≫ 𝟙 W
          rw [el_eqToHom_hom heq]; simp) _
      · have h0' : ¬ (I.carrier.map l (dmRev (I.carrier.map k r)) = (⊤ : I.carrier.obj W)) :=
          fun hc ↦ h0 (hiff.mpr hc)
        simp only [h0, h0', ↓reduceDIte]
        rw [← t.natural f k hf]
        refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
        exact map_eq_of_hom_eq E (by
          change (k ≫ l) ≫ (eqToHom heq).hom = k ≫ l
          rw [el_eqToHom_hom heq]; simp) _)
    (by
      have heqB := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) ⊥) hγ
      refine heq_of_map_eqToHom E heqB ?_
      dsimp only [bf1Base]
      have hbn := backFill_natural hI cE (intervalCtxPath I (elemRestrict e f))
        (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y) k (I.carrier.map (𝟙 Y) r)
      have hbr := backFill_restrict hI cE (intervalCtxPath I (elemRestrict e f))
        (E.map (topToPath (elemRestrict e f)) (t.val f hf)) k (𝟙 Z)
        (I.carrier.map (𝟙 Z) (I.carrier.map k r))
      have hγi : (intervalCtxPath I (elemRestrict e f)).restrict k =
          intervalCtxPath I (elemRestrict e (f ≫ k)) :=
        intervalCtxPath_restrict (I := I) (homRestrictComp e f k)
      have hcast : ∀ (γ₁ γ₂ : CtxPath I (extCtx Γ (intervalTy I Γ)) Z) (hγ' : γ₁ = γ₂)
          (x₁ : E.obj (γ₁.elem (𝟙 Z) ⊤)) (x₂ : E.obj (γ₂.elem (𝟙 Z) ⊤)) (hx : HEq x₁ x₂),
          HEq (backFill hI cE γ₁ x₁ (𝟙 Z) (I.carrier.map (𝟙 Z) (I.carrier.map k r)))
            (backFill hI cE γ₂ x₂ (𝟙 Z) (I.carrier.map (𝟙 Z) (I.carrier.map k r))) := by
        rintro γ₁ _ rfl x₁ _ rfl; rfl
      have hbc : HEq
          (backFill hI cE ((intervalCtxPath I (elemRestrict e f)).restrict k)
            (E.map ((intervalCtxPath I (elemRestrict e f)).homTopRestrict k)
              (E.map (topToPath (elemRestrict e f)) (t.val f hf)))
            (𝟙 Z) (I.carrier.map (𝟙 Z) (I.carrier.map k r)))
          (backFill hI cE (intervalCtxPath I (elemRestrict e (f ≫ k)))
            (E.map (topToPath (elemRestrict e (f ≫ k))) (t.val (f ≫ k) hfk))
            (𝟙 Z) (I.carrier.map (𝟙 Z) (I.carrier.map k r))) := by
        refine hcast _ _ hγi _ _ ?_
        have heqT := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) ⊤) hγi
        refine heq_of_map_eqToHom E heqT ?_
        rw [← t.natural f k hf]
        refine ((map_comp_apply E _ _ _).symm.trans
          ((map_comp_apply E _ _ _).symm.trans ?_)).trans (map_comp_apply E _ _ _)
        exact map_eq_of_hom_eq E (by
          change 𝟙 Y ≫ k ≫ (eqToHom heqT).hom = k ≫ 𝟙 Z
          rw [el_eqToHom_hom heqT]; simp) _
      have he : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
          (s₁ s₂ : I.carrier.obj Z) (hs : s₁ = s₂)
          (m₁ : (intervalCtxPath I (elemRestrict e f)).elem q₁ s₁ ⟶
            (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) ⊥)
          (m₂ : (intervalCtxPath I (elemRestrict e f)).elem q₂ s₂ ⟶
            (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) ⊥)
          (hm : m₁.hom = m₂.hom),
          E.map m₁ (backFill hI cE (intervalCtxPath I (elemRestrict e f))
            (E.map (topToPath (elemRestrict e f)) (t.val f hf)) q₁ s₁) =
          E.map m₂ (backFill hI cE (intervalCtxPath I (elemRestrict e f))
            (E.map (topToPath (elemRestrict e f)) (t.val f hf)) q₂ s₂) := by
        rintro q₁ _ rfl s₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
      have heqM2 : ((intervalCtxPath I (elemRestrict e f)).restrict k).elem (𝟙 Z)
            (I.carrier.map (𝟙 Z) (I.carrier.map k r)) =
          (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) ⊥ :=
        congrArg (fun q : CtxPath I _ Z ↦
          q.elem (𝟙 Z) (I.carrier.map (𝟙 Z) (I.carrier.map k r))) hγi
      let m2 : ((intervalCtxPath I (elemRestrict e f)).restrict k).elem (𝟙 Z)
            (I.carrier.map (𝟙 Z) (I.carrier.map k r)) ⟶
          (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) ⊥ :=
        eqToHom heqM2
      have hlhs : E.map (eqToHom heqB)
            (E.map ((bf1Path e f r).homBotRestrict k)
              (backFill hI cE (intervalCtxPath I (elemRestrict e f))
                (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (𝟙 Y)
                (I.carrier.map (𝟙 Y) r))) =
          E.map m2 (backFill hI cE (intervalCtxPath I (elemRestrict e f))
            (E.map (topToPath (elemRestrict e f)) (t.val f hf)) (k ≫ 𝟙 Z)
            (I.carrier.map (𝟙 Z) (I.carrier.map k r))) := by
        have hstep := he (𝟙 Y ≫ k) (k ≫ 𝟙 Z) (by simp)
          (I.carrier.map k (I.carrier.map (𝟙 Y) r)) (I.carrier.map (𝟙 Z) (I.carrier.map k r))
          (by rw [map_id_apply, map_id_apply])
          (elHom (𝟙 Z) (by
            change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ k) (Γ.map f e.val)))
                (I.carrier.map (𝟙 Z) (I.carrier.map k (I.carrier.map (𝟙 Y) r))) =
              extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val))
                (I.carrier.map (𝟙 Z) (I.carrier.map k r))
            simp) :
              (intervalCtxPath I (elemRestrict e f)).elem (𝟙 Y ≫ k)
                (I.carrier.map k (I.carrier.map (𝟙 Y) r)) ⟶
              (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) ⊥)
          m2 (by
            have hmeq : m2.hom = 𝟙 Z := by
              change (eqToHom heqM2).hom = 𝟙 Z
              rw [el_eqToHom_hom heqM2]; simp
            exact hmeq.symm)
        rw [← hbn] at hstep
        refine (?_ : _ = _).trans hstep
        refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
        exact map_eq_of_hom_eq E (by
          change k ≫ (eqToHom heqB).hom = k ≫ 𝟙 Z
          rw [el_eqToHom_hom heqB]; simp) _
      rw [hlhs, hbr]
      exact map_eqToHom_eq_of_heq E _ hbc)
    ha₁ (bf1Base_face hI cE e a χ t p (f ≫ k) hfk (I.carrier.map k r)) (𝟙 Z) (I.carrier.map k j)
  have heqG := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) (I.carrier.map k j)) hγ
  have he : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
      (m₁ : (bf1Path e f r).elem q₁ (I.carrier.map k j) ⟶
        (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) (I.carrier.map k j))
      (m₂ : (bf1Path e f r).elem q₂ (I.carrier.map k j) ⟶
        (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) (I.carrier.map k j))
      (hm : m₁.hom = m₂.hom),
      E.map m₁ (fillVal hI cE (bf1Path e f r) (endFace hI r) (bf1Line hI cE e a χ t p f hf r)
        (bf1Base hI cE e χ t f hf r) (bf1Base_face hI cE e a χ t p f hf r) q₁
        (I.carrier.map k j)) =
      E.map m₂ (fillVal hI cE (bf1Path e f r) (endFace hI r) (bf1Line hI cE e a χ t p f hf r)
        (bf1Base hI cE e χ t f hf r) (bf1Base_face hI cE e a χ t p f hf r) q₂
        (I.carrier.map k j)) := by
    rintro q₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
  have h1 := he (𝟙 Y ≫ k) (k ≫ 𝟙 Z) (by simp)
    (elHom (𝟙 Z) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ k) (Γ.map f e.val)))
          (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Y ≫ k) r)) =
        extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val))
          (I.carrier.map (𝟙 Z) (I.carrier.map k r))
      rw [Category.id_comp, map_comp_apply Γ]))
    (eqToHom heqG) (by change 𝟙 Z = (eqToHom heqG).hom; rw [el_eqToHom_hom heqG]; simp)
  rw [← hfn] at h1
  have hlhs : E.map (elHom k (by
        change extPair (intervalTy I Γ) (Γ.map k (Γ.map (𝟙 Y) (Γ.map f e.val)))
            (I.carrier.map k (I.carrier.map (𝟙 Y) r)) =
          extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val))
            (I.carrier.map (𝟙 Z) (I.carrier.map k r))
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]))
      (fillVal hI cE (bf1Path e f r) (endFace hI r) (bf1Line hI cE e a χ t p f hf r)
        (bf1Base hI cE e χ t f hf r) (bf1Base_face hI cE e a χ t p f hf r) (𝟙 Y) j) =
      E.map (eqToHom heqG) (fillVal hI cE (bf1Path e f r) (endFace hI r)
        (bf1Line hI cE e a χ t p f hf r) (bf1Base hI cE e χ t f hf r)
        (bf1Base_face hI cE e a χ t p f hf r) (k ≫ 𝟙 Z) (I.carrier.map k j)) := by
    refine (?_ : _ = _).trans h1
    refine (?_ : _ = _).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by simp [CtxPath.homComp_hom]) _
  rw [hlhs, hrec]
  exact map_eqToHom_eq_of_heq E heqG hcongr

/-- Restriction of `bf1Val` along `h : e₁ ⟶ e₂`. -/
theorem bf1Val_restrict {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    (a : (substTy (substZero I Γ) E).obj e₁) (χ : I.facePresheaf.obj e₁.obj)
    (t : PartialPoint I (substTy (substOne I Γ) E) e₁ χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e₁ a χ t)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (hf : (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows f.unop)
    (r j : I.carrier.obj Y) :
    E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val)))
            (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) r)) =
          extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e₂.val)) (I.carrier.map (𝟙 Y) r)
        simp [h.map_val]) :
        (bf1Path e₁ (h.hom ≫ f) r).elem (𝟙 Y) j ⟶ (bf1Path e₂ f r).elem (𝟙 Y) j)
      (bf1Val hI cE e₁ a χ t p (h.hom ≫ f) hf r (𝟙 Y) j) =
    bf1Val hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h) f hf r (𝟙 Y) j := by
  dsimp only [bf1Val]
  have hγ : bf1Path e₁ (h.hom ≫ f) r = bf1Path e₂ f r := by
    apply CtxPath.ext; funext W l _
    change extPair (intervalTy I Γ) (Γ.map l (Γ.map (h.hom ≫ f) e₁.val)) (I.carrier.map l r) =
      extPair (intervalTy I Γ) (Γ.map l (Γ.map f e₂.val)) (I.carrier.map l r)
    rw [map_comp_apply Γ, h.map_val]
  have hcongr := fillVal_congr hI cE hγ rfl
    (u₁ := bf1Line hI cE e₁ a χ t p (h.hom ≫ f) hf r)
    (u₂ := bf1Line hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h) f hf r)
    (a₁ := bf1Base hI cE e₁ χ t (h.hom ≫ f) hf r)
    (a₂ := bf1Base hI cE e₂ (I.facePresheaf.map h.hom χ) (t.restrict h) f hf r)
    (PartialLine.heq_of_atI_heq hγ rfl fun {W} l s h₁ h₂ ↦ by
      classical
      have heq := congrArg (fun q : CtxPath I _ Y ↦ q.elem l s) hγ
      refine heq_of_map_eqToHom E heq ?_
      dsimp only [bf1Line]
      by_cases h0 : I.carrier.map l (dmRev r) = (⊤ : I.carrier.obj W)
      · simp only [h0, ↓reduceDIte]
        rw [PartialFiberPath.restrict_path_atI]
        refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
        exact map_eq_of_hom_eq E (by
          rw [Functor.Elements.comp_hom, el_eqToHom_hom heq]
          simp [partialFiberPathShift_hom]) _
      · simp only [h0, ↓reduceDIte]
        rw [PartialPoint.restrict_val]
        refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
        exact map_eq_of_hom_eq E (by
          rw [Functor.Elements.comp_hom, el_eqToHom_hom heq]
          simp [homRestrictShift_hom]) _)
    (by
      have heqB := congrArg (fun q : CtxPath I _ Y ↦ q.elem (𝟙 Y) ⊥) hγ
      have hγi : intervalCtxPath I (elemRestrict e₁ (h.hom ≫ f)) =
          intervalCtxPath I (elemRestrict e₂ f) := by
        apply CtxPath.ext; funext W l s
        change extPair (intervalTy I Γ) (Γ.map l (Γ.map (h.hom ≫ f) e₁.val)) s =
          extPair (intervalTy I Γ) (Γ.map l (Γ.map f e₂.val)) s
        rw [map_comp_apply Γ, h.map_val]
      have hcast : ∀ (γ₁ γ₂ : CtxPath I (extCtx Γ (intervalTy I Γ)) Y) (hγ' : γ₁ = γ₂)
          (x₁ : E.obj (γ₁.elem (𝟙 Y) ⊤)) (x₂ : E.obj (γ₂.elem (𝟙 Y) ⊤)) (hx : HEq x₁ x₂),
          HEq (backFill hI cE γ₁ x₁ (𝟙 Y) (I.carrier.map (𝟙 Y) r))
            (backFill hI cE γ₂ x₂ (𝟙 Y) (I.carrier.map (𝟙 Y) r)) := by
        rintro γ₁ _ rfl x₁ _ rfl; rfl
      refine hcast _ _ hγi _ _ ?_
      have heqT := congrArg (fun q : CtxPath I _ Y ↦ q.elem (𝟙 Y) ⊤) hγi
      refine heq_of_map_eqToHom E heqT ?_
      rw [PartialPoint.restrict_val]
      refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by
        rw [Functor.Elements.comp_hom, el_eqToHom_hom heqT]
        simp [topToPath_hom, homRestrictShift_hom]) _)
    (bf1Base_face hI cE e₁ a χ t p (h.hom ≫ f) hf r)
    (bf1Base_face hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h) f hf r)
    (𝟙 Y) j
  have heqG := congrArg (fun q : CtxPath I _ Y ↦ q.elem (𝟙 Y) j) hγ
  have hmap : E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val)))
            (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) r)) =
          extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e₂.val)) (I.carrier.map (𝟙 Y) r)
        simp [h.map_val]) :
        (bf1Path e₁ (h.hom ≫ f) r).elem (𝟙 Y) j ⟶ (bf1Path e₂ f r).elem (𝟙 Y) j)
      (fillVal hI cE (bf1Path e₁ (h.hom ≫ f) r) (endFace hI r)
        (bf1Line hI cE e₁ a χ t p (h.hom ≫ f) hf r) (bf1Base hI cE e₁ χ t (h.hom ≫ f) hf r)
        (bf1Base_face hI cE e₁ a χ t p (h.hom ≫ f) hf r) (𝟙 Y) j) =
      E.map (eqToHom heqG) (fillVal hI cE (bf1Path e₁ (h.hom ≫ f) r) (endFace hI r)
        (bf1Line hI cE e₁ a χ t p (h.hom ≫ f) hf r) (bf1Base hI cE e₁ χ t (h.hom ≫ f) hf r)
        (bf1Base_face hI cE e₁ a χ t p (h.hom ≫ f) hf r) (𝟙 Y) j) :=
    map_eq_of_hom_eq E (by change 𝟙 Y = (eqToHom heqG).hom; rw [el_eqToHom_hom heqG]; simp) _
  exact hmap.trans (map_eqToHom_eq_of_heq E heqG hcongr)

end BFStep1

/-! #### Step 2: Filling `q` along `intervalCtxPath I e` to Produce `preimage` -/

section BFStep2

variable {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
  {Γ : PshCtx.{u, v, max u v w} B} {E : PshTy.{u, v, max u v w, w₁} (extCtx Γ (intervalTy I Γ))}
  (cE : CompStruct I (extCtx Γ (intervalTy I Γ)) E)

/-- Partial line over `χ` for Step 2 of `backFillEquiv`. -/
noncomputable def bf2Line (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t) :
    PartialLine I E (intervalCtxPath I e) χ where
  atI {Y} f r hf :=
    E.map (elHom (𝟙 Y) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
          (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) r)) =
        extPair (intervalTy I Γ) (Γ.map f e.val) r
      rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply]))
      (bf1Val hI cE e a χ t p f hf r (𝟙 Y) ⊤)
  natural {Y Z} f k r hf := by
    have hnat := bf1Val_natural hI cE e a χ t p f k hf r ⊤
    have he : ∀ (s₁ s₂ : I.carrier.obj Z) (hs : s₁ = s₂)
        (m₁ : (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) s₁ ⟶
          (intervalCtxPath I e).elem (f ≫ k) (I.carrier.map k r))
        (m₂ : (bf1Path e (f ≫ k) (I.carrier.map k r)).elem (𝟙 Z) s₂ ⟶
          (intervalCtxPath I e).elem (f ≫ k) (I.carrier.map k r)) (hm : m₁.hom = m₂.hom),
        E.map m₁ (bf1Val hI cE e a χ t p (f ≫ k) ((I.faceSieve χ).downward_closed hf k.unop)
          (I.carrier.map k r) (𝟙 Z) s₁) =
        E.map m₂ (bf1Val hI cE e a χ t p (f ≫ k) ((I.faceSieve χ).downward_closed hf k.unop)
          (I.carrier.map k r) (𝟙 Z) s₂) := by
      rintro s₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
    have h1 := he (I.carrier.map k ⊤) ⊤ (I.map_top k)
      (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (I.carrier.map k r))) =
          extPair (intervalTy I Γ) (Γ.map (f ≫ k) e.val) (I.carrier.map k r)
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply]))
      (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (I.carrier.map k r))) =
          extPair (intervalTy I Γ) (Γ.map (f ≫ k) e.val) (I.carrier.map k r)
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply])) rfl
    rw [← hnat] at h1
    refine (?_ : _ = _).trans h1
    refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by simp [CtxPath.homComp_hom]) _

/-- Boundary compatibility of `bf2Line` at `r = ⊥`. -/
theorem bf2Base_face (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) :
    E.map ((intervalCtxPath I e).homBot f) (E.map (botToPath e) a) =
      (bf2Line hI cE e a χ t p).atI f ⊥ hf := by
  dsimp only [bf2Line]
  rw [bf1Val_at_zero hI cE e a χ t p f hf ⊤, (p.path f hf).at_one (𝟙 Y)]
  refine ((map_comp_apply E _ _ _).symm.trans ?_).trans
    ((map_comp_apply E _ _ _).trans (congrArg (E.map _) (map_comp_apply E _ _ _)))
  exact map_eq_of_hom_eq E (by change 𝟙 e.obj ≫ f = (f ≫ 𝟙 Y) ≫ 𝟙 Y; simp) a

/-- Step 2 filler `q` along `intervalCtxPath I e` for `backFillEquiv`. -/
noncomputable def bf2Val (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (r : I.carrier.obj Y) :
    E.obj ((intervalCtxPath I e).elem f r) :=
  fillVal hI cE (intervalCtxPath I e) χ (bf2Line hI cE e a χ t p) (E.map (botToPath e) a)
    (bf2Base_face hI cE e a χ t p) f r

/-- Fiber preimage `t'` produced by Step 2 of `backFillEquiv`. -/
noncomputable def bf2Preimage (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t) :
    (substTy (substOne I Γ) E).obj e :=
  E.map (pathToTop e) (bf2Val hI cE e a χ t p (𝟙 e.obj) ⊤)

/-- Restriction of `bf2Preimage` equals `bf2Val` at `⊤`. -/
theorem bf2Preimage_restrict_eq (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    (substTy (substOne I Γ) E).map (homRestrict e f) (bf2Preimage hI cE e a χ t p) =
      bf2Val hI cE e a χ t p f ⊤ := by
  dsimp only [bf2Preimage, bf2Val]
  have hfn := fillVal_natural hI cE (intervalCtxPath I e) χ (bf2Line hI cE e a χ t p)
    (E.map (botToPath e) a) (bf2Base_face hI cE e a χ t p) (𝟙 e.obj) f ⊤
  have he : ∀ (k₁ k₂ : e.obj ⟶ Y) (hk : k₁ = k₂)
      (s₁ s₂ : I.carrier.obj Y) (hs : s₁ = s₂)
      (m : (intervalCtxPath I e).elem k₁ s₁ ⟶ (intervalCtxPath I e).elem k₂ s₂) (hm : m.hom = 𝟙 Y),
      E.map m (fillVal hI cE (intervalCtxPath I e) χ (bf2Line hI cE e a χ t p)
        (E.map (botToPath e) a) (bf2Base_face hI cE e a χ t p) k₁ s₁) =
      fillVal hI cE (intervalCtxPath I e) χ (bf2Line hI cE e a χ t p)
        (E.map (botToPath e) a) (bf2Base_face hI cE e a χ t p) k₂ s₂ := by
    rintro k₁ _ rfl s₁ _ rfl m hm
    exact (map_eq_of_hom_eq E (m₂ := 𝟙 _) hm _).trans (map_id_apply E _)
  have h1 := he (𝟙 e.obj ≫ f) f (Category.id_comp f) (I.carrier.map f ⊤) ⊤ (I.map_top f)
    (elHom (𝟙 Y) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 e.obj ≫ f) e.val))
          (I.carrier.map (𝟙 Y) (I.carrier.map f ⊤)) =
        extPair (intervalTy I Γ) (Γ.map f e.val) (⊤ : I.carrier.obj Y)
      rw [map_id_apply, Category.id_comp, I.map_top, I.map_top])) rfl
  rw [← hfn] at h1
  refine (?_ : _ = _).trans h1
  refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
  exact map_eq_of_hom_eq E (by change 𝟙 e.obj ≫ f = f ≫ 𝟙 Y; simp) _

/-- Face agreement of `bf2Preimage` on `χ`. -/
theorem bf2Preimage_face (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop) :
    (substTy (substOne I Γ) E).map (homRestrict e f) (bf2Preimage hI cE e a χ t p) =
      t.val f hf := by
  rw [bf2Preimage_restrict_eq hI cE e a χ t p f]
  dsimp only [bf2Val]
  rw [fillVal_face hI cE _ _ _ _ _ f ⊤ hf]
  dsimp only [bf2Line]
  exact bf1Val_at_one hI cE e a χ t p f hf ⊤

/-- Restriction of `bf2Val` along `h : e₁ ⟶ e₂`. -/
theorem bf2Val_restrict {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    (a : (substTy (substZero I Γ) E).obj e₁) (χ : I.facePresheaf.obj e₁.obj)
    (t : PartialPoint I (substTy (substOne I Γ) E) e₁ χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e₁ a χ t)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (r : I.carrier.obj Y) :
    E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val))
            (I.carrier.map (𝟙 Y) r) =
          extPair (intervalTy I Γ) (Γ.map f e₂.val) r
        rw [map_id_apply, map_id_apply, map_comp_apply Γ, h.map_val]))
      (bf2Val hI cE e₁ a χ t p (h.hom ≫ f) r) =
    bf2Val hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h) f r := by
  dsimp only [bf2Val]
  have hγ := intervalCtxPath_restrict (I := I) h
  have ha₁ : ∀ {W : Bᵒᵖ} (k : e₂.obj ⟶ W)
      (hk : (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows k.unop),
      E.map (((intervalCtxPath I e₁).restrict h.hom).homBot k)
        (E.map ((intervalCtxPath I e₁).homBotRestrict h.hom) (E.map (botToPath e₁) a)) =
      ((bf2Line hI cE e₁ a χ t p).restrict h.hom).atI k ⊥ hk := fun {W} k hk ↦ by
    refine ((map_comp_apply E _ _ _).symm.trans ?_).trans
      (bf2Base_face hI cE e₁ a χ t p (h.hom ≫ k) hk)
    exact map_eq_of_hom_eq E (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) _
  have hrec := fillVal_restrict hI cE (intervalCtxPath I e₁) χ (bf2Line hI cE e₁ a χ t p)
    (E.map (botToPath e₁) a) (bf2Base_face hI cE e₁ a χ t p) h.hom f r ha₁
  rw [hrec]
  have hcongr := fillVal_congr hI cE hγ rfl
    (u₁ := (bf2Line hI cE e₁ a χ t p).restrict h.hom)
    (u₂ := bf2Line hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h))
    (a₁ := E.map ((intervalCtxPath I e₁).homBotRestrict h.hom) (E.map (botToPath e₁) a))
    (a₂ := E.map (botToPath e₂) ((substTy (substZero I Γ) E).map h a))
    (PartialLine.heq_of_atI_heq hγ rfl fun {W} k s h₁ h₂ ↦ by
      have heq := congrArg (fun q : CtxPath I _ e₂.obj ↦ q.elem k s) hγ
      refine heq_of_map_eqToHom E heq ?_
      rw [PartialLine.restrict_atI]
      dsimp only [bf2Line]
      rw [← bf1Val_restrict hI cE h a χ t p k h₂ s ⊤]
      refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by
        change 𝟙 W ≫ (eqToHom heq).hom = 𝟙 W ≫ 𝟙 W
        rw [el_eqToHom_hom heq]; simp) _)
    (by
      have heqB := congrArg (fun q : CtxPath I _ e₂.obj ↦ q.elem (𝟙 e₂.obj) ⊥) hγ
      refine heq_of_map_eqToHom E heqB ?_
      refine ((map_comp_apply E _ _ _).symm.trans
        ((map_comp_apply E _ _ _).symm.trans ?_)).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by
        rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, el_eqToHom_hom heqB]
        simp [botToPath_hom, CtxPath.homBotRestrict_hom]) a)
    ha₁ (bf2Base_face hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h))
    f r
  have heqG := congrArg (fun q : CtxPath I _ e₂.obj ↦ q.elem f r) hγ
  have hmap : E.map (elHom (𝟙 Y) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val))
            (I.carrier.map (𝟙 Y) r) =
          extPair (intervalTy I Γ) (Γ.map f e₂.val) r
        rw [map_id_apply, map_id_apply, map_comp_apply Γ, h.map_val]))
      (fillVal hI cE ((intervalCtxPath I e₁).restrict h.hom) (I.facePresheaf.map h.hom χ)
        ((bf2Line hI cE e₁ a χ t p).restrict h.hom)
        (E.map ((intervalCtxPath I e₁).homBotRestrict h.hom) (E.map (botToPath e₁) a))
        ha₁ f r) =
      E.map (eqToHom heqG) (fillVal hI cE ((intervalCtxPath I e₁).restrict h.hom)
        (I.facePresheaf.map h.hom χ) ((bf2Line hI cE e₁ a χ t p).restrict h.hom)
        (E.map ((intervalCtxPath I e₁).homBotRestrict h.hom) (E.map (botToPath e₁) a))
        ha₁ f r) :=
    map_eq_of_hom_eq E (by rw [el_eqToHom_hom heqG]; simp) _
  exact hmap.trans (map_eqToHom_eq_of_heq E heqG hcongr)

/-- Naturality of `bf2Preimage` along `h : e₁ ⟶ e₂`. -/
theorem bf2Preimage_natural {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    (a : (substTy (substZero I Γ) E).obj e₁) (χ : I.facePresheaf.obj e₁.obj)
    (t : PartialPoint I (substTy (substOne I Γ) E) e₁ χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e₁ a χ t) :
    (substTy (substOne I Γ) E).map h (bf2Preimage hI cE e₁ a χ t p) =
      bf2Preimage hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
        (t.restrict h) (p.restrict h) := by
  dsimp only [bf2Preimage]
  rw [← bf2Val_restrict hI cE h a χ t p (𝟙 e₂.obj) ⊤]
  dsimp only [bf2Val]
  have hfn := fillVal_natural hI cE (intervalCtxPath I e₁) χ (bf2Line hI cE e₁ a χ t p)
    (E.map (botToPath e₁) a) (bf2Base_face hI cE e₁ a χ t p) (𝟙 e₁.obj) h.hom ⊤
  have he : ∀ (k₁ k₂ : e₁.obj ⟶ e₂.obj) (hk : k₁ = k₂)
      (s₁ s₂ : I.carrier.obj e₂.obj) (hs : s₁ = s₂)
      (m₁ : (intervalCtxPath I e₁).elem k₁ s₁ ⟶ (substOne I Γ).mapElements.obj e₂)
      (m₂ : (intervalCtxPath I e₁).elem k₂ s₂ ⟶ (substOne I Γ).mapElements.obj e₂)
      (hm : m₁.hom = m₂.hom),
      E.map m₁ (fillVal hI cE (intervalCtxPath I e₁) χ (bf2Line hI cE e₁ a χ t p)
        (E.map (botToPath e₁) a) (bf2Base_face hI cE e₁ a χ t p) k₁ s₁) =
      E.map m₂ (fillVal hI cE (intervalCtxPath I e₁) χ (bf2Line hI cE e₁ a χ t p)
        (E.map (botToPath e₁) a) (bf2Base_face hI cE e₁ a χ t p) k₂ s₂) := by
    rintro k₁ _ rfl s₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
  have h1 := he (𝟙 e₁.obj ≫ h.hom) (h.hom ≫ 𝟙 e₂.obj) (by simp)
    (I.carrier.map h.hom ⊤) ⊤ (I.map_top h.hom)
    (elHom (𝟙 e₂.obj) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val))
          (I.carrier.map (𝟙 e₂.obj) (I.carrier.map h.hom ⊤)) =
        extPair (intervalTy I Γ) e₂.val (⊤ : I.carrier.obj e₂.obj)
      rw [map_id_apply, Category.id_comp, h.map_val, I.map_top, I.map_top]))
    (elHom (𝟙 e₂.obj) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 e₂.obj) (Γ.map (h.hom ≫ 𝟙 e₂.obj) e₁.val))
          (I.carrier.map (𝟙 e₂.obj) (⊤ : I.carrier.obj e₂.obj)) =
        extPair (intervalTy I Γ) e₂.val (⊤ : I.carrier.obj e₂.obj)
      rw [map_id_apply, Category.comp_id, h.map_val, I.map_top])) rfl
  rw [← hfn] at h1
  refine (?_ : _ = _).trans (h1.trans ?_)
  · refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by
      simp [pathToTop, CtxPath.homComp_hom]) _
  · refine (?_ : _ = _).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by simp [pathToTop]) _


/-- Naturality of `bf2Val` along `k : Y ⟶ Z`. -/
theorem bf2Val_natural (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (k : Y ⟶ Z) (r : I.carrier.obj Y) :
    E.map ((intervalCtxPath I e).homComp f k r) (bf2Val hI cE e a χ t p f r) =
      bf2Val hI cE e a χ t p (f ≫ k) (I.carrier.map k r) :=
  fillVal_natural hI cE (intervalCtxPath I e) χ (bf2Line hI cE e a χ t p)
    (E.map (botToPath e) a) (bf2Base_face hI cE e a χ t p) f k r

/-- Evaluation of `bf2Val` at `r = ⊥`. -/
theorem bf2Val_bot (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    bf2Val hI cE e a χ t p f ⊥ =
      E.map ((intervalCtxPath I e).homBot f) (E.map (botToPath e) a) :=
  fillVal_bot hI cE (intervalCtxPath I e) χ (bf2Line hI cE e a χ t p)
    (E.map (botToPath e) a) (bf2Base_face hI cE e a χ t p) f

/-- Evaluation of `bf2Val` on `χ`. -/
theorem bf2Val_face (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (r : I.carrier.obj Y) (hf : (I.faceSieve χ).arrows f.unop) :
    bf2Val hI cE e a χ t p f r =
      E.map (elHom (𝟙 Y) (by
        dsimp only [bf1Path]
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
            (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) r)) =
          extPair (intervalTy I Γ) (Γ.map f e.val) r
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply]))
        (bf1Val hI cE e a χ t p f hf r (𝟙 Y) ⊤) :=
  fillVal_face hI cE (intervalCtxPath I e) χ (bf2Line hI cE e a χ t p)
    (E.map (botToPath e) a) (bf2Base_face hI cE e a χ t p) f r hf

end BFStep2

end BackFillEquiv

end Papers.arxiv_1606_05223
