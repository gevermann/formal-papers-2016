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

public import Papers.arxiv_1606_05223.UniverseFibrancy

/-!
# Equivalence of `unglue` and Partial Equivalence Extension on `𝒰^ω_f`

This module proves that the canonical projection `unglueMap : Glue [φ ↦ (T, w)] A ⟶ A` is a
cubical equivalence whenever `w` is an equivalence and `A` is fibrant, yielding partial equivalence
extension (univalence, Cohen et al. 2016, §7.2 Theorem 21) for the fibrant universe `𝒰^ω_f` in
`widehat(Cube × D)` (Section 3.2, line 943 of Birkedal et al., `arXiv:1606.05223`).

## Main definitions

- `isEquivMap_comp_iso_left`: transport of `IsEquivMap` across a left isomorphism.
- `ungluePrimeMap`, `unglueMap`: canonical projection `Glue [φ ↦ (T, w)] A ⟶ A`.

## Main results

- `unglueMap_on_face`: `unglueMap` restricts strictly to `w` on `[φ]`.
- `ungluePrimeMap_isEquiv`, `unglueMap_isEquiv`: `unglueMap` carries an `IsEquivMap` structure.
- `fibUniverse_univalent`: CCHM Theorem 21 — partial equivalence extension on `𝒰^ω_f`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w w₁

/-! ### Transport of `IsEquivMap` Along Left Isomorphisms -/

section EquivIso

variable {B : Type u} [Category.{v} B]

private def mapPartialPoint {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {T₁ T₂ : PshTy.{u, v, w, w₁} Γ} (f : T₁ ⟶ T₂) {e : Γ.Elements}
    {χ : I.facePresheaf.obj e.obj} (t : PartialPoint I T₁ e χ) :
    PartialPoint I T₂ e χ where
  val k hk := f.app (elemRestrict e k) (t.val k hk)
  natural k l hk :=
    (NatTrans.naturality_apply f (homRestrictComp e k l) (t.val k hk)).symm.trans
      (congrArg (f.app _) (t.natural k l hk))

private def mapPartialFiberPath {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {T₁ T₂ A : PshTy.{u, v, w, w₁} Γ} (f : T₁ ⟶ T₂) (w : T₂ ⟶ A) {e : Γ.Elements}
    {a : A.obj e} {χ : I.facePresheaf.obj e.obj} {t : PartialPoint I T₁ e χ}
    (p : PartialFiberPath I (f ≫ w) e a χ t) :
    PartialFiberPath I w e a χ (mapPartialPoint f t) where
  path k hk := p.path k hk
  natural {_Y _Z} k l hk {_W} m r := p.natural k l hk m r

/-- Composing an equivalence `w : T₂ ⟶ A` on the left with an isomorphism `eIso : T₁ ≅ T₂`
preserves `IsEquivMap`. -/
def isEquivMap_comp_iso_left {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {T₁ T₂ A : PshTy.{u, v, w, w₁} Γ} (eIso : T₁ ≅ T₂) {w : T₂ ⟶ A} (hw : IsEquivMap I w) :
    IsEquivMap I (eIso.hom ≫ w) where
  preimage {e} a χ t p :=
    eIso.inv.app e (hw.preimage a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p))
  path {e} a χ t p :=
    let q := hw.path a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p)
    have h0 : (eIso.hom ≫ w).app e (eIso.inv.app e
        (hw.preimage a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p))) =
        w.app e (hw.preimage a χ (mapPartialPoint eIso.hom t)
          (mapPartialFiberPath eIso.hom w p)) := by
      have hih := congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
        (congrArg (NatTrans.app · e) eIso.inv_hom_id)))
        (hw.preimage a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p))
      exact congrArg (w.app e) hih
    { atI := q.atI
      natural := q.natural
      at_zero := fun f ↦ (q.at_zero f).trans (congrArg (A.map (homRestrict e f)) h0.symm)
      at_one := q.at_one }
  preimage_face {e} a χ t p {Y} f hf := by
    have hnat := NatTrans.naturality_apply eIso.inv (homRestrict e f)
      (hw.preimage a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p))
    refine hnat.symm.trans ?_
    rw [hw.preimage_face a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p) f hf]
    exact congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (congrArg (NatTrans.app · (elemRestrict e f)) eIso.hom_inv_id))) (t.val f hf)
  path_face {e} a χ t p {Y} f hf {Z} g r := by
    dsimp only
    exact hw.path_face a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p) f hf g r
  preimage_natural {e₁ e₂} h a χ t p := by
    have hnat := NatTrans.naturality_apply eIso.inv h
      (hw.preimage a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p))
    refine hnat.symm.trans ?_
    rw [hw.preimage_natural h a χ (mapPartialPoint eIso.hom t) (mapPartialFiberPath eIso.hom w p)]
    have ht : (mapPartialPoint eIso.hom t).restrict h =
      mapPartialPoint eIso.hom (t.restrict h) := by
      apply PartialPoint.ext; funext Y f hf
      exact (NatTrans.naturality_apply eIso.hom (homRestrictShift h f) (t.val (h.hom ≫ f) hf)).symm
    have hp : HEq ((mapPartialFiberPath eIso.hom w p).restrict h)
        (mapPartialFiberPath eIso.hom w (p.restrict h)) := by
      have hstep : ∀ (t₁ t₂ : PartialPoint I T₂ e₂ (I.facePresheaf.map h.hom χ)) (ht' : t₁ = t₂)
          (p₁ : PartialFiberPath I w e₂ (A.map h a) (I.facePresheaf.map h.hom χ) t₁)
          (p₂ : PartialFiberPath I w e₂ (A.map h a) (I.facePresheaf.map h.hom χ) t₂),
          (∀ {Y} (f : e₂.obj ⟶ Y) (hf : (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows f.unop)
            {Z} (k : Y ⟶ Z) (r : I.carrier.obj Z),
            (p₁.path f hf).atI k r = (p₂.path f hf).atI k r) →
          HEq p₁ p₂ := by
        rintro t₁ _ rfl p₁ p₂ hval
        apply heq_of_eq; apply PartialFiberPath.ext; funext Y f hf
        apply FiberPath.ext; funext Z k r; exact hval f hf k r
      exact hstep _ _ ht _ _ fun {_Y} f hf {_Z} k r ↦ rfl
    have hcongr : ∀ (t₁ t₂ : PartialPoint I T₂ e₂ (I.facePresheaf.map h.hom χ)) (ht' : t₁ = t₂)
        (p₁ : PartialFiberPath I w e₂ (A.map h a) (I.facePresheaf.map h.hom χ) t₁)
        (p₂ : PartialFiberPath I w e₂ (A.map h a) (I.facePresheaf.map h.hom χ) t₂)
        (hp' : HEq p₁ p₂),
        hw.preimage (A.map h a) (I.facePresheaf.map h.hom χ) t₁ p₁ =
          hw.preimage (A.map h a) (I.facePresheaf.map h.hom χ) t₂ p₂ := by
      rintro t₁ _ rfl p₁ _ rfl; rfl
    exact congrArg (eIso.inv.app e₂) (hcongr _ _ ht _ _ hp)
  path_natural {e₁ e₂} h a χ t p {Z} g r := by
    have h1 := hw.path_natural h a χ (mapPartialPoint eIso.hom t)
      (mapPartialFiberPath eIso.hom w p) g r
    refine h1.trans ?_
    have ht : (mapPartialPoint eIso.hom t).restrict h =
      mapPartialPoint eIso.hom (t.restrict h) := by
      apply PartialPoint.ext; funext Y f hf
      exact (NatTrans.naturality_apply eIso.hom (homRestrictShift h f) (t.val (h.hom ≫ f) hf)).symm
    have hstep : ∀ (t₁ t₂ : PartialPoint I T₂ e₂ (I.facePresheaf.map h.hom χ)) (ht' : t₁ = t₂)
        (p₁ : PartialFiberPath I w e₂ (A.map h a) (I.facePresheaf.map h.hom χ) t₁)
        (p₂ : PartialFiberPath I w e₂ (A.map h a) (I.facePresheaf.map h.hom χ) t₂),
        (∀ {Y} (f : e₂.obj ⟶ Y) (hf : (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows f.unop)
          {W} (k : Y ⟶ W) (s : I.carrier.obj W),
          (p₁.path f hf).atI k s = (p₂.path f hf).atI k s) →
        (hw.path (A.map h a) (I.facePresheaf.map h.hom χ) t₁ p₁).atI g r =
          (hw.path (A.map h a) (I.facePresheaf.map h.hom χ) t₂ p₂).atI g r := by
      rintro t₁ _ rfl p₁ p₂ hval
      have hp : p₁ = p₂ := by
        apply PartialFiberPath.ext; funext Y f hf
        apply FiberPath.ext; funext W k s; exact hval f hf k s
      subst hp; rfl
    exact hstep _ _ ht _ _ fun {_Y} f hf {_W} k s ↦ rfl

end EquivIso

/-! ### `unglueMap` Is an Equivalence (CCHM §7.2 Lemma 19 / Theorem 21) -/

section UnglueEquiv

variable {D : Type u} [Category.{v} D]

private local instance instDMUnivalence (D : Type u) [Category.{v} D] (X : (Cube × D)ᵒᵖ) :
    DeMorganAlgebra ((productInterval D).carrier.obj X) :=
  (productInterval D).algebra X

private theorem faceSup_arrows (D : Type u) [Category.{v} D] {X : (Cube × D)ᵒᵖ}
    (χ₁ χ₂ : (productInterval D).facePresheaf.obj X) {Y : Cube × D} (f : Y ⟶ X.unop) :
    ((productInterval D).faceSieve (faceSup D χ₁ χ₂)).arrows f ↔
      ((productInterval D).faceSieve χ₁).arrows f ∨
      ((productInterval D).faceSieve χ₂).arrows f :=
  Iff.rfl

/-- Projection `Glue'_Γ(φ, T, A, w) ⟶ A` taking a glued element to its base. -/
@[expose]
def ungluePrimeMap {Γ : PshCtx.{u, v, w} (Cube × D)}
    (φ : PshTm Γ (faceTy (productInterval D) Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A) :
    gluePrimeTy φ T A w ⟶ A where
  app _ := TypeCat.ofHom fun g ↦ g.base
  naturality {_e₁ _e₂} _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

/-- Projection `Glue [φ ↦ (T, w)] A ⟶ A` (Cohen et al. 2016, §6.2). -/
noncomputable def unglueMap {Γ : PshCtx.{u, v, w} (Cube × D)}
    (φ : PshTm Γ (faceTy (productInterval D) Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A) :
    glueTy φ T A w ⟶ A :=
  (glueTyIsoGluePrime φ T A w).hom ≫ ungluePrimeMap φ T A w

/-- On `[φ]`, `unglueMap φ T A w` restricts strictly to `w`. -/
theorem unglueMap_on_face {Γ : PshCtx.{u, v, w} (Cube × D)}
    (φ : PshTm Γ (faceTy (productInterval D) Γ))
    (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (A : PshTy.{u, v, w, max u v w₁} Γ)
    (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
    (e : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements)
    (x : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) (glueTy φ T A w)).obj e) :
    (unglueMap φ T A w).app ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e) x =
      w.app e (cast (congrArg (fun F : PshTy _ ↦ F.obj e) (substTy_glueTy_eq φ T A w)) x) := by
  change ((glueTyIsoGluePrime φ T A w).hom.app
    ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj e) x).base = _
  rw [glueTyIsoGluePrime_hom_on_face φ T A w e x, gluePrimeIsoOfIsTrue_hom_base]

section UnglueHelpers

variable {Γ : PshCtx.{u, v, w} (Cube × D)}
  (φ : PshTm Γ (faceTy (productInterval D) Γ))
  (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
  (A : PshTy.{u, v, w, max u v w₁} Γ)
  (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
  (cA : CompStruct (productInterval D) Γ A)
  (hw : IsEquivMap (productInterval D) w)

private def ugPartPoint (e : Γ.Elements) (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    {Y : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y)
    (hf : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop) :
    PartialPoint (productInterval D) T
      (faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hf))
      ((productInterval D).facePresheaf.map f χ) where
  val {Z} k hk :=
    have hfk : ((productInterval D).faceSieve (φ.eval e)).arrows (f ≫ k).unop :=
      ((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop
    have hmem : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ k)))).arrows
        (𝟙 Z).unop := by
      rw [faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial
    T.map (faceTrueHom φ (elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)) = Γ.map k (Γ.map f e.val)
        rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
        elemRestrict (elemRestrict e (f ≫ k)) (𝟙 Z) ⟶
          (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
            (elemRestrict (faceTrueEl φ (elemRestrict e f)
              (faceSieve_restrict_eq_top φ e f hf)) k))
      (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) (𝟙 Z) hmem)
      (faceProj_isTop φ _)) ((g.val (f ≫ k) hk).part.val (𝟙 Z) hmem)
  natural {Z W} k l hk := by
    have hgn := g.natural (f ≫ k) l hk
    have hfk : ((productInterval D).faceSieve (φ.eval e)).arrows (f ≫ k).unop :=
      ((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop
    have hmemZ : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ k)))).arrows
        (𝟙 Z).unop := by
      rw [faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial
    have hgn_part := (g.val (f ≫ k) hk).part.natural (𝟙 Z) l hmemZ
    have hgn_val := congrArg (fun x : GluePrimeElem φ T A w (elemRestrict e ((f ≫ k) ≫ l)) ↦
      x.part.val (𝟙 W) (by
        rw [faceSieve_restrict_eq_top φ e ((f ≫ k) ≫ l)
          (((productInterval D).faceSieve (φ.eval e)).downward_closed hfk l.unop)]; trivial)) hgn
    have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
        (h₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
        (h₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
        (hm₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e q₁))).arrows (𝟙 W).unop)
        (hm₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e q₂))).arrows (𝟙 W).unop)
        (m₁ : faceTrueEl φ (elemRestrict (elemRestrict e q₁) (𝟙 W))
          (faceSieve_restrict_eq_top φ (elemRestrict e q₁) (𝟙 W) hm₁) ⟶
          elemRestrict (faceTrueEl φ (elemRestrict e f)
            (faceSieve_restrict_eq_top φ e f hf)) (k ≫ l))
        (m₂ : faceTrueEl φ (elemRestrict (elemRestrict e q₂) (𝟙 W))
          (faceSieve_restrict_eq_top φ (elemRestrict e q₂) (𝟙 W) hm₂) ⟶
          elemRestrict (faceTrueEl φ (elemRestrict e f)
            (faceSieve_restrict_eq_top φ e f hf)) (k ≫ l))
        (hm : m₁.hom = m₂.hom),
        T.map m₁ ((g.val q₁ h₁).part.val (𝟙 W) hm₁) =
          T.map m₂ ((g.val q₂ h₂).part.val (𝟙 W) hm₂) := by
      rintro q₁ _ rfl _ _ _ _ m₁ m₂ hm
      exact map_eq_of_hom_eq T hm _
    have hm₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e ((f ≫ k) ≫ l)))).arrows
        (𝟙 W).unop := by
      rw [faceSieve_restrict_eq_top φ e ((f ≫ k) ≫ l)
        (((productInterval D).faceSieve (φ.eval e)).downward_closed hfk l.unop)]; trivial
    have hm₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ (k ≫ l))))).arrows
        (𝟙 W).unop := by
      rw [faceSieve_restrict_eq_top φ e (f ≫ (k ≫ l))
        (((productInterval D).faceSieve (φ.eval e)).downward_closed hf (k ≫ l).unop)]; trivial
    have hstep := he ((f ≫ k) ≫ l) (f ≫ (k ≫ l)) (Category.assoc f k l)
      (((productInterval D).faceSieve χ).downward_closed hk l.unop)
      (((productInterval D).faceSieve ((productInterval D).facePresheaf.map f χ)).downward_closed
        hk l.unop) hm₁ hm₂
      (faceTrueHom φ (elHom (𝟙 W) (by
        change Γ.map (𝟙 W) (Γ.map (𝟙 W) (Γ.map ((f ≫ k) ≫ l) e.val)) =
          Γ.map (k ≫ l) (Γ.map f e.val)
        rw [map_id_apply, map_id_apply, Category.assoc, map_comp_apply Γ]) :
        elemRestrict (elemRestrict e ((f ≫ k) ≫ l)) (𝟙 W) ⟶
          (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
            (elemRestrict (faceTrueEl φ (elemRestrict e f)
              (faceSieve_restrict_eq_top φ e f hf)) (k ≫ l)))
        (faceSieve_restrict_eq_top φ (elemRestrict e ((f ≫ k) ≫ l)) (𝟙 W) hm₁) (faceProj_isTop φ _))
      (faceTrueHom φ (elHom (𝟙 W) (by
        change Γ.map (𝟙 W) (Γ.map (𝟙 W) (Γ.map (f ≫ (k ≫ l)) e.val)) =
          Γ.map (k ≫ l) (Γ.map f e.val)
        rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
        elemRestrict (elemRestrict e (f ≫ (k ≫ l))) (𝟙 W) ⟶
          (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
            (elemRestrict (faceTrueEl φ (elemRestrict e f)
              (faceSieve_restrict_eq_top φ e f hf)) (k ≫ l)))
        (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ (k ≫ l))) (𝟙 W) hm₂) (faceProj_isTop φ _))
      rfl
    refine (?_ : _ = _).trans hstep
    rw [← hgn_val, gluePrimeTy_map_part]
    have hcast2 : ∀ (p₁ p₂ : Z ⟶ W) (hp : p₁ = p₂)
        (h₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ k)))).arrows p₁.unop)
        (h₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ k)))).arrows p₂.unop)
        (m₁ : faceTrueEl φ (elemRestrict (elemRestrict e (f ≫ k)) p₁)
          (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) p₁ h₁) ⟶
          elemRestrict (faceTrueEl φ (elemRestrict e f)
            (faceSieve_restrict_eq_top φ e f hf)) (k ≫ l))
        (m₂ : faceTrueEl φ (elemRestrict (elemRestrict e (f ≫ k)) p₂)
          (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) p₂ h₂) ⟶
          elemRestrict (faceTrueEl φ (elemRestrict e f)
            (faceSieve_restrict_eq_top φ e f hf)) (k ≫ l))
        (hm : m₁.hom = m₂.hom),
        T.map m₁ ((g.val (f ≫ k) hk).part.val p₁ h₁) =
          T.map m₂ ((g.val (f ≫ k) hk).part.val p₂ h₂) := by
      rintro p₁ _ rfl _ _ m₁ m₂ hm
      exact map_eq_of_hom_eq T hm _
    refine (map_comp_apply T _ _ _).symm.trans ?_
    refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
    have hm1Z : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ k)))).arrows
        (𝟙 Z ≫ l).unop := by
      rw [Category.id_comp, faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial
    have hm2Z : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ k)))).arrows
        (l ≫ 𝟙 W).unop := by
      rw [Category.comp_id, faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial
    have h2 := hcast2 (𝟙 Z ≫ l) (l ≫ 𝟙 W) (by simp) hm1Z hm2Z
      (faceTrueHom φ (elHom (𝟙 W) (by
        change Γ.map (𝟙 W) (Γ.map (𝟙 Z ≫ l) (Γ.map (f ≫ k) e.val)) = Γ.map (k ≫ l) (Γ.map f e.val)
        rw [map_id_apply, Category.id_comp, ← map_comp_apply Γ, Category.assoc, map_comp_apply Γ]) :
        elemRestrict (elemRestrict e (f ≫ k)) (𝟙 Z ≫ l) ⟶
          (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
            (elemRestrict (faceTrueEl φ (elemRestrict e f)
              (faceSieve_restrict_eq_top φ e f hf)) (k ≫ l)))
        (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) (𝟙 Z ≫ l) hm1Z) (faceProj_isTop φ _))
      (faceTrueHom φ (homRestrictShift (homRestrictComp e (f ≫ k) l) (𝟙 W))
        (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) (l ≫ 𝟙 W) hm2Z)
        (faceSieve_restrict_eq_top φ (elemRestrict e ((f ≫ k) ≫ l)) (𝟙 W) hm₁) ≫
        faceTrueHom φ (elHom (𝟙 W) (by
          change Γ.map (𝟙 W) (Γ.map (𝟙 W) (Γ.map ((f ≫ k) ≫ l) e.val)) =
            Γ.map (k ≫ l) (Γ.map f e.val)
          rw [map_id_apply, map_id_apply, Category.assoc, map_comp_apply Γ]) :
          elemRestrict (elemRestrict e ((f ≫ k) ≫ l)) (𝟙 W) ⟶
            (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
              (elemRestrict (faceTrueEl φ (elemRestrict e f)
                (faceSieve_restrict_eq_top φ e f hf)) (k ≫ l)))
          (faceSieve_restrict_eq_top φ (elemRestrict e ((f ≫ k) ≫ l)) (𝟙 W) hm₁)
          (faceProj_isTop φ _))
      (by change 𝟙 W = 𝟙 W ≫ 𝟙 W; simp)
    rw [← hgn_part] at h2
    refine (?_ : _ = _).trans h2
    refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
    exact map_eq_of_hom_eq T (by change 𝟙 Z ≫ l = l ≫ 𝟙 W; simp) _

private def ugPartPath (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g)
    {Y : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y)
    (hf : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop) :
    PartialFiberPath (productInterval D) w
      (faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hf))
      (toSubstA φ A (faceSieve_restrict_eq_top φ e f hf) (A.map (homRestrict e f) a))
      ((productInterval D).facePresheaf.map f χ)
      (ugPartPoint φ T A w e χ g f hf) where
  path {Z} k hk :=
    { atI := fun {W} l r ↦
        A.map (elHom (𝟙 W) (by
          change Γ.map (𝟙 W) (Γ.map l (Γ.map (f ≫ k) e.val)) = Γ.map l (Γ.map k (Γ.map f e.val))
          rw [map_id_apply, map_comp_apply Γ])) ((p.path (f ≫ k) hk).atI l r)
      natural := fun {W U} l m r ↦ by
        refine (map_comp_apply A _ _ _).symm.trans ?_
        rw [← (p.path (f ≫ k) hk).natural l m r]
        refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change 𝟙 W ≫ m = m ≫ 𝟙 U; simp) _
      at_zero := fun {W} l ↦ by
        rw [(p.path (f ≫ k) hk).at_zero l]
        have hfk : ((productInterval D).faceSieve (φ.eval e)).arrows (f ≫ k).unop :=
          ((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop
        have hmem : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ k)))).arrows
            (𝟙 Z).unop := by
          rw [faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial
        have hwn := NatTrans.naturality_apply w
          (faceTrueHom φ (elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)) = Γ.map k (Γ.map f e.val)
            rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
            elemRestrict (elemRestrict e (f ≫ k)) (𝟙 Z) ⟶
              (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
                (elemRestrict (faceTrueEl φ (elemRestrict e f)
                  (faceSieve_restrict_eq_top φ e f hf)) k))
            (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) (𝟙 Z) hmem)
            (faceProj_isTop φ _))
          ((g.val (f ≫ k) hk).part.val (𝟙 Z) hmem)
        have hcompat := (g.val (f ≫ k) hk).compat (𝟙 Z) hmem
        have hwn' : w.app (elemRestrict (faceTrueEl φ (elemRestrict e f)
              (faceSieve_restrict_eq_top φ e f hf)) k)
            ((ugPartPoint φ T A w e χ g f hf).val k hk) =
            A.map ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.map
              (faceTrueHom φ (elHom (𝟙 Z) (by
                change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)) = Γ.map k (Γ.map f e.val)
                rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
                elemRestrict (elemRestrict e (f ≫ k)) (𝟙 Z) ⟶
                  (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
                    (elemRestrict (faceTrueEl φ (elemRestrict e f)
                      (faceSieve_restrict_eq_top φ e f hf)) k))
                (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) (𝟙 Z) hmem)
                (faceProj_isTop φ _)))
              (A.map (homRestrict (elemRestrict e (f ≫ k)) (𝟙 Z)) (g.val (f ≫ k) hk).base) := by
          exact hwn.trans (congrArg _ hcompat)
        refine (?_ : A.map _ (A.map _ (g.val (f ≫ k) hk).base) = _).trans
          (congrArg (A.map _) hwn'.symm)
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
          ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
        exact map_eq_of_hom_eq A (by change l ≫ 𝟙 W = (𝟙 Z ≫ 𝟙 Z) ≫ l; simp) _
      at_one := fun {W} l ↦ by
        rw [(p.path (f ≫ k) hk).at_one l]
        refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)).trans
          ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
        exact map_eq_of_hom_eq A (by change (f ≫ k) ≫ l ≫ 𝟙 W = (f ≫ k) ≫ l; simp) a }
  natural {Z W} k l hk {U} m r := by
    dsimp only
    have hpn := p.natural (f ≫ k) l hk m r
    have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
        (h₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
        (h₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
        (m₁ : elemRestrict (elemRestrict e q₁) m ⟶
          elemRestrict (elemRestrict (elemRestrict e f) (k ≫ l)) m)
        (m₂ : elemRestrict (elemRestrict e q₂) m ⟶
          elemRestrict (elemRestrict (elemRestrict e f) (k ≫ l)) m)
        (hm : m₁.hom = m₂.hom),
        A.map m₁ ((p.path q₁ h₁).atI m r) = A.map m₂ ((p.path q₂ h₂).atI m r) := by
      rintro q₁ _ rfl _ _ m₁ m₂ hm
      exact map_eq_of_hom_eq A hm _
    have hstep := he ((f ≫ k) ≫ l) (f ≫ (k ≫ l)) (Category.assoc f k l)
      (((productInterval D).faceSieve χ).downward_closed hk l.unop)
      (((productInterval D).faceSieve ((productInterval D).facePresheaf.map f χ)).downward_closed
        hk l.unop)
      (elHom (𝟙 U) (by
        change Γ.map (𝟙 U) (Γ.map m (Γ.map ((f ≫ k) ≫ l) e.val)) =
          Γ.map m (Γ.map (k ≫ l) (Γ.map f e.val))
        rw [map_id_apply, Category.assoc, map_comp_apply Γ]))
      (elHom (𝟙 U) (by
        change Γ.map (𝟙 U) (Γ.map m (Γ.map (f ≫ (k ≫ l)) e.val)) =
          Γ.map m (Γ.map (k ≫ l) (Γ.map f e.val))
        rw [map_id_apply, map_comp_apply Γ])) rfl
    refine (?_ : _ = _).trans hstep
    rw [← hpn]
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change 𝟙 U ≫ 𝟙 U = 𝟙 U ≫ 𝟙 U; rfl) _

private def ugT (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g)
    {Y : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y)
    (hf : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop) :
    T.obj (faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hf)) :=
  hw.preimage (toSubstA φ A (faceSieve_restrict_eq_top φ e f hf) (A.map (homRestrict e f) a))
    ((productInterval D).facePresheaf.map f χ)
    (ugPartPoint φ T A w e χ g f hf) (ugPartPath φ T A w e a χ g p f hf)

private def ugP (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g)
    {Y : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y)
    (hf : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop) :
    FiberPath (productInterval D) (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
      (faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hf))
      (w.app _ (ugT φ T A w hw e a χ g p f hf))
      (toSubstA φ A (faceSieve_restrict_eq_top φ e f hf) (A.map (homRestrict e f) a)) :=
  hw.path (toSubstA φ A (faceSieve_restrict_eq_top φ e f hf) (A.map (homRestrict e f) a))
    ((productInterval D).facePresheaf.map f χ)
    (ugPartPoint φ T A w e χ g f hf) (ugPartPath φ T A w e a χ g p f hf)

private theorem ugPart_restrict_eq {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    (a : A.obj e₁) (χ : (productInterval D).facePresheaf.obj e₁.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e₁ χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e₁ a χ g)
    {Y : (Cube × D)ᵒᵖ} (f : e₂.obj ⟶ Y)
    (hf : ((productInterval D).faceSieve (φ.eval e₂)).arrows f.unop) :
    let hf₁ : ((productInterval D).faceSieve (φ.eval e₁)).arrows (h.hom ≫ f).unop :=
      faceSieve_pullback_mem φ h f hf
    let m : faceTrueEl φ (elemRestrict e₁ (h.hom ≫ f))
        (faceSieve_restrict_eq_top φ e₁ (h.hom ≫ f) hf₁) ⟶
      faceTrueEl φ (elemRestrict e₂ f) (faceSieve_restrict_eq_top φ e₂ f hf) :=
      faceTrueHom φ (homRestrictShift h f) _ _
    T.map m (ugT φ T A w hw e₁ a χ g p (h.hom ≫ f) hf₁) =
      ugT φ T A w hw e₂ (A.map h a) ((productInterval D).facePresheaf.map h.hom χ)
        (g.restrict h) (p.restrict h) f hf ∧
    ∀ {Z : (Cube × D)ᵒᵖ} (k : Y ⟶ Z) (r : (productInterval D).carrier.obj Z),
      (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map (homRestrictShift m k)
        ((ugP φ T A w hw e₁ a χ g p (h.hom ≫ f) hf₁).atI (𝟙 Y ≫ k) r) =
      (ugP φ T A w hw e₂ (A.map h a) ((productInterval D).facePresheaf.map h.hom χ)
        (g.restrict h) (p.restrict h) f hf).atI k r := by
  intro hf₁ m
  have ha : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map m
      (toSubstA φ A (faceSieve_restrict_eq_top φ e₁ (h.hom ≫ f) hf₁)
        (A.map (homRestrict e₁ (h.hom ≫ f)) a)) =
      toSubstA φ A (faceSieve_restrict_eq_top φ e₂ f hf)
        (A.map (homRestrict e₂ f) (A.map h a)) := by
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change (h.hom ≫ f) ≫ 𝟙 Y = h.hom ≫ f; simp) a
  have hχ : (productInterval D).facePresheaf.map m.hom
      ((productInterval D).facePresheaf.map (h.hom ≫ f) χ) =
      (productInterval D).facePresheaf.map f ((productInterval D).facePresheaf.map h.hom χ) := by
    change (productInterval D).facePresheaf.map (𝟙 Y)
      ((productInterval D).facePresheaf.map (h.hom ≫ f) χ) = _
    rw [map_id_apply, map_comp_apply]
  have hstep : ∀ (a₁ a₂ : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).obj
        (faceTrueEl φ (elemRestrict e₂ f) (faceSieve_restrict_eq_top φ e₂ f hf)))
      (ha' : a₁ = a₂)
      (χ₁ χ₂ : (productInterval D).facePresheaf.obj Y) (hχ' : χ₁ = χ₂)
      (t₁ : PartialPoint (productInterval D) T
        (faceTrueEl φ (elemRestrict e₂ f) (faceSieve_restrict_eq_top φ e₂ f hf)) χ₁)
      (t₂ : PartialPoint (productInterval D) T
        (faceTrueEl φ (elemRestrict e₂ f) (faceSieve_restrict_eq_top φ e₂ f hf)) χ₂)
      (ht : ∀ {Z} (k : Y ⟶ Z) (h₁ : ((productInterval D).faceSieve χ₁).arrows k.unop)
        (h₂ : ((productInterval D).faceSieve χ₂).arrows k.unop), t₁.val k h₁ = t₂.val k h₂)
      (p₁ : PartialFiberPath (productInterval D) w
        (faceTrueEl φ (elemRestrict e₂ f) (faceSieve_restrict_eq_top φ e₂ f hf)) a₁ χ₁ t₁)
      (p₂ : PartialFiberPath (productInterval D) w
        (faceTrueEl φ (elemRestrict e₂ f) (faceSieve_restrict_eq_top φ e₂ f hf)) a₂ χ₂ t₂)
      (hp : ∀ {Z} (k : Y ⟶ Z) (h₁ : ((productInterval D).faceSieve χ₁).arrows k.unop)
        (h₂ : ((productInterval D).faceSieve χ₂).arrows k.unop)
        {W} (l : Z ⟶ W) (s : (productInterval D).carrier.obj W),
        (p₁.path k h₁).atI l s = (p₂.path k h₂).atI l s),
      hw.preimage a₁ χ₁ t₁ p₁ = hw.preimage a₂ χ₂ t₂ p₂ ∧
      ∀ {Z} (k : Y ⟶ Z) (r : (productInterval D).carrier.obj Z),
        (hw.path a₁ χ₁ t₁ p₁).atI k r = (hw.path a₂ χ₂ t₂ p₂).atI k r := by
    rintro a₁ _ rfl χ₁ _ rfl t₁ t₂ ht p₁ p₂ hp
    have hteq : t₁ = t₂ := by
      apply PartialPoint.ext; funext Z k hk; exact ht k hk hk
    subst hteq
    have hpeq : p₁ = p₂ := by
      apply PartialFiberPath.ext; funext Z k hk
      apply FiberPath.ext; funext W l s; exact hp k hk hk l s
    subst hpeq
    exact ⟨rfl, fun _ _ ↦ rfl⟩
  have hres := hstep _ _ ha _ _ hχ
    ((ugPartPoint φ T A w e₁ χ g (h.hom ≫ f) hf₁).restrict m)
    (ugPartPoint φ T A w e₂ ((productInterval D).facePresheaf.map h.hom χ) (g.restrict h) f hf)
    (fun {Z} k h₁ h₂ ↦ by
      rw [PartialPoint.restrict_val]; dsimp only [ugPartPoint]
      let q₁ : e₁.obj ⟶ Z := (h.hom ≫ f) ≫ (𝟙 Y ≫ k)
      let q₂ : e₁.obj ⟶ Z := h.hom ≫ (f ≫ k)
      have hq : q₁ = q₂ := by simp [q₁, q₂]
      have ha₁ : ((productInterval D).faceSieve χ).arrows q₁.unop := h₁
      have ha₂ : ((productInterval D).faceSieve χ).arrows q₂.unop := h₂
      have hm₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e₁ q₁))).arrows
          (𝟙 Z).unop := by
        rw [faceSieve_restrict_eq_top φ e₁ q₁
          (((productInterval D).faceSieve (φ.eval e₁)).downward_closed hf₁ (𝟙 Y ≫ k).unop)]
        trivial
      have hm₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e₁ q₂))).arrows
          (𝟙 Z ≫ 𝟙 Z).unop := by
        have hq₂ : ((productInterval D).faceSieve (φ.eval e₁)).arrows q₂.unop := by
          have : q₂ = (h.hom ≫ f) ≫ k := (Category.assoc h.hom f k).symm
          rw [this]
          exact ((productInterval D).faceSieve (φ.eval e₁)).downward_closed hf₁ k.unop
        rw [faceSieve_restrict_eq_top φ e₁ q₂ hq₂]; trivial
      have he : ∀ (r₁ r₂ : e₁.obj ⟶ Z) (hr : r₁ = r₂)
          (hr₁ : ((productInterval D).faceSieve χ).arrows r₁.unop)
          (hr₂ : ((productInterval D).faceSieve χ).arrows r₂.unop)
          (s₁ s₂ : Z ⟶ Z) (hs : s₁ = s₂)
          (hs₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e₁ r₁))).arrows s₁.unop)
          (hs₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e₁ r₂))).arrows s₂.unop)
          (n₁ : faceTrueEl φ (elemRestrict (elemRestrict e₁ r₁) s₁)
            (faceSieve_restrict_eq_top φ (elemRestrict e₁ r₁) s₁ hs₁) ⟶
            elemRestrict (faceTrueEl φ (elemRestrict e₂ f)
              (faceSieve_restrict_eq_top φ e₂ f hf)) k)
          (n₂ : faceTrueEl φ (elemRestrict (elemRestrict e₁ r₂) s₂)
            (faceSieve_restrict_eq_top φ (elemRestrict e₁ r₂) s₂ hs₂) ⟶
            elemRestrict (faceTrueEl φ (elemRestrict e₂ f)
              (faceSieve_restrict_eq_top φ e₂ f hf)) k)
          (hn : n₁.hom = n₂.hom),
          T.map n₁ ((g.val r₁ hr₁).part.val s₁ hs₁) =
            T.map n₂ ((g.val r₂ hr₂).part.val s₂ hs₂) := by
        rintro r₁ _ rfl _ _ s₁ _ rfl _ _ n₁ n₂ hn; exact map_eq_of_hom_eq T hn _
      refine ((map_comp_apply T _ _ _).symm.trans ?_).trans (map_comp_apply T _ _ _)
      exact he q₁ q₂ hq ha₁ ha₂ (𝟙 Z) (𝟙 Z ≫ 𝟙 Z) (by simp) hm₁ hm₂ _ _
        (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; rfl))
    ((ugPartPath φ T A w e₁ a χ g p (h.hom ≫ f) hf₁).restrict m)
    (ugPartPath φ T A w e₂ (A.map h a) ((productInterval D).facePresheaf.map h.hom χ)
      (g.restrict h) (p.restrict h) f hf)
    (fun {Z} k h₁ h₂ {W} l s ↦ by
      rw [PartialFiberPath.restrict_path_atI]; dsimp only [ugPartPath]
      have he : ∀ (q₁ q₂ : e₁.obj ⟶ Z) (hq : q₁ = q₂)
          (ha₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
          (ha₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
          (n₁ : elemRestrict (elemRestrict e₁ q₁) l ⟶
            elemRestrict (elemRestrict (elemRestrict e₂ f) k) l)
          (n₂ : elemRestrict (elemRestrict e₁ q₂) l ⟶
            elemRestrict (elemRestrict (elemRestrict e₂ f) k) l)
          (hn : n₁.hom = n₂.hom),
          A.map n₁ ((p.path q₁ ha₁).atI l s) = A.map n₂ ((p.path q₂ ha₂).atI l s) := by
        rintro q₁ _ rfl _ _ n₁ n₂ hn; exact map_eq_of_hom_eq A hn _
      refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
      exact he ((h.hom ≫ f) ≫ (𝟙 Y ≫ k)) (h.hom ≫ (f ≫ k)) (by simp) _ _ _ _
        (by change 𝟙 W ≫ 𝟙 W = 𝟙 W ≫ 𝟙 W; rfl))
  exact ⟨(hw.preimage_natural m _ _ _ _).trans hres.1,
    fun k r ↦ (hw.path_natural m _ _ _ _ k r).trans (hres.2 k r)⟩

private theorem ugT_natural (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g)
    {Y Z : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y) (k : Y ⟶ Z)
    (hf : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop) :
    T.map (faceTrueHom φ (homRestrictComp e f k)
        (faceSieve_restrict_eq_top φ e f hf)
        (faceSieve_restrict_eq_top φ e (f ≫ k)
          (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop)))
      (ugT φ T A w hw e a χ g p f hf) =
    ugT φ T A w hw e a χ g p (f ≫ k)
      (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop) := by
  let m : faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hf) ⟶
      faceTrueEl φ (elemRestrict e (f ≫ k))
        (faceSieve_restrict_eq_top φ e (f ≫ k)
          (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop)) :=
    faceTrueHom φ (homRestrictComp e f k) _ _
  refine (hw.preimage_natural m _ _ _ _).trans ?_
  have ha : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map m
      (toSubstA φ A (faceSieve_restrict_eq_top φ e f hf) (A.map (homRestrict e f) a)) =
      toSubstA φ A (faceSieve_restrict_eq_top φ e (f ≫ k)
        (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))
        (A.map (homRestrict e (f ≫ k)) a) := by
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact map_eq_of_hom_eq A rfl a
  have hχ : (productInterval D).facePresheaf.map m.hom
      ((productInterval D).facePresheaf.map f χ) =
      (productInterval D).facePresheaf.map (f ≫ k) χ :=
    (map_comp_apply (productInterval D).facePresheaf f k χ).symm
  have hstep : ∀ (a₁ a₂ : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).obj
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))))
      (ha' : a₁ = a₂)
      (χ₁ χ₂ : (productInterval D).facePresheaf.obj Z) (hχ' : χ₁ = χ₂)
      (t₁ : PartialPoint (productInterval D) T
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) χ₁)
      (t₂ : PartialPoint (productInterval D) T
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) χ₂)
      (ht : ∀ {W} (l : Z ⟶ W) (h₁ : ((productInterval D).faceSieve χ₁).arrows l.unop)
        (h₂ : ((productInterval D).faceSieve χ₂).arrows l.unop), t₁.val l h₁ = t₂.val l h₂)
      (p₁ : PartialFiberPath (productInterval D) w
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) a₁ χ₁ t₁)
      (p₂ : PartialFiberPath (productInterval D) w
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) a₂ χ₂ t₂)
      (hp : ∀ {W} (l : Z ⟶ W) (h₁ : ((productInterval D).faceSieve χ₁).arrows l.unop)
        (h₂ : ((productInterval D).faceSieve χ₂).arrows l.unop)
        {U} (q : W ⟶ U) (s : (productInterval D).carrier.obj U),
        (p₁.path l h₁).atI q s = (p₂.path l h₂).atI q s),
      hw.preimage a₁ χ₁ t₁ p₁ = hw.preimage a₂ χ₂ t₂ p₂ := by
    rintro a₁ _ rfl χ₁ _ rfl t₁ t₂ ht p₁ p₂ hp
    have hteq : t₁ = t₂ := by
      apply PartialPoint.ext; funext W l hl; exact ht l hl hl
    subst hteq
    have hpeq : p₁ = p₂ := by
      apply PartialFiberPath.ext; funext W l hl
      apply FiberPath.ext; funext U q s; exact hp l hl hl q s
    subst hpeq; rfl
  refine hstep _ _ ha _ _ hχ _ _ (fun {W} l h₁ h₂ ↦ ?_) _ _ (fun {W} l h₁ h₂ {U} q s ↦ ?_)
  · rw [PartialPoint.restrict_val]; dsimp only [ugPartPoint]
    have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
        (ha₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
        (ha₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
        (hm₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e q₁))).arrows (𝟙 W).unop)
        (hm₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e q₂))).arrows (𝟙 W).unop)
        (n₁ : faceTrueEl φ (elemRestrict (elemRestrict e q₁) (𝟙 W))
          (faceSieve_restrict_eq_top φ (elemRestrict e q₁) (𝟙 W) hm₁) ⟶
          elemRestrict (faceTrueEl φ (elemRestrict e (f ≫ k))
            (faceSieve_restrict_eq_top φ e (f ≫ k)
              (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) l)
        (n₂ : faceTrueEl φ (elemRestrict (elemRestrict e q₂) (𝟙 W))
          (faceSieve_restrict_eq_top φ (elemRestrict e q₂) (𝟙 W) hm₂) ⟶
          elemRestrict (faceTrueEl φ (elemRestrict e (f ≫ k))
            (faceSieve_restrict_eq_top φ e (f ≫ k)
              (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) l)
        (hn : n₁.hom = n₂.hom),
        T.map n₁ ((g.val q₁ ha₁).part.val (𝟙 W) hm₁) =
          T.map n₂ ((g.val q₂ ha₂).part.val (𝟙 W) hm₂) := by
      rintro q₁ _ rfl _ _ _ _ n₁ n₂ hn; exact map_eq_of_hom_eq T hn _
    refine (map_comp_apply T _ _ _).symm.trans ?_
    exact he (f ≫ (k ≫ l)) ((f ≫ k) ≫ l) (Category.assoc f k l).symm _ _ _ _ _ _
      (by change 𝟙 W ≫ 𝟙 W = 𝟙 W; simp)
  · rw [PartialFiberPath.restrict_path_atI]; dsimp only [ugPartPath]
    have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
        (ha₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
        (ha₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
        (n₁ : elemRestrict (elemRestrict e q₁) q ⟶
          elemRestrict (elemRestrict (elemRestrict e (f ≫ k)) l) q)
        (n₂ : elemRestrict (elemRestrict e q₂) q ⟶
          elemRestrict (elemRestrict (elemRestrict e (f ≫ k)) l) q)
        (hn : n₁.hom = n₂.hom),
        A.map n₁ ((p.path q₁ ha₁).atI q s) = A.map n₂ ((p.path q₂ ha₂).atI q s) := by
      rintro q₁ _ rfl _ _ n₁ n₂ hn; exact map_eq_of_hom_eq A hn _
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact he (f ≫ (k ≫ l)) ((f ≫ k) ≫ l) (Category.assoc f k l).symm _ _ _ _
      (by change 𝟙 U ≫ 𝟙 U = 𝟙 U; simp)

private theorem ugP_natural (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g)
    {Y Z : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y) (k : Y ⟶ Z)
    (hf : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop)
    {W : (Cube × D)ᵒᵖ} (l : Z ⟶ W) (r : (productInterval D).carrier.obj W) :
    let m : faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hf) ⟶
        faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop)) :=
      faceTrueHom φ (homRestrictComp e f k) _ _
    (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map (homRestrictShift m l)
      ((ugP φ T A w hw e a χ g p f hf).atI (k ≫ l) r) =
    (ugP φ T A w hw e a χ g p (f ≫ k)
      (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop)).atI l r := by
  intro m
  refine (hw.path_natural m _ _ _ _ l r).trans ?_
  have ha : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map m
      (toSubstA φ A (faceSieve_restrict_eq_top φ e f hf) (A.map (homRestrict e f) a)) =
      toSubstA φ A (faceSieve_restrict_eq_top φ e (f ≫ k)
        (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))
        (A.map (homRestrict e (f ≫ k)) a) := by
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact map_eq_of_hom_eq A rfl a
  have hχ : (productInterval D).facePresheaf.map m.hom
      ((productInterval D).facePresheaf.map f χ) =
      (productInterval D).facePresheaf.map (f ≫ k) χ :=
    (map_comp_apply (productInterval D).facePresheaf f k χ).symm
  have hstep : ∀ (a₁ a₂ : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).obj
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))))
      (ha' : a₁ = a₂)
      (χ₁ χ₂ : (productInterval D).facePresheaf.obj Z) (hχ' : χ₁ = χ₂)
      (t₁ : PartialPoint (productInterval D) T
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) χ₁)
      (t₂ : PartialPoint (productInterval D) T
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) χ₂)
      (ht : ∀ {U} (q : Z ⟶ U) (h₁ : ((productInterval D).faceSieve χ₁).arrows q.unop)
        (h₂ : ((productInterval D).faceSieve χ₂).arrows q.unop), t₁.val q h₁ = t₂.val q h₂)
      (p₁ : PartialFiberPath (productInterval D) w
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) a₁ χ₁ t₁)
      (p₂ : PartialFiberPath (productInterval D) w
        (faceTrueEl φ (elemRestrict e (f ≫ k))
          (faceSieve_restrict_eq_top φ e (f ≫ k)
            (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) a₂ χ₂ t₂)
      (hp : ∀ {U} (q : Z ⟶ U) (h₁ : ((productInterval D).faceSieve χ₁).arrows q.unop)
        (h₂ : ((productInterval D).faceSieve χ₂).arrows q.unop)
        {V} (s₁ : U ⟶ V) (s : (productInterval D).carrier.obj V),
        (p₁.path q h₁).atI s₁ s = (p₂.path q h₂).atI s₁ s),
      (hw.path a₁ χ₁ t₁ p₁).atI l r = (hw.path a₂ χ₂ t₂ p₂).atI l r := by
    rintro a₁ _ rfl χ₁ _ rfl t₁ t₂ ht p₁ p₂ hp
    have hteq : t₁ = t₂ := by
      apply PartialPoint.ext; funext U q hq; exact ht q hq hq
    subst hteq
    have hpeq : p₁ = p₂ := by
      apply PartialFiberPath.ext; funext U q hq
      apply FiberPath.ext; funext V s₁ s; exact hp q hq hq s₁ s
    subst hpeq; rfl
  refine hstep _ _ ha _ _ hχ _ _ (fun {U} q h₁ h₂ ↦ ?_) _ _ (fun {U} q h₁ h₂ {V} s₁ s ↦ ?_)
  · rw [PartialPoint.restrict_val]; dsimp only [ugPartPoint]
    have he : ∀ (q₁ q₂ : e.obj ⟶ U) (hq : q₁ = q₂)
        (ha₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
        (ha₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
        (hm₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e q₁))).arrows (𝟙 U).unop)
        (hm₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e q₂))).arrows (𝟙 U).unop)
        (n₁ : faceTrueEl φ (elemRestrict (elemRestrict e q₁) (𝟙 U))
          (faceSieve_restrict_eq_top φ (elemRestrict e q₁) (𝟙 U) hm₁) ⟶
          elemRestrict (faceTrueEl φ (elemRestrict e (f ≫ k))
            (faceSieve_restrict_eq_top φ e (f ≫ k)
              (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) q)
        (n₂ : faceTrueEl φ (elemRestrict (elemRestrict e q₂) (𝟙 U))
          (faceSieve_restrict_eq_top φ (elemRestrict e q₂) (𝟙 U) hm₂) ⟶
          elemRestrict (faceTrueEl φ (elemRestrict e (f ≫ k))
            (faceSieve_restrict_eq_top φ e (f ≫ k)
              (((productInterval D).faceSieve (φ.eval e)).downward_closed hf k.unop))) q)
        (hn : n₁.hom = n₂.hom),
        T.map n₁ ((g.val q₁ ha₁).part.val (𝟙 U) hm₁) =
          T.map n₂ ((g.val q₂ ha₂).part.val (𝟙 U) hm₂) := by
      rintro q₁ _ rfl _ _ _ _ n₁ n₂ hn; exact map_eq_of_hom_eq T hn _
    refine (map_comp_apply T _ _ _).symm.trans ?_
    exact he (f ≫ (k ≫ q)) ((f ≫ k) ≫ q) (Category.assoc f k q).symm _ _ _ _ _ _
      (by change 𝟙 U ≫ 𝟙 U = 𝟙 U; simp)
  · rw [PartialFiberPath.restrict_path_atI]; dsimp only [ugPartPath]
    have he : ∀ (q₁ q₂ : e.obj ⟶ U) (hq : q₁ = q₂)
        (ha₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
        (ha₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
        (n₁ : elemRestrict (elemRestrict e q₁) s₁ ⟶
          elemRestrict (elemRestrict (elemRestrict e (f ≫ k)) q) s₁)
        (n₂ : elemRestrict (elemRestrict e q₂) s₁ ⟶
          elemRestrict (elemRestrict (elemRestrict e (f ≫ k)) q) s₁)
        (hn : n₁.hom = n₂.hom),
        A.map n₁ ((p.path q₁ ha₁).atI s₁ s) = A.map n₂ ((p.path q₂ ha₂).atI s₁ s) := by
      rintro q₁ _ rfl _ _ n₁ n₂ hn; exact map_eq_of_hom_eq A hn _
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact he (f ≫ (k ≫ q)) ((f ≫ k) ≫ q) (Category.assoc f k q).symm _ _ _ _
      (by change 𝟙 V ≫ 𝟙 V = 𝟙 V; simp)

private theorem ug_overlap (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g)
    {Y : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y)
    (hχ : ((productInterval D).faceSieve χ).arrows f.unop)
    (hφ : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop)
    (r : (productInterval D).carrier.obj Y) :
    A.map (elHom (𝟙 Y) (by
      change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)) = Γ.map f e.val
      rw [map_id_apply, map_id_apply]) : elemRestrict (elemRestrict e f) (𝟙 Y) ⟶ elemRestrict e f)
      ((p.path f hχ).atI (𝟙 Y) r) =
    A.map (elHom (𝟙 Y) (by
      change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)) = Γ.map f e.val
      rw [map_id_apply, map_id_apply]) :
        (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
          (elemRestrict (faceTrueEl φ (elemRestrict e f) (faceSieve_restrict_eq_top φ e f hφ))
            (𝟙 Y)) ⟶ elemRestrict e f)
      ((ugP φ T A w hw e a χ g p f hφ).atI (𝟙 Y) r) := by
  have hχf : ((productInterval D).faceSieve ((productInterval D).facePresheaf.map f χ)).arrows
      (𝟙 Y).unop := by
    change ((productInterval D).faceSieve χ).arrows (𝟙 Y.unop ≫ f.unop)
    rw [Category.id_comp]; exact hχ
  have hpf := hw.path_face
    (toSubstA φ A (faceSieve_restrict_eq_top φ e f hφ) (A.map (homRestrict e f) a))
    ((productInterval D).facePresheaf.map f χ)
    (ugPartPoint φ T A w e χ g f hφ) (ugPartPath φ T A w e a χ g p f hφ) (𝟙 Y) hχf (𝟙 Y) r
  rw [substTy_map_eq] at hpf; dsimp only [ugPartPath] at hpf
  have he : ∀ (q₁ q₂ : e.obj ⟶ Y) (hq : q₁ = q₂)
      (h₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
      (h₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
      (m₁ : elemRestrict (elemRestrict e q₁) (𝟙 Y) ⟶ elemRestrict e f)
      (m₂ : elemRestrict (elemRestrict e q₂) (𝟙 Y) ⟶ elemRestrict e f) (hm : m₁.hom = m₂.hom),
      A.map m₁ ((p.path q₁ h₁).atI (𝟙 Y) r) = A.map m₂ ((p.path q₂ h₂).atI (𝟙 Y) r) := by
    rintro q₁ _ rfl _ _ m₁ m₂ hm; exact map_eq_of_hom_eq A hm _
  have h1 := he f (f ≫ 𝟙 Y) (Category.comp_id f).symm hχ hχf
    (elHom (𝟙 Y) (by
      change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)) = Γ.map f e.val
      rw [map_id_apply, map_id_apply]))
    ((elHom (𝟙 Y) (by
      change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (f ≫ 𝟙 Y) e.val)) =
        Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val))
      rw [Category.comp_id, map_id_apply, map_id_apply]) :
      elemRestrict (elemRestrict e (f ≫ 𝟙 Y)) (𝟙 Y) ⟶
        elemRestrict (elemRestrict (elemRestrict e f) (𝟙 Y)) (𝟙 Y)) ≫
      elHom (𝟙 Y) (by
        change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val))) = Γ.map f e.val
        rw [map_id_apply, map_id_apply, map_id_apply]))
    (by change 𝟙 Y = 𝟙 Y ≫ 𝟙 Y; simp)
  refine h1.trans ((map_comp_apply A _ _ _).trans ?_)
  refine (congrArg (A.map _) hpf.symm).trans ?_
  refine (map_comp_apply A _ _ _).symm.trans ?_
  have he2 : ∀ (k₁ k₂ : Y ⟶ Y) (hk : k₁ = k₂)
      (m₁ : elemRestrict (elemRestrict e f) k₁ ⟶ elemRestrict e f)
      (m₂ : elemRestrict (elemRestrict e f) k₂ ⟶ elemRestrict e f) (hm : m₁.hom = m₂.hom),
      A.map m₁ ((ugP φ T A w hw e a χ g p f hφ).atI k₁ r) =
        A.map m₂ ((ugP φ T A w hw e a χ g p f hφ).atI k₂ r) := by
    rintro k₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq A hm _
  exact he2 (𝟙 Y ≫ 𝟙 Y) (𝟙 Y) (Category.id_comp _) _ _ (by change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y; simp)

private noncomputable def ugLine (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g) :
    PartialLine (productInterval D) A (constCtxPath (productInterval D) e)
      (faceSup D χ (φ.eval e)) where
  atI {Y} f r hf := by
    classical
    by_cases hχ : ((productInterval D).faceSieve χ).arrows f.unop
    · exact A.map (elHom (𝟙 Y) (by
        change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)) = Γ.map f e.val
        rw [map_id_apply, map_id_apply])) ((p.path f hχ).atI (𝟙 Y) (dmRev r))
    · have hφ : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop :=
        (faceSup_arrows D χ (φ.eval e) f.unop).mp hf |>.resolve_left hχ
      exact A.map (elHom (𝟙 Y) (by
        change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)) = Γ.map f e.val
        rw [map_id_apply, map_id_apply])) ((ugP φ T A w hw e a χ g p f hφ).atI (𝟙 Y) (dmRev r))
  natural {Y Z} f k r hf := by
    classical
    by_cases hχ : ((productInterval D).faceSieve χ).arrows f.unop
    · have hχ' : ((productInterval D).faceSieve χ).arrows (f ≫ k).unop :=
        ((productInterval D).faceSieve χ).downward_closed hχ k.unop
      simp only [hχ, hχ', ↓reduceDIte]
      have hpn := (p.path f hχ).natural (𝟙 Y) k (dmRev r)
      have hnat := p.natural f k hχ (𝟙 Z) (dmRev ((productInterval D).carrier.map k r))
      have he : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
          (s₁ s₂ : (productInterval D).carrier.obj Z) (hs : s₁ = s₂)
          (m₁ : elemRestrict (elemRestrict e f) q₁ ⟶ elemRestrict e (f ≫ k))
          (m₂ : elemRestrict (elemRestrict e f) q₂ ⟶ elemRestrict e (f ≫ k))
          (hm : m₁.hom = m₂.hom),
          A.map m₁ ((p.path f hχ).atI q₁ s₁) = A.map m₂ ((p.path f hχ).atI q₂ s₂) := by
        rintro q₁ _ rfl s₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq A hm _
      have hstep := he (𝟙 Y ≫ k) (k ≫ 𝟙 Z) (by simp)
        ((productInterval D).carrier.map k (dmRev r))
        (dmRev ((productInterval D).carrier.map k r))
        ((productInterval D).map_dmRev k r)
        (elHom (𝟙 Z) (by
          change Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ k) (Γ.map f e.val)) = Γ.map (f ≫ k) e.val
          rw [map_id_apply, Category.id_comp, map_comp_apply Γ]))
        (homRestrictShift (homRestrictComp e f k) (𝟙 Z) ≫ elHom (𝟙 Z) (by
          change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)) = Γ.map (f ≫ k) e.val
          rw [map_id_apply, map_id_apply]))
        (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp)
      rw [← hpn] at hstep
      refine (map_comp_apply A _ _ _).symm.trans ?_
      refine (?_ : _ = _).trans (hstep.trans ?_)
      · refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change 𝟙 Y ≫ k = k ≫ 𝟙 Z; simp) _
      · exact (map_comp_apply A _ _ _).trans (congrArg (A.map _) hnat)
    · have hφ : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop :=
        (faceSup_arrows D χ (φ.eval e) f.unop).mp hf |>.resolve_left hχ
      have hφ' : ((productInterval D).faceSieve (φ.eval e)).arrows (f ≫ k).unop :=
        ((productInterval D).faceSieve (φ.eval e)).downward_closed hφ k.unop
      have hmain : A.map ((constCtxPath (productInterval D) e).homComp f k r)
          (A.map (elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)) = Γ.map f e.val
            rw [map_id_apply, map_id_apply]))
            ((ugP φ T A w hw e a χ g p f hφ).atI (𝟙 Y) (dmRev r))) =
          A.map (elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)) = Γ.map (f ≫ k) e.val
            rw [map_id_apply, map_id_apply]))
            ((ugP φ T A w hw e a χ g p (f ≫ k) hφ').atI (𝟙 Z)
              (dmRev ((productInterval D).carrier.map k r))) := by
        have hpn := (ugP φ T A w hw e a χ g p f hφ).natural (𝟙 Y) k (dmRev r)
        have hnat := ugP_natural φ T A w hw e a χ g p f k hφ (𝟙 Z)
          (dmRev ((productInterval D).carrier.map k r))
        have he : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
            (s₁ s₂ : (productInterval D).carrier.obj Z) (hs : s₁ = s₂)
            (m₁ : elemRestrict (elemRestrict e f) q₁ ⟶ elemRestrict e (f ≫ k))
            (m₂ : elemRestrict (elemRestrict e f) q₂ ⟶ elemRestrict e (f ≫ k))
            (hm : m₁.hom = m₂.hom),
            A.map m₁ ((ugP φ T A w hw e a χ g p f hφ).atI q₁ s₁) =
              A.map m₂ ((ugP φ T A w hw e a χ g p f hφ).atI q₂ s₂) := by
          rintro q₁ _ rfl s₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq A hm _
        have hstep := he (𝟙 Y ≫ k) (k ≫ 𝟙 Z) (by simp)
          ((productInterval D).carrier.map k (dmRev r))
          (dmRev ((productInterval D).carrier.map k r))
          ((productInterval D).map_dmRev k r)
          (elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ k) (Γ.map f e.val)) = Γ.map (f ≫ k) e.val
            rw [map_id_apply, Category.id_comp, map_comp_apply Γ]))
          (homRestrictShift (homRestrictComp e f k) (𝟙 Z) ≫ elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)) = Γ.map (f ≫ k) e.val
            rw [map_id_apply, map_id_apply]))
          (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp)
        rw [← hpn] at hstep
        refine (map_comp_apply A _ _ _).symm.trans ?_
        refine (?_ : _ = _).trans (hstep.trans ?_)
        · refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
          exact map_eq_of_hom_eq A (by change 𝟙 Y ≫ k = k ≫ 𝟙 Z; simp) _
        · exact (map_comp_apply A _ _ _).trans (congrArg (A.map _) hnat)
      simp only [hχ, ↓reduceDIte]
      by_cases hχ' : ((productInterval D).faceSieve χ).arrows (f ≫ k).unop
      · simp only [hχ', ↓reduceDIte]
        exact hmain.trans
          (ug_overlap φ T A w hw e a χ g p (f ≫ k) hχ' hφ'
            (dmRev ((productInterval D).carrier.map k r))).symm
      · simp only [hχ', ↓reduceDIte]
        exact hmain

private theorem ugBase_face (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g)
    {Y : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y)
    (hf : ((productInterval D).faceSieve (faceSup D χ (φ.eval e))).arrows f.unop) :
    A.map ((constCtxPath (productInterval D) e).homBot f) (A.map (homRestrict e (𝟙 e.obj)) a) =
      (ugLine φ T A w hw e a χ g p).atI f ⊥ hf := by
  classical
  dsimp only [ugLine]
  by_cases hχ : ((productInterval D).faceSieve χ).arrows f.unop
  · simp only [hχ, ↓reduceDIte]
    have h1 : (p.path f hχ).atI (𝟙 Y) (dmRev (⊥ : (productInterval D).carrier.obj Y)) =
        A.map (homRestrict (elemRestrict e f) (𝟙 Y)) (A.map (homRestrict e f) a) := by
      rw [dmRev_bot, (p.path f hχ).at_one (𝟙 Y)]
    rw [h1]
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
      ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
    exact map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ f = (f ≫ 𝟙 Y) ≫ 𝟙 Y; simp) a
  · simp only [hχ, ↓reduceDIte]
    have hφ : ((productInterval D).faceSieve (φ.eval e)).arrows f.unop :=
      (faceSup_arrows D χ (φ.eval e) f.unop).mp hf |>.resolve_left hχ
    have h1 : (ugP φ T A w hw e a χ g p f hφ).atI (𝟙 Y)
        (dmRev (⊥ : (productInterval D).carrier.obj Y)) =
        A.map (homRestrict (elemRestrict e f) (𝟙 Y)) (A.map (homRestrict e f) a) := by
      rw [dmRev_bot, (ugP φ T A w hw e a χ g p f hφ).at_one (𝟙 Y)]
      rfl
    rw [h1]
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
      ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
    exact map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ f = (f ≫ 𝟙 Y) ≫ 𝟙 Y; simp) a

private noncomputable def ugFill (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g)
    {Y : (Cube × D)ᵒᵖ} (f : e.obj ⟶ Y) (r : (productInterval D).carrier.obj Y) :
    A.obj (elemRestrict e f) :=
  fillVal (productInterval_isDisjunctive D) cA (constCtxPath (productInterval D) e)
    (faceSup D χ (φ.eval e)) (ugLine φ T A w hw e a χ g p)
    (A.map (homRestrict e (𝟙 e.obj)) a) (ugBase_face φ T A w hw e a χ g p) f r

private theorem ugFill_restrict {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (a : A.obj e₁)
    (χ : (productInterval D).facePresheaf.obj e₁.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e₁ χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e₁ a χ g)
    {Z : (Cube × D)ᵒᵖ} (k : e₂.obj ⟶ Z) (r : (productInterval D).carrier.obj Z) :
    A.map (homRestrictShift h k) (ugFill φ T A w cA hw e₁ a χ g p (h.hom ≫ k) r) =
      ugFill φ T A w cA hw e₂ (A.map h a) ((productInterval D).facePresheaf.map h.hom χ)
        (g.restrict h) (p.restrict h) k r := by
  have hb₁ : ∀ {W : (Cube × D)ᵒᵖ} (g' : e₂.obj ⟶ W)
      (hg' : ((productInterval D).faceSieve
        ((productInterval D).facePresheaf.map h.hom (faceSup D χ (φ.eval e₁)))).arrows g'.unop),
      A.map (((constCtxPath (productInterval D) e₁).restrict h.hom).homBot g')
        (A.map ((constCtxPath (productInterval D) e₁).homBotRestrict h.hom)
          (A.map (homRestrict e₁ (𝟙 e₁.obj)) a)) =
      ((ugLine φ T A w hw e₁ a χ g p).restrict h.hom).atI g' ⊥ hg' := fun {W} g' hg' ↦ by
    rw [PartialLine.restrict_atI]
    rw [← ugBase_face φ T A w hw e₁ a χ g p (h.hom ≫ g') hg']
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact map_eq_of_hom_eq A (by change h.hom ≫ g' = h.hom ≫ g'; rfl) _
  have h1 := fillVal_restrict (productInterval_isDisjunctive D) cA
    (constCtxPath (productInterval D) e₁) (faceSup D χ (φ.eval e₁))
    (ugLine φ T A w hw e₁ a χ g p) (A.map (homRestrict e₁ (𝟙 e₁.obj)) a)
    (ugBase_face φ T A w hw e₁ a χ g p) h.hom k r hb₁
  have hγ : (constCtxPath (productInterval D) e₁).restrict h.hom =
      constCtxPath (productInterval D) e₂ := by
    apply CtxPath.ext; funext W q s
    change Γ.map (h.hom ≫ q) e₁.val = Γ.map q e₂.val
    rw [map_comp_apply Γ, h.map_val]
  have hface : (productInterval D).facePresheaf.map h.hom (faceSup D χ (φ.eval e₁)) =
      faceSup D ((productInterval D).facePresheaf.map h.hom χ) (φ.eval e₂) :=
    (faceSup_map h.hom χ (φ.eval e₁)).trans (congrArg (faceSup D _) (φ.naturality h))
  have hstep : ∀ (γ₁ γ₂ : CtxPath (productInterval D) Γ e₂.obj) (hγ' : γ₁ = γ₂)
      (ψ₁ ψ₂ : (productInterval D).facePresheaf.obj e₂.obj) (hψ' : ψ₁ = ψ₂)
      (u₁ : PartialLine (productInterval D) A γ₁ ψ₁)
      (u₂ : PartialLine (productInterval D) A γ₂ ψ₂)
      (hu : ∀ {W} (q : e₂.obj ⟶ W) (s : (productInterval D).carrier.obj W)
        (h₁ : ((productInterval D).faceSieve ψ₁).arrows q.unop)
        (h₂ : ((productInterval D).faceSieve ψ₂).arrows q.unop),
        HEq (u₁.atI q s h₁) (u₂.atI q s h₂))
      (b₁ : A.obj (γ₁.elem (𝟙 e₂.obj) ⊥)) (b₂ : A.obj (γ₂.elem (𝟙 e₂.obj) ⊥))
      (hb : HEq b₁ b₂) (hb₁ hb₂),
      HEq (fillVal (productInterval_isDisjunctive D) cA γ₁ ψ₁ u₁ b₁ hb₁ k r)
        (fillVal (productInterval_isDisjunctive D) cA γ₂ ψ₂ u₂ b₂ hb₂ k r) := by
    rintro γ₁ _ rfl ψ₁ _ rfl u₁ u₂ hu b₁ _ rfl hb₁ hb₂
    have hueq : u₁ = u₂ := by
      apply PartialLine.ext; funext W q s hq; exact eq_of_heq (hu q s hq hq)
    subst hueq; rfl
  have heqK := congrArg (fun q : CtxPath (productInterval D) Γ e₂.obj ↦ q.elem k r) hγ
  have hfc := hstep _ _ hγ _ _ hface
    ((ugLine φ T A w hw e₁ a χ g p).restrict h.hom)
    (ugLine φ T A w hw e₂ (A.map h a) ((productInterval D).facePresheaf.map h.hom χ)
      (g.restrict h) (p.restrict h))
    (fun {W} q s h₁ h₂ ↦ by
      classical
      have heqQ := congrArg (fun p' : CtxPath (productInterval D) Γ e₂.obj ↦ p'.elem q s) hγ
      refine heq_of_map_eqToHom A heqQ ?_
      rw [PartialLine.restrict_atI]; dsimp only [ugLine]
      have hχiff : ((productInterval D).faceSieve χ).arrows (h.hom ≫ q).unop ↔
          ((productInterval D).faceSieve ((productInterval D).facePresheaf.map h.hom χ)).arrows
            q.unop := Iff.rfl
      by_cases hχ1 : ((productInterval D).faceSieve χ).arrows (h.hom ≫ q).unop
      · have hχ2 : ((productInterval D).faceSieve
            ((productInterval D).facePresheaf.map h.hom χ)).arrows q.unop := hχ1
        simp only [hχ1, hχ2, ↓reduceDIte]
        rw [PartialFiberPath.restrict_path_atI]
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by
          change 𝟙 W ≫ (eqToHom heqQ).hom = 𝟙 W ≫ 𝟙 W
          rw [el_eqToHom_hom heqQ]; simp) _
      · have hχ2 : ¬((productInterval D).faceSieve
            ((productInterval D).facePresheaf.map h.hom χ)).arrows q.unop := hχ1
        simp only [hχ1, hχ2, ↓reduceDIte]
        have hφ2 : ((productInterval D).faceSieve (φ.eval e₂)).arrows q.unop :=
          (faceSup_arrows D _ (φ.eval e₂) q.unop).mp h₂ |>.resolve_left hχ2
        have hnatP := (ugPart_restrict_eq φ T A w hw h a χ g p q hφ2).2 (𝟙 W) (dmRev s)
        rw [substTy_map_eq] at hnatP
        rw [← hnatP]
        have hφ1 : ((productInterval D).faceSieve (φ.eval e₁)).arrows (h.hom ≫ q).unop :=
          faceSieve_pullback_mem φ h q hφ2
        have he2 : ∀ (q₁ q₂ : W ⟶ W) (hq : q₁ = q₂)
            (m₁ : elemRestrict (elemRestrict e₁ (h.hom ≫ q)) q₁ ⟶ elemRestrict e₂ q)
            (m₂ : elemRestrict (elemRestrict e₁ (h.hom ≫ q)) q₂ ⟶ elemRestrict e₂ q)
            (hm : m₁.hom = m₂.hom),
            A.map m₁ ((ugP φ T A w hw e₁ a χ g p (h.hom ≫ q) hφ1).atI q₁ (dmRev s)) =
              A.map m₂ ((ugP φ T A w hw e₁ a χ g p (h.hom ≫ q) hφ1).atI q₂ (dmRev s)) := by
          rintro q₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq A hm _
        refine (map_comp_apply A _ _ _).symm.trans ?_
        refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        exact he2 (𝟙 W) (𝟙 W ≫ 𝟙 W) (by simp) _ _
          (by change 𝟙 W ≫ (eqToHom heqQ).hom = 𝟙 W ≫ 𝟙 W; rw [el_eqToHom_hom heqQ]; simp))
    _ _ (by
      have heqB := congrArg (fun p' : CtxPath (productInterval D) Γ e₂.obj ↦ p'.elem (𝟙 e₂.obj) ⊥)
        hγ
      refine heq_of_map_eqToHom A heqB ?_
      refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)).trans
        (map_comp_apply A _ _ _)
      exact map_eq_of_hom_eq A (by
        change 𝟙 e₁.obj ≫ (h.hom ≫ (eqToHom heqB).hom) = h.hom ≫ 𝟙 e₂.obj
        rw [el_eqToHom_hom heqB]
        simp) a)
    hb₁ (ugBase_face φ T A w hw e₂ (A.map h a) ((productInterval D).facePresheaf.map h.hom χ)
        (g.restrict h) (p.restrict h))
  refine (?_ : A.map (homRestrictShift h k) (ugFill φ T A w cA hw e₁ a χ g p (h.hom ≫ k) r) =
      A.map (eqToHom heqK) _).trans (map_eqToHom_eq_of_heq A heqK hfc)
  dsimp only [ugFill]
  rw [h1]
  exact map_eq_of_hom_eq A (by
    change 𝟙 Z = (eqToHom heqK).hom
    rw [el_eqToHom_hom heqK]; rfl) _

/-- Preimage element in `Glue'_Γ(φ, T, A, w)` for `ungluePrimeMap_isEquiv`. -/
private noncomputable def ugPreimage (e : Γ.Elements) (a : A.obj e)
    (χ : (productInterval D).facePresheaf.obj e.obj)
    (g : PartialPoint (productInterval D) (gluePrimeTy φ T A w) e χ)
    (p : PartialFiberPath (productInterval D) (ungluePrimeMap φ T A w) e a χ g) :
    GluePrimeElem φ T A w e where
  base := A.map (elHom (𝟙 e.obj) (by
      change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
      rw [map_id_apply, map_id_apply]) : elemRestrict e (𝟙 e.obj) ⟶ e)
    (ugFill φ T A w cA hw e a χ g p (𝟙 e.obj) ⊤)
  part :=
    { val := fun f hf ↦ ugT φ T A w hw e a χ g p f hf
      natural := fun f k hf ↦ ugT_natural φ T A w hw e a χ g p f k hf }
  compat {Y} f hf := by
    have hnat := fillVal_natural (productInterval_isDisjunctive D) cA
      (constCtxPath (productInterval D) e) (faceSup D χ (φ.eval e))
      (ugLine φ T A w hw e a χ g p) (A.map (homRestrict e (𝟙 e.obj)) a)
      (ugBase_face φ T A w hw e a χ g p) (𝟙 e.obj) f ⊤
    have hface := fillVal_face (productInterval_isDisjunctive D) cA
      (constCtxPath (productInterval D) e) (faceSup D χ (φ.eval e))
      (ugLine φ T A w hw e a χ g p) (A.map (homRestrict e (𝟙 e.obj)) a)
      (ugBase_face φ T A w hw e a χ g p) f ⊤
      ((faceSup_arrows D χ (φ.eval e) f.unop).mpr (Or.inr hf))
    have htop_val : (ugLine φ T A w hw e a χ g p).atI f ⊤
        ((faceSup_arrows D χ (φ.eval e) f.unop).mpr (Or.inr hf)) =
        w.app _ (ugT φ T A w hw e a χ g p f hf) := by
      classical
      have hφ_branch : A.map (elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)) = Γ.map f e.val
            rw [map_id_apply, map_id_apply]))
          ((ugP φ T A w hw e a χ g p f hf).atI (𝟙 Y)
            (dmRev (⊤ : (productInterval D).carrier.obj Y))) =
          w.app _ (ugT φ T A w hw e a χ g p f hf) := by
        rw [dmRev_top, (ugP φ T A w hw e a χ g p f hf).at_zero (𝟙 Y)]
        refine (map_comp_apply A _ _ _).symm.trans ?_
        exact (map_eq_of_hom_eq A (m₂ := 𝟙 _) (by change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y; simp) _).trans
          (map_id_apply A _)
      dsimp only [ugLine]
      by_cases hχ : ((productInterval D).faceSieve χ).arrows f.unop
      · simp only [hχ, ↓reduceDIte]
        exact (ug_overlap φ T A w hw e a χ g p f hχ hf
          (dmRev (⊤ : (productInterval D).carrier.obj Y))).trans hφ_branch
      · simp only [hχ, ↓reduceDIte]
        exact hφ_branch
    rw [← htop_val, ← hface]
    have hstep : A.map (homRestrict e f)
        (A.map (elHom (𝟙 e.obj) (by
            change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
            rw [map_id_apply, map_id_apply]) : elemRestrict e (𝟙 e.obj) ⟶ e)
          (ugFill φ T A w cA hw e a χ g p (𝟙 e.obj) ⊤)) =
        A.map (elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (Γ.map (𝟙 e.obj ≫ f) e.val) = Γ.map f e.val
            rw [map_id_apply, Category.id_comp]))
          (ugFill φ T A w cA hw e a χ g p (𝟙 e.obj ≫ f)
            ((productInterval D).carrier.map f ⊤)) := by
      dsimp only [ugFill]
      rw [← hnat]
      refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
      exact map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ f = f ≫ 𝟙 Y; simp) _
    rw [hstep]
    have he : ∀ (q₁ q₂ : e.obj ⟶ Y) (hq : q₁ = q₂)
        (r₁ r₂ : (productInterval D).carrier.obj Y) (hr : r₁ = r₂)
        (m : elemRestrict e q₁ ⟶ elemRestrict e q₂) (hm : m.hom = 𝟙 Y),
        A.map m (ugFill φ T A w cA hw e a χ g p q₁ r₁) =
          ugFill φ T A w cA hw e a χ g p q₂ r₂ := by
      rintro q₁ _ rfl r₁ _ rfl m hm
      have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
      rw [this, map_id_apply]
    exact (he (𝟙 e.obj ≫ f) f (Category.id_comp f) ((productInterval D).carrier.map f ⊤) ⊤
      ((productInterval D).map_top f) _ rfl).symm

/-- `ungluePrimeMap φ T A w : gluePrimeTy φ T A w ⟶ A` is a cubical equivalence whenever `w` is
an equivalence and `A` is fibrant (Cohen et al. 2016, §7.2). -/
noncomputable def ungluePrimeMap_isEquiv :
    IsEquivMap (productInterval D) (ungluePrimeMap φ T A w) where
  preimage {e} a χ g p := ugPreimage φ T A w cA hw e a χ g p
  path {e} a χ g p :=
    { atI := fun f j ↦ ugFill φ T A w cA hw e a χ g p f (dmRev j)
      natural := fun {Y Z} f k j ↦ by
        have hnat := fillVal_natural (productInterval_isDisjunctive D) cA
          (constCtxPath (productInterval D) e) (faceSup D χ (φ.eval e))
          (ugLine φ T A w hw e a χ g p) (A.map (homRestrict e (𝟙 e.obj)) a)
          (ugBase_face φ T A w hw e a χ g p) f k (dmRev j)
        refine hnat.trans ?_
        rw [(productInterval D).map_dmRev k j]
        rfl
      at_zero := fun {Y} f ↦ by
        rw [dmRev_bot]
        have hnat := fillVal_natural (productInterval_isDisjunctive D) cA
          (constCtxPath (productInterval D) e) (faceSup D χ (φ.eval e))
          (ugLine φ T A w hw e a χ g p) (A.map (homRestrict e (𝟙 e.obj)) a)
          (ugBase_face φ T A w hw e a χ g p) (𝟙 e.obj) f ⊤
        have he : ∀ (q₁ q₂ : e.obj ⟶ Y) (hq : q₁ = q₂)
            (r₁ r₂ : (productInterval D).carrier.obj Y) (hr : r₁ = r₂)
            (m : elemRestrict e q₁ ⟶ elemRestrict e q₂) (hm : m.hom = 𝟙 Y),
            A.map m (ugFill φ T A w cA hw e a χ g p q₁ r₁) =
              ugFill φ T A w cA hw e a χ g p q₂ r₂ := by
          rintro q₁ _ rfl r₁ _ rfl m hm
          have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
          rw [this, map_id_apply]
        refine (he (𝟙 e.obj ≫ f) f (Category.id_comp f) ((productInterval D).carrier.map f ⊤) ⊤
          ((productInterval D).map_top f)
          (elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (Γ.map (𝟙 e.obj ≫ f) e.val) = Γ.map f e.val
            rw [map_id_apply, Category.id_comp])) rfl).symm.trans ?_
        dsimp only [ugFill, ugPreimage]
        rw [← hnat]
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change f ≫ 𝟙 Y = 𝟙 e.obj ≫ f; simp) _
      at_one := fun {Y} f ↦ by
        rw [dmRev_top]
        have hbot := fillVal_bot (productInterval_isDisjunctive D) cA
          (constCtxPath (productInterval D) e) (faceSup D χ (φ.eval e))
          (ugLine φ T A w hw e a χ g p) (A.map (homRestrict e (𝟙 e.obj)) a)
          (ugBase_face φ T A w hw e a χ g p) f
        refine hbot.trans ((map_comp_apply A _ _ _).symm.trans ?_)
        exact map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ f = f; simp) a }
  preimage_face {e} a χ g p {Y} f hf := by
    apply GluePrimeElem.ext
    · change A.map (homRestrict e f) (ugPreimage φ T A w cA hw e a χ g p).base = (g.val f hf).base
      have hnat := fillVal_natural (productInterval_isDisjunctive D) cA
        (constCtxPath (productInterval D) e) (faceSup D χ (φ.eval e))
        (ugLine φ T A w hw e a χ g p) (A.map (homRestrict e (𝟙 e.obj)) a)
        (ugBase_face φ T A w hw e a χ g p) (𝟙 e.obj) f ⊤
      have hface := fillVal_face (productInterval_isDisjunctive D) cA
        (constCtxPath (productInterval D) e) (faceSup D χ (φ.eval e))
        (ugLine φ T A w hw e a χ g p) (A.map (homRestrict e (𝟙 e.obj)) a)
        (ugBase_face φ T A w hw e a χ g p) f ⊤
        ((faceSup_arrows D χ (φ.eval e) f.unop).mpr (Or.inl hf))
      have he : ∀ (q₁ q₂ : e.obj ⟶ Y) (hq : q₁ = q₂)
          (r₁ r₂ : (productInterval D).carrier.obj Y) (hr : r₁ = r₂)
          (m : elemRestrict e q₁ ⟶ elemRestrict e q₂) (hm : m.hom = 𝟙 Y),
          A.map m (ugFill φ T A w cA hw e a χ g p q₁ r₁) =
            ugFill φ T A w cA hw e a χ g p q₂ r₂ := by
        rintro q₁ _ rfl r₁ _ rfl m hm
        have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
        rw [this, map_id_apply]
      have hstep : A.map (homRestrict e f) (ugPreimage φ T A w cA hw e a χ g p).base =
          ugFill φ T A w cA hw e a χ g p f ⊤ := by
        refine (?_ : _ = A.map (elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (Γ.map (𝟙 e.obj ≫ f) e.val) = Γ.map f e.val
            rw [map_id_apply, Category.id_comp]))
          (ugFill φ T A w cA hw e a χ g p (𝟙 e.obj ≫ f)
            ((productInterval D).carrier.map f ⊤))).trans
          (he (𝟙 e.obj ≫ f) f (Category.id_comp f) ((productInterval D).carrier.map f ⊤) ⊤
            ((productInterval D).map_top f) _ rfl)
        dsimp only [ugPreimage, ugFill]
        rw [← hnat]
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change 𝟙 e.obj ≫ f = f ≫ 𝟙 Y; simp) _
      rw [hstep]
      dsimp only [ugFill]
      rw [hface]
      dsimp only [ugLine]
      simp only [hf, ↓reduceDIte]
      rw [dmRev_top, (p.path f hf).at_zero (𝟙 Y)]
      refine (map_comp_apply A _ _ _).symm.trans ?_
      exact (map_eq_of_hom_eq A (m₂ := 𝟙 _) (by change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y; simp) _).trans
        (map_id_apply A _)
    · apply PartialFaceElem.ext
      funext Z k hk
      have hfk : ((productInterval D).faceSieve (φ.eval e)).arrows (f ≫ k).unop :=
        faceSieve_pullback_mem φ (homRestrict e f) k hk
      have hχfk : ((productInterval D).faceSieve χ).arrows (f ≫ k).unop :=
        ((productInterval D).faceSieve χ).downward_closed hf k.unop
      have hχ1 : ((productInterval D).faceSieve
          ((productInterval D).facePresheaf.map (f ≫ k) χ)).arrows (𝟙 Z).unop := by
        change ((productInterval D).faceSieve χ).arrows (𝟙 Z.unop ≫ (f ≫ k).unop)
        rw [Category.id_comp]; exact hχfk
      have hpf := hw.preimage_face
        (toSubstA φ A (faceSieve_restrict_eq_top φ e (f ≫ k) hfk) (A.map (homRestrict e (f ≫ k)) a))
        ((productInterval D).facePresheaf.map (f ≫ k) χ)
        (ugPartPoint φ T A w e χ g (f ≫ k) hfk)
        (ugPartPath φ T A w e a χ g p (f ≫ k) hfk) (𝟙 Z) hχ1
      change T.map (faceTrueHom φ (homRestrictShift (homRestrict e f) k) _ _)
          (ugT φ T A w hw e a χ g p (f ≫ k) hfk) = (g.val f hf).part.val k hk
      let mPart : faceTrueEl φ (elemRestrict (elemRestrict e (f ≫ k)) (𝟙 Z))
          (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) (𝟙 Z)
            (by rw [faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial)) ⟶
          faceTrueEl φ (elemRestrict (elemRestrict e f) k)
            (faceSieve_restrict_eq_top φ (elemRestrict e f) k hk) :=
        faceTrueHom φ (elHom (𝟙 Z) (by
          change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)) = Γ.map k (Γ.map f e.val)
          rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
          elemRestrict (elemRestrict e (f ≫ k)) (𝟙 Z) ⟶ elemRestrict (elemRestrict e f) k)
          _ (faceSieve_restrict_eq_top φ (elemRestrict e f) k hk)
      have hgn : T.map mPart ((g.val (f ≫ k) hχfk).part.val (𝟙 Z)
            (by rw [faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial)) =
          T.map mPart
            (T.map (faceTrueHom φ (homRestrictShift (homRestrictComp e f k) (𝟙 Z))
                (faceSieve_restrict_eq_top φ (elemRestrict e f) (k ≫ 𝟙 Z)
                  (by rw [Category.comp_id]; exact hk))
                (faceSieve_restrict_eq_top φ (elemRestrict e (f ≫ k)) (𝟙 Z)
                  (by rw [faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial)))
              ((g.val f hf).part.val (k ≫ 𝟙 Z)
                (by rw [Category.comp_id]; exact hk))) := by
        have hgn0 := congrArg (fun x : GluePrimeElem φ T A w (elemRestrict e (f ≫ k)) ↦
          x.part.val (𝟙 Z) (by rw [faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial))
          (g.natural f k hf)
        exact congrArg (T.map mPart) hgn0.symm
      have hm1 : T.map (faceTrueHom φ (homRestrictShift (homRestrict e f) k) _ _)
          (ugT φ T A w hw e a χ g p (f ≫ k) hfk) =
          T.map (faceTrueHom φ (elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)) = Γ.map k (Γ.map f e.val)
            rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
            (projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj
              (elemRestrict (faceTrueEl φ (elemRestrict e (f ≫ k))
                (faceSieve_restrict_eq_top φ e (f ≫ k) hfk)) (𝟙 Z)) ⟶
              elemRestrict (elemRestrict e f) k)
            (faceProj_isTop φ _) (faceSieve_restrict_eq_top φ (elemRestrict e f) k hk))
          (T.map (homRestrict (faceTrueEl φ (elemRestrict e (f ≫ k))
            (faceSieve_restrict_eq_top φ e (f ≫ k) hfk)) (𝟙 Z))
            (ugT φ T A w hw e a χ g p (f ≫ k) hfk)) := by
        refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
        exact map_eq_of_hom_eq T (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp) _
      refine hm1.trans ((congrArg (T.map _) hpf).trans ?_)
      dsimp only [ugPartPoint]
      refine (map_comp_apply T _ _ _).symm.trans ?_
      have he : ∀ (q₁ q₂ : e.obj ⟶ Z) (hq : q₁ = q₂)
          (h₁ : ((productInterval D).faceSieve χ).arrows q₁.unop)
          (h₂ : ((productInterval D).faceSieve χ).arrows q₂.unop)
          (hm₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e q₁))).arrows (𝟙 Z).unop)
          (hm₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e q₂))).arrows (𝟙 Z).unop)
          (m₁ : faceTrueEl φ (elemRestrict (elemRestrict e q₁) (𝟙 Z))
            (faceSieve_restrict_eq_top φ (elemRestrict e q₁) (𝟙 Z) hm₁) ⟶
            faceTrueEl φ (elemRestrict (elemRestrict e f) k)
              (faceSieve_restrict_eq_top φ (elemRestrict e f) k hk))
          (m₂ : faceTrueEl φ (elemRestrict (elemRestrict e q₂) (𝟙 Z))
            (faceSieve_restrict_eq_top φ (elemRestrict e q₂) (𝟙 Z) hm₂) ⟶
            faceTrueEl φ (elemRestrict (elemRestrict e f) k)
              (faceSieve_restrict_eq_top φ (elemRestrict e f) k hk))
          (hm : m₁.hom = m₂.hom),
          T.map m₁ ((g.val q₁ h₁).part.val (𝟙 Z) hm₁) =
            T.map m₂ ((g.val q₂ h₂).part.val (𝟙 Z) hm₂) := by
        rintro q₁ _ rfl _ _ _ _ m₁ m₂ hm; exact map_eq_of_hom_eq T hm _
      have hm₁' : ((productInterval D).faceSieve
          (φ.eval (elemRestrict e ((f ≫ k) ≫ 𝟙 Z)))).arrows (𝟙 Z).unop := by
        rw [faceSieve_restrict_eq_top φ e ((f ≫ k) ≫ 𝟙 Z)
          (((productInterval D).faceSieve (φ.eval e)).downward_closed hfk (𝟙 Z).unop)]; trivial
      have hm₂' : ((productInterval D).faceSieve (φ.eval (elemRestrict e (f ≫ k)))).arrows
          (𝟙 Z).unop := by
        rw [faceSieve_restrict_eq_top φ e (f ≫ k) hfk]; trivial
      refine (he ((f ≫ k) ≫ 𝟙 Z) (f ≫ k) (Category.comp_id _) hχ1 hχfk hm₁' hm₂'
          _ mPart ?_).trans ?_
      · change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp
      rw [hgn]
      refine (map_comp_apply T _ _ _).symm.trans ?_
      have he2 : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
          (hm₁ : ((productInterval D).faceSieve (φ.eval (elemRestrict e f))).arrows q₁.unop)
          (hm₂ : ((productInterval D).faceSieve (φ.eval (elemRestrict e f))).arrows q₂.unop)
          (m₁ : faceTrueEl φ (elemRestrict (elemRestrict e f) q₁)
            (faceSieve_restrict_eq_top φ (elemRestrict e f) q₁ hm₁) ⟶
            faceTrueEl φ (elemRestrict (elemRestrict e f) q₂)
              (faceSieve_restrict_eq_top φ (elemRestrict e f) q₂ hm₂)) (hm : m₁.hom = 𝟙 Z),
          T.map m₁ ((g.val f hf).part.val q₁ hm₁) = (g.val f hf).part.val q₂ hm₂ := by
        rintro q₁ _ rfl _ _ m₁ hm
        have : m₁ = 𝟙 _ := Functor.Elements.Hom.ext hm
        rw [this, map_id_apply]
      exact he2 (k ≫ 𝟙 Z) k (Category.comp_id k) _ hk _ (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
  path_face {e} a χ g p {Y} f hf {Z} k r := by
    have hfk : ((productInterval D).faceSieve χ).arrows (f ≫ k).unop :=
      ((productInterval D).faceSieve χ).downward_closed hf k.unop
    have hface := fillVal_face (productInterval_isDisjunctive D) cA
      (constCtxPath (productInterval D) e) (faceSup D χ (φ.eval e))
      (ugLine φ T A w hw e a χ g p) (A.map (homRestrict e (𝟙 e.obj)) a)
      (ugBase_face φ T A w hw e a χ g p) (f ≫ k) (dmRev r)
      ((faceSup_arrows D χ (φ.eval e) (f ≫ k).unop).mpr (Or.inl hfk))
    dsimp only
    rw [ugFill, hface]
    dsimp only [ugLine]
    simp only [hfk, ↓reduceDIte, dmRev_dmRev]
    have hnat := p.natural f k hf (𝟙 Z) r
    rw [← hnat]
    have hpn := (p.path f hf).natural k (𝟙 Z) r
    have he : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
        (s₁ s₂ : (productInterval D).carrier.obj Z) (hs : s₁ = s₂)
        (m₁ : elemRestrict (elemRestrict e f) q₁ ⟶ elemRestrict (elemRestrict e f) k)
        (m₂ : elemRestrict (elemRestrict e f) q₂ ⟶ elemRestrict (elemRestrict e f) k)
        (hm : m₁.hom = m₂.hom),
        A.map m₁ ((p.path f hf).atI q₁ s₁) = A.map m₂ ((p.path f hf).atI q₂ s₂) := by
      rintro q₁ _ rfl s₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq A hm _
    refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)
    refine (he (k ≫ 𝟙 Z) k (Category.comp_id k) r r rfl _ (𝟙 _) ?_).trans (map_id_apply A _)
    simp only [Functor.Elements.comp_hom]
    change 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp
  preimage_natural {e₁ e₂} h a χ g p := by
    apply GluePrimeElem.ext
    · change A.map h (A.map (elHom (𝟙 e₁.obj) (by
            change Γ.map (𝟙 e₁.obj) (Γ.map (𝟙 e₁.obj) e₁.val) = e₁.val
            rw [map_id_apply, map_id_apply]) : elemRestrict e₁ (𝟙 e₁.obj) ⟶ e₁)
          (ugFill φ T A w cA hw e₁ a χ g p (𝟙 e₁.obj) ⊤)) =
        A.map (elHom (𝟙 e₂.obj) (by
            change Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₂.obj) e₂.val) = e₂.val
            rw [map_id_apply, map_id_apply]) : elemRestrict e₂ (𝟙 e₂.obj) ⟶ e₂)
          (ugFill φ T A w cA hw e₂ (A.map h a) ((productInterval D).facePresheaf.map h.hom χ)
            (g.restrict h) (p.restrict h) (𝟙 e₂.obj) ⊤)
      have hnat := fillVal_natural (productInterval_isDisjunctive D) cA
        (constCtxPath (productInterval D) e₁) (faceSup D χ (φ.eval e₁))
        (ugLine φ T A w hw e₁ a χ g p) (A.map (homRestrict e₁ (𝟙 e₁.obj)) a)
        (ugBase_face φ T A w hw e₁ a χ g p) (𝟙 e₁.obj) h.hom ⊤
      have hres := ugFill_restrict φ T A w cA hw h a χ g p (𝟙 e₂.obj) ⊤
      have he : ∀ (q₁ q₂ : e₁.obj ⟶ e₂.obj) (hq : q₁ = q₂)
          (r₁ r₂ : (productInterval D).carrier.obj e₂.obj) (hr : r₁ = r₂)
          (m₁ : elemRestrict e₁ q₁ ⟶ e₂) (m₂ : elemRestrict e₁ q₂ ⟶ e₂) (hm : m₁.hom = m₂.hom),
          A.map m₁ (ugFill φ T A w cA hw e₁ a χ g p q₁ r₁) =
            A.map m₂ (ugFill φ T A w cA hw e₁ a χ g p q₂ r₂) := by
        rintro q₁ _ rfl r₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq A hm _
      rw [← hres]
      refine (map_comp_apply A _ _ _).symm.trans ?_
      refine (?_ : _ = A.map (elHom (𝟙 e₂.obj) (by
          change Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₁.obj ≫ h.hom) e₁.val) = e₂.val
          rw [map_id_apply, Category.id_comp, h.map_val]) :
          elemRestrict e₁ (𝟙 e₁.obj ≫ h.hom) ⟶ e₂)
        (ugFill φ T A w cA hw e₁ a χ g p (𝟙 e₁.obj ≫ h.hom)
          ((productInterval D).carrier.map h.hom ⊤))).trans ?_
      · dsimp only [ugFill]
        rw [← hnat]
        refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change 𝟙 e₁.obj ≫ h.hom = h.hom ≫ 𝟙 e₂.obj; simp) _
      · refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        refine he (𝟙 e₁.obj ≫ h.hom) (h.hom ≫ 𝟙 e₂.obj) (by simp)
          ((productInterval D).carrier.map h.hom ⊤) ⊤ ((productInterval D).map_top h.hom) _ _ ?_
        change 𝟙 e₂.obj = 𝟙 e₂.obj ≫ 𝟙 e₂.obj; simp
    · apply PartialFaceElem.ext
      funext Y f hf
      exact (ugPart_restrict_eq φ T A w hw h a χ g p f hf).1
  path_natural {e₁ e₂} h a χ g p {Z} k r :=
    ugFill_restrict φ T A w cA hw h a χ g p k (dmRev r)

/-- `unglueMap φ T A w : glueTy φ T A w ⟶ A` is a cubical equivalence whenever `w` is an
equivalence and `A` is fibrant (Cohen et al. 2016, §7.2 Lemma 19). -/
noncomputable def unglueMap_isEquiv :
    IsEquivMap (productInterval D) (unglueMap φ T A w) :=
  isEquivMap_comp_iso_left (glueTyIsoGluePrime φ T A w) (ungluePrimeMap_isEquiv φ T A w cA hw)

end UnglueHelpers

/-- **Univalence of `𝒰^ω_f` (Partial Equivalence Extension, Cohen et al. 2016, §7.2 Theorem 21;
Birkedal et al. `arXiv:1606.05223`, Section 3.2, line 943)**: every partial fibrant type `T` over
`[φ]` equipped with a partial equivalence `w : T ⟶ B` extends to a total small fibrant type `E`
over `Γ` and a total equivalence `e : E ⟶ B` agreeing strictly with `(T, w)` on `[φ]`. -/
theorem fibUniverse_univalent {Γ : PshCtx.{u, v, w} (Cube × D)}
    (B : FibTy.{u, v, w, max u v w₁} (productInterval D) Γ)
    (φ : PshTm Γ (faceTy (productInterval D) Γ))
    (T : FibTy.{u, v, w, max u v w₁} (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
    (w : T.ty ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) B.ty)
    (hw : IsEquivMap (productInterval D) w) :
    ∃ (E : FibTy.{u, v, w, max u v w₁} (productInterval D) Γ) (e : E.ty ⟶ B.ty)
      (_ : Nonempty (IsEquivMap (productInterval D) e))
      (hE : substFibTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) E = T),
      ∀ (x : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements)
        (t : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) E.ty).obj x),
        e.app ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj x) t =
          w.app x (cast (congrArg (fun F : FibTy _ _ ↦ F.ty.obj x) hE) t) := by
  have hE : substFibTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ))
      ⟨glueTy φ T.ty B.ty w, glueCompStruct φ T.ty B.ty w T.comp B.comp hw⟩ = T := by
    apply FibTy.ext
    · exact substTy_glueTy_eq φ T.ty B.ty w
    · exact substCompStruct_glueCompStruct_eq φ T.ty B.ty w T.comp B.comp hw
  exact ⟨⟨glueTy φ T.ty B.ty w, glueCompStruct φ T.ty B.ty w T.comp B.comp hw⟩,
    unglueMap φ T.ty B.ty w, ⟨unglueMap_isEquiv φ T.ty B.ty w B.comp hw⟩, hE,
    fun x t ↦ unglueMap_on_face φ T.ty B.ty w x t⟩

end UnglueEquiv

end Papers.arxiv_1606_05223
