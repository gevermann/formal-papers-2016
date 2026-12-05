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

public import Papers.arxiv_1606_05223.PresheafModelSigma

/-!
# Strict Presheaf `Π` Type Former via `FamUnivCtx`

This module constructs strictly substitution-stable fibrant codes and term operations for
dependent products `Π` at any universe level `w₁` over `CubeOmega := Cube × ℕ` by pulling back
from the universal presheaf context `FamUnivCtx` defined in `PresheafModelSigma`.

## Main definitions

- `univPiCode`, `piCode`: fibrant `Π`-type codes with strict `piCode_subst`.
- `lamLev`, `appLev`: `λ`-abstraction and application satisfying `β`, `η`, and substitution laws.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe w w₁

section PiFormer

/-- Local De Morgan algebra instance on the `Cube × ω` interval for `Π`-types. -/
local instance instDeMorganOmegaPi (X : CubeOmegaᵒᵖ) :
    DeMorganAlgebra (omegaInterval.carrier.obj X) :=
  omegaInterval.algebra X

/-- Universal `Π`-type code over `FamUnivCtx`. -/
noncomputable def univPiCode :
    PshTm FamUnivCtx.{w₁} (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval FamUnivCtx.{w₁}) :=
  codeFibTy ⟨piTy univA.{w₁} univB.{w₁},
    piCompStruct omegaInterval_isDisjunctive (compFib univACode.{w₁}) (compFib univBCode.{w₁})⟩

/-- Fibrant `Π`-type code at level `w₁`. -/
noncomputable def piCode {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))) :
    PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ) :=
  downUnivTm (substTm (classifyFam A B) univPiCode.{w₁})

theorem piCode_subst {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))) :
    substTm σ (piCode A B) =
      piCode (substTm σ A) (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B) := by
  dsimp only [piCode]
  rw [← downUnivTm_substTm, ← substTm_comp, classifyFam_subst]

theorem elFib_piCode {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))) :
    elFib (piCode A B) =
      liftElem.{w₁} Γ ⋙ (classifyFam A B).mapElements ⋙ piTy univA.{w₁} univB.{w₁} := by
  dsimp only [piCode, univPiCode]
  rw [elFib_downUnivTm, elFib_substTm, elFib_codeFibTy_eq]

private theorem classifyFam_elemRestrict {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))))
    (e : Γ.Elements) {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y) :
    elemRestrict ((classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj e)) g =
      (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj (elemRestrict e g)) :=
  el_ext_rfl (congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
    ((classifyFam A B).naturality g))) ((liftElem.{w₁} Γ).obj e).val).symm

private theorem univB_extEl_classifyFam_eq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))))
    (e : Γ.Elements) {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y)
    (a : univA.{w₁}.obj
      (elemRestrict ((classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj e)) g)) :
    univB.{w₁}.obj (extEl Y (FamUnivCtx.{w₁}.map g
        ((classifyFam A B).app e.obj ((liftElem.{w₁} Γ).obj e).val)) a) =
      (elFib B).obj (extEl Y (Γ.map g e.val)
        (cast (congrArg univA.{w₁}.obj (classifyFam_elemRestrict A B e g)) a)) := by
  have hnat := (congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
    ((classifyFam A B).naturality g))) ((liftElem.{w₁} Γ).obj e).val).symm
  have h1 : extEl Y (FamUnivCtx.{w₁}.map g
        ((classifyFam A B).app e.obj ((liftElem.{w₁} Γ).obj e).val)) a =
      extEl Y ((classifyFam A B).app Y ((liftElem.{w₁} Γ).obj (elemRestrict e g)).val)
        (cast (congrArg univA.{w₁}.obj (classifyFam_elemRestrict A B e g)) a) := by
    refine el_ext_rfl (Sigma.ext hnat ?_)
    have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq x (cast h x) := by
      rintro _ _ rfl _; rfl
    exact hc _ a
  exact (congrArg univB.{w₁}.obj h1).trans (univB_at_classifyFam_obj A B Y (Γ.map g e.val) _)

private theorem eval_ty_eq_of_mk_eq {C : PshCtx.{0, 0, w} CubeOmega}
    (T : PshTm C (fibUniverseTy.{0, 0, w₁, w} omegaInterval C))
    {X : CubeOmegaᵒᵖ} {p₁ p₂ : C.obj X}
    (h : (elMk X p₁ : C.Elements) = elMk X p₂) :
    (T.eval (elMk X p₁)).ty = (T.eval (elMk X p₂)).ty := by
  have hp : p₁ = p₂ := by cases h; rfl
  cases hp; rfl

private theorem univB_extEl_ty_eq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))))
    (e : Γ.Elements) {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y)
    (a : univA.{w₁}.obj
      (elemRestrict ((classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj e)) g))
    (a' : (elFib A).obj (elemRestrict e g)) (ha' : HEq a a') :
    (univBCode.{w₁}.eval (extEl Y (FamUnivCtx.{w₁}.map g
        ((classifyFam A B).app e.obj ((liftElem.{w₁} Γ).obj e).val)) a)).ty =
      (B.eval (extEl Y (Γ.map g e.val) a')).ty := by
  have hnat := (congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
    ((classifyFam A B).naturality g))) ((liftElem.{w₁} Γ).obj e).val).symm
  have h1 : (extEl Y (FamUnivCtx.{w₁}.map g
        ((classifyFam A B).app e.obj ((liftElem.{w₁} Γ).obj e).val)) a :
        (extCtx FamUnivCtx.{w₁} univA.{w₁}).Elements) =
      extEl Y ((classifyFam A B).app Y ((liftElem.{w₁} Γ).obj (elemRestrict e g)).val) a' :=
    el_ext_rfl (Sigma.ext hnat ha')
  exact (eval_ty_eq_of_mk_eq univBCode.{w₁} h1).trans
    (eval_ty_eq_of_mk_eq B (extYonedaElem_id_eq A (elemRestrict e g) a'))

private theorem univB_map_heq_elFib_map {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))))
    {X₁ X₂ : CubeOmegaᵒᵖ}
    {p₁ : (extCtx FamUnivCtx.{w₁} univA.{w₁}).obj X₁}
    {p₂ : (extCtx FamUnivCtx.{w₁} univA.{w₁}).obj X₂}
    (mU : (elMk X₁ p₁ : (extCtx FamUnivCtx.{w₁} univA.{w₁}).Elements) ⟶ elMk X₂ p₂)
    {q₁ : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).obj X₁}
    {q₂ : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).obj X₂}
    (mB : (elMk X₁ q₁ : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements) ⟶ elMk X₂ q₂)
    (hm : mU.hom = mB.hom)
    (h1 : (univBCode.{w₁}.eval (elMk X₁ p₁)).ty = (B.eval (elMk X₁ q₁)).ty)
    (h2 : (univBCode.{w₁}.eval (elMk X₂ p₂)).ty = (B.eval (elMk X₂ q₂)).ty)
    {x₁ : univB.{w₁}.obj (elMk X₁ p₁)} {x₂ : (elFib B).obj (elMk X₁ q₁)} (hx : HEq x₁ x₂) :
    HEq (univB.{w₁}.map mU x₁) ((elFib B).map mB x₂) := by
  have hF : ∀ {k₁ k₂ : X₁ ⟶ X₂} (hk : k₁ = k₂)
      {F₁ F₂ : PshTy.{0, 0, 0, w₁} (yoneda.obj X₁.unop)} (hF : F₁ = F₂)
      {G₁ G₂ : PshTy.{0, 0, 0, w₁} (yoneda.obj X₂.unop)} (hG : G₁ = G₂)
      (hn1 : substTy (yoneda.map k₁.unop) F₁ = G₁)
      (hn2 : substTy (yoneda.map k₂.unop) F₂ = G₂)
      (y₁ : F₁.obj (elMk X₁ (𝟙 X₁.unop))) (y₂ : F₂.obj (elMk X₁ (𝟙 X₁.unop)))
      (hy : HEq y₁ y₂),
      HEq (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj X₂.unop) ↦
            F.obj (elMk X₂ (𝟙 X₂.unop))) hn1)
          (F₁.map (elHom k₁ (by
            change k₁.unop ≫ 𝟙 X₁.unop = 𝟙 X₂.unop ≫ k₁.unop; simp)) y₁))
        (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj X₂.unop) ↦
            F.obj (elMk X₂ (𝟙 X₂.unop))) hn2)
          (F₂.map (elHom k₂ (by
            change k₂.unop ≫ 𝟙 X₁.unop = 𝟙 X₂.unop ≫ k₂.unop; simp)) y₂)) := by
    rintro _ _ rfl _ _ rfl _ _ rfl _ _ _ _ rfl; rfl
  exact hF hm h1 h2 (congrArg FibTy.ty (univBCode.{w₁}.naturality mU))
    (congrArg FibTy.ty (B.naturality mB)) x₁ x₂ hx

/-- Raw uncasted lambda abstraction in `piTy` over `classifyFam`. -/
private noncomputable def lamRaw {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib B)) :
    PshTm Γ (liftElem.{w₁} Γ ⋙ (classifyFam A B).mapElements ⋙ piTy univA.{w₁} univB.{w₁}) where
  eval e :=
    { app := fun {Y} g a ↦
        cast (univB_extEl_classifyFam_eq A B e g a).symm
          (t.eval (extEl Y (Γ.map g e.val)
            (cast (congrArg univA.{w₁}.obj (classifyFam_elemRestrict A B e g)) a)))
      natural := fun {Y Z} g k a ↦ by
        let ef := (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj e)
        let g' : e.obj ⟶ Y := g
        have hE1 := classifyFam_elemRestrict A B e g'
        have hE2 := classifyFam_elemRestrict A B e (g' ≫ k)
        let a1 : (elFib A).obj (elemRestrict e g') := cast (congrArg univA.{w₁}.obj hE1) a
        let a2 : (elFib A).obj (elemRestrict e (g' ≫ k)) :=
          cast (congrArg univA.{w₁}.obj hE2) (univA.{w₁}.map (homRestrictComp ef g' k) a)
        have ha2 : a2 = (elFib A).map (homRestrictComp e g' k) a1 := by
          have hstep : ∀ {p₁ p₂ q₁ q₂ : FamUnivCtx.{w₁}.Elements}
              (hp : p₁ = p₂) (hq : q₁ = q₂) (m₁ : p₁ ⟶ q₁) (m₂ : p₂ ⟶ q₂)
              (hm : HEq m₁.hom m₂.hom) (x : univA.{w₁}.obj p₁),
              cast (congrArg univA.{w₁}.obj hq) (univA.{w₁}.map m₁ x) =
                univA.{w₁}.map m₂ (cast (congrArg univA.{w₁}.obj hp) x) := by
            rintro _ _ _ _ rfl rfl m₁ m₂ hm x
            exact map_eq_of_hom_eq univA.{w₁} (eq_of_heq hm) x
          exact hstep hE1 hE2 (homRestrictComp ef g' k)
            ((classifyFam A B).mapElements.map ((liftElem.{w₁} Γ).map (homRestrictComp e g' k)))
            (heq_of_eq rfl) a
        have htnat := t.naturality (extHomRestrictComp e g' k a1)
        have hc : ∀ {α β : Type w₁} (h : α = β) (x : β), HEq (cast h.symm x) x := by
          rintro _ _ rfl _; rfl
        have hc' : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq x (cast h x) := by
          rintro _ _ rfl _; rfl
        have ht_eq : HEq (t.eval (extEl Z (Γ.map (g' ≫ k) e.val)
              ((elFib A).map (homRestrictComp e g' k) a1)))
            (t.eval (extEl Z (Γ.map (g' ≫ k) e.val) a2)) := by
          have haux : ∀ (x y : (elFib A).obj (elemRestrict e (g' ≫ k))), x = y →
              HEq (t.eval (extEl Z (Γ.map (g' ≫ k) e.val) x))
                (t.eval (extEl Z (Γ.map (g' ≫ k) e.val) y)) := by
            rintro _ _ rfl; rfl
          exact haux _ _ ha2.symm
        have hBstep := univB_map_heq_elFib_map B
          (extHomRestrictComp ef g' k a) (extHomRestrictComp e g' k a1) rfl
          (univB_extEl_ty_eq A B e g' a a1 (hc' (congrArg univA.{w₁}.obj hE1) a))
          (univB_extEl_ty_eq A B e (g' ≫ k) (univA.{w₁}.map (homRestrictComp ef g' k) a)
            ((elFib A).map (homRestrictComp e g' k) a1)
            ((hc' (congrArg univA.{w₁}.obj hE2) _).trans (heq_of_eq ha2)))
          (hc (univB_extEl_classifyFam_eq A B e g' a) (t.eval (extEl Y (Γ.map g' e.val) a1)))
        exact eq_of_heq (hBstep.trans ((heq_of_eq htnat).trans
          (ht_eq.trans (hc (univB_extEl_classifyFam_eq A B e (g' ≫ k) _) _).symm))) }
  naturality {e₁ e₂} h := by
    apply PiElem.ext; funext Y g a
    let g' : e₂.obj ⟶ Y := g
    let fh := (classifyFam A B).mapElements.map ((liftElem.{w₁} Γ).map h)
    have hE1 := classifyFam_elemRestrict A B e₁ (h.hom ≫ g')
    have hE2 := classifyFam_elemRestrict A B e₂ g'
    let a2 : (elFib A).obj (elemRestrict e₂ g') := cast (congrArg univA.{w₁}.obj hE2) a
    let a1 : (elFib A).obj (elemRestrict e₁ (h.hom ≫ g')) :=
      cast (congrArg univA.{w₁}.obj hE1) (univA.{w₁}.map (homRestrictShiftInv fh g') a)
    have ha1 : a1 = (elFib A).map (homRestrictShiftInv h g') a2 := by
      have hstep : ∀ {p₁ p₂ q₁ q₂ : FamUnivCtx.{w₁}.Elements}
          (hp : p₁ = p₂) (hq : q₁ = q₂) (m₁ : p₁ ⟶ q₁) (m₂ : p₂ ⟶ q₂)
          (hm : HEq m₁.hom m₂.hom) (x : univA.{w₁}.obj p₁),
          cast (congrArg univA.{w₁}.obj hq) (univA.{w₁}.map m₁ x) =
            univA.{w₁}.map m₂ (cast (congrArg univA.{w₁}.obj hp) x) := by
        rintro _ _ _ _ rfl rfl m₁ m₂ hm x
        exact map_eq_of_hom_eq univA.{w₁} (eq_of_heq hm) x
      exact hstep hE2 hE1 (homRestrictShiftInv fh g')
        ((classifyFam A B).mapElements.map ((liftElem.{w₁} Γ).map (homRestrictShiftInv h g')))
        (heq_of_eq rfl) a
    have htnat := t.naturality (extHomRestrictShift h g' a2)
    have hc : ∀ {α β : Type w₁} (h' : α = β) (x : β), HEq (cast h'.symm x) x := by
      rintro _ _ rfl _; rfl
    have hc' : ∀ {α β : Type w₁} (h' : α = β) (x : α), HEq x (cast h' x) := by
      rintro _ _ rfl _; rfl
    have ht_eq : HEq (t.eval (extEl Y (Γ.map (h.hom ≫ g') e₁.val) a1))
        (t.eval (extEl Y (Γ.map (h.hom ≫ g') e₁.val)
          ((elFib A).map (homRestrictShiftInv h g') a2))) := by
      have haux : ∀ (x y : (elFib A).obj (elemRestrict e₁ (h.hom ≫ g'))), x = y →
          HEq (t.eval (extEl Y (Γ.map (h.hom ≫ g') e₁.val) x))
            (t.eval (extEl Y (Γ.map (h.hom ≫ g') e₁.val) y)) := by
        rintro _ _ rfl; rfl
      exact haux _ _ ha1
    have hBstep := univB_map_heq_elFib_map B
      (extHomRestrictShift fh g' a) (extHomRestrictShift h g' a2) rfl
      (univB_extEl_ty_eq A B e₁ (h.hom ≫ g')
        (univA.{w₁}.map (homRestrictShiftInv fh g') a)
        ((elFib A).map (homRestrictShiftInv h g') a2)
        ((hc' (congrArg univA.{w₁}.obj hE1) _).trans (heq_of_eq ha1)))
      (univB_extEl_ty_eq A B e₂ g' a a2 (hc' (congrArg univA.{w₁}.obj hE2) a))
      ((hc (univB_extEl_classifyFam_eq A B e₁ (h.hom ≫ g') _) _).trans ht_eq)
    exact eq_of_heq (hBstep.trans ((heq_of_eq htnat).trans
      (hc (univB_extEl_classifyFam_eq A B e₂ g' a) _).symm))

/-- Lambda abstraction `lam t : Tm Γ (piCode A B)` directly from `t : Tm (ext Γ A) B`. -/
noncomputable def lamLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib B)) :
    PshTm Γ (elFib (piCode A B)) :=
  cast (congrArg (PshTm Γ) (elFib_piCode A B).symm) (lamRaw t)

private theorem lamLev_eval_heq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib B)) (e : Γ.Elements) :
    HEq ((lamLev t).eval e) ((lamRaw t).eval e) := by
  have h1 : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
      HEq ((cast (congrArg (PshTm Γ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
  exact h1 (elFib_piCode A B).symm (lamRaw t)

private theorem piElem_eval_natural {ef₁ ef₂ : FamUnivCtx.{w₁}.Elements}
    (hf : ef₁ ⟶ ef₂)
    (q₁ : PiElem univA.{w₁} univB.{w₁} ef₁) (q₂ : PiElem univA.{w₁} univB.{w₁} ef₂)
    (hq : (piTy univA.{w₁} univB.{w₁}).map hf q₁ = q₂)
    (x₁ : univA.{w₁}.obj ef₁) (x₂ : univA.{w₁}.obj ef₂) (hx : univA.{w₁}.map hf x₁ = x₂)
    (mSub : extEl ef₁.obj ef₁.val x₁ ⟶ extEl ef₂.obj ef₂.val x₂) (hmSub : mSub.hom = hf.hom) :
    univB.{w₁}.map mSub (univB.{w₁}.map (extHomId ef₁ x₁)
        (q₁.app (𝟙 ef₁.obj) (univA.{w₁}.map (homRestrict ef₁ (𝟙 ef₁.obj)) x₁))) =
      univB.{w₁}.map (extHomId ef₂ x₂)
        (q₂.app (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) x₂)) := by
  have hfnat : univB.{w₁}.map (extHomRestrictShift hf (𝟙 ef₂.obj)
        (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) x₂))
      (q₁.app (hf.hom ≫ 𝟙 ef₂.obj) (univA.{w₁}.map (homRestrictShiftInv hf (𝟙 ef₂.obj))
        (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) x₂))) =
      q₂.app (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) x₂) :=
    congrArg (fun p : PiElem univA.{w₁} univB.{w₁} ef₂ ↦
      p.app (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) x₂)) hq
  have hnatp := q₁.natural (𝟙 ef₁.obj) hf.hom (univA.{w₁}.map (homRestrict ef₁ (𝟙 ef₁.obj)) x₁)
  have hE : elemRestrict ef₁ (hf.hom ≫ 𝟙 ef₂.obj) = elemRestrict ef₁ (𝟙 ef₁.obj ≫ hf.hom) :=
    el_ext_rfl (by simp)
  have harg :
      univA.{w₁}.map (homRestrictComp ef₁ (𝟙 ef₁.obj) hf.hom)
        (univA.{w₁}.map (homRestrict ef₁ (𝟙 ef₁.obj)) x₁) =
      univA.{w₁}.map (eqToHom hE)
        (univA.{w₁}.map (homRestrictShiftInv hf (𝟙 ef₂.obj))
          (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) x₂)) := by
    rw [← hx, ← map_comp_apply univA.{w₁}, ← map_comp_apply univA.{w₁},
      ← map_comp_apply univA.{w₁}, ← map_comp_apply univA.{w₁}]
    exact map_eq_of_hom_eq univA.{w₁}
      (by simp [homRestrict_hom, homRestrictComp_hom, homRestrictShiftInv_hom]) _
  let hE' :
      extEl ef₂.obj (FamUnivCtx.{w₁}.map (𝟙 ef₁.obj ≫ hf.hom) ef₁.val)
        (univA.{w₁}.map (homRestrictComp ef₁ (𝟙 ef₁.obj) hf.hom)
          (univA.{w₁}.map (homRestrict ef₁ (𝟙 ef₁.obj)) x₁)) ⟶
        extEl ef₂.obj ef₂.val x₂ :=
    elHom (𝟙 ef₂.obj) (by
      have h1 : FamUnivCtx.{w₁}.map (𝟙 ef₂.obj)
          (FamUnivCtx.{w₁}.map (𝟙 ef₁.obj ≫ hf.hom) ef₁.val) = ef₂.val := by
        rw [map_id_apply, Category.id_comp]; exact hf.map_val
      refine Sigma.ext h1 ?_
      have heq : elMk ef₂.obj (FamUnivCtx.{w₁}.map (𝟙 ef₂.obj)
          (FamUnivCtx.{w₁}.map (𝟙 ef₁.obj ≫ hf.hom) ef₁.val)) = ef₂ := el_ext_rfl h1
      refine heq_of_map_eqToHom univA.{w₁} heq ?_
      let m0 : elemRestrict ef₁ (𝟙 ef₁.obj ≫ hf.hom) ⟶
          elMk ef₂.obj (FamUnivCtx.{w₁}.map (𝟙 ef₂.obj)
            (FamUnivCtx.{w₁}.map (𝟙 ef₁.obj ≫ hf.hom) ef₁.val)) := elHom (𝟙 ef₂.obj) rfl
      exact (map_comp_apply univA.{w₁} m0 (eqToHom heq) _).symm.trans
        ((map_comp_apply univA.{w₁} (homRestrictComp ef₁ (𝟙 ef₁.obj) hf.hom)
          (m0 ≫ eqToHom heq) _).symm.trans
        ((map_comp_apply univA.{w₁} (homRestrict ef₁ (𝟙 ef₁.obj))
          (homRestrictComp ef₁ (𝟙 ef₁.obj) hf.hom ≫ m0 ≫ eqToHom heq) x₁).symm.trans
        ((map_eq_of_hom_eq univA.{w₁}
          (by simp [homRestrict_hom, homRestrictComp_hom, m0, el_eqToHom_hom heq]) x₁).trans hx))))
  rw [← hfnat]
  have hlhs :
      univB.{w₁}.map mSub (univB.{w₁}.map (extHomId ef₁ x₁)
        (q₁.app (𝟙 ef₁.obj) (univA.{w₁}.map (homRestrict ef₁ (𝟙 ef₁.obj)) x₁))) =
      univB.{w₁}.map hE' (q₁.app (𝟙 ef₁.obj ≫ hf.hom)
        (univA.{w₁}.map (homRestrictComp ef₁ (𝟙 ef₁.obj) hf.hom)
          (univA.{w₁}.map (homRestrict ef₁ (𝟙 ef₁.obj)) x₁))) := by
    rw [← hnatp, ← map_comp_apply univB.{w₁}, ← map_comp_apply univB.{w₁}]
    exact map_eq_of_hom_eq univB.{w₁} (by
      change (extHomId ef₁ x₁).hom ≫ mSub.hom =
        (extHomRestrictComp ef₁ (𝟙 ef₁.obj) hf.hom _).hom ≫ hE'.hom
      simp [extHomId_hom, extHomRestrictComp_hom, hmSub, hE']) _
  rw [hlhs, ← map_comp_apply univB.{w₁}]
  have hstep : ∀ (g₁ g₂ : ef₁.obj ⟶ ef₂.obj) (hg : g₁ = g₂)
      (a₁ : univA.{w₁}.obj (elemRestrict ef₁ g₁)) (a₂ : univA.{w₁}.obj (elemRestrict ef₁ g₂))
      (ha' : HEq a₁ a₂)
      (m₁ : extEl ef₂.obj (FamUnivCtx.{w₁}.map g₁ ef₁.val) a₁ ⟶ extEl ef₂.obj ef₂.val x₂)
      (m₂ : extEl ef₂.obj (FamUnivCtx.{w₁}.map g₂ ef₁.val) a₂ ⟶ extEl ef₂.obj ef₂.val x₂)
      (hm : m₁.hom = m₂.hom),
      univB.{w₁}.map m₁ (q₁.app g₁ a₁) = univB.{w₁}.map m₂ (q₁.app g₂ a₂) := by
    rintro _ _ rfl _ _ rfl m₁ m₂ hm
    exact map_eq_of_hom_eq univB.{w₁} hm _
  refine hstep (𝟙 ef₁.obj ≫ hf.hom) (hf.hom ≫ 𝟙 ef₂.obj) (by simp) _ _ ?_ _ _
    (by simp [extHomRestrictShift_hom, extHomId_hom, hE'])
  rw [harg]
  exact (heq_of_map_eqToHom univA.{w₁} hE rfl).symm

private theorem univA_map_eq_elFib_map {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (x : (elFib A).obj e₁) :
    univA.{w₁}.map ((classifyFam A B).mapElements.map ((liftElem.{w₁} Γ).map h)) x =
      (elFib A).map h x := by
  have hF : ∀ {F₁ F₂ : PshTy.{0, 0, 0, w₁} (yoneda.obj e₁.obj.unop)} (hF : F₁ = F₂)
      {G₁ G₂ : PshTy.{0, 0, 0, w₁} (yoneda.obj e₂.obj.unop)} (hG : G₁ = G₂)
      (hn1 : substTy (yoneda.map h.hom.unop) F₁ = G₁)
      (hn2 : substTy (yoneda.map h.hom.unop) F₂ = G₂)
      (y : F₁.obj (elMk e₁.obj (𝟙 e₁.obj.unop))),
      HEq (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj e₂.obj.unop) ↦
            F.obj (elMk e₂.obj (𝟙 e₂.obj.unop))) hn1)
          (F₁.map (elHom h.hom (by
            change h.hom.unop ≫ 𝟙 e₁.obj.unop = 𝟙 e₂.obj.unop ≫ h.hom.unop; simp)) y))
        (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj e₂.obj.unop) ↦
            F.obj (elMk e₂.obj (𝟙 e₂.obj.unop))) hn2)
          (F₂.map (elHom h.hom (by
            change h.hom.unop ≫ 𝟙 e₁.obj.unop = 𝟙 e₂.obj.unop ≫ h.hom.unop; simp))
            (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj e₁.obj.unop) ↦
              F.obj (elMk e₁.obj (𝟙 e₁.obj.unop))) hF) y))) := by
    rintro _ _ rfl _ _ rfl _ _ _; rfl
  exact eq_of_heq (hF rfl rfl
    (congrArg FibTy.ty (univACode.{w₁}.naturality
      ((classifyFam A B).mapElements.map ((liftElem.{w₁} Γ).map h))))
    (congrArg FibTy.ty (A.naturality h)) x)

private theorem substTm_cast_eval_heq {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {u : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {u' : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
    (hu : substTm σ u = u')
    {T : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : elFib u = T)
    {T' : PshTy.{0, 0, max 1 w₁, w₁} Δ} (hT' : elFib u' = T')
    (f : PshTm Γ (elFib u)) (e : Δ.Elements) (e₀ : Γ.Elements)
    (he : σ.mapElements.obj e = e₀) :
    HEq ((cast (congrArg (PshTm Δ) hT')
        (cast (congrArg (fun c ↦ PshTm Δ (elFib c)) hu) (substTm σ f))).eval e)
      ((cast (congrArg (PshTm Γ) hT) f).eval e₀) := by
  subst hu; subst hT; subst hT'; subst he; rfl

private noncomputable def appLevEvalRaw {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (f' : PshTm Γ (liftElem.{w₁} Γ ⋙ (classifyFam A B).mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (a : PshTm Γ (elFib A))
    (X : CubeOmegaᵒᵖ) (ρ : Γ.obj X) : (elFib B).obj (extEl X ρ (a.eval (elMk X ρ))) :=
  let ef := (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj (elMk X ρ))
  let q : PiElem univA.{w₁} univB.{w₁} ef := f'.eval (elMk X ρ)
  cast (univB_at_classifyFam_obj A B X ρ (a.eval (elMk X ρ)))
    (univB.{w₁}.map (extHomId ef (a.eval (elMk X ρ)))
      (q.app (𝟙 ef.obj) (univA.{w₁}.map (homRestrict ef (𝟙 ef.obj)) (a.eval (elMk X ρ)))))

private theorem appLevEvalRaw_natural {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (f' : PshTm Γ (liftElem.{w₁} Γ ⋙ (classifyFam A B).mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (a : PshTm Γ (elFib A))
    {X₁ X₂ : CubeOmegaᵒᵖ} {ρ₁ : Γ.obj X₁} {ρ₂ : Γ.obj X₂}
    (h : (elMk X₁ ρ₁ : Γ.Elements) ⟶ elMk X₂ ρ₂) :
    (elFib B).map ((extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a).mapElements.map h)
        (appLevEvalRaw f' a X₁ ρ₁) =
      appLevEvalRaw f' a X₂ ρ₂ := by
  dsimp only [appLevEvalRaw]
  let ef₁ := (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj (elMk X₁ ρ₁))
  let ef₂ := (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj (elMk X₂ ρ₂))
  let hf : ef₁ ⟶ ef₂ := (classifyFam A B).mapElements.map ((liftElem.{w₁} Γ).map h)
  let q₁ : PiElem univA.{w₁} univB.{w₁} ef₁ := f'.eval (elMk X₁ ρ₁)
  let q₂ : PiElem univA.{w₁} univB.{w₁} ef₂ := f'.eval (elMk X₂ ρ₂)
  have ha_univ : univA.{w₁}.map hf (a.eval (elMk X₁ ρ₁)) = a.eval (elMk X₂ ρ₂) :=
    (univA_map_eq_elFib_map h (a.eval (elMk X₁ ρ₁))).trans (a.naturality h)
  let v₁ : univB.{w₁}.obj (extEl X₁ ((classifyFam A B).app X₁ (ULift.up ρ₁))
      (a.eval (elMk X₁ ρ₁))) :=
    univB.{w₁}.map (extHomId ef₁ (a.eval (elMk X₁ ρ₁)))
      (q₁.app (𝟙 ef₁.obj) (univA.{w₁}.map (homRestrict ef₁ (𝟙 ef₁.obj)) (a.eval (elMk X₁ ρ₁))))
  let v₂ : univB.{w₁}.obj (extEl X₂ ((classifyFam A B).app X₂ (ULift.up ρ₂))
      (a.eval (elMk X₂ ρ₂))) :=
    univB.{w₁}.map (extHomId ef₂ (a.eval (elMk X₂ ρ₂)))
      (q₂.app (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) (a.eval (elMk X₂ ρ₂))))
  let mU : (extEl X₁ ((classifyFam A B).app X₁ (ULift.up ρ₁)) (a.eval (elMk X₁ ρ₁)) :
        (extCtx FamUnivCtx.{w₁} univA.{w₁}).Elements) ⟶
      extEl X₂ ((classifyFam A B).app X₂ (ULift.up ρ₂)) (a.eval (elMk X₂ ρ₂)) :=
    elHom hf.hom (by
      refine Sigma.ext hf.map_val ?_
      have hEf : elMk ef₂.obj (FamUnivCtx.{w₁}.map hf.hom ef₁.val) = ef₂ := el_ext_rfl hf.map_val
      refine heq_of_map_eqToHom univA.{w₁} hEf ?_
      let m0 : ef₁ ⟶ elMk ef₂.obj (FamUnivCtx.{w₁}.map hf.hom ef₁.val) := elHom hf.hom rfl
      exact (map_comp_apply univA.{w₁} m0 (eqToHom hEf) (a.eval (elMk X₁ ρ₁))).symm.trans
        ((map_eq_of_hom_eq univA.{w₁} (m₂ := hf) (by simp [m0, el_eqToHom_hom hEf])
          (a.eval (elMk X₁ ρ₁))).trans ha_univ))
  have hmain : univB.{w₁}.map mU v₁ = v₂ :=
    piElem_eval_natural hf q₁ q₂ (f'.naturality h)
      (a.eval (elMk X₁ ρ₁)) (a.eval (elMk X₂ ρ₂)) ha_univ mU rfl
  have hc : ∀ {α β : Type w₁} (h' : α = β) (x : α), HEq (cast h' x) x := by
    rintro _ _ rfl _; rfl
  have htr : HEq (univB.{w₁}.map mU v₁)
      ((elFib B).map ((extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a).mapElements.map h)
        (cast (univB_at_classifyFam_obj A B X₁ ρ₁ (a.eval (elMk X₁ ρ₁))) v₁)) :=
    univB_map_heq_elFib_map B mU
      ((extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a).mapElements.map h) rfl
      (eval_ty_eq_of_mk_eq B (extYonedaElem_id_eq A (elMk X₁ ρ₁) (a.eval (elMk X₁ ρ₁))))
      (eval_ty_eq_of_mk_eq B (extYonedaElem_id_eq A (elMk X₂ ρ₂) (a.eval (elMk X₂ ρ₂))))
      (hc (univB_at_classifyFam_obj A B X₁ ρ₁ (a.eval (elMk X₁ ρ₁))) v₁).symm
  exact eq_of_heq (htr.symm.trans ((heq_of_eq hmain).trans
    (hc (univB_at_classifyFam_obj A B X₂ ρ₂ (a.eval (elMk X₂ ρ₂))) v₂).symm))

private theorem appLevEvalRaw_val_heq {p₁ p₂ : FamUnivCtx.{w₁}.Elements} (hp : p₁ = p₂)
    {x₁ : univA.{w₁}.obj p₁} {x₂ : univA.{w₁}.obj p₂} (hx : HEq x₁ x₂)
    {q₁ : PiElem univA.{w₁} univB.{w₁} p₁} {q₂ : PiElem univA.{w₁} univB.{w₁} p₂}
    (hq : HEq q₁ q₂) :
    HEq (univB.{w₁}.map (extHomId p₁ x₁)
        (q₁.app (𝟙 p₁.obj) (univA.{w₁}.map (homRestrict p₁ (𝟙 p₁.obj)) x₁)))
      (univB.{w₁}.map (extHomId p₂ x₂)
        (q₂.app (𝟙 p₂.obj) (univA.{w₁}.map (homRestrict p₂ (𝟙 p₂.obj)) x₂))) := by
  subst hp; cases eq_of_heq hx; cases eq_of_heq hq; rfl

private theorem appLevEvalRaw_heq
    {Γ₁ Γ₂ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A₁ : PshTm Γ₁ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ₁)}
    {B₁ : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ₁ (elFib A₁))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ₁ (elFib A₁)))}
    {A₂ : PshTm Γ₂ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ₂)}
    {B₂ : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ₂ (elFib A₂))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ₂ (elFib A₂)))}
    (f₁' : PshTm Γ₁
      (liftElem.{w₁} Γ₁ ⋙ (classifyFam A₁ B₁).mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (f₂' : PshTm Γ₂
      (liftElem.{w₁} Γ₂ ⋙ (classifyFam A₂ B₂).mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (a₁ : PshTm Γ₁ (elFib A₁)) (a₂ : PshTm Γ₂ (elFib A₂))
    {X : CubeOmegaᵒᵖ} (ρ₁ : Γ₁.obj X) (ρ₂ : Γ₂.obj X)
    (hcl : (classifyFam A₁ B₁).mapElements.obj ((liftElem.{w₁} Γ₁).obj (elMk X ρ₁)) =
      (classifyFam A₂ B₂).mapElements.obj ((liftElem.{w₁} Γ₂).obj (elMk X ρ₂)))
    (ha : HEq (a₁.eval (elMk X ρ₁)) (a₂.eval (elMk X ρ₂)))
    (hf : HEq (f₁'.eval (elMk X ρ₁)) (f₂'.eval (elMk X ρ₂))) :
    HEq (appLevEvalRaw f₁' a₁ X ρ₁) (appLevEvalRaw f₂' a₂ X ρ₂) := by
  dsimp only [appLevEvalRaw]
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  exact (hc _ _).trans ((appLevEvalRaw_val_heq hcl ha hf).trans (hc _ _).symm)

private noncomputable def evalPiPt
    {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (f' : PshTm Γ
      (liftElem.{w₁} Γ ⋙ (classifyFam A B).mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (e : Γ.Elements) (x : (elFib A).obj e) :
    univB.{w₁}.obj (extEl e.obj ((classifyFam A B).app e.obj (ULift.up e.val)) x) :=
  let ef := (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj e)
  let q : PiElem univA.{w₁} univB.{w₁} ef := f'.eval e
  univB.{w₁}.map (extHomId ef x)
    (q.app (𝟙 e.obj) (univA.{w₁}.map (homRestrict ef (𝟙 e.obj)) x))

private theorem appLevEvalRaw_heq_val
    {Γ₁ Γ₂ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A₁ : PshTm Γ₁ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ₁)}
    {B₁ : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ₁ (elFib A₁))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ₁ (elFib A₁)))}
    {A₂ : PshTm Γ₂ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ₂)}
    {B₂ : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ₂ (elFib A₂))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ₂ (elFib A₂)))}
    (f₁' : PshTm Γ₁
      (liftElem.{w₁} Γ₁ ⋙ (classifyFam A₁ B₁).mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (f₂' : PshTm Γ₂
      (liftElem.{w₁} Γ₂ ⋙ (classifyFam A₂ B₂).mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (a₁ : PshTm Γ₁ (elFib A₁))
    (e₁ : Γ₁.Elements) (e₂ : Γ₂.Elements) (x₂ : (elFib A₂).obj e₂)
    (hcl : (classifyFam A₁ B₁).mapElements.obj ((liftElem.{w₁} Γ₁).obj e₁) =
      (classifyFam A₂ B₂).mapElements.obj ((liftElem.{w₁} Γ₂).obj e₂))
    (ha : HEq (a₁.eval e₁) x₂)
    (hf : HEq (f₁'.eval e₁) (f₂'.eval e₂)) :
    HEq (appLevEvalRaw f₁' a₁ e₁.obj e₁.val) (evalPiPt f₂' e₂ x₂) := by
  cases e₁ with | @mk X₁ ρ₁ =>
  dsimp only [appLevEvalRaw, evalPiPt]
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  exact (hc _ _).trans (appLevEvalRaw_val_heq hcl ha hf)

/-- Function application `app f a : Tm Γ B[⟨id, a⟩]` at level `w₁`. -/
noncomputable def appLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (f : PshTm Γ (elFib (piCode A B))) (a : PshTm Γ (elFib A)) :
    PshTm Γ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a) (elFib B)) where
  eval e := appLevEvalRaw (cast (congrArg (PshTm Γ) (elFib_piCode A B)) f) a e.obj e.val
  naturality {e₁ e₂} h := by
    cases e₁ with | @mk X₁ ρ₁ =>
    cases e₂ with | @mk X₂ ρ₂ =>
    exact appLevEvalRaw_natural (cast (congrArg (PshTm Γ) (elFib_piCode A B)) f) a h

private theorem appLev_eval_heq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (f : PshTm Γ (elFib (piCode A B))) (a : PshTm Γ (elFib A)) (e : Γ.Elements) :
    HEq ((appLev f a).eval e)
      (appLevEvalRaw (cast (congrArg (PshTm Γ) (elFib_piCode A B)) f) a e.obj e.val) := by
  cases e with | @mk X ρ =>
  dsimp only [appLev]
  exact HEq.rfl

theorem appLev_lamLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib B))
    (a : PshTm Γ (elFib A)) :
    appLev (lamLev t) a = substTm (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a) t := by
  apply PshTm.ext; funext e
  cases e with | @mk X ρ =>
  rw [substTm_eval]
  dsimp only [appLev, appLevEvalRaw, lamLev, lamRaw]
  have hc_inv : ∀ {α β : Type (max 1 w₁)} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    rintro _ _ rfl _; rfl
  rw [hc_inv]
  let e : Γ.Elements := elMk X ρ
  let ef := (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj e)
  let a1 : (elFib A).obj (elemRestrict e (𝟙 X)) :=
    cast (congrArg univA.{w₁}.obj (classifyFam_elemRestrict A B e (𝟙 X)))
      (univA.{w₁}.map (homRestrict ef (𝟙 X)) (a.eval e))
  have ha1 : a1 = (elFib A).map (homRestrict e (𝟙 X)) (a.eval e) := by
    have hstep : ∀ {q₁ q₂ : FamUnivCtx.{w₁}.Elements} (hq : q₁ = q₂)
        (m₁ : ef ⟶ q₁) (m₂ : ef ⟶ q₂) (hm : HEq m₁.hom m₂.hom),
        cast (congrArg univA.{w₁}.obj hq) (univA.{w₁}.map m₁ (a.eval e)) =
          univA.{w₁}.map m₂ (a.eval e) := by
      rintro _ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq univA.{w₁} (eq_of_heq hm) _
    exact hstep (classifyFam_elemRestrict A B e (𝟙 X)) (homRestrict ef (𝟙 X))
      ((classifyFam A B).mapElements.map ((liftElem.{w₁} Γ).map (homRestrict e (𝟙 X))))
      (heq_of_eq rfl)
  have htnat := t.naturality (extHomId e (a.eval e))
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  have hc' : ∀ {α β : Type w₁} (h : α = β) (x : β), HEq (cast h.symm x) x := by
    rintro _ _ rfl _; rfl
  have ht_eq : HEq (t.eval (extEl X (Γ.map (𝟙 X) ρ) a1))
      (t.eval (extEl X (Γ.map (𝟙 X) ρ) ((elFib A).map (homRestrict e (𝟙 X)) (a.eval e)))) := by
    have haux : ∀ (x y : (elFib A).obj (elemRestrict e (𝟙 X))), x = y →
        HEq (t.eval (extEl X (Γ.map (𝟙 X) ρ) x)) (t.eval (extEl X (Γ.map (𝟙 X) ρ) y)) := by
      rintro _ _ rfl; rfl
    exact haux _ _ ha1
  have hBstep := univB_map_heq_elFib_map B
    (extHomId ef (a.eval e)) (extHomId e (a.eval e)) rfl
    (univB_extEl_ty_eq A B e (𝟙 X) (univA.{w₁}.map (homRestrict ef (𝟙 X)) (a.eval e))
      ((elFib A).map (homRestrict e (𝟙 X)) (a.eval e))
      ((hc (congrArg univA.{w₁}.obj (classifyFam_elemRestrict A B e (𝟙 X))) _).symm.trans
        (heq_of_eq ha1)))
    (eval_ty_eq_of_mk_eq B (extYonedaElem_id_eq A e (a.eval e)))
    ((hc' (univB_extEl_classifyFam_eq A B e (𝟙 X) _) _).trans ht_eq)
  exact eq_of_heq ((hc (univB_at_classifyFam_obj A B X ρ (a.eval e)) _).trans
    (hBstep.trans (heq_of_eq htnat)))

private theorem piElem_eval_eq_app {ef₁ ef₂ : FamUnivCtx.{w₁}.Elements} (hf : ef₁ ⟶ ef₂)
    (q₁ : PiElem univA.{w₁} univB.{w₁} ef₁) (q₂ : PiElem univA.{w₁} univB.{w₁} ef₂)
    (hq : (piTy univA.{w₁} univB.{w₁}).map hf q₁ = q₂)
    (a : univA.{w₁}.obj (elemRestrict ef₁ hf.hom))
    (a0 : univA.{w₁}.obj ef₂) (ha : HEq a a0) :
    HEq (univB.{w₁}.map (extHomId ef₂ a0)
        (q₂.app (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0)))
      (q₁.app hf.hom a) := by
  let mShift := extHomRestrictShift hf (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0)
  have hfnat : univB.{w₁}.map mShift
      (q₁.app (hf.hom ≫ 𝟙 ef₂.obj) (univA.{w₁}.map (homRestrictShiftInv hf (𝟙 ef₂.obj))
        (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0))) =
      q₂.app (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0) :=
    congrArg (fun p : PiElem univA.{w₁} univB.{w₁} ef₂ ↦
      p.app (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0)) hq
  have hEq1 : univB.{w₁}.map (extHomId ef₂ a0)
        (q₂.app (𝟙 ef₂.obj) (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0)) =
      univB.{w₁}.map (mShift ≫ extHomId ef₂ a0)
        (q₁.app (hf.hom ≫ 𝟙 ef₂.obj) (univA.{w₁}.map (homRestrictShiftInv hf (𝟙 ef₂.obj))
          (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0))) :=
    (congrArg (univB.{w₁}.map (extHomId ef₂ a0)) hfnat.symm).trans
      (map_comp_apply univB.{w₁} mShift (extHomId ef₂ a0) _).symm
  have hEf : elemRestrict ef₁ (hf.hom ≫ 𝟙 ef₂.obj) = elemRestrict ef₁ hf.hom :=
    el_ext_rfl (congrArg (fun k ↦ FamUnivCtx.{w₁}.map k ef₁.val) (Category.comp_id hf.hom))
  have hE2 : elemRestrict ef₁ hf.hom = ef₂ := el_ext_rfl hf.map_val
  have harg : HEq (univA.{w₁}.map (homRestrictShiftInv hf (𝟙 ef₂.obj))
      (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0)) a := by
    have hstepA : ∀ {p₁ p₂ : FamUnivCtx.{w₁}.Elements} (hp : p₁ = p₂)
        (m₁ : p₂ ⟶ elemRestrict ef₁ (hf.hom ≫ 𝟙 ef₂.obj))
        (m₂ : p₁ ⟶ elemRestrict ef₁ (hf.hom ≫ 𝟙 ef₂.obj))
        (hm : HEq m₁.hom m₂.hom) (x₁ : univA.{w₁}.obj p₁) (x₂ : univA.{w₁}.obj p₂),
        HEq x₁ x₂ → univA.{w₁}.map m₁ x₂ = univA.{w₁}.map m₂ x₁ := by
      rintro _ _ rfl m₁ m₂ hm _ _ rfl; exact map_eq_of_hom_eq univA.{w₁} (eq_of_heq hm) _
    have heqA : univA.{w₁}.map (homRestrictShiftInv hf (𝟙 ef₂.obj))
          (univA.{w₁}.map (homRestrict ef₂ (𝟙 ef₂.obj)) a0) =
        univA.{w₁}.map (eqToHom hEf.symm) a :=
      (map_comp_apply univA.{w₁} (homRestrict ef₂ (𝟙 ef₂.obj)) _ a0).symm.trans
        (hstepA hE2 _ (eqToHom hEf.symm)
          (heq_of_eq (by simp [homRestrict_hom, homRestrictShiftInv_hom, el_eqToHom_hom hEf.symm]))
          a a0 ha)
    rw [heqA]
    exact (heq_of_map_eqToHom univA.{w₁} hEf.symm rfl).symm
  have hfinal : ∀ (g₁ : ef₁.obj ⟶ ef₂.obj) (hg : g₁ = hf.hom)
      (x₁ : univA.{w₁}.obj (elemRestrict ef₁ g₁)) (hx : HEq x₁ a)
      (m : extEl ef₂.obj (FamUnivCtx.{w₁}.map g₁ ef₁.val) x₁ ⟶ extEl ef₂.obj ef₂.val a0)
      (hm : m.hom = 𝟙 ef₂.obj),
      HEq (univB.{w₁}.map m (q₁.app g₁ x₁)) (q₁.app hf.hom a) := by
    rintro _ rfl x₁ hx m hm
    cases eq_of_heq hx
    have hEqB : extEl ef₂.obj (FamUnivCtx.{w₁}.map hf.hom ef₁.val) a = extEl ef₂.obj ef₂.val a0 :=
      el_ext_rfl (Sigma.ext hf.map_val ha)
    have hm_eq : m = eqToHom hEqB := Functor.Elements.Hom.ext (hm.trans (el_eqToHom_hom hEqB).symm)
    rw [hm_eq]
    exact (heq_of_map_eqToHom univB.{w₁} hEqB rfl).symm
  exact (heq_of_eq hEq1).trans
    (hfinal (hf.hom ≫ 𝟙 ef₂.obj) (Category.comp_id hf.hom) _ harg (mShift ≫ extHomId ef₂ a0)
      ((Functor.Elements.comp_hom mShift (extHomId ef₂ a0)).trans (Category.comp_id (𝟙 ef₂.obj))))

private theorem lamRaw_eq_raw {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    {A' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    {B' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A'))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A')))}
    (f' : PshTm Γ
      (liftElem.{w₁} Γ ⋙ (classifyFam A B).mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (f_wk' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (liftElem.{w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) ⋙
        (classifyFam A' B').mapElements ⋙ piTy univA.{w₁} univB.{w₁}))
    (hf' : ∀ (e : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements),
      HEq (f_wk'.eval e) (f'.eval ((projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).mapElements.obj e)))
    (hcl : liftCtxMap.{w₁} (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) ≫ classifyFam A B =
      classifyFam A' B')
    (a' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A'))
    (ha' : ∀ {Y : CubeOmegaᵒᵖ} (ρ : Γ.obj Y) (x : (elFib A).obj (elMk Y ρ)),
      HEq (a'.eval (extEl Y ρ x)) x)
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib B))
    (ht : ∀ (e : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements),
      HEq (t.eval e) (appLevEvalRaw f_wk' a' e.obj e.val)) :
    lamRaw t = f' := by
  apply PshTm.ext; funext e
  apply PiElem.ext; funext Y g a
  dsimp only [lamRaw]
  let eY : Γ.Elements := elemRestrict e g
  let a0 : (elFib A).obj eY := cast (congrArg univA.{w₁}.obj (classifyFam_elemRestrict A B e g)) a
  let ex : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements := extEl Y (Γ.map g e.val) a0
  have hcl_ex : (classifyFam A' B').mapElements.obj
      ((liftElem.{w₁} (extCtx Γ (elFib A))).obj ex) =
      (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj eY) := by
    rw [← hcl]; rfl
  have hB_t : HEq (t.eval ex) (evalPiPt f' eY a0) :=
    (ht ex).trans (appLevEvalRaw_heq_val f_wk' f' a' ex eY a0
      hcl_ex (ha' (Γ.map g e.val) a0) (hf' ex))
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : β), HEq (cast h.symm x) x := by
    rintro _ _ rfl _; rfl
  have hcA : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq x (cast h x) := by
    rintro _ _ rfl _; rfl
  have hstep_app : HEq (evalPiPt f' eY a0) ((f'.eval e).app g a) := by
    dsimp only [evalPiPt]
    exact piElem_eval_eq_app
      ((classifyFam A B).mapElements.map ((liftElem.{w₁} Γ).map (homRestrict e g)))
      (f'.eval e) (f'.eval eY) (f'.naturality (homRestrict e g))
      a a0 (hcA (congrArg univA.{w₁}.obj (classifyFam_elemRestrict A B e g)) a)
  exact eq_of_heq ((hc (univB_extEl_classifyFam_eq A B e g a) _).trans (hB_t.trans hstep_app))

private theorem lamLev_eta_cast {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    {A' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    {B' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A'))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A')))}
    {T₁ : PshTy.{0, 0, max 1 w₁, w₁} Γ}
    (h₁ : T₁ = liftElem.{w₁} Γ ⋙ (classifyFam A B).mapElements ⋙ piTy univA.{w₁} univB.{w₁})
    {T₂ : PshTy.{0, 0, max 1 w₁, w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))}
    (h₂ : T₂ = liftElem.{w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) ⋙
      (classifyFam A' B').mapElements ⋙ piTy univA.{w₁} univB.{w₁})
    (f : PshTm Γ T₁) (f_wk : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) T₂)
    (hf_wk : ∀ (e : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements),
      HEq (f_wk.eval e) (f.eval ((projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).mapElements.obj e)))
    (hcl : liftCtxMap.{w₁} (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) ≫ classifyFam A B =
      classifyFam A' B')
    (a' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A'))
    (ha' : ∀ {Y : CubeOmegaᵒᵖ} (ρ : Γ.obj Y) (x : (elFib A).obj (elMk Y ρ)),
      HEq (a'.eval (extEl Y ρ x)) x)
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib B))
    (ht : ∀ (e : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements),
      HEq (t.eval e) (appLevEvalRaw (cast (congrArg (PshTm _) h₂) f_wk) a' e.obj e.val)) :
    cast (congrArg (PshTm Γ) h₁.symm) (lamRaw t) = f := by
  subst h₁; subst h₂
  exact lamRaw_eq_raw f f_wk hf_wk hcl a' ha' t ht

theorem lamLev_eta {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    {A' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    {B' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A'))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A')))}
    (f : PshTm Γ (elFib (piCode A B)))
    (f_wk : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib (piCode A' B')))
    (hf_wk : ∀ (e : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements),
      HEq (f_wk.eval e) (f.eval ((projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).mapElements.obj e)))
    (hcl : liftCtxMap.{w₁} (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) ≫ classifyFam A B =
      classifyFam A' B')
    (a' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib A'))
    (ha' : ∀ {Y : CubeOmegaᵒᵖ} (ρ : Γ.obj Y) (x : (elFib A).obj (elMk Y ρ)),
      HEq (a'.eval (extEl Y ρ x)) x)
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib B))
    (ht : ∀ (e : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements),
      HEq (t.eval e) ((appLev f_wk a').eval e)) :
    lamLev t = f :=
  lamLev_eta_cast (elFib_piCode A B) (elFib_piCode A' B') f f_wk hf_wk hcl a' ha' t
    (fun e ↦ (ht e).trans (appLev_eval_heq f_wk a' e))

theorem subTm_lamLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)) (elFib B)) :
    HEq (substTm σ (lamLev t))
      (@lamLev.{w₁} Δ (substTm σ A) (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)
        (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) t)) := by
  have hstep : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
      (hu : u₁ = u₂) (t₁ : PshTm Δ (elFib u₁)) (t₂ : PshTm Δ (elFib u₂)),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep (piCode_subst σ A B) (substTm σ (lamLev t)) _ fun e ↦ ?_
  refine (lamLev_eval_heq t (σ.mapElements.obj e)).trans ?_
  refine (?_ : HEq _ _).trans
    (lamLev_eval_heq (A := substTm σ A)
      (B := substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)
      (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) t) e).symm
  have hclVal : (classifyFam A B).app e.obj (ULift.up (σ.app e.obj e.val)) =
      (classifyFam (substTm σ A)
        (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)).app e.obj (ULift.up e.val) :=
    congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (congrArg (fun τ : liftCtx.{w₁} Δ ⟶ FamUnivCtx.{w₁} ↦ τ.app e.obj)
        (classifyFam_subst σ A B)))) (ULift.up e.val)
  have hpi : ∀ (v₁ v₂ : FamUnivCtx.{w₁}.obj e.obj) (hv : v₁ = v₂)
      (q₁ : PiElem univA.{w₁} univB.{w₁} (elMk e.obj v₁))
      (q₂ : PiElem univA.{w₁} univB.{w₁} (elMk e.obj v₂)),
      (∀ {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y)
        (a₁ : univA.{w₁}.obj (elemRestrict (elMk e.obj v₁) g))
        (a₂ : univA.{w₁}.obj (elemRestrict (elMk e.obj v₂) g)),
        HEq a₁ a₂ → HEq (q₁.app g a₁) (q₂.app g a₂)) →
      HEq q₁ q₂ := by
    rintro _ _ rfl q₁ q₂ hq
    apply heq_of_eq; apply PiElem.ext; funext Y g a
    exact eq_of_heq (hq g a a HEq.rfl)
  refine hpi _ _ hclVal ((lamRaw t).eval (σ.mapElements.obj e))
    ((lamRaw (A := substTm σ A)
      (B := substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)
      (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) t)).eval e) fun {Y} g a₁ a₂ ha ↦ ?_
  dsimp only [lamRaw]
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  refine (hc _ _).trans ((?_ : HEq _ _).trans (hc _ _).symm)
  have hpt : extEl Y (Γ.map g (σ.app e.obj e.val))
      (cast (congrArg univA.{w₁}.obj (classifyFam_elemRestrict A B (σ.mapElements.obj e) g)) a₁) =
      (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)).mapElements.obj
        (extEl Y (Δ.map g e.val)
          (cast (congrArg univA.{w₁}.obj (classifyFam_elemRestrict (substTm σ A) _ e g)) a₂)) := by
    refine el_ext_rfl (Sigma.ext (NatTrans.naturality_apply σ g e.val).symm ?_)
    exact (hc _ a₁).trans (ha.trans (hc _ a₂).symm)
  have ht_congr : ∀ (x y : (extCtx Γ (elFib A)).Elements) (hxy : x = y),
      HEq (t.eval x) (t.eval y) := by rintro _ _ rfl; rfl
  exact ht_congr _ _ hpt

private theorem subTm_appLev_aux {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    {A' : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
    {B' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Δ (elFib A'))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Δ (elFib A')))}
    (hcode : substTm σ (piCode A B) = piCode A' B')
    (hcl : liftCtxMap.{w₁} σ ≫ classifyFam A B = classifyFam A' B')
    (f : PshTm Γ (elFib (piCode A B)))
    (a : PshTm Γ (elFib A)) (a' : PshTm Δ (elFib A'))
    (ha : ∀ {X : CubeOmegaᵒᵖ} (ρ : Δ.obj X),
      HEq (a.eval (elMk X (σ.app X ρ))) (a'.eval (elMk X ρ)))
    (hty : substTy σ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a) (elFib B)) =
      substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A') (𝟙 Δ) a') (elFib B')) :
    HEq (substTm σ (appLev f a))
      (appLev (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) hcode) (substTm σ f)) a') := by
  have hstep : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Δ} (hT : T₁ = T₂)
      (t₁ : PshTm Δ T₁) (t₂ : PshTm Δ T₂),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hty _ _ fun e ↦ ?_
  cases e with | @mk X ρ =>
  rw [substTm_eval]
  dsimp only [appLev]
  have hcl_pt : (classifyFam A B).mapElements.obj ((liftElem.{w₁} Γ).obj (elMk X (σ.app X ρ))) =
      (classifyFam A' B').mapElements.obj ((liftElem.{w₁} Δ).obj (elMk X ρ)) := by
    change (liftCtxMap.{w₁} σ ≫ classifyFam A B).mapElements.obj
      ((liftElem.{w₁} Δ).obj (elMk X ρ)) = _
    rw [hcl]
  have hfp := (substTm_cast_eval_heq σ hcode (elFib_piCode A B) (elFib_piCode A' B')
    f (elMk X ρ) (elMk X (σ.app X ρ)) rfl).symm
  exact appLevEvalRaw_heq _ _ a a' (σ.app X ρ) ρ hcl_pt (ha ρ) hfp

theorem subTm_appLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (f : PshTm Γ (elFib (piCode A B))) (a : PshTm Γ (elFib A)) :
    HEq (substTm σ (appLev f a))
      (appLev (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (piCode_subst σ A B)) (substTm σ f))
        (substTm σ a : PshTm Δ (elFib (substTm σ A)))) :=
  subTm_appLev_aux σ (piCode_subst σ A B) (classifyFam_subst σ A B) f a
    (substTm σ a : PshTm Δ (elFib (substTm σ A))) (fun _ ↦ HEq.rfl) (by
      have hsub : σ ≫ extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a =
          extSubst.{0, 0, max 1 w₁, w₁} (A := substTy σ (elFib A)) (𝟙 Δ) (substTm σ a) ≫
            liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A) :=
        NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦
          Sigma.ext rfl HEq.rfl
      exact (substTy_comp _ _ _).symm.trans
        ((congrArg (fun τ ↦ substTy τ (elFib B)) hsub).trans (substTy_comp _ _ _)))

/-! ### Two-Level `Π` CwF Wrappers -/

/-- Two-level dependent function type `Π (x : A), B` in the presheaf model. -/
noncomputable def pshPi :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ),
      PshTwoTy ℓ (pshExt Γ A) → PshTwoTy ℓ Γ
  | false, _, A, B => ULift.up (piCode.{0} A.down B.down)
  | true, _, A, B => piCode.{1} A B

theorem pshSubTy_pi {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) (B : PshTwoTy ℓ (pshExt Γ A)) :
    pshSubTy σ (pshPi A B) =
      pshPi (pshSubTy σ A) (pshSubTy (pshBaseCwF.liftSub σ A) B) := by
  cases ℓ with
  | false =>
    rw [pshLiftSub_false σ A]
    exact congrArg ULift.up (piCode_subst.{0} σ A.down B.down)
  | true =>
    rw [pshLiftSub_true σ A]
    exact piCode_subst.{1} σ A B

/-- Two-level lambda abstraction `λ x. t` in the presheaf model. -/
noncomputable def pshLam :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ} {B : PshTwoTy ℓ (pshExt Γ A)},
      PshTwoTm (pshExt Γ A) B → PshTwoTm Γ (pshPi A B)
  | false, _, _, _, t => lamLev.{0} t
  | true, _, _, _, t => lamLev.{1} t

/-- Two-level function application `f a` in the presheaf model. -/
noncomputable def pshApp :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ} {B : PshTwoTy ℓ (pshExt Γ A)},
      PshTwoTm Γ (pshPi A B) → (a : PshTwoTm Γ A) →
      PshTwoTm Γ (pshSubTy (pshBaseCwF.sub0Sub a) B)
  | false, Γ, _, B, f, a =>
    cast (congrArg (fun τ ↦ PshTm Γ (substTy τ (elFib B.down))) (pshSub0Sub_false a).symm)
      (appLev.{0} f a)
  | true, Γ, _, B, f, a =>
    cast (congrArg (fun τ ↦ PshTm Γ (substTy τ (elFib B))) (pshSub0Sub_true a).symm)
      (appLev.{1} f a)

theorem pshApp_lam {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (t : PshTwoTm (pshExt Γ A) B) (a : PshTwoTm Γ A) :
    pshApp (pshLam t) a = pshSubTm (pshBaseCwF.sub0Sub a) t := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    apply eq_of_heq
    exact (hc _ _).trans ((heq_of_eq (appLev_lamLev.{0} t a)).trans
      (pshBaseCwF.subTm_congr (ℓ := false) (pshSub0Sub_false a).symm rfl))
  | true =>
    apply eq_of_heq
    exact (hc _ _).trans ((heq_of_eq (appLev_lamLev.{1} t a)).trans
      (pshBaseCwF.subTm_congr (ℓ := true) (pshSub0Sub_true a).symm rfl))

theorem pshLam_eta_ty {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ)
    (B : PshTwoTy ℓ (pshExt Γ A)) :
    pshSubTy (pshBaseCwF.sub0Sub (pshVar0 Γ A)) (pshSubTy (pshBaseCwF.liftSub (pshWk Γ A) A) B) =
      B :=
  (pshSubTy_comp _ _ B).trans ((congrArg (fun ρ ↦ pshSubTy ρ B) (by
    refine (pshBaseCwF.compSub_sub0Sub_liftSub (pshWk Γ A) (pshVar0 Γ A)).trans ?_
    refine Eq.trans ?_ (pshBaseCwF.extSub_eta (pshBaseCwF.idSub (pshExt Γ A)))
    apply pshBaseCwF.extSub_congr (pshBaseCwF.id_compSub (pshWk Γ A)).symm
    have hcast : ∀ {X Y : PshTwoTy ℓ (pshExt Γ A)} (h : X = Y) (x : PshTwoTm _ X),
        HEq (h ▸ x : PshTwoTm _ Y) x := by rintro X _ rfl x; rfl
    exact (hcast _ _).trans (pshBaseCwF.subTm_id (pshVar0 Γ A)) |>.symm)).trans (pshSubTy_id B))

theorem pshLam_eta {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (f : PshTwoTm Γ (pshPi A B)) :
    pshLam (pshBaseCwF.castTy (pshLam_eta_ty A B)
      (pshApp (pshBaseCwF.castTy (pshSubTy_pi (pshWk Γ A) A B) (pshSubTm (pshWk Γ A) f))
        (pshVar0 Γ A))) = f := by
  cases ℓ with
  | false =>
    refine lamLev_eta.{0} f
      (pshBaseCwF.castTy (ℓ := false) (pshSubTy_pi (pshWk Γ A) A B) (pshSubTm (pshWk Γ A) f))
      (fun e ↦ psh_heq_eval_f (pshSubTy_pi (pshWk Γ A) A B).symm
        (pshBaseCwF.castTy_heq (ℓ := false) (pshSubTy_pi (pshWk Γ A) A B) _) e)
      (by
        rw [pshLiftSub_false (pshWk Γ A) A]
        exact classifyFam_subst.{0} (projCtx.{0, 0, 1, 0} Γ (elFib A.down)) A.down B.down)
      (var0.{0, 0, 1, 0} Γ (elFib A.down))
      (fun _ _ ↦ HEq.rfl) _
      (fun e ↦ (psh_heq_eval_f (pshLam_eta_ty A B).symm
          (pshBaseCwF.castTy_heq (ℓ := false) (pshLam_eta_ty A B) _) e).trans
        (psh_cast_tm_eval_heq.{0}
          (congrArg (fun τ ↦ substTy τ (elFib
            (pshSubTy (pshBaseCwF.liftSub (ℓ := false) (Δ := pshExt Γ A) (Γ := Γ) (pshWk Γ A) A)
              B).down)) (pshSub0Sub_false (pshVar0 Γ A)).symm) _ e))
  | true =>
    refine lamLev_eta.{1} f
      (pshBaseCwF.castTy (ℓ := true) (pshSubTy_pi (pshWk Γ A) A B) (pshSubTm (pshWk Γ A) f))
      (fun e ↦ psh_heq_eval_t (pshSubTy_pi (pshWk Γ A) A B).symm
        (pshBaseCwF.castTy_heq (ℓ := true) (pshSubTy_pi (pshWk Γ A) A B) _) e)
      (by
        rw [pshLiftSub_true (pshWk Γ A) A]
        exact classifyFam_subst.{1} (projCtx.{0, 0, 1, 1} Γ (elFib A)) A B)
      (var0.{0, 0, 1, 1} Γ (elFib A))
      (fun _ _ ↦ HEq.rfl) _
      (fun e ↦ (psh_heq_eval_t (pshLam_eta_ty A B).symm
          (pshBaseCwF.castTy_heq (ℓ := true) (pshLam_eta_ty A B) _) e).trans
        (psh_cast_tm_eval_heq.{1}
          (congrArg (fun τ ↦ substTy τ (elFib
            (pshSubTy (pshBaseCwF.liftSub (ℓ := true) (Δ := pshExt Γ A) (Γ := Γ) (pshWk Γ A) A)
              B))) (pshSub0Sub_true (pshVar0 Γ A)).symm) _ e))

theorem pshSubTm_lam {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (σ : Δ ⟶ Γ) (t : PshTwoTm (pshExt Γ A) B) :
    HEq (pshSubTm σ (pshLam t)) (pshLam (pshSubTm (pshBaseCwF.liftSub σ A) t)) := by
  cases ℓ with
  | false => rw [pshLiftSub_false σ A]; exact subTm_lamLev.{0} σ t
  | true => rw [pshLiftSub_true σ A]; exact subTm_lamLev.{1} σ t

theorem pshSubTm_app {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (σ : Δ ⟶ Γ) (f : PshTwoTm Γ (pshPi A B))
    (a : PshTwoTm Γ A) :
    HEq (pshSubTm σ (pshApp f a))
      (pshApp (pshBaseCwF.castTy (pshSubTy_pi σ A B) (pshSubTm σ f)) (pshSubTm σ a)) := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    have hstep : ∀ (τ : pshExt Δ (pshSubTy σ A) ⟶ pshExt Γ A)
        (hτ : τ = liftSubst.{0, 0, 1, 0} σ (elFib A.down))
        (f' : PshTm Δ (elFib (piCode.{0} (substTm σ A.down) (substTm τ B.down)))),
        HEq f' (substTm σ f) →
        HEq (substTm σ (appLev.{0} f a)) (appLev.{0} f' (substTm σ a)) := by
      rintro _ rfl f' hf'
      have hf_eq : f' = cast (congrArg (fun u ↦ PshTm Δ (elFib u))
          (piCode_subst.{0} σ A.down B.down)) (substTm σ f) :=
        eq_of_heq (hf'.trans (hc _ _).symm)
      rw [hf_eq]; exact subTm_appLev.{0} σ f a
    have hsub_cast : HEq (substTm σ (pshApp (ℓ := false) f a)) (substTm σ (appLev.{0} f a)) := by
      have hs : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Γ} (hT : T₁ = T₂) (t : PshTm Γ T₁),
          HEq (substTm σ (cast (congrArg (PshTm Γ) hT) t)) (substTm σ t) := by
        rintro _ _ rfl _; rfl
      exact hs (congrArg (fun τ ↦ substTy τ (elFib B.down)) (pshSub0Sub_false a).symm)
        (appLev.{0} f a)
    let f' : PshTwoTm Δ (pshPi (pshSubTy σ A)
        (pshSubTy (pshBaseCwF.liftSub (ℓ := false) (Δ := Δ) (Γ := Γ) σ A) B)) :=
      pshBaseCwF.castTy (ℓ := false) (pshSubTy_pi σ A B) (pshSubTm σ f)
    have hmid : HEq (substTm σ (appLev.{0} f a)) (appLev.{0} f' (substTm σ a)) :=
      hstep _ (pshLiftSub_false σ A) f' (pshBaseCwF.castTy_heq (ℓ := false) _ _)
    have htail : HEq (pshApp (ℓ := false) f' (pshSubTm σ a)) (appLev.{0} f' (substTm σ a)) :=
      hc _ (appLev.{0} f' (substTm σ a))
    exact hsub_cast.trans (hmid.trans htail.symm)
  | true =>
    have hstep : ∀ (τ : pshExt Δ (pshSubTy σ A) ⟶ pshExt Γ A)
        (hτ : τ = liftSubst.{0, 0, 1, 1} σ (elFib A))
        (f' : PshTm Δ (elFib (piCode.{1} (substTm σ A) (substTm τ B)))),
        HEq f' (substTm σ f) →
        HEq (substTm σ (appLev.{1} f a)) (appLev.{1} f' (substTm σ a)) := by
      rintro _ rfl f' hf'
      have hf_eq : f' = cast (congrArg (fun u ↦ PshTm Δ (elFib u))
          (piCode_subst.{1} σ A B)) (substTm σ f) :=
        eq_of_heq (hf'.trans (hc _ _).symm)
      rw [hf_eq]; exact subTm_appLev.{1} σ f a
    have hsub_cast : HEq (substTm σ (pshApp (ℓ := true) f a)) (substTm σ (appLev.{1} f a)) := by
      have hs : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Γ} (hT : T₁ = T₂) (t : PshTm Γ T₁),
          HEq (substTm σ (cast (congrArg (PshTm Γ) hT) t)) (substTm σ t) := by
        rintro _ _ rfl _; rfl
      exact hs (congrArg (fun τ ↦ substTy τ (elFib B)) (pshSub0Sub_true a).symm)
        (appLev.{1} f a)
    let f' : PshTwoTm Δ (pshPi (pshSubTy σ A)
        (pshSubTy (pshBaseCwF.liftSub (ℓ := true) (Δ := Δ) (Γ := Γ) σ A) B)) :=
      pshBaseCwF.castTy (ℓ := true) (pshSubTy_pi σ A B) (pshSubTm σ f)
    have hmid : HEq (substTm σ (appLev.{1} f a)) (appLev.{1} f' (substTm σ a)) :=
      hstep _ (pshLiftSub_true σ A) f' (pshBaseCwF.castTy_heq (ℓ := true) _ _)
    have htail : HEq (pshApp (ℓ := true) f' (pshSubTm σ a)) (appLev.{1} f' (substTm σ a)) :=
      hc _ (appLev.{1} f' (substTm σ a))
    exact hsub_cast.trans (hmid.trans htail.symm)

end PiFormer

end Papers.arxiv_1606_05223
