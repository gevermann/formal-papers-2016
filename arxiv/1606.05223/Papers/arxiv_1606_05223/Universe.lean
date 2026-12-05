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

public import Mathlib.CategoryTheory.Yoneda
public import Papers.arxiv_1606_05223.Glueing
public import Papers.arxiv_1606_05223.ProductSite

/-!
# Hofmann–Streicher Universe and Universe of Fibrant Types

This module formalizes the Hofmann–Streicher universe `𝒰^ω` and the universe of fibrant types
`𝒰^ω_f` from Section 3.2 (lines 921–941) of Birkedal et al., *Guarded Cubical Type Theory: Path
Equality for Guarded Recursion* (`arXiv:1606.05223`).

## Main definitions

- `hsUniverse`, `hsUniverseTy`: the Hofmann–Streicher universe `𝒰^ω` (line 922).
- `fibUniverse`, `fibUniverseTy`: the universe of fibrant types `𝒰^ω_f` (line 924).
- `elHS`, `codeHS`: decoding `El(a)` and encoding for `𝒰^ω`.
- `forgetFib`, `elFib`, `codeFib`, `compFib`, `codeFibTy`: introduction (`⟪a, c⟫`), decoding
  (`El(u)`), and composition extraction (`Comp(u)`) rules for `𝒰^ω_f` (lines 926–941).

## Main results

- `elHS_codeHS_eq`: strict decoding-encoding equality `elHS (codeHS A) = A`.
- `elHS_substTm`, `elFib_substTm`, `compFib_substTm`: strict commutation of `El` and `Comp` with
  context substitution.
- `forgetFib_codeFib`, `elFib_codeFib`, `compFib_codeFib`: exact `β`-laws for `𝒰^ω_f`.
- `elFib_codeFibTy_eq`, `fibTy_codeFibTy_eq`: strict decoding of `codeFibTy A` back to `A`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w w₁ w₂

/-! ### Hofmann–Streicher Universe `𝒰^ω` and Fibrant Universe `𝒰^ω_f` (Lines 921–941) -/

section Universes

variable {B : Type u} [Category.{v} B]

private local instance instDeMorganAlgebraUniv (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

/-- The Hofmann–Streicher universe `𝒰^ω` in `Bᵒᵖ ⥤ Type (max u v (w + 1))` mapping `X` to the
type of `Type w`-valued presheaves on `(yoneda.obj X.unop).Elements` (Section 3.2, line 922). -/
@[expose]
def hsUniverse (B : Type u) [Category.{v} B] : PshCtx.{u, v, max u v (w + 1)} B where
  obj X := PshTy.{u, v, v, w} (yoneda.obj X.unop)
  map f := TypeCat.ofHom fun A ↦ substTy (yoneda.map f.unop) A
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦ by
    change substTy (yoneda.map (𝟙 _)) A = A
    rw [yoneda.map_id, substTy_id]
  map_comp _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦ by
    change substTy (yoneda.map (_ ≫ _)) A =
      substTy (yoneda.map _) (substTy (yoneda.map _) A)
    rw [yoneda.map_comp, substTy_comp]

/-- The universe of fibrant types `𝒰^ω_f` mapping `X` to the type of fibrant types in context
`yoneda.obj X.unop` (Section 3.2, line 924). -/
@[expose]
def fibUniverse (I : InternalDeMorganAlgebra B) : PshCtx.{u, v, max u v (w + 1)} B where
  obj X := FibTy.{u, v, v, w} I (yoneda.obj X.unop)
  map f := TypeCat.ofHom fun A ↦ substFibTy (yoneda.map f.unop) A
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦ by
    change substFibTy (yoneda.map (𝟙 _)) A = A
    rw [yoneda.map_id, substFibTy_id]
  map_comp _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦ by
    change substFibTy (yoneda.map (_ ≫ _)) A =
      substFibTy (yoneda.map _) (substFibTy (yoneda.map _) A)
    rw [yoneda.map_comp, substFibTy_comp]

/-- The Hofmann–Streicher universe type `𝒰^ω` in any context `Γ`. -/
abbrev hsUniverseTy (Γ : PshCtx.{u, v, w₁} B) : PshTy.{u, v, w₁, max u v (w + 1)} Γ :=
  Functor.Elements.π Γ ⋙ hsUniverse.{u, v, w} B

/-- The fibrant universe type `𝒰^ω_f` in any context `Γ`. -/
abbrev fibUniverseTy (I : InternalDeMorganAlgebra B) (Γ : PshCtx.{u, v, w₁} B) :
    PshTy.{u, v, w₁, max u v (w + 1)} Γ :=
  Functor.Elements.π Γ ⋙ fibUniverse.{u, v, w} I

/-- Yoneda morphism `y(e.obj.unop) ⟶ Γ` associated to an element `e : Γ.Elements`. -/
@[expose]
def yonedaElemMap {Γ : PshCtx.{u, v, max v w₁} B} (e : Γ.Elements) :
    yoneda.obj e.obj.unop ⋙ uliftFunctor.{w₁, v} ⟶ Γ where
  app Y := TypeCat.ofHom fun f ↦ Γ.map f.down.op e.val
  naturality _ _ g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun f ↦ by
    change Γ.map (g.unop ≫ f.down).op e.val = Γ.map g (Γ.map f.down.op e.val)
    rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop]

/-- Yoneda morphism `y(e.obj.unop) ⟶ Γ` for contexts in universe `v` (e.g. `yoneda.obj X`). -/
@[expose]
def yonedaElemMapSmall {Γ : PshCtx.{u, v, v} B} (e : Γ.Elements) :
    yoneda.obj e.obj.unop ⟶ Γ where
  app Y := TypeCat.ofHom fun f ↦ Γ.map f.op e.val
  naturality _ _ g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun f ↦ by
    change Γ.map (g.unop ≫ f).op e.val = Γ.map g (Γ.map f.op e.val)
    rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop]

/-- Decoding `El(a)` of a term `a : Tm Γ 𝒰^ω` into a presheaf type `PshTy Γ`
(Section 3.2, line 934). -/
@[expose]
def elHS {Γ : PshCtx.{u, v, w₁} B} (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) :
    PshTy.{u, v, w₁, w} Γ where
  obj e := (a.eval e).obj (elMk e.obj (𝟙 e.obj.unop))
  map {e₁ e₂} f := TypeCat.ofHom fun x ↦
    cast (congrArg (fun F : PshTy (yoneda.obj e₂.obj.unop) ↦
        F.obj (elMk e₂.obj (𝟙 e₂.obj.unop))) (a.naturality f))
      ((a.eval e₁).map (elHom f.hom (by
        change f.hom.unop ≫ 𝟙 e₁.obj.unop = 𝟙 e₂.obj.unop ≫ f.hom.unop
        simp)) x)
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
    let F : PshTy (yoneda.obj e.obj.unop) := a.eval e
    have hstep : ∀ (h : substTy (yoneda.map (𝟙 e.obj.unop)) F = F)
        (m : (elMk e.obj (𝟙 e.obj.unop) : (yoneda.obj e.obj.unop).Elements) ⟶
          (yoneda.map (𝟙 e.obj.unop)).mapElements.obj (elMk e.obj (𝟙 e.obj.unop)))
        (hm : m.hom = 𝟙 e.obj),
        cast (congrArg (fun G : PshTy (yoneda.obj e.obj.unop) ↦
          G.obj (elMk e.obj (𝟙 e.obj.unop))) h) (F.map m x) = x := by
      intro h m hm
      have hobj :
          (yoneda.map (𝟙 e.obj.unop)).mapElements.obj (elMk e.obj (𝟙 e.obj.unop)) =
            elMk e.obj (𝟙 e.obj.unop) := el_ext_rfl (by simp)
      have hcast : ∀ (e' : (yoneda.obj e.obj.unop).Elements)
          (he' : e' = elMk e.obj (𝟙 e.obj.unop))
          (m' : elMk e.obj (𝟙 e.obj.unop) ⟶ e') (hm' : HEq m'.hom (𝟙 e.obj)),
          cast (congrArg F.obj he') (F.map m' x) = x := by
        rintro _ rfl m' hm'
        have : m' = 𝟙 _ := Functor.Elements.Hom.ext (eq_of_heq hm')
        rw [this, map_id_apply]; rfl
      exact hcast _ hobj m (heq_of_eq hm)
    exact hstep (a.naturality (𝟙 e)) _ rfl
  map_comp {e₁ e₂ e₃} f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
    have hstep : ∀ (F₁ : PshTy (yoneda.obj e₁.obj.unop))
        (F₂ : PshTy (yoneda.obj e₂.obj.unop)) (h₁₂ : substTy (yoneda.map f.hom.unop) F₁ = F₂)
        (F₃ : PshTy (yoneda.obj e₃.obj.unop)) (h₂₃ : substTy (yoneda.map g.hom.unop) F₂ = F₃)
        (h₁₃ : substTy (yoneda.map (f ≫ g).hom.unop) F₁ = F₃)
        (x : F₁.obj (elMk e₁.obj (𝟙 e₁.obj.unop))),
        cast (congrArg (fun F : PshTy (yoneda.obj e₃.obj.unop) ↦
            F.obj (elMk e₃.obj (𝟙 e₃.obj.unop))) h₁₃)
          (F₁.map (elHom (f ≫ g).hom (by
            change (f ≫ g).hom.unop ≫ 𝟙 e₁.obj.unop = 𝟙 e₃.obj.unop ≫ (f ≫ g).hom.unop
            simp)) x) =
        cast (congrArg (fun F : PshTy (yoneda.obj e₃.obj.unop) ↦
            F.obj (elMk e₃.obj (𝟙 e₃.obj.unop))) h₂₃)
          (F₂.map (elHom g.hom (by
            change g.hom.unop ≫ 𝟙 e₂.obj.unop = 𝟙 e₃.obj.unop ≫ g.hom.unop
            simp))
            (cast (congrArg (fun F : PshTy (yoneda.obj e₂.obj.unop) ↦
                F.obj (elMk e₂.obj (𝟙 e₂.obj.unop))) h₁₂)
              (F₁.map (elHom f.hom (by
                change f.hom.unop ≫ 𝟙 e₁.obj.unop = 𝟙 e₂.obj.unop ≫ f.hom.unop
                simp)) x))) := by
      rintro F₁ _ rfl _ rfl h₁₃ x
      have heq :
          (yoneda.map (f ≫ g).hom.unop).mapElements.obj (elMk e₃.obj (𝟙 e₃.obj.unop)) =
            (yoneda.map f.hom.unop).mapElements.obj
              ((yoneda.map g.hom.unop).mapElements.obj (elMk e₃.obj (𝟙 e₃.obj.unop))) :=
        el_ext_rfl (by simp)
      have hcast : ∀ (e' : (yoneda.obj e₁.obj.unop).Elements)
          (he : e' = (yoneda.map f.hom.unop).mapElements.obj
            ((yoneda.map g.hom.unop).mapElements.obj (elMk e₃.obj (𝟙 e₃.obj.unop))))
          (m₁ : elMk e₁.obj (𝟙 e₁.obj.unop) ⟶ e')
          (m₂ : elMk e₁.obj (𝟙 e₁.obj.unop) ⟶
            (yoneda.map f.hom.unop).mapElements.obj
              ((yoneda.map g.hom.unop).mapElements.obj (elMk e₃.obj (𝟙 e₃.obj.unop))))
          (hm : HEq m₁.hom m₂.hom),
          cast (congrArg F₁.obj he) (F₁.map m₁ x) = F₁.map m₂ x := by
        rintro _ rfl m₁ m₂ hm
        have : m₁ = m₂ := Functor.Elements.Hom.ext (eq_of_heq hm)
        rw [this]; rfl
      let m₁ : elMk e₁.obj (𝟙 e₁.obj.unop) ⟶
          (yoneda.map f.hom.unop).mapElements.obj (elMk e₂.obj (𝟙 e₂.obj.unop)) :=
        elHom f.hom (by change f.hom.unop ≫ 𝟙 e₁.obj.unop = 𝟙 e₂.obj.unop ≫ f.hom.unop; simp)
      let m₂ : (yoneda.map f.hom.unop).mapElements.obj (elMk e₂.obj (𝟙 e₂.obj.unop)) ⟶
          (yoneda.map f.hom.unop).mapElements.obj
            ((yoneda.map g.hom.unop).mapElements.obj (elMk e₃.obj (𝟙 e₃.obj.unop))) :=
        (yoneda.map f.hom.unop).mapElements.map (elHom g.hom (by
          change g.hom.unop ≫ 𝟙 e₂.obj.unop = 𝟙 e₃.obj.unop ≫ g.hom.unop; simp))
      exact (hcast _ heq _ (m₁ ≫ m₂) (heq_of_eq (by simp [m₁, m₂]))).trans
        (map_comp_apply F₁ m₁ m₂ x)
    exact hstep (a.eval e₁) (a.eval e₂) (a.naturality f) (a.eval e₃) (a.naturality g)
      (a.naturality (f ≫ g)) x

/-- `elHS` commutes strictly with substitution. -/
theorem elHS_substTm {Γ Δ : PshCtx.{u, v, w₁} B} (σ : Δ ⟶ Γ)
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) :
    elHS (substTm σ a) = substTy σ (elHS a) := rfl

/-- Forgetful map `𝒰^ω_f → 𝒰^ω` taking a fibrant type to its underlying presheaf type. -/
@[expose]
def forgetFib {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w₁} B}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} I Γ)) :
    PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ) where
  eval e := (u.eval e).ty
  naturality f := congrArg FibTy.ty (u.naturality f)

/-- Decoding `El(u)` of a fibrant-universe term `u : Tm Γ 𝒰^ω_f` (Section 3.2, lines 932–935). -/
abbrev elFib {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w₁} B}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} I Γ)) : PshTy.{u, v, w₁, w} Γ :=
  elHS (forgetFib u)

/-- `elFib` commutes strictly with substitution. -/
theorem elFib_substTm {I : InternalDeMorganAlgebra B} {Γ Δ : PshCtx.{u, v, w₁} B} (σ : Δ ⟶ Γ)
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} I Γ)) :
    elFib (substTm σ u) = substTy σ (elFib u) := rfl

/-- Encoding a small presheaf type `A : PshTy Γ` into `Tm Γ 𝒰^ω`. -/
@[expose]
def codeHS {Γ : PshCtx.{u, v, w₁} B} (A : PshTy.{u, v, w₁, w} Γ) :
    PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ) where
  eval e :=
    { obj := fun y ↦ A.obj (elemRestrict e y.val.op)
      map := fun {y₁ y₂} g ↦ A.map (elHom g.hom (by
        change Γ.map g.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
        rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
        exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val))
      map_id := fun y ↦ by
        have h : (elHom (𝟙 y : y ⟶ y).hom _ :
            elemRestrict e y.val.op ⟶ elemRestrict e y.val.op) = 𝟙 _ :=
          Functor.Elements.Hom.ext rfl
        exact (congrArg A.map h).trans (A.map_id _)
      map_comp := fun {y₁ y₂ y₃} f g ↦ by
        let m₁ : elemRestrict e y₁.val.op ⟶ elemRestrict e y₂.val.op := elHom f.hom (by
          change Γ.map f.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
          rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop f.hom, ← op_comp]
          exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) f.map_val)
        let m₂ : elemRestrict e y₂.val.op ⟶ elemRestrict e y₃.val.op := elHom g.hom (by
          change Γ.map g.hom (Γ.map y₂.val.op e.val) = Γ.map y₃.val.op e.val
          rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
          exact congrArg (fun k : y₃.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val)
        exact (congrArg A.map (Functor.Elements.Hom.ext rfl : _ = m₁ ≫ m₂)).trans
          (A.map_comp m₁ m₂) }
  naturality {e₁ e₂} h := by
    change substTy (yoneda.map h.hom.unop) _ = _
    refine CategoryTheory.Functor.ext (fun y ↦ ?_) fun y₁ y₂ g ↦ ?_
    · have heq : elemRestrict e₁ (y.val ≫ h.hom.unop).op = elemRestrict e₂ y.val.op := by
        refine el_ext_rfl ?_
        rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, h.map_val]
      exact congrArg A.obj heq
    · rw [substTy_map_eq]
      have heq₁ : elemRestrict e₁ (y₁.val ≫ h.hom.unop).op = elemRestrict e₂ y₁.val.op :=
        el_ext_rfl (by rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, h.map_val])
      have heq₂ : elemRestrict e₁ (y₂.val ≫ h.hom.unop).op = elemRestrict e₂ y₂.val.op :=
        el_ext_rfl (by rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, h.map_val])
      have hsq : ∀ {a₁ a₂ b₁ b₂ : Γ.Elements} (ha : a₁ = b₁) (hb : a₂ = b₂)
          (m₁ : a₁ ⟶ a₂) (m₂ : b₁ ⟶ b₂) (hm : HEq m₁.hom m₂.hom),
          A.map m₁ = eqToHom (congrArg A.obj ha) ≫ A.map m₂ ≫
            eqToHom (congrArg A.obj hb.symm) := by
        rintro a₁ a₂ _ _ rfl rfl m₁ m₂ hm
        have : m₁ = m₂ := Functor.Elements.Hom.ext (eq_of_heq hm)
        rw [this, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
      exact hsq heq₁ heq₂ _ _ (heq_of_eq rfl)

/-- Strict decoding-encoding identity `elHS (codeHS A) = A`. -/
theorem elHS_codeHS_eq {Γ : PshCtx.{u, v, w₁} B} (A : PshTy.{u, v, w₁, w} Γ) :
    elHS (codeHS A) = A := by
  refine CategoryTheory.Functor.ext (fun e ↦ ?_) fun e₁ e₂ f ↦ ?_
  · have heq : elemRestrict e (𝟙 e.obj.unop).op = e :=
      el_ext_rfl (by rw [op_id, map_id_apply])
    exact congrArg A.obj heq
  · refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
    have he₁ : elemRestrict e₁ (𝟙 e₁.obj.unop).op = e₁ :=
      el_ext_rfl (by rw [op_id, map_id_apply])
    have he₂ : elemRestrict e₂ (𝟙 e₂.obj.unop).op = e₂ :=
      el_ext_rfl (by rw [op_id, map_id_apply])
    have hstep : ∀ {a₁ a₂ b₁ b₂ : Γ.Elements} (ha : a₁ = b₁) (hb : a₂ = b₂)
        (m₁ : a₁ ⟶ a₂) (m₂ : b₁ ⟶ b₂) (hm : HEq m₁.hom m₂.hom) (y : A.obj a₁),
        cast (congrArg A.obj hb) (A.map m₁ y) = A.map m₂ (cast (congrArg A.obj ha) y) := by
      rintro a₁ a₂ _ _ rfl rfl m₁ m₂ hm y
      exact map_eq_of_hom_eq A (eq_of_heq hm) y
    have hEqMid : elemRestrict e₁ (𝟙 e₂.obj.unop ≫ f.hom.unop).op =
        elemRestrict e₂ (𝟙 e₂.obj.unop).op :=
      el_ext_rfl (by rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, f.map_val])
    have hcast_eq : ∀ {α β γ : Type w} (h1 : α = β) (h2 : β = γ) (y : α),
        cast h2 (cast h1 y) = cast (h1.trans h2) y := by
      rintro α _ _ rfl rfl y; rfl
    let x' : A.obj (elemRestrict e₁ (𝟙 e₁.obj.unop).op) := x
    have hres := hstep he₁ (hEqMid.trans he₂)
      (elHom f.hom (by
        change Γ.map f.hom (Γ.map (𝟙 e₁.obj.unop).op e₁.val) =
          Γ.map (𝟙 e₂.obj.unop ≫ f.hom.unop).op e₁.val
        rw [op_id, map_id_apply, Category.id_comp, Quiver.Hom.op_unop])) f (heq_of_eq rfl) x'
    have hinv : ∀ {α β : Type w} (h : α = β) (y : α) (z : β),
        cast h y = z → y = (ConcreteCategory.hom (eqToHom h.symm)) z := by
      rintro α _ rfl y z h; exact h
    have hEqApp : ∀ {α β : Type w} (h : α = β) (y : α),
        (ConcreteCategory.hom (eqToHom h)) y = cast h y := by
      rintro α _ rfl y; rfl
    change cast _ (A.map _ x') =
      (ConcreteCategory.hom (eqToHom (congrArg A.obj he₂).symm))
        (A.map f ((ConcreteCategory.hom (eqToHom (congrArg A.obj he₁))) x'))
    rw [hEqApp (congrArg A.obj he₁) x']
    refine hinv (congrArg A.obj he₂) _ _ ?_
    exact (hcast_eq _ _ _).trans hres

/-- Canonical isomorphism `elHS (codeHS A) ≅ A`. -/
@[expose]
def elHSCodeHSIso {Γ : PshCtx.{u, v, w₁} B} (A : PshTy.{u, v, w₁, w} Γ) :
    elHS (codeHS A) ≅ A where
  hom :=
    { app := fun e ↦ A.map (elHom (𝟙 e.obj) (by
        change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj.unop).op e.val) = e.val
        rw [op_id, map_id_apply, map_id_apply]) : elemRestrict e (𝟙 e.obj.unop).op ⟶ e)
      naturality := fun {e₁ e₂} f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        let x' : A.obj (elemRestrict e₁ (𝟙 e₁.obj.unop).op) := x
        have hstep : ∀ {a₁ a₂ b : Γ.Elements} (ha : a₁ = a₂)
            (m₁ : elemRestrict e₁ (𝟙 e₁.obj.unop).op ⟶ a₁) (m₂ : a₂ ⟶ b)
            (m₃ : elemRestrict e₁ (𝟙 e₁.obj.unop).op ⟶ b)
            (hm : m₁.hom ≫ (eqToHom ha).hom ≫ m₂.hom = m₃.hom),
            A.map m₂ (cast (congrArg A.obj ha) (A.map m₁ x')) = A.map m₃ x' := by
          rintro a₁ _ b rfl m₁ m₂ m₃ hm
          change A.map m₂ (A.map m₁ x') = A.map m₃ x'
          rw [← map_comp_apply A]
          exact map_eq_of_hom_eq A (by simpa using hm) x'
        have heq : elemRestrict e₁ (𝟙 e₂.obj.unop ≫ f.hom.unop).op =
            elemRestrict e₂ (𝟙 e₂.obj.unop).op :=
          el_ext_rfl (by rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, f.map_val])
        refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        exact hstep heq _ _ _ (by rw [el_eqToHom_hom heq]; simp) }
  inv :=
    { app := fun e ↦ A.map (homRestrict e (𝟙 e.obj.unop).op)
      naturality := fun {e₁ e₂} f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        have heq : elemRestrict e₁ (𝟙 e₂.obj.unop ≫ f.hom.unop).op =
            elemRestrict e₂ (𝟙 e₂.obj.unop).op :=
          el_ext_rfl (by rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, f.map_val])
        have hstep : ∀ {a₁ a₂ : Γ.Elements} (ha : a₁ = a₂)
            (m₁ : e₁ ⟶ a₁) (m₂ : e₁ ⟶ a₂) (hm : HEq m₁.hom m₂.hom),
            cast (congrArg A.obj ha) (A.map m₁ x) = A.map m₂ x := by
          rintro a₁ _ rfl m₁ m₂ hm
          exact map_eq_of_hom_eq A (eq_of_heq hm) x
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
          (congrArg (cast _) (map_comp_apply A _ _ _))
        exact (hstep heq _ _ (heq_of_eq (by simp [homRestrict_hom]))).symm }
  hom_inv_id := NatTrans.ext <| funext fun e ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      refine (map_comp_apply A _ _ _).symm.trans ?_
      refine (map_eq_of_hom_eq A (m₂ := 𝟙 _) (by simp [homRestrict_hom]) x).trans ?_
      exact map_id_apply A x
  inv_hom_id := NatTrans.ext <| funext fun e ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      refine (map_comp_apply A _ _ _).symm.trans ?_
      refine (map_eq_of_hom_eq A (m₂ := 𝟙 e) (by simp [homRestrict_hom]) x).trans ?_
      exact map_id_apply A x

/-- Pullback of `elHS a` along the Yoneda morphism associated to `e : Γ.Elements`. -/
@[expose]
def elHSPullback {Γ : PshCtx.{u, v, w₁} B} (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ))
    (e : Γ.Elements) : PshTy.{u, v, v, w} (yoneda.obj e.obj.unop) where
  obj y := (elHS a).obj (elemRestrict e y.val.op)
  map {y₁ y₂} g := (elHS a).map (elHom g.hom (by
    change Γ.map g.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
    rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
    exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val))
  map_id y := by
    have h : (elHom (𝟙 y : y ⟶ y).hom _ :
        elemRestrict e y.val.op ⟶ elemRestrict e y.val.op) = 𝟙 _ :=
      Functor.Elements.Hom.ext rfl
    exact (congrArg (elHS a).map h).trans ((elHS a).map_id _)
  map_comp {y₁ y₂ y₃} f g := by
    let m₁ : elemRestrict e y₁.val.op ⟶ elemRestrict e y₂.val.op := elHom f.hom (by
      change Γ.map f.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
      rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop f.hom, ← op_comp]
      exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) f.map_val)
    let m₂ : elemRestrict e y₂.val.op ⟶ elemRestrict e y₃.val.op := elHom g.hom (by
      change Γ.map g.hom (Γ.map y₂.val.op e.val) = Γ.map y₃.val.op e.val
      rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
      exact congrArg (fun k : y₃.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val)
    exact (congrArg (elHS a).map (Functor.Elements.Hom.ext rfl : _ = m₁ ≫ m₂)).trans
      ((elHS a).map_comp m₁ m₂)

/-- Canonical morphism `(yoneda.map y.val).mapElements.obj ⟨y.obj, 𝟙⟩ ⟶ y`. -/
@[expose]
def yonedaIdToElem {X : B} (y : (yoneda.obj X).Elements) :
    (yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop)) ⟶ y :=
  elHom (𝟙 y.obj) (by
    change 𝟙 y.obj.unop ≫ (𝟙 y.obj.unop ≫ y.val) = y.val
    simp)

/-- Canonical morphism `y ⟶ (yoneda.map y.val).mapElements.obj ⟨y.obj, 𝟙⟩`. -/
@[expose]
def yonedaElemToId {X : B} (y : (yoneda.obj X).Elements) :
    y ⟶ (yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop)) :=
  elHom (𝟙 y.obj) (by
    change 𝟙 y.obj.unop ≫ y.val = 𝟙 y.obj.unop ≫ y.val
    rfl)

/-- Underlying base morphism of `yonedaElemToId`. -/
theorem yonedaElemToId_hom {X : B} (y : (yoneda.obj X).Elements) :
    (yonedaElemToId y).hom = 𝟙 y.obj :=
  rfl

/-- Canonical isomorphism between `elHSPullback a e` and `a.eval e`. -/
def elHSPullbackIso {Γ : PshCtx.{u, v, w₁} B} (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ))
    (e : Γ.Elements) : elHSPullback a e ≅ a.eval e where
  hom :=
    { app := fun y ↦ TypeCat.ofHom fun x ↦
        (a.eval e).map (yonedaIdToElem y)
          (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
            F.obj (elMk y.obj (𝟙 y.obj.unop))) (a.naturality (homRestrict e y.val.op)).symm) x)
      naturality := fun {y₁ y₂} g ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        have hnat₁ := a.naturality (homRestrict e y₁.val.op)
        have hnat₂ := a.naturality (homRestrict e y₂.val.op)
        have hnatg := a.naturality (elHom g.hom (by
          change Γ.map g.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
          rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
          exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val) :
            elemRestrict e y₁.val.op ⟶ elemRestrict e y₂.val.op)
        have hstep : ∀ (F₀ : PshTy (yoneda.obj e.obj.unop))
            (F₁ : PshTy (yoneda.obj y₁.obj.unop)) (h₁ : substTy (yoneda.map y₁.val) F₀ = F₁)
            (F₂ : PshTy (yoneda.obj y₂.obj.unop)) (h₂ : substTy (yoneda.map y₂.val) F₀ = F₂)
            (hg : substTy (yoneda.map g.hom.unop) F₁ = F₂)
            (x : F₁.obj (elMk y₁.obj (𝟙 y₁.obj.unop))),
            F₀.map (yonedaIdToElem y₂)
              (cast (congrArg (fun F : PshTy (yoneda.obj y₂.obj.unop) ↦
                  F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) h₂.symm)
                (cast (congrArg (fun F : PshTy (yoneda.obj y₂.obj.unop) ↦
                    F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) hg)
                  (F₁.map (elHom g.hom (by
                    change g.hom.unop ≫ 𝟙 y₁.obj.unop = 𝟙 y₂.obj.unop ≫ g.hom.unop; simp)) x))) =
            F₀.map g (F₀.map (yonedaIdToElem y₁)
              (cast (congrArg (fun F : PshTy (yoneda.obj y₁.obj.unop) ↦
                  F.obj (elMk y₁.obj (𝟙 y₁.obj.unop))) h₁.symm) x)) := by
          rintro F₀ _ rfl _ rfl hg x
          have hE : (yoneda.map y₁.val).mapElements.obj
              ((yoneda.map g.hom.unop).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) =
              (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)) :=
            el_ext_rfl (by simpa using g.map_val)
          have hcast : ∀ (e' : (yoneda.obj e.obj.unop).Elements)
              (he : e' = (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)))
              (m₁ : (yoneda.map y₁.val).mapElements.obj (elMk y₁.obj (𝟙 y₁.obj.unop)) ⟶ e')
              (m₂ : (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)) ⟶ y₂)
              (m₃ : (yoneda.map y₁.val).mapElements.obj (elMk y₁.obj (𝟙 y₁.obj.unop)) ⟶ y₂)
              (hm3 : m₁.hom ≫ (eqToHom he).hom ≫ m₂.hom = m₃.hom),
              F₀.map m₂ (cast (congrArg F₀.obj he) (F₀.map m₁ x)) = F₀.map m₃ x := by
            rintro _ rfl m₁ m₂ m₃ hm3
            change F₀.map m₂ (F₀.map m₁ x) = F₀.map m₃ x
            rw [← map_comp_apply F₀]
            exact map_eq_of_hom_eq F₀ (by simpa using hm3) x
          rw [← map_comp_apply F₀]
          exact hcast _ hE _ _ _ (by
            rw [el_eqToHom_hom hE]
            simp [yonedaIdToElem])
        exact hstep (a.eval e) (a.eval (elemRestrict e y₁.val.op)) hnat₁
          (a.eval (elemRestrict e y₂.val.op)) hnat₂ hnatg x }
  inv :=
    { app := fun y ↦ TypeCat.ofHom fun x ↦
        cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) (a.naturality (homRestrict e y.val.op)))
          ((a.eval e).map (yonedaElemToId y) x)
      naturality := fun {y₁ y₂} g ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        have hnat₁ := a.naturality (homRestrict e y₁.val.op)
        have hnat₂ := a.naturality (homRestrict e y₂.val.op)
        have hnatg := a.naturality (elHom g.hom (by
          change Γ.map g.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
          rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
          exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val) :
            elemRestrict e y₁.val.op ⟶ elemRestrict e y₂.val.op)
        have hstep : ∀ (F₀ : PshTy (yoneda.obj e.obj.unop))
            (F₁ : PshTy (yoneda.obj y₁.obj.unop)) (h₁ : substTy (yoneda.map y₁.val) F₀ = F₁)
            (F₂ : PshTy (yoneda.obj y₂.obj.unop)) (h₂ : substTy (yoneda.map y₂.val) F₀ = F₂)
            (hg : substTy (yoneda.map g.hom.unop) F₁ = F₂)
            (x : F₀.obj y₁),
            cast (congrArg (fun F : PshTy (yoneda.obj y₂.obj.unop) ↦
                F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) h₂)
              (F₀.map (yonedaElemToId y₂) (F₀.map g x)) =
            cast (congrArg (fun F : PshTy (yoneda.obj y₂.obj.unop) ↦
                F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) hg)
              (F₁.map (elHom g.hom (by
                change g.hom.unop ≫ 𝟙 y₁.obj.unop = 𝟙 y₂.obj.unop ≫ g.hom.unop; simp))
                (cast (congrArg (fun F : PshTy (yoneda.obj y₁.obj.unop) ↦
                    F.obj (elMk y₁.obj (𝟙 y₁.obj.unop))) h₁)
                  (F₀.map (yonedaElemToId y₁) x))) := by
          rintro F₀ _ rfl _ rfl hg x
          have hE : (yoneda.map y₁.val).mapElements.obj
              ((yoneda.map g.hom.unop).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) =
              (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)) :=
            el_ext_rfl (by simpa using g.map_val)
          have hcast : ∀ (e' : (yoneda.obj e.obj.unop).Elements)
              (he : e' = (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)))
              (m₁ : y₁ ⟶ e')
              (m₂ : y₁ ⟶ (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)))
              (hm : m₁.hom ≫ (eqToHom he).hom = m₂.hom),
              cast (congrArg F₀.obj he) (F₀.map m₁ x) = F₀.map m₂ x := by
            rintro _ rfl m₁ m₂ hm
            exact map_eq_of_hom_eq F₀ (by simpa using hm) x
          change F₀.map (yonedaElemToId y₂) (F₀.map g x) =
            cast (congrArg F₀.obj hE)
              (F₀.map ((yoneda.map y₁.val).mapElements.map (elHom g.hom _))
                (F₀.map (yonedaElemToId y₁) x))
          rw [← map_comp_apply F₀, ← map_comp_apply F₀]
          exact (hcast _ hE _ _ (by
            rw [el_eqToHom_hom hE]
            simp [yonedaElemToId])).symm
        exact hstep (a.eval e) (a.eval (elemRestrict e y₁.val.op)) hnat₁
          (a.eval (elemRestrict e y₂.val.op)) hnat₂ hnatg x }
  hom_inv_id := NatTrans.ext <| funext fun y ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      have hstep : ∀ (F₀ : PshTy (yoneda.obj e.obj.unop))
          (F₁ : PshTy (yoneda.obj y.obj.unop)) (h : substTy (yoneda.map y.val) F₀ = F₁)
          (x : F₁.obj (elMk y.obj (𝟙 y.obj.unop))),
          cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
              F.obj (elMk y.obj (𝟙 y.obj.unop))) h)
            (F₀.map (yonedaElemToId y)
              (F₀.map (yonedaIdToElem y)
                (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
                  F.obj (elMk y.obj (𝟙 y.obj.unop))) h.symm) x))) = x := by
        rintro F₀ _ rfl x
        rw [← map_comp_apply F₀]
        have hid : yonedaIdToElem y ≫ yonedaElemToId y = 𝟙 _ :=
          Functor.Elements.Hom.ext (by simp [yonedaIdToElem, yonedaElemToId])
        rw [hid, map_id_apply]; rfl
      exact hstep (a.eval e) (a.eval (elemRestrict e y.val.op))
        (a.naturality (homRestrict e y.val.op)) x
  inv_hom_id := NatTrans.ext <| funext fun y ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      have hstep : ∀ (F₀ : PshTy (yoneda.obj e.obj.unop))
          (F₁ : PshTy (yoneda.obj y.obj.unop)) (h : substTy (yoneda.map y.val) F₀ = F₁)
          (x : F₀.obj y),
          F₀.map (yonedaIdToElem y)
            (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
                F.obj (elMk y.obj (𝟙 y.obj.unop))) h.symm)
              (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
                  F.obj (elMk y.obj (𝟙 y.obj.unop))) h)
                (F₀.map (yonedaElemToId y) x))) = x := by
        rintro F₀ _ rfl x
        change F₀.map (yonedaIdToElem y) (F₀.map (yonedaElemToId y) x) = x
        rw [← map_comp_apply F₀]
        have hid : yonedaElemToId y ≫ yonedaIdToElem y = 𝟙 y :=
          Functor.Elements.Hom.ext (by simp [yonedaIdToElem, yonedaElemToId])
        rw [hid, map_id_apply]
      exact hstep (a.eval e) (a.eval (elemRestrict e y.val.op))
        (a.naturality (homRestrict e y.val.op)) x

/-- Explicit formula for `(elHSPullbackIso a e).hom.app y`. -/
theorem elHSPullbackIso_hom_apply {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (e : Γ.Elements)
    (y : (yoneda.obj e.obj.unop).Elements) (x : (elHSPullback a e).obj y) :
    (elHSPullbackIso a e).hom.app y x =
      (a.eval e).map (yonedaIdToElem y)
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) (a.naturality (homRestrict e y.val.op)).symm) x) := by
  rfl

/-- Explicit formula for `(elHSPullbackIso a e).inv.app y`. -/
theorem elHSPullbackIso_inv_apply {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (e : Γ.Elements)
    (y : (yoneda.obj e.obj.unop).Elements) (x : (a.eval e).obj y) :
    (elHSPullbackIso a e).inv.app y x =
      cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
        F.obj (elMk y.obj (𝟙 y.obj.unop))) (a.naturality (homRestrict e y.val.op)))
        ((a.eval e).map (yonedaElemToId y) x) := by
  rfl

/-- Lift a `CtxPath` in `yoneda.obj e.obj.unop` to a `CtxPath` in `Γ` via `e : Γ.Elements`. -/
@[expose]
def liftYonedaPath {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w₁} B}
    (e : Γ.Elements) {X : Bᵒᵖ} (γ : CtxPath I (yoneda.obj e.obj.unop) X) : CtxPath I Γ X where
  atI f r := Γ.map (γ.atI f r).op e.val
  natural f g r := by
    have hnat : g.unop ≫ γ.atI f r = γ.atI (f ≫ g) (I.carrier.map g r) := γ.natural f g r
    change Γ.map g (Γ.map (γ.atI f r).op e.val) = _
    rw [← map_comp_apply Γ]
    have hg : (γ.atI f r).op ≫ g = (g.unop ≫ γ.atI f r).op := by
      rw [op_comp, Quiver.Hom.op_unop]
    rw [hg, hnat]

/-- Naturality of `(elHSPullbackIso a _).hom` along a morphism `h : e₁ ⟶ e₂` in `Γ.Elements`. -/
theorem elHSPullbackIso_hom_heq {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    (y : (yoneda.obj e₂.obj.unop).Elements)
    (x₁ : (elHSPullback a e₁).obj ((yoneda.map h.hom.unop).mapElements.obj y))
    (x₂ : (elHSPullback a e₂).obj y) (hx : HEq x₁ x₂) :
    HEq ((elHSPullbackIso a e₁).hom.app ((yoneda.map h.hom.unop).mapElements.obj y) x₁)
      ((elHSPullbackIso a e₂).hom.app y x₂) := by
  have hval : Γ.map (y.val ≫ h.hom.unop).op e₁.val = Γ.map y.val.op e₂.val := by
    rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, h.map_val]
  have hElem : elemRestrict e₁ (y.val ≫ h.hom.unop).op = elemRestrict e₂ y.val.op :=
    el_ext_rfl hval
  have hEvalEq : ∀ {v₁ v₂ : Γ.obj y.obj} (hv : v₁ = v₂),
      a.eval (elMk y.obj v₁) = a.eval (elMk y.obj v₂) := by
    rintro v₁ _ rfl; rfl
  have hstep : ∀ (F₁ : PshTy (yoneda.obj e₁.obj.unop)) (F₂ : PshTy (yoneda.obj e₂.obj.unop))
      (hF : substTy (yoneda.map h.hom.unop) F₁ = F₂)
      (Fy : PshTy (yoneda.obj y.obj.unop))
      (h₁ : substTy (yoneda.map (y.val ≫ h.hom.unop)) F₁ = Fy)
      (h₂ : substTy (yoneda.map y.val) F₂ = Fy)
      (x₁' : Fy.obj (elMk y.obj (𝟙 y.obj.unop)))
      (x₂' : Fy.obj (elMk y.obj (𝟙 y.obj.unop))) (hx' : x₁' = x₂'),
      HEq
        (F₁.map (yonedaIdToElem ((yoneda.map h.hom.unop).mapElements.obj y))
          (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
            F.obj (elMk y.obj (𝟙 y.obj.unop))) h₁.symm) x₁'))
        (F₂.map (yonedaIdToElem y)
          (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
            F.obj (elMk y.obj (𝟙 y.obj.unop))) h₂.symm) x₂')) := by
    rintro F₁ _ rfl _ rfl h₂ x₁' _ rfl
    have hE : (yoneda.map (y.val ≫ h.hom.unop)).mapElements.obj (elMk y.obj (𝟙 y.obj.unop)) =
        (yoneda.map h.hom.unop).mapElements.obj
          ((yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop))) :=
      el_ext_rfl (by simp)
    have hcast : ∀ (e' : (yoneda.obj e₁.obj.unop).Elements)
        (he : e' = (yoneda.map h.hom.unop).mapElements.obj
          ((yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop))))
        (m₁ : e' ⟶ (yoneda.map h.hom.unop).mapElements.obj y)
        (m₂ : (yoneda.map h.hom.unop).mapElements.obj
            ((yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop))) ⟶
          (yoneda.map h.hom.unop).mapElements.obj y)
        (hm : HEq m₁.hom m₂.hom) (z : F₁.obj e'),
        F₁.map m₁ z = F₁.map m₂ (cast (congrArg F₁.obj he) z) := by
      rintro _ rfl m₁ m₂ hm z
      exact map_eq_of_hom_eq F₁ (eq_of_heq hm) z
    exact heq_of_eq (hcast _ hE _ _ (heq_of_eq rfl) x₁')
  have h1 : substTy (yoneda.map (y.val ≫ h.hom.unop)) (a.eval e₁) =
      a.eval (elemRestrict e₂ y.val.op) :=
    (a.naturality (homRestrict e₁ (y.val ≫ h.hom.unop).op)).trans (hEvalEq hval)
  have hx' : cast (congrArg (fun e0 : Γ.Elements ↦ (elHS a).obj e0) hElem) x₁ = x₂ := by
    refine eq_of_heq ((?_ : HEq _ x₁).trans hx)
    have hc : ∀ {α β : Type w} (heq : α = β) (z : α), HEq (cast heq z) z := by
      rintro _ _ rfl _; rfl
    exact hc _ x₁
  have hres := hstep (a.eval e₁) (a.eval e₂) (a.naturality h)
    (a.eval (elemRestrict e₂ y.val.op)) h1 (a.naturality (homRestrict e₂ y.val.op))
    (cast (congrArg (fun e0 : Γ.Elements ↦ (elHS a).obj e0) hElem) x₁) x₂ hx'
  have hc2 : ∀ {v₁ v₂ : Γ.obj y.obj} (hv : v₁ = v₂)
      (hnat : substTy (yoneda.map (y.val ≫ h.hom.unop)) (a.eval e₁) = a.eval (elMk y.obj v₁))
      (z : (elHS a).obj (elMk y.obj v₁)),
      cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) hnat.symm) z =
        cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) (hnat.trans (hEvalEq hv)).symm)
          (cast (congrArg (fun e0 : Γ.Elements ↦ (elHS a).obj e0) (el_ext_rfl hv)) z) := by
    rintro v₁ _ rfl hnat z; rfl
  have hl : (a.eval e₁).map (yonedaIdToElem ((yoneda.map h.hom.unop).mapElements.obj y))
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop)))
            (a.naturality (homRestrict e₁ (y.val ≫ h.hom.unop).op)).symm) x₁) =
      (a.eval e₁).map (yonedaIdToElem ((yoneda.map h.hom.unop).mapElements.obj y))
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) h1.symm)
          (cast (congrArg (fun e0 : Γ.Elements ↦ (elHS a).obj e0) hElem) x₁)) :=
    congrArg _ (hc2 hval (a.naturality (homRestrict e₁ (y.val ≫ h.hom.unop).op)) x₁)
  exact (heq_of_eq hl).trans hres

/-- Naturality of `(elHSPullbackIso a _).inv` along a morphism `h : e₁ ⟶ e₂` in `Γ.Elements`. -/
theorem elHSPullbackIso_inv_heq {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    (y : (yoneda.obj e₂.obj.unop).Elements)
    (x₁ : (a.eval e₁).obj ((yoneda.map h.hom.unop).mapElements.obj y))
    (x₂ : (a.eval e₂).obj y) (hx : HEq x₁ x₂) :
    HEq ((elHSPullbackIso a e₁).inv.app ((yoneda.map h.hom.unop).mapElements.obj y) x₁)
      ((elHSPullbackIso a e₂).inv.app y x₂) := by
  have hval : Γ.map (y.val ≫ h.hom.unop).op e₁.val = Γ.map y.val.op e₂.val := by
    rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, h.map_val]
  have hEvalEq : ∀ {v₁ v₂ : Γ.obj y.obj} (hv : v₁ = v₂),
      a.eval (elMk y.obj v₁) = a.eval (elMk y.obj v₂) := by
    rintro v₁ _ rfl; rfl
  have hstep : ∀ (F₁ : PshTy (yoneda.obj e₁.obj.unop)) (F₂ : PshTy (yoneda.obj e₂.obj.unop))
      (hF : substTy (yoneda.map h.hom.unop) F₁ = F₂)
      (Fy : PshTy (yoneda.obj y.obj.unop))
      (h₁ : substTy (yoneda.map (y.val ≫ h.hom.unop)) F₁ = Fy)
      (h₂ : substTy (yoneda.map y.val) F₂ = Fy)
      (x₁' : F₁.obj ((yoneda.map h.hom.unop).mapElements.obj y))
      (x₂' : F₂.obj y) (hx' : HEq x₁' x₂'),
      HEq
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) h₁)
          (F₁.map (yonedaElemToId ((yoneda.map h.hom.unop).mapElements.obj y)) x₁'))
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) h₂)
          (F₂.map (yonedaElemToId y) x₂')) := by
    rintro F₁ _ rfl _ rfl h₂ x₁' x₂' hx'
    have hE : (yoneda.map (y.val ≫ h.hom.unop)).mapElements.obj (elMk y.obj (𝟙 y.obj.unop)) =
        (yoneda.map h.hom.unop).mapElements.obj
          ((yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop))) :=
      el_ext_rfl (by simp)
    have hx_eq : x₁' = x₂' := eq_of_heq hx'
    subst hx_eq
    have hcast : ∀ (e' : (yoneda.obj e₁.obj.unop).Elements)
        (he : e' = (yoneda.map h.hom.unop).mapElements.obj
          ((yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop))))
        (m₁ : (yoneda.map h.hom.unop).mapElements.obj y ⟶ e')
        (m₂ : (yoneda.map h.hom.unop).mapElements.obj y ⟶
          (yoneda.map h.hom.unop).mapElements.obj
            ((yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop))))
        (hm : HEq m₁.hom m₂.hom),
        F₁.map m₁ x₁' = cast (congrArg F₁.obj he.symm) (F₁.map m₂ x₁') := by
      rintro _ rfl m₁ m₂ hm
      exact map_eq_of_hom_eq F₁ (eq_of_heq hm) x₁'
    exact heq_of_eq (hcast _ hE _ _ (heq_of_eq rfl))
  have h1 : substTy (yoneda.map (y.val ≫ h.hom.unop)) (a.eval e₁) =
      a.eval (elemRestrict e₂ y.val.op) :=
    (a.naturality (homRestrict e₁ (y.val ≫ h.hom.unop).op)).trans (hEvalEq hval)
  have hres := hstep (a.eval e₁) (a.eval e₂) (a.naturality h)
    (a.eval (elemRestrict e₂ y.val.op)) h1 (a.naturality (homRestrict e₂ y.val.op)) x₁ x₂ hx
  have hc : ∀ {v₁ v₂ : Γ.obj y.obj} (hv : v₁ = v₂)
      (hnat : substTy (yoneda.map (y.val ≫ h.hom.unop)) (a.eval e₁) = a.eval (elMk y.obj v₁))
      (z : (substTy (yoneda.map (y.val ≫ h.hom.unop)) (a.eval e₁)).obj
        (elMk y.obj (𝟙 y.obj.unop))),
      HEq (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
            F.obj (elMk y.obj (𝟙 y.obj.unop))) hnat) z)
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
            F.obj (elMk y.obj (𝟙 y.obj.unop))) (hnat.trans (hEvalEq hv))) z) := by
    rintro v₁ _ rfl hnat z; rfl
  exact (hc hval (a.naturality (homRestrict e₁ (y.val ≫ h.hom.unop).op)) _).trans hres

/-- Pullback of a composition structure on `elHS a` to `elHSPullback a e`. -/
@[expose]
def pullCompToYoneda {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (c : CompStruct I Γ (elHS a))
    (e : Γ.Elements) : CompStruct I (yoneda.obj e.obj.unop) (elHSPullback a e) where
  comp {_X} γ φ u a₀ ha₀ :=
    c.comp (liftYonedaPath e γ) φ
      { atI := fun f r hf ↦ u.atI f r hf
        natural := fun f g r hf ↦ u.natural f g r hf }
      a₀ (fun f hf ↦ ha₀ f hf)
  comp_face {_X} γ φ u a₀ ha₀ {_Y} f hf :=
    c.comp_face (liftYonedaPath e γ) φ
      { atI := fun f' r hf' ↦ u.atI f' r hf'
        natural := fun f' g' r hf' ↦ u.natural f' g' r hf' }
      a₀ (fun f' hf' ↦ ha₀ f' hf') f hf
  comp_natural {_X _Y} γ φ u a₀ ha₀ h :=
    c.comp_natural (liftYonedaPath e γ) φ
      { atI := fun f' r hf' ↦ u.atI f' r hf'
        natural := fun f' g' r hf' ↦ u.natural f' g' r hf' }
      a₀ (fun f' hf' ↦ ha₀ f' hf') h

/-- Transport a composition structure on `elHS a` along `elHSPullbackIso a e`. -/
@[expose]
def transportCompFromPullback {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (c : CompStruct I Γ (elHS a))
    (e : Γ.Elements) : CompStruct I (yoneda.obj e.obj.unop) (a.eval e) where
  comp γ φ u a₀ ha₀ :=
    (elHSPullbackIso a e).hom.app _
      (c.comp (liftYonedaPath e γ) φ
        { atI := fun f r hf ↦ (elHSPullbackIso a e).inv.app _ (u.atI f r hf)
          natural := fun f g r hf ↦ by
            rw [← u.natural f g r hf]
            exact (NatTrans.naturality_apply (elHSPullbackIso a e).inv
              (γ.homComp f g r) (u.atI f r hf)).symm }
        ((elHSPullbackIso a e).inv.app _ a₀)
        (fun f hf ↦ (NatTrans.naturality_apply (elHSPullbackIso a e).inv (γ.homBot f) a₀).symm.trans
          (congrArg ((elHSPullbackIso a e).inv.app (γ.elem f _)) (ha₀ f hf))))
  comp_face {_X} γ φ u a₀ ha₀ {_Y} f hf :=
    ((NatTrans.naturality_apply (elHSPullbackIso a e).hom (γ.homTop f) _).symm.trans
      (congrArg ((elHSPullbackIso a e).hom.app (γ.elem f _))
        (c.comp_face (liftYonedaPath e γ) φ _ _ _ f hf))).trans
      (congrFun (congrArg TypeCat.Fun.toFun
        (congrArg ConcreteCategory.hom
          (congrArg (NatTrans.app · (γ.elem f _))
            (elHSPullbackIso a e).inv_hom_id))) _)
  comp_natural {_X _Y} γ φ u a₀ ha₀ h :=
    ((NatTrans.naturality_apply (elHSPullbackIso a e).hom (γ.homTopRestrict h) _).symm.trans
      (congrArg ((elHSPullbackIso a e).hom.app ((γ.restrict h).elem (𝟙 _Y) _))
        (c.comp_natural (liftYonedaPath e γ) φ _ _ _ h))).trans
      (congrArg ((elHSPullbackIso a e).hom.app ((γ.restrict h).elem (𝟙 _Y) _))
        (eq_of_heq (c.comp_congr rfl rfl (heq_of_eq (PartialLine.ext (by
          funext Z f r hf; rfl)))
          (heq_of_eq (NatTrans.naturality_apply (elHSPullbackIso a e).inv
            (γ.homBotRestrict h) a₀).symm) _ _)))

/-- Encoding rule `⟪a, c⟫ : Tm Γ 𝒰^ω_f` from `a : Tm Γ 𝒰^ω` and `c : Φ(Γ; El(a))`
(Section 3.2, lines 927–930). -/
@[expose]
noncomputable def codeFib {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (c : CompStruct I Γ (elHS a)) :
    PshTm Γ (fibUniverseTy.{u, v, w, w₁} I Γ) where
  eval e := ⟨a.eval e, transportCompFromPullback a c e⟩
  naturality {e₁ e₂} h := by
    apply FibTy.ext
    · exact a.naturality h
    · have hty : substTy (yoneda.map h.hom.unop) (a.eval e₁) = a.eval e₂ := a.naturality h
      have hstep : ∀ (F₁ : PshTy (yoneda.obj e₁.obj.unop))
          (F₂ : PshTy (yoneda.obj e₂.obj.unop)) (hF : substTy (yoneda.map h.hom.unop) F₁ = F₂)
          (c₁ : CompStruct I (yoneda.obj e₁.obj.unop) F₁)
          (c₂ : CompStruct I (yoneda.obj e₂.obj.unop) F₂),
          (∀ {X : Bᵒᵖ} (γ : CtxPath I (yoneda.obj e₂.obj.unop) X) (φ : I.facePresheaf.obj X)
            (u : PartialLine I (substTy (yoneda.map h.hom.unop) F₁) γ φ)
            (a₀ : (substTy (yoneda.map h.hom.unop) F₁).obj (γ.elem (𝟙 X) ⊥))
            (ha₀ : ∀ {Y : Bᵒᵖ} (f : X ⟶ Y) (hf : (I.faceSieve φ).arrows f.unop),
              (substTy (yoneda.map h.hom.unop) F₁).map (γ.homBot f) a₀ = u.atI f ⊥ hf),
            HEq ((substCompStruct (yoneda.map h.hom.unop) c₁).comp γ φ u a₀ ha₀)
              (c₂.comp γ φ (cast (by rw [hF]) u) (cast (by rw [hF]) a₀) (by
                cases hF; exact ha₀))) →
          HEq (substCompStruct (yoneda.map h.hom.unop) c₁) c₂ := by
        rintro F₁ _ rfl c₁ c₂ hcomp
        apply heq_of_eq
        apply CompStruct.ext
        funext X γ φ u a₀ ha₀
        exact eq_of_heq (hcomp γ φ u a₀ ha₀)
      refine hstep (a.eval e₁) (a.eval e₂) hty _ _ fun {X} γ φ u a₀ ha₀ ↦ ?_
      have hγ : liftYonedaPath e₁ (γ.postcomp (yoneda.map h.hom.unop)) = liftYonedaPath e₂ γ := by
        apply CtxPath.ext; funext Y f r
        change Γ.map (γ.atI f r ≫ h.hom.unop).op e₁.val = Γ.map (γ.atI f r).op e₂.val
        rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop, h.map_val]
      refine (heq_of_eq (substCompStruct_comp (yoneda.map h.hom.unop)
        (transportCompFromPullback a c e₁) γ φ u a₀ ha₀)).trans ?_
      dsimp only [transportCompFromPullback]
      refine elHSPullbackIso_hom_heq a h (γ.elem (𝟙 X) ⊤) _ _ ?_
      refine c.comp_congr hγ rfl ?_ ?_
        (fun f hf ↦ (NatTrans.naturality_apply (elHSPullbackIso a e₁).inv
            ((γ.postcomp (yoneda.map h.hom.unop)).homBot f) a₀).symm.trans
          (congrArg ((elHSPullbackIso a e₁).inv.app
            ((γ.postcomp (yoneda.map h.hom.unop)).elem f _)) (ha₀ f hf)))
        (fun f hf ↦ (NatTrans.naturality_apply (elHSPullbackIso a e₂).inv
            (γ.homBot f) (cast (by rw [hty]) a₀)).symm.trans
          (congrArg ((elHSPullbackIso a e₂).inv.app (γ.elem f _)) (by
            have hface : ∀ (F' : PshTy (yoneda.obj e₂.obj.unop))
                (hF' : substTy (yoneda.map h.hom.unop) (a.eval e₁) = F'),
                F'.map (γ.homBot f) (cast (by rw [hF']) a₀) =
                  (cast (by rw [hF']) u : PartialLine I F' γ φ).atI f _ hf := by
              rintro _ rfl; exact ha₀ f hf
            exact hface (a.eval e₂) hty)))
      · refine PartialLine.heq_of_atI_heq hγ rfl fun {Y} f r hf₁ hf₂ ↦ ?_
        refine elHSPullbackIso_inv_heq a h (γ.elem f r) _ _ ?_
        have hcast : ∀ (F' : PshTy (yoneda.obj e₂.obj.unop))
            (hF' : substTy (yoneda.map h.hom.unop) (a.eval e₁) = F')
            (u' : PartialLine I (substTy (yoneda.map h.hom.unop) (a.eval e₁)) γ φ),
            HEq (u'.atI f r hf₁) ((cast (by rw [hF']) u' : PartialLine I F' γ φ).atI f r hf₂) := by
          rintro _ rfl _; rfl
        exact hcast (a.eval e₂) hty u
      · refine elHSPullbackIso_inv_heq a h (γ.elem (𝟙 X) ⊥) _ _ ?_
        have hcast : ∀ (F' : PshTy (yoneda.obj e₂.obj.unop))
            (hF' : substTy (yoneda.map h.hom.unop) (a.eval e₁) = F')
            (x : (substTy (yoneda.map h.hom.unop) (a.eval e₁)).obj (γ.elem (𝟙 X) ⊥)),
            HEq x (cast (by rw [hF']) x : F'.obj (γ.elem (𝟙 X) ⊥)) := by
          rintro _ rfl _; rfl
        exact hcast (a.eval e₂) hty a₀

/-- Strict first projection law: `forgetFib ⟪a, c⟫ = a`. -/
@[simp]
theorem forgetFib_codeFib {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (c : CompStruct I Γ (elHS a)) :
    forgetFib (codeFib a c) = a := rfl

/-- Strict decoding law: `El ⟪a, c⟫ = El a`. -/
@[simp]
theorem elFib_codeFib {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (c : CompStruct I Γ (elHS a)) :
    elFib (codeFib a c) = elHS a := rfl

end Universes

/-! ### Composition Extraction `Comp(u)` on `Cube × D` (Section 3.2, Lines 922–941) -/

section ProductUniverseComp

variable {D : Type u} [Category.{v} D]

/-- The universal path `y(I, d) × 𝕀 ⟶ y(I.extend, d)` in `widehat(Cube × D)`. -/
@[expose]
def yonedaPath (D : Type u) [Category.{v} D] (I : Cube) (d : D) :
    CtxPath (productInterval D) (yoneda.obj (I.extend, d)) (op (I, d)) where
  atI f r := ((Cube.extHom f.unop.1 r.down, f.unop.2) : _ ⟶ (I.extend, d))
  natural f g r :=
    Prod.ext (Cube.comp_extHom g.unop.1 f.unop.1 r.down) rfl

/-- Classifying element `γ̃ ∈ Γ(I.extend, d)` of a path `γ : y(I, d) × 𝕀 ⟶ Γ`. -/
@[expose]
def classifyElem {Γ : PshCtx.{u, v, w₁} (Cube × D)} {X : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) Γ X) : Γ.Elements :=
  elMk (op (X.unop.1.extend, X.unop.2))
    (γ.atI (prodOpHom X.unop.1.proj (𝟙 X.unop.2))
      (ULift.up (FreeDeMorgan.gen X.unop.1.freshMem)))

/-- Every path `γ : y(I, d) × 𝕀 ⟶ Γ` factors strictly through `classifyElem γ`. -/
theorem liftYonedaPath_yonedaPath {Γ : PshCtx.{u, v, w₁} (Cube × D)} {X : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) Γ X) :
    liftYonedaPath (classifyElem γ) (yonedaPath D X.unop.1 X.unop.2) = γ := by
  apply CtxPath.ext
  funext Y f r
  refine (γ.natural (prodOpHom X.unop.1.proj (𝟙 X.unop.2))
    (prodOpHom (Cube.extHom f.unop.1 r.down) f.unop.2)
    (ULift.up (FreeDeMorgan.gen X.unop.1.freshMem))).trans ?_
  have h1 : prodOpHom X.unop.1.proj (𝟙 X.unop.2) ≫
      prodOpHom (Cube.extHom f.unop.1 r.down) f.unop.2 = f := by
    rw [prodOpHom_comp, Cube.extHom_comp_proj, Category.comp_id]
    rfl
  have h2 : (productInterval D).carrier.map (prodOpHom (Cube.extHom f.unop.1 r.down) f.unop.2)
      (ULift.up (FreeDeMorgan.gen X.unop.1.freshMem)) = r := by
    apply ULift.ext
    change FreeDeMorgan.subst (Cube.extHom f.unop.1 r.down).toFun
      (FreeDeMorgan.gen X.unop.1.freshMem) = r.down
    rw [FreeDeMorgan.subst_gen, Cube.extHom_freshMem]
  rw [h1, h2]

/-- Morphism `classifyElem γ ⟶ classifyElem (γ.restrict h)` in `Γ.Elements`. -/
@[expose]
def classifyRestrictHom {Γ : PshCtx.{u, v, w₁} (Cube × D)} {X Y : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) Γ X) (h : X ⟶ Y) :
    classifyElem γ ⟶ classifyElem (γ.restrict h) :=
  elHom (prodOpHom (Cube.mapExt h.unop.1) h.unop.2) (by
    refine (γ.natural (prodOpHom X.unop.1.proj (𝟙 X.unop.2))
      (prodOpHom (Cube.mapExt h.unop.1) h.unop.2)
      (ULift.up (FreeDeMorgan.gen X.unop.1.freshMem))).trans ?_
    have h1 : prodOpHom X.unop.1.proj (𝟙 X.unop.2) ≫
        prodOpHom (Cube.mapExt h.unop.1) h.unop.2 =
        h ≫ prodOpHom Y.unop.1.proj (𝟙 Y.unop.2) := by
      rw [prodOpHom_comp, Cube.mapExt_comp_proj, Category.comp_id]
      rw [← Category.id_comp h.unop.2]
      exact (prodOpHom_comp h.unop.1 h.unop.2 Y.unop.1.proj (𝟙 Y.unop.2)).symm
    have h2 : (productInterval D).carrier.map (prodOpHom (Cube.mapExt h.unop.1) h.unop.2)
        (ULift.up (FreeDeMorgan.gen X.unop.1.freshMem)) =
        ULift.up (FreeDeMorgan.gen Y.unop.1.freshMem) := by
      apply ULift.ext
      change FreeDeMorgan.subst (Cube.mapExt h.unop.1).toFun
        (FreeDeMorgan.gen X.unop.1.freshMem) = FreeDeMorgan.gen Y.unop.1.freshMem
      rw [FreeDeMorgan.subst_gen]
      exact Cube.mapExt_freshMem h.unop.1
    rw [h1, h2]; rfl)

/-- Compatibility of `yonedaPath` with restriction along `h : X ⟶ Y`. -/
theorem yonedaPath_restrict {X Y : (Cube × D)ᵒᵖ} (h : X ⟶ Y) :
    (yonedaPath D X.unop.1 X.unop.2).restrict h =
      (yonedaPath D Y.unop.1 Y.unop.2).postcomp
        (yoneda.map ((Cube.mapExt h.unop.1, h.unop.2) :
          (Y.unop.1.extend, Y.unop.2) ⟶ (X.unop.1.extend, X.unop.2))) := by
  apply CtxPath.ext
  funext Z f r
  exact Prod.ext (Cube.extHom_comp_mapExt f.unop.1 r.down h.unop.1).symm rfl

private def compFibLine {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ))
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (φ : (productInterval D).facePresheaf.obj X)
    (w : PartialLine (productInterval D) (elFib u) γ φ) :
    PartialLine (productInterval D) (elHSPullback (forgetFib u) (classifyElem γ))
      (yonedaPath D X.unop.1 X.unop.2) φ where
  atI f r hf :=
    cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
      p.elem f r) (liftYonedaPath_yonedaPath γ).symm)) (w.atI f r hf)
  natural f g r hf := by
    have hstep : ∀ (p₁ p₂ : CtxPath (productInterval D) Γ X) (hp : p₁ = p₂)
        (w' : PartialLine (productInterval D) (elFib u) p₂ φ),
        (elFib u).map (p₁.homComp f g r)
          (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
            p.elem f r) hp.symm)) (w'.atI f r hf)) =
        cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
          p.elem (f ≫ g) ((productInterval D).carrier.map g r)) hp.symm))
          (w'.atI (f ≫ g) ((productInterval D).carrier.map g r)
            (((productInterval D).faceSieve φ).downward_closed hf g.unop)) := by
      rintro p₁ _ rfl w'
      exact w'.natural f g r hf
    exact hstep (liftYonedaPath (classifyElem γ) (yonedaPath D X.unop.1 X.unop.2)) γ
      (liftYonedaPath_yonedaPath γ) w

private def compFibBase {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ))
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (a₀ : (elFib u).obj (γ.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot))) :
    (elHSPullback (forgetFib u) (classifyElem γ)).obj
      ((yonedaPath D X.unop.1 X.unop.2).elem (𝟙 X)
        (@Bot.bot _ ((productInterval D).algebra X).toBot)) :=
  cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
    p.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot))
    (liftYonedaPath_yonedaPath γ).symm)) a₀

private theorem compFibBase_face {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ))
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (φ : (productInterval D).facePresheaf.obj X)
    (w : PartialLine (productInterval D) (elFib u) γ φ)
    (a₀ : (elFib u).obj (γ.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot)))
    (ha₀ : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y) (hf : ((productInterval D).faceSieve φ).arrows f.unop),
      (elFib u).map (γ.homBot f) a₀ = w.atI f _ hf)
    {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y) (hf : ((productInterval D).faceSieve φ).arrows f.unop) :
    (elHSPullback (forgetFib u) (classifyElem γ)).map
        ((yonedaPath D X.unop.1 X.unop.2).homBot f) (compFibBase u γ a₀) =
      (compFibLine u γ φ w).atI f _ hf := by
  have hstep : ∀ (p₁ p₂ : CtxPath (productInterval D) Γ X) (hp : p₁ = p₂)
      (w' : PartialLine (productInterval D) (elFib u) p₂ φ)
      (b : (elFib u).obj (p₂.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot)))
      (hb : (elFib u).map (p₂.homBot f) b = w'.atI f _ hf),
      (elFib u).map (p₁.homBot f)
        (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
          p.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot)) hp.symm)) b) =
      cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
        p.elem f (@Bot.bot _ ((productInterval D).algebra _).toBot)) hp.symm))
        (w'.atI f _ hf) := by
    rintro p₁ _ rfl w' b hb
    exact hb
  exact hstep (liftYonedaPath (classifyElem γ) (yonedaPath D X.unop.1 X.unop.2)) γ
    (liftYonedaPath_yonedaPath γ) w a₀ (ha₀ f hf)

private def compFibLineE {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ))
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (φ : (productInterval D).facePresheaf.obj X)
    (w : PartialLine (productInterval D) (elFib u) γ φ) :
    PartialLine (productInterval D) (u.eval (classifyElem γ)).ty
      (yonedaPath D X.unop.1 X.unop.2) φ where
  atI f r hf :=
    (elHSPullbackIso (forgetFib u) (classifyElem γ)).hom.app
      ((yonedaPath D X.unop.1 X.unop.2).elem f r) ((compFibLine u γ φ w).atI f r hf)
  natural f g r hf := by
    have hnat := NatTrans.naturality_apply (elHSPullbackIso (forgetFib u) (classifyElem γ)).hom
      ((yonedaPath D X.unop.1 X.unop.2).homComp f g r) ((compFibLine u γ φ w).atI f r hf)
    exact hnat.symm.trans (congrArg _ ((compFibLine u γ φ w).natural f g r hf))

private def compFibBaseE {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ))
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (a₀ : (elFib u).obj (γ.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot))) :
    (u.eval (classifyElem γ)).ty.obj
      ((yonedaPath D X.unop.1 X.unop.2).elem (𝟙 X)
        (@Bot.bot _ ((productInterval D).algebra X).toBot)) :=
  (elHSPullbackIso (forgetFib u) (classifyElem γ)).hom.app _ (compFibBase u γ a₀)

private theorem compFibBaseE_face {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ))
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (φ : (productInterval D).facePresheaf.obj X)
    (w : PartialLine (productInterval D) (elFib u) γ φ)
    (a₀ : (elFib u).obj (γ.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot)))
    (ha₀ : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y) (hf : ((productInterval D).faceSieve φ).arrows f.unop),
      (elFib u).map (γ.homBot f) a₀ = w.atI f _ hf)
    {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y) (hf : ((productInterval D).faceSieve φ).arrows f.unop) :
    (u.eval (classifyElem γ)).ty.map ((yonedaPath D X.unop.1 X.unop.2).homBot f)
        (compFibBaseE u γ a₀) =
      (compFibLineE u γ φ w).atI f _ hf := by
  have hnat := NatTrans.naturality_apply (elHSPullbackIso (forgetFib u) (classifyElem γ)).hom
    ((yonedaPath D X.unop.1 X.unop.2).homBot f) (compFibBase u γ a₀)
  exact hnat.symm.trans (congrArg _ (compFibBase_face u γ φ w a₀ ha₀ f hf))

/-- Composition extraction `Comp(u) : Φ(Γ; El(u))` from `u : Tm Γ 𝒰^ω_f` on `Cube × D`
(Section 3.2, lines 937–940). -/
noncomputable def compFib {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ)) :
    CompStruct (productInterval D) Γ (elFib u) where
  comp {X} γ φ w a₀ ha₀ :=
    cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
        p.elem (𝟙 X) (@Top.top _ ((productInterval D).algebra X).toTop))
        (liftYonedaPath_yonedaPath γ)))
      ((elHSPullbackIso (forgetFib u) (classifyElem γ)).inv.app
        ((yonedaPath D X.unop.1 X.unop.2).elem (𝟙 X) _)
        ((u.eval (classifyElem γ)).comp.comp (yonedaPath D X.unop.1 X.unop.2) φ
          (compFibLineE u γ φ w) (compFibBaseE u γ a₀) (compFibBaseE_face u γ φ w a₀ ha₀)))
  comp_face {X} γ φ w a₀ ha₀ {Y} f hf := by
    let eγ := classifyElem γ
    let γY := yonedaPath D X.unop.1 X.unop.2
    have hγ := liftYonedaPath_yonedaPath γ
    have hnat_inv := NatTrans.naturality_apply (elHSPullbackIso (forgetFib u) eγ).inv
      (γY.homTop f)
      ((u.eval eγ).comp.comp γY φ (compFibLineE u γ φ w) (compFibBaseE u γ a₀)
        (compFibBaseE_face u γ φ w a₀ ha₀))
    have hface_e := (u.eval eγ).comp.comp_face γY φ (compFibLineE u γ φ w) (compFibBaseE u γ a₀)
      (compFibBaseE_face u γ φ w a₀ ha₀) f hf
    have hinv_hom : ∀ (y : (yoneda.obj eγ.obj.unop).Elements)
        (x : (elHSPullback (forgetFib u) eγ).obj y),
        (elHSPullbackIso (forgetFib u) eγ).inv.app y
          ((elHSPullbackIso (forgetFib u) eγ).hom.app y x) = x := fun y x ↦
      congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
        (congrArg (fun α : elHSPullback (forgetFib u) eγ ⟶ elHSPullback (forgetFib u) eγ ↦
          α.app y) (elHSPullbackIso (forgetFib u) eγ).hom_inv_id))) x
    have hface : (elHSPullback (forgetFib u) eγ).map (γY.homTop f)
        ((elHSPullbackIso (forgetFib u) eγ).inv.app (γY.elem (𝟙 X) _)
          ((u.eval eγ).comp.comp γY φ (compFibLineE u γ φ w) (compFibBaseE u γ a₀)
            (compFibBaseE_face u γ φ w a₀ ha₀))) =
        (compFibLine u γ φ w).atI f _ hf :=
      (hnat_inv.symm.trans
        (congrArg ((elHSPullbackIso (forgetFib u) eγ).inv.app (γY.elem f _)) hface_e)).trans
        (hinv_hom _ _)
    have hstep : ∀ (p₁ p₂ : CtxPath (productInterval D) Γ X) (hp : p₁ = p₂)
        (x : (elFib u).obj (p₁.elem (𝟙 X) (@Top.top _ ((productInterval D).algebra X).toTop)))
        (y : (elFib u).obj (p₂.elem f (@Top.top _ ((productInterval D).algebra Y).toTop))),
        (elFib u).map (p₁.homTop f) x =
          cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
            p.elem f (@Top.top _ ((productInterval D).algebra Y).toTop)) hp.symm)) y →
        (elFib u).map (p₂.homTop f)
          (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
            p.elem (𝟙 X) (@Top.top _ ((productInterval D).algebra X).toTop)) hp)) x) = y := by
      rintro p₁ _ rfl x y h; exact h
    exact hstep (liftYonedaPath eγ γY) γ hγ _ (w.atI f _ hf) hface
  comp_natural {X Y} γ φ w a₀ ha₀ h := by
    let eγ := classifyElem γ
    let eγ' := classifyElem (γ.restrict h)
    let mh : eγ ⟶ eγ' := classifyRestrictHom γ h
    let γY := yonedaPath D X.unop.1 X.unop.2
    let γY' := yonedaPath D Y.unop.1 Y.unop.2
    have hγ := liftYonedaPath_yonedaPath γ
    have hnat_u : substFibTy (yoneda.map mh.hom.unop) (u.eval eγ) = u.eval eγ' :=
      u.naturality mh
    let wE := compFibLineE u γ φ w
    let bE := compFibBaseE u γ a₀
    let hbE : ∀ {Z : (Cube × D)ᵒᵖ} (f : op (X.unop.1, X.unop.2) ⟶ Z)
        (hf : ((productInterval D).faceSieve φ).arrows f.unop),
        (u.eval eγ).ty.map (γY.homBot f) bE = wE.atI f _ hf :=
      fun {Z} f hf ↦ compFibBaseE_face u γ φ w a₀ ha₀ f hf
    let wE' := compFibLineE u (γ.restrict h) ((productInterval D).facePresheaf.map h φ)
      (w.restrict h)
    let bE' := compFibBaseE u (γ.restrict h) ((elFib u).map (γ.homBotRestrict h) a₀)
    let hbE' : ∀ {Z : (Cube × D)ᵒᵖ} (f : op (Y.unop.1, Y.unop.2) ⟶ Z)
        (hf : ((productInterval D).faceSieve
          ((productInterval D).facePresheaf.map h φ)).arrows f.unop),
        (u.eval eγ').ty.map (γY'.homBot f) bE' = wE'.atI f _ hf :=
      fun {Z} f hf ↦ compFibBaseE_face u (γ.restrict h) ((productInterval D).facePresheaf.map h φ)
        (w.restrict h) ((elFib u).map (γ.homBotRestrict h) a₀)
        (fun {W} f' hf' ↦ by
          refine ((map_comp_apply (elFib u) _ _ _).symm.trans ?_).trans (ha₀ (h ≫ f') hf')
          exact map_eq_of_hom_eq (elFib u)
            (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) a₀)
        f hf
    have hnat_comp := (u.eval eγ).comp.comp_natural γY φ wE bE hbE h
    have hpath_eq : γY.restrict h = γY'.postcomp (yoneda.map mh.hom.unop) :=
      yonedaPath_restrict h
    refine eq_of_heq ?_
    have hcast_eq : ∀ {α β : Type w} (heq : α = β) (x : α), HEq (cast heq x) x := by
      rintro α _ rfl x; rfl
    have hstep1 : HEq
        ((elFib u).map (γ.homTopRestrict h)
          (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
            p.elem (𝟙 X) (@Top.top _ ((productInterval D).algebra X).toTop)) hγ))
            ((elHSPullbackIso (forgetFib u) eγ).inv.app (γY.elem (𝟙 X) _)
              ((u.eval eγ).comp.comp γY φ wE bE hbE))))
        ((elHSPullbackIso (forgetFib u) eγ).inv.app ((γY.restrict h).elem (𝟙 Y) _)
          ((u.eval eγ).ty.map (γY.homTopRestrict h) ((u.eval eγ).comp.comp γY φ wE bE hbE))) := by
      have hm : ∀ (p₁ p₂ : CtxPath (productInterval D) Γ X) (hp : p₁ = p₂)
          (x : (elFib u).obj (p₁.elem (𝟙 X) (@Top.top _ ((productInterval D).algebra X).toTop))),
          HEq ((elFib u).map (p₂.homTopRestrict h)
              (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
                p.elem (𝟙 X) (@Top.top _ ((productInterval D).algebra X).toTop)) hp)) x))
            ((elFib u).map (p₁.homTopRestrict h) x) := by
        rintro p₁ _ rfl x; rfl
      refine (hm (liftYonedaPath eγ γY) γ hγ _).trans (heq_of_eq ?_)
      exact (NatTrans.naturality_apply (elHSPullbackIso (forgetFib u) eγ).inv
        (γY.homTopRestrict h) _).symm
    refine hstep1.trans ?_
    refine (heq_of_eq (congrArg
      ((elHSPullbackIso (forgetFib u) eγ).inv.app ((γY.restrict h).elem (𝟙 Y) _))
      hnat_comp)).trans ?_
    refine (?_ : HEq _ ((elHSPullbackIso (forgetFib u) eγ').inv.app (γY'.elem (𝟙 Y) _)
      ((u.eval eγ').comp.comp γY' ((productInterval D).facePresheaf.map h φ) wE' bE' hbE'))).trans
        (hcast_eq _ _).symm
    let wP : PartialLine (productInterval D) (u.eval eγ).ty
        (γY'.postcomp (yoneda.map mh.hom.unop)) ((productInterval D).facePresheaf.map h φ) :=
      { atI := fun {Z} f r hf ↦
          (elHSPullbackIso (forgetFib u) eγ).hom.app
            ((yoneda.map mh.hom.unop).mapElements.obj (γY'.elem f r))
            (cast (congrArg (elFib u).obj (by
              have : (liftYonedaPath eγ (γY'.postcomp (yoneda.map mh.hom.unop))).elem f r =
                  (γ.restrict h).elem f r := by
                have hlp : liftYonedaPath eγ (γY'.postcomp (yoneda.map mh.hom.unop)) =
                    γ.restrict h := by
                  rw [← hpath_eq]
                  have : liftYonedaPath eγ (γY.restrict h) = (liftYonedaPath eγ γY).restrict h :=
                    rfl
                  rw [this, hγ]
                exact congrArg (fun p : CtxPath (productInterval D) Γ Y ↦ p.elem f r) hlp
              exact this.symm)) ((w.restrict h).atI f r hf))
        natural := fun {Z W} f g r hf ↦ by
          have hlp : liftYonedaPath eγ (γY'.postcomp (yoneda.map mh.hom.unop)) = γ.restrict h := by
            rw [← hpath_eq]
            exact congrArg (fun p : CtxPath (productInterval D) Γ X ↦ p.restrict h) hγ
          have hnat := NatTrans.naturality_apply (elHSPullbackIso (forgetFib u) eγ).hom
            ((γY'.postcomp (yoneda.map mh.hom.unop)).homComp f g r)
            (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ Y ↦
              p.elem f r) hlp.symm)) ((w.restrict h).atI f r hf))
          refine hnat.symm.trans (congrArg ((elHSPullbackIso (forgetFib u) eγ).hom.app
            ((yoneda.map mh.hom.unop).mapElements.obj
              (γY'.elem (f ≫ g) ((productInterval D).carrier.map g r)))) ?_)
          have hstep_n : ∀ (p₁ p₂ : CtxPath (productInterval D) Γ Y) (hp : p₁ = p₂)
              (w' : PartialLine (productInterval D) (elFib u) p₂
                ((productInterval D).facePresheaf.map h φ)),
              (elFib u).map (p₁.homComp f g r)
                (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ Y ↦
                  p.elem f r) hp.symm)) (w'.atI f r hf)) =
              cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ Y ↦
                p.elem (f ≫ g) ((productInterval D).carrier.map g r)) hp.symm))
                (w'.atI (f ≫ g) ((productInterval D).carrier.map g r)
                  (((productInterval D).faceSieve
                    ((productInterval D).facePresheaf.map h φ)).downward_closed hf g.unop)) := by
            rintro p₁ _ rfl w'; exact w'.natural f g r hf
          exact hstep_n _ (γ.restrict h) hlp (w.restrict h) }
    have hlp : liftYonedaPath eγ (γY'.postcomp (yoneda.map mh.hom.unop)) = γ.restrict h := by
      rw [← hpath_eq]
      exact congrArg (fun p : CtxPath (productInterval D) Γ X ↦ p.restrict h) hγ
    let bP : (u.eval eγ).ty.obj ((γY'.postcomp (yoneda.map mh.hom.unop)).elem (𝟙 Y) _) :=
      (elHSPullbackIso (forgetFib u) eγ).hom.app
        ((yoneda.map mh.hom.unop).mapElements.obj (γY'.elem (𝟙 Y) _))
        (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ Y ↦
          p.elem (𝟙 Y) (@Bot.bot _ ((productInterval D).algebra Y).toBot)) hlp.symm))
          ((elFib u).map (γ.homBotRestrict h) a₀))
    have hbP : ∀ {Z} (f : Y ⟶ Z)
        (hf : ((productInterval D).faceSieve
          ((productInterval D).facePresheaf.map h φ)).arrows f.unop),
        (u.eval eγ).ty.map ((γY'.postcomp (yoneda.map mh.hom.unop)).homBot f) bP =
          wP.atI f _ hf := fun {Z} f hf ↦ by
      have hnat := NatTrans.naturality_apply (elHSPullbackIso (forgetFib u) eγ).hom
        ((γY'.postcomp (yoneda.map mh.hom.unop)).homBot f)
        (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ Y ↦
          p.elem (𝟙 Y) (@Bot.bot _ ((productInterval D).algebra Y).toBot)) hlp.symm))
          ((elFib u).map (γ.homBotRestrict h) a₀))
      refine hnat.symm.trans (congrArg ((elHSPullbackIso (forgetFib u) eγ).hom.app
        ((yoneda.map mh.hom.unop).mapElements.obj (γY'.elem f _))) ?_)
      have hstep_b : ∀ (p₁ p₂ : CtxPath (productInterval D) Γ Y) (hp : p₁ = p₂)
          (w' : PartialLine (productInterval D) (elFib u) p₂
            ((productInterval D).facePresheaf.map h φ))
          (b : (elFib u).obj (p₂.elem (𝟙 Y) (@Bot.bot _ ((productInterval D).algebra Y).toBot)))
          (hb : (elFib u).map (p₂.homBot f) b = w'.atI f _ hf),
          (elFib u).map (p₁.homBot f)
            (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ Y ↦
              p.elem (𝟙 Y) (@Bot.bot _ ((productInterval D).algebra Y).toBot)) hp.symm)) b) =
          cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ Y ↦
            p.elem f (@Bot.bot _ ((productInterval D).algebra Z).toBot)) hp.symm))
            (w'.atI f _ hf) := by
        rintro p₁ _ rfl w' b hb; exact hb
      refine hstep_b _ (γ.restrict h) hlp (w.restrict h) ((elFib u).map (γ.homBotRestrict h) a₀) ?_
      refine ((map_comp_apply (elFib u) _ _ _).symm.trans ?_).trans (ha₀ (h ≫ f) hf)
      exact map_eq_of_hom_eq (elFib u)
        (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) a₀
    have hshift : HEq
        ((elHSPullbackIso (forgetFib u) eγ).inv.app ((γY.restrict h).elem (𝟙 Y) _)
          ((u.eval eγ).comp.comp (γY.restrict h) ((productInterval D).facePresheaf.map h φ)
            (wE.restrict h) ((u.eval eγ).ty.map (γY.homBotRestrict h) bE)
            (fun {Z} f hf ↦ ((map_comp_apply (u.eval eγ).ty _ _ _).symm.trans
              (map_eq_of_hom_eq (u.eval eγ).ty rfl bE)).trans
              (hbE (h ≫ f) hf))))
        ((elHSPullbackIso (forgetFib u) eγ).inv.app
          ((yoneda.map mh.hom.unop).mapElements.obj (γY'.elem (𝟙 Y) _))
          ((u.eval eγ).comp.comp (γY'.postcomp (yoneda.map mh.hom.unop))
            ((productInterval D).facePresheaf.map h φ) wP bP hbP)) := by
      have hcongr : ∀ (q₁ q₂ : CtxPath (productInterval D) (yoneda.obj eγ.obj.unop) Y)
          (hq : q₁ = q₂)
          (ul₁ : PartialLine (productInterval D) (u.eval eγ).ty q₁
            ((productInterval D).facePresheaf.map h φ))
          (ul₂ : PartialLine (productInterval D) (u.eval eγ).ty q₂
            ((productInterval D).facePresheaf.map h φ)) (hul : HEq ul₁ ul₂)
          (b₁ : (u.eval eγ).ty.obj (q₁.elem (𝟙 Y) _))
          (b₂ : (u.eval eγ).ty.obj (q₂.elem (𝟙 Y) _)) (hb : HEq b₁ b₂)
          (hb₁ : ∀ {Z} (f : Y ⟶ Z)
            (hf : ((productInterval D).faceSieve
              ((productInterval D).facePresheaf.map h φ)).arrows f.unop),
            (u.eval eγ).ty.map (q₁.homBot f) b₁ = ul₁.atI f _ hf)
          (hb₂ : ∀ {Z} (f : Y ⟶ Z)
            (hf : ((productInterval D).faceSieve
              ((productInterval D).facePresheaf.map h φ)).arrows f.unop),
            (u.eval eγ).ty.map (q₂.homBot f) b₂ = ul₂.atI f _ hf),
          HEq ((elHSPullbackIso (forgetFib u) eγ).inv.app (q₁.elem (𝟙 Y) _)
              ((u.eval eγ).comp.comp q₁ _ ul₁ b₁ hb₁))
            ((elHSPullbackIso (forgetFib u) eγ).inv.app (q₂.elem (𝟙 Y) _)
              ((u.eval eγ).comp.comp q₂ _ ul₂ b₂ hb₂)) := by
        rintro q₁ _ rfl ul₁ _ rfl b₁ _ rfl _ _; rfl
      refine hcongr (γY.restrict h)
        (γY'.postcomp (yoneda.map mh.hom.unop)) hpath_eq _ _ ?_ _ _ ?_ _ _
      · refine PartialLine.heq_of_atI_heq hpath_eq rfl fun {Z} f r hf₁ hf₂ ↦ ?_
        have hstep_at : ∀ (q₁ q₂ : CtxPath (productInterval D) (yoneda.obj eγ.obj.unop) Y)
            (hq : q₁ = q₂)
            (y₁ : (elHSPullback (forgetFib u) eγ).obj (q₁.elem f r))
            (y₂ : (elHSPullback (forgetFib u) eγ).obj (q₂.elem f r)) (hy : HEq y₁ y₂),
            HEq ((elHSPullbackIso (forgetFib u) eγ).hom.app (q₁.elem f r) y₁)
              ((elHSPullbackIso (forgetFib u) eγ).hom.app (q₂.elem f r) y₂) := by
          rintro q₁ _ rfl y₁ _ rfl; rfl
        exact hstep_at (γY.restrict h) (γY'.postcomp (yoneda.map mh.hom.unop)) hpath_eq _ _
          ((hcast_eq _ _).trans (hcast_eq _ _).symm)
      · have hbn : HEq ((u.eval eγ).ty.map (γY.homBotRestrict h) bE)
            ((elHSPullbackIso (forgetFib u) eγ).hom.app ((γY.restrict h).elem (𝟙 Y) _)
              ((elFib u).map ((liftYonedaPath eγ γY).homBotRestrict h)
                (compFibBase u γ a₀))) :=
          heq_of_eq (NatTrans.naturality_apply (elHSPullbackIso (forgetFib u) eγ).hom
            (γY.homBotRestrict h) (compFibBase u γ a₀)).symm
        refine hbn.trans ?_
        have hq : ∀ (q₁ q₂ : CtxPath (productInterval D) (yoneda.obj eγ.obj.unop) Y)
            (hq : q₁ = q₂)
            (y₁ : (elHSPullback (forgetFib u) eγ).obj
              (q₁.elem (𝟙 Y) (@Bot.bot _ ((productInterval D).algebra Y).toBot)))
            (y₂ : (elHSPullback (forgetFib u) eγ).obj
              (q₂.elem (𝟙 Y) (@Bot.bot _ ((productInterval D).algebra Y).toBot))) (hy : HEq y₁ y₂),
            HEq ((elHSPullbackIso (forgetFib u) eγ).hom.app
                (q₁.elem (𝟙 Y) (@Bot.bot _ ((productInterval D).algebra Y).toBot)) y₁)
              ((elHSPullbackIso (forgetFib u) eγ).hom.app
                (q₂.elem (𝟙 Y) (@Bot.bot _ ((productInterval D).algebra Y).toBot)) y₂) := by
          rintro q₁ _ rfl y₁ _ rfl; rfl
        refine hq (γY.restrict h) (γY'.postcomp (yoneda.map mh.hom.unop)) hpath_eq _ _ ?_
        have hm : ∀ (p₁ p₂ : CtxPath (productInterval D) Γ X) (hp : p₁ = p₂)
            (b : (elFib u).obj (p₂.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot))),
            HEq ((elFib u).map (p₁.homBotRestrict h)
                (cast (congrArg (elFib u).obj (congrArg (fun p : CtxPath (productInterval D) Γ X ↦
                  p.elem (𝟙 X) (@Bot.bot _ ((productInterval D).algebra X).toBot)) hp.symm)) b))
              ((elFib u).map (p₂.homBotRestrict h) b) := by
          rintro p₁ _ rfl b; rfl
        exact (hm (liftYonedaPath eγ γY) γ hγ a₀).trans (hcast_eq _ _).symm
    refine hshift.trans (elHSPullbackIso_inv_heq (forgetFib u) mh (γY'.elem (𝟙 Y) _) _ _ ?_)
    have hstep2 : ∀ (A₁ : FibTy (productInterval D) (yoneda.obj eγ.obj.unop))
        (A₂ : FibTy (productInterval D) (yoneda.obj eγ'.obj.unop))
        (hA : substFibTy (yoneda.map mh.hom.unop) A₁ = A₂)
        (ul₁ : PartialLine (productInterval D) A₁.ty (γY'.postcomp (yoneda.map mh.hom.unop))
          ((productInterval D).facePresheaf.map h φ))
        (ul₂ : PartialLine (productInterval D) A₂.ty γY'
          ((productInterval D).facePresheaf.map h φ))
        (hul : ∀ {Z} (f : Y ⟶ Z) (r : (productInterval D).carrier.obj Z)
          (hf : ((productInterval D).faceSieve
            ((productInterval D).facePresheaf.map h φ)).arrows f.unop),
          HEq (ul₁.atI f r hf) (ul₂.atI f r hf))
        (b₁ : A₁.ty.obj ((γY'.postcomp (yoneda.map mh.hom.unop)).elem (𝟙 Y) _))
        (b₂ : A₂.ty.obj (γY'.elem (𝟙 Y) _)) (hb : HEq b₁ b₂)
        (hb₁ : ∀ {Z} (f : Y ⟶ Z)
          (hf : ((productInterval D).faceSieve
            ((productInterval D).facePresheaf.map h φ)).arrows f.unop),
          A₁.ty.map ((γY'.postcomp (yoneda.map mh.hom.unop)).homBot f) b₁ = ul₁.atI f _ hf)
        (hb₂ : ∀ {Z} (f : Y ⟶ Z)
          (hf : ((productInterval D).faceSieve
            ((productInterval D).facePresheaf.map h φ)).arrows f.unop),
          A₂.ty.map (γY'.homBot f) b₂ = ul₂.atI f _ hf),
        HEq (A₁.comp.comp (γY'.postcomp (yoneda.map mh.hom.unop)) _ ul₁ b₁ hb₁)
          (A₂.comp.comp γY' _ ul₂ b₂ hb₂) := by
      rintro A₁ _ rfl ul₁ ul₂ hul b₁ b₂ hb hb₁ hb₂
      have hu_eq : ul₁ = { atI := fun f r hf ↦ ul₂.atI f r hf
                           natural := fun f g r hf ↦ ul₂.natural f g r hf } := by
        apply PartialLine.ext; funext Z f r hf; exact eq_of_heq (hul f r hf)
      have hb_eq : b₁ = b₂ := eq_of_heq hb
      subst hu_eq; subst hb_eq; rfl
    refine hstep2 (u.eval eγ) (u.eval eγ') hnat_u wP wE' (fun {Z} f r hf ↦ ?_) bP bE' ?_ hbP hbE'
    · refine elHSPullbackIso_hom_heq (forgetFib u) mh (γY'.elem f r) _ _ ?_
      exact (hcast_eq _ _).trans (hcast_eq _ _).symm
    · refine elHSPullbackIso_hom_heq (forgetFib u) mh (γY'.elem (𝟙 Y) _) _ _ ?_
      exact (hcast_eq _ _).trans (hcast_eq _ _).symm

/-- Strict `β`-law for `𝒰^ω_f`: `Comp ⟪a, c⟫ = c` (Section 3.2, lines 926–941). -/
@[simp]
theorem compFib_codeFib {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ))
    (c : CompStruct (productInterval D) Γ (elHS a)) :
    compFib (codeFib a c) = c := by
  apply CompStruct.ext
  funext X γ φ w a₀ ha₀
  have hγ := liftYonedaPath_yonedaPath γ
  have hinv : ∀ (e : Γ.Elements) (y : (yoneda.obj e.obj.unop).Elements)
      (x : (elHSPullback a e).obj y),
      (elHSPullbackIso a e).inv.app y ((elHSPullbackIso a e).hom.app y x) = x := fun e y x ↦
    congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (congrArg (NatTrans.app · y) (elHSPullbackIso a e).hom_inv_id))) x
  refine eq_of_heq ?_
  have hcast_eq : ∀ {α β : Type w} (heq : α = β) (x : α), HEq (cast heq x) x := by
    rintro α _ rfl x; rfl
  refine (hcast_eq _ _).trans ((heq_of_eq (hinv (classifyElem γ)
    ((yonedaPath D X.unop.1 X.unop.2).elem (𝟙 X) _) _)).trans (c.comp_congr hγ rfl ?_ ?_
      (fun f hf ↦ (NatTrans.naturality_apply (elHSPullbackIso a (classifyElem γ)).inv
          ((yonedaPath D X.unop.1 X.unop.2).homBot f)
          (compFibBaseE (codeFib a c) γ a₀)).symm.trans
        (congrArg ((elHSPullbackIso a (classifyElem γ)).inv.app
          ((yonedaPath D X.unop.1 X.unop.2).elem f _))
          (compFibBaseE_face (codeFib a c) γ φ w a₀ ha₀ f hf)))
      ha₀))
  · refine PartialLine.heq_of_atI_heq hγ rfl fun {Y} f r hf₁ hf₂ ↦ ?_
    exact (heq_of_eq (hinv (classifyElem γ)
      ((yonedaPath D X.unop.1 X.unop.2).elem f r) _)).trans (hcast_eq _ _)
  · exact (heq_of_eq (hinv (classifyElem γ)
      ((yonedaPath D X.unop.1 X.unop.2).elem (𝟙 X) _) _)).trans (hcast_eq _ _)

private theorem elHSPullbackIso_hom_subst_eq {Γ Δ : PshCtx.{u, v, w₁} (Cube × D)} (σ : Δ ⟶ Γ)
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (e : Δ.Elements)
    (y : (yoneda.obj e.obj.unop).Elements)
    (x₁ : (elHSPullback (substTm σ a) e).obj y)
    (x₂ : (elHSPullback a (σ.mapElements.obj e)).obj y) (hx : HEq x₁ x₂) :
    (elHSPullbackIso (substTm σ a) e).hom.app y x₁ =
      (elHSPullbackIso a (σ.mapElements.obj e)).hom.app y x₂ := by
  have hval : σ.app y.obj (Δ.map y.val.op e.val) = Γ.map y.val.op (σ.app e.obj e.val) :=
    NatTrans.naturality_apply σ y.val.op e.val
  have hstep : ∀ {v₁ v₂ : Γ.obj y.obj} (hv : v₁ = v₂)
      (h₁ : substTy (yoneda.map y.val) (a.eval (σ.mapElements.obj e)) = a.eval (elMk y.obj v₁))
      (h₂ : substTy (yoneda.map y.val) (a.eval (σ.mapElements.obj e)) = a.eval (elMk y.obj v₂))
      (z₁ : (elHS a).obj (elMk y.obj v₁)) (z₂ : (elHS a).obj (elMk y.obj v₂)) (hz : HEq z₁ z₂),
      (a.eval (σ.mapElements.obj e)).map (yonedaIdToElem y)
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) h₁.symm) z₁) =
      (a.eval (σ.mapElements.obj e)).map (yonedaIdToElem y)
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) h₂.symm) z₂) := by
    rintro v₁ _ rfl h₁ h₂ z₁ z₂ hz
    cases eq_of_heq hz
    rfl
  exact hstep hval ((substTm σ a).naturality (homRestrict e y.val.op))
    (a.naturality (homRestrict (σ.mapElements.obj e) y.val.op)) x₁ x₂ hx

private theorem elHSPullbackIso_inv_subst_heq {Γ Δ : PshCtx.{u, v, w₁} (Cube × D)} (σ : Δ ⟶ Γ)
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) (e : Δ.Elements)
    (y : (yoneda.obj e.obj.unop).Elements)
    (x : (a.eval (σ.mapElements.obj e)).obj y) :
    HEq ((elHSPullbackIso (substTm σ a) e).inv.app y x)
      ((elHSPullbackIso a (σ.mapElements.obj e)).inv.app y x) := by
  have hval : σ.app y.obj (Δ.map y.val.op e.val) = Γ.map y.val.op (σ.app e.obj e.val) :=
    NatTrans.naturality_apply σ y.val.op e.val
  have hstep : ∀ {v₁ v₂ : Γ.obj y.obj} (hv : v₁ = v₂)
      (h₁ : substTy (yoneda.map y.val) (a.eval (σ.mapElements.obj e)) = a.eval (elMk y.obj v₁))
      (h₂ : substTy (yoneda.map y.val) (a.eval (σ.mapElements.obj e)) = a.eval (elMk y.obj v₂)),
      HEq (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
            F.obj (elMk y.obj (𝟙 y.obj.unop))) h₁)
            ((a.eval (σ.mapElements.obj e)).map (yonedaElemToId y) x))
        (cast (congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
            F.obj (elMk y.obj (𝟙 y.obj.unop))) h₂)
            ((a.eval (σ.mapElements.obj e)).map (yonedaElemToId y) x)) := by
    rintro v₁ _ rfl h₁ h₂; rfl
  exact hstep hval ((substTm σ a).naturality (homRestrict e y.val.op))
    (a.naturality (homRestrict (σ.mapElements.obj e) y.val.op))

/-- `compFib` commutes strictly with context substitution. -/
theorem compFib_substTm {Γ Δ : PshCtx.{u, v, w₁} (Cube × D)} (σ : Δ ⟶ Γ)
    (u : PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ)) :
    compFib (substTm σ u) = substCompStruct σ (compFib u) := by
  apply CompStruct.ext
  funext X γ φ w a₀ ha₀
  refine eq_of_heq ?_
  have hcast_eq : ∀ {α β : Type w} (heq : α = β) (x : α), HEq (cast heq x) x := by
    rintro α _ rfl x; rfl
  refine (?_ : HEq _ _).trans
    (heq_of_eq (substCompStruct_comp σ (compFib u) γ φ w a₀ ha₀)).symm
  dsimp only [compFib]
  refine (hcast_eq _ _).trans ((?_ : HEq _ _).trans (hcast_eq _ _).symm)
  have hw_eq : compFibLineE (substTm σ u) γ φ w =
      compFibLineE u (γ.postcomp σ) φ
        { atI := fun f r hf ↦ w.atI f r hf
          natural := fun f g r hf ↦ w.natural f g r hf } := by
    apply PartialLine.ext
    funext Y f r hf
    exact elHSPullbackIso_hom_subst_eq σ (forgetFib u) (classifyElem γ)
      ((yonedaPath D X.unop.1 X.unop.2).elem f r) _ _
      ((hcast_eq _ _).trans (hcast_eq _ _).symm)
  have hb_eq : compFibBaseE (substTm σ u) γ a₀ =
      compFibBaseE u (γ.postcomp σ) a₀ :=
    elHSPullbackIso_hom_subst_eq σ (forgetFib u) (classifyElem γ)
      ((yonedaPath D X.unop.1 X.unop.2).elem (𝟙 X) _) _ _
      ((hcast_eq _ _).trans (hcast_eq _ _).symm)
  have hc_eq : (u.eval (σ.mapElements.obj (classifyElem γ))).comp.comp
        (yonedaPath D X.unop.1 X.unop.2) φ
        (compFibLineE (substTm σ u) γ φ w) (compFibBaseE (substTm σ u) γ a₀)
        (compFibBaseE_face (substTm σ u) γ φ w a₀ ha₀) =
      (u.eval (classifyElem (γ.postcomp σ))).comp.comp
        (yonedaPath D X.unop.1 X.unop.2) φ
        (compFibLineE u (γ.postcomp σ) φ
          { atI := fun f r hf ↦ w.atI f r hf
            natural := fun f g r hf ↦ w.natural f g r hf })
        (compFibBaseE u (γ.postcomp σ) a₀)
        (compFibBaseE_face u (γ.postcomp σ) φ
          { atI := fun f r hf ↦ w.atI f r hf
            natural := fun f g r hf ↦ w.natural f g r hf } a₀ (fun f hf ↦ ha₀ f hf)) := by
    exact eq_of_heq ((u.eval (classifyElem (γ.postcomp σ))).comp.comp_congr rfl rfl
      (heq_of_eq hw_eq) (heq_of_eq hb_eq) _ _)
  refine (heq_of_eq (congrArg
    ((elHSPullbackIso (forgetFib (substTm σ u)) (classifyElem γ)).inv.app
      ((yonedaPath D X.unop.1 X.unop.2).elem (𝟙 X) _)) hc_eq)).trans ?_
  exact elHSPullbackIso_inv_subst_heq σ (forgetFib u) (classifyElem γ)
    ((yonedaPath D X.unop.1 X.unop.2).elem (𝟙 X) _) _

/-- Encode a small fibrant type `A : FibTy (productInterval D) Γ` strictly into `Tm Γ 𝒰^ω_f`. -/
@[expose]
noncomputable def codeFibTy {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (A : FibTy.{u, v, w₁, w} (productInterval D) Γ) :
    PshTm Γ (fibUniverseTy.{u, v, w, w₁} (productInterval D) Γ) :=
  codeFib (codeHS A.ty)
    (cast (congrArg (CompStruct (productInterval D) Γ) (elHS_codeHS_eq A.ty).symm) A.comp)

/-- Strict decoding of `codeFibTy A`: `El (codeFibTy A) = A.ty`. -/
theorem elFib_codeFibTy_eq {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (A : FibTy.{u, v, w₁, w} (productInterval D) Γ) :
    elFib (codeFibTy A) = A.ty :=
  elHS_codeHS_eq A.ty

/-- Strict fibrant-type decoding: `⟨El (codeFibTy A), Comp (codeFibTy A)⟩ = A`. -/
theorem fibTy_codeFibTy_eq {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (A : FibTy.{u, v, w₁, w} (productInterval D) Γ) :
    (⟨elFib (codeFibTy A), compFib (codeFibTy A)⟩ : FibTy (productInterval D) Γ) = A := by
  apply FibTy.ext
  · exact elFib_codeFibTy_eq A
  · dsimp only [codeFibTy]
    rw [compFib_codeFib (D := D)]
    have hcast : ∀ {T₁ T₂ : PshTy Γ} (h : T₁ = T₂) (c : CompStruct (productInterval D) Γ T₂),
        HEq (cast (congrArg (CompStruct (productInterval D) Γ) h.symm) c) c := by
      rintro T₁ _ rfl c; rfl
    exact hcast (elHS_codeHS_eq A.ty) A.comp

/-- Canonical isomorphism `El (codeFibTy A) ≅ A.ty`. -/
@[expose]
def elFibCodeFibTyIso {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    (A : FibTy.{u, v, w₁, w} (productInterval D) Γ) :
    elFib (codeFibTy A) ≅ A.ty :=
  elHSCodeHSIso A.ty

end ProductUniverseComp

end Papers.arxiv_1606_05223
