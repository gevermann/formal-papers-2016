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

public import Papers.arxiv_1606_05223.PresheafModelBase

/-!
# Strict Presheaf `Σ` Type Former via `FamUnivCtx`

This module constructs the universal presheaf context `FamUnivCtx` of fibrant type families
`(A, B)` at any universe level `w₁` over `CubeOmega := Cube × ℕ`, together with strictly
substitution-stable fibrant codes and term operations for dependent sums `Σ`.

## Main definitions

- `FamUnivCtx`, `classifyFam`: universal context of fibrant families `(A, B)` and classifying map.
- `univACode`, `univA`, `univBCode`, `univB`: universal family over `FamUnivCtx`.
- `sigmaCode`, `pairLev`, `fstLev`, `sndLev`: fibrant `Σ`-types with strict `sigmaCode_subst`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe w₁

section SigmaFormer

/-- Local De Morgan algebra instance on the `Cube × ω` interval for `Σ`-types. -/
local instance instDeMorganOmegaFam (X : CubeOmegaᵒᵖ) :
    DeMorganAlgebra (omegaInterval.carrier.obj X) :=
  omegaInterval.algebra X

/-! ### Universal Context `FamUnivCtx` for Fibrant Families `(A, B)` -/

/-- Lift a morphism `f : X ⟶ Y` in `CubeOmegaᵒᵖ` to
`extCtx (yoneda Y) (A[y(f)]) ⟶ extCtx (yoneda X) A`. -/
@[expose]
def extYonedaLift {X Y : CubeOmegaᵒᵖ} (f : X ⟶ Y)
    (A : PshTy.{0, 0, 0, w₁} (yoneda.obj X.unop)) :
    extCtx.{0, 0, 0, w₁} (yoneda.obj Y.unop) (substTy (yoneda.map f.unop) A) ⟶
      extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) A where
  app Z := TypeCat.ofHom fun p ↦ Sigma.mk (p.1 ≫ f.unop) p.2
  naturality {W Z} g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨h, a⟩ ↦ by
    change extPair A ((g.unop ≫ h) ≫ f.unop)
        ((substTy (yoneda.map f.unop) A).map
          (elHom g rfl : elMk W h ⟶ elMk Z (g.unop ≫ h)) a) =
      extPair A (g.unop ≫ (h ≫ f.unop))
        (A.map (elHom g rfl : elMk W (h ≫ f.unop) ⟶ elMk Z (g.unop ≫ (h ≫ f.unop))) a)
    refine Sigma.ext (Category.assoc g.unop h f.unop) ?_
    have hE : (elMk Z ((g.unop ≫ h) ≫ f.unop) : (yoneda.obj X.unop).Elements) =
        elMk Z (g.unop ≫ (h ≫ f.unop)) := el_ext_rfl (Category.assoc g.unop h f.unop)
    refine heq_of_map_eqToHom A hE ?_
    change A.map (eqToHom hE)
        (A.map ((yoneda.map f.unop).mapElements.map
          (elHom g rfl : elMk W h ⟶ elMk Z (g.unop ≫ h))) a) =
      A.map (elHom g rfl) a
    rw [← map_comp_apply A]
    exact map_eq_of_hom_eq A (by simp) a

/-- A fibrant family `(A, B)` over `yoneda X`. -/
@[ext]
structure FamPair (X : CubeOmegaᵒᵖ) : Type (w₁ + 1) where
  /-- Base fibrant type `A` over `yoneda X`. -/
  base : FibTy.{0, 0, 0, w₁} omegaInterval (yoneda.obj X.unop)
  /-- Dependent fibrant family code `B` over `extCtx (yoneda X) base.ty`. -/
  fam : PshTm (extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) base.ty)
    (fibUniverseTy.{0, 0, w₁, w₁} omegaInterval
      (extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) base.ty))

/-- Restriction of a `FamPair` along `f : X ⟶ Y`. -/
@[expose]
def FamPair.restrict {X Y : CubeOmegaᵒᵖ} (f : X ⟶ Y) (p : FamPair.{w₁} X) : FamPair.{w₁} Y where
  base := substFibTy (yoneda.map f.unop) p.base
  fam := substTm (extYonedaLift f p.base.ty) p.fam

theorem famPair_restrict_id {X : CubeOmegaᵒᵖ} (p : FamPair.{w₁} X) :
    p.restrict (𝟙 X) = p := by
  have hb : substFibTy (yoneda.map (𝟙 X.unop)) p.base = p.base := by
    rw [yoneda.map_id, substFibTy_id]
  have hstep : ∀ (b₁ b₂ : FibTy.{0, 0, 0, w₁} omegaInterval (yoneda.obj X.unop)) (hb' : b₁ = b₂)
      (f₁ : PshTm (extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) b₁.ty)
        (fibUniverseTy.{0, 0, w₁, w₁} omegaInterval _))
      (f₂ : PshTm (extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) b₂.ty)
        (fibUniverseTy.{0, 0, w₁, w₁} omegaInterval _)),
      (∀ (Z : CubeOmegaᵒᵖ) (g : Z.unop ⟶ X.unop) (a₁ : b₁.ty.obj (elMk Z g))
        (a₂ : b₂.ty.obj (elMk Z g)), HEq a₁ a₂ →
        f₁.eval (extEl Z g a₁) = f₂.eval (extEl Z g a₂)) →
      (⟨b₁, f₁⟩ : FamPair.{w₁} X) = ⟨b₂, f₂⟩ := by
    rintro b₁ _ rfl f₁ f₂ hf
    congr 1
    apply PshTm.ext; funext e
    exact hf e.obj e.val.1 e.val.2 e.val.2 HEq.rfl
  refine hstep _ _ hb _ _ fun Z g a₁ a₂ ha ↦ ?_
  have hel : ((extYonedaLift (𝟙 X) p.base.ty).app Z ⟨g, a₁⟩ :
      (extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) p.base.ty).obj Z) = ⟨g, a₂⟩ :=
    Sigma.ext (Category.comp_id g) ha
  have hcong : ∀ q₁ q₂ : (extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) p.base.ty).obj Z,
      q₁ = q₂ → p.fam.eval (elMk Z q₁) = p.fam.eval (elMk Z q₂) := by
    rintro _ _ rfl; rfl
  exact hcong _ _ hel

theorem famPair_restrict_comp {X Y Z : CubeOmegaᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (p : FamPair.{w₁} X) :
    p.restrict (f ≫ g) = (p.restrict f).restrict g := by
  have hb : substFibTy (yoneda.map (f ≫ g).unop) p.base =
      substFibTy (yoneda.map g.unop) (substFibTy (yoneda.map f.unop) p.base) := by
    rw [unop_comp, yoneda.map_comp, substFibTy_comp]
  have hstep : ∀ (b₁ b₂ : FibTy.{0, 0, 0, w₁} omegaInterval (yoneda.obj Z.unop)) (hb' : b₁ = b₂)
      (f₁ : PshTm (extCtx.{0, 0, 0, w₁} (yoneda.obj Z.unop) b₁.ty)
        (fibUniverseTy.{0, 0, w₁, w₁} omegaInterval _))
      (f₂ : PshTm (extCtx.{0, 0, 0, w₁} (yoneda.obj Z.unop) b₂.ty)
        (fibUniverseTy.{0, 0, w₁, w₁} omegaInterval _)),
      (∀ (W : CubeOmegaᵒᵖ) (k : W.unop ⟶ Z.unop) (a₁ : b₁.ty.obj (elMk W k))
        (a₂ : b₂.ty.obj (elMk W k)), HEq a₁ a₂ →
        f₁.eval (extEl W k a₁) = f₂.eval (extEl W k a₂)) →
      (⟨b₁, f₁⟩ : FamPair.{w₁} Z) = ⟨b₂, f₂⟩ := by
    rintro b₁ _ rfl f₁ f₂ hf
    congr 1
    apply PshTm.ext; funext e
    exact hf e.obj e.val.1 e.val.2 e.val.2 HEq.rfl
  refine hstep _ _ hb _ _ fun W k a₁ a₂ ha ↦ ?_
  have hel : ((extYonedaLift (f ≫ g) p.base.ty).app W ⟨k, a₁⟩ :
      (extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) p.base.ty).obj W) =
      (extYonedaLift f p.base.ty).app W
        ((extYonedaLift g (substFibTy (yoneda.map f.unop) p.base).ty).app W ⟨k, a₂⟩) :=
    Sigma.ext (Category.assoc k g.unop f.unop).symm ha
  have hcong : ∀ q₁ q₂ : (extCtx.{0, 0, 0, w₁} (yoneda.obj X.unop) p.base.ty).obj W,
      q₁ = q₂ → p.fam.eval (elMk W q₁) = p.fam.eval (elMk W q₂) := by
    rintro _ _ rfl; rfl
  exact hcong _ _ hel

/-- Universal presheaf context `FamUnivCtx.{w₁}` of fibrant families `(A, B)`. -/
@[expose]
def FamUnivCtx : PshCtx.{0, 0, w₁ + 1} CubeOmega where
  obj X := FamPair.{w₁} X
  map f := TypeCat.ofHom (FamPair.restrict f)
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ famPair_restrict_id p
  map_comp f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ famPair_restrict_comp f g p

/-- Universal base-type code `univA` over `FamUnivCtx`. -/
@[expose]
def univACode : PshTm FamUnivCtx.{w₁}
    (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval FamUnivCtx.{w₁}) where
  eval e := e.val.base
  naturality f := congrArg FamPair.base f.map_val

/-- Universal base type `univA := El(univACode)`. -/
abbrev univA : PshTy.{0, 0, w₁ + 1, w₁} FamUnivCtx.{w₁} :=
  elFib univACode.{w₁}

/-- Universal family code `univB` over `extCtx FamUnivCtx univA`. -/
@[expose]
def univBCode : PshTm (extCtx.{0, 0, w₁ + 1, w₁} FamUnivCtx.{w₁} univA.{w₁})
    (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval
      (extCtx.{0, 0, w₁ + 1, w₁} FamUnivCtx.{w₁} univA.{w₁})) where
  eval e := e.val.1.fam.eval (extEl e.obj (𝟙 e.obj.unop) e.val.2)
  naturality {e₁ e₂} h := by
    let p₁ : FamPair.{w₁} e₁.obj := e₁.val.1
    let p₂ : FamPair.{w₁} e₂.obj := e₂.val.1
    let a₁ : univA.{w₁}.obj (elMk e₁.obj p₁) := e₁.val.2
    let a₂ : univA.{w₁}.obj (elMk e₂.obj p₂) := e₂.val.2
    have hp : p₁.restrict h.hom = p₂ := congrArg Sigma.fst h.map_val
    have ha : HEq (univA.{w₁}.map (elHom h.hom hp : elMk e₁.obj p₁ ⟶ elMk e₂.obj p₂) a₁) a₂ := by
      have h2 := (Sigma.mk.inj_iff.mp h.map_val).2
      have hE : (elMk e₂.obj (p₁.restrict h.hom) : FamUnivCtx.{w₁}.Elements) = elMk e₂.obj p₂ :=
        el_ext_rfl hp
      have hmap : HEq (univA.{w₁}.map (elHom h.hom rfl : elMk e₁.obj p₁ ⟶
            elMk e₂.obj (p₁.restrict h.hom)) a₁)
          (univA.{w₁}.map (elHom h.hom hp : elMk e₁.obj p₁ ⟶ elMk e₂.obj p₂) a₁) :=
        heq_of_map_eqToHom univA.{w₁} hE (by
          rw [← map_comp_apply univA.{w₁}]
          exact map_eq_of_hom_eq univA.{w₁} (by simp) a₁)
      exact hmap.symm.trans h2
    let mA : (elMk e₁.obj (𝟙 e₁.obj.unop) : (yoneda.obj e₁.obj.unop).Elements) ⟶
        elMk e₂.obj (𝟙 e₂.obj.unop ≫ h.hom.unop) :=
      elHom h.hom (by change h.hom.unop ≫ 𝟙 e₁.obj.unop = 𝟙 e₂.obj.unop ≫ h.hom.unop; simp)
    let a₁p : p₁.base.ty.obj (elMk e₁.obj (𝟙 e₁.obj.unop)) := a₁
    let a₁' : p₁.base.ty.obj (elMk e₂.obj (𝟙 e₂.obj.unop ≫ h.hom.unop)) := p₁.base.ty.map mA a₁p
    let mExt : (extEl e₁.obj (𝟙 e₁.obj.unop) a₁p :
        (extCtx.{0, 0, 0, w₁} (yoneda.obj e₁.obj.unop) p₁.base.ty).Elements) ⟶
        extEl e₂.obj (𝟙 e₂.obj.unop ≫ h.hom.unop) a₁' :=
      elHom h.hom (by
        change extPair p₁.base.ty (h.hom.unop ≫ 𝟙 e₁.obj.unop)
            (p₁.base.ty.map (elHom h.hom rfl : elMk e₁.obj (𝟙 e₁.obj.unop) ⟶
              elMk e₂.obj (h.hom.unop ≫ 𝟙 e₁.obj.unop)) a₁p) =
          extPair p₁.base.ty (𝟙 e₂.obj.unop ≫ h.hom.unop) a₁'
        refine Sigma.ext (by simp) ?_
        have hE : (elMk e₂.obj (h.hom.unop ≫ 𝟙 e₁.obj.unop) : (yoneda.obj e₁.obj.unop).Elements) =
            elMk e₂.obj (𝟙 e₂.obj.unop ≫ h.hom.unop) := el_ext_rfl (by simp)
        refine heq_of_map_eqToHom p₁.base.ty hE ?_
        exact (map_comp_apply p₁.base.ty _ (eqToHom hE) a₁p).symm.trans
          (map_eq_of_hom_eq p₁.base.ty (by simp [mA]) a₁p))
    have hnat : substFibTy (yoneda.map h.hom.unop)
        (p₁.fam.eval (extEl e₁.obj (𝟙 e₁.obj.unop) a₁)) =
        p₁.fam.eval (extEl e₂.obj (𝟙 e₂.obj.unop ≫ h.hom.unop) a₁') :=
      p₁.fam.naturality mExt
    refine hnat.trans ?_
    have hcast : ∀ (q₁ q₂ : FamPair.{w₁} e₂.obj) (hq : q₁ = q₂)
        (x₁ : q₁.base.ty.obj (elMk e₂.obj (𝟙 e₂.obj.unop)))
        (x₂ : q₂.base.ty.obj (elMk e₂.obj (𝟙 e₂.obj.unop))) (hx : HEq x₁ x₂),
        q₁.fam.eval (extEl e₂.obj (𝟙 e₂.obj.unop) x₁) =
          q₂.fam.eval (extEl e₂.obj (𝟙 e₂.obj.unop) x₂) := by
      rintro q₁ _ rfl x₁ _ rfl; rfl
    refine hcast (p₁.restrict h.hom) p₂ hp a₁' a₂ ?_
    have hcastA : HEq (univA.{w₁}.map
        (elHom h.hom hp : elMk e₁.obj p₁ ⟶ elMk e₂.obj p₂) a₁) a₁' := by
      have h1 : ∀ {α β : Type w₁} (hEq : α = β) (x : α), HEq (cast hEq x) x := by
        rintro _ _ rfl _; rfl
      exact h1 _ a₁'
    exact hcastA.symm.trans ha

/-- Universal family type `univB := El(univBCode)`. -/
abbrev univB : PshTy.{0, 0, w₁ + 1, w₁} (extCtx.{0, 0, w₁ + 1, w₁} FamUnivCtx.{w₁} univA.{w₁}) :=
  elFib univBCode.{w₁}

/-- Universal `Σ`-type code over `FamUnivCtx`. -/
noncomputable def univSigmaCode :
    PshTm FamUnivCtx.{w₁} (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval FamUnivCtx.{w₁}) :=
  codeFibTy ⟨sigmaTy univA.{w₁} univB.{w₁},
    sigmaCompStruct omegaInterval_isDisjunctive (compFib univACode.{w₁}) (compFib univBCode.{w₁})⟩

/-! ### Classifying Morphism `classifyFam` for Any Fibrant Family `(A, B)` -/

/-- Map an element of `(A.eval e).ty` at stage `y` into `(elFib A)` at `elemRestrict e y.val.op`. -/
@[expose]
def yonedaFiberToEl {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (e : Γ.Elements) (y : (yoneda.obj e.obj.unop).Elements)
    (a : (A.eval e).ty.obj y) : (elFib A).obj (elemRestrict e y.val.op) :=
  cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj y.obj.unop) ↦
      F.obj (elMk y.obj (𝟙 y.obj.unop)))
    (congrArg FibTy.ty (A.naturality (homRestrict e y.val.op))))
    ((A.eval e).ty.map (yonedaElemToId y) a)

private theorem yonedaFiberToEl_natural {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (e : Γ.Elements) {y₁ y₂ : (yoneda.obj e.obj.unop).Elements} (g : y₁ ⟶ y₂)
    (a : (A.eval e).ty.obj y₁) :
    (elFib A).map (elHom g.hom (by
      change Γ.map g.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
      rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
      exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val) :
        elemRestrict e y₁.val.op ⟶ elemRestrict e y₂.val.op)
      (yonedaFiberToEl A e y₁ a) =
    yonedaFiberToEl A e y₂ ((A.eval e).ty.map g a) := by
  have h1 := congrArg FibTy.ty (A.naturality (homRestrict e y₁.val.op))
  have h2 := congrArg FibTy.ty (A.naturality (homRestrict e y₂.val.op))
  have hg := congrArg FibTy.ty (A.naturality (elHom g.hom (by
    change Γ.map g.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
    rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
    exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val) :
      elemRestrict e y₁.val.op ⟶ elemRestrict e y₂.val.op))
  have hstep : ∀ (F₀ : PshTy.{0, 0, 0, w₁} (yoneda.obj e.obj.unop))
      (F₁ : PshTy.{0, 0, 0, w₁} (yoneda.obj y₁.obj.unop))
      (h₁ : substTy (yoneda.map y₁.val) F₀ = F₁)
      (F₂ : PshTy.{0, 0, 0, w₁} (yoneda.obj y₂.obj.unop))
      (h₂ : substTy (yoneda.map y₂.val) F₀ = F₂)
      (hg' : substTy (yoneda.map g.hom.unop) F₁ = F₂)
      (x : F₀.obj y₁),
      cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj y₂.obj.unop) ↦
          F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) hg')
        (F₁.map (elHom g.hom (by
          change g.hom.unop ≫ 𝟙 y₁.obj.unop = 𝟙 y₂.obj.unop ≫ g.hom.unop; simp))
          (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj y₁.obj.unop) ↦
            F.obj (elMk y₁.obj (𝟙 y₁.obj.unop))) h₁) (F₀.map (yonedaElemToId y₁) x))) =
      cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj y₂.obj.unop) ↦
        F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) h₂) (F₀.map (yonedaElemToId y₂) (F₀.map g x)) := by
    rintro F₀ _ rfl _ rfl hg' x
    have hE : (yoneda.map y₁.val).mapElements.obj
        ((yoneda.map g.hom.unop).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) =
        (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)) :=
      el_ext_rfl (by simpa using g.map_val)
    have hcast : ∀ (e' : (yoneda.obj e.obj.unop).Elements)
        (he : e' = (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)))
        (m₁ : y₁ ⟶ e')
        (m₂ : y₁ ⟶ (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)))
        (hm : HEq m₁.hom m₂.hom),
        cast (congrArg F₀.obj he) (F₀.map m₁ x) = F₀.map m₂ x := by
      rintro _ rfl m₁ m₂ hm
      exact map_eq_of_hom_eq F₀ (eq_of_heq hm) x
    change cast (congrArg F₀.obj hE)
      (F₀.map ((yoneda.map y₁.val).mapElements.map (elHom g.hom _))
        (F₀.map (yonedaElemToId y₁) x)) = F₀.map (yonedaElemToId y₂) (F₀.map g x)
    rw [← map_comp_apply F₀, ← map_comp_apply F₀]
    exact hcast _ hE _ _ (heq_of_eq (by simp [yonedaElemToId_hom]))
  exact hstep (A.eval e).ty (A.eval (elemRestrict e y₁.val.op)).ty h1
    (A.eval (elemRestrict e y₂.val.op)).ty h2 hg a

/-- Functor on categories of elements sending `(g, a)` in `extCtx (yoneda e.obj) (A.eval e).ty`
to `(Γ.map g.op e.val, yonedaFiberToEl A e ⟨_, g⟩ a)` in `extCtx Γ (elFib A)`. -/
@[expose]
def extYonedaElem {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)) (e : Γ.Elements) :
    (extCtx.{0, 0, 0, w₁} (yoneda.obj e.obj.unop) (A.eval e).ty).Elements ⥤
      (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements where
  obj y := extEl y.obj (Γ.map y.val.1.op e.val) (yonedaFiberToEl A e (elMk y.obj y.val.1) y.val.2)
  map {y₁ y₂} k := elHom k.hom (by
    have hk1 : k.hom.unop ≫ y₁.val.1 = y₂.val.1 := congrArg Sigma.fst k.map_val
    have hk2 := (Sigma.mk.inj_iff.mp k.map_val).2
    have hfst : Γ.map k.hom (Γ.map y₁.val.1.op e.val) = Γ.map y₂.val.1.op e.val := by
      rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop k.hom, ← op_comp, hk1]
    change extPair (elFib A) (Γ.map k.hom (Γ.map y₁.val.1.op e.val))
        ((elFib A).map (elHom k.hom rfl :
          elemRestrict e y₁.val.1.op ⟶ elMk y₂.obj (Γ.map k.hom (Γ.map y₁.val.1.op e.val)))
          (yonedaFiberToEl A e (elMk y₁.obj y₁.val.1) y₁.val.2)) =
      extPair (elFib A) (Γ.map y₂.val.1.op e.val)
        (yonedaFiberToEl A e (elMk y₂.obj y₂.val.1) y₂.val.2)
    refine Sigma.ext hfst ?_
    have hE : (elMk y₂.obj (Γ.map k.hom (Γ.map y₁.val.1.op e.val)) : Γ.Elements) =
        elemRestrict e y₂.val.1.op := el_ext_rfl hfst
    refine heq_of_map_eqToHom (elFib A) hE ?_
    let z₁ : (yoneda.obj e.obj.unop).Elements := elMk y₁.obj y₁.val.1
    let z₂ : (yoneda.obj e.obj.unop).Elements := elMk y₂.obj y₂.val.1
    have hn := yonedaFiberToEl_natural A e (elHom k.hom hk1 : z₁ ⟶ z₂) y₁.val.2
    have hEqA : (A.eval e).ty.map (elHom k.hom hk1 : z₁ ⟶ z₂) y₁.val.2 = y₂.val.2 := by
      have hEy : (elMk y₂.obj (k.hom.unop ≫ y₁.val.1) : (yoneda.obj e.obj.unop).Elements) = z₂ :=
        el_ext_rfl hk1
      have hheq := map_eqToHom_eq_of_heq (A.eval e).ty hEy hk2
      rw [← map_comp_apply (A.eval e).ty] at hheq
      exact (map_eq_of_hom_eq (A.eval e).ty (by simp) y₁.val.2).trans hheq
    rw [hEqA] at hn
    rw [← hn, ← map_comp_apply (elFib A)]
    exact map_eq_of_hom_eq (elFib A) (by simp) _)
  map_id _ := Functor.Elements.Hom.ext rfl
  map_comp _ _ := Functor.Elements.Hom.ext rfl

/-- Pull back a family code `B` along `extYonedaElem A e`. -/
@[expose]
def pullFamToYoneda {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))))
    (e : Γ.Elements) :
    PshTm (extCtx.{0, 0, 0, w₁} (yoneda.obj e.obj.unop) (A.eval e).ty)
      (fibUniverseTy.{0, 0, w₁, w₁} omegaInterval
        (extCtx.{0, 0, 0, w₁} (yoneda.obj e.obj.unop) (A.eval e).ty)) where
  eval y := B.eval ((extYonedaElem A e).obj y)
  naturality k := B.naturality ((extYonedaElem A e).map k)

private theorem yonedaFiberToEl_shift_heq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (y : (yoneda.obj e₂.obj.unop).Elements)
    (a : (A.eval e₂).ty.obj y) :
    HEq (yonedaFiberToEl A e₁ ((yoneda.map h.hom.unop).mapElements.obj y)
        (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj e₂.obj.unop) ↦ F.obj y)
          (congrArg FibTy.ty (A.naturality h)).symm) a))
      (yonedaFiberToEl A e₂ y a) := by
  have h1 := congrArg FibTy.ty (A.naturality h)
  have hstep : ∀ (F₀ : PshTy.{0, 0, 0, w₁} (yoneda.obj e₁.obj.unop))
      (F₁ : PshTy.{0, 0, 0, w₁} (yoneda.obj e₂.obj.unop))
      (hF : substTy (yoneda.map h.hom.unop) F₀ = F₁)
      (G₁ : PshTy.{0, 0, 0, w₁} (yoneda.obj y.obj.unop))
      (hG1 : substTy (yoneda.map (y.val ≫ h.hom.unop)) F₀ = G₁)
      (G₂ : PshTy.{0, 0, 0, w₁} (yoneda.obj y.obj.unop))
      (hG2 : substTy (yoneda.map y.val) F₁ = G₂)
      (x : F₁.obj y),
      HEq (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) hG1)
        (F₀.map (yonedaElemToId ((yoneda.map h.hom.unop).mapElements.obj y))
          (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj e₂.obj.unop) ↦ F.obj y)
            hF.symm) x)))
      (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj y.obj.unop) ↦
          F.obj (elMk y.obj (𝟙 y.obj.unop))) hG2)
        (F₁.map (yonedaElemToId y) x)) := by
    rintro F₀ _ rfl _ rfl _ rfl x
    have hEq : (yoneda.map (y.val ≫ h.hom.unop)).mapElements.obj (elMk y.obj (𝟙 y.obj.unop)) =
        (yoneda.map h.hom.unop).mapElements.obj
          ((yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop))) :=
      el_ext_rfl (Category.assoc (𝟙 y.obj.unop) y.val h.hom.unop).symm
    have hm : ∀ (p₁ p₂ : (yoneda.obj e₁.obj.unop).Elements) (hp : p₁ = p₂)
        (m₁ : (yoneda.map h.hom.unop).mapElements.obj y ⟶ p₁)
        (m₂ : (yoneda.map h.hom.unop).mapElements.obj y ⟶ p₂) (hm' : HEq m₁.hom m₂.hom),
        HEq (F₀.map m₁ x) (F₀.map m₂ x) := by
      rintro _ _ rfl m₁ m₂ hm'
      exact heq_of_eq (map_eq_of_hom_eq F₀ (eq_of_heq hm') x)
    exact hm _ _ hEq _ _ (heq_of_eq rfl)
  exact hstep (A.eval e₁).ty (A.eval e₂).ty h1
    (A.eval (elemRestrict e₁ (y.val ≫ h.hom.unop).op)).ty
    (congrArg FibTy.ty (A.naturality (homRestrict e₁ (y.val ≫ h.hom.unop).op)))
    (A.eval (elemRestrict e₂ y.val.op)).ty
    (congrArg FibTy.ty (A.naturality (homRestrict e₂ y.val.op))) a

private theorem yonedaFiberToEl_subst_heq {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (e : Δ.Elements) (y : (yoneda.obj e.obj.unop).Elements)
    (a : (A.eval (σ.mapElements.obj e)).ty.obj y) :
    HEq (yonedaFiberToEl (substTm σ A) e y a)
      (yonedaFiberToEl A (σ.mapElements.obj e) y a) := by
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  exact (hc _ _).trans (hc _ _).symm

private theorem yonedaFiberToEl_id {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (e : Γ.Elements) (a : (elFib A).obj e) :
    HEq (yonedaFiberToEl A e (elMk e.obj (𝟙 e.obj.unop)) a) a := by
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  refine (hc _ _).trans ?_
  have hE : (elMk e.obj (𝟙 e.obj.unop) : (yoneda.obj e.obj.unop).Elements) =
      (yoneda.map (𝟙 e.obj.unop)).mapElements.obj (elMk e.obj (𝟙 e.obj.unop)) :=
    el_ext_rfl (Category.id_comp _).symm
  have hm : yonedaElemToId (elMk e.obj (𝟙 e.obj.unop)) = eqToHom hE :=
    Functor.Elements.Hom.ext (by simp [yonedaElemToId_hom])
  rw [hm]
  exact (heq_of_map_eqToHom (A.eval e).ty hE rfl).symm

/-- Classifying morphism `liftCtx Γ ⟶ FamUnivCtx` for a fibrant family `(A, B)`. -/
@[expose]
def classifyFam {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))) :
    liftCtx.{w₁} Γ ⟶ FamUnivCtx.{w₁} where
  app X := TypeCat.ofHom fun ρ ↦
    ⟨A.eval (elMk X ρ.down), pullFamToYoneda A B (elMk X ρ.down)⟩
  naturality {X Y} f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ by
    let e₁ : Γ.Elements := elMk X ρ.down
    let e₂ : Γ.Elements := elMk Y (Γ.map f ρ.down)
    let hf : e₁ ⟶ e₂ := elHom f rfl
    have hbase : substFibTy (yoneda.map f.unop) (A.eval e₁) = A.eval e₂ := A.naturality hf
    have hstep : ∀ (b₁ b₂ : FibTy.{0, 0, 0, w₁} omegaInterval (yoneda.obj Y.unop)) (hb : b₁ = b₂)
        (f₁ : PshTm (extCtx.{0, 0, 0, w₁} (yoneda.obj Y.unop) b₁.ty)
          (fibUniverseTy.{0, 0, w₁, w₁} omegaInterval _))
        (f₂ : PshTm (extCtx.{0, 0, 0, w₁} (yoneda.obj Y.unop) b₂.ty)
          (fibUniverseTy.{0, 0, w₁, w₁} omegaInterval _)),
        (∀ (Z : CubeOmegaᵒᵖ) (g : Z.unop ⟶ Y.unop) (a₁ : b₁.ty.obj (elMk Z g))
          (a₂ : b₂.ty.obj (elMk Z g)), HEq a₁ a₂ →
          f₁.eval (extEl Z g a₁) = f₂.eval (extEl Z g a₂)) →
        (⟨b₁, f₁⟩ : FamPair.{w₁} Y) = ⟨b₂, f₂⟩ := by
      rintro b₁ _ rfl f₁ f₂ hfn
      congr 1; apply PshTm.ext; funext y; exact hfn y.obj y.val.1 y.val.2 y.val.2 HEq.rfl
    refine (hstep _ _ hbase _ _ fun Z g a₁ a₂ ha ↦ ?_).symm
    have hTyEq : (substFibTy (yoneda.map f.unop) (A.eval e₁)).ty.obj (elMk Z g) =
        (A.eval e₂).ty.obj (elMk Z g) :=
      congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj Y.unop) ↦ F.obj (elMk Z g))
        (congrArg FibTy.ty hbase)
    have ha' : a₁ = cast hTyEq.symm a₂ := by
      have hc : ∀ {α β : Type w₁} (hEq : α = β) (x : β), HEq (cast hEq.symm x) x := by
        rintro _ _ rfl _; rfl
      exact eq_of_heq (ha.trans (hc hTyEq a₂).symm)
    subst ha'
    have hel : ((extYonedaElem A e₁).obj
        ((extYonedaLift f (A.eval e₁).ty).mapElements.obj (extEl Z g (cast hTyEq.symm a₂)))).val =
        ((extYonedaElem A e₂).obj (extEl Z g a₂)).val := by
      refine Sigma.ext (by
        change Γ.map (g ≫ f.unop).op e₁.val = Γ.map g.op (Γ.map f e₁.val)
        rw [op_comp, map_comp_apply Γ, Quiver.Hom.op_unop]) ?_
      exact yonedaFiberToEl_shift_heq A hf (elMk Z g) a₂
    have hcong : ∀ q₁ q₂ : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).obj Z,
        q₁ = q₂ → B.eval (elMk Z q₁) = B.eval (elMk Z q₂) := by
      rintro _ _ rfl; rfl
    exact hcong _ _ hel

theorem classifyFam_subst {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))) :
    liftCtxMap.{w₁} σ ≫ classifyFam A B =
      classifyFam (substTm σ A) (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B) := by
  refine NatTrans.ext <| funext fun X ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ ?_
  apply FamPair.ext
  · rfl
  · apply heq_of_eq
    apply PshTm.ext; funext y
    let e : Δ.Elements := elMk X ρ.down
    have hnat : Γ.map y.val.1.op (σ.app X ρ.down) = σ.app y.obj (Δ.map y.val.1.op ρ.down) :=
      (congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
        (σ.naturality y.val.1.op))) ρ.down).symm
    have hel : ((extYonedaElem A (σ.mapElements.obj e)).obj y).val =
        ((liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)).mapElements.obj
          ((extYonedaElem (substTm σ A) e).obj y)).val :=
      Sigma.ext hnat (yonedaFiberToEl_subst_heq σ A e (elMk y.obj y.val.1) y.val.2).symm
    have hcong : ∀ q₁ q₂ : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).obj y.obj,
        q₁ = q₂ → B.eval (elMk y.obj q₁) = B.eval (elMk y.obj q₂) := by
      rintro _ _ rfl; rfl
    exact hcong _ _ hel

theorem extYonedaElem_id_eq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (e : Γ.Elements) (a : (elFib A).obj e) :
    (extYonedaElem A e).obj (extEl e.obj (𝟙 e.obj.unop) a) = extEl e.obj e.val a := by
  refine el_ext_rfl (Sigma.ext (by
    change Γ.map (𝟙 e.obj.unop).op e.val = e.val; rw [op_id, map_id_apply]) ?_)
  exact yonedaFiberToEl_id A e a

theorem univB_at_classifyFam_obj {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))))
    (X : CubeOmegaᵒᵖ) (ρ : Γ.obj X) (a : (elFib A).obj (elMk X ρ)) :
    univB.{w₁}.obj
        (extEl X ((classifyFam A B).app X ((liftElem.{w₁} Γ).obj (elMk X ρ)).val) a) =
      (elFib B).obj (extEl X ρ a) := by
  have heq := extYonedaElem_id_eq A (elMk X ρ) a
  have hstep : ∀ (u₁ u₂ : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements),
      u₁ = u₂ → (elFib B).obj u₁ = (elFib B).obj u₂ := by
    rintro _ _ rfl; rfl
  exact hstep _ _ heq

/-! ### Dependent Sum (`Σ`) Code and Operations at Level `w₁` -/

/-- Fibrant `Σ`-type code at level `w₁`. -/
noncomputable def sigmaCode {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))) :
    PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ) :=
  downUnivTm (substTm (classifyFam A B) univSigmaCode.{w₁})

theorem sigmaCode_subst {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))) :
    substTm σ (sigmaCode A B) =
      sigmaCode (substTm σ A) (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B) := by
  dsimp only [sigmaCode]
  rw [← downUnivTm_substTm, ← substTm_comp, classifyFam_subst]

theorem elFib_sigmaCode {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))) :
    elFib (sigmaCode A B) = sigmaTy (elFib A) (elFib B) := by
  have h1 : elFib (sigmaCode A B) =
      liftElem.{w₁} Γ ⋙ (classifyFam A B).mapElements ⋙ sigmaTy univA.{w₁} univB.{w₁} := by
    dsimp only [sigmaCode, univSigmaCode]
    rw [elFib_downUnivTm, elFib_substTm, elFib_codeFibTy_eq]
  rw [h1]
  refine CategoryTheory.Functor.ext (fun e ↦ ?_) fun e₁ e₂ f ↦ ?_
  · cases e with | @mk X ρ =>
    change (Σ a : (elFib A).obj (elMk X ρ),
        univB.{w₁}.obj
          (extEl X ((classifyFam A B).app X ((liftElem.{w₁} Γ).obj (elMk X ρ)).val) a)) =
      (Σ a : (elFib A).obj (elMk X ρ), (elFib B).obj (extEl X ρ a))
    congr 1; funext a
    exact univB_at_classifyFam_obj A B X ρ a
  · cases e₁ with | @mk X₁ ρ₁ =>
    cases e₂ with | @mk X₂ ρ₂ =>
    refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨a, b⟩ ↦ ?_
    have hEqApp : ∀ {α β : Type w₁} (h : α = β) (x : α),
        (ConcreteCategory.hom (eqToHom h)) x = cast h x := by rintro _ _ rfl _; rfl
    have hcast_sigma : ∀ {α : Type w₁} {P Q : α → Type w₁} (hPQ : ∀ x, P x = Q x)
        (p : Σ x, P x),
        cast (congrArg Sigma (funext hPQ)) p = ⟨p.1, cast (hPQ p.1) p.2⟩ := by
      intro α P Q hPQ ⟨x, y⟩
      have h : P = Q := funext hPQ
      subst h; rfl
    have hB1 : ∀ x : (elFib A).obj (elMk X₁ ρ₁), univB.{w₁}.obj
          (extEl X₁ ((classifyFam A B).app X₁ (ULift.up ρ₁)) x) =
        (elFib B).obj (extEl X₁ ρ₁ x) := fun x ↦ univB_at_classifyFam_obj A B X₁ ρ₁ x
    have hB2 : ∀ x : (elFib A).obj (elMk X₂ ρ₂), univB.{w₁}.obj
          (extEl X₂ ((classifyFam A B).app X₂ (ULift.up ρ₂)) x) =
        (elFib B).obj (extEl X₂ ρ₂ x) := fun x ↦ univB_at_classifyFam_obj A B X₂ ρ₂ x
    have hcast1 : cast (congrArg Sigma (funext hB1)) ⟨a, b⟩ = ⟨a, cast (hB1 a) b⟩ :=
      hcast_sigma hB1 ⟨a, b⟩
    have hcast2 : ∀ (a' : (elFib A).obj (elMk X₂ ρ₂))
        (b' : (elFib B).obj (extEl X₂ ρ₂ a')),
        cast (congrArg Sigma (funext fun x ↦ (hB2 x).symm)) ⟨a', b'⟩ =
          ⟨a', cast (hB2 a').symm b'⟩ := fun a' b' ↦
      hcast_sigma (fun x ↦ (hB2 x).symm) ⟨a', b'⟩
    have hrhs : (ConcreteCategory.hom (eqToHom (congrArg Sigma (funext fun x ↦ (hB2 x).symm))))
        ((sigmaTy (elFib A) (elFib B)).map f
          ((ConcreteCategory.hom (eqToHom (congrArg Sigma (funext hB1)))) ⟨a, b⟩)) =
        ⟨(elFib A).map f a, cast (hB2 ((elFib A).map f a)).symm
          ((elFib B).map (extMapHom f a) (cast (hB1 a) b))⟩ :=
      (hEqApp _ _).trans ((congrArg (cast _) (congrArg ((sigmaTy (elFib A) (elFib B)).map f)
        ((hEqApp _ _).trans hcast1))).trans
        (hcast2 ((elFib A).map f a) ((elFib B).map (extMapHom f a) (cast (hB1 a) b))))
    refine Eq.trans ?_ hrhs.symm
    refine Sigma.ext rfl ?_
    dsimp only
    have h1c : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
      rintro _ _ rfl _; rfl
    refine (?_ : HEq _ ((elFib B).map (extMapHom f a) (cast (hB1 a) b))).trans
      (h1c (hB2 ((elFib A).map f a)).symm _).symm
    have hF : ∀ {F₁ F₂ : PshTy.{0, 0, 0, w₁} (yoneda.obj X₁.unop)} (hEq : F₁ = F₂)
        {G₁ G₂ : PshTy.{0, 0, 0, w₁} (yoneda.obj X₂.unop)} (hG : G₁ = G₂)
        (hn1 : substTy (yoneda.map f.hom.unop) F₁ = G₁)
        (hn2 : substTy (yoneda.map f.hom.unop) F₂ = G₂)
        (x₁ : F₁.obj (elMk X₁ (𝟙 X₁.unop)))
        (x₂ : F₂.obj (elMk X₁ (𝟙 X₁.unop))) (hx : HEq x₁ x₂),
        HEq (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj X₂.unop) ↦
              F.obj (elMk X₂ (𝟙 X₂.unop))) hn1)
            (F₁.map (elHom f.hom (by
              change f.hom.unop ≫ 𝟙 X₁.unop = 𝟙 X₂.unop ≫ f.hom.unop; simp)) x₁))
          (cast (congrArg (fun F : PshTy.{0, 0, 0, w₁} (yoneda.obj X₂.unop) ↦
              F.obj (elMk X₂ (𝟙 X₂.unop))) hn2)
            (F₂.map (elHom f.hom (by
              change f.hom.unop ≫ 𝟙 X₁.unop = 𝟙 X₂.unop ≫ f.hom.unop; simp)) x₂)) := by
      rintro F₁ _ rfl G₁ _ rfl _ _ x₁ _ rfl; rfl
    have hB_ty : ∀ {X : CubeOmegaᵒᵖ} (p₁ p₂ : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).obj X),
        (elMk X p₁ : (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)).Elements) = elMk X p₂ →
        (B.eval (elMk X p₁)).ty = (B.eval (elMk X p₂)).ty := by
      intro X p₁ p₂ h
      have hp : p₁ = p₂ := by cases h; rfl
      cases hp; rfl
    have hEq1 := hB_ty _ _ (extYonedaElem_id_eq A (elMk X₁ ρ₁) a)
    have hEq2 := hB_ty _ _ (extYonedaElem_id_eq A (elMk X₂ ρ₂) ((elFib A).map f a))
    have hn2 : substTy (yoneda.map f.hom.unop) (B.eval (extEl X₁ ρ₁ a)).ty =
        (B.eval (extEl X₂ ρ₂ ((elFib A).map f a))).ty :=
      congrArg FibTy.ty (B.naturality (extMapHom (A := elFib A) f (a : (elFib A).obj (elMk X₁ ρ₁))))
    have hn1 := (congrArg (substTy (yoneda.map f.hom.unop)) hEq1).trans (hn2.trans hEq2.symm)
    exact hF hEq1 hEq2 hn1 hn2 b (cast (hB1 a) b) (h1c (hB1 a) b).symm

/-- Pair introduction `pair a b : Tm Γ (sigmaCode A B)`. -/
noncomputable def pairLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (a : PshTm Γ (elFib A))
    (b : PshTm Γ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a) (elFib B))) :
    PshTm Γ (elFib (sigmaCode A B)) :=
  cast (congrArg (PshTm Γ) (elFib_sigmaCode A B).symm)
    { eval := fun e ↦ Sigma.mk (a.eval e) (b.eval e)
      naturality := fun {e₁ e₂} f ↦ by
        let b₁ : (elFib B).obj (extEl e₁.obj e₁.val (a.eval e₁)) := b.eval e₁
        let b₂ : (elFib B).obj (extEl e₂.obj e₂.val (a.eval e₂)) := b.eval e₂
        change sigmaPair (elFib A) (elFib B) ((elFib A).map f (a.eval e₁))
            ((elFib B).map (extMapHom f (a.eval e₁)) b₁) =
          sigmaPair (elFib A) (elFib B) (a.eval e₂) b₂
        refine Sigma.ext (a.naturality f) ?_
        have hE : extEl e₂.obj e₂.val ((elFib A).map f (a.eval e₁)) =
            extEl e₂.obj e₂.val (a.eval e₂) :=
          el_ext_rfl (Sigma.ext rfl (heq_of_eq (a.naturality f)))
        refine heq_of_map_eqToHom (elFib B) hE ?_
        exact (map_comp_apply (elFib B) (extMapHom f (a.eval e₁)) (eqToHom hE) b₁).symm.trans
          ((map_eq_of_hom_eq (elFib B) (by simp [extMapHom_hom]) b₁).trans (b.naturality f)) }

/-- First projection `fst p : Tm Γ A`. -/
noncomputable def fstLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (p : PshTm Γ (elFib (sigmaCode A B))) : PshTm Γ (elFib A) where
  eval e := ((cast (congrArg (PshTm Γ) (elFib_sigmaCode A B)) p).eval e).1
  naturality f :=
    congrArg Sigma.fst ((cast (congrArg (PshTm Γ) (elFib_sigmaCode A B)) p).naturality f)

/-- Second projection `snd p : Tm Γ B[⟨id, fst p⟩]`. -/
noncomputable def sndLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (p : PshTm Γ (elFib (sigmaCode A B))) :
    PshTm Γ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) (fstLev p))
      (elFib B)) where
  eval e := ((cast (congrArg (PshTm Γ) (elFib_sigmaCode A B)) p).eval e).2
  naturality {e₁ e₂} f := by
    let p' := cast (congrArg (PshTm Γ) (elFib_sigmaCode A B)) p
    have hnat := p'.naturality f
    have h1 : (elFib A).map f (p'.eval e₁).1 = (p'.eval e₂).1 := congrArg Sigma.fst hnat
    have h2 := (Sigma.mk.inj_iff.mp hnat).2
    have hE : extEl e₂.obj e₂.val ((elFib A).map f (p'.eval e₁).1) =
        extEl e₂.obj e₂.val (p'.eval e₂).1 := el_ext_rfl (Sigma.ext rfl (heq_of_eq h1))
    have heq := map_eqToHom_eq_of_heq (elFib B) hE h2
    rw [← map_comp_apply (elFib B)] at heq
    exact (map_eq_of_hom_eq (elFib B) (by simp [extMapHom_hom]) _).trans heq

theorem fstLev_pairLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (a : PshTm Γ (elFib A)) (b) :
    fstLev (pairLev (B := B) a b) = a := by
  apply PshTm.ext; funext e
  dsimp only [fstLev, pairLev]
  have hc : ∀ {α β : Type (max 1 w₁)} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    rintro _ _ rfl _; rfl
  rw [hc]

theorem sndLev_pairLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (a : PshTm Γ (elFib A)) (b) :
    HEq (sndLev (pairLev (B := B) a b)) b := by
  have hfst := fstLev_pairLev (B := B) a b
  have hstep : ∀ (a₁ a₂ : PshTm Γ (elFib A)) (ha : a₁ = a₂)
      (t₁ : PshTm Γ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a₁) (elFib B)))
      (t₂ : PshTm Γ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a₂) (elFib B))),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep _ a hfst _ b fun e ↦ ?_
  dsimp only [sndLev, pairLev]
  have hc2 : ∀ {T₁ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = sigmaTy (elFib A) (elFib B))
      (x : PshTm Γ (sigmaTy (elFib A) (elFib B))),
      HEq ((cast (congrArg (PshTm Γ) hT)
        (cast (congrArg (PshTm Γ) hT.symm) x)).eval e).2 (x.eval e).2 := by
    rintro _ rfl _; rfl
  exact hc2 (elFib_sigmaCode A B) _

theorem pairLev_eta {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (p : PshTm Γ (elFib (sigmaCode A B))) :
    pairLev (fstLev p) (sndLev p) = p := by
  dsimp only [pairLev, fstLev, sndLev]
  have h : (⟨fun e ↦ ⟨((cast (congrArg (PshTm Γ) (elFib_sigmaCode A B)) p).eval e).1,
      ((cast (congrArg (PshTm Γ) (elFib_sigmaCode A B)) p).eval e).2⟩, _⟩ :
      PshTm Γ (sigmaTy (elFib A) (elFib B))) =
      cast (congrArg (PshTm Γ) (elFib_sigmaCode A B)) p :=
    PshTm.ext (funext fun _ ↦ rfl)
  rw [h]
  have hc : ∀ {α β : Type (max 1 w₁)} (h' : α = β) (x : α), cast h'.symm (cast h' x) = x := by
    rintro _ _ rfl _; rfl
  exact hc _ p

private theorem cast_pshTm_eval_heq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁) (e : Γ.Elements) :
    HEq ((cast (congrArg (PshTm Γ) hT) x).eval e) (x.eval e) := by
  subst hT; rfl

private theorem sigmaCast_subst_eval_heq {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (p : PshTm Γ (elFib (sigmaCode A B))) (e : Δ.Elements) :
    HEq ((cast (congrArg (PshTm Γ) (elFib_sigmaCode A B)) p).eval (σ.mapElements.obj e))
      ((cast (congrArg (PshTm Δ) (elFib_sigmaCode (substTm σ A)
        (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)))
        (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (sigmaCode_subst σ A B))
          (substTm σ p))).eval e) := by
  have h3 : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
      (hu : u₁ = u₂) (x : PshTm Δ (elFib u₁)),
      HEq ((cast (congrArg (fun u ↦ PshTm Δ (elFib u)) hu) x).eval e) (x.eval e) := by
    rintro _ _ rfl _; rfl
  exact (cast_pshTm_eval_heq (elFib_sigmaCode A B) p (σ.mapElements.obj e)).trans
    ((h3 (sigmaCode_subst σ A B) (substTm σ p)).symm.trans
      (cast_pshTm_eval_heq (elFib_sigmaCode (substTm σ A)
        (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)) _ e).symm)

theorem subTm_fstLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (p : PshTm Γ (elFib (sigmaCode A B))) :
    substTm σ (fstLev p) =
      fstLev (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (sigmaCode_subst σ A B))
        (substTm σ p)) := by
  apply PshTm.ext; funext e
  rw [substTm_eval]
  dsimp only [fstLev]
  exact congrArg Sigma.fst (eq_of_heq (sigmaCast_subst_eval_heq σ p e))

theorem subTm_sndLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (p : PshTm Γ (elFib (sigmaCode A B))) :
    HEq (substTm σ (sndLev p))
      (sndLev (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (sigmaCode_subst σ A B))
        (substTm σ p))) := by
  have hfst : substTm σ (fstLev p) =
      fstLev (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (sigmaCode_subst σ A B))
        (substTm σ p)) := subTm_fstLev σ p
  have hty : substTy σ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) (fstLev p))
        (elFib B)) =
      substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib (substTm σ A)) (𝟙 Δ)
        (fstLev (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (sigmaCode_subst σ A B))
          (substTm σ p))))
        (elFib (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)) := by
    have hsub : σ ≫ extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) (fstLev p) =
        extSubst.{0, 0, max 1 w₁, w₁} (A := substTy σ (elFib A)) (𝟙 Δ)
          (fstLev (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (sigmaCode_subst σ A B))
            (substTm σ p))) ≫
          liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A) := by
      refine NatTrans.ext <| funext fun X ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun δ ↦ ?_
      refine Sigma.ext rfl ?_
      exact heq_of_eq (congrArg (fun s : PshTm Δ (elFib (substTm σ A)) ↦ s.eval (elMk X δ)) hfst)
    exact (substTy_comp _ _ _).symm.trans
      ((congrArg (fun τ ↦ substTy τ (elFib B)) hsub).trans (substTy_comp _ _ _))
  have hstep : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Δ} (hT : T₁ = T₂)
      (t₁ : PshTm Δ T₁) (t₂ : PshTm Δ T₂),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hty _ _ fun e ↦ ?_
  exact (Sigma.mk.inj_iff.mp (eq_of_heq (sigmaCast_subst_eval_heq σ p e))).2

theorem subTm_pairLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {B : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A))
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval
        (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib A)))}
    (a : PshTm Γ (elFib A))
    (b : PshTm Γ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a) (elFib B)))
    (b' : PshTm Δ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib (substTm σ A)) (𝟙 Δ)
      (substTm σ a : PshTm Δ (elFib (substTm σ A))))
      (elFib (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B))))
    (hb' : HEq b' (substTm σ b)) :
    HEq (substTm σ (pairLev (B := B) a b))
      (pairLev (A := substTm σ A)
        (B := substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)
        (substTm σ a : PshTm Δ (elFib (substTm σ A))) b') := by
  have hstep : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
      (hu : u₁ = u₂) (t₁ : PshTm Δ (elFib u₁)) (t₂ : PshTm Δ (elFib u₂)),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep (sigmaCode_subst σ A B) _ _ fun e ↦ ?_
  have hb_pt : HEq (b.eval (σ.mapElements.obj e)) (b'.eval e) := by
    have hty : substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib (substTm σ A)) (𝟙 Δ)
        (substTm σ a : PshTm Δ (elFib (substTm σ A))))
        (elFib (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)) =
        substTy σ (substTy (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a) (elFib B)) := by
      have hsub : extSubst.{0, 0, max 1 w₁, w₁} (A := substTy σ (elFib A)) (𝟙 Δ) (substTm σ a) ≫
            liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A) =
          σ ≫ extSubst.{0, 0, max 1 w₁, w₁} (A := elFib A) (𝟙 Γ) a := by
        refine NatTrans.ext <| funext fun X ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦
          Sigma.ext rfl HEq.rfl
      exact (substTy_comp _ _ _).symm.trans
        ((congrArg (fun τ ↦ substTy τ (elFib B)) hsub).trans (substTy_comp _ _ _))
    have hs : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Δ} (hT : T₁ = T₂)
        (t₁ : PshTm Δ T₁) (t₂ : PshTm Δ T₂), HEq t₁ t₂ → HEq (t₁.eval e) (t₂.eval e) := by
      rintro _ _ rfl t₁ _ rfl; rfl
    exact (hs hty b' (substTm σ b) hb').symm
  dsimp only [pairLev]
  refine (cast_pshTm_eval_heq (elFib_sigmaCode A B).symm _ (σ.mapElements.obj e)).trans ?_
  refine (?_ : HEq _ _).trans
    (cast_pshTm_eval_heq (elFib_sigmaCode (substTm σ A)
      (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ (elFib A)) B)).symm _ e).symm
  exact heq_of_eq (Sigma.ext rfl hb_pt)

/-! ### Two-Level `Σ` CwF Wrappers -/

/-- Two-level dependent pair type `Σ (x : A), B` in the presheaf model. -/
noncomputable def pshSigma :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ),
      PshTwoTy ℓ (pshExt Γ A) → PshTwoTy ℓ Γ
  | false, _, A, B => ULift.up (sigmaCode.{0} A.down B.down)
  | true, _, A, B => sigmaCode.{1} A B

theorem pshSubTy_sigma {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) (B : PshTwoTy ℓ (pshExt Γ A)) :
    pshSubTy σ (pshSigma A B) =
      pshSigma (pshSubTy σ A) (pshSubTy (pshBaseCwF.liftSub σ A) B) := by
  cases ℓ with
  | false =>
    rw [pshLiftSub_false σ A]
    exact congrArg ULift.up (sigmaCode_subst.{0} σ A.down B.down)
  | true =>
    rw [pshLiftSub_true σ A]
    exact sigmaCode_subst.{1} σ A B

/-- Two-level dependent pair constructor `(a, b)` in the presheaf model. -/
noncomputable def pshPair :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ} {B : PshTwoTy ℓ (pshExt Γ A)}
      (a : PshTwoTm Γ A), PshTwoTm Γ (pshSubTy (pshBaseCwF.sub0Sub a) B) →
      PshTwoTm Γ (pshSigma A B)
  | false, Γ, A, B, a, b =>
    pairLev.{0} (A := A.down) (B := B.down) a
      (cast (congrArg (fun τ ↦ PshTm Γ (substTy τ (elFib B.down))) (pshSub0Sub_false a)) b)
  | true, Γ, A, B, a, b =>
    pairLev.{1} (A := A) (B := B) a
      (cast (congrArg (fun τ ↦ PshTm Γ (substTy τ (elFib B))) (pshSub0Sub_true a)) b)

/-- Two-level first projection `fst p` in the presheaf model. -/
noncomputable def pshFst :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ} {B : PshTwoTy ℓ (pshExt Γ A)},
      PshTwoTm Γ (pshSigma A B) → PshTwoTm Γ A
  | false, _, _, _, p => fstLev.{0} p
  | true, _, _, _, p => fstLev.{1} p

/-- Two-level second projection `snd p` in the presheaf model. -/
noncomputable def pshSnd :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ} {B : PshTwoTy ℓ (pshExt Γ A)}
      (p : PshTwoTm Γ (pshSigma A B)), PshTwoTm Γ (pshSubTy (pshBaseCwF.sub0Sub (pshFst p)) B)
  | false, Γ, _, B, p =>
    cast (congrArg (fun τ ↦ PshTm Γ (substTy τ (elFib B.down)))
      (pshSub0Sub_false (fstLev.{0} p)).symm) (sndLev.{0} p)
  | true, Γ, _, B, p =>
    cast (congrArg (fun τ ↦ PshTm Γ (substTy τ (elFib B)))
      (pshSub0Sub_true (fstLev.{1} p)).symm) (sndLev.{1} p)

theorem pshFst_pair {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (a : PshTwoTm Γ A) (b) :
    pshFst (pshPair (B := B) a b) = a := by
  cases ℓ with
  | false => exact fstLev_pairLev.{0} a _
  | true => exact fstLev_pairLev.{1} a _

theorem pshSnd_pair {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (a : PshTwoTm Γ A) (b) :
    HEq (pshSnd (pshPair (B := B) a b)) b := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false => exact (hc _ _).trans ((sndLev_pairLev.{0} a _).trans (hc _ b))
  | true => exact (hc _ _).trans ((sndLev_pairLev.{1} a _).trans (hc _ b))

theorem pshPair_eta {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (p : PshTwoTm Γ (pshSigma A B)) :
    pshPair (pshFst p) (pshSnd p) = p := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    exact (congrArg (pairLev.{0} (A := A.down) (B := B.down) (fstLev.{0} p))
      (hc _ (sndLev.{0} p))).trans (pairLev_eta.{0} p)
  | true =>
    exact (congrArg (pairLev.{1} (A := A) (B := B) (fstLev.{1} p))
      (hc _ (sndLev.{1} p))).trans (pairLev_eta.{1} p)

theorem pshSubTm_fst {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (σ : Δ ⟶ Γ) (p : PshTwoTm Γ (pshSigma A B)) :
    pshSubTm σ (pshFst p) =
      pshFst (pshBaseCwF.castTy (pshSubTy_sigma σ A B) (pshSubTm σ p)) := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    have hstep : ∀ (τ : pshExt Δ (pshSubTy σ A) ⟶ pshExt Γ A)
        (hτ : τ = liftSubst.{0, 0, 1, 0} σ (elFib A.down))
        (p' : PshTm Δ (elFib (sigmaCode.{0} (substTm σ A.down) (substTm τ B.down)))),
        HEq p' (substTm σ p) → substTm σ (fstLev.{0} p) = fstLev.{0} p' := by
      rintro _ rfl p' hp'
      have hp_eq : p' = cast (congrArg (fun u ↦ PshTm Δ (elFib u))
          (sigmaCode_subst.{0} σ A.down B.down)) (substTm σ p) :=
        eq_of_heq (hp'.trans (hc _ _).symm)
      rw [hp_eq]; exact subTm_fstLev.{0} σ p
    let p' : PshTwoTm Δ (pshSigma (pshSubTy σ A)
        (pshSubTy (pshBaseCwF.liftSub (ℓ := false) (Δ := Δ) (Γ := Γ) σ A) B)) :=
      pshBaseCwF.castTy (ℓ := false) (pshSubTy_sigma σ A B) (pshSubTm σ p)
    exact hstep _ (pshLiftSub_false σ A) p' (pshBaseCwF.castTy_heq (ℓ := false) _ _)
  | true =>
    have hstep : ∀ (τ : pshExt Δ (pshSubTy σ A) ⟶ pshExt Γ A)
        (hτ : τ = liftSubst.{0, 0, 1, 1} σ (elFib A))
        (p' : PshTm Δ (elFib (sigmaCode.{1} (substTm σ A) (substTm τ B)))),
        HEq p' (substTm σ p) → substTm σ (fstLev.{1} p) = fstLev.{1} p' := by
      rintro _ rfl p' hp'
      have hp_eq : p' = cast (congrArg (fun u ↦ PshTm Δ (elFib u))
          (sigmaCode_subst.{1} σ A B)) (substTm σ p) :=
        eq_of_heq (hp'.trans (hc _ _).symm)
      rw [hp_eq]; exact subTm_fstLev.{1} σ p
    let p' : PshTwoTm Δ (pshSigma (pshSubTy σ A)
        (pshSubTy (pshBaseCwF.liftSub (ℓ := true) (Δ := Δ) (Γ := Γ) σ A) B)) :=
      pshBaseCwF.castTy (ℓ := true) (pshSubTy_sigma σ A B) (pshSubTm σ p)
    exact hstep _ (pshLiftSub_true σ A) p' (pshBaseCwF.castTy_heq (ℓ := true) _ _)

theorem pshSubTm_snd {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (σ : Δ ⟶ Γ) (p : PshTwoTm Γ (pshSigma A B)) :
    HEq (pshSubTm σ (pshSnd p))
      (pshSnd (pshBaseCwF.castTy (pshSubTy_sigma σ A B) (pshSubTm σ p))) := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    have hstep : ∀ (τ : pshExt Δ (pshSubTy σ A) ⟶ pshExt Γ A)
        (hτ : τ = liftSubst.{0, 0, 1, 0} σ (elFib A.down))
        (p' : PshTm Δ (elFib (sigmaCode.{0} (substTm σ A.down) (substTm τ B.down)))),
        HEq p' (substTm σ p) → HEq (substTm σ (sndLev.{0} p)) (sndLev.{0} p') := by
      rintro _ rfl p' hp'
      have hp_eq : p' = cast (congrArg (fun u ↦ PshTm Δ (elFib u))
          (sigmaCode_subst.{0} σ A.down B.down)) (substTm σ p) :=
        eq_of_heq (hp'.trans (hc _ _).symm)
      rw [hp_eq]; exact subTm_sndLev.{0} σ p
    have hsub_cast : HEq (substTm σ (pshSnd (ℓ := false) p)) (substTm σ (sndLev.{0} p)) := by
      have hs : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Γ} (hT : T₁ = T₂) (t : PshTm Γ T₁),
          HEq (substTm σ (cast (congrArg (PshTm Γ) hT) t)) (substTm σ t) := by
        rintro _ _ rfl _; rfl
      exact hs (congrArg (fun τ ↦ substTy τ (elFib B.down)) (pshSub0Sub_false (fstLev.{0} p)).symm)
        (sndLev.{0} p)
    let p' : PshTwoTm Δ (pshSigma (pshSubTy σ A)
        (pshSubTy (pshBaseCwF.liftSub (ℓ := false) (Δ := Δ) (Γ := Γ) σ A) B)) :=
      pshBaseCwF.castTy (ℓ := false) (pshSubTy_sigma σ A B) (pshSubTm σ p)
    have hmid : HEq (substTm σ (sndLev.{0} p)) (sndLev.{0} p') :=
      hstep _ (pshLiftSub_false σ A) p' (pshBaseCwF.castTy_heq (ℓ := false) _ _)
    have htail : HEq (pshSnd (ℓ := false) p') (sndLev.{0} p') :=
      hc _ (sndLev.{0} p')
    exact hsub_cast.trans (hmid.trans htail.symm)
  | true =>
    have hstep : ∀ (τ : pshExt Δ (pshSubTy σ A) ⟶ pshExt Γ A)
        (hτ : τ = liftSubst.{0, 0, 1, 1} σ (elFib A))
        (p' : PshTm Δ (elFib (sigmaCode.{1} (substTm σ A) (substTm τ B)))),
        HEq p' (substTm σ p) → HEq (substTm σ (sndLev.{1} p)) (sndLev.{1} p') := by
      rintro _ rfl p' hp'
      have hp_eq : p' = cast (congrArg (fun u ↦ PshTm Δ (elFib u))
          (sigmaCode_subst.{1} σ A B)) (substTm σ p) :=
        eq_of_heq (hp'.trans (hc _ _).symm)
      rw [hp_eq]; exact subTm_sndLev.{1} σ p
    have hsub_cast : HEq (substTm σ (pshSnd (ℓ := true) p)) (substTm σ (sndLev.{1} p)) := by
      have hs : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Γ} (hT : T₁ = T₂) (t : PshTm Γ T₁),
          HEq (substTm σ (cast (congrArg (PshTm Γ) hT) t)) (substTm σ t) := by
        rintro _ _ rfl _; rfl
      exact hs (congrArg (fun τ ↦ substTy τ (elFib B)) (pshSub0Sub_true (fstLev.{1} p)).symm)
        (sndLev.{1} p)
    let p' : PshTwoTm Δ (pshSigma (pshSubTy σ A)
        (pshSubTy (pshBaseCwF.liftSub (ℓ := true) (Δ := Δ) (Γ := Γ) σ A) B)) :=
      pshBaseCwF.castTy (ℓ := true) (pshSubTy_sigma σ A B) (pshSubTm σ p)
    have hmid : HEq (substTm σ (sndLev.{1} p)) (sndLev.{1} p') :=
      hstep _ (pshLiftSub_true σ A) p' (pshBaseCwF.castTy_heq (ℓ := true) _ _)
    have htail : HEq (pshSnd (ℓ := true) p') (sndLev.{1} p') :=
      hc _ (sndLev.{1} p')
    exact hsub_cast.trans (hmid.trans htail.symm)

theorem pshSubTm_pair {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {B : PshTwoTy ℓ (pshExt Γ A)} (σ : Δ ⟶ Γ) (a : PshTwoTm Γ A)
    (b : PshTwoTm Γ (pshSubTy (pshBaseCwF.sub0Sub a) B)) :
    HEq (pshSubTm σ (pshPair (B := B) a b))
      (pshPair (B := pshSubTy (pshBaseCwF.liftSub σ A) B) (pshSubTm σ a)
        (pshBaseCwF.castTy
          ((pshSubTy_comp _ _ B).trans
            ((congrArg (fun ρ ↦ pshSubTy ρ B) (pshBaseCwF.compSub_sub0Sub_eq σ a)).trans
              (pshSubTy_comp _ _ B).symm))
          (pshSubTm σ b))) := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    have hstep : ∀ (τ : pshExt Δ (pshSubTy σ A) ⟶ pshExt Γ A)
        (hτ : τ = liftSubst.{0, 0, 1, 0} σ (elFib A.down))
        (b' : PshTm Δ (substTy (extSubst.{0, 0, 1, 0} (A := elFib (substTm σ A.down)) (𝟙 Δ)
          (substTm σ a)) (elFib (substTm τ B.down)))),
        HEq b' (substTm σ b) →
        HEq (substTm σ (pshPair (ℓ := false) (B := B) a b))
          (pairLev.{0} (A := substTm σ A.down) (B := substTm τ B.down) (substTm σ a) b') := by
      rintro _ rfl b' hb'
      have hb_cast : HEq (substTm σ (cast (congrArg (fun ρ ↦ PshTm Γ (substTy ρ (elFib B.down)))
          (pshSub0Sub_false a)) b)) (substTm σ b) := by
        have hs : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Γ} (hT : T₁ = T₂) (t : PshTm Γ T₁),
            HEq (substTm σ (cast (congrArg (PshTm Γ) hT) t)) (substTm σ t) := by
          rintro _ _ rfl _; rfl
        exact hs (congrArg (fun ρ ↦ substTy ρ (elFib B.down)) (pshSub0Sub_false a)) b
      exact subTm_pairLev.{0} σ a _ b' (hb'.trans hb_cast.symm)
    exact hstep _ (pshLiftSub_false σ A) _
      ((hc _ _).trans (pshBaseCwF.castTy_heq (ℓ := false) _ _))
  | true =>
    have hstep : ∀ (τ : pshExt Δ (pshSubTy σ A) ⟶ pshExt Γ A)
        (hτ : τ = liftSubst.{0, 0, 1, 1} σ (elFib A))
        (b' : PshTm Δ (substTy (extSubst.{0, 0, 1, 1} (A := elFib (substTm σ A)) (𝟙 Δ)
          (substTm σ a)) (elFib (substTm τ B)))),
        HEq b' (substTm σ b) →
        HEq (substTm σ (pshPair (ℓ := true) (B := B) a b))
          (pairLev.{1} (A := substTm σ A) (B := substTm τ B) (substTm σ a) b') := by
      rintro _ rfl b' hb'
      have hb_cast : HEq (substTm σ (cast (congrArg (fun ρ ↦ PshTm Γ (substTy ρ (elFib B)))
          (pshSub0Sub_true a)) b)) (substTm σ b) := by
        have hs : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Γ} (hT : T₁ = T₂) (t : PshTm Γ T₁),
            HEq (substTm σ (cast (congrArg (PshTm Γ) hT) t)) (substTm σ t) := by
          rintro _ _ rfl _; rfl
        exact hs (congrArg (fun ρ ↦ substTy ρ (elFib B)) (pshSub0Sub_true a)) b
      exact subTm_pairLev.{1} σ a _ b' (hb'.trans hb_cast.symm)
    exact hstep _ (pshLiftSub_true σ A) _
      ((hc _ _).trans (pshBaseCwF.castTy_heq (ℓ := true) _ _))

end SigmaFormer

end Papers.arxiv_1606_05223
