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
# Strict Presheaf `Path` Type Former via `PathUnivCtx`

This module constructs strictly substitution-stable fibrant codes and term operations for
cubical `Path` types at any universe level `w₁` over `CubeOmega := Cube × ℕ` by pulling back
from the universal presheaf context `PathUnivCtx` of fibrant types with two endpoints `(A, t, u)`.

## Main definitions

- `PathUnivCtx`, `classifyPath`: universal context of fibrant types with endpoints.
- `pathCode`, `plamLev`, `pappLev`: fibrant `Path`-types with strict `pathCode_subst`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe w₁

section PathFormer

/-- Local De Morgan algebra instance on the interval presheaf `omegaInterval`. -/
local instance instDeMorganOmegaPath (X : CubeOmegaᵒᵖ) :
    DeMorganAlgebra (omegaInterval.carrier.obj X) :=
  omegaInterval.algebra X

/-- Local De Morgan algebra instance on the interval presheaf type `intervalTy`. -/
local instance instDeMorganIntervalPath {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (e : Γ.Elements) :
    DeMorganAlgebra ((intervalTy omegaInterval Γ).obj e) :=
  omegaInterval.algebra e.obj

/-- A fibrant type with two endpoints `(A, t, u)` over `yoneda X`. -/
@[ext]
structure PathTriple (X : CubeOmegaᵒᵖ) : Type (w₁ + 1) where
  /-- The ambient fibrant type over `yoneda X`. -/
  ty : FibTy.{0, 0, 0, w₁} omegaInterval (yoneda.obj X.unop)
  /-- The left endpoint `t` at `0`. -/
  lhs : ty.ty.obj (elMk X (𝟙 X.unop))
  /-- The right endpoint `u` at `1`. -/
  rhs : ty.ty.obj (elMk X (𝟙 X.unop))

/-- Restriction of a `PathTriple` along `f : X ⟶ Y`. -/
@[expose]
def PathTriple.restrict {X Y : CubeOmegaᵒᵖ} (f : X ⟶ Y) (p : PathTriple.{w₁} X) :
    PathTriple.{w₁} Y where
  ty := substFibTy (yoneda.map f.unop) p.ty
  lhs := p.ty.ty.map (elHom f (by
    change f.unop ≫ 𝟙 X.unop = 𝟙 Y.unop ≫ f.unop; simp)) p.lhs
  rhs := p.ty.ty.map (elHom f (by
    change f.unop ≫ 𝟙 X.unop = 𝟙 Y.unop ≫ f.unop; simp)) p.rhs

theorem pathTriple_restrict_id {X : CubeOmegaᵒᵖ} (p : PathTriple.{w₁} X) :
    p.restrict (𝟙 X) = p := by
  have ht : substFibTy (yoneda.map (𝟙 X.unop)) p.ty = p.ty := by
    rw [yoneda.map_id, substFibTy_id]
  have hstep : ∀ (t₁ t₂ : FibTy.{0, 0, 0, w₁} omegaInterval (yoneda.obj X.unop)) (h : t₁ = t₂)
      (a₁ : t₁.ty.obj (elMk X (𝟙 X.unop))) (a₂ : t₂.ty.obj (elMk X (𝟙 X.unop)))
      (b₁ : t₁.ty.obj (elMk X (𝟙 X.unop))) (b₂ : t₂.ty.obj (elMk X (𝟙 X.unop))),
      HEq a₁ a₂ → HEq b₁ b₂ → (⟨t₁, a₁, b₁⟩ : PathTriple.{w₁} X) = ⟨t₂, a₂, b₂⟩ := by
    rintro _ _ rfl _ _ _ _ rfl rfl; rfl
  have hE : (elMk X (𝟙 X.unop ≫ 𝟙 X.unop) : (yoneda.obj X.unop).Elements) =
      elMk X (𝟙 X.unop) := el_ext_rfl (Category.id_comp _)
  have hpt : ∀ (x : p.ty.ty.obj (elMk X (𝟙 X.unop))),
      HEq (p.ty.ty.map (elHom (𝟙 X) (by
        change 𝟙 X.unop ≫ 𝟙 X.unop = 𝟙 X.unop ≫ 𝟙 X.unop; rfl) :
        (elMk X (𝟙 X.unop) : (yoneda.obj X.unop).Elements) ⟶
          elMk X (𝟙 X.unop ≫ 𝟙 X.unop)) x) x := fun x ↦ by
    have hm : (elHom (𝟙 X) (by
        change 𝟙 X.unop ≫ 𝟙 X.unop = 𝟙 X.unop ≫ 𝟙 X.unop; rfl) :
        (elMk X (𝟙 X.unop) : (yoneda.obj X.unop).Elements) ⟶
          elMk X (𝟙 X.unop ≫ 𝟙 X.unop)) = eqToHom hE.symm :=
      Functor.Elements.Hom.ext (by simp)
    rw [hm]
    exact (heq_of_map_eqToHom p.ty.ty hE.symm rfl).symm
  exact hstep _ _ ht _ _ _ _ (hpt p.lhs) (hpt p.rhs)

theorem pathTriple_restrict_comp {X Y Z : CubeOmegaᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (p : PathTriple.{w₁} X) :
    p.restrict (f ≫ g) = (p.restrict f).restrict g := by
  have ht : substFibTy (yoneda.map (f ≫ g).unop) p.ty =
      substFibTy (yoneda.map g.unop) (substFibTy (yoneda.map f.unop) p.ty) := by
    rw [unop_comp, yoneda.map_comp, substFibTy_comp]
  have hstep : ∀ (t₁ t₂ : FibTy.{0, 0, 0, w₁} omegaInterval (yoneda.obj Z.unop)) (h : t₁ = t₂)
      (a₁ : t₁.ty.obj (elMk Z (𝟙 Z.unop))) (a₂ : t₂.ty.obj (elMk Z (𝟙 Z.unop)))
      (b₁ : t₁.ty.obj (elMk Z (𝟙 Z.unop))) (b₂ : t₂.ty.obj (elMk Z (𝟙 Z.unop))),
      HEq a₁ a₂ → HEq b₁ b₂ → (⟨t₁, a₁, b₁⟩ : PathTriple.{w₁} Z) = ⟨t₂, a₂, b₂⟩ := by
    rintro _ _ rfl _ _ _ _ rfl rfl; rfl
  have hE : (elMk Z (𝟙 Z.unop ≫ (f ≫ g).unop) : (yoneda.obj X.unop).Elements) =
      elMk Z ((𝟙 Z.unop ≫ g.unop) ≫ f.unop) := el_ext_rfl (by simp)
  have hpt : ∀ (x : p.ty.ty.obj (elMk X (𝟙 X.unop))),
      HEq (p.ty.ty.map (elHom (f ≫ g) (by simp) :
          (elMk X (𝟙 X.unop) : (yoneda.obj X.unop).Elements) ⟶
            elMk Z (𝟙 Z.unop ≫ (f ≫ g).unop)) x)
        (p.ty.ty.map (elHom g (by simp) :
          (elMk Y (𝟙 Y.unop ≫ f.unop) : (yoneda.obj X.unop).Elements) ⟶
            elMk Z ((𝟙 Z.unop ≫ g.unop) ≫ f.unop))
          (p.ty.ty.map (elHom f (by simp) :
            (elMk X (𝟙 X.unop) : (yoneda.obj X.unop).Elements) ⟶
              elMk Y (𝟙 Y.unop ≫ f.unop)) x)) := fun x ↦ by
    refine heq_of_map_eqToHom p.ty.ty hE ?_
    rw [← map_comp_apply p.ty.ty, ← map_comp_apply p.ty.ty]
    exact map_eq_of_hom_eq p.ty.ty (by simp) x
  exact hstep _ _ ht _ _ _ _ (hpt p.lhs) (hpt p.rhs)

/-- Universal presheaf context `PathUnivCtx.{w₁}` of fibrant types with two endpoints. -/
@[expose]
def PathUnivCtx : PshCtx.{0, 0, w₁ + 1} CubeOmega where
  obj X := PathTriple.{w₁} X
  map f := TypeCat.ofHom (PathTriple.restrict f)
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ pathTriple_restrict_id p
  map_comp f g :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ pathTriple_restrict_comp f g p

/-- Universal path base-type code over `PathUnivCtx`. -/
@[expose]
def univPathBaseCode : PshTm PathUnivCtx.{w₁}
    (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval PathUnivCtx.{w₁}) where
  eval e := e.val.ty
  naturality f := congrArg PathTriple.ty f.map_val

/-- Universal path base type. -/
abbrev univPathBase : PshTy.{0, 0, w₁ + 1, w₁} PathUnivCtx.{w₁} :=
  elFib univPathBaseCode.{w₁}

/-- Universal left endpoint term over `PathUnivCtx`. -/
@[expose]
def univPathLhs : PshTm PathUnivCtx.{w₁} univPathBase.{w₁} where
  eval e := e.val.lhs
  naturality {e₁ e₂} f := by
    have h := f.map_val
    have hstep : ∀ (p₁ p₂ : PathTriple.{w₁} e₂.obj) (hp : p₁ = p₂),
        cast (congrArg (fun q : PathTriple.{w₁} e₂.obj ↦
          q.ty.ty.obj (elMk e₂.obj (𝟙 e₂.obj.unop))) hp) p₁.lhs = p₂.lhs := by
      rintro _ _ rfl; rfl
    exact hstep (e₁.val.restrict f.hom) e₂.val h

/-- Universal right endpoint term over `PathUnivCtx`. -/
@[expose]
def univPathRhs : PshTm PathUnivCtx.{w₁} univPathBase.{w₁} where
  eval e := e.val.rhs
  naturality {e₁ e₂} f := by
    have h := f.map_val
    have hstep : ∀ (p₁ p₂ : PathTriple.{w₁} e₂.obj) (hp : p₁ = p₂),
        cast (congrArg (fun q : PathTriple.{w₁} e₂.obj ↦
          q.ty.ty.obj (elMk e₂.obj (𝟙 e₂.obj.unop))) hp) p₁.rhs = p₂.rhs := by
      rintro _ _ rfl; rfl
    exact hstep (e₁.val.restrict f.hom) e₂.val h

/-- Universal `Path`-type code over `PathUnivCtx`. -/
noncomputable def univPathCode :
    PshTm PathUnivCtx.{w₁} (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval PathUnivCtx.{w₁}) :=
  codeFibTy ⟨pathTy omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁},
    pathCompStruct omegaInterval_isDisjunctive (compFib univPathBaseCode.{w₁})
      univPathLhs.{w₁} univPathRhs.{w₁}⟩

/-- Classifying morphism `liftCtx Γ ⟶ PathUnivCtx` for `(A, t, u)`. -/
@[expose]
def classifyPath {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t u : PshTm Γ (elFib A)) : liftCtx.{w₁} Γ ⟶ PathUnivCtx.{w₁} where
  app X := TypeCat.ofHom fun ρ ↦
    ⟨A.eval (elMk X ρ.down), t.eval (elMk X ρ.down), u.eval (elMk X ρ.down)⟩
  naturality {X Y} f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ by
    let e₁ : Γ.Elements := elMk X ρ.down
    let e₂ : Γ.Elements := elMk Y (Γ.map f ρ.down)
    let hf : e₁ ⟶ e₂ := elHom f rfl
    have ht : substFibTy (yoneda.map f.unop) (A.eval e₁) = A.eval e₂ := A.naturality hf
    have hstep : ∀ (t₁ t₂ : FibTy.{0, 0, 0, w₁} omegaInterval (yoneda.obj Y.unop)) (h : t₁ = t₂)
        (a₁ : t₁.ty.obj (elMk Y (𝟙 Y.unop))) (a₂ : t₂.ty.obj (elMk Y (𝟙 Y.unop)))
        (b₁ : t₁.ty.obj (elMk Y (𝟙 Y.unop))) (b₂ : t₂.ty.obj (elMk Y (𝟙 Y.unop))),
        HEq a₁ a₂ → HEq b₁ b₂ → (⟨t₁, a₁, b₁⟩ : PathTriple.{w₁} Y) = ⟨t₂, a₂, b₂⟩ := by
      rintro _ _ rfl _ _ _ _ rfl rfl; rfl
    have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
      rintro _ _ rfl _; rfl
    refine (hstep _ _ ht _ _ _ _ ?_ ?_).symm
    · exact (hc _ _).symm.trans (heq_of_eq (t.naturality hf))
    · exact (hc _ _).symm.trans (heq_of_eq (u.naturality hf))

theorem classifyPath_subst {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t u : PshTm Γ (elFib A)) :
    liftCtxMap.{w₁} σ ≫ classifyPath A t u =
      classifyPath (substTm σ A) (substTm σ t) (substTm σ u) :=
  rfl

/-- Fibrant `Path`-type code at level `w₁`. -/
noncomputable def pathCode {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t u : PshTm Γ (elFib A)) :
    PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ) :=
  downUnivTm (substTm (classifyPath A t u) univPathCode.{w₁})

theorem pathCode_subst {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t u : PshTm Γ (elFib A)) :
    substTm σ (pathCode A t u) = pathCode (substTm σ A) (substTm σ t) (substTm σ u) := by
  dsimp only [pathCode]
  rw [← downUnivTm_substTm, ← substTm_comp, classifyPath_subst]

theorem elFib_pathCode {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t u : PshTm Γ (elFib A)) :
    elFib (pathCode A t u) =
      liftElem.{w₁} Γ ⋙ (classifyPath A t u).mapElements ⋙
        pathTy omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} := by
  dsimp only [pathCode, univPathCode]
  rw [elFib_downUnivTm, elFib_substTm, elFib_codeFibTy_eq]

private theorem classifyPath_elemRestrict {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t u : PshTm Γ (elFib A)) (e : Γ.Elements) {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y) :
    elemRestrict ((classifyPath A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e)) g =
      (classifyPath A t u).mapElements.obj ((liftElem.{w₁} Γ).obj (elemRestrict e g)) :=
  el_ext_rfl (congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
    ((classifyPath A t u).naturality g))) ((liftElem.{w₁} Γ).obj e).val).symm

/-- Polymorphic interval context extension at universe `max 1 w₁` (defeq to `pshExtI` at `0, 1`). -/
abbrev extILev (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) : PshCtx.{0, 0, max 1 w₁} CubeOmega :=
  extCtx.{0, 0, max 1 w₁, 0} Γ (intervalTy omegaInterval Γ)

/-- Polymorphic interval weakening projection (defeq to `pshWkI` at `w₁ = 0, 1`). -/
abbrev wkILev (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) : extILev.{w₁} Γ ⟶ Γ :=
  projCtx.{0, 0, max 1 w₁, 0} Γ (intervalTy omegaInterval Γ)

/-- Polymorphic interval variable `i` (defeq to `pshVarI` at `w₁ = 0, 1`). -/
abbrev varILev (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) :
    PshTm (extILev.{w₁} Γ) (intervalTy omegaInterval (extILev.{w₁} Γ)) :=
  var0.{0, 0, max 1 w₁, 0} Γ (intervalTy omegaInterval Γ)

/-- Polymorphic interval substitution extension (defeq to `pshExtISub` at `w₁ = 0, 1`). -/
abbrev extISubLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (r : PshTm Δ (intervalTy omegaInterval Δ)) : Δ ⟶ extILev.{w₁} Γ :=
  extSubst.{0, 0, max 1 w₁, 0} σ r

/-- Polymorphic interval endpoint `0` (defeq to `pshI0` at `w₁ = 0, 1`). -/
@[expose]
def i0Lev (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) : PshTm Γ (intervalTy omegaInterval Γ) where
  eval e := (⊥ : omegaInterval.carrier.obj e.obj)
  naturality f := omegaInterval.map_bot f.hom

/-- Polymorphic interval endpoint `1` (defeq to `pshI1` at `w₁ = 0, 1`). -/
@[expose]
def i1Lev (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) : PshTm Γ (intervalTy omegaInterval Γ) where
  eval e := (⊤ : omegaInterval.carrier.obj e.obj)
  naturality f := omegaInterval.map_top f.hom

/-- Raw uncasted path abstraction in `pathTy` over `classifyPath`. -/
private noncomputable def plamRaw {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t : PshTm (extILev.{w₁} Γ) (substTy (wkILev.{w₁} Γ) (elFib A))) :
    PshTm Γ (liftElem.{w₁} Γ ⋙
      (classifyPath.{w₁} A
        (substTm (extISubLev.{w₁} (𝟙 Γ) (i0Lev.{w₁} Γ)) t : PshTm Γ (elFib A))
        (substTm (extISubLev.{w₁} (𝟙 Γ) (i1Lev.{w₁} Γ)) t : PshTm Γ (elFib A))).mapElements ⋙
      pathTy omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁}) :=
  let t₀ : PshTm Γ (elFib A) := substTm (extISubLev.{w₁} (𝟙 Γ) (i0Lev.{w₁} Γ)) t
  let t₁ : PshTm Γ (elFib A) := substTm (extISubLev.{w₁} (𝟙 Γ) (i1Lev.{w₁} Γ)) t
  { eval := fun e ↦
      { atI := fun {Y} g r ↦
          cast (congrArg univPathBase.{w₁}.obj
            (classifyPath_elemRestrict.{w₁} A t₀ t₁ e g)).symm
            (t.eval (extEl Y (Γ.map g e.val) r))
        natural := fun {Y Z} g k r ↦ by
          let g' : e.obj ⟶ Y := g
          have hE1 := classifyPath_elemRestrict.{w₁} A t₀ t₁ e g'
          have hE2 := classifyPath_elemRestrict.{w₁} A t₀ t₁ e (g' ≫ k)
          let mI : (extEl Y (Γ.map g' e.val) r : (extILev.{w₁} Γ).Elements) ⟶
              extEl Z (Γ.map (g' ≫ k) e.val) (omegaInterval.carrier.map k r) :=
            elHom k (Sigma.ext (map_comp_apply Γ g' k e.val).symm (heq_of_eq rfl))
          have htnat : (elFib A).map (homRestrictComp e g' k)
              (t.eval (extEl Y (Γ.map g' e.val) r)) =
              t.eval (extEl Z (Γ.map (g' ≫ k) e.val) (omegaInterval.carrier.map k r)) :=
            (map_eq_of_hom_eq (elFib A) rfl _).trans (t.naturality mI)
          have hstep : ∀ {p₁ p₂ q₁ q₂ : PathUnivCtx.{w₁}.Elements}
              (hp : p₁ = p₂) (hq : q₁ = q₂) (m₁ : p₁ ⟶ q₁) (m₂ : p₂ ⟶ q₂)
              (hm : HEq m₁.hom m₂.hom) (x : univPathBase.{w₁}.obj p₂),
              univPathBase.{w₁}.map m₁ (cast (congrArg univPathBase.{w₁}.obj hp).symm x) =
                cast (congrArg univPathBase.{w₁}.obj hq).symm (univPathBase.{w₁}.map m₂ x) := by
            rintro _ _ _ _ rfl rfl m₁ m₂ hm x
            exact map_eq_of_hom_eq univPathBase.{w₁} (eq_of_heq hm) x
          exact (hstep hE1 hE2
            (homRestrictComp
              ((classifyPath.{w₁} A t₀ t₁).mapElements.obj ((liftElem.{w₁} Γ).obj e)) g' k)
            ((classifyPath.{w₁} A t₀ t₁).mapElements.map
              ((liftElem.{w₁} Γ).map (homRestrictComp e g' k)))
            (heq_of_eq rfl) _).trans (congrArg (cast _) htnat)
        at_zero := fun {Y} g ↦ by
          have hE := classifyPath_elemRestrict.{w₁} A t₀ t₁ e g
          have hstep : ∀ {p₁ p₂ : PathUnivCtx.{w₁}.Elements} (hp : p₁ = p₂),
              cast (congrArg univPathBase.{w₁}.obj hp).symm (univPathLhs.{w₁}.eval p₂) =
                univPathLhs.{w₁}.eval p₁ := by rintro _ _ rfl; rfl
          exact hstep hE
        at_one := fun {Y} g ↦ by
          have hE := classifyPath_elemRestrict.{w₁} A t₀ t₁ e g
          have hstep : ∀ {p₁ p₂ : PathUnivCtx.{w₁}.Elements} (hp : p₁ = p₂),
              cast (congrArg univPathBase.{w₁}.obj hp).symm (univPathRhs.{w₁}.eval p₂) =
                univPathRhs.{w₁}.eval p₁ := by rintro _ _ rfl; rfl
          exact hstep hE }
    naturality := fun {e₁ e₂} h ↦ by
      apply PathElem.ext; funext Y g r
      let g' : e₂.obj ⟶ Y := g
      have hE1 := classifyPath_elemRestrict.{w₁} A t₀ t₁ e₁ (h.hom ≫ g')
      have hE2 := classifyPath_elemRestrict.{w₁} A t₀ t₁ e₂ g'
      let mI : (extEl Y (Γ.map (h.hom ≫ g') e₁.val) r : (extILev.{w₁} Γ).Elements) ⟶
          extEl Y (Γ.map g' e₂.val) r :=
        elHom (𝟙 Y) (Sigma.ext (by
          change Γ.map (𝟙 Y) (Γ.map (h.hom ≫ g') e₁.val) = Γ.map g' e₂.val
          rw [map_id_apply, map_comp_apply Γ, h.map_val])
          (heq_of_eq (map_id_apply omegaInterval.carrier r)))
      have htnat : (elFib A).map (homRestrictShift h g')
          (t.eval (extEl Y (Γ.map (h.hom ≫ g') e₁.val) r)) =
          t.eval (extEl Y (Γ.map g' e₂.val) r) :=
        (map_eq_of_hom_eq (elFib A) rfl _).trans (t.naturality mI)
      have hstep : ∀ {p₁ p₂ q₁ q₂ : PathUnivCtx.{w₁}.Elements}
          (hp : p₁ = p₂) (hq : q₁ = q₂) (m₁ : p₁ ⟶ q₁) (m₂ : p₂ ⟶ q₂)
          (hm : HEq m₁.hom m₂.hom) (x : univPathBase.{w₁}.obj p₂),
          univPathBase.{w₁}.map m₁ (cast (congrArg univPathBase.{w₁}.obj hp).symm x) =
            cast (congrArg univPathBase.{w₁}.obj hq).symm (univPathBase.{w₁}.map m₂ x) := by
        rintro _ _ _ _ rfl rfl m₁ m₂ hm x
        exact map_eq_of_hom_eq univPathBase.{w₁} (eq_of_heq hm) x
      exact (hstep hE1 hE2
        (homRestrictShift ((classifyPath.{w₁} A t₀ t₁).mapElements.map ((liftElem.{w₁} Γ).map h))
          g')
        ((classifyPath.{w₁} A t₀ t₁).mapElements.map
          ((liftElem.{w₁} Γ).map (homRestrictShift h g')))
        (heq_of_eq rfl) _).trans (congrArg (cast _) htnat) }

/-- Path abstraction `plam A t : Tm Γ (pathCode A t[0/i] t[1/i])` at level `w₁`. -/
noncomputable def plamLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t : PshTm (extILev.{w₁} Γ) (substTy (wkILev.{w₁} Γ) (elFib A))) :
    PshTm Γ (elFib (pathCode.{w₁} A
      (substTm (extISubLev.{w₁} (𝟙 Γ) (i0Lev.{w₁} Γ)) t : PshTm Γ (elFib A))
      (substTm (extISubLev.{w₁} (𝟙 Γ) (i1Lev.{w₁} Γ)) t : PshTm Γ (elFib A)))) :=
  cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A _ _).symm) (plamRaw A t)

private theorem plamLev_eval_heq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t : PshTm (extILev.{w₁} Γ) (substTy (wkILev.{w₁} Γ) (elFib A))) (e : Γ.Elements) :
    HEq ((plamLev A t).eval e) ((plamRaw A t).eval e) := by
  have h1 : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
      HEq ((cast (congrArg (PshTm Γ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
  exact h1 (elFib_pathCode.{w₁} A _ _).symm (plamRaw A t)

private def pathIdHom (ep : PathUnivCtx.{w₁}.Elements) : elemRestrict ep (𝟙 ep.obj) ⟶ ep :=
  elHom (𝟙 ep.obj) (by
    change PathUnivCtx.{w₁}.map (𝟙 ep.obj) (PathUnivCtx.{w₁}.map (𝟙 ep.obj) ep.val) = ep.val
    rw [map_id_apply, map_id_apply])

private theorem pathElem_eval_natural {ep₁ ep₂ : PathUnivCtx.{w₁}.Elements} (hp : ep₁ ⟶ ep₂)
    (q₁ : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} ep₁)
    (q₂ : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} ep₂)
    (hq : (pathTy omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁}).map hp q₁ = q₂)
    (r₁ : omegaInterval.carrier.obj ep₁.obj) (r₂ : omegaInterval.carrier.obj ep₂.obj)
    (hr : omegaInterval.carrier.map hp.hom r₁ = r₂) :
    univPathBase.{w₁}.map hp (univPathBase.{w₁}.map (pathIdHom ep₁) (q₁.atI (𝟙 ep₁.obj) r₁)) =
      univPathBase.{w₁}.map (pathIdHom ep₂) (q₂.atI (𝟙 ep₂.obj) r₂) := by
  have hpnat : univPathBase.{w₁}.map (homRestrictShift hp (𝟙 ep₂.obj))
      (q₁.atI (hp.hom ≫ 𝟙 ep₂.obj) r₂) = q₂.atI (𝟙 ep₂.obj) r₂ :=
    congrArg (fun q : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁}
      univPathRhs.{w₁} ep₂ ↦ q.atI (𝟙 ep₂.obj) r₂) hq
  have hnatp := q₁.natural (𝟙 ep₁.obj) hp.hom r₁
  rw [← hpnat, ← map_comp_apply univPathBase.{w₁}, ← map_comp_apply univPathBase.{w₁}]
  have hstep : ∀ (g₁ g₂ : ep₁.obj ⟶ ep₂.obj) (hg : g₁ = g₂)
      (s₁ s₂ : omegaInterval.carrier.obj ep₂.obj) (hs : s₁ = s₂)
      (m₁ : elemRestrict ep₁ g₁ ⟶ ep₂) (m₂ : elemRestrict ep₁ g₂ ⟶ ep₂)
      (hm : m₁.hom = m₂.hom),
      univPathBase.{w₁}.map m₁ (q₁.atI g₁ s₁) = univPathBase.{w₁}.map m₂ (q₁.atI g₂ s₂) := by
    rintro _ _ rfl _ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq univPathBase.{w₁} hm _
  let m₁ : elemRestrict ep₁ (𝟙 ep₁.obj ≫ hp.hom) ⟶ ep₂ := elHom (𝟙 ep₂.obj) (by
    rw [map_id_apply, Category.id_comp]; exact hp.map_val)
  have hlhs :
      univPathBase.{w₁}.map (pathIdHom ep₁ ≫ hp) (q₁.atI (𝟙 ep₁.obj) r₁) =
      univPathBase.{w₁}.map m₁
        (q₁.atI (𝟙 ep₁.obj ≫ hp.hom) (omegaInterval.carrier.map hp.hom r₁)) := by
    rw [← hnatp, ← map_comp_apply univPathBase.{w₁}]
    exact map_eq_of_hom_eq univPathBase.{w₁} (by simp [pathIdHom, homRestrictComp_hom, m₁]) _
  rw [hlhs]
  exact hstep (𝟙 ep₁.obj ≫ hp.hom) (hp.hom ≫ 𝟙 ep₂.obj) (by simp) _ r₂ hr m₁ _
    (by simp [pathIdHom, homRestrictShift_hom, m₁])

/-- Path application `papp p r : Tm Γ A` at level `w₁`. -/
noncomputable def pappLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)}
    (p : PshTm Γ (elFib (pathCode.{w₁} A t u))) (r : PshTm Γ (intervalTy omegaInterval Γ)) :
    PshTm Γ (elFib A) where
  eval e :=
    let p' := cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A t u)) p
    let ep := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e)
    let q : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} ep :=
      p'.eval e
    univPathBase.{w₁}.map (pathIdHom ep) (q.atI (𝟙 ep.obj) (r.eval e))
  naturality {e₁ e₂} h :=
    let p' := cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A t u)) p
    let ep₁ := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e₁)
    let ep₂ := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e₂)
    let hp : ep₁ ⟶ ep₂ := (classifyPath.{w₁} A t u).mapElements.map ((liftElem.{w₁} Γ).map h)
    pathElem_eval_natural hp (p'.eval e₁) (p'.eval e₂) (p'.naturality h) (r.eval e₁) (r.eval e₂)
      (r.naturality h)

theorem pappLev_plamLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t : PshTm (extILev.{w₁} Γ) (substTy (wkILev.{w₁} Γ) (elFib A)))
    (r : PshTm Γ (intervalTy omegaInterval Γ)) :
    pappLev (plamLev A t) r = substTm (extISubLev.{w₁} (𝟙 Γ) r) t := by
  apply PshTm.ext; funext e
  rw [substTm_eval]
  dsimp only [pappLev, plamLev, plamRaw]
  have hc_inv : ∀ {α β : Type (max 1 w₁)} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    rintro _ _ rfl _; rfl
  rw [hc_inv]
  let t₀ : PshTm Γ (elFib A) := substTm (extISubLev.{w₁} (𝟙 Γ) (i0Lev.{w₁} Γ)) t
  let t₁ : PshTm Γ (elFib A) := substTm (extISubLev.{w₁} (𝟙 Γ) (i1Lev.{w₁} Γ)) t
  let ep := (classifyPath.{w₁} A t₀ t₁).mapElements.obj ((liftElem.{w₁} Γ).obj e)
  have hE := classifyPath_elemRestrict.{w₁} A t₀ t₁ e (𝟙 e.obj)
  have hstep : ∀ {p₁ p₂ : PathUnivCtx.{w₁}.Elements} (hp : p₁ = p₂)
      (m₁ : p₁ ⟶ ep) (m₂ : p₂ ⟶ ep) (hm : HEq m₁.hom m₂.hom) (x : univPathBase.{w₁}.obj p₂),
      univPathBase.{w₁}.map m₁ (cast (congrArg univPathBase.{w₁}.obj hp).symm x) =
        univPathBase.{w₁}.map m₂ x := by
    rintro _ _ rfl m₁ m₂ hm x; exact map_eq_of_hom_eq univPathBase.{w₁} (eq_of_heq hm) x
  let mI : (extEl e.obj (Γ.map (𝟙 e.obj) e.val) (r.eval e) : (extILev.{w₁} Γ).Elements) ⟶
      extEl e.obj e.val (r.eval e) :=
    elHom (𝟙 e.obj) (Sigma.ext (by
      change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
      rw [map_id_apply, map_id_apply])
      (heq_of_eq (map_id_apply omegaInterval.carrier (r.eval e))))
  exact (hstep hE _ ((classifyPath.{w₁} A t₀ t₁).mapElements.map ((liftElem.{w₁} Γ).map
    (elHom (𝟙 e.obj) (by
      change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
      rw [map_id_apply, map_id_apply]) : elemRestrict e (𝟙 e.obj) ⟶ e)))
    (heq_of_eq rfl) _).trans ((map_eq_of_hom_eq (elFib A) rfl _).trans (t.naturality mI))

theorem pappLev_i0 {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)}
    (p : PshTm Γ (elFib (pathCode.{w₁} A t u))) : pappLev p (i0Lev.{w₁} Γ) = t := by
  apply PshTm.ext; funext e
  let p' := cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A t u)) p
  let ep := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e)
  let q : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} ep :=
    p'.eval e
  exact (congrArg (univPathBase.{w₁}.map _) (q.at_zero (𝟙 ep.obj))).trans
    (univPathLhs.{w₁}.naturality _)

theorem pappLev_i1 {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)}
    (p : PshTm Γ (elFib (pathCode.{w₁} A t u))) : pappLev p (i1Lev.{w₁} Γ) = u := by
  apply PshTm.ext; funext e
  let p' := cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A t u)) p
  let ep := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e)
  let q : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} ep :=
    p'.eval e
  exact (congrArg (univPathBase.{w₁}.map _) (q.at_one (𝟙 ep.obj))).trans
    (univPathRhs.{w₁}.naturality _)

private theorem plamLev_eta_pt {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)}
    (p : PshTm Γ (elFib (pathCode.{w₁} A t u)))
    (e : Γ.Elements) {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y) (r : omegaInterval.carrier.obj Y) :
    let pw : PshTm (extILev.{w₁} Γ)
        (elFib (pathCode.{w₁} (substTm (wkILev.{w₁} Γ) A)
          (substTm (wkILev.{w₁} Γ) t) (substTm (wkILev.{w₁} Γ) u))) :=
      cast (congrArg (fun c ↦ PshTm (extILev.{w₁} Γ) (elFib c))
        (pathCode_subst (wkILev.{w₁} Γ) A t u))
        (substTm (wkILev.{w₁} Γ) p : PshTm (extILev.{w₁} Γ)
          (elFib (substTm (wkILev.{w₁} Γ) (pathCode.{w₁} A t u))))
    let p' := cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A t u)) p
    let ep := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e)
    let q : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} ep :=
      p'.eval e
    HEq ((pappLev pw (varILev.{w₁} Γ)).eval (extEl Y (Γ.map g e.val) r)) (q.atI g r) := by
  intro pw p' ep q
  let epY := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj (elemRestrict e g))
  let qY : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} epY :=
    p'.eval (elemRestrict e g)
  have hpwY : (cast (congrArg (PshTm (extILev.{w₁} Γ)) (elFib_pathCode.{w₁} _ _ _)) pw).eval
      (extEl Y (Γ.map g e.val) r) = qY := by
    have hc1 : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} (extILev.{w₁} Γ)} (hT : T₁ = T₂)
        (x : PshTm (extILev.{w₁} Γ) T₁),
        HEq ((cast (congrArg (PshTm _) hT) x).eval (extEl Y (Γ.map g e.val) r))
          (x.eval (extEl Y (Γ.map g e.val) r)) := by rintro _ _ rfl _; rfl
    have hc2 : ∀ {c₁ c₂ : PshTm (extILev.{w₁} Γ) (fibUniverseTy omegaInterval (extILev.{w₁} Γ))}
        (hc : c₁ = c₂) (x : PshTm (extILev.{w₁} Γ) (elFib c₁)),
        HEq ((cast (congrArg (fun c ↦ PshTm _ (elFib c)) hc) x).eval (extEl Y (Γ.map g e.val) r))
          (x.eval (extEl Y (Γ.map g e.val) r)) := by rintro _ _ rfl _; rfl
    have hc3 : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
        HEq ((cast (congrArg (PshTm Γ) hT) x).eval (elemRestrict e g))
          (x.eval (elemRestrict e g)) := by rintro _ _ rfl _; rfl
    exact eq_of_heq ((hc1 (elFib_pathCode.{w₁} (substTm (wkILev.{w₁} Γ) A)
        (substTm (wkILev.{w₁} Γ) t) (substTm (wkILev.{w₁} Γ) u)) pw).trans
      ((hc2 (pathCode_subst (wkILev.{w₁} Γ) A t u)
        (substTm (wkILev.{w₁} Γ) p : PshTm (extILev.{w₁} Γ)
          (elFib (substTm (wkILev.{w₁} Γ) (pathCode.{w₁} A t u))))).trans
        (hc3 (elFib_pathCode.{w₁} A t u) p).symm))
  let mShift := homRestrictShift
    ((classifyPath.{w₁} A t u).mapElements.map ((liftElem.{w₁} Γ).map (homRestrict e g)))
    (𝟙 epY.obj)
  have hpnat : univPathBase.{w₁}.map mShift (q.atI (g ≫ 𝟙 epY.obj) r) = qY.atI (𝟙 epY.obj) r :=
    congrArg (fun x : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁}
      univPathRhs.{w₁} epY ↦ x.atI (𝟙 epY.obj) r) (p'.naturality (homRestrict e g))
  have hval : (pappLev pw (varILev.{w₁} Γ)).eval (extEl Y (Γ.map g e.val) r) =
      univPathBase.{w₁}.map (pathIdHom epY) (qY.atI (𝟙 epY.obj) r) :=
    congrArg (fun x : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁}
        univPathRhs.{w₁} epY ↦ univPathBase.{w₁}.map (pathIdHom epY) (x.atI (𝟙 epY.obj) r)) hpwY
  let mComp : elemRestrict ep (g ≫ 𝟙 Y) ⟶ epY := mShift ≫ pathIdHom epY
  have hEq1 : (pappLev pw (varILev.{w₁} Γ)).eval (extEl Y (Γ.map g e.val) r) =
      univPathBase.{w₁}.map mComp (q.atI (g ≫ 𝟙 Y) r) :=
    hval.trans ((congrArg (univPathBase.{w₁}.map (pathIdHom epY)) hpnat.symm).trans
      (map_comp_apply univPathBase.{w₁} mShift (pathIdHom epY) _).symm)
  have hE2 : elemRestrict ep g = epY := classifyPath_elemRestrict.{w₁} A t u e g
  have hfinal : ∀ (g₁ : e.obj ⟶ Y) (hg : g₁ = g)
      (m : elemRestrict ep g₁ ⟶ epY) (hm : m.hom = 𝟙 Y),
      HEq (univPathBase.{w₁}.map m (q.atI g₁ r)) (q.atI g r) := by
    rintro _ rfl m hm
    have hm_eq : m = eqToHom hE2 := Functor.Elements.Hom.ext (hm.trans (el_eqToHom_hom hE2).symm)
    rw [hm_eq]
    exact (heq_of_map_eqToHom univPathBase.{w₁} hE2 rfl).symm
  exact (heq_of_eq hEq1).trans
    (hfinal (g ≫ 𝟙 Y) (Category.comp_id g) mComp
      ((Functor.Elements.comp_hom mShift (pathIdHom epY)).trans (Category.comp_id (𝟙 Y))))

private theorem plamLev_eta_ht0 {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)} (p : PshTm Γ (elFib (pathCode.{w₁} A t u))) :
    let pw : PshTm (extILev.{w₁} Γ)
        (elFib (pathCode.{w₁} (substTm (wkILev.{w₁} Γ) A)
          (substTm (wkILev.{w₁} Γ) t) (substTm (wkILev.{w₁} Γ) u))) :=
      cast (congrArg (fun c ↦ PshTm (extILev.{w₁} Γ) (elFib c))
        (pathCode_subst (wkILev.{w₁} Γ) A t u))
        (substTm (wkILev.{w₁} Γ) p : PshTm (extILev.{w₁} Γ)
          (elFib (substTm (wkILev.{w₁} Γ) (pathCode.{w₁} A t u))))
    (substTm (extISubLev.{w₁} (𝟙 Γ) (i0Lev.{w₁} Γ)) (pappLev pw (varILev.{w₁} Γ)) :
      PshTm Γ (elFib A)) = t := by
  intro pw
  apply PshTm.ext; funext e
  have hpt := plamLev_eta_pt p e (𝟙 e.obj) (⊥ : omegaInterval.carrier.obj e.obj)
  let ep := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e)
  let mBase : elemRestrict e (𝟙 e.obj) ⟶ e := elHom (𝟙 e.obj) (by
    change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
    rw [map_id_apply, map_id_apply])
  have hnat : (elFib A).map mBase
      ((pappLev pw (varILev.{w₁} Γ)).eval (extEl e.obj (Γ.map (𝟙 e.obj) e.val) ⊥)) =
      (pappLev pw (varILev.{w₁} Γ)).eval (extEl e.obj e.val ⊥) := by
    let mI : (extEl e.obj (Γ.map (𝟙 e.obj) e.val) (⊥ : omegaInterval.carrier.obj e.obj) :
        (extILev.{w₁} Γ).Elements) ⟶ extEl e.obj e.val ⊥ :=
      elHom (𝟙 e.obj) (Sigma.ext (by
        change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
        rw [map_id_apply, map_id_apply]) (heq_of_eq (omegaInterval.map_bot (𝟙 e.obj))))
    exact (map_eq_of_hom_eq (elFib A) rfl _).trans ((pappLev pw (varILev.{w₁} Γ)).naturality mI)
  have h0 := congrArg (fun s : PshTm Γ (elFib A) ↦ s.eval e) (pappLev_i0 p)
  refine hnat.symm.trans (Eq.trans ?_ h0)
  have hE := classifyPath_elemRestrict.{w₁} A t u e (𝟙 e.obj)
  have hstep : ∀ {p₁ p₂ : PathUnivCtx.{w₁}.Elements} (hp : p₁ = p₂)
      (m₁ : p₁ ⟶ ep) (m₂ : p₂ ⟶ ep) (hm : HEq m₁.hom m₂.hom)
      (x₁ : univPathBase.{w₁}.obj p₁) (x₂ : univPathBase.{w₁}.obj p₂),
      HEq x₁ x₂ → univPathBase.{w₁}.map m₁ x₁ = univPathBase.{w₁}.map m₂ x₂ := by
    rintro _ _ rfl m₁ m₂ hm _ _ rfl; exact map_eq_of_hom_eq univPathBase.{w₁} (eq_of_heq hm) _
  exact hstep hE.symm
    ((classifyPath.{w₁} A t u).mapElements.map ((liftElem.{w₁} Γ).map mBase))
    (pathIdHom ep) (heq_of_eq rfl) _ _ hpt

private theorem plamLev_eta_ht1 {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)} (p : PshTm Γ (elFib (pathCode.{w₁} A t u))) :
    let pw : PshTm (extILev.{w₁} Γ)
        (elFib (pathCode.{w₁} (substTm (wkILev.{w₁} Γ) A)
          (substTm (wkILev.{w₁} Γ) t) (substTm (wkILev.{w₁} Γ) u))) :=
      cast (congrArg (fun c ↦ PshTm (extILev.{w₁} Γ) (elFib c))
        (pathCode_subst (wkILev.{w₁} Γ) A t u))
        (substTm (wkILev.{w₁} Γ) p : PshTm (extILev.{w₁} Γ)
          (elFib (substTm (wkILev.{w₁} Γ) (pathCode.{w₁} A t u))))
    (substTm (extISubLev.{w₁} (𝟙 Γ) (i1Lev.{w₁} Γ)) (pappLev pw (varILev.{w₁} Γ)) :
      PshTm Γ (elFib A)) = u := by
  intro pw
  apply PshTm.ext; funext e
  have hpt := plamLev_eta_pt p e (𝟙 e.obj) (⊤ : omegaInterval.carrier.obj e.obj)
  let ep := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e)
  let mBase : elemRestrict e (𝟙 e.obj) ⟶ e := elHom (𝟙 e.obj) (by
    change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
    rw [map_id_apply, map_id_apply])
  have hnat : (elFib A).map mBase
      ((pappLev pw (varILev.{w₁} Γ)).eval (extEl e.obj (Γ.map (𝟙 e.obj) e.val) ⊤)) =
      (pappLev pw (varILev.{w₁} Γ)).eval (extEl e.obj e.val ⊤) := by
    let mI : (extEl e.obj (Γ.map (𝟙 e.obj) e.val) (⊤ : omegaInterval.carrier.obj e.obj) :
        (extILev.{w₁} Γ).Elements) ⟶ extEl e.obj e.val ⊤ :=
      elHom (𝟙 e.obj) (Sigma.ext (by
        change Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val) = e.val
        rw [map_id_apply, map_id_apply]) (heq_of_eq (omegaInterval.map_top (𝟙 e.obj))))
    exact (map_eq_of_hom_eq (elFib A) rfl _).trans ((pappLev pw (varILev.{w₁} Γ)).naturality mI)
  have h1 := congrArg (fun s : PshTm Γ (elFib A) ↦ s.eval e) (pappLev_i1 p)
  refine hnat.symm.trans (Eq.trans ?_ h1)
  have hE := classifyPath_elemRestrict.{w₁} A t u e (𝟙 e.obj)
  have hstep : ∀ {p₁ p₂ : PathUnivCtx.{w₁}.Elements} (hp : p₁ = p₂)
      (m₁ : p₁ ⟶ ep) (m₂ : p₂ ⟶ ep) (hm : HEq m₁.hom m₂.hom)
      (x₁ : univPathBase.{w₁}.obj p₁) (x₂ : univPathBase.{w₁}.obj p₂),
      HEq x₁ x₂ → univPathBase.{w₁}.map m₁ x₁ = univPathBase.{w₁}.map m₂ x₂ := by
    rintro _ _ rfl m₁ m₂ hm _ _ rfl; exact map_eq_of_hom_eq univPathBase.{w₁} (eq_of_heq hm) _
  exact hstep hE.symm
    ((classifyPath.{w₁} A t u).mapElements.map ((liftElem.{w₁} Γ).map mBase))
    (pathIdHom ep) (heq_of_eq rfl) _ _ hpt

private theorem plamLev_eta_aux {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)}
    (p : PshTm Γ (elFib (pathCode.{w₁} A t u)))
    (body : PshTm (extILev.{w₁} Γ) (substTy (wkILev.{w₁} Γ) (elFib A)))
    (ht0 : (substTm (extISubLev.{w₁} (𝟙 Γ) (i0Lev.{w₁} Γ)) body : PshTm Γ (elFib A)) = t)
    (ht1 : (substTm (extISubLev.{w₁} (𝟙 Γ) (i1Lev.{w₁} Γ)) body : PshTm Γ (elFib A)) = u)
    (hpt : ∀ (e : Γ.Elements) {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y)
        (r : omegaInterval.carrier.obj Y),
      let p' := cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A t u)) p
      let ep := (classifyPath.{w₁} A t u).mapElements.obj ((liftElem.{w₁} Γ).obj e)
      let q : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁} ep :=
        p'.eval e
      HEq (body.eval (extEl Y (Γ.map g e.val) r)) (q.atI g r)) :
    HEq (plamLev A body) p := by
  let t₀' : PshTm Γ (elFib A) := substTm (extISubLev.{w₁} (𝟙 Γ) (i0Lev.{w₁} Γ)) body
  let t₁' : PshTm Γ (elFib A) := substTm (extISubLev.{w₁} (𝟙 Γ) (i1Lev.{w₁} Γ)) body
  have hcode : pathCode.{w₁} A t₀' t₁' = pathCode.{w₁} A t u :=
    congrArg₂ (pathCode.{w₁} A) ht0 ht1
  have hstep : ∀ {u₁ u₂ : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
      (hu : u₁ = u₂) (s₁ : PshTm Γ (elFib u₁)) (s₂ : PshTm Γ (elFib u₂)),
      (∀ e, HEq (s₁.eval e) (s₂.eval e)) → HEq s₁ s₂ := by
    rintro _ _ rfl s₁ s₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hcode (plamLev A body) p fun e ↦ ?_
  have h1 : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
      HEq ((cast (congrArg (PshTm Γ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
  let p' := cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A t u)) p
  refine (plamLev_eval_heq A body e).trans ?_
  refine (?_ : HEq _ (p'.eval e)).trans (h1 (elFib_pathCode.{w₁} A t u) p)
  have hclVal : (classifyPath.{w₁} A t₀' t₁').app e.obj (ULift.up e.val) =
      (classifyPath.{w₁} A t u).app e.obj (ULift.up e.val) :=
    congrArg (fun xy : PshTm Γ (elFib A) × PshTm Γ (elFib A) ↦
      (classifyPath.{w₁} A xy.1 xy.2).app e.obj (ULift.up e.val))
      (Prod.ext ht0 ht1 : (t₀', t₁') = (t, u))
  have hpe : ∀ (v₁ v₂ : PathUnivCtx.{w₁}.obj e.obj) (hv : v₁ = v₂)
      (x₁ : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁}
        (elMk e.obj v₁))
      (x₂ : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁}
        (elMk e.obj v₂)),
      (∀ {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y) (r : omegaInterval.carrier.obj Y),
        HEq (x₁.atI g r) (x₂.atI g r)) → HEq x₁ x₂ := by
    rintro _ _ rfl x₁ x₂ hx
    apply heq_of_eq; apply PathElem.ext; funext Y g r
    exact eq_of_heq (hx g r)
  refine hpe _ _ hclVal ((plamRaw A body).eval e) (p'.eval e) fun {Y} g r ↦ ?_
  dsimp only [plamRaw]
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  exact (hc _ _).trans (hpt e g r)

theorem plamLev_eta {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)}
    (p : PshTm Γ (elFib (pathCode.{w₁} A t u))) :
    HEq (plamLev A (pappLev
      (cast (congrArg (fun c ↦ PshTm (extILev.{w₁} Γ) (elFib c))
        (pathCode_subst (wkILev.{w₁} Γ) A t u))
        (substTm (wkILev.{w₁} Γ) p : PshTm (extILev.{w₁} Γ)
          (elFib (substTm (wkILev.{w₁} Γ) (pathCode.{w₁} A t u)))))
      (varILev.{w₁} Γ))) p :=
  plamLev_eta_aux p _ (plamLev_eta_ht0 p) (plamLev_eta_ht1 p) fun e {_} g r ↦
    plamLev_eta_pt p e g r

theorem subTm_plamLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t : PshTm (extILev.{w₁} Γ) (substTy (wkILev.{w₁} Γ) (elFib A))) :
    HEq (substTm σ (plamLev A t))
      (plamLev (substTm σ A)
        (substTm (extISubLev.{w₁} (wkILev.{w₁} Δ ≫ σ) (varILev.{w₁} Δ)) t)) := by
  let t₀ : PshTm Γ (elFib A) := substTm (extISubLev.{w₁} (𝟙 Γ) (i0Lev.{w₁} Γ)) t
  let t₁ : PshTm Γ (elFib A) := substTm (extISubLev.{w₁} (𝟙 Γ) (i1Lev.{w₁} Γ)) t
  let t' : PshTm (extILev.{w₁} Δ) (substTy (wkILev.{w₁} Δ) (elFib (substTm σ A))) :=
    substTm (extISubLev.{w₁} (wkILev.{w₁} Δ ≫ σ) (varILev.{w₁} Δ)) t
  let t₀' : PshTm Δ (elFib (substTm σ A)) := substTm (extISubLev.{w₁} (𝟙 Δ) (i0Lev.{w₁} Δ)) t'
  let t₁' : PshTm Δ (elFib (substTm σ A)) := substTm (extISubLev.{w₁} (𝟙 Δ) (i1Lev.{w₁} Δ)) t'
  have ht0_eq : (substTm σ t₀ : PshTm Δ (elFib (substTm σ A))) = t₀' :=
    PshTm.ext (funext fun _ ↦ rfl)
  have ht1_eq : (substTm σ t₁ : PshTm Δ (elFib (substTm σ A))) = t₁' :=
    PshTm.ext (funext fun _ ↦ rfl)
  have hcode : substTm σ (pathCode.{w₁} A t₀ t₁) = pathCode.{w₁} (substTm σ A) t₀' t₁' :=
    (pathCode_subst σ A t₀ t₁).trans (congrArg₂ (pathCode.{w₁} (substTm σ A)) ht0_eq ht1_eq)
  have hstep : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
      (hu : u₁ = u₂) (s₁ : PshTm Δ (elFib u₁)) (s₂ : PshTm Δ (elFib u₂)),
      (∀ e, HEq (s₁.eval e) (s₂.eval e)) → HEq s₁ s₂ := by
    rintro _ _ rfl s₁ s₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hcode _ _ fun e ↦ ?_
  refine (plamLev_eval_heq A t (σ.mapElements.obj e)).trans ?_
  refine (?_ : HEq _ _).trans (plamLev_eval_heq (substTm σ A) t' e).symm
  have hclVal : (classifyPath.{w₁} A t₀ t₁).app e.obj (ULift.up (σ.app e.obj e.val)) =
      (classifyPath.{w₁} (substTm σ A) t₀' t₁').app e.obj (ULift.up e.val) :=
    Eq.trans
      (rfl : (classifyPath.{w₁} A t₀ t₁).app e.obj (ULift.up (σ.app e.obj e.val)) =
        (classifyPath.{w₁} (substTm σ A) (substTm σ t₀) (substTm σ t₁)).app e.obj (ULift.up e.val))
      (congrArg (fun xy : PshTm Δ (elFib (substTm σ A)) × PshTm Δ (elFib (substTm σ A)) ↦
        (classifyPath.{w₁} (substTm σ A) xy.1 xy.2).app e.obj (ULift.up e.val))
        (Prod.ext ht0_eq ht1_eq :
          ((substTm σ t₀ : PshTm Δ (elFib (substTm σ A))),
            (substTm σ t₁ : PshTm Δ (elFib (substTm σ A)))) = (t₀', t₁')))
  have hpe : ∀ (v₁ v₂ : PathUnivCtx.{w₁}.obj e.obj) (hv : v₁ = v₂)
      (x₁ : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁}
        (elMk e.obj v₁))
      (x₂ : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁} univPathRhs.{w₁}
        (elMk e.obj v₂)),
      (∀ {Y : CubeOmegaᵒᵖ} (g : e.obj ⟶ Y) (r : omegaInterval.carrier.obj Y),
        HEq (x₁.atI g r) (x₂.atI g r)) → HEq x₁ x₂ := by
    rintro _ _ rfl x₁ x₂ hx
    apply heq_of_eq; apply PathElem.ext; funext Y g r
    exact eq_of_heq (hx g r)
  refine hpe _ _ hclVal ((plamRaw A t).eval (σ.mapElements.obj e))
    ((plamRaw (substTm σ A) t').eval e) fun {Y} g r ↦ ?_
  dsimp only [plamRaw]
  have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  refine (hc _ _).trans ((?_ : HEq _ _).trans (hc _ _).symm)
  have hpt : (extEl Y (Γ.map g (σ.app e.obj e.val)) r : (extILev.{w₁} Γ).Elements) =
      (extISubLev.{w₁} (wkILev.{w₁} Δ ≫ σ) (varILev.{w₁} Δ)).mapElements.obj
        (extEl Y (Δ.map g e.val) r) :=
    el_ext_rfl (Sigma.ext (congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (σ.naturality g))) e.val).symm (heq_of_eq rfl))
  have ht_congr : ∀ (x y : (extILev.{w₁} Γ).Elements) (hxy : x = y),
      HEq (t.eval x) (t.eval y) := by
    rintro _ _ rfl; rfl
  exact ht_congr _ _ hpt

theorem subTm_pappLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    {t u : PshTm Γ (elFib A)}
    (p : PshTm Γ (elFib (pathCode.{w₁} A t u))) (r : PshTm Γ (intervalTy omegaInterval Γ)) :
    (substTm σ (pappLev p r) : PshTm Δ (elFib (substTm σ A))) =
      pappLev (cast (congrArg (fun c ↦ PshTm Δ (elFib c)) (pathCode_subst σ A t u))
        (substTm σ p)) (substTm σ r) := by
  apply PshTm.ext; funext e
  rw [substTm_eval]
  dsimp only [pappLev]
  have h1 : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
      HEq ((cast (congrArg (PshTm Γ) hT) x).eval (σ.mapElements.obj e))
        (x.eval (σ.mapElements.obj e)) := by rintro _ _ rfl _; rfl
  have h2 : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Δ} (hT : T₁ = T₂) (x : PshTm Δ T₁),
      HEq ((cast (congrArg (PshTm Δ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
  have h3 : ∀ {c₁ c₂ : PshTm Δ (fibUniverseTy omegaInterval Δ)} (hc : c₁ = c₂)
      (x : PshTm Δ (elFib c₁)),
      HEq ((cast (congrArg (fun c ↦ PshTm Δ (elFib c)) hc) x).eval e) (x.eval e) := by
    rintro _ _ rfl _; rfl
  have hpe : HEq ((cast (congrArg (PshTm Γ) (elFib_pathCode.{w₁} A t u)) p).eval
        (σ.mapElements.obj e))
      ((cast (congrArg (PshTm Δ) (elFib_pathCode.{w₁} (substTm σ A) (substTm σ t) (substTm σ u)))
        (cast (congrArg (fun c ↦ PshTm Δ (elFib c)) (pathCode_subst σ A t u))
          (substTm σ p))).eval e) :=
    (h1 (elFib_pathCode.{w₁} A t u) p).trans
      ((h3 (pathCode_subst σ A t u) (substTm σ p)).symm.trans
        (h2 (elFib_pathCode.{w₁} (substTm σ A) (substTm σ t) (substTm σ u)) _).symm)
  exact congrArg (fun q : PathElem omegaInterval univPathBase.{w₁} univPathLhs.{w₁}
      univPathRhs.{w₁} ((classifyPath.{w₁} A t u).mapElements.obj
        ((liftElem.{w₁} Γ).obj (σ.mapElements.obj e))) ↦
    univPathBase.{w₁}.map _ (q.atI (𝟙 e.obj) (r.eval (σ.mapElements.obj e)))) (eq_of_heq hpe)

/-! ### Two-Level `Path` CwF Wrappers -/

/-- Two-level path type `Path A t u : PshTwoTy ℓ Γ`. -/
noncomputable def pshPath :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ),
      PshTwoTm Γ A → PshTwoTm Γ A → PshTwoTy ℓ Γ
  | false, _, A, t, u => ULift.up (pathCode.{0} A.down t u)
  | true, _, A, t, u => pathCode.{1} A t u

theorem pshSubTy_path {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) (t u : PshTwoTm Γ A) :
    pshSubTy σ (pshPath A t u) = pshPath (pshSubTy σ A) (pshSubTm σ t) (pshSubTm σ u) := by
  cases ℓ with
  | false => exact congrArg ULift.up (pathCode_subst.{0} σ A.down t u)
  | true => exact pathCode_subst.{1} σ A t u

theorem pshSubTy_extI0 {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ) :
    pshSubTy (pshExtISub (𝟙 Γ) (pshI0 Γ)) (pshSubTy (pshWkI Γ) A) = A := by
  rw [pshSubTy_comp, pshExtISub_wkI, pshSubTy_id]

theorem pshSubTy_extI1 {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ) :
    pshSubTy (pshExtISub (𝟙 Γ) (pshI1 Γ)) (pshSubTy (pshWkI Γ) A) = A := by
  rw [pshSubTy_comp, pshExtISub_wkI, pshSubTy_id]

/-- Two-level path abstraction `⟨i⟩ t` over `A`. -/
noncomputable def pshPlam {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega}
    (A : PshTwoTy ℓ Γ) (t : PshTwoTm (pshExtI Γ) (pshSubTy (pshWkI Γ) A)) :
    PshTwoTm Γ (pshPath A
      (pshBaseCwF.castTy (pshSubTy_extI0 A) (pshSubTm (pshExtISub (𝟙 Γ) (pshI0 Γ)) t))
      (pshBaseCwF.castTy (pshSubTy_extI1 A) (pshSubTm (pshExtISub (𝟙 Γ) (pshI1 Γ)) t))) := by
  cases ℓ with
  | false =>
    have h0 : pshBaseCwF.castTy (ℓ := false) (pshSubTy_extI0 A)
          (pshSubTm (pshExtISub (𝟙 Γ) (pshI0 Γ)) t) =
        substTm (extISubLev.{0} (𝟙 Γ) (i0Lev.{0} Γ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := false) (pshSubTy_extI0 A) _)
    have h1 : pshBaseCwF.castTy (ℓ := false) (pshSubTy_extI1 A)
          (pshSubTm (pshExtISub (𝟙 Γ) (pshI1 Γ)) t) =
        substTm (extISubLev.{0} (𝟙 Γ) (i1Lev.{0} Γ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := false) (pshSubTy_extI1 A) _)
    exact cast (congrArg (fun c ↦ PshTm Γ (elFib c))
      (congrArg₂ (pathCode.{0} A.down) h0.symm h1.symm)) (plamLev.{0} A.down t)
  | true =>
    have h0 : pshBaseCwF.castTy (ℓ := true) (pshSubTy_extI0 A)
          (pshSubTm (pshExtISub (𝟙 Γ) (pshI0 Γ)) t) =
        substTm (extISubLev.{1} (𝟙 Γ) (i0Lev.{1} Γ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := true) (pshSubTy_extI0 A) _)
    have h1 : pshBaseCwF.castTy (ℓ := true) (pshSubTy_extI1 A)
          (pshSubTm (pshExtISub (𝟙 Γ) (pshI1 Γ)) t) =
        substTm (extISubLev.{1} (𝟙 Γ) (i1Lev.{1} Γ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := true) (pshSubTy_extI1 A) _)
    exact cast (congrArg (fun c ↦ PshTm Γ (elFib c))
      (congrArg₂ (pathCode.{1} A) h0.symm h1.symm)) (plamLev.{1} A t)

private theorem pshPlam_heq_plamLev_f {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy false Γ)
    (t : PshTwoTm (pshExtI Γ) (pshSubTy (pshWkI Γ) A)) :
    HEq (pshPlam (ℓ := false) A t) (plamLev.{0} A.down t) := by
  dsimp only [pshPlam]
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  exact hc _ _

private theorem pshPlam_heq_plamLev_t {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy true Γ)
    (t : PshTwoTm (pshExtI Γ) (pshSubTy (pshWkI Γ) A)) :
    HEq (pshPlam (ℓ := true) A t) (plamLev.{1} A t) := by
  dsimp only [pshPlam]
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  exact hc _ _

/-- Two-level path application `p r : PshTwoTm Γ A`. -/
noncomputable def pshPapp :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ} {t u : PshTwoTm Γ A},
      PshTwoTm Γ (pshPath A t u) → PshITm Γ → PshTwoTm Γ A
  | false, _, _, _, _, p, r => pappLev.{0} p r
  | true, _, _, _, _, p, r => pappLev.{1} p r

theorem pshPapp_plam {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ)
    (t : PshTwoTm (pshExtI Γ) (pshSubTy (pshWkI Γ) A)) (r : PshITm Γ) :
    HEq (pshPapp (pshPlam A t) r) (pshSubTm (pshExtISub (𝟙 Γ) r) t) := by
  cases ℓ with
  | false =>
    have hcongr : ∀ {a₁ a₂ b₁ b₂ : PshTm Γ (elFib A.down)} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (p₁ : PshTm Γ (elFib (pathCode.{0} A.down a₁ b₁)))
        (p₂ : PshTm Γ (elFib (pathCode.{0} A.down a₂ b₂))),
        HEq p₁ p₂ → pappLev.{0} p₁ r = pappLev.{0} p₂ r := by
      rintro _ _ _ _ rfl rfl _ _ rfl; rfl
    have he0 : pshBaseCwF.castTy (ℓ := false) (pshSubTy_extI0 A)
          (pshSubTm (pshExtISub (𝟙 Γ) (pshI0 Γ)) t) =
        substTm (extISubLev.{0} (𝟙 Γ) (i0Lev.{0} Γ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := false) _ _)
    have he1 : pshBaseCwF.castTy (ℓ := false) (pshSubTy_extI1 A)
          (pshSubTm (pshExtISub (𝟙 Γ) (pshI1 Γ)) t) =
        substTm (extISubLev.{0} (𝟙 Γ) (i1Lev.{0} Γ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := false) _ _)
    exact heq_of_eq ((hcongr he0 he1 (pshPlam (ℓ := false) A t) (plamLev.{0} A.down t)
      (pshPlam_heq_plamLev_f A t)).trans (pappLev_plamLev.{0} A.down t r))
  | true =>
    have hcongr : ∀ {a₁ a₂ b₁ b₂ : PshTm Γ (elFib A)} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (p₁ : PshTm Γ (elFib (pathCode.{1} A a₁ b₁)))
        (p₂ : PshTm Γ (elFib (pathCode.{1} A a₂ b₂))),
        HEq p₁ p₂ → pappLev.{1} p₁ r = pappLev.{1} p₂ r := by
      rintro _ _ _ _ rfl rfl _ _ rfl; rfl
    have he0 : pshBaseCwF.castTy (ℓ := true) (pshSubTy_extI0 A)
          (pshSubTm (pshExtISub (𝟙 Γ) (pshI0 Γ)) t) =
        substTm (extISubLev.{1} (𝟙 Γ) (i0Lev.{1} Γ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := true) _ _)
    have he1 : pshBaseCwF.castTy (ℓ := true) (pshSubTy_extI1 A)
          (pshSubTm (pshExtISub (𝟙 Γ) (pshI1 Γ)) t) =
        substTm (extISubLev.{1} (𝟙 Γ) (i1Lev.{1} Γ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := true) _ _)
    exact heq_of_eq ((hcongr he0 he1 (pshPlam (ℓ := true) A t) (plamLev.{1} A t)
      (pshPlam_heq_plamLev_t A t)).trans (pappLev_plamLev.{1} A t r))

theorem pshPlam_eta {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {t u : PshTwoTm Γ A} (p : PshTwoTm Γ (pshPath A t u)) :
    HEq (pshPlam A (pshPapp (pshBaseCwF.castTy (pshSubTy_path (pshWkI Γ) A t u)
      (pshSubTm (pshWkI Γ) p)) (pshVarI Γ))) p := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    have hp_eq : pshBaseCwF.castTy (ℓ := false) (pshSubTy_path (pshWkI Γ) A t u)
          (pshSubTm (pshWkI Γ) p) =
        cast (congrArg (fun c ↦ PshTm (extILev.{0} Γ) (elFib c))
          (pathCode_subst.{0} (wkILev.{0} Γ) A.down t u)) (substTm (wkILev.{0} Γ) p) :=
      eq_of_heq ((pshBaseCwF.castTy_heq (ℓ := false) _ _).trans (hc _ _).symm)
    refine (pshPlam_heq_plamLev_f A _).trans ?_
    rw [hp_eq]
    exact plamLev_eta.{0} p
  | true =>
    have hp_eq : pshBaseCwF.castTy (ℓ := true) (pshSubTy_path (pshWkI Γ) A t u)
          (pshSubTm (pshWkI Γ) p) =
        cast (congrArg (fun c ↦ PshTm (extILev.{1} Γ) (elFib c))
          (pathCode_subst.{1} (wkILev.{1} Γ) A t u)) (substTm (wkILev.{1} Γ) p) :=
      eq_of_heq ((pshBaseCwF.castTy_heq (ℓ := true) _ _).trans (hc _ _).symm)
    refine (pshPlam_heq_plamLev_t A _).trans ?_
    rw [hp_eq]
    exact plamLev_eta.{1} p

theorem pshPapp_i0 {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {t u : PshTwoTm Γ A} (p : PshTwoTm Γ (pshPath A t u)) : pshPapp p (pshI0 Γ) = t := by
  cases ℓ with
  | false => exact pappLev_i0.{0} p
  | true => exact pappLev_i0.{1} p

theorem pshPapp_i1 {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {t u : PshTwoTm Γ A} (p : PshTwoTm Γ (pshPath A t u)) : pshPapp p (pshI1 Γ) = u := by
  cases ℓ with
  | false => exact pappLev_i1.{0} p
  | true => exact pappLev_i1.{1} p

theorem pshSubTy_liftI_wkI {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) :
    pshSubTy (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) (pshSubTy (pshWkI Γ) A) =
      pshSubTy (pshWkI Δ) (pshSubTy σ A) := by
  rw [pshSubTy_comp, pshExtISub_wkI, ← pshSubTy_comp]

theorem pshSubTm_plam {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) (t : PshTwoTm (pshExtI Γ) (pshSubTy (pshWkI Γ) A)) :
    HEq (pshSubTm σ (pshPlam A t))
      (pshPlam (pshSubTy σ A)
        (pshBaseCwF.castTy (pshSubTy_liftI_wkI σ A)
          (pshSubTm (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) t))) := by
  cases ℓ with
  | false =>
    have hbody : pshBaseCwF.castTy (ℓ := false) (pshSubTy_liftI_wkI σ A)
          (pshSubTm (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) t) =
        substTm (extISubLev.{0} (wkILev.{0} Δ ≫ σ) (varILev.{0} Δ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := false) (pshSubTy_liftI_wkI σ A) _)
    have hsub : HEq (substTm σ (pshPlam (ℓ := false) A t)) (substTm σ (plamLev.{0} A.down t)) := by
      have hs : ∀ {u₁ u₂ : PshTm Γ (fibUniverseTy.{0, 0, 0, 1} omegaInterval Γ)} (hu : u₁ = u₂)
          (x₁ : PshTm Γ (elFib u₁)) (x₂ : PshTm Γ (elFib u₂)),
          HEq x₁ x₂ → HEq (substTm σ x₁) (substTm σ x₂) := by
        rintro _ _ rfl _ _ rfl; rfl
      have he0 : pshBaseCwF.castTy (ℓ := false) (pshSubTy_extI0 A)
            (pshSubTm (pshExtISub (𝟙 Γ) (pshI0 Γ)) t) =
          substTm (extISubLev.{0} (𝟙 Γ) (i0Lev.{0} Γ)) t :=
        eq_of_heq (pshBaseCwF.castTy_heq (ℓ := false) _ _)
      have he1 : pshBaseCwF.castTy (ℓ := false) (pshSubTy_extI1 A)
            (pshSubTm (pshExtISub (𝟙 Γ) (pshI1 Γ)) t) =
          substTm (extISubLev.{0} (𝟙 Γ) (i1Lev.{0} Γ)) t :=
        eq_of_heq (pshBaseCwF.castTy_heq (ℓ := false) _ _)
      exact hs (congrArg₂ (pathCode.{0} A.down) he0 he1) _ _ (pshPlam_heq_plamLev_f A t)
    refine hsub.trans ((subTm_plamLev.{0} σ A.down t).trans ?_)
    have hp_c : ∀ {s₁ s₂ : PshTm (extILev.{0} Δ)
        (substTy (wkILev.{0} Δ) (elFib (substTm σ A.down)))},
        s₁ = s₂ → HEq (plamLev.{0} (substTm σ A.down) s₁) (plamLev.{0} (substTm σ A.down) s₂) := by
      rintro _ _ rfl; rfl
    exact (hp_c hbody.symm).trans (pshPlam_heq_plamLev_f (pshSubTy σ A) _).symm
  | true =>
    have hbody : pshBaseCwF.castTy (ℓ := true) (pshSubTy_liftI_wkI σ A)
          (pshSubTm (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) t) =
        substTm (extISubLev.{1} (wkILev.{1} Δ ≫ σ) (varILev.{1} Δ)) t :=
      eq_of_heq (pshBaseCwF.castTy_heq (ℓ := true) (pshSubTy_liftI_wkI σ A) _)
    have hsub : HEq (substTm σ (pshPlam (ℓ := true) A t)) (substTm σ (plamLev.{1} A t)) := by
      have hs : ∀ {u₁ u₂ : PshTm Γ (fibUniverseTy.{0, 0, 1, 1} omegaInterval Γ)} (hu : u₁ = u₂)
          (x₁ : PshTm Γ (elFib u₁)) (x₂ : PshTm Γ (elFib u₂)),
          HEq x₁ x₂ → HEq (substTm σ x₁) (substTm σ x₂) := by
        rintro _ _ rfl _ _ rfl; rfl
      have he0 : pshBaseCwF.castTy (ℓ := true) (pshSubTy_extI0 A)
            (pshSubTm (pshExtISub (𝟙 Γ) (pshI0 Γ)) t) =
          substTm (extISubLev.{1} (𝟙 Γ) (i0Lev.{1} Γ)) t :=
        eq_of_heq (pshBaseCwF.castTy_heq (ℓ := true) _ _)
      have he1 : pshBaseCwF.castTy (ℓ := true) (pshSubTy_extI1 A)
            (pshSubTm (pshExtISub (𝟙 Γ) (pshI1 Γ)) t) =
          substTm (extISubLev.{1} (𝟙 Γ) (i1Lev.{1} Γ)) t :=
        eq_of_heq (pshBaseCwF.castTy_heq (ℓ := true) _ _)
      exact hs (congrArg₂ (pathCode.{1} A) he0 he1) _ _ (pshPlam_heq_plamLev_t A t)
    refine hsub.trans ((subTm_plamLev.{1} σ A t).trans ?_)
    have hp_c : ∀ {s₁ s₂ : PshTm (extILev.{1} Δ)
        (substTy (wkILev.{1} Δ) (elFib (substTm σ A)))},
        s₁ = s₂ → HEq (plamLev.{1} (substTm σ A) s₁) (plamLev.{1} (substTm σ A) s₂) := by
      rintro _ _ rfl; rfl
    exact (hp_c hbody.symm).trans (pshPlam_heq_plamLev_t (pshSubTy σ A) _).symm

theorem pshSubTm_papp {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    {t u : PshTwoTm Γ A} (σ : Δ ⟶ Γ) (p : PshTwoTm Γ (pshPath A t u)) (r : PshITm Γ) :
    pshSubTm σ (pshPapp p r) =
      pshPapp (pshBaseCwF.castTy (pshSubTy_path σ A t u) (pshSubTm σ p)) (substTm σ r) := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    have hp_eq : pshBaseCwF.castTy (ℓ := false) (pshSubTy_path σ A t u) (pshSubTm σ p) =
        cast (congrArg (fun c ↦ PshTm Δ (elFib c)) (pathCode_subst.{0} σ A.down t u))
          (substTm σ p) :=
      eq_of_heq ((pshBaseCwF.castTy_heq (ℓ := false) _ _).trans (hc _ _).symm)
    rw [hp_eq]
    exact subTm_pappLev.{0} σ p r
  | true =>
    have hp_eq : pshBaseCwF.castTy (ℓ := true) (pshSubTy_path σ A t u) (pshSubTm σ p) =
        cast (congrArg (fun c ↦ PshTm Δ (elFib c)) (pathCode_subst.{1} σ A t u))
          (substTm σ p) :=
      eq_of_heq ((pshBaseCwF.castTy_heq (ℓ := true) _ _).trans (hc _ _).symm)
    rw [hp_eq]
    exact subTm_pappLev.{1} σ p r

end PathFormer

end Papers.arxiv_1606_05223
