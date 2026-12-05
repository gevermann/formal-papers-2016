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

public import Papers.arxiv_1606_05223.GcttCwF
public import Papers.arxiv_1606_05223.LaterFibrancy
public import Papers.arxiv_1606_05223.UniverseFibrancy

/-!
# Base Presheaf GCTT Structure on `widehat(Cube × ω)`

This module constructs the base two-level Category with Families (`pshBaseCwF`) on
`CubeOmega := Cube × ℕ` together with the presheaf interpretations of:

- Natural numbers `Nat` (`natCode`, `natZeroLev`, `natSuccLev`, `natRecLev`).
- The Russell-style fibrant universe `U` (`univCode`, `elCode`, `codeEl`) via
  `fibUniverseCompStruct`.
- The De Morgan interval `𝕀` (`PshITm`, `pshExtI`), face lattice `𝔽` (`PshFTm`), face
  restrictions `Γ, φ` (`pshExtF`), empty and binary systems (`pshEmptySys`, `pshSysTwo`), and
  Kan composition (`compLev`).

## Main definitions

- `PshTwoTy`, `PshTwoTm`, `pshBaseCwF`: two-level fibrant presheaf CwF on `CubeOmega`.
- `natCode`, `natZeroLev`, `natSuccLev`, `natRecLev`: fibrant natural numbers at any level `w₁`.
- `univCode`, `elCode`, `codeEl`: Russell-style universe `U` encoding `Ty false`.
- `pshExtI`, `pshExtF`, `pshEmptySys`, `sysTwoLev`, `compLev`: interval, face, system, and
  Kan composition operations.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe w₁

section ModelBase

/-- Local De Morgan algebra instance on the `Cube × ω` interval `omegaInterval`. -/
local instance instDeMorganOmegaBase (X : CubeOmegaᵒᵖ) :
    DeMorganAlgebra (omegaInterval.carrier.obj X) :=
  omegaInterval.algebra X

/-- Local De Morgan algebra instance on fibers of the interval type `intervalTy`. -/
local instance instDeMorganIntervalObj {Γ : PshCtx.{0, 0, 1} CubeOmega} (e : Γ.Elements) :
    DeMorganAlgebra ((intervalTy omegaInterval Γ).obj e) :=
  omegaInterval.algebra e.obj

/-! ### Universe-Lifting Helpers for Universal-Context Pullbacks -/

/-- Lift a `Type (max 1 w₁)` presheaf context on `CubeOmega` to `Type (w₁ + 1)`. -/
@[expose]
def liftCtx (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) : PshCtx.{0, 0, w₁ + 1} CubeOmega :=
  Γ ⋙ uliftFunctor.{w₁ + 1, max 1 w₁}

/-- Action of `liftCtx` on context morphisms. -/
@[expose]
def liftCtxMap {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ) :
    liftCtx.{w₁} Δ ⟶ liftCtx.{w₁} Γ where
  app X := TypeCat.ofHom fun ρ ↦ ULift.up (σ.app X ρ.down)
  naturality _ _ f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦
    congrArg ULift.up (NatTrans.naturality_apply σ f ρ.down)

/-- Functor `Γ.Elements ⥤ (liftCtx Γ).Elements` wrapping elements in `ULift`. -/
@[expose]
def liftElem (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) :
    Γ.Elements ⥤ (liftCtx.{w₁} Γ).Elements where
  obj e := elMk e.obj (ULift.up e.val)
  map f := elHom f.hom (congrArg ULift.up f.map_val)
  map_id _ := Functor.Elements.Hom.ext rfl
  map_comp _ _ := Functor.Elements.Hom.ext rfl

/-- Pull back a fibrant-universe term along `liftElem Γ`. -/
@[expose]
def downUnivTm {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (u : PshTm (liftCtx.{w₁} Γ) (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval (liftCtx.{w₁} Γ))) :
    PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ) where
  eval e := u.eval ((liftElem.{w₁} Γ).obj e)
  naturality f := u.naturality ((liftElem.{w₁} Γ).map f)

theorem downUnivTm_substTm {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (u : PshTm (liftCtx.{w₁} Γ) (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval (liftCtx.{w₁} Γ))) :
    downUnivTm (substTm (liftCtxMap.{w₁} σ) u) = substTm σ (downUnivTm u) :=
  rfl

theorem elFib_downUnivTm {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (u : PshTm (liftCtx.{w₁} Γ) (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval (liftCtx.{w₁} Γ))) :
    elFib (downUnivTm u) = liftElem.{w₁} Γ ⋙ elFib u :=
  rfl

/-! ### Base Two-Level Fibrant Presheaf CwF on `CubeOmega` -/

/-- Two-level fibrant types over `Γ : PshCtx.{0, 0, 1} CubeOmega`:
`false` = small fibrant types in `Type 0`, `true` = large fibrant types in `Type 1`. -/
@[expose]
def PshTwoTy : Bool → PshCtx.{0, 0, 1} CubeOmega → Type 2
  | false, Γ => ULift.{2, 1} (PshTm Γ (fibUniverseTy.{0, 0, 0, 1} omegaInterval Γ))
  | true, Γ => PshTm Γ (fibUniverseTy.{0, 0, 1, 1} omegaInterval Γ)

/-- Terms of a two-level fibrant type in `Type 1`. -/
@[expose]
def PshTwoTm : ∀ {ℓ : Bool} (Γ : PshCtx.{0, 0, 1} CubeOmega), PshTwoTy ℓ Γ → Type 1
  | false, Γ, A => PshTm Γ (elFib A.down)
  | true, Γ, A => PshTm Γ (elFib A)

/-- Substitution on two-level fibrant types. -/
@[expose]
def pshSubTy : ∀ {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega},
    (Δ ⟶ Γ) → PshTwoTy ℓ Γ → PshTwoTy ℓ Δ
  | false, _, _, σ, A => ULift.up (substTm σ A.down)
  | true, _, _, σ, A => substTm σ A

/-- Substitution on terms of a two-level fibrant type. -/
@[expose]
def pshSubTm : ∀ {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ},
    (σ : Δ ⟶ Γ) → PshTwoTm Γ A → PshTwoTm Δ (pshSubTy σ A)
  | false, _, _, _, σ, t => substTm σ t
  | true, _, _, _, σ, t => substTm σ t

/-- Context extension by a two-level fibrant type. -/
@[expose]
def pshExt : ∀ {ℓ : Bool} (Γ : PshCtx.{0, 0, 1} CubeOmega),
    PshTwoTy ℓ Γ → PshCtx.{0, 0, 1} CubeOmega
  | false, Γ, A => extCtx.{0, 0, 1, 0} Γ (elFib A.down)
  | true, Γ, A => extCtx.{0, 0, 1, 1} Γ (elFib A)

/-- Weakening projection `p : (Γ, x : A) ⟶ Γ`. -/
@[expose]
def pshWk : ∀ {ℓ : Bool} (Γ : PshCtx.{0, 0, 1} CubeOmega) (A : PshTwoTy ℓ Γ),
    pshExt Γ A ⟶ Γ
  | false, Γ, A => projCtx.{0, 0, 1, 0} Γ (elFib A.down)
  | true, Γ, A => projCtx.{0, 0, 1, 1} Γ (elFib A)

/-- Top de Bruijn variable `v₀ : Tm (Γ, x : A) (A[p])`. -/
@[expose]
def pshVar0 : ∀ {ℓ : Bool} (Γ : PshCtx.{0, 0, 1} CubeOmega) (A : PshTwoTy ℓ Γ),
    PshTwoTm (pshExt Γ A) (pshSubTy (pshWk Γ A) A)
  | false, Γ, A => var0.{0, 0, 1, 0} Γ (elFib A.down)
  | true, Γ, A => var0.{0, 0, 1, 1} Γ (elFib A)

/-- Substitution extension `⟨σ, t⟩ : Δ ⟶ (Γ, x : A)`. -/
@[expose]
def pshExtSub : ∀ {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    (σ : Δ ⟶ Γ), PshTwoTm Δ (pshSubTy σ A) → (Δ ⟶ pshExt Γ A)
  | false, _, _, _, σ, t => extSubst.{0, 0, 1, 0} σ t
  | true, _, _, _, σ, t => extSubst.{0, 0, 1, 1} σ t

/-- Base two-level Category with Families on `CubeOmega := Cube × ℕ`. -/
@[expose]
def pshBaseCwF : BaseCwF.{2, 1, 2, 1} where
  Ctx := PshCtx.{0, 0, 1} CubeOmega
  Sub Δ Γ := Δ ⟶ Γ
  idSub Γ := 𝟙 Γ
  compSub τ σ := τ ≫ σ
  id_compSub σ := Category.id_comp σ
  compSub_id σ := Category.comp_id σ
  compSub_assoc υ τ σ := Category.assoc υ τ σ
  emptyCtx := emptyCtx.{0, 0, 1} CubeOmega
  toEmpty Γ := toEmptyCtx Γ
  toEmpty_uniq _ :=
    NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  Ty := PshTwoTy
  Tm := PshTwoTm
  subTy := pshSubTy
  subTy_id {ℓ} _ A := by cases ℓ <;> rfl
  subTy_comp {ℓ} _ _ _ _ _ A := by cases ℓ <;> rfl
  subTm := pshSubTm
  subTm_id {ℓ} _ _ t := by cases ℓ <;> rfl
  subTm_comp {ℓ} _ _ _ _ _ _ t := by cases ℓ <;> rfl
  ext := pshExt
  wk := pshWk
  var0 := pshVar0
  extSub := pshExtSub
  extSub_wk {ℓ} _ _ A σ t := by
    cases ℓ with
    | false => exact extSubst_proj.{0, 0, 1, 0} (A := elFib A.down) σ t
    | true => exact extSubst_proj.{0, 0, 1, 1} (A := elFib A) σ t
  subTm_extSub_var0 {ℓ} _ _ _ σ t := by
    cases ℓ with
    | false => rfl
    | true => rfl
  compSub_extSub {ℓ} _ _ _ A τ σ t := by
    cases ℓ with
    | false => exact comp_extSubst.{0, 0, 1, 0} (A := elFib A.down) τ σ t
    | true => exact comp_extSubst.{0, 0, 1, 1} (A := elFib A) τ σ t
  extSub_eta {ℓ} _ _ _ ρ := by
    cases ℓ with
    | false => exact extSubst_eta.{0, 0, 1, 0} ρ
    | true => exact extSubst_eta.{0, 0, 1, 1} ρ

theorem pshSubTy_id {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ) :
    pshSubTy (𝟙 Γ) A = A := by
  cases ℓ <;> rfl

theorem pshSubTy_comp {ℓ : Bool} {Θ Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) :
    pshSubTy τ (pshSubTy σ A) = pshSubTy (τ ≫ σ) A := by
  cases ℓ <;> rfl

/-- Small-level (`ℓ = false`) unfolding of `pshSubTy`. -/
theorem pshSubTy_false {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) (A : PshTwoTy false Γ) :
    pshSubTy (ℓ := false) σ A = ULift.up (substTm σ A.down) :=
  rfl

/-- Large-level (`ℓ = true`) unfolding of `pshSubTy`. -/
theorem pshSubTy_true {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) (A : PshTwoTy true Γ) :
    pshSubTy (ℓ := true) σ A = substTm σ A :=
  rfl

/-- Pointwise evaluation of `pshSubTm` at small level (`ℓ = false`). -/
theorem pshSubTm_false_eval {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy false Γ}
    (σ : Δ ⟶ Γ) (t : PshTwoTm Γ A) (e : Δ.Elements) :
    (pshSubTm (ℓ := false) σ t).eval e = t.eval (σ.mapElements.obj e) :=
  rfl

/-- Pointwise evaluation of `pshSubTm` at large level (`ℓ = true`). -/
theorem pshSubTm_true_eval {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy true Γ}
    (σ : Δ ⟶ Γ) (t : PshTwoTm Γ A) (e : Δ.Elements) :
    (pshSubTm (ℓ := true) σ t).eval e = t.eval (σ.mapElements.obj e) :=
  rfl

/-- Component formula for `pshExtSub` at small level (`ℓ = false`). -/
theorem pshExtSub_false_app {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy false Γ}
    (σ : Δ ⟶ Γ) (t : PshTwoTm Δ (pshSubTy σ A)) (X : CubeOmegaᵒᵖ) (ρ : Δ.obj X) :
    (pshExtSub (ℓ := false) σ t).app X ρ = extPair (elFib A.down) (σ.app X ρ) (t.eval (elMk X ρ)) :=
  rfl

/-- Component formula for `pshExtSub` at large level (`ℓ = true`). -/
theorem pshExtSub_true_app {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy true Γ}
    (σ : Δ ⟶ Γ) (t : PshTwoTm Δ (pshSubTy σ A)) (X : CubeOmegaᵒᵖ) (ρ : Δ.obj X) :
    (pshExtSub (ℓ := true) σ t).app X ρ = extPair (elFib A) (σ.app X ρ) (t.eval (elMk X ρ)) :=
  rfl

private theorem pshSub0Sub_eq_base {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    (t : PshTwoTm Γ A) :
    pshBaseCwF.sub0Sub t =
      pshExtSub (𝟙 Γ) (pshBaseCwF.castTy (ℓ := ℓ) (pshBaseCwF.subTy_id A).symm t) := by
  refine (pshBaseCwF.extSub_eta (pshBaseCwF.sub0Sub t)).symm.trans ?_
  refine pshBaseCwF.extSub_congr (pshBaseCwF.sub0Sub_wk t) ?_
  have hc : ∀ {X Y : PshTwoTy ℓ Γ} (h : X = Y) (x : PshTwoTm Γ X),
      HEq (h ▸ x : PshTwoTm Γ Y) x := by rintro _ _ rfl _; rfl
  exact (hc _ _).trans ((pshBaseCwF.subTm_sub0Sub_var0 t).trans (pshBaseCwF.castTy_heq _ t).symm)

private theorem pshLiftSub_eq_base {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega}
    (σ : Δ ⟶ Γ) (A : PshTwoTy ℓ Γ) :
    pshBaseCwF.liftSub σ A =
      pshExtSub (pshWk Δ (pshSubTy σ A) ≫ σ)
        (pshBaseCwF.castTy (ℓ := ℓ) (pshBaseCwF.subTy_comp (pshWk Δ (pshSubTy σ A)) σ A)
          (pshVar0 Δ (pshSubTy σ A))) := by
  refine (pshBaseCwF.extSub_eta (pshBaseCwF.liftSub σ A)).symm.trans ?_
  refine pshBaseCwF.extSub_congr (pshBaseCwF.liftSub_wk σ A) ?_
  have hc : ∀ {X Y : PshTwoTy ℓ (pshExt Δ (pshSubTy σ A))} (h : X = Y) (x : PshTwoTm _ X),
      HEq (h ▸ x : PshTwoTm _ Y) x := by rintro _ _ rfl _; rfl
  exact (hc _ _).trans ((pshBaseCwF.subTm_liftSub_var0 σ A).trans (pshBaseCwF.castTy_heq _ _).symm)

theorem pshSub0Sub_false {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy false Γ}
    (t : PshTwoTm Γ A) :
    pshBaseCwF.sub0Sub (ℓ := false) (Γ := Γ) (A := A) t =
      extSubst.{0, 0, 1, 0} (A := elFib A.down) (𝟙 Γ) t :=
  (pshSub0Sub_eq_base (ℓ := false) t).trans
    (pshBaseCwF.extSub_congr (ℓ := false) (Δ := Γ) (Γ := Γ) (A := A) rfl
      (pshBaseCwF.castTy_heq (ℓ := false) _ t))

theorem pshSub0Sub_true {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy true Γ}
    (t : PshTwoTm Γ A) :
    pshBaseCwF.sub0Sub (ℓ := true) (Γ := Γ) (A := A) t =
      extSubst.{0, 0, 1, 1} (A := elFib A) (𝟙 Γ) t :=
  (pshSub0Sub_eq_base (ℓ := true) t).trans
    (pshBaseCwF.extSub_congr (ℓ := true) (Δ := Γ) (Γ := Γ) (A := A) rfl
      (pshBaseCwF.castTy_heq (ℓ := true) _ t))

theorem pshLiftSub_false {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy false Γ) :
    pshBaseCwF.liftSub (ℓ := false) (Δ := Δ) (Γ := Γ) σ A =
      liftSubst.{0, 0, 1, 0} σ (elFib A.down) :=
  (pshLiftSub_eq_base (ℓ := false) σ A).trans
    (pshBaseCwF.extSub_congr (ℓ := false) (Δ := pshExt Δ (pshSubTy σ A)) (Γ := Γ) (A := A) rfl
      (pshBaseCwF.castTy_heq (ℓ := false) _ _))

theorem pshLiftSub_true {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy true Γ) :
    pshBaseCwF.liftSub (ℓ := true) (Δ := Δ) (Γ := Γ) σ A =
      liftSubst.{0, 0, 1, 1} σ (elFib A) :=
  (pshLiftSub_eq_base (ℓ := true) σ A).trans
    (pshBaseCwF.extSub_congr (ℓ := true) (Δ := pshExt Δ (pshSubTy σ A)) (Γ := Γ) (A := A) rfl
      (pshBaseCwF.castTy_heq (ℓ := true) _ _))

theorem psh_heq_eval_f {Γ : PshCtx.{0, 0, 1} CubeOmega} {A₁ A₂ : PshTwoTy false Γ}
    (h : A₁ = A₂) {t₁ : PshTwoTm Γ A₁} {t₂ : PshTwoTm Γ A₂} (ht : HEq t₁ t₂) (e : Γ.Elements) :
    HEq (t₁.eval e) (t₂.eval e) := by
  subst h; cases eq_of_heq ht; rfl

theorem psh_heq_eval_t {Γ : PshCtx.{0, 0, 1} CubeOmega} {A₁ A₂ : PshTwoTy true Γ}
    (h : A₁ = A₂) {t₁ : PshTwoTm Γ A₁} {t₂ : PshTwoTm Γ A₂} (ht : HEq t₁ t₂) (e : Γ.Elements) :
    HEq (t₁.eval e) (t₂.eval e) := by
  subst h; cases eq_of_heq ht; rfl

theorem psh_cast_tm_eval_heq {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (h : T₁ = T₂) (t : PshTm Γ T₁) (e : Γ.Elements) :
    HEq ((cast (congrArg (PshTm Γ) h) t).eval e) (t.eval e) := by
  subst h; rfl

/-! ### Natural Numbers (`Nat`) at Any Level `w₁` -/

/-- Closed fibrant natural numbers code over the empty context. -/
private noncomputable def natCode0 :
    PshTm (emptyCtx.{0, 0, max 1 w₁} CubeOmega)
      (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval (emptyCtx.{0, 0, max 1 w₁} CubeOmega)) :=
  codeFibTy ⟨natTy.{0, 0, max 1 w₁, w₁} (emptyCtx.{0, 0, max 1 w₁} CubeOmega),
    constCompStruct omegaInterval_connected (emptyCtx.{0, 0, max 1 w₁} CubeOmega) (ULift.{w₁} ℕ)⟩

/-- Fibrant natural numbers type `Nat` encoded in `fibUniverseTy` by pullback from `emptyCtx`. -/
noncomputable def natCode (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) :
    PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ) :=
  substTm (toEmptyCtx Γ) natCode0.{w₁}

theorem natCode_subst {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ) :
    substTm σ (natCode.{w₁} Γ) = natCode.{w₁} Δ := by
  dsimp only [natCode]
  rw [← substTm_comp]
  have h : σ ≫ toEmptyCtx Γ = toEmptyCtx Δ :=
    NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  rw [h]

theorem elFib_natCode (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) :
    elFib (natCode.{w₁} Γ) = natTy.{0, 0, max 1 w₁, w₁} Γ := by
  dsimp only [natCode, natCode0]
  rw [elFib_substTm, elFib_codeFibTy_eq]
  rfl

/-- Decode an element of `elFib (natCode Γ)` as a natural number. -/
noncomputable def natDecodeVal {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} {e : Γ.Elements}
    (x : (elFib (natCode.{w₁} Γ)).obj e) : ℕ :=
  (cast (congrArg (fun T : PshTy Γ ↦ T.obj e) (elFib_natCode.{w₁} Γ)) x : ULift.{w₁} ℕ).down

/-- Encode a natural number into `elFib (natCode Γ)` at element `e`. -/
noncomputable def natEncodeVal {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (e : Γ.Elements) (k : ℕ) :
    (elFib (natCode.{w₁} Γ)).obj e :=
  cast (congrArg (fun T : PshTy Γ ↦ T.obj e) (elFib_natCode.{w₁} Γ).symm)
    (ULift.up k : (natTy.{0, 0, max 1 w₁, w₁} Γ).obj e)

theorem natDecode_encode {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (e : Γ.Elements) (k : ℕ) :
    natDecodeVal (natEncodeVal.{w₁} e k) = k := by
  dsimp only [natDecodeVal, natEncodeVal]
  have h : ∀ {α β : Type w₁} (h1 : α = β) (y : β), cast h1 (cast h1.symm y) = y := by
    rintro _ _ rfl _; rfl
  exact congrArg ULift.down (h (congrArg (fun T : PshTy Γ ↦ T.obj e) (elFib_natCode.{w₁} Γ))
    (ULift.up k))

theorem natEncode_decode {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} {e : Γ.Elements}
    (x : (elFib (natCode.{w₁} Γ)).obj e) :
    natEncodeVal e (natDecodeVal x) = x := by
  dsimp only [natDecodeVal, natEncodeVal]
  have h : ∀ {α : Type w₁} (h1 : α = ULift.{w₁} ℕ) (y : α),
      cast h1.symm (ULift.up (cast h1 y).down) = y := by
    rintro _ rfl ⟨_⟩; rfl
  exact h (congrArg (fun T : PshTy Γ ↦ T.obj e) (elFib_natCode.{w₁} Γ)) x

theorem natDecodeVal_of_heq {Γ Δ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {e₁ : Γ.Elements} {e₂ : Δ.Elements}
    {x : (elFib (natCode.{w₁} Γ)).obj e₁} {y : (elFib (natCode.{w₁} Δ)).obj e₂}
    (h : HEq x y) : natDecodeVal x = natDecodeVal y := by
  dsimp only [natDecodeVal]
  have hc : ∀ {α β : Type w₁} (h1 : α = β) (v : α), HEq (cast h1 v) v := by
    rintro _ _ rfl _; rfl
  exact congrArg ULift.down (eq_of_heq ((hc _ x).trans (h.trans (hc _ y).symm)))

private theorem natEncode_natural {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (k : ℕ) :
    (elFib (natCode.{w₁} Γ)).map f (natEncodeVal.{w₁} e₁ k) = natEncodeVal.{w₁} e₂ k := by
  have hstep : ∀ (T : PshTy.{0, 0, max 1 w₁, w₁} Γ) (hT : T = natTy.{0, 0, max 1 w₁, w₁} Γ),
      T.map f (cast (congrArg (fun F : PshTy Γ ↦ F.obj e₁) hT.symm)
        (ULift.up k : (natTy.{0, 0, max 1 w₁, w₁} Γ).obj e₁)) =
        cast (congrArg (fun F : PshTy Γ ↦ F.obj e₂) hT.symm)
          (ULift.up k : (natTy.{0, 0, max 1 w₁, w₁} Γ).obj e₂) := by
    rintro _ rfl; rfl
  exact hstep (elFib (natCode.{w₁} Γ)) (elFib_natCode.{w₁} Γ)

private theorem natDecode_natural {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (x : (elFib (natCode.{w₁} Γ)).obj e₁) :
    natDecodeVal ((elFib (natCode.{w₁} Γ)).map f x) = natDecodeVal x := by
  have hstep : ∀ (T : PshTy.{0, 0, max 1 w₁, w₁} Γ) (hT : T = natTy.{0, 0, max 1 w₁, w₁} Γ)
      (y : T.obj e₁),
      (cast (congrArg (fun F : PshTy Γ ↦ F.obj e₂) hT) (T.map f y) : ULift.{w₁} ℕ).down =
        (cast (congrArg (fun F : PshTy Γ ↦ F.obj e₁) hT) y : ULift.{w₁} ℕ).down := by
    rintro _ rfl _; rfl
  exact hstep (elFib (natCode.{w₁} Γ)) (elFib_natCode.{w₁} Γ) x

private theorem natDecode_substTm {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (n : PshTm Γ (elFib (natCode.{w₁} Γ))) (e : Δ.Elements) :
    natDecodeVal ((cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (natCode_subst.{w₁} σ))
      (substTm σ n)).eval e) = natDecodeVal (n.eval (σ.mapElements.obj e)) := by
  have h1 : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
      (hu : u₁ = u₂) (t : PshTm Δ (elFib u₁)),
      HEq ((cast (congrArg (fun u ↦ PshTm Δ (elFib u)) hu) t).eval e) (t.eval e) := by
    rintro _ _ rfl _; rfl
  have h2 : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  have h3 : HEq (cast (congrArg (fun T : PshTy Δ ↦ T.obj e) (elFib_natCode.{w₁} Δ))
      ((cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (natCode_subst.{w₁} σ)) (substTm σ n)).eval e))
      (cast (congrArg (fun T : PshTy Γ ↦ T.obj (σ.mapElements.obj e)) (elFib_natCode.{w₁} Γ))
        (n.eval (σ.mapElements.obj e))) :=
    (h2 _ _).trans ((h1 (natCode_subst.{w₁} σ) (substTm σ n)).trans (h2 _ _).symm)
  exact congrArg ULift.down (eq_of_heq h3)

theorem natEncode_subst_heq {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (e : Δ.Elements) (k : ℕ) :
    HEq (natEncodeVal.{w₁} e k) (natEncodeVal.{w₁} (σ.mapElements.obj e) k) := by
  have h2 : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro _ _ rfl _; rfl
  exact (h2 _ _).trans (h2 _ _).symm

/-- Constant natural number term `k : Nat` at level `w₁`. -/
noncomputable def natConstLev (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) (k : ℕ) :
    PshTm Γ (elFib (natCode.{w₁} Γ)) where
  eval e := natEncodeVal.{w₁} e k
  naturality f := natEncode_natural f k

/-- Zero term `0 : Nat` at level `w₁`. -/
noncomputable abbrev natZeroLev (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) :
    PshTm Γ (elFib (natCode.{w₁} Γ)) :=
  natConstLev.{w₁} Γ 0

theorem natZeroLev_eval (Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega) (e : Γ.Elements) :
    (natZeroLev.{w₁} Γ).eval e = natEncodeVal.{w₁} e 0 := by rfl

theorem subTm_natZeroLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ) :
    HEq (substTm σ (natZeroLev.{w₁} Γ)) (natZeroLev.{w₁} Δ) := by
  have hstep : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
      (hu : u₁ = u₂) (t₁ : PshTm Δ (elFib u₁)) (t₂ : PshTm Δ (elFib u₂)),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  exact hstep (natCode_subst.{w₁} σ) (substTm σ (natZeroLev.{w₁} Γ)) (natZeroLev.{w₁} Δ)
    fun e ↦ (natEncode_subst_heq σ e 0).symm

/-- Successor `succ n : Nat` at level `w₁`. -/
noncomputable def natSuccLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (n : PshTm Γ (elFib (natCode.{w₁} Γ))) : PshTm Γ (elFib (natCode.{w₁} Γ)) where
  eval e := natEncodeVal.{w₁} e (natDecodeVal (n.eval e) + 1)
  naturality f := by
    rw [natEncode_natural f, ← n.naturality f, natDecode_natural f]

theorem natSuccLev_eval {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (n : PshTm Γ (elFib (natCode.{w₁} Γ))) (e : Γ.Elements) :
    (natSuccLev n).eval e = natEncodeVal.{w₁} e (natDecodeVal (n.eval e) + 1) := by rfl

theorem subTm_natSuccLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (n : PshTm Γ (elFib (natCode.{w₁} Γ))) :
    HEq (substTm σ (natSuccLev n))
      (natSuccLev (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (natCode_subst.{w₁} σ))
        (substTm σ n))) := by
  have hstep : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
      (hu : u₁ = u₂) (t₁ : PshTm Δ (elFib u₁)) (t₂ : PshTm Δ (elFib u₂)),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep (natCode_subst.{w₁} σ) _ _ fun e ↦ ?_
  change HEq
    (natEncodeVal.{w₁} (σ.mapElements.obj e) (natDecodeVal (n.eval (σ.mapElements.obj e)) + 1))
    (natEncodeVal.{w₁} e (natDecodeVal _ + 1))
  rw [natDecode_substTm σ n e]
  exact (natEncode_subst_heq σ e _).symm

/-- Pointwise primitive recursion on `Nat` at level `w₁`. -/
noncomputable def natRecVal {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ}
    (z : PshTm Γ A)
    (s : PshTm (extCtx (extCtx Γ (elFib (natCode.{w₁} Γ)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
        projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
    (e : Γ.Elements) : ℕ → A.obj e
  | 0 => z.eval e
  | k + 1 => s.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Γ)) e.val (natEncodeVal.{w₁} e k))
      (natRecVal z s e k))

theorem natRecVal_zero {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ} (z : PshTm Γ A)
    (s : PshTm (extCtx (extCtx Γ (elFib (natCode.{w₁} Γ)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
        projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
    (e : Γ.Elements) : natRecVal z s e 0 = z.eval e := by rfl

theorem natRecVal_succ {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ} (z : PshTm Γ A)
    (s : PshTm (extCtx (extCtx Γ (elFib (natCode.{w₁} Γ)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
        projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
    (e : Γ.Elements) (k : ℕ) :
    natRecVal z s e (k + 1) =
      s.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Γ)) e.val (natEncodeVal.{w₁} e k))
        (natRecVal z s e k)) := by rfl

private theorem natRecVal_natural {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ}
    (z : PshTm Γ A)
    (s : PshTm (extCtx (extCtx Γ (elFib (natCode.{w₁} Γ)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
        projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
    {e₁ e₂ : Γ.Elements} (f : e₁ ⟶ e₂) (k : ℕ) :
    A.map f (natRecVal z s e₁ k) = natRecVal z s e₂ k := by
  induction k with
  | zero => exact z.naturality f
  | succ k ih =>
    let N := elFib (natCode.{w₁} Γ)
    let p₁ : (extCtx Γ N).Elements := extEl e₁.obj e₁.val (natEncodeVal.{w₁} e₁ k)
    let p₂ : (extCtx Γ N).Elements := extEl e₂.obj e₂.val (natEncodeVal.{w₁} e₂ k)
    let mf : p₁ ⟶ p₂ := elHom f.hom (by
      change extPair N (Γ.map f.hom e₁.val)
          (N.map (elHom f.hom rfl : e₁ ⟶ elMk e₂.obj (Γ.map f.hom e₁.val))
            (natEncodeVal.{w₁} e₁ k)) =
        extPair N e₂.val (natEncodeVal.{w₁} e₂ k)
      refine Sigma.ext f.map_val ?_
      have hE : elMk e₂.obj (Γ.map f.hom e₁.val) = e₂ := el_ext_rfl f.map_val
      refine heq_of_map_eqToHom N hE ?_
      rw [← map_comp_apply N]
      exact (map_eq_of_hom_eq N (by simp) _).trans (natEncode_natural f k))
    let A' := substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ N) A
    let x₁ : A'.obj p₁ := natRecVal z s e₁ k
    let x₂ : A'.obj p₂ := natRecVal z s e₂ k
    let mExt : extEl (A := A') e₁.obj p₁.val x₁ ⟶ extEl (A := A') e₂.obj p₂.val x₂ :=
      elHom f.hom (by
        change extPair A' ((extCtx Γ N).map f.hom p₁.val)
            (A'.map (elHom f.hom rfl : p₁ ⟶ elMk e₂.obj ((extCtx Γ N).map f.hom p₁.val)) x₁) =
          extPair A' p₂.val x₂
        refine Sigma.ext mf.map_val ?_
        have hE : elMk e₂.obj ((extCtx Γ N).map f.hom p₁.val) = p₂ := el_ext_rfl mf.map_val
        refine heq_of_map_eqToHom A' hE ?_
        rw [← map_comp_apply A']
        exact (map_eq_of_hom_eq A (by simp) _).trans ih)
    have hs := s.naturality mExt
    exact (map_eq_of_hom_eq A rfl _).trans hs

/-- Primitive recursion `natRec A z s n` at level `w₁`. -/
noncomputable def natRecLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ}
    (z : PshTm Γ A)
    (s : PshTm (extCtx (extCtx Γ (elFib (natCode.{w₁} Γ)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
        projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
    (n : PshTm Γ (elFib (natCode.{w₁} Γ))) : PshTm Γ A where
  eval e := natRecVal z s e (natDecodeVal (n.eval e))
  naturality f := by
    rw [natRecVal_natural z s f, ← n.naturality f, natDecode_natural f]

theorem natRecLev_eval {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ}
    (z : PshTm Γ A)
    (s : PshTm (extCtx (extCtx Γ (elFib (natCode.{w₁} Γ)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
        projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
    (n : PshTm Γ (elFib (natCode.{w₁} Γ))) (e : Γ.Elements) :
    (natRecLev z s n).eval e = natRecVal z s e (natDecodeVal (n.eval e)) := by rfl

theorem natRecLev_zero {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ}
    (z : PshTm Γ A) (s) :
    natRecLev z s (natZeroLev.{w₁} Γ) = z := by
  apply PshTm.ext; funext e
  change natRecVal z s e (natDecodeVal (natEncodeVal.{w₁} e 0)) = z.eval e
  rw [natDecode_encode e 0]
  rfl

theorem natRecLev_succ {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ}
    (z : PshTm Γ A) (s) (n : PshTm Γ (elFib (natCode.{w₁} Γ))) :
    HEq (natRecLev z s (natSuccLev n))
      (substTm (extSubst.{0, 0, max 1 w₁, w₁}
        (A := substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A)
        (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib (natCode.{w₁} Γ)) (𝟙 Γ) n)
        (natRecLev z s n)) s) := by
  let sub0 : Γ ⟶ extCtx Γ (elFib (natCode.{w₁} Γ)) :=
    extSubst.{0, 0, max 1 w₁, w₁} (A := elFib (natCode.{w₁} Γ)) (𝟙 Γ) n
  let sub1 := extSubst.{0, 0, max 1 w₁, w₁}
    (A := substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A)
    sub0 (natRecLev z s n)
  have hty : A = substTy sub1 (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
      projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A) := by
    rw [← substTy_comp, ← Category.assoc, extSubst_proj, extSubst_proj, substTy_id]
  have hstep : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂)
      (t₁ : PshTm Γ T₁) (t₂ : PshTm Γ T₂),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hty _ _ fun e ↦ ?_
  change HEq (natRecVal z s e (natDecodeVal (natEncodeVal.{w₁} e (natDecodeVal (n.eval e) + 1))))
    (s.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Γ)) e.val (n.eval e))
      (natRecVal z s e (natDecodeVal (n.eval e)))))
  rw [natDecode_encode e]
  dsimp only [natRecVal]
  have hne : natEncodeVal.{w₁} e (natDecodeVal (n.eval e)) = n.eval e :=
    natEncode_decode (n.eval e)
  have harg : ∀ (x₁ x₂ : (elFib (natCode.{w₁} Γ)).obj e), x₁ = x₂ →
      HEq (s.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Γ)) e.val x₁)
        (natRecVal z s e (natDecodeVal (n.eval e)))))
      (s.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Γ)) e.val x₂)
        (natRecVal z s e (natDecodeVal (n.eval e))))) := by
    rintro _ _ rfl; rfl
  exact harg _ _ hne

theorem subTm_natRecLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    {A : PshTy.{0, 0, max 1 w₁, w₁} Γ}
    (z : PshTm Γ A)
    (s : PshTm (extCtx (extCtx Γ (elFib (natCode.{w₁} Γ)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
        projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (natCode.{w₁} Γ))) A))
    (n : PshTm Γ (elFib (natCode.{w₁} Γ)))
    (s' : PshTm (extCtx (extCtx Δ (elFib (natCode.{w₁} Δ)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Δ (elFib (natCode.{w₁} Δ))) (substTy σ A)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} _ _ ≫
        projCtx.{0, 0, max 1 w₁, w₁} Δ (elFib (natCode.{w₁} Δ))) (substTy σ A)))
    (hs' : ∀ (e : Δ.Elements) (k : ℕ) (a : A.obj (σ.mapElements.obj e)),
      s'.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Δ)) e.val (natEncodeVal.{w₁} e k)) a) =
        s.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Γ)) (σ.app e.obj e.val)
          (natEncodeVal.{w₁} (σ.mapElements.obj e) k)) a)) :
    substTm σ (natRecLev z s n) =
      natRecLev (substTm σ z) s'
        (cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (natCode_subst.{w₁} σ)) (substTm σ n)) := by
  apply PshTm.ext; funext e
  change natRecVal z s (σ.mapElements.obj e) (natDecodeVal (n.eval (σ.mapElements.obj e))) =
    natRecVal (substTm σ z) s' e (natDecodeVal _)
  rw [natDecode_substTm σ n e]
  generalize natDecodeVal (n.eval (σ.mapElements.obj e)) = k
  induction k with
  | zero => rfl
  | succ k ih =>
    change s.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Γ)) (σ.app e.obj e.val)
        (natEncodeVal.{w₁} (σ.mapElements.obj e) k)) (natRecVal z s (σ.mapElements.obj e) k)) =
      s'.eval (extEl e.obj (extPair (elFib (natCode.{w₁} Δ)) e.val (natEncodeVal.{w₁} e k))
        (natRecVal (substTm σ z) s' e k))
    rw [ih, hs' e k]

/-! ### Russell-Style Universe `U` (`Ty true`) Encoding `Ty false` -/

/-- Closed fibrant universe code over the empty context. -/
private noncomputable def univCode0 :
    PshTm (emptyCtx.{0, 0, 1} CubeOmega)
      (fibUniverseTy.{0, 0, 1, 1} omegaInterval (emptyCtx.{0, 0, 1} CubeOmega)) :=
  codeFibTy ⟨fibUniverseTy.{0, 0, 0, 1} omegaInterval (emptyCtx.{0, 0, 1} CubeOmega),
    fibUniverseCompStruct.{0, 0, 0, 1} ℕ (emptyCtx.{0, 0, 1} CubeOmega)⟩

/-- The universe `U : PshTwoTy true Γ` of small fibrant types, pulled back from `emptyCtx`. -/
noncomputable def univCode (Γ : PshCtx.{0, 0, 1} CubeOmega) : PshTwoTy true Γ :=
  substTm (toEmptyCtx Γ) univCode0

theorem subTy_univCode {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) :
    pshSubTy σ (univCode Γ) = univCode Δ := by
  dsimp only [pshSubTy, univCode]
  rw [← substTm_comp]
  have h : σ ≫ toEmptyCtx Γ = toEmptyCtx Δ :=
    NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  rw [h]

theorem elFib_univCode (Γ : PshCtx.{0, 0, 1} CubeOmega) :
    elFib (univCode Γ) = fibUniverseTy.{0, 0, 0, 1} omegaInterval Γ := by
  dsimp only [univCode, univCode0]
  rw [elFib_substTm, elFib_codeFibTy_eq]
  rfl

/-- Decoding `El : Tm Γ U → Ty false Γ`. -/
noncomputable def elCode {Γ : PshCtx.{0, 0, 1} CubeOmega} (a : PshTwoTm Γ (univCode Γ)) :
    PshTwoTy false Γ :=
  ULift.up (cast (congrArg (PshTm Γ) (elFib_univCode Γ)) a)

/-- Encoding `Code : Ty false Γ → Tm Γ U`. -/
noncomputable def codeEl {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy false Γ) :
    PshTwoTm Γ (univCode Γ) :=
  cast (congrArg (PshTm Γ) (elFib_univCode Γ).symm) A.down

theorem elCode_codeEl {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy false Γ) :
    elCode (codeEl A) = A := by
  dsimp only [elCode, codeEl]
  apply ULift.ext
  dsimp only
  have h : ∀ {α β : Type 1} (h1 : α = β) (y : β), cast h1 (cast h1.symm y) = y := by
    rintro _ _ rfl _; rfl
  exact h (congrArg (PshTm Γ) (elFib_univCode Γ)) A.down

theorem codeEl_elCode {Γ : PshCtx.{0, 0, 1} CubeOmega} (a : PshTwoTm Γ (univCode Γ)) :
    codeEl (elCode a) = a := by
  dsimp only [elCode, codeEl]
  have h : ∀ {α β : Type 1} (h1 : α = β) (y : α), cast h1.symm (cast h1 y) = y := by
    rintro _ _ rfl _; rfl
  exact h _ a

theorem elCode_subTm {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (a : PshTwoTm Γ (univCode Γ)) :
    elCode (pshBaseCwF.castTy (subTy_univCode σ) (pshSubTm σ a)) = pshSubTy σ (elCode a) := by
  dsimp only [elCode, pshSubTy, pshSubTm]
  apply ULift.ext
  apply PshTm.ext; funext e
  have hc2 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Δ} (hT : T₁ = T₂) (t : PshTm Δ T₁),
      HEq ((cast (congrArg (PshTm Δ) hT) t).eval e) (t.eval e) := by
    rintro _ _ rfl _; rfl
  have hc3 : ∀ {u₁ u₂ : PshTwoTy true Δ} (hu : u₁ = u₂) (t : PshTwoTm Δ u₁),
      HEq ((pshBaseCwF.castTy (ℓ := true) hu t).eval e) (t.eval e) := by
    rintro _ _ rfl _; rfl
  have hc4 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Γ} (hT : T₁ = T₂) (t : PshTm Γ T₁),
      HEq ((cast (congrArg (PshTm Γ) hT) t).eval (σ.mapElements.obj e))
        (t.eval (σ.mapElements.obj e)) := by
    rintro _ _ rfl _; rfl
  exact eq_of_heq ((hc2 (elFib_univCode Δ) _).trans ((hc3 (subTy_univCode σ) (substTm σ a)).trans
    (hc4 (elFib_univCode Γ) a).symm))

/-! ### Interval `𝕀`, Face Lattice `𝔽`, Restrictions `Γ, φ`, and Systems -/

/-- Interval terms `Γ ⊢ r : 𝕀` in `widehat(Cube × ω)`. -/
abbrev PshITm (Γ : PshCtx.{0, 0, 1} CubeOmega) : Type 1 :=
  PshTm Γ (intervalTy omegaInterval Γ)

/-- Left interval endpoint `0 : PshITm Γ`. -/
@[expose]
def pshI0 (Γ : PshCtx.{0, 0, 1} CubeOmega) : PshITm Γ where
  eval e := (⊥ : omegaInterval.carrier.obj e.obj)
  naturality f := omegaInterval.map_bot f.hom

/-- Right interval endpoint `1 : PshITm Γ`. -/
@[expose]
def pshI1 (Γ : PshCtx.{0, 0, 1} CubeOmega) : PshITm Γ where
  eval e := (⊤ : omegaInterval.carrier.obj e.obj)
  naturality f := omegaInterval.map_top f.hom

/-- De Morgan reversal `1 - r` on `PshITm Γ`. -/
@[expose]
def pshINeg {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) : PshITm Γ where
  eval e := dmRev (r.eval e : omegaInterval.carrier.obj e.obj)
  naturality f := (omegaInterval.map_dmRev f.hom (r.eval _)).trans (congrArg dmRev (r.naturality f))

/-- De Morgan meet `r ∧ s` on `PshITm Γ`. -/
@[expose]
def pshIInf {Γ : PshCtx.{0, 0, 1} CubeOmega} (r s : PshITm Γ) : PshITm Γ where
  eval e := (r.eval e : omegaInterval.carrier.obj e.obj) ⊓ s.eval e
  naturality f := (omegaInterval.map_inf f.hom (r.eval _) (s.eval _)).trans
    (congrArg₂ (· ⊓ ·) (r.naturality f) (s.naturality f))

/-- De Morgan join `r ∨ s` on `PshITm Γ`. -/
@[expose]
def pshISup {Γ : PshCtx.{0, 0, 1} CubeOmega} (r s : PshITm Γ) : PshITm Γ where
  eval e := (r.eval e : omegaInterval.carrier.obj e.obj) ⊔ s.eval e
  naturality f := (omegaInterval.map_sup f.hom (r.eval _) (s.eval _)).trans
    (congrArg₂ (· ⊔ ·) (r.naturality f) (s.naturality f))

/-- Interval context extension `Γ, i : 𝕀`. -/
abbrev pshExtI (Γ : PshCtx.{0, 0, 1} CubeOmega) : PshCtx.{0, 0, 1} CubeOmega :=
  extCtx.{0, 0, 1, 0} Γ (intervalTy omegaInterval Γ)

/-- Interval weakening `p_𝕀 : (Γ, i : 𝕀) ⟶ Γ`. -/
@[expose]
def pshWkI (Γ : PshCtx.{0, 0, 1} CubeOmega) : pshExtI Γ ⟶ Γ :=
  projCtx.{0, 0, 1, 0} Γ (intervalTy omegaInterval Γ)

/-- Interval variable `i : ITm (Γ, i : 𝕀)`. -/
@[expose]
def pshVarI (Γ : PshCtx.{0, 0, 1} CubeOmega) : PshITm (pshExtI Γ) :=
  var0.{0, 0, 1, 0} Γ (intervalTy omegaInterval Γ)

/-- Interval substitution extension `⟨σ, r⟩ : Δ ⟶ (Γ, i : 𝕀)`. -/
@[expose]
def pshExtISub {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) (r : PshITm Δ) :
    Δ ⟶ pshExtI Γ :=
  extSubst.{0, 0, 1, 0} σ r

/-- Projection law `⟨σ, r⟩ ≫ p_𝕀 = σ` for interval substitution extension. -/
theorem pshExtISub_wkI {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) (r : PshITm Δ) :
    pshExtISub σ r ≫ pshWkI Γ = σ :=
  extSubst_proj.{0, 0, 1, 0} (A := intervalTy omegaInterval Γ) σ r

/-- Face lattice terms `Γ ⊢ φ : 𝔽`. -/
abbrev PshFTm (Γ : PshCtx.{0, 0, 1} CubeOmega) : Type 1 :=
  PshTm Γ (faceTy omegaInterval Γ)

/-- Empty face `0_𝔽 : PshFTm Γ`. -/
@[expose]
def pshF0 (Γ : PshCtx.{0, 0, 1} CubeOmega) : PshFTm Γ :=
  faceBotTm omegaInterval_isDisjunctive Γ

/-- Total face `1_𝔽 : PshFTm Γ`. -/
@[expose]
def pshF1 (Γ : PshCtx.{0, 0, 1} CubeOmega) : PshFTm Γ where
  eval e := (omegaInterval.facePresheafBoundedOrder omegaInterval_isDisjunctive e.obj).top
  naturality _ := Subtype.ext (Sieve.ext fun _ _ ↦ Iff.rfl)

/-- Face meet `φ ∧ ψ : PshFTm Γ`. -/
@[expose]
def pshFInf {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ ψ : PshFTm Γ) : PshFTm Γ where
  eval e := @Min.min _
    (omegaInterval.facePresheafDistribLattice omegaInterval_isDisjunctive e.obj).toMin
    (φ.eval e) (ψ.eval e)
  naturality {e₁ e₂} f := Subtype.ext (by
    change (omegaInterval.faceSieve (φ.eval e₁) ⊓ omegaInterval.faceSieve (ψ.eval e₁)).pullback
        f.hom.unop =
      omegaInterval.faceSieve (φ.eval e₂) ⊓ omegaInterval.faceSieve (ψ.eval e₂)
    have h1 : (omegaInterval.faceSieve (φ.eval e₁)).pullback f.hom.unop =
        omegaInterval.faceSieve (φ.eval e₂) := congrArg Subtype.val (φ.naturality f)
    have h2 : (omegaInterval.faceSieve (ψ.eval e₁)).pullback f.hom.unop =
        omegaInterval.faceSieve (ψ.eval e₂) := congrArg Subtype.val (ψ.naturality f)
    rw [← h1, ← h2]
    exact Sieve.ext fun _ _ ↦ Iff.rfl)

/-- Face join `φ ∨ ψ : PshFTm Γ`. -/
@[expose]
def pshFSup {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ ψ : PshFTm Γ) : PshFTm Γ :=
  faceSupTm omegaInterval_isDisjunctive φ ψ

/-- Endpoint face `(r = 0) : PshFTm Γ`. -/
@[expose]
def pshEq0 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) : PshFTm Γ where
  eval e := omegaInterval.eqZeroToFace e.obj (r.eval e)
  naturality {e₁ e₂} f := Subtype.ext (by
    refine Sieve.ext fun Y g ↦ ?_
    change omegaInterval.carrier.map (g ≫ f.hom.unop).op (dmRev (r.eval e₁)) = ⊤ ↔
      omegaInterval.carrier.map g.op (dmRev (r.eval e₂)) = ⊤
    have hr : omegaInterval.carrier.map f.hom (r.eval e₁) = r.eval e₂ := r.naturality f
    rw [op_comp, map_comp_apply omegaInterval.carrier, Quiver.Hom.op_unop,
      omegaInterval.map_dmRev, hr])

/-- Endpoint face `(r = 1) : PshFTm Γ`. -/
@[expose]
def pshEq1 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) : PshFTm Γ where
  eval e := omegaInterval.eqOneToFace.app e.obj (r.eval e)
  naturality {e₁ e₂} f := Subtype.ext (by
    refine Sieve.ext fun Y g ↦ ?_
    change omegaInterval.carrier.map (g ≫ f.hom.unop).op (r.eval e₁) = ⊤ ↔
      omegaInterval.carrier.map g.op (r.eval e₂) = ⊤
    have hr : omegaInterval.carrier.map f.hom (r.eval e₁) = r.eval e₂ := r.naturality f
    rw [op_comp, map_comp_apply omegaInterval.carrier, Quiver.Hom.op_unop, hr])

theorem pshEq0_eq_f1 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ)
    (h : pshEq0 r = pshF1 Γ) : r = pshI0 Γ := by
  apply PshTm.ext; funext e
  have he := congrArg (fun φ : PshFTm Γ ↦
    (omegaInterval.faceSieve (φ.eval e)).arrows (𝟙 e.obj.unop)) h
  have hmem : omegaInterval.carrier.map (𝟙 e.obj.unop).op (dmRev (r.eval e)) = ⊤ :=
    he.mpr trivial
  rw [op_id, map_id_apply] at hmem
  have hrev := congrArg dmRev hmem
  rw [dmRev_dmRev, dmRev_top] at hrev
  exact hrev

theorem pshEq1_eq_f1 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ)
    (h : pshEq1 r = pshF1 Γ) : r = pshI1 Γ := by
  apply PshTm.ext; funext e
  have he := congrArg (fun φ : PshFTm Γ ↦
    (omegaInterval.faceSieve (φ.eval e)).arrows (𝟙 e.obj.unop)) h
  have hmem : omegaInterval.carrier.map (𝟙 e.obj.unop).op (r.eval e) = ⊤ := he.mpr trivial
  rw [op_id, map_id_apply] at hmem
  exact hmem

/-- Face context restriction `Γ, φ`. -/
abbrev pshExtF (Γ : PshCtx.{0, 0, 1} CubeOmega) (φ : PshFTm Γ) : PshCtx.{0, 0, 1} CubeOmega :=
  extCtx.{0, 0, 1, 0} Γ (isTrueTy.{0, 0, 1, 0} φ)

/-- Face weakening projection `(Γ, φ) ⟶ Γ`. -/
@[expose]
def pshWkF (Γ : PshCtx.{0, 0, 1} CubeOmega) (φ : PshFTm Γ) : pshExtF Γ φ ⟶ Γ :=
  projCtx.{0, 0, 1, 0} Γ (isTrueTy.{0, 0, 1, 0} φ)

theorem pshSubF_wkF (Γ : PshCtx.{0, 0, 1} CubeOmega) (φ : PshFTm Γ) :
    substTm (pshWkF Γ φ) φ = pshF1 (pshExtF Γ φ) := by
  apply PshTm.ext; funext e
  exact Subtype.ext e.val.2.down.down

/-- Lift a morphism `σ : Δ ⟶ Γ` satisfying `φ[σ] = 1_𝔽` to `Δ ⟶ (Γ, φ)`. -/
@[expose]
def pshLiftToF {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {φ : PshFTm Γ} (σ : Δ ⟶ Γ)
    (h : substTm σ φ = pshF1 Δ) : Δ ⟶ pshExtF Γ φ :=
  extSubst.{0, 0, 1, 0} σ
    { eval := fun e ↦ ULift.up (PLift.up (congrArg (fun ψ : PshFTm Δ ↦
        omegaInterval.faceSieve (ψ.eval e)) h))
      naturality := fun _ ↦ rfl }

theorem pshLiftToF_wkF {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {φ : PshFTm Γ} (σ : Δ ⟶ Γ)
    (h : substTm σ φ = pshF1 Δ) : pshLiftToF σ h ≫ pshWkF Γ φ = σ :=
  extSubst_proj.{0, 0, 1, 0} σ _

theorem pshLiftToF_uniq {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} {φ : PshFTm Γ}
    (ρ₁ ρ₂ : Δ ⟶ pshExtF Γ φ) (h : ρ₁ ≫ pshWkF Γ φ = ρ₂ ≫ pshWkF Γ φ) : ρ₁ = ρ₂ := by
  refine NatTrans.ext <| funext fun X ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun δ ↦ ?_
  have h1 : (ρ₁.app X δ).1 = (ρ₂.app X δ).1 :=
    congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (congrArg (fun τ : Δ ⟶ Γ ↦ τ.app X) h))) δ
  refine Sigma.ext h1 ?_
  have hsub : ∀ {p₁ p₂ : Γ.obj X} (hp : p₁ = p₂)
      (a₁ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk X p₁))
      (a₂ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk X p₂)), HEq a₁ a₂ := by
    rintro p₁ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
  exact hsub h1 (ρ₁.app X δ).2 (ρ₂.app X δ).2

private theorem false_of_extF_f0 {Γ : PshCtx.{0, 0, 1} CubeOmega}
    (e : (pshExtF Γ (pshF0 Γ)).Elements) : False := by
  have htop : (⊥ : Sieve e.obj.unop) = ⊤ := e.val.2.down.down
  have hmem : (⊥ : Sieve e.obj.unop).arrows (𝟙 e.obj.unop) := by rw [htop]; trivial
  exact hmem

/-- Empty system `[]` in `Γ, 0_𝔽`. -/
def pshEmptySys {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega}
    (A : PshTwoTy ℓ (pshExtF Γ (pshF0 Γ))) : PshTwoTm (pshExtF Γ (pshF0 Γ)) A := by
  cases ℓ with
  | false =>
    exact { eval := fun e ↦ False.elim (false_of_extF_f0 e)
            naturality := fun {e₁} _ _ ↦ False.elim (false_of_extF_f0 e₁) }
  | true =>
    exact { eval := fun e ↦ False.elim (false_of_extF_f0 e)
            naturality := fun {e₁} _ _ ↦ False.elim (false_of_extF_f0 e₁) }

theorem pshEmptySys_uniq {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega}
    {A : PshTwoTy ℓ (pshExtF Γ (pshF0 Γ))} (t u : PshTwoTm (pshExtF Γ (pshF0 Γ)) A) : t = u := by
  cases ℓ <;> exact PshTm.ext (funext fun e ↦ False.elim (false_of_extF_f0 e))

/-- Yoneda element morphism `yoneda(X) ⋙ uliftFunctor ⟶ Γ` with `X = e.obj.unop`. -/
private def yonedaElem1 {Γ : PshCtx.{0, 0, 1} CubeOmega} (e : Γ.Elements) :
    (yoneda.obj e.obj.unop ⋙ uliftFunctor.{1, 0} : PshCtx.{0, 0, 1} CubeOmega) ⟶ Γ :=
  yonedaElemMap.{0, 0, 1} e

private theorem yonedaElem1_subF_eq_f1 {Γ : PshCtx.{0, 0, 1} CubeOmega} {φ : PshFTm Γ}
    {e : Γ.Elements} (h : omegaInterval.faceSieve (φ.eval e) = ⊤) :
    substTm (yonedaElem1 e) φ = pshF1 _ := by
  apply PshTm.ext; funext y
  apply Subtype.ext
  change omegaInterval.faceSieve (φ.eval ((yonedaElem1 e).mapElements.obj y)) = ⊤
  have hnat : (omegaInterval.faceSieve (φ.eval e)).pullback y.val.down =
      omegaInterval.faceSieve (φ.eval ((yonedaElem1 e).mapElements.obj y)) :=
    congrArg Subtype.val (φ.naturality (homRestrict e y.val.down.op))
  rw [← hnat, h]
  exact Sieve.ext fun _ _ ↦ Iff.rfl

private theorem faceSup_top_iff {X : CubeOmegaᵒᵖ}
    (φ ψ : omegaInterval.facePresheaf.obj X) :
    omegaInterval.faceSieve (@Max.max _
        (omegaInterval.facePresheafDistribLattice omegaInterval_isDisjunctive X).toMax φ ψ) = ⊤ ↔
      omegaInterval.faceSieve φ = ⊤ ∨ omegaInterval.faceSieve ψ = ⊤ := by
  constructor
  · intro htop
    have hmem : (omegaInterval.faceSieve φ ⊔ omegaInterval.faceSieve ψ).arrows (𝟙 X.unop) := by
      change (omegaInterval.faceSieve (@Max.max _
        (omegaInterval.facePresheafDistribLattice omegaInterval_isDisjunctive X).toMax φ ψ)).arrows
        (𝟙 X.unop)
      rw [htop]; trivial
    rcases hmem with h1 | h2
    · left; refine Sieve.ext fun Y g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      simpa using (omegaInterval.faceSieve φ).downward_closed h1 g
    · right; refine Sieve.ext fun Y g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      simpa using (omegaInterval.faceSieve ψ).downward_closed h2 g
  · rintro (h1 | h2)
    · refine Sieve.ext fun Y g ↦ ⟨fun _ ↦ trivial, fun _ ↦ Or.inl (by rw [h1]; trivial)⟩
    · refine Sieve.ext fun Y g ↦ ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (by rw [h2]; trivial)⟩

private theorem extF_lift_yoneda_eq {Γ : PshCtx.{0, 0, 1} CubeOmega} {φ : PshFTm Γ}
    (e : Γ.Elements) (h : omegaInterval.faceSieve (φ.eval e) = ⊤) :
    (pshLiftToF (yonedaElem1 e) (yonedaElem1_subF_eq_f1 h)).mapElements.obj
        (elMk e.obj (ULift.up (𝟙 e.obj.unop))) =
      extEl e.obj e.val (ULift.up (PLift.up h)) := by
  have h1 : Γ.map (𝟙 e.obj.unop).op e.val = e.val := by rw [op_id, map_id_apply]
  refine Functor.Elements.ext _ _ rfl ?_
  rw [eqToHom_refl, map_id_apply]
  change extPair (isTrueTy.{0, 0, 1, 0} φ) (Γ.map (𝟙 e.obj.unop).op e.val) _ =
    extPair (isTrueTy.{0, 0, 1, 0} φ) e.val (ULift.up (PLift.up h))
  refine Sigma.ext h1 ?_
  have hs : ∀ {p₁ p₂ : Γ.obj e.obj} (hp : p₁ = p₂)
      (x₁ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk e.obj p₁))
      (x₂ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk e.obj p₂)), HEq x₁ x₂ := by
    rintro _ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
  exact hs h1 _ _

private theorem sysTwo_overlap {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTy.{0, 0, 1, w₁} Γ}
    (φ ψ : PshFTm Γ)
    (u₁ : PshTm (pshExtF Γ φ) (substTy (pshWkF Γ φ) A))
    (u₂ : PshTm (pshExtF Γ ψ) (substTy (pshWkF Γ ψ) A))
    (hagree : ∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
      (h₁ : substTm σ φ = pshF1 Δ) (h₂ : substTm σ ψ = pshF1 Δ),
      HEq (substTm (pshLiftToF σ h₁) u₁) (substTm (pshLiftToF σ h₂) u₂))
    (e : Γ.Elements) (h1 : omegaInterval.faceSieve (φ.eval e) = ⊤)
    (h2 : omegaInterval.faceSieve (ψ.eval e) = ⊤) :
    u₁.eval (extEl e.obj e.val (ULift.up (PLift.up h1))) =
      u₂.eval (extEl e.obj e.val (ULift.up (PLift.up h2))) := by
  have ha := eq_of_heq (hagree (yonedaElem1 e) (yonedaElem1_subF_eq_f1 h1)
    (yonedaElem1_subF_eq_f1 h2))
  have heval := congrArg (fun t : PshTm _ _ ↦ t.eval (elMk e.obj (ULift.up (𝟙 e.obj.unop)))) ha
  have hc1 : ∀ (x y : (pshExtF Γ φ).Elements) (hxy : x = y), HEq (u₁.eval x) (u₁.eval y) := by
    rintro _ _ rfl; rfl
  have hc2 : ∀ (x y : (pshExtF Γ ψ).Elements) (hxy : x = y), HEq (u₂.eval x) (u₂.eval y) := by
    rintro _ _ rfl; rfl
  exact eq_of_heq ((hc1 _ _ (extF_lift_yoneda_eq e h1)).symm.trans
    ((heq_of_eq heval).trans (hc2 _ _ (extF_lift_yoneda_eq e h2))))

/-- Binary compatible system at level `w₁` over `Γ, φ ∨ ψ`. -/
noncomputable def sysTwoLev {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTy.{0, 0, 1, w₁} Γ}
    (φ ψ : PshFTm Γ)
    (u₁ : PshTm (pshExtF Γ φ) (substTy (pshWkF Γ φ) A))
    (u₂ : PshTm (pshExtF Γ ψ) (substTy (pshWkF Γ ψ) A))
    (hagree : ∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
      (h₁ : substTm σ φ = pshF1 Δ) (h₂ : substTm σ ψ = pshF1 Δ),
      HEq (substTm (pshLiftToF σ h₁) u₁) (substTm (pshLiftToF σ h₂) u₂)) :
    PshTm (pshExtF Γ (pshFSup φ ψ)) (substTy (pshWkF Γ (pshFSup φ ψ)) A) where
  eval e := by
    classical
    exact if h1 : omegaInterval.faceSieve (φ.eval (elMk e.obj e.val.1)) = ⊤ then
      u₁.eval (extEl e.obj e.val.1 (ULift.up (PLift.up h1)))
    else
      u₂.eval (extEl e.obj e.val.1 (ULift.up (PLift.up
        (((faceSup_top_iff (φ.eval (elMk e.obj e.val.1))
          (ψ.eval (elMk e.obj e.val.1))).mp e.val.2.down.down).resolve_left h1))))
  naturality {e₁ e₂} f := by
    classical
    let b₁ : Γ.Elements := elMk e₁.obj e₁.val.1
    let b₂ : Γ.Elements := elMk e₂.obj e₂.val.1
    have hf1 : Γ.map f.hom b₁.val = b₂.val := congrArg Sigma.fst f.map_val
    let mf : b₁ ⟶ b₂ := elHom f.hom hf1
    by_cases h1 : omegaInterval.faceSieve (φ.eval b₁) = ⊤
    · have h1' : omegaInterval.faceSieve (φ.eval b₂) = ⊤ := by
        have hn : (omegaInterval.faceSieve (φ.eval b₁)).pullback f.hom.unop =
            omegaInterval.faceSieve (φ.eval b₂) := congrArg Subtype.val (φ.naturality mf)
        rw [← hn, h1]; exact Sieve.ext fun _ _ ↦ Iff.rfl
      change A.map _ (if h : omegaInterval.faceSieve (φ.eval b₁) = ⊤ then _ else _) =
        (if h : omegaInterval.faceSieve (φ.eval b₂) = ⊤ then _ else _)
      simp only [h1, h1', ↓reduceDIte]
      let m1 : extEl e₁.obj b₁.val (ULift.up (PLift.up h1)) ⟶
          extEl e₂.obj b₂.val (ULift.up (PLift.up h1')) :=
        elHom f.hom (Sigma.ext hf1 (by
          have hs : ∀ {p₁ p₂ : Γ.obj e₂.obj} (hp : p₁ = p₂)
              (x₁ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk e₂.obj p₁))
              (x₂ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk e₂.obj p₂)), HEq x₁ x₂ := by
            rintro _ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
          exact hs hf1 _ _))
      exact (map_eq_of_hom_eq A rfl _).trans (u₁.naturality m1)
    · have h2 : omegaInterval.faceSieve (ψ.eval b₁) = ⊤ :=
        ((faceSup_top_iff _ _).mp e₁.val.2.down.down).resolve_left h1
      have h2' : omegaInterval.faceSieve (ψ.eval b₂) = ⊤ := by
        have hn : (omegaInterval.faceSieve (ψ.eval b₁)).pullback f.hom.unop =
            omegaInterval.faceSieve (ψ.eval b₂) := congrArg Subtype.val (ψ.naturality mf)
        rw [← hn, h2]; exact Sieve.ext fun _ _ ↦ Iff.rfl
      change A.map _ (if h : omegaInterval.faceSieve (φ.eval b₁) = ⊤ then _ else _) =
        (if h : omegaInterval.faceSieve (φ.eval b₂) = ⊤ then _ else _)
      simp only [h1, ↓reduceDIte]
      let m2 : extEl e₁.obj b₁.val (ULift.up (PLift.up h2)) ⟶
          extEl e₂.obj b₂.val (ULift.up (PLift.up h2')) :=
        elHom f.hom (Sigma.ext hf1 (by
          have hs : ∀ {p₁ p₂ : Γ.obj e₂.obj} (hp : p₁ = p₂)
              (x₁ : (isTrueTy.{0, 0, 1, 0} ψ).obj (elMk e₂.obj p₁))
              (x₂ : (isTrueTy.{0, 0, 1, 0} ψ).obj (elMk e₂.obj p₂)), HEq x₁ x₂ := by
            rintro _ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
          exact hs hf1 _ _))
      by_cases h1' : omegaInterval.faceSieve (φ.eval b₂) = ⊤
      · simp only [h1', ↓reduceDIte]
        exact ((map_eq_of_hom_eq A rfl _).trans (u₂.naturality m2)).trans
          (sysTwo_overlap φ ψ u₁ u₂ hagree b₂ h1' h2').symm
      · simp only [h1', ↓reduceDIte]
        exact (map_eq_of_hom_eq A rfl _).trans (u₂.naturality m2)

theorem sysTwoLev_left {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTy.{0, 0, 1, w₁} Γ}
    (φ ψ : PshFTm Γ)
    (u₁ : PshTm (pshExtF Γ φ) (substTy (pshWkF Γ φ) A))
    (u₂ : PshTm (pshExtF Γ ψ) (substTy (pshWkF Γ ψ) A))
    (hagree : ∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
      (h₁ : substTm σ φ = pshF1 Δ) (h₂ : substTm σ ψ = pshF1 Δ),
      HEq (substTm (pshLiftToF σ h₁) u₁) (substTm (pshLiftToF σ h₂) u₂))
    {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (h₁ : substTm σ φ = pshF1 Δ) (hsup : substTm σ (pshFSup φ ψ) = pshF1 Δ) :
    HEq (substTm (pshLiftToF σ hsup) (sysTwoLev φ ψ u₁ u₂ hagree))
      (substTm (pshLiftToF σ h₁) u₁) := by
  classical
  refine heq_of_eq (PshTm.ext (funext fun e ↦ ?_))
  have htop1 : omegaInterval.faceSieve (φ.eval (σ.mapElements.obj e)) = ⊤ :=
    congrArg (fun ξ : PshFTm Δ ↦ omegaInterval.faceSieve (ξ.eval e)) h₁
  change (if h : omegaInterval.faceSieve (φ.eval (σ.mapElements.obj e)) = ⊤ then
    u₁.eval (extEl e.obj (σ.app e.obj e.val) (ULift.up (PLift.up h))) else _) =
    u₁.eval (extEl e.obj (σ.app e.obj e.val) (ULift.up (PLift.up htop1)))
  simp only [htop1, ↓reduceDIte]

theorem sysTwoLev_right {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTy.{0, 0, 1, w₁} Γ}
    (φ ψ : PshFTm Γ)
    (u₁ : PshTm (pshExtF Γ φ) (substTy (pshWkF Γ φ) A))
    (u₂ : PshTm (pshExtF Γ ψ) (substTy (pshWkF Γ ψ) A))
    (hagree : ∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
      (h₁ : substTm σ φ = pshF1 Δ) (h₂ : substTm σ ψ = pshF1 Δ),
      HEq (substTm (pshLiftToF σ h₁) u₁) (substTm (pshLiftToF σ h₂) u₂))
    {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (h₂ : substTm σ ψ = pshF1 Δ) (hsup : substTm σ (pshFSup φ ψ) = pshF1 Δ) :
    HEq (substTm (pshLiftToF σ hsup) (sysTwoLev φ ψ u₁ u₂ hagree))
      (substTm (pshLiftToF σ h₂) u₂) := by
  classical
  refine heq_of_eq (PshTm.ext (funext fun e ↦ ?_))
  have htop2 : omegaInterval.faceSieve (ψ.eval (σ.mapElements.obj e)) = ⊤ :=
    congrArg (fun ξ : PshFTm Δ ↦ omegaInterval.faceSieve (ξ.eval e)) h₂
  change (if h : omegaInterval.faceSieve (φ.eval (σ.mapElements.obj e)) = ⊤ then
    u₁.eval (extEl e.obj (σ.app e.obj e.val) (ULift.up (PLift.up h))) else
    u₂.eval (extEl e.obj (σ.app e.obj e.val) (ULift.up (PLift.up _)))) =
    u₂.eval (extEl e.obj (σ.app e.obj e.val) (ULift.up (PLift.up htop2)))
  by_cases h1 : omegaInterval.faceSieve (φ.eval (σ.mapElements.obj e)) = ⊤
  · simp only [h1, ↓reduceDIte]
    exact sysTwo_overlap φ ψ u₁ u₂ hagree (σ.mapElements.obj e) h1 htop2
  · simp only [h1, ↓reduceDIte]

theorem sysTwoLev_ext {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTy.{0, 0, 1, w₁} Γ}
    (φ ψ : PshFTm Γ)
    (t₁ t₂ : PshTm (pshExtF Γ (pshFSup φ ψ)) (substTy (pshWkF Γ (pshFSup φ ψ)) A))
    (hL : ∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ), substTm σ φ = pshF1 Δ →
      ∀ (hsup : substTm σ (pshFSup φ ψ) = pshF1 Δ),
        substTm (pshLiftToF σ hsup) t₁ = substTm (pshLiftToF σ hsup) t₂)
    (hR : ∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ), substTm σ ψ = pshF1 Δ →
      ∀ (hsup : substTm σ (pshFSup φ ψ) = pshF1 Δ),
        substTm (pshLiftToF σ hsup) t₁ = substTm (pshLiftToF σ hsup) t₂) :
    t₁ = t₂ := by
  apply PshTm.ext; funext e
  let b : Γ.Elements := elMk e.obj e.val.1
  have hsup_top : omegaInterval.faceSieve ((pshFSup φ ψ).eval b) = ⊤ := e.val.2.down.down
  have hsup_y : substTm (yonedaElem1 b) (pshFSup φ ψ) = pshF1 _ :=
    yonedaElem1_subF_eq_f1 hsup_top
  have hEq : substTm (pshLiftToF (yonedaElem1 b) hsup_y) t₁ =
      substTm (pshLiftToF (yonedaElem1 b) hsup_y) t₂ := by
    rcases (faceSup_top_iff _ _).mp hsup_top with h1 | h2
    · exact hL (yonedaElem1 b) (yonedaElem1_subF_eq_f1 h1) hsup_y
    · exact hR (yonedaElem1 b) (yonedaElem1_subF_eq_f1 h2) hsup_y
  have heval := congrArg (fun t : PshTm _ _ ↦ t.eval (elMk e.obj (ULift.up (𝟙 e.obj.unop)))) hEq
  have hsub : (pshLiftToF (yonedaElem1 b) hsup_y).mapElements.obj
      (elMk e.obj (ULift.up (𝟙 e.obj.unop))) = e :=
    (extF_lift_yoneda_eq b hsup_top).trans (by
      cases e with | @mk X p => cases p with | mk ρ h => cases h with | up h' =>
      cases h' with | up h'' => rfl)
  have hc : ∀ (x y : (pshExtF Γ (pshFSup φ ψ)).Elements) (hxy : x = y)
      (t : PshTm (pshExtF Γ (pshFSup φ ψ)) (substTy (pshWkF Γ (pshFSup φ ψ)) A)),
      HEq (t.eval x) (t.eval y) := by rintro _ _ rfl _; rfl
  exact eq_of_heq ((hc _ e hsub t₁).symm.trans ((heq_of_eq heval).trans (hc _ e hsub t₂)))

/-! ### Kan Composition `comp` at Level `w₁` -/

/-- Lift a morphism `f : e.obj ⟶ Y` in `φ(e)` to an element of `extI (extF Γ φ)`. -/
private def compFaceElem {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ : PshFTm Γ) (e : Γ.Elements)
    {Y : CubeOmegaᵒᵖ} (f : e.obj ⟶ Y) (r : omegaInterval.carrier.obj Y)
    (hf : (omegaInterval.faceSieve (φ.eval e)).arrows f.unop) :
    (pshExtI (pshExtF Γ φ)).Elements :=
  extEl Y (extPair (isTrueTy.{0, 0, 1, 0} φ) (Γ.map f e.val) (ULift.up (PLift.up (by
    have hn : (omegaInterval.faceSieve (φ.eval e)).pullback f.unop =
        omegaInterval.faceSieve (φ.eval (elemRestrict e f)) :=
      congrArg Subtype.val (φ.naturality (homRestrict e f))
    rw [← hn]
    refine Sieve.ext fun Z g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    exact (omegaInterval.faceSieve (φ.eval e)).downward_closed hf g)))) r

/-- Convert a tube `u : Tm (extI (extF Γ φ)) A[...]` into a `PartialLine` along
`intervalCtxPath`. -/
private def compToPartialLine {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ : PshFTm Γ)
    {A : PshTy.{0, 0, 1, w₁} (pshExtI Γ)}
    (u : PshTm (pshExtI (pshExtF Γ φ))
      (substTy (pshExtISub (pshWkI (pshExtF Γ φ) ≫ pshWkF Γ φ) (pshVarI (pshExtF Γ φ))) A))
    (e : Γ.Elements) :
    PartialLine omegaInterval A (intervalCtxPath omegaInterval e) (φ.eval e) where
  atI f r hf := u.eval (compFaceElem φ e f r hf)
  natural {Y Z} f g r hf := by
    let eY := compFaceElem φ e f r hf
    let eZ := compFaceElem φ e (f ≫ g) (omegaInterval.carrier.map g r)
      ((omegaInterval.faceSieve (φ.eval e)).downward_closed hf g.unop)
    let m : eY ⟶ eZ := elHom g (by
      refine Sigma.ext (Sigma.ext (map_comp_apply Γ f g e.val).symm ?_) (heq_of_eq rfl)
      have hs : ∀ {p₁ p₂ : Γ.obj Z} (hp : p₁ = p₂)
          (x₁ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk Z p₁))
          (x₂ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk Z p₂)), HEq x₁ x₂ := by
        rintro _ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
      exact hs (map_comp_apply Γ f g e.val).symm _ _)
    exact (map_eq_of_hom_eq A rfl _).trans (u.naturality m)

private def compBaseElem {Γ : PshCtx.{0, 0, 1} CubeOmega}
    {A : PshTy.{0, 0, 1, w₁} (pshExtI Γ)}
    (a₀ : PshTm Γ (substTy (pshExtISub (𝟙 Γ) (pshI0 Γ)) A)) (e : Γ.Elements) :
    A.obj ((intervalCtxPath omegaInterval e).elem (𝟙 e.obj)
      (⊥ : omegaInterval.carrier.obj e.obj)) :=
  A.map (elHom (𝟙 e.obj) (by
    change extPair (intervalTy omegaInterval Γ) (Γ.map (𝟙 e.obj) e.val)
        (omegaInterval.carrier.map (𝟙 e.obj) (⊥ : omegaInterval.carrier.obj e.obj)) =
      extPair (intervalTy omegaInterval Γ) (Γ.map (𝟙 e.obj) e.val)
        (⊥ : omegaInterval.carrier.obj e.obj)
    rw [omegaInterval.map_bot])) (a₀.eval e)

private theorem compBase_face {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ : PshFTm Γ)
    {A : PshTy.{0, 0, 1, w₁} (pshExtI Γ)}
    (u : PshTm (pshExtI (pshExtF Γ φ))
      (substTy (pshExtISub (pshWkI (pshExtF Γ φ) ≫ pshWkF Γ φ) (pshVarI (pshExtF Γ φ))) A))
    (a₀ : PshTm Γ (substTy (pshExtISub (𝟙 Γ) (pshI0 Γ)) A))
    (ha₀ : HEq (substTm (pshWkF Γ φ) a₀)
      (substTm (pshExtISub (𝟙 (pshExtF Γ φ)) (pshI0 (pshExtF Γ φ))) u))
    (e : Γ.Elements) {Y : CubeOmegaᵒᵖ} (f : e.obj ⟶ Y)
    (hf : (omegaInterval.faceSieve (φ.eval e)).arrows f.unop) :
    A.map ((intervalCtxPath omegaInterval e).homBot f) (compBaseElem a₀ e) =
      (compToPartialLine φ u e).atI f (⊥ : omegaInterval.carrier.obj Y) hf := by
  have htop : omegaInterval.faceSieve (φ.eval (elemRestrict e f)) = ⊤ := by
    have hn : (omegaInterval.faceSieve (φ.eval e)).pullback f.unop =
        omegaInterval.faceSieve (φ.eval (elemRestrict e f)) :=
      congrArg Subtype.val (φ.naturality (homRestrict e f))
    rw [← hn]
    refine Sieve.ext fun Z g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    exact (omegaInterval.faceSieve (φ.eval e)).downward_closed hf g
  let eF : (pshExtF Γ φ).Elements := extEl Y (Γ.map f e.val) (ULift.up (PLift.up htop))
  have ha_eq : (substTm (pshWkF Γ φ) a₀).eval eF =
      (substTm (pshExtISub (𝟙 (pshExtF Γ φ)) (pshI0 (pshExtF Γ φ))) u).eval eF := by
    have hstep : ∀ {T₁ T₂ : PshTy.{0, 0, 1, w₁} (pshExtF Γ φ)} (hT : T₁ = T₂)
        (t₁ : PshTm (pshExtF Γ φ) T₁) (t₂ : PshTm (pshExtF Γ φ) T₂),
        HEq t₁ t₂ → HEq (t₁.eval eF) (t₂.eval eF) := by
      rintro _ _ rfl t₁ _ rfl; rfl
    exact eq_of_heq (hstep (by
      rw [← substTy_comp, ← substTy_comp]
      congr 1) _ _ ha₀)
  have hnat := a₀.naturality (homRestrict e f)
  dsimp only [compBaseElem, compToPartialLine]
  rw [← map_comp_apply A]
  exact ((map_eq_of_hom_eq A
    (by simp [CtxPath.homBot_hom, homRestrict_hom]) _).trans hnat).trans ha_eq

/-- Kan composition `comp φ A u a₀ ha₀` at level `w₁`. -/
def compLev {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ : PshFTm Γ)
    {A : PshTy.{0, 0, 1, w₁} (pshExtI Γ)} (cA : CompStruct omegaInterval (pshExtI Γ) A)
    (u : PshTm (pshExtI (pshExtF Γ φ))
      (substTy (pshExtISub (pshWkI (pshExtF Γ φ) ≫ pshWkF Γ φ) (pshVarI (pshExtF Γ φ))) A))
    (a₀ : PshTm Γ (substTy (pshExtISub (𝟙 Γ) (pshI0 Γ)) A))
    (ha₀ : HEq (substTm (pshWkF Γ φ) a₀)
      (substTm (pshExtISub (𝟙 (pshExtF Γ φ)) (pshI0 (pshExtF Γ φ))) u)) :
    PshTm Γ (substTy (pshExtISub (𝟙 Γ) (pshI1 Γ)) A) where
  eval e :=
    A.map (elHom (𝟙 e.obj) (by
      change extPair (intervalTy omegaInterval Γ) (Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val))
          (omegaInterval.carrier.map (𝟙 e.obj) (⊤ : omegaInterval.carrier.obj e.obj)) =
        extPair (intervalTy omegaInterval Γ) e.val (⊤ : omegaInterval.carrier.obj e.obj)
      rw [map_id_apply, map_id_apply, omegaInterval.map_top]))
      (cA.comp (intervalCtxPath omegaInterval e) (φ.eval e) (compToPartialLine φ u e)
        (compBaseElem a₀ e) (fun f hf ↦ compBase_face φ u a₀ ha₀ e f hf))
  naturality {e₁ e₂} h := by
    have hγ : (intervalCtxPath omegaInterval e₁).restrict h.hom =
        intervalCtxPath omegaInterval e₂ := by
      apply CtxPath.ext; funext Y f r
      exact Sigma.ext ((map_comp_apply Γ h.hom f e₁.val).trans (congrArg (Γ.map f) h.map_val))
        (heq_of_eq rfl)
    have hφ : omegaInterval.facePresheaf.map h.hom (φ.eval e₁) = φ.eval e₂ := φ.naturality h
    let m₁ : (intervalCtxPath omegaInterval e₁).elem (𝟙 e₁.obj)
          (⊤ : omegaInterval.carrier.obj e₁.obj) ⟶
        (pshExtISub (𝟙 Γ) (pshI1 Γ)).mapElements.obj e₁ :=
      elHom (𝟙 e₁.obj) (by
        change extPair (intervalTy omegaInterval Γ) (Γ.map (𝟙 e₁.obj) (Γ.map (𝟙 e₁.obj) e₁.val))
            (omegaInterval.carrier.map (𝟙 e₁.obj) (⊤ : omegaInterval.carrier.obj e₁.obj)) =
          extPair (intervalTy omegaInterval Γ) e₁.val (⊤ : omegaInterval.carrier.obj e₁.obj)
        rw [map_id_apply, map_id_apply, omegaInterval.map_top])
    let m₂ : (intervalCtxPath omegaInterval e₂).elem (𝟙 e₂.obj)
          (⊤ : omegaInterval.carrier.obj e₂.obj) ⟶
        (pshExtISub (𝟙 Γ) (pshI1 Γ)).mapElements.obj e₂ :=
      elHom (𝟙 e₂.obj) (by
        change extPair (intervalTy omegaInterval Γ) (Γ.map (𝟙 e₂.obj) (Γ.map (𝟙 e₂.obj) e₂.val))
            (omegaInterval.carrier.map (𝟙 e₂.obj) (⊤ : omegaInterval.carrier.obj e₂.obj)) =
          extPair (intervalTy omegaInterval Γ) e₂.val (⊤ : omegaInterval.carrier.obj e₂.obj)
        rw [map_id_apply, map_id_apply, omegaInterval.map_top])
    let m₁₂ : ((intervalCtxPath omegaInterval e₁).restrict h.hom).elem (𝟙 e₂.obj)
          (⊤ : omegaInterval.carrier.obj e₂.obj) ⟶
        (pshExtISub (𝟙 Γ) (pshI1 Γ)).mapElements.obj e₂ :=
      elHom (𝟙 e₂.obj) (by
        change (pshExtI Γ).map (𝟙 e₂.obj)
            (((intervalCtxPath omegaInterval e₁).restrict h.hom).elem (𝟙 e₂.obj)
              (⊤ : omegaInterval.carrier.obj e₂.obj)).val =
          extPair (intervalTy omegaInterval Γ) e₂.val (⊤ : omegaInterval.carrier.obj e₂.obj)
        rw [hγ, map_id_apply]
        exact Sigma.ext (map_id_apply Γ e₂.val) (heq_of_eq rfl))
    let hb₁ := fun {Z : CubeOmegaᵒᵖ} (f : e₁.obj ⟶ Z)
        (hf : (omegaInterval.faceSieve (φ.eval e₁)).arrows f.unop) ↦
      compBase_face φ u a₀ ha₀ e₁ f hf
    have hlhs :
        A.map ((pshExtISub (𝟙 Γ) (pshI1 Γ)).mapElements.map h)
          (A.map m₁ (cA.comp (intervalCtxPath omegaInterval e₁) (φ.eval e₁)
            (compToPartialLine φ u e₁) (compBaseElem a₀ e₁) hb₁)) =
        A.map m₁₂ (A.map ((intervalCtxPath omegaInterval e₁).homTopRestrict h.hom)
          (cA.comp (intervalCtxPath omegaInterval e₁) (φ.eval e₁)
            (compToPartialLine φ u e₁) (compBaseElem a₀ e₁) hb₁)) := by
      rw [← map_comp_apply A, ← map_comp_apply A]
      exact map_eq_of_hom_eq A (by simp [CtxPath.homTopRestrict_hom, m₁, m₁₂]) _
    change A.map ((pshExtISub (𝟙 Γ) (pshI1 Γ)).mapElements.map h)
        (A.map m₁ (cA.comp (intervalCtxPath omegaInterval e₁) (φ.eval e₁)
          (compToPartialLine φ u e₁) (compBaseElem a₀ e₁) hb₁)) = A.map m₂ _
    rw [hlhs, cA.comp_natural]
    refine cA.map_comp_congr hγ hφ ?_ ?_ _ _ m₁₂ m₂ rfl
    · refine PartialLine.heq_of_atI_heq hγ hφ fun {Z} f r h₁ h₂ ↦ ?_
      have h₁' : (omegaInterval.faceSieve (φ.eval e₁)).arrows (h.hom ≫ f).unop := h₁
      have helem : compFaceElem φ e₁ (h.hom ≫ f) r h₁' = compFaceElem φ e₂ f r h₂ := by
        refine el_ext_rfl ?_
        have hfval : Γ.map (h.hom ≫ f) e₁.val = Γ.map f e₂.val :=
          (map_comp_apply Γ h.hom f e₁.val).trans (congrArg (Γ.map f) h.map_val)
        refine Sigma.ext (Sigma.ext hfval ?_) (heq_of_eq rfl)
        have hs : ∀ {p₁ p₂ : Γ.obj Z} (hp : p₁ = p₂)
            (x₁ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk Z p₁))
            (x₂ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk Z p₂)), HEq x₁ x₂ := by
          rintro _ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
        exact hs hfval _ _
      have hc : ∀ (x y : (pshExtI (pshExtF Γ φ)).Elements) (hxy : x = y),
          HEq (u.eval x) (u.eval y) := by rintro _ _ rfl; rfl
      exact hc _ _ helem
    · have ha : a₀.eval e₂ = A.map ((pshExtISub (𝟙 Γ) (pshI0 Γ)).mapElements.map h) (a₀.eval e₁) :=
        (a₀.naturality h).symm
      have heq := congrArg (fun p : CtxPath omegaInterval (pshExtI Γ) e₂.obj ↦
        p.elem (𝟙 e₂.obj) (⊥ : omegaInterval.carrier.obj e₂.obj)) hγ
      refine heq_of_map_eqToHom A heq ?_
      dsimp only [compBaseElem]
      rw [ha, ← map_comp_apply A, ← map_comp_apply A, ← map_comp_apply A]
      refine map_eq_of_hom_eq A ?_ _
      change 𝟙 e₁.obj ≫ (h.hom ≫ (eqToHom heq).hom) = h.hom ≫ 𝟙 e₂.obj
      rw [el_eqToHom_hom heq]; simp

theorem compLev_face {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ : PshFTm Γ)
    {A : PshTy.{0, 0, 1, w₁} (pshExtI Γ)} (cA : CompStruct omegaInterval (pshExtI Γ) A)
    (u a₀ ha₀) :
    HEq (substTm (pshWkF Γ φ) (compLev φ cA u a₀ ha₀))
      (substTm (pshExtISub (𝟙 (pshExtF Γ φ)) (pshI1 (pshExtF Γ φ))) u) := by
  have hty : substTy (pshWkF Γ φ) (substTy (pshExtISub (𝟙 Γ) (pshI1 Γ)) A) =
      substTy (pshExtISub (𝟙 (pshExtF Γ φ)) (pshI1 (pshExtF Γ φ)))
        (substTy (pshExtISub (pshWkI (pshExtF Γ φ) ≫ pshWkF Γ φ) (pshVarI (pshExtF Γ φ))) A) := by
    rw [← substTy_comp, ← substTy_comp]
    congr 1
  have hstep : ∀ {T₁ T₂ : PshTy.{0, 0, 1, w₁} (pshExtF Γ φ)} (hT : T₁ = T₂)
      (t₁ : PshTm (pshExtF Γ φ) T₁) (t₂ : PshTm (pshExtF Γ φ) T₂),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hty _ _ fun e ↦ ?_
  let e0 : Γ.Elements := (pshWkF Γ φ).mapElements.obj e
  have hmem : (omegaInterval.faceSieve (φ.eval e0)).arrows (𝟙 e.obj.unop) := by
    change (omegaInterval.faceSieve (φ.eval (elMk e.obj e.val.1))).arrows (𝟙 e.obj.unop)
    rw [e.val.2.down.down]; trivial
  have hcf := cA.comp_face (intervalCtxPath omegaInterval e0) (φ.eval e0)
    (compToPartialLine φ u e0) (compBaseElem a₀ e0) (fun f hf ↦ compBase_face φ u a₀ ha₀ e0 f hf)
    (𝟙 e0.obj) hmem
  have hm : (elHom (𝟙 e0.obj) (by
      change extPair (intervalTy omegaInterval Γ) (Γ.map (𝟙 e0.obj) (Γ.map (𝟙 e0.obj) e0.val))
          (omegaInterval.carrier.map (𝟙 e0.obj) (⊤ : omegaInterval.carrier.obj e0.obj)) =
        extPair (intervalTy omegaInterval Γ) e0.val (⊤ : omegaInterval.carrier.obj e0.obj)
      rw [map_id_apply, map_id_apply, omegaInterval.map_top]) :
      (intervalCtxPath omegaInterval e0).elem (𝟙 e0.obj) (⊤ : omegaInterval.carrier.obj e0.obj) ⟶
        (pshExtISub (𝟙 Γ) (pshI1 Γ)).mapElements.obj e0) =
    (intervalCtxPath omegaInterval e0).homTop (𝟙 e0.obj) ≫
      elHom (𝟙 e0.obj) (by
        change extPair (intervalTy omegaInterval Γ) (Γ.map (𝟙 e0.obj) (Γ.map (𝟙 e0.obj) e0.val))
            (omegaInterval.carrier.map (𝟙 e0.obj) (⊤ : omegaInterval.carrier.obj e0.obj)) =
          extPair (intervalTy omegaInterval Γ) e0.val (⊤ : omegaInterval.carrier.obj e0.obj)
        rw [map_id_apply, map_id_apply, omegaInterval.map_top]) :=
    Functor.Elements.Hom.ext (by simp [CtxPath.homTop_hom])
  change HEq (A.map _ (cA.comp _ _ _ _ _))
    (u.eval (extEl e.obj e.val (⊤ : omegaInterval.carrier.obj e.obj)))
  rw [hm, map_comp_apply A, hcf]
  let mU : compFaceElem φ e0 (𝟙 e.obj) (⊤ : omegaInterval.carrier.obj e.obj) hmem ⟶
      extEl e.obj e.val (⊤ : omegaInterval.carrier.obj e.obj) :=
    elHom (𝟙 e.obj) (by
      have hfst : Γ.map (𝟙 e.obj) (Γ.map (𝟙 e.obj) e.val.1) = e.val.1 := by
        rw [map_id_apply, map_id_apply]
      refine Sigma.ext (Sigma.ext hfst ?_) (heq_of_eq (omegaInterval.map_top _))
      have hs : ∀ {p₁ p₂ : Γ.obj e.obj} (hp : p₁ = p₂)
          (x₁ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk e.obj p₁))
          (x₂ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk e.obj p₂)), HEq x₁ x₂ := by
        rintro _ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
      exact hs hfst _ _)
  exact heq_of_eq ((map_eq_of_hom_eq A rfl _).trans (u.naturality mU))

theorem compLev_sub {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) (φ : PshFTm Γ)
    {A : PshTy.{0, 0, 1, w₁} (pshExtI Γ)} (cA : CompStruct omegaInterval (pshExtI Γ) A)
    (u a₀ ha₀)
    (u' : PshTm (pshExtI (pshExtF Δ (substTm σ φ)))
      (substTy (pshExtISub (pshWkI _ ≫ pshWkF Δ (substTm σ φ)) (pshVarI _))
        (substTy (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A)))
    (hu' : HEq u' (substTm (pshExtISub (pshWkI (pshExtF Δ (substTm σ φ)) ≫
      pshLiftToF (pshWkF Δ (substTm σ φ) ≫ σ) (by rw [substTm_comp]; exact pshSubF_wkF _ _))
      (pshVarI _)) u))
    (a₀' : PshTm Δ (substTy (pshExtISub (𝟙 Δ) (pshI0 Δ))
      (substTy (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A)))
    (ha₀' : HEq a₀' (substTm σ a₀))
    (hcompat : HEq (substTm (pshWkF Δ (substTm σ φ)) a₀')
      (substTm (pshExtISub (𝟙 (pshExtF Δ (substTm σ φ))) (pshI0 _)) u')) :
    HEq (substTm σ (compLev φ cA u a₀ ha₀))
      (compLev (substTm σ φ) (substCompStruct (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) cA)
        u' a₀' hcompat) := by
  let σI : pshExtI Δ ⟶ pshExtI Γ := pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)
  have hty : substTy σ (substTy (pshExtISub (𝟙 Γ) (pshI1 Γ)) A) =
      substTy (pshExtISub (𝟙 Δ) (pshI1 Δ)) (substTy σI A) := by
    rw [← substTy_comp, ← substTy_comp]
    congr 1
  have hstep : ∀ {T₁ T₂ : PshTy.{0, 0, 1, w₁} Δ} (hT : T₁ = T₂)
      (t₁ : PshTm Δ T₁) (t₂ : PshTm Δ T₂),
      (∀ e, HEq (t₁.eval e) (t₂.eval e)) → HEq t₁ t₂ := by
    rintro _ _ rfl t₁ t₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hty _ _ fun e ↦ ?_
  have hγ : intervalCtxPath omegaInterval (σ.mapElements.obj e) =
      (intervalCtxPath omegaInterval e).postcomp σI := by
    apply CtxPath.ext; funext Y f r
    exact Sigma.ext (by
      change Γ.map f (σ.app e.obj e.val) = σ.app Y (Δ.map f e.val)
      exact (NatTrans.naturality_apply σ f e.val).symm) (heq_of_eq rfl)
  have heval_u : ∀ {Y : CubeOmegaᵒᵖ} (f : e.obj ⟶ Y) (r : omegaInterval.carrier.obj Y)
      (h1 : (omegaInterval.faceSieve (φ.eval (σ.mapElements.obj e))).arrows f.unop)
      (h2 : (omegaInterval.faceSieve ((substTm σ φ).eval e)).arrows f.unop),
      HEq ((compToPartialLine φ u (σ.mapElements.obj e)).atI f r h1)
        ((compToPartialLine (substTm σ φ) u' e).atI f r h2) := fun {Y} f r h1 h2 ↦ by
    have hstepU : ∀ {T₁ T₂ : PshTy.{0, 0, 1, w₁} (pshExtI (pshExtF Δ (substTm σ φ)))}
        (hT : T₁ = T₂) (t₁ : PshTm _ T₁) (t₂ : PshTm _ T₂),
        HEq t₁ t₂ → HEq (t₁.eval (compFaceElem (substTm σ φ) e f r h2))
          (t₂.eval (compFaceElem (substTm σ φ) e f r h2)) := by
      rintro _ _ rfl t₁ _ rfl; rfl
    have hu_pt := hstepU (by
      rw [← substTy_comp, ← substTy_comp]
      congr 1) u' _ hu'
    have heq_el : compFaceElem φ (σ.mapElements.obj e) f r h1 =
        (pshExtISub (pshWkI (pshExtF Δ (substTm σ φ)) ≫
          pshLiftToF (pshWkF Δ (substTm σ φ) ≫ σ) (by rw [substTm_comp]; exact pshSubF_wkF _ _))
          (pshVarI _)).mapElements.obj (compFaceElem (substTm σ φ) e f r h2) := by
      refine el_ext_rfl ?_
      have hfst : Γ.map f (σ.app e.obj e.val) = σ.app Y (Δ.map f e.val) :=
        (NatTrans.naturality_apply σ f e.val).symm
      refine Sigma.ext (Sigma.ext hfst ?_) (heq_of_eq rfl)
      have hs : ∀ {p₁ p₂ : Γ.obj Y} (hp : p₁ = p₂)
          (x₁ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk Y p₁))
          (x₂ : (isTrueTy.{0, 0, 1, 0} φ).obj (elMk Y p₂)), HEq x₁ x₂ := by
        rintro _ _ rfl ⟨⟨_⟩⟩ ⟨⟨_⟩⟩; rfl
      exact hs hfst _ _
    have hc : ∀ (x y : (pshExtI (pshExtF Γ φ)).Elements) (hxy : x = y),
        HEq (u.eval x) (u.eval y) := by rintro _ _ rfl; rfl
    exact (hc _ _ heq_el).trans hu_pt.symm
  have heval_a0 : HEq (compBaseElem a₀ (σ.mapElements.obj e)) (compBaseElem a₀' e) := by
    have hstepA : ∀ {T₁ T₂ : PshTy.{0, 0, 1, w₁} Δ} (hT : T₁ = T₂)
        (t₁ : PshTm Δ T₁) (t₂ : PshTm Δ T₂),
        HEq t₁ t₂ → HEq (t₁.eval e) (t₂.eval e) := by
      rintro _ _ rfl t₁ _ rfl; rfl
    have ha_pt := (hstepA (by
      rw [← substTy_comp, ← substTy_comp]
      congr 1) a₀' (substTm σ a₀) ha₀').symm
    have hE1 : (pshExtISub (𝟙 Γ) (pshI0 Γ)).mapElements.obj (σ.mapElements.obj e) =
        σI.mapElements.obj ((pshExtISub (𝟙 Δ) (pshI0 Δ)).mapElements.obj e) := rfl
    have hE2 := congrArg (fun p : CtxPath omegaInterval (pshExtI Γ) e.obj ↦
      p.elem (𝟙 e.obj) (⊥ : omegaInterval.carrier.obj e.obj)) hγ
    have hm : ∀ {p₁ p₂ q₁ q₂ : (pshExtI Γ).Elements} (hp : p₁ = p₂) (hq : q₁ = q₂)
        (m₁ : p₁ ⟶ q₁) (m₂ : p₂ ⟶ q₂) (hm : HEq m₁.hom m₂.hom)
        {x₁ : A.obj p₁} {x₂ : A.obj p₂} (hx : HEq x₁ x₂),
        HEq (A.map m₁ x₁) (A.map m₂ x₂) := by
      rintro _ _ _ _ rfl rfl m₁ m₂ hm _ _ rfl
      exact heq_of_eq (map_eq_of_hom_eq A (eq_of_heq hm) _)
    exact hm hE1 hE2 _ _ (heq_of_eq rfl) ha_pt
  let u₂_post : PartialLine omegaInterval A ((intervalCtxPath omegaInterval e).postcomp σI)
      ((substTm σ φ).eval e) :=
    { atI := fun f r hf ↦ (compToPartialLine (substTm σ φ) u' e).atI f r hf
      natural := fun f g r hf ↦ (compToPartialLine (substTm σ φ) u' e).natural f g r hf }
  have hcomp := cA.comp_congr hγ rfl
    (PartialLine.heq_of_atI_heq (u₁ := compToPartialLine φ u (σ.mapElements.obj e))
      (u₂ := u₂_post) hγ rfl (fun f r h1 h2 ↦ heval_u f r h1 h2)) heval_a0
    (fun f hf ↦ compBase_face φ u a₀ ha₀ (σ.mapElements.obj e) f hf)
    (fun f hf ↦ compBase_face (substTm σ φ) u' a₀' hcompat e f hf)
  have hm_top : ∀ {p₁ p₂ q₁ q₂ : (pshExtI Γ).Elements} (hp : p₁ = p₂) (hq : q₁ = q₂)
      (m₁ : p₁ ⟶ q₁) (m₂ : p₂ ⟶ q₂) (hm : HEq m₁.hom m₂.hom)
      {x₁ : A.obj p₁} {x₂ : A.obj p₂} (hx : HEq x₁ x₂),
      HEq (A.map m₁ x₁) (A.map m₂ x₂) := by
    rintro _ _ _ _ rfl rfl m₁ m₂ hm _ _ rfl
    exact heq_of_eq (map_eq_of_hom_eq A (eq_of_heq hm) _)
  exact hm_top (congrArg (fun p : CtxPath omegaInterval (pshExtI Γ) e.obj ↦
    p.elem (𝟙 e.obj) (⊤ : omegaInterval.carrier.obj e.obj)) hγ) rfl _ _ (heq_of_eq rfl) hcomp

end ModelBase

end Papers.arxiv_1606_05223
