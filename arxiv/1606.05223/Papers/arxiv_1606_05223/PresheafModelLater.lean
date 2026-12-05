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
# Strict Presheaf Later Types `▷[ξ] A`, Delayed Substitutions, and `dfix`

This module constructs the strictly substitution-stable later type former `▷[ξ] A` via pullback
from the universal presheaf context `LaterUnivCtx := ▷ 𝒰^ω_f`, finite delayed-substitution
telescopes `PshDelSub` with full substitution functoriality, `next[ξ]. t` obeying all rules of
Figures 2–5, and the delayed fixed-point operator `dfix^r x. t` obeying Figure 6.

## Main definitions

- `LaterUnivCtx`, `classifyLater`, `laterCode`, `nextCode`: fibrant later types at any level `w₁`.
- `PshDelSub`, `pshEmptyDel`, `pshExtDel`, `pshSubDelCtx`, `pshSubDelProj`, `pshSubDel`,
  `pshLiftDel`: finite two-level delayed substitutions with strict pullback functoriality.
- `dfixLev`, `subTm_dfixLev`, `dfixLev_one`: delayed fixed points at any level `w₁`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe w₁

section LaterModel

/-! ### Universal Context `LaterUnivCtx := ▷ 𝒰^ω_f` and `laterCode` -/

/-- Universal presheaf context `▷ 𝒰^ω_f` of delayed fibrant types. -/
abbrev LaterUnivCtx : PshCtx.{0, 0, w₁ + 1} CubeOmega :=
  laterPsh.{w₁ + 1}.obj (fibUniverse.{0, 0, w₁} omegaInterval)

theorem laterPsh_map_nextPsh {X : PshCtx.{0, 0, w₁ + 1} CubeOmega} :
    laterPsh.{w₁ + 1}.map (nextPsh.app X) = nextPsh.app (laterPsh.{w₁ + 1}.obj X) := by
  refine NatTrans.ext <| funext fun A ↦ ?_
  cases A with | op p =>
  cases p with | mk I n =>
  cases n with
  | zero => exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  | succ m =>
    cases m with
    | zero => exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | succ k =>
      refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
      change X.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ k))) x =
        X.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_of_succ_le_succ (Nat.le_succ (k + 1))))) x
      rfl

/-- Universal delayed substitution `LaterUnivCtx ⇝ fibUniverse`. -/
@[expose]
def univLaterDel :
    SemDelSubst LaterUnivCtx.{w₁} (fibUniverse.{0, 0, w₁} omegaInterval)
      (nextPsh.app (fibUniverse.{0, 0, w₁} omegaInterval)) where
  morph := 𝟙 LaterUnivCtx.{w₁}
  comm := by
    rw [Category.id_comp]
    exact laterPsh_map_nextPsh

/-- Identity code over `fibUniverse`. -/
@[expose]
def univIdCode :
    PshTm (fibUniverse.{0, 0, w₁} omegaInterval)
      (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval (fibUniverse.{0, 0, w₁} omegaInterval)) where
  eval e := e.val
  naturality f := f.map_val

/-- Universal `▷`-type code over `LaterUnivCtx`. -/
noncomputable def univLaterCode :
    PshTm LaterUnivCtx.{w₁}
      (fibUniverseTy.{0, 0, w₁, w₁ + 1} omegaInterval LaterUnivCtx.{w₁}) :=
  codeFibTy ⟨laterTy univLaterDel.{w₁} (elFib univIdCode.{w₁}),
    laterCompStruct univLaterDel.{w₁} (compFib univIdCode.{w₁})⟩

/-- Classifying morphism `liftCtx Γ ⟶ LaterUnivCtx` for `(ξ, A)`. -/
@[expose]
def classifyLater {Γ Δ : PshCtx.{0, 0, max 1 w₁} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π)
    (A : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)) :
    liftCtx.{w₁} Γ ⟶ LaterUnivCtx.{w₁} where
  app X :=
    match X with
    | op (_, 0) => TypeCat.ofHom fun _ ↦ PUnit.unit
    | op (I, m + 1) => TypeCat.ofHom fun ρ ↦
        A.eval (elMk (op (I, m)) (ξ.morph.app (op (I, m + 1)) ρ.down))
  naturality {X Y} f :=
    match X, Y, f with
    | _, op (_, 0), _ => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | op (_, 0), op (_, k + 1), f => absurd (leOfHom f.unop.2) (Nat.not_succ_le_zero k)
    | op (I, m + 1), op (J, k + 1), f => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ by
      have hξ := NatTrans.naturality_apply ξ.morph f ρ.down
      let m' : (elMk (op (I, m)) (ξ.morph.app (op (I, m + 1)) ρ.down) : Δ.Elements) ⟶
          elMk (op (J, k)) (ξ.morph.app (op (J, k + 1)) (Γ.map f ρ.down)) :=
        elHom (prodOpHom f.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.unop.2)))) hξ.symm
      exact (A.naturality m').symm

/-- Fibrant `▷[ξ] A` code at level `w₁`. -/
noncomputable def laterCode {Γ Δ : PshCtx.{0, 0, max 1 w₁} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π)
    (A : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)) :
    PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ) :=
  downUnivTm.{w₁} (substTm (classifyLater.{w₁} ξ A) univLaterCode.{w₁})

theorem elFib_laterCode {Γ Δ : PshCtx.{0, 0, max 1 w₁} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π)
    (A : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)) :
    elFib (laterCode.{w₁} ξ A) = laterTy ξ (elFib A) := by
  have h1 : elFib (laterCode.{w₁} ξ A) =
      liftElem.{w₁} Γ ⋙ (classifyLater.{w₁} ξ A).mapElements ⋙
        laterTy univLaterDel.{w₁} (elFib univIdCode.{w₁}) := by
    dsimp only [laterCode, univLaterCode]
    rw [elFib_downUnivTm, elFib_substTm, elFib_codeFibTy_eq]
  rw [h1]
  refine CategoryTheory.Functor.ext (fun e ↦ ?_) fun e₁ e₂ f ↦ ?_
  · cases e with | @mk X ρ =>
    cases X with | op p =>
    cases p with | mk I n =>
    cases n <;> rfl
  · cases e₁ with | @mk X₁ ρ₁ =>
    cases e₂ with | @mk X₂ ρ₂ =>
    cases X₁ with | op p₁ =>
    cases X₂ with | op p₂ =>
    cases p₁ with | mk I m =>
    cases p₂ with | mk J k =>
    cases k with
    | zero => exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | succ k' =>
      cases m with
      | zero => exact absurd (leOfHom f.hom.unop.2) (Nat.not_succ_le_zero k')
      | succ m' =>
        refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
        rfl

theorem laterCode_congr {Γ Δ₁ Δ₂ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {π₁ : Δ₁ ⟶ Γ} {π₂ : Δ₂ ⟶ Γ}
    (ξ₁ : SemDelSubst Γ Δ₁ π₁) (ξ₂ : SemDelSubst Γ Δ₂ π₂)
    (A₁ : PshTm Δ₁ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ₁))
    (A₂ : PshTm Δ₂ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ₂))
    (h : ∀ (I : Cube) (m : ℕ) (ρ : Γ.obj (op (I, m + 1))),
      A₁.eval (elMk (op (I, m)) (ξ₁.morph.app (op (I, m + 1)) ρ)) =
        A₂.eval (elMk (op (I, m)) (ξ₂.morph.app (op (I, m + 1)) ρ))) :
    laterCode.{w₁} ξ₁ A₁ = laterCode.{w₁} ξ₂ A₂ := by
  dsimp only [laterCode]
  have hcl : classifyLater.{w₁} ξ₁ A₁ = classifyLater.{w₁} ξ₂ A₂ := by
    refine NatTrans.ext <| funext fun X ↦ ?_
    cases X with | op p =>
    cases p with | mk I n =>
    cases n with
    | zero => exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | succ m =>
      exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ h I m ρ.down
  rw [hcl]

/-- Term introduction `next[ξ]. t` into `elFib (laterCode ξ A)`. -/
noncomputable def nextCode {Γ Δ : PshCtx.{0, 0, max 1 w₁} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π)
    {A : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
    (t : PshTm Δ (elFib A)) : PshTm Γ (elFib (laterCode.{w₁} ξ A)) :=
  cast (congrArg (PshTm Γ) (elFib_laterCode.{w₁} ξ A).symm) (nextTm ξ t)

/-! ### Level-Polymorphic Delayed-Substitution Extension & Two-Level Wrappers -/

/-- Underlying presheaf morphism for extending a delayed substitution by a `Type w₁` family
(works uniformly for `w₁ = 0` and `w₁ = 1` over `PshCtx.{0, 0, 1}`). -/
@[expose]
def extDelSubstMorphLev {Γ Δ : PshCtx.{0, 0, max 1 w₁} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (B : PshTy.{0, 0, max 1 w₁, w₁} Δ)
    (t : PshTm Γ (laterTy ξ B)) :
    Γ ⟶ laterPsh.{max 1 w₁}.obj (extCtx.{0, 0, max 1 w₁, w₁} Δ B) where
  app A :=
    match A with
    | op (_, 0) => TypeCat.ofHom fun _ ↦ PUnit.unit
    | op (I, m + 1) => TypeCat.ofHom fun ρ ↦
        extPair B (ξ.morph.app (op (I, m + 1)) ρ) (t.eval (elMk (op (I, m + 1)) ρ))
  naturality {A C} f :=
    match A, C, f with
    | _, op (_, 0), _ => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | op (_, 0), op (_, k + 1), f => absurd (leOfHom f.unop.2) (Nat.not_succ_le_zero k)
    | op (I, m + 1), op (J, k + 1), f => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ by
      have hξ := NatTrans.naturality_apply ξ.morph f ρ
      have hfst : Δ.map (prodOpHom f.unop.1
          (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.unop.2))))
          (ξ.morph.app (op (I, m + 1)) ρ) = ξ.morph.app (op (J, k + 1)) (Γ.map f ρ) :=
        hξ.symm
      have ht := t.naturality (elHom f rfl :
        elMk (op (I, m + 1)) ρ ⟶ elMk (op (J, k + 1)) (Γ.map f ρ))
      exact Sigma.ext hfst.symm (by
        have hE : elMk (op (J, k)) (ξ.morph.app (op (J, k + 1)) (Γ.map f ρ)) =
            elMk (op (J, k)) (Δ.map (prodOpHom f.unop.1
              (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.unop.2))))
              (ξ.morph.app (op (I, m + 1)) ρ)) := el_ext_rfl hfst.symm
        refine heq_of_map_eqToHom B hE ?_
        refine (congrArg (B.map (eqToHom hE)) ht.symm).trans ?_
        refine (map_comp_apply B _ _ _).symm.trans ?_
        exact map_eq_of_hom_eq B (by
          rw [Functor.Elements.comp_hom, el_eqToHom_hom hE]
          apply Quiver.Hom.unop_inj
          exact Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)) _)

/-- Extending a semantic delayed substitution `ξ : Γ ⇝ Δ` by a `Type w₁` family `B`. -/
@[expose]
def extDelSubstLev {Γ Δ : PshCtx.{0, 0, max 1 w₁} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (B : PshTy.{0, 0, max 1 w₁, w₁} Δ)
    (t : PshTm Γ (laterTy ξ B)) :
    SemDelSubst Γ (extCtx.{0, 0, max 1 w₁, w₁} Δ B) (projCtx.{0, 0, max 1 w₁, w₁} Δ B ≫ π) where
  morph := extDelSubstMorphLev ξ B t
  comm := by
    rw [laterPsh.map_comp, ← Category.assoc]
    have hproj : extDelSubstMorphLev ξ B t ≫
        laterPsh.map (projCtx.{0, 0, max 1 w₁, w₁} Δ B) = ξ.morph := by
      refine NatTrans.ext <| funext fun A ↦
        match A with
        | op (_, 0) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
        | op (_, _ + 1) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    rw [hproj, ξ.comm]

/-- Two-level later type `▷[ξ] A : PshTwoTy ℓ Γ`. -/
noncomputable def laterTwoTy {ℓ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) : PshTwoTy ℓ Δ → PshTwoTy ℓ Γ :=
  match ℓ with
  | false => fun A ↦ ULift.up (laterCode.{0} ξ A.down)
  | true => fun A ↦ laterCode.{1} ξ A

/-- Two-level `next[ξ]. t : PshTwoTm Γ (laterTwoTy ξ A)`. -/
noncomputable def nextTwoTm {ℓ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {A : PshTwoTy ℓ Δ} :
    PshTwoTm Δ A → PshTwoTm Γ (laterTwoTy ξ A) :=
  match ℓ with
  | false => fun t ↦ nextCode.{0} ξ t
  | true => fun t ↦ nextCode.{1} ξ t

/-- Extend a semantic delayed substitution by a two-level type `B : PshTwoTy ℓ Δ`. -/
noncomputable def extDelTwo {ℓ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (B : PshTwoTy ℓ Δ) (t : PshTwoTm Γ (laterTwoTy ξ B)) :
    SemDelSubst Γ (pshExt Δ B) (pshWk Δ B ≫ π) :=
  match ℓ with
  | false =>
      extDelSubstLev.{0} ξ (elFib B.down)
        (cast (congrArg (PshTm Γ) (elFib_laterCode.{0} ξ B.down)) t)
  | true =>
      extDelSubstLev.{1} ξ (elFib B)
        (cast (congrArg (PshTm Γ) (elFib_laterCode.{1} ξ B)) t)

/-! ### Finite Delayed-Substitution Telescopes (`DelTele` / `PshDelSub`) -/

/-- Inductive telescope witness for a semantic delayed substitution `ξ : Γ ⇝ Δ`. -/
inductive DelTele : ∀ (Γ Δ : PshCtx.{0, 0, 1} CubeOmega) (π : Δ ⟶ Γ),
    SemDelSubst Γ Δ π → Type 2
  | empty (Γ : PshCtx.{0, 0, 1} CubeOmega) : DelTele Γ Γ (𝟙 Γ) (emptyDelSubst Γ)
  | ext {ℓ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
      {s : SemDelSubst Γ Δ π} (ξ : DelTele Γ Δ π s) (B : PshTwoTy ℓ Δ)
      (t : PshTwoTm Γ (laterTwoTy s B)) :
      DelTele Γ (pshExt Δ B) (pshWk Δ B ≫ π) (extDelTwo s B t)

/-- Finite delayed substitution `Γ ⇝ Δ` over `π : Δ ⟶ Γ`. -/
structure PshDelSub (Γ Δ : PshCtx.{0, 0, 1} CubeOmega) (π : Δ ⟶ Γ) : Type 2 where
  /-- Underlying semantic delayed substitution morphism `Γ ⟶ ▸ Δ`. -/
  sem : SemDelSubst Γ Δ π
  /-- Inductive telescope witness for `sem`. -/
  tele : DelTele Γ Δ π sem

/-- Empty delayed substitution `· : Γ ⇝ Γ`. -/
def pshEmptyDel (Γ : PshCtx.{0, 0, 1} CubeOmega) : PshDelSub Γ Γ (𝟙 Γ) :=
  ⟨emptyDelSubst Γ, DelTele.empty Γ⟩

/-- Extend a delayed substitution `ξ : Γ ⇝ Δ` by `x ← t`. -/
noncomputable def pshExtDel {ℓ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ Δ) (t : PshTwoTm Γ (laterTwoTy ξ.sem B)) :
    PshDelSub Γ (pshExt Δ B) (pshWk Δ B ≫ π) :=
  ⟨extDelTwo ξ.sem B t, DelTele.ext ξ.tele B t⟩

/-- Pullback bundle of a `DelTele` along `σ : Θ ⟶ Γ`. -/
structure SubDelData {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Θ ⟶ Γ) (π : Δ ⟶ Γ)
    (s : SemDelSubst Γ Δ π) : Type 2 where
  /-- Pulled-back extended context `Δ'`. -/
  ctx : PshCtx.{0, 0, 1} CubeOmega
  /-- Projection morphism `Δ' ⟶ Θ`. -/
  proj : ctx ⟶ Θ
  /-- Pulled-back semantic delayed substitution `Θ ⇝ Δ'`. -/
  sem : SemDelSubst Θ ctx proj
  /-- Inductive telescope witness for `sem`. -/
  tele : DelTele Θ ctx proj sem
  /-- Lifted substitution morphism `Δ' ⟶ Δ`. -/
  lift : ctx ⟶ Δ
  /-- Commutativity of the pullback square `lift ≫ π = proj ≫ σ`. -/
  comm : lift ≫ π = proj ≫ σ
  /-- Compatibility of delayed morphisms `sem.morph ≫ ▸(lift) = σ ≫ s.morph`. -/
  morph_comm : sem.morph ≫ laterPsh.map lift = σ ≫ s.morph

private theorem laterTwoTy_sub_of_morph {ℓ : Bool} {Θ Γ Δ Δ' : PshCtx.{0, 0, 1} CubeOmega}
    {π : Δ ⟶ Γ} {π' : Δ' ⟶ Θ} (σ : Θ ⟶ Γ) (l : Δ' ⟶ Δ)
    (s : SemDelSubst Γ Δ π) (s' : SemDelSubst Θ Δ' π')
    (hm : s'.morph ≫ laterPsh.map l = σ ≫ s.morph) (A : PshTwoTy ℓ Δ) :
    pshSubTy σ (laterTwoTy s A) = laterTwoTy s' (pshSubTy l A) := by
  cases ℓ with
  | false =>
    rw [pshSubTy_false, pshSubTy_false]
    dsimp only [laterTwoTy]
    apply ULift.ext
    dsimp only [laterCode]
    rw [← downUnivTm_substTm, ← substTm_comp]
    have hcl : liftCtxMap.{0} σ ≫ classifyLater.{0} s A.down =
        classifyLater.{0} s' (substTm l A.down) := by
      refine NatTrans.ext <| funext fun X ↦ ?_
      cases X with | op p =>
      cases p with | mk I n =>
      cases n with
      | zero => exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
      | succ m =>
        refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ ?_
        have hpt := congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
          (congrArg (fun τ : Θ ⟶ laterPsh.obj Δ ↦ τ.app (op (I, m + 1))) hm))) ρ.down
        have hcong : ∀ x y : Δ.obj (op (I, m)), x = y →
            A.down.eval (elMk (op (I, m)) x) = A.down.eval (elMk (op (I, m)) y) := by
          rintro _ _ rfl; rfl
        exact hcong _ _ hpt.symm
    rw [hcl]
  | true =>
    rw [pshSubTy_true, pshSubTy_true]
    dsimp only [laterTwoTy, laterCode]
    rw [← downUnivTm_substTm, ← substTm_comp]
    have hcl : liftCtxMap.{1} σ ≫ classifyLater.{1} s A =
        classifyLater.{1} s' (substTm l A) := by
      refine NatTrans.ext <| funext fun X ↦ ?_
      cases X with | op p =>
      cases p with | mk I n =>
      cases n with
      | zero => exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
      | succ m =>
        refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ ?_
        have hpt := congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
          (congrArg (fun τ : Θ ⟶ laterPsh.obj Δ ↦ τ.app (op (I, m + 1))) hm))) ρ.down
        have hcong : ∀ x y : Δ.obj (op (I, m)), x = y →
            A.eval (elMk (op (I, m)) x) = A.eval (elMk (op (I, m)) y) := by
          rintro _ _ rfl; rfl
        exact hcong _ _ hpt.symm
    rw [hcl]

private theorem pshSub0Sub_eq {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} {A : PshTwoTy ℓ Γ}
    (t : PshTwoTm Γ A) :
    pshBaseCwF.sub0Sub t =
      pshExtSub (𝟙 Γ) (pshBaseCwF.castTy (ℓ := ℓ) (pshBaseCwF.subTy_id A).symm t) := by
  refine (pshBaseCwF.extSub_eta (pshBaseCwF.sub0Sub t)).symm.trans ?_
  refine pshBaseCwF.extSub_congr (pshBaseCwF.sub0Sub_wk t) ?_
  have hc : ∀ {X Y : PshTwoTy ℓ Γ} (h : X = Y) (x : PshTwoTm Γ X),
      HEq (h ▸ x : PshTwoTm Γ Y) x := by rintro _ _ rfl _; rfl
  exact (hc _ _).trans ((pshBaseCwF.subTm_sub0Sub_var0 t).trans (pshBaseCwF.castTy_heq _ t).symm)

private theorem pshLiftSub_eq {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega}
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

private theorem pshSwapSub_eq {ℓ₁ ℓ₂ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega}
    (B : PshTwoTy ℓ₁ Γ) (C : PshTwoTy ℓ₂ Γ) :
    pshBaseCwF.swapSub B C =
      pshExtSub
        (pshExtSub (pshWk (pshExt Γ C) (pshBaseCwF.wkTy C B) ≫ pshWk Γ C)
          (pshBaseCwF.castTy (ℓ := ℓ₁)
            (pshBaseCwF.subTy_comp (pshWk (pshExt Γ C) (pshBaseCwF.wkTy C B)) (pshWk Γ C) B)
            (pshVar0 (pshExt Γ C) (pshBaseCwF.wkTy C B))))
        (pshBaseCwF.castTy (ℓ := ℓ₂) (by
            have h1 := pshBaseCwF.subTy_comp
              (pshExtSub (pshWk (pshExt Γ C) (pshBaseCwF.wkTy C B) ≫ pshWk Γ C)
                (pshBaseCwF.castTy (ℓ := ℓ₁)
                  (pshBaseCwF.subTy_comp (pshWk (pshExt Γ C) (pshBaseCwF.wkTy C B))
                    (pshWk Γ C) B)
                  (pshVar0 (pshExt Γ C) (pshBaseCwF.wkTy C B))))
              (pshWk Γ B) C
            exact (congrArg (fun τ ↦ pshBaseCwF.subTy τ C)
              (pshBaseCwF.extSub_wk _ _).symm).trans h1.symm)
          (pshBaseCwF.castTy (ℓ := ℓ₂)
            (pshBaseCwF.subTy_comp (pshWk (pshExt Γ C) (pshBaseCwF.wkTy C B)) (pshWk Γ C) C)
            (pshSubTm (pshWk (pshExt Γ C) (pshBaseCwF.wkTy C B)) (pshVar0 Γ C)))) := by
  refine (pshBaseCwF.extSub_eta (pshBaseCwF.swapSub B C)).symm.trans ?_
  have hc : ∀ {ℓ : Bool} {Θ : PshCtx.{0, 0, 1} CubeOmega} {X Y : PshTwoTy ℓ Θ}
      (h : X = Y) (x : PshTwoTm Θ X), HEq (h ▸ x : PshTwoTm Θ Y) x := by
    rintro _ _ _ _ rfl _; rfl
  refine pshBaseCwF.extSub_congr ?_ ?_
  · refine (pshBaseCwF.extSub_eta _).symm.trans ?_
    refine pshBaseCwF.extSub_congr
      ((pshBaseCwF.compSub_assoc _ _ _).trans (pshBaseCwF.swapSub_wk_wk B C)) ?_
    refine (hc _ _).trans ?_
    have h1 : HEq (pshBaseCwF.subTm (pshBaseCwF.swapSub B C ≫
          pshWk (pshExt Γ B) (pshBaseCwF.wkTy B C)) (pshVar0 Γ B))
        (pshBaseCwF.subTm (pshBaseCwF.swapSub B C)
          (pshBaseCwF.wkTm (pshBaseCwF.wkTy B C) (pshVar0 Γ B))) :=
      (pshBaseCwF.subTm_comp _ _ _).symm
    refine h1.trans ?_
    have h2 := pshBaseCwF.subTm_congr_heq (by cases ℓ₁ <;> rfl)
      (rfl : pshBaseCwF.swapSub B C = _)
      (pshBaseCwF.var1_heq_wkTm_var0 Γ B (pshBaseCwF.wkTy B C)).symm
    exact h2.trans ((pshBaseCwF.subTm_swapSub_var1 B C).trans (pshBaseCwF.castTy_heq _ _).symm)
  · exact (hc _ _).trans ((pshBaseCwF.subTm_swapSub_var0 B C).trans
      ((pshBaseCwF.var1_heq_wkTm_var0 Γ C (pshBaseCwF.wkTy C B)).trans
        ((pshBaseCwF.castTy_heq _ _).symm.trans (pshBaseCwF.castTy_heq _ _).symm)))

/-- Recursively pull back a `DelTele` along `σ : Θ ⟶ Γ`. -/
noncomputable def subDelRec {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    {s : SemDelSubst Γ Δ π} (σ : Θ ⟶ Γ) : DelTele Γ Δ π s → SubDelData σ π s
  | .empty _ =>
    { ctx := Θ
      proj := 𝟙 Θ
      sem := emptyDelSubst Θ
      tele := .empty Θ
      lift := σ
      comm := by rw [Category.comp_id, Category.id_comp]
      morph_comm := (nextPsh.naturality σ).symm }
  | .ext (ℓ := ℓ) ξ B t =>
    let d := subDelRec σ ξ
    let B' := pshSubTy d.lift B
    let hty : pshSubTy σ (laterTwoTy _ B) = laterTwoTy d.sem B' :=
      laterTwoTy_sub_of_morph σ d.lift _ d.sem d.morph_comm B
    let t' : PshTwoTm Θ (laterTwoTy d.sem B') := pshBaseCwF.castTy hty (pshSubTm σ t)
    { ctx := pshExt d.ctx B'
      proj := pshWk d.ctx B' ≫ d.proj
      sem := extDelTwo d.sem B' t'
      tele := .ext d.tele B' t'
      lift := pshBaseCwF.liftSub d.lift B
      comm := by
        rw [Category.assoc, ← d.comm, ← Category.assoc]
        exact congrArg (· ≫ _) (pshBaseCwF.liftSub_wk d.lift B)
      morph_comm := by
        rw [pshLiftSub_eq d.lift B]
        refine NatTrans.ext <| funext fun X ↦ ?_
        cases X with | op p =>
        cases p with | mk I n =>
        cases n with
        | zero => exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
        | succ m =>
          refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ρ ↦ ?_
          have hfst := congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
            (congrArg (fun τ : Θ ⟶ laterPsh.obj _ ↦ τ.app (op (I, m + 1))) d.morph_comm))) ρ
          cases ℓ with
          | false =>
            refine Sigma.ext hfst ?_
            have hc1 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Θ} (hT : T₁ = T₂) (x : PshTm Θ T₁),
                HEq ((cast (congrArg (PshTm Θ) hT) x).eval (elMk (op (I, m + 1)) ρ))
                  (x.eval (elMk (op (I, m + 1)) ρ)) := by rintro _ _ rfl _; rfl
            have hc2 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
                HEq ((cast (congrArg (PshTm Γ) hT) x).eval
                  (elMk (op (I, m + 1)) (σ.app (op (I, m + 1)) ρ)))
                  (x.eval (elMk (op (I, m + 1)) (σ.app (op (I, m + 1)) ρ))) := by
              rintro _ _ rfl _; rfl
            have hc3 : ∀ {u₁ u₂ : PshTwoTy false Θ} (hu : u₁ = u₂) (x : PshTwoTm Θ u₁),
                HEq ((pshBaseCwF.castTy (ℓ := false) hu x).eval (elMk (op (I, m + 1)) ρ))
                  (x.eval (elMk (op (I, m + 1)) ρ)) := by rintro _ _ rfl _; rfl
            exact (hc1 (elFib_laterCode.{0} d.sem B'.down) t').trans
              ((hc3 hty (pshSubTm σ t)).trans (hc2 (elFib_laterCode.{0} _ B.down) t).symm)
          | true =>
            refine Sigma.ext hfst ?_
            have hc1 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Θ} (hT : T₁ = T₂) (x : PshTm Θ T₁),
                HEq ((cast (congrArg (PshTm Θ) hT) x).eval (elMk (op (I, m + 1)) ρ))
                  (x.eval (elMk (op (I, m + 1)) ρ)) := by rintro _ _ rfl _; rfl
            have hc2 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
                HEq ((cast (congrArg (PshTm Γ) hT) x).eval
                  (elMk (op (I, m + 1)) (σ.app (op (I, m + 1)) ρ)))
                  (x.eval (elMk (op (I, m + 1)) (σ.app (op (I, m + 1)) ρ))) := by
              rintro _ _ rfl _; rfl
            have hc3 : ∀ {u₁ u₂ : PshTwoTy true Θ} (hu : u₁ = u₂) (x : PshTwoTm Θ u₁),
                HEq ((pshBaseCwF.castTy (ℓ := true) hu x).eval (elMk (op (I, m + 1)) ρ))
                  (x.eval (elMk (op (I, m + 1)) ρ)) := by rintro _ _ rfl _; rfl
            exact (hc1 (elFib_laterCode.{1} d.sem B') t').trans
              ((hc3 hty (pshSubTm σ t)).trans (hc2 (elFib_laterCode.{1} _ B) t).symm) }

/-- Pullback components for `PshDelSub`. -/
noncomputable def pshSubDelCtx {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) : PshCtx.{0, 0, 1} CubeOmega :=
  (subDelRec σ ξ.tele).ctx

/-- Projection from the pulled-back delayed context to `Θ`. -/
noncomputable def pshSubDelProj {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) : pshSubDelCtx σ ξ ⟶ Θ :=
  (subDelRec σ ξ.tele).proj

/-- Pulled-back finite delayed substitution along `σ : Θ ⟶ Γ`. -/
noncomputable def pshSubDel {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) :
    PshDelSub Θ (pshSubDelCtx σ ξ) (pshSubDelProj σ ξ) :=
  ⟨(subDelRec σ ξ.tele).sem, (subDelRec σ ξ.tele).tele⟩

/-- Lifted context morphism `pshSubDelCtx σ ξ ⟶ Δ` over `σ`. -/
noncomputable def pshLiftDel {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) : pshSubDelCtx σ ξ ⟶ Δ :=
  (subDelRec σ ξ.tele).lift

theorem pshLiftDel_comm {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) :
    pshLiftDel σ ξ ≫ π = pshSubDelProj σ ξ ≫ σ :=
  (subDelRec σ ξ.tele).comm

theorem pshSubTy_later {ℓ : Bool} {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) (A : PshTwoTy ℓ Δ) :
    pshSubTy σ (laterTwoTy ξ.sem A) =
      laterTwoTy (pshSubDel σ ξ).sem (pshSubTy (pshLiftDel σ ξ) A) :=
  laterTwoTy_sub_of_morph σ (pshLiftDel σ ξ) ξ.sem (pshSubDel σ ξ).sem
    (subDelRec σ ξ.tele).morph_comm A

theorem pshSubDel_empty_ctx {Θ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Θ ⟶ Γ) :
    pshSubDelCtx σ (pshEmptyDel Γ) = Θ := by rfl

theorem pshSubDel_empty_proj {Θ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Θ ⟶ Γ) :
    HEq (pshSubDelProj σ (pshEmptyDel Γ)) (𝟙 Θ) := by exact HEq.rfl

theorem pshSubDel_empty {Θ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Θ ⟶ Γ) :
    HEq (pshSubDel σ (pshEmptyDel Γ)) (pshEmptyDel Θ) := by exact HEq.rfl

theorem pshLiftDel_empty {Θ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Θ ⟶ Γ) :
    HEq (pshLiftDel σ (pshEmptyDel Γ)) σ := by exact HEq.rfl

theorem pshSubDel_ext_ctx {ℓ : Bool} {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ Δ) (t : PshTwoTm Γ (laterTwoTy ξ.sem B)) :
    pshSubDelCtx σ (pshExtDel ξ B t) = pshExt (pshSubDelCtx σ ξ) (pshSubTy (pshLiftDel σ ξ) B) := by
  rfl

theorem pshSubDel_ext_proj {ℓ : Bool} {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ Δ) (t : PshTwoTm Γ (laterTwoTy ξ.sem B)) :
    HEq (pshSubDelProj σ (pshExtDel ξ B t))
      (pshWk (pshSubDelCtx σ ξ) (pshSubTy (pshLiftDel σ ξ) B) ≫ pshSubDelProj σ ξ) := by
  exact HEq.rfl

theorem pshSubDel_ext {ℓ : Bool} {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ Δ) (t : PshTwoTm Γ (laterTwoTy ξ.sem B)) :
    HEq (pshSubDel σ (pshExtDel ξ B t))
      (pshExtDel (pshSubDel σ ξ) (pshSubTy (pshLiftDel σ ξ) B)
        (pshBaseCwF.castTy (pshSubTy_later σ ξ B) (pshSubTm σ t))) := by
  exact HEq.rfl

theorem pshLiftDel_ext {ℓ : Bool} {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ Δ) (t : PshTwoTm Γ (laterTwoTy ξ.sem B)) :
    HEq (pshLiftDel σ (pshExtDel ξ B t)) (pshBaseCwF.liftSub (pshLiftDel σ ξ) B) := by
  exact HEq.rfl

theorem pshSubTm_next {ℓ : Bool} {Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) {A : PshTwoTy ℓ Δ} (t : PshTwoTm Δ A) :
    HEq (pshSubTm σ (nextTwoTm ξ.sem t))
      (nextTwoTm (pshSubDel σ ξ).sem (pshSubTm (pshLiftDel σ ξ) t)) := by
  have hty := pshSubTy_later σ ξ A
  have hm := (subDelRec σ ξ.tele).morph_comm
  cases ℓ with
  | false =>
    have hstep : ∀ {u₁ u₂ : PshTwoTy false Θ} (hu : u₁ = u₂)
        (s₁ : PshTwoTm Θ u₁) (s₂ : PshTwoTm Θ u₂),
        (∀ e, HEq (s₁.eval e) (s₂.eval e)) → HEq s₁ s₂ := by
      rintro _ _ rfl s₁ s₂ h
      exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
    refine hstep hty _ _ fun e ↦ ?_
    have hc1 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
        HEq ((cast (congrArg (PshTm Γ) hT) x).eval (σ.mapElements.obj e))
          (x.eval (σ.mapElements.obj e)) := by rintro _ _ rfl _; rfl
    have hc2 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Θ} (hT : T₁ = T₂) (x : PshTm Θ T₁),
        HEq ((cast (congrArg (PshTm Θ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
    refine (hc1 (elFib_laterCode.{0} ξ.sem A.down).symm _).trans ?_
    refine (?_ : HEq _ _).trans (hc2 (elFib_laterCode.{0} (pshSubDel σ ξ).sem _).symm _).symm
    cases e with | @mk X ρ =>
    cases X with | op p =>
    cases p with | mk I n =>
    cases n with
    | zero => rfl
    | succ m =>
      have hpt := congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
        (congrArg (fun τ : Θ ⟶ laterPsh.obj Δ ↦ τ.app (op (I, m + 1))) hm))) ρ
      have ht_c : ∀ (x y : Δ.obj (op (I, m))) (hxy : x = y),
          HEq (t.eval (elMk (op (I, m)) x)) (t.eval (elMk (op (I, m)) y)) := by
        rintro _ _ rfl; rfl
      exact ht_c _ _ hpt.symm
  | true =>
    have hstep : ∀ {u₁ u₂ : PshTwoTy true Θ} (hu : u₁ = u₂)
        (s₁ : PshTwoTm Θ u₁) (s₂ : PshTwoTm Θ u₂),
        (∀ e, HEq (s₁.eval e) (s₂.eval e)) → HEq s₁ s₂ := by
      rintro _ _ rfl s₁ s₂ h
      exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
    refine hstep hty _ _ fun e ↦ ?_
    have hc1 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
        HEq ((cast (congrArg (PshTm Γ) hT) x).eval (σ.mapElements.obj e))
          (x.eval (σ.mapElements.obj e)) := by rintro _ _ rfl _; rfl
    have hc2 : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Θ} (hT : T₁ = T₂) (x : PshTm Θ T₁),
        HEq ((cast (congrArg (PshTm Θ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
    refine (hc1 (elFib_laterCode.{1} ξ.sem A).symm _).trans ?_
    refine (?_ : HEq _ _).trans (hc2 (elFib_laterCode.{1} (pshSubDel σ ξ).sem _).symm _).symm
    cases e with | @mk X ρ =>
    cases X with | op p =>
    cases p with | mk I n =>
    cases n with
    | zero => rfl
    | succ m =>
      have hpt := congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
        (congrArg (fun τ : Θ ⟶ laterPsh.obj Δ ↦ τ.app (op (I, m + 1))) hm))) ρ
      have ht_c : ∀ (x y : Δ.obj (op (I, m))) (hxy : x = y),
          HEq (t.eval (elMk (op (I, m)) x)) (t.eval (elMk (op (I, m)) y)) := by
        rintro _ _ rfl; rfl
      exact ht_c _ _ hpt.symm

/-! ### Identity and Composition Functoriality for `subDelRec` -/

private theorem subDelRec_id_aux {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    {s : SemDelSubst Γ Δ π} (ξ : DelTele Γ Δ π s) :
    (subDelRec (𝟙 Γ) ξ).ctx = Δ ∧
      HEq (subDelRec (𝟙 Γ) ξ).proj π ∧
      HEq (subDelRec (𝟙 Γ) ξ).sem s ∧
      HEq (subDelRec (𝟙 Γ) ξ).tele ξ ∧
      HEq (subDelRec (𝟙 Γ) ξ).lift (𝟙 Δ) := by
  induction ξ with
  | empty Γ => exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | @ext ℓ Γ₀ Δ₀ π s ξ B t ih =>
    rcases ih with ⟨hctx, hproj, hsem, htele, hlift⟩
    have hstep : ∀ (C : PshCtx.{0, 0, 1} CubeOmega) (hC : C = Δ₀)
        (p : C ⟶ Γ₀) (hp : HEq p π)
        (s' : SemDelSubst Γ₀ C p) (hs' : HEq s' s)
        (ξ' : DelTele Γ₀ C p s') (hξ' : HEq ξ' ξ)
        (l : C ⟶ Δ₀) (hl : HEq l (𝟙 Δ₀))
        (hm : s'.morph ≫ laterPsh.map l = 𝟙 Γ₀ ≫ s.morph),
        pshExt C (pshSubTy l B) = pshExt Δ₀ B ∧
          HEq (pshWk C (pshSubTy l B) ≫ p) (pshWk Δ₀ B ≫ π) ∧
          HEq (extDelTwo s' (pshSubTy l B)
              (pshBaseCwF.castTy (laterTwoTy_sub_of_morph (𝟙 Γ₀) l s s' hm B) (pshSubTm (𝟙 Γ₀) t)))
            (extDelTwo s B t) ∧
          HEq (DelTele.ext ξ' (pshSubTy l B)
              (pshBaseCwF.castTy (laterTwoTy_sub_of_morph (𝟙 Γ₀) l s s' hm B) (pshSubTm (𝟙 Γ₀) t)))
            (DelTele.ext ξ B t) ∧
          HEq (pshBaseCwF.liftSub l B) (𝟙 (pshExt Δ₀ B)) := by
      rintro C rfl p rfl s' rfl ξ' rfl l rfl hm
      have hB : pshSubTy (𝟙 C) B = B := pshBaseCwF.subTy_id B
      have ht : HEq (pshBaseCwF.castTy (laterTwoTy_sub_of_morph (𝟙 Γ₀) (𝟙 C) s' s' hm B)
          (pshSubTm (𝟙 Γ₀) t)) t :=
        (pshBaseCwF.castTy_heq _ _).trans (pshBaseCwF.subTm_id t)
      have hlift_id : HEq (pshBaseCwF.liftSub (𝟙 C) B) (𝟙 (pshExt C B)) := by
        rw [pshLiftSub_eq]
        have hstepL : ∀ (B₁ : PshTwoTy ℓ C) (h1 : B₁ = B)
            (v : PshTwoTm (pshExt C B₁) (pshSubTy (pshWk C B₁ ≫ 𝟙 C) B))
            (hv : HEq v (pshVar0 C B₁)),
            HEq (pshExtSub (pshWk C B₁ ≫ 𝟙 C) v) (𝟙 (pshExt C B)) := by
          rintro B₁ rfl v hv
          refine heq_of_eq (Eq.trans ?_ (pshBaseCwF.extSub_eta (𝟙 (pshExt C B₁))))
          apply pshBaseCwF.extSub_congr
          · exact (Category.comp_id (pshWk C B₁)).trans (Category.id_comp (pshWk C B₁)).symm
          · exact hv.trans ((pshBaseCwF.subTm_id _).symm.trans (by
              have hc : ∀ {X Y : PshTwoTy ℓ (pshExt C B₁)} (h : X = Y) (x : PshTwoTm _ X),
                  HEq (h ▸ x : PshTwoTm _ Y) x := by rintro _ _ rfl _; rfl
              exact (hc _ _).symm))
        exact hstepL (pshSubTy (𝟙 C) B) hB _ (pshBaseCwF.castTy_heq _ _)
      have hstepB : ∀ (B₁ : PshTwoTy ℓ C) (h1 : B₁ = B)
          (t₁ : PshTwoTm Γ₀ (laterTwoTy s' B₁)) (ht₁ : HEq t₁ t),
          pshExt C B₁ = pshExt C B ∧
            HEq (pshWk C B₁ ≫ p) (pshWk C B ≫ p) ∧
            HEq (extDelTwo s' B₁ t₁) (extDelTwo s' B t) ∧
            HEq (DelTele.ext ξ' B₁ t₁) (DelTele.ext ξ' B t) := by
        rintro _ rfl _ rfl; exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
      rcases hstepB (pshSubTy (𝟙 C) B) hB _ ht with ⟨hctx', hproj', hsem', htele'⟩
      exact ⟨hctx', hproj', hsem', htele', hlift_id⟩
    exact hstep (subDelRec (𝟙 Γ₀) ξ).ctx hctx (subDelRec (𝟙 Γ₀) ξ).proj hproj
      (subDelRec (𝟙 Γ₀) ξ).sem hsem (subDelRec (𝟙 Γ₀) ξ).tele htele
      (subDelRec (𝟙 Γ₀) ξ).lift hlift (subDelRec (𝟙 Γ₀) ξ).morph_comm

theorem pshSubDelCtx_id {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ} (ξ : PshDelSub Γ Δ π) :
    pshSubDelCtx (𝟙 Γ) ξ = Δ :=
  (subDelRec_id_aux ξ.tele).1

theorem pshSubDelProj_id {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ} (ξ : PshDelSub Γ Δ π) :
    HEq (pshSubDelProj (𝟙 Γ) ξ) π :=
  (subDelRec_id_aux ξ.tele).2.1

theorem pshSubDel_id {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ} (ξ : PshDelSub Γ Δ π) :
    HEq (pshSubDel (𝟙 Γ) ξ) ξ := by
  obtain ⟨hctx, hproj, hsem, htele, _⟩ := subDelRec_id_aux ξ.tele
  have hstep : ∀ (C : PshCtx.{0, 0, 1} CubeOmega) (hC : C = Δ)
      (p : C ⟶ Γ) (hp : HEq p π) (s' : SemDelSubst Γ C p) (hs' : HEq s' ξ.sem)
      (t' : DelTele Γ C p s') (ht' : HEq t' ξ.tele),
      HEq (⟨s', t'⟩ : PshDelSub Γ C p) ξ := by
    rintro _ rfl _ rfl _ rfl _ rfl; cases ξ; rfl
  exact hstep _ hctx _ hproj _ hsem _ htele

theorem pshLiftDel_id {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ} (ξ : PshDelSub Γ Δ π) :
    HEq (pshLiftDel (𝟙 Γ) ξ) (𝟙 Δ) :=
  (subDelRec_id_aux ξ.tele).2.2.2.2

private theorem subDelRec_comp_aux {Ξ Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    {s : SemDelSubst Γ Δ π} (τ : Ξ ⟶ Θ) (σ : Θ ⟶ Γ) (ξ : DelTele Γ Δ π s) :
    (subDelRec τ (subDelRec σ ξ).tele).ctx = (subDelRec (τ ≫ σ) ξ).ctx ∧
      HEq (subDelRec τ (subDelRec σ ξ).tele).proj (subDelRec (τ ≫ σ) ξ).proj ∧
      HEq (subDelRec τ (subDelRec σ ξ).tele).sem (subDelRec (τ ≫ σ) ξ).sem ∧
      HEq (subDelRec τ (subDelRec σ ξ).tele).tele (subDelRec (τ ≫ σ) ξ).tele ∧
      HEq ((subDelRec τ (subDelRec σ ξ).tele).lift ≫ (subDelRec σ ξ).lift)
        (subDelRec (τ ≫ σ) ξ).lift := by
  induction ξ with
  | empty Γ => exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | @ext ℓ Γ Δ π s ξ B t ih =>
    rcases ih σ with ⟨hctx, hproj, hsem, htele, hlift⟩
    let dσ := subDelRec σ ξ
    let dτ := subDelRec τ dσ.tele
    let dτσ := subDelRec (τ ≫ σ) ξ
    have hstep : ∀ (C₁ C₂ : PshCtx.{0, 0, 1} CubeOmega) (hC : C₁ = C₂)
        (p₁ : C₁ ⟶ Ξ) (p₂ : C₂ ⟶ Ξ) (hp : HEq p₁ p₂)
        (s₁ : SemDelSubst Ξ C₁ p₁) (s₂ : SemDelSubst Ξ C₂ p₂) (hs : HEq s₁ s₂)
        (ξ₁ : DelTele Ξ C₁ p₁ s₁) (ξ₂ : DelTele Ξ C₂ p₂ s₂) (hξ : HEq ξ₁ ξ₂)
        (l₁ : C₁ ⟶ dσ.ctx) (l₂ : C₂ ⟶ Δ) (hl : HEq (l₁ ≫ dσ.lift) l₂)
        (hm₁ : s₁.morph ≫ laterPsh.map l₁ = τ ≫ dσ.sem.morph)
        (hm₂ : s₂.morph ≫ laterPsh.map l₂ = (τ ≫ σ) ≫ s.morph),
        pshExt C₁ (pshSubTy l₁ (pshSubTy dσ.lift B)) = pshExt C₂ (pshSubTy l₂ B) ∧
          HEq (pshWk C₁ (pshSubTy l₁ (pshSubTy dσ.lift B)) ≫ p₁)
            (pshWk C₂ (pshSubTy l₂ B) ≫ p₂) ∧
          HEq (extDelTwo s₁ (pshSubTy l₁ (pshSubTy dσ.lift B))
              (pshBaseCwF.castTy (laterTwoTy_sub_of_morph τ l₁ dσ.sem s₁ hm₁ (pshSubTy dσ.lift B))
                (pshSubTm τ (pshBaseCwF.castTy
                  (laterTwoTy_sub_of_morph σ dσ.lift s dσ.sem dσ.morph_comm B) (pshSubTm σ t)))))
            (extDelTwo s₂ (pshSubTy l₂ B)
              (pshBaseCwF.castTy (laterTwoTy_sub_of_morph (τ ≫ σ) l₂ s s₂ hm₂ B)
                (pshSubTm (τ ≫ σ) t))) ∧
          HEq (DelTele.ext ξ₁ (pshSubTy l₁ (pshSubTy dσ.lift B))
              (pshBaseCwF.castTy (laterTwoTy_sub_of_morph τ l₁ dσ.sem s₁ hm₁ (pshSubTy dσ.lift B))
                (pshSubTm τ (pshBaseCwF.castTy
                  (laterTwoTy_sub_of_morph σ dσ.lift s dσ.sem dσ.morph_comm B) (pshSubTm σ t)))))
            (DelTele.ext ξ₂ (pshSubTy l₂ B)
              (pshBaseCwF.castTy (laterTwoTy_sub_of_morph (τ ≫ σ) l₂ s s₂ hm₂ B)
                (pshSubTm (τ ≫ σ) t))) ∧
          HEq (pshBaseCwF.liftSub l₁ (pshSubTy dσ.lift B) ≫ pshBaseCwF.liftSub dσ.lift B)
            (pshBaseCwF.liftSub l₂ B) := by
      rintro C₁ _ rfl p₁ _ rfl s₁ _ rfl ξ₁ _ rfl l₁ l₂ hl hm₁ hm₂
      have hl' : l₁ ≫ dσ.lift = l₂ := eq_of_heq hl
      subst hl'
      have hB : pshSubTy l₁ (pshSubTy dσ.lift B) = pshSubTy (l₁ ≫ dσ.lift) B :=
        pshBaseCwF.subTy_comp l₁ dσ.lift B
      have ht : HEq (pshBaseCwF.castTy
            (laterTwoTy_sub_of_morph τ l₁ dσ.sem s₁ hm₁ (pshSubTy dσ.lift B))
            (pshSubTm τ (pshBaseCwF.castTy
              (laterTwoTy_sub_of_morph σ dσ.lift s dσ.sem dσ.morph_comm B) (pshSubTm σ t))))
          (pshBaseCwF.castTy (laterTwoTy_sub_of_morph (τ ≫ σ) (l₁ ≫ dσ.lift) s s₁ hm₂ B)
            (pshSubTm (τ ≫ σ) t)) :=
        (pshBaseCwF.castTy_heq _ _).trans ((pshBaseCwF.subTm_castTy τ _ _).trans
          ((pshBaseCwF.subTm_comp τ σ t).trans (pshBaseCwF.castTy_heq _ _).symm))
      have hlift_c := pshBaseCwF.liftSub_comp_heq l₁ dσ.lift B
      have hstepB : ∀ (B₁ B₂ : PshTwoTy ℓ C₁) (h1 : B₁ = B₂)
          (t₁ : PshTwoTm Ξ (laterTwoTy s₁ B₁)) (t₂ : PshTwoTm Ξ (laterTwoTy s₁ B₂))
          (ht₁ : HEq t₁ t₂),
          pshExt C₁ B₁ = pshExt C₁ B₂ ∧
            HEq (pshWk C₁ B₁ ≫ p₁) (pshWk C₁ B₂ ≫ p₁) ∧
            HEq (extDelTwo s₁ B₁ t₁) (extDelTwo s₁ B₂ t₂) ∧
            HEq (DelTele.ext ξ₁ B₁ t₁) (DelTele.ext ξ₁ B₂ t₂) := by
        rintro _ _ rfl _ _ rfl; exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
      rcases hstepB _ _ hB _ _ ht with ⟨hctx', hproj', hsem', htele'⟩
      exact ⟨hctx', hproj', hsem', htele', hlift_c⟩
    exact hstep dτ.ctx dτσ.ctx hctx dτ.proj dτσ.proj hproj dτ.sem dτσ.sem hsem
      dτ.tele dτσ.tele htele dτ.lift dτσ.lift hlift dτ.morph_comm dτσ.morph_comm

theorem pshSubDelCtx_comp {Ξ Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (τ : Ξ ⟶ Θ) (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) :
    pshSubDelCtx τ (pshSubDel σ ξ) = pshSubDelCtx (τ ≫ σ) ξ :=
  (subDelRec_comp_aux τ σ ξ.tele).1

theorem pshSubDelProj_comp {Ξ Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (τ : Ξ ⟶ Θ) (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) :
    HEq (pshSubDelProj τ (pshSubDel σ ξ)) (pshSubDelProj (τ ≫ σ) ξ) :=
  (subDelRec_comp_aux τ σ ξ.tele).2.1

theorem pshSubDel_comp {Ξ Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (τ : Ξ ⟶ Θ) (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) :
    HEq (pshSubDel τ (pshSubDel σ ξ)) (pshSubDel (τ ≫ σ) ξ) := by
  obtain ⟨hctx, hproj, hsem, htele, _⟩ := subDelRec_comp_aux τ σ ξ.tele
  have hstep : ∀ (C₁ C₂ : PshCtx.{0, 0, 1} CubeOmega) (hC : C₁ = C₂)
      (p₁ : C₁ ⟶ Ξ) (p₂ : C₂ ⟶ Ξ) (hp : HEq p₁ p₂)
      (s₁ : SemDelSubst Ξ C₁ p₁) (s₂ : SemDelSubst Ξ C₂ p₂) (hs : HEq s₁ s₂)
      (t₁ : DelTele Ξ C₁ p₁ s₁) (t₂ : DelTele Ξ C₂ p₂ s₂) (ht : HEq t₁ t₂),
      HEq (⟨s₁, t₁⟩ : PshDelSub Ξ C₁ p₁) (⟨s₂, t₂⟩ : PshDelSub Ξ C₂ p₂) := by
    rintro _ _ rfl _ _ rfl _ _ rfl _ _ rfl; rfl
  exact hstep _ _ hctx _ _ hproj _ _ hsem _ _ htele

theorem pshLiftDel_comp {Ξ Θ Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (τ : Ξ ⟶ Θ) (σ : Θ ⟶ Γ) (ξ : PshDelSub Γ Δ π) :
    HEq (pshLiftDel τ (pshSubDel σ ξ) ≫ pshLiftDel σ ξ) (pshLiftDel (τ ≫ σ) ξ) :=
  (subDelRec_comp_aux τ σ ξ.tele).2.2.2.2

/-! ### Figures 4–5: Weakening, Exchange, `β`, and `η` for `laterTwoTy` and `nextTwoTm` -/

theorem pshLater_weaken {ℓ₁ ℓ₂ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ₁ Δ) (t : PshTwoTm Γ (laterTwoTy ξ.sem B))
    (A : PshTwoTy ℓ₂ Δ) :
    laterTwoTy (pshExtDel ξ B t).sem (pshBaseCwF.wkTy B A) = laterTwoTy ξ.sem A := by
  cases ℓ₁ <;> cases ℓ₂
  all_goals
    change laterTwoTy (pshExtDel ξ B t).sem (pshSubTy (pshWk Δ B) A) = laterTwoTy ξ.sem A
    try rw [pshSubTy_false]
    try rw [pshSubTy_true]
    dsimp only [laterTwoTy, pshExtDel]
    try apply ULift.ext
    exact laterCode_congr _ _ _ _ fun _ _ _ ↦ rfl

theorem pshLater_beta {ℓ₁ ℓ₂ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ₁ Δ) (t : PshTwoTm Δ B) (A : PshTwoTy ℓ₂ (pshExt Δ B)) :
    laterTwoTy (pshExtDel ξ B (nextTwoTm ξ.sem t)).sem A =
      laterTwoTy ξ.sem (pshSubTy (pshBaseCwF.sub0Sub t) A) := by
  rw [pshSub0Sub_eq t]
  have hc : ∀ {α β : Type 1} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    rintro _ _ rfl _; rfl
  cases ℓ₁ <;> cases ℓ₂
  all_goals
    dsimp only [laterTwoTy, pshExtDel, extDelTwo, nextTwoTm, nextCode]
    try apply ULift.ext
    refine laterCode_congr _ _ _ _ fun I m ρ ↦ ?_
    dsimp only [extDelSubstLev, extDelSubstMorphLev]
    rw [hc]
    rfl

private theorem pshSwap_pointwise {ℓ₁ ℓ₂ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ₁ Δ) (C : PshTwoTy ℓ₂ Δ)
    (t : PshTwoTm Γ (laterTwoTy ξ.sem B)) (u : PshTwoTm Γ (laterTwoTy ξ.sem C))
    (I : Cube) (m : ℕ) (ρ : Γ.obj (op (I, m + 1))) :
    ((pshExtDel (pshExtDel ξ B t) (pshBaseCwF.wkTy B C)
        (pshBaseCwF.castTy (pshLater_weaken ξ B t C).symm u)).sem.morph.app (op (I, m + 1)) ρ) =
      (pshBaseCwF.swapSub B C).app (op (I, m))
        ((pshExtDel (pshExtDel ξ C u) (pshBaseCwF.wkTy C B)
          (pshBaseCwF.castTy (pshLater_weaken ξ C u B).symm t)).sem.morph.app
            (op (I, m + 1)) ρ) := by
  have hwk : pshBaseCwF.swapSub B C ≫ pshWk (pshExt Δ B) (pshBaseCwF.wkTy B C) ≫ pshWk Δ B =
      pshWk (pshExt Δ C) (pshBaseCwF.wkTy C B) ≫ pshWk Δ C :=
    (pshBaseCwF.compSub_assoc _ _ _).symm.trans (pshBaseCwF.swapSub_wk_wk B C)
  have hv1 := pshBaseCwF.subTm_swapSub_var1 B C
  have hT1 : pshBaseCwF.subTy (pshBaseCwF.swapSub B C)
        (pshBaseCwF.subTy (pshBaseCwF.compSub (pshBaseCwF.wk (pshExt Δ B) (pshBaseCwF.wkTy B C))
          (pshBaseCwF.wk Δ B)) B) =
      pshBaseCwF.subTy (pshBaseCwF.wk (pshExt Δ C) (pshBaseCwF.wkTy C B)) (pshBaseCwF.wkTy C B) :=
    (pshBaseCwF.subTy_comp _ _ B).trans
      ((congrArg (fun τ ↦ pshBaseCwF.subTy τ B) hwk).trans
        (pshBaseCwF.subTy_comp _ _ B).symm)
  have hvar1 := pshBaseCwF.var1_heq_wkTm_var0 Δ B (pshBaseCwF.wkTy B C)
  have hTvar1 : pshBaseCwF.subTy (pshBaseCwF.compSub
        (pshBaseCwF.wk (pshExt Δ B) (pshBaseCwF.wkTy B C)) (pshBaseCwF.wk Δ B)) B =
      pshBaseCwF.subTy (pshBaseCwF.wk (pshExt Δ B) (pshBaseCwF.wkTy B C))
        (pshBaseCwF.subTy (pshBaseCwF.wk Δ B) B) :=
    (pshBaseCwF.subTy_comp _ _ B).symm
  have hv0 := (pshBaseCwF.subTm_swapSub_var0 B C).trans
    (pshBaseCwF.var1_heq_wkTm_var0 Δ C (pshBaseCwF.wkTy C B))
  have hT0 : pshBaseCwF.subTy (pshBaseCwF.swapSub B C)
        (pshBaseCwF.subTy (pshBaseCwF.wk (pshExt Δ B) (pshBaseCwF.wkTy B C))
          (pshBaseCwF.wkTy B C)) =
      pshBaseCwF.subTy (pshBaseCwF.wk (pshExt Δ C) (pshBaseCwF.wkTy C B))
        (pshBaseCwF.subTy (pshBaseCwF.wk Δ C) C) :=
    (pshBaseCwF.subTy_comp _ _ _).trans ((pshBaseCwF.subTy_comp _ _ C).trans
      ((congrArg (fun τ ↦ pshBaseCwF.subTy τ C) (pshBaseCwF.swapSub_wk_wk B C)).trans
        (pshBaseCwF.subTy_comp _ _ C).symm))
  have ht_cast := pshBaseCwF.castTy_heq (pshLater_weaken ξ C u B).symm t
  have hwB := (pshLater_weaken ξ C u B).symm
  have hu_cast := pshBaseCwF.castTy_heq (pshLater_weaken ξ B t C).symm u
  have hwC := (pshLater_weaken ξ B t C).symm
  let B' := pshBaseCwF.wkTy C B
  let C' := pshBaseCwF.wkTy B C
  let ξB := pshExtDel ξ B t
  let ξC := pshExtDel ξ C u
  let t' := pshBaseCwF.castTy hwB t
  let u' := pshBaseCwF.castTy hwC u
  let eG : Γ.Elements := elMk (op (I, m + 1)) ρ
  let x := (pshExtDel ξC B' t').sem.morph.app (op (I, m + 1)) ρ
  let e' : (pshExt (pshExt Δ C) B').Elements := elMk (op (I, m)) x
  let eSw : (pshExt (pshExt Δ B) C').Elements :=
    elMk (op (I, m)) ((pshBaseCwF.swapSub B C).app (op (I, m)) x)
  have hwk_pt : ((pshBaseCwF.swapSub B C ≫ pshWk (pshExt Δ B) C' ≫ pshWk Δ B).app (op (I, m))) x =
      ((pshWk (pshExt Δ C) B' ≫ pshWk Δ C).app (op (I, m))) x :=
    congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (congrArg (fun τ : _ ⟶ Δ ↦ τ.app (op (I, m))) hwk))) x
  have heq_eval_f : ∀ {Θ : PshCtx.{0, 0, 1} CubeOmega} {T₁ T₂ : PshTwoTy false Θ}
      (hT : T₁ = T₂) (s₁ : PshTwoTm Θ T₁) (s₂ : PshTwoTm Θ T₂) (hs : HEq s₁ s₂)
      (e : Θ.Elements), HEq (s₁.eval e) (s₂.eval e) := by
    rintro _ _ _ rfl _ _ rfl _; rfl
  have heq_eval_t : ∀ {Θ : PshCtx.{0, 0, 1} CubeOmega} {T₁ T₂ : PshTwoTy true Θ}
      (hT : T₁ = T₂) (s₁ : PshTwoTm Θ T₁) (s₂ : PshTwoTm Θ T₂) (hs : HEq s₁ s₂)
      (e : Θ.Elements), HEq (s₁.eval e) (s₂.eval e) := by
    rintro _ _ _ rfl _ _ rfl _; rfl
  have hcast_tm_f : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Γ} (h : T₁ = T₂) (s : PshTm Γ T₁)
      (e : Γ.Elements), HEq ((cast (congrArg (PshTm Γ) h) s).eval e) (s.eval e) := by
    rintro _ _ rfl _ _; rfl
  have hcast_tm_t : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Γ} (h : T₁ = T₂) (s : PshTm Γ T₁)
      (e : Γ.Elements), HEq ((cast (congrArg (PshTm Γ) h) s).eval e) (s.eval e) := by
    rintro _ _ rfl _ _; rfl
  cases ℓ₁ with
  | false =>
    cases ℓ₂ with
    | false =>
      refine Sigma.ext (Sigma.ext hwk_pt.symm ?_) ?_
      · exact ((hcast_tm_f (elFib_laterCode.{0} ξ.sem B.down) t eG).trans
          ((heq_eval_f hwB t' t ht_cast eG).symm.trans
            (hcast_tm_f (elFib_laterCode.{0} ξC.sem B'.down) t' eG).symm)).trans
          ((heq_eval_f hT1 _ _ hv1 e').symm.trans (heq_eval_f hTvar1 _ _ hvar1 eSw))
      · exact ((hcast_tm_f (elFib_laterCode.{0} ξB.sem C'.down) u' eG).trans
          ((heq_eval_f hwC u' u hu_cast eG).trans
            (hcast_tm_f (elFib_laterCode.{0} ξ.sem C.down) u eG).symm)).trans
          (heq_eval_f hT0 _ _ hv0 e').symm
    | true =>
      refine Sigma.ext (Sigma.ext hwk_pt.symm ?_) ?_
      · exact ((hcast_tm_f (elFib_laterCode.{0} ξ.sem B.down) t eG).trans
          ((heq_eval_f hwB t' t ht_cast eG).symm.trans
            (hcast_tm_f (elFib_laterCode.{0} ξC.sem B'.down) t' eG).symm)).trans
          ((heq_eval_f hT1 _ _ hv1 e').symm.trans (heq_eval_f hTvar1 _ _ hvar1 eSw))
      · exact ((hcast_tm_t (elFib_laterCode.{1} ξB.sem C') u' eG).trans
          ((heq_eval_t hwC u' u hu_cast eG).trans
            (hcast_tm_t (elFib_laterCode.{1} ξ.sem C) u eG).symm)).trans
          (heq_eval_t hT0 _ _ hv0 e').symm
  | true =>
    cases ℓ₂ with
    | false =>
      refine Sigma.ext (Sigma.ext hwk_pt.symm ?_) ?_
      · exact ((hcast_tm_t (elFib_laterCode.{1} ξ.sem B) t eG).trans
          ((heq_eval_t hwB t' t ht_cast eG).symm.trans
            (hcast_tm_t (elFib_laterCode.{1} ξC.sem B') t' eG).symm)).trans
          ((heq_eval_t hT1 _ _ hv1 e').symm.trans (heq_eval_t hTvar1 _ _ hvar1 eSw))
      · exact ((hcast_tm_f (elFib_laterCode.{0} ξB.sem C'.down) u' eG).trans
          ((heq_eval_f hwC u' u hu_cast eG).trans
            (hcast_tm_f (elFib_laterCode.{0} ξ.sem C.down) u eG).symm)).trans
          (heq_eval_f hT0 _ _ hv0 e').symm
    | true =>
      refine Sigma.ext (Sigma.ext hwk_pt.symm ?_) ?_
      · exact ((hcast_tm_t (elFib_laterCode.{1} ξ.sem B) t eG).trans
          ((heq_eval_t hwB t' t ht_cast eG).symm.trans
            (hcast_tm_t (elFib_laterCode.{1} ξC.sem B') t' eG).symm)).trans
          ((heq_eval_t hT1 _ _ hv1 e').symm.trans (heq_eval_t hTvar1 _ _ hvar1 eSw))
      · exact ((hcast_tm_t (elFib_laterCode.{1} ξB.sem C') u' eG).trans
          ((heq_eval_t hwC u' u hu_cast eG).trans
            (hcast_tm_t (elFib_laterCode.{1} ξ.sem C) u eG).symm)).trans
          (heq_eval_t hT0 _ _ hv0 e').symm

theorem pshLater_exchange {ℓ₁ ℓ₂ ℓ₃ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ₁ Δ) (C : PshTwoTy ℓ₂ Δ)
    (t : PshTwoTm Γ (laterTwoTy ξ.sem B)) (u : PshTwoTm Γ (laterTwoTy ξ.sem C))
    (A : PshTwoTy ℓ₃ (pshExt (pshExt Δ B) (pshBaseCwF.wkTy B C))) :
    laterTwoTy (pshExtDel (pshExtDel ξ B t) (pshBaseCwF.wkTy B C)
        (pshBaseCwF.castTy (pshLater_weaken ξ B t C).symm u)).sem A =
      laterTwoTy (pshExtDel (pshExtDel ξ C u) (pshBaseCwF.wkTy C B)
        (pshBaseCwF.castTy (pshLater_weaken ξ C u B).symm t)).sem
        (pshSubTy (pshBaseCwF.swapSub B C) A) := by
  cases ℓ₃ with
  | false =>
    change ULift.up (laterCode.{0} _ A.down) =
      ULift.up (laterCode.{0} _ (substTm (pshBaseCwF.swapSub B C) A.down))
    apply ULift.ext
    refine laterCode_congr _ _ _ _ fun I m ρ ↦ ?_
    have hcong : ∀ x y : (pshExt (pshExt Δ B) (pshBaseCwF.wkTy B C)).obj (op (I, m)), x = y →
        A.down.eval (elMk (op (I, m)) x) = A.down.eval (elMk (op (I, m)) y) := by
      rintro _ _ rfl; rfl
    exact hcong _ _ (pshSwap_pointwise ξ B C t u I m ρ)
  | true =>
    change laterCode.{1} _ A = laterCode.{1} _ (substTm (pshBaseCwF.swapSub B C) A)
    refine laterCode_congr _ _ _ _ fun I m ρ ↦ ?_
    have hcong : ∀ x y : (pshExt (pshExt Δ B) (pshBaseCwF.wkTy B C)).obj (op (I, m)), x = y →
        A.eval (elMk (op (I, m)) x) = A.eval (elMk (op (I, m)) y) := by
      rintro _ _ rfl; rfl
    exact hcong _ _ (pshSwap_pointwise ξ B C t u I m ρ)

private theorem nextCode_heq_of_pointwise {Γ Δ₁ Δ₂ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {π₁ : Δ₁ ⟶ Γ} {π₂ : Δ₂ ⟶ Γ}
    (ξ₁ : SemDelSubst Γ Δ₁ π₁) (ξ₂ : SemDelSubst Γ Δ₂ π₂)
    {A₁ : PshTm Δ₁ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ₁)}
    {A₂ : PshTm Δ₂ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ₂)}
    (hTy : laterCode.{w₁} ξ₁ A₁ = laterCode.{w₁} ξ₂ A₂)
    (t₁ : PshTm Δ₁ (elFib A₁)) (t₂ : PshTm Δ₂ (elFib A₂))
    (hpt : ∀ (I : Cube) (m : ℕ) (ρ : Γ.obj (op (I, m + 1))),
      HEq (t₁.eval (elMk (op (I, m)) (ξ₁.morph.app (op (I, m + 1)) ρ)))
        (t₂.eval (elMk (op (I, m)) (ξ₂.morph.app (op (I, m + 1)) ρ)))) :
    HEq (nextCode.{w₁} ξ₁ t₁) (nextCode.{w₁} ξ₂ t₂) := by
  have hstep : ∀ {u₁ u₂ : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
      (hu : u₁ = u₂) (s₁ : PshTm Γ (elFib u₁)) (s₂ : PshTm Γ (elFib u₂)),
      (∀ e, HEq (s₁.eval e) (s₂.eval e)) → HEq s₁ s₂ := by
    rintro _ _ rfl s₁ s₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hTy _ _ fun e ↦ ?_
  have hc : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
      HEq ((cast (congrArg (PshTm Γ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
  refine (hc (elFib_laterCode.{w₁} ξ₁ A₁).symm _).trans ?_
  refine (?_ : HEq _ _).trans (hc (elFib_laterCode.{w₁} ξ₂ A₂).symm _).symm
  cases e with | @mk X ρ =>
  cases X with | op p =>
  cases p with | mk I n =>
  cases n with
  | zero => rfl
  | succ m => exact hpt I m ρ

theorem pshNext_weaken {ℓ₁ ℓ₂ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ₁ Δ) (t : PshTwoTm Γ (laterTwoTy ξ.sem B))
    {A : PshTwoTy ℓ₂ Δ} (u : PshTwoTm Δ A) :
    HEq (nextTwoTm (pshExtDel ξ B t).sem (pshBaseCwF.wkTm B u)) (nextTwoTm ξ.sem u) := by
  have hty := pshLater_weaken ξ B t A
  cases ℓ₂ with
  | false =>
    refine nextCode_heq_of_pointwise.{0} _ _ (congrArg ULift.down hty) _ _ fun I m ρ ↦ ?_
    cases ℓ₁ <;> rfl
  | true =>
    refine nextCode_heq_of_pointwise.{1} _ _ hty _ _ fun I m ρ ↦ ?_
    cases ℓ₁ <;> rfl

theorem pshNext_beta {ℓ₁ ℓ₂ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ₁ Δ) (t : PshTwoTm Δ B)
    {A : PshTwoTy ℓ₂ (pshExt Δ B)} (u : PshTwoTm (pshExt Δ B) A) :
    HEq (nextTwoTm (pshExtDel ξ B (nextTwoTm ξ.sem t)).sem u)
      (nextTwoTm ξ.sem (pshSubTm (pshBaseCwF.sub0Sub t) u)) := by
  have hty := pshLater_beta ξ B t A
  have hsub := pshSub0Sub_eq t
  have hc : ∀ {α β : Type 1} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    rintro _ _ rfl _; rfl
  have hpt : ∀ (I : Cube) (m : ℕ) (ρ : Γ.obj (op (I, m + 1))),
      (pshExtDel ξ B (nextTwoTm ξ.sem t)).sem.morph.app (op (I, m + 1)) ρ =
        (pshBaseCwF.sub0Sub t).app (op (I, m)) (ξ.sem.morph.app (op (I, m + 1)) ρ) := fun I m ρ ↦ by
    rw [hsub]
    cases ℓ₁ <;>
      (dsimp only [pshExtDel, extDelTwo, nextTwoTm, nextCode, extDelSubstLev, extDelSubstMorphLev]
       rw [hc]; rfl)
  cases ℓ₂ with
  | false =>
    refine nextCode_heq_of_pointwise.{0} _ _ (congrArg ULift.down hty) _ _ fun I m ρ ↦ ?_
    have hev : ∀ x y : (pshExt Δ B).obj (op (I, m)), x = y →
        HEq (u.eval (elMk (op (I, m)) x)) (u.eval (elMk (op (I, m)) y)) := by
      rintro _ _ rfl; rfl
    exact hev _ _ (hpt I m ρ)
  | true =>
    refine nextCode_heq_of_pointwise.{1} _ _ hty _ _ fun I m ρ ↦ ?_
    have hev : ∀ x y : (pshExt Δ B).obj (op (I, m)), x = y →
        HEq (u.eval (elMk (op (I, m)) x)) (u.eval (elMk (op (I, m)) y)) := by
      rintro _ _ rfl; rfl
    exact hev _ _ (hpt I m ρ)

theorem pshNext_exchange {ℓ₁ ℓ₂ ℓ₃ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (B : PshTwoTy ℓ₁ Δ) (C : PshTwoTy ℓ₂ Δ)
    (t : PshTwoTm Γ (laterTwoTy ξ.sem B)) (u : PshTwoTm Γ (laterTwoTy ξ.sem C))
    {A : PshTwoTy ℓ₃ (pshExt (pshExt Δ B) (pshBaseCwF.wkTy B C))}
    (v : PshTwoTm (pshExt (pshExt Δ B) (pshBaseCwF.wkTy B C)) A) :
    HEq (nextTwoTm (pshExtDel (pshExtDel ξ B t) (pshBaseCwF.wkTy B C)
          (pshBaseCwF.castTy (pshLater_weaken ξ B t C).symm u)).sem v)
      (nextTwoTm (pshExtDel (pshExtDel ξ C u) (pshBaseCwF.wkTy C B)
          (pshBaseCwF.castTy (pshLater_weaken ξ C u B).symm t)).sem
        (pshSubTm (pshBaseCwF.swapSub B C) v)) := by
  have hty := pshLater_exchange ξ B C t u A
  cases ℓ₃ with
  | false =>
    refine nextCode_heq_of_pointwise.{0} _ _ (congrArg ULift.down hty) _ _ fun I m ρ ↦ ?_
    have hpt := pshSwap_pointwise ξ B C t u I m ρ
    have hc : ∀ (x y : (pshExt (pshExt Δ B) (pshBaseCwF.wkTy B C)).obj (op (I, m))) (hxy : x = y),
        HEq (v.eval (elMk (op (I, m)) x)) (v.eval (elMk (op (I, m)) y)) := by
      rintro _ _ rfl; rfl
    exact hc _ _ hpt
  | true =>
    refine nextCode_heq_of_pointwise.{1} _ _ hty _ _ fun I m ρ ↦ ?_
    have hpt := pshSwap_pointwise ξ B C t u I m ρ
    have hc : ∀ (x y : (pshExt (pshExt Δ B) (pshBaseCwF.wkTy B C)).obj (op (I, m))) (hxy : x = y),
        HEq (v.eval (elMk (op (I, m)) x)) (v.eval (elMk (op (I, m)) y)) := by
      rintro _ _ rfl; rfl
    exact hc _ _ hpt

theorem pshNext_eta {ℓ : Bool} {Γ Δ : PshCtx.{0, 0, 1} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : PshDelSub Γ Δ π) (A : PshTwoTy ℓ Δ) (t : PshTwoTm Γ (laterTwoTy ξ.sem A)) :
    HEq (nextTwoTm (pshExtDel ξ A t).sem (pshVar0 Δ A)) t := by
  have hty := pshLater_weaken ξ A t A
  cases ℓ with
  | false =>
    have hstep : ∀ {u₁ u₂ : PshTwoTy false Γ} (hu : u₁ = u₂)
        (s₁ : PshTwoTm Γ u₁) (s₂ : PshTwoTm Γ u₂),
        (∀ e, HEq (s₁.eval e) (s₂.eval e)) → HEq s₁ s₂ := by
      rintro _ _ rfl s₁ s₂ h
      exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
    refine hstep hty _ t fun e ↦ ?_
    have hc : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 0} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
        HEq ((cast (congrArg (PshTm Γ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
    refine (hc (elFib_laterCode.{0} _ _).symm _).trans ?_
    cases e with | @mk X ρ =>
    cases X with | op p =>
    cases p with | mk I n =>
    cases n with
    | zero =>
      have h0 : (cast (congrArg (PshTm Γ) (elFib_laterCode.{0} ξ.sem A.down)) t).eval
          (elMk (op (I, 0)) ρ) = PUnit.unit := rfl
      exact (heq_of_eq h0.symm).trans (hc (elFib_laterCode.{0} ξ.sem A.down) t)
    | succ m =>
      exact hc (elFib_laterCode.{0} ξ.sem A.down) t
  | true =>
    have hstep : ∀ {u₁ u₂ : PshTwoTy true Γ} (hu : u₁ = u₂)
        (s₁ : PshTwoTm Γ u₁) (s₂ : PshTwoTm Γ u₂),
        (∀ e, HEq (s₁.eval e) (s₂.eval e)) → HEq s₁ s₂ := by
      rintro _ _ rfl s₁ s₂ h
      exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
    refine hstep hty _ t fun e ↦ ?_
    have hc : ∀ {T₁ T₂ : PshTy.{0, 0, 1, 1} Γ} (hT : T₁ = T₂) (x : PshTm Γ T₁),
        HEq ((cast (congrArg (PshTm Γ) hT) x).eval e) (x.eval e) := by rintro _ _ rfl _; rfl
    refine (hc (elFib_laterCode.{1} _ _).symm _).trans ?_
    cases e with | @mk X ρ =>
    cases X with | op p =>
    cases p with | mk I n =>
    cases n with
    | zero =>
      have h0 : (cast (congrArg (PshTm Γ) (elFib_laterCode.{1} ξ.sem A)) t).eval
          (elMk (op (I, 0)) ρ) = PUnit.unit := rfl
      exact (heq_of_eq h0.symm).trans (hc (elFib_laterCode.{1} ξ.sem A) t)
    | succ m =>
      exact hc (elFib_laterCode.{1} ξ.sem A) t

/-! ### Delayed Fixed Points `dfix^r x. t` at Level `w₁` (Figure 6) -/

/-- Pointwise recursive evaluation of `dfix` at level `w₁`. -/
noncomputable def dfixValLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
        (elFib A))) :
    ∀ (n : ℕ) (I : Cube) (ρ : Γ.obj (op (I, n))),
      (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)).obj (elMk (op (I, n)) ρ)
  | 0, I, ρ =>
    cast (congrArg (fun T : PshTy Γ ↦ T.obj (elMk (op (I, 0)) ρ))
      (elFib_laterCode.{w₁} (emptyDelSubst Γ) A).symm) PUnit.unit
  | m + 1, I, ρ =>
    let ρ' : Γ.obj (op (I, m)) := Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) ρ
    cast (congrArg (fun T : PshTy Γ ↦ T.obj (elMk (op (I, m + 1)) ρ))
        (elFib_laterCode.{w₁} (emptyDelSubst Γ) A).symm)
      (t.eval (elMk (op (I, m)) (extPair (elFib (laterCode.{w₁} (emptyDelSubst Γ) A))
        ρ' (dfixValLev t m I ρ'))))

private theorem dfixValLev_natural {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    {A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ)}
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
        (elFib A))) :
    ∀ (n k : ℕ) {I J : Cube} (f₁ : J ⟶ I) (hkn : k ≤ n) (ρ₁ : Γ.obj (op (I, n)))
      (ρ₂ : Γ.obj (op (J, k))) (hρ : Γ.map (prodOpHom f₁ (homOfLE hkn)) ρ₁ = ρ₂),
      (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)).map
        (elHom (prodOpHom f₁ (homOfLE hkn)) hρ : elMk (op (I, n)) ρ₁ ⟶ elMk (op (J, k)) ρ₂)
        (dfixValLev t n I ρ₁) = dfixValLev t k J ρ₂ := by
  let L := elFib (laterCode.{w₁} (emptyDelSubst Γ) A)
  let hL : L = laterTy (emptyDelSubst Γ) (elFib A) := elFib_laterCode.{w₁} (emptyDelSubst Γ) A
  have hmap_cast : ∀ {e₁ e₂ : Γ.Elements} (m : e₁ ⟶ e₂)
      (x : (laterTy (emptyDelSubst Γ) (elFib A)).obj e₁),
      L.map m (cast (congrArg (fun T : PshTy Γ ↦ T.obj e₁) hL.symm) x) =
        cast (congrArg (fun T : PshTy Γ ↦ T.obj e₂) hL.symm)
          ((laterTy (emptyDelSubst Γ) (elFib A)).map m x) := by
    intro e₁ e₂ m x
    have hstep : ∀ (T : PshTy.{0, 0, max 1 w₁, w₁} Γ)
        (hT : T = laterTy (emptyDelSubst Γ) (elFib A)),
        T.map m (cast (congrArg (fun F : PshTy Γ ↦ F.obj e₁) hT.symm) x) =
          cast (congrArg (fun F : PshTy Γ ↦ F.obj e₂) hT.symm)
            ((laterTy (emptyDelSubst Γ) (elFib A)).map m x) := by
      rintro _ rfl; rfl
    exact hstep L hL
  intro n
  induction n with
  | zero =>
    intro k I J f₁ hkn ρ₁ ρ₂ hρ
    cases k with
    | zero =>
      dsimp only [dfixValLev]
      exact hmap_cast
        (elHom (prodOpHom f₁ (homOfLE hkn)) hρ : elMk (op (I, 0)) ρ₁ ⟶ elMk (op (J, 0)) ρ₂)
        (PUnit.unit : (laterTy (emptyDelSubst Γ) (elFib A)).obj (elMk (op (I, 0)) ρ₁))
    | succ k' => exact absurd hkn (Nat.not_succ_le_zero k')
  | succ m ih =>
    intro k I J f₁ hkn ρ₁ ρ₂ hρ
    cases k with
    | zero =>
      dsimp only [dfixValLev]
      exact hmap_cast
        (elHom (prodOpHom f₁ (homOfLE hkn)) hρ : elMk (op (I, m + 1)) ρ₁ ⟶ elMk (op (J, 0)) ρ₂) _
    | succ k' =>
      have hkm : k' ≤ m := Nat.le_of_succ_le_succ hkn
      let ρ₁' : Γ.obj (op (I, m)) := Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) ρ₁
      let ρ₂' : Γ.obj (op (J, k')) := Γ.map (prodOpHom (𝟙 J) (homOfLE (Nat.le_succ k'))) ρ₂
      have hρ' : Γ.map (prodOpHom f₁ (homOfLE hkm)) ρ₁' = ρ₂' := by
        dsimp only [ρ₁', ρ₂']
        rw [← map_comp_apply Γ, ← hρ, ← map_comp_apply Γ]
        have hhom : prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m)) ≫ prodOpHom f₁ (homOfLE hkm) =
            prodOpHom f₁ (homOfLE hkn) ≫ prodOpHom (𝟙 J) (homOfLE (Nat.le_succ k')) := by
          apply Quiver.Hom.unop_inj; ext
          · exact (Category.comp_id f₁).trans (Category.id_comp f₁).symm
          · exact Subsingleton.elim _ _
        rw [hhom]
      have hih := ih k' f₁ hkm ρ₁' ρ₂' hρ'
      let mExt :
          (extEl (op (I, m)) ρ₁' (dfixValLev t m I ρ₁') :
            (extCtx.{0, 0, max 1 w₁, w₁} Γ L).Elements) ⟶
          extEl (op (J, k')) ρ₂' (dfixValLev t k' J ρ₂') :=
        elHom (prodOpHom f₁ (homOfLE hkm)) (by
          refine Sigma.ext hρ' ?_
          have hE : elMk (op (J, k')) (Γ.map (prodOpHom f₁ (homOfLE hkm)) ρ₁') =
              elMk (op (J, k')) ρ₂' := el_ext_rfl hρ'
          refine heq_of_map_eqToHom L hE ?_
          change L.map (eqToHom hE)
              (L.map (elHom (prodOpHom f₁ (homOfLE hkm)) rfl :
                elMk (op (I, m)) ρ₁' ⟶
                  elMk (op (J, k')) (Γ.map (prodOpHom f₁ (homOfLE hkm)) ρ₁'))
                (dfixValLev t m I ρ₁')) =
            dfixValLev t k' J ρ₂'
          rw [← hih, ← map_comp_apply L]
          exact map_eq_of_hom_eq L (by
            rw [Functor.Elements.comp_hom, el_eqToHom_hom hE]
            apply Quiver.Hom.unop_inj; ext
            · exact Category.id_comp f₁
            · exact Subsingleton.elim _ _) _)
      have htnat := t.naturality mExt
      dsimp only [dfixValLev]
      exact (hmap_cast
        (elHom (prodOpHom f₁ (homOfLE hkn)) hρ :
          elMk (op (I, m + 1)) ρ₁ ⟶ elMk (op (J, k' + 1)) ρ₂) _).trans
        (congrArg (cast _) ((map_eq_of_hom_eq (elFib A) (by
          apply Quiver.Hom.unop_inj; ext
          · rfl
          · exact Subsingleton.elim _ _) _).trans htnat))

/-- Delayed fixed point `dfix^r x. t` at level `w₁` (Figure 6). -/
noncomputable def dfixLev {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (_r : PshTm Γ (intervalTy omegaInterval Γ))
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
        (elFib A))) :
    PshTm Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)) where
  eval e := dfixValLev t e.obj.unop.2 e.obj.unop.1 e.val
  naturality {e₁ e₂} f := by
    cases e₁ with | @mk X₁ ρ₁ =>
    cases e₂ with | @mk X₂ ρ₂ =>
    cases X₁ with | op p₁ =>
    cases X₂ with | op p₂ =>
    cases p₁ with | mk I n =>
    cases p₂ with | mk J k =>
    have hf : prodOpHom f.hom.unop.1 (homOfLE (leOfHom f.hom.unop.2)) = f.hom := by
      apply Quiver.Hom.unop_inj; ext
      · rfl
      · exact Subsingleton.elim _ _
    have hρ : Γ.map (prodOpHom f.hom.unop.1 (homOfLE (leOfHom f.hom.unop.2))) ρ₁ = ρ₂ := by
      rw [hf]; exact f.map_val
    exact (map_eq_of_hom_eq _ hf.symm _).trans
      (dfixValLev_natural t n k f.hom.unop.1 (leOfHom f.hom.unop.2) ρ₁ ρ₂ hρ)

theorem dfixLev_one {Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega}
    (r₁ r₀ : PshTm Γ (intervalTy omegaInterval Γ))
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
        (elFib A))) :
    dfixLev r₁ A t =
      nextCode.{w₁} (emptyDelSubst Γ)
        (substTm (extSubst.{0, 0, max 1 w₁, w₁} (A := elFib (laterCode.{w₁} (emptyDelSubst Γ) A))
          (𝟙 Γ) (dfixLev r₀ A t)) t) := by
  apply PshTm.ext; funext e
  have hcast : ∀ {T₁ T₂ : PshTy.{0, 0, max 1 w₁, w₁} Γ} (hT : T₁ = T₂) (s : PshTm Γ T₁),
      (cast (congrArg (PshTm Γ) hT) s).eval e =
        cast (congrArg (fun F : PshTy Γ ↦ F.obj e) hT) (s.eval e) := by
    rintro _ _ rfl _; rfl
  dsimp only [nextCode]
  rw [hcast (elFib_laterCode.{w₁} (emptyDelSubst Γ) A).symm]
  cases e with | @mk X ρ =>
  cases X with | op p =>
  cases p with | mk I n =>
  cases n <;> rfl

theorem subTm_dfixLev {Δ Γ : PshCtx.{0, 0, max 1 w₁} CubeOmega} (σ : Δ ⟶ Γ)
    (r : PshTm Γ (intervalTy omegaInterval Γ))
    (A : PshTm Γ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Γ))
    (t : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Γ (elFib (laterCode.{w₁} (emptyDelSubst Γ) A)))
        (elFib A)))
    (t' : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Δ
        (elFib (laterCode.{w₁} (emptyDelSubst Δ) (substTm σ A))))
      (substTy (projCtx.{0, 0, max 1 w₁, w₁} Δ
          (elFib (laterCode.{w₁} (emptyDelSubst Δ) (substTm σ A))))
        (elFib (substTm σ A))))
    (hL : substTm σ (laterCode.{w₁} (emptyDelSubst Γ) A) =
      laterCode.{w₁} (emptyDelSubst Δ) (substTm σ A))
    (ht' : HEq t' (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ
      (elFib (laterCode.{w₁} (emptyDelSubst Γ) A))) t)) :
    HEq (substTm σ (dfixLev r A t)) (dfixLev (substTm σ r) (substTm σ A) t') := by
  have hstep : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
      (hu : u₁ = u₂) (s₁ : PshTm Δ (elFib u₁)) (s₂ : PshTm Δ (elFib u₂)),
      (∀ e, HEq (s₁.eval e) (s₂.eval e)) → HEq s₁ s₂ := by
    rintro _ _ rfl s₁ s₂ h
    exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (h e)))
  refine hstep hL _ _ fun e ↦ ?_
  cases e with | @mk X ρ =>
  cases X with | op p =>
  cases p with | mk I n =>
  change HEq (dfixValLev t n I (σ.app (op (I, n)) ρ)) (dfixValLev t' n I ρ)
  induction n generalizing I with
  | zero =>
    have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
      rintro _ _ rfl _; rfl
    exact (hc _ PUnit.unit).trans (hc _ PUnit.unit).symm
  | succ m ih =>
    dsimp only [dfixValLev]
    have hc : ∀ {α β : Type w₁} (h : α = β) (x : α), HEq (cast h x) x := by
      rintro _ _ rfl _; rfl
    refine (hc _ _).trans ((?_ : HEq _ _).trans (hc _ _).symm)
    let ρ' : Δ.obj (op (I, m)) := Δ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) ρ
    have hnat : Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) (σ.app (op (I, m + 1)) ρ) =
        σ.app (op (I, m)) ρ' := (NatTrans.naturality_apply σ _ ρ).symm
    have hih := ih I ρ'
    have hstep_t : ∀ {u₁ u₂ : PshTm Δ (fibUniverseTy.{0, 0, w₁, max 1 w₁} omegaInterval Δ)}
        (hu : u₁ = u₂)
        (f₁ : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Δ (elFib u₁))
          (substTy (projCtx.{0, 0, max 1 w₁, w₁} Δ (elFib u₁)) (elFib (substTm σ A))))
        (f₂ : PshTm (extCtx.{0, 0, max 1 w₁, w₁} Δ (elFib u₂))
          (substTy (projCtx.{0, 0, max 1 w₁, w₁} Δ (elFib u₂)) (elFib (substTm σ A)))),
        HEq f₁ f₂ →
        ∀ (x₁ : (elFib u₁).obj (elMk (op (I, m)) ρ'))
          (x₂ : (elFib u₂).obj (elMk (op (I, m)) ρ')),
          HEq x₁ x₂ →
          HEq (f₁.eval (extEl (op (I, m)) ρ' x₁)) (f₂.eval (extEl (op (I, m)) ρ' x₂)) := by
      rintro _ _ rfl f₁ _ rfl x₁ _ rfl; rfl
    have ht_eval := hstep_t hL.symm t'
      (substTm (liftSubst.{0, 0, max 1 w₁, w₁} σ
        (elFib (laterCode.{w₁} (emptyDelSubst Γ) A))) t)
      ht' (dfixValLev t' m I ρ') (dfixValLev t m I (σ.app (op (I, m)) ρ')) hih.symm
    have ht_eq : HEq
        (t.eval (elMk (op (I, m)) (extPair (elFib (laterCode.{w₁} (emptyDelSubst Γ) A))
          (Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) (σ.app (op (I, m + 1)) ρ))
          (dfixValLev t m I (Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m)))
            (σ.app (op (I, m + 1)) ρ))))))
        (t.eval (elMk (op (I, m)) (extPair (elFib (laterCode.{w₁} (emptyDelSubst Γ) A))
          (σ.app (op (I, m)) ρ') (dfixValLev t m I (σ.app (op (I, m)) ρ'))))) := by
      have hpair : extPair (elFib (laterCode.{w₁} (emptyDelSubst Γ) A))
          (Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) (σ.app (op (I, m + 1)) ρ))
          (dfixValLev t m I (Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m)))
            (σ.app (op (I, m + 1)) ρ))) =
        extPair (elFib (laterCode.{w₁} (emptyDelSubst Γ) A))
          (σ.app (op (I, m)) ρ') (dfixValLev t m I (σ.app (op (I, m)) ρ')) := by
        refine Sigma.ext hnat ?_
        have harg : ∀ (x y : Γ.obj (op (I, m))), x = y →
            HEq (dfixValLev t m I x) (dfixValLev t m I y) := by rintro _ _ rfl; rfl
        exact harg _ _ hnat
      have hev : ∀ (p q : (extCtx.{0, 0, max 1 w₁, w₁} Γ
            (elFib (laterCode.{w₁} (emptyDelSubst Γ) A))).obj (op (I, m))),
          p = q → HEq (t.eval (elMk (op (I, m)) p)) (t.eval (elMk (op (I, m)) q)) := by
        rintro _ _ rfl; rfl
      exact hev _ _ hpair
    exact ht_eq.trans ht_eval.symm

/-! ### Two-Level `dfix` CwF Wrappers -/

/-- Two-level delayed fixed-point combinator `dfix^r x. t`. -/
noncomputable def pshDfix :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega}, PshITm Γ → (A : PshTwoTy ℓ Γ) →
      PshTwoTm (pshExt Γ (laterTwoTy (pshEmptyDel Γ).sem A))
        (pshBaseCwF.wkTy (laterTwoTy (pshEmptyDel Γ).sem A) A) →
      PshTwoTm Γ (laterTwoTy (pshEmptyDel Γ).sem A)
  | false, _, r, A, t => dfixLev.{0} r A.down t
  | true, _, r, A, t => dfixLev.{1} r A t

theorem pshSubTm_dfix {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (r : PshITm Γ) (A : PshTwoTy ℓ Γ)
    (t : PshTwoTm (pshExt Γ (laterTwoTy (pshEmptyDel Γ).sem A))
      (pshBaseCwF.wkTy (laterTwoTy (pshEmptyDel Γ).sem A) A))
    (t' : PshTwoTm (pshExt Δ (laterTwoTy (pshEmptyDel Δ).sem (pshSubTy σ A)))
      (pshBaseCwF.wkTy (laterTwoTy (pshEmptyDel Δ).sem (pshSubTy σ A)) (pshSubTy σ A)))
    (ht' : HEq t' (pshSubTm (pshBaseCwF.liftSub σ (laterTwoTy (pshEmptyDel Γ).sem A)) t)) :
    HEq (pshSubTm σ (pshDfix r A t)) (pshDfix (substTm σ r) (pshSubTy σ A) t') := by
  have hlat := pshSubTy_later σ (pshEmptyDel Γ) A
  cases ℓ with
  | false =>
    rw [pshLiftSub_false σ (laterTwoTy (pshEmptyDel Γ).sem A)] at ht'
    exact subTm_dfixLev.{0} σ r A.down t t' (congrArg ULift.down hlat) ht'
  | true =>
    rw [pshLiftSub_true σ (laterTwoTy (pshEmptyDel Γ).sem A)] at ht'
    exact subTm_dfixLev.{1} σ r A t t' hlat ht'

theorem pshDfix_one {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ)
    (t : PshTwoTm (pshExt Γ (laterTwoTy (pshEmptyDel Γ).sem A))
      (pshBaseCwF.wkTy (laterTwoTy (pshEmptyDel Γ).sem A) A)) :
    pshDfix (pshI1 Γ) A t =
      nextTwoTm (pshEmptyDel Γ).sem
        (pshBaseCwF.castTy
          ((pshSubTy_comp _ _ A).trans
            ((congrArg (fun ρ ↦ pshSubTy ρ A) (pshBaseCwF.sub0Sub_wk _)).trans (pshSubTy_id A)))
          (pshSubTm (pshBaseCwF.sub0Sub (pshDfix (pshI0 Γ) A t)) t)) := by
  cases ℓ with
  | false =>
    have harg : pshBaseCwF.castTy (ℓ := false)
        ((pshSubTy_comp _ _ A).trans
          ((congrArg (fun ρ ↦ pshSubTy ρ A) (pshBaseCwF.sub0Sub_wk (ℓ := false) _)).trans
            (pshSubTy_id A)))
        (pshSubTm (pshBaseCwF.sub0Sub (ℓ := false) (pshDfix (ℓ := false) (pshI0 Γ) A t)) t) =
        substTm (extSubst.{0, 0, 1, 0} (A := elFib (laterCode.{0} (emptyDelSubst Γ) A.down))
          (𝟙 Γ) (dfixLev.{0} (pshI0 Γ) A.down t)) t := by
      apply eq_of_heq
      exact (pshBaseCwF.castTy_heq (ℓ := false) _ _).trans
        (pshBaseCwF.subTm_congr (ℓ := false)
          (pshSub0Sub_false (pshDfix (ℓ := false) (pshI0 Γ) A t)) rfl)
    exact (dfixLev_one.{0} (pshI1 Γ) (pshI0 Γ) A.down t).trans
      (congrArg (nextCode.{0} (emptyDelSubst Γ)) harg.symm)
  | true =>
    have harg : pshBaseCwF.castTy (ℓ := true)
        ((pshSubTy_comp _ _ A).trans
          ((congrArg (fun ρ ↦ pshSubTy ρ A) (pshBaseCwF.sub0Sub_wk (ℓ := true) _)).trans
            (pshSubTy_id A)))
        (pshSubTm (pshBaseCwF.sub0Sub (ℓ := true) (pshDfix (ℓ := true) (pshI0 Γ) A t)) t) =
        substTm (extSubst.{0, 0, 1, 1} (A := elFib (laterCode.{1} (emptyDelSubst Γ) A))
          (𝟙 Γ) (dfixLev.{1} (pshI0 Γ) A t)) t := by
      apply eq_of_heq
      exact (pshBaseCwF.castTy_heq (ℓ := true) _ _).trans
        (pshBaseCwF.subTm_congr (ℓ := true)
          (pshSub0Sub_true (pshDfix (ℓ := true) (pshI0 Γ) A t)) rfl)
    exact (dfixLev_one.{1} (pshI1 Γ) (pshI0 Γ) A t).trans
      (congrArg (nextCode.{1} (emptyDelSubst Γ)) harg.symm)

end LaterModel

end Papers.arxiv_1606_05223
