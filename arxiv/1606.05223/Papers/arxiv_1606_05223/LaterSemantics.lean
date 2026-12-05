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

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Papers.arxiv_1606_05223.FibrancyFormers
public import Papers.arxiv_1606_05223.ProductSite

/-!
# Presheaf Semantics of the Later Modality on `Cube × ω`

This module formalizes the first half of Section 3.3 (lines 945–970) of Birkedal et al., *Guarded
Cubical Type Theory: Path Equality for Guarded Recursion* (`arXiv:1606.05223`): the topos
`widehat(Cube × ω)`, the later endofunctor `▷` and natural transformation `next`, delayed
substitutions, the rules of Figures 2–6 (including `dfix`), and `ω`-constant types.

## Main definitions

- `CubeOmega`: the product site `Cube × ℕ` (`cube × ω`).
- `omegaInterval`: the interval object `𝕀` in `widehat(Cube × ω)`.
- `laterPsh`, `nextPsh`: the later endofunctor `(▷ X)(I, 0) = {★}`, `(▷ X)(I, m+1) = X(I, m)`
  (lines 954–960) and unit `next : Id ⟶ ▷`.
- `SemDelSubst`, `emptyDelSubst`, `extDelSubst`, `laterTy`, `nextTm`: semantic delayed
  substitutions, `▷[ξ] A`, and `next[ξ]. t` (Figures 2–5).
- `dfixTm`, `dfixUnfold`: semantic delayed fixed-point operator `dfix[r] x. t` (Figure 6).
- `IsOmegaConstant`: types-in-context constant with respect to `ω` (lines 966–970).

## Main results

- `omegaInterval_isDisjunctive`, `omegaInterval_connected`, `omegaForallRightAdjoint`.
- `laterTy_weaken`, `laterTy_beta`, `laterTy_exchange`, `nextTm_weaken`, `nextTm_beta`,
  `nextTm_eta`, `dfixTm_one`: exact rules of Figures 4–6.
- `isOmegaConstant_of_iso_pullbackCube`, `intervalTy_isOmegaConstant`,
  `isTrueTy_isOmegaConstant` (lines 967–969).
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe w w₁

/-- Local De Morgan algebra instance on the product interval `𝕀` over `Cube × ω`. -/
local instance instDeMorganAlgebraOmega (X : (Cube × ℕ)ᵒᵖ) :
    DeMorganAlgebra ((productInterval ℕ).carrier.obj X) :=
  (productInterval ℕ).algebra X

/-! ### The Site `Cube × ω` and Its Interval Object -/

section OmegaSite

/-- The product site `Cube × ω` (with `ω = ℕ` ordered by `≤`). -/
abbrev CubeOmega : Type := Cube × ℕ

/-- `0 : ℕ` is initial in the preorder category `ℕ`. -/
def natIsInitial : Limits.IsInitial (0 : ℕ) :=
  Limits.IsInitial.ofUniqueHom (fun n ↦ homOfLE (Nat.zero_le n))
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- `ℕ` has an initial object (`0`). -/
theorem omegaHasInitial : Limits.HasInitial ℕ :=
  natIsInitial.hasInitial

/-- The interval object `𝕀` in `widehat(Cube × ω)`. -/
abbrev omegaInterval : InternalDeMorganAlgebra CubeOmega :=
  productInterval ℕ

/-- `omegaInterval` satisfies the disjunction property. -/
theorem omegaInterval_isDisjunctive : omegaInterval.IsDisjunctive :=
  productInterval_isDisjunctive ℕ

/-- `omegaInterval` is connected (`IsIntervalConnected`). -/
theorem omegaInterval_connected : IsIntervalConnected omegaInterval := by
  intro α X u hnat
  cases X with | op p =>
  cases p with | mk I n =>
  exact productInterval_connected (D := ℕ) (I := I) (d := n)
    (fun {J e} f g r ↦ u (prodOpHom f g) (ULift.up r))
    (fun {J K e e'} f g h k r ↦ by
      have hn := hnat (prodOpHom f g) (prodOpHom h k) (ULift.up r)
      have hc : prodOpHom f g ≫ prodOpHom h k = prodOpHom (h ≫ f) (k ≫ g) :=
        prodOpHom_comp f g h k
      rw [hc] at hn
      exact hn)

/-- Existence of the internal right adjoint `∀ : (𝕀 ⟹ 𝔽) ⟶ 𝔽` in `widehat(Cube × ω)`
(Section 3.2, line 918). -/
theorem omegaForallRightAdjoint :
    ∃ fa : faceExp ℕ ⟶ omegaInterval.facePresheaf,
      ∀ (p : CubeOmegaᵒᵖ) (φ : omegaInterval.facePresheaf.obj p) (ψ : (faceExp ℕ).obj p),
        omegaInterval.faceSieve ((constFace ℕ).app p φ) ≤ omegaInterval.faceSieve ψ ↔
        omegaInterval.faceSieve φ ≤ omegaInterval.faceSieve (fa.app p ψ) :=
  exists_forall_right_adjoint (D := ℕ)

/-- Every face `φ ∈ 𝔽(I, n)` in `widehat(Cube × ω)` is independent of the `ω`-component. -/
theorem omegaFace_indep_nat {I J : Cube} {n k₁ k₂ : ℕ}
    (φ : omegaInterval.facePresheaf.obj (op (I, n))) (f₁ : J ⟶ I)
    (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) :
    (omegaInterval.faceSieve φ).arrows ((f₁, homOfLE h₁) : (J, k₁) ⟶ (I, n)) ↔
    (omegaInterval.faceSieve φ).arrows ((f₁, homOfLE h₂) : (J, k₂) ⟶ (I, n)) := by
  obtain ⟨r, hr⟩ := φ.2
  change φ.1.arrows _ ↔ φ.1.arrows _
  rw [← hr]
  rfl

/-- Shifting a face `φ ∈ 𝔽(I, m+1)` to `𝔽(I, m)` matches shifting morphisms `(f₁, k ≤ m)` to
`(f₁, k+1 ≤ m+1)`. -/
theorem omegaFace_shift_iff {I J : Cube} {m k : ℕ}
    (φ : omegaInterval.facePresheaf.obj (op (I, m + 1))) (f : op (I, m) ⟶ op (J, k)) :
    (omegaInterval.faceSieve
      (omegaInterval.facePresheaf.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) φ)).arrows
        f.unop ↔
    (omegaInterval.faceSieve φ).arrows
      (prodOpHom f.unop.1 (homOfLE (Nat.succ_le_succ (leOfHom f.unop.2)))).unop := by
  have hcomp :
      f.unop ≫ ((𝟙 I, homOfLE (Nat.le_succ m)) : (I, m) ⟶ (I, m + 1)) =
      ((f.unop.1, homOfLE (Nat.le_trans (leOfHom f.unop.2) (Nat.le_succ m))) :
        (J, k) ⟶ (I, m + 1)) := by
    ext
    · exact Category.comp_id f.unop.1
    · exact Subsingleton.elim _ _
  change (omegaInterval.faceSieve φ).arrows
      (f.unop ≫ ((𝟙 I, homOfLE (Nat.le_succ m)) : (I, m) ⟶ (I, m + 1))) ↔ _
  rw [hcomp]
  exact omegaFace_indep_nat φ f.unop.1 _ _

end OmegaSite

/-! ### The Later Endofunctor `▷` and Unit `next` (Section 3.3, Lines 954–962) -/

section LaterEndofunctor

/-- Object action of the later endofunctor `▷` on `widehat(Cube × ω)`. -/
@[expose]
def laterPshObj (X : PshCtx.{0, 0, w} CubeOmega) : PshCtx.{0, 0, w} CubeOmega where
  obj
    | op (_, 0) => PUnit.{w + 1}
    | op (I, m + 1) => X.obj (op (I, m))
  map {A B} f :=
    match A, B, f with
    | _, op (_, 0), _ => TypeCat.ofHom fun _ ↦ PUnit.unit
    | op (_, 0), op (_, k + 1), f => absurd (leOfHom f.unop.2) (Nat.not_succ_le_zero k)
    | op (I, m + 1), op (J, k + 1), f =>
      X.map (prodOpHom f.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.unop.2))))
  map_id A :=
    match A with
    | op (_, 0) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | op (I, m + 1) => by
      have hid : prodOpHom (𝟙 I) (homOfLE (Nat.le_of_succ_le_succ (leOfHom (𝟙 (m + 1))))) =
          𝟙 (op (I, m)) := by
        apply Quiver.Hom.unop_inj
        ext
        · rfl
        · exact Subsingleton.elim _ _
      exact (congrArg X.map hid).trans (X.map_id (op (I, m)))
  map_comp {A B C} f g :=
    match A, B, C, f, g with
    | _, _, op (_, 0), _, _ => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | _, op (_, 0), op (_, l + 1), _, g => absurd (leOfHom g.unop.2) (Nat.not_succ_le_zero l)
    | op (_, 0), op (_, k + 1), op (_, _ + 1), f, _ =>
      absurd (leOfHom f.unop.2) (Nat.not_succ_le_zero k)
    | op (I, m + 1), op (J, k + 1), op (K, l + 1), f, g => by
      have hc :
          prodOpHom (f ≫ g).unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom (f ≫ g).unop.2))) =
          prodOpHom f.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.unop.2))) ≫
            prodOpHom g.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom g.unop.2))) := by
        apply Quiver.Hom.unop_inj
        ext
        · rfl
        · exact Subsingleton.elim _ _
      exact (congrArg X.map hc).trans (X.map_comp _ _)

/-- The later endofunctor `▷ : widehat(Cube × ω) ⥤ widehat(Cube × ω)`
(Section 3.3, lines 954–960): `(▷ X)(I, 0) = {★}` and `(▷ X)(I, m + 1) = X(I, m)`. -/
@[expose]
def laterPsh : PshCtx.{0, 0, w} CubeOmega ⥤ PshCtx.{0, 0, w} CubeOmega where
  obj := laterPshObj
  map {_X _Y} σ :=
    { app := fun A ↦
        match A with
        | op (_, 0) => TypeCat.ofHom fun _ ↦ PUnit.unit
        | op (I, m + 1) => σ.app (op (I, m))
      naturality := fun {A B} f ↦
        match A, B, f with
        | _, op (_, 0), _ => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
        | op (_, 0), op (_, k + 1), f => absurd (leOfHom f.unop.2) (Nat.not_succ_le_zero k)
        | op (_, _ + 1), op (_, _ + 1), f =>
          σ.naturality (prodOpHom f.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.unop.2)))) }
  map_id _X := NatTrans.ext <| funext fun A ↦
    match A with
    | op (_, 0) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | op (_, _ + 1) => rfl
  map_comp _σ _τ := NatTrans.ext <| funext fun A ↦
    match A with
    | op (_, 0) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | op (_, _ + 1) => rfl

/-- The canonical natural transformation `next : Id ⟶ ▷` on `widehat(Cube × ω)`. -/
@[expose]
def nextPsh : 𝟭 (PshCtx.{0, 0, w} CubeOmega) ⟶ laterPsh.{w} where
  app X :=
    { app := fun A ↦
        match A with
        | op (_, 0) => TypeCat.ofHom fun _ ↦ PUnit.unit
        | op (I, m + 1) => X.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m)))
      naturality := fun {A B} f ↦
        match A, B, f with
        | _, op (_, 0), _ => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
        | op (_, 0), op (_, k + 1), f => absurd (leOfHom f.unop.2) (Nat.not_succ_le_zero k)
        | op (I, m + 1), op (J, k + 1), f => by
          change X.map f ≫ X.map (prodOpHom (𝟙 J) (homOfLE (Nat.le_succ k))) =
            X.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) ≫
              X.map (prodOpHom f.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.unop.2))))
          rw [← X.map_comp, ← X.map_comp]
          congr 1
          apply Quiver.Hom.unop_inj
          ext
          · exact (Category.id_comp f.unop.1).trans (Category.comp_id f.unop.1).symm
          · exact Subsingleton.elim _ _ }
  naturality {_X _Y} σ := NatTrans.ext <| funext fun A ↦
    match A with
    | op (_, 0) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | op (I, m + 1) => (σ.naturality (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m)))).symm

end LaterEndofunctor

/-! ### Delayed Substitutions, `▷[ξ] A`, `next[ξ]. t`, and `dfix` (Figures 2–6) -/

section DelayedSubstitutions

/-- A semantic delayed substitution `ξ : Γ ⇝ Δ` over a context projection `π : Δ ⟶ Γ` is a
presheaf morphism `Γ ⟶ ▷ Δ` making `ξ ≫ ▷ π = next_Γ` commute. -/
@[ext]
structure SemDelSubst (Γ Δ : PshCtx.{0, 0, w} CubeOmega) (π : Δ ⟶ Γ) where
  /-- Underlying morphism `Γ ⟶ ▷ Δ`. -/
  morph : Γ ⟶ laterPsh.obj Δ
  /-- Compatibility with `π : Δ ⟶ Γ`. -/
  comm : morph ≫ laterPsh.map π = nextPsh.app Γ

/-- Empty delayed substitution `· : Γ ⇝ Γ` over `𝟙 Γ` (Figure 2). -/
@[expose]
def emptyDelSubst (Γ : PshCtx.{0, 0, w} CubeOmega) : SemDelSubst Γ Γ (𝟙 Γ) where
  morph := nextPsh.app Γ
  comm := by rw [laterPsh.map_id, Category.comp_id]

/-- Delayed type former `Γ ⊢ ▷[ξ] A` for `ξ : Γ ⇝ Δ` and `Δ ⊢ A` (Figure 3). -/
@[expose]
def laterTy {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (A : PshTy.{0, 0, w, w₁} Δ) : PshTy.{0, 0, w, w₁} Γ where
  obj
    | { obj := op (_, 0), val := _ } => PUnit.{w₁ + 1}
    | { obj := op (I, m + 1), val := ρ } => A.obj (elMk (op (I, m)) (ξ.morph.app (op (I, m + 1)) ρ))
  map {e₁ e₂} f :=
    match e₁, e₂, f with
    | _, { obj := op (_, 0), val := _ }, _ => TypeCat.ofHom fun _ ↦ PUnit.unit
    | { obj := op (_, 0), val := _ }, { obj := op (_, k + 1), val := _ }, f =>
      absurd (leOfHom f.hom.unop.2) (Nat.not_succ_le_zero k)
    | { obj := op (I, m + 1), val := ρ₁ }, { obj := op (J, k + 1), val := ρ₂ }, f =>
      A.map (elHom (prodOpHom f.hom.unop.1
          (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.hom.unop.2))))
        (by
          have hnat := NatTrans.naturality_apply ξ.morph f.hom ρ₁
          have hval : Γ.map f.hom ρ₁ = ρ₂ := f.map_val
          rw [hval] at hnat
          exact hnat.symm))
  map_id e :=
    match e with
    | { obj := op (_, 0), val := _ } => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | { obj := op (I, m + 1), val := ρ } => by
      have hid0 : prodOpHom (𝟙 I) (homOfLE (Nat.le_of_succ_le_succ (leOfHom (𝟙 (m + 1))))) =
          𝟙 (op (I, m)) := by
        apply Quiver.Hom.unop_inj
        ext
        · rfl
        · exact Subsingleton.elim _ _
      have hid : (elHom (prodOpHom (𝟙 I)
            (homOfLE (Nat.le_of_succ_le_succ (leOfHom (𝟙 (m + 1))))))
            (by rw [hid0, map_id_apply]) :
            elMk (op (I, m)) (ξ.morph.app (op (I, m + 1)) ρ) ⟶ _) = 𝟙 _ :=
        Functor.Elements.Hom.ext hid0
      exact (congrArg A.map hid).trans (A.map_id _)
  map_comp {e₁ e₂ e₃} f g :=
    match e₁, e₂, e₃, f, g with
    | _, _, { obj := op (_, 0), val := _ }, _, _ =>
      TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | _, { obj := op (_, 0), val := _ }, { obj := op (_, l + 1), val := _ }, _, g =>
      absurd (leOfHom g.hom.unop.2) (Nat.not_succ_le_zero l)
    | { obj := op (_, 0), val := _ }, { obj := op (_, k + 1), val := _ },
      { obj := op (_, _ + 1), val := _ }, f, _ =>
      absurd (leOfHom f.hom.unop.2) (Nat.not_succ_le_zero k)
    | { obj := op (I, m + 1), val := ρ₁ }, { obj := op (J, k + 1), val := ρ₂ },
      { obj := op (K, l + 1), val := ρ₃ }, f, g => by
      have hcomp : prodOpHom (f ≫ g).hom.unop.1
            (homOfLE (Nat.le_of_succ_le_succ (leOfHom (f ≫ g).hom.unop.2))) =
          prodOpHom f.hom.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.hom.unop.2))) ≫
            prodOpHom g.hom.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom g.hom.unop.2))) := by
        apply Quiver.Hom.unop_inj
        ext
        · rfl
        · exact Subsingleton.elim _ _
      exact (congrArg A.map (Functor.Elements.Hom.ext hcomp)).trans (A.map_comp _ _)

/-- Underlying presheaf morphism for extending a delayed substitution. -/
@[expose]
def extDelSubstMorph {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (B : PshTy.{0, 0, w, w} Δ) (t : PshTm Γ (laterTy ξ B)) :
    Γ ⟶ laterPsh.obj (extCtx Δ B) where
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

/-- Extending a delayed substitution `ξ : Γ ⇝ Δ` by `x ← t` with `Γ ⊢ t : ▷[ξ] B` (Figure 2). -/
@[expose]
def extDelSubst {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (B : PshTy.{0, 0, w, w} Δ) (t : PshTm Γ (laterTy ξ B)) :
    SemDelSubst Γ (extCtx Δ B) (projCtx Δ B ≫ π) where
  morph := extDelSubstMorph ξ B t
  comm := by
    rw [laterPsh.map_comp, ← Category.assoc]
    have hproj : extDelSubstMorph ξ B t ≫ laterPsh.map (projCtx Δ B) = ξ.morph := by
      refine NatTrans.ext <| funext fun A ↦
        match A with
        | op (_, 0) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
        | op (_, _ + 1) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    rw [hproj, ξ.comm]

/-- Term introduction `Γ ⊢ next[ξ]. t : ▷[ξ] A` for `Δ ⊢ t : A` (Figure 3). -/
@[expose]
def nextTm {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    {A : PshTy.{0, 0, w, w₁} Δ} (t : PshTm Δ A) : PshTm Γ (laterTy ξ A) where
  eval
    | { obj := op (_, 0), val := _ } => PUnit.unit
    | { obj := op (I, m + 1), val :=
      ρ } => t.eval (elMk (op (I, m)) (ξ.morph.app (op (I, m + 1)) ρ))
  naturality {e₁ e₂} f :=
    match e₁, e₂, f with
    | _, { obj := op (_, 0), val := _ }, _ => rfl
    | { obj := op (_, 0), val := _ }, { obj := op (_, k + 1), val := _ }, f =>
      absurd (leOfHom f.hom.unop.2) (Nat.not_succ_le_zero k)
    | { obj := op (I, m + 1), val := ρ₁ }, { obj := op (J, k + 1), val := ρ₂ }, f =>
      t.naturality (elHom (e₁ := elMk (op (I, m)) (ξ.morph.app (op (I, m + 1)) ρ₁))
          (e₂ := elMk (op (J, k)) (ξ.morph.app (op (J, k + 1)) ρ₂))
          (prodOpHom f.hom.unop.1
            (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.hom.unop.2)))) (by
        have hnat := NatTrans.naturality_apply ξ.morph f.hom ρ₁
        have hval : Γ.map f.hom ρ₁ = ρ₂ := f.map_val
        rw [hval] at hnat
        exact hnat.symm))

/-- Evaluation of `nextTm ξ t` at a positive `ω`-stage `m + 1`. -/
theorem nextTm_eval_succ {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    {A : PshTy.{0, 0, w, w₁} Δ} (t : PshTm Δ A) (I : Cube) (m : ℕ) (ρ : Γ.obj (op (I, m + 1))) :
    (nextTm ξ t).eval (elMk (op (I, m + 1)) ρ) =
      t.eval (elMk (op (I, m)) (ξ.morph.app (op (I, m + 1)) ρ)) :=
  rfl

private theorem omegaTy_ext {Γ : PshCtx.{0, 0, w} CubeOmega}
    {F G : PshTy.{0, 0, w, w₁} Γ}
    (hsub0 : ∀ (J : Cube) (ρ : Γ.obj (op (J, 0))), Subsingleton (F.obj (elMk (op (J, 0)) ρ)))
    (hobj0 : ∀ (I : Cube) (ρ : Γ.obj (op (I, 0))),
      F.obj (elMk (op (I, 0)) ρ) = G.obj (elMk (op (I, 0)) ρ))
    (hobjS : ∀ (I : Cube) (m : ℕ) (ρ : Γ.obj (op (I, m + 1))),
      F.obj (elMk (op (I, m + 1)) ρ) = G.obj (elMk (op (I, m + 1)) ρ))
    (hmapS : ∀ (I J : Cube) (m k : ℕ) (ρ₁ : Γ.obj (op (I, m + 1))) (ρ₂ : Γ.obj (op (J, k + 1)))
      (f : elMk (op (I, m + 1)) ρ₁ ⟶ elMk (op (J, k + 1)) ρ₂),
      F.map f = eqToHom (hobjS I m ρ₁) ≫ G.map f ≫ eqToHom (hobjS J k ρ₂).symm) :
    F = G := by
  refine CategoryTheory.Functor.ext (fun e ↦ ?_) fun e₁ e₂ f ↦ ?_
  · cases e with | @mk X ρ =>
    cases X with | op p =>
    cases p with | mk I n =>
    cases n with
    | zero => exact hobj0 I ρ
    | succ m => exact hobjS I m ρ
  · cases e₁ with | @mk X₁ ρ₁ =>
    cases e₂ with | @mk X₂ ρ₂ =>
    cases X₁ with | op p₁ =>
    cases X₂ with | op p₂ =>
    cases p₁ with | mk I m =>
    cases p₂ with | mk J k =>
    cases k with
    | zero =>
      have := hsub0 J ρ₂
      exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ Subsingleton.elim _ _
    | succ k' =>
      cases m with
      | zero => exact absurd (leOfHom f.hom.unop.2) (Nat.not_succ_le_zero k')
      | succ m' => exact hmapS I J m' k' ρ₁ ρ₂ f

private theorem map_eq_of_el_eq {Γ : PshCtx.{0, 0, w} CubeOmega} (A : PshTy.{0, 0, w, w₁} Γ)
    {a₁ a₂ b₁ b₂ : Γ.Elements} (ha : a₁ = b₁) (hb : a₂ = b₂)
    (m₁ : a₁ ⟶ a₂) (m₂ : b₁ ⟶ b₂) (hm : HEq m₁.hom m₂.hom) :
    A.map m₁ = eqToHom (congrArg A.obj ha) ≫ A.map m₂ ≫ eqToHom (congrArg A.obj hb.symm) := by
  subst ha; subst hb
  have : m₁ = m₂ := Functor.Elements.Hom.ext (eq_of_heq hm)
  rw [this, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Figure 4 (rule 1, weakening): `▷[ξ, x ← t] (A[π]) = ▷[ξ] A`. -/
theorem laterTy_weaken {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (B : PshTy.{0, 0, w, w} Δ) (t : PshTm Γ (laterTy ξ B)) (A : PshTy.{0, 0, w, w₁} Δ) :
    laterTy (extDelSubst ξ B t) (substTy (projCtx Δ B) A) = laterTy ξ A :=
  omegaTy_ext (fun _ _ ↦ ⟨fun _ _ ↦ rfl⟩) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun _ _ _ _ _ _ _ ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ map_eq_of_hom_eq A rfl x

/-- Figure 4 (rule 3, `β`-rule): `▷[ξ, x ← next[ξ]. t] A = ▷[ξ] (A[⟨id, t⟩])`. -/
theorem laterTy_beta {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (B : PshTy.{0, 0, w, w} Δ) (t : PshTm Δ B) (A : PshTy.{0, 0, w, w₁} (extCtx Δ B)) :
    laterTy (extDelSubst ξ B (nextTm ξ t)) A = laterTy ξ (substTy (extSubst (𝟙 Δ) t) A) :=
  omegaTy_ext (fun _ _ ↦ ⟨fun _ _ ↦ rfl⟩) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun _ _ _ _ _ _ _ ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ map_eq_of_hom_eq A rfl x

/-- Context-exchange isomorphism `(Δ, y : C, x : B) ⟶ (Δ, x : B, y : C)` for independent types. -/
@[expose]
def swapCtx {Δ : PshCtx.{0, 0, w} CubeOmega} (B C : PshTy.{0, 0, w, w} Δ) :
    extCtx (extCtx Δ C) (substTy (projCtx Δ C) B) ⟶
      extCtx (extCtx Δ B) (substTy (projCtx Δ B) C) where
  app _ := TypeCat.ofHom fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩
  naturality _ _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

/-- Figure 4 (rule 2, exchange): swapping two independent entries `x ← t, y ← u` in a delayed
substitution yields strictly the same `▷` type. -/
theorem laterTy_exchange {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (B C : PshTy.{0, 0, w, w} Δ) (t : PshTm Γ (laterTy ξ B)) (u : PshTm Γ (laterTy ξ C))
    (A : PshTy.{0, 0, w, w₁} (extCtx (extCtx Δ B) (substTy (projCtx Δ B) C))) :
    laterTy (extDelSubst (extDelSubst ξ B t) (substTy (projCtx Δ B) C)
        (cast (congrArg (PshTm Γ) (laterTy_weaken ξ B t C).symm) u)) A =
      laterTy (extDelSubst (extDelSubst ξ C u) (substTy (projCtx Δ C) B)
        (cast (congrArg (PshTm Γ) (laterTy_weaken ξ C u B).symm) t))
        (substTy (swapCtx B C) A) := by
  have heval_cast : ∀ {T₁ T₂ : PshTy.{0, 0, w, w} Γ} (h : T₁ = T₂) (s : PshTm Γ T₂)
      (e : Γ.Elements), HEq ((cast (congrArg (PshTm Γ) h.symm) s).eval e) (s.eval e) := by
    rintro T₁ _ rfl s e; rfl
  have hobjEl : ∀ (I : Cube) (m : ℕ) (ρ : Γ.obj (op (I, m + 1))),
      elMk (op (I, m))
        ((extDelSubst (extDelSubst ξ B t) (substTy (projCtx Δ B) C)
          (cast (congrArg (PshTm Γ) (laterTy_weaken ξ B t C).symm) u)).morph.app
            (op (I, m + 1)) ρ) =
      (swapCtx B C).mapElements.obj (elMk (op (I, m))
        ((extDelSubst (extDelSubst ξ C u) (substTy (projCtx Δ C) B)
          (cast (congrArg (PshTm Γ) (laterTy_weaken ξ C u B).symm) t)).morph.app
            (op (I, m + 1)) ρ)) := fun I m ρ ↦ by
    have hu : (cast (congrArg (PshTm Γ) (laterTy_weaken ξ B t C).symm) u).eval
          (elMk (op (I, m + 1)) ρ) = u.eval (elMk (op (I, m + 1)) ρ) :=
      eq_of_heq (heval_cast (laterTy_weaken ξ B t C) u _)
    have ht : (cast (congrArg (PshTm Γ) (laterTy_weaken ξ C u B).symm) t).eval
          (elMk (op (I, m + 1)) ρ) = t.eval (elMk (op (I, m + 1)) ρ) :=
      eq_of_heq (heval_cast (laterTy_weaken ξ C u B) t _)
    exact el_ext_rfl (Sigma.ext (Sigma.ext rfl (heq_of_eq ht.symm)) (heq_of_eq hu))
  exact omegaTy_ext (fun _ _ ↦ ⟨fun _ _ ↦ rfl⟩) (fun _ _ ↦ rfl)
    (fun I m ρ ↦ congrArg A.obj (hobjEl I m ρ))
    (fun I J m k ρ₁ ρ₂ _ ↦ map_eq_of_el_eq A (hobjEl I m ρ₁) (hobjEl J k ρ₂) _ _ (heq_of_eq rfl))

private theorem pshTm_heq_of_eval_heq {Γ : PshCtx.{0, 0, w} CubeOmega}
    {T₁ T₂ : PshTy.{0, 0, w, w₁} Γ} (hT : T₁ = T₂)
    (s₁ : PshTm Γ T₁) (s₂ : PshTm Γ T₂)
    (hs : ∀ e : Γ.Elements, HEq (s₁.eval e) (s₂.eval e)) : HEq s₁ s₂ := by
  subst hT
  exact heq_of_eq (PshTm.ext (funext fun e ↦ eq_of_heq (hs e)))

/-- Figure 5 (rule 1, term weakening): `next[ξ, x ← t]. (u[π]) = next[ξ]. u`. -/
theorem nextTm_weaken {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (B : PshTy.{0, 0, w, w} Δ) (t : PshTm Γ (laterTy ξ B)) {A : PshTy.{0, 0, w, w₁} Δ}
    (u : PshTm Δ A) :
    HEq (nextTm (extDelSubst ξ B t) (substTm (projCtx Δ B) u)) (nextTm ξ u) := by
  refine pshTm_heq_of_eval_heq (laterTy_weaken ξ B t A) _ _ fun e ↦ ?_
  cases e with | @mk X ρ =>
  cases X with | op p =>
  cases p with | mk I n =>
  cases n <;> rfl

/-- Figure 5 (rule 3, term `β`-rule): `next[ξ, x ← next[ξ]. t]. u = next[ξ]. (u[⟨id, t⟩])`. -/
theorem nextTm_beta {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (B : PshTy.{0, 0, w, w} Δ) (t : PshTm Δ B) {A : PshTy.{0, 0, w, w₁} (extCtx Δ B)}
    (u : PshTm (extCtx Δ B) A) :
    HEq (nextTm (extDelSubst ξ B (nextTm ξ t)) u) (nextTm ξ (substTm (extSubst (𝟙 Δ) t) u)) := by
  refine pshTm_heq_of_eval_heq (laterTy_beta ξ B t A) _ _ fun e ↦ ?_
  cases e with | @mk X ρ =>
  cases X with | op p =>
  cases p with | mk I n =>
  cases n <;> rfl

/-- Figure 5 (rule 4, term `η`-rule): `next[ξ, x ← t]. x = t`. -/
theorem nextTm_eta {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (A : PshTy.{0, 0, w, w} Δ) (t : PshTm Γ (laterTy ξ A)) :
    HEq (nextTm (extDelSubst ξ A t) (var0 Δ A)) t := by
  refine pshTm_heq_of_eval_heq (laterTy_weaken ξ A t A) _ _ fun e ↦ ?_
  cases e with | @mk X ρ =>
  cases X with | op p =>
  cases p with | mk I n =>
  cases n <;> rfl

/-- Substitution into `▷ A` (empty delayed substitution) commutes strictly with `substTy`. -/
theorem substTy_laterTy_empty {Γ Δ : PshCtx.{0, 0, w} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTy.{0, 0, w, w₁} Γ) :
    substTy σ (laterTy (emptyDelSubst Γ) A) = laterTy (emptyDelSubst Δ) (substTy σ A) := by
  have hEl : ∀ (I : Cube) (m : ℕ) (ρ : Δ.obj (op (I, m + 1))),
      elMk (op (I, m)) (Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m)))
        (σ.app (op (I, m + 1)) ρ)) =
      elMk (op (I, m)) (σ.app (op (I, m))
        (Δ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) ρ)) := fun I m ρ ↦
    el_ext_rfl (NatTrans.naturality_apply σ (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) ρ).symm
  exact omegaTy_ext (fun _ _ ↦ ⟨fun _ _ ↦ rfl⟩) (fun _ _ ↦ rfl)
    (fun I m ρ ↦ congrArg A.obj (hEl I m ρ))
    (fun I J m k ρ₁ ρ₂ _ ↦ map_eq_of_el_eq A (hEl I m ρ₁) (hEl J k ρ₂) _ _ (heq_of_eq rfl))

/-- Pointwise recursive evaluation of the guarded fixed point `dfix` on `Cube × ω`. -/
@[expose]
def dfixVal {Γ : PshCtx.{0, 0, w} CubeOmega} {A : PshTy.{0, 0, w, w} Γ}
    (t : PshTm (extCtx Γ (laterTy (emptyDelSubst Γ) A))
      (substTy (projCtx Γ (laterTy (emptyDelSubst Γ) A)) A)) :
    ∀ (n : ℕ) (I : Cube) (ρ : Γ.obj (op (I, n))),
      (laterTy (emptyDelSubst Γ) A).obj (elMk (op (I, n)) ρ)
  | 0, _, _ => PUnit.unit
  | m + 1, I, ρ =>
    let ρ' : Γ.obj (op (I, m)) := Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) ρ
    t.eval (elMk (op (I, m)) (extPair (laterTy (emptyDelSubst Γ) A) ρ' (dfixVal t m I ρ')))

private theorem dfixVal_natural {Γ : PshCtx.{0, 0, w} CubeOmega} {A : PshTy.{0, 0, w, w} Γ}
    (t : PshTm (extCtx Γ (laterTy (emptyDelSubst Γ) A))
      (substTy (projCtx Γ (laterTy (emptyDelSubst Γ) A)) A)) :
    ∀ (n k : ℕ) {I J : Cube} (f₁ : J ⟶ I) (hkn : k ≤ n) (ρ₁ : Γ.obj (op (I, n)))
      (ρ₂ : Γ.obj (op (J, k))) (hρ : Γ.map (prodOpHom f₁ (homOfLE hkn)) ρ₁ = ρ₂),
      (laterTy (emptyDelSubst Γ) A).map
        (elHom (prodOpHom f₁ (homOfLE hkn)) hρ : elMk (op (I, n)) ρ₁ ⟶ elMk (op (J, k)) ρ₂)
        (dfixVal t n I ρ₁) = dfixVal t k J ρ₂ := by
  intro n
  induction n with
  | zero =>
    intro k I J f₁ hkn ρ₁ ρ₂ hρ
    cases k with
    | zero => rfl
    | succ k' => exact absurd hkn (Nat.not_succ_le_zero k')
  | succ m ih =>
    intro k I J f₁ hkn ρ₁ ρ₂ hρ
    cases k with
    | zero => rfl
    | succ k' =>
      have hkm : k' ≤ m := Nat.le_of_succ_le_succ hkn
      let ρ₁' : Γ.obj (op (I, m)) := Γ.map (prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))) ρ₁
      let ρ₂' : Γ.obj (op (J, k')) := Γ.map (prodOpHom (𝟙 J) (homOfLE (Nat.le_succ k'))) ρ₂
      have hρ' : Γ.map (prodOpHom f₁ (homOfLE hkm)) ρ₁' = ρ₂' := by
        dsimp only [ρ₁', ρ₂']
        rw [← map_comp_apply Γ, ← hρ, ← map_comp_apply Γ]
        have hhom : prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m)) ≫ prodOpHom f₁ (homOfLE hkm) =
            prodOpHom f₁ (homOfLE hkn) ≫ prodOpHom (𝟙 J) (homOfLE (Nat.le_succ k')) := by
          apply Quiver.Hom.unop_inj
          ext
          · exact (Category.comp_id f₁).trans (Category.id_comp f₁).symm
          · exact Subsingleton.elim _ _
        rw [hhom]
      have hih := ih k' f₁ hkm ρ₁' ρ₂' hρ'
      let mExt :
          (extEl (op (I, m)) ρ₁' (dfixVal t m I ρ₁') :
            (extCtx Γ (laterTy (emptyDelSubst Γ) A)).Elements) ⟶
          extEl (op (J, k')) ρ₂' (dfixVal t k' J ρ₂') :=
        elHom (prodOpHom f₁ (homOfLE hkm)) (by
          refine Sigma.ext hρ' ?_
          have hE : elMk (op (J, k')) (Γ.map (prodOpHom f₁ (homOfLE hkm)) ρ₁') =
              elMk (op (J, k')) ρ₂' := el_ext_rfl hρ'
          refine heq_of_map_eqToHom (laterTy (emptyDelSubst Γ) A) hE ?_
          rw [← hih]
          refine (map_comp_apply (laterTy (emptyDelSubst Γ) A) _ _ _).symm.trans ?_
          exact map_eq_of_hom_eq (laterTy (emptyDelSubst Γ) A) (by
            rw [Functor.Elements.comp_hom, el_eqToHom_hom hE]
            apply Quiver.Hom.unop_inj
            ext
            · exact Category.id_comp f₁
            · exact Subsingleton.elim _ _) _)
      have htnat := t.naturality mExt
      exact (map_eq_of_hom_eq A (by
        apply Quiver.Hom.unop_inj
        ext
        · rfl
        · exact Subsingleton.elim _ _) _).trans htnat

/-- Semantic delayed fixed point `Γ ⊢ dfix[r] x. t : ▷ A` (Figure 6, lines 582–599). -/
@[expose]
def dfixTm {Γ : PshCtx.{0, 0, w} CubeOmega} {A : PshTy.{0, 0, w, w} Γ}
    (t : PshTm (extCtx Γ (laterTy (emptyDelSubst Γ) A))
      (substTy (projCtx Γ (laterTy (emptyDelSubst Γ) A)) A))
    (_r : PshTm Γ (intervalTy omegaInterval Γ)) : PshTm Γ (laterTy (emptyDelSubst Γ) A) where
  eval e := dfixVal t e.obj.unop.2 e.obj.unop.1 e.val
  naturality {e₁ e₂} f := by
    cases e₁ with | @mk X₁ ρ₁ =>
    cases e₂ with | @mk X₂ ρ₂ =>
    cases X₁ with | op p₁ =>
    cases X₂ with | op p₂ =>
    cases p₁ with | mk I n =>
    cases p₂ with | mk J k =>
    have hf : prodOpHom f.hom.unop.1 (homOfLE (leOfHom f.hom.unop.2)) = f.hom := by
      apply Quiver.Hom.unop_inj
      ext
      · rfl
      · exact Subsingleton.elim _ _
    have hρ : Γ.map (prodOpHom f.hom.unop.1 (homOfLE (leOfHom f.hom.unop.2))) ρ₁ = ρ₂ := by
      rw [hf]; exact f.map_val
    have h := dfixVal_natural t n k f.hom.unop.1 (leOfHom f.hom.unop.2) ρ₁ ρ₂ hρ
    exact (map_eq_of_hom_eq (laterTy (emptyDelSubst Γ) A) hf.symm _).trans h

/-- Strictly-typed unfolding `Γ ⊢ t[⟨id, dfix[r₀] x. t⟩] : A` (equal to `substTm`). -/
@[expose]
def dfixUnfold {Γ : PshCtx.{0, 0, w} CubeOmega} {A : PshTy.{0, 0, w, w} Γ}
    (t : PshTm (extCtx Γ (laterTy (emptyDelSubst Γ) A))
      (substTy (projCtx Γ (laterTy (emptyDelSubst Γ) A)) A))
    (r₀ : PshTm Γ (intervalTy omegaInterval Γ)) : PshTm Γ A where
  eval e := t.eval ((extSubst (A :=
    laterTy (emptyDelSubst Γ) A) (𝟙 Γ) (dfixTm t r₀)).mapElements.obj e)
  naturality f :=
    t.naturality ((extSubst (A :=
      laterTy (emptyDelSubst Γ) A) (𝟙 Γ) (dfixTm t r₀)).mapElements.map f)

/-- Figure 6 unfolding equation: `dfix[1] x. t = next (t[⟨id, dfix[0] x. t⟩])`. -/
theorem dfixTm_one {Γ : PshCtx.{0, 0, w} CubeOmega} {A : PshTy.{0, 0, w, w} Γ}
    (t : PshTm (extCtx Γ (laterTy (emptyDelSubst Γ) A))
      (substTy (projCtx Γ (laterTy (emptyDelSubst Γ) A)) A))
    (r₀ r₁ : PshTm Γ (intervalTy omegaInterval Γ)) :
    dfixTm t r₁ = nextTm (emptyDelSubst Γ) (dfixUnfold t r₀) := by
  apply PshTm.ext
  funext e
  cases e with | @mk X ρ =>
  cases X with | op p =>
  cases p with | mk I n =>
  cases n <;> rfl

end DelayedSubstitutions

/-! ### `ω`-Constant Types (Section 3.3, Lines 966–970) -/

section OmegaConstant

/-- A type `Γ ⊢ A` is *constant with respect to `ω`* (Section 3.3, lines 966–970) if every
restriction map along a pure `ω`-morphism `(𝟙 I, m ≤ n)` is bijective. -/
@[expose]
def IsOmegaConstant {Γ : PshCtx.{0, 0, w} CubeOmega} (A : PshTy.{0, 0, w, w₁} Γ) : Prop :=
  ∀ (I : Cube) (m n : ℕ) (hmn : m ≤ n) (ρ : Γ.obj (op (I, n))),
    Function.Bijective
      (A.map (elHom (prodOpHom (𝟙 I) (homOfLE hmn)) rfl :
        elMk (op (I, n)) ρ ⟶ elMk (op (I, m)) (Γ.map (prodOpHom (𝟙 I) (homOfLE hmn)) ρ)))

/-- Any closed presheaf in the essential image of `π^* : widehat(Cube) ⥤ widehat(Cube × ω)` gives
an `ω`-constant type in every context `Γ` (line 967). -/
theorem isOmegaConstant_of_iso_pullbackCube {Γ : PshCtx.{0, 0, w} CubeOmega}
    {X : PshCtx.{0, 0, w₁} CubeOmega} {Y : Cubeᵒᵖ ⥤ Type w₁}
    (eIso : X ≅ (pullbackCube.{0, 0, w₁} ℕ).obj Y) :
    IsOmegaConstant (Functor.Elements.π Γ ⋙ X) := by
  intro I m n hmn ρ
  have hnat : ∀ x : X.obj (op (I, n)),
      eIso.hom.app (op (I, m)) (X.map (prodOpHom (𝟙 I) (homOfLE hmn)) x) =
        eIso.hom.app (op (I, n)) x := fun x ↦ by
    have h := NatTrans.naturality_apply eIso.hom (prodOpHom (𝟙 I) (homOfLE hmn)) x
    have hid : ((pullbackCube ℕ).obj Y).map (prodOpHom (𝟙 I) (homOfLE hmn))
        (eIso.hom.app (op (I, n)) x) = eIso.hom.app (op (I, n)) x :=
      congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom (Y.map_id (op I)))) _
    exact h.trans hid
  have hhi : ∀ {k : ℕ} (x : X.obj (op (I, k))),
      eIso.inv.app (op (I, k)) (eIso.hom.app (op (I, k)) x) = x := fun {k} x ↦
    congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (congrArg (fun α : X ⟶ X ↦ α.app (op (I, k))) eIso.hom_inv_id))) x
  have hih : ∀ {k : ℕ} (y : Y.obj (op I)),
      eIso.hom.app (op (I, k)) (eIso.inv.app (op (I, k)) y) = y := fun {k} y ↦
    congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (congrArg (fun α : (pullbackCube ℕ).obj Y ⟶ (pullbackCube ℕ).obj Y ↦ α.app (op (I, k)))
        eIso.inv_hom_id))) y
  refine ⟨fun x₁ x₂ hxy ↦ ?_, fun y ↦ ?_⟩
  · have h1 : eIso.hom.app (op (I, n)) x₁ = eIso.hom.app (op (I, n)) x₂ :=
      (hnat x₁).symm.trans ((congrArg (eIso.hom.app (op (I, m))) hxy).trans (hnat x₂))
    exact (hhi x₁).symm.trans ((congrArg (eIso.inv.app (op (I, n))) h1).trans (hhi x₂))
  · refine ⟨eIso.inv.app (op (I, n)) (eIso.hom.app (op (I, m)) y), ?_⟩
    have h1 : eIso.hom.app (op (I, m))
        (X.map (prodOpHom (𝟙 I) (homOfLE hmn))
          (eIso.inv.app (op (I, n)) (eIso.hom.app (op (I, m)) y))) =
        eIso.hom.app (op (I, m)) y :=
      (hnat _).trans (hih _)
    exact (hhi _).symm.trans ((congrArg (eIso.inv.app (op (I, m))) h1).trans (hhi y))

/-- Section 3.3 (line 969): the interval type `𝕀` is constant with respect to `ω`. -/
theorem intervalTy_isOmegaConstant (Γ : PshCtx.{0, 0, w} CubeOmega) :
    IsOmegaConstant (intervalTy omegaInterval Γ) := by
  intro I m n hmn ρ
  have hid : omegaInterval.carrier.map (prodOpHom (𝟙 I) (homOfLE hmn)) = 𝟙 _ := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext r
    apply ULift.ext
    exact FreeDeMorgan.subst_id r.down
  change Function.Bijective
    (ConcreteCategory.hom (omegaInterval.carrier.map (prodOpHom (𝟙 I) (homOfLE hmn))))
  rw [hid]
  exact Function.bijective_id

/-- Section 3.3 (line 969): for any face `Γ ⊢ φ : 𝔽`, the type `Γ ⊢ [φ]` is constant with
respect to `ω`. -/
theorem isTrueTy_isOmegaConstant {Γ : PshCtx.{0, 0, w} CubeOmega}
    (φ : PshTm Γ (faceTy omegaInterval Γ)) :
    IsOmegaConstant (isTrueTy.{0, 0, w, w₁} φ) := by
  intro I m n hmn ρ
  refine ⟨fun x y _ ↦ ?_, fun y ↦ ?_⟩
  · cases x with | up x' => cases y with | up y' =>
    cases x' with | up hx => cases y' with | up hy => rfl
  · have htop : omegaInterval.faceSieve (φ.eval (elMk (op (I, n)) ρ)) = ⊤ := by
      have hnat : (omegaInterval.faceSieve (φ.eval (elMk (op (I, n)) ρ))).pullback
            ((𝟙 I, homOfLE hmn) : (I, m) ⟶ (I, n)) =
          omegaInterval.faceSieve (φ.eval (elMk (op (I, m))
            (Γ.map (prodOpHom (𝟙 I) (homOfLE hmn)) ρ))) :=
        congrArg Subtype.val (φ.naturality (elHom (prodOpHom (𝟙 I) (homOfLE hmn)) rfl :
          elMk (op (I, n)) ρ ⟶ elMk (op (I, m)) _))
      have hy : omegaInterval.faceSieve (φ.eval (elMk (op (I, m))
          (Γ.map (prodOpHom (𝟙 I) (homOfLE hmn)) ρ))) = ⊤ := y.down.down
      rw [← hnat] at hy
      refine Sieve.ext fun p f ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      let m₁ : ((p.1, 0) : CubeOmega) ⟶ (I, m) := (f.1, homOfLE (Nat.zero_le m))
      let m₂ : ((I, m) : CubeOmega) ⟶ (I, n) := (𝟙 I, homOfLE hmn)
      let m₃ : ((p.1, 0) : CubeOmega) ⟶ (I, n) := (f.1, homOfLE (Nat.zero_le n))
      have hmem : (omegaInterval.faceSieve (φ.eval (elMk (op (I, n)) ρ))).arrows (m₁ ≫ m₂) := by
        have hmem' : ((omegaInterval.faceSieve (φ.eval (elMk (op (I, n)) ρ))).pullback m₂).arrows
            m₁ := by
          rw [hy]; trivial
        exact hmem'
      have hcomp : m₁ ≫ m₂ = m₃ := Prod.ext (Category.comp_id f.1) (Subsingleton.elim _ _)
      rw [hcomp] at hmem
      exact (omegaFace_indep_nat (φ.eval (elMk (op (I, n)) ρ)) f.1 (Nat.zero_le n)
        (leOfHom f.2)).mp hmem
    exact ⟨ULift.up (PLift.up htop), rfl⟩

end OmegaConstant

end Papers.arxiv_1606_05223
