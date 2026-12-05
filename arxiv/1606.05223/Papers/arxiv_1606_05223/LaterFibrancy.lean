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

public import Papers.arxiv_1606_05223.LaterSemantics

/-!
# Commutation of Later with Constant `Π`-Types and Fibrancy of `▷[ξ] A`

This module formalizes the second half of Section 3.3 (lines 971–1051) of Birkedal et al.,
*Guarded Cubical Type Theory: Path Equality for Guarded Recursion* (`arXiv:1606.05223`):
Lemma `lem:type-iso-pi-later-constant`, Corollary `cor:later-pi-and-faces`, and
Lemma `lem:later-preserves-composition`.

## Main definitions

- `liftDelSubstVar`: lifts a delayed substitution `ξ : Γ ⇝ Δ` across an additional variable `x : A`.
- `type_iso_pi_later_constant`: Lemma `lem:type-iso-pi-later-constant` (lines 971–980).
- `later_pi_and_faces`: Corollary `cor:later-pi-and-faces` (lines 982–988).
- `laterCompStruct`: Lemma `lem:later-preserves-composition` (lines 990–1046).

## Main results

- `later_preserves_composition`: every fibrant type `A` yields a fibrant delayed type `▷[ξ] A`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe w w₁

/-- Local De Morgan algebra instance on the product interval `𝕀` over `Cube × ω`. -/
local instance instDeMorganAlgebraLaterFib (X : (Cube × ℕ)ᵒᵖ) :
    DeMorganAlgebra ((productInterval ℕ).carrier.obj X) :=
  (productInterval ℕ).algebra X

/-! ### Helper Combinators on `CubeOmegaᵒᵖ` and `SemDelSubst` -/

section LaterHelpers

private theorem cubeOmegaOpHom_ext {X Y : CubeOmegaᵒᵖ} {f g : X ⟶ Y}
    (h : f.unop.1 = g.unop.1) : f = g :=
  Quiver.Hom.unop_inj (Prod.ext h (Subsingleton.elim _ _))

private theorem comp_eqToHom_hom_id {Γ : PshCtx.{0, 0, w} CubeOmega} {e₁ : Γ.Elements}
    {X : CubeOmegaᵒᵖ} {v₁ v₂ : Γ.obj X} (m : e₁ ⟶ elMk X v₁)
    (h : elMk X v₁ = elMk X v₂) :
    (m ≫ eqToHom h).hom = m.hom :=
  (Functor.Elements.comp_hom m (eqToHom h)).trans
    ((congrArg (m.hom ≫ ·) (el_eqToHom_hom h)).trans (Category.comp_id m.hom))

private theorem eqToHom_comp_hom_id {Γ : PshCtx.{0, 0, w} CubeOmega} {X : CubeOmegaᵒᵖ}
    {v₁ v₂ : Γ.obj X} {e₂ : Γ.Elements} (h : elMk X v₁ = elMk X v₂)
    (m : elMk X v₂ ⟶ e₂) :
    (eqToHom h ≫ m).hom = m.hom :=
  (Functor.Elements.comp_hom (eqToHom h) m).trans
    ((congrArg (· ≫ m.hom) (el_eqToHom_hom h)).trans (Category.id_comp m.hom))

private abbrev stepHom (I : Cube) (m : ℕ) : op (I, m + 1) ⟶ op (I, m) :=
  prodOpHom (𝟙 I) (homOfLE (Nat.le_succ m))

private def downHom {I J : Cube} {m k : ℕ} (f : op (I, m + 1) ⟶ op (J, k + 1)) :
    op (I, m) ⟶ op (J, k) :=
  prodOpHom f.unop.1 (homOfLE (Nat.le_of_succ_le_succ (leOfHom f.unop.2)))

private def upHom {I J : Cube} {m k : ℕ} (f : op (I, m) ⟶ op (J, k)) :
    op (I, m + 1) ⟶ op (J, k + 1) :=
  prodOpHom f.unop.1 (homOfLE (Nat.succ_le_succ (leOfHom f.unop.2)))

private theorem downHom_upHom {I J : Cube} {m k : ℕ} (f : op (I, m) ⟶ op (J, k)) :
    downHom (upHom f) = f :=
  cubeOmegaOpHom_ext rfl

private theorem upHom_downHom {I J : Cube} {m k : ℕ} (f : op (I, m + 1) ⟶ op (J, k + 1)) :
    upHom (downHom f) = f :=
  cubeOmegaOpHom_ext rfl

private theorem upHom_id (I : Cube) (m : ℕ) :
    upHom (𝟙 (op (I, m))) = 𝟙 (op (I, m + 1)) :=
  cubeOmegaOpHom_ext rfl

private theorem upHom_comp {I J K : Cube} {m k l : ℕ}
    (f : op (I, m) ⟶ op (J, k)) (g : op (J, k) ⟶ op (K, l)) :
    upHom f ≫ upHom g = upHom (f ≫ g) :=
  cubeOmegaOpHom_ext rfl

private theorem downHom_comp {I J K : Cube} {m k l : ℕ}
    (f : op (I, m + 1) ⟶ op (J, k + 1)) (g : op (J, k + 1) ⟶ op (K, l + 1)) :
    downHom f ≫ downHom g = downHom (f ≫ g) :=
  cubeOmegaOpHom_ext rfl

private def evalDelSubst {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {I : Cube} {m : ℕ} (ρ : Γ.obj (op (I, m + 1))) :
    Δ.obj (op (I, m)) :=
  ξ.morph.app (op (I, m + 1)) ρ

private theorem evalDelSubst_natural {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {I J : Cube} {m k : ℕ}
    (f : op (I, m + 1) ⟶ op (J, k + 1)) (ρ : Γ.obj (op (I, m + 1))) :
    evalDelSubst ξ (Γ.map f ρ) = Δ.map (downHom f) (evalDelSubst ξ ρ) :=
  NatTrans.naturality_apply ξ.morph f ρ

private theorem evalDelSubst_natural_up {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {I J : Cube} {m k : ℕ}
    (h : op (I, m) ⟶ op (J, k)) (ρ : Γ.obj (op (I, m + 1))) :
    evalDelSubst ξ (Γ.map (upHom h) ρ) = Δ.map h (evalDelSubst ξ ρ) :=
  (evalDelSubst_natural ξ (upHom h) ρ).trans
    (congrArg (fun q ↦ Δ.map q (evalDelSubst ξ ρ)) (downHom_upHom h))

private theorem pi_evalDelSubst {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {I : Cube} {m : ℕ} (ρ : Γ.obj (op (I, m + 1))) :
    π.app (op (I, m)) (evalDelSubst ξ ρ) = Γ.map (stepHom I m) ρ :=
  congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
    (congrArg (fun α : Γ ⟶ laterPsh.obj Γ ↦ α.app (op (I, m + 1))) ξ.comm))) ρ

private theorem pi_map_evalDelSubst {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {I J : Cube} {m k : ℕ}
    (f : op (I, m + 1) ⟶ op (J, k + 1)) (ρ : Γ.obj (op (I, m + 1))) :
    π.app (op (J, k)) (Δ.map (downHom f) (evalDelSubst ξ ρ)) =
      Γ.map (stepHom J k) (Γ.map f ρ) :=
  (congrArg (π.app (op (J, k))) (evalDelSubst_natural ξ f ρ).symm).trans
    (pi_evalDelSubst ξ (Γ.map f ρ))

private theorem pi_map_evalDelSubst_up {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {I J : Cube} {m k : ℕ}
    (h : op (I, m) ⟶ op (J, k)) (ρ : Γ.obj (op (I, m + 1))) :
    π.app (op (J, k)) (Δ.map h (evalDelSubst ξ ρ)) =
      Γ.map (stepHom J k) (Γ.map (upHom h) ρ) :=
  (congrArg (π.app (op (J, k))) (evalDelSubst_natural_up ξ h ρ).symm).trans
    (pi_evalDelSubst ξ (Γ.map (upHom h) ρ))

private def laterToBase {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {A : PshTy.{0, 0, w, w₁} Δ}
    {I : Cube} {m : ℕ} {ρ : Γ.obj (op (I, m + 1))}
    (x : (laterTy ξ A).obj (elMk (op (I, m + 1)) ρ)) :
    A.obj (elMk (op (I, m)) (evalDelSubst ξ ρ)) := x

private def baseToLater {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {A : PshTy.{0, 0, w, w₁} Δ}
    {I : Cube} {m : ℕ} {ρ : Γ.obj (op (I, m + 1))}
    (x : A.obj (elMk (op (I, m)) (evalDelSubst ξ ρ))) :
    (laterTy ξ A).obj (elMk (op (I, m + 1)) ρ) := x

private theorem laterToBase_map {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {A : PshTy.{0, 0, w, w₁} Δ}
    {I J : Cube} {m k : ℕ} {ρ₁ : Γ.obj (op (I, m + 1))} {ρ₂ : Γ.obj (op (J, k + 1))}
    (f : elMk (op (I, m + 1)) ρ₁ ⟶ elMk (op (J, k + 1)) ρ₂)
    (x : (laterTy ξ A).obj (elMk (op (I, m + 1)) ρ₁)) :
    laterToBase ξ ((laterTy ξ A).map f x) =
      A.map (elHom (downHom f.hom)
        ((evalDelSubst_natural ξ f.hom ρ₁).symm.trans
          (congrArg (evalDelSubst ξ) f.map_val))) (laterToBase ξ x) := rfl

private def shiftI {I : Cube} {m k : ℕ}
    (r : omegaInterval.carrier.obj (op (I, m))) :
    omegaInterval.carrier.obj (op (I, k)) := r

private theorem shiftI_map {I J : Cube} {m k : ℕ}
    (g : op (I, m) ⟶ op (J, k))
    (r : omegaInterval.carrier.obj (op (I, m))) :
    omegaInterval.carrier.map (upHom g) (shiftI (k := m + 1) r) =
      shiftI (k := k + 1) (omegaInterval.carrier.map g r) := rfl

end LaterHelpers

/-! ### Lemma `lem:type-iso-pi-later-constant` & Corollary (Lines 971–988) -/

section LaterPiIso

/-- Lifting a delayed substitution `ξ : Γ ⇝ Δ` across an additional variable `x : A`
(used in Lemma `lem:type-iso-pi-later-constant`). -/
def liftDelSubstVar {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    (A : PshTy.{0, 0, w, w} Γ) :
    SemDelSubst (extCtx Γ A) (extCtx Δ (substTy π A)) (liftSubst π A) where
  morph :=
    { app := fun X ↦
        match X with
        | op (_, 0) => TypeCat.ofHom fun _ ↦ PUnit.unit
        | op (I, m + 1) => TypeCat.ofHom fun ⟨ρ, a⟩ ↦
            extPair (substTy π A) (evalDelSubst ξ ρ)
              (A.map (elHom (stepHom I m) (pi_evalDelSubst ξ ρ).symm :
                elMk (op (I, m + 1)) ρ ⟶
                  π.mapElements.obj (elMk (op (I, m)) (evalDelSubst ξ ρ))) a)
      naturality := fun {X Y} f ↦
        match X, Y, f with
        | _, op (_, 0), _ => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
        | op (_, 0), op (_, k + 1), f => absurd (leOfHom f.unop.2) (Nat.not_succ_le_zero k)
        | op (I, m + 1), op (J, k + 1), f =>
          TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨ρ, a⟩ ↦ by
            have hξ : evalDelSubst ξ (Γ.map f ρ) = Δ.map (downHom f) (evalDelSubst ξ ρ) :=
              evalDelSubst_natural ξ f ρ
            refine Sigma.ext hξ ?_
            have hE : π.mapElements.obj (elMk (op (J, k)) (evalDelSubst ξ (Γ.map f ρ))) =
                π.mapElements.obj (elMk (op (J, k)) (Δ.map (downHom f) (evalDelSubst ξ ρ))) :=
              congrArg π.mapElements.obj (el_ext_rfl hξ)
            refine heq_of_map_eqToHom A hE ?_
            refine ((map_comp_apply A _ _ _).symm.trans
              ((map_comp_apply A _ _ _).symm.trans ?_)).trans (map_comp_apply A _ _ _)
            refine map_eq_of_hom_eq A ?_ a
            let m1 : elMk (op (I, m + 1)) ρ ⟶ elMk (op (J, k + 1)) (Γ.map f ρ) := elHom f rfl
            let m2 : elMk (op (J, k + 1)) (Γ.map f ρ) ⟶
                π.mapElements.obj (elMk (op (J, k)) (evalDelSubst ξ (Γ.map f ρ))) :=
              elHom (stepHom J k) (pi_evalDelSubst ξ (Γ.map f ρ)).symm
            have hL : (m1 ≫ m2 ≫ eqToHom hE).hom = f ≫ stepHom J k :=
              (Functor.Elements.comp_hom m1 (m2 ≫ eqToHom hE)).trans
                (congrArg (m1.hom ≫ ·) (comp_eqToHom_hom_id m2 hE))
            exact cubeOmegaOpHom_ext ((congrArg (fun q : op (I, m + 1) ⟶ op (J, k) ↦ q.unop.1)
              hL).trans (by change (𝟙 J ≫ f.unop.1 : J ⟶ I) = (f.unop.1 ≫ 𝟙 I); simp)) }
  comm := NatTrans.ext <| funext fun X ↦
    match X with
    | op (_, 0) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
    | op (I, m + 1) => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨ρ, a⟩ ↦ by
      have hπ := pi_evalDelSubst ξ ρ
      refine Sigma.ext hπ ?_
      have hE : elMk (op (I, m)) (π.app (op (I, m)) (evalDelSubst ξ ρ)) =
          elMk (op (I, m)) (Γ.map (stepHom I m) ρ) := el_ext_rfl hπ
      refine heq_of_map_eqToHom A hE ?_
      refine (map_comp_apply A _ _ _).symm.trans ?_
      refine map_eq_of_hom_eq A ?_ a
      have hL := comp_eqToHom_hom_id
        (elHom (stepHom I m) (pi_evalDelSubst ξ ρ).symm :
          elMk (op (I, m + 1)) ρ ⟶ elMk (op (I, m)) (π.app (op (I, m)) (evalDelSubst ξ ρ))) hE
      exact cubeOmegaOpHom_ext (congrArg (fun q : op (I, m + 1) ⟶ op (I, m) ↦ q.unop.1) hL)

private theorem liftDelSubstVar_eval {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) {I : Cube} {m : ℕ}
    (ρ : Γ.obj (op (I, m + 1))) (a : A.obj (elMk (op (I, m + 1)) ρ)) :
    evalDelSubst (liftDelSubstVar ξ A) (extPair A ρ a) =
      extPair (substTy π A) (evalDelSubst ξ ρ)
        (A.map (elHom (stepHom I m) (pi_evalDelSubst ξ ρ).symm :
          elMk (op (I, m + 1)) ρ ⟶
            π.mapElements.obj (elMk (op (I, m)) (evalDelSubst ξ ρ))) a) := by
  rfl

private def laterPiHomApp {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A)))
    {I J : Cube} {m k : ℕ} {ρ : Γ.obj (op (I, m + 1))}
    (f : (piTy (substTy π A) Bty).obj (elMk (op (I, m)) (evalDelSubst ξ ρ)))
    (h : op (I, m + 1) ⟶ op (J, k + 1))
    (a : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) h)) :
    Bty.obj (elMk (op (J, k)) (evalDelSubst (liftDelSubstVar ξ A)
      (extPair A (Γ.map h ρ) a))) :=
  let eΔ : Δ.Elements := elMk (op (I, m)) (evalDelSubst ξ ρ)
  let h' : op (I, m) ⟶ op (J, k) := downHom h
  let a' : (substTy π A).obj (elemRestrict eΔ h') :=
    A.map (elHom (stepHom J k) (pi_map_evalDelSubst ξ h ρ).symm :
      elemRestrict (elMk (op (I, m + 1)) ρ) h ⟶ π.mapElements.obj (elemRestrict eΔ h')) a
  let mB : extEl (op (J, k)) (Δ.map h' eΔ.val) a' ⟶
      elMk (op (J, k)) (evalDelSubst (liftDelSubstVar ξ A) (extPair A (Γ.map h ρ) a)) :=
    elHom (𝟙 (op (J, k))) (by
      have h1 : Δ.map (𝟙 (op (J, k))) (Δ.map h' eΔ.val) = evalDelSubst ξ (Γ.map h ρ) :=
        (map_id_apply Δ _).trans (evalDelSubst_natural ξ h ρ).symm
      refine Sigma.ext h1 ?_
      have hE : π.mapElements.obj (elMk (op (J, k)) (Δ.map (𝟙 (op (J, k))) (Δ.map h' eΔ.val))) =
          π.mapElements.obj (elMk (op (J, k)) (evalDelSubst ξ (Γ.map h ρ))) :=
        congrArg π.mapElements.obj (el_ext_rfl h1)
      refine heq_of_map_eqToHom A hE ?_
      refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)
      refine map_eq_of_hom_eq A ?_ a
      refine cubeOmegaOpHom_ext ?_
      rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, el_eqToHom_hom hE]
      simp)
  Bty.map mB (f.app h' a')

private def laterPiHomElem {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A))) :
    ∀ (e : Γ.Elements), (laterTy ξ (piTy (substTy π A) Bty)).obj e →
      (piTy A (laterTy (liftDelSubstVar ξ A) Bty)).obj e
  | { obj := op (_, 0), val := _ }, _ =>
    { app := fun {Y} h _ ↦
        match Y, h with
        | op (_, 0), _ => PUnit.unit
        | op (_, k + 1), h => absurd (leOfHom h.unop.2) (Nat.not_succ_le_zero k)
      natural := fun {Y Z} h g _ ↦ by
        cases Y with | op q => cases q with | mk J k =>
        cases Z with | op r => cases r with | mk K l =>
        cases l with
        | zero => rfl
        | succ l' =>
          cases k with
          | zero => exact absurd (leOfHom g.unop.2) (Nat.not_succ_le_zero l')
          | succ k' => exact absurd (leOfHom h.unop.2) (Nat.not_succ_le_zero k') }
  | { obj := op (I, m + 1), val := ρ }, f =>
    { app := fun {Y} h a ↦
        match Y, h, a with
        | op (_, 0), _, _ => PUnit.unit
        | op (J, k + 1), h, a => baseToLater (liftDelSubstVar ξ A) (laterPiHomApp ξ A Bty f h a)
      natural := fun {Y Z} h g a ↦ by
        cases Y with | op q => cases q with | mk J k =>
        cases Z with | op r => cases r with | mk K l =>
        cases l with
        | zero => rfl
        | succ l' =>
          cases k with
          | zero => exact absurd (leOfHom g.unop.2) (Nat.not_succ_le_zero l')
          | succ k' =>
            let eΔ : Δ.Elements := elMk (op (I, m)) (evalDelSubst ξ ρ)
            let h' : op (I, m) ⟶ op (J, k') := downHom h
            let g' : op (J, k') ⟶ op (K, l') := downHom g
            have hhg : h' ≫ g' = downHom (h ≫ g) := downHom_comp h g
            have he : ∀ (eTgt : (extCtx Δ (substTy π A)).Elements)
                (q₁ q₂ : op (I, m) ⟶ op (K, l')) (hq : q₁ = q₂)
                (a₁ : (substTy π A).obj (elemRestrict eΔ q₁))
                (a₂ : (substTy π A).obj (elemRestrict eΔ q₂)) (ha : HEq a₁ a₂)
                (m₁ : extEl (op (K, l')) (Δ.map q₁ eΔ.val) a₁ ⟶ eTgt)
                (m₂ : extEl (op (K, l')) (Δ.map q₂ eΔ.val) a₂ ⟶ eTgt) (hm : m₁.hom = m₂.hom),
                Bty.map m₁ (f.app q₁ a₁) = Bty.map m₂ (f.app q₂ a₂) := by
              rintro eTgt q₁ _ rfl a₁ _ rfl m₁ m₂ hm
              exact congrArg (fun m ↦ Bty.map m (f.app q₁ a₁)) (Functor.Elements.Hom.ext hm)
            have hfnat := f.natural h' g'
            let a₁' : (substTy π A).obj (elemRestrict eΔ (h' ≫ g')) :=
              (substTy π A).map (homRestrictComp eΔ h' g')
                (A.map (elHom (stepHom J k') (pi_map_evalDelSubst ξ h ρ).symm :
                  elemRestrict (elMk (op (I, m + 1)) ρ) h ⟶
                    π.mapElements.obj (elemRestrict eΔ h')) a)
            let m₁' : extEl (op (K, l')) (Δ.map (h' ≫ g') eΔ.val) a₁' ⟶
                elMk (op (K, l')) (evalDelSubst (liftDelSubstVar ξ A)
                  (extPair A (Γ.map (h ≫ g) ρ)
                    (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) h g) a))) :=
              elHom (𝟙 (op (K, l'))) (by
                have h1 : Δ.map (𝟙 (op (K, l'))) (Δ.map (h' ≫ g') eΔ.val) =
                    evalDelSubst ξ (Γ.map (h ≫ g) ρ) := by
                  rw [map_id_apply, hhg]; exact (evalDelSubst_natural ξ (h ≫ g) ρ).symm
                refine Sigma.ext h1 ?_
                have hE : π.mapElements.obj (elMk (op (K, l')) (Δ.map (𝟙 (op (K, l')))
                      (Δ.map (h' ≫ g') eΔ.val))) =
                    π.mapElements.obj (elMk (op (K, l')) (evalDelSubst ξ (Γ.map (h ≫ g) ρ))) :=
                  congrArg π.mapElements.obj (el_ext_rfl h1)
                refine heq_of_map_eqToHom A hE ?_
                refine ((map_comp_apply A _ _ _).symm.trans
                  ((map_comp_apply A _ _ _).symm.trans
                    ((map_comp_apply A _ _ _).symm.trans ?_))).trans (map_comp_apply A _ _ _)
                refine map_eq_of_hom_eq A ?_ a
                refine cubeOmegaOpHom_ext ?_
                let s1 : elemRestrict (elMk (op (I, m + 1)) ρ) h ⟶
                    π.mapElements.obj (elemRestrict eΔ h') :=
                  elHom (stepHom J k') (pi_map_evalDelSubst ξ h ρ).symm
                let s2 := π.mapElements.map (homRestrictComp eΔ h' g')
                let s3 := π.mapElements.map (elHom (𝟙 (op (K, l'))) rfl :
                  elemRestrict eΔ (h' ≫ g') ⟶
                    elMk (op (K, l')) (Δ.map (𝟙 (op (K, l'))) (Δ.map (h' ≫ g') eΔ.val)))
                have hL : (s1 ≫ s2 ≫ s3 ≫ eqToHom hE).hom =
                    stepHom J k' ≫ g' ≫ 𝟙 (op (K, l')) :=
                  (Functor.Elements.comp_hom s1 _).trans (congrArg (s1.hom ≫ ·)
                    ((Functor.Elements.comp_hom s2 _).trans (congrArg (s2.hom ≫ ·)
                      (comp_eqToHom_hom_id s3 hE))))
                exact (congrArg (fun q : op (J, k' + 1) ⟶ op (K, l') ↦ q.unop.1) hL).trans (by
                  change (((𝟙 K ≫ g.unop.1) ≫ 𝟙 J) : K ⟶ J) = (𝟙 K ≫ g.unop.1)
                  simp))
            refine (?_ : _ = Bty.map m₁' (f.app (h' ≫ g') a₁')).trans ?_
            · refine (map_comp_apply Bty _ _ _).symm.trans ?_
              refine (?_ : _ = Bty.map m₁'
                  (Bty.map (extHomRestrictComp eΔ h' g'
                    (A.map (elHom (stepHom J k') (pi_map_evalDelSubst ξ h ρ).symm :
                      elemRestrict (elMk (op (I, m + 1)) ρ) h ⟶
                        π.mapElements.obj (elemRestrict eΔ h')) a)) (f.app h' _))).trans
                (congrArg (Bty.map m₁') (hfnat _))
              refine (?_ : _ = _).trans (map_comp_apply Bty _ _ _)
              refine map_eq_of_hom_eq Bty ?_ _
              exact cubeOmegaOpHom_ext
                ((Category.comp_id g.unop.1).trans (Category.id_comp g.unop.1).symm)
            · refine he _ (h' ≫ g') (downHom (h ≫ g)) hhg a₁' _ ?_ m₁' _ rfl
              have hE : π.mapElements.obj (elemRestrict eΔ (h' ≫ g')) =
                  π.mapElements.obj (elemRestrict eΔ (downHom (h ≫ g))) :=
                congrArg (fun q ↦ π.mapElements.obj (elemRestrict eΔ q)) hhg
              refine heq_of_map_eqToHom A hE ?_
              refine ((map_comp_apply A _ _ _).symm.trans
                ((map_comp_apply A _ _ _).symm.trans ?_)).trans (map_comp_apply A _ _ _)
              refine map_eq_of_hom_eq A ?_ a
              refine cubeOmegaOpHom_ext ?_
              let s1 : elemRestrict (elMk (op (I, m + 1)) ρ) h ⟶
                  π.mapElements.obj (elemRestrict eΔ h') :=
                elHom (stepHom J k') (pi_map_evalDelSubst ξ h ρ).symm
              let s2 := π.mapElements.map (homRestrictComp eΔ h' g')
              have hL : (s1 ≫ s2 ≫ eqToHom hE).hom = stepHom J k' ≫ g' :=
                (Functor.Elements.comp_hom s1 _).trans (congrArg (s1.hom ≫ ·)
                  (comp_eqToHom_hom_id s2 hE))
              exact (congrArg (fun q : op (J, k' + 1) ⟶ op (K, l') ↦ q.unop.1) hL).trans (by
                change (g.unop.1 ≫ 𝟙 J : K ⟶ J) = (𝟙 K ≫ g.unop.1)
                simp) }

private def laterPiHom {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A))) :
    laterTy ξ (piTy (substTy π A) Bty) ⟶ piTy A (laterTy (liftDelSubstVar ξ A) Bty) where
  app e := TypeCat.ofHom (laterPiHomElem ξ A Bty e)
  naturality {e₁ e₂} k := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun f ↦ by
    apply PiElem.ext
    funext Z g a
    cases e₁ with | @mk X₁ ρ₁ => cases X₁ with | op p₁ => cases p₁ with | mk I n =>
    cases e₂ with | @mk X₂ ρ₂ => cases X₂ with | op p₂ => cases p₂ with | mk J m =>
    cases Z with | op q => cases q with | mk K l =>
    cases l with
    | zero => rfl
    | succ l' =>
      cases m with
      | zero => exact absurd (leOfHom g.unop.2) (Nat.not_succ_le_zero l')
      | succ m' =>
        cases n with
        | zero => exact absurd (leOfHom k.hom.unop.2) (Nat.not_succ_le_zero m')
        | succ n' =>
          let eΔ₁ : Δ.Elements := elMk (op (I, n')) (evalDelSubst ξ ρ₁)
          let k' : op (I, n') ⟶ op (J, m') := downHom k.hom
          let g' : op (J, m') ⟶ op (K, l') := downHom g
          have hkg : k' ≫ g' = downHom (k.hom ≫ g) := downHom_comp k.hom g
          have he : ∀ (eTgt : (extCtx Δ (substTy π A)).Elements)
              (q₁ q₂ : op (I, n') ⟶ op (K, l')) (hq : q₁ = q₂)
              (a₁ : (substTy π A).obj (elemRestrict eΔ₁ q₁))
              (a₂ : (substTy π A).obj (elemRestrict eΔ₁ q₂)) (ha : HEq a₁ a₂)
              (m₁ : extEl (op (K, l')) (Δ.map q₁ eΔ₁.val) a₁ ⟶ eTgt)
              (m₂ : extEl (op (K, l')) (Δ.map q₂ eΔ₁.val) a₂ ⟶ eTgt) (hm : m₁.hom = m₂.hom),
              Bty.map m₁ (f.app q₁ a₁) = Bty.map m₂ (f.app q₂ a₂) := by
            rintro eTgt q₁ _ rfl a₁ _ rfl m₁ m₂ hm
            exact congrArg (fun m ↦ Bty.map m (f.app q₁ a₁)) (Functor.Elements.Hom.ext hm)
          refine ((map_comp_apply Bty _ _ _).symm.trans ?_).trans (map_comp_apply Bty _ _ _)
          refine he _ (k' ≫ g') (downHom (k.hom ≫ g)) hkg _ _ ?_ _ _ (cubeOmegaOpHom_ext (by
            change (𝟙 K ≫ 𝟙 K : K ⟶ K) = (𝟙 K ≫ 𝟙 K)
            rfl))
          have hE : π.mapElements.obj (elemRestrict eΔ₁ (k' ≫ g')) =
              π.mapElements.obj (elemRestrict eΔ₁ (downHom (k.hom ≫ g))) :=
            congrArg (fun q ↦ π.mapElements.obj (elemRestrict eΔ₁ q)) hkg
          refine heq_of_map_eqToHom A hE ?_
          refine ((map_comp_apply A _ _ _).symm.trans
            ((map_comp_apply A _ _ _).symm.trans ?_)).trans (map_comp_apply A _ _ _)
          refine map_eq_of_hom_eq A ?_ a
          exact cubeOmegaOpHom_ext (by
            change (((𝟙 K ≫ 𝟙 K) ≫ 𝟙 K) : K ⟶ K) = (𝟙 K ≫ 𝟙 K)
            simp)

private noncomputable def liftConstArg {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    {I J : Cube} {m k : ℕ} (ρ : Γ.obj (op (I, m + 1))) (h : op (I, m) ⟶ op (J, k))
    (a : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) h)) :
    A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h)) :=
  let eqv := Equiv.ofBijective _ (hA J k (k + 1) (Nat.le_succ k) (Γ.map (upHom h) ρ))
  eqv.symm (A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ))) a)

private theorem liftConstArg_step {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    {I J : Cube} {m k : ℕ} (ρ : Γ.obj (op (I, m + 1))) (h : op (I, m) ⟶ op (J, k))
    (a : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) h)) :
    A.map (elHom (stepHom J k) rfl :
      elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h) ⟶
        elMk (op (J, k)) (Γ.map (stepHom J k) (Γ.map (upHom h) ρ)))
      (liftConstArg ξ A hA ρ h a) =
      A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ))) a :=
  (Equiv.ofBijective _ (hA J k (k + 1) (Nat.le_succ k) (Γ.map (upHom h) ρ))).apply_symm_apply _

private noncomputable def laterPiInvApp {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A)))
    {I J : Cube} {m k : ℕ} {ρ : Γ.obj (op (I, m + 1))}
    (g : (piTy A (laterTy (liftDelSubstVar ξ A) Bty)).obj (elMk (op (I, m + 1)) ρ))
    (h : op (I, m) ⟶ op (J, k))
    (a : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) h)) :
    Bty.obj (extEl (op (J, k)) (Δ.map h (evalDelSubst ξ ρ)) a) :=
  let a_up := liftConstArg ξ A hA ρ h a
  let mB : elMk (op (J, k)) (evalDelSubst (liftDelSubstVar ξ A)
      (extPair A (Γ.map (upHom h) ρ) a_up)) ⟶
      extEl (op (J, k)) (Δ.map h (evalDelSubst ξ ρ)) a :=
    elHom (𝟙 (op (J, k))) (by
      have h1 : Δ.map (𝟙 (op (J, k))) (evalDelSubst ξ (Γ.map (upHom h) ρ)) =
          Δ.map h (evalDelSubst ξ ρ) :=
        (map_id_apply Δ _).trans (evalDelSubst_natural_up ξ h ρ)
      refine Sigma.ext h1 ?_
      have hE : π.mapElements.obj (elMk (op (J, k))
            (Δ.map (𝟙 (op (J, k))) (evalDelSubst ξ (Γ.map (upHom h) ρ)))) =
          π.mapElements.obj (elMk (op (J, k)) (Δ.map h (evalDelSubst ξ ρ))) :=
        congrArg π.mapElements.obj (el_ext_rfl h1)
      refine heq_of_map_eqToHom A hE ?_
      have hsym := liftConstArg_step ξ A hA ρ h a
      have hcast : A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ).symm))
          (A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ))) a) = a := by
        rw [← map_comp_apply A, eqToHom_trans, eqToHom_refl, map_id_apply]
      rw [← hcast, ← hsym]
      refine ((map_comp_apply A _ _ _).symm.trans
        ((map_comp_apply A _ _ _).symm.trans ?_)).trans (map_comp_apply A _ _ _)
      refine map_eq_of_hom_eq A ?_ a_up
      let m1 : elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h) ⟶
          π.mapElements.obj (elMk (op (J, k)) (evalDelSubst ξ (Γ.map (upHom h) ρ))) :=
        elHom (stepHom J k) (pi_evalDelSubst ξ (Γ.map (upHom h) ρ)).symm
      let m2 : π.mapElements.obj (elMk (op (J, k)) (evalDelSubst ξ (Γ.map (upHom h) ρ))) ⟶
          π.mapElements.obj (elMk (op (J, k))
            (Δ.map (𝟙 (op (J, k))) (evalDelSubst ξ (Γ.map (upHom h) ρ)))) :=
        π.mapElements.map (elHom (𝟙 (op (J, k))) rfl)
      have hL : (m1 ≫ m2 ≫ eqToHom hE).hom = stepHom J k ≫ 𝟙 (op (J, k)) :=
        (Functor.Elements.comp_hom m1 (m2 ≫ eqToHom hE)).trans
          (congrArg (m1.hom ≫ ·) (comp_eqToHom_hom_id m2 hE))
      have hR : ((elHom (stepHom J k) rfl :
            elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h) ⟶
              elMk (op (J, k)) (Γ.map (stepHom J k) (Γ.map (upHom h) ρ))) ≫
          eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ).symm)).hom = stepHom J k :=
        comp_eqToHom_hom_id _ (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ).symm)
      exact cubeOmegaOpHom_ext ((congrArg (fun q : op (J, k + 1) ⟶ op (J, k) ↦ q.unop.1) hL).trans
        ((Category.id_comp (𝟙 J)).trans
          (congrArg (fun q : op (J, k + 1) ⟶ op (J, k) ↦ q.unop.1) hR).symm)))
  Bty.map mB (laterToBase (liftDelSubstVar ξ A) (g.app (upHom h) a_up))

private theorem liftConstArg_natural {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    {I J K : Cube} {m j l : ℕ} (ρ : Γ.obj (op (I, m + 1)))
    (h : op (I, m) ⟶ op (J, j)) (k : op (J, j) ⟶ op (K, l))
    (a : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) h)) :
    HEq (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k))
          (liftConstArg ξ A hA ρ h a))
      (liftConstArg ξ A hA ρ (h ≫ k)
        ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a)) := by
  have hhk : upHom h ≫ upHom k = upHom (h ≫ k) := upHom_comp h k
  have hE : elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h ≫ upHom k) =
      elemRestrict (elMk (op (I, m + 1)) ρ) (upHom (h ≫ k)) :=
    congrArg (elemRestrict (elMk (op (I, m + 1)) ρ)) hhk
  refine heq_of_map_eqToHom A hE ?_
  apply (hA K l (l + 1) (Nat.le_succ l) (Γ.map (upHom (h ≫ k)) ρ)).1
  rw [liftConstArg_step ξ A hA ρ (h ≫ k)]
  have hΓ : Γ.map k (Γ.map (stepHom J j) (Γ.map (upHom h) ρ)) =
      Γ.map (stepHom K l) (Γ.map (upHom (h ≫ k)) ρ) := by
    rw [← map_comp_apply Γ, ← map_comp_apply Γ, ← map_comp_apply Γ]
    exact congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
      (congrArg Γ.map (cubeOmegaOpHom_ext (by
        change ((k.unop.1 ≫ 𝟙 J) ≫ h.unop.1 : K ⟶ I) = (𝟙 K ≫ (k.unop.1 ≫ h.unop.1))
        simp))))) ρ
  have hnatA :
      A.map (elHom (stepHom K l) rfl :
          elMk (op (K, l + 1)) (Γ.map (upHom (h ≫ k)) ρ) ⟶
            elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom (h ≫ k)) ρ)))
        (A.map (eqToHom hE)
          (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k))
            (liftConstArg ξ A hA ρ h a))) =
      A.map (elHom k hΓ :
          elMk (op (J, j)) (Γ.map (stepHom J j) (Γ.map (upHom h) ρ)) ⟶
            elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom (h ≫ k)) ρ)))
        (A.map (elHom (stepHom J j) rfl :
            elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h) ⟶
              elMk (op (J, j)) (Γ.map (stepHom J j) (Γ.map (upHom h) ρ)))
          (liftConstArg ξ A hA ρ h a)) := by
    refine ((map_comp_apply A _ _ _).symm.trans
      ((map_comp_apply A _ _ _).symm.trans ?_)).trans (map_comp_apply A _ _ _)
    refine map_eq_of_hom_eq A ?_ (liftConstArg ξ A hA ρ h a)
    refine cubeOmegaOpHom_ext ?_
    rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, Functor.Elements.comp_hom,
      el_eqToHom_hom hE]
    change ((𝟙 K ≫ 𝟙 K) ≫ k.unop.1 : K ⟶ J) = (k.unop.1 ≫ 𝟙 J)
    simp
  rw [hnatA, liftConstArg_step ξ A hA ρ h a]
  refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
  refine map_eq_of_hom_eq A ?_ a
  refine cubeOmegaOpHom_ext ?_
  rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, el_eqToHom_hom, el_eqToHom_hom]
  change (eqToHom _ ≫ k).unop.1 = (k ≫ eqToHom _).unop.1
  simp

private theorem laterPiInvMidHom_eq_hcast {Γ : PshCtx.{0, 0, w} CubeOmega}
    (A : PshTy.{0, 0, w, w} Γ) {e₁ e₂ : Γ.Elements} (h : e₁ = e₂) (b : A.obj e₁) :
    A.map (eqToHom h.symm) (A.map (eqToHom h) b) = b := by
  subst h
  rw [eqToHom_refl, map_id_apply, map_id_apply]

private theorem laterPiInvMidHom_eq_snd {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ)
    {I K : Cube} {m l : ℕ} (ρ : Γ.obj (op (I, m + 1)))
    (q : op (I, m) ⟶ op (K, l))
    (b : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) q))
    (x : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) (upHom q)))
    (hsym : A.map (elHom (stepHom K l) rfl :
        elemRestrict (elMk (op (I, m + 1)) ρ) (upHom q) ⟶
          elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom q) ρ))) x =
      A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ q ρ))) b) :
    let h1 : evalDelSubst ξ (Γ.map (upHom q) ρ) = Δ.map q (evalDelSubst ξ ρ) :=
      evalDelSubst_natural_up ξ q ρ
    let hE : π.mapElements.obj (elMk (op (K, l)) (evalDelSubst ξ (Γ.map (upHom q) ρ))) =
        π.mapElements.obj (elMk (op (K, l)) (Δ.map q (evalDelSubst ξ ρ))) :=
      congrArg π.mapElements.obj (el_ext_rfl h1)
    A.map (eqToHom hE)
        (A.map (elHom (stepHom K l) (pi_evalDelSubst ξ (Γ.map (upHom q) ρ)).symm :
          elMk (op (K, l + 1)) (Γ.map (upHom q) ρ) ⟶
            π.mapElements.obj (elMk (op (K, l)) (evalDelSubst ξ (Γ.map (upHom q) ρ)))) x) =
      b := by
  intro h1 hE
  let m1 : elMk (op (K, l + 1)) (Γ.map (upHom q) ρ) ⟶
      π.mapElements.obj (elMk (op (K, l)) (evalDelSubst ξ (Γ.map (upHom q) ρ))) :=
    elHom (stepHom K l) (pi_evalDelSubst ξ (Γ.map (upHom q) ρ)).symm
  let r2 : elMk (op (K, l + 1)) (Γ.map (upHom q) ρ) ⟶
      elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom q) ρ)) :=
    elHom (stepHom K l) rfl
  let hp : π.mapElements.obj (elMk (op (K, l)) (Δ.map q (evalDelSubst ξ ρ))) =
      elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom q) ρ)) :=
    el_ext_rfl (pi_map_evalDelSubst_up ξ q ρ)
  have hrhs : A.map (eqToHom hp.symm) (A.map r2 x) = b :=
    (congrArg (A.map (eqToHom hp.symm)) hsym).trans (laterPiInvMidHom_eq_hcast A hp b)
  refine Eq.trans ?_ hrhs
  refine ((map_comp_apply A m1 (eqToHom hE) x).symm.trans ?_).trans
    (map_comp_apply A r2 (eqToHom hp.symm) x)
  refine map_eq_of_hom_eq A ?_ x
  exact (comp_eqToHom_hom_id m1 hE).trans (comp_eqToHom_hom_id r2 hp.symm).symm

private theorem laterPiInvMidHom_eq_aux {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ)
    {I K : Cube} {m l : ℕ} (ρ : Γ.obj (op (I, m + 1)))
    (q : op (I, m) ⟶ op (K, l))
    (b : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) q))
    (x : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) (upHom q)))
    (hsym : A.map (elHom (stepHom K l) rfl :
        elemRestrict (elMk (op (I, m + 1)) ρ) (upHom q) ⟶
          elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom q) ρ))) x =
      A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ q ρ))) b) :
    (extCtx Δ (substTy π A)).map (𝟙 (op (K, l)))
        (evalDelSubst (liftDelSubstVar ξ A) (extPair A (Γ.map (upHom q) ρ) x)) =
      extPair (substTy π A) (Δ.map q (evalDelSubst ξ ρ)) b :=
  (map_id_apply (extCtx Δ (substTy π A)) _).trans
    ((liftDelSubstVar_eval ξ A (Γ.map (upHom q) ρ) x).trans
      (Sigma.ext (evalDelSubst_natural_up ξ q ρ)
        (heq_of_map_eqToHom A
          (congrArg π.mapElements.obj (el_ext_rfl (evalDelSubst_natural_up ξ q ρ)))
          (laterPiInvMidHom_eq_snd ξ A ρ q b x hsym))))

private theorem laterPiInvMidHom_eq {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ)
    {I J K : Cube} {m j l : ℕ} (ρ : Γ.obj (op (I, m + 1)))
    (h : op (I, m) ⟶ op (J, j)) (k : op (J, j) ⟶ op (K, l))
    (a : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) h))
    (a_up₁ : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h)))
    (a_up₂ : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) (upHom (h ≫ k))))
    (ha_eq : HEq (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k)) a_up₁)
      a_up₂)
    (hsym₂ : A.map (elHom (stepHom K l) rfl :
        elemRestrict (elMk (op (I, m + 1)) ρ) (upHom (h ≫ k)) ⟶
          elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom (h ≫ k)) ρ))) a_up₂ =
      A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ (h ≫ k) ρ)))
        ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a)) :
    (extCtx Δ (substTy π A)).map (𝟙 (op (K, l)))
        (evalDelSubst (liftDelSubstVar ξ A)
          (extPair A (Γ.map (upHom h ≫ upHom k) ρ)
            (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k)) a_up₁))) =
      extPair (substTy π A) (Δ.map (h ≫ k) (evalDelSubst ξ ρ))
        ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a) := by
  have hgen : ∀ (f₁ f₂ : op (I, m + 1) ⟶ op (K, l + 1)) (hf : f₁ = f₂)
      (x₁ : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) f₁))
      (x₂ : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) f₂)) (hx : HEq x₁ x₂),
      (extCtx Δ (substTy π A)).map (𝟙 (op (K, l)))
          (evalDelSubst (liftDelSubstVar ξ A) (extPair A (Γ.map f₂ ρ) x₂)) =
        extPair (substTy π A) (Δ.map (h ≫ k) (evalDelSubst ξ ρ))
          ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a) →
      (extCtx Δ (substTy π A)).map (𝟙 (op (K, l)))
          (evalDelSubst (liftDelSubstVar ξ A) (extPair A (Γ.map f₁ ρ) x₁)) =
        extPair (substTy π A) (Δ.map (h ≫ k) (evalDelSubst ξ ρ))
          ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a) := by
    rintro f₁ _ rfl x₁ _ rfl hmain; exact hmain
  exact hgen (upHom h ≫ upHom k) (upHom (h ≫ k)) (upHom_comp h k) _ a_up₂ ha_eq
    (laterPiInvMidHom_eq_aux ξ A ρ (h ≫ k)
      ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a)
      a_up₂ hsym₂)

private noncomputable def laterPiInvMidHom {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    {I J K : Cube} {m j l : ℕ} (ρ : Γ.obj (op (I, m + 1)))
    (h : op (I, m) ⟶ op (J, j)) (k : op (J, j) ⟶ op (K, l))
    (a : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) h)) :
    elMk (op (K, l)) (evalDelSubst (liftDelSubstVar ξ A)
      (extPair A (Γ.map (upHom h ≫ upHom k) ρ)
        (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k))
          (liftConstArg ξ A hA ρ h a)))) ⟶
    extEl (op (K, l)) (Δ.map (h ≫ k) (evalDelSubst ξ ρ))
      ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a) :=
  elHom (𝟙 (op (K, l)))
    (laterPiInvMidHom_eq ξ A ρ h k a
      (liftConstArg ξ A hA ρ h a)
      (liftConstArg ξ A hA ρ (h ≫ k)
        ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a))
      (liftConstArg_natural ξ A hA ρ h k a)
      (liftConstArg_step ξ A hA ρ (h ≫ k)
        ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a)))

private theorem laterPiInvApp_natural {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A)))
    {I J K : Cube} {m j l : ℕ} {ρ : Γ.obj (op (I, m + 1))}
    (g : (piTy A (laterTy (liftDelSubstVar ξ A) Bty)).obj (elMk (op (I, m + 1)) ρ))
    (h : op (I, m) ⟶ op (J, j)) (k : op (J, j) ⟶ op (K, l))
    (a : (substTy π A).obj (elemRestrict (elMk (op (I, m)) (evalDelSubst ξ ρ)) h)) :
    Bty.map (extHomRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k a)
        (laterPiInvApp ξ A hA Bty g h a) =
      laterPiInvApp ξ A hA Bty g (h ≫ k)
        ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a) := by
  let a_up₁ := liftConstArg ξ A hA ρ h a
  let a_up₂ := liftConstArg ξ A hA ρ (h ≫ k)
    ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a)
  have hhk : upHom h ≫ upHom k = upHom (h ≫ k) := upHom_comp h k
  have ha_eq : HEq (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k)) a_up₁)
      a_up₂ := liftConstArg_natural ξ A hA ρ h k a
  have hgnat :
      Bty.map (elHom (downHom (extHomRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k)
          a_up₁).hom)
        ((evalDelSubst_natural (liftDelSubstVar ξ A) _ _).symm.trans
          (congrArg (evalDelSubst (liftDelSubstVar ξ A))
            (extHomRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k) a_up₁).map_val)) :
          elMk (op (J, j)) (evalDelSubst (liftDelSubstVar ξ A)
            (extPair A (Γ.map (upHom h) ρ) a_up₁)) ⟶
          elMk (op (K, l)) (evalDelSubst (liftDelSubstVar ξ A)
            (extPair A (Γ.map (upHom h ≫ upHom k) ρ)
              (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k)) a_up₁))))
        (laterToBase (liftDelSubstVar ξ A) (g.app (upHom h) a_up₁)) =
      laterToBase (liftDelSubstVar ξ A)
        (g.app (upHom h ≫ upHom k)
          (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k)) a_up₁)) :=
    (laterToBase_map (liftDelSubstVar ξ A)
      (extHomRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k) a_up₁)
      (g.app (upHom h) a_up₁)).symm.trans
      (congrArg (laterToBase (liftDelSubstVar ξ A)) (g.natural (upHom h) (upHom k) a_up₁))
  have hmid :
      Bty.map (laterPiInvMidHom ξ A hA ρ h k a)
        (laterToBase (liftDelSubstVar ξ A)
          (g.app (upHom h ≫ upHom k)
            (A.map (homRestrictComp (elMk (op (I, m + 1)) ρ) (upHom h) (upHom k)) a_up₁))) =
      laterPiInvApp ξ A hA Bty g (h ≫ k)
        ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a) := by
    have hstep2 : ∀ (q₁ q₂ : op (I, m + 1) ⟶ op (K, l + 1)) (hq : q₁ = q₂)
        (x₁ : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) q₁))
        (x₂ : A.obj (elemRestrict (elMk (op (I, m + 1)) ρ) q₂)) (hx : HEq x₁ x₂)
        (m₁ : elMk (op (K, l)) (evalDelSubst (liftDelSubstVar ξ A)
            (extPair A (Γ.map q₁ ρ) x₁)) ⟶
          extEl (op (K, l)) (Δ.map (h ≫ k) (evalDelSubst ξ ρ))
            ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a))
        (m₂ : elMk (op (K, l)) (evalDelSubst (liftDelSubstVar ξ A)
            (extPair A (Γ.map q₂ ρ) x₂)) ⟶
          extEl (op (K, l)) (Δ.map (h ≫ k) (evalDelSubst ξ ρ))
            ((substTy π A).map (homRestrictComp (elMk (op (I, m)) (evalDelSubst ξ ρ)) h k) a))
        (hm : m₁.hom = m₂.hom),
        Bty.map m₁ (laterToBase (liftDelSubstVar ξ A) (g.app q₁ x₁)) =
          Bty.map m₂ (laterToBase (liftDelSubstVar ξ A) (g.app q₂ x₂)) := by
      rintro q₁ _ rfl x₁ _ rfl m₁ m₂ hm
      exact congrArg (fun m ↦ Bty.map m (laterToBase (liftDelSubstVar ξ A) (g.app q₁ x₁)))
        (Functor.Elements.Hom.ext hm)
    exact hstep2 (upHom h ≫ upHom k) (upHom (h ≫ k)) hhk _ _ ha_eq _ _ rfl
  refine (map_comp_apply Bty _ _ _).symm.trans ?_
  refine (?_ : _ = Bty.map (laterPiInvMidHom ξ A hA ρ h k a) _).trans hmid
  refine (?_ : _ = Bty.map (laterPiInvMidHom ξ A hA ρ h k a)
      (Bty.map _ (laterToBase (liftDelSubstVar ξ A) (g.app (upHom h) a_up₁)))).trans
    (congrArg (Bty.map (laterPiInvMidHom ξ A hA ρ h k a)) hgnat)
  refine (?_ : _ = _).trans (map_comp_apply Bty _ _ _)
  refine map_eq_of_hom_eq Bty ?_ (laterToBase (liftDelSubstVar ξ A) (g.app (upHom h) a_up₁))
  exact cubeOmegaOpHom_ext
    ((Category.comp_id k.unop.1).trans (Category.id_comp k.unop.1).symm)

private noncomputable def laterPiInvElem {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A))) :
    ∀ (e : Γ.Elements), (piTy A (laterTy (liftDelSubstVar ξ A) Bty)).obj e →
      (laterTy ξ (piTy (substTy π A) Bty)).obj e
  | { obj := op (_, 0), val := _ }, _ => PUnit.unit
  | { obj := op (_, _ + 1), val := _ }, g =>
    { app := fun {Y} h a ↦
        match Y, h, a with
        | op (_, _), h, a => laterPiInvApp ξ A hA Bty g h a
      natural := fun {Y Z} h k a ↦ by
        cases Y with | op q => cases q with | mk J j =>
        cases Z with | op r => cases r with | mk K l =>
        exact laterPiInvApp_natural ξ A hA Bty g h k a }

private noncomputable def laterPiInv {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A))) :
    piTy A (laterTy (liftDelSubstVar ξ A) Bty) ⟶ laterTy ξ (piTy (substTy π A) Bty) where
  app e := TypeCat.ofHom (laterPiInvElem ξ A hA Bty e)
  naturality {e₁ e₂} k := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun g ↦ by
    cases e₁ with | @mk X₁ ρ₁ => cases X₁ with | op p₁ => cases p₁ with | mk I n =>
    cases e₂ with | @mk X₂ ρ₂ => cases X₂ with | op p₂ => cases p₂ with | mk J m =>
    cases m with
    | zero => rfl
    | succ m' =>
      cases n with
      | zero => exact absurd (leOfHom k.hom.unop.2) (Nat.not_succ_le_zero m')
      | succ n' =>
        apply PiElem.ext
        funext Z h a
        cases Z with | op q => cases q with | mk K l =>
        let k' : op (I, n') ⟶ op (J, m') := downHom k.hom
        have hkh : k.hom ≫ upHom h = upHom (k' ≫ h) := cubeOmegaOpHom_ext rfl
        have hstep : ∀ (eTgt : (extCtx Δ (substTy π A)).Elements)
            (q₁ q₂ : op (I, n' + 1) ⟶ op (K, l + 1)) (hq : q₁ = q₂)
            (x₁ : A.obj (elemRestrict (elMk (op (I, n' + 1)) ρ₁) q₁))
            (x₂ : A.obj (elemRestrict (elMk (op (I, n' + 1)) ρ₁) q₂)) (hx : HEq x₁ x₂)
            (m₁ : elMk (op (K, l)) (evalDelSubst (liftDelSubstVar ξ A)
                (extPair A (Γ.map q₁ ρ₁) x₁)) ⟶ eTgt)
            (m₂ : elMk (op (K, l)) (evalDelSubst (liftDelSubstVar ξ A)
                (extPair A (Γ.map q₂ ρ₁) x₂)) ⟶ eTgt) (hm : m₁.hom = m₂.hom),
            Bty.map m₁ (laterToBase (liftDelSubstVar ξ A) (g.app q₁ x₁)) =
              Bty.map m₂ (laterToBase (liftDelSubstVar ξ A) (g.app q₂ x₂)) := by
          rintro eTgt q₁ _ rfl x₁ _ rfl m₁ m₂ hm
          exact congrArg (fun m ↦ Bty.map m (laterToBase (liftDelSubstVar ξ A) (g.app q₁ x₁)))
            (Functor.Elements.Hom.ext hm)
        refine ((map_comp_apply Bty _ _ _).symm.trans ?_).trans (map_comp_apply Bty _ _ _)
        refine hstep _ (k.hom ≫ upHom h) (upHom (k' ≫ h)) hkh _ _ ?_ _ _ (cubeOmegaOpHom_ext (by
          change (𝟙 K ≫ 𝟙 K : K ⟶ K) = (𝟙 K ≫ 𝟙 K)
          rfl))
        have hE : elemRestrict (elMk (op (I, n' + 1)) ρ₁) (k.hom ≫ upHom h) =
            elemRestrict (elMk (op (I, n' + 1)) ρ₁) (upHom (k' ≫ h)) :=
          congrArg (elemRestrict (elMk (op (I, n' + 1)) ρ₁)) hkh
        refine heq_of_map_eqToHom A hE ?_
        apply (hA K l (l + 1) (Nat.le_succ l) (Γ.map (upHom (k' ≫ h)) ρ₁)).1
        have hΓ : Γ.map (𝟙 (op (K, l))) (Γ.map (stepHom K l) (Γ.map (upHom h) ρ₂)) =
            Γ.map (stepHom K l) (Γ.map (upHom (k' ≫ h)) ρ₁) :=
          (map_id_apply Γ _).trans
            ((congrArg (fun x ↦ Γ.map (stepHom K l) (Γ.map (upHom h) x)) k.map_val.symm).trans
              ((congrArg (Γ.map (stepHom K l)) (map_comp_apply Γ k.hom (upHom h) ρ₁).symm).trans
                (congrArg (fun q ↦ Γ.map (stepHom K l) (Γ.map q ρ₁)) hkh)))
        let mΓ : elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom h) ρ₂)) ⟶
            elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom (k' ≫ h)) ρ₁)) :=
          elHom (𝟙 (op (K, l))) hΓ
        have hrel :
            A.map (elHom (stepHom K l) rfl :
                elMk (op (K, l + 1)) (Γ.map (upHom (k' ≫ h)) ρ₁) ⟶
                  elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom (k' ≫ h)) ρ₁)))
              (A.map (eqToHom hE)
                (A.map (homRestrictShiftInv k (upHom h)) (liftConstArg ξ A hA ρ₂ h a))) =
            A.map mΓ
              (A.map (elHom (stepHom K l) rfl :
                  elemRestrict (elMk (op (J, m' + 1)) ρ₂) (upHom h) ⟶
                    elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom h) ρ₂)))
                (liftConstArg ξ A hA ρ₂ h a)) := by
          refine ((map_comp_apply A _ _ _).symm.trans
            ((map_comp_apply A _ _ _).symm.trans ?_)).trans (map_comp_apply A _ _ _)
          refine map_eq_of_hom_eq A ?_ (liftConstArg ξ A hA ρ₂ h a)
          refine cubeOmegaOpHom_ext ?_
          have hL : ((homRestrictShiftInv k (upHom h) ≫ eqToHom hE) ≫
              (elHom (stepHom K l) rfl :
                elMk (op (K, l + 1)) (Γ.map (upHom (k' ≫ h)) ρ₁) ⟶
                  elMk (op (K, l)) (Γ.map (stepHom K l) (Γ.map (upHom (k' ≫ h)) ρ₁)))).hom =
              𝟙 _ ≫ stepHom K l :=
            (Functor.Elements.comp_hom _ _).trans (congrArg (· ≫ stepHom K l)
              (comp_eqToHom_hom_id _ hE))
          exact (congrArg (fun q : op (K, l + 1) ⟶ op (K, l) ↦ q.unop.1) hL).trans
            (by change (𝟙 K ≫ 𝟙 K : K ⟶ K) = (𝟙 K ≫ 𝟙 K); rfl)
        refine (hrel.trans (congrArg (A.map mΓ)
          (liftConstArg_step ξ A hA ρ₂ h a))).trans ?_
        refine (?_ : _ = A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ (k' ≫ h) ρ₁)))
            ((substTy π A).map (homRestrictShiftInv (elHom k'
              ((evalDelSubst_natural ξ k.hom ρ₁).symm.trans
                (congrArg (evalDelSubst ξ) k.map_val)) :
              elMk (op (I, n')) (evalDelSubst ξ ρ₁) ⟶ elMk (op (J, m')) (evalDelSubst ξ ρ₂)) h)
              a)).trans (liftConstArg_step ξ A hA ρ₁ (k' ≫ h) _).symm
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
        refine map_eq_of_hom_eq A ?_ a
        refine cubeOmegaOpHom_ext ?_
        have hL : (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ₂)) ≫ mΓ).hom =
            𝟙 (op (K, l)) := eqToHom_comp_hom_id _ mΓ
        have hR : (π.mapElements.map (homRestrictShiftInv (elHom k'
            ((evalDelSubst_natural ξ k.hom ρ₁).symm.trans
              (congrArg (evalDelSubst ξ) k.map_val)) :
            elMk (op (I, n')) (evalDelSubst ξ ρ₁) ⟶ elMk (op (J, m')) (evalDelSubst ξ ρ₂)) h) ≫
            eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ (k' ≫ h) ρ₁))).hom =
            𝟙 (op (K, l)) := comp_eqToHom_hom_id _ _
        exact congrArg (fun q : op (K, l) ⟶ op (K, l) ↦ q.unop.1) (hL.trans hR.symm)

private theorem laterPi_hom_inv_id {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A))) :
    laterPiHom ξ A Bty ≫ laterPiInv ξ A hA Bty = 𝟙 _ :=
  NatTrans.ext <| funext fun e ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun f ↦ by
      cases e with | @mk X ρ => cases X with | op p => cases p with | mk I n =>
      cases n with
      | zero => rfl
      | succ m =>
        apply PiElem.ext
        funext Y h a
        cases Y with | op q => cases q with | mk J k =>
        let eΔ : Δ.Elements := elMk (op (I, m)) (evalDelSubst ξ ρ)
        have hheq : downHom (upHom h) = h := downHom_upHom h
        have hstep : ∀ (q₁ q₂ : op (I, m) ⟶ op (J, k)) (hq : q₁ = q₂)
            (a₁ : (substTy π A).obj (elemRestrict eΔ q₁))
            (a₂ : (substTy π A).obj (elemRestrict eΔ q₂)) (ha : HEq a₁ a₂)
            (mB : extEl (op (J, k)) (Δ.map q₁ eΔ.val) a₁ ⟶
              extEl (op (J, k)) (Δ.map q₂ eΔ.val) a₂) (hm : mB.hom = 𝟙 (op (J, k))),
            Bty.map mB (f.app q₁ a₁) = f.app q₂ a₂ := by
          rintro q₁ _ rfl a₁ _ rfl mB hm
          have hmeq : mB = 𝟙 _ := Functor.Elements.Hom.ext hm
          exact (congrArg (fun m ↦ Bty.map m (f.app q₁ a₁)) hmeq).trans (map_id_apply Bty _)
        refine (map_comp_apply Bty _ _ _).symm.trans ?_
        refine hstep (downHom (upHom h)) h hheq _ a ?_ _ (cubeOmegaOpHom_ext (by
          change (𝟙 J ≫ 𝟙 J : J ⟶ J) = 𝟙 J
          exact Category.id_comp (𝟙 J)))
        have hE : π.mapElements.obj (elemRestrict eΔ (downHom (upHom h))) =
            π.mapElements.obj (elemRestrict eΔ h) :=
          congrArg (fun q ↦ π.mapElements.obj (elemRestrict eΔ q)) hheq
        refine heq_of_map_eqToHom A hE ?_
        have hcast :
            A.map (eqToHom hE)
              (A.map (elHom (stepHom J k) (pi_map_evalDelSubst ξ (upHom h) ρ).symm :
                  elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h) ⟶
                    π.mapElements.obj (elemRestrict eΔ (downHom (upHom h))))
                (liftConstArg ξ A hA ρ h a)) =
            A.map (eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ).symm))
              (A.map (elHom (stepHom J k) rfl :
                  elemRestrict (elMk (op (I, m + 1)) ρ) (upHom h) ⟶
                    elMk (op (J, k)) (Γ.map (stepHom J k) (Γ.map (upHom h) ρ)))
                (liftConstArg ξ A hA ρ h a)) := by
          refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
          refine map_eq_of_hom_eq A ?_ (liftConstArg ξ A hA ρ h a)
          refine cubeOmegaOpHom_ext ?_
          rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, el_eqToHom_hom hE,
            el_eqToHom_hom]
        refine (hcast.trans (congrArg (A.map (eqToHom (el_ext_rfl
          (pi_map_evalDelSubst_up ξ h ρ).symm))) (liftConstArg_step ξ A hA ρ h a))).trans ?_
        refine (map_comp_apply A _ _ _).symm.trans ?_
        have hEqId : eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ)) ≫
            eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h ρ).symm) = 𝟙 _ := by
          rw [eqToHom_trans, eqToHom_refl]
        exact (congrArg (fun m ↦ A.map m a) hEqId).trans (map_id_apply A a)

private theorem laterPi_inv_hom_id {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A))) :
    laterPiInv ξ A hA Bty ≫ laterPiHom ξ A Bty = 𝟙 _ :=
  NatTrans.ext <| funext fun e ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun g ↦ by
      apply PiElem.ext
      funext Y h a
      cases e with | @mk X ρ => cases X with | op p => cases p with | mk I n =>
      cases Y with | op q => cases q with | mk J k =>
      cases k with
      | zero => rfl
      | succ k' =>
        cases n with
        | zero => exact absurd (leOfHom h.unop.2) (Nat.not_succ_le_zero k')
        | succ m' =>
          let h' : op (I, m') ⟶ op (J, k') := downHom h
          have hheq : upHom h' = h := upHom_downHom h
          have hstep : ∀ (q₁ q₂ : op (I, m' + 1) ⟶ op (J, k' + 1)) (hq : q₁ = q₂)
              (a₁ : A.obj (elemRestrict (elMk (op (I, m' + 1)) ρ) q₁))
              (a₂ : A.obj (elemRestrict (elMk (op (I, m' + 1)) ρ) q₂)) (ha : HEq a₁ a₂)
              (mB : elMk (op (J, k')) (evalDelSubst (liftDelSubstVar ξ A)
                  (extPair A (Γ.map q₁ ρ) a₁)) ⟶
                elMk (op (J, k')) (evalDelSubst (liftDelSubstVar ξ A)
                  (extPair A (Γ.map q₂ ρ) a₂))) (hm : mB.hom = 𝟙 (op (J, k'))),
              Bty.map mB (laterToBase (liftDelSubstVar ξ A) (g.app q₁ a₁)) =
                laterToBase (liftDelSubstVar ξ A) (g.app q₂ a₂) := by
            rintro q₁ _ rfl a₁ _ rfl mB hm
            have hmeq : mB = 𝟙 _ := Functor.Elements.Hom.ext hm
            exact (congrArg (fun m ↦ Bty.map m (laterToBase (liftDelSubstVar ξ A) (g.app q₁ a₁)))
              hmeq).trans (map_id_apply Bty _)
          refine (map_comp_apply Bty _ _ _).symm.trans ?_
          refine hstep (upHom h') h hheq _ a ?_ _ (cubeOmegaOpHom_ext (by
            change (𝟙 J ≫ 𝟙 J : J ⟶ J) = 𝟙 J
            exact Category.id_comp (𝟙 J)))
          have hE : elemRestrict (elMk (op (I, m' + 1)) ρ) (upHom h') =
              elemRestrict (elMk (op (I, m' + 1)) ρ) h :=
            congrArg (elemRestrict (elMk (op (I, m' + 1)) ρ)) hheq
          refine heq_of_map_eqToHom A hE ?_
          apply (hA J k' (k' + 1) (Nat.le_succ k') (Γ.map h ρ)).1
          let a' : (substTy π A).obj (elemRestrict (elMk (op (I, m')) (evalDelSubst ξ ρ)) h') :=
            A.map (elHom (stepHom J k') (pi_map_evalDelSubst ξ h ρ).symm :
              elemRestrict (elMk (op (I, m' + 1)) ρ) h ⟶
                π.mapElements.obj (elemRestrict (elMk (op (I, m')) (evalDelSubst ξ ρ)) h')) a
          have hrel :
              A.map (elHom (stepHom J k') rfl :
                  elMk (op (J, k' + 1)) (Γ.map h ρ) ⟶
                    elMk (op (J, k')) (Γ.map (stepHom J k') (Γ.map h ρ)))
                (A.map (eqToHom hE) (liftConstArg ξ A hA ρ h' a')) =
              A.map (eqToHom (el_ext_rfl (by rw [hheq])))
                (A.map (elHom (stepHom J k') rfl :
                    elemRestrict (elMk (op (I, m' + 1)) ρ) (upHom h') ⟶
                      elMk (op (J, k')) (Γ.map (stepHom J k') (Γ.map (upHom h') ρ)))
                  (liftConstArg ξ A hA ρ h' a')) := by
            refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
            refine map_eq_of_hom_eq A ?_ _
            refine cubeOmegaOpHom_ext ?_
            have hL : (eqToHom hE ≫ (elHom (stepHom J k') rfl :
                elMk (op (J, k' + 1)) (Γ.map h ρ) ⟶
                  elMk (op (J, k')) (Γ.map (stepHom J k') (Γ.map h ρ)))).hom = stepHom J k' :=
              eqToHom_comp_hom_id hE _
            have hR : ((elHom (stepHom J k') rfl :
                elemRestrict (elMk (op (I, m' + 1)) ρ) (upHom h') ⟶
                  elMk (op (J, k')) (Γ.map (stepHom J k') (Γ.map (upHom h') ρ))) ≫
                eqToHom (el_ext_rfl (by rw [hheq]))).hom = stepHom J k' :=
              comp_eqToHom_hom_id _ _
            exact congrArg (fun q : op (J, k' + 1) ⟶ op (J, k') ↦ q.unop.1) (hL.trans hR.symm)
          refine (hrel.trans (congrArg (A.map (eqToHom (el_ext_rfl (by rw [hheq]))))
            (liftConstArg_step ξ A hA ρ h' a'))).trans ?_
          refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)
          refine map_eq_of_hom_eq A ?_ a
          refine cubeOmegaOpHom_ext ?_
          let m1 : elemRestrict (elMk (op (I, m' + 1)) ρ) h ⟶
              π.mapElements.obj (elemRestrict (elMk (op (I, m')) (evalDelSubst ξ ρ)) h') :=
            elHom (stepHom J k') (pi_map_evalDelSubst ξ h ρ).symm
          have hL : ((m1 ≫ eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h' ρ))) ≫
              eqToHom (el_ext_rfl (by rw [hheq]))).hom = stepHom J k' :=
            (comp_eqToHom_hom_id
              (m1 ≫ eqToHom (el_ext_rfl (pi_map_evalDelSubst_up ξ h' ρ))) _).trans
              (comp_eqToHom_hom_id m1 (el_ext_rfl (pi_map_evalDelSubst_up ξ h' ρ)))
          exact congrArg (fun q : op (J, k' + 1) ⟶ op (J, k') ↦ q.unop.1) hL

/-- Lemma `lem:type-iso-pi-later-constant` (Section 3.3, lines 971–980): if `Γ ⊢ A` is constant
with respect to `ω`, then `Γ ⊢ ▷[ξ] (Π (x : A). B) ≅ Π (x : A). ▷[ξ] B`, via the canonical map
`λ f. λ x. next[ξ, f' ← f]. f' x`. -/
noncomputable def type_iso_pi_later_constant {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (A : PshTy.{0, 0, w, w} Γ) (hA : IsOmegaConstant A)
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π A))) :
    laterTy ξ (piTy (substTy π A) Bty) ≅ piTy A (laterTy (liftDelSubstVar ξ A) Bty) where
  hom := laterPiHom ξ A Bty
  inv := laterPiInv ξ A hA Bty
  hom_inv_id := laterPi_hom_inv_id ξ A hA Bty
  inv_hom_id := laterPi_inv_hom_id ξ A hA Bty

/-- Corollary `cor:later-pi-and-faces` (Section 3.3, lines 982–988): for any face `Γ ⊢ φ : 𝔽`,
`Γ ⊢ ▷[ξ] (Π (p : [φ]). B) ≅ Π (p : [φ]). ▷[ξ] B`. -/
noncomputable def later_pi_and_faces {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) (φ : PshTm Γ (faceTy omegaInterval Γ))
    (Bty : PshTy.{0, 0, w, w} (extCtx Δ (substTy π (isTrueTy.{0, 0, w, w} φ)))) :
    laterTy ξ (piTy (substTy π (isTrueTy.{0, 0, w, w} φ)) Bty) ≅
      piTy (isTrueTy.{0, 0, w, w} φ)
        (laterTy (liftDelSubstVar ξ (isTrueTy.{0, 0, w, w} φ)) Bty) :=
  type_iso_pi_later_constant ξ (isTrueTy.{0, 0, w, w} φ) (isTrueTy_isOmegaConstant φ) Bty

end LaterPiIso

/-! ### Lemma `lem:later-preserves-composition` (Section 3.3, Lines 990–1046) -/

section LaterComposition

private def shiftCtxPath {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    {I : Cube} {m : ℕ} (γ : CtxPath omegaInterval Γ (op (I, m + 1))) :
    CtxPath omegaInterval Δ (op (I, m)) where
  atI {Y} f r :=
    match Y, f, r with
    | op (J, k), f, r => evalDelSubst ξ (γ.atI (upHom f) (shiftI (k := k + 1) r))
  natural {Y Z} f g r := by
    cases Y with | op q => cases q with | mk J k =>
    cases Z with | op s => cases s with | mk K l =>
    have hfg : upHom f ≫ upHom g = upHom (f ≫ g) := upHom_comp f g
    refine (evalDelSubst_natural_up ξ g (γ.atI (upHom f) (shiftI (k := k + 1) r))).symm.trans ?_
    rw [γ.natural (upHom f) (upHom g) (shiftI (k := k + 1) r), hfg, shiftI_map]

private def shiftPartialLine {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {A : PshTy.{0, 0, w, w₁} Δ} {I : Cube} {m : ℕ}
    (γ : CtxPath omegaInterval Γ (op (I, m + 1)))
    (φ : omegaInterval.facePresheaf.obj (op (I, m + 1)))
    (u : PartialLine omegaInterval (laterTy ξ A) γ φ) :
    PartialLine omegaInterval A (shiftCtxPath ξ γ)
      (omegaInterval.facePresheaf.map (stepHom I m) φ) where
  atI {Y} f r hf :=
    match Y, f, r, hf with
    | op (J, k), f, r, hf =>
      laterToBase ξ (u.atI (upHom f) (shiftI (k := k + 1) r) ((omegaFace_shift_iff φ f).mp hf))
  natural {Y Z} f g r hf := by
    cases Y with | op q => cases q with | mk J k =>
    cases Z with | op s => cases s with | mk K l =>
    have hfg : upHom f ≫ upHom g = upHom (f ≫ g) := upHom_comp f g
    have hun := congrArg (laterToBase ξ)
      (u.natural (upHom f) (upHom g) (shiftI (k := k + 1) r) ((omegaFace_shift_iff φ f).mp hf))
    rw [laterToBase_map] at hun
    have hstep : ∀ (q₁ q₂ : op (I, m + 1) ⟶ op (K, l + 1)) (hq : q₁ = q₂)
        (h₁ : (omegaInterval.faceSieve φ).arrows q₁.unop)
        (h₂ : (omegaInterval.faceSieve φ).arrows q₂.unop)
        (m₁ : (shiftCtxPath ξ γ).elem f r ⟶
          elMk (op (K, l)) (evalDelSubst ξ
            (γ.atI q₁ (shiftI (k := l + 1) (omegaInterval.carrier.map g r)))))
        (m₂ : (shiftCtxPath ξ γ).elem f r ⟶
          elMk (op (K, l)) (evalDelSubst ξ
            (γ.atI q₂ (shiftI (k := l + 1) (omegaInterval.carrier.map g r)))))
        (hm : m₁.hom = m₂.hom),
        A.map m₁ (laterToBase ξ (u.atI (upHom f) (shiftI (k := k + 1) r)
            ((omegaFace_shift_iff φ f).mp hf))) =
          laterToBase ξ (u.atI q₁ (shiftI (k := l + 1) (omegaInterval.carrier.map g r)) h₁) →
        A.map m₂ (laterToBase ξ (u.atI (upHom f) (shiftI (k := k + 1) r)
            ((omegaFace_shift_iff φ f).mp hf))) =
          laterToBase ξ (u.atI q₂ (shiftI (k := l + 1) (omegaInterval.carrier.map g r)) h₂) := by
      rintro q₁ _ rfl _ _ m₁ m₂ hm hmain
      rw [← Functor.Elements.Hom.ext hm]; exact hmain
    exact hstep (upHom f ≫ upHom g) (upHom (f ≫ g)) hfg _ _ _ _ (cubeOmegaOpHom_ext rfl) hun

private theorem shiftBaseFace {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {A : PshTy.{0, 0, w, w₁} Δ} {I : Cube} {m : ℕ}
    (γ : CtxPath omegaInterval Γ (op (I, m + 1)))
    (φ : omegaInterval.facePresheaf.obj (op (I, m + 1)))
    (u : PartialLine omegaInterval (laterTy ξ A) γ φ)
    (a₀ : (laterTy ξ A).obj (γ.elem (𝟙 (op (I, m + 1))) ⊥))
    (ha₀ : ∀ {Y : CubeOmegaᵒᵖ} (f : op (I, m + 1) ⟶ Y)
      (hf : (omegaInterval.faceSieve φ).arrows f.unop),
      (laterTy ξ A).map (γ.homBot f) a₀ = u.atI f ⊥ hf)
    {Y : CubeOmegaᵒᵖ} (f : op (I, m) ⟶ Y)
    (hf : (omegaInterval.faceSieve (omegaInterval.facePresheaf.map (stepHom I m) φ)).arrows
      f.unop) :
    A.map ((shiftCtxPath ξ γ).homBot f)
      (cast (congrArg (fun q : op (I, m + 1) ⟶ op (I, m + 1) ↦
          A.obj (elMk (op (I, m)) (evalDelSubst ξ (γ.atI q ⊥)))) (upHom_id I m).symm)
        (laterToBase ξ a₀)) =
      (shiftPartialLine ξ γ φ u).atI f ⊥ hf := by
  cases Y with | op q => cases q with | mk J k =>
  have hb := congrArg (laterToBase ξ) (ha₀ (upHom f) ((omegaFace_shift_iff φ f).mp hf))
  rw [laterToBase_map] at hb
  have hstep : ∀ (id' : op (I, m + 1) ⟶ op (I, m + 1)) (hid' : 𝟙 (op (I, m + 1)) = id')
      (m₁ : elMk (op (I, m)) (evalDelSubst ξ (γ.atI id' ⊥)) ⟶
        elMk (op (J, k)) (evalDelSubst ξ (γ.atI (upHom f) ⊥)))
      (m₂ : elMk (op (I, m)) (evalDelSubst ξ (γ.atI (𝟙 (op (I, m + 1))) ⊥)) ⟶
        elMk (op (J, k)) (evalDelSubst ξ (γ.atI (upHom f) ⊥))) (hm : m₁.hom = m₂.hom),
      A.map m₁ (cast (congrArg (fun q ↦ A.obj (elMk (op (I, m))
        (evalDelSubst ξ (γ.atI q ⊥)))) hid') (laterToBase ξ a₀)) =
      A.map m₂ (laterToBase ξ a₀) := by
    rintro _ rfl m₁ m₂ hm
    rw [Functor.Elements.Hom.ext hm]; rfl
  exact (hstep (upHom (𝟙 (op (I, m)))) (upHom_id I m).symm _ _ (cubeOmegaOpHom_ext rfl)).trans hb

private def laterCompVal {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {A : PshTy.{0, 0, w, w₁} Δ}
    (cA : CompStruct omegaInterval Δ A) :
    ∀ {X : CubeOmegaᵒᵖ} (γ : CtxPath omegaInterval Γ X)
      (φ : omegaInterval.facePresheaf.obj X)
      (u : PartialLine omegaInterval (laterTy ξ A) γ φ)
      (a₀ : (laterTy ξ A).obj (γ.elem (𝟙 X) ⊥)),
      (∀ {Y : CubeOmegaᵒᵖ} (f : X ⟶ Y) (hf : (omegaInterval.faceSieve φ).arrows f.unop),
        (laterTy ξ A).map (γ.homBot f) a₀ = u.atI f ⊥ hf) →
      (laterTy ξ A).obj (γ.elem (𝟙 X) ⊤)
  | op (_, 0), _, _, _, _, _ => PUnit.unit
  | op (I, m + 1), γ, φ, u, a₀, ha₀ =>
    let a₀' : A.obj ((shiftCtxPath ξ γ).elem (𝟙 (op (I, m))) ⊥) :=
      cast (congrArg (fun q : op (I, m + 1) ⟶ op (I, m + 1) ↦
        A.obj (elMk (op (I, m)) (evalDelSubst ξ (γ.atI q ⊥)))) (upHom_id I m).symm)
        (laterToBase ξ a₀)
    baseToLater ξ (cast (congrArg (fun q : op (I, m + 1) ⟶ op (I, m + 1) ↦
        A.obj (elMk (op (I, m)) (evalDelSubst ξ (γ.atI q ⊤)))) (upHom_id I m))
      (cA.comp (shiftCtxPath ξ γ) (omegaInterval.facePresheaf.map (stepHom I m) φ)
        (shiftPartialLine ξ γ φ u) a₀' (shiftBaseFace ξ γ φ u a₀ ha₀)))

/-- Lemma `lem:later-preserves-composition` (Section 3.3, lines 990–1046): for any delayed
substitution `ξ : Γ ⇝ Δ` and any composition structure `cA` on `Δ ⊢ A`, there is a composition
structure `laterCompStruct ξ cA` on `Γ ⊢ ▷[ξ] A`. -/
def laterCompStruct {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ} (ξ : SemDelSubst Γ Δ π)
    {A : PshTy.{0, 0, w, w₁} Δ} (cA : CompStruct omegaInterval Δ A) :
    CompStruct omegaInterval Γ (laterTy ξ A) where
  comp γ φ u a₀ ha₀ := laterCompVal ξ cA γ φ u a₀ ha₀
  comp_face {X} γ φ u a₀ ha₀ {Y} f hf := by
    cases X with | op p => cases p with | mk I n =>
    cases Y with | op q => cases q with | mk J k =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases n with
      | zero => exact absurd (leOfHom f.unop.2) (Nat.not_succ_le_zero k')
      | succ m' =>
        let f' : op (I, m') ⟶ op (J, k') := downHom f
        have hfeq : upHom f' = f := upHom_downHom f
        have hf' : (omegaInterval.faceSieve
            (omegaInterval.facePresheaf.map (stepHom I m') φ)).arrows f'.unop :=
          (omegaFace_shift_iff φ f').mpr (by
            change (omegaInterval.faceSieve φ).arrows (upHom f').unop
            rw [hfeq]; exact hf)
        have hface := cA.comp_face (shiftCtxPath ξ γ)
          (omegaInterval.facePresheaf.map (stepHom I m') φ)
          (shiftPartialLine ξ γ φ u) _ (shiftBaseFace ξ γ φ u a₀ ha₀) f' hf'
        have hstep : ∀ (id' : op (I, m' + 1) ⟶ op (I, m' + 1)) (hid' : id' = 𝟙 (op (I, m' + 1)))
            (g₁ g₂ : op (I, m' + 1) ⟶ op (J, k' + 1)) (hg : g₁ = g₂)
            (h₁ : (omegaInterval.faceSieve φ).arrows g₁.unop)
            (h₂ : (omegaInterval.faceSieve φ).arrows g₂.unop)
            (x : A.obj (elMk (op (I, m')) (evalDelSubst ξ (γ.atI id' ⊤))))
            (m₁ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI id' ⊤)) ⟶
              elMk (op (J, k')) (evalDelSubst ξ (γ.atI g₁ ⊤)))
            (m₂ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI (𝟙 (op (I, m' + 1))) ⊤)) ⟶
              elMk (op (J, k')) (evalDelSubst ξ (γ.atI g₂ ⊤)))
            (hm : m₁.hom = m₂.hom),
            A.map m₁ x = laterToBase ξ (u.atI g₁ ⊤ h₁) →
            A.map m₂ (cast (congrArg (fun q ↦ A.obj (elMk (op (I, m'))
              (evalDelSubst ξ (γ.atI q ⊤)))) hid') x) = laterToBase ξ (u.atI g₂ ⊤ h₂) := by
          rintro _ rfl g₁ _ rfl _ _ x m₁ m₂ hm hmain
          rw [← Functor.Elements.Hom.ext hm]; exact hmain
        exact hstep (upHom (𝟙 (op (I, m')))) (upHom_id I m') (upHom f') f hfeq _ hf _ _ _
          (cubeOmegaOpHom_ext rfl) hface
  comp_natural {X Y} γ φ u a₀ ha₀ h := by
    cases X with | op p => cases p with | mk I n =>
    cases Y with | op q => cases q with | mk J k =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases n with
      | zero => exact absurd (leOfHom h.unop.2) (Nat.not_succ_le_zero k')
      | succ m' =>
        let h' : op (I, m') ⟶ op (J, k') := downHom h
        have hγ : (shiftCtxPath ξ γ).restrict h' = shiftCtxPath ξ (γ.restrict h) := by
          apply CtxPath.ext; funext Z f r
          cases Z with | op s => cases s with | mk K l =>
          rw [CtxPath.restrict_atI]
          dsimp only [shiftCtxPath]
          congr 2
        have hφ : omegaInterval.facePresheaf.map h'
              (omegaInterval.facePresheaf.map (stepHom I m') φ) =
            omegaInterval.facePresheaf.map (stepHom J k')
              (omegaInterval.facePresheaf.map h φ) := by
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
          exact congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
            (congrArg omegaInterval.facePresheaf.map (cubeOmegaOpHom_ext (by
              change (h.unop.1 ≫ 𝟙 I : J ⟶ I) = (𝟙 J ≫ h.unop.1)
              simp))))) φ
        have hnat := cA.comp_natural (shiftCtxPath ξ γ)
          (omegaInterval.facePresheaf.map (stepHom I m') φ)
          (shiftPartialLine ξ γ φ u) _ (shiftBaseFace ξ γ φ u a₀ ha₀) h'
        have hcongr := cA.comp_congr hγ hφ
          (u₁ := (shiftPartialLine ξ γ φ u).restrict h')
          (u₂ := shiftPartialLine ξ (γ.restrict h) (omegaInterval.facePresheaf.map h φ)
            (u.restrict h))
          (a₁ := A.map ((shiftCtxPath ξ γ).homBotRestrict h')
            (cast (congrArg (fun q : op (I, m' + 1) ⟶ op (I, m' + 1) ↦
              A.obj (elMk (op (I, m')) (evalDelSubst ξ (γ.atI q ⊥)))) (upHom_id I m').symm)
              (laterToBase ξ a₀)))
          (a₂ := cast (congrArg (fun q : op (J, k' + 1) ⟶ op (J, k' + 1) ↦
              A.obj (elMk (op (J, k')) (evalDelSubst ξ ((γ.restrict h).atI q ⊥))))
              (upHom_id J k').symm)
            (laterToBase ξ ((laterTy ξ A).map (γ.homBotRestrict h) a₀)))
          (by
            refine PartialLine.heq_of_atI_heq hγ hφ fun {Z} f r hf₁ hf₂ ↦ ?_
            cases Z with | op s => cases s with | mk K l =>
            have he : ∀ (q₁ q₂ : op (I, m' + 1) ⟶ op (K, l + 1)) (hq : q₁ = q₂)
                (h₁ : (omegaInterval.faceSieve φ).arrows q₁.unop)
                (h₂ : (omegaInterval.faceSieve φ).arrows q₂.unop),
                HEq (laterToBase ξ (u.atI q₁ (shiftI (k := l + 1) r) h₁))
                  (laterToBase ξ (u.atI q₂ (shiftI (k := l + 1) r) h₂)) := by
              rintro q₁ _ rfl _ _; rfl
            exact he _ _ (cubeOmegaOpHom_ext rfl) _ _) (by
            have hstep : ∀ (id₁ : op (I, m' + 1) ⟶ op (I, m' + 1)) (h1 : 𝟙 (op (I, m' + 1)) = id₁)
                (q₁ q₂ : op (I, m' + 1) ⟶ op (J, k' + 1)) (hq : q₁ = q₂)
                (m₁ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI id₁ ⊥)) ⟶
                  elMk (op (J, k')) (evalDelSubst ξ (γ.atI q₁ ⊥)))
                (m₂ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI (𝟙 (op (I, m' + 1))) ⊥)) ⟶
                  elMk (op (J, k')) (evalDelSubst ξ (γ.atI q₂ ⊥))) (hm : m₁.hom = m₂.hom),
                HEq (A.map m₁ (cast (congrArg (fun q ↦ A.obj (elMk (op (I, m'))
                    (evalDelSubst ξ (γ.atI q ⊥)))) h1) (laterToBase ξ a₀)))
                  (A.map m₂ (laterToBase ξ a₀)) := by
              rintro _ rfl q₁ _ rfl m₁ m₂ hm
              exact heq_of_eq (congrArg (fun m ↦ A.map m (laterToBase ξ a₀))
                (Functor.Elements.Hom.ext hm))
            have hcast_id : ∀ {α β : Type w₁} (h₁ : α = β) (x : α), HEq (cast h₁ x) x := by
              rintro _ _ rfl _; rfl
            have hq : upHom (h' ≫ 𝟙 (op (J, k'))) = h ≫ 𝟙 (op (J, k' + 1)) :=
              cubeOmegaOpHom_ext rfl
            let m₁ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI (upHom (𝟙 (op (I, m')))) ⊥)) ⟶
                elMk (op (J, k')) (evalDelSubst ξ (γ.atI (upHom (h' ≫ 𝟙 (op (J, k')))) ⊥)) :=
              (shiftCtxPath ξ γ).homBotRestrict h'
            let m₂ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI (𝟙 (op (I, m' + 1))) ⊥)) ⟶
                elMk (op (J, k')) (evalDelSubst ξ (γ.atI (h ≫ 𝟙 (op (J, k' + 1))) ⊥)) :=
              elHom (downHom (γ.homBotRestrict h).hom)
                ((evalDelSubst_natural ξ (γ.homBotRestrict h).hom _).symm.trans
                  (congrArg (evalDelSubst ξ) (γ.homBotRestrict h).map_val))
            have hbase := hstep (upHom (𝟙 (op (I, m')))) (upHom_id I m').symm
              (upHom (h' ≫ 𝟙 (op (J, k')))) (h ≫ 𝟙 (op (J, k' + 1))) hq m₁ m₂
              (cubeOmegaOpHom_ext rfl)
            exact hbase.trans (hcast_id _ _).symm)
          (fun {Z} f hf ↦ ((map_comp_apply A _ _ _).symm.trans
            ((map_eq_of_hom_eq A (cubeOmegaOpHom_ext rfl) _).trans
              (shiftBaseFace ξ γ φ u a₀ ha₀ (h' ≫ f) hf))))
          (shiftBaseFace ξ (γ.restrict h) (omegaInterval.facePresheaf.map h φ) (u.restrict h)
            ((laterTy ξ A).map (γ.homBotRestrict h) a₀)
            (fun {Z} f hf ↦ ((map_comp_apply (laterTy ξ A) _ _ _).symm.trans
              ((map_eq_of_hom_eq (laterTy ξ A) rfl _).trans (ha₀ (h ≫ f) hf)))))
        have htop_heq : HEq
            (laterToBase ξ ((laterTy ξ A).map (γ.homTopRestrict h)
              (laterCompVal ξ cA γ φ u a₀ ha₀)))
            (A.map ((shiftCtxPath ξ γ).homTopRestrict h')
              (cA.comp (shiftCtxPath ξ γ) (omegaInterval.facePresheaf.map (stepHom I m') φ)
                (shiftPartialLine ξ γ φ u)
                (cast (congrArg (fun q : op (I, m' + 1) ⟶ op (I, m' + 1) ↦
                  A.obj (elMk (op (I, m')) (evalDelSubst ξ (γ.atI q ⊥)))) (upHom_id I m').symm)
                  (laterToBase ξ a₀))
                (shiftBaseFace ξ γ φ u a₀ ha₀))) := by
          have hstep : ∀ (id₁ : op (I, m' + 1) ⟶ op (I, m' + 1)) (h1 : id₁ = 𝟙 (op (I, m' + 1)))
              (q₁ q₂ : op (I, m' + 1) ⟶ op (J, k' + 1)) (hq : q₁ = q₂)
              (x : A.obj (elMk (op (I, m')) (evalDelSubst ξ (γ.atI id₁ ⊤))))
              (m₁ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI id₁ ⊤)) ⟶
                elMk (op (J, k')) (evalDelSubst ξ (γ.atI q₁ ⊤)))
              (m₂ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI (𝟙 (op (I, m' + 1))) ⊤)) ⟶
                elMk (op (J, k')) (evalDelSubst ξ (γ.atI q₂ ⊤))) (hm : m₁.hom = m₂.hom),
              HEq (A.map m₂ (cast (congrArg (fun q ↦ A.obj (elMk (op (I, m'))
                  (evalDelSubst ξ (γ.atI q ⊤)))) h1) x)) (A.map m₁ x) := by
            rintro _ rfl q₁ _ rfl x m₁ m₂ hm
            exact heq_of_eq (congrArg (fun m ↦ A.map m x) (Functor.Elements.Hom.ext hm.symm))
          let m₁ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI (upHom (𝟙 (op (I, m')))) ⊤)) ⟶
              elMk (op (J, k')) (evalDelSubst ξ (γ.atI (upHom (h' ≫ 𝟙 (op (J, k')))) ⊤)) :=
            (shiftCtxPath ξ γ).homTopRestrict h'
          let m₂ : elMk (op (I, m')) (evalDelSubst ξ (γ.atI (𝟙 (op (I, m' + 1))) ⊤)) ⟶
              elMk (op (J, k')) (evalDelSubst ξ (γ.atI (h ≫ 𝟙 (op (J, k' + 1))) ⊤)) :=
            elHom (downHom (γ.homTopRestrict h).hom)
              ((evalDelSubst_natural ξ (γ.homTopRestrict h).hom _).symm.trans
                (congrArg (evalDelSubst ξ) (γ.homTopRestrict h).map_val))
          exact hstep (upHom (𝟙 (op (I, m')))) (upHom_id I m')
            (upHom (h' ≫ 𝟙 (op (J, k')))) (h ≫ 𝟙 (op (J, k' + 1)))
            (cubeOmegaOpHom_ext rfl) _ m₁ m₂ (cubeOmegaOpHom_ext rfl)
        have hcast_eq : ∀ {α β : Type w₁} (heq : α = β) (x : α), HEq (cast heq x) x := by
          rintro _ _ rfl _; rfl
        have hfin := hcast_eq
          (congrArg (fun q : op (J, k' + 1) ⟶ op (J, k' + 1) ↦
            A.obj (elMk (op (J, k')) (evalDelSubst ξ ((γ.restrict h).atI q ⊤)))) (upHom_id J k'))
          (cA.comp (shiftCtxPath ξ (γ.restrict h))
            (omegaInterval.facePresheaf.map (stepHom J k') (omegaInterval.facePresheaf.map h φ))
            (shiftPartialLine ξ (γ.restrict h) (omegaInterval.facePresheaf.map h φ) (u.restrict h))
            (cast (congrArg (fun q : op (J, k' + 1) ⟶ op (J, k' + 1) ↦
              A.obj (elMk (op (J, k')) (evalDelSubst ξ ((γ.restrict h).atI q ⊥))))
              (upHom_id J k').symm)
              (laterToBase ξ ((laterTy ξ A).map (γ.homBotRestrict h) a₀)))
            (shiftBaseFace ξ (γ.restrict h) (omegaInterval.facePresheaf.map h φ) (u.restrict h)
              ((laterTy ξ A).map (γ.homBotRestrict h) a₀)
              (fun {Z} f hf ↦ ((map_comp_apply (laterTy ξ A) _ _ _).symm.trans
                ((map_eq_of_hom_eq (laterTy ξ A) rfl _).trans (ha₀ (h ≫ f) hf))))))
        exact eq_of_heq (htop_heq.trans ((heq_of_eq hnat).trans (hcongr.trans hfin.symm)))

/-- Statement-level corollary for Lemma `lem:later-preserves-composition` (lines 990–993):
if `Δ ⊢ A` is fibrant, then `Γ ⊢ ▷[ξ] A` is fibrant. -/
theorem later_preserves_composition {Γ Δ : PshCtx.{0, 0, w} CubeOmega} {π : Δ ⟶ Γ}
    (ξ : SemDelSubst Γ Δ π) {A : PshTy.{0, 0, w, w₁} Δ}
    (cA : CompStruct omegaInterval Δ A) :
    Nonempty (CompStruct omegaInterval Γ (laterTy ξ A)) :=
  ⟨laterCompStruct ξ cA⟩

end LaterComposition

end Papers.arxiv_1606_05223
