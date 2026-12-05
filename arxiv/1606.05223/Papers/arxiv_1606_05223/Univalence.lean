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

public import Papers.arxiv_1606_05223.UnglueEquiv

/-!
# Univalence `ua : Equiv → Path` and `pathToEquiv : Path → Equiv` on `𝒰^ω_f`

This module completes the univalence development for the fibrant universe `𝒰^ω_f` in
`widehat(Cube × D)` (Section 3.2, line 943 of Birkedal et al., *Guarded Cubical Type Theory: Path
Equality for Guarded Recursion*, `arXiv:1606.05223`; Cohen et al. 2016, §7.2) by constructing the
univalence line `uaFibTy`, the path term `uaPath : Path 𝒰^ω_f (codeFibTy A) (codeFibTy B)`, and
the path-to-equivalence map `pathToEquiv` together with its `IsEquivMap` structure.

## Main definitions

- `uaFibTy`, `uaPath`: univalence map via `Glue [(i = 0) ↦ (A, w), (i = 1) ↦ (B, id)] B`.
- `pathToEquiv`: equivalence `elFib a ⟶ elFib b` induced by a path `p : Path 𝒰^ω_f a b`.

## Main results

- `uaFibTy_substZero`, `uaFibTy_substOne`: strict endpoint equations for `uaFibTy`.
- `pathToEquiv_isEquiv`: `pathToEquiv p` is a cubical equivalence.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w w₁

/-! ### Univalence `ua : Equiv → Path` and `pathToEquiv : Path → Equiv` on `𝒰^ω_f` -/

section UaAndPathToEquiv

variable {D : Type u} [Category.{v} D]

private local instance instDMUa (D : Type u) [Category.{v} D] (X : (Cube × D)ᵒᵖ) :
    DeMorganAlgebra ((productInterval D).carrier.obj X) :=
  (productInterval D).algebra X

private theorem faceSup_arrows (D : Type u) [Category.{v} D] {X : (Cube × D)ᵒᵖ}
    (χ₁ χ₂ : (productInterval D).facePresheaf.obj X) {Y : Cube × D} (f : Y ⟶ X.unop) :
    ((productInterval D).faceSieve (faceSup D χ₁ χ₂)).arrows f ↔
      ((productInterval D).faceSieve χ₁).arrows f ∨
      ((productInterval D).faceSieve χ₂).arrows f :=
  Iff.rfl

private theorem ite_pos' {P : Prop} {α : Sort*} {a b : α} (h : P) :
    (@ite α P (Classical.propDecidable P) a b) = a :=
  @ite_eq_left_of_eq_true α P (Classical.propDecidable P) a b (eq_true h)

private theorem ite_neg' {P : Prop} {α : Sort*} {a b : α} (h : ¬P) :
    (@ite α P (Classical.propDecidable P) a b) = b :=
  @ite_eq_right_of_eq_false α P (Classical.propDecidable P) a b (eq_false h)

private theorem dite_pos' {P : Prop} {α : Sort*} {a : P → α} {b : ¬P → α} (h : P) :
    (@dite α P (Classical.propDecidable P) a b) = a h :=
  @dite_eq_left_of_eq_true α P (Classical.propDecidable P) a b (eq_true h)

private theorem dite_neg' {P : Prop} {α : Sort*} {a : P → α} {b : ¬P → α} (h : ¬P) :
    (@dite α P (Classical.propDecidable P) a b) = b h :=
  @dite_eq_right_of_eq_false α P (Classical.propDecidable P) a b (eq_false h)

/-- Boundary face `(i = 0) ∨ (i = 1)` over `Γ ▷ 𝕀`. -/
private def bdryFace (Γ : PshCtx.{u, v, max u v w} (Cube × D)) :
    PshTm (extCtx Γ (intervalTy (productInterval D) Γ))
      (faceTy (productInterval D) (extCtx Γ (intervalTy (productInterval D) Γ))) where
  eval e := faceSup D ((productInterval D).eqZeroToFace e.obj e.val.2)
    ((productInterval D).eqOneToFace.app e.obj e.val.2)
  naturality {e₁ e₂} h := by
    have hr : (productInterval D).carrier.map h.hom e₁.val.2 = e₂.val.2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp h.map_val).2
    refine (faceSup_map h.hom _ _).trans ?_
    apply Subtype.ext; refine Sieve.ext fun Z k ↦ ?_
    change ((productInterval D).carrier.map (k ≫ h.hom.unop).op (dmRev e₁.val.2) = ⊤ ∨
        (productInterval D).carrier.map (k ≫ h.hom.unop).op e₁.val.2 = ⊤) ↔
      ((productInterval D).carrier.map k.op (dmRev e₂.val.2) = ⊤ ∨
        (productInterval D).carrier.map k.op e₂.val.2 = ⊤)
    rw [← hr, op_comp, Quiver.Hom.op_unop, map_comp_apply (productInterval D).carrier,
      map_comp_apply (productInterval D).carrier, (productInterval D).map_dmRev h.hom]

private abbrev bdryCtx (Γ : PshCtx.{u, v, max u v w} (Cube × D)) :
    PshCtx.{u, v, max u v w} (Cube × D) :=
  extCtx (extCtx Γ (intervalTy (productInterval D) Γ))
    (isTrueTy.{u, v, max u v w, 0} (bdryFace Γ))

private abbrev bdryCoord {Γ : PshCtx.{u, v, max u v w} (Cube × D)} (e : (bdryCtx Γ).Elements) :
    (productInterval D).carrier.obj e.obj :=
  e.val.1.2

private abbrev bdryBase {Γ : PshCtx.{u, v, max u v w} (Cube × D)} (e : (bdryCtx Γ).Elements) :
    Γ.Elements :=
  elMk e.obj e.val.1.1

private abbrev bdryBaseHom {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {e₁ e₂ : (bdryCtx Γ).Elements} (h : e₁ ⟶ e₂) : bdryBase e₁ ⟶ bdryBase e₂ :=
  elHom h.hom (congrArg Sigma.fst (congrArg Sigma.fst h.map_val))

private theorem bdry_is_bot_or_top {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    (e : (bdryCtx Γ).Elements) :
    bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj) ∨
      bdryCoord e = (⊤ : (productInterval D).carrier.obj e.obj) := by
  have htop : (productInterval D).faceSieve ((bdryFace Γ).eval
      ((projCtx _ _).mapElements.obj e)) = ⊤ := e.val.2.down.down
  have hmem : ((productInterval D).faceSieve ((bdryFace Γ).eval
      ((projCtx _ _).mapElements.obj e))).arrows (𝟙 e.obj).unop := by
    rw [htop]; trivial
  rcases (faceSup_arrows D _ _ (𝟙 e.obj).unop).mp hmem with h0 | h1
  · left
    have hdm : dmRev (bdryCoord e) = (⊤ : (productInterval D).carrier.obj e.obj) := by
      have h0' : (productInterval D).carrier.map (𝟙 e.obj) (dmRev (bdryCoord e)) = ⊤ := h0
      rwa [map_id_apply] at h0'
    have := congrArg dmRev hdm
    simpa [dmRev_dmRev, dmRev_top] using this
  · right
    have h1' : (productInterval D).carrier.map (𝟙 e.obj) (bdryCoord e) = ⊤ := h1
    rwa [map_id_apply] at h1'

private theorem bdry_bot_iff_of_hom {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {e₁ e₂ : (bdryCtx Γ).Elements} (h : e₁ ⟶ e₂) :
    bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj) ↔
      bdryCoord e₂ = (⊥ : (productInterval D).carrier.obj e₂.obj) := by
  have hr : (productInterval D).carrier.map h.hom (bdryCoord e₁) = bdryCoord e₂ :=
    eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Sigma.fst h.map_val)).2
  constructor
  · intro h1; rw [← hr, h1, (productInterval D).map_bot]
  · intro h2
    rcases bdry_is_bot_or_top e₁ with h1 | h1
    · exact h1
    · exfalso
      have htop : (⊤ : (productInterval D).carrier.obj e₂.obj) = ⊥ := by
        rw [← (productInterval D).map_top h.hom, ← h1, hr, h2]
      exact (productInterval_isDisjunctive D e₂.obj).bot_ne_top htop.symm

private theorem bdry_path_bot_iff {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) (bdryCtx Γ) X)
    {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y) (r : (productInterval D).carrier.obj Y) :
    bdryCoord (γ.elem f r) = (⊥ : (productInterval D).carrier.obj Y) ↔
      bdryCoord (γ.elem (𝟙 X) ⊥) = (⊥ : (productInterval D).carrier.obj X) := by
  classical
  let ind : ∀ {W : (Cube × D)ᵒᵖ} (_ : X ⟶ W), (productInterval D).carrier.obj W → Bool :=
    fun {W} g s ↦ decide (bdryCoord (γ.elem g s) = (⊥ : (productInterval D).carrier.obj W))
  have hconst : ind f r = ind f ⊥ := by
    cases Y with | op pY =>
    cases pY with | mk IY dY =>
    have hconn := productInterval_connected (D := D) (I := IY) (d := dY) (α := Bool)
      (fun {K e} p1 p2 t ↦
        ind (f ≫ prodOpHom p1 p2)
          ((productInterval D).carrier.map (prodOpHom p1 p2) r ⊓ ULift.up t))
      (fun {K L e₁ e₂} p1 p2 q1 q2 t ↦ by
        let g₁ : X ⟶ op (K, e₁) := f ≫ prodOpHom p1 p2
        let k : op (K, e₁) ⟶ op (L, e₂) := prodOpHom q1 q2
        let s₁ : (productInterval D).carrier.obj (op (K, e₁)) :=
          (productInterval D).carrier.map (prodOpHom p1 p2) r ⊓ ULift.up t
        have hhom := γ.homComp g₁ k s₁
        have hiff := bdry_bot_iff_of_hom hhom
        have hmap : (productInterval D).carrier.map k s₁ =
            (productInterval D).carrier.map (prodOpHom (q1 ≫ p1) (q2 ≫ p2)) r ⊓
              ULift.up (FreeDeMorgan.subst q1.toFun t) := by
          let t' : (productInterval D).carrier.obj (op (K, e₁)) := ULift.up t
          refine ((productInterval D).map_inf k
            ((productInterval D).carrier.map (prodOpHom p1 p2) r) t').trans ?_
          congr 1
          exact (map_comp_apply (productInterval D).carrier (prodOpHom p1 p2) k r).symm
        have hcomp : g₁ ≫ k = f ≫ prodOpHom (q1 ≫ p1) (q2 ≫ p2) := by
          rw [Category.assoc]; rfl
        have heq : ind (g₁ ≫ k) ((productInterval D).carrier.map k s₁) =
            ind (f ≫ prodOpHom (q1 ≫ p1) (q2 ≫ p2))
              ((productInterval D).carrier.map (prodOpHom (q1 ≫ p1) (q2 ≫ p2)) r ⊓
                ULift.up (FreeDeMorgan.subst q1.toFun t)) := by
          rw [hcomp, hmap]
        rw [← heq]
        exact (decide_eq_decide.mpr hiff).symm)
    have hbot : ind (f ≫ prodOpHom (𝟙 IY) (𝟙 dY))
        ((productInterval D).carrier.map (prodOpHom (𝟙 IY) (𝟙 dY)) r ⊓ ULift.up ⊥) = ind f ⊥ := by
      have hid : prodOpHom (𝟙 IY) (𝟙 dY) = 𝟙 (op (IY, dY)) := rfl
      rw [hid, Category.comp_id, map_id_apply]
      change ind f (r ⊓ ⊥) = ind f ⊥
      rw [inf_bot_eq]
    have htop : ind (f ≫ prodOpHom (𝟙 IY) (𝟙 dY))
        ((productInterval D).carrier.map (prodOpHom (𝟙 IY) (𝟙 dY)) r ⊓ ULift.up ⊤) = ind f r := by
      have hid : prodOpHom (𝟙 IY) (𝟙 dY) = 𝟙 (op (IY, dY)) := rfl
      rw [hid, Category.comp_id, map_id_apply]
      change ind f (r ⊓ ⊤) = ind f r
      rw [inf_top_eq]
    exact htop.symm.trans (hconn.symm.trans hbot)
  have h2 : ind f ⊥ = ind (𝟙 X) ⊥ :=
    (decide_eq_decide.mpr (bdry_bot_iff_of_hom (γ.homBot f))).symm
  exact decide_eq_decide.mp (hconst.trans h2)

/-- Partial type on `(i = 0) ∨ (i = 1)` taking `A` at `i = 0` and `B` at `i = 1`. -/
private noncomputable def uaPartTy {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    (A B : PshTy.{u, v, max u v w, max u v w₁} Γ) :
    PshTy.{u, v, max u v w, max u v w₁} (bdryCtx Γ) where
  obj e :=
    @ite (Type (max u v w₁))
      (bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj))
      (Classical.propDecidable _) (A.obj (bdryBase e)) (B.obj (bdryBase e))
  map {e₁ e₂} h := TypeCat.ofHom fun x ↦
    @dite _ (bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj))
      (Classical.propDecidable _)
      (fun h1 ↦
        have h2 : bdryCoord e₂ = (⊥ : (productInterval D).carrier.obj e₂.obj) :=
          (bdry_bot_iff_of_hom h).mp h1
        cast (ite_pos' h2).symm (A.map (bdryBaseHom h) (cast (ite_pos' h1) x)))
      (fun h1 ↦
        have h2 : bdryCoord e₂ ≠ (⊥ : (productInterval D).carrier.obj e₂.obj) :=
          fun hc ↦ h1 ((bdry_bot_iff_of_hom h).mpr hc)
        cast (ite_neg' h2).symm (B.map (bdryBaseHom h) (cast (ite_neg' h1) x)))
  map_id e := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
    by_cases h1 : bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj)
    · change (@dite _ _ (Classical.propDecidable _) _ _) = x
      rw [dite_pos' h1]
      exact (congrArg (cast (ite_pos' h1).symm)
        (map_id_apply A (cast (ite_pos' h1) x))).trans (cast_cast _ _ x)
    · change (@dite _ _ (Classical.propDecidable _) _ _) = x
      rw [dite_neg' h1]
      exact (congrArg (cast (ite_neg' h1).symm)
        (map_id_apply B (cast (ite_neg' h1) x))).trans (cast_cast _ _ x)
  map_comp {e₁ e₂ e₃} h₁ h₂ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
    by_cases h1 : bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj)
    · have h2 : bdryCoord e₂ = (⊥ : (productInterval D).carrier.obj e₂.obj) :=
        (bdry_bot_iff_of_hom h₁).mp h1
      have h3 : bdryCoord e₃ = (⊥ : (productInterval D).carrier.obj e₃.obj) :=
        (bdry_bot_iff_of_hom h₂).mp h2
      have h1e : (@ite (Type (max u v w₁))
          (bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj))
          (Classical.propDecidable _) (A.obj (bdryBase e₁)) (B.obj (bdryBase e₁))) =
          A.obj (bdryBase e₁) := ite_pos' h1
      have h2e : (@ite (Type (max u v w₁))
          (bdryCoord e₂ = (⊥ : (productInterval D).carrier.obj e₂.obj))
          (Classical.propDecidable _) (A.obj (bdryBase e₂)) (B.obj (bdryBase e₂))) =
          A.obj (bdryBase e₂) := ite_pos' h2
      have h3e : (@ite (Type (max u v w₁))
          (bdryCoord e₃ = (⊥ : (productInterval D).carrier.obj e₃.obj))
          (Classical.propDecidable _) (A.obj (bdryBase e₃)) (B.obj (bdryBase e₃))) =
          A.obj (bdryBase e₃) := ite_pos' h3
      have hstep1 : (@dite _ (bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj))
          (Classical.propDecidable _)
          (fun h1' ↦
            have h2' := (bdry_bot_iff_of_hom h₁).mp h1'
            cast (ite_pos' h2').symm (A.map (bdryBaseHom h₁) (cast (ite_pos' h1') x)))
          (fun h1' ↦
            have h2' := fun hc ↦ h1' ((bdry_bot_iff_of_hom h₁).mpr hc)
            cast (ite_neg' h2').symm (B.map (bdryBaseHom h₁) (cast (ite_neg' h1') x)))) =
          cast h2e.symm (A.map (bdryBaseHom h₁) (cast h1e x)) := dite_pos' h1
      refine (dite_pos' h1).trans ?_
      refine Eq.trans ?_ (dite_pos' h2).symm
      refine Eq.trans ?_
        (congrArg (fun y ↦ cast h3e.symm (A.map (bdryBaseHom h₂) (cast h2e y))) hstep1).symm
      have hcc : cast h2e (cast h2e.symm (A.map (bdryBaseHom h₁) (cast h1e x))) =
          A.map (bdryBaseHom h₁) (cast h1e x) := cast_cast _ _ _
      rw [hcc]
      exact congrArg (cast h3e.symm)
        (map_comp_apply A (bdryBaseHom h₁) (bdryBaseHom h₂) (cast h1e x))
    · have h2 : bdryCoord e₂ ≠ (⊥ : (productInterval D).carrier.obj e₂.obj) :=
        fun hc ↦ h1 ((bdry_bot_iff_of_hom h₁).mpr hc)
      have h3 : bdryCoord e₃ ≠ (⊥ : (productInterval D).carrier.obj e₃.obj) :=
        fun hc ↦ h2 ((bdry_bot_iff_of_hom h₂).mpr hc)
      have h1e : (@ite (Type (max u v w₁))
          (bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj))
          (Classical.propDecidable _) (A.obj (bdryBase e₁)) (B.obj (bdryBase e₁))) =
          B.obj (bdryBase e₁) := ite_neg' h1
      have h2e : (@ite (Type (max u v w₁))
          (bdryCoord e₂ = (⊥ : (productInterval D).carrier.obj e₂.obj))
          (Classical.propDecidable _) (A.obj (bdryBase e₂)) (B.obj (bdryBase e₂))) =
          B.obj (bdryBase e₂) := ite_neg' h2
      have h3e : (@ite (Type (max u v w₁))
          (bdryCoord e₃ = (⊥ : (productInterval D).carrier.obj e₃.obj))
          (Classical.propDecidable _) (A.obj (bdryBase e₃)) (B.obj (bdryBase e₃))) =
          B.obj (bdryBase e₃) := ite_neg' h3
      have hstep1 : (@dite _ (bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj))
          (Classical.propDecidable _)
          (fun h1' ↦
            have h2' := (bdry_bot_iff_of_hom h₁).mp h1'
            cast (ite_pos' h2').symm (A.map (bdryBaseHom h₁) (cast (ite_pos' h1') x)))
          (fun h1' ↦
            have h2' := fun hc ↦ h1' ((bdry_bot_iff_of_hom h₁).mpr hc)
            cast (ite_neg' h2').symm (B.map (bdryBaseHom h₁) (cast (ite_neg' h1') x)))) =
          cast h2e.symm (B.map (bdryBaseHom h₁) (cast h1e x)) := dite_neg' h1
      refine (dite_neg' h1).trans ?_
      refine Eq.trans ?_ (dite_neg' h2).symm
      refine Eq.trans ?_
        (congrArg (fun y ↦ cast h3e.symm (B.map (bdryBaseHom h₂) (cast h2e y))) hstep1).symm
      have hcc : cast h2e (cast h2e.symm (B.map (bdryBaseHom h₁) (cast h1e x))) =
          B.map (bdryBaseHom h₁) (cast h1e x) := cast_cast _ _ _
      rw [hcc]
      exact congrArg (cast h3e.symm)
        (map_comp_apply B (bdryBaseHom h₁) (bdryBaseHom h₂) (cast h1e x))

private noncomputable def uaPartToA {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e : (bdryCtx Γ).Elements}
    (h : bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj))
    (x : (uaPartTy A B).obj e) : A.obj (bdryBase e) :=
  cast (ite_pos' h) x

private noncomputable def uaPartFromA {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e : (bdryCtx Γ).Elements}
    (h : bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj))
    (x : A.obj (bdryBase e)) : (uaPartTy A B).obj e :=
  cast (ite_pos' h).symm x

private noncomputable def uaPartToB {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e : (bdryCtx Γ).Elements}
    (h : bdryCoord e ≠ (⊥ : (productInterval D).carrier.obj e.obj))
    (x : (uaPartTy A B).obj e) : B.obj (bdryBase e) :=
  cast (ite_neg' h) x

private noncomputable def uaPartFromB {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e : (bdryCtx Γ).Elements}
    (h : bdryCoord e ≠ (⊥ : (productInterval D).carrier.obj e.obj))
    (x : B.obj (bdryBase e)) : (uaPartTy A B).obj e :=
  cast (ite_neg' h).symm x

private theorem uaPartToA_map {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e₁ e₂ : (bdryCtx Γ).Elements}
    (m : e₁ ⟶ e₂) (h1 : bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj))
    (h2 : bdryCoord e₂ = (⊥ : (productInterval D).carrier.obj e₂.obj))
    (x : (uaPartTy A B).obj e₁) :
    uaPartToA h2 ((uaPartTy A B).map m x) = A.map (bdryBaseHom m) (uaPartToA h1 x) := by
  change cast (ite_pos' h2) (@dite _ _ (Classical.propDecidable _) _ _) = _
  rw [dite_pos' h1]
  exact cast_cast _ _ _

private theorem uaPartToB_map {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e₁ e₂ : (bdryCtx Γ).Elements}
    (m : e₁ ⟶ e₂) (h1 : bdryCoord e₁ ≠ (⊥ : (productInterval D).carrier.obj e₁.obj))
    (h2 : bdryCoord e₂ ≠ (⊥ : (productInterval D).carrier.obj e₂.obj))
    (x : (uaPartTy A B).obj e₁) :
    uaPartToB h2 ((uaPartTy A B).map m x) = B.map (bdryBaseHom m) (uaPartToB h1 x) := by
  change cast (ite_neg' h2) (@dite _ _ (Classical.propDecidable _) _ _) = _
  rw [dite_neg' h1]
  exact cast_cast _ _ _

private theorem uaPartMap_fromA {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e₁ e₂ : (bdryCtx Γ).Elements}
    (m : e₁ ⟶ e₂) (h1 : bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj))
    (h2 : bdryCoord e₂ = (⊥ : (productInterval D).carrier.obj e₂.obj))
    (x : A.obj (bdryBase e₁)) :
    (uaPartTy A B).map m (uaPartFromA h1 x) = uaPartFromA h2 (A.map (bdryBaseHom m) x) := by
  change (@dite _ _ (Classical.propDecidable _) _ _) = cast (ite_pos' h2).symm _
  rw [dite_pos' h1]
  exact congrArg (cast (ite_pos' h2).symm) (congrArg (A.map (bdryBaseHom m)) (cast_cast _ _ x))

private theorem uaPartMap_fromB {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e₁ e₂ : (bdryCtx Γ).Elements}
    (m : e₁ ⟶ e₂) (h1 : bdryCoord e₁ ≠ (⊥ : (productInterval D).carrier.obj e₁.obj))
    (h2 : bdryCoord e₂ ≠ (⊥ : (productInterval D).carrier.obj e₂.obj))
    (x : B.obj (bdryBase e₁)) :
    (uaPartTy A B).map m (uaPartFromB h1 x) = uaPartFromB h2 (B.map (bdryBaseHom m) x) := by
  change (@dite _ _ (Classical.propDecidable _) _ _) = cast (ite_neg' h2).symm _
  rw [dite_neg' h1]
  exact congrArg (cast (ite_neg' h2).symm) (congrArg (B.map (bdryBaseHom m)) (cast_cast _ _ x))

private abbrev bdryPathProj {Γ : PshCtx.{u, v, max u v w} (Cube × D)} {X : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) (bdryCtx Γ) X) : CtxPath (productInterval D) Γ X :=
  (γ.postcomp (projCtx _ _)).postcomp (projCtx Γ (intervalTy (productInterval D) Γ))

private noncomputable def uaPartLineA {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {X : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) (bdryCtx Γ) X)
    (φ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (uaPartTy A B) γ φ)
    (h0 : bdryCoord (γ.elem (𝟙 X) ⊥) = (⊥ : (productInterval D).carrier.obj X)) :
    PartialLine (productInterval D) A (bdryPathProj γ) φ where
  atI f r hf := uaPartToA ((bdry_path_bot_iff γ f r).mpr h0) (u.atI f r hf)
  natural f k r hf :=
    (map_eq_of_hom_eq A rfl _).trans
      ((uaPartToA_map (γ.homComp f k r) ((bdry_path_bot_iff γ f r).mpr h0)
        ((bdry_path_bot_iff γ (f ≫ k) ((productInterval D).carrier.map k r)).mpr h0)
        (u.atI f r hf)).symm.trans (congrArg (uaPartToA _) (u.natural f k r hf)))

private noncomputable def uaPartLineB {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {X : (Cube × D)ᵒᵖ}
    (γ : CtxPath (productInterval D) (bdryCtx Γ) X)
    (φ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (uaPartTy A B) γ φ)
    (h0 : bdryCoord (γ.elem (𝟙 X) ⊥) ≠ (⊥ : (productInterval D).carrier.obj X)) :
    PartialLine (productInterval D) B (bdryPathProj γ) φ where
  atI f r hf :=
    uaPartToB (fun hc ↦ h0 ((bdry_path_bot_iff γ f r).mp hc)) (u.atI f r hf)
  natural f k r hf :=
    (map_eq_of_hom_eq B rfl _).trans
      ((uaPartToB_map (γ.homComp f k r)
        (fun hc ↦ h0 ((bdry_path_bot_iff γ f r).mp hc))
        (fun hc ↦ h0 ((bdry_path_bot_iff γ (f ≫ k) ((productInterval D).carrier.map k r)).mp hc))
        (u.atI f r hf)).symm.trans (congrArg (uaPartToB _) (u.natural f k r hf)))

private noncomputable def uaPartComp {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    (A B : FibTy.{u, v, max u v w, max u v w₁} (productInterval D) Γ) :
    CompStruct (productInterval D) (bdryCtx Γ) (uaPartTy A.ty B.ty) where
  comp {X} γ φ u a₀ ha₀ :=
    @dite _ (bdryCoord (γ.elem (𝟙 X) ⊥) = (⊥ : (productInterval D).carrier.obj X))
      (Classical.propDecidable _)
      (fun h0 ↦
        uaPartFromA ((bdry_path_bot_iff γ (𝟙 X) ⊤).mpr h0)
          (A.comp.comp (bdryPathProj γ) φ (uaPartLineA γ φ u h0) (uaPartToA h0 a₀)
            fun f hf ↦
              (map_eq_of_hom_eq A.ty rfl _).trans
                ((uaPartToA_map (γ.homBot f) h0 ((bdry_path_bot_iff γ f ⊥).mpr h0) a₀).symm.trans
                  (congrArg (uaPartToA _) (ha₀ f hf)))))
      (fun h0 ↦
        uaPartFromB (fun hc ↦ h0 ((bdry_path_bot_iff γ (𝟙 X) ⊤).mp hc))
          (B.comp.comp (bdryPathProj γ) φ (uaPartLineB γ φ u h0) (uaPartToB h0 a₀)
            fun f hf ↦
              (map_eq_of_hom_eq B.ty rfl _).trans
                ((uaPartToB_map (γ.homBot f) h0
                  (fun hc ↦ h0 ((bdry_path_bot_iff γ f ⊥).mp hc)) a₀).symm.trans
                  (congrArg (uaPartToB _) (ha₀ f hf)))))
  comp_face {X} γ φ u a₀ ha₀ {Y} f hf := by
    by_cases h0 : bdryCoord (γ.elem (𝟙 X) ⊥) = (⊥ : (productInterval D).carrier.obj X)
    · rw [dite_pos' h0]
      refine (uaPartMap_fromA (γ.homTop f) ((bdry_path_bot_iff γ (𝟙 X) ⊤).mpr h0)
        ((bdry_path_bot_iff γ f ⊤).mpr h0) _).trans ?_
      refine (congrArg (uaPartFromA ((bdry_path_bot_iff γ f ⊤).mpr h0))
        ((map_eq_of_hom_eq A.ty rfl _).trans
          (A.comp.comp_face (bdryPathProj γ) φ (uaPartLineA γ φ u h0)
            (uaPartToA h0 a₀) _ f hf))).trans ?_
      exact cast_cast _ _ _
    · rw [dite_neg' h0]
      refine (uaPartMap_fromB (γ.homTop f)
        (fun hc ↦ h0 ((bdry_path_bot_iff γ (𝟙 X) ⊤).mp hc))
        (fun hc ↦ h0 ((bdry_path_bot_iff γ f ⊤).mp hc)) _).trans ?_
      refine (congrArg (uaPartFromB (fun hc ↦ h0 ((bdry_path_bot_iff γ f ⊤).mp hc)))
        ((map_eq_of_hom_eq B.ty rfl _).trans
          (B.comp.comp_face (bdryPathProj γ) φ (uaPartLineB γ φ u h0)
            (uaPartToB h0 a₀) _ f hf))).trans ?_
      exact cast_cast _ _ _
  comp_natural {X Y} γ φ u a₀ ha₀ h := by
    by_cases h0 : bdryCoord (γ.elem (𝟙 X) ⊥) = (⊥ : (productInterval D).carrier.obj X)
    · have h0' : bdryCoord ((γ.restrict h).elem (𝟙 Y) ⊥) =
          (⊥ : (productInterval D).carrier.obj Y) :=
        (bdry_bot_iff_of_hom (γ.homBotRestrict h)).mp h0
      rw [dite_pos' h0, dite_pos' h0']
      refine (uaPartMap_fromA (γ.homTopRestrict h)
        ((bdry_path_bot_iff γ (𝟙 X) ⊤).mpr h0)
        ((bdry_path_bot_iff (γ.restrict h) (𝟙 Y) ⊤).mpr h0') _).trans ?_
      congr 1
      refine (map_eq_of_hom_eq A.ty rfl _).trans ?_
      refine (A.comp.comp_natural (bdryPathProj γ) φ (uaPartLineA γ φ u h0)
        (uaPartToA h0 a₀) _ h).trans ?_
      refine eq_of_heq (A.comp.comp_congr rfl rfl
        (PartialLine.heq_of_atI_heq rfl rfl fun f r hf₁ _ ↦ heq_of_eq rfl)
        (heq_of_eq ((map_eq_of_hom_eq A.ty rfl _).trans
          (uaPartToA_map (γ.homBotRestrict h) h0 h0' a₀).symm)) _ _)
    · have h0' : bdryCoord ((γ.restrict h).elem (𝟙 Y) ⊥) ≠
          (⊥ : (productInterval D).carrier.obj Y) :=
        fun hc ↦ h0 ((bdry_bot_iff_of_hom (γ.homBotRestrict h)).mpr hc)
      rw [dite_neg' h0, dite_neg' h0']
      refine (uaPartMap_fromB (γ.homTopRestrict h)
        (fun hc ↦ h0 ((bdry_path_bot_iff γ (𝟙 X) ⊤).mp hc))
        (fun hc ↦ h0' ((bdry_path_bot_iff (γ.restrict h) (𝟙 Y) ⊤).mp hc)) _).trans ?_
      congr 1
      refine (map_eq_of_hom_eq B.ty rfl _).trans ?_
      refine (B.comp.comp_natural (bdryPathProj γ) φ (uaPartLineB γ φ u h0)
        (uaPartToB h0 a₀) _ h).trans ?_
      refine eq_of_heq (B.comp.comp_congr rfl rfl
        (PartialLine.heq_of_atI_heq rfl rfl fun f r hf₁ _ ↦ heq_of_eq rfl)
        (heq_of_eq ((map_eq_of_hom_eq B.ty rfl _).trans
          (uaPartToB_map (γ.homBotRestrict h) h0 h0' a₀).symm)) _ _)

private noncomputable def uaPartMap {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} (w : A ⟶ B) :
    uaPartTy A B ⟶ substTy (projCtx _ (isTrueTy.{u, v, max u v w, 0} (bdryFace Γ)))
      (substTy (projCtx Γ (intervalTy (productInterval D) Γ)) B) where
  app e := TypeCat.ofHom fun x ↦
    @dite _ (bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj))
      (Classical.propDecidable _)
      (fun h0 ↦ w.app (bdryBase e) (uaPartToA h0 x))
      (fun h0 ↦ uaPartToB h0 x)
  naturality {e₁ e₂} h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
    by_cases h1 : bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj)
    · have h2 := (bdry_bot_iff_of_hom h).mp h1
      change (@dite _ _ (Classical.propDecidable _) _ _) =
        B.map (bdryBaseHom h) (@dite _ _ (Classical.propDecidable _) _ _)
      rw [dite_pos' h2, dite_pos' h1]
      exact (congrArg (w.app (bdryBase e₂)) (uaPartToA_map h h1 h2 x)).trans
        (NatTrans.naturality_apply w (bdryBaseHom h) (uaPartToA h1 x))
    · have h2 : bdryCoord e₂ ≠ (⊥ : (productInterval D).carrier.obj e₂.obj) :=
        fun hc ↦ h1 ((bdry_bot_iff_of_hom h).mpr hc)
      change (@dite _ _ (Classical.propDecidable _) _ _) =
        B.map (bdryBaseHom h) (@dite _ _ (Classical.propDecidable _) _ _)
      rw [dite_neg' h2, dite_neg' h1]
      exact uaPartToB_map h h1 h2 x

private noncomputable def uaPointA {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e : (bdryCtx Γ).Elements}
    {χ : (productInterval D).facePresheaf.obj e.obj}
    (t : PartialPoint (productInterval D) (uaPartTy A B) e χ)
    (h0 : bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj)) :
    PartialPoint (productInterval D) A (bdryBase e) χ where
  val f hf := uaPartToA ((bdry_bot_iff_of_hom (homRestrict e f)).mp h0) (t.val f hf)
  natural f k hf :=
    (map_eq_of_hom_eq A rfl _).trans
      ((uaPartToA_map (homRestrictComp e f k) ((bdry_bot_iff_of_hom (homRestrict e f)).mp h0)
        ((bdry_bot_iff_of_hom (homRestrict e (f ≫ k))).mp h0) (t.val f hf)).symm.trans
        (congrArg (uaPartToA _) (t.natural f k hf)))

private noncomputable def uaPathA {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} (w : A ⟶ B) {e : (bdryCtx Γ).Elements}
    {b : B.obj (bdryBase e)} {χ : (productInterval D).facePresheaf.obj e.obj}
    {t : PartialPoint (productInterval D) (uaPartTy A B) e χ}
    (p : PartialFiberPath (productInterval D) (uaPartMap w) e b χ t)
    (h0 : bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj)) :
    PartialFiberPath (productInterval D) w (bdryBase e) b χ (uaPointA t h0) where
  path f hf :=
    { atI := fun k r ↦ (p.path f hf).atI k r
      natural := fun k l r ↦ (p.path f hf).natural k l r
      at_zero := fun k ↦ by
        have h1 := (bdry_bot_iff_of_hom (homRestrict e f)).mp h0
        have hz := (p.path f hf).at_zero k
        change _ = B.map (homRestrict (bdryBase (elemRestrict e f)) k)
          (@dite _ _ (Classical.propDecidable _) _ _) at hz
        rw [dite_pos' h1] at hz
        exact hz
      at_one := fun k ↦ (p.path f hf).at_one k }
  natural {_Y _Z} f k hf {_W} l r := p.natural f k hf l r

private noncomputable def uaPointB {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} {e : (bdryCtx Γ).Elements}
    {χ : (productInterval D).facePresheaf.obj e.obj}
    (t : PartialPoint (productInterval D) (uaPartTy A B) e χ)
    (h0 : bdryCoord e ≠ (⊥ : (productInterval D).carrier.obj e.obj)) :
    PartialPoint (productInterval D) B (bdryBase e) χ where
  val f hf := uaPartToB (fun hc ↦ h0 ((bdry_bot_iff_of_hom (homRestrict e f)).mpr hc)) (t.val f hf)
  natural f k hf :=
    (map_eq_of_hom_eq B rfl _).trans
      ((uaPartToB_map (homRestrictComp e f k)
        (fun hc ↦ h0 ((bdry_bot_iff_of_hom (homRestrict e f)).mpr hc))
        (fun hc ↦ h0 ((bdry_bot_iff_of_hom (homRestrict e (f ≫ k))).mpr hc))
        (t.val f hf)).symm.trans
        (congrArg (uaPartToB _) (t.natural f k hf)))

private noncomputable def uaPathB {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {A B : PshTy.{u, v, max u v w, max u v w₁} Γ} (w : A ⟶ B) {e : (bdryCtx Γ).Elements}
    {b : B.obj (bdryBase e)} {χ : (productInterval D).facePresheaf.obj e.obj}
    {t : PartialPoint (productInterval D) (uaPartTy A B) e χ}
    (p : PartialFiberPath (productInterval D) (uaPartMap w) e b χ t)
    (h0 : bdryCoord e ≠ (⊥ : (productInterval D).carrier.obj e.obj)) :
    PartialFiberPath (productInterval D) (𝟙 B) (bdryBase e) b χ (uaPointB t h0) where
  path f hf :=
    { atI := fun k r ↦ (p.path f hf).atI k r
      natural := fun k l r ↦ (p.path f hf).natural k l r
      at_zero := fun k ↦ by
        have h1 : bdryCoord (elemRestrict e f) ≠ (⊥ : (productInterval D).carrier.obj _) :=
          fun hc ↦ h0 ((bdry_bot_iff_of_hom (homRestrict e f)).mpr hc)
        have hz := (p.path f hf).at_zero k
        change _ = B.map (homRestrict (bdryBase (elemRestrict e f)) k)
          (@dite _ _ (Classical.propDecidable _) _ _) at hz
        rw [dite_neg' h1] at hz
        exact hz
      at_one := fun k ↦ (p.path f hf).at_one k }
  natural {_Y _Z} f k hf {_W} l r := p.natural f k hf l r

private noncomputable def uaPartEquiv {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    (A B : FibTy.{u, v, max u v w, max u v w₁} (productInterval D) Γ)
    (w : A.ty ⟶ B.ty) (hw : IsEquivMap (productInterval D) w) :
    IsEquivMap (productInterval D) (uaPartMap w) :=
  let hid := idEquivMap (productInterval_isDisjunctive D) B.comp
  { preimage := fun {e} b χ t p ↦
      @dite _ (bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj))
        (Classical.propDecidable _)
        (fun h0 ↦ uaPartFromA h0 (hw.preimage b χ (uaPointA t h0) (uaPathA w p h0)))
        (fun h0 ↦ uaPartFromB h0 (hid.preimage b χ (uaPointB t h0) (uaPathB w p h0)))
    path := fun {e} b χ t p ↦
      @dite _ (bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj))
        (Classical.propDecidable _)
        (fun h0 ↦
          { atI := fun f r ↦ (hw.path b χ (uaPointA t h0) (uaPathA w p h0)).atI f r
            natural := fun f k r ↦ (hw.path b χ (uaPointA t h0) (uaPathA w p h0)).natural f k r
            at_zero := fun f ↦ by
              change (hw.path b χ (uaPointA t h0) (uaPathA w p h0)).atI f ⊥ =
                B.ty.map (homRestrict (bdryBase e) f)
                  (@dite _ _ (Classical.propDecidable _) _ _)
              rw [dite_pos' h0, dite_pos' h0]
              have hcc : uaPartToA (A := A.ty) (B := B.ty) h0
                  (uaPartFromA (A := A.ty) (B := B.ty) h0
                    (hw.preimage b χ (uaPointA t h0) (uaPathA w p h0))) =
                  hw.preimage b χ (uaPointA t h0) (uaPathA w p h0) :=
                cast_cast _ _ _
              rw [hcc]
              exact (hw.path b χ (uaPointA t h0) (uaPathA w p h0)).at_zero f
            at_one := fun f ↦ (hw.path b χ (uaPointA t h0) (uaPathA w p h0)).at_one f })
        (fun h0 ↦
          { atI := fun f r ↦ (hid.path b χ (uaPointB t h0) (uaPathB w p h0)).atI f r
            natural := fun f k r ↦ (hid.path b χ (uaPointB t h0) (uaPathB w p h0)).natural f k r
            at_zero := fun f ↦ by
              change (hid.path b χ (uaPointB t h0) (uaPathB w p h0)).atI f ⊥ =
                B.ty.map (homRestrict (bdryBase e) f)
                  (@dite _ _ (Classical.propDecidable _) _ _)
              rw [dite_neg' h0, dite_neg' h0]
              have hcc : uaPartToB (A := A.ty) (B := B.ty) h0
                  (uaPartFromB (A := A.ty) (B := B.ty) h0
                    (hid.preimage b χ (uaPointB t h0) (uaPathB w p h0))) =
                  hid.preimage b χ (uaPointB t h0) (uaPathB w p h0) :=
                cast_cast _ _ _
              rw [hcc]
              exact (hid.path b χ (uaPointB t h0) (uaPathB w p h0)).at_zero f
            at_one := fun f ↦ (hid.path b χ (uaPointB t h0) (uaPathB w p h0)).at_one f })
    preimage_face := fun {e} b χ t p {Y} f hf ↦ by
      by_cases h0 : bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj)
      · have h1 := (bdry_bot_iff_of_hom (homRestrict e f)).mp h0
        rw [dite_pos' h0, uaPartMap_fromA (homRestrict e f) h0 h1]
        refine (congrArg (uaPartFromA h1) ((map_eq_of_hom_eq A.ty rfl _).trans
          (hw.preimage_face b χ (uaPointA t h0) (uaPathA w p h0) f hf))).trans ?_
        exact cast_cast _ _ _
      · have h1 : bdryCoord (elemRestrict e f) ≠ (⊥ : (productInterval D).carrier.obj Y) :=
          fun hc ↦ h0 ((bdry_bot_iff_of_hom (homRestrict e f)).mpr hc)
        rw [dite_neg' h0, uaPartMap_fromB (homRestrict e f) h0 h1]
        refine (congrArg (uaPartFromB h1) ((map_eq_of_hom_eq B.ty rfl _).trans
          (hid.preimage_face b χ (uaPointB t h0) (uaPathB w p h0) f hf))).trans ?_
        exact cast_cast _ _ _
    path_face := fun {e} b χ t p {Y} f hf {Z} k r ↦ by
      by_cases h0 : bdryCoord e = (⊥ : (productInterval D).carrier.obj e.obj)
      · simp only [h0, ↓reduceDIte]
        exact hw.path_face b χ (uaPointA t h0) (uaPathA w p h0) f hf k r
      · simp only [h0, ↓reduceDIte]
        exact hid.path_face b χ (uaPointB t h0) (uaPathB w p h0) f hf k r
    preimage_natural := fun {e₁ e₂} h b χ t p ↦ by
      by_cases h1 : bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj)
      · have h2 := (bdry_bot_iff_of_hom h).mp h1
        rw [dite_pos' h1, dite_pos' h2, uaPartMap_fromA h h1 h2]
        congr 1
        refine (hw.preimage_natural (bdryBaseHom h) b χ (uaPointA t h1) (uaPathA w p h1)).trans ?_
        have ht : (uaPointA t h1).restrict (bdryBaseHom h) = uaPointA (t.restrict h) h2 := by
          apply PartialPoint.ext; funext Y f hf
          exact (uaPartToA_map (homRestrictShift h f)
            ((bdry_bot_iff_of_hom (homRestrict e₁ (h.hom ≫ f))).mp h1)
            ((bdry_bot_iff_of_hom (homRestrict e₂ f)).mp h2) _).symm
        have hstep : ∀ {χ' : (productInterval D).facePresheaf.obj (bdryBase e₂).obj}
            {b' : B.ty.obj (bdryBase e₂)}
            (t₁ t₂ : PartialPoint (productInterval D) A.ty (bdryBase e₂) χ')
            (ht' : t₁ = t₂)
            (p₁ : PartialFiberPath (productInterval D) w (bdryBase e₂) b' χ' t₁)
            (p₂ : PartialFiberPath (productInterval D) w (bdryBase e₂) b' χ' t₂),
            (∀ {Y} (f : e₂.obj ⟶ Y) (hf) {Z} (k : Y ⟶ Z) (r),
              (p₁.path f hf).atI k r = (p₂.path f hf).atI k r) →
            hw.preimage b' χ' t₁ p₁ = hw.preimage b' χ' t₂ p₂ := by
          rintro χ' b' t₁ _ rfl p₁ p₂ hp
          have : p₁ = p₂ := by
            apply PartialFiberPath.ext; funext Y f hf; apply FiberPath.ext; funext Z k r
            exact hp f hf k r
          subst this; rfl
        exact hstep _ _ ht _ _ fun {_Y} f hf {_Z} k r ↦ rfl
      · have h2 : bdryCoord e₂ ≠ (⊥ : (productInterval D).carrier.obj e₂.obj) :=
          fun hc ↦ h1 ((bdry_bot_iff_of_hom h).mpr hc)
        rw [dite_neg' h1, dite_neg' h2, uaPartMap_fromB h h1 h2]
        congr 1
        refine (hid.preimage_natural (bdryBaseHom h) b χ (uaPointB t h1) (uaPathB w p h1)).trans ?_
        have ht : (uaPointB t h1).restrict (bdryBaseHom h) = uaPointB (t.restrict h) h2 := by
          apply PartialPoint.ext; funext Y f hf
          exact (uaPartToB_map (homRestrictShift h f)
            (fun hc ↦ h1 ((bdry_bot_iff_of_hom (homRestrict e₁ (h.hom ≫ f))).mpr hc))
            (fun hc ↦ h2 ((bdry_bot_iff_of_hom (homRestrict e₂ f)).mpr hc)) _).symm
        have hstep : ∀ {χ' : (productInterval D).facePresheaf.obj (bdryBase e₂).obj}
            {b' : B.ty.obj (bdryBase e₂)}
            (t₁ t₂ : PartialPoint (productInterval D) B.ty (bdryBase e₂) χ')
            (ht' : t₁ = t₂)
            (p₁ : PartialFiberPath (productInterval D) (𝟙 B.ty) (bdryBase e₂) b' χ' t₁)
            (p₂ : PartialFiberPath (productInterval D) (𝟙 B.ty) (bdryBase e₂) b' χ' t₂),
            (∀ {Y} (f : e₂.obj ⟶ Y) (hf) {Z} (k : Y ⟶ Z) (r),
              (p₁.path f hf).atI k r = (p₂.path f hf).atI k r) →
            hid.preimage b' χ' t₁ p₁ = hid.preimage b' χ' t₂ p₂ := by
          rintro χ' b' t₁ _ rfl p₁ p₂ hp
          have : p₁ = p₂ := by
            apply PartialFiberPath.ext; funext Y f hf; apply FiberPath.ext; funext Z k r
            exact hp f hf k r
          subst this; rfl
        exact hstep _ _ ht _ _ fun {_Y} f hf {_Z} k r ↦ rfl
    path_natural := fun {e₁ e₂} h b χ t p {Z} k r ↦ by
      by_cases h1 : bdryCoord e₁ = (⊥ : (productInterval D).carrier.obj e₁.obj)
      · have h2 := (bdry_bot_iff_of_hom h).mp h1
        simp only [h1, h2, ↓reduceDIte]
        refine (hw.path_natural (bdryBaseHom h) b χ (uaPointA t h1) (uaPathA w p h1) k r).trans ?_
        have ht : (uaPointA t h1).restrict (bdryBaseHom h) = uaPointA (t.restrict h) h2 := by
          apply PartialPoint.ext; funext Y f hf
          exact (uaPartToA_map (homRestrictShift h f)
            ((bdry_bot_iff_of_hom (homRestrict e₁ (h.hom ≫ f))).mp h1)
            ((bdry_bot_iff_of_hom (homRestrict e₂ f)).mp h2) _).symm
        have hstep : ∀ {χ' : (productInterval D).facePresheaf.obj (bdryBase e₂).obj}
            {b' : B.ty.obj (bdryBase e₂)}
            (t₁ t₂ : PartialPoint (productInterval D) A.ty (bdryBase e₂) χ')
            (ht' : t₁ = t₂)
            (p₁ : PartialFiberPath (productInterval D) w (bdryBase e₂) b' χ' t₁)
            (p₂ : PartialFiberPath (productInterval D) w (bdryBase e₂) b' χ' t₂),
            (∀ {Y} (f : e₂.obj ⟶ Y) (hf) {W} (l : Y ⟶ W) (s),
              (p₁.path f hf).atI l s = (p₂.path f hf).atI l s) →
            (hw.path b' χ' t₁ p₁).atI k r = (hw.path b' χ' t₂ p₂).atI k r := by
          rintro χ' b' t₁ _ rfl p₁ p₂ hp
          have : p₁ = p₂ := by
            apply PartialFiberPath.ext; funext Y f hf; apply FiberPath.ext; funext W l s
            exact hp f hf l s
          subst this; rfl
        exact hstep _ _ ht _ _ fun {_Y} f hf {_W} l s ↦ rfl
      · have h2 : bdryCoord e₂ ≠ (⊥ : (productInterval D).carrier.obj e₂.obj) :=
          fun hc ↦ h1 ((bdry_bot_iff_of_hom h).mpr hc)
        simp only [h1, h2, ↓reduceDIte]
        refine (hid.path_natural (bdryBaseHom h) b χ (uaPointB t h1) (uaPathB w p h1) k r).trans ?_
        have ht : (uaPointB t h1).restrict (bdryBaseHom h) = uaPointB (t.restrict h) h2 := by
          apply PartialPoint.ext; funext Y f hf
          exact (uaPartToB_map (homRestrictShift h f)
            (fun hc ↦ h1 ((bdry_bot_iff_of_hom (homRestrict e₁ (h.hom ≫ f))).mpr hc))
            (fun hc ↦ h2 ((bdry_bot_iff_of_hom (homRestrict e₂ f)).mpr hc)) _).symm
        have hstep : ∀ {χ' : (productInterval D).facePresheaf.obj (bdryBase e₂).obj}
            {b' : B.ty.obj (bdryBase e₂)}
            (t₁ t₂ : PartialPoint (productInterval D) B.ty (bdryBase e₂) χ')
            (ht' : t₁ = t₂)
            (p₁ : PartialFiberPath (productInterval D) (𝟙 B.ty) (bdryBase e₂) b' χ' t₁)
            (p₂ : PartialFiberPath (productInterval D) (𝟙 B.ty) (bdryBase e₂) b' χ' t₂),
            (∀ {Y} (f : e₂.obj ⟶ Y) (hf) {W} (l : Y ⟶ W) (s),
              (p₁.path f hf).atI l s = (p₂.path f hf).atI l s) →
            (hid.path b' χ' t₁ p₁).atI k r = (hid.path b' χ' t₂ p₂).atI k r := by
          rintro χ' b' t₁ _ rfl p₁ p₂ hp
          have : p₁ = p₂ := by
            apply PartialFiberPath.ext; funext Y f hf; apply FiberPath.ext; funext W l s
            exact hp f hf l s
          subst this; rfl
        exact hstep _ _ ht _ _ fun {_Y} f hf {_W} l s ↦ rfl }

/-- Univalence line `Glue [(i = 0) ↦ (A, w), (i = 1) ↦ (B, id)] B` over `Γ ▷ 𝕀`
(Section 3.2, line 943; Cohen et al. 2016, §7.2). -/
noncomputable def uaFibTy {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    (A B : FibTy.{u, v, max u v w, max u v w₁} (productInterval D) Γ)
    (w : A.ty ⟶ B.ty) (hw : IsEquivMap (productInterval D) w) :
    FibTy.{u, v, max u v w, max u v w₁} (productInterval D)
      (extCtx Γ (intervalTy (productInterval D) Γ)) :=
  ⟨glueTy (bdryFace Γ) (uaPartTy A.ty B.ty)
      (substTy (projCtx Γ (intervalTy (productInterval D) Γ)) B.ty) (uaPartMap w),
   glueCompStruct (bdryFace Γ) (uaPartTy A.ty B.ty)
      (substTy (projCtx Γ (intervalTy (productInterval D) Γ)) B.ty) (uaPartMap w)
      (uaPartComp A B)
      (substCompStruct (projCtx Γ (intervalTy (productInterval D) Γ)) B.comp)
      (uaPartEquiv A B w hw)⟩

private def substZeroToBdry (Γ : PshCtx.{u, v, max u v w} (Cube × D)) :
    Γ ⟶ bdryCtx Γ where
  app X := TypeCat.ofHom fun γ ↦
    ⟨⟨γ, (⊥ : (productInterval D).carrier.obj X)⟩, ULift.up (PLift.up (by
      refine Sieve.ext fun Y f ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      apply (faceSup_arrows D _ _ f).mpr
      left
      change (productInterval D).carrier.map f.op (dmRev (⊥ : _)) = ⊤
      rw [dmRev_bot, (productInterval D).map_top]))⟩
  naturality {_X _Y} h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun γ ↦ by
    apply Sigma.ext
    · apply Sigma.ext
      · rfl
      · exact heq_of_eq ((productInterval D).map_bot h)
    · apply heq_of_eq; rfl

private def substOneToBdry (Γ : PshCtx.{u, v, max u v w} (Cube × D)) :
    Γ ⟶ bdryCtx Γ where
  app X := TypeCat.ofHom fun γ ↦
    ⟨⟨γ, (⊤ : (productInterval D).carrier.obj X)⟩, ULift.up (PLift.up (by
      refine Sieve.ext fun Y f ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      apply (faceSup_arrows D _ _ f).mpr
      right
      change (productInterval D).carrier.map f.op (⊤ : _) = ⊤
      rw [(productInterval D).map_top]))⟩
  naturality {_X _Y} h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun γ ↦ by
    apply Sigma.ext
    · apply Sigma.ext
      · rfl
      · exact heq_of_eq ((productInterval D).map_top h)
    · apply heq_of_eq; rfl

private theorem compStruct_heq_of_comp {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {F₁ F₂ : PshTy.{u, v, max u v w, max u v w₁} Γ} (hF : F₁ = F₂)
    (c₁ : CompStruct (productInterval D) Γ F₁) (c₂ : CompStruct (productInterval D) Γ F₂)
    (hcomp : ∀ {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
      (φ : (productInterval D).facePresheaf.obj X)
      (u : PartialLine (productInterval D) F₁ γ φ) (a₀ : F₁.obj (γ.elem (𝟙 X) ⊥))
      (ha₀ : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
        (hf : ((productInterval D).faceSieve φ).arrows f.unop),
        F₁.map (γ.homBot f) a₀ = u.atI f ⊥ hf),
      HEq (c₁.comp γ φ u a₀ ha₀)
        (c₂.comp γ φ (cast (by rw [hF]) u) (cast (by rw [hF]) a₀) (by cases hF; exact ha₀))) :
    HEq c₁ c₂ := by
  subst hF
  apply heq_of_eq; apply CompStruct.ext; funext X γ φ u a₀ ha₀
  exact eq_of_heq (hcomp γ φ u a₀ ha₀)

/-- Strict `0`-endpoint law: `(uaFibTy A B w hw)[0/i] = A`. -/
theorem uaFibTy_substZero {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    (A B : FibTy.{u, v, max u v w, max u v w₁} (productInterval D) Γ)
    (w : A.ty ⟶ B.ty) (hw : IsEquivMap (productInterval D) w) :
    substFibTy (substZero.{u, v, w} (productInterval D) Γ) (uaFibTy A B w hw) = A := by
  have hfac : substZero.{u, v, w} (productInterval D) Γ =
      substZeroToBdry Γ ≫ projCtx _ (isTrueTy.{u, v, max u v w, 0} (bdryFace Γ)) := rfl
  rw [hfac, substFibTy_comp]
  have hglue : substFibTy (projCtx _ (isTrueTy.{u, v, max u v w, 0} (bdryFace Γ)))
      (uaFibTy A B w hw) = ⟨uaPartTy A.ty B.ty, uaPartComp A B⟩ := by
    apply FibTy.ext
    · exact substTy_glueTy_eq _ _ _ _
    · exact substCompStruct_glueCompStruct_eq _ _ _ _ _ _ _
  rw [hglue]
  have hty : substTy (substZeroToBdry Γ) (uaPartTy A.ty B.ty) = A.ty := by
    refine CategoryTheory.Functor.ext (fun e ↦ ?_) fun e₁ e₂ h ↦ ?_
    · exact ite_pos' (rfl : (⊥ : (productInterval D).carrier.obj e.obj) = ⊥)
    · refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
      have hRhs : ∀ {α β γ δ : Type (max u v w₁)} (hα : α = β) (f : β ⟶ γ) (hγ : γ = δ) (z : α),
          (ConcreteCategory.hom (eqToHom hα ≫ f ≫ eqToHom hγ)) z = cast hγ (f (cast hα z)) := by
        rintro α _ γ _ rfl f rfl z; rfl
      rw [substTy_map_eq]
      have hb1 : bdryCoord ((substZeroToBdry Γ).mapElements.obj e₁) = ⊥ := rfl
      exact (dite_pos' hb1).trans (hRhs _ (A.ty.map h) _ x).symm
  apply FibTy.ext
  · exact hty
  · refine compStruct_heq_of_comp hty _ _ fun {X} γ φ u a₀ ha₀ ↦ ?_
    have hcast_eq : ∀ {α β : Type (max u v w₁)} (h : α = β) (x : α), HEq (cast h x) x := by
      rintro α _ rfl x; rfl
    rw [substFibTy_comp_eq, substCompStruct_comp]
    dsimp only [uaPartComp]
    have hb0 : bdryCoord ((γ.postcomp (substZeroToBdry Γ)).elem (𝟙 X) ⊥) = ⊥ := rfl
    refine (heq_of_eq (dite_pos' hb0)).trans ?_
    refine (hcast_eq _ _).trans ?_
    apply A.comp.comp_congr rfl rfl
    · exact PartialLine.heq_of_atI_heq rfl rfl fun {Y} f r hf₁ _ ↦ by
        have aux : ∀ {F₁ F₂ : PshTy Γ} (hF : F₁ = F₂) (v : PartialLine (productInterval D) F₁ γ φ),
            HEq (v.atI f r hf₁)
              ((cast (by rw [hF]) v : PartialLine (productInterval D) F₂ γ φ).atI f r hf₁) := by
          rintro F₁ _ rfl v; rfl
        exact (hcast_eq _ _).trans (aux hty u)
    · exact (hcast_eq _ _).trans (hcast_eq _ _).symm
    · intro Y f hf
      exact (map_eq_of_hom_eq A.ty rfl _).trans
        ((uaPartToA_map ((γ.postcomp (substZeroToBdry Γ)).homBot f) hb0
          ((bdry_path_bot_iff (γ.postcomp (substZeroToBdry Γ)) f ⊥).mpr hb0) a₀).symm.trans
          (congrArg (uaPartToA _) (ha₀ f hf)))
    · intro Y f hf
      have aux : ∀ {F₁ F₂ : PshTy Γ} (hF : F₁ = F₂) (v : PartialLine (productInterval D) F₁ γ φ)
          (x₀ : F₁.obj (γ.elem (𝟙 X) ⊥))
          (hx₀ : ∀ {Y} (f : X ⟶ Y) (hf : ((productInterval D).faceSieve φ).arrows f.unop),
            F₁.map (γ.homBot f) x₀ = v.atI f ⊥ hf),
          F₂.map (γ.homBot f) (cast (by rw [hF]) x₀) =
            (cast (by rw [hF]) v : PartialLine (productInterval D) F₂ γ φ).atI f ⊥ hf := by
        rintro F₁ _ rfl v x₀ hx₀; exact hx₀ f hf
      exact aux hty u a₀ ha₀

/-- Strict `1`-endpoint law: `(uaFibTy A B w hw)[1/i] = B`. -/
theorem uaFibTy_substOne {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    (A B : FibTy.{u, v, max u v w, max u v w₁} (productInterval D) Γ)
    (w : A.ty ⟶ B.ty) (hw : IsEquivMap (productInterval D) w) :
    substFibTy (substOne.{u, v, w} (productInterval D) Γ) (uaFibTy A B w hw) = B := by
  have hfac : substOne.{u, v, w} (productInterval D) Γ =
      substOneToBdry Γ ≫ projCtx _ (isTrueTy.{u, v, max u v w, 0} (bdryFace Γ)) := rfl
  rw [hfac, substFibTy_comp]
  have hglue : substFibTy (projCtx _ (isTrueTy.{u, v, max u v w, 0} (bdryFace Γ)))
      (uaFibTy A B w hw) = ⟨uaPartTy A.ty B.ty, uaPartComp A B⟩ := by
    apply FibTy.ext
    · exact substTy_glueTy_eq _ _ _ _
    · exact substCompStruct_glueCompStruct_eq _ _ _ _ _ _ _
  rw [hglue]
  have hne : ∀ (X : (Cube × D)ᵒᵖ),
      (⊤ : (productInterval D).carrier.obj X) ≠ (⊥ : (productInterval D).carrier.obj X) :=
    fun X h ↦ (productInterval_isDisjunctive D X).bot_ne_top h.symm
  have hty : substTy (substOneToBdry Γ) (uaPartTy A.ty B.ty) = B.ty := by
    refine CategoryTheory.Functor.ext (fun e ↦ ?_) fun e₁ e₂ h ↦ ?_
    · exact ite_neg' (hne e.obj)
    · refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
      have hRhs : ∀ {α β γ δ : Type (max u v w₁)} (hα : α = β) (f : β ⟶ γ) (hγ : γ = δ) (z : α),
          (ConcreteCategory.hom (eqToHom hα ≫ f ≫ eqToHom hγ)) z = cast hγ (f (cast hα z)) := by
        rintro α _ γ _ rfl f rfl z; rfl
      rw [substTy_map_eq]
      have hb1 : bdryCoord ((substOneToBdry Γ).mapElements.obj e₁) ≠ ⊥ := hne e₁.obj
      exact (dite_neg' hb1).trans (hRhs _ (B.ty.map h) _ x).symm
  apply FibTy.ext
  · exact hty
  · refine compStruct_heq_of_comp hty _ _ fun {X} γ φ u a₀ ha₀ ↦ ?_
    have hcast_eq : ∀ {α β : Type (max u v w₁)} (h : α = β) (x : α), HEq (cast h x) x := by
      rintro α _ rfl x; rfl
    rw [substFibTy_comp_eq, substCompStruct_comp]
    dsimp only [uaPartComp]
    have hb0 : bdryCoord ((γ.postcomp (substOneToBdry Γ)).elem (𝟙 X) ⊥) ≠ ⊥ := hne X
    refine (heq_of_eq (dite_neg' hb0)).trans ?_
    refine (hcast_eq _ _).trans ?_
    apply B.comp.comp_congr rfl rfl
    · exact PartialLine.heq_of_atI_heq rfl rfl fun {Y} f r hf₁ _ ↦ by
        have aux : ∀ {F₁ F₂ : PshTy Γ} (hF : F₁ = F₂) (v : PartialLine (productInterval D) F₁ γ φ),
            HEq (v.atI f r hf₁)
              ((cast (by rw [hF]) v : PartialLine (productInterval D) F₂ γ φ).atI f r hf₁) := by
          rintro F₁ _ rfl v; rfl
        exact (hcast_eq _ _).trans (aux hty u)
    · exact (hcast_eq _ _).trans (hcast_eq _ _).symm
    · intro Y f hf
      exact (map_eq_of_hom_eq B.ty rfl _).trans
        ((uaPartToB_map ((γ.postcomp (substOneToBdry Γ)).homBot f) hb0
          (fun hc ↦ hb0 ((bdry_path_bot_iff (γ.postcomp (substOneToBdry Γ)) f ⊥).mp hc))
          a₀).symm.trans (congrArg (uaPartToB _) (ha₀ f hf)))
    · intro Y f hf
      have aux : ∀ {F₁ F₂ : PshTy Γ} (hF : F₁ = F₂) (v : PartialLine (productInterval D) F₁ γ φ)
          (x₀ : F₁.obj (γ.elem (𝟙 X) ⊥))
          (hx₀ : ∀ {Y} (f : X ⟶ Y) (hf : ((productInterval D).faceSieve φ).arrows f.unop),
            F₁.map (γ.homBot f) x₀ = v.atI f ⊥ hf),
          F₂.map (γ.homBot f) (cast (by rw [hF]) x₀) =
            (cast (by rw [hF]) v : PartialLine (productInterval D) F₂ γ φ).atI f ⊥ hf := by
        rintro F₁ _ rfl v x₀ hx₀; exact hx₀ f hf
      exact aux hty u a₀ ha₀

/-- Univalence path term `ua w : Path 𝒰^ω_f (codeFibTy A) (codeFibTy B)`
(Section 3.2, line 943). -/
noncomputable def uaPath {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    (A B : FibTy.{u, v, max u v w, max u v w₁} (productInterval D) Γ)
    (w : A.ty ⟶ B.ty) (hw : IsEquivMap (productInterval D) w) :
    PshTm Γ (pathTy (productInterval D)
      (fibUniverseTy.{u, v, max u v w₁, max u v w} (productInterval D) Γ)
      (codeFibTy A) (codeFibTy B)) where
  eval e :=
    let u := codeFibTy (uaFibTy A B w hw)
    { atI := fun {Y} f r ↦
        u.eval (elMk Y (extPair (intervalTy (productInterval D) Γ) (Γ.map f e.val) r))
      natural := fun {Y Z} f k r ↦ by
        let ΓI := extCtx Γ (intervalTy (productInterval D) Γ)
        let eY : ΓI.Elements :=
          elMk Y (extPair (intervalTy (productInterval D) Γ) (Γ.map f e.val) r)
        let eZ : ΓI.Elements := elMk Z (extPair (intervalTy (productInterval D) Γ)
          (Γ.map (f ≫ k) e.val) ((productInterval D).carrier.map k r))
        let hm : eY ⟶ eZ := elHom k (by
          change (⟨Γ.map k (Γ.map f e.val), (productInterval D).carrier.map k r⟩ : ΓI.obj Z) =
            ⟨Γ.map (f ≫ k) e.val, (productInterval D).carrier.map k r⟩
          exact Sigma.ext (map_comp_apply Γ f k e.val).symm (heq_of_eq rfl))
        exact u.naturality hm
      at_zero := fun {Y} f ↦
        congrArg (fun t : PshTm Γ _ ↦ t.eval (elemRestrict e f))
          ((codeFibTy_substFibTy (substZero.{u, v, w} (productInterval D) Γ)
            (uaFibTy A B w hw)).trans (congrArg codeFibTy (uaFibTy_substZero A B w hw)))
      at_one := fun {Y} f ↦
        congrArg (fun t : PshTm Γ _ ↦ t.eval (elemRestrict e f))
          ((codeFibTy_substFibTy (substOne.{u, v, w} (productInterval D) Γ)
            (uaFibTy A B w hw)).trans (congrArg codeFibTy (uaFibTy_substOne A B w hw))) }
  naturality {e₁ e₂} h := by
    apply PathElem.ext; funext Y f r
    let ΓI := extCtx Γ (intervalTy (productInterval D) Γ)
    let eY1 : ΓI.Elements :=
      elMk Y (extPair (intervalTy (productInterval D) Γ) (Γ.map (h.hom ≫ f) e₁.val) r)
    let eY2 : ΓI.Elements :=
      elMk Y (extPair (intervalTy (productInterval D) Γ) (Γ.map f e₂.val) r)
    let hm : eY1 ⟶ eY2 := elHom (𝟙 Y) (by
      change (⟨Γ.map (𝟙 Y) (Γ.map (h.hom ≫ f) e₁.val),
          (productInterval D).carrier.map (𝟙 Y) r⟩ : ΓI.obj Y) =
        ⟨Γ.map f e₂.val, r⟩
      exact Sigma.ext (by rw [map_id_apply, map_comp_apply Γ, h.map_val])
        (heq_of_eq (map_id_apply (productInterval D).carrier r)))
    exact (codeFibTy (uaFibTy A B w hw)).naturality hm

/-- Reversed line of fibrant types over `Γ ▷ 𝕀` extracted from a path `p : Path 𝒰^ω_f a b`. -/
private def revPathLineTm {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {a b : PshTm Γ (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ)}
    (p : PshTm Γ (pathTy (productInterval D)
      (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ) a b)) :
    PshTm (extCtx Γ (intervalTy (productInterval D) Γ))
      (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D)
        (extCtx Γ (intervalTy (productInterval D) Γ))) where
  eval e := (p.eval (elMk e.obj e.val.1)).atI (𝟙 e.obj) (dmRev e.val.2)
  naturality {e₁ e₂} h := by
    have hnat1 := (p.eval (elMk e₁.obj e₁.val.1)).natural (𝟙 e₁.obj) h.hom (dmRev e₁.val.2)
    have hnatp := p.naturality (elHom h.hom (congrArg Sigma.fst h.map_val) :
      elMk e₁.obj e₁.val.1 ⟶ elMk e₂.obj e₂.val.1)
    have hr : (productInterval D).carrier.map h.hom e₁.val.2 = e₂.val.2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp h.map_val).2
    have h2 := congrArg (fun q : PathElem _ _ _ _ (elMk e₂.obj e₂.val.1) ↦
      q.atI (𝟙 e₂.obj) (dmRev e₂.val.2)) hnatp
    refine hnat1.trans ?_
    rw [(productInterval D).map_dmRev h.hom e₁.val.2, hr]
    have h3 : substFibTy (yoneda.map (𝟙 e₂.obj).unop)
        ((p.eval (elMk e₁.obj e₁.val.1)).atI (h.hom ≫ 𝟙 e₂.obj) (dmRev e₂.val.2)) =
        (p.eval (elMk e₂.obj e₂.val.1)).atI (𝟙 e₂.obj) (dmRev e₂.val.2) := h2
    have h3' : (p.eval (elMk e₁.obj e₁.val.1)).atI (h.hom ≫ 𝟙 e₂.obj) (dmRev e₂.val.2) =
        (p.eval (elMk e₂.obj e₂.val.1)).atI (𝟙 e₂.obj) (dmRev e₂.val.2) := by
      have hid : yoneda.map (𝟙 e₂.obj).unop = 𝟙 (yoneda.obj e₂.obj.unop) := by
        rw [unop_id, yoneda.map_id]
      exact (substFibTy_id _).symm.trans ((congrArg (fun m ↦ substFibTy m _) hid.symm).trans h3)
    have h4 : (p.eval (elMk e₁.obj e₁.val.1)).atI (𝟙 e₁.obj ≫ h.hom) (dmRev e₂.val.2) =
        (p.eval (elMk e₁.obj e₁.val.1)).atI (h.hom ≫ 𝟙 e₂.obj) (dmRev e₂.val.2) := by
      congr 1; simp
    exact h4.trans h3'

private theorem revPathLineTm_substOne {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {a b : PshTm Γ (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ)}
    (p : PshTm Γ (pathTy (productInterval D)
      (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ) a b)) :
    substTm (substOne.{u, v, w} (productInterval D) Γ) (revPathLineTm p) = a := by
  apply PshTm.ext; funext e
  change (p.eval e).atI (𝟙 e.obj) (dmRev (⊤ : _)) = a.eval e
  rw [dmRev_top, (p.eval e).at_zero (𝟙 e.obj)]
  have hnat := a.naturality (homRestrict e (𝟙 e.obj))
  exact hnat.symm.trans (map_id_apply (fibUniverse (productInterval D)) (a.eval e))

private theorem revPathLineTm_substZero {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {a b : PshTm Γ (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ)}
    (p : PshTm Γ (pathTy (productInterval D)
      (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ) a b)) :
    substTm (substZero.{u, v, w} (productInterval D) Γ) (revPathLineTm p) = b := by
  apply PshTm.ext; funext e
  change (p.eval e).atI (𝟙 e.obj) (dmRev (⊥ : _)) = b.eval e
  rw [dmRev_bot, (p.eval e).at_one (𝟙 e.obj)]
  have hnat := b.naturality (homRestrict e (𝟙 e.obj))
  exact hnat.symm.trans (map_id_apply (fibUniverse (productInterval D)) (b.eval e))

/-- Path-to-equivalence map `pathToEquiv : Path 𝒰^ω_f a b → (El a ⟶ El b)` via backward Kan
transport along the reversed path. -/
noncomputable def pathToEquiv {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {a b : PshTm Γ (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ)}
    (p : PshTm Γ (pathTy (productInterval D)
      (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ) a b)) :
    elFib a ⟶ elFib b :=
  eqToHom ((elFib_substTm (substOne.{u, v, w} (productInterval D) Γ) (revPathLineTm p)).symm.trans
      (congrArg elFib (revPathLineTm_substOne p))).symm ≫
    backFillTransport (productInterval_isDisjunctive D) (compFib (revPathLineTm p)) ≫
    eqToHom ((elFib_substTm (substZero.{u, v,
      w} (productInterval D) Γ) (revPathLineTm p)).symm.trans
      (congrArg elFib (revPathLineTm_substZero p)))

/-- `pathToEquiv p : El a ⟶ El b` carries a cubical equivalence structure (`IsEquivMap`). -/
noncomputable def pathToEquiv_isEquiv {Γ : PshCtx.{u, v, max u v w} (Cube × D)}
    {a b : PshTm Γ (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ)}
    (p : PshTm Γ (pathTy (productInterval D)
      (fibUniverseTy.{u, v, w₁, max u v w} (productInterval D) Γ) a b)) :
    IsEquivMap (productInterval D) (pathToEquiv p) := by
  have h1 : elFib a = substTy (substOne.{u, v, w} (productInterval D) Γ)
      (elFib (revPathLineTm p)) :=
    ((elFib_substTm (substOne.{u, v, w} (productInterval D) Γ) (revPathLineTm p)).symm.trans
      (congrArg elFib (revPathLineTm_substOne p))).symm
  have h2 : substTy (substZero.{u, v, w} (productInterval D) Γ)
      (elFib (revPathLineTm p)) = elFib b :=
    (elFib_substTm (substZero.{u, v, w} (productInterval D) Γ) (revPathLineTm p)).symm.trans
      (congrArg elFib (revPathLineTm_substZero p))
  have hstep : ∀ {T₁ T₂ A₁ A₂ : PshTy Γ} (hT : T₁ = T₂) (hA : A₁ = A₂) (f : T₂ ⟶ A₁),
      IsEquivMap (productInterval D) f →
      IsEquivMap (productInterval D) (eqToHom hT ≫ f ≫ eqToHom hA) := by
    rintro T₁ _ A₁ _ rfl rfl f hf
    simpa [eqToHom_refl, Category.id_comp, Category.comp_id] using hf
  exact hstep h1 h2 _ (backFillEquiv (productInterval_isDisjunctive D) (compFib (revPathLineTm p)))

end UaAndPathToEquiv

end Papers.arxiv_1606_05223
