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

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Products.Basic
public import Papers.arxiv_1606_05223.Faces

/-!
# Presheaf Models over Product Sites `Cube × D` and the Internal Universal Quantifier `∀`

This module formalizes the concrete presheaf models `widehat(Cube × D)` from Section 3.1
(lines 884–895) and Section 3.2 (lines 917–918) of Birkedal et al., *Guarded Cubical Type
Theory: Path Equality for Guarded Recursion* (`arXiv:1606.05223`).

## Main definitions

- `projCube`: projection functor `π : Cube × D ⥤ Cube`.
- `pullbackCube`: precomposition functor `π^* : (Cubeᵒᵖ ⥤ Type w) ⥤ ((Cube × D)ᵒᵖ ⥤ Type w)`.
- `pushforwardCube`: right adjoint `π_*` taking limits along `Dᵒᵖ`.
- `leftPushforwardCube`: left adjoint `π_!` taking colimits along `Dᵒᵖ`.
- `productInterval`: the lifted interval `π^*(𝕀)` as an `InternalDeMorganAlgebra (Cube × D)`.
- `faceExp`: the internal exponential `(𝕀 ⟹ 𝔽)` in `widehat(Cube × D)`.
- `constFace`: the constant face morphism `𝔽 ⟶ (𝕀 ⟹ 𝔽)`.
- `forallFace`: the internal right adjoint `∀ : (𝕀 ⟹ 𝔽) ⟶ 𝔽`.

## Main results

- `pullbackPushforwardAdjunction` and `leftPushforwardPullbackAdjunction`: `π_! ⊣ π^* ⊣ π_*`
  constituting the essential geometric morphism `widehat(Cube × D) → widehat(Cube)`.
- `productInterval_isDisjunctive`: `π^*(𝕀)` satisfies the finitary disjunction property.
- `productInterval_connected`: every natural family `y(I, d) × 𝕀 ⟶ const α` is constant in `𝕀`.
- `constFace_le_iff_le_forallFace`: internal adjunction `constFace φ ≤ ψ ↔ φ ≤ forallFace ψ`
  in `widehat(Cube × D)` (for any category `D`, hence in particular any small category `D`
  with an initial object).
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w

/-! ### Essential Geometric Morphism `widehat(Cube × D) → widehat(Cube)` -/

section ProductProjection

variable (D : Type u) [Category.{v} D]

/-- Helper constructing an opposite morphism `op (I, d₂) ⟶ op (J, d₁)` in `(Cube × D)ᵒᵖ`. -/
@[expose]
def prodOpHom {D : Type u} [Category.{v} D] {I J : Cube} {d₁ d₂ : D}
    (f : J ⟶ I) (g : d₁ ⟶ d₂) : op (I, d₂) ⟶ op (J, d₁) :=
  Quiver.Hom.op ((f, g) : (J, d₁) ⟶ (I, d₂))

theorem prodOpHom_comp {D : Type u} [Category.{v} D] {I J K : Cube} {d₁ d₂ d₃ : D}
    (f : J ⟶ I) (g : d₂ ⟶ d₃) (h : K ⟶ J) (k : d₁ ⟶ d₂) :
    prodOpHom f g ≫ prodOpHom h k = prodOpHom (h ≫ f) (k ≫ g) := by
  simp only [prodOpHom, ← op_comp]
  rfl

/-- The projection functor `π : Cube × D ⥤ Cube`. -/
@[expose]
def projCube : Cube × D ⥤ Cube := CategoryTheory.Prod.fst Cube D

/-- Precomposition `π^* : (Cubeᵒᵖ ⥤ Type w) ⥤ ((Cube × D)ᵒᵖ ⥤ Type w)`. -/
@[expose]
def pullbackCube : (Cubeᵒᵖ ⥤ Type w) ⥤ ((Cube × D)ᵒᵖ ⥤ Type w) :=
  (Functor.whiskeringLeft _ _ (Type w)).obj (projCube D).op

/-- A section of `F : (Cube × D)ᵒᵖ ⥤ Type (max u w)` along `D` at cube stage `I`. -/
@[ext]
structure FiberSection (F : (Cube × D)ᵒᵖ ⥤ Type (max u w)) (I : Cube) where
  /-- Component at each object `d : D`. -/
  val : ∀ d : D, F.obj (op (I, d))
  /-- Compatibility with morphisms in `D`. -/
  natural : ∀ {d₁ d₂ : D} (g : d₁ ⟶ d₂),
    F.map (prodOpHom (𝟙 I) g) (val d₂) = val d₁

/-- Right adjoint `π_* : ((Cube × D)ᵒᵖ ⥤ Type (max u w)) ⥤ (Cubeᵒᵖ ⥤ Type (max u w))`
taking limits along `Dᵒᵖ` (Section 3.1, line 894). -/
@[expose]
def pushforwardCube :
    ((Cube × D)ᵒᵖ ⥤ Type (max u w)) ⥤ (Cubeᵒᵖ ⥤ Type (max u w)) where
  obj F :=
    { obj := fun I ↦ FiberSection D F I.unop
      map := fun {I J} f ↦ TypeCat.ofHom fun s ↦
        { val := fun d ↦ F.map (prodOpHom f.unop (𝟙 d)) (s.val d)
          natural := fun {d₁ d₂} g ↦ by
            have h1 :
                prodOpHom f.unop (𝟙 d₂) ≫ prodOpHom (𝟙 J.unop) g =
                prodOpHom (𝟙 I.unop) g ≫ prodOpHom f.unop (𝟙 d₁) := by
              rw [prodOpHom_comp, prodOpHom_comp, Category.id_comp, Category.comp_id,
                Category.comp_id, Category.id_comp]
            calc F.map (prodOpHom (𝟙 J.unop) g) (F.map (prodOpHom f.unop (𝟙 d₂)) (s.val d₂))
                = F.map (prodOpHom f.unop (𝟙 d₂) ≫ prodOpHom (𝟙 J.unop) g) (s.val d₂) := by
                  rw [F.map_comp]; rfl
              _ = F.map (prodOpHom (𝟙 I.unop) g ≫ prodOpHom f.unop (𝟙 d₁)) (s.val d₂) := by
                  rw [h1]
              _ = F.map (prodOpHom f.unop (𝟙 d₁)) (F.map (prodOpHom (𝟙 I.unop) g) (s.val d₂)) := by
                  rw [F.map_comp]; rfl
              _ = F.map (prodOpHom f.unop (𝟙 d₁)) (s.val d₁) := by
                  rw [s.natural g] }
      map_id := fun I ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦
        FiberSection.ext <| funext fun d ↦ by
          change F.map (𝟙 (op (I.unop, d))) (s.val d) = s.val d
          rw [F.map_id]; rfl
      map_comp := fun {I J K} f g ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦
        FiberSection.ext <| funext fun d ↦ by
          have hcomp :
              prodOpHom f.unop (𝟙 d) ≫ prodOpHom g.unop (𝟙 d) =
              prodOpHom (g.unop ≫ f.unop) (𝟙 d) := by
            rw [prodOpHom_comp, Category.comp_id]
          change F.map (prodOpHom (g.unop ≫ f.unop) (𝟙 d)) (s.val d) =
            F.map (prodOpHom g.unop (𝟙 d)) (F.map (prodOpHom f.unop (𝟙 d)) (s.val d))
          rw [← hcomp, F.map_comp]
          rfl }
  map {F G} α :=
    { app := fun I ↦ TypeCat.ofHom fun s ↦
        { val := fun d ↦ α.app (op (I.unop, d)) (s.val d)
          natural := fun {d₁ d₂} g ↦ by
            have hnat := NatTrans.naturality_apply α (prodOpHom (𝟙 I.unop) g) (s.val d₂)
            change G.map (prodOpHom (𝟙 I.unop) g) (α.app (op (I.unop, d₂)) (s.val d₂)) =
              α.app (op (I.unop, d₁)) (s.val d₁)
            rw [← s.natural g]
            exact hnat.symm }
      naturality := fun {I J} f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦
        FiberSection.ext <| funext fun d ↦
          NatTrans.naturality_apply α (prodOpHom f.unop (𝟙 d)) (s.val d) }
  map_id _ := NatTrans.ext <| funext fun _ ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

/-- The geometric-morphism adjunction `π^* ⊣ π_*` (Section 3.1, line 894). -/
def pullbackPushforwardAdjunction :
    pullbackCube.{u, v, max u w} D ⊣ pushforwardCube.{u, v, w} D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := fun α ↦
            { app := fun I ↦ TypeCat.ofHom fun x ↦
                FiberSection.mk (fun d ↦ α.app (op (I.unop, d)) x) (fun {d₁ d₂} g ↦ by
                  have hnat := NatTrans.naturality_apply α (prodOpHom (𝟙 I.unop) g) x
                  have hleft : ((pullbackCube D).obj G).map (prodOpHom (𝟙 I.unop) g) x = x := by
                    change G.map (𝟙 I) x = x
                    rw [G.map_id]; rfl
                  rw [hleft] at hnat
                  exact hnat.symm)
              naturality := fun {I J} f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦
                FiberSection.ext <| funext fun d ↦
                  NatTrans.naturality_apply α (prodOpHom f.unop (𝟙 d)) x }
          invFun := fun β ↦
            { app := fun p ↦ TypeCat.ofHom fun x ↦
                (β.app (op p.unop.1) x : FiberSection D F p.unop.1).val p.unop.2
              naturality := fun {p q} fg ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
                have hnat : (β.app (op q.unop.1) (G.map fg.unop.1.op x) :
                    FiberSection D F q.unop.1) =
                    ((pushforwardCube D).obj F).map fg.unop.1.op (β.app (op p.unop.1) x) :=
                  NatTrans.naturality_apply β fg.unop.1.op x
                have hval := congrArg (fun s : FiberSection D F q.unop.1 ↦ s.val q.unop.2) hnat
                have hstep := (β.app (op p.unop.1) x : FiberSection D F p.unop.1).natural fg.unop.2
                have hswap :
                    prodOpHom (𝟙 p.unop.1) fg.unop.2 ≫ prodOpHom fg.unop.1 (𝟙 q.unop.2) = fg := by
                  rw [prodOpHom_comp, Category.comp_id, Category.id_comp]
                  rfl
                change (β.app (op q.unop.1) (G.map fg.unop.1.op x) :
                    FiberSection D F q.unop.1).val q.unop.2 =
                  F.map fg ((β.app (op p.unop.1) x : FiberSection D F p.unop.1).val p.unop.2)
                rw [← hswap, F.map_comp]
                change (β.app (op q.unop.1) (G.map fg.unop.1.op x) :
                    FiberSection D F q.unop.1).val q.unop.2 =
                  F.map (prodOpHom fg.unop.1 (𝟙 q.unop.2))
                    (F.map (prodOpHom (𝟙 p.unop.1) fg.unop.2)
                      ((β.app (op p.unop.1) x : FiberSection D F p.unop.1).val p.unop.2))
                rw [hstep]
                exact hval }
          left_inv := fun _ ↦ NatTrans.ext <| funext fun _ ↦
            TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
          right_inv := fun _ ↦ NatTrans.ext <| funext fun _ ↦
            TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ NatTrans.ext <| funext fun _ ↦
        TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ NatTrans.ext <| funext fun _ ↦
        TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl }

/-- Generating relation for fiberwise colimits along `Dᵒᵖ`. -/
@[expose]
def FiberRel (F : (Cube × D)ᵒᵖ ⥤ Type (max u w)) (I : Cube)
    (p q : Σ d : D, F.obj (op (I, d))) : Prop :=
  ∃ g : p.1 ⟶ q.1, F.map (prodOpHom (𝟙 I) g) q.2 = p.2

/-- Left adjoint `π_! : ((Cube × D)ᵒᵖ ⥤ Type (max u w)) ⥤ (Cubeᵒᵖ ⥤ Type (max u w))`
taking colimits along `Dᵒᵖ`, making `π^* ⊣ π_*` an essential geometric morphism. -/
@[expose]
def leftPushforwardCube :
    ((Cube × D)ᵒᵖ ⥤ Type (max u w)) ⥤ (Cubeᵒᵖ ⥤ Type (max u w)) where
  obj F :=
    { obj := fun I ↦ Quot (FiberRel D F I.unop)
      map := fun {I J} f ↦ TypeCat.ofHom <| Quot.lift
        (fun p : Σ d : D, F.obj (op (I.unop, d)) ↦
          Quot.mk (FiberRel D F J.unop) ⟨p.1, F.map (prodOpHom f.unop (𝟙 p.1)) p.2⟩)
        (fun p q ⟨g, hg⟩ ↦ Quot.sound ⟨g, by
          have h1 :
              prodOpHom f.unop (𝟙 q.1) ≫ prodOpHom (𝟙 J.unop) g =
              prodOpHom (𝟙 I.unop) g ≫ prodOpHom f.unop (𝟙 p.1) := by
            rw [prodOpHom_comp, prodOpHom_comp, Category.id_comp, Category.comp_id,
              Category.comp_id, Category.id_comp]
          calc F.map (prodOpHom (𝟙 J.unop) g) (F.map (prodOpHom f.unop (𝟙 q.1)) q.2)
              = F.map (prodOpHom f.unop (𝟙 q.1) ≫ prodOpHom (𝟙 J.unop) g) q.2 := by
                rw [F.map_comp]; rfl
            _ = F.map (prodOpHom (𝟙 I.unop) g ≫ prodOpHom f.unop (𝟙 p.1)) q.2 := by
                rw [h1]
            _ = F.map (prodOpHom f.unop (𝟙 p.1)) (F.map (prodOpHom (𝟙 I.unop) g) q.2) := by
                rw [F.map_comp]; rfl
            _ = F.map (prodOpHom f.unop (𝟙 p.1)) p.2 := by rw [hg]⟩)
      map_id := fun I ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        induction x using Quot.ind with
        | _ p =>
          change Quot.mk (FiberRel D F I.unop) (Sigma.mk p.1 (F.map (𝟙 (op (I.unop, p.1))) p.2)) =
            Quot.mk (FiberRel D F I.unop) p
          rw [F.map_id]; rfl
      map_comp := fun {I J K} f g ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        induction x using Quot.ind with
        | _ p =>
          have hcomp :
              prodOpHom f.unop (𝟙 p.1) ≫ prodOpHom g.unop (𝟙 p.1) =
              prodOpHom (g.unop ≫ f.unop) (𝟙 p.1) := by
            rw [prodOpHom_comp, Category.comp_id]
          change Quot.mk (FiberRel D F K.unop)
              (Sigma.mk p.1 (F.map (prodOpHom (g.unop ≫ f.unop) (𝟙 p.1)) p.2)) =
            Quot.mk (FiberRel D F K.unop)
              (Sigma.mk p.1 (F.map (prodOpHom g.unop (𝟙 p.1))
                (F.map (prodOpHom f.unop (𝟙 p.1)) p.2)))
          rw [← hcomp, F.map_comp]
          rfl }
  map {F G} α :=
    { app := fun I ↦ TypeCat.ofHom <| Quot.lift
        (fun p : Σ d : D, F.obj (op (I.unop, d)) ↦
          Quot.mk (FiberRel D G I.unop) ⟨p.1, α.app (op (I.unop, p.1)) p.2⟩)
        (fun p q ⟨g, hg⟩ ↦ Quot.sound ⟨g, by
          have hnat := NatTrans.naturality_apply α (prodOpHom (𝟙 I.unop) g) q.2
          change G.map (prodOpHom (𝟙 I.unop) g) (α.app (op (I.unop, q.1)) q.2) =
            α.app (op (I.unop, p.1)) p.2
          rw [← hg]
          exact hnat.symm⟩)
      naturality := fun {I J} f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        induction x using Quot.ind with
        | _ p =>
          have hnat := NatTrans.naturality_apply α (prodOpHom f.unop (𝟙 p.1)) p.2
          change Quot.mk (FiberRel D G J.unop)
              (Sigma.mk p.1 (α.app (op (J.unop, p.1))
                (F.map (prodOpHom f.unop (𝟙 p.1)) p.2))) =
            Quot.mk (FiberRel D G J.unop)
              (Sigma.mk p.1 (G.map (prodOpHom f.unop (𝟙 p.1))
                (α.app (op (I.unop, p.1)) p.2)))
          rw [hnat] }
  map_id F := NatTrans.ext <| funext fun I ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
      induction x using Quot.ind with
      | _ p => rfl
  map_comp {F G H} α β := NatTrans.ext <| funext fun I ↦
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (x : Quot (FiberRel D F I.unop)) ↦ by
      induction x using Quot.ind with
      | _ p => rfl

/-- Essential-geometric-morphism adjunction `π_! ⊣ π^*` (Section 3.1, line 894). -/
def leftPushforwardPullbackAdjunction :
    leftPushforwardCube.{u, v, w} D ⊣ pullbackCube.{u, v, max u w} D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G ↦
        { toFun := fun α ↦
            { app := fun p ↦ TypeCat.ofHom fun x ↦
                α.app (op p.unop.1) (Quot.mk (FiberRel D F p.unop.1) ⟨p.unop.2, x⟩ :
                  ((leftPushforwardCube D).obj F).obj (op p.unop.1))
              naturality := fun {p q} fg ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
                have hq :
                    Quot.mk (FiberRel D F q.unop.1) ⟨q.unop.2, F.map fg x⟩ =
                    Quot.mk (FiberRel D F q.unop.1)
                      ⟨p.unop.2, F.map (prodOpHom fg.unop.1 (𝟙 p.unop.2)) x⟩ := by
                  refine Quot.sound ⟨fg.unop.2, ?_⟩
                  have hsplit :
                      prodOpHom fg.unop.1 (𝟙 p.unop.2) ≫ prodOpHom (𝟙 q.unop.1) fg.unop.2 = fg := by
                    rw [prodOpHom_comp, Category.id_comp, Category.comp_id]
                    rfl
                  calc F.map (prodOpHom (𝟙 q.unop.1) fg.unop.2)
                        (F.map (prodOpHom fg.unop.1 (𝟙 p.unop.2)) x)
                      = F.map (prodOpHom fg.unop.1 (𝟙 p.unop.2) ≫
                          prodOpHom (𝟙 q.unop.1) fg.unop.2) x := by
                        rw [F.map_comp]; rfl
                    _ = F.map fg x := by rw [hsplit]
                have hnat := NatTrans.naturality_apply α fg.unop.1.op
                  (Quot.mk (FiberRel D F p.unop.1) ⟨p.unop.2, x⟩ :
                    ((leftPushforwardCube D).obj F).obj (op p.unop.1))
                change α.app (op q.unop.1)
                    (Quot.mk (FiberRel D F q.unop.1) ⟨q.unop.2, F.map fg x⟩) = _
                rw [hq]
                exact hnat }
          invFun := fun β ↦
            { app := fun I ↦ TypeCat.ofHom <| Quot.lift
                (fun p : Σ d : D, F.obj (op (I.unop, d)) ↦ β.app (op (I.unop, p.1)) p.2)
                (fun p q hrel ↦ by
                  rcases hrel with ⟨g, hg⟩
                  have hnat := NatTrans.naturality_apply β (prodOpHom (𝟙 I.unop) g) q.2
                  have hr : ((pullbackCube D).obj G).map (prodOpHom (𝟙 I.unop) g)
                      (β.app (op (I.unop, q.1)) q.2) = β.app (op (I.unop, q.1)) q.2 := by
                    change G.map (𝟙 I) _ = _
                    rw [G.map_id]; rfl
                  rw [hg, hr] at hnat
                  exact hnat)
              naturality := fun {I J} f ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun
                  (x : Quot (FiberRel D F I.unop)) ↦ by
                induction x using Quot.ind with
                | _ p => exact NatTrans.naturality_apply β (prodOpHom f.unop (𝟙 p.1)) p.2 }
          left_inv := fun α ↦ NatTrans.ext <| funext fun I ↦
            TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (x : Quot (FiberRel D F I.unop)) ↦ by
              induction x using Quot.ind with
              | _ p => rfl
          right_inv := fun _ ↦ NatTrans.ext <| funext fun _ ↦
            TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun {F₁ F₂ G} f g ↦ NatTrans.ext <| funext fun I ↦
        TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (x : Quot (FiberRel D F₁ I.unop)) ↦ by
          induction x using Quot.ind with
          | _ p => rfl
      homEquiv_naturality_right := fun _ _ ↦ NatTrans.ext <| funext fun _ ↦
        TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl }

/-- `π^*` preserves all limits because it is a right adjoint (`π_! ⊣ π^*`). -/
instance pullbackCube_preservesLimits :
    Limits.PreservesLimitsOfSize.{v, u} (pullbackCube.{u, v, max u w} D) :=
  (leftPushforwardPullbackAdjunction D).rightAdjoint_preservesLimits

end ProductProjection

/-! ### Lifted Interval `π^*(𝕀)` in `widehat(Cube × D)` -/

section ProductInterval

variable (D : Type u) [Category.{v} D]

/-- `DeMorganAlgebra` structure transported along `ULift`. -/
@[expose, instance_reducible]
def uliftDeMorganAlgebra {α : Type*} [DeMorganAlgebra α] :
    DeMorganAlgebra (ULift.{w} α) where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ULift.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup a b := ULift.up (a.down ⊔ b.down)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf a b := ULift.up (a.down ⊓ b.down)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  bot := ULift.up ⊥
  bot_le _ := bot_le
  top := ULift.up ⊤
  le_top _ := le_top
  dmRev a := ULift.up (dmRev a.down)
  dmRev_dmRev a := ULift.ext (dmRev_dmRev a.down)
  dmRev_sup a b := ULift.ext (dmRev_sup a.down b.down)
  dmRev_inf a b := ULift.ext (dmRev_inf a.down b.down)

/-- The interval presheaf `π^*(𝕀)` in `widehat(Cube × D)` as an `InternalDeMorganAlgebra`
(Section 3.1, lines 886–894). -/
@[expose]
def productInterval : InternalDeMorganAlgebra (Cube × D) where
  carrier :=
    { obj := fun p ↦ ULift.{max u v} (FreeDeMorgan p.unop.1.names)
      map := fun f ↦ TypeCat.ofHom fun r ↦ ULift.up (FreeDeMorgan.subst f.unop.1.toFun r.down)
      map_id := fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun r ↦
        ULift.ext (FreeDeMorgan.subst_id r.down)
      map_comp := fun _ _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun r ↦
        ULift.ext (FreeDeMorgan.subst_comp _ _ r.down).symm }
  algebra p := uliftDeMorganAlgebra.{max u v} (α := FreeDeMorgan p.unop.1.names)
  mapHom {p q} f :=
    let _ := uliftDeMorganAlgebra.{max u v} (α := FreeDeMorgan p.unop.1.names)
    let _ := uliftDeMorganAlgebra.{max u v} (α := FreeDeMorgan q.unop.1.names)
    { toFun := fun r ↦ ULift.up (FreeDeMorgan.subst f.unop.1.toFun r.down)
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl
      map_dmRev' := fun r ↦
        ULift.ext ((FreeDeMorgan.subst f.unop.1.toFun).map_dmRev r.down) }
  map_eq _ _ := rfl

/-- The carrier of `productInterval D` coincides with `π^*(𝕀)` (up to universe lifting). -/
theorem productInterval_carrier_eq :
    (productInterval D).carrier =
      (pullbackCube D).obj (cubeInterval ⋙ uliftFunctor.{max u v, 0}) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl

/-- `π^*(𝕀)` satisfies the finitary disjunction property in `widehat(Cube × D)`
(Section 3.1, line 890). -/
theorem productInterval_isDisjunctive : (productInterval D).IsDisjunctive := by
  intro p
  have hdp := FreeDeMorgan.hasDisjunctionProperty p.unop.1.names
  refine ⟨fun a b hab ↦ ?_, fun hbot ↦ ?_⟩
  · have hdown : a.down ⊔ b.down = ⊤ := congrArg ULift.down hab
    exact (hdp.sup_eq_top hdown).imp (fun ha ↦ ULift.ext ha) (fun hb ↦ ULift.ext hb)
  · exact hdp.bot_ne_top (congrArg ULift.down hbot)

/-- Connectedness of the interval `π^*(𝕀)` in `widehat(Cube × D)`: any natural map from
`y(I, d) × 𝕀` to a discrete type `α` takes the same value at `0` (`⊥`) and `1` (`⊤`). -/
theorem productInterval_connected {α : Type*} {I : Cube} {d : D}
    (u : ∀ {J : Cube} {e : D}, (J ⟶ I) → (e ⟶ d) → FreeDeMorgan J.names → α)
    (hnat : ∀ {J K : Cube} {e e' : D} (f : J ⟶ I) (g : e ⟶ d) (h : K ⟶ J) (k : e' ⟶ e)
      (r : FreeDeMorgan J.names),
      u (h ≫ f) (k ≫ g) (FreeDeMorgan.subst h.toFun r) = u f g r) :
    u (𝟙 I) (𝟙 d) ⊥ = u (𝟙 I) (𝟙 d) ⊤ := by
  have h0 := hnat I.proj (𝟙 d) I.face0 (𝟙 d) (FreeDeMorgan.gen I.freshMem)
  have h1 := hnat I.proj (𝟙 d) I.face1 (𝟙 d) (FreeDeMorgan.gen I.freshMem)
  rw [Cube.face0_comp_proj, Category.comp_id, FreeDeMorgan.subst_gen] at h0
  rw [Cube.face1_comp_proj, Category.comp_id, FreeDeMorgan.subst_gen] at h1
  rw [Cube.face0_freshMem] at h0
  rw [Cube.face1_freshMem] at h1
  exact h0.trans h1.symm

/-! ### Internal Universal Quantifier `∀ : (𝕀 ⟹ 𝔽) ⟶ 𝔽` in `widehat(Cube × D)` -/

/-- Extending a cube valuation on `I` by setting both `I.fresh` and `¬I.fresh` to `false`. -/
@[expose]
def extendFalse (I : Cube) (v : (I.names ⊕ I.names) → Bool) :
    (I.extend.names ⊕ I.extend.names) → Bool
  | Sum.inl x =>
      if h : x.1 = I.fresh then false
      else v (Sum.inl ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)
  | Sum.inr x =>
      if h : x.1 = I.fresh then false
      else v (Sum.inr ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)

theorem extendFalse_monotone (I : Cube) : Monotone (extendFalse I) := by
  intro v w h l
  cases l with
  | inl x =>
    by_cases hx : x.1 = I.fresh
    · simp [extendFalse, hx]
    · simp only [extendFalse, hx, dite_false]
      exact h _
  | inr x =>
    by_cases hx : x.1 = I.fresh
    · simp [extendFalse, hx]
    · simp only [extendFalse, hx, dite_false]
      exact h _

/-- Syntactic universal quantification on `FreeDeMorgan I.extend.names → FreeDeMorgan I.names`:
eliminating `I.fresh` by evaluating at `I.fresh = false, ¬I.fresh = false`. -/
@[expose]
def forallDM (I : Cube) (r : FreeDeMorgan I.extend.names) : FreeDeMorgan I.names :=
  ⟨⟨fun v ↦ r (extendFalse I v), fun _ _ h ↦ r.monotone (extendFalse_monotone I h)⟩⟩

private theorem subst_forallDM_eq_top_iff {I J : Cube} (f : J ⟶ I)
    (r : FreeDeMorgan I.extend.names) :
    FreeDeMorgan.subst f.toFun (forallDM I r) = ⊤ ↔
    FreeDeMorgan.subst (Cube.mapExt f).toFun r = ⊤ := by
  rw [FreeDeMorgan.eq_top_iff_eval_false, FreeDeMorgan.eq_top_iff_eval_false]
  change r (extendFalse I (FreeDeMorgan.substVal f.toFun (fun _ ↦ false))) = true ↔
    r (FreeDeMorgan.substVal (Cube.mapExt f).toFun (fun _ ↦ false)) = true
  have hval :
      extendFalse I (FreeDeMorgan.substVal f.toFun (fun _ ↦ false)) =
      FreeDeMorgan.substVal (Cube.mapExt f).toFun (fun _ ↦ false) := by
    have hproj : FreeDeMorgan.substVal J.proj.toFun (fun _ ↦ false) = (fun _ ↦ false) := by
      funext l
      cases l with
      | inl i => simp [FreeDeMorgan.substVal_inl, Cube.proj_toFun, FreeDeMorgan.gen_apply]
      | inr i =>
        simp [FreeDeMorgan.substVal_inr, Cube.proj_toFun, FreeDeMorgan.dmRev_apply,
          FreeDeMorgan.gen_apply, FreeDeMorgan.dualVal_apply]
    funext l
    cases l with
    | inl x =>
      by_cases hx : x.1 = I.fresh
      · have hx' : x = I.freshMem := Subtype.ext hx
        subst hx'
        simp [extendFalse, hx, FreeDeMorgan.substVal_inl, Cube.mapExt_freshMem,
          FreeDeMorgan.gen_apply]
      · have hmem : x.1 ∈ I.names := (Finset.mem_insert.mp x.2).resolve_left hx
        have hx' : x = I.incName ⟨x.1, hmem⟩ := Subtype.ext rfl
        rw [hx']
        have hne : ¬ (I.incName ⟨x.1, hmem⟩).1 = I.fresh := hx
        simp only [extendFalse, hne, dite_false, FreeDeMorgan.substVal_inl, Cube.mapExt_incName,
          Cube.comp_toFun, FreeDeMorgan.subst_apply, hproj]
        rfl
    | inr x =>
      by_cases hx : x.1 = I.fresh
      · have hx' : x = I.freshMem := Subtype.ext hx
        subst hx'
        simp [extendFalse, hx, FreeDeMorgan.substVal_inr, Cube.mapExt_freshMem,
          FreeDeMorgan.dmRev_apply, FreeDeMorgan.gen_apply, FreeDeMorgan.dualVal_apply]
      · have hmem : x.1 ∈ I.names := (Finset.mem_insert.mp x.2).resolve_left hx
        have hx' : x = I.incName ⟨x.1, hmem⟩ := Subtype.ext rfl
        rw [hx']
        have hne : ¬ (I.incName ⟨x.1, hmem⟩).1 = I.fresh := hx
        simp only [extendFalse, hne, dite_false, FreeDeMorgan.substVal_inr, Cube.mapExt_incName,
          Cube.comp_toFun]
        change dmRev (f.toFun ⟨x.1, hmem⟩) (fun _ ↦ false) =
          dmRev (FreeDeMorgan.subst J.proj.toFun (f.toFun ⟨x.1, hmem⟩)) (fun _ ↦ false)
        rw [← (FreeDeMorgan.subst J.proj.toFun).map_dmRev, FreeDeMorgan.subst_apply, hproj]
  rw [hval]

private theorem cube_mapExt_id (I : Cube) : Cube.mapExt (𝟙 I) = 𝟙 I.extend := by
  apply CubeHom.ext
  funext x
  by_cases hx : x.1 = I.fresh
  · have hx' : x = I.freshMem := Subtype.ext hx
    subst hx'
    simp [Cube.mapExt_freshMem]
  · have hmem : x.1 ∈ I.names := (Finset.mem_insert.mp x.2).resolve_left hx
    have hx' : x = I.incName ⟨x.1, hmem⟩ := Subtype.ext rfl
    rw [hx']
    simp [Cube.mapExt_incName, Cube.proj_toFun]

private theorem cube_mapExt_comp {I J K : Cube} (g : K ⟶ J) (f : J ⟶ I) :
    Cube.mapExt (g ≫ f) = Cube.mapExt g ≫ Cube.mapExt f := by
  apply CubeHom.ext
  funext x
  by_cases hx : x.1 = I.fresh
  · have hx' : x = I.freshMem := Subtype.ext hx
    subst hx'
    simp [Cube.mapExt_freshMem]
  · have hmem : x.1 ∈ I.names := (Finset.mem_insert.mp x.2).resolve_left hx
    have hx' : x = I.incName ⟨x.1, hmem⟩ := Subtype.ext rfl
    rw [hx']
    simp only [Cube.comp_toFun, Cube.mapExt_incName]
    rw [FreeDeMorgan.subst_comp, FreeDeMorgan.subst_comp]
    congr 2
    funext j
    simp [Cube.proj_toFun, FreeDeMorgan.subst_gen, Cube.mapExt_incName, Cube.comp_toFun]

/-- Functorial cube-extension endofunctor `(I, d) ↦ (I.extend, d)` on `Cube × D`. -/
@[expose]
def prodCubeExt : Cube × D ⥤ Cube × D where
  obj p := (p.1.extend, p.2)
  map fg := (Cube.mapExt fg.1, fg.2)
  map_id p := by
    ext
    · exact cube_mapExt_id p.1
    · rfl
  map_comp fg hk := by
    ext
    · exact cube_mapExt_comp fg.1 hk.1
    · rfl

/-- Natural projection `prodCubeExt D ⟶ 𝟭 (Cube × D)`. -/
@[expose]
def prodCubeExtProj : prodCubeExt D ⟶ 𝟭 (Cube × D) where
  app p := (p.1.proj, 𝟙 p.2)
  naturality _ _ fg := by
    ext
    · exact Cube.mapExt_comp_proj fg.1
    · dsimp [prodCubeExt]
      simp

/-- Presheaf exponential `(𝕀 ⟹ F)` for any presheaf `F` on `Cube × D`, given by
`(𝕀 ⟹ F)(I, d) = F(I.extend, d)`. -/
@[expose]
def intervalExp (F : (Cube × D)ᵒᵖ ⥤ Type w) : (Cube × D)ᵒᵖ ⥤ Type w :=
  (prodCubeExt D).op ⋙ F

/-- Universal property of `intervalExp`: elements of `(intervalExp D F)(I, d)` are canonically
equivalent to natural families `∀ {J e}, (J ⟶ I) → (e ⟶ d) → FreeDeMorgan J.names → F(J, e)`
(i.e. morphisms `y(I, d) × 𝕀 ⟶ F`). -/
def intervalExpEquiv (F : (Cube × D)ᵒᵖ ⥤ Type w) (I : Cube) (d : D) :
    (intervalExp D F).obj (op (I, d)) ≃
      { α : ∀ {J : Cube} {e : D}, (J ⟶ I) → (e ⟶ d) → FreeDeMorgan J.names → F.obj (op (J, e)) //
        ∀ {J K : Cube} {e e' : D} (f : J ⟶ I) (g : e ⟶ d) (h : K ⟶ J) (k : e' ⟶ e)
          (r : FreeDeMorgan J.names),
          F.map (prodOpHom h k) (α f g r) =
            α (h ≫ f) (k ≫ g) (FreeDeMorgan.subst h.toFun r) } where
  toFun x :=
    ⟨fun f g r ↦ F.map (prodOpHom (Cube.extHom f r) g) x, fun f g h k r ↦ by
      have hcomp :
          prodOpHom (Cube.extHom f r) g ≫ prodOpHom h k =
          prodOpHom (Cube.extHom (h ≫ f) (FreeDeMorgan.subst h.toFun r)) (k ≫ g) := by
        rw [prodOpHom_comp, Cube.comp_extHom]
      calc F.map (prodOpHom h k) (F.map (prodOpHom (Cube.extHom f r) g) x)
          = F.map (prodOpHom (Cube.extHom f r) g ≫ prodOpHom h k) x := by
            rw [F.map_comp]; rfl
        _ = F.map (prodOpHom (Cube.extHom (h ≫ f) (FreeDeMorgan.subst h.toFun r)) (k ≫ g)) x := by
            rw [hcomp]⟩
  invFun α := α.1 I.proj (𝟙 d) (FreeDeMorgan.gen I.freshMem)
  left_inv x := by
    have hid : Cube.extHom I.proj (FreeDeMorgan.gen I.freshMem) = 𝟙 I.extend := by
      apply CubeHom.ext
      funext y
      by_cases hy : y.1 = I.fresh
      · have hy' : y = I.freshMem := Subtype.ext hy
        subst hy'
        simp
      · have hmem : y.1 ∈ I.names := (Finset.mem_insert.mp y.2).resolve_left hy
        have hy' : y = I.incName ⟨y.1, hmem⟩ := Subtype.ext rfl
        rw [hy']
        simp [Cube.proj_toFun]
    change F.map (prodOpHom (Cube.extHom I.proj (FreeDeMorgan.gen I.freshMem)) (𝟙 d)) x = x
    rw [hid]
    change F.map (𝟙 (op (I.extend, d))) x = x
    rw [F.map_id]; rfl
  right_inv α := by
    apply Subtype.ext
    funext J e f g r
    have hnat := α.2 I.proj (𝟙 d) (Cube.extHom f r) g (FreeDeMorgan.gen I.freshMem)
    simp only [Cube.extHom_comp_proj, Category.comp_id, FreeDeMorgan.subst_gen,
      Cube.extHom_freshMem] at hnat
    exact hnat

/-- The face exponential `(𝕀 ⟹ 𝔽)` in `widehat(Cube × D)`. -/
abbrev faceExp : (Cube × D)ᵒᵖ ⥤ Type (max u v) :=
  intervalExp D (productInterval D).facePresheaf

/-- The constant-face morphism `φ ↦ (λ _. φ) : 𝔽 ⟶ (𝕀 ⟹ 𝔽)` (Section 3.2, line 917). -/
@[expose]
def constFace : (productInterval D).facePresheaf ⟶ faceExp D where
  app p := (productInterval D).facePresheaf.map ((prodCubeExtProj D).app p.unop).op
  naturality _ _ fg := by
    have h := congrArg (fun m ↦ (productInterval D).facePresheaf.map m.op)
      ((prodCubeExtProj D).naturality fg.unop)
    simp only [op_comp, Functor.map_comp] at h
    exact h.symm

/-- The internal universal quantifier `∀ : (𝕀 ⟹ 𝔽) ⟶ 𝔽` in `widehat(Cube × D)`
(Section 3.2, lines 917–918). -/
@[expose]
def forallFace : faceExp D ⟶ (productInterval D).facePresheaf where
  app p := TypeCat.ofHom fun ψ ↦
    let ψ' : (productInterval D).facePresheaf.obj (op (p.unop.1.extend, p.unop.2)) := ψ
    let S : Sieve p.unop :=
      { arrows := fun q fg ↦
          ((productInterval D).faceSieve ψ').arrows
            ((Cube.mapExt fg.1, fg.2) : (q.1.extend, q.2) ⟶ (p.unop.1.extend, p.unop.2))
        downward_closed := fun {q₁ q₂ fg} hfg hk ↦ by
          let m₁ : (q₁.1.extend, q₁.2) ⟶ (p.unop.1.extend, p.unop.2) :=
            (Cube.mapExt fg.1, fg.2)
          let m₂ : (q₂.1.extend, q₂.2) ⟶ (q₁.1.extend, q₁.2) :=
            (Cube.mapExt hk.1, hk.2)
          have hcomp :
              ((Cube.mapExt (hk ≫ fg).1, (hk ≫ fg).2) :
                (q₂.1.extend, q₂.2) ⟶ (p.unop.1.extend, p.unop.2)) = m₂ ≫ m₁ := by
            ext
            · exact cube_mapExt_comp hk.1 fg.1
            · rfl
          rw [hcomp]
          exact ((productInterval D).faceSieve ψ').downward_closed hfg m₂ }
    ⟨S, by
       obtain ⟨r, hr⟩ := ψ'.2
       refine ⟨ULift.up (forallDM p.unop.1 r.down), ?_⟩
       refine Sieve.ext fun q fg ↦ ?_
       change ULift.up (FreeDeMorgan.subst fg.1.toFun (forallDM p.unop.1 r.down)) = ULift.up ⊤ ↔
         ((productInterval D).faceSieve ψ').arrows
           ((Cube.mapExt fg.1, fg.2) : (q.1.extend, q.2) ⟶ (p.unop.1.extend, p.unop.2))
       change ULift.up (FreeDeMorgan.subst fg.1.toFun (forallDM p.unop.1 r.down)) = ULift.up ⊤ ↔
         (ψ'.1 : Sieve (p.unop.1.extend, p.unop.2)).arrows
           ((Cube.mapExt fg.1, fg.2) : (q.1.extend, q.2) ⟶ (p.unop.1.extend, p.unop.2))
       rw [← hr]
       change ULift.up (FreeDeMorgan.subst fg.1.toFun (forallDM p.unop.1 r.down)) = ULift.up ⊤ ↔
         ULift.up (FreeDeMorgan.subst (Cube.mapExt fg.1).toFun r.down) = ULift.up ⊤
       simp only [ULift.up.injEq]
       exact subst_forallDM_eq_top_iff fg.1 r.down⟩
  naturality p q fg := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ψ ↦
    Subtype.ext <| Sieve.ext fun r hk ↦ by
      let ψ' : (productInterval D).facePresheaf.obj (op (p.unop.1.extend, p.unop.2)) := ψ
      let m₁ : (r.1.extend, r.2) ⟶ (q.unop.1.extend, q.unop.2) := (Cube.mapExt hk.1, hk.2)
      let m₂ : (q.unop.1.extend, q.unop.2) ⟶ (p.unop.1.extend, p.unop.2) :=
        (Cube.mapExt fg.unop.1, fg.unop.2)
      have hcomp :
          ((Cube.mapExt (hk ≫ fg.unop).1, (hk ≫ fg.unop).2) :
            (r.1.extend, r.2) ⟶ (p.unop.1.extend, p.unop.2)) = m₁ ≫ m₂ := by
        ext
        · exact cube_mapExt_comp hk.1 fg.unop.1
        · rfl
      change ((productInterval D).faceSieve ψ').arrows (m₁ ≫ m₂) ↔
        ((productInterval D).faceSieve ψ').arrows
          ((Cube.mapExt (hk ≫ fg.unop).1, (hk ≫ fg.unop).2) :
            (r.1.extend, r.2) ⟶ (p.unop.1.extend, p.unop.2))
      rw [hcomp]

/-- Section 3.2 (lines 917–918): `forallFace` is the internal right adjoint to `constFace`, i.e.,
`constFace φ ≤ ψ ↔ φ ≤ forallFace ψ` at every stage `(I, d)` of `Cube × D`. -/
theorem constFace_le_iff_le_forallFace (p : (Cube × D)ᵒᵖ)
    (φ : (productInterval D).facePresheaf.obj p)
    (ψ : (faceExp D).obj p) :
    (productInterval D).faceSieve ((constFace D).app p φ) ≤
      (productInterval D).faceSieve ψ ↔
    (productInterval D).faceSieve φ ≤
      (productInterval D).faceSieve ((forallFace D).app p ψ) := by
  let ψ' : (productInterval D).facePresheaf.obj (op (p.unop.1.extend, p.unop.2)) := ψ
  constructor
  · intro h q fg hfg
    have hcomp :
        ((Cube.mapExt fg.1, fg.2) : (q.1.extend, q.2) ⟶ (p.unop.1.extend, p.unop.2)) ≫
          ((p.unop.1.proj, 𝟙 p.unop.2) : (p.unop.1.extend, p.unop.2) ⟶ p.unop) =
        ((q.1.proj, 𝟙 q.2) : (q.1.extend, q.2) ⟶ q) ≫ fg := by
      ext
      · exact Cube.mapExt_comp_proj fg.1
      · simp
    have hmem : ((productInterval D).faceSieve ((constFace D).app p φ)).arrows
        ((Cube.mapExt fg.1, fg.2) : (q.1.extend, q.2) ⟶ (p.unop.1.extend, p.unop.2)) := by
      change ((productInterval D).faceSieve φ).arrows
        (((Cube.mapExt fg.1, fg.2) : (q.1.extend, q.2) ⟶ (p.unop.1.extend, p.unop.2)) ≫
          ((p.unop.1.proj, 𝟙 p.unop.2) : (p.unop.1.extend, p.unop.2) ⟶ p.unop))
      rw [hcomp]
      exact ((productInterval D).faceSieve φ).downward_closed hfg
        ((q.1.proj, 𝟙 q.2) : (q.1.extend, q.2) ⟶ q)
    exact h _ hmem
  · intro h q fg hfg
    have hproj : ((productInterval D).faceSieve φ).arrows
        ((fg.1 ≫ p.unop.1.proj, fg.2) : q ⟶ p.unop) := by
      have hcomp :
          fg ≫ ((p.unop.1.proj, 𝟙 p.unop.2) : (p.unop.1.extend, p.unop.2) ⟶ p.unop) =
          ((fg.1 ≫ p.unop.1.proj, fg.2) : q ⟶ p.unop) := by
        ext
        · rfl
        · exact Category.comp_id fg.2
      have hfg' : ((productInterval D).faceSieve φ).arrows
          (fg ≫ ((p.unop.1.proj, 𝟙 p.unop.2) : (p.unop.1.extend, p.unop.2) ⟶ p.unop)) := hfg
      rw [hcomp] at hfg'
      exact hfg'
    have hfa : ((productInterval D).faceSieve ψ').arrows
        ((Cube.mapExt (fg.1 ≫ p.unop.1.proj), fg.2) :
          (q.1.extend, q.2) ⟶ (p.unop.1.extend, p.unop.2)) := h _ hproj
    let fg1 : q.1 ⟶ p.unop.1.extend := fg.1
    let r : FreeDeMorgan q.1.names := fg1.toFun p.unop.1.freshMem
    let liftH : q ⟶ (q.1.extend, q.2) := (Cube.extHom (𝟙 q.1) r, 𝟙 q.2)
    have hfactor :
        liftH ≫ ((Cube.mapExt (fg1 ≫ p.unop.1.proj), fg.2) :
          (q.1.extend, q.2) ⟶ (p.unop.1.extend, p.unop.2)) = fg := by
      ext
      · change Cube.extHom (𝟙 q.1) r ≫ Cube.mapExt (fg1 ≫ p.unop.1.proj) = fg1
        rw [Cube.extHom_comp_mapExt, Category.id_comp]
        apply CubeHom.ext
        funext y
        by_cases hy : y.1 = p.unop.1.fresh
        · have hy' : y = p.unop.1.freshMem := Subtype.ext hy
          subst hy'
          simp [r]
        · have hmem : y.1 ∈ p.unop.1.names := (Finset.mem_insert.mp y.2).resolve_left hy
          have hy' : y = p.unop.1.incName ⟨y.1, hmem⟩ := Subtype.ext rfl
          rw [hy']
          rw [Cube.extHom_incName, Cube.comp_toFun]
          simp [Cube.proj_toFun, FreeDeMorgan.subst_gen]
      · exact Category.id_comp fg.2
    rw [← hfactor]
    exact ((productInterval D).faceSieve ψ').downward_closed hfa liftH

/-- Corollary matching Section 3.2 (line 918): for any small category `D` (in particular any
category with an initial object such as `ω`), `widehat(Cube × D)` admits the internal right
adjoint `∀ : (𝕀 ⟹ 𝔽) ⟶ 𝔽` to `constFace`. -/
theorem exists_forall_right_adjoint :
    ∃ fa : faceExp D ⟶ (productInterval D).facePresheaf,
      ∀ (p : (Cube × D)ᵒᵖ) (φ : (productInterval D).facePresheaf.obj p)
        (ψ : (faceExp D).obj p),
        (productInterval D).faceSieve ((constFace D).app p φ) ≤
          (productInterval D).faceSieve ψ ↔
        (productInterval D).faceSieve φ ≤
          (productInterval D).faceSieve (fa.app p ψ) :=
  ⟨forallFace D, constFace_le_iff_le_forallFace D⟩

end ProductInterval

end Papers.arxiv_1606_05223
