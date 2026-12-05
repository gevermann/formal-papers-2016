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

public import Papers.arxiv_1606_05223.Fibrancy

/-!
# Composition Structures for `Path`-Types and `Π`-Types

This module proves that `Path`-types and dependent function types `Π(x : A). B` preserve
composition structures in any presheaf topos equipped with a disjunctive internal De Morgan
algebra `I`, complementing `Fibrancy.lean` for Section 3.1 of Birkedal et al., *Guarded Cubical
Type Theory: Path Equality for Guarded Recursion* (`arXiv:1606.05223`).

## Main results

- `pathCompStruct`: `Path A t u` preserves composition structures via the CCHM boundary union
  `φ ⊔ (r = 0) ⊔ (r = 1)`.
- `piCompStruct`: `Π(x : A). B` preserves composition structures via backward Kan filling in `A`
  and composition in `B`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory

universe u v w w₁ w₂

section PathAndPiComp

variable {B : Type u} [Category.{v} B]

/-- Local De Morgan algebra instance on the interval presheaf. -/
local instance instDM'' (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

/-- Helper face `φ|_f ⊔ (r = 0 ⊔ r = 1)` for `Path`-type composition. -/
@[expose]
def pathCompFace {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive) {X Y : Bᵒᵖ}
    (φ : I.facePresheaf.obj X) (f : X ⟶ Y) (r : I.carrier.obj Y) : I.facePresheaf.obj Y :=
  @Max.max _ (I.facePresheafDistribLattice hI Y).toMax
    (I.facePresheaf.map f φ)
    (@Max.max _ (I.facePresheafDistribLattice hI Y).toMax
      (I.eqZeroToFace Y r) (I.eqOneToFace.app Y r))

/-- Evaluation formula for `(pathTy I A t u).map`. -/
theorem pathTy_map_atI {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} {t u : PshTm Γ A}
    {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂) (p : PathElem I A t u e₁)
    {Y : Bᵒᵖ} (f : e₂.obj ⟶ Y) (r : I.carrier.obj Y) :
    ((pathTy I A t u).map h p).atI f r = A.map (homRestrictShift h f) (p.atI (h.hom ≫ f) r) :=
  rfl

private noncomputable def pathCompLine {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (t u_end : PshTm Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (pathTy I A t u_end) γ φ) (f : X ⟶ Y) (r : I.carrier.obj Y) :
    PartialLine I A (γ.restrict f) (pathCompFace hI φ f r) where
  atI {Z} g s _ := by
    classical
    by_cases hφ : (I.faceSieve φ).arrows (f ≫ g).unop
    · let pZ : PathElem I A t u_end (γ.elem (f ≫ g) s) := u.atI (f ≫ g) s hφ
      exact A.map (elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (f ≫ g) s)) = γ.atI (f ≫ g) s
        rw [map_id_apply, map_id_apply])) (pZ.atI (𝟙 Z) (I.carrier.map g r))
    · by_cases h0 : I.carrier.map g (dmRev r) = (⊤ : I.carrier.obj Z)
      · exact t.eval ((γ.restrict f).elem g s)
      · exact u_end.eval ((γ.restrict f).elem g s)
  natural {Z W} g k s hg := by
    classical
    by_cases hφ : (I.faceSieve φ).arrows (f ≫ g).unop
    · have hφ' : (I.faceSieve φ).arrows (f ≫ (g ≫ k)).unop := by
        rw [← Category.assoc]; exact (I.faceSieve φ).downward_closed hφ k.unop
      simp only [hφ, hφ', ↓reduceDIte]
      let pZ : PathElem I A t u_end (γ.elem (f ≫ g) s) := u.atI (f ≫ g) s hφ
      let pW : PathElem I A t u_end (γ.elem ((f ≫ g) ≫ k) (I.carrier.map k s)) :=
        u.atI ((f ≫ g) ≫ k) (I.carrier.map k s) ((I.faceSieve φ).downward_closed hφ k.unop)
      let pW' : PathElem I A t u_end (γ.elem (f ≫ (g ≫ k)) (I.carrier.map k s)) :=
        u.atI (f ≫ (g ≫ k)) (I.carrier.map k s) hφ'
      have hun := u.natural (f ≫ g) k s hφ
      have hval : A.map (homRestrictShift (γ.homComp (f ≫ g) k s) (𝟙 W))
          (pZ.atI ((γ.homComp (f ≫ g) k s).hom ≫ 𝟙 W) (I.carrier.map (g ≫ k) r)) =
          pW.atI (𝟙 W) (I.carrier.map (g ≫ k) r) :=
        congrArg (fun p : PathElem I A t u_end _ ↦ p.atI (𝟙 W) (I.carrier.map (g ≫ k) r)) hun
      have hnatp := pZ.natural (𝟙 Z) k (I.carrier.map g r)
      let mW : elemRestrict (γ.elem (f ≫ (g ≫ k)) (I.carrier.map k s)) (𝟙 W) ⟶
          (γ.restrict f).elem (g ≫ k) (I.carrier.map k s) :=
        elHom (𝟙 W) (by
          change Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI (f ≫ (g ≫ k)) (I.carrier.map k s))) =
            γ.atI (f ≫ (g ≫ k)) (I.carrier.map k s)
          rw [map_id_apply, map_id_apply])
      let mW2 : elemRestrict (γ.elem ((f ≫ g) ≫ k) (I.carrier.map k s)) (𝟙 W) ⟶
          (γ.restrict f).elem (g ≫ k) (I.carrier.map k s) :=
        elHom (𝟙 W) (by
          change Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI ((f ≫ g) ≫ k) (I.carrier.map k s))) =
            γ.atI (f ≫ (g ≫ k)) (I.carrier.map k s)
          rw [map_id_apply, map_id_apply, Category.assoc])
      have hcast : A.map mW (pW'.atI (𝟙 W) (I.carrier.map (g ≫ k) r)) =
          A.map mW2 (pW.atI (𝟙 W) (I.carrier.map (g ≫ k) r)) := by
        have he : ∀ (p₁ p₂ : X ⟶ W) (hp : p₁ = p₂)
            (h1' : (I.faceSieve φ).arrows p₁.unop) (h2' : (I.faceSieve φ).arrows p₂.unop)
            (m₁ : elemRestrict (γ.elem p₁ (I.carrier.map k s)) (𝟙 W) ⟶
              γ.elem (f ≫ (g ≫ k)) (I.carrier.map k s))
            (m₂ : elemRestrict (γ.elem p₂ (I.carrier.map k s)) (𝟙 W) ⟶
              γ.elem (f ≫ (g ≫ k)) (I.carrier.map k s))
            (hm : m₁.hom = m₂.hom),
            A.map m₁ ((u.atI p₁ (I.carrier.map k s) h1').atI (𝟙 W) (I.carrier.map (g ≫ k) r)) =
            A.map m₂ ((u.atI p₂ (I.carrier.map k s) h2').atI (𝟙 W) (I.carrier.map (g ≫ k) r)) := by
          rintro p₁ _ rfl _ _ m₁ m₂ hm
          have : m₁ = m₂ := Functor.Elements.Hom.ext hm
          rw [this]
        exact he (f ≫ (g ≫ k)) ((f ≫ g) ≫ k) (Category.assoc f g k).symm hφ' _ mW mW2 rfl
      let mW3 : elemRestrict (γ.elem (f ≫ g) s) (𝟙 Z ≫ k) ⟶
          (γ.restrict f).elem (g ≫ k) (I.carrier.map k s) :=
        elHom (𝟙 W) (by
          change Γ.map (𝟙 W) (Γ.map (𝟙 Z ≫ k) (γ.atI (f ≫ g) s)) =
            γ.atI (f ≫ (g ≫ k)) (I.carrier.map k s)
          rw [map_id_apply, Category.id_comp, γ.natural (f ≫ g) k s, Category.assoc])
      have hcast2 :
          A.map mW2 (A.map (homRestrictShift (γ.homComp (f ≫ g) k s) (𝟙 W))
            (pZ.atI ((γ.homComp (f ≫ g) k s).hom ≫ 𝟙 W) (I.carrier.map (g ≫ k) r))) =
          A.map mW3 (pZ.atI (𝟙 Z ≫ k) (I.carrier.map k (I.carrier.map g r))) := by
        rw [← map_comp_apply A]
        have he : ∀ (q₁ q₂ : Z ⟶ W) (hq : q₁ = q₂)
            (r₁ r₂ : I.carrier.obj W) (hr : r₁ = r₂)
            (m₁ : elemRestrict (γ.elem (f ≫ g) s) q₁ ⟶ γ.elem (f ≫ (g ≫ k)) (I.carrier.map k s))
            (m₂ : elemRestrict (γ.elem (f ≫ g) s) q₂ ⟶ γ.elem (f ≫ (g ≫ k)) (I.carrier.map k s))
            (hm : m₁.hom = m₂.hom),
            A.map m₁ (pZ.atI q₁ r₁) = A.map m₂ (pZ.atI q₂ r₂) := by
          rintro q₁ _ rfl r₁ _ rfl m₁ m₂ hm
          have : m₁ = m₂ := Functor.Elements.Hom.ext hm
          rw [this]
        exact he (k ≫ 𝟙 W) (𝟙 Z ≫ k) (by simp)
          (I.carrier.map (g ≫ k) r) (I.carrier.map k (I.carrier.map g r))
          (map_comp_apply I.carrier g k r) _ mW3 (by simp [homRestrictShift_hom, mW2, mW3])
      change A.map ((γ.restrict f).homComp g k s)
          (A.map (elHom (𝟙 Z) _) (pZ.atI (𝟙 Z) (I.carrier.map g r))) =
        A.map mW (pW'.atI (𝟙 W) (I.carrier.map (g ≫ k) r))
      rw [hcast, ← hval, hcast2, ← hnatp, ← map_comp_apply A, ← map_comp_apply A]
      exact map_eq_of_hom_eq A (by simp [CtxPath.homComp_hom, homRestrictComp_hom, mW3]) _
    · simp only [hφ, ↓reduceDIte]
      have h01 := hg.resolve_left hφ
      by_cases h0 : I.carrier.map g (dmRev r) = (⊤ : I.carrier.obj Z)
      · have h0' : I.carrier.map (g ≫ k) (dmRev r) = (⊤ : I.carrier.obj W) := by
          rw [map_comp_apply, h0, I.map_top]
        have hrbot' : I.carrier.map (g ≫ k) r = (⊥ : I.carrier.obj W) := by
          have := congrArg dmRev h0'
          rw [I.map_dmRev, dmRev_dmRev, dmRev_top] at this
          exact this
        simp only [h0, ↓reduceDIte]
        by_cases hφ' : (I.faceSieve φ).arrows (f ≫ (g ≫ k)).unop
        · simp only [hφ', ↓reduceDIte]
          let pW : PathElem I A t u_end (γ.elem (f ≫ (g ≫ k)) (I.carrier.map k s)) :=
            u.atI (f ≫ (g ≫ k)) (I.carrier.map k s) hφ'
          change A.map ((γ.restrict f).homComp g k s) (t.eval ((γ.restrict f).elem g s)) =
            A.map (elHom (𝟙 W) _) (pW.atI (𝟙 W) (I.carrier.map (g ≫ k) r))
          rw [hrbot', pW.at_zero, t.naturality, t.naturality]
        · simp only [hφ', h0', ↓reduceDIte]
          exact t.naturality _
      · have h1 : I.carrier.map g r = (⊤ : I.carrier.obj Z) := h01.resolve_left h0
        have h1' : I.carrier.map (g ≫ k) r = (⊤ : I.carrier.obj W) := by
          rw [map_comp_apply, h1, I.map_top]
        have h0' : ¬ I.carrier.map (g ≫ k) (dmRev r) = (⊤ : I.carrier.obj W) := by
          intro hc
          rw [I.map_dmRev, h1', dmRev_top] at hc
          exact (hI W).2 hc
        simp only [h0, ↓reduceDIte]
        by_cases hφ' : (I.faceSieve φ).arrows (f ≫ (g ≫ k)).unop
        · simp only [hφ', ↓reduceDIte]
          let pW : PathElem I A t u_end (γ.elem (f ≫ (g ≫ k)) (I.carrier.map k s)) :=
            u.atI (f ≫ (g ≫ k)) (I.carrier.map k s) hφ'
          change A.map ((γ.restrict f).homComp g k s) (u_end.eval ((γ.restrict f).elem g s)) =
            A.map (elHom (𝟙 W) _) (pW.atI (𝟙 W) (I.carrier.map (g ≫ k) r))
          rw [h1', pW.at_one, u_end.naturality, u_end.naturality]
        · simp only [hφ', h0', ↓reduceDIte]
          exact u_end.naturality _

private def pathCompBase {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} {t u_end : PshTm Γ A}
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (p₀ : (pathTy I A t u_end).obj (γ.elem (𝟙 X) ⊥))
    (f : X ⟶ Y) (r : I.carrier.obj Y) : A.obj ((γ.restrict f).elem (𝟙 Y) ⊥) :=
  let p₀' : PathElem I A t u_end (γ.elem (𝟙 X) ⊥) := p₀
  A.map (elHom (𝟙 Y) (by
    change Γ.map (𝟙 Y) (Γ.map f (γ.atI (𝟙 X) ⊥)) = γ.atI (f ≫ 𝟙 Y) ⊥
    rw [map_id_apply, γ.natural (𝟙 X) f ⊥, Category.id_comp, Category.comp_id, I.map_bot]))
    (p₀'.atI f r)

private theorem pathCompBase_face {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} {t u_end : PshTm Γ A}
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (pathTy I A t u_end) γ φ)
    (p₀ : (pathTy I A t u_end).obj (γ.elem (𝟙 X) ⊥))
    (hp₀ : ∀ {Z : Bᵒᵖ} (f' : X ⟶ Z) (hf' : (I.faceSieve φ).arrows f'.unop),
      (pathTy I A t u_end).map (γ.homBot f') p₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (r : I.carrier.obj Y)
    {Z : Bᵒᵖ} (g : Y ⟶ Z) (hg : (I.faceSieve (pathCompFace hI φ f r)).arrows g.unop) :
    A.map ((γ.restrict f).homBot g) (pathCompBase γ p₀ f r) =
      (pathCompLine hI t u_end γ φ u f r).atI g ⊥ hg := by
  classical
  let p₀' : PathElem I A t u_end (γ.elem (𝟙 X) ⊥) := p₀
  dsimp only [pathCompLine]
  by_cases hφ : (I.faceSieve φ).arrows (f ≫ g).unop
  · simp only [hφ, ↓reduceDIte]
    let pZ : PathElem I A t u_end (γ.elem (f ≫ g) ⊥) := u.atI (f ≫ g) ⊥ hφ
    have hbase := hp₀ (f ≫ g) hφ
    have hval : A.map (homRestrictShift (γ.homBot (f ≫ g)) (𝟙 Z))
        (p₀'.atI ((γ.homBot (f ≫ g)).hom ≫ 𝟙 Z) (I.carrier.map g r)) =
        pZ.atI (𝟙 Z) (I.carrier.map g r) :=
      congrArg (fun p : PathElem I A t u_end _ ↦ p.atI (𝟙 Z) (I.carrier.map g r)) hbase
    let mZ : elemRestrict (γ.elem (f ≫ g) ⊥) (𝟙 Z) ⟶ (γ.restrict f).elem g ⊥ :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (f ≫ g) ⊥)) = γ.atI (f ≫ g) ⊥
        rw [map_id_apply, map_id_apply])
    let mZ' : elemRestrict (γ.elem (𝟙 X) ⊥) (f ≫ g) ⟶ (γ.restrict f).elem g ⊥ :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊥)) = γ.atI (f ≫ g) ⊥
        rw [map_id_apply, γ.natural (𝟙 X) (f ≫ g) ⊥, Category.id_comp, I.map_bot])
    have hcast :
        A.map mZ (A.map (homRestrictShift (γ.homBot (f ≫ g)) (𝟙 Z))
          (p₀'.atI ((γ.homBot (f ≫ g)).hom ≫ 𝟙 Z) (I.carrier.map g r))) =
        A.map mZ' (p₀'.atI (f ≫ g) (I.carrier.map g r)) := by
      rw [← map_comp_apply A]
      have he : ∀ (q₁ q₂ : X ⟶ Z) (hq : q₁ = q₂)
          (m₁ : elemRestrict (γ.elem (𝟙 X) ⊥) q₁ ⟶ γ.elem (f ≫ g) ⊥)
          (m₂ : elemRestrict (γ.elem (𝟙 X) ⊥) q₂ ⟶ γ.elem (f ≫ g) ⊥)
          (hm : m₁.hom = m₂.hom),
          A.map m₁ (p₀'.atI q₁ (I.carrier.map g r)) =
            A.map m₂ (p₀'.atI q₂ (I.carrier.map g r)) := by
        rintro q₁ _ rfl m₁ m₂ hm
        rw [Functor.Elements.Hom.ext hm]
      exact he ((f ≫ g) ≫ 𝟙 Z) (f ≫ g) (Category.comp_id _) _ mZ'
        (by simp [homRestrictShift_hom, mZ, mZ'])
    have hnatp := p₀'.natural f g r
    change A.map ((γ.restrict f).homBot g) (pathCompBase γ p₀' f r) =
      A.map mZ (pZ.atI (𝟙 Z) (I.carrier.map g r))
    rw [← hval, hcast, ← hnatp]
    dsimp only [pathCompBase]
    rw [← map_comp_apply A, ← map_comp_apply A]
    exact map_eq_of_hom_eq A (by simp [CtxPath.homBot_hom, homRestrictComp_hom, mZ']) _
  · simp only [hφ, ↓reduceDIte]
    have h01 := hg.resolve_left hφ
    have hnatp := p₀'.natural f g r
    let mZ' : elemRestrict (γ.elem (𝟙 X) ⊥) (f ≫ g) ⟶ (γ.restrict f).elem g ⊥ :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊥)) = γ.atI (f ≫ g) ⊥
        rw [map_id_apply, γ.natural (𝟙 X) (f ≫ g) ⊥, Category.id_comp, I.map_bot])
    have hstep : A.map ((γ.restrict f).homBot g) (pathCompBase γ p₀' f r) =
        A.map mZ' (p₀'.atI (f ≫ g) (I.carrier.map g r)) := by
      dsimp only [pathCompBase]
      rw [← hnatp, ← map_comp_apply A, ← map_comp_apply A]
      exact map_eq_of_hom_eq A (by simp [CtxPath.homBot_hom, homRestrictComp_hom, mZ']) _
    by_cases h0 : I.carrier.map g (dmRev r) = (⊤ : I.carrier.obj Z)
    · have hrbot : I.carrier.map g r = (⊥ : I.carrier.obj Z) := by
        have := congrArg dmRev h0
        rw [I.map_dmRev, dmRev_dmRev, dmRev_top] at this
        exact this
      simp only [h0, ↓reduceDIte]
      rw [hstep, hrbot, p₀'.at_zero, t.naturality]
    · have h1 : I.carrier.map g r = (⊤ : I.carrier.obj Z) := h01.resolve_left h0
      simp only [h0, ↓reduceDIte]
      rw [hstep, h1, p₀'.at_one, u_end.naturality]

/-- `Path`-types preserve composition structures (via boundary union `φ ⊔ (r = 0) ⊔ (r = 1)`). -/
noncomputable def pathCompStruct {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    (t u_end : PshTm Γ A) :
    CompStruct I Γ (pathTy I A t u_end) where
  comp {X} γ φ u p₀ hp₀ :=
    { atI := fun {Y} f r ↦
        A.map (elHom (𝟙 Y) (by
          change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) ⊤) = Γ.map f (γ.atI (𝟙 X) ⊤)
          rw [map_id_apply, Category.comp_id, γ.natural (𝟙 X) f ⊤, Category.id_comp, I.map_top]))
          (cA.comp (γ.restrict f) (pathCompFace hI φ f r)
            (pathCompLine hI t u_end γ φ u f r) (pathCompBase γ p₀ f r)
            (fun g hg ↦ pathCompBase_face hI γ φ u p₀ hp₀ f r g hg))
      natural := fun {Y Z} f g r ↦ by
        have hγ : (γ.restrict f).restrict g = γ.restrict (f ≫ g) := by
          apply CtxPath.ext; funext W k s; simp [CtxPath.restrict_atI, Category.assoc]
        have hψ : I.facePresheaf.map g (pathCompFace hI φ f r) =
            pathCompFace hI φ (f ≫ g) (I.carrier.map g r) := by
          apply Subtype.ext; refine Sieve.ext fun W k ↦ ?_
          change ((I.faceSieve φ).arrows ((k ≫ g.unop) ≫ f.unop) ∨
              (I.carrier.map (g ≫ k.op) (dmRev r) = ⊤ ∨ I.carrier.map (g ≫ k.op) r = ⊤)) ↔
            ((I.faceSieve φ).arrows (k ≫ (g.unop ≫ f.unop)) ∨
              (I.carrier.map k.op (dmRev (I.carrier.map g r)) = ⊤ ∨
                I.carrier.map k.op (I.carrier.map g r) = ⊤))
          rw [Category.assoc, ← I.map_dmRev, map_comp_apply, map_comp_apply]
        let mY : (γ.restrict f).elem (𝟙 Y) ⊤ ⟶ elemRestrict (γ.elem (𝟙 X) ⊤) f :=
          elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) ⊤) = Γ.map f (γ.atI (𝟙 X) ⊤)
            rw [map_id_apply, Category.comp_id, γ.natural (𝟙 X) f ⊤, Category.id_comp, I.map_top])
        let mZ : (γ.restrict (f ≫ g)).elem (𝟙 Z) ⊤ ⟶ elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g) :=
          elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊤)
            rw [map_id_apply, Category.comp_id, γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp,
              I.map_top])
        let mZ' : ((γ.restrict f).restrict g).elem (𝟙 Z) ⊤ ⟶
            elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g) :=
          elHom (𝟙 Z) (by
            rw [hγ]
            change Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊤)
            rw [map_id_apply, Category.comp_id, γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp,
              I.map_top])
        have hlhs : ∀ x : A.obj ((γ.restrict f).elem (𝟙 Y) ⊤),
            A.map (homRestrictComp (γ.elem (𝟙 X) ⊤) f g) (A.map mY x) =
            A.map mZ' (A.map ((γ.restrict f).homTopRestrict g) x) := fun x ↦ by
          rw [← map_comp_apply A, ← map_comp_apply A]
          exact map_eq_of_hom_eq A
            (by simp [homRestrictComp_hom, CtxPath.homTopRestrict_hom, mY, mZ']) x
        change A.map (homRestrictComp (γ.elem (𝟙 X) ⊤) f g) (A.map mY _) = A.map mZ _
        rw [hlhs, cA.comp_natural]
        refine cA.map_comp_congr hγ hψ ?_ ?_ _ _ mZ' mZ rfl
        · refine PartialLine.heq_of_atI_heq hγ hψ fun {W} k s _ _ ↦ ?_
          classical
          rw [PartialLine.restrict_atI]; dsimp only [pathCompLine]
          have h2 : I.carrier.map (g ≫ k) r = I.carrier.map k (I.carrier.map g r) :=
            map_comp_apply I.carrier g k r
          have h3 : I.carrier.map (g ≫ k) (dmRev r) =
            I.carrier.map k (dmRev (I.carrier.map g r)) := by
            rw [← I.map_dmRev, map_comp_apply]
          have he : ∀ (p₁ p₂ : X ⟶ W) (hp : p₁ = p₂)
              (r₁ r₂ : I.carrier.obj W) (hr : r₁ = r₂)
              (d₁ d₂ : I.carrier.obj W) (hd : d₁ = d₂),
              HEq
                (if hφ' : (I.faceSieve φ).arrows p₁.unop then
                  A.map (elHom (𝟙 W) (by
                    change Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI p₁ s)) = γ.atI p₁ s
                    rw [map_id_apply, map_id_apply])) ((u.atI p₁ s hφ').atI (𝟙 W) r₁)
                else if d₁ = ⊤ then t.eval (γ.elem p₁ s) else u_end.eval (γ.elem p₁ s))
                (if hφ' : (I.faceSieve φ).arrows p₂.unop then
                  A.map (elHom (𝟙 W) (by
                    change Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI p₂ s)) = γ.atI p₂ s
                    rw [map_id_apply, map_id_apply])) ((u.atI p₂ s hφ').atI (𝟙 W) r₂)
                else if d₂ = ⊤ then t.eval (γ.elem p₂ s) else u_end.eval (γ.elem p₂ s)) := by
            rintro p₁ _ rfl r₁ _ rfl d₁ _ rfl; rfl
          exact he (f ≫ (g ≫ k)) ((f ≫ g) ≫ k) (Category.assoc f g k).symm _ _ h2 _ _ h3
        · have heq : ((γ.restrict f).restrict g).elem (𝟙 Z) ⊥ =
              (γ.restrict (f ≫ g)).elem (𝟙 Z) ⊥ :=
            congrArg (fun p : CtxPath I Γ Z ↦ p.elem (𝟙 Z) ⊥) hγ
          refine heq_of_map_eqToHom A heq ?_
          let p₀' : PathElem I A t u_end (γ.elem (𝟙 X) ⊥) := p₀
          have hnatp := p₀'.natural f g r
          change A.map (eqToHom heq) (A.map ((γ.restrict f).homBotRestrict g)
              (pathCompBase γ p₀' f r)) = pathCompBase γ p₀' (f ≫ g) (I.carrier.map g r)
          dsimp only [pathCompBase]
          rw [← hnatp, ← map_comp_apply A, ← map_comp_apply A, ← map_comp_apply A]
          refine map_eq_of_hom_eq A ?_ _
          change 𝟙 Y ≫ (g ≫ (eqToHom heq).hom) = g ≫ 𝟙 Z
          rw [el_eqToHom_hom heq]
          simp
      at_zero := fun {Y} f ↦ by
        classical
        have hmem : (I.faceSieve (pathCompFace hI φ f ⊥)).arrows (𝟙 Y.unop) := Or.inr (Or.inl (by
          change I.carrier.map (𝟙 Y) (dmRev ⊥) = ⊤
          rw [dmRev_bot, I.map_top]))
        let mY : (γ.restrict f).elem (𝟙 Y) ⊤ ⟶ elemRestrict (γ.elem (𝟙 X) ⊤) f :=
          elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) ⊤) = Γ.map f (γ.atI (𝟙 X) ⊤)
            rw [map_id_apply, Category.comp_id, γ.natural (𝟙 X) f ⊤, Category.id_comp, I.map_top])
        have hm : mY = (γ.restrict f).homTop (𝟙 Y) ≫ mY :=
          Functor.Elements.Hom.ext (by simp [CtxPath.homTop_hom, mY])
        change A.map mY _ = t.eval (elemRestrict (γ.elem (𝟙 X) ⊤) f)
        rw [hm, map_comp_apply A, cA.comp_face _ _ _ _ _ (𝟙 Y) hmem]
        dsimp only [pathCompLine]
        by_cases hφ : (I.faceSieve φ).arrows (f ≫ 𝟙 Y).unop
        · simp only [hφ, ↓reduceDIte]
          let pY : PathElem I A t u_end (γ.elem (f ≫ 𝟙 Y) ⊤) := u.atI (f ≫ 𝟙 Y) ⊤ hφ
          change A.map mY (A.map (elHom (𝟙 Y) _) (pY.atI (𝟙 Y) (I.carrier.map (𝟙 Y) ⊥))) = _
          rw [I.map_bot, pY.at_zero, t.naturality, t.naturality]
        · have h0 : I.carrier.map (𝟙 Y) (dmRev (⊥ : I.carrier.obj Y)) = ⊤ := by
            rw [dmRev_bot, I.map_top]
          simp only [hφ, h0, ↓reduceDIte]
          exact t.naturality _
      at_one := fun {Y} f ↦ by
        classical
        have hmem : (I.faceSieve (pathCompFace hI φ f ⊤)).arrows (𝟙 Y.unop) := Or.inr (Or.inr (by
          change I.carrier.map (𝟙 Y) ⊤ = ⊤
          exact I.map_top _))
        let mY : (γ.restrict f).elem (𝟙 Y) ⊤ ⟶ elemRestrict (γ.elem (𝟙 X) ⊤) f :=
          elHom (𝟙 Y) (by
            change Γ.map (𝟙 Y) (γ.atI (f ≫ 𝟙 Y) ⊤) = Γ.map f (γ.atI (𝟙 X) ⊤)
            rw [map_id_apply, Category.comp_id, γ.natural (𝟙 X) f ⊤, Category.id_comp, I.map_top])
        have hm : mY = (γ.restrict f).homTop (𝟙 Y) ≫ mY :=
          Functor.Elements.Hom.ext (by simp [CtxPath.homTop_hom, mY])
        change A.map mY _ = u_end.eval (elemRestrict (γ.elem (𝟙 X) ⊤) f)
        rw [hm, map_comp_apply A, cA.comp_face _ _ _ _ _ (𝟙 Y) hmem]
        dsimp only [pathCompLine]
        by_cases hφ : (I.faceSieve φ).arrows (f ≫ 𝟙 Y).unop
        · simp only [hφ, ↓reduceDIte]
          let pY : PathElem I A t u_end (γ.elem (f ≫ 𝟙 Y) ⊤) := u.atI (f ≫ 𝟙 Y) ⊤ hφ
          change A.map mY (A.map (elHom (𝟙 Y) _) (pY.atI (𝟙 Y) (I.carrier.map (𝟙 Y) ⊤))) = _
          rw [I.map_top, pY.at_one, u_end.naturality, u_end.naturality]
        · have h0 : ¬ I.carrier.map (𝟙 Y) (dmRev (⊤ : I.carrier.obj Y)) = ⊤ := by
            rw [dmRev_top, I.map_bot]
            exact (hI Y).2
          simp only [hφ, h0, ↓reduceDIte]
          exact u_end.naturality _ }
  comp_face {X} γ φ u p₀ hp₀ {Y} f hf := by
    apply PathElem.ext
    funext Z g r
    classical
    have hmem : (I.faceSieve (pathCompFace hI φ (f ≫ g) r)).arrows (𝟙 Z.unop) :=
      Or.inl (by
        change (I.faceSieve φ).arrows ((f ≫ g) ≫ 𝟙 Z).unop
        rw [Category.comp_id]
        exact (I.faceSieve φ).downward_closed hf g.unop)
    let mZ1 : (γ.restrict (f ≫ g)).elem (𝟙 Z) ⊤ ⟶ elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g) :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊤)
        rw [map_id_apply, Category.comp_id, γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp, I.map_top])
    let mZ2 : (γ.restrict (f ≫ g)).elem (𝟙 Z) ⊤ ⟶ elemRestrict (γ.elem f ⊤) g :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map g (γ.atI f ⊤)
        rw [map_id_apply, Category.comp_id, γ.natural f g ⊤, I.map_top])
    have hm : mZ1 ≫ homRestrictShift (γ.homTop f) g = (γ.restrict (f ≫ g)).homTop (𝟙 Z) ≫ mZ2 :=
      Functor.Elements.Hom.ext (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; rfl)
    let pY : PathElem I A t u_end (γ.elem f ⊤) := u.atI f ⊤ hf
    refine (map_comp_apply A mZ1 (homRestrictShift (γ.homTop f) g)
      (cA.comp (γ.restrict (f ≫ g)) (pathCompFace hI φ (f ≫ g) r)
        (pathCompLine hI t u_end γ φ u (f ≫ g) r) (pathCompBase γ p₀ (f ≫ g) r)
        (pathCompBase_face hI γ φ u p₀ hp₀ (f ≫ g) r))).symm.trans ?_
    rw [hm, map_comp_apply A, cA.comp_face _ _ _ _ _ (𝟙 Z) hmem]
    have hφ : (I.faceSieve φ).arrows ((f ≫ g) ≫ 𝟙 Z).unop := by
      rw [Category.comp_id]; exact (I.faceSieve φ).downward_closed hf g.unop
    dsimp only [pathCompLine]
    simp only [hφ, ↓reduceDIte]
    have hun := u.natural f g ⊤ hf
    let pZ1 : PathElem I A t u_end (γ.elem ((f ≫ g) ≫ 𝟙 Z) ⊤) := u.atI ((f ≫ g) ≫ 𝟙 Z) ⊤ hφ
    let pZ2 : PathElem I A t u_end (γ.elem (f ≫ g) (I.carrier.map g ⊤)) :=
      u.atI (f ≫ g) (I.carrier.map g ⊤) ((I.faceSieve φ).downward_closed hf g.unop)
    have hval : A.map (homRestrictShift (γ.homComp f g ⊤) (𝟙 Z))
        (pY.atI ((γ.homComp f g ⊤).hom ≫ 𝟙 Z) r) = pZ2.atI (𝟙 Z) r :=
      congrArg (fun p : PathElem I A t u_end _ ↦ p.atI (𝟙 Z) r) hun
    let mZ3 : elemRestrict (γ.elem (f ≫ g) (I.carrier.map g ⊤)) (𝟙 Z) ⟶
        elemRestrict (γ.elem f ⊤) g :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (f ≫ g) (I.carrier.map g ⊤))) = Γ.map g (γ.atI f ⊤)
        rw [map_id_apply, map_id_apply, γ.natural f g ⊤])
    let mZ1' : elemRestrict (γ.elem ((f ≫ g) ≫ 𝟙 Z) ⊤) (𝟙 Z) ⟶ (γ.restrict (f ≫ g)).elem (𝟙 Z) ⊤ :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤)) = γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤
        rw [map_id_apply, map_id_apply])
    have hcast1 :
        A.map mZ2 (A.map mZ1' (pZ1.atI (𝟙 Z) (I.carrier.map (𝟙 Z) r))) =
        A.map mZ3 (pZ2.atI (𝟙 Z) r) := by
      rw [← map_comp_apply A]
      have he : ∀ (p₁ p₂ : X ⟶ Z) (hp : p₁ = p₂)
          (s₁ s₂ : I.carrier.obj Z) (hs : s₁ = s₂)
          (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
          (h1 : (I.faceSieve φ).arrows p₁.unop) (h2 : (I.faceSieve φ).arrows p₂.unop)
          (m₁ : elemRestrict (γ.elem p₁ s₁) (𝟙 Z) ⟶ elemRestrict (γ.elem f ⊤) g)
          (m₂ : elemRestrict (γ.elem p₂ s₂) (𝟙 Z) ⟶ elemRestrict (γ.elem f ⊤) g)
          (hm' : m₁.hom = m₂.hom),
          A.map m₁ ((u.atI p₁ s₁ h1).atI (𝟙 Z) r₁) = A.map m₂ ((u.atI p₂ s₂ h2).atI (𝟙 Z) r₂) := by
        rintro p₁ _ rfl s₁ _ rfl r₁ _ rfl _ _ m₁ m₂ hm'
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm'
        rw [this]
      exact he ((f ≫ g) ≫ 𝟙 Z) (f ≫ g) (Category.comp_id _) ⊤ (I.carrier.map g ⊤) (I.map_top g).symm
        (I.carrier.map (𝟙 Z) r) r (map_id_apply I.carrier r) hφ _ _ mZ3
        (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
    change A.map mZ2 (A.map mZ1' (pZ1.atI (𝟙 Z) (I.carrier.map (𝟙 Z) r))) = pY.atI g r
    rw [hcast1, ← hval, ← map_comp_apply A]
    have he : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
        (m : elemRestrict (γ.elem f ⊤) q₁ ⟶ elemRestrict (γ.elem f ⊤) q₂) (hm' : m.hom = 𝟙 Z),
        A.map m (pY.atI q₁ r) = pY.atI q₂ r := by
      rintro q₁ _ rfl m hm'
      have : m = 𝟙 _ := Functor.Elements.Hom.ext hm'
      rw [this, map_id_apply]
    exact he (g ≫ 𝟙 Z) g (Category.comp_id g) _ (by simp [homRestrictShift_hom, mZ3])
  comp_natural {X Y} γ φ u p₀ hp₀ h := by
    apply PathElem.ext
    funext Z g r
    have hγ : γ.restrict (h ≫ g) = (γ.restrict h).restrict g := by
      apply CtxPath.ext; funext W k s; simp [CtxPath.restrict_atI, Category.assoc]
    have hφ : pathCompFace hI φ (h ≫ g) r = pathCompFace hI (I.facePresheaf.map h φ) g r := by
      apply Subtype.ext; refine Sieve.ext fun W k ↦ ?_
      change ((I.faceSieve φ).arrows (k ≫ (g.unop ≫ h.unop)) ∨ _) ↔
        ((I.faceSieve φ).arrows ((k ≫ g.unop) ≫ h.unop) ∨ _)
      rw [Category.assoc]
    let mZ1 : (γ.restrict (h ≫ g)).elem (𝟙 Z) ⊤ ⟶ elemRestrict (γ.elem (𝟙 X) ⊤) (h ≫ g) :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (γ.atI ((h ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊤)
        rw [map_id_apply, Category.comp_id, γ.natural (𝟙 X) (h ≫ g) ⊤, Category.id_comp, I.map_top])
    let mZ2 : ((γ.restrict h).restrict g).elem (𝟙 Z) ⊤ ⟶
        elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) g :=
      elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) ((γ.restrict h).atI (g ≫ 𝟙 Z) ⊤) = Γ.map g ((γ.restrict h).atI (𝟙 Y) ⊤)
        rw [map_id_apply, Category.comp_id, (γ.restrict h).natural (𝟙 Y) g ⊤, Category.id_comp,
          I.map_top])
    refine (map_comp_apply A mZ1 (homRestrictShift (γ.homTopRestrict h) g)
      (cA.comp (γ.restrict (h ≫ g)) (pathCompFace hI φ (h ≫ g) r)
        (pathCompLine hI t u_end γ φ u (h ≫ g) r) (pathCompBase γ p₀ (h ≫ g) r)
        (pathCompBase_face hI γ φ u p₀ hp₀ (h ≫ g) r))).symm.trans ?_
    refine cA.map_comp_congr hγ hφ ?_ ?_ _ _ (mZ1 ≫ homRestrictShift (γ.homTopRestrict h) g) mZ2
      (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
    · refine PartialLine.heq_of_atI_heq hγ hφ fun {W} k s _ _ ↦ ?_
      classical
      dsimp only [pathCompLine]; simp only [PartialLine.restrict_atI]
      have he : ∀ (p₁ p₂ : X ⟶ W) (hp : p₁ = p₂),
          HEq
            (if hφ' : (I.faceSieve φ).arrows p₁.unop then
              A.map (elHom (𝟙 W) (by
                change Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI p₁ s)) = γ.atI p₁ s
                rw [map_id_apply, map_id_apply]))
                ((u.atI p₁ s hφ').atI (𝟙 W) (I.carrier.map k r))
            else if I.carrier.map k (dmRev r) = ⊤ then t.eval (γ.elem p₁ s)
            else u_end.eval (γ.elem p₁ s))
            (if hφ' : (I.faceSieve φ).arrows p₂.unop then
              A.map (elHom (𝟙 W) (by
                change Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI p₂ s)) = γ.atI p₂ s
                rw [map_id_apply, map_id_apply]))
                ((u.atI p₂ s hφ').atI (𝟙 W) (I.carrier.map k r))
            else if I.carrier.map k (dmRev r) = ⊤ then t.eval (γ.elem p₂ s)
            else u_end.eval (γ.elem p₂ s)) := by
        rintro p₁ _ rfl; rfl
      exact he ((h ≫ g) ≫ k) (h ≫ (g ≫ k)) (Category.assoc h g k)
    · have heq : (γ.restrict (h ≫ g)).elem (𝟙 Z) ⊥ =
          ((γ.restrict h).restrict g).elem (𝟙 Z) ⊥ :=
        congrArg (fun p : CtxPath I Γ Z ↦ p.elem (𝟙 Z) ⊥) hγ
      refine heq_of_map_eqToHom A heq ?_
      let p₀' : PathElem I A t u_end (γ.elem (𝟙 X) ⊥) := p₀
      change A.map (eqToHom heq) (pathCompBase γ p₀ (h ≫ g) r) =
        pathCompBase (γ.restrict h) ((pathTy I A t u_end).map (γ.homBotRestrict h) p₀) g r
      dsimp only [pathCompBase]
      refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
      have he : ∀ (p₁ p₂ : X ⟶ Z) (hp : p₁ = p₂)
          (m₁ : elemRestrict (γ.elem (𝟙 X) ⊥) p₁ ⟶ ((γ.restrict h).restrict g).elem (𝟙 Z) ⊥)
          (m₂ : elemRestrict (γ.elem (𝟙 X) ⊥) p₂ ⟶ ((γ.restrict h).restrict g).elem (𝟙 Z) ⊥)
          (hm : m₁.hom = m₂.hom),
          A.map m₁ (p₀'.atI p₁ r) = A.map m₂ (p₀'.atI p₂ r) := by
        rintro p₁ _ rfl m₁ m₂ hm
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm
        rw [this]
      exact he (h ≫ g) ((γ.homBotRestrict h).hom ≫ g) rfl _ _ (by
        change 𝟙 Z ≫ (eqToHom heq).hom = 𝟙 Z ≫ 𝟙 Z
        rw [el_eqToHom_hom heq]
        simp)

/-! ### Backward Kan Filling and `Π`-Type Composition -/

private def backFillBot {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive) (X : Bᵒᵖ) :
    I.facePresheaf.obj X :=
  (I.facePresheafBoundedOrder hI X).bot

private def backFillEmptyLine {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) : PartialLine I A γ.rev (backFillBot hI X) where
  atI _ _ hbot := False.elim hbot
  natural _ _ _ hbot := False.elim hbot

private def backFillBase {I : InternalDeMorganAlgebra B}
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) (a₁ : A.obj (γ.elem (𝟙 X) ⊤)) :
    A.obj (γ.rev.elem (𝟙 X) ⊥) :=
  A.map (elHom (𝟙 X) (by
    change Γ.map (𝟙 X) (γ.atI (𝟙 X) ⊤) = γ.atI (𝟙 X) (dmRev ⊥)
    rw [map_id_apply, dmRev_bot])) a₁

/-- Backward Kan filling along `γ : CtxPath I Γ X` starting from `a₁ : A(γ(1))`. -/
noncomputable def backFill {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (a₁ : A.obj (γ.elem (𝟙 X) ⊤))
    (f : X ⟶ Y) (r : I.carrier.obj Y) : A.obj (γ.elem f r) :=
  A.map (elHom (𝟙 Y) (by
    change Γ.map (𝟙 Y) (γ.atI f (dmRev (dmRev r))) = γ.atI f r
    rw [map_id_apply, dmRev_dmRev]))
    (fillVal hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ) (backFillBase γ a₁)
      (fun _ hbot ↦ False.elim hbot) f (dmRev r))

/-- Naturality of backward Kan filling. -/
theorem backFill_natural {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    {X Y Z : Bᵒᵖ} (γ : CtxPath I Γ X) (a₁ : A.obj (γ.elem (𝟙 X) ⊤))
    (f : X ⟶ Y) (g : Y ⟶ Z) (r : I.carrier.obj Y) :
    A.map (γ.homComp f g r) (backFill hI cA γ a₁ f r) =
      backFill hI cA γ a₁ (f ≫ g) (I.carrier.map g r) := by
  dsimp only [backFill]
  have hfn := fillVal_natural hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
    (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) f g (dmRev r)
  have he : ∀ (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
      (m₁ : γ.rev.elem f (dmRev r) ⟶ γ.rev.elem (f ≫ g) r₁)
      (m₂ : γ.rev.elem f (dmRev r) ⟶ γ.elem (f ≫ g) (I.carrier.map g r))
      (m₃ : γ.rev.elem (f ≫ g) r₂ ⟶ γ.elem (f ≫ g) (I.carrier.map g r))
      (hm : m₂.hom = m₁.hom ≫ m₃.hom),
      A.map m₁ (fillVal hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
        (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) f (dmRev r)) =
        fillVal hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
          (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) (f ≫ g) r₁ →
      A.map m₂ (fillVal hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
        (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) f (dmRev r)) =
        A.map m₃ (fillVal hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
          (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) (f ≫ g) r₂) := by
    rintro r₁ _ rfl m₁ m₂ m₃ hm hmain
    have hcomp : m₂ = m₁ ≫ m₃ := Functor.Elements.Hom.ext hm
    rw [hcomp, map_comp_apply A, hmain]
  rw [← map_comp_apply A]
  exact he (I.carrier.map g (dmRev r)) (dmRev (I.carrier.map g r)) (I.map_dmRev g r)
    _ _ _ (by simp [CtxPath.homComp_hom]) hfn

/-- Backward Kan filling at `r = ⊤` recovers `a₁`. -/
theorem backFill_top {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    {X : Bᵒᵖ} (γ : CtxPath I Γ X) (a₁ : A.obj (γ.elem (𝟙 X) ⊤)) :
    backFill hI cA γ a₁ (𝟙 X) ⊤ = a₁ := by
  dsimp only [backFill]
  have hbot := fillVal_bot hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
    (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) (𝟙 X)
  have he : ∀ (r₁ r₂ : I.carrier.obj X) (hr : r₁ = r₂)
      (m₁ : γ.rev.elem (𝟙 X) r₁ ⟶ γ.elem (𝟙 X) ⊤)
      (m₂ : γ.rev.elem (𝟙 X) r₂ ⟶ γ.elem (𝟙 X) ⊤) (hm : m₁.hom = m₂.hom),
      A.map m₁ (fillVal hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
        (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) (𝟙 X) r₁) =
        A.map m₂ (fillVal hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
          (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) (𝟙 X) r₂) := by
    rintro r₁ _ rfl m₁ m₂ hm
    have : m₁ = m₂ := Functor.Elements.Hom.ext hm
    rw [this]
  let mBot : γ.rev.elem (𝟙 X) ⊥ ⟶ γ.elem (𝟙 X) ⊤ := elHom (𝟙 X) (by
    change Γ.map (𝟙 X) (γ.atI (𝟙 X) (dmRev ⊥)) = γ.atI (𝟙 X) ⊤
    rw [map_id_apply, dmRev_bot])
  rw [he (dmRev ⊤) ⊥ dmRev_top _ mBot rfl, hbot]
  dsimp only [backFillBase]
  rw [← map_comp_apply A, ← map_comp_apply A]
  have hid : ∀ m : γ.elem (𝟙 X) ⊤ ⟶ γ.elem (𝟙 X) ⊤, m.hom = 𝟙 X → A.map m a₁ = a₁ := by
    intro m hm
    have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
    rw [this, map_id_apply]
  exact hid _ (by simp [CtxPath.homBot_hom, mBot])

/-- Backward Kan filling commutes with restricting `γ` along `h : X ⟶ Y`. -/
theorem backFill_restrict {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    {X Y Z : Bᵒᵖ} (γ : CtxPath I Γ X) (a₁ : A.obj (γ.elem (𝟙 X) ⊤))
    (h : X ⟶ Y) (f : Y ⟶ Z) (r : I.carrier.obj Z) :
    backFill hI cA γ a₁ (h ≫ f) r =
      backFill hI cA (γ.restrict h) (A.map (γ.homTopRestrict h) a₁) f r := by
  dsimp only [backFill]
  have hrec := fillVal_restrict hI cA γ.rev (backFillBot hI X) (backFillEmptyLine hI γ)
    (backFillBase γ a₁) (fun _ hbot ↦ False.elim hbot) h f (dmRev r) (fun _ hbot ↦ False.elim hbot)
  rw [hrec]
  congr 1
  have hφc : I.facePresheaf.map h (backFillBot hI X) = backFillBot hI Y :=
    Subtype.ext (Sieve.ext fun _ _ ↦ Iff.rfl)
  refine eq_of_heq (fillVal_congr hI cA rfl hφc ?_ ?_ (fun _ hbot ↦ False.elim hbot)
    (fun _ hbot ↦ False.elim hbot) f (dmRev r))
  · exact PartialLine.heq_of_atI_heq rfl hφc fun _ _ h₁ _ ↦ False.elim h₁
  · apply heq_of_eq
    dsimp only [backFillBase]
    rw [← map_comp_apply A, ← map_comp_apply A]
    exact map_eq_of_hom_eq A (by simp [CtxPath.homBotRestrict_hom, CtxPath.homTopRestrict_hom]) _

private def piCompArg {I : InternalDeMorganAlgebra B} {Γ : PshCtx.{u, v, w} B}
    {A : PshTy.{u, v, w, w₁} Γ} {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (h : X ⟶ Y)
    (a₁ : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) h)) : A.obj ((γ.restrict h).elem (𝟙 Y) ⊤) :=
  A.map (elHom (𝟙 Y) (by
    change Γ.map (𝟙 Y) (Γ.map h (γ.atI (𝟙 X) ⊤)) = γ.atI (h ≫ 𝟙 Y) ⊤
    rw [map_id_apply, γ.natural (𝟙 X) h ⊤, Category.id_comp, Category.comp_id, I.map_top])) a₁

private noncomputable def piCompPath {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (h : X ⟶ Y)
    (a₁ : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) h)) : CtxPath I (extCtx Γ A) Y where
  atI f r := extPair A (γ.atI (h ≫ f) r) (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) f r)
  natural f g r := by
    refine Sigma.ext ((γ.restrict h).natural f g r) ?_
    have heq : elMk _ (Γ.map g (γ.atI (h ≫ f) r)) =
        (γ.restrict h).elem (f ≫ g) (I.carrier.map g r) :=
      el_ext_rfl ((γ.restrict h).natural f g r)
    refine heq_of_map_eqToHom A heq ?_
    change A.map (eqToHom heq) (A.map (elHom g rfl)
        (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) f r)) =
      backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (f ≫ g) (I.carrier.map g r)
    rw [← map_comp_apply A]
    have hhom : (elHom g rfl : (γ.restrict h).elem f r ⟶
        elMk _ (Γ.map g (γ.atI (h ≫ f) r))) ≫ eqToHom heq =
        (γ.restrict h).homComp f g r := by
      refine Functor.Elements.Hom.ext ?_
      change g ≫ (eqToHom heq).hom = g
      rw [el_eqToHom_hom heq]
      simp
    rw [hhom]
    exact backFill_natural hI cA (γ.restrict h) (piCompArg γ h a₁) f g r

private noncomputable def piCompLine {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)} (cA : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (piTy A Bty) γ φ) (h : X ⟶ Y)
    (a₁ : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) h)) :
    PartialLine I Bty (piCompPath hI cA γ h a₁) (I.facePresheaf.map h φ) where
  atI {Z} f r hf :=
    let pZ : PiElem A Bty (γ.elem (h ≫ f) r) := u.atI (h ≫ f) r hf
    Bty.map (extHomId ((γ.restrict h).elem f r)
      (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) f r))
      (pZ.app (𝟙 Z)
        (A.map (homRestrict ((γ.restrict h).elem f r) (𝟙 Z))
          (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) f r)))
  natural {Z W} f g r hf := by
    let a₁' := piCompArg γ h a₁
    let γAB := piCompPath hI cA γ h a₁
    let pZ : PiElem A Bty (γ.elem (h ≫ f) r) := u.atI (h ≫ f) r hf
    let pW : PiElem A Bty (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) :=
      u.atI ((h ≫ f) ≫ g) (I.carrier.map g r) ((I.faceSieve φ).downward_closed hf g.unop)
    have hun := u.natural (h ≫ f) g r hf
    have harg_nat := backFill_natural hI cA (γ.restrict h) a₁' f g r
    have hnatU := pZ.natural (𝟙 Z) g
      (A.map (homRestrict ((γ.restrict h).elem f r) (𝟙 Z))
        (backFill hI cA (γ.restrict h) a₁' f r))
    have hE : (γ.restrict h).elem (f ≫ g) (I.carrier.map g r) =
        γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r) :=
      el_ext_rfl (by change γ.atI (h ≫ (f ≫ g)) _ = γ.atI ((h ≫ f) ≫ g) _; rw [Category.assoc])
    have he : ∀ (p₁ p₂ : X ⟶ W) (hp : p₁ = p₂)
        (h1 : (I.faceSieve φ).arrows p₁.unop) (h2 : (I.faceSieve φ).arrows p₂.unop)
        (a₁'' : A.obj (elemRestrict (γ.elem p₁ (I.carrier.map g r)) (𝟙 W)))
        (a₂'' : A.obj (elemRestrict (γ.elem p₂ (I.carrier.map g r)) (𝟙 W)))
        (ha' : HEq a₁'' a₂'')
        (m₁ : extEl W (Γ.map (𝟙 W) (γ.atI p₁ (I.carrier.map g r))) a₁'' ⟶
          γAB.elem (f ≫ g) (I.carrier.map g r))
        (m₂ : extEl W (Γ.map (𝟙 W) (γ.atI p₂ (I.carrier.map g r))) a₂'' ⟶
          γAB.elem (f ≫ g) (I.carrier.map g r))
        (hm : m₁.hom = m₂.hom),
        Bty.map m₁ ((u.atI p₁ (I.carrier.map g r) h1).app (𝟙 W) a₁'') =
        Bty.map m₂ ((u.atI p₂ (I.carrier.map g r) h2).app (𝟙 W) a₂'') := by
      rintro p₁ _ rfl _ _ a₁'' _ rfl m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    let mW2 : extEl W (Γ.map (𝟙 W) (γ.atI ((h ≫ f) ≫ g) (I.carrier.map g r)))
          (A.map (homRestrict (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) (𝟙 W))
            (A.map (eqToHom hE) (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r)))) ⟶
        γAB.elem (f ≫ g) (I.carrier.map g r) :=
      elHom (𝟙 W) (by
        change extPair A (Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI ((h ≫ f) ≫ g) (I.carrier.map g r)))) _ =
          extPair A (γ.atI (h ≫ (f ≫ g)) (I.carrier.map g r)) _
        have h1 : Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI ((h ≫ f) ≫ g) (I.carrier.map g r))) =
            γ.atI (h ≫ (f ≫ g)) (I.carrier.map g r) := by
          rw [map_id_apply, map_id_apply, Category.assoc]
        refine Sigma.ext h1 ?_
        have heq2 : elMk W (Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI ((h ≫ f) ≫ g)
            (I.carrier.map g r)))) = (γ.restrict h).elem (f ≫ g) (I.carrier.map g r) :=
          el_ext_rfl h1
        refine heq_of_map_eqToHom A heq2 ?_
        change A.map (eqToHom heq2) (A.map (elHom (𝟙 W) rfl)
            (A.map (homRestrict (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) (𝟙 W))
              (A.map (eqToHom hE)
                (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r))))) = _
        rw [← map_comp_apply A, ← map_comp_apply A, ← map_comp_apply A]
        have hid : eqToHom hE ≫ homRestrict _ (𝟙 W) ≫ elHom (𝟙 W) rfl ≫ eqToHom heq2 = 𝟙 _ := by
          refine Functor.Elements.Hom.ext ?_
          change (eqToHom hE).hom ≫ 𝟙 W ≫ 𝟙 W ≫ (eqToHom heq2).hom = 𝟙 W
          rw [el_eqToHom_hom hE, el_eqToHom_hom heq2]
          simp
        rw [hid, map_id_apply])
    have hcast1 := he (h ≫ (f ≫ g)) ((h ≫ f) ≫ g) (Category.assoc h f g).symm
      (by rw [← Category.assoc]; exact (I.faceSieve φ).downward_closed hf g.unop)
      ((I.faceSieve φ).downward_closed hf g.unop)
      (A.map (homRestrict ((γ.restrict h).elem (f ≫ g) (I.carrier.map g r)) (𝟙 W))
        (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r)))
      (A.map (homRestrict (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) (𝟙 W))
        (A.map (eqToHom hE)
          (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r))))
      (by
        have hE' : elemRestrict ((γ.restrict h).elem (f ≫ g) (I.carrier.map g r)) (𝟙 W) =
            elemRestrict (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) (𝟙 W) :=
          el_ext_rfl (by change Γ.map (𝟙 W) (γ.atI (h ≫ (f ≫ g)) _) = _; rw [Category.assoc])
        refine heq_of_map_eqToHom A hE' ?_
        rw [← map_comp_apply A, ← map_comp_apply A]
        refine map_eq_of_hom_eq A ?_ _
        change 𝟙 W ≫ (eqToHom hE').hom = (eqToHom hE).hom ≫ 𝟙 W
        rw [el_eqToHom_hom hE', el_eqToHom_hom hE]
        simp)
      (extHomId ((γ.restrict h).elem (f ≫ g) (I.carrier.map g r))
        (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r)))
      mW2 (by simp [extHomId_hom, mW2])
    have hval' :
        Bty.map (extHomRestrictShift (γ.homComp (h ≫ f) g r) (𝟙 W)
            (A.map (homRestrict (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) (𝟙 W))
              (A.map (eqToHom hE) (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r)))))
          (pZ.app ((γ.homComp (h ≫ f) g r).hom ≫ 𝟙 W)
            (A.map (homRestrictShiftInv (γ.homComp (h ≫ f) g r) (𝟙 W))
              (A.map (homRestrict (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) (𝟙 W))
                (A.map (eqToHom hE)
                  (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r)))))) =
        pW.app (𝟙 W)
          (A.map (homRestrict (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) (𝟙 W))
            (A.map (eqToHom hE) (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r)))) :=
      congrArg (fun p : PiElem A Bty _ ↦
        p.app (𝟙 W) (A.map (homRestrict _ (𝟙 W))
          (A.map (eqToHom hE) (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r))))) hun
    refine (?_ : _ = _).trans
      ((map_comp_apply Bty _ _ _).trans ((congrArg (Bty.map mW2) hval').trans hcast1.symm))
    have hcast2 : ∀ (q₁ q₂ : Z ⟶ W) (hq : q₁ = q₂)
        (a₁'' : A.obj (elemRestrict (γ.elem (h ≫ f) r) q₁))
        (a₂'' : A.obj (elemRestrict (γ.elem (h ≫ f) r) q₂))
        (ha' : HEq a₁'' a₂'')
        (m₁ : extEl W (Γ.map q₁ (γ.atI (h ≫ f) r)) a₁'' ⟶ γAB.elem (f ≫ g) (I.carrier.map g r))
        (m₂ : extEl W (Γ.map q₂ (γ.atI (h ≫ f) r)) a₂'' ⟶ γAB.elem (f ≫ g) (I.carrier.map g r))
        (hm : m₁.hom = m₂.hom),
        Bty.map m₁ (pZ.app q₁ a₁'') = Bty.map m₂ (pZ.app q₂ a₂'') := by
      rintro q₁ _ rfl a₁'' _ rfl m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [this]
    let mW3 : extEl W (Γ.map (𝟙 Z ≫ g) (γ.atI (h ≫ f) r))
          (A.map (homRestrictComp (γ.elem (h ≫ f) r) (𝟙 Z) g)
            (A.map (homRestrict ((γ.restrict h).elem f r) (𝟙 Z))
              (backFill hI cA (γ.restrict h) a₁' f r))) ⟶
        γAB.elem (f ≫ g) (I.carrier.map g r) :=
      elHom (𝟙 W) (by
        change extPair A (Γ.map (𝟙 W) (Γ.map (𝟙 Z ≫ g) (γ.atI (h ≫ f) r))) _ =
          extPair A (γ.atI (h ≫ (f ≫ g)) (I.carrier.map g r)) _
        have h1 : Γ.map (𝟙 W) (Γ.map (𝟙 Z ≫ g) (γ.atI (h ≫ f) r)) =
            γ.atI (h ≫ (f ≫ g)) (I.carrier.map g r) := by
          rw [map_id_apply, Category.id_comp, γ.natural (h ≫ f) g r, Category.assoc]
        refine Sigma.ext h1 ?_
        rw [← harg_nat]
        have hE2 : elMk W (Γ.map (𝟙 W) (Γ.map (𝟙 Z ≫ g) (γ.atI (h ≫ f) r))) =
            (γ.restrict h).elem (f ≫ g) (I.carrier.map g r) := el_ext_rfl h1
        refine heq_of_map_eqToHom A hE2 ?_
        refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
          ((map_comp_apply A _ _ _).symm.trans ?_))
        refine map_eq_of_hom_eq A ?_ _
        change 𝟙 Z ≫ g ≫ 𝟙 W ≫ (eqToHom hE2).hom = g
        rw [el_eqToHom_hom hE2]; simp)
    have hstep2 := hcast2 _ (𝟙 Z ≫ g) (by simp [CtxPath.homComp_hom])
      (A.map (homRestrictShiftInv (γ.homComp (h ≫ f) g r) (𝟙 W))
        (A.map (homRestrict (γ.elem ((h ≫ f) ≫ g) (I.carrier.map g r)) (𝟙 W))
          (A.map (eqToHom hE)
            (backFill hI cA (γ.restrict h) a₁' (f ≫ g) (I.carrier.map g r)))))
      (A.map (homRestrictComp (γ.elem (h ≫ f) r) (𝟙 Z) g)
        (A.map (homRestrict ((γ.restrict h).elem f r) (𝟙 Z))
          (backFill hI cA (γ.restrict h) a₁' f r)))
      (by
        rw [← harg_nat]
        have hE2 : elemRestrict (γ.elem (h ≫ f) r) ((γ.homComp (h ≫ f) g r).hom ≫ 𝟙 W) =
            elemRestrict (γ.elem (h ≫ f) r) (𝟙 Z ≫ g) := el_ext_rfl (by simp [CtxPath.homComp_hom])
        refine heq_of_map_eqToHom A hE2 ?_
        refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
          ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)))).trans
            (map_comp_apply A _ _ _)
        refine map_eq_of_hom_eq A ?_ _
        change g ≫ (eqToHom hE).hom ≫ 𝟙 W ≫ 𝟙 W ≫ (eqToHom hE2).hom = 𝟙 Z ≫ g
        rw [el_eqToHom_hom hE, el_eqToHom_hom hE2]
        simp)
      (extHomRestrictShift (γ.homComp (h ≫ f) g r) (𝟙 W) _ ≫ mW2) mW3
      (by change 𝟙 W ≫ 𝟙 W = 𝟙 W; simp)
    refine (?_ : _ = _).trans hstep2.symm
    refine (?_ : _ = _).trans (congrArg (Bty.map mW3) hnatU)
    refine ((map_comp_apply Bty _ _ _).symm.trans ?_).trans (map_comp_apply Bty _ _ _)
    exact map_eq_of_hom_eq Bty (by change 𝟙 Z ≫ g = g ≫ 𝟙 W; simp) _

private noncomputable def piCompBase {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)} (cA : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (f₀ : PiElem A Bty (γ.elem (𝟙 X) ⊥)) (h : X ⟶ Y)
    (a₁ : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) h)) :
    Bty.obj ((piCompPath hI cA γ h a₁).elem (𝟙 Y) ⊥) :=
  let hEq : (γ.restrict h).elem (𝟙 Y) ⊥ = elemRestrict (γ.elem (𝟙 X) ⊥) h :=
    el_ext_rfl (by
      change γ.atI (h ≫ 𝟙 Y) ⊥ = Γ.map h (γ.atI (𝟙 X) ⊥)
      rw [γ.natural (𝟙 X) h ⊥, Category.id_comp, Category.comp_id, I.map_bot])
  Bty.map (elHom (𝟙 Y) (by
    change extPair A (Γ.map (𝟙 Y) (Γ.map h (γ.atI (𝟙 X) ⊥))) _ = extPair A (γ.atI (h ≫ 𝟙 Y) ⊥) _
    have h1 : Γ.map (𝟙 Y) (Γ.map h (γ.atI (𝟙 X) ⊥)) = γ.atI (h ≫ 𝟙 Y) ⊥ := by
      rw [map_id_apply, γ.natural (𝟙 X) h ⊥, Category.id_comp, Category.comp_id, I.map_bot]
    refine Sigma.ext h1 ?_
    have hE : elMk Y (Γ.map (𝟙 Y) (Γ.map h (γ.atI (𝟙 X) ⊥))) = (γ.restrict h).elem (𝟙 Y) ⊥ :=
      el_ext_rfl h1
    refine heq_of_map_eqToHom A hE ?_
    change A.map (eqToHom hE) (A.map (elHom (𝟙 Y) rfl)
        (A.map (eqToHom hEq) (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥))) = _
    rw [← map_comp_apply A, ← map_comp_apply A]
    have hid : eqToHom hEq ≫ elHom (𝟙 Y) rfl ≫ eqToHom hE = 𝟙 _ := by
      refine Functor.Elements.Hom.ext ?_
      change (eqToHom hEq).hom ≫ 𝟙 Y ≫ (eqToHom hE).hom = 𝟙 Y
      rw [el_eqToHom_hom hEq, el_eqToHom_hom hE]
      simp
    rw [hid, map_id_apply]))
    (f₀.app h (A.map (eqToHom hEq) (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥)))

private theorem piCompBase_face {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)} (cA : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (φ : I.facePresheaf.obj X)
    (u : PartialLine I (piTy A Bty) γ φ) (f₀ : PiElem A Bty (γ.elem (𝟙 X) ⊥))
    (hf₀ : ∀ {Z : Bᵒᵖ} (f' : X ⟶ Z) (hf' : (I.faceSieve φ).arrows f'.unop),
      (piTy A Bty).map (γ.homBot f') f₀ = u.atI f' ⊥ hf')
    (h : X ⟶ Y) (a₁ : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) h))
    {Z : Bᵒᵖ} (f : Y ⟶ Z) (hf : (I.faceSieve (I.facePresheaf.map h φ)).arrows f.unop) :
    Bty.map ((piCompPath hI cA γ h a₁).homBot f) (piCompBase hI cA γ f₀ h a₁) =
      (piCompLine hI cA γ φ u h a₁).atI f ⊥ hf := by
  let a₁' := piCompArg γ h a₁
  let γAB := piCompPath hI cA γ h a₁
  let hEq : (γ.restrict h).elem (𝟙 Y) ⊥ = elemRestrict (γ.elem (𝟙 X) ⊥) h :=
    el_ext_rfl (by
      change γ.atI (h ≫ 𝟙 Y) ⊥ = Γ.map h (γ.atI (𝟙 X) ⊥)
      rw [γ.natural (𝟙 X) h ⊥, Category.id_comp, Category.comp_id, I.map_bot])
  let pZ : PiElem A Bty (γ.elem (h ≫ f) ⊥) := u.atI (h ≫ f) ⊥ hf
  let aF : A.obj (elemRestrict (γ.elem (h ≫ f) ⊥) (𝟙 Z)) :=
    A.map (homRestrict (γ.elem (h ≫ f) ⊥) (𝟙 Z)) (backFill hI cA (γ.restrict h) a₁' f ⊥)
  have hbase := hf₀ (h ≫ f) hf
  have hval :
      Bty.map (extHomRestrictShift (γ.homBot (h ≫ f)) (𝟙 Z) aF)
        (f₀.app ((γ.homBot (h ≫ f)).hom ≫ 𝟙 Z)
          (A.map (homRestrictShiftInv (γ.homBot (h ≫ f)) (𝟙 Z)) aF)) =
      pZ.app (𝟙 Z) aF :=
    congrArg (fun p : PiElem A Bty _ ↦ p.app (𝟙 Z) aF) hbase
  dsimp only [piCompLine]
  change Bty.map (γAB.homBot f) (piCompBase hI cA γ f₀ h a₁) =
    Bty.map (extHomId (γ.elem (h ≫ f) ⊥) (backFill hI cA (γ.restrict h) a₁' f ⊥)) (pZ.app (𝟙 Z) aF)
  rw [← hval, ← map_comp_apply Bty]
  have hnatf := f₀.natural h f
    (A.map (eqToHom hEq) (backFill hI cA (γ.restrict h) a₁' (𝟙 Y) ⊥))
  have hbn : A.map ((γ.restrict h).homBot f) (backFill hI cA (γ.restrict h) a₁' (𝟙 Y) ⊥) =
      backFill hI cA (γ.restrict h) a₁' f ⊥ := by
    have hnat := backFill_natural hI cA (γ.restrict h) a₁' (𝟙 Y) f ⊥
    have he : ∀ (k₁ k₂ : Y ⟶ Z) (hk : k₁ = k₂)
        (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
        (m₁ : (γ.restrict h).elem (𝟙 Y) ⊥ ⟶ (γ.restrict h).elem k₁ r₁)
        (m₂ : (γ.restrict h).elem (𝟙 Y) ⊥ ⟶ (γ.restrict h).elem k₂ r₂)
        (hm : m₁.hom = m₂.hom),
        A.map m₁ (backFill hI cA (γ.restrict h) a₁' (𝟙 Y) ⊥) =
          backFill hI cA (γ.restrict h) a₁' k₁ r₁ →
        A.map m₂ (backFill hI cA (γ.restrict h) a₁' (𝟙 Y) ⊥) =
          backFill hI cA (γ.restrict h) a₁' k₂ r₂ := by
      rintro k₁ _ rfl r₁ _ rfl m₁ m₂ hm hmain
      have : m₁ = m₂ := Functor.Elements.Hom.ext hm
      rw [← this]; exact hmain
    exact he (𝟙 Y ≫ f) f (Category.id_comp f) (I.carrier.map f ⊥) ⊥ (I.map_bot f) _ _ rfl hnat
  have hcast : ∀ (q₁ q₂ : X ⟶ Z) (hq : q₁ = q₂)
      (a₁'' : A.obj (elemRestrict (γ.elem (𝟙 X) ⊥) q₁))
      (a₂'' : A.obj (elemRestrict (γ.elem (𝟙 X) ⊥) q₂))
      (ha' : HEq a₁'' a₂'')
      (m₁ : extEl Z (Γ.map q₁ (γ.atI (𝟙 X) ⊥)) a₁'' ⟶ γAB.elem f ⊥)
      (m₂ : extEl Z (Γ.map q₂ (γ.atI (𝟙 X) ⊥)) a₂'' ⟶ γAB.elem f ⊥)
      (hm : m₁.hom = m₂.hom),
      Bty.map m₁ (f₀.app q₁ a₁'') = Bty.map m₂ (f₀.app q₂ a₂'') := by
    rintro q₁ _ rfl a₁'' _ rfl m₁ m₂ hm
    have : m₁ = m₂ := Functor.Elements.Hom.ext hm
    rw [this]
  let mZ : extEl Z (Γ.map (h ≫ f) (γ.atI (𝟙 X) ⊥))
        (A.map (homRestrictComp (γ.elem (𝟙 X) ⊥) h f)
          (A.map (eqToHom hEq) (backFill hI cA (γ.restrict h) a₁' (𝟙 Y) ⊥))) ⟶ γAB.elem f ⊥ :=
    elHom (𝟙 Z) (by
      change extPair A (Γ.map (𝟙 Z) (Γ.map (h ≫ f) (γ.atI (𝟙 X) ⊥))) _ =
        extPair A (γ.atI (h ≫ f) ⊥) _
      have h1 : Γ.map (𝟙 Z) (Γ.map (h ≫ f) (γ.atI (𝟙 X) ⊥)) = γ.atI (h ≫ f) ⊥ := by
        rw [map_id_apply, γ.natural (𝟙 X) (h ≫ f) ⊥, Category.id_comp, I.map_bot]
      refine Sigma.ext h1 ?_
      rw [← hbn]
      have hE : elMk Z (Γ.map (𝟙 Z) (Γ.map (h ≫ f) (γ.atI (𝟙 X) ⊥))) =
          (γ.restrict h).elem f ⊥ := el_ext_rfl h1
      refine heq_of_map_eqToHom A hE ?_
      change A.map (eqToHom hE) (A.map (elHom (𝟙 Z) rfl)
          (A.map (homRestrictComp (γ.elem (𝟙 X) ⊥) h f)
            (A.map (eqToHom hEq) (backFill hI cA (γ.restrict h) a₁' (𝟙 Y) ⊥)))) = _
      rw [← map_comp_apply A, ← map_comp_apply A, ← map_comp_apply A]
      refine map_eq_of_hom_eq A ?_ _
      change (eqToHom hEq).hom ≫ f ≫ 𝟙 Z ≫ (eqToHom hE).hom = f
      rw [el_eqToHom_hom hEq, el_eqToHom_hom hE]
      simp)
  have hstep := hcast ((γ.homBot (h ≫ f)).hom ≫ 𝟙 Z) (h ≫ f) (by simp [CtxPath.homBot_hom])
    (A.map (homRestrictShiftInv (γ.homBot (h ≫ f)) (𝟙 Z)) aF)
    (A.map (homRestrictComp (γ.elem (𝟙 X) ⊥) h f)
      (A.map (eqToHom hEq) (backFill hI cA (γ.restrict h) a₁' (𝟙 Y) ⊥)))
    (by
      dsimp only [aF]
      rw [← hbn]
      have hE : elemRestrict (γ.elem (𝟙 X) ⊥) ((γ.homBot (h ≫ f)).hom ≫ 𝟙 Z) =
          elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ f) := el_ext_rfl (by simp [CtxPath.homBot_hom])
      refine heq_of_map_eqToHom A hE ?_
      refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
        ((map_comp_apply A _ _ _).symm.trans ?_))).trans (map_comp_apply A _ _ _)
      refine map_eq_of_hom_eq A ?_ _
      change f ≫ 𝟙 Z ≫ 𝟙 Z ≫ (eqToHom hE).hom = (eqToHom hEq).hom ≫ f
      rw [el_eqToHom_hom hE, el_eqToHom_hom hEq]
      simp)
    (extHomRestrictShift (γ.homBot (h ≫ f)) (𝟙 Z) aF ≫
      extHomId (γ.elem (h ≫ f) ⊥) (backFill hI cA (γ.restrict h) a₁' f ⊥)) mZ
    (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
  refine (?_ : _ = _).trans hstep.symm
  refine (?_ : _ = _).trans (congrArg (Bty.map mZ) hnatf)
  dsimp only [piCompBase]
  refine ((map_comp_apply Bty _ _ _).symm.trans ?_).trans (map_comp_apply Bty _ _ _)
  exact map_eq_of_hom_eq Bty (by
    simp [CtxPath.homBot_hom, extHomRestrictComp_hom, mZ]) _

private noncomputable def piCompEndHom {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    {X Y : Bᵒᵖ} (γ : CtxPath I Γ X) (h : X ⟶ Y)
    (a₁ : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) h)) :
    (piCompPath hI cA γ h a₁).elem (𝟙 Y) ⊤ ⟶ extEl Y (Γ.map h (γ.atI (𝟙 X) ⊤)) a₁ :=
  elHom (𝟙 Y) (by
    change extPair A (Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) ⊤))
        (A.map (elHom (𝟙 Y) rfl) (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊤)) =
      extPair A (Γ.map h (γ.atI (𝟙 X) ⊤)) a₁
    have h1 : Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) ⊤) = Γ.map h (γ.atI (𝟙 X) ⊤) := by
      rw [map_id_apply, γ.natural (𝟙 X) h ⊤, Category.id_comp, Category.comp_id, I.map_top]
    refine Sigma.ext h1 ?_
    have hE : elMk Y (Γ.map (𝟙 Y) (γ.atI (h ≫ 𝟙 Y) ⊤)) = elemRestrict (γ.elem (𝟙 X) ⊤) h :=
      el_ext_rfl h1
    refine heq_of_map_eqToHom A hE ?_
    change A.map (eqToHom hE) (A.map (elHom (𝟙 Y) rfl)
        (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊤)) = a₁
    rw [backFill_top]
    dsimp only [piCompArg]
    rw [← map_comp_apply A, ← map_comp_apply A]
    have hid : ∀ m : elemRestrict (γ.elem (𝟙 X) ⊤) h ⟶ elemRestrict (γ.elem (𝟙 X) ⊤) h,
        m.hom = 𝟙 Y → A.map m a₁ = a₁ := by
      intro m hm
      have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
      rw [this, map_id_apply]
    exact hid _ (by
      change 𝟙 Y ≫ (𝟙 Y ≫ (eqToHom hE).hom) = 𝟙 Y
      rw [el_eqToHom_hom hE]
      simp))

private theorem backFill_restrict_heq {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ} (cA : CompStruct I Γ A)
    {X Y Z W : Bᵒᵖ} (γ : CtxPath I Γ X) (h : X ⟶ Y) (g : Y ⟶ Z)
    (a₁ : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) h)) (f : Z ⟶ W) (r : I.carrier.obj W) :
    HEq (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (g ≫ f) r)
      (backFill hI cA (γ.restrict (h ≫ g))
        (piCompArg γ (h ≫ g) (A.map (homRestrictComp (γ.elem (𝟙 X) ⊤) h g) a₁)) f r) := by
  rw [backFill_restrict]
  have hγeq : (γ.restrict h).restrict g = γ.restrict (h ≫ g) := by
    apply CtxPath.ext; funext W' k s; simp [CtxPath.restrict_atI, Category.assoc]
  have hstep : ∀ (γ₁ γ₂ : CtxPath I Γ Z) (hγ : γ₁ = γ₂)
      (b₁ : A.obj (γ₁.elem (𝟙 Z) ⊤)) (b₂ : A.obj (γ₂.elem (𝟙 Z) ⊤)) (hb : HEq b₁ b₂),
      HEq (backFill hI cA γ₁ b₁ f r) (backFill hI cA γ₂ b₂ f r) := by
    rintro γ₁ _ rfl b₁ _ rfl; rfl
  refine hstep _ _ hγeq _ _ ?_
  have hEt : ((γ.restrict h).restrict g).elem (𝟙 Z) ⊤ = (γ.restrict (h ≫ g)).elem (𝟙 Z) ⊤ :=
    congrArg (fun p : CtxPath I Γ Z ↦ p.elem (𝟙 Z) ⊤) hγeq
  refine heq_of_map_eqToHom A hEt ?_
  dsimp only [piCompArg]
  rw [← map_comp_apply A, ← map_comp_apply A, ← map_comp_apply A]
  refine map_eq_of_hom_eq A ?_ _
  change 𝟙 Y ≫ (g ≫ (eqToHom hEt).hom) = g ≫ 𝟙 Z
  rw [el_eqToHom_hom hEt]
  simp

/-- `Π`-types preserve composition structures via backward Kan filling in `A` and composition
in `B`. -/
noncomputable def piCompStruct {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
    {Γ : PshCtx.{u, v, w} B} {A : PshTy.{u, v, w, w₁} Γ}
    {Bty : PshTy.{u, v, max w w₁, w₂} (extCtx Γ A)}
    (cA : CompStruct I Γ A) (cB : CompStruct I (extCtx Γ A) Bty) :
    CompStruct I Γ (piTy A Bty) where
  comp {X} γ φ u f₀ hf₀ :=
    { app := fun {Y} h a₁ ↦
        Bty.map (piCompEndHom hI cA γ h a₁)
          (cB.comp (piCompPath hI cA γ h a₁) (I.facePresheaf.map h φ)
            (piCompLine hI cA γ φ u h a₁) (piCompBase hI cA γ f₀ h a₁)
            (fun f hf ↦ piCompBase_face hI cA γ φ u f₀ hf₀ h a₁ f hf))
      natural := fun {Y Z} h g a₁ ↦ by
        let a₁g := A.map (homRestrictComp (γ.elem (𝟙 X) ⊤) h g) a₁
        have hφeq : I.facePresheaf.map g (I.facePresheaf.map h φ) =
            I.facePresheaf.map (h ≫ g) φ := by rw [Functor.map_comp]; rfl
        have hγAB : (piCompPath hI cA γ h a₁).restrict g = piCompPath hI cA γ (h ≫ g) a₁g := by
          apply CtxPath.ext; funext W f r
          have h1 : γ.atI (h ≫ (g ≫ f)) r = γ.atI ((h ≫ g) ≫ f) r := by rw [Category.assoc]
          exact Sigma.ext h1 (backFill_restrict_heq hI cA γ h g a₁ f r)
        have heqT := congrArg (fun p : CtxPath I (extCtx Γ A) Z ↦ p.elem (𝟙 Z) ⊤) hγAB
        let mZ' : ((piCompPath hI cA γ h a₁).restrict g).elem (𝟙 Z) ⊤ ⟶
            extEl Z (Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊤)) a₁g :=
          eqToHom heqT ≫ piCompEndHom hI cA γ (h ≫ g) a₁g
        have hlhs : ∀ x : Bty.obj ((piCompPath hI cA γ h a₁).elem (𝟙 Y) ⊤),
            Bty.map (extHomRestrictComp (γ.elem (𝟙 X) ⊤) h g a₁)
              (Bty.map (piCompEndHom hI cA γ h a₁) x) =
            Bty.map mZ' (Bty.map ((piCompPath hI cA γ h a₁).homTopRestrict g) x) := fun x ↦ by
          rw [← map_comp_apply Bty, ← map_comp_apply Bty]
          refine map_eq_of_hom_eq Bty ?_ x
          change 𝟙 Y ≫ g = g ≫ ((eqToHom heqT).hom ≫ 𝟙 Z)
          rw [el_eqToHom_hom heqT]
          simp
        rw [hlhs, cB.comp_natural]
        refine cB.map_comp_congr hγAB hφeq ?_ ?_ _ _ mZ' (piCompEndHom hI cA γ (h ≫ g) a₁g) (by
          change (eqToHom heqT).hom ≫ 𝟙 Z = 𝟙 Z
          rw [el_eqToHom_hom heqT]
          simp)
        · refine PartialLine.heq_of_atI_heq hγAB hφeq fun {W} f r h₁ h₂ ↦ ?_
          have heqW := congrArg (fun p : CtxPath I (extCtx Γ A) Z ↦ p.elem f r) hγAB
          refine heq_of_map_eqToHom Bty heqW ?_
          let h1' : (I.faceSieve φ).arrows (h ≫ (g ≫ f)).unop := h₁
          let h2' : (I.faceSieve φ).arrows ((h ≫ g) ≫ f).unop := h₂
          have he : ∀ (p₁ p₂ : X ⟶ W) (hp : p₁ = p₂)
              (h1 : (I.faceSieve φ).arrows p₁.unop) (h2 : (I.faceSieve φ).arrows p₂.unop)
              (a₁'' : A.obj (elemRestrict (γ.elem p₁ r) (𝟙 W)))
              (a₂'' : A.obj (elemRestrict (γ.elem p₂ r) (𝟙 W)))
              (ha' : HEq a₁'' a₂'')
              (m₁ : extEl W (Γ.map (𝟙 W) (γ.atI p₁ r)) a₁'' ⟶
                (piCompPath hI cA γ (h ≫ g) a₁g).elem f r)
              (m₂ : extEl W (Γ.map (𝟙 W) (γ.atI p₂ r)) a₂'' ⟶
                (piCompPath hI cA γ (h ≫ g) a₁g).elem f r) (hm : m₁.hom = m₂.hom),
              Bty.map m₁ ((u.atI p₁ r h1).app (𝟙 W) a₁'') =
              Bty.map m₂ ((u.atI p₂ r h2).app (𝟙 W) a₂'') := by
            rintro p₁ _ rfl _ _ a₁'' _ rfl m₁ m₂ hm
            have : m₁ = m₂ := Functor.Elements.Hom.ext hm
            rw [this]
          refine (map_comp_apply Bty _ (eqToHom heqW) _).symm.trans ?_
          refine he (h ≫ (g ≫ f)) ((h ≫ g) ≫ f) (Category.assoc h g f).symm h1' h2' _ _ ?_ _ _ (by
            change 𝟙 W ≫ (eqToHom heqW).hom = 𝟙 W
            rw [el_eqToHom_hom heqW]
            simp)
          have hE : elemRestrict (γ.elem (h ≫ (g ≫ f)) r) (𝟙 W) =
              elemRestrict (γ.elem ((h ≫ g) ≫ f) r) (𝟙 W) := el_ext_rfl (by rw [Category.assoc])
          refine heq_of_map_eqToHom A hE ?_
          have hstep : ∀ (e₁ e₂ : Γ.Elements) (he' : e₁ = e₂)
              (x₁ : A.obj e₁) (x₂ : A.obj e₂) (hx : HEq x₁ x₂)
              (m₁ : e₁ ⟶ elemRestrict (γ.elem ((h ≫ g) ≫ f) r) (𝟙 W))
              (m₂ : e₂ ⟶ elemRestrict (γ.elem ((h ≫ g) ≫ f) r) (𝟙 W))
              (hm : HEq m₁.hom m₂.hom),
              A.map m₁ x₁ = A.map m₂ x₂ := by
            rintro e₁ _ rfl x₁ _ rfl m₁ m₂ hm
            have : m₁ = m₂ := Functor.Elements.Hom.ext (eq_of_heq hm)
            rw [this]
          have hfeq : γ.atI (h ≫ (g ≫ f)) r = γ.atI ((h ≫ g) ≫ f) r := by rw [Category.assoc]
          refine (map_comp_apply A _ _ _).symm.trans ?_
          exact hstep ((γ.restrict h).elem (g ≫ f) r) ((γ.restrict (h ≫ g)).elem f r)
            (el_ext_rfl hfeq) _ _ (backFill_restrict_heq hI cA γ h g a₁ f r) _ _ (heq_of_eq (by
              change 𝟙 W ≫ (eqToHom hE).hom = 𝟙 W
              rw [el_eqToHom_hom hE]
              simp))
        · have heqB := congrArg (fun p : CtxPath I (extCtx Γ A) Z ↦ p.elem (𝟙 Z) ⊥) hγAB
          refine heq_of_map_eqToHom Bty heqB ?_
          let hEq1 : (γ.restrict h).elem (𝟙 Y) ⊥ = elemRestrict (γ.elem (𝟙 X) ⊥) h :=
            el_ext_rfl (by
              change γ.atI (h ≫ 𝟙 Y) ⊥ = Γ.map h (γ.atI (𝟙 X) ⊥)
              rw [γ.natural (𝟙 X) h ⊥, Category.id_comp, Category.comp_id, I.map_bot])
          let hEq2 : (γ.restrict (h ≫ g)).elem (𝟙 Z) ⊥ = elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ g) :=
            el_ext_rfl (by
              change γ.atI ((h ≫ g) ≫ 𝟙 Z) ⊥ = Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊥)
              rw [γ.natural (𝟙 X) (h ≫ g) ⊥, Category.id_comp, Category.comp_id, I.map_bot])
          let f₀' : PiElem A Bty (γ.elem (𝟙 X) ⊥) := f₀
          have hnatf := f₀'.natural h g
            (A.map (eqToHom hEq1) (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥))
          have harg_eq :
              A.map (homRestrictComp (γ.elem (𝟙 X) ⊥) h g)
                (A.map (eqToHom hEq1) (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥)) =
              A.map (eqToHom hEq2)
                (backFill hI cA (γ.restrict (h ≫ g)) (piCompArg γ (h ≫ g) a₁g) (𝟙 Z) ⊥) := by
            have hbn := backFill_natural hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) g ⊥
            have hbn' : A.map ((γ.restrict h).homBotRestrict g)
                (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥) =
                backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (g ≫ 𝟙 Z) ⊥ := by
              have he : ∀ (k₁ k₂ : Y ⟶ Z) (hk : k₁ = k₂)
                  (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
                  (m₁ : (γ.restrict h).elem (𝟙 Y) ⊥ ⟶ (γ.restrict h).elem k₁ r₁)
                  (m₂ : (γ.restrict h).elem (𝟙 Y) ⊥ ⟶ (γ.restrict h).elem k₂ r₂)
                  (hm : m₁.hom = m₂.hom),
                  A.map m₁ (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥) =
                    backFill hI cA (γ.restrict h) (piCompArg γ h a₁) k₁ r₁ →
                  A.map m₂ (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥) =
                    backFill hI cA (γ.restrict h) (piCompArg γ h a₁) k₂ r₂ := by
                rintro k₁ _ rfl r₁ _ rfl m₁ m₂ hm hmain
                have : m₁ = m₂ := Functor.Elements.Hom.ext hm
                rw [← this]; exact hmain
              exact he (𝟙 Y ≫ g) (g ≫ 𝟙 Z) (by simp) (I.carrier.map g ⊥) ⊥ (I.map_bot g) _ _ rfl hbn
            have hE : (γ.restrict h).elem (g ≫ 𝟙 Z) ⊥ = elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ g) :=
              el_ext_rfl (by
                change γ.atI (h ≫ (g ≫ 𝟙 Z)) ⊥ = Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊥)
                rw [γ.natural (𝟙 X) (h ≫ g) ⊥, Category.id_comp, Category.comp_id, I.map_bot])
            have hhom : eqToHom hEq1 ≫ homRestrictComp (γ.elem (𝟙 X) ⊥) h g =
                (γ.restrict h).homBotRestrict g ≫ eqToHom hE := by
              refine Functor.Elements.Hom.ext ?_
              change (eqToHom hEq1).hom ≫ g = g ≫ (eqToHom hE).hom
              rw [el_eqToHom_hom hEq1, el_eqToHom_hom hE]
              simp
            rw [← map_comp_apply A, hhom, map_comp_apply A, hbn']
            have hstep : ∀ (e₁ e₂ : Γ.Elements) (he' : e₁ = e₂)
                (x₁ : A.obj e₁) (x₂ : A.obj e₂) (hx : HEq x₁ x₂)
                (m₁ : e₁ ⟶ elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ g))
                (m₂ : e₂ ⟶ elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ g)) (hm : HEq m₁.hom m₂.hom),
                A.map m₁ x₁ = A.map m₂ x₂ := by
              rintro e₁ _ rfl x₁ _ rfl m₁ m₂ hm
              have : m₁ = m₂ := Functor.Elements.Hom.ext (eq_of_heq hm)
              rw [this]
            have hfeq : γ.atI (h ≫ (g ≫ 𝟙 Z)) ⊥ = γ.atI ((h ≫ g) ≫ 𝟙 Z) ⊥ := by
              rw [Category.assoc]
            exact hstep ((γ.restrict h).elem (g ≫ 𝟙 Z) ⊥) ((γ.restrict (h ≫ g)).elem (𝟙 Z) ⊥)
              (el_ext_rfl hfeq)
              _ _ (backFill_restrict_heq hI cA γ h g a₁ (𝟙 Z) ⊥) _ _ (heq_of_eq (by
                change (eqToHom hE).hom = (eqToHom hEq2).hom
                rw [el_eqToHom_hom hE, el_eqToHom_hom hEq2]))
          let mZ0 : extEl Z (Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊥))
                (A.map (homRestrictComp (γ.elem (𝟙 X) ⊥) h g)
                  (A.map (eqToHom hEq1)
                    (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥))) ⟶
              (piCompPath hI cA γ (h ≫ g) a₁g).elem (𝟙 Z) ⊥ :=
            elHom (𝟙 Z) (by
              change extPair A (Γ.map (𝟙 Z) (Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊥))) _ =
                extPair A (γ.atI ((h ≫ g) ≫ 𝟙 Z) ⊥) _
              have hfst : Γ.map (𝟙 Z) (Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊥)) =
                  γ.atI ((h ≫ g) ≫ 𝟙 Z) ⊥ := by
                rw [map_id_apply, γ.natural (𝟙 X) (h ≫ g) ⊥, Category.id_comp, Category.comp_id,
                  I.map_bot]
              refine Sigma.ext hfst ?_
              have hE : elMk Z (Γ.map (𝟙 Z) (Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊥))) =
                  (γ.restrict (h ≫ g)).elem (𝟙 Z) ⊥ := el_ext_rfl hfst
              refine heq_of_map_eqToHom A hE ?_
              change A.map (eqToHom hE)
                (A.map (elHom (𝟙 Z) rfl : elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ g) ⟶ _) _) = _
              rw [harg_eq, ← map_comp_apply A, ← map_comp_apply A]
              have hid : eqToHom hEq2 ≫ elHom (𝟙 Z) rfl ≫ eqToHom hE = 𝟙 _ := by
                refine Functor.Elements.Hom.ext ?_
                change (eqToHom hEq2).hom ≫ 𝟙 Z ≫ (eqToHom hE).hom = 𝟙 Z
                rw [el_eqToHom_hom hEq2, el_eqToHom_hom hE]
                simp
              rw [hid, map_id_apply])
          have h1 :
              Bty.map (eqToHom heqB)
                (Bty.map ((piCompPath hI cA γ h a₁).homBotRestrict g)
                  (piCompBase hI cA γ f₀' h a₁)) =
              Bty.map mZ0 (f₀'.app (h ≫ g)
                (A.map (homRestrictComp (γ.elem (𝟙 X) ⊥) h g)
                  (A.map (eqToHom hEq1)
                    (backFill hI cA (γ.restrict h) (piCompArg γ h a₁) (𝟙 Y) ⊥)))) := by
            dsimp only [piCompBase]
            rw [← hnatf, ← map_comp_apply Bty, ← map_comp_apply Bty, ← map_comp_apply Bty]
            refine map_eq_of_hom_eq Bty ?_ _
            change 𝟙 Y ≫ g ≫ (eqToHom heqB).hom = g ≫ 𝟙 Z
            rw [el_eqToHom_hom heqB]
            simp
          change Bty.map (eqToHom heqB)
              (Bty.map ((piCompPath hI cA γ h a₁).homBotRestrict g) (piCompBase hI cA γ f₀' h a₁)) =
            piCompBase hI cA γ f₀' (h ≫ g) a₁g
          rw [h1]
          dsimp only [piCompBase]
          have hcast : ∀ (a₁'' a₂'' : A.obj (elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ g)))
              (ha : a₁'' = a₂'')
              (m₁ : extEl Z (Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊥)) a₁'' ⟶
                (piCompPath hI cA γ (h ≫ g) a₁g).elem (𝟙 Z) ⊥)
              (m₂ : extEl Z (Γ.map (h ≫ g) (γ.atI (𝟙 X) ⊥)) a₂'' ⟶
                (piCompPath hI cA γ (h ≫ g) a₁g).elem (𝟙 Z) ⊥)
              (hm : m₁.hom = m₂.hom),
              Bty.map m₁ (f₀'.app (h ≫ g) a₁'') = Bty.map m₂ (f₀'.app (h ≫ g) a₂'') := by
            rintro a₁'' _ rfl m₁ m₂ hm
            have : m₁ = m₂ := Functor.Elements.Hom.ext hm
            rw [this]
          exact hcast _ _ harg_eq mZ0 _ rfl }
  comp_face {X} γ φ u f₀ hf₀ {Y} h hf := by
    apply PiElem.ext
    funext Z g a₁
    have hmem : (I.faceSieve (I.facePresheaf.map (h ≫ g) φ)).arrows (𝟙 Z.unop) := by
      change (I.faceSieve φ).arrows ((h ≫ g) ≫ 𝟙 Z).unop
      rw [Category.comp_id]; exact (I.faceSieve φ).downward_closed hf g.unop
    let a₁' : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) (h ≫ g)) :=
      A.map (homRestrictShiftInv (γ.homTop h) g) a₁
    let γAB := piCompPath hI cA γ (h ≫ g) a₁'
    let mZ : γAB.elem (𝟙 Z) ⊤ ⟶ extEl Z (Γ.map g (γ.atI h ⊤)) a₁ :=
      elHom (𝟙 Z) (by
        change extPair A (Γ.map (𝟙 Z) (γ.atI ((h ≫ g) ≫ 𝟙 Z) ⊤))
            (A.map (elHom (𝟙 Z) rfl)
              (backFill hI cA (γ.restrict (h ≫ g)) (piCompArg γ (h ≫ g) a₁') (𝟙 Z) ⊤)) =
          extPair A (Γ.map g (γ.atI h ⊤)) a₁
        have h1 : Γ.map (𝟙 Z) (γ.atI ((h ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map g (γ.atI h ⊤) := by
          rw [map_id_apply, Category.comp_id, γ.natural h g ⊤, I.map_top]
        refine Sigma.ext h1 ?_
        have hE : elMk Z (Γ.map (𝟙 Z) (γ.atI ((h ≫ g) ≫ 𝟙 Z) ⊤)) =
            elemRestrict (γ.elem h ⊤) g := el_ext_rfl h1
        refine heq_of_map_eqToHom A hE ?_
        change A.map (eqToHom hE) (A.map (elHom (𝟙 Z) rfl)
            (backFill hI cA (γ.restrict (h ≫ g)) (piCompArg γ (h ≫ g) a₁') (𝟙 Z) ⊤)) = a₁
        rw [backFill_top]
        dsimp only [piCompArg, a₁']
        refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
          ((map_comp_apply A _ _ _).symm.trans ?_))
        refine (map_eq_of_hom_eq A ?_ a₁).trans (map_id_apply A a₁)
        change 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z ≫ (eqToHom hE).hom = 𝟙 Z
        rw [el_eqToHom_hom hE]
        simp)
    have hm : piCompEndHom hI cA γ (h ≫ g) a₁' ≫ extHomRestrictShift (γ.homTop h) g a₁ =
        γAB.homTop (𝟙 Z) ≫ mZ :=
      Functor.Elements.Hom.ext (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; rfl)
    let pY : PiElem A Bty (γ.elem h ⊤) := u.atI h ⊤ hf
    refine (map_comp_apply Bty (piCompEndHom hI cA γ (h ≫ g) a₁')
      (extHomRestrictShift (γ.homTop h) g a₁)
      (cB.comp γAB (I.facePresheaf.map (h ≫ g) φ)
        (piCompLine hI cA γ φ u (h ≫ g) a₁') (piCompBase hI cA γ f₀ (h ≫ g) a₁')
        (piCompBase_face hI cA γ φ u f₀ hf₀ (h ≫ g) a₁'))).symm.trans ?_
    rw [hm, map_comp_apply Bty, cB.comp_face _ _ _ _ _ (𝟙 Z) hmem]
    dsimp only [piCompLine]
    refine (map_comp_apply Bty _ _ _).symm.trans ?_
    have hun := u.natural h g ⊤ hf
    have hE0 : elemRestrict (γ.elem h ⊤) g =
        elemRestrict (γ.elem (h ≫ g) (I.carrier.map g ⊤)) (𝟙 Z) :=
      el_ext_rfl (by rw [map_id_apply, γ.natural h g ⊤])
    let pZ : PiElem A Bty (γ.elem (h ≫ g) (I.carrier.map g ⊤)) :=
      u.atI (h ≫ g) (I.carrier.map g ⊤) ((I.faceSieve φ).downward_closed hf g.unop)
    have hval :
        Bty.map (extHomRestrictShift (γ.homComp h g ⊤) (𝟙 Z) (A.map (eqToHom hE0) a₁))
          (pY.app ((γ.homComp h g ⊤).hom ≫ 𝟙 Z)
            (A.map (homRestrictShiftInv (γ.homComp h g ⊤) (𝟙 Z)) (A.map (eqToHom hE0) a₁))) =
        pZ.app (𝟙 Z) (A.map (eqToHom hE0) a₁) :=
      congrArg (fun p : PiElem A Bty _ ↦ p.app (𝟙 Z) (A.map (eqToHom hE0) a₁)) hun
    let mZ3 : extEl Z (Γ.map (𝟙 Z) (γ.atI (h ≫ g) (I.carrier.map g ⊤))) (A.map (eqToHom hE0) a₁) ⟶
        extEl Z (Γ.map g (γ.atI h ⊤)) a₁ :=
      elHom (𝟙 Z) (by
        change extPair A (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (h ≫ g) (I.carrier.map g ⊤)))) _ =
          extPair A (Γ.map g (γ.atI h ⊤)) a₁
        have h1 : Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (h ≫ g) (I.carrier.map g ⊤))) =
            Γ.map g (γ.atI h ⊤) := by
          rw [map_id_apply, map_id_apply, γ.natural h g ⊤]
        refine Sigma.ext h1 ?_
        have hE : elMk Z (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (h ≫ g) (I.carrier.map g ⊤)))) =
            elemRestrict (γ.elem h ⊤) g := el_ext_rfl h1
        refine heq_of_map_eqToHom A hE ?_
        change A.map (eqToHom hE) (A.map (elHom (𝟙 Z) rfl) (A.map (eqToHom hE0) a₁)) = a₁
        rw [← map_comp_apply A, ← map_comp_apply A]
        have hid : eqToHom hE0 ≫ elHom (𝟙 Z) rfl ≫ eqToHom hE = 𝟙 _ := by
          refine Functor.Elements.Hom.ext ?_
          change (eqToHom hE0).hom ≫ 𝟙 Z ≫ (eqToHom hE).hom = 𝟙 Z
          rw [el_eqToHom_hom hE0, el_eqToHom_hom hE]
          simp
        rw [hid, map_id_apply])
    have hstep1 :
        Bty.map (extHomId ((γ.restrict (h ≫ g)).elem (𝟙 Z) ⊤)
            (backFill hI cA (γ.restrict (h ≫ g)) (piCompArg γ (h ≫ g) a₁') (𝟙 Z) ⊤) ≫ mZ)
          ((u.atI ((h ≫ g) ≫ 𝟙 Z) ⊤ hmem).app (𝟙 Z)
            (A.map (homRestrict ((γ.restrict (h ≫ g)).elem (𝟙 Z) ⊤) (𝟙 Z))
              (backFill hI cA (γ.restrict (h ≫ g)) (piCompArg γ (h ≫ g) a₁') (𝟙 Z) ⊤))) =
        Bty.map mZ3 (pZ.app (𝟙 Z) (A.map (eqToHom hE0) a₁)) := by
      have he : ∀ (p₁ p₂ : X ⟶ Z) (hp : p₁ = p₂)
          (s₁ s₂ : I.carrier.obj Z) (hs : s₁ = s₂)
          (h1 : (I.faceSieve φ).arrows p₁.unop) (h2 : (I.faceSieve φ).arrows p₂.unop)
          (a₁'' : A.obj (elemRestrict (γ.elem p₁ s₁) (𝟙 Z)))
          (a₂'' : A.obj (elemRestrict (γ.elem p₂ s₂) (𝟙 Z)))
          (ha' : HEq a₁'' a₂'')
          (m₁ : extEl Z (Γ.map (𝟙 Z) (γ.atI p₁ s₁)) a₁'' ⟶ extEl Z (Γ.map g (γ.atI h ⊤)) a₁)
          (m₂ : extEl Z (Γ.map (𝟙 Z) (γ.atI p₂ s₂)) a₂'' ⟶ extEl Z (Γ.map g (γ.atI h ⊤)) a₁)
          (hm' : m₁.hom = m₂.hom),
          Bty.map m₁ ((u.atI p₁ s₁ h1).app (𝟙 Z) a₁'') =
          Bty.map m₂ ((u.atI p₂ s₂ h2).app (𝟙 Z) a₂'') := by
        rintro p₁ _ rfl s₁ _ rfl _ _ a₁'' _ rfl m₁ m₂ hm'
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm'
        rw [this]
      refine he ((h ≫ g) ≫ 𝟙 Z) (h ≫ g) (Category.comp_id _) ⊤ (I.carrier.map g ⊤)
        (I.map_top g).symm
        hmem ((I.faceSieve φ).downward_closed hf g.unop) _ _ ?_ _ mZ3
        (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
      have hE : elemRestrict (γ.elem ((h ≫ g) ≫ 𝟙 Z) ⊤) (𝟙 Z) =
          elemRestrict (γ.elem (h ≫ g) (I.carrier.map g ⊤)) (𝟙 Z) :=
        el_ext_rfl (by simp [I.map_top])
      refine heq_of_map_eqToHom A hE ?_
      rw [backFill_top]
      dsimp only [piCompArg, a₁']
      refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
        ((map_comp_apply A _ _ _).symm.trans ?_))
      refine map_eq_of_hom_eq A ?_ _
      change 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z ≫ (eqToHom hE).hom = (eqToHom hE0).hom
      rw [el_eqToHom_hom hE, el_eqToHom_hom hE0]
      simp
    refine hstep1.trans ((congrArg (Bty.map mZ3) hval.symm).trans
      ((map_comp_apply Bty _ _ _).symm.trans ?_))
    have he2 : ∀ (q₁ q₂ : Y ⟶ Z) (hq : q₁ = q₂)
        (a₁'' : A.obj (elemRestrict (γ.elem h ⊤) q₁))
        (a₂'' : A.obj (elemRestrict (γ.elem h ⊤) q₂))
        (ha' : HEq a₁'' a₂'')
        (m : extEl Z (Γ.map q₁ (γ.atI h ⊤)) a₁'' ⟶ extEl Z (Γ.map q₂ (γ.atI h ⊤)) a₂'')
        (hm' : m.hom = 𝟙 Z),
        Bty.map m (pY.app q₁ a₁'') = pY.app q₂ a₂'' := by
      rintro q₁ _ rfl a₁'' _ rfl m hm'
      have : m = 𝟙 _ := Functor.Elements.Hom.ext hm'
      rw [this, map_id_apply]
    refine he2 ((γ.homComp h g ⊤).hom ≫ 𝟙 Z) g (by simp [CtxPath.homComp_hom]) _ a₁ ?_ _
      (by simp [extHomRestrictShift_hom, mZ3])
    have hE : elemRestrict (γ.elem h ⊤) ((γ.homComp h g ⊤).hom ≫ 𝟙 Z) =
        elemRestrict (γ.elem h ⊤) g := el_ext_rfl (by simp [CtxPath.homComp_hom])
    refine heq_of_map_eqToHom A hE ?_
    rw [← map_comp_apply A, ← map_comp_apply A]
    have hid : eqToHom hE0 ≫ homRestrictShiftInv (γ.homComp h g ⊤) (𝟙 Z) ≫ eqToHom hE = 𝟙 _ := by
      refine Functor.Elements.Hom.ext ?_
      change (eqToHom hE0).hom ≫ 𝟙 Z ≫ (eqToHom hE).hom = 𝟙 Z
      rw [el_eqToHom_hom hE0, el_eqToHom_hom hE]
      simp
    rw [hid, map_id_apply]
  comp_natural {X Y} γ φ u f₀ hf₀ h := by
    apply PiElem.ext
    funext Z g a₁
    have hφeq : I.facePresheaf.map (h ≫ g) φ =
        I.facePresheaf.map g (I.facePresheaf.map h φ) := by rw [Functor.map_comp]; rfl
    have hγeq : γ.restrict (h ≫ g) = (γ.restrict h).restrict g := by
      apply CtxPath.ext; funext W k s; simp [CtxPath.restrict_atI, Category.assoc]
    let a₁' : A.obj (elemRestrict (γ.elem (𝟙 X) ⊤) (h ≫ g)) :=
      A.map (homRestrictShiftInv (γ.homTopRestrict h) g) a₁
    have hbf_arg : HEq (piCompArg γ (h ≫ g) a₁') (piCompArg (γ.restrict h) g a₁) := by
      have hEt : (γ.restrict (h ≫ g)).elem (𝟙 Z) ⊤ = ((γ.restrict h).restrict g).elem (𝟙 Z) ⊤ :=
        congrArg (fun p : CtxPath I Γ Z ↦ p.elem (𝟙 Z) ⊤) hγeq
      refine heq_of_map_eqToHom A hEt ?_
      dsimp only [piCompArg, a₁']
      refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)
      refine map_eq_of_hom_eq A ?_ _
      change 𝟙 Z ≫ 𝟙 Z ≫ (eqToHom hEt).hom = 𝟙 Z
      rw [el_eqToHom_hom hEt]
      simp
    have hbf_heq : ∀ {W : Bᵒᵖ} (f : Z ⟶ W) (r : I.carrier.obj W),
        HEq (backFill hI cA (γ.restrict (h ≫ g)) (piCompArg γ (h ≫ g) a₁') f r)
          (backFill hI cA ((γ.restrict h).restrict g) (piCompArg (γ.restrict h) g a₁) f r) := by
      intro W f r
      have hstep : ∀ (γ₁ γ₂ : CtxPath I Γ Z) (hγ : γ₁ = γ₂)
          (b₁ : A.obj (γ₁.elem (𝟙 Z) ⊤)) (b₂ : A.obj (γ₂.elem (𝟙 Z) ⊤)) (hb : HEq b₁ b₂),
          HEq (backFill hI cA γ₁ b₁ f r) (backFill hI cA γ₂ b₂ f r) := by
        rintro γ₁ _ rfl b₁ _ rfl; rfl
      exact hstep _ _ hγeq _ _ hbf_arg
    have hγAB : piCompPath hI cA γ (h ≫ g) a₁' = piCompPath hI cA (γ.restrict h) g a₁ := by
      apply CtxPath.ext; funext W f r
      have h1 : γ.atI ((h ≫ g) ≫ f) r = γ.atI (h ≫ (g ≫ f)) r := by rw [Category.assoc]
      exact Sigma.ext h1 (hbf_heq f r)
    refine (map_comp_apply Bty (piCompEndHom hI cA γ (h ≫ g) a₁')
      (extHomRestrictShift (γ.homTopRestrict h) g a₁)
      (cB.comp (piCompPath hI cA γ (h ≫ g) a₁') (I.facePresheaf.map (h ≫ g) φ)
        (piCompLine hI cA γ φ u (h ≫ g) a₁') (piCompBase hI cA γ f₀ (h ≫ g) a₁')
        (piCompBase_face hI cA γ φ u f₀ hf₀ (h ≫ g) a₁'))).symm.trans ?_
    refine cB.map_comp_congr hγAB hφeq ?_ ?_ _ _
      (piCompEndHom hI cA γ (h ≫ g) a₁' ≫ extHomRestrictShift (γ.homTopRestrict h) g a₁)
      (piCompEndHom hI cA (γ.restrict h) g a₁) (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
    · refine PartialLine.heq_of_atI_heq hγAB hφeq fun {W} f r h₁ h₂ ↦ ?_
      have heqW := congrArg (fun p : CtxPath I (extCtx Γ A) Z ↦ p.elem f r) hγAB
      refine heq_of_map_eqToHom Bty heqW ?_
      dsimp only [piCompLine]
      refine (map_comp_apply Bty _ _ _).symm.trans ?_
      have he : ∀ (p₁ p₂ : X ⟶ W) (hp : p₁ = p₂)
          (h1 : (I.faceSieve φ).arrows p₁.unop) (h2 : (I.faceSieve φ).arrows p₂.unop)
          (a₁'' : A.obj (elemRestrict (γ.elem p₁ r) (𝟙 W)))
          (a₂'' : A.obj (elemRestrict (γ.elem p₂ r) (𝟙 W)))
          (ha' : HEq a₁'' a₂'')
          (m₁ : extEl W (Γ.map (𝟙 W) (γ.atI p₁ r)) a₁'' ⟶
            (piCompPath hI cA (γ.restrict h) g a₁).elem f r)
          (m₂ : extEl W (Γ.map (𝟙 W) (γ.atI p₂ r)) a₂'' ⟶
            (piCompPath hI cA (γ.restrict h) g a₁).elem f r) (hm' : m₁.hom = m₂.hom),
          Bty.map m₁ ((u.atI p₁ r h1).app (𝟙 W) a₁'') =
          Bty.map m₂ ((u.atI p₂ r h2).app (𝟙 W) a₂'') := by
        rintro p₁ _ rfl _ _ a₁'' _ rfl m₁ m₂ hm'
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm'
        rw [this]
      refine he ((h ≫ g) ≫ f) (h ≫ (g ≫ f)) (Category.assoc h g f) _ _ _ _ ?_ _ _ (by
        change 𝟙 W ≫ (eqToHom heqW).hom = 𝟙 W
        rw [el_eqToHom_hom heqW]
        simp)
      have hstep : ∀ (γ₁ γ₂ : CtxPath I Γ Z) (hγ : γ₁ = γ₂)
          (b₁ : A.obj (γ₁.elem (𝟙 Z) ⊤)) (b₂ : A.obj (γ₂.elem (𝟙 Z) ⊤)) (hb : HEq b₁ b₂),
          HEq (A.map (homRestrict (γ₁.elem f r) (𝟙 W)) (backFill hI cA γ₁ b₁ f r))
            (A.map (homRestrict (γ₂.elem f r) (𝟙 W)) (backFill hI cA γ₂ b₂ f r)) := by
        rintro γ₁ _ rfl b₁ _ rfl; rfl
      exact hstep _ _ hγeq _ _ hbf_arg
    · have heqB := congrArg (fun p : CtxPath I (extCtx Γ A) Z ↦ p.elem (𝟙 Z) ⊥) hγAB
      refine heq_of_map_eqToHom Bty heqB ?_
      let f₀' : PiElem A Bty (γ.elem (𝟙 X) ⊥) := f₀
      change Bty.map (eqToHom heqB) (piCompBase hI cA γ f₀ (h ≫ g) a₁') =
        piCompBase hI cA (γ.restrict h) ((piTy A Bty).map (γ.homBotRestrict h) f₀) g a₁
      dsimp only [piCompBase]
      refine ((map_comp_apply Bty _ _ _).symm.trans ?_).trans (map_comp_apply Bty _ _ _)
      have he : ∀ (p₁ p₂ : X ⟶ Z) (hp : p₁ = p₂)
          (a₁'' : A.obj (elemRestrict (γ.elem (𝟙 X) ⊥) p₁))
          (a₂'' : A.obj (elemRestrict (γ.elem (𝟙 X) ⊥) p₂))
          (ha' : HEq a₁'' a₂'')
          (m₁ : extEl Z (Γ.map p₁ (γ.atI (𝟙 X) ⊥)) a₁'' ⟶
            (piCompPath hI cA (γ.restrict h) g a₁).elem (𝟙 Z) ⊥)
          (m₂ : extEl Z (Γ.map p₂ (γ.atI (𝟙 X) ⊥)) a₂'' ⟶
            (piCompPath hI cA (γ.restrict h) g a₁).elem (𝟙 Z) ⊥) (hm' : m₁.hom = m₂.hom),
          Bty.map m₁ (f₀'.app p₁ a₁'') = Bty.map m₂ (f₀'.app p₂ a₂'') := by
        rintro p₁ _ rfl a₁'' _ rfl m₁ m₂ hm'
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm'
        rw [this]
      refine he (h ≫ g) ((γ.homBotRestrict h).hom ≫ g) rfl _ _ ?_ _ _ (by
        change 𝟙 Z ≫ (eqToHom heqB).hom = 𝟙 Z ≫ 𝟙 Z
        rw [el_eqToHom_hom heqB]
        simp)
      have hstep : ∀ (γ₁ γ₂ : CtxPath I Γ Z) (hγ : γ₁ = γ₂)
          (b₁ : A.obj (γ₁.elem (𝟙 Z) ⊤)) (b₂ : A.obj (γ₂.elem (𝟙 Z) ⊤)) (hb : HEq b₁ b₂)
          (m₁ : γ₁.elem (𝟙 Z) ⊥ ⟶ elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ g))
          (m₂ : γ₂.elem (𝟙 Z) ⊥ ⟶ elemRestrict (γ.elem (𝟙 X) ⊥) (h ≫ g))
          (hm : m₁.hom = m₂.hom),
          A.map m₁ (backFill hI cA γ₁ b₁ (𝟙 Z) ⊥) = A.map m₂ (backFill hI cA γ₂ b₂ (𝟙 Z) ⊥) := by
        rintro γ₁ _ rfl b₁ _ rfl m₁ m₂ hm
        have : m₁ = m₂ := Functor.Elements.Hom.ext hm
        rw [this]
      apply heq_of_eq
      rw [← map_comp_apply A]
      exact hstep _ _ hγeq _ _ hbf_arg _ _ (by
        rw [Functor.Elements.comp_hom, el_eqToHom_hom, el_eqToHom_hom]
        simp [homRestrictShiftInv_hom])

end PathAndPiComp

end Papers.arxiv_1606_05223
