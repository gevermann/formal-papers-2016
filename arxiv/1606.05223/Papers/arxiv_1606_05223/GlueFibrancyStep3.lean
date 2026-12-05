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

public import Papers.arxiv_1606_05223.GlueFibrancySteps

/-!
# Fibrancy of Glueing Types in `widehat(Cube × D)` — Step 3 (Equivalence Lifting)

This module implements Step 3 of the Kan composition proof for glueing types `Glue [φ ↦ (T, w)] A`
in `widehat(Cube × D)` (Section 3.2, lines 917–918 of Birkedal et al., `arXiv:1606.05223`; Cohen
et al. 2016, §6.2): lifting the Step 2 base element along the cubical equivalence `w : T ⟶ A|_{[φ]}`
over `φ₁ = φ(γ(1))` together with naturality and restriction laws.

## Main definitions

- `glueStep3Part`: partial element in `T` over `ψ ⊔ δ` restricted to `φ₁`.
- `glueStep3Path`: partial fiber path witnessing compatibility with Step 2.
- `glueStep3Preimage`: lifted preimage in `T` over `φ₁`.
- `glueStep3FiberPath`: connecting fiber path in `A` over `φ₁`.

## Main results

- `glueStep3Preimage_natural`: naturality of `glueStep3Preimage`.
- `glueStep3FiberPath_natural`: naturality of `glueStep3FiberPath`.
- `glueStep3_restrict_both`: compatibility of Step 3 preimage and fiber path with path restriction.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w w₁

/-- Local De Morgan algebra instance on the internal interval `I` for Step 3 of glueing. -/
local instance instDeMorganAlgebraGlueStep3 {B : Type u} [Category.{v} B]
    (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) : DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

section GlueStep3

variable {D : Type u} [Category.{v} D]
variable {Γ : PshCtx.{u, v, w} (Cube × D)}
variable (φ : PshTm Γ (faceTy (productInterval D) Γ))
variable (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
variable (A : PshTy.{u, v, w, max u v w₁} Γ)
variable (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)

/-- View an element of `A.obj e` as an element of `(substTy (projCtx Γ [φ]) A).obj` on `[φ]`. -/
abbrev toSubstA {e : Γ.Elements}
    (h : (productInterval D).faceSieve (φ.eval e) = ⊤) (a : A.obj e) :
    (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).obj (faceTrueEl φ e h) :=
  a

/-- Partial element in `T` over `ψ ⊔ δ` restricted to `φ₁`. -/
@[expose]
noncomputable def glueStep3Part
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop) :
    PartialPoint (productInterval D) T
      (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁))
      ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ))) where
  val {Z} g hg := by
    classical
    let eT := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
    by_cases hψ : ((productInterval D).faceSieve ψ).arrows (f ≫ g).unop
    · have htop : (productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤)) = ⊤ := by
        have h1 := faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g)
          (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁ g.unop)
        have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g) = γ.elem (f ≫ g) ⊤ :=
          el_ext_rfl (by
            rw [γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp, (productInterval D).map_top])
        rw [← hm]; exact h1
      have hmem : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤))).arrows
          (𝟙 Z.unop) := by rw [htop]; trivial
      exact T.map (faceTrueHom φ (elHom (𝟙 Z) (by
          change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (f ≫ g) ⊤)) =
            Γ.map g (Γ.map f (γ.atI (𝟙 X) ⊤))
          rw [map_id_apply, map_id_apply, ← map_comp_apply Γ, γ.natural (𝟙 X) (f ≫ g) ⊤,
            Category.id_comp, (productInterval D).map_top]))
          (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) ⊤) (𝟙 Z) hmem)
          (faceProj_isTop φ (elemRestrict eT g)))
        ((u.atI (f ≫ g) ⊤ hψ).part.val (𝟙 Z) hmem)
    · have hδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows (f ≫ g).unop :=
        hg.resolve_left hψ
      exact T.map (faceTrueHom φ (elHom (𝟙 Z) (by
          change Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map g (Γ.map f (γ.atI (𝟙 X) ⊤))
          rw [map_id_apply, Category.comp_id, ← map_comp_apply Γ, γ.natural (𝟙 X) (f ≫ g) ⊤,
            Category.id_comp, (productInterval D).map_top]))
          (forallAlongPath_mem_eval_top φ γ ((f ≫ g) ≫ 𝟙 Z)
            (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hδ (𝟙 Z).unop)
            ⊤)
          (faceProj_isTop φ (elemRestrict eT g)))
        (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hδ)
  natural {Z W} g k hg := by
    classical
    let eT := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
    by_cases hψ : ((productInterval D).faceSieve ψ).arrows (f ≫ g).unop
    · have hψ' : ((productInterval D).faceSieve ψ).arrows (f ≫ (g ≫ k)).unop := by
        rw [← Category.assoc]
        exact ((productInterval D).faceSieve ψ).downward_closed hψ k.unop
      simp only [hψ, hψ', ↓reduceDIte]
      have hun := u.natural (f ≫ g) k ⊤ hψ
      have hcast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
          (r₁ r₂ : (productInterval D).carrier.obj W) (hr : r₁ = r₂)
          (h₁ : ((productInterval D).faceSieve ψ).arrows q₁.unop)
          (h₂ : ((productInterval D).faceSieve ψ).arrows q₂.unop)
          (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ r₁)) = ⊤)
          (ht₂ : (productInterval D).faceSieve (φ.eval (γ.elem q₂ r₂)) = ⊤)
          (m₁ : faceTrueEl φ (elemRestrict (γ.elem q₁ r₁) (𝟙 W))
            (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₁]; trivial)) ⟶
            elemRestrict eT (g ≫ k))
          (m₂ : faceTrueEl φ (elemRestrict (γ.elem q₂ r₂) (𝟙 W))
            (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₂]; trivial)) ⟶
            elemRestrict eT (g ≫ k)) (hm : m₁.hom = m₂.hom),
          T.map m₁ ((u.atI q₁ r₁ h₁).part.val (𝟙 W) (by rw [ht₁]; trivial)) =
            T.map m₂ ((u.atI q₂ r₂ h₂).part.val (𝟙 W) (by rw [ht₂]; trivial)) := by
        rintro q₁ _ rfl r₁ _ rfl _ _ _ _ m₁ m₂ hm
        exact map_eq_of_hom_eq T hm _
      have htop1 : (productInterval D).faceSieve
          (φ.eval (γ.elem ((f ≫ g) ≫ k) ((productInterval D).carrier.map k ⊤))) = ⊤ := by
        have hE : γ.elem ((f ≫ g) ≫ k) ((productInterval D).carrier.map k ⊤) =
            elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ (g ≫ k)) :=
          el_ext_rfl (by
            rw [Category.assoc, (productInterval D).map_top, γ.natural (𝟙 X) (f ≫ (g ≫ k)) ⊤,
              Category.id_comp, (productInterval D).map_top])
        rw [hE]
        exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ (g ≫ k))
          (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁
            (g ≫ k).unop)
      have htop2 : (productInterval D).faceSieve (φ.eval (γ.elem (f ≫ (g ≫ k)) ⊤)) = ⊤ := by
        have h1 := faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ (g ≫ k))
          (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁
            (g ≫ k).unop)
        have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ (g ≫ k)) = γ.elem (f ≫ (g ≫ k)) ⊤ :=
          el_ext_rfl (by
            rw [γ.natural (𝟙 X) (f ≫ (g ≫ k)) ⊤, Category.id_comp, (productInterval D).map_top])
        rw [← hm]; exact h1
      let hm1 : faceTrueEl φ (elemRestrict (γ.elem ((f ≫ g) ≫ k)
            ((productInterval D).carrier.map k ⊤)) (𝟙 W))
          (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [htop1]; trivial)) ⟶
          elemRestrict eT (g ≫ k) :=
        faceTrueHom φ (elHom (𝟙 W) (by
          change Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI ((f ≫ g) ≫ k)
              ((productInterval D).carrier.map k ⊤))) =
            Γ.map (g ≫ k) (Γ.map f (γ.atI (𝟙 X) ⊤))
          rw [map_id_apply, map_id_apply, Category.assoc, (productInterval D).map_top,
            ← map_comp_apply Γ, γ.natural (𝟙 X) (f ≫ (g ≫ k)) ⊤, Category.id_comp,
            (productInterval D).map_top])) _ (faceProj_isTop φ (elemRestrict eT (g ≫ k)))
      refine (?_ : _ = _).trans (hcast ((f ≫ g) ≫ k) (f ≫ (g ≫ k)) (Category.assoc f g k)
        ((productInterval D).carrier.map k ⊤) ⊤ ((productInterval D).map_top k)
        (((productInterval D).faceSieve ψ).downward_closed hψ k.unop) hψ' htop1 htop2 hm1 _
        (by change 𝟙 W = 𝟙 W; rfl))
      rw [← hun]
      have htopZ : (productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤)) = ⊤ := by
        have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g) = γ.elem (f ≫ g) ⊤ :=
          el_ext_rfl (by
            rw [γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp, (productInterval D).map_top])
        rw [← hm]
        exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g)
          (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁ g.unop)
      have hmemZ : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤))).arrows
          (𝟙 Z.unop) := by rw [htopZ]; trivial
      have hnatp := (u.atI (f ≫ g) ⊤ hψ).part.natural (𝟙 Z) k hmemZ
      have hpcast : ∀ (l₁ l₂ : Z ⟶ W) (hl : l₁ = l₂)
          (h₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤))).arrows l₁.unop)
          (h₂ : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤))).arrows l₂.unop)
          (m₁ : faceTrueEl φ (elemRestrict (γ.elem (f ≫ g) ⊤) l₁)
            (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) ⊤) l₁ h₁) ⟶ elemRestrict eT (g ≫ k))
          (m₂ : faceTrueEl φ (elemRestrict (γ.elem (f ≫ g) ⊤) l₂)
            (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) ⊤) l₂ h₂) ⟶ elemRestrict eT (g ≫ k))
          (hm : m₁.hom = m₂.hom),
          T.map m₁ ((u.atI (f ≫ g) ⊤ hψ).part.val l₁ h₁) =
            T.map m₂ ((u.atI (f ≫ g) ⊤ hψ).part.val l₂ h₂) := by
        rintro l₁ _ rfl _ _ m₁ m₂ hm
        exact map_eq_of_hom_eq T hm _
      have hmid := hpcast (𝟙 Z ≫ k) (k ≫ 𝟙 W) (by simp)
        (by rw [htopZ]; trivial) (by rw [htopZ]; trivial)
        (faceTrueHom φ (elHom (𝟙 W) (by
          change Γ.map (𝟙 W) (Γ.map (𝟙 Z ≫ k) (γ.atI (f ≫ g) ⊤)) =
            Γ.map (g ≫ k) (Γ.map f (γ.atI (𝟙 X) ⊤))
          rw [map_id_apply, Category.id_comp, ← map_comp_apply Γ, γ.natural (f ≫ g) k ⊤,
            Category.assoc, (productInterval D).map_top, γ.natural (𝟙 X) (f ≫ (g ≫ k)) ⊤,
            Category.id_comp, (productInterval D).map_top])) _
          (faceProj_isTop φ (elemRestrict eT (g ≫ k))))
        (faceTrueHom φ (homRestrictShift (γ.homComp (f ≫ g) k ⊤) (𝟙 W)) _
            (faceSieve_restrict_eq_top φ
              (γ.elem ((f ≫ g) ≫ k) ((productInterval D).carrier.map k ⊤))
              (𝟙 W) (by rw [htop1]; trivial)) ≫
          faceTrueHom φ (elHom (𝟙 W) (by
            change Γ.map (𝟙 W) (Γ.map (𝟙 W) (γ.atI ((f ≫ g) ≫ k)
                ((productInterval D).carrier.map k ⊤))) =
              Γ.map (g ≫ k) (Γ.map f (γ.atI (𝟙 X) ⊤))
            rw [map_id_apply, map_id_apply, Category.assoc, (productInterval D).map_top,
              ← map_comp_apply Γ, γ.natural (𝟙 X) (f ≫ (g ≫ k)) ⊤, Category.id_comp,
              (productInterval D).map_top]))
            (faceSieve_restrict_eq_top φ
              (γ.elem ((f ≫ g) ≫ k) ((productInterval D).carrier.map k ⊤))
              (𝟙 W) (by rw [htop1]; trivial))
            (faceProj_isTop φ (elemRestrict eT (g ≫ k))))
        (by change 𝟙 W = 𝟙 W ≫ 𝟙 W; simp)
      rw [← hnatp] at hmid
      refine (map_comp_apply T _ _ _).symm.trans ?_
      refine (?_ : _ = _).trans (hmid.trans (map_comp_apply T _ _ _))
      refine (?_ : _ = _).trans (map_comp_apply T _ _ _)
      exact map_eq_of_hom_eq T (by change 𝟙 Z ≫ k = k ≫ 𝟙 W; simp) _
    · have hδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows (f ≫ g).unop :=
        hg.resolve_left hψ
      have hδ' : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows (f ≫ (g ≫ k)).unop :=
        by rw [← Category.assoc]
           exact ((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hδ k.unop
      simp only [hψ, ↓reduceDIte]
      have hnatc := glueStep1Comp_natural φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) k hδ
      have hccast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
          (h₁ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows q₁.unop)
          (h₂ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows q₂.unop)
          (m₁ : (glueStep1Path φ γ q₁ h₁).elem (𝟙 W) ⊤ ⟶ elemRestrict eT (g ≫ k))
          (m₂ : (glueStep1Path φ γ q₂ h₂).elem (𝟙 W) ⊤ ⟶ elemRestrict eT (g ≫ k))
          (hm : m₁.hom = m₂.hom),
          T.map m₁ (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ q₁ h₁) =
            T.map m₂ (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ q₂ h₂) := by
        rintro q₁ _ rfl _ _ m₁ m₂ hm
        exact map_eq_of_hom_eq T hm _
      have hstep : T.map (homRestrictComp eT g k)
            (T.map (faceTrueHom φ (elHom (𝟙 Z) (by
                change Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map g (Γ.map f (γ.atI (𝟙 X) ⊤))
                rw [map_id_apply, Category.comp_id, ← map_comp_apply Γ,
                  γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp, (productInterval D).map_top]))
              (forallAlongPath_mem_eval_top φ γ ((f ≫ g) ≫ 𝟙 Z)
                (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hδ
                  (𝟙 Z).unop) ⊤)
              (faceProj_isTop φ (elemRestrict eT g)))
              (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hδ)) =
          T.map (faceTrueHom φ (elHom (𝟙 W) (by
                change Γ.map (𝟙 W) (γ.atI ((f ≫ (g ≫ k)) ≫ 𝟙 W) ⊤) =
                  Γ.map (g ≫ k) (Γ.map f (γ.atI (𝟙 X) ⊤))
                rw [map_id_apply, Category.comp_id, ← map_comp_apply Γ,
                  γ.natural (𝟙 X) (f ≫ (g ≫ k)) ⊤, Category.id_comp, (productInterval D).map_top]))
              (forallAlongPath_mem_eval_top φ γ ((f ≫ (g ≫ k)) ≫ 𝟙 W)
                (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hδ'
                  (𝟙 W).unop) ⊤)
              (faceProj_isTop φ (elemRestrict eT (g ≫ k))))
            (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ (f ≫ (g ≫ k)) hδ') := by
        have hδk : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows
            ((f ≫ g) ≫ k).unop :=
          ((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hδ k.unop
        let m1 : (glueStep1Path φ γ ((f ≫ g) ≫ k) hδk).elem (𝟙 W) ⊤ ⟶ elemRestrict eT (g ≫ k) :=
          faceTrueHom φ (elHom (𝟙 W) (by
            change Γ.map (𝟙 W) (γ.atI (((f ≫ g) ≫ k) ≫ 𝟙 W) ⊤) =
              Γ.map (g ≫ k) (Γ.map f (γ.atI (𝟙 X) ⊤))
            rw [map_id_apply, Category.comp_id, Category.assoc, ← map_comp_apply Γ,
              γ.natural (𝟙 X) (f ≫ (g ≫ k)) ⊤, Category.id_comp, (productInterval D).map_top]))
            (forallAlongPath_mem_eval_top φ γ (((f ≫ g) ≫ k) ≫ 𝟙 W)
              (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hδk
                (𝟙 W).unop) ⊤)
            (faceProj_isTop φ (elemRestrict eT (g ≫ k)))
        refine (?_ : _ = _).trans (hccast ((f ≫ g) ≫ k) (f ≫ (g ≫ k)) (Category.assoc f g k)
          hδk hδ' m1 _ (by change 𝟙 W = 𝟙 W; rfl))
        rw [← hnatc]
        refine ((map_comp_apply T _ _ _).symm.trans ?_).trans (map_comp_apply T _ _ _)
        exact map_eq_of_hom_eq T (by change 𝟙 Z ≫ k = k ≫ 𝟙 W; simp) _
      by_cases hψ' : ((productInterval D).faceSieve ψ).arrows (f ≫ (g ≫ k)).unop
      · simp only [hψ', ↓reduceDIte]
        refine hstep.trans ?_
        have hψ1 : ((productInterval D).faceSieve
            ((productInterval D).facePresheaf.map (f ≫ (g ≫ k)) ψ)).arrows (𝟙 W).unop := by
          change ((productInterval D).faceSieve ψ).arrows ((f ≫ (g ≫ k)) ≫ 𝟙 W).unop
          rw [Category.comp_id]; exact hψ'
        have hcf := cT.comp_face (glueStep1Path φ γ (f ≫ (g ≫ k)) hδ')
          ((productInterval D).facePresheaf.map (f ≫ (g ≫ k)) ψ)
          (glueStep1Line φ T A w γ ψ u (f ≫ (g ≫ k)) hδ')
          (glueStep1Base φ T A w γ g₀ (f ≫ (g ≫ k)) hδ')
          (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ (f ≫ (g ≫ k)) hδ') (𝟙 W) hψ1
        have hidm : (glueStep1Path φ γ (f ≫ (g ≫ k)) hδ').homTop (𝟙 W) = 𝟙 _ :=
          Functor.Elements.Hom.ext rfl
        rw [hidm, map_id_apply] at hcf
        rw [glueStep1Comp_eq, hcf, glueStep1Line_atI]
        have hcast2 : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
            (h₁ : ((productInterval D).faceSieve ψ).arrows q₁.unop)
            (h₂ : ((productInterval D).faceSieve ψ).arrows q₂.unop)
            (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ ⊤)) = ⊤)
            (ht₂ : (productInterval D).faceSieve (φ.eval (γ.elem q₂ ⊤)) = ⊤)
            (m₁ : faceTrueEl φ (elemRestrict (γ.elem q₁ ⊤) (𝟙 W))
              (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₁]; trivial)) ⟶
              elemRestrict eT (g ≫ k))
            (m₂ : faceTrueEl φ (elemRestrict (γ.elem q₂ ⊤) (𝟙 W))
              (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₂]; trivial)) ⟶
              elemRestrict eT (g ≫ k)) (hm : m₁.hom = m₂.hom),
            T.map m₁ ((u.atI q₁ ⊤ h₁).part.val (𝟙 W) (by rw [ht₁]; trivial)) =
              T.map m₂ ((u.atI q₂ ⊤ h₂).part.val (𝟙 W) (by rw [ht₂]; trivial)) := by
          rintro q₁ _ rfl _ _ _ _ m₁ m₂ hm
          exact map_eq_of_hom_eq T hm _
        have htop_fgk : (productInterval D).faceSieve (φ.eval (γ.elem (f ≫ (g ≫ k)) ⊤)) = ⊤ := by
          have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ (g ≫ k)) = γ.elem (f ≫ (g ≫ k)) ⊤ :=
            el_ext_rfl (by
              rw [γ.natural (𝟙 X) (f ≫ (g ≫ k)) ⊤, Category.id_comp, (productInterval D).map_top])
          rw [← hm]
          exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ (g ≫ k))
            (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁
              (g ≫ k).unop)
        have htop_fgk1 : (productInterval D).faceSieve
            (φ.eval (γ.elem ((f ≫ (g ≫ k)) ≫ 𝟙 W) ⊤)) = ⊤ := by
          rw [Category.comp_id]; exact htop_fgk
        refine (map_comp_apply T _ _ _).symm.trans ?_
        exact hcast2 ((f ≫ (g ≫ k)) ≫ 𝟙 W) (f ≫ (g ≫ k)) (Category.comp_id _) hψ1 hψ'
          htop_fgk1 htop_fgk _ _ (by change 𝟙 W ≫ 𝟙 W = 𝟙 W; simp)
      · simp only [hψ', ↓reduceDIte]
        exact hstep

private theorem glueStep3Part_compat
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop)
    {Z : (Cube × D)ᵒᵖ} (g : Y ⟶ Z)
    (hg : ((productInterval D).faceSieve
      ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))).arrows g.unop) :
    w.app _ ((glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁).val g hg) =
      (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map
        (homRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)) g)
        (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))) := by
  classical
  let eT := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
    (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
  have hface := cA.comp_face γ (faceSup D ψ (forallAlongPath φ γ))
    (glueStep2Line φ T A w cT γ ψ u g₀ ha₀) g₀.base
    (glueStep2Base_face φ T A w cT γ ψ u g₀ ha₀) (f ≫ g) hg
  have hmap_a :
      (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map (homRestrict eT g)
        (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))) =
      A.map (elHom (𝟙 Z) (by
        change Γ.map (𝟙 Z) (γ.atI (f ≫ g) ⊤) = Γ.map g (Γ.map f (γ.atI (𝟙 X) ⊤))
        rw [map_id_apply, ← map_comp_apply Γ, γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp,
          (productInterval D).map_top]))
        ((glueStep2Line φ T A w cT γ ψ u g₀ ha₀).atI (f ≫ g) ⊤ hg) := by
    rw [glueStep2Comp_eq, ← hface]
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change f ≫ g = (f ≫ g) ≫ 𝟙 Z; simp) _
  rw [hmap_a]
  dsimp only [glueStep3Part]
  by_cases hψ : ((productInterval D).faceSieve ψ).arrows (f ≫ g).unop
  · simp only [hψ, ↓reduceDIte]
    rw [glueStep2Line_at_psi φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) ⊤ hψ]
    have htop : (productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤)) = ⊤ := by
      have h1 := faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g)
        (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁ g.unop)
      have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g) = γ.elem (f ≫ g) ⊤ :=
        el_ext_rfl (by
          rw [γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp, (productInterval D).map_top])
      rw [← hm]; exact h1
    have hmem : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤))).arrows
        (𝟙 Z.unop) := by rw [htop]; trivial
    refine (NatTrans.naturality_apply w _ _).trans ?_
    rw [(u.atI (f ≫ g) ⊤ hψ).compat (𝟙 Z) hmem]
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact map_eq_of_hom_eq A (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp) _
  · have hδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows (f ≫ g).unop :=
      hg.resolve_left hψ
    simp only [hψ, ↓reduceDIte]
    change _ = A.map _ ((glueStep2Line φ T A w cT γ ψ u g₀ ha₀).atI (f ≫ g) ⊤ (Or.inr hδ))
    rw [glueStep2Line_at_delta φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) ⊤ hδ, glueStep2Val_eq,
      glueStep1Fill_top]
    refine (NatTrans.naturality_apply w _ _).trans ?_
    refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp) _

/-- Partial fiber path over `ψ ⊔ δ` matching `glueStep3Part` with Step 2. -/
@[expose]
noncomputable def glueStep3Path
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop) :
    PartialFiberPath (productInterval D) w
      (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁))
      (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
        (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
      ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))
      (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁) where
  path {Z} g hg :=
    { atI := fun k _ ↦
        (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map
          (homRestrict (elemRestrict _ g) k)
          ((substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map (homRestrict _ g)
            (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
              (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))))
      natural := fun k l _ ↦ by
        refine (map_comp_apply A _ _ _).symm.trans ?_
        exact map_eq_of_hom_eq A (by simp [homRestrict_hom, homRestrictComp_hom]) _
      at_zero := fun k ↦ by
        rw [glueStep3Part_compat φ T A w cT cA γ ψ u g₀ ha₀ f hf₁ g hg]
      at_one := fun _ ↦ rfl }
  natural {Z W} g k hg {U} l _ := by
    refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans ?_)).trans
      (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change g ≫ (k ≫ l) ≫ 𝟙 U = (g ≫ k) ≫ l; simp [Category.assoc]) _

/-- Evaluation of `glueStep3Part` on the `ψ` branch. -/
theorem glueStep3Part_val_psi
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop)
    (g : Y ⟶ Z)
    (hg : ((productInterval D).faceSieve
      ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))).arrows g.unop)
    (hψ : ((productInterval D).faceSieve ψ).arrows (f ≫ g).unop)
    (hmem : ((productInterval D).faceSieve (φ.eval (γ.elem (f ≫ g) ⊤))).arrows (𝟙 Z.unop)) :
    (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁).val g hg =
      T.map (faceTrueHom φ (elHom (𝟙 Z) (by
          change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (f ≫ g) ⊤)) =
            Γ.map g (Γ.map f (γ.atI (𝟙 X) ⊤))
          rw [map_id_apply, map_id_apply, ← map_comp_apply Γ, γ.natural (𝟙 X) (f ≫ g) ⊤,
            Category.id_comp, (productInterval D).map_top]))
          (faceSieve_restrict_eq_top φ (γ.elem (f ≫ g) ⊤) (𝟙 Z) hmem)
          (faceProj_isTop φ (elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)) g)))
        ((u.atI (f ≫ g) ⊤ hψ).part.val (𝟙 Z) hmem) := by
  classical
  dsimp only [glueStep3Part]
  simp only [hψ, ↓reduceDIte]
  rfl

/-- Evaluation of `glueStep3Part` on the `δ` branch (`f ≫ g ∉ ψ`). -/
theorem glueStep3Part_val_delta
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop)
    (g : Y ⟶ Z)
    (hg : ((productInterval D).faceSieve
      ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))).arrows g.unop)
    (hψ : ¬((productInterval D).faceSieve ψ).arrows (f ≫ g).unop) :
    (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁).val g hg =
      T.map (faceTrueHom φ (elHom (𝟙 Z) (by
          change Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤) = Γ.map g (Γ.map f (γ.atI (𝟙 X) ⊤))
          rw [map_id_apply, Category.comp_id, ← map_comp_apply Γ, γ.natural (𝟙 X) (f ≫ g) ⊤,
            Category.id_comp, (productInterval D).map_top]))
          (forallAlongPath_mem_eval_top φ γ ((f ≫ g) ≫ 𝟙 Z)
            (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed
              (hg.resolve_left hψ) (𝟙 Z).unop)
            ⊤)
          (faceProj_isTop φ (elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)) g)))
        (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) (hg.resolve_left hψ)) := by
  classical
  dsimp only [glueStep3Part]
  simp only [hψ, ↓reduceDIte]
  rfl

/-- Evaluation of `glueStep3Path`. -/
theorem glueStep3Path_atI
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    {X Y Z W : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {U : (Cube × D)ᵒᵖ} (f' : X ⟶ U)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop)
    (g : Y ⟶ Z)
    (hg : ((productInterval D).faceSieve
      ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))).arrows g.unop)
    (k : Z ⟶ W) (r : (productInterval D).carrier.obj W) :
    ((glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁).path g hg).atI k r =
      let e := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
      (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map
        (homRestrict (elemRestrict e g) k)
        ((substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map (homRestrict e g)
          (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
            (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))) :=
  rfl

/-- Lifted preimage in `T` over `φ₁`. -/
@[expose]
noncomputable def glueStep3Preimage
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop) :
    T.obj (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)) :=
  hw.preimage
    (e := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁))
    (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
      (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
    ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))
    (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁)
    (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁)

/-- Fiber path connecting `w(glueStep3Preimage)` to Step 2 over `φ₁`. -/
@[expose]
noncomputable def glueStep3FiberPath
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X Y : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop) :
    FiberPath (productInterval D) (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)
      (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁))
      (w.app _ (glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁))
      (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
        (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))) :=
  hw.path
    (e := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁))
    (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
      (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
    ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))
    (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁)
    (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁)

/-- Evaluation of `glueStep3FiberPath` in terms of `hw.path`. -/
theorem glueStep3FiberPath_atI
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop)
    (k : Y ⟶ Z) (r : (productInterval D).carrier.obj Z) :
    (glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI k r =
      (hw.path
        (e := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁))
        (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
        ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))
        (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁)
        (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁)).atI k r :=
  rfl

private theorem glueStep3_eq_restrict
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop) :
    let hfg₁ := ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁ g.unop
    let mfg := faceTrueHom φ (homRestrictComp (γ.elem (𝟙 X) ⊤) f g)
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
    HEq ((glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁).restrict mfg)
      (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hfg₁) := by
  intro hfg₁ mfg
  let efg := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
    (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
  have hχeq : (productInterval D).facePresheaf.map g
        ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ))) =
      (productInterval D).facePresheaf.map (f ≫ g) (faceSup D ψ (forallAlongPath φ γ)) :=
    (map_comp_apply (productInterval D).facePresheaf f g _).symm
  have hstep : ∀ (χ₁ χ₂ : (productInterval D).facePresheaf.obj Z) (hχ : χ₁ = χ₂)
      (p₁ : PartialPoint (productInterval D) T efg χ₁)
      (p₂ : PartialPoint (productInterval D) T efg χ₂),
      (∀ {W} (k : Z ⟶ W) (h₁ : ((productInterval D).faceSieve χ₁).arrows k.unop)
        (h₂ : ((productInterval D).faceSieve χ₂).arrows k.unop),
        p₁.val k h₁ = p₂.val k h₂) → HEq p₁ p₂ := by
    rintro χ₁ _ rfl p₁ p₂ hv
    exact heq_of_eq (PartialPoint.ext (funext fun W ↦ funext fun k ↦ funext fun hk ↦ hv k hk hk))
  refine hstep _ _ hχeq _ _ fun {W} k h₁ h₂ ↦ ?_
  classical
  refine (PartialPoint.restrict_val mfg (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁) k h₁).trans ?_
  dsimp only [glueStep3Part]
  by_cases hψ : ((productInterval D).faceSieve ψ).arrows (f ≫ (mfg.hom ≫ k)).unop
  · have hψ' : ((productInterval D).faceSieve ψ).arrows ((f ≫ g) ≫ k).unop := by
      change ((productInterval D).faceSieve ψ).arrows (f ≫ (g ≫ k)).unop at hψ
      rw [Category.assoc]; exact hψ
    simp only [hψ, hψ', ↓reduceDIte]
    have hcast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
        (ha : ((productInterval D).faceSieve ψ).arrows q₁.unop)
        (hb : ((productInterval D).faceSieve ψ).arrows q₂.unop)
        (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ ⊤)) = ⊤)
        (ht₂ : (productInterval D).faceSieve (φ.eval (γ.elem q₂ ⊤)) = ⊤)
        (m₁ : faceTrueEl φ (elemRestrict (γ.elem q₁ ⊤) (𝟙 W))
          (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₁]; trivial)) ⟶ elemRestrict efg k)
        (m₂ : faceTrueEl φ (elemRestrict (γ.elem q₂ ⊤) (𝟙 W))
          (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₂]; trivial)) ⟶ elemRestrict efg k)
        (hm : m₁.hom = m₂.hom),
        T.map m₁ ((u.atI q₁ ⊤ ha).part.val (𝟙 W) (by rw [ht₁]; trivial)) =
          T.map m₂ ((u.atI q₂ ⊤ hb).part.val (𝟙 W) (by rw [ht₂]; trivial)) := by
      rintro q₁ _ rfl _ _ _ _ m₁ m₂ hm
      exact map_eq_of_hom_eq T hm _
    have ht1 : (productInterval D).faceSieve (φ.eval (γ.elem (f ≫ (mfg.hom ≫ k)) ⊤)) = ⊤ := by
      have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ (mfg.hom ≫ k)) = γ.elem (f ≫ (mfg.hom ≫ k)) ⊤ :=
        el_ext_rfl (by
          rw [γ.natural (𝟙 X) (f ≫ (mfg.hom ≫ k)) ⊤, Category.id_comp, (productInterval D).map_top])
      rw [← hm]
      exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ (mfg.hom ≫ k))
        (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁
          (mfg.hom ≫ k).unop)
    have ht2 : (productInterval D).faceSieve (φ.eval (γ.elem ((f ≫ g) ≫ k) ⊤)) = ⊤ := by
      have hm : elemRestrict (γ.elem (𝟙 X) ⊤) ((f ≫ g) ≫ k) = γ.elem ((f ≫ g) ≫ k) ⊤ :=
        el_ext_rfl (by
          rw [γ.natural (𝟙 X) ((f ≫ g) ≫ k) ⊤, Category.id_comp, (productInterval D).map_top])
      rw [← hm]
      exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) ((f ≫ g) ≫ k)
        (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hfg₁ k.unop)
    refine (map_comp_apply T _ _ _).symm.trans ?_
    exact hcast (f ≫ (mfg.hom ≫ k)) ((f ≫ g) ≫ k) (by change f ≫ (g ≫ k) = _; rw [Category.assoc])
      hψ hψ' ht1 ht2 _ _ (by change 𝟙 W ≫ 𝟙 W = 𝟙 W; simp)
  · have hψ' : ¬((productInterval D).faceSieve ψ).arrows ((f ≫ g) ≫ k).unop := by
      intro hc; apply hψ
      change ((productInterval D).faceSieve ψ).arrows (f ≫ (g ≫ k)).unop
      rw [← Category.assoc]; exact hc
    simp only [hψ, hψ', ↓reduceDIte]
    have hcast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
        (ha : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows q₁.unop)
        (hb : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows q₂.unop)
        (m₁ : (glueStep1Path φ γ q₁ ha).elem (𝟙 W) ⊤ ⟶ elemRestrict efg k)
        (m₂ : (glueStep1Path φ γ q₂ hb).elem (𝟙 W) ⊤ ⟶ elemRestrict efg k)
        (hm : m₁.hom = m₂.hom),
        T.map m₁ (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ q₁ ha) =
          T.map m₂ (glueStep1Comp φ T A w cT γ ψ u g₀ ha₀ q₂ hb) := by
      rintro q₁ _ rfl _ _ m₁ m₂ hm
      exact map_eq_of_hom_eq T hm _
    refine (map_comp_apply T _ _ _).symm.trans ?_
    exact hcast (f ≫ (mfg.hom ≫ k)) ((f ≫ g) ≫ k) (by change f ≫ (g ≫ k) = _; rw [Category.assoc])
      _ _ _ _ (by change 𝟙 W ≫ 𝟙 W = 𝟙 W; simp)

/-- Naturality of `glueStep3Preimage`. -/
theorem glueStep3Preimage_natural
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop) :
    let hfg₁ := ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁ g.unop
    T.map (faceTrueHom φ (homRestrictComp (γ.elem (𝟙 X) ⊤) f g)
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁))
      (glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁) =
      glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ (f ≫ g) hfg₁ := by
  intro hfg₁
  let efg := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
    (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
  let mfg := faceTrueHom φ (homRestrictComp (γ.elem (𝟙 X) ⊤) f g)
    (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
    (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
  refine (hw.preimage_natural mfg _ _ _ _).trans ?_
  have ha_eq : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map mfg
        (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))) =
      toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
        (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))
          := by
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact map_eq_of_hom_eq A (by change f ≫ g = f ≫ g; rfl) _
  have hχeq : (productInterval D).facePresheaf.map g
        ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ))) =
      (productInterval D).facePresheaf.map (f ≫ g) (faceSup D ψ (forallAlongPath φ γ)) :=
    (map_comp_apply (productInterval D).facePresheaf f g _).symm
  have hpart := glueStep3_eq_restrict φ T A w cT γ ψ u g₀ ha₀ f g hf₁
  have hcongr : ∀ (a₁ a₂ : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).obj efg)
      (ha : a₁ = a₂) (χ₁ χ₂ : (productInterval D).facePresheaf.obj Z) (hχ : χ₁ = χ₂)
      (t₁ : PartialPoint (productInterval D) T efg χ₁)
      (t₂ : PartialPoint (productInterval D) T efg χ₂) (ht : HEq t₁ t₂)
      (p₁ : PartialFiberPath (productInterval D) w efg a₁ χ₁ t₁)
      (p₂ : PartialFiberPath (productInterval D) w efg a₂ χ₂ t₂)
      (hp : ∀ {W} (k : Z ⟶ W) (hk₁ : ((productInterval D).faceSieve χ₁).arrows k.unop)
        (hk₂ : ((productInterval D).faceSieve χ₂).arrows k.unop)
        {U} (l : W ⟶ U) (r : (productInterval D).carrier.obj U),
        (p₁.path k hk₁).atI l r = (p₂.path k hk₂).atI l r),
      hw.preimage (e := efg) a₁ χ₁ t₁ p₁ = hw.preimage (e := efg) a₂ χ₂ t₂ p₂ := by
    rintro a₁ _ rfl χ₁ _ rfl t₁ _ rfl p₁ p₂ hp
    have hpeq : p₁ = p₂ := PartialFiberPath.ext (funext fun W ↦ funext fun k ↦ funext fun hk ↦
      FiberPath.ext (funext fun U ↦ funext fun l ↦ funext fun r ↦ hp k hk hk l r))
    rw [hpeq]
  refine hcongr _ _ ha_eq _ _ hχeq _ _ hpart
    ((glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁).restrict mfg)
    (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ (f ≫ g) hfg₁) fun {W} k hk₁ hk₂ {U} l r ↦ ?_
  refine (PartialFiberPath.restrict_path_atI mfg
    (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁) k hk₁ l r).trans ?_
  dsimp only [glueStep3Path]
  refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
    ((map_comp_apply A _ _ _).symm.trans ?_))).trans
    ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
  exact map_eq_of_hom_eq A (by
    change f ≫ (g ≫ k) ≫ l ≫ 𝟙 U = ((f ≫ g) ≫ k) ≫ l
    simp [Category.assoc]) _

/-- Naturality of `glueStep3FiberPath`. -/
theorem glueStep3FiberPath_natural
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop)
    (r : (productInterval D).carrier.obj Y) :
    let hfg₁ := ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁ g.unop
    A.map (homRestrictComp (γ.elem (𝟙 X) ⊤) f g)
      (A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) f))
        ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI (𝟙 Y) r)) =
      A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)))
        ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (f ≫ g) hfg₁).atI (𝟙 Z)
          ((productInterval D).carrier.map g r)) := by
  intro hfg₁
  let efg := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
    (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
  let mfg := faceTrueHom φ (homRestrictComp (γ.elem (𝟙 X) ⊤) f g)
    (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
    (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
  have hpn := hw.path_natural mfg
    (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
      (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
    ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))
    (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁)
    (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁) (𝟙 Z) ((productInterval D).carrier.map g r)
  have hfn := (glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).natural (𝟙 Y) g r
  have hcongr : ∀ (a₁ a₂ : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).obj efg)
      (ha : a₁ = a₂) (χ₁ χ₂ : (productInterval D).facePresheaf.obj Z) (hχ : χ₁ = χ₂)
      (t₁ : PartialPoint (productInterval D) T efg χ₁)
      (t₂ : PartialPoint (productInterval D) T efg χ₂) (ht : HEq t₁ t₂)
      (p₁ : PartialFiberPath (productInterval D) w efg a₁ χ₁ t₁)
      (p₂ : PartialFiberPath (productInterval D) w efg a₂ χ₂ t₂)
      (hp : ∀ {W} (k : Z ⟶ W) (hk₁ : ((productInterval D).faceSieve χ₁).arrows k.unop)
        (hk₂ : ((productInterval D).faceSieve χ₂).arrows k.unop)
        {U} (l : W ⟶ U) (s : (productInterval D).carrier.obj U),
        (p₁.path k hk₁).atI l s = (p₂.path k hk₂).atI l s),
      (hw.path (e := efg) a₁ χ₁ t₁ p₁).atI (𝟙 Z) ((productInterval D).carrier.map g r) =
        (hw.path (e := efg) a₂ χ₂ t₂ p₂).atI (𝟙 Z) ((productInterval D).carrier.map g r) := by
    rintro a₁ _ rfl χ₁ _ rfl t₁ _ rfl p₁ p₂ hp
    have hpeq : p₁ = p₂ := PartialFiberPath.ext (funext fun W ↦ funext fun k ↦ funext fun hk ↦
      FiberPath.ext (funext fun U ↦ funext fun l ↦ funext fun s ↦ hp k hk hk l s))
    rw [hpeq]
  have ha_eq : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map mfg
        (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))) =
      toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
        (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))
          := by
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact map_eq_of_hom_eq A (by change f ≫ g = f ≫ g; rfl) _
  have hχeq : (productInterval D).facePresheaf.map g
        ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ))) =
      (productInterval D).facePresheaf.map (f ≫ g) (faceSup D ψ (forallAlongPath φ γ)) :=
    (map_comp_apply (productInterval D).facePresheaf f g _).symm
  have hp_eq := hcongr _ _ ha_eq _ _ hχeq _ _
    (glueStep3_eq_restrict φ T A w cT γ ψ u g₀ ha₀ f g hf₁)
    ((glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁).restrict mfg)
    (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ (f ≫ g) hfg₁)
    (fun {W} k hk₁ hk₂ {U} l s ↦ by
      refine (PartialFiberPath.restrict_path_atI mfg
        (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁) k hk₁ l s).trans ?_
      dsimp only [glueStep3Path]
      refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
        ((map_comp_apply A _ _ _).symm.trans ?_))).trans
        ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
      exact map_eq_of_hom_eq A (by
        change f ≫ (g ≫ k) ≫ l ≫ 𝟙 U = ((f ≫ g) ≫ k) ≫ l
        simp [Category.assoc]) _)
  refine (?_ : _ = A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)))
      ((substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map (homRestrictShift mfg (𝟙 Z))
        ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI (mfg.hom ≫ 𝟙 Z)
          ((productInterval D).carrier.map g r)))).trans
    (congrArg (A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))))
      (hpn.trans hp_eq))
  have hcast : ∀ (k₁ k₂ : Y ⟶ Z) (hk : k₁ = k₂)
      (m₁ : elemRestrict (elemRestrict (γ.elem (𝟙 X) ⊤) f) k₁ ⟶
        elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
      (m₂ : elemRestrict (elemRestrict (γ.elem (𝟙 X) ⊤) f) k₂ ⟶
        elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)) (hm : m₁.hom = m₂.hom),
      A.map m₁ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI k₁
        ((productInterval D).carrier.map g r)) =
      A.map m₂ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI k₂
        ((productInterval D).carrier.map g r)) := by
    rintro k₁ _ rfl m₁ m₂ hm
    exact map_eq_of_hom_eq A hm _
  have h1g : (𝟙 Y ≫ g : Y ⟶ Z) = mfg.hom ≫ 𝟙 Z := by change 𝟙 Y ≫ g = g ≫ 𝟙 Z; simp
  refine (map_comp_apply A _ _ _).symm.trans ?_
  refine (?_ : _ = A.map _ (A.map _ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI
      (𝟙 Y) r))).trans ((congrArg (A.map _) hfn).trans ((hcast (𝟙 Y ≫ g) (mfg.hom ≫ 𝟙 Z) h1g
    (elHom (𝟙 Z) (by
      change Γ.map (𝟙 Z) (Γ.map (𝟙 Y ≫ g) (Γ.map f (γ.atI (𝟙 X) ⊤))) =
        Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊤)
      rw [map_id_apply, Category.id_comp, ← map_comp_apply Γ]))
    ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.map (homRestrictShift mfg (𝟙 Z)) ≫
      homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)))
    (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp)).trans
      (map_comp_apply A _ _ _)))
  refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
  exact map_eq_of_hom_eq A (by change 𝟙 Y ≫ g = g ≫ 𝟙 Z; simp) _


/-- Compatibility of Step 3 preimage and fiber path with path restriction. -/
theorem glueStep3_restrict_both
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X Y Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {W : (Cube × D)ᵒᵖ} (f' : X ⟶ W)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    (h : X ⟶ Y) (f : Y ⟶ Z)
    (hf₁' : ((productInterval D).faceSieve (φ.eval ((γ.restrict h).elem (𝟙 Y) ⊤))).arrows f.unop) :
    let ha₀' : ∀ {W : (Cube × D)ᵒᵖ} (f' : Y ⟶ W)
        (hf' : ((productInterval D).faceSieve ((productInterval D).facePresheaf.map h ψ)).arrows
          f'.unop),
        (gluePrimeTy φ T A w).map ((γ.restrict h).homBot f')
          ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) = (u.restrict h).atI f' ⊥ hf' :=
      fun f' hf' ↦ ((map_comp_apply (gluePrimeTy φ T A w) _ _ _).symm.trans
        (map_eq_of_hom_eq (gluePrimeTy φ T A w)
          (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) g₀)).trans (ha₀ (h ≫ f') hf')
    let hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows (h ≫ f).unop :=
      faceSieve_pullback_mem φ (γ.homTopRestrict h) f hf₁'
    let mShift := faceTrueHom φ (homRestrictShift (γ.homTopRestrict h) f)
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (h ≫ f) hf₁)
      (faceSieve_restrict_eq_top φ ((γ.restrict h).elem (𝟙 Y) ⊤) f hf₁')
    T.map mShift (glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ (h ≫ f) hf₁) =
      glueStep3Preimage φ T A w cT cA hw (γ.restrict h)
        ((productInterval D).facePresheaf.map h ψ) (u.restrict h)
        ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀' f hf₁' ∧
    ∀ (r : (productInterval D).carrier.obj Z),
      A.map (homRestrictShift (γ.homTopRestrict h) f)
        (A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) (h ≫ f)))
          ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (h ≫ f) hf₁).atI (𝟙 Z) r)) =
      A.map (homRestrictIdInv (elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f))
        ((glueStep3FiberPath φ T A w cT cA hw (γ.restrict h)
          ((productInterval D).facePresheaf.map h ψ) (u.restrict h)
          ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀' f hf₁').atI (𝟙 Z) r) := by
  intro ha₀' hf₁ mShift
  let eZ := faceTrueEl φ (elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f)
    (faceSieve_restrict_eq_top φ ((γ.restrict h).elem (𝟙 Y) ⊤) f hf₁')
  have hstep2_nat := glueStep2Comp_natural φ T A w cT cA γ ψ u g₀ ha₀ h
  have ha_eq : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map mShift
        (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (h ≫ f) hf₁)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (h ≫ f))
            (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))) =
      toSubstA φ A (faceSieve_restrict_eq_top φ ((γ.restrict h).elem (𝟙 Y) ⊤) f hf₁')
        (A.map (homRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f)
          (glueStep2Comp φ T A w cT cA (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
            (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀')) := by
    rw [← hstep2_nat]
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
    exact map_eq_of_hom_eq A (by change (h ≫ f) ≫ 𝟙 Z = h ≫ f; simp) _
  have hχeq : (productInterval D).facePresheaf.map (𝟙 Z)
        ((productInterval D).facePresheaf.map (h ≫ f) (faceSup D ψ (forallAlongPath φ γ))) =
      (productInterval D).facePresheaf.map f
        (faceSup D ((productInterval D).facePresheaf.map h ψ)
          (forallAlongPath φ (γ.restrict h))) := by
    rw [map_id_apply, map_comp_apply (productInterval D).facePresheaf h f, faceSup_map,
      forallAlongPath_natural]
  have hpart_heq :
      HEq ((glueStep3Part φ T A w cT γ ψ u g₀ ha₀ (h ≫ f) hf₁).restrict mShift)
        (glueStep3Part φ T A w cT (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
          (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀' f hf₁') := by
    have hstep : ∀ (χ₁ χ₂ : (productInterval D).facePresheaf.obj Z) (hχ : χ₁ = χ₂)
        (p₁ : PartialPoint (productInterval D) T eZ χ₁)
        (p₂ : PartialPoint (productInterval D) T eZ χ₂),
        (∀ {W} (k : Z ⟶ W) (h₁ : ((productInterval D).faceSieve χ₁).arrows k.unop)
          (h₂ : ((productInterval D).faceSieve χ₂).arrows k.unop),
          p₁.val k h₁ = p₂.val k h₂) → HEq p₁ p₂ := by
      rintro χ₁ _ rfl p₁ p₂ hv
      exact heq_of_eq (PartialPoint.ext (funext fun W ↦ funext fun k ↦ funext fun hk ↦
        hv k hk hk))
    refine hstep _ _ hχeq _ _ fun {W} k h₁ h₂ ↦ ?_
    classical
    refine (PartialPoint.restrict_val mShift
      (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ (h ≫ f) hf₁) k h₁).trans ?_
    dsimp only [glueStep3Part]
    by_cases hψ : ((productInterval D).faceSieve ψ).arrows ((h ≫ f) ≫ (mShift.hom ≫ k)).unop
    · have hψ' : ((productInterval D).faceSieve
          ((productInterval D).facePresheaf.map h ψ)).arrows (f ≫ k).unop := by
        change ((productInterval D).faceSieve ψ).arrows ((h ≫ f) ≫ (𝟙 Z ≫ k)).unop at hψ
        change ((productInterval D).faceSieve ψ).arrows (h ≫ (f ≫ k)).unop
        simpa [Category.assoc] using hψ
      simp only [hψ, hψ', ↓reduceDIte]
      have hcast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
          (ha : ((productInterval D).faceSieve ψ).arrows q₁.unop)
          (hb : ((productInterval D).faceSieve ψ).arrows q₂.unop)
          (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ ⊤)) = ⊤)
          (ht₂ : (productInterval D).faceSieve (φ.eval (γ.elem q₂ ⊤)) = ⊤)
          (m₁ : faceTrueEl φ (elemRestrict (γ.elem q₁ ⊤) (𝟙 W))
            (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₁]; trivial)) ⟶ elemRestrict eZ k)
          (m₂ : faceTrueEl φ (elemRestrict (γ.elem q₂ ⊤) (𝟙 W))
            (faceSieve_restrict_eq_top φ _ (𝟙 W) (by rw [ht₂]; trivial)) ⟶ elemRestrict eZ k)
          (hm : m₁.hom = m₂.hom),
          T.map m₁ ((u.atI q₁ ⊤ ha).part.val (𝟙 W) (by rw [ht₁]; trivial)) =
            T.map m₂ ((u.atI q₂ ⊤ hb).part.val (𝟙 W) (by rw [ht₂]; trivial)) := by
        rintro q₁ _ rfl _ _ _ _ m₁ m₂ hm
        exact map_eq_of_hom_eq T hm _
      have ht1 : (productInterval D).faceSieve
          (φ.eval (γ.elem ((h ≫ f) ≫ (mShift.hom ≫ k)) ⊤)) = ⊤ := by
        have hm : elemRestrict (γ.elem (𝟙 X) ⊤) ((h ≫ f) ≫ (mShift.hom ≫ k)) =
            γ.elem ((h ≫ f) ≫ (mShift.hom ≫ k)) ⊤ :=
          el_ext_rfl (by
            rw [γ.natural (𝟙 X) ((h ≫ f) ≫ (mShift.hom ≫ k)) ⊤, Category.id_comp,
              (productInterval D).map_top])
        rw [← hm]
        exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) ((h ≫ f) ≫ (mShift.hom ≫ k))
          (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁
            (mShift.hom ≫ k).unop)
      have ht2 : (productInterval D).faceSieve (φ.eval (γ.elem (h ≫ (f ≫ k)) ⊤)) = ⊤ := by
        have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (h ≫ (f ≫ k)) = γ.elem (h ≫ (f ≫ k)) ⊤ :=
          el_ext_rfl (by
            rw [γ.natural (𝟙 X) (h ≫ (f ≫ k)) ⊤, Category.id_comp, (productInterval D).map_top])
        rw [← hm]
        rw [← Category.assoc]
        exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) ((h ≫ f) ≫ k)
          (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁ k.unop)
      refine (map_comp_apply T _ _ _).symm.trans ?_
      exact hcast ((h ≫ f) ≫ (mShift.hom ≫ k)) (h ≫ (f ≫ k))
        (by change (h ≫ f) ≫ (𝟙 Z ≫ k) = h ≫ (f ≫ k); simp [Category.assoc])
        hψ hψ' ht1 ht2 _ _ (by change 𝟙 W ≫ 𝟙 W = 𝟙 W; simp)
    · have hψ' : ¬((productInterval D).faceSieve
          ((productInterval D).facePresheaf.map h ψ)).arrows (f ≫ k).unop := by
        intro hc
        apply hψ
        change ((productInterval D).faceSieve ψ).arrows ((h ≫ f) ≫ (𝟙 Z ≫ k)).unop
        change ((productInterval D).faceSieve ψ).arrows (h ≫ (f ≫ k)).unop at hc
        simpa [Category.assoc] using hc
      simp only [hψ, hψ', ↓reduceDIte]
      have hδ1 : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows
          ((h ≫ f) ≫ (mShift.hom ≫ k)).unop := h₁.resolve_left hψ
      have hδ2 : ((productInterval D).faceSieve (forallAlongPath φ (γ.restrict h))).arrows
          (f ≫ k).unop := h₂.resolve_left hψ'
      have hγeq : glueStep1Path φ γ ((h ≫ f) ≫ (mShift.hom ≫ k)) hδ1 =
          glueStep1Path φ (γ.restrict h) (f ≫ k) hδ2 := by
        apply CtxPath.ext; funext U l s
        exact extPair_isTrue_ext φ (by
          change γ.atI (((h ≫ f) ≫ (𝟙 Z ≫ k)) ≫ l) s = γ.atI (h ≫ ((f ≫ k) ≫ l)) s
          simp [Category.assoc]) _ _
      have hψeq : (productInterval D).facePresheaf.map ((h ≫ f) ≫ (mShift.hom ≫ k)) ψ =
          (productInterval D).facePresheaf.map (f ≫ k)
            ((productInterval D).facePresheaf.map h ψ) := by
        change (productInterval D).facePresheaf.map ((h ≫ f) ≫ (𝟙 Z ≫ k)) ψ = _
        rw [Category.id_comp, Category.assoc, map_comp_apply (productInterval D).facePresheaf]
      have hcc := cT.comp_congr hγeq hψeq
        (u₁ := glueStep1Line φ T A w γ ψ u ((h ≫ f) ≫ (mShift.hom ≫ k)) hδ1)
        (u₂ := glueStep1Line φ T A w (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
          (u.restrict h) (f ≫ k) hδ2)
        (a₁ := glueStep1Base φ T A w γ g₀ ((h ≫ f) ≫ (mShift.hom ≫ k)) hδ1)
        (a₂ := glueStep1Base φ T A w (γ.restrict h)
          ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) (f ≫ k) hδ2)
        (PartialLine.heq_of_atI_heq hγeq hψeq fun {U} l s _ _ ↦ by
          rw [glueStep1Line_atI, glueStep1Line_atI]
          have he : ∀ (q₁ q₂ : X ⟶ U) (hq : q₁ = q₂)
              (ha : ((productInterval D).faceSieve ψ).arrows q₁.unop)
              (hb : ((productInterval D).faceSieve ψ).arrows q₂.unop)
              (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ s)) = ⊤)
              (ht₂ : (productInterval D).faceSieve (φ.eval (γ.elem q₂ s)) = ⊤),
              HEq (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₁ s)) _ ht₁)
                  ((u.atI q₁ s ha).part.val (𝟙 U) (by rw [ht₁]; trivial)))
                (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₂ s)) _ ht₂)
                  ((u.atI q₂ s hb).part.val (𝟙 U) (by rw [ht₂]; trivial))) := by
            rintro q₁ _ rfl _ _ _ _; rfl
          exact he (((h ≫ f) ≫ (mShift.hom ≫ k)) ≫ l) (h ≫ ((f ≫ k) ≫ l))
            (by change ((h ≫ f) ≫ (𝟙 Z ≫ k)) ≫ l = h ≫ ((f ≫ k) ≫ l); simp [Category.assoc])
            _ _ _ _)
        (by
          have heqB := congrArg (fun p : CtxPath (productInterval D) _ W ↦ p.elem (𝟙 W) ⊥) hγeq
          refine heq_of_map_eqToHom T heqB ?_
          rw [glueStep1Base_eq, glueStep1Base_eq]
          have hpcast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
              (ha : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).arrows q₁.unop)
              (hb : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).arrows q₂.unop)
              (m₁ : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) q₁)
                (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) q₁ ha) ⟶
                (glueStep1Path φ (γ.restrict h) (f ≫ k) hδ2).elem (𝟙 W) ⊥)
              (m₂ : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊥) q₂)
                (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) q₂ hb) ⟶
                (glueStep1Path φ (γ.restrict h) (f ≫ k) hδ2).elem (𝟙 W) ⊥)
              (hm : m₁.hom = m₂.hom),
              T.map m₁ (g₀.part.val q₁ ha) = T.map m₂ (g₀.part.val q₂ hb) := by
            rintro q₁ _ rfl _ _ m₁ m₂ hm
            exact map_eq_of_hom_eq T hm _
          refine ((map_comp_apply T _ _ _).symm.trans ?_).trans (map_comp_apply T _ _ _)
          exact hpcast ((h ≫ f) ≫ (mShift.hom ≫ k)) (h ≫ (f ≫ k))
            (by change (h ≫ f) ≫ (𝟙 Z ≫ k) = h ≫ (f ≫ k); simp [Category.assoc]) _ _ _ _
            (by change 𝟙 W ≫ (eqToHom heqB).hom = 𝟙 W ≫ 𝟙 W
                rw [el_eqToHom_hom heqB]; simp))
        (glueStep1Base_face φ T A w γ ψ u g₀ ha₀ ((h ≫ f) ≫ (mShift.hom ≫ k)) hδ1)
        (glueStep1Base_face φ T A w (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
          (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀' (f ≫ k) hδ2)
      have hteq : ∀ (e₁ e₂ : (extCtx Γ (isTrueTy.{u, v, w, 0} φ)).Elements) (he : e₁ = e₂)
          (t₁ : T.obj e₁) (t₂ : T.obj e₂) (ht : HEq t₁ t₂)
          (m₁ : e₁ ⟶ elemRestrict eZ k) (m₂ : e₂ ⟶ elemRestrict eZ k) (hm : HEq m₁.hom m₂.hom),
          T.map m₁ t₁ = T.map m₂ t₂ := by
        rintro e₁ _ rfl t₁ _ rfl m₁ m₂ hm
        exact map_eq_of_hom_eq T (eq_of_heq hm) _
      rw [glueStep1Comp_eq, glueStep1Comp_eq]
      refine (map_comp_apply T _ _ _).symm.trans ?_
      exact hteq _ _ (congrArg (fun p : CtxPath (productInterval D) _ W ↦ p.elem (𝟙 W) ⊤) hγeq)
        _ _ hcc _ _ (heq_of_eq (by change 𝟙 W ≫ 𝟙 W = 𝟙 W; simp))
  have hcongr_both :
      ∀ (a₁ a₂ : (substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).obj eZ) (ha : a₁ = a₂)
        (χ₁ χ₂ : (productInterval D).facePresheaf.obj Z) (hχ : χ₁ = χ₂)
        (t₁ : PartialPoint (productInterval D) T eZ χ₁)
        (t₂ : PartialPoint (productInterval D) T eZ χ₂) (ht : HEq t₁ t₂)
        (p₁ : PartialFiberPath (productInterval D) w eZ a₁ χ₁ t₁)
        (p₂ : PartialFiberPath (productInterval D) w eZ a₂ χ₂ t₂)
        (hp : ∀ {W} (k : Z ⟶ W) (hk₁ : ((productInterval D).faceSieve χ₁).arrows k.unop)
          (hk₂ : ((productInterval D).faceSieve χ₂).arrows k.unop)
          {U} (l : W ⟶ U) (s : (productInterval D).carrier.obj U),
          (p₁.path k hk₁).atI l s = (p₂.path k hk₂).atI l s),
        hw.preimage (e := eZ) a₁ χ₁ t₁ p₁ = hw.preimage (e := eZ) a₂ χ₂ t₂ p₂ ∧
        ∀ (r : (productInterval D).carrier.obj Z),
          (hw.path (e := eZ) a₁ χ₁ t₁ p₁).atI (𝟙 Z) r =
            (hw.path (e := eZ) a₂ χ₂ t₂ p₂).atI (𝟙 Z) r := by
    rintro a₁ _ rfl χ₁ _ rfl t₁ _ rfl p₁ p₂ hp
    have hpeq : p₁ = p₂ := PartialFiberPath.ext (funext fun W ↦ funext fun k ↦ funext fun hk ↦
      FiberPath.ext (funext fun U ↦ funext fun l ↦ funext fun s ↦ hp k hk hk l s))
    rw [hpeq]
    exact ⟨rfl, fun _ ↦ rfl⟩
  have hcb := hcongr_both _ _ ha_eq _ _ hχeq _ _ hpart_heq
    ((glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ (h ≫ f) hf₁).restrict mShift)
    (glueStep3Path φ T A w cT cA (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
      (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀' f hf₁')
    (fun {W} k hk₁ hk₂ {U} l s ↦ by
      refine (PartialFiberPath.restrict_path_atI mShift
        (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ (h ≫ f) hf₁) k hk₁ l s).trans ?_
      dsimp only [glueStep3Path]
      rw [← hstep2_nat]
      refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
        ((map_comp_apply A _ _ _).symm.trans ?_))).trans
        ((map_comp_apply A _ _ _).trans (congrArg (A.map _)
          ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))))
      exact map_eq_of_hom_eq A (by
        change (h ≫ f) ≫ (𝟙 Z ≫ k) ≫ l ≫ 𝟙 U = ((h ≫ f) ≫ k) ≫ l
        simp [Category.assoc]) _)
  refine ⟨(hw.preimage_natural mShift _ _ _ _).trans hcb.1, fun r ↦ ?_⟩
  have hpn := hw.path_natural mShift
    (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (h ≫ f) hf₁)
      (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (h ≫ f)) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
    ((productInterval D).facePresheaf.map (h ≫ f) (faceSup D ψ (forallAlongPath φ γ)))
    (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ (h ≫ f) hf₁)
    (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ (h ≫ f) hf₁) (𝟙 Z) r
  refine (?_ : _ = A.map (homRestrictIdInv (elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f))
      ((substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map (homRestrictShift mShift (𝟙 Z))
        ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (h ≫ f) hf₁).atI (mShift.hom ≫ 𝟙 Z)
          r))).trans
    (congrArg (A.map (homRestrictIdInv (elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f)))
      (hpn.trans (hcb.2 r)))
  have hcast : ∀ (k₁ k₂ : Z ⟶ Z) (hk : k₁ = k₂)
      (m₁ : elemRestrict (elemRestrict (γ.elem (𝟙 X) ⊤) (h ≫ f)) k₁ ⟶
        elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f)
      (m₂ : elemRestrict (elemRestrict (γ.elem (𝟙 X) ⊤) (h ≫ f)) k₂ ⟶
        elemRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f) (hm : m₁.hom = m₂.hom),
      A.map m₁ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (h ≫ f) hf₁).atI k₁ r) =
        A.map m₂ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (h ≫ f) hf₁).atI k₂ r) := by
    rintro k₁ _ rfl m₁ m₂ hm
    exact map_eq_of_hom_eq A hm _
  refine (map_comp_apply A _ _ _).symm.trans ((?_ : _ = _).trans (map_comp_apply A _ _ _))
  exact hcast (𝟙 Z) (𝟙 Z ≫ 𝟙 Z) (Category.id_comp _).symm _ _
    (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; rfl)


end GlueStep3

end Papers.arxiv_1606_05223
