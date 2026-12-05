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

public import Papers.arxiv_1606_05223.GlueFibrancyStep3

/-!
# Fibrancy of Glueing Types in `widehat(Cube × D)` — Steps 3, 4 & Strict Restriction

This module completes the proof that the strictified glueing type `Glue [φ ↦ (T, w)] A` in
`widehat(Cube × D)` admits a Kan composition structure whenever `T`, `A` are fibrant and
`w : T ⟶ A|_{[φ]}` is a cubical equivalence (Section 3.2, lines 917–918 of Birkedal et al.,
`arXiv:1606.05223`; Cohen et al. 2016, §6.2), and proves that this composition structure restricts
strictly to `cT` over `[φ]`.

## Main definitions

- `gluePrimeCompStruct`: Kan composition structure on `Glue'_Γ(φ, T, A, w)`.
- `glueCompStruct`: Kan composition structure on the strictified glueing type `Glue [φ ↦ (T, w)] A`.

## Main results

- `substCompStruct_glueCompStruct_eq`: strict restriction law
  `substCompStruct (projCtx Γ [φ]) (glueCompStruct φ T A w cT cA hw) = cT`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w w₁

/-- Local De Morgan algebra instance on the internal interval `I` for glueing fibrancy. -/
local instance instDeMorganAlgebraGlueFib {B : Type u} [Category.{v} B]
    (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) : DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

section GlueSteps34

variable {D : Type u} [Category.{v} D]
variable {Γ : PshCtx.{u, v, w} (Cube × D)}
variable (φ : PshTm Γ (faceTy (productInterval D) Γ))
variable (T : PshTy.{u, v, w, max u v w₁} (extCtx Γ (isTrueTy.{u, v, w, 0} φ)))
variable (A : PshTy.{u, v, w, max u v w₁} Γ)
variable (w : T ⟶ substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A)


/-! #### Step 4: Final Composition in `A` over `φ₁ ⊔ ψ` and Strictification -/

private noncomputable def glueStep4Line
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf') :
    PartialLine (productInterval D) A (constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤))
      (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ) where
  atI {Y} f j hf := by
    classical
    exact if hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop then
      A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) f))
        ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI (𝟙 Y) (dmRev j))
    else
      A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)
  natural {Y Z} f g j hf := by
    classical
    by_cases hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop
    · have hfg₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows (f ≫ g).unop :=
        ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hf₁ g.unop
      simp only [hf₁, hfg₁, ↓reduceDIte]
      have hfn := glueStep3FiberPath_natural φ T A w cT cA hw γ ψ u g₀ ha₀ f g hf₁ (dmRev j)
      rw [← (productInterval D).map_dmRev g j]
      exact hfn
    · have hψ : ((productInterval D).faceSieve ψ).arrows f.unop := hf.resolve_left hf₁
      have hψ' : ((productInterval D).faceSieve ψ).arrows (f ≫ g).unop :=
        ((productInterval D).faceSieve ψ).downward_closed hψ g.unop
      simp only [hf₁, ↓reduceDIte]
      by_cases hfg₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows (f ≫ g).unop
      · simp only [hfg₁, ↓reduceDIte]
        have hmem_χ : ((productInterval D).faceSieve
            ((productInterval D).facePresheaf.map (f ≫ g)
              (faceSup D ψ (forallAlongPath φ γ)))).arrows (𝟙 Z).unop :=
          Or.inl (by change ((productInterval D).faceSieve ψ).arrows ((f ≫ g) ≫ 𝟙 Z).unop
                     rw [Category.comp_id]; exact hψ')
        have hpf := hw.path_face
          (e := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁))
          (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)
            (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
              (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
          ((productInterval D).facePresheaf.map (f ≫ g) (faceSup D ψ (forallAlongPath φ γ)))
          (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hfg₁)
          (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ (f ≫ g) hfg₁)
          (𝟙 Z) hmem_χ (𝟙 Z) (dmRev ((productInterval D).carrier.map g j))
        have hpath_eq :
            A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)))
              ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (f ≫ g) hfg₁).atI (𝟙 Z)
                (dmRev ((productInterval D).carrier.map g j))) =
            A.map (homRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
              (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀) := by
          have h11 : (𝟙 Z ≫ 𝟙 Z : Z ⟶ Z) = 𝟙 Z := Category.id_comp _
          have hcast :
              A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)))
                ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (f ≫ g) hfg₁).atI (𝟙 Z)
                  (dmRev ((productInterval D).carrier.map g j))) =
              A.map (elHom (𝟙 Z) (by
                  change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z)
                      (Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊤)))) = Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊤)
                  rw [map_id_apply, map_id_apply, map_id_apply]))
                ((substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map
                  (homRestrictShift
                    (homRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
                      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hfg₁)) (𝟙 Z)) (𝟙 Z))
                  ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (f ≫ g) hfg₁).atI
                    (𝟙 Z ≫ 𝟙 Z) (dmRev ((productInterval D).carrier.map g j)))) := by
            have hstep : ∀ (k₁ k₂ : Z ⟶ Z) (hk : k₁ = k₂)
                (m₁ : elemRestrict (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)) k₁ ⟶
                  elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
                (m₂ : elemRestrict (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)) k₂ ⟶
                  elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g)) (hm : m₁.hom = m₂.hom),
                A.map m₁ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (f ≫ g) hfg₁).atI k₁
                    (dmRev ((productInterval D).carrier.map g j))) =
                  A.map m₂ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ (f ≫ g) hfg₁).atI k₂
                    (dmRev ((productInterval D).carrier.map g j))) := by
              rintro k₁ _ rfl m₁ m₂ hm
              exact map_eq_of_hom_eq A hm _
            refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
            exact hstep (𝟙 Z) (𝟙 Z ≫ 𝟙 Z) h11.symm _ _ (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp)
          rw [hcast, glueStep3FiberPath_atI, hpf, glueStep3Path_atI]
          refine ((map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
            ((map_comp_apply A _ _ _).symm.trans ?_)))
          exact map_eq_of_hom_eq A (by change (f ≫ g) ≫ 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z = f ≫ g; simp) _
        rw [hpath_eq]
        refine (map_comp_apply A _ _ _).symm.trans ?_
        exact map_eq_of_hom_eq A (by change f ≫ g = f ≫ g; rfl) _
      · simp only [hfg₁, ↓reduceDIte]
        refine (map_comp_apply A _ _ _).symm.trans ?_
        exact map_eq_of_hom_eq A (by change f ≫ g = f ≫ g; rfl) _

private theorem glueStep4Base_face
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf')
    {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
    (hf : ((productInterval D).faceSieve (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ)).arrows f.unop) :
    A.map ((constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤)).homBot f)
      (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
        (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)) =
      (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀).atI f ⊥ hf := by
  classical
  dsimp only [glueStep4Line]
  by_cases hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop
  · simp only [hf₁, ↓reduceDIte]
    rw [dmRev_bot, (glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).at_one (𝟙 Y)]
    refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
      ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _)))
    exact map_eq_of_hom_eq A (by change 𝟙 X ≫ f = (f ≫ 𝟙 Y) ≫ 𝟙 Y; simp) _
  · simp only [hf₁, ↓reduceDIte]
    refine (map_comp_apply A _ _ _).symm.trans ?_
    exact map_eq_of_hom_eq A (by change 𝟙 X ≫ f = f; simp) _

private noncomputable def glueStep4Base
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w)
    {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) Γ X)
    (ψ : (productInterval D).facePresheaf.obj X)
    (u : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ)
    (g₀ : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥))
    (ha₀ : ∀ {Z : (Cube × D)ᵒᵖ} (f' : X ⟶ Z)
      (hf' : ((productInterval D).faceSieve ψ).arrows f'.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f') g₀ = u.atI f' ⊥ hf') :
    A.obj (γ.elem (𝟙 X) ⊤) :=
  A.map (homRestrictIdInv (γ.elem (𝟙 X) ⊤))
    (cA.comp (constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤))
      (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ)
      (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀)
      (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
        (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))
      (glueStep4Base_face φ T A w cT cA hw γ ψ u g₀ ha₀))


/-- Kan composition structure on `Glue'_Γ(φ, T, A, w)` in `widehat(Cube × D)`
(Section 3.2, lines 917–918; Cohen et al. 2016, §6.2). -/
noncomputable def gluePrimeCompStruct
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w) :
    CompStruct (productInterval D) Γ (gluePrimeTy φ T A w) where
  comp {X} γ ψ u g₀ ha₀ :=
    { base := glueStep4Base φ T A w cT cA hw γ ψ u g₀ ha₀
      part :=
        { val := fun f hf₁ ↦ glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁
          natural := fun f g hf₁ ↦
            glueStep3Preimage_natural φ T A w cT cA hw γ ψ u g₀ ha₀ f g hf₁ }
      compat := fun {Y} f hf₁ ↦ by
        dsimp only [glueStep4Base]
        have hcf := cA.comp_face (constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤))
          (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ)
          (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
            (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))
          (glueStep4Base_face φ T A w cT cA hw γ ψ u g₀ ha₀) f (Or.inl hf₁)
        have hline : (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀).atI f ⊤ (Or.inl hf₁) =
            w.app _ (glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁) := by
          classical
          dsimp only [glueStep4Line]
          simp only [hf₁, ↓reduceDIte]
          rw [dmRev_top, (glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).at_zero (𝟙 Y)]
          refine (map_comp_apply A _ _ _).symm.trans ?_
          exact (map_eq_of_hom_eq A (m₂ := 𝟙 _) (by change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y; simp) _).trans
            (map_id_apply A _)
        rw [← hline, ← hcf]
        refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
        exact map_eq_of_hom_eq A (by change f = 𝟙 X ≫ f; simp) _ }
  comp_face {X} γ ψ u g₀ ha₀ {Y} f hfψ := by
    apply GluePrimeElem.ext
    · refine (gluePrimeTy_map_base (γ.homTop f) _).trans ?_
      dsimp only [glueStep4Base]
      have hcf := cA.comp_face (constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤))
        (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ)
        (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀)
        (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
          (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))
        (glueStep4Base_face φ T A w cT cA hw γ ψ u g₀ ha₀) f (Or.inr hfψ)
      have hline : (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀).atI f ⊤ (Or.inr hfψ) =
          A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀) := by
        classical
        dsimp only [glueStep4Line]
        by_cases hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows f.unop
        · simp only [hf₁, ↓reduceDIte]
          have hmem_χ : ((productInterval D).faceSieve
              ((productInterval D).facePresheaf.map f
                (faceSup D ψ (forallAlongPath φ γ)))).arrows (𝟙 Y).unop :=
            Or.inl (by change ((productInterval D).faceSieve ψ).arrows (f ≫ 𝟙 Y).unop
                       rw [Category.comp_id]; exact hfψ)
          have hpf := hw.path_face
            (e := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
              (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁))
            (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)
              (A.map (homRestrict (γ.elem (𝟙 X) ⊤) f) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
            ((productInterval D).facePresheaf.map f (faceSup D ψ (forallAlongPath φ γ)))
            (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ f hf₁)
            (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ f hf₁)
            (𝟙 Y) hmem_χ (𝟙 Y) (dmRev ⊤)
          have h11 : (𝟙 Y ≫ 𝟙 Y : Y ⟶ Y) = 𝟙 Y := Category.id_comp _
          have hcast :
              A.map (homRestrictIdInv (elemRestrict (γ.elem (𝟙 X) ⊤) f))
                ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI (𝟙 Y) (dmRev ⊤)) =
              A.map (elHom (𝟙 Y) (by
                  change Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f (γ.atI (𝟙 X) ⊤)))) =
                    Γ.map f (γ.atI (𝟙 X) ⊤)
                  rw [map_id_apply, map_id_apply, map_id_apply]))
                ((substTy (projCtx Γ (isTrueTy.{u, v, w, 0} φ)) A).map
                  (homRestrictShift
                    (homRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) f)
                      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) f hf₁)) (𝟙 Y)) (𝟙 Y))
                  ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI (𝟙 Y ≫ 𝟙 Y)
                    (dmRev ⊤))) := by
            have hstep : ∀ (k₁ k₂ : Y ⟶ Y) (hk : k₁ = k₂)
                (m₁ : elemRestrict (elemRestrict (γ.elem (𝟙 X) ⊤) f) k₁ ⟶
                  elemRestrict (γ.elem (𝟙 X) ⊤) f)
                (m₂ : elemRestrict (elemRestrict (γ.elem (𝟙 X) ⊤) f) k₂ ⟶
                  elemRestrict (γ.elem (𝟙 X) ⊤) f) (hm : m₁.hom = m₂.hom),
                A.map m₁ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI k₁
                    (dmRev ⊤)) =
                  A.map m₂ ((glueStep3FiberPath φ T A w cT cA hw γ ψ u g₀ ha₀ f hf₁).atI k₂
                    (dmRev ⊤)) := by
              rintro k₁ _ rfl m₁ m₂ hm
              exact map_eq_of_hom_eq A hm _
            refine (?_ : _ = _).trans (map_comp_apply A _ _ _)
            exact hstep (𝟙 Y) (𝟙 Y ≫ 𝟙 Y) h11.symm _ _ (by change 𝟙 Y = 𝟙 Y ≫ 𝟙 Y; simp)
          rw [hcast, glueStep3FiberPath_atI, hpf, glueStep3Path_atI]
          refine (map_comp_apply A _ _ _).symm.trans ((map_comp_apply A _ _ _).symm.trans
            ((map_comp_apply A _ _ _).symm.trans ?_))
          exact map_eq_of_hom_eq A (by change f ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y = f; simp) _
        · simp only [hf₁, ↓reduceDIte]; rfl
      have hcf2 := cA.comp_face γ (faceSup D ψ (forallAlongPath φ γ))
        (glueStep2Line φ T A w cT γ ψ u g₀ ha₀) g₀.base
        (glueStep2Base_face φ T A w cT γ ψ u g₀ ha₀) f (Or.inl hfψ)
      rw [glueStep2Line_at_psi φ T A w cT γ ψ u g₀ ha₀ f ⊤ hfψ] at hcf2
      rw [← hcf2]
      let eY : elemRestrict (γ.elem (𝟙 X) ⊤) f ⟶ γ.elem f ⊤ := elHom (𝟙 Y) (by
        change Γ.map (𝟙 Y) (Γ.map f (γ.atI (𝟙 X) ⊤)) = γ.atI f ⊤
        rw [map_id_apply, γ.natural (𝟙 X) f ⊤, Category.id_comp, (productInterval D).map_top])
      have hm : (γ.homTop f : γ.elem (𝟙 X) ⊤ ⟶ γ.elem f ⊤) =
          homRestrict (γ.elem (𝟙 X) ⊤) f ≫ eY :=
        Functor.Elements.Hom.ext (by change f = f ≫ 𝟙 Y; simp)
      have hrhs :=
        (congrArg (fun k ↦ A.map k (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)) hm).trans
          ((map_comp_apply A _ _ _).trans (congrArg (A.map eY) (hcf.trans hline).symm))
      refine Eq.trans ?_
        (hrhs.symm.trans (congrArg (A.map (γ.homTop f))
          (glueStep2Comp_eq φ T A w cT cA γ ψ u g₀ ha₀)))
      refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
      exact map_eq_of_hom_eq A (by change 𝟙 X ≫ f = f ≫ 𝟙 Y; simp) _
    · apply PartialFaceElem.ext
      funext Z g hg
      refine (gluePrimeTy_map_part (γ.homTop f) _ g hg).trans ?_
      have hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows (f ≫ g).unop :=
        faceSieve_pullback_mem φ (γ.homTop f) g hg
      have hmem_χ : ((productInterval D).faceSieve
          ((productInterval D).facePresheaf.map (f ≫ g)
            (faceSup D ψ (forallAlongPath φ γ)))).arrows (𝟙 Z).unop :=
        Or.inl (by
          change ((productInterval D).faceSieve ψ).arrows ((f ≫ g) ≫ 𝟙 Z).unop
          rw [Category.comp_id]
          exact ((productInterval D).faceSieve ψ).downward_closed hfψ g.unop)
      have hpf := hw.preimage_face
        (e := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
          (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hf₁))
        (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hf₁)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
            (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
        ((productInterval D).facePresheaf.map (f ≫ g) (faceSup D ψ (forallAlongPath φ γ)))
        (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hf₁)
        (glueStep3Path φ T A w cT cA γ ψ u g₀ ha₀ (f ≫ g) hf₁) (𝟙 Z) hmem_χ
      have hψ1 : ((productInterval D).faceSieve ψ).arrows ((f ≫ g) ≫ 𝟙 Z).unop := by
        rw [Category.comp_id]
        exact ((productInterval D).faceSieve ψ).downward_closed hfψ g.unop
      have htop_fg1 : (productInterval D).faceSieve (φ.eval (γ.elem ((f ≫ g) ≫ 𝟙 Z) ⊤)) = ⊤ := by
        have hm : elemRestrict (γ.elem (𝟙 X) ⊤) ((f ≫ g) ≫ 𝟙 Z) = γ.elem ((f ≫ g) ≫ 𝟙 Z) ⊤ :=
          el_ext_rfl (by
            rw [γ.natural (𝟙 X) ((f ≫ g) ≫ 𝟙 Z) ⊤, Category.id_comp, (productInterval D).map_top])
        rw [← hm]
        exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) ((f ≫ g) ≫ 𝟙 Z)
          (by rw [Category.comp_id]; exact hf₁)
      have hmem_fg1 : ((productInterval D).faceSieve (φ.eval (γ.elem ((f ≫ g) ≫ 𝟙 Z) ⊤))).arrows
          (𝟙 Z.unop) := by rw [htop_fg1]; trivial
      have hpf_val : (glueStep3Part φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hf₁).val (𝟙 Z) hmem_χ =
          T.map (faceTrueHom φ (elHom (𝟙 Z) (by
              change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI ((f ≫ g) ≫ 𝟙 Z) ⊤)) =
                Γ.map (𝟙 Z) (Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊤))
              rw [map_id_apply, map_id_apply, map_id_apply, Category.comp_id,
                γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp, (productInterval D).map_top]))
              (faceSieve_restrict_eq_top φ (γ.elem ((f ≫ g) ≫ 𝟙 Z) ⊤) (𝟙 Z) hmem_fg1)
              (faceProj_isTop φ (elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
                (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hf₁)) (𝟙 Z))))
            ((u.atI ((f ≫ g) ≫ 𝟙 Z) ⊤ hψ1).part.val (𝟙 Z) hmem_fg1) :=
        glueStep3Part_val_psi φ T A w cT γ ψ u g₀ ha₀ (f ≫ g) hf₁ (𝟙 Z) hmem_χ hψ1 hmem_fg1
      have hun := u.natural f g ⊤ hfψ
      have hcast : ∀ (q₁ q₂ : X ⟶ Z) (hq : q₁ = q₂)
          (r₁ r₂ : (productInterval D).carrier.obj Z) (hr : r₁ = r₂)
          (h₁ : ((productInterval D).faceSieve ψ).arrows q₁.unop)
          (h₂ : ((productInterval D).faceSieve ψ).arrows q₂.unop)
          (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ r₁)) = ⊤)
          (ht₂ : (productInterval D).faceSieve (φ.eval (γ.elem q₂ r₂)) = ⊤)
          (m₁ : faceTrueEl φ (elemRestrict (γ.elem q₁ r₁) (𝟙 Z))
            (faceSieve_restrict_eq_top φ _ (𝟙 Z) (by rw [ht₁]; trivial)) ⟶
            faceTrueEl φ (elemRestrict (γ.elem f ⊤) g)
              (faceSieve_restrict_eq_top φ (γ.elem f ⊤) g hg))
          (m₂ : faceTrueEl φ (elemRestrict (γ.elem q₂ r₂) (𝟙 Z))
            (faceSieve_restrict_eq_top φ _ (𝟙 Z) (by rw [ht₂]; trivial)) ⟶
            faceTrueEl φ (elemRestrict (γ.elem f ⊤) g)
              (faceSieve_restrict_eq_top φ (γ.elem f ⊤) g hg)) (hm : m₁.hom = m₂.hom),
          T.map m₁ ((u.atI q₁ r₁ h₁).part.val (𝟙 Z) (by rw [ht₁]; trivial)) =
            T.map m₂ ((u.atI q₂ r₂ h₂).part.val (𝟙 Z) (by rw [ht₂]; trivial)) := by
        rintro q₁ _ rfl r₁ _ rfl _ _ _ _ m₁ m₂ hm
        exact map_eq_of_hom_eq T hm _
      have htop_fg : (productInterval D).faceSieve
          (φ.eval (γ.elem (f ≫ g) ((productInterval D).carrier.map g ⊤))) = ⊤ := by
        rw [(productInterval D).map_top]
        have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g) = γ.elem (f ≫ g) ⊤ :=
          el_ext_rfl (by
            rw [γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp, (productInterval D).map_top])
        rw [← hm]
        exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hf₁
      have h1 : T.map (faceTrueHom φ (homRestrictShift (γ.homTop f) g)
              (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hf₁)
              (faceSieve_restrict_eq_top φ (γ.elem f ⊤) g hg))
            (glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ (f ≫ g) hf₁) =
          T.map (faceTrueHom φ (elHom (𝟙 Z) (by
                change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (γ.atI (f ≫ g)
                  ((productInterval D).carrier.map g ⊤))) = Γ.map g (γ.atI f ⊤)
                rw [map_id_apply, map_id_apply, ← γ.natural f g ⊤]))
              (faceSieve_restrict_eq_top φ
                (γ.elem (f ≫ g) ((productInterval D).carrier.map g ⊤)) (𝟙 Z)
                (by rw [htop_fg]; trivial))
              (faceSieve_restrict_eq_top φ (γ.elem f ⊤) g hg))
            ((u.atI (f ≫ g) ((productInterval D).carrier.map g ⊤)
              (((productInterval D).faceSieve ψ).downward_closed hfψ g.unop)).part.val (𝟙 Z)
                (by rw [htop_fg]; trivial)) := by
        let mR : elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
              (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hf₁)) (𝟙 Z) ⟶
            faceTrueEl φ (elemRestrict (γ.elem f ⊤) g)
              (faceSieve_restrict_eq_top φ (γ.elem f ⊤) g hg) :=
          faceTrueHom φ (elHom (𝟙 Z) (by
            change Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) (γ.atI (𝟙 X) ⊤))) =
              Γ.map g (γ.atI f ⊤)
            rw [map_id_apply, map_id_apply, γ.natural (𝟙 X) (f ≫ g) ⊤, Category.id_comp,
              (productInterval D).map_top, γ.natural f g ⊤, (productInterval D).map_top]))
            (faceProj_isTop φ (elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
              (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hf₁)) (𝟙 Z)))
            (faceSieve_restrict_eq_top φ (γ.elem f ⊤) g hg)
        refine (map_eq_of_hom_eq T (m₂ :=
          homRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (f ≫ g))
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (f ≫ g) hf₁)) (𝟙 Z) ≫ mR)
          (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp) _).trans ?_
        refine (map_comp_apply T _ _ _).trans ?_
        refine (congrArg (T.map mR) (hpf.trans hpf_val)).trans ?_
        refine (map_comp_apply T _ _ _).symm.trans ?_
        exact hcast ((f ≫ g) ≫ 𝟙 Z) (f ≫ g) (Category.comp_id _) ⊤
          ((productInterval D).carrier.map g ⊤) ((productInterval D).map_top g).symm hψ1 _
          htop_fg1 htop_fg _ _ (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
      have h0 : ∀ (q₁ q₂ : X ⟶ Z) (hq : q₁ = q₂)
          (h₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows q₁.unop)
          (h₂ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows q₂.unop)
          (m₁ : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) q₁)
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) q₁ h₁) ⟶
            faceTrueEl φ (elemRestrict (γ.elem f ⊤) g)
              (faceSieve_restrict_eq_top φ (γ.elem f ⊤) g hg))
          (m₂ : faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) q₂)
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) q₂ h₂) ⟶
            faceTrueEl φ (elemRestrict (γ.elem f ⊤) g)
              (faceSieve_restrict_eq_top φ (γ.elem f ⊤) g hg)) (hm : m₁.hom = m₂.hom),
          T.map m₁ (glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ q₁ h₁) =
            T.map m₂ (glueStep3Preimage φ T A w cT cA hw γ ψ u g₀ ha₀ q₂ h₂) := by
        rintro q₁ _ rfl _ _ m₁ m₂ hm
        exact map_eq_of_hom_eq T hm _
      refine (h0 ((γ.homTop f).hom ≫ g) (f ≫ g) (by change f ≫ g = f ≫ g; rfl) _ hf₁ _ _
        (by change 𝟙 Z = 𝟙 Z; rfl)).trans (h1.trans ?_)
      have hmem_fg : ((productInterval D).faceSieve
          (φ.eval (γ.elem (f ≫ g) ((productInterval D).carrier.map g ⊤)))).arrows (𝟙 Z).unop := by
        rw [htop_fg]; trivial
      have hun_part :
          ((u.atI (f ≫ g) ((productInterval D).carrier.map g ⊤)
            (((productInterval D).faceSieve ψ).downward_closed hfψ g.unop)).part.val (𝟙 Z)
              hmem_fg) =
          T.map (faceTrueHom φ (homRestrictShift (γ.homComp f g ⊤) (𝟙 Z))
              (faceSieve_restrict_eq_top φ (γ.elem f ⊤) ((γ.homComp f g ⊤).hom ≫ 𝟙 Z)
                (faceSieve_pullback_mem φ (γ.homComp f g ⊤) (𝟙 Z) hmem_fg))
              (faceSieve_restrict_eq_top φ
                (γ.elem (f ≫ g) ((productInterval D).carrier.map g ⊤)) (𝟙 Z) hmem_fg))
            ((u.atI f ⊤ hfψ).part.val ((γ.homComp f g ⊤).hom ≫ 𝟙 Z)
              (faceSieve_pullback_mem φ (γ.homComp f g ⊤) (𝟙 Z) hmem_fg)) :=
        congrArg (fun x : (gluePrimeTy φ T A w).obj _ ↦ x.part.val (𝟙 Z) hmem_fg) hun.symm
      refine (congrArg (T.map _) hun_part).trans ?_
      refine (map_comp_apply T _ _ _).symm.trans ?_
      have hpcast : ∀ (l₁ l₂ : Y ⟶ Z) (hl : l₁ = l₂)
          (h₁ : ((productInterval D).faceSieve (φ.eval (γ.elem f ⊤))).arrows l₁.unop)
          (h₂ : ((productInterval D).faceSieve (φ.eval (γ.elem f ⊤))).arrows l₂.unop)
          (m : faceTrueEl φ (elemRestrict (γ.elem f ⊤) l₁)
            (faceSieve_restrict_eq_top φ (γ.elem f ⊤) l₁ h₁) ⟶
            faceTrueEl φ (elemRestrict (γ.elem f ⊤) l₂)
            (faceSieve_restrict_eq_top φ (γ.elem f ⊤) l₂ h₂)) (hm : m.hom = 𝟙 Z),
          T.map m ((u.atI f ⊤ hfψ).part.val l₁ h₁) = (u.atI f ⊤ hfψ).part.val l₂ h₂ := by
        rintro l₁ _ rfl _ _ m hm
        have : m = 𝟙 _ := Functor.Elements.Hom.ext hm
        rw [this, map_id_apply]
      exact hpcast ((γ.homComp f g ⊤).hom ≫ 𝟙 Z) g (by change g ≫ 𝟙 Z = g; simp)
        (faceSieve_pullback_mem φ (γ.homComp f g ⊤) (𝟙 Z) hmem_fg) hg
        _ (by change 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
  comp_natural {X Y} γ ψ u g₀ ha₀ h := by
    let ha₀' : ∀ {Z : (Cube × D)ᵒᵖ} (f' : Y ⟶ Z)
        (hf' : ((productInterval D).faceSieve ((productInterval D).facePresheaf.map h ψ)).arrows
          f'.unop),
        (gluePrimeTy φ T A w).map ((γ.restrict h).homBot f')
          ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) = (u.restrict h).atI f' ⊥ hf' :=
      fun f' hf' ↦ ((map_comp_apply (gluePrimeTy φ T A w) _ _ _).symm.trans
        (map_eq_of_hom_eq (gluePrimeTy φ T A w)
          (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) g₀)).trans (ha₀ (h ≫ f') hf')
    have hstep2_nat := glueStep2Comp_natural φ T A w cT cA γ ψ u g₀ ha₀ h
    apply GluePrimeElem.ext
    · refine (gluePrimeTy_map_base (γ.homTopRestrict h) _).trans ?_
      dsimp only [glueStep4Base]
      have hcn := cA.comp_natural (constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤))
        (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ)
        (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀)
        (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X)) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))
        (glueStep4Base_face φ T A w cT cA hw γ ψ u g₀ ha₀) h
      have hγc : (constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤)).restrict h =
          constCtxPath (productInterval D) ((γ.restrict h).elem (𝟙 Y) ⊤) := by
        apply CtxPath.ext; funext Z f _
        change Γ.map (h ≫ f) (γ.atI (𝟙 X) ⊤) = Γ.map f (γ.atI (h ≫ 𝟙 Y) ⊤)
        rw [map_comp_apply Γ, γ.natural (𝟙 X) h ⊤, Category.id_comp, Category.comp_id,
          (productInterval D).map_top]
      have hφc : (productInterval D).facePresheaf.map h (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ) =
          faceSup D (φ.eval ((γ.restrict h).elem (𝟙 Y) ⊤))
            ((productInterval D).facePresheaf.map h ψ) := by
        rw [faceSup_map]
        exact congrArg (fun x ↦ faceSup D x _) (φ.naturality (γ.homTopRestrict h))
      have hba₁ : ∀ {Z : (Cube × D)ᵒᵖ} (f : Y ⟶ Z)
          (hf : ((productInterval D).faceSieve
            ((productInterval D).facePresheaf.map h
              (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ))).arrows f.unop),
          A.map (((constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤)).restrict h).homBot f)
            (A.map ((constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤)).homBotRestrict h)
              (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
                (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))) =
          ((glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀).restrict h).atI f ⊥ hf := fun {Z} f hf ↦ by
        refine ((map_comp_apply A _ _ _).symm.trans ?_).trans
          (glueStep4Base_face φ T A w cT cA hw γ ψ u g₀ ha₀ (h ≫ f) hf)
        exact map_eq_of_hom_eq A (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) _
      have hcc := cA.comp_congr hγc hφc
        (u₁ := (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀).restrict h)
        (u₂ := glueStep4Line φ T A w cT cA hw (γ.restrict h)
          ((productInterval D).facePresheaf.map h ψ) (u.restrict h)
          ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀')
        (a₁ := A.map ((constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤)).homBotRestrict h)
          (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
            (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀)))
        (a₂ := A.map (homRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) (𝟙 Y))
          (glueStep2Comp φ T A w cT cA (γ.restrict h) ((productInterval D).facePresheaf.map h ψ)
            (u.restrict h) ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀'))
        (PartialLine.heq_of_atI_heq hγc hφc fun {Z} f j h₁ h₂ ↦ by
          have heqE := congrArg (fun p : CtxPath (productInterval D) Γ Y ↦ p.elem f j) hγc
          refine heq_of_map_eqToHom A heqE ?_
          classical
          rw [PartialLine.restrict_atI]
          dsimp only [glueStep4Line]
          by_cases hf₁' : ((productInterval D).faceSieve
              (φ.eval ((γ.restrict h).elem (𝟙 Y) ⊤))).arrows f.unop
          · have hf₁ : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows
                (h ≫ f).unop := faceSieve_pullback_mem φ (γ.homTopRestrict h) f hf₁'
            simp only [hf₁, hf₁', ↓reduceDIte]
            have heq_hom : eqToHom heqE = homRestrictShift (γ.homTopRestrict h) f :=
              Functor.Elements.Hom.ext (by rw [el_eqToHom_hom heqE]; rfl)
            rw [heq_hom]
            exact (glueStep3_restrict_both φ T A w cT cA hw γ ψ u g₀ ha₀ h f hf₁').2 (dmRev j)
          · have hf₁ : ¬((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows
                (h ≫ f).unop := by
              intro hc; apply hf₁'
              have hnat : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).pullback
                    (γ.homTopRestrict h).hom.unop =
                  (productInterval D).faceSieve (φ.eval ((γ.restrict h).elem (𝟙 Y) ⊤)) :=
                congrArg Subtype.val (φ.naturality (γ.homTopRestrict h))
              rw [← hnat]; exact hc
            simp only [hf₁, hf₁', ↓reduceDIte]
            refine (?_ : _ = A.map (homRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f)
                (A.map (γ.homTopRestrict h) (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))).trans
              (congrArg (A.map (homRestrict ((γ.restrict h).elem (𝟙 Y) ⊤) f)) hstep2_nat)
            refine ((map_comp_apply A _ _ _).symm.trans ?_).trans (map_comp_apply A _ _ _)
            exact map_eq_of_hom_eq A (by
              change (h ≫ f) ≫ (eqToHom heqE).hom = h ≫ f
              rw [el_eqToHom_hom heqE]; simp) _)
        (by
          have heqB := congrArg (fun p : CtxPath (productInterval D) Γ Y ↦ p.elem (𝟙 Y) ⊥) hγc
          refine heq_of_map_eqToHom A heqB ?_
          rw [← hstep2_nat]
          refine ((map_comp_apply A _ _ _).symm.trans
            ((map_comp_apply A _ _ _).symm.trans ?_)).trans
            (map_comp_apply A _ _ _)
          exact map_eq_of_hom_eq A (by
            change 𝟙 X ≫ h ≫ (eqToHom heqB).hom = h ≫ 𝟙 Y
            rw [el_eqToHom_hom heqB]; simp) _)
        hba₁ (glueStep4Base_face φ T A w cT cA hw (γ.restrict h)
          ((productInterval D).facePresheaf.map h ψ) (u.restrict h)
          ((gluePrimeTy φ T A w).map (γ.homBotRestrict h) g₀) ha₀')
      have heqT := congrArg (fun p : CtxPath (productInterval D) Γ Y ↦ p.elem (𝟙 Y) ⊤) hγc
      have hstep : A.map (γ.homTopRestrict h) (A.map (homRestrictIdInv (γ.elem (𝟙 X) ⊤))
            (cA.comp (constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤))
              (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ)
              (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀)
              (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
                (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))
              (glueStep4Base_face φ T A w cT cA hw γ ψ u g₀ ha₀))) =
          A.map (homRestrictIdInv ((γ.restrict h).elem (𝟙 Y) ⊤))
            (A.map (eqToHom heqT)
              (A.map ((constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤)).homTopRestrict h)
                (cA.comp (constCtxPath (productInterval D) (γ.elem (𝟙 X) ⊤))
                  (faceSup D (φ.eval (γ.elem (𝟙 X) ⊤)) ψ)
                  (glueStep4Line φ T A w cT cA hw γ ψ u g₀ ha₀)
                  (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
                    (glueStep2Comp φ T A w cT cA γ ψ u g₀ ha₀))
                  (glueStep4Base_face φ T A w cT cA hw γ ψ u g₀ ha₀)))) := by
        refine (map_comp_apply A _ _ _).symm.trans ((?_ : _ = _).trans
          ((map_comp_apply A _ _ _).trans (congrArg (A.map _) (map_comp_apply A _ _ _))))
        exact map_eq_of_hom_eq A (by
          change 𝟙 X ≫ h = (h ≫ (eqToHom heqT).hom) ≫ 𝟙 Y
          rw [el_eqToHom_hom heqT]; simp) _
      refine hstep.trans ?_
      refine (congrArg (fun x ↦ A.map (homRestrictIdInv ((γ.restrict h).elem (𝟙 Y) ⊤))
          (A.map (eqToHom heqT) x)) hcn).trans ?_
      exact congrArg (A.map (homRestrictIdInv ((γ.restrict h).elem (𝟙 Y) ⊤)))
        (map_eqToHom_eq_of_heq A heqT hcc)
    · apply PartialFaceElem.ext
      funext Z f hf₁'
      exact (glueStep3_restrict_both φ T A w cT cA hw γ ψ u g₀ ha₀ h f hf₁').1

/-- Kan composition structure on the strictified glueing type `Glue [φ ↦ (T, w)] A` in
`widehat(Cube × D)` (Section 3.2, lines 917–918). -/
noncomputable def glueCompStruct
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w) :
    CompStruct (productInterval D) Γ (glueTy φ T A w) :=
  transportCompStruct (glueTyIsoGluePrime φ T A w).symm
    (gluePrimeCompStruct φ T A w cT cA hw)

/-- Strict restriction law: over `[φ]`, `glueCompStruct` agrees strictly with `cT`. -/
theorem substCompStruct_glueCompStruct_eq
    (cT : CompStruct (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) T)
    (cA : CompStruct (productInterval D) Γ A)
    (hw : IsEquivMap (productInterval D) w) :
    HEq (substCompStruct (projCtx Γ (isTrueTy.{u, v, w, 0} φ))
        (glueCompStruct φ T A w cT cA hw)) cT := by
  have hty := substTy_glueTy_eq φ T A w
  have hstep : ∀ {F₁ F₂ : PshTy (extCtx Γ (isTrueTy.{u, v, w, 0} φ))} (hF : F₁ = F₂)
      (c₁ : CompStruct (productInterval D) _ F₁) (c₂ : CompStruct (productInterval D) _ F₂),
      (∀ {X : (Cube × D)ᵒᵖ}
          (γT : CtxPath (productInterval D) (extCtx Γ (isTrueTy.{u, v, w, 0} φ)) X)
          (ψ : (productInterval D).facePresheaf.obj X)
          (u : PartialLine (productInterval D) F₁ γT ψ) (t₀ : F₁.obj (γT.elem (𝟙 X) ⊥))
          (ht₀ : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
            (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
            F₁.map (γT.homBot f) t₀ = u.atI f ⊥ hf),
          HEq (c₁.comp γT ψ u t₀ ht₀)
            (c₂.comp γT ψ (cast (by rw [hF]) u) (cast (by rw [hF]) t₀) (by cases hF; exact ht₀))) →
      HEq c₁ c₂ := by
    rintro F₁ _ rfl c₁ c₂ hcomp
    exact heq_of_eq (CompStruct.ext (funext fun X ↦ funext fun γT ↦ funext fun ψ ↦
      funext fun u ↦ funext fun t₀ ↦ funext fun ht₀ ↦ eq_of_heq (hcomp γT ψ u t₀ ht₀)))
  refine hstep hty _ cT fun {X} γT ψ u t₀ ht₀ ↦ ?_
  let γ := γT.postcomp (projCtx Γ (isTrueTy.{u, v, w, 0} φ))
  have hδ : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows (𝟙 X).unop :=
    forallAlongPath_eq_top_of_path_in_face φ γT
  have hφ1 : ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).arrows (𝟙 X).unop := by
    change ((productInterval D).faceSieve
      (φ.eval ((projCtx Γ (isTrueTy.{u, v, w, 0} φ)).mapElements.obj (γT.elem (𝟙 X) ⊤)))).arrows
      (𝟙 X).unop
    rw [faceProj_isTop φ (γT.elem (𝟙 X) ⊤)]; trivial
  let uG : PartialLine (productInterval D) (gluePrimeTy φ T A w) γ ψ :=
    { atI := fun f r hf ↦ (glueTyIsoGluePrime φ T A w).hom.app (γ.elem f r) (u.atI f r hf)
      natural := fun f g r hf ↦ by
        rw [← u.natural f g r hf]
        exact (NatTrans.naturality_apply (glueTyIsoGluePrime φ T A w).hom (γ.homComp f g r)
          (u.atI f r hf)).symm }
  let g₀G : (gluePrimeTy φ T A w).obj (γ.elem (𝟙 X) ⊥) :=
    (glueTyIsoGluePrime φ T A w).hom.app (γ.elem (𝟙 X) ⊥) t₀
  let ha₀G : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
    (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
      (gluePrimeTy φ T A w).map (γ.homBot f) g₀G = uG.atI f ⊥ hf := fun f hf ↦ by
    dsimp only [uG, g₀G]
    rw [← ht₀ f hf]
    exact (NatTrans.naturality_apply (glueTyIsoGluePrime φ T A w).hom (γ.homBot f) t₀).symm
  rw [substCompStruct_comp]
  dsimp only [glueCompStruct]
  have htr : (transportCompStruct (glueTyIsoGluePrime φ T A w).symm
        (gluePrimeCompStruct φ T A w cT cA hw)).comp γ ψ
        { atI := u.atI, natural := u.natural } t₀ ht₀ =
      (glueTyIsoGluePrime φ T A w).inv.app (γ.elem (𝟙 X) ⊤)
        ((gluePrimeCompStruct φ T A w cT cA hw).comp γ ψ uG g₀G ha₀G) :=
    transportCompStruct_comp (glueTyIsoGluePrime φ T A w).symm
      (gluePrimeCompStruct φ T A w cT cA hw) γ ψ
      { atI := u.atI, natural := u.natural } t₀ ht₀
  refine (heq_of_eq htr).trans ?_
  refine (glueTyIsoGluePrime_inv_on_face φ T A w (γT.elem (𝟙 X) ⊤) _).trans (heq_of_eq ?_)
  refine (gluePrimeIsoOfIsTrue_inv_apply φ T A w (γT.elem (𝟙 X) ⊤) _).trans ?_
  dsimp only [gluePrimeCompStruct]
  have hmem_χ : ((productInterval D).faceSieve
      ((productInterval D).facePresheaf.map (𝟙 X) (faceSup D ψ (forallAlongPath φ γ)))).arrows
      (𝟙 X).unop := Or.inr (by
    change ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows (𝟙 X ≫ 𝟙 X).unop
    rw [Category.id_comp]; exact hδ)
  have hpf := hw.preimage_face
    (e := faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X) hφ1))
    (toSubstA φ A (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X) hφ1)
      (A.map (homRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
        (glueStep2Comp φ T A w cT cA γ ψ uG g₀G ha₀G)))
    ((productInterval D).facePresheaf.map (𝟙 X) (faceSup D ψ (forallAlongPath φ γ)))
    (glueStep3Part φ T A w cT γ ψ uG g₀G ha₀G (𝟙 X) hφ1)
    (glueStep3Path φ T A w cT cA γ ψ uG g₀G ha₀G (𝟙 X) hφ1) (𝟙 X) hmem_χ
  let mR : elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X) hφ1)) (𝟙 X) ⟶
      γT.elem (𝟙 X) ⊤ :=
    faceTrueHom φ (elHom (𝟙 X) (by
      change Γ.map (𝟙 X) (Γ.map (𝟙 X) (Γ.map (𝟙 X) (γT.atI (𝟙 X) ⊤).1)) = (γT.atI (𝟙 X) ⊤).1
      rw [map_id_apply, map_id_apply, map_id_apply]))
      (faceProj_isTop φ (elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
        (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X) hφ1)) (𝟙 X)))
      (faceProj_isTop φ (γT.elem (𝟙 X) ⊤))
  refine (map_eq_of_hom_eq T (m₂ :=
    homRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
      (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X) hφ1)) (𝟙 X) ≫ mR)
    (by change 𝟙 X = 𝟙 X ≫ 𝟙 X; simp) _).trans ?_
  refine (map_comp_apply T _ _ _).trans ?_
  refine (congrArg (T.map mR) hpf).trans ?_
  have hcast_u : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y) (r : (productInterval D).carrier.obj Y)
      (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
      uG.atI f r hf =
        (gluePrimeIsoOfIsTrue φ T A w).hom.app (γT.elem f r)
          ((cast (by rw [hty]) u : PartialLine (productInterval D) T γT ψ).atI f r hf) := by
    intro Y f r hf
    have h1 := glueTyIsoGluePrime_hom_on_face φ T A w (γT.elem f r) (u.atI f r hf)
    refine h1.trans (congrArg ((gluePrimeIsoOfIsTrue φ T A w).hom.app (γT.elem f r)) ?_)
    have hc : ∀ {F₁ F₂ : PshTy (extCtx Γ (isTrueTy.{u, v, w, 0} φ))} (hF : F₁ = F₂)
        (ul : PartialLine (productInterval D) F₁ γT ψ),
        cast (congrArg (fun F : PshTy _ ↦ F.obj (γT.elem f r)) hF) (ul.atI f r hf) =
          (cast (by rw [hF]) ul : PartialLine (productInterval D) F₂ γT ψ).atI f r hf := by
      rintro F₁ _ rfl ul; rfl
    exact hc hty u
  have hcast_t0 : g₀G =
      (gluePrimeIsoOfIsTrue φ T A w).hom.app (γT.elem (𝟙 X) ⊥) (cast (by rw [hty]) t₀) := by
    have h1 := glueTyIsoGluePrime_hom_on_face φ T A w (γT.elem (𝟙 X) ⊥) t₀
    refine h1.trans (congrArg ((gluePrimeIsoOfIsTrue φ T A w).hom.app (γT.elem (𝟙 X) ⊥)) ?_)
    have hc : ∀ {F₁ F₂ : PshTy (extCtx Γ (isTrueTy.{u, v, w, 0} φ))} (hF : F₁ = F₂)
        (x : F₁.obj (γT.elem (𝟙 X) ⊥)),
        cast (congrArg (fun F : PshTy _ ↦ F.obj (γT.elem (𝟙 X) ⊥)) hF) x =
          (cast (by rw [hF]) x : F₂.obj (γT.elem (𝟙 X) ⊥)) := by
      rintro F₁ _ rfl x; rfl
    exact hc hty t₀
  have hcast_ht0 : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
      (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
      T.map (γT.homBot f) (cast (by rw [hty]) t₀) =
        (cast (by rw [hty]) u : PartialLine (productInterval D) T γT ψ).atI f ⊥ hf := by
    have aux : ∀ {F₁ F₂ : PshTy (extCtx Γ (isTrueTy.{u, v, w, 0} φ))} (hF : F₁ = F₂)
        (u' : PartialLine (productInterval D) F₁ γT ψ) (t' : F₁.obj (γT.elem (𝟙 X) ⊥))
        (ht' : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
          (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
          F₁.map (γT.homBot f) t' = u'.atI f ⊥ hf)
        {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
        (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
        F₂.map (γT.homBot f) (cast (by rw [hF]) t') =
          (cast (by rw [hF]) u' : PartialLine (productInterval D) F₂ γT ψ).atI f ⊥ hf := by
      rintro F₁ _ rfl u' t' ht' Y f hf; exact ht' f hf
    exact fun {Y} f hf ↦ aux hty u t₀ ht₀ f hf
  by_cases hψ : ((productInterval D).faceSieve ψ).arrows (𝟙 X ≫ 𝟙 X).unop
  · have htop11 : (productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X ≫ 𝟙 X) ⊤)) = ⊤ := by
      have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X ≫ 𝟙 X) = γ.elem (𝟙 X ≫ 𝟙 X) ⊤ :=
        el_ext_rfl (by
          rw [γ.natural (𝟙 X) (𝟙 X ≫ 𝟙 X) ⊤, Category.id_comp, (productInterval D).map_top])
      rw [← hm]
      exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X ≫ 𝟙 X)
        (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hφ1
          (𝟙 X).unop)
    rw [glueStep3Part_val_psi φ T A w cT γ ψ uG g₀G ha₀G (𝟙 X) hφ1 (𝟙 X) hmem_χ hψ
      (by rw [htop11]; trivial)]
    have hψ1 : ((productInterval D).faceSieve ψ).arrows (𝟙 X).unop := by simpa using hψ
    have hcf := cT.comp_face γT ψ (cast (by rw [hty]) u) (cast (by rw [hty]) t₀)
      hcast_ht0 (𝟙 X) hψ1
    have hidm : γT.homTop (𝟙 X) = 𝟙 _ := Functor.Elements.Hom.ext rfl
    rw [hidm, map_id_apply] at hcf
    rw [hcf]
    have hcast2 : ∀ (q₁ q₂ : X ⟶ X) (hq : q₁ = q₂)
        (h₁ : ((productInterval D).faceSieve ψ).arrows q₁.unop)
        (h₂ : ((productInterval D).faceSieve ψ).arrows q₂.unop)
        (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ ⊤)) = ⊤)
        (m₁ : faceTrueEl φ (elemRestrict (γ.elem q₁ ⊤) (𝟙 X))
          (faceSieve_restrict_eq_top φ _ (𝟙 X) (by rw [ht₁]; trivial)) ⟶ γT.elem q₂ ⊤)
        (hm : m₁.hom = 𝟙 X),
        T.map m₁ ((uG.atI q₁ ⊤ h₁).part.val (𝟙 X) (by rw [ht₁]; trivial)) =
          (cast (by rw [hty]) u : PartialLine (productInterval D) T γT ψ).atI q₂ ⊤ h₂ := by
      rintro q₁ _ rfl h₁ _ ht₁ m₁ hm
      have hpart : (uG.atI q₁ ⊤ h₁).part.val (𝟙 X) (by rw [ht₁]; trivial) =
          T.map (faceTrueHom φ (homRestrict (γ.elem q₁ ⊤) (𝟙 X))
            (faceProj_isTop φ (γT.elem q₁ ⊤)) _)
            ((cast (by rw [hty]) u : PartialLine (productInterval D) T γT ψ).atI q₁ ⊤ h₁) :=
        (congrArg (fun g : GluePrimeElem φ T A w (γ.elem q₁ ⊤) ↦
            g.part.val (𝟙 X) (by rw [ht₁]; trivial)) (hcast_u q₁ ⊤ h₁)).trans
          (gluePrimeIsoOfIsTrue_hom_part φ T A w (γT.elem q₁ ⊤) _ (𝟙 X) _)
      rw [hpart]
      refine (map_comp_apply T _ _ _).symm.trans ?_
      exact (map_eq_of_hom_eq T (m₂ := 𝟙 _) (by
        change 𝟙 X ≫ m₁.hom = 𝟙 X; rw [hm]; simp) _).trans (map_id_apply T _)
    refine (map_comp_apply T _ _ _).symm.trans ?_
    exact hcast2 (𝟙 X ≫ 𝟙 X) (𝟙 X) (Category.id_comp _) hψ hψ1
      (by
        have hm : elemRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X ≫ 𝟙 X) = γ.elem (𝟙 X ≫ 𝟙 X) ⊤ :=
          el_ext_rfl (by
            rw [γ.natural (𝟙 X) (𝟙 X ≫ 𝟙 X) ⊤, Category.id_comp, (productInterval D).map_top])
        rw [← hm]
        exact faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X ≫ 𝟙 X)
          (((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊤))).downward_closed hφ1
            (𝟙 X).unop))
      _ (by change 𝟙 X ≫ 𝟙 X = 𝟙 X; simp)
  · rw [glueStep3Part_val_delta φ T A w cT γ ψ uG g₀G ha₀G (𝟙 X) hφ1 (𝟙 X) hmem_χ hψ]
    have hδ11 : ((productInterval D).faceSieve (forallAlongPath φ γ)).arrows (𝟙 X ≫ 𝟙 X).unop := by
      rw [Category.id_comp]; exact hδ
    have hγeq : glueStep1Path φ γ (𝟙 X ≫ 𝟙 X) hδ11 = γT := by
      apply CtxPath.ext; funext Y f r
      exact extPair_isTrue_ext φ (by simp [γ, CtxPath.postcomp_atI]; rfl) _ _
    have hψeq : (productInterval D).facePresheaf.map (𝟙 X ≫ 𝟙 X) ψ = ψ := by
      rw [Category.id_comp, map_id_apply]
    have hcc := cT.comp_congr hγeq hψeq
      (u₁ := glueStep1Line φ T A w γ ψ uG (𝟙 X ≫ 𝟙 X) hδ11)
      (u₂ := cast (by rw [hty]) u)
      (a₁ := glueStep1Base φ T A w γ g₀G (𝟙 X ≫ 𝟙 X) hδ11)
      (a₂ := cast (by rw [hty]) t₀)
      (PartialLine.heq_of_atI_heq hγeq hψeq fun {Y} f r h₁ h₂ ↦ by
        rw [glueStep1Line_atI]
        have hcast2 : ∀ (q₁ q₂ : X ⟶ Y) (hq : q₁ = q₂)
            (h₁' : ((productInterval D).faceSieve ψ).arrows q₁.unop)
            (h₂' : ((productInterval D).faceSieve ψ).arrows q₂.unop)
            (ht₁ : (productInterval D).faceSieve (φ.eval (γ.elem q₁ r)) = ⊤),
            HEq (T.map (faceTrueHom φ (homRestrictIdInv (γ.elem q₁ r)) _ ht₁)
                ((uG.atI q₁ r h₁').part.val (𝟙 Y) (by rw [ht₁]; trivial)))
              ((cast (by rw [hty]) u : PartialLine (productInterval D) T γT ψ).atI q₂ r h₂') := by
          rintro q₁ _ rfl h₁' _ ht₁
          have hpart : (uG.atI q₁ r h₁').part.val (𝟙 Y) (by rw [ht₁]; trivial) =
              T.map (faceTrueHom φ (homRestrict (γ.elem q₁ r) (𝟙 Y))
                (faceProj_isTop φ (γT.elem q₁ r)) _)
                ((cast (by rw [hty]) u : PartialLine (productInterval D) T γT ψ).atI q₁ r h₁') :=
            (congrArg (fun g : GluePrimeElem φ T A w (γ.elem q₁ r) ↦
                g.part.val (𝟙 Y) (by rw [ht₁]; trivial)) (hcast_u q₁ r h₁')).trans
              (gluePrimeIsoOfIsTrue_hom_part φ T A w (γT.elem q₁ r) _ (𝟙 Y) _)
          rw [hpart]
          apply heq_of_eq
          refine (map_comp_apply T _ _ _).symm.trans ?_
          exact (map_eq_of_hom_eq T (m₂ := 𝟙 _) (by change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y; simp) _).trans
            (map_id_apply T _)
        exact hcast2 ((𝟙 X ≫ 𝟙 X) ≫ f) f (by simp) _ h₂ _)
      (by
        have heqB := congrArg (fun p : CtxPath (productInterval D) _ X ↦ p.elem (𝟙 X) ⊥) hγeq
        refine heq_of_map_eqToHom T heqB ?_
        rw [glueStep1Base_eq]
        have hbot_mem :
            ((productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥))).arrows (𝟙 X ≫ 𝟙 X).unop := by
          have htop : (productInterval D).faceSieve (φ.eval (γ.elem (𝟙 X) ⊥)) = ⊤ :=
            faceProj_isTop φ (γT.elem (𝟙 X) ⊥)
          rw [htop]; trivial
        have hpart0 : g₀G.part.val (𝟙 X ≫ 𝟙 X) hbot_mem =
            T.map (faceTrueHom φ (homRestrict (γ.elem (𝟙 X) ⊥) (𝟙 X ≫ 𝟙 X))
              (faceProj_isTop φ (γT.elem (𝟙 X) ⊥))
              (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊥) (𝟙 X ≫ 𝟙 X) hbot_mem))
              (cast (by rw [hty]) t₀ : T.obj (γT.elem (𝟙 X) ⊥)) :=
          (congrArg (fun g : GluePrimeElem φ T A w (γ.elem (𝟙 X) ⊥) ↦
              g.part.val (𝟙 X ≫ 𝟙 X) hbot_mem) hcast_t0).trans
            (gluePrimeIsoOfIsTrue_hom_part φ T A w (γT.elem (𝟙 X) ⊥)
              (cast (by rw [hty]) t₀ : T.obj (γT.elem (𝟙 X) ⊥)) (𝟙 X ≫ 𝟙 X) hbot_mem)
        rw [hpart0]
        refine (map_comp_apply T _ _ _).symm.trans ((map_comp_apply T _ _ _).symm.trans ?_)
        exact (map_eq_of_hom_eq T (m₂ := 𝟙 _) (by
          change (𝟙 X ≫ 𝟙 X) ≫ 𝟙 X ≫ (eqToHom heqB).hom = 𝟙 X
          rw [el_eqToHom_hom heqB]; simp) _).trans (map_id_apply T _))
      (glueStep1Base_face φ T A w γ ψ uG g₀G ha₀G (𝟙 X ≫ 𝟙 X) hδ11)
      hcast_ht0
    have heqT := congrArg (fun p : CtxPath (productInterval D) _ X ↦ p.elem (𝟙 X) ⊤) hγeq
    rw [glueStep1Comp_eq]
    have hcomp_id : T.map (faceTrueHom φ (elHom (𝟙 X) (by
            change Γ.map (𝟙 X) (Γ.map (𝟙 X) (Γ.map (𝟙 X) (γT.atI (𝟙 X) ⊤).1)) = (γT.atI (𝟙 X) ⊤).1
            rw [map_id_apply, map_id_apply, map_id_apply]))
          (faceProj_isTop φ (elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
            (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X) hφ1)) (𝟙 X)))
          (faceProj_isTop φ (γT.elem (𝟙 X) ⊤)))
          (T.map (faceTrueHom φ (elHom (𝟙 X) (by
              change Γ.map (𝟙 X) (γ.atI ((𝟙 X ≫ 𝟙 X) ≫ 𝟙 X) ⊤) =
                Γ.map (𝟙 X) (Γ.map (𝟙 X) (γT.atI (𝟙 X) ⊤).1)
              rw [map_id_apply, map_id_apply, map_id_apply, Category.comp_id, Category.id_comp]
              rfl))
            (forallAlongPath_mem_eval_top φ γ ((𝟙 X ≫ 𝟙 X) ≫ 𝟙 X)
              (((productInterval D).faceSieve (forallAlongPath φ γ)).downward_closed hδ11
                (𝟙 X).unop) ⊤)
            (faceProj_isTop φ (elemRestrict (faceTrueEl φ (elemRestrict (γ.elem (𝟙 X) ⊤) (𝟙 X))
              (faceSieve_restrict_eq_top φ (γ.elem (𝟙 X) ⊤) (𝟙 X) hφ1)) (𝟙 X))))
            (cT.comp (glueStep1Path φ γ (𝟙 X ≫ 𝟙 X) hδ11)
              ((productInterval D).facePresheaf.map (𝟙 X ≫ 𝟙 X) ψ)
              (glueStep1Line φ T A w γ ψ uG (𝟙 X ≫ 𝟙 X) hδ11)
              (glueStep1Base φ T A w γ g₀G (𝟙 X ≫ 𝟙 X) hδ11)
              (glueStep1Base_face φ T A w γ ψ uG g₀G ha₀G (𝟙 X ≫ 𝟙 X) hδ11))) =
        T.map (eqToHom heqT) (cT.comp (glueStep1Path φ γ (𝟙 X ≫ 𝟙 X) hδ11)
          ((productInterval D).facePresheaf.map (𝟙 X ≫ 𝟙 X) ψ)
          (glueStep1Line φ T A w γ ψ uG (𝟙 X ≫ 𝟙 X) hδ11)
          (glueStep1Base φ T A w γ g₀G (𝟙 X ≫ 𝟙 X) hδ11)
          (glueStep1Base_face φ T A w γ ψ uG g₀G ha₀G (𝟙 X ≫ 𝟙 X) hδ11)) := by
      refine (map_comp_apply T _ _ _).symm.trans ?_
      exact map_eq_of_hom_eq T (by
        change 𝟙 X ≫ 𝟙 X = (eqToHom heqT).hom; rw [el_eqToHom_hom heqT]; simp) _
    exact hcomp_id.trans (map_eqToHom_eq_of_heq T heqT hcc)

end GlueSteps34

end Papers.arxiv_1606_05223
