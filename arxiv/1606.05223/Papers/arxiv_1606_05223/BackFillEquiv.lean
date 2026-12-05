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

public import Papers.arxiv_1606_05223.BackFillSteps

/-!
# Equivalence Structure for Backward Kan Transport (Step 3)

This module completes Step 3 of the Cohen et al. (2016, §7.1) proof that backward Kan transport
`backFillTransport hI cE : E[1/i] ⟶ E[0/i]` is a cubical equivalence (`backFillEquiv`), building
on `BackFillSteps.lean`.

## Main results

- `backFillEquiv`: cubical equivalence structure `IsEquivMap I (backFillTransport hI cE)`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory

universe u v w w₁

section BackFillEquiv

variable {B : Type u} [Category.{v} B]

/-- Local De Morgan algebra instance on the internal interval `I` for `backFillEquiv`. -/
local instance instDMBackFill3 (I : InternalDeMorganAlgebra B) (X : Bᵒᵖ) :
    DeMorganAlgebra (I.carrier.obj X) :=
  I.algebra X

private local instance instDMIntervalObj (I : InternalDeMorganAlgebra B)
    (Γ : PshCtx.{u, v, max u v w} B) (e : Γ.Elements) :
    DeMorganAlgebra ((intervalTy I Γ).obj e) :=
  I.algebra e.obj

/-! #### Step 3: Composing Along `(intervalCtxPath I (elemRestrict e f)).rev` for `path` -/

section BFStep3

variable {I : InternalDeMorganAlgebra B} (hI : I.IsDisjunctive)
  {Γ : PshCtx.{u, v, max u v w} B} {E : PshTy.{u, v, max u v w, w₁} (extCtx Γ (intervalTy I Γ))}
  (cE : CompStruct I (extCtx Γ (intervalTy I Γ)) E)

private theorem bf3_overlap_zero (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z)
    (hχ : (I.faceSieve χ).arrows (f ≫ g).unop) (s : I.carrier.obj Z) :
    E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (dmRev s))) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]) :
        (bf1Path e (f ≫ g) (dmRev s)).elem (𝟙 Z) ⊥ ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (bf1Val hI cE e a χ t p (f ≫ g) hχ (dmRev s) (𝟙 Z) ⊥) =
    E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
            (I.carrier.map (𝟙 Z) (dmRev s)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
        (intervalCtxPath I e).elem (f ≫ g) (dmRev s) ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (backFill hI cE (intervalCtxPath I e)
        (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) (f ≫ g) (dmRev s)) := by
  have hbot := bf1Val_bot hI cE e a χ t p (f ≫ g) hχ (dmRev s)
  have hcast : E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (dmRev s))) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]) :
        (bf1Path e (f ≫ g) (dmRev s)).elem (𝟙 Z) ⊥ ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (bf1Val hI cE e a χ t p (f ≫ g) hχ (dmRev s) (𝟙 Z) ⊥) =
    E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
            (I.carrier.map (𝟙 Z) (dmRev s)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
        (intervalCtxPath I e).elem (f ≫ g) (dmRev s) ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (dmRev s))) =
          extPair (intervalTy I Γ) (Γ.map (f ≫ g) e.val) (dmRev s)
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply]) :
        (bf1Path e (f ≫ g) (dmRev s)).elem (𝟙 Z) ⊥ ⟶
          (intervalCtxPath I e).elem (f ≫ g) (dmRev s))
      (bf1Val hI cE e a χ t p (f ≫ g) hχ (dmRev s) (𝟙 Z) ⊥)) := by
    rw [← map_comp_apply E]
    exact map_eq_of_hom_eq E (by simp) _
  rw [hcast, hbot]
  have hbr := backFill_restrict hI cE (intervalCtxPath I e)
    (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) (f ≫ g) (𝟙 Z) (dmRev s)
  have hγi : (intervalCtxPath I e).restrict (f ≫ g) =
      intervalCtxPath I (elemRestrict e (f ≫ g)) :=
    intervalCtxPath_restrict (I := I) (homRestrict e (f ≫ g))
  have heq : HEq
      (backFill hI cE (intervalCtxPath I (elemRestrict e (f ≫ g)))
        (E.map (topToPath (elemRestrict e (f ≫ g))) (t.val (f ≫ g) hχ)) (𝟙 Z) (dmRev s))
      (backFill hI cE ((intervalCtxPath I e).restrict (f ≫ g))
        (E.map ((intervalCtxPath I e).homTopRestrict (f ≫ g))
          (E.map (topToPath e) (bf2Preimage hI cE e a χ t p))) (𝟙 Z) (dmRev s)) := by
    have hstep : ∀ (γ₁ γ₂ : CtxPath I (extCtx Γ (intervalTy I Γ)) Z) (hγ' : γ₁ = γ₂)
        (x₁ : E.obj (γ₁.elem (𝟙 Z) ⊤)) (x₂ : E.obj (γ₂.elem (𝟙 Z) ⊤)) (hx : HEq x₁ x₂),
        HEq (backFill hI cE γ₁ x₁ (𝟙 Z) (dmRev s)) (backFill hI cE γ₂ x₂ (𝟙 Z) (dmRev s)) := by
      rintro γ₁ _ rfl x₁ _ rfl; rfl
    refine hstep _ _ hγi.symm _ _ ?_
    have heqT := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) ⊤) hγi.symm
    refine heq_of_map_eqToHom E heqT ?_
    rw [← bf2Preimage_face hI cE e a χ t p (f ≫ g) hχ]
    refine ((map_comp_apply E _ _ _).symm.trans
      ((map_comp_apply E _ _ _).symm.trans ?_)).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by
      change (f ≫ g) ≫ 𝟙 Z ≫ (eqToHom heqT).hom = 𝟙 e.obj ≫ (f ≫ g)
      rw [el_eqToHom_hom heqT]; simp) _
  have hheq : E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
            (I.carrier.map (𝟙 Z) (dmRev s)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
        (intervalCtxPath I e).elem (f ≫ g) (dmRev s) ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (dmRev s)) =
          extPair (intervalTy I Γ) (Γ.map (f ≫ g) e.val) (dmRev s)
        rw [map_id_apply, map_id_apply, map_id_apply]) :
        (intervalCtxPath I (elemRestrict e (f ≫ g))).elem (𝟙 Z) (dmRev s) ⟶
          (intervalCtxPath I e).elem (f ≫ g) (dmRev s))
      (backFill hI cE (intervalCtxPath I (elemRestrict e (f ≫ g)))
        (E.map (topToPath (elemRestrict e (f ≫ g))) (t.val (f ≫ g) hχ)) (𝟙 Z) (dmRev s))) =
    E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map ((f ≫ g) ≫ 𝟙 Z) e.val))
            (I.carrier.map (𝟙 Z) (dmRev s)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, Category.comp_id, map_comp_apply Γ]) :
        ((intervalCtxPath I e).restrict (f ≫ g)).elem (𝟙 Z) (dmRev s) ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (backFill hI cE ((intervalCtxPath I e).restrict (f ≫ g))
        (E.map ((intervalCtxPath I e).homTopRestrict (f ≫ g))
          (E.map (topToPath e) (bf2Preimage hI cE e a χ t p))) (𝟙 Z) (dmRev s)) := by
    have heqS := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) (dmRev s)) hγi.symm
    rw [← map_comp_apply E]
    refine (?_ : _ = E.map (elHom (𝟙 Z) _) (E.map (eqToHom heqS) _)).trans
      (congrArg _ (map_eqToHom_eq_of_heq E heqS heq))
    refine (?_ : _ = _).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by
      change 𝟙 Z ≫ 𝟙 Z = (eqToHom heqS).hom ≫ 𝟙 Z; rw [el_eqToHom_hom heqS]; simp) _
  rw [hheq, ← hbr]
  have he2 : ∀ (k₁ k₂ : e.obj ⟶ Z) (hk : k₁ = k₂)
      (m₁ : (intervalCtxPath I e).elem k₁ (dmRev s) ⟶
        ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (m₂ : (intervalCtxPath I e).elem k₂ (dmRev s) ⟶
        ((intervalCtxPath I (elemRestrict e f)).rev).elem g s) (hm : m₁.hom = m₂.hom),
      E.map m₁ (backFill hI cE (intervalCtxPath I e)
        (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) k₁ (dmRev s)) =
      E.map m₂ (backFill hI cE (intervalCtxPath I e)
        (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) k₂ (dmRev s)) := by
    rintro k₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
  exact he2 ((f ≫ g) ≫ 𝟙 Z) (f ≫ g) (Category.comp_id (f ≫ g)) _ _ rfl

private theorem bf3_overlap_one (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (g : Y ⟶ Z)
    (hχ : (I.faceSieve χ).arrows (f ≫ g).unop) (s : I.carrier.obj Z) :
    E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (dmRev s))) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]) :
        (bf1Path e (f ≫ g) (dmRev s)).elem (𝟙 Z) ⊤ ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (bf1Val hI cE e a χ t p (f ≫ g) hχ (dmRev s) (𝟙 Z) ⊤) =
    E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
            (I.carrier.map (𝟙 Z) (dmRev s)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
        (intervalCtxPath I e).elem (f ≫ g) (dmRev s) ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g s)
      (bf2Val hI cE e a χ t p (f ≫ g) (dmRev s)) := by
  rw [bf2Val_face hI cE e a χ t p (f ≫ g) (dmRev s) hχ]
  rw [← map_comp_apply E]
  exact map_eq_of_hom_eq E (by simp) _

private noncomputable def bf3Line (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (j : I.carrier.obj Y) :
    PartialLine I E ((intervalCtxPath I (elemRestrict e f)).rev) (pathCompFace hI χ f j) where
  atI {Z} g s hg := by
    classical
    by_cases hχ : (I.faceSieve χ).arrows (f ≫ g).unop
    · exact E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (dmRev s))) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
        rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]))
        (bf1Val hI cE e a χ t p (f ≫ g) hχ (dmRev s) (𝟙 Z) (I.carrier.map g j))
    · by_cases hj0 : I.carrier.map g (dmRev j) = (⊤ : I.carrier.obj Z)
      · exact E.map (elHom (𝟙 Z) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
              (I.carrier.map (𝟙 Z) (dmRev s)) =
            extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
          rw [map_id_apply, map_id_apply, map_comp_apply Γ]))
          (backFill hI cE (intervalCtxPath I e)
            (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) (f ≫ g) (dmRev s))
      · exact E.map (elHom (𝟙 Z) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
              (I.carrier.map (𝟙 Z) (dmRev s)) =
            extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
          rw [map_id_apply, map_id_apply, map_comp_apply Γ]))
          (bf2Val hI cE e a χ t p (f ≫ g) (dmRev s))
  natural {Z W} g k s hg := by
    classical
    by_cases hχ : (I.faceSieve χ).arrows (f ≫ g).unop
    · have hχ' : (I.faceSieve χ).arrows (f ≫ (g ≫ k)).unop := by
        rw [← Category.assoc]; exact (I.faceSieve χ).downward_closed hχ k.unop
      simp only [hχ, hχ', ↓reduceDIte]
      have hnat := bf1Val_natural hI cE e a χ t p (f ≫ g) k hχ (dmRev s) (I.carrier.map g j)
      have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
          (h₁ : (I.faceSieve χ).arrows q₁.unop) (h₂ : (I.faceSieve χ).arrows q₂.unop)
          (r₁ r₂ : I.carrier.obj W) (hr : r₁ = r₂)
          (j₁ j₂ : I.carrier.obj W) (hj : j₁ = j₂)
          (m₁ : (bf1Path e q₁ r₁).elem (𝟙 W) j₁ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
          (m₂ : (bf1Path e q₂ r₂).elem (𝟙 W) j₂ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
          (hm : m₁.hom = m₂.hom),
          E.map m₁ (bf1Val hI cE e a χ t p q₁ h₁ r₁ (𝟙 W) j₁) =
          E.map m₂ (bf1Val hI cE e a χ t p q₂ h₂ r₂ (𝟙 W) j₂) := by
        rintro q₁ _ rfl _ _ r₁ _ rfl j₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
      have h1 := he ((f ≫ g) ≫ k) (f ≫ (g ≫ k)) (Category.assoc f g k)
        ((I.faceSieve χ).downward_closed hχ k.unop) hχ'
        (I.carrier.map k (dmRev s)) (dmRev (I.carrier.map k s)) (I.map_dmRev k s)
        (I.carrier.map k (I.carrier.map g j)) (I.carrier.map (g ≫ k) j)
        (map_comp_apply I.carrier g k j).symm
        (elHom (𝟙 W) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map (𝟙 W) (Γ.map ((f ≫ g) ≫ k) e.val)))
              (I.carrier.map (𝟙 W) (I.carrier.map (𝟙 W) (I.carrier.map k (dmRev s)))) =
            extPair (intervalTy I Γ) (Γ.map (g ≫ k) (Γ.map f e.val)) (dmRev (I.carrier.map k s))
          rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, Category.assoc,
            map_comp_apply Γ, I.map_dmRev]))
        (elHom (𝟙 W) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map (𝟙 W) (Γ.map (f ≫ (g ≫ k)) e.val)))
              (I.carrier.map (𝟙 W) (I.carrier.map (𝟙 W) (dmRev (I.carrier.map k s)))) =
            extPair (intervalTy I Γ) (Γ.map (g ≫ k) (Γ.map f e.val)) (dmRev (I.carrier.map k s))
          rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ])) rfl
      rw [← hnat] at h1
      refine (?_ : _ = _).trans h1
      refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by simp [CtxPath.homComp_hom]) _
    · simp only [hχ, ↓reduceDIte]
      by_cases hj0 : I.carrier.map g (dmRev j) = (⊤ : I.carrier.obj Z)
      · have hj0' : I.carrier.map (g ≫ k) (dmRev j) = (⊤ : I.carrier.obj W) := by
          rw [map_comp_apply I.carrier, hj0, I.map_top]
        have hjbot' : I.carrier.map (g ≫ k) j = ⊥ :=
          bot_of_dmRev_eq_top (by rw [← I.map_dmRev (g ≫ k) j]; exact hj0')
        simp only [hj0, ↓reduceDIte]
        have hbn := backFill_natural hI cE (intervalCtxPath I e)
          (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) (f ≫ g) k (dmRev s)
        have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
            (r₁ r₂ : I.carrier.obj W) (hr : r₁ = r₂)
            (m₁ : (intervalCtxPath I e).elem q₁ r₁ ⟶
              ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
            (m₂ : (intervalCtxPath I e).elem q₂ r₂ ⟶
              ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
            (hm : m₁.hom = m₂.hom),
            E.map m₁ (backFill hI cE (intervalCtxPath I e)
              (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₁ r₁) =
            E.map m₂ (backFill hI cE (intervalCtxPath I e)
              (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₂ r₂) := by
          rintro q₁ _ rfl r₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
        have hstep : E.map (((intervalCtxPath I (elemRestrict e f)).rev).homComp g k s)
              (E.map (elHom (𝟙 Z) (by
                change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
                    (I.carrier.map (𝟙 Z) (dmRev s)) =
                  extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
                rw [map_id_apply, map_id_apply, map_comp_apply Γ]))
                (backFill hI cE (intervalCtxPath I e)
                  (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) (f ≫ g) (dmRev s))) =
            E.map (elHom (𝟙 W) (by
              change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map (f ≫ (g ≫ k)) e.val))
                  (I.carrier.map (𝟙 W) (dmRev (I.carrier.map k s))) =
                extPair (intervalTy I Γ) (Γ.map (g ≫ k) (Γ.map f e.val))
                  (dmRev (I.carrier.map k s))
              rw [map_id_apply, map_id_apply, map_comp_apply Γ]))
              (backFill hI cE (intervalCtxPath I e)
                (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) (f ≫ (g ≫ k))
                (dmRev (I.carrier.map k s))) := by
          have h1 := he ((f ≫ g) ≫ k) (f ≫ (g ≫ k)) (Category.assoc f g k)
            (I.carrier.map k (dmRev s)) (dmRev (I.carrier.map k s)) (I.map_dmRev k s)
            (elHom (𝟙 W) (by
              change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map ((f ≫ g) ≫ k) e.val))
                  (I.carrier.map (𝟙 W) (I.carrier.map k (dmRev s))) =
                extPair (intervalTy I Γ) (Γ.map (g ≫ k) (Γ.map f e.val))
                  (dmRev (I.carrier.map k s))
              rw [map_id_apply, map_id_apply, Category.assoc, map_comp_apply Γ, I.map_dmRev]))
            (elHom (𝟙 W) (by
              change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map (f ≫ (g ≫ k)) e.val))
                  (I.carrier.map (𝟙 W) (dmRev (I.carrier.map k s))) =
                extPair (intervalTy I Γ) (Γ.map (g ≫ k) (Γ.map f e.val))
                  (dmRev (I.carrier.map k s))
              rw [map_id_apply, map_id_apply, map_comp_apply Γ])) rfl
          rw [← hbn] at h1
          refine (?_ : _ = _).trans h1
          refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
          exact map_eq_of_hom_eq E (by simp [CtxPath.homComp_hom]) _
        by_cases hχ' : (I.faceSieve χ).arrows (f ≫ (g ≫ k)).unop
        · simp only [hχ', ↓reduceDIte]
          refine hstep.trans ((bf3_overlap_zero hI cE e a χ t p f (g ≫ k) hχ'
            (I.carrier.map k s)).symm.trans ?_)
          have hej : ∀ (j₁ j₂ : I.carrier.obj W) (hj : j₁ = j₂)
              (m₁ : (bf1Path e (f ≫ (g ≫ k)) (dmRev (I.carrier.map k s))).elem (𝟙 W) j₁ ⟶
                ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
              (m₂ : (bf1Path e (f ≫ (g ≫ k)) (dmRev (I.carrier.map k s))).elem (𝟙 W) j₂ ⟶
                ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
              (hm : m₁.hom = m₂.hom),
              E.map m₁ (bf1Val hI cE e a χ t p (f ≫ (g ≫ k)) hχ'
                (dmRev (I.carrier.map k s)) (𝟙 W) j₁) =
              E.map m₂ (bf1Val hI cE e a χ t p (f ≫ (g ≫ k)) hχ'
                (dmRev (I.carrier.map k s)) (𝟙 W) j₂) := by
            rintro j₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
          exact hej ⊥ (I.carrier.map (g ≫ k) j) hjbot'.symm _ _ rfl
        · simp only [hχ', hj0', ↓reduceDIte]
          exact hstep
      · have hj1 : I.carrier.map g j = (⊤ : I.carrier.obj Z) :=
          (hg.resolve_left hχ).resolve_left hj0
        have hj1' : I.carrier.map (g ≫ k) j = (⊤ : I.carrier.obj W) := by
          rw [map_comp_apply I.carrier, hj1, I.map_top]
        have hj0' : ¬ (I.carrier.map (g ≫ k) (dmRev j) = (⊤ : I.carrier.obj W)) := by
          intro hbot
          have hbot' : I.carrier.map (g ≫ k) j = ⊥ :=
            bot_of_dmRev_eq_top (by rw [← I.map_dmRev (g ≫ k) j]; exact hbot)
          exact (hI W).bot_ne_top (hbot'.symm.trans hj1')
        simp only [hj0, ↓reduceDIte]
        have hfn := bf2Val_natural hI cE e a χ t p (f ≫ g) k (dmRev s)
        have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
            (r₁ r₂ : I.carrier.obj W) (hr : r₁ = r₂)
            (m₁ : (intervalCtxPath I e).elem q₁ r₁ ⟶
              ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
            (m₂ : (intervalCtxPath I e).elem q₂ r₂ ⟶
              ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
            (hm : m₁.hom = m₂.hom),
            E.map m₁ (bf2Val hI cE e a χ t p q₁ r₁) =
            E.map m₂ (bf2Val hI cE e a χ t p q₂ r₂) := by
          rintro q₁ _ rfl r₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
        have hstep : E.map (((intervalCtxPath I (elemRestrict e f)).rev).homComp g k s)
              (E.map (elHom (𝟙 Z) (by
                change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
                    (I.carrier.map (𝟙 Z) (dmRev s)) =
                  extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev s)
                rw [map_id_apply, map_id_apply, map_comp_apply Γ]))
                (bf2Val hI cE e a χ t p (f ≫ g) (dmRev s))) =
            E.map (elHom (𝟙 W) (by
              change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map (f ≫ (g ≫ k)) e.val))
                  (I.carrier.map (𝟙 W) (dmRev (I.carrier.map k s))) =
                extPair (intervalTy I Γ) (Γ.map (g ≫ k) (Γ.map f e.val))
                  (dmRev (I.carrier.map k s))
              rw [map_id_apply, map_id_apply, map_comp_apply Γ]))
              (bf2Val hI cE e a χ t p (f ≫ (g ≫ k)) (dmRev (I.carrier.map k s))) := by
          have h1 := he ((f ≫ g) ≫ k) (f ≫ (g ≫ k)) (Category.assoc f g k)
            (I.carrier.map k (dmRev s)) (dmRev (I.carrier.map k s)) (I.map_dmRev k s)
            (elHom (𝟙 W) (by
              change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map ((f ≫ g) ≫ k) e.val))
                  (I.carrier.map (𝟙 W) (I.carrier.map k (dmRev s))) =
                extPair (intervalTy I Γ) (Γ.map (g ≫ k) (Γ.map f e.val))
                  (dmRev (I.carrier.map k s))
              rw [map_id_apply, map_id_apply, Category.assoc, map_comp_apply Γ, I.map_dmRev]))
            (elHom (𝟙 W) (by
              change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map (f ≫ (g ≫ k)) e.val))
                  (I.carrier.map (𝟙 W) (dmRev (I.carrier.map k s))) =
                extPair (intervalTy I Γ) (Γ.map (g ≫ k) (Γ.map f e.val))
                  (dmRev (I.carrier.map k s))
              rw [map_id_apply, map_id_apply, map_comp_apply Γ])) rfl
          rw [← hfn] at h1
          refine (?_ : _ = _).trans h1
          refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
          exact map_eq_of_hom_eq E (by simp [CtxPath.homComp_hom]) _
        by_cases hχ' : (I.faceSieve χ).arrows (f ≫ (g ≫ k)).unop
        · simp only [hχ', ↓reduceDIte]
          refine hstep.trans ((bf3_overlap_one hI cE e a χ t p f (g ≫ k) hχ'
            (I.carrier.map k s)).symm.trans ?_)
          have hej : ∀ (j₁ j₂ : I.carrier.obj W) (hj : j₁ = j₂)
              (m₁ : (bf1Path e (f ≫ (g ≫ k)) (dmRev (I.carrier.map k s))).elem (𝟙 W) j₁ ⟶
                ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
              (m₂ : (bf1Path e (f ≫ (g ≫ k)) (dmRev (I.carrier.map k s))).elem (𝟙 W) j₂ ⟶
                ((intervalCtxPath I (elemRestrict e f)).rev).elem (g ≫ k) (I.carrier.map k s))
              (hm : m₁.hom = m₂.hom),
              E.map m₁ (bf1Val hI cE e a χ t p (f ≫ (g ≫ k)) hχ'
                (dmRev (I.carrier.map k s)) (𝟙 W) j₁) =
              E.map m₂ (bf1Val hI cE e a χ t p (f ≫ (g ≫ k)) hχ'
                (dmRev (I.carrier.map k s)) (𝟙 W) j₂) := by
            rintro j₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
          exact hej ⊤ (I.carrier.map (g ≫ k) j) hj1'.symm _ _ rfl
        · simp only [hχ', hj0', ↓reduceDIte]
          exact hstep

private noncomputable def bf3Base (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    E.obj (((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊥) :=
  E.map (elHom f (by
    change extPair (intervalTy I Γ) (Γ.map f e.val) (I.carrier.map f (⊤ : I.carrier.obj e.obj)) =
      extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (dmRev (⊥ : I.carrier.obj Y))
    rw [map_id_apply, I.map_top, dmRev_bot])) (bf2Preimage hI cE e a χ t p)

private theorem bf3Base_face (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (j : I.carrier.obj Y)
    {Z : Bᵒᵖ} (g : Y ⟶ Z) (hg : (I.faceSieve (pathCompFace hI χ f j)).arrows g.unop) :
    E.map (((intervalCtxPath I (elemRestrict e f)).rev).homBot g)
        (bf3Base hI cE e a χ t p f) =
      (bf3Line hI cE e a χ t p f j).atI g ⊥ hg := by
  classical
  dsimp only [bf3Line, bf3Base]
  have hpre_eq : ∀ (m : (substOne I Γ).mapElements.obj (elemRestrict e (f ≫ g)) ⟶
        ((intervalCtxPath I (elemRestrict e f)).rev).elem g ⊥) (hm : m.hom = 𝟙 Z),
      E.map (((intervalCtxPath I (elemRestrict e f)).rev).homBot g)
        (E.map (elHom f (by
          change extPair (intervalTy I Γ) (Γ.map f e.val)
              (I.carrier.map f (⊤ : I.carrier.obj e.obj)) =
            extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (dmRev (⊥ : I.carrier.obj Y))
          rw [map_id_apply, I.map_top, dmRev_bot])) (bf2Preimage hI cE e a χ t p)) =
      E.map m ((substTy (substOne I Γ) E).map (homRestrict e (f ≫ g))
        (bf2Preimage hI cE e a χ t p)) := fun m hm ↦ by
    refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by change f ≫ g = (f ≫ g) ≫ m.hom; rw [hm]; simp) _
  let mTop : (substOne I Γ).mapElements.obj (elemRestrict e (f ≫ g)) ⟶
      ((intervalCtxPath I (elemRestrict e f)).rev).elem g ⊥ :=
    elHom (𝟙 Z) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
          (I.carrier.map (𝟙 Z) (⊤ : I.carrier.obj Z)) =
        extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev (⊥ : I.carrier.obj Z))
      rw [map_id_apply, map_comp_apply Γ, I.map_top, dmRev_bot])
  by_cases hχ : (I.faceSieve χ).arrows (f ≫ g).unop
  · simp only [hχ, ↓reduceDIte]
    rw [hpre_eq mTop rfl, bf2Preimage_face hI cE e a χ t p (f ≫ g) hχ]
    have hone := bf1Val_at_one hI cE e a χ t p (f ≫ g) hχ (I.carrier.map g j)
    have he : ∀ (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
        (m₁ : (bf1Path e (f ≫ g) r₁).elem (𝟙 Z) (I.carrier.map g j) ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g ⊥)
        (m₂ : (bf1Path e (f ≫ g) r₂).elem (𝟙 Z) (I.carrier.map g j) ⟶
          ((intervalCtxPath I (elemRestrict e f)).rev).elem g ⊥) (hm : m₁.hom = m₂.hom),
        E.map m₁ (bf1Val hI cE e a χ t p (f ≫ g) hχ r₁ (𝟙 Z) (I.carrier.map g j)) =
        E.map m₂ (bf1Val hI cE e a χ t p (f ≫ g) hχ r₂ (𝟙 Z) (I.carrier.map g j)) := by
      rintro r₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
    symm
    refine (he (dmRev ⊥) ⊤ dmRev_bot _ (elHom (𝟙 Z) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
          (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (⊤ : I.carrier.obj Z))) =
        extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev (⊥ : I.carrier.obj Z))
      rw [map_id_apply, map_id_apply, map_comp_apply Γ, I.map_top, I.map_top,
        dmRev_bot])) rfl).trans
      ?_
    rw [← hone, ← map_comp_apply E]
    exact map_eq_of_hom_eq E (by simp [mTop]) _
  · simp only [hχ, ↓reduceDIte]
    by_cases hj0 : I.carrier.map g (dmRev j) = (⊤ : I.carrier.obj Z)
    · simp only [hj0, ↓reduceDIte]
      have htop := backFill_top hI cE (intervalCtxPath I e)
        (E.map (topToPath e) (bf2Preimage hI cE e a χ t p))
      have hbn := backFill_natural hI cE (intervalCtxPath I e)
        (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) (𝟙 e.obj) (f ≫ g) ⊤
      have he : ∀ (q₁ q₂ : e.obj ⟶ Z) (hq : q₁ = q₂)
          (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
          (m₁ : (intervalCtxPath I e).elem q₁ r₁ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem g ⊥)
          (m₂ : (intervalCtxPath I e).elem q₂ r₂ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem g ⊥) (hm : m₁.hom = m₂.hom),
          E.map m₁ (backFill hI cE (intervalCtxPath I e)
            (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₁ r₁) =
          E.map m₂ (backFill hI cE (intervalCtxPath I e)
            (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₂ r₂) := by
        rintro q₁ _ rfl r₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
      symm
      have h1 := he (f ≫ g) (𝟙 e.obj ≫ (f ≫ g)) (Category.id_comp (f ≫ g)).symm
        (dmRev ⊥) (I.carrier.map (f ≫ g) ⊤) (by rw [dmRev_bot, I.map_top])
        (elHom (𝟙 Z) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
              (I.carrier.map (𝟙 Z) (dmRev (⊥ : I.carrier.obj Z))) =
            extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev (⊥ : I.carrier.obj Z))
          rw [map_id_apply, map_id_apply, map_comp_apply Γ]))
        (elHom (𝟙 Z) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 e.obj ≫ (f ≫ g)) e.val))
              (I.carrier.map (𝟙 Z) (I.carrier.map (f ≫ g) ⊤)) =
            extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (dmRev (⊥ : I.carrier.obj Z))
          rw [map_id_apply, Category.id_comp, map_comp_apply Γ, I.map_top, I.map_top, dmRev_bot]))
        rfl
      rw [h1, ← hbn, htop, ← map_comp_apply E, ← map_comp_apply E, ← map_comp_apply E]
      exact map_eq_of_hom_eq E (by
        simp [CtxPath.homBot_hom, CtxPath.homComp_hom, topToPath_hom]) _
    · simp only [hj0, ↓reduceDIte]
      rw [hpre_eq mTop rfl, bf2Preimage_restrict_eq hI cE e a χ t p (f ≫ g)]
      have he : ∀ (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
          (m₁ : (intervalCtxPath I e).elem (f ≫ g) r₁ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem g ⊥)
          (m₂ : (intervalCtxPath I e).elem (f ≫ g) r₂ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem g ⊥) (hm : m₁.hom = m₂.hom),
          E.map m₁ (bf2Val hI cE e a χ t p (f ≫ g) r₁) =
          E.map m₂ (bf2Val hI cE e a χ t p (f ≫ g) r₂) := by
        rintro r₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
      exact he ⊤ (dmRev ⊥) dmRev_bot.symm mTop _ rfl

private noncomputable def bf3PathVal (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (j : I.carrier.obj Y) :
    (substTy (substZero I Γ) E).obj (elemRestrict e f) :=
  E.map (elHom (𝟙 Y) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
          (I.carrier.map (𝟙 Y) (dmRev (⊤ : I.carrier.obj Y))) =
        extPair (intervalTy I Γ) (Γ.map f e.val) (⊥ : I.carrier.obj Y)
      rw [map_id_apply, map_id_apply, dmRev_top, I.map_bot]))
    (cE.comp ((intervalCtxPath I (elemRestrict e f)).rev) (pathCompFace hI χ f j)
      (bf3Line hI cE e a χ t p f j) (bf3Base hI cE e a χ t p f)
      (bf3Base_face hI cE e a χ t p f j))

private theorem bf3PathVal_natural (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y Z : Bᵒᵖ} (f : e.obj ⟶ Y) (k : Y ⟶ Z) (j : I.carrier.obj Y) :
    (substTy (substZero I Γ) E).map (homRestrictComp e f k) (bf3PathVal hI cE e a χ t p f j) =
      bf3PathVal hI cE e a χ t p (f ≫ k) (I.carrier.map k j) := by
  dsimp only [bf3PathVal]
  have hγ : ((intervalCtxPath I (elemRestrict e f)).rev).restrict k =
      (intervalCtxPath I (elemRestrict e (f ≫ k))).rev := by
    apply CtxPath.ext; funext W l s
    change extPair (intervalTy I Γ) (Γ.map (k ≫ l) (Γ.map f e.val)) (dmRev s) =
      extPair (intervalTy I Γ) (Γ.map l (Γ.map (f ≫ k) e.val)) (dmRev s)
    rw [map_comp_apply Γ, map_comp_apply Γ]
  have hφ : I.facePresheaf.map k (pathCompFace hI χ f j) =
      pathCompFace hI χ (f ≫ k) (I.carrier.map k j) := by
    apply Subtype.ext; refine Sieve.ext fun W l ↦ ?_
    change ((I.faceSieve χ).arrows ((l ≫ k.unop) ≫ f.unop) ∨
        (I.carrier.map (k ≫ l.op) (dmRev j) = ⊤ ∨ I.carrier.map (k ≫ l.op) j = ⊤)) ↔
      ((I.faceSieve χ).arrows (l ≫ (k.unop ≫ f.unop)) ∨
        (I.carrier.map l.op (dmRev (I.carrier.map k j)) = ⊤ ∨
          I.carrier.map l.op (I.carrier.map k j) = ⊤))
    rw [Category.assoc, map_comp_apply I.carrier, map_comp_apply I.carrier, I.map_dmRev k j]
  have ha₁ : ∀ {W : Bᵒᵖ} (l : Z ⟶ W)
      (hl : (I.faceSieve (I.facePresheaf.map k (pathCompFace hI χ f j))).arrows l.unop),
      E.map ((((intervalCtxPath I (elemRestrict e f)).rev).restrict k).homBot l)
        (E.map (((intervalCtxPath I (elemRestrict e f)).rev).homBotRestrict k)
          (bf3Base hI cE e a χ t p f)) =
      ((bf3Line hI cE e a χ t p f j).restrict k).atI l ⊥ hl := fun {W} l hl ↦ by
    refine ((map_comp_apply E _ _ _).symm.trans ?_).trans
      (bf3Base_face hI cE e a χ t p f j (k ≫ l) hl)
    exact map_eq_of_hom_eq E (by simp [CtxPath.homBotRestrict_hom, CtxPath.homBot_hom]) _
  have hcn := cE.comp_natural ((intervalCtxPath I (elemRestrict e f)).rev) (pathCompFace hI χ f j)
    (bf3Line hI cE e a χ t p f j) (bf3Base hI cE e a χ t p f)
    (bf3Base_face hI cE e a χ t p f j) k
  have hcc := cE.comp_congr hγ hφ
    (u₁ := (bf3Line hI cE e a χ t p f j).restrict k)
    (u₂ := bf3Line hI cE e a χ t p (f ≫ k) (I.carrier.map k j))
    (a₁ := E.map (((intervalCtxPath I (elemRestrict e f)).rev).homBotRestrict k)
      (bf3Base hI cE e a χ t p f))
    (a₂ := bf3Base hI cE e a χ t p (f ≫ k))
    (PartialLine.heq_of_atI_heq hγ hφ fun {W} l s h₁ h₂ ↦ by
      classical
      have heq := congrArg (fun q : CtxPath I _ Z ↦ q.elem l s) hγ
      refine heq_of_map_eqToHom E heq ?_
      rw [PartialLine.restrict_atI]
      dsimp only [bf3Line]
      have hχiff : (I.faceSieve χ).arrows (f ≫ (k ≫ l)).unop ↔
          (I.faceSieve χ).arrows ((f ≫ k) ≫ l).unop := by rw [Category.assoc]
      have hj0iff : I.carrier.map (k ≫ l) (dmRev j) = (⊤ : I.carrier.obj W) ↔
          I.carrier.map l (dmRev (I.carrier.map k j)) = (⊤ : I.carrier.obj W) := by
        rw [map_comp_apply I.carrier, I.map_dmRev k j]
      by_cases hχ1 : (I.faceSieve χ).arrows (f ≫ (k ≫ l)).unop
      · have hχ2 : (I.faceSieve χ).arrows ((f ≫ k) ≫ l).unop := hχiff.mp hχ1
        simp only [hχ1, hχ2, ↓reduceDIte]
        have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
            (h₁' : (I.faceSieve χ).arrows q₁.unop) (h₂' : (I.faceSieve χ).arrows q₂.unop)
            (j₁ j₂ : I.carrier.obj W) (hj : j₁ = j₂)
            (m₁ : (bf1Path e q₁ (dmRev s)).elem (𝟙 W) j₁ ⟶
              ((intervalCtxPath I (elemRestrict e (f ≫ k))).rev).elem l s)
            (m₂ : (bf1Path e q₂ (dmRev s)).elem (𝟙 W) j₂ ⟶
              ((intervalCtxPath I (elemRestrict e (f ≫ k))).rev).elem l s) (hm : m₁.hom = m₂.hom),
            E.map m₁ (bf1Val hI cE e a χ t p q₁ h₁' (dmRev s) (𝟙 W) j₁) =
            E.map m₂ (bf1Val hI cE e a χ t p q₂ h₂' (dmRev s) (𝟙 W) j₂) := by
          rintro q₁ _ rfl _ _ j₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
        refine (map_comp_apply E _ _ _).symm.trans ?_
        exact he (f ≫ (k ≫ l)) ((f ≫ k) ≫ l) (Category.assoc f k l).symm hχ1 hχ2
          (I.carrier.map (k ≫ l) j) (I.carrier.map l (I.carrier.map k j))
          (map_comp_apply I.carrier k l j) _ _
          (by change 𝟙 W ≫ (eqToHom heq).hom = 𝟙 W; rw [el_eqToHom_hom heq]; simp)
      · have hχ2 : ¬ (I.faceSieve χ).arrows ((f ≫ k) ≫ l).unop := fun hc ↦ hχ1 (hχiff.mpr hc)
        simp only [hχ1, hχ2, ↓reduceDIte]
        by_cases hj01 : I.carrier.map (k ≫ l) (dmRev j) = (⊤ : I.carrier.obj W)
        · have hj02 : I.carrier.map l (dmRev (I.carrier.map k j)) = (⊤ : I.carrier.obj W) :=
            hj0iff.mp hj01
          simp only [hj01, hj02, ↓reduceDIte]
          have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
              (m₁ : (intervalCtxPath I e).elem q₁ (dmRev s) ⟶
                ((intervalCtxPath I (elemRestrict e (f ≫ k))).rev).elem l s)
              (m₂ : (intervalCtxPath I e).elem q₂ (dmRev s) ⟶
                ((intervalCtxPath I (elemRestrict e (f ≫ k))).rev).elem l s) (hm : m₁.hom = m₂.hom),
              E.map m₁ (backFill hI cE (intervalCtxPath I e)
                (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₁ (dmRev s)) =
              E.map m₂ (backFill hI cE (intervalCtxPath I e)
                (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₂ (dmRev s)) := by
            rintro q₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
          refine (map_comp_apply E _ _ _).symm.trans ?_
          exact he (f ≫ (k ≫ l)) ((f ≫ k) ≫ l) (Category.assoc f k l).symm _ _
            (by change 𝟙 W ≫ (eqToHom heq).hom = 𝟙 W; rw [el_eqToHom_hom heq]; simp)
        · have hj02 : ¬ (I.carrier.map l (dmRev (I.carrier.map k j)) = (⊤ : I.carrier.obj W)) :=
            fun hc ↦ hj01 (hj0iff.mpr hc)
          simp only [hj01, hj02, ↓reduceDIte]
          have he : ∀ (q₁ q₂ : e.obj ⟶ W) (hq : q₁ = q₂)
              (m₁ : (intervalCtxPath I e).elem q₁ (dmRev s) ⟶
                ((intervalCtxPath I (elemRestrict e (f ≫ k))).rev).elem l s)
              (m₂ : (intervalCtxPath I e).elem q₂ (dmRev s) ⟶
                ((intervalCtxPath I (elemRestrict e (f ≫ k))).rev).elem l s) (hm : m₁.hom = m₂.hom),
              E.map m₁ (bf2Val hI cE e a χ t p q₁ (dmRev s)) =
              E.map m₂ (bf2Val hI cE e a χ t p q₂ (dmRev s)) := by
            rintro q₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
          refine (map_comp_apply E _ _ _).symm.trans ?_
          exact he (f ≫ (k ≫ l)) ((f ≫ k) ≫ l) (Category.assoc f k l).symm _ _
            (by change 𝟙 W ≫ (eqToHom heq).hom = 𝟙 W; rw [el_eqToHom_hom heq]; simp))
    (by
      have heqB := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) ⊥) hγ
      refine heq_of_map_eqToHom E heqB ?_
      dsimp only [bf3Base]
      rw [← map_comp_apply E, ← map_comp_apply E]
      exact map_eq_of_hom_eq E (by
        rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, el_eqToHom_hom heqB]
        simp [CtxPath.homBotRestrict_hom]) _)
    ha₁ (bf3Base_face hI cE e a χ t p (f ≫ k) (I.carrier.map k j))
  have heqT := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) ⊤) hγ
  have hstep : (substTy (substZero I Γ) E).map (homRestrictComp e f k)
        (E.map (elHom (𝟙 Y) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map f e.val)))
              (I.carrier.map (𝟙 Y) (dmRev (⊤ : I.carrier.obj Y))) =
            extPair (intervalTy I Γ) (Γ.map f e.val) (⊥ : I.carrier.obj Y)
          rw [map_id_apply, map_id_apply, dmRev_top, I.map_bot]))
          (cE.comp ((intervalCtxPath I (elemRestrict e f)).rev)
            (pathCompFace hI χ f j) (bf3Line hI cE e a χ t p f j) (bf3Base hI cE e a χ t p f)
            (bf3Base_face hI cE e a χ t p f j))) =
      E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ k) e.val)))
            (I.carrier.map (𝟙 Z) (dmRev (⊤ : I.carrier.obj Z))) =
          extPair (intervalTy I Γ) (Γ.map (f ≫ k) e.val) (⊥ : I.carrier.obj Z)
        rw [map_id_apply, map_id_apply, dmRev_top, I.map_bot]))
        (E.map (eqToHom heqT)
          (E.map (((intervalCtxPath I (elemRestrict e f)).rev).homTopRestrict k)
            (cE.comp ((intervalCtxPath I (elemRestrict e f)).rev) (pathCompFace hI χ f j)
              (bf3Line hI cE e a χ t p f j) (bf3Base hI cE e a χ t p f)
              (bf3Base_face hI cE e a χ t p f j)))) := by
    refine (map_comp_apply E _ _ _).symm.trans ((?_ : _ = _).trans
      ((map_comp_apply E _ _ _).trans (congrArg (E.map _) (map_comp_apply E _ _ _))))
    exact map_eq_of_hom_eq E (by
      rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, Functor.Elements.comp_hom,
        el_eqToHom_hom heqT]
      simp [homRestrictComp_hom, CtxPath.homTopRestrict_hom]) _
  rw [hstep, hcn]
  exact congrArg (E.map _) (map_eqToHom_eq_of_heq E heqT hcc)

private theorem bf3PathVal_at_zero (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    bf3PathVal hI cE e a χ t p f ⊥ =
      (substTy (substZero I Γ) E).map (homRestrict e f)
        ((backFillTransport hI cE).app e (bf2Preimage hI cE e a χ t p)) := by
  classical
  dsimp only [bf3PathVal]
  have hmem : (I.faceSieve (pathCompFace hI χ f ⊥)).arrows (𝟙 Y).unop :=
    Or.inr (Or.inl (by change I.carrier.map (𝟙 Y) (dmRev ⊥) = ⊤; rw [dmRev_bot, I.map_top]))
  have hcf := cE.comp_face ((intervalCtxPath I (elemRestrict e f)).rev) (pathCompFace hI χ f ⊥)
    (bf3Line hI cE e a χ t p f ⊥) (bf3Base hI cE e a χ t p f)
    (bf3Base_face hI cE e a χ t p f ⊥) (𝟙 Y) hmem
  have hid : ((intervalCtxPath I (elemRestrict e f)).rev).homTop (𝟙 Y) = 𝟙 _ :=
    Functor.Elements.Hom.ext rfl
  rw [hid, map_id_apply] at hcf
  rw [hcf, backFillTransport_eval_restrict hI cE e (bf2Preimage hI cE e a χ t p) f]
  dsimp only [bf3Line]
  have h0 : I.carrier.map (𝟙 Y) (dmRev (⊥ : I.carrier.obj Y)) = (⊤ : I.carrier.obj Y) := by
    rw [dmRev_bot, I.map_top]
  have hbot : I.carrier.map (𝟙 Y) (⊥ : I.carrier.obj Y) = ⊥ := I.map_bot _
  by_cases hχ : (I.faceSieve χ).arrows (f ≫ 𝟙 Y).unop
  · simp only [hχ, ↓reduceDIte]
    have hstep : E.map (elHom (𝟙 Y) (by
            change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (f ≫ 𝟙 Y) e.val)))
                (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) (dmRev ⊤))) =
              extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (dmRev ⊤)
            rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]) :
            (bf1Path e (f ≫ 𝟙 Y) (dmRev ⊤)).elem (𝟙 Y) (I.carrier.map (𝟙 Y) ⊥) ⟶
              ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤)
          (bf1Val hI cE e a χ t p (f ≫ 𝟙 Y) hχ (dmRev ⊤) (𝟙 Y) (I.carrier.map (𝟙 Y) ⊥)) =
        E.map (elHom (𝟙 Y) (by
            change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (f ≫ 𝟙 Y) e.val))
                (I.carrier.map (𝟙 Y) (dmRev ⊤)) =
              extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (dmRev ⊤)
            rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
            (intervalCtxPath I e).elem (f ≫ 𝟙 Y) (dmRev ⊤) ⟶
              ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤)
          (backFill hI cE (intervalCtxPath I e)
            (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) (f ≫ 𝟙 Y) (dmRev ⊤)) := by
      refine (?_ : _ = E.map (elHom (𝟙 Y) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (f ≫ 𝟙 Y) e.val)))
              (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) (dmRev ⊤))) =
            extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (dmRev ⊤)
          rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]) :
          (bf1Path e (f ≫ 𝟙 Y) (dmRev ⊤)).elem (𝟙 Y) ⊥ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤)
        (bf1Val hI cE e a χ t p (f ≫ 𝟙 Y) hχ (dmRev ⊤) (𝟙 Y) ⊥)).trans
          (bf3_overlap_zero hI cE e a χ t p f (𝟙 Y) hχ ⊤)
      have hej : ∀ (j₁ j₂ : I.carrier.obj Y) (hj : j₁ = j₂)
          (m₁ : (bf1Path e (f ≫ 𝟙 Y) (dmRev ⊤)).elem (𝟙 Y) j₁ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤)
          (m₂ : (bf1Path e (f ≫ 𝟙 Y) (dmRev ⊤)).elem (𝟙 Y) j₂ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤) (hm : m₁.hom = m₂.hom),
          E.map m₁ (bf1Val hI cE e a χ t p (f ≫ 𝟙 Y) hχ (dmRev ⊤) (𝟙 Y) j₁) =
          E.map m₂ (bf1Val hI cE e a χ t p (f ≫ 𝟙 Y) hχ (dmRev ⊤) (𝟙 Y) j₂) := by
        rintro j₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
      exact hej (I.carrier.map (𝟙 Y) ⊥) ⊥ hbot _ _ rfl
    rw [hstep, ← map_comp_apply E]
    have he : ∀ (q₁ q₂ : e.obj ⟶ Y) (hq : q₁ = q₂)
        (r₁ r₂ : I.carrier.obj Y) (hr : r₁ = r₂)
        (m : (intervalCtxPath I e).elem q₁ r₁ ⟶ (intervalCtxPath I e).elem q₂ r₂)
        (hm : m.hom = 𝟙 Y),
        E.map m (backFill hI cE (intervalCtxPath I e)
          (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₁ r₁) =
        backFill hI cE (intervalCtxPath I e)
          (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₂ r₂ := by
      rintro q₁ _ rfl r₁ _ rfl m hm
      exact (map_eq_of_hom_eq E (m₂ := 𝟙 _) hm _).trans (map_id_apply E _)
    exact he (f ≫ 𝟙 Y) f (Category.comp_id f) (dmRev ⊤) ⊥ dmRev_top _ (by simp)
  · simp only [hχ, h0, ↓reduceDIte, ← map_comp_apply E]
    have he : ∀ (q₁ q₂ : e.obj ⟶ Y) (hq : q₁ = q₂)
        (r₁ r₂ : I.carrier.obj Y) (hr : r₁ = r₂)
        (m : (intervalCtxPath I e).elem q₁ r₁ ⟶ (intervalCtxPath I e).elem q₂ r₂)
        (hm : m.hom = 𝟙 Y),
        E.map m (backFill hI cE (intervalCtxPath I e)
          (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₁ r₁) =
        backFill hI cE (intervalCtxPath I e)
          (E.map (topToPath e) (bf2Preimage hI cE e a χ t p)) q₂ r₂ := by
      rintro q₁ _ rfl r₁ _ rfl m hm
      exact (map_eq_of_hom_eq E (m₂ := 𝟙 _) hm _).trans (map_id_apply E _)
    exact he (f ≫ 𝟙 Y) f (Category.comp_id f) (dmRev ⊤) ⊥ dmRev_top _ (by simp)

private theorem bf3PathVal_at_one (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) :
    bf3PathVal hI cE e a χ t p f ⊤ = (substTy (substZero I Γ) E).map (homRestrict e f) a := by
  classical
  dsimp only [bf3PathVal]
  have hmem : (I.faceSieve (pathCompFace hI χ f ⊤)).arrows (𝟙 Y).unop :=
    Or.inr (Or.inr (by change I.carrier.map (𝟙 Y) (⊤ : I.carrier.obj Y) = ⊤; exact I.map_top _))
  have hcf := cE.comp_face ((intervalCtxPath I (elemRestrict e f)).rev) (pathCompFace hI χ f ⊤)
    (bf3Line hI cE e a χ t p f ⊤) (bf3Base hI cE e a χ t p f)
    (bf3Base_face hI cE e a χ t p f ⊤) (𝟙 Y) hmem
  have hid : ((intervalCtxPath I (elemRestrict e f)).rev).homTop (𝟙 Y) = 𝟙 _ :=
    Functor.Elements.Hom.ext rfl
  rw [hid, map_id_apply] at hcf
  rw [hcf]
  dsimp only [bf3Line]
  have h0 : ¬ (I.carrier.map (𝟙 Y) (dmRev (⊤ : I.carrier.obj Y)) = (⊤ : I.carrier.obj Y)) := by
    rw [dmRev_top, I.map_bot]; exact (hI Y).bot_ne_top
  have htop : I.carrier.map (𝟙 Y) (⊤ : I.carrier.obj Y) = ⊤ := I.map_top _
  have hval_bot : ∀ (q : e.obj ⟶ Y) (hq : q = f)
      (m : (intervalCtxPath I e).elem q (dmRev ⊤) ⟶
        (substZero I Γ).mapElements.obj (elemRestrict e f)) (hm : m.hom = 𝟙 Y),
      E.map m (bf2Val hI cE e a χ t p q (dmRev ⊤)) =
        (substTy (substZero I Γ) E).map (homRestrict e f) a := by
    rintro q rfl m hm
    have he : ∀ (r₁ r₂ : I.carrier.obj Y) (hr : r₁ = r₂)
        (m₁ : (intervalCtxPath I e).elem q r₁ ⟶
          (substZero I Γ).mapElements.obj (elemRestrict e q))
        (m₂ : (intervalCtxPath I e).elem q r₂ ⟶
          (substZero I Γ).mapElements.obj (elemRestrict e q)) (hm' : m₁.hom = m₂.hom),
        E.map m₁ (bf2Val hI cE e a χ t p q r₁) = E.map m₂ (bf2Val hI cE e a χ t p q r₂) := by
      rintro r₁ _ rfl m₁ m₂ hm'; exact map_eq_of_hom_eq E hm' _
    rw [he (dmRev ⊤) ⊥ dmRev_top m (elHom (𝟙 Y) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map q e.val))
          (I.carrier.map (𝟙 Y) (⊥ : I.carrier.obj Y)) =
        extPair (intervalTy I Γ) (Γ.map q e.val) (⊥ : I.carrier.obj Y)
      rw [map_id_apply, I.map_bot])) (by simpa using hm)]
    rw [bf2Val_bot, ← map_comp_apply E, ← map_comp_apply E]
    exact map_eq_of_hom_eq E (by
      simp [botToPath_hom, CtxPath.homBot_hom, homRestrict_hom]) a
  by_cases hχ : (I.faceSieve χ).arrows (f ≫ 𝟙 Y).unop
  · simp only [hχ, ↓reduceDIte]
    have hstep : E.map (elHom (𝟙 Y) (by
            change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (f ≫ 𝟙 Y) e.val)))
                (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) (dmRev ⊤))) =
              extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (dmRev ⊤)
            rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]) :
            (bf1Path e (f ≫ 𝟙 Y) (dmRev ⊤)).elem (𝟙 Y) (I.carrier.map (𝟙 Y) ⊤) ⟶
              ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤)
          (bf1Val hI cE e a χ t p (f ≫ 𝟙 Y) hχ (dmRev ⊤) (𝟙 Y) (I.carrier.map (𝟙 Y) ⊤)) =
        E.map (elHom (𝟙 Y) (by
            change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (f ≫ 𝟙 Y) e.val))
                (I.carrier.map (𝟙 Y) (dmRev ⊤)) =
              extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (dmRev ⊤)
            rw [map_id_apply, map_id_apply, map_comp_apply Γ]) :
            (intervalCtxPath I e).elem (f ≫ 𝟙 Y) (dmRev ⊤) ⟶
              ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤)
          (bf2Val hI cE e a χ t p (f ≫ 𝟙 Y) (dmRev ⊤)) := by
      refine (?_ : _ = E.map (elHom (𝟙 Y) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map (𝟙 Y) (Γ.map (f ≫ 𝟙 Y) e.val)))
              (I.carrier.map (𝟙 Y) (I.carrier.map (𝟙 Y) (dmRev ⊤))) =
            extPair (intervalTy I Γ) (Γ.map (𝟙 Y) (Γ.map f e.val)) (dmRev ⊤)
          rw [map_id_apply, map_id_apply, map_id_apply, map_id_apply, map_comp_apply Γ]) :
          (bf1Path e (f ≫ 𝟙 Y) (dmRev ⊤)).elem (𝟙 Y) ⊤ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤)
        (bf1Val hI cE e a χ t p (f ≫ 𝟙 Y) hχ (dmRev ⊤) (𝟙 Y) ⊤)).trans
          (bf3_overlap_one hI cE e a χ t p f (𝟙 Y) hχ ⊤)
      have hej : ∀ (j₁ j₂ : I.carrier.obj Y) (hj : j₁ = j₂)
          (m₁ : (bf1Path e (f ≫ 𝟙 Y) (dmRev ⊤)).elem (𝟙 Y) j₁ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤)
          (m₂ : (bf1Path e (f ≫ 𝟙 Y) (dmRev ⊤)).elem (𝟙 Y) j₂ ⟶
            ((intervalCtxPath I (elemRestrict e f)).rev).elem (𝟙 Y) ⊤) (hm : m₁.hom = m₂.hom),
          E.map m₁ (bf1Val hI cE e a χ t p (f ≫ 𝟙 Y) hχ (dmRev ⊤) (𝟙 Y) j₁) =
          E.map m₂ (bf1Val hI cE e a χ t p (f ≫ 𝟙 Y) hχ (dmRev ⊤) (𝟙 Y) j₂) := by
        rintro j₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
      exact hej (I.carrier.map (𝟙 Y) ⊤) ⊤ htop _ _ rfl
    rw [hstep, ← map_comp_apply E]
    exact hval_bot (f ≫ 𝟙 Y) (Category.comp_id f) _ (by simp)
  · simp only [hχ, h0, ↓reduceDIte, ← map_comp_apply E]
    exact hval_bot (f ≫ 𝟙 Y) (Category.comp_id f) _ (by simp)

private theorem bf3PathVal_face (e : Γ.Elements) (a : (substTy (substZero I Γ) E).obj e)
    (χ : I.facePresheaf.obj e.obj) (t : PartialPoint I (substTy (substOne I Γ) E) e χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e a χ t)
    {Y : Bᵒᵖ} (f : e.obj ⟶ Y) (hf : (I.faceSieve χ).arrows f.unop)
    {Z : Bᵒᵖ} (g : Y ⟶ Z) (j : I.carrier.obj Z) :
    (substTy (substZero I Γ) E).map (homRestrictShift (homRestrict e f) g)
        (bf3PathVal hI cE e a χ t p (f ≫ g) j) =
      (p.path f hf).atI g j := by
  classical
  dsimp only [bf3PathVal]
  have hfg : (I.faceSieve χ).arrows (f ≫ g).unop := (I.faceSieve χ).downward_closed hf g.unop
  have hfg1 : (I.faceSieve χ).arrows ((f ≫ g) ≫ 𝟙 Z).unop := by rw [Category.comp_id]; exact hfg
  have hmem : (I.faceSieve (pathCompFace hI χ (f ≫ g) j)).arrows (𝟙 Z).unop := Or.inl hfg1
  have hcf := cE.comp_face ((intervalCtxPath I (elemRestrict e (f ≫ g))).rev)
    (pathCompFace hI χ (f ≫ g) j) (bf3Line hI cE e a χ t p (f ≫ g) j)
    (bf3Base hI cE e a χ t p (f ≫ g)) (bf3Base_face hI cE e a χ t p (f ≫ g) j) (𝟙 Z) hmem
  have hid : ((intervalCtxPath I (elemRestrict e (f ≫ g))).rev).homTop (𝟙 Z) = 𝟙 _ :=
    Functor.Elements.Hom.ext rfl
  rw [hid, map_id_apply] at hcf
  rw [hcf]
  dsimp only [bf3Line]
  simp only [hfg1, ↓reduceDIte]
  have he : ∀ (q₁ q₂ : e.obj ⟶ Z) (hq : q₁ = q₂)
      (h₁ : (I.faceSieve χ).arrows q₁.unop) (h₂ : (I.faceSieve χ).arrows q₂.unop)
      (r₁ r₂ : I.carrier.obj Z) (hr : r₁ = r₂)
      (j₁ j₂ : I.carrier.obj Z) (hj : j₁ = j₂)
      (m₁ : (bf1Path e q₁ r₁).elem (𝟙 Z) j₁ ⟶
        (substZero I Γ).mapElements.obj (elemRestrict (elemRestrict e f) g))
      (m₂ : (bf1Path e q₂ r₂).elem (𝟙 Z) j₂ ⟶
        (substZero I Γ).mapElements.obj (elemRestrict (elemRestrict e f) g)) (hm : m₁.hom = m₂.hom),
      E.map m₁ (bf1Val hI cE e a χ t p q₁ h₁ r₁ (𝟙 Z) j₁) =
      E.map m₂ (bf1Val hI cE e a χ t p q₂ h₂ r₂ (𝟙 Z) j₂) := by
    rintro q₁ _ rfl _ _ r₁ _ rfl j₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
  refine (map_comp_apply E _ _ _).symm.trans ((map_comp_apply E _ _ _).symm.trans ?_)
  have h1 := he ((f ≫ g) ≫ 𝟙 Z) (f ≫ g) (Category.comp_id (f ≫ g)) hfg1 hfg
    (dmRev ⊤) ⊥ dmRev_top (I.carrier.map (𝟙 Z) j) j (map_id_apply I.carrier j)
    ((elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map ((f ≫ g) ≫ 𝟙 Z) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (dmRev ⊤))) =
          extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)) (dmRev ⊤)
        simp) :
        (bf1Path e ((f ≫ g) ≫ 𝟙 Z) (dmRev ⊤)).elem (𝟙 Z) (I.carrier.map (𝟙 Z) j) ⟶
          ((intervalCtxPath I (elemRestrict e (f ≫ g))).rev).elem (𝟙 Z) ⊤) ≫
      (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (dmRev (⊤ : I.carrier.obj Z))) =
          extPair (intervalTy I Γ) (Γ.map (f ≫ g) e.val) (⊥ : I.carrier.obj Z)
        rw [map_id_apply, map_id_apply, dmRev_top, I.map_bot]) :
        ((intervalCtxPath I (elemRestrict e (f ≫ g))).rev).elem (𝟙 Z) ⊤ ⟶
          (substZero I Γ).mapElements.obj (elemRestrict e (f ≫ g))) ≫
      (substZero I Γ).mapElements.map (homRestrictShift (homRestrict e f) g))
    (elHom (𝟙 Z) (by
      change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
          (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (⊥ : I.carrier.obj Z))) =
        extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (⊥ : I.carrier.obj Z)
      rw [map_id_apply, map_id_apply, map_comp_apply Γ, I.map_bot, I.map_bot]))
    (by change 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)
  refine h1.trans ?_
  have hz := bf1Val_at_zero hI cE e a χ t p (f ≫ g) hfg j
  have hcast : E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (⊥ : I.carrier.obj Z))) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (⊥ : I.carrier.obj Z)
        rw [map_id_apply, map_id_apply, map_comp_apply Γ, I.map_bot, I.map_bot]) :
        (bf1Path e (f ≫ g) ⊥).elem (𝟙 Z) j ⟶
          (substZero I Γ).mapElements.obj (elemRestrict (elemRestrict e f) g))
      (bf1Val hI cE e a χ t p (f ≫ g) hfg ⊥ (𝟙 Z) j) =
    E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val))
            (I.carrier.map (𝟙 Z) (⊥ : I.carrier.obj Z)) =
          extPair (intervalTy I Γ) (Γ.map g (Γ.map f e.val)) (⊥ : I.carrier.obj Z)
        rw [map_id_apply, map_comp_apply Γ, I.map_bot]) :
        (intervalCtxPath I e).elem (f ≫ g) ⊥ ⟶
          (substZero I Γ).mapElements.obj (elemRestrict (elemRestrict e f) g))
      (E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (f ≫ g) e.val)))
            (I.carrier.map (𝟙 Z) (I.carrier.map (𝟙 Z) (⊥ : I.carrier.obj Z))) =
          extPair (intervalTy I Γ) (Γ.map (f ≫ g) e.val) (⊥ : I.carrier.obj Z)
        rw [map_id_apply, map_id_apply, I.map_bot, I.map_bot]) :
        (bf1Path e (f ≫ g) ⊥).elem (𝟙 Z) j ⟶ (intervalCtxPath I e).elem (f ≫ g) ⊥)
      (bf1Val hI cE e a χ t p (f ≫ g) hfg ⊥ (𝟙 Z) j)) := by
    refine (?_ : _ = _).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by change 𝟙 Z = 𝟙 Z ≫ 𝟙 Z; simp) _
  rw [hcast, hz, ← p.natural f g hf (𝟙 Z) j]
  refine (map_comp_apply E _ _ _).symm.trans ((map_comp_apply E _ _ _).symm.trans ?_)
  have hstep : ∀ (k₁ k₂ : Y ⟶ Z) (hk : k₁ = k₂)
      (m : (substZero I Γ).mapElements.obj (elemRestrict (elemRestrict e f) k₁) ⟶
        (substZero I Γ).mapElements.obj (elemRestrict (elemRestrict e f) k₂)) (hm : m.hom = 𝟙 Z),
      E.map m ((p.path f hf).atI k₁ j) = (p.path f hf).atI k₂ j := by
    rintro k₁ _ rfl m hm
    exact (map_eq_of_hom_eq E (m₂ := 𝟙 _) hm _).trans (map_id_apply E _)
  exact hstep (g ≫ 𝟙 Z) g (Category.comp_id g) _ (by change 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z = 𝟙 Z; simp)

private theorem bf3PathVal_restrict {e₁ e₂ : Γ.Elements} (h : e₁ ⟶ e₂)
    (a : (substTy (substZero I Γ) E).obj e₁) (χ : I.facePresheaf.obj e₁.obj)
    (t : PartialPoint I (substTy (substOne I Γ) E) e₁ χ)
    (p : PartialFiberPath I (backFillTransport hI cE) e₁ a χ t)
    {Z : Bᵒᵖ} (g : e₂.obj ⟶ Z) (j : I.carrier.obj Z) :
    (substTy (substZero I Γ) E).map (homRestrictShift h g)
        (bf3PathVal hI cE e₁ a χ t p (h.hom ≫ g) j) =
      bf3PathVal hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
        (t.restrict h) (p.restrict h) g j := by
  dsimp only [bf3PathVal]
  have hγ : (intervalCtxPath I (elemRestrict e₁ (h.hom ≫ g))).rev =
      (intervalCtxPath I (elemRestrict e₂ g)).rev := by
    apply CtxPath.ext; funext W l s
    change extPair (intervalTy I Γ) (Γ.map l (Γ.map (h.hom ≫ g) e₁.val)) (dmRev s) =
      extPair (intervalTy I Γ) (Γ.map l (Γ.map g e₂.val)) (dmRev s)
    rw [map_comp_apply Γ, h.map_val]
  have hφ : pathCompFace hI χ (h.hom ≫ g) j =
      pathCompFace hI (I.facePresheaf.map h.hom χ) g j := by
    apply Subtype.ext; refine Sieve.ext fun W l ↦ ?_
    change ((I.faceSieve χ).arrows (l ≫ (g.unop ≫ h.hom.unop)) ∨ _) ↔
      ((I.faceSieve χ).arrows ((l ≫ g.unop) ≫ h.hom.unop) ∨ _)
    rw [Category.assoc]
  have hcc := cE.comp_congr hγ hφ
    (u₁ := bf3Line hI cE e₁ a χ t p (h.hom ≫ g) j)
    (u₂ := bf3Line hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h) g j)
    (a₁ := bf3Base hI cE e₁ a χ t p (h.hom ≫ g))
    (a₂ := bf3Base hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h) g)
    (PartialLine.heq_of_atI_heq hγ hφ fun {W} l s h₁ h₂ ↦ by
      classical
      have heq := congrArg (fun q : CtxPath I _ Z ↦ q.elem l s) hγ
      refine heq_of_map_eqToHom E heq ?_
      dsimp only [bf3Line]
      have hχiff : (I.faceSieve χ).arrows ((h.hom ≫ g) ≫ l).unop ↔
          (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows (g ≫ l).unop := by
        change (I.faceSieve χ).arrows (l.unop ≫ (g.unop ≫ h.hom.unop)) ↔
          (I.faceSieve χ).arrows ((l.unop ≫ g.unop) ≫ h.hom.unop)
        rw [Category.assoc]
      by_cases hχ1 : (I.faceSieve χ).arrows ((h.hom ≫ g) ≫ l).unop
      · have hχ2 : (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows (g ≫ l).unop :=
          hχiff.mp hχ1
        simp only [hχ1, hχ2, ↓reduceDIte]
        rw [← bf1Val_restrict hI cE h a χ t p (g ≫ l) hχ2 (dmRev s) (I.carrier.map l j)]
        have he : ∀ (q₁ q₂ : e₁.obj ⟶ W) (hq : q₁ = q₂)
            (h₁' : (I.faceSieve χ).arrows q₁.unop) (h₂' : (I.faceSieve χ).arrows q₂.unop)
            (m₁ : (bf1Path e₁ q₁ (dmRev s)).elem (𝟙 W) (I.carrier.map l j) ⟶
              ((intervalCtxPath I (elemRestrict e₂ g)).rev).elem l s)
            (m₂ : (bf1Path e₁ q₂ (dmRev s)).elem (𝟙 W) (I.carrier.map l j) ⟶
              ((intervalCtxPath I (elemRestrict e₂ g)).rev).elem l s) (hm : m₁.hom = m₂.hom),
            E.map m₁ (bf1Val hI cE e₁ a χ t p q₁ h₁' (dmRev s) (𝟙 W) (I.carrier.map l j)) =
            E.map m₂ (bf1Val hI cE e₁ a χ t p q₂ h₂' (dmRev s) (𝟙 W) (I.carrier.map l j)) := by
          rintro q₁ _ rfl _ _ m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
        rw [← map_comp_apply E, ← map_comp_apply E]
        exact he ((h.hom ≫ g) ≫ l) (h.hom ≫ (g ≫ l)) (Category.assoc h.hom g l) hχ1 hχ2 _ _
          (by rw [Functor.Elements.comp_hom, el_eqToHom_hom heq]; simp)
      · have hχ2 : ¬ (I.faceSieve (I.facePresheaf.map h.hom χ)).arrows (g ≫ l).unop :=
          fun hc ↦ hχ1 (hχiff.mpr hc)
        simp only [hχ1, hχ2, ↓reduceDIte]
        by_cases hj0 : I.carrier.map l (dmRev j) = (⊤ : I.carrier.obj W)
        · simp only [hj0, ↓reduceDIte]
          have hbr := backFill_restrict hI cE (intervalCtxPath I e₁)
            (E.map (topToPath e₁) (bf2Preimage hI cE e₁ a χ t p)) h.hom (g ≫ l) (dmRev s)
          have hγ12 := intervalCtxPath_restrict (I := I) h
          have hstep : ∀ (γ₁ γ₂ : CtxPath I (extCtx Γ (intervalTy I Γ)) e₂.obj) (hγ' : γ₁ = γ₂)
              (x₁ : E.obj (γ₁.elem (𝟙 e₂.obj) ⊤)) (x₂ : E.obj (γ₂.elem (𝟙 e₂.obj) ⊤))
              (hx : HEq x₁ x₂),
              HEq (backFill hI cE γ₁ x₁ (g ≫ l) (dmRev s))
                (backFill hI cE γ₂ x₂ (g ≫ l) (dmRev s)) := by
            rintro γ₁ _ rfl x₁ _ rfl; rfl
          have hbc : HEq
              (backFill hI cE ((intervalCtxPath I e₁).restrict h.hom)
                (E.map ((intervalCtxPath I e₁).homTopRestrict h.hom)
                  (E.map (topToPath e₁) (bf2Preimage hI cE e₁ a χ t p))) (g ≫ l) (dmRev s))
              (backFill hI cE (intervalCtxPath I e₂)
                (E.map (topToPath e₂) (bf2Preimage hI cE e₂ ((substTy (substZero I Γ) E).map h a)
                  (I.facePresheaf.map h.hom χ) (t.restrict h) (p.restrict h)))
                (g ≫ l) (dmRev s)) := by
            refine hstep _ _ hγ12 _ _ ?_
            have heqT := congrArg (fun q : CtxPath I _ e₂.obj ↦ q.elem (𝟙 e₂.obj) ⊤) hγ12
            refine heq_of_map_eqToHom E heqT ?_
            rw [← bf2Preimage_natural hI cE h a χ t p]
            refine ((map_comp_apply E _ _ _).symm.trans
              ((map_comp_apply E _ _ _).symm.trans ?_)).trans (map_comp_apply E _ _ _)
            exact map_eq_of_hom_eq E (by
              change 𝟙 e₁.obj ≫ h.hom ≫ (eqToHom heqT).hom = h.hom ≫ 𝟙 e₂.obj
              rw [el_eqToHom_hom heqT]; simp) _
          have he : ∀ (q₁ q₂ : e₁.obj ⟶ W) (hq : q₁ = q₂)
              (m₁ : (intervalCtxPath I e₁).elem q₁ (dmRev s) ⟶
                ((intervalCtxPath I (elemRestrict e₂ g)).rev).elem l s)
              (m₂ : (intervalCtxPath I e₁).elem q₂ (dmRev s) ⟶
                ((intervalCtxPath I (elemRestrict e₂ g)).rev).elem l s) (hm : m₁.hom = m₂.hom),
              E.map m₁ (backFill hI cE (intervalCtxPath I e₁)
                (E.map (topToPath e₁) (bf2Preimage hI cE e₁ a χ t p)) q₁ (dmRev s)) =
              E.map m₂ (backFill hI cE (intervalCtxPath I e₁)
                (E.map (topToPath e₁) (bf2Preimage hI cE e₁ a χ t p)) q₂ (dmRev s)) := by
            rintro q₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
          refine (map_comp_apply E _ _ _).symm.trans ?_
          have h1 := he ((h.hom ≫ g) ≫ l) (h.hom ≫ (g ≫ l)) (Category.assoc h.hom g l)
            (elHom (𝟙 W) (by
              change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map ((h.hom ≫ g) ≫ l) e₁.val))
                  (I.carrier.map (𝟙 W) (dmRev s)) =
                extPair (intervalTy I Γ) (Γ.map l (Γ.map (h.hom ≫ g) e₁.val)) (dmRev s)
              rw [map_id_apply, map_id_apply, map_comp_apply Γ]) ≫ eqToHom heq)
            (elHom (𝟙 W) (by
              change extPair (intervalTy I Γ) (Γ.map (𝟙 W) (Γ.map (h.hom ≫ (g ≫ l)) e₁.val))
                  (I.carrier.map (𝟙 W) (dmRev s)) =
                extPair (intervalTy I Γ) (Γ.map l (Γ.map g e₂.val)) (dmRev s)
              rw [map_id_apply, map_id_apply, map_comp_apply Γ, h.map_val, map_comp_apply Γ]))
            (by change 𝟙 W ≫ (eqToHom heq).hom = 𝟙 W; rw [el_eqToHom_hom heq]; simp)
          rw [h1, hbr]
          have heqS := congrArg (fun q : CtxPath I _ e₂.obj ↦ q.elem (g ≫ l) (dmRev s)) hγ12
          refine (?_ : _ = E.map (elHom (𝟙 W) _) (E.map (eqToHom heqS) _)).trans
            (congrArg _ (map_eqToHom_eq_of_heq E heqS hbc))
          refine (?_ : _ = _).trans (map_comp_apply E _ _ _)
          exact map_eq_of_hom_eq E (by
            change 𝟙 W = (eqToHom heqS).hom ≫ 𝟙 W; rw [el_eqToHom_hom heqS]; simp) _
        · simp only [hj0, ↓reduceDIte]
          rw [← bf2Val_restrict hI cE h a χ t p (g ≫ l) (dmRev s)]
          have he : ∀ (q₁ q₂ : e₁.obj ⟶ W) (hq : q₁ = q₂)
              (m₁ : (intervalCtxPath I e₁).elem q₁ (dmRev s) ⟶
                ((intervalCtxPath I (elemRestrict e₂ g)).rev).elem l s)
              (m₂ : (intervalCtxPath I e₁).elem q₂ (dmRev s) ⟶
                ((intervalCtxPath I (elemRestrict e₂ g)).rev).elem l s) (hm : m₁.hom = m₂.hom),
              E.map m₁ (bf2Val hI cE e₁ a χ t p q₁ (dmRev s)) =
              E.map m₂ (bf2Val hI cE e₁ a χ t p q₂ (dmRev s)) := by
            rintro q₁ _ rfl m₁ m₂ hm; exact map_eq_of_hom_eq E hm _
          refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
          exact he ((h.hom ≫ g) ≫ l) (h.hom ≫ (g ≫ l)) (Category.assoc h.hom g l) _ _
            (by change 𝟙 W ≫ (eqToHom heq).hom = 𝟙 W ≫ 𝟙 W; rw [el_eqToHom_hom heq]; simp))
    (by
      have heqB := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) ⊥) hγ
      refine heq_of_map_eqToHom E heqB ?_
      dsimp only [bf3Base]
      rw [← bf2Preimage_natural hI cE h a χ t p]
      refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
      exact map_eq_of_hom_eq E (by
        change (h.hom ≫ g) ≫ (eqToHom heqB).hom = h.hom ≫ g
        rw [el_eqToHom_hom heqB]; simp) _)
    (bf3Base_face hI cE e₁ a χ t p (h.hom ≫ g) j)
    (bf3Base_face hI cE e₂ ((substTy (substZero I Γ) E).map h a) (I.facePresheaf.map h.hom χ)
      (t.restrict h) (p.restrict h) g j)
  have heqT := congrArg (fun q : CtxPath I _ Z ↦ q.elem (𝟙 Z) ⊤) hγ
  have hstep : (substTy (substZero I Γ) E).map (homRestrictShift h g)
        (E.map (elHom (𝟙 Z) (by
          change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map (h.hom ≫ g) e₁.val)))
              (I.carrier.map (𝟙 Z) (dmRev (⊤ : I.carrier.obj Z))) =
            extPair (intervalTy I Γ) (Γ.map (h.hom ≫ g) e₁.val) (⊥ : I.carrier.obj Z)
          rw [map_id_apply, map_id_apply, dmRev_top, I.map_bot]))
          (cE.comp ((intervalCtxPath I (elemRestrict e₁ (h.hom ≫ g))).rev)
            (pathCompFace hI χ (h.hom ≫ g) j) (bf3Line hI cE e₁ a χ t p (h.hom ≫ g) j)
            (bf3Base hI cE e₁ a χ t p (h.hom ≫ g))
            (bf3Base_face hI cE e₁ a χ t p (h.hom ≫ g) j))) =
      E.map (elHom (𝟙 Z) (by
        change extPair (intervalTy I Γ) (Γ.map (𝟙 Z) (Γ.map (𝟙 Z) (Γ.map g e₂.val)))
            (I.carrier.map (𝟙 Z) (dmRev (⊤ : I.carrier.obj Z))) =
          extPair (intervalTy I Γ) (Γ.map g e₂.val) (⊥ : I.carrier.obj Z)
        rw [map_id_apply, map_id_apply, dmRev_top, I.map_bot]))
        (E.map (eqToHom heqT)
          (cE.comp ((intervalCtxPath I (elemRestrict e₁ (h.hom ≫ g))).rev)
            (pathCompFace hI χ (h.hom ≫ g) j) (bf3Line hI cE e₁ a χ t p (h.hom ≫ g) j)
            (bf3Base hI cE e₁ a χ t p (h.hom ≫ g))
            (bf3Base_face hI cE e₁ a χ t p (h.hom ≫ g) j))) := by
    refine ((map_comp_apply E _ _ _).symm.trans ?_).trans (map_comp_apply E _ _ _)
    exact map_eq_of_hom_eq E (by
      rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, el_eqToHom_hom heqT]
      simp [homRestrictShift_hom]) _
  exact hstep.trans (congrArg (E.map _) (map_eqToHom_eq_of_heq E heqT hcc))

/-- Cubical equivalence structure on backward Kan transport
`backFillTransport hI cE : E[1/i] ⟶ E[0/i]` (Cohen et al. 2016, §7.1). -/
noncomputable def backFillEquiv : IsEquivMap I (backFillTransport hI cE) where
  preimage {e} a χ t p := bf2Preimage hI cE e a χ t p
  path {e} a χ t p :=
    { atI := fun f j ↦ bf3PathVal hI cE e a χ t p f j
      natural := fun f k j ↦ bf3PathVal_natural hI cE e a χ t p f k j
      at_zero := fun f ↦ bf3PathVal_at_zero hI cE e a χ t p f
      at_one := fun f ↦ bf3PathVal_at_one hI cE e a χ t p f }
  preimage_face {e} a χ t p _ f hf := bf2Preimage_face hI cE e a χ t p f hf
  path_face {e} a χ t p _ f hf _ g j := bf3PathVal_face hI cE e a χ t p f hf g j
  preimage_natural h a χ t p := bf2Preimage_natural hI cE h a χ t p
  path_natural h a χ t p _ g j := bf3PathVal_restrict hI cE h a χ t p g j

end BFStep3

end BackFillEquiv

end Papers.arxiv_1606_05223
