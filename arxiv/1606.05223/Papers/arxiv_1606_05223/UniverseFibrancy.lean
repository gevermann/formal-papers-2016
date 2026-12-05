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

public import Papers.arxiv_1606_05223.BackFillEquiv
public import Papers.arxiv_1606_05223.GlueFibrancy
public import Papers.arxiv_1606_05223.Universe

/-!
# Fibrancy of the Universe of Fibrant Types `𝒰^ω_f`

This module formalizes the strict encoding–decoding equivalence for `𝒰^ω_f` and proves that the
universe of fibrant types `𝒰^ω_f` is itself fibrant in `widehat(Cube × D)` (Section 3.2, line 942
of Birkedal et al., *Guarded Cubical Type Theory: Path Equality for Guarded Recursion*,
`arXiv:1606.05223`; Cohen et al. 2016, §7.2).

## Construction

To obtain a strictly natural composition structure on `fibUniverseTy (productInterval D) Γ` without
re-proving substitution stability of glueing, we form the universal presheaf context
`UnivCompInput D` of Kan composition problems `(φ, u, A₀, hA₀)` in `𝒰^ω_f`. Over this single
universal context we decode the partial line `E` and base type `A₀` via `elFib`/`compFib`, apply
backward Kan transport `backFillTransport`/`backFillEquiv` to get an equivalence
`E[1/i] ⟶ A₀` on `[φ]`, glue via `glueTy`/`glueCompStruct`, and re-encode via `codeFibTy`.
Naturality of `fibUniverseCompStruct` then follows directly from `PshTm.naturality`, and the face
equation follows from `substTy_glueTy_eq`, `substCompStruct_glueCompStruct_eq`,
`codeFibTy_substFibTy`, and `codeFibTy_elFib_compFib`.

## Main definitions

- `UnivPartialLine`: partial line of small fibrant types over a face `φ`.
- `UnivCompInput`: universal presheaf context of composition inputs in `𝒰^ω_f`.
- `fibUniverseCompStruct`: Kan composition structure on `fibUniverseTy (productInterval D) Γ`
  (Section 3.2, line 942).

## Main results

- `codeHS_substTy`, `codeFibTy_substFibTy`: strict commutation of `codeHS` and `codeFibTy` with
  context substitution.
- `codeHS_elHS_eq`, `codeFibTy_elFib_compFib`: strict `η`-laws `codeHS (elHS a) = a` and
  `codeFibTy ⟨elFib v, compFib v⟩ = v`.
- `fibUniverse_isFibrant`: the universe of fibrant types `𝒰^ω_f` is fibrant.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

universe u v w w₁

/-! ### Strict Encoding–Decoding Equivalence for `𝒰^ω` and `𝒰^ω_f` -/

section UniverseStrict

variable {B : Type u} [Category.{v} B]

/-- `codeHS` commutes strictly with context substitution. -/
theorem codeHS_substTy {Γ Δ : PshCtx.{u, v, w₁} B} (σ : Δ ⟶ Γ)
    (A : PshTy.{u, v, w₁, w} Γ) :
    substTm σ (codeHS A) = codeHS (substTy σ A) := by
  apply PshTm.ext
  funext e
  refine CategoryTheory.Functor.ext (fun y ↦ ?_) fun y₁ y₂ g ↦ ?_
  · have heq : elemRestrict (σ.mapElements.obj e) y.val.op =
        σ.mapElements.obj (elemRestrict e y.val.op) :=
      el_ext_rfl (NatTrans.naturality_apply σ y.val.op e.val).symm
    exact congrArg A.obj heq
  · have heq₁ : elemRestrict (σ.mapElements.obj e) y₁.val.op =
        σ.mapElements.obj (elemRestrict e y₁.val.op) :=
      el_ext_rfl (NatTrans.naturality_apply σ y₁.val.op e.val).symm
    have heq₂ : elemRestrict (σ.mapElements.obj e) y₂.val.op =
        σ.mapElements.obj (elemRestrict e y₂.val.op) :=
      el_ext_rfl (NatTrans.naturality_apply σ y₂.val.op e.val).symm
    have hsq : ∀ {a₁ a₂ b₁ b₂ : Γ.Elements} (ha : a₁ = b₁) (hb : a₂ = b₂)
        (m₁ : a₁ ⟶ a₂) (m₂ : b₁ ⟶ b₂) (hm : HEq m₁.hom m₂.hom),
        A.map m₁ = eqToHom (congrArg A.obj ha) ≫ A.map m₂ ≫
          eqToHom (congrArg A.obj hb.symm) := by
      rintro a₁ a₂ _ _ rfl rfl m₁ m₂ hm
      have : m₁ = m₂ := Functor.Elements.Hom.ext (eq_of_heq hm)
      rw [this, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact hsq heq₁ heq₂ _ _ (heq_of_eq rfl)

/-- Strict `η`-law for `𝒰^ω`: `codeHS (elHS a) = a`. -/
theorem codeHS_elHS_eq {Γ : PshCtx.{u, v, w₁} B}
    (a : PshTm Γ (hsUniverseTy.{u, v, w, w₁} Γ)) :
    codeHS (elHS a) = a := by
  apply PshTm.ext
  funext e
  refine CategoryTheory.Functor.ext (fun y ↦ ?_) fun y₁ y₂ g ↦ ?_
  · have hnat : substTy (yoneda.map y.val) (a.eval e) = a.eval (elemRestrict e y.val.op) :=
      a.naturality (homRestrict e y.val.op)
    have h1 : (a.eval (elemRestrict e y.val.op)).obj (elMk y.obj (𝟙 y.obj.unop)) =
        (substTy (yoneda.map y.val) (a.eval e)).obj (elMk y.obj (𝟙 y.obj.unop)) :=
      congrArg (fun F : PshTy (yoneda.obj y.obj.unop) ↦
        F.obj (elMk y.obj (𝟙 y.obj.unop))) hnat.symm
    have h2 : (yoneda.map y.val).mapElements.obj (elMk y.obj (𝟙 y.obj.unop)) = y :=
      el_ext_rfl (Category.id_comp y.val)
    exact h1.trans (congrArg (a.eval e).obj h2)
  · refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
    have hnat₁ : substTy (yoneda.map y₁.val) (a.eval e) = a.eval (elemRestrict e y₁.val.op) :=
      a.naturality (homRestrict e y₁.val.op)
    have hnat₂ : substTy (yoneda.map y₂.val) (a.eval e) = a.eval (elemRestrict e y₂.val.op) :=
      a.naturality (homRestrict e y₂.val.op)
    have hnatg : substTy (yoneda.map g.hom.unop) (a.eval (elemRestrict e y₁.val.op)) =
        a.eval (elemRestrict e y₂.val.op) :=
      a.naturality (elHom g.hom (by
        change Γ.map g.hom (Γ.map y₁.val.op e.val) = Γ.map y₂.val.op e.val
        rw [← map_comp_apply Γ, ← Quiver.Hom.op_unop g.hom, ← op_comp]
        exact congrArg (fun k : y₂.obj.unop ⟶ e.obj.unop ↦ Γ.map k.op e.val) g.map_val) :
        elemRestrict e y₁.val.op ⟶ elemRestrict e y₂.val.op)
    have hobj₁ : (yoneda.map y₁.val).mapElements.obj (elMk y₁.obj (𝟙 y₁.obj.unop)) = y₁ :=
      el_ext_rfl (Category.id_comp y₁.val)
    have hobj₂ : (yoneda.map y₂.val).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)) = y₂ :=
      el_ext_rfl (Category.id_comp y₂.val)
    have hEqApp : ∀ {α β : Type w} (h : α = β) (z : α),
        (ConcreteCategory.hom (eqToHom h)) z = cast h z := by
      rintro α _ rfl z; rfl
    have hstep : ∀ (F₁ : PshTy (yoneda.obj y₁.obj.unop))
        (h₁ : substTy (yoneda.map y₁.val) (a.eval e) = F₁)
        (F₂ : PshTy (yoneda.obj y₂.obj.unop))
        (h₂ : substTy (yoneda.map y₂.val) (a.eval e) = F₂)
        (hg : substTy (yoneda.map g.hom.unop) F₁ = F₂)
        (z : F₁.obj (elMk y₁.obj (𝟙 y₁.obj.unop))),
        cast (congrArg (fun F : PshTy (yoneda.obj y₂.obj.unop) ↦
            F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) hg)
          (F₁.map (elHom g.hom (by
            change g.hom.unop ≫ 𝟙 y₁.obj.unop = 𝟙 y₂.obj.unop ≫ g.hom.unop; simp)) z) =
        cast (congrArg (fun F : PshTy (yoneda.obj y₂.obj.unop) ↦
            F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) h₂.symm |>.trans
              (congrArg (a.eval e).obj hobj₂)).symm
          ((a.eval e).map g
            (cast ((congrArg (fun F : PshTy (yoneda.obj y₁.obj.unop) ↦
              F.obj (elMk y₁.obj (𝟙 y₁.obj.unop))) h₁.symm).trans
              (congrArg (a.eval e).obj hobj₁)) z)) := by
      rintro _ rfl _ rfl hg z
      have hheq : HEq
          ((a.eval e).map ((yoneda.map y₁.val).mapElements.map (elHom g.hom (by
            change g.hom.unop ≫ 𝟙 y₁.obj.unop = 𝟙 y₂.obj.unop ≫ g.hom.unop; simp) :
            elMk y₁.obj (𝟙 y₁.obj.unop) ⟶
              (yoneda.map g.hom.unop).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop)))) z)
          ((a.eval e).map g (cast (congrArg (a.eval e).obj hobj₁) z)) := by
        have haux : ∀ {p₁ p₂ q₁ q₂ : (yoneda.obj e.obj.unop).Elements} (hp : p₁ = q₁) (hq : p₂ = q₂)
            (m₁ : p₁ ⟶ p₂) (m₂ : q₁ ⟶ q₂) (hm : HEq m₁.hom m₂.hom) (u : (a.eval e).obj p₁),
            HEq ((a.eval e).map m₁ u) ((a.eval e).map m₂ (cast (congrArg (a.eval e).obj hp) u))
              := by
          rintro p₁ p₂ _ _ rfl rfl m₁ m₂ hm u
          exact heq_of_eq (map_eq_of_hom_eq (a.eval e) (eq_of_heq hm) u)
        have hmid : (yoneda.map y₁.val).mapElements.obj
            ((yoneda.map g.hom.unop).mapElements.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) = y₂ :=
          el_ext_rfl (by
            change (𝟙 y₂.obj.unop ≫ g.hom.unop) ≫ y₁.val = y₂.val
            rw [Category.id_comp]; exact g.map_val)
        exact haux hobj₁ hmid _ g (heq_of_eq rfl) z
      have hcast_heq : ∀ {α β : Type w} (h : α = β) (u : α), HEq (cast h u) u := by
        rintro α _ rfl u; rfl
      refine eq_of_heq ((hcast_heq _ _).trans (hheq.trans (hcast_heq _ _).symm))
    have hEq₁ : ((codeHS (elHS a)).eval e).obj y₁ = (a.eval e).obj y₁ :=
      (congrArg (fun F : PshTy (yoneda.obj y₁.obj.unop) ↦
        F.obj (elMk y₁.obj (𝟙 y₁.obj.unop))) hnat₁.symm).trans (congrArg (a.eval e).obj hobj₁)
    have hEq₂ : ((codeHS (elHS a)).eval e).obj y₂ = (a.eval e).obj y₂ :=
      (congrArg (fun F : PshTy (yoneda.obj y₂.obj.unop) ↦
        F.obj (elMk y₂.obj (𝟙 y₂.obj.unop))) hnat₂.symm).trans (congrArg (a.eval e).obj hobj₂)
    change cast _ ((a.eval (elemRestrict e y₁.val.op)).map _ x) =
      (ConcreteCategory.hom (eqToHom hEq₂.symm))
        ((a.eval e).map g ((ConcreteCategory.hom (eqToHom hEq₁)) x))
    rw [hEqApp hEq₁ x, hEqApp hEq₂.symm ((a.eval e).map g _)]
    exact hstep _ hnat₁ _ hnat₂ hnatg x

end UniverseStrict

section ProductUniverseStrict

variable {D : Type u} [Category.{v} D]

private local instance instDMUnivFib (X : (Cube × D)ᵒᵖ) :
    DeMorganAlgebra ((productInterval D).carrier.obj X) :=
  (productInterval D).algebra X

/-- `codeFibTy` commutes strictly with context substitution. -/
theorem codeFibTy_substFibTy {Γ Δ : PshCtx.{u, v, w₁} (Cube × D)} (σ : Δ ⟶ Γ)
    (A : FibTy.{u, v, w₁, w} (productInterval D) Γ) :
    substTm σ (codeFibTy A) = codeFibTy (substFibTy σ A) := by
  apply PshTm.ext
  funext e
  apply FibTy.ext
  · exact congrArg (fun t : PshTm Δ (hsUniverseTy.{u, v, w, w₁} Δ) ↦ t.eval e)
      (codeHS_substTy σ A.ty)
  · have hty : ((substTm σ (codeFibTy A)).eval e).ty =
        ((codeFibTy (substFibTy σ A)).eval e).ty :=
      congrArg (fun t : PshTm Δ (hsUniverseTy.{u, v, w, w₁} Δ) ↦ t.eval e)
        (codeHS_substTy σ A.ty)
    have hstep : ∀ (F₁ F₂ : PshTy (yoneda.obj e.obj.unop)) (hF : F₁ = F₂)
        (c₁ : CompStruct (productInterval D) (yoneda.obj e.obj.unop) F₁)
        (c₂ : CompStruct (productInterval D) (yoneda.obj e.obj.unop) F₂),
        (∀ {X : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) (yoneda.obj e.obj.unop) X)
          (φ : (productInterval D).facePresheaf.obj X)
          (u : PartialLine (productInterval D) F₁ γ φ)
          (a₀ : F₁.obj (γ.elem (𝟙 X) ⊥))
          (ha₀ : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
            (hf : ((productInterval D).faceSieve φ).arrows f.unop),
            F₁.map (γ.homBot f) a₀ = u.atI f ⊥ hf),
          HEq (c₁.comp γ φ u a₀ ha₀)
            (c₂.comp γ φ (cast (by rw [hF]) u) (cast (by rw [hF]) a₀) (by
              have aux : ∀ {G₁ G₂ : PshTy (yoneda.obj e.obj.unop)} (hG : G₁ = G₂)
                  (u' : PartialLine (productInterval D) G₁ γ φ) (a' : G₁.obj (γ.elem (𝟙 X) ⊥))
                  (ha' : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
                    (hf : ((productInterval D).faceSieve φ).arrows f.unop),
                    G₁.map (γ.homBot f) a' = u'.atI f ⊥ hf)
                  {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
                  (hf : ((productInterval D).faceSieve φ).arrows f.unop),
                  G₂.map (γ.homBot f) (cast (by rw [hG]) a') =
                    (cast (by rw [hG]) u' : PartialLine (productInterval D) G₂ γ φ).atI f ⊥ hf := by
                rintro G₁ _ rfl u' a' ha' Y f hf; exact ha' f hf
              exact fun {Y} f hf ↦ aux hF u a₀ ha₀ f hf))) →
        HEq c₁ c₂ := by
      rintro F₁ _ rfl c₁ c₂ hcomp
      apply heq_of_eq; apply CompStruct.ext; funext X γ φ u a₀ ha₀
      exact eq_of_heq (hcomp γ φ u a₀ ha₀)
    refine hstep _ _ hty _ _ fun {X} γ φ u a₀ ha₀ ↦ ?_
    have hcast_eq : ∀ {α β : Type w} (h : α = β) (x : α), HEq (cast h x) x := by
      rintro α _ rfl x; rfl
    have hγ : liftYonedaPath (σ.mapElements.obj e) γ = (liftYonedaPath e γ).postcomp σ := by
      apply CtxPath.ext; funext Y f r
      exact (NatTrans.naturality_apply σ (γ.atI f r).op e.val).symm
    have hcomp_cast : ∀ {G : PshCtx.{u, v, w₁} (Cube × D)} {T₁ T₂ : PshTy.{u, v, w₁, w} G}
        (hT : T₁ = T₂) (c : CompStruct (productInterval D) G T₂)
        {Z : (Cube × D)ᵒᵖ} (p : CtxPath (productInterval D) G Z)
        (ψ : (productInterval D).facePresheaf.obj Z)
        (v : PartialLine (productInterval D) T₁ p ψ)
        (b₀ : T₁.obj (p.elem (𝟙 Z) ⊥))
        {hb₀ : ∀ {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
          (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
          T₁.map (p.homBot f) b₀ = v.atI f ⊥ hf},
        HEq ((cast (congrArg (CompStruct (productInterval D) G) hT.symm) c).comp p ψ v b₀ hb₀)
          (c.comp p ψ (cast (by rw [hT]) v) (cast (by rw [hT]) b₀) (by
            have aux : ∀ {S₁ S₂ : PshTy G} (hS : S₁ = S₂)
                (v' : PartialLine (productInterval D) S₁ p ψ) (b' : S₁.obj (p.elem (𝟙 Z) ⊥))
                (hb' : ∀ {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
                  (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
                  S₁.map (p.homBot f) b' = v'.atI f ⊥ hf)
                {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
                (hf : ((productInterval D).faceSieve ψ).arrows f.unop),
                S₂.map (p.homBot f) (cast (by rw [hS]) b') =
                  (cast (by rw [hS]) v' : PartialLine (productInterval D) S₂ p ψ).atI f ⊥ hf := by
              rintro S₁ _ rfl v' b' hb' Y f hf; exact hb' f hf
            exact fun {Y} f hf ↦ aux hT v b₀ hb₀ f hf)) := by
      rintro G T₁ _ rfl c Z p ψ v b₀ hb₀; rfl
    have hmap_el : ∀ (y : (yoneda.obj e.obj.unop).Elements)
        (z₁ : ((codeHS A.ty).eval (σ.mapElements.obj e)).obj y)
        (z₂ : ((codeHS (substTy σ A.ty)).eval e).obj y) (hz : HEq z₁ z₂),
        HEq ((elHSPullbackIso (codeHS A.ty) (σ.mapElements.obj e)).inv.app y z₁)
          ((elHSPullbackIso (codeHS (substTy σ A.ty)) e).inv.app y z₂) := by
      intro y z₁ z₂ hz
      rw [elHSPullbackIso_inv_apply, elHSPullbackIso_inv_apply]
      refine (hcast_eq _ _).trans ((?_ : HEq _ _).trans (hcast_eq _ _).symm)
      have heq1 : elemRestrict (σ.mapElements.obj e) y.val.op =
          σ.mapElements.obj (elemRestrict e y.val.op) :=
        el_ext_rfl (NatTrans.naturality_apply σ y.val.op e.val).symm
      have heq2 : elemRestrict (σ.mapElements.obj e) (𝟙 y.obj.unop ≫ y.val).op =
          σ.mapElements.obj (elemRestrict e (𝟙 y.obj.unop ≫ y.val).op) :=
        el_ext_rfl (NatTrans.naturality_apply σ (𝟙 y.obj.unop ≫ y.val).op e.val).symm
      have haux : ∀ {p₁ p₂ q₁ q₂ : Γ.Elements} (hp : p₁ = q₁) (hq : p₂ = q₂)
          (m₁ : p₁ ⟶ p₂) (m₂ : q₁ ⟶ q₂) (hm : HEq m₁.hom m₂.hom)
          (w₁ : A.ty.obj p₁) (w₂ : A.ty.obj q₁) (hw : HEq w₁ w₂),
          HEq (A.ty.map m₁ w₁) (A.ty.map m₂ w₂) := by
        rintro p₁ p₂ _ _ rfl rfl m₁ m₂ hm w₁ _ rfl
        exact heq_of_eq (map_eq_of_hom_eq A.ty (eq_of_heq hm) w₁)
      exact haux heq1 heq2 _ _ (heq_of_eq rfl) z₁ z₂ hz
    have hmap_hom : ∀ (y : (yoneda.obj e.obj.unop).Elements)
        (z₁ : (elHSPullback (codeHS A.ty) (σ.mapElements.obj e)).obj y)
        (z₂ : (elHSPullback (codeHS (substTy σ A.ty)) e).obj y) (hz : HEq z₁ z₂),
        HEq ((elHSPullbackIso (codeHS A.ty) (σ.mapElements.obj e)).hom.app y z₁)
          ((elHSPullbackIso (codeHS (substTy σ A.ty)) e).hom.app y z₂) := by
      intro y z₁ z₂ hz
      rw [elHSPullbackIso_hom_apply, elHSPullbackIso_hom_apply]
      have heq1 : elemRestrict (σ.mapElements.obj e) (𝟙 y.obj.unop ≫ y.val).op =
          σ.mapElements.obj (elemRestrict e (𝟙 y.obj.unop ≫ y.val).op) :=
        el_ext_rfl (NatTrans.naturality_apply σ (𝟙 y.obj.unop ≫ y.val).op e.val).symm
      have heq2 : elemRestrict (σ.mapElements.obj e) y.val.op =
          σ.mapElements.obj (elemRestrict e y.val.op) :=
        el_ext_rfl (NatTrans.naturality_apply σ y.val.op e.val).symm
      have haux : ∀ {p₁ p₂ q₁ q₂ : Γ.Elements} (hp : p₁ = q₁) (hq : p₂ = q₂)
          (m₁ : p₁ ⟶ p₂) (m₂ : q₁ ⟶ q₂) (hm : HEq m₁.hom m₂.hom)
          (w₁ : A.ty.obj p₁) (w₂ : A.ty.obj q₁) (hw : HEq w₁ w₂),
          HEq (A.ty.map m₁ w₁) (A.ty.map m₂ w₂) := by
        rintro p₁ p₂ _ _ rfl rfl m₁ m₂ hm w₁ _ rfl
        exact heq_of_eq (map_eq_of_hom_eq A.ty (eq_of_heq hm) w₁)
      exact haux heq1 heq2 _ _ (heq_of_eq rfl) _ _
        ((hcast_eq _ _).trans (hz.trans (hcast_eq _ _).symm))
    let u1 : PartialLine (productInterval D) (elHS (codeHS A.ty))
        (liftYonedaPath (σ.mapElements.obj e) γ) φ :=
      { atI := fun {Y} f r hf ↦
          (elHSPullbackIso (codeHS A.ty) (σ.mapElements.obj e)).inv.app (γ.elem f r) (u.atI f r hf)
        natural := fun {Y Z} f g r hf ↦
          (NatTrans.naturality_apply (elHSPullbackIso (codeHS A.ty) (σ.mapElements.obj e)).inv
            (γ.homComp f g r) (u.atI f r hf)).symm.trans
            (congrArg _ (u.natural f g r hf)) }
    let b1 : (elHS (codeHS A.ty)).obj ((liftYonedaPath (σ.mapElements.obj e) γ).elem (𝟙 X) ⊥) :=
      (elHSPullbackIso (codeHS A.ty) (σ.mapElements.obj e)).inv.app (γ.elem (𝟙 X) ⊥) a₀
    have hb1 : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
        (hf : ((productInterval D).faceSieve φ).arrows f.unop),
        (elHS (codeHS A.ty)).map ((liftYonedaPath (σ.mapElements.obj e) γ).homBot f) b1 =
          u1.atI f ⊥ hf := fun {Y} f hf ↦
      (NatTrans.naturality_apply (elHSPullbackIso (codeHS A.ty) (σ.mapElements.obj e)).inv
        (γ.homBot f) a₀).symm.trans (congrArg _ (ha₀ f hf))
    let u' : PartialLine (productInterval D) ((codeHS (substTy σ A.ty)).eval e) γ φ :=
      cast (by rw [hty]; rfl) u
    let a' : ((codeHS (substTy σ A.ty)).eval e).obj (γ.elem (𝟙 X) ⊥) :=
      cast (by rw [hty]; rfl) a₀
    have ha' : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
        (hf : ((productInterval D).faceSieve φ).arrows f.unop),
        ((codeHS (substTy σ A.ty)).eval e).map (γ.homBot f) a' = u'.atI f ⊥ hf := by
      have aux : ∀ {G₁ G₂ : PshTy (yoneda.obj e.obj.unop)} (hG : G₁ = G₂)
          (v : PartialLine (productInterval D) G₁ γ φ) (b : G₁.obj (γ.elem (𝟙 X) ⊥))
          (hb : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
            (hf : ((productInterval D).faceSieve φ).arrows f.unop),
            G₁.map (γ.homBot f) b = v.atI f ⊥ hf)
          {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
          (hf : ((productInterval D).faceSieve φ).arrows f.unop),
          G₂.map (γ.homBot f) (cast (by rw [hG]) b) =
            (cast (by rw [hG]) v : PartialLine (productInterval D) G₂ γ φ).atI f ⊥ hf := by
        rintro G₁ _ rfl v b hb Y f hf; exact hb f hf
      exact fun {Y} f hf ↦ aux hty u a₀ ha₀ f hf
    let u2 : PartialLine (productInterval D) (elHS (codeHS (substTy σ A.ty)))
        (liftYonedaPath e γ) φ :=
      { atI := fun {Y} f r hf ↦
          (elHSPullbackIso (codeHS (substTy σ A.ty)) e).inv.app (γ.elem f r) (u'.atI f r hf)
        natural := fun {Y Z} f g r hf ↦
          (NatTrans.naturality_apply (elHSPullbackIso (codeHS (substTy σ A.ty)) e).inv
            (γ.homComp f g r) (u'.atI f r hf)).symm.trans
            (congrArg _ (u'.natural f g r hf)) }
    let b2 : (elHS (codeHS (substTy σ A.ty))).obj ((liftYonedaPath e γ).elem (𝟙 X) ⊥) :=
      (elHSPullbackIso (codeHS (substTy σ A.ty)) e).inv.app (γ.elem (𝟙 X) ⊥) a'
    have hb2 : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
        (hf : ((productInterval D).faceSieve φ).arrows f.unop),
        (elHS (codeHS (substTy σ A.ty))).map ((liftYonedaPath e γ).homBot f) b2 =
          u2.atI f ⊥ hf := fun {Y} f hf ↦
      (NatTrans.naturality_apply (elHSPullbackIso (codeHS (substTy σ A.ty)) e).inv
        (γ.homBot f) a').symm.trans (congrArg _ (ha' f hf))
    refine hmap_hom (γ.elem (𝟙 X) ⊤)
      ((cast (congrArg (CompStruct (productInterval D) Γ) (elHS_codeHS_eq A.ty).symm) A.comp).comp
        (liftYonedaPath (σ.mapElements.obj e) γ) φ u1 b1 hb1)
      ((cast (congrArg (CompStruct (productInterval D) Δ)
        (elHS_codeHS_eq (substTy σ A.ty)).symm) (substCompStruct σ A.comp)).comp
        (liftYonedaPath e γ) φ u2 b2 hb2) ?_
    refine (hcomp_cast (elHS_codeHS_eq A.ty) A.comp
      (liftYonedaPath (σ.mapElements.obj e) γ) φ u1 b1 (hb₀ := hb1)).trans ?_
    refine (?_ : HEq _ _).trans (hcomp_cast (elHS_codeHS_eq (substTy σ A.ty))
      (substCompStruct σ A.comp) (liftYonedaPath e γ) φ u2 b2 (hb₀ := hb2)).symm
    rw [substCompStruct_comp]
    have hcast_hb : ∀ {G : PshCtx.{u, v, w₁} (Cube × D)} {S₁ S₂ : PshTy.{u, v, w₁, w} G}
        (hS : S₁ = S₂) (p : CtxPath (productInterval D) G X)
        (v' : PartialLine (productInterval D) S₁ p φ) (b' : S₁.obj (p.elem (𝟙 X) ⊥))
        (hb' : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
          (hf : ((productInterval D).faceSieve φ).arrows f.unop),
          S₁.map (p.homBot f) b' = v'.atI f ⊥ hf)
        {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
        (hf : ((productInterval D).faceSieve φ).arrows f.unop),
        S₂.map (p.homBot f) (cast (by rw [hS]) b') =
          (cast (by rw [hS]) v' : PartialLine (productInterval D) S₂ p φ).atI f ⊥ hf := by
      rintro G S₁ _ rfl p v' b' hb' Y f hf; exact hb' f hf
    refine A.comp.comp_congr hγ rfl ?_ ?_
      (fun {Y} f hf ↦ hcast_hb (elHS_codeHS_eq A.ty) _ u1 b1 hb1 f hf)
      (fun {Y} f hf ↦ hcast_hb (elHS_codeHS_eq (substTy σ A.ty)) _ u2 b2 hb2 f hf)
    · refine PartialLine.heq_of_atI_heq hγ rfl fun {Y} f r hf₁ hf₂ ↦ ?_
      have hcu : ∀ {G₁ G₂ : PshTy (yoneda.obj e.obj.unop)} (hG : G₁ = G₂)
          (v : PartialLine (productInterval D) G₁ γ φ),
          HEq (v.atI f r hf₁)
            ((cast (by rw [hG]) v : PartialLine (productInterval D) G₂ γ φ).atI f r hf₂) := by
        rintro G₁ _ rfl v; rfl
      have hcv : ∀ {G : PshCtx.{u, v, w₁} (Cube × D)} {T₁ T₂ : PshTy.{u, v, w₁, w} G}
          (hT : T₁ = T₂) {p : CtxPath (productInterval D) G X}
          (v : PartialLine (productInterval D) T₁ p φ),
          HEq ((cast (by rw [hT]) v : PartialLine (productInterval D) T₂ p φ).atI f r hf₁)
            (v.atI f r hf₁) := by
        rintro G T₁ _ rfl p v; rfl
      refine (hcv (elHS_codeHS_eq A.ty) u1).trans ?_
      refine (hmap_el (γ.elem f r) _ _ (hcu hty u)).trans ?_
      exact (hcv (elHS_codeHS_eq (substTy σ A.ty)) u2).symm
    · refine (hcast_eq _ _).trans ?_
      refine (hmap_el (γ.elem (𝟙 X) ⊥) a₀ a' (hcast_eq _ a₀).symm).trans ?_
      exact (hcast_eq _ _).symm

/-- Lift a fibrant type over `yoneda.obj X.unop` along `uliftFunctor.{w₁, v}`. -/
private def uliftYonedaFibTy {X : (Cube × D)ᵒᵖ}
    (A : FibTy.{u, v, v, w} (productInterval D) (yoneda.obj X.unop)) :
    FibTy.{u, v, max v w₁, w} (productInterval D)
      (yoneda.obj X.unop ⋙ uliftFunctor.{w₁, v}) where
  ty :=
    { obj := fun y ↦ A.ty.obj (elMk y.obj y.val.down)
      map := fun g ↦ A.ty.map (elHom g.hom (congrArg ULift.down g.map_val))
      map_id := fun y ↦ A.ty.map_id (elMk y.obj y.val.down)
      map_comp := fun {y₁ y₂ y₃} f g ↦ A.ty.map_comp
        (elHom f.hom (congrArg ULift.down f.map_val) :
          elMk y₁.obj y₁.val.down ⟶ elMk y₂.obj y₂.val.down)
        (elHom g.hom (congrArg ULift.down g.map_val) :
          elMk y₂.obj y₂.val.down ⟶ elMk y₃.obj y₃.val.down) }
  comp :=
    { comp := fun {Z} γ φ u a₀ ha₀ ↦
        let γ' : CtxPath (productInterval D) (yoneda.obj X.unop) Z :=
          { atI := fun f r ↦ (γ.atI f r).down
            natural := fun f g r ↦ congrArg ULift.down (γ.natural f g r) }
        A.comp.comp γ' φ
          { atI := fun f r hf ↦ u.atI f r hf
            natural := fun f g r hf ↦ u.natural f g r hf } a₀ (fun f hf ↦ ha₀ f hf)
      comp_face := fun {_Z} γ φ u a₀ ha₀ {_Y} f hf ↦
        A.comp.comp_face
          { atI := fun f r ↦ (γ.atI f r).down
            natural := fun f g r ↦ congrArg ULift.down (γ.natural f g r) } φ
          { atI := fun f r hf ↦ u.atI f r hf
            natural := fun f g r hf ↦ u.natural f g r hf } a₀ (fun f hf ↦ ha₀ f hf) f hf
      comp_natural := fun {_Z _W} γ φ u a₀ ha₀ h ↦
        A.comp.comp_natural
          { atI := fun f r ↦ (γ.atI f r).down
            natural := fun f g r ↦ congrArg ULift.down (γ.natural f g r) } φ
          { atI := fun f r hf ↦ u.atI f r hf
            natural := fun f g r hf ↦ u.natural f g r hf } a₀ (fun f hf ↦ ha₀ f hf) h }

/-- Evaluating `codeFibTy (uliftYonedaFibTy A)` at `⟨X, ULift.up (𝟙 X.unop)⟩` recovers `A`. -/
private theorem codeFibTy_uliftYonedaFibTy_eval_id {X : (Cube × D)ᵒᵖ}
    (A : FibTy.{u, v, v, w} (productInterval D) (yoneda.obj X.unop)) :
    (codeFibTy (uliftYonedaFibTy.{u, v, w, w₁} A)).eval
        (elMk X (ULift.up (𝟙 X.unop))) = A := by
  let e₀ : (yoneda.obj X.unop ⋙ uliftFunctor.{w₁, v}).Elements := elMk X (ULift.up (𝟙 X.unop))
  have hty : ((codeFibTy (uliftYonedaFibTy.{u, v, w, w₁} A)).eval e₀).ty = A.ty := by
    refine CategoryTheory.Functor.ext (fun y ↦ ?_) fun y₁ y₂ g ↦ ?_
    · exact congrArg A.ty.obj (el_ext_rfl (Category.comp_id y.val))
    · refine TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ ?_
      have he₁ : elMk y₁.obj (y₁.val ≫ 𝟙 X.unop) = y₁ := el_ext_rfl (Category.comp_id y₁.val)
      have he₂ : elMk y₂.obj (y₂.val ≫ 𝟙 X.unop) = y₂ := el_ext_rfl (Category.comp_id y₂.val)
      have hEqApp : ∀ {α β : Type w} (h : α = β) (z : α),
          (ConcreteCategory.hom (eqToHom h)) z = cast h z := by
        rintro α _ rfl z; rfl
      have haux : ∀ {p₁ p₂ q₁ q₂ : (yoneda.obj X.unop).Elements} (hp : p₁ = q₁) (hq : p₂ = q₂)
          (m₁ : p₁ ⟶ p₂) (m₂ : q₁ ⟶ q₂) (hm : HEq m₁.hom m₂.hom) (z : A.ty.obj p₁),
          A.ty.map m₁ z = cast (congrArg A.ty.obj hq.symm)
            (A.ty.map m₂ (cast (congrArg A.ty.obj hp) z)) := by
        rintro p₁ p₂ _ _ rfl rfl m₁ m₂ hm z
        exact map_eq_of_hom_eq A.ty (eq_of_heq hm) z
      change A.ty.map _ x = (ConcreteCategory.hom (eqToHom (congrArg A.ty.obj he₂.symm)))
        (A.ty.map g ((ConcreteCategory.hom (eqToHom (congrArg A.ty.obj he₁))) x))
      rw [hEqApp (congrArg A.ty.obj he₁) x, hEqApp (congrArg A.ty.obj he₂.symm)]
      exact haux he₁ he₂ _ g (heq_of_eq rfl) x
  apply FibTy.ext
  · exact hty
  · have hstep : ∀ (F₁ F₂ : PshTy (yoneda.obj X.unop)) (hF : F₁ = F₂)
        (c₁ : CompStruct (productInterval D) (yoneda.obj X.unop) F₁)
        (c₂ : CompStruct (productInterval D) (yoneda.obj X.unop) F₂),
        (∀ {Z : (Cube × D)ᵒᵖ} (γ : CtxPath (productInterval D) (yoneda.obj X.unop) Z)
          (φ : (productInterval D).facePresheaf.obj Z)
          (u : PartialLine (productInterval D) F₁ γ φ)
          (a₀ : F₁.obj (γ.elem (𝟙 Z) ⊥))
          (ha₀ : ∀ {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
            (hf : ((productInterval D).faceSieve φ).arrows f.unop),
            F₁.map (γ.homBot f) a₀ = u.atI f ⊥ hf),
          HEq (c₁.comp γ φ u a₀ ha₀)
            (c₂.comp γ φ (cast (by rw [hF]) u) (cast (by rw [hF]) a₀) (by
              have aux : ∀ {G₁ G₂ : PshTy (yoneda.obj X.unop)} (hG : G₁ = G₂)
                  (u' : PartialLine (productInterval D) G₁ γ φ) (a' : G₁.obj (γ.elem (𝟙 Z) ⊥))
                  (ha' : ∀ {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
                    (hf : ((productInterval D).faceSieve φ).arrows f.unop),
                    G₁.map (γ.homBot f) a' = u'.atI f ⊥ hf)
                  {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
                  (hf : ((productInterval D).faceSieve φ).arrows f.unop),
                  G₂.map (γ.homBot f) (cast (by rw [hG]) a') =
                    (cast (by rw [hG]) u' : PartialLine (productInterval D) G₂ γ φ).atI f ⊥ hf := by
                rintro G₁ _ rfl u' a' ha' Y f hf; exact ha' f hf
              exact fun {Y} f hf ↦ aux hF u a₀ ha₀ f hf))) →
        HEq c₁ c₂ := by
      rintro F₁ _ rfl c₁ c₂ hcomp
      apply heq_of_eq; apply CompStruct.ext; funext Z γ φ u a₀ ha₀
      exact eq_of_heq (hcomp γ φ u a₀ ha₀)
    refine hstep _ _ hty _ _ fun {Z} γ φ u a₀ ha₀ ↦ ?_
    have hcast_eq : ∀ {α β : Type w} (h : α = β) (x : α), HEq (cast h x) x := by
      rintro α _ rfl x; rfl
    have hcomp_cast : ∀ {G : PshCtx.{u, v, max v w₁} (Cube × D)} {T₁ T₂ : PshTy.{u, v, max v w₁,
      w} G}
        (hT : T₁ = T₂) (c : CompStruct (productInterval D) G T₂)
        (p : CtxPath (productInterval D) G Z)
        (v : PartialLine (productInterval D) T₁ p φ) (b₀ : T₁.obj (p.elem (𝟙 Z) ⊥))
        (hb₀ : ∀ {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
          (hf : ((productInterval D).faceSieve φ).arrows f.unop),
          T₁.map (p.homBot f) b₀ = v.atI f ⊥ hf),
        HEq ((cast (congrArg (CompStruct (productInterval D) G) hT.symm) c).comp p φ v b₀ hb₀)
          (c.comp p φ (cast (by rw [hT]) v) (cast (by rw [hT]) b₀) (by
            have aux : ∀ {S₁ S₂ : PshTy G} (hS : S₁ = S₂)
                (v' : PartialLine (productInterval D) S₁ p φ) (b' : S₁.obj (p.elem (𝟙 Z) ⊥))
                (hb' : ∀ {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
                  (hf : ((productInterval D).faceSieve φ).arrows f.unop),
                  S₁.map (p.homBot f) b' = v'.atI f ⊥ hf)
                {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
                (hf : ((productInterval D).faceSieve φ).arrows f.unop),
                S₂.map (p.homBot f) (cast (by rw [hS]) b') =
                  (cast (by rw [hS]) v' : PartialLine (productInterval D) S₂ p φ).atI f ⊥ hf := by
              rintro S₁ _ rfl v' b' hb' Y f hf; exact hb' f hf
            exact fun {Y} f hf ↦ aux hT v b₀ hb₀ f hf)) := by
      rintro G T₁ _ rfl c p v b₀ hb₀; rfl
    have hmap_id_heq : ∀ {q₁ q₂ : (yoneda.obj X.unop).Elements} (hq : q₁ = q₂)
        (m : q₁ ⟶ q₂) (hm : HEq m.hom (𝟙 q₁.obj)) (x : A.ty.obj q₁),
        HEq (A.ty.map m x) x := by
      rintro q₁ _ rfl m hm x
      have : m = 𝟙 q₁ := Functor.Elements.Hom.ext (eq_of_heq hm)
      rw [this, map_id_apply]
    let UA := uliftYonedaFibTy.{u, v, w, w₁} A
    have hinv_id : ∀ (y : (yoneda.obj X.unop).Elements) (z : ((codeHS UA.ty).eval e₀).obj y),
        HEq ((elHSPullbackIso (codeHS UA.ty) e₀).inv.app y z) z := by
      intro y z
      rw [elHSPullbackIso_inv_apply]
      refine (hcast_eq _ _).trans ?_
      dsimp only [UA, uliftYonedaFibTy, e₀]
      refine hmap_id_heq (el_ext_rfl (by simp [e₀])) _ ?_ z
      exact heq_of_eq rfl
    have hhom_id : ∀ (y : (yoneda.obj X.unop).Elements)
      (z : (elHSPullback (codeHS UA.ty) e₀).obj y),
        HEq ((elHSPullbackIso (codeHS UA.ty) e₀).hom.app y z) z := by
      intro y z
      have hinv := congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
        (congrArg (NatTrans.app · y) (elHSPullbackIso (codeHS UA.ty) e₀).hom_inv_id))) z
      exact (hinv_id y ((elHSPullbackIso (codeHS UA.ty) e₀).hom.app y z)).symm.trans
        (heq_of_eq hinv)
    let u1 : PartialLine (productInterval D) (elHS (codeHS UA.ty)) (liftYonedaPath e₀ γ) φ :=
      { atI := fun {Y} f r hf ↦
          (elHSPullbackIso (codeHS UA.ty) e₀).inv.app (γ.elem f r) (u.atI f r hf)
        natural := fun {Y W} f g r hf ↦
          (NatTrans.naturality_apply (elHSPullbackIso (codeHS UA.ty) e₀).inv
            (γ.homComp f g r) (u.atI f r hf)).symm.trans (congrArg _ (u.natural f g r hf)) }
    let b1 : (elHS (codeHS UA.ty)).obj ((liftYonedaPath e₀ γ).elem (𝟙 Z) ⊥) :=
      (elHSPullbackIso (codeHS UA.ty) e₀).inv.app (γ.elem (𝟙 Z) ⊥) a₀
    have hb1 : ∀ {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
        (hf : ((productInterval D).faceSieve φ).arrows f.unop),
        (elHS (codeHS UA.ty)).map ((liftYonedaPath e₀ γ).homBot f) b1 = u1.atI f ⊥ hf :=
      fun {Y} f hf ↦ (NatTrans.naturality_apply (elHSPullbackIso (codeHS UA.ty) e₀).inv
        (γ.homBot f) a₀).symm.trans (congrArg _ (ha₀ f hf))
    refine (hhom_id (γ.elem (𝟙 Z) ⊤)
      ((cast (congrArg (CompStruct (productInterval D) _) (elHS_codeHS_eq UA.ty).symm) UA.comp).comp
        (liftYonedaPath e₀ γ) φ u1 b1 hb1)).trans ?_
    refine (hcomp_cast (elHS_codeHS_eq UA.ty) UA.comp (liftYonedaPath e₀ γ) u1 b1 hb1).trans ?_
    have hγ : (⟨fun f r ↦ ((liftYonedaPath e₀ γ).atI f r).down,
        fun f g r ↦ congrArg ULift.down ((liftYonedaPath e₀ γ).natural f g r)⟩ :
        CtxPath (productInterval D) (yoneda.obj X.unop) Z) = γ := by
      apply CtxPath.ext; funext Y f r
      exact Category.comp_id (γ.atI f r)
    dsimp only [UA, uliftYonedaFibTy]
    refine A.comp.comp_congr hγ rfl ?_ ?_ _ (by
      have aux : ∀ {G₁ G₂ : PshTy (yoneda.obj X.unop)} (hG : G₁ = G₂)
          (v' : PartialLine (productInterval D) G₁ γ φ) (b' : G₁.obj (γ.elem (𝟙 Z) ⊥))
          (hb' : ∀ {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
            (hf : ((productInterval D).faceSieve φ).arrows f.unop),
            G₁.map (γ.homBot f) b' = v'.atI f ⊥ hf)
          {Y : (Cube × D)ᵒᵖ} (f : Z ⟶ Y)
          (hf : ((productInterval D).faceSieve φ).arrows f.unop),
          G₂.map (γ.homBot f) (cast (by rw [hG]) b') =
            (cast (by rw [hG]) v' : PartialLine (productInterval D) G₂ γ φ).atI f ⊥ hf := by
        rintro G₁ _ rfl v' b' hb' Y f hf; exact hb' f hf
      exact fun {Y} f hf ↦ aux hty u a₀ ha₀ f hf)
    · refine PartialLine.heq_of_atI_heq hγ rfl fun {Y} f r hf₁ hf₂ ↦ ?_
      have hcv : ∀ {T₁ T₂ : PshTy.{u, v, max v w₁, w} _} (hT : T₁ = T₂)
          (v' : PartialLine (productInterval D) T₁ (liftYonedaPath e₀ γ) φ),
          HEq ((cast (by rw [hT]) v' :
            PartialLine (productInterval D) T₂ (liftYonedaPath e₀ γ) φ).atI f r hf₁)
            (v'.atI f r hf₁) := by
        rintro T₁ _ rfl v'; rfl
      have hcu : ∀ {G₁ G₂ : PshTy (yoneda.obj X.unop)} (hG : G₁ = G₂)
          (v' : PartialLine (productInterval D) G₁ γ φ),
          HEq (v'.atI f r hf₁)
            ((cast (by rw [hG]) v' : PartialLine (productInterval D) G₂ γ φ).atI f r hf₂) := by
        rintro G₁ _ rfl v'; rfl
      exact (hcv (elHS_codeHS_eq UA.ty) u1).trans ((hinv_id (γ.elem f r) (u.atI f r hf₁)).trans
        (hcu hty u))
    · exact (hcast_eq _ _).trans ((hinv_id (γ.elem (𝟙 Z) ⊥) a₀).trans (hcast_eq _ _).symm)

/-- Strict `η`-law for `𝒰^ω_f`: `codeFibTy ⟨elFib v, compFib v⟩ = v`. -/
theorem codeFibTy_elFib_compFib {Γ : PshCtx.{u, v, max v w₁} (Cube × D)}
    (v : PshTm Γ (fibUniverseTy.{u, v, w, max v w₁} (productInterval D) Γ)) :
    codeFibTy ⟨elFib v, compFib v⟩ = v := by
  apply PshTm.ext
  funext e
  let σ : yoneda.obj e.obj.unop ⋙ uliftFunctor.{w₁, v} ⟶ Γ := yonedaElemMap e
  let UA := uliftYonedaFibTy.{u, v, w, w₁} (v.eval e)
  have hsub : substTm σ v = codeFibTy UA := by
    apply PshTm.ext; funext y
    let e₀ : (yoneda.obj e.obj.unop ⋙ uliftFunctor.{w₁, v}).Elements :=
      elMk e.obj (ULift.up (𝟙 e.obj.unop))
    have hnat1 : substFibTy (yoneda.map y.val.down) (v.eval e) = (substTm σ v).eval y :=
      v.naturality (homRestrict e y.val.down.op)
    have hnat2 : substFibTy (yoneda.map y.val.down) ((codeFibTy UA).eval e₀) =
        (codeFibTy UA).eval y :=
      (codeFibTy UA).naturality (elHom y.val.down.op (by
        change ULift.up (y.val.down ≫ 𝟙 e.obj.unop) = y.val
        rw [Category.comp_id]; rfl) : e₀ ⟶ y)
    have hid0 : (codeFibTy UA).eval e₀ = v.eval e :=
      codeFibTy_uliftYonedaFibTy_eval_id (v.eval e)
    exact hnat1.symm.trans ((congrArg (substFibTy (yoneda.map y.val.down)) hid0.symm).trans hnat2)
  have hchain : substTm σ (codeFibTy ⟨elFib v, compFib v⟩) = substTm σ v := by
    rw [codeFibTy_substFibTy]
    have hfib : substFibTy σ ⟨elFib v, compFib v⟩ =
        ⟨elFib (substTm σ v), compFib (substTm σ v)⟩ := by
      apply FibTy.ext
      · exact (elFib_substTm σ v).symm
      · exact heq_of_eq (compFib_substTm σ v).symm
    rw [hfib, hsub, fibTy_codeFibTy_eq UA]
  have heval := congrArg (fun t : PshTm _ _ ↦ t.eval (elMk e.obj (ULift.up (𝟙 e.obj.unop)))) hchain
  have hid : σ.mapElements.obj (elMk e.obj (ULift.up (𝟙 e.obj.unop))) = e :=
    el_ext_rfl (by change Γ.map (𝟙 e.obj) e.val = e.val; rw [map_id_apply])
  have hcongr : ∀ {t₁ t₂ : PshTm Γ (fibUniverseTy.{u, v, w, max v w₁} (productInterval D) Γ)}
      {e₁ e₂ : Γ.Elements} (he : e₁ = e₂), t₁.eval e₁ = t₂.eval e₁ → t₁.eval e₂ = t₂.eval e₂ := by
    rintro t₁ t₂ e₁ _ rfl h; exact h
  exact hcongr hid heval

end ProductUniverseStrict

/-! ### Fibrancy of `𝒰^ω_f` (Section 3.2, Line 942) -/

section UniverseFibrancy

private local instance instDMUnivComp (D : Type u) [Category.{v} D] (X : (Cube × D)ᵒᵖ) :
    DeMorganAlgebra ((productInterval D).carrier.obj X) :=
  (productInterval D).algebra X

/-- A partial line of small fibrant types over a face `φ` at stage `X : (Cube × D)ᵒᵖ`. -/
@[ext]
structure UnivPartialLine (D : Type u) [Category.{v} D] (X : (Cube × D)ᵒᵖ)
    (φ : (productInterval D).facePresheaf.obj X) where
  /-- Fibrant type at each morphism `f : X ⟶ Y` in `φ` and interval coordinate `r`. -/
  atI : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y), (productInterval D).carrier.obj Y →
    ((productInterval D).faceSieve φ).arrows f.unop →
    FibTy.{u, v, v, max u v w} (productInterval D) (yoneda.obj Y.unop)
  /-- Naturality along `g : Y ⟶ Z`. -/
  natural : ∀ {Y Z : (Cube × D)ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (r : (productInterval D).carrier.obj Y)
    (hf : ((productInterval D).faceSieve φ).arrows f.unop),
    substFibTy (yoneda.map g.unop) (atI f r hf) =
      atI (f ≫ g) ((productInterval D).carrier.map g r)
        (((productInterval D).faceSieve φ).downward_closed hf g.unop)

/-- Restriction of a `UnivPartialLine` along `h : X ⟶ Y`. -/
@[expose]
def UnivPartialLine.restrict {D : Type u} [Category.{v} D] {X Y : (Cube × D)ᵒᵖ}
    {φ : (productInterval D).facePresheaf.obj X}
    (u : UnivPartialLine.{u, v, w} D X φ) (h : X ⟶ Y) :
    UnivPartialLine.{u, v, w} D Y ((productInterval D).facePresheaf.map h φ) where
  atI f r hf := u.atI (h ≫ f) r hf
  natural {Z W} f g r hf := by
    have h1 := u.natural (h ≫ f) g r hf
    have hcast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
        (h₁ : ((productInterval D).faceSieve φ).arrows q₁.unop)
        (h₂ : ((productInterval D).faceSieve φ).arrows q₂.unop),
        u.atI q₁ ((productInterval D).carrier.map g r) h₁ =
          u.atI q₂ ((productInterval D).carrier.map g r) h₂ := by
      rintro q₁ _ rfl _ _; rfl
    exact h1.trans (hcast ((h ≫ f) ≫ g) (h ≫ (f ≫ g)) (Category.assoc h f g) _ _)

/-- A Kan composition problem in `𝒰^ω_f` at stage `X : (Cube × D)ᵒᵖ`. -/
@[ext]
structure UnivCompProblem (D : Type u) [Category.{v} D] (X : (Cube × D)ᵒᵖ) where
  /-- Face condition `φ`. -/
  face : (productInterval D).facePresheaf.obj X
  /-- Partial line of small fibrant types over `φ`. -/
  line : UnivPartialLine.{u, v, w} D X face
  /-- Base fibrant type at `i = 0`. -/
  base : FibTy.{u, v, v, max u v w} (productInterval D) (yoneda.obj X.unop)
  /-- Boundary agreement of `base` with `line` at `i = 0` on `φ`. -/
  base_face : ∀ {Y : (Cube × D)ᵒᵖ} (f : X ⟶ Y)
    (hf : ((productInterval D).faceSieve face).arrows f.unop),
    substFibTy (yoneda.map f.unop) base =
      line.atI f (@Bot.bot _ ((productInterval D).algebra Y).toBot) hf

/-- Restriction of a `UnivCompProblem` along `h : X ⟶ Y`. -/
@[expose]
def UnivCompProblem.restrict {D : Type u} [Category.{v} D] {X Y : (Cube × D)ᵒᵖ}
    (p : UnivCompProblem.{u, v, w} D X) (h : X ⟶ Y) :
    UnivCompProblem.{u, v, w} D Y where
  face := (productInterval D).facePresheaf.map h p.face
  line := p.line.restrict h
  base := substFibTy (yoneda.map h.unop) p.base
  base_face {Z} f hf := by
    rw [← substFibTy_comp, ← yoneda.map_comp]
    exact p.base_face (h ≫ f) hf

/-- The universal presheaf context of Kan composition inputs in `𝒰^ω_f`. -/
@[expose]
def univCompCtx (D : Type u) [Category.{v} D] :
    PshCtx.{u, v, max u v (max u v w + 1)} (Cube × D) where
  obj X := UnivCompProblem.{u, v, w} D X
  map h := TypeCat.ofHom fun p ↦ p.restrict h
  map_id X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ by
    have hface : (productInterval D).facePresheaf.map (𝟙 X) p.face = p.face := map_id_apply _ _
    have hstep : ∀ (ψ₁ ψ₂ : (productInterval D).facePresheaf.obj X) (hψ : ψ₁ = ψ₂)
        (u₁ : UnivPartialLine.{u, v, w} D X ψ₁) (u₂ : UnivPartialLine.{u, v, w} D X ψ₂)
        (hu : ∀ {Z} (f : X ⟶ Z) (r : (productInterval D).carrier.obj Z)
          (h₁ : ((productInterval D).faceSieve ψ₁).arrows f.unop)
          (h₂ : ((productInterval D).faceSieve ψ₂).arrows f.unop),
          u₁.atI f r h₁ = u₂.atI f r h₂)
        (b₁ b₂ : FibTy.{u, v, v, max u v w} (productInterval D) (yoneda.obj X.unop))
        (hb : b₁ = b₂) (h₁ h₂),
        (⟨ψ₁, u₁, b₁, h₁⟩ : UnivCompProblem.{u, v, w} D X) = ⟨ψ₂, u₂, b₂, h₂⟩ := by
      rintro ψ₁ _ rfl u₁ u₂ hu b₁ _ rfl h₁ h₂
      have hueq : u₁ = u₂ := by
        apply UnivPartialLine.ext; funext Z f r hf; exact hu f r hf hf
      subst hueq; rfl
    refine hstep _ _ hface _ _ (fun {Z} f r h₁ h₂ ↦ ?_) _ _ (by
      change substFibTy (yoneda.map (𝟙 X.unop)) p.base = p.base
      rw [yoneda.map_id, substFibTy_id]) _ _
    have hcast : ∀ (q₁ q₂ : X ⟶ Z) (hq : q₁ = q₂)
        (ha : ((productInterval D).faceSieve p.face).arrows q₁.unop)
        (hb : ((productInterval D).faceSieve p.face).arrows q₂.unop),
        p.line.atI q₁ r ha = p.line.atI q₂ r hb := by
      rintro q₁ _ rfl _ _; rfl
    exact hcast (𝟙 X ≫ f) f (Category.id_comp f) h₁ h₂
  map_comp {X Y Z} h₁ h₂ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ by
    have hface : (productInterval D).facePresheaf.map (h₁ ≫ h₂) p.face =
        (productInterval D).facePresheaf.map h₂ ((productInterval D).facePresheaf.map h₁ p.face) :=
      map_comp_apply _ h₁ h₂ p.face
    have hstep : ∀ (ψ₁ ψ₂ : (productInterval D).facePresheaf.obj Z) (hψ : ψ₁ = ψ₂)
        (u₁ : UnivPartialLine.{u, v, w} D Z ψ₁) (u₂ : UnivPartialLine.{u, v, w} D Z ψ₂)
        (hu : ∀ {W} (f : Z ⟶ W) (r : (productInterval D).carrier.obj W)
          (ha : ((productInterval D).faceSieve ψ₁).arrows f.unop)
          (hb : ((productInterval D).faceSieve ψ₂).arrows f.unop),
          u₁.atI f r ha = u₂.atI f r hb)
        (b₁ b₂ : FibTy.{u, v, v, max u v w} (productInterval D) (yoneda.obj Z.unop))
        (hb : b₁ = b₂) (ha hb'),
        (⟨ψ₁, u₁, b₁, ha⟩ : UnivCompProblem.{u, v, w} D Z) = ⟨ψ₂, u₂, b₂, hb'⟩ := by
      rintro ψ₁ _ rfl u₁ u₂ hu b₁ _ rfl ha hb'
      have hueq : u₁ = u₂ := by
        apply UnivPartialLine.ext; funext W f r hf; exact hu f r hf hf
      subst hueq; rfl
    refine hstep _ _ hface _ _ (fun {W} f r ha hb ↦ ?_) _ _ (by
      change substFibTy (yoneda.map (h₂.unop ≫ h₁.unop)) p.base =
        substFibTy (yoneda.map h₂.unop) (substFibTy (yoneda.map h₁.unop) p.base)
      rw [yoneda.map_comp, substFibTy_comp]) _ _
    have hcast : ∀ (q₁ q₂ : X ⟶ W) (hq : q₁ = q₂)
        (ha' : ((productInterval D).faceSieve p.face).arrows q₁.unop)
        (hb' : ((productInterval D).faceSieve p.face).arrows q₂.unop),
        p.line.atI q₁ r ha' = p.line.atI q₂ r hb' := by
      rintro q₁ _ rfl _ _; rfl
    exact hcast ((h₁ ≫ h₂) ≫ f) (h₁ ≫ (h₂ ≫ f)) (Category.assoc h₁ h₂ f) ha hb

/-- Universal face term `φ` over `univCompCtx D`. -/
private def univCompFace (D : Type u) [Category.{v} D] :
    PshTm (univCompCtx.{u, v, w} D) (faceTy (productInterval D) (univCompCtx.{u, v, w} D)) where
  eval e := e.val.face
  naturality h := congrArg UnivCompProblem.face h.map_val

/-- Shorthand for the restricted universal context `(univCompCtx D, [φ])`. -/
private abbrev univCompFaceCtx (D : Type u) [Category.{v} D] :
    PshCtx.{u, v, max u v (max u v w + 1)} (Cube × D) :=
  extCtx (univCompCtx.{u, v, w} D)
    (isTrueTy.{u, v, max u v (max u v w + 1), 0} (univCompFace.{u, v, w} D))

/-- Universal partial line of fibrant types over `(univCompCtx D, [φ], i : 𝕀)`. -/
private def univCompLineTm (D : Type u) [Category.{v} D] :
    PshTm (extCtx (univCompFaceCtx.{u, v, w} D)
        (intervalTy (productInterval D) (univCompFaceCtx.{u, v, w} D)))
      (fibUniverseTy.{u, v, max u v w, max u v (max u v w + 1)} (productInterval D) _) where
  eval e :=
    e.val.1.1.line.atI (𝟙 e.obj) e.val.2 (by
      have htop : (productInterval D).faceSieve e.val.1.1.face = ⊤ := e.val.1.2.down.down
      rw [htop]; trivial)
  naturality {e₁ e₂} h := by
    have h1 := e₁.val.1.1.line.natural (𝟙 e₁.obj) h.hom e₁.val.2 (by
      have htop : (productInterval D).faceSieve e₁.val.1.1.face = ⊤ := e₁.val.1.2.down.down
      rw [htop]; trivial)
    refine h1.trans ?_
    have hval1 : e₁.val.1.1.restrict h.hom = e₂.val.1.1 :=
      congrArg Sigma.fst (congrArg Sigma.fst h.map_val)
    have hval2 : (productInterval D).carrier.map h.hom e₁.val.2 = e₂.val.2 :=
      eq_of_heq (Sigma.mk.inj_iff.mp h.map_val).2
    have hstep : ∀ (p₁ p₂ : UnivCompProblem.{u, v, w} D e₂.obj) (hp : p₁ = p₂)
        (r₁ r₂ : (productInterval D).carrier.obj e₂.obj) (hr : r₁ = r₂)
        (ha : ((productInterval D).faceSieve p₁.face).arrows (𝟙 e₂.obj).unop)
        (hb : ((productInterval D).faceSieve p₂.face).arrows (𝟙 e₂.obj).unop),
        p₁.line.atI (𝟙 e₂.obj) r₁ ha = p₂.line.atI (𝟙 e₂.obj) r₂ hb := by
      rintro p₁ _ rfl r₁ _ rfl _ _; rfl
    have hcast : ∀ (q₁ q₂ : e₁.obj ⟶ e₂.obj) (hq : q₁ = q₂)
        (ha : ((productInterval D).faceSieve e₁.val.1.1.face).arrows q₁.unop)
        (hb : ((productInterval D).faceSieve e₁.val.1.1.face).arrows q₂.unop),
        e₁.val.1.1.line.atI q₁ ((productInterval D).carrier.map h.hom e₁.val.2) ha =
          e₁.val.1.1.line.atI q₂ ((productInterval D).carrier.map h.hom e₁.val.2) hb := by
      rintro q₁ _ rfl _ _; rfl
    have htop2 :
        ((productInterval D).faceSieve e₁.val.1.1.face).arrows (h.hom ≫ 𝟙 e₂.obj).unop := by
      have htop : (productInterval D).faceSieve e₁.val.1.1.face = ⊤ := e₁.val.1.2.down.down
      rw [htop]; trivial
    refine (hcast (𝟙 e₁.obj ≫ h.hom) (h.hom ≫ 𝟙 e₂.obj) (by simp) _ htop2).trans ?_
    exact hstep (e₁.val.1.1.restrict h.hom) e₂.val.1.1 hval1
      ((productInterval D).carrier.map h.hom e₁.val.2) e₂.val.2 hval2 htop2 _

/-- Universal base fibrant type `A₀` over `univCompCtx D`. -/
private def univCompBaseTm (D : Type u) [Category.{v} D] :
    PshTm (univCompCtx.{u, v, w} D)
      (fibUniverseTy.{u, v, max u v w, max u v (max u v w + 1)} (productInterval D)
        (univCompCtx.{u, v, w} D)) where
  eval e := e.val.base
  naturality h := congrArg UnivCompProblem.base h.map_val

/-- Strict boundary equality at `i = 0` on `[φ]` over `univCompCtx D`. -/
private theorem univCompLineTm_substZero (D : Type u) [Category.{v} D] :
    substTm (substZero.{u, v, max u v (max u v w + 1)} (productInterval D)
        (univCompFaceCtx.{u, v, w} D))
      (univCompLineTm.{u, v, w} D) =
    substTm (projCtx (univCompCtx.{u, v, w} D)
        (isTrueTy.{u, v, max u v (max u v w + 1), 0} (univCompFace.{u, v, w} D)))
      (univCompBaseTm.{u, v, w} D) := by
  apply PshTm.ext
  funext e
  have htop : (productInterval D).faceSieve e.val.1.face = ⊤ := e.val.2.down.down
  have hbf := e.val.1.base_face (𝟙 e.obj) (by rw [htop]; trivial)
  have hid : substFibTy (yoneda.map (𝟙 e.obj).unop) e.val.1.base = e.val.1.base := by
    rw [unop_id, yoneda.map_id, substFibTy_id]
  exact hbf.symm.trans hid

/-- Universal backward-transport equivalence `E[1/i] ⟶ A₀` on `[φ]`. -/
private noncomputable def univCompEquivMap (D : Type u) [Category.{v} D] :
    substTy (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
        (univCompFaceCtx.{u, v, w} D))
      (elFib (univCompLineTm.{u, v, w} D)) ⟶
    substTy (projCtx (univCompCtx.{u, v, w} D)
        (isTrueTy.{u, v, max u v (max u v w + 1), 0} (univCompFace.{u, v, w} D)))
      (elFib (univCompBaseTm.{u, v, w} D)) :=
  backFillTransport (productInterval_isDisjunctive D) (compFib (univCompLineTm.{u, v, w} D)) ≫
    eqToHom (by
      rw [← elFib_substTm, ← elFib_substTm, univCompLineTm_substZero])

private noncomputable def univCompEquivStruct (D : Type u) [Category.{v} D] :
    IsEquivMap (productInterval D) (univCompEquivMap.{u, v, w} D) := by
  have heq : substTy (substZero.{u, v, max u v (max u v w + 1)} (productInterval D)
        (univCompFaceCtx.{u, v, w} D))
      (elFib (univCompLineTm.{u, v, w} D)) =
    substTy (projCtx (univCompCtx.{u, v, w} D)
        (isTrueTy.{u, v, max u v (max u v w + 1), 0} (univCompFace.{u, v, w} D)))
      (elFib (univCompBaseTm.{u, v, w} D)) := by
    rw [← elFib_substTm, ← elFib_substTm, univCompLineTm_substZero]
  have hstep : ∀ {A₁ A₂ : PshTy (univCompFaceCtx.{u, v, w} D)} (hA : A₁ = A₂)
      (f : substTy (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
        (univCompFaceCtx.{u, v, w} D)) (elFib (univCompLineTm.{u, v, w} D)) ⟶ A₁),
      IsEquivMap (productInterval D) f →
      IsEquivMap (productInterval D) (f ≫ eqToHom hA) := by
    rintro A₁ _ rfl f hf
    simpa [eqToHom_refl, Category.comp_id] using hf
  exact hstep heq _ (backFillEquiv (productInterval_isDisjunctive D)
    (compFib (univCompLineTm.{u, v, w} D)))

/-- Universal glued fibrant type encoding the Kan composition operation on `𝒰^ω_f`. -/
private noncomputable def univCompGlueFib (D : Type u) [Category.{v} D] :
    FibTy.{u, v, max u v (max u v w + 1), max u v w}
      (productInterval D) (univCompCtx.{u, v, w} D) :=
  ⟨glueTy (univCompFace.{u, v, w} D)
      (substTy (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
        (univCompFaceCtx.{u, v, w} D)) (elFib (univCompLineTm.{u, v, w} D)))
      (elFib (univCompBaseTm.{u, v, w} D))
      (univCompEquivMap.{u, v, w} D),
   glueCompStruct (univCompFace.{u, v, w} D)
      (substTy (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
        (univCompFaceCtx.{u, v, w} D)) (elFib (univCompLineTm.{u, v, w} D)))
      (elFib (univCompBaseTm.{u, v, w} D))
      (univCompEquivMap.{u, v, w} D)
      (substCompStruct (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
        (univCompFaceCtx.{u, v, w} D)) (compFib (univCompLineTm.{u, v, w} D)))
      (compFib (univCompBaseTm.{u, v, w} D))
      (univCompEquivStruct.{u, v, w} D)⟩

/-- Universal code `univCompTm : Tm (univCompCtx D) 𝒰^ω_f` of the glued fibrant type. -/
private noncomputable def univCompTm (D : Type u) [Category.{v} D] :
    PshTm (univCompCtx.{u, v, w} D)
      (fibUniverseTy.{u, v, max u v w, max u v (max u v w + 1)}
        (productInterval D) (univCompCtx.{u, v, w} D)) :=
  codeFibTy (univCompGlueFib.{u, v, w} D)

/-- Strict face law: restricting `univCompTm` to `[φ]` gives `E[1/i]`. -/
private theorem univCompTm_on_face (D : Type u) [Category.{v} D] :
    substTm (projCtx (univCompCtx.{u, v, w} D)
        (isTrueTy.{u, v, max u v (max u v w + 1), 0} (univCompFace.{u, v, w} D)))
      (univCompTm.{u, v, w} D) =
    substTm (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
        (univCompFaceCtx.{u, v, w} D))
      (univCompLineTm.{u, v, w} D) := by
  dsimp only [univCompTm]
  rw [codeFibTy_substFibTy]
  have hfib : substFibTy (projCtx (univCompCtx.{u, v, w} D)
        (isTrueTy.{u, v, max u v (max u v w + 1), 0} (univCompFace.{u, v, w} D)))
      (univCompGlueFib.{u, v, w} D) =
      ⟨elFib (substTm (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
          (univCompFaceCtx.{u, v, w} D)) (univCompLineTm.{u, v, w} D)),
       compFib (substTm (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
          (univCompFaceCtx.{u, v, w} D)) (univCompLineTm.{u, v, w} D))⟩ := by
    apply FibTy.ext
    · exact (substTy_glueTy_eq _ _ _ _).trans (elFib_substTm _ _).symm
    · have h1 := substCompStruct_glueCompStruct_eq (univCompFace.{u, v, w} D)
        (substTy (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
          (univCompFaceCtx.{u, v, w} D)) (elFib (univCompLineTm.{u, v, w} D)))
        (elFib (univCompBaseTm.{u, v, w} D))
        (univCompEquivMap.{u, v, w} D)
        (substCompStruct (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
          (univCompFaceCtx.{u, v, w} D)) (compFib (univCompLineTm.{u, v, w} D)))
        (compFib (univCompBaseTm.{u, v, w} D))
        (univCompEquivStruct.{u, v, w} D)
      exact h1.trans (heq_of_eq (compFib_substTm
        (substOne.{u, v, max u v (max u v w + 1)} (productInterval D)
          (univCompFaceCtx.{u, v, w} D)) (univCompLineTm.{u, v, w} D)).symm)
  rw [hfib]
  exact codeFibTy_elFib_compFib.{u, v, max u v w, max u v (max u v w + 1)} _

/-- Convert a `PartialLine` into `fibUniverseTy` into a `UnivPartialLine`. -/
private def toUnivPartialLine {D : Type u} [Category.{v} D] {Γ : PshCtx.{u, v, w₁} (Cube × D)}
    {X : (Cube × D)ᵒᵖ} {γ : CtxPath (productInterval D) Γ X}
    {φ : (productInterval D).facePresheaf.obj X}
    (u : PartialLine (productInterval D)
      (fibUniverseTy.{u, v, max u v w, w₁} (productInterval D) Γ) γ φ) :
    UnivPartialLine.{u, v, w} D X φ where
  atI f r hf := u.atI f r hf
  natural f g r hf := u.natural f g r hf

/-- Kan composition structure on the universe of fibrant types `𝒰^ω_f` in `widehat(Cube × D)`
(Section 3.2, line 942; Cohen et al. 2016, §7.2). -/
noncomputable def fibUniverseCompStruct (D : Type u) [Category.{v} D]
    (Γ : PshCtx.{u, v, w₁} (Cube × D)) :
    CompStruct (productInterval D) Γ
      (fibUniverseTy.{u, v, max u v w, w₁} (productInterval D) Γ) where
  comp {X} _ φ u a₀ ha₀ :=
    (univCompTm.{u, v, w} D).eval (elMk X ⟨φ, toUnivPartialLine u, a₀, fun f hf ↦ ha₀ f hf⟩)
  comp_face {X} _ φ u a₀ ha₀ {Y} f hf := by
    let p₁ : UnivCompProblem.{u, v, w} D X := ⟨φ, toUnivPartialLine u, a₀, fun g hg ↦ ha₀ g hg⟩
    let p₂ : UnivCompProblem.{u, v, w} D Y := p₁.restrict f
    let e₁ : (univCompCtx.{u, v, w} D).Elements := elMk X p₁
    let e₂ : (univCompCtx.{u, v, w} D).Elements := elMk Y p₂
    have hnat : substFibTy (yoneda.map f.unop) ((univCompTm.{u, v, w} D).eval e₁) =
        (univCompTm.{u, v, w} D).eval e₂ :=
      (univCompTm.{u, v, w} D).naturality (elHom f rfl : e₁ ⟶ e₂)
    refine hnat.trans ?_
    have htop : (productInterval D).faceSieve p₂.face = ⊤ := by
      refine Sieve.ext fun Z g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      change ((productInterval D).faceSieve φ).arrows (g ≫ f.unop)
      exact ((productInterval D).faceSieve φ).downward_closed hf g
    let eT : (univCompFaceCtx.{u, v, w} D).Elements :=
      elMk Y ⟨p₂, ULift.up (PLift.up htop)⟩
    have hface := congrArg (fun t : PshTm _ _ ↦ t.eval eT) (univCompTm_on_face.{u, v, w} D)
    refine hface.trans ?_
    have hcast : ∀ (q₁ q₂ : X ⟶ Y) (hq : q₁ = q₂)
        (h₁ : ((productInterval D).faceSieve φ).arrows q₁.unop)
        (h₂ : ((productInterval D).faceSieve φ).arrows q₂.unop),
        u.atI q₁ ⊤ h₁ = u.atI q₂ ⊤ h₂ := by
      rintro q₁ _ rfl _ _; rfl
    exact hcast (f ≫ 𝟙 Y) f (Category.comp_id f) _ hf
  comp_natural {X Y} _ φ u a₀ ha₀ h := by
    let b₀ : FibTy.{u, v, v, max u v w} (productInterval D) (yoneda.obj X.unop) := a₀
    let p₁ : UnivCompProblem.{u, v, w} D X := ⟨φ, toUnivPartialLine u, b₀, fun g hg ↦ ha₀ g hg⟩
    let p₂ : UnivCompProblem.{u, v, w} D Y :=
      ⟨(productInterval D).facePresheaf.map h φ, toUnivPartialLine (u.restrict h),
        substFibTy (yoneda.map h.unop) b₀, fun {Z} f hf ↦ by
          rw [← substFibTy_comp, ← yoneda.map_comp]
          exact ha₀ (h ≫ f) hf⟩
    let e₁ : (univCompCtx.{u, v, w} D).Elements := elMk X p₁
    let e₂ : (univCompCtx.{u, v, w} D).Elements := elMk Y p₂
    exact (univCompTm.{u, v, w} D).naturality (elHom h rfl : e₁ ⟶ e₂)

/-- The universe of fibrant types `𝒰^ω_f` packaged as a `FibTy` (Section 3.2, line 942). -/
noncomputable def fibUniverseFibTy (D : Type u) [Category.{v} D]
    (Γ : PshCtx.{u, v, w₁} (Cube × D)) :
    FibTy.{u, v, w₁, max u v (max u v w + 1)} (productInterval D) Γ :=
  ⟨fibUniverseTy.{u, v, max u v w, w₁} (productInterval D) Γ,
   fibUniverseCompStruct.{u, v, w, w₁} D Γ⟩

/-- Section 3.2 (line 942): the universe of fibrant types `𝒰^ω_f` is itself fibrant. -/
theorem fibUniverse_isFibrant (D : Type u) [Category.{v} D]
    (Γ : PshCtx.{u, v, w₁} (Cube × D)) :
    Nonempty (CompStruct (productInterval D) Γ
      (fibUniverseTy.{u, v, max u v w, w₁} (productInterval D) Γ)) :=
  ⟨fibUniverseCompStruct.{u, v, w, w₁} D Γ⟩

end UniverseFibrancy

end Papers.arxiv_1606_05223
