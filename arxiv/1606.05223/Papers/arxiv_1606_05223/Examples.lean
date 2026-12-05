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

public import Papers.arxiv_1606_05223.GcttCubicalOps

/-!
# Section 2 Examples, Fixed-Point Theorems, and Guarded Curry `Y` Combinator

This module formalizes the core internal results of Sections 2.1–2.4 of Birkedal et al. (2016),
*"Guarded Cubical Type Theory: Path Equality for Guarded Recursion"* (`arXiv:1606.05223`),
parametrically over an arbitrary model `M : GcttCwF` (with guarded streams and `zipWith`
commutativity formalized in `Streams.lean`):

## Main definitions

- `GcttCwF.funext`, `GcttCwF.funextApp`: functional extensionality (Section 2.1, line 336).
- `GcttCwF.laterExt`, `GcttCwF.laterExtApp`: extensionality for later types with arbitrary delayed
  substitutions (Example, equation `eq:later_ext`, lines 544–564).
- `GcttCwF.canonicalUnfoldPath`: the canonical unfold path `⟨i⟩ fix^i x. t`
  (Lemma `prop:unfold-lemma`, lines 601–604).
- `GcttCwF.uniqueGuardedFix`: uniqueness of guarded fixed points
  (Proposition `prop:unique-fix`, lines 611–634).
- `GcttCwF.recTy`, `GcttCwF.unfoldRec`, `GcttCwF.foldRec`, `GcttCwF.deltaTerm`, `GcttCwF.yComb`,
  `GcttCwF.yComb_is_fixed_point_combinator`, `GcttCwF.yComb_path_eq_fix`: negative-variance
  recursive type `Rec A`, guarded Curry `Y` combinator, and proof that `Y f ~ f (next (Y f))`
  and `Y ~ fix` (Section 2.4, Proposition `prop:Y-is-fixed-point-combinator`, lines 746–770).

## References

- Lars Birkedal, Aleš Bizjak, Ranald Clouston, Hans Bugge Grathwohl, Bas Spitters, and Andrea
  Vezzosi (2016), *Guarded Cubical Type Theory: Path Equality for Guarded Recursion*,
  `arXiv:1606.05223`, Sections 2.1–2.4.
-/

public section

universe u_c u_s u_t u_m u_i u_f u_d

namespace Papers.arxiv_1606_05223

namespace GcttCwF

variable (M : GcttCwF.{u_c, u_s, u_t, u_m, u_i, u_f, u_d})

/-! ### Shared Congruence and Structural Lemmas -/

theorem heq_next_of_eq {ℓ : Bool} {Γ Δ₁ Δ₂ : M.Ctx}
    {π₁ : M.Sub Δ₁ Γ} {π₂ : M.Sub Δ₂ Γ}
    (hΔ : Δ₁ = Δ₂) (hπ : HEq π₁ π₂)
    {ξ₁ : M.DelSub Γ Δ₁ π₁} {ξ₂ : M.DelSub Γ Δ₂ π₂} (hξ : HEq ξ₁ ξ₂)
    {A₁ : M.Ty ℓ Δ₁} {A₂ : M.Ty ℓ Δ₂} (hA : HEq A₁ A₂)
    {t₁ : M.Tm Δ₁ A₁} {t₂ : M.Tm Δ₂ A₂} (ht : HEq t₁ t₂) :
    HEq (M.next ξ₁ t₁) (M.next ξ₂ t₂) := by
  subst hΔ; cases eq_of_heq hπ; cases eq_of_heq hξ; cases eq_of_heq hA; cases eq_of_heq ht; rfl

theorem later_eq_of_heq {ℓ : Bool} {Γ C₁ C₂ : M.Ctx} {π₁ : M.Sub C₁ Γ} {π₂ : M.Sub C₂ Γ}
    (hC : C₁ = C₂) (hπ : HEq π₁ π₂)
    {ξ₁ : M.DelSub Γ C₁ π₁} {ξ₂ : M.DelSub Γ C₂ π₂} (hξ : HEq ξ₁ ξ₂)
    {T₁ : M.Ty ℓ C₁} {T₂ : M.Ty ℓ C₂} (hT : HEq T₁ T₂) :
    M.later ξ₁ T₁ = M.later ξ₂ T₂ := by
  subst hC; cases eq_of_heq hπ; cases eq_of_heq hξ; cases eq_of_heq hT; rfl

theorem extSub_wk_var0 {ℓ : Bool} (Γ : M.Ctx) (A : M.Ty ℓ Γ) :
    M.extSub (M.wk Γ A) (M.var0 Γ A) = M.idSub (M.ext Γ A) := by
  refine Eq.trans ?_ (M.extSub_eta (M.idSub (M.ext Γ A)))
  apply M.extSub_congr (M.id_compSub _).symm
  exact (M.subTm_id _).symm.trans (M.castTy_heq _ _).symm

theorem appArr_congr {ℓ : Bool} {Γ : M.Ctx}
    {A₁ A₂ B₁ B₂ : M.Ty ℓ Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (M.arr A₁ B₁)} {f₂ : M.Tm Γ (M.arr A₂ B₂)} (hf : HEq f₁ f₂)
    {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : HEq a₁ a₂) :
    HEq (M.appArr f₁ a₁) (M.appArr f₂ a₂) := by
  subst hA; subst hB; cases eq_of_heq hf; cases eq_of_heq ha; rfl

theorem papp_congr {ℓ : Bool} {Γ : M.Ctx}
    {A₁ A₂ : M.Ty ℓ Γ} (hA : A₁ = A₂)
    {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : HEq a₁ a₂)
    {b₁ : M.Tm Γ A₁} {b₂ : M.Tm Γ A₂} (hb : HEq b₁ b₂)
    {p₁ : M.Tm Γ (M.path A₁ a₁ b₁)} {p₂ : M.Tm Γ (M.path A₂ a₂ b₂)} (hp : HEq p₁ p₂)
    {r₁ r₂ : M.ITm Γ} (hr : r₁ = r₂) :
    HEq (M.papp p₁ r₁) (M.papp p₂ r₂) := by
  subst hA; cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq hp; subst hr; rfl

theorem path_eq_of_heq {ℓ : Bool} {Γ : M.Ctx} {A₁ A₂ : M.Ty ℓ Γ} (hA : A₁ = A₂)
    {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : HEq a₁ a₂)
    {b₁ : M.Tm Γ A₁} {b₂ : M.Tm Γ A₂} (hb : HEq b₁ b₂) :
    M.path A₁ a₁ b₁ = M.path A₂ a₂ b₂ := by
  subst hA; cases eq_of_heq ha; cases eq_of_heq hb; rfl

theorem pairProd_congr {ℓ : Bool} {Γ : M.Ctx}
    {A₁ A₂ B₁ B₂ : M.Ty ℓ Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : HEq a₁ a₂)
    {b₁ : M.Tm Γ B₁} {b₂ : M.Tm Γ B₂} (hb : HEq b₁ b₂) :
    HEq (M.pairProd a₁ b₁) (M.pairProd a₂ b₂) := by
  subst hA; subst hB; cases eq_of_heq ha; cases eq_of_heq hb; rfl

theorem subTm_wkArrApp {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    {A B : M.Ty ℓ Γ} (f : M.Tm Γ (M.arr A B)) :
    HEq (M.subTm (M.liftSub σ A) (M.wkArrApp f))
      (M.wkArrApp (M.castTy (M.subTy_arr σ A B) (M.subTm σ f))) := by
  refine (heq_of_eq (M.subTm_appArr (M.liftSub σ A) _ (M.var0 Γ A))).trans ?_
  refine M.appArr_congr (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp])
    (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]) ?_ (M.subTm_liftSub_var0 σ A)
  exact (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ f).trans
    ((M.subTm_congr (M.liftSub_wk σ A) rfl).trans
      ((M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans (M.subTm_comp _ _ f))).symm)))

/-! ### Functional Extensionality (Section 2.1, line 336) -/

/-- Term-level functional extensionality: given `p : (x : A) → Path B (f x) (g x)`,
constructs `⟨i⟩ λ x. p x i : Path (A → B) f g` (Section 2.1, line 336). -/
def funextApp {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (f g : M.Tm Γ (M.arr A B))
    (p : M.Tm Γ (M.pi A (M.path (M.wkTy A B) (M.wkArrApp f) (M.wkArrApp g)))) :
    M.Tm Γ (M.path (M.arr A B) f g) :=
  let Γi := M.extI Γ
  let Ai := M.subTy (M.wkI Γ) A
  let Bi := M.subTy (M.wkI Γ) B
  let Γix := M.ext Γi Ai
  let fi := M.castTy (M.subTy_arr (M.wkI Γ) A B) (M.subTm (M.wkI Γ) f)
  let gi := M.castTy (M.subTy_arr (M.wkI Γ) A B) (M.subTm (M.wkI Γ) g)
  let pi_x : M.Tm Γix (M.path (M.wkTy Ai Bi) (M.wkArrApp fi) (M.wkArrApp gi)) :=
    let p_i := M.castTy (M.subTy_pi (M.wkI Γ) A _) (M.subTm (M.wkI Γ) p)
    let p_app := M.app (M.castTy (M.subTy_pi (M.wk Γi Ai) Ai _) (M.wkTm Ai p_i)) (M.var0 Γi Ai)
    M.castTy (by
      rw [M.subTy_comp, M.subTy_comp, M.subTy_path]
      have hsub : M.compSub (M.compSub (M.sub0Sub (M.var0 Γi Ai)) (M.liftSub (M.wk Γi Ai) Ai))
          (M.liftSub (M.wkI Γ) A) = M.liftSub (M.wkI Γ) A := by
        rw [M.compSub_sub0Sub_liftSub, M.extSub_wk_var0, M.id_compSub]
      rw [hsub]
      exact M.path_eq_of_heq (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp])
        (M.subTm_wkArrApp (M.wkI Γ) f) (M.subTm_wkArrApp (M.wkI Γ) g))
      p_app
  let body : M.Tm Γi (M.subTy (M.wkI Γ) (M.arr A B)) :=
    M.castTy (M.subTy_arr (M.wkI Γ) A B).symm
      (M.lam (M.papp pi_x (M.subI (M.wk Γi Ai) (M.varI Γ))))
  have hlam_eq : ∀ {A₁ A₂ : M.Ty ℓ Γ} (hA : A₁ = A₂)
      {B₁ : M.Ty ℓ (M.ext Γ A₁)} {B₂ : M.Ty ℓ (M.ext Γ A₂)} (hB : HEq B₁ B₂)
      (t₁ : M.Tm (M.ext Γ A₁) B₁) (t₂ : M.Tm (M.ext Γ A₂) B₂) (ht : HEq t₁ t₂),
      HEq (M.lam t₁) (M.lam t₂) := by
    rintro A₁ _ rfl B₁ _ rfl t₁ _ rfl; rfl
  have hwkArr_eq : ∀ {A₁ A₂ B₁ B₂ : M.Ty ℓ Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (h₁ : M.Tm Γ (M.arr A₁ B₁)) (h₂ : M.Tm Γ (M.arr A₂ B₂)) (hh : HEq h₁ h₂),
      HEq (M.wkArrApp h₁) (M.wkArrApp h₂) := by
    rintro A₁ _ B₁ _ rfl rfl h₁ _ rfl; rfl
  M.plamEq body
    (by
      refine (M.subTm_castTy _ _ _).trans ((M.subTm_lam _ _).trans ?_)
      have hA0 : M.subTy (M.subI0 Γ) Ai = A := by rw [M.subTy_comp, M.subI0_wkI, M.subTy_id]
      have hB0 : M.subTy (M.subI0 Γ) Bi = B := by rw [M.subTy_comp, M.subI0_wkI, M.subTy_id]
      have hbody0 : HEq (M.subTm (M.liftSub (M.subI0 Γ) Ai)
          (M.papp pi_x (M.subI (M.wk Γi Ai) (M.varI Γ)))) (M.wkArrApp f) := by
        rw [M.subTm_papp, M.subI_comp, M.liftSub_wk, ← M.subI_comp, M.subI_subI0_varI,
          M.subI_i0, M.papp_i0]
        refine (M.subTm_wkArrApp (M.subI0 Γ) fi).trans ?_
        exact hwkArr_eq hA0 hB0 _ f
          ((M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans
            ((M.subTm_comp _ _ f).trans (by rw [M.subI0_wkI]; exact M.subTm_id f))))
      refine (hlam_eq hA0
        (by
          have h1 : M.subTy (M.liftSub (M.subI0 Γ) Ai) (M.wkTy Ai Bi) =
              M.wkTy (M.subTy (M.subI0 Γ) Ai) (M.subTy (M.subI0 Γ) Bi) := by
            rw [M.subTy_comp (M.liftSub (M.subI0 Γ) Ai) (M.wk Γi Ai) Bi, M.liftSub_wk,
              ← M.subTy_comp]
          rw [h1, hB0]
          have haux : ∀ (A' : M.Ty ℓ Γ) (hA' : A' = A), HEq (M.wkTy A' B) (M.wkTy A B) := by
            rintro _ rfl; rfl
          exact haux _ hA0)
        _ _ hbody0).trans (heq_of_eq (M.lam_eta_arr f)))
    (by
      refine (M.subTm_castTy _ _ _).trans ((M.subTm_lam _ _).trans ?_)
      have hA1 : M.subTy (M.subI1 Γ) Ai = A := by rw [M.subTy_comp, M.subI1_wkI, M.subTy_id]
      have hB1 : M.subTy (M.subI1 Γ) Bi = B := by rw [M.subTy_comp, M.subI1_wkI, M.subTy_id]
      have hbody1 : HEq (M.subTm (M.liftSub (M.subI1 Γ) Ai)
          (M.papp pi_x (M.subI (M.wk Γi Ai) (M.varI Γ)))) (M.wkArrApp g) := by
        rw [M.subTm_papp, M.subI_comp, M.liftSub_wk, ← M.subI_comp, M.subI_subI1_varI,
          M.subI_i1, M.papp_i1]
        refine (M.subTm_wkArrApp (M.subI1 Γ) gi).trans ?_
        exact hwkArr_eq hA1 hB1 _ g
          ((M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans
            ((M.subTm_comp _ _ g).trans (by rw [M.subI1_wkI]; exact M.subTm_id g))))
      refine (hlam_eq hA1
        (by
          have h1 : M.subTy (M.liftSub (M.subI1 Γ) Ai) (M.wkTy Ai Bi) =
              M.wkTy (M.subTy (M.subI1 Γ) Ai) (M.subTy (M.subI1 Γ) Bi) := by
            rw [M.subTy_comp (M.liftSub (M.subI1 Γ) Ai) (M.wk Γi Ai) Bi, M.liftSub_wk,
              ← M.subTy_comp]
          rw [h1, hB1]
          have haux : ∀ (A' : M.Ty ℓ Γ) (hA' : A' = A), HEq (M.wkTy A' B) (M.wkTy A B) := by
            rintro _ rfl; rfl
          exact haux _ hA1)
        _ _ hbody1).trans (heq_of_eq (M.lam_eta_arr g)))

/-- Functional extensionality as a first-class GCTT function
`funext f g : ((x : A) → Path B (f x) (g x)) → Path (A → B) f g` (Section 2.1, line 336). -/
def funext {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ} (f g : M.Tm Γ (M.arr A B)) :
    M.Tm Γ (M.arr
      (M.pi A (M.path (M.wkTy A B) (M.wkArrApp f) (M.wkArrApp g)))
      (M.path (M.arr A B) f g)) :=
  let P := M.pi A (M.path (M.wkTy A B) (M.wkArrApp f) (M.wkArrApp g))
  let fp := M.castTy (M.subTy_arr (M.wk Γ P) A B) (M.wkTm P f)
  let gp := M.castTy (M.subTy_arr (M.wk Γ P) A B) (M.wkTm P g)
  let p0 : M.Tm (M.ext Γ P) (M.pi (M.wkTy P A) (M.path (M.wkTy (M.wkTy P A) (M.wkTy P B))
      (M.wkArrApp fp) (M.wkArrApp gp))) :=
    M.castTy (by
      rw [M.subTy_pi, M.subTy_path]
      congr 1
      exact M.path_eq_of_heq (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp])
        (M.subTm_wkArrApp (M.wk Γ P) f) (M.subTm_wkArrApp (M.wk Γ P) g))
      (M.var0 Γ P)
  M.lam (M.castTy (by
    rw [M.wkTy_path]
    exact M.path_eq_of_heq (M.subTy_arr (M.wk Γ P) A B).symm
      (M.castTy_heq _ _) (M.castTy_heq _ _)) (M.funextApp fp gp p0))

/-! ### Extensionality for Later Types (Example, Equation `eq:later_ext`, lines 544–564) -/

/-- Term-level extensionality for later types with an arbitrary delayed substitution `ξ`:
given `p : ▷[ξ] (Path A t u)`, constructs `⟨i⟩ next[ξ[p' ← p]]. p' i : Path (▷[ξ] A) (next[ξ]. t)
(next[ξ]. u)` (Example, equation `eq:later_ext`, lines 557–560). -/
def laterExtApp {ℓ : Bool} {Γ Δ : M.Ctx} {π : M.Sub Δ Γ}
    (ξ : M.DelSub Γ Δ π) (A : M.Ty ℓ Δ) (t u : M.Tm Δ A)
    (p : M.Tm Γ (M.later ξ (M.path A t u))) :
    M.Tm Γ (M.path (M.later ξ A) (M.next ξ t) (M.next ξ u)) :=
  let Γi := M.extI Γ
  let ξi := M.subDel (M.wkI Γ) ξ
  let Δi := M.subDelCtx (M.wkI Γ) ξ
  let li := M.liftDel (M.wkI Γ) ξ
  let Ai := M.subTy li A
  let Pi := M.subTy li (M.path A t u)
  let pi : M.Tm Γi (M.later ξi Pi) :=
    M.castTy (M.subTy_later (M.wkI Γ) ξ (M.path A t u)) (M.subTm (M.wkI Γ) p)
  let ξ' := M.extDel ξi Pi pi
  let Δ' := M.ext Δi Pi
  let p' : M.Tm Δ' (M.path (M.wkTy Pi Ai)
      (M.castTy (by dsimp only [Ai]; rw [← M.subTy_comp]) (M.subTm (M.compSub (M.wk Δi Pi) li) t))
      (M.castTy (by dsimp only [Ai]; rw [← M.subTy_comp]) (M.subTm (M.compSub (M.wk Δi Pi) li) u)))
        :=
    M.castTy (by
      change M.subTy (M.wk Δi Pi) (M.subTy li (M.path A t u)) = _
      rw [M.subTy_comp, M.subTy_path]
      exact M.path_eq_of_heq (by dsimp only [Ai]; rw [← M.subTy_comp])
        (M.castTy_heq _ _).symm (M.castTy_heq _ _).symm)
      (M.var0 Δi Pi)
  let r' : M.ITm Δ' := M.subI (M.compSub (M.wk Δi Pi) (M.subDelProj (M.wkI Γ) ξ)) (M.varI Γ)
  let body : M.Tm Γi (M.subTy (M.wkI Γ) (M.later ξ A)) :=
    M.castTy (by rw [M.later_weaken, M.subTy_later]) (M.next ξ' (M.papp p' r'))
  have hstep : ∀ (σ : M.Sub Γ Γi) (hσw : M.compSub σ (M.wkI Γ) = M.idSub Γ)
      (target : M.Tm Δ A),
      HEq (M.subTm (M.liftDel σ ξ') (M.papp p' r'))
        (M.subTm (M.compSub (M.liftDel σ ξ') (M.compSub (M.wk Δi Pi) li)) target) →
      HEq (M.subTm σ body) (M.next ξ target) := by
    intro σ hσw target hbody_eq
    dsimp only [body]
    refine (M.subTm_castTy σ _ _).trans ((M.subTm_next σ ξ' (M.papp p' r')).trans ?_)
    have hsub_ext := M.subDel_ext σ ξi Pi pi
    have hsub_ctx := M.subDel_ext_ctx σ ξi Pi pi
    have hsub_proj := M.subDel_ext_proj σ ξi Pi pi
    have hl_ext := M.liftDel_ext σ ξi Pi pi
    have h2 : HEq (M.compSub (M.liftDel σ ξ') (M.compSub (M.wk Δi Pi) li))
        (M.compSub (M.wk (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
          (M.compSub (M.liftDel σ ξi) li)) := by
      have haux : ∀ (C : M.Ctx) (hC : C = M.ext (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
          (ρ : M.Sub C Δ') (hρ : HEq ρ (M.liftSub (M.liftDel σ ξi) Pi)),
          HEq (M.compSub ρ (M.compSub (M.wk Δi Pi) li))
            (M.compSub (M.wk (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
              (M.compSub (M.liftDel σ ξi) li)) := by
        rintro _ rfl _ rfl
        rw [← M.compSub_assoc, M.liftSub_wk, M.compSub_assoc]
      exact haux _ hsub_ctx _ hl_ext
    have hred1 : HEq (M.next (M.subDel σ ξ') (M.subTm (M.liftDel σ ξ') (M.papp p' r')))
        (M.next (M.extDel (M.subDel σ ξi) (M.subTy (M.liftDel σ ξi) Pi)
          (M.castTy (M.subTy_later σ ξi Pi) (M.subTm σ pi)))
          (M.wkTm (M.subTy (M.liftDel σ ξi) Pi)
            (M.subTm (M.compSub (M.liftDel σ ξi) li) target))) :=
      M.heq_next_of_eq hsub_ctx hsub_proj hsub_ext
        (by
          have h1 : M.subTy (M.liftDel σ ξ') (M.wkTy Pi Ai) =
              M.subTy (M.compSub (M.liftDel σ ξ') (M.compSub (M.wk Δi Pi) li)) A := by
            rw [M.subTy_comp, M.subTy_comp, M.compSub_assoc]
          rw [h1]
          have haux : ∀ (C : M.Ctx)
              (hC : C = M.ext (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
              (ρ : M.Sub C Δ)
              (hρ : HEq ρ (M.compSub (M.wk (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
                (M.compSub (M.liftDel σ ξi) li))),
              HEq (M.subTy ρ A)
                (M.wkTy (M.subTy (M.liftDel σ ξi) Pi)
                  (M.subTy (M.compSub (M.liftDel σ ξi) li) A)) := by
            rintro _ rfl _ rfl; exact heq_of_eq (M.subTy_comp _ _ A).symm
          exact haux _ hsub_ctx _ h2)
        (by
          refine hbody_eq.trans ?_
          have h3 : HEq (M.subTm (M.compSub (M.liftDel σ ξ') (M.compSub (M.wk Δi Pi) li)) target)
              (M.subTm (M.compSub (M.wk (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
                (M.compSub (M.liftDel σ ξi) li)) target) := by
            have haux : ∀ (C : M.Ctx)
                (hC : C = M.ext (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
                (ρ : M.Sub C Δ)
                (hρ : HEq ρ (M.compSub (M.wk (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
                  (M.compSub (M.liftDel σ ξi) li))),
                HEq (M.subTm ρ target)
                  (M.subTm (M.compSub (M.wk (M.subDelCtx σ ξi) (M.subTy (M.liftDel σ ξi) Pi))
                    (M.compSub (M.liftDel σ ξi) li)) target) := by
              rintro _ rfl _ rfl; rfl
            exact haux _ hsub_ctx _ h2
          exact h3.trans (M.subTm_comp _ _ target).symm)
    refine hred1.trans ((M.next_weaken _ _ _ _).trans ?_)
    have hctx_c : M.subDelCtx σ ξi = Δ :=
      (M.subDelCtx_comp σ (M.wkI Γ) ξ).trans (by rw [hσw]; exact M.subDelCtx_id ξ)
    have hproj_c : HEq (M.subDelProj σ ξi) π :=
      (M.subDelProj_comp σ (M.wkI Γ) ξ).trans (by rw [hσw]; exact M.subDelProj_id ξ)
    have hdel_c : HEq (M.subDel σ ξi) ξ :=
      (M.subDel_comp σ (M.wkI Γ) ξ).trans (by rw [hσw]; exact M.subDel_id ξ)
    have hlift_c : HEq (M.compSub (M.liftDel σ ξi) li) (M.idSub Δ) :=
      (M.liftDel_comp σ (M.wkI Γ) ξ).trans (by rw [hσw]; exact M.liftDel_id ξ)
    refine M.heq_next_of_eq hctx_c hproj_c hdel_c ?_ ?_
    · have haux : ∀ (C : M.Ctx) (hC : C = Δ) (ρ : M.Sub C Δ) (hρ : HEq ρ (M.idSub Δ)),
          HEq (M.subTy ρ A) A := by rintro _ rfl _ rfl; rw [M.subTy_id]
      exact haux _ hctx_c _ hlift_c
    · have haux : ∀ (C : M.Ctx) (hC : C = Δ) (ρ : M.Sub C Δ) (hρ : HEq ρ (M.idSub Δ)),
          HEq (M.subTm ρ target) target := by rintro _ rfl _ rfl; exact M.subTm_id target
      exact haux _ hctx_c _ hlift_c
  M.plamEq body
    (hstep (M.subI0 Γ) (M.subI0_wkI Γ) t (by
      rw [M.subTm_papp]
      have hr0 : M.subI (M.liftDel (M.subI0 Γ) ξ') r' = M.i0 _ := by
        dsimp only [r']
        rw [M.subI_comp, M.liftDel_comm, ← M.subI_comp, M.subI_subI0_varI, M.subI_i0]
      rw [hr0, M.papp_i0]
      exact (M.subTm_castTy _ _ _).trans (M.subTm_comp _ _ t)))
    (hstep (M.subI1 Γ) (M.subI1_wkI Γ) u (by
      rw [M.subTm_papp]
      have hr1 : M.subI (M.liftDel (M.subI1 Γ) ξ') r' = M.i1 _ := by
        dsimp only [r']
        rw [M.subI_comp, M.liftDel_comm, ← M.subI_comp, M.subI_subI1_varI, M.subI_i1]
      rw [hr1, M.papp_i1]
      exact (M.subTm_castTy _ _ _).trans (M.subTm_comp _ _ u)))

/-- First-class later-extensionality function
`λ p. ⟨i⟩ next[ξ[p' ← p]]. p' i : (▷[ξ] Path A t u) → Path (▷[ξ] A) (next[ξ]. t) (next[ξ]. u)`
(Example, equation `eq:later_ext`, lines 557–560). -/
def laterExt {ℓ : Bool} {Γ Δ : M.Ctx} {π : M.Sub Δ Γ}
    (ξ : M.DelSub Γ Δ π) (A : M.Ty ℓ Δ) (t u : M.Tm Δ A) :
    M.Tm Γ (M.arr (M.later ξ (M.path A t u))
      (M.path (M.later ξ A) (M.next ξ t) (M.next ξ u))) :=
  let L := M.later ξ (M.path A t u)
  let w := M.wk Γ L
  let ξw := M.subDel w ξ
  let lw := M.liftDel w ξ
  let Aw := M.subTy lw A
  let tw := M.subTm lw t
  let uw := M.subTm lw u
  let p0 : M.Tm (M.ext Γ L) (M.later ξw (M.path Aw tw uw)) :=
    M.castTy (by rw [M.subTy_later, M.subTy_path]) (M.var0 Γ L)
  M.lam (M.castTy (by
    rw [M.wkTy_path]
    exact M.path_eq_of_heq (M.subTy_later w ξ A).symm
      (M.subTm_next w ξ t).symm (M.subTm_next w ξ u).symm)
    (M.laterExtApp ξw Aw tw uw p0))

/-- Empty-delayed-substitution specialization of `laterExtApp`:
`▷ (Path A t u) → Path (▷ A) (next t) (next u)`. -/
def laterExt0 {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} {t u : M.Tm Γ A}
    (p : M.Tm Γ (M.later0 (M.path A t u))) :
    M.Tm Γ (M.path (M.later0 A) (M.pure t) (M.pure u)) :=
  M.laterExtApp (M.emptyDel Γ) A t u p

/-! ### Canonical Unfold Lemma & Unique Guarded Fixed Points (Section 2.3, lines 601–634) -/

/-- Lemma `prop:unfold-lemma` (Canonical unfold lemma, Section 2.3, lines 601–604):
for any `Γ, x : ▷ A ⊢ t : A`, the term `⟨i⟩ fix^i x. t` witnesses
`Path A (fix x. t) (t[next (fix x. t) / x])`. -/
def canonicalUnfoldPath {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ Γ)
    (t : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A)) :
    M.Tm Γ (M.path A (M.fix A t)
      (M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
        (M.subTm (M.sub0Sub (M.pure (M.fix A t))) t))) :=
  let Γi := M.extI Γ
  let Ai := M.subTy (M.wkI Γ) A
  let ti : M.Tm (M.ext Γi (M.later0 Ai)) (M.wkTy (M.later0 Ai) Ai) :=
    let hL : M.subTy (M.wkI Γ) (M.later0 A) = M.later0 Ai := M.subTy_later0 (M.wkI Γ) A
    let hbody : M.subTy (M.liftSub (M.wkI Γ) (M.later0 A)) (M.wkTy (M.later0 A) A) =
        M.wkTy (M.subTy (M.wkI Γ) (M.later0 A)) Ai := by
      rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
    cast (by rw [hL]) (M.castTy hbody (M.subTm (M.liftSub (M.wkI Γ) (M.later0 A)) t))
  have hcast_eq : ∀ {α β : Type u_m} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro α _ rfl x; rfl
  have hti_heq : HEq ti (M.subTm (M.liftSub (M.wkI Γ) (M.later0 A)) t) :=
    (hcast_eq _ _).trans (M.castTy_heq _ _)
  have hsub_ti : ∀ (σ : M.Sub Γ Γi) (hσw : M.compSub σ (M.wkI Γ) = M.idSub Γ),
      HEq t (M.subTm (M.liftSub σ (M.later0 Ai)) ti) := by
    intro σ hσw
    have haux : ∀ {L₁ L₂ : M.Ty ℓ Γi} (hL : L₁ = L₂)
        {B₁ : M.Ty ℓ (M.ext Γi L₁)} {B₂ : M.Ty ℓ (M.ext Γi L₂)} (hB : HEq B₁ B₂)
        (u₁ : M.Tm (M.ext Γi L₁) B₁) (u₂ : M.Tm (M.ext Γi L₂) B₂) (hu : HEq u₁ u₂),
        HEq (M.subTm (M.liftSub σ L₁) u₁) (M.subTm (M.liftSub σ L₂) u₂) := by
      rintro L₁ _ rfl B₁ _ rfl u₁ _ rfl; rfl
    refine (?_ : HEq t (M.subTm (M.liftSub σ (M.subTy (M.wkI Γ) (M.later0 A)))
      (M.subTm (M.liftSub (M.wkI Γ) (M.later0 A)) t))).trans
      (haux (M.subTy_later0 (M.wkI Γ) A)
        (by
          have hL := M.subTy_later0 (M.wkI Γ) A
          have h1 : M.subTy (M.liftSub (M.wkI Γ) (M.later0 A)) (M.wkTy (M.later0 A) A) =
              M.wkTy (M.subTy (M.wkI Γ) (M.later0 A)) Ai := by
            rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
          rw [h1]
          generalize M.subTy (M.wkI Γ) (M.later0 A) = L at hL ⊢; subst hL; rfl)
        _ ti hti_heq.symm)
    refine ((M.subTm_comp _ _ t).trans ?_).symm
    have hL0 : M.subTy σ (M.subTy (M.wkI Γ) (M.later0 A)) = M.later0 A := by
      rw [M.subTy_comp, hσw, M.subTy_id]
    have hcomp : HEq (M.compSub (M.liftSub σ (M.subTy (M.wkI Γ) (M.later0 A)))
        (M.liftSub (M.wkI Γ) (M.later0 A))) (M.idSub (M.ext Γ (M.later0 A))) := by
      rw [M.liftSub_comp]
      have haux2 : ∀ (L' : M.Ty ℓ Γ) (hL' : L' = M.later0 A)
          (τ : M.Sub Γ Γ) (hτ : τ = M.idSub Γ)
          (hEq : M.subTy (M.wk Γ L') L' = M.subTy (M.compSub (M.wk Γ L') τ) (M.later0 A)),
          HEq (M.extSub (M.compSub (M.wk Γ L') τ) (M.castTy hEq (M.var0 Γ L')))
            (M.idSub (M.ext Γ (M.later0 A))) := by
        rintro _ rfl _ rfl hEq
        refine heq_of_eq (Eq.trans ?_ (M.extSub_wk_var0 Γ (M.later0 A)))
        exact M.extSub_congr (M.compSub_id _) (M.castTy_heq _ _)
      exact haux2 _ hL0 _ hσw (by rw [← M.subTy_comp, ← M.subTy_comp])
    have haux3 : ∀ (L' : M.Ty ℓ Γ) (hL' : L' = M.later0 A)
        (ρ : M.Sub (M.ext Γ L') (M.ext Γ (M.later0 A)))
        (hρ : HEq ρ (M.idSub (M.ext Γ (M.later0 A)))),
        HEq (M.subTm ρ t) t := by rintro _ rfl _ rfl; exact M.subTm_id t
    exact haux3 _ hL0 _ hcomp
  M.plamEq (M.fixAt (M.varI Γ) Ai ti)
    (by
      have hA0 : M.subTy (M.subI0 Γ) Ai = A := by rw [M.subTy_comp, M.subI0_wkI, M.subTy_id]
      have hfx := M.subTm_fixAt (M.subI0 Γ) (M.varI Γ) Ai ti
        (cast (by rw [hA0]) t)
        ((hcast_eq _ t).trans (hsub_ti (M.subI0 Γ) (M.subI0_wkI Γ)))
      rw [hfx, M.subI_subI0_varI]
      have haux : ∀ (A' : M.Ty ℓ Γ) (hA' : A' = A)
          (u : M.Tm (M.ext Γ (M.later0 A')) (M.wkTy (M.later0 A') A')) (hu : HEq u t),
          HEq (M.fixAt (M.i0 Γ) A' u) (M.fix A t) := by rintro _ rfl _ rfl; rfl
      exact haux _ hA0 _ (hcast_eq _ t))
    (by
      have hA1 : M.subTy (M.subI1 Γ) Ai = A := by rw [M.subTy_comp, M.subI1_wkI, M.subTy_id]
      have hfx := M.subTm_fixAt (M.subI1 Γ) (M.varI Γ) Ai ti
        (cast (by rw [hA1]) t)
        ((hcast_eq _ t).trans (hsub_ti (M.subI1 Γ) (M.subI1_wkI Γ)))
      rw [hfx, M.subI_subI1_varI]
      have haux : ∀ (A' : M.Ty ℓ Γ) (hA' : A' = A)
          (u : M.Tm (M.ext Γ (M.later0 A')) (M.wkTy (M.later0 A') A')) (hu : HEq u t),
          HEq (M.fixAt (M.i1 Γ) A' u) (M.fixAt (M.i1 Γ) A t) := by rintro _ rfl _ rfl; rfl
      exact (haux _ hA1 _ (hcast_eq _ t)).trans (heq_of_eq (M.fixAt_i1 A t)))

/-- Substitution stability of `canonicalUnfoldPath` for any substitution-natural recursion body. -/
theorem subTm_canonicalUnfoldPath {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    (A : M.Ty ℓ Γ) (A' : M.Ty ℓ Δ) (hA : M.subTy σ A = A')
    (t : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A))
    (t' : M.Tm (M.ext Δ (M.later0 A')) (M.wkTy (M.later0 A') A'))
    (ht : HEq t' (M.subTm (M.liftSub σ (M.later0 A)) t)) :
    HEq (M.subTm σ (M.canonicalUnfoldPath A t)) (M.canonicalUnfoldPath A' t') := by
  dsimp only [canonicalUnfoldPath]
  refine (M.subTm_plamEq σ _ _ _).trans ?_
  refine (M.plamEq_heq_plam _ _ _).trans ?_ |>.symm
  have hplam : ∀ {U₁ U₂ : M.Ty ℓ Δ} (hU : U₁ = U₂)
      (b₁ : M.Tm (M.extI Δ) (M.subTy (M.wkI Δ) U₁))
      (b₂ : M.Tm (M.extI Δ) (M.subTy (M.wkI Δ) U₂)) (hb : HEq b₁ b₂),
      HEq (M.plam U₁ b₁) (M.plam U₂ b₂) := by
    rintro U₁ _ rfl b₁ _ rfl; rfl
  refine hplam hA.symm _ _ ?_
  refine ((M.castTy_heq _ _).trans ?_).symm
  have hcast_eq : ∀ {α β : Type u_m} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro α _ rfl x; rfl
  have hcomm : M.compSub (M.liftI σ) (M.wkI Γ) = M.compSub (M.wkI Δ) σ := M.extISub_wkI _ _
  have hAi_eq : M.subTy (M.liftI σ) (M.subTy (M.wkI Γ) A) = M.subTy (M.wkI Δ) A' := by
    rw [M.subTy_comp, hcomm, ← M.subTy_comp, hA]
  let hbody : M.subTy (M.liftSub (M.wkI Γ) (M.later0 A)) (M.wkTy (M.later0 A) A) =
      M.wkTy (M.subTy (M.wkI Γ) (M.later0 A)) (M.subTy (M.wkI Γ) A) := by
    rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
  let hbody' : M.subTy (M.liftSub (M.wkI Δ) (M.later0 A')) (M.wkTy (M.later0 A') A') =
      M.wkTy (M.subTy (M.wkI Δ) (M.later0 A')) (M.subTy (M.wkI Δ) A') := by
    rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
  let ti : M.Tm (M.ext (M.extI Γ) (M.later0 (M.subTy (M.wkI Γ) A)))
      (M.wkTy (M.later0 (M.subTy (M.wkI Γ) A)) (M.subTy (M.wkI Γ) A)) :=
    cast (by rw [M.subTy_later0 (M.wkI Γ) A])
      (M.castTy hbody (M.subTm (M.liftSub (M.wkI Γ) (M.later0 A)) t))
  let ti' : M.Tm (M.ext (M.extI Δ) (M.later0 (M.subTy (M.wkI Δ) A')))
      (M.wkTy (M.later0 (M.subTy (M.wkI Δ) A')) (M.subTy (M.wkI Δ) A')) :=
    cast (by rw [M.subTy_later0 (M.wkI Δ) A'])
      (M.castTy hbody' (M.subTm (M.liftSub (M.wkI Δ) (M.later0 A')) t'))
  have hsub_lift : HEq (M.subTm (M.liftSub (M.wkI Δ) (M.later0 A')) t')
      (M.subTm (M.liftSub (M.liftI σ) (M.later0 (M.subTy (M.wkI Γ) A))) ti) := by
    have hL1 : M.subTy σ (M.later0 A) = M.later0 A' := by rw [M.subTy_later0, hA]
    have h1 : HEq (M.subTm (M.liftSub (M.wkI Δ) (M.later0 A')) t')
        (M.subTm (M.liftSub (M.compSub (M.wkI Δ) σ) (M.later0 A)) t) := by
      have haux : ∀ {L₁ L₂ : M.Ty ℓ Δ} (hL : L₁ = L₂)
          {B₁ : M.Ty ℓ (M.ext Δ L₁)} {B₂ : M.Ty ℓ (M.ext Δ L₂)} (hB : HEq B₁ B₂)
          (u₁ : M.Tm (M.ext Δ L₁) B₁) (u₂ : M.Tm (M.ext Δ L₂) B₂) (hu : HEq u₁ u₂),
          HEq (M.subTm (M.liftSub (M.wkI Δ) L₁) u₁)
            (M.subTm (M.liftSub (M.wkI Δ) L₂) u₂) := by
        rintro L₁ _ rfl B₁ _ rfl u₁ _ rfl; rfl
      refine (haux hL1.symm
        (by
          have h1' : M.subTy (M.liftSub σ (M.later0 A)) (M.wkTy (M.later0 A) A) =
              M.wkTy (M.subTy σ (M.later0 A)) A' := by
            rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp, hA]
          rw [h1']
          have hf : ∀ (L : M.Ty ℓ Δ) (hL : L = M.later0 A'),
              HEq (M.wkTy (M.later0 A') A') (M.wkTy L A') := by rintro _ rfl; rfl
          exact hf _ hL1)
        t' _ ht).trans ((M.subTm_comp _ _ t).trans ?_)
      have hsub_c : ∀ (Y : M.Ty ℓ (M.extI Δ)) (hY : Y =
        M.subTy (M.compSub (M.wkI Δ) σ) (M.later0 A))
          (ρ : M.Sub (M.ext (M.extI Δ) Y) (M.ext Γ (M.later0 A)))
          (hρ : HEq ρ (M.liftSub (M.compSub (M.wkI Δ) σ) (M.later0 A))),
          HEq (M.subTm ρ t) (M.subTm (M.liftSub (M.compSub (M.wkI Δ) σ) (M.later0 A)) t) := by
        rintro _ rfl _ rfl; rfl
      exact hsub_c _ (M.subTy_comp (M.wkI Δ) σ (M.later0 A)) _
        (M.liftSub_comp_heq (M.wkI Δ) σ (M.later0 A))
    have h2 : HEq (M.subTm (M.liftSub (M.liftI σ) (M.later0 (M.subTy (M.wkI Γ) A))) ti)
        (M.subTm (M.liftSub (M.compSub (M.liftI σ) (M.wkI Γ)) (M.later0 A)) t) := by
      have haux : ∀ {L₁ L₂ : M.Ty ℓ (M.extI Γ)} (hL : L₁ = L₂)
          {B₁ : M.Ty ℓ (M.ext (M.extI Γ) L₁)} {B₂ : M.Ty ℓ (M.ext (M.extI Γ) L₂)} (hB : HEq B₁ B₂)
          (u₁ : M.Tm (M.ext (M.extI Γ) L₁) B₁) (u₂ : M.Tm (M.ext (M.extI Γ) L₂) B₂)
            (hu : HEq u₁ u₂),
          HEq (M.subTm (M.liftSub (M.liftI σ) L₁) u₁)
            (M.subTm (M.liftSub (M.liftI σ) L₂) u₂) := by
        rintro L₁ _ rfl B₁ _ rfl u₁ _ rfl; rfl
      refine (haux (M.subTy_later0 (M.wkI Γ) A).symm
        (by
          have hL := M.subTy_later0 (M.wkI Γ) A
          have h1' : M.subTy (M.liftSub (M.wkI Γ) (M.later0 A)) (M.wkTy (M.later0 A) A) =
              M.wkTy (M.subTy (M.wkI Γ) (M.later0 A)) (M.subTy (M.wkI Γ) A) := by
            rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
          rw [h1']
          have hf : ∀ (L : M.Ty ℓ (M.extI Γ)) (hL : L = M.later0 (M.subTy (M.wkI Γ) A)),
              HEq (M.wkTy (M.later0 (M.subTy (M.wkI Γ) A)) (M.subTy (M.wkI Γ) A))
                (M.wkTy L (M.subTy (M.wkI Γ) A)) := by rintro _ rfl; rfl
          exact hf _ hL)
        ti _ ((hcast_eq _ _).trans (M.castTy_heq _ _))).trans ((M.subTm_comp _ _ t).trans ?_)
      have hsub_c : ∀ (Y : M.Ty ℓ (M.extI Δ))
          (hY : Y = M.subTy (M.compSub (M.liftI σ) (M.wkI Γ)) (M.later0 A))
          (ρ : M.Sub (M.ext (M.extI Δ) Y) (M.ext Γ (M.later0 A)))
          (hρ : HEq ρ (M.liftSub (M.compSub (M.liftI σ) (M.wkI Γ)) (M.later0 A))),
          HEq (M.subTm ρ t) (M.subTm (M.liftSub (M.compSub (M.liftI σ) (M.wkI Γ)) (M.later0 A)) t)
            := by
        rintro _ rfl _ rfl; rfl
      exact hsub_c _ (M.subTy_comp (M.liftI σ) (M.wkI Γ) (M.later0 A)) _
        (M.liftSub_comp_heq (M.liftI σ) (M.wkI Γ) (M.later0 A))
    refine h1.trans ?_
    rw [← hcomm]; exact h2.symm
  have hfx := M.subTm_fixAt (M.liftI σ) (M.varI Γ) (M.subTy (M.wkI Γ) A) ti
    (cast (by rw [hAi_eq]) ti')
    ((hcast_eq _ ti').trans ((hcast_eq _ _).trans ((M.castTy_heq _ _).trans hsub_lift)))
  rw [hfx, M.subI_extISub_varI]
  have hfin : ∀ (U₀ : M.Ty ℓ (M.extI Δ)) (hU : U₀ = M.subTy (M.wkI Δ) A')
      (u : M.Tm (M.ext (M.extI Δ) (M.later0 U₀)) (M.wkTy (M.later0 U₀) U₀)) (hu : HEq u ti'),
      HEq (M.fixAt (M.varI Δ) U₀ u) (M.fixAt (M.varI Δ) (M.subTy (M.wkI Δ) A') ti') := by
    rintro _ rfl _ rfl; rfl
  exact hfin _ hAi_eq _ (hcast_eq _ ti')

/-- Proposition `prop:unique-fix` (Unique guarded fixed points, Section 2.3, lines 611–634):
any guarded fixed point `a : A` of `f : ▷ A → A` (witnessed by `p : Path A a (f (next a))`)
is path equal to `fix x. f x`. -/
def uniqueGuardedFix {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ Γ)
    (f : M.Tm Γ (M.arr (M.later0 A) A)) (a : M.Tm Γ A)
    (p : M.Tm Γ (M.path A a (M.appArr f (M.pure a)))) :
    M.Tm Γ (M.path A a
      (M.fix A (M.appArr (M.castTy (M.subTy_arr _ (M.later0 A) A) (M.wkTm (M.later0 A) f))
        (M.var0 Γ (M.later0 A))))) :=
  let fixBody : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A) :=
    M.appArr (M.castTy (M.subTy_arr _ (M.later0 A) A) (M.wkTm (M.later0 A) f))
      (M.var0 Γ (M.later0 A))
  let fixF : M.Tm Γ A := M.fix A fixBody
  let Goal : M.Ty ℓ Γ := M.path A a fixF
  have hunfold_rhs : M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
      (M.subTm (M.sub0Sub (M.pure fixF)) fixBody) = M.appArr f (M.pure fixF) := by
    apply eq_of_heq
    refine (M.castTy_heq _ _).trans ?_
    dsimp only [fixBody]
    refine (heq_of_eq (M.subTm_appArr _ _ _)).trans ?_
    refine M.appArr_congr (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
      (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]) ?_ ?_
    · exact (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans
        ((M.subTm_comp _ _ f).trans (by rw [M.sub0Sub_wk]; exact M.subTm_id f)))
    · exact M.subTm_sub0Sub_var0 _
  let unfoldPath : M.Tm Γ (M.path A fixF (M.appArr f (M.pure fixF))) :=
    M.castTy (by rw [hunfold_rhs]) (M.canonicalUnfoldPath A fixBody)
  let Γih := M.ext Γ (M.later0 Goal)
  let w := M.wk Γ (M.later0 Goal)
  let Aw := M.subTy w A
  let fw : M.Tm Γih (M.arr (M.later0 Aw) Aw) :=
    M.castTy (by rw [M.subTy_arr, M.subTy_later0]) (M.subTm w f)
  let aw : M.Tm Γih Aw := M.subTm w a
  let fixFw : M.Tm Γih Aw := M.subTm w fixF
  let ih : M.Tm Γih (M.later0 (M.path Aw aw fixFw)) :=
    M.castTy (by rw [M.subTy_later0, M.subTy_path]) (M.var0 Γ (M.later0 Goal))
  let s : M.Tm Γih (M.path Aw (M.appArr fw (M.pure aw)) (M.appArr fw (M.pure fixFw))) :=
    M.pathCongr fw (M.laterExt0 ih)
  have hfa : M.subTm w (M.appArr f (M.pure a)) = M.appArr fw (M.pure aw) := by
    apply eq_of_heq
    refine (heq_of_eq (M.subTm_appArr w f (M.pure a))).trans ?_
    exact M.appArr_congr (M.subTy_later0 w A) rfl
      ((M.castTy_heq _ _).trans (M.castTy_heq _ _).symm) (M.subTm_pure w a)
  have hffix : M.subTm w (M.appArr f (M.pure fixF)) = M.appArr fw (M.pure fixFw) := by
    apply eq_of_heq
    refine (heq_of_eq (M.subTm_appArr w f (M.pure fixF))).trans ?_
    exact M.appArr_congr (M.subTy_later0 w A) rfl
      ((M.castTy_heq _ _).trans (M.castTy_heq _ _).symm) (M.subTm_pure w fixF)
  let pw : M.Tm Γih (M.path Aw aw (M.appArr fw (M.pure aw))) :=
    M.castTy (by rw [M.subTy_path, hfa]) (M.subTm w p)
  let uw : M.Tm Γih (M.path Aw fixFw (M.appArr fw (M.pure fixFw))) :=
    M.castTy (by rw [M.subTy_path, hffix]) (M.subTm w unfoldPath)
  let lobBody : M.Tm Γih (M.wkTy (M.later0 Goal) Goal) :=
    M.castTy (M.subTy_path w A a fixF).symm
      (M.transitivity pw (M.transitivity s (M.pathSymm uw)))
  M.fix Goal lobBody

/-! ### Shared Universe-Level Delayed Decoding `▷[y ← x] El y` -/

/-- The small type `▷[y ← x] El y` in context `Γ, x : ▷ U` shared by guarded recursive type
equations on `U` (`Str A` and `Rec A`, Section 2.4). -/
def laterElTy (Γ : M.Ctx) : M.Ty false (M.ext Γ (M.later0 (M.univ Γ))) :=
  let Γx := M.ext Γ (M.later0 (M.univ Γ))
  let x : M.Tm Γx (M.later0 (M.univ Γx)) :=
    M.castTy (by rw [M.subTy_later0, M.subTy_univ]) (M.var0 Γ (M.later0 (M.univ Γ)))
  let ξ := M.extDel (M.emptyDel Γx) (M.univ Γx) x
  let y : M.Tm (M.ext Γx (M.univ Γx)) (M.univ (M.ext Γx (M.univ Γx))) :=
    M.castTy (M.subTy_univ _) (M.var0 Γx (M.univ Γx))
  M.later ξ (M.el y)

/-- Strict substitution stability of `laterElTy`. -/
theorem subTy_laterElTy {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) :
    HEq (M.subTy (M.liftSub σ (M.later0 (M.univ Γ))) (M.laterElTy Γ)) (M.laterElTy Δ) := by
  dsimp only [laterElTy]
  refine (heq_of_eq (M.subTy_later _ _ _)).trans ?_
  have hLU : M.subTy σ (M.later0 (M.univ Γ)) = M.later0 (M.univ Δ) := by
    rw [M.subTy_later0, M.subTy_univ]
  let Γx := M.ext Γ (M.later0 (M.univ Γ))
  let x : M.Tm Γx (M.later0 (M.univ Γx)) :=
    M.castTy (by rw [M.subTy_later0, M.subTy_univ]) (M.var0 Γ (M.later0 (M.univ Γ)))
  have haux_L : ∀ (L' : M.Ty true Δ) (hL' : L' = M.later0 (M.univ Δ))
      (ρ' : M.Sub (M.ext Δ L') Γx)
      (hvar0 : HEq (M.subTm ρ' (M.var0 Γ (M.later0 (M.univ Γ))))
        (M.var0 Δ (M.later0 (M.univ Δ)))),
      HEq (M.later (M.subDel ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
          (M.subTy (M.liftDel ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
            (M.el (M.castTy (M.subTy_univ _) (M.var0 Γx (M.univ Γx))))))
        (M.later (M.extDel (M.emptyDel (M.ext Δ (M.later0 (M.univ Δ))))
          (M.univ (M.ext Δ (M.later0 (M.univ Δ))))
          (M.castTy (by rw [M.subTy_later0, M.subTy_univ])
            (M.var0 Δ (M.later0 (M.univ Δ)))))
          (M.el (M.castTy (M.subTy_univ _) (M.var0 (M.ext Δ (M.later0 (M.univ Δ)))
            (M.univ (M.ext Δ (M.later0 (M.univ Δ)))))))) := by
    rintro _ rfl ρ' hvar0
    apply heq_of_eq
    have h1 := M.subDel_ext_ctx ρ' (M.emptyDel Γx) (M.univ Γx) x
    have hp1 := M.subDel_ext_proj ρ' (M.emptyDel Γx) (M.univ Γx) x
    have h2 := M.subDel_ext ρ' (M.emptyDel Γx) (M.univ Γx) x
    have h3 := M.liftDel_ext ρ' (M.emptyDel Γx) (M.univ Γx) x
    have he1 := M.subDel_empty_ctx ρ'
    have hep1 := M.subDel_empty_proj ρ'
    have he2 := M.subDel_empty ρ'
    have he3 := M.liftDel_empty ρ'
    have hctx : M.subDelCtx ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x) =
        M.ext (M.ext Δ (M.later0 (M.univ Δ))) (M.univ (M.ext Δ (M.later0 (M.univ Δ)))) :=
      h1.trans (by
        have hstep : ∀ (D : M.Ctx) (hD : D = M.ext Δ (M.later0 (M.univ Δ)))
            (l : M.Sub D Γx) (hl : HEq l ρ'),
            M.ext D (M.subTy l (M.univ Γx)) =
              M.ext (M.ext Δ (M.later0 (M.univ Δ))) (M.univ (M.ext Δ (M.later0 (M.univ Δ)))) := by
          rintro D hD l hl; subst hD; cases eq_of_heq hl; rw [M.subTy_univ]
        exact hstep _ he1 _ he3)
    have hproj : HEq (M.subDelProj ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
        (M.compSub (M.wk (M.ext Δ (M.later0 (M.univ Δ))) (M.univ (M.ext Δ (M.later0 (M.univ Δ)))))
          (M.idSub (M.ext Δ (M.later0 (M.univ Δ))))) := by
      refine hp1.trans ?_
      have hstep : ∀ (D : M.Ctx) (hD : D = M.ext Δ (M.later0 (M.univ Δ)))
          (p : M.Sub D (M.ext Δ (M.later0 (M.univ Δ))))
          (hp : HEq p (M.idSub (M.ext Δ (M.later0 (M.univ Δ)))))
          (l : M.Sub D Γx) (hl : HEq l ρ'),
          HEq (M.compSub (M.wk D (M.subTy l (M.univ Γx))) p)
            (M.compSub (M.wk (M.ext Δ (M.later0 (M.univ Δ)))
              (M.univ (M.ext Δ (M.later0 (M.univ Δ)))))
              (M.idSub (M.ext Δ (M.later0 (M.univ Δ))))) := by
        rintro D hD p hp l hl; subst hD; cases eq_of_heq hp; cases eq_of_heq hl; rw [M.subTy_univ]
      exact hstep _ he1 _ hep1 _ he3
    have hξ : HEq (M.subDel ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
        (M.extDel (M.emptyDel (M.ext Δ (M.later0 (M.univ Δ))))
          (M.univ (M.ext Δ (M.later0 (M.univ Δ))))
          (M.castTy (by rw [M.subTy_later0, M.subTy_univ])
            (M.var0 Δ (M.later0 (M.univ Δ))))) := by
      refine h2.trans ?_
      have hstep : ∀ (D : M.Ctx) (hD : D = M.ext Δ (M.later0 (M.univ Δ)))
          (p : M.Sub D (M.ext Δ (M.later0 (M.univ Δ))))
          (hp : HEq p (M.idSub (M.ext Δ (M.later0 (M.univ Δ)))))
          (η : M.DelSub (M.ext Δ (M.later0 (M.univ Δ))) D p)
          (hη : HEq η (M.emptyDel (M.ext Δ (M.later0 (M.univ Δ)))))
          (l : M.Sub D Γx) (hl : HEq l ρ')
          (hlat : M.subTy ρ' (M.later (M.emptyDel Γx) (M.univ Γx)) =
            M.later η (M.subTy l (M.univ Γx))),
          HEq (M.extDel η (M.subTy l (M.univ Γx)) (M.castTy hlat (M.subTm ρ' x)))
            (M.extDel (M.emptyDel (M.ext Δ (M.later0 (M.univ Δ))))
              (M.univ (M.ext Δ (M.later0 (M.univ Δ))))
              (M.castTy (by rw [M.subTy_later0, M.subTy_univ])
                (M.var0 Δ (M.later0 (M.univ Δ))))) := by
        rintro D hD p hp η hη l hl hlat
        subst hD; cases eq_of_heq hp; cases eq_of_heq hη; cases eq_of_heq hl
        have hU' := M.subTy_univ ρ'
        have hvar : HEq (M.castTy hlat (M.subTm ρ' x))
            (M.castTy (by rw [M.subTy_later0, M.subTy_univ])
              (M.var0 Δ (M.later0 (M.univ Δ)))) :=
          (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans
            (hvar0.trans (M.castTy_heq _ _).symm))
        have hfin : ∀ (U₀ : M.Ty true (M.ext Δ (M.later0 (M.univ Δ))))
            (hU : U₀ = M.univ (M.ext Δ (M.later0 (M.univ Δ))))
            (v : M.Tm (M.ext Δ (M.later0 (M.univ Δ))) (M.later0 U₀))
            (hv : HEq v (M.castTy (by rw [M.subTy_later0, M.subTy_univ])
              (M.var0 Δ (M.later0 (M.univ Δ))))),
            HEq (M.extDel (M.emptyDel (M.ext Δ (M.later0 (M.univ Δ)))) U₀ v)
              (M.extDel (M.emptyDel (M.ext Δ (M.later0 (M.univ Δ))))
                (M.univ (M.ext Δ (M.later0 (M.univ Δ))))
                (M.castTy (by rw [M.subTy_later0, M.subTy_univ])
                  (M.var0 Δ (M.later0 (M.univ Δ))))) := by
          rintro _ rfl _ rfl; rfl
        exact hfin _ hU' _ hvar
      exact hstep _ he1 _ hep1 _ he2 _ he3 _
    refine M.later_eq_of_heq hctx hproj hξ ?_
    have hlift : HEq (M.liftDel ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
        (M.liftSub ρ' (M.univ Γx)) := by
      refine h3.trans ?_
      have hstep : ∀ (D : M.Ctx) (hD : D = M.ext Δ (M.later0 (M.univ Δ)))
          (l : M.Sub D Γx) (hl : HEq l ρ'),
          HEq (M.liftSub l (M.univ Γx)) (M.liftSub ρ' (M.univ Γx)) := by
        rintro D hD l hl; subst hD; cases eq_of_heq hl; rfl
      exact hstep _ he1 _ he3
    have hctx2 : M.subDelCtx ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x) =
        M.ext (M.ext Δ (M.later0 (M.univ Δ))) (M.subTy ρ' (M.univ Γx)) :=
      h1.trans (by
        have hstep : ∀ (D : M.Ctx) (hD : D = M.ext Δ (M.later0 (M.univ Δ)))
            (l : M.Sub D Γx) (hl : HEq l ρ'),
            M.ext D (M.subTy l (M.univ Γx)) =
              M.ext (M.ext Δ (M.later0 (M.univ Δ))) (M.subTy ρ' (M.univ Γx)) := by
          rintro D hD l hl; subst hD; cases eq_of_heq hl; rfl
        exact hstep _ he1 _ he3)
    have hvar : HEq (M.castTy (M.subTy_univ _)
        (M.subTm (M.liftDel ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
          (M.castTy (M.subTy_univ _) (M.var0 Γx (M.univ Γx)))))
        (M.castTy (M.subTy_univ _) (M.var0 (M.ext Δ (M.later0 (M.univ Δ)))
          (M.univ (M.ext Δ (M.later0 (M.univ Δ)))))) := by
      refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
      have hsub_v : HEq (M.subTm (M.liftDel ρ' (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
          (M.var0 Γx (M.univ Γx)))
          (M.subTm (M.liftSub ρ' (M.univ Γx)) (M.var0 Γx (M.univ Γx))) := by
        have hstep : ∀ (E : M.Ctx)
            (hE : E = M.ext (M.ext Δ (M.later0 (M.univ Δ))) (M.subTy ρ' (M.univ Γx)))
            (l : M.Sub E (M.ext Γx (M.univ Γx))) (hl : HEq l (M.liftSub ρ' (M.univ Γx))),
            HEq (M.subTm l (M.var0 Γx (M.univ Γx)))
              (M.subTm (M.liftSub ρ' (M.univ Γx)) (M.var0 Γx (M.univ Γx))) := by
          rintro E hE l hl; subst hE; cases eq_of_heq hl; rfl
        exact hstep _ hctx2 _ hlift
      refine hsub_v.trans ((M.subTm_liftSub_var0 ρ' (M.univ Γx)).trans ?_)
      have hU' := M.subTy_univ ρ'
      have hfin : ∀ (U₀ : M.Ty true (M.ext Δ (M.later0 (M.univ Δ))))
          (hU : U₀ = M.univ (M.ext Δ (M.later0 (M.univ Δ)))),
          HEq (M.var0 (M.ext Δ (M.later0 (M.univ Δ))) U₀)
            (M.castTy (M.subTy_univ _) (M.var0 (M.ext Δ (M.later0 (M.univ Δ)))
              (M.univ (M.ext Δ (M.later0 (M.univ Δ)))))) := by
        rintro _ rfl; exact (M.castTy_heq _ _).symm
      exact hfin _ hU'
    rw [← M.el_subTm]
    have hel_eq : ∀ (E₁ E₂ : M.Ctx) (hE : E₁ = E₂)
        (a₁ : M.Tm E₁ (M.univ E₁)) (a₂ : M.Tm E₂ (M.univ E₂)) (ha : HEq a₁ a₂),
        HEq (M.el a₁) (M.el a₂) := by rintro _ _ rfl _ _ rfl; rfl
    exact hel_eq _ _ hctx _ _ hvar
  exact haux_L _ hLU (M.liftSub σ (M.later0 (M.univ Γ)))
    ((M.subTm_liftSub_var0 σ (M.later0 (M.univ Γ))).trans (by
      have hv : ∀ (L₀ : M.Ty true Δ) (hL : L₀ = M.later0 (M.univ Δ)),
          HEq (M.var0 Δ L₀) (M.var0 Δ (M.later0 (M.univ Δ))) := by rintro _ rfl; rfl
      exact hv _ hLU))

/-- Beta unfolding `(▷[y ← x] El y)[next c / x] = ▷ (El c)` via Figure 4 (`later_beta`). -/
theorem sub0Sub_pure_laterElTy {Γ : M.Ctx} (c : M.Tm Γ (M.univ Γ)) :
    M.subTy (M.sub0Sub (M.pure c)) (M.laterElTy Γ) = M.later0 (M.el c) := by
  dsimp only [laterElTy]
  rw [M.subTy_later]
  let Γx := M.ext Γ (M.later0 (M.univ Γ))
  let x : M.Tm Γx (M.later0 (M.univ Γx)) :=
    M.castTy (by rw [M.subTy_later0, M.subTy_univ]) (M.var0 Γ (M.later0 (M.univ Γ)))
  let ρ := M.sub0Sub (M.pure c)
  have h1 := M.subDel_ext_ctx ρ (M.emptyDel Γx) (M.univ Γx) x
  have hp1 := M.subDel_ext_proj ρ (M.emptyDel Γx) (M.univ Γx) x
  have h2 := M.subDel_ext ρ (M.emptyDel Γx) (M.univ Γx) x
  have h3 := M.liftDel_ext ρ (M.emptyDel Γx) (M.univ Γx) x
  have he1 := M.subDel_empty_ctx ρ
  have hep1 := M.subDel_empty_proj ρ
  have he2 := M.subDel_empty ρ
  have he3 := M.liftDel_empty ρ
  have hctx : M.subDelCtx ρ (M.extDel (M.emptyDel Γx) (M.univ Γx) x) = M.ext Γ (M.univ Γ) :=
    h1.trans (by
      have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (l : M.Sub D Γx) (hl : HEq l ρ),
          M.ext D (M.subTy l (M.univ Γx)) = M.ext Γ (M.univ Γ) := by
        rintro _ rfl _ rfl; rw [M.subTy_univ]
      exact hstep _ he1 _ he3)
  have hproj : HEq (M.subDelProj ρ (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
      (M.compSub (M.wk Γ (M.univ Γ)) (M.idSub Γ)) := by
    refine hp1.trans ?_
    have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (p : M.Sub D Γ) (hp : HEq p (M.idSub Γ))
        (l : M.Sub D Γx) (hl : HEq l ρ),
        HEq (M.compSub (M.wk D (M.subTy l (M.univ Γx))) p)
          (M.compSub (M.wk Γ (M.univ Γ)) (M.idSub Γ)) := by
      rintro _ rfl _ rfl _ rfl; rw [M.subTy_univ]
    exact hstep _ he1 _ hep1 _ he3
  have hξ : HEq (M.subDel ρ (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
      (M.extDel (M.emptyDel Γ) (M.univ Γ) (M.pure c)) := by
    refine h2.trans ?_
    have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (p : M.Sub D Γ) (hp : HEq p (M.idSub Γ))
        (η : M.DelSub Γ D p) (hη : HEq η (M.emptyDel Γ))
        (l : M.Sub D Γx) (hl : HEq l ρ)
        (hlat : M.subTy ρ (M.later (M.emptyDel Γx) (M.univ Γx)) =
          M.later η (M.subTy l (M.univ Γx))),
        HEq (M.extDel η (M.subTy l (M.univ Γx)) (M.castTy hlat (M.subTm ρ x)))
          (M.extDel (M.emptyDel Γ) (M.univ Γ) (M.pure c)) := by
      rintro D hD p hp η hη l hl hlat
      subst D; cases eq_of_heq hp; cases eq_of_heq hη; cases eq_of_heq hl
      have hU' := M.subTy_univ ρ
      have hvar : HEq (M.castTy hlat (M.subTm ρ x)) (M.pure c) :=
        (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans (M.subTm_sub0Sub_var0 _))
      have hfin : ∀ (U₀ : M.Ty true Γ) (hU : U₀ = M.univ Γ) (v : M.Tm Γ (M.later0 U₀))
          (hv : HEq v (M.pure c)),
          HEq (M.extDel (M.emptyDel Γ) U₀ v) (M.extDel (M.emptyDel Γ) (M.univ Γ) (M.pure c)) := by
        rintro _ rfl _ rfl; rfl
      exact hfin _ hU' _ hvar
    exact hstep _ he1 _ hep1 _ he2 _ he3 _
  have hT : HEq (M.subTy (M.liftDel ρ (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
      (M.el (M.castTy (M.subTy_univ _) (M.var0 Γx (M.univ Γx)))))
      (M.el (M.castTy (M.subTy_univ _) (M.var0 Γ (M.univ Γ)))) := by
    have hlift : HEq (M.liftDel ρ (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
        (M.liftSub ρ (M.univ Γx)) := by
      refine h3.trans ?_
      have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (l : M.Sub D Γx) (hl : HEq l ρ),
          HEq (M.liftSub l (M.univ Γx)) (M.liftSub ρ (M.univ Γx)) := by
        rintro _ rfl _ rfl; rfl
      exact hstep _ he1 _ he3
    have hctx2 : M.subDelCtx ρ (M.extDel (M.emptyDel Γx) (M.univ Γx) x) =
        M.ext Γ (M.subTy ρ (M.univ Γx)) :=
      h1.trans (by
        have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (l : M.Sub D Γx) (hl : HEq l ρ),
            M.ext D (M.subTy l (M.univ Γx)) = M.ext Γ (M.subTy ρ (M.univ Γx)) := by
          rintro _ rfl _ rfl; rfl
        exact hstep _ he1 _ he3)
    have hvar : HEq (M.castTy (M.subTy_univ _)
        (M.subTm (M.liftDel ρ (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
          (M.castTy (M.subTy_univ _) (M.var0 Γx (M.univ Γx)))))
        (M.castTy (M.subTy_univ _) (M.var0 Γ (M.univ Γ))) := by
      refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
      have hsub_v : HEq (M.subTm (M.liftDel ρ (M.extDel (M.emptyDel Γx) (M.univ Γx) x))
          (M.var0 Γx (M.univ Γx)))
          (M.subTm (M.liftSub ρ (M.univ Γx)) (M.var0 Γx (M.univ Γx))) := by
        have hstep : ∀ (E : M.Ctx) (hE : E = M.ext Γ (M.subTy ρ (M.univ Γx)))
            (l : M.Sub E (M.ext Γx (M.univ Γx))) (hl : HEq l (M.liftSub ρ (M.univ Γx))),
            HEq (M.subTm l (M.var0 Γx (M.univ Γx)))
              (M.subTm (M.liftSub ρ (M.univ Γx)) (M.var0 Γx (M.univ Γx))) := by
          rintro _ rfl _ rfl; rfl
        exact hstep _ hctx2 _ hlift
      refine hsub_v.trans ((M.subTm_liftSub_var0 ρ (M.univ Γx)).trans ?_)
      have hU' := M.subTy_univ ρ
      have hfin : ∀ (U₀ : M.Ty true Γ) (hU : U₀ = M.univ Γ),
          HEq (M.var0 Γ U₀) (M.castTy (M.subTy_univ _) (M.var0 Γ (M.univ Γ))) := by
        rintro _ rfl; exact (M.castTy_heq _ _).symm
      exact hfin _ hU'
    rw [← M.el_subTm]
    have hel_eq : ∀ (E₁ E₂ : M.Ctx) (hE : E₁ = E₂)
        (a₁ : M.Tm E₁ (M.univ E₁)) (a₂ : M.Tm E₂ (M.univ E₂)) (ha : HEq a₁ a₂),
        HEq (M.el a₁) (M.el a₂) := by rintro _ _ rfl _ _ rfl; rfl
    exact hel_eq _ _ hctx _ _ hvar
  refine (M.later_eq_of_heq hctx hproj hξ hT).trans ?_
  rw [M.later_beta]
  congr 1; rw [← M.el_subTm]; congr 1; apply eq_of_heq
  exact (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans (M.subTm_sub0Sub_var0 _))

/-! ### Negative-Variance Recursive Type & Guarded Curry `Y` Combinator (Section 2.4,
  lines 746–770) -/

/-- Recursive body `x : ▷ U ⊢ Code ((▷[x' ← x] El x') → A) : U` defining `Rec A` (line 750). -/
def recTyBody {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.Tm (M.ext Γ (M.later0 (M.univ Γ)))
      (M.wkTy (M.later0 (M.univ Γ)) (M.univ Γ)) :=
  M.castTy (M.subTy_univ _).symm
    (M.code (M.arr (M.laterElTy Γ) (M.subTy (M.wk Γ (M.later0 (M.univ Γ))) A)))

theorem subTm_recTyBody {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    HEq (M.recTyBody (M.subTy σ A))
      (M.subTm (M.liftSub σ (M.later0 (M.univ Γ))) (M.recTyBody A)) := by
  dsimp only [recTyBody]
  refine (M.castTy_heq _ _).trans ?_
  refine ((M.subTm_castTy _ _ _).trans ((M.subTm_code _ _).trans ?_)).symm
  have hLU : M.subTy σ (M.later0 (M.univ Γ)) = M.later0 (M.univ Δ) := by
    rw [M.subTy_later0, M.subTy_univ]
  have hcode_eq : ∀ {L₁ L₂ : M.Ty true Δ} (hL : L₁ = L₂)
      {T₁ : M.Ty false (M.ext Δ L₁)} {T₂ : M.Ty false (M.ext Δ L₂)} (hT : HEq T₁ T₂),
      HEq (M.code T₁) (M.code T₂) := by rintro L₁ _ rfl T₁ _ rfl; rfl
  refine hcode_eq hLU ?_
  rw [M.subTy_arr, M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
  have hE := M.subTy_laterElTy σ
  have haux : ∀ (L' : M.Ty true Δ) (hL' : L' = M.later0 (M.univ Δ))
      (E' : M.Ty false (M.ext Δ L')) (hE' : HEq E' (M.laterElTy Δ)),
      HEq (M.arr E' (M.subTy (M.wk Δ L') (M.subTy σ A)))
        (M.arr (M.laterElTy Δ) (M.subTy (M.wk Δ (M.later0 (M.univ Δ))) (M.subTy σ A))) := by
    rintro _ rfl _ rfl; rfl
  exact haux _ hLU _ hE

/-- Code of `Rec A` in `U`: `RecCode A := fix x. Code ((▷[x' ← x] El x') → A)` (line 750). -/
def recTyCode {Γ : M.Ctx} (A : M.Ty false Γ) : M.Tm Γ (M.univ Γ) :=
  M.fix (M.univ Γ) (M.recTyBody A)

/-- Negative-variance guarded recursive type `Rec A := El (RecCode A)` (line 750). -/
def recTy {Γ : M.Ctx} (A : M.Ty false Γ) : M.Ty false Γ :=
  M.el (M.recTyCode A)

theorem subTm_recTyCode {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    M.castTy (M.subTy_univ σ) (M.subTm σ (M.recTyCode A)) = M.recTyCode (M.subTy σ A) := by
  apply eq_of_heq
  refine (M.castTy_heq _ _).trans ?_
  dsimp only [recTyCode]
  have hcast_eq : ∀ {α β : Type u_m} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro α _ rfl x; rfl
  have hfx := M.subTm_fix σ (M.univ Γ) (M.recTyBody A)
    (cast (by rw [M.subTy_univ σ]) (M.recTyBody (M.subTy σ A)))
    ((hcast_eq _ _).trans (M.subTm_recTyBody σ A))
  rw [hfx]
  have haux : ∀ (U₀ : M.Ty true Δ) (hU : U₀ = M.univ Δ)
      (b : M.Tm (M.ext Δ (M.later0 U₀)) (M.wkTy (M.later0 U₀) U₀))
      (hb : HEq b (M.recTyBody (M.subTy σ A))),
      HEq (M.fix U₀ b) (M.fix (M.univ Δ) (M.recTyBody (M.subTy σ A))) := by
    rintro _ rfl _ rfl; rfl
  exact haux _ (M.subTy_univ σ) _ (hcast_eq _ _)

theorem subTy_recTy {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    M.subTy σ (M.recTy A) = M.recTy (M.subTy σ A) := by
  dsimp only [recTy]
  rw [← M.el_subTm σ (M.recTyCode A), M.subTm_recTyCode σ A]

/-- Unfold path `RecCode A ~ Code (▷ (Rec A) → A)` in `U` (line 751). -/
def recTyUnfoldPath {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.Tm Γ (M.path (M.univ Γ) (M.recTyCode A) (M.code (M.arr (M.later0 (M.recTy A)) A))) :=
  have hrhs : M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
      (M.subTm (M.sub0Sub (M.pure (M.recTyCode A))) (M.recTyBody A)) =
      M.code (M.arr (M.later0 (M.recTy A)) A) := by
    apply eq_of_heq
    refine (M.castTy_heq _ _).trans ?_
    dsimp only [recTyBody]
    refine (M.subTm_castTy _ _ _).trans ((M.subTm_code _ _).trans ?_)
    apply heq_of_eq; congr 1
    rw [M.subTy_arr, M.subTy_comp, M.sub0Sub_wk, M.subTy_id, M.sub0Sub_pure_laterElTy]; rfl
  M.castTy (by
    change M.path (M.univ Γ) (M.recTyCode A)
      (M.castTy _ (M.subTm (M.sub0Sub (M.pure (M.recTyCode A))) (M.recTyBody A))) = _
    rw [hrhs])
    (M.canonicalUnfoldPath (M.univ Γ) (M.recTyBody A))

/-- Interval line of types `Rec A^i` connecting `Rec A` at `0` to `▷ (Rec A) → A` at `1`. -/
def recTyLine {Γ : M.Ctx} (A : M.Ty false Γ) : M.Ty false (M.extI Γ) :=
  M.el (M.castTy (M.subTy_univ (M.wkI Γ))
    (M.papp (M.castTy (M.subTy_path (M.wkI Γ) (M.univ Γ) _ _)
      (M.subTm (M.wkI Γ) (M.recTyUnfoldPath A))) (M.varI Γ)))

theorem subTy_subI0_recTyLine {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.subTy (M.subI0 Γ) (M.recTyLine A) = M.recTy A := by
  dsimp only [recTyLine, recTy]
  rw [← M.el_subTm]; congr 1; apply eq_of_heq
  refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
  rw [M.subTm_papp, M.subI_subI0_varI, M.papp_i0]
  exact (M.subTm_comp _ _ _).trans (by rw [M.subI0_wkI]; exact M.subTm_id _)

theorem subTy_subI1_recTyLine {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.subTy (M.subI1 Γ) (M.recTyLine A) = M.arr (M.later0 (M.recTy A)) A := by
  dsimp only [recTyLine]
  refine (M.el_subTm _ _).symm.trans ((congrArg M.el ?_).trans (M.el_code _))
  apply eq_of_heq
  refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
  rw [M.subTm_papp, M.subI_subI1_varI, M.papp_i1]
  exact (M.subTm_comp _ _ _).trans (by rw [M.subI1_wkI]; exact M.subTm_id _)

theorem subTy_recTyLine {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    M.subTy (M.liftI σ) (M.recTyLine A) = M.recTyLine (M.subTy σ A) := by
  dsimp only [recTyLine]
  rw [← M.el_subTm]; congr 1; apply eq_of_heq
  refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
  rw [M.subTm_papp, M.subI_extISub_varI]
  have hunf : HEq (M.subTm σ (M.recTyUnfoldPath A)) (M.recTyUnfoldPath (M.subTy σ A)) := by
    dsimp only [recTyUnfoldPath]
    exact (M.subTm_castTy σ _ _).trans
      ((M.subTm_canonicalUnfoldPath σ (M.univ Γ) (M.univ Δ) (M.subTy_univ σ)
        (M.recTyBody A) (M.recTyBody (M.subTy σ A)) (M.subTm_recTyBody σ A)).trans
        (M.castTy_heq _ _).symm)
  have hcomm : M.compSub (M.liftI σ) (M.wkI Γ) = M.compSub (M.wkI Δ) σ := M.extISub_wkI _ _
  have hU_eq : M.subTy (M.liftI σ) (M.subTy (M.wkI Γ) (M.univ Γ)) =
      M.subTy (M.wkI Δ) (M.univ Δ) := by
    rw [M.subTy_comp, hcomm, ← M.subTy_comp, M.subTy_univ]
  refine (M.papp_congr hU_eq ?_ ?_ ?_ rfl).trans (M.castTy_heq _ _).symm
  · refine (M.subTm_comp _ _ _).trans ?_; rw [hcomm]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    exact M.subTm_congr_heq (M.subTy_univ σ) rfl
      ((M.castTy_heq _ _).symm.trans (heq_of_eq (M.subTm_recTyCode σ A)))
  · refine (M.subTm_comp _ _ _).trans ?_; rw [hcomm]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    have hc := M.subTm_code σ (M.arr (M.later0 (M.recTy A)) A)
    have hty : M.subTy σ (M.arr (M.later0 (M.recTy A)) A) =
        M.arr (M.later0 (M.recTy (M.subTy σ A))) (M.subTy σ A) := by
      rw [M.subTy_arr, M.subTy_later0, M.subTy_recTy]
    rw [hty] at hc
    exact M.subTm_congr_heq (M.subTy_univ σ) rfl hc
  · refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans ?_))
    rw [hcomm]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    refine (M.subTm_congr_heq (by
      rw [M.subTy_path]
      have h2 := M.subTm_code σ (M.arr (M.later0 (M.recTy A)) A)
      have hty : M.subTy σ (M.arr (M.later0 (M.recTy A)) A) =
          M.arr (M.later0 (M.recTy (M.subTy σ A))) (M.subTy σ A) := by
        rw [M.subTy_arr, M.subTy_later0, M.subTy_recTy]
      rw [hty] at h2
      exact M.path_eq_of_heq (M.subTy_univ σ)
        ((M.castTy_heq _ _).symm.trans (heq_of_eq (M.subTm_recTyCode σ A))) h2) rfl hunf).trans
      (M.castTy_heq _ _).symm

/-- Unfold transport `unfold : Rec A → (▷ (Rec A) → A)` (Section 2.4, line 759). -/
def unfoldRec {Γ : M.Ctx} (A : M.Ty false Γ) (r : M.Tm Γ (M.recTy A)) :
    M.Tm Γ (M.arr (M.later0 (M.recTy A)) A) :=
  M.castTy (M.subTy_subI1_recTyLine A)
    (M.transp (M.recTyLine A) (M.castTy (M.subTy_subI0_recTyLine A).symm r))

/-- Fold transport `fold : (▷ (Rec A) → A) → Rec A` (Section 2.4, line 759). -/
def foldRec {Γ : M.Ctx} (A : M.Ty false Γ) (g : M.Tm Γ (M.arr (M.later0 (M.recTy A)) A)) :
    M.Tm Γ (M.recTy A) :=
  M.castTy (by rw [M.subTy_comp, M.subI1_revISub, M.subTy_subI0_recTyLine])
    (M.transp (M.subTy (M.revISub Γ) (M.recTyLine A))
      (M.castTy (by rw [M.subTy_comp, M.subI0_revISub, M.subTy_subI1_recTyLine]) g))

theorem subTm_unfoldRec {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ)
    (r : M.Tm Γ (M.recTy A)) :
    HEq (M.subTm σ (M.unfoldRec A r))
      (M.unfoldRec (M.subTy σ A) (M.castTy (M.subTy_recTy σ A) (M.subTm σ r))) := by
  dsimp only [unfoldRec]
  refine (M.subTm_castTy σ _ _).trans ?_
  have htr := M.subTm_transp σ (M.recTyLine A)
    (M.castTy (M.subTy_subI0_recTyLine A).symm r)
    (M.castTy (by rw [M.subTy_recTyLine, M.subTy_subI0_recTyLine, M.subTy_recTy]) (M.subTm σ r))
    ((M.castTy_heq _ _).trans (M.subTm_castTy σ _ r).symm)
  refine htr.trans ?_
  have haux : ∀ (L₁ L₂ : M.Ty false (M.extI Δ)) (hL : L₁ = L₂)
      (a₁ : M.Tm Δ (M.subTy (M.subI0 Δ) L₁)) (a₂ : M.Tm Δ (M.subTy (M.subI0 Δ) L₂))
      (ha : HEq a₁ a₂), HEq (M.transp L₁ a₁) (M.transp L₂ a₂) := by
    rintro L₁ _ rfl a₁ _ rfl; rfl
  exact (haux _ _ (M.subTy_recTyLine σ A) _ _ ((M.castTy_heq _ _).trans
    ((M.castTy_heq _ _).trans (M.castTy_heq _ _)).symm)).trans (M.castTy_heq _ _).symm

/-- Round-trip path `unfold (fold g) ~ g` (Section 2.4, line 767). -/
def unfoldRec_foldRec_path {Γ : M.Ctx} (A : M.Ty false Γ)
    (g : M.Tm Γ (M.arr (M.later0 (M.recTy A)) A)) :
    M.Tm Γ (M.path (M.arr (M.later0 (M.recTy A)) A) (M.unfoldRec A (M.foldRec A g)) g) :=
  let B := M.subTy (M.revISub Γ) (M.recTyLine A)
  have hB0 : M.subTy (M.subI0 Γ) B = M.arr (M.later0 (M.recTy A)) A := by
    dsimp only [B]; rw [M.subTy_comp, M.subI0_revISub, M.subTy_subI1_recTyLine]
  have hBrev : M.subTy (M.revISub Γ) B = M.recTyLine A := by
    dsimp only [B]; rw [M.subTy_comp, M.revISub_revISub, M.subTy_id]
  let raw := M.transp_inv_path B (M.castTy hB0.symm g)
  have hraw0 : HEq (M.castTy (by rw [M.subTy_comp (M.subI1 Γ) (M.revISub Γ) B, M.subI1_revISub])
      (M.transp (M.subTy (M.revISub Γ) B)
        (M.castTy (by rw [M.subTy_comp (M.subI0 Γ) (M.revISub Γ) B, M.subI0_revISub])
          (M.transp B (M.castTy hB0.symm g)))))
      (M.unfoldRec A (M.foldRec A g)) := by
    dsimp only [unfoldRec, foldRec]
    refine (M.castTy_heq _ _).trans ?_
    have haux : ∀ (L₁ L₂ : M.Ty false (M.extI Γ)) (hL : L₁ = L₂)
        (x₁ : M.Tm Γ (M.subTy (M.subI0 Γ) L₁)) (x₂ : M.Tm Γ (M.subTy (M.subI0 Γ) L₂))
        (hx : HEq x₁ x₂), HEq (M.transp L₁ x₁) (M.transp L₂ x₂) := by
      rintro L₁ _ rfl x₁ _ rfl; rfl
    exact (haux _ _ hBrev _ _ ((M.castTy_heq _ _).trans
      ((M.castTy_heq _ _).trans (M.castTy_heq _ _)).symm)).trans (M.castTy_heq _ _).symm
  M.castTy (M.path_eq_of_heq hB0 hraw0 (M.castTy_heq _ g)) raw

/-- Auxiliary term `Δ f := λ x. f (next[x' ← x]. (unfold x') x) : ▷ (Rec A) → A`
(Section 2.4, line 755). -/
def deltaTerm {Γ : M.Ctx} (A : M.Ty false Γ) (f : M.Tm Γ (M.arr (M.later0 A) A)) :
    M.Tm Γ (M.arr (M.later0 (M.recTy A)) A) :=
  let L := M.later0 (M.recTy A)
  let Γx := M.ext Γ L
  let wx := M.wk Γ L
  let Ax := M.subTy wx A
  let x : M.Tm Γx (M.later0 (M.recTy Ax)) :=
    M.castTy (by rw [M.subTy_later0, M.subTy_recTy]) (M.var0 Γ L)
  let ξ := M.extDel (M.emptyDel Γx) (M.recTy Ax) x
  let Γxx := M.ext Γx (M.recTy Ax)
  let wxx := M.wk Γx (M.recTy Ax)
  let Axx := M.subTy wxx Ax
  let x' : M.Tm Γxx (M.recTy Axx) := M.castTy (M.subTy_recTy wxx Ax) (M.var0 Γx (M.recTy Ax))
  let x_wk : M.Tm Γxx (M.later0 (M.recTy Axx)) :=
    M.castTy (by rw [M.wkTy_later0]; exact congrArg M.later0 (M.subTy_recTy wxx Ax))
      (M.wkTm (M.recTy Ax) x)
  let inner : M.Tm Γxx (M.wkTy (M.recTy Ax) Ax) := M.appArr (M.unfoldRec Axx x') x_wk
  let del_app : M.Tm Γx (M.later0 Ax) := M.castTy (M.later_weaken _ _ _ _) (M.next ξ inner)
  let fx : M.Tm Γx (M.arr (M.later0 Ax) Ax) :=
    M.castTy (by rw [M.subTy_arr, M.subTy_later0]) (M.subTm wx f)
  M.lam (M.appArr fx del_app)

/-- Guarded Curry `Y` combinator applied to `f : ▷ A → A`: `Y f := Δ f (next (fold (Δ f)))`
(Section 2.4, line 756). -/
def yCombApp {Γ : M.Ctx} (A : M.Ty false Γ) (f : M.Tm Γ (M.arr (M.later0 A) A)) : M.Tm Γ A :=
  M.appArr (M.deltaTerm A f) (M.pure (M.foldRec A (M.deltaTerm A f)))

/-- First-class guarded Curry `Y` combinator `Y := λ f. Δ f (next (fold (Δ f))) : (▷ A → A) → A`
(Section 2.4, line 756). -/
def yComb {Γ : M.Ctx} (A : M.Ty false Γ) : M.Tm Γ (M.arr (M.arr (M.later0 A) A) A) :=
  let F := M.arr (M.later0 A) A
  let wf := M.wk Γ F
  let Af := M.subTy wf A
  let f0 : M.Tm (M.ext Γ F) (M.arr (M.later0 Af) Af) :=
    M.castTy (by rw [M.subTy_arr, M.subTy_later0]) (M.var0 Γ F)
  M.lam (M.yCombApp Af f0)

/-- First-class guarded fixed-point combinator `fixComb := λ f. fix x. f x : (▷ A → A) → A`. -/
def fixComb {Γ : M.Ctx} (A : M.Ty false Γ) : M.Tm Γ (M.arr (M.arr (M.later0 A) A) A) :=
  let F := M.arr (M.later0 A) A
  let wf := M.wk Γ F
  let Af := M.subTy wf A
  let f0 : M.Tm (M.ext Γ F) (M.arr (M.later0 Af) Af) :=
    M.castTy (by rw [M.subTy_arr, M.subTy_later0]) (M.var0 Γ F)
  M.lam (M.fix Af (M.appArr
    (M.castTy (M.subTy_arr _ (M.later0 Af) Af) (M.wkTm (M.later0 Af) f0))
    (M.var0 (M.ext Γ F) (M.later0 Af))))

/-- Proposition `prop:Y-is-fixed-point-combinator`, Part 1 (Section 2.4, lines 762–770):
`Y f` is path equal to `f (next (Y f))` for any `f : ▷ A → A`. -/
def yComb_is_fixed_point_combinator {Γ : M.Ctx} (A : M.Ty false Γ)
    (f : M.Tm Γ (M.arr (M.later0 A) A)) :
    M.Tm Γ (M.path A (M.yCombApp A f) (M.appArr f (M.pure (M.yCombApp A f)))) :=
  let Δ := M.deltaTerm A f
  let c := M.foldRec A Δ
  -- Step 1: beta-reduce `yCombApp A f = f (pure ((unfold c) (pure c)))` using `next_beta`!
  have hbeta : M.yCombApp A f = M.appArr f (M.pure (M.appArr (M.unfoldRec A c) (M.pure c))) := by
    apply eq_of_heq
    dsimp only [yCombApp, deltaTerm]
    refine (M.appArr_lam _ _).trans ((heq_of_eq (M.subTm_appArr _ _ _)).trans ?_)
    let σ := M.sub0Sub (M.pure c)
    have hAσ : M.subTy σ (M.subTy (M.wk Γ (M.later0 (M.recTy A))) A) = A := by
      rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]
    refine M.appArr_congr (by rw [M.subTy_later0, M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
      (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]) ?_ ?_
    · exact (M.castTy_heq _ _).trans ((M.subTm_castTy σ _ _).trans
        ((M.subTm_comp _ _ f).trans (by rw [M.sub0Sub_wk]; exact M.subTm_id f)))
    · refine (M.subTm_castTy σ _ _).trans ((M.subTm_next σ _ _).trans ?_)
      let Γx := M.ext Γ (M.later0 (M.recTy A))
      let Ax := M.subTy (M.wk Γ (M.later0 (M.recTy A))) A
      let x : M.Tm Γx (M.later0 (M.recTy Ax)) :=
        M.castTy (by rw [M.subTy_later0, M.subTy_recTy]) (M.var0 Γ (M.later0 (M.recTy A)))
      have h1 := M.subDel_ext_ctx σ (M.emptyDel Γx) (M.recTy Ax) x
      have hp1 := M.subDel_ext_proj σ (M.emptyDel Γx) (M.recTy Ax) x
      have h2 := M.subDel_ext σ (M.emptyDel Γx) (M.recTy Ax) x
      have h3 := M.liftDel_ext σ (M.emptyDel Γx) (M.recTy Ax) x
      have he1 := M.subDel_empty_ctx σ
      have hep1 := M.subDel_empty_proj σ
      have he2 := M.subDel_empty σ
      have he3 := M.liftDel_empty σ
      have hctx : M.subDelCtx σ (M.extDel (M.emptyDel Γx) (M.recTy Ax) x) = M.ext Γ (M.recTy A) :=
        h1.trans (by
          have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (l : M.Sub D Γx) (hl : HEq l σ),
              M.ext D (M.subTy l (M.recTy Ax)) = M.ext Γ (M.recTy A) := by
            rintro _ rfl _ rfl; rw [M.subTy_recTy, hAσ]
          exact hstep _ he1 _ he3)
      have hproj : HEq (M.subDelProj σ (M.extDel (M.emptyDel Γx) (M.recTy Ax) x))
          (M.compSub (M.wk Γ (M.recTy A)) (M.idSub Γ)) := by
        refine hp1.trans ?_
        have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (p : M.Sub D Γ) (hp : HEq p (M.idSub Γ))
            (l : M.Sub D Γx) (hl : HEq l σ),
            HEq (M.compSub (M.wk D (M.subTy l (M.recTy Ax))) p)
              (M.compSub (M.wk Γ (M.recTy A)) (M.idSub Γ)) := by
          rintro _ rfl _ rfl _ rfl; rw [M.subTy_recTy, hAσ]
        exact hstep _ he1 _ hep1 _ he3
      have hξ : HEq (M.subDel σ (M.extDel (M.emptyDel Γx) (M.recTy Ax) x))
          (M.extDel (M.emptyDel Γ) (M.recTy A) (M.pure c)) := by
        refine h2.trans ?_
        have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (p : M.Sub D Γ) (hp : HEq p (M.idSub Γ))
            (η : M.DelSub Γ D p) (hη : HEq η (M.emptyDel Γ))
            (l : M.Sub D Γx) (hl : HEq l σ)
            (hlat : M.subTy σ (M.later (M.emptyDel Γx) (M.recTy Ax)) =
              M.later η (M.subTy l (M.recTy Ax))),
            HEq (M.extDel η (M.subTy l (M.recTy Ax)) (M.castTy hlat (M.subTm σ x)))
              (M.extDel (M.emptyDel Γ) (M.recTy A) (M.pure c)) := by
          rintro D hD p hp η hη l hl hlat
          subst D; cases eq_of_heq hp; cases eq_of_heq hη; cases eq_of_heq hl
          have hR : M.subTy σ (M.recTy Ax) = M.recTy A := by rw [M.subTy_recTy, hAσ]
          have hvar : HEq (M.castTy hlat (M.subTm σ x)) (M.pure c) :=
            (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans (M.subTm_sub0Sub_var0 _))
          have hfin : ∀ (R₀ : M.Ty false Γ) (hR : R₀ = M.recTy A) (v : M.Tm Γ (M.later0 R₀))
              (hv : HEq v (M.pure c)),
              HEq (M.extDel (M.emptyDel Γ) R₀ v)
                (M.extDel (M.emptyDel Γ) (M.recTy A) (M.pure c)) := by
            rintro _ rfl _ rfl; rfl
          exact hfin _ hR _ hvar
        exact hstep _ he1 _ hep1 _ he2 _ he3 _
      -- Build the substituted inner term on `M.ext Γ (M.recTy A)` and reduce via `next_beta`!
      let Γr := M.ext Γ (M.recTy A)
      let wr := M.wk Γ (M.recTy A)
      let Ar := M.subTy wr A
      let r0 : M.Tm Γr (M.recTy Ar) := M.castTy (M.subTy_recTy wr A) (M.var0 Γ (M.recTy A))
      let pc_wk : M.Tm Γr (M.later0 (M.recTy Ar)) :=
        M.castTy (by rw [M.wkTy_later0]; exact congrArg M.later0 (M.subTy_recTy wr A))
          (M.wkTm (M.recTy A) (M.pure c))
      let body_r : M.Tm Γr (M.wkTy (M.recTy A) A) := M.appArr (M.unfoldRec Ar r0) pc_wk
      have hlift : HEq (M.liftDel σ (M.extDel (M.emptyDel Γx) (M.recTy Ax) x))
          (M.liftSub σ (M.recTy Ax)) := by
        refine h3.trans ?_
        have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (l : M.Sub D Γx) (hl : HEq l σ),
            HEq (M.liftSub l (M.recTy Ax)) (M.liftSub σ (M.recTy Ax)) := by
          rintro _ rfl _ rfl; rfl
        exact hstep _ he1 _ he3
      have hctx2 : M.subDelCtx σ (M.extDel (M.emptyDel Γx) (M.recTy Ax) x) =
          M.ext Γ (M.subTy σ (M.recTy Ax)) :=
        h1.trans (by
          have hstep : ∀ (D : M.Ctx) (hD : D = Γ) (l : M.Sub D Γx) (hl : HEq l σ),
              M.ext D (M.subTy l (M.recTy Ax)) = M.ext Γ (M.subTy σ (M.recTy Ax)) := by
            rintro _ rfl _ rfl; rfl
          exact hstep _ he1 _ he3)
      have hR : M.subTy σ (M.recTy Ax) = M.recTy A := by rw [M.subTy_recTy, hAσ]
      let x_wk_orig : M.Tm (M.ext Γx (M.recTy Ax)) (M.later0 (M.recTy (M.wkTy (M.recTy Ax) Ax))) :=
        M.castTy (by rw [M.wkTy_later0]; exact congrArg M.later0 (M.subTy_recTy _ Ax))
          (M.wkTm (M.recTy Ax) x)
      let inner_orig : M.Tm (M.ext Γx (M.recTy Ax)) (M.wkTy (M.recTy Ax) Ax) :=
        M.appArr
          (M.unfoldRec (M.subTy (M.wk Γx (M.recTy Ax)) Ax)
            (M.castTy (M.subTy_recTy _ Ax) (M.var0 Γx (M.recTy Ax))))
          x_wk_orig
      have hbody : HEq (M.subTm (M.liftDel σ (M.extDel (M.emptyDel Γx) (M.recTy Ax) x)) inner_orig)
          body_r := by
        have hstepE : ∀ (E : M.Ctx) (hE : E = M.ext Γ (M.subTy σ (M.recTy Ax)))
            (l : M.Sub E (M.ext Γx (M.recTy Ax))) (hl : HEq l (M.liftSub σ (M.recTy Ax))),
            HEq (M.subTm l inner_orig) body_r := by
          rintro _ rfl _ rfl
          dsimp only [inner_orig]
          have hsubA : M.subTy (M.liftSub σ (M.recTy Ax)) (M.wkTy (M.recTy Ax) Ax) =
              M.wkTy (M.subTy σ (M.recTy Ax)) A := by
            rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp, hAσ]
          refine (heq_of_eq (M.subTm_appArr _ _ _)).trans ?_
          have h1' := M.subTm_unfoldRec (M.liftSub σ (M.recTy Ax)) (M.wkTy (M.recTy Ax) Ax)
            (M.castTy (M.subTy_recTy _ Ax) (M.var0 Γx (M.recTy Ax)))
          have hv0 : HEq (M.subTm (M.liftSub σ (M.recTy Ax)) (M.var0 Γx (M.recTy Ax)))
              (M.var0 Γ (M.recTy A)) := by
            refine (M.subTm_liftSub_var0 σ (M.recTy Ax)).trans ?_
            have hfin : ∀ (R₀ : M.Ty false Γ) (hR : R₀ = M.recTy A),
                HEq (M.var0 Γ R₀) (M.var0 Γ (M.recTy A)) := by rintro _ rfl; rfl
            exact hfin _ hR
          have hpc : HEq (M.subTm (M.liftSub σ (M.recTy Ax)) x_wk_orig) pc_wk := by
            dsimp only [x_wk_orig]
            refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans ?_)
            rw [M.liftSub_wk]
            refine (M.subTm_comp _ _ _).symm.trans ?_
            have hsub_x : HEq (M.subTm σ x) (M.pure c) :=
              (M.subTm_castTy _ _ _).trans (M.subTm_sub0Sub_var0 _)
            have hfin : ∀ (R₀ : M.Ty false Γ) (hR : R₀ = M.recTy A),
                HEq (M.subTm (M.wk Γ R₀) (M.subTm σ x)) pc_wk := by
              rintro _ rfl
              exact (M.subTm_congr_heq (by rw [M.subTy_later0, M.subTy_recTy, hAσ]) rfl
                hsub_x).trans (M.castTy_heq _ _).symm
            exact hfin _ hR
          have hU_heq : HEq (M.subTy (M.liftSub σ (M.recTy Ax)) (M.wkTy (M.recTy Ax) Ax))
              (M.wkTy (M.recTy A) A) := by
            rw [hsubA]
            have hf : ∀ (R₀ : M.Ty false Γ) (hR : R₀ = M.recTy A),
                HEq (M.wkTy R₀ A) (M.wkTy (M.recTy A) A) := by rintro _ rfl; rfl
            exact hf _ hR
          have hf1_heq : HEq (M.castTy (M.subTy_arr _ _ _) (M.subTm (M.liftSub σ (M.recTy Ax))
              (M.unfoldRec (M.subTy (M.wk Γx (M.recTy Ax)) Ax)
                (M.castTy (M.subTy_recTy _ Ax) (M.var0 Γx (M.recTy Ax))))))
              (M.unfoldRec Ar r0) := by
            refine (M.castTy_heq _ _).trans (h1'.trans ?_)
            have hunf_c : ∀ {R₀ : M.Ty false Γ} (hR : R₀ = M.recTy A)
                {X₁ : M.Ty false (M.ext Γ R₀)} {X₂ : M.Ty false Γr} (hX : HEq X₁ X₂)
                (u₁ : M.Tm (M.ext Γ R₀) (M.recTy X₁)) (u₂ : M.Tm Γr (M.recTy X₂))
                (hu : HEq u₁ u₂), HEq (M.unfoldRec X₁ u₁) (M.unfoldRec X₂ u₂) := by
              rintro _ rfl _ _ rfl _ _ rfl; rfl
            exact hunf_c hR hU_heq _ r0
              ((M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans
                (hv0.trans (M.castTy_heq _ _).symm)))
          have hfin3 : ∀ (R₀ : M.Ty false Γ) (hR : R₀ = M.recTy A)
              (A₁ : M.Ty false (M.ext Γ R₀)) (B₁ : M.Ty false (M.ext Γ R₀))
              (hA₁ : HEq A₁ (M.later0 (M.recTy Ar))) (hB₁ : HEq B₁ Ar)
              (f₁ : M.Tm (M.ext Γ R₀) (M.arr A₁ B₁)) (hf₁ : HEq f₁ (M.unfoldRec Ar r0))
              (a₁ : M.Tm (M.ext Γ R₀) A₁) (ha₁ : HEq a₁ pc_wk),
              HEq (M.appArr f₁ a₁) body_r := by
            rintro _ rfl _ _ rfl rfl _ rfl _ rfl; rfl
          exact hfin3 _ hR _ _ (by
            have h1 : M.subTy (M.liftSub σ (M.recTy Ax))
              (M.later0 (M.recTy (M.wkTy (M.recTy Ax) Ax))) =
                M.later0 (M.recTy (M.subTy (M.liftSub σ (M.recTy Ax)) (M.wkTy (M.recTy Ax) Ax)))
                  := by
              rw [M.subTy_later0 (M.liftSub σ (M.recTy Ax)),
                M.subTy_recTy (M.liftSub σ (M.recTy Ax))]
            rw [h1]
            have hf : ∀ (R₀ : M.Ty false Γ) (hR : R₀ = M.recTy A)
                (U : M.Ty false (M.ext Γ R₀)) (hU : HEq U Ar),
                HEq (M.later0 (M.recTy U)) (M.later0 (M.recTy Ar)) := by
              rintro _ rfl _ rfl; rfl
            exact hf _ hR _ hU_heq) hU_heq _ hf1_heq _ hpc
        exact hstepE _ hctx2 _ hlift
      have hstep1 : HEq (M.next (M.subDel σ (M.extDel (M.emptyDel Γx) (M.recTy Ax) x))
            (M.subTm (M.liftDel σ (M.extDel (M.emptyDel Γx) (M.recTy Ax) x)) inner_orig))
          (M.next (M.extDel (M.emptyDel Γ) (M.recTy A) (M.pure c)) body_r) :=
        M.heq_next_of_eq hctx hproj hξ
          (by
            have hstepE : ∀ (E : M.Ctx) (hE : E = M.ext Γ (M.subTy σ (M.recTy Ax)))
                (l : M.Sub E (M.ext Γx (M.recTy Ax))) (hl : HEq l (M.liftSub σ (M.recTy Ax))),
                HEq (M.subTy l (M.wkTy (M.recTy Ax) Ax)) (M.wkTy (M.recTy A) A) := by
              rintro _ rfl _ rfl
              rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp, hAσ]
              have hf : ∀ (R₀ : M.Ty false Γ) (hR : R₀ = M.recTy A),
                  HEq (M.wkTy R₀ A) (M.wkTy (M.recTy A) A) := by rintro _ rfl; rfl
              exact hf _ hR
            exact hstepE _ hctx2 _ hlift)
          hbody
      refine hstep1.trans ((M.next_beta (M.emptyDel Γ) (M.recTy A) c body_r).trans ?_)
      refine M.heq_next_of_eq rfl HEq.rfl HEq.rfl
        (heq_of_eq (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])) ?_
      dsimp only [body_r]
      refine (heq_of_eq (M.subTm_appArr _ _ _)).trans ?_
      have hAr0 : M.subTy (M.sub0Sub c) Ar = A := by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]
      refine M.appArr_congr (by rw [M.subTy_later0, M.subTy_recTy, hAr0]) hAr0 ?_ ?_
      · refine (M.castTy_heq _ _).trans ((M.subTm_unfoldRec (M.sub0Sub c) Ar r0).trans ?_)
        have hunf_c : ∀ {X₁ X₂ : M.Ty false Γ} (hX : X₁ = X₂)
            (u₁ : M.Tm Γ (M.recTy X₁)) (u₂ : M.Tm Γ (M.recTy X₂)) (hu : HEq u₁ u₂),
            HEq (M.unfoldRec X₁ u₁) (M.unfoldRec X₂ u₂) := by rintro X₁ _ rfl u₁ _ rfl; rfl
        exact hunf_c hAr0 _ c
          ((M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans (M.subTm_sub0Sub_var0 c)))
      · exact (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ (M.pure c)).trans
          (by rw [M.sub0Sub_wk]; exact M.subTm_id (M.pure c)))
  -- Step 2: Congruence along `g ↦ f (pure (g (pure c)))` applied to `unfoldRec_foldRec_path A Δ`!
  let G := M.arr (M.later0 (M.recTy A)) A
  let wg := M.wk Γ G
  let Ag := M.subTy wg A
  let fg : M.Tm (M.ext Γ G) (M.arr (M.later0 Ag) Ag) :=
    M.castTy (by rw [M.subTy_arr, M.subTy_later0]) (M.subTm wg f)
  let g0 : M.Tm (M.ext Γ G) (M.arr (M.later0 (M.recTy Ag)) Ag) :=
    M.castTy (by rw [M.subTy_arr, M.subTy_later0, M.subTy_recTy]) (M.var0 Γ G)
  let pcg : M.Tm (M.ext Γ G) (M.later0 (M.recTy Ag)) :=
    M.castTy (by rw [M.subTy_later0, M.subTy_recTy]) (M.subTm wg (M.pure c))
  let ctxFn : M.Tm Γ (M.arr G A) := M.lam (M.appArr fg (M.pure (M.appArr g0 pcg)))
  have hctxFn : ∀ (g : M.Tm Γ G), M.appArr ctxFn g =
    M.appArr f (M.pure (M.appArr g (M.pure c))) := by
    intro g; apply eq_of_heq; dsimp only [ctxFn]
    refine (M.appArr_lam _ _).trans ((heq_of_eq (M.subTm_appArr _ _ _)).trans ?_)
    have hAg0 : M.subTy (M.sub0Sub g) Ag = A := by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]
    refine M.appArr_congr (by rw [M.subTy_later0, hAg0]) hAg0 ?_ ?_
    · exact (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans
        ((M.subTm_comp _ _ f).trans (by rw [M.sub0Sub_wk]; exact M.subTm_id f)))
    · refine (M.subTm_pure _ _).trans ?_
      refine M.heq_next_of_eq rfl HEq.rfl HEq.rfl (heq_of_eq hAg0) ?_
      refine (heq_of_eq (M.subTm_appArr _ _ _)).trans ?_
      refine M.appArr_congr (by rw [M.subTy_later0, M.subTy_recTy, hAg0]) hAg0 ?_ ?_
      · exact (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans (M.subTm_sub0Sub_var0 g))
      · exact (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ (M.pure c)).trans
          (by rw [M.sub0Sub_wk]; exact M.subTm_id (M.pure c)))
  let p := M.pathCongr ctxFn (M.unfoldRec_foldRec_path A Δ)
  M.castTy (by rw [hctxFn, hctxFn, ← hbeta]; rfl) p

/-- Proposition `prop:Y-is-fixed-point-combinator`, Part 2 (Section 2.4, line 764):
by Proposition `prop:unique-fix` and `funext`, `Y` is path equal to `fix`. -/
def yComb_path_eq_fix {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.Tm Γ (M.path (M.arr (M.arr (M.later0 A) A) A) (M.yComb A) (M.fixComb A)) :=
  let F := M.arr (M.later0 A) A
  let Γf := M.ext Γ F
  let wf := M.wk Γ F
  let Af := M.subTy wf A
  let f0 : M.Tm Γf (M.arr (M.later0 Af) Af) :=
    M.castTy (by rw [M.subTy_arr, M.subTy_later0]) (M.var0 Γ F)
  have hY : M.wkArrApp (M.yComb A) = M.yCombApp Af f0 := M.wkArrApp_lam (M.yCombApp Af f0)
  have hFix : M.wkArrApp (M.fixComb A) =
      M.fix Af (M.appArr
        (M.castTy (M.subTy_arr _ (M.later0 Af) Af) (M.wkTm (M.later0 Af) f0))
        (M.var0 Γf (M.later0 Af))) :=
    M.wkArrApp_lam _
  let pw : M.Tm Γf (M.path Af (M.wkArrApp (M.yComb A)) (M.wkArrApp (M.fixComb A))) :=
    M.castTy (by rw [hY, hFix])
      (M.uniqueGuardedFix Af f0 (M.yCombApp Af f0) (M.yComb_is_fixed_point_combinator Af f0))
  M.funextApp (M.yComb A) (M.fixComb A) (M.lam pw)

end GcttCwF

end Papers.arxiv_1606_05223
