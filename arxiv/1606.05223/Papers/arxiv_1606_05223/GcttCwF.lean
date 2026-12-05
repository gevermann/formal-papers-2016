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

/-!
# Category with Families (CwF) Signature for Guarded Cubical Type Theory (GCTT)

This module defines the algebraic structure `GcttCwF` of a two-level Category with Families
modeling Guarded Cubical Type Theory (Birkedal et al., *Guarded Cubical Type Theory: Path
Equality for Guarded Recursion*, `arXiv:1606.05223`, Section 2, Figures 1–6), together with the
basic derived combinators valid in every `GcttCwF` model:

- `BaseCwF`: two-level Category with Families (`false` = small types in `U`, `true` = large types)
  with context extension, projections, variables, and substitution combinators.
- `GcttCwF`: extends `BaseCwF` with `Nat`, `Σ`, `Π`, a Russell-style universe `U` (`el`/`code`
  strict bijection between `Tm Γ U` and `Ty false Γ`), the De Morgan interval `𝕀`, the bounded
  distributive face lattice `𝔽`, context restriction `Γ, φ`, empty and binary systems, Path types
  (Figure 1), Kan composition `comp` (lines 363–373), delayed substitutions `ξ : Γ ⇝ Δ` (Figure 2),
  later types `▷[ξ] A` and `next[ξ]. t` (Figure 3) obeying Figures 4–5 (`weaken`, `exchange`,
  `beta`, `eta`), and delayed fixed points `dfix^r x. t` (Figure 6) obeying ONLY the `1`-endpoint
  unfolding law `dfix^1 x. t = next (t[dfix^0 x. t / x])`.

## Main definitions

- `BaseCwF`, `GcttCwF`: Category with Families signature for GCTT.
- `BaseCwF.castTy`, `BaseCwF.liftSub`, `BaseCwF.sub0Sub`, `BaseCwF.swapSub`: CwF combinators.
- `GcttCwF.pathRefl`, `GcttCwF.pathSymm`, `GcttCwF.pathCongr`: basic path operations (Section 2.1,
  line 341).
- `GcttCwF.pure`, `GcttCwF.laterApp`, `GcttCwF.laterCode`: applicative functor structure and
  `▷̂ : ▷ U → U` (Section 2.2, lines 436–441).
- `GcttCwF.fixAt`, `GcttCwF.fix`: derived fixed-point combinator `fix^r x. t := t[dfix^r x. t / x]`
  (Section 2.3, line 580).
-/

public section

namespace Papers.arxiv_1606_05223

universe u_c u_s u_t u_m u_i u_f u_d

/-! ### Base Two-Level Category with Families -/

/-- Base two-level Category with Families (`false` = small types, `true` = large types). -/
structure BaseCwF where
  /-- Contexts `Γ`. -/
  Ctx : Type u_c
  /-- Context morphisms (substitutions) `σ : Δ → Γ`. -/
  Sub : Ctx → Ctx → Type u_s
  /-- Identity substitution `id : Γ → Γ`. -/
  idSub : ∀ Γ, Sub Γ Γ
  /-- Composition of substitutions `τ ∘ σ : Θ → Γ` (in categorical order `τ` then `σ`). -/
  compSub : ∀ {Θ Δ Γ}, Sub Θ Δ → Sub Δ Γ → Sub Θ Γ
  id_compSub : ∀ {Δ Γ} (σ : Sub Δ Γ), compSub (idSub Δ) σ = σ
  compSub_id : ∀ {Δ Γ} (σ : Sub Δ Γ), compSub σ (idSub Γ) = σ
  compSub_assoc : ∀ {Ξ Θ Δ Γ} (υ : Sub Ξ Θ) (τ : Sub Θ Δ) (σ : Sub Δ Γ),
    compSub (compSub υ τ) σ = compSub υ (compSub τ σ)
  /-- Empty context `·`. -/
  emptyCtx : Ctx
  /-- Terminal substitution `Γ → ·`. -/
  toEmpty : ∀ Γ, Sub Γ emptyCtx
  toEmpty_uniq : ∀ {Γ} (σ : Sub Γ emptyCtx), σ = toEmpty Γ
  /-- Types `Γ ⊢ A` at universe level `ℓ` (`false` = small, `true` = large). -/
  Ty : Bool → Ctx → Type u_t
  /-- Terms `Γ ⊢ t : A`. -/
  Tm : ∀ {ℓ : Bool} (Γ : Ctx), Ty ℓ Γ → Type u_m
  /-- Substitution on types `A[σ]`. -/
  subTy : ∀ {ℓ Δ Γ}, Sub Δ Γ → Ty ℓ Γ → Ty ℓ Δ
  subTy_id : ∀ {ℓ Γ} (A : Ty ℓ Γ), subTy (idSub Γ) A = A
  subTy_comp : ∀ {ℓ Θ Δ Γ} (τ : Sub Θ Δ) (σ : Sub Δ Γ) (A : Ty ℓ Γ),
    subTy τ (subTy σ A) = subTy (compSub τ σ) A
  /-- Substitution on terms `t[σ]`. -/
  subTm : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} (σ : Sub Δ Γ), Tm Γ A → Tm Δ (subTy σ A)
  subTm_id : ∀ {ℓ Γ} {A : Ty ℓ Γ} (t : Tm Γ A), HEq (subTm (idSub Γ) t) t
  subTm_comp : ∀ {ℓ Θ Δ Γ} {A : Ty ℓ Γ} (τ : Sub Θ Δ) (σ : Sub Δ Γ) (t : Tm Γ A),
    HEq (subTm τ (subTm σ t)) (subTm (compSub τ σ) t)
  /-- Context extension `Γ, x : A`. -/
  ext : ∀ {ℓ} (Γ : Ctx), Ty ℓ Γ → Ctx
  /-- Weakening projection `p : (Γ, x : A) → Γ`. -/
  wk : ∀ {ℓ} (Γ : Ctx) (A : Ty ℓ Γ), Sub (ext Γ A) Γ
  /-- Top variable `v₀ : A[p]`. -/
  var0 : ∀ {ℓ} (Γ : Ctx) (A : Ty ℓ Γ), Tm (ext Γ A) (subTy (wk Γ A) A)
  /-- Substitution extension `⟨σ, t⟩ : Δ → (Γ, x : A)`. -/
  extSub : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} (σ : Sub Δ Γ), Tm Δ (subTy σ A) → Sub Δ (ext Γ A)
  extSub_wk : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} (σ : Sub Δ Γ) (t : Tm Δ (subTy σ A)),
    compSub (extSub σ t) (wk Γ A) = σ
  subTm_extSub_var0 : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} (σ : Sub Δ Γ) (t : Tm Δ (subTy σ A)),
    HEq (subTm (extSub σ t) (var0 Γ A)) t
  compSub_extSub : ∀ {ℓ Θ Δ Γ} {A : Ty ℓ Γ} (τ : Sub Θ Δ) (σ : Sub Δ Γ) (t : Tm Δ (subTy σ A)),
    compSub τ (extSub σ t) = extSub (compSub τ σ) (subTy_comp τ σ A ▸ subTm τ t)
  extSub_eta : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} (ρ : Sub Δ (ext Γ A)),
    extSub (compSub ρ (wk Γ A)) (subTy_comp ρ (wk Γ A) A ▸ subTm ρ (var0 Γ A)) = ρ

namespace BaseCwF

variable (M : BaseCwF.{u_c, u_s, u_t, u_m})

/-- Transport a term across an equality of types. -/
@[expose]
def castTy {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ} (h : A = B) (t : M.Tm Γ A) : M.Tm Γ B :=
  h ▸ t

theorem castTy_rfl {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} (t : M.Tm Γ A) :
    M.castTy rfl t = t := rfl

theorem castTy_heq {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ} (h : A = B) (t : M.Tm Γ A) :
    HEq (M.castTy h t) t := by
  cases h; rfl

theorem castTy_castTy {ℓ : Bool} {Γ : M.Ctx} {A B C : M.Ty ℓ Γ}
    (h₁ : A = B) (h₂ : B = C) (t : M.Tm Γ A) :
    M.castTy h₂ (M.castTy h₁ t) = M.castTy (h₁.trans h₂) t := by
  cases h₁; cases h₂; rfl

theorem subTm_castTy {ℓ : Bool} {Δ Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (σ : M.Sub Δ Γ) (h : A = B) (t : M.Tm Γ A) :
    HEq (M.subTm σ (M.castTy h t)) (M.subTm σ t) := by
  cases h; rfl

theorem subTm_congr {ℓ : Bool} {Δ Γ : M.Ctx} {A : M.Ty ℓ Γ}
    {σ₁ σ₂ : M.Sub Δ Γ} (hσ : σ₁ = σ₂) {t₁ t₂ : M.Tm Γ A} (ht : t₁ = t₂) :
    HEq (M.subTm σ₁ t₁) (M.subTm σ₂ t₂) := by
  subst hσ; subst ht; rfl

theorem subTm_congr_heq {ℓ : Bool} {Δ Γ : M.Ctx} {A₁ A₂ : M.Ty ℓ Γ} (hA : A₁ = A₂)
    {σ₁ σ₂ : M.Sub Δ Γ} (hσ : σ₁ = σ₂) {t₁ : M.Tm Γ A₁} {t₂ : M.Tm Γ A₂} (ht : HEq t₁ t₂) :
    HEq (M.subTm σ₁ t₁) (M.subTm σ₂ t₂) := by
  subst hA; subst hσ; cases eq_of_heq ht; rfl

theorem extSub_congr {ℓ : Bool} {Δ Γ : M.Ctx} {A : M.Ty ℓ Γ}
    {σ₁ σ₂ : M.Sub Δ Γ} (hσ : σ₁ = σ₂)
    {t₁ : M.Tm Δ (M.subTy σ₁ A)} {t₂ : M.Tm Δ (M.subTy σ₂ A)} (ht : HEq t₁ t₂) :
    M.extSub σ₁ t₁ = M.extSub σ₂ t₂ := by
  subst hσ; cases eq_of_heq ht; rfl

/-- Single-variable substitution `⟨id, t⟩ : Γ → (Γ, x : A)`. -/
def sub0Sub {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} (t : M.Tm Γ A) : M.Sub Γ (M.ext Γ A) :=
  M.extSub (M.idSub Γ) (M.castTy (M.subTy_id A).symm t)

/-- Lift a substitution `σ : Δ → Γ` under a binder `x : A`. -/
def liftSub {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty ℓ Γ) :
    M.Sub (M.ext Δ (M.subTy σ A)) (M.ext Γ A) :=
  M.extSub (M.compSub (M.wk Δ (M.subTy σ A)) σ)
    (M.castTy (M.subTy_comp (M.wk Δ (M.subTy σ A)) σ A) (M.var0 Δ (M.subTy σ A)))

/-- Weaken a type `Γ ⊢ B` along `x : A`. -/
abbrev wkTy {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ₁ Γ) (B : M.Ty ℓ₂ Γ) :
    M.Ty ℓ₂ (M.ext Γ A) :=
  M.subTy (M.wk Γ A) B

/-- Weaken a term `Γ ⊢ t : B` along `x : A`. -/
abbrev wkTm {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ₁ Γ) {B : M.Ty ℓ₂ Γ} (t : M.Tm Γ B) :
    M.Tm (M.ext Γ A) (M.wkTy A B) :=
  M.subTm (M.wk Γ A) t

/-- Substituting into a weakened type composes with the weakening projection. -/
theorem subTy_wkTy {ℓ₁ ℓ₂ : Bool} {Δ Γ : M.Ctx} {A : M.Ty ℓ₁ Γ}
    (τ : M.Sub Δ (M.ext Γ A)) (B : M.Ty ℓ₂ Γ) :
    M.subTy τ (M.wkTy A B) = M.subTy (M.compSub τ (M.wk Γ A)) B :=
  M.subTy_comp τ (M.wk Γ A) B

/-- Weakening a substituted type composes the weakening projection with the substitution. -/
theorem wkTy_subTy {ℓ₁ ℓ₂ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    (A : M.Ty ℓ₁ Δ) (B : M.Ty ℓ₂ Γ) :
    M.wkTy A (M.subTy σ B) = M.subTy (M.compSub (M.wk Δ A) σ) B :=
  M.subTy_comp (M.wk Δ A) σ B

/-- Substituting into a weakened term composes with the weakening projection. -/
theorem subTm_wkTm {ℓ₁ ℓ₂ : Bool} {Δ Γ : M.Ctx} {A : M.Ty ℓ₁ Γ}
    (τ : M.Sub Δ (M.ext Γ A)) {B : M.Ty ℓ₂ Γ} (t : M.Tm Γ B) :
    HEq (M.subTm τ (M.wkTm A t)) (M.subTm (M.compSub τ (M.wk Γ A)) t) :=
  M.subTm_comp τ (M.wk Γ A) t

/-- Second de Bruijn variable `v₁ : A[p][p]` in `Γ, x : A, y : B`. -/
def var1 {ℓ₁ ℓ₂ : Bool} (Γ : M.Ctx) (A : M.Ty ℓ₁ Γ) (B : M.Ty ℓ₂ (M.ext Γ A)) :
    M.Tm (M.ext (M.ext Γ A) B) (M.subTy (M.compSub (M.wk (M.ext Γ A) B) (M.wk Γ A)) A) :=
  M.castTy (M.subTy_comp (M.wk (M.ext Γ A) B) (M.wk Γ A) A) (M.wkTm B (M.var0 Γ A))

/-- Context exchange substitution `(Γ, y : C, x : B[p]) → (Γ, x : B, y : C[p])`. -/
def swapSub {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (B : M.Ty ℓ₁ Γ) (C : M.Ty ℓ₂ Γ) :
    M.Sub (M.ext (M.ext Γ C) (M.wkTy C B)) (M.ext (M.ext Γ B) (M.wkTy B C)) :=
  M.extSub
    (M.extSub (M.compSub (M.wk (M.ext Γ C) (M.wkTy C B)) (M.wk Γ C))
      (M.castTy (M.subTy_comp (M.wk (M.ext Γ C) (M.wkTy C B)) (M.wk Γ C) B)
        (M.var0 (M.ext Γ C) (M.wkTy C B))))
    (M.castTy (by rw [M.subTy_comp, M.extSub_wk]) (M.var1 Γ C (M.wkTy C B)))

theorem sub0Sub_wk {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} (t : M.Tm Γ A) :
    M.compSub (M.sub0Sub t) (M.wk Γ A) = M.idSub Γ :=
  M.extSub_wk (M.idSub Γ) _

theorem subTm_sub0Sub_var0 {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} (t : M.Tm Γ A) :
    HEq (M.subTm (M.sub0Sub t) (M.var0 Γ A)) t :=
  (M.subTm_extSub_var0 (M.idSub Γ) _).trans (M.castTy_heq _ t)

theorem liftSub_wk {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty ℓ Γ) :
    M.compSub (M.liftSub σ A) (M.wk Γ A) = M.compSub (M.wk Δ (M.subTy σ A)) σ :=
  M.extSub_wk _ _

theorem subTm_liftSub_var0 {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty ℓ Γ) :
    HEq (M.subTm (M.liftSub σ A) (M.var0 Γ A)) (M.var0 Δ (M.subTy σ A)) :=
  (M.subTm_extSub_var0 _ _).trans (M.castTy_heq _ _)

theorem compSub_sub0Sub_liftSub {ℓ : Bool} {Δ Γ : M.Ctx} {A : M.Ty ℓ Γ}
    (σ : M.Sub Δ Γ) (t : M.Tm Δ (M.subTy σ A)) :
    M.compSub (M.sub0Sub t) (M.liftSub σ A) = M.extSub σ t := by
  dsimp only [liftSub, sub0Sub]
  rw [M.compSub_extSub]
  refine M.extSub_congr (by rw [← M.compSub_assoc, M.extSub_wk, M.id_compSub]) ?_
  have hcast : ∀ {X Y : M.Ty ℓ Δ} (h : X = Y) (x : M.Tm Δ X), HEq (h ▸ x : M.Tm Δ Y) x := by
    rintro X _ rfl x; rfl
  refine (hcast _ _).trans ?_
  refine (M.subTm_castTy _ _ _).trans ?_
  exact (M.subTm_extSub_var0 (M.idSub Δ) _).trans (M.castTy_heq _ t)

theorem compSub_sub0Sub_eq {ℓ : Bool} {Δ Γ : M.Ctx} {A : M.Ty ℓ Γ}
    (σ : M.Sub Δ Γ) (t : M.Tm Γ A) :
    M.compSub σ (M.sub0Sub t) = M.compSub (M.sub0Sub (M.subTm σ t)) (M.liftSub σ A) := by
  rw [M.compSub_sub0Sub_liftSub]
  dsimp only [sub0Sub]
  rw [M.compSub_extSub]
  refine M.extSub_congr (M.compSub_id σ) ?_
  have hcast : ∀ {X Y : M.Ty ℓ Δ} (h : X = Y) (x : M.Tm Δ X), HEq (h ▸ x : M.Tm Δ Y) x := by
    rintro X _ rfl x; rfl
  exact (hcast _ _).trans (M.subTm_castTy σ _ t)

theorem liftSub_comp {ℓ : Bool} {Θ Δ Γ : M.Ctx} (τ : M.Sub Θ Δ) (σ : M.Sub Δ Γ) (A : M.Ty ℓ Γ) :
    M.compSub (M.liftSub τ (M.subTy σ A)) (M.liftSub σ A) =
      M.extSub (M.compSub (M.wk Θ (M.subTy τ (M.subTy σ A))) (M.compSub τ σ))
        (M.castTy (by rw [← M.subTy_comp, ← M.subTy_comp])
          (M.var0 Θ (M.subTy τ (M.subTy σ A)))) := by
  dsimp only [liftSub]
  rw [M.compSub_extSub]
  refine M.extSub_congr (by rw [← M.compSub_assoc, M.extSub_wk, M.compSub_assoc]) ?_
  have hcast : ∀ {X Y : M.Ty ℓ (M.ext Θ (M.subTy τ (M.subTy σ A)))} (h : X = Y)
      (x : M.Tm _ X), HEq (h ▸ x : M.Tm _ Y) x := by
    rintro X _ rfl x; rfl
  refine (hcast _ _).trans ?_
  refine (M.subTm_castTy _ _ _).trans ?_
  refine (M.subTm_extSub_var0 _ _).trans ?_
  exact (M.castTy_heq _ _).trans (M.castTy_heq _ _).symm

theorem liftSub_comp_heq {ℓ : Bool} {Θ Δ Γ : M.Ctx} (τ : M.Sub Θ Δ) (σ : M.Sub Δ Γ)
    (A : M.Ty ℓ Γ) :
    HEq (M.compSub (M.liftSub τ (M.subTy σ A)) (M.liftSub σ A))
      (M.liftSub (M.compSub τ σ) A) := by
  rw [M.liftSub_comp]
  have hty := M.subTy_comp τ σ A
  have haux : ∀ (Y : M.Ty ℓ Θ) (hY : Y = M.subTy (M.compSub τ σ) A)
      (hEq : M.subTy (M.wk Θ Y) Y = M.subTy (M.compSub (M.wk Θ Y) (M.compSub τ σ)) A),
      HEq (M.extSub (M.compSub (M.wk Θ Y) (M.compSub τ σ)) (M.castTy hEq (M.var0 Θ Y)))
        (M.liftSub (M.compSub τ σ) A) := by
    rintro _ rfl hEq; rfl
  exact haux _ hty _

theorem swapSub_wk_wk {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (B : M.Ty ℓ₁ Γ) (C : M.Ty ℓ₂ Γ) :
    M.compSub (M.swapSub B C) (M.compSub (M.wk (M.ext Γ B) (M.wkTy B C)) (M.wk Γ B)) =
      M.compSub (M.wk (M.ext Γ C) (M.wkTy C B)) (M.wk Γ C) := by
  dsimp only [swapSub]
  rw [← M.compSub_assoc, M.extSub_wk, M.extSub_wk]

theorem var1_heq_wkTm_var0 {ℓ₁ ℓ₂ : Bool} (Γ : M.Ctx) (A : M.Ty ℓ₁ Γ)
    (B : M.Ty ℓ₂ (M.ext Γ A)) :
    HEq (M.var1 Γ A B) (M.wkTm B (M.var0 Γ A)) :=
  M.castTy_heq _ _

theorem subTm_swapSub_var0 {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (B : M.Ty ℓ₁ Γ) (C : M.Ty ℓ₂ Γ) :
    HEq (M.subTm (M.swapSub B C) (M.var0 (M.ext Γ B) (M.wkTy B C)))
      (M.var1 Γ C (M.wkTy C B)) :=
  (M.subTm_extSub_var0 _ _).trans (M.castTy_heq _ _)

theorem subTm_swapSub_var1 {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (B : M.Ty ℓ₁ Γ) (C : M.Ty ℓ₂ Γ) :
    HEq (M.subTm (M.swapSub B C) (M.var1 Γ B (M.wkTy B C)))
      (M.var0 (M.ext Γ C) (M.wkTy C B)) := by
  dsimp only [var1, swapSub]
  refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans ?_)
  rw [M.extSub_wk]
  exact (M.subTm_extSub_var0 _ _).trans (M.castTy_heq _ _)

end BaseCwF

/-! ### Full Guarded Cubical Type Theory CwF -/

/-- Full two-level Category with Families for Guarded Cubical Type Theory (Section 2,
Figures 1–6 of Birkedal et al., `arXiv:1606.05223`). -/
structure GcttCwF extends BaseCwF.{u_c, u_s, u_t, u_m} where
  -- Standard Type Formers (`Nat`, `Σ`, `Π`)

  /-- Natural numbers type `Nat`. -/
  nat : ∀ {ℓ : Bool} (Γ : Ctx), Ty ℓ Γ
  subTy_nat : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ), subTy σ (nat (ℓ := ℓ) Γ) = nat (ℓ := ℓ) Δ
  /-- Zero constructor `0 : Nat`. -/
  natZero : ∀ {ℓ} (Γ : Ctx), Tm Γ (nat (ℓ := ℓ) Γ)
  subTm_natZero : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ), HEq (subTm σ (natZero (ℓ := ℓ) Γ)) (natZero (ℓ := ℓ) Δ)
  /-- Successor constructor `succ : Nat → Nat`. -/
  natSucc : ∀ {ℓ Γ}, Tm Γ (nat (ℓ := ℓ) Γ) → Tm Γ (nat (ℓ := ℓ) Γ)
  subTm_natSucc : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ) (n : Tm Γ (nat (ℓ := ℓ) Γ)),
    HEq (subTm σ (natSucc n)) (natSucc (toBaseCwF.castTy (subTy_nat σ) (subTm σ n)))
  /-- Primitive recursion on `Nat`. -/
  natRec : ∀ {ℓ Γ} (A : Ty ℓ Γ), Tm Γ A →
    Tm (ext (ext Γ (nat (ℓ := ℓ) Γ)) (subTy (wk Γ (nat (ℓ := ℓ) Γ)) A))
      (subTy (compSub (wk _ _) (wk Γ (nat (ℓ := ℓ) Γ))) A) →
    Tm Γ (nat (ℓ := ℓ) Γ) → Tm Γ A
  natRec_zero : ∀ {ℓ Γ} (A : Ty ℓ Γ) (z s), natRec A z s (natZero Γ) = z
  natRec_succ : ∀ {ℓ Γ} (A : Ty ℓ Γ) (z s) (n : Tm Γ (nat (ℓ := ℓ) Γ)),
    HEq (natRec A z s (natSucc n))
      (subTm (extSub (toBaseCwF.sub0Sub n)
        (toBaseCwF.castTy (by
          dsimp only [BaseCwF.sub0Sub]
          rw [subTy_comp, extSub_wk, subTy_id]) (natRec A z s n))) s)
  subTm_natRec : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ) (A : Ty ℓ Γ) (z s) (n : Tm Γ (nat (ℓ := ℓ) Γ)),
    HEq (subTm σ (natRec A z s n))
      (natRec (subTy σ A) (subTm σ z)
        (toBaseCwF.castTy (by
          refine (subTy_comp _ _ _).trans ?_
          rw [← compSub_assoc, extSub_wk, extSub_wk,
            ← compSub_assoc, ← subTy_comp])
          (subTm (extSub
            (extSub (compSub (wk _ _) (compSub (wk Δ (nat Δ)) σ))
              (toBaseCwF.castTy (by
                rw [subTy_comp, subTy_nat, subTy_nat, subTy_nat])
                (subTm (wk (ext Δ (nat Δ)) (subTy (wk Δ (nat Δ)) (subTy σ A)))
                  (var0 Δ (nat Δ)))))
            (toBaseCwF.castTy (by
              refine (subTy_comp _ _ _).trans ?_
              refine (subTy_comp _ _ _).trans ?_
              refine Eq.trans ?_ (subTy_comp _ _ _).symm
              rw [extSub_wk, compSub_assoc])
              (var0 (ext Δ (nat Δ)) (subTy (wk Δ (nat Δ)) (subTy σ A))))) s))
        (toBaseCwF.castTy (subTy_nat σ) (subTm σ n)))

  /-- Dependent pair type `(x : A) × B`. -/
  sigma : ∀ {ℓ Γ} (A : Ty ℓ Γ), Ty ℓ (ext Γ A) → Ty ℓ Γ
  subTy_sigma : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ) (A : Ty ℓ Γ) (B : Ty ℓ (ext Γ A)),
    subTy σ (sigma A B) = sigma (subTy σ A) (subTy (toBaseCwF.liftSub σ A) B)
  /-- Dependent pair constructor `(a, b) : Σ (x : A), B`. -/
  pair : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (a : Tm Γ A),
    Tm Γ (subTy (toBaseCwF.sub0Sub a) B) → Tm Γ (sigma A B)
  /-- First projection `p.1 : A` of a dependent pair. -/
  fst : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)}, Tm Γ (sigma A B) → Tm Γ A
  /-- Second projection `p.2 : B[p.1/x]` of a dependent pair. -/
  snd : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (p : Tm Γ (sigma A B)),
    Tm Γ (subTy (toBaseCwF.sub0Sub (fst p)) B)
  fst_pair : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (a : Tm Γ A) (b),
    fst (pair (B := B) a b) = a
  snd_pair : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (a : Tm Γ A) (b),
    HEq (snd (pair (B := B) a b)) b
  pair_eta : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (p : Tm Γ (sigma A B)),
    pair (fst p) (snd p) = p
  subTm_fst : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (σ : Sub Δ Γ) (p : Tm Γ (sigma A B)),
    subTm σ (fst p) = fst (toBaseCwF.castTy (subTy_sigma σ A B) (subTm σ p))
  subTm_snd : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (σ : Sub Δ Γ) (p : Tm Γ (sigma A B)),
    HEq (subTm σ (snd p)) (snd (toBaseCwF.castTy (subTy_sigma σ A B) (subTm σ p)))
  subTm_pair : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (σ : Sub Δ Γ) (a : Tm Γ A) (b),
    HEq (subTm σ (pair (B := B) a b))
      (pair (B := subTy (toBaseCwF.liftSub σ A) B) (subTm σ a)
        (toBaseCwF.castTy (by
          rw [subTy_comp, subTy_comp]
          exact congrArg (fun ρ ↦ subTy ρ B) (toBaseCwF.compSub_sub0Sub_eq σ a))
          (subTm σ b)))

  /-- Dependent function type `(x : A) → B`. -/
  pi : ∀ {ℓ Γ} (A : Ty ℓ Γ), Ty ℓ (ext Γ A) → Ty ℓ Γ
  subTy_pi : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ) (A : Ty ℓ Γ) (B : Ty ℓ (ext Γ A)),
    subTy σ (pi A B) = pi (subTy σ A) (subTy (toBaseCwF.liftSub σ A) B)
  /-- Lambda abstraction `λ x. t : Π (x : A), B`. -/
  lam : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)}, Tm (ext Γ A) B → Tm Γ (pi A B)
  /-- Function application `f a : B[a/x]`. -/
  app : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)},
    Tm Γ (pi A B) → (a : Tm Γ A) → Tm Γ (subTy (toBaseCwF.sub0Sub a) B)
  app_lam : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (t : Tm (ext Γ A) B) (a : Tm Γ A),
    app (lam t) a = subTm (toBaseCwF.sub0Sub a) t
  lam_eta : ∀ {ℓ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (f : Tm Γ (pi A B)),
    lam (toBaseCwF.castTy (by
      rw [subTy_comp]
      have h : compSub (toBaseCwF.sub0Sub (var0 Γ A)) (toBaseCwF.liftSub (wk Γ A) A) =
          idSub (ext Γ A) := by
        refine (toBaseCwF.compSub_sub0Sub_liftSub (wk Γ A) (var0 Γ A)).trans ?_
        refine Eq.trans ?_ (extSub_eta (idSub (ext Γ A)))
        apply toBaseCwF.extSub_congr (id_compSub (wk Γ A)).symm
        have hcast : ∀ {X Y : Ty ℓ (ext Γ A)} (h : X = Y) (x : Tm _ X),
            HEq (h ▸ x : Tm _ Y) x := by rintro X _ rfl x; rfl
        exact (hcast _ _).trans (subTm_id (var0 Γ A)) |>.symm
      rw [h, subTy_id])
      (app (toBaseCwF.castTy (subTy_pi (wk Γ A) A B) (subTm (wk Γ A) f)) (var0 Γ A))) = f
  subTm_lam : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (σ : Sub Δ Γ) (t : Tm (ext Γ A) B),
    HEq (subTm σ (lam t)) (lam (subTm (toBaseCwF.liftSub σ A) t))
  subTm_app : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} {B : Ty ℓ (ext Γ A)} (σ : Sub Δ Γ)
    (f : Tm Γ (pi A B)) (a : Tm Γ A),
    HEq (subTm σ (app f a))
      (app (toBaseCwF.castTy (subTy_pi σ A B) (subTm σ f)) (subTm σ a))

  -- Interval `𝕀`, Face Lattice `𝔽`, Restrictions, and Systems (§2.1)

  /-- Interval terms `Γ ⊢ r : 𝕀` (free De Morgan algebra). -/
  ITm : Ctx → Type u_i
  /-- Action of context substitutions on interval terms. -/
  subI : ∀ {Δ Γ}, Sub Δ Γ → ITm Γ → ITm Δ
  subI_id : ∀ {Γ} (r : ITm Γ), subI (idSub Γ) r = r
  subI_comp : ∀ {Θ Δ Γ} (τ : Sub Θ Δ) (σ : Sub Δ Γ) (r : ITm Γ),
    subI τ (subI σ r) = subI (compSub τ σ) r
  /-- Left interval endpoint `0 : 𝕀`. -/
  i0 : ∀ Γ, ITm Γ
  /-- Right interval endpoint `1 : 𝕀`. -/
  i1 : ∀ Γ, ITm Γ
  /-- De Morgan interval reversal `1 - r` (`¬r`). -/
  iNeg : ∀ {Γ}, ITm Γ → ITm Γ
  /-- De Morgan interval meet `r ∧ s`. -/
  iInf : ∀ {Γ}, ITm Γ → ITm Γ → ITm Γ
  /-- De Morgan interval join `r ∨ s`. -/
  iSup : ∀ {Γ}, ITm Γ → ITm Γ → ITm Γ
  subI_i0 : ∀ {Δ Γ} (σ : Sub Δ Γ), subI σ (i0 Γ) = i0 Δ
  subI_i1 : ∀ {Δ Γ} (σ : Sub Δ Γ), subI σ (i1 Γ) = i1 Δ
  subI_iNeg : ∀ {Δ Γ} (σ : Sub Δ Γ) (r : ITm Γ), subI σ (iNeg r) = iNeg (subI σ r)
  subI_iInf : ∀ {Δ Γ} (σ : Sub Δ Γ) (r s : ITm Γ), subI σ (iInf r s) = iInf (subI σ r) (subI σ s)
  subI_iSup : ∀ {Δ Γ} (σ : Sub Δ Γ) (r s : ITm Γ), subI σ (iSup r s) = iSup (subI σ r) (subI σ s)
  iNeg_i0 : ∀ Γ, iNeg (i0 Γ) = i1 Γ
  iNeg_i1 : ∀ Γ, iNeg (i1 Γ) = i0 Γ
  iNeg_iNeg : ∀ {Γ} (r : ITm Γ), iNeg (iNeg r) = r
  iInf_i0 : ∀ {Γ} (r : ITm Γ), iInf (i0 Γ) r = i0 Γ
  iInf_i1 : ∀ {Γ} (r : ITm Γ), iInf (i1 Γ) r = r
  iInf_r_i0 : ∀ {Γ} (r : ITm Γ), iInf r (i0 Γ) = i0 Γ
  iInf_r_i1 : ∀ {Γ} (r : ITm Γ), iInf r (i1 Γ) = r
  iSup_i0 : ∀ {Γ} (r : ITm Γ), iSup (i0 Γ) r = r
  iSup_i1 : ∀ {Γ} (r : ITm Γ), iSup (i1 Γ) r = i1 Γ
  iNeg_iInf : ∀ {Γ} (r s : ITm Γ), iNeg (iInf r s) = iSup (iNeg r) (iNeg s)
  iNeg_iSup : ∀ {Γ} (r s : ITm Γ), iNeg (iSup r s) = iInf (iNeg r) (iNeg s)

  /-- Interval context extension `Γ, i : 𝕀`. -/
  extI : Ctx → Ctx
  /-- Weakening projection `(Γ, i : 𝕀) → Γ`. -/
  wkI : ∀ Γ, Sub (extI Γ) Γ
  /-- Fresh interval variable `i : 𝕀` in `Γ, i : 𝕀`. -/
  varI : ∀ Γ, ITm (extI Γ)
  /-- Substitution extension `⟨σ, r⟩ : Δ → (Γ, i : 𝕀)`. -/
  extISub : ∀ {Δ Γ}, Sub Δ Γ → ITm Δ → Sub Δ (extI Γ)
  extISub_wkI : ∀ {Δ Γ} (σ : Sub Δ Γ) (r : ITm Δ), compSub (extISub σ r) (wkI Γ) = σ
  subI_extISub_varI : ∀ {Δ Γ} (σ : Sub Δ Γ) (r : ITm Δ), subI (extISub σ r) (varI Γ) = r
  compSub_extISub : ∀ {Θ Δ Γ} (τ : Sub Θ Δ) (σ : Sub Δ Γ) (r : ITm Δ),
    compSub τ (extISub σ r) = extISub (compSub τ σ) (subI τ r)
  extISub_eta : ∀ {Δ Γ} (ρ : Sub Δ (extI Γ)),
    extISub (compSub ρ (wkI Γ)) (subI ρ (varI Γ)) = ρ

  /-- Face lattice terms `Γ ⊢ φ : 𝔽`. -/
  FTm : Ctx → Type u_f
  /-- Action of context substitutions on face lattice terms. -/
  subF : ∀ {Δ Γ}, Sub Δ Γ → FTm Γ → FTm Δ
  subF_id : ∀ {Γ} (φ : FTm Γ), subF (idSub Γ) φ = φ
  subF_comp : ∀ {Θ Δ Γ} (τ : Sub Θ Δ) (σ : Sub Δ Γ) (φ : FTm Γ),
    subF τ (subF σ φ) = subF (compSub τ σ) φ
  /-- Empty face `0_𝔽 : 𝔽`. -/
  f0 : ∀ Γ, FTm Γ
  /-- Total face `1_𝔽 : 𝔽`. -/
  f1 : ∀ Γ, FTm Γ
  /-- Face meet `φ ∧ ψ : 𝔽`. -/
  fInf : ∀ {Γ}, FTm Γ → FTm Γ → FTm Γ
  /-- Face join `φ ∨ ψ : 𝔽`. -/
  fSup : ∀ {Γ}, FTm Γ → FTm Γ → FTm Γ
  /-- Endpoint face `(r = 0) : 𝔽`. -/
  eq0 : ∀ {Γ}, ITm Γ → FTm Γ
  /-- Endpoint face `(r = 1) : 𝔽`. -/
  eq1 : ∀ {Γ}, ITm Γ → FTm Γ
  subF_f0 : ∀ {Δ Γ} (σ : Sub Δ Γ), subF σ (f0 Γ) = f0 Δ
  subF_f1 : ∀ {Δ Γ} (σ : Sub Δ Γ), subF σ (f1 Γ) = f1 Δ
  subF_fInf : ∀ {Δ Γ} (σ : Sub Δ Γ) (φ ψ : FTm Γ),
    subF σ (fInf φ ψ) = fInf (subF σ φ) (subF σ ψ)
  subF_fSup : ∀ {Δ Γ} (σ : Sub Δ Γ) (φ ψ : FTm Γ),
    subF σ (fSup φ ψ) = fSup (subF σ φ) (subF σ ψ)
  subF_eq0 : ∀ {Δ Γ} (σ : Sub Δ Γ) (r : ITm Γ), subF σ (eq0 r) = eq0 (subI σ r)
  subF_eq1 : ∀ {Δ Γ} (σ : Sub Δ Γ) (r : ITm Γ), subF σ (eq1 r) = eq1 (subI σ r)
  fSup_f0 : ∀ {Γ} (φ : FTm Γ), fSup (f0 Γ) φ = φ
  fSup_f1 : ∀ {Γ} (φ : FTm Γ), fSup (f1 Γ) φ = f1 Γ
  fSup_comm : ∀ {Γ} (φ ψ : FTm Γ), fSup φ ψ = fSup ψ φ
  fInf_f1 : ∀ {Γ} (φ : FTm Γ), fInf (f1 Γ) φ = φ
  fInf_f0 : ∀ {Γ} (φ : FTm Γ), fInf (f0 Γ) φ = f0 Γ
  eq0_i0 : ∀ Γ, eq0 (i0 Γ) = f1 Γ
  eq0_i1 : ∀ Γ, eq0 (i1 Γ) = f0 Γ
  eq1_i0 : ∀ Γ, eq1 (i0 Γ) = f0 Γ
  eq1_i1 : ∀ Γ, eq1 (i1 Γ) = f1 Γ
  fInf_eq0_eq1 : ∀ {Γ} (r : ITm Γ), fInf (eq0 r) (eq1 r) = f0 Γ
  /-- Reflection of face truth into interval endpoints (Section 2.1, lines 354–359;
  Section 3.1, lines 820–836): `(r = 0) = 1_𝔽` implies `r = 0`, and `(r = 1) = 1_𝔽` implies
  `r = 1`. -/
  eq0_eq_f1 : ∀ {Γ} (r : ITm Γ), eq0 r = f1 Γ → r = i0 Γ
  eq1_eq_f1 : ∀ {Γ} (r : ITm Γ), eq1 r = f1 Γ → r = i1 Γ

  /-- Face context restriction `Γ, φ`. -/
  extF : ∀ (Γ : Ctx), FTm Γ → Ctx
  /-- Face restriction projection `(Γ, φ) → Γ`. -/
  wkF : ∀ (Γ : Ctx) (φ : FTm Γ), Sub (extF Γ φ) Γ
  subF_wkF : ∀ (Γ : Ctx) (φ : FTm Γ), subF (wkF Γ φ) φ = f1 (extF Γ φ)
  /-- Universal lift of `σ : Δ → Γ` into `Γ, φ` when `φ[σ] = 1_𝔽`. -/
  liftToF : ∀ {Δ Γ} {φ : FTm Γ} (σ : Sub Δ Γ), subF σ φ = f1 Δ → Sub Δ (extF Γ φ)
  liftToF_wkF : ∀ {Δ Γ} {φ : FTm Γ} (σ : Sub Δ Γ) (h : subF σ φ = f1 Δ),
    compSub (liftToF σ h) (wkF Γ φ) = σ
  liftToF_uniq : ∀ {Δ Γ} {φ : FTm Γ} (ρ₁ ρ₂ : Sub Δ (extF Γ φ)),
    compSub ρ₁ (wkF Γ φ) = compSub ρ₂ (wkF Γ φ) → ρ₁ = ρ₂

  /-- Empty system `[]` in the restricted context `Γ, 0_𝔽` (lines 383–408). -/
  emptySys : ∀ {ℓ Γ} (A : Ty ℓ (extF Γ (f0 Γ))), Tm (extF Γ (f0 Γ)) A
  emptySys_uniq : ∀ {ℓ Γ} {A : Ty ℓ (extF Γ (f0 Γ))} (t u : Tm (extF Γ (f0 Γ)) A), t = u

  /-- Binary system `[φ ↦ u₁, ψ ↦ u₂]` over `Γ, φ ∨ ψ` (lines 389–409). -/
  sysTwo : ∀ {ℓ Γ} (φ ψ : FTm Γ) (A : Ty ℓ Γ)
    (u₁ : Tm (extF Γ φ) (subTy (wkF Γ φ) A))
    (u₂ : Tm (extF Γ ψ) (subTy (wkF Γ ψ) A)),
    (∀ {Δ} (σ : Sub Δ Γ) (h₁ : subF σ φ = f1 Δ) (h₂ : subF σ ψ = f1 Δ),
      HEq (subTm (liftToF σ h₁) u₁) (subTm (liftToF σ h₂) u₂)) →
    Tm (extF Γ (fSup φ ψ)) (subTy (wkF Γ (fSup φ ψ)) A)
  sysTwo_left : ∀ {ℓ Γ} (φ ψ : FTm Γ) (A : Ty ℓ Γ) (u₁ u₂ hagree)
    {Δ} (σ : Sub Δ Γ) (h₁ : subF σ φ = f1 Δ) (hsup : subF σ (fSup φ ψ) = f1 Δ),
    HEq (subTm (liftToF σ hsup) (sysTwo φ ψ A u₁ u₂ hagree)) (subTm (liftToF σ h₁) u₁)
  sysTwo_right : ∀ {ℓ Γ} (φ ψ : FTm Γ) (A : Ty ℓ Γ) (u₁ u₂ hagree)
    {Δ} (σ : Sub Δ Γ) (h₂ : subF σ ψ = f1 Δ) (hsup : subF σ (fSup φ ψ) = f1 Δ),
    HEq (subTm (liftToF σ hsup) (sysTwo φ ψ A u₁ u₂ hagree)) (subTm (liftToF σ h₂) u₂)
  sysTwo_ext : ∀ {ℓ Γ} (φ ψ : FTm Γ) (A : Ty ℓ Γ)
    (t₁ t₂ : Tm (extF Γ (fSup φ ψ)) (subTy (wkF Γ (fSup φ ψ)) A)),
    (∀ {Δ} (σ : Sub Δ Γ), subF σ φ = f1 Δ → ∀ (hsup : subF σ (fSup φ ψ) = f1 Δ),
      subTm (liftToF σ hsup) t₁ = subTm (liftToF σ hsup) t₂) →
    (∀ {Δ} (σ : Sub Δ Γ), subF σ ψ = f1 Δ → ∀ (hsup : subF σ (fSup φ ψ) = f1 Δ),
      subTm (liftToF σ hsup) t₁ = subTm (liftToF σ hsup) t₂) →
    t₁ = t₂

  -- Path Types (Figure 1, lines 302–331)

  /-- Path type `Path A t u`. -/
  path : ∀ {ℓ Γ} (A : Ty ℓ Γ), Tm Γ A → Tm Γ A → Ty ℓ Γ
  subTy_path : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ) (A : Ty ℓ Γ) (t u : Tm Γ A),
    subTy σ (path A t u) = path (subTy σ A) (subTm σ t) (subTm σ u)
  /-- Path abstraction `⟨i⟩ t : Path A t[0/i] t[1/i]`. -/
  plam : ∀ {ℓ Γ} (A : Ty ℓ Γ) (t : Tm (extI Γ) (subTy (wkI Γ) A)),
    Tm Γ (path A
      (toBaseCwF.castTy (by rw [subTy_comp, extISub_wkI, subTy_id])
        (subTm (extISub (idSub Γ) (i0 Γ)) t))
      (toBaseCwF.castTy (by rw [subTy_comp, extISub_wkI, subTy_id])
        (subTm (extISub (idSub Γ) (i1 Γ)) t)))
  /-- Path application `p r : A`. -/
  papp : ∀ {ℓ Γ} {A : Ty ℓ Γ} {t u : Tm Γ A}, Tm Γ (path A t u) → ITm Γ → Tm Γ A
  papp_plam : ∀ {ℓ Γ} (A : Ty ℓ Γ) (t : Tm (extI Γ) (subTy (wkI Γ) A)) (r : ITm Γ),
    HEq (papp (plam A t) r) (subTm (extISub (idSub Γ) r) t)
  plam_eta : ∀ {ℓ Γ} {A : Ty ℓ Γ} {t u : Tm Γ A} (p : Tm Γ (path A t u)),
    HEq (plam A (papp (toBaseCwF.castTy (subTy_path (wkI Γ) A t u) (subTm (wkI Γ) p)) (varI Γ))) p
  papp_i0 : ∀ {ℓ Γ} {A : Ty ℓ Γ} {t u : Tm Γ A} (p : Tm Γ (path A t u)), papp p (i0 Γ) = t
  papp_i1 : ∀ {ℓ Γ} {A : Ty ℓ Γ} {t u : Tm Γ A} (p : Tm Γ (path A t u)), papp p (i1 Γ) = u
  subTm_plam : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ) (A : Ty ℓ Γ) (t : Tm (extI Γ) (subTy (wkI Γ) A)),
    HEq (subTm σ (plam A t))
      (plam (subTy σ A)
        (toBaseCwF.castTy (by rw [subTy_comp, extISub_wkI, ← subTy_comp])
          (subTm (extISub (compSub (wkI Δ) σ) (varI Δ)) t)))
  subTm_papp : ∀ {ℓ Δ Γ} {A : Ty ℓ Γ} {t u : Tm Γ A} (σ : Sub Δ Γ)
    (p : Tm Γ (path A t u)) (r : ITm Γ),
    subTm σ (papp p r) = papp (toBaseCwF.castTy (subTy_path σ A t u) (subTm σ p)) (subI σ r)

  -- Kan Composition (`comp`, lines 363–373)

  /-- Kan composition `comp^i A [φ ↦ u] a₀ : A[1/i]` agreeing with `u[1/i]` on `φ`. -/
  comp : ∀ {ℓ Γ} (φ : FTm Γ) (A : Ty ℓ (extI Γ))
    (u : Tm (extI (extF Γ φ)) (subTy (extISub (compSub (wkI (extF Γ φ)) (wkF Γ φ)) (varI _)) A))
    (a₀ : Tm Γ (subTy (extISub (idSub Γ) (i0 Γ)) A)),
    HEq (subTm (wkF Γ φ) a₀) (subTm (extISub (idSub (extF Γ φ)) (i0 _)) u) →
    Tm Γ (subTy (extISub (idSub Γ) (i1 Γ)) A)
  comp_face : ∀ {ℓ Γ} (φ : FTm Γ) (A : Ty ℓ (extI Γ)) (u a₀ ha₀),
    HEq (subTm (wkF Γ φ) (comp φ A u a₀ ha₀)) (subTm (extISub (idSub (extF Γ φ)) (i1 _)) u)
  comp_sub : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ) (φ : FTm Γ) (A : Ty ℓ (extI Γ)) (u a₀ ha₀)
    (u' : Tm (extI (extF Δ (subF σ φ)))
      (subTy (extISub (compSub (wkI (extF Δ (subF σ φ))) (wkF Δ (subF σ φ))) (varI _))
        (subTy (extISub (compSub (wkI Δ) σ) (varI Δ)) A))),
    HEq u' (subTm (extISub (compSub (wkI (extF Δ (subF σ φ)))
      (liftToF (compSub (wkF Δ (subF σ φ)) σ) (by rw [← subF_comp, subF_wkF]))) (varI _)) u) →
    ∀ (a₀' : Tm Δ (subTy (extISub (idSub Δ) (i0 Δ))
      (subTy (extISub (compSub (wkI Δ) σ) (varI Δ)) A))),
    HEq a₀' (subTm σ a₀) →
    ∀ (hcompat : HEq (subTm (wkF Δ (subF σ φ)) a₀')
      (subTm (extISub (idSub (extF Δ (subF σ φ))) (i0 _)) u')),
    HEq (subTm σ (comp φ A u a₀ ha₀))
      (comp (subF σ φ) (subTy (extISub (compSub (wkI Δ) σ) (varI Δ)) A) u' a₀' hcompat)

  -- Russell-Style Universe `U` (§2.1 line 266, §2.2 Figure 3)

  /-- Universe of small types `U : Ty true Γ`. -/
  univ : ∀ Γ, Ty true Γ
  subTy_univ : ∀ {Δ Γ} (σ : Sub Δ Γ), subTy σ (univ Γ) = univ Δ
  /-- Decoding `El : Tm Γ U → Ty false Γ`. -/
  el : ∀ {Γ}, Tm Γ (univ Γ) → Ty false Γ
  /-- Encoding `Code : Ty false Γ → Tm Γ U`. -/
  code : ∀ {Γ}, Ty false Γ → Tm Γ (univ Γ)
  el_code : ∀ {Γ} (A : Ty false Γ), el (code A) = A
  code_el : ∀ {Γ} (a : Tm Γ (univ Γ)), code (el a) = a
  el_subTm : ∀ {Δ Γ} (σ : Sub Δ Γ) (a : Tm Γ (univ Γ)),
    el (toBaseCwF.castTy (subTy_univ σ) (subTm σ a)) = subTy σ (el a)

  -- Delayed Substitutions & Later Types (Figures 2–5, lines 443–542)

  /-- Delayed substitutions `ξ : Γ ⇝ Δ` over a context projection `π : Δ → Γ` (Figure 2). -/
  DelSub : ∀ (Γ Δ : Ctx), Sub Δ Γ → Type u_d
  /-- Empty delayed substitution `· : Γ ⇝ Γ` over `id Γ`. -/
  emptyDel : ∀ Γ, DelSub Γ Γ (idSub Γ)
  /-- Later type former `Γ ⊢ ▷[ξ] A` (Figure 3). -/
  later : ∀ {ℓ Γ Δ} {π : Sub Δ Γ}, DelSub Γ Δ π → Ty ℓ Δ → Ty ℓ Γ
  /-- Extending a delayed substitution `ξ[x ← t] : Γ ⇝ (Δ, x : B)` (Figure 2). -/
  extDel : ∀ {ℓ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π) (B : Ty ℓ Δ),
    Tm Γ (later ξ B) → DelSub Γ (ext Δ B) (compSub (wk Δ B) π)
  /-- Later term introduction `next[ξ]. t : ▷[ξ] A` (Figure 3). -/
  next : ∀ {ℓ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π) {A : Ty ℓ Δ},
    Tm Δ A → Tm Γ (later ξ A)

  /-- Pullback of a delayed substitution `ξ : Γ ⇝ Δ` along `σ : Θ → Γ`. -/
  subDelCtx : ∀ {Θ Γ Δ} {π : Sub Δ Γ}, Sub Θ Γ → DelSub Γ Δ π → Ctx
  /-- Context projection from the pulled-back delayed context `subDelCtx σ ξ` to `Θ`. -/
  subDelProj : ∀ {Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π),
    Sub (subDelCtx σ ξ) Θ
  /-- Pulled-back delayed substitution `ξ[σ] : Θ ⇝ subDelCtx σ ξ`. -/
  subDel : ∀ {Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π),
    DelSub Θ (subDelCtx σ ξ) (subDelProj σ ξ)
  /-- Lifted context substitution `subDelCtx σ ξ → Δ` covering `σ`. -/
  liftDel : ∀ {Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π),
    Sub (subDelCtx σ ξ) Δ
  liftDel_comm : ∀ {Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π),
    compSub (liftDel σ ξ) π = compSub (subDelProj σ ξ) σ
  subTy_later : ∀ {ℓ Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π) (A : Ty ℓ Δ),
    subTy σ (later ξ A) = later (subDel σ ξ) (subTy (liftDel σ ξ) A)
  subTm_next : ∀ {ℓ Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π) {A : Ty ℓ Δ}
    (t : Tm Δ A),
    HEq (subTm σ (next ξ t)) (next (subDel σ ξ) (subTm (liftDel σ ξ) t))
  subDel_empty_ctx : ∀ {Θ Γ} (σ : Sub Θ Γ), subDelCtx σ (emptyDel Γ) = Θ
  subDel_empty_proj : ∀ {Θ Γ} (σ : Sub Θ Γ), HEq (subDelProj σ (emptyDel Γ)) (idSub Θ)
  subDel_empty : ∀ {Θ Γ} (σ : Sub Θ Γ), HEq (subDel σ (emptyDel Γ)) (emptyDel Θ)
  liftDel_empty : ∀ {Θ Γ} (σ : Sub Θ Γ), HEq (liftDel σ (emptyDel Γ)) σ
  subDel_ext_ctx : ∀ {ℓ Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π)
    (B : Ty ℓ Δ) (t : Tm Γ (later ξ B)),
    subDelCtx σ (extDel ξ B t) = ext (subDelCtx σ ξ) (subTy (liftDel σ ξ) B)
  subDel_ext_proj : ∀ {ℓ Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π)
    (B : Ty ℓ Δ) (t : Tm Γ (later ξ B)),
    HEq (subDelProj σ (extDel ξ B t))
      (compSub (wk (subDelCtx σ ξ) (subTy (liftDel σ ξ) B)) (subDelProj σ ξ))
  subDel_ext : ∀ {ℓ Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π)
    (B : Ty ℓ Δ) (t : Tm Γ (later ξ B)),
    HEq (subDel σ (extDel ξ B t))
      (extDel (subDel σ ξ) (subTy (liftDel σ ξ) B)
        (toBaseCwF.castTy (subTy_later σ ξ B) (subTm σ t)))
  liftDel_ext : ∀ {ℓ Θ Γ Δ} {π : Sub Δ Γ} (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π)
    (B : Ty ℓ Δ) (t : Tm Γ (later ξ B)),
    HEq (liftDel σ (extDel ξ B t)) (toBaseCwF.liftSub (liftDel σ ξ) B)
  subDelCtx_id : ∀ {Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π), subDelCtx (idSub Γ) ξ = Δ
  subDelProj_id : ∀ {Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π), HEq (subDelProj (idSub Γ) ξ) π
  subDel_id : ∀ {Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π), HEq (subDel (idSub Γ) ξ) ξ
  liftDel_id : ∀ {Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π), HEq (liftDel (idSub Γ) ξ) (idSub Δ)
  subDelCtx_comp : ∀ {Ξ Θ Γ Δ} {π : Sub Δ Γ} (τ : Sub Ξ Θ) (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π),
    subDelCtx τ (subDel σ ξ) = subDelCtx (compSub τ σ) ξ
  subDelProj_comp : ∀ {Ξ Θ Γ Δ} {π : Sub Δ Γ} (τ : Sub Ξ Θ) (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π),
    HEq (subDelProj τ (subDel σ ξ)) (subDelProj (compSub τ σ) ξ)
  subDel_comp : ∀ {Ξ Θ Γ Δ} {π : Sub Δ Γ} (τ : Sub Ξ Θ) (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π),
    HEq (subDel τ (subDel σ ξ)) (subDel (compSub τ σ) ξ)
  liftDel_comp : ∀ {Ξ Θ Γ Δ} {π : Sub Δ Γ} (τ : Sub Ξ Θ) (σ : Sub Θ Γ) (ξ : DelSub Γ Δ π),
    HEq (compSub (liftDel τ (subDel σ ξ)) (liftDel σ ξ)) (liftDel (compSub τ σ) ξ)

  /-- Figure 4, rule 1 (weakening): `▷[ξ, x ← t] (A[p]) = ▷[ξ] A`. -/
  later_weaken : ∀ {ℓ₁ ℓ₂ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π)
    (B : Ty ℓ₁ Δ) (t : Tm Γ (later ξ B)) (A : Ty ℓ₂ Δ),
    later (extDel ξ B t) (toBaseCwF.wkTy B A) = later ξ A
  /-- Figure 4, rule 2 (exchange): `▷[ξ, x ← t, y ← u] A = ▷[ξ, y ← u, x ← t] (A[swap])`. -/
  later_exchange : ∀ {ℓ₁ ℓ₂ ℓ₃ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π)
    (B : Ty ℓ₁ Δ) (C : Ty ℓ₂ Δ) (t : Tm Γ (later ξ B)) (u : Tm Γ (later ξ C))
    (A : Ty ℓ₃ (ext (ext Δ B) (toBaseCwF.wkTy B C))),
    later (extDel (extDel ξ B t) (toBaseCwF.wkTy B C)
        (toBaseCwF.castTy (later_weaken ξ B t C).symm u)) A =
      later (extDel (extDel ξ C u) (toBaseCwF.wkTy C B)
        (toBaseCwF.castTy (later_weaken ξ C u B).symm t))
        (subTy (toBaseCwF.swapSub B C) A)
  /-- Figure 4, rule 3 (`β`): `▷[ξ, x ← next[ξ]. t] A = ▷[ξ] (A[t/x])`. -/
  later_beta : ∀ {ℓ₁ ℓ₂ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π)
    (B : Ty ℓ₁ Δ) (t : Tm Δ B) (A : Ty ℓ₂ (ext Δ B)),
    later (extDel ξ B (next ξ t)) A = later ξ (subTy (toBaseCwF.sub0Sub t) A)

  /-- Figure 5, rule 1 (weakening): `next[ξ, x ← t]. u[p] = next[ξ]. u`. -/
  next_weaken : ∀ {ℓ₁ ℓ₂ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π)
    (B : Ty ℓ₁ Δ) (t : Tm Γ (later ξ B)) {A : Ty ℓ₂ Δ} (u : Tm Δ A),
    HEq (next (extDel ξ B t) (toBaseCwF.wkTm B u)) (next ξ u)
  /-- Figure 5, rule 2 (exchange): `next[ξ, x ← t, y ← u]. v = next[ξ, y ← u, x ← t]. v[swap]`. -/
  next_exchange : ∀ {ℓ₁ ℓ₂ ℓ₃ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π)
    (B : Ty ℓ₁ Δ) (C : Ty ℓ₂ Δ) (t : Tm Γ (later ξ B)) (u : Tm Γ (later ξ C))
    {A : Ty ℓ₃ (ext (ext Δ B) (toBaseCwF.wkTy B C))}
    (v : Tm (ext (ext Δ B) (toBaseCwF.wkTy B C)) A),
    HEq (next (extDel (extDel ξ B t) (toBaseCwF.wkTy B C)
          (toBaseCwF.castTy (later_weaken ξ B t C).symm u)) v)
      (next (extDel (extDel ξ C u) (toBaseCwF.wkTy C B)
          (toBaseCwF.castTy (later_weaken ξ C u B).symm t))
        (subTm (toBaseCwF.swapSub B C) v))
  /-- Figure 5, rule 3 (`β`): `next[ξ, x ← next[ξ]. t]. u = next[ξ]. u[t/x]`. -/
  next_beta : ∀ {ℓ₁ ℓ₂ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π)
    (B : Ty ℓ₁ Δ) (t : Tm Δ B) {A : Ty ℓ₂ (ext Δ B)} (u : Tm (ext Δ B) A),
    HEq (next (extDel ξ B (next ξ t)) u) (next ξ (subTm (toBaseCwF.sub0Sub t) u))
  /-- Figure 5, rule 4 (`η`): `next[ξ, x ← t]. x = t`. -/
  next_eta : ∀ {ℓ Γ Δ} {π : Sub Δ Γ} (ξ : DelSub Γ Δ π) (A : Ty ℓ Δ) (t : Tm Γ (later ξ A)),
    HEq (next (extDel ξ A t) (var0 Δ A)) t

  -- Delayed Fixed Points (Figure 6, lines 582–599)

  /-- Delayed fixed point `dfix^r x. t : ▷ A` (Figure 6). -/
  dfix : ∀ {ℓ Γ}, ITm Γ → (A : Ty ℓ Γ) →
    Tm (ext Γ (later (emptyDel Γ) A)) (toBaseCwF.wkTy (later (emptyDel Γ) A) A) →
    Tm Γ (later (emptyDel Γ) A)
  /-- Strict substitution stability of `dfix^r x. t`. -/
  subTm_dfix : ∀ {ℓ Δ Γ} (σ : Sub Δ Γ) (r : ITm Γ) (A : Ty ℓ Γ)
    (t : Tm (ext Γ (later (emptyDel Γ) A)) (toBaseCwF.wkTy (later (emptyDel Γ) A) A))
    (t' : Tm (ext Δ (later (emptyDel Δ) (subTy σ A)))
      (toBaseCwF.wkTy (later (emptyDel Δ) (subTy σ A)) (subTy σ A))),
    HEq t' (subTm (toBaseCwF.liftSub σ (later (emptyDel Γ) A)) t) →
    HEq (subTm σ (dfix r A t)) (dfix (subI σ r) (subTy σ A) t')
  /-- Figure 6 equality rule (and ONLY this unfolding rule):
  `dfix^1 x. t = next (t[dfix^0 x. t / x])`. -/
  dfix_one : ∀ {ℓ Γ} (A : Ty ℓ Γ)
    (t : Tm (ext Γ (later (emptyDel Γ) A)) (toBaseCwF.wkTy (later (emptyDel Γ) A) A)),
    dfix (i1 Γ) A t =
      next (emptyDel Γ)
        (toBaseCwF.castTy (by
          dsimp only [BaseCwF.wkTy, BaseCwF.sub0Sub]
          rw [subTy_comp, extSub_wk, subTy_id])
          (subTm (toBaseCwF.sub0Sub (dfix (i0 Γ) A t)) t))

namespace GcttCwF

variable (M : GcttCwF.{u_c, u_s, u_t, u_m, u_i, u_f, u_d})

/-! ### Basic Derived Combinators -/

/-- Shorthand for empty-delayed-substitution later type `▷ A`. -/
abbrev later0 {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ Γ) : M.Ty ℓ Γ :=
  M.later (M.emptyDel Γ) A

/-- Shorthand for `next t : ▷ A` (empty delayed substitution, `pure` of Section 2.2 line 437). -/
abbrev pure {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} (t : M.Tm Γ A) : M.Tm Γ (M.later0 A) :=
  M.next (M.emptyDel Γ) t

/-- Non-dependent function type `A → B`. -/
abbrev arr {ℓ : Bool} {Γ : M.Ctx} (A B : M.Ty ℓ Γ) : M.Ty ℓ Γ :=
  M.pi A (M.wkTy A B)

/-- Non-dependent product type `A × B`. -/
abbrev prod {ℓ : Bool} {Γ : M.Ctx} (A B : M.Ty ℓ Γ) : M.Ty ℓ Γ :=
  M.sigma A (M.wkTy A B)

/-- Interval endpoint substitution `⟨id, 0⟩ : Γ → (Γ, i : 𝕀)`. -/
abbrev subI0 (Γ : M.Ctx) : M.Sub Γ (M.extI Γ) :=
  M.extISub (M.idSub Γ) (M.i0 Γ)

/-- Interval endpoint substitution `⟨id, 1⟩ : Γ → (Γ, i : 𝕀)`. -/
abbrev subI1 (Γ : M.Ctx) : M.Sub Γ (M.extI Γ) :=
  M.extISub (M.idSub Γ) (M.i1 Γ)

/-- General interval substitution `⟨id, r⟩ : Γ → (Γ, i : 𝕀)`. -/
abbrev subIr {Γ : M.Ctx} (r : M.ITm Γ) : M.Sub Γ (M.extI Γ) :=
  M.extISub (M.idSub Γ) r

/-- Lift a substitution `σ : Δ → Γ` under an interval binder `i : 𝕀`. -/
abbrev liftI {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) : M.Sub (M.extI Δ) (M.extI Γ) :=
  M.extISub (M.compSub (M.wkI Δ) σ) (M.varI Δ)

theorem subIr_wkI {Γ : M.Ctx} (r : M.ITm Γ) :
    M.compSub (M.subIr r) (M.wkI Γ) = M.idSub Γ :=
  M.extISub_wkI (M.idSub Γ) r

theorem subI0_wkI (Γ : M.Ctx) : M.compSub (M.subI0 Γ) (M.wkI Γ) = M.idSub Γ :=
  M.extISub_wkI (M.idSub Γ) (M.i0 Γ)

theorem subI1_wkI (Γ : M.Ctx) : M.compSub (M.subI1 Γ) (M.wkI Γ) = M.idSub Γ :=
  M.extISub_wkI (M.idSub Γ) (M.i1 Γ)

theorem subI_subIr_varI {Γ : M.Ctx} (r : M.ITm Γ) :
    M.subI (M.subIr r) (M.varI Γ) = r :=
  M.subI_extISub_varI (M.idSub Γ) r

theorem subI_subI0_varI (Γ : M.Ctx) : M.subI (M.subI0 Γ) (M.varI Γ) = M.i0 Γ :=
  M.subI_extISub_varI (M.idSub Γ) (M.i0 Γ)

theorem subI_subI1_varI (Γ : M.Ctx) : M.subI (M.subI1 Γ) (M.varI Γ) = M.i1 Γ :=
  M.subI_extISub_varI (M.idSub Γ) (M.i1 Γ)

theorem compSub_subIr_liftI {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (r : M.ITm Δ) :
    M.compSub (M.subIr r) (M.liftI σ) = M.extISub σ r := by
  dsimp only [subIr, liftI]
  rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.id_compSub, M.subI_extISub_varI]

theorem compSub_liftI_eq {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (r : M.ITm Γ) :
    M.compSub σ (M.subIr r) = M.compSub (M.subIr (M.subI σ r)) (M.liftI σ) := by
  rw [M.compSub_subIr_liftI]
  dsimp only [subIr]
  rw [M.compSub_extISub, M.compSub_id]

theorem subTy_later0 {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty ℓ Γ) :
    M.subTy σ (M.later0 A) = M.later0 (M.subTy σ A) := by
  rw [M.subTy_later]
  have haux : ∀ (Δ₁ Δ₂ : M.Ctx) (hΔ : Δ₁ = Δ₂)
      (π₁ : M.Sub Δ₁ Δ) (π₂ : M.Sub Δ₂ Δ) (hπ : HEq π₁ π₂)
      (ξ₁ : M.DelSub Δ Δ₁ π₁) (ξ₂ : M.DelSub Δ Δ₂ π₂) (hξ : HEq ξ₁ ξ₂)
      (ρ₁ : M.Sub Δ₁ Γ) (ρ₂ : M.Sub Δ₂ Γ) (hρ : HEq ρ₁ ρ₂),
      M.later ξ₁ (M.subTy ρ₁ A) = M.later ξ₂ (M.subTy ρ₂ A) := by
    rintro Δ₁ _ rfl π₁ _ rfl ξ₁ _ rfl ρ₁ _ rfl; rfl
  exact haux _ _ (M.subDel_empty_ctx σ) _ _ (M.subDel_empty_proj σ)
    _ _ (M.subDel_empty σ) _ _ (M.liftDel_empty σ)

theorem subTm_pure {ℓ : Bool} {Δ Γ : M.Ctx} {A : M.Ty ℓ Γ} (σ : M.Sub Δ Γ) (t : M.Tm Γ A) :
    HEq (M.subTm σ (M.pure t)) (M.pure (M.subTm σ t)) := by
  refine (M.subTm_next σ (M.emptyDel Γ) t).trans ?_
  have haux : ∀ (Δ₁ Δ₂ : M.Ctx) (hΔ : Δ₁ = Δ₂)
      (π₁ : M.Sub Δ₁ Δ) (π₂ : M.Sub Δ₂ Δ) (hπ : HEq π₁ π₂)
      (ξ₁ : M.DelSub Δ Δ₁ π₁) (ξ₂ : M.DelSub Δ Δ₂ π₂) (hξ : HEq ξ₁ ξ₂)
      (ρ₁ : M.Sub Δ₁ Γ) (ρ₂ : M.Sub Δ₂ Γ) (hρ : HEq ρ₁ ρ₂),
      HEq (M.next ξ₁ (M.subTm ρ₁ t)) (M.next ξ₂ (M.subTm ρ₂ t)) := by
    rintro Δ₁ _ rfl π₁ _ rfl ξ₁ _ rfl ρ₁ _ rfl; rfl
  exact haux _ _ (M.subDel_empty_ctx σ) _ _ (M.subDel_empty_proj σ)
    _ _ (M.subDel_empty σ) _ _ (M.liftDel_empty σ)

theorem subTy_arr {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A B : M.Ty ℓ Γ) :
    M.subTy σ (M.arr A B) = M.arr (M.subTy σ A) (M.subTy σ B) := by
  rw [M.subTy_pi, M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]

theorem subTy_prod {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A B : M.Ty ℓ Γ) :
    M.subTy σ (M.prod A B) = M.prod (M.subTy σ A) (M.subTy σ B) := by
  rw [M.subTy_sigma, M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]

/-- Non-dependent application for `arr A B`. -/
def appArr {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (f : M.Tm Γ (M.arr A B)) (a : M.Tm Γ A) : M.Tm Γ B :=
  M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]) (M.app f a)

theorem appArr_lam {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (t : M.Tm (M.ext Γ A) (M.wkTy A B)) (a : M.Tm Γ A) :
    HEq (M.appArr (M.lam t) a) (M.subTm (M.sub0Sub a) t) :=
  (M.castTy_heq _ _).trans (heq_of_eq (M.app_lam t a))

theorem subTm_appArr {ℓ : Bool} {Δ Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (σ : M.Sub Δ Γ) (f : M.Tm Γ (M.arr A B)) (a : M.Tm Γ A) :
    M.subTm σ (M.appArr f a) =
      M.appArr (M.castTy (M.subTy_arr σ A B) (M.subTm σ f)) (M.subTm σ a) := by
  apply eq_of_heq
  refine (M.subTm_castTy σ _ _).trans ((M.subTm_app σ f a).trans ?_)
  have haux : ∀ (B₁ B₂ : M.Ty ℓ (M.ext Δ (M.subTy σ A))) (hB : B₁ = B₂)
      (f₁ : M.Tm Δ (M.pi (M.subTy σ A) B₁)) (f₂ : M.Tm Δ (M.pi (M.subTy σ A) B₂))
      (hf : HEq f₁ f₂), HEq (M.app f₁ (M.subTm σ a)) (M.app f₂ (M.subTm σ a)) := by
    rintro B₁ _ rfl f₁ _ rfl; rfl
  refine (haux _ _ (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]) _ _ ?_).trans
    (M.castTy_heq _ _).symm
  exact (M.castTy_heq _ _).trans (M.castTy_heq _ _).symm

/-- Weakening-and-apply shorthand `f[p] v₀ : B[p]` in context `Γ, x : A` for `f : A → B`. -/
abbrev wkArrApp {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ} (f : M.Tm Γ (M.arr A B)) :
    M.Tm (M.ext Γ A) (M.wkTy A B) :=
  M.appArr (M.castTy (M.subTy_arr (M.wk Γ A) A B) (M.wkTm A f)) (M.var0 Γ A)

theorem lam_eta_arr {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ} (f : M.Tm Γ (M.arr A B)) :
    M.lam (M.wkArrApp f) = f := by
  have he := M.lam_eta f
  refine Eq.trans ?_ he
  congr 1; apply eq_of_heq
  dsimp only [wkArrApp, appArr]
  refine (M.castTy_heq _ _).trans ?_
  have haux : ∀ {P₁ P₂ : M.Ty ℓ (M.ext (M.ext Γ A) (M.wkTy A A))} (hP : P₁ = P₂)
      (g₁ : M.Tm (M.ext Γ A) (M.pi (M.wkTy A A) P₁))
      (g₂ : M.Tm (M.ext Γ A) (M.pi (M.wkTy A A) P₂)) (hg : HEq g₁ g₂),
      HEq (M.app g₁ (M.var0 Γ A)) (M.app g₂ (M.var0 Γ A)) := by
    rintro P₁ _ rfl g₁ _ rfl; rfl
  exact (haux (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]) _ _
    ((M.castTy_heq _ _).trans (M.castTy_heq _ _).symm)).trans (M.castTy_heq _ _).symm

theorem wkArrApp_lam {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (body : M.Tm (M.ext Γ A) (M.wkTy A B)) : M.wkArrApp (M.lam body) = body := by
  apply eq_of_heq
  dsimp only [wkArrApp, appArr]
  refine (M.castTy_heq _ _).trans ?_
  have hsub : HEq (M.castTy (M.subTy_arr (M.wk Γ A) A B) (M.wkTm A (M.lam body)))
      (M.lam (M.subTm (M.liftSub (M.wk Γ A) A) body)) :=
    (M.castTy_heq _ _).trans (M.subTm_lam (M.wk Γ A) body)
  have happ : ∀ {Q₁ Q₂ : M.Ty ℓ (M.ext (M.ext Γ A) (M.wkTy A A))} (hQ : Q₁ = Q₂)
      (g₁ : M.Tm (M.ext Γ A) (M.pi (M.wkTy A A) Q₁))
      (g₂ : M.Tm (M.ext Γ A) (M.pi (M.wkTy A A) Q₂))
      (hg : HEq g₁ g₂), HEq (M.app g₁ (M.var0 Γ A)) (M.app g₂ (M.var0 Γ A)) := by
    rintro Q₁ _ rfl g₁ _ rfl; rfl
  have hQ : M.subTy (M.liftSub (M.wk Γ A) A) (M.wkTy A B) = M.wkTy (M.wkTy A A) (M.wkTy A B) := by
    rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
  refine (happ hQ.symm _ _ hsub).trans ?_
  rw [M.app_lam]
  refine (M.subTm_comp _ _ _).trans ?_
  have hcomp : M.compSub (M.sub0Sub (M.var0 Γ A)) (M.liftSub (M.wk Γ A) A) =
      M.idSub (M.ext Γ A) := by
    rw [M.compSub_sub0Sub_liftSub]
    refine Eq.trans ?_ (M.extSub_eta (M.idSub (M.ext Γ A)))
    apply M.extSub_congr (M.id_compSub _).symm
    exact (M.subTm_id _).symm.trans (M.castTy_heq _ _).symm
  rw [hcomp]; exact M.subTm_id _

/-- Non-dependent pairing for `prod A B`. -/
def pairProd {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (a : M.Tm Γ A) (b : M.Tm Γ B) : M.Tm Γ (M.prod A B) :=
  M.pair a (M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]) b)

/-- Non-dependent second projection for `prod A B`. -/
def sndProd {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (p : M.Tm Γ (M.prod A B)) : M.Tm Γ B :=
  M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]) (M.snd p)

theorem fst_pairProd {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (a : M.Tm Γ A) (b : M.Tm Γ B) : M.fst (M.pairProd a b) = a :=
  M.fst_pair a _

theorem sndProd_pairProd {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (a : M.Tm Γ A) (b : M.Tm Γ B) : M.sndProd (M.pairProd a b) = b :=
  eq_of_heq <| (M.castTy_heq _ _).trans <| (M.snd_pair a _).trans (M.castTy_heq _ b)

theorem subTm_pairProd {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    {A B : M.Ty ℓ Γ} (a : M.Tm Γ A) (b : M.Tm Γ B) :
    HEq (M.subTm σ (M.pairProd a b)) (M.pairProd (M.subTm σ a) (M.subTm σ b)) := by
  dsimp only [pairProd]
  refine (M.subTm_pair σ a _).trans ?_
  have haux : ∀ {P₁ P₂ : M.Ty ℓ (M.ext Δ (M.subTy σ A))} (hP : P₁ = P₂)
      (x₁ : M.Tm Δ (M.subTy (M.sub0Sub (M.subTm σ a)) P₁))
      (x₂ : M.Tm Δ (M.subTy (M.sub0Sub (M.subTm σ a)) P₂)) (hx : HEq x₁ x₂),
      HEq (M.pair (B := P₁) (M.subTm σ a) x₁) (M.pair (B := P₂) (M.subTm σ a) x₂) := by
    rintro P₁ _ rfl x₁ _ rfl; rfl
  refine haux (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]) _ _ ?_
  exact (M.castTy_heq _ _).trans ((M.subTm_castTy σ _ b).trans (M.castTy_heq _ _).symm)

theorem subTm_sndProd {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    {A B : M.Ty ℓ Γ} (p : M.Tm Γ (M.prod A B)) :
    M.subTm σ (M.sndProd p) =
      M.sndProd (M.castTy (M.subTy_prod σ A B) (M.subTm σ p)) := by
  apply eq_of_heq
  dsimp only [sndProd]
  refine (M.subTm_castTy σ _ _).trans ((M.subTm_snd σ p).trans ?_)
  have haux : ∀ {P₁ P₂ : M.Ty ℓ (M.ext Δ (M.subTy σ A))} (hP : P₁ = P₂)
      (q₁ : M.Tm Δ (M.sigma (M.subTy σ A) P₁)) (q₂ : M.Tm Δ (M.sigma (M.subTy σ A) P₂))
      (hq : HEq q₁ q₂), HEq (M.snd q₁) (M.snd q₂) := by
    rintro P₁ _ rfl q₁ _ rfl; rfl
  exact (haux (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]) _ _
    ((M.castTy_heq _ _).trans (M.castTy_heq _ _).symm)).trans (M.castTy_heq _ _).symm

/-- Helper for `plam` with explicit endpoint equalities `t[0/i] = a`, `t[1/i] = b`. -/
def plamEq {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} {a b : M.Tm Γ A}
    (t : M.Tm (M.extI Γ) (M.subTy (M.wkI Γ) A))
    (h0 : HEq (M.subTm (M.subI0 Γ) t) a)
    (h1 : HEq (M.subTm (M.subI1 Γ) t) b) : M.Tm Γ (M.path A a b) :=
  M.castTy (by
    congr 1
    · exact eq_of_heq ((M.castTy_heq _ _).trans h0)
    · exact eq_of_heq ((M.castTy_heq _ _).trans h1)) (M.plam A t)

theorem plamEq_heq_plam {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} {a b : M.Tm Γ A}
    (t : M.Tm (M.extI Γ) (M.subTy (M.wkI Γ) A))
    (h0 : HEq (M.subTm (M.subI0 Γ) t) a) (h1 : HEq (M.subTm (M.subI1 Γ) t) b) :
    HEq (M.plamEq t h0 h1) (M.plam A t) :=
  M.castTy_heq _ _

theorem subTm_plamEq {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    {A : M.Ty ℓ Γ} {a b : M.Tm Γ A} (t : M.Tm (M.extI Γ) (M.subTy (M.wkI Γ) A))
    (h0 : HEq (M.subTm (M.subI0 Γ) t) a) (h1 : HEq (M.subTm (M.subI1 Γ) t) b) :
    HEq (M.subTm σ (M.plamEq t h0 h1))
      (M.plam (M.subTy σ A) (M.castTy (by rw [M.subTy_comp, M.extISub_wkI, ← M.subTy_comp])
        (M.subTm (M.liftI σ) t))) :=
  (M.subTm_castTy σ _ _).trans (M.subTm_plam σ A t)

theorem papp_plamEq {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} {a b : M.Tm Γ A}
    (t : M.Tm (M.extI Γ) (M.subTy (M.wkI Γ) A))
    (h0 : HEq (M.subTm (M.subI0 Γ) t) a) (h1 : HEq (M.subTm (M.subI1 Γ) t) b) (r : M.ITm Γ) :
    HEq (M.papp (M.plamEq t h0 h1) r) (M.subTm (M.subIr r) t) := by
  have haux : ∀ {a₁ a₂ b₁ b₂ : M.Tm Γ A} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (p : M.Tm Γ (M.path A a₁ b₁)),
      M.papp (M.castTy (congr (congrArg (M.path A) ha) hb) p) r = M.papp p r := by
    rintro a₁ _ b₁ _ rfl rfl p; rfl
  have h0' : M.castTy (by rw [M.subTy_comp, M.extISub_wkI, M.subTy_id])
      (M.subTm (M.extISub (M.idSub Γ) (M.i0 Γ)) t) = a :=
    eq_of_heq ((M.castTy_heq _ _).trans h0)
  have h1' : M.castTy (by rw [M.subTy_comp, M.extISub_wkI, M.subTy_id])
      (M.subTm (M.extISub (M.idSub Γ) (M.i1 Γ)) t) = b :=
    eq_of_heq ((M.castTy_heq _ _).trans h1)
  exact (heq_of_eq (haux h0' h1' (M.plam A t))).trans (M.papp_plam A t r)

/-! ### Basic Path Operations (Section 2.1, line 341) -/

/-- Reflexivity path `refl a := ⟨i⟩ a : Path A a a` (Section 2.1, line 341). -/
def pathRefl {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} (a : M.Tm Γ A) : M.Tm Γ (M.path A a a) :=
  M.plamEq (M.subTm (M.wkI Γ) a)
    ((M.subTm_comp _ _ a).trans (by rw [M.subI0_wkI]; exact M.subTm_id a))
    ((M.subTm_comp _ _ a).trans (by rw [M.subI1_wkI]; exact M.subTm_id a))

/-- Symmetry / inverse path `p⁻¹ := ⟨i⟩ p (¬i) : Path A b a` (Section 2.1, line 341). -/
def pathSymm {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} {a b : M.Tm Γ A}
    (p : M.Tm Γ (M.path A a b)) : M.Tm Γ (M.path A b a) :=
  M.plamEq
    (M.papp (M.castTy (M.subTy_path (M.wkI Γ) A a b) (M.subTm (M.wkI Γ) p))
      (M.iNeg (M.varI Γ)))
    (by
      rw [M.subTm_papp, M.subI_iNeg, M.subI_subI0_varI, M.iNeg_i0, M.papp_i1]
      exact (M.subTm_comp _ _ b).trans (by rw [M.subI0_wkI]; exact M.subTm_id b))
    (by
      rw [M.subTm_papp, M.subI_iNeg, M.subI_subI1_varI, M.iNeg_i1, M.papp_i0]
      exact (M.subTm_comp _ _ a).trans (by rw [M.subI1_wkI]; exact M.subTm_id a))

/-- Congruence of a function `f : A → B` along a path `p : Path A a b` (Section 2.1, line 341). -/
def pathCongr {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (f : M.Tm Γ (M.arr A B)) {a b : M.Tm Γ A} (p : M.Tm Γ (M.path A a b)) :
    M.Tm Γ (M.path B (M.appArr f a) (M.appArr f b)) :=
  M.plamEq
    (M.appArr (M.castTy (M.subTy_arr (M.wkI Γ) A B) (M.subTm (M.wkI Γ) f))
      (M.papp (M.castTy (M.subTy_path (M.wkI Γ) A a b) (M.subTm (M.wkI Γ) p)) (M.varI Γ)))
    (by
      rw [M.subTm_appArr, M.subTm_papp, M.subI_subI0_varI, M.papp_i0]
      have haux : ∀ {A₁ A₂ B₁ B₂ : M.Ty ℓ Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
          (g₁ : M.Tm Γ (M.arr A₁ B₁)) (g₂ : M.Tm Γ (M.arr A₂ B₂)) (hg : HEq g₁ g₂)
          (x₁ : M.Tm Γ A₁) (x₂ : M.Tm Γ A₂) (hx : HEq x₁ x₂),
          HEq (M.appArr g₁ x₁) (M.appArr g₂ x₂) := by
        rintro A₁ _ B₁ _ rfl rfl g₁ _ rfl x₁ _ rfl; rfl
      refine haux (by rw [M.subTy_comp, M.subI0_wkI, M.subTy_id])
        (by rw [M.subTy_comp, M.subI0_wkI, M.subTy_id]) _ f ?_ _ a ?_
      · exact (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans
          ((M.subTm_comp _ _ f).trans (by rw [M.subI0_wkI]; exact M.subTm_id f)))
      · exact (M.subTm_comp _ _ a).trans (by rw [M.subI0_wkI]; exact M.subTm_id a))
    (by
      rw [M.subTm_appArr, M.subTm_papp, M.subI_subI1_varI, M.papp_i1]
      have haux : ∀ {A₁ A₂ B₁ B₂ : M.Ty ℓ Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
          (g₁ : M.Tm Γ (M.arr A₁ B₁)) (g₂ : M.Tm Γ (M.arr A₂ B₂)) (hg : HEq g₁ g₂)
          (x₁ : M.Tm Γ A₁) (x₂ : M.Tm Γ A₂) (hx : HEq x₁ x₂),
          HEq (M.appArr g₁ x₁) (M.appArr g₂ x₂) := by
        rintro A₁ _ B₁ _ rfl rfl g₁ _ rfl x₁ _ rfl; rfl
      refine haux (by rw [M.subTy_comp, M.subI1_wkI, M.subTy_id])
        (by rw [M.subTy_comp, M.subI1_wkI, M.subTy_id]) _ f ?_ _ b ?_
      · exact (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans
          ((M.subTm_comp _ _ f).trans (by rw [M.subI1_wkI]; exact M.subTm_id f)))
      · exact (M.subTm_comp _ _ b).trans (by rw [M.subI1_wkI]; exact M.subTm_id b))

/-! ### Derived Guarded Combinators (Sections 2.2–2.3, lines 436–581) -/

/-- Applicative application `f ⊛ t := next[f' ← f, t' ← t]. (f' t') : ▷ B`
(Section 2.2, lines 437–438). -/
def laterApp {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (f : M.Tm Γ (M.later0 (M.arr A B))) (t : M.Tm Γ (M.later0 A)) : M.Tm Γ (M.later0 B) :=
  let ξ1 := M.extDel (M.emptyDel Γ) (M.arr A B) f
  let t1 : M.Tm Γ (M.later ξ1 (M.wkTy (M.arr A B) A)) :=
    M.castTy (M.later_weaken (M.emptyDel Γ) (M.arr A B) f A).symm t
  let ξ2 := M.extDel ξ1 (M.wkTy (M.arr A B) A) t1
  let f' := M.castTy (M.subTy_arr _ A B) (M.var1 Γ (M.arr A B) (M.wkTy (M.arr A B) A))
  let t' := M.castTy (M.subTy_comp _ _ A) (M.var0 (M.ext Γ (M.arr A B)) (M.wkTy (M.arr A B) A))
  let body := M.appArr f' t'
  have hty : M.later ξ2 (M.subTy (M.compSub (M.wk _ _) (M.wk Γ (M.arr A B))) B) = M.later0 B := by
    rw [← M.subTy_comp, M.later_weaken, M.later_weaken]
  M.castTy hty (M.next ξ2 body)

/-- Birkedal–Møgelberg universe-level later operator `▷̂ := λ u. ▷[u' ← u] u' : ▷ U → U`
(Section 2.2, lines 439–441). -/
def laterCode (Γ : M.Ctx) : M.Tm Γ (M.arr (M.later0 (M.univ Γ)) (M.univ Γ)) :=
  let Γu := M.ext Γ (M.later0 (M.univ Γ))
  let u : M.Tm Γu (M.later0 (M.univ Γu)) :=
    M.castTy (by rw [M.subTy_later0, M.subTy_univ]) (M.var0 Γ (M.later0 (M.univ Γ)))
  let ξ := M.extDel (M.emptyDel Γu) (M.univ Γu) u
  let u' : M.Tm (M.ext Γu (M.univ Γu)) (M.univ (M.ext Γu (M.univ Γu))) :=
    M.castTy (M.subTy_univ _) (M.var0 Γu (M.univ Γu))
  M.lam (M.castTy (M.subTy_univ _).symm (M.code (M.later ξ (M.el u'))))

/-- Strict substitution stability of `Code`. -/
theorem subTm_code {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    HEq (M.subTm σ (M.code A)) (M.code (M.subTy σ A)) := by
  have h1 : M.el (M.castTy (M.subTy_univ σ) (M.subTm σ (M.code A))) = M.subTy σ A := by
    rw [M.el_subTm, M.el_code]
  have h2 := congrArg M.code h1
  rw [M.code_el] at h2
  exact (M.castTy_heq (M.subTy_univ σ) (M.subTm σ (M.code A))).symm.trans (heq_of_eq h2)

/-- Fixed point at interval position `r`: `fix^r x. t := t[dfix^r x. t / x]`
(Section 2.3, line 580). -/
def fixAt {ℓ : Bool} {Γ : M.Ctx} (r : M.ITm Γ) (A : M.Ty ℓ Γ)
    (t : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A)) : M.Tm Γ A :=
  M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
    (M.subTm (M.sub0Sub (M.dfix r A t)) t)

/-- Guarded fixed point `fix x. t := fix^0 x. t` (Section 2.3, line 580). -/
abbrev fix {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ Γ)
    (t : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A)) : M.Tm Γ A :=
  M.fixAt (M.i0 Γ) A t

/-- Definitional unfolding `fix x. t = t[dfix^0 x. t / x]` (Section 2.3, line 580). -/
theorem fix_eq {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ Γ)
    (t : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A)) :
    M.fix A t =
      M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
        (M.subTm (M.sub0Sub (M.dfix (M.i0 Γ) A t)) t) := by
  dsimp only [fix, fixAt]

/-- Evaluation of `fixAt` at endpoint `1`: `fix^1 x. t = t[next (fix x. t) / x]`
(Section 2.3, line 586). -/
theorem fixAt_i1 {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ Γ)
    (t : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A)) :
    M.fixAt (M.i1 Γ) A t =
      M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
        (M.subTm (M.sub0Sub (M.pure (M.fix A t))) t) := by
  apply eq_of_heq
  dsimp only [fixAt, fix]
  refine (M.castTy_heq _ _).trans ?_
  have h := M.dfix_one A t
  have haux : ∀ (d₁ d₂ : M.Tm Γ (M.later0 A)), d₁ = d₂ →
      HEq (M.subTm (M.sub0Sub d₁) t) (M.subTm (M.sub0Sub d₂) t) := by
    rintro d₁ _ rfl; rfl
  exact (haux _ _ h).trans (M.castTy_heq _ _).symm

/-- Substitution stability of `fixAt`. -/
theorem subTm_fixAt {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (r : M.ITm Γ) (A : M.Ty ℓ Γ)
    (t : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A))
    (t' : M.Tm (M.ext Δ (M.later0 (M.subTy σ A))) (M.wkTy (M.later0 (M.subTy σ A)) (M.subTy σ A)))
    (ht' : HEq t' (M.subTm (M.liftSub σ (M.later0 A)) t)) :
    M.subTm σ (M.fixAt r A t) = M.fixAt (M.subI σ r) (M.subTy σ A) t' := by
  apply eq_of_heq
  dsimp only [fixAt]
  refine (M.subTm_castTy σ _ _).trans ((M.subTm_comp _ _ t).trans ?_)
  rw [M.compSub_sub0Sub_eq]
  refine (M.subTm_comp _ _ t).symm.trans ?_
  have hdf := M.subTm_dfix σ r A t t' ht'
  have haux : ∀ (L₁ L₂ : M.Ty ℓ Δ) (hL : L₁ = L₂)
      (B₁ : M.Ty ℓ (M.ext Δ L₁)) (B₂ : M.Ty ℓ (M.ext Δ L₂)) (hB : HEq B₁ B₂)
      (d₁ : M.Tm Δ L₁) (d₂ : M.Tm Δ L₂) (hd : HEq d₁ d₂)
      (body₁ : M.Tm (M.ext Δ L₁) B₁) (body₂ : M.Tm (M.ext Δ L₂) B₂)
      (hbody : HEq body₁ body₂),
      HEq (M.subTm (M.sub0Sub d₁) body₁) (M.subTm (M.sub0Sub d₂) body₂) := by
    rintro L₁ _ rfl B₁ _ rfl d₁ _ rfl body₁ _ rfl; rfl
  have hB : HEq (M.subTy (M.liftSub σ (M.later0 A)) (M.wkTy (M.later0 A) A))
      (M.wkTy (M.later0 (M.subTy σ A)) (M.subTy σ A)) := by
    have hL := M.subTy_later0 σ A
    have h1 : M.subTy (M.liftSub σ (M.later0 A)) (M.wkTy (M.later0 A) A) =
        M.wkTy (M.subTy σ (M.later0 A)) (M.subTy σ A) := by
      rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
    rw [h1]
    generalize M.subTy σ (M.later0 A) = L₁ at hL ⊢
    subst hL; rfl
  exact (haux (M.subTy σ (M.later0 A)) (M.later0 (M.subTy σ A)) (M.subTy_later0 σ A)
    _ _ hB (M.subTm σ (M.dfix r A t)) (M.dfix (M.subI σ r) (M.subTy σ A) t') hdf
    (M.subTm (M.liftSub σ (M.later0 A)) t) t' ht'.symm).trans (M.castTy_heq _ _).symm

/-- Substitution stability of `fix`. -/
theorem subTm_fix {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty ℓ Γ)
    (t : M.Tm (M.ext Γ (M.later0 A)) (M.wkTy (M.later0 A) A))
    (t' : M.Tm (M.ext Δ (M.later0 (M.subTy σ A)))
      (M.wkTy (M.later0 (M.subTy σ A)) (M.subTy σ A)))
    (ht' : HEq t' (M.subTm (M.liftSub σ (M.later0 A)) t)) :
    M.subTm σ (M.fix A t) = M.fix (M.subTy σ A) t' := by
  dsimp only [fix]
  rw [M.subTm_fixAt σ (M.i0 Γ) A t t' ht', M.subI_i0]

/-- Weakening distributes over `path`. -/
theorem wkTy_path {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ₁ Γ) (B : M.Ty ℓ₂ Γ)
    (t u : M.Tm Γ B) :
    M.wkTy A (M.path B t u) = M.path (M.wkTy A B) (M.wkTm A t) (M.wkTm A u) :=
  M.subTy_path (M.wk Γ A) B t u

/-- Weakening distributes over `later0`. -/
theorem wkTy_later0 {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ₁ Γ) (B : M.Ty ℓ₂ Γ) :
    M.wkTy A (M.later0 B) = M.later0 (M.wkTy A B) :=
  M.subTy_later0 (M.wk Γ A) B

/-- Weakening distributes over `arr`. -/
theorem wkTy_arr {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ₁ Γ) (B C : M.Ty ℓ₂ Γ) :
    M.wkTy A (M.arr B C) = M.arr (M.wkTy A B) (M.wkTy A C) :=
  M.subTy_arr (M.wk Γ A) B C

/-- Weakening distributes over `nat`. -/
theorem wkTy_nat {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ₁ Γ) :
    M.wkTy A (M.nat (ℓ := ℓ₂) Γ) = M.nat (ℓ := ℓ₂) (M.ext Γ A) :=
  M.subTy_nat (M.wk Γ A)

/-- Weakening distributes over `later`. -/
theorem wkTy_later {ℓ₁ ℓ₂ : Bool} {Γ Δ : M.Ctx} {π : M.Sub Δ Γ}
    (A : M.Ty ℓ₁ Γ) (ξ : M.DelSub Γ Δ π) (B : M.Ty ℓ₂ Δ) :
    M.wkTy A (M.later ξ B) = M.later (M.subDel (M.wk Γ A) ξ) (M.subTy (M.liftDel (M.wk Γ A) ξ) B) :=
  M.subTy_later (M.wk Γ A) ξ B

end GcttCwF

end Papers.arxiv_1606_05223
