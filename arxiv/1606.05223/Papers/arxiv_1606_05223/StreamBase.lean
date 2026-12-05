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

public import Papers.arxiv_1606_05223.Examples

/-!
# Guarded Recursive Streams: Type Definition and Primitives

This module formalizes the guarded recursive stream type `Str A` and its basic operations
(`unfold`, `fold`, `hd`, `tl`, `cons`) from Section 2.4 (lines 640–675) of Birkedal et al. (2016),
*"Guarded Cubical Type Theory: Path Equality for Guarded Recursion"* (`arXiv:1606.05223`),
parametrically over an arbitrary model `M : GcttCwF`.

## Main definitions

- `GcttCwF.app2`, `GcttCwF.subArr2`, `GcttCwF.liftSubEq`, `GcttCwF.wk2`, `GcttCwF.sub00`:
  reusable substitution, curried binary application, and delayed-substitution helpers.
- `GcttCwF.gstream`, `GcttCwF.gstreamCode`, `GcttCwF.gstreamUnfoldPath`, `GcttCwF.gstreamLine`:
  guarded recursive streams `Str A := fix x. A × ▷[y ← x] y` on the universe `U` (lines 641–661).
- `GcttCwF.unfoldStream`, `GcttCwF.foldStream`: transport maps along the canonical unfold path
  `Str A ~ A × ▷ (Str A)` (lines 663–667).
- `GcttCwF.hdStream`, `GcttCwF.tlStream`, `GcttCwF.consStream`: head (first projection, line 651),
  tail `(unfold s).2` (line 668), and cons `fold (a, s)` (line 671).

## Main results

- `GcttCwF.subDel_ext_spec`, `GcttCwF.subTm_next_of_spec`: inductive specification lemmas for
  pushing substitutions through delayed substitutions and `next`.
- `GcttCwF.gstream_eq_prod`: definitional desugaring `Str A = A × ▷[y ← dfix^0 x. ...] y`.
- `GcttCwF.subTy_gstream`, `GcttCwF.subTy_gstreamLine`, `GcttCwF.subTm_hdStream`,
  `GcttCwF.subTm_tlStream`, `GcttCwF.subTm_consStream`: substitution stability laws.

## References

- Lars Birkedal, Aleš Bizjak, Ranald Clouston, Hans Bugge Grathwohl, Bas Spitters, and Andrea
  Vezzosi (2016), *Guarded Cubical Type Theory: Path Equality for Guarded Recursion*,
  `arXiv:1606.05223`, Section 2.4 (lines 640–675).
-/

public section

universe u_c u_s u_t u_m u_i u_f u_d

namespace Papers.arxiv_1606_05223

namespace GcttCwF

variable (M : GcttCwF.{u_c, u_s, u_t, u_m, u_i, u_f, u_d})

/-! ### Reusable Substitution & Delayed-Substitution Step Helpers -/

/-- Shorthand for curried binary application `g x y`. -/
abbrev app2 {ℓ : Bool} {Γ : M.Ctx} {A B C : M.Ty ℓ Γ}
    (g : M.Tm Γ (M.arr A (M.arr B C))) (x : M.Tm Γ A) (y : M.Tm Γ B) : M.Tm Γ C :=
  M.appArr (M.appArr g x) y

/-- Uncurrying equation `app2 g x y = appArr (appArr g x) y`. -/
theorem app2_eq {ℓ : Bool} {Γ : M.Ctx} {A B C : M.Ty ℓ Γ}
    (g : M.Tm Γ (M.arr A (M.arr B C))) (x : M.Tm Γ A) (y : M.Tm Γ B) :
    M.app2 g x y = M.appArr (M.appArr g x) y :=
  rfl

/-- Substitution of a curried binary function `g : A → B → C`, cast to `A[σ] → B[σ] → C[σ]`. -/
def subArr2 {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) {A B C : M.Ty ℓ Γ}
    (g : M.Tm Γ (M.arr A (M.arr B C))) :
    M.Tm Δ (M.arr (M.subTy σ A) (M.arr (M.subTy σ B) (M.subTy σ C))) :=
  M.castTy (by rw [M.subTy_arr, M.subTy_arr]) (M.subTm σ g)

theorem subArr2_heq {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) {A B C : M.Ty ℓ Γ}
    (g : M.Tm Γ (M.arr A (M.arr B C))) : HEq (M.subArr2 σ g) (M.subTm σ g) := by
  dsimp only [subArr2]; exact M.castTy_heq _ _

/-- Casted substitution lift `liftSub l B` into `ext Δ' B'` along `hB : subTy l B = B'`. -/
def liftSubEq {ℓ : Bool} {Δ' Δ : M.Ctx} (l : M.Sub Δ' Δ) (B : M.Ty ℓ Δ)
    {B' : M.Ty ℓ Δ'} (hB : M.subTy l B = B') : M.Sub (M.ext Δ' B') (M.ext Δ B) :=
  cast (by rw [hB]) (M.liftSub l B)

theorem liftSubEq_heq {ℓ : Bool} {Δ' Δ : M.Ctx} (l : M.Sub Δ' Δ) (B : M.Ty ℓ Δ)
    {B' : M.Ty ℓ Δ'} (hB : M.subTy l B = B') :
    HEq (M.liftSubEq l B hB) (M.liftSub l B) := by
  dsimp only [liftSubEq]
  have hcast : ∀ {α β : Type u_s} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro α _ rfl x; rfl
  exact hcast _ _

theorem liftSubEq_wk {ℓ : Bool} {Δ' Δ : M.Ctx} (l : M.Sub Δ' Δ) (B : M.Ty ℓ Δ)
    {B' : M.Ty ℓ Δ'} (hB : M.subTy l B = B') :
    M.compSub (M.liftSubEq l B hB) (M.wk Δ B) = M.compSub (M.wk Δ' B') l := by
  have haux : ∀ (B' : M.Ty ℓ Δ') (hB : M.subTy l B = B')
      (ρ : M.Sub (M.ext Δ' B') (M.ext Δ B)) (hρ : HEq ρ (M.liftSub l B)),
      M.compSub ρ (M.wk Δ B) = M.compSub (M.wk Δ' B') l := by
    rintro _ rfl _ rfl; exact M.liftSub_wk l B
  exact haux B' hB _ (M.liftSubEq_heq l B hB)

/-- Substituting along `liftSubEq` commutes with weakening a type. -/
theorem subTy_liftSubEq_wkTy {ℓ₁ ℓ₂ : Bool} {Δ' Δ : M.Ctx} (l : M.Sub Δ' Δ) (B : M.Ty ℓ₁ Δ)
    {B' : M.Ty ℓ₁ Δ'} (hB : M.subTy l B = B') (C : M.Ty ℓ₂ Δ) :
    M.subTy (M.liftSubEq l B hB) (M.wkTy B C) = M.wkTy B' (M.subTy l C) := by
  rw [M.subTy_wkTy, M.liftSubEq_wk, ← M.wkTy_subTy]

theorem subTm_liftSubEq_var0 {ℓ : Bool} {Δ' Δ : M.Ctx} (l : M.Sub Δ' Δ) (B : M.Ty ℓ Δ)
    {B' : M.Ty ℓ Δ'} (hB : M.subTy l B = B') :
    HEq (M.subTm (M.liftSubEq l B hB) (M.var0 Δ B)) (M.var0 Δ' B') := by
  have haux : ∀ (B' : M.Ty ℓ Δ') (hB : M.subTy l B = B')
      (ρ : M.Sub (M.ext Δ' B') (M.ext Δ B)) (hρ : HEq ρ (M.liftSub l B)),
      HEq (M.subTm ρ (M.var0 Δ B)) (M.var0 Δ' B') := by
    rintro _ rfl _ rfl; exact M.subTm_liftSub_var0 l B
  exact haux B' hB _ (M.liftSubEq_heq l B hB)

/-- One inductive step for pushing a substitution `σ : Θ → Γ` through `extDel ξ B t`. -/
theorem subDel_ext_spec {ℓ : Bool} {Θ Γ Δ : M.Ctx} {π : M.Sub Δ Γ}
    (σ : M.Sub Θ Γ) (ξ : M.DelSub Γ Δ π) (B : M.Ty ℓ Δ) (t : M.Tm Γ (M.later ξ B))
    {Δ' : M.Ctx} {π' : M.Sub Δ' Θ} {ξ' : M.DelSub Θ Δ' π'} {l' : M.Sub Δ' Δ}
    (hΔ : M.subDelCtx σ ξ = Δ') (hπ : HEq (M.subDelProj σ ξ) π')
    (hξ : HEq (M.subDel σ ξ) ξ') (hl : HEq (M.liftDel σ ξ) l')
    {B' : M.Ty ℓ Δ'} (hB : M.subTy l' B = B')
    {t' : M.Tm Θ (M.later ξ' B')} (ht : HEq (M.subTm σ t) t') :
    M.subDelCtx σ (M.extDel ξ B t) = M.ext Δ' B' ∧
    HEq (M.subDelProj σ (M.extDel ξ B t)) (M.compSub (M.wk Δ' B') π') ∧
    HEq (M.subDel σ (M.extDel ξ B t)) (M.extDel ξ' B' t') ∧
    HEq (M.liftDel σ (M.extDel ξ B t)) (M.liftSubEq l' B hB) := by
  have h1 := M.subDel_ext_ctx σ ξ B t
  have hp1 := M.subDel_ext_proj σ ξ B t
  have h2 := M.subDel_ext σ ξ B t
  have h3 := M.liftDel_ext σ ξ B t
  have haux : ∀ (C : M.Ctx) (hC : C = Δ') (p : M.Sub C Θ) (hp : HEq p π')
      (η : M.DelSub Θ C p) (hη : HEq η ξ') (l : M.Sub C Δ) (hl' : HEq l l')
      (hlat : M.subTy σ (M.later ξ B) = M.later η (M.subTy l B)),
      M.ext C (M.subTy l B) = M.ext Δ' B' ∧
      HEq (M.compSub (M.wk C (M.subTy l B)) p) (M.compSub (M.wk Δ' B') π') ∧
      HEq (M.extDel η (M.subTy l B) (M.castTy hlat (M.subTm σ t))) (M.extDel ξ' B' t') ∧
      HEq (M.liftSub l B) (M.liftSubEq l' B hB) := by
    rintro C hC p hp η hη l hl' hlat
    subst C; cases eq_of_heq hp; cases eq_of_heq hη; cases eq_of_heq hl'
    refine ⟨by rw [hB], ?_, ?_, (M.liftSubEq_heq l' B hB).symm⟩
    · have hf : ∀ (X : M.Ty ℓ Δ') (hX : X = B'),
          HEq (M.compSub (M.wk Δ' X) π') (M.compSub (M.wk Δ' B') π') := by rintro _ rfl; rfl
      exact hf _ hB
    · have hvt : HEq (M.castTy hlat (M.subTm σ t)) t' := (M.castTy_heq _ _).trans ht
      have hf : ∀ (X : M.Ty ℓ Δ') (hX : X = B') (v : M.Tm Θ (M.later ξ' X)) (hv : HEq v t'),
          HEq (M.extDel ξ' X v) (M.extDel ξ' B' t') := by rintro _ rfl _ rfl; rfl
      exact hf _ hB _ hvt
  obtain ⟨r1, r2, r3, r4⟩ := haux _ hΔ _ hπ _ hξ _ hl (M.subTy_later σ ξ B)
  exact ⟨h1.trans r1, hp1.trans r2, h2.trans r3, h3.trans r4⟩

/-- Substitution on `next ξ u` given a specification `(hΔ, hπ, hξ, hl)` for `subDel σ ξ`. -/
theorem subTm_next_of_spec {ℓ : Bool} {Θ Γ Δ : M.Ctx} {π : M.Sub Δ Γ}
    (σ : M.Sub Θ Γ) (ξ : M.DelSub Γ Δ π) {A : M.Ty ℓ Δ} (u : M.Tm Δ A)
    {Δ' : M.Ctx} {π' : M.Sub Δ' Θ} {ξ' : M.DelSub Θ Δ' π'} {l' : M.Sub Δ' Δ}
    (hΔ : M.subDelCtx σ ξ = Δ') (hπ : HEq (M.subDelProj σ ξ) π')
    (hξ : HEq (M.subDel σ ξ) ξ') (hl : HEq (M.liftDel σ ξ) l')
    {A' : M.Ty ℓ Δ'} (hA : M.subTy l' A = A') {u' : M.Tm Δ' A'}
    (hu : HEq (M.subTm l' u) u') :
    HEq (M.subTm σ (M.next ξ u)) (M.next ξ' u') := by
  refine (M.subTm_next σ ξ u).trans ?_
  refine M.heq_next_of_eq hΔ hπ hξ ?_ ?_
  · have haux : ∀ (C : M.Ctx) (hC : C = Δ') (l : M.Sub C Δ) (hl' : HEq l l'),
        HEq (M.subTy l A) A' := by
          rintro C hC l hl'; subst C; cases eq_of_heq hl'; exact heq_of_eq hA
    exact haux _ hΔ _ hl
  · have haux : ∀ (C : M.Ctx) (hC : C = Δ') (l : M.Sub C Δ) (hl' : HEq l l'),
        HEq (M.subTm l u) u' := by rintro C hC l hl'; subst C; cases eq_of_heq hl'; exact hu
    exact haux _ hΔ _ hl

/-- Substitution distributes over curried binary application `app2`. -/
theorem subTm_app2 {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    {A B C : M.Ty ℓ Γ} (g : M.Tm Γ (M.arr A (M.arr B C)))
    (x : M.Tm Γ A) (y : M.Tm Γ B) :
    M.subTm σ (M.app2 g x y) = M.app2 (M.subArr2 σ g) (M.subTm σ x) (M.subTm σ y) := by
  dsimp only [app2]
  rw [M.subTm_appArr, M.subTm_appArr]
  apply eq_of_heq
  refine M.appArr_congr rfl rfl ?_ HEq.rfl
  refine (M.castTy_heq _ _).trans ?_
  refine M.appArr_congr rfl (M.subTy_arr σ B C) ?_ HEq.rfl
  exact (M.castTy_heq _ _).trans (M.subArr2_heq σ g).symm

/-- Weakening distributes over curried binary application `app2`. -/
theorem wkTm_app2 {ℓ₁ ℓ : Bool} {Γ : M.Ctx} (D : M.Ty ℓ₁ Γ) {A B C : M.Ty ℓ Γ}
    (g : M.Tm Γ (M.arr A (M.arr B C))) (x : M.Tm Γ A) (y : M.Tm Γ B) :
    M.wkTm D (M.app2 g x y) = M.app2 (M.subArr2 (M.wk Γ D) g) (M.wkTm D x) (M.wkTm D y) :=
  M.subTm_app2 (M.wk Γ D) g x y

/-- Context weakening `Γ, x : A, y : B[p] ⟶ Γ`. -/
abbrev wk2 {ℓ₁ ℓ₂ : Bool} (Γ : M.Ctx) (A : M.Ty ℓ₁ Γ) (B : M.Ty ℓ₂ Γ) :
    M.Sub (M.ext (M.ext Γ A) (M.wkTy A B)) Γ :=
  M.compSub (M.wk (M.ext Γ A) (M.wkTy A B)) (M.wk Γ A)

/-- Composition with two-step weakening `wk2` on the right. -/
theorem compSub_wk2 {ℓ₁ ℓ₂ : Bool} {Δ Γ : M.Ctx} {A : M.Ty ℓ₁ Γ} {B : M.Ty ℓ₂ Γ}
    (τ : M.Sub Δ (M.ext (M.ext Γ A) (M.wkTy A B))) :
    M.compSub τ (M.wk2 Γ A B) =
      M.compSub (M.compSub τ (M.wk (M.ext Γ A) (M.wkTy A B))) (M.wk Γ A) :=
  (M.compSub_assoc _ _ _).symm

/-- Composition with two-step weakening `wk2` on the left. -/
theorem wk2_compSub {ℓ₁ ℓ₂ : Bool} {Δ Γ : M.Ctx} (A : M.Ty ℓ₁ Δ) (B : M.Ty ℓ₂ Δ)
    (σ : M.Sub Δ Γ) :
    M.compSub (M.wk2 Δ A B) σ =
      M.compSub (M.wk (M.ext Δ A) (M.wkTy A B)) (M.compSub (M.wk Δ A) σ) :=
  M.compSub_assoc _ _ _

/-- Substitution along two-step weakening `wk2` equals iterated weakening. -/
theorem subTy_wk2 {ℓ₁ ℓ₂ ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ₁ Γ) (B : M.Ty ℓ₂ Γ) (C : M.Ty ℓ Γ) :
    M.subTy (M.wk2 Γ A B) C =
      M.subTy (M.wk (M.ext Γ A) (M.wkTy A B)) (M.subTy (M.wk Γ A) C) :=
  (M.subTy_comp _ _ _).symm

/-- Two-step weakening invariance of `later` over a doubly-extended delayed substitution. -/
theorem later_weaken2 {ℓ₁ ℓ₂ ℓ : Bool} {Γ Δ : M.Ctx} {π : M.Sub Δ Γ}
    (ξ : M.DelSub Γ Δ π) (A : M.Ty ℓ₁ Δ) (t : M.Tm Γ (M.later ξ A))
    (B : M.Ty ℓ₂ Δ) (u : M.Tm Γ (M.later (M.extDel ξ A t) (M.wkTy A B)))
    (C : M.Ty ℓ Δ) :
    M.later (M.extDel (M.extDel ξ A t) (M.wkTy A B) u) (M.subTy (M.wk2 Δ A B) C) =
      M.later ξ C := by
  rw [M.subTy_wk2, M.later_weaken, M.later_weaken]

/-- Double substitution `⟨⟨id, a⟩, b⟩ : Γ → (Γ, x : A, y : B[p])`. -/
def sub00 {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ₁ Γ} {B : M.Ty ℓ₂ Γ}
    (a : M.Tm Γ A) (b : M.Tm Γ B) : M.Sub Γ (M.ext (M.ext Γ A) (M.wkTy A B)) :=
  M.extSub (M.sub0Sub a)
    (M.castTy (show B = M.subTy (M.sub0Sub a) (M.wkTy A B) by
      rw [M.subTy_wkTy, M.sub0Sub_wk, M.subTy_id]) b)

theorem sub00_wk2 {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ₁ Γ} {B : M.Ty ℓ₂ Γ}
    (a : M.Tm Γ A) (b : M.Tm Γ B) :
    M.compSub (M.sub00 a b) (M.wk2 Γ A B) = M.idSub Γ := by
  dsimp only [sub00, wk2]
  rw [← M.compSub_assoc, M.extSub_wk, M.sub0Sub_wk]

theorem subTm_sub00_var0 {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ₁ Γ} {B : M.Ty ℓ₂ Γ}
    (a : M.Tm Γ A) (b : M.Tm Γ B) :
    HEq (M.subTm (M.sub00 a b) (M.var0 (M.ext Γ A) (M.wkTy A B))) b :=
  (M.subTm_extSub_var0 _ _).trans (M.castTy_heq _ b)

theorem subTm_sub00_var1 {ℓ₁ ℓ₂ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ₁ Γ} {B : M.Ty ℓ₂ Γ}
    (a : M.Tm Γ A) (b : M.Tm Γ B) :
    HEq (M.subTm (M.sub00 a b) (M.var1 Γ A (M.wkTy A B))) a := by
  refine (M.subTm_congr_heq (M.subTy_comp _ _ A).symm rfl (M.var1_heq_wkTm_var0 Γ A _)).trans ?_
  refine (M.subTm_comp _ _ _).trans ?_
  dsimp only [sub00]
  rw [M.extSub_wk]
  exact M.subTm_sub0Sub_var0 a

/-! ### Guarded Recursive Streams `Str A` (Section 2.4, lines 640–675) -/

/-- Recursive body `x : ▷ U ⊢ Code (A × ▷[y ← x] El y) : U` defining `Str A` (line 643). -/
def gstreamBody {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.Tm (M.ext Γ (M.later0 (M.univ Γ)))
      (M.wkTy (M.later0 (M.univ Γ)) (M.univ Γ)) :=
  M.castTy (M.subTy_univ _).symm
    (M.code (M.prod (M.subTy (M.wk Γ (M.later0 (M.univ Γ))) A) (M.laterElTy Γ)))

theorem subTm_gstreamBody {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    HEq (M.gstreamBody (M.subTy σ A))
      (M.subTm (M.liftSub σ (M.later0 (M.univ Γ))) (M.gstreamBody A)) := by
  dsimp only [gstreamBody]
  refine (M.castTy_heq _ _).trans ?_
  refine ((M.subTm_castTy _ _ _).trans ((M.subTm_code _ _).trans ?_)).symm
  have hLU : M.subTy σ (M.later0 (M.univ Γ)) = M.later0 (M.univ Δ) := by
    rw [M.subTy_later0, M.subTy_univ]
  have hcode_eq : ∀ {L₁ L₂ : M.Ty true Δ} (hL : L₁ = L₂)
      {T₁ : M.Ty false (M.ext Δ L₁)} {T₂ : M.Ty false (M.ext Δ L₂)} (hT : HEq T₁ T₂),
      HEq (M.code T₁) (M.code T₂) := by rintro L₁ _ rfl T₁ _ rfl; rfl
  refine hcode_eq hLU ?_
  rw [M.subTy_prod, M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
  have hE := M.subTy_laterElTy σ
  have haux : ∀ (L' : M.Ty true Δ) (hL' : L' = M.later0 (M.univ Δ))
      (E' : M.Ty false (M.ext Δ L')) (hE' : HEq E' (M.laterElTy Δ)),
      HEq (M.prod (M.subTy (M.wk Δ L') (M.subTy σ A)) E')
        (M.prod (M.subTy (M.wk Δ (M.later0 (M.univ Δ))) (M.subTy σ A)) (M.laterElTy Δ)) := by
    rintro _ rfl _ rfl; rfl
  exact haux _ hLU _ hE

/-- Code of `Str A` in `U`: `StrCode A := fix x. Code (A × ▷[y ← x] El y)` (line 643). -/
def gstreamCode {Γ : M.Ctx} (A : M.Ty false Γ) : M.Tm Γ (M.univ Γ) :=
  M.fix (M.univ Γ) (M.gstreamBody A)

/-- Guarded recursive stream type `Str A := El (StrCode A)` (line 643). -/
def gstream {Γ : M.Ctx} (A : M.Ty false Γ) : M.Ty false Γ :=
  M.el (M.gstreamCode A)

theorem subTm_gstreamCode {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    M.castTy (M.subTy_univ σ) (M.subTm σ (M.gstreamCode A)) = M.gstreamCode (M.subTy σ A) := by
  apply eq_of_heq
  refine (M.castTy_heq _ _).trans ?_
  dsimp only [gstreamCode]
  have hcast_eq : ∀ {α β : Type u_m} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro α _ rfl x; rfl
  have hfx := M.subTm_fix σ (M.univ Γ) (M.gstreamBody A)
    (cast (by rw [M.subTy_univ σ]) (M.gstreamBody (M.subTy σ A)))
    ((hcast_eq _ _).trans (M.subTm_gstreamBody σ A))
  rw [hfx]
  have haux : ∀ (U₀ : M.Ty true Δ) (hU : U₀ = M.univ Δ)
      (b : M.Tm (M.ext Δ (M.later0 U₀)) (M.wkTy (M.later0 U₀) U₀))
      (hb : HEq b (M.gstreamBody (M.subTy σ A))),
      HEq (M.fix U₀ b)
        (M.fix (M.univ Δ) (M.gstreamBody (M.subTy σ A))) := by
    rintro _ rfl _ rfl; rfl
  exact haux _ (M.subTy_univ σ) _ (hcast_eq _ _)

theorem subTy_gstream {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    M.subTy σ (M.gstream A) = M.gstream (M.subTy σ A) := by
  dsimp only [gstream]
  rw [← M.el_subTm σ (M.gstreamCode A), M.subTm_gstreamCode σ A]

/-- Weakening distributes over `gstream`. -/
theorem wkTy_gstream {ℓ : Bool} {Γ : M.Ctx} (B : M.Ty ℓ Γ) (A : M.Ty false Γ) :
    M.wkTy B (M.gstream A) = M.gstream (M.wkTy B A) :=
  M.subTy_gstream (M.wk Γ B) A

/-- Raw delayed tail type `▷[y ← dfix^0 x. A × ▷[y ← x] y] y` of equation `eq:streamtail0`
(line 654). -/
def gstreamTail0 {Γ : M.Ctx} (A : M.Ty false Γ) : M.Ty false Γ :=
  M.subTy (M.sub0Sub (M.dfix (M.i0 Γ) (M.univ Γ) (M.gstreamBody A))) (M.laterElTy Γ)

theorem subTy_gstreamTail0 {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    M.subTy σ (M.gstreamTail0 A) = M.gstreamTail0 (M.subTy σ A) := by
  dsimp only [gstreamTail0]
  rw [M.subTy_comp, M.compSub_sub0Sub_eq, ← M.subTy_comp]
  have hcast_eq : ∀ {α β : Type u_m} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro α _ rfl x; rfl
  have hdf := M.subTm_dfix σ (M.i0 Γ) (M.univ Γ) (M.gstreamBody A)
    (cast (by rw [M.subTy_univ σ]) (M.gstreamBody (M.subTy σ A)))
    ((hcast_eq _ _).trans (M.subTm_gstreamBody σ A))
  rw [M.subI_i0] at hdf
  have hLU : M.subTy σ (M.later0 (M.univ Γ)) = M.later0 (M.univ Δ) := by
    rw [M.subTy_later0, M.subTy_univ]
  have hdf' : HEq (M.subTm σ (M.dfix (M.i0 Γ) (M.univ Γ) (M.gstreamBody A)))
      (M.dfix (M.i0 Δ) (M.univ Δ) (M.gstreamBody (M.subTy σ A))) := by
    refine hdf.trans ?_
    have haux : ∀ (U₀ : M.Ty true Δ) (hU : U₀ = M.univ Δ)
        (b : M.Tm (M.ext Δ (M.later0 U₀)) (M.wkTy (M.later0 U₀) U₀))
        (hb : HEq b (M.gstreamBody (M.subTy σ A))),
        HEq (M.dfix (M.i0 Δ) U₀ b)
          (M.dfix (M.i0 Δ) (M.univ Δ) (M.gstreamBody (M.subTy σ A))) := by
      rintro _ rfl _ rfl; rfl
    exact haux _ (M.subTy_univ σ) _ (hcast_eq _ _)
  have haux : ∀ (L₀ : M.Ty true Δ) (hL : L₀ = M.later0 (M.univ Δ))
      (E₀ : M.Ty false (M.ext Δ L₀)) (hE : HEq E₀ (M.laterElTy Δ))
      (d : M.Tm Δ L₀) (hd : HEq d (M.dfix (M.i0 Δ) (M.univ Δ) (M.gstreamBody (M.subTy σ A)))),
      M.subTy (M.sub0Sub d) E₀ =
        M.subTy (M.sub0Sub (M.dfix (M.i0 Δ) (M.univ Δ) (M.gstreamBody (M.subTy σ A))))
          (M.laterElTy Δ) := by
    rintro _ rfl _ rfl _ rfl; rfl
  exact haux _ hLU _ (M.subTy_laterElTy σ) _ hdf'

/-- Definitional desugaring `Str A = A × ▷[y ← dfix^0 x. ...] y` (Section 2.4, lines 648–650). -/
theorem gstream_eq_prod {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.gstream A = M.prod A (M.gstreamTail0 A) := by
  dsimp only [gstream, gstreamCode, gstreamTail0]
  rw [M.fix_eq]
  have h1 : M.el (M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
      (M.subTm (M.sub0Sub (M.dfix (M.i0 Γ) (M.univ Γ) (M.gstreamBody A)))
        (M.gstreamBody A))) =
      M.subTy (M.sub0Sub (M.dfix (M.i0 Γ) (M.univ Γ) (M.gstreamBody A)))
        (M.prod (M.subTy (M.wk Γ (M.later0 (M.univ Γ))) A) (M.laterElTy Γ)) := by
    refine Eq.trans ?_
      ((M.el_subTm (M.sub0Sub (M.dfix (M.i0 Γ) (M.univ Γ) (M.gstreamBody A)))
        (M.code (M.prod (M.subTy (M.wk Γ (M.later0 (M.univ Γ))) A) (M.laterElTy Γ)))).trans
        (by rw [M.el_code]))
    congr 1; apply eq_of_heq
    refine (M.castTy_heq _ _).trans ?_
    change HEq (M.subTm (M.sub0Sub (M.dfix (M.i0 Γ) (M.univ Γ) (M.gstreamBody A)))
      (M.castTy (M.subTy_univ _).symm
        (M.code (M.prod (M.subTy (M.wk Γ (M.later0 (M.univ Γ))) A) (M.laterElTy Γ))))) _
    exact (M.subTm_castTy _ _ _).trans (M.castTy_heq _ _).symm
  rw [h1, M.subTy_prod, M.subTy_comp, M.sub0Sub_wk, M.subTy_id]

/-- Unfold path `StrCode A ~ Code (A × ▷ (Str A))` in `U` (Section 2.4, line 660). -/
def gstreamUnfoldPath {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.Tm Γ (M.path (M.univ Γ) (M.gstreamCode A) (M.code (M.prod A (M.later0 (M.gstream A))))) :=
  have hrhs : M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
      (M.subTm (M.sub0Sub (M.pure (M.gstreamCode A))) (M.gstreamBody A)) =
      M.code (M.prod A (M.later0 (M.gstream A))) := by
    apply eq_of_heq
    refine (M.castTy_heq _ _).trans ?_
    change HEq (M.subTm (M.sub0Sub (M.pure (M.gstreamCode A)))
      (M.castTy (M.subTy_univ _).symm
        (M.code (M.prod (M.subTy (M.wk Γ (M.later0 (M.univ Γ))) A) (M.laterElTy Γ))))) _
    refine (M.subTm_castTy _ _ _).trans ((M.subTm_code _ _).trans ?_)
    apply heq_of_eq; congr 1
    rw [M.subTy_prod, M.subTy_comp, M.sub0Sub_wk, M.subTy_id, M.sub0Sub_pure_laterElTy]; rfl
  M.castTy (by
    change M.path (M.univ Γ) (M.gstreamCode A)
      (M.castTy _ (M.subTm (M.sub0Sub (M.pure (M.gstreamCode A))) (M.gstreamBody A))) = _
    rw [hrhs])
    (M.canonicalUnfoldPath (M.univ Γ) (M.gstreamBody A))

/-- Interval line of types `Str A^i` connecting `Str A` at `0` to `A × ▷ (Str A)` at `1`
(Section 2.4, line 661). -/
def gstreamLine {Γ : M.Ctx} (A : M.Ty false Γ) : M.Ty false (M.extI Γ) :=
  M.el (M.castTy (M.subTy_univ (M.wkI Γ))
    (M.papp (M.castTy (M.subTy_path (M.wkI Γ) (M.univ Γ) _ _)
      (M.subTm (M.wkI Γ) (M.gstreamUnfoldPath A))) (M.varI Γ)))

theorem subTy_subI0_gstreamLine {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.subTy (M.subI0 Γ) (M.gstreamLine A) = M.gstream A := by
  dsimp only [gstreamLine, gstream]
  rw [← M.el_subTm]; congr 1; apply eq_of_heq
  refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
  rw [M.subTm_papp, M.subI_subI0_varI, M.papp_i0]
  exact (M.subTm_comp _ _ _).trans (by rw [M.subI0_wkI]; exact M.subTm_id _)

theorem subTy_subI1_gstreamLine {Γ : M.Ctx} (A : M.Ty false Γ) :
    M.subTy (M.subI1 Γ) (M.gstreamLine A) = M.prod A (M.later0 (M.gstream A)) := by
  dsimp only [gstreamLine]
  refine (M.el_subTm _ _).symm.trans ((congrArg M.el ?_).trans (M.el_code _))
  apply eq_of_heq
  refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
  rw [M.subTm_papp, M.subI_subI1_varI, M.papp_i1]
  exact (M.subTm_comp _ _ _).trans (by rw [M.subI1_wkI]; exact M.subTm_id _)

theorem subTy_gstreamLine {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ) :
    M.subTy (M.liftI σ) (M.gstreamLine A) = M.gstreamLine (M.subTy σ A) := by
  dsimp only [gstreamLine]
  rw [← M.el_subTm]; congr 1; apply eq_of_heq
  refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
  rw [M.subTm_papp, M.subI_extISub_varI]
  have hunf : HEq (M.subTm σ (M.gstreamUnfoldPath A)) (M.gstreamUnfoldPath (M.subTy σ A)) := by
    dsimp only [gstreamUnfoldPath]
    exact (M.subTm_castTy σ _ _).trans
      ((M.subTm_canonicalUnfoldPath σ (M.univ Γ) (M.univ Δ) (M.subTy_univ σ)
        (M.gstreamBody A) (M.gstreamBody (M.subTy σ A)) (M.subTm_gstreamBody σ A)).trans
        (M.castTy_heq _ _).symm)
  have hcomm : M.compSub (M.liftI σ) (M.wkI Γ) = M.compSub (M.wkI Δ) σ := M.extISub_wkI _ _
  have hU_eq : M.subTy (M.liftI σ) (M.subTy (M.wkI Γ) (M.univ Γ)) =
      M.subTy (M.wkI Δ) (M.univ Δ) := by
    rw [M.subTy_comp, hcomm, ← M.subTy_comp, M.subTy_univ]
  refine (M.papp_congr hU_eq ?_ ?_ ?_ rfl).trans (M.castTy_heq _ _).symm
  · refine (M.subTm_comp _ _ _).trans ?_; rw [hcomm]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    exact M.subTm_congr_heq (M.subTy_univ σ) rfl
      ((M.castTy_heq _ _).symm.trans (heq_of_eq (M.subTm_gstreamCode σ A)))
  · refine (M.subTm_comp _ _ _).trans ?_; rw [hcomm]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    have hc := M.subTm_code σ (M.prod A (M.later0 (M.gstream A)))
    have hty : M.subTy σ (M.prod A (M.later0 (M.gstream A))) =
        M.prod (M.subTy σ A) (M.later0 (M.gstream (M.subTy σ A))) := by
      rw [M.subTy_prod, M.subTy_later0, M.subTy_gstream]
    rw [hty] at hc
    exact M.subTm_congr_heq (M.subTy_univ σ) rfl hc
  · refine (M.castTy_heq _ _).trans ((M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans ?_))
    rw [hcomm]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    refine (M.subTm_congr_heq (by
      rw [M.subTy_path]
      have h2 := M.subTm_code σ (M.prod A (M.later0 (M.gstream A)))
      have hty : M.subTy σ (M.prod A (M.later0 (M.gstream A))) =
          M.prod (M.subTy σ A) (M.later0 (M.gstream (M.subTy σ A))) := by
        rw [M.subTy_prod, M.subTy_later0, M.subTy_gstream]
      rw [hty] at h2
      exact M.path_eq_of_heq (M.subTy_univ σ)
        ((M.castTy_heq _ _).symm.trans (heq_of_eq (M.subTm_gstreamCode σ A))) h2) rfl hunf).trans
      (M.castTy_heq _ _).symm

/-- Stream unfold `unfold s := transp^i Str A^i s : A × ▷ (Str A)` (Section 2.4, line 663). -/
def unfoldStream {Γ : M.Ctx} (A : M.Ty false Γ) (s : M.Tm Γ (M.gstream A)) :
    M.Tm Γ (M.prod A (M.later0 (M.gstream A))) :=
  M.castTy (M.subTy_subI1_gstreamLine A)
    (M.transp (M.gstreamLine A) (M.castTy (M.subTy_subI0_gstreamLine A).symm s))

/-- Stream fold `fold p := transp^i Str A^(¬i) p : Str A` (Section 2.4, line 665). -/
def foldStream {Γ : M.Ctx} (A : M.Ty false Γ) (p : M.Tm Γ (M.prod A (M.later0 (M.gstream A)))) :
    M.Tm Γ (M.gstream A) :=
  M.castTy (by rw [M.subTy_comp, M.subI1_revISub, M.subTy_subI0_gstreamLine])
    (M.transp (M.subTy (M.revISub Γ) (M.gstreamLine A))
      (M.castTy (by rw [M.subTy_comp, M.subI0_revISub, M.subTy_subI1_gstreamLine]) p))

theorem subTm_unfoldStream {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ)
    (s : M.Tm Γ (M.gstream A)) :
    HEq (M.subTm σ (M.unfoldStream A s))
      (M.unfoldStream (M.subTy σ A) (M.castTy (M.subTy_gstream σ A) (M.subTm σ s))) := by
  dsimp only [unfoldStream]
  refine (M.subTm_castTy σ _ _).trans ?_
  have htr := M.subTm_transp σ (M.gstreamLine A)
    (M.castTy (M.subTy_subI0_gstreamLine A).symm s)
    (M.castTy (by rw [M.subTy_gstreamLine, M.subTy_subI0_gstreamLine, M.subTy_gstream])
      (M.subTm σ s))
    ((M.castTy_heq _ _).trans (M.subTm_castTy σ _ s).symm)
  refine htr.trans ?_
  have haux : ∀ (L₁ L₂ : M.Ty false (M.extI Δ)) (hL : L₁ = L₂)
      (a₁ : M.Tm Δ (M.subTy (M.subI0 Δ) L₁)) (a₂ : M.Tm Δ (M.subTy (M.subI0 Δ) L₂))
      (ha : HEq a₁ a₂), HEq (M.transp L₁ a₁) (M.transp L₂ a₂) := by
    rintro L₁ _ rfl a₁ _ rfl; rfl
  exact (haux _ _ (M.subTy_gstreamLine σ A) _ _ ((M.castTy_heq _ _).trans
    ((M.castTy_heq _ _).trans (M.castTy_heq _ _)).symm)).trans (M.castTy_heq _ _).symm

theorem subTm_foldStream {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ)
    (p : M.Tm Γ (M.prod A (M.later0 (M.gstream A)))) :
    HEq (M.subTm σ (M.foldStream A p))
      (M.foldStream (M.subTy σ A)
        (M.castTy (by rw [M.subTy_prod, M.subTy_later0, M.subTy_gstream]) (M.subTm σ p))) := by
  dsimp only [foldStream]
  refine (M.subTm_castTy σ _ _).trans ?_
  have hL : M.subTy (M.liftI σ) (M.subTy (M.revISub Γ) (M.gstreamLine A)) =
      M.subTy (M.revISub Δ) (M.gstreamLine (M.subTy σ A)) := by
    rw [M.subTy_comp, M.liftI_revISub, ← M.subTy_comp, M.subTy_gstreamLine]
  have htr := M.subTm_transp σ (M.subTy (M.revISub Γ) (M.gstreamLine A))
    (M.castTy (by rw [M.subTy_comp, M.subI0_revISub, M.subTy_subI1_gstreamLine]) p)
    (M.castTy (by
      rw [hL, M.subTy_comp, M.subI0_revISub, M.subTy_subI1_gstreamLine,
        M.subTy_prod, M.subTy_later0, M.subTy_gstream]) (M.subTm σ p))
    ((M.castTy_heq _ _).trans (M.subTm_castTy σ _ p).symm)
  refine htr.trans ?_
  have haux : ∀ (L₁ L₂ : M.Ty false (M.extI Δ)) (hL' : L₁ = L₂)
      (a₁ : M.Tm Δ (M.subTy (M.subI0 Δ) L₁)) (a₂ : M.Tm Δ (M.subTy (M.subI0 Δ) L₂))
      (ha : HEq a₁ a₂), HEq (M.transp L₁ a₁) (M.transp L₂ a₂) := by
    rintro L₁ _ rfl a₁ _ rfl; rfl
  exact (haux _ _ hL _ _ ((M.castTy_heq _ _).trans
    ((M.castTy_heq _ _).trans (M.castTy_heq _ _)).symm)).trans (M.castTy_heq _ _).symm

/-- Stream head `hd s := s.1 : A` (first projection of `Str A = A × ▷[...] y`, line 651). -/
def hdStream {Γ : M.Ctx} (A : M.Ty false Γ) (s : M.Tm Γ (M.gstream A)) : M.Tm Γ A :=
  M.fst (M.castTy (M.gstream_eq_prod A) s)

theorem hdStream_pairProd {Γ : M.Ctx} (A : M.Ty false Γ) (a : M.Tm Γ A)
    (tl : M.Tm Γ (M.gstreamTail0 A)) :
    M.hdStream A (M.castTy (M.gstream_eq_prod A).symm (M.pairProd a tl)) = a := by
  dsimp only [hdStream]
  have h : M.castTy (M.gstream_eq_prod A)
      (M.castTy (M.gstream_eq_prod A).symm (M.pairProd a tl)) = M.pairProd a tl :=
    eq_of_heq ((M.castTy_heq _ _).trans (M.castTy_heq _ _))
  rw [h, M.fst_pairProd]

/-- Stream tail `tl s := (unfold s).2 : ▷ (Str A)` (Section 2.4, line 668). -/
def tlStream {Γ : M.Ctx} (A : M.Ty false Γ) (s : M.Tm Γ (M.gstream A)) :
    M.Tm Γ (M.later0 (M.gstream A)) :=
  M.sndProd (M.unfoldStream A s)

/-- Stream constructor `cons a s := fold (a, s) : Str A` (Section 2.4, line 671). -/
def consStream {Γ : M.Ctx} (A : M.Ty false Γ) (a : M.Tm Γ A)
    (s : M.Tm Γ (M.later0 (M.gstream A))) : M.Tm Γ (M.gstream A) :=
  M.foldStream A (M.pairProd a s)

theorem subTm_hdStream {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ)
    (s : M.Tm Γ (M.gstream A)) :
    M.subTm σ (M.hdStream A s) =
      M.hdStream (M.subTy σ A) (M.castTy (M.subTy_gstream σ A) (M.subTm σ s)) := by
  dsimp only [hdStream]
  rw [M.subTm_fst]
  have haux : ∀ {T₁ T₂ : M.Ty false (M.ext Δ (M.subTy σ A))} (hT : T₁ = T₂)
      (p₁ : M.Tm Δ (M.sigma (M.subTy σ A) T₁)) (p₂ : M.Tm Δ (M.sigma (M.subTy σ A) T₂))
      (hp : HEq p₁ p₂), M.fst p₁ = M.fst p₂ := by rintro T₁ _ rfl p₁ _ rfl; rfl
  refine haux (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp, M.subTy_gstreamTail0]) _ _ ?_
  exact (M.castTy_heq _ _).trans ((M.subTm_castTy σ _ s).trans
    ((M.castTy_heq _ _).trans (M.castTy_heq _ _)).symm)

theorem subTm_tlStream {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ)
    (s : M.Tm Γ (M.gstream A)) :
    HEq (M.subTm σ (M.tlStream A s))
      (M.tlStream (M.subTy σ A) (M.castTy (M.subTy_gstream σ A) (M.subTm σ s))) := by
  dsimp only [tlStream]
  rw [M.subTm_sndProd]
  have haux : ∀ {B₁ B₂ : M.Ty false Δ} (hB : B₁ = B₂)
      (p₁ : M.Tm Δ (M.prod (M.subTy σ A) B₁)) (p₂ : M.Tm Δ (M.prod (M.subTy σ A) B₂))
      (hp : HEq p₁ p₂), HEq (M.sndProd p₁) (M.sndProd p₂) := by rintro B₁ _ rfl p₁ _ rfl; rfl
  exact haux (by rw [M.subTy_later0, M.subTy_gstream]) _ _
    ((M.castTy_heq _ _).trans (M.subTm_unfoldStream σ A s))

theorem subTm_consStream {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) (A : M.Ty false Γ)
    (a : M.Tm Γ A) (s : M.Tm Γ (M.later0 (M.gstream A))) :
    HEq (M.subTm σ (M.consStream A a s))
      (M.consStream (M.subTy σ A) (M.subTm σ a)
        (M.castTy (by rw [M.subTy_later0, M.subTy_gstream]) (M.subTm σ s))) := by
  dsimp only [consStream]
  refine (M.subTm_foldStream σ A (M.pairProd a s)).trans ?_
  apply heq_of_eq; congr 1; apply eq_of_heq
  exact (M.castTy_heq _ _).trans ((M.subTm_pairProd σ a s).trans
    (M.pairProd_congr rfl (by rw [M.subTy_later0, M.subTy_gstream]) HEq.rfl
      (M.castTy_heq _ _).symm))

end GcttCwF

end Papers.arxiv_1606_05223
