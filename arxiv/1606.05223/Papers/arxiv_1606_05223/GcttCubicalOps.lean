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

public import Papers.arxiv_1606_05223.GcttCwF

/-!
# Derived Cubical Operations in Any `GcttCwF` Model

This module derives the Kan-composition-based cubical operations in any `GcttCwF` model
(Birkedal et al., *Guarded Cubical Type Theory: Path Equality for Guarded Recursion*,
`arXiv:1606.05223`, Section 2.1, lines 374–416; Section 2.4, line 767):

- Transport `transp^i A a := comp^i A [0_𝔽 ↦ []] a : A[1/i]` (line 376) and its substitution
  stability `subTm_transp`.
- Path transitivity `transitivity p q := ⟨i⟩ comp^j A [(i=0) ↦ a, (i=1) ↦ q j] (p i)` (line 414).
- Kan filling `fill^i A a₀ := comp^j A[i ∧ j] [(i=0) ↦ a₀] a₀ : A` with strict endpoint laws
  `fill_zero` (`(fill A a₀)[0/i] ≍ a₀`) and `fill_one` (`(fill A a₀)[1/i] ≍ transp A a₀`).
- Round-trip transport inversion path `transp_inv_path`, showing that
  `transp^i A[¬i] (transp^j A[j] a)` is path equal to `a` (used in Proposition
  `prop:Y-is-fixed-point-combinator`, line 767).

## Main definitions

- `GcttCwF.transp`, `GcttCwF.transitivity`, `GcttCwF.fill`, `GcttCwF.revISub`,
  `GcttCwF.transp_inv_path`.

## Main results

- `GcttCwF.subTm_transp`: substitution stability of transport.
- `GcttCwF.fill_zero`, `GcttCwF.fill_one`: endpoint laws for Kan filling.
-/

public section

namespace Papers.arxiv_1606_05223

universe u_c u_s u_t u_m u_i u_f u_d

namespace GcttCwF

variable (M : GcttCwF.{u_c, u_s, u_t, u_m, u_i, u_f, u_d})

/-! ### Reusable Face and Composition Helpers -/

/-- Whenever `0_𝔽 = 1_𝔽` in context `Δ`, any two terms of the same type in `Δ` are equal. -/
theorem eq_of_f0_eq_f1 {ℓ : Bool} {Δ : M.Ctx} (h01 : M.f0 Δ = M.f1 Δ) {A : M.Ty ℓ Δ}
    (t₁ t₂ : M.Tm Δ A) : t₁ = t₂ := by
  let hlift : M.Sub Δ (M.extF Δ (M.f0 Δ)) := M.liftToF (M.idSub Δ) (by rw [M.subF_id]; exact h01)
  have heq := M.emptySys_uniq (M.subTm (M.wkF Δ (M.f0 Δ)) t₁) (M.subTm (M.wkF Δ (M.f0 Δ)) t₂)
  have hcancel : ∀ x : M.Tm Δ A, HEq (M.subTm hlift (M.subTm (M.wkF Δ (M.f0 Δ)) x)) x := fun x ↦
    (M.subTm_comp _ _ x).trans (by rw [M.liftToF_wkF]; exact M.subTm_id x)
  exact eq_of_heq ((hcancel t₁).symm.trans
    ((heq_of_eq (congrArg (M.subTm hlift) heq)).trans (hcancel t₂)))

/-- In context `Γ, i : 𝕀, j : 𝕀`, the face `(i = 0) ∧ (i = 1)` is `0_𝔽`, so any two terms on a
context where both `(i = 0) = 1_𝔽` and `(i = 1) = 1_𝔽` are equal. -/
theorem heq_on_eq0_eq1_overlap {ℓ : Bool} {Γ Δ : M.Ctx} (σ : M.Sub Δ (M.extI Γ))
    (h₁ : M.subF σ (M.eq0 (M.varI Γ)) = M.f1 Δ)
    (h₂ : M.subF σ (M.eq1 (M.varI Γ)) = M.f1 Δ)
    {A₁ A₂ : M.Ty ℓ Δ} (hA : A₁ = A₂) (t₁ : M.Tm Δ A₁) (t₂ : M.Tm Δ A₂) :
    HEq t₁ t₂ := by
  subst hA
  have h01 : M.f0 Δ = M.f1 Δ := by
    have hi := M.fInf_eq0_eq1 (M.subI σ (M.varI Γ))
    rw [← M.subF_eq0, ← M.subF_eq1, h₁, h₂, M.fInf_f1] at hi
    exact hi.symm
  exact heq_of_eq (M.eq_of_f0_eq_f1 h01 t₁ t₂)

/-- Evaluating a Kan composition `comp φ A u a₀ ha₀` along any substitution `σ : Δ → Γ` on which
`φ` evaluates to `1_𝔽` yields `u` evaluated at `⟨liftToF σ h, 1⟩`. -/
theorem subTm_comp_of_face_true {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    (φ : M.FTm Γ) (hφ : M.subF σ φ = M.f1 Δ) (A : M.Ty ℓ (M.extI Γ)) (u a₀ ha₀) :
    HEq (M.subTm σ (M.comp φ A u a₀ ha₀))
      (M.subTm (M.compSub (M.liftToF σ hφ) (M.subI1 (M.extF Γ φ))) u) := by
  let l := M.liftToF σ hφ
  have hfac : σ = M.compSub l (M.wkF Γ φ) := (M.liftToF_wkF σ hφ).symm
  refine (M.subTm_congr hfac rfl).trans ((M.subTm_comp l (M.wkF Γ φ) _).symm.trans ?_)
  have hcf := M.comp_face φ A u a₀ ha₀
  have hty : M.subTy (M.wkF Γ φ) (M.subTy (M.subI1 Γ) A) =
      M.subTy (M.subI1 (M.extF Γ φ)) (M.subTy (M.liftI (M.wkF Γ φ)) A) := by
    rw [M.subTy_comp, M.subTy_comp]; congr 1
    rw [M.compSub_extISub, M.compSub_extISub, M.compSub_id, ← M.compSub_assoc,
      M.extISub_wkI, M.id_compSub, M.subI_i1, M.subI_extISub_varI]
  exact (M.subTm_congr_heq hty rfl hcf).trans (M.subTm_comp l (M.subI1 (M.extF Γ φ)) u)

/-- Auxiliary equality of context morphisms `extF Γ φ → extI (extF Γ φ) → extI Γ` at `0` and `1`. -/
theorem compSub_wkF_subI0 (Γ : M.Ctx) (φ : M.FTm Γ) :
    M.compSub (M.wkF Γ φ) (M.subI0 Γ) = M.compSub (M.subI0 (M.extF Γ φ)) (M.liftI (M.wkF Γ φ)) := by
  rw [M.compSub_extISub, M.compSub_extISub, M.compSub_id, ← M.compSub_assoc,
    M.extISub_wkI, M.id_compSub, M.subI_i0, M.subI_extISub_varI]

theorem compSub_wkF_subI1 (Γ : M.Ctx) (φ : M.FTm Γ) :
    M.compSub (M.wkF Γ φ) (M.subI1 Γ) = M.compSub (M.subI1 (M.extF Γ φ)) (M.liftI (M.wkF Γ φ)) := by
  rw [M.compSub_extISub, M.compSub_extISub, M.compSub_id, ← M.compSub_assoc,
    M.extISub_wkI, M.id_compSub, M.subI_i1, M.subI_extISub_varI]

/-! ### Transport (`transp`, Section 2.1, line 376) -/

/-- Empty tube over `Γ, 0_𝔽, i : 𝕀` used in `transp`. -/
private def emptyTube {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI Γ)) :
    M.Tm (M.extI (M.extF Γ (M.f0 Γ))) (M.subTy (M.liftI (M.wkF Γ (M.f0 Γ))) A) :=
  let liftF0 : M.Sub (M.extI (M.extF Γ (M.f0 Γ)))
      (M.extF (M.extI (M.extF Γ (M.f0 Γ))) (M.f0 _)) :=
    M.liftToF (M.idSub _) (by
      rw [M.subF_id]
      have h1 := M.subF_wkF Γ (M.f0 Γ)
      rw [M.subF_f0] at h1
      have h2 := congrArg (M.subF (M.wkI (M.extF Γ (M.f0 Γ)))) h1
      rw [M.subF_f0, M.subF_f1] at h2
      exact h2)
  M.castTy (by rw [M.subTy_comp, M.liftToF_wkF, M.subTy_id])
    (M.subTm liftF0 (M.emptySys (M.subTy (M.wkF _ (M.f0 _))
      (M.subTy (M.liftI (M.wkF Γ (M.f0 Γ))) A))))

/-- Transport along a line of types `Γ, i : 𝕀 ⊢ A`:
`transp^i A a := comp^i A [0_𝔽 ↦ []] a : A[1/i]` (Section 2.1, line 376). -/
def transp {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI Γ))
    (a : M.Tm Γ (M.subTy (M.subI0 Γ) A)) : M.Tm Γ (M.subTy (M.subI1 Γ) A) :=
  M.comp (M.f0 Γ) A (M.emptyTube A) a (by
    have h1 : M.subTy (M.wkF Γ (M.f0 Γ)) (M.subTy (M.subI0 Γ) A) =
        M.subTy (M.subI0 (M.extF Γ (M.f0 Γ))) (M.subTy (M.liftI (M.wkF Γ (M.f0 Γ))) A) := by
      rw [M.subTy_comp, M.subTy_comp, M.compSub_wkF_subI0]
    exact (M.castTy_heq h1 _).symm.trans
      (heq_of_eq (M.emptySys_uniq (M.castTy h1 (M.subTm (M.wkF Γ (M.f0 Γ)) a)) _)))

/-- Substitution stability of `transp`. -/
theorem subTm_transp {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    (A : M.Ty ℓ (M.extI Γ)) (a : M.Tm Γ (M.subTy (M.subI0 Γ) A))
    (a' : M.Tm Δ (M.subTy (M.subI0 Δ) (M.subTy (M.liftI σ) A)))
    (ha' : HEq a' (M.subTm σ a)) :
    HEq (M.subTm σ (M.transp A a)) (M.transp (M.subTy (M.liftI σ) A) a') := by
  have hf0 : M.subF σ (M.f0 Γ) = M.f0 Δ := M.subF_f0 σ
  have haux : ∀ (φ : M.FTm Δ) (hφ : φ = M.f0 Δ)
      (u₁ : M.Tm (M.extI (M.extF Δ φ)) (M.subTy (M.liftI (M.wkF Δ φ)) (M.subTy (M.liftI σ) A)))
      (u₂ : M.Tm (M.extI (M.extF Δ (M.f0 Δ)))
        (M.subTy (M.liftI (M.wkF Δ (M.f0 Δ))) (M.subTy (M.liftI σ) A)))
      (h₁ h₂),
      M.comp φ (M.subTy (M.liftI σ) A) u₁ a' h₁ =
        M.comp (M.f0 Δ) (M.subTy (M.liftI σ) A) u₂ a' h₂ := by
    rintro _ rfl u₁ u₂ h₁ h₂
    have h01 : M.f0 (M.extI (M.extF Δ (M.f0 Δ))) = M.f1 (M.extI (M.extF Δ (M.f0 Δ))) := by
      have h1 := M.subF_wkF Δ (M.f0 Δ)
      rw [M.subF_f0] at h1
      have h2 := congrArg (M.subF (M.wkI (M.extF Δ (M.f0 Δ)))) h1
      rwa [M.subF_f0, M.subF_f1] at h2
    have hu : u₁ = u₂ := M.eq_of_f0_eq_f1 h01 u₁ u₂
    subst hu; rfl
  let liftSub0 : M.Sub (M.extI (M.extF Δ (M.subF σ (M.f0 Γ)))) (M.extI (M.extF Γ (M.f0 Γ))) :=
    M.extISub (M.compSub (M.wkI (M.extF Δ (M.subF σ (M.f0 Γ))))
      (M.liftToF (M.compSub (M.wkF Δ (M.subF σ (M.f0 Γ))) σ)
        (by rw [← M.subF_comp, M.subF_wkF]))) (M.varI _)
  have htyU : M.subTy liftSub0 (M.subTy (M.liftI (M.wkF Γ (M.f0 Γ))) A) =
      M.subTy (M.liftI (M.wkF Δ (M.subF σ (M.f0 Γ)))) (M.subTy (M.liftI σ) A) := by
    rw [M.subTy_comp, M.subTy_comp]; congr 1
    dsimp only [liftSub0]
    have hL : M.compSub (M.extISub (M.compSub (M.wkI (M.extF Δ (M.subF σ (M.f0 Γ))))
        (M.liftToF (M.compSub (M.wkF Δ (M.subF σ (M.f0 Γ))) σ)
          (by rw [← M.subF_comp, M.subF_wkF]))) (M.varI _)) (M.liftI (M.wkF Γ (M.f0 Γ))) =
        M.extISub (M.compSub (M.compSub (M.wkI (M.extF Δ (M.subF σ (M.f0 Γ))))
          (M.wkF Δ (M.subF σ (M.f0 Γ)))) σ) (M.varI _) := by
      rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.compSub_assoc, M.liftToF_wkF,
        M.subI_extISub_varI, M.compSub_assoc]
    have hR : M.compSub (M.liftI (M.wkF Δ (M.subF σ (M.f0 Γ)))) (M.liftI σ) =
        M.extISub (M.compSub (M.compSub (M.wkI (M.extF Δ (M.subF σ (M.f0 Γ))))
          (M.wkF Δ (M.subF σ (M.f0 Γ)))) σ) (M.varI _) := by
      rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.subI_extISub_varI]
    exact hL.trans hR.symm
  let u' := M.castTy htyU (M.subTm liftSub0 (M.emptyTube A))
  have hcompat : HEq (M.subTm (M.wkF Δ (M.subF σ (M.f0 Γ))) a')
      (M.subTm (M.subI0 (M.extF Δ (M.subF σ (M.f0 Γ)))) u') := by
    have haux2 : ∀ (φ : M.FTm Δ) (hφ : φ = M.f0 Δ)
        (x : M.Tm (M.extF Δ φ) (M.subTy (M.wkF Δ φ) (M.subTy (M.subI0 Δ) (M.subTy (M.liftI σ) A))))
        (y : M.Tm (M.extF Δ φ)
          (M.subTy (M.subI0 (M.extF Δ φ)) (M.subTy (M.liftI (M.wkF Δ φ)) (M.subTy (M.liftI σ) A)))),
        HEq x y := by
      rintro _ rfl x y
      have hty : M.subTy (M.wkF Δ (M.f0 Δ)) (M.subTy (M.subI0 Δ) (M.subTy (M.liftI σ) A)) =
          M.subTy (M.subI0 (M.extF Δ (M.f0 Δ)))
            (M.subTy (M.liftI (M.wkF Δ (M.f0 Δ))) (M.subTy (M.liftI σ) A)) := by
        rw [M.subTy_comp, M.compSub_wkF_subI0, ← M.subTy_comp]
      exact (M.castTy_heq hty x).symm.trans (heq_of_eq (M.emptySys_uniq (M.castTy hty x) y))
    exact haux2 (M.subF σ (M.f0 Γ)) hf0 _ _
  refine (M.comp_sub σ (M.f0 Γ) A (M.emptyTube A) a _ u' (M.castTy_heq htyU _) a' ha' hcompat).trans
    ?_
  exact heq_of_eq (haux (M.subF σ (M.f0 Γ)) hf0 u' (M.emptyTube _) hcompat _)

/-! ### Path Transitivity (Section 2.1, line 414) -/

/-- Helper constructing a tube on `Γ, i : 𝕀, (i=0) ∨ (i=1), j : 𝕀` from two branches `u1` (on
`i = 0`) and `u2` (on `i = 1`) for a type `A` over `Γ, i : 𝕀, j : 𝕀`. -/
def bdryTube {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI (M.extI Γ)))
    (u1 : M.Tm (M.extF (M.extI (M.extI Γ)) (M.subF (M.wkI (M.extI Γ)) (M.eq0 (M.varI Γ))))
      (M.subTy (M.wkF _ _) A))
    (u2 : M.Tm (M.extF (M.extI (M.extI Γ)) (M.subF (M.wkI (M.extI Γ)) (M.eq1 (M.varI Γ))))
      (M.subTy (M.wkF _ _) A)) :
    M.Tm (M.extI (M.extF (M.extI Γ) (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ)))))
      (M.subTy (M.liftI (M.wkF (M.extI Γ) (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))))) A) :=
  let Γi := M.extI Γ
  let Γij := M.extI Γi
  let φ0 := M.eq0 (M.varI Γ)
  let φ1 := M.eq1 (M.varI Γ)
  let φ := M.fSup φ0 φ1
  let φ0j := M.subF (M.wkI Γi) φ0
  let φ1j := M.subF (M.wkI Γi) φ1
  let hagree : ∀ {Δ} (σ : M.Sub Δ Γij) (h₁ : M.subF σ φ0j = M.f1 Δ)
      (h₂ : M.subF σ φ1j = M.f1 Δ),
      HEq (M.subTm (M.liftToF σ h₁) u1) (M.subTm (M.liftToF σ h₂) u2) := fun {Δ} σ h₁ h₂ ↦
    M.heq_on_eq0_eq1_overlap (M.compSub σ (M.wkI Γi))
      (by rwa [← M.subF_comp]) (by rwa [← M.subF_comp])
      (by rw [M.subTy_comp, M.liftToF_wkF, M.subTy_comp, M.liftToF_wkF]) _ _
  let sys := M.sysTwo φ0j φ1j A u1 u2 hagree
  let toSys : M.Sub (M.extI (M.extF Γi φ)) (M.extF Γij (M.fSup φ0j φ1j)) :=
    M.liftToF (M.liftI (M.wkF Γi φ)) (by
      dsimp only [φ0j, φ1j]
      rw [M.subF_fSup, M.subF_comp, M.subF_comp, M.extISub_wkI, ← M.subF_fSup,
        ← M.subF_comp, M.subF_wkF, M.subF_f1])
  M.castTy (by rw [M.subTy_comp, M.liftToF_wkF]) (M.subTm toSys sys)

/-- Left (`i = 0`) evaluation of `bdryTube`. -/
theorem subTm_bdryTube_left {ℓ : Bool} {Γ Δ : M.Ctx} (A : M.Ty ℓ (M.extI (M.extI Γ)))
    (u1 u2) (σ : M.Sub Δ (M.extI Γ)) (r : M.ITm Δ)
    (h₁ : M.subF σ (M.eq0 (M.varI Γ)) = M.f1 Δ)
    (hsup : M.subF σ (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))) = M.f1 Δ) :
    HEq (M.subTm (M.extISub (M.liftToF σ hsup) r) (M.bdryTube A u1 u2))
      (M.subTm (M.liftToF (M.extISub σ r) (by rw [M.subF_comp, M.extISub_wkI]; exact h₁)) u1) := by
  dsimp only [bdryTube]
  refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans ?_)
  let φ0j := M.subF (M.wkI (M.extI Γ)) (M.eq0 (M.varI Γ))
  let φ1j := M.subF (M.wkI (M.extI Γ)) (M.eq1 (M.varI Γ))
  have hsupj : M.subF (M.extISub σ r) (M.fSup φ0j φ1j) = M.f1 Δ := by
    dsimp only [φ0j, φ1j]
    rw [M.subF_fSup, M.subF_comp, M.subF_comp, M.extISub_wkI, h₁, M.fSup_f1]
  have hρ_eq : M.compSub (M.extISub (M.liftToF σ hsup) r)
      (M.liftToF (M.liftI (M.wkF (M.extI Γ) (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ)))))
        (by
          rw [M.subF_fSup, M.subF_comp, M.subF_comp, M.extISub_wkI, ← M.subF_fSup,
            ← M.subF_comp, M.subF_wkF, M.subF_f1])) =
      M.liftToF (M.extISub σ r) hsupj := by
    apply M.liftToF_uniq
    rw [M.compSub_assoc, M.liftToF_wkF, M.liftToF_wkF, M.compSub_extISub,
      ← M.compSub_assoc, M.extISub_wkI, M.liftToF_wkF, M.subI_extISub_varI]
  refine (M.subTm_congr hρ_eq rfl).trans ?_
  exact M.sysTwo_left φ0j φ1j A u1 u2 _ (M.extISub σ r)
    (by rw [M.subF_comp, M.extISub_wkI]; exact h₁) hsupj

/-- Right (`i = 1`) evaluation of `bdryTube`. -/
theorem subTm_bdryTube_right {ℓ : Bool} {Γ Δ : M.Ctx} (A : M.Ty ℓ (M.extI (M.extI Γ)))
    (u1 u2) (σ : M.Sub Δ (M.extI Γ)) (r : M.ITm Δ)
    (h₂ : M.subF σ (M.eq1 (M.varI Γ)) = M.f1 Δ)
    (hsup : M.subF σ (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))) = M.f1 Δ) :
    HEq (M.subTm (M.extISub (M.liftToF σ hsup) r) (M.bdryTube A u1 u2))
      (M.subTm (M.liftToF (M.extISub σ r) (by rw [M.subF_comp, M.extISub_wkI]; exact h₂)) u2) := by
  dsimp only [bdryTube]
  refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans ?_)
  let φ0j := M.subF (M.wkI (M.extI Γ)) (M.eq0 (M.varI Γ))
  let φ1j := M.subF (M.wkI (M.extI Γ)) (M.eq1 (M.varI Γ))
  have hsupj : M.subF (M.extISub σ r) (M.fSup φ0j φ1j) = M.f1 Δ := by
    dsimp only [φ0j, φ1j]
    rw [M.subF_fSup, M.subF_comp, M.subF_comp, M.extISub_wkI, h₂, M.fSup_comm, M.fSup_f1]
  have hρ_eq : M.compSub (M.extISub (M.liftToF σ hsup) r)
      (M.liftToF (M.liftI (M.wkF (M.extI Γ) (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ)))))
        (by
          rw [M.subF_fSup, M.subF_comp, M.subF_comp, M.extISub_wkI, ← M.subF_fSup,
            ← M.subF_comp, M.subF_wkF, M.subF_f1])) =
      M.liftToF (M.extISub σ r) hsupj := by
    apply M.liftToF_uniq
    rw [M.compSub_assoc, M.liftToF_wkF, M.liftToF_wkF, M.compSub_extISub,
      ← M.compSub_assoc, M.extISub_wkI, M.liftToF_wkF, M.subI_extISub_varI]
  refine (M.subTm_congr hρ_eq rfl).trans ?_
  exact M.sysTwo_right φ0j φ1j A u1 u2 _ (M.extISub σ r)
    (by rw [M.subF_comp, M.extISub_wkI]; exact h₂) hsupj

/-- Helper establishing base compatibility `a₀|φ ≍ u[0/j]` for a `bdryTube` by checking the two
faces `i = 0` and `i = 1` separately. -/
theorem bdryTube_base_compat {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI (M.extI Γ)))
    (u1 u2) (a₀ : M.Tm (M.extI Γ) (M.subTy (M.subI0 (M.extI Γ)) A))
    (hL : ∀ {Δ} (σ : M.Sub Δ (M.extI Γ)) (h₁ : M.subF σ (M.eq0 (M.varI Γ)) = M.f1 Δ),
      HEq (M.subTm σ a₀)
        (M.subTm (M.liftToF (M.extISub σ (M.i0 Δ)) (by rw [M.subF_comp, M.extISub_wkI]; exact h₁))
          u1))
    (hR : ∀ {Δ} (σ : M.Sub Δ (M.extI Γ)) (h₂ : M.subF σ (M.eq1 (M.varI Γ)) = M.f1 Δ),
      HEq (M.subTm σ a₀)
        (M.subTm (M.liftToF (M.extISub σ (M.i0 Δ)) (by rw [M.subF_comp, M.extISub_wkI]; exact h₂))
          u2)) :
    HEq (M.subTm (M.wkF (M.extI Γ) (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ)))) a₀)
      (M.subTm (M.subI0 _) (M.bdryTube A u1 u2)) := by
  let φ0 := M.eq0 (M.varI Γ)
  let φ1 := M.eq1 (M.varI Γ)
  let φ := M.fSup φ0 φ1
  have hty : M.subTy (M.subI0 (M.extF (M.extI Γ) φ)) (M.subTy (M.liftI (M.wkF (M.extI Γ) φ)) A) =
      M.subTy (M.wkF (M.extI Γ) φ) (M.subTy (M.subI0 (M.extI Γ)) A) := by
    rw [M.subTy_comp, M.subTy_comp, M.compSub_wkF_subI0]
  suffices hsuff : M.subTm (M.wkF (M.extI Γ) φ) a₀ =
      M.castTy hty (M.subTm (M.subI0 _) (M.bdryTube A u1 u2)) from
    (heq_of_eq hsuff).trans (M.castTy_heq hty _)
  apply M.sysTwo_ext φ0 φ1 (M.subTy (M.subI0 (M.extI Γ)) A)
  · intro Δ σ h₁ hsup
    apply eq_of_heq
    have h1 : HEq (M.subTm (M.liftToF σ hsup) (M.subTm (M.wkF (M.extI Γ) φ) a₀)) (M.subTm σ a₀) :=
      (M.subTm_comp _ _ a₀).trans (by rw [M.liftToF_wkF])
    have hcomp : M.compSub (M.liftToF σ hsup) (M.subI0 (M.extF (M.extI Γ) φ)) =
        M.extISub (M.liftToF σ hsup) (M.i0 Δ) := by
      rw [M.compSub_extISub, M.compSub_id, M.subI_i0]
    have h2 : HEq (M.subTm (M.liftToF σ hsup)
        (M.castTy hty (M.subTm (M.subI0 _) (M.bdryTube A u1 u2))))
        (M.subTm (M.liftToF (M.extISub σ (M.i0 Δ)) (by rw [M.subF_comp, M.extISub_wkI]; exact h₁))
          u1) :=
      (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans
        ((M.subTm_congr hcomp rfl).trans (M.subTm_bdryTube_left A u1 u2 σ (M.i0 Δ) h₁ hsup)))
    exact h1.trans ((hL σ h₁).trans h2.symm)
  · intro Δ σ h₂ hsup
    apply eq_of_heq
    have h1 : HEq (M.subTm (M.liftToF σ hsup) (M.subTm (M.wkF (M.extI Γ) φ) a₀)) (M.subTm σ a₀) :=
      (M.subTm_comp _ _ a₀).trans (by rw [M.liftToF_wkF])
    have hcomp : M.compSub (M.liftToF σ hsup) (M.subI0 (M.extF (M.extI Γ) φ)) =
        M.extISub (M.liftToF σ hsup) (M.i0 Δ) := by
      rw [M.compSub_extISub, M.compSub_id, M.subI_i0]
    have h2 : HEq (M.subTm (M.liftToF σ hsup)
        (M.castTy hty (M.subTm (M.subI0 _) (M.bdryTube A u1 u2))))
        (M.subTm (M.liftToF (M.extISub σ (M.i0 Δ)) (by rw [M.subF_comp, M.extISub_wkI]; exact h₂))
          u2) :=
      (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans
        ((M.subTm_congr hcomp rfl).trans (M.subTm_bdryTube_right A u1 u2 σ (M.i0 Δ) h₂ hsup)))
    exact h1.trans ((hR σ h₂).trans h2.symm)

/-- Endpoint evaluation of a `bdryTube` Kan composition at `i = 0`. -/
theorem comp_bdryTube_zero {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI (M.extI Γ)))
    (u1 u2 a₀ ha₀) :
    HEq (M.subTm (M.subI0 Γ)
        (M.comp (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))) A (M.bdryTube A u1 u2) a₀ ha₀))
      (M.subTm (M.liftToF (M.extISub (M.subI0 Γ) (M.i1 Γ))
        (by rw [M.subF_comp, M.extISub_wkI, M.subF_eq0, M.subI_subI0_varI, M.eq0_i0])) u1) := by
  have h0 : M.subF (M.subI0 Γ) (M.eq0 (M.varI Γ)) = M.f1 Γ := by
    rw [M.subF_eq0, M.subI_subI0_varI, M.eq0_i0]
  have h0sup : M.subF (M.subI0 Γ) (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))) = M.f1 Γ := by
    rw [M.subF_fSup, h0, M.fSup_f1]
  refine (M.subTm_comp_of_face_true (M.subI0 Γ) _ h0sup A (M.bdryTube A u1 u2) a₀ ha₀).trans ?_
  have hcomp : M.compSub (M.liftToF (M.subI0 Γ) h0sup) (M.subI1 _) =
      M.extISub (M.liftToF (M.subI0 Γ) h0sup) (M.i1 Γ) := by
    rw [M.compSub_extISub, M.compSub_id, M.subI_i1]
  exact (M.subTm_congr hcomp rfl).trans
    (M.subTm_bdryTube_left A u1 u2 (M.subI0 Γ) (M.i1 Γ) h0 h0sup)

/-- Endpoint evaluation of a `bdryTube` Kan composition at `i = 1`. -/
theorem comp_bdryTube_one {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI (M.extI Γ)))
    (u1 u2 a₀ ha₀) :
    HEq (M.subTm (M.subI1 Γ)
        (M.comp (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))) A (M.bdryTube A u1 u2) a₀ ha₀))
      (M.subTm (M.liftToF (M.extISub (M.subI1 Γ) (M.i1 Γ))
        (by rw [M.subF_comp, M.extISub_wkI, M.subF_eq1, M.subI_subI1_varI, M.eq1_i1])) u2) := by
  have h1 : M.subF (M.subI1 Γ) (M.eq1 (M.varI Γ)) = M.f1 Γ := by
    rw [M.subF_eq1, M.subI_subI1_varI, M.eq1_i1]
  have h1sup : M.subF (M.subI1 Γ) (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))) = M.f1 Γ := by
    rw [M.subF_fSup, h1, M.fSup_comm, M.fSup_f1]
  refine (M.subTm_comp_of_face_true (M.subI1 Γ) _ h1sup A (M.bdryTube A u1 u2) a₀ ha₀).trans ?_
  have hcomp : M.compSub (M.liftToF (M.subI1 Γ) h1sup) (M.subI1 _) =
      M.extISub (M.liftToF (M.subI1 Γ) h1sup) (M.i1 Γ) := by
    rw [M.compSub_extISub, M.compSub_id, M.subI_i1]
  exact (M.subTm_congr hcomp rfl).trans
    (M.subTm_bdryTube_right A u1 u2 (M.subI1 Γ) (M.i1 Γ) h1 h1sup)

/-- Path transitivity `transitivity p q := ⟨i⟩ comp^j A [(i=0) ↦ a, (i=1) ↦ q j] (p i)`
(Section 2.1, line 414). -/
def transitivity {ℓ : Bool} {Γ : M.Ctx} {A : M.Ty ℓ Γ} {a b c : M.Tm Γ A}
    (p : M.Tm Γ (M.path A a b)) (q : M.Tm Γ (M.path A b c)) : M.Tm Γ (M.path A a c) :=
  let Γi := M.extI Γ
  let Γij := M.extI Γi
  let Ai := M.subTy (M.wkI Γ) A
  let Aij := M.subTy (M.wkI Γi) Ai
  let φ0j := M.subF (M.wkI Γi) (M.eq0 (M.varI Γ))
  let φ1j := M.subF (M.wkI Γi) (M.eq1 (M.varI Γ))
  let u1 : M.Tm (M.extF Γij φ0j) (M.subTy (M.wkF Γij φ0j) Aij) :=
    M.castTy (by dsimp only [Aij, Ai]; rw [M.subTy_comp, M.subTy_comp, M.compSub_assoc])
      (M.subTm (M.compSub (M.wkF Γij φ0j) (M.compSub (M.wkI Γi) (M.wkI Γ))) a)
  let u2 : M.Tm (M.extF Γij φ1j) (M.subTy (M.wkF Γij φ1j) Aij) :=
    M.castTy (by dsimp only [Aij, Ai]; rw [M.subTy_comp, M.subTy_comp, M.compSub_assoc])
      (M.papp (M.castTy (M.subTy_path _ A b c)
          (M.subTm (M.compSub (M.wkF Γij φ1j) (M.compSub (M.wkI Γi) (M.wkI Γ))) q))
        (M.subI (M.wkF Γij φ1j) (M.varI Γi)))
  let a₀ : M.Tm Γi (M.subTy (M.subI0 Γi) Aij) :=
    M.castTy (by rw [M.subTy_comp, M.subI0_wkI, M.subTy_id])
      (M.papp (M.castTy (M.subTy_path (M.wkI Γ) A a b) (M.subTm (M.wkI Γ) p)) (M.varI Γ))
  let ha₀ := M.bdryTube_base_compat Aij u1 u2 a₀
    (fun {Δ} σ h₁ ↦ by
      have hi0 : M.subI σ (M.varI Γ) = M.i0 Δ := M.eq0_eq_f1 _ (by rwa [← M.subF_eq0])
      refine (M.subTm_castTy _ _ _).trans ?_
      rw [M.subTm_papp, hi0, M.papp_i0]
      refine (M.subTm_comp _ _ a).trans ?_
      refine ((M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ a).trans ?_)).symm
      rw [← M.compSub_assoc, M.liftToF_wkF, ← M.compSub_assoc, M.extISub_wkI])
    (fun {Δ} σ h₂ ↦ by
      have hi1 : M.subI σ (M.varI Γ) = M.i1 Δ := M.eq1_eq_f1 _ (by rwa [← M.subF_eq1])
      refine (M.subTm_castTy _ _ _).trans ?_
      rw [M.subTm_papp, hi1, M.papp_i1]
      refine (M.subTm_comp _ _ b).trans ?_
      refine ((M.subTm_castTy _ _ _).trans ?_).symm
      rw [M.subTm_papp, M.subI_comp, M.liftToF_wkF, M.subI_extISub_varI, M.papp_i0]
      refine (M.subTm_comp _ _ b).trans ?_
      rw [← M.compSub_assoc, M.liftToF_wkF, ← M.compSub_assoc, M.extISub_wkI])
  M.plamEq
    (M.castTy (by rw [M.subTy_comp, M.subI1_wkI, M.subTy_id])
      (M.comp (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))) Aij (M.bdryTube Aij u1 u2) a₀ ha₀))
    (by
      refine (M.subTm_castTy _ _ _).trans ((M.comp_bdryTube_zero Aij u1 u2 a₀ ha₀).trans ?_)
      refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ a).trans ?_)
      rw [← M.compSub_assoc, M.liftToF_wkF, ← M.compSub_assoc, M.extISub_wkI, M.subI0_wkI]
      exact M.subTm_id a)
    (by
      refine (M.subTm_castTy _ _ _).trans ((M.comp_bdryTube_one Aij u1 u2 a₀ ha₀).trans ?_)
      refine (M.subTm_castTy _ _ _).trans ?_
      rw [M.subTm_papp, M.subI_comp, M.liftToF_wkF, M.subI_extISub_varI, M.papp_i1]
      refine (M.subTm_comp _ _ c).trans ?_
      rw [← M.compSub_assoc, M.liftToF_wkF, ← M.compSub_assoc, M.extISub_wkI, M.subI1_wkI]
      exact M.subTm_id c)

/-! ### Kan Filling and Round-Trip Transport Inversion -/

/-- Kan filling `fill^i A a₀ := comp^j A[i ∧ j] [(i = 0) ↦ a₀] a₀ : A` over `Γ, i : 𝕀`. -/
def fill {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI Γ))
    (a₀ : M.Tm Γ (M.subTy (M.subI0 Γ) A)) : M.Tm (M.extI Γ) A :=
  let Γi := M.extI Γ
  let Γij := M.extI Γi
  let φ := M.eq0 (M.varI Γ)
  let Γφ := M.extF Γi φ
  let Γφj := M.extI Γφ
  let conjSub : M.Sub Γij Γi :=
    M.extISub (M.compSub (M.wkI Γi) (M.wkI Γ))
      (M.iInf (M.subI (M.wkI Γi) (M.varI Γ)) (M.varI Γi))
  let A_conj : M.Ty ℓ Γij := M.subTy conjSub A
  have h0_conj : M.compSub (M.subI0 Γi) conjSub = M.compSub (M.wkI Γ) (M.subI0 Γ) := by
    dsimp only [conjSub]
    rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.id_compSub,
      M.subI_iInf, M.subI_comp, M.extISub_wkI, M.subI_extISub_varI, M.iInf_r_i0,
      M.compSub_extISub, M.compSub_id, M.subI_i0]
  have h1_conj : M.compSub (M.subI1 Γi) conjSub = M.idSub Γi := by
    dsimp only [conjSub]
    rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.id_compSub,
      M.subI_iInf, M.subI_comp, M.extISub_wkI, M.subI_id, M.subI_extISub_varI, M.iInf_r_i1]
    have heta := M.extISub_eta (M.idSub Γi)
    rwa [M.id_compSub, M.subI_id] at heta
  have hφ_conj : M.compSub (M.liftI (M.wkF Γi φ)) conjSub =
      M.compSub (M.compSub (M.wkI Γφ) (M.compSub (M.wkF Γi φ) (M.wkI Γ))) (M.subI0 Γ) := by
    dsimp only [conjSub]
    rw [M.compSub_extISub, M.compSub_extISub, M.compSub_id, M.subI_i0, ← M.compSub_assoc,
      M.extISub_wkI, M.compSub_assoc, M.subI_iInf, M.subI_comp, M.extISub_wkI]
    have hi0 : M.subI (M.compSub (M.wkI Γφ) (M.wkF Γi φ)) (M.varI Γ) = M.i0 Γφj := by
      apply M.eq0_eq_f1
      rw [← M.subF_eq0, ← M.subF_comp, M.subF_wkF, M.subF_f1]
    rw [hi0, M.iInf_i0]
  let u : M.Tm Γφj (M.subTy (M.liftI (M.wkF Γi φ)) A_conj) :=
    M.castTy (by dsimp only [A_conj]; rw [M.subTy_comp, M.subTy_comp, hφ_conj])
      (M.subTm (M.compSub (M.wkI Γφ) (M.compSub (M.wkF Γi φ) (M.wkI Γ))) a₀)
  let b₀ : M.Tm Γi (M.subTy (M.subI0 Γi) A_conj) :=
    M.castTy (by dsimp only [A_conj]; rw [M.subTy_comp, M.subTy_comp, h0_conj])
      (M.subTm (M.wkI Γ) a₀)
  have hb₀ : HEq (M.subTm (M.wkF Γi φ) b₀) (M.subTm (M.subI0 Γφ) u) := by
    refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ a₀).trans ?_)
    refine ((M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ a₀).trans ?_)).symm
    rw [← M.compSub_assoc, M.subI0_wkI, M.id_compSub]
  M.castTy (by dsimp only [A_conj]; rw [M.subTy_comp, h1_conj, M.subTy_id])
    (M.comp φ A_conj u b₀ hb₀)

theorem fill_zero {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI Γ))
    (a₀ : M.Tm Γ (M.subTy (M.subI0 Γ) A)) :
    HEq (M.subTm (M.subI0 Γ) (M.fill A a₀)) a₀ := by
  dsimp only [fill]
  refine (M.subTm_castTy _ _ _).trans ?_
  have h0f : M.subF (M.subI0 Γ) (M.eq0 (M.varI Γ)) = M.f1 Γ := by
    rw [M.subF_eq0, M.subI_subI0_varI, M.eq0_i0]
  refine (M.subTm_comp_of_face_true (M.subI0 Γ) _ h0f _ _ _ _).trans ?_
  refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ a₀).trans ?_)
  rw [← M.compSub_assoc, M.compSub_assoc (M.liftToF (M.subI0 Γ) h0f), M.subI1_wkI,
    M.compSub_id, ← M.compSub_assoc, M.liftToF_wkF, M.subI0_wkI]
  exact M.subTm_id a₀

theorem fill_one {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI Γ))
    (a₀ : M.Tm Γ (M.subTy (M.subI0 Γ) A)) :
    HEq (M.subTm (M.subI1 Γ) (M.fill A a₀)) (M.transp A a₀) := by
  dsimp only [fill, transp]
  refine (M.subTm_castTy _ _ _).trans ?_
  have h1f : M.subF (M.subI1 Γ) (M.eq0 (M.varI Γ)) = M.f0 Γ := by
    rw [M.subF_eq0, M.subI_subI1_varI, M.eq0_i1]
  have hA_eq : M.subTy (M.liftI (M.subI1 Γ))
      (M.subTy (M.extISub (M.compSub (M.wkI (M.extI Γ)) (M.wkI Γ))
        (M.iInf (M.subI (M.wkI (M.extI Γ)) (M.varI Γ)) (M.varI (M.extI Γ)))) A) = A := by
    rw [M.subTy_comp]
    have hsub : M.compSub (M.liftI (M.subI1 Γ))
        (M.extISub (M.compSub (M.wkI (M.extI Γ)) (M.wkI Γ))
          (M.iInf (M.subI (M.wkI (M.extI Γ)) (M.varI Γ)) (M.varI (M.extI Γ)))) =
        M.idSub (M.extI Γ) := by
      rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.compSub_assoc,
        M.extISub_wkI, M.compSub_id, M.subI_iInf, M.subI_comp, M.extISub_wkI,
        ← M.subI_comp, M.subI_extISub_varI, M.subI_i1, M.iInf_i1, M.subI_extISub_varI]
      have heta := M.extISub_eta (M.idSub (M.extI Γ))
      rwa [M.id_compSub, M.subI_id] at heta
    rw [hsub, M.subTy_id]
  have haux : ∀ (φ : M.FTm Γ) (hφ : φ = M.f0 Γ)
      (A₁ A₂ : M.Ty ℓ (M.extI Γ)) (hA : A₁ = A₂)
      (u₁ : M.Tm (M.extI (M.extF Γ φ)) (M.subTy (M.liftI (M.wkF Γ φ)) A₁))
      (u₂ : M.Tm (M.extI (M.extF Γ (M.f0 Γ))) (M.subTy (M.liftI (M.wkF Γ (M.f0 Γ))) A₂))
      (b₁ : M.Tm Γ (M.subTy (M.subI0 Γ) A₁)) (b₂ : M.Tm Γ (M.subTy (M.subI0 Γ) A₂))
      (hb : HEq b₁ b₂) (hc₁ hc₂),
      HEq (M.comp φ A₁ u₁ b₁ hc₁) (M.comp (M.f0 Γ) A₂ u₂ b₂ hc₂) := by
    rintro _ rfl A₁ _ rfl u₁ u₂ b₁ _ rfl hc₁ hc₂
    have h01 : M.f0 (M.extI (M.extF Γ (M.f0 Γ))) = M.f1 (M.extI (M.extF Γ (M.f0 Γ))) := by
      have h1 := M.subF_wkF Γ (M.f0 Γ)
      rw [M.subF_f0] at h1
      have h2 := congrArg (M.subF (M.wkI (M.extF Γ (M.f0 Γ)))) h1
      rwa [M.subF_f0, M.subF_f1] at h2
    have hu : u₁ = u₂ := M.eq_of_f0_eq_f1 h01 u₁ u₂
    subst hu; rfl
  let conjSub : M.Sub (M.extI (M.extI Γ)) (M.extI Γ) :=
    M.extISub (M.compSub (M.wkI (M.extI Γ)) (M.wkI Γ))
      (M.iInf (M.subI (M.wkI (M.extI Γ)) (M.varI Γ)) (M.varI (M.extI Γ)))
  let A_conj : M.Ty ℓ (M.extI (M.extI Γ)) := M.subTy conjSub A
  let φ1 : M.FTm Γ := M.subF (M.subI1 Γ) (M.eq0 (M.varI Γ))
  let liftSub1 : M.Sub (M.extI (M.extF Γ φ1)) (M.extI (M.extF (M.extI Γ) (M.eq0 (M.varI Γ)))) :=
    M.extISub (M.compSub (M.wkI (M.extF Γ φ1))
      (M.liftToF (M.compSub (M.wkF Γ φ1) (M.subI1 Γ)) (by rw [← M.subF_comp, M.subF_wkF])))
      (M.varI (M.extF Γ φ1))
  have htyU1 : M.subTy liftSub1
      (M.subTy (M.liftI (M.wkF (M.extI Γ) (M.eq0 (M.varI Γ)))) A_conj) =
      M.subTy (M.liftI (M.wkF Γ φ1)) (M.subTy (M.liftI (M.subI1 Γ)) A_conj) := by
    refine (M.subTy_comp _ _ A_conj).trans
      ((congrArg (fun ρ ↦ M.subTy ρ A_conj) ?_).trans (M.subTy_comp _ _ A_conj).symm)
    dsimp only [liftSub1]
    have hL : M.compSub (M.extISub (M.compSub (M.wkI (M.extF Γ φ1))
        (M.liftToF (M.compSub (M.wkF Γ φ1) (M.subI1 Γ)) (by rw [← M.subF_comp, M.subF_wkF])))
        (M.varI (M.extF Γ φ1))) (M.liftI (M.wkF (M.extI Γ) (M.eq0 (M.varI Γ)))) =
        M.extISub (M.compSub (M.compSub (M.wkI (M.extF Γ φ1)) (M.wkF Γ φ1)) (M.subI1 Γ))
          (M.varI (M.extF Γ φ1)) := by
      rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.compSub_assoc, M.liftToF_wkF,
        M.subI_extISub_varI, M.compSub_assoc]
    have hR : M.compSub (M.liftI (M.wkF Γ φ1)) (M.liftI (M.subI1 Γ)) =
        M.extISub (M.compSub (M.compSub (M.wkI (M.extF Γ φ1)) (M.wkF Γ φ1)) (M.subI1 Γ))
          (M.varI (M.extF Γ φ1)) := by
      rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.subI_extISub_varI]
    exact hL.trans hR.symm
  have hφ_conj : M.compSub (M.liftI (M.wkF (M.extI Γ) (M.eq0 (M.varI Γ)))) conjSub =
      M.compSub (M.compSub (M.wkI (M.extF (M.extI Γ) (M.eq0 (M.varI Γ))))
        (M.compSub (M.wkF (M.extI Γ) (M.eq0 (M.varI Γ))) (M.wkI Γ))) (M.subI0 Γ) := by
    dsimp only [conjSub]
    rw [M.compSub_extISub, M.compSub_extISub, M.compSub_id, M.subI_i0, ← M.compSub_assoc,
      M.extISub_wkI, M.compSub_assoc, M.subI_iInf, M.subI_comp, M.extISub_wkI]
    have hi0 : M.subI (M.compSub (M.wkI (M.extF (M.extI Γ) (M.eq0 (M.varI Γ))))
        (M.wkF (M.extI Γ) (M.eq0 (M.varI Γ)))) (M.varI Γ) = M.i0 _ := by
      apply M.eq0_eq_f1
      rw [← M.subF_eq0, ← M.subF_comp, M.subF_wkF, M.subF_f1]
    rw [hi0, M.iInf_i0]
  let u' : M.Tm (M.extI (M.extF Γ φ1))
      (M.subTy (M.liftI (M.wkF Γ φ1)) (M.subTy (M.liftI (M.subI1 Γ)) A_conj)) :=
    M.castTy htyU1 (M.subTm liftSub1
      (M.castTy (by dsimp only [A_conj]; rw [M.subTy_comp, M.subTy_comp, hφ_conj])
        (M.subTm (M.compSub (M.wkI _)
          (M.compSub (M.wkF (M.extI Γ) (M.eq0 (M.varI Γ))) (M.wkI Γ))) a₀)))
  let a₀' : M.Tm Γ (M.subTy (M.subI0 Γ) (M.subTy (M.liftI (M.subI1 Γ)) A_conj)) :=
    M.castTy (by rw [hA_eq]) a₀
  have h0_conj : M.compSub (M.subI0 (M.extI Γ)) conjSub = M.compSub (M.wkI Γ) (M.subI0 Γ) := by
    dsimp only [conjSub]
    rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.id_compSub,
      M.subI_iInf, M.subI_comp, M.extISub_wkI, M.subI_extISub_varI, M.iInf_r_i0,
      M.compSub_extISub, M.compSub_id, M.subI_i0]
  have htyB0 : M.subTy (M.wkI Γ) (M.subTy (M.subI0 Γ) A) =
      M.subTy (M.subI0 (M.extI Γ)) A_conj := by
    dsimp only [A_conj]; rw [M.subTy_comp, M.subTy_comp, h0_conj]
  have ha₀' : HEq a₀' (M.subTm (M.subI1 Γ) (M.castTy htyB0 (M.subTm (M.wkI Γ) a₀))) :=
    (M.castTy_heq _ a₀).trans
      ((M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ a₀).trans (by
        rw [M.subI1_wkI]; exact M.subTm_id a₀))).symm
  have hcompat : HEq (M.subTm (M.wkF Γ φ1) a₀')
      (M.subTm (M.subI0 (M.extF Γ φ1)) u') := by
    let A1 : M.Ty ℓ (M.extI Γ) := M.subTy (M.liftI (M.subI1 Γ)) A_conj
    have haux2 : ∀ (φ : M.FTm Γ) (hφ : φ = M.f0 Γ)
        (x : M.Tm (M.extF Γ φ) (M.subTy (M.wkF Γ φ) (M.subTy (M.subI0 Γ) A1)))
        (y : M.Tm (M.extF Γ φ) (M.subTy (M.subI0 (M.extF Γ φ)) (M.subTy (M.liftI (M.wkF Γ φ)) A1))),
        HEq x y := by
      rintro _ rfl x y
      have hty : M.subTy (M.wkF Γ (M.f0 Γ)) (M.subTy (M.subI0 Γ) A1) =
          M.subTy (M.subI0 (M.extF Γ (M.f0 Γ))) (M.subTy (M.liftI (M.wkF Γ (M.f0 Γ))) A1) := by
        rw [M.subTy_comp, M.compSub_wkF_subI0, ← M.subTy_comp]
      exact (M.castTy_heq hty x).symm.trans (heq_of_eq (M.emptySys_uniq (M.castTy hty x) y))
    exact haux2 φ1 h1f _ _
  refine (M.comp_sub (M.subI1 Γ) (M.eq0 (M.varI Γ)) A_conj _ _ _ u' (M.castTy_heq htyU1 _) a₀' ha₀'
    hcompat).trans ?_
  exact haux φ1 h1f (M.subTy (M.liftI (M.subI1 Γ)) A_conj) A hA_eq u' (M.emptyTube A)
    a₀' a₀ (M.castTy_heq _ a₀) hcompat _

/-- Reversal substitution `⟨wkI, ¬i⟩ : (Γ, i : 𝕀) → (Γ, i : 𝕀)`. -/
def revISub (Γ : M.Ctx) : M.Sub (M.extI Γ) (M.extI Γ) :=
  M.extISub (M.wkI Γ) (M.iNeg (M.varI Γ))

theorem subI0_revISub (Γ : M.Ctx) : M.compSub (M.subI0 Γ) (M.revISub Γ) = M.subI1 Γ := by
  dsimp only [revISub]
  rw [M.compSub_extISub, M.extISub_wkI, M.subI_iNeg, M.subI_extISub_varI, M.iNeg_i0]

theorem subI1_revISub (Γ : M.Ctx) : M.compSub (M.subI1 Γ) (M.revISub Γ) = M.subI0 Γ := by
  dsimp only [revISub]
  rw [M.compSub_extISub, M.extISub_wkI, M.subI_iNeg, M.subI_extISub_varI, M.iNeg_i1]

theorem revISub_revISub (Γ : M.Ctx) :
    M.compSub (M.revISub Γ) (M.revISub Γ) = M.idSub (M.extI Γ) := by
  dsimp only [revISub]
  rw [M.compSub_extISub, M.extISub_wkI, M.subI_iNeg, M.subI_extISub_varI, M.iNeg_iNeg]
  have heta := M.extISub_eta (M.idSub (M.extI Γ))
  rwa [M.id_compSub, M.subI_id] at heta

theorem liftI_revISub {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) :
    M.compSub (M.liftI σ) (M.revISub Γ) = M.compSub (M.revISub Δ) (M.liftI σ) := by
  dsimp only [revISub]
  rw [M.compSub_extISub, M.compSub_extISub, M.extISub_wkI, M.subI_iNeg, M.subI_extISub_varI,
    ← M.compSub_assoc, M.extISub_wkI, M.subI_extISub_varI]

/-- Round-trip transport `transp^i A[¬i] (transp^j A[j] a)` is path equal to `a` (used in
Proposition `prop:Y-is-fixed-point-combinator`, line 767: `unfold (fold Δ) ~ Δ`). -/
def transp_inv_path {ℓ : Bool} {Γ : M.Ctx} (A : M.Ty ℓ (M.extI Γ))
    (a : M.Tm Γ (M.subTy (M.subI0 Γ) A)) :
    M.Tm Γ (M.path (M.subTy (M.subI0 Γ) A)
      (M.castTy (by rw [M.subTy_comp, M.subI1_revISub])
        (M.transp (M.subTy (M.revISub Γ) A)
          (M.castTy (by rw [M.subTy_comp, M.subI0_revISub]) (M.transp A a))))
      a) :=
  let A_rev : M.Ty ℓ (M.extI Γ) := M.subTy (M.revISub Γ) A
  let b : M.Tm Γ (M.subTy (M.subI1 Γ) A) := M.transp A a
  let b_rev : M.Tm Γ (M.subTy (M.subI0 Γ) A_rev) :=
    M.castTy (by rw [M.subTy_comp, M.subI0_revISub]) b
  let p : M.Tm (M.extI Γ) A := M.fill A a
  let q : M.Tm (M.extI Γ) A_rev := M.fill A_rev b_rev
  let Γi := M.extI Γ
  let Γij := M.extI Γi
  let projJ : M.Sub Γij (M.extI Γ) := M.extISub (M.compSub (M.wkI Γi) (M.wkI Γ)) (M.varI Γi)
  let A_j : M.Ty ℓ Γij := M.subTy projJ A_rev
  let φ0j := M.subF (M.wkI Γi) (M.eq0 (M.varI Γ))
  let φ1j := M.subF (M.wkI Γi) (M.eq1 (M.varI Γ))
  let u1 : M.Tm (M.extF Γij φ0j) (M.subTy (M.wkF Γij φ0j) A_j) :=
    M.castTy (by dsimp only [A_j, A_rev]; rw [M.subTy_comp, M.subTy_comp, M.subTy_comp])
      (M.subTm (M.compSub (M.wkF Γij φ0j) projJ) q)
  let u2 : M.Tm (M.extF Γij φ1j) (M.subTy (M.wkF Γij φ1j) A_j) :=
    M.castTy (by dsimp only [A_j, A_rev]; rw [M.subTy_comp, M.subTy_comp, M.compSub_assoc])
      (M.subTm (M.compSub (M.wkF Γij φ1j) (M.compSub projJ (M.revISub Γ))) p)
  have h0_projJ : M.compSub (M.subI0 Γi) projJ = M.compSub (M.wkI Γ) (M.subI0 Γ) := by
    dsimp only [projJ]
    rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.id_compSub,
      M.subI_extISub_varI, M.compSub_extISub, M.compSub_id, M.subI_i0]
  have h1_projJ : M.compSub (M.subI1 Γi) projJ = M.compSub (M.wkI Γ) (M.subI1 Γ) := by
    dsimp only [projJ]
    rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.id_compSub,
      M.subI_extISub_varI, M.compSub_extISub, M.compSub_id, M.subI_i1]
  let a₀ : M.Tm Γi (M.subTy (M.subI0 Γi) A_j) :=
    M.castTy (by
      dsimp only [A_j, A_rev]
      rw [M.subTy_comp, M.subTy_comp, M.subTy_comp, h0_projJ, ← M.subTy_comp])
      (M.subTm (M.wkI Γ) b_rev)
  let ha₀ := M.bdryTube_base_compat A_j u1 u2 a₀
    (fun {Δ} σ h₁ ↦ by
      refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ b_rev).trans ?_)
      refine ((M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ q).trans ?_)).symm
      have hρ : M.compSub (M.liftToF (M.extISub σ (M.i0 Δ))
            (by rw [M.subF_comp, M.extISub_wkI]; exact h₁))
          (M.compSub (M.wkF Γij φ0j) projJ) = M.compSub (M.compSub σ (M.wkI Γ)) (M.subI0 Γ) := by
        rw [← M.compSub_assoc, M.liftToF_wkF]
        dsimp only [projJ]
        rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.subI_extISub_varI,
          M.compSub_extISub, M.compSub_id, M.subI_i0]
      refine (M.subTm_congr hρ rfl).trans ((M.subTm_comp _ _ q).symm.trans ?_)
      exact M.subTm_congr_heq rfl rfl (M.fill_zero A_rev b_rev))
    (fun {Δ} σ h₂ ↦ by
      refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ b_rev).trans
        ((M.subTm_castTy _ _ _).trans ?_))
      refine ((M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ p).trans ?_)).symm
      have hρ : M.compSub (M.liftToF (M.extISub σ (M.i0 Δ))
            (by rw [M.subF_comp, M.extISub_wkI]; exact h₂))
          (M.compSub (M.wkF Γij φ1j) (M.compSub projJ (M.revISub Γ))) =
          M.compSub (M.compSub σ (M.wkI Γ)) (M.subI1 Γ) := by
        rw [← M.compSub_assoc, M.liftToF_wkF, ← M.compSub_assoc]
        have hstep : M.compSub (M.extISub σ (M.i0 Δ)) projJ =
            M.extISub (M.compSub σ (M.wkI Γ)) (M.i0 Δ) := by
          dsimp only [projJ]
          rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.subI_extISub_varI]
        rw [hstep]
        dsimp only [revISub]
        rw [M.compSub_extISub, M.extISub_wkI, M.subI_iNeg, M.subI_extISub_varI, M.iNeg_i0,
          M.compSub_extISub, M.compSub_id, M.subI_i1]
      refine (M.subTm_congr hρ rfl).trans ((M.subTm_comp _ _ p).symm.trans ?_)
      exact M.subTm_congr_heq rfl rfl (M.fill_one A a))
  M.plamEq
    (M.castTy (by
      dsimp only [A_j, A_rev]
      rw [M.subTy_comp, h1_projJ, M.subTy_comp, M.compSub_assoc, M.subI1_revISub, ← M.subTy_comp])
      (M.comp (M.fSup (M.eq0 (M.varI Γ)) (M.eq1 (M.varI Γ))) A_j (M.bdryTube A_j u1 u2) a₀ ha₀))
    (by
      refine (M.subTm_castTy _ _ _).trans ((M.comp_bdryTube_zero A_j u1 u2 a₀ ha₀).trans ?_)
      refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ q).trans ?_)
      have hρ : M.compSub (M.liftToF (M.extISub (M.subI0 Γ) (M.i1 Γ))
            (by rw [M.subF_comp, M.extISub_wkI, M.subF_eq0, M.subI_subI0_varI, M.eq0_i0]))
          (M.compSub (M.wkF Γij φ0j) projJ) = M.subI1 Γ := by
        rw [← M.compSub_assoc, M.liftToF_wkF]
        dsimp only [projJ]
        rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.subI0_wkI, M.subI_extISub_varI]
      exact (M.subTm_congr hρ rfl).trans ((M.fill_one A_rev b_rev).trans (M.castTy_heq _ _).symm))
    (by
      refine (M.subTm_castTy _ _ _).trans ((M.comp_bdryTube_one A_j u1 u2 a₀ ha₀).trans ?_)
      refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ p).trans ?_)
      have hρ : M.compSub (M.liftToF (M.extISub (M.subI1 Γ) (M.i1 Γ))
            (by rw [M.subF_comp, M.extISub_wkI, M.subF_eq1, M.subI_subI1_varI, M.eq1_i1]))
          (M.compSub (M.wkF Γij φ1j) (M.compSub projJ (M.revISub Γ))) = M.subI0 Γ := by
        rw [← M.compSub_assoc, M.liftToF_wkF, ← M.compSub_assoc]
        have hstep : M.compSub (M.extISub (M.subI1 Γ) (M.i1 Γ)) projJ = M.subI1 Γ := by
          dsimp only [projJ]
          rw [M.compSub_extISub, ← M.compSub_assoc, M.extISub_wkI, M.subI1_wkI, M.subI_extISub_varI]
        rw [hstep, M.subI1_revISub]
      exact (M.subTm_congr hρ rfl).trans (M.fill_zero A a))

end GcttCwF

end Papers.arxiv_1606_05223
