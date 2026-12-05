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

public import Papers.arxiv_1606_05223.StreamBase

/-!
# Guarded Recursive `zipWith` and Commutativity Preservation

This module formalizes `zipWith` on guarded recursive streams and Proposition
`prop:zipwith-preserves-comm` from Section 2.4 (lines 676–744) of Birkedal et al. (2016),
*"Guarded Cubical Type Theory: Path Equality for Guarded Recursion"* (`arXiv:1606.05223`),
parametrically over an arbitrary model `M : GcttCwF`.

## Main definitions

- `GcttCwF.zipWith`: guarded stream zipping `zipWith f : Str A → Str B → Str C` (lines 676–682).
- `GcttCwF.zipWithStep`, `GcttCwF.zipWithUnfoldPath`: one-step unfolding of `zipWith f s₁ s₂`
  and its canonical path `Path (Str C) (zipWith f s₁ s₂) (zipWithStep f s₁ s₂)` (lines 711–717).
- `GcttCwF.isCommTy`, `GcttCwF.isCommApp`: internal commutativity type
  `(x : A) → (y : A) → Path B (g x y) (g y x)` and its application eliminator.
- `GcttCwF.zipWith_preserves_comm`: Proposition `prop:zipwith-preserves-comm` (lines 685–744):
  if `f : A → A → B` is commutative, then `zipWith f : Str A → Str A → Str B` is commutative.

## Main results

- `GcttCwF.subTm_zipWith`: substitution stability of `zipWith`.
- `GcttCwF.eval_zipWithBody`: beta reduction of the `zipWith` recursion body to `zipWithStep`.
- `GcttCwF.subTy_isCommTy`: substitution stability of `isCommTy`.
- `GcttCwF.zipWith_preserves_comm`: guarded Löb-inductive proof that `zipWith` preserves
  commutativity.

## References

- Lars Birkedal, Aleš Bizjak, Ranald Clouston, Hans Bugge Grathwohl, Bas Spitters, and Andrea
  Vezzosi (2016), *Guarded Cubical Type Theory: Path Equality for Guarded Recursion*,
  `arXiv:1606.05223`, Section 2.4 (lines 676–744).
-/

public section

universe u_c u_s u_t u_m u_i u_f u_d

namespace Papers.arxiv_1606_05223

namespace GcttCwF

variable (M : GcttCwF.{u_c, u_s, u_t, u_m, u_i, u_f, u_d})

private theorem subTm_subArr2_heq {ℓ : Bool} {Θ Δ Γ : M.Ctx} (τ : M.Sub Θ Δ) (σ : M.Sub Δ Γ)
    {A B C : M.Ty ℓ Γ} (g : M.Tm Γ (M.arr A (M.arr B C))) :
    HEq (M.subTm τ (M.subArr2 σ g)) (M.subTm (M.compSub τ σ) g) :=
  have hty : M.arr (M.subTy σ A) (M.arr (M.subTy σ B) (M.subTy σ C)) =
      M.subTy σ (M.arr A (M.arr B C)) := by rw [M.subTy_arr, M.subTy_arr]
  (M.subTm_congr_heq hty rfl (M.subArr2_heq σ g)).trans (M.subTm_comp τ σ g)

private theorem subTm_liftSub_heq_liftSubEq {ℓ₁ ℓ₂ : Bool} {Δ' Δ : M.Ctx} (l : M.Sub Δ' Δ)
    (B : M.Ty ℓ₁ Δ) {B' : M.Ty ℓ₁ Δ'} (hB : M.subTy l B = B')
    {Y : M.Ty ℓ₂ (M.ext Δ B)} (u : M.Tm (M.ext Δ B) Y) :
    HEq (M.subTm (M.liftSub l B) u) (M.subTm (M.liftSubEq l B hB) u) := by
  have haux : ∀ (B' : M.Ty ℓ₁ Δ') (hB : M.subTy l B = B')
      (ρ : M.Sub (M.ext Δ' B') (M.ext Δ B)) (hρ : HEq ρ (M.liftSub l B)),
      HEq (M.subTm (M.liftSub l B) u) (M.subTm ρ u) := by
    rintro _ rfl _ rfl; rfl
  exact haux B' hB _ (M.liftSubEq_heq l B hB)

private theorem wkTm_subTm_liftSubEq_var0 {ℓ₁ ℓ₂ : Bool} {Δ' Δ : M.Ctx} (l : M.Sub Δ' Δ)
    (B : M.Ty ℓ₁ Δ) {B' : M.Ty ℓ₁ Δ'} (hB : M.subTy l B = B') (C : M.Ty ℓ₂ (M.ext Δ' B')) :
    HEq (M.subTm (M.wk (M.ext Δ' B') C) (M.subTm (M.liftSubEq l B hB) (M.var0 Δ B)))
      (M.wkTm C (M.var0 Δ' B')) :=
  M.subTm_congr_heq
    (by rw [M.subTy_comp, M.liftSubEq_wk, ← M.subTy_comp, hB])
    rfl (M.subTm_liftSubEq_var0 l B hB)

private theorem wkTm_subTm_liftSub_var0 {ℓ₁ ℓ₂ : Bool} {Δ' Δ : M.Ctx} (l : M.Sub Δ' Δ)
    (B : M.Ty ℓ₁ Δ) (C : M.Ty ℓ₂ (M.ext Δ' (M.subTy l B))) :
    HEq (M.subTm (M.wk (M.ext Δ' (M.subTy l B)) C) (M.subTm (M.liftSub l B) (M.var0 Δ B)))
      (M.wkTm C (M.var0 Δ' (M.subTy l B))) :=
  M.subTm_congr_heq
    (by rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp])
    rfl (M.subTm_liftSub_var0 l B)

/-! ### `zipWith` and Its Canonical Unfolding (Section 2.4, lines 676–684) -/

/-- The delayed tail `next[t₁ ← tl s₁, t₂ ← tl s₂, z' ← z]. z' t₁ t₂ : ▷ (Str C)` with `z' ← z`
outermost so `next_beta` fires in a single step during unfolding. -/
def zipWithTail {Γ : M.Ctx} {A B C : M.Ty false Γ}
    (z : M.Tm Γ (M.later0 (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C)))))
    (s₁ : M.Tm Γ (M.gstream A)) (s₂ : M.Tm Γ (M.gstream B)) :
    M.Tm Γ (M.later0 (M.gstream C)) :=
  let Z := M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))
  let ξ1 := M.extDel (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁)
  let Γ1 := M.ext Γ (M.gstream A)
  let w1 := M.wk Γ (M.gstream A)
  let ξ2 := M.extDel ξ1 (M.wkTy (M.gstream A) (M.gstream B))
    (M.castTy (M.later_weaken (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁) (M.gstream B)).symm
      (M.tlStream B s₂))
  let Γ2 := M.ext Γ1 (M.wkTy (M.gstream A) (M.gstream B))
  let w2 := M.wk Γ1 (M.wkTy (M.gstream A) (M.gstream B))
  let w12 := M.compSub w2 w1
  let hZ2 : M.later ξ2 (M.subTy w12 Z) = M.later0 Z := by
    dsimp only [w12]; rw [← M.subTy_comp, M.later_weaken, M.later_weaken]
  let ξ3 := M.extDel ξ2 (M.subTy w12 Z) (M.castTy hZ2.symm z)
  let Γ3 := M.ext Γ2 (M.subTy w12 Z)
  let w3 := M.wk Γ2 (M.subTy w12 Z)
  let w123 := M.compSub w3 w12
  let A3 := M.subTy w123 A
  let B3 := M.subTy w123 B
  let C3 := M.subTy w123 C
  let z' : M.Tm Γ3 (M.arr (M.gstream A3) (M.arr (M.gstream B3) (M.gstream C3))) :=
    M.castTy (by
      dsimp only [A3, B3, C3, w123]
      refine (M.wkTy_subTy w12 _ Z).trans ?_
      dsimp only [Z]
      rw [M.subTy_arr (M.compSub w3 w12), M.subTy_arr (M.compSub w3 w12),
        M.subTy_gstream (M.compSub w3 w12), M.subTy_gstream (M.compSub w3 w12),
        M.subTy_gstream (M.compSub w3 w12)]) (M.var0 Γ2 (M.subTy w12 Z))
  let t1' : M.Tm Γ3 (M.gstream A3) :=
    M.castTy (by
      dsimp only [A3, w123, w12]
      rw [M.wkTy_subTy, M.subTy_gstream])
      (M.wkTm (M.subTy w12 Z) (M.var1 Γ (M.gstream A) (M.wkTy (M.gstream A) (M.gstream B))))
  let t2' : M.Tm Γ3 (M.gstream B3) :=
    M.castTy (by
      dsimp only [B3, w123, w12]
      rw [M.wkTy_subTy, M.subTy_comp, M.compSub_assoc, M.subTy_gstream])
      (M.wkTm (M.subTy w12 Z) (M.var0 Γ1 (M.wkTy (M.gstream A) (M.gstream B))))
  let hC3_ty : M.gstream C3 =
      M.subTy w3 (M.subTy w2 (M.subTy w1 (M.gstream C))) := by
    dsimp only [C3, w123, w12]
    rw [M.subTy_gstream w1, M.subTy_gstream w2, M.subTy_gstream w3, M.subTy_comp w3 w2,
      M.subTy_comp (M.compSub w3 w2) w1, M.compSub_assoc]
  let hC3 : M.later ξ3 (M.gstream C3) = M.later0 (M.gstream C) := by
    rw [hC3_ty, M.later_weaken, M.later_weaken, M.later_weaken]
  M.castTy hC3 (M.next ξ3 (M.app2 z' t1' t2'))

theorem subTm_zipWithTail {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) {A B C : M.Ty false Γ}
    (z : M.Tm Γ (M.later0 (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C)))))
    (s₁ : M.Tm Γ (M.gstream A)) (s₂ : M.Tm Γ (M.gstream B)) :
    HEq (M.subTm σ (M.zipWithTail z s₁ s₂))
      (M.zipWithTail
        (M.castTy
          (show M.subTy σ (M.later0 (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C)))) =
            M.later0 (M.arr (M.gstream (M.subTy σ A))
              (M.arr (M.gstream (M.subTy σ B)) (M.gstream (M.subTy σ C)))) by
            rw [M.subTy_later0, M.subTy_arr, M.subTy_arr, M.subTy_gstream, M.subTy_gstream,
              M.subTy_gstream])
          (M.subTm σ z))
        (M.castTy (M.subTy_gstream σ A) (M.subTm σ s₁))
        (M.castTy (M.subTy_gstream σ B) (M.subTm σ s₂))) := by
  dsimp only [zipWithTail]
  refine (M.subTm_castTy σ _ _).trans ?_
  let A' := M.subTy σ A
  let B' := M.subTy σ B
  let C' := M.subTy σ C
  let Z := M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))
  let Z' := M.arr (M.gstream A') (M.arr (M.gstream B') (M.gstream C'))
  have hZ : M.subTy σ Z = Z' := by
    rw [M.subTy_arr, M.subTy_arr, M.subTy_gstream, M.subTy_gstream, M.subTy_gstream]
  let s₁' := M.castTy (M.subTy_gstream σ A) (M.subTm σ s₁)
  let s₂' := M.castTy (M.subTy_gstream σ B) (M.subTm σ s₂)
  let ξ1' := M.extDel (M.emptyDel Δ) (M.gstream A') (M.tlStream A' s₁')
  have hsp1 := M.subDel_ext_spec σ (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁)
    (M.subDel_empty_ctx σ) (M.subDel_empty_proj σ) (M.subDel_empty σ) (M.liftDel_empty σ)
    (M.subTy_gstream σ A) (M.subTm_tlStream σ A s₁)
  let l1 := M.liftSubEq σ (M.gstream A) (M.subTy_gstream σ A)
  have hB2 : M.subTy l1 (M.wkTy (M.gstream A) (M.gstream B)) =
      M.wkTy (M.gstream A') (M.gstream B') := by
    rw [M.subTy_comp, M.liftSubEq_wk, ← M.subTy_comp, M.subTy_gstream]
  let ξ1 := M.extDel (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁)
  let t2_orig : M.Tm Γ (M.later ξ1 (M.wkTy (M.gstream A) (M.gstream B))) :=
    M.castTy (M.later_weaken (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁) (M.gstream B)).symm
      (M.tlStream B s₂)
  let t2_img : M.Tm Δ (M.later ξ1' (M.wkTy (M.gstream A') (M.gstream B'))) :=
    M.castTy (M.later_weaken (M.emptyDel Δ) (M.gstream A') (M.tlStream A' s₁') (M.gstream B')).symm
      (M.tlStream B' s₂')
  let ξ2 := M.extDel ξ1 (M.wkTy (M.gstream A) (M.gstream B)) t2_orig
  let ξ2' := M.extDel ξ1' (M.wkTy (M.gstream A') (M.gstream B')) t2_img
  have hsp2 := M.subDel_ext_spec σ ξ1 (M.wkTy (M.gstream A) (M.gstream B)) t2_orig
    hsp1.1 hsp1.2.1 hsp1.2.2.1 hsp1.2.2.2 hB2 (t' := t2_img)
    ((M.subTm_castTy σ _ _).trans ((M.subTm_tlStream σ B s₂).trans (M.castTy_heq _ _).symm))
  let l2 := M.liftSubEq l1 (M.wkTy (M.gstream A) (M.gstream B)) hB2
  have hl2_wk : M.compSub l2 (M.wk2 Γ (M.gstream A) (M.gstream B)) =
      M.compSub (M.wk2 Δ (M.gstream A') (M.gstream B')) σ := by
    rw [M.compSub_wk2, M.liftSubEq_wk, M.compSub_assoc, M.liftSubEq_wk, ← M.wk2_compSub]
  have hZ2 : M.subTy l2 (M.subTy (M.wk2 Γ (M.gstream A) (M.gstream B)) Z) =
      M.subTy (M.wk2 Δ (M.gstream A') (M.gstream B')) Z' := by
    rw [M.subTy_comp, hl2_wk, ← M.subTy_comp, hZ]
  have hZ2_orig : M.later ξ2 (M.subTy (M.wk2 Γ (M.gstream A) (M.gstream B)) Z) = M.later0 Z :=
    M.later_weaken2 _ _ _ _ _ _
  have hZ2_img : M.later ξ2' (M.subTy (M.wk2 Δ (M.gstream A') (M.gstream B')) Z') = M.later0 Z' :=
    M.later_weaken2 _ _ _ _ _ _
  let z_orig : M.Tm Γ (M.later ξ2 (M.subTy (M.wk2 Γ (M.gstream A) (M.gstream B)) Z)) :=
    M.castTy hZ2_orig.symm z
  let z_img : M.Tm Δ (M.later ξ2' (M.subTy (M.wk2 Δ (M.gstream A') (M.gstream B')) Z')) :=
    M.castTy hZ2_img.symm (M.castTy (by rw [M.subTy_later0, hZ]) (M.subTm σ z))
  have hsp3 := M.subDel_ext_spec σ ξ2 (M.subTy (M.wk2 Γ (M.gstream A) (M.gstream B)) Z) z_orig
    hsp2.1 hsp2.2.1 hsp2.2.2.1 hsp2.2.2.2 hZ2 (t' := z_img)
    ((M.subTm_castTy σ _ _).trans ((M.castTy_heq _ _).symm.trans (M.castTy_heq _ _).symm))
  let l3 := M.liftSubEq l2 (M.subTy (M.wk2 Γ (M.gstream A) (M.gstream B)) Z) hZ2
  let w_src := M.compSub (M.wk _ (M.subTy (M.wk2 Γ (M.gstream A) (M.gstream B)) Z))
    (M.wk2 Γ (M.gstream A) (M.gstream B))
  let w_dst := M.compSub (M.wk _ (M.subTy (M.wk2 Δ (M.gstream A') (M.gstream B')) Z'))
    (M.wk2 Δ (M.gstream A') (M.gstream B'))
  have hl3_wk : M.compSub l3 w_src = M.compSub w_dst σ := by
    dsimp only [w_src, w_dst]
    rw [← M.compSub_assoc, M.liftSubEq_wk, M.compSub_assoc, hl2_wk, ← M.compSub_assoc]
  have hC3 : M.subTy l3 (M.gstream (M.subTy w_src C)) = M.gstream (M.subTy w_dst C') := by
    rw [M.subTy_gstream l3, M.subTy_comp l3, hl3_wk]
    exact congrArg M.gstream (M.subTy_comp w_dst σ C).symm
  refine (M.subTm_next_of_spec σ _ _ hsp3.1 hsp3.2.1 hsp3.2.2.1 hsp3.2.2.2 hC3 ?_).trans
    (M.castTy_heq _ _).symm
  rw [M.subTm_app2]
  have hA3 : M.subTy l3 (M.gstream (M.subTy w_src A)) = M.gstream (M.subTy w_dst A') := by
    rw [M.subTy_gstream l3, M.subTy_comp l3, hl3_wk]
    exact congrArg M.gstream (M.subTy_comp w_dst σ A).symm
  have hB3 : M.subTy l3 (M.gstream (M.subTy w_src B)) = M.gstream (M.subTy w_dst B') := by
    rw [M.subTy_gstream l3, M.subTy_comp l3, hl3_wk]
    exact congrArg M.gstream (M.subTy_comp w_dst σ B).symm
  refine M.appArr_congr hB3 hC3 ?_ ?_
  · refine M.appArr_congr hA3 (by rw [hB3, hC3]) ?_ ?_
    · exact (M.subArr2_heq _ _).trans ((M.subTm_castTy _ _ _).trans
        ((M.subTm_liftSubEq_var0 l2 _ hZ2).trans (M.castTy_heq _ _).symm))
    · refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans ?_)
      rw [M.liftSubEq_wk]
      refine (M.subTm_comp _ _ _).symm.trans ?_
      have hv1 : HEq (M.subTm l2 (M.var1 Γ (M.gstream A) (M.wkTy (M.gstream A) (M.gstream B))))
          (M.var1 Δ (M.gstream A') (M.wkTy (M.gstream A') (M.gstream B'))) := by
        refine (M.subTm_congr_heq (M.subTy_comp _ _ _).symm rfl
          (M.var1_heq_wkTm_var0 _ _ _)).trans ?_
        refine (M.subTm_comp _ _ _).trans ?_
        rw [M.liftSubEq_wk]
        refine (M.subTm_comp _ _ _).symm.trans ?_
        exact (M.wkTm_subTm_liftSubEq_var0 σ (M.gstream A) (M.subTy_gstream σ A) _).trans
          (M.var1_heq_wkTm_var0 _ _ _).symm
      exact (M.subTm_congr_heq (by rw [M.subTy_comp, hl2_wk, ← M.subTy_comp, M.subTy_gstream]) rfl
        hv1).trans (M.castTy_heq _ _).symm
  · refine (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans ?_)
    rw [M.liftSubEq_wk]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    exact (M.wkTm_subTm_liftSubEq_var0 l1 _ hB2 _).trans (M.castTy_heq _ _).symm

/-- Innermost term `cons (f (hd s₁) (hd s₂)) (zipWithTail z s₁ s₂)` of `zipWithBody`. -/
def zipWithBody2 {Γ : M.Ctx} {A B C : M.Ty false Γ} (f : M.Tm Γ (M.arr A (M.arr B C))) :
    M.Tm (M.ext (M.ext (M.ext Γ (M.later0 (M.arr (M.gstream A) (M.arr (M.gstream B)
            (M.gstream C)))))
          (M.gstream (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) A)))
        (M.gstream (M.subTy (M.wk (M.ext Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C)))))
          (M.gstream (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) A)))
          (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) B))))
      (M.wkTy (M.gstream (M.subTy (M.wk (M.ext Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C)))))
          (M.gstream (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) A)))
          (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) B)))
        (M.gstream (M.subTy (M.wk (M.ext Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C)))))
          (M.gstream (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) A)))
          (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) C)))) :=
  let Z := M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))
  let Γz := M.ext Γ (M.later0 Z)
  let wz := M.wk Γ (M.later0 Z)
  let Az := M.subTy wz A; let Bz := M.subTy wz B; let Cz := M.subTy wz C
  let Γ1 := M.ext Γz (M.gstream Az)
  let w1 := M.wk Γz (M.gstream Az)
  let A1 := M.subTy w1 Az; let B1 := M.subTy w1 Bz; let C1 := M.subTy w1 Cz
  let Γ2 := M.ext Γ1 (M.gstream B1)
  let w2 := M.wk Γ1 (M.gstream B1)
  let w12 := M.compSub w2 (M.compSub w1 wz)
  let A2 := M.subTy w12 A; let B2 := M.subTy w12 B; let C2 := M.subTy w12 C
  let f2 : M.Tm Γ2 (M.arr A2 (M.arr B2 C2)) := M.subArr2 w12 f
  let z2 : M.Tm Γ2 (M.later0 (M.arr (M.gstream A2) (M.arr (M.gstream B2) (M.gstream C2)))) :=
    M.castTy (by
      dsimp only [Z, A2, B2, C2, w12]
      rw [M.subTy_wkTy, M.compSub_assoc, M.subTy_later0, M.subTy_arr, M.subTy_arr,
        M.subTy_gstream, M.subTy_gstream, M.subTy_gstream])
      (M.subTm (M.compSub w2 w1) (M.var0 Γ (M.later0 Z)))
  let s1 : M.Tm Γ2 (M.gstream A2) :=
    M.castTy (by
      dsimp only [A2, A1, Az, w12]
      rw [M.wkTy_subTy, M.subTy_gstream, M.subTy_comp, M.compSub_assoc])
      (M.wkTm (M.gstream B1) (M.var0 Γz (M.gstream Az)))
  let s2 : M.Tm Γ2 (M.gstream B2) :=
    M.castTy (by
      change M.subTy w2 (M.gstream B1) = M.gstream B2
      refine (M.subTy_gstream w2 B1).trans (congrArg M.gstream ?_)
      dsimp only [B2, B1, Bz, w12]
      rw [M.subTy_comp w2 w1, M.subTy_comp (M.compSub w2 w1) wz, M.compSub_assoc])
      (M.var0 Γ1 (M.gstream B1))
  M.castTy (by
    change M.gstream C2 = M.subTy w2 (M.gstream C1)
    symm
    refine (M.subTy_gstream w2 C1).trans (congrArg M.gstream ?_)
    dsimp only [C2, C1, Cz, w12]
    rw [M.subTy_comp w2 w1, M.subTy_comp (M.compSub w2 w1) wz, M.compSub_assoc])
    (M.consStream C2 (M.app2 f2 (M.hdStream A2 s1) (M.hdStream B2 s2)) (M.zipWithTail z2 s1 s2))

/-- Once-abstracted body `λ s₂. ...` of `zipWithBody`. -/
def zipWithBody1 {Γ : M.Ctx} {A B C : M.Ty false Γ} (f : M.Tm Γ (M.arr A (M.arr B C))) :
    M.Tm (M.ext (M.ext Γ (M.later0 (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C)))))
        (M.gstream (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
          (M.arr (M.gstream B) (M.gstream C))))) A)))
      (M.wkTy (M.gstream (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
          (M.arr (M.gstream B) (M.gstream C))))) A))
        (M.arr (M.gstream (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) B))
          (M.gstream (M.subTy (M.wk Γ (M.later0 (M.arr (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))) C)))) :=
  M.castTy (by
    symm
    exact (M.wkTy_arr _ _ _).trans (by rw [M.wkTy_gstream, M.wkTy_gstream]))
    (M.lam (M.zipWithBody2 f))

/-- Recursion body for `zipWith f`:
`z : ▷ (Str A → Str B → Str C) ⊢ λ s₁, s₂. cons (f (hd s₁) (hd s₂)) (zipWithTail z s₁ s₂)`. -/
def zipWithBody {Γ : M.Ctx} {A B C : M.Ty false Γ} (f : M.Tm Γ (M.arr A (M.arr B C))) :
    M.Tm (M.ext Γ (M.later0 (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C)))))
      (M.wkTy (M.later0 (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))))
        (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C)))) :=
  M.castTy (by
    symm
    exact (M.wkTy_arr _ _ _).trans
      (by rw [M.wkTy_gstream, M.wkTy_arr, M.wkTy_gstream, M.wkTy_gstream]))
    (M.lam (M.zipWithBody1 f))

/-- Guarded stream zipping `zipWith f : Str A → Str B → Str C` (Section 2.4, lines 679–681). -/
def zipWith {Γ : M.Ctx} {A B C : M.Ty false Γ} (f : M.Tm Γ (M.arr A (M.arr B C))) :
    M.Tm Γ (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))) :=
  M.fix (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))) (M.zipWithBody f)

theorem subTm_zipWithBody {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) {A B C : M.Ty false Γ}
    (f : M.Tm Γ (M.arr A (M.arr B C))) :
    HEq (M.zipWithBody (M.subArr2 σ f))
      (M.subTm (M.liftSub σ (M.later0 (M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C)))))
        (M.zipWithBody f)) := by
  let A' := M.subTy σ A; let B' := M.subTy σ B; let C' := M.subTy σ C
  let Z := M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))
  let Z' := M.arr (M.gstream A') (M.arr (M.gstream B') (M.gstream C'))
  have hZ : M.subTy σ Z = Z' := by
    rw [M.subTy_arr, M.subTy_arr, M.subTy_gstream, M.subTy_gstream, M.subTy_gstream]
  have hLZ : M.subTy σ (M.later0 Z) = M.later0 Z' := by rw [M.subTy_later0, hZ]
  let l0 := M.liftSubEq σ (M.later0 Z) hLZ
  have hstep : HEq (M.subTm (M.liftSub σ (M.later0 Z)) (M.zipWithBody f))
      (M.subTm l0 (M.zipWithBody f)) := by
    have haux : ∀ (L : M.Ty false Δ) (hL : L = M.later0 Z')
        (ρ : M.Sub (M.ext Δ L) (M.ext Γ (M.later0 Z))) (hρ : HEq ρ l0),
        HEq (M.subTm ρ (M.zipWithBody f)) (M.subTm l0 (M.zipWithBody f)) := by
      rintro _ rfl _ rfl; rfl
    exact haux _ hLZ _ (M.liftSubEq_heq σ (M.later0 Z) hLZ).symm
  refine (?_ : HEq (M.subTm l0 (M.zipWithBody f)) _).symm.trans hstep.symm
  dsimp only [zipWithBody, zipWithBody1]
  refine (M.subTm_castTy l0 _ _).trans ((M.subTm_lam l0 _).trans ?_)
  have hlam : ∀ {Θ : M.Ctx} {X₁ X₂ : M.Ty false Θ} (hX : X₁ = X₂)
      {Y₁ : M.Ty false (M.ext Θ X₁)} {Y₂ : M.Ty false (M.ext Θ X₂)} (hY : HEq Y₁ Y₂)
      (u₁ : M.Tm (M.ext Θ X₁) Y₁) (u₂ : M.Tm (M.ext Θ X₂) Y₂) (hu : HEq u₁ u₂),
      HEq (M.lam u₁) (M.lam u₂) := by rintro _ _ _ rfl _ _ rfl _ _ rfl; rfl
  have hA0 : M.subTy l0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)) =
      M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A') := by
    rw [M.subTy_gstream, M.subTy_comp, M.liftSubEq_wk, ← M.subTy_comp]
  let l1 := M.liftSubEq l0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)) hA0
  have hl1_wk : M.compSub l1 (M.compSub (M.wk _ _) (M.wk Γ (M.later0 Z))) =
      M.compSub (M.compSub (M.wk _ _) (M.wk Δ (M.later0 Z'))) σ := by
    rw [← M.compSub_assoc, M.liftSubEq_wk, M.compSub_assoc, M.liftSubEq_wk, ← M.compSub_assoc]
  have hB1 : M.subTy l1 (M.gstream (M.subTy (M.wk _ _) (M.subTy (M.wk Γ (M.later0 Z)) B))) =
      M.gstream (M.subTy (M.wk _ _) (M.subTy (M.wk Δ (M.later0 Z')) B')) := by
    refine (M.subTy_gstream l1 _).trans (congrArg M.gstream ?_)
    rw [M.subTy_comp l1, M.subTy_comp (M.compSub l1 _), M.compSub_assoc, hl1_wk,
      ← M.subTy_comp, ← M.subTy_comp]
  let l2 := M.liftSubEq l1 (M.gstream (M.subTy (M.wk _ _) (M.subTy (M.wk Γ (M.later0 Z)) B))) hB1
  have hl2_wk : M.compSub l2 (M.compSub (M.wk _ _) (M.compSub (M.wk _ _) (M.wk Γ (M.later0 Z)))) =
      M.compSub (M.compSub (M.wk _ _) (M.compSub (M.wk _ _) (M.wk Δ (M.later0 Z')))) σ := by
    rw [← M.compSub_assoc, M.liftSubEq_wk, M.compSub_assoc, hl1_wk, ← M.compSub_assoc]
  have hY1 : HEq (M.subTy (M.liftSub l0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
        (M.wkTy (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))
          (M.arr (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) B))
            (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) C)))))
      (M.wkTy (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A'))
        (M.arr (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) B'))
          (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) C')))) := by
    have haux : ∀ (X : M.Ty false (M.ext Δ (M.later0 Z')))
        (hX : X = M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A'))
        (ρ : M.Sub (M.ext (M.ext Δ (M.later0 Z')) X)
          (M.ext (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))))
        (hρ : HEq ρ l1),
        HEq (M.subTy ρ (M.wkTy (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))
          (M.arr (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) B))
            (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) C)))))
          (M.wkTy (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A'))
            (M.arr (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) B'))
              (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) C')))) := by
      rintro _ rfl _ rfl
      apply heq_of_eq
      rw [M.subTy_liftSubEq_wkTy]
      congr 1
      rw [M.subTy_arr l0, M.subTy_gstream l0, M.subTy_gstream l0, M.subTy_comp l0, M.subTy_comp l0,
        M.liftSubEq_wk, ← M.subTy_comp, ← M.subTy_comp]
    exact haux _ hA0 _ (M.liftSubEq_heq _ _ hA0).symm
  refine (hlam hA0 hY1 _ _ ?_).trans (M.castTy_heq _ _).symm
  refine (M.subTm_liftSub_heq_liftSubEq l0 _ hA0 _).trans ?_
  refine (M.subTm_castTy l1 _ _).trans ((M.subTm_lam l1 _).trans ?_)
  let B1 := M.subTy (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
    (M.subTy (M.wk Γ (M.later0 Z)) B)
  let C1 := M.subTy (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
    (M.subTy (M.wk Γ (M.later0 Z)) C)
  let B1' := M.subTy (M.wk (M.ext Δ (M.later0 Z')) (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A')))
    (M.subTy (M.wk Δ (M.later0 Z')) B')
  let C1' := M.subTy (M.wk (M.ext Δ (M.later0 Z')) (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A')))
    (M.subTy (M.wk Δ (M.later0 Z')) C')
  have hY2 : HEq (M.subTy (M.liftSub l1 (M.gstream B1)) (M.wkTy (M.gstream B1) (M.gstream C1)))
      (M.wkTy (M.gstream B1') (M.gstream C1')) := by
    have haux : ∀ (X : M.Ty false _) (hX : X = M.gstream B1') (ρ : M.Sub (M.ext _ X) _)
        (hρ : HEq ρ l2),
        HEq (M.subTy ρ (M.wkTy (M.gstream B1) (M.gstream C1)))
          (M.wkTy (M.gstream B1') (M.gstream C1')) := by
      rintro _ rfl _ rfl
      apply heq_of_eq
      rw [M.subTy_liftSubEq_wkTy]
      congr 1
      refine (M.subTy_gstream l1 C1).trans (congrArg M.gstream ?_)
      dsimp only [C1, C1']
      rw [M.subTy_comp l1, M.subTy_comp (M.compSub l1 _), M.compSub_assoc, hl1_wk,
        ← M.subTy_comp, ← M.subTy_comp]
    exact haux _ hB1 _ (M.liftSubEq_heq _ _ hB1).symm
  refine (hlam hB1 hY2 _ _ ?_).trans (M.castTy_heq _ _).symm
  refine (M.subTm_liftSub_heq_liftSubEq l1 _ hB1 _).trans ?_
  dsimp only [zipWithBody2]
  refine (M.subTm_castTy l2 _ _).trans ((M.subTm_consStream l2 _ _ _).trans ?_)
  let w_src := M.compSub (M.wk _ (M.gstream B1))
    (M.compSub (M.wk _ (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))) (M.wk Γ (M.later0 Z)))
  let w_dst := M.compSub (M.wk _ (M.gstream B1'))
    (M.compSub (M.wk _ (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A'))) (M.wk Δ (M.later0 Z')))
  have hA2 : M.subTy l2 (M.subTy w_src A) = M.subTy w_dst A' := by
    rw [M.subTy_comp l2, hl2_wk]; exact (M.subTy_comp w_dst σ A).symm
  have hB2 : M.subTy l2 (M.subTy w_src B) = M.subTy w_dst B' := by
    rw [M.subTy_comp l2, hl2_wk]; exact (M.subTy_comp w_dst σ B).symm
  have hC2 : M.subTy l2 (M.subTy w_src C) = M.subTy w_dst C' := by
    rw [M.subTy_comp l2, hl2_wk]; exact (M.subTy_comp w_dst σ C).symm
  let Δ2 := M.ext (M.ext (M.ext Δ (M.later0 Z')) (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A')))
    (M.gstream B1')
  have hcons : ∀ {X₁ X₂ : M.Ty false Δ2} (hX : X₁ = X₂)
      (a₁ : M.Tm Δ2 X₁) (a₂ : M.Tm Δ2 X₂) (ha : HEq a₁ a₂)
      (t₁ : M.Tm Δ2 (M.later0 (M.gstream X₁))) (t₂ : M.Tm Δ2 (M.later0 (M.gstream X₂)))
      (ht : HEq t₁ t₂), HEq (M.consStream X₁ a₁ t₁) (M.consStream X₂ a₂ t₂) := by
    rintro _ _ rfl _ _ rfl _ _ rfl; rfl
  have hs1 : HEq (M.subTm l2 (M.wkTm (M.gstream B1)
        (M.var0 (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))))
      (M.wkTm (M.gstream B1')
        (M.var0 (M.ext Δ (M.later0 Z')) (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A')))) := by
    refine (M.subTm_comp _ _ _).trans ?_
    rw [M.liftSubEq_wk]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    exact M.wkTm_subTm_liftSubEq_var0 l0 _ hA0 _
  have hs2 : HEq (M.subTm l2 (M.var0 _ (M.gstream B1))) (M.var0 _ (M.gstream B1')) :=
    M.subTm_liftSubEq_var0 l1 _ hB1
  have hz2 : HEq (M.subTm l2 (M.subTm (M.compSub (M.wk _ (M.gstream B1))
        (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))))
      (M.var0 Γ (M.later0 Z))))
      (M.subTm (M.compSub (M.wk _ (M.gstream B1'))
        (M.wk (M.ext Δ (M.later0 Z')) (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A'))))
        (M.var0 Δ (M.later0 Z'))) := by
    refine (M.subTm_comp _ _ _).trans ?_
    have hcomp_z : M.compSub l2 (M.compSub (M.wk _ (M.gstream B1))
        (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))) =
        M.compSub (M.compSub (M.wk _ (M.gstream B1'))
          (M.wk (M.ext Δ (M.later0 Z')) (M.gstream (M.subTy (M.wk Δ (M.later0 Z')) A')))) l0 := by
      rw [← M.compSub_assoc, M.liftSubEq_wk, M.compSub_assoc, M.liftSubEq_wk, ← M.compSub_assoc]
    rw [hcomp_z]
    refine (M.subTm_comp _ _ _).symm.trans ?_
    exact M.subTm_congr_heq
      (by rw [M.subTy_comp, M.liftSubEq_wk, ← M.subTy_comp, hLZ])
      rfl (M.subTm_liftSubEq_var0 σ (M.later0 Z) hLZ)
  have hhd_c : ∀ {X₁ X₂ : M.Ty false Δ2} (hX : X₁ = X₂)
      (u₁ : M.Tm Δ2 (M.gstream X₁)) (u₂ : M.Tm Δ2 (M.gstream X₂)) (hu : HEq u₁ u₂),
      HEq (M.hdStream X₁ u₁) (M.hdStream X₂ u₂) := by rintro _ _ rfl _ _ rfl; rfl
  refine (hcons hC2 _ _ ?_ _ _ ?_).trans (M.castTy_heq _ _).symm
  · rw [M.subTm_app2]
    refine M.appArr_congr hB2 hC2 ?_ ?_
    · refine M.appArr_congr hA2 (by rw [hB2, hC2]) ?_ ?_
      · refine (M.subArr2_heq _ _).trans ((M.subTm_subArr2_heq l2 _ f).trans ?_)
        rw [hl2_wk]
        exact (M.subTm_subArr2_heq _ σ f).symm.trans (M.subArr2_heq _ _).symm
      · rw [M.subTm_hdStream]
        exact hhd_c hA2 _ _ ((M.castTy_heq _ _).trans
          ((M.subTm_castTy l2 _ _).trans (hs1.trans (M.castTy_heq _ _).symm)))
    · rw [M.subTm_hdStream]
      exact hhd_c hB2 _ _ ((M.castTy_heq _ _).trans
        ((M.subTm_castTy l2 _ _).trans (hs2.trans (M.castTy_heq _ _).symm)))
  · refine (M.castTy_heq _ _).trans ((M.subTm_zipWithTail l2 _ _ _).trans ?_)
    have hzt : ∀ {X₁ X₂ Y₁ Y₂ W₁ W₂ : M.Ty false Δ2} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hW : W₁ = W₂)
        (g₁ : M.Tm Δ2 (M.later0 (M.arr (M.gstream X₁) (M.arr (M.gstream Y₁) (M.gstream W₁)))))
        (g₂ : M.Tm Δ2 (M.later0 (M.arr (M.gstream X₂) (M.arr (M.gstream Y₂) (M.gstream W₂)))))
        (hg : HEq g₁ g₂)
        (u₁ : M.Tm Δ2 (M.gstream X₁)) (u₂ : M.Tm Δ2 (M.gstream X₂)) (hu : HEq u₁ u₂)
        (v₁ : M.Tm Δ2 (M.gstream Y₁)) (v₂ : M.Tm Δ2 (M.gstream Y₂)) (hv : HEq v₁ v₂),
        HEq (M.zipWithTail g₁ u₁ v₁) (M.zipWithTail g₂ u₂ v₂) := by
      rintro _ _ _ _ _ _ rfl rfl rfl _ _ rfl _ _ rfl _ _ rfl; rfl
    exact hzt hA2 hB2 hC2 _ _ ((M.castTy_heq _ _).trans
        ((M.subTm_castTy l2 _ _).trans (hz2.trans (M.castTy_heq _ _).symm)))
      _ _ ((M.castTy_heq _ _).trans
        ((M.subTm_castTy l2 _ _).trans (hs1.trans (M.castTy_heq _ _).symm)))
      _ _ ((M.castTy_heq _ _).trans
        ((M.subTm_castTy l2 _ _).trans (hs2.trans (M.castTy_heq _ _).symm)))

theorem subTm_zipWith {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ) {A B C : M.Ty false Γ}
    (f : M.Tm Γ (M.arr A (M.arr B C))) :
    HEq (M.subTm σ (M.zipWith f)) (M.zipWith (M.subArr2 σ f)) := by
  dsimp only [zipWith]
  let Z := M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))
  let Z' := M.arr (M.gstream (M.subTy σ A)) (M.arr (M.gstream (M.subTy σ B))
    (M.gstream (M.subTy σ C)))
  have hZ : M.subTy σ Z = Z' := by
    rw [M.subTy_arr, M.subTy_arr, M.subTy_gstream, M.subTy_gstream, M.subTy_gstream]
  have hcast_eq : ∀ {α β : Type u_m} (h : α = β) (x : α), HEq (cast h x) x := by
    rintro α _ rfl x; rfl
  let f' := M.subArr2 σ f
  have hfx := M.subTm_fix σ Z (M.zipWithBody f)
    (cast (by rw [hZ]) (M.zipWithBody f'))
    ((hcast_eq _ _).trans (M.subTm_zipWithBody σ f))
  rw [hfx]
  have haux : ∀ (U₀ : M.Ty false Δ) (hU : U₀ = Z')
      (b : M.Tm (M.ext Δ (M.later0 U₀)) (M.wkTy (M.later0 U₀) U₀))
      (hb : HEq b (M.zipWithBody f')),
      HEq (M.fix U₀ b) (M.fix Z' (M.zipWithBody f')) := by
    rintro _ rfl _ rfl; rfl
  exact haux _ hZ _ (hcast_eq _ _)

/-- One-step unfolded `zipWith`:
`cons (f (hd s₁) (hd s₂)) (next[t₁ ← tl s₁, t₂ ← tl s₂]. zipWith f t₁ t₂)` (lines 711–714). -/
def zipWithStep {Γ : M.Ctx} {A B C : M.Ty false Γ}
    (f : M.Tm Γ (M.arr A (M.arr B C)))
    (s₁ : M.Tm Γ (M.gstream A)) (s₂ : M.Tm Γ (M.gstream B)) : M.Tm Γ (M.gstream C) :=
  let ξ1 := M.extDel (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁)
  let Γ1 := M.ext Γ (M.gstream A)
  let ξ2 := M.extDel ξ1 (M.wkTy (M.gstream A) (M.gstream B))
    (M.castTy (M.later_weaken (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁) (M.gstream B)).symm
      (M.tlStream B s₂))
  let Γ2 := M.ext Γ1 (M.wkTy (M.gstream A) (M.gstream B))
  let w := M.wk2 Γ (M.gstream A) (M.gstream B)
  let A2 := M.subTy w A; let B2 := M.subTy w B; let C2 := M.subTy w C
  let f2 : M.Tm Γ2 (M.arr A2 (M.arr B2 C2)) := M.subArr2 w f
  let t1 : M.Tm Γ2 (M.gstream A2) :=
    M.castTy (M.subTy_gstream w A) (M.var1 Γ (M.gstream A) (M.wkTy (M.gstream A) (M.gstream B)))
  let t2 : M.Tm Γ2 (M.gstream B2) :=
    M.castTy (by dsimp only [B2, w]; rw [M.subTy_wkTy]; exact M.subTy_gstream _ B)
      (M.var0 Γ1 (M.wkTy (M.gstream A) (M.gstream B)))
  let w1 := M.wk Γ (M.gstream A)
  let w2 := M.wk Γ1 (M.wkTy (M.gstream A) (M.gstream B))
  let hC2_ty : M.gstream C2 = M.subTy w2 (M.subTy w1 (M.gstream C)) := by
    dsimp only [C2, w]
    rw [M.subTy_gstream w1, M.subTy_gstream w2, ← M.subTy_wk2]
  let hC2 : M.later ξ2 (M.gstream C2) = M.later0 (M.gstream C) := by
    rw [hC2_ty, M.later_weaken, M.later_weaken]
  let tail : M.Tm Γ (M.later0 (M.gstream C)) :=
    M.castTy hC2 (M.next ξ2 (M.app2 (M.zipWith f2) t1 t2))
  M.consStream C (M.app2 f (M.hdStream A s₁) (M.hdStream B s₂)) tail

/-- Beta reduction of `(zipWithBody f)[pure (zipWith f) / z] s₁ s₂` to `zipWithStep f s₁ s₂`
via `appArr_lam` and `next_beta`. -/
theorem eval_zipWithBody {Γ : M.Ctx} {A B C : M.Ty false Γ}
    (f : M.Tm Γ (M.arr A (M.arr B C)))
    (s₁ : M.Tm Γ (M.gstream A)) (s₂ : M.Tm Γ (M.gstream B)) :
    M.app2 (M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
        (M.subTm (M.sub0Sub (M.pure (M.zipWith f))) (M.zipWithBody f))) s₁ s₂ =
      M.zipWithStep f s₁ s₂ := by
  apply eq_of_heq
  let Z := M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))
  let σ0 := M.sub0Sub (M.pure (M.zipWith f))
  have hA0 : M.subTy σ0 (M.subTy (M.wk Γ (M.later0 Z)) A) = A := by
    rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]
  have hB0 : M.subTy σ0 (M.subTy (M.wk Γ (M.later0 Z)) B) = B := by
    rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]
  have hC0 : M.subTy σ0 (M.subTy (M.wk Γ (M.later0 Z)) C) = C := by
    rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id]
  have hSA0 : M.subTy σ0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)) = M.gstream A := by
    rw [M.subTy_gstream, hA0]
  let τ1 := M.compSub (M.sub0Sub s₁) (M.liftSubEq σ0 _ hSA0)
  have hstep1 : HEq
      (M.appArr (M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
        (M.subTm σ0 (M.zipWithBody f))) s₁)
      (M.subTm τ1 (M.zipWithBody1 f)) := by
    have h1 : HEq (M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
          (M.subTm σ0 (M.zipWithBody f)))
        (M.lam (M.subTm (M.liftSub σ0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
          (M.zipWithBody1 f))) := by
      dsimp only [zipWithBody]
      exact (M.castTy_heq _ _).trans ((M.subTm_castTy σ0 _ _).trans (M.subTm_lam σ0 _))
    have hY0 : M.subTy (M.liftSub σ0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
        (M.wkTy (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))
          (M.arr (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) B))
            (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) C)))) =
        M.wkTy (M.subTy σ0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
          (M.arr (M.gstream B) (M.gstream C)) := by
      rw [M.subTy_wkTy, M.liftSub_wk, ← M.wkTy_subTy]
      congr 1
      rw [M.subTy_arr σ0, M.subTy_gstream σ0, M.subTy_gstream σ0, hB0, hC0]
    have hY0' : M.subTy (M.liftSubEq σ0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)) hSA0)
        (M.wkTy (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))
          (M.arr (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) B))
            (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) C)))) =
        M.wkTy (M.gstream A) (M.arr (M.gstream B) (M.gstream C)) := by
      rw [M.subTy_liftSubEq_wkTy]
      congr 1
      rw [M.subTy_arr σ0, M.subTy_gstream σ0, M.subTy_gstream σ0, hB0, hC0]
    have hbody_heq : HEq
        (M.subTm (M.liftSub σ0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))) (M.zipWithBody1 f))
        (M.subTm (M.liftSubEq σ0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)) hSA0)
          (M.zipWithBody1 f)) :=
      M.subTm_liftSub_heq_liftSubEq σ0 _ hSA0 (M.zipWithBody1 f)
    have hlam_eq : HEq (M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
        (M.subTm σ0 (M.zipWithBody f)))
        (M.lam (M.castTy hY0'
          (M.subTm (M.liftSubEq σ0 (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)) hSA0)
            (M.zipWithBody1 f)))) := by
      refine h1.trans ?_
      have haux : ∀ (X : M.Ty false Γ) (hX : X = M.gstream A)
          (Y₁ : M.Ty false (M.ext Γ X)) (hY : HEq Y₁ (M.wkTy (M.gstream A)
            (M.arr (M.gstream B) (M.gstream C))))
          (u₁ : M.Tm (M.ext Γ X) Y₁) (u₂ : M.Tm (M.ext Γ (M.gstream A))
            (M.wkTy (M.gstream A) (M.arr (M.gstream B) (M.gstream C)))) (hu : HEq u₁ u₂),
          HEq (M.lam u₁) (M.lam u₂) := by rintro _ rfl _ rfl _ _ rfl; rfl
      refine haux _ hSA0 _ ?_ _ _ (hbody_heq.trans (M.castTy_heq hY0' _).symm)
      rw [hY0]
      have hf : ∀ (X : M.Ty false Γ) (hX : X = M.gstream A),
          HEq (M.wkTy X (M.arr (M.gstream B) (M.gstream C)))
            (M.wkTy (M.gstream A) (M.arr (M.gstream B) (M.gstream C))) := by rintro _ rfl; rfl
      exact hf _ hSA0
    refine (M.appArr_congr rfl rfl hlam_eq HEq.rfl).trans ?_
    exact (M.appArr_lam _ s₁).trans ((M.subTm_castTy _ _ _).trans (M.subTm_comp _ _ _))
  have hτ1_wk : M.compSub τ1 (M.wk _ _) = σ0 := by
    dsimp only [τ1]
    rw [M.compSub_assoc, M.liftSubEq_wk, ← M.compSub_assoc, M.sub0Sub_wk, M.id_compSub]
  have hτ1_wk2 : M.compSub τ1 (M.compSub (M.wk _ _) (M.wk Γ (M.later0 Z))) = M.idSub Γ := by
    rw [← M.compSub_assoc, hτ1_wk, M.sub0Sub_wk]
  have hSB1 : M.subTy τ1 (M.gstream (M.subTy (M.wk _ _) (M.subTy (M.wk Γ (M.later0 Z)) B))) =
      M.gstream B := by
    rw [M.subTy_gstream τ1, M.subTy_comp τ1, M.subTy_comp (M.compSub τ1 _), M.compSub_assoc,
      hτ1_wk2, M.subTy_id]
  let τ2 := M.compSub (M.sub0Sub s₂) (M.liftSubEq τ1 _ hSB1)
  have hτ2_wk1 : M.compSub τ2 (M.wk _ _) = τ1 := by
    dsimp only [τ2]
    rw [M.compSub_assoc, M.liftSubEq_wk, ← M.compSub_assoc, M.sub0Sub_wk, M.id_compSub]
  have hτ2_wk : M.compSub τ2
      (M.compSub (M.wk _ _) (M.compSub (M.wk _ _) (M.wk Γ (M.later0 Z)))) = M.idSub Γ := by
    rw [← M.compSub_assoc, hτ2_wk1, hτ1_wk2]
  have hstep2 : HEq
      (M.app2 (M.castTy (by rw [M.subTy_comp, M.sub0Sub_wk, M.subTy_id])
        (M.subTm σ0 (M.zipWithBody f))) s₁ s₂)
      (M.subTm τ2 (M.zipWithBody2 f)) := by
    rw [M.app2_eq]
    have h1' : HEq (M.subTm τ1 (M.zipWithBody1 f))
        (M.lam (M.subTm (M.liftSub τ1 _) (M.zipWithBody2 f))) := by
      dsimp only [zipWithBody1]
      exact (M.subTm_castTy τ1 _ _).trans (M.subTm_lam τ1 _)
    let B1 := M.subTy (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
      (M.subTy (M.wk Γ (M.later0 Z)) B)
    let C1 := M.subTy (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
      (M.subTy (M.wk Γ (M.later0 Z)) C)
    have hY1 : M.subTy (M.liftSub τ1 (M.gstream B1)) (M.wkTy (M.gstream B1) (M.gstream C1)) =
        M.wkTy (M.subTy τ1 (M.gstream B1)) (M.gstream C) := by
      rw [M.subTy_wkTy, M.liftSub_wk, ← M.wkTy_subTy]
      apply congrArg (M.wkTy (M.subTy τ1 (M.gstream B1)))
      rw [M.subTy_gstream τ1]
      apply congrArg M.gstream
      dsimp only [C1]
      rw [M.subTy_comp τ1, M.subTy_comp (M.compSub τ1 _), M.compSub_assoc, hτ1_wk2, M.subTy_id]
    have hY1' : M.subTy (M.liftSubEq τ1 (M.gstream B1) hSB1)
          (M.wkTy (M.gstream B1) (M.gstream C1)) =
        M.wkTy (M.gstream B) (M.gstream C) := by
      rw [M.subTy_liftSubEq_wkTy]
      apply congrArg (M.wkTy (M.gstream B))
      rw [M.subTy_gstream τ1]
      apply congrArg M.gstream
      dsimp only [C1]
      rw [M.subTy_comp τ1, M.subTy_comp (M.compSub τ1 _), M.compSub_assoc, hτ1_wk2, M.subTy_id]
    have hbody2 : HEq (M.subTm (M.liftSub τ1 _) (M.zipWithBody2 f))
        (M.subTm (M.liftSubEq τ1 _ hSB1) (M.zipWithBody2 f)) :=
      M.subTm_liftSub_heq_liftSubEq τ1 _ hSB1 (M.zipWithBody2 f)
    have hlam2 : HEq (M.lam (M.subTm (M.liftSub τ1 _) (M.zipWithBody2 f)))
        (M.lam (M.castTy hY1' (M.subTm (M.liftSubEq τ1 _ hSB1) (M.zipWithBody2 f)))) := by
      have haux : ∀ (X : M.Ty false Γ) (hX : X = M.gstream B)
          (Y₁ : M.Ty false (M.ext Γ X)) (hY : HEq Y₁ (M.wkTy (M.gstream B) (M.gstream C)))
          (u₁ : M.Tm (M.ext Γ X) Y₁)
          (u₂ : M.Tm (M.ext Γ (M.gstream B)) (M.wkTy (M.gstream B) (M.gstream C)))
          (hu : HEq u₁ u₂), HEq (M.lam u₁) (M.lam u₂) := by rintro _ rfl _ rfl _ _ rfl; rfl
      refine haux _ hSB1 _ ?_ _ _ (hbody2.trans (M.castTy_heq hY1' _).symm)
      rw [hY1]
      have hf : ∀ (X : M.Ty false Γ) (hX : X = M.gstream B),
          HEq (M.wkTy X (M.gstream C)) (M.wkTy (M.gstream B) (M.gstream C)) := by rintro _ rfl; rfl
      exact hf _ hSB1
    refine (M.appArr_congr rfl rfl (hstep1.trans (h1'.trans hlam2)) HEq.rfl).trans ?_
    exact (M.appArr_lam _ s₂).trans ((M.subTm_castTy _ _ _).trans (M.subTm_comp _ _ _))
  refine hstep2.trans ?_
  dsimp only [zipWithBody2]
  refine (M.subTm_castTy τ2 _ _).trans ((M.subTm_consStream τ2 _ _ _).trans ?_)
  have hA2 : M.subTy τ2 (M.subTy (M.compSub (M.wk _ _)
      (M.compSub (M.wk _ _) (M.wk Γ (M.later0 Z)))) A) = A := by
    rw [M.subTy_comp, hτ2_wk, M.subTy_id]
  have hB2 : M.subTy τ2 (M.subTy (M.compSub (M.wk _ _)
      (M.compSub (M.wk _ _) (M.wk Γ (M.later0 Z)))) B) = B := by
    rw [M.subTy_comp, hτ2_wk, M.subTy_id]
  have hC2 : M.subTy τ2 (M.subTy (M.compSub (M.wk _ _)
      (M.compSub (M.wk _ _) (M.wk Γ (M.later0 Z)))) C) = C := by
    rw [M.subTy_comp, hτ2_wk, M.subTy_id]
  let B1 := M.subTy (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))
    (M.subTy (M.wk Γ (M.later0 Z)) B)
  have hs1_eval : HEq (M.subTm τ2 (M.wkTm (M.gstream B1)
        (M.var0 (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))))) s₁ := by
    refine (M.subTm_comp _ _ _).trans ?_
    rw [hτ2_wk1]
    exact (M.subTm_comp _ _ _).symm.trans ((M.subTm_congr_heq
      (by rw [M.subTy_comp, M.liftSubEq_wk, ← M.subTy_comp, hSA0]) rfl
      (M.subTm_liftSubEq_var0 σ0 _ hSA0)).trans (M.subTm_sub0Sub_var0 s₁))
  have hs2_eval : HEq (M.subTm τ2 (M.var0 _ (M.gstream B1))) s₂ := by
    refine (M.subTm_comp _ _ _).symm.trans ?_
    exact (M.subTm_congr_heq
      (by rw [M.subTy_comp, M.liftSubEq_wk, ← M.subTy_comp, hSB1]) rfl
      (M.subTm_liftSubEq_var0 τ1 _ hSB1)).trans (M.subTm_sub0Sub_var0 s₂)
  have hz_eval : HEq (M.subTm τ2 (M.subTm (M.compSub (M.wk _ (M.gstream B1))
        (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A))))
      (M.var0 Γ (M.later0 Z)))) (M.pure (M.zipWith f)) := by
    refine (M.subTm_comp _ _ _).trans ?_
    have hcomp_z : M.compSub τ2 (M.compSub (M.wk _ (M.gstream B1))
        (M.wk (M.ext Γ (M.later0 Z)) (M.gstream (M.subTy (M.wk Γ (M.later0 Z)) A)))) = σ0 := by
      rw [← M.compSub_assoc, hτ2_wk1, hτ1_wk]
    rw [hcomp_z]
    exact M.subTm_sub0Sub_var0 (M.pure (M.zipWith f))
  have hcons : ∀ {X₁ X₂ : M.Ty false Γ} (hX : X₁ = X₂)
      (a₁ : M.Tm Γ X₁) (a₂ : M.Tm Γ X₂) (ha : HEq a₁ a₂)
      (t₁ : M.Tm Γ (M.later0 (M.gstream X₁))) (t₂ : M.Tm Γ (M.later0 (M.gstream X₂)))
      (ht : HEq t₁ t₂), HEq (M.consStream X₁ a₁ t₁) (M.consStream X₂ a₂ t₂) := by
    rintro _ _ rfl _ _ rfl _ _ rfl; rfl
  have hhd_c : ∀ {X₁ X₂ : M.Ty false Γ} (hX : X₁ = X₂)
      (u₁ : M.Tm Γ (M.gstream X₁)) (u₂ : M.Tm Γ (M.gstream X₂)) (hu : HEq u₁ u₂),
      HEq (M.hdStream X₁ u₁) (M.hdStream X₂ u₂) := by rintro _ _ rfl _ _ rfl; rfl
  dsimp only [zipWithStep]
  refine hcons hC2 _ _ ?_ _ _ ?_
  · rw [M.subTm_app2]
    refine M.appArr_congr hB2 hC2 ?_ ?_
    · refine M.appArr_congr hA2 (by rw [hB2, hC2]) ?_ ?_
      · exact (M.subArr2_heq _ _).trans
          ((M.subTm_subArr2_heq τ2 _ f).trans (by rw [hτ2_wk]; exact M.subTm_id f))
      · rw [M.subTm_hdStream]
        exact hhd_c hA2 _ _ ((M.castTy_heq _ _).trans ((M.subTm_castTy τ2 _ _).trans hs1_eval))
    · rw [M.subTm_hdStream]
      exact hhd_c hB2 _ _ ((M.castTy_heq _ _).trans ((M.subTm_castTy τ2 _ _).trans hs2_eval))
  · refine (M.castTy_heq _ _).trans ((M.subTm_zipWithTail τ2 _ _ _).trans ?_)
    have hzt : ∀ {X₁ X₂ Y₁ Y₂ W₁ W₂ : M.Ty false Γ} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hW : W₁ = W₂)
        (g₁ : M.Tm Γ (M.later0 (M.arr (M.gstream X₁) (M.arr (M.gstream Y₁) (M.gstream W₁)))))
        (g₂ : M.Tm Γ (M.later0 (M.arr (M.gstream X₂) (M.arr (M.gstream Y₂) (M.gstream W₂)))))
        (hg : HEq g₁ g₂)
        (u₁ : M.Tm Γ (M.gstream X₁)) (u₂ : M.Tm Γ (M.gstream X₂)) (hu : HEq u₁ u₂)
        (v₁ : M.Tm Γ (M.gstream Y₁)) (v₂ : M.Tm Γ (M.gstream Y₂)) (hv : HEq v₁ v₂),
        HEq (M.zipWithTail g₁ u₁ v₁) (M.zipWithTail g₂ u₂ v₂) := by
      rintro _ _ _ _ _ _ rfl rfl rfl _ _ rfl _ _ rfl _ _ rfl; rfl
    refine (hzt hA2 hB2 hC2 _ (M.pure (M.zipWith f))
        ((M.castTy_heq _ _).trans ((M.subTm_castTy τ2 _ _).trans hz_eval))
      _ s₁ ((M.castTy_heq _ _).trans ((M.subTm_castTy τ2 _ _).trans hs1_eval))
      _ s₂ ((M.castTy_heq _ _).trans ((M.subTm_castTy τ2 _ _).trans hs2_eval))).trans ?_
    dsimp only [zipWithTail]
    refine (M.castTy_heq _ _).trans ?_
    let ξ1 := M.extDel (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁)
    let ξ2 := M.extDel ξ1 (M.wkTy (M.gstream A) (M.gstream B))
      (M.castTy (M.later_weaken (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁) (M.gstream B)).symm
        (M.tlStream B s₂))
    let w := M.wk2 Γ (M.gstream A) (M.gstream B)
    have hpure_eq : HEq (M.castTy (show M.later0 Z = M.later ξ2 (M.subTy w Z) by
        exact (M.later_weaken2 _ _ _ _ _ _).symm)
        (M.pure (M.zipWith f)))
        (M.next ξ2 (M.subTm w (M.zipWith f))) := by
      refine (M.castTy_heq _ _).trans ?_
      refine ((M.next_weaken ξ1 (M.wkTy (M.gstream A) (M.gstream B))
        (M.castTy (M.later_weaken (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁) (M.gstream B)).symm
          (M.tlStream B s₂)) (M.wkTm (M.gstream A) (M.zipWith f))).trans
        (M.next_weaken (M.emptyDel Γ) (M.gstream A) (M.tlStream A s₁) (M.zipWith f))).symm.trans ?_
      exact M.heq_next_of_eq rfl HEq.rfl HEq.rfl (heq_of_eq (M.subTy_comp _ _ Z))
        (M.subTm_comp _ _ (M.zipWith f))
    have hnext_c : ∀ (u₁ u₂ : M.Tm Γ (M.later ξ2 (M.subTy w Z))) (hu : u₁ = u₂)
        {Y : M.Ty false (M.ext (M.ext (M.ext Γ (M.gstream A))
          (M.wkTy (M.gstream A) (M.gstream B))) (M.subTy w Z))}
        (b : M.Tm _ Y),
        HEq (M.next (M.extDel ξ2 (M.subTy w Z) u₁) b)
          (M.next (M.extDel ξ2 (M.subTy w Z) u₂) b) := by rintro _ _ rfl _ _; rfl
    refine (hnext_c _ _ (eq_of_heq hpure_eq) _).trans ?_
    refine (M.next_beta ξ2 (M.subTy w Z) (M.subTm w (M.zipWith f)) _).trans ?_
    refine (M.heq_next_of_eq rfl HEq.rfl HEq.rfl
      (heq_of_eq (by
        rw [M.subTy_gstream, M.subTy_comp, ← M.compSub_assoc, M.sub0Sub_wk, M.id_compSub]))
      ?_).trans (M.castTy_heq _ _).symm
    rw [M.subTm_app2]
    have hAw : M.subTy (M.sub0Sub (M.subTm w (M.zipWith f)))
      (M.gstream (M.subTy (M.compSub (M.wk _ _) w) A)) = M.gstream (M.subTy w A) := by
      rw [M.subTy_gstream, M.subTy_comp, ← M.compSub_assoc, M.sub0Sub_wk, M.id_compSub]
    have hBw : M.subTy (M.sub0Sub (M.subTm w (M.zipWith f)))
      (M.gstream (M.subTy (M.compSub (M.wk _ _) w) B)) = M.gstream (M.subTy w B) := by
      rw [M.subTy_gstream, M.subTy_comp, ← M.compSub_assoc, M.sub0Sub_wk, M.id_compSub]
    have hCw : M.subTy (M.sub0Sub (M.subTm w (M.zipWith f)))
      (M.gstream (M.subTy (M.compSub (M.wk _ _) w) C)) = M.gstream (M.subTy w C) := by
      rw [M.subTy_gstream, M.subTy_comp, ← M.compSub_assoc, M.sub0Sub_wk, M.id_compSub]
    refine M.appArr_congr hBw hCw ?_ ?_
    · refine M.appArr_congr hAw (by rw [hBw, hCw]) ?_ ?_
      · exact (M.subArr2_heq _ _).trans ((M.subTm_castTy _ _ _).trans
          ((M.subTm_sub0Sub_var0 _).trans (M.subTm_zipWith w f)))
      · exact (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans
          (by rw [M.sub0Sub_wk]; exact (M.subTm_id _).trans (M.castTy_heq _ _).symm))
    · exact (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ _).trans
        (by rw [M.sub0Sub_wk]; exact (M.subTm_id _).trans (M.castTy_heq _ _).symm))

/-- Canonical unfold path for `zipWith f s₁ s₂`:
`Path (Str C) (zipWith f s₁ s₂) (zipWithStep f s₁ s₂)` (Section 2.4, line 717). -/
def zipWithUnfoldPath {Γ : M.Ctx} {A B C : M.Ty false Γ}
    (f : M.Tm Γ (M.arr A (M.arr B C)))
    (s₁ : M.Tm Γ (M.gstream A)) (s₂ : M.Tm Γ (M.gstream B)) :
    M.Tm Γ (M.path (M.gstream C) (M.app2 (M.zipWith f) s₁ s₂) (M.zipWithStep f s₁ s₂)) :=
  let Z := M.arr (M.gstream A) (M.arr (M.gstream B) (M.gstream C))
  let p := M.canonicalUnfoldPath Z (M.zipWithBody f)
  let pi := M.papp (M.castTy (M.subTy_path (M.wkI Γ) Z _ _) (M.subTm (M.wkI Γ) p)) (M.varI Γ)
  let body : M.Tm (M.extI Γ) (M.subTy (M.wkI Γ) (M.gstream C)) :=
    M.castTy (M.subTy_gstream (M.wkI Γ) C).symm
      (M.app2 (M.castTy (by
          rw [M.subTy_arr, M.subTy_arr, M.subTy_gstream, M.subTy_gstream, M.subTy_gstream]) pi)
        (M.castTy (M.subTy_gstream (M.wkI Γ) A) (M.subTm (M.wkI Γ) s₁))
        (M.castTy (M.subTy_gstream (M.wkI Γ) B) (M.subTm (M.wkI Γ) s₂)))
  M.plamEq body
    (by
      refine (M.subTm_castTy _ _ _).trans ?_
      rw [M.subTm_app2]
      have hA0 : M.subTy (M.subI0 Γ) (M.gstream (M.subTy (M.wkI Γ) A)) = M.gstream A := by
        rw [M.subTy_gstream, M.subTy_comp, M.subI0_wkI, M.subTy_id]
      have hB0 : M.subTy (M.subI0 Γ) (M.gstream (M.subTy (M.wkI Γ) B)) = M.gstream B := by
        rw [M.subTy_gstream, M.subTy_comp, M.subI0_wkI, M.subTy_id]
      have hC0 : M.subTy (M.subI0 Γ) (M.gstream (M.subTy (M.wkI Γ) C)) = M.gstream C := by
        rw [M.subTy_gstream, M.subTy_comp, M.subI0_wkI, M.subTy_id]
      refine M.appArr_congr hB0 hC0 ?_ ?_
      · refine M.appArr_congr hA0 (by rw [hB0, hC0]) ?_ ?_
        · refine (M.subArr2_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
          dsimp only [pi]
          rw [M.subTm_papp, M.subI_subI0_varI, M.papp_i0]
          exact (M.subTm_comp _ _ _).trans (by rw [M.subI0_wkI]; exact M.subTm_id _)
        · exact (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ s₁).trans
            (by rw [M.subI0_wkI]; exact M.subTm_id s₁))
      · exact (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ s₂).trans
          (by rw [M.subI0_wkI]; exact M.subTm_id s₂)))
    (by
      refine (M.subTm_castTy _ _ _).trans ?_
      rw [M.subTm_app2]
      have hA1 : M.subTy (M.subI1 Γ) (M.gstream (M.subTy (M.wkI Γ) A)) = M.gstream A := by
        rw [M.subTy_gstream, M.subTy_comp, M.subI1_wkI, M.subTy_id]
      have hB1 : M.subTy (M.subI1 Γ) (M.gstream (M.subTy (M.wkI Γ) B)) = M.gstream B := by
        rw [M.subTy_gstream, M.subTy_comp, M.subI1_wkI, M.subTy_id]
      have hC1 : M.subTy (M.subI1 Γ) (M.gstream (M.subTy (M.wkI Γ) C)) = M.gstream C := by
        rw [M.subTy_gstream, M.subTy_comp, M.subI1_wkI, M.subTy_id]
      refine (M.appArr_congr hB1 hC1 ?_ ?_).trans (heq_of_eq (M.eval_zipWithBody f s₁ s₂))
      · refine M.appArr_congr hA1 (by rw [hB1, hC1]) ?_ ?_
        · refine (M.subArr2_heq _ _).trans ((M.subTm_castTy _ _ _).trans ?_)
          dsimp only [pi]
          rw [M.subTm_papp, M.subI_subI1_varI, M.papp_i1]
          exact (M.subTm_comp _ _ _).trans (by rw [M.subI1_wkI]; exact M.subTm_id _)
        · exact (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ s₁).trans
            (by rw [M.subI1_wkI]; exact M.subTm_id s₁))
      · exact (M.subTm_castTy _ _ _).trans ((M.subTm_comp _ _ s₂).trans
          (by rw [M.subI1_wkI]; exact M.subTm_id s₂)))

/-! ### Proposition `prop:zipwith-preserves-comm` (Section 2.4, lines 685–744) -/

/-- Internal commutativity type `(x : A) → (y : A) → Path B (g x y) (g y x)` for a curried binary
function `g : A → A → B` (Section 2.4, lines 686–694). -/
def isCommTy {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    (g : M.Tm Γ (M.arr A (M.arr A B))) : M.Ty ℓ Γ :=
  let Γ1 := M.ext Γ A
  let Γ2 := M.ext Γ1 (M.wkTy A A)
  let w := M.wk2 Γ A A
  let g2 : M.Tm Γ2 (M.arr (M.subTy w A) (M.arr (M.subTy w A) (M.subTy w B))) := M.subArr2 w g
  let x : M.Tm Γ2 (M.subTy w A) := M.var1 Γ A (M.wkTy A A)
  let y : M.Tm Γ2 (M.subTy w A) := M.castTy (M.subTy_comp _ _ A) (M.var0 Γ1 (M.wkTy A A))
  M.pi A (M.pi (M.wkTy A A) (M.path (M.subTy w B) (M.app2 g2 x y) (M.app2 g2 y x)))

/-- Introduce a commutativity witness in `M.isCommTy g` from a pointwise path body. -/
def mkIsComm {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    {g : M.Tm Γ (M.arr A (M.arr A B))}
    (body : M.Tm (M.ext (M.ext Γ A) (M.wkTy A A))
      (M.path (M.subTy (M.wk2 Γ A A) B)
        (M.app2 (M.subArr2 (M.wk2 Γ A A) g) (M.var1 Γ A (M.wkTy A A))
          (M.castTy (M.subTy_comp _ _ A) (M.var0 (M.ext Γ A) (M.wkTy A A))))
        (M.app2 (M.subArr2 (M.wk2 Γ A A) g)
          (M.castTy (M.subTy_comp _ _ A) (M.var0 (M.ext Γ A) (M.wkTy A A)))
          (M.var1 Γ A (M.wkTy A A))))) : M.Tm Γ (M.isCommTy g) :=
  M.lam (M.lam body)

theorem subTy_isCommTy {ℓ : Bool} {Δ Γ : M.Ctx} (σ : M.Sub Δ Γ)
    {A B : M.Ty ℓ Γ} (g : M.Tm Γ (M.arr A (M.arr A B))) :
    M.subTy σ (M.isCommTy g) = M.isCommTy (M.subArr2 σ g) := by
  dsimp only [isCommTy]
  rw [M.subTy_pi, M.subTy_pi]
  have hAA : M.subTy (M.liftSub σ A) (M.wkTy A A) = M.wkTy (M.subTy σ A) (M.subTy σ A) := by
    rw [M.subTy_comp, M.liftSub_wk, ← M.subTy_comp]
  let l1 := M.liftSub σ A
  let l2 := M.liftSubEq l1 (M.wkTy A A) hAA
  have hl2_wk : M.compSub l2 (M.wk2 Γ A A) = M.compSub (M.wk2 Δ (M.subTy σ A) (M.subTy σ A)) σ := by
    rw [M.compSub_wk2, M.liftSubEq_wk, M.compSub_assoc, M.liftSub_wk, ← M.wk2_compSub]
  have hpi : ∀ {X₁ X₂ : M.Ty ℓ (M.ext Δ (M.subTy σ A))} (hX : X₁ = X₂)
      {Y₁ : M.Ty ℓ (M.ext (M.ext Δ (M.subTy σ A)) X₁)}
      {Y₂ : M.Ty ℓ (M.ext (M.ext Δ (M.subTy σ A)) X₂)} (hY : HEq Y₁ Y₂),
      M.pi X₁ Y₁ = M.pi X₂ Y₂ := by rintro _ _ rfl _ _ rfl; rfl
  congr 1
  refine hpi hAA ?_
  let wΓ := M.wk2 Γ A A
  let wΔ := M.wk2 Δ (M.subTy σ A) (M.subTy σ A)
  let gΓ := M.subArr2 wΓ g
  let xΓ := M.var1 Γ A (M.wkTy A A)
  let yΓ := M.castTy (M.subTy_comp _ _ A) (M.var0 (M.ext Γ A) (M.wkTy A A))
  let gΔ := M.subArr2 wΔ (M.subArr2 σ g)
  let xΔ := M.var1 Δ (M.subTy σ A) (M.wkTy (M.subTy σ A) (M.subTy σ A))
  let yΔ := M.castTy (M.subTy_comp _ _ (M.subTy σ A))
    (M.var0 (M.ext Δ (M.subTy σ A)) (M.wkTy (M.subTy σ A) (M.subTy σ A)))
  have hstep : ∀ (X : M.Ty ℓ (M.ext Δ (M.subTy σ A)))
      (hX : X = M.wkTy (M.subTy σ A) (M.subTy σ A))
      (ρ : M.Sub (M.ext (M.ext Δ (M.subTy σ A)) X) (M.ext (M.ext Γ A) (M.wkTy A A)))
      (hρ : HEq ρ l2),
      HEq (M.subTy ρ (M.path (M.subTy wΓ B) (M.app2 gΓ xΓ yΓ) (M.app2 gΓ yΓ xΓ)))
        (M.path (M.subTy wΔ (M.subTy σ B)) (M.app2 gΔ xΔ yΔ) (M.app2 gΔ yΔ xΔ)) := by
    rintro _ rfl _ rfl
    apply heq_of_eq
    rw [M.subTy_path]
    have hA2 : M.subTy l2 (M.subTy wΓ A) = M.subTy wΔ (M.subTy σ A) := by
      rw [M.subTy_comp, hl2_wk, ← M.subTy_comp]
    have hB2 : M.subTy l2 (M.subTy wΓ B) = M.subTy wΔ (M.subTy σ B) := by
      rw [M.subTy_comp, hl2_wk, ← M.subTy_comp]
    have hg2 : HEq (M.subArr2 l2 gΓ) gΔ := by
      refine (M.subArr2_heq _ _).trans ((M.subTm_subArr2_heq l2 wΓ g).trans ?_)
      rw [hl2_wk]
      exact (M.subTm_subArr2_heq wΔ σ g).symm.trans (M.subArr2_heq _ _).symm
    have hx2 : HEq (M.subTm l2 xΓ) xΔ := by
      dsimp only [xΓ, xΔ]
      refine (M.subTm_congr_heq (M.subTy_comp _ _ A).symm rfl (M.var1_heq_wkTm_var0 _ _ _)).trans ?_
      refine (M.subTm_comp _ _ _).trans ?_
      rw [M.liftSubEq_wk]
      refine (M.subTm_comp _ _ _).symm.trans ?_
      exact (M.wkTm_subTm_liftSub_var0 σ A _).trans (M.var1_heq_wkTm_var0 _ _ _).symm
    have hy2 : HEq (M.subTm l2 yΓ) yΔ := by
      dsimp only [yΓ, yΔ]
      exact (M.subTm_castTy l2 _ _).trans ((M.subTm_liftSubEq_var0 l1 (M.wkTy A A) hAA).trans
        (M.castTy_heq _ _).symm)
    refine M.path_eq_of_heq hB2 ?_ ?_
    · rw [M.subTm_app2]
      exact M.appArr_congr hA2 hB2 (M.appArr_congr hA2 (by rw [hA2, hB2]) hg2 hx2) hy2
    · rw [M.subTm_app2]
      exact M.appArr_congr hA2 hB2 (M.appArr_congr hA2 (by rw [hA2, hB2]) hg2 hy2) hx2
  exact hstep _ hAA _ (M.liftSubEq_heq l1 (M.wkTy A A) hAA).symm

/-- Apply a commutativity witness `c : isCommTy g` to two arguments `a, b : A`. -/
def isCommApp {ℓ : Bool} {Γ : M.Ctx} {A B : M.Ty ℓ Γ}
    {g : M.Tm Γ (M.arr A (M.arr A B))} (c : M.Tm Γ (M.isCommTy g))
    (a b : M.Tm Γ A) : M.Tm Γ (M.path B (M.app2 g a b) (M.app2 g b a)) :=
  let c1 := M.app c a
  let b' : M.Tm Γ (M.subTy (M.sub0Sub a) (M.wkTy A A)) :=
    M.castTy (show A = M.subTy (M.sub0Sub a) (M.wkTy A A) by
      rw [M.subTy_wkTy, M.sub0Sub_wk, M.subTy_id]) b
  let raw := M.app (M.castTy (M.subTy_pi (M.sub0Sub a) (M.wkTy A A) _) c1) b'
  let τ := M.extSub (M.sub0Sub a) b'
  have hτ_wk2 : M.compSub τ (M.wk2 Γ A A) = M.idSub Γ := by
    dsimp only [τ]
    rw [M.compSub_wk2, M.extSub_wk, M.sub0Sub_wk]
  M.castTy (by
    rw [M.subTy_comp, M.compSub_sub0Sub_liftSub]
    change M.subTy τ (M.path (M.subTy (M.wk2 Γ A A) B) _ _) = _
    rw [M.subTy_path]
    have hA0 : M.subTy τ (M.subTy (M.wk2 Γ A A) A) = A := by
      rw [M.subTy_comp, hτ_wk2, M.subTy_id]
    have hB0 : M.subTy τ (M.subTy (M.wk2 Γ A A) B) = B := by
      rw [M.subTy_comp, hτ_wk2, M.subTy_id]
    have hg0 : HEq (M.subArr2 τ (M.subArr2 (M.wk2 Γ A A) g)) g :=
      (M.subArr2_heq _ _).trans ((M.subTm_subArr2_heq τ (M.wk2 Γ A A) g).trans
        (by rw [hτ_wk2]; exact M.subTm_id g))
    have hx0 : HEq (M.subTm τ (M.var1 Γ A (M.wkTy A A))) a := by
      refine (M.subTm_congr_heq (M.subTy_comp _ _ A).symm rfl
        (M.var1_heq_wkTm_var0 Γ A _)).trans ((M.subTm_comp _ _ _).trans ?_)
      dsimp only [τ]; rw [M.extSub_wk]; exact M.subTm_sub0Sub_var0 a
    have hy0 : HEq (M.subTm τ
        (M.castTy (M.subTy_comp _ _ A) (M.var0 (M.ext Γ A) (M.wkTy A A)))) b :=
      (M.subTm_castTy _ _ _).trans ((M.subTm_extSub_var0 _ b').trans (M.castTy_heq _ b))
    refine M.path_eq_of_heq hB0 ?_ ?_
    · rw [M.subTm_app2]
      exact M.appArr_congr hA0 hB0 (M.appArr_congr hA0 (by rw [hA0, hB0]) hg0 hx0) hy0
    · rw [M.subTm_app2]
      exact M.appArr_congr hA0 hB0 (M.appArr_congr hA0 (by rw [hA0, hB0]) hg0 hy0) hx0)
    raw

/-- Proposition `prop:zipwith-preserves-comm` (Section 2.4, lines 685–744):
if `f : A → A → B` is commutative, then `zipWith f : Str A → Str A → Str B` is commutative. -/
def zipWith_preserves_comm {Γ : M.Ctx} {A B : M.Ty false Γ}
    (f : M.Tm Γ (M.arr A (M.arr A B))) (c : M.Tm Γ (M.isCommTy f)) :
    M.Tm Γ (M.isCommTy (M.zipWith f)) :=
  let Goal : M.Ty false Γ := M.isCommTy (M.zipWith f)
  let Γih := M.ext Γ (M.later0 Goal)
  let wih := M.wk Γ (M.later0 Goal)
  let Aih := M.subTy wih A
  let Bih := M.subTy wih B
  let fih : M.Tm Γih (M.arr Aih (M.arr Aih Bih)) := M.subArr2 wih f
  have hGoal_ih : M.subTy wih Goal = M.isCommTy (M.zipWith fih) := by
    dsimp only [Goal]
    rw [M.subTy_isCommTy]
    have haux : ∀ {S₁ S₂ T₁ T₂ : M.Ty false Γih} (hS : S₁ = S₂) (hT : T₁ = T₂)
        (g₁ : M.Tm Γih (M.arr S₁ (M.arr S₁ T₁))) (g₂ : M.Tm Γih (M.arr S₂ (M.arr S₂ T₂)))
        (hg : HEq g₁ g₂), M.isCommTy g₁ = M.isCommTy g₂ := by
      rintro _ _ _ _ rfl rfl _ _ rfl; rfl
    exact haux (M.subTy_gstream wih A) (M.subTy_gstream wih B) _ (M.zipWith fih)
      ((M.subArr2_heq wih _).trans (M.subTm_zipWith wih f))
  let SAih := M.gstream Aih
  let Γ1 := M.ext Γih SAih
  let Γ2 := M.ext Γ1 (M.wkTy SAih SAih)
  let w2 := M.wk2 Γih SAih SAih
  let w_all := M.compSub w2 wih
  let A2 := M.subTy w_all A
  let B2 := M.subTy w_all B
  let f2 : M.Tm Γ2 (M.arr A2 (M.arr A2 B2)) := M.subArr2 w_all f
  let c2 : M.Tm Γ2 (M.isCommTy f2) := M.castTy (M.subTy_isCommTy w_all f) (M.subTm w_all c)
  let s1 : M.Tm Γ2 (M.gstream A2) :=
    M.castTy (by dsimp only [SAih, A2, Aih, w_all]; rw [M.subTy_gstream, M.subTy_comp])
      (M.var1 Γih SAih (M.wkTy SAih SAih))
  let s2 : M.Tm Γ2 (M.gstream A2) :=
    M.castTy (by
      dsimp only [SAih, A2, Aih, w_all, w2]
      rw [M.subTy_wkTy, M.subTy_gstream, M.subTy_comp])
      (M.var0 Γ1 (M.wkTy SAih SAih))
  let ih2 : M.Tm Γ2 (M.later0 (M.isCommTy (M.zipWith f2))) :=
    M.castTy (by
      dsimp only [Goal, w_all]
      rw [M.subTy_wkTy, M.subTy_later0, M.subTy_isCommTy]
      have haux : ∀ {S₁ S₂ T₁ T₂ : M.Ty false Γ2} (hS : S₁ = S₂) (hT : T₁ = T₂)
          (g₁ : M.Tm Γ2 (M.arr S₁ (M.arr S₁ T₁))) (g₂ : M.Tm Γ2 (M.arr S₂ (M.arr S₂ T₂)))
          (hg : HEq g₁ g₂), M.later0 (M.isCommTy g₁) = M.later0 (M.isCommTy g₂) := by
        rintro _ _ _ _ rfl rfl _ _ rfl; rfl
      exact haux (M.subTy_gstream w_all A) (M.subTy_gstream w_all B) _ (M.zipWith f2)
        ((M.subArr2_heq w_all _).trans (M.subTm_zipWith w_all f)))
      (M.subTm w2 (M.var0 Γ (M.later0 Goal)))
  let Γ2i := M.extI Γ2
  let wi := M.wkI Γ2
  let A2i := M.subTy wi A2; let B2i := M.subTy wi B2
  let f2i : M.Tm Γ2i (M.arr A2i (M.arr A2i B2i)) := M.subArr2 wi f2
  let s1i : M.Tm Γ2i (M.gstream A2i) := M.castTy (M.subTy_gstream wi A2) (M.subTm wi s1)
  let s2i : M.Tm Γ2i (M.gstream A2i) := M.castTy (M.subTy_gstream wi A2) (M.subTm wi s2)
  let ihi : M.Tm Γ2i (M.later0 (M.isCommTy (M.zipWith f2i))) :=
    M.castTy (by
      rw [M.subTy_later0, M.subTy_isCommTy]
      have haux : ∀ {S₁ S₂ T₁ T₂ : M.Ty false Γ2i} (hS : S₁ = S₂) (hT : T₁ = T₂)
          (g₁ : M.Tm Γ2i (M.arr S₁ (M.arr S₁ T₁))) (g₂ : M.Tm Γ2i (M.arr S₂ (M.arr S₂ T₂)))
          (hg : HEq g₁ g₂), M.later0 (M.isCommTy g₁) = M.later0 (M.isCommTy g₂) := by
        rintro _ _ _ _ rfl rfl _ _ rfl; rfl
      exact haux (M.subTy_gstream wi A2) (M.subTy_gstream wi B2) _ (M.zipWith f2i)
        ((M.subArr2_heq wi _).trans (M.subTm_zipWith wi f2)))
      (M.subTm wi ih2)
  let hd_path : M.Tm Γ2i B2i :=
    M.papp (M.castTy (M.subTy_path wi B2 _ _)
      (M.subTm wi (M.isCommApp c2 (M.hdStream A2 s1) (M.hdStream A2 s2)))) (M.varI Γ2)
  let ξv1 := M.extDel (M.emptyDel Γ2i) (M.gstream A2i) (M.tlStream A2i s1i)
  let Δv1 := M.ext Γ2i (M.gstream A2i)
  let ξv2 := M.extDel ξv1 (M.wkTy (M.gstream A2i) (M.gstream A2i))
    (M.castTy (M.later_weaken (M.emptyDel Γ2i) (M.gstream A2i) (M.tlStream A2i s1i)
      (M.gstream A2i)).symm (M.tlStream A2i s2i))
  let Δv2 := M.ext Δv1 (M.wkTy (M.gstream A2i) (M.gstream A2i))
  let wv2 := M.wk2 Γ2i (M.gstream A2i) (M.gstream A2i)
  let IH_ty := M.isCommTy (M.zipWith f2i)
  have hIH2 : M.later ξv2 (M.subTy wv2 IH_ty) = M.later0 IH_ty :=
    M.later_weaken2 _ _ _ _ _ _
  let ξv3 := M.extDel ξv2 (M.subTy wv2 IH_ty) (M.castTy hIH2.symm ihi)
  let Δv3 := M.ext Δv2 (M.subTy wv2 IH_ty)
  let wv3 := M.wk Δv2 (M.subTy wv2 IH_ty)
  let wv := M.compSub wv3 wv2
  let Av := M.subTy wv A2i; let Bv := M.subTy wv B2i
  let fv : M.Tm Δv3 (M.arr Av (M.arr Av Bv)) := M.subArr2 wv f2i
  let qv : M.Tm Δv3 (M.isCommTy (M.zipWith fv)) :=
    M.castTy (by
      dsimp only [IH_ty, wv]
      rw [M.subTy_comp, M.subTy_isCommTy]
      have haux : ∀ {S₁ S₂ T₁ T₂ : M.Ty false Δv3} (hS : S₁ = S₂) (hT : T₁ = T₂)
          (g₁ : M.Tm Δv3 (M.arr S₁ (M.arr S₁ T₁))) (g₂ : M.Tm Δv3 (M.arr S₂ (M.arr S₂ T₂)))
          (hg : HEq g₁ g₂), M.isCommTy g₁ = M.isCommTy g₂ := by rintro _ _ _ _ rfl rfl _ _ rfl; rfl
      exact haux (M.subTy_gstream wv A2i) (M.subTy_gstream wv B2i) _ (M.zipWith fv)
        ((M.subArr2_heq wv _).trans (M.subTm_zipWith wv f2i)))
      (M.var0 Δv2 (M.subTy wv2 IH_ty))
  let t1v : M.Tm Δv3 (M.gstream Av) :=
    M.castTy (by
      dsimp only [Av, wv, wv2]
      rw [M.wkTy_subTy, M.subTy_gstream])
      (M.wkTm (M.subTy wv2 IH_ty)
        (M.var1 Γ2i (M.gstream A2i) (M.wkTy (M.gstream A2i) (M.gstream A2i))))
  let t2v : M.Tm Δv3 (M.gstream Av) :=
    M.castTy (by
      dsimp only [Av, wv, wv2]
      rw [M.wkTy_subTy, M.subTy_comp, M.compSub_assoc, M.subTy_gstream])
      (M.wkTm (M.subTy wv2 IH_ty) (M.var0 Δv1 (M.wkTy (M.gstream A2i) (M.gstream A2i))))
  let rv : M.ITm Δv3 := M.subI wv (M.varI Γ2)
  let wv1 := M.wk Γ2i (M.gstream A2i)
  let wv2_s := M.wk Δv1 (M.wkTy (M.gstream A2i) (M.gstream A2i))
  have hBv_ty : M.gstream Bv = M.subTy wv3 (M.subTy wv2_s (M.subTy wv1 (M.gstream B2i))) := by
    dsimp only [Bv, wv, wv2]
    rw [M.subTy_gstream wv1, M.subTy_gstream wv2_s, M.subTy_gstream wv3, ← M.subTy_wk2,
      M.subTy_comp wv3]
  have hBv : M.later ξv3 (M.gstream Bv) = M.later0 (M.gstream B2i) := by
    rw [hBv_ty, M.later_weaken, M.later_weaken, M.later_weaken]
  let v_tail : M.Tm Γ2i (M.later0 (M.gstream B2i)) :=
    M.castTy hBv (M.next ξv3 (M.papp (M.isCommApp qv t1v t2v) rv))
  let v_body : M.Tm Γ2i (M.subTy wi (M.gstream B2)) :=
    M.castTy (M.subTy_gstream wi B2).symm (M.consStream B2i hd_path v_tail)
  have htail_step : ∀ (σ : M.Sub Γ2 Γ2i) (hσw : M.compSub σ wi = M.idSub Γ2)
      (hswap : Bool),
      (M.subI σ (M.varI Γ2) = if hswap then M.i1 Γ2 else M.i0 Γ2) →
      HEq (M.subTm σ v_tail)
        (let ξ1 := M.extDel (M.emptyDel Γ2) (M.gstream A2)
            (M.tlStream A2 (if hswap then s2 else s1))
         let ξ2 := M.extDel ξ1 (M.wkTy (M.gstream A2) (M.gstream A2))
            (M.castTy (M.later_weaken (M.emptyDel Γ2) (M.gstream A2) _ (M.gstream A2)).symm
              (M.tlStream A2 (if hswap then s1 else s2)))
         let w := M.wk2 Γ2 (M.gstream A2) (M.gstream A2)
         let f' := M.subArr2 w f2
         let t1 : M.Tm _ (M.gstream (M.subTy w A2)) :=
            M.castTy (M.subTy_gstream w A2)
              (M.var1 Γ2 (M.gstream A2) (M.wkTy (M.gstream A2) (M.gstream A2)))
         let t2 : M.Tm _ (M.gstream (M.subTy w A2)) :=
            M.castTy ((M.subTy_comp _ _ (M.gstream A2)).trans (M.subTy_gstream w A2))
              (M.var0 (M.ext Γ2 (M.gstream A2)) (M.wkTy (M.gstream A2) (M.gstream A2)))
         M.next ξ2 (M.app2 (M.zipWith f') t1 t2)) := by
    intro σ hσw hswap hrσ
    dsimp only [v_tail]
    refine (M.subTm_castTy σ _ _).trans ?_
    have hAσ : M.subTy σ A2i = A2 := by rw [M.subTy_comp, hσw, M.subTy_id]
    have hBσ : M.subTy σ B2i = B2 := by rw [M.subTy_comp, hσw, M.subTy_id]
    have hSAσ : M.subTy σ (M.gstream A2i) = M.gstream A2 := by rw [M.subTy_gstream, hAσ]
    have hs1σ : HEq (M.subTm σ s1i) s1 :=
      (M.subTm_castTy σ _ _).trans ((M.subTm_comp _ _ s1).trans (by rw [hσw]; exact M.subTm_id s1))
    have hs2σ : HEq (M.subTm σ s2i) s2 :=
      (M.subTm_castTy σ _ _).trans ((M.subTm_comp _ _ s2).trans (by rw [hσw]; exact M.subTm_id s2))
    have htl_c : ∀ {X₁ X₂ : M.Ty false Γ2} (hX : X₁ = X₂)
        (u₁ : M.Tm Γ2 (M.gstream X₁)) (u₂ : M.Tm Γ2 (M.gstream X₂)) (hu : HEq u₁ u₂),
        HEq (M.tlStream X₁ u₁) (M.tlStream X₂ u₂) := by rintro _ _ rfl _ _ rfl; rfl
    have htl1 : HEq (M.subTm σ (M.tlStream A2i s1i)) (M.tlStream A2 s1) :=
      (M.subTm_tlStream σ A2i s1i).trans (htl_c hAσ _ s1 ((M.castTy_heq _ _).trans hs1σ))
    have htl2 : HEq (M.subTm σ (M.tlStream A2i s2i)) (M.tlStream A2 s2) :=
      (M.subTm_tlStream σ A2i s2i).trans (htl_c hAσ _ s2 ((M.castTy_heq _ _).trans hs2σ))
    let ξe1 := M.extDel (M.emptyDel Γ2) (M.gstream A2) (M.tlStream A2 s1)
    have hsp1 := M.subDel_ext_spec σ (M.emptyDel Γ2i) (M.gstream A2i) (M.tlStream A2i s1i)
      (M.subDel_empty_ctx σ) (M.subDel_empty_proj σ) (M.subDel_empty σ) (M.liftDel_empty σ)
      hSAσ htl1
    let l1 := M.liftSubEq σ (M.gstream A2i) hSAσ
    have hSA2 : M.subTy l1 (M.wkTy (M.gstream A2i) (M.gstream A2i)) =
        M.wkTy (M.gstream A2) (M.gstream A2) := by
      rw [M.subTy_comp, M.liftSubEq_wk, ← M.subTy_comp, hSAσ]
    let t2v_orig : M.Tm Γ2i (M.later ξv1 (M.wkTy (M.gstream A2i) (M.gstream A2i))) :=
      M.castTy (M.later_weaken (M.emptyDel Γ2i) (M.gstream A2i) (M.tlStream A2i s1i)
        (M.gstream A2i)).symm (M.tlStream A2i s2i)
    let t2e_img : M.Tm Γ2 (M.later ξe1 (M.wkTy (M.gstream A2) (M.gstream A2))) :=
      M.castTy (M.later_weaken (M.emptyDel Γ2) (M.gstream A2) (M.tlStream A2 s1)
        (M.gstream A2)).symm (M.tlStream A2 s2)
    let ξe2 := M.extDel ξe1 (M.wkTy (M.gstream A2) (M.gstream A2)) t2e_img
    have hsp2 := M.subDel_ext_spec σ ξv1 (M.wkTy (M.gstream A2i) (M.gstream A2i)) t2v_orig
      hsp1.1 hsp1.2.1 hsp1.2.2.1 hsp1.2.2.2 hSA2 (t' := t2e_img)
      ((M.subTm_castTy σ _ _).trans (htl2.trans (M.castTy_heq _ _).symm))
    let l2 := M.liftSubEq l1 (M.wkTy (M.gstream A2i) (M.gstream A2i)) hSA2
    have hl2_wk : M.compSub l2 wv2 = M.compSub (M.wk2 Γ2 (M.gstream A2) (M.gstream A2)) σ := by
      dsimp only [wv2]
      rw [M.compSub_wk2, M.liftSubEq_wk, M.compSub_assoc, M.liftSubEq_wk, ← M.wk2_compSub]
    have hIH_σ : M.subTy σ IH_ty = M.isCommTy (M.zipWith f2) := by
      dsimp only [IH_ty]
      rw [M.subTy_isCommTy]
      have haux : ∀ {S₁ S₂ T₁ T₂ : M.Ty false Γ2} (hS : S₁ = S₂) (hT : T₁ = T₂)
          (g₁ : M.Tm Γ2 (M.arr S₁ (M.arr S₁ T₁))) (g₂ : M.Tm Γ2 (M.arr S₂ (M.arr S₂ T₂)))
          (hg : HEq g₁ g₂), M.isCommTy g₁ = M.isCommTy g₂ := by rintro _ _ _ _ rfl rfl _ _ rfl; rfl
      refine haux hSAσ (by rw [M.subTy_gstream, hBσ]) _ (M.zipWith f2)
        ((M.subArr2_heq σ _).trans ((M.subTm_zipWith σ f2i).trans ?_))
      have hzw : ∀ {X₁ X₂ Y₁ Y₂ : M.Ty false Γ2} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
          (g₁ : M.Tm Γ2 (M.arr X₁ (M.arr X₁ Y₁))) (g₂ : M.Tm Γ2 (M.arr X₂ (M.arr X₂ Y₂)))
          (hg : HEq g₁ g₂), HEq (M.zipWith g₁) (M.zipWith g₂) := by
        rintro _ _ _ _ rfl rfl _ _ rfl; rfl
      exact hzw hAσ hBσ _ f2
        ((M.subArr2_heq σ _).trans ((M.subTm_subArr2_heq σ wi f2).trans
          (by rw [hσw]; exact M.subTm_id f2)))
    let we2 := M.wk2 Γ2 (M.gstream A2) (M.gstream A2)
    have hIH2_σ : M.subTy l2 (M.subTy wv2 IH_ty) = M.subTy we2 (M.isCommTy (M.zipWith f2)) := by
      rw [M.subTy_comp, hl2_wk, ← M.subTy_comp, hIH_σ]
    have hIH_w : M.later ξe2 (M.subTy we2 (M.isCommTy (M.zipWith f2))) =
        M.later0 (M.isCommTy (M.zipWith f2)) :=
      M.later_weaken2 _ _ _ _ _ _
    let ih_orig : M.Tm Γ2i (M.later ξv2 (M.subTy wv2 IH_ty)) := M.castTy hIH2.symm ihi
    let ihe : M.Tm Γ2 (M.later ξe2 (M.subTy we2 (M.isCommTy (M.zipWith f2)))) :=
      M.castTy hIH_w.symm ih2
    have hihσ : HEq (M.subTm σ ihi) ih2 :=
      (M.subTm_castTy σ _ _).trans ((M.subTm_comp _ _ ih2).trans
        (by rw [hσw]; exact M.subTm_id ih2))
    have hsp3 := M.subDel_ext_spec σ ξv2 (M.subTy wv2 IH_ty) ih_orig
      hsp2.1 hsp2.2.1 hsp2.2.2.1 hsp2.2.2.2 hIH2_σ (t' := ihe)
      ((M.subTm_castTy σ _ _).trans (hihσ.trans (M.castTy_heq _ _).symm))
    let l3 := M.liftSubEq l2 (M.subTy wv2 IH_ty) hIH2_σ
    let Δe2 := M.ext (M.ext Γ2 (M.gstream A2)) (M.wkTy (M.gstream A2) (M.gstream A2))
    let we3 := M.wk Δe2 (M.subTy we2 (M.isCommTy (M.zipWith f2)))
    have hl3_wk : M.compSub l3 wv = M.compSub (M.compSub we3 we2) σ := by
      dsimp only [wv]; rw [← M.compSub_assoc, M.liftSubEq_wk, M.compSub_assoc, hl2_wk,
        ← M.compSub_assoc]
    have hl3_w3 : M.compSub l3 wv3 = M.compSub we3 l2 := M.liftSubEq_wk _ _ _
    let fe := M.subArr2 we2 f2
    let t1e : M.Tm Δe2 (M.gstream (M.subTy we2 A2)) :=
      M.castTy (M.subTy_gstream we2 A2)
        (M.var1 Γ2 (M.gstream A2) (M.wkTy (M.gstream A2) (M.gstream A2)))
    let t2e : M.Tm Δe2 (M.gstream (M.subTy we2 A2)) :=
      M.castTy ((M.subTy_comp _ _ (M.gstream A2)).trans (M.subTy_gstream we2 A2))
        (M.var0 (M.ext Γ2 (M.gstream A2)) (M.wkTy (M.gstream A2) (M.gstream A2)))
    let body_e : M.Tm Δe2 (M.gstream (M.subTy we2 B2)) :=
      if hswap then M.app2 (M.zipWith fe) t2e t1e else M.app2 (M.zipWith fe) t1e t2e
    have hBe : M.subTy l3 (M.gstream Bv) = M.wkTy (M.subTy we2 (M.isCommTy (M.zipWith f2)))
        (M.gstream (M.subTy we2 B2)) := by
      dsimp only [Bv]
      refine (M.subTy_gstream l3 _).trans ((congrArg M.gstream ?_).trans (M.wkTy_gstream _ _).symm)
      rw [M.subTy_comp l3, hl3_wk, ← M.subTy_comp (M.compSub we3 we2) σ, hBσ, M.wkTy_subTy]
    have hbody_eq : HEq (M.subTm l3 (M.papp (M.isCommApp qv t1v t2v) rv))
        (M.wkTm (M.subTy we2 (M.isCommTy (M.zipWith f2))) body_e) := by
      rw [M.subTm_papp]
      have hrv : M.subI l3 rv = if hswap then M.i1 _ else M.i0 _ := by
        dsimp only [rv]; rw [M.subI_comp, hl3_wk, ← M.subI_comp, hrσ]
        cases hswap <;> simp only [Bool.false_eq_true, ↓reduceIte, M.subI_i0, M.subI_i1]
      have hsub_app : HEq (M.subTm l3 (M.app2 (M.zipWith fv) t1v t2v))
          (M.wkTm (M.subTy we2 (M.isCommTy (M.zipWith f2))) (M.app2 (M.zipWith fe) t1e t2e)) ∧
          HEq (M.subTm l3 (M.app2 (M.zipWith fv) t2v t1v))
          (M.wkTm (M.subTy we2 (M.isCommTy (M.zipWith f2))) (M.app2 (M.zipWith fe) t2e t1e)) := by
        have hAv : M.subTy l3 (M.gstream Av) = M.subTy we3 (M.gstream (M.subTy we2 A2)) := by
          dsimp only [Av]
          rw [M.subTy_gstream l3, M.subTy_gstream we3]
          apply congrArg M.gstream
          rw [M.subTy_comp l3, hl3_wk, ← M.subTy_comp (M.compSub we3 we2) σ, hAσ,
            M.subTy_comp we3 we2]
        have hBv' : M.subTy l3 (M.gstream Bv) = M.subTy we3 (M.gstream (M.subTy we2 B2)) := hBe
        have hzf : HEq (M.subTm l3 (M.zipWith fv)) (M.subTm we3 (M.zipWith fe)) := by
          refine (M.subTm_zipWith l3 fv).trans ((M.subTm_zipWith we3 fe).trans ?_).symm
          let Δe3 := M.ext Δe2 (M.subTy we2 (M.isCommTy (M.zipWith f2)))
          have hzw : ∀ {X₁ X₂ Y₁ Y₂ : M.Ty false Δe3} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
              (g₁ : M.Tm Δe3 (M.arr X₁ (M.arr X₁ Y₁))) (g₂ : M.Tm Δe3 (M.arr X₂ (M.arr X₂ Y₂)))
              (hg : HEq g₁ g₂), HEq (M.zipWith g₁) (M.zipWith g₂) := by
            rintro _ _ _ _ rfl rfl _ _ rfl; rfl
          have hX_eq : M.subTy we3 (M.subTy we2 A2) = M.subTy l3 Av := by
            dsimp only [Av]
            rw [M.subTy_comp we3 we2 A2, M.subTy_comp l3 wv A2i, hl3_wk,
              ← M.subTy_comp (M.compSub we3 we2) σ A2i, hAσ]
          have hY_eq : M.subTy we3 (M.subTy we2 B2) = M.subTy l3 Bv := by
            dsimp only [Bv]
            rw [M.subTy_comp we3 we2 B2, M.subTy_comp l3 wv B2i, hl3_wk,
              ← M.subTy_comp (M.compSub we3 we2) σ B2i, hBσ]
          exact hzw hX_eq hY_eq
            _ _ ((M.subArr2_heq _ _).trans ((M.subTm_subArr2_heq we3 we2 f2).trans
              ((M.subArr2_heq _ _).trans ((M.subTm_subArr2_heq l3 wv f2i).trans (by
                rw [hl3_wk]; refine (M.subTm_comp _ _ f2i).symm.trans ?_
                exact M.subTm_congr_heq (by rw [M.subTy_arr, M.subTy_arr, hAσ, hBσ]) rfl
                  ((M.subTm_subArr2_heq σ wi f2).trans (by rw [hσw]; exact M.subTm_id f2))))).symm))
        have ht1 : HEq (M.subTm l3 t1v) (M.subTm we3 t1e) := by
          dsimp only [t1v, t1e]
          refine (M.subTm_castTy l3 _ _).trans ((M.subTm_comp _ _ _).trans ?_)
          rw [hl3_w3]
          refine (M.subTm_comp _ _ _).symm.trans ?_
          have hv1 : HEq (M.subTm l2 (M.var1 Γ2i (M.gstream A2i)
              (M.wkTy (M.gstream A2i) (M.gstream A2i))))
              (M.var1 Γ2 (M.gstream A2) (M.wkTy (M.gstream A2) (M.gstream A2))) := by
            refine (M.subTm_congr_heq (M.subTy_comp _ _ _).symm rfl
              (M.var1_heq_wkTm_var0 _ _ _)).trans ((M.subTm_comp _ _ _).trans ?_)
            rw [M.liftSubEq_wk]
            refine (M.subTm_comp _ _ _).symm.trans ?_
            exact (M.wkTm_subTm_liftSubEq_var0 σ (M.gstream A2i) hSAσ _).trans
              (M.var1_heq_wkTm_var0 _ _ _).symm
          exact (M.subTm_congr_heq (by rw [M.subTy_comp, hl2_wk, ← M.subTy_comp, hSAσ]) rfl
            hv1).trans (M.subTm_castTy we3 _ _).symm
        have ht2 : HEq (M.subTm l3 t2v) (M.subTm we3 t2e) := by
          dsimp only [t2v, t2e]
          refine (M.subTm_castTy l3 _ _).trans ((M.subTm_comp _ _ _).trans ?_)
          rw [hl3_w3]
          refine (M.subTm_comp _ _ _).symm.trans ?_
          exact (M.wkTm_subTm_liftSubEq_var0 l1 _ hSA2 _).trans
            (M.subTm_castTy we3 _ _).symm
        constructor
        · rw [M.subTm_app2, M.wkTm_app2]
          exact M.appArr_congr hAv hBv' (M.appArr_congr hAv (by rw [hAv, hBv'])
            ((M.subArr2_heq _ _).trans (hzf.trans (M.subArr2_heq _ _).symm)) ht1) ht2
        · rw [M.subTm_app2, M.wkTm_app2]
          exact M.appArr_congr hAv hBv' (M.appArr_congr hAv (by rw [hAv, hBv'])
            ((M.subArr2_heq _ _).trans (hzf.trans (M.subArr2_heq _ _).symm)) ht2) ht1
      cases hswap
      · dsimp only [body_e]; simp only [Bool.false_eq_true, ↓reduceIte] at hrv ⊢
        rw [hrv, M.papp_i0]; exact hsub_app.1
      · dsimp only [body_e]; simp only [↓reduceIte] at hrv ⊢
        rw [hrv, M.papp_i1]; exact hsub_app.2
    refine (M.subTm_next_of_spec σ ξv3 _ hsp3.1 hsp3.2.1 hsp3.2.2.1 hsp3.2.2.2 hBe
      hbody_eq).trans ?_
    refine (M.next_weaken ξe2 (M.subTy we2 (M.isCommTy (M.zipWith f2))) ihe body_e).trans ?_
    cases hswap
    · dsimp only [body_e]; simp only [Bool.false_eq_true, ↓reduceIte]; exact HEq.rfl
    · dsimp only [body_e]; simp only [↓reduceIte]
      refine (M.next_exchange (M.emptyDel Γ2) (M.gstream A2) (M.gstream A2)
        (M.tlStream A2 s1) (M.tlStream A2 s2) (M.app2 (M.zipWith fe) t2e t1e)).trans ?_
      have hsw_wk : M.compSub (M.swapSub (M.gstream A2) (M.gstream A2)) we2 = we2 :=
        M.swapSub_wk_wk (M.gstream A2) (M.gstream A2)
      refine M.heq_next_of_eq rfl HEq.rfl HEq.rfl
        (heq_of_eq (by rw [M.subTy_gstream, M.subTy_comp, hsw_wk])) ?_
      rw [M.subTm_app2]
      have hAsw : M.subTy (M.swapSub (M.gstream A2) (M.gstream A2)) (M.gstream (M.subTy we2 A2)) =
          M.gstream (M.subTy we2 A2) := by rw [M.subTy_gstream, M.subTy_comp, hsw_wk]
      have hBsw : M.subTy (M.swapSub (M.gstream A2) (M.gstream A2)) (M.gstream (M.subTy we2 B2)) =
          M.gstream (M.subTy we2 B2) := by rw [M.subTy_gstream, M.subTy_comp, hsw_wk]
      refine M.appArr_congr hAsw hBsw ?_ ?_
      · refine M.appArr_congr hAsw (by rw [hAsw, hBsw]) ?_ ?_
        · refine (M.subArr2_heq _ _).trans ((M.subTm_zipWith _ fe).trans ?_)
          have hzw : ∀ {X₁ X₂ Y₁ Y₂ : M.Ty false Δe2} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
              (g₁ : M.Tm Δe2 (M.arr X₁ (M.arr X₁ Y₁))) (g₂ : M.Tm Δe2 (M.arr X₂ (M.arr X₂ Y₂)))
              (hg : HEq g₁ g₂), HEq (M.zipWith g₁) (M.zipWith g₂) := by
            rintro _ _ _ _ rfl rfl _ _ rfl; rfl
          exact hzw (by rw [M.subTy_comp, hsw_wk]) (by rw [M.subTy_comp, hsw_wk]) _ fe
            ((M.subArr2_heq _ _).trans ((M.subTm_subArr2_heq _ we2 f2).trans
              (by rw [hsw_wk]; exact (M.subArr2_heq _ f2).symm)))
        · exact (M.subTm_castTy _ _ _).trans ((M.subTm_swapSub_var0 _ _).trans
            (M.castTy_heq _ _).symm)
      · exact (M.subTm_castTy _ _ _).trans ((M.subTm_swapSub_var1 _ _).trans
          (M.castTy_heq _ _).symm)
  let vPath : M.Tm Γ2 (M.path (M.gstream B2) (M.zipWithStep f2 s1 s2) (M.zipWithStep f2 s2 s1)) :=
    M.plamEq v_body
      (by
        refine (M.subTm_castTy _ _ _).trans
          ((M.subTm_consStream (M.subI0 Γ2) B2i hd_path v_tail).trans ?_)
        have hB0 : M.subTy (M.subI0 Γ2) B2i = B2 := by rw [M.subTy_comp, M.subI0_wkI, M.subTy_id]
        have hcons : ∀ {X₁ X₂ : M.Ty false Γ2} (hX : X₁ = X₂)
            (a₁ : M.Tm Γ2 X₁) (a₂ : M.Tm Γ2 X₂) (ha : HEq a₁ a₂)
            (t₁ : M.Tm Γ2 (M.later0 (M.gstream X₁))) (t₂ : M.Tm Γ2 (M.later0 (M.gstream X₂)))
            (ht : HEq t₁ t₂), HEq (M.consStream X₁ a₁ t₁) (M.consStream X₂ a₂ t₂) := by
          rintro _ _ rfl _ _ rfl _ _ rfl; rfl
        dsimp only [zipWithStep]
        refine hcons hB0 _ _ ?_ _ _ ?_
        · dsimp only [hd_path]
          rw [M.subTm_papp, M.subI_subI0_varI, M.papp_i0]
          exact (M.subTm_comp _ _ _).trans (by rw [M.subI0_wkI]; exact M.subTm_id _)
        · exact (M.castTy_heq _ _).trans ((htail_step (M.subI0 Γ2) (M.subI0_wkI Γ2) false
            (M.subI_subI0_varI Γ2)).trans (M.castTy_heq _ _).symm))
      (by
        refine (M.subTm_castTy _ _ _).trans
          ((M.subTm_consStream (M.subI1 Γ2) B2i hd_path v_tail).trans ?_)
        have hB1 : M.subTy (M.subI1 Γ2) B2i = B2 := by rw [M.subTy_comp, M.subI1_wkI, M.subTy_id]
        have hcons : ∀ {X₁ X₂ : M.Ty false Γ2} (hX : X₁ = X₂)
            (a₁ : M.Tm Γ2 X₁) (a₂ : M.Tm Γ2 X₂) (ha : HEq a₁ a₂)
            (t₁ : M.Tm Γ2 (M.later0 (M.gstream X₁))) (t₂ : M.Tm Γ2 (M.later0 (M.gstream X₂)))
            (ht : HEq t₁ t₂), HEq (M.consStream X₁ a₁ t₁) (M.consStream X₂ a₂ t₂) := by
          rintro _ _ rfl _ _ rfl _ _ rfl; rfl
        dsimp only [zipWithStep]
        refine hcons hB1 _ _ ?_ _ _ ?_
        · dsimp only [hd_path]
          rw [M.subTm_papp, M.subI_subI1_varI, M.papp_i1]
          exact (M.subTm_comp _ _ _).trans (by rw [M.subI1_wkI]; exact M.subTm_id _)
        · exact (M.castTy_heq _ _).trans ((htail_step (M.subI1 Γ2) (M.subI1_wkI Γ2) true
            (M.subI_subI1_varI Γ2)).trans (M.castTy_heq _ _).symm))
  let sq : M.Tm Γ2 (M.path (M.gstream B2)
      (M.app2 (M.zipWith f2) s1 s2) (M.app2 (M.zipWith f2) s2 s1)) :=
    M.transitivity (M.zipWithUnfoldPath f2 s1 s2)
      (M.transitivity vPath (M.pathSymm (M.zipWithUnfoldPath f2 s2 s1)))
  let sq_cast : M.Tm Γ2 (M.path (M.subTy w2 (M.gstream Bih))
      (M.app2 (M.subArr2 w2 (M.zipWith fih))
        (M.var1 Γih SAih (M.wkTy SAih SAih))
        (M.castTy (M.subTy_comp _ _ SAih) (M.var0 Γ1 (M.wkTy SAih SAih))))
      (M.app2 (M.subArr2 w2 (M.zipWith fih))
        (M.castTy (M.subTy_comp _ _ SAih) (M.var0 Γ1 (M.wkTy SAih SAih)))
        (M.var1 Γih SAih (M.wkTy SAih SAih)))) :=
    M.castTy (by
      have hA_eq : M.gstream A2 = M.subTy w2 SAih := by
        dsimp only [A2, SAih, w_all]; rw [M.subTy_gstream, M.subTy_comp]
      have hB_eq : M.gstream B2 = M.subTy w2 (M.gstream Bih) := by
        dsimp only [B2, Bih, w_all]; rw [M.subTy_gstream, M.subTy_comp]
      have hzf : HEq (M.zipWith f2) (M.subArr2 w2 (M.zipWith fih)) := by
        refine ((M.subArr2_heq w2 _).trans ((M.subTm_zipWith w2 fih).trans ?_)).symm
        have hzw : ∀ {X₁ X₂ Y₁ Y₂ : M.Ty false Γ2} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
            (g₁ : M.Tm Γ2 (M.arr X₁ (M.arr X₁ Y₁))) (g₂ : M.Tm Γ2 (M.arr X₂ (M.arr X₂ Y₂)))
            (hg : HEq g₁ g₂), HEq (M.zipWith g₁) (M.zipWith g₂) := by
          rintro _ _ _ _ rfl rfl _ _ rfl; rfl
        exact hzw (M.subTy_comp w2 wih A) (M.subTy_comp w2 wih B) _ f2
          ((M.subArr2_heq w2 _).trans ((M.subTm_subArr2_heq w2 wih f).trans
            (M.subArr2_heq w_all f).symm))
      refine M.path_eq_of_heq hB_eq ?_ ?_
      · exact M.appArr_congr hA_eq hB_eq (M.appArr_congr hA_eq (by rw [hA_eq, hB_eq]) hzf
          (M.castTy_heq _ _)) ((M.castTy_heq _ _).trans (M.castTy_heq _ _).symm)
      · exact M.appArr_congr hA_eq hB_eq (M.appArr_congr hA_eq (by rw [hA_eq, hB_eq]) hzf
          ((M.castTy_heq _ _).trans (M.castTy_heq _ _).symm)) (M.castTy_heq _ _))
      sq
  M.fix Goal (M.castTy hGoal_ih.symm (M.lam (M.lam sq_cast)))

end GcttCwF

end Papers.arxiv_1606_05223
