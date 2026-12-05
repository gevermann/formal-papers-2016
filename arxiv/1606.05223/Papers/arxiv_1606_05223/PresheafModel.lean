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

public import Papers.arxiv_1606_05223.PresheafModelBase
public import Papers.arxiv_1606_05223.Streams
public import Papers.arxiv_1606_05223.Univalence
import Papers.arxiv_1606_05223.PresheafModelLater
import Papers.arxiv_1606_05223.PresheafModelPath
import Papers.arxiv_1606_05223.PresheafModelPi
import Papers.arxiv_1606_05223.PresheafModelSigma

/-!
# Presheaf Model of Guarded Cubical Type Theory on `widehat(Cube × ω)`

This module assembles the complete presheaf model `presheafGcttCwF : GcttCwF` of Guarded Cubical
Type Theory over the product site `CubeOmega := Cube × ℕ` (Section 3 of Birkedal et al. 2016,
*"Guarded Cubical Type Theory: Path Equality for Guarded Recursion"*, `arXiv:1606.05223`).

It connects the semantic constructions of Section 3 (`Cube × ℕ`, disjunctive De Morgan interval
`omegaInterval`, face lattice, fibrant universe `𝒰^ω_f`, strictified `Glue` and univalence, and
composition-preserving `▷`) with the full two-level syntactic signature `GcttCwF` of Section 2
(Figures 1–6), instantiates all Section 2 results in `presheafGcttCwF`, and establishes
unconditional non-degeneracy witnesses on intended-domain objects (distinct natural numbers,
distinct guarded streams, commutative addition lifted through `zipWith`, guarded Curry `Y`
combinator, and the non-identity `Bool.not` equivalence through `uaPath` and
`fibUniverse_univalent`).

## Main definitions

- `presheafGcttCwF`: the full `GcttCwF` model in presheaves over `Cube × ω`.
- `presheaf_funext`, `presheaf_laterExt`, `presheaf_canonicalUnfoldPath`,
  `presheaf_uniqueGuardedFix`, `presheaf_yComb_is_fixed_point_combinator`,
  `presheaf_yComb_path_eq_fix`, `presheaf_zipWith_preserves_comm`: instantiations of the
  Section 2 theorems inside `presheafGcttCwF`.
- `presheafNatAdd`, `presheafNatAdd_isComm`, `presheaf_zipWith_natAdd_comm`: internal addition on
  `Nat` and its commutativity witness lifted to guarded `Nat`-streams.
- `boolFibTy`, `boolNotIso`, `boolNot_isEquiv`, `boolNot_uaPath`: non-identity equivalence witness
  for univalence on `𝒰^ω_f`.

## Main results

- `presheafGcttCwF_toBaseCwF`: `presheafGcttCwF.toBaseCwF = pshBaseCwF`.
- `presheaf_nat_nondegenerate`: `0 ≠ 1` in `presheafGcttCwF.nat emptyCtx`.
- `presheaf_gstream_nondegenerate`: distinct guarded streams over `Nat` separated by `hdStream`.
- `presheafNatAdd_one_two`: `presheafNatAdd 1 2 = 3` and `presheafNatAdd 0 0 ≠ presheafNatAdd 1 0`.
- `boolNot_ua_witness`: non-identity `Bool.not` equivalence extends via `fibUniverse_univalent`.

## References

- Lars Birkedal, Aleš Bizjak, Ranald Clouston, Hans Bugge Grathwohl, Bas Spitters, and Andrea
  Vezzosi (2016), *Guarded Cubical Type Theory: Path Equality for Guarded Recursion*,
  `arXiv:1606.05223`, Sections 2–3.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory Opposite

/-! ### Part 1: Two-Level `Nat`, Interval/Face Laws, and Kan Composition -/

section ModelAssembly

universe w₁

/-- Local De Morgan algebra instance on the interval presheaf `omegaInterval`. -/
local instance instDeMorganOmegaModel (X : CubeOmegaᵒᵖ) :
    DeMorganAlgebra (omegaInterval.carrier.obj X) :=
  omegaInterval.algebra X

/-- Local De Morgan algebra instance on the interval presheaf type `intervalTy`. -/
local instance instDeMorganIntervalModel {Γ : PshCtx.{0, 0, 1} CubeOmega} (e : Γ.Elements) :
    DeMorganAlgebra ((intervalTy omegaInterval Γ).obj e) :=
  omegaInterval.algebra e.obj

private noncomputable def pshNat : ∀ {ℓ : Bool} (Γ : PshCtx.{0, 0, 1} CubeOmega), PshTwoTy ℓ Γ
  | false, Γ => ULift.up (natCode.{0} Γ)
  | true, Γ => natCode.{1} Γ

private theorem pshSubTy_nat {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) :
    pshSubTy σ (pshNat (ℓ := ℓ) Γ) = pshNat (ℓ := ℓ) Δ := by
  cases ℓ with
  | false => exact congrArg ULift.up (natCode_subst.{0} σ)
  | true => exact natCode_subst.{1} σ

private noncomputable def pshNatZero :
    ∀ {ℓ : Bool} (Γ : PshCtx.{0, 0, 1} CubeOmega), PshTwoTm Γ (pshNat (ℓ := ℓ) Γ)
  | false, Γ => natZeroLev.{0} Γ
  | true, Γ => natZeroLev.{1} Γ

private theorem pshSubTm_natZero {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) :
    HEq (pshSubTm σ (pshNatZero (ℓ := ℓ) Γ)) (pshNatZero (ℓ := ℓ) Δ) := by
  cases ℓ with
  | false => exact subTm_natZeroLev.{0} σ
  | true => exact subTm_natZeroLev.{1} σ

private noncomputable def pshNatSucc :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega},
      PshTwoTm Γ (pshNat (ℓ := ℓ) Γ) → PshTwoTm Γ (pshNat (ℓ := ℓ) Γ)
  | false, _, n => natSuccLev.{0} n
  | true, _, n => natSuccLev.{1} n

private theorem pshSubTm_natSucc {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (n : PshTwoTm Γ (pshNat (ℓ := ℓ) Γ)) :
    HEq (pshSubTm σ (pshNatSucc n))
      (pshNatSucc (pshBaseCwF.castTy (pshSubTy_nat σ) (pshSubTm σ n))) := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    have hn : pshBaseCwF.castTy (ℓ := false) (pshSubTy_nat σ) (pshSubTm σ n) =
        cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (natCode_subst.{0} σ)) (substTm σ n) :=
      eq_of_heq ((pshBaseCwF.castTy_heq (ℓ := false) _ _).trans (hc _ _).symm)
    exact (subTm_natSuccLev.{0} σ n).trans (heq_of_eq (congrArg natSuccLev.{0} hn.symm))
  | true =>
    have hn : pshBaseCwF.castTy (ℓ := true) (pshSubTy_nat σ) (pshSubTm σ n) =
        cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (natCode_subst.{1} σ)) (substTm σ n) :=
      eq_of_heq ((pshBaseCwF.castTy_heq (ℓ := true) _ _).trans (hc _ _).symm)
    exact (subTm_natSuccLev.{1} σ n).trans (heq_of_eq (congrArg natSuccLev.{1} hn.symm))

private noncomputable def pshNatRec :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ),
      PshTwoTm Γ A →
      PshTwoTm (pshExt (pshExt Γ (pshNat (ℓ := ℓ) Γ))
          (pshSubTy (pshWk Γ (pshNat (ℓ := ℓ) Γ)) A))
        (pshSubTy (pshWk _ _ ≫ pshWk Γ (pshNat (ℓ := ℓ) Γ)) A) →
      PshTwoTm Γ (pshNat (ℓ := ℓ) Γ) → PshTwoTm Γ A
  | false, _, _, z, s, n => natRecLev.{0} z s n
  | true, _, _, z, s, n => natRecLev.{1} z s n

private theorem pshNatRec_zero {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ)
    (z s) : pshNatRec A z s (pshNatZero Γ) = z := by
  cases ℓ with
  | false => exact natRecLev_zero.{0} z s
  | true => exact natRecLev_zero.{1} z s

private theorem pshNatRec_succ_ty {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ)
    (n : PshTwoTm Γ (pshNat (ℓ := ℓ) Γ)) :
    A = pshSubTy (pshBaseCwF.sub0Sub (ℓ := ℓ) (Γ := Γ) (A := pshNat (ℓ := ℓ) Γ) n)
      (pshSubTy (pshWk Γ (pshNat (ℓ := ℓ) Γ)) A) :=
  ((pshSubTy_comp _ _ A).trans
    ((congrArg (fun ρ ↦ pshSubTy ρ A)
      (pshBaseCwF.sub0Sub_wk (ℓ := ℓ) (Γ := Γ) (A := pshNat (ℓ := ℓ) Γ) n)).trans
      (pshSubTy_id A))).symm

private theorem pshNatRec_succ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (A : PshTwoTy ℓ Γ)
    (z s) (n : PshTwoTm Γ (pshNat (ℓ := ℓ) Γ)) :
    HEq (pshNatRec A z s (pshNatSucc n))
      (pshSubTm (pshExtSub (pshBaseCwF.sub0Sub (ℓ := ℓ) (Γ := Γ) (A := pshNat (ℓ := ℓ) Γ) n)
        (pshBaseCwF.castTy (ℓ := ℓ) (pshNatRec_succ_ty A n) (pshNatRec A z s n))) s) := by
  have hrec := pshBaseCwF.castTy_heq (ℓ := ℓ) (pshNatRec_succ_ty A n) (pshNatRec A z s n)
  cases ℓ with
  | false =>
    have hsub : pshExtSub (ℓ := false) (A := pshSubTy (pshWk Γ (pshNat (ℓ := false) Γ)) A)
          (pshBaseCwF.sub0Sub (ℓ := false) (Γ := Γ) (A := pshNat (ℓ := false) Γ) n)
          (pshBaseCwF.castTy (ℓ := false) (pshNatRec_succ_ty A n) (pshNatRec A z s n)) =
        extSubst.{0, 0, 1, 0}
          (A := substTy (projCtx.{0, 0, 1, 0} Γ (elFib (natCode.{0} Γ))) (elFib A.down))
          (extSubst.{0, 0, 1, 0} (A := elFib (natCode.{0} Γ)) (𝟙 Γ) n)
          (natRecLev.{0} z s n) :=
      pshBaseCwF.extSub_congr (ℓ := false)
        (A := pshSubTy (pshWk Γ (pshNat (ℓ := false) Γ)) A) (pshSub0Sub_false n) hrec
    exact (natRecLev_succ.{0} z s n).trans
      (pshBaseCwF.subTm_congr (ℓ := false) hsub.symm rfl)
  | true =>
    have hsub : pshExtSub (ℓ := true) (A := pshSubTy (pshWk Γ (pshNat (ℓ := true) Γ)) A)
          (pshBaseCwF.sub0Sub (ℓ := true) (Γ := Γ) (A := pshNat (ℓ := true) Γ) n)
          (pshBaseCwF.castTy (ℓ := true) (pshNatRec_succ_ty A n) (pshNatRec A z s n)) =
        extSubst.{0, 0, 1, 1}
          (A := substTy (projCtx.{0, 0, 1, 1} Γ (elFib (natCode.{1} Γ))) (elFib A))
          (extSubst.{0, 0, 1, 1} (A := elFib (natCode.{1} Γ)) (𝟙 Γ) n)
          (natRecLev.{1} z s n) :=
      pshBaseCwF.extSub_congr (ℓ := true)
        (A := pshSubTy (pshWk Γ (pshNat (ℓ := true) Γ)) A) (pshSub0Sub_true n) hrec
    exact (natRecLev_succ.{1} z s n).trans
      (pshBaseCwF.subTm_congr (ℓ := true) hsub.symm rfl)

private theorem pshNatRec_sub_h1 {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) :
    pshSubTy (pshWk (pshExt Δ (pshNat (ℓ := ℓ) Δ))
          (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A)))
        (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshNat (ℓ := ℓ) Δ)) =
      pshSubTy (pshWk _ _ ≫ pshWk Δ (pshNat (ℓ := ℓ) Δ) ≫ σ) (pshNat (ℓ := ℓ) Γ) :=
  ((congrArg (pshSubTy _) (pshSubTy_nat (ℓ := ℓ) (pshWk Δ (pshNat (ℓ := ℓ) Δ)))).trans
    (pshSubTy_nat (ℓ := ℓ) _)).trans (pshSubTy_nat (ℓ := ℓ) _).symm

private theorem pshNatRec_sub_h2 {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) :
    pshSubTy (pshWk (pshExt Δ (pshNat (ℓ := ℓ) Δ))
          (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A)))
        (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A)) =
      pshSubTy (pshExtSub (pshWk _ _ ≫ pshWk Δ (pshNat (ℓ := ℓ) Δ) ≫ σ)
        (pshBaseCwF.castTy (pshNatRec_sub_h1 σ A)
          (pshSubTm (pshWk (pshExt Δ (pshNat (ℓ := ℓ) Δ))
              (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A)))
            (pshVar0 Δ (pshNat (ℓ := ℓ) Δ)))))
        (pshSubTy (pshWk Γ (pshNat (ℓ := ℓ) Γ)) A) :=
  let w₁ := pshWk (pshExt Δ (pshNat (ℓ := ℓ) Δ))
    (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A))
  let w₀ := pshWk Δ (pshNat (ℓ := ℓ) Δ)
  (pshSubTy_comp w₁ w₀ (pshSubTy σ A)).trans
    ((pshSubTy_comp (w₁ ≫ w₀) σ A).trans
      ((congrArg (fun ρ ↦ pshSubTy ρ A) (Category.assoc w₁ w₀ σ)).trans
        ((congrArg (fun ρ ↦ pshSubTy ρ A)
          (pshBaseCwF.extSub_wk (ℓ := ℓ) (A := pshNat (ℓ := ℓ) Γ)
            (w₁ ≫ w₀ ≫ σ) _)).symm.trans
          (pshSubTy_comp _ (pshWk Γ (pshNat (ℓ := ℓ) Γ)) A).symm)))

private theorem pshNatRec_sub_h3 {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) :
    pshSubTy (pshExtSub
        (pshExtSub (pshWk _ _ ≫ pshWk Δ (pshNat (ℓ := ℓ) Δ) ≫ σ)
          (pshBaseCwF.castTy (pshNatRec_sub_h1 σ A)
            (pshSubTm (pshWk (pshExt Δ (pshNat (ℓ := ℓ) Δ))
                (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A)))
              (pshVar0 Δ (pshNat (ℓ := ℓ) Δ)))))
        (pshBaseCwF.castTy (pshNatRec_sub_h2 σ A)
          (pshVar0 (pshExt Δ (pshNat (ℓ := ℓ) Δ))
            (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A)))))
      (pshSubTy (pshWk _ _ ≫ pshWk Γ (pshNat (ℓ := ℓ) Γ)) A) =
      pshSubTy (pshWk _ _ ≫ pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A) := by
  let w₁ := pshWk (pshExt Δ (pshNat (ℓ := ℓ) Δ))
    (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A))
  let w₀ := pshWk Δ (pshNat (ℓ := ℓ) Δ)
  let s₁ := pshExtSub (w₁ ≫ w₀ ≫ σ)
    (pshBaseCwF.castTy (pshNatRec_sub_h1 σ A)
      (pshSubTm w₁ (pshVar0 Δ (pshNat (ℓ := ℓ) Δ))))
  let s₂ := pshExtSub s₁
    (pshBaseCwF.castTy (pshNatRec_sub_h2 σ A)
      (pshVar0 (pshExt Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy w₀ (pshSubTy σ A))))
  have hcomp : s₂ ≫ pshWk _ _ ≫ pshWk Γ (pshNat (ℓ := ℓ) Γ) = (w₁ ≫ w₀) ≫ σ :=
    (Category.assoc s₂ _ _).symm.trans
      ((congrArg (· ≫ pshWk Γ (pshNat (ℓ := ℓ) Γ))
        (pshBaseCwF.extSub_wk (ℓ := ℓ) (A := pshSubTy (pshWk Γ (pshNat (ℓ := ℓ) Γ)) A) s₁ _)).trans
        ((pshBaseCwF.extSub_wk (ℓ := ℓ) (A := pshNat (ℓ := ℓ) Γ) (w₁ ≫ w₀ ≫ σ) _).trans
          (Category.assoc w₁ w₀ σ).symm))
  exact (pshSubTy_comp s₂ _ A).trans
    ((congrArg (fun ρ ↦ pshSubTy ρ A) hcomp).trans (pshSubTy_comp (w₁ ≫ w₀) σ A).symm)

private theorem pshSubTm_natRec {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (A : PshTwoTy ℓ Γ) (z s) (n : PshTwoTm Γ (pshNat (ℓ := ℓ) Γ)) :
    HEq (pshSubTm σ (pshNatRec A z s n))
      (pshNatRec (pshSubTy σ A) (pshSubTm σ z)
        (pshBaseCwF.castTy (pshNatRec_sub_h3 σ A)
          (pshSubTm (pshExtSub
            (pshExtSub (pshWk _ _ ≫ pshWk Δ (pshNat (ℓ := ℓ) Δ) ≫ σ)
              (pshBaseCwF.castTy (pshNatRec_sub_h1 σ A)
                (pshSubTm (pshWk (pshExt Δ (pshNat (ℓ := ℓ) Δ))
                    (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A)))
                  (pshVar0 Δ (pshNat (ℓ := ℓ) Δ)))))
            (pshBaseCwF.castTy (pshNatRec_sub_h2 σ A)
              (pshVar0 (pshExt Δ (pshNat (ℓ := ℓ) Δ))
                (pshSubTy (pshWk Δ (pshNat (ℓ := ℓ) Δ)) (pshSubTy σ A))))) s))
        (pshBaseCwF.castTy (pshSubTy_nat σ) (pshSubTm σ n))) := by
  have hc : ∀ {α β : Type 1} (h : α = β) (x : α), HEq (cast h x) x := by rintro _ _ rfl _; rfl
  cases ℓ with
  | false =>
    have hn : pshBaseCwF.castTy (ℓ := false) (pshSubTy_nat σ) (pshSubTm σ n) =
        cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (natCode_subst.{0} σ)) (substTm σ n) :=
      eq_of_heq ((pshBaseCwF.castTy_heq (ℓ := false) _ _).trans (hc _ _).symm)
    refine heq_of_eq ((subTm_natRecLev.{0} σ z s n _ fun e k a ↦ ?_).trans
      (congrArg (natRecLev.{0} (substTm σ z) _) hn.symm))
    let e' : (pshExt (pshExt Δ (pshNat (ℓ := false) Δ))
        (pshSubTy (pshWk Δ (pshNat (ℓ := false) Δ)) (pshSubTy σ A))).Elements :=
      extEl e.obj (extPair (elFib (natCode.{0} Δ)) e.val (natEncodeVal.{0} e k)) a
    let w₀ := pshWk Δ (pshNat (ℓ := false) Δ)
    let w₁ := pshWk (pshExt Δ (pshNat (ℓ := false) Δ)) (pshSubTy w₀ (pshSubTy σ A))
    let subS := pshExtSub (ℓ := false) (A := pshSubTy (pshWk Γ (pshNat (ℓ := false) Γ)) A)
      (pshExtSub (ℓ := false) (A := pshNat (ℓ := false) Γ) (w₁ ≫ w₀ ≫ σ)
        (pshBaseCwF.castTy (ℓ := false) (pshNatRec_sub_h1 σ A)
          (pshSubTm w₁ (pshVar0 Δ (pshNat (ℓ := false) Δ)))))
      (pshBaseCwF.castTy (ℓ := false) (pshNatRec_sub_h2 σ A)
        (pshVar0 (pshExt Δ (pshNat (ℓ := false) Δ)) (pshSubTy w₀ (pshSubTy σ A))))
    have hc1 := psh_heq_eval_f (pshNatRec_sub_h3 σ A).symm
      (pshBaseCwF.castTy_heq (ℓ := false) (pshNatRec_sub_h3 σ A) (pshSubTm subS s)) e'
    have hpt : subS.mapElements.obj e' =
        extEl e.obj (extPair (elFib (natCode.{0} Γ)) (σ.app e.obj e.val)
          (natEncodeVal.{0} (σ.mapElements.obj e) k)) a := by
      refine el_ext_rfl (Sigma.ext (Sigma.ext rfl ?_) ?_)
      · exact (psh_heq_eval_f (pshNatRec_sub_h1 σ A).symm
          (pshBaseCwF.castTy_heq (ℓ := false) (pshNatRec_sub_h1 σ A)
            (pshSubTm w₁ (pshVar0 Δ (pshNat (ℓ := false) Δ)))) e').trans
          (natEncode_subst_heq.{0} σ e k)
      · exact psh_heq_eval_f (pshNatRec_sub_h2 σ A).symm
          (pshBaseCwF.castTy_heq (ℓ := false) (pshNatRec_sub_h2 σ A)
            (pshVar0 (pshExt Δ (pshNat (ℓ := false) Δ)) (pshSubTy w₀ (pshSubTy σ A)))) e'
    have hs_eq : ∀ (x y : (pshExt (pshExt Γ (pshNat (ℓ := false) Γ))
          (pshSubTy (pshWk Γ (pshNat (ℓ := false) Γ)) A)).Elements) (hxy : x = y),
        HEq (s.eval x) (s.eval y) := by rintro _ _ rfl; rfl
    exact eq_of_heq (hc1.trans (hs_eq _ _ hpt))
  | true =>
    have hn : pshBaseCwF.castTy (ℓ := true) (pshSubTy_nat σ) (pshSubTm σ n) =
        cast (congrArg (fun u ↦ PshTm Δ (elFib u)) (natCode_subst.{1} σ)) (substTm σ n) :=
      eq_of_heq ((pshBaseCwF.castTy_heq (ℓ := true) _ _).trans (hc _ _).symm)
    refine heq_of_eq ((subTm_natRecLev.{1} σ z s n _ fun e k a ↦ ?_).trans
      (congrArg (natRecLev.{1} (substTm σ z) _) hn.symm))
    let e' : (pshExt (pshExt Δ (pshNat (ℓ := true) Δ))
        (pshSubTy (pshWk Δ (pshNat (ℓ := true) Δ)) (pshSubTy σ A))).Elements :=
      extEl e.obj (extPair (elFib (natCode.{1} Δ)) e.val (natEncodeVal.{1} e k)) a
    let w₀ := pshWk Δ (pshNat (ℓ := true) Δ)
    let w₁ := pshWk (pshExt Δ (pshNat (ℓ := true) Δ)) (pshSubTy w₀ (pshSubTy σ A))
    let subS := pshExtSub (ℓ := true) (A := pshSubTy (pshWk Γ (pshNat (ℓ := true) Γ)) A)
      (pshExtSub (ℓ := true) (A := pshNat (ℓ := true) Γ) (w₁ ≫ w₀ ≫ σ)
        (pshBaseCwF.castTy (ℓ := true) (pshNatRec_sub_h1 σ A)
          (pshSubTm w₁ (pshVar0 Δ (pshNat (ℓ := true) Δ)))))
      (pshBaseCwF.castTy (ℓ := true) (pshNatRec_sub_h2 σ A)
        (pshVar0 (pshExt Δ (pshNat (ℓ := true) Δ)) (pshSubTy w₀ (pshSubTy σ A))))
    have hc1 := psh_heq_eval_t (pshNatRec_sub_h3 σ A).symm
      (pshBaseCwF.castTy_heq (ℓ := true) (pshNatRec_sub_h3 σ A) (pshSubTm subS s)) e'
    have hpt : subS.mapElements.obj e' =
        extEl e.obj (extPair (elFib (natCode.{1} Γ)) (σ.app e.obj e.val)
          (natEncodeVal.{1} (σ.mapElements.obj e) k)) a := by
      refine el_ext_rfl (Sigma.ext (Sigma.ext rfl ?_) ?_)
      · exact (psh_heq_eval_t (pshNatRec_sub_h1 σ A).symm
          (pshBaseCwF.castTy_heq (ℓ := true) (pshNatRec_sub_h1 σ A)
            (pshSubTm w₁ (pshVar0 Δ (pshNat (ℓ := true) Δ)))) e').trans
          (natEncode_subst_heq.{1} σ e k)
      · exact psh_heq_eval_t (pshNatRec_sub_h2 σ A).symm
          (pshBaseCwF.castTy_heq (ℓ := true) (pshNatRec_sub_h2 σ A)
            (pshVar0 (pshExt Δ (pshNat (ℓ := true) Δ)) (pshSubTy w₀ (pshSubTy σ A)))) e'
    have hs_eq : ∀ (x y : (pshExt (pshExt Γ (pshNat (ℓ := true) Γ))
          (pshSubTy (pshWk Γ (pshNat (ℓ := true) Γ)) A)).Elements) (hxy : x = y),
        HEq (s.eval x) (s.eval y) := by rintro _ _ rfl; rfl
    exact eq_of_heq (hc1.trans (hs_eq _ _ hpt))

private theorem psh_bot_ne_top (X : CubeOmegaᵒᵖ) :
    (⊥ : omegaInterval.carrier.obj X) ≠ (⊤ : omegaInterval.carrier.obj X) :=
  (omegaInterval_isDisjunctive X).bot_ne_top

private theorem pshEq0_i0 (Γ : PshCtx.{0, 0, 1} CubeOmega) : pshEq0 (pshI0 Γ) = pshF1 Γ := by
  apply PshTm.ext; funext e; apply Subtype.ext
  refine Sieve.ext fun Y g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  change omegaInterval.carrier.map g.op (dmRev (⊥ : omegaInterval.carrier.obj e.obj)) = ⊤
  rw [dmRev_bot, omegaInterval.map_top]

private theorem pshEq0_i1 (Γ : PshCtx.{0, 0, 1} CubeOmega) : pshEq0 (pshI1 Γ) = pshF0 Γ := by
  apply PshTm.ext; funext e; apply Subtype.ext
  refine Sieve.ext fun Y g ↦ ⟨fun h ↦ ?_, False.elim⟩
  change omegaInterval.carrier.map g.op (dmRev (⊤ : omegaInterval.carrier.obj e.obj)) = ⊤ at h
  rw [dmRev_top, omegaInterval.map_bot] at h
  exact psh_bot_ne_top (op Y) h

private theorem pshEq1_i0 (Γ : PshCtx.{0, 0, 1} CubeOmega) : pshEq1 (pshI0 Γ) = pshF0 Γ := by
  apply PshTm.ext; funext e; apply Subtype.ext
  refine Sieve.ext fun Y g ↦ ⟨fun h ↦ ?_, False.elim⟩
  change omegaInterval.carrier.map g.op (⊥ : omegaInterval.carrier.obj e.obj) = ⊤ at h
  rw [omegaInterval.map_bot] at h
  exact psh_bot_ne_top (op Y) h

private theorem pshEq1_i1 (Γ : PshCtx.{0, 0, 1} CubeOmega) : pshEq1 (pshI1 Γ) = pshF1 Γ := by
  apply PshTm.ext; funext e; apply Subtype.ext
  refine Sieve.ext fun Y g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  change omegaInterval.carrier.map g.op (⊤ : omegaInterval.carrier.obj e.obj) = ⊤
  rw [omegaInterval.map_top]

private theorem pshFInf_eq0_eq1 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) :
    pshFInf (pshEq0 r) (pshEq1 r) = pshF0 Γ := by
  apply PshTm.ext; funext e; apply Subtype.ext
  refine Sieve.ext fun Y g ↦ ⟨fun h ↦ ?_, False.elim⟩
  have h0 : omegaInterval.carrier.map g.op (dmRev (r.eval e)) = ⊤ := h.1
  have h1 : omegaInterval.carrier.map g.op (r.eval e) = ⊤ := h.2
  rw [omegaInterval.map_dmRev, h1, dmRev_top] at h0
  exact psh_bot_ne_top (op Y) h0

private theorem pshINeg_i0 (Γ : PshCtx.{0, 0, 1} CubeOmega) : pshINeg (pshI0 Γ) = pshI1 Γ :=
  PshTm.ext (funext fun e ↦ dmRev_bot (α := omegaInterval.carrier.obj e.obj))

private theorem pshINeg_i1 (Γ : PshCtx.{0, 0, 1} CubeOmega) : pshINeg (pshI1 Γ) = pshI0 Γ :=
  PshTm.ext (funext fun e ↦ dmRev_top (α := omegaInterval.carrier.obj e.obj))

private theorem pshINeg_iNeg {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) :
    pshINeg (pshINeg r) = r :=
  PshTm.ext (funext fun e ↦ dmRev_dmRev (α := omegaInterval.carrier.obj e.obj) (r.eval e))

private theorem pshIInf_i0 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) :
    pshIInf (pshI0 Γ) r = pshI0 Γ :=
  PshTm.ext (funext fun e ↦ bot_inf_eq (α := omegaInterval.carrier.obj e.obj) (r.eval e))

private theorem pshIInf_i1 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) :
    pshIInf (pshI1 Γ) r = r :=
  PshTm.ext (funext fun e ↦ top_inf_eq (α := omegaInterval.carrier.obj e.obj) (r.eval e))

private theorem pshIInf_r_i0 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) :
    pshIInf r (pshI0 Γ) = pshI0 Γ :=
  PshTm.ext (funext fun e ↦ inf_bot_eq (α := omegaInterval.carrier.obj e.obj) (r.eval e))

private theorem pshIInf_r_i1 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) :
    pshIInf r (pshI1 Γ) = r :=
  PshTm.ext (funext fun e ↦ inf_top_eq (α := omegaInterval.carrier.obj e.obj) (r.eval e))

private theorem pshISup_i0 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) :
    pshISup (pshI0 Γ) r = r :=
  PshTm.ext (funext fun e ↦ bot_sup_eq (α := omegaInterval.carrier.obj e.obj) (r.eval e))

private theorem pshISup_i1 {Γ : PshCtx.{0, 0, 1} CubeOmega} (r : PshITm Γ) :
    pshISup (pshI1 Γ) r = pshI1 Γ :=
  PshTm.ext (funext fun e ↦ top_sup_eq (α := omegaInterval.carrier.obj e.obj) (r.eval e))

private theorem pshINeg_iInf {Γ : PshCtx.{0, 0, 1} CubeOmega} (r s : PshITm Γ) :
    pshINeg (pshIInf r s) = pshISup (pshINeg r) (pshINeg s) :=
  PshTm.ext (funext fun e ↦
    dmRev_inf (α := omegaInterval.carrier.obj e.obj) (r.eval e) (s.eval e))

private theorem pshINeg_iSup {Γ : PshCtx.{0, 0, 1} CubeOmega} (r s : PshITm Γ) :
    pshINeg (pshISup r s) = pshIInf (pshINeg r) (pshINeg s) :=
  PshTm.ext (funext fun e ↦
    dmRev_sup (α := omegaInterval.carrier.obj e.obj) (r.eval e) (s.eval e))

private noncomputable def pshSysTwo :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ ψ : PshFTm Γ) (A : PshTwoTy ℓ Γ)
      (u₁ : PshTwoTm (pshExtF Γ φ) (pshSubTy (pshWkF Γ φ) A))
      (u₂ : PshTwoTm (pshExtF Γ ψ) (pshSubTy (pshWkF Γ ψ) A)),
      (∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) (h₁ : substTm σ φ = pshF1 Δ)
        (h₂ : substTm σ ψ = pshF1 Δ),
        HEq (pshSubTm (pshLiftToF σ h₁) u₁) (pshSubTm (pshLiftToF σ h₂) u₂)) →
      PshTwoTm (pshExtF Γ (pshFSup φ ψ)) (pshSubTy (pshWkF Γ (pshFSup φ ψ)) A)
  | false, _, φ, ψ, A, u₁, u₂, hagree => sysTwoLev.{0} (A := elFib A.down) φ ψ u₁ u₂ hagree
  | true, _, φ, ψ, A, u₁, u₂, hagree => sysTwoLev.{1} (A := elFib A) φ ψ u₁ u₂ hagree

private theorem pshSysTwo_left {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega}
    (φ ψ : PshFTm Γ) (A : PshTwoTy ℓ Γ) (u₁ u₂ hagree)
    {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) (h₁ : substTm σ φ = pshF1 Δ)
    (hsup : substTm σ (pshFSup φ ψ) = pshF1 Δ) :
    HEq (pshSubTm (pshLiftToF σ hsup) (pshSysTwo φ ψ A u₁ u₂ hagree))
      (pshSubTm (pshLiftToF σ h₁) u₁) := by
  cases ℓ with
  | false => exact sysTwoLev_left.{0} (A := elFib A.down) φ ψ u₁ u₂ hagree σ h₁ hsup
  | true => exact sysTwoLev_left.{1} (A := elFib A) φ ψ u₁ u₂ hagree σ h₁ hsup

private theorem pshSysTwo_right {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega}
    (φ ψ : PshFTm Γ) (A : PshTwoTy ℓ Γ) (u₁ u₂ hagree)
    {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ) (h₂ : substTm σ ψ = pshF1 Δ)
    (hsup : substTm σ (pshFSup φ ψ) = pshF1 Δ) :
    HEq (pshSubTm (pshLiftToF σ hsup) (pshSysTwo φ ψ A u₁ u₂ hagree))
      (pshSubTm (pshLiftToF σ h₂) u₂) := by
  cases ℓ with
  | false => exact sysTwoLev_right.{0} (A := elFib A.down) φ ψ u₁ u₂ hagree σ h₂ hsup
  | true => exact sysTwoLev_right.{1} (A := elFib A) φ ψ u₁ u₂ hagree σ h₂ hsup

private theorem pshSysTwo_ext {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega}
    (φ ψ : PshFTm Γ) (A : PshTwoTy ℓ Γ)
    (t₁ t₂ : PshTwoTm (pshExtF Γ (pshFSup φ ψ)) (pshSubTy (pshWkF Γ (pshFSup φ ψ)) A))
    (hL : ∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ), substTm σ φ = pshF1 Δ →
      ∀ (hsup : substTm σ (pshFSup φ ψ) = pshF1 Δ),
        pshSubTm (pshLiftToF σ hsup) t₁ = pshSubTm (pshLiftToF σ hsup) t₂)
    (hR : ∀ {Δ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ), substTm σ ψ = pshF1 Δ →
      ∀ (hsup : substTm σ (pshFSup φ ψ) = pshF1 Δ),
        pshSubTm (pshLiftToF σ hsup) t₁ = pshSubTm (pshLiftToF σ hsup) t₂) :
    t₁ = t₂ := by
  cases ℓ with
  | false => exact sysTwoLev_ext.{0} (A := elFib A.down) φ ψ t₁ t₂ hL hR
  | true => exact sysTwoLev_ext.{1} (A := elFib A) φ ψ t₁ t₂ hL hR

private noncomputable def pshComp :
    ∀ {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ : PshFTm Γ) (A : PshTwoTy ℓ (pshExtI Γ))
      (u : PshTwoTm (pshExtI (pshExtF Γ φ))
        (pshSubTy (pshExtISub (pshWkI (pshExtF Γ φ) ≫ pshWkF Γ φ) (pshVarI _)) A))
      (a₀ : PshTwoTm Γ (pshSubTy (pshExtISub (𝟙 Γ) (pshI0 Γ)) A)),
      HEq (pshSubTm (pshWkF Γ φ) a₀) (pshSubTm (pshExtISub (𝟙 (pshExtF Γ φ)) (pshI0 _)) u) →
      PshTwoTm Γ (pshSubTy (pshExtISub (𝟙 Γ) (pshI1 Γ)) A)
  | false, _, φ, A, u, a₀, ha₀ => compLev.{0} φ (compFib A.down) u a₀ ha₀
  | true, _, φ, A, u, a₀, ha₀ => compLev.{1} φ (compFib A) u a₀ ha₀

private theorem pshComp_face {ℓ : Bool} {Γ : PshCtx.{0, 0, 1} CubeOmega} (φ : PshFTm Γ)
    (A : PshTwoTy ℓ (pshExtI Γ)) (u a₀ ha₀) :
    HEq (pshSubTm (pshWkF Γ φ) (pshComp φ A u a₀ ha₀))
      (pshSubTm (pshExtISub (𝟙 (pshExtF Γ φ)) (pshI1 _)) u) := by
  cases ℓ with
  | false => exact compLev_face.{0} φ (compFib A.down) u a₀ ha₀
  | true => exact compLev_face.{1} φ (compFib A) u a₀ ha₀

private theorem pshComp_sub {ℓ : Bool} {Δ Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Δ ⟶ Γ)
    (φ : PshFTm Γ) (A : PshTwoTy ℓ (pshExtI Γ)) (u a₀ ha₀)
    (u' : PshTwoTm (pshExtI (pshExtF Δ (substTm σ φ)))
      (pshSubTy (pshExtISub (pshWkI (pshExtF Δ (substTm σ φ)) ≫ pshWkF Δ (substTm σ φ))
        (pshVarI _)) (pshSubTy (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A)))
    (hu' : HEq u' (pshSubTm (pshExtISub (pshWkI (pshExtF Δ (substTm σ φ)) ≫
      pshLiftToF (pshWkF Δ (substTm σ φ) ≫ σ) (by rw [substTm_comp]; exact pshSubF_wkF _ _))
      (pshVarI _)) u))
    (a₀' : PshTwoTm Δ (pshSubTy (pshExtISub (𝟙 Δ) (pshI0 Δ))
      (pshSubTy (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A)))
    (ha₀' : HEq a₀' (pshSubTm σ a₀))
    (hcompat : HEq (pshSubTm (pshWkF Δ (substTm σ φ)) a₀')
      (pshSubTm (pshExtISub (𝟙 (pshExtF Δ (substTm σ φ))) (pshI0 _)) u')) :
    HEq (pshSubTm σ (pshComp φ A u a₀ ha₀))
      (pshComp (substTm σ φ) (pshSubTy (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A)
        u' a₀' hcompat) := by
  cases ℓ with
  | false =>
    change HEq (substTm σ (compLev.{0} φ (compFib A.down) u a₀ ha₀))
      (compLev.{0} (substTm σ φ)
        (compFib (substTm (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A.down)) u' a₀' hcompat)
    rw [compFib_substTm (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A.down]
    exact compLev_sub.{0} σ φ (compFib A.down) u a₀ ha₀ u' hu' a₀' ha₀' hcompat
  | true =>
    change HEq (substTm σ (compLev.{1} φ (compFib A) u a₀ ha₀))
      (compLev.{1} (substTm σ φ)
        (compFib (substTm (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A)) u' a₀' hcompat)
    rw [compFib_substTm (pshExtISub (pshWkI Δ ≫ σ) (pshVarI Δ)) A]
    exact compLev_sub.{1} σ φ (compFib A) u a₀ ha₀ u' hu' a₀' ha₀' hcompat

/-! ### Part 2: Assembly of `presheafGcttCwF : GcttCwF` -/

/-- The full presheaf model of Guarded Cubical Type Theory on `widehat(Cube × ω)`
(Section 3 of Birkedal et al., `arXiv:1606.05223`). -/
noncomputable def presheafGcttCwF : GcttCwF.{2, 1, 2, 1, 1, 1, 2} where
  toBaseCwF := pshBaseCwF
  nat := pshNat
  subTy_nat := pshSubTy_nat
  natZero := pshNatZero
  subTm_natZero := pshSubTm_natZero
  natSucc := pshNatSucc
  subTm_natSucc := pshSubTm_natSucc
  natRec := pshNatRec
  natRec_zero := pshNatRec_zero
  natRec_succ := pshNatRec_succ
  subTm_natRec := pshSubTm_natRec
  sigma := pshSigma
  subTy_sigma := pshSubTy_sigma
  pair := pshPair
  fst := pshFst
  snd := pshSnd
  fst_pair := pshFst_pair
  snd_pair := pshSnd_pair
  pair_eta := pshPair_eta
  subTm_fst := pshSubTm_fst
  subTm_snd := pshSubTm_snd
  subTm_pair := pshSubTm_pair
  pi := pshPi
  subTy_pi := pshSubTy_pi
  lam := pshLam
  app := pshApp
  app_lam := pshApp_lam
  lam_eta := pshLam_eta
  subTm_lam := pshSubTm_lam
  subTm_app := pshSubTm_app
  ITm := PshITm
  subI := substTm
  subI_id _ := rfl
  subI_comp _ _ _ := rfl
  i0 := pshI0
  i1 := pshI1
  iNeg := pshINeg
  iInf := pshIInf
  iSup := pshISup
  subI_i0 _ := PshTm.ext (funext fun _ ↦ rfl)
  subI_i1 _ := PshTm.ext (funext fun _ ↦ rfl)
  subI_iNeg _ _ := PshTm.ext (funext fun _ ↦ rfl)
  subI_iInf _ _ _ := PshTm.ext (funext fun _ ↦ rfl)
  subI_iSup _ _ _ := PshTm.ext (funext fun _ ↦ rfl)
  iNeg_i0 := pshINeg_i0
  iNeg_i1 := pshINeg_i1
  iNeg_iNeg := pshINeg_iNeg
  iInf_i0 := pshIInf_i0
  iInf_i1 := pshIInf_i1
  iInf_r_i0 := pshIInf_r_i0
  iInf_r_i1 := pshIInf_r_i1
  iSup_i0 := pshISup_i0
  iSup_i1 := pshISup_i1
  iNeg_iInf := pshINeg_iInf
  iNeg_iSup := pshINeg_iSup
  extI := pshExtI
  wkI := pshWkI
  varI := pshVarI
  extISub := pshExtISub
  extISub_wkI {_ Γ} σ r := extSubst_proj.{0, 0, 1, 0} (A := intervalTy omegaInterval Γ) σ r
  subI_extISub_varI _ _ := rfl
  compSub_extISub {_ _ Γ} τ σ r :=
    comp_extSubst.{0, 0, 1, 0} (A := intervalTy omegaInterval Γ) τ σ r
  extISub_eta {_ Γ} ρ := extSubst_eta.{0, 0, 1, 0} (A := intervalTy omegaInterval Γ) ρ
  FTm := PshFTm
  subF := substTm
  subF_id _ := rfl
  subF_comp _ _ _ := rfl
  f0 := pshF0
  f1 := pshF1
  fInf := pshFInf
  fSup := pshFSup
  eq0 := pshEq0
  eq1 := pshEq1
  subF_f0 _ := PshTm.ext (funext fun _ ↦ rfl)
  subF_f1 _ := PshTm.ext (funext fun _ ↦ rfl)
  subF_fInf _ _ _ := PshTm.ext (funext fun _ ↦ rfl)
  subF_fSup _ _ _ := PshTm.ext (funext fun _ ↦ rfl)
  subF_eq0 _ _ := PshTm.ext (funext fun _ ↦ rfl)
  subF_eq1 _ _ := PshTm.ext (funext fun _ ↦ rfl)
  fSup_f0 _ := PshTm.ext (funext fun _ ↦ Subtype.ext (Sieve.ext fun _ _ ↦
    ⟨fun h ↦ h.resolve_left id, Or.inr⟩))
  fSup_f1 _ := PshTm.ext (funext fun _ ↦ Subtype.ext (Sieve.ext fun _ _ ↦
    ⟨fun _ ↦ trivial, fun _ ↦ Or.inl trivial⟩))
  fSup_comm _ _ := PshTm.ext (funext fun _ ↦ Subtype.ext (Sieve.ext fun _ _ ↦ Or.comm))
  fInf_f1 _ := PshTm.ext (funext fun _ ↦ Subtype.ext (Sieve.ext fun _ _ ↦
    ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩))
  fInf_f0 _ := PshTm.ext (funext fun _ ↦ Subtype.ext (Sieve.ext fun _ _ ↦
    ⟨And.left, False.elim⟩))
  eq0_i0 := pshEq0_i0
  eq0_i1 := pshEq0_i1
  eq1_i0 := pshEq1_i0
  eq1_i1 := pshEq1_i1
  fInf_eq0_eq1 := pshFInf_eq0_eq1
  eq0_eq_f1 := pshEq0_eq_f1
  eq1_eq_f1 := pshEq1_eq_f1
  extF := pshExtF
  wkF := pshWkF
  subF_wkF := pshSubF_wkF
  liftToF := pshLiftToF
  liftToF_wkF := pshLiftToF_wkF
  liftToF_uniq := pshLiftToF_uniq
  emptySys := pshEmptySys
  emptySys_uniq := pshEmptySys_uniq
  sysTwo := pshSysTwo
  sysTwo_left := pshSysTwo_left
  sysTwo_right := pshSysTwo_right
  sysTwo_ext := pshSysTwo_ext
  path := pshPath
  subTy_path := pshSubTy_path
  plam := pshPlam
  papp := pshPapp
  papp_plam := pshPapp_plam
  plam_eta := pshPlam_eta
  papp_i0 := pshPapp_i0
  papp_i1 := pshPapp_i1
  subTm_plam := pshSubTm_plam
  subTm_papp := pshSubTm_papp
  comp := pshComp
  comp_face := pshComp_face
  comp_sub := pshComp_sub
  univ := univCode
  subTy_univ := subTy_univCode
  el := elCode
  code := codeEl
  el_code := elCode_codeEl
  code_el := codeEl_elCode
  el_subTm := elCode_subTm
  DelSub := PshDelSub
  emptyDel := pshEmptyDel
  later {_ _ _ _} ξ A := laterTwoTy ξ.sem A
  extDel := pshExtDel
  next {_ _ _ _} ξ {_} t := nextTwoTm ξ.sem t
  subDelCtx := pshSubDelCtx
  subDelProj := pshSubDelProj
  subDel := pshSubDel
  liftDel := pshLiftDel
  liftDel_comm := pshLiftDel_comm
  subTy_later := pshSubTy_later
  subTm_next := pshSubTm_next
  subDel_empty_ctx := pshSubDel_empty_ctx
  subDel_empty_proj := pshSubDel_empty_proj
  subDel_empty := pshSubDel_empty
  liftDel_empty := pshLiftDel_empty
  subDel_ext_ctx := pshSubDel_ext_ctx
  subDel_ext_proj := pshSubDel_ext_proj
  subDel_ext := pshSubDel_ext
  liftDel_ext := pshLiftDel_ext
  subDelCtx_id := pshSubDelCtx_id
  subDelProj_id := pshSubDelProj_id
  subDel_id := pshSubDel_id
  liftDel_id := pshLiftDel_id
  subDelCtx_comp := pshSubDelCtx_comp
  subDelProj_comp := pshSubDelProj_comp
  subDel_comp := pshSubDel_comp
  liftDel_comp := pshLiftDel_comp
  later_weaken := pshLater_weaken
  later_exchange := pshLater_exchange
  later_beta := pshLater_beta
  next_weaken := pshNext_weaken
  next_exchange := pshNext_exchange
  next_beta := pshNext_beta
  next_eta := pshNext_eta
  dfix := pshDfix
  subTm_dfix := pshSubTm_dfix
  dfix_one := pshDfix_one

theorem presheafGcttCwF_toBaseCwF : presheafGcttCwF.toBaseCwF = pshBaseCwF := by rfl

end ModelAssembly

/-! ### Part 3: Instantiation of Section 2 Results in `presheafGcttCwF` -/

section ModelInstantiations

/-- Functional extensionality instantiated in `presheafGcttCwF` (Section 2.1, line 336). -/
noncomputable def presheaf_funext {ℓ : Bool} {Γ : presheafGcttCwF.Ctx}
    {A B : presheafGcttCwF.Ty ℓ Γ} (f g : presheafGcttCwF.Tm Γ (presheafGcttCwF.arr A B)) :
    presheafGcttCwF.Tm Γ (presheafGcttCwF.arr
      (presheafGcttCwF.pi A (presheafGcttCwF.path (presheafGcttCwF.wkTy A B)
        (presheafGcttCwF.wkArrApp f) (presheafGcttCwF.wkArrApp g)))
      (presheafGcttCwF.path (presheafGcttCwF.arr A B) f g)) :=
  presheafGcttCwF.funext f g

/-- Extensionality for later types instantiated in `presheafGcttCwF`
(Example, equation `eq:later_ext`, lines 544–564). -/
noncomputable def presheaf_laterExt {ℓ : Bool} {Γ Δ : presheafGcttCwF.Ctx}
    {π : presheafGcttCwF.Sub Δ Γ} (ξ : presheafGcttCwF.DelSub Γ Δ π)
    (A : presheafGcttCwF.Ty ℓ Δ) (t u : presheafGcttCwF.Tm Δ A) :
    presheafGcttCwF.Tm Γ (presheafGcttCwF.arr
      (presheafGcttCwF.later ξ (presheafGcttCwF.path A t u))
      (presheafGcttCwF.path (presheafGcttCwF.later ξ A)
        (presheafGcttCwF.next ξ t) (presheafGcttCwF.next ξ u))) :=
  presheafGcttCwF.laterExt ξ A t u

/-- Canonical unfold lemma instantiated in `presheafGcttCwF`
(Lemma `prop:unfold-lemma`, lines 601–604). -/
noncomputable def presheaf_canonicalUnfoldPath {ℓ : Bool} {Γ : presheafGcttCwF.Ctx}
    (A : presheafGcttCwF.Ty ℓ Γ)
    (t : presheafGcttCwF.Tm (presheafGcttCwF.ext Γ (presheafGcttCwF.later0 A))
      (presheafGcttCwF.wkTy (presheafGcttCwF.later0 A) A)) :
    presheafGcttCwF.Tm Γ (presheafGcttCwF.path A (presheafGcttCwF.fix A t)
      (presheafGcttCwF.castTy (by
          rw [presheafGcttCwF.subTy_comp, presheafGcttCwF.sub0Sub_wk, presheafGcttCwF.subTy_id])
        (presheafGcttCwF.subTm (presheafGcttCwF.sub0Sub
          (presheafGcttCwF.pure (presheafGcttCwF.fix A t))) t))) :=
  presheafGcttCwF.canonicalUnfoldPath A t

/-- Unique guarded fixed points instantiated in `presheafGcttCwF`
(Proposition `prop:unique-fix`, lines 611–634). -/
noncomputable def presheaf_uniqueGuardedFix {ℓ : Bool} {Γ : presheafGcttCwF.Ctx}
    (A : presheafGcttCwF.Ty ℓ Γ)
    (f : presheafGcttCwF.Tm Γ (presheafGcttCwF.arr (presheafGcttCwF.later0 A) A))
    (a : presheafGcttCwF.Tm Γ A)
    (p : presheafGcttCwF.Tm Γ (presheafGcttCwF.path A a
      (presheafGcttCwF.appArr f (presheafGcttCwF.pure a)))) :
    presheafGcttCwF.Tm Γ (presheafGcttCwF.path A a
      (presheafGcttCwF.fix A (presheafGcttCwF.appArr
        (presheafGcttCwF.castTy (presheafGcttCwF.subTy_arr _ (presheafGcttCwF.later0 A) A)
          (presheafGcttCwF.wkTm (presheafGcttCwF.later0 A) f))
        (presheafGcttCwF.var0 Γ (presheafGcttCwF.later0 A))))) :=
  presheafGcttCwF.uniqueGuardedFix A f a p

/-- Guarded Curry `Y` combinator fixed-point property instantiated in `presheafGcttCwF`
(Proposition `prop:Y-is-fixed-point-combinator`, Part 1, lines 762–770). -/
noncomputable def presheaf_yComb_is_fixed_point_combinator {Γ : presheafGcttCwF.Ctx}
    (A : presheafGcttCwF.Ty false Γ)
    (f : presheafGcttCwF.Tm Γ (presheafGcttCwF.arr (presheafGcttCwF.later0 A) A)) :
    presheafGcttCwF.Tm Γ (presheafGcttCwF.path A (presheafGcttCwF.yCombApp A f)
      (presheafGcttCwF.appArr f (presheafGcttCwF.pure (presheafGcttCwF.yCombApp A f)))) :=
  presheafGcttCwF.yComb_is_fixed_point_combinator A f

/-- Path equality `Y ~ fix` instantiated in `presheafGcttCwF`
(Proposition `prop:Y-is-fixed-point-combinator`, Part 2, line 764). -/
noncomputable def presheaf_yComb_path_eq_fix {Γ : presheafGcttCwF.Ctx}
    (A : presheafGcttCwF.Ty false Γ) :
    presheafGcttCwF.Tm Γ (presheafGcttCwF.path
      (presheafGcttCwF.arr (presheafGcttCwF.arr (presheafGcttCwF.later0 A) A) A)
      (presheafGcttCwF.yComb A) (presheafGcttCwF.fixComb A)) :=
  presheafGcttCwF.yComb_path_eq_fix A

/-- `zipWith` preserves commutativity instantiated in `presheafGcttCwF`
(Proposition `prop:zipwith-preserves-comm`, lines 685–744). -/
noncomputable def presheaf_zipWith_preserves_comm {Γ : presheafGcttCwF.Ctx}
    {A B : presheafGcttCwF.Ty false Γ}
    (f : presheafGcttCwF.Tm Γ (presheafGcttCwF.arr A (presheafGcttCwF.arr A B)))
    (c : presheafGcttCwF.Tm Γ (presheafGcttCwF.isCommTy f)) :
    presheafGcttCwF.Tm Γ (presheafGcttCwF.isCommTy (presheafGcttCwF.zipWith f)) :=
  presheafGcttCwF.zipWith_preserves_comm f c

end ModelInstantiations

/-! ### Part 4: Unconditional Non-Degenerate Intended-Domain Witnesses -/

section NonDegenerateWitnesses

/-- The canonical element at stage `(Cube.empty, 0)` of the empty presheaf context. -/
private def emptyStage0 : (emptyCtx.{0, 0, 1} CubeOmega).Elements :=
  elMk (op (Cube.empty, 0)) PUnit.unit

/-- Non-degeneracy of `Nat` in `presheafGcttCwF`: `0 ≠ 1` in the empty context. -/
theorem presheaf_nat_nondegenerate :
    presheafGcttCwF.natZero (ℓ := false) presheafGcttCwF.emptyCtx ≠
      presheafGcttCwF.natSucc (presheafGcttCwF.natZero (ℓ := false) presheafGcttCwF.emptyCtx) := by
  intro h
  change natZeroLev.{0} (emptyCtx.{0, 0, 1} CubeOmega) =
    natSuccLev.{0} (natZeroLev.{0} (emptyCtx.{0, 0, 1} CubeOmega)) at h
  have hdec := congrArg (fun t : PshTm _ _ ↦ natDecodeVal (t.eval emptyStage0)) h
  rw [natZeroLev_eval, natSuccLev_eval, natZeroLev_eval, natDecode_encode,
    natDecode_encode] at hdec
  exact Nat.zero_ne_one hdec

/-- A constant stream of zeros over `emptyCtx` constructed via `fix` and `consStream`. -/
noncomputable def presheafZeroStream :
    presheafGcttCwF.Tm presheafGcttCwF.emptyCtx
      (presheafGcttCwF.gstream (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx)) :=
  let Γ := presheafGcttCwF.emptyCtx
  let N := presheafGcttCwF.nat (ℓ := false) Γ
  let S := presheafGcttCwF.gstream N
  let w := presheafGcttCwF.wk Γ (presheafGcttCwF.later0 S)
  let Nw := presheafGcttCwF.subTy w N
  let z : presheafGcttCwF.Tm (presheafGcttCwF.ext Γ (presheafGcttCwF.later0 S)) Nw :=
    presheafGcttCwF.castTy (presheafGcttCwF.subTy_nat w).symm (presheafGcttCwF.natZero _)
  let tl : presheafGcttCwF.Tm (presheafGcttCwF.ext Γ (presheafGcttCwF.later0 S))
      (presheafGcttCwF.later0 (presheafGcttCwF.gstream Nw)) :=
    presheafGcttCwF.castTy (by rw [presheafGcttCwF.subTy_later0, presheafGcttCwF.subTy_gstream])
      (presheafGcttCwF.var0 Γ (presheafGcttCwF.later0 S))
  presheafGcttCwF.fix S (presheafGcttCwF.castTy (presheafGcttCwF.subTy_gstream w N).symm
    (presheafGcttCwF.consStream Nw z tl))

/-- Non-degeneracy of guarded `Nat`-streams in `presheafGcttCwF`: there exist two closed guarded
streams with distinct heads `0 ≠ 1` (hence `s₀ ≠ s₁`). -/
theorem presheaf_gstream_nondegenerate :
    ∃ s₀ s₁ : presheafGcttCwF.Tm presheafGcttCwF.emptyCtx
        (presheafGcttCwF.gstream (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx)),
      presheafGcttCwF.hdStream _ s₀ ≠ presheafGcttCwF.hdStream _ s₁ ∧ s₀ ≠ s₁ := by
  let Γ := presheafGcttCwF.emptyCtx
  let N := presheafGcttCwF.nat (ℓ := false) Γ
  let tl := presheafGcttCwF.sndProd (presheafGcttCwF.castTy (presheafGcttCwF.gstream_eq_prod N)
    presheafZeroStream)
  let z0 := presheafGcttCwF.natZero (ℓ := false) Γ
  let z1 := presheafGcttCwF.natSucc z0
  let s₀ := presheafGcttCwF.castTy (presheafGcttCwF.gstream_eq_prod N).symm
    (presheafGcttCwF.pairProd z0 tl)
  let s₁ := presheafGcttCwF.castTy (presheafGcttCwF.gstream_eq_prod N).symm
    (presheafGcttCwF.pairProd z1 tl)
  refine ⟨s₀, s₁, ?_, ?_⟩
  · rw [presheafGcttCwF.hdStream_pairProd N z0 tl, presheafGcttCwF.hdStream_pairProd N z1 tl]
    exact presheaf_nat_nondegenerate
  · intro heq
    have hhd_eq := congrArg (presheafGcttCwF.hdStream N) heq
    rw [presheafGcttCwF.hdStream_pairProd N z0 tl,
      presheafGcttCwF.hdStream_pairProd N z1 tl] at hhd_eq
    exact presheaf_nat_nondegenerate hhd_eq

/-- Internal addition `add : Nat → Nat → Nat` in `presheafGcttCwF` defined via `natRec`. -/
noncomputable def presheafNatAdd :
    presheafGcttCwF.Tm presheafGcttCwF.emptyCtx
      (presheafGcttCwF.arr (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx)
        (presheafGcttCwF.arr (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx)
          (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx))) :=
  let Γ := presheafGcttCwF.emptyCtx
  let N := presheafGcttCwF.nat (ℓ := false) Γ
  let Γ1 := presheafGcttCwF.ext Γ N
  let N1 := presheafGcttCwF.wkTy N N
  let Γ2 := presheafGcttCwF.ext Γ1 N1
  let w2 := presheafGcttCwF.wk2 Γ N N
  let x : presheafGcttCwF.Tm Γ2 (presheafGcttCwF.nat (ℓ := false) Γ2) :=
    presheafGcttCwF.castTy (presheafGcttCwF.subTy_nat w2) (presheafGcttCwF.var1 Γ N N1)
  let y : presheafGcttCwF.Tm Γ2 (presheafGcttCwF.nat (ℓ := false) Γ2) :=
    presheafGcttCwF.castTy (by rw [presheafGcttCwF.subTy_comp, presheafGcttCwF.subTy_nat])
      (presheafGcttCwF.var0 Γ1 N1)
  let N2 := presheafGcttCwF.nat (ℓ := false) Γ2
  let stepCtx := presheafGcttCwF.ext (presheafGcttCwF.ext Γ2 N2)
    (presheafGcttCwF.subTy (presheafGcttCwF.wk Γ2 N2) N2)
  let step : presheafGcttCwF.Tm stepCtx
      (presheafGcttCwF.subTy (presheafGcttCwF.compSub (presheafGcttCwF.wk _ _)
        (presheafGcttCwF.wk Γ2 N2)) N2) :=
    presheafGcttCwF.castTy (by rw [presheafGcttCwF.subTy_nat])
      (presheafGcttCwF.natSucc (presheafGcttCwF.castTy
        (by rw [presheafGcttCwF.subTy_comp, presheafGcttCwF.subTy_nat])
        (presheafGcttCwF.var0 (presheafGcttCwF.ext Γ2 N2)
          (presheafGcttCwF.subTy (presheafGcttCwF.wk Γ2 N2) N2))))
  let body : presheafGcttCwF.Tm Γ2 (presheafGcttCwF.subTy (presheafGcttCwF.wk Γ1 N1) N1) :=
    presheafGcttCwF.castTy (by
        dsimp only [N1]
        rw [presheafGcttCwF.subTy_wkTy, presheafGcttCwF.subTy_nat])
      (presheafGcttCwF.natRec N2 y step x)
  presheafGcttCwF.lam (presheafGcttCwF.castTy
    (presheafGcttCwF.subTy_arr (presheafGcttCwF.wk Γ N) N N).symm
    (presheafGcttCwF.lam body))

private theorem natRecVal_succStep {Γ : PshCtx.{0, 0, 1} CubeOmega}
    (y : PshTm Γ (elFib (natCode.{0} Γ)))
    (step : PshTm (extCtx (extCtx Γ (elFib (natCode.{0} Γ)))
        (substTy (projCtx.{0, 0, 1, 0} Γ (elFib (natCode.{0} Γ))) (elFib (natCode.{0} Γ))))
      (substTy (projCtx.{0, 0, 1, 0} _ _ ≫ projCtx.{0, 0, 1, 0} Γ (elFib (natCode.{0} Γ)))
        (elFib (natCode.{0} Γ))))
    (hstep : ∀ (e : Γ.Elements) (k : ℕ) (a : (elFib (natCode.{0} Γ)).obj e),
      natDecodeVal (step.eval (extEl e.obj (extPair (elFib (natCode.{0} Γ)) e.val
        (natEncodeVal.{0} e k)) a)) = natDecodeVal a + 1)
    (e : Γ.Elements) (n : ℕ) :
    natDecodeVal (natRecVal y step e n) = natDecodeVal (y.eval e) + n := by
  induction n with
  | zero => rw [natRecVal_zero, Nat.add_zero]
  | succ k ih =>
    rw [natRecVal_succ]
    exact (hstep e k (natRecVal y step e k)).trans (by rw [ih, Nat.add_assoc])

private theorem presheafNatAdd_beta {Γ : presheafGcttCwF.Ctx}
    (σ : presheafGcttCwF.Sub Γ presheafGcttCwF.emptyCtx)
    (a b : presheafGcttCwF.Tm Γ (presheafGcttCwF.subTy σ (presheafGcttCwF.nat (ℓ := false)
      presheafGcttCwF.emptyCtx))) :
    let Γ0 := presheafGcttCwF.emptyCtx
    let N0 := presheafGcttCwF.nat (ℓ := false) Γ0
    let Γ1 := presheafGcttCwF.ext Γ0 N0
    let N1 := presheafGcttCwF.wkTy N0 N0
    let Γ2 := presheafGcttCwF.ext Γ1 N1
    let w2 := presheafGcttCwF.wk2 Γ0 N0 N0
    let N2 := presheafGcttCwF.nat (ℓ := false) Γ2
    let x : presheafGcttCwF.Tm Γ2 N2 :=
      presheafGcttCwF.castTy (presheafGcttCwF.subTy_nat w2) (presheafGcttCwF.var1 Γ0 N0 N1)
    let y : presheafGcttCwF.Tm Γ2 N2 :=
      presheafGcttCwF.castTy (by rw [presheafGcttCwF.subTy_comp, presheafGcttCwF.subTy_nat])
        (presheafGcttCwF.var0 Γ1 N1)
    let stepCtx := presheafGcttCwF.ext (presheafGcttCwF.ext Γ2 N2)
      (presheafGcttCwF.subTy (presheafGcttCwF.wk Γ2 N2) N2)
    let step : presheafGcttCwF.Tm stepCtx
        (presheafGcttCwF.subTy (presheafGcttCwF.compSub (presheafGcttCwF.wk _ _)
          (presheafGcttCwF.wk Γ2 N2)) N2) :=
      presheafGcttCwF.castTy (by rw [presheafGcttCwF.subTy_nat])
        (presheafGcttCwF.natSucc (presheafGcttCwF.castTy
          (by rw [presheafGcttCwF.subTy_comp, presheafGcttCwF.subTy_nat])
          (presheafGcttCwF.var0 (presheafGcttCwF.ext Γ2 N2)
            (presheafGcttCwF.subTy (presheafGcttCwF.wk Γ2 N2) N2))))
    let body : presheafGcttCwF.Tm Γ2 (presheafGcttCwF.subTy (presheafGcttCwF.wk Γ1 N1) N1) :=
      presheafGcttCwF.castTy (by
          dsimp only [N1]
          rw [presheafGcttCwF.subTy_wkTy, presheafGcttCwF.subTy_nat])
        (presheafGcttCwF.natRec N2 y step x)
    let τ : presheafGcttCwF.Sub Γ Γ2 := presheafGcttCwF.extSub (presheafGcttCwF.extSub σ a)
      (presheafGcttCwF.castTy (by
        dsimp only [N1]
        rw [presheafGcttCwF.subTy_wkTy, presheafGcttCwF.extSub_wk]) b)
    HEq (presheafGcttCwF.app2 (presheafGcttCwF.subArr2 σ presheafNatAdd) a b)
      (presheafGcttCwF.subTm τ body) := by
  intro Γ0 N0 Γ1 N1 Γ2 w2 N2 x y stepCtx step body τ
  rw [presheafGcttCwF.app2_eq]
  dsimp only [presheafNatAdd]
  have h_arr1 : presheafGcttCwF.subTy (presheafGcttCwF.liftSub σ N0)
        (presheafGcttCwF.wkTy N0 (presheafGcttCwF.arr N0 N0)) =
      presheafGcttCwF.wkTy (presheafGcttCwF.subTy σ N0)
        (presheafGcttCwF.arr (presheafGcttCwF.subTy σ N0) (presheafGcttCwF.subTy σ N0)) := by
    rw [presheafGcttCwF.subTy_wkTy, presheafGcttCwF.liftSub_wk, ← presheafGcttCwF.wkTy_subTy,
      presheafGcttCwF.subTy_arr]
  have hlam1_cast : ∀ {P₁ P₂ : presheafGcttCwF.Ty false (presheafGcttCwF.ext Γ
        (presheafGcttCwF.subTy σ N0))} (hP : P₁ = P₂)
      (t : presheafGcttCwF.Tm (presheafGcttCwF.ext Γ (presheafGcttCwF.subTy σ N0)) P₁),
      HEq (presheafGcttCwF.lam t) (presheafGcttCwF.lam (presheafGcttCwF.castTy hP t)) := by
    rintro _ _ rfl _; rfl
  let innerLam : presheafGcttCwF.Tm Γ1 (presheafGcttCwF.wkTy N0 (presheafGcttCwF.arr N0 N0)) :=
    presheafGcttCwF.castTy (presheafGcttCwF.subTy_arr _ N0 N0).symm (presheafGcttCwF.lam body)
  have hlam1 : HEq (presheafGcttCwF.subArr2 σ (presheafGcttCwF.lam innerLam))
      (presheafGcttCwF.lam (presheafGcttCwF.castTy h_arr1
        (presheafGcttCwF.subTm (presheafGcttCwF.liftSub σ N0) innerLam))) :=
    (presheafGcttCwF.subArr2_heq σ (presheafGcttCwF.lam innerLam)).trans
      ((presheafGcttCwF.subTm_lam σ innerLam).trans (hlam1_cast h_arr1 _))
  have h1 : HEq (presheafGcttCwF.appArr
        (presheafGcttCwF.subArr2 σ (presheafGcttCwF.lam innerLam)) a)
      (presheafGcttCwF.subTm (presheafGcttCwF.extSub σ a) innerLam) := by
    refine (presheafGcttCwF.appArr_congr rfl rfl hlam1 HEq.rfl).trans ?_
    refine (presheafGcttCwF.appArr_lam _ a).trans ?_
    refine (presheafGcttCwF.subTm_castTy _ _ _).trans ?_
    refine (presheafGcttCwF.subTm_comp _ _ innerLam).trans ?_
    rw [presheafGcttCwF.compSub_sub0Sub_liftSub]
  have hA_eq : presheafGcttCwF.subTy σ N0 =
      presheafGcttCwF.subTy (presheafGcttCwF.extSub σ a) N1 := by
    dsimp only [N1]
    rw [presheafGcttCwF.subTy_wkTy, presheafGcttCwF.extSub_wk]
  have h_arr2 : presheafGcttCwF.subTy (presheafGcttCwF.liftSub (presheafGcttCwF.extSub σ a) N1)
        (presheafGcttCwF.subTy (presheafGcttCwF.wk Γ1 N1) N1) =
      presheafGcttCwF.wkTy (presheafGcttCwF.subTy (presheafGcttCwF.extSub σ a) N1)
        (presheafGcttCwF.subTy σ N0) := by
    have hwk : presheafGcttCwF.compSub (presheafGcttCwF.liftSub (presheafGcttCwF.extSub σ a) N1)
          (presheafGcttCwF.wk Γ1 N1) =
        presheafGcttCwF.compSub (presheafGcttCwF.wk Γ
          (presheafGcttCwF.subTy (presheafGcttCwF.extSub σ a) N1))
          (presheafGcttCwF.extSub σ a) :=
      presheafGcttCwF.liftSub_wk (presheafGcttCwF.extSub σ a) N1
    exact (presheafGcttCwF.subTy_comp _ _ N1).trans
      ((congrArg (fun ρ ↦ presheafGcttCwF.subTy ρ N1) hwk).trans
        ((presheafGcttCwF.subTy_comp _ _ N1).symm.trans
          (congrArg (presheafGcttCwF.subTy _) hA_eq.symm)))
  have hlam2_cast : ∀ {P₁ P₂ : presheafGcttCwF.Ty false (presheafGcttCwF.ext Γ
        (presheafGcttCwF.subTy (presheafGcttCwF.extSub σ a) N1))} (hP : P₁ = P₂)
      (t : presheafGcttCwF.Tm (presheafGcttCwF.ext Γ
        (presheafGcttCwF.subTy (presheafGcttCwF.extSub σ a) N1)) P₁),
      HEq (presheafGcttCwF.lam t) (presheafGcttCwF.lam (presheafGcttCwF.castTy hP t)) := by
    rintro _ _ rfl _; rfl
  have h2 : HEq (presheafGcttCwF.subTm (presheafGcttCwF.extSub σ a) innerLam)
      (presheafGcttCwF.lam (presheafGcttCwF.castTy h_arr2
        (presheafGcttCwF.subTm (presheafGcttCwF.liftSub (presheafGcttCwF.extSub σ a) N1) body))) :=
    (presheafGcttCwF.subTm_castTy _ _ _).trans
      ((presheafGcttCwF.subTm_lam _ body).trans (hlam2_cast h_arr2 _))
  refine (presheafGcttCwF.appArr_congr hA_eq rfl (h1.trans h2)
    (presheafGcttCwF.castTy_heq hA_eq b).symm).trans ?_
  refine (presheafGcttCwF.appArr_lam _ _).trans ?_
  refine (presheafGcttCwF.subTm_castTy _ _ _).trans ?_
  refine (presheafGcttCwF.subTm_comp _ _ body).trans ?_
  rw [presheafGcttCwF.compSub_sub0Sub_liftSub]

private theorem presheafNatAdd_eval {Γ : PshCtx.{0, 0, 1} CubeOmega} (σ : Γ ⟶ emptyCtx CubeOmega)
    (a b : PshTwoTm Γ (pshSubTy σ (pshNat (ℓ := false) (emptyCtx CubeOmega)))) (e : Γ.Elements) :
    natDecodeVal (((presheafGcttCwF.castTy (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ)
        (presheafGcttCwF.app2 (Γ := Γ) (presheafGcttCwF.subArr2 (Δ := Γ) σ presheafNatAdd)
          a b)) : PshTm Γ (elFib (natCode.{0} Γ))).eval e) =
      natDecodeVal (((presheafGcttCwF.castTy (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ)
          b) : PshTm Γ (elFib (natCode.{0} Γ))).eval e) +
        natDecodeVal (((presheafGcttCwF.castTy (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ)
          a) : PshTm Γ (elFib (natCode.{0} Γ))).eval e) := by
  let Γ0 : PshCtx.{0, 0, 1} CubeOmega := emptyCtx.{0, 0, 1} CubeOmega
  let N0 : PshTwoTy false Γ0 := pshNat (ℓ := false) Γ0
  let Γ1 : PshCtx.{0, 0, 1} CubeOmega := pshExt Γ0 N0
  let N1 : PshTwoTy false Γ1 := pshSubTy (pshWk Γ0 N0) N0
  let Γ2 : PshCtx.{0, 0, 1} CubeOmega := pshExt Γ1 N1
  let w2 : Γ2 ⟶ Γ0 := pshWk Γ1 N1 ≫ pshWk Γ0 N0
  let N2 : PshTwoTy false Γ2 := pshNat (ℓ := false) Γ2
  let x : PshTm Γ2 (elFib (natCode.{0} Γ2)) :=
    pshBaseCwF.castTy (ℓ := false) (pshSubTy_nat (ℓ := false) w2)
      (pshBaseCwF.var1 (ℓ₁ := false) (ℓ₂ := false) Γ0 N0 N1)
  let y : PshTm Γ2 (elFib (natCode.{0} Γ2)) :=
    pshBaseCwF.castTy (ℓ := false)
      ((pshSubTy_comp (pshWk Γ1 N1) (pshWk Γ0 N0) N0).trans (pshSubTy_nat (ℓ := false) _))
      (pshVar0 Γ1 N1)
  let step : PshTm (extCtx (extCtx Γ2 (elFib (natCode.{0} Γ2)))
        (substTy (projCtx.{0, 0, 1, 0} Γ2 (elFib (natCode.{0} Γ2))) (elFib (natCode.{0} Γ2))))
      (substTy (projCtx.{0, 0, 1, 0} _ _ ≫ projCtx.{0, 0, 1, 0} Γ2 (elFib (natCode.{0} Γ2)))
        (elFib (natCode.{0} Γ2))) :=
    pshBaseCwF.castTy (ℓ := false) (pshSubTy_nat (ℓ := false) _).symm
      (natSuccLev.{0} (pshBaseCwF.castTy (ℓ := false)
        ((pshSubTy_comp (pshWk (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2))
          (pshWk Γ2 N2) N2).trans (pshSubTy_nat (ℓ := false) _))
        (pshVar0 (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2))))
  have hb_ty : pshSubTy σ N0 = pshSubTy (pshExtSub σ a) N1 :=
    (congrArg (fun ρ ↦ pshSubTy ρ N0) (pshBaseCwF.extSub_wk (ℓ := false) (A := N0) σ a)).symm.trans
      (pshSubTy_comp (pshExtSub σ a) (pshWk Γ0 N0) N0).symm
  let τ : Γ ⟶ Γ2 := pshExtSub (pshExtSub σ a) (pshBaseCwF.castTy (ℓ := false) hb_ty b)
  let e2 : Γ2.Elements := τ.mapElements.obj e
  have happ : HEq (presheafGcttCwF.app2 (Γ := Γ)
        (presheafGcttCwF.subArr2 (Δ := Γ) σ presheafNatAdd) a b)
      (pshSubTm (ℓ := false) (Δ := Γ) (Γ := Γ2) (A := pshSubTy (pshWk Γ1 N1) N1) τ
        (pshBaseCwF.castTy (ℓ := false) (Γ := Γ2)
          ((pshSubTy_comp (pshWk Γ1 N1) (pshWk Γ0 N0) N0).trans (pshSubTy_nat (ℓ := false) _)).symm
          (natRecLev.{0} y step x))) :=
    presheafNatAdd_beta (Γ := Γ) σ a b
  have hlhs_heq : HEq (((presheafGcttCwF.castTy (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ)
        (presheafGcttCwF.app2 (Γ := Γ) (presheafGcttCwF.subArr2 (Δ := Γ) σ presheafNatAdd)
          a b)) : PshTm Γ (elFib (natCode.{0} Γ))).eval e)
      ((natRecLev.{0} y step x).eval e2) := by
    have h1 := psh_heq_eval_f (presheafGcttCwF.subTy_nat (Δ := Γ) σ).symm
      (pshBaseCwF.castTy_heq (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ)
        (presheafGcttCwF.app2 (Γ := Γ) (presheafGcttCwF.subArr2 (Δ := Γ) σ presheafNatAdd) a b)) e
    have hT : pshSubTy σ N0 = pshSubTy τ (pshSubTy (pshWk Γ1 N1) N1) := by
      have hτ : τ ≫ pshWk Γ1 N1 ≫ pshWk Γ0 N0 = σ :=
        (Category.assoc τ _ _).symm.trans
          ((congrArg (· ≫ pshWk Γ0 N0)
            (pshBaseCwF.extSub_wk (ℓ := false) (A := N1) (pshExtSub σ a) _)).trans
            (pshBaseCwF.extSub_wk (ℓ := false) (A := N0) σ a))
      exact (congrArg (fun ρ ↦ pshSubTy ρ N0) hτ).symm.trans
        ((pshSubTy_comp τ (pshWk Γ1 N1 ≫ pshWk Γ0 N0) N0).symm.trans
          (congrArg (pshSubTy τ) (pshSubTy_comp (pshWk Γ1 N1) (pshWk Γ0 N0) N0).symm))
    have h2 := psh_heq_eval_f hT happ e
    have h3 := psh_heq_eval_f
      ((pshSubTy_comp (pshWk Γ1 N1) (pshWk Γ0 N0) N0).trans (pshSubTy_nat (ℓ := false) _))
      (pshBaseCwF.castTy_heq (ℓ := false)
        ((pshSubTy_comp (pshWk Γ1 N1) (pshWk Γ0 N0) N0).trans (pshSubTy_nat (ℓ := false) _)).symm
        (natRecLev.{0} y step x)) e2
    exact h1.trans (h2.trans h3)
  have hdec_lhs : natDecodeVal (((presheafGcttCwF.castTy (ℓ := false)
        (presheafGcttCwF.subTy_nat (Δ := Γ) σ)
        (presheafGcttCwF.app2 (Γ := Γ) (presheafGcttCwF.subArr2 (Δ := Γ) σ presheafNatAdd)
          a b)) : PshTm Γ (elFib (natCode.{0} Γ))).eval e) =
      natDecodeVal ((natRecLev.{0} y step x).eval e2) :=
    natDecodeVal_of_heq hlhs_heq
  rw [hdec_lhs, natRecLev_eval]
  rw [natRecVal_succStep y step (fun e' k v ↦ by
    have hsubN : pshNat (ℓ := false) (pshExt (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2)) =
        pshSubTy (pshWk (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2) ≫ pshWk Γ2 N2) N2 :=
      (pshSubTy_nat (ℓ := false) _).symm
    have hsubV : pshSubTy (pshWk (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2))
          (pshSubTy (pshWk Γ2 N2) N2) =
        pshNat (ℓ := false) (pshExt (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2)) :=
      (pshSubTy_comp _ _ N2).trans (pshSubTy_nat (ℓ := false) _)
    let e'' : (pshExt (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2)).Elements :=
      extEl e'.obj (extPair (elFib (natCode.{0} Γ2)) e'.val (natEncodeVal.{0} e' k)) v
    have h1 := psh_heq_eval_f hsubN.symm
      (pshBaseCwF.castTy_heq (ℓ := false) hsubN
        (natSuccLev.{0} (pshBaseCwF.castTy (ℓ := false) hsubV
          (pshVar0 (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2))))) e''
    have hdec_s : natDecodeVal (step.eval e'') =
        natDecodeVal ((natSuccLev.{0} (pshBaseCwF.castTy (ℓ := false) hsubV
          (pshVar0 (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2)))).eval e'') :=
      natDecodeVal_of_heq h1
    have hv := psh_heq_eval_f hsubV.symm
      (pshBaseCwF.castTy_heq (ℓ := false) hsubV
        (pshVar0 (pshExt Γ2 N2) (pshSubTy (pshWk Γ2 N2) N2))) e''
    exact hdec_s.trans ((congrArg natDecodeVal (natSuccLev_eval _ e'')).trans
      ((natDecode_encode e'' _).trans (congrArg (· + 1) (natDecodeVal_of_heq hv))))) e2]
  have hy_eq : natDecodeVal (y.eval e2) =
      natDecodeVal (((presheafGcttCwF.castTy (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ)
        b) : PshTm Γ (elFib (natCode.{0} Γ))).eval e) := by
    have hty_y : pshSubTy (pshWk Γ1 N1) N1 = N2 :=
      (pshSubTy_comp (pshWk Γ1 N1) (pshWk Γ0 N0) N0).trans (pshSubTy_nat (ℓ := false) _)
    have h1 := psh_heq_eval_f hty_y.symm
      (pshBaseCwF.castTy_heq (ℓ := false) hty_y (pshVar0 Γ1 N1)) e2
    have h2 := psh_heq_eval_f hb_ty.symm (pshBaseCwF.castTy_heq (ℓ := false) hb_ty b) e
    have h3 := psh_heq_eval_f (presheafGcttCwF.subTy_nat (Δ := Γ) σ).symm
      (pshBaseCwF.castTy_heq (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ) b) e
    exact natDecodeVal_of_heq (h1.trans (h2.trans h3.symm))
  have hx_eq : natDecodeVal (x.eval e2) =
      natDecodeVal (((presheafGcttCwF.castTy (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ)
        a) : PshTm Γ (elFib (natCode.{0} Γ))).eval e) := by
    have h1 := psh_heq_eval_f (pshSubTy_nat (ℓ := false) w2).symm
      (pshBaseCwF.castTy_heq (ℓ := false) (pshSubTy_nat (ℓ := false) w2)
        (pshBaseCwF.var1 (ℓ₁ := false) (ℓ₂ := false) Γ0 N0 N1)) e2
    have h2 := psh_heq_eval_f (pshSubTy_comp (pshWk Γ1 N1) (pshWk Γ0 N0) N0).symm
      (pshBaseCwF.var1_heq_wkTm_var0 (ℓ₁ := false) (ℓ₂ := false) Γ0 N0 N1) e2
    have h3 := psh_heq_eval_f (presheafGcttCwF.subTy_nat (Δ := Γ) σ).symm
      (pshBaseCwF.castTy_heq (ℓ := false) (presheafGcttCwF.subTy_nat (Δ := Γ) σ) a) e
    exact natDecodeVal_of_heq (h1.trans (h2.trans h3.symm))
  rw [hy_eq, hx_eq]

/-- Pointwise commutativity of `presheafNatAdd` in `presheafGcttCwF`. -/
theorem presheafNatAdd_comm_eq {Γ : presheafGcttCwF.Ctx}
    (σ : presheafGcttCwF.Sub Γ presheafGcttCwF.emptyCtx)
    (a b : presheafGcttCwF.Tm Γ (presheafGcttCwF.subTy σ (presheafGcttCwF.nat (ℓ := false)
      presheafGcttCwF.emptyCtx))) :
    presheafGcttCwF.app2 (presheafGcttCwF.subArr2 σ presheafNatAdd) a b =
      presheafGcttCwF.app2 (presheafGcttCwF.subArr2 σ presheafNatAdd) b a := by
  have hcast_inj : ∀ (t₁ t₂ : presheafGcttCwF.Tm Γ (presheafGcttCwF.subTy σ
      (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx))),
      presheafGcttCwF.castTy (presheafGcttCwF.subTy_nat σ) t₁ =
        presheafGcttCwF.castTy (presheafGcttCwF.subTy_nat σ) t₂ → t₁ = t₂ := by
    intro t₁ t₂ h
    exact eq_of_heq ((presheafGcttCwF.castTy_heq _ t₁).symm.trans
      ((heq_of_eq h).trans (presheafGcttCwF.castTy_heq _ t₂)))
  apply hcast_inj
  let Γ' : PshCtx.{0, 0, 1} CubeOmega := Γ
  let lhs : PshTm Γ' (elFib (natCode.{0} Γ')) :=
    presheafGcttCwF.castTy (ℓ := false) (presheafGcttCwF.subTy_nat σ)
      (presheafGcttCwF.app2 (presheafGcttCwF.subArr2 σ presheafNatAdd) a b)
  let rhs : PshTm Γ' (elFib (natCode.{0} Γ')) :=
    presheafGcttCwF.castTy (ℓ := false) (presheafGcttCwF.subTy_nat σ)
      (presheafGcttCwF.app2 (presheafGcttCwF.subArr2 σ presheafNatAdd) b a)
  change lhs = rhs
  apply PshTm.ext; funext e
  rw [← natEncode_decode (lhs.eval e), ← natEncode_decode (rhs.eval e)]
  congr 1
  exact (presheafNatAdd_eval (Γ := Γ') σ a b e).trans
    ((Nat.add_comm _ _).trans (presheafNatAdd_eval (Γ := Γ') σ b a e).symm)

/-- Internal commutativity witness `isCommTy presheafNatAdd` in `presheafGcttCwF`. -/
noncomputable def presheafNatAdd_isComm :
    presheafGcttCwF.Tm presheafGcttCwF.emptyCtx (presheafGcttCwF.isCommTy presheafNatAdd) :=
  let Γ := presheafGcttCwF.emptyCtx
  let N := presheafGcttCwF.nat (ℓ := false) Γ
  let Γ1 := presheafGcttCwF.ext Γ N
  let w := presheafGcttCwF.wk2 Γ N N
  let g2 := presheafGcttCwF.subArr2 w presheafNatAdd
  let x := presheafGcttCwF.var1 Γ N (presheafGcttCwF.wkTy N N)
  let y := presheafGcttCwF.castTy (presheafGcttCwF.subTy_comp _ _ N)
    (presheafGcttCwF.var0 Γ1 (presheafGcttCwF.wkTy N N))
  presheafGcttCwF.mkIsComm (presheafGcttCwF.castTy
    (congrArg (presheafGcttCwF.path (presheafGcttCwF.subTy w N) (presheafGcttCwF.app2 g2 x y))
      (presheafNatAdd_comm_eq w x y))
    (presheafGcttCwF.pathRefl (presheafGcttCwF.app2 g2 x y)))

/-- Non-triviality of `presheafNatAdd`: `1 + 2 = 3` and `0 + 0 ≠ 1 + 0` in `presheafGcttCwF`. -/
theorem presheafNatAdd_one_two :
    let Γ := presheafGcttCwF.emptyCtx
    let n0 := presheafGcttCwF.natZero (ℓ := false) Γ
    let n1 := presheafGcttCwF.natSucc n0
    let n2 := presheafGcttCwF.natSucc n1
    let n3 := presheafGcttCwF.natSucc n2
    presheafGcttCwF.app2 presheafNatAdd n1 n2 = n3 ∧
      presheafGcttCwF.app2 presheafNatAdd n0 n0 ≠ presheafGcttCwF.app2 presheafNatAdd n1 n0 := by
  let Γ0 : PshCtx.{0, 0, 1} CubeOmega := emptyCtx.{0, 0, 1} CubeOmega
  let m0 : PshTm Γ0 (elFib (natCode.{0} Γ0)) := natZeroLev.{0} Γ0
  let m1 : PshTm Γ0 (elFib (natCode.{0} Γ0)) := natSuccLev.{0} m0
  let m2 : PshTm Γ0 (elFib (natCode.{0} Γ0)) := natSuccLev.{0} m1
  let m3 : PshTm Γ0 (elFib (natCode.{0} Γ0)) := natSuccLev.{0} m2
  have hsub_add : presheafGcttCwF.subArr2 (presheafGcttCwF.idSub presheafGcttCwF.emptyCtx)
      presheafNatAdd = presheafNatAdd :=
    eq_of_heq ((presheafGcttCwF.subArr2_heq (presheafGcttCwF.idSub presheafGcttCwF.emptyCtx)
      presheafNatAdd).trans (presheafGcttCwF.subTm_id presheafNatAdd))
  have hev : ∀ (a b : PshTm Γ0 (elFib (natCode.{0} Γ0))) (e : Γ0.Elements),
      natDecodeVal (((presheafGcttCwF.app2 (Γ := Γ0) presheafNatAdd a b) :
        PshTm Γ0 (elFib (natCode.{0} Γ0))).eval e) =
        natDecodeVal (b.eval e) + natDecodeVal (a.eval e) := fun a b e ↦ by
    have h := presheafNatAdd_eval (Γ := Γ0) (𝟙 Γ0) a b e
    have hcast_id : ∀ (t : PshTm Γ0 (elFib (natCode.{0} Γ0))),
        natDecodeVal (((presheafGcttCwF.castTy (ℓ := false)
          (presheafGcttCwF.subTy_nat (Δ := Γ0) (𝟙 Γ0)) t) :
          PshTm Γ0 (elFib (natCode.{0} Γ0))).eval e) = natDecodeVal (t.eval e) := fun t ↦
      natDecodeVal_of_heq (psh_heq_eval_f (pshSubTy_nat (ℓ := false) (𝟙 Γ0)).symm
        (pshBaseCwF.castTy_heq (ℓ := false) (pshSubTy_nat (ℓ := false) (𝟙 Γ0)) t) e)
    let a' : presheafGcttCwF.Tm presheafGcttCwF.emptyCtx
        (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx) := a
    let b' : presheafGcttCwF.Tm presheafGcttCwF.emptyCtx
        (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx) := b
    have happ_eq : (presheafGcttCwF.app2 (Γ := Γ0)
          (presheafGcttCwF.subArr2 (Δ := Γ0) (𝟙 Γ0) presheafNatAdd) a b :
        PshTm Γ0 (elFib (natCode.{0} Γ0))) =
        presheafGcttCwF.app2 (Γ := Γ0) presheafNatAdd a b :=
      congrArg (fun g ↦ presheafGcttCwF.app2 g a' b') hsub_add
    have hlhs : natDecodeVal (((presheafGcttCwF.app2 (Γ := Γ0) presheafNatAdd a b) :
          PshTm Γ0 (elFib (natCode.{0} Γ0))).eval e) =
        natDecodeVal (((presheafGcttCwF.castTy (ℓ := false)
          (presheafGcttCwF.subTy_nat (Δ := Γ0) (𝟙 Γ0))
          (presheafGcttCwF.app2 (Γ := Γ0)
            (presheafGcttCwF.subArr2 (Δ := Γ0) (𝟙 Γ0) presheafNatAdd) a b)) :
          PshTm Γ0 (elFib (natCode.{0} Γ0))).eval e) :=
      (congrArg (fun t : PshTm Γ0 (elFib (natCode.{0} Γ0)) ↦ natDecodeVal (t.eval e))
        happ_eq.symm).trans (hcast_id _).symm
    exact hlhs.trans (h.trans (congrArg₂ (· + ·) (hcast_id b) (hcast_id a)))
  have hdec0 : ∀ e : Γ0.Elements, natDecodeVal (m0.eval e) = 0 := fun e ↦ by
    rw [natZeroLev_eval, natDecode_encode]
  have hdecS : ∀ (m : PshTm Γ0 (elFib (natCode.{0} Γ0))) (e : Γ0.Elements),
      natDecodeVal ((natSuccLev.{0} m).eval e) = natDecodeVal (m.eval e) + 1 := fun m e ↦ by
    rw [natSuccLev_eval, natDecode_encode]
  change (presheafGcttCwF.app2 (Γ := Γ0) presheafNatAdd m1 m2 :
      PshTm Γ0 (elFib (natCode.{0} Γ0))) = m3 ∧
    (presheafGcttCwF.app2 (Γ := Γ0) presheafNatAdd m0 m0 :
      PshTm Γ0 (elFib (natCode.{0} Γ0))) ≠
    (presheafGcttCwF.app2 (Γ := Γ0) presheafNatAdd m1 m0 :
      PshTm Γ0 (elFib (natCode.{0} Γ0)))
  constructor
  · apply PshTm.ext; funext e
    rw [← natEncode_decode (((presheafGcttCwF.app2 (Γ := Γ0) presheafNatAdd m1 m2) :
        PshTm Γ0 (elFib (natCode.{0} Γ0))).eval e),
      ← natEncode_decode (m3.eval e)]
    congr 1
    rw [hev m1 m2 e]
    dsimp only [m3, m2, m1]
    simp only [hdecS, hdec0]
  · intro heq
    have hdec := congrArg (fun t : PshTm Γ0 (elFib (natCode.{0} Γ0)) ↦
      natDecodeVal (t.eval emptyStage0)) heq
    rw [hev m0 m0 emptyStage0, hev m1 m0 emptyStage0] at hdec
    dsimp only [m1] at hdec
    rw [hdecS, hdec0] at hdec
    exact Nat.zero_ne_one hdec

/-- Concrete instantiation of Proposition `prop:zipwith-preserves-comm` on `presheafNatAdd` in
`presheafGcttCwF`. -/
noncomputable def presheaf_zipWith_natAdd_comm :
    presheafGcttCwF.Tm presheafGcttCwF.emptyCtx
      (presheafGcttCwF.isCommTy (presheafGcttCwF.zipWith presheafNatAdd)) :=
  presheaf_zipWith_preserves_comm presheafNatAdd presheafNatAdd_isComm

/-- Concrete instantiation of Proposition `prop:Y-is-fixed-point-combinator` on a constant
successor step `λ _. 1 : ▷ Nat → Nat` in `presheafGcttCwF`. -/
noncomputable def presheaf_yComb_nat_witness :
    let Γ := presheafGcttCwF.emptyCtx
    let N := presheafGcttCwF.nat (ℓ := false) Γ
    let f : presheafGcttCwF.Tm Γ (presheafGcttCwF.arr (presheafGcttCwF.later0 N) N) :=
      presheafGcttCwF.lam (presheafGcttCwF.castTy (presheafGcttCwF.subTy_nat _).symm
        (presheafGcttCwF.natSucc (presheafGcttCwF.natZero _)))
    presheafGcttCwF.Tm Γ (presheafGcttCwF.path N (presheafGcttCwF.yCombApp N f)
      (presheafGcttCwF.appArr f (presheafGcttCwF.pure (presheafGcttCwF.yCombApp N f)))) :=
  presheaf_yComb_is_fixed_point_combinator
    (presheafGcttCwF.nat (ℓ := false) presheafGcttCwF.emptyCtx)
    (presheafGcttCwF.lam (presheafGcttCwF.castTy (presheafGcttCwF.subTy_nat _).symm
      (presheafGcttCwF.natSucc (presheafGcttCwF.natZero _))))

/-- Concrete fibrant boolean type over `emptyCtx CubeOmega` for univalence witnessing. -/
@[expose]
noncomputable def boolFibTy :
    FibTy.{0, 0, 1, 0} omegaInterval (emptyCtx.{0, 0, 1} CubeOmega) :=
  ⟨constTy (emptyCtx.{0, 0, 1} CubeOmega) (ULift.{0} Bool),
    constCompStruct omegaInterval_connected (emptyCtx.{0, 0, 1} CubeOmega) (ULift.{0} Bool)⟩

/-- The non-identity `Bool.not` automorphism of `boolFibTy.ty`. -/
def boolNotIso : boolFibTy.ty ≅ boolFibTy.ty where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun b ↦ ULift.up (!b.down)
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun b ↦ ULift.up (!b.down)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
    funext fun b ↦ ULift.ext (Bool.not_not b.down)
  inv_hom_id := NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
    funext fun b ↦ ULift.ext (Bool.not_not b.down)

/-- `boolNotIso.hom` is a genuine non-identity cubical equivalence. -/
noncomputable def boolNot_isEquiv : IsEquivMap omegaInterval boolNotIso.hom := by
  have h : boolNotIso.hom ≫ 𝟙 boolFibTy.ty = boolNotIso.hom := Category.comp_id _
  exact h ▸ isEquivMap_comp_iso_left boolNotIso
    (idEquivMap omegaInterval_isDisjunctive boolFibTy.comp)

/-- Univalence path `ua (Bool.not) : Path 𝒰^ω_f Bool Bool` constructed via `uaPath`. -/
noncomputable def boolNot_uaPath :
    PshTm (emptyCtx.{0, 0, 1} CubeOmega)
      (pathTy omegaInterval
        (fibUniverseTy.{0, 0, 0, 1} omegaInterval (emptyCtx.{0, 0, 1} CubeOmega))
        (codeFibTy boolFibTy) (codeFibTy boolFibTy)) :=
  uaPath boolFibTy boolFibTy boolNotIso.hom boolNot_isEquiv

/-- Non-degeneracy witness for `boolNotIso` and `fibUniverse_univalent`: `boolNotIso.hom ≠ 𝟙`,
and `fibUniverse_univalent` extends `boolNotIso.hom` over the top face. -/
theorem boolNot_ua_witness :
    boolNotIso.hom ≠ 𝟙 boolFibTy.ty ∧
      ∃ (E : FibTy.{0, 0, 1, 0} omegaInterval (emptyCtx.{0, 0, 1} CubeOmega))
        (e : E.ty ⟶ boolFibTy.ty), Nonempty (IsEquivMap omegaInterval e) := by
  constructor
  · intro h
    have htrue : (boolNotIso.hom.app emptyStage0 (ULift.up true)).down =
        ((𝟙 boolFibTy.ty : boolFibTy.ty ⟶ boolFibTy.ty).app emptyStage0 (ULift.up true)).down :=
      congrArg (fun f : boolFibTy.ty ⟶ boolFibTy.ty ↦ (f.app emptyStage0 (ULift.up true)).down) h
    exact Bool.false_ne_true htrue
  · let φ := pshF1 (emptyCtx.{0, 0, 1} CubeOmega)
    let p := projCtx.{0, 0, 1, 0} (emptyCtx.{0, 0, 1} CubeOmega) (isTrueTy.{0, 0, 1, 0} φ)
    let T := substFibTy p boolFibTy
    let w : T.ty ⟶ substTy p boolFibTy.ty :=
      { app := fun e ↦ boolNotIso.hom.app (p.mapElements.obj e)
        naturality := fun _ _ _ ↦ rfl }
    let hw_iso : T.ty ≅ substTy p boolFibTy.ty :=
      { hom := w
        inv := w
        hom_inv_id := NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
          funext fun b ↦ ULift.ext (Bool.not_not b.down)
        inv_hom_id := NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
          funext fun b ↦ ULift.ext (Bool.not_not b.down) }
    have hw : IsEquivMap omegaInterval w := by
      have h : hw_iso.hom ≫ 𝟙 (substTy p boolFibTy.ty) = w := Category.comp_id w
      exact h ▸ isEquivMap_comp_iso_left hw_iso
        (idEquivMap omegaInterval_isDisjunctive (substCompStruct p boolFibTy.comp))
    obtain ⟨E, e, he, _, _⟩ := fibUniverse_univalent boolFibTy φ T w hw
    exact ⟨E, e, he⟩

end NonDegenerateWitnesses

end Papers.arxiv_1606_05223
