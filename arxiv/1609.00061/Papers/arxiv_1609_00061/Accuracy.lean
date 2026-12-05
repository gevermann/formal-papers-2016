/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, Magdalen R. C. Dobson,
   Sapna Kumari, Lawrence Wu, "Pixel Arrays: A fast and elementary method for solving nonlinear
   systems", arXiv:1609.00061v2, https://arxiv.org/abs/1609.00061. Original paper copyright (c)
   2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_1609_00061.ArrayMul
public import «Papers».arxiv_1609_00061.Plotting
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sum

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Constructions

/-!
# Composition of Existential Relations and Accuracy of Pixel Array Multiplication

Formalizes Section 3.4 of Spivak, Dobson, Kumari, and Wu (`arXiv:1609.00061v2`): the
relation-algebra action `\Rel(\Phi)` on existentially-defined relations (`WiringDiagram.relMul`)
and the accuracy preservation theorem (`\label{thm:extended}`), together with the end-to-end
sample-in-center accuracy corollary.

## Main declarations

- `Papers.arxiv_1609_00061.WiringDiagram.relMul`: the composed existentially-defined relation
  `R' = \Rel(\Phi)(R_1, \ldots, R_n)` over the pullback witness region
  `E' = {x ∈ ∏ i, E_i | (π_1(x_1), \ldots, π_n(x_n)) ∈ BBox(Λ)}`.
- `Papers.arxiv_1609_00061.WiringDiagram.relMul_errorAchieves_zero`: Condition 1 of
  `\label{thm:extended}` (`ErrorAchieves 0 → A'(e') = 1`), proved unconditionally without extra
  hypotheses.
- `Papers.arxiv_1609_00061.WiringDiagram.relMul_errorAbove_two_mul`: sharp repair of Condition 2
  of `\label{thm:extended}` (`ErrorAbove (2 * ε) → A'(e') = 0`, using `0 ≤ ε` and inner box
  nonemptiness).
- `Papers.arxiv_1609_00061.WiringDiagram.relMul_errorBounded`: Condition 3 of
  `\label{thm:extended}` (`A'(e') = 1 → ErrorBounded (2 * ε)`), holding whenever `Φ.mapOuter` is
  injective and every inner pack has a nonempty bounding box.
- `Papers.arxiv_1609_00061.WiringDiagram.relMul_isAccuratePlot`,
  `Papers.arxiv_1609_00061.WiringDiagram.sampleInCenter_boolArrayMul_isAccuratePlot`: full
  repaired accuracy theorem (`\label{thm:extended}`) and end-to-end sample-in-center accuracy
  guarantee.

## Source correspondence

- `PixelArrays--SpivakDobsonKumariWu.tex` (`arXiv:1609.00061v2`):
  - Section 3.4, definition of `\Rel(\Phi)`: `WiringDiagram.relMul`,
    `WiringDiagram.mem_relMul_toSet_iff`.
  - `\label{thm:extended}`: `WiringDiagram.relMul_errorAchieves_zero`,
    `WiringDiagram.relMul_errorAbove_two_mul`, `WiringDiagram.relMul_errorBounded`,
    `WiringDiagram.relMul_isAccuratePlot`,
    `WiringDiagram.sampleInCenter_boolArrayMul_isAccuratePlot`.

## Formalization notes

See `Papers/arxiv-1609.00061/README.md` (`## Formalization Notes`) and
`Papers/arxiv-1609.00061/Counterexamples.lean` for sharpness counterexamples showing why Condition 2
requires `2 * ε` and Condition 3 requires `Function.Injective Φ.mapOuter` and
`(inner i).IsNonemptyBox`.
-/

public section

namespace Papers.arxiv_1609_00061

open scoped Pack WiringDiagram

namespace WiringDiagram

section Helpers

/-- Canonical equivalence `(Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i)` for any finite `ι`. -/
@[expose] noncomputable def sigmaFinEquiv {ι : Type} [Fintype ι] (d : ι → ℕ) :
    (Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i) := by
  let e := Fintype.equivFin ι
  let hsum : (∑ j : Fin (Fintype.card ι), d (e.symm j)) = ∑ i : ι, d i :=
    Fintype.sum_equiv e.symm _ d (fun _ ↦ rfl)
  exact ((Equiv.sigmaCongrLeft' e).trans finSigmaFinEquiv).trans (Fin.castOrderIso hsum).toEquiv

/-- Extract the `i`-th coordinate projection from a flattened vector `Fin (∑ i, d i) → ℝ`. -/
@[expose] noncomputable def splitCoords {ι : Type} [Fintype ι] (d : ι → ℕ)
    (x : Fin (∑ i : ι, d i) → ℝ) (i : ι) : Fin (d i) → ℝ :=
  fun k ↦ x (sigmaFinEquiv d ⟨i, k⟩)

theorem continuous_splitCoords {ι : Type} [Fintype ι] (d : ι → ℕ) (i : ι) :
    Continuous (splitCoords d · i) :=
  continuous_pi fun k ↦ continuous_apply (sigmaFinEquiv d ⟨i, k⟩)

private theorem apply_sigmaFinEquiv {ι : Type} [Fintype ι] (d : ι → ℕ)
    (f : ∀ i : ι, Fin (d i) → ℝ) (i : ι) (k : Fin (d i)) :
    (let p := (sigmaFinEquiv d).symm (sigmaFinEquiv d ⟨i, k⟩); f p.1 p.2) = f i k := by
  have hp : (sigmaFinEquiv d).symm (sigmaFinEquiv d ⟨i, k⟩) = ⟨i, k⟩ :=
    Equiv.symm_apply_apply _ _
  revert hp
  generalize (sigmaFinEquiv d).symm (sigmaFinEquiv d ⟨i, k⟩) = p
  rintro rfl
  rfl

@[simp]
theorem splitCoords_sigmaFinEquiv {ι : Type} [Fintype ι] (d : ι → ℕ)
    (f : ∀ i : ι, Fin (d i) → ℝ) (i : ι) :
    splitCoords d (fun c ↦ let p := (sigmaFinEquiv d).symm c; f p.1 p.2) i = f i := by
  funext k
  exact apply_sigmaFinEquiv d f i k

end Helpers

section RelComposition

/-- Canonical lift `witReg → Φ.linkPack.BBox` assembling the projected inner coordinates along
`Φ.surj_inner`. -/
@[expose] noncomputable def liftLinkBBox {ι : Type} [Fintype ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (x : {x : Fin (∑ i : ι, (R i).witDim) → ℝ //
      (∀ i : ι, splitCoords (fun i ↦ (R i).witDim) x i ∈ (R i).region) ∧
      ∃ w : Φ.linkPack.BBox, ∀ i : ι,
        ∀ h : splitCoords (fun i ↦ (R i).witDim) x i ∈ (R i).region,
        Φ.bboxInner i w = (R i).proj ⟨splitCoords (fun i ↦ (R i).witDim) x i, h⟩}) :
    Φ.linkPack.BBox :=
  ⟨fun ℓ ↦
    let q := Classical.choose (Φ.surj_inner ℓ)
    have hq : splitCoords (fun i ↦ (R i).witDim) x.1 q.1 ∈ (R q.1).region := x.2.1 q.1
    ((R q.1).proj ⟨splitCoords (fun i ↦ (R i).witDim) x.1 q.1, hq⟩).1 q.2,
  fun ℓ ↦ by
    let q := Classical.choose (Φ.surj_inner ℓ)
    have hq_spec : Φ.mapInner q.1 q.2 = ℓ := Classical.choose_spec (Φ.surj_inner ℓ)
    have hreg : splitCoords (fun i ↦ (R i).witDim) x.1 q.1 ∈ (R q.1).region := x.2.1 q.1
    have hmem := ((R q.1).proj ⟨splitCoords (fun i ↦ (R i).witDim) x.1 q.1, hreg⟩).2 q.2
    change ((R q.1).proj ⟨splitCoords (fun i ↦ (R i).witDim) x.1 q.1, hreg⟩).1 q.2 ∈
      Set.Ico (Φ.linkLo ℓ) (Φ.linkHi ℓ)
    rwa [← hq_spec, Φ.linkLo_inner, Φ.linkHi_inner]⟩

theorem continuous_liftLinkBBox {ι : Type} [Fintype ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i)) :
    Continuous (Φ.liftLinkBBox R) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun ℓ ↦ ?_
  let q := Classical.choose (Φ.surj_inner ℓ)
  refine (continuous_apply q.2).comp (continuous_subtype_val.comp ((R q.1).continuous_proj.comp ?_))
  exact Continuous.subtype_mk
    ((continuous_splitCoords (fun i ↦ (R i).witDim) q.1).comp continuous_subtype_val) _

theorem liftLinkBBox_eq_of_compat {ι : Type} [Fintype ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (x : {x : Fin (∑ i : ι, (R i).witDim) → ℝ //
      (∀ i : ι, splitCoords (fun i ↦ (R i).witDim) x i ∈ (R i).region) ∧
      ∃ w : Φ.linkPack.BBox, ∀ i : ι,
        ∀ h : splitCoords (fun i ↦ (R i).witDim) x i ∈ (R i).region,
        Φ.bboxInner i w = (R i).proj ⟨splitCoords (fun i ↦ (R i).witDim) x i, h⟩})
    (w : Φ.linkPack.BBox)
    (hw : ∀ i : ι, ∀ h : splitCoords (fun i ↦ (R i).witDim) x.1 i ∈ (R i).region,
      Φ.bboxInner i w = (R i).proj ⟨splitCoords (fun i ↦ (R i).witDim) x.1 i, h⟩) :
    Φ.liftLinkBBox R x = w := by
  apply Subtype.ext
  funext ℓ
  let q := Classical.choose (Φ.surj_inner ℓ)
  have hq : Φ.mapInner q.1 q.2 = ℓ := Classical.choose_spec (Φ.surj_inner ℓ)
  have hwi := congrArg (fun b ↦ b.1 q.2) (hw q.1 (x.2.1 q.1))
  change ((R q.1).proj ⟨splitCoords (fun i ↦ (R i).witDim) x.1 q.1, x.2.1 q.1⟩).1 q.2 = w.1 ℓ
  simpa [bboxInner, hq] using hwi.symm

/-- Canonical `Fintype` instance used inside `relMul`. -/
@[expose, instance_reducible]
noncomputable def relFintype (ι : Type) [Finite ι] : Fintype ι :=
  Fintype.ofFinite ι

/-- The `Rel(Φ)` composition of existentially-defined relations `R : ∀ i, ExistRel (inner i)`
along a wiring diagram `Φ : inner ⟶ outer` (Section 3.4). -/
@[expose] noncomputable def relMul {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i)) : ExistRel outer :=
  let _ := relFintype ι
  let dw : ι → ℕ := fun i ↦ (R i).witDim
  let dc : ι → ℕ := fun i ↦ (R i).codDim
  let witReg : Set (Fin (∑ i : ι, dw i) → ℝ) :=
    {x | (∀ i : ι, splitCoords dw x i ∈ (R i).region) ∧
      ∃ w : Φ.linkPack.BBox, ∀ i : ι, ∀ h : splitCoords dw x i ∈ (R i).region,
        Φ.bboxInner i w = (R i).proj ⟨splitCoords dw x i, h⟩}
  let projMap : witReg → outer.BBox := fun x ↦ Φ.bboxOuter (Φ.liftLinkBBox R x)
  let funMapFn : witReg → (Fin (∑ i : ι, dc i) → ℝ) := fun x c ↦
    let p := (sigmaFinEquiv dc).symm c
    (R p.1).funMap ⟨splitCoords dw x.1 p.1, x.2.1 p.1⟩ p.2
  have hfun_cont : Continuous funMapFn := by
    refine continuous_pi fun c ↦ ?_
    let p := (sigmaFinEquiv dc).symm c
    refine (continuous_apply p.2).comp ((R p.1).continuous_funMap.comp ?_)
    exact Continuous.subtype_mk
      ((continuous_splitCoords dw p.1).comp continuous_subtype_val) _
  { witDim := ∑ i : ι, dw i
    region := witReg
    proj := projMap
    continuous_proj := Φ.continuous_bboxOuter.comp (Φ.continuous_liftLinkBBox R)
    codDim := ∑ i : ι, dc i
    funMap := funMapFn
    continuous_funMap := hfun_cont
    target := {y | ∀ i : ι, splitCoords dc y i ∈ (R i).target} }

/-- Coordinate evaluation of `(Φ.relMul R).funMap x` at block `i`. -/
private theorem relMul_funMap_block {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (x : (Φ.relMul R).region) (i : ι) (c : Fin (R i).codDim) :
    let _ := relFintype ι
    (Φ.relMul R).funMap x (sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨i, c⟩) =
      (R i).funMap ⟨splitCoords (fun j ↦ (R j).witDim) x.1 i, x.2.1 i⟩ c := by
  let _ := relFintype ι
  let dc : ι → ℕ := fun j ↦ (R j).codDim
  let dw : ι → ℕ := fun j ↦ (R j).witDim
  have hp : (sigmaFinEquiv dc).symm (sigmaFinEquiv dc ⟨i, c⟩) = ⟨i, c⟩ :=
    Equiv.symm_apply_apply _ _
  change (let p := (sigmaFinEquiv dc).symm (sigmaFinEquiv dc ⟨i, c⟩)
    (R p.1).funMap ⟨splitCoords dw x.1 p.1, x.2.1 p.1⟩ p.2) =
    (R i).funMap ⟨splitCoords dw x.1 i, x.2.1 i⟩ c
  revert hp
  generalize (sigmaFinEquiv dc).symm (sigmaFinEquiv dc ⟨i, c⟩) = p
  rintro rfl
  rfl

/-- Assemble a family of inner witnesses `xi : ∀ i, (R i).region` compatible with `w` into a
witness in `(Φ.relMul R).region`. -/
private noncomputable def mkRelMulRegion {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (xi : ∀ i : ι, (R i).region) (w : Φ.linkPack.BBox)
    (hw : ∀ i : ι, Φ.bboxInner i w = (R i).proj (xi i)) : (Φ.relMul R).region :=
  let _ := relFintype ι
  let dw : ι → ℕ := fun i ↦ (R i).witDim
  let xFlat : Fin (∑ i : ι, dw i) → ℝ := fun k ↦
    let p := (sigmaFinEquiv dw).symm k
    (xi p.1).1 p.2
  have hsplit : ∀ i : ι, splitCoords dw xFlat i = (xi i).1 :=
    fun i ↦ splitCoords_sigmaFinEquiv dw (fun j ↦ (xi j).1) i
  have hx_reg : ∀ i : ι, splitCoords dw xFlat i ∈ (R i).region := fun i ↦ by
    rw [hsplit i]
    exact (xi i).2
  have hcompat : ∃ w₀ : Φ.linkPack.BBox,
      ∀ i : ι, ∀ h : splitCoords dw xFlat i ∈ (R i).region,
        Φ.bboxInner i w₀ = (R i).proj ⟨splitCoords dw xFlat i, h⟩ := by
    refine ⟨w, fun i h ↦ ?_⟩
    have hsub : (⟨splitCoords dw xFlat i, h⟩ : (R i).region) = xi i := Subtype.ext (hsplit i)
    rw [hsub, hw i]
  ⟨xFlat, hx_reg, hcompat⟩

private theorem mkRelMulRegion_proj {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (xi : ∀ i : ι, (R i).region) (w : Φ.linkPack.BBox)
    (hw : ∀ i : ι, Φ.bboxInner i w = (R i).proj (xi i)) :
    (Φ.relMul R).proj (Φ.mkRelMulRegion R xi w hw) = Φ.bboxOuter w := by
  let _ := relFintype ι
  let dw : ι → ℕ := fun i ↦ (R i).witDim
  have hsplit : ∀ i : ι,
      splitCoords dw (Φ.mkRelMulRegion R xi w hw).1 i = (xi i).1 :=
    fun i ↦ splitCoords_sigmaFinEquiv dw (fun j ↦ (xi j).1) i
  have hw_eq : ∀ i h,
      Φ.bboxInner i w = (R i).proj ⟨splitCoords dw (Φ.mkRelMulRegion R xi w hw).1 i, h⟩ := by
    intro i h
    have hsub :
        (⟨splitCoords dw (Φ.mkRelMulRegion R xi w hw).1 i, h⟩ : (R i).region) = xi i :=
      Subtype.ext (hsplit i)
    rw [hsub, hw i]
  change Φ.bboxOuter (Φ.liftLinkBBox R (Φ.mkRelMulRegion R xi w hw)) = Φ.bboxOuter w
  rw [Φ.liftLinkBBox_eq_of_compat R (Φ.mkRelMulRegion R xi w hw) w hw_eq]

private theorem mkRelMulRegion_funMap_block {ι : Type} [Finite ι] {inner : ι → Pack}
    {outer : Pack} (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (xi : ∀ i : ι, (R i).region) (w : Φ.linkPack.BBox)
    (hw : ∀ i : ι, Φ.bboxInner i w = (R i).proj (xi i)) (i : ι) :
    let _ := relFintype ι
    (fun t : Fin (R i).codDim ↦
        (Φ.relMul R).funMap (Φ.mkRelMulRegion R xi w hw)
          (sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨i, t⟩)) =
      (R i).funMap (xi i) := by
  let _ := relFintype ι
  let dw : ι → ℕ := fun j ↦ (R j).witDim
  funext t
  have hsplit : splitCoords dw (Φ.mkRelMulRegion R xi w hw).1 i = (xi i).1 :=
    splitCoords_sigmaFinEquiv dw (fun j ↦ (xi j).1) i
  have hsub :
      (⟨splitCoords dw (Φ.mkRelMulRegion R xi w hw).1 i,
          (Φ.mkRelMulRegion R xi w hw).2.1 i⟩ : (R i).region) = xi i :=
    Subtype.ext hsplit
  rw [Φ.relMul_funMap_block R (Φ.mkRelMulRegion R xi w hw) i t]
  exact congrArg (fun z ↦ (R i).funMap z t) hsub

/-- Flatten a family of target vectors `yi : ∀ i, Fin (R i).codDim → ℝ` into `(Φ.relMul R).codDim`.
-/
private noncomputable def flattenCod {ι : Type} [Fintype ι] (dc : ι → ℕ)
    (yi : ∀ i : ι, Fin (dc i) → ℝ) : Fin (∑ i : ι, dc i) → ℝ :=
  fun k ↦
    let p := (sigmaFinEquiv dc).symm k
    yi p.1 p.2

/-- Points in the underlying set of `Φ.relMul R` are precisely outer projections of compatible
witnesses `w ∈ BBox(Λ)` whose inner projections lie in the solution sets `(R i).toSet`. -/
theorem mem_relMul_toSet_iff {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i)) (b' : outer.BBox) :
    b' ∈ (Φ.relMul R).toSet ↔
      ∃ w : Φ.linkPack.BBox, Φ.bboxOuter w = b' ∧ ∀ i : ι, Φ.bboxInner i w ∈ (R i).toSet := by
  classical
  let _ := relFintype ι
  let dw : ι → ℕ := fun i ↦ (R i).witDim
  let dc : ι → ℕ := fun i ↦ (R i).codDim
  constructor
  · rintro ⟨x, hproj, htarget⟩
    rcases x with ⟨xFlat, hx_reg, ⟨w, hw⟩⟩
    refine ⟨w, ?_, fun i ↦ ?_⟩
    · have hlift := Φ.liftLinkBBox_eq_of_compat R ⟨xFlat, hx_reg, ⟨w, hw⟩⟩ w hw
      change Φ.bboxOuter (Φ.liftLinkBBox R ⟨xFlat, hx_reg, ⟨w, hw⟩⟩) = b' at hproj
      rwa [hlift] at hproj
    · refine ⟨⟨splitCoords dw xFlat i, hx_reg i⟩, (hw i (hx_reg i)).symm, ?_⟩
      have hti : splitCoords dc ((Φ.relMul R).funMap ⟨xFlat, hx_reg, ⟨w, hw⟩⟩) i ∈
          (R i).target := htarget i
      have hfun : splitCoords dc ((Φ.relMul R).funMap ⟨xFlat, hx_reg, ⟨w, hw⟩⟩) i =
          (R i).funMap ⟨splitCoords dw xFlat i, hx_reg i⟩ := by
        funext c
        exact Φ.relMul_funMap_block R ⟨xFlat, hx_reg, ⟨w, hw⟩⟩ i c
      rwa [← hfun]
  · rintro ⟨w, rfl, hinner⟩
    choose xi hxi_proj hxi_target using fun i ↦ hinner i
    have hw : ∀ i : ι, Φ.bboxInner i w = (R i).proj (xi i) := fun i ↦ (hxi_proj i).symm
    refine ⟨Φ.mkRelMulRegion R xi w hw, Φ.mkRelMulRegion_proj R xi w hw, fun i ↦ ?_⟩
    have hfun : splitCoords dc ((Φ.relMul R).funMap (Φ.mkRelMulRegion R xi w hw)) i =
        (R i).funMap (xi i) :=
      Φ.mkRelMulRegion_funMap_block R xi w hw i
    change splitCoords dc ((Φ.relMul R).funMap (Φ.mkRelMulRegion R xi w hw)) i ∈ (R i).target
    rw [hfun]
    exact hxi_target i

/-- Every point `w ∈ BBox(Λ)` in `Pixel(e)` satisfies
`Φ.bboxInner i w ∈ Pixel(Φ.entrInner i e)`. -/
private theorem bboxInner_mem_pixel_of_mem_pixel {ι : Type} [Finite ι] {inner : ι → Pack}
    {outer : Pack} (Φ : WiringDiagram inner outer) {w : Φ.linkPack.BBox} {e : Φ.linkPack.Entr}
    (hw : w ∈ Φ.linkPack.pixel e) (i : ι) :
    Φ.bboxInner i w ∈ (inner i).pixel (Φ.entrInner i e) := by
  intro p
  have hℓ := hw (Φ.mapInner i p)
  have hlo : (inner i).lo p = Φ.linkLo (Φ.mapInner i p) := (Φ.linkLo_inner i p).symm
  have hhi : (inner i).hi p = Φ.linkHi (Φ.mapInner i p) := (Φ.linkHi_inner i p).symm
  have hres : (inner i).res p = Φ.linkRes (Φ.mapInner i p) := (Φ.linkRes_inner i p).symm
  have hval : ((Φ.entrInner i e p : Fin ((inner i).res p)) : ℝ) =
      ((e (Φ.mapInner i p) : Fin (Φ.linkRes (Φ.mapInner i p))) : ℝ) := rfl
  have hstep : (inner i).step p = Φ.linkPack.step (Φ.mapInner i p) := by
    unfold Pack.step
    rw [hlo, hhi, hres]
    rfl
  change (inner i).lo p + (inner i).step p * ((Φ.entrInner i e p : ℕ) : ℝ) ≤
      w.1 (Φ.mapInner i p) ∧
    w.1 (Φ.mapInner i p) <
      (inner i).lo p + (inner i).step p * (((Φ.entrInner i e p : ℕ) : ℝ) + 1)
  rw [hlo, hstep, hval]
  exact hℓ

/-- Similarly, `w ∈ Pixel(e)` implies `Φ.bboxOuter w ∈ Pixel(Φ.entrOuter e)`. -/
private theorem bboxOuter_mem_pixel_of_mem_pixel {ι : Type} [Finite ι] {inner : ι → Pack}
    {outer : Pack} (Φ : WiringDiagram inner outer) {w : Φ.linkPack.BBox} {e : Φ.linkPack.Entr}
    (hw : w ∈ Φ.linkPack.pixel e) :
    Φ.bboxOuter w ∈ outer.pixel (Φ.entrOuter e) := by
  intro p
  have hℓ := hw (Φ.mapOuter p)
  have hlo : outer.lo p = Φ.linkLo (Φ.mapOuter p) := (Φ.linkLo_outer p).symm
  have hhi : outer.hi p = Φ.linkHi (Φ.mapOuter p) := (Φ.linkHi_outer p).symm
  have hres : outer.res p = Φ.linkRes (Φ.mapOuter p) := (Φ.linkRes_outer p).symm
  have hval : ((Φ.entrOuter e p : Fin (outer.res p)) : ℝ) =
      ((e (Φ.mapOuter p) : Fin (Φ.linkRes (Φ.mapOuter p))) : ℝ) := rfl
  have hstep : outer.step p = Φ.linkPack.step (Φ.mapOuter p) := by
    unfold Pack.step
    rw [hlo, hhi, hres]
    rfl
  change outer.lo p + outer.step p * ((Φ.entrOuter e p : ℕ) : ℝ) ≤
      w.1 (Φ.mapOuter p) ∧
    w.1 (Φ.mapOuter p) <
      outer.lo p + outer.step p * (((Φ.entrOuter e p : ℕ) : ℝ) + 1)
  rw [hlo, hstep, hval]
  exact hℓ

/-- Conversely, `Φ.bboxOuter w ∈ Pixel(e')` together with `w ∈ Pixel(e)` forces
`Φ.entrOuter e = e'`. -/
private theorem entrOuter_eq_of_bboxOuter_mem_pixel {ι : Type} [Finite ι] {inner : ι → Pack}
    {outer : Pack} (Φ : WiringDiagram inner outer) {w : Φ.linkPack.BBox} {e : Φ.linkPack.Entr}
    {e' : outer.Entr} (hw : w ∈ Φ.linkPack.pixel e) (ho : Φ.bboxOuter w ∈ outer.pixel e') :
    Φ.entrOuter e = e' := by
  have ho' := Φ.bboxOuter_mem_pixel_of_mem_pixel hw
  by_contra hne
  exact (Set.disjoint_left.mp (outer.pixel_disjoint hne)) ho' ho

/-- Witness unpacking: from `x ∈ (Φ.relMul R).region`, recover `w ∈ Φ.linkPack.BBox` satisfying
both `Φ.bboxOuter w = (Φ.relMul R).proj x` and `∀ i, Φ.bboxInner i w = (R i).proj ⟨...⟩`. -/
theorem exists_linkBBox_of_region {ι : Type} [Finite ι] {inner : ι → Pack}
    {outer : Pack} (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (x : (Φ.relMul R).region) :
    ∃ w : Φ.linkPack.BBox, Φ.bboxOuter w = (Φ.relMul R).proj x ∧
      ∀ i : ι, ∃ xi : (R i).region,
        Φ.bboxInner i w = (R i).proj xi ∧
        (∀ c : Fin (R i).codDim,
          let _ := relFintype ι
          (Φ.relMul R).funMap x (sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨i, c⟩) =
            (R i).funMap xi c) := by
  let _ := relFintype ι
  let dw : ι → ℕ := fun i ↦ (R i).witDim
  rcases x with ⟨xFlat, hx_reg, ⟨w, hw⟩⟩
  refine ⟨w, ?_, fun i ↦ ⟨⟨splitCoords dw xFlat i, hx_reg i⟩, ?_, ?_⟩⟩
  · change Φ.bboxOuter w = Φ.bboxOuter (Φ.liftLinkBBox R ⟨xFlat, hx_reg, ⟨w, hw⟩⟩)
    congr 1
    exact (Φ.liftLinkBBox_eq_of_compat R ⟨xFlat, hx_reg, ⟨w, hw⟩⟩ w hw).symm
  · exact hw i (hx_reg i)
  · intro c
    exact Φ.relMul_funMap_block R ⟨xFlat, hx_reg, ⟨w, hw⟩⟩ i c

/-- Condition 1 of `\label{thm:extended}` (holds unconditionally): if every `A i` satisfies
condition 1 (`ErrorAchieves 0 → A i e = 1`), and the `Pixel(e')`-error of `Φ.relMul R` achieves `0`,
then `Φ.boolArrayMul A e' = 1`. -/
theorem relMul_errorAchieves_zero {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer)
    (R : ∀ i : ι, ExistRel (inner i)) (A : ∀ i : ι, (inner i).BoolArr)
    (h1 : ∀ i e, (R i).ErrorAchieves ((inner i).pixel e) 0 → A i e = 1)
    (e' : outer.Entr) (hach : (Φ.relMul R).ErrorAchieves (outer.pixel e') 0) :
    Φ.boolArrayMul A e' = 1 := by
  classical
  let _ := relFintype ι
  let dc : ι → ℕ := fun i ↦ (R i).codDim
  rcases hach with ⟨x, hxp, y, hy, hdy⟩
  have hd0 : (Φ.relMul R).funMap x = y := dist_le_zero.mp hdy
  obtain ⟨w, hwo, hwi⟩ := Φ.exists_linkBBox_of_region R x
  let e : Φ.linkPack.Entr := Φ.linkPack.entryOfBBox w
  have hwe : w ∈ Φ.linkPack.pixel e := Φ.linkPack.mem_pixel_entryOfBBox w
  have he_out : Φ.entrOuter e = e' :=
    Φ.entrOuter_eq_of_bboxOuter_mem_pixel hwe (hwo ▸ hxp)
  rw [Φ.boolArrayMul_eq_one_iff]
  refine ⟨e, he_out, fun i ↦ h1 i (Φ.entrInner i e) ?_⟩
  obtain ⟨xi, hxi_proj, hxi_fun⟩ := hwi i
  refine ⟨xi, ?_, splitCoords dc y i, ?_, ?_⟩
  · rw [← hxi_proj]
    exact Φ.bboxInner_mem_pixel_of_mem_pixel hwe i
  · exact hy i
  · have hfun : (R i).funMap xi = splitCoords dc y i := by
      funext c
      rw [← hxi_fun c, hd0]
      rfl
    rw [hfun, dist_self]

/-- Distance in `Fin k' → ℝ` bounded via coordinate blocks `(Fin (R i).codDim → ℝ)`. -/
private theorem dist_relMul_le {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (x : (Φ.relMul R).region)
    (y : Fin (Φ.relMul R).codDim → ℝ)
    {u : ℝ} (hu : 0 ≤ u)
    (hcoord : ∀ i : ι, dist
      (fun c : Fin (R i).codDim ↦
        let _ := relFintype ι
        (Φ.relMul R).funMap x (sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨i, c⟩))
      (@splitCoords ι (relFintype ι) (fun j ↦ (R j).codDim) y i) ≤ u) :
    dist ((Φ.relMul R).funMap x) y ≤ u := by
  let _ := relFintype ι
  let dc : ι → ℕ := fun j ↦ (R j).codDim
  change dist ((Φ.relMul R).funMap x) (y : Fin (∑ j : ι, dc j) → ℝ) ≤ u
  rw [dist_pi_le_iff hu]
  intro c
  let p := (sigmaFinEquiv dc).symm c
  have hc : sigmaFinEquiv dc p = c := (sigmaFinEquiv dc).apply_symm_apply c
  have hp := (dist_pi_le_iff hu).mp (hcoord p.1) p.2
  rw [← hc]
  exact hp

private theorem splitCoords_flattenCod {ι : Type} [Fintype ι] (dc : ι → ℕ)
    (yi : ∀ i : ι, Fin (dc i) → ℝ) (i : ι) :
    splitCoords dc (flattenCod dc yi) i = yi i :=
  splitCoords_sigmaFinEquiv dc yi i

/-- Joint witness bound: from inner witnesses `xi` matching `w` and targets `yi ∈ (R i).target`
at distance `≤ u`, obtain a joint witness `(x, y)` in `Φ.relMul R` with `proj x = bboxOuter w` and
`dist (funMap x) y ≤ u`. -/
private theorem exists_relMul_witness_dist_le {ι : Type} [Finite ι] {inner : ι → Pack}
    {outer : Pack} (Φ : WiringDiagram inner outer) (R : ∀ i : ι, ExistRel (inner i))
    (w : Φ.linkPack.BBox) {u : ℝ} (hu : 0 ≤ u)
    (hwit : ∀ i : ι, ∃ xi : (R i).region,
      (R i).proj xi = Φ.bboxInner i w ∧
      ∃ yi ∈ (R i).target, dist ((R i).funMap xi) yi ≤ u) :
    ∃ x : (Φ.relMul R).region, (Φ.relMul R).proj x = Φ.bboxOuter w ∧
      ∃ y ∈ (Φ.relMul R).target, dist ((Φ.relMul R).funMap x) y ≤ u := by
  let _ := relFintype ι
  let dc : ι → ℕ := fun i ↦ (R i).codDim
  choose xi hxi_proj yi hyi_mem hyi_dist using hwit
  have hw_compat : ∀ i : ι, Φ.bboxInner i w = (R i).proj (xi i) := fun i ↦ (hxi_proj i).symm
  let x := Φ.mkRelMulRegion R xi w hw_compat
  let yFlat : Fin (∑ i : ι, dc i) → ℝ := flattenCod dc yi
  refine ⟨x, Φ.mkRelMulRegion_proj R xi w hw_compat, yFlat, fun i ↦ ?_, ?_⟩
  · change splitCoords dc (flattenCod dc yi) i ∈ (R i).target
    rw [splitCoords_flattenCod dc yi i]
    exact hyi_mem i
  · refine Φ.dist_relMul_le R x yFlat hu fun i ↦ ?_
    change dist _ (splitCoords dc (flattenCod dc yi) i) ≤ u
    rw [Φ.mkRelMulRegion_funMap_block R xi w hw_compat i, splitCoords_flattenCod dc yi i]
    exact hyi_dist i

/-- Sharp Condition 2 of `\label{thm:extended}` (repaired threshold `2 * ε`): if each `A i`
satisfies Condition 3 (`A i e = 1 → ErrorBounded (2 * ε)`), `0 ≤ ε`, every inner pack has a
nonempty bounding box, and the `Pixel(e')`-error of `Φ.relMul R` is always above `2 * ε`, then
`Φ.boolArrayMul A e' = 0`. -/
theorem relMul_errorAbove_two_mul {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer)
    (R : ∀ i : ι, ExistRel (inner i)) (A : ∀ i : ι, (inner i).BoolArr) {ε : ℝ}
    (hε : 0 ≤ ε) (hbox : ∀ i, (inner i).IsNonemptyBox)
    (h3 : ∀ i e, A i e = 1 → (R i).ErrorBounded ((inner i).pixel e) (2 * ε))
    (e' : outer.Entr) (hab : (Φ.relMul R).ErrorAbove (outer.pixel e') (2 * ε)) :
    Φ.boolArrayMul A e' = 0 := by
  classical
  rw [Φ.boolArrayMul_eq_zero_iff]
  intro e he
  by_contra hnone
  push Not at hnone
  have hall1 : ∀ i : ι, A i (Φ.entrInner i e) = 1 := fun i ↦
    BoolSemifield.ne_zero_iff_eq_one.mp (hnone i)
  have hlink_box : Φ.linkPack.IsNonemptyBox := Φ.linkPack_isNonemptyBox hbox
  let c : Φ.linkPack.BBox := Φ.linkPack.pixelCenter e hlink_box
  have hc_pixel : c ∈ Φ.linkPack.pixel e := Φ.linkPack.pixelCenter_mem_pixel e hlink_box
  have hc_outer : Φ.bboxOuter c ∈ outer.pixel e' :=
    he ▸ Φ.bboxOuter_mem_pixel_of_mem_pixel hc_pixel
  obtain ⟨x, hproj, y, hy, hdist⟩ := Φ.exists_relMul_witness_dist_le R c (by linarith)
    fun i ↦ h3 i (Φ.entrInner i e) (hall1 i) (Φ.bboxInner i c)
      (Φ.bboxInner_mem_pixel_of_mem_pixel hc_pixel i)
  have hgt : 2 * ε < dist ((Φ.relMul R).funMap x) y :=
    (ExistRel.errorAbove_iff _ _ _).mp hab x (hproj ▸ hc_outer) y hy
  linarith

/-- Condition 3 of `\label{thm:extended}`: assuming `0 ≤ ε`, every inner pack is nonempty, and
`Φ.mapOuter` is injective (no repeated outer ports), if `Φ.boolArrayMul A e' = 1` and every `A i`
satisfies Condition 3 (`A i e = 1 → ErrorBounded (2 * ε)`), then the `Pixel(e')`-error of
`Φ.relMul R` is bounded by `2 * ε`. -/
theorem relMul_errorBounded {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer)
    (R : ∀ i : ι, ExistRel (inner i)) (A : ∀ i : ι, (inner i).BoolArr) {ε : ℝ}
    (hε : 0 ≤ ε) (hbox : ∀ i, (inner i).IsNonemptyBox) (hinj : Function.Injective Φ.mapOuter)
    (h3 : ∀ i e, A i e = 1 → (R i).ErrorBounded ((inner i).pixel e) (2 * ε))
    (e' : outer.Entr) (hA : Φ.boolArrayMul A e' = 1) :
    (Φ.relMul R).ErrorBounded (outer.pixel e') (2 * ε) := by
  classical
  rw [Φ.boolArrayMul_eq_one_iff] at hA
  rcases hA with ⟨e, rfl, hall1⟩
  have hlink_box : Φ.linkPack.IsNonemptyBox := Φ.linkPack_isNonemptyBox hbox
  let c : Φ.linkPack.BBox := Φ.linkPack.pixelCenter e hlink_box
  have hc_pixel : c ∈ Φ.linkPack.pixel e := Φ.linkPack.pixelCenter_mem_pixel e hlink_box
  rw [ExistRel.errorBounded_iff]
  intro b' hb'
  let wVal : Φ.Link → ℝ := fun ℓ ↦
    if h : ∃ p : outer.Port, Φ.mapOuter p = ℓ then b'.1 (Classical.choose h) else c.1 ℓ
  let w : Φ.linkPack.BBox :=
    ⟨wVal, fun ℓ ↦ by
      change wVal ℓ ∈ Set.Ico (Φ.linkLo ℓ) (Φ.linkHi ℓ)
      by_cases h : ∃ p : outer.Port, Φ.mapOuter p = ℓ
      · have hwVal : wVal ℓ = b'.1 (Classical.choose h) := by simp [wVal, h]
        rw [hwVal]
        let p := Classical.choose h
        have hp : Φ.mapOuter p = ℓ := Classical.choose_spec h
        have hmem := b'.2 p
        change b'.1 p ∈ Set.Ico (Φ.linkLo ℓ) (Φ.linkHi ℓ)
        rwa [← hp, Φ.linkLo_outer, Φ.linkHi_outer]
      · have hwVal : wVal ℓ = c.1 ℓ := by simp [wVal, h]
        rw [hwVal]
        exact c.2 ℓ⟩
  have hw_pixel : w ∈ Φ.linkPack.pixel e := by
    intro ℓ
    change wVal ℓ ∈ Set.Ico
      (Φ.linkPack.lo ℓ + Φ.linkPack.step ℓ * ((e ℓ : ℕ) : ℝ))
      (Φ.linkPack.lo ℓ + Φ.linkPack.step ℓ * (((e ℓ : ℕ) : ℝ) + 1))
    by_cases h : ∃ p : outer.Port, Φ.mapOuter p = ℓ
    · have hwVal : wVal ℓ = b'.1 (Classical.choose h) := by simp [wVal, h]
      rw [hwVal]
      let p := Classical.choose h
      have hp : Φ.mapOuter p = ℓ := Classical.choose_spec h
      have hbp := hb' p
      have hlo : outer.lo p = Φ.linkLo ℓ := by rw [← hp, Φ.linkLo_outer]
      have hhi : outer.hi p = Φ.linkHi ℓ := by rw [← hp, Φ.linkHi_outer]
      have hres : outer.res p = Φ.linkRes ℓ := by rw [← hp, Φ.linkRes_outer]
      have hval : ((Φ.entrOuter e p : ℕ) : ℝ) = ((e ℓ : ℕ) : ℝ) := by
        have hval0 : (Φ.entrOuter e p : ℕ) = (e (Φ.mapOuter p) : ℕ) := rfl
        rw [hval0, hp]
      have hstep : outer.step p = Φ.linkPack.step ℓ := by
        unfold Pack.step
        rw [hlo, hhi, hres]
        rfl
      change b'.1 p ∈ Set.Ico
        (Φ.linkLo ℓ + Φ.linkPack.step ℓ * ((e ℓ : ℕ) : ℝ))
        (Φ.linkLo ℓ + Φ.linkPack.step ℓ * (((e ℓ : ℕ) : ℝ) + 1))
      rwa [← hlo, ← hstep, ← hval]
    · have hwVal : wVal ℓ = c.1 ℓ := by simp [wVal, h]
      rw [hwVal]
      exact hc_pixel ℓ
  have hw_outer : Φ.bboxOuter w = b' := by
    apply Subtype.ext
    funext p
    have h : ∃ q : outer.Port, Φ.mapOuter q = Φ.mapOuter p := ⟨p, rfl⟩
    have hwVal : wVal (Φ.mapOuter p) = b'.1 (Classical.choose h) := by simp [wVal, h]
    change wVal (Φ.mapOuter p) = b'.1 p
    rw [hwVal, hinj (Classical.choose_spec h)]
  obtain ⟨x, hproj, y, hy, hdist⟩ := Φ.exists_relMul_witness_dist_le R w (by linarith)
    fun i ↦ h3 i (Φ.entrInner i e) (hall1 i) (Φ.bboxInner i w)
      (Φ.bboxInner_mem_pixel_of_mem_pixel hw_pixel i)
  exact ⟨x, hproj.trans hw_outer, y, hy, hdist⟩

/-- Sharp accuracy preservation theorem (`\label{thm:extended}`): if `0 ≤ ε`, `Φ.mapOuter` is
injective, and every `A i` is an `ε`-accurate plot of `R i`, then `Φ.boolArrayMul A` satisfies
Condition 1 (`ErrorAchieves 0 → A'(e') = 1`), Condition 2 with sharp threshold `2 * ε`
(`ErrorAbove (2 * ε) → A'(e') = 0`), and Condition 3 (`A'(e') = 1 → ErrorBounded (2 * ε)`). -/
theorem relMul_isAccuratePlot {ι : Type} [Finite ι] {inner : ι → Pack} {outer : Pack}
    (Φ : WiringDiagram inner outer)
    (R : ∀ i : ι, ExistRel (inner i)) (A : ∀ i : ι, (inner i).BoolArr) {ε : ℝ}
    (hε : 0 ≤ ε) (hinj : Function.Injective Φ.mapOuter)
    (hacc : ∀ i, (R i).IsAccuratePlot ε (A i)) :
    ∀ e' : outer.Entr,
      ((Φ.relMul R).ErrorAchieves (outer.pixel e') 0 → Φ.boolArrayMul A e' = 1) ∧
      ((Φ.relMul R).ErrorAbove (outer.pixel e') (2 * ε) → Φ.boolArrayMul A e' = 0) ∧
      (Φ.boolArrayMul A e' = 1 → (Φ.relMul R).ErrorBounded (outer.pixel e') (2 * ε)) := by
  by_cases hbox : ∀ i, (inner i).IsNonemptyBox
  · intro e'
    refine ⟨?_, ?_, ?_⟩
    · exact Φ.relMul_errorAchieves_zero R A (fun i e ↦ (hacc i e).1) e'
    · exact Φ.relMul_errorAbove_two_mul R A hε hbox (fun i e ↦ (hacc i e).2.2) e'
    · exact Φ.relMul_errorBounded R A hε hbox hinj (fun i e ↦ (hacc i e).2.2) e'
  · push Not at hbox
    rcases hbox with ⟨i₀, hi₀⟩
    have hAi₀ : ∀ e, A i₀ e = 0 := by
      intro e
      refine (hacc i₀ e).2.1 ?_
      rw [ExistRel.errorAbove_iff]
      intro x _
      exfalso
      have hne : ¬ (inner i₀).IsNonemptyBox := hi₀
      rw [← Pack.nonempty_bbox_iff, not_nonempty_iff] at hne
      exact hne.false ((R i₀).proj x)
    have hmul0 : ∀ e', Φ.boolArrayMul A e' = 0 := by
      intro e'
      rw [Φ.boolArrayMul_eq_zero_iff]
      intro e _
      refine ⟨i₀, ?_⟩
      rw [hAi₀ (Φ.entrInner i₀ e)]
    intro e'
    refine ⟨?_, ?_, ?_⟩
    · intro hach
      exfalso
      rcases hach with ⟨x, _, _, _, _⟩
      obtain ⟨w, _, _⟩ := Φ.exists_linkBBox_of_region R x
      have hne : ¬ (inner i₀).IsNonemptyBox := hi₀
      rw [← Pack.nonempty_bbox_iff, not_nonempty_iff] at hne
      exact hne.false (Φ.bboxInner i₀ w)
    · intro _
      exact hmul0 e'
    · intro h1
      exact absurd h1 (by rw [hmul0 e']; decide)

/-- End-to-end pixel array accuracy theorem (combining `cor:guarantees` and `thm:extended`):
sampling continuous functionally-defined relations `(F i)` in pixel centers with valid strict
tolerances `ε > 0` and multiplying along `Φ` produces an `ε`-accurate output plot for
`Φ.relMul`. -/
theorem sampleInCenter_boolArrayMul_isAccuratePlot {ι : Type} [Finite ι] {inner : ι → Pack}
    {outer : Pack} (Φ : WiringDiagram inner outer) (F : ∀ i : ι, FuncRel (inner i))
    (hcont : ∀ i, Continuous (F i).funMap) {ε : ℝ} (hε0 : 0 < ε)
    (htol : ∀ i, (inner i).IsValidTolerance (F i).funMap ε)
    (hbox : ∀ i, (inner i).IsNonemptyBox) (hinj : Function.Injective Φ.mapOuter) :
    let R : ∀ i : ι, ExistRel (inner i) := fun i ↦ (F i).toExistRel (hcont i)
    let A : ∀ i : ι, (inner i).BoolArr := fun i ↦ (F i).sampleInCenter (hbox i) ε
    ∀ e' : outer.Entr,
      ((Φ.relMul R).ErrorAchieves (outer.pixel e') 0 → Φ.boolArrayMul A e' = 1) ∧
      ((Φ.relMul R).ErrorAbove (outer.pixel e') ε → Φ.boolArrayMul A e' = 0) ∧
      (Φ.boolArrayMul A e' = 1 → (Φ.relMul R).ErrorBounded (outer.pixel e') (2 * ε)) := by
  classical
  intro R A e'
  have hacc : ∀ i, (R i).IsAccuratePlot ε (A i) := fun i ↦ by
    rw [ExistRel.funcRel_toExistRel_isAccuratePlot_iff]
    exact (F i).sampleInCenter_isAccuratePlot_continuous (hcont i) hε0 (htol i) (hbox i)
  have hmain := Φ.relMul_isAccuratePlot R A hε0.le hinj hacc e'
  refine ⟨hmain.1, ?_, hmain.2.2⟩
  intro hab
  rw [Φ.boolArrayMul_eq_zero_iff]
  intro e he
  by_contra hnone
  push Not at hnone
  have hall1 : ∀ i : ι, A i (Φ.entrInner i e) = 1 := fun i ↦
    BoolSemifield.ne_zero_iff_eq_one.mp (hnone i)
  have hlink_box : Φ.linkPack.IsNonemptyBox := Φ.linkPack_isNonemptyBox hbox
  let c : Φ.linkPack.BBox := Φ.linkPack.pixelCenter e hlink_box
  have hc_pixel : c ∈ Φ.linkPack.pixel e := Φ.linkPack.pixelCenter_mem_pixel e hlink_box
  have hc_outer : Φ.bboxOuter c ∈ outer.pixel e' :=
    he ▸ Φ.bboxOuter_mem_pixel_of_mem_pixel hc_pixel
  have hcenter : ∀ i : ι, Φ.bboxInner i c = (inner i).pixelCenter (Φ.entrInner i e) (hbox i) := by
    intro i
    apply Subtype.ext
    funext p
    have hlo : Φ.linkLo (Φ.mapInner i p) = (inner i).lo p := Φ.linkLo_inner i p
    have hhi : Φ.linkHi (Φ.mapInner i p) = (inner i).hi p := Φ.linkHi_inner i p
    have hres : Φ.linkRes (Φ.mapInner i p) = (inner i).res p := Φ.linkRes_inner i p
    have hstep : Φ.linkPack.step (Φ.mapInner i p) = (inner i).step p := by
      unfold Pack.step
      rw [Φ.linkPack_lo, Φ.linkPack_hi, Φ.linkPack_res, hlo, hhi, hres]
    change c.1 (Φ.mapInner i p) =
      (inner i).lo p + (inner i).step p * (((Φ.entrInner i e p : ℕ) : ℝ) + 1 / 2)
    have hval : ((e (Φ.mapInner i p) : ℕ) : ℝ) = ((Φ.entrInner i e p : ℕ) : ℝ) := rfl
    change Φ.linkPack.lo (Φ.mapInner i p) +
        Φ.linkPack.step (Φ.mapInner i p) * (((e (Φ.mapInner i p) : ℕ) : ℝ) + 1 / 2) =
      (inner i).lo p + (inner i).step p * (((Φ.entrInner i e p : ℕ) : ℝ) + 1 / 2)
    rw [Φ.linkPack_lo, hlo, hstep, hval]
  have hwit : ∀ i : ι, ∃ xi : (R i).region,
      (R i).proj xi = Φ.bboxInner i c ∧
      ∃ yi ∈ (R i).target, dist ((R i).funMap xi) yi ≤ ε := by
    intro i
    have hach := (FuncRel.sampleInCenter_eq_one_iff (F i) (hbox i) ε (Φ.entrInner i e)).mp
      (hall1 i)
    rcases hach with ⟨b, hb, yi, hyi, hdist⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    let ePort : (inner i).Port ≃ Fin (Fintype.card (inner i).Port) :=
      Fintype.equivFin (inner i).Port
    let xi : (R i).region := ⟨fun k ↦ (Φ.bboxInner i c).1 (ePort.symm k), fun p ↦ by
      dsimp [R, FuncRel.toExistRel]
      have hp := (Φ.bboxInner i c).2 p
      simpa [ePort] using hp⟩
    have hproj : (R i).proj xi = Φ.bboxInner i c := by
      apply Subtype.ext
      funext p
      dsimp [R, FuncRel.toExistRel, xi]
      exact congrArg (Φ.bboxInner i c).1 (ePort.symm_apply_apply p)
    have hfun : (R i).funMap xi = (F i).funMap (Φ.bboxInner i c) := by
      dsimp [R, FuncRel.toExistRel]
      exact congrArg (F i).funMap hproj
    refine ⟨xi, hproj, yi, hyi, ?_⟩
    rw [hfun, hcenter i]
    exact hdist
  obtain ⟨x, hproj, y, hy, hdist⟩ := Φ.exists_relMul_witness_dist_le R c hε0.le hwit
  have hgt : ε < dist ((Φ.relMul R).funMap x) y :=
    (ExistRel.errorAbove_iff _ _ _).mp hab x (hproj ▸ hc_outer) y hy
  linarith

end RelComposition

end WiringDiagram

end Papers.arxiv_1609_00061
