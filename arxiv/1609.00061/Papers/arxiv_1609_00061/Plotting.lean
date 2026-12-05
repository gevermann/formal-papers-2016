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

public import «Papers».arxiv_1609_00061.Packs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.UniformConvergence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Compact

/-!
# Pixels, Existential Relations, Error Sets, and Accurate Plotting

Formalizes Section 3.2 (`\label{sec:plotting}`) of Spivak, Dobson, Kumari, and Wu
(`arXiv:1609.00061v2`): pixels (`Pack.pixel`, `Pack.pixelCenter`, `Pack.entryOfBBox`),
pixel `l_∞`-radii (`Pack.pixelRadius`, `Pack.IsValidTolerance`), functionally-defined and
existentially-defined relations (`FuncRel`, `ExistRel`), error distance sets (`ExistRel.errorSet`,
`ExistRel.ErrorAbove`, `ExistRel.ErrorAchieves`, `ExistRel.ErrorBounded`), continuous center-plot
error transfer (`FuncRel.pixel_errorAbove_of_center`, `FuncRel.pixel_errorBounded_of_center`,
and continuous strict-tolerance versions `*_continuous`), sample-in-center plots
(`FuncRel.sampleInCenter`), accuracy guarantees (`ExistRel.IsAccuratePlot`), and the
sample-in-center accuracy corollary (`FuncRel.sampleInCenter_isAccuratePlot` and
`FuncRel.sampleInCenter_isAccuratePlot_continuous`).

## Main declarations

- `Papers.arxiv_1609_00061.Pack.step`, `Pack.pixel`, `Pack.pixelCenter`, `Pack.entryOfBBox`:
  pixel widths, half-open subcubes, centers, and the unique-pixel covering partition of `BBox`.
- `Papers.arxiv_1609_00061.Pack.pixelRadius`, `Pack.dist_coord_le_dist`,
  `Pack.pixelRadius_eq_of_unique`, `Pack.pixelRadius_pos`, `Pack.IsValidTolerance`: `l_∞`-radius
  of pixels and valid uniform-continuity tolerances (plus existence on compact closed boxes).
- `Papers.arxiv_1609_00061.FuncRel`, `Papers.arxiv_1609_00061.ExistRel`: functionally-defined
  and existentially-defined relations on a pack.
- `Papers.arxiv_1609_00061.ExistRel.errorSet`, `ErrorAbove`, `ErrorAchieves`, `ErrorBounded`:
  error distance sets and lower/upper/uniform error bounds on subsets `N ⊆ BBox`.
- `Papers.arxiv_1609_00061.FuncRel.pixel_errorAbove_of_center`,
  `FuncRel.pixel_errorBounded_of_center`, `FuncRel.dist_funMap_pixelCenter_le_of_continuous`,
  `FuncRel.pixel_errorAbove_of_center_continuous`,
  `FuncRel.pixel_errorBounded_of_center_continuous`, `FuncRel.sampleInCenter`,
  `ExistRel.IsAccuratePlot`, `FuncRel.sampleInCenter_isAccuratePlot`,
  `FuncRel.sampleInCenter_isAccuratePlot_continuous`: Proposition `prop:contplot`, Definition
  `def:sample_in_center`, Definition `def:accurate_plot`, and Corollary `cor:guarantees`.

## Source correspondence

- `PixelArrays--SpivakDobsonKumariWu.tex` (`arXiv:1609.00061v2`):
  - `\label{eqn:Pixel_def}`, `\label{eqn:continuity}`: `Pack.step`, `Pack.pixel`,
    `Pack.pixelCenter`, `Pack.entryOfBBox`, `Pack.pixelRadius`, `Pack.IsValidTolerance`.
  - `\label{def:functionally_defined}`: `FuncRel`, `ExistRel`, `FuncRel.toExistRel`.
  - `\label{def:plot_error}`: `ExistRel.errorSet`, `ExistRel.ErrorAbove`,
    `ExistRel.ErrorAchieves`, `ExistRel.ErrorBounded`.
  - `\label{prop:contplot}`: `FuncRel.pixel_errorAbove_of_center`,
    `FuncRel.pixel_errorBounded_of_center`, `FuncRel.pixel_errorAbove_of_center_continuous`,
    `FuncRel.pixel_errorBounded_of_center_continuous`.
  - `\label{def:sample_in_center}`: `FuncRel.sampleInCenter`.
  - `\label{def:accurate_plot}`: `ExistRel.IsAccuratePlot`.
  - `\label{cor:guarantees}`: `FuncRel.sampleInCenter_isAccuratePlot`,
    `FuncRel.sampleInCenter_isAccuratePlot_continuous`.

## Formalization notes

See `Papers/arxiv-1609.00061/README.md` (`## Formalization Notes`) for `prop:contplot` /
`cor:guarantees`: at the left boundary of a pixel, `dist x (pixelCenter e h) = pixelRadius`
(for instance `x_p = a_p` when `r_p = 2` or for the port attaining the maximum width), rather than
strict `< pixelRadius`; the exact uniform-continuity condition needed for arbitrary discontinuous
`f` is `IsValidClosedTolerance` (`dist x y ≤ pixelRadius P → dist (f x) (f y) < ε`), while when
`f` is continuous and `ε > 0`, strict `IsValidTolerance` already suffices via interior radial
approximation. Both statements and the discontinuous boundary counterexample are recorded
explicitly.
-/

public section

namespace Papers.arxiv_1609_00061

open scoped Pack

namespace Pack

section Pixels

variable (P : Pack)

/-- Width `δ_p = (b_p - a_p) / r_p` of a pixel in coordinate `p`. -/
@[expose] noncomputable def step (p : P.Port) : ℝ :=
  (P.hi p - P.lo p) / (P.res p : ℝ)

theorem step_nonneg (p : P.Port) : 0 ≤ P.step p :=
  div_nonneg (sub_nonneg.mpr (P.lo_le_hi p)) (Nat.cast_nonneg _)

theorem step_pos (h : P.IsNonemptyBox) (p : P.Port) : 0 < P.step p :=
  div_pos (sub_pos.mpr (h p)) (Nat.cast_pos.mpr (P.res_pos p))

/-- The pixel subcube `Pixel(e) ⊆ BBox(P)` corresponding to grid entry `e ∈ Entr(P)`. -/
@[expose] def pixel (e : P.Entr) : Set P.BBox :=
  {x | ∀ p,
    x.1 p ∈ Set.Ico
      (P.lo p + P.step p * (e p : ℝ))
      (P.lo p + P.step p * ((e p : ℝ) + 1))}

@[simp, grind =]
theorem mem_pixel_iff (e : P.Entr) (x : P.BBox) :
    x ∈ P.pixel e ↔
      ∀ p, P.lo p + P.step p * (e p : ℝ) ≤ x.1 p ∧
        x.1 p < P.lo p + P.step p * ((e p : ℝ) + 1) :=
  Iff.rfl

/-- Center point `c_e ∈ Pixel(e) ⊆ BBox(P)` of pixel `e`. -/
@[expose] noncomputable def pixelCenter (e : P.Entr) (h : P.IsNonemptyBox) : P.BBox :=
  ⟨fun p ↦ P.lo p + P.step p * ((e p : ℝ) + 1 / 2), fun p ↦ by
    have hstep : 0 < P.step p := P.step_pos h p
    have he0 : (0 : ℝ) ≤ (e p : ℝ) := Nat.cast_nonneg _
    have he1 : ((e p : ℝ) + 1) ≤ (P.res p : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (e p).isLt
    have hres_pos : (0 : ℝ) < P.res p := Nat.cast_pos.mpr (P.res_pos p)
    have hmul : P.step p * (P.res p : ℝ) = P.hi p - P.lo p := by
      unfold step
      field_simp [hres_pos.ne']
    constructor
    · linarith [mul_nonneg hstep.le (by linarith : (0 : ℝ) ≤ (e p : ℝ) + 1 / 2)]
    · have h1 : P.step p * ((e p : ℝ) + 1 / 2) < P.step p * (P.res p : ℝ) := by
        refine mul_lt_mul_of_pos_left ?_ hstep
        linarith
      linarith⟩

theorem pixelCenter_mem_pixel (e : P.Entr) (h : P.IsNonemptyBox) :
    P.pixelCenter e h ∈ P.pixel e := by
  intro p
  have hstep : 0 < P.step p := P.step_pos h p
  dsimp [pixelCenter]
  constructor
  · nlinarith
  · nlinarith

/-- Any two distinct entries have disjoint pixels. -/
theorem pixel_disjoint {e₁ e₂ : P.Entr} (hne : e₁ ≠ e₂) :
    Disjoint (P.pixel e₁) (P.pixel e₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext p
  have hstep : 0 ≤ P.step p := P.step_nonneg p
  rcases eq_or_lt_of_le hstep with h0 | hpos
  · have hlt : x.1 p < P.lo p := by
      have := (hx₁ p).2
      rw [← h0, zero_mul, add_zero] at this
      exact this
    exact absurd (hx₁ p).1 (by rw [← h0, zero_mul, add_zero]; exact hlt.not_ge)
  · have h₁ := hx₁ p
    have h₂ := hx₂ p
    by_contra hne_p
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_p) with hlt | hlt
    · have hsucc : ((e₁ p : ℕ) : ℝ) + 1 ≤ (e₂ p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : P.lo p + P.step p * ((e₁ p : ℝ) + 1) ≤ P.lo p + P.step p * (e₂ p : ℝ) := by
        nlinarith
      linarith [h₁.2, h₂.1]
    · have hsucc : ((e₂ p : ℕ) : ℝ) + 1 ≤ (e₁ p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : P.lo p + P.step p * ((e₂ p : ℝ) + 1) ≤ P.lo p + P.step p * (e₁ p : ℝ) := by
        nlinarith
      linarith [h₂.2, h₁.1]

/-- Every point `x ∈ BBox(P)` belongs to a unique pixel `Pixel(e)`. -/
theorem existsUnique_pixel_mem (x : P.BBox) : ∃! e : P.Entr, x ∈ P.pixel e := by
  have hbox : P.IsNonemptyBox := (P.nonempty_bbox_iff).mp ⟨x⟩
  have hcoord : ∀ p : P.Port, ∃ k : Fin (P.res p),
      P.lo p + P.step p * (k : ℝ) ≤ x.1 p ∧ x.1 p < P.lo p + P.step p * ((k : ℝ) + 1) := by
    intro p
    have hstep : 0 < P.step p := P.step_pos hbox p
    have hres_pos : (0 : ℝ) < P.res p := Nat.cast_pos.mpr (P.res_pos p)
    have hx := x.2 p
    have hlo : 0 ≤ (x.1 p - P.lo p) / P.step p :=
      div_nonneg (sub_nonneg.mpr hx.1) hstep.le
    have hhi : (x.1 p - P.lo p) / P.step p < P.res p := by
      rw [div_lt_iff₀ hstep]
      have hmul : P.step p * (P.res p : ℝ) = P.hi p - P.lo p := by
        unfold step
        field_simp [hres_pos.ne']
      linarith [hx.2]
    let kNat : ℕ := Nat.floor ((x.1 p - P.lo p) / P.step p)
    have hkNat_lt : kNat < P.res p := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact lt_of_le_of_lt (Nat.floor_le hlo) hhi
    refine ⟨⟨kNat, hkNat_lt⟩, ?_, ?_⟩
    · have hfl : (kNat : ℝ) ≤ (x.1 p - P.lo p) / P.step p := Nat.floor_le hlo
      rw [le_div_iff₀ hstep] at hfl
      linarith
    · have hfl : (x.1 p - P.lo p) / P.step p < (kNat : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hstep] at hfl
      linarith
  choose e he using hcoord
  refine ⟨e, he, fun e' he' ↦ ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp (P.pixel_disjoint hne)) he' he

/-- Canonical entry map `BBox(P) → Entr(P)` sending `x` to the unique entry whose pixel
contains `x`. -/
@[expose] noncomputable def entryOfBBox (x : P.BBox) : P.Entr :=
  (P.existsUnique_pixel_mem x).choose

theorem mem_pixel_entryOfBBox (x : P.BBox) : x ∈ P.pixel (P.entryOfBBox x) :=
  (P.existsUnique_pixel_mem x).choose_spec.1

theorem entryOfBBox_eq_iff (x : P.BBox) (e : P.Entr) :
    P.entryOfBBox x = e ↔ x ∈ P.pixel e := by
  constructor
  · rintro rfl
    exact P.mem_pixel_entryOfBBox x
  · intro hx
    exact ((P.existsUnique_pixel_mem x).choose_spec.2 e hx).symm

/-- Pixel `l_∞`-radius `δ(P) = sup_{p ∈ P} (δ_p / 2)` (equal to `0` when `P.Port` is empty). -/
@[expose] noncomputable def pixelRadius : ℝ :=
  Finset.univ.fold max 0 (fun p ↦ P.step p / 2)

theorem pixelRadius_nonneg : 0 ≤ P.pixelRadius := by
  classical
  unfold pixelRadius
  induction (Finset.univ : Finset P.Port) using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.fold_insert hp]
    exact le_max_of_le_right ih

theorem half_step_le_pixelRadius (p : P.Port) : P.step p / 2 ≤ P.pixelRadius := by
  classical
  unfold pixelRadius
  let f : P.Port → ℝ := fun q ↦ P.step q / 2
  change f p ≤ (Finset.univ : Finset P.Port).fold max 0 f
  have hfold : ∀ s : Finset P.Port, p ∈ s → f p ≤ s.fold max 0 f := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => cases hs
    | @insert q t hqt ih =>
      rw [Finset.fold_insert hqt]
      rcases Finset.mem_insert.mp hs with rfl | hp
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hp)
  exact hfold Finset.univ (Finset.mem_univ p)

/-- Distance from any point `x ∈ Pixel(e)` to the center `c_e` in the `l_∞`-metric is at most
`P.pixelRadius`. -/
theorem dist_le_pixelRadius_of_mem_pixel {e : P.Entr} (h : P.IsNonemptyBox) {x : P.BBox}
    (hx : x ∈ P.pixel e) : dist x (P.pixelCenter e h) ≤ P.pixelRadius := by
  rw [Subtype.dist_eq, dist_pi_le_iff P.pixelRadius_nonneg]
  intro p
  have hxp := hx p
  have hlo : P.lo p + P.step p * (e p : ℝ) ≤ x.1 p := hxp.1
  have hhi : x.1 p < P.lo p + P.step p * ((e p : ℝ) + 1) := hxp.2
  have hhalf : P.step p / 2 ≤ P.pixelRadius := P.half_step_le_pixelRadius p
  rw [Real.dist_eq, abs_le]
  dsimp [pixelCenter]
  constructor
  · have : -(P.step p / 2) ≤ x.1 p - (P.lo p + P.step p * ((e p : ℝ) + 1 / 2)) := by linarith
    linarith
  · have : x.1 p - (P.lo p + P.step p * ((e p : ℝ) + 1 / 2)) ≤ P.step p / 2 := by linarith
    linarith

/-- Closed-ball uniform continuity tolerance (`d(x, y) ≤ δ(P) → d(f(x), f(y)) < ε`). -/
@[expose] def IsValidClosedTolerance {k : ℕ} (f : P.BBox → (Fin k → ℝ)) (ε : ℝ) : Prop :=
  ∀ x y : P.BBox, dist x y ≤ P.pixelRadius → dist (f x) (f y) < ε

lemma isValidClosedTolerance_def {k : ℕ} (f : P.BBox → (Fin k → ℝ)) (ε : ℝ) :
    P.IsValidClosedTolerance f ε ↔
      ∀ x y : P.BBox, dist x y ≤ P.pixelRadius → dist (f x) (f y) < ε := Iff.rfl

/-- Strict-ball uniform continuity tolerance (`d(x, y) < δ(P) → d(f(x), f(y)) < ε`),
matching `\eqref{eqn:continuity}` literally. -/
@[expose] def IsValidTolerance {k : ℕ} (f : P.BBox → (Fin k → ℝ)) (ε : ℝ) : Prop :=
  ∀ x y : P.BBox, dist x y < P.pixelRadius → dist (f x) (f y) < ε

lemma isValidTolerance_def {k : ℕ} (f : P.BBox → (Fin k → ℝ)) (ε : ℝ) :
    P.IsValidTolerance f ε ↔
      ∀ x y : P.BBox, dist x y < P.pixelRadius → dist (f x) (f y) < ε := Iff.rfl

/-- For any uniformly continuous function `f : P.BBox → Fin k → ℝ` and `ε > 0`, there exists
`δ > 0` such that `P.pixelRadius < δ` guarantees `P.IsValidClosedTolerance f ε`. -/
theorem isValidClosedTolerance_of_pixelRadius_lt {k : ℕ} {f : P.BBox → (Fin k → ℝ)}
    (hf : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, P.pixelRadius < δ → P.IsValidClosedTolerance f ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  refine ⟨δ, hδ, fun hrad x y hxy ↦ hmod (lt_of_le_of_lt hxy hrad)⟩

/-- On a closed bounding box `∏ p, [lo p, hi p]`, any continuous function is uniformly
continuous, hence admits a `(ε, δ)` modulus for any `ε > 0`. -/
theorem uniformContinuousOn_closedBox {k : ℕ} {f : (P.Port → ℝ) → (Fin k → ℝ)}
    (hf : ContinuousOn f {x | ∀ p, x p ∈ Set.Icc (P.lo p) (P.hi p)}) :
    UniformContinuousOn f {x | ∀ p, x p ∈ Set.Icc (P.lo p) (P.hi p)} := by
  have hcomp : IsCompact {x : P.Port → ℝ | ∀ p, x p ∈ Set.Icc (P.lo p) (P.hi p)} := by
    have : {x : P.Port → ℝ | ∀ p, x p ∈ Set.Icc (P.lo p) (P.hi p)} =
        Set.pi Set.univ fun p ↦ Set.Icc (P.lo p) (P.hi p) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [this]
    exact isCompact_univ_pi fun p ↦ isCompact_Icc
  exact hcomp.uniformContinuousOn_of_continuous hf

/-- Coordinatewise distance on `P.BBox` is bounded by the `l_∞`-distance. -/
theorem dist_coord_le_dist (x y : P.BBox) (p : P.Port) :
    dist (x.1 p) (y.1 p) ≤ dist x y := by
  rw [Subtype.dist_eq]
  exact dist_le_pi_dist x.1 y.1 p

/-- When a pack has a unique port, its pixel radius equals half of that port's step. -/
theorem pixelRadius_eq_of_unique [Unique P.Port] :
    P.pixelRadius = P.step default / 2 := by
  unfold pixelRadius
  have huniv : (@Finset.univ P.Port P.instFintypePort) = {default} := by
    ext p
    simp [Unique.eq_default p]
  rw [huniv, Finset.fold_singleton]
  exact max_eq_left (div_nonneg (P.step_nonneg default) (by norm_num : (0 : ℝ) ≤ 2))

/-- When a pack has a nonempty bounding box and at least one port, its pixel radius is positive. -/
theorem pixelRadius_pos (h : P.IsNonemptyBox) [Nonempty P.Port] : 0 < P.pixelRadius := by
  obtain ⟨p⟩ := ‹Nonempty P.Port›
  exact lt_of_lt_of_le (div_pos (P.step_pos h p) (by norm_num)) (P.half_step_le_pixelRadius p)

end Pixels

end Pack

/-- A *functionally-defined relation* `R_{f, S} = {x ∈ BBox(P) | f(x) ∈ S}` on a pack `P`. -/
structure FuncRel (P : Pack) where
  /-- Codomain dimension `k`. -/
  codDim : ℕ
  /-- Defining function `f : BBox(P) → ℝ^k`. -/
  funMap : P.BBox → (Fin codDim → ℝ)
  /-- Target subset `S ⊆ ℝ^k`. -/
  target : Set (Fin codDim → ℝ)

/-- An *existentially-defined relation* `R_{E, π, f, S} = {π(x) ∈ BBox(P) | x ∈ E, f(x) ∈ S}`
on a pack `P`, where `E ⊆ ℝ^m`, `π : E → BBox(P)`, and `f : E → ℝ^k` are continuous. -/
structure ExistRel (P : Pack) where
  /-- Existential witness dimension `m`. -/
  witDim : ℕ
  /-- Witness region `E ⊆ ℝ^m`. -/
  region : Set (Fin witDim → ℝ)
  /-- Projection `π : E → BBox(P)`. -/
  proj : region → P.BBox
  /-- Continuity of `π`. -/
  continuous_proj : Continuous proj
  /-- Codomain dimension `k`. -/
  codDim : ℕ
  /-- Defining map `f : E → ℝ^k`. -/
  funMap : region → (Fin codDim → ℝ)
  /-- Continuity of `f`. -/
  continuous_funMap : Continuous funMap
  /-- Target subset `S ⊆ ℝ^k`. -/
  target : Set (Fin codDim → ℝ)

namespace FuncRel

/-- Underlying subset `{x ∈ BBox(P) | f(x) ∈ S}` of a functionally-defined relation. -/
@[expose] def toSet {P : Pack} (R : FuncRel P) : Set P.BBox :=
  {x | R.funMap x ∈ R.target}

@[simp, grind =]
theorem mem_toSet_iff {P : Pack} (R : FuncRel P) (x : P.BBox) :
    x ∈ R.toSet ↔ R.funMap x ∈ R.target := Iff.rfl

/-- View a continuous functionally-defined relation as an existentially-defined relation with
witness region `E = BBox(P)` (embedded into `P.Port → ℝ` via a fixed port enumeration) or directly
using `ExistRel.ofFuncRel`. -/
@[expose] noncomputable def toExistRel {P : Pack} (R : FuncRel P)
    (hf : Continuous R.funMap) : ExistRel P := by
  classical
  let ePort : P.Port ≃ Fin (Fintype.card P.Port) := Fintype.equivFin P.Port
  let E : Set (Fin (Fintype.card P.Port) → ℝ) :=
    {x | (fun p ↦ x (ePort p)) ∈ P.bboxSet}
  let toBBox : E → P.BBox := fun x ↦ ⟨fun p ↦ x.1 (ePort p), x.2⟩
  have hcont : Continuous toBBox := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun p ↦ (continuous_apply (ePort p)).comp continuous_subtype_val
  exact
    { witDim := Fintype.card P.Port
      region := E
      proj := toBBox
      continuous_proj := hcont
      codDim := R.codDim
      funMap := fun x ↦ R.funMap (toBBox x)
      continuous_funMap := hf.comp hcont
      target := R.target }

/-- The `N`-error distance set `D_f(N, S) = {d(f(x), y) | x ∈ N, y ∈ S}` of `FuncRel`. -/
@[expose] def errorSet {P : Pack} (R : FuncRel P) (N : Set P.BBox) : Set ℝ :=
  {r : ℝ | ∃ x ∈ N, ∃ y ∈ R.target, dist (R.funMap x) y = r}

@[simp, grind =]
theorem mem_errorSet_iff {P : Pack} (R : FuncRel P) (N : Set P.BBox) (r : ℝ) :
    r ∈ R.errorSet N ↔ ∃ x ∈ N, ∃ y ∈ R.target, dist (R.funMap x) y = r := Iff.rfl

/-- The `N`-error of `R` is always above `ℓ`: every element of `D_f(N, S)` is strictly greater
than `ℓ`. -/
@[expose] def ErrorAbove {P : Pack} (R : FuncRel P) (N : Set P.BBox) (ℓ : ℝ) : Prop :=
  ∀ r ∈ R.errorSet N, ℓ < r

lemma errorAbove_iff {P : Pack} (R : FuncRel P) (N : Set P.BBox) (ℓ : ℝ) :
    R.ErrorAbove N ℓ ↔ ∀ x ∈ N, ∀ y ∈ R.target, ℓ < dist (R.funMap x) y := by
  constructor
  · intro h x hx y hy
    exact h _ ⟨x, hx, y, hy, rfl⟩
  · rintro h r ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy

/-- The `N`-error of `R` achieves `u`: `D_f(N, S) ∩ [0, u] ≠ ∅`. -/
@[expose] def ErrorAchieves {P : Pack} (R : FuncRel P) (N : Set P.BBox) (u : ℝ) : Prop :=
  ∃ x ∈ N, ∃ y ∈ R.target, dist (R.funMap x) y ≤ u

lemma errorAchieves_iff {P : Pack} (R : FuncRel P) (N : Set P.BBox) (u : ℝ) :
    R.ErrorAchieves N u ↔ (R.errorSet N ∩ Set.Icc 0 u).Nonempty := by
  constructor
  · rintro ⟨x, hx, y, hy, hle⟩
    exact ⟨dist (R.funMap x) y, ⟨x, hx, y, hy, rfl⟩, dist_nonneg, hle⟩
  · rintro ⟨r, ⟨x, hx, y, hy, rfl⟩, _, hle⟩
    exact ⟨x, hx, y, hy, hle⟩

/-- The `N`-error of `R` is bounded by `u`: for every `x ∈ N`, `D_f({x}, S) ∩ [0, u] ≠ ∅`. -/
@[expose] def ErrorBounded {P : Pack} (R : FuncRel P) (N : Set P.BBox) (u : ℝ) : Prop :=
  ∀ x ∈ N, R.ErrorAchieves {x} u

lemma errorBounded_iff {P : Pack} (R : FuncRel P) (N : Set P.BBox) (u : ℝ) :
    R.ErrorBounded N u ↔ ∀ x ∈ N, ∃ y ∈ R.target, dist (R.funMap x) y ≤ u := by
  simp [ErrorBounded, ErrorAchieves]

/-- Proposition `prop:contplot` (part 1): if the `{c_e}`-error of `R` is always above `ℓ` and
`ε` is a closed-ball valid tolerance, then the `Pixel(e)`-error is always above `ℓ - ε`. -/
theorem pixel_errorAbove_of_center {P : Pack} (R : FuncRel P) {ε ℓ : ℝ}
    (hε : P.IsValidClosedTolerance R.funMap ε) (h : P.IsNonemptyBox) (e : P.Entr)
    (hab : R.ErrorAbove {P.pixelCenter e h} ℓ) :
    R.ErrorAbove (P.pixel e) (ℓ - ε) := by
  rw [errorAbove_iff] at hab ⊢
  intro x hx y hy
  have hdist : dist x (P.pixelCenter e h) ≤ P.pixelRadius :=
    P.dist_le_pixelRadius_of_mem_pixel h hx
  have hf : dist (R.funMap x) (R.funMap (P.pixelCenter e h)) < ε :=
    hε x (P.pixelCenter e h) hdist
  have hcenter : ℓ < dist (R.funMap (P.pixelCenter e h)) y :=
    hab (P.pixelCenter e h) rfl y hy
  have htri : dist (R.funMap (P.pixelCenter e h)) y ≤
      dist (R.funMap (P.pixelCenter e h)) (R.funMap x) + dist (R.funMap x) y :=
    dist_triangle _ _ _
  rw [dist_comm (R.funMap (P.pixelCenter e h)) (R.funMap x)] at htri
  linarith

/-- Proposition `prop:contplot` (part 2): if the `{c_e}`-error of `R` achieves `u` and
`ε` is a closed-ball valid tolerance, then the `Pixel(e)`-error is bounded by `u + ε`. -/
theorem pixel_errorBounded_of_center {P : Pack} (R : FuncRel P) {ε u : ℝ}
    (hε : P.IsValidClosedTolerance R.funMap ε) (h : P.IsNonemptyBox) (e : P.Entr)
    (hach : R.ErrorAchieves {P.pixelCenter e h} u) :
    R.ErrorBounded (P.pixel e) (u + ε) := by
  rw [errorBounded_iff]
  rcases hach with ⟨c, hc, y, hy, hcy⟩
  rw [Set.mem_singleton_iff] at hc
  subst hc
  intro x hx
  have hdist : dist x (P.pixelCenter e h) ≤ P.pixelRadius :=
    P.dist_le_pixelRadius_of_mem_pixel h hx
  have hf : dist (R.funMap x) (R.funMap (P.pixelCenter e h)) < ε :=
    hε x (P.pixelCenter e h) hdist
  refine ⟨y, hy, ?_⟩
  have htri : dist (R.funMap x) y ≤
      dist (R.funMap x) (R.funMap (P.pixelCenter e h)) + dist (R.funMap (P.pixelCenter e h)) y :=
    dist_triangle _ _ _
  linarith

/-- The `ε`-tolerance sample-in-center plot (`def:sample_in_center`) of `R`: entry `e` is `1`
iff the `{c_e}`-error achieves `ε`. -/
@[expose] noncomputable def sampleInCenter {P : Pack} (R : FuncRel P) (h : P.IsNonemptyBox)
    (ε : ℝ) : P.BoolArr := by
  classical
  exact fun e ↦ if R.ErrorAchieves {P.pixelCenter e h} ε then 1 else 0

@[simp, grind =]
theorem sampleInCenter_eq_one_iff {P : Pack} (R : FuncRel P) (h : P.IsNonemptyBox) (ε : ℝ)
    (e : P.Entr) :
    R.sampleInCenter h ε e = 1 ↔ R.ErrorAchieves {P.pixelCenter e h} ε := by
  classical
  unfold sampleInCenter
  split_ifs with hach
  · exact ⟨fun _ ↦ hach, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hach' ↦ absurd hach' hach⟩

@[simp, grind =]
theorem sampleInCenter_eq_zero_iff {P : Pack} (R : FuncRel P) (h : P.IsNonemptyBox) (ε : ℝ)
    (e : P.Entr) :
    R.sampleInCenter h ε e = 0 ↔ ¬ R.ErrorAchieves {P.pixelCenter e h} ε := by
  classical
  unfold sampleInCenter
  split_ifs with hach
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hn ↦ absurd hach hn⟩
  · exact ⟨fun _ ↦ hach, fun _ ↦ rfl⟩

/-- `ε`-accurate plot predicate (`def:accurate_plot`) for a functionally-defined relation `R`. -/
@[expose] def IsAccuratePlot {P : Pack} (R : FuncRel P) (ε : ℝ) (A : P.BoolArr) : Prop :=
  ∀ e : P.Entr,
    (R.ErrorAchieves (P.pixel e) 0 → A e = 1) ∧
    (R.ErrorAbove (P.pixel e) ε → A e = 0) ∧
    (A e = 1 → R.ErrorBounded (P.pixel e) (2 * ε))

/-- Corollary `cor:guarantees`: the `ε`-tolerance sample-in-center plot is an `ε`-accurate plot
whenever `ε` is a closed-ball valid tolerance (`IsValidClosedTolerance R.funMap ε`). -/
theorem sampleInCenter_isAccuratePlot {P : Pack} (R : FuncRel P) {ε : ℝ}
    (hε : P.IsValidClosedTolerance R.funMap ε) (h : P.IsNonemptyBox) :
    R.IsAccuratePlot ε (R.sampleInCenter h ε) := by
  intro e
  refine ⟨?_, ?_, ?_⟩
  · intro hach0
    rw [sampleInCenter_eq_one_iff]
    rcases hach0 with ⟨x, hx, y, hy, hxy⟩
    have hdist : dist x (P.pixelCenter e h) ≤ P.pixelRadius :=
      P.dist_le_pixelRadius_of_mem_pixel h hx
    have hf : dist (R.funMap x) (R.funMap (P.pixelCenter e h)) < ε :=
      hε x (P.pixelCenter e h) hdist
    refine ⟨P.pixelCenter e h, rfl, y, hy, ?_⟩
    have htri : dist (R.funMap (P.pixelCenter e h)) y ≤
        dist (R.funMap (P.pixelCenter e h)) (R.funMap x) + dist (R.funMap x) y :=
      dist_triangle _ _ _
    rw [dist_comm (R.funMap (P.pixelCenter e h)) (R.funMap x)] at htri
    linarith
  · intro hab
    rw [sampleInCenter_eq_zero_iff]
    intro hach
    have hbd := R.pixel_errorBounded_of_center hε h e hach
    rcases hbd (P.pixelCenter e h) (P.pixelCenter_mem_pixel e h) with ⟨y, hy, hcy⟩
    have hdist0 : dist (R.funMap (P.pixelCenter e h)) (R.funMap (P.pixelCenter e h)) < ε :=
      hε (P.pixelCenter e h) (P.pixelCenter e h) (by simpa using P.pixelRadius_nonneg)
    rw [dist_self] at hdist0
    rcases hach with ⟨c, hc, y0, hy0, hcy0⟩
    rw [Set.mem_singleton_iff] at hc
    subst hc
    have hab' := (errorAbove_iff R (P.pixel e) ε).mp hab (P.pixelCenter e h)
      (P.pixelCenter_mem_pixel e h) y0 hy0
    linarith
  · intro h1
    rw [sampleInCenter_eq_one_iff] at h1
    have hbd := R.pixel_errorBounded_of_center hε h e h1
    simpa [two_mul] using hbd

/-- For a continuous defining map `R.funMap` and a strict valid tolerance `ε > 0`, every point
`x ∈ Pixel(e)` satisfies `dist (R.funMap x) (R.funMap (pixelCenter e h)) ≤ ε`, proved by taking
convex combinations `(1 - t_n) c_e + t_n x` with `t_n = n / (n + 1)` approaching `x` from inside
the open ball of radius `δ(P)`. -/
theorem dist_funMap_pixelCenter_le_of_continuous {P : Pack} (R : FuncRel P)
    (hf : Continuous R.funMap) {ε : ℝ} (hε0 : 0 < ε) (hε : P.IsValidTolerance R.funMap ε)
    (h : P.IsNonemptyBox) {e : P.Entr} {x : P.BBox} (hx : x ∈ P.pixel e) :
    dist (R.funMap x) (R.funMap (P.pixelCenter e h)) ≤ ε := by
  by_cases hne : Nonempty P.Port
  · let c : P.BBox := P.pixelCenter e h
    let t : ℕ → ℝ := fun n ↦ (n : ℝ) / ((n : ℝ) + 1)
    have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := fun n ↦
      div_nonneg (Nat.cast_nonneg n) (by positivity)
    have ht_lt_one : ∀ n : ℕ, t n < 1 := fun n ↦ by
      rw [div_lt_one (by positivity)]
      linarith
    let w : ℕ → P.BBox := fun n ↦
      ⟨fun p ↦ (1 - t n) * c.1 p + t n * x.1 p, fun p ↦ by
        have hcp := c.2 p
        have hxp := x.2 p
        have h0 : 0 ≤ 1 - t n := sub_nonneg.mpr (ht_lt_one n).le
        constructor
        · have hmin : (1 - t n) * P.lo p + t n * P.lo p ≤ (1 - t n) * c.1 p + t n * x.1 p :=
            add_le_add (mul_le_mul_of_nonneg_left hcp.1 h0)
              (mul_le_mul_of_nonneg_left hxp.1 (ht_nonneg n))
          linarith
        · have hmax :
              (1 - t n) * c.1 p + t n * x.1 p < (1 - t n) * P.hi p + t n * P.hi p := by
            rcases eq_or_lt_of_le (ht_nonneg n) with ht0 | htpos
            · simpa [← ht0] using hcp.2
            · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hcp.2.le h0)
                (mul_lt_mul_of_pos_left hxp.2 htpos)
          linarith⟩
    have hrad_pos : 0 < P.pixelRadius := P.pixelRadius_pos h
    have hw_dist : ∀ n : ℕ, dist (w n) c < P.pixelRadius := fun n ↦ by
      rw [Subtype.dist_eq, dist_pi_lt_iff hrad_pos]
      intro p
      have hcoord : dist (x.1 p) (c.1 p) ≤ P.pixelRadius :=
        le_trans (P.dist_coord_le_dist x c p) (P.dist_le_pixelRadius_of_mem_pixel h hx)
      have hdiff : (w n).1 p - c.1 p = t n * (x.1 p - c.1 p) := by
        dsimp [w]
        ring
      rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (ht_nonneg n)]
      rw [Real.dist_eq] at hcoord
      calc
        t n * |x.1 p - c.1 p| ≤ t n * P.pixelRadius :=
          mul_le_mul_of_nonneg_left hcoord (ht_nonneg n)
        _ < 1 * P.pixelRadius := mul_lt_mul_of_pos_right (ht_lt_one n) hrad_pos
        _ = P.pixelRadius := one_mul _
    have ht_lim : Filter.Tendsto t Filter.atTop (nhds (1 : ℝ)) :=
      tendsto_natCast_div_add_atTop (1 : ℝ)
    have hw_lim : Filter.Tendsto w Filter.atTop (nhds x) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro p
      have hconst : (1 - (1 : ℝ)) * c.1 p + (1 : ℝ) * x.1 p = x.1 p := by ring
      rw [← hconst]
      exact ((tendsto_const_nhds.sub ht_lim).mul tendsto_const_nhds).add
        (ht_lim.mul tendsto_const_nhds)
    have hdist_lim :
        Filter.Tendsto (fun n ↦ dist (R.funMap (w n)) (R.funMap c)) Filter.atTop
          (nhds (dist (R.funMap x) (R.funMap c))) :=
      ((hf.tendsto x).comp hw_lim).dist tendsto_const_nhds
    exact le_of_tendsto' hdist_lim fun n ↦ (hε (w n) c (hw_dist n)).le
  · rw [not_nonempty_iff] at hne
    have hxc : x = P.pixelCenter e h := Subtype.ext (funext fun p ↦ hne.elim p)
    rw [hxc, dist_self]
    exact hε0.le

/-- Continuous strict-tolerance version of `prop:contplot` (part 1): if `R.funMap` is continuous,
`ε > 0` satisfies the literal strict condition `\eqref{eqn:continuity}` (`P.IsValidTolerance`),
and the `{c_e}`-error is always above `ℓ`, then the `Pixel(e)`-error is always above `ℓ - ε`. -/
theorem pixel_errorAbove_of_center_continuous {P : Pack} (R : FuncRel P)
    (hf : Continuous R.funMap) {ε ℓ : ℝ} (hε0 : 0 < ε)
    (hε : P.IsValidTolerance R.funMap ε) (h : P.IsNonemptyBox) (e : P.Entr)
    (hab : R.ErrorAbove {P.pixelCenter e h} ℓ) :
    R.ErrorAbove (P.pixel e) (ℓ - ε) := by
  rw [errorAbove_iff] at hab ⊢
  intro x hx y hy
  have hle : dist (R.funMap x) (R.funMap (P.pixelCenter e h)) ≤ ε :=
    R.dist_funMap_pixelCenter_le_of_continuous hf hε0 hε h hx
  have hcenter : ℓ < dist (R.funMap (P.pixelCenter e h)) y :=
    hab (P.pixelCenter e h) rfl y hy
  have htri : dist (R.funMap (P.pixelCenter e h)) y ≤
      dist (R.funMap (P.pixelCenter e h)) (R.funMap x) + dist (R.funMap x) y :=
    dist_triangle _ _ _
  rw [dist_comm (R.funMap (P.pixelCenter e h)) (R.funMap x)] at htri
  linarith

/-- Continuous strict-tolerance version of `prop:contplot` (part 2): if `R.funMap` is continuous,
`ε > 0` satisfies `P.IsValidTolerance`, and the `{c_e}`-error achieves `u`, then the
`Pixel(e)`-error is bounded by `u + ε`. -/
theorem pixel_errorBounded_of_center_continuous {P : Pack} (R : FuncRel P)
    (hf : Continuous R.funMap) {ε u : ℝ} (hε0 : 0 < ε)
    (hε : P.IsValidTolerance R.funMap ε) (h : P.IsNonemptyBox) (e : P.Entr)
    (hach : R.ErrorAchieves {P.pixelCenter e h} u) :
    R.ErrorBounded (P.pixel e) (u + ε) := by
  rw [errorBounded_iff]
  rcases hach with ⟨c, hc, y, hy, hcy⟩
  rw [Set.mem_singleton_iff] at hc
  subst hc
  intro x hx
  have hle : dist (R.funMap x) (R.funMap (P.pixelCenter e h)) ≤ ε :=
    R.dist_funMap_pixelCenter_le_of_continuous hf hε0 hε h hx
  refine ⟨y, hy, ?_⟩
  have htri : dist (R.funMap x) y ≤
      dist (R.funMap x) (R.funMap (P.pixelCenter e h)) + dist (R.funMap (P.pixelCenter e h)) y :=
    dist_triangle _ _ _
  linarith

/-- Continuous strict-tolerance version of Corollary `cor:guarantees`: when `R.funMap` is
continuous and `ε > 0` satisfies the literal strict condition `\eqref{eqn:continuity}`
(`P.IsValidTolerance`), the `ε`-tolerance sample-in-center plot is `ε`-accurate. -/
theorem sampleInCenter_isAccuratePlot_continuous {P : Pack} (R : FuncRel P)
    (hf : Continuous R.funMap) {ε : ℝ} (hε0 : 0 < ε)
    (hε : P.IsValidTolerance R.funMap ε) (h : P.IsNonemptyBox) :
    R.IsAccuratePlot ε (R.sampleInCenter h ε) := by
  intro e
  refine ⟨?_, ?_, ?_⟩
  · intro hach0
    rw [sampleInCenter_eq_one_iff]
    rcases hach0 with ⟨x, hx, y, hy, hxy⟩
    have hle : dist (R.funMap x) (R.funMap (P.pixelCenter e h)) ≤ ε :=
      R.dist_funMap_pixelCenter_le_of_continuous hf hε0 hε h hx
    refine ⟨P.pixelCenter e h, rfl, y, hy, ?_⟩
    have htri : dist (R.funMap (P.pixelCenter e h)) y ≤
        dist (R.funMap (P.pixelCenter e h)) (R.funMap x) + dist (R.funMap x) y :=
      dist_triangle _ _ _
    rw [dist_comm (R.funMap (P.pixelCenter e h)) (R.funMap x)] at htri
    linarith
  · intro hab
    rw [sampleInCenter_eq_zero_iff]
    rintro ⟨c, hc, y, hy, hcy⟩
    rw [Set.mem_singleton_iff] at hc
    subst hc
    have hab' := (errorAbove_iff R (P.pixel e) ε).mp hab (P.pixelCenter e h)
      (P.pixelCenter_mem_pixel e h) y hy
    linarith
  · intro h1
    rw [sampleInCenter_eq_one_iff] at h1
    have hbd := R.pixel_errorBounded_of_center_continuous hf hε0 hε h e h1
    simpa [two_mul] using hbd

end FuncRel

namespace ExistRel

/-- Underlying subset `{π(x) ∈ BBox(P) | x ∈ E, f(x) ∈ S}` of an existentially-defined relation. -/
@[expose] def toSet {P : Pack} (R : ExistRel P) : Set P.BBox :=
  {b | ∃ x : R.region, R.proj x = b ∧ R.funMap x ∈ R.target}

@[simp, grind =]
theorem mem_toSet_iff {P : Pack} (R : ExistRel P) (b : P.BBox) :
    b ∈ R.toSet ↔ ∃ x : R.region, R.proj x = b ∧ R.funMap x ∈ R.target := Iff.rfl

/-- The `N`-error distance set `D_f(N, S) = {d(f(x), y) | x ∈ E, π(x) ∈ N, y ∈ S}` of
`ExistRel` (`def:plot_error`). -/
@[expose] def errorSet {P : Pack} (R : ExistRel P) (N : Set P.BBox) : Set ℝ :=
  {r : ℝ | ∃ x : R.region, R.proj x ∈ N ∧ ∃ y ∈ R.target, dist (R.funMap x) y = r}

@[simp, grind =]
theorem mem_errorSet_iff {P : Pack} (R : ExistRel P) (N : Set P.BBox) (r : ℝ) :
    r ∈ R.errorSet N ↔ ∃ x : R.region, R.proj x ∈ N ∧ ∃ y ∈ R.target, dist (R.funMap x) y = r :=
  Iff.rfl

/-- The `N`-error of `R` is always above `ℓ`: `D_f(N, S) ⊆ (ℓ, ∞)`. -/
@[expose] def ErrorAbove {P : Pack} (R : ExistRel P) (N : Set P.BBox) (ℓ : ℝ) : Prop :=
  ∀ r ∈ R.errorSet N, ℓ < r

theorem errorAbove_iff {P : Pack} (R : ExistRel P) (N : Set P.BBox) (ℓ : ℝ) :
    R.ErrorAbove N ℓ ↔ ∀ x : R.region, R.proj x ∈ N → ∀ y ∈ R.target, ℓ < dist (R.funMap x) y := by
  constructor
  · intro h x hx y hy
    exact h _ ⟨x, hx, y, hy, rfl⟩
  · rintro h r ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy

/-- The `N`-error of `R` achieves `u`: `D_f(N, S) ∩ [0, u] ≠ ∅`. -/
@[expose] def ErrorAchieves {P : Pack} (R : ExistRel P) (N : Set P.BBox) (u : ℝ) : Prop :=
  ∃ x : R.region, R.proj x ∈ N ∧ ∃ y ∈ R.target, dist (R.funMap x) y ≤ u

theorem errorAchieves_iff {P : Pack} (R : ExistRel P) (N : Set P.BBox) (u : ℝ) :
    R.ErrorAchieves N u ↔ (R.errorSet N ∩ Set.Icc 0 u).Nonempty := by
  constructor
  · rintro ⟨x, hx, y, hy, hle⟩
    exact ⟨dist (R.funMap x) y, ⟨x, hx, y, hy, rfl⟩, dist_nonneg, hle⟩
  · rintro ⟨r, ⟨x, hx, y, hy, rfl⟩, _, hle⟩
    exact ⟨x, hx, y, hy, hle⟩

/-- The `N`-error of `R` is bounded by `u`: for every `b ∈ N`, `D_f({b}, S) ∩ [0, u] ≠ ∅`. -/
@[expose] def ErrorBounded {P : Pack} (R : ExistRel P) (N : Set P.BBox) (u : ℝ) : Prop :=
  ∀ b ∈ N, R.ErrorAchieves {b} u

theorem errorBounded_iff {P : Pack} (R : ExistRel P) (N : Set P.BBox) (u : ℝ) :
    R.ErrorBounded N u ↔
      ∀ b ∈ N, ∃ x : R.region, R.proj x = b ∧ ∃ y ∈ R.target, dist (R.funMap x) y ≤ u := by
  simp [ErrorBounded, ErrorAchieves]

/-- `ε`-accurate plot predicate (`def:accurate_plot`) for an existentially-defined relation. -/
@[expose] def IsAccuratePlot {P : Pack} (R : ExistRel P) (ε : ℝ) (A : P.BoolArr) : Prop :=
  ∀ e : P.Entr,
    (R.ErrorAchieves (P.pixel e) 0 → A e = 1) ∧
    (R.ErrorAbove (P.pixel e) ε → A e = 0) ∧
    (A e = 1 → R.ErrorBounded (P.pixel e) (2 * ε))

/-- Compatibility of `FuncRel.errorSet`, `ErrorAbove`, `ErrorAchieves`, `ErrorBounded`, and
`IsAccuratePlot` with `FuncRel.toExistRel`. -/
theorem funcRel_toExistRel_isAccuratePlot_iff {P : Pack} (R : FuncRel P)
    (hf : Continuous R.funMap) (ε : ℝ) (A : P.BoolArr) :
    (R.toExistRel hf).IsAccuratePlot ε A ↔ R.IsAccuratePlot ε A := by
  classical
  let ePort : P.Port ≃ Fin (Fintype.card P.Port) := Fintype.equivFin P.Port
  have hsurj : Function.Surjective (R.toExistRel hf).proj := by
    intro b
    refine ⟨⟨fun i ↦ b.1 (ePort.symm i), ?_⟩, ?_⟩
    · intro p
      dsimp [FuncRel.toExistRel]
      have hp := b.2 p
      simpa [ePort] using hp
    · apply Subtype.ext
      funext p
      dsimp [FuncRel.toExistRel]
      exact congrArg b.1 (ePort.symm_apply_apply p)
  have hach : ∀ N u, (R.toExistRel hf).ErrorAchieves N u ↔ R.ErrorAchieves N u := by
    intro N u
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      exact ⟨(R.toExistRel hf).proj x, hx, y, hy, hxy⟩
    · rintro ⟨b, hb, y, hy, hxy⟩
      obtain ⟨x, rfl⟩ := hsurj b
      exact ⟨x, hb, y, hy, hxy⟩
  have hab : ∀ N ℓ, (R.toExistRel hf).ErrorAbove N ℓ ↔ R.ErrorAbove N ℓ := by
    intro N ℓ
    rw [ExistRel.errorAbove_iff, FuncRel.errorAbove_iff]
    constructor
    · intro h b hb y hy
      obtain ⟨x, rfl⟩ := hsurj b
      exact h x hb y hy
    · intro h x hx y hy
      exact h _ hx y hy
  have hbd : ∀ N u, (R.toExistRel hf).ErrorBounded N u ↔ R.ErrorBounded N u := by
    intro N u
    simp only [ExistRel.ErrorBounded, FuncRel.ErrorBounded, hach]
  unfold ExistRel.IsAccuratePlot FuncRel.IsAccuratePlot
  simp only [hach, hab, hbd]

end ExistRel

end Papers.arxiv_1609_00061
