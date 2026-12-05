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

public import «Papers».arxiv_1609_00061.Accuracy
public import «Papers».arxiv_1609_00061.Clustering

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Genuine-Carrier Counterexamples and Source Discrepancy Verification

Constructs concrete counterexamples on canonical `Pack`, `FuncRel`, `ExistRel`, and `WiringDiagram`
carriers verifying the plotting, accuracy, and clustering speedup discrepancies documented in
`Papers/arxiv-1609.00061/README.md` (`## Formalization Notes`; the 7-pack cluster-tree optimality
counterexample is in `Papers/arxiv-1609.00061/SevenPackOptima.lean`):

1. **Boundary strict-tolerance counterexample** (`\label{prop:contplot}` &
   `\label{cor:guarantees}`): on `unitIntervalPack`, a discontinuous step function satisfying
   `IsValidTolerance` at `ε = 1` violates both `prop:contplot` part 1 and
   `IsAccuratePlot 1 (sampleInCenter ... 1)`.
2. **Threshold `ε` vs. `2 * ε` counterexample** (`\label{thm:extended}` Cond. 2): two continuous
   `FuncRel`s on `unitIntervalPack` with `1/4`-accurate plots whose `relMul` error is always above
   `1/4` yet `boolArrayMul` outputs `1`.
3. **Hypothesis-isolation counterexamples** (`\label{thm:extended}` Cond. 3): omitting
   `Function.Injective Φ.mapOuter` or `(inner i).IsNonemptyBox` breaks `ErrorBounded (2 * ε)`.
4. **Strict clustering speedup counterexample** (`\label{prop:speedup}`, L790): `1 < r^Q` does not
   force strict speedup when `r^{L'} = r^{L''} = 2`.

## Source correspondence

- `PixelArrays--SpivakDobsonKumariWu.tex` (`arXiv:1609.00061v2`):
  - `\label{prop:contplot}`, `\label{cor:guarantees}` (L554-565, L595-597):
    `prop_contplot_boundary_counterexample`.
  - `\label{thm:extended}` (L717-733): `thm_extended_cond2_counterexample`,
    `thm_extended_cond3_noninj_outer_counterexample`,
    `thm_extended_cond3_empty_inner_counterexample`.
  - `\label{prop:speedup}` (L790): `speedup_strict_counterexample`.

## Formalization notes

These four counterexamples witness exact discrepancies in `arXiv:1609.00061v2`. See
`Papers/arxiv-1609.00061/README.md` (`## Formalization Notes`) and
`Papers/arxiv-1609.00061/SevenPackOptima.lean`.
-/

public section

namespace Papers.arxiv_1609_00061

open scoped Pack WiringDiagram

section CanonicalPacks

/-- Canonical 1-port unit interval pack `[0, 1)` at resolution `2`. -/
@[expose, reducible] def unitIntervalPack : Pack where
  Port := Fin 1; lo _ := 0; hi _ := 1; lo_le_hi _ := zero_le_one
  res _ := 2; two_le_res _ := le_rfl

/-- Canonical 2-port unit square pack `[0, 1)^2` at resolution `2`. -/
@[expose, reducible] def unitSquarePack : Pack where
  Port := Fin 2; lo _ := 0; hi _ := 1; lo_le_hi _ := zero_le_one
  res _ := 2; two_le_res _ := le_rfl

/-- Degenerate 1-port pack with empty box `[0, 0)` (violating `IsNonemptyBox`). -/
@[expose, reducible] def emptyBoxPack : Pack where
  Port := Fin 1; lo _ := 0; hi _ := 0; lo_le_hi _ := le_rfl
  res _ := 2; two_le_res _ := le_rfl

theorem unitIntervalPack_isNonemptyBox : unitIntervalPack.IsNonemptyBox := fun _ ↦ zero_lt_one
theorem unitSquarePack_isNonemptyBox : unitSquarePack.IsNonemptyBox := fun _ ↦ zero_lt_one

private theorem unitIntervalPack_step : unitIntervalPack.step 0 = 1 / 2 := by
  change (1 - 0 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2; norm_num

private theorem unitIntervalPack_pixelRadius : unitIntervalPack.pixelRadius = 1 / 4 := by
  rw [Pack.pixelRadius_eq_of_unique]; change unitIntervalPack.step 0 / 2 = 1 / 4
  rw [unitIntervalPack_step]; norm_num

private theorem unitInterval_mem_pixel_iff (x : unitIntervalPack.BBox)
    (e : unitIntervalPack.Entr) : x ∈ unitIntervalPack.pixel e ↔
      ((e 0 : ℕ) : ℝ) / 2 ≤ x.1 0 ∧ x.1 0 < (((e 0 : ℕ) : ℝ) + 1) / 2 := by
  refine ⟨fun h ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h 0; change 0 + unitIntervalPack.step 0 * ((e 0 : ℕ) : ℝ) ≤ x.1 0 ∧
      x.1 0 < 0 + unitIntervalPack.step 0 * (((e 0 : ℕ) : ℝ) + 1) at hp
    rw [unitIntervalPack_step] at hp; constructor <;> linarith
  · rw [Subsingleton.elim p 0]
    change _ ∈ Set.Ico (0 + unitIntervalPack.step 0 * ((e 0 : ℕ) : ℝ))
      (0 + unitIntervalPack.step 0 * (((e 0 : ℕ) : ℝ) + 1))
    rw [unitIntervalPack_step]; constructor <;> linarith

end CanonicalPacks

section Erratum1Boundary

/-- Discontinuous step relation on `unitIntervalPack` jumping by `3/4 < 1` at `0` and `1/4`,
refuting `prop:contplot` part 1 and `cor:guarantees` under literal strict `IsValidTolerance`. -/
@[expose, reducible] noncomputable def boundaryStepRel : FuncRel unitIntervalPack where
  codDim := 1
  funMap b _ := by
    classical exact if b.1 0 = 0 then 0 else if b.1 0 < 1 / 4 then 3 / 4 else 3 / 2
  target := {0}

private theorem boundaryStepRel_isValidTolerance :
    unitIntervalPack.IsValidTolerance boundaryStepRel.funMap 1 := by
  classical intro x y hxy; rw [unitIntervalPack_pixelRadius] at hxy
  have hcoord : |x.1 0 - y.1 0| < 1 / 4 := by
    simpa [Real.dist_eq] using lt_of_le_of_lt (unitIntervalPack.dist_coord_le_dist x y 0) hxy
  have hx0 : 0 ≤ x.1 0 := (x.2 0).1; have hy0 : 0 ≤ y.1 0 := (y.2 0).1
  rw [dist_pi_lt_iff (by norm_num)]; intro (c : Fin 1); rw [Subsingleton.elim c 0, Real.dist_eq]
  change |(if x.1 0 = 0 then (0 : ℝ) else if x.1 0 < 1 / 4 then 3 / 4 else 3 / 2) -
      (if y.1 0 = 0 then (0 : ℝ) else if y.1 0 < 1 / 4 then 3 / 4 else 3 / 2)| < 1
  rw [abs_lt] at hcoord ⊢; split_ifs <;> (try (norm_num; done)) <;> linarith

/-- Counterexample to `\label{prop:contplot}` (part 1) and `\label{cor:guarantees}` (`L554-565`,
`L595-597`) under the literal strict tolerance `\eqref{eqn:continuity}` (`IsValidTolerance`)
without continuity of `f` or closed-ball tolerance `IsValidClosedTolerance`. -/
theorem prop_contplot_boundary_counterexample :
    let P := unitIntervalPack; let R := boundaryStepRel
    let hbox := unitIntervalPack_isNonemptyBox; let e : P.Entr := fun _ ↦ 0
    P.IsNonemptyBox ∧ P.IsValidTolerance R.funMap 1 ∧
      R.ErrorAbove {P.pixelCenter e hbox} 1 ∧ ¬ R.ErrorAbove (P.pixel e) (1 - 1) ∧
      ¬ R.IsAccuratePlot 1 (R.sampleInCenter hbox 1) := by
  classical intro P R hbox e
  let x0 : P.BBox := ⟨fun _ ↦ 0, fun _ ↦ by change (0 : ℝ) ∈ Set.Ico 0 1; norm_num⟩
  have hx0_mem : x0 ∈ P.pixel e := (unitInterval_mem_pixel_iff x0 e).mpr (by dsimp [e]; norm_num)
  have hcenter : (P.pixelCenter e hbox).1 0 = 1 / 4 := by
    change (0 : ℝ) + unitIntervalPack.step 0 * (((0 : ℕ) : ℝ) + 1 / 2) = 1 / 4
    rw [unitIntervalPack_step]; norm_num
  have hc_val : R.funMap (P.pixelCenter e hbox) 0 = 3 / 2 := by
    change (if (P.pixelCenter e hbox).1 0 = 0 then (0 : ℝ)
      else if (P.pixelCenter e hbox).1 0 < 1 / 4 then 3 / 4 else 3 / 2) = 3 / 2
    rw [hcenter]; norm_num
  have hx0_val : R.funMap x0 = 0 := by
    funext _; change (if (0 : ℝ) = 0 then (0 : ℝ) else _) = 0; simp
  have hab_center : R.ErrorAbove {P.pixelCenter e hbox} 1 := by
    rw [FuncRel.errorAbove_iff]; intro x hx y hy
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    have hd := dist_le_pi_dist (R.funMap (P.pixelCenter e hbox)) 0 (0 : Fin 1)
    change dist (R.funMap (P.pixelCenter e hbox) 0) (0 : ℝ) ≤
      dist (R.funMap (P.pixelCenter e hbox)) 0 at hd
    rw [hc_val, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)] at hd; linarith
  have hnot_ab : ¬ R.ErrorAbove (P.pixel e) (1 - 1) := by
    rw [FuncRel.errorAbove_iff]; push Not
    refine ⟨x0, hx0_mem, 0, rfl, ?_⟩; rw [hx0_val, dist_self]; norm_num
  have hnot_acc : ¬ R.IsAccuratePlot 1 (R.sampleInCenter hbox 1) := by
    intro hacc
    have h1 := (hacc e).1 ⟨x0, hx0_mem, 0, rfl, by rw [hx0_val, dist_self]⟩
    rw [FuncRel.sampleInCenter_eq_one_iff] at h1
    rcases h1 with ⟨c, hc, y, hy, hle⟩; rw [Set.mem_singleton_iff] at hc hy; subst hc hy
    linarith [(FuncRel.errorAbove_iff _ _ _).mp hab_center (P.pixelCenter e hbox) rfl 0 rfl]
  exact ⟨hbox, boundaryStepRel_isValidTolerance, hab_center, hnot_ab, hnot_acc⟩

end Erratum1Boundary

section Erratum2Threshold

/-- First continuous `FuncRel` on `unitIntervalPack`: `min(3/8, max(0, 8 * (x - 1/8)))`. -/
@[expose, reducible] noncomputable def cond2F0 : FuncRel unitIntervalPack where
  codDim := 1; funMap b _ := min (3 / 8) (max 0 (8 * (b.1 0 - 1 / 8))); target := {0}

/-- Second continuous `FuncRel` on `unitIntervalPack`: `min(3/8, max(0, 8 * (1/4 - x)))`. -/
@[expose, reducible] noncomputable def cond2F1 : FuncRel unitIntervalPack where
  codDim := 1; funMap b _ := min (3 / 8) (max 0 (8 * (1 / 4 - b.1 0))); target := {0}

theorem continuous_cond2F0 : Continuous cond2F0.funMap :=
  continuous_pi fun _ ↦ continuous_const.min (continuous_const.max
    (continuous_const.mul (((continuous_apply (0 : Fin 1)).comp
      continuous_subtype_val).sub continuous_const)))

theorem continuous_cond2F1 : Continuous cond2F1.funMap :=
  continuous_pi fun _ ↦ continuous_const.min (continuous_const.max
    (continuous_const.mul (continuous_const.sub
      ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val))))

/-- Two-pack wiring diagram joining two `unitIntervalPack`s at one link with `Pack.empty`. -/
@[expose, reducible] def cond2CounterDiagram :
    WiringDiagram (fun _ : Fin 2 ↦ unitIntervalPack) Pack.empty where
  Link := Fin 1; mapInner _ _ := 0; mapOuter p := p.elim
  surj_inner _ := ⟨⟨0, 0⟩, Subsingleton.elim _ _⟩
  linkLo _ := 0; linkHi _ := 1; linkRes _ := 2
  linkLo_inner _ _ := rfl; linkLo_outer p := p.elim; linkHi_inner _ _ := rfl
  linkHi_outer p := p.elim; linkRes_inner _ _ := rfl; linkRes_outer p := p.elim

private theorem cond2_bound_le (f : unitIntervalPack.BBox → (Fin 1 → ℝ))
    (h0 : ∀ x, 0 ≤ f x 0) (hle : ∀ x, f x 0 ≤ 3 / 8) (x : unitIntervalPack.BBox) :
    dist (f x) 0 ≤ 2 * (1 / 4) := by
  rw [dist_pi_le_iff (by norm_num)]; intro (c : Fin 1)
  rw [Subsingleton.elim c 0, Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (h0 x)]
  linarith [hle x]

private theorem cond2_A0_accurate :
    cond2F0.IsAccuratePlot (1 / 4) (fun e ↦ if e 0 = 0 then 1 else 0) := by
  intro e
  have hbd := cond2_bound_le cond2F0.funMap (fun x ↦ le_min (by norm_num) (le_max_left _ _))
    (fun x ↦ min_le_left _ _)
  by_cases h0 : e 0 = 0
  · have hA : (if e 0 = 0 then (1 : BoolSemifield) else 0) = 1 := by simp [h0]
    refine ⟨fun _ ↦ hA, fun hab ↦ ?_, fun _ x _ ↦ ⟨x, rfl, 0, rfl, hbd x⟩⟩
    let x0 : unitIntervalPack.BBox :=
      ⟨fun _ ↦ 0, fun _ ↦ by change (0 : ℝ) ∈ Set.Ico 0 1; norm_num⟩
    have hgt := (FuncRel.errorAbove_iff _ _ _).mp hab x0
      ((unitInterval_mem_pixel_iff x0 e).mpr (by rw [h0]; norm_num)) 0 rfl
    have hfx0 : cond2F0.funMap x0 = 0 := by
      funext _; change min (3 / 8 : ℝ) (max 0 (8 * ((0 : ℝ) - 1 / 8))) = 0; norm_num
    rw [hfx0, dist_self] at hgt; linarith
  · have h1 : (e 0).val = 1 := by
      have hlt : (e 0).val < 2 := (e 0).isLt
      have hne : (e 0).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      omega
    have hA : (if e 0 = 0 then (1 : BoolSemifield) else 0) = 0 := by simp [h0]
    refine ⟨fun hach ↦ ?_, fun _ ↦ hA, fun h01 ↦ absurd (hA.symm.trans h01) (by decide)⟩
    rcases hach with ⟨x, hx, y, hy, hle⟩; rw [Set.mem_singleton_iff] at hy; subst hy
    have hxp := (unitInterval_mem_pixel_iff x e).mp hx; rw [h1] at hxp
    have hfx : cond2F0.funMap x 0 = 3 / 8 :=
      min_eq_left (le_max_of_le_right (by linarith [hxp.1]))
    have hd := dist_le_pi_dist (cond2F0.funMap x) 0 (0 : Fin 1)
    rw [hfx, Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)] at hd; linarith

private theorem cond2_A1_accurate : cond2F1.IsAccuratePlot (1 / 4) (fun _ ↦ 1) := by
  intro e
  have hbd := cond2_bound_le cond2F1.funMap (fun x ↦ le_min (by norm_num) (le_max_left _ _))
    (fun x ↦ min_le_left _ _)
  refine ⟨fun _ ↦ rfl, fun hab ↦ ?_, fun _ x _ ↦ ⟨x, rfl, 0, rfl, hbd x⟩⟩
  exfalso; by_cases h0 : e 0 = 0
  · let x1 : unitIntervalPack.BBox :=
      ⟨fun _ ↦ 1 / 4, fun _ ↦ by change (1 / 4 : ℝ) ∈ Set.Ico 0 1; norm_num⟩
    have hgt := (FuncRel.errorAbove_iff _ _ _).mp hab x1
      ((unitInterval_mem_pixel_iff x1 e).mpr (by rw [h0]; norm_num)) 0 rfl
    have hfx1 : cond2F1.funMap x1 = 0 := by
      funext _; change min (3 / 8 : ℝ) (max 0 (8 * (1 / 4 - (1 / 4 : ℝ)))) = 0; norm_num
    rw [hfx1, dist_self] at hgt; linarith
  · have h1 : (e 0).val = 1 := by
      have hlt : (e 0).val < 2 := (e 0).isLt
      have hne : (e 0).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      omega
    let x2 : unitIntervalPack.BBox :=
      ⟨fun _ ↦ 1 / 2, fun _ ↦ by change (1 / 2 : ℝ) ∈ Set.Ico 0 1; norm_num⟩
    have hgt := (FuncRel.errorAbove_iff _ _ _).mp hab x2
      ((unitInterval_mem_pixel_iff x2 e).mpr (by rw [h1]; norm_num)) 0 rfl
    have hfx2 : cond2F1.funMap x2 = 0 := by
      funext _; change min (3 / 8 : ℝ) (max 0 (8 * (1 / 4 - (1 / 2 : ℝ)))) = 0; norm_num
    rw [hfx2, dist_self] at hgt; linarith

/-- Sharpness counterexample to Condition 2 of `\label{thm:extended}` (`L717-733`): even with
continuous `FuncRel.toExistRel`s, nonempty inner boxes, and injective `mapOuter`, two
`1/4`-accurate inner plots produce `(Φ.relMul R).ErrorAbove (outer.pixel e') (1/4)` while
`Φ.boolArrayMul A e' = 1 ≠ 0` (proving `2 * ε` cannot be tightened to `ε`). -/
theorem thm_extended_cond2_counterexample :
    let Φ := cond2CounterDiagram
    let R : ∀ _ : Fin 2, ExistRel unitIntervalPack := fun i ↦ match i with
      | 0 => cond2F0.toExistRel continuous_cond2F0 | 1 => cond2F1.toExistRel continuous_cond2F1
    let A : ∀ _ : Fin 2, unitIntervalPack.BoolArr := fun i ↦ match i with
      | 0 => fun e ↦ if e 0 = 0 then 1 else 0 | 1 => fun _ ↦ 1
    let e' : Pack.empty.Entr := fun p ↦ p.elim
    (∀ _ : Fin 2, unitIntervalPack.IsNonemptyBox) ∧ Function.Injective Φ.mapOuter ∧
      (∀ i, (R i).IsAccuratePlot (1 / 4) (A i)) ∧
      (Φ.relMul R).ErrorAbove (Pack.empty.pixel e') (1 / 4) ∧ Φ.boolArrayMul A e' = 1 := by
  classical intro Φ R A e'
  have hacc : ∀ i, (R i).IsAccuratePlot (1 / 4) (A i) := fun i ↦ by
    fin_cases i
    · exact (ExistRel.funcRel_toExistRel_isAccuratePlot_iff _ continuous_cond2F0 _ _).mpr
        cond2_A0_accurate
    · exact (ExistRel.funcRel_toExistRel_isAccuratePlot_iff _ continuous_cond2F1 _ _).mpr
        cond2_A1_accurate
  have hmul : Φ.boolArrayMul A e' = 1 := by
    rw [WiringDiagram.boolArrayMul_eq_one_iff]
    refine ⟨fun p ↦ ⟨0, Φ.linkPack.res_pos p⟩, funext fun p ↦ p.elim, fun i ↦ ?_⟩
    fin_cases i
    · have he : Φ.entrInner 0 (fun p ↦ ⟨0, Φ.linkPack.res_pos p⟩) (0 : Fin 1) = 0 := Fin.ext rfl
      change (if Φ.entrInner 0 (fun p ↦ ⟨0, Φ.linkPack.res_pos p⟩) 0 = 0 then
        (1 : BoolSemifield) else 0) = 1
      rw [he]; simp
    · rfl
  have hab : (Φ.relMul R).ErrorAbove (Pack.empty.pixel e') (1 / 4) := by
    rw [ExistRel.errorAbove_iff]; intro x _ y hy
    obtain ⟨w, _, hwi⟩ := Φ.exists_linkBBox_of_region R x
    obtain ⟨xi0, hproj0, hfun0⟩ := hwi 0; obtain ⟨xi1, hproj1, hfun1⟩ := hwi 1
    let _ := WiringDiagram.relFintype (Fin 2)
    let c0 : Fin (R 0).codDim := ⟨0, by decide⟩; let c1 : Fin (R 1).codDim := ⟨0, by decide⟩
    have hy0 : y (WiringDiagram.sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨0, c0⟩) = 0 :=
      congrFun (Set.mem_singleton_iff.mp (hy 0)) c0
    have hy1 : y (WiringDiagram.sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨1, c1⟩) = 0 :=
      congrFun (Set.mem_singleton_iff.mp (hy 1)) c1
    have hf0 : (R 0).funMap xi0 c0 = min (3 / 8) (max 0 (8 * (w.1 (0 : Fin 1) - 1 / 8))) := by
      change cond2F0.funMap ((R 0).proj xi0) 0 = _; rw [← hproj0]; rfl
    have hf1 : (R 1).funMap xi1 c1 = min (3 / 8) (max 0 (8 * (1 / 4 - w.1 (0 : Fin 1)))) := by
      change cond2F1.funMap ((R 1).proj xi1) 0 = _; rw [← hproj1]; rfl
    rcases le_total (3 / 16 : ℝ) (w.1 (0 : Fin 1)) with ht | ht
    · have hv : (Φ.relMul R).funMap x
          (WiringDiagram.sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨0, c0⟩) = 3 / 8 := by
        rw [hfun0 c0, hf0]; exact min_eq_left (le_max_of_le_right (by linarith))
      have hd := dist_le_pi_dist ((Φ.relMul R).funMap x) y
        (WiringDiagram.sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨0, c0⟩)
      rw [hv, hy0, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)] at hd; linarith
    · have hv : (Φ.relMul R).funMap x
          (WiringDiagram.sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨1, c1⟩) = 3 / 8 := by
        rw [hfun1 c1, hf1]; exact min_eq_left (le_max_of_le_right (by linarith))
      have hd := dist_le_pi_dist ((Φ.relMul R).funMap x) y
        (WiringDiagram.sigmaFinEquiv (fun j ↦ (R j).codDim) ⟨1, c1⟩)
      rw [hv, hy1, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)] at hd; linarith
  exact ⟨fun _ ↦ unitIntervalPack_isNonemptyBox, fun p ↦ p.elim, hacc, hab, hmul⟩

end Erratum2Threshold

section Erratum3Cond3

/-- Wiring diagram repeating one inner link onto both outer ports of `unitSquarePack`
(violating `Function.Injective mapOuter`). -/
@[expose, reducible] def cond3NonInjOuterDiagram :
    WiringDiagram (fun _ : Fin 1 ↦ unitIntervalPack) unitSquarePack where
  Link := Fin 1; mapInner _ _ := 0; mapOuter _ := 0
  surj_inner _ := ⟨⟨0, 0⟩, Subsingleton.elim _ _⟩
  linkLo _ := 0; linkHi _ := 1; linkRes _ := 2
  linkLo_inner _ _ := rfl; linkLo_outer _ := rfl; linkHi_inner _ _ := rfl
  linkHi_outer _ := rfl; linkRes_inner _ _ := rfl; linkRes_outer _ := rfl

private theorem zeroFuncRel_isAccuratePlot (P : Pack) (h : P.IsNonemptyBox) :
    (FuncRel.mk 1 (fun _ _ ↦ 0) {0} : FuncRel P).IsAccuratePlot 1 (fun _ ↦ 1) := by
  intro e; refine ⟨fun _ ↦ rfl, fun hab ↦ ?_, fun _ x _ ↦ ⟨x, rfl, 0, rfl, ?_⟩⟩
  · have hgt := (FuncRel.errorAbove_iff _ _ _).mp hab (P.pixelCenter e h)
      (P.pixelCenter_mem_pixel e h) 0 rfl
    change 1 < dist (0 : Fin 1 → ℝ) 0 at hgt; rw [dist_self] at hgt; linarith
  · change dist (0 : Fin 1 → ℝ) 0 ≤ 2 * 1; rw [dist_self]; norm_num

/-- Counterexample to Condition 3 of `\label{thm:extended}` (`L717-733`) when
`Function.Injective Φ.mapOuter` is omitted, even with nonempty inner boxes and `1`-accurate plots.
-/
theorem thm_extended_cond3_noninj_outer_counterexample :
    let Φ := cond3NonInjOuterDiagram
    let R : ∀ _ : Fin 1, ExistRel unitIntervalPack :=
      fun _ ↦ (FuncRel.mk 1 (fun _ _ ↦ 0) {0}).toExistRel continuous_const
    let A : ∀ _ : Fin 1, unitIntervalPack.BoolArr := fun _ _ ↦ 1
    let e' : unitSquarePack.Entr := fun _ ↦ 0
    (∀ _ : Fin 1, unitIntervalPack.IsNonemptyBox) ∧ (∀ i, (R i).IsAccuratePlot 1 (A i)) ∧
      ¬ Function.Injective Φ.mapOuter ∧ Φ.boolArrayMul A e' = 1 ∧
      ¬ (Φ.relMul R).ErrorBounded (unitSquarePack.pixel e') (2 * 1) := by
  classical intro Φ R A e'
  have hacc : ∀ i, (R i).IsAccuratePlot 1 (A i) := fun _ ↦
    (ExistRel.funcRel_toExistRel_isAccuratePlot_iff _ continuous_const _ _).mpr
      (zeroFuncRel_isAccuratePlot unitIntervalPack unitIntervalPack_isNonemptyBox)
  have hnot_inj : ¬ Function.Injective Φ.mapOuter := fun hinj ↦
    absurd (hinj rfl : (0 : Fin 2) = 1) (by decide)
  have hmul : Φ.boolArrayMul A e' = 1 := by
    rw [WiringDiagram.boolArrayMul_eq_one_iff]
    exact ⟨fun p ↦ ⟨0, Φ.linkPack.res_pos p⟩, funext fun _ ↦ Fin.ext rfl, fun _ ↦ rfl⟩
  have hnot_bd : ¬ (Φ.relMul R).ErrorBounded (unitSquarePack.pixel e') (2 * 1) := by
    intro hbd
    let b' : unitSquarePack.BBox :=
      ⟨fun q : Fin 2 ↦ match q with | 0 => 0 | 1 => 1 / 4,
       fun (q : Fin 2) ↦ by fin_cases q <;> · change _ ∈ Set.Ico (0 : ℝ) 1; norm_num⟩
    have hb'_mem : b' ∈ unitSquarePack.pixel e' := fun (q : Fin 2) ↦ by
      have hstep : unitSquarePack.step q = 1 / 2 := by
        change (1 - 0 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2; norm_num
      fin_cases q <;>
        · change _ ∈ Set.Ico (0 + unitSquarePack.step _ * ((0 : ℕ) : ℝ))
            (0 + unitSquarePack.step _ * (((0 : ℕ) : ℝ) + 1))
          rw [hstep]; norm_num
    obtain ⟨x, hproj, _, _, _⟩ := (ExistRel.errorBounded_iff _ _ _).mp hbd b' hb'_mem
    obtain ⟨w, hwo, _⟩ := Φ.exists_linkBBox_of_region R x
    have hdiag : b'.1 (0 : Fin 2) = b'.1 (1 : Fin 2) :=
      (congrArg (fun b : unitSquarePack.BBox ↦ b.1 (0 : Fin 2))
        (hproj.symm.trans hwo.symm)).trans
        (congrArg (fun b : unitSquarePack.BBox ↦ b.1 (1 : Fin 2))
          (hproj.symm.trans hwo.symm)).symm
    change (0 : ℝ) = 1 / 4 at hdiag; norm_num at hdiag
  exact ⟨fun _ ↦ unitIntervalPack_isNonemptyBox, hacc, hnot_inj, hmul, hnot_bd⟩

/-- Inner pack family mixing nonempty `unitIntervalPack` and empty-box `emptyBoxPack`. -/
@[expose, reducible] def cond3EmptyInnerPack : Fin 2 → Pack
  | 0 => unitIntervalPack | 1 => emptyBoxPack

/-- Wiring diagram on `cond3EmptyInnerPack` with injective `mapOuter`. -/
@[expose, reducible] def cond3EmptyInnerDiagram :
    WiringDiagram cond3EmptyInnerPack unitIntervalPack where
  Link := Fin 2; mapInner i _ := i; mapOuter _ := 0
  surj_inner ℓ := by fin_cases ℓ; exacts [⟨⟨0, (0 : Fin 1)⟩, rfl⟩, ⟨⟨1, (0 : Fin 1)⟩, rfl⟩]
  linkLo _ := 0; linkHi ℓ := match ℓ with | 0 => 1 | 1 => 0; linkRes _ := 2
  linkLo_inner i _ := by fin_cases i <;> rfl
  linkLo_outer _ := rfl
  linkHi_inner i _ := by fin_cases i <;> rfl
  linkHi_outer _ := rfl
  linkRes_inner i _ := by fin_cases i <;> rfl
  linkRes_outer _ := rfl

/-- Counterexample showing `hbox : ∀ i, (inner i).IsNonemptyBox` cannot be dropped from
`relMul_errorBounded` (Condition 3 isolation for `\label{thm:extended}`, `L717-733`). -/
theorem thm_extended_cond3_empty_inner_counterexample :
    let Φ := cond3EmptyInnerDiagram
    let R : ∀ i : Fin 2, ExistRel (cond3EmptyInnerPack i) :=
      fun _ ↦ (FuncRel.mk 1 (fun _ _ ↦ 0) {0}).toExistRel continuous_const
    let A : ∀ i : Fin 2, (cond3EmptyInnerPack i).BoolArr := fun _ _ ↦ 1
    let e' : unitIntervalPack.Entr := fun _ ↦ 0
    Function.Injective Φ.mapOuter ∧
      (∀ i e, A i e = 1 → (R i).ErrorBounded ((cond3EmptyInnerPack i).pixel e) (2 * 1)) ∧
      Φ.boolArrayMul A e' = 1 ∧ ¬ (cond3EmptyInnerPack 1).IsNonemptyBox ∧
      ¬ (Φ.relMul R).ErrorBounded (unitIntervalPack.pixel e') (2 * 1) := by
  classical intro Φ R A e'
  have h3 : ∀ i e, A i e = 1 →
      (R i).ErrorBounded ((cond3EmptyInnerPack i).pixel e) (2 * 1) := by
    intro i e _; fin_cases i
    · have hacc := (ExistRel.funcRel_toExistRel_isAccuratePlot_iff
        (FuncRel.mk 1 (fun _ _ ↦ 0) {0} : FuncRel unitIntervalPack)
        continuous_const 1 (fun _ ↦ 1)).mpr
        (zeroFuncRel_isAccuratePlot unitIntervalPack unitIntervalPack_isNonemptyBox)
      exact (hacc e).2.2 rfl
    · intro b _; exfalso; linarith [(b.2 (0 : Fin 1)).1, (b.2 (0 : Fin 1)).2]
  have hmul : Φ.boolArrayMul A e' = 1 := by
    rw [WiringDiagram.boolArrayMul_eq_one_iff]
    exact ⟨fun p ↦ ⟨0, Φ.linkPack.res_pos p⟩, funext fun _ ↦ Fin.ext rfl, fun _ ↦ rfl⟩
  have hnot_box : ¬ (cond3EmptyInnerPack 1).IsNonemptyBox := fun h ↦
    lt_irrefl (0 : ℝ) (h (0 : Fin 1))
  have hnot_bd : ¬ (Φ.relMul R).ErrorBounded (unitIntervalPack.pixel e') (2 * 1) := by
    intro hbd
    let b' : unitIntervalPack.BBox :=
      ⟨fun _ ↦ 0, fun _ ↦ by change (0 : ℝ) ∈ Set.Ico 0 1; norm_num⟩
    have hb'_mem := (unitInterval_mem_pixel_iff b' e').mpr (by norm_num)
    obtain ⟨x, _, _, _, _⟩ := (ExistRel.errorBounded_iff _ _ _).mp hbd b' hb'_mem
    obtain ⟨w, _, _⟩ := Φ.exists_linkBBox_of_region R x
    have hw1 : (0 : ℝ) ≤ w.1 (1 : Fin 2) ∧ w.1 (1 : Fin 2) < 0 := w.2 (1 : Fin 2)
    linarith
  exact ⟨fun a b _ ↦ Subsingleton.elim a b, h3, hmul, hnot_box, hnot_bd⟩

end Erratum3Cond3

section Erratum4Speedup

/-- Wiring diagram on two `unitSquarePack`s with `L' = {0}`, `Q = {1}`, `L'' = {2}` (all
resolution `2`), showing `1 < r^Q` does not make `\eqref{eqn:difference}` strict. -/
@[expose, reducible] def speedupCounterDiagram :
    WiringDiagram (fun _ : Fin 2 ↦ unitSquarePack) unitIntervalPack where
  Link := Fin 3
  mapInner i q := match i.1, q.1 with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 2
  mapOuter _ := 1
  surj_inner ℓ := by fin_cases ℓ <;> first
    | exact ⟨⟨0, 0⟩, rfl⟩ | exact ⟨⟨0, 1⟩, rfl⟩ | exact ⟨⟨1, 1⟩, rfl⟩
  linkLo _ := 0; linkHi _ := 1; linkRes _ := 2
  linkLo_inner _ _ := rfl; linkLo_outer _ := rfl; linkHi_inner _ _ := rfl
  linkHi_outer _ := rfl; linkRes_inner _ _ := rfl; linkRes_outer _ := rfl

/-- Counterexample to the strictness remark in the proof of `\label{prop:speedup}` (`L790`):
with `C = {0}`, `C` is nontrivial and `r^Q = 2 > 1`, yet `r^{L'} = r^{L''} = 2`, so the cost
difference `r^Q (r^{L' + L''} - (r^{L'} + r^{L''})) = 0`. -/
theorem speedup_strict_counterexample :
    let Φ := speedupCounterDiagram; let C : Finset (Fin 2) := {0}
    Φ.IsNontrivialCluster C ∧ 1 < Φ.linkCost (Φ.intermediateLinks C) ∧
      Φ.linkCost (Φ.properlyInternalLinks C) = 2 ∧
      Φ.linkCost (Φ.properlyExternalLinks C) = 2 ∧
      (Φ.naiveCost : ℤ) -
        ((Φ.interiorDiagram C).naiveCost + (Φ.exteriorDiagram C).naiveCost : ℤ) = 0 := by
  intro Φ C
  have hint : Φ.interiorLinks C = {0, 1} := by
    ext (ℓ : Fin 3); rw [WiringDiagram.mem_interiorLinks_iff]; fin_cases ℓ
    · exact iff_of_true ⟨0, by simp [C], 0, rfl⟩ (by decide)
    · exact iff_of_true ⟨0, by simp [C], 1, rfl⟩ (by decide)
    · refine iff_of_false ?_ (by decide)
      rintro ⟨i, hi, p, hp⟩; rw [Finset.mem_singleton] at hi; subst hi
      fin_cases p <;> exact absurd hp (by decide)
  have hext : Φ.exteriorLinks C = {1, 2} := by
    ext (ℓ : Fin 3); rw [WiringDiagram.mem_exteriorLinks_iff]; fin_cases ℓ
    · refine iff_of_false ?_ (by decide)
      rintro (⟨i, hi, p, hp⟩ | ⟨p, hp⟩)
      · fin_cases i
        · exact hi (by simp [C])
        · fin_cases p <;> exact absurd hp (by decide)
      · rw [Subsingleton.elim p (0 : Fin 1)] at hp; exact absurd hp (by decide)
    · exact iff_of_true (Or.inr ⟨0, rfl⟩) (by decide)
    · exact iff_of_true (Or.inl ⟨1, by decide, 1, rfl⟩) (by decide)
  have hQ : Φ.intermediateLinks C = {1} := by
    ext (ℓ : Fin 3)
    rw [WiringDiagram.mem_intermediateLinks_iff, hint, hext]; fin_cases ℓ <;> decide
  have hL' : Φ.properlyInternalLinks C = {0} := by
    ext (ℓ : Fin 3)
    rw [WiringDiagram.mem_properlyInternalLinks_iff, hint, hext]; fin_cases ℓ <;> decide
  have hL'' : Φ.properlyExternalLinks C = {2} := by
    ext (ℓ : Fin 3)
    rw [WiringDiagram.mem_properlyExternalLinks_iff, hint, hext]; fin_cases ℓ <;> decide
  have hnontriv : Φ.IsNontrivialCluster C := by
    rw [WiringDiagram.isNontrivialCluster_iff_nonempty, hL', hL'']
    exact ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩
  have hcQ : Φ.linkCost (Φ.intermediateLinks C) = 2 := by
    rw [hQ, WiringDiagram.linkCost_singleton]
  have hcL' : Φ.linkCost (Φ.properlyInternalLinks C) = 2 := by
    rw [hL', WiringDiagram.linkCost_singleton]
  have hcL'' : Φ.linkCost (Φ.properlyExternalLinks C) = 2 := by
    rw [hL'', WiringDiagram.linkCost_singleton]
  have hdiff : (Φ.naiveCost : ℤ) -
      ((Φ.interiorDiagram C).naiveCost + (Φ.exteriorDiagram C).naiveCost : ℤ) = 0 := by
    rw [Φ.naiveCost_sub_factorization C,
      Φ.linkCost_union_disjoint (Φ.disjoint_properlyInternal_properlyExternal C),
      hcQ, hcL', hcL'']; norm_num
  exact ⟨hnontriv, by omega, hcL', hcL'', hdiff⟩

end Erratum4Speedup

end Papers.arxiv_1609_00061
