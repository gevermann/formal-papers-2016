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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Intended-Domain Non-Vacuity

Formalizes the concrete worked examples from Spivak, Dobson, Kumari, and Wu (`arXiv:1609.00061v2`),
establishing joint intended-domain non-vacuity of the main accuracy, hypergraph, and clustering
theorems:

1. **Motivating circle example** (`\label{sec: Motivating Example}`, `\label{fig: motivating
   example}`): `100 × 100` system `x^2 = w`, `w = 1 - y^2` on `[-6/5, 6/5)^2`, explicit
   solution `(3/5, 4/5)` (`w = 9/25`), strict tolerance `ε = 1/10`, joint accuracy via
   `sampleInCenter_boolArrayMul_isAccuratePlot`, and `Matrix` multiplication via
   `arrayMul_matMulDiagram`.
2. **Section 2.1 exemplar** (`\label{sec:input}`, `\label{ex:wd}`): 3-pack nonlinear system
   with continuous `FuncRel`s, nonempty boxes, injective `mapOuter`, and `4000`-entry output.
3. **Section 3.1 threefold diagram** (`\label{ex:wiring_diagram}`, `\label{ex:threefold}`):
   6-link diagram `Φ : P_1, P_2, P_3 → P'` on `[-1, 1)@20`, counts `8000` and `20^6`, 3-way
   hyperedge `ℓ_y`, and injective `mapOuter`.
4. **Section 3.5 three-matrix speedup** (`sec:clustering`, L750): clustering `MNP` as `(MN)P`
   reduces naive cost from `n^4` to `2 * n^3`.

## Main declarations

- `Papers.arxiv_1609_00061.circlePack`, `circleRel1`, `circleRel2`, `circleDiagram`,
  `circle_relMul_mem_iff`, `circle_point_mem_relMul`, `circleRel1_isValidTolerance`,
  `circleRel2_isValidTolerance`, `circle_joint_accuracy`, `circle_boolArrayMul_eq_matrixMul`.
- `Papers.arxiv_1609_00061.sec2Inner`, `sec2Outer`, `sec2Diagram`, `sec2Rel1`, `sec2Rel2`,
  `sec2Rel3`, `sec2Rel1_continuous`, `sec2Rel2_continuous`, `sec2Rel3_continuous`,
  `sec2Inner_isNonemptyBox`, `sec2Diagram_mapOuter_injective`, `sec2Outer_card_entr`.
- `Papers.arxiv_1609_00061.threefoldInner`, `threefoldOuter`, `threefoldDiagram`,
  `threefold_card_entr_P3`, `threefold_card_linkEntr`, `threefold_y_inc_all_inner`,
  `threefold_mapOuter_injective`.
- `Papers.arxiv_1609_00061.threeMatDiagram`, `threeMat_naiveCost`, `threeMat_clusteredCost`,
  `threeMat_isNontrivialCluster`, `threeMat_clusteredCost_le`, `threeMat_clusteredCost_lt`.

## Source correspondence

- `PixelArrays--SpivakDobsonKumariWu.tex` (`arXiv:1609.00061v2`):
  - `\label{sec: Motivating Example}`, `\label{fig: motivating example}`: `circle*`.
  - `\label{sec:input}`, `\label{ex:wd}`: `sec2*`.
  - `\label{ex:wiring_diagram}`, `\label{ex:threefold}`, L454 & L490: `threefold*`.
  - Section 3.5 three-matrix multiplication speedup (L750): `threeMat*`.
-/

public section

namespace Papers.arxiv_1609_00061

open scoped Pack WiringDiagram

section Helpers

private theorem mem_toExistRel_toSet_iff {P : Pack} (F : FuncRel P)
    (hf : Continuous F.funMap) (b : P.BBox) :
    b ∈ (F.toExistRel hf).toSet ↔ F.funMap b ∈ F.target := by
  classical
  constructor
  · rintro ⟨x, hx, hmem⟩
    have hfun : (F.toExistRel hf).funMap x = F.funMap ((F.toExistRel hf).proj x) := rfl
    rw [← hx, ← hfun]
    exact hmem
  · intro hb
    let ePort : P.Port ≃ Fin (Fintype.card P.Port) := Fintype.equivFin P.Port
    have hmem : (fun p ↦ (fun i ↦ b.1 (ePort.symm i)) (ePort p)) ∈ P.bboxSet := by
      intro p; simpa [ePort] using b.2 p
    refine ⟨⟨fun i ↦ b.1 (ePort.symm i), hmem⟩, ?_, ?_⟩
    · apply Subtype.ext; funext p; exact congrArg b.1 (ePort.symm_apply_apply p)
    · have hproj : (F.toExistRel hf).proj ⟨fun i ↦ b.1 (ePort.symm i), hmem⟩ = b := by
        apply Subtype.ext; funext p; exact congrArg b.1 (ePort.symm_apply_apply p)
      have hfun : (F.toExistRel hf).funMap ⟨fun i ↦ b.1 (ePort.symm i), hmem⟩ =
          F.funMap ((F.toExistRel hf).proj ⟨fun i ↦ b.1 (ePort.symm i), hmem⟩) := rfl
      rwa [hfun, hproj]

private theorem continuous_bbox_coord {P : Pack} (p : P.Port) :
    Continuous (fun b : P.BBox ↦ b.1 p) :=
  (continuous_apply p).comp continuous_subtype_val

end Helpers

section MotivatingCircle

/-- Canonical `100 × 100` matrix pack on `[-6/5, 6/5)^2` (`fig: motivating example`). -/
@[expose, reducible] noncomputable def circlePack : Pack :=
  WiringDiagram.matPack (-6 / 5 : ℝ) (6 / 5 : ℝ) (by norm_num) 100 100
    (by decide) (by decide)

/-- The parabola relation `x^2 - w = 0` on `circlePack`. -/
@[reducible] noncomputable def circleRel1 : FuncRel circlePack where
  codDim := 1
  funMap b _ := (b.1 (0 : Fin 2)) ^ 2 - b.1 (1 : Fin 2)
  target := {0}

/-- The parabola relation `w + y^2 - 1 = 0` on `circlePack`. -/
@[reducible] noncomputable def circleRel2 : FuncRel circlePack where
  codDim := 1
  funMap b _ := b.1 (0 : Fin 2) + (b.1 (1 : Fin 2)) ^ 2 - 1
  target := {0}

/-- The two-relation family `(circleRel1, circleRel2)` for the motivating circle system. -/
noncomputable def circleFuncRels :
    ∀ i : Fin 2, FuncRel (match i with | 0 => circlePack | 1 => circlePack)
  | 0 => circleRel1
  | 1 => circleRel2

/-- Matrix-multiplication wiring diagram composing `circleRel1` and `circleRel2`. -/
@[expose, reducible] noncomputable def circleDiagram :
    WiringDiagram
      (fun i : Fin 2 ↦ match i with | 0 => circlePack | 1 => circlePack)
      circlePack :=
  WiringDiagram.matMulDiagram (-6 / 5 : ℝ) (6 / 5 : ℝ) (by norm_num) 100 100 100
    (by decide) (by decide) (by decide)

/-- Continuity of `circleRel1.funMap`. -/
theorem continuous_circleRel1 : Continuous circleRel1.funMap := by
  refine continuous_pi fun _ ↦ ?_
  exact ((continuous_bbox_coord (P := circlePack) (0 : Fin 2)).pow 2).sub
    (continuous_bbox_coord (P := circlePack) (1 : Fin 2))

/-- Continuity of `circleRel2.funMap`. -/
theorem continuous_circleRel2 : Continuous circleRel2.funMap := by
  refine continuous_pi fun _ ↦ ?_
  exact ((continuous_bbox_coord (P := circlePack) (0 : Fin 2)).add
    ((continuous_bbox_coord (P := circlePack) (1 : Fin 2)).pow 2)).sub continuous_const

/-- Continuity of both defining maps in `circleFuncRels`. -/
theorem continuous_circleFuncRels (i : Fin 2) : Continuous (circleFuncRels i).funMap := by
  fin_cases i
  · exact continuous_circleRel1
  · exact continuous_circleRel2

/-- The composed existential relation `circleDiagram.relMul` cuts out the circle
`{(x, y) | ∃ w ∈ [-6/5, 6/5), x^2 = w ∧ w = 1 - y^2}`. -/
theorem circle_relMul_mem_iff (x : circlePack.BBox) :
    x ∈ (circleDiagram.relMul
      (fun i ↦ (circleFuncRels i).toExistRel (continuous_circleFuncRels i))).toSet ↔
      ∃ w ∈ Set.Ico (-6 / 5 : ℝ) (6 / 5),
        (x.1 (0 : Fin 2)) ^ 2 = w ∧ w = 1 - (x.1 (1 : Fin 2)) ^ 2 := by
  rw [WiringDiagram.mem_relMul_toSet_iff]
  constructor
  · rintro ⟨w, hwo, hwi⟩
    have h0 := congrFun
      ((mem_toExistRel_toSet_iff circleRel1 continuous_circleRel1 _).mp (hwi 0)) (0 : Fin 1)
    have h1 := congrFun
      ((mem_toExistRel_toSet_iff circleRel2 continuous_circleRel2 _).mp (hwi 1)) (0 : Fin 1)
    have hx0 : w.1 (0 : Fin 3) = x.1 (0 : Fin 2) := congrArg (fun b ↦ b.1 (0 : Fin 2)) hwo
    have hx1 : w.1 (2 : Fin 3) = x.1 (1 : Fin 2) := congrArg (fun b ↦ b.1 (1 : Fin 2)) hwo
    change (w.1 (0 : Fin 3)) ^ 2 - w.1 (1 : Fin 3) = 0 at h0
    change w.1 (1 : Fin 3) + (w.1 (2 : Fin 3)) ^ 2 - 1 = 0 at h1
    rw [hx0] at h0; rw [hx1] at h1
    exact ⟨w.1 (1 : Fin 3), w.2 (1 : Fin 3), by linarith, by linarith⟩
  · rintro ⟨w₀, hw₀, hx0, hx1⟩
    let w : circleDiagram.linkPack.BBox :=
      ⟨fun ℓ : Fin 3 ↦ match ℓ with | 0 => x.1 (0 : Fin 2) | 1 => w₀ | 2 => x.1 (1 : Fin 2),
      fun (ℓ : Fin 3) ↦ by fin_cases ℓ; exacts [x.2 (0 : Fin 2), hw₀, x.2 (1 : Fin 2)]⟩
    refine ⟨w, Subtype.ext (funext fun (q : Fin 2) ↦ by fin_cases q <;> rfl), fun i ↦ ?_⟩
    fin_cases i
    · refine (mem_toExistRel_toSet_iff circleRel1 continuous_circleRel1 _).mpr ?_
      funext (c : Fin 1); fin_cases c; change (x.1 (0 : Fin 2)) ^ 2 - w₀ = 0; linarith
    · refine (mem_toExistRel_toSet_iff circleRel2 continuous_circleRel2 _).mpr ?_
      funext (c : Fin 1); fin_cases c; change w₀ + (x.1 (1 : Fin 2)) ^ 2 - 1 = 0; linarith

/-- Explicit point `(3/5, 4/5)` in the solution set of `circleDiagram.relMul` (with witness
`w = 9/25`). -/
theorem circle_point_mem_relMul :
    (⟨fun q : Fin 2 ↦ match q with | 0 => 3 / 5 | 1 => 4 / 5,
      fun (q : Fin 2) ↦ by
        fin_cases q <;> · change (-6 / 5 : ℝ) ≤ _ ∧ (_ : ℝ) < 6 / 5; norm_num⟩ :
        circlePack.BBox) ∈
      (circleDiagram.relMul
        (fun i ↦ (circleFuncRels i).toExistRel (continuous_circleFuncRels i))).toSet := by
  rw [circle_relMul_mem_iff]
  exact ⟨9 / 25, by norm_num, by norm_num, by norm_num⟩

private theorem circlePack_step (p : Fin 2) : circlePack.step p = 3 / 125 := by
  fin_cases p <;> · change (6 / 5 - (-6 / 5)) / ((100 : ℕ) : ℝ) = 3 / 125; norm_num

private theorem circlePack_pixelRadius : circlePack.pixelRadius = 3 / 250 := by
  apply le_antisymm
  · change (@Finset.univ circlePack.Port circlePack.instFintypePort).fold max (0 : ℝ)
        (fun p ↦ circlePack.step p / 2) ≤ 3 / 250
    have hfold : ∀ s : Finset circlePack.Port,
        s.fold max (0 : ℝ) (fun p ↦ circlePack.step p / 2) ≤ 3 / 250 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp; norm_num
      | @insert p t hp ih =>
        rw [Finset.fold_insert hp]; refine max_le ?_ ih; rw [circlePack_step p]; norm_num
    exact hfold _
  · have h := circlePack.half_step_le_pixelRadius (0 : Fin 2)
    rw [circlePack_step 0] at h; linarith

private theorem circlePack_coord_dist_lt {x y : circlePack.BBox}
    (hxy : dist x y < circlePack.pixelRadius) (q : Fin 2) : |x.1 q - y.1 q| < 3 / 250 := by
  rw [circlePack_pixelRadius] at hxy
  simpa [Real.dist_eq] using lt_of_le_of_lt (circlePack.dist_coord_le_dist x y q) hxy

private theorem circlePack_sq_sub_le {x y : circlePack.BBox}
    (hxy : dist x y < circlePack.pixelRadius) (q : Fin 2) :
    |(x.1 q - y.1 q) * (x.1 q + y.1 q)| ≤ (3 / 250) * (12 / 5) := by
  have hxlo : (-6 / 5 : ℝ) ≤ x.1 q := (x.2 q).1
  have hylo : (-6 / 5 : ℝ) ≤ y.1 q := (y.2 q).1
  have hx : |x.1 q| ≤ 6 / 5 := abs_le.mpr ⟨by linarith, (x.2 q).2.le⟩
  have hy : |y.1 q| ≤ 6 / 5 := abs_le.mpr ⟨by linarith, (y.2 q).2.le⟩
  have hd := circlePack_coord_dist_lt hxy q
  have hsum : |x.1 q + y.1 q| ≤ 12 / 5 := le_trans (abs_add_le _ _) (by linarith)
  rw [abs_mul]
  exact mul_le_mul hd.le hsum (abs_nonneg _) (by norm_num)

/-- Strict tolerance `ε = 1/10` is valid for `circleRel1` on `circlePack`. -/
theorem circleRel1_isValidTolerance :
    circlePack.IsValidTolerance circleRel1.funMap ((1 : ℝ) / 10) := by
  intro x y hxy
  have hsq := circlePack_sq_sub_le hxy 0
  have hd1 := circlePack_coord_dist_lt hxy 1
  rw [dist_pi_lt_iff (by norm_num)]
  intro (c : Fin 1); rw [Subsingleton.elim c (0 : Fin 1), Real.dist_eq]
  have hdiff : circleRel1.funMap x (0 : Fin 1) - circleRel1.funMap y (0 : Fin 1) =
      (x.1 (0 : Fin 2) - y.1 (0 : Fin 2)) * (x.1 (0 : Fin 2) + y.1 (0 : Fin 2)) -
        (x.1 (1 : Fin 2) - y.1 (1 : Fin 2)) := by
    change ((x.1 (0 : Fin 2)) ^ 2 - x.1 (1 : Fin 2)) -
        ((y.1 (0 : Fin 2)) ^ 2 - y.1 (1 : Fin 2)) = _
    ring
  rw [hdiff]
  calc
    |(x.1 (0 : Fin 2) - y.1 (0 : Fin 2)) * (x.1 (0 : Fin 2) + y.1 (0 : Fin 2)) -
        (x.1 (1 : Fin 2) - y.1 (1 : Fin 2))|
      ≤ |(x.1 (0 : Fin 2) - y.1 (0 : Fin 2)) * (x.1 (0 : Fin 2) + y.1 (0 : Fin 2))| +
          |x.1 (1 : Fin 2) - y.1 (1 : Fin 2)| := abs_sub _ _
    _ < (3 / 250) * (12 / 5) + 3 / 250 := add_lt_add_of_le_of_lt hsq hd1
    _ < 1 / 10 := by norm_num

/-- Strict tolerance `ε = 1/10` is valid for `circleRel2` on `circlePack`. -/
theorem circleRel2_isValidTolerance :
    circlePack.IsValidTolerance circleRel2.funMap ((1 : ℝ) / 10) := by
  intro x y hxy
  have hd0 := circlePack_coord_dist_lt hxy 0
  have hsq := circlePack_sq_sub_le hxy 1
  rw [dist_pi_lt_iff (by norm_num)]
  intro (c : Fin 1); rw [Subsingleton.elim c (0 : Fin 1), Real.dist_eq]
  have hdiff : circleRel2.funMap x (0 : Fin 1) - circleRel2.funMap y (0 : Fin 1) =
      (x.1 (0 : Fin 2) - y.1 (0 : Fin 2)) +
        (x.1 (1 : Fin 2) - y.1 (1 : Fin 2)) * (x.1 (1 : Fin 2) + y.1 (1 : Fin 2)) := by
    change (x.1 (0 : Fin 2) + (x.1 (1 : Fin 2)) ^ 2 - 1) -
        (y.1 (0 : Fin 2) + (y.1 (1 : Fin 2)) ^ 2 - 1) = _
    ring
  rw [hdiff]
  calc
    |(x.1 (0 : Fin 2) - y.1 (0 : Fin 2)) +
        (x.1 (1 : Fin 2) - y.1 (1 : Fin 2)) * (x.1 (1 : Fin 2) + y.1 (1 : Fin 2))|
      ≤ |x.1 (0 : Fin 2) - y.1 (0 : Fin 2)| +
          |(x.1 (1 : Fin 2) - y.1 (1 : Fin 2)) * (x.1 (1 : Fin 2) + y.1 (1 : Fin 2))| :=
        abs_add_le _ _
    _ < 3 / 250 + (3 / 250) * (12 / 5) := add_lt_add_of_lt_of_le hd0 hsq
    _ < 1 / 10 := by norm_num

/-- Nonemptiness of the bounding box `circlePack`. -/
theorem circlePack_isNonemptyBox : circlePack.IsNonemptyBox := fun _ ↦ by
  change (-6 / 5 : ℝ) < 6 / 5; norm_num

/-- Joint non-vacuity and end-to-end accuracy (`\label{thm:extended}`) on the motivating circle
system (`ε = 1/10`, `2ε = 1/5`). -/
theorem circle_joint_accuracy :
    let R := fun i : Fin 2 ↦ (circleFuncRels i).toExistRel (continuous_circleFuncRels i)
    let A := fun i : Fin 2 ↦
      (circleFuncRels i).sampleInCenter
        (match i with | 0 => circlePack_isNonemptyBox | 1 => circlePack_isNonemptyBox) (1 / 10)
    ∀ e' : circlePack.Entr,
      ((circleDiagram.relMul R).ErrorAchieves (circlePack.pixel e') 0 →
        circleDiagram.boolArrayMul A e' = 1) ∧
      ((circleDiagram.relMul R).ErrorAbove (circlePack.pixel e') (1 / 10) →
        circleDiagram.boolArrayMul A e' = 0) ∧
      (circleDiagram.boolArrayMul A e' = 1 →
        (circleDiagram.relMul R).ErrorBounded (circlePack.pixel e') (2 * (1 / 10))) := by
  refine circleDiagram.sampleInCenter_boolArrayMul_isAccuratePlot circleFuncRels
    continuous_circleFuncRels (by norm_num) ?_
    (fun i ↦ match i with | 0 => circlePack_isNonemptyBox | 1 => circlePack_isNonemptyBox) ?_
  · intro i; fin_cases i
    · exact circleRel1_isValidTolerance
    · exact circleRel2_isValidTolerance
  · intro (a : Fin 2) (b : Fin 2)
    match a, b with
    | 0, 0 => intro _; rfl
    | 0, 1 => intro h; exact False.elim ((by decide : (0 : Fin 3) ≠ 2) h)
    | 1, 0 => intro h; exact False.elim ((by decide : (2 : Fin 3) ≠ 0) h)
    | 1, 1 => intro _; rfl

private theorem arrOfMatrix_matrixOfArr {lo hi : ℝ} {hle : lo ≤ hi} {m n : ℕ}
    {hm : 2 ≤ m} {hn : 2 ≤ n} {β : Type} (A : (WiringDiagram.matPack lo hi hle m n hm hn).Arr β) :
    WiringDiagram.arrOfMatrix (WiringDiagram.matrixOfArr A) = A := by
  funext e
  change A (WiringDiagram.matEntr (e (0 : Fin 2)) (e (1 : Fin 2))) = A e
  congr 1; funext (q : Fin 2); fin_cases q <;> rfl

/-- Boolean array multiplication along `circleDiagram` equals `BoolSemifield` matrix
multiplication of the corresponding `100 × 100` matrices. -/
theorem circle_boolArrayMul_eq_matrixMul
    (A : ∀ i : Fin 2, (match i with | 0 => circlePack | 1 => circlePack).BoolArr) :
    WiringDiagram.matrixOfArr (circleDiagram.boolArrayMul A) =
      WiringDiagram.matrixOfArr (A 0) * WiringDiagram.matrixOfArr (A 1) := by
  have hA :
      A = fun i : Fin 2 ↦ match i with
        | 0 => WiringDiagram.arrOfMatrix (WiringDiagram.matrixOfArr (A 0))
        | 1 => WiringDiagram.arrOfMatrix (WiringDiagram.matrixOfArr (A 1)) := by
    funext i; fin_cases i <;> exact (arrOfMatrix_matrixOfArr _).symm
  rw [hA]
  exact WiringDiagram.arrayMul_matMulDiagram
    (WiringDiagram.matrixOfArr (A 0)) (WiringDiagram.matrixOfArr (A 1))

end MotivatingCircle

section Section2Exemplar

/-- Lower bounds for the 6 variables `(u, v, w, x, y, z)` of Section 2.1 (`ex:wd`). -/
@[expose, reducible] noncomputable def sec2Lo : Fin 6 → ℝ
  | 0 => -2 | 1 => -2 | 2 => -1 | 3 => -2 | 4 => -2 | 5 => -1

/-- Upper bounds for the 6 variables `(u, v, w, x, y, z)` of Section 2.1 (`ex:wd`). -/
@[expose, reducible] noncomputable def sec2Hi : Fin 6 → ℝ
  | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 1

/-- Resolutions (`50` or `80`) for the 6 variables `(u, v, w, x, y, z)` of Section 2.1. -/
@[expose, reducible] def sec2Res : Fin 6 → ℕ
  | 0 => 50 | 1 => 50 | 2 => 80 | 3 => 50 | 4 => 50 | 5 => 80

/-- Inner port assignment mapping `P_1 = {x,y}`, `P_2 = {v,w,y}`, `P_3 = {u,w,x,z}` to
`(u, v, w, x, y, z)`. -/
@[expose, reducible] def sec2PortMap (i : Fin 3) :
    Fin (match i with | 0 => 2 | 1 => 3 | 2 => 4) → Fin 6 :=
  match i with
  | 0 => fun q ↦ match q with | 0 => 3 | 1 => 4
  | 1 => fun q ↦ match q with | 0 => 1 | 1 => 2 | 2 => 4
  | 2 => fun q ↦ match q with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5

/-- Inner packs `P_1 = {x,y}`, `P_2 = {v,w,y}`, `P_3 = {u,w,x,z}` of Section 2.1 (`ex:wd`). -/
@[expose, reducible] noncomputable def sec2Inner (i : Fin 3) : Pack where
  Port := Fin (match i with | 0 => 2 | 1 => 3 | 2 => 4)
  lo q := sec2Lo (sec2PortMap i q)
  hi q := sec2Hi (sec2PortMap i q)
  lo_le_hi _ := by
    have h : ∀ ℓ : Fin 6, sec2Lo ℓ ≤ sec2Hi ℓ := fun ℓ ↦ by fin_cases ℓ <;> norm_num
    exact h _
  res q := sec2Res (sec2PortMap i q)
  two_le_res _ := by
    have h : ∀ ℓ : Fin 6, 2 ≤ sec2Res ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
    exact h _

/-- Outer port assignment `(v, z)` for `sec2Outer`. -/
@[expose, reducible] def sec2OuterMap : Fin 2 → Fin 6
  | 0 => 1
  | 1 => 5

/-- Outer pack `P' = {v, z}` (`50 × 80`) of Section 2.1 (`ex:wd`). -/
@[expose, reducible] noncomputable def sec2Outer : Pack where
  Port := Fin 2
  lo q := sec2Lo (sec2OuterMap q)
  hi q := sec2Hi (sec2OuterMap q)
  lo_le_hi _ := by
    have h : ∀ ℓ : Fin 6, sec2Lo ℓ ≤ sec2Hi ℓ := fun ℓ ↦ by fin_cases ℓ <;> norm_num
    exact h _
  res q := sec2Res (sec2OuterMap q)
  two_le_res _ := by
    have h : ∀ ℓ : Fin 6, 2 ≤ sec2Res ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
    exact h _

/-- Wiring diagram `Φ : P_1, P_2, P_3 → P'` from Section 2.1 (`\label{ex:wd}`). -/
@[expose, reducible] noncomputable def sec2Diagram : WiringDiagram sec2Inner sec2Outer where
  Link := Fin 6
  mapInner i q := sec2PortMap i q
  mapOuter q := sec2OuterMap q
  surj_inner ℓ := by
    fin_cases ℓ; exacts [⟨⟨2, (0 : Fin 4)⟩, rfl⟩, ⟨⟨1, (0 : Fin 3)⟩, rfl⟩,
      ⟨⟨1, (1 : Fin 3)⟩, rfl⟩, ⟨⟨0, (0 : Fin 2)⟩, rfl⟩, ⟨⟨0, (1 : Fin 2)⟩, rfl⟩,
      ⟨⟨2, (3 : Fin 4)⟩, rfl⟩]
  linkLo := sec2Lo
  linkHi := sec2Hi
  linkRes := sec2Res
  linkLo_inner _ _ := rfl
  linkLo_outer _ := rfl
  linkHi_inner _ _ := rfl
  linkHi_outer _ := rfl
  linkRes_inner _ _ := rfl
  linkRes_outer _ := rfl

/-- Relation `R_1`: `x^2 + 3|x - y| - 5 = 0` on `P_1 = {x, y}` (`sec:input`). -/
noncomputable def sec2Rel1 : FuncRel (sec2Inner 0) where
  codDim := 1
  funMap b _ := (b.1 (0 : Fin 2)) ^ 2 + 3 * |b.1 (0 : Fin 2) - b.1 (1 : Fin 2)| - 5
  target := {0}

/-- Relation `R_2`: `y^2 * v^3 - w^5 ≤ 0` on `P_2 = {v, w, y}` (`sec:input`). -/
noncomputable def sec2Rel2 : FuncRel (sec2Inner 1) where
  codDim := 1
  funMap b _ := (b.1 (2 : Fin 3)) ^ 2 * (b.1 (0 : Fin 3)) ^ 3 - (b.1 (1 : Fin 3)) ^ 5
  target := {r | r 0 ≤ 0}

/-- Relation `R_3`: `cos(u + z * x) - w^2 = 0` on `P_3 = {u, w, x, z}` (`sec:input`). -/
noncomputable def sec2Rel3 : FuncRel (sec2Inner 2) where
  codDim := 1
  funMap b _ := Real.cos (b.1 (0 : Fin 4) + b.1 (3 : Fin 4) * b.1 (2 : Fin 4)) -
    (b.1 (1 : Fin 4)) ^ 2
  target := {0}

/-- Continuity of `sec2Rel1.funMap`. -/
theorem sec2Rel1_continuous : Continuous sec2Rel1.funMap := by
  refine continuous_pi fun _ ↦ ?_
  exact (((continuous_bbox_coord (P := sec2Inner 0) (0 : Fin 2)).pow 2).add
    (continuous_const.mul ((continuous_bbox_coord (P := sec2Inner 0) (0 : Fin 2)).sub
      (continuous_bbox_coord (P := sec2Inner 0) (1 : Fin 2))).abs)).sub continuous_const

/-- Continuity of `sec2Rel2.funMap`. -/
theorem sec2Rel2_continuous : Continuous sec2Rel2.funMap := by
  refine continuous_pi fun _ ↦ ?_
  exact (((continuous_bbox_coord (P := sec2Inner 1) (2 : Fin 3)).pow 2).mul
    ((continuous_bbox_coord (P := sec2Inner 1) (0 : Fin 3)).pow 3)).sub
    ((continuous_bbox_coord (P := sec2Inner 1) (1 : Fin 3)).pow 5)

/-- Continuity of `sec2Rel3.funMap`. -/
theorem sec2Rel3_continuous : Continuous sec2Rel3.funMap := by
  refine continuous_pi fun _ ↦ ?_
  exact (Real.continuous_cos.comp ((continuous_bbox_coord (P := sec2Inner 2) (0 : Fin 4)).add
    ((continuous_bbox_coord (P := sec2Inner 2) (3 : Fin 4)).mul
      (continuous_bbox_coord (P := sec2Inner 2) (2 : Fin 4))))).sub
    ((continuous_bbox_coord (P := sec2Inner 2) (1 : Fin 4)).pow 2)

/-- Every inner pack of `sec2Diagram` has a nonempty bounding box. -/
theorem sec2Inner_isNonemptyBox : ∀ i : Fin 3, (sec2Inner i).IsNonemptyBox := fun i q ↦ by
  have h : ∀ ℓ : Fin 6, sec2Lo ℓ < sec2Hi ℓ := fun ℓ ↦ by fin_cases ℓ <;> norm_num
  exact h (sec2PortMap i q)

/-- Outer port map of `sec2Diagram` is injective. -/
theorem sec2Diagram_mapOuter_injective : Function.Injective sec2Diagram.mapOuter := by
  intro (a : Fin 2) (b : Fin 2) h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- The outer entry set `Entr(P')` in Section 2.1 has `50 × 80 = 4000` entries. -/
theorem sec2Outer_card_entr : Fintype.card sec2Outer.Entr = 4000 := by
  rw [Fintype.card_pi, Fin.prod_univ_two]; norm_num

end Section2Exemplar

section ThreefoldDiagram

/-- Inner port assignment mapping `P_1 = {x,y}`, `P_2 = {u,v,w,y}`, `P_3 = {u,y,z}` to
`(ℓ_u, ℓ_v, ℓ_w, ℓ_x, ℓ_y, ℓ_z)` (`\label{ex:threefold}`). -/
@[expose, reducible] def threefoldPortMap (i : Fin 3) :
    Fin (match i with | 0 => 2 | 1 => 4 | 2 => 3) → Fin 6 :=
  match i with
  | 0 => fun q ↦ match q with | 0 => 3 | 1 => 4
  | 1 => fun q ↦ match q with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4
  | 2 => fun q ↦ match q with | 0 => 0 | 1 => 4 | 2 => 5

/-- Inner packs `P_1 = {x,y}`, `P_2 = {u,v,w,y}`, `P_3 = {u,y,z}` on `[-1, 1)@20`
(`\label{ex:wiring_diagram}`). -/
@[expose, reducible] noncomputable def threefoldInner (i : Fin 3) : Pack where
  Port := Fin (match i with | 0 => 2 | 1 => 4 | 2 => 3)
  lo _ := -1
  hi _ := 1
  lo_le_hi _ := by norm_num
  res _ := 20
  two_le_res _ := by decide

/-- Outer pack `P' = {x, v, z}` on `[-1, 1)@20` (`\label{ex:wiring_diagram}`). -/
@[expose, reducible] noncomputable def threefoldOuter : Pack where
  Port := Fin 3
  lo _ := -1
  hi _ := 1
  lo_le_hi _ := by norm_num
  res _ := 20
  two_le_res _ := by decide

/-- Threefold wiring diagram `\label{ex:threefold}` with 6 links
`(ℓ_u, ℓ_v, ℓ_w, ℓ_x, ℓ_y, ℓ_z)` indexed by `Fin 6`. -/
@[expose, reducible] noncomputable def threefoldDiagram :
    WiringDiagram threefoldInner threefoldOuter where
  Link := Fin 6
  mapInner i q := threefoldPortMap i q
  mapOuter q := match q with | 0 => 3 | 1 => 1 | 2 => 5
  surj_inner ℓ := by
    fin_cases ℓ; exacts [⟨⟨1, (0 : Fin 4)⟩, rfl⟩, ⟨⟨1, (1 : Fin 4)⟩, rfl⟩,
      ⟨⟨1, (2 : Fin 4)⟩, rfl⟩, ⟨⟨0, (0 : Fin 2)⟩, rfl⟩, ⟨⟨0, (1 : Fin 2)⟩, rfl⟩,
      ⟨⟨2, (2 : Fin 3)⟩, rfl⟩]
  linkLo _ := -1
  linkHi _ := 1
  linkRes _ := 20
  linkLo_inner _ _ := rfl
  linkLo_outer _ := rfl
  linkHi_inner _ _ := rfl
  linkHi_outer _ := rfl
  linkRes_inner _ _ := rfl
  linkRes_outer _ := rfl

/-- Example at L454: `Entr(P_3)` has `20^3 = 8000` elements. -/
theorem threefold_card_entr_P3 : Fintype.card (threefoldInner 2).Entr = 8000 := by
  rw [Fintype.card_pi, Fin.prod_univ_three]; norm_num

/-- Example at L490: `Entr(Λ)` has `20^6` elements. -/
theorem threefold_card_linkEntr :
    Fintype.card threefoldDiagram.linkPack.Entr = 20 ^ 6 := by
  rw [Pack.card_entr threefoldDiagram.linkPack]
  have hprod :
      (@Finset.univ threefoldDiagram.linkPack.Port threefoldDiagram.linkPack.instFintypePort).prod
          threefoldDiagram.linkPack.res =
        (@Finset.univ threefoldDiagram.linkPack.Port
          threefoldDiagram.linkPack.instFintypePort).prod (fun _ ↦ (20 : ℕ)) :=
    Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
  exact congrArg (20 ^ ·) (Nat.card_fin 6)

/-- In the hypergraph `threefoldDiagram.toMultiHypergraph`, the 3-way link `ℓ_y = 4` is incident
to all three inner packs. -/
theorem threefold_y_inc_all_inner :
    ∀ i : Fin 3, some i ∈ threefoldDiagram.toMultiHypergraph.inc 4 := by
  classical
  let _ : Fintype (Fin 3) := Fintype.ofFinite (Fin 3)
  intro i
  match i with
  | 0 => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(1 : Fin 2), rfl⟩⟩
  | 1 => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(3 : Fin 4), rfl⟩⟩
  | 2 => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(1 : Fin 3), rfl⟩⟩

/-- Outer port map of `threefoldDiagram` is injective. -/
theorem threefold_mapOuter_injective : Function.Injective threefoldDiagram.mapOuter := by
  intro (a : Fin 3) (b : Fin 3) h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

end ThreefoldDiagram

section ThreeMatrixSpeedup

/-- Wiring diagram for multiplying three `n × n` matrices `M, N, P` (`L750`) with 4 links
`i, j, k, l` of resolution `n`. -/
@[expose, reducible] def threeMatDiagram (lo hi : ℝ) (hle : lo ≤ hi) (n : ℕ) (hn : 2 ≤ n) :
    WiringDiagram
      (fun _ : Fin 3 ↦ WiringDiagram.matPack lo hi hle n n hn hn)
      (WiringDiagram.matPack lo hi hle n n hn hn) where
  Link := Fin 4
  mapInner i := match i with
    | 0 => fun q : Fin 2 ↦ match q with | 0 => 0 | 1 => 1
    | 1 => fun q : Fin 2 ↦ match q with | 0 => 1 | 1 => 2
    | 2 => fun q : Fin 2 ↦ match q with | 0 => 2 | 1 => 3
  mapOuter := fun q : Fin 2 ↦ match q with | 0 => 0 | 1 => 3
  surj_inner ℓ := by
    fin_cases ℓ; exacts [⟨⟨0, (0 : Fin 2)⟩, rfl⟩, ⟨⟨0, (1 : Fin 2)⟩, rfl⟩,
      ⟨⟨1, (1 : Fin 2)⟩, rfl⟩, ⟨⟨2, (1 : Fin 2)⟩, rfl⟩]
  linkLo _ := lo
  linkHi _ := hi
  linkRes _ := n
  linkLo_inner _ _ := rfl
  linkLo_outer _ := rfl
  linkHi_inner _ _ := rfl
  linkHi_outer _ := rfl
  linkRes_inner _ := fun (q : Fin 2) ↦ by fin_cases q <;> rfl
  linkRes_outer := fun (q : Fin 2) ↦ by fin_cases q <;> rfl

/-- Unclustered naive cost of multiplying three `n × n` matrices via `threeMatDiagram` is `n^4`
(`L750`). -/
theorem threeMat_naiveCost (lo hi : ℝ) (hle : lo ≤ hi) (n : ℕ) (hn : 2 ≤ n) :
    (threeMatDiagram lo hi hle n hn).naiveCost = n ^ 4 := by
  rw [WiringDiagram.naiveCost_def,
    (threeMatDiagram lo hi hle n hn).linkCost_const (r₀ := n) (fun _ _ ↦ rfl),
    @Finset.card_univ _ (threeMatDiagram lo hi hle n hn).instFintypeLink,
    @Fintype.card_eq_nat_card _ (threeMatDiagram lo hi hle n hn).instFintypeLink]
  exact congrArg (n ^ ·) (Nat.card_fin 4)

private theorem threeMat_interiorLinks (lo hi : ℝ) (hle : lo ≤ hi) (n : ℕ) (hn : 2 ≤ n) :
    (threeMatDiagram lo hi hle n hn).interiorLinks {0, 1} = ({0, 1, 2} : Finset (Fin 4)) := by
  ext (ℓ : Fin 4); rw [WiringDiagram.mem_interiorLinks_iff]; fin_cases ℓ
  · exact iff_of_true ⟨(0 : Fin 3), by decide, (0 : Fin 2), rfl⟩ (by simp)
  · exact iff_of_true ⟨(0 : Fin 3), by decide, (1 : Fin 2), rfl⟩ (by simp)
  · exact iff_of_true ⟨(1 : Fin 3), by decide, (1 : Fin 2), rfl⟩ (by simp)
  · refine iff_of_false ?_ (by simp)
    rintro ⟨i, hi, (p : Fin 2), hp⟩; fin_cases i <;> fin_cases p <;> simp_all

private theorem threeMat_exteriorLinks (lo hi : ℝ) (hle : lo ≤ hi) (n : ℕ) (hn : 2 ≤ n) :
    (threeMatDiagram lo hi hle n hn).exteriorLinks {0, 1} = ({0, 2, 3} : Finset (Fin 4)) := by
  ext (ℓ : Fin 4); rw [WiringDiagram.mem_exteriorLinks_iff]; fin_cases ℓ
  · exact iff_of_true (Or.inr ⟨(0 : Fin 2), rfl⟩) (by simp)
  · refine iff_of_false ?_ (by simp)
    rintro (⟨i, hi, (p : Fin 2), hp⟩ | ⟨(p : Fin 2), hp⟩)
    · fin_cases i
      · exact hi (by simp)
      · exact hi (by simp)
      · fin_cases p <;> exact absurd hp (by simp)
    · fin_cases p <;> exact absurd hp (by simp)
  · exact iff_of_true (Or.inl ⟨(2 : Fin 3), by decide, (0 : Fin 2), rfl⟩) (by simp)
  · exact iff_of_true (Or.inl ⟨(2 : Fin 3), by decide, (1 : Fin 2), rfl⟩) (by simp)

/-- Clustering `C = {0, 1}` (`(MN)P`) reduces total naive cost to `2 * n^3` (`L750`). -/
theorem threeMat_clusteredCost (lo hi : ℝ) (hle : lo ≤ hi) (n : ℕ) (hn : 2 ≤ n) :
    ((threeMatDiagram lo hi hle n hn).interiorDiagram {0, 1}).naiveCost +
      ((threeMatDiagram lo hi hle n hn).exteriorDiagram {0, 1}).naiveCost = 2 * n ^ 3 := by
  rw [WiringDiagram.naiveCost_interiorDiagram, WiringDiagram.naiveCost_exteriorDiagram,
    (threeMatDiagram lo hi hle n hn).linkCost_const (r₀ := n) (fun _ _ ↦ rfl),
    (threeMatDiagram lo hi hle n hn).linkCost_const (r₀ := n) (fun _ _ ↦ rfl),
    threeMat_interiorLinks, threeMat_exteriorLinks]
  have hc1 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  have hc2 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  rw [hc1, hc2]; ring

/-- Cluster `{0, 1}` (`(MN)P`) is nontrivial in `threeMatDiagram`. -/
theorem threeMat_isNontrivialCluster (lo hi : ℝ) (hle : lo ≤ hi) (n : ℕ) (hn : 2 ≤ n) :
    (threeMatDiagram lo hi hle n hn).IsNontrivialCluster {0, 1} := by
  rw [WiringDiagram.isNontrivialCluster_iff_nonempty]
  refine ⟨⟨1, ?_⟩, ⟨3, ?_⟩⟩
  · rw [WiringDiagram.mem_properlyInternalLinks_iff, threeMat_interiorLinks,
      threeMat_exteriorLinks]
    simp
  · rw [WiringDiagram.mem_properlyExternalLinks_iff, threeMat_exteriorLinks,
      threeMat_interiorLinks]
    simp

/-- Clustered cost `2 * n^3` never exceeds unclustered cost `n^4` for `2 ≤ n`. -/
theorem threeMat_clusteredCost_le {n : ℕ} (hn : 2 ≤ n) : 2 * n ^ 3 ≤ n ^ 4 := by
  have hmul : 2 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) hn
  linarith [show n * n ^ 3 = n ^ 4 by ring]

/-- Clustered cost `2 * n^3` is strictly smaller than unclustered cost `n^4` for `3 ≤ n`. -/
theorem threeMat_clusteredCost_lt {n : ℕ} (hn : 3 ≤ n) : 2 * n ^ 3 < n ^ 4 := by
  have hpos : 0 < n ^ 3 := pow_pos (by omega) 3
  nlinarith

end ThreeMatrixSpeedup

end Papers.arxiv_1609_00061
