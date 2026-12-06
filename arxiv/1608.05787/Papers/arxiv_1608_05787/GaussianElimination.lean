module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sewon Park, Franz Brauße, Pieter Collins,
   SunYoung Kim, Michal Konečný, Gyesik Lee, Norbert Müller, Eike Neumann, Norbert Preining,
   Martin Ziegler, "Semantics, Specification Logic, and Hoare Logic of Exact Real Computation",
   arXiv:1608.05787 (v10), https://arxiv.org/abs/1608.05787, DOI:
   https://doi.org/10.46298/lmcs-20(2:17)2024. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05787.PivotProgram

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Determinant via Full-Pivoting Gaussian Elimination (`Section 5.2.5`, Algorithm 8 `Det_d`)

Formalizes Algorithm 8 (`Det_d`, Figure `fig:Det`, Equation `eqn:Det2`, `lmcs_final.tex` lines
1989–2047) in `ERC(∅, {Pivot_d})`, computing `det(A)` on invertible matrices `A ∈ GL(ℝ^d)` via
full-pivoting Gaussian elimination (`detProg_realizes`), with concrete `2 × 2` witness
`detProg_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 5. Algorithm 8 (`Det_d`, Figure `fig:Det`, Equation `eqn:Det2`) -/

section DetProgram

/-- **Equation (`eqn:Det2`)** (`lmcs_final.tex` lines 1919–1925): partial determinant restricted to
invertible matrices `GL(ℝ^d)`. -/
noncomputable def detSpec (d : ℕ+) (a : Fin (matDim d).val → ℝ) : Flat ℝ :=
  if (arrToMat d a).det ≠ 0 then .val (arrToMat d a).det else .bot

/-- Extension signature `ERC(∅, {Pivot_d})` for `Det_d` (`lmcs_final.tex` line 1989). -/
def detSig (d : ℕ+) : ExtSig :=
  ExtSig.empty.addG [.realArr (matDim d), .int]

/-- Standard interpretation of `ERC(∅, {Pivot_d})` via `pivotProg d`. -/
noncomputable def detInterp (d : ℕ+) : ExtInterp (detSig d) :=
  ExtInterp.empty.extendByIntProg (pivotProg d) (pivotProg_wellTyped d)

/-- Typing context of `detProg d`:
`(p=0, A=1, i=2, j=3, k=4, pi=5, pj=6, det=7, idx=8, tmp=9)`. -/
abbrev detCtx (d : ℕ+) : Ctx :=
  [(0, .int), (1, .realArr (matDim d)), (2, .int), (3, .int), (4, .int),
   (5, .int), (6, .int), (7, .real), (8, .int), (9, .real)]

/-- In-place entry swap `swap(A[ti1, tj1], A[ti2, tj2])` using scratch variable `tmp = 9`. -/
def swapMatEntryCmd (d : ℕ+) (ti1 tj1 ti2 tj2 : Term (detSig d)) : Cmd (detSig d) :=
  .seq (.assign 9 (matGetTerm d 1 ti1 tj1)) <|
  .seq (matSetCmd d 1 ti1 tj1 (matGetTerm d 1 ti2 tj2))
    (matSetCmd d 1 ti2 tj2 (.var 9))

/-- **Algorithm 8 (`Det_d`, Figure `fig:Det`)**: `ERC(∅, {Pivot_d})` real program computing `det(A)`
on `GL(ℝ^d)` via full-pivoting Gaussian elimination (`lmcs_final.tex` lines 1995–2037). -/
def detProg (d : ℕ+) : RealProgram (detSig d) where
  precVar := 0
  inputs := [(1, .realArr (matDim d))]
  body :=
    .seq (.letDecl 2 .int (.intLit 0)) <|
    .seq (.letDecl 3 .int (.intLit 0)) <|
    .seq (.letDecl 4 .int (.intLit 0)) <|
    .seq (.letDecl 5 .int (.intLit 0)) <|
    .seq (.letDecl 6 .int (.intLit 0)) <|
    .seq (.letDecl 7 .real termOne) <|
    .seq (.letDecl 8 .int (.intLit 0)) <|
    .seq (.letDecl 9 .real (Term.intReal 0)) <|
    .seq
      (forLoop 4 (.intLit 0) (.intLit ((d.val : ℤ) - 2))
        (.seq (.assign 8 (.callG ⟨0, Nat.zero_lt_one⟩ [.var 1, .var 4])) <|
         .seq (divModConstCmd d 8 5 6) <|
         .seq (.assign 7 (.binOp .realMul (.var 7) (matGetTerm d 1 (.var 5) (.var 6)))) <|
         .seq (forLoop 3 (.intLit 0) (.intLit ((d.val : ℤ) - 1))
                (swapMatEntryCmd d (.var 4) (.var 3) (.var 5) (.var 3))) <|
         .seq (Cmd.ifThen (.unOp .kneg (.binOp .intEq (.var 4) (.var 5)))
                (.assign 7 (.unOp .neg (.var 7)))) <|
         .seq (forLoop 2 (.intLit 0) (.intLit ((d.val : ℤ) - 1))
                (swapMatEntryCmd d (.var 2) (.var 4) (.var 2) (.var 6))) <|
         .seq (Cmd.ifThen (.unOp .kneg (.binOp .intEq (.var 4) (.var 6)))
                (.assign 7 (.unOp .neg (.var 7)))) <|
         .seq (forLoop 3 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
                (.seq (matSetCmd d 1 (.var 4) (.var 3)
                        ((matGetTerm d 1 (.var 4) (.var 3)).div
                          (matGetTerm d 1 (.var 4) (.var 4))))
                  (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
                    (matSetCmd d 1 (.var 2) (.var 3)
                      ((matGetTerm d 1 (.var 2) (.var 3)).sub
                        (.binOp .realMul (matGetTerm d 1 (.var 2) (.var 4))
                          (matGetTerm d 1 (.var 4) (.var 3)))))))) <|
         .seq (matSetCmd d 1 (.var 4) (.var 4) termOne)
           (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
             (matSetCmd d 1 (.var 2) (.var 4) (Term.intReal 0)))))
      (.assign 7 (.binOp .realMul (.var 7)
        (matGetTerm d 1 (.intLit ((d.val : ℤ) - 1)) (.intLit ((d.val : ℤ) - 1)))))
  ret := .var 7

private lemma evalTerm_kneg {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t : Term sig}
    (ht : HasType Γ t .kleene) {σ : State Γ} {b : Kleene}
    (et : evalTerm I t ht σ = PlotkinFlat.pure b) :
    evalTerm I (.unOp .kneg t) (.unOp .kneg ht) σ = PlotkinFlat.pure (Kleene.kneg b) := by
  rw [evalTerm_unOp I .kneg ht σ, et, PlotkinFlat.ext_pure]; rfl

private lemma hasType_callPivot {d : ℕ+} {Γ : Ctx} {u v : Term (detSig d)}
    (hu : HasType Γ u (.realArr (matDim d))) (hv : HasType Γ v .int) :
    HasType Γ (.callG ⟨0, Nat.zero_lt_one⟩ [u, v]) .int :=
  .callG (by rfl) (fun | ⟨0, _⟩ => hu | ⟨1, _⟩ => hv)

private lemma swapMatEntryCmd_wf (d : ℕ+) {ti1 tj1 ti2 tj2 : Term (detSig d)}
    (hi1 : HasType (detCtx d) ti1 .int) (hj1 : HasType (detCtx d) tj1 .int)
    (hi2 : HasType (detCtx d) ti2 .int) (hj2 : HasType (detCtx d) tj2 .int) :
    CmdWellFormed (detCtx d) (swapMatEntryCmd d ti1 tj1 ti2 tj2) (detCtx d) :=
  .seq (.assign (hasType_matGetTerm d rfl hi1 hj1) rfl) <|
  .seq (matSetCmd_wellFormed d rfl hi1 hj1 (hasType_matGetTerm d rfl hi2 hj2))
    (matSetCmd_wellFormed d rfl hi2 hj2 (.var rfl))

private lemma detOuterLoop_wf (d : ℕ+) :
    CmdWellFormed (detCtx d)
      (forLoop 4 (.intLit 0) (.intLit ((d.val : ℤ) - 2))
        (.seq (.assign 8 (.callG ⟨0, Nat.zero_lt_one⟩ [.var 1, .var 4])) <|
         .seq (divModConstCmd d 8 5 6) <|
         .seq (.assign 7 (.binOp .realMul (.var 7) (matGetTerm d 1 (.var 5) (.var 6)))) <|
         .seq (forLoop 3 (.intLit 0) (.intLit ((d.val : ℤ) - 1))
                (swapMatEntryCmd d (.var 4) (.var 3) (.var 5) (.var 3))) <|
         .seq (Cmd.ifThen (.unOp .kneg (.binOp .intEq (.var 4) (.var 5)))
                (.assign 7 (.unOp .neg (.var 7)))) <|
         .seq (forLoop 2 (.intLit 0) (.intLit ((d.val : ℤ) - 1))
                (swapMatEntryCmd d (.var 2) (.var 4) (.var 2) (.var 6))) <|
         .seq (Cmd.ifThen (.unOp .kneg (.binOp .intEq (.var 4) (.var 6)))
                (.assign 7 (.unOp .neg (.var 7)))) <|
         .seq (forLoop 3 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
                (.seq (matSetCmd d 1 (.var 4) (.var 3)
                        ((matGetTerm d 1 (.var 4) (.var 3)).div
                          (matGetTerm d 1 (.var 4) (.var 4))))
                  (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
                    (matSetCmd d 1 (.var 2) (.var 3)
                      ((matGetTerm d 1 (.var 2) (.var 3)).sub
                        (.binOp .realMul (matGetTerm d 1 (.var 2) (.var 4))
                          (matGetTerm d 1 (.var 4) (.var 3)))))))) <|
         .seq (matSetCmd d 1 (.var 4) (.var 4) termOne)
           (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
             (matSetCmd d 1 (.var 2) (.var 4) (Term.intReal 0))))) (detCtx d) :=
  forLoop_wellFormed rfl (.intLit 0) (.intLit _) <|
    .seq (.assign (hasType_callPivot (.var rfl) (.var rfl)) rfl) <|
    .seq (divModConstCmd_wellFormed d rfl rfl rfl) <|
    .seq (.assign (.binOp .realMul (.var rfl)
      (hasType_matGetTerm d rfl (.var rfl) (.var rfl))) rfl) <|
    .seq (forLoop_wellFormed rfl (.intLit 0) (.intLit _)
      (swapMatEntryCmd_wf d (.var rfl) (.var rfl)
        (.var rfl) (.var rfl))) <|
    .seq (.ite (.unOp .kneg (.binOp .intEq (.var rfl) (.var rfl)))
      (.assign (.unOp .negReal (.var rfl)) rfl) (.skip _)) <|
    .seq (forLoop_wellFormed rfl (.intLit 0) (.intLit _)
      (swapMatEntryCmd_wf d (.var rfl) (.var rfl)
        (.var rfl) (.var rfl))) <|
    .seq (.ite (.unOp .kneg (.binOp .intEq (.var rfl) (.var rfl)))
      (.assign (.unOp .negReal (.var rfl)) rfl) (.skip _)) <|
    .seq (forLoop_wellFormed rfl (.binOp .addInt (.var rfl) (.intLit 1)) (.intLit _)
      (.seq (matSetCmd_wellFormed d rfl (.var rfl) (.var rfl)
        (HasType.div_real (hasType_matGetTerm d rfl (.var rfl) (.var rfl))
          (hasType_matGetTerm d rfl (.var rfl) (.var rfl))))
        (forLoop_wellFormed rfl (.binOp .addInt (.var rfl) (.intLit 1)) (.intLit _)
          (matSetCmd_wellFormed d rfl (.var rfl) (.var rfl)
            (HasType.sub_real
              (hasType_matGetTerm d rfl (.var rfl) (.var rfl))
              (.binOp .realMul
                (hasType_matGetTerm d rfl (.var rfl) (.var rfl))
                (hasType_matGetTerm d rfl (.var rfl) (.var rfl)))))))) <|
    .seq (matSetCmd_wellFormed d rfl (.var rfl) (.var rfl)
      (hasType_termOne _))
      (forLoop_wellFormed rfl (.binOp .addInt (.var rfl) (.intLit 1)) (.intLit _)
        (matSetCmd_wellFormed d rfl (.var rfl) (.var rfl)
          (HasType.intReal _ 0)))

theorem detProg_wellTyped (d : ℕ+) : (detProg d).WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, detProg], detCtx d, ?_, .var rfl⟩
  exact .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (hasType_termOne _)) <|
    .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (HasType.intReal _ 0)) <|
    .seq (detOuterLoop_wf d)
      (.assign (.binOp .realMul (.var rfl)
        (hasType_matGetTerm d rfl (.intLit _) (.intLit _))) rfl)

private lemma evalCmd_swapMatEntryCmd (d : ℕ+) {ti1 tj1 ti2 tj2 : Term (detSig d)}
    (hi1 : HasType (detCtx d) ti1 .int) (hj1 : HasType (detCtx d) tj1 .int)
    (hi2 : HasType (detCtx d) ti2 .int) (hj2 : HasType (detCtx d) tj2 .int)
    {σ : State (detCtx d)} {i1 j1 i2 j2 : Fin d.val}
    (_ei1 : ∀ a' r', evalTerm (detInterp d) ti1 hi1
      ((σ.setVar (rfl : (detCtx d).lookup 9 = some .real) r').setVar
        (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))) a') =
      PlotkinFlat.pure (i1.val : ℤ))
    (_ej1 : ∀ a' r', evalTerm (detInterp d) tj1 hj1
      ((σ.setVar (rfl : (detCtx d).lookup 9 = some .real) r').setVar
        (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))) a') =
      PlotkinFlat.pure (j1.val : ℤ))
    (ei2 : ∀ a' r', evalTerm (detInterp d) ti2 hi2
      ((σ.setVar (rfl : (detCtx d).lookup 9 = some .real) r').setVar
        (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))) a') =
      PlotkinFlat.pure (i2.val : ℤ))
    (ej2 : ∀ a' r', evalTerm (detInterp d) tj2 hj2
      ((σ.setVar (rfl : (detCtx d).lookup 9 = some .real) r').setVar
        (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))) a') =
      PlotkinFlat.pure (j2.val : ℤ))
    (ei1_0 : evalTerm (detInterp d) ti1 hi1 σ = PlotkinFlat.pure (i1.val : ℤ))
    (ej1_0 : evalTerm (detInterp d) tj1 hj1 σ = PlotkinFlat.pure (j1.val : ℤ))
    (ei2_1 : evalTerm (detInterp d) ti2 hi2
      (σ.setVar (rfl : (detCtx d).lookup 9 = some .real)
        (arrToMat d (σ.getVar (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))))
          i1 j1)) = PlotkinFlat.pure (i2.val : ℤ))
    (ej2_1 : evalTerm (detInterp d) tj2 hj2
      (σ.setVar (rfl : (detCtx d).lookup 9 = some .real)
        (arrToMat d (σ.getVar (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))))
          i1 j1)) = PlotkinFlat.pure (j2.val : ℤ))
    (ei1_1 : evalTerm (detInterp d) ti1 hi1
      (σ.setVar (rfl : (detCtx d).lookup 9 = some .real)
        (arrToMat d (σ.getVar (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))))
          i1 j1)) = PlotkinFlat.pure (i1.val : ℤ))
    (ej1_1 : evalTerm (detInterp d) tj1 hj1
      (σ.setVar (rfl : (detCtx d).lookup 9 = some .real)
        (arrToMat d (σ.getVar (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))))
          i1 j1)) = PlotkinFlat.pure (j1.val : ℤ)) :
    let hlA : (detCtx d).lookup 1 = some (.realArr (matDim d)) := rfl
    let hlt : (detCtx d).lookup 9 = some .real := rfl
    let a := σ.getVar hlA
    let v1 := arrToMat d a i1 j1
    let v2 := arrToMat d a i2 j2
    let a' := Function.update (Function.update a (matLinIdx d i1 j1) v2) (matLinIdx d i2 j2) v1
    evalCmd (detInterp d) (swapMatEntryCmd d ti1 tj1 ti2 tj2)
      (swapMatEntryCmd_wf d hi1 hj1 hi2 hj2) σ =
      PlotkinFlat.pure ((σ.setVar hlt v1).setVar hlA a') := by
  intro hlA hlt a v1 v2 a'
  have hs1 : evalCmd (detInterp d) (.assign 9 (matGetTerm d 1 ti1 tj1))
      (.assign (hasType_matGetTerm d hlA hi1 hj1) hlt) σ =
      PlotkinFlat.pure (σ.setVar hlt v1) :=
    evalCmd_assign_pure (detInterp d) hlt
      (evalTerm_matGetTerm (detInterp d) d hlA hi1 hj1 ei1_0 ej1_0)
  have hga1 : (σ.setVar hlt v1).getVar hlA = a :=
    State.getVar_setVar_ne _ hlt hlA (by decide) v1
  have hs2 : evalCmd (detInterp d) (matSetCmd d 1 ti1 tj1 (matGetTerm d 1 ti2 tj2))
      (matSetCmd_wellFormed d hlA hi1 hj1 (hasType_matGetTerm d hlA hi2 hj2))
      (σ.setVar hlt v1) =
      PlotkinFlat.pure ((σ.setVar hlt v1).setVar hlA
        (Function.update a (matLinIdx d i1 j1) v2)) := by
    have h := evalCmd_matSetCmd (detInterp d) d hlA hi1 hj1
      (hasType_matGetTerm d hlA hi2 hj2) ei1_1 ej1_1
      (by have g := evalTerm_matGetTerm (detInterp d) d hlA hi2 hj2 ei2_1 ej2_1; rwa [hga1] at g)
    rwa [hga1] at h
  have hs3 : evalCmd (detInterp d) (matSetCmd d 1 ti2 tj2 (.var 9))
      (matSetCmd_wellFormed d hlA hi2 hj2 (.var hlt))
      ((σ.setVar hlt v1).setVar hlA (Function.update a (matLinIdx d i1 j1) v2)) =
      PlotkinFlat.pure ((σ.setVar hlt v1).setVar hlA a') := by
    let a1 := Function.update a (matLinIdx d i1 j1) v2
    have h := evalCmd_matSetCmd (detInterp d) d hlA hi2 hj2 (.var hlt)
      (ei2 a1 v1) (ej2 a1 v1)
      ((evalTerm_var (detInterp d) hlt ((σ.setVar hlt v1).setVar hlA a1)).trans <|
        congrArg PlotkinFlat.pure <|
          (State.getVar_setVar_ne (σ.setVar hlt v1) hlA hlt (by decide) a1).trans
            (State.getVar_setVar_self σ hlt v1))
    refine h.trans (congrArg PlotkinFlat.pure ?_)
    have hget : ((σ.setVar hlt v1).setVar hlA a1).getVar hlA = a1 :=
      State.getVar_setVar_self (σ.setVar hlt v1) hlA a1
    have hset : ((σ.setVar hlt v1).setVar hlA a1).setVar hlA a' = (σ.setVar hlt v1).setVar hlA a' :=
      State.setVar_setVar_self (σ.setVar hlt v1) hlA a1 a'
    simpa only [hget] using hset
  exact (evalCmd_seq_pure (detInterp d) hs1).trans <|
    (evalCmd_seq_pure (detInterp d) hs2).trans hs3

/-- Helper: row-swap loop in `detProg d` swaps rows `k` and `pi` of `arrToMat d A`. -/
private lemma evalCmd_swapRowsLoop (d : ℕ+) (σ : State (detCtx d)) {fk fpi : Fin d.val}
    (hk : σ.getVar (rfl : (detCtx d).lookup 4 = some .int) = (fk.val : ℤ))
    (hpi : σ.getVar (rfl : (detCtx d).lookup 5 = some .int) = (fpi.val : ℤ)) :
    let hlA : (detCtx d).lookup 1 = some (.realArr (matDim d)) := rfl
    let hlj : (detCtx d).lookup 3 = some .int := rfl
    let hlt : (detCtx d).lookup 9 = some .real := rfl
    ∃ r_tmp : ℝ,
      evalCmd (detInterp d)
        (forLoop 3 (.intLit 0) (.intLit ((d.val : ℤ) - 1))
          (swapMatEntryCmd d (.var 4) (.var 3) (.var 5) (.var 3)))
        (forLoop_wellFormed hlj (.intLit 0) (.intLit _)
          (swapMatEntryCmd_wf d (.var rfl) (.var hlj)
            (.var rfl) (.var hlj))) σ =
        PlotkinFlat.pure
          (((σ.setVar hlt r_tmp).setVar hlA
            (matToArr d ((arrToMat d (σ.getVar hlA)).submatrix (Equiv.swap fk fpi) id))).setVar
              hlj (d.val : ℤ)) := by
  intro hlA hlj hlt
  have hlk : (detCtx d).lookup 4 = some .int := rfl
  have hlpi : (detCtx d).lookup 5 = some .int := rfl
  let A₀ := arrToMat d (σ.getVar hlA)
  let rowSwapMat (m : ℕ) : Matrix (Fin d.val) (Fin d.val) ℝ :=
    fun i j ↦ if j.val < m then A₀ (Equiv.swap fk fpi i) j else A₀ i j
  let tmpVal (m : ℕ) : ℝ :=
    if h : 0 < m ∧ m ≤ d.val then A₀ fk ⟨m - 1, by omega⟩ else σ.getVar hlt
  let st (m : ℤ) : State (detCtx d) :=
    ((σ.setVar hlt (tmpVal m.toNat)).setVar hlA (matToArr d (rowSwapMat m.toNat))).setVar hlj m
  have hmax : max (0 : ℤ) ((d.val : ℤ) - 1 + 1) = (d.val : ℤ) := by omega
  have h0 : rowSwapMat 0 = A₀ := by ext i j; simp [rowSwapMat]
  have hd : rowSwapMat d.val = A₀.submatrix (Equiv.swap fk fpi) id := by
    ext i j; simp [rowSwapMat, j.isLt]
  refine ⟨tmpVal d.val, ?_⟩
  have hloop := evalCmd_forLoop_pure (detInterp d) hlj (.intLit 0) (.intLit ((d.val : ℤ) - 1))
    (swapMatEntryCmd_wf d (.var hlk) (.var hlj) (.var hlpi) (.var hlj))
    (evalTerm_intLit (detInterp d) 0 σ) st
    (by
      dsimp only [st, tmpVal]
      simp only [Int.toNat_zero, lt_self_iff_false, false_and, ↓reduceDIte]
      rw [h0, matToArr_arrToMat, State.setVar_eq_self, State.setVar_eq_self])
    (fun m _ _ ↦ State.getVar_setVar_self _ hlj _)
    (fun m _ _ ↦ evalTerm_intLit (detInterp d) _ _)
    (fun m hm0 hmd ↦ by
      let fj : Fin d.val := ⟨m.toNat, by omega⟩
      have hfj : (fj.val : ℤ) = m := by dsimp only [fj]; omega
      have hgk : (st m).getVar hlk = (fk.val : ℤ) := by
        dsimp only [st]; rw [State.getVar_setVar_ne _ hlj hlk (by decide),
          State.getVar_setVar_ne _ hlA hlk (by decide),
          State.getVar_setVar_ne _ hlt hlk (by decide), hk]
      have hgpi : (st m).getVar hlpi = (fpi.val : ℤ) := by
        dsimp only [st]; rw [State.getVar_setVar_ne _ hlj hlpi (by decide),
          State.getVar_setVar_ne _ hlA hlpi (by decide),
          State.getVar_setVar_ne _ hlt hlpi (by decide), hpi]
      have hgj : (st m).getVar hlj = (fj.val : ℤ) := by
        rw [State.getVar_setVar_self, hfj]
      have hgA : (st m).getVar hlA = matToArr d (rowSwapMat m.toNat) := by
        dsimp only [st]; rw [State.getVar_setVar_ne _ hlj hlA (by decide), State.getVar_setVar_self]
      have hsw := evalCmd_swapMatEntryCmd d (.var hlk) (.var hlj) (.var hlpi) (.var hlj)
        (σ := st m) (i1 := fk) (j1 := fj) (i2 := fpi) (j2 := fj)
        (fun _ _ ↦ by
          rw [evalTerm_var (detInterp d) hlk, State.getVar_setVar_ne _ hlA hlk (by decide),
            State.getVar_setVar_ne _ hlt hlk (by decide), hgk])
        (fun _ _ ↦ by
          rw [evalTerm_var (detInterp d) hlj, State.getVar_setVar_ne _ hlA hlj (by decide),
            State.getVar_setVar_ne _ hlt hlj (by decide), hgj])
        (fun _ _ ↦ by
          rw [evalTerm_var (detInterp d) hlpi, State.getVar_setVar_ne _ hlA hlpi (by decide),
            State.getVar_setVar_ne _ hlt hlpi (by decide), hgpi])
        (fun _ _ ↦ by
          rw [evalTerm_var (detInterp d) hlj, State.getVar_setVar_ne _ hlA hlj (by decide),
            State.getVar_setVar_ne _ hlt hlj (by decide), hgj])
        (by rw [evalTerm_var (detInterp d) hlk, hgk])
        (by rw [evalTerm_var (detInterp d) hlj, hgj])
        (by
          rw [evalTerm_var (detInterp d) hlpi, State.getVar_setVar_ne _ hlt hlpi (by decide), hgpi])
        (by rw [evalTerm_var (detInterp d) hlj, State.getVar_setVar_ne _ hlt hlj (by decide), hgj])
        (by rw [evalTerm_var (detInterp d) hlk, State.getVar_setVar_ne _ hlt hlk (by decide), hgk])
        (by rw [evalTerm_var (detInterp d) hlj, State.getVar_setVar_ne _ hlt hlj (by decide), hgj])
      dsimp only at hsw
      refine ⟨_, hsw,
        by rw [State.getVar_setVar_ne _ hlA hlj (by decide),
          State.getVar_setVar_ne _ hlt hlj (by decide), hgj, hfj], ?_⟩
      have hv1_eq : arrToMat d ((st m).getVar hlA) fk fj = tmpVal (m + 1).toNat := by
        rw [hgA, arrToMat_matToArr]
        have hmt : (m + 1).toNat = m.toNat + 1 := by omega
        simp only [rowSwapMat, tmpVal, hmt, fj, lt_self_iff_false, ↓reduceIte,
          Nat.succ_pos, true_and, Nat.add_sub_cancel]
        split_ifs with hle
        · rfl
        · omega
      have harr_eq : Function.update
          (Function.update ((st m).getVar hlA) (matLinIdx d fk fj)
            (arrToMat d ((st m).getVar hlA) fpi fj))
          (matLinIdx d fpi fj) (arrToMat d ((st m).getVar hlA) fk fj) =
          matToArr d (rowSwapMat (m + 1).toNat) := by
        rw [← matToArr_arrToMat d (Function.update _ _ _)]
        congr 1
        rw [arrToMat_update, arrToMat_update, hgA, arrToMat_matToArr]
        ext i j
        have hmt : (m + 1).toNat = m.toNat + 1 := by omega
        simp only [rowSwapMat, hmt]
        by_cases hj : j = fj
        · subst hj
          have hlt1 : fj.val < m.toNat + 1 := by simp [fj]
          have hlt0 : ¬ fj.val < m.toNat := by simp [fj]
          simp only [hlt1, hlt0, ↓reduceIte]
          by_cases hipi : i = fpi
          · subst hipi; simp [Equiv.swap_apply_right]
          · by_cases hik : i = fk
            · subst hik; simp [hipi, Equiv.swap_apply_left]
            · simp [hipi, hik, Equiv.swap_apply_of_ne_of_ne hik hipi]
        · have hne : j.val ≠ m.toNat := fun h ↦ hj (Fin.ext h)
          have hiff : j.val < m.toNat + 1 ↔ j.val < m.toNat := by omega
          simp [hj, hiff]
      rw [harr_eq, hv1_eq]
      dsimp only [st]
      rw [State.setVar_setVar_comm _ hlj hlt (by decide),
        State.setVar_setVar_comm _ hlA hlt (by decide), State.setVar_setVar_self,
        State.setVar_setVar_comm _ hlj hlA (by decide), State.setVar_setVar_self,
        State.setVar_setVar_self])
  rw [hmax] at hloop
  simpa [st, hd] using hloop

/-- Helper: column-swap loop in `detProg d` swaps columns `k` and `pj` of `arrToMat d A`. -/
private lemma evalCmd_swapColsLoop (d : ℕ+) (σ : State (detCtx d)) {fk fpj : Fin d.val}
    (hk : σ.getVar (rfl : (detCtx d).lookup 4 = some .int) = (fk.val : ℤ))
    (hpj : σ.getVar (rfl : (detCtx d).lookup 6 = some .int) = (fpj.val : ℤ)) :
    let hlA : (detCtx d).lookup 1 = some (.realArr (matDim d)) := rfl
    let hli : (detCtx d).lookup 2 = some .int := rfl
    let hlt : (detCtx d).lookup 9 = some .real := rfl
    ∃ r_tmp : ℝ,
      evalCmd (detInterp d)
        (forLoop 2 (.intLit 0) (.intLit ((d.val : ℤ) - 1))
          (swapMatEntryCmd d (.var 2) (.var 4) (.var 2) (.var 6)))
        (forLoop_wellFormed hli (.intLit 0) (.intLit _)
          (swapMatEntryCmd_wf d (.var hli) (.var rfl)
            (.var hli) (.var rfl))) σ =
        PlotkinFlat.pure
          (((σ.setVar hlt r_tmp).setVar hlA
            (matToArr d ((arrToMat d (σ.getVar hlA)).submatrix id (Equiv.swap fk fpj)))).setVar
              hli (d.val : ℤ)) := by
  intro hlA hli hlt
  have hlk : (detCtx d).lookup 4 = some .int := rfl
  have hlpj : (detCtx d).lookup 6 = some .int := rfl
  let A₀ := arrToMat d (σ.getVar hlA)
  let colSwapMat (m : ℕ) : Matrix (Fin d.val) (Fin d.val) ℝ :=
    fun i j ↦ if i.val < m then A₀ i (Equiv.swap fk fpj j) else A₀ i j
  let tmpVal (m : ℕ) : ℝ :=
    if h : 0 < m ∧ m ≤ d.val then A₀ ⟨m - 1, by omega⟩ fk else σ.getVar hlt
  let st (m : ℤ) : State (detCtx d) :=
    ((σ.setVar hlt (tmpVal m.toNat)).setVar hlA (matToArr d (colSwapMat m.toNat))).setVar hli m
  have hmax : max (0 : ℤ) ((d.val : ℤ) - 1 + 1) = (d.val : ℤ) := by omega
  have h0 : colSwapMat 0 = A₀ := by ext i j; simp [colSwapMat]
  have hd : colSwapMat d.val = A₀.submatrix id (Equiv.swap fk fpj) := by
    ext i j; simp [colSwapMat, i.isLt]
  refine ⟨tmpVal d.val, ?_⟩
  have hloop := evalCmd_forLoop_pure (detInterp d) hli (.intLit 0) (.intLit ((d.val : ℤ) - 1))
    (swapMatEntryCmd_wf d (.var hli) (.var hlk) (.var hli) (.var hlpj))
    (evalTerm_intLit (detInterp d) 0 σ) st
    (by
      dsimp only [st, tmpVal]
      simp only [Int.toNat_zero, lt_self_iff_false, false_and, ↓reduceDIte]
      rw [h0, matToArr_arrToMat, State.setVar_eq_self, State.setVar_eq_self])
    (fun m _ _ ↦ State.getVar_setVar_self _ hli _)
    (fun m _ _ ↦ evalTerm_intLit (detInterp d) _ _)
    (fun m hm0 hmd ↦ by
      let fi : Fin d.val := ⟨m.toNat, by omega⟩
      have hfi : (fi.val : ℤ) = m := by dsimp only [fi]; omega
      have hgk : (st m).getVar hlk = (fk.val : ℤ) := by
        dsimp only [st]; rw [State.getVar_setVar_ne _ hli hlk (by decide),
          State.getVar_setVar_ne _ hlA hlk (by decide),
          State.getVar_setVar_ne _ hlt hlk (by decide), hk]
      have hgpj : (st m).getVar hlpj = (fpj.val : ℤ) := by
        dsimp only [st]; rw [State.getVar_setVar_ne _ hli hlpj (by decide),
          State.getVar_setVar_ne _ hlA hlpj (by decide),
          State.getVar_setVar_ne _ hlt hlpj (by decide), hpj]
      have hgi : (st m).getVar hli = (fi.val : ℤ) := by
        rw [State.getVar_setVar_self, hfi]
      have hgA : (st m).getVar hlA = matToArr d (colSwapMat m.toNat) := by
        dsimp only [st]; rw [State.getVar_setVar_ne _ hli hlA (by decide), State.getVar_setVar_self]
      have hsw := evalCmd_swapMatEntryCmd d (.var hli) (.var hlk) (.var hli) (.var hlpj)
        (σ := st m) (i1 := fi) (j1 := fk) (i2 := fi) (j2 := fpj)
        (fun _ _ ↦ by
          rw [evalTerm_var (detInterp d) hli, State.getVar_setVar_ne _ hlA hli (by decide),
            State.getVar_setVar_ne _ hlt hli (by decide), hgi])
        (fun _ _ ↦ by
          rw [evalTerm_var (detInterp d) hlk, State.getVar_setVar_ne _ hlA hlk (by decide),
            State.getVar_setVar_ne _ hlt hlk (by decide), hgk])
        (fun _ _ ↦ by
          rw [evalTerm_var (detInterp d) hli, State.getVar_setVar_ne _ hlA hli (by decide),
            State.getVar_setVar_ne _ hlt hli (by decide), hgi])
        (fun _ _ ↦ by
          rw [evalTerm_var (detInterp d) hlpj, State.getVar_setVar_ne _ hlA hlpj (by decide),
            State.getVar_setVar_ne _ hlt hlpj (by decide), hgpj])
        (by rw [evalTerm_var (detInterp d) hli, hgi])
        (by rw [evalTerm_var (detInterp d) hlk, hgk])
        (by rw [evalTerm_var (detInterp d) hli, State.getVar_setVar_ne _ hlt hli (by decide), hgi])
        (by
          rw [evalTerm_var (detInterp d) hlpj, State.getVar_setVar_ne _ hlt hlpj (by decide), hgpj])
        (by rw [evalTerm_var (detInterp d) hli, State.getVar_setVar_ne _ hlt hli (by decide), hgi])
        (by rw [evalTerm_var (detInterp d) hlk, State.getVar_setVar_ne _ hlt hlk (by decide), hgk])
      dsimp only at hsw
      refine ⟨_, hsw,
        by rw [State.getVar_setVar_ne _ hlA hli (by decide),
          State.getVar_setVar_ne _ hlt hli (by decide), hgi, hfi], ?_⟩
      have hv1_eq : arrToMat d ((st m).getVar hlA) fi fk = tmpVal (m + 1).toNat := by
        rw [hgA, arrToMat_matToArr]
        have hmt : (m + 1).toNat = m.toNat + 1 := by omega
        simp only [colSwapMat, tmpVal, hmt, fi, lt_self_iff_false, ↓reduceIte,
          Nat.succ_pos, true_and, Nat.add_sub_cancel]
        split_ifs with hle
        · rfl
        · omega
      have harr_eq : Function.update
          (Function.update ((st m).getVar hlA) (matLinIdx d fi fk)
            (arrToMat d ((st m).getVar hlA) fi fpj))
          (matLinIdx d fi fpj) (arrToMat d ((st m).getVar hlA) fi fk) =
          matToArr d (colSwapMat (m + 1).toNat) := by
        rw [← matToArr_arrToMat d (Function.update _ _ _)]
        congr 1
        rw [arrToMat_update, arrToMat_update, hgA, arrToMat_matToArr]
        ext i j
        have hmt : (m + 1).toNat = m.toNat + 1 := by omega
        simp only [colSwapMat, hmt]
        by_cases hi : i = fi
        · subst hi
          have hlt1 : fi.val < m.toNat + 1 := by simp [fi]
          have hlt0 : ¬ fi.val < m.toNat := by simp [fi]
          simp only [hlt1, hlt0, ↓reduceIte]
          by_cases hjpj : j = fpj
          · subst hjpj; simp [Equiv.swap_apply_right]
          · by_cases hjk : j = fk
            · subst hjk; simp [hjpj, Equiv.swap_apply_left]
            · simp [hjpj, hjk, Equiv.swap_apply_of_ne_of_ne hjk hjpj]
        · have hne : i.val ≠ m.toNat := fun h ↦ hi (Fin.ext h)
          have hiff : i.val < m.toNat + 1 ↔ i.val < m.toNat := by omega
          simp [hi, hiff]
      rw [harr_eq, hv1_eq]
      dsimp only [st]
      rw [State.setVar_setVar_comm _ hli hlt (by decide),
        State.setVar_setVar_comm _ hlA hlt (by decide), State.setVar_setVar_self,
        State.setVar_setVar_comm _ hli hlA (by decide), State.setVar_setVar_self,
        State.setVar_setVar_self])
  rw [hmax] at hloop
  simpa [st, hd] using hloop

/-- Helper: elimination + column-zeroing block (`lmcs_final.tex` lines 2023–2031) transforms
`B` into `elimStepMat B fk`. -/
private lemma evalCmd_elimBlock (d : ℕ+) (σ : State (detCtx d)) {fk : Fin d.val}
    (hk : σ.getVar (rfl : (detCtx d).lookup 4 = some .int) = (fk.val : ℤ))
    (hklast : fk.val + 1 < d.val)
    (hpiv : arrToMat d (σ.getVar (rfl : (detCtx d).lookup 1 = some (.realArr (matDim d))))
      fk fk ≠ 0) :
    let hlA : (detCtx d).lookup 1 = some (.realArr (matDim d)) := rfl
    let hli : (detCtx d).lookup 2 = some .int := rfl
    let hlj : (detCtx d).lookup 3 = some .int := rfl
    let hlk : (detCtx d).lookup 4 = some .int := rfl
    evalCmd (detInterp d)
      (.seq (forLoop 3 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
              (.seq (matSetCmd d 1 (.var 4) (.var 3)
                      ((matGetTerm d 1 (.var 4) (.var 3)).div
                        (matGetTerm d 1 (.var 4) (.var 4))))
                (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
                  (matSetCmd d 1 (.var 2) (.var 3)
                    ((matGetTerm d 1 (.var 2) (.var 3)).sub
                      (.binOp .realMul (matGetTerm d 1 (.var 2) (.var 4))
                        (matGetTerm d 1 (.var 4) (.var 3)))))))) <|
       .seq (matSetCmd d 1 (.var 4) (.var 4) termOne)
         (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
           (matSetCmd d 1 (.var 2) (.var 4) (Term.intReal 0))))
      (.seq (forLoop_wellFormed hlj (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit _)
          (.seq (matSetCmd_wellFormed d hlA (.var hlk) (.var hlj)
            (HasType.div_real (hasType_matGetTerm d hlA (.var hlk) (.var hlj))
              (hasType_matGetTerm d hlA (.var hlk) (.var hlk))))
            (forLoop_wellFormed hli (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit _)
              (matSetCmd_wellFormed d hlA (.var hli) (.var hlj)
                (HasType.sub_real (hasType_matGetTerm d hlA (.var hli) (.var hlj))
                  (.binOp .realMul (hasType_matGetTerm d hlA (.var hli) (.var hlk))
                    (hasType_matGetTerm d hlA (.var hlk) (.var hlj)))))))) <|
       .seq (matSetCmd_wellFormed d hlA (.var hlk) (.var hlk) (hasType_termOne _))
         (forLoop_wellFormed hli (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit _)
           (matSetCmd_wellFormed d hlA (.var hli) (.var hlk) (HasType.intReal _ 0)))) σ =
      PlotkinFlat.pure
        (((σ.setVar hlA (matToArr d (elimStepMat (arrToMat d (σ.getVar hlA)) fk))).setVar
          hlj (d.val : ℤ)).setVar hli (d.val : ℤ)) := by
  intro hlA hli hlj hlk
  let B := arrToMat d (σ.getVar hlA)
  have hmax : max ((fk.val : ℤ) + 1) ((d.val : ℤ) - 1 + 1) = (d.val : ℤ) := by omega
  let matJ (mJ : ℕ) : Matrix (Fin d.val) (Fin d.val) ℝ :=
    fun i j ↦
      if fk.val < j.val ∧ j.val < mJ then
        if i = fk then B fk j / B fk fk
        else if fk.val < i.val then B i j - B i fk * (B fk j / B fk fk)
        else B i j
      else B i j
  -- Part A: j-loop over k + 1 .. d - 1
  let stJ (mJ : ℤ) : State (detCtx d) :=
    if mJ = (fk.val : ℤ) + 1 then σ.setVar hlj mJ
    else ((σ.setVar hlA (matToArr d (matJ mJ.toNat))).setVar hli (d.val : ℤ)).setVar hlj mJ
  have hPartA : evalCmd (detInterp d)
      (forLoop 3 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
        (.seq (matSetCmd d 1 (.var 4) (.var 3)
                ((matGetTerm d 1 (.var 4) (.var 3)).div (matGetTerm d 1 (.var 4) (.var 4))))
          (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
            (matSetCmd d 1 (.var 2) (.var 3)
              ((matGetTerm d 1 (.var 2) (.var 3)).sub
                (.binOp .realMul (matGetTerm d 1 (.var 2) (.var 4))
                  (matGetTerm d 1 (.var 4) (.var 3))))))))
      (forLoop_wellFormed hlj (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit _)
        (.seq (matSetCmd_wellFormed d hlA (.var hlk) (.var hlj)
          (HasType.div_real (hasType_matGetTerm d hlA (.var hlk) (.var hlj))
            (hasType_matGetTerm d hlA (.var hlk) (.var hlk))))
          (forLoop_wellFormed hli (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit _)
            (matSetCmd_wellFormed d hlA (.var hli) (.var hlj)
              (HasType.sub_real (hasType_matGetTerm d hlA (.var hli) (.var hlj))
                (.binOp .realMul (hasType_matGetTerm d hlA (.var hli) (.var hlk))
                  (hasType_matGetTerm d hlA (.var hlk) (.var hlj)))))))) σ =
      PlotkinFlat.pure (((σ.setVar hlA (matToArr d (matJ d.val))).setVar
        hli (d.val : ℤ)).setVar hlj (d.val : ℤ)) := by
    have hloop := evalCmd_forLoop_pure (detInterp d) hlj
      (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
      (.seq (matSetCmd_wellFormed d hlA (.var hlk) (.var hlj)
          (HasType.div_real (hasType_matGetTerm d hlA (.var hlk) (.var hlj))
            (hasType_matGetTerm d hlA (.var hlk) (.var hlk))))
        (forLoop_wellFormed hli (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit _)
          (matSetCmd_wellFormed d hlA (.var hli) (.var hlj)
            (HasType.sub_real (hasType_matGetTerm d hlA (.var hli) (.var hlj))
              (.binOp .realMul (hasType_matGetTerm d hlA (.var hli) (.var hlk))
                (hasType_matGetTerm d hlA (.var hlk) (.var hlj)))))))
      (by
        have h := evalTerm_add_int (detInterp d) (.var hlk) (.intLit 1)
          (evalTerm_var (detInterp d) hlk σ) (evalTerm_intLit (detInterp d) 1 σ)
        rwa [hk] at h)
      stJ
      (by simp [stJ])
      (fun m _ _ ↦ by dsimp only [stJ]; split_ifs <;> exact State.getVar_setVar_self _ hlj _)
      (fun m _ _ ↦ evalTerm_intLit (detInterp d) _ _)
      (fun mJ hmJ_lo hmJ_hi ↦ by
        let fj : Fin d.val := ⟨mJ.toNat, by omega⟩
        have hfj : (fj.val : ℤ) = mJ := by dsimp only [fj]; omega
        have hgk : (stJ mJ).getVar hlk = (fk.val : ℤ) := by
          dsimp only [stJ]; split_ifs
          · rw [State.getVar_setVar_ne _ hlj hlk (by decide), hk]
          · rw [State.getVar_setVar_ne _ hlj hlk (by decide),
              State.getVar_setVar_ne _ hli hlk (by decide),
              State.getVar_setVar_ne _ hlA hlk (by decide), hk]
        have hgj : (stJ mJ).getVar hlj = (fj.val : ℤ) := by
          dsimp only [stJ]; split_ifs <;> rw [State.getVar_setVar_self, hfj]
        have hgA : (stJ mJ).getVar hlA = matToArr d (matJ mJ.toNat) := by
          dsimp only [stJ]; split_ifs with h1
          · rw [State.getVar_setVar_ne _ hlj hlA (by decide)]
            have hmt : mJ.toNat = fk.val + 1 := by omega
            have : matJ mJ.toNat = B := by
              ext i j
              simp [matJ, hmt]
            rw [this, matToArr_arrToMat]
          · rw [State.getVar_setVar_ne _ hlj hlA (by decide),
              State.getVar_setVar_ne _ hli hlA (by decide), State.getVar_setVar_self]
        have hmat_kj : arrToMat d ((stJ mJ).getVar hlA) fk fj = B fk fj := by
          rw [hgA, arrToMat_matToArr]; simp [matJ, fj]
        have hmat_kk : arrToMat d ((stJ mJ).getVar hlA) fk fk = B fk fk := by
          rw [hgA, arrToMat_matToArr]; simp [matJ]
        let matScaled : Matrix (Fin d.val) (Fin d.val) ℝ :=
          fun i j ↦ if i = fk ∧ j = fj then B fk fj / B fk fk else matJ mJ.toNat i j
        have hsc : evalCmd (detInterp d)
            (matSetCmd d 1 (.var 4) (.var 3)
              ((matGetTerm d 1 (.var 4) (.var 3)).div (matGetTerm d 1 (.var 4) (.var 4))))
            (matSetCmd_wellFormed d hlA (.var hlk) (.var hlj)
              (HasType.div_real (hasType_matGetTerm d hlA (.var hlk) (.var hlj))
                (hasType_matGetTerm d hlA (.var hlk) (.var hlk)))) (stJ mJ) =
            PlotkinFlat.pure ((stJ mJ).setVar hlA (matToArr d matScaled)) := by
          have h := evalCmd_matSetCmd (detInterp d) d hlA (.var hlk) (.var hlj)
            (HasType.div_real (hasType_matGetTerm d hlA (.var hlk) (.var hlj))
              (hasType_matGetTerm d hlA (.var hlk) (.var hlk)))
            (by rw [evalTerm_var (detInterp d) hlk, hgk])
            (by rw [evalTerm_var (detInterp d) hlj, hgj])
            (evalTerm_div_real (detInterp d) _ _
              (evalTerm_matGetTerm (detInterp d) d hlA (.var hlk) (.var hlj)
                (by rw [evalTerm_var (detInterp d) hlk, hgk])
                (by rw [evalTerm_var (detInterp d) hlj, hgj]))
              (evalTerm_matGetTerm (detInterp d) d hlA (.var hlk) (.var hlk)
                (by rw [evalTerm_var (detInterp d) hlk, hgk])
                (by rw [evalTerm_var (detInterp d) hlk, hgk]))
              (by rw [hmat_kk]; exact hpiv))
          have hupd : Function.update ((stJ mJ).getVar hlA) (matLinIdx d fk fj)
              (arrToMat d ((stJ mJ).getVar hlA) fk fj / arrToMat d ((stJ mJ).getVar hlA) fk fk) =
              matToArr d matScaled := by
            rw [← matToArr_arrToMat d (Function.update _ _ _)]
            congr 1
            rw [arrToMat_update, hmat_kj, hmat_kk, hgA, arrToMat_matToArr]
          rwa [hupd] at h
        set δs := (stJ mJ).setVar hlA (matToArr d matScaled)
        let matI (mI : ℕ) : Matrix (Fin d.val) (Fin d.val) ℝ :=
          fun i j ↦
            if j = fj ∧ fk.val < i.val ∧ i.val < mI then
              B i fj - B i fk * (B fk fj / B fk fk)
            else matScaled i j
        let stI (mI : ℤ) : State (detCtx d) :=
          (δs.setVar hlA (matToArr d (matI mI.toNat))).setVar hli mI
        have hgk_s : δs.getVar hlk = (fk.val : ℤ) := by
          dsimp only [δs]; rw [State.getVar_setVar_ne _ hlA hlk (by decide), hgk]
        have hgj_s : δs.getVar hlj = (fj.val : ℤ) := by
          dsimp only [δs]; rw [State.getVar_setVar_ne _ hlA hlj (by decide), hgj]
        have hin := evalCmd_forLoop_pure (detInterp d) hli
          (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
          (matSetCmd_wellFormed d hlA (.var hli) (.var hlj)
            (HasType.sub_real (hasType_matGetTerm d hlA (.var hli) (.var hlj))
              (.binOp .realMul (hasType_matGetTerm d hlA (.var hli) (.var hlk))
                (hasType_matGetTerm d hlA (.var hlk) (.var hlj)))))
          (by
            have h := evalTerm_add_int (detInterp d) (.var hlk) (.intLit 1)
              (evalTerm_var (detInterp d) hlk δs) (evalTerm_intLit (detInterp d) 1 δs)
            rwa [hgk_s] at h)
          stI
          (by
            dsimp only [stI]
            have h0 : matI ((fk.val : ℤ) + 1).toNat = matScaled := by
              ext i j; simp only [matI]; split_ifs with h
              · omega
              · rfl
            rw [h0]; dsimp only [δs]; rw [State.setVar_setVar_self])
          (fun m _ _ ↦ State.getVar_setVar_self _ hli _)
          (fun m _ _ ↦ evalTerm_intLit (detInterp d) _ _)
          (fun mI hmI_lo hmI_hi ↦ by
            let fi : Fin d.val := ⟨mI.toNat, by omega⟩
            have hfi : (fi.val : ℤ) = mI := by dsimp only [fi]; omega
            have hgk_i : (stI mI).getVar hlk = (fk.val : ℤ) := by
              dsimp only [stI]; rw [State.getVar_setVar_ne _ hli hlk (by decide),
                State.getVar_setVar_ne _ hlA hlk (by decide), hgk_s]
            have hgj_i : (stI mI).getVar hlj = (fj.val : ℤ) := by
              dsimp only [stI]; rw [State.getVar_setVar_ne _ hli hlj (by decide),
                State.getVar_setVar_ne _ hlA hlj (by decide), hgj_s]
            have hgi_i : (stI mI).getVar hli = (fi.val : ℤ) := by
              rw [State.getVar_setVar_self, hfi]
            have hgA_i : (stI mI).getVar hlA = matToArr d (matI mI.toNat) := by
              dsimp only [stI]
              rw [State.getVar_setVar_ne _ hli hlA (by decide), State.getVar_setVar_self]
            have hne_ik : fi ≠ fk := fun h ↦ by
              have := congrArg Fin.val h; dsimp [fi] at this; omega
            have hne_kj : fk ≠ fj := fun h ↦ by
              have := congrArg Fin.val h; dsimp [fj] at this; omega
            have hval_ij : arrToMat d ((stI mI).getVar hlA) fi fj = B fi fj := by
              rw [hgA_i, arrToMat_matToArr]
              have h1 : ¬ fi.val < mI.toNat := by simp [fi]
              have h2 : ¬ fj.val < mJ.toNat := by simp [fj]
              simp only [matI, matScaled, matJ, hne_ik, h1, h2, and_false, false_and, ↓reduceIte]
            have hval_ik : arrToMat d ((stI mI).getVar hlA) fi fk = B fi fk := by
              rw [hgA_i, arrToMat_matToArr]
              simp only [matI, matScaled, matJ, hne_ik, hne_kj, lt_self_iff_false,
                and_false, false_and, ↓reduceIte]
            have hval_kj : arrToMat d ((stI mI).getVar hlA) fk fj = B fk fj / B fk fk := by
              rw [hgA_i, arrToMat_matToArr]; simp [matI, matScaled]
            have hset := evalCmd_matSetCmd (detInterp d) d hlA (.var hli) (.var hlj)
              (HasType.sub_real (hasType_matGetTerm d hlA (.var hli) (.var hlj))
                (.binOp .realMul (hasType_matGetTerm d hlA (.var hli) (.var hlk))
                  (hasType_matGetTerm d hlA (.var hlk) (.var hlj))))
              (by rw [evalTerm_var (detInterp d) hli, hgi_i])
              (by rw [evalTerm_var (detInterp d) hlj, hgj_i])
              (evalTerm_sub_real (detInterp d) _ _
                (evalTerm_matGetTerm (detInterp d) d hlA (.var hli) (.var hlj)
                  (by rw [evalTerm_var (detInterp d) hli, hgi_i])
                  (by rw [evalTerm_var (detInterp d) hlj, hgj_i]))
                (evalTerm_mul_real (detInterp d) _ _
                  (evalTerm_matGetTerm (detInterp d) d hlA (.var hli) (.var hlk)
                    (by rw [evalTerm_var (detInterp d) hli, hgi_i])
                    (by rw [evalTerm_var (detInterp d) hlk, hgk_i]))
                  (evalTerm_matGetTerm (detInterp d) d hlA (.var hlk) (.var hlj)
                    (by rw [evalTerm_var (detInterp d) hlk, hgk_i])
                    (by rw [evalTerm_var (detInterp d) hlj, hgj_i]))))
            refine ⟨_, hset,
              by rw [State.getVar_setVar_ne _ hlA hli (by decide), hgi_i, hfi], ?_⟩
            have hupd : Function.update ((stI mI).getVar hlA) (matLinIdx d fi fj)
                (arrToMat d ((stI mI).getVar hlA) fi fj -
                  arrToMat d ((stI mI).getVar hlA) fi fk *
                  arrToMat d ((stI mI).getVar hlA) fk fj) =
                matToArr d (matI (mI + 1).toNat) := by
              rw [← matToArr_arrToMat d (Function.update _ _ _)]
              congr 1
              rw [arrToMat_update, hval_ij, hval_ik, hval_kj, hgA_i, arrToMat_matToArr]
              ext i j
              have hmt : (mI + 1).toNat = mI.toNat + 1 := by omega
              simp only [matI, hmt]
              by_cases h1 : i = fi ∧ j = fj
              · rcases h1 with ⟨rfl, rfl⟩
                have hgt : fk.val < fi.val := by dsimp [fi]; omega
                simp [fi, hgt]
              · have hiff : (j = fj ∧ fk.val < i.val ∧ i.val < mI.toNat + 1) ↔
                    (j = fj ∧ fk.val < i.val ∧ i.val < mI.toNat) := by
                  constructor
                  · rintro ⟨rfl, a, b⟩
                    have : i.val ≠ mI.toNat := fun h ↦ h1 ⟨Fin.ext h, rfl⟩
                    exact ⟨rfl, a, by omega⟩
                  · rintro ⟨rfl, a, b⟩; exact ⟨rfl, a, by omega⟩
                simp only [h1, ↓reduceIte]
                exact (if_congr hiff rfl rfl).symm
            rw [hupd]
            dsimp only [stI]
            rw [State.setVar_setVar_comm _ hli hlA (by decide),
              State.setVar_setVar_self, State.setVar_setVar_self])
        rw [hmax] at hin
        refine ⟨_, (evalCmd_seq_pure (detInterp d) hsc).trans hin,
          by dsimp only [stI]; rw [State.getVar_setVar_ne _ hli hlj (by decide),
            State.getVar_setVar_ne _ hlA hlj (by decide), hgj_s, hfj], ?_⟩
        have hmat_eq : matI d.val = matJ (mJ + 1).toNat := by
          ext i j
          have hmt : (mJ + 1).toNat = mJ.toNat + 1 := by omega
          simp only [matI, matScaled, matJ, hmt, i.isLt, and_true]
          by_cases hj : j = fj
          · subst hj
            have hlt1 : fk.val < fj.val ∧ fj.val < mJ.toNat + 1 :=
              ⟨by dsimp [fj]; omega, by simp [fj]⟩
            have hlt0 : ¬ fj.val < mJ.toNat := by simp [fj]
            simp only [hlt1, hlt0, and_false, ↓reduceIte, true_and]
            by_cases hik : i = fk
            · subst hik; simp
            · by_cases hilt : fk.val < i.val
              · simp [hik, hilt]
              · simp [hik, hilt]
          · have hne : j.val ≠ mJ.toNat := fun h ↦ hj (Fin.ext h)
            have hiff : (fk.val < j.val ∧ j.val < mJ.toNat + 1) ↔
                (fk.val < j.val ∧ j.val < mJ.toNat) := by omega
            simp only [hj, false_and, and_false, ↓reduceIte]
            exact (if_congr hiff rfl rfl).symm
        dsimp only [stI, δs, stJ]
        rw [Int.toNat_natCast, hmat_eq, State.setVar_setVar_self]
        have hne_next : mJ + 1 ≠ (fk.val : ℤ) + 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_next]
        split_ifs
        · rw [State.setVar_setVar_comm _ hlj hlA (by decide),
            State.setVar_setVar_comm _ hlj hli (by decide), State.setVar_setVar_self]
        · rw [State.setVar_setVar_comm _ hlj hlA (by decide),
            State.setVar_setVar_comm _ hli hlA (by decide), State.setVar_setVar_self,
            State.setVar_setVar_comm _ hlj hli (by decide), State.setVar_setVar_self,
            State.setVar_setVar_self])
    rw [hmax] at hloop
    have hne : (d.val : ℤ) ≠ (fk.val : ℤ) + 1 := by omega
    simpa [stJ, hne] using hloop
  -- Part B: set A[k, k] := 1
  set δA := ((σ.setVar hlA (matToArr d (matJ d.val))).setVar hli (d.val : ℤ)).setVar hlj (d.val : ℤ)
  let matOne : Matrix (Fin d.val) (Fin d.val) ℝ :=
    fun i j ↦ if i = fk ∧ j = fk then 1 else matJ d.val i j
  have hgk_A : δA.getVar hlk = (fk.val : ℤ) := by
    dsimp only [δA]; rw [State.getVar_setVar_ne _ hlj hlk (by decide),
      State.getVar_setVar_ne _ hli hlk (by decide),
      State.getVar_setVar_ne _ hlA hlk (by decide), hk]
  have hgA_A : δA.getVar hlA = matToArr d (matJ d.val) := by
    dsimp only [δA]; rw [State.getVar_setVar_ne _ hlj hlA (by decide),
      State.getVar_setVar_ne _ hli hlA (by decide), State.getVar_setVar_self]
  have hPartB : evalCmd (detInterp d) (matSetCmd d 1 (.var 4) (.var 4) termOne)
      (matSetCmd_wellFormed d hlA (.var hlk) (.var hlk) (hasType_termOne _)) δA =
      PlotkinFlat.pure (δA.setVar hlA (matToArr d matOne)) := by
    have h := evalCmd_matSetCmd (detInterp d) d hlA (.var hlk) (.var hlk) (hasType_termOne _)
      (by rw [evalTerm_var (detInterp d) hlk, hgk_A])
      (by rw [evalTerm_var (detInterp d) hlk, hgk_A])
      (evalTerm_termOne (detInterp d) δA)
    have hupd : Function.update (δA.getVar hlA) (matLinIdx d fk fk) 1 = matToArr d matOne := by
      rw [← matToArr_arrToMat d (Function.update _ _ _)]
      congr 1; rw [arrToMat_update, hgA_A, arrToMat_matToArr]
    rwa [hupd] at h
  -- Part C: zero out A[i, k] for i = k + 1 .. d - 1
  set δB := δA.setVar hlA (matToArr d matOne)
  have hgk_B : δB.getVar hlk = (fk.val : ℤ) := by
    dsimp only [δB]; rw [State.getVar_setVar_ne _ hlA hlk (by decide), hgk_A]
  let matZero (mI : ℕ) : Matrix (Fin d.val) (Fin d.val) ℝ :=
    fun i j ↦ if j = fk ∧ fk.val < i.val ∧ i.val < mI then 0 else matOne i j
  let stZ (mI : ℤ) : State (detCtx d) :=
    (δB.setVar hlA (matToArr d (matZero mI.toNat))).setVar hli mI
  have hPartC := evalCmd_forLoop_pure (detInterp d) hli
    (.binOp .addInt (.var hlk) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
    (matSetCmd_wellFormed d hlA (.var hli) (.var hlk) (HasType.intReal _ 0))
    (by
      have h := evalTerm_add_int (detInterp d) (.var hlk) (.intLit 1)
        (evalTerm_var (detInterp d) hlk δB) (evalTerm_intLit (detInterp d) 1 δB)
      rwa [hgk_B] at h)
    stZ
    (by
      dsimp only [stZ]
      have h0 : matZero ((fk.val : ℤ) + 1).toNat = matOne := by
        ext i j; simp only [matZero]; split_ifs with h
        · omega
        · rfl
      rw [h0]; dsimp only [δB]; rw [State.setVar_setVar_self])
    (fun m _ _ ↦ State.getVar_setVar_self _ hli _)
    (fun m _ _ ↦ evalTerm_intLit (detInterp d) _ _)
    (fun mI hmI_lo hmI_hi ↦ by
      let fi : Fin d.val := ⟨mI.toNat, by omega⟩
      have hfi : (fi.val : ℤ) = mI := by dsimp only [fi]; omega
      have hgk_z : (stZ mI).getVar hlk = (fk.val : ℤ) := by
        dsimp only [stZ]; rw [State.getVar_setVar_ne _ hli hlk (by decide),
          State.getVar_setVar_ne _ hlA hlk (by decide), hgk_B]
      have hgi_z : (stZ mI).getVar hli = (fi.val : ℤ) := by
        rw [State.getVar_setVar_self, hfi]
      have hgA_z : (stZ mI).getVar hlA = matToArr d (matZero mI.toNat) := by
        dsimp only [stZ]
        rw [State.getVar_setVar_ne _ hli hlA (by decide), State.getVar_setVar_self]
      have hset := evalCmd_matSetCmd (detInterp d) d hlA (.var hli) (.var hlk)
        (HasType.intReal _ 0)
        (by rw [evalTerm_var (detInterp d) hli, hgi_z])
        (by rw [evalTerm_var (detInterp d) hlk, hgk_z])
        (by simpa using evalTerm_intReal (detInterp d) 0 (stZ mI))
      refine ⟨_, hset,
        by rw [State.getVar_setVar_ne _ hlA hli (by decide), hgi_z, hfi], ?_⟩
      have hupd : Function.update ((stZ mI).getVar hlA) (matLinIdx d fi fk) 0 =
          matToArr d (matZero (mI + 1).toNat) := by
        rw [← matToArr_arrToMat d (Function.update _ _ _)]
        congr 1; rw [arrToMat_update, hgA_z, arrToMat_matToArr]
        ext i j
        have hmt : (mI + 1).toNat = mI.toNat + 1 := by omega
        simp only [matZero, hmt]
        by_cases h1 : i = fi ∧ j = fk
        · rcases h1 with ⟨rfl, rfl⟩
          have hgt : j.val < fi.val := by dsimp [fi]; omega
          simp [fi, hgt]
        · have hiff : (j = fk ∧ fk.val < i.val ∧ i.val < mI.toNat + 1) ↔
              (j = fk ∧ fk.val < i.val ∧ i.val < mI.toNat) := by
            constructor
            · rintro ⟨rfl, a, b⟩
              have : i.val ≠ mI.toNat := fun h ↦ h1 ⟨Fin.ext h, rfl⟩
              exact ⟨rfl, a, by omega⟩
            · rintro ⟨rfl, a, b⟩; exact ⟨rfl, a, by omega⟩
          simp only [h1, ↓reduceIte]
          exact (if_congr hiff rfl rfl).symm
      rw [hupd]; dsimp only [stZ]
      rw [State.setVar_setVar_comm _ hli hlA (by decide),
        State.setVar_setVar_self, State.setVar_setVar_self])
  rw [hmax] at hPartC
  have hfinal_mat : matZero d.val = elimStepMat B fk := by
    ext i j
    simp only [matZero, matOne, matJ, elimStepMat_apply, i.isLt, j.isLt, and_true]
    by_cases hik : i = fk
    · subst hik; by_cases hjk : j = i <;> simp [hjk]
    · by_cases hilt : fk.val < i.val
      · by_cases hjk : j = fk <;> simp [hik, hilt, hjk]
      · simp [hik, hilt]
  refine (evalCmd_seq_pure (detInterp d) hPartA).trans <|
    (evalCmd_seq_pure (detInterp d) hPartB).trans ?_
  rw [hPartC]
  congr 1
  dsimp only [stZ, δB, δA]
  rw [Int.toNat_natCast, hfinal_mat, State.setVar_setVar_self,
    State.setVar_setVar_comm _ hlj hlA (by decide),
    State.setVar_setVar_comm _ hli hlA (by decide), State.setVar_setVar_self,
    State.setVar_setVar_comm _ hlj hli (by decide), State.setVar_setVar_self]
  exact State.setVar_setVar_comm _ hli hlj (by decide) (d.val : ℤ) (d.val : ℤ)

/-- **Algorithm 8 correctness**: `detProg d` in `ERC(∅, {Pivot_d})` realizes `detSpec d` on all
invertible `d × d` matrices `GL(ℝ^d)` (`eqn:Det2`, `lmcs_final.tex` lines 1919–2047). -/
theorem detProg_realizes (d : ℕ+) :
    (detProg d).Realizes (detInterp d) (detProg_wellTyped d)
      (fun (args : (Fin (matDim d).val → ℝ) × Unit) ↦ detSpec d args.1) := by
  intro (args : (Fin (matDim d).val → ℝ) × Unit); dsimp only
  unfold detSpec
  split_ifs with hdet0
  · refine le_of_eq (Eq.symm (denoteRealProg_eq_val_of_step (detInterp d) (detProg d)
      (detProg_wellTyped d) args (arrToMat d args.1).det fun p ↦ ?_))
    have hbody : CmdWellFormed (((detProg d).precVar, Ty.int) :: inputCtx (detProg d).inputs)
        (detProg d).body (detCtx d) :=
      .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
      .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
      .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
      .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
      .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
      .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (hasType_termOne _)) <|
      .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (.intLit 0)) <|
      .seq (.letDecl (by simp [inputCtx_def, detProg, Ctx.dom_def]) (HasType.intReal _ 0)) <|
      .seq (detOuterLoop_wf d)
        (.assign (.binOp .realMul (.var rfl)
          (hasType_matGetTerm d rfl (.intLit _) (.intLit _))) rfl)
    have hret : HasType (detCtx d) (detProg d).ret .real := .var rfl
    rw [evalRealProgStep_eq (detInterp d) (detProg d) (detProg_wellTyped d) hbody hret (p, args)]
    let Γ0 : Ctx := ((detProg d).precVar, Ty.int) :: inputCtx (detProg d).inputs
    let Γ1 : Ctx := Γ0 ++ [(2, Ty.int)]
    let Γ2 : Ctx := Γ1 ++ [(3, Ty.int)]
    let Γ3 : Ctx := Γ2 ++ [(4, Ty.int)]
    let Γ4 : Ctx := Γ3 ++ [(5, Ty.int)]
    let Γ5 : Ctx := Γ4 ++ [(6, Ty.int)]
    let Γ6 : Ctx := Γ5 ++ [(7, Ty.real)]
    let Γ7 : Ctx := Γ6 ++ [(8, Ty.int)]
    set σ0 : State Γ0 := stateOfPrecTuple (detProg d).precVar (detProg d).inputs (p, args)
    set σ1 : State Γ1 := σ0.extend (τ := Ty.int) 2 0
    set σ2 : State Γ2 := σ1.extend (τ := Ty.int) 3 0
    set σ3 : State Γ3 := σ2.extend (τ := Ty.int) 4 0
    set σ4 : State Γ4 := σ3.extend (τ := Ty.int) 5 0
    set σ5 : State Γ5 := σ4.extend (τ := Ty.int) 6 0
    set σ6 : State Γ6 := σ5.extend (τ := Ty.real) 7 1
    set σ7 : State Γ7 := σ6.extend (τ := Ty.int) 8 0
    set δ0 : State (detCtx d) := σ7.extend (τ := Ty.real) 9 0
    have hga0 : σ0.getVar (rfl : Γ0.lookup 1 = some (.realArr (matDim d))) = args.1 := by
      rw [State.getVar_eq_at σ0 (rfl : Γ0.lookup 1 = some (.realArr (matDim d)))
        (i := ⟨1, by simp [Γ0, inputCtx_def, detProg]⟩) rfl rfl]; rfl
    have hinit : evalCmd (detInterp d) (detProg d).body hbody σ0 =
        evalCmd (detInterp d)
          (.seq _ (.assign 7 (.binOp .realMul (.var 7)
            (matGetTerm d 1 (.intLit ((d.val : ℤ) - 1)) (.intLit ((d.val : ℤ) - 1))))))
          (.seq (detOuterLoop_wf d)
            (.assign (.binOp .realMul (.var rfl)
              (hasType_matGetTerm d rfl (.intLit _) (.intLit _))) rfl)) δ0 :=
      (evalCmd_seq_pure (detInterp d)
        (evalCmd_letDecl_pure (detInterp d)
          (by simp [Γ0, inputCtx_def, detProg, Ctx.dom_def] : (2 : Var) ∉ Γ0.dom)
          (evalTerm_intLit (detInterp d) 0 σ0))).trans <|
      (evalCmd_seq_pure (detInterp d)
        (evalCmd_letDecl_pure (detInterp d)
          (by simp [Γ1, Γ0, inputCtx_def, detProg, Ctx.dom_def] : (3 : Var) ∉ Γ1.dom)
          (evalTerm_intLit (detInterp d) 0 σ1))).trans <|
      (evalCmd_seq_pure (detInterp d)
        (evalCmd_letDecl_pure (detInterp d)
          (by simp [Γ2, Γ1, Γ0, inputCtx_def, detProg, Ctx.dom_def] : (4 : Var) ∉ Γ2.dom)
          (evalTerm_intLit (detInterp d) 0 σ2))).trans <|
      (evalCmd_seq_pure (detInterp d)
        (evalCmd_letDecl_pure (detInterp d)
          (by simp [Γ3, Γ2, Γ1, Γ0, inputCtx_def, detProg, Ctx.dom_def] : (5 : Var) ∉ Γ3.dom)
          (evalTerm_intLit (detInterp d) 0 σ3))).trans <|
      (evalCmd_seq_pure (detInterp d)
        (evalCmd_letDecl_pure (detInterp d)
          (by simp [Γ4, Γ3, Γ2, Γ1, Γ0, inputCtx_def, detProg, Ctx.dom_def] : (6 : Var) ∉ Γ4.dom)
          (evalTerm_intLit (detInterp d) 0 σ4))).trans <|
      (evalCmd_seq_pure (detInterp d)
        (evalCmd_letDecl_pure (detInterp d)
          (by
            simp [Γ5, Γ4, Γ3, Γ2, Γ1, Γ0, inputCtx_def, detProg, Ctx.dom_def] :
              (7 : Var) ∉ Γ5.dom)
          (evalTerm_termOne (detInterp d) σ5))).trans <|
      (evalCmd_seq_pure (detInterp d)
        (evalCmd_letDecl_pure (detInterp d)
          (by
            simp [Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, Γ0, inputCtx_def, detProg, Ctx.dom_def] :
              (8 : Var) ∉ Γ6.dom)
          (evalTerm_intLit (detInterp d) 0 σ6))).trans <|
      evalCmd_seq_pure (detInterp d)
        (evalCmd_letDecl_pure (detInterp d)
          (by simp [Γ7, Γ6, Γ5, Γ4, Γ3, Γ2, Γ1, Γ0, inputCtx_def, detProg, Ctx.dom_def] :
            (9 : Var) ∉ Γ7.dom)
          (ht := HasType.intReal _ 0)
          (by simpa only [Int.cast_zero] using evalTerm_intReal (detInterp d) 0 σ7))
    rw [hinit]
    have hlA : (detCtx d).lookup 1 = some (.realArr (matDim d)) := rfl
    have hli : (detCtx d).lookup 2 = some .int := rfl
    have hlj : (detCtx d).lookup 3 = some .int := rfl
    have hlk : (detCtx d).lookup 4 = some .int := rfl
    have hlpi : (detCtx d).lookup 5 = some .int := rfl
    have hlpj : (detCtx d).lookup 6 = some .int := rfl
    have hldet : (detCtx d).lookup 7 = some .real := rfl
    have hlidx : (detCtx d).lookup 8 = some .int := rfl
    have hltmp : (detCtx d).lookup 9 = some .real := rfl
    have hδ0A : δ0.getVar hlA = args.1 :=
      (State.getVar_extend_left σ7 (rfl : Γ7.lookup 1 = some (.realArr (matDim d))) _).trans
      ((State.getVar_extend_left σ6 (rfl : Γ6.lookup 1 = some (.realArr (matDim d))) _).trans
      ((State.getVar_extend_left σ5 (rfl : Γ5.lookup 1 = some (.realArr (matDim d))) _).trans
      ((State.getVar_extend_left σ4 (rfl : Γ4.lookup 1 = some (.realArr (matDim d))) _).trans
      ((State.getVar_extend_left σ3 (rfl : Γ3.lookup 1 = some (.realArr (matDim d))) _).trans
      ((State.getVar_extend_left σ2 (rfl : Γ2.lookup 1 = some (.realArr (matDim d))) _).trans
      ((State.getVar_extend_left σ1 (rfl : Γ1.lookup 1 = some (.realArr (matDim d))) _).trans
      ((State.getVar_extend_left σ0 (rfl : Γ0.lookup 1 = some (.realArr (matDim d))) _).trans
        hga0)))))))
    have hδ0det : δ0.getVar hldet = (1 : ℝ) :=
      (State.getVar_extend_left σ7 (rfl : Γ7.lookup 7 = some .real) _).trans <|
      (State.getVar_extend_left σ6 (rfl : Γ6.lookup 7 = some .real) _).trans <|
      State.getVar_extend_self (x := 7) (τ := Ty.real) σ5
        (by simp [Γ5, Γ4, Γ3, Γ2, Γ1, Γ0, inputCtx_def, detProg, Ctx.dom_def]) 1
    let A₀ := arrToMat d args.1
    let Inv (m : ℤ) (δ : State (detCtx d)) : Prop :=
      IsUnitUpperOn (arrToMat d (δ.getVar hlA)) m.toNat ∧
      (δ.getVar hldet : ℝ) * (arrToMat d (δ.getVar hlA)).det = A₀.det
    have hmax : max (0 : ℤ) ((d.val : ℤ) - 2 + 1) = ((d.val - 1 : ℕ) : ℤ) := by
      have := d.pos; omega
    have houter : Flat.bot ∉ evalCmd (detInterp d) _ (detOuterLoop_wf d) δ0 ∧
        ∀ δf, Flat.val δf ∈ evalCmd (detInterp d) _ (detOuterLoop_wf d) δ0 →
          Inv ((d.val - 1 : ℕ) : ℤ) δf := by
      let tailCmd : Cmd (detSig d) :=
        .seq (divModConstCmd d 8 5 6) <|
        .seq (.assign 7 (.binOp .realMul (.var 7) (matGetTerm d 1 (.var 5) (.var 6)))) <|
        .seq (forLoop 3 (.intLit 0) (.intLit ((d.val : ℤ) - 1))
          (swapMatEntryCmd d (.var 4) (.var 3) (.var 5) (.var 3))) <|
        .seq (Cmd.ifThen (.unOp .kneg (.binOp .intEq (.var 4) (.var 5)))
          (.assign 7 (.unOp .neg (.var 7)))) <|
        .seq (forLoop 2 (.intLit 0) (.intLit ((d.val : ℤ) - 1))
          (swapMatEntryCmd d (.var 2) (.var 4) (.var 2) (.var 6))) <|
        .seq (Cmd.ifThen (.unOp .kneg (.binOp .intEq (.var 4) (.var 6)))
          (.assign 7 (.unOp .neg (.var 7)))) <|
        .seq (forLoop 3 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
          (.seq (matSetCmd d 1 (.var 4) (.var 3)
            ((matGetTerm d 1 (.var 4) (.var 3)).div (matGetTerm d 1 (.var 4) (.var 4))))
            (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
              (matSetCmd d 1 (.var 2) (.var 3)
                ((matGetTerm d 1 (.var 2) (.var 3)).sub
                  (.binOp .realMul (matGetTerm d 1 (.var 2) (.var 4))
                    (matGetTerm d 1 (.var 4) (.var 3)))))))) <|
        .seq (matSetCmd d 1 (.var 4) (.var 4) termOne)
          (forLoop 2 (.binOp .add (.var 4) (.intLit 1)) (.intLit ((d.val : ℤ) - 1))
            (matSetCmd d 1 (.var 2) (.var 4) (Term.intReal 0)))
      have htail_wf : CmdWellFormed (detCtx d) tailCmd (detCtx d) :=
        .seq (divModConstCmd_wellFormed d hlidx hlpi hlpj) <|
        .seq (.assign (.binOp .realMul (.var hldet)
          (hasType_matGetTerm d hlA (.var hlpi) (.var hlpj))) hldet) <|
        .seq (forLoop_wellFormed hlj (.intLit 0) (.intLit ((d.val : ℤ) - 1))
          (swapMatEntryCmd_wf d (.var hlk) (.var hlj) (.var hlpi) (.var hlj))) <|
        .seq (.ite (.unOp .kneg (.binOp .intEq (.var hlk) (.var hlpi)))
          (.assign (.unOp .negReal (.var hldet)) hldet) (.skip _)) <|
        .seq (forLoop_wellFormed hli (.intLit 0) (.intLit ((d.val : ℤ) - 1))
          (swapMatEntryCmd_wf d (.var hli) (.var hlk) (.var hli) (.var hlpj))) <|
        .seq (.ite (.unOp .kneg (.binOp .intEq (.var hlk) (.var hlpj)))
          (.assign (.unOp .negReal (.var hldet)) hldet) (.skip _)) <|
        .seq (forLoop_wellFormed hlj (.binOp .addInt (.var hlk) (.intLit 1))
          (.intLit ((d.val : ℤ) - 1))
          (.seq (matSetCmd_wellFormed d hlA (.var hlk) (.var hlj)
            (HasType.div_real (hasType_matGetTerm d hlA (.var hlk) (.var hlj))
              (hasType_matGetTerm d hlA (.var hlk) (.var hlk))))
            (forLoop_wellFormed hli (.binOp .addInt (.var hlk) (.intLit 1))
              (.intLit ((d.val : ℤ) - 1))
              (matSetCmd_wellFormed d hlA (.var hli) (.var hlj)
                (HasType.sub_real (hasType_matGetTerm d hlA (.var hli) (.var hlj))
                  (.binOp .realMul (hasType_matGetTerm d hlA (.var hli) (.var hlk))
                    (hasType_matGetTerm d hlA (.var hlk) (.var hlj)))))))) <|
        .seq (matSetCmd_wellFormed d hlA (.var hlk) (.var hlk) (hasType_termOne _))
          (forLoop_wellFormed hli (.binOp .addInt (.var hlk) (.intLit 1))
            (.intLit ((d.val : ℤ) - 1))
            (matSetCmd_wellFormed d hlA (.var hli) (.var hlk) (HasType.intReal _ 0)))
      have h := evalCmd_forLoop_inv (detInterp d) hlk (.intLit 0) (.intLit ((d.val : ℤ) - 2))
        (.seq (.assign (hasType_callPivot (.var hlA) (.var hlk)) hlidx) htail_wf)
        (evalTerm_intLit (detInterp d) 0 δ0)
        Inv
        ⟨by
          rw [State.getVar_setVar_ne _ hlk hlA (by decide), hδ0A]
          exact isUnitUpperOn_zero _,
         by
          rw [State.getVar_setVar_ne _ hlk hldet (by decide),
            State.getVar_setVar_ne _ hlk hlA (by decide), hδ0det, hδ0A, one_mul]⟩
        (fun _ δ _ _ ↦ evalTerm_intLit (detInterp d) _ δ)
        (fun m hm0 hmd δ ⟨hU, hdetInv⟩ hgk ↦ by
          let fk : Fin d.val := ⟨m.toNat, by omega⟩
          have hfk : (fk.val : ℤ) = m := by dsimp only [fk]; omega
          have hBdet : (arrToMat d (δ.getVar hlA)).det ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hdetInv; exact hdet0 hdetInv.symm
          have hgood := exists_lowerRight_ne_zero_of_det_ne_zero fk.isLt hU hBdet
          have hpiv_call : evalTerm (detInterp d) (.callG ⟨0, Nat.zero_lt_one⟩ [.var 1, .var 4])
              (hasType_callPivot (.var hlA) (.var hlk)) δ =
              denoteIntProg ExtInterp.empty (pivotProg d) (pivotProg_wellTyped d)
                (δ.getVar hlA, m, ()) := by
            rw [evalTerm_callG (detInterp d) (by rfl)
              (fun | ⟨0, _⟩ => (.var hlA) | ⟨1, _⟩ => (.var hlk)) δ]
            have harg : evalArgsTuple (detInterp d) [.realArr (matDim d), .int] [.var 1, .var 4]
                (by rfl) (fun | ⟨0, _⟩ => (.var hlA) | ⟨1, _⟩ => (.var hlk)) δ =
                PlotkinFlat.pure (δ.getVar hlA, m, PUnit.unit) := by
              rw [evalArgsTuple_cons, evalArgsTuple_cons, evalArgsTuple_nil]
              have eA : evalTerm (detInterp d) (.var 1) (.var hlA) δ =
                  PlotkinFlat.pure (δ.getVar hlA) := evalTerm_var (detInterp d) hlA δ
              have ek : evalTerm (detInterp d) (.var 4) (.var hlk) δ = PlotkinFlat.pure m := by
                rw [evalTerm_var (detInterp d) hlk, hgk]
              have htail : PlotkinFlat.extPair (fun v vs ↦ PlotkinFlat.pure (v, vs))
                  (evalTerm (detInterp d) (.var 4) (.var hlk) δ) (PlotkinFlat.pure PUnit.unit) =
                  PlotkinFlat.pure (m, PUnit.unit) :=
                (congrArg (fun p ↦ PlotkinFlat.extPair (fun v vs ↦ PlotkinFlat.pure (v, vs)) p
                  (PlotkinFlat.pure PUnit.unit)) ek).trans (PlotkinFlat.extPair_pure _ _ _)
              exact (congrArg₂ (PlotkinFlat.extPair fun v vs ↦ PlotkinFlat.pure (v, vs))
                eA htail).trans (PlotkinFlat.extPair_pure _ _ _)
            exact (congrArg (PlotkinFlat.ext ((detInterp d).evalG ⟨0, Nat.zero_lt_one⟩)) harg).trans
              (PlotkinFlat.ext_pure _ _)
          have hpiv_snd := denoteIntProg_pivotProg_nonempty d (δ.getVar hlA) m hm0
            (by
              obtain ⟨i, j, h1, h2, h3⟩ := hgood
              exact ⟨i, j, by omega, by omega, h3⟩)
          -- Deterministic continuation after pivot `idx = fpi + d * fpj` is chosen
          have htail : ∀ z : ℤ, Flat.val z ∈
              denoteIntProg ExtInterp.empty (pivotProg d) (pivotProg_wellTyped d)
                (δ.getVar hlA, m, ()) →
              ∃ δ', evalCmd (detInterp d) tailCmd htail_wf (δ.setVar hlidx z) =
                  PlotkinFlat.pure δ' ∧
                δ'.getVar hlk = m ∧ Inv (m + 1) (δ'.setVar hlk (m + 1)) := by
            intro z hz
            obtain ⟨fpi, fpj, hpi_ge, hpj_ge, hpiv_ne, hz_eq⟩ := hpiv_snd.2 z hz
            set δ1 := δ.setVar hlidx z
            have h1_idx : δ1.getVar hlidx = (fpi.val : ℤ) + (d.val : ℤ) * (fpj.val : ℤ) := by
              rw [State.getVar_setVar_self, hz_eq]
            have hdiv := evalCmd_divModConstCmd (detInterp d) d hlidx hlpi hlpj
              (by decide) (by decide) h1_idx
            set δ2 := (δ1.setVar hlpj (fpj.val : ℤ)).setVar hlpi (fpi.val : ℤ)
            have h2_A : δ2.getVar hlA = δ.getVar hlA := by
              dsimp only [δ2, δ1]; rw [State.getVar_setVar_ne _ hlpi hlA (by decide),
                State.getVar_setVar_ne _ hlpj hlA (by decide),
                State.getVar_setVar_ne _ hlidx hlA (by decide)]
            have h2_k : δ2.getVar hlk = (fk.val : ℤ) := by
              dsimp only [δ2, δ1]; rw [State.getVar_setVar_ne _ hlpi hlk (by decide),
                State.getVar_setVar_ne _ hlpj hlk (by decide),
                State.getVar_setVar_ne _ hlidx hlk (by decide), hgk, hfk]
            have h2_pi : δ2.getVar hlpi = (fpi.val : ℤ) := State.getVar_setVar_self _ hlpi _
            have h2_pj : δ2.getVar hlpj = (fpj.val : ℤ) := by
              dsimp only [δ2]; rw [State.getVar_setVar_ne _ hlpi hlpj (by decide),
                State.getVar_setVar_self]
            have h2_det : δ2.getVar hldet = δ.getVar hldet := by
              dsimp only [δ2, δ1]; rw [State.getVar_setVar_ne _ hlpi hldet (by decide),
                State.getVar_setVar_ne _ hlpj hldet (by decide),
                State.getVar_setVar_ne _ hlidx hldet (by decide)]
            set piv : ℝ := arrToMat d (δ.getVar hlA) fpi fpj
            have hmul : evalCmd (detInterp d)
                (.assign 7 (.binOp .realMul (.var 7) (matGetTerm d 1 (.var 5) (.var 6))))
                (.assign (.binOp .realMul (.var hldet)
                  (hasType_matGetTerm d hlA (.var hlpi) (.var hlpj))) hldet) δ2 =
                PlotkinFlat.pure (δ2.setVar hldet ((δ.getVar hldet : ℝ) * piv)) := by
              have eP := evalTerm_matGetTerm (detInterp d) d hlA (.var hlpi) (.var hlpj)
                (by rw [evalTerm_var (detInterp d) hlpi, h2_pi])
                (by rw [evalTerm_var (detInterp d) hlpj, h2_pj])
              rw [h2_A] at eP
              have h := evalCmd_assign_pure (detInterp d) hldet
                (evalTerm_mul_real (detInterp d) (.var hldet) _
                  (evalTerm_var (detInterp d) hldet δ2) eP)
              rwa [h2_det] at h
            set δ3 := δ2.setVar hldet ((δ.getVar hldet : ℝ) * piv)
            have h3_k : δ3.getVar hlk = (fk.val : ℤ) := by
              dsimp only [δ3]; rw [State.getVar_setVar_ne _ hldet hlk (by decide), h2_k]
            have h3_pi : δ3.getVar hlpi = (fpi.val : ℤ) := by
              dsimp only [δ3]; rw [State.getVar_setVar_ne _ hldet hlpi (by decide), h2_pi]
            have h3_A : δ3.getVar hlA = δ.getVar hlA := by
              dsimp only [δ3]; rw [State.getVar_setVar_ne _ hldet hlA (by decide), h2_A]
            obtain ⟨rt1, hrowSw⟩ := evalCmd_swapRowsLoop d δ3 h3_k h3_pi
            set B1 := (arrToMat d (δ.getVar hlA)).submatrix (Equiv.swap fk fpi) id
            set δ4 := ((δ3.setVar hltmp rt1).setVar hlA (matToArr d B1)).setVar hlj (d.val : ℤ)
            have hrowSw' := hrowSw
            rw [h3_A] at hrowSw'
            have h4_k : δ4.getVar hlk = (fk.val : ℤ) := by
              dsimp only [δ4]; rw [State.getVar_setVar_ne _ hlj hlk (by decide),
                State.getVar_setVar_ne _ hlA hlk (by decide),
                State.getVar_setVar_ne _ hltmp hlk (by decide), h3_k]
            have h4_pi : δ4.getVar hlpi = (fpi.val : ℤ) := by
              dsimp only [δ4]; rw [State.getVar_setVar_ne _ hlj hlpi (by decide),
                State.getVar_setVar_ne _ hlA hlpi (by decide),
                State.getVar_setVar_ne _ hltmp hlpi (by decide), h3_pi]
            have h4_pj : δ4.getVar hlpj = (fpj.val : ℤ) := by
              dsimp only [δ4, δ3]; rw [State.getVar_setVar_ne _ hlj hlpj (by decide),
                State.getVar_setVar_ne _ hlA hlpj (by decide),
                State.getVar_setVar_ne _ hltmp hlpj (by decide),
                State.getVar_setVar_ne _ hldet hlpj (by decide), h2_pj]
            have h4_det : δ4.getVar hldet = (δ.getVar hldet : ℝ) * piv := by
              dsimp only [δ4, δ3]; rw [State.getVar_setVar_ne _ hlj hldet (by decide),
                State.getVar_setVar_ne _ hlA hldet (by decide),
                State.getVar_setVar_ne _ hltmp hldet (by decide), State.getVar_setVar_self]
            have h4_A : δ4.getVar hlA = matToArr d B1 := by
              dsimp only [δ4]; rw [State.getVar_setVar_ne _ hlj hlA (by decide),
                State.getVar_setVar_self]
            set acc1 : ℝ := if fk ≠ fpi then -((δ.getVar hldet : ℝ) * piv)
              else (δ.getVar hldet : ℝ) * piv
            have hflip1 : evalCmd (detInterp d)
                (Cmd.ifThen (.unOp .kneg (.binOp .intEq (.var 4) (.var 5)))
                  (.assign 7 (.unOp .neg (.var 7))))
                (.ite (.unOp .kneg (.binOp .intEq (.var hlk) (.var hlpi)))
                  (.assign (.unOp .negReal (.var hldet)) hldet) (.skip _)) δ4 =
                PlotkinFlat.pure (δ4.setVar hldet acc1) := by
              have eb := evalTerm_kneg (detInterp d) (.binOp .intEq (.var hlk) (.var hlpi))
                (evalTerm_intEq (detInterp d) (.var hlk) (.var hlpi)
                  (evalTerm_var (detInterp d) hlk δ4) (evalTerm_var (detInterp d) hlpi δ4))
              rw [h4_k, h4_pi] at eb
              by_cases hne : fk = fpi
              · subst hne
                simp only [intEqK_def, ↓reduceIte, Kleene.kneg_tt] at eb
                have h := evalCmd_ite_ff_pure (detInterp d)
                  (h := .ite (.unOp .kneg (.binOp .intEq (.var hlk) (.var hlpi)))
                    (.assign (.unOp .negReal (.var hldet)) hldet) (.skip _))
                  (.assign (.unOp .negReal (.var hldet)) hldet) eb (evalCmd_skip (detInterp d) δ4)
                rw [State.restrictEq_refl] at h
                simpa [Cmd.ifThen_def, acc1, ← h4_det, State.setVar_eq_self] using h
              · have hne_z : (fk.val : ℤ) ≠ (fpi.val : ℤ) := fun h ↦ hne (Fin.ext (by omega))
                simp only [intEqK_def, hne_z, ↓reduceIte, Kleene.kneg_ff] at eb
                have h := evalCmd_ite_tt_pure (detInterp d)
                  (h := .ite (.unOp .kneg (.binOp .intEq (.var hlk) (.var hlpi)))
                    (.assign (.unOp .negReal (.var hldet)) hldet) (.skip _))
                  (.skip _) eb (evalCmd_assign_pure (detInterp d) hldet
                    (evalTerm_neg_real (detInterp d) (.var hldet)
                      (evalTerm_var (detInterp d) hldet δ4)))
                rw [State.restrictEq_refl, h4_det] at h
                simpa [Cmd.ifThen_def, acc1, hne] using h
            set δ5 := δ4.setVar hldet acc1
            have h5_k : δ5.getVar hlk = (fk.val : ℤ) := by
              dsimp only [δ5]; rw [State.getVar_setVar_ne _ hldet hlk (by decide), h4_k]
            have h5_pj : δ5.getVar hlpj = (fpj.val : ℤ) := by
              dsimp only [δ5]; rw [State.getVar_setVar_ne _ hldet hlpj (by decide), h4_pj]
            have h5_A : δ5.getVar hlA = matToArr d B1 := by
              dsimp only [δ5]; rw [State.getVar_setVar_ne _ hldet hlA (by decide), h4_A]
            obtain ⟨rt2, hcolSw⟩ := evalCmd_swapColsLoop d δ5 h5_k h5_pj
            set B2 := B1.submatrix id (Equiv.swap fk fpj)
            set δ6 := ((δ5.setVar hltmp rt2).setVar hlA (matToArr d B2)).setVar hli (d.val : ℤ)
            have hcolSw' := hcolSw
            rw [h5_A, arrToMat_matToArr] at hcolSw'
            have h6_k : δ6.getVar hlk = (fk.val : ℤ) := by
              dsimp only [δ6]; rw [State.getVar_setVar_ne _ hli hlk (by decide),
                State.getVar_setVar_ne _ hlA hlk (by decide),
                State.getVar_setVar_ne _ hltmp hlk (by decide), h5_k]
            have h6_pj : δ6.getVar hlpj = (fpj.val : ℤ) := by
              dsimp only [δ6]; rw [State.getVar_setVar_ne _ hli hlpj (by decide),
                State.getVar_setVar_ne _ hlA hlpj (by decide),
                State.getVar_setVar_ne _ hltmp hlpj (by decide), h5_pj]
            have h6_det : δ6.getVar hldet = acc1 := by
              dsimp only [δ6, δ5]; rw [State.getVar_setVar_ne _ hli hldet (by decide),
                State.getVar_setVar_ne _ hlA hldet (by decide),
                State.getVar_setVar_ne _ hltmp hldet (by decide), State.getVar_setVar_self]
            have h6_A : δ6.getVar hlA = matToArr d B2 := by
              dsimp only [δ6]; rw [State.getVar_setVar_ne _ hli hlA (by decide),
                State.getVar_setVar_self]
            set acc2 : ℝ := if fk ≠ fpj then -acc1 else acc1
            have hflip2 : evalCmd (detInterp d)
                (Cmd.ifThen (.unOp .kneg (.binOp .intEq (.var 4) (.var 6)))
                  (.assign 7 (.unOp .neg (.var 7))))
                (.ite (.unOp .kneg (.binOp .intEq (.var hlk) (.var hlpj)))
                  (.assign (.unOp .negReal (.var hldet)) hldet) (.skip _)) δ6 =
                PlotkinFlat.pure (δ6.setVar hldet acc2) := by
              have eb := evalTerm_kneg (detInterp d) (.binOp .intEq (.var hlk) (.var hlpj))
                (evalTerm_intEq (detInterp d) (.var hlk) (.var hlpj)
                  (evalTerm_var (detInterp d) hlk δ6) (evalTerm_var (detInterp d) hlpj δ6))
              rw [h6_k, h6_pj] at eb
              by_cases hne : fk = fpj
              · subst hne
                simp only [intEqK_def, ↓reduceIte, Kleene.kneg_tt] at eb
                have h := evalCmd_ite_ff_pure (detInterp d)
                  (h := .ite (.unOp .kneg (.binOp .intEq (.var hlk) (.var hlpj)))
                    (.assign (.unOp .negReal (.var hldet)) hldet) (.skip _))
                  (.assign (.unOp .negReal (.var hldet)) hldet) eb (evalCmd_skip (detInterp d) δ6)
                rw [State.restrictEq_refl] at h
                simpa [Cmd.ifThen_def, acc2, ← h6_det, State.setVar_eq_self] using h
              · have hne_z : (fk.val : ℤ) ≠ (fpj.val : ℤ) := fun h ↦ hne (Fin.ext (by omega))
                simp only [intEqK_def, hne_z, ↓reduceIte, Kleene.kneg_ff] at eb
                have h := evalCmd_ite_tt_pure (detInterp d)
                  (h := .ite (.unOp .kneg (.binOp .intEq (.var hlk) (.var hlpj)))
                    (.assign (.unOp .negReal (.var hldet)) hldet) (.skip _))
                  (.skip _) eb (evalCmd_assign_pure (detInterp d) hldet
                    (evalTerm_neg_real (detInterp d) (.var hldet)
                      (evalTerm_var (detInterp d) hldet δ6)))
                rw [State.restrictEq_refl, h6_det] at h
                simpa [Cmd.ifThen_def, acc2, hne] using h
            set δ7 := δ6.setVar hldet acc2
            have h7_k : δ7.getVar hlk = (fk.val : ℤ) := by
              dsimp only [δ7]; rw [State.getVar_setVar_ne _ hldet hlk (by decide), h6_k]
            have h7_A : δ7.getVar hlA = matToArr d B2 := by
              dsimp only [δ7]; rw [State.getVar_setVar_ne _ hldet hlA (by decide), h6_A]
            have hB2_kk : B2 fk fk = piv := by
              simp [B2, B1, piv, Equiv.swap_apply_left]
            have hB2_kk_ne : arrToMat d (δ7.getVar hlA) fk fk ≠ 0 := by
              rw [h7_A, arrToMat_matToArr, hB2_kk]; exact hpiv_ne
            have helim := evalCmd_elimBlock d δ7 h7_k (by dsimp [fk]; omega) hB2_kk_ne
            set δ8 :=
              ((δ7.setVar hlA (matToArr d (elimStepMat B2 fk))).setVar hlj (d.val : ℤ)).setVar
                hli (d.val : ℤ)
            have helim' := helim
            dsimp only at helim'
            rw [h7_A, arrToMat_matToArr] at helim'
            refine ⟨δ8,
              (evalCmd_seq_pure (detInterp d) hdiv).trans <|
              (evalCmd_seq_pure (detInterp d) hmul).trans <|
              (evalCmd_seq_pure (detInterp d) hrowSw').trans <|
              (evalCmd_seq_pure (detInterp d) hflip1).trans <|
              (evalCmd_seq_pure (detInterp d) hcolSw').trans <|
              (evalCmd_seq_pure (detInterp d) hflip2).trans helim',
              by dsimp only [δ8]; rw [State.getVar_setVar_ne _ hli hlk (by decide),
                State.getVar_setVar_ne _ hlj hlk (by decide),
                State.getVar_setVar_ne _ hlA hlk (by decide), h7_k, hfk], ?_⟩
            -- Verify Inv (m + 1)
            have hU_fk : IsUnitUpperOn (arrToMat d (δ.getVar hlA)) fk.val := hU
            obtain ⟨hU1, hdet1⟩ :=
              swapRows_spec (arrToMat d (δ.getVar hlA)) (k := fk) (pi := fpi) hU_fk (by omega)
            obtain ⟨hU2, hdet2⟩ := swapCols_spec B1 (k := fk) (pj := fpj) hU1 (by omega)
            obtain ⟨hU3, hdet3⟩ := elimStepMat_spec B2 fk hU2 (by rw [hB2_kk]; exact hpiv_ne)
            have h8A : (δ8.setVar hlk (m + 1)).getVar hlA = matToArr d (elimStepMat B2 fk) := by
              dsimp only [δ8]
              rw [State.getVar_setVar_ne _ hlk hlA (by decide),
                State.getVar_setVar_ne _ hli hlA (by decide),
                State.getVar_setVar_ne _ hlj hlA (by decide), State.getVar_setVar_self]
            have h8det : (δ8.setVar hlk (m + 1)).getVar hldet = acc2 := by
              dsimp only [δ8, δ7]
              rw [State.getVar_setVar_ne _ hlk hldet (by decide),
                State.getVar_setVar_ne _ hli hldet (by decide),
                State.getVar_setVar_ne _ hlj hldet (by decide),
                State.getVar_setVar_ne _ hlA hldet (by decide), State.getVar_setVar_self]
            have hm1 : (m + 1).toNat = fk.val + 1 := by dsimp [fk]; omega
            refine ⟨by rw [h8A, arrToMat_matToArr, hm1]; exact hU3, ?_⟩
            rw [h8A, h8det, arrToMat_matToArr]
            have hacc1_det : acc1 * B1.det = piv * A₀.det := by
              dsimp only [acc1]; split_ifs with hne1
              · have h1 : -B1.det = (arrToMat d (δ.getVar hlA)).det := by simpa [hne1] using hdet1
                calc
                  -((δ.getVar hldet : ℝ) * piv) * B1.det =
                      piv * ((δ.getVar hldet : ℝ) * (-B1.det)) := by ring
                  _ = piv * A₀.det := by rw [h1, hdetInv]
              · have h1 : B1.det = (arrToMat d (δ.getVar hlA)).det := by simpa [hne1] using hdet1
                calc
                  ((δ.getVar hldet : ℝ) * piv) * B1.det =
                      piv * ((δ.getVar hldet : ℝ) * B1.det) := by ring
                  _ = piv * A₀.det := by rw [h1, hdetInv]
            have hacc2_det : acc2 * B2.det = piv * A₀.det := by
              dsimp only [acc2]; split_ifs with hne2
              · have h2 : -B2.det = B1.det := by simpa [hne2] using hdet2
                calc
                  -acc1 * B2.det = acc1 * (-B2.det) := by ring
                  _ = piv * A₀.det := by rw [h2, hacc1_det]
              · have h2 : B2.det = B1.det := by simpa [hne2] using hdet2
                rw [h2, hacc1_det]
            have hprod : piv * (acc2 * (elimStepMat B2 fk).det) = piv * A₀.det := by
              calc
                piv * (acc2 * (elimStepMat B2 fk).det) =
                    acc2 * (B2 fk fk * (elimStepMat B2 fk).det) := by rw [hB2_kk]; ring
                _ = acc2 * B2.det := by rw [hdet3]
                _ = piv * A₀.det := hacc2_det
            exact mul_left_cancel₀ hpiv_ne hprod
          -- Combine nondeterministic pivot call with deterministic tail `htail`
          rw [evalCmd_seq (detInterp d) (.assign (hasType_callPivot (.var hlA) (.var hlk)) hlidx)
            htail_wf δ, evalCmd_assign (detInterp d) (hasType_callPivot (.var hlA) (.var hlk))
            hlidx δ, hpiv_call]
          refine ⟨?_, fun δ' hδ' ↦ ?_⟩
          · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
            refine ⟨?_, fun γ hγ ↦ ?_⟩
            · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
              exact ⟨hpiv_snd.1, fun z _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
            · rw [PlotkinFlat.val_mem_ext_iff] at hγ
              rcases hγ with ⟨z, hz, hγeq⟩
              have := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hγeq); subst this
              obtain ⟨δ'', hδ'', _, _⟩ := htail z hz
              rw [hδ'']; simp [PlotkinFlat.mem_pure_iff]
          · rw [PlotkinFlat.val_mem_ext_iff] at hδ'
            rcases hδ' with ⟨γ, hγ, hδeq⟩
            rw [PlotkinFlat.val_mem_ext_iff] at hγ
            rcases hγ with ⟨z, hz, hγeq⟩
            have := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hγeq); subst this
            obtain ⟨δ'', hδ'', hgk'', hinv''⟩ := htail z hz
            rw [hδ'', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hδeq
            subst hδeq
            exact ⟨hgk'', hinv''⟩)
      exact ⟨h.1, fun δf hδf ↦ by rw [← hmax]; exact (h.2 δf hδf).2⟩
    -- Final multiplication `det := det * A[d - 1, d - 1]` and return `.var 7`
    let last : Fin d.val := ⟨d.val - 1, Nat.sub_lt d.pos Nat.one_pos⟩
    have hlast_val : (last.val : ℤ) = (d.val : ℤ) - 1 := by
      dsimp only [last]; have := d.pos; omega
    have hfinal_step : ∀ δf, Inv ((d.val - 1 : ℕ) : ℤ) δf →
        evalCmd (detInterp d)
          (.assign 7 (.binOp .realMul (.var 7)
            (matGetTerm d 1 (.intLit ((d.val : ℤ) - 1)) (.intLit ((d.val : ℤ) - 1)))))
          (.assign (.binOp .realMul (.var hldet)
            (hasType_matGetTerm d hlA (.intLit _) (.intLit _))) hldet) δf =
          PlotkinFlat.pure (δf.setVar hldet A₀.det) := by
      intro δf ⟨hUf, hdetf⟩
      have hUf' : IsUnitUpperOn (arrToMat d (δf.getVar hlA)) (d.val - 1) := by
        simpa only [Int.toNat_natCast] using hUf
      have hBdet := det_eq_last_of_unitUpperOn hUf'
      have eGet := evalTerm_matGetTerm (detInterp d) d hlA
        (.intLit ((d.val : ℤ) - 1)) (.intLit ((d.val : ℤ) - 1)) (i := last) (j := last)
        (by rw [hlast_val]; exact evalTerm_intLit (detInterp d) _ δf)
        (by rw [hlast_val]; exact evalTerm_intLit (detInterp d) _ δf)
      have h := evalCmd_assign_pure (detInterp d) hldet
        (evalTerm_mul_real (detInterp d) (.var hldet) _
          (evalTerm_var (detInterp d) hldet δf) eGet)
      have heq : (δf.getVar hldet : ℝ) * arrToMat d (δf.getVar hlA) last last = A₀.det := by
        rw [← hBdet]; exact hdetf
      rwa [heq] at h
    rw [evalCmd_seq (detInterp d) (detOuterLoop_wf d)
      (.assign (.binOp .realMul (.var hldet)
        (hasType_matGetTerm d hlA (.intLit _) (.intLit _))) hldet) δ0]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨?_, fun γ _ ↦ ?_⟩
      · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        refine ⟨houter.1, fun δf hδf ↦ ?_⟩
        rw [hfinal_step δf (houter.2 δf hδf)]; simp [PlotkinFlat.mem_pure_iff]
      · change Flat.bot ∉ evalTerm (detInterp d) (.var 7) (.var hldet) γ
        rw [evalTerm_var (detInterp d) hldet]; simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hr
      rcases hr with ⟨γ, hγ, hr'⟩
      rw [PlotkinFlat.val_mem_ext_iff] at hγ
      rcases hγ with ⟨δf, hδf, hγeq⟩
      rw [hfinal_step δf (houter.2 δf hδf), PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hγeq
      subst hγeq
      change Flat.val r ∈ evalTerm (detInterp d) (.var 7) (.var hldet) _ at hr'
      rw [evalTerm_var (detInterp d) hldet, State.getVar_setVar_self,
        PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hr'
      subst hr'
      dsimp only [A₀]
      simp only [sub_self, abs_zero]
      exact (zpow_pos (by norm_num : (0 : ℝ) < 2) p).le
  · exact bot_le

/-- Concrete `2 × 2` witness: `Det_2` evaluates `det !![2, 1; 1, 3] = 5`. -/
theorem detProg_two_witness :
    denoteRealProg (detInterp ⟨2, by decide⟩) (detProg ⟨2, by decide⟩)
      (detProg_wellTyped ⟨2, by decide⟩)
      (matToArr ⟨2, by decide⟩ ![![(2 : ℝ), 1], ![1, 3]], ()) = .val 5 := by
  let d : ℕ+ := ⟨2, by decide⟩
  let A : Matrix (Fin d.val) (Fin d.val) ℝ := ![![(2 : ℝ), 1], ![1, 3]]
  change denoteRealProg (detInterp d) (detProg d) (detProg_wellTyped d) (matToArr d A, ()) = .val 5
  have hdetA : A.det = 5 := by
    have h2 : (Matrix.of ![![(2 : ℝ), 1], ![1, 3]]).det = 5 := by
      rw [Matrix.det_fin_two]; simp; norm_num
    exact h2
  have hle := detProg_realizes d (matToArr d A, ())
  dsimp only [detSpec] at hle
  rw [arrToMat_matToArr, hdetA] at hle
  have hne : (5 : ℝ) ≠ 0 := by norm_num
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h] at hle
  rcases hle with h | h
  · cases h
  · exact h.symm

end DetProgram

end Papers.arxiv_1608_05787
