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

public import Papers.arxiv_1608_05787.ExamplePrograms
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Determinant via Full-Pivoting Gaussian Elimination (`Section 5.2.5`, Algorithms 7–8)

Formalizes Section 5.2.5 (`lmcs_final.tex` lines 1896–2047) of `arXiv:1608.05787v10`:

1. **Flat 1D matrix encoding (`matToArr`, `arrToMat`)**: represents `d × d` real matrices
   (`d : ℕ+`) as `ERC` arrays `REAL[d * d]` via `A[i, j] = A[i + d * j]` using repeated addition
   `mulConstNatTerm`.
2. **Algorithm 7 (`Pivot_d`, Figure `fig:pivot`, Equation `eqn:Pivot`)**: `ERC₀` integer program
   `pivotProg d` realizing the multivalued partial pivot specification `pivotSpec d` on the
   lower-right `(d - k) × (d - k)` submatrix (`pivotProg_realizes`).
3. **Algorithm 8 (`Det_d`, Figure `fig:Det`, Equation `eqn:Det2`)**: `ERC(∅, {Pivot_d})` real
   program `detProg d` computing `det(A)` on invertible matrices `A ∈ GL(ℝ^d)` via full-pivoting
   Gaussian elimination (`detProg_realizes`), together with a concrete `2 × 2` witness
   `detProg_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Matrix ↔ 1D Array Representation and Repeated-Addition Index Terms -/

section MatrixEncoding

/-- Flat array dimension `d * d` for a `d × d` matrix (`d : ℕ+`). -/
def matDim (d : ℕ+) : ℕ+ := ⟨d.val * d.val, Nat.mul_pos d.pos d.pos⟩

/-- Linear index `i + d * j < d * d` matching `lmcs_final.tex` line 1966. -/
def matLinIdx (d : ℕ+) (i j : Fin d.val) : Fin (matDim d).val :=
  ⟨i.val + d.val * j.val, by
    have hi := i.isLt
    have hj := j.isLt
    have hmul : d.val * j.val + d.val ≤ d.val * d.val := by
      have : j.val + 1 ≤ d.val := hj
      calc
        d.val * j.val + d.val = d.val * (j.val + 1) := by ring
        _ ≤ d.val * d.val := Nat.mul_le_mul_left d.val this
    change i.val + d.val * j.val < d.val * d.val
    omega⟩

/-- Encodes a `d × d` real matrix as a 1D array via `A[i + d * j]`. -/
def matToArr (d : ℕ+) (A : Matrix (Fin d.val) (Fin d.val) ℝ) : Fin (matDim d).val → ℝ :=
  fun idx ↦
    A ⟨idx.val % d.val, Nat.mod_lt _ d.pos⟩
      ⟨idx.val / d.val, Nat.div_lt_of_lt_mul idx.isLt⟩

/-- Decodes a 1D array of length `d * d` into a `d × d` real matrix via `(i, j) ↦ a[i + d * j]`. -/
def arrToMat (d : ℕ+) (a : Fin (matDim d).val → ℝ) : Matrix (Fin d.val) (Fin d.val) ℝ :=
  fun i j ↦ a (matLinIdx d i j)

theorem arrToMat_matToArr (d : ℕ+) (A : Matrix (Fin d.val) (Fin d.val) ℝ) :
    arrToMat d (matToArr d A) = A := by
  ext i j
  simp only [arrToMat, matToArr, matLinIdx]
  have hmod : (i.val + d.val * j.val) % d.val = i.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hdiv : (i.val + d.val * j.val) / d.val = j.val := by
    rw [Nat.add_mul_div_left _ _ d.pos, Nat.div_eq_of_lt i.isLt, zero_add]
  congr 1 <;> exact Fin.ext (by assumption)

theorem matToArr_arrToMat (d : ℕ+) (a : Fin (matDim d).val → ℝ) :
    matToArr d (arrToMat d a) = a := by
  funext idx
  simp only [matToArr, arrToMat, matLinIdx]
  congr 1
  exact Fin.ext (by dsimp only; rw [add_comm, Nat.div_add_mod])

theorem matLinIdx_injective (d : ℕ+) {i₁ j₁ i₂ j₂ : Fin d.val}
    (h : matLinIdx d i₁ j₁ = matLinIdx d i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val + d.val * j₁.val = i₂.val + d.val * j₂.val := congrArg Fin.val h
  have h1 : (i₁.val + d.val * j₁.val) % d.val = (i₂.val + d.val * j₂.val) % d.val :=
    congrArg (· % d.val) hv
  have h2 : (i₁.val + d.val * j₁.val) / d.val = (i₂.val + d.val * j₂.val) / d.val :=
    congrArg (· / d.val) hv
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at h1
  rw [Nat.add_mul_div_left _ _ d.pos, Nat.add_mul_div_left _ _ d.pos,
    Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, zero_add, zero_add] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

theorem arrToMat_update (d : ℕ+) (a : Fin (matDim d).val → ℝ) (i j : Fin d.val) (r : ℝ) :
    arrToMat d (Function.update a (matLinIdx d i j) r) =
      fun i' j' ↦ if i' = i ∧ j' = j then r else arrToMat d a i' j' := by
  ext i' j'
  simp only [arrToMat, Function.update]
  by_cases h : matLinIdx d i' j' = matLinIdx d i j
  · obtain ⟨hi, hj⟩ := matLinIdx_injective d h
    simp [hi, hj]
  · have hne : ¬ (i' = i ∧ j' = j) := by rintro ⟨rfl, rfl⟩; exact h rfl
    simp [h, hne]

/-- Repeated addition `t + ... + t` (`n` times) representing constant scaling `n * t` in `ERC`
without integer multiplication (`lmcs_final.tex` line 1966). -/
def mulConstNatTerm {sig : ExtSig} : ℕ → Term sig → Term sig
  | 0, _ => .intLit 0
  | 1, t => t
  | n + 2, t => .binOp .add (mulConstNatTerm (n + 1) t) t

theorem hasType_mulConstNatTerm {sig : ExtSig} {Γ : Ctx} {t : Term sig} (ht : HasType Γ t .int) :
    ∀ n : ℕ, HasType Γ (mulConstNatTerm n t) .int
  | 0 => .intLit 0
  | 1 => ht
  | n + 2 => .binOp .addInt (hasType_mulConstNatTerm ht (n + 1)) ht

theorem evalTerm_mulConstNatTerm {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t : Term sig}
    (ht : HasType Γ t .int) {σ : State Γ} {z : ℤ} (et : evalTerm I t ht σ = PlotkinFlat.pure z) :
    ∀ n : ℕ, evalTerm I (mulConstNatTerm n t) (hasType_mulConstNatTerm ht n) σ =
      PlotkinFlat.pure ((n : ℤ) * z)
  | 0 => by simp [mulConstNatTerm]
  | 1 => by simpa [mulConstNatTerm] using et
  | n + 2 => by
    have ih := evalTerm_mulConstNatTerm I ht et (n + 1)
    have hadd := evalTerm_add_int I (hasType_mulConstNatTerm ht (n + 1)) ht ih et
    have hring : ((n + 1 : ℕ) : ℤ) * z + z = ((n + 2 : ℕ) : ℤ) * z := by push_cast; ring
    change evalTerm I (.binOp .add (mulConstNatTerm (n + 1) t) t)
      (.binOp .addInt (hasType_mulConstNatTerm ht (n + 1)) ht) σ = _
    rw [hadd, hring]

/-- Linear matrix index term `ti + d * tj`. -/
def matIdxTerm {sig : ExtSig} (d : ℕ+) (ti tj : Term sig) : Term sig :=
  .binOp .add ti (mulConstNatTerm d.val tj)

theorem hasType_matIdxTerm {sig : ExtSig} {Γ : Ctx} (d : ℕ+) {ti tj : Term sig}
    (hi : HasType Γ ti .int) (hj : HasType Γ tj .int) :
    HasType Γ (matIdxTerm d ti tj) .int :=
  .binOp .addInt hi (hasType_mulConstNatTerm hj d.val)

theorem evalTerm_matIdxTerm {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (d : ℕ+)
    {ti tj : Term sig} (hi : HasType Γ ti .int) (hj : HasType Γ tj .int)
    {σ : State Γ} {a b : ℤ} (ei : evalTerm I ti hi σ = PlotkinFlat.pure a)
    (ej : evalTerm I tj hj σ = PlotkinFlat.pure b) :
    evalTerm I (matIdxTerm d ti tj) (hasType_matIdxTerm d hi hj) σ =
      PlotkinFlat.pure (a + (d.val : ℤ) * b) :=
  evalTerm_add_int I hi (hasType_mulConstNatTerm hj d.val) ei
    (evalTerm_mulConstNatTerm I hj ej d.val)

/-- Matrix entry read `A[ti, tj]`. -/
def matGetTerm {sig : ExtSig} (d : ℕ+) (vA : Var) (ti tj : Term sig) : Term sig :=
  .arrGet (.var vA) (matIdxTerm d ti tj)

theorem hasType_matGetTerm {sig : ExtSig} {Γ : Ctx} (d : ℕ+) {vA : Var} {ti tj : Term sig}
    (hA : Γ.lookup vA = some (.realArr (matDim d)))
    (hi : HasType Γ ti .int) (hj : HasType Γ tj .int) :
    HasType Γ (matGetTerm d vA ti tj) .real :=
  .arrGet (hasType_matIdxTerm d hi hj) (.var hA)

theorem evalTerm_matGetTerm {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (d : ℕ+) {vA : Var}
    {ti tj : Term sig} (hA : Γ.lookup vA = some (.realArr (matDim d)))
    (hi : HasType Γ ti .int) (hj : HasType Γ tj .int)
    {σ : State Γ} {i j : Fin d.val}
    (ei : evalTerm I ti hi σ = PlotkinFlat.pure (i.val : ℤ))
    (ej : evalTerm I tj hj σ = PlotkinFlat.pure (j.val : ℤ)) :
    evalTerm I (matGetTerm d vA ti tj) (hasType_matGetTerm d hA hi hj) σ =
      PlotkinFlat.pure (arrToMat d (σ.getVar hA) i j) := by
  change evalTerm I (.arrGet (.var vA) (matIdxTerm d ti tj))
    (.arrGet (hasType_matIdxTerm d hi hj) (.var hA)) σ = _
  rw [evalTerm_arrGet I (hasType_matIdxTerm d hi hj) (.var hA) σ,
    evalTerm_var I hA σ, evalTerm_matIdxTerm I d hi hj ei ej, PlotkinFlat.extPair_pure]
  have hlt := (matLinIdx d i j).isLt
  have hidx_eq : ((i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ)).toNat = i.val + d.val * j.val := by
    omega
  have hbound : 0 ≤ (i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ) ∧
      (i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ) < ((matDim d).val : ℤ) := by
    refine ⟨by omega, ?_⟩
    exact_mod_cast hlt
  have hproj : PlotkinFlat.semproj (σ.getVar hA) ((i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ)) =
      .val (arrToMat d (σ.getVar hA) i j) := by
    rw [PlotkinFlat.semproj_eq_val_iff]
    refine ⟨hbound, ?_⟩
    simp only [arrToMat, matLinIdx]
    exact congrArg _ (Fin.ext hidx_eq)
  exact PlotkinFlat.embed_val
    (fun p : (Fin (matDim d).val → ℝ) × ℤ ↦ PlotkinFlat.semproj p.1 p.2) hproj

/-- Matrix entry write `A[ti, tj] := rhs`. -/
def matSetCmd {sig : ExtSig} (d : ℕ+) (vA : Var) (ti tj rhs : Term sig) : Cmd sig :=
  .arrAssign vA (matIdxTerm d ti tj) rhs

theorem matSetCmd_wellFormed {sig : ExtSig} {Γ : Ctx} (d : ℕ+) {vA : Var}
    {ti tj rhs : Term sig} (hA : Γ.lookup vA = some (.realArr (matDim d)))
    (hi : HasType Γ ti .int) (hj : HasType Γ tj .int) (hr : HasType Γ rhs .real) :
    CmdWellFormed Γ (matSetCmd d vA ti tj rhs) Γ :=
  .arrAssign (hasType_matIdxTerm d hi hj) hr hA

theorem evalCmd_matSetCmd {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (d : ℕ+) {vA : Var}
    {ti tj rhs : Term sig} (hA : Γ.lookup vA = some (.realArr (matDim d)))
    (hi : HasType Γ ti .int) (hj : HasType Γ tj .int) (hr : HasType Γ rhs .real)
    {σ : State Γ} {i j : Fin d.val} {r : ℝ}
    (ei : evalTerm I ti hi σ = PlotkinFlat.pure (i.val : ℤ))
    (ej : evalTerm I tj hj σ = PlotkinFlat.pure (j.val : ℤ))
    (er : evalTerm I rhs hr σ = PlotkinFlat.pure r) :
    evalCmd I (matSetCmd d vA ti tj rhs) (matSetCmd_wellFormed d hA hi hj hr) σ =
      PlotkinFlat.pure (σ.setVar hA (Function.update (σ.getVar hA) (matLinIdx d i j) r)) := by
  change evalCmd I (.arrAssign vA (matIdxTerm d ti tj) rhs)
    (.arrAssign (hasType_matIdxTerm d hi hj) hr hA) σ = _
  rw [evalCmd_arrAssign I (hasType_matIdxTerm d hi hj) hr hA σ,
    evalTerm_matIdxTerm I d hi hj ei ej, er, PlotkinFlat.extPair_pure]
  have hlt := (matLinIdx d i j).isLt
  have hidx_eq : ((i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ)).toNat = i.val + d.val * j.val := by
    omega
  have hbound : 0 ≤ (i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ) ∧
      (i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ) < ((matDim d).val : ℤ) := by
    refine ⟨by omega, ?_⟩
    exact_mod_cast hlt
  have hupd : PlotkinFlat.semupdate (σ.getVar hA) ((i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ)) r =
      .val (Function.update (σ.getVar hA) (matLinIdx d i j) r) := by
    rw [PlotkinFlat.semupdate_eq_val_iff]
    refine ⟨hbound, ?_⟩
    exact congrArg (Function.update (σ.getVar hA) · r) (Fin.ext hidx_eq)
  rw [PlotkinFlat.embed_val
    (fun p : (Fin (matDim d).val → ℝ) × ℤ × ℝ ↦ PlotkinFlat.semupdate p.1 p.2.1 p.2.2) hupd,
    PlotkinFlat.ext_pure]

end MatrixEncoding

/-! ### 2. Reusable `for` Loop Combinator and Constant Div-Mod -/

section LoopHelpers

/-- Bounded integer `for vi := lo to hi do body` loop reusing already-declared counter `vi`. -/
def forLoop {sig : ExtSig} (vi : Var) (lo hi : Term sig) (body : Cmd sig) : Cmd sig :=
  .seq (.assign vi lo)
    (.whileLoop (.binOp .intLe (.var vi) hi)
      (.seq body (.assign vi (.binOp .add (.var vi) (.intLit 1)))))

theorem forLoop_wellFormed {sig : ExtSig} {Γ : Ctx} {vi : Var} {lo hi : Term sig}
    {body : Cmd sig} (hvi : Γ.lookup vi = some .int) (hlo : HasType Γ lo .int)
    (hhi : HasType Γ hi .int) (hbody : CmdWellFormed Γ body Γ) :
    CmdWellFormed Γ (forLoop vi lo hi body) Γ :=
  .seq (.assign hlo hvi)
    (.whileLoop (Γ' := Γ) (.binOp .intLe (.var hvi) hhi)
      (.seq hbody (.assign (.binOp .addInt (.var hvi) (.intLit 1)) hvi)))

/-- General invariant reasoning for (possibly nondeterministic) bounded `forLoop`. -/
theorem evalCmd_forLoop_inv {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {vi : Var}
    {lo hi : Term sig} {body : Cmd sig} (hvi : Γ.lookup vi = some .int) (hlo : HasType Γ lo .int)
    (hhi : HasType Γ hi .int) (hbody : CmdWellFormed Γ body Γ)
    {σ : State Γ} {a b : ℤ} (elo : evalTerm I lo hlo σ = PlotkinFlat.pure a)
    (Inv : ℤ → State Γ → Prop)
    (hinit : Inv a (σ.setVar hvi a))
    (hhi_inv : ∀ m δ, Inv m δ → δ.getVar hvi = m → evalTerm I hi hhi δ = PlotkinFlat.pure b)
    (hstep : ∀ m, a ≤ m → m ≤ b → ∀ δ, Inv m δ → δ.getVar hvi = m →
      Flat.bot ∉ evalCmd I body hbody δ ∧
      ∀ δ', Flat.val δ' ∈ evalCmd I body hbody δ →
        δ'.getVar hvi = m ∧ Inv (m + 1) (δ'.setVar hvi (m + 1))) :
    Flat.bot ∉ evalCmd I (forLoop vi lo hi body) (forLoop_wellFormed hvi hlo hhi hbody) σ ∧
    ∀ δ, Flat.val δ ∈ evalCmd I (forLoop vi lo hi body) (forLoop_wellFormed hvi hlo hhi hbody) σ →
      δ.getVar hvi = max a (b + 1) ∧ Inv (max a (b + 1)) δ := by
  let bTerm : Term sig := .binOp .intLe (.var vi) hi
  let sBody : Cmd sig := .seq body (.assign vi (.binOp .add (.var vi) (.intLit 1)))
  have hb : HasType Γ bTerm .kleene := .binOp .intLe (.var hvi) hhi
  have hs : CmdWellFormed Γ sBody Γ :=
    .seq hbody (.assign (.binOp .addInt (.var hvi) (.intLit 1)) hvi)
  have hass : evalCmd I (.assign vi lo) (.assign hlo hvi) σ = PlotkinFlat.pure (σ.setVar hvi a) :=
    evalCmd_assign_pure I hvi elo
  change Flat.bot ∉ evalCmd I (.seq (.assign vi lo) (.whileLoop bTerm sBody))
      (.seq (.assign hlo hvi) (.whileLoop hb hs)) σ ∧
    ∀ δ, Flat.val δ ∈ evalCmd I (.seq (.assign vi lo) (.whileLoop bTerm sBody))
      (.seq (.assign hlo hvi) (.whileLoop hb hs)) σ → _
  rw [evalCmd_seq_pure I hass, evalCmd_whileLoop I hb hs (σ.setVar hvi a)]
  let Inv' : State Γ → Prop := fun δ ↦
    a ≤ (δ.getVar hvi : ℤ) ∧ (δ.getVar hvi : ℤ) ≤ max a (b + 1) ∧ Inv (δ.getVar hvi) δ
  let μ : State Γ → ℕ := fun δ ↦ (max a (b + 1) - (δ.getVar hvi : ℤ)).toNat
  have hguard : ∀ δ, Inv' δ →
      Flat.bot ∉ evalTerm I bTerm hb δ ∧ Flat.val .uu ∉ evalTerm I bTerm hb δ := by
    intro δ ⟨_, _, hI⟩
    have ehi := hhi_inv (δ.getVar hvi) δ hI rfl
    rw [evalTerm_intLe I (.var hvi) hhi (evalTerm_var I hvi δ) ehi]
    by_cases hle : (δ.getVar hvi : ℤ) ≤ b <;> simp [intLeK_def, hle, PlotkinFlat.mem_pure_iff]
  have hstep' : ∀ δ, Inv' δ → Flat.val .tt ∈ evalTerm I bTerm hb δ →
      Flat.bot ∉ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd I sBody hs δ) ∧
      ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd I sBody hs δ) → Inv' δ' ∧ μ δ' < μ δ := by
    intro δ ⟨hlo', _, hI⟩ htt
    set m : ℤ := δ.getVar hvi
    have hm : δ.getVar hvi = m := rfl
    have ehi := hhi_inv m δ hI hm
    rw [evalTerm_intLe I (.var hvi) hhi (evalTerm_var I hvi δ) ehi,
      PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
    have hle : m ≤ b := by simpa [intLeK_def, m] using htt
    obtain ⟨hnb, hpost⟩ := hstep m hlo' hle δ hI hm
    have hinc : ∀ γ, Flat.val γ ∈ evalCmd I body hbody δ →
        evalCmd I (.assign vi (.binOp .add (.var vi) (.intLit 1)))
          (.assign (.binOp .addInt (.var hvi) (.intLit 1)) hvi) γ =
          PlotkinFlat.pure (γ.setVar hvi (m + 1)) := by
      intro γ hγ
      have hgm := (hpost γ hγ).1
      have ha := evalCmd_assign_pure I hvi
        (evalTerm_add_int I (.var hvi) (.intLit 1)
          (evalTerm_var I hvi γ) (evalTerm_intLit I 1 γ))
      rwa [hgm] at ha
    rw [evalCmd_seq I hbody (.assign (.binOp .addInt (.var hvi) (.intLit 1)) hvi) δ]
    refine ⟨?_, fun δ' hδ' ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨?_, fun γ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨hnb, fun γ hγ ↦ ?_⟩
      rw [hinc γ hγ]; simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hδ'
      rcases hδ' with ⟨γ₁, hγ₁, hδeq⟩
      rw [State.restrictEq_refl, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hδeq
      subst hδeq
      rw [PlotkinFlat.val_mem_ext_iff] at hγ₁
      rcases hγ₁ with ⟨γ, hγ, hγ₁'⟩
      rw [hinc γ hγ, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hγ₁'
      subst hγ₁'
      have hgv : (γ.setVar hvi (m + 1)).getVar hvi = m + 1 := State.getVar_setVar_self _ hvi _
      have hm1 : m + 1 ≤ max a (b + 1) := le_max_of_le_right (by omega)
      refine ⟨⟨by rw [hgv]; omega, by rw [hgv]; exact hm1, by rw [hgv]; exact (hpost γ hγ).2⟩, ?_⟩
      dsimp only [μ]; rw [hgv]; omega
  have hzero : ∀ δ, Inv' δ → μ δ = 0 → Flat.val .tt ∉ evalTerm I bTerm hb δ := by
    intro δ ⟨_, hhi', hI⟩ hμ htt
    set m : ℤ := δ.getVar hvi
    have ehi := hhi_inv m δ hI rfl
    rw [evalTerm_intLe I (.var hvi) hhi (evalTerm_var I hvi δ) ehi,
      PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
    have hle : m ≤ b := by simpa [intLeK_def, m] using htt
    have hbr : b + 1 ≤ max a (b + 1) := le_max_right _ _
    dsimp only [μ] at hμ; omega
  have hinit' : Inv' (σ.setVar hvi a) := by
    have hgv : (σ.setVar hvi a).getVar hvi = a := State.getVar_setVar_self _ hvi _
    exact ⟨by rw [hgv], by rw [hgv]; exact le_max_left _ _, by rw [hgv]; exact hinit⟩
  have hloop := whileLfp_terminating_invariant (evalTerm I bTerm hb)
    (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
      (evalCmd I sBody hs δ)) Inv' μ hguard hstep' hzero (σ.setVar hvi a) hinit'
  refine ⟨hloop.1, fun δ hδ ↦ ?_⟩
  obtain ⟨⟨hlo', hhi', hI⟩, hff⟩ := hloop.2 δ hδ
  set m : ℤ := δ.getVar hvi
  have ehi := hhi_inv m δ hI rfl
  rw [evalTerm_intLe I (.var hvi) hhi (evalTerm_var I hvi δ) ehi,
    PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hff
  have hgt : b < m := by simpa [intLeK_def, m] using hff
  have hmeq : m = max a (b + 1) := le_antisymm hhi' (max_le hlo' (by omega))
  exact ⟨hmeq, by rwa [hmeq] at hI⟩

/-- Specialization of `evalCmd_forLoop_inv` to a deterministic loop body returning `Pure`. -/
theorem evalCmd_forLoop_pure {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {vi : Var}
    {lo hi : Term sig} {body : Cmd sig} (hvi : Γ.lookup vi = some .int) (hlo : HasType Γ lo .int)
    (hhi : HasType Γ hi .int) (hbody : CmdWellFormed Γ body Γ)
    {σ : State Γ} {a b : ℤ} (elo : evalTerm I lo hlo σ = PlotkinFlat.pure a)
    (st : ℤ → State Γ) (hst0 : st a = σ.setVar hvi a)
    (_hvi_st : ∀ m, a ≤ m → m ≤ max a (b + 1) → (st m).getVar hvi = m)
    (hhi_st : ∀ m, a ≤ m → m ≤ max a (b + 1) → evalTerm I hi hhi (st m) = PlotkinFlat.pure b)
    (hstep : ∀ m, a ≤ m → m ≤ b →
      ∃ δ', evalCmd I body hbody (st m) = PlotkinFlat.pure δ' ∧
        δ'.getVar hvi = m ∧ δ'.setVar hvi (m + 1) = st (m + 1)) :
    evalCmd I (forLoop vi lo hi body) (forLoop_wellFormed hvi hlo hhi hbody) σ =
      PlotkinFlat.pure (st (max a (b + 1))) := by
  have hinv := evalCmd_forLoop_inv I hvi hlo hhi hbody elo
    (fun m δ ↦ a ≤ m ∧ m ≤ max a (b + 1) ∧ δ = st m)
    ⟨le_rfl, le_max_left _ _, hst0.symm⟩
    (fun m δ ⟨h1, h2, h3⟩ _ ↦ h3 ▸ hhi_st m h1 h2)
    (fun m h1 h2 δ ⟨_, _, h3⟩ _ ↦ by
      subst h3
      obtain ⟨δ', hev, hgv, hnxt⟩ := hstep m h1 h2
      rw [hev]
      refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun γ hγ ↦ ?_⟩
      have := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hγ); subst this
      exact ⟨hgv, by omega, le_max_of_le_right (by omega), hnxt⟩)
  apply PlotkinFlat.ext_set; intro c
  rw [PlotkinFlat.mem_pure_iff]
  cases c with
  | bot => exact iff_of_false hinv.1 (by simp)
  | val δ =>
    constructor
    · intro hδ
      exact congrArg Flat.val (hinv.2 δ hδ).2.2.2
    · intro heq
      have hδeq := Flat.val.inj heq; subst hδeq
      obtain ⟨c, hc⟩ := (evalCmd I (forLoop vi lo hi body)
        (forLoop_wellFormed hvi hlo hhi hbody) σ).nonempty
      cases c with
      | bot => exact absurd hc hinv.1
      | val γ =>
        have hγ := (hinv.2 γ hc).2.2.2
        rwa [hγ] at hc

/-- Constant integer division/remainder `vPi := idx % d`, `vPj := idx / d` for `0 ≤ idx`. -/
def divModConstCmd {sig : ExtSig} (d : ℕ+) (vIdx vPi vPj : Var) : Cmd sig :=
  .seq (.assign vPj (.intLit 0)) <|
  .seq (.assign vPi (.var vIdx)) <|
    .whileLoop (.binOp .intLe (.intLit (d.val : ℤ)) (.var vPi))
      (.seq (.assign vPi ((Term.var vPi).sub (.intLit (d.val : ℤ))))
        (.assign vPj (.binOp .add (.var vPj) (.intLit 1))))

theorem divModConstCmd_wellFormed {sig : ExtSig} {Γ : Ctx} (d : ℕ+) {vIdx vPi vPj : Var}
    (hIdx : Γ.lookup vIdx = some .int) (hPi : Γ.lookup vPi = some .int)
    (hPj : Γ.lookup vPj = some .int) :
    CmdWellFormed (sig := sig) Γ (divModConstCmd d vIdx vPi vPj) Γ :=
  .seq (.assign (.intLit 0) hPj) <|
  .seq (.assign (.var hIdx) hPi) <|
    .whileLoop (Γ' := Γ) (.binOp .intLe (.intLit (d.val : ℤ)) (.var hPi))
      (.seq (.assign (HasType.sub_int (.var hPi) (.intLit (d.val : ℤ))) hPi)
        (.assign (.binOp .addInt (.var hPj) (.intLit 1)) hPj))

theorem evalCmd_divModConstCmd {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (d : ℕ+)
    {vIdx vPi vPj : Var} (hIdx : Γ.lookup vIdx = some .int) (hPi : Γ.lookup vPi = some .int)
    (hPj : Γ.lookup vPj = some .int) (h12 : vIdx ≠ vPj) (h23 : vPi ≠ vPj)
    {σ : State Γ} {i j : Fin d.val}
    (hval : σ.getVar hIdx = (i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ)) :
    evalCmd I (divModConstCmd d vIdx vPi vPj) (divModConstCmd_wellFormed d hIdx hPi hPj) σ =
      PlotkinFlat.pure ((σ.setVar hPj (j.val : ℤ)).setVar hPi (i.val : ℤ)) := by
  let b : Term sig := .binOp .intLe (.intLit (d.val : ℤ)) (.var vPi)
  let s : Cmd sig :=
    .seq (.assign vPi ((Term.var vPi).sub (.intLit (d.val : ℤ))))
      (.assign vPj (.binOp .add (.var vPj) (.intLit 1)))
  have hb : HasType Γ b .kleene := .binOp .intLe (.intLit (d.val : ℤ)) (.var hPi)
  have hs : CmdWellFormed Γ s Γ :=
    .seq (.assign (HasType.sub_int (.var hPi) (.intLit (d.val : ℤ))) hPi)
      (.assign (.binOp .addInt (.var hPj) (.intLit 1)) hPj)
  have hs1 := evalCmd_assign_pure I hPj (evalTerm_intLit I 0 σ)
  have hs2 : evalCmd I (.assign vPi (.var vIdx)) (.assign (.var hIdx) hPi) (σ.setVar hPj 0) =
      PlotkinFlat.pure ((σ.setVar hPj 0).setVar hPi ((i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ))) := by
    have hv : evalTerm I (.var vIdx) (.var hIdx) (σ.setVar hPj 0) =
        PlotkinFlat.pure ((i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ)) := by
      rw [evalTerm_var I hIdx, State.getVar_setVar_ne _ hPj hIdx h12.symm, hval]
    exact evalCmd_assign_pure I hPi hv
  set δ0 := (σ.setVar hPj 0).setVar hPi ((i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ))
  have hpref : evalCmd I (divModConstCmd d vIdx vPi vPj)
      (divModConstCmd_wellFormed d hIdx hPi hPj) σ =
      evalCmd I (.whileLoop b s) (.whileLoop hb hs) δ0 :=
    (evalCmd_seq_pure I hs1).trans (evalCmd_seq_pure I hs2)
  rw [hpref, evalCmd_whileLoop I hb hs δ0]
  let st (q : ℕ) : State Γ :=
    (σ.setVar hPj (q : ℤ)).setVar hPi ((i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ))
  let Inv : State Γ → Prop := fun δ ↦ ∃ q : ℕ, q ≤ j.val ∧ δ = st q
  let μ : State Γ → ℕ := fun δ ↦ (δ.getVar hPi : ℤ).toNat
  have hguard : ∀ δ, Inv δ →
      Flat.bot ∉ evalTerm I b hb δ ∧ Flat.val .uu ∉ evalTerm I b hb δ := by
    intro δ _
    rw [evalTerm_intLe I (.intLit (d.val : ℤ)) (.var hPi)
      (evalTerm_intLit I (d.val : ℤ) δ) (evalTerm_var I hPi δ)]
    by_cases h : (d.val : ℤ) ≤ (δ.getVar hPi : ℤ) <;> simp [intLeK_def, h, PlotkinFlat.mem_pure_iff]
  have hstep : ∀ δ, Inv δ → Flat.val .tt ∈ evalTerm I b hb δ →
      Flat.bot ∉ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd I s hs δ) ∧
      ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
        (evalCmd I s hs δ) → Inv δ' ∧ μ δ' < μ δ := by
    intro δ ⟨q, hqj, hδeq⟩ htt; subst hδeq
    have hgpi : (st q).getVar hPi = (i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) :=
      State.getVar_setVar_self _ hPi _
    have hgpj : (st q).getVar hPj = (q : ℤ) := by
      dsimp only [st]; rw [State.getVar_setVar_ne _ hPi hPj h23, State.getVar_setVar_self]
    rw [evalTerm_intLe I (.intLit (d.val : ℤ)) (.var hPi)
      (evalTerm_intLit I (d.val : ℤ) (st q)) (evalTerm_var I hPi (st q)),
      hgpi, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
    have hdle : (d.val : ℤ) ≤ (i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) := by
      by_contra h; simp [intLeK_def, h] at htt
    have hqlt : q < j.val := by
      have hi := i.isLt
      by_contra hge
      have h0 : j.val - q = 0 := by omega
      rw [h0] at hdle; simp at hdle; omega
    have hsub_eq : ((i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ)) - (d.val : ℤ) =
        (i.val : ℤ) + (d.val : ℤ) * ((j.val - (q + 1) : ℕ) : ℤ) := by
      have h1 : (j.val - q : ℕ) = (j.val - (q + 1)) + 1 := by omega
      rw [h1]; push_cast; ring
    have ha1 : evalCmd I (.assign vPi ((Term.var vPi).sub (.intLit (d.val : ℤ))))
        (.assign (HasType.sub_int (.var hPi) (.intLit (d.val : ℤ))) hPi) (st q) =
        PlotkinFlat.pure ((st q).setVar hPi
          ((i.val : ℤ) + (d.val : ℤ) * ((j.val - (q + 1) : ℕ) : ℤ))) := by
      have h := evalCmd_assign_pure I hPi
        (evalTerm_sub_int I (.var hPi) (.intLit (d.val : ℤ))
          (evalTerm_var I hPi (st q)) (evalTerm_intLit I (d.val : ℤ) (st q)))
      rwa [hgpi, hsub_eq] at h
    have ha2 : evalCmd I (.assign vPj (.binOp .add (.var vPj) (.intLit 1)))
        (.assign (.binOp .addInt (.var hPj) (.intLit 1)) hPj)
        ((st q).setVar hPi ((i.val : ℤ) + (d.val : ℤ) * ((j.val - (q + 1) : ℕ) : ℤ))) =
        PlotkinFlat.pure (st (q + 1)) := by
      have hv : evalTerm I (.var vPj) (.var hPj)
          ((st q).setVar hPi ((i.val : ℤ) + (d.val : ℤ) * ((j.val - (q + 1) : ℕ) : ℤ))) =
          PlotkinFlat.pure (q : ℤ) := by
        rw [evalTerm_var I hPj, State.getVar_setVar_ne _ hPi hPj h23, hgpj]
      have h := evalCmd_assign_pure I hPj
        (evalTerm_add_int I (.var hPj) (.intLit 1) hv (evalTerm_intLit I 1 _))
      have hst_eq : ((st q).setVar hPi
          ((i.val : ℤ) + (d.val : ℤ) * ((j.val - (q + 1) : ℕ) : ℤ))).setVar hPj ((q : ℤ) + 1) =
          st (q + 1) := by
        dsimp only [st]
        rw [State.setVar_setVar_self, State.setVar_setVar_comm _ hPi hPj h23,
          State.setVar_setVar_self]
        push_cast; rfl
      rwa [hst_eq] at h
    rw [evalCmd_seq_pure I ha1, ha2, PlotkinFlat.ext_pure, State.restrictEq_refl]
    refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ' hδ' ↦ ?_⟩
    have := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ'); subst this
    refine ⟨⟨q + 1, by omega, rfl⟩, ?_⟩
    dsimp only [μ]
    have hgpi' : (st (q + 1)).getVar hPi =
        (i.val : ℤ) + (d.val : ℤ) * ((j.val - (q + 1) : ℕ) : ℤ) :=
      State.getVar_setVar_self _ hPi _
    rw [hgpi, hgpi']
    have hdpos := d.pos
    have : (j.val - (q + 1) : ℕ) < (j.val - q : ℕ) := by omega
    have hmul_lt : d.val * (j.val - (q + 1)) < d.val * (j.val - q) :=
      Nat.mul_lt_mul_of_pos_left this hdpos
    omega
  have hzero : ∀ δ, Inv δ → μ δ = 0 → Flat.val .tt ∉ evalTerm I b hb δ := by
    intro δ ⟨q, _, hδeq⟩ hμ htt; subst hδeq
    have hgpi : (st q).getVar hPi = (i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) :=
      State.getVar_setVar_self _ hPi _
    rw [evalTerm_intLe I (.intLit (d.val : ℤ)) (.var hPi)
      (evalTerm_intLit I (d.val : ℤ) (st q)) (evalTerm_var I hPi (st q)),
      hgpi, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
    have hdle : (d.val : ℤ) ≤ (i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) := by
      by_contra h; simp [intLeK_def, h] at htt
    dsimp only [μ] at hμ; rw [hgpi] at hμ; have := d.pos; omega
  have hloop := whileLfp_terminating_invariant (evalTerm I b hb)
    (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
      (evalCmd I s hs δ)) Inv μ hguard hstep hzero δ0 ⟨0, Nat.zero_le _, by simp [st, δ0]⟩
  apply PlotkinFlat.ext_set; intro c
  rw [PlotkinFlat.mem_pure_iff]
  cases c with
  | bot => exact iff_of_false hloop.1 (by simp)
  | val δ =>
    have hstj : st j.val = (σ.setVar hPj (j.val : ℤ)).setVar hPi (i.val : ℤ) := by
      simp [st]
    constructor
    · intro hδ
      obtain ⟨⟨q, hqj, hδeq⟩, hff⟩ := hloop.2 δ hδ
      subst hδeq
      have hgpi : (st q).getVar hPi = (i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) :=
        State.getVar_setVar_self _ hPi _
      rw [evalTerm_intLe I (.intLit (d.val : ℤ)) (.var hPi)
        (evalTerm_intLit I (d.val : ℤ) (st q)) (evalTerm_var I hPi (st q)),
        hgpi, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hff
      have hdgt : (i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) < (d.val : ℤ) := by
        by_contra h; push Not at h; simp [intLeK_def, h] at hff
      have hqeq : q = j.val := by
        by_contra hne
        have hpos : 1 ≤ j.val - q := by omega
        have : (d.val : ℤ) ≤ (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) := by
          have : 1 ≤ ((j.val - q : ℕ) : ℤ) := by exact_mod_cast hpos
          nlinarith [d.pos]
        omega
      subst hqeq; rw [hstj]
    · intro heq
      have := Flat.val.inj heq; subst this
      obtain ⟨c, hc⟩ := (PlotkinFlat.whileLfp (evalTerm I b hb)
        (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hs.exists_append γ))
          (evalCmd I s hs δ)) δ0).nonempty
      cases c with
      | bot => exact absurd hc hloop.1
      | val γ =>
        obtain ⟨⟨q, hqj, hγeq⟩, hff⟩ := hloop.2 γ hc
        subst hγeq
        have hgpi : (st q).getVar hPi = (i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) :=
          State.getVar_setVar_self _ hPi _
        rw [evalTerm_intLe I (.intLit (d.val : ℤ)) (.var hPi)
          (evalTerm_intLit I (d.val : ℤ) (st q)) (evalTerm_var I hPi (st q)),
          hgpi, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hff
        have hdgt : (i.val : ℤ) + (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) < (d.val : ℤ) := by
          by_contra h; push Not at h; simp [intLeK_def, h] at hff
        have hqeq : q = j.val := by
          by_contra hne
          have hpos : 1 ≤ j.val - q := by omega
          have : (d.val : ℤ) ≤ (d.val : ℤ) * ((j.val - q : ℕ) : ℤ) := by
            have : 1 ≤ ((j.val - q : ℕ) : ℤ) := by exact_mod_cast hpos
            nlinarith [d.pos]
          omega
        subst hqeq; rwa [hstj] at hc

end LoopHelpers

/-! ### 3. Algorithm 7 (`Pivot_d`, Figure `fig:pivot`, Equation `eqn:Pivot`) -/

section PivotProgram

/-- **Equation (`eqn:Pivot`)** (`lmcs_final.tex` lines 1931–1934): set of encoded nonzero pivot
indices `i + d * j` in the lower-right `(d - k) × (d - k)` submatrix of `A`, lifted via
`X_{⊥}` to `Set (Flat ℤ)` (`{⊥}` when empty). -/
def pivotSpec (d : ℕ+) (a : Fin (matDim d).val → ℝ) (k : ℤ) : Set (Flat ℤ) :=
  {c | (∃ i j : Fin d.val, k ≤ (i.val : ℤ) ∧ k ≤ (j.val : ℤ) ∧
         arrToMat d a i j ≠ 0 ∧ c = Flat.val ((i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ))) ∨
       (c = Flat.bot ∧ ∀ i j : Fin d.val, k ≤ (i.val : ℤ) → k ≤ (j.val : ℤ) →
         arrToMat d a i j = 0)}

/-- Typing context of `pivotProg d`: `(A=0, k=1, i0=2, j0=3, x=4, i=5, j=6)`. -/
abbrev pivotCtx (d : ℕ+) : Ctx :=
  [(0, .realArr (matDim d)), (1, .int), (2, .int), (3, .int), (4, .real), (5, .int), (6, .int)]

/-- **Algorithm 7 (`Pivot_d`, Figure `fig:pivot`)**: `ERC₀` integer program searching for a nonzero
pivot in the lower-right `(d - k) × (d - k)` submatrix and returning `i₀ + d * j₀`. -/
def pivotProg (d : ℕ+) : IntProgram ExtSig.empty where
  inputs := [(0, .realArr (matDim d)), (1, .int)]
  body :=
    .seq (.letDecl 2 .int (.var 1)) <|
    .seq (.letDecl 3 .int (.var 1)) <|
    .seq (.letDecl 4 .real (Term.intReal 0)) <|
    .seq (.letDecl 5 .int (.intLit 0)) <|
    .seq (.letDecl 6 .int (.intLit 0)) <|
    .seq
      (forLoop 5 (.var 1) (.intLit ((d.val : ℤ) - 1))
        (forLoop 6 (.var 1) (.intLit ((d.val : ℤ) - 1))
          (.assign 4 (Term.maxReal (.var 4) (matGetTerm d 0 (.var 5) (.var 6)).absReal))))
      (forLoop 5 (.var 1) (.intLit ((d.val : ℤ) - 1))
        (forLoop 6 (.var 1) (.intLit ((d.val : ℤ) - 1))
          (Cmd.ifThen
            (.binOp .intEq
              (.choose
                [.binOp .realLt (matGetTerm d 0 (.var 5) (.var 6)).absReal (.var 4),
                 .binOp .realLt ((Term.var 4).div termTwo)
                   (matGetTerm d 0 (.var 5) (.var 6)).absReal])
              (.intLit 1))
            (.seq (.assign 2 (.var 5)) (.assign 3 (.var 6))))))
  ret := matIdxTerm d (.var 2) (.var 3)

private lemma pivotPhase1_wf (d : ℕ+) :
    CmdWellFormed (sig := ExtSig.empty) (pivotCtx d)
      (forLoop 5 (.var 1) (.intLit ((d.val : ℤ) - 1))
        (forLoop 6 (.var 1) (.intLit ((d.val : ℤ) - 1))
          (.assign 4 (Term.maxReal (.var 4) (matGetTerm d 0 (.var 5) (.var 6)).absReal))))
      (pivotCtx d) :=
  forLoop_wellFormed rfl (.var rfl) (.intLit _)
    (forLoop_wellFormed rfl (.var rfl) (.intLit _)
      (.assign (HasType.maxReal (.var rfl)
        (HasType.absReal (hasType_matGetTerm d rfl (.var rfl) (.var rfl))))
        rfl))

private lemma pivotPhase2_wf (d : ℕ+) :
    CmdWellFormed (sig := ExtSig.empty) (pivotCtx d)
      (forLoop 5 (.var 1) (.intLit ((d.val : ℤ) - 1))
        (forLoop 6 (.var 1) (.intLit ((d.val : ℤ) - 1))
          (Cmd.ifThen
            (.binOp .intEq
              (.choose
                [.binOp .realLt (matGetTerm d 0 (.var 5) (.var 6)).absReal (.var 4),
                 .binOp .realLt ((Term.var 4).div termTwo)
                   (matGetTerm d 0 (.var 5) (.var 6)).absReal])
              (.intLit 1))
            (.seq (.assign 2 (.var 5)) (.assign 3 (.var 6))))))
      (pivotCtx d) := by
  refine forLoop_wellFormed rfl (.var rfl) (.intLit _)
    (forLoop_wellFormed rfl (.var rfl) (.intLit _)
      (.ite (.binOp .intEq (.choose fun t ht ↦ ?_) (.intLit 1))
        (.seq (.assign (.var rfl) rfl) (.assign (.var rfl) rfl))
        (.skip _)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact .binOp .realLt
      (HasType.absReal (hasType_matGetTerm d rfl (.var rfl) (.var rfl)))
      (.var rfl)
  · exact .binOp .realLt (HasType.div_real (.var rfl) (hasType_termTwo _))
      (HasType.absReal (hasType_matGetTerm d rfl (.var rfl) (.var rfl)))

theorem pivotProg_wellTyped (d : ℕ+) : (pivotProg d).WellTyped := by
  refine ⟨by simp [inputCtx_def, Ctx.NoDup_def, Ctx.dom_def, pivotProg], pivotCtx d, ?_,
    hasType_matIdxTerm d (.var rfl) (.var rfl)⟩
  exact .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (.var rfl)) <|
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (.var rfl)) <|
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (HasType.intReal _ 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (pivotPhase1_wf d) (pivotPhase2_wf d)

/-- Exact operational soundness of `Pivot_d` whenever the lower-right submatrix has a nonzero entry:
no `⊥` occurs and every returned integer equals `i₀ + d * j₀` for some `k ≤ i₀, j₀ < d` with
`A[i₀, j₀] ≠ 0`. -/
theorem denoteIntProg_pivotProg_nonempty (d : ℕ+) (a : Fin (matDim d).val → ℝ) (k : ℤ)
    (hk0 : 0 ≤ k) (hgood : ∃ i j : Fin d.val, k ≤ (i.val : ℤ) ∧ k ≤ (j.val : ℤ) ∧
      arrToMat d a i j ≠ 0) :
    Flat.bot ∉ denoteIntProg ExtInterp.empty (pivotProg d) (pivotProg_wellTyped d) (a, k, ()) ∧
    ∀ z : ℤ, Flat.val z ∈
        denoteIntProg ExtInterp.empty (pivotProg d) (pivotProg_wellTyped d) (a, k, ()) →
      ∃ i j : Fin d.val, k ≤ (i.val : ℤ) ∧ k ≤ (j.val : ℤ) ∧
        arrToMat d a i j ≠ 0 ∧ z = (i.val : ℤ) + (d.val : ℤ) * (j.val : ℤ) := by
  obtain ⟨iW, jW, hiW, hjW, hWne⟩ := hgood
  have hkd : k < (d.val : ℤ) := lt_of_le_of_lt hiW (by exact_mod_cast iW.isLt)
  have hbody : CmdWellFormed (inputCtx (pivotProg d).inputs) (pivotProg d).body (pivotCtx d) :=
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (.var rfl)) <|
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (.var rfl)) <|
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (HasType.intReal _ 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (.letDecl (by simp [inputCtx_def, pivotProg, Ctx.dom_def]) (.intLit 0)) <|
    .seq (pivotPhase1_wf d) (pivotPhase2_wf d)
  have hret : HasType (pivotCtx d) (pivotProg d).ret .int :=
    hasType_matIdxTerm d (.var rfl) (.var rfl)
  rw [denoteIntProg_eq ExtInterp.empty (pivotProg d) (pivotProg_wellTyped d) hbody hret (a, k, ())]
  let Γ0 := inputCtx (pivotProg d).inputs
  let Γ1 := Γ0 ++ [(2, Ty.int)]
  let Γ2 := Γ1 ++ [(3, Ty.int)]
  let Γ3 := Γ2 ++ [(4, Ty.real)]
  let Γ4 := Γ3 ++ [(5, Ty.int)]
  set σ0 : State Γ0 := stateOfTuple (pivotProg d).inputs (a, k, ())
  set σ1 : State Γ1 := σ0.extend (τ := Ty.int) 2 k
  set σ2 : State Γ2 := σ1.extend (τ := Ty.int) 3 k
  set σ3 : State Γ3 := σ2.extend (τ := Ty.real) 4 0
  set σ4 : State Γ4 := σ3.extend (τ := Ty.int) 5 0
  set δ0 : State (pivotCtx d) := σ4.extend (τ := Ty.int) 6 0
  have hga0 : σ0.getVar (rfl : Γ0.lookup 0 = some (.realArr (matDim d))) = a := by
    rw [State.getVar_eq_at σ0 (rfl : Γ0.lookup 0 = some (.realArr (matDim d)))
      (i := ⟨0, by simp [Γ0, inputCtx_def, pivotProg]⟩) rfl rfl]; rfl
  have hgk0 : σ0.getVar (rfl : Γ0.lookup 1 = some .int) = k := by
    rw [State.getVar_eq_at σ0 (rfl : Γ0.lookup 1 = some .int)
      (i := ⟨1, by simp [Γ0, inputCtx_def, pivotProg]⟩) rfl rfl]; rfl
  have hs1 : evalCmd ExtInterp.empty (.letDecl 2 .int (.var 1))
      (.letDecl (by simp [Γ0, inputCtx_def, pivotProg, Ctx.dom_def] : (2 : Var) ∉ Γ0.dom)
        (.var (rfl : Γ0.lookup 1 = some .int))) σ0 = PlotkinFlat.pure σ1 :=
    evalCmd_letDecl_pure ExtInterp.empty
      (by simp [Γ0, inputCtx_def, pivotProg, Ctx.dom_def] : (2 : Var) ∉ Γ0.dom)
      (ht := .var (rfl : Γ0.lookup 1 = some .int))
      (by rw [evalTerm_var ExtInterp.empty (rfl : Γ0.lookup 1 = some .int), hgk0])
  have hs2 : evalCmd ExtInterp.empty (.letDecl 3 .int (.var 1))
      (.letDecl (by simp [Γ1, Γ0, inputCtx_def, pivotProg, Ctx.dom_def] : (3 : Var) ∉ Γ1.dom)
        (.var (rfl : Γ1.lookup 1 = some .int))) σ1 = PlotkinFlat.pure σ2 :=
    evalCmd_letDecl_pure ExtInterp.empty
      (by simp [Γ1, Γ0, inputCtx_def, pivotProg, Ctx.dom_def] : (3 : Var) ∉ Γ1.dom)
      (ht := .var (rfl : Γ1.lookup 1 = some .int))
      ((evalTerm_var ExtInterp.empty (rfl : Γ1.lookup 1 = some .int) σ1).trans <|
        congrArg PlotkinFlat.pure <|
          (State.getVar_extend_left (x := 2) (τ := Ty.int) σ0
            (rfl : Γ0.lookup 1 = some Ty.int) k).trans hgk0)
  have hs3 : evalCmd ExtInterp.empty (.letDecl 4 .real (Term.intReal 0))
      (.letDecl (by simp [Γ2, Γ1, Γ0, inputCtx_def, pivotProg, Ctx.dom_def] : (4 : Var) ∉ Γ2.dom)
        (HasType.intReal _ 0)) σ2 = PlotkinFlat.pure σ3 := by
    have h := evalCmd_letDecl_pure ExtInterp.empty
      (by simp [Γ2, Γ1, Γ0, inputCtx_def, pivotProg, Ctx.dom_def] : (4 : Var) ∉ Γ2.dom)
      (evalTerm_intReal ExtInterp.empty 0 σ2)
    simpa [σ3] using h
  have hs4 := evalCmd_letDecl_pure ExtInterp.empty
    (by simp [Γ3, Γ2, Γ1, Γ0, inputCtx_def, pivotProg, Ctx.dom_def] : (5 : Var) ∉ Γ3.dom)
    (evalTerm_intLit ExtInterp.empty 0 σ3)
  have hs5 := evalCmd_letDecl_pure ExtInterp.empty
    (by simp [Γ4, Γ3, Γ2, Γ1, Γ0, inputCtx_def, pivotProg, Ctx.dom_def] : (6 : Var) ∉ Γ4.dom)
    (evalTerm_intLit ExtInterp.empty 0 σ4)
  have hpref : evalCmd ExtInterp.empty (pivotProg d).body hbody σ0 =
      evalCmd ExtInterp.empty (.seq _ _) (.seq (pivotPhase1_wf d) (pivotPhase2_wf d)) δ0 :=
    (evalCmd_seq_pure ExtInterp.empty hs1).trans <|
    (evalCmd_seq_pure ExtInterp.empty hs2).trans <|
    (evalCmd_seq_pure ExtInterp.empty hs3).trans <|
    (evalCmd_seq_pure ExtInterp.empty hs4).trans <|
    evalCmd_seq_pure ExtInterp.empty hs5
  rw [hpref]
  have hlA : (pivotCtx d).lookup 0 = some (.realArr (matDim d)) := rfl
  have hlk : (pivotCtx d).lookup 1 = some .int := rfl
  have hli0 : (pivotCtx d).lookup 2 = some .int := rfl
  have hlj0 : (pivotCtx d).lookup 3 = some .int := rfl
  have hlx : (pivotCtx d).lookup 4 = some .real := rfl
  have hli : (pivotCtx d).lookup 5 = some .int := rfl
  have hlj : (pivotCtx d).lookup 6 = some .int := rfl
  have hδ0A : δ0.getVar hlA = a :=
    (State.getVar_extend_left σ4 (rfl : Γ4.lookup 0 = some (.realArr (matDim d))) _).trans <|
    (State.getVar_extend_left σ3 (rfl : Γ3.lookup 0 = some (.realArr (matDim d))) _).trans <|
    (State.getVar_extend_left σ2 (rfl : Γ2.lookup 0 = some (.realArr (matDim d))) _).trans <|
    (State.getVar_extend_left σ1 (rfl : Γ1.lookup 0 = some (.realArr (matDim d))) _).trans <|
    (State.getVar_extend_left σ0 (rfl : Γ0.lookup 0 = some (.realArr (matDim d))) _).trans
      hga0
  have hδ0k : δ0.getVar hlk = k :=
    (State.getVar_extend_left σ4 (rfl : Γ4.lookup 1 = some .int) _).trans <|
    (State.getVar_extend_left σ3 (rfl : Γ3.lookup 1 = some .int) _).trans <|
    (State.getVar_extend_left σ2 (rfl : Γ2.lookup 1 = some .int) _).trans <|
    (State.getVar_extend_left σ1 (rfl : Γ1.lookup 1 = some .int) _).trans <|
    (State.getVar_extend_left σ0 (rfl : Γ0.lookup 1 = some .int) _).trans hgk0
  have hδ0x : δ0.getVar hlx = (0 : ℝ) :=
    (State.getVar_extend_left σ4 (rfl : Γ4.lookup 4 = some .real) _).trans <|
    (State.getVar_extend_left σ3 (rfl : Γ3.lookup 4 = some .real) _).trans <|
    State.getVar_extend_self (x := 4) (τ := Ty.real) σ2
      (by simp [Γ2, Γ1, Γ0, inputCtx_def, pivotProg, Ctx.dom_def]) 0
  -- Phase 1: compute x = max_{k ≤ i, j < d} |A[i, j]|
  let subMax (mI mJ : ℤ) : Prop := True
  let P1Inv (mI : ℤ) (δ : State (pivotCtx d)) : Prop :=
    δ.getVar hlA = a ∧ δ.getVar hlk = k ∧ 0 ≤ (δ.getVar hlx : ℝ) ∧
    (∀ i j : Fin d.val, k ≤ (i.val : ℤ) → (i.val : ℤ) < mI → k ≤ (j.val : ℤ) →
      |arrToMat d a i j| ≤ (δ.getVar hlx : ℝ)) ∧
    ((δ.getVar hlx : ℝ) = 0 ∨ ∃ i j : Fin d.val, k ≤ (i.val : ℤ) ∧ (i.val : ℤ) < mI ∧
      k ≤ (j.val : ℤ) ∧ |arrToMat d a i j| = (δ.getVar hlx : ℝ))
  have hph1 : Flat.bot ∉ evalCmd ExtInterp.empty _ (pivotPhase1_wf d) δ0 ∧
      ∀ δ1, Flat.val δ1 ∈ evalCmd ExtInterp.empty _ (pivotPhase1_wf d) δ0 →
        P1Inv (d.val : ℤ) δ1 := by
    have hmax_eq : max k ((d.val : ℤ) - 1 + 1) = (d.val : ℤ) := by omega
    have h := evalCmd_forLoop_inv ExtInterp.empty hli (.var hlk) (.intLit ((d.val : ℤ) - 1))
      (forLoop_wellFormed hlj (.var hlk) (.intLit ((d.val : ℤ) - 1))
        (.assign (HasType.maxReal (.var hlx) (HasType.absReal (hasType_matGetTerm d hlA
          (.var hli) (.var hlj)))) hlx))
      (by rw [evalTerm_var ExtInterp.empty hlk, hδ0k])
      P1Inv
      ⟨by rw [State.getVar_setVar_ne _ hli hlA (by decide), hδ0A],
       by rw [State.getVar_setVar_ne _ hli hlk (by decide), hδ0k],
       by rw [State.getVar_setVar_ne _ hli hlx (by decide), hδ0x],
       fun i _ h1 h2 _ ↦ by omega,
       Or.inl (by rw [State.getVar_setVar_ne _ hli hlx (by decide), hδ0x])⟩
      (fun _ δ _ _ ↦ evalTerm_intLit ExtInterp.empty _ δ)
      (fun mI hmI_lo hmI_hi δ ⟨hA', hk', hx0, hle, hach⟩ hgi ↦ by
        have hmI_lt : mI.toNat < d.val := by omega
        let fi : Fin d.val := ⟨mI.toNat, hmI_lt⟩
        have hfi_val : (fi.val : ℤ) = mI := by dsimp only [fi]; omega
        let P1In (mJ : ℤ) (γ : State (pivotCtx d)) : Prop :=
          γ.getVar hlA = a ∧ γ.getVar hlk = k ∧ γ.getVar hli = mI ∧ 0 ≤ (γ.getVar hlx : ℝ) ∧
          (∀ i j : Fin d.val, k ≤ (i.val : ℤ) → (i.val : ℤ) < mI → k ≤ (j.val : ℤ) →
            |arrToMat d a i j| ≤ (γ.getVar hlx : ℝ)) ∧
          (∀ j : Fin d.val, k ≤ (j.val : ℤ) → (j.val : ℤ) < mJ →
            |arrToMat d a fi j| ≤ (γ.getVar hlx : ℝ)) ∧
          ((γ.getVar hlx : ℝ) = 0 ∨
            (∃ i j : Fin d.val, k ≤ (i.val : ℤ) ∧ (i.val : ℤ) < mI ∧
              k ≤ (j.val : ℤ) ∧ |arrToMat d a i j| = (γ.getVar hlx : ℝ)) ∨
            (∃ j : Fin d.val, k ≤ (j.val : ℤ) ∧ (j.val : ℤ) < mJ ∧
              |arrToMat d a fi j| = (γ.getVar hlx : ℝ)))
        have hin := evalCmd_forLoop_inv ExtInterp.empty hlj (.var hlk) (.intLit ((d.val : ℤ) - 1))
          (.assign (HasType.maxReal (.var hlx) (HasType.absReal (hasType_matGetTerm d hlA
            (.var hli) (.var hlj)))) hlx)
          (by rw [evalTerm_var ExtInterp.empty hlk, hk'])
          P1In
          ⟨by rw [State.getVar_setVar_ne _ hlj hlA (by decide), hA'],
           by rw [State.getVar_setVar_ne _ hlj hlk (by decide), hk'],
           by rw [State.getVar_setVar_ne _ hlj hli (by decide), hgi],
           by rw [State.getVar_setVar_ne _ hlj hlx (by decide)]; exact hx0,
           fun i j h1 h2 h3 ↦ by
             rw [State.getVar_setVar_ne _ hlj hlx (by decide)]; exact hle i j h1 h2 h3,
           fun j h1 h2 ↦ by omega,
           by
             rw [State.getVar_setVar_ne _ hlj hlx (by decide)]
             rcases hach with h0 | hex
             · exact Or.inl h0
             · exact Or.inr (Or.inl hex)⟩
          (fun _ γ _ _ ↦ evalTerm_intLit ExtInterp.empty _ γ)
          (fun mJ hmJ_lo hmJ_hi γ ⟨hA'', hk'', hi'', hx0', hle1, hle2, hach'⟩ hgj ↦ by
            let fj : Fin d.val := ⟨mJ.toNat, by omega⟩
            have hfj_val : (fj.val : ℤ) = mJ := by dsimp only [fj]; omega
            have eGet : evalTerm ExtInterp.empty (matGetTerm d 0 (.var 5) (.var 6))
                (hasType_matGetTerm d hlA (.var hli) (.var hlj)) γ =
                PlotkinFlat.pure (arrToMat d a fi fj) := by
              have h1 := evalTerm_matGetTerm ExtInterp.empty d hlA (.var hli) (.var hlj)
                (i := fi) (j := fj)
                (by rw [evalTerm_var ExtInterp.empty hli, hi'', hfi_val])
                (by rw [evalTerm_var ExtInterp.empty hlj, hgj, hfj_val])
              rwa [hA''] at h1
            have eMax := evalTerm_maxReal ExtInterp.empty (.var hlx)
              (HasType.absReal (hasType_matGetTerm d hlA (.var hli) (.var hlj)))
              (evalTerm_var ExtInterp.empty hlx γ)
              (evalTerm_absReal ExtInterp.empty _ eGet)
            have hass := evalCmd_assign_pure ExtInterp.empty hlx eMax
            rw [hass]
            refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun γ' hγ' ↦ ?_⟩
            have := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hγ'); subst this
            set nx : ℝ := max (γ.getVar hlx : ℝ) |arrToMat d a fi fj|
            have hgA3 : ((γ.setVar hlx nx).setVar hlj (mJ + 1)).getVar hlA = a := by
              rw [State.getVar_setVar_ne _ hlj hlA (by decide),
                State.getVar_setVar_ne _ hlx hlA (by decide), hA'']
            have hgk3 : ((γ.setVar hlx nx).setVar hlj (mJ + 1)).getVar hlk = k := by
              rw [State.getVar_setVar_ne _ hlj hlk (by decide),
                State.getVar_setVar_ne _ hlx hlk (by decide), hk'']
            have hgi3 : ((γ.setVar hlx nx).setVar hlj (mJ + 1)).getVar hli = mI := by
              rw [State.getVar_setVar_ne _ hlj hli (by decide),
                State.getVar_setVar_ne _ hlx hli (by decide), hi'']
            have hgx3 : ((γ.setVar hlx nx).setVar hlj (mJ + 1)).getVar hlx = nx := by
              rw [State.getVar_setVar_ne _ hlj hlx (by decide), State.getVar_setVar_self]
            refine ⟨by rw [State.getVar_setVar_ne _ hlx hlj (by decide), hgj],
              hgA3, hgk3, hgi3, by rw [hgx3]; exact le_trans hx0' (le_max_left _ _),
              fun i j h1 h2 h3 ↦ by
                rw [hgx3]; exact (hle1 i j h1 h2 h3).trans (le_max_left _ _),
              fun j h1 h2 ↦ by
                rw [hgx3]
                by_cases hjeq : (j.val : ℤ) = mJ
                · have : j = fj := Fin.ext (by omega)
                  subst this; exact le_max_right _ _
                · exact (hle2 j h1 (by omega)).trans (le_max_left _ _),
              ?_⟩
            rw [hgx3]; dsimp only [nx]
            rcases max_choice (γ.getVar hlx : ℝ) |arrToMat d a fi fj| with hL | hR
            · rw [hL]
              rcases hach' with h0 | hex1 | ⟨j', hj1, hj2, hj3⟩
              · exact Or.inl h0
              · exact Or.inr (Or.inl hex1)
              · exact Or.inr (Or.inr ⟨j', hj1, by omega, hj3⟩)
            · rw [hR]
              exact Or.inr (Or.inr ⟨fj, by omega, by omega, rfl⟩))
        refine ⟨hin.1, fun δ' hδ' ↦ ?_⟩
        obtain ⟨_, hA'', hk'', hi'', hx0', hle1, hle2, hach'⟩ := hin.2 δ' hδ'
        rw [hmax_eq] at hle2 hach'
        refine ⟨hi'',
          by rw [State.getVar_setVar_ne _ hli hlA (by decide), hA''],
          by rw [State.getVar_setVar_ne _ hli hlk (by decide), hk''],
          by rw [State.getVar_setVar_ne _ hli hlx (by decide)]; exact hx0',
          fun i j h1 h2 h3 ↦ by
            rw [State.getVar_setVar_ne _ hli hlx (by decide)]
            by_cases hieq : (i.val : ℤ) = mI
            · have : i = fi := Fin.ext (by omega)
              subst this; exact hle2 j h3 (by exact_mod_cast j.isLt)
            · exact hle1 i j h1 (by omega) h3,
          ?_⟩
        rw [State.getVar_setVar_ne _ hli hlx (by decide)]
        rcases hach' with h0 | ⟨i', j', h1, h2, h3, h4⟩ | ⟨j', h1, h2, h3⟩
        · exact Or.inl h0
        · exact Or.inr ⟨i', j', h1, by omega, h3, h4⟩
        · exact Or.inr ⟨fi, j', by omega, by omega, h1, h3⟩)
    exact ⟨h.1, fun δ1 hδ1 ↦ by rw [← hmax_eq]; exact (h.2 δ1 hδ1).2⟩
  -- Phase 2: scan (i, j) to find a pivot with |A[i, j]| > x / 2 > 0
  have hph2 : ∀ δ1, P1Inv (d.val : ℤ) δ1 →
      Flat.bot ∉ evalCmd ExtInterp.empty _ (pivotPhase2_wf d) δ1 ∧
      ∀ δ2, Flat.val δ2 ∈ evalCmd ExtInterp.empty _ (pivotPhase2_wf d) δ1 →
        ∃ i j : Fin d.val, k ≤ (i.val : ℤ) ∧ k ≤ (j.val : ℤ) ∧
          arrToMat d a i j ≠ 0 ∧ δ2.getVar hli0 = (i.val : ℤ) ∧
          δ2.getVar hlj0 = (j.val : ℤ) := by
    intro δ1 ⟨hA1, hk1, _, hle1, hach1⟩
    set xv : ℝ := δ1.getVar hlx
    have hxv_pos : 0 < xv :=
      lt_of_lt_of_le (abs_pos.mpr hWne)
        (hle1 iW jW hiW (by exact_mod_cast iW.isLt) hjW)
    obtain ⟨iStar, jStar, hiS, _, hjS, hStar⟩ :
        ∃ i j : Fin d.val, k ≤ (i.val : ℤ) ∧ (i.val : ℤ) < (d.val : ℤ) ∧
          k ≤ (j.val : ℤ) ∧ |arrToMat d a i j| = xv := by
      rcases hach1 with h0 | hex
      · exfalso; linarith
      · exact hex
    let GoodPiv (γ : State (pivotCtx d)) : Prop :=
      ∃ i j : Fin d.val, k ≤ (i.val : ℤ) ∧ k ≤ (j.val : ℤ) ∧
        arrToMat d a i j ≠ 0 ∧ γ.getVar hli0 = (i.val : ℤ) ∧ γ.getVar hlj0 = (j.val : ℤ)
    let P2Inv (mI : ℤ) (γ : State (pivotCtx d)) : Prop :=
      γ.getVar hlA = a ∧ γ.getVar hlk = k ∧ γ.getVar hlx = xv ∧
      ((iStar.val : ℤ) < mI → GoodPiv γ)
    have hmax_eq : max k ((d.val : ℤ) - 1 + 1) = (d.val : ℤ) := by omega
    have hbT : HasType (sig := ExtSig.empty) (pivotCtx d)
        (.binOp .intEq
          (.choose
            [.binOp .realLt (matGetTerm d 0 (.var 5) (.var 6)).absReal (.var 4),
             .binOp .realLt ((Term.var 4).div termTwo)
               (matGetTerm d 0 (.var 5) (.var 6)).absReal])
          (.intLit 1)) .kleene := by
      refine .binOp .intEq (.choose fun t ht ↦ ?_) (.intLit 1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact .binOp .realLt
          (HasType.absReal (hasType_matGetTerm d hlA (.var hli) (.var hlj))) (.var hlx)
      · exact .binOp .realLt (HasType.div_real (.var hlx) (hasType_termTwo _))
          (HasType.absReal (hasType_matGetTerm d hlA (.var hli) (.var hlj)))
    have hite_wf : CmdWellFormed (sig := ExtSig.empty) (pivotCtx d)
        (Cmd.ifThen
          (.binOp .intEq
            (.choose
              [.binOp .realLt (matGetTerm d 0 (.var 5) (.var 6)).absReal (.var 4),
               .binOp .realLt ((Term.var 4).div termTwo)
                 (matGetTerm d 0 (.var 5) (.var 6)).absReal])
            (.intLit 1))
          (.seq (.assign 2 (.var 5)) (.assign 3 (.var 6)))) (pivotCtx d) :=
      .ite hbT (.seq (.assign (.var hli) hli0) (.assign (.var hlj) hlj0)) (.skip _)
    have h := evalCmd_forLoop_inv ExtInterp.empty hli (.var hlk) (.intLit ((d.val : ℤ) - 1))
      (forLoop_wellFormed hlj (.var hlk) (.intLit ((d.val : ℤ) - 1)) hite_wf)
      (by rw [evalTerm_var ExtInterp.empty hlk, hk1])
      P2Inv
      ⟨by rw [State.getVar_setVar_ne _ hli hlA (by decide), hA1],
       by rw [State.getVar_setVar_ne _ hli hlk (by decide), hk1],
       by rw [State.getVar_setVar_ne _ hli hlx (by decide)],
       fun hlt ↦ by omega⟩
      (fun _ γ _ _ ↦ evalTerm_intLit ExtInterp.empty _ γ)
      (fun mI hmI_lo hmI_hi γ ⟨hA', hk', hx', hgoodI⟩ hgi ↦ by
        let fi : Fin d.val := ⟨mI.toNat, by omega⟩
        have hfi_val : (fi.val : ℤ) = mI := by dsimp only [fi]; omega
        let P2In (mJ : ℤ) (η : State (pivotCtx d)) : Prop :=
          η.getVar hlA = a ∧ η.getVar hlk = k ∧ η.getVar hlx = xv ∧ η.getVar hli = mI ∧
          (((iStar.val : ℤ) < mI ∨ ((iStar.val : ℤ) = mI ∧ (jStar.val : ℤ) < mJ)) → GoodPiv η)
        have hin := evalCmd_forLoop_inv ExtInterp.empty hlj (.var hlk) (.intLit ((d.val : ℤ) - 1))
          hite_wf
          (by rw [evalTerm_var ExtInterp.empty hlk, hk'])
          P2In
          ⟨by rw [State.getVar_setVar_ne _ hlj hlA (by decide), hA'],
           by rw [State.getVar_setVar_ne _ hlj hlk (by decide), hk'],
           by rw [State.getVar_setVar_ne _ hlj hlx (by decide), hx'],
           by rw [State.getVar_setVar_ne _ hlj hli (by decide), hgi],
           fun hcond ↦ by
             have hlt : (iStar.val : ℤ) < mI := by
               rcases hcond with h1 | ⟨_, h2⟩
               · exact h1
               · omega
             obtain ⟨i', j', h1, h2, h3, h4, h5⟩ := hgoodI hlt
             exact ⟨i', j', h1, h2, h3,
               by rw [State.getVar_setVar_ne _ hlj hli0 (by decide), h4],
               by rw [State.getVar_setVar_ne _ hlj hlj0 (by decide), h5]⟩⟩
          (fun _ η _ _ ↦ evalTerm_intLit ExtInterp.empty _ η)
          (fun mJ hmJ_lo hmJ_hi η ⟨hA'', hk'', hx'', hi'', hgoodJ⟩ hgj ↦ by
            let fj : Fin d.val := ⟨mJ.toNat, by omega⟩
            have hfj_val : (fj.val : ℤ) = mJ := by dsimp only [fj]; omega
            have eGet : evalTerm ExtInterp.empty (matGetTerm d 0 (.var 5) (.var 6))
                (hasType_matGetTerm d hlA (.var hli) (.var hlj)) η =
                PlotkinFlat.pure (arrToMat d a fi fj) := by
              have h1 := evalTerm_matGetTerm ExtInterp.empty d hlA (.var hli) (.var hlj)
                (i := fi) (j := fj)
                (by rw [evalTerm_var ExtInterp.empty hli, hi'', hfi_val])
                (by rw [evalTerm_var ExtInterp.empty hlj, hgj, hfj_val])
              rwa [hA''] at h1
            have eAbs := evalTerm_absReal ExtInterp.empty _ eGet
            have e0 := evalTerm_realLt ExtInterp.empty _ (.var hlx) eAbs
              (by rw [evalTerm_var ExtInterp.empty hlx, hx''])
            have e1 := evalTerm_realLt ExtInterp.empty
              (HasType.div_real (.var hlx) (hasType_termTwo _)) _
              (evalTerm_div_real ExtInterp.empty (.var hlx) (hasType_termTwo _)
                (by rw [evalTerm_var ExtInterp.empty hlx, hx''])
                (evalTerm_termTwo ExtInterp.empty η) (by norm_num)) eAbs
            have htot : ercLt |arrToMat d a fi fj| xv = .tt ∨
                ercLt (xv / 2) |arrToMat d a fi fj| = .tt := by
              by_cases hlt : |arrToMat d a fi fj| < xv
              · exact Or.inl ((ercLt_eq_tt_iff _ _).mpr hlt)
              · exact Or.inr ((ercLt_eq_tt_iff _ _).mpr (by linarith))
            have hc := evalTerm_choose2_eq_one ExtInterp.empty
              (.binOp .realLt (HasType.absReal (hasType_matGetTerm d hlA (.var hli) (.var hlj)))
                (.var hlx))
              (.binOp .realLt (HasType.div_real (.var hlx) (hasType_termTwo _))
                (HasType.absReal (hasType_matGetTerm d hlA (.var hli) (.var hlj))))
              (h := hbT) e0 e1 htot
            have hthen : evalCmd ExtInterp.empty (.seq (.assign 2 (.var 5)) (.assign 3 (.var 6)))
                (.seq (.assign (.var hli) hli0) (.assign (.var hlj) hlj0)) η =
                PlotkinFlat.pure ((η.setVar hli0 mI).setVar hlj0 mJ) := by
              have ha1 : evalCmd ExtInterp.empty (.assign 2 (.var 5)) (.assign (.var hli) hli0) η =
                  PlotkinFlat.pure (η.setVar hli0 mI) := by
                have h := evalCmd_assign_pure ExtInterp.empty hli0
                  (evalTerm_var ExtInterp.empty hli η)
                rwa [hi''] at h
              have ha2 : evalCmd ExtInterp.empty (.assign 3 (.var 6)) (.assign (.var hlj) hlj0)
                  (η.setVar hli0 mI) = PlotkinFlat.pure ((η.setVar hli0 mI).setVar hlj0 mJ) := by
                have hv : evalTerm ExtInterp.empty (.var 6) (.var hlj) (η.setVar hli0 mI) =
                    PlotkinFlat.pure mJ := by
                  rw [evalTerm_var ExtInterp.empty hlj,
                    State.getVar_setVar_ne _ hli0 hlj (by decide), hgj]
                exact evalCmd_assign_pure ExtInterp.empty hlj0 hv
              exact (evalCmd_seq_pure ExtInterp.empty ha1).trans ha2
            have helse : evalCmd ExtInterp.empty .skip (.skip (pivotCtx d)) η =
                PlotkinFlat.pure η := evalCmd_skip ExtInterp.empty η
            have hite_ev := evalCmd_ite ExtInterp.empty hbT
              (.seq (.assign (.var hli) hli0) (.assign (.var hlj) hlj0)) (.skip (pivotCtx d)) η
            change Flat.bot ∉ evalCmd ExtInterp.empty _
                (.ite hbT (.seq (.assign (.var hli) hli0) (.assign (.var hlj) hlj0))
                  (.skip (pivotCtx d))) η ∧
              ∀ δ', Flat.val δ' ∈ evalCmd ExtInterp.empty _
                (.ite hbT (.seq (.assign (.var hli) hli0) (.assign (.var hlj) hlj0))
                  (.skip (pivotCtx d))) η → _
            rw [hite_ev]
            refine ⟨?_, fun η' hη' ↦ ?_⟩
            · rw [PlotkinFlat.bot_mem_ext1_iff]; push Not
              refine ⟨hc.1, fun bval hbval ↦ ?_⟩
              cases bval with
              | uu => exact absurd hbval hc.2.1
              | tt =>
                rw [PlotkinFlat.semcond_tt, hthen, PlotkinFlat.ext_pure]
                simp [PlotkinFlat.mem_pure_iff]
              | ff =>
                rw [PlotkinFlat.semcond_ff, helse, PlotkinFlat.ext_pure]
                simp [PlotkinFlat.mem_pure_iff]
            · rw [PlotkinFlat.val_mem_ext1_iff] at hη'
              rcases hη' with ⟨bval, hbval, hmem⟩
              cases bval with
              | uu => exact absurd hbval hc.2.1
              | tt =>
                have hgt2 : xv / 2 < |arrToMat d a fi fj| :=
                  (ercLt_eq_tt_iff _ _).mp (hc.2.2.1.mp hbval)
                have hne : arrToMat d a fi fj ≠ 0 := by
                  intro h0; rw [h0, abs_zero] at hgt2; linarith
                rw [PlotkinFlat.semcond_tt, hthen, PlotkinFlat.ext_pure,
                  State.restrictEq_refl, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hmem
                subst hmem
                set η1 := (η.setVar hli0 mI).setVar hlj0 mJ
                refine ⟨by dsimp only [η1]; rw [State.getVar_setVar_ne _ hlj0 hlj (by decide),
                    State.getVar_setVar_ne _ hli0 hlj (by decide), hgj],
                  by dsimp only [η1]; rw [State.getVar_setVar_ne _ hlj hlA (by decide),
                    State.getVar_setVar_ne _ hlj0 hlA (by decide),
                    State.getVar_setVar_ne _ hli0 hlA (by decide), hA''],
                  by dsimp only [η1]; rw [State.getVar_setVar_ne _ hlj hlk (by decide),
                    State.getVar_setVar_ne _ hlj0 hlk (by decide),
                    State.getVar_setVar_ne _ hli0 hlk (by decide), hk''],
                  by dsimp only [η1]; rw [State.getVar_setVar_ne _ hlj hlx (by decide),
                    State.getVar_setVar_ne _ hlj0 hlx (by decide),
                    State.getVar_setVar_ne _ hli0 hlx (by decide), hx''],
                  by dsimp only [η1]; rw [State.getVar_setVar_ne _ hlj hli (by decide),
                    State.getVar_setVar_ne _ hlj0 hli (by decide),
                    State.getVar_setVar_ne _ hli0 hli (by decide), hi''],
                  fun _ ↦ ⟨fi, fj, by omega, by omega, hne,
                    by dsimp only [η1]; rw [State.getVar_setVar_ne _ hlj hli0 (by decide),
                      State.getVar_setVar_ne _ hlj0 hli0 (by decide),
                      State.getVar_setVar_self, hfi_val],
                    by dsimp only [η1]; rw [State.getVar_setVar_ne _ hlj hlj0 (by decide),
                      State.getVar_setVar_self, hfj_val]⟩⟩
              | ff =>
                have hltX : |arrToMat d a fi fj| < xv :=
                  (ercLt_eq_tt_iff _ _).mp (hc.2.2.2.mp hbval)
                rw [PlotkinFlat.semcond_ff, helse, PlotkinFlat.ext_pure,
                  State.restrictEq_refl, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hmem
                subst hmem
                refine ⟨hgj,
                  by rw [State.getVar_setVar_ne _ hlj hlA (by decide), hA''],
                  by rw [State.getVar_setVar_ne _ hlj hlk (by decide), hk''],
                  by rw [State.getVar_setVar_ne _ hlj hlx (by decide), hx''],
                  by rw [State.getVar_setVar_ne _ hlj hli (by decide), hi''],
                  fun hcond ↦ ?_⟩
                have hnotStar : ¬ (fi = iStar ∧ fj = jStar) := by
                  rintro ⟨hfi, hfj⟩; rw [hfi, hfj, hStar] at hltX; exact lt_irrefl _ hltX
                have hprev : (iStar.val : ℤ) < mI ∨
                    ((iStar.val : ℤ) = mI ∧ (jStar.val : ℤ) < mJ) := by
                  rcases hcond with h1 | ⟨h1, h2⟩
                  · exact Or.inl h1
                  · refine Or.inr ⟨h1, ?_⟩
                    by_contra hge
                    have hjeq : (jStar.val : ℤ) = mJ := by omega
                    exact hnotStar ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
                obtain ⟨i', j', h1, h2, h3, h4, h5⟩ := hgoodJ hprev
                exact ⟨i', j', h1, h2, h3,
                  by rw [State.getVar_setVar_ne _ hlj hli0 (by decide), h4],
                  by rw [State.getVar_setVar_ne _ hlj hlj0 (by decide), h5]⟩)
        refine ⟨hin.1, fun δ' hδ' ↦ ?_⟩
        obtain ⟨_, hA'', hk'', hx'', hi'', hgoodJ⟩ := hin.2 δ' hδ'
        rw [hmax_eq] at hgoodJ
        refine ⟨hi'',
          by rw [State.getVar_setVar_ne _ hli hlA (by decide), hA''],
          by rw [State.getVar_setVar_ne _ hli hlk (by decide), hk''],
          by rw [State.getVar_setVar_ne _ hli hlx (by decide), hx''],
          fun hlt ↦ ?_⟩
        have hprev : (iStar.val : ℤ) < mI ∨
            ((iStar.val : ℤ) = mI ∧ (jStar.val : ℤ) < (d.val : ℤ)) := by
          by_cases heq : (iStar.val : ℤ) = mI
          · exact Or.inr ⟨heq, by exact_mod_cast jStar.isLt⟩
          · exact Or.inl (by omega)
        obtain ⟨i', j', h1, h2, h3, h4, h5⟩ := hgoodJ hprev
        exact ⟨i', j', h1, h2, h3,
          by rw [State.getVar_setVar_ne _ hli hli0 (by decide), h4],
          by rw [State.getVar_setVar_ne _ hli hlj0 (by decide), h5]⟩)
    refine ⟨h.1, fun δ2 hδ2 ↦ ?_⟩
    have hP2 := (h.2 δ2 hδ2).2
    rw [hmax_eq] at hP2
    exact hP2.2.2.2 (by exact_mod_cast iStar.isLt)
  -- Combine Phase 1, Phase 2, and return term `i0 + d * j0`
  rw [evalCmd_seq ExtInterp.empty (pivotPhase1_wf d) (pivotPhase2_wf d) δ0]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
    refine ⟨?_, fun δ2 hδ2 ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      exact ⟨hph1.1, fun δ1 hδ1 ↦ (hph2 δ1 (hph1.2 δ1 hδ1)).1⟩
    · rw [PlotkinFlat.val_mem_ext_iff] at hδ2
      rcases hδ2 with ⟨δ1, hδ1, hδ2'⟩
      obtain ⟨i, j, _, _, _, hi0, hj0⟩ := (hph2 δ1 (hph1.2 δ1 hδ1)).2 δ2 hδ2'
      change Flat.bot ∉ evalTerm ExtInterp.empty (matIdxTerm d (.var 2) (.var 3))
        (hasType_matIdxTerm d (.var hli0) (.var hlj0)) δ2
      rw [evalTerm_matIdxTerm ExtInterp.empty d (.var hli0) (.var hlj0)
        (evalTerm_var ExtInterp.empty hli0 δ2) (evalTerm_var ExtInterp.empty hlj0 δ2)]
      simp [PlotkinFlat.mem_pure_iff]
  · rw [PlotkinFlat.val_mem_ext_iff] at hz
    rcases hz with ⟨δ2, hδ2, hz'⟩
    rw [PlotkinFlat.val_mem_ext_iff] at hδ2
    rcases hδ2 with ⟨δ1, hδ1, hδ2'⟩
    obtain ⟨i, j, hi, hj, hne, hi0, hj0⟩ := (hph2 δ1 (hph1.2 δ1 hδ1)).2 δ2 hδ2'
    change Flat.val z ∈ evalTerm ExtInterp.empty (matIdxTerm d (.var 2) (.var 3))
      (hasType_matIdxTerm d (.var hli0) (.var hlj0)) δ2 at hz'
    rw [evalTerm_matIdxTerm ExtInterp.empty d (.var hli0) (.var hlj0)
      (evalTerm_var ExtInterp.empty hli0 δ2) (evalTerm_var ExtInterp.empty hlj0 δ2),
      hi0, hj0, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hz'
    exact ⟨i, j, hi, hj, hne, hz'⟩

/-- **Algorithm 7 correctness**: `pivotProg d` realizes `pivotSpec d` on `0 ≤ k`
(Equation `eqn:Pivot`, `lmcs_final.tex` line 1931). -/
theorem pivotProg_realizes (d : ℕ+) :
    (pivotProg d).Realizes ExtInterp.empty (pivotProg_wellTyped d)
      (fun (args : (Fin (matDim d).val → ℝ) × ℤ × Unit) ↦
        if 0 ≤ args.2.1 then pivotSpec d args.1 args.2.1 else {Flat.bot}) := by
  intro (args : (Fin (matDim d).val → ℝ) × ℤ × Unit); dsimp only
  split_ifs with hk0
  · by_cases hne : ∃ i j : Fin d.val, args.2.1 ≤ (i.val : ℤ) ∧ args.2.1 ≤ (j.val : ℤ) ∧
        arrToMat d args.1 i j ≠ 0
    · right
      have hsnd := denoteIntProg_pivotProg_nonempty d args.1 args.2.1 hk0 hne
      intro c hc
      cases c with
      | bot => exact absurd hc hsnd.1
      | val z =>
        obtain ⟨i, j, hi, hj, hne', hz⟩ := hsnd.2 z hc
        exact Or.inl ⟨i, j, hi, hj, hne', congrArg Flat.val hz⟩
    · left
      push Not at hne
      have hspec : pivotSpec d args.1 args.2.1 = {Flat.bot} := by
        ext c; simp only [pivotSpec, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨i, j, hi, hj, hne', _⟩ | ⟨rfl, _⟩)
          · exact absurd (hne i j hi hj) hne'
          · rfl
        · rintro rfl; exact Or.inr ⟨rfl, hne⟩
      rw [hspec]
      refine ⟨fun x hx ↦ ?_, fun _ _ ↦ ⟨Flat.bot, rfl, bot_le⟩⟩
      rw [Set.mem_singleton_iff] at hx; subst hx
      obtain ⟨y, hy⟩ := (denoteIntProg ExtInterp.empty (pivotProg d) (pivotProg_wellTyped d)
        args).nonempty
      exact ⟨y, hy, bot_le⟩
  · left
    refine ⟨fun x hx ↦ ?_, fun _ _ ↦ ⟨Flat.bot, rfl, bot_le⟩⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    obtain ⟨y, hy⟩ := (denoteIntProg ExtInterp.empty (pivotProg d) (pivotProg_wellTyped d)
      args).nonempty
    exact ⟨y, hy, bot_le⟩

end PivotProgram

/-! ### 4. Pure Linear Algebra for Full-Pivoting Gaussian Elimination -/

section GaussLinearAlgebra

/-- Matrix `B` is unit upper-triangular on all columns `< k`: diagonal entries `B j j = 1` and
subdiagonal entries `B i j = 0` for `j < k` and `j < i`. -/
def IsUnitUpperOn {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : Prop :=
  ∀ j : Fin d, j.val < k → B j j = 1 ∧ ∀ i : Fin d, j.val < i.val → B i j = 0

theorem isUnitUpperOn_zero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : IsUnitUpperOn B 0 :=
  fun _ hj ↦ by omega

/-- If `B` is unit upper-triangular on cols `< k` and `B.det ≠ 0` with `k < d`, then the
lower-right `(d - k) × (d - k)` submatrix contains at least one nonzero entry. -/
theorem exists_lowerRight_ne_zero_of_det_ne_zero {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {k : ℕ}
    (hk : k < d) (hU : IsUnitUpperOn B k) (hdet : B.det ≠ 0) :
    ∃ i j : Fin d, k ≤ i.val ∧ k ≤ j.val ∧ B i j ≠ 0 := by
  by_contra hall; push Not at hall
  have hrow0 : ∀ j : Fin d, B ⟨k, hk⟩ j = 0 := by
    intro j
    by_cases hj : j.val < k
    · exact (hU j hj).2 ⟨k, hk⟩ hj
    · exact hall ⟨k, hk⟩ j le_rfl (by omega)
  exact hdet (Matrix.det_eq_zero_of_row_eq_zero ⟨k, hk⟩ hrow0)

/-- Swapping rows `k` and `pi` (`k ≤ pi < d`) preserves `IsUnitUpperOn B k` and multiplies
`det` by `-1` iff `k ≠ pi`. -/
theorem swapRows_spec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {k pi : Fin d}
    (hU : IsUnitUpperOn B k.val) (hkpi : k.val ≤ pi.val) :
    let B' := B.submatrix (Equiv.swap k pi) id
    IsUnitUpperOn B' k.val ∧
    (if k ≠ pi then -B'.det else B'.det) = B.det := by
  intro B'
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hjk : j ≠ k := fun h ↦ by subst h; omega
    have hjpi : j ≠ pi := fun h ↦ by subst h; omega
    refine ⟨by simp [B', Equiv.swap_apply_of_ne_of_ne hjk hjpi, (hU j hj).1], fun i hij ↦ ?_⟩
    simp only [B', Matrix.submatrix_apply, id_eq]
    by_cases hik : i = k
    · subst hik; rw [Equiv.swap_apply_left]; exact (hU j hj).2 pi (by omega)
    · by_cases hipi : i = pi
      · subst hipi; rw [Equiv.swap_apply_right]; exact (hU j hj).2 k hj
      · rw [Equiv.swap_apply_of_ne_of_ne hik hipi]; exact (hU j hj).2 i hij
  · dsimp only [B']; rw [Matrix.det_permute]
    by_cases hne : k = pi
    · subst hne; simp
    · simp [hne, Equiv.Perm.sign_swap hne]

/-- Swapping columns `k` and `pj` (`k ≤ pj < d`) preserves `IsUnitUpperOn B k` and multiplies
`det` by `-1` iff `k ≠ pj`. -/
theorem swapCols_spec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {k pj : Fin d}
    (hU : IsUnitUpperOn B k.val) (hkpj : k.val ≤ pj.val) :
    let B' := B.submatrix id (Equiv.swap k pj)
    IsUnitUpperOn B' k.val ∧
    (if k ≠ pj then -B'.det else B'.det) = B.det := by
  intro B'
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hjk : j ≠ k := fun h ↦ by subst h; omega
    have hjpj : j ≠ pj := fun h ↦ by subst h; omega
    refine ⟨by simp [B', Equiv.swap_apply_of_ne_of_ne hjk hjpj, (hU j hj).1], fun i hij ↦ ?_⟩
    simp [B', Equiv.swap_apply_of_ne_of_ne hjk hjpj, (hU j hj).2 i hij]
  · dsimp only [B']; rw [Matrix.det_permute']
    by_cases hne : k = pj
    · subst hne; simp
    · simp [hne, Equiv.Perm.sign_swap hne]

/-- Result of the Gaussian elimination sweep at pivot `k` (`lmcs_final.tex` lines 2023–2031). -/
noncomputable def elimStepMat {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦
    if i = k then
      if j = k then 1 else if k.val < j.val then B k j / B k k else B k j
    else if k.val < i.val then
      if j = k then 0 else if k.val < j.val then B i j - B i k * (B k j / B k k) else B i j
    else B i j

/-- Determinant and unit-upper-triangularity invariant of `elimStepMat`:
`B k k * (elimStepMat B k).det = B.det` and `IsUnitUpperOn (elimStepMat B k) (k + 1)`. -/
theorem elimStepMat_spec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (k : Fin d)
    (hU : IsUnitUpperOn B k.val) (hpiv : B k k ≠ 0) :
    IsUnitUpperOn (elimStepMat B k) (k.val + 1) ∧
    B k k * (elimStepMat B k).det = B.det := by
  -- Step 1: scale row k by (B k k)⁻¹
  let B₁ : Matrix (Fin d) (Fin d) ℝ := B.updateRow k ((B k k)⁻¹ • B k)
  have hB₁_det : B₁.det = (B k k)⁻¹ * B.det := by
    dsimp only [B₁]; rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hB₁_row : ∀ j : Fin d, B₁ k j =
      if j = k then 1 else if k.val < j.val then B k j / B k k else B k j := by
    intro j
    simp only [B₁, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [inv_mul_cancel₀ hpiv]
    · by_cases hlt : k.val < j.val
      · simp [hjk, hlt, div_eq_inv_mul]
      · have hjlt : j.val < k.val := by omega
        have h0 : B k j = 0 := (hU j hjlt).2 k hjlt
        simp [hjk, hlt, h0]
  -- Step 2: iteratively subtract B i k • B₁ k from rows i > k
  let sweep (m : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
    fun i j ↦
      if k.val < i.val ∧ i.val < m then B₁ i j - B i k * B₁ k j else B₁ i j
  have hsweep_det : ∀ m : ℕ, (sweep m).det = B₁.det := by
    intro m
    induction m with
    | zero =>
      have : sweep 0 = B₁ := by ext i j; simp [sweep]
      rw [this]
    | succ m ih =>
      by_cases hcond : k.val < m ∧ m < d
      · let fm : Fin d := ⟨m, hcond.2⟩
        have hne : fm ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [fm] at this; omega
        have hupd : sweep (m + 1) =
            (sweep m).updateRow fm ((sweep m) fm + (-B fm k) • (sweep m) k) := by
          ext i j
          simp only [Matrix.updateRow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases him : i = fm
          · subst him
            have h1 : k.val < fm.val ∧ fm.val < m + 1 := ⟨hcond.1, by simp [fm]⟩
            have h2' : ¬ (fm.val < m) := by simp [fm]
            have h3 : ¬ (k.val < k.val ∧ k.val < m) := by omega
            simp only [sweep, h1, h2', h3, and_self, and_false, ↓reduceIte]; ring
          · have hiff : (k.val < i.val ∧ i.val < m + 1) ↔ (k.val < i.val ∧ i.val < m) := by
              constructor
              · rintro ⟨a, b⟩; refine ⟨a, ?_⟩
                have : i.val ≠ m := fun h ↦ him (Fin.ext h)
                omega
              · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
            simp only [sweep, him, ↓reduceIte]
            exact if_congr hiff rfl rfl
        rw [hupd, Matrix.det_updateRow_add_smul_self _ hne, ih]
      · have : sweep (m + 1) = sweep m := by
          ext i j; simp only [sweep]
          have hiff : (k.val < i.val ∧ i.val < m + 1) ↔ (k.val < i.val ∧ i.val < m) := by
            constructor
            · rintro ⟨a, b⟩; refine ⟨a, ?_⟩
              have := i.isLt; omega
            · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
          exact if_congr hiff rfl rfl
        rw [this, ih]
  have hsweep_eq : sweep d = elimStepMat B k := by
    ext i j
    simp only [sweep, elimStepMat]
    by_cases hik : i = k
    · subst hik; simp [hB₁_row j]
    · by_cases hlt : k.val < i.val
      · have hi_lt : i.val < d := i.isLt
        simp only [hik, hlt, hi_lt, and_self, ↓reduceIte]
        rw [hB₁_row j]
        have hB₁_i : B₁ i j = B i j := by simp [B₁, Matrix.updateRow_ne hik]
        rw [hB₁_i]
        by_cases hjk : j = k
        · subst hjk; simp
        · by_cases hjgt : k.val < j.val
          · simp [hjk, hjgt]
          · have hjlt : j.val < k.val := by omega
            have h0 : B k j = 0 := (hU j hjlt).2 k hjlt
            simp [hjk, hjgt, h0]
      · simp [hik, hlt, B₁]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      refine ⟨by simp [elimStepMat], fun i hij ↦ ?_⟩
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp [elimStepMat, hne, hij]
    · have hjlt : j.val < k.val := by omega
      have hnotgt : ¬ k.val < j.val := by omega
      refine ⟨by simp [elimStepMat, hjk, hnotgt, (hU j hjlt).1], fun i hij ↦ ?_⟩
      simp only [elimStepMat]
      split_ifs with h1 h2
      · exact h1.symm ▸ (hU j hjlt).2 k hjlt
      · exact (hU j hjlt).2 i hij
      · exact (hU j hjlt).2 i hij
  · rw [← hsweep_eq, hsweep_det d, hB₁_det, ← mul_assoc, mul_inv_cancel₀ hpiv, one_mul]

/-- If `B` is unit upper-triangular on all columns `< d - 1`, then `B.det = B (d - 1) (d - 1)`. -/
theorem det_eq_last_of_unitUpperOn {d : ℕ+} {B : Matrix (Fin d.val) (Fin d.val) ℝ}
    (hU : IsUnitUpperOn B (d.val - 1)) :
    B.det = B ⟨d.val - 1, Nat.sub_lt d.pos Nat.one_pos⟩
      ⟨d.val - 1, Nat.sub_lt d.pos Nat.one_pos⟩ := by
  have hut : B.IsUpperTriangular := by
    intro i j hij
    have hjlt : j.val < d.val - 1 := by
      have hi := i.isLt
      have hji : j.val < i.val := hij
      omega
    exact (hU j hjlt).2 i hij
  rw [Matrix.det_of_isUpperTriangular hut]
  let last : Fin d.val := ⟨d.val - 1, Nat.sub_lt d.pos Nat.one_pos⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d.val ↦ B i i) (Finset.mem_univ last)]
  have hprod : ∏ i ∈ Finset.univ.erase last, B i i = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hilt : i.val < d.val - 1 := by
      have := i.isLt
      have : i.val ≠ d.val - 1 := fun h ↦ hne (Fin.ext h)
      omega
    exact (hU i hilt).1
  rw [hprod, mul_one]

theorem elimStepMat_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (k i j : Fin d) :
    elimStepMat B k i j =
      if i = k then
        if j = k then 1 else if k.val < j.val then B k j / B k k else B k j
      else if k.val < i.val then
        if j = k then 0 else if k.val < j.val then B i j - B i k * (B k j / B k k) else B i j
      else B i j := rfl

end GaussLinearAlgebra


end Papers.arxiv_1608_05787
