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

public import Papers.arxiv_1608_05787.CommandAbbrevs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Primrec.Basic

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.NumberTheory.Diophantine.DPRM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diophantine Halting and Incompleteness of Program Verification (`Remark 1.1`)

Formalizes **Remark 1.1** (`r:Definability`, `lmcs_final.tex` lines 257–276) directly over the
typed `ERC₀` command language and Plotkin powerdomain semantics:

- `IntPolyExpr`: countable syntax of integer polynomials (`Primcodable IntPolyExpr`) with
  `IntPolyExpr.eval` and `IntPolyExpr.maxVar`.
- `evalIntPolyCmd`, `intPolyHaltCmd`: compiler from `IntPolyExpr` into well-formed `ERC₀` commands
  over integer contexts `polyCtx n` using `intMulCmd`, terminating on `σ` iff `P.eval σ ≠ 0`
  (`terminates_intPolyHaltCmd_iff`, `forall_terminates_intPolyHaltCmd_iff`).
- `not_rePred_intPolyHaltCmd_total`, `exists_true_unprovable_intPolyHaltCmd`: MRDP / Gödel
  incompleteness showing that universal termination of `ERC₀` integer-polynomial programs is not
  recursively enumerable (`¬ REPred`), so every sound r.e. proof system misses a true terminating
  `ERC₀` program.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Countable Integer-Polynomial Syntax (`IntPolyExpr`) -/

/-- Countable syntax of multivariate integer polynomials over variables `0, 1, 2, ...`. -/
inductive IntPolyExpr : Type
  | const : ℤ → IntPolyExpr
  | var : ℕ → IntPolyExpr
  | add : IntPolyExpr → IntPolyExpr → IntPolyExpr
  | sub : IntPolyExpr → IntPolyExpr → IntPolyExpr
  | mul : IntPolyExpr → IntPolyExpr → IntPolyExpr
  deriving DecidableEq, Repr

/-- Evaluates an `IntPolyExpr` under an integer variable assignment `x : ℕ → ℤ`. -/
def IntPolyExpr.eval (x : ℕ → ℤ) : IntPolyExpr → ℤ
  | .const z => z
  | .var k => x k
  | .add p q => p.eval x + q.eval x
  | .sub p q => p.eval x - q.eval x
  | .mul p q => p.eval x * q.eval x

/-- Strict upper bound on variable indices occurring in an `IntPolyExpr`. -/
def IntPolyExpr.varBound : IntPolyExpr → ℕ
  | .const _ => 0
  | .var k => k + 1
  | .add p q | .sub p q | .mul p q => max p.varBound q.varBound

theorem IntPolyExpr.eval_congr {P : IntPolyExpr} {x y : ℕ → ℤ}
    (h : ∀ k < P.varBound, x k = y k) : P.eval x = P.eval y := by
  induction P with
  | const _ => rfl
  | var k => exact h k (Nat.lt_succ_self k)
  | add p q ihp ihq =>
    simp only [IntPolyExpr.eval]
    rw [ihp fun k hk ↦ h k (lt_of_lt_of_le hk (le_max_left _ _)),
      ihq fun k hk ↦ h k (lt_of_lt_of_le hk (le_max_right _ _))]
  | sub p q ihp ihq =>
    simp only [IntPolyExpr.eval]
    rw [ihp fun k hk ↦ h k (lt_of_lt_of_le hk (le_max_left _ _)),
      ihq fun k hk ↦ h k (lt_of_lt_of_le hk (le_max_right _ _))]
  | mul p q ihp ihq =>
    simp only [IntPolyExpr.eval]
    rw [ihp fun k hk ↦ h k (lt_of_lt_of_le hk (le_max_left _ _)),
      ihq fun k hk ↦ h k (lt_of_lt_of_le hk (le_max_right _ _))]

/-! ### 2. `Primcodable IntPolyExpr` -/

/-- Explicit Gödel encoding `IntPolyExpr → ℕ`. -/
def encodeIntPolyExpr : IntPolyExpr → ℕ
  | .const z => 5 * Encodable.encode z
  | .var k => 5 * k + 1
  | .add p q => 5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 2
  | .sub p q => 5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 3
  | .mul p q => 5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 4

/-- Explicit inverse decoder `ℕ → IntPolyExpr`. -/
def decodeIntPolyExpr (n : ℕ) : IntPolyExpr :=
  let q := n / 5
  if h0 : n % 5 = 0 then
    .const (Denumerable.ofNat ℤ q)
  else
    have hq : q < n := by omega
    have h1 : q.unpair.1 < n := (Nat.unpair_left_le q).trans_lt hq
    have h2 : q.unpair.2 < n := (Nat.unpair_right_le q).trans_lt hq
    match n % 5 with
    | 1 => .var q
    | 2 => .add (decodeIntPolyExpr q.unpair.1) (decodeIntPolyExpr q.unpair.2)
    | 3 => .sub (decodeIntPolyExpr q.unpair.1) (decodeIntPolyExpr q.unpair.2)
    | _ => .mul (decodeIntPolyExpr q.unpair.1) (decodeIntPolyExpr q.unpair.2)
termination_by n

@[simp]
theorem encodeIntPolyExpr_decodeIntPolyExpr (n : ℕ) :
    encodeIntPolyExpr (decodeIntPolyExpr n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n % 5 = 0
    · rw [decodeIntPolyExpr]
      simp only [h0, ↓reduceDIte, encodeIntPolyExpr, Denumerable.encode_ofNat]; omega
    · have hq : n / 5 < n := by omega
      have h1 : (n / 5).unpair.1 < n := (Nat.unpair_left_le _).trans_lt hq
      have h2 : (n / 5).unpair.2 < n := (Nat.unpair_right_le _).trans_lt hq
      rw [decodeIntPolyExpr]; simp only [h0, ↓reduceDIte]
      have hm : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases hm with h | h | h | h <;>
        simp only [h, encodeIntPolyExpr, ih _ h1, ih _ h2, Nat.pair_unpair] <;> omega

@[simp]
theorem decodeIntPolyExpr_encodeIntPolyExpr (P : IntPolyExpr) :
    decodeIntPolyExpr (encodeIntPolyExpr P) = P := by
  induction P with
  | const z =>
    rw [encodeIntPolyExpr, decodeIntPolyExpr]
    have hm : (5 * Encodable.encode z) % 5 = 0 := by omega
    have hd : (5 * Encodable.encode z) / 5 = Encodable.encode z := by omega
    simp only [hm, ↓reduceDIte, hd]
    exact congrArg IntPolyExpr.const (Equiv.intEquivNat.symm_apply_apply z)
  | var k =>
    rw [encodeIntPolyExpr, decodeIntPolyExpr]
    have hm : (5 * k + 1) % 5 = 1 := by omega
    have hd : (5 * k + 1) / 5 = k := by omega
    simp [hm, hd]
  | add p q ihp ihq =>
    rw [encodeIntPolyExpr, decodeIntPolyExpr]
    have hm : (5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 2) % 5 = 2 := by omega
    have hd : (5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 2) / 5 =
        Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) := by omega
    simp [hm, hd, ihp, ihq]
  | sub p q ihp ihq =>
    rw [encodeIntPolyExpr, decodeIntPolyExpr]
    have hm : (5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 3) % 5 = 3 := by omega
    have hd : (5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 3) / 5 =
        Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) := by omega
    simp [hm, hd, ihp, ihq]
  | mul p q ihp ihq =>
    rw [encodeIntPolyExpr, decodeIntPolyExpr]
    have hm : (5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 4) % 5 = 4 := by omega
    have hd : (5 * Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) + 4) / 5 =
        Nat.pair (encodeIntPolyExpr p) (encodeIntPolyExpr q) := by omega
    simp [hm, hd, ihp, ihq]

instance : Denumerable IntPolyExpr where
  encode := encodeIntPolyExpr
  decode n := some (decodeIntPolyExpr n)
  encodek P := congrArg some (decodeIntPolyExpr_encodeIntPolyExpr P)
  decode_inv n := ⟨decodeIntPolyExpr n, rfl, encodeIntPolyExpr_decodeIntPolyExpr n⟩

instance : Primcodable IntPolyExpr := Primcodable.ofDenumerable IntPolyExpr

theorem IntPolyExpr.primrec_const : Primrec IntPolyExpr.const :=
  Primrec.encode_iff.mp <|
    ((Primrec.nat_mul.comp (Primrec.const 5) Primrec.id).comp
      (Primrec.encode (α := ℤ))).of_eq fun _ ↦ rfl

private theorem IntPolyExpr.primrec₂_binTag (f : IntPolyExpr → IntPolyExpr → IntPolyExpr) (r : ℕ)
    (hf : ∀ a b, Encodable.encode (f a b) =
      5 * Nat.pair (Encodable.encode a) (Encodable.encode b) + r) : Primrec₂ f :=
  Primrec.encode_iff.mp <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const r)).of_eq fun p ↦ (hf p.1 p.2).symm

theorem IntPolyExpr.primrec₂_add : Primrec₂ IntPolyExpr.add :=
  IntPolyExpr.primrec₂_binTag IntPolyExpr.add 2 fun _ _ ↦ rfl

theorem IntPolyExpr.primrec₂_sub : Primrec₂ IntPolyExpr.sub :=
  IntPolyExpr.primrec₂_binTag IntPolyExpr.sub 3 fun _ _ ↦ rfl

theorem IntPolyExpr.primrec₂_mul : Primrec₂ IntPolyExpr.mul :=
  IntPolyExpr.primrec₂_binTag IntPolyExpr.mul 4 fun _ _ ↦ rfl

/-! ### 3. Compiling `IntPolyExpr` into Typed `ERC₀` Commands -/

/-- Standard integer context `[(0, .int), ..., (n - 1, .int)]` for `n` polynomial variables. -/
def polyCtx (n : ℕ) : Ctx := (List.range n).map fun i ↦ (i, Ty.int)

theorem polyCtx_lookup_of_lt {n k : ℕ} (hk : k < n) : (polyCtx n).lookup k = some .int := by
  have hnd : (polyCtx n).NoDup := by
    simp [polyCtx, Ctx.NoDup_def, Ctx.dom_def, Function.comp_def, List.nodup_range]
  have hlu := Ctx.lookup_eq_some_of_indexOf (Ctx.indexOf_getElem_of_noDup hnd
    ⟨k, by simp [polyCtx, hk]⟩)
  simpa [polyCtx] using hlu

/-- Extracts the integer assignment `ℕ → ℤ` from a `State (polyCtx n)`. -/
def polyStateAssign {n : ℕ} (σ : State (polyCtx n)) (k : ℕ) : ℤ :=
  if hk : k < n then σ.getVar (polyCtx_lookup_of_lt hk) else 0

/-- Given any integer assignment `x : ℕ → ℤ`, constructs the corresponding `State (polyCtx n)`. -/
def stateOfPolyAssign (n : ℕ) (x : ℕ → ℤ) : State (polyCtx n) := fun i ↦ by
  have hty : Ty.int = (polyCtx n)[i].2 := by
    change Ty.int = (polyCtx n)[i.val].2
    simp [polyCtx]
  exact hty ▸ (x i.val : Ty.int.Val)

theorem polyStateAssign_stateOfPolyAssign (n : ℕ) (x : ℕ → ℤ) {k : ℕ} (hk : k < n) :
    polyStateAssign (stateOfPolyAssign n x) k = x k := by
  simp only [polyStateAssign, hk, ↓reduceDIte]
  have hnd : (polyCtx n).NoDup := by
    simp [polyCtx, Ctx.NoDup_def, Ctx.dom_def, Function.comp_def, List.nodup_range]
  have hi : (polyCtx n).indexOf k = some ⟨k, by simp [polyCtx, hk]⟩ := by
    have hidx := Ctx.indexOf_getElem_of_noDup hnd ⟨k, by simp [polyCtx, hk]⟩
    simpa [polyCtx] using hidx
  have hty : (polyCtx n)[(⟨k, by simp [polyCtx, hk]⟩ : Fin (polyCtx n).length)].2 = Ty.int := by
    simp [polyCtx]
  rw [State.getVar_eq_at _ (polyCtx_lookup_of_lt hk) hi hty]
  dsimp only [stateOfPolyAssign]
  rw [eqRec_eq_cast, eqRec_eq_cast, cast_cast, cast_eq]

/-- Scoped `ERC₀` command evaluating an `IntPolyExpr` `P` into variable `out`. -/
def evalIntPolyCmd (Γ : Ctx) (out : Var) : IntPolyExpr → Cmd ExtSig.empty
  | .const z => .assign out (.intLit z)
  | .var k => .assign out (.var k)
  | .add p q =>
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ2 := Γ ++ [(v1, Ty.int)] ++ [(v2, Ty.int)]
    Cmd.scope <|
      .seq (.letDecl v1 .int (.intLit 0)) <|
      .seq (.letDecl v2 .int (.intLit 0)) <|
      .seq (evalIntPolyCmd Γ2 v1 p) <|
      .seq (evalIntPolyCmd Γ2 v2 q) <|
        .assign out (.binOp .add (.var v1) (.var v2))
  | .sub p q =>
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ2 := Γ ++ [(v1, Ty.int)] ++ [(v2, Ty.int)]
    Cmd.scope <|
      .seq (.letDecl v1 .int (.intLit 0)) <|
      .seq (.letDecl v2 .int (.intLit 0)) <|
      .seq (evalIntPolyCmd Γ2 v1 p) <|
      .seq (evalIntPolyCmd Γ2 v2 q) <|
        .assign out ((Term.var v1).sub (.var v2))
  | .mul p q =>
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ2 := Γ ++ [(v1, Ty.int)] ++ [(v2, Ty.int)]
    Cmd.scope <|
      .seq (.letDecl v1 .int (.intLit 0)) <|
      .seq (.letDecl v2 .int (.intLit 0)) <|
      .seq (evalIntPolyCmd Γ2 v1 p) <|
      .seq (evalIntPolyCmd Γ2 v2 q) <|
        intMulCmd Γ2 out (.var v1) (.var v2)

theorem evalIntPolyCmd_wellFormed :
    ∀ {P : IntPolyExpr} {Γ : Ctx} {out : Var},
      (∀ k < P.varBound, Γ.lookup k = some .int) → Γ.lookup out = some .int →
      CmdWellFormed Γ (evalIntPolyCmd Γ out P) Γ
  | .const z, _, _, _, hout => .assign (.intLit z) hout
  | .var k, _, _, hvars, hout => .assign (.var (hvars k (Nat.lt_succ_self k))) hout
  | .add p q, Γ, out, hvars, hout => by
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ1 := Γ ++ [(v1, Ty.int)]; let Γ2 := Γ1 ++ [(v2, Ty.int)]
    have hv1 : v1 ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hv2 : v2 ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlv1 : Γ2.lookup v1 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hv1)
    have hlv2 : Γ2.lookup v2 = some .int := Ctx.lookup_concat_self hv2
    have hlout : Γ2.lookup out = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hp : ∀ k < p.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_left _ _))))
    have hq : ∀ k < q.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_right _ _))))
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl hv1 (.intLit 0)) <| .seq (.letDecl hv2 (.intLit 0)) <|
        .seq (evalIntPolyCmd_wellFormed hp hlv1) <| .seq (evalIntPolyCmd_wellFormed hq hlv2) <|
        .assign (.binOp .addInt (.var hlv1) (.var hlv2)) hlout) (.skip Γ)
  | .sub p q, Γ, out, hvars, hout => by
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ1 := Γ ++ [(v1, Ty.int)]; let Γ2 := Γ1 ++ [(v2, Ty.int)]
    have hv1 : v1 ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hv2 : v2 ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlv1 : Γ2.lookup v1 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hv1)
    have hlv2 : Γ2.lookup v2 = some .int := Ctx.lookup_concat_self hv2
    have hlout : Γ2.lookup out = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hp : ∀ k < p.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_left _ _))))
    have hq : ∀ k < q.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_right _ _))))
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl hv1 (.intLit 0)) <| .seq (.letDecl hv2 (.intLit 0)) <|
        .seq (evalIntPolyCmd_wellFormed hp hlv1) <| .seq (evalIntPolyCmd_wellFormed hq hlv2) <|
        .assign (HasType.sub_int (.var hlv1) (.var hlv2)) hlout) (.skip Γ)
  | .mul p q, Γ, out, hvars, hout => by
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ1 := Γ ++ [(v1, Ty.int)]; let Γ2 := Γ1 ++ [(v2, Ty.int)]
    have hv1 : v1 ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hv2 : v2 ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlv1 : Γ2.lookup v1 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hv1)
    have hlv2 : Γ2.lookup v2 = some .int := Ctx.lookup_concat_self hv2
    have hlout : Γ2.lookup out = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hp : ∀ k < p.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_left _ _))))
    have hq : ∀ k < q.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_right _ _))))
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl hv1 (.intLit 0)) <| .seq (.letDecl hv2 (.intLit 0)) <|
        .seq (evalIntPolyCmd_wellFormed hp hlv1) <| .seq (evalIntPolyCmd_wellFormed hq hlv2) <|
        intMulCmd_wellFormed hlout (.var hlv1) (.var hlv2)) (.skip Γ)

theorem evalCmd_evalIntPolyCmd :
    ∀ {P : IntPolyExpr} {Γ : Ctx} {out : Var}
      (hvars : ∀ k < P.varBound, Γ.lookup k = some .int) (hout : Γ.lookup out = some .int)
      (σ : State Γ) (x : ℕ → ℤ),
      (∀ k (hk : k < P.varBound), σ.getVar (hvars k hk) = x k) →
      evalCmd ExtInterp.empty (evalIntPolyCmd Γ out P)
        (evalIntPolyCmd_wellFormed hvars hout) σ =
        PlotkinFlat.pure (σ.setVar hout (P.eval x))
  | .const z, _, _, _, hout, σ, _, _ =>
    evalCmd_assign_pure ExtInterp.empty hout (evalTerm_intLit ExtInterp.empty z σ)
  | .var k, _, _, hvars, hout, σ, x, hx => by
    have hv := evalCmd_assign_pure ExtInterp.empty hout
      (evalTerm_var ExtInterp.empty (hvars k (Nat.lt_succ_self k)) σ)
    rwa [hx k (Nat.lt_succ_self k)] at hv
  | .add p q, Γ, out, hvars, hout, σ, x, hx => by
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ1 := Γ ++ [(v1, Ty.int)]; let Γ2 := Γ1 ++ [(v2, Ty.int)]
    have hv1 : v1 ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hv2 : v2 ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlv1 : Γ2.lookup v1 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hv1)
    have hlv2 : Γ2.lookup v2 = some .int := Ctx.lookup_concat_self hv2
    have hlout : Γ2.lookup out = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hp : ∀ k < p.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_left _ _))))
    have hq : ∀ k < q.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_right _ _))))
    set δ0 : State Γ2 := (σ.extend (τ := Ty.int) v1 0).extend (τ := Ty.int) v2 0
    have hxp : ∀ k (hk : k < p.varBound), δ0.getVar (hp k hk) = x k := fun k hk ↦ by
      have hk0 : k < max p.varBound q.varBound := lt_of_lt_of_le hk (le_max_left _ _)
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Δ := [(v1, .int)]) (hvars k hk0)),
        State.getVar_extend_left _ (hvars k hk0), hx k hk0]
    have hxq : ∀ k (hk : k < q.varBound), (δ0.setVar hlv1 (p.eval x)).getVar (hq k hk) = x k :=
      fun k hk ↦ by
        have hk0 : k < max p.varBound q.varBound := lt_of_lt_of_le hk (le_max_right _ _)
        rw [State.getVar_setVar_ne _ hlv1 (hq k hk) (freshVar_ne_of_lookup (hvars k hk0) 0)]
        dsimp only [δ0]
        rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Δ := [(v1, .int)]) (hvars k hk0)),
          State.getVar_extend_left _ (hvars k hk0), hx k hk0]
    have hv21 : v2 ≠ v1 := freshVar_ne_of_ne Γ (by decide)
    set δ2 : State Γ2 := (δ0.setVar hlv1 (p.eval x)).setVar hlv2 (q.eval x)
    have hwf_in : CmdWellFormed Γ
        (.seq (.letDecl v1 .int (.intLit 0)) <| .seq (.letDecl v2 .int (.intLit 0)) <|
          .seq (evalIntPolyCmd Γ2 v1 p) <| .seq (evalIntPolyCmd Γ2 v2 q) <|
          .assign out (.binOp .add (.var v1) (.var v2))) Γ2 :=
      .seq (.letDecl hv1 (.intLit 0)) <| .seq (.letDecl hv2 (.intLit 0)) <|
      .seq (evalIntPolyCmd_wellFormed hp hlv1) <| .seq (evalIntPolyCmd_wellFormed hq hlv2) <|
      .assign (.binOp .addInt (.var hlv1) (.var hlv2)) hlout
    have hadd : evalCmd ExtInterp.empty (.assign out (.binOp .add (.var v1) (.var v2)))
        (.assign (.binOp .addInt (.var hlv1) (.var hlv2)) hlout) δ2 =
        PlotkinFlat.pure (δ2.setVar hlout (p.eval x + q.eval x)) := by
      have h := evalCmd_assign_pure ExtInterp.empty hlout
        (evalTerm_add_int ExtInterp.empty (.var hlv1) (.var hlv2)
          (evalTerm_var ExtInterp.empty hlv1 δ2) (evalTerm_var ExtInterp.empty hlv2 δ2))
      have g1 : δ2.getVar hlv1 = p.eval x := by
        dsimp only [δ2]; rw [State.getVar_setVar_ne _ hlv2 hlv1 hv21, State.getVar_setVar_self]
      have g2 : δ2.getVar hlv2 = q.eval x := State.getVar_setVar_self _ hlv2 _
      rwa [g1, g2] at h
    have hin : evalCmd ExtInterp.empty _ hwf_in σ =
        PlotkinFlat.pure (δ2.setVar hlout (p.eval x + q.eval x)) :=
      (evalCmd_seq_pure ExtInterp.empty
        (evalCmd_letDecl_pure ExtInterp.empty hv1 (evalTerm_intLit ExtInterp.empty 0 σ))).trans <|
      (evalCmd_seq_pure ExtInterp.empty
        (evalCmd_letDecl_pure ExtInterp.empty hv2 (evalTerm_intLit ExtInterp.empty 0 _))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_evalIntPolyCmd hp hlv1 δ0 x hxp)).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_evalIntPolyCmd hq hlv2 _ x hxq)).trans hadd
    refine (evalCmd_scope_pure ExtInterp.empty
      (h := evalIntPolyCmd_wellFormed hvars hout) hin).trans ?_
    dsimp only [δ2, δ0]
    rw [State.restrictEq_append_two,
      State.restrictEq_setVar_left _ (Ctx.lookup_append_left hout),
      State.restrictEq_setVar_right _ hlv2 hv2,
      State.restrictEq_setVar_left _ (Ctx.lookup_concat_self hv1), State.restrictEq_extend,
      State.restrictEq_setVar_left _ hout,
      State.restrictEq_setVar_right _ (Ctx.lookup_concat_self hv1) hv1, State.restrictEq_extend]
    rfl
  | .sub p q, Γ, out, hvars, hout, σ, x, hx => by
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ1 := Γ ++ [(v1, Ty.int)]; let Γ2 := Γ1 ++ [(v2, Ty.int)]
    have hv1 : v1 ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hv2 : v2 ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlv1 : Γ2.lookup v1 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hv1)
    have hlv2 : Γ2.lookup v2 = some .int := Ctx.lookup_concat_self hv2
    have hlout : Γ2.lookup out = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hp : ∀ k < p.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_left _ _))))
    have hq : ∀ k < q.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_right _ _))))
    set δ0 : State Γ2 := (σ.extend (τ := Ty.int) v1 0).extend (τ := Ty.int) v2 0
    have hxp : ∀ k (hk : k < p.varBound), δ0.getVar (hp k hk) = x k := fun k hk ↦ by
      have hk0 : k < max p.varBound q.varBound := lt_of_lt_of_le hk (le_max_left _ _)
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Δ := [(v1, .int)]) (hvars k hk0)),
        State.getVar_extend_left _ (hvars k hk0), hx k hk0]
    have hxq : ∀ k (hk : k < q.varBound), (δ0.setVar hlv1 (p.eval x)).getVar (hq k hk) = x k :=
      fun k hk ↦ by
        have hk0 : k < max p.varBound q.varBound := lt_of_lt_of_le hk (le_max_right _ _)
        rw [State.getVar_setVar_ne _ hlv1 (hq k hk) (freshVar_ne_of_lookup (hvars k hk0) 0)]
        dsimp only [δ0]
        rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Δ := [(v1, .int)]) (hvars k hk0)),
          State.getVar_extend_left _ (hvars k hk0), hx k hk0]
    have hv21 : v2 ≠ v1 := freshVar_ne_of_ne Γ (by decide)
    set δ2 : State Γ2 := (δ0.setVar hlv1 (p.eval x)).setVar hlv2 (q.eval x)
    have hwf_in : CmdWellFormed Γ
        (.seq (.letDecl v1 .int (.intLit 0)) <| .seq (.letDecl v2 .int (.intLit 0)) <|
          .seq (evalIntPolyCmd Γ2 v1 p) <| .seq (evalIntPolyCmd Γ2 v2 q) <|
          .assign out ((Term.var v1).sub (.var v2))) Γ2 :=
      .seq (.letDecl hv1 (.intLit 0)) <| .seq (.letDecl hv2 (.intLit 0)) <|
      .seq (evalIntPolyCmd_wellFormed hp hlv1) <| .seq (evalIntPolyCmd_wellFormed hq hlv2) <|
      .assign (HasType.sub_int (.var hlv1) (.var hlv2)) hlout
    have hsub : evalCmd ExtInterp.empty (.assign out ((Term.var v1).sub (.var v2)))
        (.assign (HasType.sub_int (.var hlv1) (.var hlv2)) hlout) δ2 =
        PlotkinFlat.pure (δ2.setVar hlout (p.eval x - q.eval x)) := by
      have h := evalCmd_assign_pure ExtInterp.empty hlout
        (evalTerm_sub_int ExtInterp.empty (.var hlv1) (.var hlv2)
          (evalTerm_var ExtInterp.empty hlv1 δ2) (evalTerm_var ExtInterp.empty hlv2 δ2))
      have g1 : δ2.getVar hlv1 = p.eval x := by
        dsimp only [δ2]; rw [State.getVar_setVar_ne _ hlv2 hlv1 hv21, State.getVar_setVar_self]
      have g2 : δ2.getVar hlv2 = q.eval x := State.getVar_setVar_self _ hlv2 _
      rwa [g1, g2] at h
    have hin : evalCmd ExtInterp.empty _ hwf_in σ =
        PlotkinFlat.pure (δ2.setVar hlout (p.eval x - q.eval x)) :=
      (evalCmd_seq_pure ExtInterp.empty
        (evalCmd_letDecl_pure ExtInterp.empty hv1 (evalTerm_intLit ExtInterp.empty 0 σ))).trans <|
      (evalCmd_seq_pure ExtInterp.empty
        (evalCmd_letDecl_pure ExtInterp.empty hv2 (evalTerm_intLit ExtInterp.empty 0 _))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_evalIntPolyCmd hp hlv1 δ0 x hxp)).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_evalIntPolyCmd hq hlv2 _ x hxq)).trans hsub
    refine (evalCmd_scope_pure ExtInterp.empty
      (h := evalIntPolyCmd_wellFormed hvars hout) hin).trans ?_
    dsimp only [δ2, δ0]
    rw [State.restrictEq_append_two,
      State.restrictEq_setVar_left _ (Ctx.lookup_append_left hout),
      State.restrictEq_setVar_right _ hlv2 hv2,
      State.restrictEq_setVar_left _ (Ctx.lookup_concat_self hv1), State.restrictEq_extend,
      State.restrictEq_setVar_left _ hout,
      State.restrictEq_setVar_right _ (Ctx.lookup_concat_self hv1) hv1, State.restrictEq_extend]
    rfl
  | .mul p q, Γ, out, hvars, hout, σ, x, hx => by
    let v1 := freshVar Γ 0; let v2 := freshVar Γ 1
    let Γ1 := Γ ++ [(v1, Ty.int)]; let Γ2 := Γ1 ++ [(v2, Ty.int)]
    have hv1 : v1 ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hv2 : v2 ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlv1 : Γ2.lookup v1 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hv1)
    have hlv2 : Γ2.lookup v2 = some .int := Ctx.lookup_concat_self hv2
    have hlout : Γ2.lookup out = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hp : ∀ k < p.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_left _ _))))
    have hq : ∀ k < q.varBound, Γ2.lookup k = some .int := fun k hk ↦
      Ctx.lookup_append_left (Ctx.lookup_append_left
        (hvars k (lt_of_lt_of_le hk (le_max_right _ _))))
    set δ0 : State Γ2 := (σ.extend (τ := Ty.int) v1 0).extend (τ := Ty.int) v2 0
    have hxp : ∀ k (hk : k < p.varBound), δ0.getVar (hp k hk) = x k := fun k hk ↦ by
      have hk0 : k < max p.varBound q.varBound := lt_of_lt_of_le hk (le_max_left _ _)
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Δ := [(v1, .int)]) (hvars k hk0)),
        State.getVar_extend_left _ (hvars k hk0), hx k hk0]
    have hxq : ∀ k (hk : k < q.varBound), (δ0.setVar hlv1 (p.eval x)).getVar (hq k hk) = x k :=
      fun k hk ↦ by
        have hk0 : k < max p.varBound q.varBound := lt_of_lt_of_le hk (le_max_right _ _)
        rw [State.getVar_setVar_ne _ hlv1 (hq k hk) (freshVar_ne_of_lookup (hvars k hk0) 0)]
        dsimp only [δ0]
        rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Δ := [(v1, .int)]) (hvars k hk0)),
          State.getVar_extend_left _ (hvars k hk0), hx k hk0]
    have hv21 : v2 ≠ v1 := freshVar_ne_of_ne Γ (by decide)
    set δ2 : State Γ2 := (δ0.setVar hlv1 (p.eval x)).setVar hlv2 (q.eval x)
    have hwf_in : CmdWellFormed Γ
        (.seq (.letDecl v1 .int (.intLit 0)) <| .seq (.letDecl v2 .int (.intLit 0)) <|
          .seq (evalIntPolyCmd Γ2 v1 p) <| .seq (evalIntPolyCmd Γ2 v2 q) <|
          intMulCmd Γ2 out (.var v1) (.var v2)) Γ2 :=
      .seq (.letDecl hv1 (.intLit 0)) <| .seq (.letDecl hv2 (.intLit 0)) <|
      .seq (evalIntPolyCmd_wellFormed hp hlv1) <| .seq (evalIntPolyCmd_wellFormed hq hlv2) <|
      intMulCmd_wellFormed hlout (.var hlv1) (.var hlv2)
    have hmul : evalCmd ExtInterp.empty (intMulCmd Γ2 out (.var v1) (.var v2))
        (intMulCmd_wellFormed hlout (.var hlv1) (.var hlv2)) δ2 =
        PlotkinFlat.pure (δ2.setVar hlout (p.eval x * q.eval x)) := by
      rw [evalCmd_intMulCmd ExtInterp.empty hlout (.var hlv1) (.var hlv2) δ2,
        evalTerm_var ExtInterp.empty hlv1 δ2, evalTerm_var ExtInterp.empty hlv2 δ2,
        PlotkinFlat.extPair_pure]
      have g1 : δ2.getVar hlv1 = p.eval x := by
        dsimp only [δ2]; rw [State.getVar_setVar_ne _ hlv2 hlv1 hv21, State.getVar_setVar_self]
      have g2 : δ2.getVar hlv2 = q.eval x := State.getVar_setVar_self _ hlv2 _
      rw [g1, g2]
    have hin : evalCmd ExtInterp.empty _ hwf_in σ =
        PlotkinFlat.pure (δ2.setVar hlout (p.eval x * q.eval x)) :=
      (evalCmd_seq_pure ExtInterp.empty
        (evalCmd_letDecl_pure ExtInterp.empty hv1 (evalTerm_intLit ExtInterp.empty 0 σ))).trans <|
      (evalCmd_seq_pure ExtInterp.empty
        (evalCmd_letDecl_pure ExtInterp.empty hv2 (evalTerm_intLit ExtInterp.empty 0 _))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_evalIntPolyCmd hp hlv1 δ0 x hxp)).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_evalIntPolyCmd hq hlv2 _ x hxq)).trans hmul
    refine (evalCmd_scope_pure ExtInterp.empty
      (h := evalIntPolyCmd_wellFormed hvars hout) hin).trans ?_
    dsimp only [δ2, δ0]
    rw [State.restrictEq_append_two,
      State.restrictEq_setVar_left _ (Ctx.lookup_append_left hout),
      State.restrictEq_setVar_right _ hlv2 hv2,
      State.restrictEq_setVar_left _ (Ctx.lookup_concat_self hv1), State.restrictEq_extend,
      State.restrictEq_setVar_left _ hout,
      State.restrictEq_setVar_right _ (Ctx.lookup_concat_self hv1) hv1, State.restrictEq_extend]
    rfl

/-- `ERC₀` halting command for an integer polynomial `P`: terminates on `σ : State (polyCtx
P.varBound)` iff `P.eval (polyStateAssign σ) ≠ 0`. -/
def intPolyHaltCmd (P : IntPolyExpr) : Cmd ExtSig.empty :=
  let Γ := polyCtx P.varBound
  let res := freshVar Γ 0
  let Γ1 := Γ ++ [(res, Ty.int)]
  Cmd.scope <|
    .seq (.letDecl res .int (.intLit 0)) <|
    .seq (evalIntPolyCmd Γ1 res P) <|
      .whileLoop (.binOp .intEq (.var res) (.intLit 0)) .skip

theorem intPolyHaltCmd_wellFormed (P : IntPolyExpr) :
    CmdWellFormed (polyCtx P.varBound) (intPolyHaltCmd P) (polyCtx P.varBound) := by
  let Γ := polyCtx P.varBound
  let res := freshVar Γ 0
  let Γ1 := Γ ++ [(res, Ty.int)]
  have hres : res ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hlres : Γ1.lookup res = some .int := Ctx.lookup_concat_self hres
  have hvars : ∀ k < P.varBound, Γ1.lookup k = some .int := fun k hk ↦
    Ctx.lookup_append_left (polyCtx_lookup_of_lt hk)
  exact .ite (.kleeneLit .tt)
    (.seq (.letDecl hres (.intLit 0)) <| .seq (evalIntPolyCmd_wellFormed hvars hlres) <|
      .whileLoop (.binOp .intEq (.var hlres) (.intLit 0)) (.skip Γ1)) (.skip Γ)

private theorem whileLfp_skip_of_tt {Γ : Ctx} {b : Term ExtSig.empty}
    (hb : HasType Γ b .kleene) {σ : State Γ}
    (htt : evalTerm ExtInterp.empty b hb σ = PlotkinFlat.pure .tt) :
    evalCmd ExtInterp.empty (.whileLoop b .skip) (.whileLoop hb (.skip Γ)) σ = ⊥ := by
  rw [evalCmd_whileLoop ExtInterp.empty hb (.skip Γ) σ]
  simp only [evalCmd_skip, PlotkinFlat.ext_pure, State.restrictEq_refl]
  have hiter : ∀ n : ℕ, PlotkinFlat.whileIter (evalTerm ExtInterp.empty b hb)
      (fun γ ↦ PlotkinFlat.pure γ) n σ = ⊥ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [PlotkinFlat.whileIter_succ, PlotkinFlat.whileOp_def,
        htt, PlotkinFlat.ext1_pure,
        PlotkinFlat.semcond_tt, PlotkinFlat.ext_pure, ih]
  apply PlotkinFlat.ext_set; intro c
  cases c with
  | bot =>
    simpa using PlotkinFlat.bot_mem_whileLfp_iff.mpr (fun n ↦ by rw [hiter n]; exact rfl)
  | val δ =>
    simp only [PlotkinFlat.val_mem_whileLfp_iff, hiter, PlotkinFlat.mem_bot_iff,
      reduceCtorEq, exists_const]

/-- Pointwise halting characterization of `intPolyHaltCmd P`. -/
theorem terminates_intPolyHaltCmd_iff (P : IntPolyExpr) (σ : State (polyCtx P.varBound)) :
    Flat.bot ∉ evalCmd ExtInterp.empty (intPolyHaltCmd P) (intPolyHaltCmd_wellFormed P) σ ↔
      P.eval (polyStateAssign σ) ≠ 0 := by
  let Γ := polyCtx P.varBound
  let res := freshVar Γ 0
  let Γ1 := Γ ++ [(res, Ty.int)]
  have hres : res ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hlres : Γ1.lookup res = some .int := Ctx.lookup_concat_self hres
  have hvars : ∀ k < P.varBound, Γ1.lookup k = some .int := fun k hk ↦
    Ctx.lookup_append_left (polyCtx_lookup_of_lt hk)
  have hwf_in : CmdWellFormed Γ
      (.seq (.letDecl res .int (.intLit 0)) <| .seq (evalIntPolyCmd Γ1 res P) <|
        .whileLoop (.binOp .intEq (.var res) (.intLit 0)) .skip) Γ1 :=
    .seq (.letDecl hres (.intLit 0)) <| .seq (evalIntPolyCmd_wellFormed hvars hlres) <|
    .whileLoop (.binOp .intEq (.var hlres) (.intLit 0)) (.skip Γ1)
  have hx : ∀ k (hk : k < P.varBound),
      (σ.extend (τ := Ty.int) res 0).getVar (hvars k hk) = polyStateAssign σ k := fun k hk ↦ by
    rw [State.getVar_extend_left _ (polyCtx_lookup_of_lt hk)]
    simp [polyStateAssign, hk]
  set δ1 : State Γ1 := (σ.extend (τ := Ty.int) res 0).setVar hlres (P.eval (polyStateAssign σ))
  have hsc : evalCmd ExtInterp.empty (intPolyHaltCmd P) (intPolyHaltCmd_wellFormed P) σ =
      PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hwf_in.exists_append γ))
        (evalCmd ExtInterp.empty (.whileLoop (.binOp .intEq (.var res) (.intLit 0)) .skip)
          (.whileLoop (.binOp .intEq (.var hlres) (.intLit 0)) (.skip Γ1)) δ1) := by
    change evalCmd ExtInterp.empty (Cmd.scope _) (intPolyHaltCmd_wellFormed P) σ = _
    rw [evalCmd_scope ExtInterp.empty hwf_in σ,
      evalCmd_seq_pure ExtInterp.empty
        (evalCmd_letDecl_pure ExtInterp.empty hres (evalTerm_intLit ExtInterp.empty 0 σ)),
      evalCmd_seq_pure ExtInterp.empty (evalCmd_evalIntPolyCmd hvars hlres _ _ hx)]
  rw [hsc]
  have hguard : evalTerm ExtInterp.empty (.binOp .intEq (.var res) (.intLit 0))
      (.binOp .intEq (.var hlres) (.intLit 0)) δ1 =
      PlotkinFlat.pure (intEqK (P.eval (polyStateAssign σ)) 0) := by
    rw [evalTerm_intEq ExtInterp.empty (.var hlres) (.intLit 0)
      (evalTerm_var ExtInterp.empty hlres δ1) (evalTerm_intLit ExtInterp.empty 0 δ1),
      State.getVar_setVar_self]
  by_cases h0 : P.eval (polyStateAssign σ) = 0
  · have htt : evalTerm ExtInterp.empty (.binOp .intEq (.var res) (.intLit 0))
        (.binOp .intEq (.var hlres) (.intLit 0)) δ1 = PlotkinFlat.pure .tt := by
      simpa [intEqK_def, h0] using hguard
    rw [whileLfp_skip_of_tt (.binOp .intEq (.var hlres) (.intLit 0)) htt,
      PlotkinFlat.bot_mem_ext_iff]
    simp [h0]
  · have hkeq : intEqK (P.eval (polyStateAssign σ)) 0 = .ff := by
      rw [intEqK_def]; rw [ite_eq_right_iff]; exact fun h ↦ absurd h h0
    have hff : evalTerm ExtInterp.empty (.binOp .intEq (.var res) (.intLit 0))
        (.binOp .intEq (.var hlres) (.intLit 0)) δ1 = PlotkinFlat.pure .ff := by
      rwa [hkeq] at hguard
    rw [evalCmd_whileLoop_ff ExtInterp.empty (.skip Γ1) hff, PlotkinFlat.ext_pure]
    simp [PlotkinFlat.mem_pure_iff, h0]

/-- Universal termination characterization of `intPolyHaltCmd P`. -/
theorem forall_terminates_intPolyHaltCmd_iff (P : IntPolyExpr) :
    (∀ σ : State (polyCtx P.varBound),
        Flat.bot ∉ evalCmd ExtInterp.empty (intPolyHaltCmd P) (intPolyHaltCmd_wellFormed P) σ) ↔
      ∀ x : ℕ → ℤ, P.eval x ≠ 0 := by
  constructor
  · intro h x
    have hσ := (terminates_intPolyHaltCmd_iff P (stateOfPolyAssign P.varBound x)).mp
      (h (stateOfPolyAssign P.varBound x))
    have heq : P.eval (polyStateAssign (stateOfPolyAssign P.varBound x)) = P.eval x :=
      IntPolyExpr.eval_congr fun k hk ↦ polyStateAssign_stateOfPolyAssign P.varBound x hk
    rwa [heq] at hσ
  · intro h σ
    exact (terminates_intPolyHaltCmd_iff P σ).mpr (h (polyStateAssign σ))

/-! ### 4. Remark 1.1 (`r:Definability`): Non-R.E.-ness and Unprovable Totality -/

private def consInt (z : ℤ) (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => z
  | k + 1 => x k

private def substVar0Poly (e : ℕ) : IntPolyExpr → IntPolyExpr
  | .var 0 => .const (e : ℤ)
  | .var (k + 1) => .var k
  | .const z => .const z
  | .add p q => .add (substVar0Poly e p) (substVar0Poly e q)
  | .sub p q => .sub (substVar0Poly e p) (substVar0Poly e q)
  | .mul p q => .mul (substVar0Poly e p) (substVar0Poly e q)

private lemma substVar0Poly_eval (e : ℕ) (P : IntPolyExpr) (x : ℕ → ℤ) :
    (substVar0Poly e P).eval x = P.eval (consInt (e : ℤ) x) := by
  induction P with
  | var k => cases k <;> rfl
  | const _ => rfl
  | add _ _ ih1 ih2 => simp [substVar0Poly, IntPolyExpr.eval, ih1, ih2]
  | sub _ _ ih1 ih2 => simp [substVar0Poly, IntPolyExpr.eval, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [substVar0Poly, IntPolyExpr.eval, ih1, ih2]

private lemma primrec_substVar0Poly (P : IntPolyExpr) : Primrec fun e : ℕ ↦ substVar0Poly e P := by
  induction P with
  | var k =>
    cases k with
    | zero =>
      exact (IntPolyExpr.primrec_const.comp Computability.primrec_int_ofNat).of_eq fun _ ↦ rfl
    | succ k => exact Primrec.const (IntPolyExpr.var k)
  | const z => exact Primrec.const (IntPolyExpr.const z)
  | add _ _ ih1 ih2 => exact IntPolyExpr.primrec₂_add.comp ih1 ih2
  | sub _ _ ih1 ih2 => exact IntPolyExpr.primrec₂_sub.comp ih1 ih2
  | mul _ _ ih1 ih2 => exact IntPolyExpr.primrec₂_mul.comp ih1 ih2

private lemma exists_intPolyExpr_of_mvPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ∃ Q : IntPolyExpr, ∀ u : ℕ → ℤ,
      MvPolynomial.eval (Sum.elim ![u 0] (fun j : Fin m ↦ u (j.1 + 1))) P = Q.eval u := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨.const c, fun _ ↦ MvPolynomial.eval_C c⟩
  | add p q ihp ihq =>
    obtain ⟨Qp, hp⟩ := ihp; obtain ⟨Qq, hq⟩ := ihq
    exact ⟨.add Qp Qq, fun u ↦ by simp [IntPolyExpr.eval, hp u, hq u]⟩
  | mul_X p s ih =>
    obtain ⟨Qp, hp⟩ := ih
    let v : IntPolyExpr := match s with | .inl _ => .var 0 | .inr j => .var (j.1 + 1)
    refine ⟨.mul Qp v, fun u ↦ ?_⟩
    have hv : MvPolynomial.eval (Sum.elim ![u 0] (fun j : Fin m ↦ u (j.1 + 1)))
        (MvPolynomial.X s) = v.eval u := by
      rw [MvPolynomial.eval_X]
      rcases s with i | j
      · fin_cases i; rfl
      · rfl
    simp [IntPolyExpr.eval, hp u, hv]

/-- **Remark 1.1, Part 1 (`r:Definability`)**: the predicate of universally terminating `ERC₀`
integer-polynomial commands is not recursively enumerable (`¬ REPred`). -/
theorem not_rePred_intPolyHaltCmd_total :
    ¬ REPred fun P : IntPolyExpr ↦
      ∀ σ : State (polyCtx P.varBound),
        Flat.bot ∉ evalCmd ExtInterp.empty (intPolyHaltCmd P) (intPolyHaltCmd_wellFormed P) σ := by
  intro hRE
  have hRE_diag :
      REPred (· ∈ ({v : Fin 1 → ℕ | v 0 ∈ Nat.Partrec.diagonalHaltingSet} : Set (Fin 1 → ℕ))) :=
    REPred.of_manyOneReducible
      ⟨fun v : Fin 1 → ℕ ↦ v 0, (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp,
        fun _ ↦ Iff.rfl⟩ Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred
  obtain ⟨m, P₀, hP₀⟩ := MvPolynomial.isIntDiophantine_iff.mp
    (MvPolynomial.isNatDiophantine_iff_image_natCast.mp
      (MvPolynomial.isNatDiophantine_of_rePred hRE_diag))
  obtain ⟨Q₀, hQ₀⟩ := exists_intPolyExpr_of_mvPoly P₀
  have hpull : REPred fun e : ℕ ↦ e ∉ Nat.Partrec.diagonalHaltingSet := by
    refine REPred.of_manyOneReducible
      ⟨fun e : ℕ ↦ substVar0Poly e Q₀, (primrec_substVar0Poly Q₀).to_comp, fun e ↦ ?_⟩ hRE
    dsimp only
    rw [forall_terminates_intPolyHaltCmd_iff]
    have hmem : (![(e : ℤ)] : Fin 1 → ℤ) ∈
        (fun (v : Fin 1 → ℕ) i ↦ (v i : ℤ)) ''
          {v : Fin 1 → ℕ | v 0 ∈ Nat.Partrec.diagonalHaltingSet} ↔
        e ∈ Nat.Partrec.diagonalHaltingSet := by
      refine ⟨fun ⟨v, hv, hve⟩ ↦ (Int.ofNat.inj (congrFun hve 0)) ▸ hv,
        fun he ↦ ⟨![e], he, funext fun i ↦ by fin_cases i; rfl⟩⟩
    rw [← hmem.not, hP₀ ![(e : ℤ)], not_exists]
    constructor
    · intro hne x
      rw [substVar0Poly_eval, ← hQ₀ (consInt (e : ℤ) x)]
      have hcast :
          Sum.elim ![consInt (e : ℤ) x 0] (fun j : Fin m ↦ consInt (e : ℤ) x (j.1 + 1)) =
            Sum.elim ![(e : ℤ)] (fun j : Fin m ↦ x j.1) := by
        ext s; rcases s with i | j
        · fin_cases i; rfl
        · rfl
      rw [hcast]; exact hne (fun j ↦ x j.1)
    · intro hall y
      let x : ℕ → ℤ := fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0
      have hx := hall x
      rw [substVar0Poly_eval, ← hQ₀ (consInt (e : ℤ) x)] at hx
      have hcast :
          Sum.elim ![consInt (e : ℤ) x 0] (fun j : Fin m ↦ consInt (e : ℤ) x (j.1 + 1)) =
            Sum.elim ![(e : ℤ)] y := by
        ext s; rcases s with i | j
        · fin_cases i; rfl
        · simp [consInt, x]
      rwa [hcast] at hx
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hpull

/-- **Remark 1.1, Part 2 (`r:Definability`, Incompleteness of Sound R.E. Verification)**: for every
recursively enumerable set `S` of sound polynomial halting `ERC₀` programs, there exists a root-free
polynomial `P` whose `ERC₀` command terminates on all inputs yet `P ∉ S`. -/
theorem exists_true_unprovable_intPolyHaltCmd (S : Set IntPolyExpr) (hRE : REPred (· ∈ S))
    (hsound : ∀ P ∈ S, ∀ σ : State (polyCtx P.varBound),
      Flat.bot ∉ evalCmd ExtInterp.empty (intPolyHaltCmd P) (intPolyHaltCmd_wellFormed P) σ) :
    ∃ P : IntPolyExpr,
      (∀ x : ℕ → ℤ, P.eval x ≠ 0) ∧
      (∀ σ : State (polyCtx P.varBound),
        Flat.bot ∉ evalCmd ExtInterp.empty (intPolyHaltCmd P) (intPolyHaltCmd_wellFormed P) σ) ∧
      P ∉ S := by
  by_contra hnone
  refine not_rePred_intPolyHaltCmd_total (hRE.of_eq fun P ↦ ?_)
  exact ⟨hsound P, fun htot ↦ by_contra fun hnotS ↦
    hnone ⟨P, (forall_terminates_intPolyHaltCmd_iff P).mp htot, htot, hnotS⟩⟩

end Papers.arxiv_1608_05787
