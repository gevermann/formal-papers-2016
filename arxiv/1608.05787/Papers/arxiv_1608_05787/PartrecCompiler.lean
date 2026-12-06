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

public import Papers.arxiv_1608_05787.NatPairCmd
public import Mathlib.Computability.PartrecCode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Type-1 Turing-Completeness (`Proposition 5.1`) and Sequence Commands

Formalizes **Proposition 5.1** (`p:ordinarycomplete`) and the finite integer-sequence encoding
commands (`lmcs_final.tex` lines 2149–2196) inside typed `ERC(F, G)`:

- `compilePartrecCode`, `compilePartrecCode_wellFormed`, `compilePartrecCode_correct`:
  structural compiler from `Nat.Partrec.Code` to well-formed `Cmd sig`.
- **Proposition 5.1**: `exists_erc_cmd_of_partrec`, `exists_erc_cmd_of_partrec_fin`,
  `exists_erc_cmd_of_computable`, `exists_erc_cmd_of_computable_fin`, plus signed-integer
  wrappers `exists_erc_cmd_of_partrec_int` and `exists_erc_cmd_of_computable_int_fin`.
- Finite integer-sequence numbering (`encodeIntList`, `decodeIntList`) and `ERC` commands
  `exists_erc_cmd_emptySeq`, `exists_erc_cmd_appendSeq`, `exists_erc_cmd_tailSeq`,
  `exists_erc_cmd_lengthSeq`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Structural `Nat.Partrec.Code` Compiler -/

/-- Structural compiler from `Nat.Partrec.Code` into a scoped well-formed `Cmd sig` taking input
from `x : ℤ` and storing output into `y : ℤ` (works even when `x = y`). -/
def compilePartrecCode {sig : ExtSig} : (Γ : Ctx) → (x y : Var) → Nat.Partrec.Code → Cmd sig
  | _, _, y, .zero => .assign y (.intLit 0)
  | _, x, y, .succ => .assign y (.binOp .add (.var x) (.intLit 1))
  | Γ, x, y, .left =>
    let a := freshVar Γ 0; let b := freshVar Γ 1
    let Γ₂ := Γ ++ [(a, .int)] ++ [(b, .int)]
    Cmd.scope <|
      .seq (.letDecl a .int (.intLit 0)) <|
      .seq (.letDecl b .int (.intLit 0)) <|
      .seq (natUnpairCmd Γ₂ x a b) (.assign y (.var a))
  | Γ, x, y, .right =>
    let a := freshVar Γ 0; let b := freshVar Γ 1
    let Γ₂ := Γ ++ [(a, .int)] ++ [(b, .int)]
    Cmd.scope <|
      .seq (.letDecl a .int (.intLit 0)) <|
      .seq (.letDecl b .int (.intLit 0)) <|
      .seq (natUnpairCmd Γ₂ x a b) (.assign y (.var b))
  | Γ, x, y, .pair cf cg =>
    let vin := freshVar Γ 0; let va := freshVar Γ 1; let vb := freshVar Γ 2
    let Γ₃ := Γ ++ [(vin, .int)] ++ [(va, .int)] ++ [(vb, .int)]
    Cmd.scope <|
      .seq (.letDecl vin .int (.var x)) <|
      .seq (.letDecl va .int (.intLit 0)) <|
      .seq (.letDecl vb .int (.intLit 0)) <|
      .seq (compilePartrecCode Γ₃ vin va cf) <|
      .seq (compilePartrecCode Γ₃ vin vb cg) (natPairCmd Γ₃ va vb y)
  | Γ, x, y, .comp cf cg =>
    let tmp := freshVar Γ 0
    let Γ₁ := Γ ++ [(tmp, .int)]
    Cmd.scope <|
      .seq (.letDecl tmp .int (.intLit 0)) <|
      .seq (compilePartrecCode Γ₁ x tmp cg) (compilePartrecCode Γ₁ tmp y cf)
  | Γ, x, y, .prec cf cg =>
    let va := freshVar Γ 0; let vb := freshVar Γ 1; let vk := freshVar Γ 2
    let vp1 := freshVar Γ 3; let vp2 := freshVar Γ 4
    let Γ₅ := Γ ++ [(va, .int)] ++ [(vb, .int)] ++ [(vk, .int)] ++ [(vp1, .int)] ++ [(vp2, .int)]
    Cmd.scope <|
      .seq (.letDecl va .int (.intLit 0)) <|
      .seq (.letDecl vb .int (.intLit 0)) <|
      .seq (.letDecl vk .int (.intLit 0)) <|
      .seq (.letDecl vp1 .int (.intLit 0)) <|
      .seq (.letDecl vp2 .int (.intLit 0)) <|
      .seq (natUnpairCmd Γ₅ x va vb) <|
      .seq (compilePartrecCode Γ₅ va y cf) <|
      .whileLoop (.binOp .intLe (.binOp .add (.var vk) (.intLit 1)) (.var vb))
        (.seq (natPairCmd Γ₅ vk y vp1) <|
         .seq (natPairCmd Γ₅ va vp1 vp2) <|
         .seq (compilePartrecCode Γ₅ vp2 y cg) <|
          .assign vk (.binOp .add (.var vk) (.intLit 1)))
  | Γ, x, y, .rfind' cf =>
    let va := freshVar Γ 0; let vk := freshVar Γ 1
    let vp := freshVar Γ 2; let vres := freshVar Γ 3
    let Γ₄ := Γ ++ [(va, .int)] ++ [(vk, .int)] ++ [(vp, .int)] ++ [(vres, .int)]
    Cmd.scope <|
      .seq (.letDecl va .int (.intLit 0)) <|
      .seq (.letDecl vk .int (.intLit 0)) <|
      .seq (.letDecl vp .int (.intLit 0)) <|
      .seq (.letDecl vres .int (.intLit 0)) <|
      .seq (natUnpairCmd Γ₄ x va vk) <|
      .seq (natPairCmd Γ₄ va vk vp) <|
      .seq (compilePartrecCode Γ₄ vp vres cf) <|
      .seq
        (.whileLoop (.binOp .intLe (.intLit 1) (.var vres))
          (.seq (.assign vk (.binOp .add (.var vk) (.intLit 1))) <|
           .seq (natPairCmd Γ₄ va vk vp) <|
            compilePartrecCode Γ₄ vp vres cf))
        (.assign y (.var vk))

theorem compilePartrecCode_wellFormed {sig : ExtSig} (c : Nat.Partrec.Code) :
    ∀ {Γ : Ctx} {x y : Var}, Γ.lookup x = some .int → Γ.lookup y = some .int →
      CmdWellFormed Γ (compilePartrecCode (sig := sig) Γ x y c) Γ := by
  induction c with
  | zero => intro _ _ _ _ hy; exact .assign (.intLit 0) hy
  | succ => intro _ _ _ hx hy; exact .assign (.binOp .addInt (.var hx) (.intLit 1)) hy
  | left =>
    intro Γ x y hx hy
    let a := freshVar Γ 0; let b := freshVar Γ 1
    let Γ₁ := Γ ++ [(a, .int)]; let Γ₂ := Γ₁ ++ [(b, .int)]
    have ha : a ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hb : b ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlx : Γ₂.lookup x = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hx)
    have hly : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
    have hla : Γ₂.lookup a = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self ha)
    have hlb : Γ₂.lookup b = some .int := Ctx.lookup_concat_self hb
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl ha (.intLit 0)) <| .seq (.letDecl hb (.intLit 0)) <|
        .seq (natUnpairCmd_wellFormed hlx hla hlb) (.assign (.var hla) hly)) (.skip Γ)
  | right =>
    intro Γ x y hx hy
    let a := freshVar Γ 0; let b := freshVar Γ 1
    let Γ₁ := Γ ++ [(a, .int)]; let Γ₂ := Γ₁ ++ [(b, .int)]
    have ha : a ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hb : b ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlx : Γ₂.lookup x = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hx)
    have hly : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
    have hla : Γ₂.lookup a = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self ha)
    have hlb : Γ₂.lookup b = some .int := Ctx.lookup_concat_self hb
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl ha (.intLit 0)) <| .seq (.letDecl hb (.intLit 0)) <|
        .seq (natUnpairCmd_wellFormed hlx hla hlb) (.assign (.var hlb) hly)) (.skip Γ)
  | pair cf cg ihf ihg =>
    intro Γ x y hx hy
    let vin := freshVar Γ 0; let va := freshVar Γ 1; let vb := freshVar Γ 2
    let Γ₁ := Γ ++ [(vin, .int)]; let Γ₂ := Γ₁ ++ [(va, .int)]; let Γ₃ := Γ₂ ++ [(vb, .int)]
    have hvin : vin ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hva : va ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hvb : vb ∉ Γ₂.dom :=
      notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
    have hlvin : Γ₃.lookup vin = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvin))
    have hlva : Γ₃.lookup va = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hva)
    have hlvb : Γ₃.lookup vb = some .int := Ctx.lookup_concat_self hvb
    have hly : Γ₃.lookup y = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hy))
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl hvin (.var hx)) <| .seq (.letDecl hva (.intLit 0)) <|
        .seq (.letDecl hvb (.intLit 0)) <| .seq (ihf hlvin hlva) <|
        .seq (ihg hlvin hlvb) (natPairCmd_wellFormed hlva hlvb hly)) (.skip Γ)
  | comp cf cg ihf ihg =>
    intro Γ x y hx hy
    let tmp := freshVar Γ 0; let Γ₁ := Γ ++ [(tmp, .int)]
    have htmp : tmp ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hlx : Γ₁.lookup x = some .int := Ctx.lookup_append_left hx
    have hly : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
    have hltmp : Γ₁.lookup tmp = some .int := Ctx.lookup_concat_self htmp
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl htmp (.intLit 0)) <| .seq (ihg hlx hltmp) (ihf hltmp hly)) (.skip Γ)
  | prec cf cg ihf ihg =>
    intro Γ x y hx hy
    let va := freshVar Γ 0; let vb := freshVar Γ 1; let vk := freshVar Γ 2
    let vp1 := freshVar Γ 3; let vp2 := freshVar Γ 4
    let Γ₁ := Γ ++ [(va, .int)]; let Γ₂ := Γ₁ ++ [(vb, .int)]
    let Γ₃ := Γ₂ ++ [(vk, .int)]; let Γ₄ := Γ₃ ++ [(vp1, .int)]; let Γ₅ := Γ₄ ++ [(vp2, .int)]
    have hva : va ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hvb : vb ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hvk : vk ∉ Γ₂.dom :=
      notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
    have hvp1 : vp1 ∉ Γ₃.dom :=
      notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 3)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))
    have hvp2 : vp2 ∉ Γ₄.dom :=
      notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat
        (freshVar_notMem_dom Γ 4) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))
    have hlx : Γ₅.lookup x = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left (Ctx.lookup_append_left hx))))
    have hly : Γ₅.lookup y = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left (Ctx.lookup_append_left hy))))
    have hlva : Γ₅.lookup va = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left (Ctx.lookup_concat_self hva))))
    have hlvb : Γ₅.lookup vb = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_concat_self hvb)))
    have hlvk : Γ₅.lookup vk = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvk))
    have hlvp1 : Γ₅.lookup vp1 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvp1)
    have hlvp2 : Γ₅.lookup vp2 = some .int := Ctx.lookup_concat_self hvp2
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl hva (.intLit 0)) <| .seq (.letDecl hvb (.intLit 0)) <|
        .seq (.letDecl hvk (.intLit 0)) <| .seq (.letDecl hvp1 (.intLit 0)) <|
        .seq (.letDecl hvp2 (.intLit 0)) <| .seq (natUnpairCmd_wellFormed hlx hlva hlvb) <|
        .seq (ihf hlva hly) <|
        .whileLoop (.binOp .intLe (.binOp .addInt (.var hlvk) (.intLit 1)) (.var hlvb))
          (.seq (natPairCmd_wellFormed hlvk hly hlvp1) <|
           .seq (natPairCmd_wellFormed hlva hlvp1 hlvp2) <|
           .seq (ihg hlvp2 hly) <|
            .assign (.binOp .addInt (.var hlvk) (.intLit 1)) hlvk)) (.skip Γ)
  | rfind' cf ihf =>
    intro Γ x y hx hy
    let va := freshVar Γ 0; let vk := freshVar Γ 1
    let vp := freshVar Γ 2; let vres := freshVar Γ 3
    let Γ₁ := Γ ++ [(va, .int)]; let Γ₂ := Γ₁ ++ [(vk, .int)]
    let Γ₃ := Γ₂ ++ [(vp, .int)]; let Γ₄ := Γ₃ ++ [(vres, .int)]
    have hva : va ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hvk : vk ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hvp : vp ∉ Γ₂.dom :=
      notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
    have hvres : vres ∉ Γ₃.dom :=
      notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 3)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))
    have hlx : Γ₄.lookup x = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left hx)))
    have hly : Γ₄.lookup y = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left hy)))
    have hlva : Γ₄.lookup va = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_concat_self hva)))
    have hlvk : Γ₄.lookup vk = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvk))
    have hlvp : Γ₄.lookup vp = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvp)
    have hlvres : Γ₄.lookup vres = some .int := Ctx.lookup_concat_self hvres
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl hva (.intLit 0)) <| .seq (.letDecl hvk (.intLit 0)) <|
        .seq (.letDecl hvp (.intLit 0)) <| .seq (.letDecl hvres (.intLit 0)) <|
        .seq (natUnpairCmd_wellFormed hlx hlva hlvk) <|
        .seq (natPairCmd_wellFormed hlva hlvk hlvp) <|
        .seq (ihf hlvp hlvres) <|
        .seq
          (.whileLoop (.binOp .intLe (.intLit 1) (.var hlvres))
            (.seq (.assign (.binOp .addInt (.var hlvk) (.intLit 1)) hlvk) <|
             .seq (natPairCmd_wellFormed hlva hlvk hlvp) <|
              ihf hlvp hlvres))
          (.assign (.var hlvk) hly)) (.skip Γ)

private lemma restrictEq_extend2_setVar {Γ : Ctx} (σ : State Γ) {a b y : Var} {τa τb τy : Ty}
    (ha : a ∉ Γ.dom) (hb : b ∉ (Γ ++ [(a, τa)]).dom) (hy : Γ.lookup y = some τy)
    (va va' : τa.Val) (vb vb' : τb.Val) (vy : τy.Val) :
    let Γ₂ := Γ ++ [(a, τa)] ++ [(b, τb)]
    let hla : Γ₂.lookup a = some τa := Ctx.lookup_append_left (Ctx.lookup_concat_self ha)
    let hlb : Γ₂.lookup b = some τb := Ctx.lookup_concat_self hb
    let hly : Γ₂.lookup y = some τy := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
    State.restrictEq ⟨[(a, τa), (b, τb)], by simp⟩
      ((((σ.extend a va).extend b vb).setVar hla va').setVar hlb vb' |>.setVar hly vy) =
      σ.setVar hy vy := by
  intro Γ₂ hla hlb hly
  have hly₁ : (Γ ++ [(a, τa)]).lookup y = some τy := Ctx.lookup_append_left hy
  have hla₁ : (Γ ++ [(a, τa)]).lookup a = some τa := Ctx.lookup_concat_self ha
  rw [State.restrictEq_append_two, State.restrictEq_setVar_left _ hly₁,
    State.restrictEq_setVar_left _ hy, State.restrictEq_setVar_right _ hlb hb,
    State.restrictEq_setVar_left _ hla₁, State.restrictEq_extend,
    State.restrictEq_setVar_right _ hla₁ ha, State.restrictEq_extend]

/-- Soundness and termination of `compilePartrecCode`: whenever `m ∈ c.eval n`, executing
`compilePartrecCode Γ x y c` from `σ` with `σ(x) = n` deterministically terminates and yields
`σ[y ↦ m]` (leaving all other variables in `Γ` untouched). -/
theorem compilePartrecCode_correct {sig : ExtSig} (I : ExtInterp sig) (c : Nat.Partrec.Code) :
    ∀ {Γ : Ctx} {x y : Var} (hx : Γ.lookup x = some .int) (hy : Γ.lookup y = some .int)
      {σ : State Γ} {n m : ℕ},
      σ.getVar hx = (n : ℤ) → m ∈ c.eval n →
      evalCmd I (compilePartrecCode (sig := sig) Γ x y c)
        (compilePartrecCode_wellFormed c hx hy) σ =
        PlotkinFlat.pure (σ.setVar hy (m : ℤ)) := by
  induction c with
  | zero =>
    intro Γ x y hx hy σ n m _ hm
    have hm0 : m = 0 := by simpa [Nat.Partrec.Code.eval, pure, PFun.pure] using hm
    subst hm0
    exact evalCmd_assign_pure I hy (evalTerm_intLit I 0 σ)
  | succ =>
    intro Γ x y hx hy σ n m hn hm
    have hm1 : m = n + 1 := by simpa [Nat.Partrec.Code.eval] using hm
    subst hm1
    have et : evalTerm I (.binOp .add (.var x) (.intLit 1))
        (.binOp .addInt (.var hx) (.intLit 1)) σ = PlotkinFlat.pure ((n + 1 : ℕ) : ℤ) := by
      rw [evalTerm_add_int I (.var hx) (.intLit 1) (evalTerm_var I hx σ) (evalTerm_intLit I 1 σ),
        hn, Nat.cast_add, Nat.cast_one]
    exact evalCmd_assign_pure I hy et
  | left =>
    intro Γ x y hx hy σ n m hn hm
    have hm1 : m = n.unpair.1 := by simpa [Nat.Partrec.Code.eval] using hm
    subst hm1
    let a := freshVar Γ 0; let b := freshVar Γ 1
    let Γ₁ := Γ ++ [(a, .int)]; let Γ₂ := Γ₁ ++ [(b, .int)]
    have ha : a ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hb : b ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlx : Γ₂.lookup x = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hx)
    have hly : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
    have hla : Γ₂.lookup a = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self ha)
    have hlb : Γ₂.lookup b = some .int := Ctx.lookup_concat_self hb
    have hab : a ≠ b := freshVar_ne_of_ne Γ (by decide)
    have hwf_in : CmdWellFormed (sig := sig) Γ (.seq (.letDecl a .int (.intLit 0))
        (.seq (.letDecl b .int (.intLit 0))
          (.seq (natUnpairCmd Γ₂ x a b) (.assign y (.var a))))) Γ₂ :=
      .seq (.letDecl ha (.intLit 0)) <| .seq (.letDecl hb (.intLit 0)) <|
        .seq (natUnpairCmd_wellFormed hlx hla hlb) (.assign (.var hla) hly)
    have hgetx : ((σ.extend a (0 : ℤ)).extend b (0 : ℤ)).getVar hlx = (n : ℤ) := by
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left hx), State.getVar_extend_left _ hx, hn]
    have hin : evalCmd I _ hwf_in σ =
        PlotkinFlat.pure (((((σ.extend a (0 : ℤ)).extend b (0 : ℤ)).setVar hla
          (n.unpair.1 : ℤ)).setVar hlb (n.unpair.2 : ℤ)).setVar hly (n.unpair.1 : ℤ)) := by
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I ha (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hb (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_natUnpairCmd I hlx hla hlb hab hgetx),
        evalCmd_assign_pure I hly (evalTerm_var I hla _),
        State.getVar_setVar_ne _ hlb hla hab.symm, State.getVar_setVar_self]
    exact (evalCmd_scope_pure I (h := compilePartrecCode_wellFormed .left hx hy) hin).trans
      (by rw [restrictEq_extend2_setVar σ ha hb hy 0 _ 0 _ _])
  | right =>
    intro Γ x y hx hy σ n m hn hm
    have hm2 : m = n.unpair.2 := by simpa [Nat.Partrec.Code.eval] using hm
    subst hm2
    let a := freshVar Γ 0; let b := freshVar Γ 1
    let Γ₁ := Γ ++ [(a, .int)]; let Γ₂ := Γ₁ ++ [(b, .int)]
    have ha : a ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hb : b ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlx : Γ₂.lookup x = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hx)
    have hly : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
    have hla : Γ₂.lookup a = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self ha)
    have hlb : Γ₂.lookup b = some .int := Ctx.lookup_concat_self hb
    have hab : a ≠ b := freshVar_ne_of_ne Γ (by decide)
    have hwf_in : CmdWellFormed (sig := sig) Γ (.seq (.letDecl a .int (.intLit 0))
        (.seq (.letDecl b .int (.intLit 0))
          (.seq (natUnpairCmd Γ₂ x a b) (.assign y (.var b))))) Γ₂ :=
      .seq (.letDecl ha (.intLit 0)) <| .seq (.letDecl hb (.intLit 0)) <|
        .seq (natUnpairCmd_wellFormed hlx hla hlb) (.assign (.var hlb) hly)
    have hgetx : ((σ.extend a (0 : ℤ)).extend b (0 : ℤ)).getVar hlx = (n : ℤ) := by
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left hx), State.getVar_extend_left _ hx, hn]
    have hin : evalCmd I _ hwf_in σ =
        PlotkinFlat.pure (((((σ.extend a (0 : ℤ)).extend b (0 : ℤ)).setVar hla
          (n.unpair.1 : ℤ)).setVar hlb (n.unpair.2 : ℤ)).setVar hly (n.unpair.2 : ℤ)) := by
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I ha (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hb (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_natUnpairCmd I hlx hla hlb hab hgetx),
        evalCmd_assign_pure I hly (evalTerm_var I hlb _), State.getVar_setVar_self]
    exact (evalCmd_scope_pure I (h := compilePartrecCode_wellFormed .right hx hy) hin).trans
      (by rw [restrictEq_extend2_setVar σ ha hb hy 0 _ 0 _ _])
  | pair cf cg ihf ihg =>
    intro Γ x y hx hy σ n m hn hm
    dsimp only [Nat.Partrec.Code.eval] at hm
    rw [seq_eq_bind_map, Part.bind_eq_bind, Part.mem_bind_iff] at hm
    rcases hm with ⟨f', hf', hmg⟩
    rw [Part.map_eq_map, Part.mem_map_iff] at hf' hmg
    rcases hf' with ⟨mf, hmf, rfl⟩
    rcases hmg with ⟨mg, hmg, rfl⟩
    let vin := freshVar Γ 0; let va := freshVar Γ 1; let vb := freshVar Γ 2
    let Γ₁ := Γ ++ [(vin, .int)]; let Γ₂ := Γ₁ ++ [(va, .int)]; let Γ₃ := Γ₂ ++ [(vb, .int)]
    have hvin : vin ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hva : va ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hvb : vb ∉ Γ₂.dom :=
      notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
    have hlvin : Γ₃.lookup vin = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvin))
    have hlva : Γ₃.lookup va = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hva)
    have hlvb : Γ₃.lookup vb = some .int := Ctx.lookup_concat_self hvb
    have hly : Γ₃.lookup y = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hy))
    have hvavin : va ≠ vin := freshVar_ne_of_ne Γ (by decide)
    have hvbva : vb ≠ va := freshVar_ne_of_ne Γ (by decide)
    set δ0 : State Γ₃ := ((σ.extend vin (n : ℤ)).extend va (0 : ℤ)).extend vb (0 : ℤ)
    have hgetin0 : δ0.getVar hlvin = (n : ℤ) := by
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_concat_self hvin)),
        State.getVar_extend_left _ (Ctx.lookup_concat_self hvin), State.getVar_extend_self _ hvin]
    have hgetin1 : (δ0.setVar hlva (mf : ℤ)).getVar hlvin = (n : ℤ) := by
      rw [State.getVar_setVar_ne _ hlva hlvin hvavin, hgetin0]
    have hgeta2 : ((δ0.setVar hlva (mf : ℤ)).setVar hlvb (mg : ℤ)).getVar hlva = (mf : ℤ) := by
      rw [State.getVar_setVar_ne _ hlvb hlva hvbva, State.getVar_setVar_self]
    have hgetb2 : ((δ0.setVar hlva (mf : ℤ)).setVar hlvb (mg : ℤ)).getVar hlvb = (mg : ℤ) :=
      State.getVar_setVar_self _ hlvb _
    have hwf_in : CmdWellFormed (sig := sig) Γ (.seq (.letDecl vin .int (.var x)) <|
        .seq (.letDecl va .int (.intLit 0)) <| .seq (.letDecl vb .int (.intLit 0)) <|
        .seq (compilePartrecCode Γ₃ vin va cf) <|
        .seq (compilePartrecCode Γ₃ vin vb cg) (natPairCmd Γ₃ va vb y)) Γ₃ :=
      .seq (.letDecl hvin (.var hx)) <| .seq (.letDecl hva (.intLit 0)) <|
        .seq (.letDecl hvb (.intLit 0)) <| .seq (compilePartrecCode_wellFormed cf hlvin hlva) <|
        .seq (compilePartrecCode_wellFormed cg hlvin hlvb) (natPairCmd_wellFormed hlva hlvb hly)
    have hin : evalCmd I _ hwf_in σ =
        PlotkinFlat.pure
          (((δ0.setVar hlva (mf : ℤ)).setVar hlvb (mg : ℤ)).setVar hly (Nat.pair mf mg : ℤ)) := by
      have hgx : evalTerm I (.var x) (.var hx) σ = PlotkinFlat.pure (n : ℤ) := by
        rw [evalTerm_var I hx, hn]
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hvin hgx),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hva (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvb (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (ihf hlvin hlva hgetin0 hmf),
        evalCmd_seq_pure I (ihg hlvin hlvb hgetin1 hmg),
        evalCmd_natPairCmd I hlva hlvb hly hgeta2 hgetb2]
    have hrest : State.restrictEq hwf_in.exists_append
        (((δ0.setVar hlva (mf : ℤ)).setVar hlvb (mg : ℤ)).setVar hly (Nat.pair mf mg : ℤ)) =
        σ.setVar hy (Nat.pair mf mg : ℤ) := by
      have hly₂ : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
      have hly₁ : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
      have hlva₂ : Γ₂.lookup va = some .int := Ctx.lookup_concat_self hva
      dsimp only [δ0]
      rw [State.restrictEq_append_three, State.restrictEq_setVar_left _ hly₂,
        State.restrictEq_setVar_left _ hly₁, State.restrictEq_setVar_left _ hy,
        State.restrictEq_setVar_right _ hlvb hvb, State.restrictEq_setVar_left _ hlva₂,
        State.restrictEq_extend, State.restrictEq_setVar_right _ hlva₂ hva,
        State.restrictEq_extend, State.restrictEq_extend]
    exact (evalCmd_scope_pure I (h := compilePartrecCode_wellFormed (.pair cf cg) hx hy) hin).trans
      (by rw [hrest])
  | comp cf cg ihf ihg =>
    intro Γ x y hx hy σ n m hn hm
    have hm' : m ∈ Part.bind (cg.eval n) (fun k ↦ cf.eval k) := hm
    rcases Part.mem_bind_iff.mp hm' with ⟨k, hkg, hmf⟩
    let tmp := freshVar Γ 0; let Γ₁ := Γ ++ [(tmp, .int)]
    have htmp : tmp ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hlx : Γ₁.lookup x = some .int := Ctx.lookup_append_left hx
    have hly : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
    have hltmp : Γ₁.lookup tmp = some .int := Ctx.lookup_concat_self htmp
    have hwf_in : CmdWellFormed (sig := sig) Γ (.seq (.letDecl tmp .int (.intLit 0))
        (.seq (compilePartrecCode Γ₁ x tmp cg) (compilePartrecCode Γ₁ tmp y cf))) Γ₁ :=
      .seq (.letDecl htmp (.intLit 0)) <|
        .seq (compilePartrecCode_wellFormed cg hlx hltmp)
          (compilePartrecCode_wellFormed cf hltmp hly)
    have hgetx : (σ.extend tmp (0 : ℤ)).getVar hlx = (n : ℤ) := by
      rw [State.getVar_extend_left σ hx, hn]
    have hin : evalCmd I _ hwf_in σ =
        PlotkinFlat.pure (((σ.extend tmp (0 : ℤ)).setVar hltmp (k : ℤ)).setVar hly (m : ℤ)) := by
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I htmp (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (ihg hlx hltmp hgetx hkg),
        ihf hltmp hly (State.getVar_setVar_self _ hltmp _) hmf]
    have hrest : State.restrictEq hwf_in.exists_append
        (((σ.extend tmp (0 : ℤ)).setVar hltmp (k : ℤ)).setVar hly (m : ℤ)) =
        σ.setVar hy (m : ℤ) := by
      rw [State.restrictEq_setVar_left _ hy, State.restrictEq_setVar_right _ hltmp htmp,
        State.restrictEq_extend]
    exact (evalCmd_scope_pure I (h := compilePartrecCode_wellFormed (.comp cf cg) hx hy) hin).trans
      (by rw [hrest])
  | prec cf cg ihf ihg =>
    intro Γ x y hx hy σ n m hn hm
    let va := freshVar Γ 0; let vb := freshVar Γ 1; let vk := freshVar Γ 2
    let vp1 := freshVar Γ 3; let vp2 := freshVar Γ 4
    let Γ₁ := Γ ++ [(va, .int)]; let Γ₂ := Γ₁ ++ [(vb, .int)]
    let Γ₃ := Γ₂ ++ [(vk, .int)]; let Γ₄ := Γ₃ ++ [(vp1, .int)]; let Γ₅ := Γ₄ ++ [(vp2, .int)]
    have hva : va ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hvb : vb ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hvk : vk ∉ Γ₂.dom :=
      notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
    have hvp1 : vp1 ∉ Γ₃.dom :=
      notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 3)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))
    have hvp2 : vp2 ∉ Γ₄.dom :=
      notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat
        (freshVar_notMem_dom Γ 4) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))
    have hlx : Γ₅.lookup x = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left (Ctx.lookup_append_left hx))))
    have hly : Γ₅.lookup y = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left (Ctx.lookup_append_left hy))))
    have hlva : Γ₅.lookup va = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left (Ctx.lookup_concat_self hva))))
    have hlvb : Γ₅.lookup vb = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_concat_self hvb)))
    have hlvk : Γ₅.lookup vk = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvk))
    have hlvp1 : Γ₅.lookup vp1 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvp1)
    have hlvp2 : Γ₅.lookup vp2 = some .int := Ctx.lookup_concat_self hvp2
    have hvab : va ≠ vb := freshVar_ne_of_ne Γ (by decide)
    have hyva : y ≠ va := (freshVar_ne_of_lookup hy 0).symm
    have hyvb : y ≠ vb := (freshVar_ne_of_lookup hy 1).symm
    have hyvk : y ≠ vk := (freshVar_ne_of_lookup hy 2).symm
    have hvp1a : vp1 ≠ va := freshVar_ne_of_ne Γ (by decide)
    have hvp1b : vp1 ≠ vb := freshVar_ne_of_ne Γ (by decide)
    have hvp1k : vp1 ≠ vk := freshVar_ne_of_ne Γ (by decide)
    have hvp2a : vp2 ≠ va := freshVar_ne_of_ne Γ (by decide)
    have hvp2b : vp2 ≠ vb := freshVar_ne_of_ne Γ (by decide)
    have hvp2k : vp2 ≠ vk := freshVar_ne_of_ne Γ (by decide)
    have hvka : vk ≠ va := freshVar_ne_of_ne Γ (by decide)
    have hvkb : vk ≠ vb := freshVar_ne_of_ne Γ (by decide)
    have hvp1y : vp1 ≠ y := freshVar_ne_of_lookup hy 3
    have hvp2y : vp2 ≠ y := freshVar_ne_of_lookup hy 4
    set a := n.unpair.1
    set b := n.unpair.2
    have hn_pair : n = Nat.pair a b := (Nat.pair_unpair n).symm
    have hprec_vals : ∀ j ≤ b, ∀ v, v ∈ (Nat.Partrec.Code.prec cf cg).eval (Nat.pair a j) →
        ∀ k ≤ j, ∃ u, u ∈ (Nat.Partrec.Code.prec cf cg).eval (Nat.pair a k) := by
      intro j _ v hv k hkj
      induction j generalizing v with
      | zero => exact ⟨v, (by omega : k = 0) ▸ hv⟩
      | succ j ihj =>
        by_cases hkj' : k = j + 1
        · exact ⟨v, hkj' ▸ hv⟩
        · rw [Nat.Partrec.Code.eval_prec_succ] at hv
          obtain ⟨u, hu, _⟩ := Part.mem_bind_iff.mp hv
          exact ihj (by omega) u hu (by omega)
    let bLoop : Term sig := .binOp .intLe (.binOp .add (.var vk) (.intLit 1)) (.var vb)
    let sLoop : Cmd sig :=
      .seq (natPairCmd Γ₅ vk y vp1) <|
      .seq (natPairCmd Γ₅ va vp1 vp2) <|
      .seq (compilePartrecCode Γ₅ vp2 y cg) <|
        .assign vk (.binOp .add (.var vk) (.intLit 1))
    have hbLoop : HasType Γ₅ bLoop .kleene :=
      .binOp .intLe (.binOp .addInt (.var hlvk) (.intLit 1)) (.var hlvb)
    have hsLoop : CmdWellFormed Γ₅ sLoop Γ₅ :=
      .seq (natPairCmd_wellFormed hlvk hly hlvp1) <|
      .seq (natPairCmd_wellFormed hlva hlvp1 hlvp2) <|
      .seq (compilePartrecCode_wellFormed cg hlvp2 hly)
        (.assign (.binOp .addInt (.var hlvk) (.intLit 1)) hlvk)
    have hloop : ∀ (remSteps k val_k : ℕ) (δ : State Γ₅),
        k + remSteps = b →
        δ.getVar hlva = (a : ℤ) → δ.getVar hlvb = (b : ℤ) →
        δ.getVar hlvk = (k : ℤ) → δ.getVar hly = (val_k : ℤ) →
        val_k ∈ (Nat.Partrec.Code.prec cf cg).eval (Nat.pair a k) →
        ∃ (p1f p2f : ℤ),
          evalCmd I (.whileLoop bLoop sLoop) (.whileLoop hbLoop hsLoop) δ =
            PlotkinFlat.pure
              ((((δ.setVar hlvp1 p1f).setVar hlvp2 p2f).setVar hly (m : ℤ)).setVar hlvk
                (b : ℤ)) := by
      intro remSteps
      induction remSteps with
      | zero =>
        intro k val_k δ hkb _ hdb hdk hdy hval
        have hk : k = b := by omega
        subst hk
        have hmeq : val_k = m := Part.mem_unique hval (hn_pair ▸ hm)
        subst hmeq
        refine ⟨δ.getVar hlvp1, δ.getVar hlvp2, ?_⟩
        have hbff : evalTerm I bLoop hbLoop δ = PlotkinFlat.pure .ff := by
          rw [evalTerm_intLe I (.binOp .addInt (.var hlvk) (.intLit 1)) (.var hlvb)
            (evalTerm_add_int I (.var hlvk) (.intLit 1) (evalTerm_var I hlvk δ)
              (evalTerm_intLit I 1 δ))
            (evalTerm_var I hlvb δ)]
          have hnot : ¬ (b : ℤ) + 1 ≤ (b : ℤ) := by omega
          simp only [intLeK_def, hdk, hdb, hnot, ↓reduceIte]
        rw [evalCmd_whileLoop_ff I hsLoop hbff]
        simp only [State.setVar_eq_self, ← hdy, ← hdk]
      | succ r ih =>
        intro k val_k δ hkb hda hdb hdk hdy hval
        obtain ⟨val_next, hval_next⟩ := hprec_vals b le_rfl m (hn_pair ▸ hm) (k + 1) (by omega)
        have hstep_g : val_next ∈ cg.eval (Nat.pair a (Nat.pair k val_k)) := by
          rw [Nat.Partrec.Code.eval_prec_succ] at hval_next
          obtain ⟨u, hu, hgu⟩ := Part.mem_bind_iff.mp hval_next
          exact (Part.mem_unique hu hval) ▸ hgu
        have hbtt : evalTerm I bLoop hbLoop δ = PlotkinFlat.pure .tt := by
          rw [evalTerm_intLe I (.binOp .addInt (.var hlvk) (.intLit 1)) (.var hlvb)
            (evalTerm_add_int I (.var hlvk) (.intLit 1) (evalTerm_var I hlvk δ)
              (evalTerm_intLit I 1 δ))
            (evalTerm_var I hlvb δ)]
          have hle : (k : ℤ) + 1 ≤ (b : ℤ) := by omega
          simp only [intLeK_def, hdk, hdb, hle, ↓reduceIte]
        let δ₁ := (((δ.setVar hlvp1 (Nat.pair k val_k : ℤ)).setVar hlvp2
          (Nat.pair a (Nat.pair k val_k) : ℤ)).setVar hly (val_next : ℤ)).setVar hlvk
          ((k + 1 : ℕ) : ℤ)
        have hstep : evalCmd I sLoop hsLoop δ = PlotkinFlat.pure δ₁ := by
          have hga1 : (δ.setVar hlvp1 (Nat.pair k val_k : ℤ)).getVar hlva = (a : ℤ) := by
            rw [State.getVar_setVar_ne _ hlvp1 hlva hvp1a, hda]
          rw [evalCmd_seq_pure I (evalCmd_natPairCmd I hlvk hly hlvp1 hdk hdy),
            evalCmd_seq_pure I
              (evalCmd_natPairCmd I hlva hlvp1 hlvp2 hga1 (State.getVar_setVar_self _ hlvp1 _)),
            evalCmd_seq_pure I (ihg hlvp2 hly (State.getVar_setVar_self _ hlvp2 _) hstep_g),
            evalCmd_assign_pure I hlvk
              (evalTerm_add_int I (.var hlvk) (.intLit 1) (evalTerm_var I hlvk _)
                (evalTerm_intLit I 1 _))]
          simp only [State.getVar_setVar_ne _ hly hlvk hyvk,
            State.getVar_setVar_ne _ hlvp2 hlvk hvp2k,
            State.getVar_setVar_ne _ hlvp1 hlvk hvp1k, hdk, Nat.cast_add, Nat.cast_one, δ₁]
        rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
        have hda1 : δ₁.getVar hlva = (a : ℤ) := by
          simp only [δ₁, State.getVar_setVar_ne _ hlvk hlva hvka,
            State.getVar_setVar_ne _ hly hlva hyva, State.getVar_setVar_ne _ hlvp2 hlva hvp2a,
            State.getVar_setVar_ne _ hlvp1 hlva hvp1a, hda]
        have hdb1 : δ₁.getVar hlvb = (b : ℤ) := by
          simp only [δ₁, State.getVar_setVar_ne _ hlvk hlvb hvkb,
            State.getVar_setVar_ne _ hly hlvb hyvb, State.getVar_setVar_ne _ hlvp2 hlvb hvp2b,
            State.getVar_setVar_ne _ hlvp1 hlvb hvp1b, hdb]
        have hdk1 : δ₁.getVar hlvk = ((k + 1 : ℕ) : ℤ) := State.getVar_setVar_self _ hlvk _
        have hdy1 : δ₁.getVar hly = (val_next : ℤ) := by
          rw [State.getVar_setVar_ne _ hlvk hly hyvk.symm, State.getVar_setVar_self]
        obtain ⟨p1f, p2f, hrec⟩ := ih (k + 1) val_next δ₁ (by omega) hda1 hdb1 hdk1 hdy1 hval_next
        refine ⟨p1f, p2f, ?_⟩
        rw [hrec]; congr 1; dsimp only [δ₁]
        rw [State.setVar_setVar_comm _ hlvk hlvp1 hvp1k.symm,
          State.setVar_setVar_comm _ hly hlvp1 hvp1y.symm,
          State.setVar_setVar_comm _ hlvp2 hlvp1 (freshVar_ne_of_ne Γ (by decide)),
          State.setVar_setVar_self,
          State.setVar_setVar_comm _ hlvk hlvp2 hvp2k.symm,
          State.setVar_setVar_comm _ hly hlvp2 hvp2y.symm,
          State.setVar_setVar_self,
          State.setVar_setVar_comm _ hlvk hly hyvk.symm,
          State.setVar_setVar_self, State.setVar_setVar_self]
    obtain ⟨v0, hv0⟩ := hprec_vals b le_rfl m (hn_pair ▸ hm) 0 (Nat.zero_le b)
    have hv0_f : v0 ∈ cf.eval a := by simpa [Nat.Partrec.Code.eval] using hv0
    set δ0 : State Γ₅ :=
      ((((σ.extend va (0 : ℤ)).extend vb (0 : ℤ)).extend vk (0 : ℤ)).extend vp1 (0 : ℤ)).extend
        vp2 (0 : ℤ)
    have hgetx0 : δ0.getVar hlx = (n : ℤ) := by
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_append_left
            (Ctx.lookup_append_left (Ctx.lookup_append_left hx)))),
        State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_append_left
            (Ctx.lookup_append_left hx))),
        State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_append_left hx)),
        State.getVar_extend_left _ (Ctx.lookup_append_left hx), State.getVar_extend_left _ hx, hn]
    set δ1 : State Γ₅ := (δ0.setVar hlva (a : ℤ)).setVar hlvb (b : ℤ)
    have hda1 : δ1.getVar hlva = (a : ℤ) := by
      rw [State.getVar_setVar_ne _ hlvb hlva hvab.symm, State.getVar_setVar_self]
    have hdb1 : δ1.getVar hlvb = (b : ℤ) := State.getVar_setVar_self _ hlvb _
    have hdk1 : δ1.getVar hlvk = ((0 : ℕ) : ℤ) := by
      dsimp only [δ1, δ0]
      rw [State.getVar_setVar_ne _ hlvb hlvk hvkb.symm,
        State.getVar_setVar_ne _ hlva hlvk hvka.symm,
        State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_concat_self hvk)),
        State.getVar_extend_left _ (Ctx.lookup_concat_self hvk), State.getVar_extend_self _ hvk]
      rfl
    set δ2 : State Γ₅ := δ1.setVar hly (v0 : ℤ)
    have hda2 : δ2.getVar hlva = (a : ℤ) := by
      rw [State.getVar_setVar_ne _ hly hlva hyva, hda1]
    have hdb2 : δ2.getVar hlvb = (b : ℤ) := by
      rw [State.getVar_setVar_ne _ hly hlvb hyvb, hdb1]
    have hdk2 : δ2.getVar hlvk = ((0 : ℕ) : ℤ) := by
      rw [State.getVar_setVar_ne _ hly hlvk hyvk, hdk1]
    have hdy2 : δ2.getVar hly = (v0 : ℤ) := State.getVar_setVar_self _ hly _
    obtain ⟨p1f, p2f, hfin⟩ := hloop b 0 v0 δ2 (zero_add b) hda2 hdb2 hdk2 hdy2 hv0
    have hwf_in : CmdWellFormed (sig := sig) Γ (.seq (.letDecl va .int (.intLit 0)) <|
        .seq (.letDecl vb .int (.intLit 0)) <| .seq (.letDecl vk .int (.intLit 0)) <|
        .seq (.letDecl vp1 .int (.intLit 0)) <| .seq (.letDecl vp2 .int (.intLit 0)) <|
        .seq (natUnpairCmd Γ₅ x va vb) <| .seq (compilePartrecCode Γ₅ va y cf) <|
          .whileLoop bLoop sLoop) Γ₅ :=
      .seq (.letDecl hva (.intLit 0)) <| .seq (.letDecl hvb (.intLit 0)) <|
        .seq (.letDecl hvk (.intLit 0)) <| .seq (.letDecl hvp1 (.intLit 0)) <|
        .seq (.letDecl hvp2 (.intLit 0)) <| .seq (natUnpairCmd_wellFormed hlx hlva hlvb) <|
        .seq (compilePartrecCode_wellFormed cf hlva hly) (.whileLoop hbLoop hsLoop)
    have hin : evalCmd I _ hwf_in σ =
        PlotkinFlat.pure
          ((((δ2.setVar hlvp1 p1f).setVar hlvp2 p2f).setVar hly (m : ℤ)).setVar hlvk (b : ℤ)) := by
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hva (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvb (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvk (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvp1 (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvp2 (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_natUnpairCmd I hlx hlva hlvb hvab hgetx0),
        evalCmd_seq_pure I (ihf hlva hly hda1 hv0_f), hfin]
    have hrest : State.restrictEq hwf_in.exists_append
        ((((δ2.setVar hlvp1 p1f).setVar hlvp2 p2f).setVar hly (m : ℤ)).setVar hlvk (b : ℤ)) =
        σ.setVar hy (m : ℤ) := by
      have hly₄ : Γ₄.lookup y = some .int :=
        Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
          (Ctx.lookup_append_left hy)))
      have hly₃ : Γ₃.lookup y = some .int :=
        Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hy))
      have hly₂ : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
      have hly₁ : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
      have hlvp1₄ : Γ₄.lookup vp1 = some .int := Ctx.lookup_concat_self hvp1
      have hlvk₄ : Γ₄.lookup vk = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvk)
      have hlvk₃ : Γ₃.lookup vk = some .int := Ctx.lookup_concat_self hvk
      have hlvb₄ : Γ₄.lookup vb = some .int :=
        Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvb))
      have hlvb₃ : Γ₃.lookup vb = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvb)
      have hlvb₂ : Γ₂.lookup vb = some .int := Ctx.lookup_concat_self hvb
      have hlva₄ : Γ₄.lookup va = some .int :=
        Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
          (Ctx.lookup_concat_self hva)))
      have hlva₃ : Γ₃.lookup va = some .int :=
        Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hva))
      have hlva₂ : Γ₂.lookup va = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hva)
      have hlva₁ : Γ₁.lookup va = some .int := Ctx.lookup_concat_self hva
      dsimp only [δ2, δ1, δ0]
      rw [State.restrictEq_append_five, State.restrictEq_setVar_left _ hlvk₄,
        State.restrictEq_setVar_left _ hly₄, State.restrictEq_setVar_right _ hlvp2 hvp2,
        State.restrictEq_setVar_left _ hlvp1₄, State.restrictEq_setVar_left _ hly₄,
        State.restrictEq_setVar_left _ hlvb₄, State.restrictEq_setVar_left _ hlva₄,
        State.restrictEq_extend,
        State.restrictEq_setVar_left _ hlvk₃, State.restrictEq_setVar_left _ hly₃,
        State.restrictEq_setVar_right _ hlvp1₄ hvp1, State.restrictEq_setVar_left _ hly₃,
        State.restrictEq_setVar_left _ hlvb₃, State.restrictEq_setVar_left _ hlva₃,
        State.restrictEq_extend,
        State.restrictEq_setVar_right _ hlvk₃ hvk, State.restrictEq_setVar_left _ hly₂,
        State.restrictEq_setVar_left _ hly₂, State.restrictEq_setVar_left _ hlvb₂,
        State.restrictEq_setVar_left _ hlva₂, State.restrictEq_extend,
        State.restrictEq_setVar_left _ hly₁, State.restrictEq_setVar_left _ hly₁,
        State.restrictEq_setVar_right _ hlvb₂ hvb, State.restrictEq_setVar_left _ hlva₁,
        State.restrictEq_extend,
        State.restrictEq_setVar_left _ hy, State.restrictEq_setVar_left _ hy,
        State.restrictEq_setVar_right _ hlva₁ hva, State.restrictEq_extend,
        State.setVar_setVar_self]
    exact (evalCmd_scope_pure I (h := compilePartrecCode_wellFormed (.prec cf cg) hx hy) hin).trans
      (by rw [hrest])
  | rfind' cf ihf =>
    intro Γ x y hx hy σ n m hn hm
    set a := n.unpair.1
    set k0 := n.unpair.2
    rw [Nat.Partrec.Code.eval, Nat.unpaired, Part.mem_map_iff] at hm
    rcases hm with ⟨d, hd, hdm⟩
    let pred : ℕ →. Bool := fun j ↦ (fun r ↦ decide (r = 0)) <$> cf.eval (Nat.pair a (j + k0))
    have hd' : d ∈ Nat.rfind pred := hd
    rcases (Nat.mem_rfind (p := pred)).mp hd' with ⟨hd0, hprev⟩
    have hrf : ∀ j, j < d → ∃ r > 0, r ∈ cf.eval (Nat.pair a (k0 + j)) := by
      intro j hj
      have hp : false ∈ (fun r ↦ decide (r = 0)) <$> cf.eval (Nat.pair a (j + k0)) := hprev hj
      rw [Part.map_eq_map, Part.mem_map_iff] at hp
      obtain ⟨r, hr, hrb⟩ := hp
      have hr0 : 0 < r := by
        cases r with
        | zero => simp at hrb
        | succ _ => exact Nat.succ_pos _
      rw [Nat.add_comm] at hr
      exact ⟨r, hr0, hr⟩
    have hrf_zero : 0 ∈ cf.eval (Nat.pair a (k0 + d)) := by
      have hd0' : true ∈ (fun r ↦ decide (r = 0)) <$> cf.eval (Nat.pair a (d + k0)) := hd0
      rw [Part.map_eq_map, Part.mem_map_iff] at hd0'
      obtain ⟨r, hr, hrb⟩ := hd0'
      have hr0 : r = 0 := by simpa [decide_eq_true_eq] using hrb
      rw [Nat.add_comm, hr0] at hr
      exact hr
    let va := freshVar Γ 0; let vk := freshVar Γ 1
    let vp := freshVar Γ 2; let vres := freshVar Γ 3
    let Γ₁ := Γ ++ [(va, .int)]; let Γ₂ := Γ₁ ++ [(vk, .int)]
    let Γ₃ := Γ₂ ++ [(vp, .int)]; let Γ₄ := Γ₃ ++ [(vres, .int)]
    have hva : va ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hvk : vk ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hvp : vp ∉ Γ₂.dom :=
      notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
    have hvres : vres ∉ Γ₃.dom :=
      notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 3)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))
    have hlx : Γ₄.lookup x = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left hx)))
    have hly : Γ₄.lookup y = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_append_left hy)))
    have hlva : Γ₄.lookup va = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
        (Ctx.lookup_concat_self hva)))
    have hlvk : Γ₄.lookup vk = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvk))
    have hlvp : Γ₄.lookup vp = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvp)
    have hlvres : Γ₄.lookup vres = some .int := Ctx.lookup_concat_self hvres
    have hvak : va ≠ vk := freshVar_ne_of_ne Γ (by decide)
    have hvka : vk ≠ va := freshVar_ne_of_ne Γ (by decide)
    have hvpa : vp ≠ va := freshVar_ne_of_ne Γ (by decide)
    have hvpk : vp ≠ vk := freshVar_ne_of_ne Γ (by decide)
    have hvresa : vres ≠ va := freshVar_ne_of_ne Γ (by decide)
    have hvresk : vres ≠ vk := freshVar_ne_of_ne Γ (by decide)
    have hvresp : vres ≠ vp := freshVar_ne_of_ne Γ (by decide)
    let bLoop : Term sig := .binOp .intLe (.intLit 1) (.var vres)
    let sLoop : Cmd sig :=
      .seq (.assign vk (.binOp .add (.var vk) (.intLit 1))) <|
      .seq (natPairCmd Γ₄ va vk vp) <|
        compilePartrecCode Γ₄ vp vres cf
    have hbLoop : HasType Γ₄ bLoop .kleene := .binOp .intLe (.intLit 1) (.var hlvres)
    have hsLoop : CmdWellFormed Γ₄ sLoop Γ₄ :=
      .seq (.assign (.binOp .addInt (.var hlvk) (.intLit 1)) hlvk) <|
      .seq (natPairCmd_wellFormed hlva hlvk hlvp) <|
        compilePartrecCode_wellFormed cf hlvp hlvres
    have hloop : ∀ (remSteps j rval : ℕ) (δ : State Γ₄),
        j + remSteps = d →
        δ.getVar hlva = (a : ℤ) → δ.getVar hlvk = ((k0 + j : ℕ) : ℤ) →
        δ.getVar hlvres = (rval : ℤ) →
        (remSteps = 0 → rval = 0) → (0 < remSteps → 0 < rval) →
        ∃ (pf : ℤ),
          evalCmd I (.whileLoop bLoop sLoop) (.whileLoop hbLoop hsLoop) δ =
            PlotkinFlat.pure
              (((δ.setVar hlvk ((k0 + d : ℕ) : ℤ)).setVar hlvp pf).setVar hlvres 0) := by
      intro remSteps
      induction remSteps with
      | zero =>
        intro j rval δ hjd _ hdk hdres hr0 _
        have hjeq : j = d := by omega
        subst hjeq
        have hr : rval = 0 := hr0 rfl
        subst hr
        refine ⟨δ.getVar hlvp, ?_⟩
        have hbff : evalTerm I bLoop hbLoop δ = PlotkinFlat.pure .ff := by
          rw [evalTerm_intLe I (.intLit 1) (.var hlvres) (evalTerm_intLit I 1 δ)
            (evalTerm_var I hlvres δ)]
          simp only [intLeK_def, hdres, show ¬ (1 : ℤ) ≤ ((0 : ℕ) : ℤ) by omega, ↓reduceIte]
        rw [evalCmd_whileLoop_ff I hsLoop hbff]
        simp only [Nat.cast_zero] at hdres
        simp only [← hdk, ← hdres, State.setVar_eq_self]
      | succ r ih =>
        intro j rval δ hjd hda hdk hdres _ hrpos
        have hrp : 0 < rval := hrpos (Nat.succ_pos _)
        have hbtt : evalTerm I bLoop hbLoop δ = PlotkinFlat.pure .tt := by
          rw [evalTerm_intLe I (.intLit 1) (.var hlvres) (evalTerm_intLit I 1 δ)
            (evalTerm_var I hlvres δ)]
          have hle : (1 : ℤ) ≤ (rval : ℤ) := by omega
          simp only [intLeK_def, hdres, hle, ↓reduceIte]
        have hnext_val : ∃ rnext : ℕ, rnext ∈ cf.eval (Nat.pair a (k0 + (j + 1))) ∧
            (r = 0 → rnext = 0) ∧ (0 < r → 0 < rnext) := by
          cases r with
          | zero =>
            have hjeq : j + 1 = d := by omega
            exact ⟨0, hjeq ▸ hrf_zero, fun _ ↦ rfl, fun h ↦ by omega⟩
          | succ r' =>
            obtain ⟨rn, hrnp, hrnm⟩ := hrf (j + 1) (by omega)
            exact ⟨rn, hrnm, fun h ↦ by omega, fun _ ↦ hrnp⟩
        obtain ⟨rnext, hrnext_mem, hrn0, hrnpos⟩ := hnext_val
        let δ₁ := ((δ.setVar hlvk ((k0 + (j + 1) : ℕ) : ℤ)).setVar hlvp
          (Nat.pair a (k0 + (j + 1)) : ℤ)).setVar hlvres (rnext : ℤ)
        have hstep : evalCmd I sLoop hsLoop δ = PlotkinFlat.pure δ₁ := by
          have hkinc : evalTerm I (.binOp .add (.var vk) (.intLit 1))
              (.binOp .addInt (.var hlvk) (.intLit 1)) δ =
              PlotkinFlat.pure ((k0 + (j + 1) : ℕ) : ℤ) := by
            rw [evalTerm_add_int I (.var hlvk) (.intLit 1) (evalTerm_var I hlvk δ)
              (evalTerm_intLit I 1 δ), hdk]
            congr 1
          have hga1 : (δ.setVar hlvk ((k0 + (j + 1) : ℕ) : ℤ)).getVar hlva = (a : ℤ) := by
            rw [State.getVar_setVar_ne _ hlvk hlva hvka, hda]
          rw [evalCmd_seq_pure I (evalCmd_assign_pure I hlvk hkinc),
            evalCmd_seq_pure I
              (evalCmd_natPairCmd I hlva hlvk hlvp hga1 (State.getVar_setVar_self _ hlvk _)),
            ihf hlvp hlvres (State.getVar_setVar_self _ hlvp _) hrnext_mem]
        rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
        have hda1 : δ₁.getVar hlva = (a : ℤ) := by
          simp only [δ₁, State.getVar_setVar_ne _ hlvres hlva hvresa,
            State.getVar_setVar_ne _ hlvp hlva hvpa, State.getVar_setVar_ne _ hlvk hlva hvka, hda]
        have hdk1 : δ₁.getVar hlvk = ((k0 + (j + 1) : ℕ) : ℤ) := by
          simp only [δ₁, State.getVar_setVar_ne _ hlvres hlvk hvresk,
            State.getVar_setVar_ne _ hlvp hlvk hvpk, State.getVar_setVar_self]
        have hdres1 : δ₁.getVar hlvres = (rnext : ℤ) := State.getVar_setVar_self _ hlvres _
        obtain ⟨pf, hrec⟩ := ih (j + 1) rnext δ₁ (by omega) hda1 hdk1 hdres1 hrn0 hrnpos
        refine ⟨pf, ?_⟩
        rw [hrec]; congr 1; dsimp only [δ₁]
        rw [State.setVar_setVar_comm _ hlvres hlvk hvresk,
          State.setVar_setVar_comm _ hlvp hlvk hvpk, State.setVar_setVar_self,
          State.setVar_setVar_comm _ hlvres hlvp hvresp, State.setVar_setVar_self,
          State.setVar_setVar_self]
    have hinit_val : ∃ r0 : ℕ, r0 ∈ cf.eval (Nat.pair a k0) ∧
        (d = 0 → r0 = 0) ∧ (0 < d → 0 < r0) := by
      cases d with
      | zero => exact ⟨0, by simpa using hrf_zero, fun _ ↦ rfl, fun h ↦ by omega⟩
      | succ d' =>
        obtain ⟨r0, hr0p, hr0m⟩ := hrf 0 (Nat.succ_pos _)
        exact ⟨r0, by simpa using hr0m, fun h ↦ by omega, fun _ ↦ hr0p⟩
    obtain ⟨r0, hr0_mem, hr0z, hr0pos⟩ := hinit_val
    set δ0 : State Γ₄ :=
      (((σ.extend va (0 : ℤ)).extend vk (0 : ℤ)).extend vp (0 : ℤ)).extend vres (0 : ℤ)
    have hgetx0 : δ0.getVar hlx = (n : ℤ) := by
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_append_left
            (Ctx.lookup_append_left hx))),
        State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_append_left hx)),
        State.getVar_extend_left _ (Ctx.lookup_append_left hx), State.getVar_extend_left _ hx, hn]
    set δ1 : State Γ₄ := (δ0.setVar hlva (a : ℤ)).setVar hlvk (k0 : ℤ)
    have hda1 : δ1.getVar hlva = (a : ℤ) := by
      rw [State.getVar_setVar_ne _ hlvk hlva hvka, State.getVar_setVar_self]
    have hdk1 : δ1.getVar hlvk = (k0 : ℤ) := State.getVar_setVar_self _ hlvk _
    set δ2 : State Γ₄ := (δ1.setVar hlvp (Nat.pair a k0 : ℤ)).setVar hlvres (r0 : ℤ)
    have hda2 : δ2.getVar hlva = (a : ℤ) := by
      simp only [δ2, State.getVar_setVar_ne _ hlvres hlva hvresa,
        State.getVar_setVar_ne _ hlvp hlva hvpa, hda1]
    have hdk2 : δ2.getVar hlvk = ((k0 + 0 : ℕ) : ℤ) := by
      simp only [δ2, State.getVar_setVar_ne _ hlvres hlvk hvresk,
        State.getVar_setVar_ne _ hlvp hlvk hvpk, hdk1, add_zero]
    have hdres2 : δ2.getVar hlvres = (r0 : ℤ) := State.getVar_setVar_self _ hlvres _
    obtain ⟨pf, hfin⟩ := hloop d 0 r0 δ2 (zero_add d) hda2 hdk2 hdres2 hr0z hr0pos
    have hgetk_fin :
        (((δ2.setVar hlvk ((k0 + d : ℕ) : ℤ)).setVar hlvp pf).setVar hlvres 0).getVar hlvk =
        (m : ℤ) := by
      simp only [State.getVar_setVar_ne _ hlvres hlvk hvresk,
        State.getVar_setVar_ne _ hlvp hlvk hvpk, State.getVar_setVar_self]
      have : k0 + d = m := by omega
      rw [this]
    have hwf_in : CmdWellFormed (sig := sig) Γ (.seq (.letDecl va .int (.intLit 0)) <|
        .seq (.letDecl vk .int (.intLit 0)) <| .seq (.letDecl vp .int (.intLit 0)) <|
        .seq (.letDecl vres .int (.intLit 0)) <| .seq (natUnpairCmd Γ₄ x va vk) <|
        .seq (natPairCmd Γ₄ va vk vp) <| .seq (compilePartrecCode Γ₄ vp vres cf) <|
        .seq (.whileLoop bLoop sLoop) (.assign y (.var vk))) Γ₄ :=
      .seq (.letDecl hva (.intLit 0)) <| .seq (.letDecl hvk (.intLit 0)) <|
        .seq (.letDecl hvp (.intLit 0)) <| .seq (.letDecl hvres (.intLit 0)) <|
        .seq (natUnpairCmd_wellFormed hlx hlva hlvk) <|
        .seq (natPairCmd_wellFormed hlva hlvk hlvp) <|
        .seq (compilePartrecCode_wellFormed cf hlvp hlvres) <|
        .seq (.whileLoop hbLoop hsLoop) (.assign (.var hlvk) hly)
    have hin : evalCmd I _ hwf_in σ =
        PlotkinFlat.pure
          ((((δ2.setVar hlvk ((k0 + d : ℕ) : ℤ)).setVar hlvp pf).setVar hlvres 0).setVar hly
            (m : ℤ)) := by
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hva (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvk (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvp (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvres (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_natUnpairCmd I hlx hlva hlvk hvak hgetx0),
        evalCmd_seq_pure I (evalCmd_natPairCmd I hlva hlvk hlvp hda1 hdk1),
        evalCmd_seq_pure I (ihf hlvp hlvres (State.getVar_setVar_self _ hlvp _) hr0_mem),
        evalCmd_seq_pure I hfin, evalCmd_assign_pure I hly (evalTerm_var I hlvk _), hgetk_fin]
    have hrest : State.restrictEq hwf_in.exists_append
        ((((δ2.setVar hlvk ((k0 + d : ℕ) : ℤ)).setVar hlvp pf).setVar hlvres 0).setVar hly
          (m : ℤ)) = σ.setVar hy (m : ℤ) := by
      have hly₃ : Γ₃.lookup y = some .int :=
        Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hy))
      have hly₂ : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
      have hly₁ : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
      have hlvp₃ : Γ₃.lookup vp = some .int := Ctx.lookup_concat_self hvp
      have hlvk₃ : Γ₃.lookup vk = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvk)
      have hlvk₂ : Γ₂.lookup vk = some .int := Ctx.lookup_concat_self hvk
      have hlva₃ : Γ₃.lookup va = some .int :=
        Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hva))
      have hlva₂ : Γ₂.lookup va = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hva)
      have hlva₁ : Γ₁.lookup va = some .int := Ctx.lookup_concat_self hva
      dsimp only [δ2, δ1, δ0]
      rw [State.restrictEq_append_four, State.restrictEq_setVar_left _ hly₃,
        State.restrictEq_setVar_right _ hlvres hvres, State.restrictEq_setVar_left _ hlvp₃,
        State.restrictEq_setVar_left _ hlvk₃, State.restrictEq_setVar_right _ hlvres hvres,
        State.restrictEq_setVar_left _ hlvp₃, State.restrictEq_setVar_left _ hlvk₃,
        State.restrictEq_setVar_left _ hlva₃, State.restrictEq_extend,
        State.restrictEq_setVar_left _ hly₂, State.restrictEq_setVar_right _ hlvp₃ hvp,
        State.restrictEq_setVar_left _ hlvk₂, State.restrictEq_setVar_right _ hlvp₃ hvp,
        State.restrictEq_setVar_left _ hlvk₂, State.restrictEq_setVar_left _ hlva₂,
        State.restrictEq_extend,
        State.restrictEq_setVar_left _ hly₁, State.restrictEq_setVar_right _ hlvk₂ hvk,
        State.restrictEq_setVar_right _ hlvk₂ hvk, State.restrictEq_setVar_left _ hlva₁,
        State.restrictEq_extend,
        State.restrictEq_setVar_left _ hy, State.restrictEq_setVar_right _ hlva₁ hva,
        State.restrictEq_extend]
    exact (evalCmd_scope_pure I (h := compilePartrecCode_wellFormed (.rfind' cf) hx hy) hin).trans
      (by rw [hrest])

/-! ### 2. Proposition 5.1 (`p:ordinarycomplete`): Unary, Multivariate, Signed, and Sequences -/

/-- Unary **Proposition 5.1**: every partial recursive function `f : ℕ →. ℕ` is realized by a
well-formed `ERC(F, G)` command. -/
theorem exists_erc_cmd_of_partrec {sig : ExtSig} {f : ℕ →. ℕ} (hf : Nat.Partrec f)
    (Γ : Ctx) {x y : Var} (hx : Γ.lookup x = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (n m : ℕ),
        σ.getVar hx = (n : ℤ) → m ∈ f n →
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy (m : ℤ)) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨compilePartrecCode Γ x y c, compilePartrecCode_wellFormed c hx hy,
    fun I σ n m hn hm ↦ compilePartrecCode_correct I c hx hy hn (hc.symm ▸ hm)⟩

/-- Total unary corollary of **Proposition 5.1**. -/
theorem exists_erc_cmd_of_computable {sig : ExtSig} {f : ℕ → ℕ} (hf : Computable f)
    (Γ : Ctx) {x y : Var} (hx : Γ.lookup x = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (n : ℕ),
        σ.getVar hx = (n : ℤ) →
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy (f n : ℤ)) := by
  have hpr : Nat.Partrec (fun n ↦ Part.some (f n)) := Nat.Partrec.of_eq
    (Partrec.nat_iff.mp hf.partrec) (fun _ ↦ rfl)
  obtain ⟨S, hS, hspec⟩ := exists_erc_cmd_of_partrec (sig := sig) hpr Γ hx hy
  exact ⟨S, hS, fun I σ n hn ↦ hspec I σ n (f n) hn (Part.mem_some _)⟩

end Papers.arxiv_1608_05787
