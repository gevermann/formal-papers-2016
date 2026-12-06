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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scoped `Nat.pair` and `Nat.unpair` Commands in `ERC(F, G)`

Formalizes **Proposition 5.1** (`p:ordinarycomplete`) and the finite integer-sequence encoding
commands (`lmcs_final.tex` lines 2149–2196) directly inside typed `ERC(F, G)` using scoped
local variables (`Cmd.scope`, `Cmd.letDecl`) and the Section 5.1.4 multiplication abbreviation
`intMulCmd`:

- `natPairCmd` and `natUnpairCmd`: exact scoped `ERC` commands computing `Nat.pair` and
  `Nat.unpair`.
- `compilePartrecCode`, `compilePartrecCode_wellFormed`, `compilePartrecCode_correct`:
  structural compiler from `Nat.Partrec.Code` to well-formed `Cmd sig`.
- **Proposition 5.1**: `exists_erc_cmd_of_partrec`, `exists_erc_cmd_of_partrec_fin`,
  `exists_erc_cmd_of_computable`, `exists_erc_cmd_of_computable_fin`.
- Finite integer-sequence numbering (`encodeIntList`, `decodeIntList`) and `ERC` commands
  `emptySeqCmd`, `appendSeqCmd`, `tailSeqCmd`, `lengthSeqCmd`.

## Main declarations

- `Papers.arxiv_1608_05787.compilePartrecCode`, `compilePartrecCode_wellFormed`,
  `compilePartrecCode_correct`.
- `Papers.arxiv_1608_05787.exists_erc_cmd_of_partrec`,
  `exists_erc_cmd_of_partrec_fin` (**Proposition 5.1**),
  `exists_erc_cmd_of_computable`, `exists_erc_cmd_of_computable_fin`.
- `Papers.arxiv_1608_05787.encodeIntList`, `decodeIntList`,
  `exists_erc_cmd_emptySeq`, `exists_erc_cmd_appendSeq`,
  `exists_erc_cmd_tailSeq`, `exists_erc_cmd_lengthSeq`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Scoped `Nat.pair` and `Nat.unpair` Commands in `ERC(F, G)` -/

/-- Scoped `ERC` command computing `Nat.pair a b` into `out` without altering other variables. -/
def natPairCmd {sig : ExtSig} (Γ : Ctx) (a b out : Var) : Cmd sig :=
  let va := freshVar Γ 0
  let vb := freshVar Γ 1
  let sq := freshVar Γ 2
  let Γ₃ := Γ ++ [(va, .int)] ++ [(vb, .int)] ++ [(sq, .int)]
  Cmd.scope <|
    .seq (.letDecl va .int (.var a)) <|
    .seq (.letDecl vb .int (.var b)) <|
    .seq (.letDecl sq .int (.intLit 0)) <|
      .ite (.binOp .intLe (.binOp .add (.var va) (.intLit 1)) (.var vb))
        (.seq (intMulCmd Γ₃ sq (.var vb) (.var vb))
          (.assign out (.binOp .add (.var sq) (.var va))))
        (.seq (intMulCmd Γ₃ sq (.var va) (.var va))
          (.assign out (.binOp .add (.binOp .add (.var sq) (.var va)) (.var vb))))

theorem natPairCmd_wellFormed {sig : ExtSig} {Γ : Ctx} {a b out : Var}
    (ha : Γ.lookup a = some .int) (hb : Γ.lookup b = some .int)
    (hout : Γ.lookup out = some .int) :
    CmdWellFormed Γ (natPairCmd (sig := sig) Γ a b out) Γ := by
  let va := freshVar Γ 0
  let vb := freshVar Γ 1
  let sq := freshVar Γ 2
  let Γ₁ := Γ ++ [(va, .int)]
  let Γ₂ := Γ₁ ++ [(vb, .int)]
  let Γ₃ := Γ₂ ++ [(sq, .int)]
  have hva : va ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hvb : vb ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hsq : sq ∉ Γ₂.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
  have hlb₁ : Γ₁.lookup b = some .int := Ctx.lookup_append_left hb
  have hlva : Γ₃.lookup va = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hva))
  have hlvb : Γ₃.lookup vb = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvb)
  have hlsq : Γ₃.lookup sq = some .int := Ctx.lookup_concat_self hsq
  have hlout : Γ₃.lookup out = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hout))
  refine .ite (Γ₁ := Γ₃) (.kleeneLit .tt) ?_ (.skip Γ)
  refine .seq (.letDecl hva (.var ha)) <|
    .seq (.letDecl hvb (.var hlb₁)) <|
    .seq (.letDecl hsq (.intLit 0)) <|
    .ite (Γ₁ := Γ₃) (Γ₂ := Γ₃)
      (.binOp .intLe (.binOp .addInt (.var hlva) (.intLit 1)) (.var hlvb)) ?_ ?_
  · exact .seq (intMulCmd_wellFormed hlsq (.var hlvb) (.var hlvb))
      (.assign (.binOp .addInt (.var hlsq) (.var hlva)) hlout)
  · exact .seq (intMulCmd_wellFormed hlsq (.var hlva) (.var hlva))
      (.assign (.binOp .addInt (.binOp .addInt (.var hlsq) (.var hlva)) (.var hlvb)) hlout)

theorem evalCmd_natPairCmd {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {a b out : Var}
    (ha : Γ.lookup a = some .int) (hb : Γ.lookup b = some .int)
    (hout : Γ.lookup out = some .int) {σ : State Γ} {m n : ℕ}
    (hm : σ.getVar ha = (m : ℤ)) (hn : σ.getVar hb = (n : ℤ)) :
    evalCmd I (natPairCmd Γ a b out) (natPairCmd_wellFormed ha hb hout) σ =
      PlotkinFlat.pure (σ.setVar hout (Nat.pair m n : ℤ)) := by
  let va := freshVar Γ 0
  let vb := freshVar Γ 1
  let sq := freshVar Γ 2
  let Γ₁ := Γ ++ [(va, .int)]
  let Γ₂ := Γ₁ ++ [(vb, .int)]
  let Γ₃ := Γ₂ ++ [(sq, .int)]
  have hva : va ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hvb : vb ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hsq : sq ∉ Γ₂.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
  have hlb₁ : Γ₁.lookup b = some .int := Ctx.lookup_append_left hb
  have hlva : Γ₃.lookup va = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hva))
  have hlvb : Γ₃.lookup vb = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvb)
  have hlsq : Γ₃.lookup sq = some .int := Ctx.lookup_concat_self hsq
  have hlout : Γ₃.lookup out = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hout))
  have hsqva : sq ≠ va := freshVar_ne_of_ne Γ (by decide)
  have hsqvb : sq ≠ vb := freshVar_ne_of_ne Γ (by decide)
  set δ0 : State Γ₃ := ((σ.extend va (m : ℤ)).extend vb (n : ℤ)).extend sq (0 : ℤ)
  have hgeta : δ0.getVar hlva = (m : ℤ) := by
    dsimp only [δ0]
    rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_concat_self hva)),
      State.getVar_extend_left _ (Ctx.lookup_concat_self hva), State.getVar_extend_self _ hva]
  have hgetb : δ0.getVar hlvb = (n : ℤ) := by
    dsimp only [δ0]
    rw [State.getVar_extend_left _ (Ctx.lookup_concat_self hvb), State.getVar_extend_self _ hvb]
  have hrest_fin : ∀ (v s : ℤ),
      State.restrictEq ⟨[(va, .int), (vb, .int), (sq, .int)], by simp [Γ₃, Γ₂, Γ₁]⟩
        ((δ0.setVar hlsq s).setVar hlout v) = σ.setVar hout v := by
    intro v s
    have hrest_eq : ∀ (γ : State Γ₃),
        State.restrictEq ⟨[(va, .int), (vb, .int), (sq, .int)], by simp [Γ₃, Γ₂, Γ₁]⟩ γ =
          State.restrictEq ⟨[(va, .int)], rfl⟩
            (State.restrictEq ⟨[(vb, .int)], rfl⟩ (State.restrictEq ⟨[(sq, .int)], rfl⟩ γ)) :=
      fun γ ↦ State.restrictEq_append_three _ γ
    have hlout₂ : Γ₂.lookup out = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hlout₁ : Γ₁.lookup out = some .int := Ctx.lookup_append_left hout
    rw [hrest_eq, State.restrictEq_setVar_left _ hlout₂, State.restrictEq_setVar_left _ hlout₁,
      State.restrictEq_setVar_left _ hout, State.restrictEq_setVar_right δ0 hlsq hsq s,
      State.restrictEq_extend, State.restrictEq_extend, State.restrictEq_extend]
  have hwf_t : CmdWellFormed (sig := sig) Γ₃
      (.seq (intMulCmd Γ₃ sq (.var vb) (.var vb)) (.assign out (.binOp .add (.var sq) (.var va))))
      Γ₃ :=
    .seq (intMulCmd_wellFormed hlsq (.var hlvb) (.var hlvb))
      (.assign (.binOp .addInt (.var hlsq) (.var hlva)) hlout)
  have hwf_f : CmdWellFormed (sig := sig) Γ₃
      (.seq (intMulCmd Γ₃ sq (.var va) (.var va))
        (.assign out (.binOp .add (.binOp .add (.var sq) (.var va)) (.var vb)))) Γ₃ :=
    .seq (intMulCmd_wellFormed hlsq (.var hlva) (.var hlva))
      (.assign (.binOp .addInt (.binOp .addInt (.var hlsq) (.var hlva)) (.var hlvb)) hlout)
  have hwf_inner : CmdWellFormed (sig := sig) Γ (.seq (.letDecl va .int (.var a))
      (.seq (.letDecl vb .int (.var b)) (.seq (.letDecl sq .int (.intLit 0))
        (.ite (.binOp .intLe (.binOp .add (.var va) (.intLit 1)) (.var vb))
          (.seq (intMulCmd Γ₃ sq (.var vb) (.var vb))
            (.assign out (.binOp .add (.var sq) (.var va))))
          (.seq (intMulCmd Γ₃ sq (.var va) (.var va))
            (.assign out (.binOp .add (.binOp .add (.var sq) (.var va)) (.var vb)))))))) Γ₃ :=
    .seq (.letDecl hva (.var ha)) <| .seq (.letDecl hvb (.var hlb₁)) <|
      .seq (.letDecl hsq (.intLit 0)) <|
        .ite (.binOp .intLe (.binOp .addInt (.var hlva) (.intLit 1)) (.var hlvb)) hwf_t hwf_f
  have hinner_eval : ∃ s : ℤ, evalCmd I _ hwf_inner σ =
      PlotkinFlat.pure ((δ0.setVar hlsq s).setVar hlout (Nat.pair m n : ℤ)) := by
    have hgb1 : evalTerm I (.var b) (.var hlb₁) (σ.extend va (m : ℤ)) =
        PlotkinFlat.pure (n : ℤ) := by
      rw [evalTerm_var I hlb₁, State.getVar_extend_left σ hb, hn]
    have hga0 : evalTerm I (.var a) (.var ha) σ = PlotkinFlat.pure (m : ℤ) := by
      rw [evalTerm_var I ha, hm]
    have hb_ev : evalTerm I (.binOp .intLe (.binOp .add (.var va) (.intLit 1)) (.var vb))
        (.binOp .intLe (.binOp .addInt (.var hlva) (.intLit 1)) (.var hlvb)) δ0 =
        PlotkinFlat.pure (intLeK ((m : ℤ) + 1) (n : ℤ)) := by
      rw [evalTerm_intLe I (.binOp .addInt (.var hlva) (.intLit 1)) (.var hlvb)
        (evalTerm_add_int I (.var hlva) (.intLit 1) (evalTerm_var I hlva δ0)
          (evalTerm_intLit I 1 δ0))
        (evalTerm_var I hlvb δ0), hgeta, hgetb]
    by_cases hlt : m < n
    · refine ⟨(n : ℤ) * (n : ℤ), ?_⟩
      have hb_tt : evalTerm I (.binOp .intLe (.binOp .add (.var va) (.intLit 1)) (.var vb))
          (.binOp .intLe (.binOp .addInt (.var hlva) (.intLit 1)) (.var hlvb)) δ0 =
          PlotkinFlat.pure .tt := by
        have hle : (m : ℤ) + 1 ≤ (n : ℤ) := by omega
        simpa [intLeK_def, hle] using hb_ev
      have hmul : evalCmd I (intMulCmd Γ₃ sq (.var vb) (.var vb))
          (intMulCmd_wellFormed hlsq (.var hlvb) (.var hlvb)) δ0 =
          PlotkinFlat.pure (δ0.setVar hlsq ((n : ℤ) * (n : ℤ))) := by
        rw [evalCmd_intMulCmd I hlsq (.var hlvb) (.var hlvb) δ0, evalTerm_var I hlvb,
          PlotkinFlat.extPair_pure, hgetb]
      have hbr : evalCmd I _ hwf_t δ0 =
          PlotkinFlat.pure
            ((δ0.setVar hlsq ((n : ℤ) * (n : ℤ))).setVar hlout (Nat.pair m n : ℤ)) := by
        rw [evalCmd_seq_pure I hmul,
          evalCmd_assign_pure I hlout
            (evalTerm_add_int I (.var hlsq) (.var hlva) (evalTerm_var I hlsq _)
              (evalTerm_var I hlva _))]
        simp only [State.getVar_setVar_self, State.getVar_setVar_ne _ hlsq hlva hsqva, hgeta,
          Nat.pair, hlt, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hva hga0),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvb hgb1),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hsq (evalTerm_intLit I 0 _)),
        evalCmd_ite_tt_pure I hwf_f hb_tt hbr, State.restrictEq_refl]
    · refine ⟨(m : ℤ) * (m : ℤ), ?_⟩
      have hb_ff : evalTerm I (.binOp .intLe (.binOp .add (.var va) (.intLit 1)) (.var vb))
          (.binOp .intLe (.binOp .addInt (.var hlva) (.intLit 1)) (.var hlvb)) δ0 =
          PlotkinFlat.pure .ff := by
        have hnle : ¬ (m : ℤ) + 1 ≤ (n : ℤ) := by omega
        simpa [intLeK_def, hnle] using hb_ev
      have hmul : evalCmd I (intMulCmd Γ₃ sq (.var va) (.var va))
          (intMulCmd_wellFormed hlsq (.var hlva) (.var hlva)) δ0 =
          PlotkinFlat.pure (δ0.setVar hlsq ((m : ℤ) * (m : ℤ))) := by
        rw [evalCmd_intMulCmd I hlsq (.var hlva) (.var hlva) δ0, evalTerm_var I hlva,
          PlotkinFlat.extPair_pure, hgeta]
      have hbr : evalCmd I _ hwf_f δ0 =
          PlotkinFlat.pure
            ((δ0.setVar hlsq ((m : ℤ) * (m : ℤ))).setVar hlout (Nat.pair m n : ℤ)) := by
        rw [evalCmd_seq_pure I hmul,
          evalCmd_assign_pure I hlout
            (evalTerm_add_int I (.binOp .addInt (.var hlsq) (.var hlva)) (.var hlvb)
              (evalTerm_add_int I (.var hlsq) (.var hlva) (evalTerm_var I hlsq _)
                (evalTerm_var I hlva _))
              (evalTerm_var I hlvb _))]
        simp only [State.getVar_setVar_self, State.getVar_setVar_ne _ hlsq hlva hsqva,
          State.getVar_setVar_ne _ hlsq hlvb hsqvb, hgeta, hgetb, Nat.pair, hlt, ↓reduceIte,
          Nat.cast_add, Nat.cast_mul]
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hva hga0),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hvb hgb1),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I hsq (evalTerm_intLit I 0 _)),
        evalCmd_ite_ff_pure I hwf_t hb_ff hbr, State.restrictEq_refl]
  obtain ⟨s, hs⟩ := hinner_eval
  exact (evalCmd_scope_pure I (h := natPairCmd_wellFormed ha hb hout) hs).trans
    (by rw [hrest_fin])

/-- Scoped `ERC` command computing `Nat.unpair inp` into `(outL, outR)` (`outL ≠ outR`) via
incremental integer square root (`(s + 1)^2 = s^2 + 2s + 1`). -/
def natUnpairCmd {sig : ExtSig} (Γ : Ctx) (inp outL outR : Var) : Cmd sig :=
  let vn := freshVar Γ 0
  let s := freshVar Γ 1
  let sq := freshVar Γ 2
  let rem := freshVar Γ 3
  Cmd.scope <|
    .seq (.letDecl vn .int (.var inp)) <|
    .seq (.letDecl s .int (.intLit 0)) <|
    .seq (.letDecl sq .int (.intLit 0)) <|
    .seq
      (.whileLoop
        (.binOp .intLe
          (.binOp .add (.binOp .add (.var sq) (.binOp .add (.var s) (.var s))) (.intLit 1))
          (.var vn))
        (.seq
          (.assign sq
            (.binOp .add (.binOp .add (.var sq) (.binOp .add (.var s) (.var s))) (.intLit 1)))
          (.assign s (.binOp .add (.var s) (.intLit 1))))) <|
    .seq (.letDecl rem .int ((Term.var vn).sub (.var sq))) <|
      .ite (.binOp .intLe (.binOp .add (.var rem) (.intLit 1)) (.var s))
        (.seq (.assign outL (.var rem)) (.assign outR (.var s)))
        (.seq (.assign outL (.var s)) (.assign outR ((Term.var rem).sub (.var s))))

theorem natUnpairCmd_wellFormed {sig : ExtSig} {Γ : Ctx} {inp outL outR : Var}
    (hinp : Γ.lookup inp = some .int) (hL : Γ.lookup outL = some .int)
    (hR : Γ.lookup outR = some .int) :
    CmdWellFormed Γ (natUnpairCmd (sig := sig) Γ inp outL outR) Γ := by
  let vn := freshVar Γ 0
  let s := freshVar Γ 1
  let sq := freshVar Γ 2
  let rem := freshVar Γ 3
  let Γ₁ := Γ ++ [(vn, .int)]
  let Γ₂ := Γ₁ ++ [(s, .int)]
  let Γ₃ := Γ₂ ++ [(sq, .int)]
  let Γ₄ := Γ₃ ++ [(rem, .int)]
  have hvn : vn ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hs : s ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hsq : sq ∉ Γ₂.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
  have hrem : rem ∉ Γ₃.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 3)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
      (freshVar_ne_of_ne Γ (by decide))
  have hlvn3 : Γ₃.lookup vn = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvn))
  have hls3 : Γ₃.lookup s = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hs)
  have hlsq3 : Γ₃.lookup sq = some .int := Ctx.lookup_concat_self hsq
  have hls4 : Γ₄.lookup s = some .int := Ctx.lookup_append_left hls3
  have hlrem4 : Γ₄.lookup rem = some .int := Ctx.lookup_concat_self hrem
  have hlL4 : Γ₄.lookup outL = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
      (Ctx.lookup_append_left hL)))
  have hlR4 : Γ₄.lookup outR = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
      (Ctx.lookup_append_left hR)))
  refine .ite (Γ₁ := Γ₄) (.kleeneLit .tt) ?_ (.skip Γ)
  refine .seq (.letDecl hvn (.var hinp)) <|
    .seq (.letDecl hs (.intLit 0)) <|
    .seq (.letDecl hsq (.intLit 0)) <|
    .seq (.whileLoop
      (.binOp .intLe
        (.binOp .addInt (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3)))
          (.intLit 1))
        (.var hlvn3))
      (.seq
        (.assign
          (.binOp .addInt (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3)))
            (.intLit 1)) hlsq3)
        (.assign (.binOp .addInt (.var hls3) (.intLit 1)) hls3))) <|
    .seq (.letDecl hrem (HasType.sub_int (.var hlvn3) (.var hlsq3))) <|
    .ite (.binOp .intLe (.binOp .addInt (.var hlrem4) (.intLit 1)) (.var hls4))
      (.seq (.assign (.var hlrem4) hlL4) (.assign (.var hls4) hlR4))
      (.seq (.assign (.var hls4) hlL4) (.assign (HasType.sub_int (.var hlrem4) (.var hls4)) hlR4))

theorem evalCmd_natUnpairCmd {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {inp outL outR : Var}
    (hinp : Γ.lookup inp = some .int) (hL : Γ.lookup outL = some .int)
    (hR : Γ.lookup outR = some .int) (_hLR : outL ≠ outR) {σ : State Γ} {n : ℕ}
    (hn : σ.getVar hinp = (n : ℤ)) :
    evalCmd I (natUnpairCmd Γ inp outL outR) (natUnpairCmd_wellFormed hinp hL hR) σ =
      PlotkinFlat.pure ((σ.setVar hL (n.unpair.1 : ℤ)).setVar hR (n.unpair.2 : ℤ)) := by
  let vn := freshVar Γ 0
  let s := freshVar Γ 1
  let sq := freshVar Γ 2
  let rem := freshVar Γ 3
  let Γ₁ := Γ ++ [(vn, .int)]
  let Γ₂ := Γ₁ ++ [(s, .int)]
  let Γ₃ := Γ₂ ++ [(sq, .int)]
  let Γ₄ := Γ₃ ++ [(rem, .int)]
  have hvn : vn ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hs : s ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hsq : sq ∉ Γ₂.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
  have hrem : rem ∉ Γ₃.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 3)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
      (freshVar_ne_of_ne Γ (by decide))
  have hlvn3 : Γ₃.lookup vn = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hvn))
  have hls3 : Γ₃.lookup s = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hs)
  have hlsq3 : Γ₃.lookup sq = some .int := Ctx.lookup_concat_self hsq
  have hls4 : Γ₄.lookup s = some .int := Ctx.lookup_append_left hls3
  have hlrem4 : Γ₄.lookup rem = some .int := Ctx.lookup_concat_self hrem
  have hlL4 : Γ₄.lookup outL = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
      (Ctx.lookup_append_left hL)))
  have hlR4 : Γ₄.lookup outR = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left
      (Ctx.lookup_append_left hR)))
  have hsqs : sq ≠ s := freshVar_ne_of_ne Γ (by decide)
  have hsqvn : sq ≠ vn := freshVar_ne_of_ne Γ (by decide)
  have hsvn : s ≠ vn := freshVar_ne_of_ne Γ (by decide)
  have hLs : outL ≠ s := (freshVar_ne_of_lookup hL 1).symm
  have hLrem : outL ≠ rem := (freshVar_ne_of_lookup hL 3).symm
  -- Square-root loop
  let bSqrt : Term sig :=
    .binOp .intLe
      (.binOp .add (.binOp .add (.var sq) (.binOp .add (.var s) (.var s))) (.intLit 1))
      (.var vn)
  let sSqrt : Cmd sig :=
    .seq
      (.assign sq
        (.binOp .add (.binOp .add (.var sq) (.binOp .add (.var s) (.var s))) (.intLit 1)))
      (.assign s (.binOp .add (.var s) (.intLit 1)))
  have hbSqrt : HasType Γ₃ bSqrt .kleene :=
    .binOp .intLe
      (.binOp .addInt (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3)))
        (.intLit 1))
      (.var hlvn3)
  have hsSqrt : CmdWellFormed Γ₃ sSqrt Γ₃ :=
    .seq
      (.assign
        (.binOp .addInt (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3)))
          (.intLit 1)) hlsq3)
      (.assign (.binOp .addInt (.var hls3) (.intLit 1)) hls3)
  have hsqrt_loop : ∀ (remSteps k : ℕ) (δ : State Γ₃),
      δ.getVar hlvn3 = (n : ℤ) →
      δ.getVar hls3 = (k : ℤ) →
      δ.getVar hlsq3 = ((k * k : ℕ) : ℤ) →
      k + remSteps = Nat.sqrt n →
      evalCmd I (.whileLoop bSqrt sSqrt) (.whileLoop hbSqrt hsSqrt) δ =
        PlotkinFlat.pure
          ((δ.setVar hlsq3 (((Nat.sqrt n * Nat.sqrt n : ℕ) : ℤ))).setVar hls3
            (Nat.sqrt n : ℤ)) := by
    intro remSteps
    induction remSteps with
    | zero =>
      intro k δ hdn hdk hdsq hk_eq
      have hk : k = Nat.sqrt n := by omega
      subst hk
      have hbff : evalTerm I bSqrt hbSqrt δ = PlotkinFlat.pure .ff := by
        rw [evalTerm_intLe I
          (.binOp .addInt (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3)))
            (.intLit 1)) (.var hlvn3)
          (evalTerm_add_int I
            (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3))) (.intLit 1)
            (evalTerm_add_int I (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3))
              (evalTerm_var I hlsq3 δ)
              (evalTerm_add_int I (.var hls3) (.var hls3) (evalTerm_var I hls3 δ)
                (evalTerm_var I hls3 δ)))
            (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlvn3 δ)]
        have hgt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
        have hnot : ¬ (((Nat.sqrt n * Nat.sqrt n : ℕ) : ℤ) +
            ((Nat.sqrt n : ℤ) + (Nat.sqrt n : ℤ)) + 1 ≤ (n : ℤ)) := by
          have : ((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : ℕ) =
              Nat.sqrt n * Nat.sqrt n + Nat.sqrt n + Nat.sqrt n + 1 := by ring
          omega
        simp only [intLeK_def, hdn, hdk, hdsq, hnot, ↓reduceIte]
      rw [evalCmd_whileLoop_ff I hsSqrt hbff]
      simp only [← hdsq, ← hdk, State.setVar_eq_self]
    | succ r ih =>
      intro k δ hdn hdk hdsq hk_eq
      have hsq_le : (k + 1) * (k + 1) ≤ n := by
        have h1 : k + 1 ≤ Nat.sqrt n := by omega
        exact le_trans (Nat.mul_le_mul h1 h1) (Nat.sqrt_le n)
      have hstep_le : ((k * k : ℕ) : ℤ) + ((k : ℤ) + (k : ℤ)) + 1 ≤ (n : ℤ) := by
        have : ((k + 1) * (k + 1) : ℕ) = k * k + k + k + 1 := by ring
        omega
      have hbtt : evalTerm I bSqrt hbSqrt δ = PlotkinFlat.pure .tt := by
        rw [evalTerm_intLe I
          (.binOp .addInt (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3)))
            (.intLit 1)) (.var hlvn3)
          (evalTerm_add_int I
            (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3))) (.intLit 1)
            (evalTerm_add_int I (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3))
              (evalTerm_var I hlsq3 δ)
              (evalTerm_add_int I (.var hls3) (.var hls3) (evalTerm_var I hls3 δ)
                (evalTerm_var I hls3 δ)))
            (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlvn3 δ)]
        simp only [intLeK_def, hdn, hdk, hdsq, hstep_le, ↓reduceIte]
      let δ₁ := (δ.setVar hlsq3 (((k + 1) * (k + 1) : ℕ) : ℤ)).setVar hls3 ((k + 1 : ℕ) : ℤ)
      have hsq_eq : ((k * k : ℕ) : ℤ) + ((k : ℤ) + (k : ℤ)) + 1 =
          (((k + 1) * (k + 1) : ℕ) : ℤ) := by push_cast; ring
      have hstep : evalCmd I sSqrt hsSqrt δ = PlotkinFlat.pure δ₁ := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hlsq3
              (evalTerm_add_int I
                (.binOp .addInt (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3))) (.intLit 1)
                (evalTerm_add_int I (.var hlsq3) (.binOp .addInt (.var hls3) (.var hls3))
                  (evalTerm_var I hlsq3 δ)
                  (evalTerm_add_int I (.var hls3) (.var hls3) (evalTerm_var I hls3 δ)
                    (evalTerm_var I hls3 δ)))
                (evalTerm_intLit I 1 δ))),
          evalCmd_assign_pure I hls3
            (evalTerm_add_int I (.var hls3) (.intLit 1) (evalTerm_var I hls3 _)
              (evalTerm_intLit I 1 _))]
        simp only [hdsq, hdk, hsq_eq, State.getVar_setVar_ne _ hlsq3 hls3 hsqs,
          Nat.cast_add, Nat.cast_one, δ₁]
      rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
      have hdn1 : δ₁.getVar hlvn3 = (n : ℤ) := by
        simp only [δ₁, State.getVar_setVar_ne _ hls3 hlvn3 hsvn,
          State.getVar_setVar_ne _ hlsq3 hlvn3 hsqvn, hdn]
      have hdk1 : δ₁.getVar hls3 = ((k + 1 : ℕ) : ℤ) := State.getVar_setVar_self _ hls3 _
      have hdsq1 : δ₁.getVar hlsq3 = (((k + 1) * (k + 1) : ℕ) : ℤ) := by
        rw [State.getVar_setVar_ne _ hls3 hlsq3 hsqs.symm, State.getVar_setVar_self]
      rw [ih (k + 1) δ₁ hdn1 hdk1 hdsq1 (by omega)]
      congr 1
      rw [State.setVar_setVar_comm _ hls3 hlsq3 hsqs.symm, State.setVar_setVar_self,
        State.setVar_setVar_self]
  set δ0 : State Γ₃ := ((σ.extend vn (n : ℤ)).extend s (0 : ℤ)).extend sq (0 : ℤ)
  have hdn0 : δ0.getVar hlvn3 = (n : ℤ) := by
    dsimp only [δ0]
    rw [State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_concat_self hvn)),
      State.getVar_extend_left _ (Ctx.lookup_concat_self hvn), State.getVar_extend_self _ hvn]
  have hds0 : δ0.getVar hls3 = (0 : ℕ) := by
    dsimp only [δ0]
    rw [State.getVar_extend_left _ (Ctx.lookup_concat_self hs), State.getVar_extend_self _ hs]
    rfl
  have hdsq0 : δ0.getVar hlsq3 = ((0 * 0 : ℕ) : ℤ) := by
    dsimp only [δ0]
    rw [State.getVar_extend_self _ hsq]; simp
  set δ1 : State Γ₃ :=
    (δ0.setVar hlsq3 (((Nat.sqrt n * Nat.sqrt n : ℕ) : ℤ))).setVar hls3 (Nat.sqrt n : ℤ)
  have hdn1 : δ1.getVar hlvn3 = (n : ℤ) := by
    simp only [δ1, State.getVar_setVar_ne _ hls3 hlvn3 hsvn,
      State.getVar_setVar_ne _ hlsq3 hlvn3 hsqvn, hdn0]
  have hds1 : δ1.getVar hls3 = (Nat.sqrt n : ℤ) := State.getVar_setVar_self _ hls3 _
  have hdsq1 : δ1.getVar hlsq3 = ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℤ) := by
    rw [State.getVar_setVar_ne _ hls3 hlsq3 hsqs.symm, State.getVar_setVar_self]
  set remVal : ℤ := (n : ℤ) - ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℤ)
  set δ2 : State Γ₄ := δ1.extend rem remVal
  have hgetrem : δ2.getVar hlrem4 = remVal := State.getVar_extend_self _ hrem _
  have hgets2 : δ2.getVar hls4 = (Nat.sqrt n : ℤ) := by
    rw [State.getVar_extend_left δ1 hls3, hds1]
  have hrest_fin : ∀ (vL vR : ℤ),
      State.restrictEq ⟨[(vn, .int), (s, .int), (sq, .int), (rem, .int)], by
        simp [Γ₄, Γ₃, Γ₂, Γ₁]⟩
        ((δ2.setVar hlL4 vL).setVar hlR4 vR) =
        (σ.setVar hL vL).setVar hR vR := by
    intro vL vR
    have hrest_eq : ∀ (γ : State Γ₄),
        State.restrictEq ⟨[(vn, .int), (s, .int), (sq, .int), (rem, .int)], by
          simp [Γ₄, Γ₃, Γ₂, Γ₁]⟩ γ =
          State.restrictEq ⟨[(vn, .int)], rfl⟩
            (State.restrictEq ⟨[(s, .int)], rfl⟩
              (State.restrictEq ⟨[(sq, .int)], rfl⟩
                (State.restrictEq ⟨[(rem, .int)], rfl⟩ γ))) :=
      fun γ ↦ State.restrictEq_append_four _ γ
    have hlL3 : Γ₃.lookup outL = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hL))
    have hlL2 : Γ₂.lookup outL = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hL)
    have hlL1 : Γ₁.lookup outL = some .int := Ctx.lookup_append_left hL
    have hlR3 : Γ₃.lookup outR = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hR))
    have hlR2 : Γ₂.lookup outR = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hR)
    have hlR1 : Γ₁.lookup outR = some .int := Ctx.lookup_append_left hR
    rw [hrest_eq, State.restrictEq_setVar_left _ hlR3, State.restrictEq_setVar_left _ hlR2,
      State.restrictEq_setVar_left _ hlR1, State.restrictEq_setVar_left _ hR,
      State.restrictEq_setVar_left _ hlL3, State.restrictEq_setVar_left _ hlL2,
      State.restrictEq_setVar_left _ hlL1, State.restrictEq_setVar_left _ hL]
    have hls2 : Γ₂.lookup s = some .int := Ctx.lookup_concat_self hs
    have hδ1 : State.restrictEq ⟨[(vn, .int)], rfl⟩
        (State.restrictEq ⟨[(s, .int)], rfl⟩ (State.restrictEq ⟨[(sq, .int)], rfl⟩ δ1)) = σ := by
      dsimp only [δ1, δ0]
      rw [State.restrictEq_setVar_left _ hls2, State.restrictEq_setVar_right _ hlsq3 hsq,
        State.restrictEq_extend, State.restrictEq_setVar_right _ hls2 hs,
        State.restrictEq_extend, State.restrictEq_extend]
    rw [State.restrictEq_extend, hδ1]
  have hwf_t : CmdWellFormed (sig := sig) Γ₄
      (.seq (.assign outL (.var rem)) (.assign outR (.var s))) Γ₄ :=
    .seq (.assign (.var hlrem4) hlL4) (.assign (.var hls4) hlR4)
  have hwf_f : CmdWellFormed (sig := sig) Γ₄
      (.seq (.assign outL (.var s)) (.assign outR ((Term.var rem).sub (.var s)))) Γ₄ :=
    .seq (.assign (.var hls4) hlL4) (.assign (HasType.sub_int (.var hlrem4) (.var hls4)) hlR4)
  have hwf_inner : CmdWellFormed (sig := sig) Γ
      (.seq (.letDecl vn .int (.var inp)) <| .seq (.letDecl s .int (.intLit 0)) <|
       .seq (.letDecl sq .int (.intLit 0)) <| .seq (.whileLoop bSqrt sSqrt) <|
       .seq (.letDecl rem .int ((Term.var vn).sub (.var sq))) <|
         .ite (.binOp .intLe (.binOp .add (.var rem) (.intLit 1)) (.var s))
           (.seq (.assign outL (.var rem)) (.assign outR (.var s)))
           (.seq (.assign outL (.var s)) (.assign outR ((Term.var rem).sub (.var s))))) Γ₄ :=
    .seq (.letDecl hvn (.var hinp)) <| .seq (.letDecl hs (.intLit 0)) <|
      .seq (.letDecl hsq (.intLit 0)) <| .seq (.whileLoop hbSqrt hsSqrt) <|
      .seq (.letDecl hrem (HasType.sub_int (.var hlvn3) (.var hlsq3))) <|
        .ite (.binOp .intLe (.binOp .addInt (.var hlrem4) (.intLit 1)) (.var hls4)) hwf_t hwf_f
  have hinner_eval : evalCmd I _ hwf_inner σ =
      PlotkinFlat.pure ((δ2.setVar hlL4 (n.unpair.1 : ℤ)).setVar hlR4 (n.unpair.2 : ℤ)) := by
    have hginp : evalTerm I (.var inp) (.var hinp) σ = PlotkinFlat.pure (n : ℤ) := by
      rw [evalTerm_var I hinp, hn]
    have hrem_ev : evalTerm I ((Term.var vn).sub (.var sq))
        (HasType.sub_int (.var hlvn3) (.var hlsq3)) δ1 = PlotkinFlat.pure remVal := by
      rw [evalTerm_sub_int I (.var hlvn3) (.var hlsq3) (evalTerm_var I hlvn3 δ1)
        (evalTerm_var I hlsq3 δ1), hdn1, hdsq1]
    rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hvn hginp),
      evalCmd_seq_pure I (evalCmd_letDecl_pure I hs (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (evalCmd_letDecl_pure I hsq (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (hsqrt_loop (Nat.sqrt n) 0 δ0 hdn0 hds0 hdsq0 (zero_add _)),
      evalCmd_seq_pure I (evalCmd_letDecl_pure I hrem hrem_ev)]
    have hb_ev : evalTerm I (.binOp .intLe (.binOp .add (.var rem) (.intLit 1)) (.var s))
        (.binOp .intLe (.binOp .addInt (.var hlrem4) (.intLit 1)) (.var hls4)) δ2 =
        PlotkinFlat.pure (intLeK (remVal + 1) (Nat.sqrt n : ℤ)) := by
      rw [evalTerm_intLe I (.binOp .addInt (.var hlrem4) (.intLit 1)) (.var hls4)
        (evalTerm_add_int I (.var hlrem4) (.intLit 1) (evalTerm_var I hlrem4 δ2)
          (evalTerm_intLit I 1 δ2))
        (evalTerm_var I hls4 δ2), hgetrem, hgets2]
    have hsq_le_n : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    by_cases hlt : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n
    · have hb_tt : evalTerm I (.binOp .intLe (.binOp .add (.var rem) (.intLit 1)) (.var s))
          (.binOp .intLe (.binOp .addInt (.var hlrem4) (.intLit 1)) (.var hls4)) δ2 =
          PlotkinFlat.pure .tt := by
        have hle : remVal + 1 ≤ (Nat.sqrt n : ℤ) := by omega
        simpa [intLeK_def, hle] using hb_ev
      have hbr : evalCmd I _ hwf_t δ2 =
          PlotkinFlat.pure ((δ2.setVar hlL4 (n.unpair.1 : ℤ)).setVar hlR4 (n.unpair.2 : ℤ)) := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hlL4 (evalTerm_var I hlrem4 δ2)),
          evalCmd_assign_pure I hlR4 (evalTerm_var I hls4 _), hgetrem,
          State.getVar_setVar_ne _ hlL4 hls4 hLs, hgets2]
        have hrem_nat : remVal = ((n - Nat.sqrt n * Nat.sqrt n : ℕ) : ℤ) := by omega
        simp only [Nat.unpair, hlt, ↓reduceIte, hrem_nat]
      rw [evalCmd_ite_tt_pure I hwf_f hb_tt hbr, State.restrictEq_refl]
    · have hb_ff : evalTerm I (.binOp .intLe (.binOp .add (.var rem) (.intLit 1)) (.var s))
          (.binOp .intLe (.binOp .addInt (.var hlrem4) (.intLit 1)) (.var hls4)) δ2 =
          PlotkinFlat.pure .ff := by
        have hnle : ¬ remVal + 1 ≤ (Nat.sqrt n : ℤ) := by omega
        simpa [intLeK_def, hnle] using hb_ev
      have hbr : evalCmd I _ hwf_f δ2 =
          PlotkinFlat.pure ((δ2.setVar hlL4 (n.unpair.1 : ℤ)).setVar hlR4 (n.unpair.2 : ℤ)) := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hlL4 (evalTerm_var I hls4 δ2)),
          evalCmd_assign_pure I hlR4
            (evalTerm_sub_int I (.var hlrem4) (.var hls4) (evalTerm_var I hlrem4 _)
              (evalTerm_var I hls4 _)),
          hgets2, State.getVar_setVar_ne _ hlL4 hlrem4 hLrem,
          State.getVar_setVar_ne _ hlL4 hls4 hLs, hgetrem, hgets2]
        have hrem_sub : remVal - (Nat.sqrt n : ℤ) =
            ((n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n : ℕ) : ℤ) := by omega
        simp only [Nat.unpair, hlt, ↓reduceIte, hrem_sub]
      rw [evalCmd_ite_ff_pure I hwf_t hb_ff hbr, State.restrictEq_refl]
  exact (evalCmd_scope_pure I (h := natUnpairCmd_wellFormed hinp hL hR) hinner_eval).trans
    (by rw [hrest_fin])


end Papers.arxiv_1608_05787
