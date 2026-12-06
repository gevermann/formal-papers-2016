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

public import Papers.arxiv_1608_05787.PartrecCompiler

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate Proposition 5.1, Signed Integer Compiler, and Sequence Commands

Extends `PartrecCompiler` to multivariate `ℕ`/`ℤ` partial recursive and computable functions
(**Proposition 5.1**, `p:ordinarycomplete`) and the finite integer-sequence commands from Section
5.3 of `arXiv:1608.05787v10` (`lmcs_final.tex` lines 2149–2196).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-- Canonical right-nested pairing of `d` natural numbers. -/
def encodeFinNat : ∀ {d : ℕ}, (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (v 0) (encodeFinNat (fun i ↦ v i.succ))

/-- Inverse of `encodeFinNat`. -/
def decodeFinNat : ∀ (d : ℕ), ℕ → (Fin d → ℕ)
  | 0, _ => Fin.elim0
  | d + 1, n => Fin.cons n.unpair.1 (decodeFinNat d n.unpair.2)

theorem decodeFinNat_encodeFinNat : ∀ {d : ℕ} (v : Fin d → ℕ),
    decodeFinNat d (encodeFinNat v) = v
  | 0, v => funext fun i ↦ Fin.elim0 i
  | d + 1, v => by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [decodeFinNat, encodeFinNat]
    · intro j
      have ih := congrFun (decodeFinNat_encodeFinNat (fun k : Fin d ↦ v k.succ)) j
      simpa [decodeFinNat, encodeFinNat] using ih

theorem computable_decodeFinNat : ∀ (d : ℕ), Computable (decodeFinNat d)
  | 0 => Computable.const Fin.elim0
  | d + 1 =>
    ((Primrec.vector_get'.to_comp).comp
      ((Primrec.vector_cons.to_comp).comp
        (Computable.fst.comp Computable.unpair)
        ((Primrec.vector_ofFn'.to_comp).comp
          ((computable_decodeFinNat d).comp (Computable.snd.comp Computable.unpair))))).of_eq
      fun n ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp [decodeFinNat]

/-- Scoped `ERC` command packing `d` integer variables `xs 0, ..., xs (d - 1)` (holding natural
numbers) into `out` as `encodeFinNat`. -/
def packFinNatCmd {sig : ExtSig} :
    ∀ {d : ℕ}, (Γ : Ctx) → (xs : Fin d → Var) → (out : Var) → Cmd sig
  | 0, _, _, out => .assign out (.intLit 0)
  | _ + 1, Γ, xs, out =>
    let tmp := freshVar Γ 0
    let Γ₁ := Γ ++ [(tmp, .int)]
    Cmd.scope <|
      .seq (.letDecl tmp .int (.intLit 0)) <|
      .seq (packFinNatCmd Γ₁ (fun i ↦ xs i.succ) tmp) (natPairCmd Γ₁ (xs 0) tmp out)

theorem packFinNatCmd_wellFormed {sig : ExtSig} :
    ∀ {d : ℕ} {Γ : Ctx} {xs : Fin d → Var} {out : Var},
      (∀ i, Γ.lookup (xs i) = some .int) → Γ.lookup out = some .int →
      CmdWellFormed Γ (packFinNatCmd (sig := sig) Γ xs out) Γ
  | 0, _, _, _, _, hout => .assign (.intLit 0) hout
  | _ + 1, Γ, xs, out, hxs, hout => by
    let tmp := freshVar Γ 0; let Γ₁ := Γ ++ [(tmp, .int)]
    have htmp : tmp ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hl0 : Γ₁.lookup (xs 0) = some .int := Ctx.lookup_append_left (hxs 0)
    have hlout : Γ₁.lookup out = some .int := Ctx.lookup_append_left hout
    have hltmp : Γ₁.lookup tmp = some .int := Ctx.lookup_concat_self htmp
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl htmp (.intLit 0)) <|
        .seq (packFinNatCmd_wellFormed (fun i ↦ Ctx.lookup_append_left (hxs i.succ)) hltmp)
          (natPairCmd_wellFormed hl0 hltmp hlout)) (.skip Γ)

theorem evalCmd_packFinNatCmd {sig : ExtSig} (I : ExtInterp sig) :
    ∀ {d : ℕ} {Γ : Ctx} {xs : Fin d → Var} {out : Var}
      (hxs : ∀ i, Γ.lookup (xs i) = some .int) (hout : Γ.lookup out = some .int)
      {σ : State Γ} {v : Fin d → ℕ},
      (∀ i, σ.getVar (hxs i) = (v i : ℤ)) →
      evalCmd I (packFinNatCmd (sig := sig) Γ xs out)
        (packFinNatCmd_wellFormed hxs hout) σ =
        PlotkinFlat.pure (σ.setVar hout (encodeFinNat v : ℤ))
  | 0, _, _, _, _, hout, σ, _, _ => evalCmd_assign_pure I hout (evalTerm_intLit I 0 σ)
  | _ + 1, Γ, xs, out, hxs, hout, σ, v, hv => by
    let tmp := freshVar Γ 0; let Γ₁ := Γ ++ [(tmp, .int)]
    have htmp : tmp ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hl0 : Γ₁.lookup (xs 0) = some .int := Ctx.lookup_append_left (hxs 0)
    have hlout : Γ₁.lookup out = some .int := Ctx.lookup_append_left hout
    have hltmp : Γ₁.lookup tmp = some .int := Ctx.lookup_concat_self htmp
    have htmp0 : tmp ≠ xs 0 := freshVar_ne_of_lookup (hxs 0) 0
    have hwf_in : CmdWellFormed (sig := sig) Γ (.seq (.letDecl tmp .int (.intLit 0))
        (.seq (packFinNatCmd Γ₁ (fun i ↦ xs i.succ) tmp) (natPairCmd Γ₁ (xs 0) tmp out))) Γ₁ :=
      .seq (.letDecl htmp (.intLit 0)) <|
        .seq (packFinNatCmd_wellFormed (fun i ↦ Ctx.lookup_append_left (hxs i.succ)) hltmp)
          (natPairCmd_wellFormed hl0 hltmp hlout)
    have hrest_v : ∀ i : Fin _,
        (σ.extend (τ := .int) tmp 0).getVar (Ctx.lookup_append_left (hxs i.succ)) =
          (v i.succ : ℤ) :=
      fun i ↦ by rw [State.getVar_extend_left _ (hxs i.succ), hv i.succ]
    have hg0 : ((σ.extend (τ := .int) tmp 0).setVar hltmp
        (encodeFinNat (fun i ↦ v i.succ) : ℤ)).getVar hl0 = (v 0 : ℤ) := by
      rw [State.getVar_setVar_ne _ hltmp hl0 htmp0, State.getVar_extend_left _ (hxs 0), hv 0]
    have hin : evalCmd I _ hwf_in σ =
        PlotkinFlat.pure (((σ.extend (τ := .int) tmp 0).setVar hltmp
          (encodeFinNat (fun i ↦ v i.succ) : ℤ)).setVar hlout (encodeFinNat v : ℤ)) := by
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I htmp (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I
          (evalCmd_packFinNatCmd I (fun i ↦ Ctx.lookup_append_left (hxs i.succ)) hltmp hrest_v),
        evalCmd_natPairCmd I hl0 hltmp hlout hg0 (State.getVar_setVar_self _ hltmp _)]
      rfl
    have hrest : State.restrictEq hwf_in.exists_append
        (((σ.extend (τ := .int) tmp 0).setVar hltmp
          (encodeFinNat (fun i ↦ v i.succ) : ℤ)).setVar hlout (encodeFinNat v : ℤ)) =
        σ.setVar hout (encodeFinNat v : ℤ) := by
      rw [State.restrictEq_setVar_left _ hout, State.restrictEq_setVar_right _ hltmp htmp,
        State.restrictEq_extend]
    exact (evalCmd_scope_pure I (h := packFinNatCmd_wellFormed hxs hout) hin).trans (by rw [hrest])

/-- Multivariate **Proposition 5.1** (`p:ordinarycomplete`): every partial recursive function
`f : (Fin d → ℕ) →. ℕ` is realized by a well-formed `ERC(F, G)` command. -/
theorem exists_erc_cmd_of_partrec_fin {sig : ExtSig} {d : ℕ} {f : (Fin d → ℕ) →. ℕ}
    (hf : Partrec f) (Γ : Ctx) {xs : Fin d → Var} {y : Var}
    (hxs : ∀ i, Γ.lookup (xs i) = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (v : Fin d → ℕ) (m : ℕ),
        (∀ i, σ.getVar (hxs i) = (v i : ℤ)) → m ∈ f v →
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy (m : ℤ)) := by
  have hpr : Nat.Partrec (fun n ↦ f (decodeFinNat d n)) :=
    Partrec.nat_iff.mp (hf.comp (computable_decodeFinNat d))
  let tmp := freshVar Γ 0; let Γ₁ := Γ ++ [(tmp, .int)]
  have htmp : tmp ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hltmp : Γ₁.lookup tmp = some .int := Ctx.lookup_concat_self htmp
  have hly : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
  obtain ⟨Sf, hSf, hSf_spec⟩ := exists_erc_cmd_of_partrec (sig := sig) hpr Γ₁ hltmp hly
  let Sbody : Cmd sig :=
    .seq (.letDecl tmp .int (.intLit 0)) <|
    .seq (packFinNatCmd Γ₁ xs tmp) Sf
  have hbody : CmdWellFormed (sig := sig) Γ Sbody Γ₁ :=
    .seq (.letDecl htmp (.intLit 0)) <|
      .seq (packFinNatCmd_wellFormed (fun i ↦ Ctx.lookup_append_left (hxs i)) hltmp) hSf
  refine ⟨Cmd.scope Sbody, .ite (.kleeneLit .tt) hbody (.skip Γ), fun I σ v m hv hm ↦ ?_⟩
  have hv' : ∀ i : Fin d,
      (σ.extend (τ := .int) tmp 0).getVar (Ctx.lookup_append_left (hxs i)) = (v i : ℤ) :=
    fun i ↦ by rw [State.getVar_extend_left _ (hxs i), hv i]
  have hm' : m ∈ f (decodeFinNat d (encodeFinNat v)) := by rwa [decodeFinNat_encodeFinNat]
  have hin : evalCmd I Sbody hbody σ =
      PlotkinFlat.pure (((σ.extend (τ := .int) tmp 0).setVar hltmp (encodeFinNat v : ℤ)).setVar hly
        (m : ℤ)) := by
    rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I htmp (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I
        (evalCmd_packFinNatCmd I (fun i ↦ Ctx.lookup_append_left (hxs i)) hltmp hv'),
      hSf_spec I _ (encodeFinNat v) m (State.getVar_setVar_self _ hltmp _) hm']
  have hrest : State.restrictEq hbody.exists_append
      (((σ.extend (τ := .int) tmp 0).setVar hltmp (encodeFinNat v : ℤ)).setVar hly (m : ℤ)) =
      σ.setVar hy (m : ℤ) := by
    rw [State.restrictEq_setVar_left _ hy, State.restrictEq_setVar_right _ hltmp htmp,
      State.restrictEq_extend]
  exact (evalCmd_scope_pure I (h := .ite (.kleeneLit .tt) hbody (.skip Γ)) hin).trans
    (by rw [hrest])

/-- Total multivariate corollary of **Proposition 5.1**. -/
theorem exists_erc_cmd_of_computable_fin {sig : ExtSig} {d : ℕ} {f : (Fin d → ℕ) → ℕ}
    (hf : Computable f) (Γ : Ctx) {xs : Fin d → Var} {y : Var}
    (hxs : ∀ i, Γ.lookup (xs i) = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (v : Fin d → ℕ),
        (∀ i, σ.getVar (hxs i) = (v i : ℤ)) →
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy (f v : ℤ)) := by
  obtain ⟨S, hS, hspec⟩ := exists_erc_cmd_of_partrec_fin (sig := sig) hf.partrec Γ hxs hy
  exact ⟨S, hS, fun I σ v hv ↦ hspec I σ v (f v) hv (Part.mem_some _)⟩

/-- Signed-integer encoder command `y :≡ encodeInt(x)` (`2*x` if `x ≥ 0`, else `-2*x - 1`). -/
def intToNatCmd {sig : ExtSig} (x y : Var) : Cmd sig :=
  .ite (.binOp .intLe (.intLit 0) (.var x))
    (.assign y (.binOp .add (.var x) (.var x)))
    (.assign y (((Term.intLit 0).sub (.binOp .add (.var x) (.var x))).sub (.intLit 1)))

theorem intToNatCmd_wellFormed {sig : ExtSig} {Γ : Ctx} {x y : Var}
    (hx : Γ.lookup x = some .int) (hy : Γ.lookup y = some .int) :
    CmdWellFormed Γ (intToNatCmd (sig := sig) x y) Γ :=
  .ite (.binOp .intLe (.intLit 0) (.var hx))
    (.assign (.binOp .addInt (.var hx) (.var hx)) hy)
    (.assign (HasType.sub_int (HasType.sub_int (.intLit 0)
      (.binOp .addInt (.var hx) (.var hx))) (.intLit 1)) hy)

private theorem encodeInt_ofNat (n : ℕ) : encodeInt (n : ℤ) = 2 * n := rfl

private theorem encodeInt_negSucc (n : ℕ) : encodeInt (Int.negSucc n) = 2 * n + 1 := rfl

private theorem decodeInt_even {n : ℕ} (h : n % 2 = 0) :
    decodeInt n = ((n / 2 : ℕ) : ℤ) := by
  have he : encodeInt ((n / 2 : ℕ) : ℤ) = n := by rw [encodeInt_ofNat]; omega
  calc
    decodeInt n = decodeInt (encodeInt ((n / 2 : ℕ) : ℤ)) := by rw [he]
    _ = ((n / 2 : ℕ) : ℤ) := decodeInt_encodeInt _

private theorem decodeInt_odd {n : ℕ} (h : n % 2 ≠ 0) :
    decodeInt n = -((n / 2 : ℕ) : ℤ) - 1 := by
  have he : encodeInt (Int.negSucc (n / 2)) = n := by rw [encodeInt_negSucc]; omega
  calc
    decodeInt n = decodeInt (encodeInt (Int.negSucc (n / 2))) := by rw [he]
    _ = Int.negSucc (n / 2) := decodeInt_encodeInt _
    _ = -((n / 2 : ℕ) : ℤ) - 1 := by omega

private theorem restrictEq_extend2_setVar {Γ : Ctx} (σ : State Γ) {a b y : Var}
    (ha : a ∉ Γ.dom) (hb : b ∉ (Γ ++ [(a, Ty.int)]).dom) (hy : Γ.lookup y = some Ty.int)
    (v1 w1 v2 w2 v : ℤ) :
    State.restrictEq
        (⟨[(a, Ty.int), (b, Ty.int)], by simp [List.append_assoc]⟩ :
          ∃ Δ, Γ ++ [(a, Ty.int)] ++ [(b, Ty.int)] = Γ ++ Δ)
        (((((σ.extend (τ := Ty.int) a v1).extend (τ := Ty.int) b v2).setVar
            (Ctx.lookup_append_left (Ctx.lookup_concat_self ha)) w1).setVar
          (Ctx.lookup_concat_self hb) w2).setVar
          (Ctx.lookup_append_left (Ctx.lookup_append_left hy)) v) =
      σ.setVar hy v := by
  rw [State.restrictEq_append_two,
    State.restrictEq_setVar_left _ (Ctx.lookup_append_left hy),
    State.restrictEq_setVar_right _ (Ctx.lookup_concat_self hb) hb,
    State.restrictEq_setVar_left _ (Ctx.lookup_concat_self ha),
    State.restrictEq_extend,
    State.restrictEq_setVar_left _ hy,
    State.restrictEq_setVar_right _ (Ctx.lookup_concat_self ha) ha,
    State.restrictEq_extend]

theorem evalCmd_intToNatCmd {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x y : Var}
    (hx : Γ.lookup x = some .int) (hy : Γ.lookup y = some .int) (σ : State Γ) :
    evalCmd I (intToNatCmd (sig := sig) x y) (intToNatCmd_wellFormed hx hy) σ =
      PlotkinFlat.pure (σ.setVar hy (encodeInt (σ.getVar hx) : ℤ)) := by
  set z : ℤ := σ.getVar hx
  have hgx : evalTerm I (.var x) (.var hx) σ = PlotkinFlat.pure z := evalTerm_var I hx σ
  have hb_ev : evalTerm I (.binOp .intLe (.intLit 0) (.var x))
      (.binOp .intLe (.intLit 0) (.var hx)) σ = PlotkinFlat.pure (intLeK 0 z) :=
    evalTerm_intLe I (.intLit 0) (.var hx) (evalTerm_intLit I 0 σ) hgx
  have hwf1 : CmdWellFormed (sig := sig) Γ
      (.assign y (.binOp .add (.var x) (.var x))) Γ :=
    .assign (.binOp .addInt (.var hx) (.var hx)) hy
  have hwf2 : CmdWellFormed (sig := sig) Γ
      (.assign y (((Term.intLit 0).sub (.binOp .add (.var x) (.var x))).sub (.intLit 1))) Γ :=
    .assign (HasType.sub_int (HasType.sub_int (.intLit 0)
      (.binOp .addInt (.var hx) (.var hx))) (.intLit 1)) hy
  by_cases hz : 0 ≤ z
  · have hb_tt : evalTerm I (.binOp .intLe (.intLit 0) (.var x))
        (.binOp .intLe (.intLit 0) (.var hx)) σ = PlotkinFlat.pure .tt := by
      simpa [intLeK_def, hz] using hb_ev
    have hbr := evalCmd_assign_pure I hy (evalTerm_add_int I (.var hx) (.var hx) hgx hgx)
    refine (evalCmd_ite_tt_pure I hwf2 hb_tt hbr).trans ?_
    rw [State.restrictEq_refl]; congr 2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
    rw [hn, encodeInt_ofNat]; push_cast; ring
  · have hb_ff : evalTerm I (.binOp .intLe (.intLit 0) (.var x))
        (.binOp .intLe (.intLit 0) (.var hx)) σ = PlotkinFlat.pure .ff := by
      simpa [intLeK_def, hz] using hb_ev
    have hbr := evalCmd_assign_pure I hy
      (evalTerm_sub_int I (HasType.sub_int (.intLit 0) (.binOp .addInt (.var hx) (.var hx)))
        (.intLit 1)
        (evalTerm_sub_int I (.intLit 0) (.binOp .addInt (.var hx) (.var hx))
          (evalTerm_intLit I 0 σ) (evalTerm_add_int I (.var hx) (.var hx) hgx hgx))
        (evalTerm_intLit I 1 σ))
    refine (evalCmd_ite_ff_pure I hwf1 hb_ff hbr).trans ?_
    rw [State.restrictEq_refl]; congr 2
    have hneg : z < 0 := lt_of_not_ge hz
    obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero hneg
    rw [hn, encodeInt_negSucc, Int.negSucc_eq]; push_cast; ring

/-- Signed-integer decoder command `y :≡ decodeInt(x)` for `σ(x) = (n : ℤ)`. -/
theorem exists_erc_cmd_natToInt {sig : ExtSig} (Γ : Ctx) {x y : Var}
    (hx : Γ.lookup x = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (n : ℕ),
        σ.getVar hx = (n : ℤ) →
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy (decodeInt n)) := by
  let vq := freshVar Γ 0; let vr := freshVar Γ 1
  let Γ₁ := Γ ++ [(vq, .int)]; let Γ₂ := Γ₁ ++ [(vr, .int)]
  have hvq : vq ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hvr : vr ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hlx : Γ₂.lookup x = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hx)
  have hly : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
  have hlq : Γ₂.lookup vq = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvq)
  have hlr : Γ₂.lookup vr = some .int := Ctx.lookup_concat_self hvr
  have hqne : vq ≠ x := freshVar_ne_of_lookup hx 0
  have hrq : vr ≠ vq := freshVar_ne_of_ne Γ (by decide)
  have hdiv : Computable (fun n : ℕ ↦ n / 2) :=
    (Primrec₂.to_comp Primrec.nat_div).comp Computable.id (Computable.const 2)
  have hmod : Computable (fun n : ℕ ↦ n % 2) :=
    (Primrec₂.to_comp Primrec.nat_mod).comp Computable.id (Computable.const 2)
  obtain ⟨Sdiv, hSdiv, hdiv_spec⟩ := exists_erc_cmd_of_computable (sig := sig) hdiv Γ₂ hlx hlq
  obtain ⟨Smod, hSmod, hmod_spec⟩ := exists_erc_cmd_of_computable (sig := sig) hmod Γ₂ hlx hlr
  let Sbody : Cmd sig :=
    .seq (.letDecl vq .int (.intLit 0)) <|
    .seq (.letDecl vr .int (.intLit 0)) <|
    .seq Sdiv <| .seq Smod <|
      .ite (.binOp .intEq (.var vr) (.intLit 0))
        (.assign y (.var vq))
        (.assign y ((Term.intLit 0).sub (.binOp .add (.var vq) (.intLit 1))))
  have hwf_t : CmdWellFormed (sig := sig) Γ₂ (.assign y (.var vq)) Γ₂ := .assign (.var hlq) hly
  have hwf_f : CmdWellFormed (sig := sig) Γ₂
      (.assign y ((Term.intLit 0).sub (.binOp .add (.var vq) (.intLit 1)))) Γ₂ :=
    .assign (HasType.sub_int (.intLit 0) (.binOp .addInt (.var hlq) (.intLit 1))) hly
  have hbody : CmdWellFormed (sig := sig) Γ Sbody Γ₂ :=
    .seq (.letDecl hvq (.intLit 0)) <| .seq (.letDecl hvr (.intLit 0)) <|
    .seq hSdiv <| .seq hSmod <| .ite (.binOp .intEq (.var hlr) (.intLit 0)) hwf_t hwf_f
  refine ⟨Cmd.scope Sbody, .ite (.kleeneLit .tt) hbody (.skip Γ), fun I σ n hn ↦ ?_⟩
  have hgx0 : ((σ.extend (τ := .int) vq 0).extend (τ := .int) vr 0).getVar hlx = (n : ℤ) := by
    rw [State.getVar_extend_left _ (Ctx.lookup_append_left hx), State.getVar_extend_left _ hx, hn]
  have hgx1 : (((σ.extend (τ := .int) vq 0).extend (τ := .int) vr 0).setVar hlq
      ((n / 2 : ℕ) : ℤ)).getVar hlx = (n : ℤ) := by
    rw [State.getVar_setVar_ne _ hlq hlx hqne, hgx0]
  set δ2 := (((σ.extend (τ := .int) vq 0).extend (τ := .int) vr 0).setVar hlq
    ((n / 2 : ℕ) : ℤ)).setVar hlr ((n % 2 : ℕ) : ℤ)
  have hgq2 : δ2.getVar hlq = ((n / 2 : ℕ) : ℤ) := by
    rw [State.getVar_setVar_ne _ hlr hlq hrq, State.getVar_setVar_self]
  have hgr2 : δ2.getVar hlr = ((n % 2 : ℕ) : ℤ) := State.getVar_setVar_self _ hlr _
  have hb_ev : evalTerm I (.binOp .intEq (.var vr) (.intLit 0))
      (.binOp .intEq (.var hlr) (.intLit 0)) δ2 =
      PlotkinFlat.pure (intEqK ((n % 2 : ℕ) : ℤ) 0) := by
    rw [evalTerm_intEq I (.var hlr) (.intLit 0) (evalTerm_var I hlr δ2) (evalTerm_intLit I 0 δ2),
      hgr2]
  have hite : evalCmd (sig := sig) I (.ite (.binOp .intEq (.var vr) (.intLit 0))
      (.assign y (.var vq))
        (.assign y ((Term.intLit 0).sub (.binOp .add (.var vq) (.intLit 1)))))
      (.ite (.binOp .intEq (.var hlr) (.intLit 0)) hwf_t hwf_f) δ2 =
      PlotkinFlat.pure (δ2.setVar hly (decodeInt n)) := by
    by_cases hev : n % 2 = 0
    · have hb_tt : evalTerm I (.binOp .intEq (.var vr) (.intLit 0))
          (.binOp .intEq (.var hlr) (.intLit 0)) δ2 = PlotkinFlat.pure .tt := by
        simpa [intEqK_def, hev] using hb_ev
      rw [evalCmd_ite_tt_pure I hwf_f hb_tt (evalCmd_assign_pure I hly
        (evalTerm_var I hlq δ2)), State.restrictEq_refl, hgq2, decodeInt_even hev]
    · have hne_z : ((n % 2 : ℕ) : ℤ) ≠ 0 := by omega
      have hkeq : intEqK ((n % 2 : ℕ) : ℤ) 0 = .ff := by
        rw [intEqK_def]; rw [ite_eq_right_iff]; intro h; exact absurd h hne_z
      have hb_ff : evalTerm I (.binOp .intEq (.var vr) (.intLit 0))
          (.binOp .intEq (.var hlr) (.intLit 0)) δ2 = PlotkinFlat.pure .ff := by
        rwa [hkeq] at hb_ev
      have hbr := evalCmd_assign_pure I hly
        (evalTerm_sub_int I (.intLit 0) (.binOp .addInt (.var hlq) (.intLit 1))
          (evalTerm_intLit I 0 δ2)
          (evalTerm_add_int I (.var hlq) (.intLit 1) (evalTerm_var I hlq δ2)
            (evalTerm_intLit I 1 δ2)))
      rw [evalCmd_ite_ff_pure I hwf_t hb_ff hbr, State.restrictEq_refl, hgq2,
        decodeInt_odd hev]
      congr 2; ring
  have hin : evalCmd I Sbody hbody σ = PlotkinFlat.pure (δ2.setVar hly (decodeInt n)) := by
    rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hvq (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (evalCmd_letDecl_pure I hvr (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (hdiv_spec I _ n hgx0),
      evalCmd_seq_pure I (hmod_spec I _ n hgx1), hite]
  exact (evalCmd_scope_pure I (h := .ite (.kleeneLit .tt) hbody (.skip Γ)) hin).trans
    (by rw [restrictEq_extend2_setVar σ hvq hvr hy 0 _ 0 _ _])

/-- Right-nested encoding of `d` signed integers into `ℕ` via `encodeInt`. -/
def encodeFinInt : ∀ {d : ℕ}, (Fin d → ℤ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (encodeInt (v 0)) (encodeFinInt (fun i ↦ v i.succ))

/-- Inverse of `encodeFinInt`. -/
def decodeFinInt : ∀ (d : ℕ), ℕ → (Fin d → ℤ)
  | 0, _ => Fin.elim0
  | d + 1, n => Fin.cons (decodeInt n.unpair.1) (decodeFinInt d n.unpair.2)

theorem decodeFinInt_encodeFinInt : ∀ {d : ℕ} (v : Fin d → ℤ),
    decodeFinInt d (encodeFinInt v) = v
  | 0, v => funext fun i ↦ Fin.elim0 i
  | d + 1, v => by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [decodeFinInt, encodeFinInt, decodeInt_encodeInt]
    · intro j
      have ih := congrFun (decodeFinInt_encodeFinInt (fun k : Fin d ↦ v k.succ)) j
      simpa [decodeFinInt, encodeFinInt] using ih

theorem computable_decodeFinInt : ∀ (d : ℕ), Computable (decodeFinInt d)
  | 0 => Computable.const Fin.elim0
  | d + 1 =>
    ((Primrec.vector_get'.to_comp).comp
      ((Primrec.vector_cons.to_comp).comp
        (computable_decodeInt.comp (Computable.fst.comp Computable.unpair))
        ((Primrec.vector_ofFn'.to_comp).comp
          ((computable_decodeFinInt d).comp (Computable.snd.comp Computable.unpair))))).of_eq
      fun n ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp [decodeFinInt]

/-- Scoped `ERC` command packing `d` signed-integer variables `xs 0, ..., xs (d - 1)` into `out`
as `encodeFinInt`. -/
def packFinIntCmd {sig : ExtSig} :
    ∀ {d : ℕ}, (Γ : Ctx) → (xs : Fin d → Var) → (out : Var) → Cmd sig
  | 0, _, _, out => .assign out (.intLit 0)
  | _ + 1, Γ, xs, out =>
    let v0 := freshVar Γ 0; let tmp := freshVar Γ 1
    let Γ₂ := Γ ++ [(v0, .int)] ++ [(tmp, .int)]
    Cmd.scope <|
      .seq (.letDecl v0 .int (.intLit 0)) <|
      .seq (.letDecl tmp .int (.intLit 0)) <|
      .seq (intToNatCmd (xs 0) v0) <|
      .seq (packFinIntCmd Γ₂ (fun i ↦ xs i.succ) tmp) (natPairCmd Γ₂ v0 tmp out)

theorem packFinIntCmd_wellFormed {sig : ExtSig} :
    ∀ {d : ℕ} {Γ : Ctx} {xs : Fin d → Var} {out : Var},
      (∀ i, Γ.lookup (xs i) = some .int) → Γ.lookup out = some .int →
      CmdWellFormed Γ (packFinIntCmd (sig := sig) Γ xs out) Γ
  | 0, _, _, _, _, hout => .assign (.intLit 0) hout
  | _ + 1, Γ, xs, out, hxs, hout => by
    let v0 := freshVar Γ 0; let tmp := freshVar Γ 1
    let Γ₁ := Γ ++ [(v0, .int)]; let Γ₂ := Γ₁ ++ [(tmp, .int)]
    have hv0 : v0 ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have htmp : tmp ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hl0 : Γ₂.lookup (xs 0) = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (hxs 0))
    have hlout : Γ₂.lookup out = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hlv0 : Γ₂.lookup v0 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hv0)
    have hltmp : Γ₂.lookup tmp = some .int := Ctx.lookup_concat_self htmp
    exact .ite (.kleeneLit .tt)
      (.seq (.letDecl hv0 (.intLit 0)) <| .seq (.letDecl htmp (.intLit 0)) <|
        .seq (intToNatCmd_wellFormed hl0 hlv0) <|
        .seq (packFinIntCmd_wellFormed
          (fun i ↦ Ctx.lookup_append_left (Ctx.lookup_append_left (hxs i.succ))) hltmp)
          (natPairCmd_wellFormed hlv0 hltmp hlout)) (.skip Γ)

theorem evalCmd_packFinIntCmd {sig : ExtSig} (I : ExtInterp sig) :
    ∀ {d : ℕ} {Γ : Ctx} {xs : Fin d → Var} {out : Var}
      (hxs : ∀ i, Γ.lookup (xs i) = some .int) (hout : Γ.lookup out = some .int)
      (σ : State Γ),
      evalCmd I (packFinIntCmd (sig := sig) Γ xs out)
        (packFinIntCmd_wellFormed hxs hout) σ =
        PlotkinFlat.pure (σ.setVar hout (encodeFinInt (fun i ↦ σ.getVar (hxs i)) : ℤ))
  | 0, _, _, _, _, hout, σ => evalCmd_assign_pure I hout (evalTerm_intLit I 0 σ)
  | _ + 1, Γ, xs, out, hxs, hout, σ => by
    let v0 := freshVar Γ 0; let tmp := freshVar Γ 1
    let Γ₁ := Γ ++ [(v0, .int)]; let Γ₂ := Γ₁ ++ [(tmp, .int)]
    have hv0 : v0 ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have htmp : tmp ∉ Γ₁.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hl0 : Γ₂.lookup (xs 0) = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left (hxs 0))
    have hlout : Γ₂.lookup out = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hout)
    have hlv0 : Γ₂.lookup v0 = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hv0)
    have hltmp : Γ₂.lookup tmp = some .int := Ctx.lookup_concat_self htmp
    have htmpv0 : tmp ≠ v0 := freshVar_ne_of_ne Γ (by decide)
    have hxs2 : ∀ i : Fin _, Γ₂.lookup (xs i.succ) = some .int :=
      fun i ↦ Ctx.lookup_append_left (Ctx.lookup_append_left (hxs i.succ))
    have hwf_in : CmdWellFormed (sig := sig) Γ (.seq (.letDecl v0 .int (.intLit 0)) <|
        .seq (.letDecl tmp .int (.intLit 0)) <| .seq (intToNatCmd (xs 0) v0) <|
        .seq (packFinIntCmd Γ₂ (fun i ↦ xs i.succ) tmp) (natPairCmd Γ₂ v0 tmp out)) Γ₂ :=
      .seq (.letDecl hv0 (.intLit 0)) <| .seq (.letDecl htmp (.intLit 0)) <|
        .seq (intToNatCmd_wellFormed hl0 hlv0) <|
        .seq (packFinIntCmd_wellFormed hxs2 hltmp) (natPairCmd_wellFormed hlv0 hltmp hlout)
    set δ0 : State Γ₂ := (σ.extend (τ := .int) v0 0).extend (τ := .int) tmp 0
    have hg0 : δ0.getVar hl0 = σ.getVar (hxs 0) := by
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left (hxs 0)),
        State.getVar_extend_left _ (hxs 0)]
    have htail_eq : (fun i ↦ (δ0.setVar hlv0 (encodeInt (σ.getVar (hxs 0)) : ℤ)).getVar (hxs2 i)) =
        (fun i ↦ σ.getVar (hxs i.succ)) := by
      funext i
      have hv0i : v0 ≠ xs i.succ := freshVar_ne_of_lookup (hxs i.succ) 0
      rw [State.getVar_setVar_ne _ hlv0 (hxs2 i) hv0i]
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left (hxs i.succ)),
        State.getVar_extend_left _ (hxs i.succ)]
    have hgv0 : ((δ0.setVar hlv0 (encodeInt (σ.getVar (hxs 0)) : ℤ)).setVar hltmp
        (encodeFinInt (fun i ↦ σ.getVar (hxs i.succ)) : ℤ)).getVar hlv0 =
        (encodeInt (σ.getVar (hxs 0)) : ℤ) := by
      rw [State.getVar_setVar_ne _ hltmp hlv0 htmpv0, State.getVar_setVar_self]
    have hin : evalCmd I _ hwf_in σ =
        PlotkinFlat.pure (((δ0.setVar hlv0 (encodeInt (σ.getVar (hxs 0)) : ℤ)).setVar hltmp
          (encodeFinInt (fun i ↦ σ.getVar (hxs i.succ)) : ℤ)).setVar hlout
            (encodeFinInt (fun i ↦ σ.getVar (hxs i)) : ℤ)) := by
      rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hv0 (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_letDecl_pure I htmp (evalTerm_intLit I 0 _)),
        evalCmd_seq_pure I (evalCmd_intToNatCmd I hl0 hlv0 δ0), hg0,
        evalCmd_seq_pure I (evalCmd_packFinIntCmd I hxs2 hltmp _), htail_eq,
        evalCmd_natPairCmd I hlv0 hltmp hlout hgv0 (State.getVar_setVar_self _ hltmp _)]
      rfl
    exact (evalCmd_scope_pure I (h := packFinIntCmd_wellFormed hxs hout) hin).trans
      (by rw [restrictEq_extend2_setVar σ hv0 htmp hout 0 _ 0 _ _])

/-- Multivariate signed-integer **Proposition 5.1**: every computable function
`f : (Fin d → ℤ) → ℤ` is realized by a well-formed `ERC(F, G)` command. -/
theorem exists_erc_cmd_of_computable_int_fin {sig : ExtSig} {d : ℕ} {f : (Fin d → ℤ) → ℤ}
    (hf : Computable f) (Γ : Ctx) {xs : Fin d → Var} {y : Var}
    (hxs : ∀ i, Γ.lookup (xs i) = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ),
        evalCmd I S hS σ =
          PlotkinFlat.pure (σ.setVar hy (f (fun i ↦ σ.getVar (hxs i)))) := by
  have hnat_f : Computable (fun n : ℕ ↦ encodeInt (f (decodeFinInt d n))) :=
    computable_encodeInt.comp (hf.comp (computable_decodeFinInt d))
  let tmp := freshVar Γ 0; let Γ₁ := Γ ++ [(tmp, .int)]
  have htmp : tmp ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hltmp : Γ₁.lookup tmp = some .int := Ctx.lookup_concat_self htmp
  have hly : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
  obtain ⟨Sf, hSf, hSf_spec⟩ := exists_erc_cmd_of_computable (sig := sig) hnat_f Γ₁ hltmp hltmp
  obtain ⟨Sdec, hSdec, hSdec_spec⟩ := exists_erc_cmd_natToInt (sig := sig) Γ₁ hltmp hly
  let Sbody : Cmd sig :=
    .seq (.letDecl tmp .int (.intLit 0)) <|
    .seq (packFinIntCmd Γ₁ xs tmp) <| .seq Sf Sdec
  have hxs1 : ∀ i, Γ₁.lookup (xs i) = some .int := fun i ↦ Ctx.lookup_append_left (hxs i)
  have hbody : CmdWellFormed (sig := sig) Γ Sbody Γ₁ :=
    .seq (.letDecl htmp (.intLit 0)) <|
      .seq (packFinIntCmd_wellFormed hxs1 hltmp) (.seq hSf hSdec)
  refine ⟨Cmd.scope Sbody, .ite (.kleeneLit .tt) hbody (.skip Γ), fun I σ ↦ ?_⟩
  have hvec : (fun i ↦ (σ.extend (τ := .int) tmp 0).getVar (hxs1 i)) =
      (fun i ↦ σ.getVar (hxs i)) := by
    funext i; exact State.getVar_extend_left _ (hxs i) _
  have hin : evalCmd I Sbody hbody σ =
      PlotkinFlat.pure ((((σ.extend (τ := .int) tmp 0).setVar hltmp
        (encodeFinInt (fun i ↦ σ.getVar (hxs i)) : ℤ)).setVar hltmp
          (encodeInt (f (fun i ↦ σ.getVar (hxs i))) : ℤ)).setVar hly
            (f (fun i ↦ σ.getVar (hxs i)))) := by
    rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I htmp (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (evalCmd_packFinIntCmd I hxs1 hltmp _), hvec,
      evalCmd_seq_pure I (hSf_spec I _ _ (State.getVar_setVar_self _ hltmp _)),
      decodeFinInt_encodeFinInt,
      hSdec_spec I _ _ (State.getVar_setVar_self _ hltmp _), decodeInt_encodeInt]
  have hrest : State.restrictEq hbody.exists_append
      ((((σ.extend (τ := .int) tmp 0).setVar hltmp
        (encodeFinInt (fun i ↦ σ.getVar (hxs i)) : ℤ)).setVar hltmp
          (encodeInt (f (fun i ↦ σ.getVar (hxs i))) : ℤ)).setVar hly
            (f (fun i ↦ σ.getVar (hxs i)))) =
      σ.setVar hy (f (fun i ↦ σ.getVar (hxs i))) := by
    rw [State.restrictEq_setVar_left _ hy, State.restrictEq_setVar_right _ hltmp htmp,
      State.restrictEq_setVar_right _ hltmp htmp, State.restrictEq_extend]
  exact (evalCmd_scope_pure I (h := .ite (.kleeneLit .tt) hbody (.skip Γ)) hin).trans
    (by rw [hrest])

/-! ### 3. Finite Integer-Sequence Encoding Commands (`lmcs_final.tex` lines 2149–2196) -/

/-- Canonical Gödel encoding of a finite sequence of integers as a natural number. -/
def encodeIntList (l : List ℤ) : ℕ :=
  Encodable.encode (l.map encodeInt)

/-- Inverse of `encodeIntList` on valid encodings. -/
def decodeIntList (n : ℕ) : List ℤ :=
  ((Encodable.decode (α := List ℕ) n).getD []).map decodeInt

theorem decodeIntList_encodeIntList (l : List ℤ) : decodeIntList (encodeIntList l) = l := by
  simp [encodeIntList, decodeIntList, Function.comp_def, decodeInt_encodeInt]

private theorem computable_decodeNatList :
    Computable (fun n : ℕ ↦ (Encodable.decode (α := List ℕ) n).getD []) :=
  (Computable.option_casesOn (Computable.decode (α := List ℕ)) (Computable.const [])
    (show Computable₂ (fun (_ : ℕ) (l : List ℕ) ↦ l) from Computable.snd)).of_eq
      fun n ↦ by cases Encodable.decode (α := List ℕ) n <;> rfl

/-- `ERC` command initializing an empty integer sequence (`[]`). -/
theorem exists_erc_cmd_emptySeq {sig : ExtSig} (Γ : Ctx) {y : Var} (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ),
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy (encodeIntList [] : ℤ)) :=
  ⟨.assign y (.intLit (encodeIntList [] : ℤ)), .assign (.intLit _) hy,
    fun I σ ↦ evalCmd_assign_pure I hy (evalTerm_intLit I _ σ)⟩

/-- `ERC` command prepending an integer `z` to an encoded integer sequence `s`
(in reverse-list convention, appending `z` as the newest element). -/
theorem exists_erc_cmd_appendSeq {sig : ExtSig} (Γ : Ctx) {s z y : Var}
    (hs : Γ.lookup s = some .int) (hz : Γ.lookup z = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (l : List ℤ),
        σ.getVar hs = (encodeIntList l : ℤ) →
        evalCmd I S hS σ =
          PlotkinFlat.pure (σ.setVar hy (encodeIntList (σ.getVar hz :: l) : ℤ)) := by
  let tmp := freshVar Γ 0; let Γ₁ := Γ ++ [(tmp, .int)]
  have htmp : tmp ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hls : Γ₁.lookup s = some .int := Ctx.lookup_append_left hs
  have hlz : Γ₁.lookup z = some .int := Ctx.lookup_append_left hz
  have hly : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
  have hltmp : Γ₁.lookup tmp = some .int := Ctx.lookup_concat_self htmp
  have hts : tmp ≠ s := freshVar_ne_of_lookup hs 0
  let f : (Fin 2 → ℕ) → ℕ := fun v ↦
    Encodable.encode (v 1 :: (Encodable.decode (α := List ℕ) (v 0)).getD [])
  have hv0 : Computable (fun v : Fin 2 → ℕ ↦ v 0) :=
    (Primrec.fin_app.to_comp).comp Computable.id (Computable.const 0)
  have hv1 : Computable (fun v : Fin 2 → ℕ ↦ v 1) :=
    (Primrec.fin_app.to_comp).comp Computable.id (Computable.const 1)
  have hf : Computable f :=
    Computable.encode.comp
      (Computable.list_cons.comp hv1 (computable_decodeNatList.comp hv0))
  have hpair_lu : ∀ i : Fin 2, Γ₁.lookup ((![s, tmp] : Fin 2 → Var) i) = some .int := by
    intro i; fin_cases i
    · exact hls
    · exact hltmp
  obtain ⟨Sf, hSf, hSf_spec⟩ :=
    exists_erc_cmd_of_computable_fin (sig := sig) hf Γ₁ (xs := ![s, tmp]) hpair_lu hly
  let Sbody : Cmd sig := .seq (.letDecl tmp .int (.intLit 0)) (.seq (intToNatCmd z tmp) Sf)
  have hbody : CmdWellFormed (sig := sig) Γ Sbody Γ₁ :=
    .seq (.letDecl htmp (.intLit 0)) (.seq (intToNatCmd_wellFormed hlz hltmp) hSf)
  refine ⟨Cmd.scope Sbody, .ite (.kleeneLit .tt) hbody (.skip Γ), fun I σ l hl ↦ ?_⟩
  have hgz : (σ.extend (τ := .int) tmp 0).getVar hlz = σ.getVar hz :=
    State.getVar_extend_left _ hz _
  have hv_ok : ∀ i : Fin 2,
      ((σ.extend (τ := .int) tmp 0).setVar hltmp (encodeInt (σ.getVar hz) : ℤ)).getVar
        (hpair_lu i) =
        ((![encodeIntList l, encodeInt (σ.getVar hz)] : Fin 2 → ℕ) i : ℤ) := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [State.getVar_setVar_ne _ hltmp hls hts, State.getVar_extend_left _ hs, hl]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact State.getVar_setVar_self _ hltmp _
  have hfeq : f ![encodeIntList l, encodeInt (σ.getVar hz)] =
      encodeIntList (σ.getVar hz :: l) := by
    simp [f, encodeIntList]
  have hin : evalCmd I Sbody hbody σ =
      PlotkinFlat.pure (((σ.extend (τ := .int) tmp 0).setVar hltmp
        (encodeInt (σ.getVar hz) : ℤ)).setVar hly (encodeIntList (σ.getVar hz :: l) : ℤ)) := by
    rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I htmp (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (evalCmd_intToNatCmd I hlz hltmp _), hgz,
      hSf_spec I _ ![encodeIntList l, encodeInt (σ.getVar hz)] hv_ok, hfeq]
  have hrest : State.restrictEq hbody.exists_append
      (((σ.extend (τ := .int) tmp 0).setVar hltmp
        (encodeInt (σ.getVar hz) : ℤ)).setVar hly (encodeIntList (σ.getVar hz :: l) : ℤ)) =
      σ.setVar hy (encodeIntList (σ.getVar hz :: l) : ℤ) := by
    rw [State.restrictEq_setVar_left _ hy, State.restrictEq_setVar_right _ hltmp htmp,
      State.restrictEq_extend]
  exact (evalCmd_scope_pure I (h := .ite (.kleeneLit .tt) hbody (.skip Γ)) hin).trans
    (by rw [hrest])

/-- `ERC` command extracting the head (most recently prepended integer `z`) of a nonempty
encoded sequence `z :: l` (matching `tail(x)` in `lmcs_final.tex` line 2184 under reverse order). -/
theorem exists_erc_cmd_headSeq {sig : ExtSig} (Γ : Ctx) {s y : Var}
    (hs : Γ.lookup s = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (z : ℤ) (l : List ℤ),
        σ.getVar hs = (encodeIntList (z :: l) : ℤ) →
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy z) := by
  let tmp := freshVar Γ 0; let Γ₁ := Γ ++ [(tmp, .int)]
  have htmp : tmp ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hls : Γ₁.lookup s = some .int := Ctx.lookup_append_left hs
  have hly : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
  have hltmp : Γ₁.lookup tmp = some .int := Ctx.lookup_concat_self htmp
  have hhead : Computable (fun n : ℕ ↦ ((Encodable.decode (α := List ℕ) n).getD []).headD 0) :=
    (Computable.option_casesOn
      ((Primrec.list_head?.to_comp).comp computable_decodeNatList)
      (Computable.const 0)
      (show Computable₂ (fun (_ : ℕ) (m : ℕ) ↦ m) from Computable.snd)).of_eq fun n ↦ by
        cases ((Encodable.decode (α := List ℕ) n).getD []) <;> rfl
  obtain ⟨Sh, hSh, hSh_spec⟩ := exists_erc_cmd_of_computable (sig := sig) hhead Γ₁ hls hltmp
  obtain ⟨Sdec, hSdec, hSdec_spec⟩ := exists_erc_cmd_natToInt (sig := sig) Γ₁ hltmp hly
  let Sbody : Cmd sig := .seq (.letDecl tmp .int (.intLit 0)) (.seq Sh Sdec)
  have hbody : CmdWellFormed (sig := sig) Γ Sbody Γ₁ :=
    .seq (.letDecl htmp (.intLit 0)) (.seq hSh hSdec)
  refine ⟨Cmd.scope Sbody, .ite (.kleeneLit .tt) hbody (.skip Γ), fun I σ z l hl ↦ ?_⟩
  have hgs : (σ.extend (τ := .int) tmp 0).getVar hls = (encodeIntList (z :: l) : ℤ) := by
    rw [State.getVar_extend_left _ hs, hl]
  have hhd : ((Encodable.decode (α := List ℕ) (encodeIntList (z :: l))).getD []).headD 0 =
      encodeInt z := by simp [encodeIntList]
  have hin : evalCmd I Sbody hbody σ =
      PlotkinFlat.pure (((σ.extend (τ := .int) tmp 0).setVar hltmp (encodeInt z : ℤ)).setVar
        hly z) := by
    rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I htmp (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (hSh_spec I _ _ hgs), hhd,
      hSdec_spec I _ _ (State.getVar_setVar_self _ hltmp _), decodeInt_encodeInt]
  have hrest : State.restrictEq hbody.exists_append
      (((σ.extend (τ := .int) tmp 0).setVar hltmp (encodeInt z : ℤ)).setVar hly z) =
      σ.setVar hy z := by
    rw [State.restrictEq_setVar_left _ hy, State.restrictEq_setVar_right _ hltmp htmp,
      State.restrictEq_extend]
  exact (evalCmd_scope_pure I (h := .ite (.kleeneLit .tt) hbody (.skip Γ)) hin).trans
    (by rw [hrest])

/-- `ERC` command taking the tail of an encoded integer sequence `s`. -/
theorem exists_erc_cmd_tailSeq {sig : ExtSig} (Γ : Ctx) {s y : Var}
    (hs : Γ.lookup s = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (l : List ℤ),
        σ.getVar hs = (encodeIntList l : ℤ) →
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy (encodeIntList l.tail : ℤ)) := by
  have hf : Computable (fun n : ℕ ↦
      Encodable.encode ((Encodable.decode (α := List ℕ) n).getD []).tail) :=
    Computable.encode.comp ((Primrec.list_tail.to_comp).comp computable_decodeNatList)
  obtain ⟨S, hS, hspec⟩ := exists_erc_cmd_of_computable (sig := sig) hf Γ hs hy
  refine ⟨S, hS, fun I σ l hl ↦ ?_⟩
  rw [hspec I σ (encodeIntList l) hl]
  congr 2
  simp [encodeIntList, List.map_tail]

/-- `ERC` command computing the length of an encoded integer sequence `s`. -/
theorem exists_erc_cmd_lengthSeq {sig : ExtSig} (Γ : Ctx) {s y : Var}
    (hs : Γ.lookup s = some .int) (hy : Γ.lookup y = some .int) :
    ∃ (S : Cmd sig) (hS : CmdWellFormed Γ S Γ),
      ∀ (I : ExtInterp sig) (σ : State Γ) (l : List ℤ),
        σ.getVar hs = (encodeIntList l : ℤ) →
        evalCmd I S hS σ = PlotkinFlat.pure (σ.setVar hy (l.length : ℤ)) := by
  have hf : Computable (fun n : ℕ ↦ ((Encodable.decode (α := List ℕ) n).getD []).length) :=
    Computable.list_length.comp computable_decodeNatList
  obtain ⟨S, hS, hspec⟩ := exists_erc_cmd_of_computable (sig := sig) hf Γ hs hy
  refine ⟨S, hS, fun I σ l hl ↦ ?_⟩
  rw [hspec I σ (encodeIntList l) hl]
  congr 2
  simp [encodeIntList]

end Papers.arxiv_1608_05787
