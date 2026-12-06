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

public import Papers.arxiv_1608_05787.TupleCoordGen

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Completeness of `ERC₀` (`Section 5.3`, Theorem 5.3)

Formalizes **Theorem 5.3** (`t:Complete`, `lmcs_final.tex` lines 2250–2377) for arbitrary mixed
input tuples `ts : List InputTy` (integers, reals, and fixed-length real arrays), following
Figure `fig:completemachine` directly:

- **Theorem 5.3, Part (1)** (`exists_realProg_realizes_of_isComputablePartial`): every computable
  partial real function on `TupleVal (inputs.map Prod.snd)` is realizable by a well-typed `ERC₀`
  real program.
- **Theorem 5.3, Part (2)** (`exists_intProg_realizes_of_isComputableMulti`,
  `exists_intProg_realizes_liftPartialMulti`): every canonical computable partial integer
  multi-valued function on `TupleVal (inputs.map Prod.snd)` is realizable by a well-typed `ERC₀`
  integer program.
-/

@[expose] public section

open Computability Weihrauch
open scoped Topology

namespace Papers.arxiv_1608_05787

/-! ### 1. Shared Simulation Loop Body for Figure `fig:completemachine` -/

section CompletenessLoop

/-- Core simulation loop invariant over an abstract context `Γ` with 5 distinct scratch integer
variables `vw, vn, vt, vy', vell`. -/
private def simLoopInv {ts : List InputTy} {Γ : Ctx} (barTau : List ℤ → List ℤ)
    (xs : Fin ts.length → Var) (hxs : ∀ i, Γ.lookup (xs i) = some ts[i].toTy)
    {vw vn vy' vell : Var} (hlw : Γ.lookup vw = some .int) (hln : Γ.lookup vn = some .int)
    (hly' : Γ.lookup vy' = some .int) (hlell : Γ.lookup vell = some .int)
    (args : TupleVal ts) (δ : State Γ) : Prop :=
  ∃ w : List ℕ,
    readTuple xs hxs δ = args ∧
    δ.getVar hlw = (Encodable.encode w : ℤ) ∧
    δ.getVar hln = (w.length : ℤ) ∧
    (∀ k (hk : k < w.length), tupleCoordPred ts args k w[k]) ∧
    (w = [] → δ.getVar hlell = 0) ∧
    (w ≠ [] →
      δ.getVar hly' = (Encodable.encode ((barTau (w.map decodeInt)).map encodeInt) : ℤ) ∧
      δ.getVar hlell = ((barTau (w.map decodeInt)).length : ℤ))

/-- Constructs the shared simulation loop body `sLoop` of Figure `fig:completemachine` in an
abstract context `Γ`, avoiding deep context unfolding during verification. -/
private theorem exists_simLoop_body {ts : List InputTy} {Γ : Ctx}
    {barTau : List ℤ → List ℤ} (hbt_comp : Computable barTau)
    (xs : Fin ts.length → Var) (hxs : ∀ i, Γ.lookup (xs i) = some ts[i].toTy)
    {vw vn vt vy' vell : Var}
    (hlw : Γ.lookup vw = some .int) (hln : Γ.lookup vn = some .int)
    (hlt : Γ.lookup vt = some .int) (hly' : Γ.lookup vy' = some .int)
    (hlell : Γ.lookup vell = some .int)
    (hwn : vw ≠ vn) (hwt : vw ≠ vt) (hwy' : vw ≠ vy') (hwell : vw ≠ vell)
    (hnt : vn ≠ vt) (hny' : vn ≠ vy') (hnell : vn ≠ vell) (hy'ell : vy' ≠ vell)
    (hxw : ∀ i, xs i ≠ vw) (hxn : ∀ i, xs i ≠ vn) (hxt : ∀ i, xs i ≠ vt)
    (hxy' : ∀ i, xs i ≠ vy') (hxell : ∀ i, xs i ≠ vell) :
    ∃ (sLoop : Cmd ExtSig.empty) (hsLoop : CmdWellFormed Γ sLoop Γ),
      ∀ (args : TupleVal ts) (δ : State Γ),
        simLoopInv barTau xs hxs hlw hln hly' hlell args δ →
        Flat.bot ∉ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hsLoop.exists_append γ))
          (evalCmd ExtInterp.empty sLoop hsLoop δ) ∧
        ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hsLoop.exists_append γ))
          (evalCmd ExtInterp.empty sLoop hsLoop δ) →
          simLoopInv barTau xs hxs hlw hln hly' hlell args δ' ∧
          δ'.getVar hln = δ.getVar hln + 1 ∧
          ∀ {v : Var} {τ : Ty} (hv : Γ.lookup v = some τ),
            v ≠ vw → v ≠ vn → v ≠ vt → v ≠ vy' → v ≠ vell → δ'.getVar hv = δ.getVar hv := by
  obtain ⟨Sgen, hSgen, hSgen_spec⟩ := exists_genTupleCoordCmd ts Γ xs vn vt hxs hln hlt
  have hpair_wt : ∀ i : Fin 2, Γ.lookup ((![vw, vt] : Fin 2 → Var) i) = some .int := by
    intro i; fin_cases i
    · exact hlw
    · exact hlt
  obtain ⟨Sapp, hSapp, hSapp_spec⟩ :=
    exists_erc_cmd_of_computable_fin (sig := ExtSig.empty) computable_appendEndNatList Γ
      (xs := ![vw, vt]) hpair_wt hlw
  obtain ⟨Sbt, hSbt, hSbt_spec⟩ :=
    exists_erc_cmd_of_computable (sig := ExtSig.empty) (computable_barTauCode hbt_comp) Γ hlw hly'
  obtain ⟨Slen, hSlen, hSlen_spec⟩ :=
    exists_erc_cmd_of_computable (sig := ExtSig.empty) computable_lenNatList Γ hly' hlell
  let sTail : Cmd ExtSig.empty :=
    .seq Sapp <| .seq (.assign vn (.binOp .add (.var vn) (.intLit 1))) <| .seq Sbt Slen
  have hsTail : CmdWellFormed Γ sTail Γ :=
    .seq hSapp <| .seq (.assign (.binOp .addInt (.var hln) (.intLit 1)) hln) <| .seq hSbt hSlen
  let sLoop : Cmd ExtSig.empty := .seq Sgen sTail
  have hsLoop : CmdWellFormed Γ sLoop Γ := .seq hSgen hsTail
  refine ⟨sLoop, hsLoop, fun args δ ⟨w, hargs', hw', hn', hcoord', _, _⟩ ↦ ?_⟩
  have hgen := hSgen_spec δ w.length hn'
  have htail_step : ∀ c : ℕ, tupleCoordPred ts args w.length c →
      let w' := w ++ [c]
      ∃ δ', evalCmd ExtInterp.empty sTail hsTail (δ.setVar hlt (c : ℤ)) = PlotkinFlat.pure δ' ∧
            simLoopInv barTau xs hxs hlw hln hly' hlell args δ' ∧
            δ'.getVar hln = δ.getVar hln + 1 ∧
            ∀ {v : Var} {τ : Ty} (hv : Γ.lookup v = some τ),
              v ≠ vw → v ≠ vn → v ≠ vt → v ≠ vy' → v ≠ vell → δ'.getVar hv = δ.getVar hv := by
    intro c hc w'
    have hwt_ok : ∀ i : Fin 2,
        (δ.setVar hlt (c : ℤ)).getVar (hpair_wt i) =
          ((![Encodable.encode w, c] : Fin 2 → ℕ) i : ℤ) := by
      intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [State.getVar_setVar_ne _ hlt hlw hwt.symm, hw']
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact State.getVar_setVar_self _ hlt _
    have he_app := hSapp_spec ExtInterp.empty (δ.setVar hlt (c : ℤ)) ![Encodable.encode w, c] hwt_ok
    have happ_val : Encodable.encode (decodeNatList (Encodable.encode w) ++ [c]) =
        Encodable.encode w' := by simp [decodeNatList_def, w']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at he_app
    rw [happ_val] at he_app
    let δ1 : State Γ := (δ.setVar hlt (c : ℤ)).setVar hlw (Encodable.encode w' : ℤ)
    have hgn1 : δ1.getVar hln = (w.length : ℤ) := by
      dsimp only [δ1]
      rw [State.getVar_setVar_ne _ hlw hln hwn, State.getVar_setVar_ne _ hlt hln hnt.symm, hn']
    let δ2 : State Γ := δ1.setVar hln (w'.length : ℤ)
    have he_inc : evalCmd ExtInterp.empty (.assign vn (.binOp .add (.var vn) (.intLit 1)))
        (.assign (.binOp .addInt (.var hln) (.intLit 1)) hln) δ1 = PlotkinFlat.pure δ2 := by
      have h := evalCmd_assign_pure ExtInterp.empty hln
        (evalTerm_add_int ExtInterp.empty (.var hln) (.intLit 1)
          (evalTerm_var ExtInterp.empty hln δ1) (evalTerm_intLit ExtInterp.empty 1 δ1))
      have hlen_w' : (w.length : ℤ) + 1 = (w'.length : ℤ) := by simp [w']
      rwa [hgn1, hlen_w'] at h
    have hgw2 : δ2.getVar hlw = (Encodable.encode w' : ℤ) := by
      dsimp only [δ2, δ1]
      rw [State.getVar_setVar_ne _ hln hlw hwn.symm, State.getVar_setVar_self]
    have he_bt := hSbt_spec ExtInterp.empty δ2 (Encodable.encode w') hgw2
    have hbt_val : Encodable.encode ((barTau ((decodeNatList (Encodable.encode w')).map
        decodeInt)).map encodeInt) =
        Encodable.encode ((barTau (w'.map decodeInt)).map encodeInt) := by
      simp [decodeNatList_def]
    rw [hbt_val] at he_bt
    let δ3 : State Γ := δ2.setVar hly'
      (Encodable.encode ((barTau (w'.map decodeInt)).map encodeInt) : ℤ)
    have he_len := hSlen_spec ExtInterp.empty δ3
      (Encodable.encode ((barTau (w'.map decodeInt)).map encodeInt))
      (State.getVar_setVar_self _ hly' _)
    have hlen_bt : (decodeNatList (Encodable.encode ((barTau (w'.map decodeInt)).map
        encodeInt))).length = (barTau (w'.map decodeInt)).length := by
      simp [decodeNatList_def]
    rw [hlen_bt] at he_len
    let δ4 : State Γ := δ3.setVar hlell ((barTau (w'.map decodeInt)).length : ℤ)
    have h4args : readTuple xs hxs δ4 = args := by
      dsimp only [δ4, δ3, δ2, δ1]
      rw [readTuple_setVar_ne _ hlell _ _ _ (fun i ↦ (hxell i).symm),
        readTuple_setVar_ne _ hly' _ _ _ (fun i ↦ (hxy' i).symm),
        readTuple_setVar_ne _ hln _ _ _ (fun i ↦ (hxn i).symm),
        readTuple_setVar_ne _ hlw _ _ _ (fun i ↦ (hxw i).symm),
        readTuple_setVar_ne _ hlt _ _ _ (fun i ↦ (hxt i).symm), hargs']
    have h4w : δ4.getVar hlw = (Encodable.encode w' : ℤ) := by
      dsimp only [δ4, δ3]
      rw [State.getVar_setVar_ne _ hlell hlw hwell.symm,
        State.getVar_setVar_ne _ hly' hlw hwy'.symm, hgw2]
    have h4n : δ4.getVar hln = (w'.length : ℤ) := by
      dsimp only [δ4, δ3, δ2]
      rw [State.getVar_setVar_ne _ hlell hln hnell.symm,
        State.getVar_setVar_ne _ hly' hln hny'.symm, State.getVar_setVar_self]
    have h4y' : δ4.getVar hly' =
        (Encodable.encode ((barTau (w'.map decodeInt)).map encodeInt) : ℤ) := by
      dsimp only [δ4, δ3]
      rw [State.getVar_setVar_ne _ hlell hly' hy'ell.symm, State.getVar_setVar_self]
    have h4ell : δ4.getVar hlell = ((barTau (w'.map decodeInt)).length : ℤ) :=
      State.getVar_setVar_self _ hlell _
    refine ⟨δ4, (evalCmd_seq_pure ExtInterp.empty he_app).trans <|
      (evalCmd_seq_pure ExtInterp.empty he_inc).trans <|
      (evalCmd_seq_pure ExtInterp.empty he_bt).trans he_len, ?_, ?_, ?_⟩
    · refine ⟨w', h4args, h4w, h4n, fun k hk ↦ ?_,
        fun hnil ↦ by simp [w'] at hnil, fun _ ↦ ⟨h4y', h4ell⟩⟩
      by_cases hltw : k < w.length
      · rw [List.getElem_append_left hltw]; exact hcoord' k hltw
      · have hkeq : k = w.length := by simp [w'] at hk; omega
        subst hkeq; simpa [w'] using hc
    · rw [h4n, hn']; simp [w']
    · intro v τ hv hvw' hvn' hvt' hvy'' hvell'
      dsimp only [δ4, δ3, δ2, δ1]
      rw [State.getVar_setVar_ne _ hlell hv hvell'.symm,
        State.getVar_setVar_ne _ hly' hv hvy''.symm,
        State.getVar_setVar_ne _ hln hv hvn'.symm,
        State.getVar_setVar_ne _ hlw hv hvw'.symm,
        State.getVar_setVar_ne _ hlt hv hvt'.symm]
  rw [evalCmd_seq ExtInterp.empty hSgen hsTail δ]
  refine ⟨?_, fun δ' hδ' ↦ ?_⟩
  · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
    refine ⟨?_, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
    rw [PlotkinFlat.bot_mem_ext_iff]; push Not
    refine ⟨hgen.1, fun γ hγ ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := hgen.2 γ hγ
    rw [hargs'] at hc
    obtain ⟨δ', hδ'eq, _, _, _⟩ := htail_step c hc
    rw [hδ'eq]; simp [PlotkinFlat.mem_pure_iff]
  · rw [PlotkinFlat.val_mem_ext_iff] at hδ'
    rcases hδ' with ⟨γ2, hγ2, hδ'eq⟩
    rw [State.restrictEq_refl, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hδ'eq
    subst hδ'eq
    rw [PlotkinFlat.val_mem_ext_iff] at hγ2
    rcases hγ2 with ⟨γ1, hγ1, hγ2eq⟩
    obtain ⟨c, hc, rfl⟩ := hgen.2 γ1 hγ1
    rw [hargs'] at hc
    obtain ⟨δ'', hδ''eq, hinv'', hinc'', hpres''⟩ := htail_step c hc
    rw [hδ''eq, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hγ2eq
    subst hγ2eq
    exact ⟨hinv'', hinc'', hpres''⟩

private lemma barTau_len_ge_of_bound {ts : List InputTy} {args : TupleVal ts}
    {barTau : List ℤ → List ℤ} (hbt_mono : IsPrefixMonotone barTau)
    {L N₀ : ℕ}
    (hN₀ : ∀ p : ℕ → ℕ, args ∈ tupleRep ts p → L ≤ (barTau (prefixWord (intStream p) N₀)).length)
    {w : List ℕ} (hcoord : ∀ k (hk : k < w.length), tupleCoordPred ts args k w[k])
    (hge : N₀ ≤ w.length) : L ≤ (barTau (w.map decodeInt)).length := by
  obtain ⟨q, hq_mem, hq_pref⟩ := exists_name_extending_prefix hcoord
  have hNle := hN₀ q hq_mem
  have hpref_sub : prefixWord (intStream q) N₀ <+: w.map decodeInt := by
    have hmap : prefixWord (intStream q) w.length = w.map decodeInt := by
      rw [← hq_pref]; refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [← hmap]; exact prefixWord_isPrefix_iff.mpr hge
  exact le_trans hNle (isPrefixMonotone_iff.mp hbt_mono hpref_sub).length_le

private lemma barTau_getElem_eq_of_conv {barTau : List ℤ → List ℤ}
    {q r : ℕ → ℕ}
    (hconv : (∀ m n, m ≤ n → barTau (prefixWord (intStream q) m) <+:
        barTau (prefixWord (intStream q) n)) ∧
      ∀ k, ∃ m, (barTau (prefixWord (intStream q) m))[k]? = some (intStream r k))
    {w : List ℕ} (hq_pref : prefixWord q w.length = w)
    {idx : ℕ} (hidx : idx < (barTau (w.map decodeInt)).length) :
    (barTau (w.map decodeInt))[idx]'hidx = intStream r idx := by
  obtain ⟨m, hm⟩ := hconv.2 idx
  have hmap_w : prefixWord (intStream q) w.length = w.map decodeInt := by
    rw [← hq_pref]; refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rcases le_total w.length m with hwm | hmw
  · rcases hconv.1 w.length m hwm with ⟨t, ht⟩
    rw [hmap_w] at ht
    have hget : (barTau (prefixWord (intStream q) m))[idx]? =
        some ((barTau (w.map decodeInt))[idx]'hidx) := by
      rw [← ht, List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
    exact Option.some.inj (hget.symm.trans hm)
  · rcases hconv.1 m w.length hmw with ⟨t, ht⟩
    rw [hmap_w] at ht
    have hlt_m : idx < (barTau (prefixWord (intStream q) m)).length := by
      by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hm; cases hm
    have hget : (barTau (w.map decodeInt))[idx]? = some (intStream r idx) := by
      rw [← ht, List.getElem?_append_left hlt_m, hm]
    exact Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hget)

end CompletenessLoop

/-! ### 2. Theorem 5.3, Part (1): Backward Completeness for Real Programs -/

/-- **Theorem 5.3, Part (1)** (`t:Complete`, `lmcs_final.tex` lines 2257, 2279–2374):
every computable partial real function `f : TupleVal (inputs.map Prod.snd) → Flat ℝ` is realizable
by a well-typed real program in `ERC₀`. -/
theorem exists_realProg_realizes_of_isComputablePartial
    (precVar : Var) (inputs : List (Var × InputTy))
    (hnd : Ctx.NoDup ((precVar, Ty.int) :: inputCtx inputs))
    {f : TupleVal (inputs.map Prod.snd) → Flat ℝ}
    (hf : IsComputablePartial (tupleRep (inputs.map Prod.snd)) realRep f) :
    ∃ (body : Cmd ExtSig.empty) (ret : Term ExtSig.empty)
      (hP : RealProgram.WellTyped ⟨precVar, inputs, body, ret⟩),
      RealProgram.Realizes ExtInterp.empty ⟨precVar, inputs, body, ret⟩ hP f := by
  obtain ⟨F, hF, hreal⟩ := hf
  obtain ⟨barTau, hbt_comp, hbt_mono, hbt_conv⟩ := exists_slice_of_isType2Computable hF
  let ts := inputs.map Prod.snd
  let Γ0 : Ctx := (precVar, Ty.int) :: inputCtx inputs
  let vw := freshVar Γ0 0; let vn := freshVar Γ0 1; let vt := freshVar Γ0 2
  let vy' := freshVar Γ0 3; let vell := freshVar Γ0 4
  let vy'' := freshVar Γ0 5; let vy := freshVar Γ0 6
  let Γ1 := Γ0 ++ [(vw, Ty.int)]; let Γ2 := Γ1 ++ [(vn, Ty.int)]
  let Γ3 := Γ2 ++ [(vt, Ty.int)]; let Γ4 := Γ3 ++ [(vy', Ty.int)]
  let Γ5 := Γ4 ++ [(vell, Ty.int)]; let Γ6 := Γ5 ++ [(vy'', Ty.int)]
  let Γ7 := Γ6 ++ [(vy, Ty.real)]
  have hvw : vw ∉ Γ0.dom := freshVar_notMem_dom Γ0 0
  have hvn : vn ∉ Γ1.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ0 1) (freshVar_ne_of_ne Γ0 (by decide))
  have hvt : vt ∉ Γ2.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ0 2)
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide))
  have hvy' : vy' ∉ Γ3.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ0 3)
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))
  have hvell : vell ∉ Γ4.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat
      (freshVar_notMem_dom Γ0 4) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))
  have hvy'' : vy'' ∉ Γ5.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat
      (freshVar_notMem_dom Γ0 5) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide))
  have hvy : vy ∉ Γ6.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat
      (notMem_dom_concat (freshVar_notMem_dom Γ0 6) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))
  have hlp0 : Γ0.lookup precVar = some .int := by simp [Γ0, Ctx.lookup_cons]
  have hlp1 := Ctx.lookup_append_left (Δ := [(vw, .int)]) hlp0
  have hlp2 := Ctx.lookup_append_left (Δ := [(vn, .int)]) hlp1
  have hlp3 := Ctx.lookup_append_left (Δ := [(vt, .int)]) hlp2
  have hlp4 := Ctx.lookup_append_left (Δ := [(vy', .int)]) hlp3
  have hlp5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hlp4
  have hlp6 := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hlp5
  have hlp : Γ7.lookup precVar = some .int := Ctx.lookup_append_left (Δ := [(vy, .real)]) hlp6
  have hlw1 := Ctx.lookup_concat_self (τ := Ty.int) hvw
  have hlw2 := Ctx.lookup_append_left (Δ := [(vn, .int)]) hlw1
  have hlw3 := Ctx.lookup_append_left (Δ := [(vt, .int)]) hlw2
  have hlw4 := Ctx.lookup_append_left (Δ := [(vy', .int)]) hlw3
  have hlw5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hlw4
  have hlw6 := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hlw5
  have hlw : Γ7.lookup vw = some .int := Ctx.lookup_append_left (Δ := [(vy, .real)]) hlw6
  have hln2 := Ctx.lookup_concat_self (τ := Ty.int) hvn
  have hln3 := Ctx.lookup_append_left (Δ := [(vt, .int)]) hln2
  have hln4 := Ctx.lookup_append_left (Δ := [(vy', .int)]) hln3
  have hln5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hln4
  have hln6 := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hln5
  have hln : Γ7.lookup vn = some .int := Ctx.lookup_append_left (Δ := [(vy, .real)]) hln6
  have hlt3 := Ctx.lookup_concat_self (τ := Ty.int) hvt
  have hlt4 := Ctx.lookup_append_left (Δ := [(vy', .int)]) hlt3
  have hlt5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hlt4
  have hlt6 := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hlt5
  have hlt : Γ7.lookup vt = some .int := Ctx.lookup_append_left (Δ := [(vy, .real)]) hlt6
  have hly'4 := Ctx.lookup_concat_self (τ := Ty.int) hvy'
  have hly'5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hly'4
  have hly'6 := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hly'5
  have hly' : Γ7.lookup vy' = some .int := Ctx.lookup_append_left (Δ := [(vy, .real)]) hly'6
  have hlell5 := Ctx.lookup_concat_self (τ := Ty.int) hvell
  have hlell6 := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hlell5
  have hlell : Γ7.lookup vell = some .int := Ctx.lookup_append_left (Δ := [(vy, .real)]) hlell6
  have hly'' : Γ7.lookup vy'' = some .int :=
    Ctx.lookup_append_left (Δ := [(vy, .real)]) (Ctx.lookup_concat_self hvy'')
  have hly : Γ7.lookup vy = some .real := Ctx.lookup_concat_self hvy
  let xs : Fin ts.length → Var := fun i ↦ (inputs[i.val]'(by simpa [ts] using i.isLt)).1
  have hxs0 : ∀ i : Fin ts.length, Γ0.lookup (xs i) = some ts[i].toTy := fun i ↦ by
    let j : Fin Γ0.length := ⟨i.val + 1, by
      have hi : i.val < inputs.length := by simpa [ts] using i.isLt
      simp only [Γ0, inputCtx_def, List.length_cons, List.length_map]; omega⟩
    have hlu := Ctx.lookup_eq_some_of_indexOf (Ctx.indexOf_getElem_of_noDup hnd j)
    simpa [Γ0, inputCtx_def, xs, ts, j] using hlu
  have hxs1 : ∀ i, Γ1.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vw, .int)]) (hxs0 i)
  have hxs2 : ∀ i, Γ2.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vn, .int)]) (hxs1 i)
  have hxs3 : ∀ i, Γ3.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vt, .int)]) (hxs2 i)
  have hxs4 : ∀ i, Γ4.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vy', .int)]) (hxs3 i)
  have hxs5 : ∀ i, Γ5.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vell, .int)]) (hxs4 i)
  have hxs6 : ∀ i, Γ6.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vy'', .int)]) (hxs5 i)
  have hxs7 : ∀ i : Fin ts.length, Γ7.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vy, .real)]) (hxs6 i)
  obtain ⟨sLoop, hsLoop, hsLoop_spec⟩ := exists_simLoop_body hbt_comp xs hxs7
    hlw hln hlt hly' hlell
    (freshVar_ne_of_ne Γ0 (by decide)) (freshVar_ne_of_ne Γ0 (by decide))
    (freshVar_ne_of_ne Γ0 (by decide)) (freshVar_ne_of_ne Γ0 (by decide))
    (freshVar_ne_of_ne Γ0 (by decide)) (freshVar_ne_of_ne Γ0 (by decide))
    (freshVar_ne_of_ne Γ0 (by decide)) (freshVar_ne_of_ne Γ0 (by decide))
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 0).symm)
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 1).symm)
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 2).symm)
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 3).symm)
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 4).symm)
  obtain ⟨Slast, hSlast, hSlast_spec⟩ :=
    exists_erc_cmd_of_computable (sig := ExtSig.empty) computable_lastNatList Γ7 hly' hly''
  obtain ⟨Sdec, hSdec, hSdec_spec⟩ := exists_erc_cmd_natToInt (sig := ExtSig.empty) Γ7 hly'' hly''
  let bLoop : Term ExtSig.empty :=
    .binOp .klor (.binOp .intLe (.var vell) (.unOp .neg (.var precVar)))
      (.binOp .intLe (.var vell) (.intLit 0))
  have hbLoop : HasType Γ7 bLoop .kleene :=
    .binOp .klor (.binOp .intLe (.var hlell) (.unOp .negInt (.var hlp)))
      (.binOp .intLe (.var hlell) (.intLit 0))
  let sPost : Cmd ExtSig.empty := .seq Slast <| .seq Sdec (intToRealCmd Γ7 vy vy'')
  have hsPost : CmdWellFormed Γ7 sPost Γ7 :=
    .seq hSlast <| .seq hSdec (intToRealCmd_wellFormed hly hly'')
  let body : Cmd ExtSig.empty :=
    .seq (.letDecl vw .int (.intLit (Encodable.encode ([] : List ℕ) : ℤ))) <|
    .seq (.letDecl vn .int (.intLit 0)) <|
    .seq (.letDecl vt .int (.intLit 0)) <|
    .seq (.letDecl vy' .int (.intLit (Encodable.encode ([] : List ℕ) : ℤ))) <|
    .seq (.letDecl vell .int (.intLit 0)) <|
    .seq (.letDecl vy'' .int (.intLit 0)) <|
    .seq (.letDecl vy .real (Term.intReal 0)) <|
    .seq (.whileLoop bLoop sLoop) sPost
  let ret : Term ExtSig.empty :=
    .binOp .realMul (.var vy) (.unOp .prec (.unOp .neg ((Term.var vell).sub (.intLit 1))))
  have hbody : CmdWellFormed Γ0 body Γ7 :=
    .seq (.letDecl hvw (.intLit _)) <| .seq (.letDecl hvn (.intLit 0)) <|
    .seq (.letDecl hvt (.intLit 0)) <| .seq (.letDecl hvy' (.intLit _)) <|
    .seq (.letDecl hvell (.intLit 0)) <| .seq (.letDecl hvy'' (.intLit 0)) <|
    .seq (.letDecl hvy (HasType.intReal _ 0)) <|
    .seq (.whileLoop hbLoop hsLoop) hsPost
  have hret : HasType Γ7 ret .real :=
    .binOp .realMul (.var hly) (.unOp .prec (.unOp .negInt (HasType.sub_int (.var hlell)
      (.intLit 1))))
  let P : RealProgram ExtSig.empty := ⟨precVar, inputs, body, ret⟩
  have hP : P.WellTyped := ⟨hnd, Γ7, hbody, hret⟩
  refine ⟨body, ret, hP, fun args ↦ ?_⟩
  cases hfx : f args with
  | bot => exact bot_le
  | val y =>
    refine le_of_eq (Eq.symm (denoteRealProg_eq_val_of_step ExtInterp.empty P hP args y fun p ↦ ?_))
    rw [evalRealProgStep_eq ExtInterp.empty P hP hbody hret (p, args)]
    let L : ℕ := max 1 ((-p + 1).toNat)
    have hreach : ∀ q : ℕ → ℕ, args ∈ tupleRep ts q →
        ∃ m : ℕ, L ≤ (barTau (prefixWord (intStream q) m)).length := fun q hq ↦ by
      obtain ⟨r, hrF, _⟩ := hreal hq hfx
      obtain ⟨m, hm⟩ := (hbt_conv hrF).2 (L - 1)
      refine ⟨m, ?_⟩
      have hlt' : L - 1 < (barTau (prefixWord (intStream q) m)).length := by
        by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hm; cases hm
      omega
    obtain ⟨N₀, hN₀⟩ := exists_uniform_slice_bound args hbt_mono L hreach
    let σ0 : State Γ0 := stateOfPrecTuple precVar inputs (p, args)
    have hgp0 : σ0.getVar hlp0 = p := by
      have hi : Γ0.indexOf precVar = some ⟨0, by simp [Γ0]⟩ := by simp [Γ0, Ctx.indexOf_cons]
      rw [State.getVar_eq_at σ0 hlp0 hi rfl]; rfl
    let σ1 : State Γ1 := σ0.extend (τ := Ty.int) vw (Encodable.encode ([] : List ℕ) : ℤ)
    let σ2 : State Γ2 := σ1.extend (τ := Ty.int) vn 0
    let σ3 : State Γ3 := σ2.extend (τ := Ty.int) vt 0
    let σ4 : State Γ4 := σ3.extend (τ := Ty.int) vy' (Encodable.encode ([] : List ℕ) : ℤ)
    let σ5 : State Γ5 := σ4.extend (τ := Ty.int) vell 0
    let σ6 : State Γ6 := σ5.extend (τ := Ty.int) vy'' 0
    let δ0 : State Γ7 := σ6.extend (τ := Ty.real) vy 0
    have hpref : evalCmd ExtInterp.empty body hbody σ0 =
        evalCmd ExtInterp.empty (.seq (.whileLoop bLoop sLoop) sPost)
          (.seq (.whileLoop hbLoop hsLoop) hsPost) δ0 :=
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvw
          (evalTerm_intLit ExtInterp.empty _ σ0))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvn
          (evalTerm_intLit ExtInterp.empty 0 σ1))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvt
          (evalTerm_intLit ExtInterp.empty 0 σ2))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvy'
          (evalTerm_intLit ExtInterp.empty _ σ3))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvell
          (evalTerm_intLit ExtInterp.empty 0 σ4))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvy''
          (evalTerm_intLit ExtInterp.empty 0 σ5))).trans <|
      evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvy
          (by simpa using evalTerm_intReal ExtInterp.empty 0 σ6))
    rw [hpref]
    let Inv : State Γ7 → Prop := fun δ ↦
      δ.getVar hlp = p ∧ simLoopInv barTau xs hxs7 hlw hln hly' hlell args δ
    let μ : State Γ7 → ℕ := fun δ ↦ (N₀ + 1) - (δ.getVar hln : ℤ).toNat
    have hb_ev : ∀ δ : State Γ7, evalTerm ExtInterp.empty bLoop hbLoop δ =
        PlotkinFlat.pure (Kleene.klor (intLeK (δ.getVar hlell) (-(δ.getVar hlp)))
          (intLeK (δ.getVar hlell) 0)) := fun δ ↦
      evalTerm_klor ExtInterp.empty
        (.binOp .intLe (.var hlell) (.unOp .negInt (.var hlp)))
        (.binOp .intLe (.var hlell) (.intLit 0))
        (evalTerm_intLe ExtInterp.empty (.var hlell) (.unOp .negInt (.var hlp))
          (evalTerm_var ExtInterp.empty hlell δ)
          (evalTerm_neg_int ExtInterp.empty (.var hlp) (evalTerm_var ExtInterp.empty hlp δ)))
        (evalTerm_intLe ExtInterp.empty (.var hlell) (.intLit 0)
          (evalTerm_var ExtInterp.empty hlell δ) (evalTerm_intLit ExtInterp.empty 0 δ))
    have hguard : ∀ δ, Inv δ →
        Flat.bot ∉ evalTerm ExtInterp.empty bLoop hbLoop δ ∧
        Flat.val .uu ∉ evalTerm ExtInterp.empty bLoop hbLoop δ := by
      intro δ _
      rw [hb_ev δ]
      by_cases h1 : (δ.getVar hlell : ℤ) ≤ -(δ.getVar hlp : ℤ) <;>
        by_cases h2 : (δ.getVar hlell : ℤ) ≤ 0 <;>
        simp [intLeK_def, Kleene.klor_tt_right,
          h1, h2, PlotkinFlat.mem_pure_iff]
    have hstep : ∀ δ, Inv δ → Flat.val .tt ∈ evalTerm ExtInterp.empty bLoop hbLoop δ →
        Flat.bot ∉ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hsLoop.exists_append γ))
          (evalCmd ExtInterp.empty sLoop hsLoop δ) ∧
        ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hsLoop.exists_append γ))
          (evalCmd ExtInterp.empty sLoop hsLoop δ) → Inv δ' ∧ μ δ' < μ δ := by
      intro δ ⟨hp', hsim⟩ htt
      obtain ⟨hnbot, hnext⟩ := hsLoop_spec args δ hsim
      refine ⟨hnbot, fun δ' hδ' ↦ ?_⟩
      obtain ⟨hsim', hinc, hpres⟩ := hnext δ' hδ'
      have hp'' : δ'.getVar hlp = p := by
        rw [hpres hlp (freshVar_ne_of_lookup hlp0 0).symm (freshVar_ne_of_lookup hlp0 1).symm
          (freshVar_ne_of_lookup hlp0 2).symm (freshVar_ne_of_lookup hlp0 3).symm
          (freshVar_ne_of_lookup hlp0 4).symm, hp']
      refine ⟨⟨hp'', hsim'⟩, ?_⟩
      obtain ⟨w, _, _, hn', hcoord', _, hne'⟩ := hsim
      rw [hb_ev δ, hp', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
      set ellz : ℤ := δ.getVar hlell
      have hell_small : ellz ≤ -p ∨ ellz ≤ 0 := by
        by_contra hboth; push Not at hboth
        have h1 : ¬ ellz ≤ -p := not_le.mpr hboth.1
        have h2 : ¬ ellz ≤ 0 := not_le.mpr hboth.2
        simp [intLeK_def, h1, h2] at htt
      have hlen_lt : w.length < N₀ + 1 := by
        by_contra hge; push Not at hge
        have hne_w : w ≠ [] := by intro h; rw [h] at hge; simp at hge
        have hbt_le := barTau_len_ge_of_bound hbt_mono hN₀ hcoord' (by omega)
        have hell_eq : ellz = ((barTau (w.map decodeInt)).length : ℤ) := (hne' hne_w).2
        dsimp only [L] at hbt_le
        omega
      dsimp only [μ]
      rw [hinc, hn']
      omega
    have hzero : ∀ δ, Inv δ → μ δ = 0 → Flat.val .tt ∉ evalTerm ExtInterp.empty bLoop hbLoop δ := by
      intro δ ⟨hp', ⟨w, _, _, hn', hcoord', _, hne'⟩⟩ hμ htt
      rw [hb_ev δ, hp', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
      dsimp only [μ] at hμ; rw [hn', Int.toNat_natCast] at hμ
      have hne_w : w ≠ [] := by intro h; rw [h] at hμ; simp at hμ
      have hbt_le := barTau_len_ge_of_bound hbt_mono hN₀ hcoord' (by omega)
      set ellz : ℤ := δ.getVar hlell
      have hell' : ellz = ((barTau (w.map decodeInt)).length : ℤ) := (hne' hne_w).2
      dsimp only [L] at hbt_le
      have h1 : ¬ ellz ≤ -p := by omega
      have h2 : ¬ ellz ≤ 0 := by omega
      simp [intLeK_def, h1, h2] at htt
    have hinv0 : Inv δ0 := by
      have h0p : δ0.getVar hlp = p :=
        (σ6.getVar_extend_left hlp6 _).trans <| (σ5.getVar_extend_left hlp5 _).trans <|
        (σ4.getVar_extend_left hlp4 _).trans <| (σ3.getVar_extend_left hlp3 _).trans <|
        (σ2.getVar_extend_left hlp2 _).trans <| (σ1.getVar_extend_left hlp1 _).trans <|
        (σ0.getVar_extend_left hlp0 _).trans hgp0
      have h0args : readTuple xs hxs7 δ0 = args :=
        (readTuple_extend (y := vy) (τ' := Ty.real) σ6 (0 : ℝ) xs hxs6).trans <|
        (readTuple_extend (y := vy'') (τ' := Ty.int) σ5 (0 : ℤ) xs hxs5).trans <|
        (readTuple_extend (y := vell) (τ' := Ty.int) σ4 (0 : ℤ) xs hxs4).trans <|
        (readTuple_extend (y := vy') (τ' := Ty.int) σ3 _ xs hxs3).trans <|
        (readTuple_extend (y := vt) (τ' := Ty.int) σ2 (0 : ℤ) xs hxs2).trans <|
        (readTuple_extend (y := vn) (τ' := Ty.int) σ1 (0 : ℤ) xs hxs1).trans <|
        (readTuple_extend (y := vw) (τ' := Ty.int) σ0 _ xs hxs0).trans <|
        readTuple_stateOfPrecTuple precVar inputs hnd p args
      have h0w : δ0.getVar hlw = (Encodable.encode ([] : List ℕ) : ℤ) :=
        (σ6.getVar_extend_left hlw6 _).trans <| (σ5.getVar_extend_left hlw5 _).trans <|
        (σ4.getVar_extend_left hlw4 _).trans <| (σ3.getVar_extend_left hlw3 _).trans <|
        (σ2.getVar_extend_left hlw2 _).trans <| (σ1.getVar_extend_left hlw1 _).trans <|
        σ0.getVar_extend_self hvw _
      have h0n : δ0.getVar hln = 0 :=
        (σ6.getVar_extend_left hln6 _).trans <| (σ5.getVar_extend_left hln5 _).trans <|
        (σ4.getVar_extend_left hln4 _).trans <| (σ3.getVar_extend_left hln3 _).trans <|
        (σ2.getVar_extend_left hln2 _).trans <| σ1.getVar_extend_self hvn _
      have h0ell : δ0.getVar hlell = 0 :=
        (σ6.getVar_extend_left hlell6 _).trans <| (σ5.getVar_extend_left hlell5 _).trans <|
        σ4.getVar_extend_self hvell _
      exact ⟨h0p, [], h0args, h0w, h0n, fun k hk ↦ by simp at hk, fun _ ↦ h0ell,
        fun h ↦ absurd rfl h⟩
    have hloop := whileLfp_terminating_invariant (evalTerm ExtInterp.empty bLoop hbLoop)
      (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hsLoop.exists_append γ))
        (evalCmd ExtInterp.empty sLoop hsLoop δ)) Inv μ hguard hstep hzero δ0 hinv0
    have hpost : ∀ δ, Flat.val δ ∈ evalCmd ExtInterp.empty (.whileLoop bLoop sLoop)
        (.whileLoop hbLoop hsLoop) δ0 →
        ∃ r : ℝ,
          PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret)
            (evalCmd ExtInterp.empty sPost hsPost δ) = PlotkinFlat.pure r ∧
          |r - y| ≤ (2 : ℝ) ^ p := by
      intro δ hδ
      rw [evalCmd_whileLoop ExtInterp.empty hbLoop hsLoop δ0] at hδ
      obtain ⟨⟨hp', ⟨w, _, _, _, hcoord', hnil', hne'⟩⟩, hff⟩ := hloop.2 δ hδ
      rw [hb_ev δ, hp', PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hff
      set ellz : ℤ := δ.getVar hlell
      have hgt_p : -p < ellz := by
        by_contra hle; push Not at hle
        by_cases h2 : ellz ≤ 0 <;> simp [intLeK_def, Kleene.klor_tt_right, hle, h2] at hff
      have hgt_0 : 0 < ellz := by
        by_contra hle; push Not at hle
        by_cases h1 : ellz ≤ -p <;> simp [intLeK_def, Kleene.klor_tt_right, h1, hle] at hff
      have hne_w : w ≠ [] := fun hw0 ↦ by have h0 : ellz = 0 := hnil' hw0; omega
      obtain ⟨hy'_eq, hell_eq⟩ := hne' hne_w
      let outL : List ℤ := barTau (w.map decodeInt)
      have hout_pos : 0 < outL.length := by have : ellz = (outL.length : ℤ) := hell_eq; omega
      let lastVal : ℤ := outL[outL.length - 1]'(by omega)
      have he_last := hSlast_spec ExtInterp.empty δ (Encodable.encode (outL.map encodeInt)) hy'_eq
      have hlast_nat : (decodeNatList (Encodable.encode (outL.map encodeInt))).reverse.headD 0 =
          encodeInt lastVal := by
        have h1 : decodeNatList (Encodable.encode (outL.map encodeInt)) = outL.map encodeInt := by
          simp [decodeNatList_def]
        rw [h1]
        have hlen_pos : 0 < (outL.map encodeInt).reverse.length := by simpa using hout_pos
        have h0 : ((outL.map encodeInt).reverse)[0]? = some (encodeInt lastVal) := by
          rw [List.getElem?_eq_getElem hlen_pos, List.getElem_reverse, List.getElem_map]
          congr 2; simp [lastVal]
        cases hrev : (outL.map encodeInt).reverse with
        | nil => simp [hrev] at hlen_pos
        | cons a as =>
          simp only [hrev, List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0
      rw [hlast_nat] at he_last
      have he_dec := hSdec_spec ExtInterp.empty (δ.setVar hly'' (encodeInt lastVal : ℤ))
        (encodeInt lastVal) (State.getVar_setVar_self _ hly'' _)
      rw [decodeInt_encodeInt] at he_dec
      let δf1 : State Γ7 := (δ.setVar hly'' (encodeInt lastVal : ℤ)).setVar hly'' lastVal
      have he_real := evalCmd_intToRealCmd ExtInterp.empty hly hly'' δf1
      have hgy''f : δf1.getVar hly'' = lastVal := State.getVar_setVar_self _ hly'' _
      rw [hgy''f] at he_real
      let δf : State Γ7 := δf1.setVar hly (lastVal : ℝ)
      have hell_f : δf.getVar hlell = (outL.length : ℤ) := by
        dsimp only [δf, δf1]
        rw [State.getVar_setVar_ne _ hly hlell (freshVar_ne_of_ne Γ0 (by decide)),
          State.getVar_setVar_ne _ hly'' hlell (freshVar_ne_of_ne Γ0 (by decide)),
          State.getVar_setVar_ne _ hly'' hlell (freshVar_ne_of_ne Γ0 (by decide))]
        exact hell_eq
      have hret_ev : evalTerm ExtInterp.empty ret hret δf =
          PlotkinFlat.pure ((lastVal : ℝ) * (2 : ℝ) ^ (-((outL.length - 1 : ℕ) : ℤ))) := by
        have hv1 : evalTerm ExtInterp.empty (.var vy) (.var hly) δf =
            PlotkinFlat.pure (lastVal : ℝ) := by
          rw [evalTerm_var ExtInterp.empty hly δf, State.getVar_setVar_self]
        have hv2 := evalTerm_prec ExtInterp.empty
          (.unOp .negInt (HasType.sub_int (.var hlell) (.intLit 1)))
          (evalTerm_neg_int ExtInterp.empty (HasType.sub_int (.var hlell) (.intLit 1))
            (evalTerm_sub_int ExtInterp.empty (.var hlell) (.intLit 1)
              (evalTerm_var ExtInterp.empty hlell δf) (evalTerm_intLit ExtInterp.empty 1 δf)))
        rw [hell_f] at hv2
        have hmul := evalTerm_mul_real ExtInterp.empty (.var hly) _ hv1 hv2
        have hexp_eq : -((outL.length : ℤ) - 1) = -((outL.length - 1 : ℕ) : ℤ) := by omega
        simpa [ret, iota_def, hexp_eq] using hmul
      refine ⟨(lastVal : ℝ) * (2 : ℝ) ^ (-((outL.length - 1 : ℕ) : ℤ)), ?_, ?_⟩
      · rw [evalCmd_seq_pure ExtInterp.empty he_last, evalCmd_seq_pure ExtInterp.empty he_dec,
          he_real, PlotkinFlat.ext_pure, hret_ev]
      · obtain ⟨q, hq_mem, hq_pref⟩ := exists_name_extending_prefix hcoord'
        obtain ⟨r, hrF, hyr⟩ := hreal hq_mem hfx
        have hlast_eq : lastVal = intStream r (outL.length - 1) :=
          barTau_getElem_eq_of_conv (hbt_conv hrF) hq_pref (Nat.sub_lt hout_pos Nat.one_pos)
        have hdist := mem_realRep_iff.mp hyr (outL.length - 1)
        rw [← hlast_eq, abs_sub_comm] at hdist
        have hpow_le : (2 : ℝ) ^ (-((outL.length - 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ p :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by
            have hlt_p : -p < (outL.length : ℤ) := by
              have h1 : ellz = (outL.length : ℤ) := hell_eq; rw [← h1]; exact hgt_p
            have hsub : ((outL.length - 1 : ℕ) : ℤ) = (outL.length : ℤ) - 1 := by omega
            linarith)
        exact hdist.trans hpow_le
    rw [evalCmd_seq ExtInterp.empty (.whileLoop hbLoop hsLoop) hsPost δ0]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨?_, fun γ hγ ↦ ?_⟩
      · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        refine ⟨by rw [evalCmd_whileLoop ExtInterp.empty hbLoop hsLoop δ0]; exact hloop.1,
          fun δ hδ ↦ ?_⟩
        obtain ⟨r, hr_eq, _⟩ := hpost δ hδ
        intro hbot
        have hbot' : Flat.bot ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret)
            (evalCmd ExtInterp.empty sPost hsPost δ) :=
          PlotkinFlat.bot_mem_ext_iff.mpr (Or.inl hbot)
        rw [hr_eq] at hbot'; simp [PlotkinFlat.mem_pure_iff] at hbot'
      · rw [PlotkinFlat.val_mem_ext_iff] at hγ
        rcases hγ with ⟨δ, hδ, hγ'⟩
        obtain ⟨r, hr_eq, _⟩ := hpost δ hδ
        intro hbot
        have hbot' : Flat.bot ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret)
            (evalCmd ExtInterp.empty sPost hsPost δ) :=
          PlotkinFlat.bot_mem_ext_iff.mpr (Or.inr ⟨γ, hγ', hbot⟩)
        rw [hr_eq] at hbot'; simp [PlotkinFlat.mem_pure_iff] at hbot'
    · rw [PlotkinFlat.val_mem_ext_iff] at hr
      rcases hr with ⟨γ, hγ, hr'⟩
      rw [PlotkinFlat.val_mem_ext_iff] at hγ
      rcases hγ with ⟨δ, hδ, hγ'⟩
      obtain ⟨r₀, hr₀_eq, hdist⟩ := hpost δ hδ
      have hmem : Flat.val r ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret)
          (evalCmd ExtInterp.empty sPost hsPost δ) :=
        PlotkinFlat.val_mem_ext_iff.mpr ⟨γ, hγ', hr'⟩
      rw [hr₀_eq, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hmem
      rwa [hmem]

/-! ### 3. Theorem 5.3, Part (2): Backward Completeness for Integer Multi-Valued Programs -/

/-- Canonical lift of a set-valued function `f : X → Set ℤ` to `Set (Flat ℤ)` following the
`X_{⊥}` convention (`lmcs_final.tex` line 1934): `∅ ↦ {⊥}`, nonempty `S ↦ Flat.val '' S`. -/
def liftPartialMulti {X : Type*} (f : X → Set ℤ) (x : X) : Set (Flat ℤ) :=
  {a : Flat ℤ | (∃ z ∈ f x, a = Flat.val z) ∨ (f x = ∅ ∧ a = Flat.bot)}

theorem liftPartialMulti_bot_iff {X : Type*} (f : X → Set ℤ) (x : X) :
    Flat.bot ∈ liftPartialMulti f x → liftPartialMulti f x = {Flat.bot} := by
  rintro (⟨_, _, hc⟩ | ⟨he, _⟩)
  · cases hc
  · ext a; simp [liftPartialMulti, he]

/-- **Theorem 5.3, Part (2)** (`t:Complete`, `lmcs_final.tex` lines 2258, 2375–2376):
every canonical computable partial integer multi-valued function
`f : TupleVal (inputs.map Prod.snd) → Set (Flat ℤ)` (where `⊥ ∈ f x → f x = {⊥}`) is realizable
by a well-typed integer program in `ERC₀`. -/
theorem exists_intProg_realizes_of_isComputableMulti
    (inputs : List (Var × InputTy)) (hnd : (inputCtx inputs).NoDup)
    {f : TupleVal (inputs.map Prod.snd) → Set (Flat ℤ)}
    (hbot : ∀ x, Flat.bot ∈ f x → f x = {Flat.bot})
    (hf : IsComputableMulti (tupleRep (inputs.map Prod.snd)) intRep f) :
    ∃ (body : Cmd ExtSig.empty) (ret : Term ExtSig.empty)
      (hP : IntProgram.WellTyped ⟨inputs, body, ret⟩),
      IntProgram.Realizes ExtInterp.empty ⟨inputs, body, ret⟩ hP f := by
  obtain ⟨F, hF, hreal⟩ := hf
  obtain ⟨barTau, hbt_comp, hbt_mono, hbt_conv⟩ := exists_slice_of_isType2Computable hF
  let ts := inputs.map Prod.snd
  let Γ0 : Ctx := inputCtx inputs
  let vw := freshVar Γ0 0; let vn := freshVar Γ0 1; let vt := freshVar Γ0 2
  let vy' := freshVar Γ0 3; let vell := freshVar Γ0 4; let vy'' := freshVar Γ0 5
  let Γ1 := Γ0 ++ [(vw, Ty.int)]; let Γ2 := Γ1 ++ [(vn, Ty.int)]
  let Γ3 := Γ2 ++ [(vt, Ty.int)]; let Γ4 := Γ3 ++ [(vy', Ty.int)]
  let Γ5 := Γ4 ++ [(vell, Ty.int)]; let Γ6 := Γ5 ++ [(vy'', Ty.int)]
  have hvw : vw ∉ Γ0.dom := freshVar_notMem_dom Γ0 0
  have hvn : vn ∉ Γ1.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ0 1) (freshVar_ne_of_ne Γ0 (by decide))
  have hvt : vt ∉ Γ2.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ0 2)
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide))
  have hvy' : vy' ∉ Γ3.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ0 3)
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))
  have hvell : vell ∉ Γ4.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat
      (freshVar_notMem_dom Γ0 4) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))
  have hvy'' : vy'' ∉ Γ5.dom :=
    notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (notMem_dom_concat
      (freshVar_notMem_dom Γ0 5) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide)))
      (freshVar_ne_of_ne Γ0 (by decide))) (freshVar_ne_of_ne Γ0 (by decide))
  have hlw1 := Ctx.lookup_concat_self (τ := Ty.int) hvw
  have hlw2 := Ctx.lookup_append_left (Δ := [(vn, .int)]) hlw1
  have hlw3 := Ctx.lookup_append_left (Δ := [(vt, .int)]) hlw2
  have hlw4 := Ctx.lookup_append_left (Δ := [(vy', .int)]) hlw3
  have hlw5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hlw4
  have hlw : Γ6.lookup vw = some .int := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hlw5
  have hln2 := Ctx.lookup_concat_self (τ := Ty.int) hvn
  have hln3 := Ctx.lookup_append_left (Δ := [(vt, .int)]) hln2
  have hln4 := Ctx.lookup_append_left (Δ := [(vy', .int)]) hln3
  have hln5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hln4
  have hln : Γ6.lookup vn = some .int := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hln5
  have hlt3 := Ctx.lookup_concat_self (τ := Ty.int) hvt
  have hlt4 := Ctx.lookup_append_left (Δ := [(vy', .int)]) hlt3
  have hlt5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hlt4
  have hlt : Γ6.lookup vt = some .int := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hlt5
  have hly'4 := Ctx.lookup_concat_self (τ := Ty.int) hvy'
  have hly'5 := Ctx.lookup_append_left (Δ := [(vell, .int)]) hly'4
  have hly' : Γ6.lookup vy' = some .int := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hly'5
  have hlell5 := Ctx.lookup_concat_self (τ := Ty.int) hvell
  have hlell : Γ6.lookup vell = some .int := Ctx.lookup_append_left (Δ := [(vy'', .int)]) hlell5
  have hly'' : Γ6.lookup vy'' = some .int := Ctx.lookup_concat_self hvy''
  let xs : Fin ts.length → Var := fun i ↦ (inputs[i.val]'(by simpa [ts] using i.isLt)).1
  have hxs0 : ∀ i : Fin ts.length, Γ0.lookup (xs i) = some ts[i].toTy := fun i ↦ by
    let j : Fin Γ0.length := ⟨i.val, by
      have hi : i.val < inputs.length := by simpa [ts] using i.isLt
      simp only [Γ0, inputCtx_def, List.length_map]; exact hi⟩
    have hlu := Ctx.lookup_eq_some_of_indexOf (Ctx.indexOf_getElem_of_noDup hnd j)
    simpa [Γ0, inputCtx_def, xs, ts, j] using hlu
  have hxs1 : ∀ i, Γ1.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vw, .int)]) (hxs0 i)
  have hxs2 : ∀ i, Γ2.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vn, .int)]) (hxs1 i)
  have hxs3 : ∀ i, Γ3.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vt, .int)]) (hxs2 i)
  have hxs4 : ∀ i, Γ4.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vy', .int)]) (hxs3 i)
  have hxs5 : ∀ i, Γ5.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vell, .int)]) (hxs4 i)
  have hxs6 : ∀ i : Fin ts.length, Γ6.lookup (xs i) = some ts[i].toTy :=
    fun i ↦ Ctx.lookup_append_left (Δ := [(vy'', .int)]) (hxs5 i)
  obtain ⟨sLoop, hsLoop, hsLoop_spec⟩ := exists_simLoop_body hbt_comp xs hxs6
    hlw hln hlt hly' hlell
    (freshVar_ne_of_ne Γ0 (by decide)) (freshVar_ne_of_ne Γ0 (by decide))
    (freshVar_ne_of_ne Γ0 (by decide)) (freshVar_ne_of_ne Γ0 (by decide))
    (freshVar_ne_of_ne Γ0 (by decide)) (freshVar_ne_of_ne Γ0 (by decide))
    (freshVar_ne_of_ne Γ0 (by decide)) (freshVar_ne_of_ne Γ0 (by decide))
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 0).symm)
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 1).symm)
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 2).symm)
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 3).symm)
    (fun i ↦ (freshVar_ne_of_lookup (hxs0 i) 4).symm)
  obtain ⟨Shead, hShead, hShead_spec⟩ :=
    exists_erc_cmd_of_computable (sig := ExtSig.empty) computable_headNatList Γ6 hly' hly''
  obtain ⟨Sdec, hSdec, hSdec_spec⟩ := exists_erc_cmd_natToInt (sig := ExtSig.empty) Γ6 hly'' hly''
  let bLoop : Term ExtSig.empty := .binOp .intLe (.var vell) (.intLit 0)
  have hbLoop : HasType Γ6 bLoop .kleene := .binOp .intLe (.var hlell) (.intLit 0)
  let sPost : Cmd ExtSig.empty := .seq Shead Sdec
  have hsPost : CmdWellFormed Γ6 sPost Γ6 := .seq hShead hSdec
  let body : Cmd ExtSig.empty :=
    .seq (.letDecl vw .int (.intLit (Encodable.encode ([] : List ℕ) : ℤ))) <|
    .seq (.letDecl vn .int (.intLit 0)) <|
    .seq (.letDecl vt .int (.intLit 0)) <|
    .seq (.letDecl vy' .int (.intLit (Encodable.encode ([] : List ℕ) : ℤ))) <|
    .seq (.letDecl vell .int (.intLit 0)) <|
    .seq (.letDecl vy'' .int (.intLit 0)) <|
    .seq (.whileLoop bLoop sLoop) sPost
  let ret : Term ExtSig.empty := .var vy''
  have hbody : CmdWellFormed Γ0 body Γ6 :=
    .seq (.letDecl hvw (.intLit _)) <| .seq (.letDecl hvn (.intLit 0)) <|
    .seq (.letDecl hvt (.intLit 0)) <| .seq (.letDecl hvy' (.intLit _)) <|
    .seq (.letDecl hvell (.intLit 0)) <| .seq (.letDecl hvy'' (.intLit 0)) <|
    .seq (.whileLoop hbLoop hsLoop) hsPost
  have hret : HasType Γ6 ret .int := .var hly''
  let P : IntProgram ExtSig.empty := ⟨inputs, body, ret⟩
  have hP : P.WellTyped := ⟨hnd, Γ6, hbody, hret⟩
  refine ⟨body, ret, hP, fun args ↦ ?_⟩
  by_cases hnb : Flat.bot ∉ f args
  · right
    intro a ha
    rw [denoteIntProg_eq ExtInterp.empty P hP hbody hret args] at ha
    have hreach : ∀ q : ℕ → ℕ, args ∈ tupleRep ts q →
        ∃ m : ℕ, 1 ≤ (barTau (prefixWord (intStream q) m)).length := fun q hq ↦ by
      obtain ⟨r, hrF, _, _, _⟩ := hreal hq hnb
      obtain ⟨m, hm⟩ := (hbt_conv hrF).2 0
      refine ⟨m, ?_⟩
      by_contra h0
      have hlen0 : (barTau (prefixWord (intStream q) m)).length = 0 := by omega
      rw [List.getElem?_eq_none (by omega)] at hm; cases hm
    obtain ⟨N₀, hN₀⟩ := exists_uniform_slice_bound args hbt_mono 1 hreach
    let σ0 : State Γ0 := stateOfTuple inputs args
    let σ1 : State Γ1 := σ0.extend (τ := Ty.int) vw (Encodable.encode ([] : List ℕ) : ℤ)
    let σ2 : State Γ2 := σ1.extend (τ := Ty.int) vn 0
    let σ3 : State Γ3 := σ2.extend (τ := Ty.int) vt 0
    let σ4 : State Γ4 := σ3.extend (τ := Ty.int) vy' (Encodable.encode ([] : List ℕ) : ℤ)
    let σ5 : State Γ5 := σ4.extend (τ := Ty.int) vell 0
    let δ0 : State Γ6 := σ5.extend (τ := Ty.int) vy'' 0
    have hpref : evalCmd ExtInterp.empty body hbody σ0 =
        evalCmd ExtInterp.empty (.seq (.whileLoop bLoop sLoop) sPost)
          (.seq (.whileLoop hbLoop hsLoop) hsPost) δ0 :=
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvw
          (evalTerm_intLit ExtInterp.empty _ σ0))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvn
          (evalTerm_intLit ExtInterp.empty 0 σ1))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvt
          (evalTerm_intLit ExtInterp.empty 0 σ2))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvy'
          (evalTerm_intLit ExtInterp.empty _ σ3))).trans <|
      (evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvell
          (evalTerm_intLit ExtInterp.empty 0 σ4))).trans <|
      evalCmd_seq_pure ExtInterp.empty (evalCmd_letDecl_pure ExtInterp.empty hvy''
          (evalTerm_intLit ExtInterp.empty 0 σ5))
    rw [hpref, evalCmd_seq ExtInterp.empty (.whileLoop hbLoop hsLoop) hsPost δ0] at ha
    let Inv : State Γ6 → Prop := simLoopInv barTau xs hxs6 hlw hln hly' hlell args
    let μ : State Γ6 → ℕ := fun δ ↦ (N₀ + 1) - (δ.getVar hln : ℤ).toNat
    have hb_ev : ∀ δ : State Γ6, evalTerm ExtInterp.empty bLoop hbLoop δ =
        PlotkinFlat.pure (intLeK (δ.getVar hlell) 0) := fun δ ↦
      evalTerm_intLe ExtInterp.empty (.var hlell) (.intLit 0)
        (evalTerm_var ExtInterp.empty hlell δ) (evalTerm_intLit ExtInterp.empty 0 δ)
    have hguard : ∀ δ, Inv δ →
        Flat.bot ∉ evalTerm ExtInterp.empty bLoop hbLoop δ ∧
        Flat.val .uu ∉ evalTerm ExtInterp.empty bLoop hbLoop δ := by
      intro δ _
      rw [hb_ev δ]
      by_cases hle : (δ.getVar hlell : ℤ) ≤ 0 <;> simp [intLeK_def, hle, PlotkinFlat.mem_pure_iff]
    have hstep : ∀ δ, Inv δ → Flat.val .tt ∈ evalTerm ExtInterp.empty bLoop hbLoop δ →
        Flat.bot ∉ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hsLoop.exists_append γ))
          (evalCmd ExtInterp.empty sLoop hsLoop δ) ∧
        ∀ δ', Flat.val δ' ∈ PlotkinFlat.ext
          (fun γ ↦ PlotkinFlat.pure (State.restrictEq hsLoop.exists_append γ))
          (evalCmd ExtInterp.empty sLoop hsLoop δ) → Inv δ' ∧ μ δ' < μ δ := by
      intro δ hsim htt
      obtain ⟨hnbot, hnext⟩ := hsLoop_spec args δ hsim
      refine ⟨hnbot, fun δ' hδ' ↦ ?_⟩
      obtain ⟨hsim', hinc, _⟩ := hnext δ' hδ'
      refine ⟨hsim', ?_⟩
      obtain ⟨w, _, _, hn', hcoord', _, hne'⟩ := hsim
      rw [hb_ev δ, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
      set ellz : ℤ := δ.getVar hlell
      have hell0 : ellz ≤ 0 := by by_contra h; simp [intLeK_def, h] at htt
      have hlen_lt : w.length < N₀ + 1 := by
        by_contra hge; push Not at hge
        have hne_w : w ≠ [] := by intro h; rw [h] at hge; simp at hge
        have hbt_le := barTau_len_ge_of_bound hbt_mono hN₀ hcoord' (by omega)
        have hell_eq : ellz = ((barTau (w.map decodeInt)).length : ℤ) := (hne' hne_w).2
        omega
      dsimp only [μ]; rw [hinc, hn']; omega
    have hzero : ∀ δ, Inv δ → μ δ = 0 → Flat.val .tt ∉ evalTerm ExtInterp.empty bLoop hbLoop δ := by
      intro δ ⟨w, _, _, hn', hcoord', _, hne'⟩ hμ htt
      rw [hb_ev δ, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at htt
      dsimp only [μ] at hμ; rw [hn', Int.toNat_natCast] at hμ
      have hne_w : w ≠ [] := by intro h; rw [h] at hμ; simp at hμ
      have hbt_le := barTau_len_ge_of_bound hbt_mono hN₀ hcoord' (by omega)
      set ellz : ℤ := δ.getVar hlell
      have hell' : ellz = ((barTau (w.map decodeInt)).length : ℤ) := (hne' hne_w).2
      have hnot : ¬ ellz ≤ 0 := by omega
      simp [intLeK_def, hnot] at htt
    have hinv0 : Inv δ0 := by
      have h0args : readTuple xs hxs6 δ0 = args :=
        (readTuple_extend (y := vy'') (τ' := Ty.int) σ5 (0 : ℤ) xs hxs5).trans <|
        (readTuple_extend (y := vell) (τ' := Ty.int) σ4 (0 : ℤ) xs hxs4).trans <|
        (readTuple_extend (y := vy') (τ' := Ty.int) σ3 _ xs hxs3).trans <|
        (readTuple_extend (y := vt) (τ' := Ty.int) σ2 (0 : ℤ) xs hxs2).trans <|
        (readTuple_extend (y := vn) (τ' := Ty.int) σ1 (0 : ℤ) xs hxs1).trans <|
        (readTuple_extend (y := vw) (τ' := Ty.int) σ0 _ xs hxs0).trans <|
        readTuple_stateOfTuple inputs hnd args
      have h0w : δ0.getVar hlw = (Encodable.encode ([] : List ℕ) : ℤ) :=
        (σ5.getVar_extend_left hlw5 _).trans <| (σ4.getVar_extend_left hlw4 _).trans <|
        (σ3.getVar_extend_left hlw3 _).trans <| (σ2.getVar_extend_left hlw2 _).trans <|
        (σ1.getVar_extend_left hlw1 _).trans <| σ0.getVar_extend_self hvw _
      have h0n : δ0.getVar hln = 0 :=
        (σ5.getVar_extend_left hln5 _).trans <| (σ4.getVar_extend_left hln4 _).trans <|
        (σ3.getVar_extend_left hln3 _).trans <| (σ2.getVar_extend_left hln2 _).trans <|
        σ1.getVar_extend_self hvn _
      have h0ell : δ0.getVar hlell = 0 :=
        (σ5.getVar_extend_left hlell5 _).trans <| σ4.getVar_extend_self hvell _
      exact ⟨[], h0args, h0w, h0n, fun k hk ↦ by simp at hk, fun _ ↦ h0ell, fun h ↦ absurd rfl h⟩
    have hloop := whileLfp_terminating_invariant (evalTerm ExtInterp.empty bLoop hbLoop)
      (fun δ ↦ PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hsLoop.exists_append γ))
        (evalCmd ExtInterp.empty sLoop hsLoop δ)) Inv μ hguard hstep hzero δ0 hinv0
    have hpost : ∀ δ, Flat.val δ ∈ evalCmd ExtInterp.empty (.whileLoop bLoop sLoop)
        (.whileLoop hbLoop hsLoop) δ0 →
        ∃ z : ℤ,
          PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret)
            (evalCmd ExtInterp.empty sPost hsPost δ) = PlotkinFlat.pure z ∧
          Flat.val z ∈ f args := by
      intro δ hδ
      rw [evalCmd_whileLoop ExtInterp.empty hbLoop hsLoop δ0] at hδ
      obtain ⟨⟨w, _, _, _, hcoord', hnil', hne'⟩, hff⟩ := hloop.2 δ hδ
      rw [hb_ev δ, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hff
      set ellz : ℤ := δ.getVar hlell
      have hgt0 : 0 < ellz := by by_contra hle; push Not at hle; simp [intLeK_def, hle] at hff
      have hne_w : w ≠ [] := fun hw0 ↦ by have h0 : ellz = 0 := hnil' hw0; omega
      obtain ⟨hy'_eq, hell_eq⟩ := hne' hne_w
      let outL : List ℤ := barTau (w.map decodeInt)
      have hout_pos : 0 < outL.length := by have : ellz = (outL.length : ℤ) := hell_eq; omega
      let headVal : ℤ := outL[0]'hout_pos
      have he_hd := hShead_spec ExtInterp.empty δ (Encodable.encode (outL.map encodeInt)) hy'_eq
      have hhd_nat : (decodeNatList (Encodable.encode (outL.map encodeInt))).headD 0 =
          encodeInt headVal := by
        have h1 : decodeNatList (Encodable.encode (outL.map encodeInt)) = outL.map encodeInt := by
          simp [decodeNatList_def]
        rw [h1]
        have h0 : (outL.map encodeInt)[0]? = some (encodeInt headVal) := by
          rw [List.getElem?_eq_getElem (by simpa using hout_pos), List.getElem_map]
        cases hm : outL.map encodeInt with
        | nil => simp [hm] at h0
        | cons a as =>
          simp only [hm, List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0
      rw [hhd_nat] at he_hd
      have he_dec := hSdec_spec ExtInterp.empty (δ.setVar hly'' (encodeInt headVal : ℤ))
        (encodeInt headVal) (State.getVar_setVar_self _ hly'' _)
      rw [decodeInt_encodeInt] at he_dec
      refine ⟨headVal, ?_, ?_⟩
      · rw [evalCmd_seq_pure ExtInterp.empty he_hd, he_dec, PlotkinFlat.ext_pure]
        change evalTerm ExtInterp.empty (.var vy'') (.var hly'') _ = _
        rw [evalTerm_var ExtInterp.empty hly'' _, State.getVar_setVar_self]
      · obtain ⟨q, hq_mem, hq_pref⟩ := exists_name_extending_prefix hcoord'
        obtain ⟨r, hrF, z, hzf, hzr⟩ := hreal hq_mem hnb
        have hhd_eq : headVal = intStream r 0 :=
          barTau_getElem_eq_of_conv (hbt_conv hrF) hq_pref hout_pos
        have hzr0 : intStream r 0 = z := mem_intRep_iff.mp hzr 0
        rwa [hhd_eq, hzr0]
    cases a with
    | bot =>
      change Flat.bot ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret) _ at ha
      rw [PlotkinFlat.bot_mem_ext_iff] at ha
      rcases ha with hbot1 | ⟨γ, hγ, hbot2⟩
      · rw [PlotkinFlat.bot_mem_ext_iff] at hbot1
        rcases hbot1 with hbotL | ⟨δ, hδ, hbotS⟩
        · rw [evalCmd_whileLoop ExtInterp.empty hbLoop hsLoop δ0] at hbotL
          exact absurd hbotL hloop.1
        · obtain ⟨z, hz_eq, _⟩ := hpost δ hδ
          have hbm : Flat.bot ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret)
              (evalCmd ExtInterp.empty sPost hsPost δ) :=
            PlotkinFlat.bot_mem_ext_iff.mpr (Or.inl hbotS)
          rw [hz_eq] at hbm; simp [PlotkinFlat.mem_pure_iff] at hbm
      · rw [PlotkinFlat.val_mem_ext_iff] at hγ
        rcases hγ with ⟨δ, hδ, hγ'⟩
        obtain ⟨z, hz_eq, _⟩ := hpost δ hδ
        have hbm : Flat.bot ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret)
            (evalCmd ExtInterp.empty sPost hsPost δ) :=
          PlotkinFlat.bot_mem_ext_iff.mpr (Or.inr ⟨γ, hγ', hbot2⟩)
        rw [hz_eq] at hbm; simp [PlotkinFlat.mem_pure_iff] at hbm
    | val k =>
      change Flat.val k ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret) _ at ha
      rw [PlotkinFlat.val_mem_ext_iff] at ha
      rcases ha with ⟨γ, hγ, hk⟩
      rw [PlotkinFlat.val_mem_ext_iff] at hγ
      rcases hγ with ⟨δ, hδ, hγ'⟩
      obtain ⟨z, hz_eq, hzf⟩ := hpost δ hδ
      have hmem : Flat.val k ∈ PlotkinFlat.ext (evalTerm ExtInterp.empty ret hret)
          (evalCmd ExtInterp.empty sPost hsPost δ) :=
        PlotkinFlat.val_mem_ext_iff.mpr ⟨γ, hγ', hk⟩
      rw [hz_eq, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hmem
      rwa [hmem]
  · left
    push Not at hnb
    rw [hbot args hnb]
    refine ⟨fun a ha ↦ ?_, fun b _ ↦ ⟨.bot, rfl, bot_le⟩⟩
    obtain ⟨b, hb⟩ := (denoteIntProg ExtInterp.empty P hP args).nonempty
    exact ⟨b, hb, by rw [Set.mem_singleton_iff.mp ha]; exact bot_le⟩

/-- **Theorem 5.3, Part (2)** (set-valued form via `liftPartialMulti`): every computable partial
integer multi-valued function `f : TupleVal (inputs.map Prod.snd) → Set ℤ` is realizable in `ERC₀`.
-/
theorem exists_intProg_realizes_liftPartialMulti
    (inputs : List (Var × InputTy)) (hnd : (inputCtx inputs).NoDup)
    {f : TupleVal (inputs.map Prod.snd) → Set ℤ}
    (hf : IsComputableMulti (tupleRep (inputs.map Prod.snd)) intRep (liftPartialMulti f)) :
    ∃ (body : Cmd ExtSig.empty) (ret : Term ExtSig.empty)
      (hP : IntProgram.WellTyped ⟨inputs, body, ret⟩),
      IntProgram.Realizes ExtInterp.empty ⟨inputs, body, ret⟩ hP (liftPartialMulti f) := by
  exact exists_intProg_realizes_of_isComputableMulti inputs hnd (f := liftPartialMulti f)
    (liftPartialMulti_bot_iff f) hf

end Papers.arxiv_1608_05787
