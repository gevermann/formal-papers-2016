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
public import Papers.arxiv_1608_05787.PartrecMulti

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Completeness of `ERC₀` (`Section 5.3`, Theorem 5.3)

Formalizes **Theorem 5.3** (`t:Complete`, `lmcs_final.tex` lines 2250–2377) for arbitrary mixed
input tuples `ts : List InputTy` (integers, reals, and fixed-length real arrays), following
Figure `fig:completemachine` directly:

1. Coordinate-wise characterization `tupleCoordPred` of `tupleRep ts` and an `ERC₀` coordinate
   generator `exists_genTupleCoordCmd` built from `intToNatCmd`, `roundCmd`, `natUnpairCmd`, and
   array projection.
2. Compactness-based uniform termination bound `exists_uniform_slice_bound` using
   `hasCompactNames_tupleRep` and **Proposition 5.2** (`exists_slice_of_isType2Computable`).
3. **Theorem 5.3, Part (1)** (`exists_realProg_realizes_of_isComputablePartial`): every computable
   partial real function on `TupleVal (inputs.map Prod.snd)` is realizable by a well-typed `ERC₀`
   real program.
4. **Theorem 5.3, Part (2)** (`exists_intProg_realizes_of_isComputableMulti`): every canonical
   computable partial integer multi-valued function on `TupleVal (inputs.map Prod.snd)` is
   realizable by a well-typed `ERC₀` integer program (also exposed via `liftPartialMulti`).
-/

@[expose] public section

open Computability Weihrauch
open scoped Topology

namespace Papers.arxiv_1608_05787

/-! ### 1. Pure Term Evaluation Helpers (`klor`, `arrGet`) -/

theorem evalTerm_klor {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .kleene) (h2 : HasType Γ t₂ .kleene) {σ : State Γ} {a b : Kleene}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (.binOp .klor t₁ t₂) (.binOp .klor h1 h2) σ = PlotkinFlat.pure (a.klor b) := by
  rw [evalTerm_binOp I .klor h1 h2 σ, e1, e2, PlotkinFlat.extPair_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_arrGet_pure {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {n : ℕ+}
    {ta tm : Term sig} (ha : HasType Γ ta (.realArr n)) (hm : HasType Γ tm .int)
    {σ : State Γ} {arr : Fin n.val → ℝ} {idx : ℕ} (hidx : idx < n.val)
    (ea : evalTerm I ta ha σ = PlotkinFlat.pure arr)
    (em : evalTerm I tm hm σ = PlotkinFlat.pure (idx : ℤ)) :
    evalTerm I (.arrGet ta tm) (.arrGet hm ha) σ = PlotkinFlat.pure (arr ⟨idx, hidx⟩) := by
  rw [evalTerm_arrGet I hm ha σ, ea, em, PlotkinFlat.extPair_pure]
  have hproj : PlotkinFlat.semproj arr (idx : ℤ) = .val (arr ⟨idx, hidx⟩) := by
    rw [PlotkinFlat.semproj_def]
    have h0 : (0 : ℤ) ≤ (idx : ℤ) := Int.natCast_nonneg idx
    have hlt : (idx : ℤ) < (n.val : ℤ) := by exact_mod_cast hidx
    simp [h0, hlt]
  exact PlotkinFlat.embed_val _ hproj

/-! ### 2. Coordinate-wise Characterization of `tupleRep` -/

/-- Coordinate-wise predicate characterizing valid `inputTyRep τ`-names. -/
def inputCoordPred : (τ : InputTy) → τ.Val → ℕ → ℕ → Prop
  | .int => fun (z : ℤ) _ c ↦ c = encodeInt z
  | .real => fun (x : ℝ) k c ↦
      |x - (decodeInt c : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| ≤ (2 : ℝ) ^ (-(k : ℤ))
  | .realArr n => fun (arr : Fin n.val → ℝ) idx c ↦
      if h : idx.unpair.1 < n.val then
        |arr ⟨idx.unpair.1, h⟩ - (decodeInt c : ℝ) * (2 : ℝ) ^ (-(idx.unpair.2 : ℤ))| ≤
          (2 : ℝ) ^ (-(idx.unpair.2 : ℤ))
      else c = 0

/-- Coordinate-wise predicate characterizing valid `tupleRep ts`-names. -/
def tupleCoordPred : (ts : List InputTy) → TupleVal ts → ℕ → ℕ → Prop
  | [] => fun _ _ c ↦ c = 0
  | τ :: rest => fun args idx c ↦
      if idx.bodd then tupleCoordPred rest args.2 idx.div2 c
      else inputCoordPred τ args.1 idx.div2 c

private lemma bodd_div2_eq (k : ℕ) :
    (k.bodd = false → 2 * k.div2 = k ∧ k % 2 = 0) ∧
    (k.bodd = true → 2 * k.div2 + 1 = k ∧ k % 2 = 1) := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Nat.bodd_succ, Nat.div2_val]
    cases hn : n.bodd <;> simp [hn, Nat.div2_val] at ih ⊢ <;> omega

theorem mem_inputTyRep_iff_forall {τ : InputTy} {x : τ.Val} {p : ℕ → ℕ} :
    x ∈ inputTyRep τ p ↔ ∀ k : ℕ, inputCoordPred τ x k (p k) := by
  cases τ with
  | int =>
    let z : ℤ := x
    change z ∈ intRep p ↔ ∀ k, p k = encodeInt z
    rw [mem_intRep_iff]
    simp only [intStream_apply]
    constructor
    · intro h k; rw [← h k, encodeInt_decodeInt]
    · intro h k; rw [h k, decodeInt_encodeInt]
  | real =>
    let r : ℝ := x
    change r ∈ realRep p ↔ _
    rw [mem_realRep_iff]; rfl
  | realArr n =>
    let arr : Fin n.val → ℝ := x
    change arr ∈ realArrRep n p ↔ ∀ k, inputCoordPred (.realArr n) arr k (p k)
    simp only [realArrRep_def, mem_finRep_iff, mem_realRep_iff, inputCoordPred]
    constructor
    · rintro ⟨hmem, hpad⟩ idx
      split_ifs with hlt
      · have := hmem ⟨idx.unpair.1, hlt⟩ idx.unpair.2
        simpa [untupleStream_apply, Nat.pair_unpair] using this
      · have := hpad idx.unpair.1 (not_lt.mp hlt) idx.unpair.2
        rwa [Nat.pair_unpair] at this
    · intro hall
      refine ⟨fun i m ↦ ?_, fun k hk m ↦ ?_⟩
      · have h := hall (Nat.pair i.val m)
        simp only [Nat.unpair_pair, i.isLt, ↓reduceDIte] at h
        simpa [untupleStream_apply] using h
      · have h := hall (Nat.pair k m)
        have hnot : ¬ k < n.val := not_lt.mpr hk
        simp only [Nat.unpair_pair, hnot, ↓reduceDIte] at h
        exact h

theorem mem_tupleRep_iff_forall : ∀ {ts : List InputTy} {args : TupleVal ts} {p : ℕ → ℕ},
    args ∈ tupleRep ts p ↔ ∀ k : ℕ, tupleCoordPred ts args k (p k)
  | [], args, p => by
    change args ∈ unitRep p ↔ ∀ k, p k = 0
    exact mem_unitRep_iff
  | τ :: rest, args, p => by
    change args ∈ (inputTyRep τ).prod (tupleRep rest) p ↔ _
    rw [Representation.mem_prod_iff, mem_inputTyRep_iff_forall, mem_tupleRep_iff_forall]
    constructor
    · rintro ⟨h1, h2⟩ k
      dsimp only [tupleCoordPred]
      cases hb : k.bodd with
      | false =>
        have hk : 2 * k.div2 = k := ((bodd_div2_eq k).1 hb).1
        have := h1 k.div2
        simpa [hk] using this
      | true =>
        have hk : 2 * k.div2 + 1 = k := ((bodd_div2_eq k).2 hb).1
        have := h2 k.div2
        simpa [hk] using this
    · intro hall
      refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
      · have h := hall (2 * m)
        have hb : (2 * m).bodd = false := by simp
        have hd : (2 * m).div2 = m := by simp [Nat.div2_val]
        simpa [tupleCoordPred, hb, hd] using h
      · have h := hall (2 * m + 1)
        have hb : (2 * m + 1).bodd = true := by simp
        have hd : (2 * m + 1).div2 = m := by rw [Nat.div2_val]; omega
        simpa [tupleCoordPred, hb, hd] using h

/-- Any finite prefix satisfying `tupleCoordPred` extends to a full `tupleRep`-name. -/
theorem exists_name_extending_prefix {ts : List InputTy} {args : TupleVal ts} {w : List ℕ}
    (hw : ∀ k (hk : k < w.length), tupleCoordPred ts args k w[k]) :
    ∃ p : ℕ → ℕ, args ∈ tupleRep ts p ∧ prefixWord p w.length = w := by
  obtain ⟨q, hq⟩ := (tupleRep ts).surjective args
  have hq' := mem_tupleRep_iff_forall.mp hq
  let p : ℕ → ℕ := fun k ↦ if hk : k < w.length then w[k] else q k
  refine ⟨p, mem_tupleRep_iff_forall.mpr fun k ↦ ?_, ?_⟩
  · dsimp only [p]; split_ifs with hk
    · exact hw k hk
    · exact hq' k
  · refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < w.length := by simpa using hi
    rw [getElem_prefixWord]
    simp only [p, hi', ↓reduceDIte]

/-! ### 3. `ERC₀` Coordinate-Generator Command -/

/-- `ERC₀` command generating a valid `k`-th coordinate for a single input variable of type `τ`. -/
private theorem exists_genInputCoordCmd {τ : InputTy} (Γ : Ctx) {x vk vout : Var}
    (hx : Γ.lookup x = some τ.toTy) (hvk : Γ.lookup vk = some .int)
    (hvout : Γ.lookup vout = some .int) :
    ∃ (S : Cmd ExtSig.empty) (hS : CmdWellFormed Γ S Γ),
      ∀ (σ : State Γ) (k : ℕ), σ.getVar hvk = (k : ℤ) →
        Flat.bot ∉ evalCmd ExtInterp.empty S hS σ ∧
        ∀ δ, Flat.val δ ∈ evalCmd ExtInterp.empty S hS σ →
          ∃ c : ℕ, inputCoordPred τ (σ.getVar hx) k c ∧ δ = σ.setVar hvout (c : ℤ) := by
  cases τ with
  | int =>
    refine ⟨intToNatCmd x vout, intToNatCmd_wellFormed hx hvout, fun σ k _ ↦ ?_⟩
    rw [evalCmd_intToNatCmd ExtInterp.empty hx hvout σ]
    refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ hδ ↦ ?_⟩
    have hδeq := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ)
    exact ⟨encodeInt (σ.getVar hx), rfl, hδeq⟩
  | real =>
    let vr := freshVar Γ 0; let vt := freshVar Γ 1
    let Γ1 := Γ ++ [(vr, Ty.real)]; let Γ2 := Γ1 ++ [(vt, Ty.int)]
    have hvr : vr ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hvt : vt ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hlvr : Γ2.lookup vr = some .real := Ctx.lookup_append_left (Ctx.lookup_concat_self hvr)
    have hlvt : Γ2.lookup vt = some .int := Ctx.lookup_concat_self hvt
    have hlvout : Γ2.lookup vout = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left hvout)
    let Sbody : Cmd ExtSig.empty :=
      .seq (.letDecl vr .real (.binOp .realMul (.var x) (.unOp .prec (.var vk)))) <|
      .seq (.letDecl vt .int (.intLit 0)) <|
      .seq (roundCmd Γ2 vr vt) (intToNatCmd vt vout)
    have hbody : CmdWellFormed Γ Sbody Γ2 :=
      .seq (.letDecl hvr (.binOp .realMul (.var hx) (.unOp .prec (.var hvk)))) <|
      .seq (.letDecl hvt (.intLit 0)) <|
      .seq (roundCmd_wellFormed hlvr hlvt) (intToNatCmd_wellFormed hlvt hlvout)
    refine ⟨Cmd.scope Sbody, .ite (.kleeneLit .tt) hbody (.skip Γ), fun σ k hk ↦ ?_⟩
    set x₀ : ℝ := σ.getVar hx
    set δ1 : State Γ1 := σ.extend (τ := Ty.real) vr (x₀ * (2 : ℝ) ^ (k : ℤ))
    set δ2 : State Γ2 := δ1.extend (τ := Ty.int) vt 0
    have hstep1 : evalCmd ExtInterp.empty
        (.letDecl vr .real (.binOp .realMul (.var x) (.unOp .prec (.var vk))))
        (.letDecl hvr (.binOp .realMul (.var hx) (.unOp .prec (.var hvk)))) σ =
        PlotkinFlat.pure δ1 := by
      have he := evalTerm_mul_real ExtInterp.empty (.var hx) (.unOp .prec (.var hvk))
        (evalTerm_var ExtInterp.empty hx σ)
        (evalTerm_prec ExtInterp.empty (.var hvk) (evalTerm_var ExtInterp.empty hvk σ))
      rw [hk] at he
      exact evalCmd_letDecl_pure ExtInterp.empty hvr he
    have hstep2 := evalCmd_letDecl_pure ExtInterp.empty hvt (evalTerm_intLit ExtInterp.empty 0 δ1)
    have hvr_val : δ2.getVar hlvr = x₀ * (2 : ℝ) ^ (k : ℤ) :=
      (State.getVar_extend_left (x := vt) (τ := Ty.int) δ1
        (Ctx.lookup_concat_self hvr) (0 : Ty.int.Val)).trans
        (State.getVar_extend_self σ hvr _)
    have hsnd := evalCmd_roundCmd_sound ExtInterp.empty hlvr hlvt δ2
    have hsc : evalCmd ExtInterp.empty (Cmd.scope Sbody) (.ite (.kleeneLit .tt) hbody (.skip Γ))
        σ = PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hbody.exists_append γ))
        (PlotkinFlat.ext (evalCmd ExtInterp.empty (intToNatCmd vt vout)
            (intToNatCmd_wellFormed hlvt hlvout))
          (evalCmd ExtInterp.empty (roundCmd Γ2 vr vt) (roundCmd_wellFormed hlvr hlvt) δ2)) := by
      rw [evalCmd_scope ExtInterp.empty hbody σ, evalCmd_seq_pure ExtInterp.empty hstep1,
        evalCmd_seq_pure ExtInterp.empty hstep2,
        evalCmd_seq ExtInterp.empty (roundCmd_wellFormed hlvr hlvt)
          (intToNatCmd_wellFormed hlvt hlvout) δ2]
    rw [hsc]
    refine ⟨?_, fun δ hδ ↦ ?_⟩
    · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨?_, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      rw [PlotkinFlat.bot_mem_ext_iff]; push Not
      refine ⟨hsnd.1, fun γ _ ↦ ?_⟩
      rw [evalCmd_intToNatCmd ExtInterp.empty hlvt hlvout γ]; simp [PlotkinFlat.mem_pure_iff]
    · rw [PlotkinFlat.val_mem_ext_iff] at hδ
      rcases hδ with ⟨γ2, hγ2, hδeq⟩
      rw [PlotkinFlat.val_mem_ext_iff] at hγ2
      rcases hγ2 with ⟨γ1, hγ1, hγ2eq⟩
      obtain ⟨m, hm, rfl⟩ := hsnd.2 γ1 hγ1
      rw [evalCmd_intToNatCmd ExtInterp.empty hlvt hlvout, State.getVar_setVar_self,
        PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hγ2eq
      subst hγ2eq
      have hδ' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδeq)
      refine ⟨encodeInt m, ?_, ?_⟩
      · dsimp only [inputCoordPred]
        rw [decodeInt_encodeInt]
        rw [hvr_val] at hm
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by positivity) _
        have hmul_eq : x₀ - (m : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
            (x₀ * (2 : ℝ) ^ (k : ℤ) - (m : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
          rw [sub_mul, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
        rw [hmul_eq, abs_mul, abs_of_pos hpos]
        have habs : |x₀ * (2 : ℝ) ^ (k : ℤ) - (m : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
        nlinarith
      · rw [hδ', State.restrictEq_append_two,
          State.restrictEq_setVar_left _ (Ctx.lookup_append_left hvout),
          State.restrictEq_setVar_right _ hlvt hvt, State.restrictEq_extend,
          State.restrictEq_setVar_left _ hvout, State.restrictEq_extend]
  | realArr n =>
    let vj := freshVar Γ 0; let vm := freshVar Γ 1
    let vr := freshVar Γ 2; let vt := freshVar Γ 3
    let Γ1 := Γ ++ [(vj, Ty.int)]; let Γ2 := Γ1 ++ [(vm, Ty.int)]
    let Γ3 := Γ2 ++ [(vr, Ty.real)]; let Γ4 := Γ3 ++ [(vt, Ty.int)]
    have hvj : vj ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hvm : vm ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hvr : vr ∉ Γ2.dom :=
      notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
    have hvt : vt ∉ Γ3.dom :=
      notMem_dom_concat (notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 3)
        (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide)))
        (freshVar_ne_of_ne Γ (by decide))
    have hvk2 : Γ2.lookup vk = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hvk)
    have hvj2 : Γ2.lookup vj = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvj)
    have hvm2 : Γ2.lookup vm = some .int := Ctx.lookup_concat_self hvm
    have hx2 : Γ2.lookup x = some (.realArr n) := Ctx.lookup_append_left (Ctx.lookup_append_left hx)
    have hvout2 : Γ2.lookup vout = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left hvout)
    have hvr4 : Γ4.lookup vr = some .real := Ctx.lookup_append_left (Ctx.lookup_concat_self hvr)
    have hvt4 : Γ4.lookup vt = some .int := Ctx.lookup_concat_self hvt
    have hvout4 : Γ4.lookup vout = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left hvout2)
    let Sbranch : Cmd ExtSig.empty :=
      .seq (.letDecl vr .real (.binOp .realMul (.arrGet (.var x) (.var vj))
          (.unOp .prec (.var vm)))) <|
      .seq (.letDecl vt .int (.intLit 0)) <|
      .seq (roundCmd Γ4 vr vt) (intToNatCmd vt vout)
    have hSbranch : CmdWellFormed Γ2 Sbranch Γ4 :=
      .seq (.letDecl hvr (.binOp .realMul (.arrGet (.var hvj2) (.var hx2))
          (.unOp .prec (.var hvm2)))) <|
      .seq (.letDecl hvt (.intLit 0)) <|
      .seq (roundCmd_wellFormed hvr4 hvt4) (intToNatCmd_wellFormed hvt4 hvout4)
    let Sbody : Cmd ExtSig.empty :=
      .seq (.letDecl vj .int (.intLit 0)) <|
      .seq (.letDecl vm .int (.intLit 0)) <|
      .seq (natUnpairCmd Γ2 vk vj vm) <|
        .ite (.binOp .intLe (.binOp .add (.var vj) (.intLit 1)) (.intLit (n.val : ℤ)))
          Sbranch (.assign vout (.intLit 0))
    have hSbody : CmdWellFormed Γ Sbody Γ2 :=
      .seq (.letDecl hvj (.intLit 0)) <| .seq (.letDecl hvm (.intLit 0)) <|
      .seq (natUnpairCmd_wellFormed hvk2 hvj2 hvm2) <|
        .ite (.binOp .intLe (.binOp .addInt (.var hvj2) (.intLit 1)) (.intLit (n.val : ℤ)))
          hSbranch (.assign (.intLit 0) hvout2)
    refine ⟨Cmd.scope Sbody, .ite (.kleeneLit .tt) hSbody (.skip Γ), fun σ k hk ↦ ?_⟩
    set arr : Fin n.val → ℝ := σ.getVar hx
    set δ0 : State Γ2 := (σ.extend (τ := Ty.int) vj 0).extend (τ := Ty.int) vm 0
    have hgk0 : δ0.getVar hvk2 = (k : ℤ) := by
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left hvk),
        State.getVar_extend_left _ hvk, hk]
    set δ2 : State Γ2 := (δ0.setVar hvj2 (k.unpair.1 : ℤ)).setVar hvm2 (k.unpair.2 : ℤ)
    have hvmj : vm ≠ vj := freshVar_ne_of_ne Γ (by decide)
    have hpref : evalCmd ExtInterp.empty (.seq (.letDecl vj .int (.intLit 0))
        (.seq (.letDecl vm .int (.intLit 0)) (natUnpairCmd Γ2 vk vj vm)))
        (.seq (.letDecl hvj (.intLit 0)) (.seq (.letDecl hvm (.intLit 0))
          (natUnpairCmd_wellFormed hvk2 hvj2 hvm2))) σ = PlotkinFlat.pure δ2 := by
      rw [evalCmd_seq_pure ExtInterp.empty
            (evalCmd_letDecl_pure ExtInterp.empty hvj (evalTerm_intLit ExtInterp.empty 0 σ)),
        evalCmd_seq_pure ExtInterp.empty
            (evalCmd_letDecl_pure ExtInterp.empty hvm (evalTerm_intLit ExtInterp.empty 0 _)),
        evalCmd_natUnpairCmd ExtInterp.empty hvk2 hvj2 hvm2 hvmj.symm hgk0]
    have hgvj2 : δ2.getVar hvj2 = (k.unpair.1 : ℤ) := by
      dsimp only [δ2]; rw [State.getVar_setVar_ne _ hvm2 hvj2 hvmj, State.getVar_setVar_self]
    have hgvm2 : δ2.getVar hvm2 = (k.unpair.2 : ℤ) := State.getVar_setVar_self _ hvm2 _
    have hgx2 : δ2.getVar hx2 = arr := by
      dsimp only [δ2, δ0]
      rw [State.getVar_setVar_ne _ hvm2 hx2 (freshVar_ne_of_lookup hx 1),
        State.getVar_setVar_ne _ hvj2 hx2 (freshVar_ne_of_lookup hx 0)]
      exact (State.getVar_extend_left (σ.extend (τ := Ty.int) vj 0)
        (Ctx.lookup_append_left hx) (0 : Ty.int.Val)).trans
        (State.getVar_extend_left σ hx (0 : Ty.int.Val))
    have hsc : evalCmd ExtInterp.empty (Cmd.scope Sbody) (.ite (.kleeneLit .tt) hSbody (.skip Γ))
        σ = PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hSbody.exists_append γ))
        (evalCmd ExtInterp.empty
          (.ite (.binOp .intLe (.binOp .add (.var vj) (.intLit 1)) (.intLit (n.val : ℤ)))
            Sbranch (.assign vout (.intLit 0)))
          (.ite (.binOp .intLe (.binOp .addInt (.var hvj2) (.intLit 1)) (.intLit (n.val : ℤ)))
            hSbranch (.assign (.intLit 0) hvout2)) δ2) := by
      rw [evalCmd_scope ExtInterp.empty hSbody σ,
        evalCmd_seq_pure ExtInterp.empty
          (evalCmd_letDecl_pure ExtInterp.empty hvj (evalTerm_intLit ExtInterp.empty 0 σ)),
        evalCmd_seq_pure ExtInterp.empty
          (evalCmd_letDecl_pure ExtInterp.empty hvm (evalTerm_intLit ExtInterp.empty 0 _)),
        evalCmd_seq_pure ExtInterp.empty
          (evalCmd_natUnpairCmd ExtInterp.empty hvk2 hvj2 hvm2 hvmj.symm hgk0)]
    rw [hsc]
    have hguard : evalTerm ExtInterp.empty
        (.binOp .intLe (.binOp .add (.var vj) (.intLit 1)) (.intLit (n.val : ℤ)))
        (.binOp .intLe (.binOp .addInt (.var hvj2) (.intLit 1)) (.intLit (n.val : ℤ))) δ2 =
        PlotkinFlat.pure (intLeK ((k.unpair.1 : ℤ) + 1) (n.val : ℤ)) := by
      rw [evalTerm_intLe ExtInterp.empty (.binOp .addInt (.var hvj2) (.intLit 1))
        (.intLit (n.val : ℤ))
        (evalTerm_add_int ExtInterp.empty (.var hvj2) (.intLit 1)
          (evalTerm_var ExtInterp.empty hvj2 δ2) (evalTerm_intLit ExtInterp.empty 1 δ2))
        (evalTerm_intLit ExtInterp.empty (n.val : ℤ) δ2), hgvj2]
    by_cases hlt : k.unpair.1 < n.val
    · have hb_tt : evalTerm ExtInterp.empty
          (.binOp .intLe (.binOp .add (.var vj) (.intLit 1)) (.intLit (n.val : ℤ)))
          (.binOp .intLe (.binOp .addInt (.var hvj2) (.intLit 1)) (.intLit (n.val : ℤ))) δ2 =
          PlotkinFlat.pure .tt := by
        have hle : (k.unpair.1 : ℤ) + 1 ≤ (n.val : ℤ) := by omega
        simpa [intLeK_def, hle] using hguard
      have hite_eq : evalCmd ExtInterp.empty
          (.ite (.binOp .intLe (.binOp .add (.var vj) (.intLit 1)) (.intLit (n.val : ℤ)))
            Sbranch (.assign vout (.intLit 0)))
          (.ite (.binOp .intLe (.binOp .addInt (.var hvj2) (.intLit 1)) (.intLit (n.val : ℤ)))
            hSbranch (.assign (.intLit 0) hvout2)) δ2 =
          PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hSbranch.exists_append γ))
            (evalCmd ExtInterp.empty Sbranch hSbranch δ2) := by
        rw [evalCmd_ite ExtInterp.empty
          (.binOp .intLe (.binOp .addInt (.var hvj2) (.intLit 1)) (.intLit (n.val : ℤ)))
          hSbranch (.assign (.intLit 0) hvout2) δ2, hb_tt,
          PlotkinFlat.ext1_pure, PlotkinFlat.semcond_tt]
      rw [hite_eq]
      set r₀ : ℝ := arr ⟨k.unpair.1, hlt⟩
      set δ3 : State Γ3 := δ2.extend (τ := Ty.real) vr (r₀ * (2 : ℝ) ^ (k.unpair.2 : ℤ))
      set δ4 : State Γ4 := δ3.extend (τ := Ty.int) vt 0
      have hb1 : evalCmd ExtInterp.empty
          (.letDecl vr .real (.binOp .realMul (.arrGet (.var x) (.var vj))
            (.unOp .prec (.var vm))))
          (.letDecl hvr (.binOp .realMul (.arrGet (.var hvj2) (.var hx2))
            (.unOp .prec (.var hvm2)))) δ2 = PlotkinFlat.pure δ3 := by
        have hget := evalTerm_arrGet_pure ExtInterp.empty (.var hx2) (.var hvj2) hlt
          (by rw [evalTerm_var ExtInterp.empty hx2, hgx2])
          (by rw [evalTerm_var ExtInterp.empty hvj2, hgvj2])
        have hpr := evalTerm_prec ExtInterp.empty (.var hvm2) (evalTerm_var ExtInterp.empty hvm2 δ2)
        rw [hgvm2] at hpr
        exact evalCmd_letDecl_pure ExtInterp.empty hvr
          (evalTerm_mul_real ExtInterp.empty _ _ hget hpr)
      have hb2 := evalCmd_letDecl_pure ExtInterp.empty hvt (evalTerm_intLit ExtInterp.empty 0 δ3)
      have hsb : evalCmd ExtInterp.empty Sbranch hSbranch δ2 =
          PlotkinFlat.ext (evalCmd ExtInterp.empty (intToNatCmd vt vout)
              (intToNatCmd_wellFormed hvt4 hvout4))
            (evalCmd ExtInterp.empty (roundCmd Γ4 vr vt) (roundCmd_wellFormed hvr4 hvt4) δ4) := by
        rw [evalCmd_seq_pure ExtInterp.empty hb1, evalCmd_seq_pure ExtInterp.empty hb2,
          evalCmd_seq ExtInterp.empty (roundCmd_wellFormed hvr4 hvt4)
            (intToNatCmd_wellFormed hvt4 hvout4) δ4]
      rw [hsb]
      have hvr4_val : δ4.getVar hvr4 = r₀ * (2 : ℝ) ^ (k.unpair.2 : ℤ) :=
        (State.getVar_extend_left (x := vt) (τ := Ty.int) δ3
          (Ctx.lookup_concat_self hvr) (0 : Ty.int.Val)).trans
          (State.getVar_extend_self δ2 hvr _)
      have hsnd := evalCmd_roundCmd_sound ExtInterp.empty hvr4 hvt4 δ4
      refine ⟨?_, fun δ hδ ↦ ?_⟩
      · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        refine ⟨?_, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
        rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        refine ⟨?_, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
        rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        refine ⟨hsnd.1, fun γ _ ↦ ?_⟩
        rw [evalCmd_intToNatCmd ExtInterp.empty hvt4 hvout4 γ]; simp [PlotkinFlat.mem_pure_iff]
      · rw [PlotkinFlat.val_mem_ext_iff] at hδ
        rcases hδ with ⟨γ3, hγ3, hδeq⟩
        rw [PlotkinFlat.val_mem_ext_iff] at hγ3
        rcases hγ3 with ⟨γ2, hγ2, hγ3eq⟩
        rw [PlotkinFlat.val_mem_ext_iff] at hγ2
        rcases hγ2 with ⟨γ1, hγ1, hγ2eq⟩
        obtain ⟨m, hm, rfl⟩ := hsnd.2 γ1 hγ1
        rw [evalCmd_intToNatCmd ExtInterp.empty hvt4 hvout4, State.getVar_setVar_self,
          PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hγ2eq
        subst hγ2eq
        have hγ3' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hγ3eq)
        have hδ' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδeq)
        refine ⟨encodeInt m, ?_, ?_⟩
        · dsimp only [inputCoordPred]
          simp only [hlt, ↓reduceDIte, decodeInt_encodeInt]
          rw [hvr4_val] at hm
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k.unpair.2 : ℤ)) := zpow_pos (by positivity) _
          have hmul_eq : r₀ - (m : ℝ) * (2 : ℝ) ^ (-(k.unpair.2 : ℤ)) =
              (r₀ * (2 : ℝ) ^ (k.unpair.2 : ℤ) - (m : ℝ)) * (2 : ℝ) ^ (-(k.unpair.2 : ℤ)) := by
            rw [sub_mul, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
          rw [hmul_eq, abs_mul, abs_of_pos hpos]
          have habs : |r₀ * (2 : ℝ) ^ (k.unpair.2 : ℤ) - (m : ℝ)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
          nlinarith
        · rw [hδ', hγ3']
          have hred4 : State.restrictEq hSbranch.exists_append
              ((δ4.setVar hvt4 m).setVar hvout4 (encodeInt m : ℤ)) =
              δ2.setVar hvout2 (encodeInt m : ℤ) := by
            rw [State.restrictEq_append_two,
              State.restrictEq_setVar_left _ (Ctx.lookup_append_left hvout2),
              State.restrictEq_setVar_right _ hvt4 hvt, State.restrictEq_extend,
              State.restrictEq_setVar_left _ hvout2, State.restrictEq_extend]
          rw [hred4]
          dsimp only [δ2, δ0]
          rw [State.restrictEq_append_two,
            State.restrictEq_setVar_left _ (Ctx.lookup_append_left hvout),
            State.restrictEq_setVar_right _ hvm2 hvm,
            State.restrictEq_setVar_left _ (Ctx.lookup_concat_self hvj),
            State.restrictEq_extend, State.restrictEq_setVar_left _ hvout,
            State.restrictEq_setVar_right _ (Ctx.lookup_concat_self hvj) hvj,
            State.restrictEq_extend]
    · have hb_ff : evalTerm ExtInterp.empty
          (.binOp .intLe (.binOp .add (.var vj) (.intLit 1)) (.intLit (n.val : ℤ)))
          (.binOp .intLe (.binOp .addInt (.var hvj2) (.intLit 1)) (.intLit (n.val : ℤ))) δ2 =
          PlotkinFlat.pure .ff := by
        have hnot : ¬ ((k.unpair.1 : ℤ) + 1 ≤ (n.val : ℤ)) := by omega
        simpa [intLeK_def, hnot] using hguard
      have hite_eq := evalCmd_ite_ff_pure ExtInterp.empty
        (h := .ite (.binOp .intLe (.binOp .addInt (.var hvj2) (.intLit 1)) (.intLit (n.val : ℤ)))
          hSbranch (.assign (.intLit 0) hvout2))
        hSbranch hb_ff
        (evalCmd_assign_pure ExtInterp.empty hvout2 (evalTerm_intLit ExtInterp.empty 0 δ2))
      rw [hite_eq, State.restrictEq_refl, PlotkinFlat.ext_pure]
      refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ hδ ↦ ?_⟩
      have hδ' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ)
      refine ⟨0, ?_, ?_⟩
      · dsimp only [inputCoordPred]; simp only [hlt, ↓reduceDIte]
      · rw [hδ']; dsimp only [δ2, δ0]
        rw [State.restrictEq_append_two,
          State.restrictEq_setVar_left _ (Ctx.lookup_append_left hvout),
          State.restrictEq_setVar_right _ hvm2 hvm,
          State.restrictEq_setVar_left _ (Ctx.lookup_concat_self hvj),
          State.restrictEq_extend, State.restrictEq_setVar_left _ hvout,
          State.restrictEq_setVar_right _ (Ctx.lookup_concat_self hvj) hvj,
          State.restrictEq_extend]
        rfl

/-- Extracts the `TupleVal ts` from a `State Γ` along typed input variables `xs`. -/
def readTuple {Γ : Ctx} :
    ∀ {ts : List InputTy} (xs : Fin ts.length → Var),
      (∀ i : Fin ts.length, Γ.lookup (xs i) = some ts[i].toTy) → State Γ → TupleVal ts
  | [], _, _, _ => ()
  | _ :: _, xs, hxs, σ =>
    (σ.getVar (hxs ⟨0, by simp⟩),
      readTuple (fun i ↦ xs i.succ) (fun i ↦ hxs i.succ) σ)

theorem readTuple_extend {Γ : Ctx} {y : Var} {τ' : Ty} (σ : State Γ) (v : τ'.Val) :
    ∀ {ts : List InputTy} (xs : Fin ts.length → Var)
      (hxs : ∀ i : Fin ts.length, Γ.lookup (xs i) = some ts[i].toTy),
      readTuple xs (fun i ↦ Ctx.lookup_append_left (hxs i)) (σ.extend y v) =
        readTuple xs hxs σ
  | [], _, _ => rfl
  | _ :: _, xs, hxs =>
    Prod.ext (State.getVar_extend_left σ (hxs ⟨0, by simp⟩) v)
      (readTuple_extend σ v (fun i ↦ xs i.succ) (fun i ↦ hxs i.succ))

theorem readTuple_setVar_ne {Γ : Ctx} (σ : State Γ) {y : Var} {τ' : Ty}
    (hy : Γ.lookup y = some τ') (v : τ'.Val) :
    ∀ {ts : List InputTy} (xs : Fin ts.length → Var)
      (hxs : ∀ i : Fin ts.length, Γ.lookup (xs i) = some ts[i].toTy),
      (∀ i, y ≠ xs i) →
      readTuple xs hxs (σ.setVar hy v) = readTuple xs hxs σ
  | [], _, _, _ => rfl
  | _ :: _, xs, hxs, hne =>
    Prod.ext (State.getVar_setVar_ne σ hy (hxs ⟨0, by simp⟩) (hne ⟨0, by simp⟩) v)
      (readTuple_setVar_ne σ hy v (fun i ↦ xs i.succ) (fun i ↦ hxs i.succ) (fun i ↦ hne i.succ))

/-- Recursive `ERC₀` coordinate generator for any mixed input tuple `ts : List InputTy`. -/
theorem exists_genTupleCoordCmd :
    ∀ (ts : List InputTy) (Γ : Ctx) (xs : Fin ts.length → Var) (vk vout : Var)
      (hxs : ∀ i : Fin ts.length, Γ.lookup (xs i) = some ts[i].toTy)
      (_hvk : Γ.lookup vk = some .int) (_hvout : Γ.lookup vout = some .int),
      ∃ (S : Cmd ExtSig.empty) (hS : CmdWellFormed Γ S Γ),
        ∀ (σ : State Γ) (k : ℕ), σ.getVar _hvk = (k : ℤ) →
          Flat.bot ∉ evalCmd ExtInterp.empty S hS σ ∧
          ∀ δ, Flat.val δ ∈ evalCmd ExtInterp.empty S hS σ →
            ∃ c : ℕ, tupleCoordPred ts (readTuple xs hxs σ) k c ∧
              δ = σ.setVar _hvout (c : ℤ)
  | [], Γ, _, _, vout, _, _, hvout =>
    ⟨.assign vout (.intLit 0), .assign (.intLit 0) hvout, fun σ _ _ ↦ by
      rw [evalCmd_assign_pure ExtInterp.empty hvout (evalTerm_intLit ExtInterp.empty 0 σ)]
      refine ⟨by simp [PlotkinFlat.mem_pure_iff], fun δ hδ ↦ ?_⟩
      exact ⟨0, rfl, Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδ)⟩⟩
  | τ :: rest, Γ, xs, vk, vout, hxs, hvk, hvout => by
    let vb := freshVar Γ 0; let vd := freshVar Γ 1
    let Γ1 := Γ ++ [(vb, Ty.int)]; let Γ2 := Γ1 ++ [(vd, Ty.int)]
    have hvb : vb ∉ Γ.dom := freshVar_notMem_dom Γ 0
    have hvd : vd ∉ Γ1.dom :=
      notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
    have hvk2 : Γ2.lookup vk = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hvk)
    have hvb2 : Γ2.lookup vb = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hvb)
    have hvd2 : Γ2.lookup vd = some .int := Ctx.lookup_concat_self hvd
    have hvout2 : Γ2.lookup vout = some .int :=
      Ctx.lookup_append_left (Ctx.lookup_append_left hvout)
    have hxs2 : ∀ i : Fin (τ :: rest).length, Γ2.lookup (xs i) = some (τ :: rest)[i].toTy :=
      fun i ↦ Ctx.lookup_append_left (Ctx.lookup_append_left (hxs i))
    have hmod_comp : Computable (fun k : ℕ ↦ k % 2) :=
      (Primrec₂.to_comp Primrec.nat_mod).comp Computable.id (Computable.const 2)
    have hdiv_comp : Computable (fun k : ℕ ↦ k / 2) :=
      (Primrec₂.to_comp Primrec.nat_div).comp Computable.id (Computable.const 2)
    obtain ⟨Smod, hSmod, hSmod_spec⟩ :=
      exists_erc_cmd_of_computable (sig := ExtSig.empty) hmod_comp Γ2 hvk2 hvb2
    obtain ⟨Sdiv, hSdiv, hSdiv_spec⟩ :=
      exists_erc_cmd_of_computable (sig := ExtSig.empty) hdiv_comp Γ2 hvk2 hvd2
    obtain ⟨Shead, hShead, hShead_spec⟩ :=
      exists_genInputCoordCmd (τ := τ) Γ2 (hxs2 ⟨0, by simp⟩) hvd2 hvout2
    obtain ⟨Stail, hStail, hStail_spec⟩ :=
      exists_genTupleCoordCmd rest Γ2 (fun i ↦ xs i.succ) vd vout (fun i ↦ hxs2 i.succ)
        hvd2 hvout2
    let Sbody : Cmd ExtSig.empty :=
      .seq (.letDecl vb .int (.intLit 0)) <|
      .seq (.letDecl vd .int (.intLit 0)) <|
      .seq Smod <| .seq Sdiv <|
        .ite (.binOp .intEq (.var vb) (.intLit 0)) Shead Stail
    have hSbody : CmdWellFormed Γ Sbody Γ2 :=
      .seq (.letDecl hvb (.intLit 0)) <| .seq (.letDecl hvd (.intLit 0)) <|
      .seq hSmod <| .seq hSdiv <|
        .ite (.binOp .intEq (.var hvb2) (.intLit 0)) hShead hStail
    refine ⟨Cmd.scope Sbody, .ite (.kleeneLit .tt) hSbody (.skip Γ), fun σ k hk ↦ ?_⟩
    set δ0 : State Γ2 := (σ.extend (τ := Ty.int) vb 0).extend (τ := Ty.int) vd 0
    have hgk0 : δ0.getVar hvk2 = (k : ℤ) := by
      dsimp only [δ0]
      rw [State.getVar_extend_left _ (Ctx.lookup_append_left hvk),
        State.getVar_extend_left _ hvk, hk]
    have hgk1 : (δ0.setVar hvb2 ((k % 2 : ℕ) : ℤ)).getVar hvk2 = (k : ℤ) := by
      rw [State.getVar_setVar_ne _ hvb2 hvk2 (freshVar_ne_of_lookup hvk 0), hgk0]
    set δ2 : State Γ2 := (δ0.setVar hvb2 ((k % 2 : ℕ) : ℤ)).setVar hvd2 ((k / 2 : ℕ) : ℤ)
    have hvd_ne_vb : vd ≠ vb := freshVar_ne_of_ne Γ (by decide)
    have hgb2 : δ2.getVar hvb2 = ((k % 2 : ℕ) : ℤ) := by
      dsimp only [δ2]; rw [State.getVar_setVar_ne _ hvd2 hvb2 hvd_ne_vb, State.getVar_setVar_self]
    have hgd2 : δ2.getVar hvd2 = ((k / 2 : ℕ) : ℤ) := State.getVar_setVar_self _ hvd2 _
    have hsc : evalCmd ExtInterp.empty (Cmd.scope Sbody) (.ite (.kleeneLit .tt) hSbody (.skip Γ))
        σ = PlotkinFlat.ext (fun γ ↦ PlotkinFlat.pure (State.restrictEq hSbody.exists_append γ))
        (evalCmd ExtInterp.empty (.ite (.binOp .intEq (.var vb) (.intLit 0)) Shead Stail)
          (.ite (.binOp .intEq (.var hvb2) (.intLit 0)) hShead hStail) δ2) := by
      rw [evalCmd_scope ExtInterp.empty hSbody σ,
        evalCmd_seq_pure ExtInterp.empty
          (evalCmd_letDecl_pure ExtInterp.empty hvb (evalTerm_intLit ExtInterp.empty 0 σ)),
        evalCmd_seq_pure ExtInterp.empty
          (evalCmd_letDecl_pure ExtInterp.empty hvd (evalTerm_intLit ExtInterp.empty 0 _)),
        evalCmd_seq_pure ExtInterp.empty (hSmod_spec ExtInterp.empty δ0 k hgk0),
        evalCmd_seq_pure ExtInterp.empty (hSdiv_spec ExtInterp.empty _ k hgk1)]
    rw [hsc]
    have hguard : evalTerm ExtInterp.empty (.binOp .intEq (.var vb) (.intLit 0))
        (.binOp .intEq (.var hvb2) (.intLit 0)) δ2 =
        PlotkinFlat.pure (intEqK ((k % 2 : ℕ) : ℤ) 0) := by
      rw [evalTerm_intEq ExtInterp.empty (.var hvb2) (.intLit 0)
        (evalTerm_var ExtInterp.empty hvb2 δ2) (evalTerm_intLit ExtInterp.empty 0 δ2), hgb2]
    have hred_vout : ∀ v : ℤ, State.restrictEq hSbody.exists_append (δ2.setVar hvout2 v) =
        σ.setVar hvout v := fun v ↦ by
      dsimp only [δ2, δ0]
      rw [State.restrictEq_append_two,
        State.restrictEq_setVar_left _ (Ctx.lookup_append_left hvout),
        State.restrictEq_setVar_right _ hvd2 hvd,
        State.restrictEq_setVar_left _ (Ctx.lookup_concat_self hvb),
        State.restrictEq_extend, State.restrictEq_setVar_left _ hvout,
        State.restrictEq_setVar_right _ (Ctx.lookup_concat_self hvb) hvb,
        State.restrictEq_extend]
    have hdiv2 : k.div2 = k / 2 := Nat.div2_val k
    cases hkb : k.bodd with
    | false =>
      have hmod0 : k % 2 = 0 := ((bodd_div2_eq k).1 hkb).2
      have hb_tt : evalTerm ExtInterp.empty (.binOp .intEq (.var vb) (.intLit 0))
          (.binOp .intEq (.var hvb2) (.intLit 0)) δ2 = PlotkinFlat.pure .tt := by
        simpa [intEqK_def, hmod0] using hguard
      rw [evalCmd_ite ExtInterp.empty (.binOp .intEq (.var hvb2) (.intLit 0))
        hShead hStail δ2, hb_tt, PlotkinFlat.ext1_pure, PlotkinFlat.semcond_tt]
      have hhd := hShead_spec δ2 (k / 2) hgd2
      have hx0_eq : δ2.getVar (hxs2 ⟨0, by simp⟩) = σ.getVar (hxs ⟨0, by simp⟩) := by
        dsimp only [δ2, δ0]
        rw [State.getVar_setVar_ne _ hvd2 (hxs2 ⟨0, by simp⟩)
              (freshVar_ne_of_lookup (hxs ⟨0, by simp⟩) 1),
          State.getVar_setVar_ne _ hvb2 (hxs2 ⟨0, by simp⟩)
              (freshVar_ne_of_lookup (hxs ⟨0, by simp⟩) 0)]
        exact (State.getVar_extend_left (σ.extend (τ := Ty.int) vb 0)
          (Ctx.lookup_append_left (hxs ⟨0, by simp⟩)) (0 : Ty.int.Val)).trans
          (State.getVar_extend_left σ (hxs ⟨0, by simp⟩) (0 : Ty.int.Val))
      refine ⟨?_, fun δ hδ ↦ ?_⟩
      · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        refine ⟨?_, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
        rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        exact ⟨hhd.1, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      · rw [PlotkinFlat.val_mem_ext_iff] at hδ
        rcases hδ with ⟨γ1, hγ1, hδeq⟩
        rw [PlotkinFlat.val_mem_ext_iff] at hγ1
        rcases hγ1 with ⟨γ0, hγ0, hγ1eq⟩
        obtain ⟨c, hc, rfl⟩ := hhd.2 γ0 hγ0
        rw [State.restrictEq_refl, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hγ1eq
        subst hγ1eq
        have hδ' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδeq)
        refine ⟨c, ?_, hδ'.trans (hred_vout (c : ℤ))⟩
        dsimp only [tupleCoordPred, readTuple]
        rw [hkb, hdiv2, ← hx0_eq]; exact hc
    | true =>
      have hmod1 : ((k % 2 : ℕ) : ℤ) ≠ 0 := by
        have h1 : k % 2 = 1 := ((bodd_div2_eq k).2 hkb).2
        omega
      have hkeq : intEqK ((k % 2 : ℕ) : ℤ) 0 = .ff := by
        rw [intEqK_def]; rw [ite_eq_right_iff]; intro h; exact absurd h hmod1
      have hb_ff : evalTerm ExtInterp.empty (.binOp .intEq (.var vb) (.intLit 0))
          (.binOp .intEq (.var hvb2) (.intLit 0)) δ2 = PlotkinFlat.pure .ff := by
        rwa [hkeq] at hguard
      rw [evalCmd_ite ExtInterp.empty (.binOp .intEq (.var hvb2) (.intLit 0))
        hShead hStail δ2, hb_ff, PlotkinFlat.ext1_pure, PlotkinFlat.semcond_ff]
      have htl := hStail_spec δ2 (k / 2) hgd2
      have hrt_eq : readTuple (fun i ↦ xs i.succ) (fun i ↦ hxs2 i.succ) δ2 =
          readTuple (fun i ↦ xs i.succ) (fun i ↦ hxs i.succ) σ := by
        dsimp only [δ2, δ0]
        rw [readTuple_setVar_ne _ hvd2 _ _ _ (fun i ↦ freshVar_ne_of_lookup (hxs i.succ) 1),
          readTuple_setVar_ne _ hvb2 _ _ _ (fun i ↦ freshVar_ne_of_lookup (hxs i.succ) 0)]
        exact (readTuple_extend (y := vd) (σ.extend (τ := Ty.int) vb 0) (0 : Ty.int.Val)
          (fun i ↦ xs i.succ) (fun i ↦ Ctx.lookup_append_left (hxs i.succ))).trans
          (readTuple_extend (y := vb) σ (0 : Ty.int.Val)
            (fun i ↦ xs i.succ) (fun i ↦ hxs i.succ))
      refine ⟨?_, fun δ hδ ↦ ?_⟩
      · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        refine ⟨?_, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
        rw [PlotkinFlat.bot_mem_ext_iff]; push Not
        exact ⟨htl.1, fun _ _ ↦ by simp [PlotkinFlat.mem_pure_iff]⟩
      · rw [PlotkinFlat.val_mem_ext_iff] at hδ
        rcases hδ with ⟨γ1, hγ1, hδeq⟩
        rw [PlotkinFlat.val_mem_ext_iff] at hγ1
        rcases hγ1 with ⟨γ0, hγ0, hγ1eq⟩
        obtain ⟨c, hc, rfl⟩ := htl.2 γ0 hγ0
        rw [State.restrictEq_refl, PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hγ1eq
        subst hγ1eq
        have hδ' := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hδeq)
        refine ⟨c, ?_, hδ'.trans (hred_vout (c : ℤ))⟩
        dsimp only [tupleCoordPred, readTuple]
        rw [hkb, hdiv2]; simpa [hrt_eq] using hc

/-! ### 4. Compactness Uniform Termination Bound (`lmcs_final.tex` lines 2365–2374) -/

/-- Compactness-based uniform prefix-length bound for slice functions on `tupleRep ts`. -/
theorem exists_uniform_slice_bound {ts : List InputTy} (args : TupleVal ts)
    {barTau : List ℤ → List ℤ} (hmono : IsPrefixMonotone barTau) (L : ℕ)
    (hreach : ∀ p : ℕ → ℕ, args ∈ tupleRep ts p →
      ∃ m : ℕ, L ≤ (barTau (prefixWord (intStream p) m)).length) :
    ∃ N₀ : ℕ, ∀ p : ℕ → ℕ, args ∈ tupleRep ts p →
      L ≤ (barTau (prefixWord (intStream p) N₀)).length := by
  let U : ℕ → Set (ℕ → ℕ) := fun m ↦ {p | L ≤ (barTau (prefixWord (intStream p) m)).length}
  have hopen : ∀ m, IsOpen (U m) := fun m ↦ by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    let V : Set (ℕ → ℕ) := ⋂ i : Fin m, (fun q : ℕ → ℕ ↦ q i.val) ⁻¹' {p i.val}
    refine ⟨V, fun q hq ↦ ?_,
      isOpen_iInter_of_finite fun i ↦
        (isOpen_discrete {p i.val}).preimage (continuous_apply i.val),
      Set.mem_iInter.mpr fun _ ↦ rfl⟩
    have hpw : prefixWord (intStream q) m = prefixWord (intStream p) m := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [getElem_prefixWord, getElem_prefixWord]
      have hqi : q i = p i := Set.mem_iInter.mp hq ⟨i, by simpa using hi⟩
      simp [intStream_apply, hqi]
    change L ≤ (barTau (prefixWord (intStream q) m)).length
    rw [hpw]; exact hp
  have hcov : {p : ℕ → ℕ | args ∈ tupleRep ts p} ⊆ ⋃ m, U m := fun p hp ↦
    Set.mem_iUnion.mpr (hreach p hp)
  obtain ⟨s, hs⟩ := (hasCompactNames_tupleRep ts args).elim_finite_subcover U hopen hcov
  refine ⟨s.sup id, fun p hp ↦ ?_⟩
  obtain ⟨m, hm, hpU⟩ := Set.mem_iUnion₂.mp (hs hp)
  have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm
  have hpref : barTau (prefixWord (intStream p) m) <+:
      barTau (prefixWord (intStream p) (s.sup id)) :=
    isPrefixMonotone_iff.mp hmono (prefixWord_isPrefix_iff.mpr hle)
  exact le_trans hpU hpref.length_le

/-! ### 5. Computable Word-List Operations for Figure `fig:completemachine` -/

/-- Total decoder for `List ℕ` from its `Encodable` code, defaulting to `[]`. -/
def decodeNatList (n : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) n).getD []

private theorem computable_decodeNatList' : Computable decodeNatList :=
  (Computable.option_casesOn (Computable.decode (α := List ℕ)) (Computable.const [])
    (show Computable₂ (fun (_ : ℕ) (l : List ℕ) ↦ l) from Computable.snd)).of_eq
      fun n ↦ by dsimp only [decodeNatList]; cases Encodable.decode (α := List ℕ) n <;> rfl

theorem computable_appendEndNatList :
    Computable (fun v : Fin 2 → ℕ ↦ Encodable.encode (decodeNatList (v 0) ++ [v 1])) := by
  have hv0 : Computable (fun v : Fin 2 → ℕ ↦ v 0) :=
    (Primrec.fin_app.to_comp).comp Computable.id (Computable.const 0)
  have hv1 : Computable (fun v : Fin 2 → ℕ ↦ v 1) :=
    (Primrec.fin_app.to_comp).comp Computable.id (Computable.const 1)
  exact Computable.encode.comp
    (Computable.list_concat.comp (computable_decodeNatList'.comp hv0) hv1)

theorem computable_barTauCode {barTau : List ℤ → List ℤ} (hbt : Computable barTau) :
    Computable (fun n : ℕ ↦ Encodable.encode ((barTau ((decodeNatList n).map decodeInt)).map
      encodeInt)) :=
  Computable.encode.comp <|
    (Computable.list_map Computable.id (computable_encodeInt.comp Computable.snd).to₂).comp <|
    hbt.comp <|
    (Computable.list_map Computable.id (computable_decodeInt.comp Computable.snd).to₂).comp
      computable_decodeNatList'

theorem computable_lenNatList : Computable (fun n : ℕ ↦ (decodeNatList n).length) :=
  Computable.list_length.comp computable_decodeNatList'

theorem computable_lastNatList :
    Computable (fun n : ℕ ↦ (decodeNatList n).reverse.headD 0) :=
  (Computable.option_casesOn
    ((Primrec.list_head?.to_comp).comp ((Primrec.list_reverse.to_comp).comp
      computable_decodeNatList'))
    (Computable.const 0)
    (show Computable₂ (fun (_ : ℕ) (m : ℕ) ↦ m) from Computable.snd)).of_eq fun n ↦ by
      cases (decodeNatList n).reverse <;> rfl

theorem computable_headNatList :
    Computable (fun n : ℕ ↦ (decodeNatList n).headD 0) :=
  (Computable.option_casesOn
    ((Primrec.list_head?.to_comp).comp computable_decodeNatList')
    (Computable.const 0)
    (show Computable₂ (fun (_ : ℕ) (m : ℕ) ↦ m) from Computable.snd)).of_eq fun n ↦ by
      cases decodeNatList n <;> rfl

theorem readTuple_stateOfTuple (inputs : List (Var × InputTy))
    (hnd : (inputCtx inputs).NoDup) (args : TupleVal (inputs.map Prod.snd)) :
    readTuple (fun i : Fin (inputs.map Prod.snd).length ↦ (inputs[i.val]'(by simpa using i.isLt)).1)
      (fun i ↦ by
        let j : Fin (inputCtx inputs).length := ⟨i.val, by simpa [inputCtx_def] using i.isLt⟩
        have hidx := Ctx.indexOf_getElem_of_noDup hnd j
        have hlu := Ctx.lookup_eq_some_of_indexOf hidx
        simpa [inputCtx_def, j] using hlu)
      (stateOfTuple inputs args) = args := by
  induction inputs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨v, τ⟩
    rcases args with ⟨a, rest⟩
    have hnd_tl : (inputCtx tl).NoDup := (List.nodup_cons.mp hnd).2
    refine Prod.ext ?_ ?_
    · dsimp only [readTuple]
      have hlu : (inputCtx ((v, τ) :: tl)).lookup v = some τ.toTy := by simp [inputCtx_def,
        Ctx.lookup_cons]
      have hi : (inputCtx ((v, τ) :: tl)).indexOf v = some ⟨0, by simp [inputCtx_def]⟩ := by
        change Ctx.indexOf ((v, τ.toTy) :: inputCtx tl) v = some ⟨0, by simp [inputCtx_def]⟩
        simp [Ctx.indexOf_cons]
      exact (State.getVar_eq_at (stateOfTuple ((v, τ) :: tl) (a, rest)) hlu hi rfl)
    · have hih := ih hnd_tl rest
      dsimp only [readTuple]
      have hcongr : ∀ {ts : List InputTy} (xs : Fin ts.length → Var)
          (h1 : ∀ i, (inputCtx ((v, τ) :: tl)).lookup (xs i) = some ts[i].toTy)
          (h2 : ∀ i, (inputCtx tl).lookup (xs i) = some ts[i].toTy),
          (∀ i, xs i ≠ v) →
          readTuple xs h1 (stateOfTuple ((v, τ) :: tl) (a, rest)) =
            readTuple xs h2 (stateOfTuple tl rest) := by
        intro ts; induction ts with
        | nil => intro _ _ _ _; rfl
        | cons τ' rest' ih' =>
          intro xs h1 h2 hne
          refine Prod.ext ?_ (ih' (fun i ↦ xs i.succ) (fun i ↦ h1 i.succ)
            (fun i ↦ h2 i.succ) (fun i ↦ hne i.succ))
          dsimp only [readTuple]
          obtain ⟨j, hj, hget⟩ := Ctx.indexOf_eq_some_of_lookup (h2 ⟨0, by simp⟩)
          have hne0 : xs ⟨0, by simp⟩ ≠ v := hne ⟨0, by simp⟩
          have hj_lt : j.val + 1 < (inputCtx ((v, τ) :: tl)).length := by
            have := j.isLt; simp only [inputCtx_def, List.length_map,
              List.length_cons] at this ⊢; omega
          have hj' : (inputCtx ((v, τ) :: tl)).indexOf (xs ⟨0, by simp⟩) =
              some ⟨j.val + 1, hj_lt⟩ := by
            change Ctx.indexOf ((v, τ.toTy) :: inputCtx tl) (xs ⟨0, by simp⟩) = _
            rw [Ctx.indexOf_cons]
            simp only [hne0, ↓reduceIte, hj, Option.map_some]; rfl
          have hτeq : (inputCtx tl)[j].2 = τ'.toTy := congrArg Prod.snd hget
          rw [State.getVar_eq_at _ (h1 ⟨0, by simp⟩) hj' hτeq,
            State.getVar_eq_at _ (h2 ⟨0, by simp⟩) hj hτeq]
          rfl
      have hne_all : ∀ i : Fin (tl.map Prod.snd).length,
          (tl[i.val]'(by simpa using i.isLt)).1 ≠ v := fun i heq ↦ by
        have hnot := (List.nodup_cons.mp hnd).1
        apply hnot
        refine List.mem_map.mpr ⟨((tl[i.val]'(by simpa using i.isLt)).1,
          (tl[i.val]'(by simpa using i.isLt)).2.toTy), ?_, heq⟩
        simp only [List.mem_map]
        exact ⟨tl[i.val]'(by simpa using i.isLt), List.getElem_mem _, rfl⟩
      exact (hcongr _ _ _ hne_all).trans hih

theorem readTuple_stateOfPrecTuple (p : Var) (inputs : List (Var × InputTy))
    (hnd : Ctx.NoDup ((p, Ty.int) :: inputCtx inputs)) (pv : ℤ)
    (args : TupleVal (inputs.map Prod.snd)) :
    readTuple (fun i : Fin (inputs.map Prod.snd).length ↦ (inputs[i.val]'(by simpa using i.isLt)).1)
      (fun i ↦ by
        let Γp : Ctx := (p, Ty.int) :: inputCtx inputs
        let j : Fin Γp.length := ⟨i.val + 1, by
          have hi : i.val < inputs.length := by simpa using i.isLt
          simp only [Γp, inputCtx_def, List.length_cons, List.length_map]; omega⟩
        have hidx := Ctx.indexOf_getElem_of_noDup hnd j
        have hlu := Ctx.lookup_eq_some_of_indexOf hidx
        simpa [Γp, inputCtx_def, j] using hlu)
      (stateOfPrecTuple p inputs (pv, args)) = args := by
  let Γp : Ctx := (p, Ty.int) :: inputCtx inputs
  have hnd_in : (inputCtx inputs).NoDup := (List.nodup_cons.mp hnd).2
  have hcongr : ∀ {ts : List InputTy} (xs : Fin ts.length → Var)
      (h1 : ∀ i, Γp.lookup (xs i) = some ts[i].toTy)
      (h2 : ∀ i, (inputCtx inputs).lookup (xs i) = some ts[i].toTy),
      (∀ i, xs i ≠ p) →
      readTuple xs h1 (stateOfPrecTuple p inputs (pv, args)) =
        readTuple xs h2 (stateOfTuple inputs args) := by
    intro ts; induction ts with
    | nil => intro _ _ _ _; rfl
    | cons τ' rest' ih' =>
      intro xs h1 h2 hne
      refine Prod.ext ?_ (ih' (fun i ↦ xs i.succ) (fun i ↦ h1 i.succ)
        (fun i ↦ h2 i.succ) (fun i ↦ hne i.succ))
      dsimp only [readTuple]
      obtain ⟨j, hj, hget⟩ := Ctx.indexOf_eq_some_of_lookup (h2 ⟨0, by simp⟩)
      have hne0 : xs ⟨0, by simp⟩ ≠ p := hne ⟨0, by simp⟩
      have hj' : Γp.indexOf (xs ⟨0, by simp⟩) =
          some ⟨j.val + 1, by simp only [Γp, List.length_cons]; omega⟩ := by
        change Ctx.indexOf ((p, Ty.int) :: inputCtx inputs) (xs ⟨0, by simp⟩) = _
        rw [Ctx.indexOf_cons]
        simp only [hne0, ↓reduceIte, hj, Option.map_some]; rfl
      have hτeq : (inputCtx inputs)[j].2 = τ'.toTy := congrArg Prod.snd hget
      rw [State.getVar_eq_at _ (h1 ⟨0, by simp⟩) hj' hτeq,
        State.getVar_eq_at _ (h2 ⟨0, by simp⟩) hj hτeq]
      rfl
  have hne_all : ∀ i : Fin (inputs.map Prod.snd).length,
      (inputs[i.val]'(by simpa using i.isLt)).1 ≠ p := fun i heq ↦ by
    have hnot := (List.nodup_cons.mp hnd).1
    apply hnot
    refine List.mem_map.mpr ⟨((inputs[i.val]'(by simpa using i.isLt)).1,
      (inputs[i.val]'(by simpa using i.isLt)).2.toTy), ?_, heq⟩
    exact List.mem_map.mpr ⟨inputs[i.val]'(by simpa using i.isLt), List.getElem_mem _, rfl⟩
  exact (hcongr _ _ _ hne_all).trans (readTuple_stateOfTuple inputs hnd_in args)

theorem decodeNatList_def (n : ℕ) :
    decodeNatList n = (Encodable.decode (α := List ℕ) n).getD [] := rfl

theorem inputCoordPred_int (z : ℤ) (k c : ℕ) :
    inputCoordPred .int z k c ↔ c = encodeInt z := Iff.rfl

theorem inputCoordPred_real (x : ℝ) (k c : ℕ) :
    inputCoordPred .real x k c ↔
      |x - (decodeInt c : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| ≤ (2 : ℝ) ^ (-(k : ℤ)) := Iff.rfl

theorem inputCoordPred_realArr (n : ℕ+) (arr : Fin n.val → ℝ) (idx c : ℕ) :
    inputCoordPred (.realArr n) arr idx c ↔
      if h : idx.unpair.1 < n.val then
        |arr ⟨idx.unpair.1, h⟩ - (decodeInt c : ℝ) * (2 : ℝ) ^ (-(idx.unpair.2 : ℤ))| ≤
          (2 : ℝ) ^ (-(idx.unpair.2 : ℤ))
      else c = 0 := Iff.rfl

theorem tupleCoordPred_nil (u : TupleVal []) (idx c : ℕ) :
    tupleCoordPred [] u idx c ↔ c = 0 := Iff.rfl

theorem tupleCoordPred_cons (τ : InputTy) (rest : List InputTy) (args : TupleVal (τ :: rest))
    (idx c : ℕ) :
    tupleCoordPred (τ :: rest) args idx c ↔
      if idx.bodd then tupleCoordPred rest args.2 idx.div2 c
      else inputCoordPred τ args.1 idx.div2 c := Iff.rfl

end Papers.arxiv_1608_05787
