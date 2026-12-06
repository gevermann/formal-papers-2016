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

public import Papers.arxiv_1608_05787.WhileLimitComputability

import Mathlib.Tactic.Linarith

/-!
# Semantic States, Primitive Interpretations, and Executable Typing (`Definition 4.1`)

Formalizes semantic states `State Γ`, their representation `stateRep Γ`, state operations and
Type-2 computability, primitive extension interpretations `ExtInterp sig` (`Convention 3.1`),
and executable type/context inference `inferTy` / `inferCmdCtx` proved equivalent to `HasType` /
`CmdWellFormed` for `arXiv:1608.05787v10` (`lmcs_final.tex`).

## Main declarations

- `Papers.arxiv_1608_05787.State`, `stateRep`, `State.getVar`, `State.setVar`, `State.extend`,
  `State.restrictEq`, `stateOfTuple`, `stateOfPrecTuple`.
- `Papers.arxiv_1608_05787.ExtInterp`, `ExtInterp.IsComputable`.
- `Papers.arxiv_1608_05787.inferTy`, `inferTy_eq_some_iff_hasType`,
  `inferCmdCtx`, `inferCmdCtx_eq_some_iff_cmdWellFormed`.
-/

@[expose] public section

open Computability Weihrauch

namespace Papers.arxiv_1608_05787

/-! ### 1. States, Context Manipulations, and Their Computability (`Definition 4.1`) -/

/-- Semantic state `σ ∈ ⟦Γ⟧ = ⟦τ₁⟧ × ⋯ × ⟦τ_d⟧` (`Definition 4.1(2–3)`). -/
abbrev State (Γ : Ctx) : Type := ∀ i : Fin Γ.length, (Γ[i].2).Val

/-- Representation of `State Γ` induced by `finRep` and `tyRep`. -/
noncomputable def stateRep (Γ : Ctx) : Representation (State Γ) :=
  finRep fun i : Fin Γ.length ↦ tyRep Γ[i].2

theorem Ctx.indexOf_append_left {Γ Δ : Ctx} {x : Var} {j : Fin Γ.length}
    (hj : Γ.indexOf x = some j) :
    (Γ ++ Δ).indexOf x = some ⟨j.val, by simp; omega⟩ := by
  induction Γ with
  | nil => simp [Ctx.indexOf_nil] at hj
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [List.cons_append, Ctx.indexOf_cons] at hj ⊢
    split_ifs at hj ⊢ with hxy
    · cases hj; rfl
    · rcases Option.map_eq_some_iff.mp hj with ⟨k, hk, rfl⟩
      rw [ih hk]; rfl

theorem Ctx.indexOf_concat_self {Γ : Ctx} {x : Var} {τ : Ty} (hx : x ∉ Γ.dom) :
    (Γ ++ [(x, τ)]).indexOf x = some ⟨Γ.length, by simp⟩ := by
  induction Γ with
  | nil => simp [Ctx.indexOf_cons]
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    simp only [Ctx.dom_def, List.map_cons, List.mem_cons, not_or] at hx
    simp only [List.cons_append, Ctx.indexOf_cons, hx.1, ↓reduceIte, ih hx.2]
    rfl

/-- Look up the value of a variable `x` with `Γ.lookup x = some τ` in a state `σ : State Γ`. -/
def State.getVar {Γ : Ctx} (σ : State Γ) {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) : τ.Val :=
  match h : Γ.indexOf x with
  | some i =>
    have heq : Γ[i].2 = τ := by
      have hspec := (Ctx.indexOf_spec h).2
      exact Option.some.inj (hspec.symm.trans hx)
    heq ▸ σ i
  | none =>
    absurd h (by
      obtain ⟨i, hi, _⟩ := Ctx.indexOf_eq_some_of_lookup hx
      rw [hi]; exact Option.some_ne_none i)

/-- Update the value of a variable `x` with `Γ.lookup x = some τ` in a state `σ : State Γ`. -/
def State.setVar {Γ : Ctx} (σ : State Γ) {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ)
    (v : τ.Val) : State Γ :=
  match h : Γ.indexOf x with
  | some i =>
    have heq : τ = Γ[i].2 := by
      have hspec := (Ctx.indexOf_spec h).2
      exact Option.some.inj (hx.symm.trans hspec)
    Function.update σ i (heq ▸ v)
  | none => σ

/-- Extend `σ : State Γ` with a newly declared binding `(x, τ)` having value `v : τ.Val`. -/
def State.extend {Γ : Ctx} (σ : State Γ) (x : Var) {τ : Ty} (v : τ.Val) :
    State (Γ ++ [(x, τ)]) := fun i ↦
  if h : i.val < Γ.length then
    have heq : Γ[i.val] = (Γ ++ [(x, τ)])[i.val] :=
      (List.getElem_append_left h).symm
    (congrArg (fun p : Var × Ty ↦ p.2.Val) heq) ▸ σ ⟨i.val, h⟩
  else
    have hi : i.val = Γ.length := by
      have hlen : i.val < Γ.length + 1 := by simpa using i.isLt
      omega
    have heq : (x, τ) = (Γ ++ [(x, τ)])[i.val] := by simp [hi]
    (congrArg (fun p : Var × Ty ↦ p.2.Val) heq) ▸ v

/-- Restrict `σ : State Γ'` back to `State Γ` along a context-extension witness `∃ Δ, Γ' = Γ ++ Δ`
(`Definition 4.4`, `σ|_Γ`). -/
def State.restrictEq {Γ Γ' : Ctx} (h : ∃ Δ, Γ' = Γ ++ Δ) (σ : State Γ') : State Γ :=
  fun i ↦
    have hlt : i.val < Γ'.length := by rcases h with ⟨Δ, rfl⟩; simp; omega
    have heq : Γ'[i.val] = Γ[i.val] := by
      rcases h with ⟨Δ, rfl⟩; exact List.getElem_append_left i.isLt
    (congrArg (fun p : Var × Ty ↦ p.2.Val) heq) ▸ σ ⟨i.val, hlt⟩

theorem State.getVar_eq_at {Γ : Ctx} (σ : State Γ) {x : Var} {τ : Ty}
    (hx : Γ.lookup x = some τ) {i : Fin Γ.length} (hi : Γ.indexOf x = some i)
    (heq : Γ[i].2 = τ) :
    σ.getVar hx = heq ▸ σ i := by
  unfold State.getVar
  split
  next j hj =>
    have hij : j = i := Option.some.inj (hj.symm.trans hi)
    subst hij; rfl
  next hnone => rw [hi] at hnone; cases hnone

theorem State.setVar_eq_at {Γ : Ctx} (σ : State Γ) {x : Var} {τ : Ty}
    (hx : Γ.lookup x = some τ) {i : Fin Γ.length} (hi : Γ.indexOf x = some i)
    (heq : τ = Γ[i].2) (v : τ.Val) :
    σ.setVar hx v = Function.update σ i (heq ▸ v) := by
  unfold State.setVar
  split
  next j hj =>
    have hij : j = i := Option.some.inj (hj.symm.trans hi)
    subst hij; rfl
  next hnone => rw [hi] at hnone; cases hnone

theorem State.getVar_setVar_self {Γ : Ctx} (σ : State Γ) {x : Var} {τ : Ty}
    (hx : Γ.lookup x = some τ) (v : τ.Val) :
    (σ.setVar hx v).getVar hx = v := by
  obtain ⟨i, hi, hget⟩ := Ctx.indexOf_eq_some_of_lookup hx
  have heq : Γ[i].2 = τ := congrArg Prod.snd hget
  rw [State.getVar_eq_at _ hx hi heq, State.setVar_eq_at σ hx hi heq.symm v, Function.update_self]
  cases heq; rfl

theorem State.getVar_setVar_ne {Γ : Ctx} (σ : State Γ) {x y : Var} {τ σy : Ty}
    (hx : Γ.lookup x = some τ) (hy : Γ.lookup y = some σy) (hxy : x ≠ y) (v : τ.Val) :
    (σ.setVar hx v).getVar hy = σ.getVar hy := by
  obtain ⟨i, hi, hgeti⟩ := Ctx.indexOf_eq_some_of_lookup hx
  obtain ⟨j, hj, hgetj⟩ := Ctx.indexOf_eq_some_of_lookup hy
  have hij : j ≠ i := fun h ↦ by
    subst h
    exact hxy ((congrArg Prod.fst hgeti).symm.trans (congrArg Prod.fst hgetj))
  have heqi : Γ[i].2 = τ := congrArg Prod.snd hgeti
  have heqj : Γ[j].2 = σy := congrArg Prod.snd hgetj
  rw [State.getVar_eq_at _ hy hj heqj, State.setVar_eq_at σ hx hi heqi.symm v,
    Function.update_of_ne hij, State.getVar_eq_at σ hy hj heqj]

private lemma eqRec_heq_val {α : Type*} {P : α → Type*} {a b : α} (h : a = b) (x : P a) :
    (h ▸ x : P b) ≍ x := by
  subst h; rfl

private lemma cast_heq_val {A B : Type} (h : A = B) (x : A) :
    (h ▸ x : B) ≍ x := by
  subst h; rfl

theorem State.getVar_extend_left {Γ : Ctx} (σ : State Γ) {x y : Var} {τ σy : Ty}
    (hy : Γ.lookup y = some σy) (v : τ.Val) :
    (σ.extend x v).getVar (Ctx.lookup_append_left (Δ := [(x, τ)]) hy) = σ.getVar hy := by
  obtain ⟨j, hj, hgetj⟩ := Ctx.indexOf_eq_some_of_lookup hy
  have hj_ext := Ctx.indexOf_append_left (Δ := [(x, τ)]) hj
  have heqj : Γ[j].2 = σy := congrArg Prod.snd hgetj
  have hget_ext : (Γ ++ [(x, τ)])[j.val]'(by simp) = Γ[j.val] :=
    List.getElem_append_left j.isLt
  have heq_ext :
      (Γ ++ [(x, τ)])[(⟨j.val, by simp⟩ : Fin (Γ ++ [(x, τ)]).length)].2 = σy :=
    (congrArg Prod.snd hget_ext).trans heqj
  rw [State.getVar_eq_at _ _ hj_ext heq_ext, State.getVar_eq_at σ hy hj heqj]
  dsimp only [State.extend]
  rw [dite_eq_left j.isLt]
  exact eq_of_heq ((eqRec_heq_val _ _).trans ((cast_heq_val _ _).trans (eqRec_heq_val _ _).symm))

theorem State.getVar_extend_self {Γ : Ctx} (σ : State Γ) {x : Var} {τ : Ty}
    (hx : x ∉ Γ.dom) (v : τ.Val) :
    (σ.extend x v).getVar (Ctx.lookup_concat_self hx) = v := by
  have hj := Ctx.indexOf_concat_self (τ := τ) hx
  have heq : (Γ ++ [(x, τ)])[(⟨Γ.length, by simp⟩ : Fin (Γ ++ [(x, τ)]).length)].2 = τ := by simp
  rw [State.getVar_eq_at _ _ hj heq]
  dsimp only [State.extend]
  have hnot : ¬ Γ.length < Γ.length := Nat.lt_irrefl _
  rw [dite_eq_right hnot]
  exact eq_of_heq ((eqRec_heq_val _ _).trans (cast_heq_val _ _))

theorem State.restrictEq_getVar {Γ Γ' : Ctx} (h : ∃ Δ, Γ' = Γ ++ Δ) (σ : State Γ')
    {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) (hx' : Γ'.lookup x = some τ) :
    (State.restrictEq h σ).getVar hx = σ.getVar hx' := by
  rcases h with ⟨Δ, rfl⟩
  obtain ⟨j, hj, hgetj⟩ := Ctx.indexOf_eq_some_of_lookup hx
  have hj' := Ctx.indexOf_append_left (Δ := Δ) hj
  have heqj : Γ[j].2 = τ := congrArg Prod.snd hgetj
  have hget_ext : (Γ ++ Δ)[j.val]'(by simp; omega) = Γ[j.val] :=
    List.getElem_append_left j.isLt
  have heq' : (Γ ++ Δ)[(⟨j.val, by simp; omega⟩ : Fin (Γ ++ Δ).length)].2 = τ :=
    (congrArg Prod.snd hget_ext).trans heqj
  rw [State.getVar_eq_at _ hx hj heqj, State.getVar_eq_at σ hx' hj' heq']
  dsimp only [State.restrictEq]
  exact eq_of_heq ((eqRec_heq_val _ _).trans ((cast_heq_val _ _).trans (eqRec_heq_val _ _).symm))

theorem State.restrictEq_extend {Γ : Ctx} (σ : State Γ) (x : Var) {τ : Ty} (v : τ.Val) :
    State.restrictEq ⟨[(x, τ)], rfl⟩ (σ.extend x v) = σ := by
  ext i
  dsimp only [State.restrictEq, State.extend]
  rw [dite_eq_left i.isLt]
  exact eq_of_heq ((cast_heq_val _ _).trans (cast_heq_val _ _))

/-- Computability of `State.getVar`. -/
theorem isComputablePartial_getVar {Γ : Ctx} {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) :
    IsComputablePartial (stateRep Γ) (tyRep τ) (fun σ ↦ .val (σ.getVar hx)) := by
  obtain ⟨i, hi, hget⟩ := Ctx.indexOf_eq_some_of_lookup hx
  have heq : Γ[i].2 = τ := congrArg Prod.snd hget
  have hproj := isComputablePartial_semprojFin (fun j : Fin Γ.length ↦ tyRep Γ[j].2) i
  have hfun : (fun σ : State Γ ↦ Flat.val (σ.getVar hx)) = fun σ ↦ Flat.val (heq ▸ σ i) := by
    funext σ; rw [State.getVar_eq_at σ hx hi heq]
  rw [hfun]
  cases heq
  exact hproj

/-- Computability of `State.setVar`. -/
theorem isComputablePartial_setVar {Γ : Ctx} {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) :
    IsComputablePartial ((stateRep Γ).prod (tyRep τ)) (stateRep Γ)
      (fun p ↦ .val (p.1.setVar hx p.2)) := by
  obtain ⟨i, hi, hget⟩ := Ctx.indexOf_eq_some_of_lookup hx
  have heq : τ = Γ[i].2 := (congrArg Prod.snd hget).symm
  have hupd := isComputablePartial_semupdateFin (fun j : Fin Γ.length ↦ tyRep Γ[j].2) i
  have hfun : (fun p : State Γ × τ.Val ↦ Flat.val (p.1.setVar hx p.2)) =
      fun p ↦ Flat.val (Function.update p.1 i (heq ▸ p.2)) := by
    funext p; rw [State.setVar_eq_at p.1 hx hi heq p.2]
  rw [hfun]
  cases heq
  exact hupd

private theorem isComputablePartial_of_idxReindex {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {g : X → Y}
    (n : ℕ) (idxMap : ℕ → ℕ) (hidx_comp : Computable idxMap)
    (hreal : ∀ p x, x ∈ δX p →
      g x ∈ δY (fun idx ↦ if idx.unpair.1 < n then p (idxMap idx) else 0)) :
    IsComputablePartial δX δY (fun x ↦ .val (g x)) := by
  let step : List ℕ → ℕ → Option ℕ := fun w idx ↦
    if idx.unpair.1 < n then w[idxMap idx]? else some 0
  have hcomp : Computable₂ step := by
    have hlt : ComputablePred fun p : List ℕ × ℕ ↦ p.2.unpair.1 < n :=
      Computable.computablePred
        (Primrec.nat_lt.decide.to_comp.comp
          (Computable.fst.comp (Computable.unpair.comp Computable.snd)) (Computable.const n))
    exact (computable_ite hlt
      (Computable.list_getElem?.comp Computable.fst (hidx_comp.comp Computable.snd))
      (Computable.const (some 0))).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv idx b hb ↦ by
    dsimp only [step] at hb ⊢
    split_ifs at hb ⊢
    · exact isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp idxMap) huv hb
    · exact hb
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hcomp, hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    fun p x y hxp hy ↦ ?_⟩
  cases hy
  refine ⟨fun idx ↦ if idx.unpair.1 < n then p (idxMap idx) else 0,
    hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun idx ↦ ⟨idxMap idx + 1, ?_⟩,
    hreal p x hxp⟩
  dsimp only [step]; split_ifs <;> simp

/-- Computability of `State.extend`. -/
theorem isComputablePartial_extend {Γ : Ctx} (x : Var) (τ : Ty) :
    IsComputablePartial ((stateRep Γ).prod (tyRep τ)) (stateRep (Γ ++ [(x, τ)]))
      (fun p ↦ .val (p.1.extend x p.2)) := by
  let n := Γ.length
  let idxMap : ℕ → ℕ := fun idx ↦
    if idx.unpair.1 < n then 2 * idx
    else if idx.unpair.1 = n then 2 * idx.unpair.2 + 1
    else 0
  have hidx_comp : Computable idxMap := by
    have hlt : ComputablePred fun idx : ℕ ↦ idx.unpair.1 < n :=
      Computable.computablePred
        (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const n))
    have heq : ComputablePred fun idx : ℕ ↦ idx.unpair.1 = n :=
      Computable.computablePred
        (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const n))
    exact computable_ite hlt
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
      (computable_ite heq
        (Computable.succ.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Computable.snd.comp Computable.unpair)))
        (Computable.const 0))
  refine isComputablePartial_of_idxReindex (n + 1) idxMap hidx_comp fun p sv hsv ↦ ?_
  rcases sv with ⟨σ, v⟩
  obtain ⟨hσ, hv⟩ := Representation.mem_prod_iff.mp hsv
  rw [← fstStream_eq_evenSubseq, stateRep, mem_finRep_iff] at hσ
  rw [← sndStream_eq_oddSubseq] at hv
  refine mem_finRep_iff.mpr ⟨fun j ↦ ?_, fun k hk m ↦ ?_⟩
  · dsimp only [State.extend]
    by_cases hj : j.val < Γ.length
    · rw [dite_eq_left hj]
      have hStream : untupleStream (fun idx ↦ if idx.unpair.1 < n + 1 then p (idxMap idx) else 0)
          j.val = untupleStream (fstStream p) j.val := by
        ext m; simp [idxMap, n, hj, Nat.le_of_lt hj, fstStream_apply]
      rw [hStream]
      have heq : Γ[j.val] = (Γ ++ [(x, τ)])[j.val] := (List.getElem_append_left hj).symm
      have hmem := hσ.1 ⟨j.val, hj⟩
      have htrans : ∀ {a b : Var × Ty} (h : a = b) (u : a.2.Val) (q : ℕ → ℕ),
          u ∈ tyRep a.2 q →
          (congrArg (fun p : Var × Ty ↦ p.2.Val) h ▸ u) ∈ tyRep b.2 q := by
        intro a b h u q hu; subst h; exact hu
      exact htrans heq (σ ⟨j.val, hj⟩) _ hmem
    · rw [dite_eq_right hj]
      have hjeq : j.val = Γ.length := by
        have hlen : j.val < Γ.length + 1 := by simpa using j.isLt
        omega
      have hStream : untupleStream (fun idx ↦ if idx.unpair.1 < n + 1 then p (idxMap idx) else 0)
          j.val = sndStream p := by
        ext m; simp [idxMap, n, hjeq, sndStream_apply]
      rw [hStream]
      have heq : (x, τ) = (Γ ++ [(x, τ)])[j.val] := by simp [hjeq]
      have htrans : ∀ {a b : Var × Ty} (h : a = b) (u : a.2.Val) (q : ℕ → ℕ),
          u ∈ tyRep a.2 q →
          (congrArg (fun p : Var × Ty ↦ p.2.Val) h ▸ u) ∈ tyRep b.2 q := by
        intro a b h u q hu; subst h; exact hu
      exact htrans heq v _ hv
  · have hkn : ¬ k ≤ n := by simp [n] at hk ⊢; omega
    simp [n, hkn]

/-- Computability of `State.restrictEq`. -/
theorem isComputablePartial_restrictEq {Γ Γ' : Ctx} (h : ∃ Δ, Γ' = Γ ++ Δ) :
    IsComputablePartial (stateRep Γ') (stateRep Γ) (fun σ ↦ .val (State.restrictEq h σ)) := by
  let n := Γ.length
  refine isComputablePartial_of_idxReindex n id Computable.id fun p σ hσp ↦ ?_
  rw [stateRep, mem_finRep_iff] at hσp
  refine mem_finRep_iff.mpr ⟨fun i ↦ ?_, fun k hk m ↦ ?_⟩
  · have hStream : untupleStream (fun idx ↦ if idx.unpair.1 < n then p (id idx) else 0) i.val =
        untupleStream p i.val := by
      ext m; simp [n, i.isLt]
    rw [hStream]
    dsimp only [State.restrictEq]
    have hlt : i.val < Γ'.length := by rcases h with ⟨Δ, rfl⟩; simp; omega
    have heq : Γ'[i.val] = Γ[i.val] := by
      rcases h with ⟨Δ, rfl⟩; exact List.getElem_append_left i.isLt
    have hmem := hσp.1 ⟨i.val, hlt⟩
    have htrans : ∀ {a b : Var × Ty} (he : a = b) (u : a.2.Val) (q : ℕ → ℕ),
        u ∈ tyRep a.2 q →
        (congrArg (fun p : Var × Ty ↦ p.2.Val) he ▸ u) ∈ tyRep b.2 q := by
      intro a b he u q hu; subst he; exact hu
    exact htrans heq (σ ⟨i.val, hlt⟩) _ hmem
  · simp [n, not_lt.mpr hk]

/-- Build an initial state `State (inputCtx inputs)` from an input tuple `TupleVal`. -/
def stateOfTuple : (inputs : List (Var × InputTy)) →
    TupleVal (inputs.map Prod.snd) → State (inputCtx inputs)
  | [], _ => fun i ↦ Fin.elim0 i
  | (_, _) :: rest, (v, vs) => fun i ↦
    match i with
    | ⟨0, _⟩ => v
    | ⟨k + 1, hk⟩ => stateOfTuple rest vs ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Build an initial real-program state `State ((p, .int) :: inputCtx inputs)` from
`(prec, args)`. -/
def stateOfPrecTuple (p : Var) (inputs : List (Var × InputTy))
    (arg : ℤ × TupleVal (inputs.map Prod.snd)) :
    State ((p, Ty.int) :: inputCtx inputs) := fun i ↦
  match i with
  | ⟨0, _⟩ => arg.1
  | ⟨k + 1, hk⟩ => stateOfTuple inputs arg.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Computability of cons-ing a head value onto a `State`. -/
private theorem isComputablePartial_consState {x : Var} {τ : Ty} {Γ : Ctx} :
    IsComputablePartial ((tyRep τ).prod (stateRep Γ)) (stateRep ((x, τ) :: Γ))
      (fun p ↦ .val fun i ↦
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨k + 1, hk⟩ => p.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩) := by
  let n := Γ.length + 1
  let idxMap : ℕ → ℕ := fun idx ↦
    if idx.unpair.1 = 0 then 2 * idx.unpair.2
    else if idx.unpair.1 < n then 2 * Nat.pair (idx.unpair.1 - 1) idx.unpair.2 + 1
    else 0
  have hidx_comp : Computable idxMap := by
    have h0 : ComputablePred fun idx : ℕ ↦ idx.unpair.1 = 0 :=
      Computable.computablePred
        (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const 0))
    have hlt : ComputablePred fun idx : ℕ ↦ idx.unpair.1 < n :=
      Computable.computablePred
        (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const n))
    exact computable_ite h0
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.unpair))
      (computable_ite hlt
        (Computable.succ.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Primrec₂.natPair.to_comp.comp
              (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.unpair)
                (Computable.const 1))
              (Computable.snd.comp Computable.unpair))))
        (Computable.const 0))
  refine isComputablePartial_of_idxReindex n idxMap hidx_comp fun p vσ hvσ ↦ ?_
  rcases vσ with ⟨v, σ⟩
  obtain ⟨hv, hσ⟩ := Representation.mem_prod_iff.mp hvσ
  rw [← fstStream_eq_evenSubseq] at hv
  rw [← sndStream_eq_oddSubseq, stateRep, mem_finRep_iff] at hσ
  refine mem_finRep_iff.mpr ⟨fun i ↦ ?_, fun k hk m ↦ ?_⟩
  · rcases i with ⟨_ | k, hk⟩
    · have hStream : untupleStream (fun idx ↦ if idx.unpair.1 < n then p (idxMap idx) else 0) 0 =
          fstStream p := by
        ext m; simp [idxMap, n, fstStream_apply]
      rw [hStream]; exact hv
    · have hk' : k < Γ.length := Nat.lt_of_succ_lt_succ hk
      have hStream : untupleStream (fun idx ↦ if idx.unpair.1 < n then p (idxMap idx) else 0)
          (k + 1) = untupleStream (sndStream p) k := by
        ext m; simp [idxMap, n, hk', sndStream_apply]
      rw [hStream]; exact hσ.1 ⟨k, hk'⟩
  · have hkn : ¬ k ≤ Γ.length := by simp at hk; omega
    simp [n, hkn]

theorem isComputablePartial_stateOfTuple (inputs : List (Var × InputTy)) :
    IsComputablePartial (tupleRep (inputs.map Prod.snd)) (stateRep (inputCtx inputs))
      (fun v ↦ .val (stateOfTuple inputs v)) := by
  induction inputs with
  | nil =>
    refine ⟨fun _ ↦ Part.some (fun _ ↦ 0), IsType2Computable.const (Computable.const 0),
      fun p u y _ hy ↦ ?_⟩
    cases hy
    exact ⟨fun _ ↦ 0, Part.mem_some _, mem_finRep_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun _ _ _ ↦ rfl⟩⟩
  | cons hd rest ih =>
    rcases hd with ⟨x, τ⟩
    have hf1 : IsComputablePlotkin (tupleRep ((x, τ) :: rest |>.map Prod.snd)) (tyRep τ.toTy)
        (fun p ↦ PlotkinFlat.pure p.1) :=
      isComputablePlotkin_embed
        (isComputablePartial_of_isComputableMap_total (isComputableMap_fst _ _))
    have hf2 : IsComputablePlotkin (tupleRep ((x, τ) :: rest |>.map Prod.snd))
        (stateRep (inputCtx rest)) (fun p ↦ PlotkinFlat.pure (stateOfTuple rest p.2)) := by
      have h := isComputablePlotkin_ext
        (isComputablePlotkin_embed
          (isComputablePartial_of_isComputableMap_total
            (isComputableMap_snd (inputTyRep τ) (tupleRep (rest.map Prod.snd)))))
        (isComputablePlotkin_embed ih)
      have heq : (fun p : TupleVal (((x, τ) :: rest).map Prod.snd) ↦
          PlotkinFlat.ext (PlotkinFlat.embed fun v ↦ Flat.val (stateOfTuple rest v))
            (PlotkinFlat.embed (fun q : τ.toTy.Val × TupleVal (rest.map Prod.snd) ↦ Flat.val q.2)
              p)) = fun p ↦ PlotkinFlat.pure (stateOfTuple rest p.2) := by
        funext p; apply PlotkinFlat.ext_set; intro c
        cases c with
        | bot => rw [PlotkinFlat.bot_mem_ext_iff]; simp
        | val s => rw [PlotkinFlat.val_mem_ext_iff]; simp
      exact heq ▸ h
    have hcons := isComputablePlotkin_extPair hf1 hf2
      (isComputablePlotkin_embed (isComputablePartial_consState (x := x) (τ := τ.toTy)
        (Γ := inputCtx rest)))
    obtain ⟨F, hF, hreal⟩ := hcons
    refine ⟨F, hF, fun p xy y hxy hy ↦ ?_⟩
    cases hy
    obtain ⟨q, hqp, s, hs, hsq⟩ := hreal hxy (by
      change Flat.bot ∉ PlotkinFlat.extPair _ (PlotkinFlat.pure xy.1)
        (PlotkinFlat.pure (stateOfTuple rest xy.2))
      rw [PlotkinFlat.bot_mem_extPair_iff]; simp)
    change Flat.val s ∈ PlotkinFlat.extPair _ (PlotkinFlat.pure xy.1)
      (PlotkinFlat.pure (stateOfTuple rest xy.2)) at hs
    rw [PlotkinFlat.val_mem_extPair_iff] at hs
    rcases hs with ⟨a, b, ha, hb, hval⟩
    have ha' : a = xy.1 := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp ha)
    have hb' : b = stateOfTuple rest xy.2 := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hb)
    subst ha' hb'
    have hs_eq : ∀ i : Fin (((x, τ.toTy) :: inputCtx rest).length),
        s i = stateOfTuple ((x, τ) :: rest) xy i := by
      simp only [PlotkinFlat.embed_def] at hval
      have hval' : s = _ := Flat.val.inj (Set.mem_singleton_iff.mp hval)
      intro i; rw [hval']; rcases i with ⟨_ | k, hk⟩ <;> rfl
    exact ⟨q, hqp, (funext hs_eq) ▸ hsq⟩

theorem isComputablePartial_stateOfPrecTuple (p : Var) (inputs : List (Var × InputTy)) :
    IsComputablePartial (intRep.prod (tupleRep (inputs.map Prod.snd)))
      (stateRep ((p, Ty.int) :: inputCtx inputs))
      (fun arg ↦ .val (stateOfPrecTuple p inputs arg)) := by
  have hf1 : IsComputablePlotkin (intRep.prod (tupleRep (inputs.map Prod.snd))) (tyRep .int)
      (fun a ↦ PlotkinFlat.pure a.1) :=
    isComputablePlotkin_embed
      (isComputablePartial_of_isComputableMap_total (isComputableMap_fst _ _))
  have hf2 : IsComputablePlotkin (intRep.prod (tupleRep (inputs.map Prod.snd)))
      (stateRep (inputCtx inputs)) (fun a ↦ PlotkinFlat.pure (stateOfTuple inputs a.2)) := by
    have h := isComputablePlotkin_ext
      (isComputablePlotkin_embed
        (isComputablePartial_of_isComputableMap_total
          (isComputableMap_snd intRep (tupleRep (inputs.map Prod.snd)))))
      (isComputablePlotkin_embed (isComputablePartial_stateOfTuple inputs))
    have heq : (fun a : ℤ × TupleVal (inputs.map Prod.snd) ↦
        PlotkinFlat.ext (PlotkinFlat.embed fun v ↦ Flat.val (stateOfTuple inputs v))
          (PlotkinFlat.embed (fun q : ℤ × TupleVal (inputs.map Prod.snd) ↦ Flat.val q.2) a)) =
        fun a ↦ PlotkinFlat.pure (stateOfTuple inputs a.2) := by
      funext a; apply PlotkinFlat.ext_set; intro c
      cases c with
      | bot => rw [PlotkinFlat.bot_mem_ext_iff]; simp
      | val s => rw [PlotkinFlat.val_mem_ext_iff]; simp
    exact heq ▸ h
  have hcons := isComputablePlotkin_extPair hf1 hf2
    (isComputablePlotkin_embed (isComputablePartial_consState (x := p) (τ := .int)
      (Γ := inputCtx inputs)))
  obtain ⟨F, hF, hreal⟩ := hcons
  refine ⟨F, hF, fun q arg y harg hy ↦ ?_⟩
  cases hy
  obtain ⟨r, hrq, s, hs, hsr⟩ := hreal harg (by
    change Flat.bot ∉ PlotkinFlat.extPair _ (PlotkinFlat.pure arg.1)
      (PlotkinFlat.pure (stateOfTuple inputs arg.2))
    rw [PlotkinFlat.bot_mem_extPair_iff]; simp)
  change Flat.val s ∈ PlotkinFlat.extPair _ (PlotkinFlat.pure arg.1)
    (PlotkinFlat.pure (stateOfTuple inputs arg.2)) at hs
  rw [PlotkinFlat.val_mem_extPair_iff] at hs
  rcases hs with ⟨a, b, ha, hb, hval⟩
  have ha' : a = arg.1 := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp ha)
  have hb' : b = stateOfTuple inputs arg.2 := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hb)
  subst ha' hb'
  have hs_eq : ∀ i : Fin (((p, Ty.int) :: inputCtx inputs).length),
      s i = stateOfPrecTuple p inputs arg i := by
    simp only [PlotkinFlat.embed_def] at hval
    have hval' : s = _ := Flat.val.inj (Set.mem_singleton_iff.mp hval)
    intro i; rw [hval']; rcases i with ⟨_ | k, hk⟩ <;> rfl
  exact ⟨r, hrq, (funext hs_eq) ▸ hsr⟩

/-! ### 2. Primitive Operator Interpretations (`Convention 3.1`) -/

/-- Semantic interpretation of a primitive extension signature `(F, G)` (`Convention 3.1`). -/
structure ExtInterp (sig : ExtSig) : Type where
  /-- Interpretation of each partial real primitive `f ∈ F`. -/
  evalF : ∀ idx : Fin sig.numF, TupleVal (sig.fArity idx) → Flat ℝ
  /-- Interpretation of each partial multi-valued integer primitive `g ∈ G`. -/
  evalG : ∀ idx : Fin sig.numG, TupleVal (sig.gArity idx) → PlotkinFlat ℤ

/-- Computability condition of `Convention 3.1` on an interpretation `I : ExtInterp sig`. -/
def ExtInterp.IsComputable {sig : ExtSig} (I : ExtInterp sig) : Prop :=
  (∀ idx : Fin sig.numF, IsComputablePartial (tupleRep (sig.fArity idx)) realRep (I.evalF idx)) ∧
  (∀ idx : Fin sig.numG, IsComputablePlotkin (tupleRep (sig.gArity idx)) intRep (I.evalG idx))

namespace ExtInterp

/-- Empty interpretation for `ERC₀ = ERC(∅, ∅)`. -/
def empty : ExtInterp ExtSig.empty where
  evalF := fun i ↦ Fin.elim0 i
  evalG := fun i ↦ Fin.elim0 i

theorem empty_isComputable : ExtInterp.empty.IsComputable :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Single unary real function interpretation for `ERC({f}, ∅)`. -/
def ofUnaryReal (f : ℝ → Flat ℝ) : ExtInterp ExtSig.ofUnaryReal where
  evalF := fun _ args ↦ f args.1
  evalG := fun i ↦ Fin.elim0 i

/-- Adjoin a new real function to an interpretation (`Section 5.1.1`). -/
def addF {sig : ExtSig} (I : ExtInterp sig) {arity : List InputTy}
    (f : TupleVal arity → Flat ℝ) : ExtInterp (sig.addF arity) where
  evalF := fun idx ↦
    if h : idx.val < sig.numF then
      have heq : (sig.addF arity).fArity idx = sig.fArity ⟨idx.val, h⟩ := by
        simp [ExtSig.addF_numF, ExtSig.addF_fArity, Fin.snoc,
          h]; rfl
      fun args ↦ I.evalF ⟨idx.val, h⟩ (heq ▸ args)
    else
      have heq : (sig.addF arity).fArity idx = arity := by
        have h' : idx.val = sig.numF := by have := idx.isLt; simp [ExtSig.addF_numF] at this; omega
        simp [ExtSig.addF_fArity, Fin.snoc,
          h']
      fun args ↦ f (heq ▸ args)
  evalG := I.evalG

/-- Adjoin a new integer multi-valued function to an interpretation (`Section 5.1.1`). -/
def addG {sig : ExtSig} (I : ExtInterp sig) {arity : List InputTy}
    (g : TupleVal arity → PlotkinFlat ℤ) : ExtInterp (sig.addG arity) where
  evalF := I.evalF
  evalG := fun idx ↦
    if h : idx.val < sig.numG then
      have heq : (sig.addG arity).gArity idx = sig.gArity ⟨idx.val, h⟩ := by
        simp [ExtSig.addG_numG, ExtSig.addG_gArity, Fin.snoc,
          h]; rfl
      fun args ↦ I.evalG ⟨idx.val, h⟩ (heq ▸ args)
    else
      have heq : (sig.addG arity).gArity idx = arity := by
        have h' : idx.val = sig.numG := by have := idx.isLt; simp [ExtSig.addG_numG] at this; omega
        simp [ExtSig.addG_gArity, Fin.snoc,
          h']
      fun args ↦ g (heq ▸ args)

theorem addF_isComputable {sig : ExtSig} {I : ExtInterp sig} (hI : I.IsComputable)
    {arity : List InputTy} {f : TupleVal arity → Flat ℝ}
    (hf : IsComputablePartial (tupleRep arity) realRep f) :
    (I.addF f).IsComputable := by
  have hrew : ∀ {a b : List InputTy} (h : a = b) (fn : TupleVal b → Flat ℝ),
      IsComputablePartial (tupleRep b) realRep fn →
      IsComputablePartial (tupleRep a) realRep (fun args ↦ fn (h ▸ args)) := fun h _ hfn ↦ by
    subst h; exact hfn
  refine ⟨fun idx ↦ ?_, hI.2⟩
  dsimp only [addF]
  split_ifs with h
  · exact hrew _ (I.evalF ⟨idx.val, h⟩) (hI.1 ⟨idx.val, h⟩)
  · exact hrew _ f hf

theorem addG_isComputable {sig : ExtSig} {I : ExtInterp sig} (hI : I.IsComputable)
    {arity : List InputTy} {g : TupleVal arity → PlotkinFlat ℤ}
    (hg : IsComputablePlotkin (tupleRep arity) intRep g) :
    (I.addG g).IsComputable := by
  have hrew : ∀ {a b : List InputTy} (h : a = b) (fn : TupleVal b → PlotkinFlat ℤ),
      IsComputablePlotkin (tupleRep b) intRep fn →
      IsComputablePlotkin (tupleRep a) intRep (fun args ↦ fn (h ▸ args)) := fun h _ hfn ↦ by
    subst h; exact hfn
  refine ⟨hI.1, fun idx ↦ ?_⟩
  dsimp only [addG]
  split_ifs with h
  · exact hrew _ (I.evalG ⟨idx.val, h⟩) (hI.2 ⟨idx.val, h⟩)
  · exact hrew _ g hg

end ExtInterp

/-! ### 3. Executable Type Inference Equivalent to `HasType` and `CmdWellFormed` -/

/-- Executable binary operator result type matching `BinTy`. -/
def inferBinOp : BinOp → Ty → Option Ty
  | .add, .real => some .real
  | .add, .int => some .int
  | .intLe, .int => some .kleene
  | .intEq, .int => some .kleene
  | .realLt, .real => some .kleene
  | .realMul, .real => some .real
  | .kland, .kleene => some .kleene
  | .klor, .kleene => some .kleene
  | _, _ => none

theorem inferBinOp_eq_some_iff {op : BinOp} {τ τ' : Ty} :
    inferBinOp op τ = some τ' ↔ BinTy op τ τ' := by
  constructor
  · intro h
    cases op <;> cases τ <;> simp only [inferBinOp, Option.some.injEq, reduceCtorEq] at h
    all_goals subst h; constructor
  · intro h; cases h <;> rfl

/-- Executable unary operator result type matching `UnTy`. -/
def inferUnOp : UnOp → Ty → Option Ty
  | .neg, .real => some .real
  | .neg, .int => some .int
  | .prec, .int => some .real
  | .kneg, .kleene => some .kleene
  | .inv, .real => some .real
  | _, _ => none

theorem inferUnOp_eq_some_iff {op : UnOp} {τ τ' : Ty} :
    inferUnOp op τ = some τ' ↔ UnTy op τ τ' := by
  constructor
  · intro h
    cases op <;> cases τ <;> simp only [inferUnOp, Option.some.injEq, reduceCtorEq] at h
    all_goals subst h; constructor
  · intro h; cases h <;> rfl

mutual
/-- Executable type inference `inferTy Γ t` matching `HasType Γ t τ`. -/
def inferTy {sig : ExtSig} (Γ : Ctx) : Term sig → Option Ty
  | .intLit _ => some .int
  | .kleeneLit _ => some .kleene
  | .arrLit ts =>
    if hn : 0 < ts.length then
      if inferAllTy Γ ts .real then some (.realArr ⟨ts.length, hn⟩) else none
    else none
  | .var x => Γ.lookup x
  | .arrGet t m =>
    match inferTy Γ t, inferTy Γ m with
    | some (.realArr _), some .int => some .real
    | _, _ => none
  | .binOp op t₁ t₂ =>
    match inferTy Γ t₁, inferTy Γ t₂ with
    | some τ₁, some τ₂ => if τ₁ = τ₂ then inferBinOp op τ₁ else none
    | _, _ => none
  | .unOp op t =>
    match inferTy Γ t with
    | some τ => inferUnOp op τ
    | none => none
  | .callF idx args =>
    if inferListTy Γ args (sig.fArity idx) then some .real else none
  | .callG idx args =>
    if inferListTy Γ args (sig.gArity idx) then some .int else none
  | .choose bs =>
    if inferAllTy Γ bs .kleene then some .int else none
  | .kond b u v =>
    match inferTy Γ b, inferTy Γ u, inferTy Γ v with
    | some .kleene, some .real, some .real => some .real
    | _, _, _ => none

/-- Check that every term in `ts` has inferred type `τ`. -/
def inferAllTy {sig : ExtSig} (Γ : Ctx) : List (Term sig) → Ty → Bool
  | [], _ => true
  | t :: rest, τ => decide (inferTy Γ t = some τ) && inferAllTy Γ rest τ

/-- Check that `args` matches the input-type list `tys` pointwise. -/
def inferListTy {sig : ExtSig} (Γ : Ctx) : List (Term sig) → List InputTy → Bool
  | [], [] => true
  | t :: rest, τ :: tys => decide (inferTy Γ t = some τ.toTy) && inferListTy Γ rest tys
  | _, _ => false
end

theorem inferTy_eq_some_iff_hasType {sig : ExtSig} {Γ : Ctx} :
    ∀ {t : Term sig} {τ : Ty}, inferTy Γ t = some τ ↔ HasType Γ t τ
  | .intLit k, τ => by
    simp only [inferTy, Option.some.injEq]
    exact ⟨fun h ↦ by subst h; exact .intLit k, fun h ↦ by cases h; rfl⟩
  | .kleeneLit b, τ => by
    simp only [inferTy, Option.some.injEq]
    exact ⟨fun h ↦ by subst h; exact .kleeneLit b, fun h ↦ by cases h; rfl⟩
  | .arrLit ts, τ => by
    have hall : ∀ (us : List (Term sig)), (∀ u ∈ us, ∀ τ', inferTy Γ u = some τ' ↔ HasType Γ u τ') →
        ∀ τ', inferAllTy Γ us τ' = true ↔ ∀ u ∈ us, HasType Γ u τ' := by
      intro us hus τ'
      induction us with
      | nil => simp [inferAllTy]
      | cons u rest ihr =>
        have ihu := hus u (by simp) τ'
        have ihrest := ihr (fun v hv ↦ hus v (by simp [hv]))
        simp [inferAllTy, ihu, ihrest]
    have hts := hall ts (fun u hu τ' ↦
      have hsz : sizeOf u < sizeOf (Term.arrLit ts) := by
        have := List.sizeOf_lt_of_mem hu; simp only [Term.arrLit.sizeOf_spec]; omega
      inferTy_eq_some_iff_hasType (t := u) (τ := τ')) .real
    unfold inferTy
    split_ifs with hn ha
    · simp only [Option.some.injEq]
      exact ⟨fun h ↦ by subst h; exact .arrLit hn (hts.mp ha), fun h ↦ by cases h; rfl⟩
    · simp only [false_iff]
      intro h; cases h with | arrLit _ hmem => exact ha (hts.mpr hmem)
    · simp only [false_iff]
      intro h; cases h with | arrLit hn' _ => exact hn hn'
  | .var x, τ => by
    simp only [inferTy]
    exact ⟨fun h ↦ .var h, fun h ↦ by cases h with | var hx => exact hx⟩
  | .arrGet t m, τ => by
    have iht : ∀ τ', inferTy Γ t = some τ' ↔ HasType Γ t τ' :=
      fun _ ↦ inferTy_eq_some_iff_hasType
    have ihm : ∀ τ', inferTy Γ m = some τ' ↔ HasType Γ m τ' :=
      fun _ ↦ inferTy_eq_some_iff_hasType
    unfold inferTy
    cases ht : inferTy Γ t with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with | arrGet _ ht' => rw [(iht _).mpr ht'] at ht; cases ht
    | some τt =>
      cases τt with
      | realArr n =>
        cases hm : inferTy Γ m with
        | none =>
          simp only [reduceCtorEq, false_iff]
          intro h; cases h with | arrGet hm' _ => rw [(ihm _).mpr hm'] at hm; cases hm
        | some τm =>
          cases τm with
          | int =>
            simp only [Option.some.injEq]
            exact ⟨fun h ↦ by subst h; exact .arrGet ((ihm .int).mp hm) ((iht (.realArr n)).mp ht),
              fun h ↦ by cases h; rfl⟩
          | _ =>
            simp only [reduceCtorEq, false_iff]
            intro h; cases h with | arrGet hm' _ => rw [(ihm _).mpr hm'] at hm; cases hm
      | _ =>
        simp only [reduceCtorEq, false_iff]
        intro h; cases h with | arrGet _ ht' => rw [(iht _).mpr ht'] at ht; cases ht
  | .binOp op t₁ t₂, τ' => by
    have ih₁ : ∀ τ, inferTy Γ t₁ = some τ ↔ HasType Γ t₁ τ :=
      fun _ ↦ inferTy_eq_some_iff_hasType
    have ih₂ : ∀ τ, inferTy Γ t₂ = some τ ↔ HasType Γ t₂ τ :=
      fun _ ↦ inferTy_eq_some_iff_hasType
    unfold inferTy
    cases h1 : inferTy Γ t₁ with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with | binOp _ ht₁ _ => rw [(ih₁ _).mpr ht₁] at h1; cases h1
    | some τ₁ =>
      cases h2 : inferTy Γ t₂ with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro h; cases h with | binOp _ _ ht₂ => rw [(ih₂ _).mpr ht₂] at h2; cases h2
      | some τ₂ =>
        by_cases heq : τ₁ = τ₂
        · subst heq
          simp only [↓reduceIte, inferBinOp_eq_some_iff]
          exact ⟨fun hop ↦ .binOp hop ((ih₁ τ₁).mp h1) ((ih₂ τ₁).mp h2), fun h ↦ by
            cases h with
            | binOp hop ht₁ ht₂ =>
              have e := Option.some.inj (h1.symm.trans ((ih₁ _).mpr ht₁))
              subst e; exact hop⟩
        · simp only [heq, ↓reduceIte, reduceCtorEq, false_iff]
          intro h; cases h with
          | binOp _ ht₁ ht₂ =>
            have e1 := Option.some.inj (h1.symm.trans ((ih₁ _).mpr ht₁))
            have e2 := Option.some.inj (h2.symm.trans ((ih₂ _).mpr ht₂))
            exact heq (e1.trans e2.symm)
  | .unOp op t, τ' => by
    have ih : ∀ τ, inferTy Γ t = some τ ↔ HasType Γ t τ :=
      fun _ ↦ inferTy_eq_some_iff_hasType
    unfold inferTy
    cases ht : inferTy Γ t with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with | unOp _ ht' => rw [(ih _).mpr ht'] at ht; cases ht
    | some τ =>
      simp only [inferUnOp_eq_some_iff]
      exact ⟨fun hop ↦ .unOp hop ((ih τ).mp ht), fun h ↦ by
        cases h with
        | unOp hop ht' =>
          have e := Option.some.inj (ht.symm.trans ((ih _).mpr ht'))
          subst e; exact hop⟩
  | .callF idx args, τ => by
    have hlist : ∀ (as : List (Term sig)),
        (∀ a ∈ as, ∀ τ', inferTy Γ a = some τ' ↔ HasType Γ a τ') →
        ∀ tys, inferListTy Γ as tys = true ↔
          ∃ hlen : as.length = tys.length,
            ∀ i : Fin as.length, HasType Γ as[i] (tys[i.1]'(hlen ▸ i.2)).toTy := by
      intro as has tys
      induction as generalizing tys with
      | nil => cases tys <;> simp [inferListTy]
      | cons a rest ihr =>
        cases tys with
        | nil => simp [inferListTy]
        | cons ty tre =>
          have iha := has a (by simp) ty.toTy
          have ihrest := ihr (fun v hv ↦ has v (by simp [hv])) tre
          simp only [inferListTy, Bool.and_eq_true, decide_eq_true_eq, iha, ihrest]
          constructor
          · rintro ⟨ha, hlen, hrest⟩
            refine ⟨by simp [hlen], fun i ↦ ?_⟩
            rcases i with ⟨_ | k, hk⟩
            · exact ha
            · exact hrest ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          · rintro ⟨hlen, hall⟩
            refine ⟨hall ⟨0, by simp⟩, by simpa using hlen,
              fun ⟨k, hk⟩ ↦ hall ⟨k + 1, by simp [hk]⟩⟩
    have hl_iff := hlist args (fun a ha τ' ↦
      have hsz : sizeOf a < sizeOf (Term.callF idx args) := by
        have := List.sizeOf_lt_of_mem ha; simp only [Term.callF.sizeOf_spec]; omega
      inferTy_eq_some_iff_hasType (t := a) (τ := τ')) (sig.fArity idx)
    unfold inferTy
    split_ifs with hl
    · simp only [Option.some.injEq]
      exact ⟨fun h ↦ by subst h; obtain ⟨hlen, ha⟩ := hl_iff.mp hl; exact .callF hlen ha,
        fun h ↦ by cases h; rfl⟩
    · simp only [false_iff]
      intro h; cases h with | callF hlen ha => exact hl (hl_iff.mpr ⟨hlen, ha⟩)
  | .callG idx args, τ => by
    have hlist : ∀ (as : List (Term sig)),
        (∀ a ∈ as, ∀ τ', inferTy Γ a = some τ' ↔ HasType Γ a τ') →
        ∀ tys, inferListTy Γ as tys = true ↔
          ∃ hlen : as.length = tys.length,
            ∀ i : Fin as.length, HasType Γ as[i] (tys[i.1]'(hlen ▸ i.2)).toTy := by
      intro as has tys
      induction as generalizing tys with
      | nil => cases tys <;> simp [inferListTy]
      | cons a rest ihr =>
        cases tys with
        | nil => simp [inferListTy]
        | cons ty tre =>
          have iha := has a (by simp) ty.toTy
          have ihrest := ihr (fun v hv ↦ has v (by simp [hv])) tre
          simp only [inferListTy, Bool.and_eq_true, decide_eq_true_eq, iha, ihrest]
          constructor
          · rintro ⟨ha, hlen, hrest⟩
            refine ⟨by simp [hlen], fun i ↦ ?_⟩
            rcases i with ⟨_ | k, hk⟩
            · exact ha
            · exact hrest ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          · rintro ⟨hlen, hall⟩
            refine ⟨hall ⟨0, by simp⟩, by simpa using hlen,
              fun ⟨k, hk⟩ ↦ hall ⟨k + 1, by simp [hk]⟩⟩
    have hl_iff := hlist args (fun a ha τ' ↦
      have hsz : sizeOf a < sizeOf (Term.callG idx args) := by
        have := List.sizeOf_lt_of_mem ha; simp only [Term.callG.sizeOf_spec]; omega
      inferTy_eq_some_iff_hasType (t := a) (τ := τ')) (sig.gArity idx)
    unfold inferTy
    split_ifs with hl
    · simp only [Option.some.injEq]
      exact ⟨fun h ↦ by subst h; obtain ⟨hlen, ha⟩ := hl_iff.mp hl; exact .callG hlen ha,
        fun h ↦ by cases h; rfl⟩
    · simp only [false_iff]
      intro h; cases h with | callG hlen ha => exact hl (hl_iff.mpr ⟨hlen, ha⟩)
  | .choose bs, τ => by
    have hall : ∀ (us : List (Term sig)), (∀ u ∈ us, ∀ τ', inferTy Γ u = some τ' ↔ HasType Γ u τ') →
        ∀ τ', inferAllTy Γ us τ' = true ↔ ∀ u ∈ us, HasType Γ u τ' := by
      intro us hus τ'
      induction us with
      | nil => simp [inferAllTy]
      | cons u rest ihr =>
        have ihu := hus u (by simp) τ'
        have ihrest := ihr (fun v hv ↦ hus v (by simp [hv]))
        simp [inferAllTy, ihu, ihrest]
    have hbs := hall bs (fun b hb τ' ↦
      have hsz : sizeOf b < sizeOf (Term.choose bs) := by
        have := List.sizeOf_lt_of_mem hb; simp only [Term.choose.sizeOf_spec]; omega
      inferTy_eq_some_iff_hasType (t := b) (τ := τ')) .kleene
    unfold inferTy
    split_ifs with hb
    · simp only [Option.some.injEq]
      exact ⟨fun h ↦ by subst h; exact .choose (hbs.mp hb), fun h ↦ by cases h; rfl⟩
    · simp only [false_iff]
      intro h; cases h with | choose hbs' => exact hb (hbs.mpr hbs')
  | .kond b u v, τ => by
    have ihb : ∀ τ', inferTy Γ b = some τ' ↔ HasType Γ b τ' :=
      fun _ ↦ inferTy_eq_some_iff_hasType
    have ihu : ∀ τ', inferTy Γ u = some τ' ↔ HasType Γ u τ' :=
      fun _ ↦ inferTy_eq_some_iff_hasType
    have ihv : ∀ τ', inferTy Γ v = some τ' ↔ HasType Γ v τ' :=
      fun _ ↦ inferTy_eq_some_iff_hasType
    unfold inferTy
    cases hb : inferTy Γ b with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with | kond hb' _ _ => rw [(ihb _).mpr hb'] at hb; cases hb
    | some τb =>
      cases τb with
      | kleene =>
        cases hu : inferTy Γ u with
        | none =>
          simp only [reduceCtorEq, false_iff]
          intro h; cases h with | kond _ hu' _ => rw [(ihu _).mpr hu'] at hu; cases hu
        | some τu =>
          cases τu with
          | real =>
            cases hv : inferTy Γ v with
            | none =>
              simp only [reduceCtorEq, false_iff]
              intro h; cases h with | kond _ _ hv' => rw [(ihv _).mpr hv'] at hv; cases hv
            | some τv =>
              cases τv with
              | real =>
                simp only [Option.some.injEq]
                exact ⟨fun h ↦ by
                    subst h
                    exact .kond ((ihb .kleene).mp hb) ((ihu .real).mp hu) ((ihv .real).mp hv),
                  fun h ↦ by cases h; rfl⟩
              | _ =>
                simp only [reduceCtorEq, false_iff]
                intro h; cases h with | kond _ _ hv' => rw [(ihv _).mpr hv'] at hv; cases hv
          | _ =>
            simp only [reduceCtorEq, false_iff]
            intro h; cases h with | kond _ hu' _ => rw [(ihu _).mpr hu'] at hu; cases hu
      | _ =>
        simp only [reduceCtorEq, false_iff]
        intro h; cases h with | kond hb' _ _ => rw [(ihb _).mpr hb'] at hb; cases hb

/-- Executable context inference `inferCmdCtx Γ S` matching `CmdWellFormed Γ S Γ'`. -/
def inferCmdCtx {sig : ExtSig} (Γ : Ctx) : Cmd sig → Option Ctx
  | .skip => some Γ
  | .assign x t =>
    match Γ.lookup x, inferTy Γ t with
    | some τ₁, some τ₂ => if τ₁ = τ₂ then some Γ else none
    | _, _ => none
  | .arrAssign x m t =>
    match Γ.lookup x, inferTy Γ m, inferTy Γ t with
    | some (.realArr _), some .int, some .real => some Γ
    | _, _, _ => none
  | .letDecl x τ t =>
    if x ∈ Γ.dom then none
    else if inferTy Γ t = some τ then some (Γ ++ [(x, τ)]) else none
  | .seq S₁ S₂ =>
    (inferCmdCtx Γ S₁).bind fun Γ₁ ↦ inferCmdCtx Γ₁ S₂
  | .ite b S₁ S₂ =>
    if inferTy Γ b = some .kleene then
      if (inferCmdCtx Γ S₁).isSome ∧ (inferCmdCtx Γ S₂).isSome then some Γ else none
    else none
  | .whileLoop b S =>
    if inferTy Γ b = some .kleene then
      if (inferCmdCtx Γ S).isSome then some Γ else none
    else none

theorem inferCmdCtx_eq_some_iff_cmdWellFormed {sig : ExtSig} {Γ Γ' : Ctx} {S : Cmd sig} :
    inferCmdCtx Γ S = some Γ' ↔ CmdWellFormed Γ S Γ' := by
  induction S generalizing Γ Γ' with
  | skip =>
    simp only [inferCmdCtx, Option.some.injEq]
    exact ⟨fun h ↦ by subst h; exact .skip Γ, fun h ↦ by cases h; rfl⟩
  | assign x t =>
    unfold inferCmdCtx
    cases hx : Γ.lookup x with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with | assign _ hx' => rw [hx'] at hx; cases hx
    | some τ₁ =>
      cases ht : inferTy Γ t with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro h; cases h with
        | assign ht' _ => rw [inferTy_eq_some_iff_hasType.mpr ht'] at ht; cases ht
      | some τ₂ =>
        by_cases heq : τ₁ = τ₂
        · subst heq; simp only [↓reduceIte, Option.some.injEq]
          exact ⟨fun h ↦ by subst h; exact .assign (inferTy_eq_some_iff_hasType.mp ht) hx,
            fun h ↦ by cases h; rfl⟩
        · simp only [heq, ↓reduceIte, reduceCtorEq, false_iff]
          intro h; cases h with
          | assign ht' hx' =>
            have e1 := Option.some.inj (hx.symm.trans hx')
            have e2 := Option.some.inj (ht.symm.trans (inferTy_eq_some_iff_hasType.mpr ht'))
            exact heq (e1.trans e2.symm)
  | arrAssign x m t =>
    unfold inferCmdCtx
    cases hx : Γ.lookup x with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with | arrAssign _ _ hx' => rw [hx'] at hx; cases hx
    | some τx =>
      cases τx with
      | realArr n =>
        cases hm : inferTy Γ m with
        | none =>
          simp only [reduceCtorEq, false_iff]
          intro h; cases h with
          | arrAssign hm' _ _ => rw [inferTy_eq_some_iff_hasType.mpr hm'] at hm; cases hm
        | some τm =>
          cases τm with
          | int =>
            cases ht : inferTy Γ t with
            | none =>
              simp only [reduceCtorEq, false_iff]
              intro h; cases h with
              | arrAssign _ ht' _ => rw [inferTy_eq_some_iff_hasType.mpr ht'] at ht; cases ht
            | some τt =>
              cases τt with
              | real =>
                simp only [Option.some.injEq]
                exact ⟨fun h ↦ by
                    subst h
                    exact .arrAssign (inferTy_eq_some_iff_hasType.mp hm)
                      (inferTy_eq_some_iff_hasType.mp ht) hx,
                  fun h ↦ by cases h; rfl⟩
              | _ =>
                simp only [reduceCtorEq, false_iff]
                intro h; cases h with
                | arrAssign _ ht' _ => rw [inferTy_eq_some_iff_hasType.mpr ht'] at ht; cases ht
          | _ =>
            simp only [reduceCtorEq, false_iff]
            intro h; cases h with
            | arrAssign hm' _ _ => rw [inferTy_eq_some_iff_hasType.mpr hm'] at hm; cases hm
      | _ =>
        simp only [reduceCtorEq, false_iff]
        intro h; cases h with | arrAssign _ _ hx' => rw [hx'] at hx; cases hx
  | letDecl x τ t =>
    unfold inferCmdCtx
    split_ifs with hmem ht
    · simp only [false_iff]
      intro h; cases h with | letDecl hf _ => exact hf hmem
    · simp only [Option.some.injEq]
      exact ⟨fun h ↦ by subst h; exact .letDecl hmem (inferTy_eq_some_iff_hasType.mp ht),
        fun h ↦ by cases h; rfl⟩
    · simp only [false_iff]
      intro h; cases h with | letDecl _ ht' => exact ht (inferTy_eq_some_iff_hasType.mpr ht')
  | seq S₁ S₂ ih₁ ih₂ =>
    simp only [inferCmdCtx, Option.bind_eq_some_iff, ih₁, ih₂]
    exact ⟨fun ⟨Γ₁, h1, h2⟩ ↦ .seq h1 h2, fun h ↦ by cases h with | seq h1 h2 => exact ⟨_, h1, h2⟩⟩
  | ite b S₁ S₂ ih₁ ih₂ =>
    unfold inferCmdCtx
    split_ifs with hb hboth
    · simp only [Option.some.injEq]
      obtain ⟨h1, h2⟩ := hboth
      obtain ⟨Γ₁, hΓ₁⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨Γ₂, hΓ₂⟩ := Option.isSome_iff_exists.mp h2
      exact ⟨fun h ↦ by
          subst h
          exact .ite (inferTy_eq_some_iff_hasType.mp hb) (ih₁.mp hΓ₁) (ih₂.mp hΓ₂),
        fun h ↦ by cases h; rfl⟩
    · simp only [false_iff]
      intro h; cases h with
      | ite _ h1 h2 =>
        exact hboth ⟨by rw [ih₁.mpr h1]; rfl, by rw [ih₂.mpr h2]; rfl⟩
    · simp only [false_iff]
      intro h; cases h with | ite hb' _ _ => exact hb (inferTy_eq_some_iff_hasType.mpr hb')
  | whileLoop b S ih =>
    unfold inferCmdCtx
    split_ifs with hb hS
    · simp only [Option.some.injEq]
      obtain ⟨Γ₁, hΓ₁⟩ := Option.isSome_iff_exists.mp hS
      exact ⟨fun h ↦ by subst h; exact .whileLoop (inferTy_eq_some_iff_hasType.mp hb) (ih.mp hΓ₁),
        fun h ↦ by cases h; rfl⟩
    · simp only [false_iff]
      intro h; cases h with | whileLoop _ hS' => exact hS (by rw [ih.mpr hS']; rfl)
    · simp only [false_iff]
      intro h; cases h with | whileLoop hb' _ => exact hb (inferTy_eq_some_iff_hasType.mpr hb')

theorem State.extend_apply {Γ : Ctx} (σ : State Γ) (x : Var) {τ : Ty} (v : τ.Val)
    (i : Fin (Γ ++ [(x, τ)]).length) :
    σ.extend x v i =
      if h : i.val < Γ.length then
        (congrArg (fun p : Var × Ty ↦ p.2.Val) (List.getElem_append_left h).symm) ▸ σ ⟨i.val, h⟩
      else
        (congrArg (fun p : Var × Ty ↦ p.2.Val)
          (by
            have hi : i.val = Γ.length := by
              have hlen : i.val < Γ.length + 1 := by simpa using i.isLt
              omega
            simp [hi] : (x, τ) = (Γ ++ [(x, τ)])[i.val])) ▸ v := rfl

theorem State.restrictEq_apply {Γ Γ' : Ctx} (h : ∃ Δ, Γ' = Γ ++ Δ) (σ : State Γ')
    (i : Fin Γ.length) :
    State.restrictEq h σ i =
      have hlt : i.val < Γ'.length := by rcases h with ⟨Δ, rfl⟩; simp; omega
      have heq : Γ'[i.val] = Γ[i.val] := by
        rcases h with ⟨Δ, rfl⟩; exact List.getElem_append_left i.isLt
      (congrArg (fun p : Var × Ty ↦ p.2.Val) heq) ▸ σ ⟨i.val, hlt⟩ := rfl

theorem ExtInterp.ofUnaryReal_evalF (f : ℝ → Flat ℝ) (i : Fin ExtSig.ofUnaryReal.numF)
    (args : TupleVal (ExtSig.ofUnaryReal.fArity i)) :
    (ExtInterp.ofUnaryReal f).evalF i args = f args.1 := rfl

end Papers.arxiv_1608_05787
