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

public import Papers.arxiv_1608_05787.DenotationalSemantics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Reasoning Helpers for `ERC(F, G)`

Provides reusable infrastructure over `DenotationalSemantics` for verifying `ERC(F, G)` programs
in Sections 5 and 7 of `arXiv:1608.05787v10` (`lmcs_final.tex`):

- Fresh-variable generation (`freshVar`) guaranteed disjoint from any typing context `Γ`.
- State update/extension/restriction algebra and deterministic/nondeterministic `whileLfp`
  induction principles (`whileLfp_unfold`, `whileLfp_terminating_invariant`).
- Exact evaluation lemmas for Section 5.1 term abbreviations (`sub`, `div`, `natReal`, `intReal`,
  `absReal`, `maxReal`) and command abbreviations (`intMulCmd`, `realPowCmd`, `intToRealCmd`).

## Main declarations

- `Papers.arxiv_1608_05787.freshVar`, `freshVar_notMem_dom`, `freshVar_ne_of_ne`.
- `Papers.arxiv_1608_05787.whileLfp_unfold`, `whileLfp_step_ff`, `whileLfp_step_tt`,
  `whileLfp_terminating_invariant`.
- `Papers.arxiv_1608_05787.evalCmd_seq_pure`, `evalCmd_assign_pure`, `evalCmd_letDecl_pure`,
  `evalCmd_scope_pure`, `evalCmd_whileLoop_ff`, `evalCmd_whileLoop_tt`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Fresh Variable Generation -/

/-- Maximum variable identifier appearing in a context `Γ`. -/
def maxVar (Γ : Ctx) : ℕ :=
  Γ.foldl (fun m p ↦ max m p.1) 0

private lemma foldl_max_ge (l : Ctx) (init : ℕ) :
    init ≤ l.foldl (fun m p ↦ max m p.1) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons hd tl ih =>
    exact le_trans (le_max_left init hd.1) (ih (max init hd.1))

private lemma le_foldl_max_of_mem {l : Ctx} {x : Var} (hx : x ∈ l.dom) (init : ℕ) :
    x ≤ l.foldl (fun m p ↦ max m p.1) init := by
  induction l generalizing init with
  | nil => simp [Ctx.dom_def] at hx
  | cons hd tl ih =>
    simp only [Ctx.dom_def, List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact le_trans (le_max_right init hd.1) (foldl_max_ge tl _)
    · exact ih hmem _

theorem le_maxVar_of_mem_dom {Γ : Ctx} {x : Var} (hx : x ∈ Γ.dom) :
    x ≤ maxVar Γ :=
  le_foldl_max_of_mem hx 0

/-- Canonical `k`-th fresh variable guaranteed not to appear in `Γ.dom`. -/
def freshVar (Γ : Ctx) (k : ℕ) : Var :=
  maxVar Γ + 1 + k

theorem freshVar_notMem_dom (Γ : Ctx) (k : ℕ) : freshVar Γ k ∉ Γ.dom := by
  intro hmem
  have h1 : maxVar Γ + 1 + k ≤ maxVar Γ := le_maxVar_of_mem_dom hmem
  omega

theorem freshVar_ne_of_ne (Γ : Ctx) {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    freshVar Γ k₁ ≠ freshVar Γ k₂ := by
  intro heq
  change maxVar Γ + 1 + k₁ = maxVar Γ + 1 + k₂ at heq
  omega

theorem freshVar_ne_of_mem_dom {Γ : Ctx} {x : Var} (hx : x ∈ Γ.dom) (k : ℕ) :
    freshVar Γ k ≠ x := fun h ↦ freshVar_notMem_dom Γ k (h ▸ hx)

theorem mem_dom_of_lookup_eq_some {Γ : Ctx} {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) :
    x ∈ Γ.dom := by
  by_contra hnot
  have hnone := Ctx.lookup_eq_none_iff_notMem_dom.mpr hnot
  rw [hnone] at hx; cases hx

theorem freshVar_ne_of_lookup {Γ : Ctx} {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) (k : ℕ) :
    freshVar Γ k ≠ x :=
  freshVar_ne_of_mem_dom (mem_dom_of_lookup_eq_some hx) k

theorem notMem_dom_concat {Γ : Ctx} {x y : Var} {τ : Ty}
    (h1 : y ∉ Γ.dom) (h2 : y ≠ x) : y ∉ (Γ ++ [(x, τ)]).dom := by
  simp only [Ctx.dom_def, List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton, not_or]
  exact ⟨h1, h2⟩

/-! ### 2. State Algebra and `PlotkinFlat` / `whileLfp` Reasoning Principles -/

theorem cast_heq_val {A B : Type} (h : A = B) (u : A) : (h ▸ u : B) ≍ u := by
  subst h; rfl

theorem Ctx.lookup_eq_some_of_indexOf : ∀ {Γ : Ctx} {x : Var} {i : Fin Γ.length},
    Γ.indexOf x = some i → Γ.lookup x = some Γ[i].2
  | [], _, i, _ => Fin.elim0 i
  | (y, τ) :: rest, x, i, hi => by
    by_cases hxy : x = y
    · subst hxy
      simp only [Ctx.indexOf_cons, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      simp [Ctx.lookup_cons]
    · simp only [Ctx.indexOf_cons, hxy, ↓reduceIte, Option.map_eq_some_iff] at hi
      rcases hi with ⟨j, hj, rfl⟩
      simp only [Ctx.lookup_cons, hxy, ↓reduceIte]
      exact Ctx.lookup_eq_some_of_indexOf hj

theorem Ctx.indexOf_getElem_of_noDup : ∀ {Γ : Ctx} (_hnd : Γ.NoDup) (i : Fin Γ.length),
    Γ.indexOf Γ[i].1 = some i
  | [], _, i => Fin.elim0 i
  | (x, τ) :: rest, hnd, ⟨0, _⟩ => by simp [Ctx.indexOf_cons]
  | (x, τ) :: rest, hnd, ⟨k + 1, hk⟩ => by
    rw [Ctx.NoDup_def, Ctx.dom_def, List.map_cons, List.nodup_cons] at hnd
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    have hmem : rest[k].1 ∈ Ctx.dom rest :=
      List.mem_map.mpr ⟨rest[k], List.getElem_mem hk', rfl⟩
    have hne : rest[k].1 ≠ x := fun h ↦ hnd.1 (h ▸ hmem)
    have hnd' : Ctx.NoDup rest := hnd.2
    have ih : Ctx.indexOf rest rest[k].1 = some ⟨k, hk'⟩ :=
      Ctx.indexOf_getElem_of_noDup hnd' ⟨k, hk'⟩
    change (if rest[k].1 = x then some ⟨0, Nat.zero_lt_succ _⟩
      else (Ctx.indexOf rest rest[k].1).map Fin.succ) = some ⟨k + 1, hk⟩
    rw [ite_eq_right (fun h ↦ absurd h hne), ih]
    rfl

theorem State.ext_of_getVar {Γ : Ctx} (hnd : Γ.NoDup) {σ₁ σ₂ : State Γ}
    (h : ∀ (x : Var) (τ : Ty) (hx : Γ.lookup x = some τ), σ₁.getVar hx = σ₂.getVar hx) :
    σ₁ = σ₂ := by
  funext i
  have hidx := Ctx.indexOf_getElem_of_noDup hnd i
  have hlook : Γ.lookup Γ[i].1 = some Γ[i].2 := Ctx.lookup_eq_some_of_indexOf hidx
  have hget := h Γ[i].1 Γ[i].2 hlook
  rw [State.getVar_eq_at σ₁ hlook hidx rfl, State.getVar_eq_at σ₂ hlook hidx rfl] at hget
  exact hget

theorem State.setVar_setVar_self {Γ : Ctx} (σ : State Γ) {x : Var} {τ : Ty}
    (hx : Γ.lookup x = some τ) (v₁ v₂ : τ.Val) :
    (σ.setVar hx v₁).setVar hx v₂ = σ.setVar hx v₂ := by
  obtain ⟨i, hi, hget⟩ := Ctx.indexOf_eq_some_of_lookup hx
  have heq : τ = Γ[i].2 := (congrArg Prod.snd hget).symm
  rw [State.setVar_eq_at (σ.setVar hx v₁) hx hi heq v₂, State.setVar_eq_at σ hx hi heq v₁,
    Function.update_idem, ← State.setVar_eq_at σ hx hi heq v₂]

theorem State.setVar_setVar_comm {Γ : Ctx} (σ : State Γ) {x y : Var} {τx τy : Ty}
    (hx : Γ.lookup x = some τx) (hy : Γ.lookup y = some τy) (hxy : x ≠ y)
    (vx : τx.Val) (vy : τy.Val) :
    (σ.setVar hx vx).setVar hy vy = (σ.setVar hy vy).setVar hx vx := by
  obtain ⟨i, hi, hgeti⟩ := Ctx.indexOf_eq_some_of_lookup hx
  obtain ⟨j, hj, hgetj⟩ := Ctx.indexOf_eq_some_of_lookup hy
  have hij : i ≠ j := fun h ↦ by
    subst h
    exact hxy ((congrArg Prod.fst hgeti).symm.trans (congrArg Prod.fst hgetj))
  have heqi : τx = Γ[i].2 := (congrArg Prod.snd hgeti).symm
  have heqj : τy = Γ[j].2 := (congrArg Prod.snd hgetj).symm
  rw [State.setVar_eq_at _ hy hj heqj vy, State.setVar_eq_at σ hx hi heqi vx,
    State.setVar_eq_at _ hx hi heqi vx, State.setVar_eq_at σ hy hj heqj vy,
    Function.update_comm hij]

theorem State.setVar_eq_self {Γ : Ctx} (σ : State Γ) {x : Var} {τ : Ty}
    (hx : Γ.lookup x = some τ) :
    σ.setVar hx (σ.getVar hx) = σ := by
  obtain ⟨i, hi, hget⟩ := Ctx.indexOf_eq_some_of_lookup hx
  have heq : Γ[i].2 = τ := congrArg Prod.snd hget
  rw [State.setVar_eq_at σ hx hi heq.symm, State.getVar_eq_at σ hx hi heq]
  have hcast : heq.symm ▸ (heq ▸ σ i) = σ i := by cases heq; rfl
  rw [hcast, Function.update_eq_self]

theorem State.restrictEq_setVar_left {Γ Δ : Ctx} (σ : State (Γ ++ Δ)) {x : Var} {τ : Ty}
    (hx : Γ.lookup x = some τ) (v : τ.Val) :
    State.restrictEq ⟨Δ, rfl⟩ (σ.setVar (Ctx.lookup_append_left (Δ := Δ) hx) v) =
      (State.restrictEq ⟨Δ, rfl⟩ σ).setVar hx v := by
  obtain ⟨i, hi, hget⟩ := Ctx.indexOf_eq_some_of_lookup hx
  have hi' := Ctx.indexOf_append_left (Δ := Δ) hi
  have heq : τ = Γ[i].2 := (congrArg Prod.snd hget).symm
  have hget' : (Γ ++ Δ)[i.val]'(by simp; omega) = Γ[i.val] := List.getElem_append_left i.isLt
  have heq' : τ = (Γ ++ Δ)[(⟨i.val, by simp; omega⟩ : Fin (Γ ++ Δ).length)].2 :=
    heq.trans (congrArg Prod.snd hget').symm
  rw [State.setVar_eq_at σ _ hi' heq' v, State.setVar_eq_at _ hx hi heq v]
  funext j
  dsimp only [State.restrictEq_apply]
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self, Function.update_self]
    have h2 : ∀ {α : Type} {P : α → Type} {a b : α} (h : a = b) (u : P a),
        (h ▸ u : P b) ≍ u := fun h _ ↦ by subst h; rfl
    exact eq_of_heq ((cast_heq_val _ _).trans ((h2 _ _).trans (h2 _ _).symm))
  · have hne : (⟨j.val, by simp; omega⟩ : Fin (Γ ++ Δ).length) ≠ ⟨i.val, by simp; omega⟩ := by
      intro h
      have hval : j.val = i.val := by simpa using congrArg Fin.val h
      exact hji (Fin.ext hval)
    rw [Function.update_of_ne hne, Function.update_of_ne hji]
    rfl

theorem State.restrictEq_setVar_right {Γ Δ : Ctx} (σ : State (Γ ++ Δ)) {x : Var} {τ : Ty}
    (hx : (Γ ++ Δ).lookup x = some τ) (hnot : x ∉ Γ.dom) (v : τ.Val) :
    State.restrictEq ⟨Δ, rfl⟩ (σ.setVar hx v) = State.restrictEq ⟨Δ, rfl⟩ σ := by
  obtain ⟨i, hi, hget⟩ := Ctx.indexOf_eq_some_of_lookup hx
  have hge : Γ.length ≤ i.val := by
    by_contra hlt
    push Not at hlt
    have hmem : (Γ ++ Δ)[i.val] = Γ[i.val] := List.getElem_append_left hlt
    have hfst : Γ[i.val].1 = x := by
      have : (Γ ++ Δ)[i].1 = x := congrArg Prod.fst hget
      simpa [hmem] using this
    exact hnot (List.mem_map.mpr ⟨Γ[i.val], List.getElem_mem hlt, hfst⟩)
  have heq : τ = (Γ ++ Δ)[i].2 := (congrArg Prod.snd hget).symm
  rw [State.setVar_eq_at σ hx hi heq v]
  funext j
  dsimp only [State.restrictEq_apply]
  have hne : (⟨j.val, by simp; omega⟩ : Fin (Γ ++ Δ).length) ≠ i := fun h ↦ by
    have hval : j.val = i.val := by simpa using congrArg Fin.val h
    have hjlt := j.isLt
    omega
  rw [Function.update_of_ne hne]

theorem State.restrictEq_trans {Γ Γ₁ Γ₂ : Ctx} (h1 : ∃ Δ₁, Γ₁ = Γ ++ Δ₁)
    (h2 : ∃ Δ₂, Γ₂ = Γ₁ ++ Δ₂) (h12 : ∃ Δ, Γ₂ = Γ ++ Δ) (σ : State Γ₂) :
    State.restrictEq h1 (State.restrictEq h2 σ) = State.restrictEq h12 σ := by
  rcases h1 with ⟨Δ₁, rfl⟩
  rcases h2 with ⟨Δ₂, rfl⟩
  funext i
  dsimp only [State.restrictEq_apply]
  exact eq_of_heq ((cast_heq_val _ _).trans ((cast_heq_val _ _).trans (cast_heq_val _ _).symm))

theorem State.restrictEq_refl {Γ : Ctx} (h : ∃ Δ, Γ = Γ ++ Δ) (σ : State Γ) :
    State.restrictEq h σ = σ := by
  funext i; rfl

theorem State.restrictEq_append_two {Γ : Ctx} {a b : Var} {τa τb : Ty}
    (h : ∃ Δ, Γ ++ [(a, τa)] ++ [(b, τb)] = Γ ++ Δ)
    (γ : State (Γ ++ [(a, τa)] ++ [(b, τb)])) :
    State.restrictEq h γ =
      State.restrictEq ⟨[(a, τa)], rfl⟩ (State.restrictEq ⟨[(b, τb)], rfl⟩ γ) :=
  (State.restrictEq_trans ⟨[(a, τa)], rfl⟩ ⟨[(b, τb)], rfl⟩ h γ).symm

theorem State.restrictEq_append_three {Γ : Ctx} {a b c : Var} {τa τb τc : Ty}
    (h : ∃ Δ, Γ ++ [(a, τa)] ++ [(b, τb)] ++ [(c, τc)] = Γ ++ Δ)
    (γ : State (Γ ++ [(a, τa)] ++ [(b, τb)] ++ [(c, τc)])) :
    State.restrictEq h γ =
      State.restrictEq ⟨[(a, τa)], rfl⟩
        (State.restrictEq ⟨[(b, τb)], rfl⟩ (State.restrictEq ⟨[(c, τc)], rfl⟩ γ)) := by
  rw [State.restrictEq_trans ⟨[(b, τb)], rfl⟩ ⟨[(c, τc)], rfl⟩
      ⟨[(b, τb), (c, τc)], by simp [List.append_assoc]⟩,
    State.restrictEq_trans ⟨[(a, τa)], rfl⟩ ⟨[(b, τb), (c, τc)], by simp [List.append_assoc]⟩ h]

theorem State.restrictEq_append_four {Γ : Ctx} {a b c d : Var} {τa τb τc τd : Ty}
    (h : ∃ Δ, Γ ++ [(a, τa)] ++ [(b, τb)] ++ [(c, τc)] ++ [(d, τd)] = Γ ++ Δ)
    (γ : State (Γ ++ [(a, τa)] ++ [(b, τb)] ++ [(c, τc)] ++ [(d, τd)])) :
    State.restrictEq h γ =
      State.restrictEq ⟨[(a, τa)], rfl⟩
        (State.restrictEq ⟨[(b, τb)], rfl⟩
          (State.restrictEq ⟨[(c, τc)], rfl⟩ (State.restrictEq ⟨[(d, τd)], rfl⟩ γ))) := by
  rw [← State.restrictEq_append_three
      ⟨[(b, τb), (c, τc), (d, τd)], by simp [List.append_assoc]⟩ γ,
    State.restrictEq_trans ⟨[(a, τa)], rfl⟩
      ⟨[(b, τb), (c, τc), (d, τd)], by simp [List.append_assoc]⟩ h]

theorem State.restrictEq_append_five {Γ : Ctx} {a b c d e : Var} {τa τb τc τd τe : Ty}
    (h : ∃ Δ, Γ ++ [(a, τa)] ++ [(b, τb)] ++ [(c, τc)] ++ [(d, τd)] ++ [(e, τe)] = Γ ++ Δ)
    (γ : State (Γ ++ [(a, τa)] ++ [(b, τb)] ++ [(c, τc)] ++ [(d, τd)] ++ [(e, τe)])) :
    State.restrictEq h γ =
      State.restrictEq ⟨[(a, τa)], rfl⟩
        (State.restrictEq ⟨[(b, τb)], rfl⟩
          (State.restrictEq ⟨[(c, τc)], rfl⟩
            (State.restrictEq ⟨[(d, τd)], rfl⟩ (State.restrictEq ⟨[(e, τe)], rfl⟩ γ)))) := by
  rw [← State.restrictEq_append_four
      ⟨[(b, τb), (c, τc), (d, τd), (e, τe)], by simp [List.append_assoc]⟩ γ,
    State.restrictEq_trans ⟨[(a, τa)], rfl⟩
      ⟨[(b, τb), (c, τc), (d, τd), (e, τe)], by simp [List.append_assoc]⟩ h]

/-- Evaluating a weakened term on an extended state `σ' : State (Γ ++ Δ)` equals evaluating it on
the restricted state `State.restrictEq ⟨Δ, rfl⟩ σ'`. -/
theorem evalTerm_weaken {sig : ExtSig} (I : ExtInterp sig) {Γ Δ : Ctx} :
    ∀ {t : Term sig} {τ : Ty} (ht : HasType Γ t τ) (σ' : State (Γ ++ Δ)),
      evalTerm I t (ht.weaken (Δ := Δ)) σ' = evalTerm I t ht (State.restrictEq ⟨Δ, rfl⟩ σ')
  | .intLit _, _, .intLit _, _ => by rw [evalTerm_intLit, evalTerm_intLit]
  | .kleeneLit _, _, .kleeneLit _, _ => by rw [evalTerm_kleeneLit, evalTerm_kleeneLit]
  | .var _, _, .var hx, σ' => by
    rw [evalTerm_var I (Ctx.lookup_append_left hx), evalTerm_var I hx,
      State.restrictEq_getVar ⟨Δ, rfl⟩ σ' hx (Ctx.lookup_append_left hx)]
  | .arrLit ts, _, .arrLit hn hts, σ' => by
    rw [evalTerm_arrLit I hn (fun u hu ↦ (hts u hu).weaken (Δ := Δ)), evalTerm_arrLit I hn hts]
    congr 1; funext i
    have hsz : sizeOf ts[i.1] < sizeOf (Term.arrLit ts) := by
      have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
      simp only [Term.arrLit.sizeOf_spec]; omega
    exact evalTerm_weaken I (hts ts[i.1] (List.getElem_mem i.isLt)) σ'
  | .arrGet t m, _, .arrGet hm ht, σ' => by
    rw [evalTerm_arrGet I (hm.weaken (Δ := Δ)) (ht.weaken (Δ := Δ)), evalTerm_arrGet I hm ht,
      evalTerm_weaken I ht σ', evalTerm_weaken I hm σ']
  | .binOp _ _ _, _, .binOp hop h1 h2, σ' => by
    rw [evalTerm_binOp I hop (h1.weaken (Δ := Δ)) (h2.weaken (Δ := Δ)), evalTerm_binOp I hop h1 h2,
      evalTerm_weaken I h1 σ', evalTerm_weaken I h2 σ']
  | .unOp _ _, _, .unOp hop ht, σ' => by
    rw [evalTerm_unOp I hop (ht.weaken (Δ := Δ)), evalTerm_unOp I hop ht, evalTerm_weaken I ht σ']
  | .callF idx args, _, .callF hlen hargs, σ' => by
    rw [evalTerm_callF I hlen (fun i ↦ (hargs i).weaken (Δ := Δ)), evalTerm_callF I hlen hargs]
    congr 1
    have htu : ∀ (tys : List InputTy) (as : List (Term sig)) (hl : as.length = tys.length)
        (ha : ∀ i : Fin as.length, HasType Γ as[i] (tys[i.1]'(hl ▸ i.2)).toTy),
        (∀ i : Fin as.length,
          evalTerm I as[i] ((ha i).weaken (Δ := Δ)) σ' =
            evalTerm I as[i] (ha i) (State.restrictEq ⟨Δ, rfl⟩ σ')) →
        evalArgsTuple I tys as hl (fun i ↦ (ha i).weaken (Δ := Δ)) σ' =
          evalArgsTuple I tys as hl ha (State.restrictEq ⟨Δ, rfl⟩ σ') := by
      intro tys
      induction tys with
      | nil => intro as hl _ _; cases as <;> [rw [evalArgsTuple_nil, evalArgsTuple_nil]; simp at hl]
      | cons ty rest ih =>
        intro as hl ha hrec
        cases as with
        | nil => simp at hl
        | cons a restA =>
          rw [evalArgsTuple_cons, evalArgsTuple_cons]
          have h0 : evalTerm I a ((ha ⟨0, by simp⟩).weaken (Δ := Δ)) σ' =
              evalTerm I a (ha ⟨0, by simp⟩) (State.restrictEq ⟨Δ, rfl⟩ σ') := hrec ⟨0, by simp⟩
          rw [h0, ih restA (by simpa using hl)
            (fun i ↦ ha ⟨i.1 + 1, by simp [i.isLt]⟩)
            (fun i ↦ hrec ⟨i.1 + 1, by simp [i.isLt]⟩)]
    exact htu (sig.fArity idx) args hlen hargs fun i ↦
      have hsz : sizeOf args[i.1] < sizeOf (Term.callF idx args) := by
        have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
        simp only [Term.callF.sizeOf_spec]; omega
      evalTerm_weaken I (hargs i) σ'
  | .callG idx args, _, .callG hlen hargs, σ' => by
    rw [evalTerm_callG I hlen (fun i ↦ (hargs i).weaken (Δ := Δ)), evalTerm_callG I hlen hargs]
    congr 1
    have htu : ∀ (tys : List InputTy) (as : List (Term sig)) (hl : as.length = tys.length)
        (ha : ∀ i : Fin as.length, HasType Γ as[i] (tys[i.1]'(hl ▸ i.2)).toTy),
        (∀ i : Fin as.length,
          evalTerm I as[i] ((ha i).weaken (Δ := Δ)) σ' =
            evalTerm I as[i] (ha i) (State.restrictEq ⟨Δ, rfl⟩ σ')) →
        evalArgsTuple I tys as hl (fun i ↦ (ha i).weaken (Δ := Δ)) σ' =
          evalArgsTuple I tys as hl ha (State.restrictEq ⟨Δ, rfl⟩ σ') := by
      intro tys
      induction tys with
      | nil => intro as hl _ _; cases as <;> [rw [evalArgsTuple_nil, evalArgsTuple_nil]; simp at hl]
      | cons ty rest ih =>
        intro as hl ha hrec
        cases as with
        | nil => simp at hl
        | cons a restA =>
          rw [evalArgsTuple_cons, evalArgsTuple_cons]
          have h0 : evalTerm I a ((ha ⟨0, by simp⟩).weaken (Δ := Δ)) σ' =
              evalTerm I a (ha ⟨0, by simp⟩) (State.restrictEq ⟨Δ, rfl⟩ σ') := hrec ⟨0, by simp⟩
          rw [h0, ih restA (by simpa using hl)
            (fun i ↦ ha ⟨i.1 + 1, by simp [i.isLt]⟩)
            (fun i ↦ hrec ⟨i.1 + 1, by simp [i.isLt]⟩)]
    exact htu (sig.gArity idx) args hlen hargs fun i ↦
      have hsz : sizeOf args[i.1] < sizeOf (Term.callG idx args) := by
        have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
        simp only [Term.callG.sizeOf_spec]; omega
      evalTerm_weaken I (hargs i) σ'
  | .choose bs, _, .choose hbs, σ' => by
    rw [evalTerm_choose I (fun b hb ↦ (hbs b hb).weaken (Δ := Δ)), evalTerm_choose I hbs]
    congr 1; congr 1; funext i
    have hsz : sizeOf bs[i.1] < sizeOf (Term.choose bs) := by
      have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
      simp only [Term.choose.sizeOf_spec]; omega
    exact evalTerm_weaken I (hbs bs[i.1] (List.getElem_mem i.isLt)) σ'
  | .kond _ _ _, _, .kond hb hu hv, σ' => by
    rw [evalTerm_kond I (hb.weaken (Δ := Δ)) (hu.weaken (Δ := Δ)) (hv.weaken (Δ := Δ)),
      evalTerm_kond I hb hu hv,
      evalTerm_weaken I hb σ', evalTerm_weaken I hu σ', evalTerm_weaken I hv σ']

theorem evalTerm_weaken_extend {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    {t : Term sig} {τ τx : Ty} (ht : HasType Γ t τ) (σ : State Γ) (x : Var) (v : τx.Val) :
    evalTerm I t (ht.weaken (Δ := [(x, τx)])) (σ.extend x v) = evalTerm I t ht σ := by
  rw [evalTerm_weaken, State.restrictEq_extend]

theorem PlotkinFlat.extPair_pure {X Y Z : Type*} (f : X → Y → PlotkinFlat Z) (x : X) (y : Y) :
    PlotkinFlat.extPair f (PlotkinFlat.pure x) (PlotkinFlat.pure y) = f x y := by
  apply PlotkinFlat.ext_set; intro c
  cases c with
  | bot => rw [PlotkinFlat.bot_mem_extPair_iff]; simp
  | val z => rw [PlotkinFlat.val_mem_extPair_iff]; simp

theorem PlotkinFlat.embed_val {X Y : Type*} (f : X → Flat Y) {x : X} {y : Y} (h : f x = .val y) :
    PlotkinFlat.embed f x = PlotkinFlat.pure y := by
  simp [PlotkinFlat.embed_def, h]; rfl

theorem PlotkinFlat.ext1_pure {X Y Z W : Type*} (op : X → PlotkinFlat Y → PlotkinFlat Z →
    PlotkinFlat W) (a : X) (q : PlotkinFlat Y) (r : PlotkinFlat Z) :
    PlotkinFlat.ext1 op (PlotkinFlat.pure a) q r = op a q r := by
  apply PlotkinFlat.ext_set; intro c
  cases c with
  | bot => rw [PlotkinFlat.bot_mem_ext1_iff]; simp
  | val w => rw [PlotkinFlat.val_mem_ext1_iff]; simp

/-- Fixed-point unfolding equation `whileLfp b S = whileOp b S (whileLfp b S)`. -/
theorem whileLfp_unfold {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) (x : X) :
    PlotkinFlat.whileLfp b S x = PlotkinFlat.whileOp b S (PlotkinFlat.whileLfp b S) x := by
  have hfix : PlotkinFlat.whileOp b S (PlotkinFlat.whileLfp b S) = PlotkinFlat.whileLfp b S :=
    (PlotkinFlat.isLeast_fixedPoints_whileOp b S).1
  exact congrFun hfix.symm x

theorem whileLfp_step_ff {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X)
    {x : X} (hb : b x = PlotkinFlat.pure .ff) :
    PlotkinFlat.whileLfp b S x = PlotkinFlat.pure x := by
  rw [whileLfp_unfold, PlotkinFlat.whileOp_def, hb, PlotkinFlat.ext1_pure]
  rfl

theorem whileLfp_step_tt {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X)
    {x x' : X} (hb : b x = PlotkinFlat.pure .tt) (hS : S x = PlotkinFlat.pure x') :
    PlotkinFlat.whileLfp b S x = PlotkinFlat.whileLfp b S x' := by
  rw [whileLfp_unfold, PlotkinFlat.whileOp_def, hb, PlotkinFlat.ext1_pure, PlotkinFlat.semcond_tt,
    hS,
    PlotkinFlat.ext_pure]

/-- General terminating-invariant induction principle for nondeterministic Plotkin `whileLfp`
loops. -/
theorem whileLfp_terminating_invariant {X : Type*} (b : X → PlotkinFlat Kleene)
    (S : X → PlotkinFlat X) (Inv : X → Prop) (μ : X → ℕ)
    (hguard : ∀ x, Inv x → Flat.bot ∉ b x ∧ Flat.val .uu ∉ b x)
    (hstep : ∀ x, Inv x → Flat.val .tt ∈ b x →
      Flat.bot ∉ S x ∧ ∀ x', Flat.val x' ∈ S x → Inv x' ∧ μ x' < μ x)
    (hzero : ∀ x, Inv x → μ x = 0 → Flat.val .tt ∉ b x) :
    ∀ x, Inv x →
      Flat.bot ∉ PlotkinFlat.whileLfp b S x ∧
        ∀ y, Flat.val y ∈ PlotkinFlat.whileLfp b S x → Inv y ∧ Flat.val .ff ∈ b y := by
  have hmain : ∀ m x, Inv x → μ x ≤ m →
      Flat.bot ∉ PlotkinFlat.whileIter b S (m + 1) x ∧
        ∀ y, Flat.val y ∈ PlotkinFlat.whileLfp b S x → Inv y ∧ Flat.val .ff ∈ b y := by
    intro m
    induction m with
    | zero =>
      intro x hinv hμ
      have hμ0 : μ x = 0 := Nat.le_zero.mp hμ
      have hntt : Flat.val .tt ∉ b x := hzero x hinv hμ0
      obtain ⟨hnb, hnuu⟩ := hguard x hinv
      refine ⟨?_, fun y hy ↦ ?_⟩
      · rw [PlotkinFlat.whileIter_succ, PlotkinFlat.whileOp_def, PlotkinFlat.bot_mem_ext1_iff]
        push Not
        refine ⟨hnb, fun c hc ↦ ?_⟩
        cases c with
        | tt => exact absurd hc hntt
        | ff => simp [PlotkinFlat.mem_pure_iff]
        | uu => exact absurd hc hnuu
      · rw [whileLfp_unfold, PlotkinFlat.whileOp_def, PlotkinFlat.val_mem_ext1_iff] at hy
        rcases hy with ⟨c, hc, hbr⟩
        cases c with
        | tt => exact absurd hc hntt
        | ff =>
          have hyeq : y = x := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hbr)
          exact hyeq ▸ ⟨hinv, hc⟩
        | uu => exact absurd hc hnuu
    | succ m ih =>
      intro x hinv hμ
      obtain ⟨hnb, hnuu⟩ := hguard x hinv
      refine ⟨?_, fun y hy ↦ ?_⟩
      · rw [PlotkinFlat.whileIter_succ, PlotkinFlat.whileOp_def, PlotkinFlat.bot_mem_ext1_iff]
        push Not
        refine ⟨hnb, fun c hc ↦ ?_⟩
        cases c with
        | tt =>
          obtain ⟨hnbS, hnext⟩ := hstep x hinv hc
          simp only [PlotkinFlat.semcond_tt, PlotkinFlat.bot_mem_ext_iff]
          push Not
          exact ⟨hnbS, fun x' hx' ↦ (ih x' (hnext x' hx').1 (by have := (hnext x' hx').2; omega)).1⟩
        | ff => simp [PlotkinFlat.mem_pure_iff]
        | uu => exact absurd hc hnuu
      · rw [whileLfp_unfold, PlotkinFlat.whileOp_def, PlotkinFlat.val_mem_ext1_iff] at hy
        rcases hy with ⟨c, hc, hbr⟩
        cases c with
        | tt =>
          obtain ⟨_, hnext⟩ := hstep x hinv hc
          simp only [PlotkinFlat.semcond_tt, PlotkinFlat.val_mem_ext_iff] at hbr
          rcases hbr with ⟨x', hx', hy'⟩
          exact (ih x' (hnext x' hx').1 (by have := (hnext x' hx').2; omega)).2 y hy'
        | ff =>
          have hyeq : y = x := Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hbr)
          exact hyeq ▸ ⟨hinv, hc⟩
        | uu => exact absurd hc hnuu
  intro x hinv
  obtain ⟨hnbIter, hpost⟩ := hmain (μ x) x hinv le_rfl
  exact ⟨fun hbot ↦ hnbIter (PlotkinFlat.bot_mem_whileLfp_iff.mp hbot (μ x + 1)), hpost⟩

/-! ### 3. Evaluation Lemmas for Primitive Operations & Term Abbreviations (`Section 5.1.3`) -/

theorem evalTerm_add_int {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .int) (h2 : HasType Γ t₂ .int) {σ : State Γ} {a b : ℤ}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (.binOp .add t₁ t₂) (.binOp .addInt h1 h2) σ = PlotkinFlat.pure (a + b) := by
  rw [evalTerm_binOp I .addInt h1 h2 σ, e1, e2, PlotkinFlat.extPair_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_add_real {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .real) (h2 : HasType Γ t₂ .real) {σ : State Γ} {a b : ℝ}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (.binOp .add t₁ t₂) (.binOp .addReal h1 h2) σ = PlotkinFlat.pure (a + b) := by
  rw [evalTerm_binOp I .addReal h1 h2 σ, e1, e2, PlotkinFlat.extPair_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_mul_real {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .real) (h2 : HasType Γ t₂ .real) {σ : State Γ} {a b : ℝ}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (.binOp .realMul t₁ t₂) (.binOp .realMul h1 h2) σ = PlotkinFlat.pure (a * b) := by
  rw [evalTerm_binOp I .realMul h1 h2 σ, e1, e2, PlotkinFlat.extPair_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_intLe {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .int) (h2 : HasType Γ t₂ .int) {σ : State Γ} {a b : ℤ}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (.binOp .intLe t₁ t₂) (.binOp .intLe h1 h2) σ = PlotkinFlat.pure (intLeK a b) := by
  rw [evalTerm_binOp I .intLe h1 h2 σ, e1, e2, PlotkinFlat.extPair_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_intEq {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .int) (h2 : HasType Γ t₂ .int) {σ : State Γ} {a b : ℤ}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (.binOp .intEq t₁ t₂) (.binOp .intEq h1 h2) σ = PlotkinFlat.pure (intEqK a b) := by
  rw [evalTerm_binOp I .intEq h1 h2 σ, e1, e2, PlotkinFlat.extPair_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_realLt {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .real) (h2 : HasType Γ t₂ .real) {σ : State Γ} {a b : ℝ}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (.binOp .realLt t₁ t₂) (.binOp .realLt h1 h2) σ = PlotkinFlat.pure (ercLt a b) := by
  rw [evalTerm_binOp I .realLt h1 h2 σ, e1, e2, PlotkinFlat.extPair_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_prec {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t : Term sig}
    (ht : HasType Γ t .int) {σ : State Γ} {k : ℤ}
    (et : evalTerm I t ht σ = PlotkinFlat.pure k) :
    evalTerm I (.unOp .prec t) (.unOp .prec ht) σ = PlotkinFlat.pure (iota k) := by
  rw [evalTerm_unOp I .prec ht σ, et, PlotkinFlat.ext_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_neg_int {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t : Term sig}
    (ht : HasType Γ t .int) {σ : State Γ} {a : ℤ}
    (et : evalTerm I t ht σ = PlotkinFlat.pure a) :
    evalTerm I (.unOp .neg t) (.unOp .negInt ht) σ = PlotkinFlat.pure (-a) := by
  rw [evalTerm_unOp I .negInt ht σ, et, PlotkinFlat.ext_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_neg_real {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t : Term sig}
    (ht : HasType Γ t .real) {σ : State Γ} {a : ℝ}
    (et : evalTerm I t ht σ = PlotkinFlat.pure a) :
    evalTerm I (.unOp .neg t) (.unOp .negReal ht) σ = PlotkinFlat.pure (-a) := by
  rw [evalTerm_unOp I .negReal ht σ, et, PlotkinFlat.ext_pure]
  exact PlotkinFlat.embed_val _ rfl

theorem evalTerm_sub_int {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .int) (h2 : HasType Γ t₂ .int) {σ : State Γ} {a b : ℤ}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (t₁.sub t₂) (HasType.sub_int h1 h2) σ = PlotkinFlat.pure (a - b) := by
  dsimp only [Term.sub_def]
  rw [evalTerm_add_int I h1 (.unOp .negInt h2) e1 (evalTerm_neg_int I h2 e2), sub_eq_add_neg]

theorem evalTerm_sub_real {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {t₁ t₂ : Term sig}
    (h1 : HasType Γ t₁ .real) (h2 : HasType Γ t₂ .real) {σ : State Γ} {a b : ℝ}
    (e1 : evalTerm I t₁ h1 σ = PlotkinFlat.pure a)
    (e2 : evalTerm I t₂ h2 σ = PlotkinFlat.pure b) :
    evalTerm I (t₁.sub t₂) (HasType.sub_real h1 h2) σ = PlotkinFlat.pure (a - b) := by
  dsimp only [Term.sub_def]
  rw [evalTerm_add_real I h1 (.unOp .negReal h2) e1 (evalTerm_neg_real I h2 e2), sub_eq_add_neg]

theorem evalTerm_div_real {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {u v : Term sig}
    (hu : HasType Γ u .real) (hv : HasType Γ v .real) {σ : State Γ} {a b : ℝ}
    (eu : evalTerm I u hu σ = PlotkinFlat.pure a)
    (ev : evalTerm I v hv σ = PlotkinFlat.pure b) (hb : b ≠ 0) :
    evalTerm I (u.div v) (HasType.div_real hu hv) σ = PlotkinFlat.pure (a / b) := by
  dsimp only [Term.div_def]
  have hinv_t : evalTerm I (.unOp .inv v) (.unOp .inv hv) σ = PlotkinFlat.pure b⁻¹ := by
    rw [evalTerm_unOp I .inv hv σ, ev, PlotkinFlat.ext_pure]
    have hinv : evalUnOpVal .inv .real .real .inv b = .val b⁻¹ := by
      simp [evalUnOpVal_inv, realInvFlat_def, hb]
    exact PlotkinFlat.embed_val _ hinv
  rw [evalTerm_mul_real I hu (.unOp .inv hv) eu hinv_t, div_eq_mul_inv]

theorem evalTerm_natReal {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (n : ℕ) (σ : State Γ) :
    evalTerm I (Term.natReal n) (HasType.natReal Γ n) σ = PlotkinFlat.pure (n : ℝ) := by
  have h0 : evalTerm I (.unOp .prec (.intLit 0)) (.unOp .prec (.intLit 0)) σ =
      PlotkinFlat.pure (1 : ℝ) := by
    rw [evalTerm_prec I (.intLit 0) (evalTerm_intLit I 0 σ)]
    simp [iota_def]
  induction n with
  | zero =>
    exact (evalTerm_sub_real I (.unOp .prec (.intLit 0)) (.unOp .prec (.intLit 0)) h0 h0).trans
      (by simp)
  | succ n ih =>
    cases n with
    | zero => exact h0.trans (by simp)
    | succ m =>
      exact (evalTerm_add_real I (HasType.natReal Γ (m + 1)) (.unOp .prec (.intLit 0)) ih h0).trans
        (by simp [Nat.cast_add])

theorem evalTerm_intReal {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} (k : ℤ) (σ : State Γ) :
    evalTerm I (Term.intReal k) (HasType.intReal Γ k) σ = PlotkinFlat.pure (k : ℝ) := by
  have heq : ∀ (t₁ t₂ : Term sig) (h₁ : HasType Γ t₁ .real) (h₂ : HasType Γ t₂ .real),
      t₁ = t₂ → evalTerm I t₁ h₁ σ = evalTerm I t₂ h₂ σ := by
    intro t₁ t₂ h₁ h₂ ht; subst ht; rfl
  by_cases h : 0 ≤ k
  · rw [heq _ (Term.natReal k.toNat) _ (HasType.natReal Γ k.toNat)
      (by rw [Term.intReal_def, ite_eq_left h])]
    rw [evalTerm_natReal]
    have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [this]
  · rw [heq _ (.unOp .neg (Term.natReal (-k).toNat)) _
      (.unOp .negReal (HasType.natReal Γ (-k).toNat))
      (by rw [Term.intReal_def, ite_eq_right h])]
    rw [evalTerm_neg_real I (HasType.natReal Γ (-k).toNat) (evalTerm_natReal I (-k).toNat σ)]
    have : -(((-k).toNat : ℕ) : ℝ) = (k : ℝ) := by
      have hk : 0 ≤ -k := by omega
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk, Int.cast_neg, neg_neg]
    rw [this]

theorem evalTerm_absReal {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {u : Term sig}
    (hu : HasType Γ u .real) {σ : State Γ} {r : ℝ}
    (eu : evalTerm I u hu σ = PlotkinFlat.pure r) :
    evalTerm I u.absReal (HasType.absReal hu) σ = PlotkinFlat.pure |r| := by
  dsimp only [Term.absReal_def]
  rw [evalTerm_kond I (.binOp .realLt (HasType.intReal Γ 0) hu) hu (.unOp .negReal hu) σ,
    evalTerm_realLt I (HasType.intReal Γ 0) hu (evalTerm_intReal I 0 σ) eu,
    eu, evalTerm_neg_real I hu eu, PlotkinFlat.ext1_pure]
  simp only [Int.cast_zero, ercLt_def]
  rcases lt_trichotomy (0 : ℝ) r with hlt | rfl | hgt
  · simp [hlt, PlotkinFlat.semkond_tt, abs_of_pos hlt]
  · simp only [lt_irrefl, ↓reduceIte, neg_zero, abs_zero]
    exact PlotkinFlat.semkond_uu_of_eq_pure
  · simp [not_lt.mpr hgt.le, hgt, PlotkinFlat.semkond_ff,
    abs_of_neg hgt]

theorem evalTerm_maxReal {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {u v : Term sig}
    (hu : HasType Γ u .real) (hv : HasType Γ v .real) {σ : State Γ} {a b : ℝ}
    (eu : evalTerm I u hu σ = PlotkinFlat.pure a)
    (ev : evalTerm I v hv σ = PlotkinFlat.pure b) :
    evalTerm I (u.maxReal v) (HasType.maxReal hu hv) σ = PlotkinFlat.pure (max a b) := by
  dsimp only [Term.maxReal_def]
  rw [evalTerm_kond I (.binOp .realLt hu hv) hv hu σ,
    evalTerm_realLt I hu hv eu ev, eu, ev, PlotkinFlat.ext1_pure]
  simp only [ercLt_def]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [hlt, PlotkinFlat.semkond_tt, max_eq_right hlt.le]
  · simp only [lt_irrefl, ↓reduceIte, max_self]
    exact PlotkinFlat.semkond_uu_of_eq_pure
  · simp [not_lt.mpr hgt.le, hgt, PlotkinFlat.semkond_ff,
    max_eq_left hgt.le]

theorem evalCmd_assign_pure {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x : Var} {t : Term sig}
    {τ : Ty} {ht : HasType Γ t τ} (hx : Γ.lookup x = some τ)
    {σ : State Γ} {v : τ.Val}
    (et : evalTerm I t ht σ = PlotkinFlat.pure v) :
    evalCmd I (.assign x t) (.assign ht hx) σ = PlotkinFlat.pure (σ.setVar hx v) := by
  rw [evalCmd_assign I ht hx σ, et, PlotkinFlat.ext_pure]

theorem evalCmd_letDecl_pure {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x : Var} {τ : Ty}
    {t : Term sig} (hfresh : x ∉ Γ.dom) {ht : HasType Γ t τ}
    {σ : State Γ} {v : τ.Val} (et : evalTerm I t ht σ = PlotkinFlat.pure v) :
    evalCmd I (.letDecl x τ t) (.letDecl hfresh ht) σ = PlotkinFlat.pure (σ.extend x v) := by
  rw [evalCmd_letDecl I hfresh ht σ, et, PlotkinFlat.ext_pure]

theorem CmdWellFormed.unique_ctx {sig : ExtSig} {Γ Γ₁ Γ₂ : Ctx} {S : Cmd sig}
    (h1 : CmdWellFormed Γ S Γ₁) (h2 : CmdWellFormed Γ S Γ₂) : Γ₁ = Γ₂ := by
  have e1 := inferCmdCtx_eq_some_iff_cmdWellFormed.mpr h1
  have e2 := inferCmdCtx_eq_some_iff_cmdWellFormed.mpr h2
  rw [e1] at e2; exact Option.some.inj e2

theorem CmdWellFormed.seq_right {sig : ExtSig} {Γ Γ₁ Γ₂ : Ctx} {S₁ S₂ : Cmd sig}
    (h : CmdWellFormed Γ (.seq S₁ S₂) Γ₂) (h1 : CmdWellFormed Γ S₁ Γ₁) :
    CmdWellFormed Γ₁ S₂ Γ₂ := by
  cases h with
  | seq h1' h2' => exact (h1'.unique_ctx h1) ▸ h2'

theorem evalCmd_seq_pure {sig : ExtSig} (I : ExtInterp sig) {Γ Γ₁ Γ₂ : Ctx}
    {S₁ S₂ : Cmd sig} {h1 : CmdWellFormed Γ S₁ Γ₁} {h : CmdWellFormed Γ (.seq S₁ S₂) Γ₂}
    {σ : State Γ} {σ₁ : State Γ₁} (e1 : evalCmd I S₁ h1 σ = PlotkinFlat.pure σ₁) :
    evalCmd I (.seq S₁ S₂) h σ = evalCmd I S₂ (h.seq_right h1) σ₁ := by
  rw [evalCmd_seq I h1 (h.seq_right h1) σ, e1, PlotkinFlat.ext_pure]

theorem evalCmd_scope_pure {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx} {S : Cmd sig}
    {hS : CmdWellFormed Γ S Γ'} {h : CmdWellFormed Γ (Cmd.scope S) Γ}
    {σ : State Γ} {δ : State Γ'} (eS : evalCmd I S hS σ = PlotkinFlat.pure δ) :
    evalCmd I (Cmd.scope S) h σ = PlotkinFlat.pure (State.restrictEq hS.exists_append δ) := by
  rw [evalCmd_scope I hS σ, eS, PlotkinFlat.ext_pure]

theorem evalCmd_ite_tt_pure {sig : ExtSig} (I : ExtInterp sig) {Γ Γ₁ Γ₂ : Ctx} {b : Term sig}
    {S₁ S₂ : Cmd sig} {hb : HasType Γ b .kleene} {h1 : CmdWellFormed Γ S₁ Γ₁}
    (h2 : CmdWellFormed Γ S₂ Γ₂) {h : CmdWellFormed Γ (.ite b S₁ S₂) Γ}
    {σ : State Γ} {δ : State Γ₁}
    (eb : evalTerm I b hb σ = PlotkinFlat.pure .tt)
    (e1 : evalCmd I S₁ h1 σ = PlotkinFlat.pure δ) :
    evalCmd I (.ite b S₁ S₂) h σ = PlotkinFlat.pure (State.restrictEq h1.exists_append δ) := by
  rw [evalCmd_ite I hb h1 h2 σ, eb, PlotkinFlat.ext1_pure, PlotkinFlat.semcond_tt, e1,
    PlotkinFlat.ext_pure]

theorem evalCmd_ite_ff_pure {sig : ExtSig} (I : ExtInterp sig) {Γ Γ₁ Γ₂ : Ctx} {b : Term sig}
    {S₁ S₂ : Cmd sig} {hb : HasType Γ b .kleene} (h1 : CmdWellFormed Γ S₁ Γ₁)
    {h2 : CmdWellFormed Γ S₂ Γ₂} {h : CmdWellFormed Γ (.ite b S₁ S₂) Γ}
    {σ : State Γ} {δ : State Γ₂}
    (eb : evalTerm I b hb σ = PlotkinFlat.pure .ff)
    (e2 : evalCmd I S₂ h2 σ = PlotkinFlat.pure δ) :
    evalCmd I (.ite b S₁ S₂) h σ = PlotkinFlat.pure (State.restrictEq h2.exists_append δ) := by
  rw [evalCmd_ite I hb h1 h2 σ, eb, PlotkinFlat.ext1_pure, PlotkinFlat.semcond_ff, e2,
    PlotkinFlat.ext_pure]

theorem evalCmd_whileLoop_ff {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx} {b : Term sig}
    {S : Cmd sig} {hb : HasType Γ b .kleene} (hS : CmdWellFormed Γ S Γ')
    {h : CmdWellFormed Γ (.whileLoop b S) Γ} {σ : State Γ}
    (eb : evalTerm I b hb σ = PlotkinFlat.pure .ff) :
    evalCmd I (.whileLoop b S) h σ = PlotkinFlat.pure σ := by
  rw [evalCmd_whileLoop I hb hS σ, whileLfp_step_ff _ _ eb]

theorem evalCmd_whileLoop_tt {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx} {b : Term sig}
    {S : Cmd sig} {hb : HasType Γ b .kleene} {hS : CmdWellFormed Γ S Γ'}
    {h : CmdWellFormed Γ (.whileLoop b S) Γ} {σ : State Γ} {δ : State Γ'}
    (eb : evalTerm I b hb σ = PlotkinFlat.pure .tt)
    (eS : evalCmd I S hS σ = PlotkinFlat.pure δ) :
    evalCmd I (.whileLoop b S) h σ =
      evalCmd I (.whileLoop b S) h (State.restrictEq hS.exists_append δ) := by
  rw [evalCmd_whileLoop I hb hS σ,
    whileLfp_step_tt _ _ eb (by rw [eS, PlotkinFlat.ext_pure]),
    ← evalCmd_whileLoop I hb hS]


end Papers.arxiv_1608_05787
