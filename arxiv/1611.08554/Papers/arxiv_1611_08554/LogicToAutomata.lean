module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Reiter, "Asynchronous Distributed
   Automata: A Characterization of the Modal Mu-Fragment", arXiv:1611.08554,
   https://arxiv.org/abs/1611.08554, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2017.100.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_1611_08554.Logic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/-!
# Computing Least Fixpoints Using Asynchronous Automata (Proposition 2)

Formalizes Section 4 (`sec:logic-to-automata`) and Proposition 2 (`prp:logic-to-automata`:
`Σ₁ ⊆ QAA`) of Fabian Reiter, *Asynchronous Distributed Automata: A Characterization of the
Modal Mu-Fragment* (`arXiv:1611.08554`, ICALP 2017).

## Main definitions

- `BModalFormula.IsFlat`: modal-depth `≤ 1` normal form in which every modal operator wraps a
  propositional variable.
- `MuFormula.flatten`: effective computable flattening of any `MuFormula k` into an equivalent
  flat `MuFormula k` by introducing one fresh fixpoint variable per subformula.
- `formulaToAutomaton`: effective computable translation from any `MuFormula k` to an equivalent
  quasi-acyclic asynchronous distributed automaton.

## Main results

- `MuFormula.flatten_satisfies_iff`: `φ.flatten` is equivalent to `φ` on all labeled digraphs.
- `formulaToAutomaton_isQuasiAcyclic`: `formulaToAutomaton φ` is quasi-acyclic.
- `formulaToAutomaton_acceptsUnder_iff`: on any finite nonempty digraph and under any fair
  asynchronous timing, `formulaToAutomaton φ` accepts `(G, v)` iff `φ.Satisfies G v`.
- `formulaToAutomaton_isAsynchronous`: `formulaToAutomaton φ` is asynchronous.
- `logic_to_automata` (Proposition 2): effective translation and `sigmaOne_subset_qaa`
  (`Σ₁ ⊆ QAA`).
-/

public section

namespace Papers.arxiv_1611_08554

universe u

/-! ### Modal-Depth Flattening -/

namespace BModalFormula

variable {k n : ℕ}

/-- Structural size of a backward modal formula, used for strong induction. -/
def size : BModalFormula k n → ℕ
  | .bot | .top | .const _ | .negConst _ | .var _ => 1
  | .or φ₁ φ₂ => size φ₁ + size φ₂ + 1
  | .and φ₁ φ₂ => size φ₁ + size φ₂ + 1
  | .bdm φ => size φ + 1
  | .bbx φ => size φ + 1

/-- List of all subformulas of a backward modal formula (including itself). -/
def subformulas : BModalFormula k n → List (BModalFormula k n)
  | .bot => [.bot]
  | .top => [.top]
  | .const i => [.const i]
  | .negConst i => [.negConst i]
  | .var j => [.var j]
  | .or φ₁ φ₂ => .or φ₁ φ₂ :: (subformulas φ₁ ++ subformulas φ₂)
  | .and φ₁ φ₂ => .and φ₁ φ₂ :: (subformulas φ₁ ++ subformulas φ₂)
  | .bdm φ => .bdm φ :: subformulas φ
  | .bbx φ => .bbx φ :: subformulas φ

theorem self_mem_subformulas (φ : BModalFormula k n) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

theorem subformulas_subset_of_mem {φ ψ : BModalFormula k n} (h : ψ ∈ φ.subformulas) :
    ∀ χ ∈ ψ.subformulas, χ ∈ φ.subformulas := by
  induction φ with
  | bot | top | const _ | negConst _ | var _ =>
    simp only [subformulas, List.mem_singleton] at h
    subst h
    exact fun _ hχ ↦ hχ
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h₁ | h₂
    · exact fun _ hχ ↦ hχ
    · intro χ hχ
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h₁ χ hχ))
    · intro χ hχ
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h₂ χ hχ))
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h₁ | h₂
    · exact fun _ hχ ↦ hχ
    · intro χ hχ
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h₁ χ hχ))
    · intro χ hχ
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h₂ χ hχ))
  | bdm φ ih =>
    simp only [subformulas, List.mem_cons] at h
    rcases h with rfl | h₁
    · exact fun _ hχ ↦ hχ
    · intro χ hχ
      exact List.mem_cons_of_mem _ (ih h₁ χ hχ)
  | bbx φ ih =>
    simp only [subformulas, List.mem_cons] at h
    rcases h with rfl | h₁
    · exact fun _ hχ ↦ hχ
    · intro χ hχ
      exact List.mem_cons_of_mem _ (ih h₁ χ hχ)

/-- A formula is flat if every modal operator `◇⁻¹` / `□⁻¹` applies directly to a variable. -/
def IsFlat : BModalFormula k n → Prop
  | .bot | .top | .const _ | .negConst _ | .var _ => True
  | .or φ₁ φ₂ => IsFlat φ₁ ∧ IsFlat φ₂
  | .and φ₁ φ₂ => IsFlat φ₁ ∧ IsFlat φ₂
  | .bdm ψ => ∃ j : Fin n, ψ = .var j
  | .bbx ψ => ∃ j : Fin n, ψ = .var j

/-- Replace every top-level modal subformula `◇⁻¹ ψ` or `□⁻¹ ψ` with `◇⁻¹ Y_ψ` or `□⁻¹ Y_ψ`,
where `Y_ψ` is the fresh variable indexed by `ψ`'s position in `subs`. -/
def shallow {m : ℕ} (subs : List (BModalFormula k (m + 1))) :
    BModalFormula k (m + 1) → BModalFormula k (m + subs.length + 1)
  | .bot => .bot
  | .top => .top
  | .const i => .const i
  | .negConst i => .negConst i
  | .var j => .var ⟨j.val, by omega⟩
  | .or φ₁ φ₂ => .or (shallow subs φ₁) (shallow subs φ₂)
  | .and φ₁ φ₂ => .and (shallow subs φ₁) (shallow subs φ₂)
  | .bdm ψ =>
    if h : ψ ∈ subs then
      have hlt : subs.idxOf ψ < subs.length := List.idxOf_lt_length_of_mem h
      .bdm (.var ⟨m + 1 + subs.idxOf ψ, by omega⟩)
    else .bot
  | .bbx ψ =>
    if h : ψ ∈ subs then
      have hlt : subs.idxOf ψ < subs.length := List.idxOf_lt_length_of_mem h
      .bbx (.var ⟨m + 1 + subs.idxOf ψ, by omega⟩)
    else .bot

theorem shallow_isFlat {m : ℕ} (subs : List (BModalFormula k (m + 1)))
    (α : BModalFormula k (m + 1)) : (shallow subs α).IsFlat := by
  induction α with
  | bot | top | const _ | negConst _ | var _ => trivial
  | or φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | and φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | bdm ψ =>
    unfold shallow
    split_ifs with h
    · exact ⟨_, rfl⟩
    · trivial
  | bbx ψ =>
    unfold shallow
    split_ifs with h
    · exact ⟨_, rfl⟩
    · trivial

end BModalFormula

namespace MuFormula

variable {k : ℕ}

/-- All subformulas appearing anywhere in the equation system of `φ`. -/
def allSubformulas (φ : MuFormula k) : List (BModalFormula k (φ.varMax + 1)) :=
  (List.finRange (φ.varMax + 1)).flatMap fun i ↦ (φ.eqns i).subformulas

theorem mem_allSubformulas_of_mem_eqn (φ : MuFormula k) (i : Fin (φ.varMax + 1))
    {ψ : BModalFormula k (φ.varMax + 1)} (hψ : ψ ∈ (φ.eqns i).subformulas) :
    ψ ∈ φ.allSubformulas := by
  simp only [allSubformulas, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨i, hψ⟩

theorem subformulas_subset_allSubformulas (φ : MuFormula k) {ψ : BModalFormula k (φ.varMax + 1)}
    (hψ : ψ ∈ φ.allSubformulas) : ∀ χ ∈ ψ.subformulas, χ ∈ φ.allSubformulas := by
  simp only [allSubformulas, List.mem_flatMap, List.mem_finRange, true_and] at hψ ⊢
  obtain ⟨i, hi⟩ := hψ
  intro χ hχ
  exact ⟨i, BModalFormula.subformulas_subset_of_mem hi χ hχ⟩

/-- Effective flattening of a `MuFormula k` into an equivalent flat system (Section 4). -/
def flatten (φ : MuFormula k) : MuFormula k where
  varMax := φ.varMax + φ.allSubformulas.length
  eqns idx :=
    if h : idx.val < φ.varMax + 1 then
      BModalFormula.shallow φ.allSubformulas (φ.eqns ⟨idx.val, h⟩)
    else
      BModalFormula.shallow φ.allSubformulas
        (φ.allSubformulas[idx.val - (φ.varMax + 1)]'(by omega))

theorem flatten_isFlat (φ : MuFormula k) (idx : Fin (φ.flatten.varMax + 1)) :
    (φ.flatten.eqns idx).IsFlat := by
  simp only [flatten]
  split_ifs <;> exact BModalFormula.shallow_isFlat _ _

/-- Flattening preserves satisfaction on every labeled digraph `G`. -/
theorem flatten_satisfies_iff {V : Type u} (φ : MuFormula k) (G : LabeledDigraph k V) (v : V) :
    φ.flatten.Satisfies G v ↔ φ.Satisfies G v := by
  let L := φ.lfp G
  let L' : Fin (φ.varMax + φ.allSubformulas.length + 1) → Set V := φ.flatten.lfp G
  -- Direction 1: `L'` is below the extension of `L` by subformula evaluations.
  let extVal : Fin (φ.varMax + φ.allSubformulas.length + 1) → Set V := fun idx ↦
    if h : idx.val < φ.varMax + 1 then L ⟨idx.val, h⟩
    else (φ.allSubformulas[idx.val - (φ.varMax + 1)]'(by omega)).eval G L
  have hshallow_ext : ∀ α : BModalFormula k (φ.varMax + 1),
      (∀ β ∈ α.subformulas, β ∈ φ.allSubformulas) →
      (BModalFormula.shallow φ.allSubformulas α).eval G extVal = α.eval G L := by
    intro α hα
    induction α with
    | bot => simp [BModalFormula.shallow]
    | top => simp [BModalFormula.shallow]
    | const _ => simp [BModalFormula.shallow]
    | negConst _ => simp [BModalFormula.shallow]
    | var j =>
      simp only [BModalFormula.shallow, BModalFormula.eval_var, extVal, j.isLt, dite_true]
    | or φ₁ φ₂ ih₁ ih₂ =>
      have h₁ : ∀ β ∈ φ₁.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
        hα β (List.mem_cons_of_mem _ (List.mem_append_left _ hβ))
      have h₂ : ∀ β ∈ φ₂.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
        hα β (List.mem_cons_of_mem _ (List.mem_append_right _ hβ))
      simp only [BModalFormula.shallow, BModalFormula.eval_or, ih₁ h₁, ih₂ h₂]
    | and φ₁ φ₂ ih₁ ih₂ =>
      have h₁ : ∀ β ∈ φ₁.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
        hα β (List.mem_cons_of_mem _ (List.mem_append_left _ hβ))
      have h₂ : ∀ β ∈ φ₂.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
        hα β (List.mem_cons_of_mem _ (List.mem_append_right _ hβ))
      simp only [BModalFormula.shallow, BModalFormula.eval_and, ih₁ h₁, ih₂ h₂]
    | bdm ψ =>
      have hψ : ψ ∈ φ.allSubformulas :=
        hα ψ (List.mem_cons_of_mem _ (BModalFormula.self_mem_subformulas ψ))
      have hidx : φ.allSubformulas[φ.allSubformulas.idxOf ψ]'(List.idxOf_lt_length_of_mem hψ) = ψ :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hψ)
      have hnotlt : ¬ (φ.varMax + 1 + φ.allSubformulas.idxOf ψ < φ.varMax + 1) := by omega
      simp only [BModalFormula.shallow, hψ, dite_true, BModalFormula.eval_bdm,
        BModalFormula.eval_var, extVal, hnotlt, dite_false, Nat.add_sub_cancel_left, hidx]
    | bbx ψ =>
      have hψ : ψ ∈ φ.allSubformulas :=
        hα ψ (List.mem_cons_of_mem _ (BModalFormula.self_mem_subformulas ψ))
      have hidx : φ.allSubformulas[φ.allSubformulas.idxOf ψ]'(List.idxOf_lt_length_of_mem hψ) = ψ :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hψ)
      have hnotlt : ¬ (φ.varMax + 1 + φ.allSubformulas.idxOf ψ < φ.varMax + 1) := by omega
      simp only [BModalFormula.shallow, hψ, dite_true, BModalFormula.eval_bbx,
        BModalFormula.eval_var, extVal, hnotlt, dite_false, Nat.add_sub_cancel_left, hidx]
  have hle₁ : φ.flatten.lfp G ≤ extVal := by
    refine φ.flatten.lfp_le G fun idx ↦ ?_
    have hstep : (φ.flatten.operator G extVal) idx = (φ.flatten.eqns idx).eval G extVal :=
      MuFormula.operator_apply φ.flatten G extVal idx
    rw [hstep]
    simp only [flatten, extVal]
    split_ifs with h
    · rw [hshallow_ext (φ.eqns ⟨idx.val, h⟩) (fun β hβ ↦ φ.mem_allSubformulas_of_mem_eqn _ hβ)]
      have hfix := congrFun (φ.operator_lfp G) ⟨idx.val, h⟩
      rw [MuFormula.operator_apply] at hfix
      exact le_of_eq hfix
    · have hmem : φ.allSubformulas[idx.val - (φ.varMax + 1)]'(by omega) ∈ φ.allSubformulas :=
        List.getElem_mem _
      rw [hshallow_ext _ (φ.subformulas_subset_allSubformulas hmem)]
  -- Direction 2: `L` is below the restriction of `L'` to the original coordinates.
  let resVal : Fin (φ.varMax + 1) → Set V := fun j ↦ L' ⟨j.val, by omega⟩
  have hfixL' : ∀ idx : Fin (φ.varMax + φ.allSubformulas.length + 1),
      (φ.flatten.eqns idx).eval G L' = L' idx := by
    intro idx
    have h1 : (φ.flatten.operator G (φ.flatten.lfp G)) idx = φ.flatten.lfp G idx :=
      congrFun (φ.flatten.operator_lfp G) idx
    have h2 : (φ.flatten.operator G (φ.flatten.lfp G)) idx =
        (φ.flatten.eqns idx).eval G (φ.flatten.lfp G) :=
      MuFormula.operator_apply φ.flatten G (φ.flatten.lfp G) idx
    exact h2.symm.trans h1
  have hsub_le : ∀ n : ℕ, ∀ α : BModalFormula k (φ.varMax + 1),
      α.size ≤ n → (∀ β ∈ α.subformulas, β ∈ φ.allSubformulas) →
      α.eval G resVal ⊆ (BModalFormula.shallow φ.allSubformulas α).eval G L' := by
    intro n
    induction n with
    | zero =>
      intro α hsz _
      cases α <;> simp [BModalFormula.size] at hsz
    | succ n ih =>
      intro α hsz hα
      cases α with
      | bot => simp [BModalFormula.shallow]
      | top => simp [BModalFormula.shallow]
      | const _ => simp [BModalFormula.shallow]
      | negConst _ => simp [BModalFormula.shallow]
      | var j => simp [BModalFormula.shallow, resVal]
      | or φ₁ φ₂ =>
        have h₁ : ∀ β ∈ φ₁.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
          hα β (List.mem_cons_of_mem _ (List.mem_append_left _ hβ))
        have h₂ : ∀ β ∈ φ₂.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
          hα β (List.mem_cons_of_mem _ (List.mem_append_right _ hβ))
        simp only [BModalFormula.size] at hsz
        simp only [BModalFormula.shallow, BModalFormula.eval_or]
        exact Set.union_subset_union (ih φ₁ (by omega) h₁) (ih φ₂ (by omega) h₂)
      | and φ₁ φ₂ =>
        have h₁ : ∀ β ∈ φ₁.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
          hα β (List.mem_cons_of_mem _ (List.mem_append_left _ hβ))
        have h₂ : ∀ β ∈ φ₂.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
          hα β (List.mem_cons_of_mem _ (List.mem_append_right _ hβ))
        simp only [BModalFormula.size] at hsz
        simp only [BModalFormula.shallow, BModalFormula.eval_and]
        exact Set.inter_subset_inter (ih φ₁ (by omega) h₁) (ih φ₂ (by omega) h₂)
      | bdm ψ =>
        have hψ : ψ ∈ φ.allSubformulas :=
          hα ψ (List.mem_cons_of_mem _ (BModalFormula.self_mem_subformulas ψ))
        have hψsub : ∀ β ∈ ψ.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
          hα β (List.mem_cons_of_mem _ hβ)
        simp only [BModalFormula.size] at hsz
        have hih := ih ψ (by omega) hψsub
        have hlt : φ.allSubformulas.idxOf ψ < φ.allSubformulas.length :=
          List.idxOf_lt_length_of_mem hψ
        let idx : Fin (φ.varMax + φ.allSubformulas.length + 1) :=
          ⟨φ.varMax + 1 + φ.allSubformulas.idxOf ψ, by omega⟩
        have heqn : φ.flatten.eqns idx = BModalFormula.shallow φ.allSubformulas ψ := by
          have hnotlt : ¬ (idx.val < φ.varMax + 1) := by simp [idx]
          simp only [flatten, hnotlt, dite_false]
          have hget : φ.allSubformulas[idx.val - (φ.varMax + 1)]'(by
              simp only [idx, Nat.add_sub_cancel_left]; exact hlt) = ψ := by
            simp only [idx, Nat.add_sub_cancel_left]
            exact List.getElem_idxOf hlt
          exact congrArg (BModalFormula.shallow φ.allSubformulas) hget
        have hψL' : ψ.eval G resVal ⊆ L' idx := by
          rw [← hfixL' idx, heqn]
          exact hih
        intro x hx
        rw [BModalFormula.eval_bdm] at hx
        rcases hx with ⟨u, hadj, hu⟩
        simp only [BModalFormula.shallow, hψ, dite_true, BModalFormula.eval_bdm,
          BModalFormula.eval_var, Set.mem_ofPred_eq]
        exact ⟨u, hadj, hψL' hu⟩
      | bbx ψ =>
        have hψ : ψ ∈ φ.allSubformulas :=
          hα ψ (List.mem_cons_of_mem _ (BModalFormula.self_mem_subformulas ψ))
        have hψsub : ∀ β ∈ ψ.subformulas, β ∈ φ.allSubformulas := fun β hβ ↦
          hα β (List.mem_cons_of_mem _ hβ)
        simp only [BModalFormula.size] at hsz
        have hih := ih ψ (by omega) hψsub
        have hlt : φ.allSubformulas.idxOf ψ < φ.allSubformulas.length :=
          List.idxOf_lt_length_of_mem hψ
        let idx : Fin (φ.varMax + φ.allSubformulas.length + 1) :=
          ⟨φ.varMax + 1 + φ.allSubformulas.idxOf ψ, by omega⟩
        have heqn : φ.flatten.eqns idx = BModalFormula.shallow φ.allSubformulas ψ := by
          have hnotlt : ¬ (idx.val < φ.varMax + 1) := by simp [idx]
          simp only [flatten, hnotlt, dite_false]
          have hget : φ.allSubformulas[idx.val - (φ.varMax + 1)]'(by
              simp only [idx, Nat.add_sub_cancel_left]; exact hlt) = ψ := by
            simp only [idx, Nat.add_sub_cancel_left]
            exact List.getElem_idxOf hlt
          exact congrArg (BModalFormula.shallow φ.allSubformulas) hget
        have hψL' : ψ.eval G resVal ⊆ L' idx := by
          rw [← hfixL' idx, heqn]
          exact hih
        intro x hx
        rw [BModalFormula.eval_bbx] at hx
        simp only [BModalFormula.shallow, hψ, dite_true, BModalFormula.eval_bbx,
          BModalFormula.eval_var, Set.mem_ofPred_eq]
        intro u hadj
        exact hψL' (hx u hadj)
  have hle₂ : L ≤ resVal := by
    refine φ.lfp_le G fun j ↦ ?_
    rw [MuFormula.operator_apply]
    have h1 := hsub_le (φ.eqns j).size (φ.eqns j) le_rfl
      (fun β hβ ↦ φ.mem_allSubformulas_of_mem_eqn j hβ)
    let idx : Fin (φ.varMax + φ.allSubformulas.length + 1) := ⟨j.val, by omega⟩
    have heqn : φ.flatten.eqns idx = BModalFormula.shallow φ.allSubformulas (φ.eqns j) := by
      simp [flatten, idx, j.isLt]
    rw [← heqn, hfixL' idx] at h1
    exact h1
  rw [satisfies_iff_mem_lfp, satisfies_iff_mem_lfp]
  constructor
  · intro hv
    have hv' := hle₁ 0 hv
    simpa [extVal, L] using hv'
  · intro hv
    have hv' : v ∈ L' ⟨0, by omega⟩ := hle₂ 0 hv
    exact hv'

end MuFormula

/-! ### Automaton Construction for Flat Formulas -/

/-- State space `𝒫({C₀, ..., C_{k-1}, X₀, ..., X_m})` of the automaton constructed in
Proposition 2. -/
abbrev FlatState (k n : ℕ) : Type :=
  Finset (Fin k ⊕ Fin n)

/-- Local satisfaction `(S, N) ⊨ α` for a flat backward modal formula `α` (Section 4). -/
def evalFlat {k n : ℕ} (S : FlatState k n) (N : Finset (FlatState k n)) :
    BModalFormula k n → Bool
  | .bot => false
  | .top => true
  | .const i => decide (Sum.inl i ∈ S)
  | .negConst i => decide (Sum.inl i ∉ S)
  | .var j => decide (Sum.inr j ∈ S)
  | .or φ₁ φ₂ => evalFlat S N φ₁ || evalFlat S N φ₂
  | .and φ₁ φ₂ => evalFlat S N φ₁ && evalFlat S N φ₂
  | .bdm (.var j) => decide (∃ S' ∈ N, Sum.inr j ∈ S')
  | .bbx (.var j) => decide (∀ S' ∈ N, Sum.inr j ∈ S')
  | .bdm _ => false
  | .bbx _ => false

/-- Construct the distributed automaton associated with a flat `MuFormula k` (Section 4). -/
def flatFormulaToAutomaton {k : ℕ} (ψ : MuFormula k) :
    DistributedAutomaton k (FlatState k (ψ.varMax + 1)) where
  init s := (Finset.univ.filter fun i : Fin k ↦ s i = true).image Sum.inl
  trans S N :=
    S ∪ (Finset.univ.filter fun j : Fin (ψ.varMax + 1) ↦
      evalFlat S N (ψ.eqns j) = true).image Sum.inr
  accept := Finset.univ.filter fun S : FlatState k (ψ.varMax + 1) ↦ Sum.inr 0 ∈ S

@[simp]
theorem flatFormulaToAutomaton_init {k : ℕ} (ψ : MuFormula k) (s : Fin k → Bool) :
    (flatFormulaToAutomaton ψ).init s =
      (Finset.univ.filter fun i : Fin k ↦ s i = true).image Sum.inl := by rfl

@[simp]
theorem flatFormulaToAutomaton_trans {k : ℕ} (ψ : MuFormula k)
    (S : FlatState k (ψ.varMax + 1)) (N : Finset (FlatState k (ψ.varMax + 1))) :
    (flatFormulaToAutomaton ψ).trans S N =
      S ∪ (Finset.univ.filter fun j : Fin (ψ.varMax + 1) ↦
        evalFlat S N (ψ.eqns j) = true).image Sum.inr := by rfl

@[simp]
theorem flatFormulaToAutomaton_accept {k : ℕ} (ψ : MuFormula k) :
    (flatFormulaToAutomaton ψ).accept =
      Finset.univ.filter fun S : FlatState k (ψ.varMax + 1) ↦ Sum.inr 0 ∈ S := by rfl

/-- Effective computable translation from any formula `φ` of the backward `μ`-fragment to a
quasi-acyclic asynchronous distributed automaton (Proposition 2). -/
def formulaToAutomaton {k : ℕ} (φ : MuFormula k) :
    DistributedAutomaton k (FlatState k (φ.flatten.varMax + 1)) :=
  flatFormulaToAutomaton φ.flatten

theorem flatFormulaToAutomaton_isQuasiAcyclic {k : ℕ} (ψ : MuFormula k) :
    (flatFormulaToAutomaton ψ).IsQuasiAcyclic := by
  rw [DistributedAutomaton.isQuasiAcyclic_iff_acyclic]
  have hlt : ∀ S₁ S₂ : FlatState k (ψ.varMax + 1),
      (flatFormulaToAutomaton ψ).StrictStep S₁ S₂ → S₁.card < S₂.card := by
    intro S₁ S₂ hstep
    obtain ⟨hne, N, rfl⟩ := (DistributedAutomaton.strictStep_iff _ _ _).mp hstep
    have hsub : S₁ ⊆ (flatFormulaToAutomaton ψ).trans S₁ N := by
      rw [flatFormulaToAutomaton_trans]
      exact Finset.subset_union_left
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have htrans : ∀ S₁ S₂ : FlatState k (ψ.varMax + 1),
      Relation.TransGen (flatFormulaToAutomaton ψ).StrictStep S₁ S₂ → S₁.card < S₂.card := by
    intro S₁ S₂ h
    induction h with
    | single h₁ => exact hlt _ _ h₁
    | tail _ h₂ ih => exact Nat.lt_trans ih (hlt _ _ h₂)
  intro S hcyc
  exact Nat.lt_irrefl S.card (htrans S S hcyc)

/-- The automaton produced by `formulaToAutomaton` is always quasi-acyclic. -/
theorem formulaToAutomaton_isQuasiAcyclic {k : ℕ} (φ : MuFormula k) :
    (formulaToAutomaton φ).IsQuasiAcyclic :=
  flatFormulaToAutomaton_isQuasiAcyclic φ.flatten

/-! ### Correctness and Asynchrony of `flatFormulaToAutomaton` -/

private theorem flatRun_subset_succ {k : ℕ} {V : Type u} (ψ : MuFormula k)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (v : V) :
    ((flatFormulaToAutomaton ψ).run G T t).node v ⊆
      ((flatFormulaToAutomaton ψ).run G T (t + 1)).node v := by
  cases hact : T.node t v with
  | false =>
    rw [DistributedAutomaton.run_succ, (flatFormulaToAutomaton ψ).runStep_node_false G hact]
  | true =>
    rw [DistributedAutomaton.run_succ, (flatFormulaToAutomaton ψ).runStep_node_true G hact,
      flatFormulaToAutomaton_trans]
    exact Finset.subset_union_left

private theorem flatRun_subset_mono {k : ℕ} {V : Type u} (ψ : MuFormula k)
    (G : LabeledDigraph k V) (T : Timing G) {s t : ℕ} (hst : s ≤ t) (v : V) :
    ((flatFormulaToAutomaton ψ).run G T s).node v ⊆
      ((flatFormulaToAutomaton ψ).run G T t).node v := by
  induction hst with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (flatRun_subset_succ ψ G T _ v)

private theorem flatRun_const_iff {k : ℕ} {V : Type u} (ψ : MuFormula k)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (v : V) (i : Fin k) :
    Sum.inl i ∈ ((flatFormulaToAutomaton ψ).run G T t).node v ↔ G.label v i = true := by
  induction t with
  | zero =>
    rw [DistributedAutomaton.run_zero_node, flatFormulaToAutomaton_init]
    simp
  | succ t ih =>
    cases hact : T.node t v with
    | false =>
      rw [DistributedAutomaton.run_succ, (flatFormulaToAutomaton ψ).runStep_node_false G hact, ih]
    | true =>
      rw [DistributedAutomaton.run_succ, (flatFormulaToAutomaton ψ).runStep_node_true G hact,
        flatFormulaToAutomaton_trans]
      simp [ih]

private theorem evalFlat_imp_eval {k : ℕ} {V : Type u} (ψ : MuFormula k)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (v : V)
    {α : BModalFormula k (ψ.varMax + 1)} (hflat : α.IsFlat) :
    evalFlat (((flatFormulaToAutomaton ψ).run G T t).node v)
        (incomingFirstStates G ((flatFormulaToAutomaton ψ).run G T t) v) α = true →
      v ∈ α.eval G (fun j ↦ { w : V | Sum.inr j ∈ ((flatFormulaToAutomaton ψ).run G T t).node w })
    := by
  induction α with
  | bot => simp [evalFlat]
  | top => simp
  | const i =>
    simp [evalFlat, flatRun_const_iff]
  | negConst i =>
    simp [evalFlat, flatRun_const_iff]
  | var j =>
    simp [evalFlat]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [evalFlat, Bool.or_eq_true, BModalFormula.eval_or, Set.mem_union]
    rintro (h₁ | h₂)
    · exact Or.inl (ih₁ hflat.1 h₁)
    · exact Or.inr (ih₂ hflat.2 h₂)
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [evalFlat, Bool.and_eq_true, BModalFormula.eval_and, Set.mem_inter_iff]
    rintro ⟨h₁, h₂⟩
    exact ⟨ih₁ hflat.1 h₁, ih₂ hflat.2 h₂⟩
  | bdm β =>
    obtain ⟨j, rfl⟩ := hflat
    simp only [evalFlat, decide_eq_true_eq, mem_incomingFirstStates, BModalFormula.eval_bdm,
      BModalFormula.eval_var, Set.mem_ofPred_eq]
    rintro ⟨S', ⟨u, hadj, hfirst⟩, hmem⟩
    have hvis := (flatFormulaToAutomaton ψ).run_edge_mem_visited G T t u v
      (hfirst ▸ NonemptySeq.mem_toList_first _)
    obtain ⟨s, hst, hsu⟩ := hvis
    exact ⟨u, hadj, flatRun_subset_mono ψ G T hst u (hsu.symm ▸ hmem)⟩
  | bbx β =>
    obtain ⟨j, rfl⟩ := hflat
    simp only [evalFlat, decide_eq_true_eq, mem_incomingFirstStates, BModalFormula.eval_bbx,
      BModalFormula.eval_var, Set.mem_ofPred_eq]
    intro hall u hadj
    have hmem : Sum.inr j ∈ (((flatFormulaToAutomaton ψ).run G T t).edge u v).first :=
      hall _ ⟨u, hadj, rfl⟩
    have hvis := (flatFormulaToAutomaton ψ).run_edge_mem_visited G T t u v
      (NonemptySeq.mem_toList_first _)
    obtain ⟨s, hst, hsu⟩ := hvis
    exact flatRun_subset_mono ψ G T hst u (hsu.symm ▸ hmem)

private theorem eval_imp_evalFlat_of_flushed {k : ℕ} {V : Type u} (ψ : MuFormula k)
    (G : LabeledDigraph k V) (T : Timing G) (t : ℕ) (v : V)
    (hflush : ∀ u : V, G.graph.Adj u v →
      (((flatFormulaToAutomaton ψ).run G T t).edge u v).first =
        ((flatFormulaToAutomaton ψ).run G T t).node u)
    {α : BModalFormula k (ψ.varMax + 1)} (hflat : α.IsFlat) :
    v ∈ α.eval G (fun j ↦ { w : V | Sum.inr j ∈ ((flatFormulaToAutomaton ψ).run G T t).node w }) →
      evalFlat (((flatFormulaToAutomaton ψ).run G T t).node v)
        (incomingFirstStates G ((flatFormulaToAutomaton ψ).run G T t) v) α = true := by
  induction α with
  | bot => simp
  | top => simp [evalFlat]
  | const i =>
    simp [evalFlat, flatRun_const_iff]
  | negConst i =>
    simp [evalFlat, flatRun_const_iff]
  | var j =>
    simp [evalFlat]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [BModalFormula.eval_or, Set.mem_union, evalFlat, Bool.or_eq_true]
    rintro (h₁ | h₂)
    · exact Or.inl (ih₁ hflat.1 h₁)
    · exact Or.inr (ih₂ hflat.2 h₂)
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [BModalFormula.eval_and, Set.mem_inter_iff, evalFlat, Bool.and_eq_true]
    rintro ⟨h₁, h₂⟩
    exact ⟨ih₁ hflat.1 h₁, ih₂ hflat.2 h₂⟩
  | bdm β =>
    obtain ⟨j, rfl⟩ := hflat
    simp only [BModalFormula.eval_bdm, BModalFormula.eval_var, Set.mem_ofPred_eq, evalFlat,
      decide_eq_true_eq, mem_incomingFirstStates]
    rintro ⟨u, hadj, hu⟩
    exact ⟨((flatFormulaToAutomaton ψ).run G T t).node u, ⟨u, hadj, hflush u hadj⟩, hu⟩
  | bbx β =>
    obtain ⟨j, rfl⟩ := hflat
    simp only [BModalFormula.eval_bbx, BModalFormula.eval_var, Set.mem_ofPred_eq, evalFlat,
      decide_eq_true_eq, mem_incomingFirstStates]
    rintro hall S' ⟨u, hadj, rfl⟩
    rw [hflush u hadj]
    exact hall u hadj

private theorem flatRun_stabilizes {k : ℕ} {V : Type u} [Finite V] (ψ : MuFormula k)
    (G : LabeledDigraph k V) (T : Timing G) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ v : V,
      ((flatFormulaToAutomaton ψ).run G T t).node v =
        ((flatFormulaToAutomaton ψ).run G T T₀).node v := by
  classical
  let _ := Fintype.ofFinite V
  have hnode : ∀ v : V, ∃ tv : ℕ, ∀ t ≥ tv,
      ((flatFormulaToAutomaton ψ).run G T t).node v =
        ((flatFormulaToAutomaton ψ).run G T tv).node v := by
    intro v
    have haux : ∀ d : ℕ, ∀ t₀ : ℕ,
        Fintype.card (Fin k ⊕ Fin (ψ.varMax + 1)) -
          (((flatFormulaToAutomaton ψ).run G T t₀).node v).card ≤ d →
        ∃ tv ≥ t₀, ∀ t ≥ tv,
          ((flatFormulaToAutomaton ψ).run G T t).node v =
            ((flatFormulaToAutomaton ψ).run G T tv).node v := by
      intro d
      induction d with
      | zero =>
        intro t₀ hd
        refine ⟨t₀, le_rfl, fun t ht ↦ ?_⟩
        have hsub := flatRun_subset_mono ψ G T ht v
        have hle := Finset.card_le_univ (((flatFormulaToAutomaton ψ).run G T t).node v)
        have hcard : (((flatFormulaToAutomaton ψ).run G T t₀).node v).card =
            (((flatFormulaToAutomaton ψ).run G T t).node v).card := by
          have := Finset.card_le_card hsub
          omega
        exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
      | succ d ih =>
        intro t₀ hd
        by_cases hstab : ∀ t ≥ t₀,
            ((flatFormulaToAutomaton ψ).run G T t).node v =
              ((flatFormulaToAutomaton ψ).run G T t₀).node v
        · exact ⟨t₀, le_rfl, hstab⟩
        · push Not at hstab
          obtain ⟨t₁, ht₁, hne⟩ := hstab
          have hsub := flatRun_subset_mono ψ G T ht₁ v
          have hlt : (((flatFormulaToAutomaton ψ).run G T t₀).node v).card <
              (((flatFormulaToAutomaton ψ).run G T t₁).node v).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne h.symm⟩)
          obtain ⟨tv, htv, hres⟩ := ih t₁ (by omega)
          exact ⟨tv, le_trans ht₁ htv, hres⟩
    obtain ⟨tv, _, hres⟩ := haux (Fintype.card (Fin k ⊕ Fin (ψ.varMax + 1))) 0 (Nat.sub_le _ _)
    exact ⟨tv, hres⟩
  choose tv htv using hnode
  let T₀ : ℕ := (Finset.univ : Finset V).sup tv
  refine ⟨T₀, fun t ht v ↦ ?_⟩
  have hvle : tv v ≤ T₀ := Finset.le_sup (Finset.mem_univ v)
  rw [htv v t (le_trans hvle ht), htv v T₀ hvle]

private theorem flatRun_edge_flushes {k : ℕ} {V : Type u} (ψ : MuFormula k)
    (G : LabeledDigraph k V) (T : Timing G) {T₀ : ℕ}
    (hstab : ∀ t ≥ T₀, ∀ v : V,
      ((flatFormulaToAutomaton ψ).run G T t).node v =
        ((flatFormulaToAutomaton ψ).run G T T₀).node v)
    {u v : V} (hadj : G.graph.Adj u v) :
    ∃ Te ≥ T₀, ∀ t ≥ Te,
      ((flatFormulaToAutomaton ψ).run G T t).edge u v =
        NonemptySeq.singleton (((flatFormulaToAutomaton ψ).run G T T₀).node u) := by
  have hstep : ∀ t ≥ T₀,
      ((flatFormulaToAutomaton ψ).run G T (t + 1)).edge u v =
        if T.edge t u v = true then
          (((flatFormulaToAutomaton ψ).run G T t).edge u v).popfirst
        else
          ((flatFormulaToAutomaton ψ).run G T t).edge u v := by
    intro t ht
    have hlast : (((flatFormulaToAutomaton ψ).run G T t).edge u v).last =
        ((flatFormulaToAutomaton ψ).run G T (t + 1)).node u := by
      rw [(flatFormulaToAutomaton ψ).run_edge_last G T t u v,
        hstab t ht u, hstab (t + 1) (Nat.le_succ_of_le ht) u]
    rw [DistributedAutomaton.run_succ] at hlast
    cases hedge : T.edge t u v with
    | false =>
      rw [DistributedAutomaton.run_succ, (flatFormulaToAutomaton ψ).runStep_edge_false G hedge]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact NonemptySeq.pushlast_eq_self hlast
    | true =>
      rw [DistributedAutomaton.run_succ, (flatFormulaToAutomaton ψ).runStep_edge_true G hedge]
      simp only [↓reduceIte]
      exact congrArg NonemptySeq.popfirst (NonemptySeq.pushlast_eq_self hlast)
  have hstay : ∀ Te ≥ T₀, (((flatFormulaToAutomaton ψ).run G T Te).edge u v).length = 1 →
      ∀ t ≥ Te, ((flatFormulaToAutomaton ψ).run G T t).edge u v =
        NonemptySeq.singleton (((flatFormulaToAutomaton ψ).run G T T₀).node u) := by
    intro Te hTe hlen1 t ht
    have hsing : ∀ s ≥ Te, ((flatFormulaToAutomaton ψ).run G T s).edge u v =
        ((flatFormulaToAutomaton ψ).run G T Te).edge u v := by
      intro s hs
      induction hs with
      | refl => rfl
      | @step m hm ih =>
        rw [hstep m (le_trans hTe hm), ih]
        split_ifs
        · exact NonemptySeq.popfirst_of_length_eq_one hlen1
        · rfl
    rw [hsing t ht, NonemptySeq.eq_singleton_of_length_eq_one hlen1,
      (flatFormulaToAutomaton ψ).run_edge_last G T Te u v, hstab Te hTe u]
  have hshrink : ∀ d : ℕ, ∀ t ≥ T₀,
      (((flatFormulaToAutomaton ψ).run G T t).edge u v).length - 1 ≤ d →
      ∃ Te ≥ t, (((flatFormulaToAutomaton ψ).run G T Te).edge u v).length = 1 := by
    intro d
    induction d with
    | zero =>
      intro t _ hd
      have hpos := NonemptySeq.length_pos (((flatFormulaToAutomaton ψ).run G T t).edge u v)
      exact ⟨t, le_rfl, by omega⟩
    | succ d ih =>
      intro t ht hd
      by_cases h1 : (((flatFormulaToAutomaton ψ).run G T t).edge u v).length = 1
      · exact ⟨t, le_rfl, h1⟩
      · obtain ⟨s, hts, hsact⟩ := T.fair_edge t u v hadj
        have hlen_le : ∀ r ≥ t,
            (((flatFormulaToAutomaton ψ).run G T r).edge u v).length ≤
              (((flatFormulaToAutomaton ψ).run G T t).edge u v).length := by
          intro r hr
          induction hr with
          | refl => exact le_rfl
          | @step m hm ihle =>
            rw [hstep m (le_trans ht hm)]
            split_ifs
            · by_cases hlen : (((flatFormulaToAutomaton ψ).run G T m).edge u v).length = 1
              · rw [NonemptySeq.popfirst_of_length_eq_one hlen]; exact ihle
              · have hge2 : 2 ≤ (((flatFormulaToAutomaton ψ).run G T m).edge u v).length := by
                  have := NonemptySeq.length_pos (((flatFormulaToAutomaton ψ).run G T m).edge u v)
                  omega
                rw [NonemptySeq.length_popfirst_of_two_le hge2]
                omega
            · exact ihle
        by_cases h1s : (((flatFormulaToAutomaton ψ).run G T s).edge u v).length = 1
        · exact ⟨s, le_of_lt hts, h1s⟩
        · have hge2 : 2 ≤ (((flatFormulaToAutomaton ψ).run G T s).edge u v).length := by
            have := NonemptySeq.length_pos (((flatFormulaToAutomaton ψ).run G T s).edge u v)
            omega
          have hdec : (((flatFormulaToAutomaton ψ).run G T (s + 1)).edge u v).length =
              (((flatFormulaToAutomaton ψ).run G T s).edge u v).length - 1 := by
            rw [hstep s (le_trans ht (le_of_lt hts)), hsact]
            simp only [↓reduceIte]
            exact NonemptySeq.length_popfirst_of_two_le hge2
          have hle_s := hlen_le s (le_of_lt hts)
          obtain ⟨Te, hTe, hTe1⟩ := ih (s + 1) (le_trans ht (Nat.le_succ_of_le (le_of_lt hts)))
            (by omega)
          exact ⟨Te, le_trans (Nat.le_succ_of_le (le_of_lt hts)) hTe, hTe1⟩
  obtain ⟨Te, hTe, hlen1⟩ := hshrink
    ((((flatFormulaToAutomaton ψ).run G T T₀).edge u v).length - 1) T₀ le_rfl le_rfl
  exact ⟨Te, hTe, hstay Te hTe hlen1⟩

/-- For any flat `MuFormula`, `flatFormulaToAutomaton ψ` accepts `(G, v)` under every fair timing
`T` if and only if `ψ.Satisfies G v`. -/
theorem flatFormulaToAutomaton_acceptsUnder_iff {k : ℕ} {V : Type u} [Finite V]
    {ψ : MuFormula k} (hflat : ∀ j : Fin (ψ.varMax + 1), (ψ.eqns j).IsFlat)
    (G : LabeledDigraph k V) (T : Timing G) (v : V) :
    (flatFormulaToAutomaton ψ).AcceptsUnder G T v ↔ ψ.Satisfies G v := by
  classical
  let _ := Fintype.ofFinite V
  let A := flatFormulaToAutomaton ψ
  let varVal : ℕ → Fin (ψ.varMax + 1) → Set V := fun t j ↦
    { w : V | Sum.inr j ∈ (A.run G T t).node w }
  -- Part 1 (`V^t ≤ L`): by induction on `t`.
  have hle_lfp : ∀ t : ℕ, varVal t ≤ ψ.lfp G := by
    intro t
    induction t with
    | zero =>
      intro j w hw
      change Sum.inr j ∈ (A.run G T 0).node w at hw
      rw [DistributedAutomaton.run_zero_node, flatFormulaToAutomaton_init] at hw
      simp at hw
    | succ t ih =>
      intro j w hw
      cases hact : T.node t w with
      | false =>
        change Sum.inr j ∈ (A.run G T (t + 1)).node w at hw
        rw [DistributedAutomaton.run_succ, A.runStep_node_false G hact] at hw
        exact ih j hw
      | true =>
        change Sum.inr j ∈ (A.run G T (t + 1)).node w at hw
        rw [DistributedAutomaton.run_succ, A.runStep_node_true G hact,
          flatFormulaToAutomaton_trans] at hw
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Sum.inr.injEq, exists_eq_right] at hw
        rcases hw with hprev | heval
        · exact ih j hprev
        · have hmemOp : w ∈ ψ.operator G (varVal t) j := by
            rw [MuFormula.operator_apply]
            exact evalFlat_imp_eval ψ G T t w (hflat j) heval
          have hmono := (ψ.operator G).monotone ih j hmemOp
          rwa [ψ.operator_lfp G] at hmono
  -- Part 2 (`L ≤ V^{T₀}`): stabilize all nodes, flush all edge buffers, and apply Knaster-Tarski.
  obtain ⟨T₀, hstab⟩ := flatRun_stabilizes ψ G T
  have hflush_all : ∃ T₁ ≥ T₀, ∀ t ≥ T₁, ∀ u w : V, G.graph.Adj u w →
      ((A.run G T t).edge u w).first = (A.run G T t).node u := by
    have hedge : ∀ p : V × V, ∃ Tp ≥ T₀, G.graph.Adj p.1 p.2 → ∀ t ≥ Tp,
        (A.run G T t).edge p.1 p.2 = NonemptySeq.singleton ((A.run G T T₀).node p.1) := by
      intro p
      by_cases hadj : G.graph.Adj p.1 p.2
      · obtain ⟨Te, hTe, hres⟩ := flatRun_edge_flushes ψ G T hstab hadj
        exact ⟨Te, hTe, fun _ ↦ hres⟩
      · exact ⟨T₀, le_rfl, fun h ↦ False.elim (hadj h)⟩
    choose Tp hTp₀ hTp using hedge
    let T₁ : ℕ := max T₀ ((Finset.univ : Finset (V × V)).sup Tp)
    refine ⟨T₁, le_max_left _ _, fun t ht u w hadj ↦ ?_⟩
    have hle : Tp (u, w) ≤ T₁ :=
      le_trans (Finset.le_sup (Finset.mem_univ (u, w))) (le_max_right _ _)
    rw [hTp (u, w) hadj t (le_trans hle ht), NonemptySeq.first_singleton,
      hstab t (le_trans (le_max_left _ _) ht) u]
  obtain ⟨T₁, hT₁, hflushed⟩ := hflush_all
  have hlfp_le : ψ.lfp G ≤ varVal T₀ := by
    refine ψ.lfp_le G fun j w hw ↦ ?_
    obtain ⟨t, ht, hact⟩ := T.fair_node T₁ w
    have ht₀ : T₀ ≤ t := le_trans hT₁ (le_of_lt ht)
    have hvar_eq : varVal t = varVal T₀ := by
      funext i
      ext x
      change Sum.inr i ∈ (A.run G T t).node x ↔ Sum.inr i ∈ (A.run G T T₀).node x
      rw [hstab t ht₀ x]
    have hw' : w ∈ (ψ.eqns j).eval G (varVal t) := by
      rw [MuFormula.operator_apply] at hw
      rwa [hvar_eq]
    have heval : evalFlat ((A.run G T t).node w) (incomingFirstStates G (A.run G T t) w)
        (ψ.eqns j) = true :=
      eval_imp_evalFlat_of_flushed ψ G T t w
        (fun u hadj ↦ hflushed t (le_of_lt ht) u w hadj) (hflat j) hw'
    have hstepEq : (A.run G T T₀).node w = (A.run G T (t + 1)).node w :=
      (hstab (t + 1) (Nat.le_succ_of_le ht₀) w).symm
    change Sum.inr j ∈ (A.run G T T₀).node w
    rw [hstepEq, DistributedAutomaton.run_succ, A.runStep_node_true G hact,
      flatFormulaToAutomaton_trans]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Sum.inr.injEq, exists_eq_right]
    exact Or.inr heval
  -- Combine both directions.
  rw [DistributedAutomaton.acceptsUnder_iff, MuFormula.satisfies_iff_mem_lfp]
  constructor
  · rintro ⟨t, ht⟩
    rw [flatFormulaToAutomaton_accept] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact hle_lfp t 0 ht
  · intro hv
    have hv₀ : Sum.inr 0 ∈ (A.run G T T₀).node v := hlfp_le 0 hv
    refine ⟨T₀, ?_⟩
    rw [flatFormulaToAutomaton_accept]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv₀

/-- On any finite digraph and under any fair timing, `formulaToAutomaton φ` accepts `(G, v)` iff
`φ.Satisfies G v`. -/
theorem formulaToAutomaton_acceptsUnder_iff {k : ℕ} {V : Type u} [Finite V]
    (φ : MuFormula k) (G : LabeledDigraph k V) (T : Timing G) (v : V) :
    (formulaToAutomaton φ).AcceptsUnder G T v ↔ φ.Satisfies G v := by
  change (flatFormulaToAutomaton φ.flatten).AcceptsUnder G T v ↔ φ.Satisfies G v
  rw [flatFormulaToAutomaton_acceptsUnder_iff (fun j ↦ φ.flatten_isFlat j) G T v,
    φ.flatten_satisfies_iff G v]

/-- The automaton produced by `formulaToAutomaton` is asynchronous (Section 4). -/
theorem formulaToAutomaton_isAsynchronous {k : ℕ} (φ : MuFormula k) :
    (formulaToAutomaton φ).IsAsynchronous := by
  rw [DistributedAutomaton.isAsynchronous_iff]
  intro n G Ts
  rw [DistributedAutomaton.consistent_iff]
  intro v
  by_cases h : φ.Satisfies G v
  · exact Or.inl fun T _ ↦ (formulaToAutomaton_acceptsUnder_iff φ G T v).mpr h
  · exact Or.inr fun T _ hacc ↦ h ((formulaToAutomaton_acceptsUnder_iff φ G T v).mp hacc)

/-- Proposition 2 (`prp:logic-to-automata`): for every formula `φ` of the backward `μ`-fragment,
`formulaToAutomaton φ` is an effectively constructed quasi-acyclic asynchronous distributed
automaton equivalent to `φ` on all finite labeled digraphs. -/
theorem logic_to_automata {k : ℕ} (φ : MuFormula k) :
    (formulaToAutomaton φ).IsQuasiAcyclic ∧
    (formulaToAutomaton φ).IsAsynchronous ∧
    (∀ {V : Type u} [Finite V] (G : LabeledDigraph k V) (v : V),
      (formulaToAutomaton φ).Accepts G v ↔ φ.Satisfies G v) :=
  ⟨formulaToAutomaton_isQuasiAcyclic φ,
    formulaToAutomaton_isAsynchronous φ,
    fun G v ↦ by
      rw [DistributedAutomaton.accepts_iff]
      exact formulaToAutomaton_acceptsUnder_iff φ G (Timing.sync G) v⟩

/-- Set-level inclusion `Σ₁ ⊆ QAA` from Proposition 2 (`prp:logic-to-automata`). -/
theorem sigmaOne_subset_qaa (k : ℕ) : SigmaOne k ⊆ QAA k := by
  intro P hP
  obtain ⟨φ, rfl⟩ := mem_sigmaOne_iff.mp hP
  have heq : (formulaToAutomaton φ).Recognizes = φ.Defines := by
    ext x
    refine Quotient.inductionOn x fun G ↦ ?_
    simp only [DistributedAutomaton.mem_recognizes_mk, MuFormula.mem_defines_mk]
    rw [DistributedAutomaton.accepts_iff]
    exact formulaToAutomaton_acceptsUnder_iff φ G.digraph (Timing.sync G.digraph) G.root
  rw [← heq]
  exact recognizes_mem_qaa (formulaToAutomaton_isQuasiAcyclic φ)
    (formulaToAutomaton_isAsynchronous φ)

end Papers.arxiv_1611_08554
