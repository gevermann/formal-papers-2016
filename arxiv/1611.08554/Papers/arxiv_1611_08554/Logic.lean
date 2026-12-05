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

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_1611_08554.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Backward Modal Logic and the Backward Mu-Fragment

Formalizes the logical syntax and least-fixpoint semantics from Section 2 (`sec:preliminaries`) of
Fabian Reiter, *Asynchronous Distributed Automata: A Characterization of the Modal Mu-Fragment*
(`arXiv:1611.08554`, ICALP 2017).

## Main definitions

- `BModalFormula`: positive-variable backward modal logic with `k` propositional constants and `n`
  propositional variables.
- `MuFormula`: simultaneous least-fixpoint formulas `μ (X₀, ..., X_m) . (φ₀, ..., φ_m)` of the
  backward `μ`-fragment.
- `MuFormula.operator`, `MuFormula.lfp`, `MuFormula.approximant`, `MuFormula.Satisfies`,
  `MuFormula.Defines`, `SigmaOne`: monotone operator, Knaster-Tarski least fixpoint via
  `OrderHom.lfp`, finite approximant sequence, and definable digraph properties `Σ₁`.

## Main results

- `BModalFormula.eval_mono`: monotonicity of backward modal evaluation in variable assignments.
- `MuFormula.approximant_stabilizes`: finite stabilization of the approximant sequence to `lfp`
  on finite digraphs.
- `MuFormula.satisfies_mapIso_iff`: isomorphism invariance of the backward `μ`-fragment.
-/

public section

namespace Papers.arxiv_1611_08554

universe u v

/-! ### Backward Modal Logic -/

/-- Formulas of backward modal logic with `k` propositional constants and `n` propositional
variables (occurring only positively). -/
inductive BModalFormula (k n : ℕ) : Type
  /-- Logical falsehood `⊥`. -/
  | bot : BModalFormula k n
  /-- Logical truth `⊤`. -/
  | top : BModalFormula k n
  /-- Positive propositional constant `C_i`. -/
  | const : Fin k → BModalFormula k n
  /-- Negated propositional constant `¬C_i`. -/
  | negConst : Fin k → BModalFormula k n
  /-- Propositional variable `X_j` (positive occurrence only). -/
  | var : Fin n → BModalFormula k n
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or : BModalFormula k n → BModalFormula k n → BModalFormula k n
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and : BModalFormula k n → BModalFormula k n → BModalFormula k n
  /-- Backward diamond `◇⁻¹ φ` (some incoming neighbor satisfies `φ`). -/
  | bdm : BModalFormula k n → BModalFormula k n
  /-- Backward box `□⁻¹ φ` (all incoming neighbors satisfy `φ`). -/
  | bbx : BModalFormula k n → BModalFormula k n
  deriving DecidableEq

namespace BModalFormula

variable {k n : ℕ} {V : Type u} {W : Type v}

/-- Semantics `⟦φ⟧_{G, α}` of a backward modal formula on `G` under variable assignment `val`. -/
def eval (G : LabeledDigraph k V) (val : Fin n → Set V) : BModalFormula k n → Set V
  | .bot => ∅
  | .top => Set.univ
  | .const i => { v : V | G.label v i = true }
  | .negConst i => { v : V | G.label v i = false }
  | .var j => val j
  | .or φ₁ φ₂ => eval G val φ₁ ∪ eval G val φ₂
  | .and φ₁ φ₂ => eval G val φ₁ ∩ eval G val φ₂
  | .bdm φ => { v : V | ∃ u : V, G.graph.Adj u v ∧ u ∈ eval G val φ }
  | .bbx φ => { v : V | ∀ u : V, G.graph.Adj u v → u ∈ eval G val φ }

@[simp]
theorem eval_bot (G : LabeledDigraph k V) (val : Fin n → Set V) :
    eval G val .bot = ∅ := by rfl

@[simp]
theorem eval_top (G : LabeledDigraph k V) (val : Fin n → Set V) :
    eval G val .top = Set.univ := by rfl

@[simp]
theorem eval_const (G : LabeledDigraph k V) (val : Fin n → Set V) (i : Fin k) :
    eval G val (.const i) = { v : V | G.label v i = true } := by rfl

@[simp]
theorem eval_negConst (G : LabeledDigraph k V) (val : Fin n → Set V) (i : Fin k) :
    eval G val (.negConst i) = { v : V | G.label v i = false } := by rfl

@[simp]
theorem eval_var (G : LabeledDigraph k V) (val : Fin n → Set V) (j : Fin n) :
    eval G val (.var j) = val j := by rfl

@[simp]
theorem eval_or (G : LabeledDigraph k V) (val : Fin n → Set V) (φ₁ φ₂ : BModalFormula k n) :
    eval G val (.or φ₁ φ₂) = eval G val φ₁ ∪ eval G val φ₂ := by rfl

@[simp]
theorem eval_and (G : LabeledDigraph k V) (val : Fin n → Set V) (φ₁ φ₂ : BModalFormula k n) :
    eval G val (.and φ₁ φ₂) = eval G val φ₁ ∩ eval G val φ₂ := by rfl

@[simp]
theorem eval_bdm (G : LabeledDigraph k V) (val : Fin n → Set V) (φ : BModalFormula k n) :
    eval G val (.bdm φ) = { v : V | ∃ u : V, G.graph.Adj u v ∧ u ∈ eval G val φ } := by rfl

@[simp]
theorem eval_bbx (G : LabeledDigraph k V) (val : Fin n → Set V) (φ : BModalFormula k n) :
    eval G val (.bbx φ) = { v : V | ∀ u : V, G.graph.Adj u v → u ∈ eval G val φ } := by rfl

/-- Evaluation is monotone in the variable assignment because variables occur only positively. -/
theorem eval_mono (G : LabeledDigraph k V) (φ : BModalFormula k n) :
    Monotone (fun val : Fin n → Set V ↦ φ.eval G val) := by
  intro val₁ val₂ hle
  induction φ with
  | bot => exact le_rfl
  | top => exact le_rfl
  | const _ => exact le_rfl
  | negConst _ => exact le_rfl
  | var j => exact hle j
  | or φ₁ φ₂ ih₁ ih₂ => exact Set.union_subset_union ih₁ ih₂
  | and φ₁ φ₂ ih₁ ih₂ => exact Set.inter_subset_inter ih₁ ih₂
  | bdm φ ih =>
    rintro v ⟨u, hadj, hu⟩
    exact ⟨u, hadj, ih hu⟩
  | bbx φ ih =>
    intro v hv u hadj
    exact ih (hv u hadj)

/-- Evaluation commutes with labeled digraph isomorphisms. -/
theorem eval_mapIso {G : LabeledDigraph k V} {H : LabeledDigraph k W}
    (e : G.Iso H) (val : Fin n → Set W) (φ : BModalFormula k n) (v : V) :
    e.toEquiv v ∈ φ.eval H val ↔ v ∈ φ.eval G (fun j ↦ e.toEquiv ⁻¹' val j) := by
  induction φ generalizing v with
  | bot => simp
  | top => simp
  | const i => simp [e.map_label' v]
  | negConst i => simp [e.map_label' v]
  | var j => simp
  | or φ₁ φ₂ ih₁ ih₂ => simp [ih₁ v, ih₂ v]
  | and φ₁ φ₂ ih₁ ih₂ => simp [ih₁ v, ih₂ v]
  | bdm φ ih =>
    simp only [eval_bdm, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hadj, hw⟩
      have hadj' : G.graph.Adj (e.toEquiv.symm w) v := by
        have h := (e.symm.map_adj' w (e.toEquiv v)).mp hadj
        simpa only [LabeledDigraph.Iso.symm_toEquiv, Equiv.symm_apply_apply] using h
      refine ⟨e.toEquiv.symm w, hadj', ?_⟩
      exact (ih (e.toEquiv.symm w)).mp (by simpa using hw)
    · rintro ⟨u, hadj, hu⟩
      exact ⟨e.toEquiv u, (e.map_adj' u v).mp hadj, (ih u).mpr hu⟩
  | bbx φ ih =>
    simp only [eval_bbx, Set.mem_ofPred_eq]
    constructor
    · intro hv u hadj
      exact (ih u).mp (hv (e.toEquiv u) ((e.map_adj' u v).mp hadj))
    · intro hv w hadj
      have hadj' : G.graph.Adj (e.toEquiv.symm w) v := by
        have h := (e.symm.map_adj' w (e.toEquiv v)).mp hadj
        simpa only [LabeledDigraph.Iso.symm_toEquiv, Equiv.symm_apply_apply] using h
      have hu := hv (e.toEquiv.symm w) hadj'
      simpa using (ih (e.toEquiv.symm w)).mpr hu

/-- Finite disjunction of a list of backward modal formulas (empty list maps to `⊥`). -/
def bigOr : List (BModalFormula k n) → BModalFormula k n
  | [] => .bot
  | φ :: φs => .or φ (bigOr φs)

/-- Finite conjunction of a list of backward modal formulas (empty list maps to `⊤`). -/
def bigAnd : List (BModalFormula k n) → BModalFormula k n
  | [] => .top
  | φ :: φs => .and φ (bigAnd φs)

@[simp]
theorem mem_eval_bigOr (G : LabeledDigraph k V) (val : Fin n → Set V)
    (l : List (BModalFormula k n)) (v : V) :
    v ∈ (bigOr l).eval G val ↔ ∃ φ ∈ l, v ∈ φ.eval G val := by
  induction l with
  | nil => simp [bigOr]
  | cons φ φs ih =>
    simp only [bigOr, eval_or, Set.mem_union, List.mem_cons, exists_eq_or_imp, ih]

@[simp]
theorem mem_eval_bigAnd (G : LabeledDigraph k V) (val : Fin n → Set V)
    (l : List (BModalFormula k n)) (v : V) :
    v ∈ (bigAnd l).eval G val ↔ ∀ φ ∈ l, v ∈ φ.eval G val := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ φs ih =>
    simp only [bigAnd, eval_and, Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp, ih]

end BModalFormula

/-! ### The Backward μ-Fragment -/

/-- A formula of the backward `μ`-fragment in simultaneous least-fixpoint form
`μ (X₀, ..., X_m) . (φ₀, ..., φ_m)` (Section 2). -/
@[ext]
structure MuFormula (k : ℕ) : Type where
  /-- Highest variable index `m`, giving `m + 1` bound variables `X₀, ..., X_m`. -/
  varMax : ℕ
  /-- The system of backward modal formulas `(φ₀, ..., φ_m)`. -/
  eqns : Fin (varMax + 1) → BModalFormula k (varMax + 1)

namespace MuFormula

variable {k : ℕ} {V : Type u} {W : Type v}

/-- The monotone operator `𝒪 : (𝒫(V))^{m+1} → (𝒫(V))^{m+1}` induced by a `MuFormula`. -/
def operator (φ : MuFormula k) (G : LabeledDigraph k V) :
    (Fin (φ.varMax + 1) → Set V) →o (Fin (φ.varMax + 1) → Set V) where
  toFun val i := (φ.eqns i).eval G val
  monotone' _ _ hle i := BModalFormula.eval_mono G (φ.eqns i) hle

@[simp]
theorem operator_apply (φ : MuFormula k) (G : LabeledDigraph k V)
    (val : Fin (φ.varMax + 1) → Set V) (i : Fin (φ.varMax + 1)) :
    φ.operator G val i = (φ.eqns i).eval G val := by rfl

/-- The Knaster-Tarski least fixpoint `L⃗` of `φ.operator G`. -/
def lfp (φ : MuFormula k) (G : LabeledDigraph k V) : Fin (φ.varMax + 1) → Set V :=
  (φ.operator G).lfp

theorem operator_lfp (φ : MuFormula k) (G : LabeledDigraph k V) :
    φ.operator G (φ.lfp G) = φ.lfp G :=
  OrderHom.map_lfp (φ.operator G)

theorem lfp_le (φ : MuFormula k) (G : LabeledDigraph k V)
    {val : Fin (φ.varMax + 1) → Set V} (h : φ.operator G val ≤ val) :
    φ.lfp G ≤ val :=
  OrderHom.lfp_le (φ.operator G) h

/-- The sequence of approximants `L⃗^0 = (∅, ..., ∅)`, `L⃗^{j+1} = 𝒪(L⃗^j)` (Section 2). -/
def approximant (φ : MuFormula k) (G : LabeledDigraph k V) :
    ℕ → Fin (φ.varMax + 1) → Set V
  | 0 => ⊥
  | j + 1 => φ.operator G (φ.approximant G j)

@[simp]
theorem approximant_zero (φ : MuFormula k) (G : LabeledDigraph k V) :
    φ.approximant G 0 = ⊥ := by rfl

@[simp]
theorem approximant_succ (φ : MuFormula k) (G : LabeledDigraph k V) (j : ℕ) :
    φ.approximant G (j + 1) = φ.operator G (φ.approximant G j) := by rfl

theorem approximant_mono (φ : MuFormula k) (G : LabeledDigraph k V) :
    Monotone (φ.approximant G) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (φ.operator G).monotone ih

theorem approximant_le_lfp (φ : MuFormula k) (G : LabeledDigraph k V) (j : ℕ) :
    φ.approximant G j ≤ φ.lfp G := by
  induction j with
  | zero => exact bot_le
  | succ j ih =>
    calc φ.approximant G (j + 1) = φ.operator G (φ.approximant G j) := rfl
      _ ≤ φ.operator G (φ.lfp G) := (φ.operator G).monotone ih
      _ = φ.lfp G := φ.operator_lfp G

/-- On any finite digraph, the approximant sequence reaches a fixpoint in finitely many steps,
and that fixpoint equals `φ.lfp G` (Section 2). -/
theorem approximant_stabilizes [Finite V] (φ : MuFormula k) (G : LabeledDigraph k V) :
    ∃ n : ℕ, φ.approximant G (n + 1) = φ.approximant G n ∧ φ.approximant G n = φ.lfp G := by
  classical
  let _ := Fintype.ofFinite V
  let score : ℕ → ℕ := fun j ↦
    ((Finset.univ : Finset (Fin (φ.varMax + 1) × V)).filter
      (fun p ↦ p.2 ∈ φ.approximant G j p.1)).card
  have hbound : ∀ j, score j ≤ (φ.varMax + 1) * Fintype.card V := by
    intro j
    calc score j ≤ (Finset.univ : Finset (Fin (φ.varMax + 1) × V)).card :=
          Finset.card_filter_le _ _
      _ = (φ.varMax + 1) * Fintype.card V := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hstrict : ∀ j, φ.approximant G (j + 1) ≠ φ.approximant G j → score j < score (j + 1) := by
    intro j hne
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact φ.approximant_mono G (Nat.le_succ j) p.1 hp
    · intro heq
      apply hne
      funext i
      ext v
      have hv := congrArg (fun s : Finset (Fin (φ.varMax + 1) × V) ↦ (i, v) ∈ s) heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact iff_of_eq hv.symm
  have hex : ∃ n : ℕ, φ.approximant G (n + 1) = φ.approximant G n := by
    by_contra hall
    push Not at hall
    have hge : ∀ j, j ≤ score j := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt := hstrict j (hall j)
        omega
    have hbig := hge ((φ.varMax + 1) * Fintype.card V + 1)
    have hle := hbound ((φ.varMax + 1) * Fintype.card V + 1)
    omega
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, hn, le_antisymm (φ.approximant_le_lfp G n) ?_⟩
  exact φ.lfp_le G (le_of_eq hn)

/-- Semantics `⟦φ⟧_G`: the first component `L₀` of the least fixpoint. -/
def eval (φ : MuFormula k) (G : LabeledDigraph k V) : Set V :=
  φ.lfp G 0

/-- A pointed digraph `(G, v)` satisfies `φ` iff `v ∈ ⟦φ⟧_G` (`(G, v) ⊨ φ`). -/
def Satisfies (φ : MuFormula k) (G : LabeledDigraph k V) (v : V) : Prop :=
  v ∈ φ.eval G

theorem satisfies_iff_mem_lfp (φ : MuFormula k) (G : LabeledDigraph k V) (v : V) :
    φ.Satisfies G v ↔ v ∈ φ.lfp G 0 := by rfl

/-- Satisfaction is invariant under labeled digraph isomorphism. -/
theorem satisfies_mapIso_iff {G : LabeledDigraph k V} {H : LabeledDigraph k W}
    (φ : MuFormula k) (e : G.Iso H) (v : V) :
    φ.Satisfies H (e.toEquiv v) ↔ φ.Satisfies G v := by
  have hlfp : ∀ i : Fin (φ.varMax + 1), ∀ u : V,
      e.toEquiv u ∈ φ.lfp H i ↔ u ∈ φ.lfp G i := by
    have hle₁ : φ.lfp G ≤ fun i ↦ e.toEquiv ⁻¹' φ.lfp H i := by
      refine φ.lfp_le G fun i u hu ↦ ?_
      have hu' : e.toEquiv u ∈ (φ.eqns i).eval H (φ.lfp H) :=
        (BModalFormula.eval_mapIso e (φ.lfp H) (φ.eqns i) u).mpr hu
      change e.toEquiv u ∈ φ.operator H (φ.lfp H) i at hu'
      rwa [φ.operator_lfp H] at hu'
    have hle₂ : φ.lfp H ≤ fun i ↦ e.symm.toEquiv ⁻¹' φ.lfp G i := by
      refine φ.lfp_le H fun i w hw ↦ ?_
      have hw' : e.symm.toEquiv w ∈ (φ.eqns i).eval G (φ.lfp G) :=
        (BModalFormula.eval_mapIso e.symm (φ.lfp G) (φ.eqns i) w).mpr hw
      change e.symm.toEquiv w ∈ φ.operator G (φ.lfp G) i at hw'
      rwa [φ.operator_lfp G] at hw'
    intro i u
    constructor
    · intro h
      have h' := hle₂ i h
      simpa only [Set.mem_preimage, LabeledDigraph.Iso.symm_toEquiv,
        Equiv.symm_apply_apply] using h'
    · intro h
      exact hle₁ i h
  exact hlfp 0 v

/-- The digraph property defined by `φ` (on pointed digraphs modulo isomorphism). -/
def Defines (φ : MuFormula k) : DigraphProperty k :=
  { x : IsoPointedDigraph k |
      Quotient.lift (fun P : PointedDigraph k ↦ φ.Satisfies P.digraph P.root)
        (by
          intro P₁ P₂ hrel
          obtain ⟨e, hroot⟩ :=
            (PointedDigraph.isIso_iff P₁ P₂).mp ((PointedDigraph.isoSetoid_rel_iff P₁ P₂).mp hrel)
          exact propext (by rw [← hroot]; exact (φ.satisfies_mapIso_iff e P₁.root).symm))
        x }

@[simp]
theorem mem_defines_mk (φ : MuFormula k) (P : PointedDigraph k) :
    (Quotient.mk (PointedDigraph.isoSetoid k) P : IsoPointedDigraph k) ∈ φ.Defines ↔
      φ.Satisfies P.digraph P.root := by rfl

end MuFormula

/-- `Σ₁`: the class of `k`-bit digraph properties definable in the backward `μ`-fragment. -/
def SigmaOne (k : ℕ) : Set (DigraphProperty k) :=
  { P | ∃ φ : MuFormula k, φ.Defines = P }

theorem mem_sigmaOne_iff {k : ℕ} {P : DigraphProperty k} :
    P ∈ SigmaOne k ↔ ∃ φ : MuFormula k, φ.Defines = P := by rfl

end Papers.arxiv_1611_08554
