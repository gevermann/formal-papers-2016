module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Stay, Lucius Gregory Meredith, "Logic
   as a distributive law", arXiv:1610.02247, https://arxiv.org/abs/1610.02247. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.CombinatoryLogic.Confluence
public import Cslib.Languages.CombinatoryLogic.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_1610_02247.MultisortedLawvere

import Mathlib.Tactic.Basic

/-!
# Modal Operators Parametric in Contexts and SKI Arrow Types

This module formalizes Section 9 of Mike Stay and Lucius Gregory Meredith's "Logic as a
distributive law" (`arXiv:1610.02247`, `main.tex:502-552`):

- **One-hole term context derivation (`main.tex:543`)**: equivalence `oneHoleContextEquiv` between
  replacing each `(k + 1)`-ary constructor with `k + 1` constructors of arity `k` (one per hole
  position `i : Fin (k + 1)`) and replacing `S` with `S + 1` (`Option S`) with a unique hole.
- **Generic context-parametric modal operator (`main.tex:545-549`)**:
  `contextModalPoint R C u v = { t | ReflTransGen R (C t u) v }`, its covariant join lifting
  `contextModalExists R C A B` (`main.tex:510, 536`), and its universal-input realizability lifting
  `contextModalArrow R C A B` (`main.tex:504`).
- **SKI arrow types (`Th(Arrow)`, `Th(SKIArr)`, `main.tex:512-540`)**: `SKIArr2Model`,
  `skiArrowPoint u v` (`α(u ⇛ v)`), `skiArrow A B`, and unconditional realizability soundness for
  the `I`, `K`, and `S` combinators (`ski_I_mem_arrow`, `ski_K_mem_arrow`, `ski_S_mem_arrow`).
- **Formalization-note separation theorems**:
  1. `ski_existential_arrow_ne_universal` (`main.tex:504` vs `main.tex:510, 536-537`): covariant
     join `⋃_{u ∈ A} ⋃_{v ∈ B} α(u ⇛ v)` strictly differs from the realizability arrow
     `⋂_{u ∈ A} ⋃_{v ∈ B} α(u ⇛ v)` when `|A| ≥ 2`.
  2. `ski_confluent_possible_reaches_closed` and `ski_possible_ne_inevitable_termination`
     (`main.tex:506`): confluence (`Cslib.SKI.MRed.diamond`) implies that any reachable state can
     still reach a reduction-closed target `B`, whereas for non-normalizing terms such as
     `(K ⬝ I) ⬝ Ω` (`Ω = ((S ⬝ I) ⬝ I) ⬝ ((S ⬝ I) ⬝ I)`), possible reachability of `I` does not
     imply inevitable termination.
-/

public section

namespace Papers.arxiv_1610_02247

open CategoryTheory

universe u v

/-! ## One-Hole Term Context Derivation (`main.tex:543`) -/

/-- A single-sorted algebraic signature assigning a finite arity to each term constructor. -/
structure SingleSortedSig : Type (u + 1) where
  /-- Type of term constructors `f : S^n → S`. -/
  op : Type u
  /-- Arity `n` of each constructor. -/
  arity : op → ℕ

/-- Derived signature of one-hole term contexts (`main.tex:543`): each `n`-ary constructor `f`
yields `n` constructors `(f, i)` of arity `n - 1`, where `i : Fin n` records the hole position. -/
def SingleSortedSig.contextSig (sig : SingleSortedSig.{u}) : SingleSortedSig.{u} where
  op := Σ f : sig.op, Fin (sig.arity f)
  arity p := sig.arity p.1 - 1

/-- Filling the unique hole at position `i : Fin (k + 1)` in a one-hole context tuple
`args : Fin k → S` with a term `x : S`. -/
def fillOneHole {S : Type u} {k : ℕ} (i : Fin (k + 1)) (args : Fin k → S) (x : S) :
    Fin (k + 1) → S :=
  Fin.insertNth i x args

/-- Converting a punched-out `(k + 1)`-ary constructor `(i, args)` into an `(Option S)`-valued
tuple (`S + 1`, with `none` marking the unique hole at index `i`, `main.tex:543`). -/
def punchToOptionHole {S : Type u} {k : ℕ} (p : Σ _ : Fin (k + 1), Fin k → S) :
    { v : Fin (k + 1) → Option S // ∃! j : Fin (k + 1), v j = none } :=
  ⟨Fin.insertNth (α := fun _ => Option S) p.1 none (fun j => some (p.2 j)),
    ⟨p.1, Fin.insertNth_apply_same (α := fun _ => Option S) p.1 none (fun j => some (p.2 j)),
      fun j hj => by
        by_contra hne
        rcases Fin.exists_succAbove_eq hne with ⟨m, rfl⟩
        rw [Fin.insertNth_apply_succAbove (α := fun _ => Option S)] at hj
        cases hj⟩⟩

/-- **Equivalence of One-Hole Term Context Encodings (`main.tex:543`)**:
Replacing a `(k + 1)`-ary constructor `f : S^{k+1} → S` with `k + 1` constructors of arity `k`
is canonically equivalent to replacing `S` by `S + 1` (`Option S`) with a unique hole (`none`). -/
noncomputable def oneHoleContextEquiv (S : Type u) (k : ℕ) :
    (Σ _ : Fin (k + 1), Fin k → S) ≃
      { v : Fin (k + 1) → Option S // ∃! j : Fin (k + 1), v j = none } where
  toFun := punchToOptionHole
  invFun v :=
    let i : Fin (k + 1) := v.2.choose
    let args : Fin k → S := fun m =>
      match h : v.1 (i.succAbove m) with
      | some s => s
      | none => False.elim (i.succAbove_ne m (v.2.choose_spec.2 (i.succAbove m) h))
    ⟨i, args⟩
  left_inv p := by
    rcases p with ⟨i, args⟩
    have hi : (punchToOptionHole ⟨i, args⟩).2.choose = i :=
      ((punchToOptionHole ⟨i, args⟩).2.choose_spec.2 i
        (Fin.insertNth_apply_same (α := fun _ => Option S) i none
          (fun j => some (args j)))).symm
    refine Sigma.ext hi (heq_of_eq ?_)
    funext m
    dsimp only
    have hval : (punchToOptionHole ⟨i, args⟩).1
        ((punchToOptionHole ⟨i, args⟩).2.choose.succAbove m) = some (args m) := by
      rw [hi]
      exact Fin.insertNth_apply_succAbove (α := fun _ => Option S) i none
        (fun j => some (args j)) m
    split
    · rename_i s hs
      exact Option.some.inj (hs.symm.trans hval)
    · rename_i hs
      have hcontra := hs.symm.trans hval
      cases hcontra
  right_inv v := by
    apply Subtype.ext
    funext j
    dsimp only [punchToOptionHole]
    let i : Fin (k + 1) := v.2.choose
    have hi_none : v.1 i = none := v.2.choose_spec.1
    by_cases hji : j = i
    · subst hji
      rw [Fin.insertNth_apply_same (α := fun _ => Option S)]
      exact hi_none.symm
    · rcases Fin.exists_succAbove_eq hji with ⟨m, rfl⟩
      rw [Fin.insertNth_apply_succAbove (α := fun _ => Option S)]
      split
      · rename_i s hs
        exact hs.symm
      · rename_i hs
        exact False.elim (i.succAbove_ne m (v.2.choose_spec.2 (i.succAbove m) hs))

/-! ## Generic Two-Hole Context Modal Operator (`main.tex:545-549`) -/

/-- Generic modal operator parametric in a two-hole term context `C : T → T → T` and single-step
rewrite relation `R : T → T → Prop` (`main.tex:546`):
`⟦u ⟨C⟩ v⟧ = { t | ∃ ρ : C[t, u] ↠ v }`. -/
def contextModalPoint {T : Type u} (R : T → T → Prop) (C : T → T → T) (u v : T) : Set T :=
  { t | Relation.ReflTransGen R (C t u) v }

/-- Covariant join lifting (`μ = ⋃`, `main.tex:510, 536`) of `contextModalPoint` to sets of terms:
`{ t | ∃ u ∈ A, ∃ v ∈ B, C[t, u] ↠ v }`. -/
def contextModalExists {T : Type u} (R : T → T → Prop) (C : T → T → T) (A B : Set T) : Set T :=
  ⋃ u ∈ A, ⋃ v ∈ B, contextModalPoint R C u v

/-- Universal-input realizability lifting (`main.tex:504`) of `contextModalPoint` to sets of terms:
`{ t | ∀ u ∈ A, ∃ v ∈ B, C[t, u] ↠ v }`. -/
def contextModalArrow {T : Type u} (R : T → T → Prop) (C : T → T → T) (A B : Set T) : Set T :=
  ⋂ u ∈ A, ⋃ v ∈ B, contextModalPoint R C u v

/-- Membership characterization for `contextModalPoint`. -/
lemma mem_contextModalPoint {T : Type u} {R : T → T → Prop} {C : T → T → T} {u v t : T} :
    t ∈ contextModalPoint R C u v ↔ Relation.ReflTransGen R (C t u) v :=
  Iff.rfl

/-- Membership characterization for `contextModalExists`. -/
lemma mem_contextModalExists {T : Type u} {R : T → T → Prop} {C : T → T → T}
    {A B : Set T} {t : T} :
    t ∈ contextModalExists R C A B ↔
      ∃ u ∈ A, ∃ v ∈ B, Relation.ReflTransGen R (C t u) v := by
  simp only [contextModalExists, Set.mem_iUnion, mem_contextModalPoint, exists_prop]

/-- Membership characterization for `contextModalArrow`. -/
lemma mem_contextModalArrow {T : Type u} {R : T → T → Prop} {C : T → T → T}
    {A B : Set T} {t : T} :
    t ∈ contextModalArrow R C A B ↔
      ∀ u ∈ A, ∃ v ∈ B, Relation.ReflTransGen R (C t u) v := by
  simp only [contextModalArrow, Set.mem_iInter, Set.mem_iUnion, mem_contextModalPoint, exists_prop]

/-- `contextModalArrow` is contravariant in its first argument and covariant in its second. -/
theorem contextModalArrow_variance {T : Type u} {R : T → T → Prop} {C : T → T → T}
    {A₁ A₂ B₁ B₂ : Set T} (hA : A₂ ⊆ A₁) (hB : B₁ ⊆ B₂) :
    contextModalArrow R C A₁ B₁ ⊆ contextModalArrow R C A₂ B₂ := by
  intro t ht
  rw [mem_contextModalArrow] at ht ⊢
  intro u hu
  rcases ht u (hA hu) with ⟨v, hv, hred⟩
  exact ⟨v, hB hv, hred⟩

/-- `contextModalExists` is monotone in both arguments. -/
theorem contextModalExists_mono {T : Type u} {R : T → T → Prop} {C : T → T → T}
    {A₁ A₂ B₁ B₂ : Set T} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    contextModalExists R C A₁ B₁ ⊆ contextModalExists R C A₂ B₂ := by
  intro t ht
  rw [mem_contextModalExists] at ht ⊢
  rcases ht with ⟨u, hu, v, hv, hred⟩
  exact ⟨u, hA hu, v, hB hv, hred⟩

/-- Whenever `A` is nonempty, the universal realizability arrow is contained in the existential
join lifting. -/
theorem contextModalArrow_subset_exists {T : Type u} {R : T → T → Prop} {C : T → T → T}
    {A B : Set T} (hA : A.Nonempty) :
    contextModalArrow R C A B ⊆ contextModalExists R C A B := by
  intro t ht
  rcases hA with ⟨u, hu⟩
  rw [mem_contextModalArrow] at ht
  rw [mem_contextModalExists]
  rcases ht u hu with ⟨v, hv, hred⟩
  exact ⟨u, hu, v, hv, hred⟩

/-! ## Example: Arrow Types in the SKI Calculus (`Th(SKIArr)`, `main.tex:512-540`) -/

/-- A 2-model of `Th(SKIArr) = Th(SKI) + Th(Arrow)` (`main.tex:514-535`): a `SKI2Model` together
with a purely formal arrow constructor `⇛ : T × T ⥤ T` (no rewrites, no equations). -/
structure SKIArr2Model : Type (max (u + 1) (v + 1)) extends SKI2Model.{u, v} where
  /-- Formal arrow type constructor `⇛ : T × T ⥤ T` (`main.tex:526`). -/
  arrow : T × T ⥤ T

attribute [local instance] SKI2Model.cat in
/-- Concrete non-degenerate witness inhabiting `SKIArr2Model`: `freeSKIModelEmpty` equipped with a
formal arrow bifunctor (here constant at `.I` on the preorder category `Cslib.SKI`). -/
def freeSKIArrModelWitness : SKIArr2Model.{0, 0} :=
  { freeSKIModelEmpty with
    arrow :=
      { obj := fun _ => Cslib.SKI.I
        map := fun _ => ⟨Relation.ReflTransGen.refl⟩ } }

/-- Non-vacuity witness for `SKIArr2Model`. -/
theorem skiArr2Model_nonempty :
    ∃ M : SKIArr2Model.{0, 0}, M.S ≠ M.K ∧ M.K ≠ M.I :=
  ⟨freeSKIArrModelWitness, (fun h => by cases h), (fun h => by cases h)⟩

/-- The paper's point-level arrow semantics `α(u ⇛ v) = { t | (t ⬝ u) ↠ v }` (`main.tex:537`),
expressed as the exact specialization of `contextModalPoint` to SKI application `C[t, u] = t ⬝ u`.
-/
def skiArrowPoint (u v : Cslib.SKI) : Set Cslib.SKI :=
  contextModalPoint Cslib.SKI.Red Cslib.SKI.app u v

/-- Covariant join lifting `⋃_{u ∈ A} ⋃_{v ∈ B} α(u ⇛ v)` (`main.tex:510, 536-537`). -/
def skiArrowExists (A B : Set Cslib.SKI) : Set Cslib.SKI :=
  contextModalExists Cslib.SKI.Red Cslib.SKI.app A B

/-- Universal-input realizability arrow `A ⇒ B = { t | ∀ u ∈ A, ∃ v ∈ B, (t ⬝ u) ↠ v }`
(`main.tex:504`). -/
def skiArrow (A B : Set Cslib.SKI) : Set Cslib.SKI :=
  contextModalArrow Cslib.SKI.Red Cslib.SKI.app A B

/-- **Realizability Modus Ponens**: applying `t ∈ A ⇒ B` to `u ∈ A` evolves to some `v ∈ B`. -/
theorem ski_arrow_mp {A B : Set Cslib.SKI} {t u : Cslib.SKI}
    (ht : t ∈ skiArrow A B) (hu : u ∈ A) :
    ∃ v ∈ B, Relation.ReflTransGen Cslib.SKI.Red (.app t u) v :=
  (mem_contextModalArrow.mp ht) u hu

/-- **Identity Combinator Typing (`I : A ⇒ A`)**: for every `A : Set Cslib.SKI`,
`I ∈ skiArrow A A`. -/
theorem ski_I_mem_arrow (A : Set Cslib.SKI) : Cslib.SKI.I ∈ skiArrow A A := by
  rw [skiArrow, mem_contextModalArrow]
  intro u hu
  exact ⟨u, hu, Cslib.SKI.MRed.I u⟩

/-- **Constant Combinator Typing (`K : A ⇒ (B ⇒ A)`)**: for all `A, B : Set Cslib.SKI`,
`K ∈ skiArrow A (skiArrow B A)`. -/
theorem ski_K_mem_arrow (A B : Set Cslib.SKI) :
    Cslib.SKI.K ∈ skiArrow A (skiArrow B A) := by
  rw [skiArrow, mem_contextModalArrow]
  intro u hu
  refine ⟨.app .K u, ?_, Relation.ReflTransGen.refl⟩
  rw [skiArrow, mem_contextModalArrow]
  intro v _
  exact ⟨u, hu, Cslib.SKI.MRed.K u v⟩

/-- **Substitution Combinator Typing (`S : (A ⇒ B ⇒ C) ⇒ (A ⇒ B) ⇒ (A ⇒ C)`)**:
holds unconditionally for all `A, B, C : Set Cslib.SKI`. -/
theorem ski_S_mem_arrow (A B C : Set Cslib.SKI) :
    Cslib.SKI.S ∈ skiArrow (skiArrow A (skiArrow B C))
      (skiArrow (skiArrow A B) (skiArrow A C)) := by
  rw [skiArrow, mem_contextModalArrow]
  intro f hf
  refine ⟨.app .S f, ?_, Relation.ReflTransGen.refl⟩
  rw [skiArrow, mem_contextModalArrow]
  intro g hg
  refine ⟨.app (.app .S f) g, ?_, Relation.ReflTransGen.refl⟩
  rw [skiArrow, mem_contextModalArrow]
  intro u hu
  rcases ski_arrow_mp hf hu with ⟨f', hf', hfu⟩
  rcases ski_arrow_mp hg hu with ⟨v, hv, hgu⟩
  rcases ski_arrow_mp hf' hv with ⟨w, hw, hf'v⟩
  refine ⟨w, hw, ?_⟩
  exact Relation.ReflTransGen.trans (Cslib.SKI.MRed.S f g u)
    (Relation.ReflTransGen.trans (Cslib.SKI.parallel_mRed hfu hgu) hf'v)

/-! ## Formalization-Note Separation Theorems (`main.tex:504, 506, 510, 536-537`) -/

private lemma ski_K_normalForm : SKIIsNormalForm .K := by
  intro t' h; cases h

private lemma ski_S_normalForm : SKIIsNormalForm .S := by
  intro t' h; cases h

private lemma ski_I_normalForm : SKIIsNormalForm .I := by
  intro t' h; cases h

/-- **Separation Theorem (`main.tex:504` vs `main.tex:510, 536-537`)**:
The covariant join lifting `⋃_{u ∈ A} ⋃_{v ∈ B} α(u ⇛ v)` (`skiArrowExists`) strictly differs from
the universal-input realizability arrow `⋂_{u ∈ A} ⋃_{v ∈ B} α(u ⇛ v)` (`skiArrow`): on
`A = {S, K}` and `B = {S}`, `I ∈ skiArrowExists A B` whereas `I ∉ skiArrow A B`. -/
theorem ski_existential_arrow_ne_universal :
    let A : Set Cslib.SKI := {.S, .K}
    let B : Set Cslib.SKI := {.S}
    Cslib.SKI.I ∈ skiArrowExists A B ∧ Cslib.SKI.I ∉ skiArrow A B := by
  intro A B
  constructor
  · rw [skiArrowExists, mem_contextModalExists]
    exact ⟨.S, Or.inl rfl, .S, rfl, Cslib.SKI.MRed.I .S⟩
  · intro hI
    rcases ski_arrow_mp hI (Or.inr rfl) with ⟨v, hv, hred⟩
    change v = .S at hv
    subst hv
    have hK : Relation.ReflTransGen Cslib.SKI.Red (.app .I .K) .K := Cslib.SKI.MRed.I .K
    have hKS : Cslib.SKI.K = .S :=
      ski_church_rosser_unique_nf hK hred ski_K_normalForm ski_S_normalForm
    exact absurd hKS (by decide)

/-- **Positive Confluence Theorem (`main.tex:506`)**:
Because SKI reduction is confluent (`Cslib.SKI.MRed.diamond`), if `B` is closed under reduction
and `t` can possibly reduce into `B`, then every intermediate state `w` reachable from `t` can
still reach `B`. -/
theorem ski_confluent_possible_reaches_closed {B : Set Cslib.SKI}
    (hclosed : ∀ {x y : Cslib.SKI}, Relation.ReflTransGen Cslib.SKI.Red x y → x ∈ B → y ∈ B)
    {t : Cslib.SKI} (hposs : ∃ v ∈ B, Relation.ReflTransGen Cslib.SKI.Red t v) :
    ∀ w : Cslib.SKI, Relation.ReflTransGen Cslib.SKI.Red t w →
      ∃ v' ∈ B, Relation.ReflTransGen Cslib.SKI.Red w v' := by
  rcases hposs with ⟨v, hvB, htv⟩
  intro w htw
  rcases Cslib.SKI.MRed.diamond htv htw with ⟨v', hvv', hwv'⟩
  exact ⟨v', hclosed hvv' hvB, hwv'⟩

/-- The self-application combinator `ω = (S ⬝ I) ⬝ I`. -/
def skiLittleOmega : Cslib.SKI :=
  .app (.app .S .I) .I

/-- The non-terminating SKI combinator `Ω = ω ⬝ ω`. -/
def skiOmega : Cslib.SKI :=
  .app skiLittleOmega skiLittleOmega

/-- `Ω` reduces strictly (`TransGen`) back to `Ω` in 3 single steps:
`((S I) I) ω ⭢ (I ω) (I ω) ⭢ ω (I ω) ⭢ ω ω = Ω`. -/
theorem skiOmega_loops : Relation.TransGen Cslib.SKI.Red skiOmega skiOmega := by
  have h1 : Cslib.SKI.Red skiOmega
      (.app (.app .I skiLittleOmega) (.app .I skiLittleOmega)) :=
    Cslib.SKI.Red.red_S .I .I skiLittleOmega
  have h2 : Cslib.SKI.Red (.app (.app .I skiLittleOmega) (.app .I skiLittleOmega))
      (.app skiLittleOmega (.app .I skiLittleOmega)) :=
    Cslib.SKI.Red.red_head (.app .I skiLittleOmega) skiLittleOmega (.app .I skiLittleOmega)
      (Cslib.SKI.Red.red_I skiLittleOmega)
  have h3 : Cslib.SKI.Red (.app skiLittleOmega (.app .I skiLittleOmega)) skiOmega :=
    Cslib.SKI.Red.red_tail skiLittleOmega (.app .I skiLittleOmega) skiLittleOmega
      (Cslib.SKI.Red.red_I skiLittleOmega)
  exact Relation.TransGen.head h1 (Relation.TransGen.head h2 (Relation.TransGen.single h3))

/-- **Possibility vs. Inevitable Termination (`main.tex:506`)**:
For the non-normalizing term `t₀ = (K ⬝ I) ⬝ Ω`, `t₀` can possibly reduce in one step to the normal
form `I`, yet `t₀` also admits an infinite strict reduction sequence (`f n ⭢⁺ f (n + 1)`) that
never reaches `I`. Thus possibility and eventuality diverge on non-terminating SKI terms. -/
theorem ski_possible_ne_inevitable_termination :
    let t₀ : Cslib.SKI := .app (.app .K .I) skiOmega
    Relation.ReflTransGen Cslib.SKI.Red t₀ .I ∧
    SKIIsNormalForm .I ∧
    ∃ f : ℕ → Cslib.SKI, f 0 = t₀ ∧
      (∀ n, Relation.TransGen Cslib.SKI.Red (f n) (f (n + 1))) ∧
      (∀ n, f n ≠ .I) := by
  intro t₀
  refine ⟨Cslib.SKI.MRed.K .I skiOmega, ski_I_normalForm, fun _ => t₀, rfl, ?_,
    fun _ h => by cases h⟩
  intro _
  have hloop : ∀ {a b : Cslib.SKI}, Relation.TransGen Cslib.SKI.Red a b →
      Relation.TransGen Cslib.SKI.Red (.app (.app .K .I) a) (.app (.app .K .I) b) := by
    intro a b hab
    induction hab with
    | single h =>
      exact Relation.TransGen.single (Cslib.SKI.Red.red_tail (.app .K .I) _ _ h)
    | tail _ h ih =>
      exact Relation.TransGen.tail ih (Cslib.SKI.Red.red_tail (.app .K .I) _ _ h)
  exact hloop skiOmega_loops

end Papers.arxiv_1610_02247

end
