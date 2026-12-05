module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Robbestad Gylterud, "From Multisets
   to Sets in Homotopy Type Theory", arXiv:1612.05468v1, https://arxiv.org/abs/1612.05468
   (DOI: 10.1017/jsl.2017.84). Original paper copyright (c) 2016 Håkon Robbestad Gylterud,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/
public import Mathlib.SetTheory.ZFC.Basic
public import Papers.arxiv_1612_05468.Types

/-!
# Identity-Based Set-Theory Models and First-Order Translations

This module formalizes Section 3 (`iterative-sets/id-models.tex`) together with the general
`∈`-structure implication of Section 7 (`iterative-sets/collection.tex`, lines 74–81) from
Håkon Robbestad Gylterud's *From Multisets to Sets in Homotopy Type Theory*
(`arXiv:1612.05468v1`):

1. **`∈`-structures and `U`-likeness**: bundled `MemStructure` alongside unbundled
   `[Membership ℳ ℳ]` carriers, element subtypes `ElemSub` and `Σ`-types `ElemSigma` (`E a`),
   essential `U`-smallness of element collections `IsULike`, and extensionality `IsExtensionalMem`.
2. **First-order syntax and `σ` / `τ` type-theoretic translations**: variable contexts
   `FmlContext`, typed context variables `CtxVar`, first-order set-theory formulas `SetFormula`,
   the untruncated Martin-Löf translation `sigmaInterp`, and the `(-1)`-truncated homotopy type
   theory translation `tauInterp` (proved propositional via `instSubsingletonTauInterp`, with
   comparison map `sigmaToTauInterp`).
3. **Union axiom comparison**: formalization of `UNION` (`unionFormula`), equivalence of the outer
   `τ`-existential with an untruncated `Σ`-type under extensionality
   (`unionWitnessEquivOfExtensional`, `tauInterpUnionEquivSigmaOfExtensional`), inhabitation of
   `tauInterp ZFSet [] unionFormula emptyEnv`, and multi-witness refutation of `Subsingleton` (and
   hence of `sigmaToMereExists` bijectivity and `≃`-strengthened union) on `ZFSet`.
4. **`σ`/`τ`-replacement, choice from `σ`-replacement, and balanced collection**: predicate-extended
   formulas `PredSetFormula`, `SigmaReplacementFor`, `TauReplacementFor`, set-theoretic choice from
   `σ`-replacement, extensionality, and ordered pairing (`ac_from_sigmaReplacement`), derivation of
   balanced strong collection from relational replacement
   (`balancedCollection_of_relationalReplacement`), and joint intended-domain verification on
   `ZFSet.{u}`.

## Main declarations

* `Papers.arxiv_1612_05468.MemStructure`, `Papers.arxiv_1612_05468.ElemSub`,
  `Papers.arxiv_1612_05468.ElemSigma`, `Papers.arxiv_1612_05468.elemSubEquivSigma`,
  `Papers.arxiv_1612_05468.IsULike`, `Papers.arxiv_1612_05468.IsExtensionalMem`.
* `Papers.arxiv_1612_05468.FmlContext`, `Papers.arxiv_1612_05468.CtxVar`,
  `Papers.arxiv_1612_05468.extendEnv`, `Papers.arxiv_1612_05468.SetFormula`,
  `Papers.arxiv_1612_05468.sigmaInterp`, `Papers.arxiv_1612_05468.tauInterp`,
  `Papers.arxiv_1612_05468.instSubsingletonTauInterp`, `Papers.arxiv_1612_05468.sigmaToTauInterp`.
* `Papers.arxiv_1612_05468.unionFormula`,
  `Papers.arxiv_1612_05468.unionWitnessEquivOfExtensional`,
  `Papers.arxiv_1612_05468.tauInterpUnionEquivSigmaOfExtensional`,
  `Papers.arxiv_1612_05468.tauInterpUnionZFSet`,
  `Papers.arxiv_1612_05468.not_subsingleton_union_sigma_zfset`.
* `Papers.arxiv_1612_05468.PredSetFormula`, `Papers.arxiv_1612_05468.SigmaReplacementFor`,
  `Papers.arxiv_1612_05468.TauReplacementFor`, `Papers.arxiv_1612_05468.HasSigmaReplacement`,
  `Papers.arxiv_1612_05468.IsOrderedPairOp`, `Papers.arxiv_1612_05468.IsSetFunction`,
  `Papers.arxiv_1612_05468.ac_from_sigmaReplacement`,
  `Papers.arxiv_1612_05468.balancedCollection_of_relationalReplacement`.
* `Papers.arxiv_1612_05468.isExtensionalMem_zfset`,
  `Papers.arxiv_1612_05468.isULike_type_zfset`,
  `Papers.arxiv_1612_05468.isOrderedPairOp_zfset_pair`,
  `Papers.arxiv_1612_05468.hasSigmaReplacement_zfset`.

## Source correspondence

* Section 3.1 (`iterative-sets/id-models.tex`, lines 9–36): `MemStructure`, `ElemSub`,
  `ElemSigma`, `elemSubEquivSigma`, `IsULike`, `IsExtensionalMem`.
* Section 3.2 (`iterative-sets/id-models.tex`, lines 37–102): `SetFormula`, `sigmaInterp`,
  `tauInterp`, `unionFormula`, `unionWitnessEquivOfExtensional`, `tauInterpUnionZFSet`,
  `not_subsingleton_union_sigma_zfset`.
* Section 3.3 (`iterative-sets/id-models.tex`, lines 103–169): `PredSetFormula`,
  `SigmaReplacementFor`, `TauReplacementFor`, `ac_from_sigmaReplacement`,
  `hasSigmaReplacement_zfset`.
* Section 7.1.1 (`iterative-sets/collection.tex`, lines 74–81):
  `balancedCollection_of_relationalReplacement`.
-/

@[expose] public section

universe u v u₁ u₂

namespace Papers.arxiv_1612_05468

/-! ### 1. `∈`-structures, element collections, `U`-likeness, and extensionality -/

/-- Bundled `∈`-structure `(ℳ, ∈)` consisting of a carrier type (mere set) and a propositional
binary membership relation. -/
structure MemStructure : Type (u + 1) where
  /-- Underlying carrier type of the `∈`-structure. -/
  Carrier : Type u
  /-- Propositional binary membership relation on `Carrier`. -/
  [instMembership : Membership Carrier Carrier]

/-- Coercion from a bundled `MemStructure` to its underlying carrier type. -/
instance instCoeSortMemStructure : CoeSort MemStructure.{u} (Type u) :=
  ⟨MemStructure.Carrier⟩

/-- Bundle a carrier type `ℳ` equipped with `[Membership ℳ ℳ]` as a `MemStructure`. -/
def MemStructure.of (ℳ : Type u) [Membership ℳ ℳ] : MemStructure.{u} := ⟨ℳ⟩

@[simp]
theorem MemStructure.coe_of (ℳ : Type u) [Membership ℳ ℳ] :
    (MemStructure.of ℳ : Type u) = ℳ := rfl

/-- The subtype `E a = { x : ℳ // x ∈ a }` of elements belonging to `a` in an `∈`-structure. -/
def ElemSub (ℳ : Type u) [Membership ℳ ℳ] (a : ℳ) : Type u := { x : ℳ // x ∈ a }

/-- Definitional unfolding of `ElemSub`. -/
theorem elemSub_def (ℳ : Type u) [Membership ℳ ℳ] (a : ℳ) :
    ElemSub ℳ a = { x : ℳ // x ∈ a } := rfl

/-- The dependent pair realization `Σ x : ℳ, PLift (x ∈ a)` of `E a`. -/
def ElemSigma (ℳ : Type u) [Membership ℳ ℳ] (a : ℳ) : Type u := Σ x : ℳ, PLift (x ∈ a)

/-- Definitional unfolding of `ElemSigma`. -/
theorem elemSigma_def (ℳ : Type u) [Membership ℳ ℳ] (a : ℳ) :
    ElemSigma ℳ a = Σ x : ℳ, PLift (x ∈ a) := rfl

/-- Canonical equivalence between `ElemSub ℳ a` and `ElemSigma ℳ a`. -/
def elemSubEquivSigma (ℳ : Type u) [Membership ℳ ℳ] (a : ℳ) :
    ElemSub ℳ a ≃ ElemSigma ℳ a where
  toFun x := ⟨x.1, ⟨x.2⟩⟩
  invFun x := ⟨x.1, x.2.down⟩
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_⟩⟩ ↦ rfl

@[simp]
theorem elemSubEquivSigma_apply_fst {ℳ : Type u} [Membership ℳ ℳ] {a : ℳ} (x : ElemSub ℳ a) :
    (elemSubEquivSigma ℳ a x).1 = x.1 := rfl

@[simp]
theorem elemSubEquivSigma_symm_coe {ℳ : Type u} [Membership ℳ ℳ] {a : ℳ} (x : ElemSigma ℳ a) :
    ((elemSubEquivSigma ℳ a).symm x).1 = x.1 := rfl

/-- An `∈`-structure `(ℳ, ∈)` is `(U, T)`-like if `ElemSub ℳ a` is essentially `(U, T)`-small for
every `a : ℳ`. -/
def IsULike (U : Type u₁) (T : U → Type u₂) (ℳ : Type u) [Membership ℳ ℳ] : Prop :=
  ∀ a : ℳ, IsEssentiallySmall U T (ElemSub ℳ a)

/-- Definitional unfolding of `IsULike`. -/
theorem isULike_def (U : Type u₁) (T : U → Type u₂) (ℳ : Type u) [Membership ℳ ℳ] :
    IsULike U T ℳ = ∀ a : ℳ, IsEssentiallySmall U T (ElemSub ℳ a) := rfl

/-- Logical characterization of `IsULike`. -/
theorem isULike_iff {U : Type u₁} {T : U → Type u₂} {ℳ : Type u} [Membership ℳ ℳ] :
    IsULike U T ℳ ↔ ∀ a : ℳ, IsEssentiallySmall U T (ElemSub ℳ a) := Iff.rfl

/-- Characterization of `IsULike` in terms of `ElemSigma ℳ a`. -/
theorem isULike_iff_elemSigma {U : Type u₁} {T : U → Type u₂} {ℳ : Type u} [Membership ℳ ℳ] :
    IsULike U T ℳ ↔ ∀ a : ℳ, IsEssentiallySmall U T (ElemSigma ℳ a) :=
  forall_congr' fun a ↦ isEssentiallySmall_congr (elemSubEquivSigma ℳ a)

/-- Extensionality of an `∈`-structure `(ℳ, ∈)`: elements with the same members are identical. -/
def IsExtensionalMem (ℳ : Type u) [Membership ℳ ℳ] : Prop :=
  ∀ ⦃x y : ℳ⦄, (∀ z : ℳ, z ∈ x ↔ z ∈ y) → x = y

/-- Definitional unfolding of `IsExtensionalMem`. -/
theorem isExtensionalMem_def (ℳ : Type u) [Membership ℳ ℳ] :
    IsExtensionalMem ℳ = ∀ ⦃x y : ℳ⦄, (∀ z : ℳ, z ∈ x ↔ z ∈ y) → x = y := rfl

/-- Logical characterization of `IsExtensionalMem`. -/
theorem isExtensionalMem_iff {ℳ : Type u} [Membership ℳ ℳ] :
    IsExtensionalMem ℳ ↔ ∀ ⦃x y : ℳ⦄, (∀ z : ℳ, z ∈ x ↔ z ∈ y) → x = y := Iff.rfl

/-- Apply extensionality of `(ℳ, ∈)` to deduce `x = y`. -/
theorem IsExtensionalMem.ext {ℳ : Type u} [Membership ℳ ℳ] (hext : IsExtensionalMem ℳ)
    {x y : ℳ} (h : ∀ z : ℳ, z ∈ x ↔ z ∈ y) : x = y :=
  hext h

/-- Under extensionality, identity `x = y` is equivalent to coextensiveness `∀ z, z ∈ x ↔ z ∈ y`. -/
theorem IsExtensionalMem.eq_iff {ℳ : Type u} [Membership ℳ ℳ] (hext : IsExtensionalMem ℳ)
    {x y : ℳ} : x = y ↔ ∀ z : ℳ, z ∈ x ↔ z ∈ y :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, fun h ↦ hext h⟩

/-! ### 2. First-order set-theory syntax and the `σ` and `τ` translations -/

/-- Variable contexts represented as finite lists of variable names. -/
abbrev FmlContext : Type := List String

/-- Typed variable occurrences (`Vars Γ`) in a variable context `Γ : FmlContext`. -/
inductive CtxVar : FmlContext → Type
  /-- The most recently bound variable at the head of `(v :: Γ)`. -/
  | here {v : String} {Γ : FmlContext} : CtxVar (v :: Γ)
  /-- A variable from `Γ` weakened into `(w :: Γ)`. -/
  | there {w : String} {Γ : FmlContext} : CtxVar Γ → CtxVar (w :: Γ)
  deriving DecidableEq

/-- Empty valuation out of the empty context `[]`. -/
def emptyEnv {ℳ : Type u} : CtxVar [] → ℳ := fun i ↦ nomatch i

/-- Extend a context valuation `γ : CtxVar Γ → ℳ` by mapping the head variable to `a : ℳ`. -/
def extendEnv {ℳ : Type u} {Γ : FmlContext} {v : String}
    (γ : CtxVar Γ → ℳ) (a : ℳ) : CtxVar (v :: Γ) → ℳ
  | .here => a
  | .there i => γ i

@[simp, grind =]
theorem extendEnv_here {ℳ : Type u} {Γ : FmlContext} {v : String}
    (γ : CtxVar Γ → ℳ) (a : ℳ) :
    extendEnv (v := v) γ a .here = a := rfl

@[simp, grind =]
theorem extendEnv_there {ℳ : Type u} {Γ : FmlContext} {v : String}
    (γ : CtxVar Γ → ℳ) (a : ℳ) (i : CtxVar Γ) :
    extendEnv (v := v) γ a (.there i) = γ i := rfl

/-- First-order formulas of set theory in a variable context `Γ : FmlContext`. -/
inductive SetFormula : FmlContext → Type
  /-- Universal quantification `∀ x, φ`. -/
  | all (x : String) {Γ : FmlContext} (φ : SetFormula (x :: Γ)) : SetFormula Γ
  /-- Existential quantification `∃ x, φ`. -/
  | ex (x : String) {Γ : FmlContext} (φ : SetFormula (x :: Γ)) : SetFormula Γ
  /-- Conjunction `φ ∧ ψ`. -/
  | conj {Γ : FmlContext} (φ ψ : SetFormula Γ) : SetFormula Γ
  /-- Disjunction `φ ∨ ψ`. -/
  | disj {Γ : FmlContext} (φ ψ : SetFormula Γ) : SetFormula Γ
  /-- Implication `φ → ψ`. -/
  | imp {Γ : FmlContext} (φ ψ : SetFormula Γ) : SetFormula Γ
  /-- Falsity `⊥`. -/
  | bot {Γ : FmlContext} : SetFormula Γ
  /-- Truth `⊤`. -/
  | top {Γ : FmlContext} : SetFormula Γ
  /-- Atomic membership `x ∈ y`. -/
  | mem {Γ : FmlContext} (x y : CtxVar Γ) : SetFormula Γ
  /-- Atomic identity `x = y`. -/
  | eq {Γ : FmlContext} (x y : CtxVar Γ) : SetFormula Γ

/-- Biimplication `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def SetFormula.iff {Γ : FmlContext} (φ ψ : SetFormula Γ) : SetFormula Γ :=
  .conj (.imp φ ψ) (.imp ψ φ)

/-- Definitional unfolding of `SetFormula.iff`. -/
theorem SetFormula.iff_def {Γ : FmlContext} (φ ψ : SetFormula Γ) :
    φ.iff ψ = .conj (.imp φ ψ) (.imp ψ φ) := rfl

/-- Negation `¬ φ`, defined as `φ → ⊥`. -/
def SetFormula.neg {Γ : FmlContext} (φ : SetFormula Γ) : SetFormula Γ :=
  .imp φ .bot

/-- Definitional unfolding of `SetFormula.neg`. -/
theorem SetFormula.neg_def {Γ : FmlContext} (φ : SetFormula Γ) :
    φ.neg = .imp φ .bot := rfl

/-- Bounded universal quantification `∀ x ∈ u, φ`. -/
def SetFormula.ball (x : String) {Γ : FmlContext} (u : CtxVar Γ)
    (φ : SetFormula (x :: Γ)) : SetFormula Γ :=
  .all x (.imp (.mem .here (.there u)) φ)

/-- Definitional unfolding of `SetFormula.ball`. -/
theorem SetFormula.ball_def (x : String) {Γ : FmlContext} (u : CtxVar Γ)
    (φ : SetFormula (x :: Γ)) :
    SetFormula.ball x u φ = .all x (.imp (.mem .here (.there u)) φ) := rfl

/-- Bounded existential quantification `∃ x ∈ u, φ`. -/
def SetFormula.bex (x : String) {Γ : FmlContext} (u : CtxVar Γ)
    (φ : SetFormula (x :: Γ)) : SetFormula Γ :=
  .ex x (.conj (.mem .here (.there u)) φ)

/-- Definitional unfolding of `SetFormula.bex`. -/
theorem SetFormula.bex_def (x : String) {Γ : FmlContext} (u : CtxVar Γ)
    (φ : SetFormula (x :: Γ)) :
    SetFormula.bex x u φ = .ex x (.conj (.mem .here (.there u)) φ) := rfl

/-- Untruncated Martin-Löf propositions-as-types translation `σ_{ℳ,∈}` interpreting `∃` via `Σ`
and `∨` via `⊕`. -/
def sigmaInterp (ℳ : Type u) [Membership ℳ ℳ] :
    (Γ : FmlContext) → SetFormula Γ → (CtxVar Γ → ℳ) → Type u
  | _, .all _ φ, γ => ∀ a : ℳ, sigmaInterp ℳ _ φ (extendEnv γ a)
  | _, .ex _ φ, γ => Σ a : ℳ, sigmaInterp ℳ _ φ (extendEnv γ a)
  | _, .conj φ ψ, γ => sigmaInterp ℳ _ φ γ × sigmaInterp ℳ _ ψ γ
  | _, .disj φ ψ, γ => sigmaInterp ℳ _ φ γ ⊕ sigmaInterp ℳ _ ψ γ
  | _, .imp φ ψ, γ => sigmaInterp ℳ _ φ γ → sigmaInterp ℳ _ ψ γ
  | _, .bot, _ => PEmpty.{u + 1}
  | _, .top, _ => PUnit.{u + 1}
  | _, .mem x y, γ => ULift.{u} (PLift (γ x ∈ γ y))
  | _, .eq x y, γ => ULift.{u} (PLift (γ x = γ y))

@[simp]
theorem sigmaInterp_all (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext} (x : String)
    (φ : SetFormula (x :: Γ)) (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ (.all x φ) γ = ∀ a : ℳ, sigmaInterp ℳ (x :: Γ) φ (extendEnv γ a) := rfl

@[simp]
theorem sigmaInterp_ex (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext} (x : String)
    (φ : SetFormula (x :: Γ)) (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ (.ex x φ) γ = Σ a : ℳ, sigmaInterp ℳ (x :: Γ) φ (extendEnv γ a) := rfl

@[simp]
theorem sigmaInterp_conj (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (φ ψ : SetFormula Γ) (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ (.conj φ ψ) γ = (sigmaInterp ℳ Γ φ γ × sigmaInterp ℳ Γ ψ γ) := rfl

@[simp]
theorem sigmaInterp_disj (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (φ ψ : SetFormula Γ) (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ (.disj φ ψ) γ = (sigmaInterp ℳ Γ φ γ ⊕ sigmaInterp ℳ Γ ψ γ) := rfl

@[simp]
theorem sigmaInterp_imp (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (φ ψ : SetFormula Γ) (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ (.imp φ ψ) γ = (sigmaInterp ℳ Γ φ γ → sigmaInterp ℳ Γ ψ γ) := rfl

@[simp]
theorem sigmaInterp_bot (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext} (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ .bot γ = PEmpty.{u + 1} := rfl

@[simp]
theorem sigmaInterp_top (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext} (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ .top γ = PUnit.{u + 1} := rfl

@[simp]
theorem sigmaInterp_mem (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (x y : CtxVar Γ) (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ (.mem x y) γ = ULift.{u} (PLift (γ x ∈ γ y)) := rfl

@[simp]
theorem sigmaInterp_eq (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (x y : CtxVar Γ) (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ (.eq x y) γ = ULift.{u} (PLift (γ x = γ y)) := rfl

@[simp]
theorem sigmaInterp_iff (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (φ ψ : SetFormula Γ) (γ : CtxVar Γ → ℳ) :
    sigmaInterp ℳ Γ (φ.iff ψ) γ =
      ((sigmaInterp ℳ Γ φ γ → sigmaInterp ℳ Γ ψ γ) ×
        (sigmaInterp ℳ Γ ψ γ → sigmaInterp ℳ Γ φ γ)) := rfl

/-- Truncated homotopy type theory translation `τ_{ℳ,∈}` interpreting `∃` via `MereExists` and `∨`
via `MereOr`. -/
def tauInterp (ℳ : Type u) [Membership ℳ ℳ] :
    (Γ : FmlContext) → SetFormula Γ → (CtxVar Γ → ℳ) → Type u
  | _, .all _ φ, γ => ∀ a : ℳ, tauInterp ℳ _ φ (extendEnv γ a)
  | _, .ex _ φ, γ => MereExists (fun a : ℳ ↦ tauInterp ℳ _ φ (extendEnv γ a))
  | _, .conj φ ψ, γ => tauInterp ℳ _ φ γ × tauInterp ℳ _ ψ γ
  | _, .disj φ ψ, γ => MereOr (tauInterp ℳ _ φ γ) (tauInterp ℳ _ ψ γ)
  | _, .imp φ ψ, γ => tauInterp ℳ _ φ γ → tauInterp ℳ _ ψ γ
  | _, .bot, _ => PEmpty.{u + 1}
  | _, .top, _ => PUnit.{u + 1}
  | _, .mem x y, γ => ULift.{u} (PLift (γ x ∈ γ y))
  | _, .eq x y, γ => ULift.{u} (PLift (γ x = γ y))

@[simp]
theorem tauInterp_all (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext} (x : String)
    (φ : SetFormula (x :: Γ)) (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ (.all x φ) γ = ∀ a : ℳ, tauInterp ℳ (x :: Γ) φ (extendEnv γ a) := rfl

@[simp]
theorem tauInterp_ex (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext} (x : String)
    (φ : SetFormula (x :: Γ)) (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ (.ex x φ) γ = MereExists (fun a : ℳ ↦ tauInterp ℳ (x :: Γ) φ (extendEnv γ a)) :=
  rfl

@[simp]
theorem tauInterp_conj (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (φ ψ : SetFormula Γ) (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ (.conj φ ψ) γ = (tauInterp ℳ Γ φ γ × tauInterp ℳ Γ ψ γ) := rfl

@[simp]
theorem tauInterp_disj (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (φ ψ : SetFormula Γ) (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ (.disj φ ψ) γ = MereOr (tauInterp ℳ Γ φ γ) (tauInterp ℳ Γ ψ γ) := rfl

@[simp]
theorem tauInterp_imp (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (φ ψ : SetFormula Γ) (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ (.imp φ ψ) γ = (tauInterp ℳ Γ φ γ → tauInterp ℳ Γ ψ γ) := rfl

@[simp]
theorem tauInterp_bot (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext} (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ .bot γ = PEmpty.{u + 1} := rfl

@[simp]
theorem tauInterp_top (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext} (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ .top γ = PUnit.{u + 1} := rfl

@[simp]
theorem tauInterp_mem (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (x y : CtxVar Γ) (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ (.mem x y) γ = ULift.{u} (PLift (γ x ∈ γ y)) := rfl

@[simp]
theorem tauInterp_eq (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (x y : CtxVar Γ) (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ (.eq x y) γ = ULift.{u} (PLift (γ x = γ y)) := rfl

@[simp]
theorem tauInterp_iff (ℳ : Type u) [Membership ℳ ℳ] {Γ : FmlContext}
    (φ ψ : SetFormula Γ) (γ : CtxVar Γ → ℳ) :
    tauInterp ℳ Γ (φ.iff ψ) γ =
      ((tauInterp ℳ Γ φ γ → tauInterp ℳ Γ ψ γ) ×
        (tauInterp ℳ Γ ψ γ → tauInterp ℳ Γ φ γ)) := rfl

/-- Every `τ`-translated formula `tauInterp ℳ Γ φ γ` is a mere proposition (`Subsingleton`). -/
instance instSubsingletonTauInterp (ℳ : Type u) [Membership ℳ ℳ] :
    ∀ (Γ : FmlContext) (φ : SetFormula Γ) (γ : CtxVar Γ → ℳ), Subsingleton (tauInterp ℳ Γ φ γ)
  | _, .all _ φ, γ =>
    have := fun a ↦ instSubsingletonTauInterp ℳ _ φ (extendEnv γ a)
    inferInstanceAs (Subsingleton (∀ a : ℳ, tauInterp ℳ _ φ (extendEnv γ a)))
  | _, .ex _ _, _ => inferInstanceAs (Subsingleton (MereExists _))
  | _, .conj φ ψ, γ =>
    have := instSubsingletonTauInterp ℳ _ φ γ
    have := instSubsingletonTauInterp ℳ _ ψ γ
    inferInstanceAs (Subsingleton (tauInterp ℳ _ φ γ × tauInterp ℳ _ ψ γ))
  | _, .disj _ _, _ => inferInstanceAs (Subsingleton (MereOr _ _))
  | _, .imp _ ψ, γ =>
    have := instSubsingletonTauInterp ℳ _ ψ γ
    inferInstanceAs (Subsingleton (_ → tauInterp ℳ _ ψ γ))
  | _, .bot, _ => inferInstanceAs (Subsingleton PEmpty.{u + 1})
  | _, .top, _ => inferInstanceAs (Subsingleton PUnit.{u + 1})
  | _, .mem _ _, _ => ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
  | _, .eq _ _, _ => ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩

/-- Classical logical equivalence between inhabitation of `sigmaInterp` and `tauInterp`. -/
theorem nonempty_sigmaInterp_iff_nonempty_tauInterp (ℳ : Type u) [Membership ℳ ℳ] :
    ∀ (Γ : FmlContext) (φ : SetFormula Γ) (γ : CtxVar Γ → ℳ),
      Nonempty (sigmaInterp ℳ Γ φ γ) ↔ Nonempty (tauInterp ℳ Γ φ γ)
  | _, .all _ φ, γ => by
    simp only [sigmaInterp_all, tauInterp_all, Classical.nonempty_pi]
    exact forall_congr' fun a ↦
      nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ _ φ (extendEnv γ a)
  | _, .ex _ φ, γ => by
    simp only [sigmaInterp_ex, tauInterp_ex, nonempty_sigma, MereExists.nonempty_iff]
    exact exists_congr fun a ↦
      nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ _ φ (extendEnv γ a)
  | _, .conj φ ψ, γ => by
    simp only [sigmaInterp_conj, tauInterp_conj, nonempty_prod]
    exact and_congr (nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ _ φ γ)
      (nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ _ ψ γ)
  | _, .disj φ ψ, γ => by
    simp only [sigmaInterp_disj, tauInterp_disj, nonempty_sum, MereOr.nonempty_iff]
    exact or_congr (nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ _ φ γ)
      (nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ _ ψ γ)
  | _, .imp φ ψ, γ => by
    simp only [sigmaInterp_imp, tauInterp_imp]
    have hfun {α β : Type u} : Nonempty (α → β) ↔ (Nonempty α → Nonempty β) :=
      ⟨fun ⟨f⟩ ⟨a⟩ ↦ ⟨f a⟩, fun h ↦ ⟨fun a ↦ Classical.choice (h ⟨a⟩)⟩⟩
    rw [hfun, hfun]
    exact imp_congr (nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ _ φ γ)
      (nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ _ ψ γ)
  | _, .bot, _ => Iff.rfl
  | _, .top, _ => Iff.rfl
  | _, .mem _ _, _ => Iff.rfl
  | _, .eq _ _, _ => Iff.rfl

/-- Canonical comparison map from `sigmaInterp ℳ Γ φ γ` to the mere proposition
`tauInterp ℳ Γ φ γ`. -/
noncomputable def sigmaToTauInterp {ℳ : Type u} [Membership ℳ ℳ] {Γ : FmlContext}
    (φ : SetFormula Γ) {γ : CtxVar Γ → ℳ} (s : sigmaInterp ℳ Γ φ γ) : tauInterp ℳ Γ φ γ :=
  Classical.choice ((nonempty_sigmaInterp_iff_nonempty_tauInterp ℳ Γ φ γ).mp ⟨s⟩)

@[simp]
theorem sigmaToTauInterp_ex {ℳ : Type u} [Membership ℳ ℳ] {Γ : FmlContext} (x : String)
    (φ : SetFormula (x :: Γ)) {γ : CtxVar Γ → ℳ}
    (s : sigmaInterp ℳ Γ (.ex x φ) γ) :
    sigmaToTauInterp (.ex x φ) s = MereExists.intro s.1 (sigmaToTauInterp φ s.2) :=
  Subsingleton.elim _ _

/-! ### 3. The Union Axiom under `σ` and `τ` -/

/-- Closed first-order sentence `UNION := ∀ x ∃ u ∀ z, (z ∈ u ↔ ∃ y ∈ x, z ∈ y)`. -/
def unionFormula : SetFormula [] :=
  .all "x" (.ex "u" (.all "z"
    ((SetFormula.mem .here (.there .here)).iff
      (SetFormula.bex "y" (.there (.there .here)) (.mem (.there .here) .here)))))

/-- Definitional unfolding of `unionFormula`. -/
theorem unionFormula_def :
    unionFormula =
      .all "x" (.ex "u" (.all "z"
        ((SetFormula.mem .here (.there .here)).iff
          (SetFormula.bex "y" (.there (.there .here)) (.mem (.there .here) .here))))) := rfl

/-- Explicit `Type u` characterization of `sigmaInterp ℳ [] unionFormula emptyEnv`. -/
def sigmaInterpUnionEquiv (ℳ : Type u) [Membership ℳ ℳ] :
    sigmaInterp ℳ [] unionFormula emptyEnv ≃
      ∀ x : ℳ, Σ u : ℳ, ∀ z : ℳ,
        (z ∈ u → Σ y : ℳ, PLift (y ∈ x) × PLift (z ∈ y)) ×
          ULift.{u} (PLift ((Σ y : ℳ, PLift (y ∈ x) × PLift (z ∈ y)) → z ∈ u)) where
  toFun H x :=
    let ⟨u, hu⟩ := H x
    ⟨u, fun z ↦
      ⟨fun hzu ↦
        let ⟨y, ⟨⟨hyx⟩⟩, ⟨⟨hzy⟩⟩⟩ := (hu z).1 ⟨⟨hzu⟩⟩
        ⟨y, ⟨hyx⟩, ⟨hzy⟩⟩,
        ⟨⟨fun ⟨y, ⟨hyx⟩, ⟨hzy⟩⟩ ↦ ((hu z).2 ⟨y, ⟨⟨hyx⟩⟩, ⟨⟨hzy⟩⟩⟩).down.down⟩⟩⟩⟩
  invFun H x :=
    let ⟨u, hu⟩ := H x
    ⟨u, fun z ↦
      ⟨fun ⟨⟨hzu⟩⟩ ↦
        let ⟨y, ⟨hyx⟩, ⟨hzy⟩⟩ := (hu z).1 hzu
        ⟨y, ⟨⟨hyx⟩⟩, ⟨⟨hzy⟩⟩⟩,
        fun ⟨y, ⟨⟨hyx⟩⟩, ⟨⟨hzy⟩⟩⟩ ↦ ⟨⟨(hu z).2.down.down ⟨y, ⟨hyx⟩, ⟨hzy⟩⟩⟩⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit `Type u` characterization of `tauInterp ℳ [] unionFormula emptyEnv`. -/
noncomputable def tauInterpUnionEquiv (ℳ : Type u) [Membership ℳ ℳ] :
    tauInterp ℳ [] unionFormula emptyEnv ≃
      ∀ x : ℳ, MereExists (fun u : ℳ ↦ ∀ z : ℳ,
        ULift.{u} (PLift (z ∈ u ↔ ∃ y : ℳ, y ∈ x ∧ z ∈ y))) where
  toFun H x :=
    MereExists.map id
      (fun _ hu z ↦ ⟨⟨⟨fun hzu ↦
        let ⟨y, ⟨⟨⟨hyx⟩⟩, ⟨⟨hzy⟩⟩⟩⟩ := ((hu z).1 ⟨⟨hzu⟩⟩).exists
        ⟨y, hyx, hzy⟩,
        fun ⟨y, hyx, hzy⟩ ↦
          ((hu z).2 (MereExists.intro y (⟨⟨hyx⟩⟩, ⟨⟨hzy⟩⟩))).down.down⟩⟩⟩)
      (H x)
  invFun H x :=
    MereExists.map id
      (fun _ hu z ↦
        ⟨fun ⟨⟨hzu⟩⟩ ↦
          MereExists.ofExists <|
            let ⟨y, hyx, hzy⟩ := (hu z).down.down.mp hzu
            ⟨y, ⟨⟨⟨hyx⟩⟩, ⟨⟨hzy⟩⟩⟩⟩,
          fun m ↦ ⟨⟨let ⟨y, ⟨⟨⟨hyx⟩⟩, ⟨⟨hzy⟩⟩⟩⟩ := m.exists
            (hu z).down.down.mpr ⟨y, hyx, hzy⟩⟩⟩⟩)
      (H x)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Logical characterization of inhabitation of `tauInterp ℳ [] unionFormula emptyEnv`. -/
theorem nonempty_tauInterp_unionFormula_iff (ℳ : Type u) [Membership ℳ ℳ] :
    Nonempty (tauInterp ℳ [] unionFormula emptyEnv) ↔
      ∀ x : ℳ, ∃ u : ℳ, ∀ z : ℳ, z ∈ u ↔ ∃ y : ℳ, y ∈ x ∧ z ∈ y := by
  rw [(tauInterpUnionEquiv ℳ).nonempty_congr, Classical.nonempty_pi]
  refine forall_congr' fun x ↦ ?_
  rw [MereExists.nonempty_iff]
  refine exists_congr fun u ↦ ?_
  rw [Classical.nonempty_pi]
  exact forall_congr' fun z ↦ ⟨fun ⟨⟨⟨h⟩⟩⟩ ↦ h, fun h ↦ ⟨⟨⟨h⟩⟩⟩⟩

/-- When `(ℳ, ∈)` is extensional, the untruncated `Σ`-type of union witnesses for `x` is a
mere proposition. -/
theorem subsingleton_unionWitnessSigma_of_extensional {ℳ : Type u} [Membership ℳ ℳ]
    (hext : IsExtensionalMem ℳ) (x : ℳ) :
    Subsingleton (Σ u : ℳ, ∀ z : ℳ, PLift (z ∈ u ↔ ∃ y : ℳ, y ∈ x ∧ z ∈ y)) :=
  ⟨fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ by
    have hu : u₁ = u₂ := hext fun z ↦ (h₁ z).down.trans (h₂ z).down.symm
    subst hu
    exact congrArg (Sigma.mk u₁) (Subsingleton.elim h₁ h₂)⟩

/-- Under extensionality, the truncated union-witness type for `x : ℳ` is equivalent to the
untruncated `Σ`-type. -/
noncomputable def unionWitnessEquivOfExtensional {ℳ : Type u} [Membership ℳ ℳ]
    (hext : IsExtensionalMem ℳ) (x : ℳ) :
    (Σ u : ℳ, ∀ z : ℳ, PLift (z ∈ u ↔ ∃ y : ℳ, y ∈ x ∧ z ∈ y)) ≃
      MereExists (fun u : ℳ ↦ ∀ z : ℳ, PLift (z ∈ u ↔ ∃ y : ℳ, y ∈ x ∧ z ∈ y)) :=
  let _ := subsingleton_unionWitnessSigma_of_extensional hext x
  sigmaEquivMereExists

/-- Under extensionality, `tauInterp ℳ [] unionFormula emptyEnv` is equivalent to the outer-`Σ`
form `∀ x : ℳ, Σ u : ℳ, ∀ z : ℳ, PLift (z ∈ u ↔ ∃ y : ℳ, y ∈ x ∧ z ∈ y)`. -/
noncomputable def tauInterpUnionEquivSigmaOfExtensional {ℳ : Type u} [Membership ℳ ℳ]
    (hext : IsExtensionalMem ℳ) :
    tauInterp ℳ [] unionFormula emptyEnv ≃
      ∀ x : ℳ, Σ u : ℳ, ∀ z : ℳ, PLift (z ∈ u ↔ ∃ y : ℳ, y ∈ x ∧ z ∈ y) :=
  (tauInterpUnionEquiv ℳ).trans <|
    Equiv.piCongrRight fun x ↦
      (MereExists.congr (Equiv.refl ℳ) fun _ ↦
        Equiv.piCongrRight fun _ ↦ Equiv.ulift).trans
        (unionWitnessEquivOfExtensional hext x).symm

/-- Inhabitant of `tauInterp ZFSet.{u} [] unionFormula emptyEnv` realized via `ZFSet.sUnion`. -/
noncomputable def tauInterpUnionZFSet : tauInterp ZFSet.{u} [] unionFormula emptyEnv :=
  (tauInterpUnionEquiv ZFSet.{u}).symm fun x ↦
    MereExists.intro (ZFSet.sUnion x) fun z ↦
      ⟨⟨by simp [ZFSet.mem_sUnion]⟩⟩

/-- `tauInterp ZFSet.{0} [] unionFormula emptyEnv` is inhabited. -/
theorem nonempty_tauInterp_unionFormula_zfset :
    Nonempty (tauInterp ZFSet.{0} [] unionFormula emptyEnv) :=
  ⟨tauInterpUnionZFSet⟩

/-- For `x = {{∅}, {∅, {∅}}}` in `ZFSet.{u}` and `z = ∅`, the untruncated union witness `Σ`-type
`Σ y : ZFSet.{u}, PLift (y ∈ x) × PLift (∅ ∈ y)` is not a mere proposition because `{∅}` and
`{∅, {∅}}` are distinct members of `x` both containing `∅`. -/
theorem not_subsingleton_union_sigma_zfset :
    ¬ Subsingleton
      (Σ y : ZFSet.{u},
        PLift (y ∈ ({{(∅ : ZFSet.{u})}, {(∅ : ZFSet.{u}), {∅}}} : ZFSet.{u})) ×
          PLift ((∅ : ZFSet.{u}) ∈ y)) := by
  intro hSub
  let y₁ : ZFSet.{u} := {∅}
  let y₂ : ZFSet.{u} := {∅, {∅}}
  have hy₁ : y₁ ∈ ({y₁, y₂} : ZFSet.{u}) := by simp [y₁, y₂]
  have hy₂ : y₂ ∈ ({y₁, y₂} : ZFSet.{u}) := by simp [y₁, y₂]
  have hz₁ : (∅ : ZFSet.{u}) ∈ y₁ := by simp [y₁]
  have hz₂ : (∅ : ZFSet.{u}) ∈ y₂ := by simp [y₂]
  have heq :
      (⟨y₁, ⟨hy₁⟩, ⟨hz₁⟩⟩ :
        Σ y : ZFSet.{u}, PLift (y ∈ ({y₁, y₂} : ZFSet.{u})) × PLift ((∅ : ZFSet.{u}) ∈ y)) =
      ⟨y₂, ⟨hy₂⟩, ⟨hz₂⟩⟩ :=
    @Subsingleton.elim _ hSub _ _
  have hy12 : y₁ = y₂ := congrArg Sigma.fst heq
  have hmem : y₁ ∈ y₂ := by simp [y₁, y₂]
  rw [← hy12] at hmem
  exact ZFSet.mem_irrefl y₁ hmem

/-- Consequently, `sigmaToMereExists` is not bijective on the union witness family for
`x = {{∅}, {∅, {∅}}}` and `z = ∅` in `ZFSet.{u}`, and no `u : ZFSet.{u}` can satisfy a
type-equivalence union law `PLift (∅ ∈ u) ≃ Σ y : ZFSet.{u}, PLift (y ∈ x) × PLift (∅ ∈ y)`. -/
theorem not_bijective_sigmaToMereExists_union_zfset :
    ¬ Function.Bijective
      (@sigmaToMereExists ZFSet.{u}
        (fun y ↦
          PLift (y ∈ ({{(∅ : ZFSet.{u})}, {(∅ : ZFSet.{u}), {∅}}} : ZFSet.{u})) ×
            PLift ((∅ : ZFSet.{u}) ∈ y))) := by
  rw [bijective_sigmaToMereExists_iff]
  exact not_subsingleton_union_sigma_zfset

/-- The `≃`-strengthened `σ`-union type is empty on `ZFSet.{u}`. -/
theorem isEmpty_equiv_sigmaUnion_zfset :
    IsEmpty (∀ x : ZFSet.{u}, Σ u : ZFSet.{u}, ∀ z : ZFSet.{u},
      PLift (z ∈ u) ≃ Σ y : ZFSet.{u}, PLift (y ∈ x) × PLift (z ∈ y)) :=
  ⟨fun H ↦ by
    let x : ZFSet.{u} := {{∅}, {∅, {∅}}}
    obtain ⟨u, hu⟩ := H x
    exact not_subsingleton_union_sigma_zfset (hu ∅).symm.subsingleton⟩

/-! ### 4. `σ`/`τ`-replacement, choice from `σ`-replacement, and balanced collection -/

/-- First-order formulas of set theory extended by an uninterpreted binary predicate symbol
`P(x, y)`. -/
inductive PredSetFormula : FmlContext → Type
  /-- Universal quantification `∀ x, φ`. -/
  | all (x : String) {Γ : FmlContext} (φ : PredSetFormula (x :: Γ)) : PredSetFormula Γ
  /-- Existential quantification `∃ x, φ`. -/
  | ex (x : String) {Γ : FmlContext} (φ : PredSetFormula (x :: Γ)) : PredSetFormula Γ
  /-- Conjunction `φ ∧ ψ`. -/
  | conj {Γ : FmlContext} (φ ψ : PredSetFormula Γ) : PredSetFormula Γ
  /-- Disjunction `φ ∨ ψ`. -/
  | disj {Γ : FmlContext} (φ ψ : PredSetFormula Γ) : PredSetFormula Γ
  /-- Implication `φ → ψ`. -/
  | imp {Γ : FmlContext} (φ ψ : PredSetFormula Γ) : PredSetFormula Γ
  /-- Falsity `⊥`. -/
  | bot {Γ : FmlContext} : PredSetFormula Γ
  /-- Truth `⊤`. -/
  | top {Γ : FmlContext} : PredSetFormula Γ
  /-- Atomic membership `x ∈ y`. -/
  | mem {Γ : FmlContext} (x y : CtxVar Γ) : PredSetFormula Γ
  /-- Atomic identity `x = y`. -/
  | eq {Γ : FmlContext} (x y : CtxVar Γ) : PredSetFormula Γ
  /-- Binary predicate application `P(x, y)`. -/
  | pred {Γ : FmlContext} (x y : CtxVar Γ) : PredSetFormula Γ

/-- Biimplication `φ ↔ ψ` for `PredSetFormula`. -/
def PredSetFormula.iff {Γ : FmlContext} (φ ψ : PredSetFormula Γ) : PredSetFormula Γ :=
  .conj (.imp φ ψ) (.imp ψ φ)

/-- Bounded universal quantification `∀ x ∈ u, φ` for `PredSetFormula`. -/
def PredSetFormula.ball (x : String) {Γ : FmlContext} (u : CtxVar Γ)
    (φ : PredSetFormula (x :: Γ)) : PredSetFormula Γ :=
  .all x (.imp (.mem .here (.there u)) φ)

/-- Bounded existential quantification `∃ x ∈ u, φ` for `PredSetFormula`. -/
def PredSetFormula.bex (x : String) {Γ : FmlContext} (u : CtxVar Γ)
    (φ : PredSetFormula (x :: Γ)) : PredSetFormula Γ :=
  .ex x (.conj (.mem .here (.there u)) φ)

/-- Untruncated translation `σ_P` extending `sigmaInterp` with
`pred x y ↦ ULift (P (γ x) (γ y))`. -/
def sigmaPredInterp {ℳ : Type u} [Membership ℳ ℳ] (P : ℳ → ℳ → Type v) :
    (Γ : FmlContext) → PredSetFormula Γ → (CtxVar Γ → ℳ) → Type (max u v)
  | _, .all _ φ, γ => ∀ a : ℳ, sigmaPredInterp P _ φ (extendEnv γ a)
  | _, .ex _ φ, γ => Σ a : ℳ, sigmaPredInterp P _ φ (extendEnv γ a)
  | _, .conj φ ψ, γ => sigmaPredInterp P _ φ γ × sigmaPredInterp P _ ψ γ
  | _, .disj φ ψ, γ => sigmaPredInterp P _ φ γ ⊕ sigmaPredInterp P _ ψ γ
  | _, .imp φ ψ, γ => sigmaPredInterp P _ φ γ → sigmaPredInterp P _ ψ γ
  | _, .bot, _ => PEmpty.{max u v + 1}
  | _, .top, _ => PUnit.{max u v + 1}
  | _, .mem x y, γ => ULift.{max u v} (PLift (γ x ∈ γ y))
  | _, .eq x y, γ => ULift.{max u v} (PLift (γ x = γ y))
  | _, .pred x y, γ => ULift.{u} (P (γ x) (γ y))

@[simp]
theorem sigmaPredInterp_pred {ℳ : Type u} [Membership ℳ ℳ] (P : ℳ → ℳ → Type v)
    {Γ : FmlContext} (x y : CtxVar Γ) (γ : CtxVar Γ → ℳ) :
    sigmaPredInterp P Γ (.pred x y) γ = ULift.{u} (P (γ x) (γ y)) := rfl

/-- Truncated translation `τ_P` extending `tauInterp` with `pred x y ↦ ULift (P (γ x) (γ y))`. -/
def tauPredInterp {ℳ : Type u} [Membership ℳ ℳ] (P : ℳ → ℳ → Type v) :
    (Γ : FmlContext) → PredSetFormula Γ → (CtxVar Γ → ℳ) → Type (max u v)
  | _, .all _ φ, γ => ∀ a : ℳ, tauPredInterp P _ φ (extendEnv γ a)
  | _, .ex _ φ, γ => MereExists (fun a : ℳ ↦ tauPredInterp P _ φ (extendEnv γ a))
  | _, .conj φ ψ, γ => tauPredInterp P _ φ γ × tauPredInterp P _ ψ γ
  | _, .disj φ ψ, γ => MereOr (tauPredInterp P _ φ γ) (tauPredInterp P _ ψ γ)
  | _, .imp φ ψ, γ => tauPredInterp P _ φ γ → tauPredInterp P _ ψ γ
  | _, .bot, _ => PEmpty.{max u v + 1}
  | _, .top, _ => PUnit.{max u v + 1}
  | _, .mem x y, γ => ULift.{max u v} (PLift (γ x ∈ γ y))
  | _, .eq x y, γ => ULift.{max u v} (PLift (γ x = γ y))
  | _, .pred x y, γ => ULift.{u} (P (γ x) (γ y))

@[simp]
theorem tauPredInterp_pred {ℳ : Type u} [Membership ℳ ℳ] (P : ℳ → ℳ → Type v)
    {Γ : FmlContext} (x y : CtxVar Γ) (γ : CtxVar Γ → ℳ) :
    tauPredInterp P Γ (.pred x y) γ = ULift.{u} (P (γ x) (γ y)) := rfl

/-- Whenever `P` is a family of mere propositions, every `τ_P`-translated formula is a mere
proposition (`Subsingleton`). -/
instance instSubsingletonTauPredInterp {ℳ : Type u} [Membership ℳ ℳ]
    (P : ℳ → ℳ → Type v) [∀ x y, Subsingleton (P x y)] :
    ∀ (Γ : FmlContext) (φ : PredSetFormula Γ) (γ : CtxVar Γ → ℳ),
      Subsingleton (tauPredInterp P Γ φ γ)
  | _, .all _ φ, γ =>
    have := fun a ↦ instSubsingletonTauPredInterp P _ φ (extendEnv γ a)
    inferInstanceAs (Subsingleton (∀ a : ℳ, tauPredInterp P _ φ (extendEnv γ a)))
  | _, .ex _ _, _ => inferInstanceAs (Subsingleton (MereExists _))
  | _, .conj φ ψ, γ =>
    have := instSubsingletonTauPredInterp P _ φ γ
    have := instSubsingletonTauPredInterp P _ ψ γ
    inferInstanceAs (Subsingleton (tauPredInterp P _ φ γ × tauPredInterp P _ ψ γ))
  | _, .disj _ _, _ => inferInstanceAs (Subsingleton (MereOr _ _))
  | _, .imp _ ψ, γ =>
    have := instSubsingletonTauPredInterp P _ ψ γ
    inferInstanceAs (Subsingleton (_ → tauPredInterp P _ ψ γ))
  | _, .bot, _ => inferInstanceAs (Subsingleton PEmpty.{max u v + 1})
  | _, .top, _ => inferInstanceAs (Subsingleton PUnit.{max u v + 1})
  | _, .mem _ _, _ => ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
  | _, .eq _ _, _ => ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
  | _, .pred _ _, _ => inferInstanceAs (Subsingleton (ULift.{u} (P _ _)))

/-- Replacement formula `(∀ x ∈ a, ∃! y, P x y) → ∃ b, ∀ y, (y ∈ b ↔ ∃ x ∈ a, P x y)` in context
`["a"]`. -/
def replacementPredFormula : PredSetFormula ["a"] :=
  .imp
    (.ball "x" .here
      (.ex "y"
        (.conj (.pred (.there .here) .here)
          (.all "y'" (.imp (.pred (.there (.there .here)) .here) (.eq .here (.there .here)))))))
    (.ex "b"
      (.all "y"
        ((PredSetFormula.mem .here (.there .here)).iff
          (.bex "x" (.there (.there .here)) (.pred .here (.there .here))))))

/-- `σ`-replacement type `σ_P (a) (REPL) m` for a binary family `P` and domain element `m : ℳ`. -/
def SigmaReplacementFor {ℳ : Type u} [Membership ℳ ℳ] (P : ℳ → ℳ → Type v) (m : ℳ) :
    Type (max u v) :=
  sigmaPredInterp P ["a"] replacementPredFormula (extendEnv emptyEnv m)

/-- Definitional unfolding of `SigmaReplacementFor`. -/
theorem sigmaReplacementFor_def {ℳ : Type u} [Membership ℳ ℳ] (P : ℳ → ℳ → Type v) (m : ℳ) :
    SigmaReplacementFor P m =
      sigmaPredInterp P ["a"] replacementPredFormula (extendEnv emptyEnv m) := rfl

/-- `τ`-replacement type `τ_P (a) (REPL) m` for a binary family `P` and domain element `m : ℳ`. -/
def TauReplacementFor {ℳ : Type u} [Membership ℳ ℳ] (P : ℳ → ℳ → Type v) (m : ℳ) :
    Type (max u v) :=
  tauPredInterp P ["a"] replacementPredFormula (extendEnv emptyEnv m)

/-- Definitional unfolding of `TauReplacementFor`. -/
theorem tauReplacementFor_def {ℳ : Type u} [Membership ℳ ℳ] (P : ℳ → ℳ → Type v) (m : ℳ) :
    TauReplacementFor P m =
      tauPredInterp P ["a"] replacementPredFormula (extendEnv emptyEnv m) := rfl

/-- Construct a term of `SigmaReplacementFor P m` from a direct functional witness. -/
def SigmaReplacementFor.mk {ℳ : Type u} [Membership ℳ ℳ] {P : ℳ → ℳ → Type v} {m : ℳ}
    (F : (∀ x : ℳ, x ∈ m → Σ y : ℳ, P x y × PLift (∀ y' : ℳ, P x y' → y' = y)) →
      Σ b : ℳ, (∀ y : ℳ, y ∈ b → Σ x : ℳ, PLift (x ∈ m) × P x y) ×
        PLift (∀ x y : ℳ, x ∈ m → P x y → y ∈ b)) :
    SigmaReplacementFor P m := fun H ↦
  let ⟨b, hfwd, ⟨hbwd⟩⟩ := F fun x hxm ↦
    let ⟨y, ⟨hP⟩, huniq⟩ := H x ⟨⟨hxm⟩⟩
    ⟨y, hP, ⟨fun y' hP' ↦ (huniq y' ⟨hP'⟩).down.down⟩⟩
  ⟨b, fun y ↦
    ⟨fun ⟨⟨hyb⟩⟩ ↦
      let ⟨x, ⟨hxm⟩, hP⟩ := hfwd y hyb
      ⟨x, ⟨⟨hxm⟩⟩, ⟨hP⟩⟩,
      fun ⟨x, ⟨⟨hxm⟩⟩, ⟨hP⟩⟩ ↦ ⟨⟨hbwd x y hxm hP⟩⟩⟩⟩

/-- Apply a term of `SigmaReplacementFor P m` to obtain the image element `b : ℳ` together with
forward witness extraction and backward membership. -/
def SigmaReplacementFor.apply {ℳ : Type u} [Membership ℳ ℳ] {P : ℳ → ℳ → Type v} {m : ℳ}
    (sr : SigmaReplacementFor P m)
    (h : ∀ x : ℳ, x ∈ m → Σ y : ℳ, P x y × PLift (∀ y' : ℳ, P x y' → y' = y)) :
    Σ b : ℳ, (∀ y : ℳ, y ∈ b → Σ x : ℳ, PLift (x ∈ m) × P x y) ×
      PLift (∀ x y : ℳ, x ∈ m → P x y → y ∈ b) :=
  let ⟨b, hb⟩ := sr fun x ⟨⟨hxm⟩⟩ ↦
    let ⟨y, hP, ⟨huniq⟩⟩ := h x hxm
    ⟨y, ⟨hP⟩, fun y' ⟨hP'⟩ ↦ ⟨⟨huniq y' hP'⟩⟩⟩
  ⟨b,
    fun y hyb ↦
      let ⟨x, ⟨⟨hxm⟩⟩, ⟨hP⟩⟩ := (hb y).1 ⟨⟨hyb⟩⟩
      ⟨x, ⟨hxm⟩, hP⟩,
    ⟨fun x y hxm hP ↦ ((hb y).2 ⟨x, ⟨⟨hxm⟩⟩, ⟨hP⟩⟩).down.down⟩⟩

/-- Logical characterization of inhabitation of `TauReplacementFor P m`. -/
theorem nonempty_tauReplacementFor_iff {ℳ : Type u} [Membership ℳ ℳ]
    (P : ℳ → ℳ → Type v) (m : ℳ) :
    Nonempty (TauReplacementFor P m) ↔
      ((∀ x : ℳ, x ∈ m → ∃ y : ℳ, Nonempty (P x y) ∧ ∀ y' : ℳ, Nonempty (P x y') → y' = y) →
        ∃ b : ℳ, ∀ y : ℳ, y ∈ b ↔ ∃ x : ℳ, x ∈ m ∧ Nonempty (P x y)) := by
  constructor
  · rintro ⟨tr⟩ h
    have hPrem : ∀ x : ℳ,
        ULift.{max u v} (PLift (x ∈ m)) →
          MereExists (fun y : ℳ ↦
            ULift.{u} (P x y) ×
              (∀ y' : ℳ, ULift.{u} (P x y') → ULift.{max u v} (PLift (y' = y)))) :=
      fun x ⟨⟨hxm⟩⟩ ↦
        MereExists.ofExists <| by
          obtain ⟨y, ⟨p⟩, huniq⟩ := h x hxm
          exact ⟨y, ⟨⟨p⟩, fun y' ⟨p'⟩ ↦ ⟨⟨huniq y' ⟨p'⟩⟩⟩⟩⟩
    obtain ⟨b, ⟨hb⟩⟩ := (tr hPrem).exists
    refine ⟨b, fun y ↦ ⟨fun hyb ↦ ?_, fun ⟨x, hxm, ⟨p⟩⟩ ↦ ?_⟩⟩
    · obtain ⟨x, ⟨⟨⟨hxm⟩⟩, ⟨p⟩⟩⟩ := ((hb y).1 ⟨⟨hyb⟩⟩).exists
      exact ⟨x, hxm, ⟨p⟩⟩
    · exact ((hb y).2 (MereExists.intro x (⟨⟨hxm⟩⟩, ⟨p⟩))).down.down
  · intro H
    refine ⟨fun hPrem ↦ ?_⟩
    have h : ∀ x : ℳ, x ∈ m →
        ∃ y : ℳ, Nonempty (P x y) ∧ ∀ y' : ℳ, Nonempty (P x y') → y' = y := by
      intro x hxm
      obtain ⟨y, ⟨⟨p⟩, huniq⟩⟩ := (hPrem x ⟨⟨hxm⟩⟩).exists
      exact ⟨y, ⟨p⟩, fun y' ⟨p'⟩ ↦ (huniq y' ⟨p'⟩).down.down⟩
    exact MereExists.ofExists <| by
      obtain ⟨b, hb⟩ := H h
      refine ⟨b, ⟨fun y ↦ ⟨fun ⟨⟨hyb⟩⟩ ↦ ?_, fun mEx ↦ ?_⟩⟩⟩
      · exact MereExists.ofExists <| by
          obtain ⟨x, hxm, ⟨p⟩⟩ := (hb y).mp hyb
          exact ⟨x, ⟨⟨⟨hxm⟩⟩, ⟨p⟩⟩⟩
      · refine ⟨⟨(hb y).mpr ?_⟩⟩
        obtain ⟨x, ⟨⟨⟨hxm⟩⟩, ⟨p⟩⟩⟩ := mEx.exists
        exact ⟨x, hxm, ⟨p⟩⟩

/-- Schema of `σ`-replacement for `(ℳ, ∈)` across all `Type u`-valued binary families. -/
def HasSigmaReplacement (ℳ : Type u) [Membership ℳ ℳ] : Prop :=
  ∀ (P : ℳ → ℳ → Type u) (m : ℳ), Nonempty (SigmaReplacementFor P m)

/-- Logical characterization of `HasSigmaReplacement`. -/
theorem hasSigmaReplacement_iff {ℳ : Type u} [Membership ℳ ℳ] :
    HasSigmaReplacement ℳ ↔
      ∀ (P : ℳ → ℳ → Type u) (m : ℳ), Nonempty (SigmaReplacementFor P m) := Iff.rfl

/-- Propositional `σ`-replacement schema restricted to mere-proposition families `P`. -/
def HasPropSigmaReplacement (ℳ : Type u) [Membership ℳ ℳ] : Prop :=
  ∀ (P : ℳ → ℳ → Type u) [∀ x y, Subsingleton (P x y)] (m : ℳ),
    Nonempty (SigmaReplacementFor P m)

/-- Logical characterization of `HasPropSigmaReplacement`. -/
theorem hasPropSigmaReplacement_iff {ℳ : Type u} [Membership ℳ ℳ] :
    HasPropSigmaReplacement ℳ ↔
      ∀ (P : ℳ → ℳ → Type u) [∀ x y, Subsingleton (P x y)] (m : ℳ),
        Nonempty (SigmaReplacementFor P m) := Iff.rfl

/-- Full `HasSigmaReplacement` implies propositional `HasPropSigmaReplacement`. -/
theorem HasSigmaReplacement.toProp {ℳ : Type u} [Membership ℳ ℳ]
    (h : HasSigmaReplacement ℳ) : HasPropSigmaReplacement ℳ :=
  fun P _ m ↦ h P m

/-- `pair : ℳ → ℳ → ℳ` is an ordered pairing operation if it is injective in both arguments. -/
def IsOrderedPairOp {ℳ : Type u} (pair : ℳ → ℳ → ℳ) : Prop :=
  Function.Injective2 pair

/-- Logical characterization of `IsOrderedPairOp`. -/
theorem isOrderedPairOp_iff {ℳ : Type u} {pair : ℳ → ℳ → ℳ} :
    IsOrderedPairOp pair ↔ Function.Injective2 pair := Iff.rfl

/-- Extract coordinate equalities from equality of ordered pairs. -/
theorem IsOrderedPairOp.eq_of_pair_eq {ℳ : Type u} {pair : ℳ → ℳ → ℳ}
    (hpair : IsOrderedPairOp pair) {x₁ y₁ x₂ y₂ : ℳ}
    (h : pair x₁ y₁ = pair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  hpair h

/-- Set-theoretic function predicate: `f : ℳ` is a functional total relation from `a` to `b`
encoded via `pair`. -/
def IsSetFunction {ℳ : Type u} [Membership ℳ ℳ] (pair : ℳ → ℳ → ℳ) (a b f : ℳ) : Prop :=
  (∀ z : ℳ, z ∈ f → ∃ x y : ℳ, z = pair x y) ∧
    (∀ x : ℳ, x ∈ a ↔ ∃ y : ℳ, pair x y ∈ f) ∧
    (∀ x y₁ y₂ : ℳ, pair x y₁ ∈ f → pair x y₂ ∈ f → y₁ = y₂) ∧
    (∀ x y : ℳ, pair x y ∈ f → y ∈ b)

/-- Logical characterization of `IsSetFunction`. -/
theorem isSetFunction_iff {ℳ : Type u} [Membership ℳ ℳ] {pair : ℳ → ℳ → ℳ} {a b f : ℳ} :
    IsSetFunction pair a b f ↔
      (∀ z : ℳ, z ∈ f → ∃ x y : ℳ, z = pair x y) ∧
        (∀ x : ℳ, x ∈ a ↔ ∃ y : ℳ, pair x y ∈ f) ∧
        (∀ x y₁ y₂ : ℳ, pair x y₁ ∈ f → pair x y₂ ∈ f → y₁ = y₂) ∧
        (∀ x y : ℳ, pair x y ∈ f → y ∈ b) := Iff.rfl

/-- Evaluate a set-theoretic function `f` at an element `x ∈ a`. -/
noncomputable def IsSetFunction.eval {ℳ : Type u} [Membership ℳ ℳ] {pair : ℳ → ℳ → ℳ}
    {a b f : ℳ} (hf : IsSetFunction pair a b f) (x : ℳ) (hx : x ∈ a) : ℳ :=
  ((hf.2.1 x).mp hx).choose

@[simp]
theorem IsSetFunction.pair_eval_mem {ℳ : Type u} [Membership ℳ ℳ] {pair : ℳ → ℳ → ℳ}
    {a b f : ℳ} (hf : IsSetFunction pair a b f) (x : ℳ) (hx : x ∈ a) :
    pair x (hf.eval x hx) ∈ f :=
  ((hf.2.1 x).mp hx).choose_spec

@[simp]
theorem IsSetFunction.eval_mem {ℳ : Type u} [Membership ℳ ℳ] {pair : ℳ → ℳ → ℳ}
    {a b f : ℳ} (hf : IsSetFunction pair a b f) (x : ℳ) (hx : x ∈ a) :
    hf.eval x hx ∈ b :=
  hf.2.2.2 x (hf.eval x hx) (hf.pair_eval_mem x hx)

@[simp]
theorem IsSetFunction.eval_eq_iff {ℳ : Type u} [Membership ℳ ℳ] {pair : ℳ → ℳ → ℳ}
    {a b f : ℳ} (hf : IsSetFunction pair a b f) (x : ℳ) (hx : x ∈ a) (y : ℳ) :
    hf.eval x hx = y ↔ pair x y ∈ f :=
  ⟨fun h ↦ h ▸ hf.pair_eval_mem x hx,
    fun hxy ↦ hf.2.2.1 x (hf.eval x hx) y (hf.pair_eval_mem x hx) hxy⟩

/-- In an extensional `∈`-structure, two set-theoretic functions `f₁, f₂` from `a` to `b` with
equal evaluations on `a` are identical elements of `ℳ`. -/
theorem IsSetFunction.ext {ℳ : Type u} [Membership ℳ ℳ] {pair : ℳ → ℳ → ℳ}
    (hext : IsExtensionalMem ℳ) {a b f₁ f₂ : ℳ}
    (hf₁ : IsSetFunction pair a b f₁) (hf₂ : IsSetFunction pair a b f₂)
    (heval : ∀ (x : ℳ) (hx : x ∈ a), hf₁.eval x hx = hf₂.eval x hx) :
    f₁ = f₂ := by
  refine hext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨x, y, rfl⟩ := hf₁.1 z hz
    have hx : x ∈ a := (hf₁.2.1 x).mpr ⟨y, hz⟩
    have hy : hf₂.eval x hx = y := (heval x hx).symm.trans ((hf₁.eval_eq_iff x hx y).mpr hz)
    exact (hf₂.eval_eq_iff x hx y).mp hy
  · obtain ⟨x, y, rfl⟩ := hf₂.1 z hz
    have hx : x ∈ a := (hf₂.2.1 x).mpr ⟨y, hz⟩
    have hy : hf₁.eval x hx = y := (heval x hx).trans ((hf₂.eval_eq_iff x hx y).mpr hz)
    exact (hf₁.eval_eq_iff x hx y).mp hy

/-- Sharp propositional-replacement version of set-theoretic choice: given `IsOrderedPairOp pair`
and `HasPropSigmaReplacement ℳ`, any dependent choice operation
`p : ∀ x : ℳ, x ∈ a → Σ y : ℳ, PLift (y ∈ b) × P x y` is represented by a set-theoretic function
`f : ℳ` from `a` to `b` whose values match `(p x hx).1` and satisfy `P`. -/
theorem ac_from_propSigmaReplacement {ℳ : Type u} [Membership ℳ ℳ] {pair : ℳ → ℳ → ℳ}
    (hpair : IsOrderedPairOp pair) (hrep : HasPropSigmaReplacement ℳ)
    {P : ℳ → ℳ → Type v} (a b : ℳ)
    (p : ∀ x : ℳ, x ∈ a → Σ y : ℳ, PLift (y ∈ b) × P x y) :
    ∃ (f : ℳ) (hf : IsSetFunction pair a b f),
      (∀ (x : ℳ) (hx : x ∈ a), hf.eval x hx = (p x hx).1) ∧
      Nonempty (∀ (x : ℳ) (hx : x ∈ a), P x (hf.eval x hx)) ∧
      Nonempty (∀ x y : ℳ, pair x y ∈ f → P x y) := by
  let P' : ℳ → ℳ → Type u := fun x z ↦
    Σ q : ULift.{u} (PLift (x ∈ a)), ULift.{u} (PLift (z = pair x (p x q.down.down).1))
  have hSubP' : ∀ x z : ℳ, Subsingleton (P' x z) := fun _ _ ↦
    ⟨fun ⟨⟨⟨_⟩⟩, ⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩, ⟨⟨_⟩⟩⟩ ↦ rfl⟩
  obtain ⟨sr⟩ := @hrep P' hSubP' a
  let ⟨f, hfwd, ⟨hbwd⟩⟩ := sr.apply fun x hx ↦
    ⟨pair x (p x hx).1, ⟨⟨⟨hx⟩⟩, ⟨⟨rfl⟩⟩⟩, ⟨fun z' ⟨⟨⟨_⟩⟩, ⟨⟨hz'⟩⟩⟩ ↦ hz'⟩⟩
  have hf : IsSetFunction pair a b f := by
    refine ⟨fun z hz ↦ ?_, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, hxy⟩ ↦ ?_⟩,
      fun x y₁ y₂ h₁ h₂ ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨x, _, ⟨⟨⟨hx⟩⟩, ⟨⟨rfl⟩⟩⟩⟩ := hfwd z hz
      exact ⟨x, (p x hx).1, rfl⟩
    · exact ⟨(p x hx).1, hbwd x (pair x (p x hx).1) hx ⟨⟨⟨hx⟩⟩, ⟨⟨rfl⟩⟩⟩⟩
    · obtain ⟨x', _, ⟨⟨⟨hx'⟩⟩, ⟨⟨heq⟩⟩⟩⟩ := hfwd (pair x y) hxy
      obtain ⟨rfl, _⟩ := hpair.eq_of_pair_eq heq
      exact hx'
    · obtain ⟨x₁, _, ⟨⟨⟨hx₁⟩⟩, ⟨⟨heq₁⟩⟩⟩⟩ := hfwd (pair x y₁) h₁
      obtain ⟨x₂, _, ⟨⟨⟨hx₂⟩⟩, ⟨⟨heq₂⟩⟩⟩⟩ := hfwd (pair x y₂) h₂
      obtain ⟨rfl, rfl⟩ := hpair.eq_of_pair_eq heq₁
      obtain ⟨hxeq, rfl⟩ := hpair.eq_of_pair_eq heq₂
      subst hxeq
      rfl
    · obtain ⟨x', _, ⟨⟨⟨hx'⟩⟩, ⟨⟨heq⟩⟩⟩⟩ := hfwd (pair x y) hxy
      obtain ⟨rfl, rfl⟩ := hpair.eq_of_pair_eq heq
      exact (p x hx').2.1.down
  have heval : ∀ (x : ℳ) (hx : x ∈ a), hf.eval x hx = (p x hx).1 := fun x hx ↦
    (hf.eval_eq_iff x hx (p x hx).1).mpr (hbwd x (pair x (p x hx).1) hx ⟨⟨⟨hx⟩⟩, ⟨⟨rfl⟩⟩⟩)
  refine ⟨f, hf, heval, ⟨fun x hx ↦ (heval x hx).symm ▸ (p x hx).2.2⟩, ⟨fun x y hxy ↦ ?_⟩⟩
  obtain ⟨x', _, ⟨⟨⟨hx'⟩⟩, ⟨⟨heq⟩⟩⟩⟩ := hfwd (pair x y) hxy
  obtain ⟨rfl, rfl⟩ := hpair.eq_of_pair_eq heq
  exact (p x hx').2.2

/-- If an `∈`-structure `(ℳ, ∈)` satisfies extensionality, `σ`-replacement, and has an ordered
pairing operation `pair`, then any dependent witness family
`p : ∀ x : ℳ, x ∈ a → Σ y : ℳ, PLift (y ∈ b) × P x y` is realized by a set-theoretic function
`f : ℳ` from `a` to `b` satisfying `∀ (x : ℳ) (hx : x ∈ a), P x (hf.eval x hx)` (uniquely
determined among set-theoretic functions realizing `x ↦ (p x hx).1`). -/
theorem ac_from_sigmaReplacement {ℳ : Type u} [Membership ℳ ℳ] {pair : ℳ → ℳ → ℳ}
    (hext : IsExtensionalMem ℳ) (hpair : IsOrderedPairOp pair) (hrep : HasSigmaReplacement ℳ)
    {P : ℳ → ℳ → Type v} (a b : ℳ)
    (p : ∀ x : ℳ, x ∈ a → Σ y : ℳ, PLift (y ∈ b) × P x y) :
    ∃ (f : ℳ) (hf : IsSetFunction pair a b f),
      Nonempty (∀ (x : ℳ) (hx : x ∈ a), P x (hf.eval x hx)) ∧
      Nonempty (∀ x y : ℳ, pair x y ∈ f → P x y) ∧
      (∀ (g : ℳ) (hg : IsSetFunction pair a b g),
        (∀ (x : ℳ) (hx : x ∈ a), hg.eval x hx = (p x hx).1) → g = f) := by
  obtain ⟨f, hf, heval, hP, hPpair⟩ := ac_from_propSigmaReplacement hpair hrep.toProp a b p
  refine ⟨f, hf, hP, hPpair, fun g hg hgeval ↦ ?_⟩
  exact IsSetFunction.ext hext hg hf fun x hx ↦ (hgeval x hx).trans (heval x hx).symm

/-- Relational replacement schema on an `∈`-structure `(ℳ, ∈)` for `Prop`-valued relations. -/
def HasRelationalReplacement (ℳ : Type u) [Membership ℳ ℳ] : Prop :=
  ∀ (a : ℳ) (Q : ℳ → ℳ → Prop),
    (∀ x : ℳ, x ∈ a → ∃! y : ℳ, Q x y) →
      ∃ b : ℳ, ∀ y : ℳ, y ∈ b ↔ ∃ x : ℳ, x ∈ a ∧ Q x y

/-- Logical characterization of `HasRelationalReplacement`. -/
theorem hasRelationalReplacement_iff {ℳ : Type u} [Membership ℳ ℳ] :
    HasRelationalReplacement ℳ ↔
      ∀ (a : ℳ) (Q : ℳ → ℳ → Prop),
        (∀ x : ℳ, x ∈ a → ∃! y : ℳ, Q x y) →
          ∃ b : ℳ, ∀ y : ℳ, y ∈ b ↔ ∃ x : ℳ, x ∈ a ∧ Q x y := Iff.rfl

/-- In any `∈`-structure `(ℳ, ∈)`, relational replacement for `Prop`-valued relations constructively
entails balanced strong collection (`Σ` in the hypothesis and forward witness, mere existence in
the backward bound). -/
theorem balancedCollection_of_relationalReplacement {ℳ : Type u} [Membership ℳ ℳ]
    (hrep : HasRelationalReplacement ℳ) (a : ℳ) (P : ℳ → ℳ → Type v)
    (h : ∀ x : ℳ, x ∈ a → Σ y : ℳ, P x y) :
    ∃ b : ℳ,
      Nonempty (∀ x : ℳ, x ∈ a → Σ y : ℳ, PLift (y ∈ b) × P x y) ∧
        (∀ y : ℳ, y ∈ b → ∃ x : ℳ, x ∈ a ∧ Nonempty (P x y)) := by
  let Q : ℳ → ℳ → Prop := fun x y ↦ ∃ hx : x ∈ a, y = (h x hx).1
  obtain ⟨b, hb⟩ := hrep a Q fun x hx ↦
    ⟨(h x hx).1, ⟨hx, rfl⟩, fun _ ⟨_, hy⟩ ↦ hy⟩
  refine ⟨b, ⟨fun x hx ↦ ⟨(h x hx).1, ⟨(hb (h x hx).1).mpr ⟨x, hx, hx, rfl⟩⟩, (h x hx).2⟩⟩,
    fun y hy ↦ ?_⟩
  obtain ⟨x, hx, _, rfl⟩ := (hb y).mp hy
  exact ⟨x, hx, ⟨(h x hx).2⟩⟩

/-! ### 5. Joint intended-domain verification on `ZFSet.{u}` -/

/-- `ZFSet.{u}` is an extensional `∈`-structure. -/
theorem isExtensionalMem_zfset : IsExtensionalMem ZFSet.{u} :=
  fun _ _ h ↦ ZFSet.ext h

/-- `ZFSet.{u}` is `(Type u, id)`-like: every element collection `ElemSub ZFSet.{u} a` is
essentially `Type u`-small. -/
theorem isULike_type_zfset : IsULike (Type u) (id : Type u → Type u) ZFSet.{u} := fun a ↦
  ⟨Shrink.{u} a,
    ⟨(equivShrink a).symm.trans
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }⟩⟩

/-- Kuratowski pairing `ZFSet.pair` is an ordered pairing operation on `ZFSet.{u}`. -/
theorem isOrderedPairOp_zfset_pair : IsOrderedPairOp (@ZFSet.pair.{u}) :=
  ZFSet.pair_injective

/-- `ZFSet.{u}` satisfies `HasRelationalReplacement`. -/
theorem hasRelationalReplacement_zfset : HasRelationalReplacement ZFSet.{u} := by
  intro a Q hQ
  refine ⟨ZFSet.range (fun x : a ↦ (hQ x.1 x.2).exists.choose), fun y ↦ ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, (hQ x.1 x.2).exists.choose_spec⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, ((hQ x hx).unique ((hQ x hx).exists.choose_spec) hxy)⟩

/-- Under standard Lean axioms (`Classical.choice`), `ZFSet.{u}` satisfies
`HasSigmaReplacement`. -/
theorem hasSigmaReplacement_zfset : HasSigmaReplacement ZFSet.{u} := by
  intro P m
  classical
  refine ⟨SigmaReplacementFor.mk fun h ↦ ?_⟩
  refine ⟨ZFSet.range (fun x : m ↦ (h x.1 x.2).1), ⟨fun y hy ↦ ?_, ⟨fun x y hxm hP ↦ ?_⟩⟩⟩
  · have hex : ∃ x : m, (h x.1 x.2).1 = y := ZFSet.mem_range.mp hy
    let x := Classical.choose hex
    have hx : (h x.1 x.2).1 = y := Classical.choose_spec hex
    exact ⟨x.1, ⟨x.2⟩, hx ▸ (h x.1 x.2).2.1⟩
  · rw [ZFSet.mem_range]
    exact ⟨⟨x, hxm⟩, ((h x hxm).2.2.down y hP).symm⟩

/-- Joint specialization of `ac_from_sigmaReplacement` to `(ZFSet.{u}, ∈, ZFSet.pair)`, witnessing
simultaneous inhabitation of all hypotheses on a genuine non-degenerate set-theoretic universe. -/
theorem zfset_setFunction_choice {P : ZFSet.{u} → ZFSet.{u} → Type v} (a b : ZFSet.{u})
    (p : ∀ x : ZFSet.{u}, x ∈ a → Σ y : ZFSet.{u}, PLift (y ∈ b) × P x y) :
    ∃ (f : ZFSet.{u}) (hf : IsSetFunction ZFSet.pair a b f),
      Nonempty (∀ (x : ZFSet.{u}) (hx : x ∈ a), P x (hf.eval x hx)) ∧
      Nonempty (∀ x y : ZFSet.{u}, ZFSet.pair x y ∈ f → P x y) := by
  obtain ⟨f, hf, hP, hPpair, _⟩ :=
    ac_from_sigmaReplacement isExtensionalMem_zfset isOrderedPairOp_zfset_pair
      hasSigmaReplacement_zfset a b p
  exact ⟨f, hf, hP, hPpair⟩

end Papers.arxiv_1612_05468

end
