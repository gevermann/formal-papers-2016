# From Multisets to Sets in Homotopy Type Theory (`arXiv:1612.05468v1`)

Lean 4 formalization of Håkon Robbestad Gylterud's construction of the cumulative hierarchy of
iterative sets as the hereditarily set-like subtype of iterative `W`-multisets, verifying Myhill's
Constructive Set Theory, strong and subset collection principles, and the equivalence with the
Chapter 10 higher-inductive cumulative hierarchy of *Homotopy Type Theory*.

## Formalization Notes

The notes below record three statement discrepancies in the compiled LaTeX source of Håkon Robbestad
Gylterud, *"From Multisets to Sets in Homotopy Type Theory"*, `arXiv:1612.05468v1` (submitted
2016-12-16; entry point `sets.tex`). In each case, a membership bound present in the surrounding
exposition and used in the author's proof was omitted from the displayed statement. Each item below
cites the exact compiled source location in `arXiv:1612.05468v1`, provides a compiling
counterexample on genuine iterative sets `IterSet U T` satisfying every standing universe assumption
(`[IsTypeUniverse U T]`), and states the repaired theorem proved in Lean.

---

### 1. Omitted Domain Bound `w ∈ a` in Functional Replacement (Section 6.5, Proposition 6:10)

- **Compiled source location (`arXiv:1612.05468v1`)**:
  `iterative-sets/myhill.tex`, lines 142–148 (Proposition 6:10 in `sets.tex`).
- **Source statement**:
  > *"For any `a : V` and `F : V → V`, there is `y : V` such that for any `z : V` we have
  > `z ∈ b ↔ ∃(w : V) z = F w`."*
- **Note**:
  In addition to the bound-variable typo `y : V` for `b : V`, the right-hand side `∃(w : V) z = F w`
  omits the domain membership condition `w ∈ a`. Without `w ∈ a`, taking `a = ∅` and `F = id` asserts
  the existence of a universal iterative set `b : V` satisfying `∀ z : V, z ∈ b`; instantiating at
  `z = b` yields `b ∈ b`, contradicting `∈`-induction (`IterSet.mem_irrefl`). The author's proof on
  lines 147–148 (`b = image (F ∘ f)` for `a ≡ sup ā f`) constructs the image `{F w | w ∈ a}`, which
  satisfies `z ∈ b ↔ ∃(w : V), w ∈ a ∧ z = F w`.
- **Lean counterexample & amended theorem** (`Papers/arxiv_1612_05468/MyhillCore.lean`):
  - Disproof of the literal unbounded statement on every Tarski universe `[IsTypeUniverse U T]`:
    `Papers.arxiv_1612_05468.not_unbounded_funReplacement`.
  - Sharp repaired construction and theorem: `Papers.arxiv_1612_05468.funReplacementSet`,
    `Papers.arxiv_1612_05468.mem_funReplacementSet_iff`, and
    `Papers.arxiv_1612_05468.funReplacement`.

---

### 2. Omitted Codomain Bound `y ∈ b` in Balanced Subset Collection (Section 7.2, Proposition 7:5)

- **Compiled source location (`arXiv:1612.05468v1`)**:
  `iterative-sets/collection.tex`, lines 144–163 (Proposition 7:5 in `sets.tex`).
- **Source statement**:
  > *"For every predicate `P : V → V → V → Type` and every `a,b : V` there is `c : V` such that for
  > all `u : V` if `∏_{x : V} (x ∈ a) → ∑_{y : V} P u x y` then there is `d ∈ c` such that
  > 1. `∏_{x : V} (x ∈ a) → ∑_{y : V} y ∈ d ∧ (P u x y)`
  > 2. `∏_{y : V} (y ∈ d) → ∃(x : V) x ∈ a ∧ (P u x y)`."*
- **Note**:
  Fourteen lines earlier (`collection.tex`, line 134), the subset-collection schema is introduced as
  `∀ a, b ∃ c ∀ u (∀ x ∈ a → ∃ y ∈ b ∧ P u x y) → ...`, and the author's proof (`collection.tex`,
  lines 159–163) constructs `c := image γ` over the function space `ā → b̄` via `f ↦ image (b̃ ∘ f)`.
  In Proposition 7:5 itself (line 148), the codomain restriction `y ∈ b` was omitted from the
  antecedent `∏_{x : V} (x ∈ a) → ∑_{y : V} P u x y` (leaving `b` unreferenced). Without `y ∈ b`,
  choosing `a = {∅}`, `b = ∅`, and `P u x y := (y = u)` satisfies the antecedent for every `u : V`
  (via `y := u`), forcing a witness `d ∈ c` with `u ∈ d` and `∀ y ∈ d, y = u`, hence `d = {u}` by
  extensionality. Thus `{u} ∈ c` for all `u : V`, so every `u : V` belongs to the union `∪ c`
  (Proposition 6:7), giving `(∪ c) ∈ (∪ c)` and contradicting `IterSet.mem_irrefl`.
- **Lean counterexample & amended theorem** (`Papers/arxiv_1612_05468/Collection.lean`):
  - Disproof of the literal unbounded statement on every `[IsTypeUniverse U T]`:
    `Papers.arxiv_1612_05468.not_unbounded_subsetCollection_strong`.
  - Sharp repaired construction and theorems restoring `y ∈ b`:
    `Papers.arxiv_1612_05468.subsetCollectionSet`,
    `Papers.arxiv_1612_05468.balancedSubsetCollectionSigma`, and
    `Papers.arxiv_1612_05468.balancedSubsetCollection`.

---

### 3. Omitted Codomain Bound `y ∈ b` in Weak Subset Collection (Section 7.2.1, Proposition 7:7)

- **Compiled source location (`arXiv:1612.05468v1`)**:
  `iterative-sets/collection.tex`, lines 179–196 (Proposition 7:7 in `sets.tex`).
- **Source statement**:
  > *"For every predicate `P : V → V → V → Type` and every `a,b : V`, there merely exists a `c : V`
  > such that for every `u : V`, if `∏_{x : V} (x ∈ a) → ∑_{y : V} P u x y` then there merely exists
  > `d ∈ c` such that
  > 1. `∏_{x : V} (x ∈ a) → ∃(y : V) y ∈ d ∧ (P u x y)`
  > 2. `∏_{y : V} (y ∈ d) → ∃(x : V) x ∈ a ∧ (P u x y)`."*
- **Note**:
  As in Proposition 7:5, line 183 omits `y ∈ b` from the antecedent (and leaves the Subset
  Collection Principle for `U` from Definition 7:6 implicit in the standalone sentence, although
  stated in lines 167–170 and invoked in the proof on lines 194–196; it also writes `∑_{y : V}`
  whereas the weak-quantifier proof from Definition 7:6 applies to the weaker truncated hypothesis
  `∃(y : V), y ∈ b ∧ P u x y`). Even with mere existence of `c` and `d ∈ c`, the same choice
  `a = {∅}`, `b = ∅`, and `P u x y := (y = u)` forces `(∪ c) ∈ (∪ c)` and is refuted on `IterSet U T`.
- **Lean counterexample & amended theorems** (`Papers/arxiv_1612_05468/Collection.lean`):
  - Disproof of the literal unbounded statement on every `[IsTypeUniverse U T]`:
    `Papers.arxiv_1612_05468.not_unbounded_subsetCollection_weak`.
  - Sharp amended theorems restoring `y ∈ b` (under `UniverseSubsetCollectionPrinciple U T`, proved
    for both the weak truncated hypothesis `∃ y ∈ b` and the `Σ` hypothesis):
    `Papers.arxiv_1612_05468.weakSubsetCollection_of_universeSubsetCollectionPrinciple` and
    `Papers.arxiv_1612_05468.sigmaHypSubsetCollection_of_universeSubsetCollectionPrinciple`.

---

### Minor Typographical Conventions Handled Quietly

Routine bound-variable and embedding-coercion typos in `arXiv:1612.05468v1` whose intended reading
is unambiguous from type-checking and the accompanying proofs are resolved directly without separate
formalization notes: `f a` for `f i` in Definition 4:2 (`model.tex:37`), `z ∈_M y ≃ z ∈_M y` for
`z ∈_M x ≃ z ∈_M y` in Theorem 5:1 (`lemmas.tex:12`, cf. `myhill.tex:23`), `y ∈ B` for `y ∈ b` and
domain restriction `hx : x ∈ a` when evaluating the set-theoretic function `f` in Proposition 3:8
(`id-models.tex:141, 145`), `P x y` for `P x (β y)` in Definition 7:3 (`collection.tex:98`), and
explicit indexing of the `T c`-parametrized family `(s, α)` in Definition 7:6 (`collection.tex:177`,
following Aczel–Gambino 2006).

## Source & Attribution

- **Title**: *From Multisets to Sets in Homotopy Type Theory* (listed as *"From Multisets to Sets in
  Hotmotopy Type Theory"* in the `arXiv:1612.05468v1` metadata record)
- **Author**: Håkon Robbestad Gylterud
- **Copyright**: Copyright © 2016 Håkon Robbestad Gylterud, retained under the source license below
- **Source**: <https://arxiv.org/abs/1612.05468> — formalized from compiled LaTeX entry point
  `sets.tex` of `arXiv:1612.05468v1` (submitted 2016-12-16; published
  version DOI: `10.1017/jsl.2017.84`, *The Journal of Symbolic Logic* 83(3), 1132–1146, 2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any
  kind, as set forth in Section 5 of `CC BY 4.0`
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: All Lean 4 modules (`Papers/arxiv_1612_05468/*.lean`) and
  companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:1612.05468v1`, translating the mathematical definitions, statements, and proofs into
  Lean 4. No endorsement by or affiliation with Håkon Robbestad Gylterud or the original publisher is
  implied.

## Mathematical Scope

All declarations in `Papers.arxiv_1612_05468` and its reusable `W`-type foundation
`PaperLib.Data.W` are proved in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms, zero `megatheorem`s, and zero open-conjecture hypotheses.

### Realizing HoTT `1`-Types and `0`-Types in Lean 4

In Gylterud's homotopy-type-theoretic setting, a univalent universe `(U, T)` of mere sets is a
`1`-type whose identity type `a =_U b` is equivalent to `T a ≃ T b`; consequently, the ambient type
of iterative multisets `M = W_U T` is a `1`-type (for instance, `{∅, ∅}` has two self-identities),
whereas the subtype `V = Σ_{x : M} itset(x)` of hereditarily set-like multisets is a `0`-type (mere
set). Because Lean 4's built-in `Eq` satisfies uniqueness of identity proofs (`Subsingleton
(x = y)`), we model this hierarchy without loss of homotopical multiplicity via the
Hofmann–Streicher groupoid interpretation of `W`-types (`PaperLib.Data.W`):

1. **Tree isomorphism groupoid (`PaperLib.Data.W`)**: For any branching family `β : α → Type v`,
   `PaperLib.WType.Iso x y` forms a genuine groupoid on `WType β` whose natural transformations on
   child-occurrence presheaves `PaperLib.WType.ChildOcc` satisfy the Groupoid Yoneda / multiset
   extensionality equivalence `PaperLib.WType.isoEquivNaturalChildOcc` (together with an explicit
   `6 ≠ 720` counterexample on `{{∅, ∅, ∅}}` showing why path-naturality is indispensable on
   non-set-like multisets in UIP type theory).
2. **Iterative multisets (`IterMultiset U T`) and iterative sets (`IterSet U T`)**: Quotienting
   `WType T` by `Nonempty (PaperLib.WType.Iso x y)` produces the unordered multiset carrier
   `Papers.arxiv_1612_05468.IterMultiset U T` (`M`), retaining the `Type`-valued path space
   `MultisetEq` (`=_M`) and multiplicity-sensitive occurrence family `MultisetMem` (`∈_M`, e.g.
   `MultisetMem {∅, ∅} {{∅, ∅}} ≃ Bool`). Restricting to hereditarily extensional multisets
   (`IsIterSet` / `IterSetWitness`) yields `Papers.arxiv_1612_05468.IterSet U T` (`V := {x :
   IterMultiset U T // IsIterSet x}`), on which `MultisetEq` and `MultisetMem` are `Subsingleton`s,
   `π₀` is literal `Subtype.val`, and set equality is literal Lean propositional equality `=`.
3. **Instantiated Tarski universes**: `Papers.arxiv_1612_05468.IsTypeUniverse U T` is instantiated on
   both the standard universe `(Type u, id)` (equipped with `HasNatCode` for `ω`, and proved
   relationally isomorphic to Mathlib's cumulative hierarchy `(ZFSet.{u}, ∈)` via
   `Papers.arxiv_1612_05468.iterSetTypeRelIsoZFSet`) and the hereditarily finite universe `(ℕ, Fin)`
   (`V_ω`, where `¬ Nonempty (HasNatCode ℕ Fin)`). Conditional results in Section 7.1.2 and
   Section 7.2.1 assuming `UniverseCollectionPrinciple U T` or
   `UniverseSubsetCollectionPrinciple U T` are proved from those explicit principles without extra
   choice steps, alongside inhabitation theorems showing that every `[IsTypeUniverse U T]` satisfies
   both principles under standard Lean axioms.

## Section-to-Module Mapping

| Paper section (`sets.tex`) | Module | Key formalized contents |
|:--- |:--- |:--- |
| Reusable `W`-tree foundations | `PaperLib/Data/W/{Basic,Iso,Bisim}.lean` | `PaperLib.WType.head`/`child`, unconditional `WellFounded`, isomorphism groupoid `PaperLib.WType.Iso`, `PaperLib.WType.ChildOcc`, Groupoid Yoneda (`isoEquivNaturalChildOcc`) & `6 ≠ 720` sharpness, `PaperLib.WType.IsExtensional`, `PaperLib.WType.Bisim`, and `quotientBisimEquivZFSet` |
| §1.3 Notation & §2 Types and propositions (`introduction.tex`, `types.tex`) | `Papers/arxiv_1612_05468/Types.lean` | Constructive `Quot`-based `MereTrunc`, `MereExists`, and `MereOr` with computational eliminators; `sigmaEquivMereExists`, `sumEquivMereOr`; `IsTypeUniverse U T`, `HasNatCode`, `IsEssentiallySmall`, `IsLocallySmall`; `(Type u, id)` and `(ℕ, Fin)` instances |
| §3 Models where equality is identity (`id-models.tex`) | `Papers/arxiv_1612_05468/IdModels.lean` | `MemStructure`, `ElemSub` (`E a`), `IsULike`, `IsExtensionalMem`; well-scoped first-order syntax `SetFormula` & `PredSetFormula` with `sigmaInterp` (`σ`) and `tauInterp` (`τ`); Example 3:6 (`unionFormula` on `ZFSet`); `SigmaReplacementFor`/`TauReplacementFor`; Proposition 3:8 (`ac_from_sigmaReplacement`) & Remark 7:2 |
| §4 Model of iterative sets & §5 Basic results (`model.tex`, `lemmas.tex`) | `Papers/arxiv_1612_05468/Model.lean` | `IterMultiset`, `MultisetEq`, `MultisetMem`, `{∅, ∅}` multiplicity benchmarks; `IterSetWitness`, `IsIterSet`, `IterSet`, `IterSet.sup`; Theorem 5:1 (`multisetExtensionality`), Lemmas 5:2–5:5, `isLocallySmall_iterSet`, and Lemma 5:6 (`imageSet`, `imageSetElim`, `imageSet_ind`) |
| §6.1–§6.5 Myhill's CST (`myhill.tex`) | `Papers/arxiv_1612_05468/MyhillCore.lean` | 4-step extensionality equivalence (`eqEquivForallMemIff`); `emptySet`; quotient-free `sepByCode` & `separation` (Prop. 6:2); `Sort*`-polymorphic `memInduction` (Prop. 6:3); `upair` (Prop. 6:5), `sUnionSet` (Prop. 6:7), Wiener `opair`; `natIterSet` & `omegaSet`; `replacement` (Prop. 6:9) & `funReplacement` (Prop. 6:10 + disproof of unbounded literal form) |
| §6.6 Exponentials (`myhill.tex`) | `Papers/arxiv_1612_05468/Exponentials.lean` | `MultisetOperation`, `IterSetFun`, Lemma 6:11 (`nonempty_multisetOperation_iff_iterSetFun` & `multisetOperationEquivIterSetFun`), `multisetExp`, Lemma 6:12 (`isIterSet_multisetExp`), `expSet` & Proposition 6:13 (`exponentiation`), `elemSubExpSetEquivFun`, and `|2^2| = 4` benchmark |
| §7 Collection axioms (`collection.tex`) | `Papers/arxiv_1612_05468/Collection.lean` | Proposition 7:1 (`balancedStrongCollectionSigma`); Definition 7:3 (`UniverseCollectionPrinciple`) & Proposition 7:4; disproofs and sharp `y ∈ b` repairs of Propositions 7:5 & 7:7 (`balancedSubsetCollectionSigma`, `weakSubsetCollection_of_universeSubsetCollectionPrinciple`); `iterSet_setFunction_choice` |
| §8 Equivalence with the HIT formulation (`hit.tex`) | `Papers/arxiv_1612_05468/HitEquivalence.lean` | `MultisetBisim` (Def. 8:1), `iterativeImage` (Def. 8:2), Lemmas 8:3 & 8:4, Proposition 8:5 (`iterSetEquivQuotientBisim : IterSet U T ≃ Quotient (multisetBisimSetoid U T)`), relational isomorphism `iterSetTypeRelIsoZFSet` with `ZFSet.{u}`, and countable/hereditarily-finite `IterSet ℕ Fin` embedding |
