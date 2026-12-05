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
public import Papers.arxiv_1612_05468.MyhillCore

/-!
# Collection Axioms for Iterative Sets

This module formalizes Section 7 (`iterative-sets/collection.tex`, lines 1–197) of
Håkon Robbestad Gylterud's *From Multisets to Sets in Homotopy Type Theory*
(`arXiv:1612.05468v1`), together with the specialization of Section 3's choice-from-replacement
theorem (`ac_from_sigmaReplacement`) to `(IterSet U T, ∈, opair)`:

1. **Strong collection with mixed quantifiers**: explicit image construction
   `balancedCollectionSet` proving balanced strong collection (`balancedStrongCollectionSigma`,
   `balancedStrongCollection`), plus its derivation from relational replacement
   (`balancedStrongCollection_via_replacement`).
2. **Universe collection principle and weak strong collection**: the universe-level axiom
   `UniverseCollectionPrinciple`, constructive derivation of truncated strong collection on
   `IterSet U T` (`weakStrongCollection_of_universeCollectionPrinciple`,
   `weakStrongCollection_mereExists_of_universeCollectionPrinciple`), and inhabitation
   `universeCollectionPrinciple_of_isTypeUniverse` over every Tarski universe under standard Lean
   axioms.
3. **Subset collection**: refutations `not_unbounded_subsetCollection_weak` and
   `not_unbounded_subsetCollection_strong` of the unedited formulas omitting `y ∈ b`, the
   exponential-image set `subsetCollectionSet` proving the repaired `Σ`-hypothesis subset
   collection (`balancedSubsetCollectionSigma`, `balancedSubsetCollection`), the universe-level
   principle `UniverseSubsetCollectionPrinciple`, derivation of weak-quantifier subset collection
   (`weakSubsetCollection_of_universeSubsetCollectionPrinciple`,
   `sigmaHypSubsetCollection_of_universeSubsetCollectionPrinciple`), and inhabitation
   `universeSubsetCollectionPrinciple_of_isTypeUniverse`.
4. **Classical `σ`-replacement and set-function choice on `IterSet U T`**: verification of
   `hasSigmaReplacement_iterSet` and instantiation of Proposition 3:8
   (`iterSet_setFunction_choice`) on `(IterSet U T, ∈, opair)`.

## Main declarations

* `Papers.arxiv_1612_05468.balancedCollectionSet`,
  `Papers.arxiv_1612_05468.balancedStrongCollectionSigma`,
  `Papers.arxiv_1612_05468.balancedStrongCollection`,
  `Papers.arxiv_1612_05468.balancedStrongCollection_via_replacement`.
* `Papers.arxiv_1612_05468.UniverseCollectionPrinciple`,
  `Papers.arxiv_1612_05468.weakStrongCollection_of_universeCollectionPrinciple`,
  `Papers.arxiv_1612_05468.weakStrongCollection_mereExists_of_universeCollectionPrinciple`,
  `Papers.arxiv_1612_05468.universeCollectionPrinciple_of_isTypeUniverse`.
* `Papers.arxiv_1612_05468.not_unbounded_subsetCollection_weak`,
  `Papers.arxiv_1612_05468.not_unbounded_subsetCollection_strong`,
  `Papers.arxiv_1612_05468.subsetCollectionSet`,
  `Papers.arxiv_1612_05468.balancedSubsetCollectionSigma`,
  `Papers.arxiv_1612_05468.balancedSubsetCollection`.
* `Papers.arxiv_1612_05468.UniverseSubsetCollectionPrinciple`,
  `Papers.arxiv_1612_05468.weakSubsetCollection_of_universeSubsetCollectionPrinciple`,
  `Papers.arxiv_1612_05468.sigmaHypSubsetCollection_of_universeSubsetCollectionPrinciple`,
  `Papers.arxiv_1612_05468.universeSubsetCollectionPrinciple_of_isTypeUniverse`.
* `Papers.arxiv_1612_05468.hasSigmaReplacement_iterSet`,
  `Papers.arxiv_1612_05468.iterSet_setFunction_choice`.

## Source correspondence

* Subsection 7.1.1 (`iterative-sets/collection.tex`, lines 48–82): `balancedCollectionSet`,
  `balancedStrongCollectionSigma`, `balancedStrongCollection`,
  `balancedStrongCollection_via_replacement`.
* Subsection 7.1.2 (`iterative-sets/collection.tex`, lines 83–121): `UniverseCollectionPrinciple`,
  `weakStrongCollection_of_universeCollectionPrinciple`,
  `weakStrongCollection_mereExists_of_universeCollectionPrinciple`,
  `universeCollectionPrinciple_of_isTypeUniverse`.
* Subsection 7.2 (`iterative-sets/collection.tex`, lines 122–197):
  `not_unbounded_subsetCollection_weak`, `not_unbounded_subsetCollection_strong`,
  `subsetCollectionSet`, `balancedSubsetCollectionSigma`, `balancedSubsetCollection`,
  `UniverseSubsetCollectionPrinciple`,
  `weakSubsetCollection_of_universeSubsetCollectionPrinciple`,
  `sigmaHypSubsetCollection_of_universeSubsetCollectionPrinciple`,
  `universeSubsetCollectionPrinciple_of_isTypeUniverse`.
* Section 3.3 connection (`iterative-sets/id-models.tex`, lines 128–169):
  `hasSigmaReplacement_iterSet`, `iterSet_setFunction_choice`.

## Formalization notes

* Statement discrepancies in `arXiv:1612.05468v1`, Subsection 7.2 (`iterative-sets/collection.tex`,
  lines 144–163, Proposition 7:5, and lines 179–196, Proposition 7:7): while the motivating
  subset-collection formula on line 134 includes the codomain bound `y ∈ b` in
  `∀ x ∈ a → ∃ y ∈ b ∧ P u x y` (and the proof on lines 159–162 builds `c` from functions
  `ā → b̄` into `b`), both displayed propositions write `∏_{x : V} (x ∈ a) → ∑_{y : V} P u x y`
  without restricting `y ∈ b`. Without `y ∈ b`, taking `a = {∅}`, `b = ∅`, and `P u _ y := (y = u)`
  forces every `u : V` to lie in `∪ c` (since `d ∈ c` contains `u`), contradicting
  `IterSet.mem_irrefl (sUnionSet c)` (`not_unbounded_subsetCollection_weak` and
  `not_unbounded_subsetCollection_strong`). Restoring `y ∈ b` yields the provable statements
  `balancedSubsetCollectionSigma`, `balancedSubsetCollection`,
  `weakSubsetCollection_of_universeSubsetCollectionPrinciple`, and
  `sigmaHypSubsetCollection_of_universeSubsetCollectionPrinciple`.
* Minor typographical slips in Definitions 7:3 and 7:6 (`iterative-sets/collection.tex`, lines
  97–98 and 176–177): line 97 writes `T A` for `T a` and line 98 writes `P x y` for `P x (β y)`
  where `P : T a → B → Type` and `y : T r`; similarly line 177 writes `P x y` for `P x (α y)`
  alongside an implicit decoding family and map `α` from the `T c`-indexed family into `T b`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_1612_05468

/-! ### 1. Subsection 7.1.1 — Balanced Strong Collection -/

/-- Image iterative set collecting the witness values `(h (a.elemEmb i) _).1` of a `Σ`-valued
proof operation `h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P x y`. -/
noncomputable def balancedCollectionSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {P : IterSet U T → IterSet U T → Type w} (a : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P x y) : IterSet U T :=
  imageSet a.indexCode fun i ↦
    (h (a.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩)).1

/-- Definitional unfolding of `balancedCollectionSet`. -/
theorem balancedCollectionSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {P : IterSet U T → IterSet U T → Type w} (a : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P x y) :
    balancedCollectionSet a h =
      imageSet a.indexCode fun i ↦
        (h (a.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩)).1 := rfl

@[simp, grind =]
theorem mem_balancedCollectionSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {P : IterSet U T → IterSet U T → Type w} {a : IterSet U T}
    {h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P x y} {y : IterSet U T} :
    y ∈ balancedCollectionSet a h ↔
      ∃ (x : IterSet U T) (hx : x ∈ a), (h x hx).1 = y := by
  rw [balancedCollectionSet_def, mem_imageSet_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨a.elemEmb i, (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hx
    exact ⟨i, rfl⟩

/-- Every witness value `(h x hx).1` belongs to `balancedCollectionSet a h`. -/
theorem mem_balancedCollectionSet_self {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {P : IterSet U T → IterSet U T → Type w} (a : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P x y)
    {x : IterSet U T} (hx : x ∈ a) :
    (h x hx).1 ∈ balancedCollectionSet a h :=
  mem_balancedCollectionSet_iff.mpr ⟨x, hx, rfl⟩

/-- `Type`-level balanced strong collection: from `h : ∀ x ∈ a, Σ y, P x y`,
`balancedCollectionSet a h` provides `Σ`-witnesses forward and `MereExists` witnesses backward. -/
noncomputable def balancedStrongCollectionSigma {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → IterSet U T → Type w) (a : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P x y) :
    Σ b : IterSet U T,
      (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ b) × P x y) ×
        (∀ y : IterSet U T, y ∈ b → MereExists (fun x : IterSet U T ↦ PLift (x ∈ a) × P x y)) :=
  ⟨balancedCollectionSet a h,
    fun x hx ↦ ⟨(h x hx).1, ⟨mem_balancedCollectionSet_self a h hx⟩, (h x hx).2⟩,
    fun _ hy ↦
      MereExists.ofExists <|
        let ⟨x, hx, heq⟩ := mem_balancedCollectionSet_iff.mp hy
        ⟨x, ⟨⟨hx⟩, heq ▸ (h x hx).2⟩⟩⟩

/-- `Prop`-existential form of balanced strong collection on `IterSet U T`. -/
theorem balancedStrongCollection {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → IterSet U T → Type w) (a : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P x y) :
    ∃ b : IterSet U T,
      Nonempty (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ b) × P x y) ∧
        (∀ y : IterSet U T, y ∈ b → ∃ x : IterSet U T, x ∈ a ∧ Nonempty (P x y)) := by
  let ⟨b, h₁, h₂⟩ := balancedStrongCollectionSigma P a h
  refine ⟨b, ⟨h₁⟩, fun y hy ↦ ?_⟩
  obtain ⟨x, ⟨⟨hx⟩, hp⟩⟩ := (h₂ y hy).exists
  exact ⟨x, hx, ⟨hp⟩⟩

/-- Balanced strong collection on `IterSet U T` deduced directly from relational replacement
(`hasRelationalReplacement_iterSet`) via `balancedCollection_of_relationalReplacement`. -/
theorem balancedStrongCollection_via_replacement {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] (P : IterSet U T → IterSet U T → Type w) (a : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P x y) :
    ∃ b : IterSet U T,
      Nonempty (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ b) × P x y) ∧
        (∀ y : IterSet U T, y ∈ b → ∃ x : IterSet U T, x ∈ a ∧ Nonempty (P x y)) :=
  balancedCollection_of_relationalReplacement hasRelationalReplacement_iterSet a P h

/-! ### 2. Subsection 7.1.2 — Universe Collection Principle and Weak Strong Collection -/

/-- Collection principle for a Tarski universe `(U, T)`: for every locally `(U, T)`-small type
`B : Type (max u v)`, code `a : U`, and relation `P : T a → B → Type (max u v)` satisfying
`∀ x : T a, ∃ y : B, Nonempty (P x y)`, there exist a code `r : U` and an embedding `β : T r ↪ B`
bounding `P` in both directions via `P x (β y)`. -/
def UniverseCollectionPrinciple (U : Type u) (T : U → Type v) : Prop :=
  ∀ ⦃B : Type (max u v)⦄, IsLocallySmall U T B →
    ∀ (a : U) (P : T a → B → Type (max u v)),
      (∀ x : T a, ∃ y : B, Nonempty (P x y)) →
      ∃ (r : U) (β : T r ↪ B),
        (∀ x : T a, ∃ y : T r, Nonempty (P x (β y))) ∧
        (∀ y : T r, ∃ x : T a, Nonempty (P x (β y)))

/-- Definitional unfolding of `UniverseCollectionPrinciple`. -/
theorem universeCollectionPrinciple_def (U : Type u) (T : U → Type v) :
    UniverseCollectionPrinciple U T =
      ∀ ⦃B : Type (max u v)⦄, IsLocallySmall U T B →
        ∀ (a : U) (P : T a → B → Type (max u v)),
          (∀ x : T a, ∃ y : B, Nonempty (P x y)) →
          ∃ (r : U) (β : T r ↪ B),
            (∀ x : T a, ∃ y : T r, Nonempty (P x (β y))) ∧
            (∀ y : T r, ∃ x : T a, Nonempty (P x (β y))) := rfl

/-- Logical characterization of `UniverseCollectionPrinciple`. -/
theorem universeCollectionPrinciple_iff {U : Type u} {T : U → Type v} :
    UniverseCollectionPrinciple U T ↔
      ∀ ⦃B : Type (max u v)⦄, IsLocallySmall U T B →
        ∀ (a : U) (P : T a → B → Type (max u v)),
          (∀ x : T a, ∃ y : B, Nonempty (P x y)) →
          ∃ (r : U) (β : T r ↪ B),
            (∀ x : T a, ∃ y : T r, Nonempty (P x (β y))) ∧
            (∀ y : T r, ∃ x : T a, Nonempty (P x (β y))) := Iff.rfl

/-- Characterization of `UniverseCollectionPrinciple` using `MereExists` in place of `∃`. -/
theorem universeCollectionPrinciple_iff_mereExists {U : Type u} {T : U → Type v} :
    UniverseCollectionPrinciple U T ↔
      ∀ ⦃B : Type (max u v)⦄, IsLocallySmall U T B →
        ∀ (a : U) (P : T a → B → Type (max u v)),
          (∀ x : T a, Nonempty (MereExists (fun y : B ↦ P x y))) →
          Nonempty (MereExists (fun r : U ↦
            MereExists (fun β : T r ↪ B ↦
              (∀ x : T a, MereExists (fun y : T r ↦ P x (β y))) ×
                (∀ y : T r, MereExists (fun x : T a ↦ P x (β y)))))) := by
  rw [universeCollectionPrinciple_iff]
  refine forall_congr' fun B ↦ imp_congr_right fun _ ↦ forall_congr' fun a ↦
    forall_congr' fun P ↦ imp_congr ?_ ?_
  · exact forall_congr' fun x ↦ MereExists.nonempty_iff.symm
  · simp only [MereExists.nonempty_iff, nonempty_prod, Classical.nonempty_pi]

/-- Weak-quantifier strong collection on `IterSet U T` deduced from
`UniverseCollectionPrinciple U T`. -/
theorem weakStrongCollection_of_universeCollectionPrinciple {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] (hU : UniverseCollectionPrinciple U T)
    (P : IterSet U T → IterSet U T → Type w) (a : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → ∃ y : IterSet U T, Nonempty (P x y)) :
    ∃ b : IterSet U T,
      (∀ x : IterSet U T, x ∈ a → ∃ y : IterSet U T, y ∈ b ∧ Nonempty (P x y)) ∧
        (∀ y : IterSet U T, y ∈ b → ∃ x : IterSet U T, x ∈ a ∧ Nonempty (P x y)) := by
  let P₀ : T a.indexCode → IterSet U T → Type (max u v) := fun i y ↦
    ULift.{max u v} (PLift (Nonempty (P (a.elemEmb i) y)))
  have hP₀ : ∀ i : T a.indexCode, ∃ y : IterSet U T, Nonempty (P₀ i y) := fun i ↦ by
    obtain ⟨y, hp⟩ := h (a.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩)
    exact ⟨y, ⟨⟨⟨hp⟩⟩⟩⟩
  obtain ⟨r, β, h₁, h₂⟩ := hU isLocallySmall_iterSet a.indexCode P₀ hP₀
  refine ⟨IterSet.sup r β, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hx
    obtain ⟨j, ⟨⟨⟨hp⟩⟩⟩⟩ := h₁ i
    exact ⟨β j, IterSet.mem_sup_self r β j, hp⟩
  · obtain ⟨j, rfl⟩ := IterSet.mem_sup_iff.mp hy
    obtain ⟨i, ⟨⟨⟨hp⟩⟩⟩⟩ := h₂ j
    exact ⟨a.elemEmb i, (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩, hp⟩

/-- `MereExists` formulation of weak-quantifier strong collection deduced from
`UniverseCollectionPrinciple U T`. -/
theorem weakStrongCollection_mereExists_of_universeCollectionPrinciple {U : Type u}
    {T : U → Type v} [IsTypeUniverse U T] (hU : UniverseCollectionPrinciple U T)
    (P : IterSet U T → IterSet U T → Type w) (a : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → Nonempty (MereExists (fun y : IterSet U T ↦ P x y))) :
    Nonempty (MereExists (fun b : IterSet U T ↦
      (∀ x : IterSet U T, x ∈ a →
        MereExists (fun y : IterSet U T ↦ PLift (y ∈ b) × P x y)) ×
      (∀ y : IterSet U T, y ∈ b →
        MereExists (fun x : IterSet U T ↦ PLift (x ∈ a) × P x y)))) := by
  have hProp : ∀ x : IterSet U T, x ∈ a → ∃ y : IterSet U T, Nonempty (P x y) :=
    fun x hx ↦ MereExists.nonempty_iff.mp (h x hx)
  obtain ⟨b, h₁, h₂⟩ := weakStrongCollection_of_universeCollectionPrinciple hU P a hProp
  rw [MereExists.nonempty_iff]
  refine ⟨b, ⟨⟨fun x hx ↦ MereExists.ofExists ?_, fun y hy ↦ MereExists.ofExists ?_⟩⟩⟩
  · obtain ⟨y, hyb, ⟨hp⟩⟩ := h₁ x hx
    exact ⟨y, ⟨⟨hyb⟩, hp⟩⟩
  · obtain ⟨x, hxa, ⟨hp⟩⟩ := h₂ y hy
    exact ⟨x, ⟨⟨hxa⟩, hp⟩⟩

/-- Under standard Lean axioms, every Tarski universe `(U, T)` (including `(Type u, id)` and
`(ℕ, Fin)`) satisfies `UniverseCollectionPrinciple U T`. -/
theorem universeCollectionPrinciple_of_isTypeUniverse (U : Type u) (T : U → Type v)
    [IsTypeUniverse U T] : UniverseCollectionPrinciple U T := by
  intro B _ a P h
  let f : T a → B := fun x ↦ (h x).choose
  have hf : ∀ x : T a, Nonempty (P x (f x)) := fun x ↦ (h x).choose_spec
  let s : Setoid (T a) := ⟨fun x₁ x₂ ↦ f x₁ = f x₂, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
  let r : U := IsTypeUniverse.quotCode a s
  let e : T r ≃ Quotient s := IsTypeUniverse.quotEquiv a s
  let β : T r ↪ B := e.toEmbedding.trans
    { toFun := Quotient.lift f (fun _ _ hxy ↦ hxy)
      inj' := Quotient.ind₂ fun _ _ hxy ↦ Quotient.sound hxy }
  have hβ : ∀ x : T a, β (e.symm (Quotient.mk s x)) = f x := fun x ↦ by
    change Quotient.lift f _ (e (e.symm (Quotient.mk s x))) = f x
    rw [e.apply_symm_apply]
    rfl
  refine ⟨r, β, fun x ↦ ⟨e.symm (Quotient.mk s x), (hβ x).symm ▸ hf x⟩, fun j ↦ ?_⟩
  refine Quotient.inductionOn (motive := fun q ↦
    ∃ x : T a, Nonempty (P x (Quotient.lift f (fun _ _ hxy ↦ hxy) q))) (e j) fun x ↦ ?_
  exact ⟨x, hf x⟩

/-! ### 3. Subsection 7.2 — Subset Collection and Source Discrepancies -/

/-- Weak subset collection fails if the codomain restriction `y ∈ b` is omitted from the
hypothesis `∀ x ∈ a, Σ y, P u x y`: taking `a = {∅}`, `b = ∅`, and
`P u _ y := ULift (PLift (y = u))` would force every `u : IterSet U T` into `sUnionSet c`,
contradicting `IterSet.mem_irrefl`. -/
theorem not_unbounded_subsetCollection_weak (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    ¬ (∀ (P : IterSet U T → IterSet U T → IterSet U T → Type (max u v)) (a : IterSet U T),
      IterSet U T → ∃ c : IterSet U T, ∀ u : IterSet U T,
        (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P u x y) →
        ∃ d ∈ c,
          (∀ x : IterSet U T, x ∈ a → ∃ y : IterSet U T, y ∈ d ∧ Nonempty (P u x y)) ∧
          (∀ y : IterSet U T, y ∈ d → ∃ x : IterSet U T, x ∈ a ∧ Nonempty (P u x y))) := by
  intro H
  let P : IterSet U T → IterSet U T → IterSet U T → Type (max u v) :=
    fun u _ y ↦ ULift.{max u v} (PLift (y = u))
  obtain ⟨c, hc⟩ := H P (singletonSet ∅) ∅
  have huniv : ∀ u : IterSet U T, u ∈ sUnionSet c := fun u ↦ by
    obtain ⟨d, hdc, h₁, _⟩ := hc u (fun _ _ ↦ ⟨u, ⟨⟨rfl⟩⟩⟩)
    obtain ⟨y, hyd, ⟨⟨⟨hyu⟩⟩⟩⟩ := h₁ ∅ (mem_singletonSet_self ∅)
    subst hyu
    exact mem_sUnionSet_iff.mpr ⟨d, hdc, hyd⟩
  exact IterSet.mem_irrefl (sUnionSet c) (huniv (sUnionSet c))

/-- Strong-quantifier subset collection fails if the codomain restriction `y ∈ b` is omitted from
the hypothesis `∀ x ∈ a, Σ y, P u x y`. -/
theorem not_unbounded_subsetCollection_strong (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    ¬ (∀ (P : IterSet U T → IterSet U T → IterSet U T → Type (max u v)) (a : IterSet U T),
      IterSet U T → ∃ c : IterSet U T, ∀ u : IterSet U T,
        (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, P u x y) →
        ∃ d ∈ c,
          Nonempty (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ d) × P u x y) ∧
          (∀ y : IterSet U T, y ∈ d → ∃ x : IterSet U T, x ∈ a ∧ Nonempty (P u x y))) := by
  intro H
  refine not_unbounded_subsetCollection_weak U T fun P a b ↦ ?_
  obtain ⟨c, hc⟩ := H P a b
  refine ⟨c, fun u hu ↦ ?_⟩
  obtain ⟨d, hdc, ⟨h₁⟩, h₂⟩ := hc u hu
  exact ⟨d, hdc, fun x hx ↦ ⟨(h₁ x hx).1, (h₁ x hx).2.1.down, ⟨(h₁ x hx).2.2⟩⟩, h₂⟩

/-- Subset-collection set `subsetCollectionSet a b` collecting the images `imageSet (b.elemEmb ∘ f)`
of all type-theoretic functions `f : T a.indexCode → T b.indexCode`. -/
noncomputable def subsetCollectionSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) : IterSet U T :=
  imageSet (arrowCode T a.indexCode b.indexCode) fun k ↦
    imageSet a.indexCode fun i ↦ b.elemEmb (arrowEquiv T a.indexCode b.indexCode k i)

/-- Definitional unfolding of `subsetCollectionSet`. -/
theorem subsetCollectionSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    subsetCollectionSet a b =
      imageSet (arrowCode T a.indexCode b.indexCode) fun k ↦
        imageSet a.indexCode fun i ↦ b.elemEmb (arrowEquiv T a.indexCode b.indexCode k i) := rfl

@[simp, grind =]
theorem mem_subsetCollectionSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b d : IterSet U T} :
    d ∈ subsetCollectionSet a b ↔
      ∃ f : T a.indexCode → T b.indexCode,
        imageSet a.indexCode (fun i ↦ b.elemEmb (f i)) = d := by
  rw [subsetCollectionSet_def, mem_imageSet_iff,
    (arrowEquiv T a.indexCode b.indexCode).exists_congr_left]
  simp only [Equiv.apply_symm_apply]

/-- `Type`-level domain- and codomain-bounded subset collection: `subsetCollectionSet a b` uniformly
contains a refinement `d` for every parameter `u` and every `Σ`-witnessed total relation from `a`
to `b`. -/
noncomputable def balancedSubsetCollectionSigma {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → IterSet U T → IterSet U T → Type w) (a b u : IterSet U T)
    (h : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ b) × P u x y) :
    Σ d : IterSet U T,
      PLift (d ∈ subsetCollectionSet a b) ×
        (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ d) × P u x y) ×
        (∀ y : IterSet U T, y ∈ d →
          MereExists (fun x : IterSet U T ↦ PLift (x ∈ a) × P u x y)) :=
  let hi : ∀ i : T a.indexCode, a.elemEmb i ∈ a :=
    fun i ↦ (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩
  let f : T a.indexCode → T b.indexCode := fun i ↦
    ((IterSet.mem_iff_exists_elemEmb (h (a.elemEmb i) (hi i)).1 b).mp
      (h (a.elemEmb i) (hi i)).2.1.down).choose
  have hf : ∀ i : T a.indexCode, b.elemEmb (f i) = (h (a.elemEmb i) (hi i)).1 := fun i ↦
    ((IterSet.mem_iff_exists_elemEmb (h (a.elemEmb i) (hi i)).1 b).mp
      (h (a.elemEmb i) (hi i)).2.1.down).choose_spec
  let d : IterSet U T := imageSet a.indexCode fun i ↦ b.elemEmb (f i)
  ⟨d, ⟨mem_subsetCollectionSet_iff.mpr ⟨f, rfl⟩⟩,
    fun x hx ↦
      ⟨(h x hx).1,
        ⟨by
          obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hx
          exact mem_imageSet_iff.mpr ⟨i, hf i⟩⟩,
        (h x hx).2.2⟩,
    fun y hy ↦
      MereExists.ofExists <| by
        obtain ⟨i, rfl⟩ := mem_imageSet_iff.mp hy
        exact ⟨a.elemEmb i, ⟨⟨hi i⟩, (hf i).symm ▸ (h (a.elemEmb i) (hi i)).2.2⟩⟩⟩

/-- `Prop`-level domain- and codomain-bounded subset collection on `IterSet U T` for `Σ`-witnessed
total relations from `a` to `b`. -/
theorem balancedSubsetCollection {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → IterSet U T → IterSet U T → Type w) (a b : IterSet U T) :
    ∃ c : IterSet U T, ∀ u : IterSet U T,
      (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ b) × P u x y) →
      ∃ d ∈ c,
        Nonempty (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ d) × P u x y) ∧
        (∀ y : IterSet U T, y ∈ d → ∃ x : IterSet U T, x ∈ a ∧ Nonempty (P u x y)) := by
  refine ⟨subsetCollectionSet a b, fun u h ↦ ?_⟩
  let ⟨d, ⟨hdc⟩, h₁, h₂⟩ := balancedSubsetCollectionSigma P a b u h
  refine ⟨d, hdc, ⟨h₁⟩, fun y hy ↦ ?_⟩
  obtain ⟨x, ⟨⟨hx⟩, hp⟩⟩ := (h₂ y hy).exists
  exact ⟨x, hx, ⟨hp⟩⟩

/-- Subset collection principle for a Tarski universe `(U, T)`: for every `a, b : U`, there merely
exist a code `c : U`, a family of codes `s : T c → U`, and maps `α : ∀ k : T c, T (s k) → T b`
refining every total relation `P : T a → T b → Type (max u v)`. -/
def UniverseSubsetCollectionPrinciple (U : Type u) (T : U → Type v) : Prop :=
  ∀ a b : U, ∃ (c : U) (s : T c → U) (α : ∀ k : T c, T (s k) → T b),
    ∀ P : T a → T b → Type (max u v),
      (∀ x : T a, ∃ y : T b, Nonempty (P x y)) →
      ∃ k : T c,
        (∀ x : T a, ∃ y : T (s k), Nonempty (P x (α k y))) ∧
        (∀ y : T (s k), ∃ x : T a, Nonempty (P x (α k y)))

/-- Definitional unfolding of `UniverseSubsetCollectionPrinciple`. -/
theorem universeSubsetCollectionPrinciple_def (U : Type u) (T : U → Type v) :
    UniverseSubsetCollectionPrinciple U T =
      ∀ a b : U, ∃ (c : U) (s : T c → U) (α : ∀ k : T c, T (s k) → T b),
        ∀ P : T a → T b → Type (max u v),
          (∀ x : T a, ∃ y : T b, Nonempty (P x y)) →
          ∃ k : T c,
            (∀ x : T a, ∃ y : T (s k), Nonempty (P x (α k y))) ∧
            (∀ y : T (s k), ∃ x : T a, Nonempty (P x (α k y))) := rfl

/-- Logical characterization of `UniverseSubsetCollectionPrinciple`. -/
theorem universeSubsetCollectionPrinciple_iff {U : Type u} {T : U → Type v} :
    UniverseSubsetCollectionPrinciple U T ↔
      ∀ a b : U, ∃ (c : U) (s : T c → U) (α : ∀ k : T c, T (s k) → T b),
        ∀ P : T a → T b → Type (max u v),
          (∀ x : T a, ∃ y : T b, Nonempty (P x y)) →
          ∃ k : T c,
            (∀ x : T a, ∃ y : T (s k), Nonempty (P x (α k y))) ∧
            (∀ y : T (s k), ∃ x : T a, Nonempty (P x (α k y))) := Iff.rfl

/-- Characterization of `UniverseSubsetCollectionPrinciple` using `MereExists`. -/
theorem universeSubsetCollectionPrinciple_iff_mereExists {U : Type u} {T : U → Type v} :
    UniverseSubsetCollectionPrinciple U T ↔
      ∀ a b : U, Nonempty (MereExists (fun c : U ↦
        MereExists (fun s : T c → U ↦
          MereExists (fun α : ∀ k : T c, T (s k) → T b ↦
            ∀ P : T a → T b → Type (max u v),
              (∀ x : T a, MereExists (fun y : T b ↦ P x y)) →
              MereExists (fun k : T c ↦
                (∀ x : T a, MereExists (fun y : T (s k) ↦ P x (α k y))) ×
                  (∀ y : T (s k), MereExists (fun x : T a ↦ P x (α k y)))))))) := by
  rw [universeSubsetCollectionPrinciple_iff]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  simp only [MereExists.nonempty_iff, Classical.nonempty_pi]
  refine exists_congr fun c ↦ exists_congr fun s ↦ exists_congr fun α ↦ forall_congr' fun P ↦ ?_
  have hPrem : Nonempty (∀ x : T a, MereExists (fun y : T b ↦ P x y)) ↔
      ∀ x : T a, ∃ y : T b, Nonempty (P x y) := by
    rw [Classical.nonempty_pi]
    exact forall_congr' fun _ ↦ MereExists.nonempty_iff
  have hConcl :
      (∃ k : T c,
          (∀ x : T a, ∃ y : T (s k), Nonempty (P x (α k y))) ∧
          (∀ y : T (s k), ∃ x : T a, Nonempty (P x (α k y)))) ↔
        ∃ k : T c,
          Nonempty ((∀ x : T a, MereExists (fun y : T (s k) ↦ P x (α k y))) ×
            (∀ y : T (s k), MereExists (fun x : T a ↦ P x (α k y)))) := by
    simp only [nonempty_prod, Classical.nonempty_pi, MereExists.nonempty_iff]
  exact ⟨fun H f ↦ hConcl.mp (H (hPrem.mp ⟨f⟩)), fun H hp ↦
    let ⟨f⟩ := hPrem.mpr hp
    hConcl.mpr (H f)⟩

/-- Weak-quantifier subset collection on `IterSet U T` deduced from
`UniverseSubsetCollectionPrinciple U T` for total relations bounded by `∃ y ∈ b`. -/
theorem weakSubsetCollection_of_universeSubsetCollectionPrinciple {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] (hU : UniverseSubsetCollectionPrinciple U T)
    (P : IterSet U T → IterSet U T → IterSet U T → Type w) (a b : IterSet U T) :
    ∃ c : IterSet U T, ∀ u : IterSet U T,
      (∀ x : IterSet U T, x ∈ a → ∃ y : IterSet U T, y ∈ b ∧ Nonempty (P u x y)) →
      ∃ d ∈ c,
        (∀ x : IterSet U T, x ∈ a → ∃ y : IterSet U T, y ∈ d ∧ Nonempty (P u x y)) ∧
        (∀ y : IterSet U T, y ∈ d → ∃ x : IterSet U T, x ∈ a ∧ Nonempty (P u x y)) := by
  obtain ⟨c₀, s, α, hc₀⟩ := hU a.indexCode b.indexCode
  let c : IterSet U T := imageSet c₀ fun k ↦
    imageSet (s k) fun y₀ ↦ b.elemEmb (α k y₀)
  refine ⟨c, fun u hu ↦ ?_⟩
  let P₀ : T a.indexCode → T b.indexCode → Type (max u v) := fun i j ↦
    ULift.{max u v} (PLift (Nonempty (P u (a.elemEmb i) (b.elemEmb j))))
  have hP₀ : ∀ i : T a.indexCode, ∃ j : T b.indexCode, Nonempty (P₀ i j) := fun i ↦ by
    obtain ⟨y, hyb, hp⟩ := hu (a.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩)
    obtain ⟨j, rfl⟩ := (IterSet.mem_iff_exists_elemEmb y b).mp hyb
    exact ⟨j, ⟨⟨⟨hp⟩⟩⟩⟩
  obtain ⟨k, h₁, h₂⟩ := hc₀ P₀ hP₀
  let d : IterSet U T := imageSet (s k) fun y₀ ↦ b.elemEmb (α k y₀)
  refine ⟨d, mem_imageSet_self c₀ _ k, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hx
    obtain ⟨y₀, ⟨⟨⟨hp⟩⟩⟩⟩ := h₁ i
    exact ⟨b.elemEmb (α k y₀), mem_imageSet_self (s k) _ y₀, hp⟩
  · obtain ⟨y₀, rfl⟩ := mem_imageSet_iff.mp hy
    obtain ⟨i, ⟨⟨⟨hp⟩⟩⟩⟩ := h₂ y₀
    exact ⟨a.elemEmb i, (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩, hp⟩

/-- `Σ`-hypothesis subset collection on `IterSet U T` for total relations bounded by `y ∈ b`,
deduced from `UniverseSubsetCollectionPrinciple U T`. -/
theorem sigmaHypSubsetCollection_of_universeSubsetCollectionPrinciple {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] (hU : UniverseSubsetCollectionPrinciple U T)
    (P : IterSet U T → IterSet U T → IterSet U T → Type w) (a b : IterSet U T) :
    ∃ c : IterSet U T, ∀ u : IterSet U T,
      (∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ b) × P u x y) →
      ∃ d ∈ c,
        (∀ x : IterSet U T, x ∈ a → ∃ y : IterSet U T, y ∈ d ∧ Nonempty (P u x y)) ∧
        (∀ y : IterSet U T, y ∈ d → ∃ x : IterSet U T, x ∈ a ∧ Nonempty (P u x y)) := by
  obtain ⟨c, hc⟩ := weakSubsetCollection_of_universeSubsetCollectionPrinciple hU P a b
  exact ⟨c, fun u hu ↦ hc u fun x hx ↦ ⟨(hu x hx).1, (hu x hx).2.1.down, ⟨(hu x hx).2.2⟩⟩⟩

/-- Under standard Lean axioms, every Tarski universe `(U, T)` (including `(Type u, id)` and
`(ℕ, Fin)`) satisfies `UniverseSubsetCollectionPrinciple U T`. -/
theorem universeSubsetCollectionPrinciple_of_isTypeUniverse (U : Type u) (T : U → Type v)
    [IsTypeUniverse U T] : UniverseSubsetCollectionPrinciple U T := by
  intro a b
  refine ⟨arrowCode T a b, fun _ ↦ a, fun k x ↦ arrowEquiv T a b k x, fun P h ↦ ?_⟩
  let f : T a → T b := fun x ↦ (h x).choose
  have hf : ∀ x : T a, Nonempty (P x (f x)) := fun x ↦ (h x).choose_spec
  refine ⟨(arrowEquiv T a b).symm f, fun x ↦ ⟨x, ?_⟩, fun y ↦ ⟨y, ?_⟩⟩
  · change Nonempty (P x (arrowEquiv T a b ((arrowEquiv T a b).symm f) x))
    rw [(arrowEquiv T a b).apply_symm_apply]
    exact hf x
  · change Nonempty (P y (arrowEquiv T a b ((arrowEquiv T a b).symm f) y))
    rw [(arrowEquiv T a b).apply_symm_apply]
    exact hf y

/-! ### 4. Classical `σ`-Replacement and Set-Function Choice on `IterSet U T` -/

/-- Under standard Lean axioms (`Classical.choice`), `(IterSet U T, ∈)` satisfies
`HasSigmaReplacement` over every Tarski universe `(U, T)`. -/
theorem hasSigmaReplacement_iterSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    HasSigmaReplacement (IterSet U T) := by
  rw [hasSigmaReplacement_iff]
  intro P m
  refine ⟨SigmaReplacementFor.mk fun h ↦ ?_⟩
  let g : ∀ x : IterSet U T, x ∈ m → Σ y : IterSet U T, P x y :=
    fun x hx ↦ ⟨(h x hx).1, (h x hx).2.1⟩
  let b := balancedCollectionSet m g
  refine ⟨b, ⟨fun y hy ↦ ?_, ⟨fun x y hxm hP ↦ ?_⟩⟩⟩
  · have hex : ∃ (x : IterSet U T) (hx : x ∈ m), (g x hx).1 = y :=
      mem_balancedCollectionSet_iff.mp hy
    let x := Classical.choose hex
    let hx := Classical.choose (Classical.choose_spec hex)
    have hxy : (h x hx).1 = y := Classical.choose_spec (Classical.choose_spec hex)
    exact ⟨x, ⟨hx⟩, hxy ▸ (h x hx).2.1⟩
  · have hxy : y = (h x hxm).1 := (h x hxm).2.2.down y hP
    exact mem_balancedCollectionSet_iff.mpr ⟨x, hxm, hxy.symm⟩

/-- Joint instantiation of `ac_from_sigmaReplacement` on `(IterSet U T, ∈, opair)` over any Tarski
universe `(U, T)` (including both `(Type u, id)` and `(ℕ, Fin)`). -/
theorem iterSet_setFunction_choice {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {P : IterSet U T → IterSet U T → Type w} (a b : IterSet U T)
    (p : ∀ x : IterSet U T, x ∈ a → Σ y : IterSet U T, PLift (y ∈ b) × P x y) :
    ∃ (f : IterSet U T) (hf : IsSetFunction opair a b f),
      Nonempty (∀ (x : IterSet U T) (hx : x ∈ a), P x (hf.eval x hx)) ∧
      Nonempty (∀ x y : IterSet U T, opair x y ∈ f → P x y) ∧
      (∀ (g : IterSet U T) (hg : IsSetFunction opair a b g),
        (∀ (x : IterSet U T) (hx : x ∈ a), hg.eval x hx = (p x hx).1) → g = f) :=
  ac_from_sigmaReplacement isExtensionalMem_iterSet isOrderedPairOp_opair
    hasSigmaReplacement_iterSet a b p

end Papers.arxiv_1612_05468

end
