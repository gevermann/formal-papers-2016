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
public import Papers.arxiv_1612_05468.Model

/-!
# Core Axioms of Myhill's Constructive Set Theory in Iterative Sets

This module formalizes Section 6, Subsections 6.1–6.5 (`iterative-sets/myhill.tex`, lines 1–149)
of Håkon Robbestad Gylterud's *From Multisets to Sets in Homotopy Type Theory*
(`arXiv:1612.05468v1`), including the companion multiset Wiener ordered-pair and natural-number
constructions from `arXiv:1610.08027` referenced therein:

1. **Extensionality**: the four-step equivalence `IterSet.eqEquivForallMemIff` identifying
   `PLift (x = y)` with `∀ z : IterSet U T, PLift (z ∈ x ↔ z ∈ y)` via `IterSet.apValEquiv`,
   `multisetExtensionalityOfIsIterSet`, mere propositionality of `MultisetMem` into iterative sets,
   and `forallMemIterSetIffEquiv`.
2. **Empty set and natural numbers**: the empty iterative set `IterSet.emptySet` (`∅`), the von
   Neumann finite ordinals `natIterSet` (showing `Infinite (IterSet U T)` over every Tarski
   universe), agreement with the multiset natural-number sequence `natMultiset`
   (`IsIterSet (natMultiset n)`), and the infinite iterative set `omegaSet` over any universe
   equipped with `[HasNatCode U T]`.
3. **Restricted separation and `∈`-induction**: quotient-free `U`-small separation `sepByCode`
   (with `IterSet.MemType` product equivalence `memTypeSepByCodeEquiv`) and predicate separation
   `sepSet`, together with computable `Type`-valued membership induction `IterSet.memInduction`.
4. **Pairing, union, and Wiener ordered pairs**: unordered pairs `upair`, singletons
   `singletonSet`, set unions `sUnionSet` and `bunionSet`, and Wiener's ordered pair
   `{{{x}, ∅}, {{y}}}` on both multisets (`multisetOPair`, with proof-relevant
   `multisetOPairEqEquiv` and `isIterSet_multisetOPair_iff`) and iterative sets (`opair`,
   satisfying `IsOrderedPairOp`).
5. **Replacement**: relational replacement `replacementSet` / `replacement` (witnessing
   `HasRelationalReplacement (IterSet U T)`) and functional replacement `funReplacementSet` /
   `funReplacement`, alongside a disproof `not_unbounded_funReplacement` of the unedited unbounded
   formula.

## Main declarations

* `Papers.arxiv_1612_05468.IterSet.eqEquivForallMemIff`,
  `Papers.arxiv_1612_05468.IterSet.eq_iff_forall_mem_iff`.
* `Papers.arxiv_1612_05468.IterSet.emptySet`, `Papers.arxiv_1612_05468.IterSet.notMem_empty`,
  `Papers.arxiv_1612_05468.IterSet.eq_empty_iff_forall_notMem`.
* `Papers.arxiv_1612_05468.sepByCode`, `Papers.arxiv_1612_05468.memTypeSepByCodeEquiv`,
  `Papers.arxiv_1612_05468.separation_of_code`, `Papers.arxiv_1612_05468.sepSet`,
  `Papers.arxiv_1612_05468.separation`, `Papers.arxiv_1612_05468.IterSet.memInduction`,
  `Papers.arxiv_1612_05468.IterSet.mem_induction`.
* `Papers.arxiv_1612_05468.upair`, `Papers.arxiv_1612_05468.singletonSet`,
  `Papers.arxiv_1612_05468.sUnionSet`, `Papers.arxiv_1612_05468.bunionSet`,
  `Papers.arxiv_1612_05468.multisetSing`, `Papers.arxiv_1612_05468.multisetPair`,
  `Papers.arxiv_1612_05468.multisetOPair`, `Papers.arxiv_1612_05468.multisetOPairEqEquiv`,
  `Papers.arxiv_1612_05468.isIterSet_multisetOPair_iff`, `Papers.arxiv_1612_05468.opair`,
  `Papers.arxiv_1612_05468.isOrderedPairOp_opair`.
* `Papers.arxiv_1612_05468.natIterSet`, `Papers.arxiv_1612_05468.natMultiset`,
  `Papers.arxiv_1612_05468.isIterSet_natMultiset`, `Papers.arxiv_1612_05468.omegaMultiset`,
  `Papers.arxiv_1612_05468.omegaSet`.
* `Papers.arxiv_1612_05468.replacementSet`, `Papers.arxiv_1612_05468.replacement`,
  `Papers.arxiv_1612_05468.hasRelationalReplacement_iterSet`,
  `Papers.arxiv_1612_05468.not_unbounded_funReplacement`,
  `Papers.arxiv_1612_05468.funReplacementSet`, `Papers.arxiv_1612_05468.funReplacement`.

## Source correspondence

* Subsection 6.1 (`iterative-sets/myhill.tex`, lines 11–28): `IterSet.eqEquivForallMemIff`,
  `IterSet.eq_iff_forall_mem_iff`.
* Subsection 6.2 (`iterative-sets/myhill.tex`, lines 30–35, referencing `arXiv:1610.08027`):
  `IterSet.emptySet`, `natIterSet`, `natMultiset`, `isIterSet_natMultiset`, `omegaMultiset`,
  `omegaSet`.
* Subsection 6.3 (`iterative-sets/myhill.tex`, lines 37–83): `sepByCode`, `memTypeSepByCodeEquiv`,
  `separation_of_code`, `sepSet`, `separation`, `IterSet.memInduction`.
* Subsection 6.4 & Ordered Pairs (`iterative-sets/myhill.tex`, lines 84–126 and 160–232,
  referencing `arXiv:1610.08027`): `upair`, `singletonSet`, `sUnionSet`, `bunionSet`,
  `multisetOPair`, `multisetOPairEqEquiv`, `isIterSet_multisetOPair_iff`, `opair`.
* Subsection 6.5 (`iterative-sets/myhill.tex`, lines 127–149): `replacementSet`, `replacement`,
  `hasRelationalReplacement_iterSet`, `not_unbounded_funReplacement`, `funReplacementSet`,
  `funReplacement`.

## Formalization notes

* Statement discrepancy in `arXiv:1612.05468v1`, Subsection 6.5 (`iterative-sets/myhill.tex`,
  lines 142–148, Proposition 6:10): the displayed formula omits the domain restriction `w ∈ a` in
  `z ∈ b ↔ ∃ (w : V), z = F w` (while the accompanying proof constructs `b = image (F ∘ f)` over
  the elements of the given set). Taken literally without `w ∈ a`, taking `a = ∅` and `F = id`
  would produce a universal iterative set `b` containing every `z : V` (hence `b ∈ b`), which is
  impossible by well-foundedness (`not_unbounded_funReplacement`). The intended domain-bounded
  functional replacement statement `z ∈ b ↔ ∃ w : V, w ∈ a ∧ z = F w` is formalized in
  `funReplacementSet` and `funReplacement`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_1612_05468

/-! ### 1. Subsection 6.1 — Extensionality -/

/-- Equivalence between `MultisetMem z x.val ≃ MultisetMem z y.val` and logical biimplication of
nonemptiness when `x, y : IterSet U T` are iterative sets. -/
noncomputable def multisetMemEquivEquivIff {U : Type u} {T : U → Type v}
    (x y : IterSet U T) (z : IterMultiset U T) :
    (MultisetMem z x.val ≃ MultisetMem z y.val) ≃
      PLift (Nonempty (MultisetMem z x.val) ↔ Nonempty (MultisetMem z y.val)) where
  toFun e := ⟨e.nonempty_congr⟩
  invFun h :=
    { toFun := fun mx ↦ (h.down.mp ⟨mx⟩).some
      invFun := fun my ↦ (h.down.mpr ⟨my⟩).some
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  left_inv _ := Equiv.ext fun _ ↦ Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Four-step extensionality equivalence chain for `IterSet U T`, composing `IterSet.apValEquiv`,
`multisetExtensionalityOfIsIterSet`, `multisetMemEquivEquivIff`, and
`forallMemIterSetIffEquiv`. -/
noncomputable def IterSet.eqEquivForallMemIff {U : Type u} {T : U → Type v}
    (x y : IterSet U T) :
    PLift (x = y) ≃ (∀ z : IterSet U T, PLift (z ∈ x ↔ z ∈ y)) :=
  (IterSet.apValEquiv x y).trans <|
    (multisetExtensionalityOfIsIterSet y.isIterSet_val).trans <|
      (Equiv.piCongrRight (multisetMemEquivEquivIff x y)).trans
        (forallMemIterSetIffEquiv x y).symm

/-- Logical extensionality characterization `x = y ↔ ∀ z, z ∈ x ↔ z ∈ y` on `IterSet U T`. -/
theorem IterSet.eq_iff_forall_mem_iff {U : Type u} {T : U → Type v} {x y : IterSet U T} :
    x = y ↔ ∀ z : IterSet U T, z ∈ x ↔ z ∈ y := by
  have h := (IterSet.eqEquivForallMemIff x y).nonempty_congr
  rw [nonempty_plift, nonempty_prop, Classical.nonempty_pi] at h
  exact h.trans (forall_congr' fun _ ↦ nonempty_plift.trans nonempty_prop)

/-! ### 2. Subsection 6.2 (Part 1) — The Empty Set -/

/-- The empty iterative set `∅ := sup 0 e` over a Tarski universe `(U, T)`. -/
noncomputable def IterSet.emptySet (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IterSet U T :=
  IterSet.sup (IsTypeUniverse.emptyCode (U := U) (T := T)) (emptyEmbedding U T (IterSet U T))

/-- Definitional unfolding of `IterSet.emptySet`. -/
theorem IterSet.emptySet_def (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IterSet.emptySet U T =
      IterSet.sup (IsTypeUniverse.emptyCode (U := U) (T := T))
        (emptyEmbedding U T (IterSet U T)) := rfl

/-- `EmptyCollection` instance `∅` on `IterSet U T`. -/
noncomputable instance instEmptyCollectionIterSet {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] : EmptyCollection (IterSet U T) :=
  ⟨IterSet.emptySet U T⟩

/-- `Inhabited` instance on `IterSet U T` with default element `∅`. -/
noncomputable instance instInhabitedIterSet {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] : Inhabited (IterSet U T) :=
  ⟨∅⟩

/-- Unfolding of `(∅ : IterSet U T)` to `IterSet.emptySet U T`. -/
theorem IterSet.empty_eq_emptySet (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    (∅ : IterSet U T) = IterSet.emptySet U T := rfl

@[simp]
theorem IterSet.val_empty {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    (∅ : IterSet U T).val = emptyMultiset U T := by
  rw [IterSet.empty_eq_emptySet, IterSet.emptySet_def, IterSet.val_sup, emptyMultiset_def]
  congr 1
  funext i
  exact isEmptyElim i

@[simp]
theorem IterSet.notMem_empty {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (z : IterSet U T) : z ∉ (∅ : IterSet U T) := by
  rw [IterSet.empty_eq_emptySet, IterSet.emptySet_def, IterSet.mem_sup_iff]
  rintro ⟨i, _⟩
  exact isEmptyElim i

/-- The `Type`-valued membership space `IterSet.MemType z ∅` is empty. -/
instance instIsEmptyMemTypeEmpty {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (z : IterSet U T) : IsEmpty (IterSet.MemType z (∅ : IterSet U T)) :=
  ⟨fun m ↦ IterSet.notMem_empty z (IterSet.mem_iff_nonempty_memType.mpr ⟨m⟩)⟩

/-- An iterative set equals `∅` if and only if it has no members. -/
theorem IterSet.eq_empty_iff_forall_notMem {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x : IterSet U T} : x = ∅ ↔ ∀ z : IterSet U T, z ∉ x := by
  rw [IterSet.ext_iff]
  exact forall_congr' fun z ↦ ⟨fun h hz ↦ IterSet.notMem_empty z (h.mp hz),
    fun hz ↦ ⟨fun hzx ↦ False.elim (hz hzx), fun hz0 ↦ False.elim (IterSet.notMem_empty z hz0)⟩⟩

/-! ### 3. Subsection 6.3 — Restricted Separation and `∈`-Induction -/

/-- Member embedding `T (Σ i : T x.indexCode, P (x.elemEmb i)) ↪ IterSet U T` via first-coordinate
projection when `P : IterSet U T → U` decodes to mere propositions. -/
noncomputable def sepCodeEmbedding {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → U) [hP : ∀ z, Subsingleton (T (P z))] (x : IterSet U T) :
    T (IsTypeUniverse.sigmaCode x.indexCode (fun i ↦ P (x.elemEmb i))) ↪ IterSet U T where
  toFun q := x.elemEmb ((IsTypeUniverse.sigmaEquiv x.indexCode (fun i ↦ P (x.elemEmb i)) q).1)
  inj' q₁ q₂ h := by
    let e := IsTypeUniverse.sigmaEquiv x.indexCode (fun i ↦ P (x.elemEmb i))
    have hi : (e q₁).1 = (e q₂).1 := x.elemEmb.injective h
    refine e.injective ?_
    rcases hs₁ : e q₁ with ⟨i₁, p₁⟩
    rcases hs₂ : e q₂ with ⟨i₂, p₂⟩
    rw [hs₁, hs₂] at hi
    dsimp only at hi
    subst hi
    exact congrArg (Sigma.mk i₁) (@Subsingleton.elim _ (hP (x.elemEmb i₁)) p₁ p₂)

/-- Quotient-free restricted separation `sepByCode P x` for a `U`-valued propositional family
`P : IterSet U T → U`, constructed directly as `sup (Σ i, P (x.elemEmb i)) (x.elemEmb ∘ π₀)`. -/
noncomputable def sepByCode {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → U) [∀ z, Subsingleton (T (P z))] (x : IterSet U T) : IterSet U T :=
  IterSet.sup (IsTypeUniverse.sigmaCode x.indexCode (fun i ↦ P (x.elemEmb i)))
    (sepCodeEmbedding P x)

/-- Definitional unfolding of `sepByCode`. -/
theorem sepByCode_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → U) [∀ z, Subsingleton (T (P z))] (x : IterSet U T) :
    sepByCode P x =
      IterSet.sup (IsTypeUniverse.sigmaCode x.indexCode (fun i ↦ P (x.elemEmb i)))
        (sepCodeEmbedding P x) := rfl

@[simp, grind =]
theorem mem_sepByCode_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {P : IterSet U T → U} [∀ z, Subsingleton (T (P z))] {x z : IterSet U T} :
    z ∈ sepByCode P x ↔ Nonempty (T (P z)) ∧ z ∈ x := by
  rw [sepByCode_def, IterSet.mem_sup_iff]
  let e := IsTypeUniverse.sigmaEquiv x.indexCode (fun i ↦ P (x.elemEmb i))
  constructor
  · rintro ⟨q, hq⟩
    change x.elemEmb (e q).1 = z at hq
    refine ⟨?_, (IterSet.mem_iff_exists_elemEmb z x).mpr ⟨(e q).1, hq⟩⟩
    rw [← hq]
    exact ⟨(e q).2⟩
  · rintro ⟨⟨pz⟩, hzx⟩
    obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb z x).mp hzx
    refine ⟨e.symm ⟨i, pz⟩, ?_⟩
    change x.elemEmb (e (e.symm ⟨i, pz⟩)).1 = x.elemEmb i
    rw [e.apply_symm_apply]

/-- Equivalence `IterSet.MemType z (sepByCode P x) ≃ T (P z) × IterSet.MemType z x` between
`Type`-valued membership in `sepByCode P x` and `T (P z) × (z ∈_V x)`. -/
noncomputable def memTypeSepByCodeEquiv {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → U) [∀ z, Subsingleton (T (P z))] (x z : IterSet U T) :
    IterSet.MemType z (sepByCode P x) ≃ T (P z) × IterSet.MemType z x where
  toFun m :=
    let hz := (mem_sepByCode_iff (P := P)).mp (IterSet.mem_iff_nonempty_memType.mpr ⟨m⟩)
    (hz.1.some, pliftMemEquivMemType z x ⟨hz.2⟩)
  invFun pair :=
    pliftMemEquivMemType z (sepByCode P x)
      ⟨(mem_sepByCode_iff (P := P)).mpr
        ⟨⟨pair.1⟩, IterSet.mem_iff_nonempty_memType.mp ⟨pair.2⟩⟩⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- `Σ`-witnessed restricted separation for a `U`-small propositional predicate `P`. -/
noncomputable def separationCodeSigma {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → U) [∀ z, Subsingleton (T (P z))] (x : IterSet U T) :
    Σ u : IterSet U T, ∀ z : IterSet U T, IterSet.MemType z u ≃ T (P z) × IterSet.MemType z x :=
  ⟨sepByCode P x, memTypeSepByCodeEquiv P x⟩

/-- Existential restricted separation for a `U`-small propositional predicate `P`. -/
theorem separation_of_code {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → U) [∀ z, Subsingleton (T (P z))] (x : IterSet U T) :
    ∃ u : IterSet U T, ∀ z : IterSet U T, z ∈ u ↔ Nonempty (T (P z)) ∧ z ∈ x :=
  ⟨sepByCode P x, fun _ ↦ mem_sepByCode_iff⟩

/-- Separation subset `{ z ∈ x | P z }` for a `Prop`-valued predicate `P : IterSet U T → Prop`. -/
noncomputable def sepSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → Prop) (x : IterSet U T) : IterSet U T :=
  let hSmall : ∀ z : IterSet U T, IsEssentiallySmall U T (PLift (P z)) :=
    fun z ↦ isEssentiallySmall_of_subsingleton (PLift (P z))
  have hSub : ∀ z : IterSet U T, Subsingleton (T (hSmall z).code) :=
    fun z ↦ (hSmall z).equiv.subsingleton
  @sepByCode U T _ (fun z ↦ (hSmall z).code) hSub x

@[simp, grind =]
theorem mem_sepSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {P : IterSet U T → Prop} {x z : IterSet U T} :
    z ∈ sepSet P x ↔ P z ∧ z ∈ x := by
  let hSmall : ∀ w : IterSet U T, IsEssentiallySmall U T (PLift (P w)) :=
    fun w ↦ isEssentiallySmall_of_subsingleton (PLift (P w))
  have hSub : ∀ w : IterSet U T, Subsingleton (T (hSmall w).code) :=
    fun w ↦ (hSmall w).equiv.subsingleton
  change z ∈ @sepByCode U T _ (fun w ↦ (hSmall w).code) hSub x ↔ P z ∧ z ∈ x
  rw [@mem_sepByCode_iff U T _ (fun w ↦ (hSmall w).code) hSub x z,
    (hSmall z).equiv.nonempty_congr, nonempty_plift, nonempty_prop]

/-- Separation theorem for `Prop`-valued predicates on `IterSet U T`. -/
theorem separation {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (P : IterSet U T → Prop) (x : IterSet U T) :
    ∃ u : IterSet U T, ∀ z : IterSet U T, z ∈ u ↔ P z ∧ z ∈ x :=
  ⟨sepSet P x, fun _ ↦ mem_sepSet_iff⟩

/-- Computable `∈`-induction on `IterSet U T` eliminating into an arbitrary family
`P : IterSet U T → Sort w` (not restricted to mere propositions). -/
@[elab_as_elim]
def IterSet.memInduction {U : Type u} {T : U → Type v} {P : IterSet U T → Sort w}
    (step : ∀ x : IterSet U T, (∀ y : IterSet U T, y ∈ x → P y) → P x)
    (x : IterSet U T) : P x :=
  IterSet.wellFounded_mem.fix step x

/-- Unfolding fixpoint equation for `IterSet.memInduction`. -/
theorem IterSet.memInduction_eq {U : Type u} {T : U → Type v} {P : IterSet U T → Sort w}
    (step : ∀ x : IterSet U T, (∀ y : IterSet U T, y ∈ x → P y) → P x)
    (x : IterSet U T) :
    IterSet.memInduction step x = step x (fun y _ ↦ IterSet.memInduction step y) :=
  IterSet.wellFounded_mem.fix_eq step x

/-- `Prop`-specialized `∈`-induction principle on `IterSet U T`. -/
@[elab_as_elim]
theorem IterSet.mem_induction {U : Type u} {T : U → Type v} {P : IterSet U T → Prop}
    (step : ∀ x : IterSet U T, (∀ y : IterSet U T, y ∈ x → P y) → P x)
    (x : IterSet U T) : P x :=
  IterSet.memInduction step x

/-! ### 4. Subsection 6.4 — Pairing, Union, Wiener Ordered Pairs, and Natural Numbers -/

/-- Unordered pair `{x, y} := image (1 + 1) (const x + const y)` in `IterSet U T`. -/
noncomputable def upair {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) : IterSet U T :=
  imageSet (twoCode U T) (fun i ↦ Bool.rec x y (twoEquiv U T i))

/-- Definitional unfolding of `upair`. -/
theorem upair_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T] (x y : IterSet U T) :
    upair x y = imageSet (twoCode U T) (fun i ↦ Bool.rec x y (twoEquiv U T i)) := rfl

/-- Left-oriented membership characterization `z ∈ upair x y ↔ (x = z ∨ y = z)`. -/
theorem mem_upair_iff_eq_left {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y z : IterSet U T) : z ∈ upair x y ↔ (x = z ∨ y = z) := by
  rw [upair_def, mem_imageSet_iff, (twoEquiv U T).exists_congr_left]
  simp only [Equiv.apply_symm_apply]
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

@[simp, grind =]
theorem mem_upair_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y z : IterSet U T} : z ∈ upair x y ↔ (z = x ∨ z = y) :=
  (mem_upair_iff_eq_left x y z).trans (or_congr eq_comm eq_comm)

/-- Left element membership `x ∈ upair x y`. -/
theorem mem_upair_left {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) : x ∈ upair x y :=
  mem_upair_iff.mpr (Or.inl rfl)

/-- Right element membership `y ∈ upair x y`. -/
theorem mem_upair_right {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) : y ∈ upair x y :=
  mem_upair_iff.mpr (Or.inr rfl)

/-- Symmetry `upair x y = upair y x` of unordered pairing. -/
theorem upair_comm {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) : upair x y = upair y x :=
  IterSet.ext fun z ↦ by simp only [mem_upair_iff, or_comm]

/-- `Type`-level equivalence `PLift (z ∈ upair x y) ≃ MereOr (PLift (x = z)) (PLift (y = z))`. -/
noncomputable def pliftMemUpairEquivMereOr {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y z : IterSet U T) :
    PLift (z ∈ upair x y) ≃ MereOr (PLift (x = z)) (PLift (y = z)) where
  toFun h :=
    MereOr.equivPLiftOr _ _ |>.symm <|
      ⟨((mem_upair_iff_eq_left x y z).mp h.down).imp (fun hx ↦ ⟨⟨hx⟩⟩) (fun hy ↦ ⟨⟨hy⟩⟩)⟩
  invFun m :=
    ⟨(mem_upair_iff_eq_left x y z).mpr <|
      (MereOr.nonempty_iff.mp ⟨m⟩).imp (fun ⟨h⟩ ↦ h.down) (fun ⟨h⟩ ↦ h.down)⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Singleton iterative set `{x} := upair x x`. -/
noncomputable def singletonSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : IterSet U T :=
  upair x x

/-- Definitional unfolding of `singletonSet`. -/
theorem singletonSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T] (x : IterSet U T) :
    singletonSet x = upair x x := rfl

@[simp, grind =]
theorem mem_singletonSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x z : IterSet U T} : z ∈ singletonSet x ↔ z = x := by
  rw [singletonSet_def, mem_upair_iff, or_self]

/-- Self-membership `x ∈ singletonSet x`. -/
theorem mem_singletonSet_self {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : x ∈ singletonSet x :=
  mem_singletonSet_iff.mpr rfl

/-- Injectivity of `singletonSet`. -/
theorem singletonSet_injective {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    Function.Injective (@singletonSet U T _) := fun x y h ↦ by
  have hx : x ∈ singletonSet y := h ▸ mem_singletonSet_self x
  exact mem_singletonSet_iff.mp hx

@[simp]
theorem singletonSet_inj {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y : IterSet U T} : singletonSet x = singletonSet y ↔ x = y :=
  singletonSet_injective.eq_iff

/-- The empty set is never equal to a singleton set. -/
theorem empty_ne_singletonSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : (∅ : IterSet U T) ≠ singletonSet x := fun h ↦
  IterSet.notMem_empty x (h.symm ▸ mem_singletonSet_self x)

@[simp]
theorem singletonSet_ne_empty {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : singletonSet x ≠ ∅ :=
  (empty_ne_singletonSet x).symm

/-- Union `∪ x` of an iterative set `x : IterSet U T`, constructed via `imageSet` over the
dependent sum of index codes of elements of `x`. -/
noncomputable def sUnionSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : IterSet U T :=
  imageSet
    (IsTypeUniverse.sigmaCode x.indexCode (fun i ↦ (x.elemEmb i).indexCode))
    (fun p ↦
      let q := IsTypeUniverse.sigmaEquiv x.indexCode (fun i ↦ (x.elemEmb i).indexCode) p
      (x.elemEmb q.1).elemEmb q.2)

/-- Definitional unfolding of `sUnionSet`. -/
theorem sUnionSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T] (x : IterSet U T) :
    sUnionSet x =
      imageSet
        (IsTypeUniverse.sigmaCode x.indexCode (fun i ↦ (x.elemEmb i).indexCode))
        (fun p ↦
          let q := IsTypeUniverse.sigmaEquiv x.indexCode (fun i ↦ (x.elemEmb i).indexCode) p
          (x.elemEmb q.1).elemEmb q.2) := rfl

@[simp, grind =]
theorem mem_sUnionSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x z : IterSet U T} : z ∈ sUnionSet x ↔ ∃ y : IterSet U T, y ∈ x ∧ z ∈ y := by
  rw [sUnionSet_def, mem_imageSet_iff]
  let e := IsTypeUniverse.sigmaEquiv x.indexCode (fun i ↦ (x.elemEmb i).indexCode)
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨x.elemEmb (e p).1, (IterSet.mem_iff_exists_elemEmb _ x).mpr ⟨(e p).1, rfl⟩,
      (IterSet.mem_iff_exists_elemEmb _ (x.elemEmb (e p).1)).mpr ⟨(e p).2, rfl⟩⟩
  · rintro ⟨y, hyx, hzy⟩
    obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb y x).mp hyx
    obtain ⟨j, rfl⟩ := (IterSet.mem_iff_exists_elemEmb z (x.elemEmb i)).mp hzy
    refine ⟨e.symm ⟨i, j⟩, ?_⟩
    change (x.elemEmb (e (e.symm ⟨i, j⟩)).1).elemEmb (e (e.symm ⟨i, j⟩)).2 =
      (x.elemEmb i).elemEmb j
    rw [e.apply_symm_apply]

/-- `Type`-level characterization `PLift (z ∈ sUnionSet x) ≃ MereExists (fun y ↦ ...)` of set
union. -/
noncomputable def pliftMemSUnionSetEquivMereExists {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] (x z : IterSet U T) :
    PLift (z ∈ sUnionSet x) ≃
      MereExists (fun y : IterSet U T ↦ PLift (y ∈ x) × PLift (z ∈ y)) where
  toFun h :=
    MereExists.ofExists <|
      let ⟨y, hyx, hzy⟩ := mem_sUnionSet_iff.mp h.down
      ⟨y, ⟨⟨hyx⟩, ⟨hzy⟩⟩⟩
  invFun m :=
    ⟨mem_sUnionSet_iff.mpr <|
      let ⟨y, ⟨⟨hyx⟩, ⟨hzy⟩⟩⟩ := m.exists
      ⟨y, hyx, hzy⟩⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem sUnionSet_empty {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    sUnionSet (∅ : IterSet U T) = ∅ := by
  rw [IterSet.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨y, hy0, _⟩ := mem_sUnionSet_iff.mp hz
  exact IterSet.notMem_empty y hy0

@[simp]
theorem sUnionSet_singletonSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : sUnionSet (singletonSet x) = x := by
  ext z
  simp only [mem_sUnionSet_iff, mem_singletonSet_iff, exists_eq_left]

/-- Binary union `x ∪ y := sUnionSet (upair x y)` of two iterative sets. -/
noncomputable def bunionSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) : IterSet U T :=
  sUnionSet (upair x y)

/-- Definitional unfolding of `bunionSet`. -/
theorem bunionSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) : bunionSet x y = sUnionSet (upair x y) := rfl

@[simp, grind =]
theorem mem_bunionSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y z : IterSet U T} : z ∈ bunionSet x y ↔ z ∈ x ∨ z ∈ y := by
  rw [bunionSet_def, mem_sUnionSet_iff]
  constructor
  · rintro ⟨w, hw, hzw⟩
    rcases mem_upair_iff.mp hw with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr hzw
  · rintro (hzx | hzy)
    · exact ⟨x, mem_upair_left x y, hzx⟩
    · exact ⟨y, mem_upair_right x y, hzy⟩

/-- Multiset singleton `{x}_M := sup (unitCode U T) (fun _ ↦ x)`. -/
noncomputable def multisetSing {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterMultiset U T) : IterMultiset U T :=
  IterMultiset.sup (unitCode U T) (Function.const _ x)

/-- Definitional unfolding of `multisetSing`. -/
theorem multisetSing_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterMultiset U T) :
    multisetSing x = IterMultiset.sup (unitCode U T) (Function.const _ x) := rfl

/-- Multiset unordered pair `{x, y}_M := sup (twoCode U T) (Bool.rec x y ∘ twoEquiv U T)`. -/
noncomputable def multisetPair {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterMultiset U T) : IterMultiset U T :=
  IterMultiset.sup (twoCode U T) (fun i ↦ Bool.rec x y (twoEquiv U T i))

/-- Definitional unfolding of `multisetPair`. -/
theorem multisetPair_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterMultiset U T) :
    multisetPair x y = IterMultiset.sup (twoCode U T) (fun i ↦ Bool.rec x y (twoEquiv U T i)) :=
  rfl

/-- Wiener ordered pair `⟨x, y⟩_M := {{{x}_M, ∅_M}_M, {{y}_M}_M}_M` on iterative multisets. -/
noncomputable def multisetOPair {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterMultiset U T) : IterMultiset U T :=
  multisetPair (multisetPair (multisetSing x) (emptyMultiset U T))
    (multisetSing (multisetSing y))

/-- Definitional unfolding of `multisetOPair`. -/
theorem multisetOPair_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterMultiset U T) :
    multisetOPair x y =
      multisetPair (multisetPair (multisetSing x) (emptyMultiset U T))
        (multisetSing (multisetSing y)) := rfl

/-- Equivalence `MultisetEq (multisetSing x) (multisetSing y) ≃ MultisetEq x y`. -/
noncomputable def multisetSingEqEquiv {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterMultiset U T) :
    MultisetEq (multisetSing x) (multisetSing y) ≃ MultisetEq x y :=
  (multisetEqSupEquiv (unitCode U T) (unitCode U T)
    (Function.const _ x) (Function.const _ y)).trans
    { toFun := fun s ↦ s.2 default
      invFun := fun p ↦ ⟨Equiv.refl _, fun _ ↦ p⟩
      left_inv := fun ⟨α, h⟩ ↦ by
        dsimp only
        have hα : α = Equiv.refl _ := Equiv.ext fun i ↦ Subsingleton.elim (α i) i
        subst hα
        let h' : T (unitCode U T) → MultisetEq x y := h
        exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ congrArg h' (Subsingleton.elim default i)))
      right_inv := fun _ ↦ rfl }

@[simp]
theorem multisetSing_inj {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y : IterMultiset U T} : multisetSing x = multisetSing y ↔ x = y := by
  rw [← nonempty_multisetEq_iff_eq, (multisetSingEqEquiv x y).nonempty_congr,
    nonempty_multisetEq_iff_eq]

/-- No multiset equality exists between a unary multiset `{x}_M` and `∅_M`. -/
theorem isEmpty_multisetEq_sing_empty {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterMultiset U T) : IsEmpty (MultisetEq (multisetSing x) (emptyMultiset U T)) :=
  ⟨fun p ↦ by
    obtain ⟨α, _⟩ := multisetEqSupEquiv (unitCode U T)
      (IsTypeUniverse.emptyCode (U := U) (T := T))
      (Function.const _ x) (emptyElim U T (IterMultiset U T)) p
    exact isEmptyElim (α default)⟩

/-- No multiset equality exists between a binary pair `{u, v}_M` and a unary multiset `{w}_M`. -/
theorem isEmpty_multisetEq_pair_sing {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (u v w : IterMultiset U T) : IsEmpty (MultisetEq (multisetPair u v) (multisetSing w)) :=
  ⟨fun p ↦ by
    obtain ⟨α, _⟩ := multisetEqSupEquiv (twoCode U T) (unitCode U T)
      (fun i ↦ Bool.rec u v (twoEquiv U T i)) (Function.const _ w) p
    let i₀ := (twoEquiv U T).symm false
    let i₁ := (twoEquiv U T).symm true
    have hi : i₀ = i₁ := α.injective (Subsingleton.elim (α i₀) (α i₁))
    exact Bool.false_ne_true (by simpa [i₀, i₁] using congrArg (twoEquiv U T) hi)⟩

/-- Transport `MultisetEq` along equalities of its left and right arguments. -/
def multisetEqCongr {U : Type u} {T : U → Type v} {a₁ a₂ b₁ b₂ : IterMultiset U T}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : MultisetEq a₁ b₁ ≃ MultisetEq a₂ b₂ :=
  ha ▸ hb ▸ Equiv.refl _

@[simp]
theorem multisetEqCongr_symm_apply {U : Type u} {T : U → Type v}
    {a₁ a₂ b₁ b₂ : IterMultiset U T} (ha : a₁ = a₂) (hb : b₁ = b₂) (p : MultisetEq a₂ b₂) :
    multisetEqCongr ha hb (multisetEqCongr ha.symm hb.symm p) = p := by
  subst ha
  subst hb
  rfl

/-- Any arity permutation witnessing equality of `multisetPair u₁ v₁` and `multisetPair u₂ v₂`
must be `Equiv.refl` whenever `MultisetEq u₁ v₂` is empty. -/
theorem twoCode_perm_eq_refl_of_isEmpty_cross {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] {u₁ v₁ u₂ v₂ : IterMultiset U T}
    (hcross : IsEmpty (MultisetEq u₁ v₂))
    (α : Equiv.Perm (T (twoCode U T)))
    (h : ∀ i : T (twoCode U T),
      MultisetEq (Bool.rec u₁ v₁ (twoEquiv U T i)) (Bool.rec u₂ v₂ (twoEquiv U T (α i)))) :
    α = Equiv.refl (T (twoCode U T)) := by
  let e := twoEquiv U T
  have h₀ : e (α (e.symm false)) = false := by
    cases hb : e (α (e.symm false))
    · rfl
    · have hi := h (e.symm false)
      have hcast := multisetEqCongr
        (congrArg (Bool.rec (motive := fun _ ↦ IterMultiset U T) u₁ v₁) (e.apply_symm_apply false))
        (congrArg (Bool.rec (motive := fun _ ↦ IterMultiset U T) u₂ v₂) hb) hi
      exact False.elim (hcross.false hcast)
  have hα₀ : α (e.symm false) = e.symm false :=
    e.injective (h₀.trans (e.apply_symm_apply false).symm)
  have h₁ : e (α (e.symm true)) = true := by
    cases hb : e (α (e.symm true))
    · have heq : α (e.symm true) = α (e.symm false) := e.injective (hb.trans h₀.symm)
      have htf : e.symm true = e.symm false := α.injective heq
      exact False.elim (Bool.false_ne_true
        ((e.apply_symm_apply false).symm.trans
          ((congrArg e htf.symm).trans (e.apply_symm_apply true))))
    · rfl
  have hα₁ : α (e.symm true) = e.symm true :=
    e.injective (h₁.trans (e.apply_symm_apply true).symm)
  ext i
  have hi : i = e.symm (e i) := (e.symm_apply_apply i).symm
  rw [hi]
  cases e i
  · exact hα₀
  · exact hα₁

/-- Diagonal decomposition `MultisetEq (multisetPair u₁ v₁) (multisetPair u₂ v₂) ≃
MultisetEq u₁ u₂ × MultisetEq v₁ v₂` whenever the cross-term `MultisetEq u₁ v₂` is empty. -/
noncomputable def multisetPairEqEquivOfIsEmptyCross {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] {u₁ v₁ u₂ v₂ : IterMultiset U T}
    (hcross : IsEmpty (MultisetEq u₁ v₂)) :
    MultisetEq (multisetPair u₁ v₁) (multisetPair u₂ v₂) ≃
      MultisetEq u₁ u₂ × MultisetEq v₁ v₂ :=
  let e := twoEquiv U T
  let P : Bool → Type (max u v) := fun b ↦ MultisetEq (Bool.rec u₁ v₁ b) (Bool.rec u₂ v₂ b)
  let f₁ : T (twoCode U T) → IterMultiset U T := fun i ↦ Bool.rec u₁ v₁ (e i)
  let f₂ : T (twoCode U T) → IterMultiset U T := fun i ↦ Bool.rec u₂ v₂ (e i)
  let eRefl : (Σ α : Equiv.Perm (T (twoCode U T)), ∀ i, MultisetEq (f₁ i) (f₂ (α i))) ≃
      (∀ i : T (twoCode U T), P (e i)) :=
    { toFun := fun ⟨α, h⟩ i ↦ by
        have hα : α = Equiv.refl _ := twoCode_perm_eq_refl_of_isEmpty_cross hcross α h
        have hi := h i
        dsimp only [f₁, f₂] at hi
        rw [hα] at hi
        exact hi
      invFun := fun k ↦ ⟨Equiv.refl _, k⟩
      left_inv := fun ⟨α, h⟩ ↦ by
        dsimp only
        have hα : α = Equiv.refl _ := twoCode_perm_eq_refl_of_isEmpty_cross hcross α h
        subst hα
        rfl
      right_inv := fun _ ↦ rfl }
  (multisetEqCongr (multisetPair_def u₁ v₁) (multisetPair_def u₂ v₂)).trans <|
    (multisetEqSupEquiv (twoCode U T) (twoCode U T) f₁ f₂).trans <|
      eRefl.trans <|
        (Equiv.piCongrLeft' P e.symm).symm.trans
          { toFun := fun k ↦ (k false, k true)
            invFun := fun pq b ↦ Bool.casesOn b pq.1 pq.2
            left_inv := fun k ↦ funext fun b ↦ by cases b <;> rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Proof-relevant ordered-pair identity characterization
`MultisetEq (multisetOPair x y) (multisetOPair x' y') ≃ MultisetEq x x' × MultisetEq y y'`. -/
noncomputable def multisetOPairEqEquiv {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y x' y' : IterMultiset U T) :
    MultisetEq (multisetOPair x y) (multisetOPair x' y') ≃
      MultisetEq x x' × MultisetEq y y' :=
  (multisetPairEqEquivOfIsEmptyCross
    (isEmpty_multisetEq_pair_sing (multisetSing x) (emptyMultiset U T) (multisetSing y'))).trans <|
    Equiv.prodCongr
      ((multisetPairEqEquivOfIsEmptyCross (isEmpty_multisetEq_sing_empty x)).trans <|
        (show (MultisetEq (multisetSing x) (multisetSing x') ×
              MultisetEq (emptyMultiset U T) (emptyMultiset U T)) ≃
            MultisetEq (multisetSing x) (multisetSing x') from
          { toFun := Prod.fst
            invFun := fun p ↦ (p, default)
            left_inv := fun ⟨_, q⟩ ↦ Prod.ext rfl (Subsingleton.elim default q)
            right_inv := fun _ ↦ rfl }).trans
          (multisetSingEqEquiv x x'))
      ((multisetSingEqEquiv (multisetSing y) (multisetSing y')).trans
        (multisetSingEqEquiv y y'))

@[simp]
theorem multisetOPair_inj {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y x' y' : IterMultiset U T} :
    multisetOPair x y = multisetOPair x' y' ↔ x = x' ∧ y = y' := by
  rw [← nonempty_multisetEq_iff_eq, (multisetOPairEqEquiv x y x' y').nonempty_congr, nonempty_prod,
    nonempty_multisetEq_iff_eq, nonempty_multisetEq_iff_eq]

/-- `multisetSing x` is an iterative set if and only if `x` is an iterative set. -/
@[simp]
theorem isIterSet_multisetSing_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterMultiset U T) : IsIterSet (multisetSing x) ↔ IsIterSet x := by
  rw [multisetSing_def, isIterSet_sup_iff_injective]
  exact ⟨fun h ↦ h.2 default, fun hx ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ hx⟩⟩

/-- `multisetPair x y` is an iterative set if and only if `x ≠ y`, `IsIterSet x`, and
`IsIterSet y`. -/
theorem isIterSet_multisetPair_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterMultiset U T) :
    IsIterSet (multisetPair x y) ↔ x ≠ y ∧ IsIterSet x ∧ IsIterSet y := by
  rw [multisetPair_def, isIterSet_sup_iff_injective]
  let e := twoEquiv U T
  constructor
  · rintro ⟨hinj, hch⟩
    refine ⟨fun hxy ↦ ?_, ?_, ?_⟩
    · have hi : e.symm false = e.symm true := by
        apply hinj
        simp [e, hxy]
      exact Bool.false_ne_true (by simpa [e] using congrArg e hi)
    · simpa [e] using hch (e.symm false)
    · simpa [e] using hch (e.symm true)
  · rintro ⟨hne, hx, hy⟩
    refine ⟨fun i₁ i₂ h ↦ ?_, fun i ↦ ?_⟩
    · dsimp only at h
      apply e.injective
      cases h₁ : e i₁ <;> cases h₂ : e i₂
      · rfl
      · have hxy : x = y := by simpa [e, h₁, h₂] using h
        exact False.elim (hne hxy)
      · have hyx : y = x := by simpa [e, h₁, h₂] using h
        exact False.elim (hne hyx.symm)
      · rfl
    · cases hi : e i
      · exact hx
      · exact hy

/-- Wiener's ordered pair `multisetOPair x y` is an iterative set if and only if both `x` and `y`
are iterative sets. -/
@[simp]
theorem isIterSet_multisetOPair_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterMultiset U T) :
    IsIterSet (multisetOPair x y) ↔ IsIterSet x ∧ IsIterSet y := by
  have hne₁ : multisetSing x ≠ emptyMultiset U T := fun h ↦
    (isEmpty_multisetEq_sing_empty x).false (nonempty_multisetEq_iff_eq.mpr h).some
  have hne₂ : multisetPair (multisetSing x) (emptyMultiset U T) ≠
      multisetSing (multisetSing y) := fun h ↦
    (isEmpty_multisetEq_pair_sing (multisetSing x) (emptyMultiset U T) (multisetSing y)).false
      (nonempty_multisetEq_iff_eq.mpr h).some
  rw [multisetOPair_def, isIterSet_multisetPair_iff, isIterSet_multisetPair_iff,
    isIterSet_multisetSing_iff, isIterSet_multisetSing_iff, isIterSet_multisetSing_iff]
  exact ⟨fun ⟨_, ⟨_, hx, _⟩, hy⟩ ↦ ⟨hx, hy⟩,
    fun ⟨hx, hy⟩ ↦ ⟨hne₂, ⟨hne₁, hx, isIterSet_emptyMultiset⟩, hy⟩⟩

/-- Wiener ordered pair `opair x y := ⟨x, y⟩` on `IterSet U T`. -/
noncomputable def opair {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) : IterSet U T :=
  ⟨multisetOPair x.val y.val, (isIterSet_multisetOPair_iff x.val y.val).mpr
    ⟨x.isIterSet_val, y.isIterSet_val⟩⟩

/-- Definitional unfolding of `opair`. -/
theorem opair_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) :
    opair x y = ⟨multisetOPair x.val y.val, (isIterSet_multisetOPair_iff x.val y.val).mpr
      ⟨x.isIterSet_val, y.isIterSet_val⟩⟩ := rfl

@[simp, grind =]
theorem val_opair {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) : (opair x y).val = multisetOPair x.val y.val := rfl

@[simp]
theorem val_singletonSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x : IterSet U T) : (singletonSet x).val = multisetSing x.val := by
  have hset : IsIterSet (multisetSing x.val) :=
    (isIterSet_multisetSing_iff x.val).mpr x.isIterSet_val
  let s : IterSet U T := ⟨multisetSing x.val, hset⟩
  suffices h : singletonSet x = s from congrArg IterSet.val h
  ext z
  rw [mem_singletonSet_iff, IterSet.mem_def]
  change z = x ↔ Nonempty (MultisetMem z.val (multisetSing x.val))
  rw [multisetSing_def, nonempty_multisetMem_sup_iff]
  exact ⟨fun h ↦ ⟨default, congrArg IterSet.val h.symm⟩,
    fun ⟨_, h⟩ ↦ IterSet.val_inj.mp h.symm⟩

/-- When `x ≠ y`, the underlying multiset of `upair x y` agrees with `multisetPair x.val y.val`. -/
theorem val_upair_of_ne {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y : IterSet U T} (hne : x ≠ y) :
    (upair x y).val = multisetPair x.val y.val := by
  have hvalne : x.val ≠ y.val := fun h ↦ hne (IterSet.val_inj.mp h)
  have hset : IsIterSet (multisetPair x.val y.val) :=
    (isIterSet_multisetPair_iff x.val y.val).mpr ⟨hvalne, x.isIterSet_val, y.isIterSet_val⟩
  let s : IterSet U T := ⟨multisetPair x.val y.val, hset⟩
  suffices h : upair x y = s from congrArg IterSet.val h
  ext z
  rw [mem_upair_iff, IterSet.mem_def]
  change (z = x ∨ z = y) ↔ Nonempty (MultisetMem z.val (multisetPair x.val y.val))
  rw [multisetPair_def, nonempty_multisetMem_sup_iff, (twoEquiv U T).exists_congr_left]
  simp only [Equiv.apply_symm_apply]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl (IterSet.val_inj.mp hb.symm)
    · exact Or.inr (IterSet.val_inj.mp hb.symm)

/-- Set-level Wiener formula `opair x y = {{{x}, ∅}, {{y}}}` in terms of `upair` and
`singletonSet`. -/
theorem opair_eq {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterSet U T) :
    opair x y = upair (upair (singletonSet x) ∅) (singletonSet (singletonSet y)) := by
  apply IterSet.val_inj.mp
  have hne₁ : singletonSet x ≠ ∅ := singletonSet_ne_empty x
  have hne₂ : upair (singletonSet x) ∅ ≠ singletonSet (singletonSet y) := by
    intro h
    have h0 : (∅ : IterSet U T) ∈ singletonSet (singletonSet y) :=
      h ▸ mem_upair_right (singletonSet x) ∅
    exact empty_ne_singletonSet y (mem_singletonSet_iff.mp h0)
  rw [val_opair, val_upair_of_ne hne₂, val_upair_of_ne hne₁, val_singletonSet, val_singletonSet,
    val_singletonSet, IterSet.val_empty, multisetOPair_def]

@[simp, grind =]
theorem opair_inj {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y x' y' : IterSet U T} :
    opair x y = opair x' y' ↔ x = x' ∧ y = y' := by
  rw [← IterSet.val_inj, val_opair, val_opair, multisetOPair_inj, IterSet.val_inj, IterSet.val_inj]

/-- `opair` is an ordered pairing operation (`IsOrderedPairOp`) on `IterSet U T`. -/
theorem isOrderedPairOp_opair {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    IsOrderedPairOp (@opair U T _) :=
  isOrderedPairOp_iff.mpr fun _ _ _ _ h ↦ opair_inj.mp h

/-- Binary multiset union `x ∪_M y` summing occurrences of `x` and `y`. -/
noncomputable def multisetBUnion {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y : IterMultiset U T) : IterMultiset U T :=
  let ax := (IterMultiset.exists_sup x).choose
  let fx := (IterMultiset.exists_sup x).choose_spec.choose
  let ay := (IterMultiset.exists_sup y).choose
  let fy := (IterMultiset.exists_sup y).choose_spec.choose
  IterMultiset.sup (IsTypeUniverse.sumCode T ax ay)
    (fun k ↦ (IsTypeUniverse.sumEquiv ax ay k).elim fx fy)

/-- Occurrence decomposition
`MultisetMem z (multisetBUnion x y) ≃ MultisetMem z x ⊕ MultisetMem z y`. -/
noncomputable def multisetMemBUnionEquiv {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (x y z : IterMultiset U T) :
    MultisetMem z (multisetBUnion x y) ≃ MultisetMem z x ⊕ MultisetMem z y := by
  let ax := (IterMultiset.exists_sup x).choose
  let fx := (IterMultiset.exists_sup x).choose_spec.choose
  have hx : x = IterMultiset.sup ax fx := (IterMultiset.exists_sup x).choose_spec.choose_spec
  let ay := (IterMultiset.exists_sup y).choose
  let fy := (IterMultiset.exists_sup y).choose_spec.choose
  have hy : y = IterMultiset.sup ay fy := (IterMultiset.exists_sup y).choose_spec.choose_spec
  refine (multisetMemSupEquiv z (IsTypeUniverse.sumCode T ax ay)
    (fun k ↦ (IsTypeUniverse.sumEquiv ax ay k).elim fx fy)).trans ?_
  refine ((Equiv.sigmaCongrLeft (IsTypeUniverse.sumEquiv ax ay).symm).symm.trans ?_)
  let F : ∀ s : T ax ⊕ T ay,
      MultisetEq ((IsTypeUniverse.sumEquiv ax ay
        ((IsTypeUniverse.sumEquiv ax ay).symm s)).elim fx fy) z ≃
        s.elim (fun i ↦ MultisetEq (fx i) z) (fun j ↦ MultisetEq (fy j) z) := fun s ↦ by
    rw [(IsTypeUniverse.sumEquiv ax ay).apply_symm_apply]
    cases s <;> exact Equiv.refl _
  have hsum :
      (Σ s : T ax ⊕ T ay,
          MultisetEq ((IsTypeUniverse.sumEquiv ax ay
            ((IsTypeUniverse.sumEquiv ax ay).symm s)).elim fx fy) z) ≃
        (Σ i : T ax, MultisetEq (fx i) z) ⊕ (Σ j : T ay, MultisetEq (fy j) z) :=
    (Equiv.sigmaCongrRight F).trans
      (Equiv.sumSigmaDistrib (fun s : T ax ⊕ T ay ↦
        s.elim (fun i ↦ MultisetEq (fx i) z) (fun j ↦ MultisetEq (fy j) z)))
  refine hsum.trans (Equiv.sumCongr ?_ ?_)
  · exact (multisetMemSupEquiv z ax fx).symm.trans (hx ▸ Equiv.refl _)
  · exact (multisetMemSupEquiv z ay fy).symm.trans (hy ▸ Equiv.refl _)

@[simp]
theorem nonempty_multisetMem_bunion_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {x y z : IterMultiset U T} :
    Nonempty (MultisetMem z (multisetBUnion x y)) ↔
      Nonempty (MultisetMem z x) ∨ Nonempty (MultisetMem z y) := by
  rw [(multisetMemBUnionEquiv x y z).nonempty_congr, nonempty_sum]

/-- Von Neumann finite ordinal sequence `natIterSet : ℕ → IterSet U T` (`0 ↦ ∅`,
`n + 1 ↦ n ∪ {n}`). -/
noncomputable def natIterSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    ℕ → IterSet U T
  | 0 => ∅
  | n + 1 => bunionSet (natIterSet n) (singletonSet (natIterSet n))

@[simp]
theorem natIterSet_zero {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    natIterSet (U := U) (T := T) 0 = ∅ := rfl

/-- Successor unfolding of `natIterSet`. -/
theorem natIterSet_succ {U : Type u} {T : U → Type v} [IsTypeUniverse U T] (n : ℕ) :
    natIterSet (U := U) (T := T) (n + 1) =
      bunionSet (natIterSet n) (singletonSet (natIterSet n)) := rfl

@[simp]
theorem mem_natIterSet_succ_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {n : ℕ} {z : IterSet U T} :
    z ∈ natIterSet (U := U) (T := T) (n + 1) ↔ z ∈ natIterSet n ∨ z = natIterSet n := by
  rw [natIterSet_succ, mem_bunionSet_iff, mem_singletonSet_iff]

private lemma mem_trans_natIterSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    ∀ {n : ℕ} {x y : IterSet U T}, x ∈ y → y ∈ natIterSet (U := U) (T := T) n → x ∈ natIterSet n
  | 0, _, y, _, hy => False.elim (IterSet.notMem_empty y hy)
  | n + 1, _, _, hxy, hy => by
    rcases mem_natIterSet_succ_iff.mp hy with hyn | rfl
    · exact mem_natIterSet_succ_iff.mpr (Or.inl (mem_trans_natIterSet hxy hyn))
    · exact mem_natIterSet_succ_iff.mpr (Or.inl hxy)

private lemma natIterSet_mem_of_lt {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {m : ℕ} : ∀ {n : ℕ}, m < n → natIterSet (U := U) (T := T) m ∈ natIterSet n
  | 0, h => False.elim (Nat.not_lt_zero m h)
  | n + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact mem_natIterSet_succ_iff.mpr (Or.inl (natIterSet_mem_of_lt hlt))
    · exact mem_natIterSet_succ_iff.mpr (Or.inr rfl)

@[simp]
theorem natIterSet_mem_natIterSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {m n : ℕ} : natIterSet (U := U) (T := T) m ∈ natIterSet n ↔ m < n := by
  refine ⟨fun hmem ↦ ?_, natIterSet_mem_of_lt⟩
  by_contra hnotlt
  rcases Nat.eq_or_lt_of_not_lt hnotlt with rfl | hgt
  · exact IterSet.mem_irrefl (natIterSet m) hmem
  · exact IterSet.mem_irrefl (natIterSet n)
      (mem_trans_natIterSet (natIterSet_mem_of_lt hgt) hmem)

/-- `natIterSet` is injective over every Tarski universe `(U, T)`. -/
theorem natIterSet_injective {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    Function.Injective (natIterSet (U := U) (T := T)) := fun m n h ↦ by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hm : natIterSet (U := U) (T := T) m ∈ natIterSet n :=
      natIterSet_mem_natIterSet_iff.mpr hlt
    rw [h] at hm
    exact False.elim (IterSet.mem_irrefl _ hm)
  · rfl
  · have hn : natIterSet (U := U) (T := T) n ∈ natIterSet m :=
      natIterSet_mem_natIterSet_iff.mpr hgt
    rw [← h] at hn
    exact False.elim (IterSet.mem_irrefl _ hn)

@[simp]
theorem natIterSet_inj {U : Type u} {T : U → Type v} [IsTypeUniverse U T] {m n : ℕ} :
    natIterSet (U := U) (T := T) m = natIterSet n ↔ m = n :=
  natIterSet_injective.eq_iff

/-- `IterSet U T` is infinite over every Tarski universe `(U, T)` (including `(ℕ, Fin)`). -/
instance instInfiniteIterSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    Infinite (IterSet U T) :=
  Infinite.of_injective natIterSet natIterSet_injective

/-- Multiset natural-number sequence `N : ℕ → IterMultiset U T` defined recursively by
`N 0 = ∅_M` and `N (n + 1) = N n ∪_M {N n}_M`. -/
noncomputable def natMultiset {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    ℕ → IterMultiset U T
  | 0 => emptyMultiset U T
  | n + 1 => multisetBUnion (natMultiset n) (multisetSing (natMultiset n))

@[simp]
theorem val_natIterSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    ∀ n : ℕ, (natIterSet (U := U) (T := T) n).val = natMultiset n
  | 0 => IterSet.val_empty
  | n + 1 => by
    have ih := val_natIterSet (U := U) (T := T) n
    symm
    rw [← nonempty_multisetEq_iff_eq]
    refine ⟨(multisetExtensionalityOfIsIterSet (natIterSet (n + 1)).isIterSet_val).symm fun z ↦ ?_⟩
    change MultisetMem z (multisetBUnion (natMultiset n) (multisetSing (natMultiset n))) ≃
      MultisetMem z (natIterSet (n + 1)).val
    rw [← ih]
    have hSubSing : Subsingleton (MultisetMem z (multisetSing (natIterSet n).val)) := by
      refine @Equiv.subsingleton _ _ (multisetMemSupEquiv z (unitCode U T)
        (Function.const _ (natIterSet n).val)) ⟨fun ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ ↦ ?_⟩
      have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      have hz : IsIterSet z := p₁.eq ▸ (natIterSet n).isIterSet_val
      have hSubEq : Subsingleton (MultisetEq (natIterSet n).val z) :=
        instSubsingletonMultisetEqVal (natIterSet n) ⟨z, hz⟩
      exact congrArg (Sigma.mk i₁) (@Subsingleton.elim _ hSubEq p₁ p₂)
    have hDisj : MultisetMem z (natIterSet n).val →
        MultisetMem z (multisetSing (natIterSet n).val) → False := by
      intro m₁ m₂
      obtain ⟨_, p⟩ := multisetMemSupEquiv z (unitCode U T)
        (Function.const _ (natIterSet n).val) m₂
      have hzeq : z = (natIterSet n).val := p.eq.symm
      subst hzeq
      exact IterSet.mem_irrefl (natIterSet n) (IterSet.mem_def.mpr ⟨m₁⟩)
    have hSubLHS : Subsingleton
        (MultisetMem z (multisetBUnion (natIterSet n).val (multisetSing (natIterSet n).val))) := by
      refine @Equiv.subsingleton _ _
        (multisetMemBUnionEquiv (natIterSet n).val (multisetSing (natIterSet n).val) z) ⟨?_⟩
      rintro (a₁ | b₁) (a₂ | b₂)
      · exact congrArg Sum.inl (Subsingleton.elim a₁ a₂)
      · exact False.elim (hDisj a₁ b₂)
      · exact False.elim (hDisj a₂ b₁)
      · exact congrArg Sum.inr (Subsingleton.elim b₁ b₂)
    have hiff :
        Nonempty
            (MultisetMem z (multisetBUnion (natIterSet n).val (multisetSing (natIterSet n).val))) ↔
          Nonempty (MultisetMem z (natIterSet (n + 1)).val) := by
      rw [nonempty_multisetMem_bunion_iff, multisetSing_def, nonempty_multisetMem_sup_iff]
      simp only [Function.const_apply]
      have hex : (∃ _ : T (unitCode U T), (natIterSet n).val = z) ↔ z = (natIterSet n).val :=
        ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨default, h.symm⟩⟩
      rw [hex]
      constructor
      · rintro (hz | rfl)
        · have hsetz : IsIterSet z := (natIterSet n).isIterSet_val.of_multisetMem hz.some
          have hmem : (⟨z, hsetz⟩ : IterSet U T) ∈ natIterSet (n + 1) :=
            mem_natIterSet_succ_iff.mpr (Or.inl (IterSet.mem_def.mpr hz))
          exact IterSet.mem_def.mp hmem
        · exact IterSet.mem_def.mp (mem_natIterSet_succ_iff.mpr (Or.inr rfl))
      · intro hz
        have hsetz : IsIterSet z := (natIterSet (n + 1)).isIterSet_val.of_multisetMem hz.some
        rcases mem_natIterSet_succ_iff.mp (IterSet.mem_def.mpr hz : (⟨z, hsetz⟩ : IterSet U T) ∈ _)
          with hzn | hzeq
        · exact Or.inl (IterSet.mem_def.mp hzn)
        · exact Or.inr (congrArg IterSet.val hzeq)
    exact
      { toFun := fun m ↦ (hiff.mp ⟨m⟩).some
        invFun := fun m ↦ (hiff.mpr ⟨m⟩).some
        left_inv := fun _ ↦ @Subsingleton.elim _ hSubLHS _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Every multiset natural number `natMultiset n` is an iterative set. -/
theorem isIterSet_natMultiset {U : Type u} {T : U → Type v} [IsTypeUniverse U T] (n : ℕ) :
    IsIterSet (natMultiset (U := U) (T := T) n) :=
  val_natIterSet (U := U) (T := T) n ▸ (natIterSet n).isIterSet_val

/-- Multiset natural-numbers object `omegaMultiset U T := sup natCode (N ∘ natEquiv)`. -/
noncomputable def omegaMultiset (U : Type u) (T : U → Type v)
    [IsTypeUniverse U T] [HasNatCode U T] : IterMultiset U T :=
  IterMultiset.sup (HasNatCode.natCode (U := U) (T := T))
    (fun i ↦ natMultiset (HasNatCode.natEquiv i))

/-- Definitional unfolding of `omegaMultiset`. -/
theorem omegaMultiset_def (U : Type u) (T : U → Type v)
    [IsTypeUniverse U T] [HasNatCode U T] :
    omegaMultiset U T =
      IterMultiset.sup (HasNatCode.natCode (U := U) (T := T))
        (fun i ↦ natMultiset (HasNatCode.natEquiv i)) := rfl

/-- `omegaMultiset U T` is an iterative set. -/
theorem isIterSet_omegaMultiset {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] [HasNatCode U T] :
    IsIterSet (omegaMultiset U T) := by
  rw [omegaMultiset_def, isIterSet_sup_iff_injective]
  refine ⟨fun i₁ i₂ h ↦ ?_, fun i ↦ isIterSet_natMultiset (HasNatCode.natEquiv i)⟩
  dsimp only at h
  rw [← val_natIterSet, ← val_natIterSet, IterSet.val_inj, natIterSet_inj] at h
  exact HasNatCode.natEquiv.injective h

/-- The infinite iterative set `ω` collecting all finite von Neumann ordinals over a universe
equipped with `[HasNatCode U T]`. -/
noncomputable def omegaSet (U : Type u) (T : U → Type v)
    [IsTypeUniverse U T] [HasNatCode U T] : IterSet U T :=
  ⟨omegaMultiset U T, isIterSet_omegaMultiset⟩

/-- Definitional unfolding of `omegaSet`. -/
theorem omegaSet_def (U : Type u) (T : U → Type v)
    [IsTypeUniverse U T] [HasNatCode U T] :
    omegaSet U T = ⟨omegaMultiset U T, isIterSet_omegaMultiset⟩ := rfl

@[simp]
theorem val_omegaSet (U : Type u) (T : U → Type v) [IsTypeUniverse U T] [HasNatCode U T] :
    (omegaSet U T).val = omegaMultiset U T := rfl

@[simp, grind =]
theorem mem_omegaSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T] [HasNatCode U T]
    {z : IterSet U T} :
    z ∈ omegaSet U T ↔ ∃ n : ℕ, natIterSet n = z := by
  rw [IterSet.mem_def, val_omegaSet, omegaMultiset_def, nonempty_multisetMem_sup_iff,
    (HasNatCode.natEquiv (U := U) (T := T)).exists_congr_left]
  simp only [Equiv.apply_symm_apply]
  exact exists_congr fun n ↦ by rw [← val_natIterSet, IterSet.val_inj]

/-- Set-theoretic infinity characterization satisfied by `omegaSet U T`: a set belongs to
`omegaSet U T` if and only if it is empty or the successor `y ∪ {y}` of a member of
`omegaSet U T`. -/
theorem mem_omegaSet_iff_zero_or_succ {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] [HasNatCode U T] {z : IterSet U T} :
    z ∈ omegaSet U T ↔
      z = ∅ ∨ ∃ y ∈ omegaSet U T, ∀ w : IterSet U T, w ∈ z ↔ w ∈ y ∨ w = y := by
  rw [mem_omegaSet_iff]
  constructor
  · rintro ⟨_ | n, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨natIterSet n, mem_omegaSet_iff.mpr ⟨n, rfl⟩,
        fun w ↦ mem_natIterSet_succ_iff⟩
  · rintro (rfl | ⟨y, hy, hsucc⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨n, rfl⟩ := mem_omegaSet_iff.mp hy
      refine ⟨n + 1, IterSet.ext fun w ↦ ?_⟩
      rw [mem_natIterSet_succ_iff, hsucc w]

/-! ### 5. Subsection 6.5 — Replacement and Source Discrepancy on Unbounded Image -/

/-- Image set realizing relational replacement on `a : IterSet U T` for a `Prop`-valued functional
relation `P`. -/
noncomputable def replacementSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a : IterSet U T} {P : IterSet U T → IterSet U T → Prop}
    (h : ∀ x : IterSet U T, x ∈ a → ∃! y : IterSet U T, P x y) : IterSet U T :=
  imageSet a.indexCode fun i ↦
    (h (a.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩)).exists.choose

/-- Definitional unfolding of `replacementSet`. -/
theorem replacementSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a : IterSet U T} {P : IterSet U T → IterSet U T → Prop}
    (h : ∀ x : IterSet U T, x ∈ a → ∃! y : IterSet U T, P x y) :
    replacementSet h =
      imageSet a.indexCode fun i ↦
        (h (a.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩)).exists.choose := rfl

@[simp, grind =]
theorem mem_replacementSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a : IterSet U T} {P : IterSet U T → IterSet U T → Prop}
    {h : ∀ x : IterSet U T, x ∈ a → ∃! y : IterSet U T, P x y} {y : IterSet U T} :
    y ∈ replacementSet h ↔ ∃ x : IterSet U T, x ∈ a ∧ P x y := by
  rw [replacementSet_def, mem_imageSet_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : a.elemEmb i ∈ a := (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩
    exact ⟨a.elemEmb i, hi, (h (a.elemEmb i) hi).exists.choose_spec⟩
  · rintro ⟨x, hx, hPxy⟩
    obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hx
    exact ⟨i, (h (a.elemEmb i) hx).unique (h (a.elemEmb i) hx).exists.choose_spec hPxy⟩

/-- Relational replacement on `IterSet U T`. -/
theorem replacement {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : IterSet U T) (P : IterSet U T → IterSet U T → Prop)
    (h : ∀ x : IterSet U T, x ∈ a → ∃! y : IterSet U T, P x y) :
    ∃ b : IterSet U T, ∀ y : IterSet U T, y ∈ b ↔ ∃ x : IterSet U T, x ∈ a ∧ P x y :=
  ⟨replacementSet h, fun _ ↦ mem_replacementSet_iff⟩

/-- `(IterSet U T, ∈)` satisfies `HasRelationalReplacement` over every Tarski universe `(U, T)`. -/
theorem hasRelationalReplacement_iterSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    HasRelationalReplacement (IterSet U T) :=
  hasRelationalReplacement_iff.mpr fun a Q hQ ↦ replacement a Q hQ

/-- `Type`-valued mere-propositional relational replacement on `IterSet U T`, extracting the image
map `T a.indexCode → IterSet U T` via `mereExistsToSigma` on the unique-witness `Σ`-type. -/
theorem replacement_of_subsingleton {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : IterSet U T) (P : IterSet U T → IterSet U T → Type w)
    [hP : ∀ x y, Subsingleton (P x y)]
    (h : ∀ x : IterSet U T, x ∈ a →
      MereExists (fun y : IterSet U T ↦
        P x y × (∀ y' : IterSet U T, P x y' → PLift (y' = y)))) :
    ∃ b : IterSet U T, ∀ y : IterSet U T,
      Nonempty (PLift (y ∈ b) ≃ MereExists (fun x : IterSet U T ↦ PLift (x ∈ a) × P x y)) := by
  have hSubUnique : ∀ x : IterSet U T,
      Subsingleton (Σ y : IterSet U T,
        P x y × (∀ y' : IterSet U T, P x y' → PLift (y' = y))) := fun x ↦
    ⟨fun ⟨y₁, py₁, hu₁⟩ ⟨y₂, py₂, hu₂⟩ ↦ by
      have hy : y₁ = y₂ := (hu₂ y₁ py₁).down
      subst hy
      have hp : py₁ = py₂ := @Subsingleton.elim _ (hP x y₁) py₁ py₂
      subst hp
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subsingleton.elim hu₁ hu₂)))⟩
  let g : T a.indexCode → IterSet U T := fun i ↦
    (@mereExistsToSigma (IterSet U T) _ (hSubUnique (a.elemEmb i))
      (h (a.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩))).1
  let b := imageSet a.indexCode g
  refine ⟨b, fun y ↦ ?_⟩
  have hiff : y ∈ b ↔
      Nonempty (MereExists (fun x : IterSet U T ↦ PLift (x ∈ a) × P x y)) := by
    rw [mem_imageSet_iff, MereExists.nonempty_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : a.elemEmb i ∈ a := (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩
      let s := @mereExistsToSigma (IterSet U T) _ (hSubUnique (a.elemEmb i))
        (h (a.elemEmb i) hi)
      exact ⟨a.elemEmb i, ⟨⟨hi⟩, s.2.1⟩⟩
    · rintro ⟨x, ⟨⟨hx⟩, pxy⟩⟩
      obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hx
      let s := @mereExistsToSigma (IterSet U T) _ (hSubUnique (a.elemEmb i))
        (h (a.elemEmb i) hx)
      exact ⟨i, (s.2.2 y pxy).down.symm⟩
  exact ⟨{
    toFun := fun hy ↦ (hiff.mp hy.down).some
    invFun := fun m ↦ ⟨hiff.mpr ⟨m⟩⟩
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- No iterative set `b` can collect the unbounded range `∃ w : IterSet U T, z = F w` for arbitrary
`a : IterSet U T` and `F : IterSet U T → IterSet U T`: taking `a = ∅` and `F = id` would yield
`b ∈ b`, contradicting `IterSet.mem_irrefl`. -/
theorem not_unbounded_funReplacement (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    ¬ (IterSet U T → ∀ F : IterSet U T → IterSet U T,
      ∃ b : IterSet U T, ∀ z : IterSet U T, z ∈ b ↔ ∃ w : IterSet U T, z = F w) := by
  intro H
  obtain ⟨b, hb⟩ := H ∅ id
  exact IterSet.mem_irrefl b ((hb b).mpr ⟨b, rfl⟩)

/-- Domain-bounded functional replacement image
`funReplacementSet a F := imageSet a.indexCode (F ∘ a.elemEmb)`. -/
noncomputable def funReplacementSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : IterSet U T) (F : IterSet U T → IterSet U T) : IterSet U T :=
  imageSet a.indexCode fun i ↦ F (a.elemEmb i)

/-- Definitional unfolding of `funReplacementSet`. -/
theorem funReplacementSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : IterSet U T) (F : IterSet U T → IterSet U T) :
    funReplacementSet a F = imageSet a.indexCode fun i ↦ F (a.elemEmb i) := rfl

@[simp, grind =]
theorem mem_funReplacementSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a : IterSet U T} {F : IterSet U T → IterSet U T} {z : IterSet U T} :
    z ∈ funReplacementSet a F ↔ ∃ w : IterSet U T, w ∈ a ∧ z = F w := by
  rw [funReplacementSet_def, mem_imageSet_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨a.elemEmb i, (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩, hi.symm⟩
  · rintro ⟨w, hwa, rfl⟩
    obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb w a).mp hwa
    exact ⟨i, rfl⟩

/-- Repaired functional replacement theorem on `IterSet U T`: for every `a : IterSet U T` and
`F : IterSet U T → IterSet U T`, `funReplacementSet a F` collects the values `F w` over `w ∈ a`. -/
theorem funReplacement {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : IterSet U T) (F : IterSet U T → IterSet U T) :
    ∃ b : IterSet U T, ∀ z : IterSet U T, z ∈ b ↔ ∃ w : IterSet U T, w ∈ a ∧ z = F w :=
  ⟨funReplacementSet a F, fun _ ↦ mem_funReplacementSet_iff⟩

/-- `Type`-level equivalence `PLift (z ∈ funReplacementSet a F) ≃ MereExists ...` for functional
replacement. -/
noncomputable def pliftMemFunReplacementSetEquivMereExists {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] (a : IterSet U T) (F : IterSet U T → IterSet U T) (z : IterSet U T) :
    PLift (z ∈ funReplacementSet a F) ≃
      MereExists (fun w : IterSet U T ↦ PLift (w ∈ a) × PLift (z = F w)) where
  toFun hz :=
    MereExists.ofExists <|
      let ⟨w, hwa, hzw⟩ := mem_funReplacementSet_iff.mp hz.down
      ⟨w, ⟨⟨hwa⟩, ⟨hzw⟩⟩⟩
  invFun m :=
    ⟨mem_funReplacementSet_iff.mpr <|
      let ⟨w, ⟨⟨hwa⟩, ⟨hzw⟩⟩⟩ := m.exists
      ⟨w, hwa, hzw⟩⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

end Papers.arxiv_1612_05468

end
