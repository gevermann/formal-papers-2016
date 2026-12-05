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
# Exponentiation in Iterative Multisets and Iterative Sets

This module formalizes Section 6, Subsection 6.6 (`iterative-sets/myhill.tex`, lines 150–243,
building on the multiset operation and exponential constructions recalled from `arXiv:1610.08027`)
of Håkon Robbestad Gylterud's *From Multisets to Sets in Homotopy Type Theory*
(`arXiv:1612.05468v1`):

1. **Multiset operations and set-theoretic functions (`MultisetOperation`, `IterSetFun`,
   Lemma 6:11)**: the three-clause `Type`-valued operation space `MultisetOperation a b f` on
   `IterMultiset U T`, the set-theoretic function predicate `IterSetFun a b f`
   (`IsSetFunction opair a b f`) with `∃!` characterization `iterSetFun_iff_existsUnique`, mere
   propositionality `instSubsingletonMultisetOperationVal` on iterative sets, and the biimplication
   and type equivalence between `MultisetOperation a.val b.val f.val` and `IterSetFun a b f`
   (`nonempty_multisetOperation_iff_iterSetFun`, `multisetOperationEquivIterSetFun`).
2. **Multiset exponentials and iterative-set preservation (`multisetExp`, `iterSetGraph`,
   Lemma 6:12)**: well-defined descent of the arrow-coded multiset exponential `Exp` to
   `IterMultiset U T`, the `IterMultiset.sup` formula `multisetExp_sup`, injective graph
   representation `iterSetGraph` of type-theoretic maps `T a.indexCode → T b.indexCode`,
   preservation of `IsIterSet` by `multisetExp` (`isIterSet_multisetExp`), and multiset-exponential
   membership characterization `multisetMemExpEquivOperation`.
3. **Exponentiation in `IterSet U T` (`expSet`, Proposition 6:13)**: the exponential iterative set
   `expSet a b`, membership characterizations `c ∈ expSet a b ↔ IterSetFun a b c` and
   `IterSet.MemType c (expSet a b) ≃ PLift (IterSetFun a b c)`, the canonical equivalence
   `elemSubExpSetEquivFun` identifying members of `expSet a b` with functions
   `ElemSub (IterSet U T) a → ElemSub (IterSet U T) b`, and finite-ordinal cardinality formulas
   `natCard_elemSub_expSet_natIterSet` and `natCard_elemSub_expSet_two_two` (`|2^2| = 4`).

## Main declarations

* `Papers.arxiv_1612_05468.MultisetOperation`, `Papers.arxiv_1612_05468.IterSetFun`,
  `Papers.arxiv_1612_05468.iterSetFun_iff_existsUnique`,
  `Papers.arxiv_1612_05468.instSubsingletonMultisetOperationVal`,
  `Papers.arxiv_1612_05468.nonempty_multisetOperation_iff_iterSetFun`,
  `Papers.arxiv_1612_05468.multisetOperationEquivIterSetFun`.
* `Papers.arxiv_1612_05468.multisetExp`, `Papers.arxiv_1612_05468.multisetExp_sup`,
  `Papers.arxiv_1612_05468.iterSetGraph`, `Papers.arxiv_1612_05468.iterSetFun_iterSetGraph`,
  `Papers.arxiv_1612_05468.iterSetGraph_injective`,
  `Papers.arxiv_1612_05468.isIterSet_multisetExp`,
  `Papers.arxiv_1612_05468.multisetMemExpEquivOperation`.
* `Papers.arxiv_1612_05468.expSet`, `Papers.arxiv_1612_05468.mem_expSet_iff`,
  `Papers.arxiv_1612_05468.memTypeExpSetEquiv`, `Papers.arxiv_1612_05468.exponentiation`,
  `Papers.arxiv_1612_05468.exponentiationSigma`, `Papers.arxiv_1612_05468.elemSubExpSetEquivFun`,
  `Papers.arxiv_1612_05468.elemSubNatIterSetEquivFin`,
  `Papers.arxiv_1612_05468.natCard_elemSub_expSet_natIterSet`,
  `Papers.arxiv_1612_05468.natCard_elemSub_expSet_two_two`.

## Source correspondence

* Subsection 6.6 (`iterative-sets/myhill.tex`, lines 150–243, recalling `arXiv:1610.08027`):
  * Lemma 6:11 & Remark (`iterative-sets/myhill.tex`, lines 171–199): `MultisetOperation`,
    `IterSetFun`, `iterSetFun_iff_existsUnique`, `instSubsingletonMultisetOperationVal`,
    `nonempty_multisetOperation_iff_iterSetFun`, `multisetOperationEquivIterSetFun`.
  * Lemma 6:12 (`iterative-sets/myhill.tex`, lines 201–232): `multisetExp`, `multisetExp_sup`,
    `iterSetGraph`, `iterSetFun_iterSetGraph`, `iterSetGraph_injective`, `isIterSet_multisetExp`,
    `multisetMemExpEquivOperation`.
  * Proposition 6:13 & Function Space Equivalence (`iterative-sets/myhill.tex`, lines 152–155 and
    234–243): `expSet`, `mem_expSet_iff`, `memTypeExpSetEquiv`, `exponentiation`,
    `exponentiationSigma`, `elemSubExpSetEquivFun`, `natCard_elemSub_expSet_two_two`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_1612_05468

/-! ### 1. Multiset operations and iterative-set functions -/

/-- `Type`-valued multiset operation space `Operation_{a,b} f` consisting of:
1. ordered-pair decomposition of every occurrence `z ∈_M f`,
2. domain occurrence equivalence `x ∈_M a ≃ Σ y, ⟨x, y⟩_M ∈_M f` for every `x`, and
3. codomain membership `(Σ x, ⟨x, y⟩_M ∈_M f) → y ∈_M b` for every `y`. -/
def MultisetOperation {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b f : IterMultiset U T) : Type (max u v) :=
  (∀ z : IterMultiset U T, MultisetMem z f →
    Σ (x y : IterMultiset U T), MultisetEq z (multisetOPair x y)) ×
  (∀ x : IterMultiset U T,
    MultisetMem x a ≃ (Σ y : IterMultiset U T, MultisetMem (multisetOPair x y) f)) ×
  (∀ y : IterMultiset U T,
    (Σ x : IterMultiset U T, MultisetMem (multisetOPair x y) f) → MultisetMem y b)

/-- Definitional unfolding of `MultisetOperation`. -/
theorem multisetOperation_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b f : IterMultiset U T) :
    MultisetOperation a b f =
      ((∀ z : IterMultiset U T, MultisetMem z f →
        Σ (x y : IterMultiset U T), MultisetEq z (multisetOPair x y)) ×
      (∀ x : IterMultiset U T,
        MultisetMem x a ≃ (Σ y : IterMultiset U T, MultisetMem (multisetOPair x y) f)) ×
      (∀ y : IterMultiset U T,
        (Σ x : IterMultiset U T, MultisetMem (multisetOPair x y) f) → MultisetMem y b)) :=
  rfl

/-- First projection of `MultisetOperation`: every element occurrence in `f` is an ordered pair. -/
def MultisetOperation.pairDecomp {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b f : IterMultiset U T} (op : MultisetOperation a b f) :
    ∀ z : IterMultiset U T, MultisetMem z f →
      Σ (x y : IterMultiset U T), MultisetEq z (multisetOPair x y) :=
  op.1

/-- Second projection of `MultisetOperation`: fiberwise domain equivalence. -/
def MultisetOperation.domEquiv {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b f : IterMultiset U T} (op : MultisetOperation a b f) :
    ∀ x : IterMultiset U T,
      MultisetMem x a ≃ (Σ y : IterMultiset U T, MultisetMem (multisetOPair x y) f) :=
  op.2.1

/-- Third projection of `MultisetOperation`: codomain range inclusion. -/
def MultisetOperation.codMem {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b f : IterMultiset U T} (op : MultisetOperation a b f) :
    ∀ y : IterMultiset U T,
      (Σ x : IterMultiset U T, MultisetMem (multisetOPair x y) f) → MultisetMem y b :=
  op.2.2

/-- Set-theoretic function predicate `Fun a b f` on `IterSet U T`, defined as `IsSetFunction` with
respect to Wiener ordered pairs `opair`. -/
def IterSetFun {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b f : IterSet U T) : Prop :=
  IsSetFunction (@opair U T _) a b f

/-- Definitional unfolding of `IterSetFun`. -/
theorem iterSetFun_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b f : IterSet U T) :
    IterSetFun a b f = IsSetFunction (@opair U T _) a b f :=
  rfl

/-- Unfolded four-clause characterization of `IterSetFun a b f`. -/
theorem iterSetFun_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b f : IterSet U T} :
    IterSetFun a b f ↔
      (∀ z : IterSet U T, z ∈ f → ∃ x y : IterSet U T, z = opair x y) ∧
        (∀ x : IterSet U T, x ∈ a ↔ ∃ y : IterSet U T, opair x y ∈ f) ∧
        (∀ x y₁ y₂ : IterSet U T, opair x y₁ ∈ f → opair x y₂ ∈ f → y₁ = y₂) ∧
        (∀ x y : IterSet U T, opair x y ∈ f → y ∈ b) :=
  isSetFunction_iff

/-- Standard total-functional-relation characterization of `IterSetFun a b f` via bounded ordered
pairs and unique output existence `∃! y, opair x y ∈ f` for each `x ∈ a`. -/
theorem iterSetFun_iff_existsUnique {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b f : IterSet U T} :
    IterSetFun a b f ↔
      (∀ z ∈ f, ∃ x ∈ a, ∃ y ∈ b, z = opair x y) ∧
        (∀ x ∈ a, ∃! y : IterSet U T, opair x y ∈ f) := by
  rw [iterSetFun_iff]
  constructor
  · rintro ⟨hpair, hdom, huniq, hcod⟩
    refine ⟨fun z hzf ↦ ?_, fun x hxa ↦ ?_⟩
    · obtain ⟨x, y, rfl⟩ := hpair z hzf
      exact ⟨x, (hdom x).mpr ⟨y, hzf⟩, y, hcod x y hzf, rfl⟩
    · obtain ⟨y, hyf⟩ := (hdom x).mp hxa
      exact ⟨y, hyf, fun y' hy'f ↦ huniq x y' y hy'f hyf⟩
  · rintro ⟨hrel, hexu⟩
    refine ⟨fun z hzf ↦ ?_, fun x ↦ ⟨fun hxa ↦ ?_, fun ⟨y, hyf⟩ ↦ ?_⟩,
      fun x y₁ y₂ hy₁ hy₂ ↦ ?_, fun x y hyf ↦ ?_⟩
    · obtain ⟨x, _, y, _, rfl⟩ := hrel z hzf
      exact ⟨x, y, rfl⟩
    · obtain ⟨y, hyf, _⟩ := hexu x hxa
      exact ⟨y, hyf⟩
    · obtain ⟨x', hx'a, y', _, heq⟩ := hrel (opair x y) hyf
      obtain ⟨rfl, _⟩ := opair_inj.mp heq
      exact hx'a
    · obtain ⟨x', hx'a, y', _, heq⟩ := hrel (opair x y₁) hy₁
      obtain ⟨rfl, _⟩ := opair_inj.mp heq
      exact (hexu x hx'a).unique hy₁ hy₂
    · obtain ⟨x', _, y', hy'b, heq⟩ := hrel (opair x y) hyf
      obtain ⟨_, rfl⟩ := opair_inj.mp heq
      exact hy'b

private lemma subsingleton_pairDecomp_fiber {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {z : IterMultiset U T} (hz : IsIterSet z) :
    Subsingleton (Σ (x y : IterMultiset U T), MultisetEq z (multisetOPair x y)) :=
  ⟨fun ⟨x₁, y₁, p₁⟩ ⟨x₂, y₂, p₂⟩ ↦ by
    obtain ⟨hx, hy⟩ := multisetOPair_inj.mp (p₁.eq.symm.trans p₂.eq)
    subst hx
    subst hy
    have hset : IsIterSet (multisetOPair x₁ y₁) := p₁.eq ▸ hz
    have hSubEq : Subsingleton (MultisetEq z (multisetOPair x₁ y₁)) :=
      instSubsingletonMultisetEqVal ⟨z, hz⟩ ⟨multisetOPair x₁ y₁, hset⟩
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl
      (heq_of_eq (@Subsingleton.elim _ hSubEq p₁ p₂))))⟩

private lemma subsingleton_equiv_of_subsingleton_left {α β : Type*} [Subsingleton α] :
    Subsingleton (α ≃ β) :=
  ⟨fun e₁ e₂ ↦ by
    have hβ : Subsingleton β := @Equiv.subsingleton β α e₁.symm inferInstance
    exact Equiv.ext fun x ↦ @Subsingleton.elim β hβ (e₁ x) (e₂ x)⟩

/-- When `a, b, f : IterSet U T` are iterative sets, `MultisetOperation a.val b.val f.val` is a
mere proposition (`Subsingleton`). -/
instance instSubsingletonMultisetOperationVal {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b f : IterSet U T) :
    Subsingleton (MultisetOperation a.val b.val f.val) := by
  have h₁ : Subsingleton
      (∀ z : IterMultiset U T, MultisetMem z f.val →
        Σ (x y : IterMultiset U T), MultisetEq z (multisetOPair x y)) :=
    ⟨fun g₁ g₂ ↦ funext fun z ↦ funext fun mz ↦
      @Subsingleton.elim _ (subsingleton_pairDecomp_fiber (f.isIterSet_val.of_multisetMem mz))
        (g₁ z mz) (g₂ z mz)⟩
  have h₂ : Subsingleton
      (∀ x : IterMultiset U T,
        MultisetMem x a.val ≃
          (Σ y : IterMultiset U T, MultisetMem (multisetOPair x y) f.val)) :=
    ⟨fun g₁ g₂ ↦ funext fun x ↦
      @Subsingleton.elim _ subsingleton_equiv_of_subsingleton_left (g₁ x) (g₂ x)⟩
  have h₃ : Subsingleton
      (∀ y : IterMultiset U T,
        (Σ x : IterMultiset U T, MultisetMem (multisetOPair x y) f.val) →
          MultisetMem y b.val) :=
    inferInstance
  exact @instSubsingletonProd _ _ h₁ (@instSubsingletonProd _ _ h₂ h₃)

/-- For iterative sets `a, b, f : IterSet U T`, `MultisetOperation a.val b.val f.val` is inhabited
if and only if `IterSetFun a b f` holds. -/
theorem nonempty_multisetOperation_iff_iterSetFun {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] (a b f : IterSet U T) :
    Nonempty (MultisetOperation a.val b.val f.val) ↔ IterSetFun a b f := by
  rw [iterSetFun_iff]
  constructor
  · rintro ⟨⟨hpair, hdom, hcod⟩⟩
    refine ⟨fun z hzf ↦ ?_, fun x ↦ ⟨fun hxa ↦ ?_, fun ⟨y, hyf⟩ ↦ ?_⟩,
      fun x y₁ y₂ hy₁ hy₂ ↦ ?_, fun x y hyf ↦ ?_⟩
    · obtain ⟨mz⟩ := IterSet.mem_def.mp hzf
      obtain ⟨x₀, y₀, p⟩ := hpair z.val mz
      have hset : IsIterSet (multisetOPair x₀ y₀) := p.eq ▸ z.isIterSet_val
      obtain ⟨hx₀, hy₀⟩ := (isIterSet_multisetOPair_iff x₀ y₀).mp hset
      exact ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, IterSet.val_inj.mp p.eq⟩
    · obtain ⟨mx⟩ := IterSet.mem_def.mp hxa
      obtain ⟨y₀, mxy⟩ := hdom x.val mx
      have hset : IsIterSet (multisetOPair x.val y₀) := f.isIterSet_val.of_multisetMem mxy
      obtain ⟨_, hy₀⟩ := (isIterSet_multisetOPair_iff x.val y₀).mp hset
      exact ⟨⟨y₀, hy₀⟩, IterSet.mem_def.mpr ⟨mxy⟩⟩
    · obtain ⟨mxy⟩ := IterSet.mem_def.mp hyf
      exact IterSet.mem_def.mpr ⟨(hdom x.val).symm ⟨y.val, mxy⟩⟩
    · obtain ⟨m₁⟩ := IterSet.mem_def.mp hy₁
      obtain ⟨m₂⟩ := IterSet.mem_def.mp hy₂
      have hSub : Subsingleton
          (Σ y₀ : IterMultiset U T, MultisetMem (multisetOPair x.val y₀) f.val) :=
        @Equiv.subsingleton _ _ (hdom x.val).symm inferInstance
      have hsigma :
          (⟨y₁.val, m₁⟩ :
            Σ y₀ : IterMultiset U T, MultisetMem (multisetOPair x.val y₀) f.val) =
          ⟨y₂.val, m₂⟩ :=
        @Subsingleton.elim _ hSub _ _
      exact IterSet.val_inj.mp (congrArg Sigma.fst hsigma)
    · obtain ⟨mxy⟩ := IterSet.mem_def.mp hyf
      exact IterSet.mem_def.mpr ⟨hcod y.val ⟨x.val, mxy⟩⟩
  · rintro ⟨hpair, hdom, huniq, hcod⟩
    refine ⟨(fun z₀ mz ↦ ?_, fun x₀ ↦ ?_, fun y₀ s ↦ ?_)⟩
    · have hz₀ : IsIterSet z₀ := f.isIterSet_val.of_multisetMem mz
      have hex := hpair ⟨z₀, hz₀⟩ (IterSet.mem_def.mpr ⟨mz⟩)
      let x := hex.choose
      let y := hex.choose_spec.choose
      have hzeq : z₀ = multisetOPair x.val y.val :=
        congrArg IterSet.val hex.choose_spec.choose_spec
      exact ⟨x.val, y.val, hzeq ▸ MultisetEq.refl z₀⟩
    · have hSubRHS : Subsingleton
          (Σ y₀ : IterMultiset U T, MultisetMem (multisetOPair x₀ y₀) f.val) :=
        ⟨fun ⟨y₁₀, m₁⟩ ⟨y₂₀, m₂⟩ ↦ by
          obtain ⟨hx₀, hy₁₀⟩ :=
            (isIterSet_multisetOPair_iff x₀ y₁₀).mp (f.isIterSet_val.of_multisetMem m₁)
          obtain ⟨_, hy₂₀⟩ :=
            (isIterSet_multisetOPair_iff x₀ y₂₀).mp (f.isIterSet_val.of_multisetMem m₂)
          have hy12 : (⟨y₁₀, hy₁₀⟩ : IterSet U T) = ⟨y₂₀, hy₂₀⟩ :=
            huniq ⟨x₀, hx₀⟩ ⟨y₁₀, hy₁₀⟩ ⟨y₂₀, hy₂₀⟩
              (IterSet.mem_def.mpr ⟨m₁⟩) (IterSet.mem_def.mpr ⟨m₂⟩)
          have hyeq : y₁₀ = y₂₀ := congrArg IterSet.val hy12
          subst hyeq
          exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim m₁ m₂))⟩
      exact
        { toFun := fun mx ↦
            let hx₀ : IsIterSet x₀ := a.isIterSet_val.of_multisetMem mx
            let hex := (hdom ⟨x₀, hx₀⟩).mp (IterSet.mem_def.mpr ⟨mx⟩)
            ⟨hex.choose.val, (IterSet.mem_def.mp hex.choose_spec).some⟩
          invFun := fun ⟨y₀, mxy⟩ ↦
            let hset := (isIterSet_multisetOPair_iff x₀ y₀).mp (f.isIterSet_val.of_multisetMem mxy)
            (IterSet.mem_def.mp
              ((hdom ⟨x₀, hset.1⟩).mpr ⟨⟨y₀, hset.2⟩, IterSet.mem_def.mpr ⟨mxy⟩⟩)).some
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ @Subsingleton.elim _ hSubRHS _ _ }
    · rcases s with ⟨x₀, mxy⟩
      obtain ⟨hx₀, hy₀⟩ :=
        (isIterSet_multisetOPair_iff x₀ y₀).mp (f.isIterSet_val.of_multisetMem mxy)
      exact (IterSet.mem_def.mp
        (hcod ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ (IterSet.mem_def.mpr ⟨mxy⟩))).some

/-- For iterative sets `a, b, f : IterSet U T`, `MultisetOperation a.val b.val f.val` is
canonically equivalent to `PLift (IterSetFun a b f)`. -/
noncomputable def multisetOperationEquivIterSetFun {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] (a b f : IterSet U T) :
    MultisetOperation a.val b.val f.val ≃ PLift (IterSetFun a b f) where
  toFun op := ⟨(nonempty_multisetOperation_iff_iterSetFun a b f).mp ⟨op⟩⟩
  invFun h := ((nonempty_multisetOperation_iff_iterSetFun a b f).mpr h.down).some
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-! ### 2. Multiset exponential `multisetExp` and iterative-set preservation -/

/-- Tree-level representative of the multiset exponential `Exp` constructed over `arrowCode`. -/
noncomputable def wtypeMultisetExp {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (w₁ w₂ : WType T) : IterMultiset U T :=
  IterMultiset.sup (arrowCode T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂)) fun k ↦
    IterMultiset.sup (PaperLib.WType.head w₁) fun i ↦
      multisetOPair (IterMultiset.ofWType (PaperLib.WType.child w₁ i))
        (IterMultiset.ofWType (PaperLib.WType.child w₂
          (arrowEquiv T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂) k i)))

private lemma wtypeMultisetExp_congr {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {w₁ w₁' w₂ w₂' : WType T} (p₁ : PaperLib.WType.Iso w₁ w₁') (p₂ : PaperLib.WType.Iso w₂ w₂') :
    wtypeMultisetExp w₁ w₂ = wtypeMultisetExp w₁' w₂' := by
  let e₁ := p₁.indexEquiv
  let e₂ := p₂.indexEquiv
  let E :
      T (arrowCode T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂)) ≃
        T (arrowCode T (PaperLib.WType.head w₁') (PaperLib.WType.head w₂')) :=
    (arrowEquiv T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂)).trans <|
      (Equiv.arrowCongr e₁ e₂).trans
        (arrowEquiv T (PaperLib.WType.head w₁') (PaperLib.WType.head w₂')).symm
  refine IterMultiset.sup_eq_iff.mpr ⟨E, fun k ↦ ?_⟩
  refine IterMultiset.sup_eq_iff.mpr ⟨e₁, fun i ↦ ?_⟩
  have h₁ :
      IterMultiset.ofWType (PaperLib.WType.child w₁ i) =
        IterMultiset.ofWType (PaperLib.WType.child w₁' (e₁ i)) :=
    IterMultiset.ofWType_eq_iff.mpr ⟨p₁.childIso i⟩
  have hk :
      arrowEquiv T (PaperLib.WType.head w₁') (PaperLib.WType.head w₂') (E k) (e₁ i) =
        e₂ (arrowEquiv T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂) k i) := by
    dsimp only [E, Equiv.trans_apply]
    rw [(arrowEquiv T (PaperLib.WType.head w₁') (PaperLib.WType.head w₂')).apply_symm_apply]
    change
      e₂ (arrowEquiv T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂) k (e₁.symm (e₁ i))) =
      e₂ (arrowEquiv T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂) k i)
    rw [e₁.symm_apply_apply]
  have h₂ :
      IterMultiset.ofWType (PaperLib.WType.child w₂
          (arrowEquiv T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂) k i)) =
        IterMultiset.ofWType (PaperLib.WType.child w₂'
          (arrowEquiv T (PaperLib.WType.head w₁') (PaperLib.WType.head w₂') (E k) (e₁ i))) := by
    rw [hk]
    exact IterMultiset.ofWType_eq_iff.mpr
      ⟨p₂.childIso (arrowEquiv T (PaperLib.WType.head w₁) (PaperLib.WType.head w₂) k i)⟩
  rw [h₁, h₂]

/-- Multiset exponential `Exp x y` on `IterMultiset U T`. -/
noncomputable def multisetExp {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    IterMultiset U T → IterMultiset U T → IterMultiset U T :=
  Quotient.lift₂ wtypeMultisetExp fun _ _ _ _ h₁ h₂ ↦ by
    obtain ⟨p₁⟩ := PaperLib.WType.isoSetoid_rel_iff.mp h₁
    obtain ⟨p₂⟩ := PaperLib.WType.isoSetoid_rel_iff.mp h₂
    exact wtypeMultisetExp_congr p₁ p₂

@[simp, grind =]
theorem multisetExp_ofWType {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (w₁ w₂ : WType T) :
    multisetExp (IterMultiset.ofWType w₁) (IterMultiset.ofWType w₂) = wtypeMultisetExp w₁ w₂ :=
  rfl

/-- Explicit `IterMultiset.sup` formula for `multisetExp`:
`Exp (sup a f) (sup b g) = sup (a → b) (fun k ↦ sup a (fun i ↦ ⟨f i, g (k i)⟩_M))`. -/
theorem multisetExp_sup {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : U) (f : T a → IterMultiset U T) (g : T b → IterMultiset U T) :
    multisetExp (IterMultiset.sup a f) (IterMultiset.sup b g) =
      IterMultiset.sup (arrowCode T a b) fun k ↦
        IterMultiset.sup a fun i ↦
          multisetOPair (f i) (g (arrowEquiv T a b k i)) := by
  rw [IterMultiset.sup_def a f, IterMultiset.sup_def b g, multisetExp_ofWType]
  dsimp only [wtypeMultisetExp, PaperLib.WType.head_mk, PaperLib.WType.child_mk]
  simp only [IterMultiset.ofWType_out]
  rfl

/-- The iterative-set graph `iterSetGraph a b φ` of a type-theoretic function
`φ : T a.indexCode → T b.indexCode` between the root index types of `a, b : IterSet U T`. -/
noncomputable def iterSetGraph {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) (φ : T a.indexCode → T b.indexCode) : IterSet U T :=
  IterSet.sup a.indexCode
    ⟨fun i ↦ opair (a.elemEmb i) (b.elemEmb (φ i)),
      fun _ _ h ↦ a.elemEmb.injective (opair_inj.mp h).1⟩

/-- Definitional unfolding of `iterSetGraph`. -/
theorem iterSetGraph_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) (φ : T a.indexCode → T b.indexCode) :
    iterSetGraph a b φ =
      IterSet.sup a.indexCode
        ⟨fun i ↦ opair (a.elemEmb i) (b.elemEmb (φ i)),
          fun _ _ h ↦ a.elemEmb.injective (opair_inj.mp h).1⟩ :=
  rfl

@[simp, grind =]
theorem val_iterSetGraph {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) (φ : T a.indexCode → T b.indexCode) :
    (iterSetGraph a b φ).val =
      IterMultiset.sup a.indexCode fun i ↦
        multisetOPair (a.elemEmb i).val (b.elemEmb (φ i)).val :=
  rfl

@[simp, grind =]
theorem mem_iterSetGraph_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b : IterSet U T} {φ : T a.indexCode → T b.indexCode} {z : IterSet U T} :
    z ∈ iterSetGraph a b φ ↔
      ∃ i : T a.indexCode, opair (a.elemEmb i) (b.elemEmb (φ i)) = z :=
  IterSet.mem_sup_iff

/-- Ordered-pair membership in `iterSetGraph a b φ` at `a.elemEmb i` pins down
`y = b.elemEmb (φ i)`. -/
theorem opair_mem_iterSetGraph_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b : IterSet U T} {φ : T a.indexCode → T b.indexCode}
    {i : T a.indexCode} {y : IterSet U T} :
    opair (a.elemEmb i) y ∈ iterSetGraph a b φ ↔ y = b.elemEmb (φ i) := by
  rw [mem_iterSetGraph_iff]
  constructor
  · rintro ⟨i', h⟩
    obtain ⟨hi, hy⟩ := opair_inj.mp h
    cases a.elemEmb.injective hi
    exact hy.symm
  · rintro rfl
    exact ⟨i, rfl⟩

/-- Every `iterSetGraph a b φ` satisfies `IterSetFun a b`. -/
theorem iterSetFun_iterSetGraph {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) (φ : T a.indexCode → T b.indexCode) :
    IterSetFun a b (iterSetGraph a b φ) := by
  rw [iterSetFun_iff_existsUnique]
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_iterSetGraph_iff.mp hz
    exact ⟨a.elemEmb i, (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩,
      b.elemEmb (φ i), (IterSet.mem_iff_exists_elemEmb _ b).mpr ⟨φ i, rfl⟩, rfl⟩
  · obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hx
    exact ⟨b.elemEmb (φ i), opair_mem_iterSetGraph_iff.mpr rfl,
      fun y hy ↦ opair_mem_iterSetGraph_iff.mp hy⟩

/-- The graph map `φ ↦ iterSetGraph a b φ` is injective. -/
theorem iterSetGraph_injective {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    Function.Injective (iterSetGraph a b) := by
  intro φ₁ φ₂ h
  funext i
  have hmem : opair (a.elemEmb i) (b.elemEmb (φ₁ i)) ∈ iterSetGraph a b φ₂ := by
    rw [← h, opair_mem_iterSetGraph_iff]
  exact b.elemEmb.injective (opair_mem_iterSetGraph_iff.mp hmem)

/-- Every `f : IterSet U T` satisfying `IterSetFun a b f` is the graph `iterSetGraph a b φ` of a
map `φ : T a.indexCode → T b.indexCode`. -/
theorem exists_iterSetGraph_of_iterSetFun {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b f : IterSet U T} (hf : IterSetFun a b f) :
    ∃ φ : T a.indexCode → T b.indexCode, iterSetGraph a b φ = f := by
  obtain ⟨hrel, hexu⟩ := iterSetFun_iff_existsUnique.mp hf
  have hmem_a : ∀ i : T a.indexCode, a.elemEmb i ∈ a :=
    fun i ↦ (IterSet.mem_iff_exists_elemEmb _ a).mpr ⟨i, rfl⟩
  let yOf : T a.indexCode → IterSet U T := fun i ↦ (hexu (a.elemEmb i) (hmem_a i)).exists.choose
  have hyOf_mem_f : ∀ i : T a.indexCode, opair (a.elemEmb i) (yOf i) ∈ f :=
    fun i ↦ (hexu (a.elemEmb i) (hmem_a i)).exists.choose_spec
  have hyOf_mem_b : ∀ i : T a.indexCode, yOf i ∈ b := fun i ↦ by
    obtain ⟨_, _, y', hy'b, heq⟩ := hrel _ (hyOf_mem_f i)
    exact (opair_inj.mp heq).2 ▸ hy'b
  let φ : T a.indexCode → T b.indexCode :=
    fun i ↦ ((IterSet.mem_iff_exists_elemEmb (yOf i) b).mp (hyOf_mem_b i)).choose
  have hφ : ∀ i : T a.indexCode, b.elemEmb (φ i) = yOf i :=
    fun i ↦ ((IterSet.mem_iff_exists_elemEmb (yOf i) b).mp (hyOf_mem_b i)).choose_spec
  refine ⟨φ, IterSet.ext fun z ↦ ?_⟩
  rw [mem_iterSetGraph_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rw [hφ i]
    exact hyOf_mem_f i
  · intro hzf
    obtain ⟨x, hxa, y, _, rfl⟩ := hrel z hzf
    obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hxa
    have hy_eq : y = yOf i :=
      (hexu (a.elemEmb i) hxa).unique hzf (hyOf_mem_f i)
    exact ⟨i, congrArg (opair (a.elemEmb i)) ((hφ i).trans hy_eq.symm)⟩

/-- Decomposition of `multisetExp a.val b.val` on iterative sets `a, b : IterSet U T` as the
`arrowCode`-indexed supremum of `(iterSetGraph a b _).val`. -/
theorem multisetExp_val_eq {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    multisetExp a.val b.val =
      IterMultiset.sup (arrowCode T a.indexCode b.indexCode) fun k ↦
        (iterSetGraph a b (arrowEquiv T a.indexCode b.indexCode k)).val := by
  conv_lhs => rw [← a.sup_indexCode_elemEmb, ← b.sup_indexCode_elemEmb]
  rw [IterSet.val_sup, IterSet.val_sup, multisetExp_sup]
  rfl

/-- For any iterative sets `a, b : IterSet U T`, `multisetExp a.val b.val` is an iterative set. -/
theorem isIterSet_multisetExp {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    IsIterSet (multisetExp a.val b.val) := by
  rw [multisetExp_val_eq, isIterSet_sup_iff_injective]
  refine ⟨?_, fun k ↦ (iterSetGraph a b _).isIterSet_val⟩
  exact IterSet.val_injective.comp
    ((iterSetGraph_injective a b).comp (arrowEquiv T a.indexCode b.indexCode).injective)

/-- Logical characterization of occurrences in `multisetExp a.val b.val` via `IterSetFun`. -/
theorem nonempty_multisetMem_exp_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b f : IterSet U T) :
    Nonempty (MultisetMem f.val (multisetExp a.val b.val)) ↔ IterSetFun a b f := by
  rw [multisetExp_val_eq, nonempty_multisetMem_sup_iff,
    (arrowEquiv T a.indexCode b.indexCode).exists_congr_left]
  simp only [Equiv.apply_symm_apply, IterSet.val_inj]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ iterSetFun_iterSetGraph a b φ, exists_iterSetGraph_of_iterSetFun⟩

/-- For iterative sets `a, b, f : IterSet U T`, occurrences of `f.val` in
`multisetExp a.val b.val` are canonically equivalent to `MultisetOperation a.val b.val f.val`. -/
noncomputable def multisetMemExpEquivOperation {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b f : IterSet U T) :
    MultisetMem f.val (multisetExp a.val b.val) ≃ MultisetOperation a.val b.val f.val := by
  have hSubLHS : Subsingleton (MultisetMem f.val (multisetExp a.val b.val)) :=
    instSubsingletonMultisetMemVal f.val ⟨multisetExp a.val b.val, isIterSet_multisetExp a b⟩
  have hiff :
      Nonempty (MultisetMem f.val (multisetExp a.val b.val)) ↔
        Nonempty (MultisetOperation a.val b.val f.val) :=
    (nonempty_multisetMem_exp_iff a b f).trans
      (nonempty_multisetOperation_iff_iterSetFun a b f).symm
  exact
    { toFun := fun m ↦ (hiff.mp ⟨m⟩).some
      invFun := fun op ↦ (hiff.mpr ⟨op⟩).some
      left_inv := fun _ ↦ @Subsingleton.elim _ hSubLHS _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-! ### 3. Exponentiation in `IterSet U T` and function-space equivalence -/

/-- The exponential iterative set `b^a := ⟨Exp (π₀ a) (π₀ b), _⟩` in `IterSet U T`. -/
noncomputable def expSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) : IterSet U T :=
  ⟨multisetExp a.val b.val, isIterSet_multisetExp a b⟩

/-- Definitional unfolding of `expSet`. -/
theorem expSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    expSet a b = ⟨multisetExp a.val b.val, isIterSet_multisetExp a b⟩ :=
  rfl

@[simp, grind =]
theorem val_expSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    (expSet a b).val = multisetExp a.val b.val :=
  rfl

/-- Membership in `expSet a b` holds if and only if `c` is a set-theoretic function from `a` to
`b` (`IterSetFun a b c`). -/
@[simp, grind =]
theorem mem_expSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a b c : IterSet U T} :
    c ∈ expSet a b ↔ IterSetFun a b c :=
  nonempty_multisetMem_exp_iff a b c

/-- `Type`-valued membership equivalence `IterSet.MemType c (expSet a b) ≃ PLift (IterSetFun a b c)`
obtained by composing `multisetMemExpEquivOperation` with `multisetOperationEquivIterSetFun`. -/
noncomputable def memTypeExpSetEquiv {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b c : IterSet U T) :
    IterSet.MemType c (expSet a b) ≃ PLift (IterSetFun a b c) :=
  (multisetMemExpEquivOperation a b c).trans (multisetOperationEquivIterSetFun a b c)

/-- For every `a, b : IterSet U T`, there exists an iterative set `u : IterSet U T` whose members
are precisely the set-theoretic functions from `a` to `b`. -/
theorem exponentiation {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    ∃ u : IterSet U T, ∀ c : IterSet U T, c ∈ u ↔ IterSetFun a b c :=
  ⟨expSet a b, fun _ ↦ mem_expSet_iff⟩

/-- `Σ`-witnessed exponentiation on `IterSet U T` at the `IterSet.MemType` level. -/
noncomputable def exponentiationSigma {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    Σ u : IterSet U T, ∀ c : IterSet U T, IterSet.MemType c u ≃ PLift (IterSetFun a b c) :=
  ⟨expSet a b, memTypeExpSetEquiv a b⟩

private lemma b_elemEmb_symm_elemSubEquivDecode {U : Type u} {T : U → Type v}
    (b : IterSet U T) (y : ElemSub (IterSet U T) b) :
    b.elemEmb (b.elemSubEquivDecode.symm y) = y.1 :=
  congrArg Subtype.val (b.elemSubEquivDecode.apply_symm_apply y)

/-- Canonical equivalence identifying members of the exponential iterative set `expSet a b` with
type-theoretic functions `ElemSub (IterSet U T) a → ElemSub (IterSet U T) b`. -/
noncomputable def elemSubExpSetEquivFun {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) :
    ElemSub (IterSet U T) (expSet a b) ≃
      (ElemSub (IterSet U T) a → ElemSub (IterSet U T) b) where
  toFun f x :=
    let hf : IsSetFunction (@opair U T _) a b f.1 := mem_expSet_iff.mp f.2
    ⟨hf.eval x.1 x.2, hf.eval_mem x.1 x.2⟩
  invFun F :=
    ⟨iterSetGraph a b (fun i ↦ b.elemSubEquivDecode.symm (F (a.elemSubEquivDecode i))),
      mem_expSet_iff.mpr (iterSetFun_iterSetGraph a b _)⟩
  left_inv f := by
    apply Subtype.ext
    let hf : IsSetFunction (@opair U T _) a b f.1 := mem_expSet_iff.mp f.2
    let φ : T a.indexCode → T b.indexCode := fun i ↦
      b.elemSubEquivDecode.symm
        ⟨hf.eval (a.elemSubEquivDecode i).1 (a.elemSubEquivDecode i).2,
          hf.eval_mem (a.elemSubEquivDecode i).1 (a.elemSubEquivDecode i).2⟩
    have hg : IsSetFunction (@opair U T _) a b (iterSetGraph a b φ) :=
      iterSetFun_iterSetGraph a b φ
    refine IsSetFunction.ext isExtensionalMem_iterSet hg hf fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := (IterSet.mem_iff_exists_elemEmb x a).mp hx
    apply (hg.eval_eq_iff (a.elemEmb i) hx _).mpr
    rw [opair_mem_iterSetGraph_iff]
    let yi : ElemSub (IterSet U T) b :=
      ⟨hf.eval (a.elemSubEquivDecode i).1 (a.elemSubEquivDecode i).2,
        hf.eval_mem (a.elemSubEquivDecode i).1 (a.elemSubEquivDecode i).2⟩
    change hf.eval (a.elemEmb i) hx = b.elemEmb (b.elemSubEquivDecode.symm yi)
    exact (b_elemEmb_symm_elemSubEquivDecode b yi).symm
  right_inv F := by
    funext x
    apply Subtype.ext
    let φ : T a.indexCode → T b.indexCode :=
      fun i ↦ b.elemSubEquivDecode.symm (F (a.elemSubEquivDecode i))
    have hg : IsSetFunction (@opair U T _) a b (iterSetGraph a b φ) :=
      iterSetFun_iterSetGraph a b φ
    apply (hg.eval_eq_iff x.1 x.2 (F x).1).mpr
    let i := a.elemSubEquivDecode.symm x
    have hx_eq : x = a.elemSubEquivDecode i := (a.elemSubEquivDecode.apply_symm_apply x).symm
    have hx_val : x.1 = a.elemEmb i := congrArg Subtype.val hx_eq
    rw [hx_val, opair_mem_iterSetGraph_iff]
    change (F x).1 = b.elemEmb (b.elemSubEquivDecode.symm (F (a.elemSubEquivDecode i)))
    rw [← hx_eq, b_elemEmb_symm_elemSubEquivDecode]

@[simp, grind =]
theorem elemSubExpSetEquivFun_apply_coe {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a b : IterSet U T) (f : ElemSub (IterSet U T) (expSet a b))
    (x : ElemSub (IterSet U T) a) :
    (elemSubExpSetEquivFun a b f x).1 = (mem_expSet_iff.mp f.2).eval x.1 x.2 :=
  rfl

/-- Characterization of membership in `natIterSet n` via `Fin n`. -/
theorem mem_natIterSet_iff_exists_fin {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    ∀ {n : ℕ} {z : IterSet U T},
      z ∈ natIterSet (U := U) (T := T) n ↔ ∃ k : Fin n, natIterSet k.1 = z
  | 0, z =>
    ⟨fun hz ↦ False.elim (IterSet.notMem_empty z hz), fun ⟨k, _⟩ ↦ Fin.elim0 k⟩
  | n + 1, z => by
    rw [mem_natIterSet_succ_iff]
    constructor
    · rintro (hzn | rfl)
      · obtain ⟨k, rfl⟩ := mem_natIterSet_iff_exists_fin.mp hzn
        exact ⟨k.castSucc, by rw [Fin.val_castSucc]⟩
      · exact ⟨Fin.last n, by rw [Fin.val_last]⟩
    · rintro ⟨k, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp k.2 with hlt | heq
      · exact Or.inl (natIterSet_mem_natIterSet_iff.mpr hlt)
      · exact Or.inr (congrArg natIterSet heq)

/-- Canonical equivalence `ElemSub (IterSet U T) (natIterSet n) ≃ Fin n` between members of the
`n`-th von Neumann ordinal `natIterSet n` and `Fin n`. -/
noncomputable def elemSubNatIterSetEquivFin {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (n : ℕ) :
    ElemSub (IterSet U T) (natIterSet (U := U) (T := T) n) ≃ Fin n where
  toFun z := (mem_natIterSet_iff_exists_fin.mp z.2).choose
  invFun k := ⟨natIterSet k.1, natIterSet_mem_natIterSet_iff.mpr k.2⟩
  left_inv z := Subtype.ext (mem_natIterSet_iff_exists_fin.mp z.2).choose_spec
  right_inv k := by
    apply Fin.ext
    apply natIterSet_inj (U := U) (T := T) |>.mp
    exact (mem_natIterSet_iff_exists_fin.mp
      (natIterSet_mem_natIterSet_iff.mpr k.2 : natIterSet (U := U) (T := T) k.1 ∈ _)).choose_spec

/-- General finite-ordinal exponential cardinality formula `|(n)^m| = n^m` in any Tarski universe
`(U, T)`. -/
theorem natCard_elemSub_expSet_natIterSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (m n : ℕ) :
    Nat.card
      (ElemSub (IterSet U T)
        (expSet (natIterSet (U := U) (T := T) m) (natIterSet (U := U) (T := T) n))) =
      n ^ m := by
  rw [Nat.card_congr (elemSubExpSetEquivFun (natIterSet m) (natIterSet n)),
    Nat.card_congr (Equiv.arrowCongr (elemSubNatIterSetEquivFin m) (elemSubNatIterSetEquivFin n)),
    Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- Concrete finite-exponential cardinality benchmark `|2^2| = 4` on `IterSet U T` over every
Tarski universe `(U, T)`. -/
theorem natCard_elemSub_expSet_two_two {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    Nat.card
      (ElemSub (IterSet U T)
        (expSet (natIterSet (U := U) (T := T) 2) (natIterSet (U := U) (T := T) 2))) = 4 :=
  natCard_elemSub_expSet_natIterSet 2 2

end Papers.arxiv_1612_05468

end
