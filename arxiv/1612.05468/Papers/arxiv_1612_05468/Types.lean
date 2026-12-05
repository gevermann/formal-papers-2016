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
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Propositional Truncations and Tarski Type Universes

This module formalizes the type-theoretic foundations for Håkon Robbestad Gylterud's
*From Multisets to Sets in Homotopy Type Theory* (`arXiv:1612.05468v1`):

1. **Propositional truncations, mere existentials, and mere disjunctions**: `Type`-valued
   `(-1)`-truncated type formers `MereTrunc`, `MereExists`, and `MereOr`, together with their
   introduction, uniqueness (`Subsingleton`), elimination into arbitrary families of mere
   propositions, `Prop` bridges, and equivalences with untruncated `Σ`-types and `⊕`-types when
   the untruncated carrier is a mere proposition, as well as mutual exclusivity
   `not_and_of_subsingleton_sum` of propositional `⊕`-types.
2. **Tarski type universes `(U, T)`**: the universe closure class `IsTypeUniverse` modeling a
   universe `U` with decoding family `T : U → Type v` closed under the empty type, `Π`-types,
   `Σ`-types, `+`-types, `(-1)`-truncation, and setoid quotients, together with derived codes
   (`unitCode`, `twoCode`, `arrowCode`, `prodCode`), the optional natural-numbers code class
   `HasNatCode`, and essential/local `U`-smallness predicates (`IsEssentiallySmall`,
   `IsLocallySmall`).
3. **Intended-domain universe instances**: the standard Lean type universe `(Type u, id)` (with
   `HasNatCode`) and the hereditarily finite universe `(ℕ, Fin)` (for which `HasNatCode` is
   refuted).

## Main declarations

* `Papers.arxiv_1612_05468.MereTrunc`: `Type`-valued propositional truncation
  `Quot (fun _ _ : A ↦ True)`.
* `Papers.arxiv_1612_05468.MereExists`: `Type`-valued mere existential `∃ (a : A), B a` with
  introduction `MereExists.intro`, propositional uniqueness `MereExists.eq_of_mem`, eliminator
  `MereExists.elim`, comparison map `sigmaToMereExists`, and equivalence `sigmaEquivMereExists`
  when `Σ a, B a` is a mere proposition.
* `Papers.arxiv_1612_05468.MereOr`: `Type`-valued mere disjunction `A ∨ B` with comparison map
  `sumToMereOr`, equivalence `sumEquivMereOr` when `A ⊕ B` is a mere proposition, and mutual
  exclusivity `not_and_of_subsingleton_sum`.
* `Papers.arxiv_1612_05468.IsTypeUniverse`: Tarski universe `(U, T)` closed under `0`, `Π`, `Σ`,
  `+`, `(-1)`-truncation, and setoid quotients.
* `Papers.arxiv_1612_05468.HasNatCode`: universe extension providing a code for `ℕ`.
* `Papers.arxiv_1612_05468.IsEssentiallySmall`, `Papers.arxiv_1612_05468.IsLocallySmall`:
  essential and local `U`-smallness predicates with equivalence/embedding transfer and universe
  closure properties.
* `Papers.arxiv_1612_05468.instIsTypeUniverseType`, `Papers.arxiv_1612_05468.instHasNatCodeType`:
  constructive Tarski universe structure on `(Type u, id)`.
* `Papers.arxiv_1612_05468.instIsTypeUniverseFin`,
  `Papers.arxiv_1612_05468.not_nonempty_hasNatCode_fin`: Tarski universe structure on `(ℕ, Fin)`
  and separation from universes admitting a natural-numbers code.

## Source correspondence

* Section 1.3 (`iterative-sets/introduction.tex`, lines 152–175): `IsTypeUniverse`, `emptyElim`,
  `unitCode`, `twoCode`, `arrowCode`, `prodCode`.
* Section 2 (`iterative-sets/types.tex`, lines 1–47): `MereTrunc`, `MereExists`,
  `MereExists.intro`, `MereExists.eq_of_mem`, `MereExists.elim`, `sigmaToMereExists`,
  `mereExistsToSigma`, `sigmaEquivMereExists`, `bijective_sigmaToMereExists_iff`, `MereOr`,
  `sumToMereOr`, `sumEquivMereOr`.
* Section 3.1 & Section 5 (`iterative-sets/id-models.tex`, lines 23–25;
  `iterative-sets/lemmas.tex`, lines 72–76): `IsEssentiallySmall`, `IsLocallySmall`.
* Section 6.2 & Section 6.3 (`iterative-sets/myhill.tex`, lines 30–35 and 45–47): `HasNatCode`,
  `not_and_of_subsingleton_sum`.
-/

@[expose] public section

universe u v w w₁ w₂

namespace Papers.arxiv_1612_05468

/-! ### 1. Propositional truncation, mere existentials, and mere disjunctions -/

/-- `Type`-valued `(-1)`-truncation of `A : Type u`, realized in `Type u` as the indiscrete
quotient `Quot (fun _ _ : A ↦ True)`. -/
def MereTrunc (A : Type u) : Type u := Quot (fun _ _ : A ↦ True)

/-- Definitional unfolding of `MereTrunc`. -/
theorem mereTrunc_def (A : Type u) : MereTrunc A = Quot (fun _ _ : A ↦ True) := rfl

/-- Canonical truncation constructor sending an inhabitant of `A` to `MereTrunc A`. -/
def MereTrunc.mk {A : Type u} (a : A) : MereTrunc A := Quot.mk _ a

/-- `MereTrunc A` is a mere proposition: any two inhabitants are equal. -/
instance instSubsingletonMereTrunc {A : Type u} : Subsingleton (MereTrunc A) where
  allEq := Quot.ind fun _ ↦ Quot.ind fun _ ↦ Quot.sound trivial

/-- Extensionality for `MereTrunc A`: all elements of a mere truncation coincide. -/
@[ext]
theorem MereTrunc.ext {A : Type u} (x y : MereTrunc A) : x = y :=
  Subsingleton.elim x y

/-- Dependent eliminator from `MereTrunc A` into any family of mere propositions `P`. -/
@[elab_as_elim]
def MereTrunc.elim {A : Type u} {P : MereTrunc A → Sort v}
    [hP : ∀ x, Subsingleton (P x)] (f : (a : A) → P (MereTrunc.mk a)) (x : MereTrunc A) : P x :=
  Quot.rec f (fun _ b _ ↦ (hP (MereTrunc.mk b)).allEq _ (f b)) x

@[simp, grind =]
theorem MereTrunc.elim_mk {A : Type u} {P : MereTrunc A → Sort v}
    [∀ x, Subsingleton (P x)] (f : (a : A) → P (MereTrunc.mk a)) (a : A) :
    MereTrunc.elim f (MereTrunc.mk a) = f a := rfl

@[simp, grind =]
theorem MereTrunc.nonempty_iff {A : Type u} : Nonempty (MereTrunc A) ↔ Nonempty A :=
  ⟨fun ⟨x⟩ ↦ Quot.ind (β := fun _ ↦ Nonempty A) Nonempty.intro x, fun ⟨a⟩ ↦ ⟨MereTrunc.mk a⟩⟩

/-- `MereTrunc A` is empty if and only if `A` is empty. -/
theorem MereTrunc.isEmpty_iff {A : Type u} : IsEmpty (MereTrunc A) ↔ IsEmpty A := by
  rw [← not_nonempty_iff, ← not_nonempty_iff, MereTrunc.nonempty_iff]

/-- If `A` is empty, its mere truncation is empty. -/
instance instIsEmptyMereTrunc {A : Type u} [IsEmpty A] : IsEmpty (MereTrunc A) :=
  MereTrunc.isEmpty_iff.mpr inferInstance

/-- If `A` is nonempty, its mere truncation has a unique element. -/
noncomputable instance instUniqueMereTrunc {A : Type u} [Nonempty A] : Unique (MereTrunc A) where
  default := MereTrunc.mk (Classical.arbitrary A)
  uniq _ := Subsingleton.elim _ _

/-- Equivalence between `MereTrunc A` and `PLift (Nonempty A)`. -/
noncomputable def MereTrunc.equivPLiftNonempty (A : Type u) :
    MereTrunc A ≃ PLift (Nonempty A) where
  toFun x := ⟨MereTrunc.nonempty_iff.mp ⟨x⟩⟩
  invFun h := MereTrunc.mk (Classical.choice h.down)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Functorial action of a function `f : A → B` on `MereTrunc`. -/
def MereTrunc.map {A : Type u} {B : Type v} (f : A → B) (x : MereTrunc A) : MereTrunc B :=
  MereTrunc.elim (fun a ↦ MereTrunc.mk (f a)) x

@[simp, grind =]
theorem MereTrunc.map_mk {A : Type u} {B : Type v} (f : A → B) (a : A) :
    MereTrunc.map f (MereTrunc.mk a) = MereTrunc.mk (f a) := rfl

@[simp]
theorem MereTrunc.map_id {A : Type u} (x : MereTrunc A) : MereTrunc.map id x = x :=
  Subsingleton.elim _ _

/-- Composition law for `MereTrunc.map`. -/
theorem MereTrunc.map_comp {A : Type u} {B : Type v} {C : Type w}
    (g : B → C) (f : A → B) (x : MereTrunc A) :
    MereTrunc.map (g ∘ f) x = MereTrunc.map g (MereTrunc.map f x) :=
  Subsingleton.elim _ _

/-- An equivalence `A ≃ B` induces an equivalence `MereTrunc A ≃ MereTrunc B`. -/
def MereTrunc.congr {A : Type u} {B : Type v} (e : A ≃ B) : MereTrunc A ≃ MereTrunc B where
  toFun := MereTrunc.map e
  invFun := MereTrunc.map e.symm
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem MereTrunc.congr_apply {A : Type u} {B : Type v} (e : A ≃ B) (x : MereTrunc A) :
    MereTrunc.congr e x = MereTrunc.map e x := rfl

@[simp]
theorem MereTrunc.congr_symm {A : Type u} {B : Type v} (e : A ≃ B) :
    (MereTrunc.congr e).symm = MereTrunc.congr e.symm := rfl

/-- Any mere proposition `A` (`[Subsingleton A]`) is equivalent to its mere truncation. -/
def MereTrunc.equivSelf {A : Type u} [Subsingleton A] : A ≃ MereTrunc A where
  toFun := MereTrunc.mk
  invFun := MereTrunc.elim id
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem MereTrunc.equivSelf_apply {A : Type u} [Subsingleton A] (a : A) :
    MereTrunc.equivSelf a = MereTrunc.mk a := rfl

/-- `Type`-valued truncated existential quantifier `∃ (a : A), B a`, realized as the indiscrete
quotient `Quot (fun _ _ : Σ a : A, B a ↦ True)`. -/
def MereExists {A : Type u} (B : A → Type v) : Type (max u v) :=
  Quot (fun _ _ : Σ a : A, B a ↦ True)

/-- Definitional unfolding of `MereExists`. -/
theorem mereExists_def {A : Type u} (B : A → Type v) :
    MereExists B = Quot (fun _ _ : Σ a : A, B a ↦ True) := rfl

/-- Introduction rule `[a, b] : MereExists B` from a witness `a : A` and proof `b : B a`. -/
def MereExists.intro {A : Type u} {B : A → Type v} (a : A) (b : B a) : MereExists B :=
  Quot.mk _ ⟨a, b⟩

/-- `MereExists B` is a mere proposition (`Subsingleton`). -/
instance instSubsingletonMereExists {A : Type u} {B : A → Type v} :
    Subsingleton (MereExists B) where
  allEq := Quot.ind fun _ ↦ Quot.ind fun _ ↦ Quot.sound trivial

/-- Propositional quotient rule identifying any two inhabitants of `MereExists B`. -/
theorem MereExists.eq_of_mem {A : Type u} {B : A → Type v} (x y : MereExists B) : x = y :=
  Subsingleton.elim x y

/-- Dependent eliminator for `MereExists B` into any family of mere propositions `P`. -/
@[elab_as_elim]
def MereExists.elim {A : Type u} {B : A → Type v} {P : MereExists B → Sort w}
    [hP : ∀ x, Subsingleton (P x)] (p : (a : A) → (b : B a) → P (MereExists.intro a b))
    (x : MereExists B) : P x :=
  Quot.rec (fun s ↦ p s.1 s.2)
    (fun _ s₂ _ ↦ (hP (MereExists.intro s₂.1 s₂.2)).allEq _ (p s₂.1 s₂.2)) x

@[simp, grind =]
theorem MereExists.elim_intro {A : Type u} {B : A → Type v} {P : MereExists B → Sort w}
    [∀ x, Subsingleton (P x)] (p : (a : A) → (b : B a) → P (MereExists.intro a b))
    (a : A) (b : B a) :
    MereExists.elim p (MereExists.intro a b) = p a b := rfl

/-- Underlying `Prop` existential extracted from a term of `MereExists B`. -/
theorem MereExists.exists {A : Type u} {B : A → Type v} (x : MereExists B) :
    ∃ a : A, Nonempty (B a) :=
  Quot.ind (β := fun _ ↦ ∃ a : A, Nonempty (B a)) (fun s ↦ ⟨s.1, ⟨s.2⟩⟩) x

@[simp, grind =]
theorem MereExists.nonempty_iff {A : Type u} {B : A → Type v} :
    Nonempty (MereExists B) ↔ ∃ a : A, Nonempty (B a) :=
  ⟨fun ⟨x⟩ ↦ x.exists, fun ⟨a, ⟨b⟩⟩ ↦ ⟨MereExists.intro a b⟩⟩

/-- Construct a term of `MereExists B` from the `Prop` existential `∃ a, Nonempty (B a)`. -/
noncomputable def MereExists.ofExists {A : Type u} {B : A → Type v}
    (h : ∃ a : A, Nonempty (B a)) : MereExists B :=
  MereExists.intro h.choose (Classical.choice h.choose_spec)

/-- Equivalence identifying `MereExists B` with `PLift (∃ a : A, Nonempty (B a))`. -/
noncomputable def MereExists.equivPLiftExists {A : Type u} (B : A → Type v) :
    MereExists B ≃ PLift (∃ a : A, Nonempty (B a)) where
  toFun x := ⟨x.exists⟩
  invFun h := MereExists.ofExists h.down
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Constructive equivalence identifying `MereExists B` with the truncation of `Σ a, B a`. -/
def MereExists.equivMereTruncSigma {A : Type u} (B : A → Type v) :
    MereExists B ≃ MereTrunc (Σ a : A, B a) :=
  Equiv.refl _

/-- Covariant functoriality of `MereExists` along an index map and fiberwise map. -/
def MereExists.map {A : Type u} {A' : Type w₁} {B : A → Type v} {B' : A' → Type w₂}
    (f : A → A') (g : (a : A) → B a → B' (f a)) (x : MereExists B) : MereExists B' :=
  MereExists.elim (fun a b ↦ MereExists.intro (f a) (g a b)) x

@[simp, grind =]
theorem MereExists.map_intro {A : Type u} {A' : Type w₁} {B : A → Type v} {B' : A' → Type w₂}
    (f : A → A') (g : (a : A) → B a → B' (f a)) (a : A) (b : B a) :
    MereExists.map f g (MereExists.intro a b) = MereExists.intro (f a) (g a b) := rfl

/-- Equivalence of `MereExists` induced by an index equivalence and fiberwise equivalences. -/
def MereExists.congr {A : Type u} {A' : Type w₁} {B : A → Type v} {B' : A' → Type w₂}
    (e : A ≃ A') (g : ∀ a, B a ≃ B' (e a)) : MereExists B ≃ MereExists B' where
  toFun := MereExists.map e (fun a b ↦ g a b)
  invFun := MereExists.elim fun a' b' ↦
    MereExists.intro (e.symm a') ((g (e.symm a')).symm ((e.apply_symm_apply a').symm ▸ b'))
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Canonical projection from the untruncated `Σ`-type `Σ a : A, B a` to `MereExists B`. -/
def sigmaToMereExists {A : Type u} {B : A → Type v} (s : Σ a : A, B a) : MereExists B :=
  MereExists.intro s.1 s.2

/-- Definitional unfolding of `sigmaToMereExists`. -/
theorem sigmaToMereExists_def {A : Type u} {B : A → Type v} (s : Σ a : A, B a) :
    sigmaToMereExists s = MereExists.intro s.1 s.2 := rfl

@[simp, grind =]
theorem sigmaToMereExists_mk {A : Type u} {B : A → Type v} (a : A) (b : B a) :
    sigmaToMereExists ⟨a, b⟩ = MereExists.intro a b := rfl

/-- The canonical projection `sigmaToMereExists` is always surjective. -/
theorem surjective_sigmaToMereExists {A : Type u} {B : A → Type v} :
    Function.Surjective (@sigmaToMereExists A B) :=
  Quot.ind fun ⟨a, b⟩ ↦ ⟨⟨a, b⟩, rfl⟩

/-- Inverse map from `MereExists B` to `Σ a : A, B a` when `Σ a : A, B a` is a mere proposition. -/
def mereExistsToSigma {A : Type u} {B : A → Type v}
    [Subsingleton (Σ a : A, B a)] : MereExists B → Σ a : A, B a :=
  MereExists.elim (fun a b ↦ ⟨a, b⟩)

@[simp, grind =]
theorem mereExistsToSigma_intro {A : Type u} {B : A → Type v}
    [Subsingleton (Σ a : A, B a)] (a : A) (b : B a) :
    mereExistsToSigma (MereExists.intro a b) = ⟨a, b⟩ := rfl

/-- When `Σ a : A, B a` is a mere proposition, it is equivalent to `MereExists B`. -/
def sigmaEquivMereExists {A : Type u} {B : A → Type v}
    [Subsingleton (Σ a : A, B a)] : (Σ a : A, B a) ≃ MereExists B where
  toFun := sigmaToMereExists
  invFun := mereExistsToSigma
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem sigmaEquivMereExists_apply {A : Type u} {B : A → Type v}
    [Subsingleton (Σ a : A, B a)] (s : Σ a : A, B a) :
    sigmaEquivMereExists s = sigmaToMereExists s := rfl

@[simp]
theorem sigmaEquivMereExists_symm_apply {A : Type u} {B : A → Type v}
    [Subsingleton (Σ a : A, B a)] (x : MereExists B) :
    sigmaEquivMereExists.symm x = mereExistsToSigma x := rfl

/-- `sigmaToMereExists` is injective if and only if `Σ a : A, B a` is a mere proposition. -/
theorem injective_sigmaToMereExists_iff {A : Type u} {B : A → Type v} :
    Function.Injective (@sigmaToMereExists A B) ↔ Subsingleton (Σ a : A, B a) :=
  ⟨fun hinj ↦ ⟨fun s₁ s₂ ↦
    hinj (Subsingleton.elim (sigmaToMereExists s₁) (sigmaToMereExists s₂))⟩,
    fun h s₁ s₂ _ ↦ @Subsingleton.elim _ h s₁ s₂⟩

/-- `sigmaToMereExists` is bijective if and only if `Σ a : A, B a` is a mere proposition. -/
theorem bijective_sigmaToMereExists_iff {A : Type u} {B : A → Type v} :
    Function.Bijective (@sigmaToMereExists A B) ↔ Subsingleton (Σ a : A, B a) :=
  ⟨fun h ↦ injective_sigmaToMereExists_iff.mp h.1,
    fun h ↦ ⟨injective_sigmaToMereExists_iff.mpr h, surjective_sigmaToMereExists⟩⟩

/-- `Type`-valued truncated disjunction `A ∨ B` of two types `A` and `B`, realized as the
indiscrete quotient `Quot (fun _ _ : A ⊕ B ↦ True)`. -/
def MereOr (A : Type u) (B : Type v) : Type (max u v) :=
  Quot (fun _ _ : A ⊕ B ↦ True)

/-- Definitional unfolding of `MereOr`. -/
theorem mereOr_def (A : Type u) (B : Type v) :
    MereOr A B = Quot (fun _ _ : A ⊕ B ↦ True) := rfl

/-- Left introduction constructor for `MereOr A B`. -/
def MereOr.inl {A : Type u} {B : Type v} (a : A) : MereOr A B := Quot.mk _ (Sum.inl a)

/-- Right introduction constructor for `MereOr A B`. -/
def MereOr.inr {A : Type u} {B : Type v} (b : B) : MereOr A B := Quot.mk _ (Sum.inr b)

/-- `MereOr A B` is a mere proposition (`Subsingleton`). -/
instance instSubsingletonMereOr {A : Type u} {B : Type v} : Subsingleton (MereOr A B) where
  allEq := Quot.ind fun _ ↦ Quot.ind fun _ ↦ Quot.sound trivial

/-- Any two inhabitants of `MereOr A B` are equal. -/
theorem MereOr.eq_of_mem {A : Type u} {B : Type v} (x y : MereOr A B) : x = y :=
  Subsingleton.elim x y

/-- Dependent eliminator for `MereOr A B` into any family of mere propositions `P`. -/
@[elab_as_elim]
def MereOr.elim {A : Type u} {B : Type v} {P : MereOr A B → Sort w}
    [hP : ∀ x, Subsingleton (P x)] (fa : (a : A) → P (MereOr.inl a))
    (fb : (b : B) → P (MereOr.inr b)) (x : MereOr A B) : P x :=
  Quot.rec
    (fun s ↦ match s with
      | Sum.inl a => fa a
      | Sum.inr b => fb b)
    (fun _ s₂ _ ↦ match s₂ with
      | Sum.inl a₂ => (hP (MereOr.inl a₂)).allEq _ (fa a₂)
      | Sum.inr b₂ => (hP (MereOr.inr b₂)).allEq _ (fb b₂))
    x

@[simp, grind =]
theorem MereOr.elim_inl {A : Type u} {B : Type v} {P : MereOr A B → Sort w}
    [∀ x, Subsingleton (P x)] (fa : (a : A) → P (MereOr.inl a))
    (fb : (b : B) → P (MereOr.inr b)) (a : A) :
    MereOr.elim fa fb (MereOr.inl a) = fa a := rfl

@[simp, grind =]
theorem MereOr.elim_inr {A : Type u} {B : Type v} {P : MereOr A B → Sort w}
    [∀ x, Subsingleton (P x)] (fa : (a : A) → P (MereOr.inl a))
    (fb : (b : B) → P (MereOr.inr b)) (b : B) :
    MereOr.elim fa fb (MereOr.inr b) = fb b := rfl

@[simp, grind =]
theorem MereOr.nonempty_iff {A : Type u} {B : Type v} :
    Nonempty (MereOr A B) ↔ Nonempty A ∨ Nonempty B :=
  ⟨fun ⟨x⟩ ↦ Quot.ind (β := fun _ ↦ Nonempty A ∨ Nonempty B) (fun s ↦ match s with
      | Sum.inl a => Or.inl ⟨a⟩
      | Sum.inr b => Or.inr ⟨b⟩) x,
    fun h ↦ h.elim (fun ⟨a⟩ ↦ ⟨MereOr.inl a⟩) (fun ⟨b⟩ ↦ ⟨MereOr.inr b⟩)⟩

/-- Equivalence identifying `MereOr A B` with `PLift (Nonempty A ∨ Nonempty B)`. -/
noncomputable def MereOr.equivPLiftOr (A : Type u) (B : Type v) :
    MereOr A B ≃ PLift (Nonempty A ∨ Nonempty B) where
  toFun x := ⟨MereOr.nonempty_iff.mp ⟨x⟩⟩
  invFun h := by
    classical
    exact if hA : Nonempty A then MereOr.inl (Classical.choice hA)
    else MereOr.inr (Classical.choice (h.down.resolve_left hA))
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Constructive equivalence identifying `MereOr A B` with the truncation of `A ⊕ B`. -/
def MereOr.equivMereTruncSum (A : Type u) (B : Type v) :
    MereOr A B ≃ MereTrunc (A ⊕ B) :=
  Equiv.refl _

/-- Functorial action of a pair of maps on `MereOr`. -/
def MereOr.map {A : Type u} {B : Type v} {A' : Type w₁} {B' : Type w₂}
    (fa : A → A') (fb : B → B') (x : MereOr A B) : MereOr A' B' :=
  MereOr.elim (fun a ↦ MereOr.inl (fa a)) (fun b ↦ MereOr.inr (fb b)) x

@[simp, grind =]
theorem MereOr.map_inl {A : Type u} {B : Type v} {A' : Type w₁} {B' : Type w₂}
    (fa : A → A') (fb : B → B') (a : A) :
    MereOr.map fa fb (MereOr.inl a) = MereOr.inl (fa a) := rfl

@[simp, grind =]
theorem MereOr.map_inr {A : Type u} {B : Type v} {A' : Type w₁} {B' : Type w₂}
    (fa : A → A') (fb : B → B') (b : B) :
    MereOr.map fa fb (MereOr.inr b) = MereOr.inr (fb b) := rfl

/-- Symmetry equivalence `MereOr A B ≃ MereOr B A`. -/
def MereOr.comm (A : Type u) (B : Type v) : MereOr A B ≃ MereOr B A where
  toFun := MereOr.elim MereOr.inr MereOr.inl
  invFun := MereOr.elim MereOr.inr MereOr.inl
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Canonical comparison map from the disjoint union `A ⊕ B` to `MereOr A B`. -/
def sumToMereOr {A : Type u} {B : Type v} : A ⊕ B → MereOr A B
  | Sum.inl a => MereOr.inl a
  | Sum.inr b => MereOr.inr b

@[simp, grind =]
theorem sumToMereOr_inl {A : Type u} {B : Type v} (a : A) :
    sumToMereOr (Sum.inl a : A ⊕ B) = MereOr.inl a := rfl

@[simp, grind =]
theorem sumToMereOr_inr {A : Type u} {B : Type v} (b : B) :
    sumToMereOr (Sum.inr b : A ⊕ B) = MereOr.inr b := rfl

/-- The canonical map `sumToMereOr` is always surjective. -/
theorem surjective_sumToMereOr {A : Type u} {B : Type v} :
    Function.Surjective (@sumToMereOr A B) :=
  Quot.ind fun s ↦ ⟨s, match s with | Sum.inl _ => rfl | Sum.inr _ => rfl⟩

/-- Inverse map from `MereOr A B` to `A ⊕ B` when `A ⊕ B` is a mere proposition. -/
def mereOrToSum {A : Type u} {B : Type v}
    [Subsingleton (A ⊕ B)] : MereOr A B → A ⊕ B :=
  MereOr.elim Sum.inl Sum.inr

@[simp, grind =]
theorem mereOrToSum_inl {A : Type u} {B : Type v} [Subsingleton (A ⊕ B)] (a : A) :
    mereOrToSum (MereOr.inl a : MereOr A B) = Sum.inl a := rfl

@[simp, grind =]
theorem mereOrToSum_inr {A : Type u} {B : Type v} [Subsingleton (A ⊕ B)] (b : B) :
    mereOrToSum (MereOr.inr b : MereOr A B) = Sum.inr b := rfl

/-- When `A ⊕ B` is a mere proposition, it is equivalent to `MereOr A B`. -/
def sumEquivMereOr {A : Type u} {B : Type v}
    [Subsingleton (A ⊕ B)] : (A ⊕ B) ≃ MereOr A B where
  toFun := sumToMereOr
  invFun := mereOrToSum
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem sumEquivMereOr_apply {A : Type u} {B : Type v}
    [Subsingleton (A ⊕ B)] (s : A ⊕ B) : sumEquivMereOr s = sumToMereOr s := rfl

@[simp]
theorem sumEquivMereOr_symm_apply {A : Type u} {B : Type v}
    [Subsingleton (A ⊕ B)] (x : MereOr A B) : sumEquivMereOr.symm x = mereOrToSum x := rfl

/-- `sumToMereOr` is bijective if and only if `A ⊕ B` is a mere proposition. -/
theorem bijective_sumToMereOr_iff {A : Type u} {B : Type v} :
    Function.Bijective (@sumToMereOr A B) ↔ Subsingleton (A ⊕ B) :=
  ⟨fun h ↦ ⟨fun s₁ s₂ ↦ h.1 (Subsingleton.elim (sumToMereOr s₁) (sumToMereOr s₂))⟩,
    fun h ↦ ⟨fun s₁ s₂ _ ↦ @Subsingleton.elim _ h s₁ s₂, surjective_sumToMereOr⟩⟩

/-- If the disjoint union `A ⊕ B` is a mere proposition, then `A` and `B` are mutually exclusive
because `Sum.inl a` and `Sum.inr b` are always distinct. -/
theorem not_and_of_subsingleton_sum {A : Type u} {B : Type v}
    [Subsingleton (A ⊕ B)] (a : A) (b : B) : False :=
  Sum.inl_ne_inr (Subsingleton.elim (Sum.inl a) (Sum.inr b))

/-! ### 2. Tarski type universes `(U, T)` and smallness -/

/-- A Tarski universe `(U, T)` consists of a type of codes `U : Type u` and a decoding family
`T : U → Type v` closed under the empty type, dependent products (`Π`), dependent sums (`Σ`),
binary coproducts (`+`), `(-1)`-truncation, and quotients by equivalence relations (`Setoid`). -/
class IsTypeUniverse (U : Type u) (T : U → Type v) where
  /-- Code for the empty type `0`. -/
  emptyCode : U
  /-- Witness that `T emptyCode` is empty. -/
  isEmpty_empty : IsEmpty (T emptyCode)
  /-- Code constructor for dependent function types `Π (i : T a), T (b i)`. -/
  piCode : (a : U) → (T a → U) → U
  /-- Decoding equivalence for `piCode`. -/
  piEquiv : ∀ (a : U) (b : T a → U), T (piCode a b) ≃ (∀ i : T a, T (b i))
  /-- Code constructor for dependent pair types `Σ (i : T a), T (b i)`. -/
  sigmaCode : (a : U) → (T a → U) → U
  /-- Decoding equivalence for `sigmaCode`. -/
  sigmaEquiv : ∀ (a : U) (b : T a → U), T (sigmaCode a b) ≃ (Σ i : T a, T (b i))
  /-- Code constructor for binary disjoint unions `T a ⊕ T b`. -/
  sumCode : U → U → U
  /-- Decoding equivalence for `sumCode`. -/
  sumEquiv : ∀ a b : U, T (sumCode a b) ≃ T a ⊕ T b
  /-- Code constructor for `(-1)`-truncation. -/
  truncCode : U → U
  /-- Decoding equivalence for `truncCode`. -/
  truncEquiv : ∀ a : U, T (truncCode a) ≃ PLift (Nonempty (T a))
  /-- Code constructor for quotients of `T a` by an equivalence relation `Setoid (T a)`. -/
  quotCode : (a : U) → Setoid (T a) → U
  /-- Decoding equivalence for `quotCode`. -/
  quotEquiv : ∀ (a : U) (s : Setoid (T a)), T (quotCode a s) ≃ Quotient s

/-- The decoded empty code `T emptyCode` is empty. -/
instance instIsEmptyDecodeEmptyCode {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    IsEmpty (T (IsTypeUniverse.emptyCode (U := U) (T := T))) :=
  IsTypeUniverse.isEmpty_empty

/-- Every decoded truncation code `T (truncCode a)` is a mere proposition. -/
instance instSubsingletonDecodeTruncCode {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) : Subsingleton (T (IsTypeUniverse.truncCode (T := T) a)) :=
  (IsTypeUniverse.truncEquiv a).subsingleton

@[simp]
theorem nonempty_decode_truncCode_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) : Nonempty (T (IsTypeUniverse.truncCode (T := T) a)) ↔ Nonempty (T a) :=
  ⟨fun ⟨x⟩ ↦ ((IsTypeUniverse.truncEquiv a) x).down,
    fun h ↦ ⟨(IsTypeUniverse.truncEquiv a).symm ⟨h⟩⟩⟩

/-- Decoding equivalence identifying `T (truncCode a)` with `MereTrunc (T a)`. -/
noncomputable def truncMereEquiv {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a : U) :
    T (IsTypeUniverse.truncCode (T := T) a) ≃ MereTrunc (T a) :=
  (IsTypeUniverse.truncEquiv (T := T) a).trans (MereTrunc.equivPLiftNonempty (T a)).symm

/-- The canonical elimination map `e_α : T emptyCode → α` out of the decoded empty type. -/
def emptyElim (U : Type u) (T : U → Type v) [IsTypeUniverse U T] (α : Sort w) :
    T (IsTypeUniverse.emptyCode (U := U) (T := T)) → α := isEmptyElim

/-- Definitional unfolding of `emptyElim`. -/
theorem emptyElim_def (U : Type u) (T : U → Type v) [IsTypeUniverse U T] (α : Sort w) :
    emptyElim U T α = isEmptyElim := rfl

/-- Canonical embedding `T emptyCode ↪ α` out of the decoded empty type into any type `α`. -/
def emptyEmbedding (U : Type u) (T : U → Type v) [IsTypeUniverse U T] (α : Type w) :
    T (IsTypeUniverse.emptyCode (U := U) (T := T)) ↪ α :=
  ⟨emptyElim U T α, fun x ↦ isEmptyElim x⟩

@[simp]
theorem emptyEmbedding_apply (U : Type u) (T : U → Type v) [IsTypeUniverse U T] (α : Type w)
    (x : T (IsTypeUniverse.emptyCode (U := U) (T := T))) :
    emptyEmbedding U T α x = emptyElim U T α x := rfl

/-- Derived code for the unit type `1`, constructed as `Π (_ : T 0), T 0`. -/
def unitCode (U : Type u) (T : U → Type v) [IsTypeUniverse U T] : U :=
  IsTypeUniverse.piCode (T := T) (IsTypeUniverse.emptyCode (U := U) (T := T))
    (fun _ ↦ IsTypeUniverse.emptyCode (U := U) (T := T))

/-- Definitional unfolding of `unitCode`. -/
theorem unitCode_def (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    unitCode U T =
      IsTypeUniverse.piCode (T := T) (IsTypeUniverse.emptyCode (U := U) (T := T))
        (fun _ ↦ IsTypeUniverse.emptyCode (U := U) (T := T)) := rfl

/-- The decoded unit code `T (unitCode U T)` has a unique inhabitant. -/
instance instUniqueDecodeUnitCode {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    Unique (T (unitCode U T)) where
  default :=
    (IsTypeUniverse.piEquiv (T := T) (IsTypeUniverse.emptyCode (U := U) (T := T))
      (fun _ ↦ IsTypeUniverse.emptyCode (U := U) (T := T))).symm isEmptyElim
  uniq x :=
    (IsTypeUniverse.piEquiv (T := T) (IsTypeUniverse.emptyCode (U := U) (T := T))
      (fun _ ↦ IsTypeUniverse.emptyCode (U := U) (T := T))).symm_apply_apply x ▸
      congrArg _ (funext isEmptyElim)

/-- Equivalence identifying the decoded unit code `T (unitCode U T)` with `PUnit`. -/
def unitEquiv (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    T (unitCode U T) ≃ PUnit.{w} where
  toFun _ := PUnit.unit
  invFun _ := default
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem unitEquiv_apply (U : Type u) (T : U → Type v) [IsTypeUniverse U T]
    (x : T (unitCode U T)) : (unitEquiv U T x : PUnit.{w}) = PUnit.unit := rfl

@[simp]
theorem unitEquiv_symm_apply (U : Type u) (T : U → Type v) [IsTypeUniverse U T]
    (u : PUnit.{w}) : (unitEquiv U T).symm u = default := rfl

/-- Derived code `1 + 1` for the two-element Boolean type. -/
def twoCode (U : Type u) (T : U → Type v) [IsTypeUniverse U T] : U :=
  IsTypeUniverse.sumCode (T := T) (unitCode U T) (unitCode U T)

/-- Definitional unfolding of `twoCode`. -/
theorem twoCode_def (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    twoCode U T = IsTypeUniverse.sumCode (T := T) (unitCode U T) (unitCode U T) := rfl

/-- Equivalence identifying `T (twoCode U T)` with `Bool` (`inl ↦ false`, `inr ↦ true`). -/
def twoEquiv (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    T (twoCode U T) ≃ Bool :=
  (IsTypeUniverse.sumEquiv (T := T) (unitCode U T) (unitCode U T)).trans
    { toFun := fun s ↦ match s with
        | Sum.inl _ => false
        | Sum.inr _ => true
      invFun := fun b ↦ match b with
        | false => Sum.inl default
        | true => Sum.inr default
      left_inv := by
        rintro (x | y)
        · exact congrArg Sum.inl (Subsingleton.elim default x)
        · exact congrArg Sum.inr (Subsingleton.elim default y)
      right_inv := by
        rintro (_ | _) <;> rfl }

/-- The decoded two-element code `T (twoCode U T)` is nonempty. -/
instance instNonemptyDecodeTwoCode {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    Nonempty (T (twoCode U T)) :=
  ⟨(twoEquiv U T).symm false⟩

/-- The decoded two-element code `T (twoCode U T)` is nontrivial. -/
instance instNontrivialDecodeTwoCode {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    Nontrivial (T (twoCode U T)) :=
  ⟨⟨(twoEquiv U T).symm false, (twoEquiv U T).symm true,
    fun h ↦ Bool.false_ne_true (by simpa using congrArg (twoEquiv U T) h)⟩⟩

/-- Derived code for non-dependent function types `T a → T b`. -/
def arrowCode {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U) : U :=
  IsTypeUniverse.piCode (T := T) a (fun _ ↦ b)

/-- Definitional unfolding of `arrowCode`. -/
theorem arrowCode_def {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U) :
    arrowCode T a b = IsTypeUniverse.piCode (T := T) a (fun _ ↦ b) := rfl

/-- Decoding equivalence `T (arrowCode T a b) ≃ (T a → T b)`. -/
def arrowEquiv {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U) :
    T (arrowCode T a b) ≃ (T a → T b) :=
  IsTypeUniverse.piEquiv (T := T) a (fun _ ↦ b)

@[simp]
theorem arrowEquiv_apply {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U)
    (f : T (arrowCode T a b)) (i : T a) :
    arrowEquiv T a b f i = IsTypeUniverse.piEquiv (T := T) a (fun _ ↦ b) f i := rfl

@[simp]
theorem arrowEquiv_symm_apply {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U)
    (f : T a → T b) :
    (arrowEquiv T a b).symm f = (IsTypeUniverse.piEquiv (T := T) a (fun _ ↦ b)).symm f := rfl

/-- Derived code for binary Cartesian products `T a × T b`. -/
def prodCode {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U) : U :=
  IsTypeUniverse.sigmaCode (T := T) a (fun _ ↦ b)

/-- Definitional unfolding of `prodCode`. -/
theorem prodCode_def {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U) :
    prodCode T a b = IsTypeUniverse.sigmaCode (T := T) a (fun _ ↦ b) := rfl

/-- Decoding equivalence `T (prodCode T a b) ≃ T a × T b`. -/
def prodEquiv {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U) :
    T (prodCode T a b) ≃ T a × T b :=
  (IsTypeUniverse.sigmaEquiv (T := T) a (fun _ ↦ b)).trans (Equiv.sigmaEquivProd (T a) (T b))

@[simp]
theorem prodEquiv_fst {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U)
    (p : T (prodCode T a b)) :
    (prodEquiv T a b p).1 = (IsTypeUniverse.sigmaEquiv (T := T) a (fun _ ↦ b) p).1 := rfl

@[simp]
theorem prodEquiv_snd {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U)
    (p : T (prodCode T a b)) :
    (prodEquiv T a b p).2 = (IsTypeUniverse.sigmaEquiv (T := T) a (fun _ ↦ b) p).2 := rfl

@[simp]
theorem prodEquiv_symm_apply {U : Type u} (T : U → Type v) [IsTypeUniverse U T] (a b : U)
    (p : T a × T b) :
    (prodEquiv T a b).symm p =
      (IsTypeUniverse.sigmaEquiv (T := T) a (fun _ ↦ b)).symm ⟨p.1, p.2⟩ := rfl

/-- Typeclass equipping a universe `(U, T)` with a code for the natural numbers `ℕ`. -/
class HasNatCode (U : Type u) (T : U → Type v) where
  /-- Code in `U` representing the natural numbers. -/
  natCode : U
  /-- Decoding equivalence identifying `T natCode` with `ℕ`. -/
  natEquiv : T natCode ≃ ℕ

/-- The decoded natural-numbers code `T natCode` is infinite. -/
instance instInfiniteDecodeNatCode {U : Type u} {T : U → Type v} [HasNatCode U T] :
    Infinite (T (HasNatCode.natCode (U := U) (T := T))) :=
  Infinite.of_injective (HasNatCode.natEquiv (U := U) (T := T)).symm
    (HasNatCode.natEquiv (U := U) (T := T)).symm.injective

/-- A type `X` is essentially `(U, T)`-small if it is equivalent to `T a` for some code `a : U`. -/
def IsEssentiallySmall (U : Type u) (T : U → Type v) (X : Type w) : Prop :=
  ∃ a : U, Nonempty (T a ≃ X)

/-- Definitional unfolding of `IsEssentiallySmall`. -/
theorem isEssentiallySmall_def (U : Type u) (T : U → Type v) (X : Type w) :
    IsEssentiallySmall U T X = ∃ a : U, Nonempty (T a ≃ X) := rfl

/-- Logical characterization of `IsEssentiallySmall`. -/
theorem isEssentiallySmall_iff {U : Type u} {T : U → Type v} {X : Type w} :
    IsEssentiallySmall U T X ↔ ∃ a : U, Nonempty (T a ≃ X) := Iff.rfl

/-- Chosen universe code witnessing `IsEssentiallySmall U T X`. -/
noncomputable def IsEssentiallySmall.code {U : Type u} {T : U → Type v} {X : Type w}
    (h : IsEssentiallySmall U T X) : U := h.choose

/-- Chosen decoding equivalence `T h.code ≃ X` witnessing `IsEssentiallySmall U T X`. -/
noncomputable def IsEssentiallySmall.equiv {U : Type u} {T : U → Type v} {X : Type w}
    (h : IsEssentiallySmall U T X) : T h.code ≃ X := Classical.choice h.choose_spec

/-- Every decoded type `T a` is essentially `(U, T)`-small. -/
@[simp]
theorem isEssentiallySmall_decode {U : Type u} {T : U → Type v} (a : U) :
    IsEssentiallySmall U T (T a) := ⟨a, ⟨Equiv.refl (T a)⟩⟩

/-- Essential `(U, T)`-smallness transfers forward along an equivalence `X ≃ Y`. -/
theorem IsEssentiallySmall.of_equiv {U : Type u} {T : U → Type v}
    {X : Type w₁} {Y : Type w₂} (h : IsEssentiallySmall U T X) (e : X ≃ Y) :
    IsEssentiallySmall U T Y :=
  let ⟨a, ⟨ea⟩⟩ := h
  ⟨a, ⟨ea.trans e⟩⟩

/-- Equivalent types are simultaneously essentially `(U, T)`-small. -/
theorem isEssentiallySmall_congr {U : Type u} {T : U → Type v}
    {X : Type w₁} {Y : Type w₂} (e : X ≃ Y) :
    IsEssentiallySmall U T X ↔ IsEssentiallySmall U T Y :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Every empty type is essentially `(U, T)`-small in a Tarski universe. -/
theorem isEssentiallySmall_of_isEmpty {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (X : Type w) [IsEmpty X] : IsEssentiallySmall U T X :=
  ⟨IsTypeUniverse.emptyCode (U := U) (T := T), ⟨Equiv.equivOfIsEmpty _ X⟩⟩

@[simp]
theorem isEssentiallySmall_pempty (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IsEssentiallySmall U T PEmpty.{w + 1} :=
  isEssentiallySmall_of_isEmpty PEmpty.{w + 1}

@[simp]
theorem isEssentiallySmall_empty (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IsEssentiallySmall U T Empty :=
  isEssentiallySmall_of_isEmpty Empty

/-- Every contractible (`Unique`) type is essentially `(U, T)`-small in a Tarski universe. -/
theorem isEssentiallySmall_of_unique {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (X : Type w) [Unique X] : IsEssentiallySmall U T X :=
  ⟨unitCode U T, ⟨Equiv.ofUnique (T (unitCode U T)) X⟩⟩

@[simp]
theorem isEssentiallySmall_punit (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IsEssentiallySmall U T PUnit.{w + 1} :=
  isEssentiallySmall_of_unique PUnit.{w + 1}

/-- The standard `Unit` type is essentially `(U, T)`-small in a Tarski universe. -/
theorem isEssentiallySmall_unit (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IsEssentiallySmall U T Unit :=
  isEssentiallySmall_of_unique Unit

/-- Every subsingleton type is essentially `(U, T)`-small in a Tarski universe (via `0` or `1`). -/
theorem isEssentiallySmall_of_subsingleton {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (X : Type w) [Subsingleton X] : IsEssentiallySmall U T X := by
  by_cases h : Nonempty X
  · obtain ⟨x⟩ := h
    let uX : Unique X := ⟨⟨x⟩, fun y ↦ Subsingleton.elim y x⟩
    exact isEssentiallySmall_of_unique X
  · have hE : IsEmpty X := not_nonempty_iff.mp h
    exact isEssentiallySmall_of_isEmpty X

@[simp]
theorem isEssentiallySmall_bool (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IsEssentiallySmall U T Bool :=
  ⟨twoCode U T, ⟨twoEquiv U T⟩⟩

/-- In a universe equipped with `HasNatCode`, `ℕ` is essentially small. -/
@[simp]
theorem isEssentiallySmall_nat (U : Type u) (T : U → Type v) [HasNatCode U T] :
    IsEssentiallySmall U T ℕ :=
  ⟨HasNatCode.natCode (U := U) (T := T), ⟨HasNatCode.natEquiv (U := U) (T := T)⟩⟩

/-- Essential smallness is closed under binary disjoint unions `X ⊕ Y`. -/
theorem IsEssentiallySmall.sum {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w₁} {Y : Type w₂}
    (hX : IsEssentiallySmall U T X) (hY : IsEssentiallySmall U T Y) :
    IsEssentiallySmall U T (X ⊕ Y) :=
  let ⟨a, ⟨ea⟩⟩ := hX
  let ⟨b, ⟨eb⟩⟩ := hY
  ⟨IsTypeUniverse.sumCode (T := T) a b,
    ⟨(IsTypeUniverse.sumEquiv (T := T) a b).trans (ea.sumCongr eb)⟩⟩

/-- Essential smallness is closed under dependent pair types `Σ x : X, Y x`. -/
theorem IsEssentiallySmall.sigma {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w₁} {Y : X → Type w₂}
    (hX : IsEssentiallySmall U T X) (hY : ∀ x : X, IsEssentiallySmall U T (Y x)) :
    IsEssentiallySmall U T (Σ x : X, Y x) :=
  ⟨IsTypeUniverse.sigmaCode (T := T) hX.code (fun i ↦ (hY (hX.equiv i)).code),
    ⟨(IsTypeUniverse.sigmaEquiv (T := T) _ _).trans
      (Equiv.sigmaCongr hX.equiv (fun i ↦ (hY (hX.equiv i)).equiv))⟩⟩

/-- Essential smallness is closed under dependent function types `∀ x : X, Y x`. -/
theorem IsEssentiallySmall.pi {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w₁} {Y : X → Type w₂}
    (hX : IsEssentiallySmall U T X) (hY : ∀ x : X, IsEssentiallySmall U T (Y x)) :
    IsEssentiallySmall U T (∀ x : X, Y x) :=
  ⟨IsTypeUniverse.piCode (T := T) hX.code (fun i ↦ (hY (hX.equiv i)).code),
    ⟨(IsTypeUniverse.piEquiv (T := T) _ _).trans
      (Equiv.piCongr hX.equiv (fun i ↦ (hY (hX.equiv i)).equiv))⟩⟩

/-- Essential smallness is closed under binary products `X × Y`. -/
theorem IsEssentiallySmall.prod {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w₁} {Y : Type w₂}
    (hX : IsEssentiallySmall U T X) (hY : IsEssentiallySmall U T Y) :
    IsEssentiallySmall U T (X × Y) :=
  (hX.sigma (fun _ ↦ hY)).of_equiv (Equiv.sigmaEquivProd X Y)

/-- Essential smallness is closed under function types `X → Y`. -/
theorem IsEssentiallySmall.arrow {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w₁} {Y : Type w₂}
    (hX : IsEssentiallySmall U T X) (hY : IsEssentiallySmall U T Y) :
    IsEssentiallySmall U T (X → Y) :=
  hX.pi (fun _ ↦ hY)

/-- Essential smallness is closed under `PLift (Nonempty X)`. -/
theorem IsEssentiallySmall.plift_nonempty {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w} (hX : IsEssentiallySmall U T X) :
    IsEssentiallySmall U T (PLift (Nonempty X)) :=
  let ⟨a, ⟨ea⟩⟩ := hX
  ⟨IsTypeUniverse.truncCode (T := T) a,
    ⟨(IsTypeUniverse.truncEquiv (T := T) a).trans
      { toFun := fun p ↦ ⟨p.down.map ea⟩
        invFun := fun q ↦ ⟨q.down.map ea.symm⟩
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _ }⟩⟩

/-- Essential smallness is closed under `MereTrunc`. -/
theorem IsEssentiallySmall.mereTrunc {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w} (hX : IsEssentiallySmall U T X) :
    IsEssentiallySmall U T (MereTrunc X) :=
  hX.plift_nonempty.of_equiv (MereTrunc.equivPLiftNonempty X).symm

/-- Essential smallness is closed under `MereExists`. -/
theorem IsEssentiallySmall.mereExists {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w₁} {Y : X → Type w₂}
    (hX : IsEssentiallySmall U T X) (hY : ∀ x : X, IsEssentiallySmall U T (Y x)) :
    IsEssentiallySmall U T (MereExists Y) :=
  (hX.sigma hY).mereTrunc.of_equiv (MereExists.equivMereTruncSigma Y).symm

/-- Essential smallness is closed under `MereOr`. -/
theorem IsEssentiallySmall.mereOr {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w₁} {Y : Type w₂}
    (hX : IsEssentiallySmall U T X) (hY : IsEssentiallySmall U T Y) :
    IsEssentiallySmall U T (MereOr X Y) :=
  (hX.sum hY).mereTrunc.of_equiv (MereOr.equivMereTruncSum X Y).symm

/-- Essential smallness is closed under quotients by equivalence relations `Setoid X`. -/
theorem IsEssentiallySmall.quotient {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w} (hX : IsEssentiallySmall U T X) (s : Setoid X) :
    IsEssentiallySmall U T (Quotient s) := by
  obtain ⟨a, ⟨e⟩⟩ := hX
  let s' : Setoid (T a) := Setoid.comap e s
  refine ⟨IsTypeUniverse.quotCode (T := T) a s',
    ⟨(IsTypeUniverse.quotEquiv (T := T) a s').trans ?_⟩⟩
  exact
    { toFun := Quotient.lift (fun i ↦ Quotient.mk s (e i)) (fun _ _ h ↦ Quotient.sound h)
      invFun := Quotient.lift (fun x ↦ Quotient.mk s' (e.symm x)) (fun x y h ↦
        Quotient.sound (by
          change s.r (e (e.symm x)) (e (e.symm y))
          simpa using h))
      left_inv := Quotient.ind (fun i ↦ by simp)
      right_inv := Quotient.ind (fun x ↦ by simp) }

/-- The image subtype `{y : Y // ∃ x : X, f x = y}` of a map from an essentially `(U, T)`-small
domain is essentially `(U, T)`-small. -/
theorem IsEssentiallySmall.subtype_exists_eq {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {X : Type w₁} {Y : Type w₂} (hX : IsEssentiallySmall U T X) (f : X → Y) :
    IsEssentiallySmall U T {y : Y // ∃ x : X, f x = y} := by
  let s : Setoid X := ⟨fun x₁ x₂ ↦ f x₁ = f x₂, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
  refine (hX.quotient s).of_equiv ?_
  exact
    { toFun := Quotient.lift (fun x ↦ ⟨f x, x, rfl⟩) (fun _ _ (h : _ = _) ↦ Subtype.ext h)
      invFun := fun y ↦ Quotient.mk s y.2.choose
      left_inv := Quotient.ind (fun x ↦
        Quotient.sound (Exists.choose_spec (⟨x, rfl⟩ : ∃ x', f x' = f x)))
      right_inv := fun ⟨_, h⟩ ↦ Subtype.ext h.choose_spec }

/-- A type `X` is locally `(U, T)`-small if all of its identity types `PLift (x = y)` are
essentially `(U, T)`-small. -/
def IsLocallySmall (U : Type u) (T : U → Type v) (X : Type w) : Prop :=
  ∀ x y : X, IsEssentiallySmall U T (PLift (x = y))

/-- Definitional unfolding of `IsLocallySmall`. -/
theorem isLocallySmall_def (U : Type u) (T : U → Type v) (X : Type w) :
    IsLocallySmall U T X = ∀ x y : X, IsEssentiallySmall U T (PLift (x = y)) := rfl

/-- Logical characterization of `IsLocallySmall`. -/
theorem isLocallySmall_iff {U : Type u} {T : U → Type v} {X : Type w} :
    IsLocallySmall U T X ↔ ∀ x y : X, IsEssentiallySmall U T (PLift (x = y)) := Iff.rfl

/-- Local `(U, T)`-smallness pulls back along any embedding `X ↪ Y` (constructively). -/
theorem IsLocallySmall.of_embedding {U : Type u} {T : U → Type v}
    {X : Type w₁} {Y : Type w₂} (hY : IsLocallySmall U T Y) (f : X ↪ Y) :
    IsLocallySmall U T X := fun x₁ x₂ ↦
  (hY (f x₁) (f x₂)).of_equiv
    { toFun := fun h ↦ ⟨f.injective h.down⟩
      invFun := fun h ↦ ⟨congrArg f h.down⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

/-- Local `(U, T)`-smallness transfers along any equivalence `X ≃ Y`. -/
theorem IsLocallySmall.of_equiv {U : Type u} {T : U → Type v}
    {X : Type w₁} {Y : Type w₂} (hX : IsLocallySmall U T X) (e : X ≃ Y) :
    IsLocallySmall U T Y :=
  hX.of_embedding e.symm.toEmbedding

/-- Equivalent types are simultaneously locally `(U, T)`-small. -/
theorem isLocallySmall_congr {U : Type u} {T : U → Type v}
    {X : Type w₁} {Y : Type w₂} (e : X ≃ Y) :
    IsLocallySmall U T X ↔ IsLocallySmall U T Y :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Under standard Lean axioms, every type is locally `(U, T)`-small over any Tarski universe
because identity types `PLift (x = y)` are subsingletons. -/
theorem isLocallySmall_of_isTypeUniverse (U : Type u) (T : U → Type v) [IsTypeUniverse U T]
    (X : Type w) : IsLocallySmall U T X := fun x y ↦
  isEssentiallySmall_of_subsingleton (PLift (x = y))

/-! ### 3. Intended-domain Tarski universe instances -/

/-- Constructive Tarski universe instance on `(Type u, id)`. -/
instance instIsTypeUniverseType : IsTypeUniverse (Type u) (id : Type u → Type u) where
  emptyCode := PEmpty.{u + 1}
  isEmpty_empty := ⟨fun x ↦ PEmpty.elim x⟩
  piCode α β := ∀ i : α, β i
  piEquiv α β := Equiv.refl (∀ i : α, β i)
  sigmaCode α β := Σ i : α, β i
  sigmaEquiv α β := Equiv.refl (Σ i : α, β i)
  sumCode α β := α ⊕ β
  sumEquiv α β := Equiv.refl (α ⊕ β)
  truncCode α := ULift.{u} (PLift (Nonempty α))
  truncEquiv _ := Equiv.ulift
  quotCode _ s := Quotient s
  quotEquiv _ s := Equiv.refl (Quotient s)

/-- Constructive `HasNatCode` instance on `(Type u, id)` using `ULift.{u} ℕ`. -/
instance instHasNatCodeType : HasNatCode (Type u) (id : Type u → Type u) where
  natCode := ULift.{u} ℕ
  natEquiv := Equiv.ulift

/-- Constructive proof that every type `X : Type w` is locally `(Type u, id)`-small. -/
@[simp]
theorem isLocallySmall_type (X : Type w) :
    IsLocallySmall (Type u) (id : Type u → Type u) X := fun x y ↦
  ⟨ULift.{u} (PLift (x = y)), ⟨Equiv.ulift⟩⟩

/-- Every type `α : Type u` is essentially `(Type u, id)`-small. -/
@[simp]
theorem isEssentiallySmall_type_self (α : Type u) :
    IsEssentiallySmall (Type u) (id : Type u → Type u) α :=
  ⟨α, ⟨Equiv.refl α⟩⟩

/-- Hereditarily finite Tarski universe instance on `(ℕ, Fin)`. -/
noncomputable instance instIsTypeUniverseFin : IsTypeUniverse ℕ Fin where
  emptyCode := 0
  isEmpty_empty := inferInstance
  piCode n f := ∏ i : Fin n, f i
  piEquiv n f :=
    (finCongr (by simp)).trans (Fintype.equivFin (∀ i : Fin n, Fin (f i))).symm
  sigmaCode n f := ∑ i : Fin n, f i
  sigmaEquiv n f :=
    (finCongr (by simp)).trans (Fintype.equivFin (Σ i : Fin n, Fin (f i))).symm
  sumCode m n := m + n
  sumEquiv m n := finSumFinEquiv.symm
  truncCode n := if n = 0 then 0 else 1
  truncEquiv n :=
    if hn : n = 0 then
      by
        subst hn
        have hEmpty : IsEmpty (PLift (Nonempty (Fin 0))) := ⟨fun ⟨⟨i⟩⟩ ↦ Fin.elim0 i⟩
        exact Equiv.equivOfIsEmpty (Fin 0) (PLift (Nonempty (Fin 0)))
    else
      have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hU : Unique (PLift (Nonempty (Fin n))) := ⟨⟨⟨hne⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
      (finCongr (by simp [hn])).trans (Equiv.ofUnique (Fin 1) (PLift (Nonempty (Fin n))))
  quotCode _ s := Nat.card (Quotient s)
  quotEquiv _ s :=
    have hFin : Finite (Quotient s) :=
      Finite.of_surjective (Quotient.mk s) (Quotient.ind (fun i ↦ ⟨i, rfl⟩))
    (Finite.equivFin (Quotient s)).symm

/-- A type `X` is essentially `(ℕ, Fin)`-small if and only if `X` is finite. -/
@[simp]
theorem isEssentiallySmall_fin_iff {X : Type w} :
    IsEssentiallySmall ℕ Fin X ↔ Finite X :=
  ⟨fun ⟨n, ⟨e⟩⟩ ↦ Finite.of_equiv (Fin n) e,
    fun h ↦ ⟨Nat.card X, ⟨(@Finite.equivFin X h).symm⟩⟩⟩

/-- The type of natural numbers `ℕ` is not essentially `(ℕ, Fin)`-small. -/
theorem not_isEssentiallySmall_fin_nat : ¬ IsEssentiallySmall ℕ Fin ℕ := by
  rw [isEssentiallySmall_fin_iff]
  intro hFin
  exact @not_finite ℕ inferInstance hFin

/-- The hereditarily finite universe `(ℕ, Fin)` admits no code for the natural numbers `ℕ`. -/
theorem not_nonempty_hasNatCode_fin : ¬ Nonempty (HasNatCode ℕ Fin) := fun ⟨h⟩ ↦
  not_isEssentiallySmall_fin_nat (@isEssentiallySmall_nat ℕ Fin h)

end Papers.arxiv_1612_05468

end
