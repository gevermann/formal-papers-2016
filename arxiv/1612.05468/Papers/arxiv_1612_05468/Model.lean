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
public import PaperLib.Data.W.Basic
public import PaperLib.Data.W.Bisim
public import PaperLib.Data.W.Iso
public import Papers.arxiv_1612_05468.IdModels
public import Papers.arxiv_1612_05468.Types

/-!
# The Model of Iterative Multisets and Iterative Sets

This module formalizes Sections 4 and 5 (`iterative-sets/model.tex` and
`iterative-sets/lemmas.tex`) of Håkon Robbestad Gylterud's *From Multisets to Sets in Homotopy Type
Theory* (`arXiv:1612.05468v1`) over an arbitrary Tarski universe `(U, T)`:

1. **Iterative multisets (`IterMultiset`)**: realized on the isomorphism quotient of `WType T`,
   together with the constructor `IterMultiset.sup`, structural induction
   `IterMultiset.inductionOn`, the proof-relevant equality groupoid `MultisetEq` (`x =_M y`), the
   occurrence space `MultisetMem` (`x ∈_M y`) with `sup` characterization
   `MultisetMem x (sup a f) ≃ Σ i : T a, MultisetEq (f i) x`, and the two-fold multiplicity
   benchmarks `(∅ ∈_M {∅, ∅}) ≃ Bool` and `({∅, ∅} ∈_M {{∅, ∅}}) ≃ Bool`.
2. **Iterative sets (`IsIterSet`, `IterSet`)**: proof-relevant witness `IterSetWitness` and
   predicate `IsIterSet`, recursive embedding characterizations on `IterMultiset.sup`, the subtype
   carrier `IterSet U T` (`V`, with projection `IterSet.val` and `Σ`-presentation
   `IterSetSigma U T`), `Type`-valued and `Prop`-valued membership (`IterSet.MemType`,
   `IterSet.Mem`), the embedding constructor `IterSet.sup`, canonical `(indexCode, elemEmb)`
   decomposition, unconditional `(U, T)`-likeness `isULike_iterSet`, and unconditional
   well-foundedness `IterSet.wellFounded_mem`.
3. **Extensionality, local `U`-smallness, and small images**: multiset extensionality
   `multisetExtensionality` and its unconstrained collapse `multisetExtensionalityOfIsIterSet`
   when the target is an iterative set, mere propositionality of `IterSetWitness`, `MultisetEq`
   on `IterSet`, and `MultisetMem` into `IterSet`, the equivalence
   `IterSet.apValEquiv : PLift (x = y) ≃ MultisetEq x.val y.val`, membership coextensiveness
   transfer `forallMemIterSetIffEquiv`, set extensionality `IterSet.ext`, inductive local
   `(U, T)`-smallness `isLocallySmall_iterSet`, and the quotient-image set construction `imageSet`
   with elimination into arbitrary families of mere propositions `imageSet_ind`.

## Main declarations

* `Papers.arxiv_1612_05468.IterMultiset`, `Papers.arxiv_1612_05468.IterMultiset.ofWType`,
  `Papers.arxiv_1612_05468.IterMultiset.sup`, `Papers.arxiv_1612_05468.IterMultiset.inductionOn`.
* `Papers.arxiv_1612_05468.MultisetEq`, `Papers.arxiv_1612_05468.multisetEqSupEquiv`,
  `Papers.arxiv_1612_05468.MultisetMem`, `Papers.arxiv_1612_05468.multisetMemSupEquiv`,
  `Papers.arxiv_1612_05468.multisetMemEmptyDoubleEquivBool`,
  `Papers.arxiv_1612_05468.multisetMemDoubleSingletonEquivBool`.
* `Papers.arxiv_1612_05468.IterSetWitness`, `Papers.arxiv_1612_05468.IsIterSet`,
  `Papers.arxiv_1612_05468.isIterSet_sup_iff`, `Papers.arxiv_1612_05468.iterSetWitnessSupEquiv`,
  `Papers.arxiv_1612_05468.isIterSet_sup_iff_injective`.
* `Papers.arxiv_1612_05468.IterSet`, `Papers.arxiv_1612_05468.IterSetSigma`,
  `Papers.arxiv_1612_05468.iterSetEquivSigma`, `Papers.arxiv_1612_05468.IterSet.MemType`,
  `Papers.arxiv_1612_05468.IterSet.Mem`, `Papers.arxiv_1612_05468.IterSet.sup`,
  `Papers.arxiv_1612_05468.IterSet.indexCode`, `Papers.arxiv_1612_05468.IterSet.elemEmb`,
  `Papers.arxiv_1612_05468.isULike_iterSet`, `Papers.arxiv_1612_05468.IterSet.wellFounded_mem`,
  `Papers.arxiv_1612_05468.IterSet.instWellFoundedMem`.
* `Papers.arxiv_1612_05468.IsMultisetNatural`, `Papers.arxiv_1612_05468.multisetExtensionality`,
  `Papers.arxiv_1612_05468.multisetExtensionalityOfIsIterSet`,
  `Papers.arxiv_1612_05468.IterSet.apValEquiv`, `Papers.arxiv_1612_05468.forallMemIterSetIffEquiv`,
  `Papers.arxiv_1612_05468.forallMemTypeEquiv`, `Papers.arxiv_1612_05468.IterSet.ext`,
  `Papers.arxiv_1612_05468.isExtensionalMem_iterSet`,
  `Papers.arxiv_1612_05468.isLocallySmall_iterSet`.
* `Papers.arxiv_1612_05468.imageSet`, `Papers.arxiv_1612_05468.mem_imageSet_self`,
  `Papers.arxiv_1612_05468.imageSetElim`, `Papers.arxiv_1612_05468.imageSet_ind`,
  `Papers.arxiv_1612_05468.mem_imageSet_iff`.

## Source correspondence

* Section 4 (`iterative-sets/model.tex`):
  * Definition 4:1 (`iterative-sets/model.tex`, lines 6–20, recalling `arXiv:1610.08027`):
    `IterMultiset`, `IterMultiset.sup`, `MultisetEq`, `MultisetMem`, `multisetMemSupEquiv`,
    `emptyMultiset`, `doubleEmptyMultiset`, `singletonDoubleEmptyMultiset`,
    `multisetMemEmptyDoubleEquivBool`, `multisetMemDoubleSingletonEquivBool`.
  * Definition 4:2 (`iterative-sets/model.tex`, lines 33–41): `IterSetWitness`, `IsIterSet`,
    `isIterSet_sup_iff`, `iterSetWitnessSupEquiv`, `isIterSet_sup_iff_injective`.
  * Definition 4:3 (`iterative-sets/model.tex`, lines 47–55): `IterSet`, `IterSet.val`,
    `IterSetSigma`, `iterSetEquivSigma`, `IterSet.MemType`, `IterSet.Mem`.
  * Notation 4:4 (`iterative-sets/model.tex`, lines 56–62): `IterSet.sup`, `IterSet.indexCode`,
    `IterSet.elemEmb`, `IterSet.sup_indexCode_elemEmb`, `isULike_iterSet`,
    `IterSet.wellFounded_mem`, `IterSet.instWellFoundedMem`.
* Section 5 (`iterative-sets/lemmas.tex`):
  * Theorem 5:1 (`iterative-sets/lemmas.tex`, lines 10–15): `MultisetMem.transEq`,
    `IsMultisetNatural`, `multisetExtensionality`, `multisetExtensionalityOfIsIterSet`,
    `not_nonempty_multisetEq_equiv_forall_self_equiv`.
  * Lemma 5:2 (`iterative-sets/lemmas.tex`, lines 17–22): `instSubsingletonIterSetWitness`.
  * Lemma 5:3 (`iterative-sets/lemmas.tex`, lines 24–28): `instSubsingletonMultisetEqVal`,
    `IterSet.apVal`, `IterSet.bijective_apVal`, `IterSet.apValEquiv`.
  * Lemma 5:4 (`iterative-sets/lemmas.tex`, lines 30–38): `instSubsingletonMultisetMemVal`,
    `instSubsingletonIterSetMemType`, `pliftMemEquivMemType`.
  * Lemma 5:5 & Extensionality (`iterative-sets/lemmas.tex`, lines 4–5 and 40–54):
    `forallMemIterSetIffEquiv`, `forallMemTypeEquiv`, `IterSet.ext`, `IterSet.ext_iff`,
    `isExtensionalMem_iterSet`.
  * Lemma 5:6 & Local `U`-smallness (`iterative-sets/lemmas.tex`, lines 56–76):
    `isLocallySmall_iterSet`, `imageSet`, `mem_imageSet_self`, `imageSetElim`, `imageSet_ind`,
    `mem_imageSet_iff`.

## Formalization notes

* Minor typographical variable slips in `arXiv:1612.05468v1`:
  1. In Definition 4:2 (`iterative-sets/model.tex`, line 37), `\itset (\sup a f)` writes
     `∏_{i : T a} \itset (f a)` where `a : U` and `f : T a → M`; the intended bound argument is
     `f i` (`isIterSet_sup_iff`).
  2. In Theorem 5:1 (`iterative-sets/lemmas.tex`, line 12), the restated multiset extensionality
     formula writes `x =_M y ≃ ∏_{z : M} ((z ∈_M y) ≃ (z ∈_M y))` with `y` repeated in place of
     `x` on the left-hand side of the inner equivalence (cf. the companion multiset paper
     `arXiv:1610.08027` cited in `iterative-sets/lemmas.tex`, line 15). For distinct multisets
     such as `x = ∅` and `y = {∅, ∅}`, `x =_M y` is empty while `∏_z ((z ∈_M y) ≃ (z ∈_M y))` is
     inhabited by `Equiv.refl` (`not_nonempty_multisetEq_equiv_forall_self_equiv`). Moreover, on
     the `0`-truncated quotient carrier `IterMultiset U T` in Lean with standard axioms, sections
     over `z : IterMultiset U T` require explicit right-equivariance `IsMultisetNatural` along
     `MultisetEq z₁ z₂` (`multisetExtensionality`), which holds automatically whenever
     `IsIterSet y` (`multisetExtensionalityOfIsIterSet`).
-/

@[expose] public section

universe u v w

namespace PaperLib.WType
export _root_.WType (
  head head_mk child child_mk mk_head_child map
  Bisim bisim_mk_iff bisimSetoid
  equivPSet equivPSet_mk quotientBisimEquivZFSet quotientBisimEquivZFSet_mk
  Iso isoEquivSigma isoSetoid isoSetoid_rel_iff
  ChildOcc IsIsoNatural isoEquivNaturalChildOcc
  ExtensionalWitness IsExtensional isExtensional_iff isExtensional_iff_of_iso
  nonempty_extensionalWitness_iff instSubsingletonExtensionalWitness
  IsChildEmbedding isChildEmbedding_iff isExtensional_mk_iff
  isChildEmbedding_iff_forall_iso_imp_eq
)
end PaperLib.WType

namespace PaperLib.WType.Iso
export _root_.WType.Iso (
  mkIso refl symm trans refl_trans trans_refl trans_assoc
  symm_trans trans_symm symm_symm symm_refl symm_trans_rev
  symmEquiv bisim childOccEquiv isIsoNatural_childOccEquiv
)
end PaperLib.WType.Iso

namespace PaperLib.WType.ChildOcc
export _root_.WType.ChildOcc (
  mkOcc mkOcc_eta congrLeft transIso transIso_refl transIso_trans
)
end PaperLib.WType.ChildOcc

namespace PaperLib.WType.Bisim
export _root_.WType.Bisim (refl symm trans)
end PaperLib.WType.Bisim

namespace PaperLib.WType.IsExtensional
export _root_.WType.IsExtensional (
  of_childOcc subsingleton_iso nonempty_iso_of_bisim pliftBisimEquivIso
)
end PaperLib.WType.IsExtensional

namespace Papers.arxiv_1612_05468

/-! ### 1. Iterative multisets (`IterMultiset`), `MultisetEq`, and `MultisetMem` -/

/-- The carrier `M` of iterative multisets over a signature `(U, T)`, realized as the quotient of
`WType T` by the tree-isomorphism setoid `PaperLib.WType.isoSetoid T`. -/
def IterMultiset (U : Type u) (T : U → Type v) : Type (max u v) :=
  Quotient (PaperLib.WType.isoSetoid T)

/-- Definitional unfolding of `IterMultiset`. -/
theorem iterMultiset_def (U : Type u) (T : U → Type v) :
    IterMultiset U T = Quotient (PaperLib.WType.isoSetoid T) :=
  rfl

/-- Canonical quotient projection sending a `W`-tree `w : WType T` to its iterative multiset
`IterMultiset.ofWType w`. -/
def IterMultiset.ofWType {U : Type u} {T : U → Type v} (w : WType T) : IterMultiset U T :=
  Quotient.mk (PaperLib.WType.isoSetoid T) w

/-- Definitional unfolding of `IterMultiset.ofWType`. -/
theorem IterMultiset.ofWType_def {U : Type u} {T : U → Type v} (w : WType T) :
    IterMultiset.ofWType w = Quotient.mk (PaperLib.WType.isoSetoid T) w :=
  rfl

/-- Two `W`-trees represent the same iterative multiset if and only if they are tree-isomorphic. -/
theorem IterMultiset.ofWType_eq_iff {U : Type u} {T : U → Type v} {w₁ w₂ : WType T} :
    IterMultiset.ofWType w₁ = IterMultiset.ofWType w₂ ↔
      Nonempty (PaperLib.WType.Iso w₁ w₂) :=
  (Quotient.eq (r := PaperLib.WType.isoSetoid T)).trans PaperLib.WType.isoSetoid_rel_iff

/-- Every iterative multiset is represented by some `W`-tree. -/
theorem IterMultiset.surjective_ofWType {U : Type u} {T : U → Type v} :
    Function.Surjective (@IterMultiset.ofWType U T) :=
  Quotient.ind fun w ↦ ⟨w, rfl⟩

@[simp, grind =]
theorem IterMultiset.ofWType_out {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    IterMultiset.ofWType (Quotient.out x) = x :=
  Quotient.out_eq x

/-- Chosen tree isomorphism witnessing `Quotient.out (IterMultiset.ofWType w) ≃ w`. -/
noncomputable def IterMultiset.outIso {U : Type u} {T : U → Type v} (w : WType T) :
    PaperLib.WType.Iso (Quotient.out (IterMultiset.ofWType w)) w :=
  (IterMultiset.ofWType_eq_iff.mp (IterMultiset.ofWType_out (IterMultiset.ofWType w))).some

/-- Multiset constructor `sup a f` assembling an iterative multiset from a universe code `a : U`
and a `T a`-indexed family of child multisets `f : T a → IterMultiset U T`. -/
noncomputable def IterMultiset.sup {U : Type u} {T : U → Type v}
    (a : U) (f : T a → IterMultiset U T) : IterMultiset U T :=
  IterMultiset.ofWType (WType.mk a (fun i ↦ Quotient.out (f i)))

/-- Definitional unfolding of `IterMultiset.sup`. -/
theorem IterMultiset.sup_def {U : Type u} {T : U → Type v}
    (a : U) (f : T a → IterMultiset U T) :
    IterMultiset.sup a f = IterMultiset.ofWType (WType.mk a (fun i ↦ Quotient.out (f i))) :=
  rfl

@[simp, grind =]
theorem IterMultiset.ofWType_mk {U : Type u} {T : U → Type v} (a : U) (g : T a → WType T) :
    IterMultiset.ofWType (WType.mk a g) =
      IterMultiset.sup a (fun i ↦ IterMultiset.ofWType (g i)) :=
  IterMultiset.ofWType_eq_iff.mpr
    ⟨PaperLib.WType.Iso.mkIso (Equiv.refl (T a)) (fun i ↦ (IterMultiset.outIso (g i)).symm)⟩

/-- Every iterative multiset is of the form `IterMultiset.sup a f` for some `a : U` and
`f : T a → IterMultiset U T`. -/
theorem IterMultiset.exists_sup {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    ∃ (a : U) (f : T a → IterMultiset U T), x = IterMultiset.sup a f :=
  Quotient.inductionOn x fun ⟨a, g⟩ ↦
    ⟨a, fun i ↦ IterMultiset.ofWType (g i), IterMultiset.ofWType_mk a g⟩

/-- Structural `Prop`-induction principle on `IterMultiset U T` along `IterMultiset.sup`. -/
theorem IterMultiset.inductionOn {U : Type u} {T : U → Type v}
    {P : IterMultiset U T → Prop}
    (hsup : ∀ (a : U) (f : T a → IterMultiset U T),
      (∀ i : T a, P (f i)) → P (IterMultiset.sup a f))
    (x : IterMultiset U T) : P x :=
  Quotient.inductionOn x fun w ↦ by
    induction w with
    | mk a g ih =>
      change P (IterMultiset.ofWType (WType.mk a g))
      rw [IterMultiset.ofWType_mk]
      exact hsup a (fun i ↦ IterMultiset.ofWType (g i)) ih

/-- Proof-relevant multiset equality space `x =_M y`, modeling the HoTT identity type of `M` via
tree isomorphisms between canonical representatives. -/
def MultisetEq {U : Type u} {T : U → Type v} (x y : IterMultiset U T) : Type (max u v) :=
  PaperLib.WType.Iso (Quotient.out x) (Quotient.out y)

/-- Definitional unfolding of `MultisetEq`. -/
theorem multisetEq_def {U : Type u} {T : U → Type v} (x y : IterMultiset U T) :
    MultisetEq x y = PaperLib.WType.Iso (Quotient.out x) (Quotient.out y) :=
  rfl

/-- Reflexivity isomorphism in `MultisetEq x x`. -/
noncomputable def MultisetEq.refl {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    MultisetEq x x :=
  PaperLib.WType.Iso.refl (Quotient.out x)

/-- Symmetry operation inverting `MultisetEq x y` to `MultisetEq y x`. -/
noncomputable def MultisetEq.symm {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (p : MultisetEq x y) : MultisetEq y x :=
  PaperLib.WType.Iso.symm p

/-- Transitivity composition of `MultisetEq x y` and `MultisetEq y z`. -/
noncomputable def MultisetEq.trans {U : Type u} {T : U → Type v} {x y z : IterMultiset U T}
    (p : MultisetEq x y) (q : MultisetEq y z) : MultisetEq x z :=
  PaperLib.WType.Iso.trans p q

@[simp, grind =]
theorem MultisetEq.refl_trans {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (p : MultisetEq x y) : (MultisetEq.refl x).trans p = p :=
  PaperLib.WType.Iso.refl_trans p

@[simp, grind =]
theorem MultisetEq.trans_refl {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (p : MultisetEq x y) : p.trans (MultisetEq.refl y) = p :=
  PaperLib.WType.Iso.trans_refl p

@[simp, grind =]
theorem MultisetEq.trans_assoc {U : Type u} {T : U → Type v} {w x y z : IterMultiset U T}
    (p : MultisetEq w x) (q : MultisetEq x y) (r : MultisetEq y z) :
    (p.trans q).trans r = p.trans (q.trans r) :=
  PaperLib.WType.Iso.trans_assoc p q r

@[simp, grind =]
theorem MultisetEq.symm_trans {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (p : MultisetEq x y) : p.symm.trans p = MultisetEq.refl y :=
  PaperLib.WType.Iso.symm_trans p

@[simp, grind =]
theorem MultisetEq.trans_symm {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (p : MultisetEq x y) : p.trans p.symm = MultisetEq.refl x :=
  PaperLib.WType.Iso.trans_symm p

@[simp, grind =]
theorem MultisetEq.symm_symm {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (p : MultisetEq x y) : p.symm.symm = p :=
  PaperLib.WType.Iso.symm_symm p

@[simp, grind =]
theorem MultisetEq.symm_refl {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    (MultisetEq.refl x).symm = MultisetEq.refl x :=
  PaperLib.WType.Iso.symm_refl (Quotient.out x)

@[simp, grind =]
theorem MultisetEq.symm_trans_rev {U : Type u} {T : U → Type v} {x y z : IterMultiset U T}
    (p : MultisetEq x y) (q : MultisetEq y z) :
    (p.trans q).symm = q.symm.trans p.symm :=
  PaperLib.WType.Iso.symm_trans_rev p q

/-- Inversion equivalence `MultisetEq x y ≃ MultisetEq y x`. -/
noncomputable def MultisetEq.symmEquiv {U : Type u} {T : U → Type v} (x y : IterMultiset U T) :
    MultisetEq x y ≃ MultisetEq y x :=
  PaperLib.WType.Iso.symmEquiv (Quotient.out x) (Quotient.out y)

@[simp, grind =]
theorem MultisetEq.symmEquiv_apply {U : Type u} {T : U → Type v} (x y : IterMultiset U T)
    (p : MultisetEq x y) : MultisetEq.symmEquiv x y p = p.symm :=
  rfl

@[simp, grind =]
theorem MultisetEq.symmEquiv_symm_apply {U : Type u} {T : U → Type v} (x y : IterMultiset U T)
    (q : MultisetEq y x) : (MultisetEq.symmEquiv x y).symm q = q.symm :=
  rfl

/-- `MultisetEq x y` is nonempty if and only if `x = y` in `IterMultiset U T`. -/
theorem nonempty_multisetEq_iff_eq {U : Type u} {T : U → Type v} {x y : IterMultiset U T} :
    Nonempty (MultisetEq x y) ↔ x = y := by
  rw [multisetEq_def, ← IterMultiset.ofWType_eq_iff, IterMultiset.ofWType_out,
    IterMultiset.ofWType_out]

/-- Underlying quotient equality extracted from a multiset isomorphism `p : MultisetEq x y`. -/
theorem MultisetEq.eq {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (p : MultisetEq x y) : x = y :=
  nonempty_multisetEq_iff_eq.mp ⟨p⟩

private lemma iso_conj_left {U : Type u} {T : U → Type v} {w₁' w₁ w₂' w₂ : WType T}
    (u₁ : PaperLib.WType.Iso w₁' w₁) (u₂ : PaperLib.WType.Iso w₂' w₂)
    (p : PaperLib.WType.Iso w₁' w₂') :
    u₁.trans ((u₁.symm.trans (p.trans u₂)).trans u₂.symm) = p := by
  simp only [PaperLib.WType.Iso.trans_assoc, PaperLib.WType.Iso.trans_symm,
    PaperLib.WType.Iso.trans_refl]
  rw [← PaperLib.WType.Iso.trans_assoc, PaperLib.WType.Iso.trans_symm,
    PaperLib.WType.Iso.refl_trans]

private lemma iso_conj_right {U : Type u} {T : U → Type v} {w₁' w₁ w₂' w₂ : WType T}
    (u₁ : PaperLib.WType.Iso w₁' w₁) (u₂ : PaperLib.WType.Iso w₂' w₂)
    (q : PaperLib.WType.Iso w₁ w₂) :
    u₁.symm.trans ((u₁.trans (q.trans u₂.symm)).trans u₂) = q := by
  simp only [PaperLib.WType.Iso.trans_assoc, PaperLib.WType.Iso.symm_trans,
    PaperLib.WType.Iso.trans_refl]
  rw [← PaperLib.WType.Iso.trans_assoc, PaperLib.WType.Iso.symm_trans,
    PaperLib.WType.Iso.refl_trans]

/-- Canonical equivalence identifying `MultisetEq (ofWType w₁) (ofWType w₂)` with
`PaperLib.WType.Iso w₁ w₂`. -/
noncomputable def multisetEqOfWTypeEquiv {U : Type u} {T : U → Type v} (w₁ w₂ : WType T) :
    MultisetEq (IterMultiset.ofWType w₁) (IterMultiset.ofWType w₂) ≃
      PaperLib.WType.Iso w₁ w₂ where
  toFun p := (IterMultiset.outIso w₁).symm.trans
    (PaperLib.WType.Iso.trans p (IterMultiset.outIso w₂))
  invFun q := (IterMultiset.outIso w₁).trans (q.trans (IterMultiset.outIso w₂).symm)
  left_inv p := by exact iso_conj_left (IterMultiset.outIso w₁) (IterMultiset.outIso w₂) p
  right_inv q := by exact iso_conj_right (IterMultiset.outIso w₁) (IterMultiset.outIso w₂) q

/-- Structural decomposition `(sup a f =_M sup b g) ≃ Σ α : T a ≃ T b, ∀ i : T a, f i =_M g (α i)`
of multiset equality on `IterMultiset.sup`. -/
noncomputable def multisetEqSupEquiv {U : Type u} {T : U → Type v}
    (a b : U) (f : T a → IterMultiset U T) (g : T b → IterMultiset U T) :
    MultisetEq (IterMultiset.sup a f) (IterMultiset.sup b g) ≃
      Σ α : T a ≃ T b, ∀ i : T a, MultisetEq (f i) (g (α i)) :=
  (multisetEqOfWTypeEquiv (WType.mk a (fun i ↦ Quotient.out (f i)))
    (WType.mk b (fun j ↦ Quotient.out (g j)))).trans
    (PaperLib.WType.isoEquivSigma (WType.mk a (fun i ↦ Quotient.out (f i)))
      (WType.mk b (fun j ↦ Quotient.out (g j))))

/-- Equality of two `IterMultiset.sup` terms holds if and only if there is an arity bijection
matching corresponding child multisets. -/
theorem IterMultiset.sup_eq_iff {U : Type u} {T : U → Type v} {a b : U}
    {f : T a → IterMultiset U T} {g : T b → IterMultiset U T} :
    IterMultiset.sup a f = IterMultiset.sup b g ↔ ∃ α : T a ≃ T b, ∀ i : T a, f i = g (α i) := by
  rw [← nonempty_multisetEq_iff_eq, (multisetEqSupEquiv a b f g).nonempty_congr, nonempty_sigma]
  exact exists_congr fun α ↦
    Classical.nonempty_pi.trans (forall_congr' fun i ↦ nonempty_multisetEq_iff_eq)

/-- Occurrence type `x ∈_M y` of an iterative multiset `x` as an immediate element of `y`. -/
def MultisetMem {U : Type u} {T : U → Type v} (x y : IterMultiset U T) : Type (max u v) :=
  PaperLib.WType.ChildOcc (Quotient.out x) (Quotient.out y)

/-- Definitional unfolding of `MultisetMem`. -/
theorem multisetMem_def {U : Type u} {T : U → Type v} (x y : IterMultiset U T) :
    MultisetMem x y = PaperLib.WType.ChildOcc (Quotient.out x) (Quotient.out y) :=
  rfl

/-- Equivalence identifying `MultisetMem (ofWType w₁) (ofWType w₂)` with
`PaperLib.WType.ChildOcc w₁ w₂`. -/
noncomputable def multisetMemOfWTypeEquiv {U : Type u} {T : U → Type v} (w₁ w₂ : WType T) :
    MultisetMem (IterMultiset.ofWType w₁) (IterMultiset.ofWType w₂) ≃
      PaperLib.WType.ChildOcc w₁ w₂ :=
  ((IterMultiset.outIso w₂).childOccEquiv (Quotient.out (IterMultiset.ofWType w₁))).trans
    (PaperLib.WType.ChildOcc.congrLeft (IterMultiset.outIso w₁) w₂)

/-- Occurrences `x ∈_M sup a f` of `x` in `IterMultiset.sup a f` are canonically equivalent to
`Σ i : T a, MultisetEq (f i) x`. -/
noncomputable def multisetMemSupEquiv {U : Type u} {T : U → Type v}
    (x : IterMultiset U T) (a : U) (f : T a → IterMultiset U T) :
    MultisetMem x (IterMultiset.sup a f) ≃ Σ i : T a, MultisetEq (f i) x :=
  ((IterMultiset.outIso (WType.mk a (fun i ↦ Quotient.out (f i)))).childOccEquiv
      (Quotient.out x)).trans
    { toFun := fun occ ↦ ⟨occ.index, occ.iso⟩
      invFun := fun s ↦ PaperLib.WType.ChildOcc.mkOcc s.1 s.2
      left_inv := PaperLib.WType.ChildOcc.mkOcc_eta
      right_inv := fun ⟨_, _⟩ ↦ rfl }

@[simp, grind =]
theorem nonempty_multisetMem_sup_iff {U : Type u} {T : U → Type v}
    {x : IterMultiset U T} {a : U} {f : T a → IterMultiset U T} :
    Nonempty (MultisetMem x (IterMultiset.sup a f)) ↔ ∃ i : T a, f i = x := by
  rw [(multisetMemSupEquiv x a f).nonempty_congr, nonempty_sigma]
  exact exists_congr fun i ↦ nonempty_multisetEq_iff_eq

section MultiplicityBenchmarks

/-- The empty iterative multiset `∅ = sup emptyCode emptyElim` over a Tarski universe `(U, T)`. -/
noncomputable def emptyMultiset (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IterMultiset U T :=
  IterMultiset.sup (IsTypeUniverse.emptyCode (U := U) (T := T)) (emptyElim U T (IterMultiset U T))

/-- Definitional unfolding of `emptyMultiset`. -/
theorem emptyMultiset_def (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    emptyMultiset U T =
      IterMultiset.sup (IsTypeUniverse.emptyCode (U := U) (T := T))
        (emptyElim U T (IterMultiset U T)) :=
  rfl

/-- The duplicate-element multiset `{∅, ∅} = sup (twoCode U T) (fun _ ↦ ∅)`. -/
noncomputable def doubleEmptyMultiset (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IterMultiset U T :=
  IterMultiset.sup (twoCode U T) (Function.const _ (emptyMultiset U T))

/-- Definitional unfolding of `doubleEmptyMultiset`. -/
theorem doubleEmptyMultiset_def (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    doubleEmptyMultiset U T =
      IterMultiset.sup (twoCode U T) (Function.const _ (emptyMultiset U T)) :=
  rfl

/-- The unary multiset `{{∅, ∅}} = sup (unitCode U T) (fun _ ↦ {∅, ∅})`. -/
noncomputable def singletonDoubleEmptyMultiset (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    IterMultiset U T :=
  IterMultiset.sup (unitCode U T) (Function.const _ (doubleEmptyMultiset U T))

/-- Definitional unfolding of `singletonDoubleEmptyMultiset`. -/
theorem singletonDoubleEmptyMultiset_def (U : Type u) (T : U → Type v) [IsTypeUniverse U T] :
    singletonDoubleEmptyMultiset U T =
      IterMultiset.sup (unitCode U T) (Function.const _ (doubleEmptyMultiset U T)) :=
  rfl

/-- The empty multiset has a unique self-equality witness. -/
noncomputable instance instUniqueMultisetEqEmpty {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] :
    Unique (MultisetEq (emptyMultiset U T) (emptyMultiset U T)) := by
  let e := multisetEqSupEquiv
    (IsTypeUniverse.emptyCode (U := U) (T := T))
    (IsTypeUniverse.emptyCode (U := U) (T := T))
    (emptyElim U T (IterMultiset U T))
    (emptyElim U T (IterMultiset U T))
  refine
    { default := MultisetEq.refl (emptyMultiset U T)
      uniq := fun p ↦ e.injective ?_ }
  rcases e p with ⟨α₁, _⟩
  rcases e (MultisetEq.refl (emptyMultiset U T)) with ⟨α₂, _⟩
  have hα : α₁ = α₂ := Equiv.ext fun i ↦ isEmptyElim i
  subst hα
  exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ isEmptyElim i))

/-- Multiplicity benchmark `(∅ ∈_M {∅, ∅}) ≃ Bool`: the empty multiset occurs twice in
`{∅, ∅}`. -/
noncomputable def multisetMemEmptyDoubleEquivBool {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] :
    MultisetMem (emptyMultiset U T) (doubleEmptyMultiset U T) ≃ Bool :=
  (multisetMemSupEquiv (emptyMultiset U T) (twoCode U T)
    (Function.const _ (emptyMultiset U T))).trans <|
    (show (Σ _ : T (twoCode U T), MultisetEq (emptyMultiset U T) (emptyMultiset U T)) ≃
        T (twoCode U T) from
      { toFun := Sigma.fst
        invFun := fun i ↦ ⟨i, default⟩
        left_inv := fun ⟨_, p⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim default p))
        right_inv := fun _ ↦ rfl }).trans
      (twoEquiv U T)

/-- Multiplicity benchmark `({∅, ∅} ∈_M {{∅, ∅}}) ≃ Bool`: because `{∅, ∅}` has two
self-automorphisms, `{∅, ∅}` has two distinct occurrences in the unary multiset `{{∅, ∅}}`. -/
noncomputable def multisetMemDoubleSingletonEquivBool {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] :
    MultisetMem (doubleEmptyMultiset U T) (singletonDoubleEmptyMultiset U T) ≃ Bool :=
  (multisetMemSupEquiv (doubleEmptyMultiset U T) (unitCode U T)
    (Function.const _ (doubleEmptyMultiset U T))).trans <|
    (show (Σ _ : T (unitCode U T),
          MultisetEq (doubleEmptyMultiset U T) (doubleEmptyMultiset U T)) ≃
        MultisetEq (doubleEmptyMultiset U T) (doubleEmptyMultiset U T) from
      { toFun := Sigma.snd
        invFun := fun p ↦ ⟨default, p⟩
        left_inv := fun ⟨i, _⟩ ↦ Sigma.ext (Subsingleton.elim default i) HEq.rfl
        right_inv := fun _ ↦ rfl }).trans <|
      (multisetEqSupEquiv (twoCode U T) (twoCode U T)
        (Function.const _ (emptyMultiset U T))
        (Function.const _ (emptyMultiset U T))).trans <|
        (show (Σ _ : Equiv.Perm (T (twoCode U T)),
              ∀ _ : T (twoCode U T), MultisetEq (emptyMultiset U T) (emptyMultiset U T)) ≃
            Equiv.Perm (T (twoCode U T)) from
          { toFun := Sigma.fst
            invFun := fun α ↦ ⟨α, Function.const _ default⟩
            left_inv := fun ⟨_, h⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ h))
            right_inv := fun _ ↦ rfl }).trans <|
          (Equiv.permCongr (twoEquiv U T)).trans
            { toFun := fun σ ↦ σ false
              invFun := fun b ↦ match b with
                | false => Equiv.refl Bool
                | true =>
                  { toFun := not
                    invFun := not
                    left_inv := Bool.not_not
                    right_inv := Bool.not_not }
              left_inv := fun σ ↦ by
                ext x
                dsimp only
                cases hfalse : σ false <;> cases x
                · exact hfalse.symm
                · cases htrue : σ true
                  · exact False.elim (Bool.false_ne_true (σ.injective (hfalse.trans htrue.symm)))
                  · rfl
                · exact hfalse.symm
                · cases htrue : σ true
                  · rfl
                  · exact False.elim (Bool.false_ne_true (σ.injective (hfalse.trans htrue.symm)))
              right_inv := fun b ↦ by cases b <;> rfl }

/-- No multiset isomorphism exists between `∅` and `{∅, ∅}` in any Tarski universe `(U, T)`. -/
theorem isEmpty_multisetEq_empty_doubleEmpty {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    IsEmpty (MultisetEq (emptyMultiset U T) (doubleEmptyMultiset U T)) :=
  ⟨fun p ↦ by
    obtain ⟨α, _⟩ := multisetEqSupEquiv
      (IsTypeUniverse.emptyCode (U := U) (T := T)) (twoCode U T)
      (emptyElim U T (IterMultiset U T)) (Function.const _ (emptyMultiset U T)) p
    exact isEmptyElim (α.symm ((twoEquiv U T).symm false))⟩

/-- Concrete refutation of the self-equivalence formula `x =_M y ≃ ∏_z (z ∈_M y ≃ z ∈_M y)` at
`x = emptyMultiset U T` and `y = doubleEmptyMultiset U T`. -/
theorem not_nonempty_multisetEq_equiv_forall_self_equiv {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] :
    ¬ Nonempty
      (MultisetEq (emptyMultiset U T) (doubleEmptyMultiset U T) ≃
        ∀ z : IterMultiset U T,
          MultisetMem z (doubleEmptyMultiset U T) ≃ MultisetMem z (doubleEmptyMultiset U T)) := by
  rintro ⟨e⟩
  exact isEmpty_multisetEq_empty_doubleEmpty.false (e.symm fun _ ↦ Equiv.refl _)

end MultiplicityBenchmarks

/-! ### 2. Iterative sets (`IsIterSet`, `IterSet`), `IterSet.sup`, and `IsULike` -/

/-- Proof-relevant witness type `itset x` certifying that `x : IterMultiset U T` is hereditarily
set-like. -/
def IterSetWitness {U : Type u} {T : U → Type v} (x : IterMultiset U T) : Type (max u v) :=
  PaperLib.WType.ExtensionalWitness (Quotient.out x)

/-- Definitional unfolding of `IterSetWitness`. -/
theorem iterSetWitness_def {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    IterSetWitness x = PaperLib.WType.ExtensionalWitness (Quotient.out x) :=
  rfl

/-- Predicate `IsIterSet x` stating that an iterative multiset `x : IterMultiset U T` is an
iterative set (hereditarily set-like). -/
def IsIterSet {U : Type u} {T : U → Type v} (x : IterMultiset U T) : Prop :=
  PaperLib.WType.IsExtensional (Quotient.out x)

/-- Definitional unfolding of `IsIterSet`. -/
theorem isIterSet_def {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    IsIterSet x = PaperLib.WType.IsExtensional (Quotient.out x) :=
  rfl

/-- Logical characterization of `IsIterSet`. -/
theorem isIterSet_iff {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    IsIterSet x ↔ PaperLib.WType.IsExtensional (Quotient.out x) :=
  Iff.rfl

@[simp, grind =]
theorem isIterSet_ofWType_iff {U : Type u} {T : U → Type v} (w : WType T) :
    IsIterSet (IterMultiset.ofWType w) ↔ PaperLib.WType.IsExtensional w :=
  PaperLib.WType.isExtensional_iff_of_iso (IterMultiset.outIso w)

/-- `IterSetWitness x` is inhabited if and only if `IsIterSet x` holds. -/
theorem nonempty_iterSetWitness_iff {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    Nonempty (IterSetWitness x) ↔ IsIterSet x :=
  PaperLib.WType.nonempty_extensionalWitness_iff (Quotient.out x)

/-- `IterSetWitness x` (`itset x`) is a mere proposition (`Subsingleton`) for every
`x : IterMultiset U T`. -/
instance instSubsingletonIterSetWitness {U : Type u} {T : U → Type v} (x : IterMultiset U T) :
    Subsingleton (IterSetWitness x) :=
  PaperLib.WType.instSubsingletonExtensionalWitness (Quotient.out x)

/-- Any multiset occurring in an iterative set is itself an iterative set. -/
theorem IsIterSet.of_multisetMem {U : Type u} {T : U → Type v} {z x : IterMultiset U T}
    (hx : IsIterSet x) (h : MultisetMem z x) : IsIterSet z :=
  PaperLib.WType.IsExtensional.of_childOcc hx h

private lemma isChildEmbedding_mk_out_iff {U : Type u} {T : U → Type v}
    (a : U) (f : T a → IterMultiset U T) :
    PaperLib.WType.IsChildEmbedding (WType.mk a (fun i ↦ Quotient.out (f i))) ↔
      ∀ z : IterMultiset U T, Subsingleton (MultisetMem z (IterMultiset.sup a f)) := by
  let w := WType.mk a (fun i ↦ Quotient.out (f i))
  rw [PaperLib.WType.isChildEmbedding_iff]
  constructor
  · intro hw z
    have heq : MultisetMem z (IterMultiset.sup a f) =
        MultisetMem (IterMultiset.ofWType (Quotient.out z)) (IterMultiset.ofWType w) := by
      rw [IterMultiset.ofWType_out]; rfl
    rw [heq]
    exact @Equiv.subsingleton _ _
      (multisetMemOfWTypeEquiv (Quotient.out z) w) (hw (Quotient.out z))
  · intro hsub z₀
    exact @Equiv.subsingleton _ _
      (multisetMemOfWTypeEquiv z₀ w).symm (hsub (IterMultiset.ofWType z₀))

/-- Recursive characterization of `IsIterSet` on `IterMultiset.sup`: `sup a f` is an iterative set
if and only if every multiset occurs in `sup a f` at most once and every `f i` is an iterative
set. -/
theorem isIterSet_sup_iff {U : Type u} {T : U → Type v} (a : U) (f : T a → IterMultiset U T) :
    IsIterSet (IterMultiset.sup a f) ↔
      (∀ z : IterMultiset U T, Subsingleton (MultisetMem z (IterMultiset.sup a f))) ∧
        (∀ i : T a, IsIterSet (f i)) := by
  rw [IterMultiset.sup_def, isIterSet_ofWType_iff, PaperLib.WType.isExtensional_mk_iff,
    isChildEmbedding_mk_out_iff]
  rfl

/-- Proof-relevant recursive decomposition of `IterSetWitness (IterMultiset.sup a f)` into single
multiplicity of occurrences and child witnesses `∀ i : T a, IterSetWitness (f i)`. -/
noncomputable def iterSetWitnessSupEquiv {U : Type u} {T : U → Type v}
    (a : U) (f : T a → IterMultiset U T) :
    IterSetWitness (IterMultiset.sup a f) ≃
      PLift (∀ z : IterMultiset U T, Subsingleton (MultisetMem z (IterMultiset.sup a f))) ×
        (∀ i : T a, IterSetWitness (f i)) := by
  have hiff :
      Nonempty (IterSetWitness (IterMultiset.sup a f)) ↔
        Nonempty
          (PLift (∀ z : IterMultiset U T, Subsingleton (MultisetMem z (IterMultiset.sup a f))) ×
            (∀ i : T a, IterSetWitness (f i))) := by
    rw [nonempty_iterSetWitness_iff, isIterSet_sup_iff, nonempty_prod, Classical.nonempty_pi]
    exact and_congr ⟨fun h ↦ ⟨⟨h⟩⟩, fun ⟨⟨h⟩⟩ ↦ h⟩
      (forall_congr' fun i ↦ (nonempty_iterSetWitness_iff (f i)).symm)
  exact
    { toFun := fun w ↦ (hiff.mp ⟨w⟩).some
      invFun := fun p ↦ (hiff.mpr ⟨p⟩).some
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Injectivity characterization of `IsIterSet (IterMultiset.sup a f)`: `sup a f` is an iterative
set if and only if `f : T a → IterMultiset U T` is injective and every `f i` is an iterative
set. -/
theorem isIterSet_sup_iff_injective {U : Type u} {T : U → Type v}
    (a : U) (f : T a → IterMultiset U T) :
    IsIterSet (IterMultiset.sup a f) ↔ Function.Injective f ∧ (∀ i : T a, IsIterSet (f i)) := by
  rw [IterMultiset.sup_def, isIterSet_ofWType_iff, PaperLib.WType.isExtensional_mk_iff]
  constructor
  · rintro ⟨hce, hch⟩
    have hinj := (PaperLib.WType.isChildEmbedding_iff_forall_iso_imp_eq hch).mp hce
    refine ⟨fun i₁ i₂ h ↦ hinj i₁ i₂ ?_, hch⟩
    exact nonempty_multisetEq_iff_eq.mpr h
  · rintro ⟨hinj, hch⟩
    refine ⟨(PaperLib.WType.isChildEmbedding_iff_forall_iso_imp_eq hch).mpr
      fun i₁ i₂ hiso ↦ ?_, hch⟩
    exact hinj (nonempty_multisetEq_iff_eq.mp hiso)

/-- The empty multiset `emptyMultiset U T` is an iterative set. -/
theorem isIterSet_emptyMultiset {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    IsIterSet (emptyMultiset U T) :=
  (isIterSet_sup_iff_injective _ _).mpr ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩

/-- `{∅, ∅}` is not an iterative set because `∅` occurs twice in `{∅, ∅}`. -/
theorem not_isIterSet_doubleEmptyMultiset {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    ¬ IsIterSet (doubleEmptyMultiset U T) := by
  intro h
  have hsub := ((isIterSet_sup_iff _ _).mp h).1 (emptyMultiset U T)
  have hbool : Subsingleton Bool :=
    @Equiv.subsingleton _ _ multisetMemEmptyDoubleEquivBool.symm hsub
  exact Bool.false_ne_true (@Subsingleton.elim Bool hbool false true)

/-- `{{∅, ∅}}` is not an iterative set (both because its member `{∅, ∅}` fails `IsIterSet` and
because `{∅, ∅}` occurs twice in `{{∅, ∅}}`). -/
theorem not_isIterSet_singletonDoubleEmptyMultiset {U : Type u} {T : U → Type v}
    [IsTypeUniverse U T] :
    ¬ IsIterSet (singletonDoubleEmptyMultiset U T) := by
  intro h
  exact not_isIterSet_doubleEmptyMultiset (((isIterSet_sup_iff _ _).mp h).2 default)

/-- The cumulative type `V` of iterative sets over `(U, T)`, defined as the subtype
`{ x : IterMultiset U T // IsIterSet x }`. -/
def IterSet (U : Type u) (T : U → Type v) : Type (max u v) :=
  { x : IterMultiset U T // IsIterSet x }

/-- Definitional unfolding of `IterSet`. -/
theorem iterSet_def (U : Type u) (T : U → Type v) :
    IterSet U T = { x : IterMultiset U T // IsIterSet x } :=
  rfl

/-- Underlying multiset projection `π₀ : IterSet U T → IterMultiset U T`. -/
def IterSet.val {U : Type u} {T : U → Type v} (x : IterSet U T) : IterMultiset U T :=
  Subtype.val x

/-- Definitional unfolding of `IterSet.val`. -/
theorem IterSet.val_def {U : Type u} {T : U → Type v} (x : IterSet U T) :
    x.val = Subtype.val x :=
  rfl

/-- Every `x : IterSet U T` satisfies `IsIterSet x.val`. -/
theorem IterSet.isIterSet_val {U : Type u} {T : U → Type v} (x : IterSet U T) :
    IsIterSet x.val :=
  x.2

/-- The underlying multiset projection `IterSet.val` (`π₀`) is injective. -/
theorem IterSet.val_injective {U : Type u} {T : U → Type v} :
    Function.Injective (@IterSet.val U T) :=
  Subtype.val_injective

@[simp, grind =]
theorem IterSet.val_inj {U : Type u} {T : U → Type v} {x y : IterSet U T} :
    x.val = y.val ↔ x = y :=
  Subtype.ext_iff.symm

/-- Dependent pair presentation `Σ x : IterMultiset U T, IterSetWitness x` of `IterSet U T`. -/
def IterSetSigma (U : Type u) (T : U → Type v) : Type (max u v) :=
  Σ x : IterMultiset U T, IterSetWitness x

/-- Definitional unfolding of `IterSetSigma`. -/
theorem iterSetSigma_def (U : Type u) (T : U → Type v) :
    IterSetSigma U T = Σ x : IterMultiset U T, IterSetWitness x :=
  rfl

/-- Canonical equivalence between the subtype `IterSet U T` and `IterSetSigma U T`. -/
noncomputable def iterSetEquivSigma {U : Type u} {T : U → Type v} :
    IterSet U T ≃ IterSetSigma U T where
  toFun x := ⟨x.val, ((nonempty_iterSetWitness_iff x.val).mpr x.isIterSet_val).some⟩
  invFun s := ⟨s.1, (nonempty_iterSetWitness_iff s.1).mp ⟨s.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

@[simp, grind =]
theorem iterSetEquivSigma_apply_fst {U : Type u} {T : U → Type v} (x : IterSet U T) :
    (iterSetEquivSigma x).1 = x.val :=
  rfl

@[simp, grind =]
theorem iterSetEquivSigma_symm_val {U : Type u} {T : U → Type v} (s : IterSetSigma U T) :
    (iterSetEquivSigma.symm s).val = s.1 :=
  rfl

/-- `Type`-valued membership space `x ∈_V y := π₀ x ∈_M π₀ y` on `IterSet U T`. -/
def IterSet.MemType {U : Type u} {T : U → Type v} (x y : IterSet U T) : Type (max u v) :=
  MultisetMem x.val y.val

/-- Definitional unfolding of `IterSet.MemType`. -/
theorem IterSet.memType_def {U : Type u} {T : U → Type v} (x y : IterSet U T) :
    IterSet.MemType x y = MultisetMem x.val y.val :=
  rfl

/-- `Prop`-valued membership relation on `IterSet U T` (`x ∈ y` iff `MultisetMem x.val y.val` is
nonempty). -/
def IterSet.Mem {U : Type u} {T : U → Type v} (y x : IterSet U T) : Prop :=
  Nonempty (MultisetMem x.val y.val)

/-- Standard `Membership` instance `∈` on `IterSet U T`. -/
instance instMembershipIterSet {U : Type u} {T : U → Type v} :
    Membership (IterSet U T) (IterSet U T) :=
  ⟨IterSet.Mem⟩

/-- Unfolding characterization of `x ∈ y` on `IterSet U T`. -/
theorem IterSet.mem_def {U : Type u} {T : U → Type v} {x y : IterSet U T} :
    x ∈ y ↔ Nonempty (MultisetMem x.val y.val) :=
  Iff.rfl

/-- Equivalence of `x ∈ y` with nonemptiness of `IterSet.MemType x y`. -/
theorem IterSet.mem_iff_nonempty_memType {U : Type u} {T : U → Type v} {x y : IterSet U T} :
    x ∈ y ↔ Nonempty (IterSet.MemType x y) :=
  Iff.rfl

/-- Construct an iterative set `IterSet.sup a f` from a code `a : U` and an embedding
`f : T a ↪ IterSet U T`. -/
noncomputable def IterSet.sup {U : Type u} {T : U → Type v}
    (a : U) (f : T a ↪ IterSet U T) : IterSet U T :=
  ⟨IterMultiset.sup a (fun i ↦ (f i).val),
    (isIterSet_sup_iff_injective a (fun i ↦ (f i).val)).mpr
      ⟨IterSet.val_injective.comp f.injective, fun i ↦ (f i).isIterSet_val⟩⟩

@[simp, grind =]
theorem IterSet.val_sup {U : Type u} {T : U → Type v} (a : U) (f : T a ↪ IterSet U T) :
    (IterSet.sup a f).val = IterMultiset.sup a (fun i ↦ (f i).val) :=
  rfl

@[simp, grind =]
theorem IterSet.mem_sup_iff {U : Type u} {T : U → Type v}
    {z : IterSet U T} {a : U} {f : T a ↪ IterSet U T} :
    z ∈ IterSet.sup a f ↔ ∃ i : T a, f i = z := by
  rw [IterSet.mem_def, IterSet.val_sup, nonempty_multisetMem_sup_iff]
  exact exists_congr fun i ↦ IterSet.val_inj

/-- Every indexed value `f i` belongs to `IterSet.sup a f`. -/
theorem IterSet.mem_sup_self {U : Type u} {T : U → Type v}
    (a : U) (f : T a ↪ IterSet U T) (i : T a) :
    f i ∈ IterSet.sup a f :=
  IterSet.mem_sup_iff.mpr ⟨i, rfl⟩

/-- Canonical universe code `ā : U` of the root index type of `x : IterSet U T`. -/
noncomputable def IterSet.indexCode {U : Type u} {T : U → Type v} (x : IterSet U T) : U :=
  PaperLib.WType.head (Quotient.out x.val)

/-- Definitional unfolding of `IterSet.indexCode`. -/
theorem IterSet.indexCode_def {U : Type u} {T : U → Type v} (x : IterSet U T) :
    x.indexCode = PaperLib.WType.head (Quotient.out x.val) :=
  rfl

private lemma val_eq_sup_indexCode_child {U : Type u} {T : U → Type v} (x : IterSet U T) :
    x.val = IterMultiset.sup x.indexCode
      (fun i ↦ IterMultiset.ofWType (PaperLib.WType.child (Quotient.out x.val) i)) := by
  have hmk := PaperLib.WType.mk_head_child (Quotient.out x.val)
  have hof := congrArg IterMultiset.ofWType hmk
  rw [IterMultiset.ofWType_mk, IterMultiset.ofWType_out] at hof
  exact hof.symm

/-- Canonical member embedding `ã : T x.indexCode ↪ IterSet U T` decomposing an iterative set
`x`. -/
noncomputable def IterSet.elemEmb {U : Type u} {T : U → Type v}
    (x : IterSet U T) : T x.indexCode ↪ IterSet U T where
  toFun i :=
    ⟨IterMultiset.ofWType (PaperLib.WType.child (Quotient.out x.val) i), by
      have hxset : IsIterSet (IterMultiset.sup x.indexCode
          (fun j ↦ IterMultiset.ofWType (PaperLib.WType.child (Quotient.out x.val) j))) :=
        val_eq_sup_indexCode_child x ▸ x.isIterSet_val
      exact ((isIterSet_sup_iff_injective x.indexCode _).mp hxset).2 i⟩
  inj' := by
    intro i₁ i₂ h
    have hxset : IsIterSet (IterMultiset.sup x.indexCode
        (fun j ↦ IterMultiset.ofWType (PaperLib.WType.child (Quotient.out x.val) j))) :=
      val_eq_sup_indexCode_child x ▸ x.isIterSet_val
    exact ((isIterSet_sup_iff_injective x.indexCode _).mp hxset).1 (congrArg IterSet.val h)

@[simp, grind =]
theorem IterSet.val_elemEmb {U : Type u} {T : U → Type v} (x : IterSet U T) (i : T x.indexCode) :
    (x.elemEmb i).val = IterMultiset.ofWType (PaperLib.WType.child (Quotient.out x.val) i) :=
  rfl

@[simp, grind =]
theorem IterSet.sup_indexCode_elemEmb {U : Type u} {T : U → Type v} (x : IterSet U T) :
    IterSet.sup x.indexCode x.elemEmb = x :=
  IterSet.val_inj.mp (val_eq_sup_indexCode_child x).symm

/-- Membership in `x : IterSet U T` is equivalent to lying in the range of `x.elemEmb`. -/
theorem IterSet.mem_iff_exists_elemEmb {U : Type u} {T : U → Type v} (z x : IterSet U T) :
    z ∈ x ↔ ∃ i : T x.indexCode, x.elemEmb i = z := by
  conv_lhs => rw [← x.sup_indexCode_elemEmb]
  exact IterSet.mem_sup_iff

/-- Canonical equivalence `T x.indexCode ≃ ElemSub (IterSet U T) x` between the decoded root code
of `x` and the subtype of members of `x`. -/
noncomputable def IterSet.elemSubEquivDecode {U : Type u} {T : U → Type v} (x : IterSet U T) :
    T x.indexCode ≃ ElemSub (IterSet U T) x where
  toFun i := ⟨x.elemEmb i, (IterSet.mem_iff_exists_elemEmb (x.elemEmb i) x).mpr ⟨i, rfl⟩⟩
  invFun z := ((IterSet.mem_iff_exists_elemEmb z.1 x).mp z.2).choose
  left_inv i := by
    have hz : x.elemEmb i ∈ x := (IterSet.mem_iff_exists_elemEmb (x.elemEmb i) x).mpr ⟨i, rfl⟩
    exact x.elemEmb.injective
      (((IterSet.mem_iff_exists_elemEmb (x.elemEmb i) x).mp hz).choose_spec)
  right_inv z :=
    Subtype.ext (((IterSet.mem_iff_exists_elemEmb z.1 x).mp z.2).choose_spec)

/-- `(IterSet U T, ∈)` is unconditionally `(U, T)`-like: every element collection
`ElemSub (IterSet U T) x` is essentially `(U, T)`-small. -/
theorem isULike_iterSet (U : Type u) (T : U → Type v) : IsULike U T (IterSet U T) := by
  rw [isULike_iff]
  intro x
  rw [isEssentiallySmall_iff]
  exact ⟨x.indexCode, ⟨x.elemSubEquivDecode⟩⟩

/-- Unconditional well-foundedness of membership `(· ∈ ·)` on `IterSet U T`. -/
theorem IterSet.wellFounded_mem {U : Type u} {T : U → Type v} :
    WellFounded ((· ∈ ·) : IterSet U T → IterSet U T → Prop) := by
  have hacc : ∀ (m : IterMultiset U T) (x : IterSet U T), x.val = m → Acc (· ∈ ·) x := by
    refine IterMultiset.inductionOn fun a f ih x hx ↦ Acc.intro x fun z hz ↦ ?_
    rw [IterSet.mem_def, hx, nonempty_multisetMem_sup_iff] at hz
    obtain ⟨i, hi⟩ := hz
    exact ih i z hi.symm
  exact ⟨fun x ↦ hacc x.val x rfl⟩

/-- Typeclass instance registering unconditional well-foundedness of `(· ∈ ·)` on
`IterSet U T`. -/
instance IterSet.instWellFoundedMem {U : Type u} {T : U → Type v} :
    WellFounded ((· ∈ ·) : IterSet U T → IterSet U T → Prop) :=
  IterSet.wellFounded_mem

/-- `WellFoundedRelation` instance on `IterSet U T` induced by set membership `(· ∈ ·)`. -/
instance instWellFoundedRelationIterSet {U : Type u} {T : U → Type v} :
    WellFoundedRelation (IterSet U T) :=
  ⟨(· ∈ ·), IterSet.wellFounded_mem⟩

/-- No iterative set is a member of itself (`x ∉ x`). -/
theorem IterSet.mem_irrefl {U : Type u} {T : U → Type v} (x : IterSet U T) : x ∉ x :=
  irrefl_of (· ∈ ·) x

/-- Membership on `IterSet U T` is asymmetric (`x ∈ y → y ∉ x`). -/
theorem IterSet.mem_asymm {U : Type u} {T : U → Type v} {x y : IterSet U T} (h : x ∈ y) : y ∉ x :=
  asymm_of (· ∈ ·) h

/-! ### 3. Section 5 basic results: multiset extensionality, set extensionality, and images -/

/-- Right transport of a multiset occurrence `occ : MultisetMem z₁ x` along a multiset equality
`q : MultisetEq z₁ z₂`. -/
noncomputable def MultisetMem.transEq {U : Type u} {T : U → Type v} {z₁ z₂ x : IterMultiset U T}
    (occ : MultisetMem z₁ x) (q : MultisetEq z₁ z₂) : MultisetMem z₂ x :=
  PaperLib.WType.ChildOcc.transIso occ q

/-- Definitional unfolding of `MultisetMem.transEq`. -/
theorem MultisetMem.transEq_def {U : Type u} {T : U → Type v} {z₁ z₂ x : IterMultiset U T}
    (occ : MultisetMem z₁ x) (q : MultisetEq z₁ z₂) :
    occ.transEq q = PaperLib.WType.ChildOcc.transIso occ q :=
  rfl

@[simp, grind =]
theorem MultisetMem.transEq_refl {U : Type u} {T : U → Type v} {z x : IterMultiset U T}
    (occ : MultisetMem z x) : occ.transEq (MultisetEq.refl z) = occ :=
  PaperLib.WType.ChildOcc.transIso_refl occ

@[simp, grind =]
theorem MultisetMem.transEq_trans {U : Type u} {T : U → Type v}
    {z₁ z₂ z₃ x : IterMultiset U T} (occ : MultisetMem z₁ x)
    (q₁ : MultisetEq z₁ z₂) (q₂ : MultisetEq z₂ z₃) :
    (occ.transEq q₁).transEq q₂ = occ.transEq (q₁.trans q₂) :=
  PaperLib.WType.ChildOcc.transIso_trans occ q₁ q₂

/-- Left pushforward equivalence `MultisetMem z x ≃ MultisetMem z y` induced by
`p : MultisetEq x y`. -/
noncomputable def MultisetEq.multisetMemEquiv {U : Type u} {T : U → Type v}
    {x y : IterMultiset U T} (p : MultisetEq x y) (z : IterMultiset U T) :
    MultisetMem z x ≃ MultisetMem z y :=
  PaperLib.WType.Iso.childOccEquiv p (Quotient.out z)

/-- Right-equivariance (naturality) condition on a family
`F : ∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y` with respect to `MultisetEq`. -/
def IsMultisetNatural {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (F : ∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y) : Prop :=
  ∀ ⦃z₁ z₂ : IterMultiset U T⦄ (q : MultisetEq z₁ z₂) (occ : MultisetMem z₁ x),
    F z₂ (occ.transEq q) = (F z₁ occ).transEq q

/-- Logical characterization of `IsMultisetNatural`. -/
theorem isMultisetNatural_iff {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (F : ∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y) :
    IsMultisetNatural F ↔
      ∀ ⦃z₁ z₂ : IterMultiset U T⦄ (q : MultisetEq z₁ z₂) (occ : MultisetMem z₁ x),
        F z₂ (occ.transEq q) = (F z₁ occ).transEq q :=
  Iff.rfl

/-- Every `p : MultisetEq x y` induces a `MultisetEq`-natural family of occurrence equivalences. -/
theorem MultisetEq.isMultisetNatural_multisetMemEquiv {U : Type u} {T : U → Type v}
    {x y : IterMultiset U T} (p : MultisetEq x y) :
    IsMultisetNatural p.multisetMemEquiv :=
  fun _ _ q occ ↦ PaperLib.WType.Iso.isIsoNatural_childOccEquiv p q occ

private lemma isIsoNatural_conjugate {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    {F : ∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y} (hF : IsMultisetNatural F) :
    PaperLib.WType.IsIsoNatural (fun w : WType T ↦
      (PaperLib.WType.ChildOcc.congrLeft (IterMultiset.outIso w) (Quotient.out x)).symm.trans
        ((F (IterMultiset.ofWType w)).trans
          (PaperLib.WType.ChildOcc.congrLeft (IterMultiset.outIso w) (Quotient.out y)))) := by
  intro w₁ w₂ q occ
  let q' : MultisetEq (IterMultiset.ofWType w₁) (IterMultiset.ofWType w₂) :=
    (IterMultiset.outIso w₁).trans (q.trans (IterMultiset.outIso w₂).symm)
  have hq₁ :
      q.trans (IterMultiset.outIso w₂).symm =
        (IterMultiset.outIso w₁).symm.trans
          ((IterMultiset.outIso w₁).trans (q.trans (IterMultiset.outIso w₂).symm)) := by
    rw [← PaperLib.WType.Iso.trans_assoc, PaperLib.WType.Iso.symm_trans,
      PaperLib.WType.Iso.refl_trans]
  have hq₂ :
      ((IterMultiset.outIso w₁).trans (q.trans (IterMultiset.outIso w₂).symm)).trans
          (IterMultiset.outIso w₂) =
        (IterMultiset.outIso w₁).trans q := by
    rw [PaperLib.WType.Iso.trans_assoc, PaperLib.WType.Iso.trans_assoc,
      PaperLib.WType.Iso.symm_trans, PaperLib.WType.Iso.trans_refl]
  have harg :
      PaperLib.WType.ChildOcc.transIso (PaperLib.WType.ChildOcc.transIso occ q)
          (IterMultiset.outIso w₂).symm =
        MultisetMem.transEq
          (PaperLib.WType.ChildOcc.transIso occ (IterMultiset.outIso w₁).symm) q' :=
    (PaperLib.WType.ChildOcc.transIso_trans occ q (IterMultiset.outIso w₂).symm).trans <|
      (congrArg (PaperLib.WType.ChildOcc.transIso occ) hq₁).trans
        (PaperLib.WType.ChildOcc.transIso_trans occ (IterMultiset.outIso w₁).symm q').symm
  exact
    (congrArg
      (fun u ↦ PaperLib.WType.ChildOcc.transIso
        (F (IterMultiset.ofWType w₂) u) (IterMultiset.outIso w₂))
      harg).trans <|
    (congrArg (fun u ↦ PaperLib.WType.ChildOcc.transIso u (IterMultiset.outIso w₂))
      (hF q' (PaperLib.WType.ChildOcc.transIso occ (IterMultiset.outIso w₁).symm))).trans <|
    (PaperLib.WType.ChildOcc.transIso_trans _ q' (IterMultiset.outIso w₂)).trans <|
    (congrArg (PaperLib.WType.ChildOcc.transIso _) hq₂).trans
      (PaperLib.WType.ChildOcc.transIso_trans _ (IterMultiset.outIso w₁) q).symm

/-- **Multiset Extensionality:** multiset equalities `MultisetEq x y` are canonically equivalent to
`MultisetEq`-natural families of occurrence equivalences
`∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y`. -/
noncomputable def multisetExtensionality {U : Type u} {T : U → Type v}
    (x y : IterMultiset U T) :
    MultisetEq x y ≃
      { F : ∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y // IsMultisetNatural F } :=
  (PaperLib.WType.isoEquivNaturalChildOcc (Quotient.out x) (Quotient.out y)).trans
    { toFun := fun G ↦ ⟨fun z ↦ G.1 (Quotient.out z), fun _ _ q occ ↦ G.2 q occ⟩
      invFun := fun F ↦
        ⟨fun w ↦
          (PaperLib.WType.ChildOcc.congrLeft (IterMultiset.outIso w) (Quotient.out x)).symm.trans
            ((F.1 (IterMultiset.ofWType w)).trans
              (PaperLib.WType.ChildOcc.congrLeft (IterMultiset.outIso w) (Quotient.out y))),
          by exact isIsoNatural_conjugate F.2⟩
      left_inv := fun ⟨G, hG⟩ ↦ by
        apply Subtype.ext
        funext w
        ext occ : 1
        change PaperLib.WType.ChildOcc.transIso
            (G (Quotient.out (IterMultiset.ofWType w))
              (PaperLib.WType.ChildOcc.transIso occ (IterMultiset.outIso w).symm))
            (IterMultiset.outIso w) = G w occ
        rw [← hG (IterMultiset.outIso w)
            (PaperLib.WType.ChildOcc.transIso occ (IterMultiset.outIso w).symm),
          PaperLib.WType.ChildOcc.transIso_trans, PaperLib.WType.Iso.symm_trans,
          PaperLib.WType.ChildOcc.transIso_refl]
      right_inv := fun ⟨F, hF⟩ ↦ by
        apply Subtype.ext
        funext z
        ext occ : 1
        let qz : MultisetEq (IterMultiset.ofWType (Quotient.out z)) z :=
          IterMultiset.outIso (Quotient.out z)
        change ((F (IterMultiset.ofWType (Quotient.out z))) (occ.transEq qz.symm)).transEq qz =
          F z occ
        rw [← hF qz (occ.transEq qz.symm), MultisetMem.transEq_trans, MultisetEq.symm_trans,
          MultisetMem.transEq_refl] }

@[simp, grind =]
theorem multisetExtensionality_apply_coe {U : Type u} {T : U → Type v}
    {x y : IterMultiset U T} (p : MultisetEq x y) (z : IterMultiset U T) :
    (multisetExtensionality x y p).1 z = p.multisetMemEquiv z :=
  rfl

/-- For any `x : IterMultiset U T` and `y : IterSet U T`, `MultisetMem x y.val` (`x ∈_M π₀ y`) is a
mere proposition (`Subsingleton`). -/
instance instSubsingletonMultisetMemVal {U : Type u} {T : U → Type v}
    (x : IterMultiset U T) (y : IterSet U T) :
    Subsingleton (MultisetMem x y.val) :=
  ((PaperLib.WType.isExtensional_iff (Quotient.out y.val)).mp y.isIterSet_val).1 (Quotient.out x)

/-- `IterSet.MemType x y` (`x ∈_V y`) is a mere proposition for all `x, y : IterSet U T`. -/
instance instSubsingletonIterSetMemType {U : Type u} {T : U → Type v}
    (x y : IterSet U T) :
    Subsingleton (IterSet.MemType x y) :=
  instSubsingletonMultisetMemVal x.val y

/-- Equivalence between `PLift (x ∈ y)` and the `Type`-valued membership space `IterSet.MemType x y`
on `IterSet U T`. -/
noncomputable def pliftMemEquivMemType {U : Type u} {T : U → Type v} (x y : IterSet U T) :
    PLift (x ∈ y) ≃ IterSet.MemType x y where
  toFun h := (IterSet.mem_def.mp h.down).some
  invFun m := ⟨IterSet.mem_def.mpr ⟨m⟩⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- When `IsIterSet y` holds, every family `F : ∀ z, MultisetMem z x ≃ MultisetMem z y` is
automatically `MultisetEq`-natural. -/
theorem IsIterSet.isMultisetNatural {U : Type u} {T : U → Type v} {x y : IterMultiset U T}
    (hy : IsIterSet y) (F : ∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y) :
    IsMultisetNatural F := by
  intro z₁ z₂ q occ
  have hsub : Subsingleton (MultisetMem z₂ y) := instSubsingletonMultisetMemVal z₂ ⟨y, hy⟩
  exact @Subsingleton.elim _ hsub (F z₂ (occ.transEq q)) ((F z₁ occ).transEq q)

/-- **Unconstrained Multiset Extensionality into an Iterative Set:** when `IsIterSet y` holds,
`MultisetEq x y` is canonically equivalent to the unconstrained product
`∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y`. -/
noncomputable def multisetExtensionalityOfIsIterSet {U : Type u} {T : U → Type v}
    {x y : IterMultiset U T} (hy : IsIterSet y) :
    MultisetEq x y ≃ (∀ z : IterMultiset U T, MultisetMem z x ≃ MultisetMem z y) :=
  (multisetExtensionality x y).trans (Equiv.subtypeUnivEquiv hy.isMultisetNatural)

@[simp, grind =]
theorem multisetExtensionalityOfIsIterSet_apply {U : Type u} {T : U → Type v}
    {x y : IterMultiset U T} (hy : IsIterSet y) (p : MultisetEq x y) (z : IterMultiset U T) :
    multisetExtensionalityOfIsIterSet hy p z = p.multisetMemEquiv z :=
  rfl

/-- Between iterative sets, `MultisetEq x.val y.val` is a mere proposition (`Subsingleton`). -/
instance instSubsingletonMultisetEqVal {U : Type u} {T : U → Type v} (x y : IterSet U T) :
    Subsingleton (MultisetEq x.val y.val) :=
  PaperLib.WType.IsExtensional.subsingleton_iso x.isIterSet_val y.isIterSet_val

/-- Action on paths `ap π₀ : PLift (x = y) → MultisetEq x.val y.val` sending an identity of
iterative sets to the induced multiset equality of underlying multisets. -/
noncomputable def IterSet.apVal {U : Type u} {T : U → Type v} {x y : IterSet U T}
    (h : PLift (x = y)) : MultisetEq x.val y.val :=
  h.down ▸ MultisetEq.refl x.val

/-- Definitional unfolding of `IterSet.apVal`. -/
theorem IterSet.apVal_def {U : Type u} {T : U → Type v} {x y : IterSet U T}
    (h : PLift (x = y)) : IterSet.apVal h = (h.down ▸ MultisetEq.refl x.val) :=
  rfl

/-- `IterSet.apVal : PLift (x = y) → MultisetEq x.val y.val` is bijective for all
`x, y : IterSet U T`. -/
theorem IterSet.bijective_apVal {U : Type u} {T : U → Type v} (x y : IterSet U T) :
    Function.Bijective (@IterSet.apVal U T x y) :=
  ⟨fun h₁ h₂ _ ↦ Subsingleton.elim h₁ h₂,
    fun p ↦ ⟨⟨IterSet.val_inj.mp p.eq⟩, Subsingleton.elim _ p⟩⟩

/-- Equivalence `PLift (x = y) ≃ MultisetEq x.val y.val` induced by `IterSet.apVal`. -/
noncomputable def IterSet.apValEquiv {U : Type u} {T : U → Type v} (x y : IterSet U T) :
    PLift (x = y) ≃ MultisetEq x.val y.val where
  toFun := IterSet.apVal
  invFun p := ⟨IterSet.val_inj.mp p.eq⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp, grind =]
theorem IterSet.apValEquiv_apply {U : Type u} {T : U → Type v} (x y : IterSet U T)
    (h : PLift (x = y)) : IterSet.apValEquiv x y h = IterSet.apVal h :=
  rfl

/-- Coextensiveness of `x, y : IterSet U T` over `z : IterSet U T` is equivalent to
coextensiveness of `x.val, y.val` over all multisets `z : IterMultiset U T`. -/
def forallMemIterSetIffEquiv {U : Type u} {T : U → Type v} (x y : IterSet U T) :
    (∀ z : IterSet U T, PLift (z ∈ x ↔ z ∈ y)) ≃
      (∀ z : IterMultiset U T,
        PLift (Nonempty (MultisetMem z x.val) ↔ Nonempty (MultisetMem z y.val))) where
  toFun H z :=
    ⟨⟨fun ⟨mx⟩ ↦
        let hz : IsIterSet z := x.isIterSet_val.of_multisetMem mx
        IterSet.mem_def.mp (((H ⟨z, hz⟩).down).mp (IterSet.mem_def.mpr ⟨mx⟩)),
      fun ⟨my⟩ ↦
        let hz : IsIterSet z := y.isIterSet_val.of_multisetMem my
        IterSet.mem_def.mp (((H ⟨z, hz⟩).down).mpr (IterSet.mem_def.mpr ⟨my⟩))⟩⟩
  invFun K z := ⟨IterSet.mem_def.trans ((K z.val).down.trans IterSet.mem_def.symm)⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Equivalence identifying families of `IterSet.MemType` equivalences over `z : IterSet U T` with
families of `MultisetMem` equivalences over `z : IterMultiset U T`. -/
def forallMemTypeEquiv {U : Type u} {T : U → Type v} (x y : IterSet U T) :
    (∀ z : IterSet U T, IterSet.MemType z x ≃ IterSet.MemType z y) ≃
      (∀ z : IterMultiset U T, MultisetMem z x.val ≃ MultisetMem z y.val) where
  toFun H z :=
    { toFun := fun mx ↦ H ⟨z, x.isIterSet_val.of_multisetMem mx⟩ mx
      invFun := fun my ↦ (H ⟨z, y.isIterSet_val.of_multisetMem my⟩).symm my
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  invFun K z := K z.val
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- **Set Extensionality for `IterSet U T`:** two iterative sets with the same elements are
equal. -/
@[ext]
theorem IterSet.ext {U : Type u} {T : U → Type v} {x y : IterSet U T}
    (h : ∀ z : IterSet U T, z ∈ x ↔ z ∈ y) : x = y := by
  have hM := forallMemIterSetIffEquiv x y (fun z ↦ ⟨h z⟩)
  let F : ∀ z : IterMultiset U T, MultisetMem z x.val ≃ MultisetMem z y.val := fun z ↦
    { toFun := fun mx ↦ (((hM z).down).mp ⟨mx⟩).some
      invFun := fun my ↦ (((hM z).down).mpr ⟨my⟩).some
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  exact ((IterSet.apValEquiv x y).symm
    ((multisetExtensionalityOfIsIterSet y.isIterSet_val).symm F)).down

/-- `(IterSet U T, ∈)` satisfies `IsExtensionalMem`. -/
theorem isExtensionalMem_iterSet {U : Type u} {T : U → Type v} :
    IsExtensionalMem (IterSet U T) :=
  isExtensionalMem_iff.mpr fun _ _ h ↦ IterSet.ext h

/-- Back-and-forth equality criterion for two `IterSet.sup` sets. -/
theorem IterSet.sup_eq_sup_iff {U : Type u} {T : U → Type v}
    (a b : U) (f : T a ↪ IterSet U T) (g : T b ↪ IterSet U T) :
    IterSet.sup a f = IterSet.sup b g ↔
      (∀ i : T a, ∃ j : T b, f i = g j) ∧ (∀ j : T b, ∃ i : T a, f i = g j) := by
  rw [IterSet.ext_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨j, hj⟩ := IterSet.mem_sup_iff.mp ((h (f i)).mp (IterSet.mem_sup_self a f i))
      exact ⟨j, hj.symm⟩
    · exact IterSet.mem_sup_iff.mp ((h (g j)).mpr (IterSet.mem_sup_self b g j))
  · rintro ⟨h₁, h₂⟩ z
    simp only [IterSet.mem_sup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h₁ i
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      exact h₂ j

/-- `IterSet U T` is locally `(U, T)`-small over any Tarski universe `(U, T)`, proved by
well-founded membership induction using `IterSet.sup_eq_sup_iff` and universe closure of
`IsEssentiallySmall`. -/
theorem isLocallySmall_iterSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T] :
    IsLocallySmall U T (IterSet U T) := by
  rw [isLocallySmall_iff]
  intro x
  refine IterSet.wellFounded_mem.induction
    (C := fun x ↦ ∀ y : IterSet U T, IsEssentiallySmall U T (PLift (x = y))) x fun x ih y ↦ ?_
  have hij : ∀ (i : T x.indexCode) (j : T y.indexCode),
      IsEssentiallySmall U T (PLift (x.elemEmb i = y.elemEmb j)) :=
    fun i j ↦ ih (x.elemEmb i) ((IterSet.mem_iff_exists_elemEmb _ x).mpr ⟨i, rfl⟩) (y.elemEmb j)
  have hji : ∀ (j : T y.indexCode) (i : T x.indexCode),
      IsEssentiallySmall U T (PLift (x.elemEmb i = y.elemEmb j)) :=
    fun j i ↦ hij i j
  have hSmall :
      IsEssentiallySmall U T
        ((∀ i : T x.indexCode,
            MereExists (fun j : T y.indexCode ↦ PLift (x.elemEmb i = y.elemEmb j))) ×
          (∀ j : T y.indexCode,
            MereExists (fun i : T x.indexCode ↦ PLift (x.elemEmb i = y.elemEmb j)))) :=
    ((isEssentiallySmall_decode x.indexCode).pi fun i ↦
      (isEssentiallySmall_decode y.indexCode).mereExists (hij i)).prod
      ((isEssentiallySmall_decode y.indexCode).pi fun j ↦
        (isEssentiallySmall_decode x.indexCode).mereExists (hji j))
  have hiff :
      Nonempty
          ((∀ i : T x.indexCode,
              MereExists (fun j : T y.indexCode ↦ PLift (x.elemEmb i = y.elemEmb j))) ×
            (∀ j : T y.indexCode,
              MereExists (fun i : T x.indexCode ↦ PLift (x.elemEmb i = y.elemEmb j)))) ↔
        x = y := by
    rw [nonempty_prod, Classical.nonempty_pi, Classical.nonempty_pi]
    simp only [MereExists.nonempty_iff, nonempty_plift, nonempty_prop]
    conv_rhs => rw [← x.sup_indexCode_elemEmb, ← y.sup_indexCode_elemEmb]
    exact (IterSet.sup_eq_sup_iff x.indexCode y.indexCode x.elemEmb y.elemEmb).symm
  exact hSmall.of_equiv
    { toFun := fun p ↦ ⟨hiff.mp ⟨p⟩⟩
      invFun := fun h ↦ (hiff.mpr h.down).some
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Kernel equivalence relation `f i = f j` on `T a` used in quotient-image factorization. -/
def imageKernelSetoid {U : Type u} {T : U → Type v}
    (a : U) (f : T a → IterSet U T) : Setoid (T a) where
  r i j := f i = f j
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- Embedding of the `U`-decoded quotient of `T a` by `imageKernelSetoid a f` into `IterSet U T`. -/
def imageQuotEmbedding {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) (f : T a → IterSet U T) :
    T (IsTypeUniverse.quotCode (T := T) a (imageKernelSetoid a f)) ↪ IterSet U T :=
  (IsTypeUniverse.quotEquiv (T := T) a (imageKernelSetoid a f)).toEmbedding.trans
    { toFun := Quotient.lift f (fun _ _ h ↦ h)
      inj' := Quotient.ind₂ fun _ _ h ↦ Quotient.sound h }

/-- The iterative set `imageSet a f` collecting the image of a `U`-indexed map
`f : T a → IterSet U T`, constructed via quotient factorization in `U` and `IterSet.sup`. -/
noncomputable def imageSet {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) (f : T a → IterSet U T) : IterSet U T :=
  IterSet.sup (IsTypeUniverse.quotCode (T := T) a (imageKernelSetoid a f))
    (imageQuotEmbedding a f)

/-- Definitional unfolding of `imageSet`. -/
theorem imageSet_def {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) (f : T a → IterSet U T) :
    imageSet a f =
      IterSet.sup (IsTypeUniverse.quotCode (T := T) a (imageKernelSetoid a f))
        (imageQuotEmbedding a f) :=
  rfl

/-- Every value `f i` belongs to `imageSet a f`. -/
theorem mem_imageSet_self {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    (a : U) (f : T a → IterSet U T) (i : T a) :
    f i ∈ imageSet a f := by
  let s := imageKernelSetoid a f
  let e := IsTypeUniverse.quotEquiv (T := T) a s
  refine IterSet.mem_sup_iff.mpr ⟨e.symm (Quotient.mk s i), ?_⟩
  change Quotient.lift f (fun _ _ h ↦ h) (e (e.symm (Quotient.mk s i))) = f i
  rw [e.apply_symm_apply]
  rfl

@[simp, grind =]
theorem mem_imageSet_iff {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a : U} {f : T a → IterSet U T} {z : IterSet U T} :
    z ∈ imageSet a f ↔ ∃ i : T a, f i = z := by
  constructor
  · intro hz
    obtain ⟨j, rfl⟩ := IterSet.mem_sup_iff.mp hz
    let s := imageKernelSetoid a f
    exact Quotient.inductionOn
      (motive := fun q ↦ ∃ i : T a, f i = Quotient.lift f (fun _ _ h ↦ h) q)
      (IsTypeUniverse.quotEquiv (T := T) a s j) fun i ↦ ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact mem_imageSet_self a f i

/-- Dependent elimination from membership in `imageSet a f` into any `Sort w`-valued family of
mere propositions `P : IterSet U T → Sort w` (including `Type`-valued mere propositions such as
`tauInterp`). -/
noncomputable def imageSetElim {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a : U} {f : T a → IterSet U T} {P : IterSet U T → Sort w} [hP : ∀ z, Subsingleton (P z)]
    (h : ∀ i : T a, P (f i)) (z : IterSet U T) (hz : z ∈ imageSet a f) : P z :=
  let m : MereExists (fun i : T a ↦ PLift (f i = z)) :=
    MereExists.ofExists <|
      let ⟨i, hi⟩ := mem_imageSet_iff.mp hz
      ⟨i, ⟨⟨hi⟩⟩⟩
  @MereExists.elim (T a) (fun i ↦ PLift (f i = z)) (fun _ ↦ P z) (fun _ ↦ hP z)
    (fun i hi ↦ hi.down ▸ h i) m

/-- Computation rule for `imageSetElim` at a generator `f i`. -/
theorem imageSetElim_self {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a : U} {f : T a → IterSet U T} {P : IterSet U T → Sort w} [∀ z, Subsingleton (P z)]
    (h : ∀ i : T a, P (f i)) (i : T a) :
    imageSetElim h (f i) (mem_imageSet_self a f i) = h i :=
  Subsingleton.elim _ _

/-- Induction over elements `z ∈ imageSet a f` for any `Prop`-valued predicate
`P : IterSet U T → Prop`. -/
theorem imageSet_ind {U : Type u} {T : U → Type v} [IsTypeUniverse U T]
    {a : U} {f : T a → IterSet U T} {P : IterSet U T → Prop}
    (h : ∀ i : T a, P (f i)) (z : IterSet U T) (hz : z ∈ imageSet a f) : P z :=
  imageSetElim h z hz

end Papers.arxiv_1612_05468

end
