module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1603_03068.NonstandardNumbers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ultraproduct Additive Groups, Nonstandard Finite Sets, and Pair Counting

Ultraproducts of additive abelian groups (`UltraAddGroup`), internal finite subsets (`UltraFinset`),
nonstandard cardinality (`card`, `rcard`), Minkowski sumsets and iterated sumsets (`iterSumset`),
and internal pair-counting bounds (`pairCount`) from Section 2 of Terence Tao and Van Vu,
*Sum-avoiding sets in groups* (`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.UltraAddGroup`: ultraproduct of additive abelian groups.
* `Papers.arxiv_1603_03068.UltraFinset`: internal (nonstandard) finite subsets with `SetLike`,
  lattice operations, translations, Minkowski sums, and `iterSumset`.
* `Papers.arxiv_1603_03068.UltraFinset.pairCount`: nonstandard pair count
  `|{(a₁, a₂) ∈ A₁ × A₂ : a₁ + a₂ ∈ S}|` and its fiber and target upper bounds.

## Source correspondence

* `taovu2016.tex` (`arXiv:1603.03068`), Section 2
  (lines 313–338): nonstandard additive groups, nonstandard finite sets, nonstandard cardinality,
  Minkowski sums, `l`-fold iterated sumsets, and pair-counting identities.

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

open Filter
open scoped Pointwise

universe u

/-! ### Nonstandard Additive Groups and Internal Finite Subsets -/

/-- Ultraproduct of a sequence of types `G : ℕ → Type u` along an ultrafilter `α`. -/
def UltraAddGroup (α : Ultrafilter ℕ) (G : ℕ → Type u) : Type u :=
  Quotient ((α : Filter ℕ).productSetoid G)

namespace UltraAddGroup

section Basic

variable {α : Ultrafilter ℕ} {G : ℕ → Type u}

/-- Canonical quotient projection from sequences `(n : ℕ) → G n` to `UltraAddGroup α G`. -/
def mk (x : ∀ n : ℕ, G n) : UltraAddGroup α G :=
  Quotient.mk ((α : Filter ℕ).productSetoid G) x

/-- Choice of a representative sequence for an element of `UltraAddGroup α G`. -/
noncomputable def rep (x : UltraAddGroup α G) : ∀ n : ℕ, G n :=
  Quotient.out x

@[simp]
theorem mk_rep (x : UltraAddGroup α G) : mk x.rep = x :=
  Quotient.out_eq x

@[simp]
theorem mk_eq_mk_iff {x y : ∀ n : ℕ, G n} :
    (mk x : UltraAddGroup α G) = mk y ↔ ∀ᶠ n in (α : Filter ℕ), x n = y n :=
  Quotient.eq (r := (α : Filter ℕ).productSetoid G)

theorem mk_surjective : Function.Surjective (mk (α := α) (G := G)) :=
  Quotient.mk_surjective

@[elab_as_elim]
theorem ind {p : UltraAddGroup α G → Prop} (h : ∀ x : ∀ n, G n, p (mk x))
    (g : UltraAddGroup α G) : p g :=
  Quotient.ind h g

@[elab_as_elim]
theorem ind₂ {p : UltraAddGroup α G → UltraAddGroup α G → Prop}
    (h : ∀ x y : ∀ n, G n, p (mk x) (mk y)) (g₁ g₂ : UltraAddGroup α G) : p g₁ g₂ :=
  Quotient.inductionOn₂' g₁ g₂ h

@[elab_as_elim]
theorem ind₃ {p : UltraAddGroup α G → UltraAddGroup α G → UltraAddGroup α G → Prop}
    (h : ∀ x y z : ∀ n, G n, p (mk x) (mk y) (mk z))
    (g₁ g₂ g₃ : UltraAddGroup α G) : p g₁ g₂ g₃ :=
  Quotient.inductionOn₃' g₁ g₂ g₃ h

end Basic

section GroupInst

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Pointwise abelian group structure on the ultraproduct `UltraAddGroup α G`. -/
instance instAddCommGroup : AddCommGroup (UltraAddGroup α G) where
  add := Quotient.lift₂ (fun x y ↦ mk fun n ↦ x n + y n) fun _ _ _ _ h1 h2 ↦
    mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨ha, hb⟩ ↦ by rw [ha, hb]
  zero := mk fun _ ↦ 0
  neg := Quotient.lift (fun x ↦ mk fun n ↦ -x n) fun _ _ h ↦
    mk_eq_mk_iff.mpr <| h.mono fun _ hn ↦ by rw [hn]
  sub := Quotient.lift₂ (fun x y ↦ mk fun n ↦ x n - y n) fun _ _ _ _ h1 h2 ↦
    mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨ha, hb⟩ ↦ by rw [ha, hb]
  nsmul k := Quotient.lift (fun x ↦ mk fun n ↦ k • x n) fun _ _ h ↦
    mk_eq_mk_iff.mpr <| h.mono fun _ hn ↦ by rw [hn]
  zsmul k := Quotient.lift (fun x ↦ mk fun n ↦ k • x n) fun _ _ h ↦
    mk_eq_mk_iff.mpr <| h.mono fun _ hn ↦ by rw [hn]
  add_assoc a b c := ind₃ (fun x y z ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ add_assoc (x n) (y n) (z n)) a b c
  zero_add a := ind (fun x ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ zero_add (x n)) a
  add_zero a := ind (fun x ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ add_zero (x n)) a
  add_comm a b := ind₂ (fun x y ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ add_comm (x n) (y n)) a b
  neg_add_cancel a := ind (fun x ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ neg_add_cancel (x n)) a
  sub_eq_add_neg a b := ind₂ (fun x y ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ sub_eq_add_neg (x n) (y n)) a b
  nsmul_zero a := ind (fun x ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ zero_nsmul (x n)) a
  nsmul_succ k a := ind (fun x ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ succ_nsmul (x n) k) a
  zsmul_zero' a := ind (fun x ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ zero_zsmul (x n)) a
  zsmul_succ' k a := ind (fun x ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ SubNegMonoid.zsmul_succ' k (x n)) a
  zsmul_neg' k a := ind (fun x ↦ mk_eq_mk_iff.mpr <|
    Filter.Eventually.of_forall fun n ↦ SubNegMonoid.zsmul_neg' k (x n)) a

@[simp] theorem mk_zero : (mk fun n ↦ (0 : G n) : UltraAddGroup α G) = 0 := rfl
@[simp] theorem mk_add (x y : ∀ n, G n) :
    (mk x : UltraAddGroup α G) + mk y = mk fun n ↦ x n + y n := rfl
@[simp] theorem mk_neg (x : ∀ n, G n) :
    -(mk x : UltraAddGroup α G) = mk fun n ↦ -x n := rfl
@[simp] theorem mk_sub (x y : ∀ n, G n) :
    (mk x : UltraAddGroup α G) - mk y = mk fun n ↦ x n - y n := rfl
@[simp] theorem mk_nsmul (k : ℕ) (x : ∀ n, G n) :
    k • (mk x : UltraAddGroup α G) = mk fun n ↦ k • x n := rfl
@[simp] theorem mk_zsmul (k : ℤ) (x : ∀ n, G n) :
    k • (mk x : UltraAddGroup α G) = mk fun n ↦ k • x n := rfl

end GroupInst

end UltraAddGroup

/-- Ultraproduct of finite subsets `(n : ℕ) → Finset (G n)` modulo agreement `α`-everywhere. -/
def UltraFinset (α : Ultrafilter ℕ) (G : ℕ → Type u) : Type u :=
  Quotient ((α : Filter ℕ).productSetoid fun n ↦ Finset (G n))

namespace UltraFinset

section Core

variable {α : Ultrafilter ℕ} {G : ℕ → Type u}

/-- Canonical quotient projection from sequences `(n : ℕ) → Finset (G n)` to `UltraFinset`. -/
def mk (A : ∀ n : ℕ, Finset (G n)) : UltraFinset α G :=
  Quotient.mk ((α : Filter ℕ).productSetoid fun n ↦ Finset (G n)) A

/-- Choice of a representative sequence of finsets for an `UltraFinset`. -/
noncomputable def rep (A : UltraFinset α G) : ∀ n : ℕ, Finset (G n) :=
  Quotient.out A

@[simp]
theorem mk_rep (A : UltraFinset α G) : mk A.rep = A :=
  Quotient.out_eq A

@[simp]
theorem mk_eq_mk_iff {A B : ∀ n : ℕ, Finset (G n)} :
    (mk A : UltraFinset α G) = mk B ↔ ∀ᶠ n in (α : Filter ℕ), A n = B n :=
  Quotient.eq (r := (α : Filter ℕ).productSetoid fun n ↦ Finset (G n))

@[elab_as_elim]
theorem ind {p : UltraFinset α G → Prop} (h : ∀ A : ∀ n, Finset (G n), p (mk A))
    (S : UltraFinset α G) : p S :=
  Quotient.ind h S

@[elab_as_elim]
theorem ind₂ {p : UltraFinset α G → UltraFinset α G → Prop}
    (h : ∀ A B : ∀ n, Finset (G n), p (mk A) (mk B)) (S₁ S₂ : UltraFinset α G) : p S₁ S₂ :=
  Quotient.inductionOn₂' S₁ S₂ h

@[elab_as_elim]
theorem ind₃ {p : UltraFinset α G → UltraFinset α G → UltraFinset α G → Prop}
    (h : ∀ A B C : ∀ n, Finset (G n), p (mk A) (mk B) (mk C))
    (S₁ S₂ S₃ : UltraFinset α G) : p S₁ S₂ S₃ :=
  Quotient.inductionOn₃' S₁ S₂ S₃ h

/-- Internal membership relation `x ∈ A` for `x : UltraAddGroup α G` and `A : UltraFinset α G`. -/
def memAux (x : UltraAddGroup α G) (A : UltraFinset α G) : Prop :=
  Quotient.lift₂ (fun (x_seq : ∀ n, G n) (A_seq : ∀ n, Finset (G n)) ↦
      ∀ᶠ n in (α : Filter ℕ), x_seq n ∈ A_seq n)
    (fun _ _ _ _ hx hA ↦ propext ⟨
      fun hm ↦ (hx.and (hA.and hm)).mono fun _ ⟨h1, h2, h3⟩ ↦ h1 ▸ h2 ▸ h3,
      fun hm ↦ (hx.and (hA.and hm)).mono fun _ ⟨h1, h2, h3⟩ ↦ h1.symm ▸ h2.symm ▸ h3⟩)
    x A

private lemma memAux_mk (x : ∀ n, G n) (A : ∀ n, Finset (G n)) :
    memAux (UltraAddGroup.mk x) (mk A : UltraFinset α G) ↔
      ∀ᶠ n in (α : Filter ℕ), x n ∈ A n :=
  Iff.rfl

/-- Empty internal finite subset. -/
instance instEmptyCollection : EmptyCollection (UltraFinset α G) :=
  ⟨mk fun _ ↦ ∅⟩

/-- Singleton internal finite subset. -/
instance instSingleton : Singleton (UltraAddGroup α G) (UltraFinset α G) :=
  ⟨Quotient.lift (fun x ↦ mk fun n ↦ {x n}) fun _ _ h ↦
    mk_eq_mk_iff.mpr <| h.mono fun _ hn ↦ by rw [hn]⟩

/-- Internal union of two `UltraFinset`s. -/
noncomputable instance instUnion : Union (UltraFinset α G) where
  union := Quotient.lift₂ (fun A B ↦ mk fun n ↦ by classical exact A n ∪ B n)
    fun _ _ _ _ h1 h2 ↦ mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨ha, hb⟩ ↦ by rw [ha, hb]

/-- Internal intersection of two `UltraFinset`s. -/
noncomputable instance instInter : Inter (UltraFinset α G) where
  inter := Quotient.lift₂ (fun A B ↦ mk fun n ↦ by classical exact A n ∩ B n)
    fun _ _ _ _ h1 h2 ↦ mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨ha, hb⟩ ↦ by rw [ha, hb]

/-- Internal set difference of two `UltraFinset`s. -/
noncomputable instance instSDiff : SDiff (UltraFinset α G) where
  sdiff := Quotient.lift₂ (fun A B ↦ mk fun n ↦ by classical exact A n \ B n)
    fun _ _ _ _ h1 h2 ↦ mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨ha, hb⟩ ↦ by rw [ha, hb]

/-- Inclusion order on `UltraFinset α G`. -/
instance instLE : LE (UltraFinset α G) where
  le := Quotient.lift₂ (fun A B ↦ ∀ᶠ n in (α : Filter ℕ), A n ⊆ B n)
    fun _ _ _ _ h1 h2 ↦ propext ⟨
      fun hsub ↦ (h1.and (h2.and hsub)).mono fun _ ⟨ha, hb, hs⟩ ↦ ha ▸ hb ▸ hs,
      fun hsub ↦ (h1.and (h2.and hsub)).mono fun _ ⟨ha, hb, hs⟩ ↦ ha.symm ▸ hb.symm ▸ hs⟩

/-- Partial order and lattice structure on `UltraFinset α G`. -/
noncomputable instance instLattice : Lattice (UltraFinset α G) where
  le_refl A := ind (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Finset.Subset.rfl) A
  le_trans A B C := ind₃ (fun _ _ _ h1 h2 ↦ (h1.and h2).mono fun _ ⟨a, b⟩ ↦ a.trans b) A B C
  le_antisymm A B := ind₂ (fun _ _ h1 h2 ↦
    mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨a, b⟩ ↦ Finset.Subset.antisymm a b) A B
  sup := (· ∪ ·)
  le_sup_left A B := ind₂ (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
    classical exact Finset.subset_union_left) A B
  le_sup_right A B := ind₂ (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
    classical exact Finset.subset_union_right) A B
  sup_le A B C := ind₃ (fun _ _ _ h1 h2 ↦ (h1.and h2).mono fun _ ⟨a, b⟩ ↦ by
    classical exact Finset.union_subset a b) A B C
  inf := (· ∩ ·)
  inf_le_left A B := ind₂ (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
    classical exact Finset.inter_subset_left) A B
  inf_le_right A B := ind₂ (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
    classical exact Finset.inter_subset_right) A B
  le_inf A B C := ind₃ (fun _ _ _ h1 h2 ↦ (h1.and h2).mono fun _ ⟨a, b⟩ ↦ by
    classical exact Finset.subset_inter a b) A B C

instance instOrderBot : OrderBot (UltraFinset α G) where
  bot := ∅
  bot_le A := ind (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Finset.empty_subset _) A

@[simp] theorem bot_eq_empty : (⊥ : UltraFinset α G) = ∅ := rfl
@[simp] theorem sup_eq_union (A B : UltraFinset α G) : A ⊔ B = A ∪ B := rfl
@[simp] theorem inf_eq_inter (A B : UltraFinset α G) : A ⊓ B = A ∩ B := rfl
@[simp] theorem mk_empty : (mk fun _ ↦ (∅ : Finset (G _)) : UltraFinset α G) = ∅ := rfl
@[simp] theorem mk_singleton (x : ∀ n, G n) :
    (mk fun n ↦ ({x n} : Finset (G n)) : UltraFinset α G) = {UltraAddGroup.mk x} := rfl
@[simp] theorem mk_union (A B : ∀ n, Finset (G n)) :
    (mk A : UltraFinset α G) ∪ mk B = mk fun n ↦ by classical exact A n ∪ B n := rfl
@[simp] theorem mk_inter (A B : ∀ n, Finset (G n)) :
    (mk A : UltraFinset α G) ∩ mk B = mk fun n ↦ by classical exact A n ∩ B n := rfl
@[simp] theorem mk_sdiff (A B : ∀ n, Finset (G n)) :
    (mk A : UltraFinset α G) \ mk B = mk fun n ↦ by classical exact A n \ B n := rfl

theorem le_mk_iff {A B : ∀ n, Finset (G n)} :
    (mk A : UltraFinset α G) ≤ mk B ↔ ∀ᶠ n in (α : Filter ℕ), A n ⊆ B n := Iff.rfl

/-- Nonstandard cardinality `|A| ∈ *ℕ` of an internal finite subset. -/
def card (A : UltraFinset α G) : UltraNat α :=
  Quotient.lift (fun A_seq ↦ ((fun n ↦ (A_seq n).card) : UltraNat α))
    (fun _ _ (h : ∀ᶠ n in (α : Filter ℕ), _ = _) ↦ Filter.Germ.coe_eq.2 <| h.mono fun _ hn ↦ by
      rw [hn])
    A

/-- Nonstandard cardinality `|A| ∈ *ℝ` of an internal finite subset. -/
noncomputable def rcard (A : UltraFinset α G) : UltraReal α :=
  UltraNat.toUltraReal A.card

@[simp]
theorem card_mk (A : ∀ n, Finset (G n)) :
    (mk A : UltraFinset α G).card = ((fun n ↦ (A n).card) : UltraNat α) := rfl

theorem rcard_def (A : UltraFinset α G) : A.rcard = UltraNat.toUltraReal A.card := rfl

@[simp]
theorem rcard_nonneg (A : UltraFinset α G) : 0 ≤ A.rcard :=
  UltraNat.toUltraReal_nonneg A.card

@[simp]
theorem abs_rcard (A : UltraFinset α G) : |A.rcard| = A.rcard :=
  abs_of_nonneg (rcard_nonneg A)

@[simp]
theorem card_empty : (∅ : UltraFinset α G).card = 0 :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ Finset.card_empty

@[simp]
theorem rcard_empty : (∅ : UltraFinset α G).rcard = 0 := by
  rw [rcard_def, card_empty, UltraNat.toUltraReal_zero]

@[simp]
theorem card_singleton (x : UltraAddGroup α G) : ({x} : UltraFinset α G).card = 1 :=
  UltraAddGroup.ind (fun _ ↦ Filter.Germ.coe_eq.2 <|
    Filter.Eventually.of_forall fun _ ↦ Finset.card_singleton _) x

@[simp]
theorem rcard_singleton (x : UltraAddGroup α G) : ({x} : UltraFinset α G).rcard = 1 := by
  rw [rcard_def, card_singleton, UltraNat.toUltraReal_one]

theorem card_mono {A B : UltraFinset α G} (h : A ≤ B) : A.card ≤ B.card :=
  ind₂ (fun _ _ hsub ↦ Filter.Germ.coe_le.2 <| hsub.mono fun _ hn ↦ Finset.card_le_card hn) A B h

theorem rcard_mono {A B : UltraFinset α G} (h : A ≤ B) : A.rcard ≤ B.rcard :=
  UltraNat.toUltraReal_le_iff.mpr (card_mono h)

theorem card_union_le (A B : UltraFinset α G) : (A ∪ B).card ≤ A.card + B.card :=
  ind₂ (fun _ _ ↦ Filter.Germ.coe_le.2 <| Filter.Eventually.of_forall fun _ ↦ by
    classical exact Finset.card_union_le _ _) A B

theorem rcard_union_le (A B : UltraFinset α G) : (A ∪ B).rcard ≤ A.rcard + B.rcard := by
  rw [rcard_def, rcard_def, rcard_def, ← UltraNat.toUltraReal_add, UltraNat.toUltraReal_le_iff]
  exact card_union_le A B

theorem card_union_of_disjoint {A B : UltraFinset α G} (h : Disjoint A B) :
    (A ∪ B).card = A.card + B.card := by
  classical
  induction A using ind with | _ A => ?_
  induction B using ind with | _ B => ?_
  have hdis : ∀ᶠ n in (α : Filter ℕ), A n ∩ B n = ∅ := by
    have hle : (mk A : UltraFinset α G) ∩ mk B ≤ ∅ := by
      have h1 : (mk A : UltraFinset α G) ∩ mk B ≤ mk A := by rw [← inf_eq_inter]; exact inf_le_left
      have h2 : (mk A : UltraFinset α G) ∩ mk B ≤ mk B := by rw [← inf_eq_inter]; exact inf_le_right
      exact (h h1 h2).trans bot_le
    rw [mk_inter, ← mk_empty, le_mk_iff] at hle
    exact hle.mono fun _ hn ↦ Finset.subset_empty.mp hn
  exact Filter.Germ.coe_eq.2 <| hdis.mono fun n hn ↦ by
    have hdisj : Disjoint (A n) (B n) := Finset.disjoint_iff_inter_eq_empty.mpr hn
    exact Finset.card_union_of_disjoint hdisj

theorem rcard_union_of_disjoint {A B : UltraFinset α G} (h : Disjoint A B) :
    (A ∪ B).rcard = A.rcard + B.rcard := by
  rw [rcard_def, rcard_def, rcard_def, ← UltraNat.toUltraReal_add, UltraNat.toUltraReal_inj]
  exact card_union_of_disjoint h

theorem card_finset_sup_le {ι : Type*} (s : Finset ι) (F : ι → UltraFinset α G) :
    (s.sup F).card ≤ ∑ i ∈ s, (F i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, sup_eq_union, Finset.sum_insert ha]
    exact (card_union_le _ _).trans (add_le_add (le_refl (F a).card) ih)

theorem rcard_finset_sup_le {ι : Type*} (s : Finset ι) (F : ι → UltraFinset α G) :
    (s.sup F).rcard ≤ ∑ i ∈ s, (F i).rcard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, sup_eq_union, Finset.sum_insert ha]
    exact (rcard_union_le _ _).trans (add_le_add (le_refl (F a).rcard) ih)

theorem card_le_card_sdiff_add (A B : UltraFinset α G) : A.card ≤ (A \ B).card + B.card :=
  ind₂ (fun A B ↦ Filter.Germ.coe_le.2 <| Filter.Eventually.of_forall fun n ↦ by
    classical
    calc (A n).card ≤ ((A n \ B n) ∪ B n).card := Finset.card_le_card (by
          intro x hx; by_cases h : x ∈ B n <;> simp [hx, h])
      _ ≤ (A n \ B n).card + (B n).card := Finset.card_union_le _ _) A B

theorem rcard_le_rcard_sdiff_add (A B : UltraFinset α G) :
    A.rcard ≤ (A \ B).rcard + B.rcard := by
  rw [rcard_def, rcard_def, rcard_def, ← UltraNat.toUltraReal_add, UltraNat.toUltraReal_le_iff]
  exact card_le_card_sdiff_add A B

theorem ne_empty_mk_iff {A : ∀ n, Finset (G n)} :
    (mk A : UltraFinset α G) ≠ ∅ ↔ ∀ᶠ n in (α : Filter ℕ), (A n).Nonempty := by
  rw [ne_eq, ← mk_empty, mk_eq_mk_iff]
  have heq : (¬ ∀ᶠ n in (α : Filter ℕ), A n = ∅) ↔ ∀ᶠ n in (α : Filter ℕ), (A n).Nonempty := by
    rw [← Ultrafilter.eventually_not]
    simp only [Finset.nonempty_iff_ne_empty]
  exact heq

theorem card_pos_iff_ne_empty {A : UltraFinset α G} : 0 < A.card ↔ A ≠ ∅ := by
  rw [UltraNat.pos_iff_ne_zero]
  refine ind (fun A ↦ ?_) A
  rw [ne_empty_mk_iff, card_mk]
  have h0 : (0 : UltraNat α) = ((fun _ ↦ 0 : ℕ → ℕ) : UltraNat α) := rfl
  rw [ne_eq, h0, Filter.Germ.coe_eq]
  have heq :
      (¬ ∀ᶠ n in (α : Filter ℕ), (A n).card = 0) ↔
        ∀ᶠ n in (α : Filter ℕ), (A n).Nonempty := by
    rw [← Ultrafilter.eventually_not]
    simp only [Finset.card_ne_zero]
  exact heq

theorem rcard_pos_iff_ne_empty {A : UltraFinset α G} : 0 < A.rcard ↔ A ≠ ∅ := by
  rw [rcard_def, UltraNat.toUltraReal_pos_iff, card_pos_iff_ne_empty]

theorem card_eq_zero_iff {A : UltraFinset α G} : A.card = 0 ↔ A = ∅ := by
  have h := not_congr (card_pos_iff_ne_empty (A := A))
  simpa [UltraNat.pos_iff_ne_zero] using h

theorem rcard_eq_zero_iff {A : UltraFinset α G} : A.rcard = 0 ↔ A = ∅ := by
  rw [rcard_def, ← UltraNat.toUltraReal_zero, UltraNat.toUltraReal_inj, card_eq_zero_iff]

lemma memAux_injective [∀ n, Nonempty (G n)] {A B : UltraFinset α G}
    (h : ∀ x : UltraAddGroup α G, memAux x A ↔ memAux x B) : A = B := by
  classical
  induction A using ind with | _ A => ?_
  induction B using ind with | _ B => ?_
  by_contra hne
  rw [mk_eq_mk_iff, ← Ultrafilter.eventually_not] at hne
  have hsplit : ∀ᶠ n in (α : Filter ℕ), (A n \ B n).Nonempty ∨ (B n \ A n).Nonempty :=
    hne.mono fun n hn ↦ by
      by_contra hboth
      rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty,
        Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hboth
      exact hn (Finset.Subset.antisymm hboth.1 hboth.2)
  rcases Ultrafilter.eventually_or.mp hsplit with hAB | hBA
  · let x_seq : ∀ n, G n := fun n ↦
      if hn : (A n \ B n).Nonempty then hn.choose else Classical.arbitrary (G n)
    have hxA : memAux (UltraAddGroup.mk x_seq) (mk A : UltraFinset α G) := by
      rw [memAux_mk]
      exact hAB.mono fun n hn ↦ (Finset.mem_sdiff.mp (by simpa [x_seq, dite_eq_left hn] using
        hn.choose_spec)).1
    have hxB : memAux (UltraAddGroup.mk x_seq) (mk B : UltraFinset α G) := (h _).mp hxA
    rw [memAux_mk] at hxB
    have hbot : ∀ᶠ n in (α : Filter ℕ), False :=
      (hAB.and hxB).mono fun n ⟨hn, hm⟩ ↦
        (Finset.mem_sdiff.mp (by simpa [x_seq, dite_eq_left hn] using hn.choose_spec)).2 hm
    exact hbot.exists.elim fun _ hf ↦ hf
  · let x_seq : ∀ n, G n := fun n ↦
      if hn : (B n \ A n).Nonempty then hn.choose else Classical.arbitrary (G n)
    have hxB : memAux (UltraAddGroup.mk x_seq) (mk B : UltraFinset α G) := by
      rw [memAux_mk]
      exact hBA.mono fun n hn ↦ (Finset.mem_sdiff.mp (by simpa [x_seq, dite_eq_left hn] using
        hn.choose_spec)).1
    have hxA : memAux (UltraAddGroup.mk x_seq) (mk A : UltraFinset α G) := (h _).mpr hxB
    rw [memAux_mk] at hxA
    have hbot : ∀ᶠ n in (α : Filter ℕ), False :=
      (hBA.and hxA).mono fun n ⟨hn, hm⟩ ↦
        (Finset.mem_sdiff.mp (by simpa [x_seq, dite_eq_left hn] using hn.choose_spec)).2 hm
    exact hbot.exists.elim fun _ hf ↦ hf

/-- `SetLike` instance viewing each `UltraFinset α G` as a subset of `UltraAddGroup α G`. -/
instance instSetLike [∀ n, Nonempty (G n)] : SetLike (UltraFinset α G) (UltraAddGroup α G) where
  coe A := {x | memAux x A}
  coe_injective _ _ h := memAux_injective fun x ↦ by
    have := Set.ext_iff.mp h x
    simpa [Set.mem_ofPred_eq] using this

@[ext]
theorem ext [∀ n, Nonempty (G n)] {A B : UltraFinset α G} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  SetLike.ext h

@[simp]
theorem mem_mk_iff [∀ n, Nonempty (G n)] (x : ∀ n, G n) (A : ∀ n, Finset (G n)) :
    UltraAddGroup.mk x ∈ (mk A : UltraFinset α G) ↔ ∀ᶠ n in (α : Filter ℕ), x n ∈ A n := by
  change memAux (UltraAddGroup.mk x) (mk A) ↔ _
  rfl

@[simp]
theorem mem_empty_iff [∀ n, Nonempty (G n)] (x : UltraAddGroup α G) :
    x ∉ (∅ : UltraFinset α G) := by
  induction x using UltraAddGroup.ind with | _ x => ?_
  rw [← mk_empty, mem_mk_iff]
  intro h
  exact h.exists.elim fun _ hn ↦ Finset.notMem_empty _ hn

@[simp]
theorem mem_singleton_iff [∀ n, Nonempty (G n)] (x y : UltraAddGroup α G) :
    x ∈ ({y} : UltraFinset α G) ↔ x = y := by
  induction x using UltraAddGroup.ind with | _ x => ?_
  induction y using UltraAddGroup.ind with | _ y => ?_
  rw [← mk_singleton, mem_mk_iff, UltraAddGroup.mk_eq_mk_iff]
  simp only [Finset.mem_singleton]

@[simp]
theorem mem_union [∀ n, Nonempty (G n)] (x : UltraAddGroup α G) (A B : UltraFinset α G) :
    x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  classical
  induction x using UltraAddGroup.ind with | _ x => ?_
  induction A using ind with | _ A => ?_
  induction B using ind with | _ B => ?_
  rw [mk_union, mem_mk_iff, mem_mk_iff, mem_mk_iff]
  simp only [Finset.mem_union]
  exact Ultrafilter.eventually_or

@[simp]
theorem mem_inter [∀ n, Nonempty (G n)] (x : UltraAddGroup α G) (A B : UltraFinset α G) :
    x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  classical
  induction x using UltraAddGroup.ind with | _ x => ?_
  induction A using ind with | _ A => ?_
  induction B using ind with | _ B => ?_
  rw [mk_inter, mem_mk_iff, mem_mk_iff, mem_mk_iff]
  simp only [Finset.mem_inter, Filter.eventually_and]

@[simp]
theorem mem_sdiff [∀ n, Nonempty (G n)] (x : UltraAddGroup α G) (A B : UltraFinset α G) :
    x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  classical
  induction x using UltraAddGroup.ind with | _ x => ?_
  induction A using ind with | _ A => ?_
  induction B using ind with | _ B => ?_
  rw [mk_sdiff, mem_mk_iff, mem_mk_iff, mem_mk_iff, ← Ultrafilter.eventually_not]
  simp only [Finset.mem_sdiff, Filter.eventually_and]

theorem le_iff_subset [∀ n, Nonempty (G n)] {A B : UltraFinset α G} : A ≤ B ↔ ∀ x ∈ A, x ∈ B := by
  constructor
  · intro h x hx
    induction x using UltraAddGroup.ind with | _ x => ?_
    induction A using ind with | _ A => ?_
    induction B using ind with | _ B => ?_
    rw [mem_mk_iff] at hx ⊢
    exact (h.and hx).mono fun _ ⟨hs, hm⟩ ↦ hs hm
  · intro h
    by_contra hle
    have hs : A \ B = ∅ := by
      ext x
      simp only [mem_sdiff, mem_empty_iff, iff_false, not_and, not_not]
      exact h x
    induction A using ind with | _ A => ?_
    induction B using ind with | _ B => ?_
    rw [mk_sdiff, ← mk_empty, mk_eq_mk_iff] at hs
    exact hle (hs.mono fun n hn ↦ by classical exact Finset.sdiff_eq_empty_iff_subset.mp hn)

theorem coe_subset_coe [∀ n, Nonempty (G n)] {A B : UltraFinset α G} :
    (A : Set (UltraAddGroup α G)) ⊆ B ↔ A ≤ B :=
  le_iff_subset.symm

@[simp]
theorem mem_finset_sup [∀ n, Nonempty (G n)] {ι : Type*} (s : Finset ι) (F : ι → UltraFinset α G)
    (x : UltraAddGroup α G) : x ∈ s.sup F ↔ ∃ i ∈ s, x ∈ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sup_insert, ih]

theorem ne_empty_iff_nonempty [∀ n, Nonempty (G n)] {A : UltraFinset α G} :
    A ≠ ∅ ↔ ∃ x, x ∈ A := by
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    exact hne (ext fun x ↦ by simp [hno x])
  · rintro ⟨x, hx⟩ h0
    rw [h0] at hx
    exact mem_empty_iff x hx

theorem disjoint_iff_inter_eq_empty (A B : UltraFinset α G) :
    Disjoint A B ↔ A ∩ B = ∅ := by
  rw [disjoint_iff, inf_eq_inter, bot_eq_empty]

theorem disjoint_iff_forall_notMem [∀ n, Nonempty (G n)] {A B : UltraFinset α G} :
    Disjoint A B ↔ ∀ x, x ∈ A → x ∉ B := by
  rw [disjoint_iff_inter_eq_empty, UltraFinset.ext_iff]
  simp [mem_inter, mem_empty_iff]

end Core

section MembershipAndOps

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Internal translate `x +ᵥ A` of an `UltraFinset`. -/
noncomputable instance instVAdd : VAdd (UltraAddGroup α G) (UltraFinset α G) where
  vadd := Quotient.lift₂
    (fun (x_seq : ∀ n, G n) (A_seq : ∀ n, Finset (G n)) ↦
      mk fun n ↦ let := Classical.decEq (G n); x_seq n +ᵥ A_seq n)
    fun _ _ _ _ hx hA ↦ mk_eq_mk_iff.mpr <| (hx.and hA).mono fun _ ⟨h1, h2⟩ ↦ by rw [h1, h2]

/-- Internal Minkowski sum `A + B` of two `UltraFinset`s. -/
noncomputable instance instAdd : Add (UltraFinset α G) where
  add := Quotient.lift₂
    (fun (A_seq B_seq : ∀ n, Finset (G n)) ↦
      mk fun n ↦ let := Classical.decEq (G n); A_seq n + B_seq n)
    fun _ _ _ _ h1 h2 ↦ mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨ha, hb⟩ ↦ by rw [ha, hb]

/-- Internal negation `-A` of an `UltraFinset`. -/
noncomputable instance instNeg : Neg (UltraFinset α G) where
  neg := Quotient.lift
    (fun (A_seq : ∀ n, Finset (G n)) ↦
      mk fun n ↦ let := Classical.decEq (G n); -A_seq n)
    fun _ _ (h : ∀ᶠ n in (α : Filter ℕ), _ = _) ↦
      mk_eq_mk_iff.mpr <| h.mono fun _ hn ↦ by rw [hn]

@[simp]
theorem mk_vadd (x : ∀ n, G n) (A : ∀ n, Finset (G n)) :
    (UltraAddGroup.mk x : UltraAddGroup α G) +ᵥ (mk A : UltraFinset α G) =
      mk (fun n ↦ let := Classical.decEq (G n); x n +ᵥ A n) := rfl

@[simp]
theorem mk_add (A B : ∀ n, Finset (G n)) :
    (mk A : UltraFinset α G) + mk B =
      mk (fun n ↦ let := Classical.decEq (G n); A n + B n) := rfl

@[simp]
theorem mk_neg (A : ∀ n, Finset (G n)) :
    -(mk A : UltraFinset α G) =
      mk (fun n ↦ let := Classical.decEq (G n); -A n) := rfl

@[simp]
theorem mem_vadd_iff {y x : UltraAddGroup α G} {A : UltraFinset α G} :
    y ∈ x +ᵥ A ↔ y - x ∈ A := by
  classical
  induction y using UltraAddGroup.ind with | _ y => ?_
  induction x using UltraAddGroup.ind with | _ x => ?_
  induction A using ind with | _ A => ?_
  rw [mk_vadd, mem_mk_iff, UltraAddGroup.mk_sub, mem_mk_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ ?_)
  let := Classical.decEq (G n)
  rw [Finset.mem_vadd_finset]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [← h, vadd_eq_add]
    simpa using ha
  · intro hy; exact ⟨y n - x n, hy, by simp [vadd_eq_add]⟩

theorem mem_vadd {y x : UltraAddGroup α G} {A : UltraFinset α G} :
    y ∈ x +ᵥ A ↔ ∃ a ∈ A, x + a = y := by
  rw [mem_vadd_iff]
  exact ⟨fun h ↦ ⟨y - x, h, add_sub_cancel x y⟩, fun ⟨a, ha, h⟩ ↦ by subst h; simpa using ha⟩

@[simp] theorem zero_vadd (A : UltraFinset α G) :
    (0 : UltraAddGroup α G) +ᵥ A = A := by ext y; simp
theorem vadd_assoc (x y : UltraAddGroup α G) (A : UltraFinset α G) :
    x +ᵥ (y +ᵥ A) = (x + y) +ᵥ A := by ext z; simp [sub_sub]
@[simp] theorem vadd_empty (x : UltraAddGroup α G) :
    x +ᵥ (∅ : UltraFinset α G) = ∅ := by ext y; simp
@[simp] theorem vadd_singleton (x y : UltraAddGroup α G) :
    x +ᵥ ({y} : UltraFinset α G) = {x + y} := by ext z; simp [sub_eq_iff_eq_add']
@[simp] theorem vadd_union (x : UltraAddGroup α G) (A B : UltraFinset α G) :
    x +ᵥ (A ∪ B) = (x +ᵥ A) ∪ (x +ᵥ B) := by ext z; simp
@[simp] theorem vadd_inter (x : UltraAddGroup α G) (A B : UltraFinset α G) :
    x +ᵥ (A ∩ B) = (x +ᵥ A) ∩ (x +ᵥ B) := by ext z; simp
@[simp] theorem vadd_sdiff (x : UltraAddGroup α G) (A B : UltraFinset α G) :
    x +ᵥ (A \ B) = (x +ᵥ A) \ (x +ᵥ B) := by ext z; simp

theorem vadd_mono (x : UltraAddGroup α G) {A B : UltraFinset α G} (h : A ≤ B) :
    x +ᵥ A ≤ x +ᵥ B := by
  rw [le_iff_subset] at h ⊢
  intro z hz; rw [mem_vadd_iff] at hz ⊢; exact h _ hz

@[simp]
theorem card_vadd (x : UltraAddGroup α G) (A : UltraFinset α G) : (x +ᵥ A).card = A.card := by
  classical
  induction x using UltraAddGroup.ind with | _ x => ?_
  induction A using ind with | _ A => ?_
  rw [mk_vadd, card_mk, card_mk]
  exact Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ by
    let := Classical.decEq (G n)
    change (x n +ᵥ A n).card = (A n).card
    rw [Finset.vadd_finset_def]
    exact Finset.card_image_of_injective (A n) fun _ _ h ↦ by simpa [vadd_eq_add] using h

@[simp]
theorem rcard_vadd (x : UltraAddGroup α G) (A : UltraFinset α G) : (x +ᵥ A).rcard = A.rcard := by
  rw [rcard_def, card_vadd, ← rcard_def]

@[simp]
theorem mem_add {z : UltraAddGroup α G} {A B : UltraFinset α G} :
    z ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  classical
  induction z using UltraAddGroup.ind with | _ z => ?_
  induction A using ind with | _ A => ?_
  induction B using ind with | _ B => ?_
  rw [mk_add, mem_mk_iff]
  constructor
  · intro hz
    let a_seq : ∀ n, G n := fun n ↦
      if h : ∃ a ∈ A n, ∃ b ∈ B n, a + b = z n then h.choose else 0
    let b_seq : ∀ n, G n := fun n ↦
      if h : ∃ a ∈ A n, ∃ b ∈ B n, a + b = z n then h.choose_spec.2.choose else 0
    have hmem : ∀ᶠ n in (α : Filter ℕ), ∃ a ∈ A n, ∃ b ∈ B n, a + b = z n :=
      hz.mono fun n hn ↦ by
        let := Classical.decEq (G n)
        exact Finset.mem_add.mp hn
    refine ⟨UltraAddGroup.mk a_seq, ?_, UltraAddGroup.mk b_seq, ?_, ?_⟩
    · rw [mem_mk_iff]
      exact hmem.mono fun n hn ↦ by simp only [a_seq, dite_eq_left hn]; exact hn.choose_spec.1
    · rw [mem_mk_iff]
      exact hmem.mono fun n hn ↦ by
        simp only [b_seq, dite_eq_left hn]; exact hn.choose_spec.2.choose_spec.1
    · rw [UltraAddGroup.mk_add, UltraAddGroup.mk_eq_mk_iff]
      exact hmem.mono fun n hn ↦ by
        simp only [a_seq, b_seq, dite_eq_left hn]; exact hn.choose_spec.2.choose_spec.2
  · rintro ⟨a, ha, b, hb, hab⟩
    induction a using UltraAddGroup.ind with | _ a => ?_
    induction b using UltraAddGroup.ind with | _ b => ?_
    rw [UltraAddGroup.mk_add, UltraAddGroup.mk_eq_mk_iff] at hab
    rw [mem_mk_iff] at ha hb
    exact (ha.and (hb.and hab)).mono fun n ⟨han, hbn, hn⟩ ↦ by
      let := Classical.decEq (G n)
      exact hn ▸ Finset.add_mem_add han hbn

theorem add_comm (A B : UltraFinset α G) : A + B = B + A := by
  ext z; simp only [mem_add]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [_root_.add_comm, h]⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, by rw [_root_.add_comm, h]⟩⟩

theorem add_assoc (A B C : UltraFinset α G) : (A + B) + C = A + (B + C) := by
  ext z; simp only [mem_add]
  constructor
  · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (_root_.add_assoc a b c).symm⟩
  · rintro ⟨a, ha, w, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, _root_.add_assoc a b c⟩

@[simp] theorem add_empty (A : UltraFinset α G) : A + ∅ = ∅ := by ext z; simp
@[simp] theorem empty_add (A : UltraFinset α G) : ∅ + A = ∅ := by ext z; simp
@[simp] theorem add_zero_singleton (A : UltraFinset α G) :
    A + ({0} : UltraFinset α G) = A := by ext z; simp
@[simp] theorem zero_singleton_add (A : UltraFinset α G) :
    ({0} : UltraFinset α G) + A = A := by ext z; simp

theorem vadd_eq_singleton_add (x : UltraAddGroup α G) (A : UltraFinset α G) :
    x +ᵥ A = {x} + A := by
  ext z; rw [mem_vadd]; simp only [mem_add, mem_singleton_iff, exists_eq_left]

theorem vadd_add (x : UltraAddGroup α G) (A B : UltraFinset α G) :
    x +ᵥ (A + B) = (x +ᵥ A) + B := by
  rw [vadd_eq_singleton_add, vadd_eq_singleton_add, add_assoc]

theorem add_vadd (x : UltraAddGroup α G) (A B : UltraFinset α G) :
    x +ᵥ (A + B) = A + (x +ᵥ B) := by
  rw [add_comm, vadd_add, add_comm]

theorem add_mono {A₁ A₂ B₁ B₂ : UltraFinset α G} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    A₁ + B₁ ≤ A₂ + B₂ := by
  rw [le_iff_subset] at hA hB ⊢
  intro z hz
  rcases mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
  exact mem_add.mpr ⟨a, hA a ha, b, hB b hb, rfl⟩

@[simp]
theorem mem_neg {x : UltraAddGroup α G} {A : UltraFinset α G} : x ∈ -A ↔ -x ∈ A := by
  classical
  induction x using UltraAddGroup.ind with | _ x => ?_
  induction A using ind with | _ A => ?_
  rw [mk_neg, mem_mk_iff, UltraAddGroup.mk_neg, mem_mk_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ ?_)
  let := Classical.decEq (G n)
  rw [Finset.mem_neg]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa using hy, fun h ↦ ⟨-x n, h, neg_neg _⟩⟩

@[simp] theorem neg_neg (A : UltraFinset α G) : -(-A) = A := by ext x; simp

@[simp]
theorem card_neg (A : UltraFinset α G) : (-A).card = A.card := by
  classical
  induction A using ind with | _ A => ?_
  rw [mk_neg, card_mk, card_mk]
  exact Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ by
    let := Classical.decEq (G n)
    exact Finset.card_neg (A n)

@[simp] theorem rcard_neg (A : UltraFinset α G) : (-A).rcard = A.rcard := by
  rw [rcard_def, card_neg, ← rcard_def]

theorem card_add_le (A B : UltraFinset α G) : (A + B).card ≤ A.card * B.card := by
  classical
  induction A using ind with | _ A => ?_
  induction B using ind with | _ B => ?_
  rw [mk_add, card_mk, card_mk, card_mk, ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun n ↦ by
    let := Classical.decEq (G n)
    exact Finset.card_add_le

theorem rcard_add_le (A B : UltraFinset α G) : (A + B).rcard ≤ A.rcard * B.rcard := by
  rw [rcard_def, rcard_def, rcard_def, ← UltraNat.toUltraReal_mul, UltraNat.toUltraReal_le_iff]
  exact card_add_le A B

/-- Iterated `l`-fold sumset `lA` of an internal finite subset `A` (`0A = {0}`, `1A = A`). -/
noncomputable def iterSumset : ℕ → UltraFinset α G → UltraFinset α G
  | 0, _ => {0}
  | 1, A => A
  | l + 1, A => iterSumset l A + A

@[simp] theorem iterSumset_zero (A : UltraFinset α G) : iterSumset 0 A = {0} := rfl
@[simp] theorem iterSumset_one (A : UltraFinset α G) : iterSumset 1 A = A := rfl

theorem iterSumset_succ (l : ℕ) (A : UltraFinset α G) :
    iterSumset (l + 1) A = iterSumset l A + A := by
  cases l with | zero => simp | succ l => rfl

theorem iterSumset_add (l₁ l₂ : ℕ) (A : UltraFinset α G) :
    iterSumset (l₁ + l₂) A = iterSumset l₁ A + iterSumset l₂ A := by
  induction l₂ with
  | zero => simp
  | succ l₂ ih => rw [← Nat.add_assoc, iterSumset_succ, iterSumset_succ, ih, add_assoc]

/-! ### Internal Pair Counting -/

/-- Finite pair count `|{(a₁, a₂) ∈ A₁ × A₂ : a₁ + a₂ ∈ S}|` in an additive group. -/
noncomputable def finsetPairCount {H : Type*} [AddCommGroup H]
    (A₁ A₂ S : Finset H) : ℕ := by
  classical
  exact ((A₁ ×ˢ A₂).filter fun p : H × H ↦ p.1 + p.2 ∈ S).card

private lemma finsetPairCount_comm {H : Type*} [AddCommGroup H] (A₁ A₂ S : Finset H) :
    finsetPairCount A₁ A₂ S = finsetPairCount A₂ A₁ S := by
  classical
  unfold finsetPairCount
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p _ q _ hpq ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [_root_.add_comm]; exact hp.2⟩
  · ext <;> simp_all
  · refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [_root_.add_comm]; exact hp.2⟩

/-- Express `finsetPairCount` as a sum of fiber intersection cardinalities. -/
lemma finsetPairCount_eq_sum {H : Type*} [AddCommGroup H] [DecidableEq H] (A₁ A₂ S : Finset H) :
    finsetPairCount A₁ A₂ S = ∑ a₁ ∈ A₁, ((a₁ +ᵥ A₂) ∩ S).card := by
  classical
  unfold finsetPairCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : H × H ↦ p.1) (t := A₁) (fun p hp ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact hp.1.1)]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.1 + p.2) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
    (fun z hz ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_inter, Finset.mem_vadd_finset]
    exact ⟨⟨p.2, hp.1.1.2, by rw [← hp.2, vadd_eq_add]⟩, hp.1.2⟩
  · simp only [Finset.mem_filter] at hp hq
    have hp1 : p.1 = q.1 := hp.2.trans hq.2.symm
    have hp2 : p.2 = q.2 := add_left_cancel (by rw [hpq, hp1])
    exact Prod.ext hp1 hp2
  · simp only [Finset.mem_inter, Finset.mem_vadd_finset] at hz
    rcases hz with ⟨⟨a₂, ha₂, rfl⟩, hzS⟩
    refine ⟨(a₁, a₂), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, and_true]
    exact ⟨⟨ha₁, ha₂⟩, by simpa [vadd_eq_add] using hzS⟩

private lemma finsetPairCount_mono {H : Type*} [AddCommGroup H]
    {A₁ A₁' A₂ A₂' S S' : Finset H} (h₁ : A₁ ⊆ A₁') (h₂ : A₂ ⊆ A₂') (hS : S ⊆ S') :
    finsetPairCount A₁ A₂ S ≤ finsetPairCount A₁' A₂' S' := by
  classical
  unfold finsetPairCount
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨h₁ hp.1.1, h₂ hp.1.2⟩, hS hp.2⟩

private lemma finsetPairCount_union_le {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A₁ A₂ S₁ S₂ : Finset H) :
    finsetPairCount A₁ A₂ (S₁ ∪ S₂) ≤
      finsetPairCount A₁ A₂ S₁ + finsetPairCount A₁ A₂ S₂ := by
  classical
  unfold finsetPairCount
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp ⊢
  rcases hp.2 with h | h
  · exact Or.inl ⟨hp.1, h⟩
  · exact Or.inr ⟨hp.1, h⟩

private lemma finsetPairCount_le_sdiff_add {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A₁ A₂ S T : Finset H) :
    finsetPairCount A₁ A₂ S ≤ finsetPairCount A₁ A₂ (S \ T) + finsetPairCount A₁ A₂ T := by
  calc finsetPairCount A₁ A₂ S
      ≤ finsetPairCount A₁ A₂ ((S \ T) ∪ T) :=
        finsetPairCount_mono Finset.Subset.rfl Finset.Subset.rfl (fun x hx ↦ by
          by_cases h : x ∈ T
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
    _ ≤ finsetPairCount A₁ A₂ (S \ T) + finsetPairCount A₁ A₂ T :=
        finsetPairCount_union_le A₁ A₂ (S \ T) T

private lemma finsetPairCount_le_target_mul_left {H : Type*} [AddCommGroup H]
    (A₁ A₂ S : Finset H) : finsetPairCount A₁ A₂ S ≤ S.card * A₁.card := by
  classical
  unfold finsetPairCount
  have hinj : ∀ p ∈ (A₁ ×ˢ A₂).filter (fun p : H × H ↦ p.1 + p.2 ∈ S),
      (p.1 + p.2, p.1) ∈ S ×ˢ A₁ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.2, hp.1.1⟩
  have hcard : ((A₁ ×ˢ A₂).filter (fun p : H × H ↦ p.1 + p.2 ∈ S)).card ≤ (S ×ˢ A₁).card :=
    Finset.card_le_card_of_injOn (fun p ↦ (p.1 + p.2, p.1)) hinj (by
      intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      have hp1 : p.1 = q.1 := hpq.2
      have hp2 : p.2 = q.2 := by
        have h1 : p.1 + p.2 = p.1 + q.2 := by
          calc p.1 + p.2 = q.1 + q.2 := hpq.1
            _ = p.1 + q.2 := by rw [hpq.2]
        exact add_left_cancel h1
      ext <;> assumption)
  simpa [Finset.card_product] using hcard

/-- Nonstandard count `|{(a₁, a₂) ∈ A₁ × A₂ : a₁ + a₂ ∈ S}| ∈ *ℕ`. -/
noncomputable def pairCount (A₁ A₂ S : UltraFinset α G) : UltraNat α :=
  Quotient.lift (fun (X₁ : ∀ n, Finset (G n)) ↦
    Quotient.lift₂
      (fun (X₂ Y : ∀ n, Finset (G n)) ↦
        ((fun n ↦ finsetPairCount (X₁ n) (X₂ n) (Y n)) : UltraNat α))
      (fun X₂ Y X₂' Y' (h2 : ∀ᶠ n in (α : Filter ℕ), X₂ n = X₂' n)
          (h3 : ∀ᶠ n in (α : Filter ℕ), Y n = Y' n) ↦
        Filter.Germ.coe_eq.2 <| (h2.and h3).mono fun n ⟨b, c⟩ ↦ by dsimp only; rw [b, c])
      A₂ S)
    (fun (X₁ X₁' : ∀ n, Finset (G n)) (h1 : ∀ᶠ n in (α : Filter ℕ), X₁ n = X₁' n) ↦ by
      induction A₂ using ind with | _ A₂ => ?_
      induction S using ind with | _ S => ?_
      exact Filter.Germ.coe_eq.2 <| h1.mono fun n hn ↦ by dsimp only; rw [hn])
    A₁

@[simp]
theorem pairCount_mk (A₁ A₂ S : ∀ n, Finset (G n)) :
    pairCount (mk A₁ : UltraFinset α G) (mk A₂) (mk S) =
      ((fun n ↦ finsetPairCount (A₁ n) (A₂ n) (S n)) : UltraNat α) := rfl

theorem pairCount_comm (A₁ A₂ S : UltraFinset α G) :
    pairCount A₁ A₂ S = pairCount A₂ A₁ S := by
  induction A₁ using ind with | _ A₁ => ?_
  induction A₂ using ind with | _ A₂ => ?_
  induction S using ind with | _ S => ?_
  exact Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ finsetPairCount_comm _ _ _

theorem pairCount_mono {A₁ A₁' A₂ A₂' S S' : UltraFinset α G}
    (h₁ : A₁ ≤ A₁') (h₂ : A₂ ≤ A₂') (hS : S ≤ S') :
    pairCount A₁ A₂ S ≤ pairCount A₁' A₂' S' := by
  induction A₁ using ind with | _ A₁ => ?_
  induction A₁' using ind with | _ A₁' => ?_
  induction A₂ using ind with | _ A₂ => ?_
  induction A₂' using ind with | _ A₂' => ?_
  induction S using ind with | _ S => ?_
  induction S' using ind with | _ S' => ?_
  rw [pairCount_mk, pairCount_mk, Filter.Germ.coe_le]
  exact (h₁.and (h₂.and hS)).mono fun _ ⟨a, b, c⟩ ↦ finsetPairCount_mono a b c

theorem pairCount_union_le (A₁ A₂ S₁ S₂ : UltraFinset α G) :
    pairCount A₁ A₂ (S₁ ∪ S₂) ≤ pairCount A₁ A₂ S₁ + pairCount A₁ A₂ S₂ := by
  induction A₁ using ind with | _ A₁ => ?_
  induction A₂ using ind with | _ A₂ => ?_
  induction S₁ using ind with | _ S₁ => ?_
  induction S₂ using ind with | _ S₂ => ?_
  rw [mk_union, pairCount_mk, pairCount_mk, pairCount_mk, ← Filter.Germ.coe_add, Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun n ↦ by
    let := Classical.decEq (G n)
    exact finsetPairCount_union_le _ _ _ _

theorem pairCount_le_sdiff_add (A₁ A₂ S T : UltraFinset α G) :
    pairCount A₁ A₂ S ≤ pairCount A₁ A₂ (S \ T) + pairCount A₁ A₂ T := by
  induction A₁ using ind with | _ A₁ => ?_
  induction A₂ using ind with | _ A₂ => ?_
  induction S using ind with | _ S => ?_
  induction T using ind with | _ T => ?_
  rw [mk_sdiff, pairCount_mk, pairCount_mk, pairCount_mk, ← Filter.Germ.coe_add, Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun n ↦ by
    let := Classical.decEq (G n)
    exact finsetPairCount_le_sdiff_add _ _ _ _

theorem pairCount_finset_sup_le {ι : Type*} (s : Finset ι) (A₁ A₂ : UltraFinset α G)
    (F : ι → UltraFinset α G) :
    pairCount A₁ A₂ (s.sup F) ≤ ∑ i ∈ s, pairCount A₁ A₂ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, bot_eq_empty, Finset.sum_empty]
    induction A₁ using ind with | _ A₁ => ?_
    induction A₂ using ind with | _ A₂ => ?_
    rw [← mk_empty, pairCount_mk]
    have h0 : (0 : UltraNat α) = ((fun _ ↦ 0 : ℕ → ℕ) : UltraNat α) := rfl
    rw [h0, Filter.Germ.coe_le]
    exact Filter.Eventually.of_forall fun n ↦ by simp [finsetPairCount]
  | insert a s ha ih =>
    rw [Finset.sup_insert, sup_eq_union, Finset.sum_insert ha]
    exact (pairCount_union_le A₁ A₂ (F a) (s.sup F)).trans
      (add_le_add (le_refl (pairCount A₁ A₂ (F a))) ih)

theorem pairCount_le_target_mul_left (A₁ A₂ S : UltraFinset α G) :
    pairCount A₁ A₂ S ≤ S.card * A₁.card := by
  induction A₁ using ind with | _ A₁ => ?_
  induction A₂ using ind with | _ A₂ => ?_
  induction S using ind with | _ S => ?_
  rw [pairCount_mk, card_mk, card_mk, ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun _ ↦ finsetPairCount_le_target_mul_left _ _ _

theorem pairCount_le_target_mul_right (A₁ A₂ S : UltraFinset α G) :
    pairCount A₁ A₂ S ≤ S.card * A₂.card := by
  rw [pairCount_comm]; exact pairCount_le_target_mul_left A₂ A₁ S

end MembershipAndOps

end UltraFinset

section PairCountFibers

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

namespace UltraFinset

theorem pairCount_le_card_mul_of_left_fiber {A₁ A₂ S : UltraFinset α G} {M : UltraNat α}
    (h : ∀ x ∈ A₁, ((x +ᵥ A₂) ∩ S).card ≤ M) :
    pairCount A₁ A₂ S ≤ A₁.card * M := by
  classical
  induction A₁ using ind with | _ A₁ => ?_
  induction A₂ using ind with | _ A₂ => ?_
  induction S using ind with | _ S => ?_
  refine Filter.Germ.inductionOn M (fun M_seq h ↦ ?_) h
  by_contra hlt
  rw [pairCount_mk, card_mk, ← Filter.Germ.coe_mul, Filter.Germ.coe_le,
    Filter.EventuallyLE, ← Ultrafilter.eventually_not] at hlt
  have hex : ∀ᶠ n in (α : Filter ℕ),
      ∃ a₁ ∈ A₁ n, M_seq n < (let := Classical.decEq (G n); ((a₁ +ᵥ A₂ n) ∩ S n).card) := by
    refine hlt.mono fun n hn ↦ ?_
    let := Classical.decEq (G n)
    change ¬ finsetPairCount (A₁ n) (A₂ n) (S n) ≤ (A₁ n).card * M_seq n at hn
    rw [not_le, finsetPairCount_eq_sum] at hn
    by_contra hno
    push Not at hno
    have hsum : ∑ a₁ ∈ A₁ n, ((a₁ +ᵥ A₂ n) ∩ S n).card ≤ (A₁ n).card * M_seq n :=
      (Finset.sum_le_sum hno).trans (by simp [Finset.sum_const, smul_eq_mul])
    omega
  let x_seq : ∀ n, G n := fun n ↦
    if he : ∃ a₁ ∈ A₁ n, M_seq n < (let := Classical.decEq (G n); ((a₁ +ᵥ A₂ n) ∩ S n).card) then
      he.choose else 0
  have hx_mem : UltraAddGroup.mk x_seq ∈ (mk A₁ : UltraFinset α G) := by
    rw [mem_mk_iff]
    exact hex.mono fun n he ↦ by simp only [x_seq, dite_eq_left he]; exact he.choose_spec.1
  have hle := h (UltraAddGroup.mk x_seq) hx_mem
  rw [mk_vadd, mk_inter, card_mk, Filter.Germ.coe_le] at hle
  have hbot : ∀ᶠ n in (α : Filter ℕ), False :=
    (hex.and hle).mono fun n ⟨he, hcard⟩ ↦ by
      let := Classical.decEq (G n)
      have hcard' : ((x_seq n +ᵥ A₂ n) ∩ S n).card ≤ M_seq n := by
        convert hcard
      have hgt : M_seq n < ((x_seq n +ᵥ A₂ n) ∩ S n).card := by
        have hspec := he.choose_spec.2
        simp only [x_seq, dite_eq_left he]
        convert hspec
      omega
  exact hbot.exists.elim fun _ hf ↦ hf

theorem pairCount_le_card_mul_of_right_fiber {A₁ A₂ S : UltraFinset α G} {M : UltraNat α}
    (h : ∀ y ∈ A₂, ((y +ᵥ A₁) ∩ S).card ≤ M) :
    pairCount A₁ A₂ S ≤ A₂.card * M := by
  rw [pairCount_comm]; exact pairCount_le_card_mul_of_left_fiber h

theorem pairCount_rcard_le_of_left_fiber {A₁ A₂ S : UltraFinset α G} {M : UltraReal α}
    (hM : 0 ≤ M) (h : ∀ x ∈ A₁, ((x +ᵥ A₂) ∩ S).rcard ≤ M) :
    UltraNat.toUltraReal (pairCount A₁ A₂ S) ≤ A₁.rcard * M := by
  classical
  induction A₁ using ind with | _ A₁ => ?_
  induction A₂ using ind with | _ A₂ => ?_
  induction S using ind with | _ S => ?_
  refine Filter.Germ.inductionOn M (fun M_seq hM h ↦ ?_) hM h
  change ∀ᶠ n in (α : Filter ℕ), 0 ≤ M_seq n at hM
  by_contra hlt
  have hlt' : ∀ᶠ n in (α : Filter ℕ),
      ((A₁ n).card : ℝ) * M_seq n < (finsetPairCount (A₁ n) (A₂ n) (S n) : ℝ) := by
    have hnot : ¬ (∀ᶠ n in (α : Filter ℕ),
        (finsetPairCount (A₁ n) (A₂ n) (S n) : ℝ) ≤ ((A₁ n).card : ℝ) * M_seq n) := by
      intro hle
      apply hlt
      rw [pairCount_mk, rcard_def, card_mk, UltraNat.toUltraReal_coe, UltraNat.toUltraReal_coe,
        ← Filter.Germ.coe_mul, Filter.Germ.coe_le]
      exact hle
    exact (Ultrafilter.eventually_not.mpr hnot).mono fun _ hn ↦ not_le.mp hn
  have hex : ∀ᶠ n in (α : Filter ℕ),
      ∃ a₁ ∈ A₁ n, M_seq n < (((a₁ +ᵥ A₂ n) ∩ S n).card : ℝ) := by
    refine (hlt'.and hM).mono fun n ⟨hn, _⟩ ↦ ?_
    rw [finsetPairCount_eq_sum, Nat.cast_sum] at hn
    by_contra hno
    push Not at hno
    have hsum : ∑ a₁ ∈ A₁ n, (((a₁ +ᵥ A₂ n) ∩ S n).card : ℝ) ≤
        ((A₁ n).card : ℝ) * M_seq n := by
      calc ∑ a₁ ∈ A₁ n, (((a₁ +ᵥ A₂ n) ∩ S n).card : ℝ)
          ≤ ∑ _a₁ ∈ A₁ n, M_seq n := Finset.sum_le_sum hno
        _ = ((A₁ n).card : ℝ) * M_seq n := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (not_lt.mpr hsum) hn
  let x_seq : ∀ n, G n := fun n ↦
    if he : ∃ a₁ ∈ A₁ n, M_seq n < (((a₁ +ᵥ A₂ n) ∩ S n).card : ℝ) then he.choose else 0
  have hx_mem : UltraAddGroup.mk x_seq ∈ (mk A₁ : UltraFinset α G) := by
    rw [mem_mk_iff]
    exact hex.mono fun n he ↦ by simp only [x_seq, dite_eq_left he]; exact he.choose_spec.1
  have hle := h (UltraAddGroup.mk x_seq) hx_mem
  rw [mk_vadd, mk_inter, rcard_def, card_mk, UltraNat.toUltraReal_coe, Filter.Germ.coe_le] at hle
  have hbot : ∀ᶠ n in (α : Filter ℕ), False :=
    (hex.and hle).mono fun n ⟨he, hcard⟩ ↦ by
      have hgt : M_seq n < (((x_seq n +ᵥ A₂ n) ∩ S n).card : ℝ) := by
        simp only [x_seq, dite_eq_left he]; exact he.choose_spec.2
      exact (not_lt.mpr hcard) hgt
  exact hbot.exists.elim fun _ hf ↦ hf

end UltraFinset

end PairCountFibers

end Papers.arxiv_1603_03068
