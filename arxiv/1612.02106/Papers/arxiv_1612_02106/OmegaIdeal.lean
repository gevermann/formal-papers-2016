module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Order.Domain.FixedPoint
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Ideal
public import Papers.arxiv_1612_02106.OrderedAlgebra

import Mathlib.Basic.Countable.Small
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Bounds.OrderIso

/-!
# ω-Continuous Algebras and Completion by ω-Ideals

This module formalizes $\omega$-continuous $\Sigma$-algebras on top of the canonical
$\omega$-chain completeness carrier `Order.IsOmegaChainComplete` from
`PaperLib.Order.Domain.FixedPoint`, proves the equivalence between $\omega$-chain completeness
and the existence of suprema for all countable nonempty directed sets, defines $\omega$-continuous
algebra morphisms and isomorphisms, and constructs the free completion by $\omega$-ideals
$I_\omega(A)$ together with its universal property. All results are proved under standard Lean
axioms.

## Main declarations

- `exists_isLUB_of_countable_directedOn`, `isOmegaChainComplete_of_countable_directedOn`,
  `isOmegaChainComplete_iff_forall_countable_directedOn`: equivalence between
  `Order.IsOmegaChainComplete` and existence of suprema of countable nonempty directed sets.
- `omegaDirSup`: chosen least upper bound of a countable nonempty directed set in an
  $\omega$-chain complete partial order.
- `IsOmegaContinuousAlgebra`: $\omega$-continuous $\Sigma$-algebra class extending
  `Order.IsOmegaChainComplete`.
- `OmegaContinuousHom`, `OmegaContinuousIso`: morphisms and isomorphisms of $\omega$-continuous
  $\Sigma$-algebras.
- `downClosure`, `OmegaIdeal`: downward closure and the $\omega$-ideal completion $I_\omega(P)$
  with its $\omega$-continuous $\Sigma$-algebra structure, principal embedding
  `OmegaIdeal.principalHom`, and universal property `OmegaIdeal.liftEquiv`.

## Source correspondence

- `Regalg.tex` (`arXiv:1612.02106v5`):
  - Section 2 ($\omega$-Continuous Algebras, lines 80–90):
    - $\omega$-complete posets (countable directed sets vs. countable chains):
      `isOmegaChainComplete_iff_forall_countable_directedOn`, `omegaDirSup`.
    - $\omega$-continuous $\Sigma$-algebras and morphisms: `IsOmegaContinuousAlgebra`,
      `OmegaContinuousHom`, `OmegaContinuousIso`.
  - Section 3 (Free Extension, lines 139–170;
    Theorem 3.2 `\label{thm:univ}` for $K = I_\omega$, lines 220–269):
    - Completion by $\omega$-ideals $I_\omega(A)$ and its universal property: `OmegaIdeal`,
      `OmegaIdeal.principalHom`, `OmegaIdeal.liftEquiv`.

## Formalization notes

None.
-/

@[expose] public section

universe u v w z

namespace Papers.arxiv_1612_02106

/-! ### ω-Complete Posets and Countable Directed Suprema -/

section OmegaComplete

/-- In an $\omega$-chain complete preorder, every countable nonempty directed set admits a least
upper bound. -/
theorem exists_isLUB_of_countable_directedOn {P : Type v} [Preorder P]
    [Order.IsOmegaChainComplete P] {C : Set P} (hne : C.Nonempty) (hcnt : C.Countable)
    (hdir : DirectedOn (· ≤ ·) C) : ∃ u : P, IsLUB C u := by
  obtain ⟨c, hc_mono, hc_mem, hc_cof⟩ :=
    Order.exists_monotone_cofinal_of_countable_directedOn hne hdir hcnt
  obtain ⟨u, hu⟩ := Order.IsOmegaChainComplete.exists_isLUB_monotone hc_mono
  refine ⟨u, fun x hx ↦ ?_, fun b hb ↦ hu.2 ?_⟩
  · obtain ⟨n, hxn⟩ := hc_cof x hx
    exact hxn.trans (hu.1 ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    exact hb (hc_mem n)

/-- A preorder in which every countable nonempty directed set admits a least upper bound is
$\omega$-chain complete. -/
theorem isOmegaChainComplete_of_countable_directedOn {P : Type v} [Preorder P]
    (h : ∀ ⦃C : Set P⦄, C.Nonempty → C.Countable → DirectedOn (· ≤ ·) C → ∃ u : P, IsLUB C u) :
    Order.IsOmegaChainComplete P where
  exists_isLUB_monotone u hu := by
    have hdir : DirectedOn (· ≤ ·) (Set.range u) := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨u (max m n), ⟨max m n, rfl⟩, hu (le_max_left m n), hu (le_max_right m n)⟩
    exact h (Set.range_nonempty u) (Set.countable_range u) hdir

/-- A preorder is $\omega$-chain complete if and only if every countable nonempty directed set
admits a least upper bound. -/
theorem isOmegaChainComplete_iff_forall_countable_directedOn {P : Type v} [Preorder P] :
    Order.IsOmegaChainComplete P ↔
      ∀ ⦃C : Set P⦄, C.Nonempty → C.Countable → DirectedOn (· ≤ ·) C → ∃ u : P, IsLUB C u :=
  ⟨fun _ _ hne hcnt hdir ↦ exists_isLUB_of_countable_directedOn hne hcnt hdir,
    isOmegaChainComplete_of_countable_directedOn⟩

variable {P : Type v} [PartialOrder P]

/-- The least upper bound of a countable nonempty directed set in an $\omega$-chain complete
partial order. -/
noncomputable def omegaDirSup [Order.IsOmegaChainComplete P] (C : Set P) (hne : C.Nonempty)
    (hcnt : C.Countable) (hdir : DirectedOn (· ≤ ·) C) : P :=
  (exists_isLUB_of_countable_directedOn hne hcnt hdir).choose

/-- Definitional equation for `omegaDirSup`. -/
theorem omegaDirSup_def [Order.IsOmegaChainComplete P] (C : Set P) (hne : C.Nonempty)
    (hcnt : C.Countable) (hdir : DirectedOn (· ≤ ·) C) :
    omegaDirSup C hne hcnt hdir = (exists_isLUB_of_countable_directedOn hne hcnt hdir).choose :=
  rfl

/-- `omegaDirSup` is the least upper bound of its argument set. -/
theorem isLUB_omegaDirSup [Order.IsOmegaChainComplete P] {C : Set P} (hne : C.Nonempty)
    (hcnt : C.Countable) (hdir : DirectedOn (· ≤ ·) C) :
    IsLUB C (omegaDirSup C hne hcnt hdir) :=
  (exists_isLUB_of_countable_directedOn hne hcnt hdir).choose_spec

/-- Uniqueness of `omegaDirSup` with respect to any `IsLUB` witness. -/
theorem omegaDirSup_eq_of_isLUB [Order.IsOmegaChainComplete P] {C : Set P} (hne : C.Nonempty)
    (hcnt : C.Countable) (hdir : DirectedOn (· ≤ ·) C) {u : P} (hu : IsLUB C u) :
    omegaDirSup C hne hcnt hdir = u :=
  (isLUB_omegaDirSup hne hcnt hdir).unique hu

end OmegaComplete

/-! ### ω-Continuous Algebras, Morphisms, and Isomorphisms -/

section OmegaContinuousAlgebra
variable {Sig : RankedAlphabet.{u}} {A : Type v} {B : Type w} {C : Type z}

/-- An ordered $\Sigma$-algebra $A$ is *$\omega$-continuous* if it is $\omega$-chain complete and
every operation preserves suprema of countable nonempty directed sets in each argument. -/
class IsOmegaContinuousAlgebra (Sig : RankedAlphabet.{u}) (A : Type v) [OrderedAlgebra Sig A] :
    Prop extends Order.IsOmegaChainComplete A where
  /-- Every operation preserves suprema of countable nonempty directed families. -/
  map_op_isLUB : ∀ {n : ℕ} (f : Sig.ops n) (D : Fin n → Set A),
    (∀ i, (D i).Nonempty) → (∀ i, (D i).Countable) → (∀ i, DirectedOn (· ≤ ·) (D i)) →
    ∀ (u : Fin n → A), (∀ i, IsLUB (D i) (u i)) →
    IsLUB { y | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a }
      (OrderedAlgebra.op f u)

/-- A morphism of $\omega$-continuous $\Sigma$-algebras is an ordered algebra morphism preserving
suprema of countable nonempty directed sets. -/
structure OmegaContinuousHom (Sig : RankedAlphabet.{u}) (A : Type v) (B : Type w)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] extends OrderedAlgebraHom Sig A B where
  /-- Preservation of suprema of countable nonempty directed sets. -/
  map_isLUB' : ∀ ⦃D : Set A⦄, D.Nonempty → D.Countable → DirectedOn (· ≤ ·) D →
    ∀ ⦃u : A⦄, IsLUB D u → IsLUB (toFun '' D) (toFun u)

namespace OmegaContinuousHom
variable [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] [OrderedAlgebra Sig C]

/-- Function coercion for $\omega$-continuous algebra morphisms. -/
instance instFunLike : FunLike (OmegaContinuousHom Sig A B) A B where
  coe f := f.toOrderedAlgebraHom
  coe_injective f g h := by
    cases f with | mk f₀ _ => cases g with | mk g₀ _ =>
    have : f₀ = g₀ := DFunLike.coe_injective h; cases this; rfl

/-- $\omega$-continuous algebra morphisms are monotone. -/
instance instOrderHomClass : OrderHomClass (OmegaContinuousHom Sig A B) A B where
  map_rel f _ _ h := f.toOrderedAlgebraHom.monotone h
/-- $\omega$-continuous algebra morphisms preserve $\bot$. -/
instance instBotHomClass : BotHomClass (OmegaContinuousHom Sig A B) A B where
  map_bot f := f.toOrderedAlgebraHom.map_bot

@[simp] theorem coe_toOrderedAlgebraHom (f : OmegaContinuousHom Sig A B) :
    (f.toOrderedAlgebraHom : A → B) = f := rfl
@[ext] theorem ext {f g : OmegaContinuousHom Sig A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h
/-- Monotonicity of an $\omega$-continuous algebra morphism. -/
theorem monotone (f : OmegaContinuousHom Sig A B) : Monotone f := f.toOrderedAlgebraHom.monotone
/-- $\omega$-continuous algebra morphisms preserve $\bot$. -/
@[grind =] theorem map_bot (f : OmegaContinuousHom Sig A B) : f ⊥ = ⊥ :=
  f.toOrderedAlgebraHom.map_bot
@[simp, grind =] theorem map_op (f : OmegaContinuousHom Sig A B) {n : ℕ} (σ : Sig.ops n)
    (a : Fin n → A) : f (OrderedAlgebra.op σ a) = OrderedAlgebra.op σ (fun i ↦ f (a i)) :=
  f.toOrderedAlgebraHom.map_op σ a
/-- Preservation of countable nonempty directed suprema by an $\omega$-continuous morphism. -/
theorem map_isLUB (f : OmegaContinuousHom Sig A B) {D : Set A} (hne : D.Nonempty)
    (hcnt : D.Countable) (hdir : DirectedOn (· ≤ ·) D) {u : A} (hu : IsLUB D u) :
    IsLUB (f '' D) (f u) := f.map_isLUB' hne hcnt hdir hu

/-- Preservation of $\omega$-chain suprema by an $\omega$-continuous morphism. -/
theorem map_isLUB_monotone (f : OmegaContinuousHom Sig A B) {u : ℕ → A} (hu : Monotone u)
    {a : A} (ha : IsLUB (Set.range u) a) : IsLUB (Set.range (f ∘ u)) (f a) := by
  have hdir : DirectedOn (· ≤ ·) (Set.range u) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨u (max m n), ⟨max m n, rfl⟩, hu (le_max_left m n), hu (le_max_right m n)⟩
  have hres := f.map_isLUB (Set.range_nonempty u) (Set.countable_range u) hdir ha
  rwa [← Set.range_comp] at hres

/-- Every $\omega$-continuous algebra morphism is $\omega$-continuous in the order-theoretic
sense. -/
theorem isOmegaContinuous (f : OmegaContinuousHom Sig A B) : Order.IsOmegaContinuous f :=
  Order.isOmegaContinuous_iff_isLUB.mpr fun _ _ hu ha ↦ f.map_isLUB_monotone hu ha

variable (Sig A) in
/-- The identity morphism of an $\omega$-continuous algebra. -/
def id : OmegaContinuousHom Sig A A where
  toOrderedAlgebraHom := OrderedAlgebraHom.id Sig A
  map_isLUB' D _ _ _ u hu := by
    change IsLUB ((fun a : A ↦ a) '' D) u; simpa [Set.image_id] using hu

@[simp, grind =] theorem id_apply (a : A) : id Sig A a = a := rfl
/-- Composition of $\omega$-continuous algebra morphisms. -/
def comp (g : OmegaContinuousHom Sig B C) (f : OmegaContinuousHom Sig A B) :
    OmegaContinuousHom Sig A C where
  toOrderedAlgebraHom := g.toOrderedAlgebraHom.comp f.toOrderedAlgebraHom
  map_isLUB' D hne hcnt hdir u hu := by
    have hdir' : DirectedOn (· ≤ ·) (f '' D) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
      exact ⟨f z, ⟨z, hz, rfl⟩, f.monotone hxz, f.monotone hyz⟩
    have hres : IsLUB ((g : B → C) '' ((f : A → B) '' D)) (g (f u)) :=
      g.map_isLUB (hne.image _) (hcnt.image _) hdir' (f.map_isLUB hne hcnt hdir hu)
    change IsLUB ((fun x ↦ g (f x)) '' D) (g (f u)); simpa [Set.image_image] using hres

@[simp, grind =] theorem comp_apply (g : OmegaContinuousHom Sig B C)
    (f : OmegaContinuousHom Sig A B) (a : A) : (g.comp f) a = g (f a) := rfl
@[simp] theorem id_comp (f : OmegaContinuousHom Sig A B) : (id Sig B).comp f = f := by ext a; rfl
@[simp] theorem comp_id (f : OmegaContinuousHom Sig A B) : f.comp (id Sig A) = f := by ext a; rfl
/-- Associativity of composition of $\omega$-continuous morphisms. -/
theorem comp_assoc {D : Type*} [OrderedAlgebra Sig D] (h : OmegaContinuousHom Sig C D)
    (g : OmegaContinuousHom Sig B C) (f : OmegaContinuousHom Sig A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext a; rfl

end OmegaContinuousHom

/-- An isomorphism of $\omega$-continuous $\Sigma$-algebras is an ordered algebra isomorphism. -/
structure OmegaContinuousIso (Sig : RankedAlphabet.{u}) (A : Type v) (B : Type w)
    [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] extends OrderedAlgebraIso Sig A B

namespace OmegaContinuousIso
variable [OrderedAlgebra Sig A] [OrderedAlgebra Sig B] [OrderedAlgebra Sig C]

/-- Equivalence coercion for $\omega$-continuous algebra isomorphisms. -/
instance instEquivLike : EquivLike (OmegaContinuousIso Sig A B) A B where
  coe f := f.toOrderedAlgebraIso; inv f := f.toOrderedAlgebraIso.symm
  left_inv f := f.toOrderedAlgebraIso.symm_apply_apply
  right_inv f := f.toOrderedAlgebraIso.apply_symm_apply
  coe_injective' f g h₁ _ := by
    cases f with | mk f₀ => cases g with | mk g₀ =>
    have : f₀ = g₀ := DFunLike.coe_injective h₁; cases this; rfl

@[ext] theorem ext {f g : OmegaContinuousIso Sig A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Convert an $\omega$-continuous isomorphism to an $\omega$-continuous morphism. -/
def toOmegaContinuousHom (f : OmegaContinuousIso Sig A B) : OmegaContinuousHom Sig A B where
  toOrderedAlgebraHom := f.toOrderedAlgebraIso.toOrderedAlgebraHom
  map_isLUB' D _ _ _ u hu := by
    let e : A ≃o B := OrderIso.ofClass f.toOrderedAlgebraIso
    have heq :
        (f.toOrderedAlgebraIso.toOrderedAlgebraHom.toOrderHom.toFun '' D) = (e '' D) := rfl
    rw [heq]; exact (e.isLUB_image' (s := D) (x := u)).mpr hu

@[simp, grind =] theorem toOmegaContinuousHom_apply (f : OmegaContinuousIso Sig A B) (a : A) :
    f.toOmegaContinuousHom a = f a := rfl
variable (Sig A) in
/-- The identity $\omega$-continuous isomorphism. -/
def refl : OmegaContinuousIso Sig A A := ⟨OrderedAlgebraIso.refl Sig A⟩
@[simp, grind =] theorem refl_apply (a : A) : refl Sig A a = a := rfl
/-- Inverse of an $\omega$-continuous isomorphism. -/
def symm (f : OmegaContinuousIso Sig A B) : OmegaContinuousIso Sig B A :=
  ⟨f.toOrderedAlgebraIso.symm⟩
@[simp, grind =] theorem symm_apply_apply (f : OmegaContinuousIso Sig A B) (a : A) :
    f.symm (f a) = a := f.toOrderedAlgebraIso.symm_apply_apply a
@[simp, grind =] theorem apply_symm_apply (f : OmegaContinuousIso Sig A B) (b : B) :
    f (f.symm b) = b := f.toOrderedAlgebraIso.apply_symm_apply b
/-- Composition of $\omega$-continuous isomorphisms. -/
def trans (f : OmegaContinuousIso Sig A B) (g : OmegaContinuousIso Sig B C) :
    OmegaContinuousIso Sig A C := ⟨f.toOrderedAlgebraIso.trans g.toOrderedAlgebraIso⟩
@[simp, grind =] theorem trans_apply (f : OmegaContinuousIso Sig A B)
    (g : OmegaContinuousIso Sig B C) (a : A) : (f.trans g) a = g (f a) := rfl

end OmegaContinuousIso
end OmegaContinuousAlgebra

/-! ### Completion by ω-Ideals -/

section DownClosure
variable {P : Type v} [Preorder P]

/-- The downward closure $C\downarrow = \{ c \mid \exists a \in C,\; c \le a \}$ of $C$. -/
def downClosure (C : Set P) : Set P := { c | ∃ a ∈ C, c ≤ a }
/-- Definitional equation for `downClosure`. -/
theorem downClosure_def (C : Set P) : downClosure C = { c | ∃ a ∈ C, c ≤ a } := rfl
@[simp, grind =] theorem mem_downClosure {C : Set P} {c : P} :
    c ∈ downClosure C ↔ ∃ a ∈ C, c ≤ a := Iff.rfl
/-- Every set is contained in its downward closure. -/
theorem subset_downClosure (C : Set P) : C ⊆ downClosure C := fun a ha ↦ ⟨a, ha, le_rfl⟩
/-- `downClosure` is monotone under set inclusion. -/
theorem downClosure_mono {C D : Set P} (h : C ⊆ D) : downClosure C ⊆ downClosure D :=
  fun _ ⟨a, ha, hca⟩ ↦ ⟨a, h ha, hca⟩
/-- `downClosure C` is a lower set. -/
theorem isLowerSet_downClosure (C : Set P) : IsLowerSet (downClosure C) :=
  fun _ _ hxy ⟨a, ha, hya⟩ ↦ ⟨a, ha, hxy.trans hya⟩
@[simp] theorem downClosure_nonempty {C : Set P} : (downClosure C).Nonempty ↔ C.Nonempty :=
  ⟨fun ⟨_, a, ha, _⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, a, ha, le_rfl⟩⟩
/-- `downClosure C` is directed whenever `C` is directed. -/
theorem directedOn_downClosure {C : Set P} (hdir : DirectedOn (· ≤ ·) C) :
    DirectedOn (· ≤ ·) (downClosure C) := by
  rintro x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩
  obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
  exact ⟨c, ⟨c, hc, le_rfl⟩, hxa.trans hac, hyb.trans hbc⟩
@[simp] theorem downClosure_downClosure (C : Set P) :
    downClosure (downClosure C) = downClosure C := by
  ext x; simp only [mem_downClosure]
  exact ⟨fun ⟨_, ⟨a, ha, hya⟩, hxy⟩ ↦ ⟨a, ha, hxy.trans hya⟩,
    fun ⟨a, ha, hxa⟩ ↦ ⟨a, ⟨a, ha, le_rfl⟩, hxa⟩⟩
/-- The downward closure of a lower set is itself. -/
theorem downClosure_eq_self_of_isLowerSet {C : Set P} (hC : IsLowerSet C) :
    downClosure C = C := by
  ext x; exact ⟨fun ⟨_, ha, hxa⟩ ↦ hC hxa ha, fun hx ↦ ⟨x, hx, le_rfl⟩⟩
@[simp] theorem downClosure_singleton (a : P) : downClosure ({a} : Set P) = Set.Iic a := by
  ext x; simp [downClosure]
/-- A downward closure is contained in a lower set iff the generating set is. -/
theorem downClosure_subset_iff_of_isLowerSet {C D : Set P} (hD : IsLowerSet D) :
    downClosure C ⊆ D ↔ C ⊆ D :=
  ⟨fun h ↦ (subset_downClosure C).trans h, fun h _ ⟨_, ha, hxa⟩ ↦ hD hxa (h ha)⟩
/-- Upper bounds of `downClosure C` coincide with upper bounds of `C`. -/
theorem upperBounds_downClosure (C : Set P) : upperBounds (downClosure C) = upperBounds C := by
  ext u; exact ⟨fun hu a ha ↦ hu (subset_downClosure C ha),
    fun hu _ ⟨a, ha, hxa⟩ ↦ hxa.trans (hu ha)⟩
/-- `IsLUB` is invariant under taking downward closure. -/
theorem isLUB_downClosure_iff {C : Set P} {u : P} : IsLUB (downClosure C) u ↔ IsLUB C u := by
  simp [IsLUB, upperBounds_downClosure]

end DownClosure

/-- An $\omega$-ideal of a partial order $P$ is an order ideal generated by a countable nonempty
directed subset of $P$. -/
structure OmegaIdeal (P : Type v) [PartialOrder P] extends Order.Ideal P where
  /-- Existence of a countable nonempty directed generating set. -/
  exists_countable_gen : ∃ C₀ : Set P, C₀.Nonempty ∧ C₀.Countable ∧ DirectedOn (· ≤ ·) C₀ ∧
    (toIdeal : Set P) = downClosure C₀

namespace OmegaIdeal
section Poset
variable {P : Type v} [PartialOrder P]

/-- Set-like membership for $\omega$-ideals. -/
instance instSetLike : SetLike (OmegaIdeal P) P where
  coe I := (I.toIdeal : Set P)
  coe_injective I J h := by
    cases I with | mk I₀ _ => cases J with | mk J₀ _ =>
    have : I₀ = J₀ := SetLike.coe_injective h; cases this; rfl

/-- Partial order on `OmegaIdeal P` given by set inclusion. -/
instance instPartialOrder : PartialOrder (OmegaIdeal P) := PartialOrder.ofSetLike (OmegaIdeal P)

@[ext] theorem ext {I J : OmegaIdeal P} (h : ∀ a, a ∈ I ↔ a ∈ J) : I = J := SetLike.ext h
@[simp] theorem coe_toIdeal (I : OmegaIdeal P) : (I.toIdeal : Set P) = (I : Set P) := rfl
/-- Inclusion characterization of order on `OmegaIdeal P`. -/
@[grind =] theorem le_iff {I J : OmegaIdeal P} : I ≤ J ↔ (I : Set P) ⊆ J := Iff.rfl
/-- An $\omega$-ideal is downward closed. -/
protected theorem lower (I : OmegaIdeal P) : IsLowerSet (I : Set P) := I.toIdeal.lower
/-- An $\omega$-ideal is nonempty. -/
protected theorem nonempty (I : OmegaIdeal P) : (I : Set P).Nonempty := I.toIdeal.nonempty
/-- An $\omega$-ideal is directed. -/
protected theorem directed (I : OmegaIdeal P) : DirectedOn (· ≤ ·) (I : Set P) := I.toIdeal.directed

/-- Construct an $\omega$-ideal from any countable nonempty directed subset $C_0 \subseteq P$. -/
def ofCountableDirected (C₀ : Set P) (hne : C₀.Nonempty) (hcnt : C₀.Countable)
    (hdir : DirectedOn (· ≤ ·) C₀) : OmegaIdeal P where
  toIdeal := ⟨⟨downClosure C₀, isLowerSet_downClosure C₀⟩,
    downClosure_nonempty.mpr hne, directedOn_downClosure hdir⟩
  exists_countable_gen := ⟨C₀, hne, hcnt, hdir, rfl⟩

@[simp, grind =] theorem coe_ofCountableDirected (C₀ : Set P) (hne : C₀.Nonempty)
    (hcnt : C₀.Countable) (hdir : DirectedOn (· ≤ ·) C₀) :
    (ofCountableDirected C₀ hne hcnt hdir : Set P) = downClosure C₀ := rfl
@[simp, grind =] theorem mem_ofCountableDirected {C₀ : Set P} (hne : C₀.Nonempty)
    (hcnt : C₀.Countable) (hdir : DirectedOn (· ≤ ·) C₀) {x : P} :
    x ∈ ofCountableDirected C₀ hne hcnt hdir ↔ ∃ a ∈ C₀, x ≤ a := Iff.rfl

/-- The principal $\omega$-ideal $\downarrow\{a\}$ generated by $a \in P$. -/
def principal (a : P) : OmegaIdeal P where
  toIdeal := Order.Ideal.principal a
  exists_countable_gen := ⟨{a}, Set.singleton_nonempty a, Set.countable_singleton a,
    fun _ hx _ hy ↦ ⟨a, rfl, (Set.mem_singleton_iff.mp hx).le, (Set.mem_singleton_iff.mp hy).le⟩,
    by ext x; simp⟩

@[simp, grind =] theorem mem_principal {a x : P} : x ∈ principal a ↔ x ≤ a := Iff.rfl
/-- Carrier set of `principal a`. -/
theorem coe_principal (a : P) : (principal a : Set P) = Set.Iic a := rfl
@[simp, grind =] theorem principal_le_iff {a : P} {I : OmegaIdeal P} : principal a ≤ I ↔ a ∈ I :=
  ⟨fun h ↦ h (le_rfl : a ≤ a), fun ha _ hxa ↦ I.lower hxa ha⟩
/-- Order-embedding property of `principal`. -/
@[grind =] theorem principal_le_principal_iff {a b : P} :
    principal a ≤ principal b ↔ a ≤ b := principal_le_iff
/-- Principal embedding is injective. -/
theorem principal_injective : Function.Injective (principal (P := P)) := fun _ _ h ↦
  le_antisymm (principal_le_principal_iff.mp h.le) (principal_le_principal_iff.mp h.ge)

/-- Least element of `OmegaIdeal P` when `P` has a least element. -/
instance instOrderBot [OrderBot P] : OrderBot (OmegaIdeal P) where
  bot := principal ⊥
  bot_le I _ hx := by have hx' : _ = ⊥ := le_bot_iff.mp hx; subst hx'; exact I.toIdeal.bot_mem

@[simp] theorem bot_eq_principal [OrderBot P] : (⊥ : OmegaIdeal P) = principal (⊥ : P) := rfl
@[simp] theorem bot_mem [OrderBot P] (I : OmegaIdeal P) : ⊥ ∈ I := I.toIdeal.bot_mem

/-- The union of a countable nonempty directed family of $\omega$-ideals is an $\omega$-ideal. -/
noncomputable def dirUnion (𝒜 : Set (OmegaIdeal P)) (hne : 𝒜.Nonempty) (hcnt : 𝒜.Countable)
    (hdir : DirectedOn (· ≤ ·) 𝒜) : OmegaIdeal P := by
  classical
  let gen : OmegaIdeal P → Set P := fun I ↦ I.exists_countable_gen.choose
  have hgen : ∀ I : OmegaIdeal P, (gen I).Nonempty ∧ (gen I).Countable ∧
      DirectedOn (· ≤ ·) (gen I) ∧ (I : Set P) = downClosure (gen I) :=
    fun I ↦ I.exists_countable_gen.choose_spec
  let U : Set P := ⋃ I ∈ 𝒜, (I : Set P)
  let G : Set P := ⋃ I ∈ 𝒜, gen I
  have hU_eq : U = downClosure G := by
    ext x; constructor
    · intro hx; rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
      change x ∈ (I : Set P) at hxI; rw [(hgen I).2.2.2] at hxI
      rcases hxI with ⟨a, ha, hxa⟩; exact ⟨a, Set.mem_iUnion₂.mpr ⟨I, hI, ha⟩, hxa⟩
    · rintro ⟨a, ha, hxa⟩; rcases Set.mem_iUnion₂.mp ha with ⟨I, hI, haI⟩
      exact Set.mem_iUnion₂.mpr ⟨I, hI, I.lower hxa
        (by rw [(hgen I).2.2.2]; exact subset_downClosure (gen I) haI)⟩
  have hG_ne : G.Nonempty := by
    obtain ⟨I, hI⟩ := hne; obtain ⟨a, ha⟩ := (hgen I).1
    exact ⟨a, Set.mem_iUnion₂.mpr ⟨I, hI, ha⟩⟩
  have hG_dir : DirectedOn (· ≤ ·) G := by
    intro x hx y hy
    rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨J, hJ, hyJ⟩
    obtain ⟨K, hK, hIK, hJK⟩ := hdir I hI J hJ
    have hxI' : x ∈ (I : Set P) := by rw [(hgen I).2.2.2]; exact subset_downClosure _ hxI
    have hyJ' : y ∈ (J : Set P) := by rw [(hgen J).2.2.2]; exact subset_downClosure _ hyJ
    obtain ⟨z, hzK, hxz, hyz⟩ := K.directed x (hIK hxI') y (hJK hyJ')
    change z ∈ (K : Set P) at hzK; rw [(hgen K).2.2.2] at hzK
    rcases hzK with ⟨w, hw, hzw⟩
    exact ⟨w, Set.mem_iUnion₂.mpr ⟨K, hK, hw⟩, hxz.trans hzw, hyz.trans hzw⟩
  exact
    { toIdeal :=
        { carrier := U
          lower' := by rw [hU_eq]; exact isLowerSet_downClosure G
          nonempty' := by rw [hU_eq]; exact downClosure_nonempty.mpr hG_ne
          directed' := by rw [hU_eq]; exact directedOn_downClosure hG_dir }
      exists_countable_gen := ⟨G, hG_ne, hcnt.biUnion (fun I _ ↦ (hgen I).2.1), hG_dir, hU_eq⟩ }

@[simp, grind =] theorem coe_dirUnion (𝒜 : Set (OmegaIdeal P)) (hne : 𝒜.Nonempty)
    (hcnt : 𝒜.Countable) (hdir : DirectedOn (· ≤ ·) 𝒜) :
    (dirUnion 𝒜 hne hcnt hdir : Set P) = ⋃ I ∈ 𝒜, (I : Set P) := rfl

@[simp, grind =] theorem mem_dirUnion {𝒜 : Set (OmegaIdeal P)} (hne : 𝒜.Nonempty)
    (hcnt : 𝒜.Countable) (hdir : DirectedOn (· ≤ ·) 𝒜) {x : P} :
    x ∈ dirUnion 𝒜 hne hcnt hdir ↔ ∃ I ∈ 𝒜, x ∈ I := by
  change x ∈ ⋃ I ∈ 𝒜, (I : Set P) ↔ _; simp

/-- `dirUnion 𝒜` is the least upper bound of `𝒜` in `OmegaIdeal P`. -/
theorem isLUB_dirUnion {𝒜 : Set (OmegaIdeal P)} (hne : 𝒜.Nonempty) (hcnt : 𝒜.Countable)
    (hdir : DirectedOn (· ≤ ·) 𝒜) : IsLUB 𝒜 (dirUnion 𝒜 hne hcnt hdir) := by
  refine ⟨fun I hI _ hx ↦ (mem_dirUnion hne hcnt hdir).mpr ⟨I, hI, hx⟩, fun _ hJ _ hx ↦ ?_⟩
  rcases (mem_dirUnion hne hcnt hdir).mp hx with ⟨I, hI, hxI⟩; exact hJ hI hxI

/-- The poset of $\omega$-ideals $I_\omega(P)$ is $\omega$-chain complete. -/
instance instIsOmegaChainComplete : Order.IsOmegaChainComplete (OmegaIdeal P) :=
  isOmegaChainComplete_of_countable_directedOn fun 𝒜 hne hcnt hdir ↦
    ⟨dirUnion 𝒜 hne hcnt hdir, isLUB_dirUnion hne hcnt hdir⟩

/-- The chosen countable directed supremum in `OmegaIdeal P` equals `dirUnion`. -/
theorem omegaDirSup_eq_dirUnion {𝒜 : Set (OmegaIdeal P)} (hne : 𝒜.Nonempty) (hcnt : 𝒜.Countable)
    (hdir : DirectedOn (· ≤ ·) 𝒜) : omegaDirSup 𝒜 hne hcnt hdir = dirUnion 𝒜 hne hcnt hdir :=
  omegaDirSup_eq_of_isLUB hne hcnt hdir (isLUB_dirUnion hne hcnt hdir)

/-- Every $\omega$-ideal is the least upper bound of the principal ideals of its generating set. -/
theorem isLUB_principal_image_of_eq_downClosure {I : OmegaIdeal P} {C₀ : Set P}
    (hI : (I : Set P) = downClosure C₀) : IsLUB (principal '' C₀) I := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩; rw [principal_le_iff]; change a ∈ (I : Set P)
    rw [hI]; exact subset_downClosure C₀ ha
  · intro J hJ x hx; change x ∈ (I : Set P) at hx; rw [hI] at hx
    rcases hx with ⟨a, ha, hxa⟩; exact J.lower hxa (principal_le_iff.mp (hJ ⟨a, ha, rfl⟩))

end Poset

section Algebra
variable {Sig : RankedAlphabet.{u}} {A : Type v} {B : Type w} [OrderedAlgebra Sig A]

/-- Pointwise image of an operation $f \in \Sigma_n$ on a tuple of subsets. -/
def opImage {n : ℕ} (f : Sig.ops n) (D : Fin n → Set A) : Set A :=
  { y | ∃ a : Fin n → A, (∀ i, a i ∈ D i) ∧ y = OrderedAlgebra.op f a }

/-- Nonemptiness of `opImage` on nonempty argument sets. -/
theorem opImage_nonempty {n : ℕ} (f : Sig.ops n) {D : Fin n → Set A}
    (hne : ∀ i, (D i).Nonempty) : (opImage f D).Nonempty := by
  choose a ha using hne; exact ⟨OrderedAlgebra.op f a, a, ha, rfl⟩

/-- Countability of `opImage` on countable argument sets. -/
theorem opImage_countable {n : ℕ} (f : Sig.ops n) {D : Fin n → Set A}
    (hcnt : ∀ i, (D i).Countable) : (opImage f D).Countable := by
  have : ∀ i, Countable (D i) := fun i ↦ (hcnt i).to_subtype
  let g : (∀ i : Fin n, D i) → A := fun a ↦ OrderedAlgebra.op f (fun i ↦ (a i).1)
  refine (Set.countable_range g).mono ?_
  rintro _ ⟨a, ha, rfl⟩; exact ⟨fun i ↦ ⟨a i, ha i⟩, rfl⟩

/-- Directedness of `opImage` on directed argument sets. -/
theorem opImage_directed {n : ℕ} (f : Sig.ops n) {D : Fin n → Set A}
    (hdir : ∀ i, DirectedOn (· ≤ ·) (D i)) : DirectedOn (· ≤ ·) (opImage f D) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  choose c hc hac hbc using fun i ↦ hdir i (a i) (ha i) (b i) (hb i)
  exact ⟨OrderedAlgebra.op f c, ⟨c, hc, rfl⟩,
    OrderedAlgebra.op_mono f hac, OrderedAlgebra.op_mono f hbc⟩

/-- Interpretation of an $n$-ary operation on `OmegaIdeal A`. -/
noncomputable def op {n : ℕ} (f : Sig.ops n) (C : Fin n → OmegaIdeal A) : OmegaIdeal A := by
  classical
  let G : Fin n → Set A := fun i ↦ (C i).exists_countable_gen.choose
  have hG : ∀ i, (G i).Nonempty ∧ (G i).Countable ∧ DirectedOn (· ≤ ·) (G i) ∧
      ((C i : OmegaIdeal A) : Set A) = downClosure (G i) :=
    fun i ↦ (C i).exists_countable_gen.choose_spec
  let S : Set A := opImage f (fun i ↦ (C i : Set A))
  have hS_eq : downClosure S = downClosure (opImage f G) := by
    ext x; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
      have ha' : ∀ i, ∃ b ∈ G i, a i ≤ b := fun i ↦ by
        have hi : a i ∈ ((C i : OmegaIdeal A) : Set A) := ha i
        rw [(hG i).2.2.2] at hi; exact hi
      choose b hb hab using ha'
      exact ⟨OrderedAlgebra.op f b, ⟨b, hb, rfl⟩, hxa.trans (OrderedAlgebra.op_mono f hab)⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
      have ha' : ∀ i, a i ∈ ((C i : OmegaIdeal A) : Set A) := fun i ↦ by
        rw [(hG i).2.2.2]; exact subset_downClosure (G i) (ha i)
      exact ⟨OrderedAlgebra.op f a, ⟨a, ha', rfl⟩, hxa⟩
  exact
    { toIdeal :=
        { carrier := downClosure S
          lower' := isLowerSet_downClosure S
          nonempty' := downClosure_nonempty.mpr (opImage_nonempty f (fun i ↦ (C i).nonempty))
          directed' := directedOn_downClosure (opImage_directed f (fun i ↦ (C i).directed)) }
      exists_countable_gen :=
        ⟨opImage f G, opImage_nonempty f (fun i ↦ (hG i).1),
         opImage_countable f (fun i ↦ (hG i).2.1), opImage_directed f (fun i ↦ (hG i).2.2.1),
         hS_eq⟩ }

/-- Ordered algebra instance on `OmegaIdeal A`. -/
noncomputable instance instOrderedAlgebra : OrderedAlgebra Sig (OmegaIdeal A) where
  op := op
  op_mono f _ _ hCD _ hx := by
    rcases hx with ⟨_, ⟨a, ha, rfl⟩, hxa⟩
    exact ⟨OrderedAlgebra.op f a, ⟨a, fun i ↦ hCD i (ha i), rfl⟩, hxa⟩

@[simp, grind =] theorem mem_op {n : ℕ} (f : Sig.ops n) (C : Fin n → OmegaIdeal A) {x : A} :
    x ∈ OrderedAlgebra.op f C ↔
      ∃ a : Fin n → A, (∀ i, a i ∈ C i) ∧ x ≤ OrderedAlgebra.op f a := by
  change x ∈ downClosure (opImage f (fun i ↦ (C i : Set A))) ↔ _
  exact ⟨fun ⟨_, ⟨a, ha, h⟩, hxa⟩ ↦ ⟨a, ha, h ▸ hxa⟩,
    fun ⟨a, ha, hxa⟩ ↦ ⟨OrderedAlgebra.op f a, ⟨a, ha, rfl⟩, hxa⟩⟩

/-- `OmegaIdeal A` is an $\omega$-continuous $\Sigma$-algebra. -/
instance instIsOmegaContinuousAlgebra : IsOmegaContinuousAlgebra Sig (OmegaIdeal A) where
  map_op_isLUB f D hne hcnt hdir u hu := by
    have hu_eq : ∀ i, u i = dirUnion (D i) (hne i) (hcnt i) (hdir i) :=
      fun i ↦ (hu i).unique (isLUB_dirUnion (hne i) (hcnt i) (hdir i))
    constructor
    · rintro _ ⟨a, ha, rfl⟩; exact OrderedAlgebra.op_mono f (fun i ↦ (hu i).1 (ha i))
    · intro J hJ x hx
      rcases (mem_op f u).mp hx with ⟨a, ha, hxa⟩
      have ha' : ∀ i, ∃ I ∈ D i, a i ∈ I := fun i ↦
        (mem_dirUnion (hne i) (hcnt i) (hdir i)).mp (hu_eq i ▸ ha i)
      choose I hID haI using ha'
      exact hJ ⟨I, hID, rfl⟩ ((mem_op f I).mpr ⟨a, haI, hxa⟩)

variable (Sig A) in
/-- The principal embedding $a \mapsto \{a\}\downarrow$ as an ordered algebra morphism. -/
def principalHom : OrderedAlgebraHom Sig A (OmegaIdeal A) where
  toOrderHom := ⟨principal, fun _ _ h ↦ principal_le_principal_iff.mpr h⟩
  map_bot' := rfl
  map_op' f a := by
    ext x; simp only [mem_principal, mem_op]
    exact ⟨fun hx ↦ ⟨a, fun _ ↦ le_rfl, hx⟩,
      fun ⟨_, hb, hxb⟩ ↦ hxb.trans (OrderedAlgebra.op_mono f hb)⟩

@[simp, grind =] theorem principalHom_apply (a : A) : principalHom Sig A a = principal a := rfl

/-- Order-embedding property of `principalHom`. -/
@[grind =] theorem principalHom_le_iff {a b : A} :
    principalHom Sig A a ≤ principalHom Sig A b ↔ a ≤ b := principal_le_principal_iff

/-- `principalHom` is injective. -/
theorem principalHom_injective : Function.Injective (principalHom Sig A) := principal_injective

section UniversalProperty
variable [OrderedAlgebra Sig B] [IsOmegaContinuousAlgebra Sig B]

/-- Value of the canonical extension of $h : A \to B$ on $I \in I_\omega(A)$. -/
noncomputable def liftFun (h : OrderedAlgebraHom Sig A B) (I : OmegaIdeal A) : B :=
  let hspec := I.exists_countable_gen.choose_spec
  omegaDirSup (h '' I.exists_countable_gen.choose) (hspec.1.image h) (hspec.2.1.image h) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hspec.2.2.1 x hx y hy
    exact ⟨h z, ⟨z, hz, rfl⟩, h.monotone hxz, h.monotone hyz⟩)

/-- `liftFun h I` is the least upper bound of `h '' I` in $B$. -/
theorem isLUB_liftFun (h : OrderedAlgebraHom Sig A B) (I : OmegaIdeal A) :
    IsLUB (h '' (I : Set A)) (liftFun h I) := by
  let C₀ := I.exists_countable_gen.choose
  have hspec := I.exists_countable_gen.choose_spec
  have hdir_img : DirectedOn (· ≤ ·) (h '' C₀) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hspec.2.2.1 x hx y hy
    exact ⟨h z, ⟨z, hz, rfl⟩, h.monotone hxz, h.monotone hyz⟩
  have hC₀_lub : IsLUB (h '' C₀) (liftFun h I) :=
    isLUB_omegaDirSup (hspec.1.image h) (hspec.2.1.image h) hdir_img
  refine ⟨?_, fun b hb ↦ hC₀_lub.2 ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; have hx' : x ∈ (I.toIdeal : Set A) := hx; rw [hspec.2.2.2] at hx'
    rcases hx' with ⟨a, ha, hxa⟩; exact (h.monotone hxa).trans (hC₀_lub.1 ⟨a, ha, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩; refine hb ⟨a, ?_, rfl⟩
    change a ∈ (I.toIdeal : Set A); rw [hspec.2.2.2]; exact subset_downClosure C₀ ha

/-- `liftFun h I` is also the least upper bound of `h '' C₀` whenever `I = downClosure C₀`. -/
theorem isLUB_liftFun_of_eq_downClosure (h : OrderedAlgebraHom Sig A B) {I : OmegaIdeal A}
    {C₀ : Set A} (hI : (I : Set A) = downClosure C₀) : IsLUB (h '' C₀) (liftFun h I) := by
  have hI_lub := isLUB_liftFun h I
  refine ⟨?_, fun b hb ↦ hI_lub.2 ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hI_lub.1 ⟨a, by rw [hI]; exact subset_downClosure C₀ ha, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩; change x ∈ (I : Set A) at hx; rw [hI] at hx
    rcases hx with ⟨a, ha, hxa⟩; exact (h.monotone hxa).trans (hb ⟨a, ha, rfl⟩)

@[simp, grind =] theorem liftFun_principal (h : OrderedAlgebraHom Sig A B) (a : A) :
    liftFun h (principal a) = h a := by
  have h1 : IsLUB (h '' ({a} : Set A)) (liftFun h (principal a)) :=
    isLUB_liftFun_of_eq_downClosure h (by ext x; simp)
  exact h1.unique (by simp [Set.image_singleton])

/-- `liftFun h` is monotone. -/
theorem liftFun_mono (h : OrderedAlgebraHom Sig A B) : Monotone (liftFun h) := fun _ J hIJ ↦
  (isLUB_liftFun h _).2 (fun _ ⟨a, ha, hx⟩ ↦ hx ▸ (isLUB_liftFun h J).1 ⟨a, hIJ ha, rfl⟩)

/-- `liftFun h` commutes with every operation in $\Sigma$. -/
theorem liftFun_op (h : OrderedAlgebraHom Sig A B) {n : ℕ} (f : Sig.ops n)
    (C : Fin n → OmegaIdeal A) :
    liftFun h (OrderedAlgebra.op f C) = OrderedAlgebra.op f (fun i ↦ liftFun h (C i)) := by
  let G : Fin n → Set A := fun i ↦ (C i).exists_countable_gen.choose
  have hG : ∀ i, (G i).Nonempty ∧ (G i).Countable ∧ DirectedOn (· ≤ ·) (G i) ∧
      ((C i : OmegaIdeal A) : Set A) = downClosure (G i) :=
    fun i ↦ (C i).exists_countable_gen.choose_spec
  let D : Fin n → Set B := fun i ↦ h '' G i
  have hD_dir : ∀ i, DirectedOn (· ≤ ·) (D i) := fun i ↦ by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := (hG i).2.2.1 x hx y hy
    exact ⟨h z, ⟨z, hz, rfl⟩, h.monotone hxz, h.monotone hyz⟩
  have hRHS := IsOmegaContinuousAlgebra.map_op_isLUB f D (fun i ↦ (hG i).1.image h)
    (fun i ↦ (hG i).2.1.image h) hD_dir _
    (fun i ↦ isLUB_liftFun_of_eq_downClosure h (hG i).2.2.2)
  have hset : { y | ∃ b : Fin n → B, (∀ i, b i ∈ D i) ∧ y = OrderedAlgebra.op f b } =
      h '' opImage f G := by
    ext y; constructor
    · rintro ⟨b, hb, rfl⟩; choose a ha hab using hb
      refine ⟨OrderedAlgebra.op f a, ⟨a, ha, rfl⟩, ?_⟩
      rw [h.map_op]; congr 1; funext i; exact hab i
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨fun i ↦ h (a i), fun i ↦ ⟨a i, ha i, rfl⟩, h.map_op f a⟩
  rw [hset] at hRHS
  have hC_gen : ((OrderedAlgebra.op f C : OmegaIdeal A) : Set A) = downClosure (opImage f G) := by
    ext x; simp only [SetLike.mem_coe, mem_op, mem_downClosure, opImage]; constructor
    · rintro ⟨a, ha, hxa⟩
      have ha' : ∀ i, ∃ b ∈ G i, a i ≤ b := fun i ↦ by
        have hi : a i ∈ ((C i : OmegaIdeal A) : Set A) := ha i
        rw [(hG i).2.2.2] at hi; exact hi
      choose b hb hab using ha'
      exact ⟨OrderedAlgebra.op f b, ⟨b, hb, rfl⟩, hxa.trans (OrderedAlgebra.op_mono f hab)⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
      exact ⟨a, fun i ↦ by
        change a i ∈ ((C i : OmegaIdeal A) : Set A)
        rw [(hG i).2.2.2]; exact subset_downClosure (G i) (ha i), hxa⟩
  exact (isLUB_liftFun_of_eq_downClosure h hC_gen).unique hRHS

/-- `liftFun h` preserves countable nonempty directed suprema. -/
theorem liftFun_isLUB (h : OrderedAlgebraHom Sig A B) {𝒜 : Set (OmegaIdeal A)} (hne : 𝒜.Nonempty)
    (hcnt : 𝒜.Countable) (hdir : DirectedOn (· ≤ ·) 𝒜) {U : OmegaIdeal A} (hU : IsLUB 𝒜 U) :
    IsLUB (liftFun h '' 𝒜) (liftFun h U) := by
  have hU_eq : U = dirUnion 𝒜 hne hcnt hdir := hU.unique (isLUB_dirUnion hne hcnt hdir)
  refine ⟨by rintro _ ⟨I, hI, rfl⟩; exact liftFun_mono h (hU.1 hI), fun b hb ↦ ?_⟩
  apply (isLUB_liftFun h U).2; rintro _ ⟨a, ha, rfl⟩
  rcases (mem_dirUnion hne hcnt hdir).mp (hU_eq ▸ ha) with ⟨I, hI, haI⟩
  exact ((isLUB_liftFun h I).1 ⟨a, haI, rfl⟩).trans (hb ⟨I, hI, rfl⟩)

/-- Canonical extension of $h : A \to B$ to an $\omega$-continuous morphism
$I_\omega(A) \to B$. -/
noncomputable def lift (h : OrderedAlgebraHom Sig A B) :
    OmegaContinuousHom Sig (OmegaIdeal A) B where
  toOrderedAlgebraHom :=
    { toOrderHom := ⟨liftFun h, liftFun_mono h⟩
      map_bot' := by change liftFun h (principal ⊥) = ⊥; rw [liftFun_principal, h.map_bot]
      map_op' := liftFun_op h }
  map_isLUB' _ hne hcnt hdir _ hU := liftFun_isLUB h hne hcnt hdir hU

/-- Definitional evaluation of `OmegaIdeal.lift`. -/
theorem lift_def (h : OrderedAlgebraHom Sig A B) (I : OmegaIdeal A) :
    lift h I = liftFun h I := rfl

@[simp, grind =] theorem lift_principal (h : OrderedAlgebraHom Sig A B) (a : A) :
    lift h (principal a) = h a := liftFun_principal h a

@[simp] theorem lift_comp_principalHom (h : OrderedAlgebraHom Sig A B) :
    (lift h).toOrderedAlgebraHom.comp (principalHom Sig A) = h := by
  ext a; exact lift_principal h a

omit [IsOmegaContinuousAlgebra Sig B] in
/-- Uniqueness of $\omega$-continuous morphisms out of `OmegaIdeal A` determined on principal
ideals. -/
theorem hom_ext {g₁ g₂ : OmegaContinuousHom Sig (OmegaIdeal A) B}
    (h : ∀ a, g₁ (principal a) = g₂ (principal a)) : g₁ = g₂ := by
  ext I; obtain ⟨C₀, hne, hcnt, hdir, hI⟩ := I.exists_countable_gen
  have hP_dir : DirectedOn (· ≤ ·) (principal '' C₀) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨principal z, ⟨z, hz, rfl⟩,
      principal_le_principal_iff.mpr hxz, principal_le_principal_iff.mpr hyz⟩
  have hI_lub : IsLUB (principal '' C₀) I := isLUB_principal_image_of_eq_downClosure hI
  have h1 := g₁.map_isLUB (hne.image _) (hcnt.image _) hP_dir hI_lub
  have h2 := g₂.map_isLUB (hne.image _) (hcnt.image _) hP_dir hI_lub
  have himg : g₁ '' (principal '' C₀) = g₂ '' (principal '' C₀) := by
    ext b; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨a, ha, hb⟩ ↦ ⟨a, ha, by rw [← hb, h a]⟩,
      fun ⟨a, ha, hb⟩ ↦ ⟨a, ha, by rw [← hb, h a]⟩⟩
  rw [himg] at h1; exact h1.unique h2

/-- Free completion universal property of $I_\omega(A)$: ordered algebra morphisms $A \to B$ into
an $\omega$-continuous algebra $B$ correspond bijectively to $\omega$-continuous morphisms
$I_\omega(A) \to B$. -/
noncomputable def liftEquiv :
    OrderedAlgebraHom Sig A B ≃ OmegaContinuousHom Sig (OmegaIdeal A) B where
  toFun := lift; invFun g := g.toOrderedAlgebraHom.comp (principalHom Sig A)
  left_inv h := lift_comp_principalHom h; right_inv _ := hom_ext (fun _ ↦ by simp)

@[simp, grind =] theorem liftEquiv_apply (h : OrderedAlgebraHom Sig A B) (I : OmegaIdeal A) :
    liftEquiv h I = lift h I := rfl

@[simp, grind =] theorem liftEquiv_symm_apply (g : OmegaContinuousHom Sig (OmegaIdeal A) B)
    (a : A) : liftEquiv.symm g a = g (principal a) := rfl

end UniversalProperty
end Algebra
end OmegaIdeal

end Papers.arxiv_1612_02106
