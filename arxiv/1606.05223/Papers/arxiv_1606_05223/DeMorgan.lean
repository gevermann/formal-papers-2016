module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Birkedal, Aleš Bizjak, Ranald
   Clouston, Hans Bugge Grathwohl, Bas Spitters, Andrea Vezzosi, "Guarded Cubical Type Theory:
   Path Equality for Guarded Recursion", arXiv:1606.05223, https://arxiv.org/abs/1606.05223.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Hom.BoundedLattice

/-!
# De Morgan Algebras, Free De Morgan Algebras, and the Category of Cubes

This module formalizes De Morgan algebras, free De Morgan algebras `FreeDeMorgan I`, the
finitary disjunction property, the category of cubes `Cube`, and the cubical interval presheaf
`cubeInterval` from Section 2.1 and Section 3 of Birkedal et al., *Guarded Cubical Type Theory:
Path Equality for Guarded Recursion* (`arXiv:1606.05223`).

## Main definitions

- `DeMorganAlgebra`: bounded distributive lattice equipped with a De Morgan involution `dmRev`.
- `DeMorganHom`: homomorphisms of De Morgan algebras.
- `HasDisjunctionProperty`: the finitary disjunction property `(a ⊔ b = ⊤ → a = ⊤ ∨ b = ⊤) ∧ ⊥ ≠ ⊤`.
- `FreeDeMorgan`: the free De Morgan algebra on a generator type `I`, realized via monotone
  Boolean functions on literals `I ⊕ I`.
- `Cube`: the category of cubes (opposite of the Kleisli category of `FreeDeMorgan` on finite
  sets of names `Finset ℕ`).
- `cubeInterval`: the representable interval presheaf `Cubeᵒᵖ ⥤ Type 0`.

## Main results

- `freeDeMorganEquiv`: universal property `DeMorganHom (FreeDeMorgan I) D ≃ (I → D)` for finite `I`.
- `freeDeMorgan_hasDisjunctionProperty`: `FreeDeMorgan I` satisfies the finitary disjunction
  property.
- `cubeIntervalIsoYoneda`: `yoneda.obj (Cube.singleton 0) ≅ cubeInterval`.
-/

public section

namespace Papers.arxiv_1606_05223

open CategoryTheory

/-! ### De Morgan Algebras -/

/-- A De Morgan algebra is a bounded distributive lattice equipped with an involution `dmRev`
(written `1 - r` in cubical type theory) satisfying the De Morgan laws. -/
class DeMorganAlgebra (α : Type*) extends DistribLattice α, BoundedOrder α where
  /-- The De Morgan involution (`1 - r`). -/
  dmRev : α → α
  /-- Double involution law: `1 - (1 - a) = a`. -/
  dmRev_dmRev : ∀ a : α, dmRev (dmRev a) = a
  /-- De Morgan law for joins: `1 - (a ⊔ b) = (1 - a) ⊓ (1 - b)`. -/
  dmRev_sup : ∀ a b : α, dmRev (a ⊔ b) = dmRev a ⊓ dmRev b
  /-- De Morgan law for meets: `1 - (a ⊓ b) = (1 - a) ⊔ (1 - b)`. -/
  dmRev_inf : ∀ a b : α, dmRev (a ⊓ b) = dmRev a ⊔ dmRev b

export DeMorganAlgebra (dmRev dmRev_dmRev dmRev_sup dmRev_inf)

section DeMorganBasic

variable {α : Type*} [DeMorganAlgebra α]

/-- The De Morgan involution reverses the lattice order. -/
theorem dmRev_le_dmRev_iff {a b : α} : dmRev a ≤ dmRev b ↔ b ≤ a := by
  have forward : ∀ x y : α, x ≤ y → dmRev y ≤ dmRev x := fun x y h ↦ by
    have hsup : x ⊔ y = y := sup_eq_right.mpr h
    have hrev : dmRev x ⊓ dmRev y = dmRev y := by
      rw [← dmRev_sup, hsup]
    exact le_of_inf_eq (inf_comm (dmRev y) (dmRev x) ▸ hrev)
  exact ⟨fun h ↦ by simpa [dmRev_dmRev] using forward _ _ h, fun h ↦ forward _ _ h⟩

/-- `dmRev` is antitone. -/
theorem dmRev_antitone : Antitone (dmRev (α := α)) :=
  fun _ _ h ↦ dmRev_le_dmRev_iff.mpr h

/-- `dmRev ⊥ = ⊤`. -/
@[simp]
theorem dmRev_bot : dmRev (⊥ : α) = ⊤ :=
  top_unique <| by
    have h := dmRev_le_dmRev_iff.mpr (bot_le : (⊥ : α) ≤ dmRev (⊤ : α))
    rwa [dmRev_dmRev] at h

/-- `dmRev ⊤ = ⊥`. -/
@[simp]
theorem dmRev_top : dmRev (⊤ : α) = ⊥ := by
  have h := congrArg dmRev (dmRev_bot (α := α))
  rw [dmRev_dmRev] at h
  exact h.symm

end DeMorganBasic

/-- The finitary disjunction property for a De Morgan algebra (Section 3.1):
`(a ⊔ b = ⊤ → a = ⊤ ∨ b = ⊤) ∧ ⊥ ≠ ⊤`. -/
@[expose]
def HasDisjunctionProperty (α : Type*) [DeMorganAlgebra α] : Prop :=
  (∀ a b : α, a ⊔ b = ⊤ → a = ⊤ ∨ b = ⊤) ∧ (⊥ : α) ≠ ⊤

theorem HasDisjunctionProperty.sup_eq_top {α : Type*} [DeMorganAlgebra α]
    (h : HasDisjunctionProperty α) {a b : α} (hab : a ⊔ b = ⊤) : a = ⊤ ∨ b = ⊤ :=
  h.1 a b hab

theorem HasDisjunctionProperty.bot_ne_top {α : Type*} [DeMorganAlgebra α]
    (h : HasDisjunctionProperty α) : (⊥ : α) ≠ ⊤ :=
  h.2

/-- A homomorphism of De Morgan algebras is a bounded lattice homomorphism preserving `dmRev`. -/
@[ext]
structure DeMorganHom (α β : Type*) [DeMorganAlgebra α] [DeMorganAlgebra β]
    extends BoundedLatticeHom α β where
  /-- Preservation of the De Morgan involution. -/
  map_dmRev' : ∀ a : α, toFun (dmRev a) = dmRev (toFun a)

namespace DeMorganHom

/-- Identity De Morgan algebra homomorphism. -/
@[expose]
def id (α : Type*) [DeMorganAlgebra α] : DeMorganHom α α where
  toBoundedLatticeHom := BoundedLatticeHom.id α
  map_dmRev' _ := rfl

variable {α β γ : Type*} [DeMorganAlgebra α] [DeMorganAlgebra β] [DeMorganAlgebra γ]

instance : FunLike (DeMorganHom α β) α β where
  coe f := f.toBoundedLatticeHom.toFun
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

/-- Coercion of `DeMorganHom` agrees with its underlying `BoundedLatticeHom`. -/
@[simp]
theorem coe_toBoundedLatticeHom (f : DeMorganHom α β) :
    (f.toBoundedLatticeHom : α → β) = f := rfl

/-- A `DeMorganHom` preserves `dmRev`. -/
@[simp]
theorem map_dmRev (f : DeMorganHom α β) (a : α) : f (dmRev a) = dmRev (f a) :=
  f.map_dmRev' a

/-- A `DeMorganHom` preserves joins. -/
@[simp]
theorem map_sup (f : DeMorganHom α β) (a b : α) : f (a ⊔ b) = f a ⊔ f b :=
  f.toBoundedLatticeHom.map_sup' a b

/-- A `DeMorganHom` preserves meets. -/
@[simp]
theorem map_inf (f : DeMorganHom α β) (a b : α) : f (a ⊓ b) = f a ⊓ f b :=
  f.toBoundedLatticeHom.map_inf' a b

/-- A `DeMorganHom` preserves `⊤`. -/
@[simp]
theorem map_top (f : DeMorganHom α β) : f ⊤ = ⊤ :=
  f.toBoundedLatticeHom.map_top'

/-- A `DeMorganHom` preserves `⊥`. -/
@[simp]
theorem map_bot (f : DeMorganHom α β) : f ⊥ = ⊥ :=
  f.toBoundedLatticeHom.map_bot'

/-- Composition of De Morgan algebra homomorphisms. -/
@[expose]
def comp (g : DeMorganHom β γ) (f : DeMorganHom α β) : DeMorganHom α γ where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_dmRev' a := by
    change g (f (dmRev a)) = dmRev (g (f a))
    rw [f.map_dmRev, g.map_dmRev]

@[simp]
theorem id_apply (a : α) : id α a = a := rfl

@[simp]
theorem comp_apply (g : DeMorganHom β γ) (f : DeMorganHom α β) (a : α) :
    comp g f a = g (f a) := rfl

/-- Extensionality for `DeMorganHom` via function values. -/
theorem coe_ext {f g : DeMorganHom α β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

end DeMorganHom

/-! ### Concrete Example: The Real Unit Interval `[0, 1]` -/

/-- The real unit interval `[0, 1] ⊆ ℝ` is a De Morgan algebra with `min`, `max`, and `1 - ·`
(Section 2.1 of `arXiv:1606.05223`). -/
@[instance_reducible]
noncomputable def unitIntervalDeMorgan : DeMorganAlgebra (Set.Icc (0 : ℝ) 1) where
  bot := ⟨0, le_rfl, zero_le_one⟩
  bot_le x := x.2.1
  top := ⟨1, zero_le_one, le_rfl⟩
  le_top x := x.2.2
  dmRev x := ⟨1 - x.1, sub_nonneg.mpr x.2.2, sub_le_self 1 x.2.1⟩
  dmRev_dmRev x := Subtype.ext (sub_sub_cancel 1 x.1)
  dmRev_sup x y := Subtype.ext (by
    change 1 - max x.1 y.1 = min (1 - x.1) (1 - y.1)
    by_cases h : x.1 ≤ y.1
    · rw [max_eq_right h, min_eq_right (sub_le_sub_left h 1)]
    · have h' : y.1 ≤ x.1 := le_of_not_ge h
      rw [max_eq_left h', min_eq_left (sub_le_sub_left h' 1)])
  dmRev_inf x y := Subtype.ext (by
    change 1 - min x.1 y.1 = max (1 - x.1) (1 - y.1)
    by_cases h : x.1 ≤ y.1
    · rw [min_eq_left h, max_eq_left (sub_le_sub_left h 1)]
    · have h' : y.1 ≤ x.1 := le_of_not_ge h
      rw [min_eq_right h', max_eq_right (sub_le_sub_left h' 1)])

/-! ### Free De Morgan Algebras -/

/-- The free De Morgan algebra `DM(I)` on a generator type `I`, represented as monotone Boolean
functions on the literal set `I ⊕ I` (positive literals `inl i` and negated literals `inr i`). -/
@[ext]
structure FreeDeMorgan (I : Type*) where
  /-- Underlying monotone Boolean evaluation function on literal assignments. -/
  toOrderHom : OrderHom ((I ⊕ I) → Bool) Bool

namespace FreeDeMorgan

variable {I J K : Type*}

instance : FunLike (FreeDeMorgan I) ((I ⊕ I) → Bool) Bool where
  coe r := r.toOrderHom.toFun
  coe_injective r s h := by
    cases r; cases s
    congr
    exact DFunLike.coe_injective h

/-- Monotonicity of evaluation of a free De Morgan algebra element. -/
theorem monotone (r : FreeDeMorgan I) : Monotone r :=
  r.toOrderHom.monotone'

/-- Swap positive and negative literals `inl i ↔ inr i`. -/
@[expose]
def flipLit : I ⊕ I → I ⊕ I
  | Sum.inl i => Sum.inr i
  | Sum.inr i => Sum.inl i

@[simp]
theorem flipLit_flipLit (l : I ⊕ I) : flipLit (flipLit l) = l := by
  cases l <;> rfl

/-- Dualize a literal valuation: `dualVal v l = !(v (flipLit l))`. -/
@[expose]
def dualVal (v : (I ⊕ I) → Bool) : (I ⊕ I) → Bool :=
  fun l ↦ !(v (flipLit l))

@[simp]
theorem dualVal_dualVal (v : (I ⊕ I) → Bool) : dualVal (dualVal v) = v := by
  funext l
  simp [dualVal]

theorem dualVal_antitone : Antitone (dualVal (I := I)) := by
  intro v w h l
  have hl : v (flipLit l) ≤ w (flipLit l) := h (flipLit l)
  cases hv : v (flipLit l) <;> cases hw : w (flipLit l) <;> simp_all [dualVal]

private theorem bool_eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
  cases b
  · exact absurd h (by decide)
  · rfl

instance : DeMorganAlgebra (FreeDeMorgan I) where
  le r s := ∀ v, r v ≤ s v
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 v := (h1 v).trans (h2 v)
  le_antisymm _ _ h1 h2 := DFunLike.ext _ _ fun v ↦ le_antisymm (h1 v) (h2 v)
  sup r s := ⟨⟨fun v ↦ r v || s v, fun v₁ v₂ h ↦ by
    have h1 := r.monotone h; have h2 := s.monotone h
    cases hr1 : r v₁ <;> cases hr2 : r v₂ <;> cases hs1 : s v₁ <;> cases hs2 : s v₂ <;>
      simp_all⟩⟩
  le_sup_left r s v := by change r v ≤ (r v || s v); cases r v <;> cases s v <;> decide
  le_sup_right r s v := by change s v ≤ (r v || s v); cases r v <;> cases s v <;> decide
  sup_le r s t hr hs v := by
    change (r v || s v) ≤ t v
    have h1 : r v ≤ t v := hr v
    have h2 : s v ≤ t v := hs v
    cases hr' : r v <;> cases hs' : s v <;> cases ht' : t v <;> simp_all
  inf r s := ⟨⟨fun v ↦ r v && s v, fun v₁ v₂ h ↦ by
    have h1 := r.monotone h; have h2 := s.monotone h
    cases hr1 : r v₁ <;> cases hr2 : r v₂ <;> cases hs1 : s v₁ <;> cases hs2 : s v₂ <;>
      simp_all⟩⟩
  inf_le_left r s v := by change (r v && s v) ≤ r v; cases r v <;> cases s v <;> decide
  inf_le_right r s v := by change (r v && s v) ≤ s v; cases r v <;> cases s v <;> decide
  le_inf r s t hr hs v := by
    change r v ≤ (s v && t v)
    have h1 : r v ≤ s v := hr v
    have h2 : r v ≤ t v := hs v
    cases hr' : r v <;> cases hs' : s v <;> cases ht' : t v <;> simp_all
  le_sup_inf r s t v := by
    change ((r v || s v) && (r v || t v)) ≤ (r v || (s v && t v))
    cases r v <;> cases s v <;> cases t v <;> decide
  bot := ⟨⟨fun _ ↦ false, fun _ _ _ ↦ le_rfl⟩⟩
  bot_le _ _ := Bool.false_le _
  top := ⟨⟨fun _ ↦ true, fun _ _ _ ↦ le_rfl⟩⟩
  le_top _ _ := Bool.le_true _
  dmRev r := ⟨⟨fun v ↦ !(r (dualVal v)), fun v₁ v₂ h ↦ by
    have h' : r (dualVal v₂) ≤ r (dualVal v₁) := r.monotone (dualVal_antitone h)
    cases h1 : r (dualVal v₁) <;> cases h2 : r (dualVal v₂) <;> simp_all⟩⟩
  dmRev_dmRev r := DFunLike.ext _ _ fun v ↦ by
    change (!(!(r (dualVal (dualVal v))))) = r v
    simp
  dmRev_sup r s := DFunLike.ext _ _ fun v ↦ by
    change (!(r (dualVal v) || s (dualVal v))) = ((!(r (dualVal v))) && (!(s (dualVal v))))
    exact Bool.not_or _ _
  dmRev_inf r s := DFunLike.ext _ _ fun v ↦ by
    change (!(r (dualVal v) && s (dualVal v))) = ((!(r (dualVal v))) || (!(s (dualVal v))))
    exact Bool.not_and _ _

@[simp]
theorem bot_apply (v : (I ⊕ I) → Bool) : (⊥ : FreeDeMorgan I) v = false := rfl

@[simp]
theorem top_apply (v : (I ⊕ I) → Bool) : (⊤ : FreeDeMorgan I) v = true := rfl

@[simp]
theorem sup_apply (r s : FreeDeMorgan I) (v : (I ⊕ I) → Bool) : (r ⊔ s) v = (r v || s v) := rfl

@[simp]
theorem inf_apply (r s : FreeDeMorgan I) (v : (I ⊕ I) → Bool) : (r ⊓ s) v = (r v && s v) := rfl

@[simp]
theorem dmRev_apply (r : FreeDeMorgan I) (v : (I ⊕ I) → Bool) :
    dmRev r v = !(r (dualVal v)) := rfl

/-- The generator inclusion `I → FreeDeMorgan I`. -/
@[expose]
def gen (i : I) : FreeDeMorgan I :=
  ⟨⟨fun v ↦ v (Sum.inl i), fun _ _ h ↦ h (Sum.inl i)⟩⟩

@[simp]
theorem gen_apply (i : I) (v : (I ⊕ I) → Bool) : gen i v = v (Sum.inl i) := rfl

theorem dualVal_apply (v : (I ⊕ I) → Bool) (l : I ⊕ I) : dualVal v l = !v (flipLit l) := rfl

theorem dmRev_gen_apply (i : I) (v : (I ⊕ I) → Bool) : dmRev (gen i) v = v (Sum.inr i) := by
  simp [dmRev_apply, gen_apply, dualVal, flipLit]

/-- Evaluation at the all-`false` valuation characterizes `⊤` in `FreeDeMorgan I`. -/
theorem eq_top_iff_eval_false (r : FreeDeMorgan I) :
    r = ⊤ ↔ r (fun _ ↦ false) = true := by
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hle : (fun _ : I ⊕ I ↦ false) ≤ v := fun _ ↦ Bool.false_le _
    have hm := r.monotone hle
    rw [h] at hm
    exact bool_eq_true_of_true_le hm

/-- `FreeDeMorgan I` satisfies the finitary disjunction property for every `I`. -/
theorem hasDisjunctionProperty (I : Type*) : HasDisjunctionProperty (FreeDeMorgan I) := by
  refine ⟨fun r s h ↦ ?_, ?_⟩
  · rw [eq_top_iff_eval_false, sup_apply, Bool.or_eq_true] at h
    exact h.imp (eq_top_iff_eval_false r).mpr (eq_top_iff_eval_false s).mpr
  · intro h
    have hval := congrArg (fun x : FreeDeMorgan I ↦ x (fun _ ↦ false)) h
    exact Bool.false_ne_true hval

/-- On any inhabited generator type, `gen i ⊓ dmRev (gen i) ≠ ⊥` (witnessing that
`FreeDeMorgan I` is not Boolean and `eqOne` is not injective). -/
theorem gen_inf_dmRev_ne_bot (i : I) : gen i ⊓ dmRev (gen i) ≠ ⊥ := by
  intro h
  have hval := congrArg (fun x : FreeDeMorgan I ↦ x (fun _ ↦ true)) h
  simp only [inf_apply, gen_apply, dmRev_gen_apply, bot_apply] at hval
  exact Bool.noConfusion hval

/-- Pullback of a literal valuation along a substitution `f : I → FreeDeMorgan J`. -/
@[expose]
def substVal (f : I → FreeDeMorgan J) (w : (J ⊕ J) → Bool) : (I ⊕ I) → Bool
  | Sum.inl i => f i w
  | Sum.inr i => dmRev (f i) w

theorem substVal_monotone (f : I → FreeDeMorgan J) : Monotone (substVal f) := by
  intro w₁ w₂ h l
  cases l with
  | inl i => exact (f i).monotone h
  | inr i => exact (dmRev (f i)).monotone h

theorem substVal_inl (f : I → FreeDeMorgan J) (w : (J ⊕ J) → Bool) (i : I) :
    substVal f w (Sum.inl i) = f i w := rfl

theorem substVal_inr (f : I → FreeDeMorgan J) (w : (J ⊕ J) → Bool) (i : I) :
    substVal f w (Sum.inr i) = dmRev (f i) w := rfl

theorem substVal_dualVal (f : I → FreeDeMorgan J) (w : (J ⊕ J) → Bool) :
    substVal f (dualVal w) = dualVal (substVal f w) := by
  funext l
  cases l with
  | inl i => simp [substVal, dualVal, flipLit]
  | inr i => simp [substVal, dualVal, flipLit]

/-- Kleisli extension `subst f : FreeDeMorgan I → FreeDeMorgan J` for `f : I → FreeDeMorgan J`. -/
@[expose]
def subst (f : I → FreeDeMorgan J) : DeMorganHom (FreeDeMorgan I) (FreeDeMorgan J) where
  toFun r := ⟨⟨fun w ↦ r (substVal f w), fun _ _ h ↦ r.monotone (substVal_monotone f h)⟩⟩
  map_sup' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_inf' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_top' := DFunLike.ext _ _ fun _ ↦ rfl
  map_bot' := DFunLike.ext _ _ fun _ ↦ rfl
  map_dmRev' r := DFunLike.ext _ _ fun w ↦ by
    change (!(r (dualVal (substVal f w)))) = (!(r (substVal f (dualVal w))))
    rw [substVal_dualVal]

@[simp]
theorem subst_apply (f : I → FreeDeMorgan J) (r : FreeDeMorgan I) (w : (J ⊕ J) → Bool) :
    subst f r w = r (substVal f w) := rfl

@[simp]
theorem subst_gen (f : I → FreeDeMorgan J) (i : I) : subst f (gen i) = f i :=
  DFunLike.ext _ _ fun _ ↦ rfl

@[simp]
theorem subst_id (r : FreeDeMorgan I) : subst gen r = r := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  have hw : substVal gen w = w := by
    funext l
    cases l with
    | inl i => rfl
    | inr i => exact dmRev_gen_apply i w
  simp [hw]

theorem subst_comp (g : J → FreeDeMorgan K) (f : I → FreeDeMorgan J) (r : FreeDeMorgan I) :
    subst g (subst f r) = subst (fun i ↦ subst g (f i)) r := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  have hw : substVal f (substVal g w) = substVal (fun i ↦ subst g (f i)) w := by
    funext l
    cases l with
    | inl i => rfl
    | inr i =>
      change dmRev (f i) (substVal g w) = dmRev (subst g (f i)) w
      rw [← (subst g).map_dmRev]
      rfl
  simp [hw]

/-! #### Universal Property on Finite Generator Types -/

section Universal

variable [Fintype I] {D : Type*} [DeMorganAlgebra D]

/-- Evaluate a literal `l : I ⊕ I` in `D` given generator images `f : I → D`. -/
@[expose]
def evalLit (f : I → D) : I ⊕ I → D
  | Sum.inl i => f i
  | Sum.inr i => dmRev (f i)

/-- The conjunctive clause associated to a valuation `v : (I ⊕ I) → Bool`. -/
noncomputable def clause (f : I → D) (v : (I ⊕ I) → Bool) : D :=
  let _ := Classical.decEq I
  (Finset.univ.filter fun l : I ⊕ I ↦ v l = true).inf (evalLit f)

private theorem clause_sup (f : I → D) (v w : (I ⊕ I) → Bool) :
    clause f (fun l ↦ v l || w l) = clause f v ⊓ clause f w := by
  classical
  unfold clause
  have hunion :
      (Finset.univ.filter fun l : I ⊕ I ↦ (v l || w l) = true) =
      (Finset.univ.filter fun l : I ⊕ I ↦ v l = true) ∪
      (Finset.univ.filter fun l : I ⊕ I ↦ w l = true) := by
    ext l
    simp [Bool.or_eq_true]
  rw [hunion, Finset.inf_union]

private theorem map_clause (φ : DeMorganHom (FreeDeMorgan I) D) (v : (I ⊕ I) → Bool) :
    φ (clause gen v) = clause (fun i ↦ φ (gen i)) v := by
  classical
  unfold clause
  induction (Finset.univ.filter fun l : I ⊕ I ↦ v l = true) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.inf_insert, φ.map_inf, ih]
    congr 1
    cases a with
    | inl i => rfl
    | inr i =>
      change φ (dmRev (gen i)) = dmRev (φ (gen i))
      exact φ.map_dmRev (gen i)

private theorem inf_finset_sup {β : Type*} (a : D) (s : Finset β) (f : β → D) :
    a ⊓ s.sup f = s.sup (fun b ↦ a ⊓ f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

private theorem finset_sup_inf {β : Type*} (s : Finset β) (f : β → D) (a : D) :
    s.sup f ⊓ a = s.sup (fun b ↦ f b ⊓ a) := by
  rw [inf_comm, inf_finset_sup]
  congr 1
  funext b
  exact inf_comm _ _

private theorem dnf_eq [DecidableEq I] (r : FreeDeMorgan I) :
    r = (Finset.univ.filter fun v : (I ⊕ I) → Bool ↦ r v = true).sup (clause gen) := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  have hsup_eval : ∀ (S : Finset ((I ⊕ I) → Bool)),
      (S.sup (clause gen)) w = true ↔ ∃ v ∈ S, clause gen v w = true := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, sup_apply, Bool.or_eq_true, ih]
      simp
  have hclause_eval : ∀ (v : (I ⊕ I) → Bool), clause gen v w = true ↔ v ≤ w := by
    intro v
    unfold clause
    have hinf_eval : ∀ (T : Finset (I ⊕ I)),
        (T.inf (evalLit gen)) w = true ↔ ∀ l ∈ T, evalLit gen l w = true := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.inf_insert, inf_apply, Bool.and_eq_true, ih]
        simp
    rw [hinf_eval]
    constructor
    · intro h l
      cases hvl : v l
      · exact Bool.false_le _
      · have hl := h l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvl⟩)
        cases l with
        | inl i =>
          have : w (Sum.inl i) = true := hl
          rw [this]
        | inr i =>
          have : w (Sum.inr i) = true := by simpa [evalLit, dualVal, flipLit] using hl
          rw [this]
    · intro h l hl
      have hvl : v l = true := (Finset.mem_filter.mp hl).2
      have hw : w l = true := bool_eq_true_of_true_le (hvl ▸ h l)
      cases l with
      | inl i => exact hw
      | inr i => simpa [evalLit, dualVal, flipLit] using hw
  cases hr : r w
  · symm
    by_contra hne
    have ht : ((Finset.univ.filter fun v ↦ r v = true).sup (clause gen)) w = true := by
      cases hx : ((Finset.univ.filter fun v ↦ r v = true).sup (clause gen)) w <;> simp_all
    rw [hsup_eval] at ht
    obtain ⟨v, hv, hvw⟩ := ht
    have hrv : r v = true := (Finset.mem_filter.mp hv).2
    rw [hclause_eval] at hvw
    have hm := r.monotone hvw
    rw [hrv, hr] at hm
    exact absurd hm (by decide)
  · symm
    rw [hsup_eval]
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, (hclause_eval w).mpr le_rfl⟩

/-- Canonical DNF lift of `f : I → D` to a `DeMorganHom (FreeDeMorgan I) D`. -/
noncomputable def lift (f : I → D) : DeMorganHom (FreeDeMorgan I) D := by
  classical
  let g : FreeDeMorgan I → D :=
    fun r ↦ (Finset.univ.filter fun v : (I ⊕ I) → Bool ↦ r v = true).sup (clause f)
  have hg_sup : ∀ r s, g (r ⊔ s) = g r ⊔ g s := fun r s ↦ by
    have hunion :
        (Finset.univ.filter fun v ↦ (r v || s v) = true) =
        (Finset.univ.filter fun v ↦ r v = true) ∪
        (Finset.univ.filter fun v ↦ s v = true) := by
      ext v; simp [Bool.or_eq_true]
    change (Finset.univ.filter fun v ↦ (r v || s v) = true).sup (clause f) = g r ⊔ g s
    rw [hunion, Finset.sup_union]
  have hg_inf : ∀ r s, g (r ⊓ s) = g r ⊓ g s := fun r s ↦ by
    apply le_antisymm
    · refine Finset.sup_le fun v hv ↦ ?_
      have hrv : (r v && s v) = true := (Finset.mem_filter.mp hv).2
      rw [Bool.and_eq_true] at hrv
      exact le_inf
        (Finset.le_sup (f := clause f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv.1⟩))
        (Finset.le_sup (f := clause f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv.2⟩))
    · dsimp only [g]
      rw [finset_sup_inf]
      refine Finset.sup_le fun v hv ↦ ?_
      rw [inf_finset_sup]
      refine Finset.sup_le fun w hw ↦ ?_
      have hrv : r v = true := (Finset.mem_filter.mp hv).2
      have hsw : s w = true := (Finset.mem_filter.mp hw).2
      rw [← clause_sup]
      refine Finset.le_sup (f := clause f) ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (r (fun l ↦ v l || w l) && s (fun l ↦ v l || w l)) = true
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have hle : v ≤ fun l ↦ v l || w l := fun l ↦ by
          cases hv' : v l <;> cases hw' : w l <;> simp [hv', hw']
        exact bool_eq_true_of_true_le (hrv ▸ r.monotone hle)
      · have hle : w ≤ fun l ↦ v l || w l := fun l ↦ by
          cases hv' : v l <;> cases hw' : w l <;> simp [hv', hw']
        exact bool_eq_true_of_true_le (hsw ▸ s.monotone hle)
  have hg_bot : g ⊥ = ⊥ := by
    have hempty : (Finset.univ.filter fun _ : (I ⊕ I) → Bool ↦ false = true) = ∅ := by
      ext v; simp
    change (Finset.univ.filter fun _ : (I ⊕ I) → Bool ↦ false = true).sup (clause f) = ⊥
    rw [hempty, Finset.sup_empty]
  have hg_top : g ⊤ = ⊤ := by
    apply top_unique
    have hmem : (fun _ : I ⊕ I ↦ false) ∈
        (Finset.univ.filter fun v : (I ⊕ I) → Bool ↦ (⊤ : FreeDeMorgan I) v = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hcl : clause f (fun _ ↦ false) = ⊤ := by
      unfold clause
      have : (Finset.univ.filter fun _ : I ⊕ I ↦ false = true) = ∅ := by ext l; simp
      rw [this, Finset.inf_empty]
    calc (⊤ : D) = clause f (fun _ ↦ false) := hcl.symm
      _ ≤ g ⊤ := Finset.le_sup (f := clause f) hmem
  have hg_gen : ∀ i : I, g (gen i) = f i := fun i ↦ by
    apply le_antisymm
    · refine Finset.sup_le fun v hv ↦ ?_
      have hvi : v (Sum.inl i) = true := (Finset.mem_filter.mp hv).2
      unfold clause
      exact Finset.inf_le (f := evalLit f) (b := Sum.inl i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
    · let v₀ : (I ⊕ I) → Bool := fun l ↦ decide (l = Sum.inl i)
      have hv₀ : v₀ ∈ (Finset.univ.filter fun v ↦ gen i v = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v₀]⟩
      have hcl : clause f v₀ = f i := by
        unfold clause
        have hfilt : (Finset.univ.filter fun l : I ⊕ I ↦ v₀ l = true) = {Sum.inl i} := by
          ext l; simp [v₀]
        rw [hfilt, Finset.inf_singleton]
        rfl
      calc f i = clause f v₀ := hcl.symm
        _ ≤ g (gen i) := Finset.le_sup (f := clause f) hv₀
  have hg_dmRev_gen : ∀ i : I, g (dmRev (gen i)) = dmRev (f i) := fun i ↦ by
    apply le_antisymm
    · refine Finset.sup_le fun v hv ↦ ?_
      have hvi : v (Sum.inr i) = true := by
        have := (Finset.mem_filter.mp hv).2
        simpa [dmRev_apply, gen_apply, dualVal, flipLit] using this
      unfold clause
      exact Finset.inf_le (f := evalLit f) (b := Sum.inr i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
    · let v₀ : (I ⊕ I) → Bool := fun l ↦ decide (l = Sum.inr i)
      have hv₀ : v₀ ∈ (Finset.univ.filter fun v ↦ dmRev (gen i) v = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [v₀, dmRev_apply, gen_apply, dualVal, flipLit]⟩
      have hcl : clause f v₀ = dmRev (f i) := by
        unfold clause
        have hfilt : (Finset.univ.filter fun l : I ⊕ I ↦ v₀ l = true) = {Sum.inr i} := by
          ext l; simp [v₀]
        rw [hfilt, Finset.inf_singleton]
        rfl
      calc dmRev (f i) = clause f v₀ := hcl.symm
        _ ≤ g (dmRev (gen i)) := Finset.le_sup (f := clause f) hv₀
  have hg_dmRev_clause : ∀ v : (I ⊕ I) → Bool,
      g (dmRev (clause gen v)) = dmRev (clause f v) := fun v ↦ by
    unfold clause
    induction (Finset.univ.filter fun l : I ⊕ I ↦ v l = true) using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty, Finset.inf_empty, dmRev_top, dmRev_top, hg_bot]
    | insert a s ha ih =>
      rw [Finset.inf_insert, Finset.inf_insert, dmRev_inf, dmRev_inf, hg_sup, ih]
      congr 1
      cases a with
      | inl i => exact hg_dmRev_gen i
      | inr i =>
        change g (dmRev (dmRev (gen i))) = dmRev (dmRev (f i))
        rw [dmRev_dmRev, dmRev_dmRev]
        exact hg_gen i
  have hg_dmRev : ∀ r : FreeDeMorgan I, g (dmRev r) = dmRev (g r) := fun r ↦ by
    conv_lhs => rw [dnf_eq r]
    change g (dmRev ((Finset.univ.filter fun v ↦ r v = true).sup (clause gen))) =
      dmRev ((Finset.univ.filter fun v ↦ r v = true).sup (clause f))
    induction (Finset.univ.filter fun v ↦ r v = true) using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, Finset.sup_empty, dmRev_bot, dmRev_bot, hg_top]
    | insert v s hv ih =>
      rw [Finset.sup_insert, Finset.sup_insert, dmRev_sup, dmRev_sup, hg_inf, ih, hg_dmRev_clause]
  exact {
    toFun := g
    map_sup' := hg_sup
    map_inf' := hg_inf
    map_top' := hg_top
    map_bot' := hg_bot
    map_dmRev' := hg_dmRev
  }

@[simp]
theorem lift_gen (f : I → D) (i : I) : lift f (gen i) = f i := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun v hv ↦ ?_
    have hvi : v (Sum.inl i) = true := (Finset.mem_filter.mp hv).2
    unfold clause
    exact Finset.inf_le (f := evalLit f) (b := Sum.inl i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
  · let v₀ : (I ⊕ I) → Bool := fun l ↦ decide (l = Sum.inl i)
    have hv₀ : v₀ ∈ (Finset.univ.filter fun v ↦ gen i v = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v₀]⟩
    have hcl : clause f v₀ = f i := by
      unfold clause
      have hfilt : (Finset.univ.filter fun l : I ⊕ I ↦ v₀ l = true) = {Sum.inl i} := by
        ext l; simp [v₀]
      rw [hfilt, Finset.inf_singleton]
      rfl
    calc f i = clause f v₀ := hcl.symm
      _ ≤ lift f (gen i) := Finset.le_sup (f := clause f) hv₀

theorem lift_unique (φ : DeMorganHom (FreeDeMorgan I) D) :
    φ = lift (fun i ↦ φ (gen i)) := by
  classical
  refine DeMorganHom.coe_ext fun r ↦ ?_
  conv_lhs => rw [dnf_eq r]
  change φ ((Finset.univ.filter fun v ↦ r v = true).sup (clause gen)) =
    (Finset.univ.filter fun v ↦ r v = true).sup (clause (fun i ↦ φ (gen i)))
  induction (Finset.univ.filter fun v ↦ r v = true) using Finset.induction_on with
  | empty => simp
  | insert v s hv ih =>
    rw [Finset.sup_insert, Finset.sup_insert, φ.map_sup, ih, map_clause]

/-- Universal property of the free De Morgan algebra `FreeDeMorgan I` on a finite set `I`:
homomorphisms `DeMorganHom (FreeDeMorgan I) D` are canonically equivalent to maps `I → D`. -/
noncomputable def freeDeMorganEquiv : DeMorganHom (FreeDeMorgan I) D ≃ (I → D) where
  toFun φ i := φ (gen i)
  invFun f := lift f
  left_inv φ := (lift_unique φ).symm
  right_inv f := funext (lift_gen f)

end Universal

end FreeDeMorgan

/-! ### The Category of Cubes and the Cubical Interval Presheaf -/

/-- An object of the category of cubes `Cube` is a finite set of dimension names (`Finset ℕ`),
as in Section 3 of `arXiv:1606.05223`. -/
@[ext]
structure Cube where
  /-- The finite set of dimension names. -/
  names : Finset ℕ

/-- A morphism `I ⟶ J` in the category of cubes `Cube` is a function `J → DM(I)` (the opposite
of the Kleisli category of the free De Morgan algebra monad on finite sets). -/
@[ext]
structure CubeHom (I J : Cube) where
  /-- Assignment of a De Morgan algebra term over `I` to each name in `J`. -/
  toFun : J.names → FreeDeMorgan I.names

namespace Cube

instance : Category.{0} Cube where
  Hom := CubeHom
  id _ := ⟨fun i ↦ FreeDeMorgan.gen i⟩
  comp f g := ⟨fun k ↦ FreeDeMorgan.subst f.toFun (g.toFun k)⟩
  id_comp _ := CubeHom.ext <| funext fun _ ↦ FreeDeMorgan.subst_id _
  comp_id _ := CubeHom.ext <| funext fun _ ↦ FreeDeMorgan.subst_gen _ _
  assoc _ _ _ := CubeHom.ext <| funext fun _ ↦ (FreeDeMorgan.subst_comp _ _ _).symm

@[simp]
theorem id_toFun (I : Cube) (i : I.names) : (𝟙 I : I ⟶ I).toFun i = FreeDeMorgan.gen i := rfl

@[simp]
theorem comp_toFun {I J K : Cube} (f : I ⟶ J) (g : J ⟶ K) (k : K.names) :
    (f ≫ g).toFun k = FreeDeMorgan.subst f.toFun (g.toFun k) := rfl

/-- The empty cube `∅`. -/
@[expose]
def empty : Cube := ⟨∅⟩

/-- The 1-cube `{n}` with a single dimension name `n`. -/
@[expose]
def singleton (n : ℕ) : Cube := ⟨{n}⟩

/-- A canonical name fresh for `I`. -/
@[expose]
def fresh (I : Cube) : ℕ := I.names.sup id + 1

theorem fresh_notMem (I : Cube) : I.fresh ∉ I.names := by
  intro h
  have hle : I.fresh ≤ I.names.sup id := Finset.le_sup (f := id) h
  dsimp [fresh] at hle
  omega

/-- Extend a cube `I` by a single fresh name `I.fresh`. -/
@[expose]
def extend (I : Cube) : Cube := ⟨insert I.fresh I.names⟩

/-- The fresh name viewed as an element of `I.extend.names`. -/
@[expose]
def freshMem (I : Cube) : I.extend.names := ⟨I.fresh, Finset.mem_insert_self _ _⟩

/-- Inclusion of names `I.names → I.extend.names`. -/
@[expose]
def incName (I : Cube) (i : I.names) : I.extend.names :=
  ⟨i.1, Finset.mem_insert_of_mem i.2⟩

theorem incName_val (I : Cube) (i : I.names) : (I.incName i).1 = i.1 := rfl

theorem incName_ne_freshMem (I : Cube) (i : I.names) : I.incName i ≠ I.freshMem := by
  intro h
  have hval : i.1 = I.fresh := congrArg Subtype.val h
  exact I.fresh_notMem (hval ▸ i.2)

/-- Projection morphism `I.extend ⟶ I` forgetting the fresh dimension name. -/
@[expose]
def proj (I : Cube) : I.extend ⟶ I :=
  ⟨fun i ↦ FreeDeMorgan.gen (I.incName i)⟩

theorem proj_toFun (I : Cube) (i : I.names) : I.proj.toFun i = FreeDeMorgan.gen (I.incName i) :=
  rfl

/-- Extend a cube morphism `f : J ⟶ I` by assigning `r : FreeDeMorgan J.names` to `I.fresh`. -/
@[expose]
def extHom {I J : Cube} (f : J ⟶ I) (r : FreeDeMorgan J.names) : J ⟶ I.extend :=
  ⟨fun x ↦ if h : x.1 = I.fresh then r else
    f.toFun ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩⟩

@[simp]
theorem extHom_freshMem {I J : Cube} (f : J ⟶ I) (r : FreeDeMorgan J.names) :
    (extHom f r).toFun I.freshMem = r := by
  simp [extHom, freshMem]

@[simp]
theorem extHom_incName {I J : Cube} (f : J ⟶ I) (r : FreeDeMorgan J.names) (i : I.names) :
    (extHom f r).toFun (I.incName i) = f.toFun i := by
  have hne : i.1 ≠ I.fresh := fun h ↦ I.fresh_notMem (h ▸ i.2)
  simp [extHom, incName, hne]

@[simp]
theorem extHom_comp_proj {I J : Cube} (f : J ⟶ I) (r : FreeDeMorgan J.names) :
    extHom f r ≫ I.proj = f := by
  apply CubeHom.ext
  funext i
  simp [proj]

theorem comp_extHom {I J K : Cube} (g : K ⟶ J) (f : J ⟶ I) (r : FreeDeMorgan J.names) :
    g ≫ extHom f r = extHom (g ≫ f) (FreeDeMorgan.subst g.toFun r) := by
  apply CubeHom.ext
  funext x
  by_cases hx : x.1 = I.fresh
  · simp [extHom, hx]
  · simp [extHom, hx]

/-- Face map `I ⟶ I.extend` setting the fresh name to `0` (`⊥`). -/
@[expose]
def face0 (I : Cube) : I ⟶ I.extend := extHom (𝟙 I) ⊥

/-- Face map `I ⟶ I.extend` setting the fresh name to `1` (`⊤`). -/
@[expose]
def face1 (I : Cube) : I ⟶ I.extend := extHom (𝟙 I) ⊤

theorem face0_freshMem (I : Cube) : I.face0.toFun I.freshMem = ⊥ :=
  extHom_freshMem (𝟙 I) ⊥

theorem face1_freshMem (I : Cube) : I.face1.toFun I.freshMem = ⊤ :=
  extHom_freshMem (𝟙 I) ⊤

@[simp]
theorem face0_comp_proj (I : Cube) : I.face0 ≫ I.proj = 𝟙 I :=
  extHom_comp_proj (𝟙 I) ⊥

@[simp]
theorem face1_comp_proj (I : Cube) : I.face1 ≫ I.proj = 𝟙 I :=
  extHom_comp_proj (𝟙 I) ⊤

/-- Lift `f : J ⟶ I` to `J.extend ⟶ I.extend` sending `I.fresh` to `J.fresh`. -/
@[expose]
def mapExt {I J : Cube} (f : J ⟶ I) : J.extend ⟶ I.extend :=
  extHom (J.proj ≫ f) (FreeDeMorgan.gen J.freshMem)

theorem mapExt_freshMem {I J : Cube} (f : J ⟶ I) :
    (mapExt f).toFun I.freshMem = FreeDeMorgan.gen J.freshMem :=
  extHom_freshMem (J.proj ≫ f) (FreeDeMorgan.gen J.freshMem)

theorem mapExt_incName {I J : Cube} (f : J ⟶ I) (i : I.names) :
    (mapExt f).toFun (I.incName i) = (J.proj ≫ f).toFun i :=
  extHom_incName (J.proj ≫ f) (FreeDeMorgan.gen J.freshMem) i

@[simp]
theorem mapExt_comp_proj {I J : Cube} (f : J ⟶ I) : mapExt f ≫ I.proj = J.proj ≫ f :=
  extHom_comp_proj _ _

theorem extHom_comp_mapExt {I J K : Cube} (g : K ⟶ J) (r : FreeDeMorgan K.names) (f : J ⟶ I) :
    extHom g r ≫ mapExt f = extHom (g ≫ f) r := by
  apply CubeHom.ext
  funext x
  by_cases hx : x.1 = I.fresh
  · have hx' : x = I.freshMem := Subtype.ext hx
    subst hx'
    simp [mapExt]
  · have hmem : x.1 ∈ I.names := (Finset.mem_insert.mp x.2).resolve_left hx
    have hx' : x = I.incName ⟨x.1, hmem⟩ := Subtype.ext rfl
    rw [hx']
    simp only [comp_toFun, mapExt, extHom_incName]
    rw [FreeDeMorgan.subst_comp]
    congr 2
    funext j
    exact extHom_incName g r j

end Cube

/-- The cubical interval presheaf `I : Cubeᵒᵖ ⥤ Type 0` mapping `I ↦ DM(I)`
(Section 3.1 of `arXiv:1606.05223`). -/
@[expose]
def cubeInterval : Cubeᵒᵖ ⥤ Type 0 where
  obj I := FreeDeMorgan I.unop.names
  map f := TypeCat.ofHom (FreeDeMorgan.subst f.unop.toFun)
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun r ↦ FreeDeMorgan.subst_id r
  map_comp f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun r ↦
    (FreeDeMorgan.subst_comp g.unop.toFun f.unop.toFun r).symm

/-- The cubical interval `cubeInterval` is representable by the 1-cube `Cube.singleton 0`. -/
def cubeIntervalIsoYoneda : yoneda.obj (Cube.singleton 0) ≅ cubeInterval where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun f ↦ f.toFun ⟨0, Finset.mem_singleton_self 0⟩
      naturality := fun _ _ _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun r ↦ ⟨fun _ ↦ r⟩
      naturality := fun _ _ _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦
        CubeHom.ext <| funext fun _ ↦ rfl }
  hom_inv_id := by
    refine NatTrans.ext (funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun f ↦ ?_)
    apply CubeHom.ext
    funext x
    have hx : x = ⟨0, Finset.mem_singleton_self 0⟩ :=
      Subtype.ext (Finset.mem_singleton.mp x.2)
    rw [hx]
    rfl
  inv_hom_id :=
    NatTrans.ext (funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ rfl)

end Papers.arxiv_1606_05223
