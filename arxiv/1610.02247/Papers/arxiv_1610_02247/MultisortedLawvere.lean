module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Stay, Lucius Gregory Meredith, "Logic
   as a distributive law", arXiv:1610.02247, https://arxiv.org/abs/1610.02247. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.CombinatoryLogic.Confluence
public import Cslib.Languages.CombinatoryLogic.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Products.Basic

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Basic

/-!
# Multisorted Lawvere Theories, Lawvere 2-Theories, and the SKI Calculus

This module formalizes Sections 5, 6, and 7 of Mike Stay and Lucius Gregory Meredith's
"Logic as a distributive law" (`arXiv:1610.02247`, `main.tex:410-467`):

- The slice category `FinSet / Sorts` (`FinSetOver Sorts`) of finite typed contexts
  `(n, s : Fin n → Sorts)` and sort-preserving functions (`main.tex:411`).
- Multisorted Lawvere 1-theories (`MultisortedLawvere Sorts T`) and Lawvere 2-theories
  (`MultisortedLawvere2 Sorts T`, strict 2-categories with locally discrete `(FinSetOver Sorts)ᵒᵖ`
  embedding, `main.tex:413, 428`), together with the promotion of any 1-theory into a locally
  discrete 2-theory (`promoteTo2Theory`, `main.tex:464`).
- Example 1 (`main.tex:415-423`): the 2-sorted theory of a group action `Th(GrpAct)` (sorts
  `(G, V)`), proving that its models are equivalent as a category to Mathlib's `Group G` +
  `MulAction G V` with equivariant homomorphisms (`grpActModelEquivMulAction`).
- Example 2 (`main.tex:425`): the 2-sorted theory of a directed graph `Th(Digraph)` (sorts
  `(V, E)` with `src, tgt : E → V`) and its category of models.
- Example 3 (`main.tex:432-459`): the single-sorted Lawvere 2-theory `Th(SKI)` of the SKI
  combinator calculus, connecting directly to `Cslib.SKI`, `Cslib.SKI.Red`, and
  `Cslib.SKI.MRed.diamond` to prove uniqueness of normal forms (`ski_church_rosser_unique_nf`)
  and constructing two distinct proof-relevant rewrite paths out of `((K I) (I S))`
  (`ski_distinct_rewrite_paths`, `main.tex:456`).
-/

public section

namespace Papers.arxiv_1610_02247

open CategoryTheory

universe u v

/-! ## Slice Category `FinSet / Σ` and Multisorted Lawvere 1- and 2-Theories (`main.tex:410-467`) -/

/-- An object of the skeleton of `FinSet / Σ` (`main.tex:411`): a finite set `Fin n` equipped with
a sort-assignment function `sort : Fin n → Sorts`. -/
structure FinSetOver (Sorts : Type u) : Type u where
  /-- Cardinality of the underlying finite set. -/
  card : ℕ
  /-- Sort labeling each position. -/
  sort : Fin card → Sorts

/-- A morphism in `FinSet / Σ` (`main.tex:411`): a function `f : Fin S.card → Fin T.card`
making the sort triangle commute (`T.sort ∘ f = S.sort`). -/
@[ext]
structure FinSetOver.Hom {Sorts : Type u} (S T : FinSetOver Sorts) : Type u where
  /-- Underlying function on indices. -/
  toFun : Fin S.card → Fin T.card
  /-- Commutativity of the sort triangle. -/
  comm : ∀ i, T.sort (toFun i) = S.sort i

instance instCategoryFinSetOver (Sorts : Type u) : Category.{u} (FinSetOver Sorts) where
  Hom := FinSetOver.Hom
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun i => (g.comm (f.toFun i)).trans (f.comm i)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Singleton context `(1, fun _ => σ)` in `FinSet / Σ` for a single sort `σ : Sorts`. -/
@[expose]
def FinSetOver.single {Sorts : Type u} (σ : Sorts) : FinSetOver Sorts :=
  ⟨1, fun _ => σ⟩

/-- A multisorted Lawvere 1-theory over a sort type `Sorts` (`main.tex:413`): an
identity-on-objects functor `θ : (FinSet / Σ)ᵒᵖ ⥤ T` such that each `θ(S)` is the finite product
of the singleton sorts `θ(S.sort i)` via the canonical projections. -/
structure MultisortedLawvere (Sorts : Type u) (T : Type u) [Category.{u} T] where
  /-- Contravariant structure functor `θ : (FinSetOver Sorts)ᵒᵖ ⥤ T`. -/
  theta : (FinSetOver Sorts)ᵒᵖ ⥤ T
  /-- Identity-on-objects witness `FinSetOver Sorts ≃ T`. -/
  objEquiv : FinSetOver Sorts ≃ T
  /-- Agreement of `theta.obj` with `objEquiv`. -/
  theta_obj (S : FinSetOver Sorts) : theta.obj (Opposite.op S) = objEquiv S
  /-- Finite-product universal tupling for arbitrary contexts `S, R : FinSetOver Sorts`. -/
  tupleEquiv (S R : FinSetOver Sorts) :
      (∀ i : Fin R.card,
          theta.obj (Opposite.op S) ⟶ theta.obj (Opposite.op (FinSetOver.single (R.sort i)))) ≃
        (theta.obj (Opposite.op S) ⟶ theta.obj (Opposite.op R))
  /-- Projection compatibility of tupling. -/
  tuple_proj (S R : FinSetOver Sorts)
      (f : ∀ i : Fin R.card,
        theta.obj (Opposite.op S) ⟶ theta.obj (Opposite.op (FinSetOver.single (R.sort i))))
      (i : Fin R.card) :
      tupleEquiv S R f ≫
        theta.map (Quiver.Hom.op (⟨fun _ : Fin 1 => i, fun _ => rfl⟩ :
          FinSetOver.single (R.sort i) ⟶ R)) = f i

/-- A multisorted Lawvere 2-theory over a sort type `Sorts` (`main.tex:428`): a strict 2-category
`T` whose underlying 1-category carries a multisorted Lawvere theory structure (viewing
`FinSet / Σ` as a locally discrete 2-category with only identity 2-morphisms). -/
structure MultisortedLawvere2 (Sorts : Type u) (T : Type u) [Bicategory.{u, u} T]
    [Bicategory.Strict T] where
  /-- Underlying 1-categorical multisorted Lawvere theory structure. -/
  underlying : @MultisortedLawvere Sorts T (StrictBicategory.category (B := T))

/-- **Promotion of a 1-theory to a 2-theory (`main.tex:464`)**: every multisorted Lawvere
1-theory `L` promotes to a multisorted Lawvere 2-theory on `LocallyDiscrete T`, where every
1-morphism has only the identity 2-morphism (equations become identity rewrites). -/
def promoteTo2Theory {Sorts T : Type u} [Category.{u} T] (L : MultisortedLawvere Sorts T) :
    MultisortedLawvere2 Sorts (LocallyDiscrete T) where
  underlying :=
    { theta :=
        { obj := fun S => LocallyDiscrete.mk (L.theta.obj S)
          map := fun f => (L.theta.map f).toLoc
          map_id := fun S => by
            rw [L.theta.map_id]
            exact Quiver.Hom.id_toLoc _
          map_comp := fun f g => by
            rw [L.theta.map_comp]
            exact Quiver.Hom.comp_toLoc _ _ }
      objEquiv := L.objEquiv.trans LocallyDiscrete.locallyDiscreteEquiv.symm
      theta_obj := fun S => congrArg LocallyDiscrete.mk (L.theta_obj S)
      tupleEquiv := fun S R =>
        (Equiv.piCongrRight fun _ =>
          { toFun := fun f => f.as
            invFun := fun f => f.toLoc
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }).trans
          ((L.tupleEquiv S R).trans
            { toFun := fun f => f.toLoc
              invFun := fun f => f.as
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl })
      tuple_proj := fun S R f i => by
        change (L.tupleEquiv S R (fun j => (f j).as)).toLoc ≫
            (L.theta.map (Quiver.Hom.op (⟨fun _ : Fin 1 => i, fun _ => rfl⟩ :
              FinSetOver.single (R.sort i) ⟶ R))).toLoc = f i
        rw [← Quiver.Hom.comp_toLoc, L.tuple_proj]
        rfl }

/-! ## Example 1: Group Action `Th(GrpAct)` (`main.tex:415-423`) -/

/-- A model of the 2-sorted Lawvere theory `Th(GrpAct)` (`main.tex:415-423`): a group `G`, a set
`V`, and an action `act : G → V → V` satisfying the identity-action and compatibility equations. -/
structure GrpActModel : Type (u + 1) where
  /-- Group carrier sort `G`. -/
  G : Type u
  /-- Group structure on `G`. -/
  [group : Group G]
  /-- Carrier sort `V` acted upon. -/
  V : Type u
  /-- Action term constructor `a : G × V → V` (`main.tex:417`). -/
  act : G → V → V
  /-- Identity action equation `a(e, v) = v` (`main.tex:421`). -/
  act_one : ∀ v : V, act 1 v = v
  /-- Compatibility equation `a(g * h, v) = a(g, a(h, v))` (`main.tex:422`). -/
  act_mul : ∀ g h : G, ∀ v : V, act (g * h) v = act g (act h v)

attribute [local instance] GrpActModel.group

/-- Morphism of `Th(GrpAct)` models: a group homomorphism `φ : M.G →* N.G` and an equivariant map
`ψ : M.V → N.V`. -/
@[ext]
structure GrpActModel.Hom (M N : GrpActModel.{u}) : Type u where
  /-- Group homomorphism component on sort `G`. -/
  mapG : M.G →* N.G
  /-- Equivariant map component on sort `V`. -/
  mapV : M.V → N.V
  /-- Equivariance: `ψ(a(g, v)) = a(φ(g), ψ(v))`. -/
  map_act : ∀ (g : M.G) (v : M.V), mapV (M.act g v) = N.act (mapG g) (mapV v)

instance instCategoryGrpActModel : Category.{u} GrpActModel.{u} where
  Hom := GrpActModel.Hom
  id M := ⟨MonoidHom.id M.G, id, fun _ _ => rfl⟩
  comp f g :=
    ⟨g.mapG.comp f.mapG, g.mapV ∘ f.mapV, fun a v => by
      change g.mapV (f.mapV (_)) = _
      rw [f.map_act, g.map_act]
      rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Bundled Mathlib `MulAction` object `(G, V, [Group G], [MulAction G V])`. -/
structure BundledMulAction : Type (u + 1) where
  /-- Group sort `G`. -/
  G : Type u
  /-- Group instance on `G`. -/
  [group : Group G]
  /-- Acted-upon type `V`. -/
  V : Type u
  /-- Mathlib `MulAction G V` instance. -/
  [action : MulAction G V]

attribute [local instance] BundledMulAction.group BundledMulAction.action

/-- Equivariant homomorphism between bundled Mathlib `MulAction` objects. -/
@[ext]
structure BundledMulAction.Hom (M N : BundledMulAction.{u}) : Type u where
  /-- Group homomorphism component. -/
  mapG : M.G →* N.G
  /-- Equivariant map component. -/
  mapV : M.V → N.V
  /-- Compatibility with scalar multiplication `•`. -/
  map_smul : ∀ (g : M.G) (v : M.V), mapV (g • v) = mapG g • mapV v

instance instCategoryBundledMulAction : Category.{u} BundledMulAction.{u} where
  Hom := BundledMulAction.Hom
  id M := ⟨MonoidHom.id M.G, id, fun _ _ => rfl⟩
  comp f g :=
    ⟨g.mapG.comp f.mapG, g.mapV ∘ f.mapV, fun a v => by
      change g.mapV (f.mapV (a • v)) = _
      rw [f.map_smul, g.map_smul]
      rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- **Equivalence for `Th(GrpAct)` (`main.tex:415-423`)**: The category of models of the
2-sorted Lawvere theory `Th(GrpAct)` is equivalent to the category of Mathlib `MulAction`s. -/
def grpActModelEquivMulAction : GrpActModel.{u} ≌ BundledMulAction.{u} where
  functor :=
    { obj := fun M =>
        { G := M.G
          V := M.V
          action :=
            { smul := M.act
              one_smul := M.act_one
              mul_smul := M.act_mul } }
      map := fun f => ⟨f.mapG, f.mapV, f.map_act⟩ }
  inverse :=
    { obj := fun M =>
        { G := M.G
          V := M.V
          act := (· • ·)
          act_one := one_smul M.G
          act_mul := mul_smul }
      map := fun f => ⟨f.mapG, f.mapV, f.map_smul⟩ }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- Non-degenerate witness inhabiting `GrpActModel`: permutation action of `Equiv.Perm (Fin 2)`
on `Fin 2`. -/
theorem grpActModel_nonempty :
    ∃ M : GrpActModel.{0}, Nontrivial M.G ∧ Nontrivial M.V ∧
      ∃ (g : M.G) (v : M.V), M.act g v ≠ v := by
  let M : GrpActModel.{0} :=
    { G := Equiv.Perm (Fin 2)
      V := Fin 2
      act := fun g v => g v
      act_one := fun _ => rfl
      act_mul := fun _ _ _ => rfl }
  refine ⟨M, ⟨⟨1, Equiv.swap (0 : Fin 2) 1, fun h => by
    have h0 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    exact absurd h0 (by decide)⟩⟩, ⟨⟨0, 1, by decide⟩⟩,
    Equiv.swap (0 : Fin 2) 1, 0, ?_⟩
  decide

/-! ## Example 2: Directed Graphs `Th(Digraph)` (`main.tex:425`) -/

/-- A model of the 2-sorted Lawvere theory `Th(Digraph)` (`main.tex:425`): a sort `V` of vertices,
a sort `E` of edges, and source/target maps `src, tgt : E → V`. -/
@[ext]
structure DigraphModel : Type (u + 1) where
  /-- Sort `V` of vertices. -/
  V : Type u
  /-- Sort `E` of edges. -/
  E : Type u
  /-- Source term constructor `src : E → V`. -/
  src : E → V
  /-- Target term constructor `tgt : E → V`. -/
  tgt : E → V

/-- Morphism of directed graphs preserving source and target endpoints. -/
@[ext]
structure DigraphModel.Hom (G H : DigraphModel.{u}) : Type u where
  /-- Map on vertices. -/
  mapV : G.V → H.V
  /-- Map on edges. -/
  mapE : G.E → H.E
  /-- Preservation of source vertices. -/
  map_src : ∀ e : G.E, H.src (mapE e) = mapV (G.src e)
  /-- Preservation of target vertices. -/
  map_tgt : ∀ e : G.E, H.tgt (mapE e) = mapV (G.tgt e)

instance instCategoryDigraphModel : Category.{u} DigraphModel.{u} where
  Hom := DigraphModel.Hom
  id _ := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  comp f g :=
    ⟨g.mapV ∘ f.mapV, g.mapE ∘ f.mapE,
      fun e => (g.map_src (f.mapE e)).trans (congrArg g.mapV (f.map_src e)),
      fun e => (g.map_tgt (f.mapE e)).trans (congrArg g.mapV (f.map_tgt e))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Non-degenerate witness inhabiting `DigraphModel`: directed edge `0 → 1` on `Fin 2`. -/
theorem digraphModel_nonempty :
    ∃ G : DigraphModel.{0}, Nontrivial G.V ∧ ∃ e : G.E, G.src e ≠ G.tgt e := by
  let G : DigraphModel.{0} := ⟨Fin 2, Unit, fun _ => 0, fun _ => 1⟩
  exact ⟨G, ⟨⟨0, 1, by decide⟩⟩, (), by decide⟩

/-! ## Example 3: Lawvere 2-Theory `Th(SKI)` and `Cslib.SKI` (`main.tex:432-459`) -/

/-- A 2-model of the single-sorted Lawvere 2-theory `Th(SKI)` in `Cat` (`main.tex:432-455`):
a category `T` of terms and rewrites equipped with `S, K, I` objects, an application bifunctor
`app`, and rewrite morphisms `σ`, `κ`, `ι` (with no equations imposed between rewrites). -/
structure SKI2Model : Type (max (u + 1) (v + 1)) where
  /-- Category `T` of terms (objects) and rewrites (morphisms). -/
  T : Type u
  /-- Category structure on `T`. -/
  [cat : Category.{v} T]
  /-- `S` combinator `1 ⟶ T`. -/
  S : T
  /-- `K` combinator `1 ⟶ T`. -/
  K : T
  /-- `I` combinator `1 ⟶ T`. -/
  I : T
  /-- Application bifunctor `(- -) : T × T ⥤ T`. -/
  app : T × T ⥤ T
  /-- `σ : (((S x) y) z) ⟶ ((x z) (y z))` (`main.tex:448`). -/
  sigma (x y z : T) :
      app.obj (app.obj (app.obj (S, x), y), z) ⟶ app.obj (app.obj (x, z), app.obj (y, z))
  /-- `κ : ((K y) z) ⟶ y` (`main.tex:449`). -/
  kappa (y z : T) : app.obj (app.obj (K, y), z) ⟶ y
  /-- `ι : (I z) ⟶ z` (`main.tex:450`). -/
  iota (z : T) : app.obj (I, z) ⟶ z

attribute [local instance] SKI2Model.cat

/-- Proof-relevant single-step and multi-step rewrite paths in the free `Th(SKI)` model on the
empty category (`Cslib.SKI` terms, `main.tex:456-458`). -/
inductive SKIPath : Cslib.SKI → Cslib.SKI → Type
  | nil (t : Cslib.SKI) : SKIPath t t
  | redS (x y z : Cslib.SKI) :
      SKIPath (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | redK (y z : Cslib.SKI) : SKIPath (.app (.app .K y) z) y
  | redI (z : Cslib.SKI) : SKIPath (.app .I z) z
  | appLeft {x x' : Cslib.SKI} (y : Cslib.SKI) : SKIPath x x' → SKIPath (.app x y) (.app x' y)
  | appRight (x : Cslib.SKI) {y y' : Cslib.SKI} : SKIPath y y' → SKIPath (.app x y) (.app x y')
  | cons {a b c : Cslib.SKI} : SKIPath a b → SKIPath b c → SKIPath a c

/-- Step count (computational length) of a proof-relevant `SKIPath` (`main.tex:456`). -/
def SKIPath.length : ∀ {a b : Cslib.SKI}, SKIPath a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .redS _ _ _ => 1
  | _, _, .redK _ _ => 1
  | _, _, .redI _ => 1
  | _, _, .appLeft _ p => p.length
  | _, _, .appRight _ p => p.length
  | _, _, .cons p q => p.length + q.length

/-- Every proof-relevant `SKIPath a b` witnesses a `Cslib.SKI.MRed` multi-step reduction. -/
theorem SKIPath.toMRed {a b : Cslib.SKI} (p : SKIPath a b) :
    Relation.ReflTransGen Cslib.SKI.Red a b := by
  induction p with
  | nil _ => exact Relation.ReflTransGen.refl
  | redS x y z => exact Cslib.SKI.MRed.S x y z
  | redK y z => exact Cslib.SKI.MRed.K y z
  | redI z => exact Cslib.SKI.MRed.I z
  | appLeft y _ ih => exact Cslib.SKI.MRed.head y ih
  | appRight x _ ih => exact Cslib.SKI.MRed.tail x ih
  | cons _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2

/-- Preorder category structure on `Cslib.SKI` whose morphisms `a ⟶ b` are multi-step reductions
`PLift (ReflTransGen Cslib.SKI.Red a b)` (`main.tex:458`). -/
@[expose]
def freeSKIModelEmpty : SKI2Model.{0, 0} := by
  let skiCat : Category.{0} Cslib.SKI :=
    { Hom := fun a b => PLift (Relation.ReflTransGen Cslib.SKI.Red a b)
      id := fun _ => ⟨Relation.ReflTransGen.refl⟩
      comp := fun f g => ⟨Relation.ReflTransGen.trans f.down g.down⟩ }
  exact
    { T := Cslib.SKI
      cat := skiCat
      S := .S
      K := .K
      I := .I
      app :=
        { obj := fun p => .app p.1 p.2
          map := fun f => ⟨Cslib.SKI.parallel_mRed f.1.down f.2.down⟩ }
      sigma := fun x y z => ⟨Cslib.SKI.MRed.S x y z⟩
      kappa := fun y z => ⟨Cslib.SKI.MRed.K y z⟩
      iota := fun z => ⟨Cslib.SKI.MRed.I z⟩ }

/-- An SKI term `t` is in normal form (terminating) if no single-step `Cslib.SKI.Red` applies. -/
@[expose]
def SKIIsNormalForm (t : Cslib.SKI) : Prop :=
  ∀ t', ¬ Cslib.SKI.Red t t'

/-- Any multi-step reduction out of an SKI normal form is the identity. -/
lemma ski_mred_eq_of_isNormalForm {t u : Cslib.SKI}
    (hnf : SKIIsNormalForm t) (h : Relation.ReflTransGen Cslib.SKI.Red t u) : u = t := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ => exact absurd hstep (hnf _)

/-- **Church–Rosser Uniqueness of Terminating Rewrites (`main.tex:456`)**:
Directly via `Cslib.SKI.MRed.diamond`, any two terminating rewrites out of an SKI term `t`
have the exact same codomain. -/
theorem ski_church_rosser_unique_nf {t u v : Cslib.SKI}
    (hu : Relation.ReflTransGen Cslib.SKI.Red t u)
    (hv : Relation.ReflTransGen Cslib.SKI.Red t v)
    (hnu : SKIIsNormalForm u) (hnv : SKIIsNormalForm v) : u = v := by
  rcases Cslib.SKI.MRed.diamond hu hv with ⟨w, huw, hvw⟩
  have h1 : w = u := ski_mred_eq_of_isNormalForm hnu huw
  have h2 : w = v := ski_mred_eq_of_isNormalForm hnv hvw
  exact h1.symm.trans h2

/-- **Distinct Rewrite Paths (`main.tex:456`)**: The term `((K I) (I S))` admits two distinct
proof-relevant rewrite paths to `I` of different computational lengths (1 step via `κ` directly,
vs. 2 steps reducing `I S` first and then applying `κ`), illustrating why `Th(SKI)` imposes no
equations between rewrites. -/
theorem ski_distinct_rewrite_paths :
    ∃ (p₁ p₂ : SKIPath (.app (.app .K .I) (.app .I .S)) .I),
      p₁.length = 1 ∧ p₂.length = 2 ∧ p₁ ≠ p₂ := by
  let p₁ : SKIPath (.app (.app .K .I) (.app .I .S)) .I := .redK .I (.app .I .S)
  let p₂ : SKIPath (.app (.app .K .I) (.app .I .S)) .I :=
    .cons (.appRight (.app .K .I) (.redI .S)) (.redK .I .S)
  refine ⟨p₁, p₂, rfl, rfl, ?_⟩
  intro h
  have hlen := congrArg SKIPath.length h
  exact absurd hlen (by decide)

end Papers.arxiv_1610_02247

end
