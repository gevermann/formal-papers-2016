module

public import PaperLib.Order.IdealConvergence
public import PaperLib.Topology.BornologyConvergence

/-!
# Partial Maps and Bornological Ideal Convergence

Formalization of partial maps with nonempty closed domains, continuous partial maps, and
bornological and ideal-bornological convergence of partial maps and subsets, following Sections 1–3
of Prasanta Malik and Argha Ghosh, *Convergence of partial maps via bornology through ideal and its
characterization* (`arXiv:1611.05166`, CC0 1.0).

## Main declarations

- `Papers.arxiv_1611_05166.PartialMap`: partial maps `(D, u)` from a topological space `X` to `Y`
  with nonempty closed domain `D ⊆ X` (`𝒫[X, Y]`), with choice-free extensionality
  `Papers.arxiv_1611_05166.PartialMap.ext`.
- `Papers.arxiv_1611_05166.PartialMap.graph`, `Papers.arxiv_1611_05166.PartialMap.graph_def`,
  `Papers.arxiv_1611_05166.PartialMap.mem_graph_iff`,
  `Papers.arxiv_1611_05166.PartialMap.graph_nonempty`,
  `Papers.arxiv_1611_05166.PartialMap.isClosed_graph`: graph of a partial map in `X × Y` and
  closedness for continuous partial maps into Hausdorff spaces.
- `Papers.arxiv_1611_05166.PartialMap.imageOn`, `Papers.arxiv_1611_05166.PartialMap.imageOn_def`,
  `Papers.arxiv_1611_05166.PartialMap.mem_imageOn_iff`,
  `Papers.arxiv_1611_05166.PartialMap.imageOn_empty`,
  `Papers.arxiv_1611_05166.PartialMap.imageOn_mono`,
  `Papers.arxiv_1611_05166.PartialMap.imageOn_inter_domain`,
  `Papers.arxiv_1611_05166.PartialMap.imageOn_domain_inter`,
  `Papers.arxiv_1611_05166.PartialMap.imageOn_singleton_of_mem`,
  `Papers.arxiv_1611_05166.PartialMap.imageOn_singleton_of_notMem`: restricted image `u(D ∩ S)` on
  `S : Set X`.
- `Papers.arxiv_1611_05166.PartialMap.IsContinuous`,
  `Papers.arxiv_1611_05166.PartialMap.isContinuous_def`,
  `Papers.arxiv_1611_05166.PartialMap.isContinuous_iff`: continuous partial maps (`𝒞[X, Y]`).
- `Papers.arxiv_1611_05166.PartialMap.ofTotal`, `Papers.arxiv_1611_05166.PartialMap.constOn`,
  `Papers.arxiv_1611_05166.PartialMap.singletonConst`,
  `Papers.arxiv_1611_05166.PartialMap.idOnIcc`,
  `Papers.arxiv_1611_05166.PartialMap.unitIntervalId`,
  `Papers.arxiv_1611_05166.PartialMap.zeroConst`: canonical constructors and non-degenerate
  instances on `ℝ`.
- `Papers.arxiv_1611_05166.PartialMap.IsLowerIdealLim`,
  `Papers.arxiv_1611_05166.PartialMap.IsUpperIdealLim`,
  `Papers.arxiv_1611_05166.PartialMap.IsIdealLim` (with `_def`, `_iff`,
  `isLowerIdealLim_iff_forall_nonempty`, `isUpperIdealLim_iff_forall_nonempty`,
  `isIdealLim_iff_forall_nonempty`, `IsIdealLim.isLowerIdealLim`, `IsIdealLim.isUpperIdealLim`,
  `mono_bornology`, `mono_ideal`, `isLowerIdealLim_const`, `isUpperIdealLim_const`,
  `isIdealLim_const`): lower, upper, and two-sided bornological `I`-convergence of nets of partial
  maps.
- `Papers.arxiv_1611_05166.PartialMap.IsLowerLim`, `Papers.arxiv_1611_05166.PartialMap.IsUpperLim`,
  `Papers.arxiv_1611_05166.PartialMap.IsLim`,
  `Papers.arxiv_1611_05166.PartialMap.isLowerLim_iff_eventually_atTop`,
  `Papers.arxiv_1611_05166.PartialMap.isUpperLim_iff_eventually_atTop`,
  `Papers.arxiv_1611_05166.PartialMap.isLim_iff_eventually_atTop`,
  `Papers.arxiv_1611_05166.PartialMap.isLim_iff_exists_ge_nonempty`,
  `Papers.arxiv_1611_05166.PartialMap.isIdealLim_of_isLim`,
  `Papers.arxiv_1611_05166.PartialMap.isLowerFilterLim_cofinal_iff_eventually_atTop`,
  `Papers.arxiv_1611_05166.PartialMap.isUpperFilterLim_cofinal_iff_eventually_atTop`,
  `Papers.arxiv_1611_05166.PartialMap.isFilterLim_cofinal_iff_eventually_atTop`: ordinary net
  bornological convergence as the cofinal-ideal specialization and implication to `D`-admissible
  ideal convergence.

## Source correspondence

- `main.tex` (CC0 1.0, Prasanta Malik & Argha Ghosh):
  - Section 1 (`𝒫[X, Y]`, `𝒞[X, Y]`): `Papers.arxiv_1611_05166.PartialMap`,
    `Papers.arxiv_1611_05166.PartialMap.IsContinuous`.
  - Section 2, Definition 2.6: `Bornology`.
  - Section 2, Definition 2.7:
    `Papers.arxiv_1611_05166.PartialMap.isLowerFilterLim_cofinal_iff_eventually_atTop`,
    `Papers.arxiv_1611_05166.PartialMap.isUpperFilterLim_cofinal_iff_eventually_atTop`.
  - Section 2, Definition 2.8: `Papers.arxiv_1611_05166.PartialMap.IsLim`,
    `Papers.arxiv_1611_05166.PartialMap.isLim_iff_eventually_atTop`,
    `Papers.arxiv_1611_05166.PartialMap.isLim_iff_exists_ge_nonempty`.
  - Section 2, Definition 2.9: `Papers.arxiv_1611_05166.PartialMap.IsLowerLim`,
    `Papers.arxiv_1611_05166.PartialMap.IsUpperLim`,
    `Papers.arxiv_1611_05166.PartialMap.isLowerLim_iff_eventually_atTop`,
    `Papers.arxiv_1611_05166.PartialMap.isUpperLim_iff_eventually_atTop`.
  - Section 3, Definition 3.1: `Papers.arxiv_1611_05166.PartialMap.IsIdealLim`.
  - Section 3, Definition 3.2: `Bornology.IsLowerFilterLim` and `Bornology.IsUpperFilterLim`
    specialized to `I.toFilter`.
  - Section 3, Definition 3.3: `Papers.arxiv_1611_05166.PartialMap.IsLowerIdealLim`,
    `Papers.arxiv_1611_05166.PartialMap.IsUpperIdealLim`.

## Implementation notes

None on these definitions; see `README.md` (`## Formalization Notes`) for Section 3.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1611_05166

/-! ### Partial maps with nonempty closed domain -/

/-- A partial map from a topological space `X` to `Y` consisting of a nonempty closed domain
`domain ⊆ X` and a function `toFun : domain → Y`. -/
structure PartialMap (X Y : Type*) [TopologicalSpace X] where
  /-- The underlying domain of definition in `X`. -/
  domain : Set X
  /-- Witness that the domain is nonempty. -/
  domain_nonempty : domain.Nonempty
  /-- Proof that the domain is closed in `X`. -/
  isClosed_domain : IsClosed domain
  /-- The map defined on the domain subtype. -/
  toFun : domain → Y

namespace PartialMap

section Basic

variable {X Y : Type*} [TopologicalSpace X]

/-- Choice-free extensionality for partial maps: two partial maps are equal if they have the same
domain and agree pointwise on it. -/
@[ext]
theorem ext {u v : PartialMap X Y} (hdom : u.domain = v.domain)
    (hfun : ∀ x (hu : x ∈ u.domain) (hv : x ∈ v.domain),
      u.toFun ⟨x, hu⟩ = v.toFun ⟨x, hv⟩) : u = v := by
  cases u with | mk dom₁ hne₁ hcl₁ f₁ =>
  cases v with | mk dom₂ hne₂ hcl₂ f₂ =>
  dsimp only at hdom hfun
  subst hdom
  congr
  funext ⟨x, hx⟩
  exact hfun x hx hx

/-- The graph of a partial map `u` in `X × Y`. -/
def graph (u : PartialMap X Y) : Set (X × Y) :=
  Set.range fun x : u.domain ↦ ((x : X), u.toFun x)

/-- Definitional formula for `Papers.arxiv_1611_05166.PartialMap.graph`. -/
theorem graph_def (u : PartialMap X Y) :
    u.graph = Set.range (fun x : u.domain ↦ ((x : X), u.toFun x)) :=
  rfl

/-- Membership in `u.graph` characterized without subtype existential overhead. -/
@[simp, grind =]
theorem mem_graph_iff (u : PartialMap X Y) (p : X × Y) :
    p ∈ u.graph ↔ ∃ h : p.1 ∈ u.domain, u.toFun ⟨p.1, h⟩ = p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, hEq⟩
    cases hEq
    exact ⟨hx, rfl⟩
  · rintro ⟨h, hy⟩
    exact ⟨⟨p.1, h⟩, Prod.ext rfl hy⟩

/-- The graph of every partial map is nonempty. -/
theorem graph_nonempty (u : PartialMap X Y) : u.graph.Nonempty := by
  obtain ⟨x, hx⟩ := u.domain_nonempty
  exact ⟨(x, u.toFun ⟨x, hx⟩), (u.mem_graph_iff _).mpr ⟨hx, rfl⟩⟩

/-- The restricted image `u(D ∩ S)` of a subset `S ⊆ X` under a partial map `u`. -/
def imageOn (u : PartialMap X Y) (S : Set X) : Set Y :=
  u.toFun '' {x : u.domain | (x : X) ∈ S}

/-- Definitional formula for `Papers.arxiv_1611_05166.PartialMap.imageOn`. -/
theorem imageOn_def (u : PartialMap X Y) (S : Set X) :
    u.imageOn S = u.toFun '' {x : u.domain | (x : X) ∈ S} :=
  rfl

/-- Membership characterization for `Papers.arxiv_1611_05166.PartialMap.imageOn`. -/
@[simp, grind =]
theorem mem_imageOn_iff (u : PartialMap X Y) (S : Set X) (y : Y) :
    y ∈ u.imageOn S ↔ ∃ x : u.domain, (x : X) ∈ S ∧ u.toFun x = y :=
  Iff.rfl

/-- The restricted image of the empty set is empty. -/
@[simp]
theorem imageOn_empty (u : PartialMap X Y) : u.imageOn ∅ = ∅ := by
  ext y
  simp

/-- Monotonicity of `Papers.arxiv_1611_05166.PartialMap.imageOn` under subset inclusion. -/
@[gcongr]
theorem imageOn_mono (u : PartialMap X Y) {S T : Set X} (h : S ⊆ T) :
    u.imageOn S ⊆ u.imageOn T := by
  rintro y ⟨x, hxS, rfl⟩
  exact ⟨x, h hxS, rfl⟩

/-- Intersecting `S` on the right with `u.domain` does not change `u.imageOn S`. -/
@[simp]
theorem imageOn_inter_domain (u : PartialMap X Y) (S : Set X) :
    u.imageOn (S ∩ u.domain) = u.imageOn S := by
  ext y
  simp only [mem_imageOn_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx.1, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, ⟨hx, x.2⟩, hy⟩⟩

/-- Intersecting `S` on the left with `u.domain` does not change `u.imageOn S`. -/
@[simp]
theorem imageOn_domain_inter (u : PartialMap X Y) (S : Set X) :
    u.imageOn (u.domain ∩ S) = u.imageOn S := by
  rw [Set.inter_comm, u.imageOn_inter_domain]

/-- Evaluating `u.imageOn {x}` when `x ∈ u.domain` yields the singleton `{u.toFun ⟨x, hx⟩}`. -/
theorem imageOn_singleton_of_mem (u : PartialMap X Y) {x : X} (hx : x ∈ u.domain) :
    u.imageOn {x} = {u.toFun ⟨x, hx⟩} := by
  ext y
  simp only [mem_imageOn_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ⟨⟨x, hx⟩, rfl, hy.symm⟩⟩
  rintro ⟨⟨z, hz⟩, rfl, rfl⟩
  rfl

/-- Evaluating `u.imageOn {x}` when `x ∉ u.domain` yields `∅`. -/
theorem imageOn_singleton_of_notMem (u : PartialMap X Y) {x : X} (hx : x ∉ u.domain) :
    u.imageOn {x} = ∅ := by
  ext y
  simp only [mem_imageOn_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨z, hz⟩, rfl, _⟩
  exact hx hz

/-- A partial map `u` is continuous if `u.toFun : u.domain → Y` is continuous. -/
def IsContinuous [TopologicalSpace Y] (u : PartialMap X Y) : Prop :=
  Continuous u.toFun

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsContinuous`. -/
theorem isContinuous_def [TopologicalSpace Y] (u : PartialMap X Y) :
    u.IsContinuous = Continuous u.toFun :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsContinuous`. -/
@[simp, grind =]
theorem isContinuous_iff [TopologicalSpace Y] {u : PartialMap X Y} :
    u.IsContinuous ↔ Continuous u.toFun :=
  Iff.rfl

/-- The graph of a continuous partial map into a Hausdorff space is closed in `X × Y`. -/
theorem isClosed_graph [TopologicalSpace Y] [T2Space Y] (u : PartialMap X Y)
    (hu : u.IsContinuous) : IsClosed u.graph := by
  have hcl_sub : IsClosed {p : u.domain × Y | u.toFun p.1 = p.2} :=
    isClosed_eq ((isContinuous_iff.mp hu).comp continuous_fst) continuous_snd
  have hemb : Topology.IsClosedEmbedding (Prod.map (Subtype.val : u.domain → X) (id : Y → Y)) :=
    u.isClosed_domain.isClosedEmbedding_subtypeVal.prodMap (Topology.IsClosedEmbedding.id)
  have himg : Prod.map (Subtype.val : u.domain → X) (id : Y → Y) ''
      {p : u.domain × Y | u.toFun p.1 = p.2} = u.graph := by
    ext ⟨x, y⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨z, hz⟩, w⟩, hzw, hEq⟩
      cases hEq
      exact (u.mem_graph_iff _).mpr ⟨hz, hzw⟩
    · intro hxy
      obtain ⟨hx, hval⟩ := (u.mem_graph_iff _).mp hxy
      exact ⟨(⟨x, hx⟩, y), hval, rfl⟩
  rw [← himg]
  exact hemb.isClosed_iff_image_isClosed.mp hcl_sub

end Basic

/-! ### Canonical constructors and concrete instances -/

section Constructors

variable {X Y : Type*} [TopologicalSpace X]

/-- Construct a partial map from a total function `f : X → Y` on a nonempty space `X`. -/
def ofTotal [Nonempty X] (f : X → Y) : PartialMap X Y where
  domain := Set.univ
  domain_nonempty := Set.univ_nonempty
  isClosed_domain := isClosed_univ
  toFun x := f x

/-- Definitional formula for the domain of `Papers.arxiv_1611_05166.PartialMap.ofTotal`. -/
@[simp, grind =]
theorem domain_ofTotal [Nonempty X] (f : X → Y) : (ofTotal f).domain = Set.univ :=
  rfl

/-- Definitional evaluation of `Papers.arxiv_1611_05166.PartialMap.ofTotal`. -/
@[simp, grind =]
theorem toFun_ofTotal [Nonempty X] (f : X → Y) (x : (ofTotal f).domain) :
    (ofTotal f).toFun x = f x :=
  rfl

/-- `ofTotal f` is continuous if and only if `f` is continuous. -/
theorem isContinuous_ofTotal_iff [Nonempty X] [TopologicalSpace Y] (f : X → Y) :
    (ofTotal f).IsContinuous ↔ Continuous f := by
  rw [isContinuous_iff]
  change Continuous (f ∘ Subtype.val) ↔ Continuous f
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp continuous_subtype_val⟩
  have hsub : Continuous (fun x : X ↦ (⟨x, Set.mem_univ x⟩ : (Set.univ : Set X))) :=
    continuous_id.subtype_mk Set.mem_univ
  exact h.comp hsub

/-- Construct a constant partial map taking value `y : Y` on a nonempty closed domain `D ⊆ X`. -/
def constOn (D : Set X) (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (y : Y) :
    PartialMap X Y where
  domain := D
  domain_nonempty := hD_ne
  isClosed_domain := hD_cl
  toFun _ := y

/-- The domain of `Papers.arxiv_1611_05166.PartialMap.constOn` is `D`. -/
@[simp, grind =]
theorem domain_constOn (D : Set X) (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (y : Y) :
    (constOn D hD_ne hD_cl y).domain = D :=
  rfl

/-- Evaluation of `Papers.arxiv_1611_05166.PartialMap.constOn` always yields `y`. -/
@[simp, grind =]
theorem toFun_constOn (D : Set X) (hD_ne : D.Nonempty) (hD_cl : IsClosed D) (y : Y)
    (x : (constOn D hD_ne hD_cl y).domain) :
    (constOn D hD_ne hD_cl y).toFun x = y :=
  rfl

/-- Every constant partial map `Papers.arxiv_1611_05166.PartialMap.constOn` is continuous. -/
theorem isContinuous_constOn [TopologicalSpace Y] (D : Set X) (hD_ne : D.Nonempty)
    (hD_cl : IsClosed D) (y : Y) : (constOn D hD_ne hD_cl y).IsContinuous :=
  continuous_const

/-- Construct a partial map supported on a singleton `{x₀}` in a `T1Space` taking value `y`. -/
def singletonConst [T1Space X] (x₀ : X) (y : Y) : PartialMap X Y :=
  constOn {x₀} (Set.singleton_nonempty x₀) isClosed_singleton y

/-- The domain of `Papers.arxiv_1611_05166.PartialMap.singletonConst` is `{x₀}`. -/
@[simp, grind =]
theorem domain_singletonConst [T1Space X] (x₀ : X) (y : Y) :
    (singletonConst x₀ y).domain = {x₀} :=
  rfl

/-- Evaluation of `Papers.arxiv_1611_05166.PartialMap.singletonConst` always yields `y`. -/
@[simp, grind =]
theorem toFun_singletonConst [T1Space X] (x₀ : X) (y : Y)
    (x : (singletonConst x₀ y).domain) : (singletonConst x₀ y).toFun x = y :=
  rfl

/-- Every singleton-supported partial map
`Papers.arxiv_1611_05166.PartialMap.singletonConst` is continuous. -/
theorem isContinuous_singletonConst [T1Space X] [TopologicalSpace Y] (x₀ : X) (y : Y) :
    (singletonConst x₀ y).IsContinuous :=
  continuous_const

end Constructors

section RealInstances

/-- The identity partial map on a nonempty closed interval `[a, b] ⊆ ℝ`. -/
def idOnIcc (a b : ℝ) (hab : a ≤ b) : PartialMap ℝ ℝ where
  domain := Set.Icc a b
  domain_nonempty := Set.nonempty_Icc.mpr hab
  isClosed_domain := isClosed_Icc
  toFun x := (x : ℝ)

/-- The domain of `Papers.arxiv_1611_05166.PartialMap.idOnIcc a b hab` is `Set.Icc a b`. -/
@[simp, grind =]
theorem domain_idOnIcc (a b : ℝ) (hab : a ≤ b) :
    (idOnIcc a b hab).domain = Set.Icc a b :=
  rfl

/-- Evaluation of `Papers.arxiv_1611_05166.PartialMap.idOnIcc a b hab` returns the coerced
real coordinate. -/
@[simp, grind =]
theorem toFun_idOnIcc (a b : ℝ) (hab : a ≤ b) (x : (idOnIcc a b hab).domain) :
    (idOnIcc a b hab).toFun x = (x : ℝ) :=
  rfl

/-- `Papers.arxiv_1611_05166.PartialMap.idOnIcc a b hab` is continuous. -/
theorem isContinuous_idOnIcc (a b : ℝ) (hab : a ≤ b) : (idOnIcc a b hab).IsContinuous :=
  continuous_subtype_val

/-- The identity partial map on `[0, 1] ⊆ ℝ`. -/
def unitIntervalId : PartialMap ℝ ℝ :=
  idOnIcc 0 1 zero_le_one

/-- The domain of `Papers.arxiv_1611_05166.PartialMap.unitIntervalId` is `Set.Icc (0 : ℝ) 1`. -/
@[simp, grind =]
theorem domain_unitIntervalId : unitIntervalId.domain = Set.Icc (0 : ℝ) 1 :=
  rfl

/-- Evaluation of `Papers.arxiv_1611_05166.PartialMap.unitIntervalId` returns the coerced
real coordinate. -/
@[simp, grind =]
theorem toFun_unitIntervalId (x : unitIntervalId.domain) :
    unitIntervalId.toFun x = (x : ℝ) :=
  rfl

/-- `Papers.arxiv_1611_05166.PartialMap.unitIntervalId` is continuous. -/
theorem isContinuous_unitIntervalId : unitIntervalId.IsContinuous :=
  isContinuous_idOnIcc 0 1 zero_le_one

/-- The graph of `Papers.arxiv_1611_05166.PartialMap.unitIntervalId` is closed in `ℝ × ℝ`. -/
theorem isClosed_graph_unitIntervalId : IsClosed unitIntervalId.graph :=
  unitIntervalId.isClosed_graph isContinuous_unitIntervalId

/-- Constant partial map `0` supported on `{0} ⊆ ℝ`. -/
def zeroConst : PartialMap ℝ ℝ :=
  singletonConst 0 0

/-- `Papers.arxiv_1611_05166.PartialMap.zeroConst` is continuous. -/
theorem isContinuous_zeroConst : zeroConst.IsContinuous :=
  isContinuous_singletonConst 0 0

/-- `unitIntervalId` and `zeroConst` are distinct partial maps on `ℝ`. -/
theorem unitIntervalId_ne_zeroConst : unitIntervalId ≠ zeroConst := by
  intro h
  have hdom : (1 : ℝ) ∈ zeroConst.domain := by
    rw [← congrArg PartialMap.domain h]
    exact ⟨by norm_num, by norm_num⟩
  change (1 : ℝ) ∈ ({0} : Set ℝ) at hdom
  norm_num at hdom

end RealInstances

/-! ### Bornological ideal convergence of partial maps -/

section IdealLim

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A net `u_net : Γ → PartialMap X Y` is *lower bornologically `I`-convergent* to `u` relative
to `b` if for every `b`-bounded `B` and `ε > 0`, the set of `γ` such that
`u.imageOn B₁ ⊆ Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))` for all
`B₁ ⊆ B` belongs to `I.toFilter`. -/
def IsLowerIdealLim (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
    {γ : Γ | ∀ B₁ ⊆ B, u.imageOn B₁ ⊆
      Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))} ∈ I.toFilter

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsLowerIdealLim`. -/
theorem isLowerIdealLim_def (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsLowerIdealLim b I u_net u =
      (∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ∀ B₁ ⊆ B, u.imageOn B₁ ⊆
          Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))} ∈ I.toFilter) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsLowerIdealLim`. -/
@[simp, grind =]
theorem isLowerIdealLim_iff {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsLowerIdealLim b I u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ∀ B₁ ⊆ B, u.imageOn B₁ ⊆
          Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))} ∈ I.toFilter :=
  Iff.rfl

/-- A net `u_net : Γ → PartialMap X Y` is *upper bornologically `I`-convergent* to `u` relative
to `b` if for every `b`-bounded `B` and `ε > 0`, the set of `γ` such that
`(u_net γ).imageOn B₁ ⊆ Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))` for all
`B₁ ⊆ B` belongs to `I.toFilter`. -/
def IsUpperIdealLim (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
    {γ : Γ | ∀ B₁ ⊆ B, (u_net γ).imageOn B₁ ⊆
      Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))} ∈ I.toFilter

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsUpperIdealLim`. -/
theorem isUpperIdealLim_def (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsUpperIdealLim b I u_net u =
      (∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ∀ B₁ ⊆ B, (u_net γ).imageOn B₁ ⊆
          Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))} ∈ I.toFilter) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsUpperIdealLim`. -/
@[simp, grind =]
theorem isUpperIdealLim_iff {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsUpperIdealLim b I u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ∀ B₁ ⊆ B, (u_net γ).imageOn B₁ ⊆
          Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))} ∈ I.toFilter :=
  Iff.rfl

/-- A net `u_net : Γ → PartialMap X Y` *(two-sided) bornologically `I`-converges* to `u`
relative to `b` if it both lower and upper bornologically `I`-converges to `u` relative to `b`. -/
def IsIdealLim (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  IsLowerIdealLim b I u_net u ∧ IsUpperIdealLim b I u_net u

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsIdealLim`. -/
theorem isIdealLim_def (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsIdealLim b I u_net u = (IsLowerIdealLim b I u_net u ∧ IsUpperIdealLim b I u_net u) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsIdealLim`. -/
@[simp, grind =]
theorem isIdealLim_iff {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsIdealLim b I u_net u ↔ IsLowerIdealLim b I u_net u ∧ IsUpperIdealLim b I u_net u :=
  Iff.rfl

/-- Lower bornological `I`-convergence is equivalent to restricting the inner quantifier to
nonempty subsets `B₁ ⊆ B`. -/
theorem isLowerIdealLim_iff_forall_nonempty {b : Bornology X} {Γ : Type*}
    {I : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsLowerIdealLim b I u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ∀ B₁ ⊆ B, B₁.Nonempty → u.imageOn B₁ ⊆
          Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))} ∈ I.toFilter := by
  refine forall₄_congr fun B _ ε _ ↦ ?_
  have hset :
      {γ : Γ | ∀ B₁ ⊆ B, u.imageOn B₁ ⊆
        Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))} =
      {γ : Γ | ∀ B₁ ⊆ B, B₁.Nonempty → u.imageOn B₁ ⊆
        Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))} := by
    ext γ
    refine ⟨fun h B₁ hB₁ _ ↦ h B₁ hB₁, fun h B₁ hB₁ ↦ ?_⟩
    rcases B₁.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact h B₁ hB₁ hne
  rw [hset]

/-- Upper bornological `I`-convergence is equivalent to restricting the inner quantifier to
nonempty subsets `B₁ ⊆ B`. -/
theorem isUpperIdealLim_iff_forall_nonempty {b : Bornology X} {Γ : Type*}
    {I : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsUpperIdealLim b I u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ∀ B₁ ⊆ B, B₁.Nonempty → (u_net γ).imageOn B₁ ⊆
          Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))} ∈ I.toFilter := by
  refine forall₄_congr fun B _ ε _ ↦ ?_
  have hset :
      {γ : Γ | ∀ B₁ ⊆ B, (u_net γ).imageOn B₁ ⊆
        Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))} =
      {γ : Γ | ∀ B₁ ⊆ B, B₁.Nonempty → (u_net γ).imageOn B₁ ⊆
        Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))} := by
    ext γ
    refine ⟨fun h B₁ hB₁ _ ↦ h B₁ hB₁, fun h B₁ hB₁ ↦ ?_⟩
    rcases B₁.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact h B₁ hB₁ hne
  rw [hset]

/-- Two-sided bornological `I`-convergence is equivalent to restricting both inner quantifiers to
nonempty subsets `B₁ ⊆ B`. -/
theorem isIdealLim_iff_forall_nonempty {b : Bornology X} {Γ : Type*}
    {I : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsIdealLim b I u_net u ↔
      (∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ∀ B₁ ⊆ B, B₁.Nonempty → u.imageOn B₁ ⊆
          Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))} ∈ I.toFilter) ∧
      (∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ∀ B₁ ⊆ B, B₁.Nonempty → (u_net γ).imageOn B₁ ⊆
          Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))} ∈ I.toFilter) :=
  and_congr isLowerIdealLim_iff_forall_nonempty isUpperIdealLim_iff_forall_nonempty

/-- Two-sided bornological `I`-convergence implies lower bornological `I`-convergence. -/
theorem IsIdealLim.isLowerIdealLim {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} (h : IsIdealLim b I u_net u) :
    IsLowerIdealLim b I u_net u :=
  h.1

/-- Two-sided bornological `I`-convergence implies upper bornological `I`-convergence. -/
theorem IsIdealLim.isUpperIdealLim {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} (h : IsIdealLim b I u_net u) :
    IsUpperIdealLim b I u_net u :=
  h.2

/-- Antitonicity of `Papers.arxiv_1611_05166.PartialMap.IsLowerIdealLim` in the bornology `b`:
refining `b₂` to `b₁ ≤ b₂` preserves lower bornological `I`-convergence. -/
theorem IsLowerIdealLim.mono_bornology {b₁ b₂ : Bornology X} {Γ : Type*}
    {I : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsLowerIdealLim b₂ I u_net u) (hb : b₁ ≤ b₂) :
    IsLowerIdealLim b₁ I u_net u :=
  fun B hB ε hε ↦ h B (hB.mono hb) ε hε

/-- Antitonicity of `Papers.arxiv_1611_05166.PartialMap.IsUpperIdealLim` in the bornology `b`:
refining `b₂` to `b₁ ≤ b₂` preserves upper bornological `I`-convergence. -/
theorem IsUpperIdealLim.mono_bornology {b₁ b₂ : Bornology X} {Γ : Type*}
    {I : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsUpperIdealLim b₂ I u_net u) (hb : b₁ ≤ b₂) :
    IsUpperIdealLim b₁ I u_net u :=
  fun B hB ε hε ↦ h B (hB.mono hb) ε hε

/-- Antitonicity of `Papers.arxiv_1611_05166.PartialMap.IsIdealLim` in the bornology `b`:
refining `b₂` to `b₁ ≤ b₂` preserves two-sided bornological `I`-convergence. -/
theorem IsIdealLim.mono_bornology {b₁ b₂ : Bornology X} {Γ : Type*}
    {I : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsIdealLim b₂ I u_net u) (hb : b₁ ≤ b₂) :
    IsIdealLim b₁ I u_net u :=
  ⟨h.1.mono_bornology hb, h.2.mono_bornology hb⟩

/-- Monotonicity of `Papers.arxiv_1611_05166.PartialMap.IsLowerIdealLim` in the ideal `I`:
enlarging `I` to `I ≤ J` preserves lower bornological ideal convergence. -/
theorem IsLowerIdealLim.mono_ideal {b : Bornology X} {Γ : Type*}
    {I J : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsLowerIdealLim b I u_net u) (hIJ : I ≤ J) :
    IsLowerIdealLim b J u_net u :=
  fun B hB ε hε ↦ (Order.Ideal.toFilter_le_toFilter_iff.mpr hIJ) (h B hB ε hε)

/-- Monotonicity of `Papers.arxiv_1611_05166.PartialMap.IsUpperIdealLim` in the ideal `I`:
enlarging `I` to `I ≤ J` preserves upper bornological ideal convergence. -/
theorem IsUpperIdealLim.mono_ideal {b : Bornology X} {Γ : Type*}
    {I J : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsUpperIdealLim b I u_net u) (hIJ : I ≤ J) :
    IsUpperIdealLim b J u_net u :=
  fun B hB ε hε ↦ (Order.Ideal.toFilter_le_toFilter_iff.mpr hIJ) (h B hB ε hε)

/-- Monotonicity of `Papers.arxiv_1611_05166.PartialMap.IsIdealLim` in the ideal `I`:
enlarging `I` to `I ≤ J` preserves two-sided bornological ideal convergence. -/
theorem IsIdealLim.mono_ideal {b : Bornology X} {Γ : Type*}
    {I J : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsIdealLim b I u_net u) (hIJ : I ≤ J) :
    IsIdealLim b J u_net u :=
  ⟨h.1.mono_ideal hIJ, h.2.mono_ideal hIJ⟩

/-- A constant net `fun _ ↦ u` lower bornologically `I`-converges to `u` for every bornology `b`
and every ideal `I`. -/
theorem isLowerIdealLim_const (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u : PartialMap X Y) : IsLowerIdealLim b I (fun _ ↦ u) u := by
  intro _ _ ε hε
  refine Filter.mem_of_superset Filter.univ_mem fun _ _ B₁ _ ↦ ?_
  exact (u.imageOn_mono (Metric.self_subset_thickening hε B₁)).trans
    (Metric.self_subset_thickening hε _)

/-- A constant net `fun _ ↦ u` upper bornologically `I`-converges to `u` for every bornology `b`
and every ideal `I`. -/
theorem isUpperIdealLim_const (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u : PartialMap X Y) : IsUpperIdealLim b I (fun _ ↦ u) u := by
  intro _ _ ε hε
  refine Filter.mem_of_superset Filter.univ_mem fun _ _ B₁ _ ↦ ?_
  exact (u.imageOn_mono (Metric.self_subset_thickening hε B₁)).trans
    (Metric.self_subset_thickening hε _)

/-- A constant net `fun _ ↦ u` bornologically `I`-converges to `u` for every bornology `b` and
every ideal `I`. -/
theorem isIdealLim_const (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u : PartialMap X Y) : IsIdealLim b I (fun _ ↦ u) u :=
  ⟨isLowerIdealLim_const b I u, isUpperIdealLim_const b I u⟩

end IdealLim

/-! ### Ordinary net bornological convergence (cofinal-ideal specialization) -/

section NetLim

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A net `u_net : Γ → PartialMap X Y` over a preorder `Γ` is *lower bornologically convergent*
to `u` relative to `b` when it lower bornologically `cofinal Γ`-converges to `u`. -/
def IsLowerLim (b : Bornology X) {Γ : Type*} [Preorder Γ]
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  IsLowerIdealLim b (Order.Ideal.cofinal Γ) u_net u

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsLowerLim`. -/
theorem isLowerLim_def (b : Bornology X) {Γ : Type*} [Preorder Γ]
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsLowerLim b u_net u = IsLowerIdealLim b (Order.Ideal.cofinal Γ) u_net u :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsLowerLim`. -/
@[simp, grind =]
theorem isLowerLim_iff {b : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsLowerLim b u_net u ↔ IsLowerIdealLim b (Order.Ideal.cofinal Γ) u_net u :=
  Iff.rfl

/-- A net `u_net : Γ → PartialMap X Y` over a preorder `Γ` is *upper bornologically convergent*
to `u` relative to `b` when it upper bornologically `cofinal Γ`-converges to `u`. -/
def IsUpperLim (b : Bornology X) {Γ : Type*} [Preorder Γ]
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  IsUpperIdealLim b (Order.Ideal.cofinal Γ) u_net u

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsUpperLim`. -/
theorem isUpperLim_def (b : Bornology X) {Γ : Type*} [Preorder Γ]
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsUpperLim b u_net u = IsUpperIdealLim b (Order.Ideal.cofinal Γ) u_net u :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsUpperLim`. -/
@[simp, grind =]
theorem isUpperLim_iff {b : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsUpperLim b u_net u ↔ IsUpperIdealLim b (Order.Ideal.cofinal Γ) u_net u :=
  Iff.rfl

/-- A net `u_net : Γ → PartialMap X Y` over a preorder `Γ` is *(two-sided) bornologically
convergent* to `u` relative to `b` when it `cofinal Γ`-converges to `u`. -/
def IsLim (b : Bornology X) {Γ : Type*} [Preorder Γ]
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  IsIdealLim b (Order.Ideal.cofinal Γ) u_net u

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsLim`. -/
theorem isLim_def (b : Bornology X) {Γ : Type*} [Preorder Γ]
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsLim b u_net u = IsIdealLim b (Order.Ideal.cofinal Γ) u_net u :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsLim`. -/
@[simp, grind =]
theorem isLim_iff {b : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsLim b u_net u ↔ IsIdealLim b (Order.Ideal.cofinal Γ) u_net u :=
  Iff.rfl

/-- Two-sided net bornological convergence implies lower net bornological convergence. -/
theorem IsLim.isLowerLim {b : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} (h : IsLim b u_net u) :
    IsLowerLim b u_net u :=
  h.1

/-- Two-sided net bornological convergence implies upper net bornological convergence. -/
theorem IsLim.isUpperLim {b : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} (h : IsLim b u_net u) :
    IsUpperLim b u_net u :=
  h.2

/-- Lower bornological net convergence expressed via `Filter.atTop`. -/
theorem isLowerLim_iff_eventually_atTop {b : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsLowerLim b u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ γ in Filter.atTop, ∀ B₁ ⊆ B, u.imageOn B₁ ⊆
          Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁)) := by
  rw [isLowerLim_iff, isLowerIdealLim_iff, Order.Ideal.toFilter_cofinal]
  rfl

/-- Upper bornological net convergence expressed via `Filter.atTop`. -/
theorem isUpperLim_iff_eventually_atTop {b : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsUpperLim b u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ γ in Filter.atTop, ∀ B₁ ⊆ B, (u_net γ).imageOn B₁ ⊆
          Metric.thickening ε (u.imageOn (Metric.thickening ε B₁)) := by
  rw [isUpperLim_iff, isUpperIdealLim_iff, Order.Ideal.toFilter_cofinal]
  rfl

/-- Two-sided bornological net convergence expressed via `Filter.atTop`. -/
theorem isLim_iff_eventually_atTop {b : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsLim b u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ γ in Filter.atTop,
          (∀ B₁ ⊆ B, u.imageOn B₁ ⊆
            Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))) ∧
          (∀ B₁ ⊆ B, (u_net γ).imageOn B₁ ⊆
            Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))) := by
  rw [isLim_iff, isIdealLim_iff, ← isLowerLim_iff, ← isUpperLim_iff,
    isLowerLim_iff_eventually_atTop, isUpperLim_iff_eventually_atTop]
  simp only [Filter.eventually_and, forall_and]

/-- Over a nonempty directed preorder `Γ`, two-sided bornological net convergence holds if and
only if for every `b`-bounded `B` and `ε > 0`, both thickening inclusions hold for all nonempty
`B₁ ⊆ B` eventually past some `γ₀ : Γ`. -/
theorem isLim_iff_exists_ge_nonempty {b : Bornology X} {Γ : Type*} [Preorder Γ]
    [IsDirectedOrder Γ] [Nonempty Γ] {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsLim b u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∃ γ₀ : Γ, ∀ γ ≥ γ₀,
          (∀ B₁ ⊆ B, B₁.Nonempty → u.imageOn B₁ ⊆
            Metric.thickening ε ((u_net γ).imageOn (Metric.thickening ε B₁))) ∧
          (∀ B₁ ⊆ B, B₁.Nonempty → (u_net γ).imageOn B₁ ⊆
            Metric.thickening ε (u.imageOn (Metric.thickening ε B₁))) := by
  rw [isLim_iff, isIdealLim_iff, isLowerIdealLim_iff_forall_nonempty,
    isUpperIdealLim_iff_forall_nonempty, Order.Ideal.toFilter_cofinal]
  change (∀ B, _ → ∀ ε, 0 < ε → ∀ᶠ γ in Filter.atTop, _) ∧
      (∀ B, _ → ∀ ε, 0 < ε → ∀ᶠ γ in Filter.atTop, _) ↔ _
  simp only [← forall_and, ← Filter.eventually_and]
  simp only [Filter.eventually_atTop, ge_iff_le]

/-- Antitonicity of `Papers.arxiv_1611_05166.PartialMap.IsLowerLim` in the bornology `b`. -/
theorem IsLowerLim.mono_bornology {b₁ b₂ : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} (h : IsLowerLim b₂ u_net u) (hb : b₁ ≤ b₂) :
    IsLowerLim b₁ u_net u :=
  IsLowerIdealLim.mono_bornology h hb

/-- Antitonicity of `Papers.arxiv_1611_05166.PartialMap.IsUpperLim` in the bornology `b`. -/
theorem IsUpperLim.mono_bornology {b₁ b₂ : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} (h : IsUpperLim b₂ u_net u) (hb : b₁ ≤ b₂) :
    IsUpperLim b₁ u_net u :=
  IsUpperIdealLim.mono_bornology h hb

/-- Antitonicity of `Papers.arxiv_1611_05166.PartialMap.IsLim` in the bornology `b`. -/
theorem IsLim.mono_bornology {b₁ b₂ : Bornology X} {Γ : Type*} [Preorder Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} (h : IsLim b₂ u_net u) (hb : b₁ ≤ b₂) :
    IsLim b₁ u_net u :=
  IsIdealLim.mono_bornology h hb

/-- A constant net `fun _ ↦ u` lower bornologically converges to `u`. -/
theorem isLowerLim_const (b : Bornology X) {Γ : Type*} [Preorder Γ] (u : PartialMap X Y) :
    IsLowerLim b (fun _ : Γ ↦ u) u :=
  isLowerIdealLim_const b (Order.Ideal.cofinal Γ) u

/-- A constant net `fun _ ↦ u` upper bornologically converges to `u`. -/
theorem isUpperLim_const (b : Bornology X) {Γ : Type*} [Preorder Γ] (u : PartialMap X Y) :
    IsUpperLim b (fun _ : Γ ↦ u) u :=
  isUpperIdealLim_const b (Order.Ideal.cofinal Γ) u

/-- A constant net `fun _ ↦ u` bornologically converges to `u`. -/
theorem isLim_const (b : Bornology X) {Γ : Type*} [Preorder Γ] (u : PartialMap X Y) :
    IsLim b (fun _ : Γ ↦ u) u :=
  isIdealLim_const b (Order.Ideal.cofinal Γ) u

end NetLim

section IdealDAdmissible

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {b : Bornology X}
  {Γ : Type*} [Preorder Γ]

/-- If `I` is $D$-admissible on `Γ`, lower bornological convergence along `Γ` implies lower
bornological `I`-convergence. -/
theorem isLowerIdealLim_of_isLowerLim {I : Order.Ideal (Set Γ)}
    (hI : I.IsDAdmissible) {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsLowerLim b u_net u) :
    IsLowerIdealLim b I u_net u :=
  h.mono_ideal (Order.Ideal.isDAdmissible_iff_cofinal_le.mp hI)

/-- If `I` is $D$-admissible on `Γ`, upper bornological convergence along `Γ` implies upper
bornological `I`-convergence. -/
theorem isUpperIdealLim_of_isUpperLim {I : Order.Ideal (Set Γ)}
    (hI : I.IsDAdmissible) {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsUpperLim b u_net u) :
    IsUpperIdealLim b I u_net u :=
  h.mono_ideal (Order.Ideal.isDAdmissible_iff_cofinal_le.mp hI)

/-- If `I` is $D$-admissible on `Γ`, two-sided bornological convergence along `Γ` implies
two-sided bornological `I`-convergence. -/
theorem isIdealLim_of_isLim {I : Order.Ideal (Set Γ)}
    (hI : I.IsDAdmissible) {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (h : IsLim b u_net u) :
    IsIdealLim b I u_net u :=
  h.mono_ideal (Order.Ideal.isDAdmissible_iff_cofinal_le.mp hI)

end IdealDAdmissible

section BornologyCofinal

/-- Lower bornological convergence of subsets along `(Order.Ideal.cofinal Γ).toFilter` coincides
with eventual inclusion along `Filter.atTop`. -/
theorem isLowerFilterLim_cofinal_iff_eventually_atTop {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} {Γ : Type*} [Preorder Γ] {D_net : Γ → Set X} {D : Set X} :
    Bornology.IsLowerFilterLim b (Order.Ideal.cofinal Γ).toFilter D_net D ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ γ in Filter.atTop, D ∩ B ⊆ Metric.thickening ε (D_net γ) := by
  rw [Bornology.isLowerFilterLim_iff, Order.Ideal.toFilter_cofinal]
  rfl

/-- Upper bornological convergence of subsets along `(Order.Ideal.cofinal Γ).toFilter` coincides
with eventual inclusion along `Filter.atTop`. -/
theorem isUpperFilterLim_cofinal_iff_eventually_atTop {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} {Γ : Type*} [Preorder Γ] {D_net : Γ → Set X} {D : Set X} :
    Bornology.IsUpperFilterLim b (Order.Ideal.cofinal Γ).toFilter D_net D ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ γ in Filter.atTop, D_net γ ∩ B ⊆ Metric.thickening ε D := by
  rw [Bornology.isUpperFilterLim_iff, Order.Ideal.toFilter_cofinal]
  rfl

/-- Two-sided bornological convergence of subsets along `(Order.Ideal.cofinal Γ).toFilter`
coincides with eventual inclusion along `Filter.atTop`. -/
theorem isFilterLim_cofinal_iff_eventually_atTop {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} {Γ : Type*} [Preorder Γ] {D_net : Γ → Set X} {D : Set X} :
    Bornology.IsFilterLim b (Order.Ideal.cofinal Γ).toFilter D_net D ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ γ in Filter.atTop,
          D ∩ B ⊆ Metric.thickening ε (D_net γ) ∧ D_net γ ∩ B ⊆ Metric.thickening ε D := by
  rw [Bornology.isFilterLim_iff, isLowerFilterLim_cofinal_iff_eventually_atTop,
    isUpperFilterLim_cofinal_iff_eventually_atTop]
  simp only [← forall_and, ← Filter.eventually_and]

end BornologyCofinal

section Benchmarks

/-- Sequence of vertically shifted identity maps `x ↦ x + 1 / (n + 1)` on `[0, 1]`. -/
noncomputable def unitIntervalShiftSeq (n : ℕ) : PartialMap ℝ ℝ where
  domain := Set.Icc 0 1
  domain_nonempty := Set.nonempty_Icc.mpr zero_le_one
  isClosed_domain := isClosed_Icc
  toFun x := (x : ℝ) + 1 / ((n : ℝ) + 1)

/-- The domain of `unitIntervalShiftSeq n` is `Set.Icc (0 : ℝ) 1`. -/
@[simp, grind =]
theorem domain_unitIntervalShiftSeq (n : ℕ) :
    (unitIntervalShiftSeq n).domain = Set.Icc (0 : ℝ) 1 :=
  rfl

/-- Evaluation of `unitIntervalShiftSeq n` adds `1 / (n + 1)`. -/
@[simp, grind =]
theorem toFun_unitIntervalShiftSeq (n : ℕ) (x : (unitIntervalShiftSeq n).domain) :
    (unitIntervalShiftSeq n).toFun x = (x : ℝ) + 1 / ((n : ℝ) + 1) :=
  rfl

/-- Concrete non-constant convergence witness: the shifted maps `x ↦ x + 1 / (n + 1)` on `[0, 1]`
bornologically converge to `unitIntervalId` relative to the metric bornology on `ℝ` and
`I`-converge along `Order.Ideal.evenExtensionIdeal`. -/
theorem isIdealLim_unitIntervalShiftSeq_evenExtension :
    IsIdealLim (inferInstance : Bornology ℝ) Order.Ideal.evenExtensionIdeal
      unitIntervalShiftSeq unitIntervalId := by
  have hlim : IsLim (inferInstance : Bornology ℝ) unitIntervalShiftSeq unitIntervalId := by
    rw [isLim_iff_eventually_atTop]
    intro B _ ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      exact (one_div_le_one_div_of_le hpos hle).trans_lt hN
    refine ⟨?_, ?_⟩
    · intro B₁ _ y hy
      obtain ⟨x, hxB₁, rfl⟩ := (unitIntervalId.mem_imageOn_iff B₁ y).mp hy
      have hx_th : (x : ℝ) ∈ Metric.thickening ε B₁ := Metric.self_subset_thickening hε B₁ hxB₁
      have himg : (x : ℝ) + 1 / ((n : ℝ) + 1) ∈
          (unitIntervalShiftSeq n).imageOn (Metric.thickening ε B₁) :=
        ⟨⟨x.1, x.2⟩, hx_th, rfl⟩
      refine Metric.mem_thickening_iff.mpr ⟨_, himg, ?_⟩
      rw [toFun_unitIntervalId, Real.dist_eq,
        show (x : ℝ) - ((x : ℝ) + 1 / ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) by ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hlt
    · intro B₁ _ y hy
      obtain ⟨x, hxB₁, rfl⟩ := ((unitIntervalShiftSeq n).mem_imageOn_iff B₁ y).mp hy
      have hx_th : (x : ℝ) ∈ Metric.thickening ε B₁ := Metric.self_subset_thickening hε B₁ hxB₁
      have himg : (x : ℝ) ∈ unitIntervalId.imageOn (Metric.thickening ε B₁) :=
        ⟨⟨x.1, x.2⟩, hx_th, rfl⟩
      refine Metric.mem_thickening_iff.mpr ⟨_, himg, ?_⟩
      rw [toFun_unitIntervalShiftSeq, Real.dist_eq,
        show (x : ℝ) + 1 / ((n : ℝ) + 1) - (x : ℝ) = 1 / ((n : ℝ) + 1) by ring,
        abs_of_pos (by positivity)]
      exact hlt
  exact isIdealLim_of_isLim Order.Ideal.isDAdmissible_evenExtensionIdeal hlim

/-- Concrete negative witness: the constant net `fun _ : ℕ ↦ zeroConst` does not converge to
`unitIntervalId` relative to the metric bornology on `ℝ`. -/
theorem not_isLim_const_zeroConst_unitIntervalId :
    ¬ IsLim (inferInstance : Bornology ℝ) (fun _ : ℕ ↦ zeroConst) unitIntervalId := by
  intro h
  have hlow := (isLowerLim_iff_eventually_atTop.mp h.isLowerLim) {1}
    Bornology.isBounded_singleton (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlow
  have hsub := hN N le_rfl {1} Subset.rfl
  have hmem : (1 : ℝ) ∈ unitIntervalId.imageOn {1} :=
    ⟨⟨1, by norm_num, by norm_num⟩, Set.mem_singleton _, rfl⟩
  have himg_empty : zeroConst.imageOn (Metric.thickening (1 / 2) {1}) = ∅ := by
    ext y
    simp only [mem_imageOn_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx _
    have hx0 : (x : ℝ) = 0 := Set.mem_singleton_iff.mp x.2
    rw [Metric.thickening_singleton, Metric.mem_ball, hx0, Real.dist_eq] at hx
    norm_num at hx
  have hmem' := hsub hmem
  rw [himg_empty] at hmem'
  simp at hmem'

end Benchmarks

end PartialMap

end Papers.arxiv_1611_05166
