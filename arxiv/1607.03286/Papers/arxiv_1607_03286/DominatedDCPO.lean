module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weng Kin Ho, Jean Goubault-Larrecq, Achim Jung, and Xiaoyong Xi, "The Ho-Zhao problem",
arXiv:1607.03286v2, https://arxiv.org/abs/1607.03286v2 (DOI: 10.23638/LMCS-14(1:7)2018).
Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Topology.DomainTopology.Rudin
public import Papers.arxiv_1607_03286.HoXiIrreducibles
public import Papers.arxiv_1607_03286.JohnstoneDCPO
public import Papers.arxiv_1607_03286.OrderSobrification

/-!
# Dominated DCPOs, Coherence, and Concrete Separating Examples

Formalization of Sections 2.4, 2.5, 3 (dominance and order-sobrification non-isomorphism of
Johnstone's dcpo), 5.4 (non-dominance of the Ho--Xi dcpo, Proposition 5.7), and the Final Remarks
of Ho, Goubault-Larrecq, Jung, and Xi, *The Ho-Zhao problem* (`arXiv:1607.03286v2`,
LMCS 14(1:7) 2018).

We introduce the relation $A' \triangleleft A$ and lower sections $\nabla A$ on the order
sobrification $\widehat{D}$, prove that $A = \bigvee \nabla A$ and $\nabla A$ is Scott-irreducible,
define the intrinsic relation $x' \prec x$ and $\prec$-compact locus $K(D)$ on strongly complete
dcpos, prove Scott-closedness of $\{a \in D \mid a \prec x\}$ and the implication
$A' \triangleleft A \implies A' \prec A$, define dominated dcpos
(`Papers.arxiv_1607_03286.IsDominatedDCPO`), and establish their $\Gamma$-faithfulness via the
order isomorphism $D \cong K(\widehat{D})$. We then prove that strongly complete dcpos,
bounded-complete dcpos (`Papers.arxiv_1607_03286.IsBoundedCompleteDCPO`), complete lattices, dcpos
with sober Scott topologies, continuous dcpos, order sobrifications, and dcpos whose Scott
topologies are well-filtered and compact-saturated coherent
(`Papers.arxiv_1607_03286.IsCompactSaturatedCoherent`) are all dominated. Finally, we prove that
Johnstone's non-sober dcpo $\mathcal{S}$ is dominated (so $\Gamma(\mathcal{S}) \not\cong
\Gamma(\widehat{\mathcal{S}})$), whereas the Ho--Xi dcpo $\mathcal{H}$ is not dominated, and that
the isomorphism class of $\mathcal{H}$ is a $\Gamma$-faithful class of dcpos not contained in
$\mathbf{domDCPO}$.

## Main declarations & source correspondence (`revision.tex`)

All declarations live under `namespace Papers.arxiv_1607_03286`:

- Section 2.4 (*Dominated dcpos*, Prop. 2.6 `\label{prop:nabla-irr}`, Prop. 2.8
  `\label{prop:prec-downset}`, Prop. 2.9, Lem. 2.11, Prop. 2.12, Thm. 2.13
  `\label{dominated->faithful}`, Thm. 2.14): `OrderSobrification.DominatedBelow`,
  `OrderSobrification.dominatedBelow_self_iff_mem_range_unit`, `OrderSobrification.nabla`,
  `OrderSobrification.isLUB_nabla`, `OrderSobrification.isIrreducible_nabla`,
  `OrderSobrification.irredSup_nabla`, `IrredWayBelow`, `IrredWayBelow.le`,
  `irredWayBelow_iff_of_orderIso`, `IsIrredCompact`, `irredCompactSet`,
  `irredCompactSetOrderIso`, `isClosed_irredWayBelow_Iic`,
  `OrderSobrification.DominatedBelow.irredWayBelow`, `IsDominatedDCPO`,
  `IsDominatedDCPO.of_orderIso`, `isDominatedDCPO_iff_irredWayBelow_imp_dominatedBelow`,
  `OrderSobrification.dominatedBelow_iff_irredWayBelow`,
  `OrderSobrification.isIrredCompact_iff_mem_range_unit`,
  `OrderSobrification.irredCompactSet_eq_range_unit`,
  `OrderSobrification.unitIrredCompactOrderIso`,
  `OrderSobrification.orderIsoOfSobrificationOrderIso`,
  `IsDominatedDCPO.tfae_orderIso`, `isGammaFaithful_isDominatedDCPO`
- Section 2.5 (*Examples*, Thm. 2.15 `\label{thm:dominated}`, Lem. 2.16
  `\label{lem: ub(A) is compact saturated}`, Prop. 2.17
  `\label{prop: filtered and coherent implies dominated}`):
  `IsStronglyCompleteDCPO.isDominatedDCPO`, `IsBoundedCompleteDCPO`,
  `IsBoundedCompleteDCPO.isDominatedDCPO`, `instIsBoundedCompleteDCPOSubsingletonSetNat`,
  `instNoTopOrderSubsingletonSetNat`, `not_isDirectedComplete_withBot_nat`,
  `exists_isBoundedCompleteDCPO_and_noTopOrder`, `instIsBoundedCompleteDCPOOfCompleteLattice`,
  `isDominatedDCPO_of_completeLattice`, `isStronglyCompleteDCPO_of_quasiSober_withScott`,
  `isDominatedDCPO_of_quasiSober_withScott`, `isDominatedDCPO_of_isContinuousPreorder`,
  `OrderSobrification.instIsDominatedDCPO`, `IsCompactSaturatedCoherent`,
  `isCompactSaturated_inter`, `isCompactSaturated_upperBounds_withScott`,
  `isDominatedDCPO_of_isWellFilteredSpace_of_isCompactSaturatedCoherent`,
  `isCompactSaturatedCoherent_withScott_of_linearOrder`,
  `isWellFilteredSpace_withScott_unitInterval`,
  `isCompactSaturatedCoherent_withScott_unitInterval`,
  `exists_nontrivial_isWellFilteredSpace_and_isCompactSaturatedCoherent_withScott`
- Section 3 (Prop. 3.2 `\label{prop: Johnstone is dominated}` and Rem. 3.3):
  `JohnstoneDCPO.not_isStronglyCompleteDCPO`, `JohnstoneDCPO.instIsDominatedDCPO`,
  `JohnstoneDCPO.isEmpty_orderIso_sobrification`,
  `JohnstoneDCPO.isEmpty_closeds_orderIso_sobrification`
- Section 5.4 (Prop. 5.7 `\label{prop: hoxi is not dominated}`) and Final Remarks
  (`\label{sec: conclusion}`): `HoXiPoset.not_isDominatedDCPO`,
  `HoXiPoset.isGammaFaithful_singleton`, `HoXiPoset.exists_not_isDominatedDCPO_of_singleton`,
  `exists_isGammaFaithful_not_forall_isDominatedDCPO`
-/

@[expose] public section

universe u

open Set Topology Order

/-! ### Section 2.4: Dominated DCPOs and $\Gamma$-Faithfulness -/

namespace Papers.arxiv_1607_03286

namespace OrderSobrification

section Preorder

variable {D : Type*} [Preorder D]

/-- The dominance relation $A' \triangleleft A$ on `Papers.arxiv_1607_03286.OrderSobrification D`,
holding when `A'` is contained in the principal downset `Set.Iic x` of some element `x ∈ A`. -/
def DominatedBelow (A' A : OrderSobrification D) : Prop :=
  ∃ x ∈ (A : Set (WithScott D)), (A' : Set (WithScott D)) ⊆ Set.Iic x

/-- Unfolding equation for `Papers.arxiv_1607_03286.OrderSobrification.DominatedBelow`. -/
theorem dominatedBelow_def (A' A : OrderSobrification D) :
    DominatedBelow A' A =
      (∃ x ∈ (A : Set (WithScott D)), (A' : Set (WithScott D)) ⊆ Set.Iic x) := rfl

/-- Unfolding characterization of `Papers.arxiv_1607_03286.OrderSobrification.DominatedBelow`. -/
@[simp, grind =]
theorem dominatedBelow_iff {A' A : OrderSobrification D} :
    DominatedBelow A' A ↔
      ∃ x ∈ (A : Set (WithScott D)), (A' : Set (WithScott D)) ⊆ Set.Iic x := Iff.rfl

/-- `Papers.arxiv_1607_03286.OrderSobrification.DominatedBelow A' A` implies `A' ≤ A`. -/
theorem DominatedBelow.le {A' A : OrderSobrification D} (h : DominatedBelow A' A) : A' ≤ A := by
  obtain ⟨x, hxA, hsub⟩ := h
  exact hsub.trans (A.isLowerSet.Iic_subset hxA)

/-- `Papers.arxiv_1607_03286.OrderSobrification.DominatedBelow` is downward closed in its first
argument. -/
theorem DominatedBelow.mono_left {A₁ A₂ A : OrderSobrification D} (h₁₂ : A₁ ≤ A₂)
    (h₂ : DominatedBelow A₂ A) : DominatedBelow A₁ A := by
  obtain ⟨x, hxA, hsub⟩ := h₂
  exact ⟨x, hxA, Subset.trans h₁₂ hsub⟩

/-- `Papers.arxiv_1607_03286.OrderSobrification.DominatedBelow` is upward closed in its second
argument. -/
theorem DominatedBelow.mono_right {A' A₁ A₂ : OrderSobrification D} (h' : DominatedBelow A' A₁)
    (h₁₂ : A₁ ≤ A₂) : DominatedBelow A' A₂ := by
  obtain ⟨x, hxA₁, hsub⟩ := h'
  exact ⟨x, h₁₂ hxA₁, hsub⟩

/-- An element `A` of `Papers.arxiv_1607_03286.OrderSobrification D` satisfies `DominatedBelow A A`
if and only if it is a principal ideal in `Set.range
Papers.arxiv_1607_03286.OrderSobrification.unit`. -/
theorem dominatedBelow_self_iff_mem_range_unit {A : OrderSobrification D} :
    DominatedBelow A A ↔ A ∈ Set.range (unit (D := D)) := by
  constructor
  · rintro ⟨x, hxA, hsub⟩
    refine ⟨WithScott.ofScott x, OrderSobrification.ext ?_⟩
    rw [coe_unit, WithScott.toScott_ofScott]
    exact Subset.antisymm (A.isLowerSet.Iic_subset hxA) hsub
  · rintro ⟨d, rfl⟩
    exact ⟨WithScott.toScott d, mem_unit_iff.mpr le_rfl, Subset.rfl⟩

/-- The collection $\nabla A = \{A' \in \widehat{D} \mid A' \triangleleft A\}$ viewed as a subset
of `Topology.WithScott (Papers.arxiv_1607_03286.OrderSobrification D)`. -/
def nabla (A : OrderSobrification D) : Set (WithScott (OrderSobrification D)) :=
  {A' | DominatedBelow (WithScott.ofScott A') A}

/-- Unfolding equation for `Papers.arxiv_1607_03286.OrderSobrification.nabla`. -/
theorem nabla_def (A : OrderSobrification D) :
    nabla A = {A' | DominatedBelow (WithScott.ofScott A') A} := rfl

/-- Membership characterization for `Papers.arxiv_1607_03286.OrderSobrification.nabla`. -/
@[simp, grind =]
theorem mem_nabla_iff {A : OrderSobrification D} {A' : WithScott (OrderSobrification D)} :
    A' ∈ nabla A ↔ DominatedBelow (WithScott.ofScott A') A := Iff.rfl

/-- For every `A : Papers.arxiv_1607_03286.OrderSobrification D`,
`Papers.arxiv_1607_03286.OrderSobrification.nabla A` is a lower set in `Topology.WithScott
(Papers.arxiv_1607_03286.OrderSobrification D)`. -/
theorem isLowerSet_nabla (A : OrderSobrification D) : IsLowerSet (nabla A) :=
  fun _ _ hle h ↦ h.mono_left hle

/-- Every element `A` of `Papers.arxiv_1607_03286.OrderSobrification D` is the least upper bound of
`Papers.arxiv_1607_03286.OrderSobrification.nabla A`. -/
theorem isLUB_nabla (A : OrderSobrification D) :
    IsLUB (WithScott.ofScott '' nabla A) A := by
  refine ⟨?_, fun C hC x hxA ↦ ?_⟩
  · rintro _ ⟨A', hA', rfl⟩
    exact (mem_nabla_iff.mp hA').le
  · have hmem : WithScott.toScott (unit (WithScott.ofScott x)) ∈ nabla A :=
      mem_nabla_iff.mpr ⟨x, hxA, by rw [WithScott.ofScott_toScott, coe_unit,
        WithScott.toScott_ofScott]⟩
    have hle : unit (WithScott.ofScott x) ≤ C :=
      hC (Set.mem_image_of_mem WithScott.ofScott hmem)
    exact hle (mem_unit_iff.mpr le_rfl)

/-- For every `A : Papers.arxiv_1607_03286.OrderSobrification D`,
`Papers.arxiv_1607_03286.OrderSobrification.nabla A` is irreducible in `Topology.WithScott
(Papers.arxiv_1607_03286.OrderSobrification D)`. -/
theorem isIrreducible_nabla (A : OrderSobrification D) : IsIrreducible (nabla A) := by
  let u_scott := WithScott.toScott ∘ unit (D := D) ∘ WithScott.ofScott
  let 𝒜 : Set (WithScott (OrderSobrification D)) := u_scott '' (A : Set (WithScott D))
  have h𝒜irr : IsIrreducible 𝒜 := A.isIrreducible.image u_scott continuous_unit.continuousOn
  have h𝒜sub : 𝒜 ⊆ nabla A := by
    rintro _ ⟨x, hxA, rfl⟩
    exact mem_nabla_iff.mpr ⟨x, hxA, by
      simp only [u_scott, Function.comp_apply, WithScott.ofScott_toScott, coe_unit,
        WithScott.toScott_ofScott]
      exact Subset.rfl⟩
  refine ⟨h𝒜irr.nonempty.mono h𝒜sub,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun ℳ 𝒩 hℳ h𝒩 hcov ↦ ?_⟩
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp h𝒜irr.isPreirreducible ℳ 𝒩 hℳ h𝒩
      (h𝒜sub.trans hcov) with h𝒜ℳ | h𝒜𝒩
  · left
    have hlow : IsLowerSet ℳ := IsScott.isLowerSet_of_isClosed hℳ
    intro A' hA'
    obtain ⟨x, hxA, hsub⟩ := mem_nabla_iff.mp hA'
    have hle : A' ≤ u_scott x := by
      change ((WithScott.ofScott A' : OrderSobrification D) : Set (WithScott D)) ⊆
        (unit (WithScott.ofScott x) : Set (WithScott D))
      simpa only [coe_unit, WithScott.toScott_ofScott] using hsub
    exact hlow hle (h𝒜ℳ ⟨x, hxA, rfl⟩)
  · right
    have hlow : IsLowerSet 𝒩 := IsScott.isLowerSet_of_isClosed h𝒩
    intro A' hA'
    obtain ⟨x, hxA, hsub⟩ := mem_nabla_iff.mp hA'
    have hle : A' ≤ u_scott x := by
      change ((WithScott.ofScott A' : OrderSobrification D) : Set (WithScott D)) ⊆
        (unit (WithScott.ofScott x) : Set (WithScott D))
      simpa only [coe_unit, WithScott.toScott_ofScott] using hsub
    exact hlow hle (h𝒜𝒩 ⟨x, hxA, rfl⟩)

/-- Supremum identity $\bigvee \nabla A = A$ for `Papers.arxiv_1607_03286.OrderSobrification.nabla`.
-/
@[simp]
theorem irredSup_nabla (A : OrderSobrification D) :
    irredSup (nabla A) (isIrreducible_nabla A) = A :=
  (isLUB_irredSup (isIrreducible_nabla A)).unique (isLUB_nabla A)

end Preorder

end OrderSobrification

section IrredWayBelow

/-- The intrinsic relation $x' \prec x$ on a strongly complete dcpo `D`, holding when `x'` belongs
to every Scott-closed irreducible subset `A` of `D` whose supremum lies above `x`. -/
def IrredWayBelow {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] (x' x : D) : Prop :=
  ∀ A : OrderSobrification D,
    x ≤ irredSup (A : Set (WithScott D)) A.isIrreducible → WithScott.toScott x' ∈ A

/-- Unfolding equation for `Papers.arxiv_1607_03286.IrredWayBelow`. -/
theorem irredWayBelow_def {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] (x' x : D) :
    IrredWayBelow x' x =
      ∀ A : OrderSobrification D,
        x ≤ irredSup (A : Set (WithScott D)) A.isIrreducible → WithScott.toScott x' ∈ A := rfl

/-- Unfolding characterization of `Papers.arxiv_1607_03286.IrredWayBelow`. -/
@[simp, grind =]
theorem irredWayBelow_iff {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] {x' x : D} :
    IrredWayBelow x' x ↔
      ∀ A : OrderSobrification D,
        x ≤ irredSup (A : Set (WithScott D)) A.isIrreducible → WithScott.toScott x' ∈ A := Iff.rfl

private lemma irredSup_unit {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] (x : D) :
    irredSup (OrderSobrification.unit x : Set (WithScott D))
      (OrderSobrification.unit x).isIrreducible = x := by
  refine (isLUB_irredSup (OrderSobrification.unit x).isIrreducible).unique ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact OrderSobrification.mem_unit_iff.mp hy
  · exact hb ⟨WithScott.toScott x, OrderSobrification.mem_unit_iff.mpr le_rfl, rfl⟩

/-- `Papers.arxiv_1607_03286.IrredWayBelow x' x` implies `x' ≤ x`. -/
theorem IrredWayBelow.le {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] {x' x : D}
    (h : IrredWayBelow x' x) : x' ≤ x := by
  have hmem := h (OrderSobrification.unit x) (by rw [irredSup_unit])
  exact OrderSobrification.mem_unit_iff.mp hmem

/-- Monotonicity of `Papers.arxiv_1607_03286.IrredWayBelow`: if `x₁ ≤ x₂`, `y₂ ≤ y₁`, and
`IrredWayBelow x₂ y₂`, then `IrredWayBelow x₁ y₁`. -/
theorem IrredWayBelow.mono {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D]
    {x₁ x₂ y₁ y₂ : D} (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) (h : IrredWayBelow x₂ y₂) :
    IrredWayBelow x₁ y₁ :=
  fun A hy₁ ↦ A.isLowerSet hx (h A (hy.trans hy₁))

private lemma irredSup_orderIsoOfClosedsOrderIso {D E : Type*}
    [PartialOrder D] [IsStronglyCompleteDCPO D] [PartialOrder E] [IsStronglyCompleteDCPO E]
    (e : D ≃o E) (A : OrderSobrification D) :
    irredSup (OrderSobrification.orderIsoOfClosedsOrderIso
        (homeomorphClosedsOrderIso (withScottHomeomorph e)) A : Set (WithScott E))
      (OrderSobrification.orderIsoOfClosedsOrderIso
        (homeomorphClosedsOrderIso (withScottHomeomorph e)) A).isIrreducible =
      e (irredSup (A : Set (WithScott D)) A.isIrreducible) := by
  let B := OrderSobrification.orderIsoOfClosedsOrderIso
    (homeomorphClosedsOrderIso (withScottHomeomorph e)) A
  have himg : WithScott.ofScott '' (B : Set (WithScott E)) =
      e '' (WithScott.ofScott '' (A : Set (WithScott D))) := by
    ext y
    simp only [B, OrderSobrification.coe_orderIsoOfClosedsOrderIso_apply,
      homeomorphClosedsOrderIso_apply, mem_image, withScottHomeomorph_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨WithScott.ofScott a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨WithScott.toScott (e (WithScott.ofScott a)), ⟨a, ha, rfl⟩, rfl⟩
  refine (isLUB_irredSup B.isIrreducible).unique ?_
  rw [himg]
  exact e.isLUB_image.mpr (by rw [e.symm_apply_apply]; exact isLUB_irredSup A.isIrreducible)

private lemma irredWayBelow_of_apply {D E : Type*}
    [PartialOrder D] [IsStronglyCompleteDCPO D] [PartialOrder E] [IsStronglyCompleteDCPO E]
    (e : D ≃o E) {x' x : D} (h : IrredWayBelow (e x') (e x)) : IrredWayBelow x' x := by
  intro A hx
  let hHomeo := withScottHomeomorph e
  let B := OrderSobrification.orderIsoOfClosedsOrderIso (homeomorphClosedsOrderIso hHomeo) A
  have hex : e x ≤ irredSup (B : Set (WithScott E)) B.isIrreducible := by
    rw [irredSup_orderIsoOfClosedsOrderIso e A]
    exact e.monotone hx
  have hmem : WithScott.toScott (e x') ∈ (B : Set (WithScott E)) := h B hex
  change WithScott.toScott (e x') ∈ hHomeo '' (A : Set (WithScott D)) at hmem
  obtain ⟨a, haA, haeq⟩ := hmem
  have hxeq : a = WithScott.toScott x' :=
    hHomeo.injective (haeq.trans (withScottHomeomorph_apply e _).symm)
  exact hxeq ▸ haA

/-- Order isomorphisms between strongly complete dcpos preserve and reflect
`Papers.arxiv_1607_03286.IrredWayBelow`. -/
theorem irredWayBelow_iff_of_orderIso {D E : Type*}
    [PartialOrder D] [IsStronglyCompleteDCPO D] [PartialOrder E] [IsStronglyCompleteDCPO E]
    (e : D ≃o E) {x' x : D} : IrredWayBelow (e x') (e x) ↔ IrredWayBelow x' x :=
  ⟨irredWayBelow_of_apply e, fun h ↦ irredWayBelow_of_apply e.symm (by simpa using h)⟩

/-- An element `x` of a strongly complete dcpo `D` is *$\prec$-compact* if `IrredWayBelow x x`. -/
def IsIrredCompact {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] (x : D) : Prop :=
  IrredWayBelow x x

/-- Unfolding equation for `Papers.arxiv_1607_03286.IsIrredCompact`. -/
theorem isIrredCompact_def {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] (x : D) :
    IsIrredCompact x = IrredWayBelow x x := rfl

/-- Unfolding characterization of `Papers.arxiv_1607_03286.IsIrredCompact`. -/
@[simp, grind =]
theorem isIrredCompact_iff {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] {x : D} :
    IsIrredCompact x ↔ IrredWayBelow x x := Iff.rfl

/-- Order isomorphisms preserve and reflect `Papers.arxiv_1607_03286.IsIrredCompact`. -/
theorem isIrredCompact_iff_of_orderIso {D E : Type*}
    [PartialOrder D] [IsStronglyCompleteDCPO D] [PartialOrder E] [IsStronglyCompleteDCPO E]
    (e : D ≃o E) {x : D} : IsIrredCompact (e x) ↔ IsIrredCompact x :=
  irredWayBelow_iff_of_orderIso e

/-- The subset $K(D) = \{x \in D \mid x \prec x\}$ of $\prec$-compact elements of a strongly
complete dcpo `D`. -/
def irredCompactSet (D : Type*) [PartialOrder D] [IsStronglyCompleteDCPO D] : Set D :=
  {x : D | IsIrredCompact x}

/-- Unfolding equation for `Papers.arxiv_1607_03286.irredCompactSet`. -/
theorem irredCompactSet_def (D : Type*) [PartialOrder D] [IsStronglyCompleteDCPO D] :
    irredCompactSet D = {x : D | IsIrredCompact x} := rfl

/-- Membership characterization for `Papers.arxiv_1607_03286.irredCompactSet`. -/
@[simp, grind =]
theorem mem_irredCompactSet_iff {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D] {x : D} :
    x ∈ irredCompactSet D ↔ IsIrredCompact x := Iff.rfl

/-- An order isomorphism `e : D ≃o E` between strongly complete dcpos restricts to an order
isomorphism `irredCompactSet D ≃o irredCompactSet E`. -/
def irredCompactSetOrderIso {D E : Type*}
    [PartialOrder D] [IsStronglyCompleteDCPO D] [PartialOrder E] [IsStronglyCompleteDCPO E]
    (e : D ≃o E) : irredCompactSet D ≃o irredCompactSet E where
  toFun x := ⟨e x.1, (isIrredCompact_iff_of_orderIso e).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (isIrredCompact_iff_of_orderIso e.symm).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff'

/-- Coercion rule for `Papers.arxiv_1607_03286.irredCompactSetOrderIso`. -/
@[simp]
theorem coe_irredCompactSetOrderIso_apply {D E : Type*}
    [PartialOrder D] [IsStronglyCompleteDCPO D] [PartialOrder E] [IsStronglyCompleteDCPO E]
    (e : D ≃o E) (x : irredCompactSet D) :
    (irredCompactSetOrderIso e x : E) = e x.1 := rfl

/-- Inverse coercion rule for `Papers.arxiv_1607_03286.irredCompactSetOrderIso`. -/
@[simp]
theorem coe_irredCompactSetOrderIso_symm_apply {D E : Type*}
    [PartialOrder D] [IsStronglyCompleteDCPO D] [PartialOrder E] [IsStronglyCompleteDCPO E]
    (e : D ≃o E) (y : irredCompactSet E) :
    ((irredCompactSetOrderIso e).symm y : D) = e.symm y.1 := rfl

/-- In any strongly complete dcpo `D`, the lower section `{a ∈ D | a ≺ x}` is Scott-closed for
every `x : D`. -/
theorem isClosed_irredWayBelow_Iic {D : Type*} [PartialOrder D] [IsStronglyCompleteDCPO D]
    (x : D) : IsClosed {a : WithScott D | IrredWayBelow (WithScott.ofScott a) x} := by
  rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨fun a b hba ha ↦ ha.mono hba le_rfl, fun S hS hne hdir u hu A hxA ↦ ?_⟩
  have hsub : S ⊆ (A : Set (WithScott D)) := fun a haS ↦ by
    have hmem : WithScott.toScott (WithScott.ofScott a) ∈ (A : Set (WithScott D)) := hS haS A hxA
    rwa [WithScott.toScott_ofScott] at hmem
  have huA : u ∈ (A : Set (WithScott D)) := A.dirSupClosed hsub hne hdir hu
  rwa [WithScott.toScott_ofScott]

end IrredWayBelow

namespace OrderSobrification

/-- For any preorder `D` and elements `A', A : Papers.arxiv_1607_03286.OrderSobrification D`,
`DominatedBelow A' A` implies `IrredWayBelow A' A`. -/
theorem DominatedBelow.irredWayBelow {D : Type*} [Preorder D] {A' A : OrderSobrification D}
    (h : DominatedBelow A' A) : IrredWayBelow A' A := by
  intro 𝒜 hA
  have hsup : irredSup (𝒜 : Set (WithScott (OrderSobrification D))) 𝒜.isIrreducible =
      ⟨setBiUnion 𝒜, isClosed_setBiUnion 𝒜.isClosed, isIrreducible_setBiUnion 𝒜.isIrreducible⟩ :=
    (isLUB_irredSup 𝒜.isIrreducible).unique
      (isLUB_setBiUnion_of_isClosed 𝒜.isClosed 𝒜.isIrreducible)
  obtain ⟨x, hxA, hsub⟩ := h
  have hxU : x ∈ setBiUnion (𝒜 : Set (WithScott (OrderSobrification D))) := by
    have hAle : (A : Set (WithScott D)) ⊆ setBiUnion 𝒜 := by
      rw [hsup] at hA
      exact hA
    exact hAle hxA
  obtain ⟨B, hB𝒜, hxB⟩ := mem_setBiUnion_iff.mp hxU
  have hA'B : WithScott.toScott A' ≤ B := by
    change (A' : Set (WithScott D)) ⊆
      ((WithScott.ofScott B : OrderSobrification D) : Set (WithScott D))
    exact hsub.trans ((WithScott.ofScott B).isLowerSet.Iic_subset hxB)
  exact 𝒜.isLowerSet hA'B hB𝒜

end OrderSobrification

section DominatedDCPO

/-- A directed-complete partial order `D` is *dominated* if for every Scott-closed irreducible
subset `A : Papers.arxiv_1607_03286.OrderSobrification D`, the collection
`Papers.arxiv_1607_03286.OrderSobrification.nabla A` is Scott-closed in `Topology.WithScott
(Papers.arxiv_1607_03286.OrderSobrification D)`. -/
class IsDominatedDCPO (D : Type*) [PartialOrder D] : Prop extends IsDirectedComplete D where
  /-- Every `Papers.arxiv_1607_03286.OrderSobrification.nabla A` is Scott-closed in
  `Topology.WithScott (Papers.arxiv_1607_03286.OrderSobrification D)`. -/
  isClosed_nabla : ∀ A : OrderSobrification D, IsClosed (OrderSobrification.nabla A)

/-- Unfolding characterization of `Papers.arxiv_1607_03286.IsDominatedDCPO`. -/
@[simp, grind =]
theorem isDominatedDCPO_iff {D : Type*} [PartialOrder D] :
    IsDominatedDCPO D ↔
      IsDirectedComplete D ∧ ∀ A : OrderSobrification D, IsClosed (OrderSobrification.nabla A) :=
  ⟨fun h ↦ ⟨h.toIsDirectedComplete, h.isClosed_nabla⟩,
    fun ⟨hdc, hcl⟩ ↦ @IsDominatedDCPO.mk D _ hdc hcl⟩

/-- A directed-complete partial order `D` is dominated if and only if `IrredWayBelow A' A` implies
`Papers.arxiv_1607_03286.OrderSobrification.DominatedBelow A' A` for all `A', A :
Papers.arxiv_1607_03286.OrderSobrification D`. -/
theorem isDominatedDCPO_iff_irredWayBelow_imp_dominatedBelow {D : Type*} [PartialOrder D]
    [IsDirectedComplete D] :
    IsDominatedDCPO D ↔
      ∀ A' A : OrderSobrification D,
        IrredWayBelow A' A → OrderSobrification.DominatedBelow A' A := by
  rw [isDominatedDCPO_iff]
  refine ⟨fun ⟨_, hcl⟩ A' A hprec ↦ ?_, fun himp ↦ ⟨‹_›, fun A ↦ ?_⟩⟩
  · let 𝒩 : OrderSobrification (OrderSobrification D) :=
      ⟨OrderSobrification.nabla A, hcl A, OrderSobrification.isIrreducible_nabla A⟩
    have hsup : irredSup (𝒩 : Set (WithScott (OrderSobrification D))) 𝒩.isIrreducible = A :=
      OrderSobrification.irredSup_nabla A
    have hmem : WithScott.toScott A' ∈ 𝒩 := hprec 𝒩 hsup.symm.le
    exact OrderSobrification.mem_nabla_iff.mp hmem
  · have heq : OrderSobrification.nabla A =
        {B : WithScott (OrderSobrification D) | IrredWayBelow (WithScott.ofScott B) A} := by
      ext B
      exact ⟨fun h ↦ (OrderSobrification.mem_nabla_iff.mp h).irredWayBelow,
        fun h ↦ OrderSobrification.mem_nabla_iff.mpr (himp (WithScott.ofScott B) A h)⟩
    rw [heq]
    exact isClosed_irredWayBelow_Iic A

/-- In the order sobrification of a dominated dcpo, `DominatedBelow` and `IrredWayBelow` coincide.
-/
theorem OrderSobrification.dominatedBelow_iff_irredWayBelow {D : Type*} [PartialOrder D]
    [IsDominatedDCPO D] {A' A : OrderSobrification D} :
    OrderSobrification.DominatedBelow A' A ↔ IrredWayBelow A' A :=
  ⟨OrderSobrification.DominatedBelow.irredWayBelow,
    isDominatedDCPO_iff_irredWayBelow_imp_dominatedBelow.mp ‹_› A' A⟩

/-- Dominance of dcpos is preserved along order isomorphisms. -/
theorem IsDominatedDCPO.of_orderIso {D E : Type*} [PartialOrder D] [PartialOrder E]
    [IsDominatedDCPO D] (e : D ≃o E) : IsDominatedDCPO E := by
  let hdcE : IsDirectedComplete E := IsDirectedComplete.of_orderIso e
  refine @isDominatedDCPO_iff_irredWayBelow_imp_dominatedBelow E _ hdcE |>.mpr fun B' B hprec ↦ ?_
  let hHomeo := withScottHomeomorph e.symm
  let iSob := OrderSobrification.orderIsoOfClosedsOrderIso (homeomorphClosedsOrderIso hHomeo)
  have hprecD : IrredWayBelow (iSob B') (iSob B) := (irredWayBelow_iff_of_orderIso iSob).mpr hprec
  obtain ⟨x, hx, hsub⟩ :=
    (OrderSobrification.dominatedBelow_iff_irredWayBelow.mpr hprecD)
  refine ⟨(withScottHomeomorph e) x, ?_, fun y hy ↦ ?_⟩
  · obtain ⟨y, hyB, rfl⟩ := hx
    simpa [hHomeo] using hyB
  · have hmem : hHomeo y ∈ Set.Iic x := hsub ⟨y, hy, rfl⟩
    have hle : e.symm (WithScott.ofScott y) ≤ WithScott.ofScott x := hmem
    exact e.symm_apply_le.mp hle

namespace OrderSobrification

/-- For a dominated dcpo `D`, an element of `Papers.arxiv_1607_03286.OrderSobrification D` is
$\prec$-compact if and only if it belongs to `Set.range
Papers.arxiv_1607_03286.OrderSobrification.unit`. -/
theorem isIrredCompact_iff_mem_range_unit {D : Type*} [PartialOrder D] [IsDominatedDCPO D]
    {A : OrderSobrification D} :
    IsIrredCompact A ↔ A ∈ Set.range (unit (D := D)) := by
  rw [isIrredCompact_iff, ← dominatedBelow_iff_irredWayBelow,
    dominatedBelow_self_iff_mem_range_unit]

/-- For a dominated dcpo `D`, the $\prec$-compact locus $K(\widehat{D})$ equals the range of the
monad unit $\eta_D$. -/
theorem irredCompactSet_eq_range_unit {D : Type*} [PartialOrder D] [IsDominatedDCPO D] :
    irredCompactSet (OrderSobrification D) = Set.range (unit (D := D)) := by
  ext A
  exact isIrredCompact_iff_mem_range_unit

/-- For a dominated dcpo `D`, the monad unit $\eta_D$ restricts to an order isomorphism
$D \cong K(\widehat{D})$. -/
noncomputable def unitIrredCompactOrderIso {D : Type*} [PartialOrder D] [IsDominatedDCPO D] :
    D ≃o irredCompactSet (OrderSobrification D) where
  toFun x := ⟨unit x, isIrredCompact_iff_mem_range_unit.mpr ⟨x, rfl⟩⟩
  invFun A := (isIrredCompact_iff_mem_range_unit.mp A.2).choose
  left_inv x :=
    unitOrderEmbedding.injective
      (isIrredCompact_iff_mem_range_unit.mp
        (isIrredCompact_iff_mem_range_unit.mpr ⟨x, rfl⟩)).choose_spec
  right_inv A := Subtype.ext (isIrredCompact_iff_mem_range_unit.mp A.2).choose_spec
  map_rel_iff' := (unitOrderEmbedding (D := D)).map_rel_iff'

/-- Coercion rule for `Papers.arxiv_1607_03286.OrderSobrification.unitIrredCompactOrderIso`. -/
@[simp]
theorem coe_unitIrredCompactOrderIso_apply {D : Type*} [PartialOrder D] [IsDominatedDCPO D]
    (x : D) :
    (unitIrredCompactOrderIso x : OrderSobrification D) = unit x := rfl

/-- Inverse identity for `Papers.arxiv_1607_03286.OrderSobrification.unitIrredCompactOrderIso`. -/
@[simp]
theorem unit_unitIrredCompactOrderIso_symm_apply {D : Type*} [PartialOrder D] [IsDominatedDCPO D]
    (A : irredCompactSet (OrderSobrification D)) :
    unit (unitIrredCompactOrderIso.symm A) = (A : OrderSobrification D) :=
  (isIrredCompact_iff_mem_range_unit.mp A.2).choose_spec

/-- An order isomorphism $\widehat{D} \cong \widehat{E}$ between the order sobrifications of two
dominated dcpos restricts to an order isomorphism $D \cong E$. -/
noncomputable def orderIsoOfSobrificationOrderIso {D E : Type*}
    [PartialOrder D] [IsDominatedDCPO D] [PartialOrder E] [IsDominatedDCPO E]
    (i : OrderSobrification D ≃o OrderSobrification E) : D ≃o E :=
  unitIrredCompactOrderIso.trans
    ((irredCompactSetOrderIso i).trans unitIrredCompactOrderIso.symm)

end OrderSobrification

/-- For dominated dcpos `D` and `E`, order isomorphism $D \cong E$, lattice equivalence
$\Gamma(D) \cong \Gamma(E)$, and order-sobrification isomorphism $\widehat{D} \cong \widehat{E}$
are mutually equivalent. -/
theorem IsDominatedDCPO.tfae_orderIso (D E : Type*) [PartialOrder D] [IsDominatedDCPO D]
    [PartialOrder E] [IsDominatedDCPO E] :
    List.TFAE
      [Nonempty (D ≃o E),
       Nonempty (TopologicalSpace.Closeds (WithScott D) ≃o TopologicalSpace.Closeds (WithScott E)),
       Nonempty (OrderSobrification D ≃o OrderSobrification E)] := by
  tfae_have 1 → 2
  | ⟨e⟩ => ⟨homeomorphClosedsOrderIso (withScottHomeomorph e)⟩
  tfae_have 2 → 3
  | ⟨e⟩ => ⟨OrderSobrification.orderIsoOfClosedsOrderIso e⟩
  tfae_have 3 → 1
  | ⟨i⟩ => ⟨OrderSobrification.orderIsoOfSobrificationOrderIso i⟩
  tfae_finish

/-- The class `Papers.arxiv_1607_03286.IsDominatedDCPO` of dominated dcpos is $\Gamma$-faithful. -/
theorem isGammaFaithful_isDominatedDCPO :
    IsGammaFaithful.{u} (fun P _ ↦ IsDominatedDCPO P) := by
  rw [isGammaFaithful_iff]
  intro P Q _ _ hP hQ hcl
  exact ((@IsDominatedDCPO.tfae_orderIso P Q _ hP _ hQ).out 2 1).mp hcl

end DominatedDCPO

/-! ### Section 2.5: Classes of Dominated DCPOs, Coherence, and Well-Filteredness -/

section SubsumedClasses

private lemma isDominatedDCPO_of_exists_isLUB_of_dominatedBelow {D : Type*} [PartialOrder D]
    [IsDirectedComplete D]
    (hsup : ∀ ⦃A' A : OrderSobrification D⦄, OrderSobrification.DominatedBelow A' A →
      ∃ u : D, IsLUB (WithScott.ofScott '' (A' : Set (WithScott D))) u) :
    IsDominatedDCPO D := by
  refine ⟨fun A ↦ ?_⟩
  rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨OrderSobrification.isLowerSet_nabla A, fun 𝒮 h𝒮 h𝒮ne h𝒮dir B hB ↦ ?_⟩
  let T : Set (WithScott D) :=
    {u : WithScott D | ∃ C ∈ 𝒮,
      IsLUB (WithScott.ofScott '' ((WithScott.ofScott C : OrderSobrification D) :
        Set (WithScott D))) (WithScott.ofScott u)}
  have hTA : T ⊆ (A : Set (WithScott D)) := by
    rintro u ⟨C, hC𝒮, hlub⟩
    obtain ⟨x, hxA, hsub⟩ := OrderSobrification.mem_nabla_iff.mp (h𝒮 hC𝒮)
    have hle : WithScott.ofScott u ≤ WithScott.ofScott x :=
      hlub.2 (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    exact A.isLowerSet hle hxA
  have hTne : T.Nonempty := by
    obtain ⟨C₀, hC₀⟩ := h𝒮ne
    obtain ⟨d, hd⟩ := hsup (OrderSobrification.mem_nabla_iff.mp (h𝒮 hC₀))
    exact ⟨WithScott.toScott d, C₀, hC₀, hd⟩
  have hTdir : DirectedOn (· ≤ ·) T := by
    rintro u₁ ⟨C₁, hC₁, hlub₁⟩ u₂ ⟨C₂, hC₂, hlub₂⟩
    obtain ⟨C₃, hC₃, h₁₃, h₂₃⟩ := h𝒮dir C₁ hC₁ C₂ hC₂
    obtain ⟨d₃, hd₃⟩ := hsup (OrderSobrification.mem_nabla_iff.mp (h𝒮 hC₃))
    refine ⟨WithScott.toScott d₃, ⟨C₃, hC₃, hd₃⟩, ?_, ?_⟩
    · exact hlub₁.2 fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hd₃.1 ⟨y, h₁₃ hy, rfl⟩
    · exact hlub₂.2 fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hd₃.1 ⟨y, h₂₃ hy, rfl⟩
  let u : WithScott D := directedSup T hTne hTdir
  have hu : IsLUB T u := isLUB_directedSup hTne hTdir
  have huA : u ∈ A := A.dirSupClosed hTA hTne hTdir hu
  have hub : WithScott.toScott (OrderSobrification.unit (WithScott.ofScott u)) ∈
      upperBounds 𝒮 := by
    intro C hC𝒮 y hyC
    obtain ⟨d, hd⟩ := hsup (OrderSobrification.mem_nabla_iff.mp (h𝒮 hC𝒮))
    have hdT : WithScott.toScott d ∈ T := ⟨C, hC𝒮, hd⟩
    have hyd : WithScott.ofScott y ≤ d := hd.1 ⟨y, hyC, rfl⟩
    have hdu : d ≤ WithScott.ofScott u := hu.1 hdT
    exact hyd.trans hdu
  exact OrderSobrification.mem_nabla_iff.mpr ⟨u, huA, hB.2 hub⟩

/-- Every strongly complete dcpo is dominated. -/
theorem IsStronglyCompleteDCPO.isDominatedDCPO {D : Type*} [PartialOrder D]
    [IsStronglyCompleteDCPO D] : IsDominatedDCPO D :=
  isDominatedDCPO_of_exists_isLUB_of_dominatedBelow fun A' _ _ ↦
    ⟨irredSup (A' : Set (WithScott D)) A'.isIrreducible, isLUB_irredSup A'.isIrreducible⟩

/-- A *complete semilattice* (or *bounded-complete dcpo*) is a directed-complete partial order in
which every subset bounded above admits a least upper bound. -/
class IsBoundedCompleteDCPO (D : Type*) [PartialOrder D] : Prop extends IsDirectedComplete D where
  /-- Every subset bounded above admits a least upper bound in `D`. -/
  exists_isLUB_of_bddAbove : ∀ ⦃S : Set D⦄, BddAbove S → ∃ u : D, IsLUB S u

/-- Unfolding characterization of `Papers.arxiv_1607_03286.IsBoundedCompleteDCPO`. -/
@[simp, grind =]
theorem isBoundedCompleteDCPO_iff {D : Type*} [PartialOrder D] :
    IsBoundedCompleteDCPO D ↔
      IsDirectedComplete D ∧ ∀ ⦃S : Set D⦄, BddAbove S → ∃ u : D, IsLUB S u :=
  ⟨fun h ↦ ⟨h.toIsDirectedComplete, h.exists_isLUB_of_bddAbove⟩,
    fun ⟨hdc, hbdd⟩ ↦ @IsBoundedCompleteDCPO.mk D _ hdc hbdd⟩

/-- Bounded dcpo completeness transfers along order isomorphisms. -/
theorem IsBoundedCompleteDCPO.of_orderIso {D E : Type*} [PartialOrder D] [PartialOrder E]
    [IsBoundedCompleteDCPO D] (e : D ≃o E) : IsBoundedCompleteDCPO E := by
  rw [isBoundedCompleteDCPO_iff]
  refine ⟨IsDirectedComplete.of_orderIso e, fun S ⟨b, hb⟩ ↦ ?_⟩
  have hbdd : BddAbove (e.symm '' S) := by
    refine ⟨e.symm b, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact e.symm.monotone (hb hs)
  obtain ⟨u, hu⟩ := IsBoundedCompleteDCPO.exists_isLUB_of_bddAbove hbdd
  refine ⟨e u, ?_⟩
  have himg : e '' (e.symm '' S) = S := by
    ext y
    exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; simpa using hs,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  rw [← himg]
  exact e.isLUB_image.mpr (by rw [e.symm_apply_apply]; exact hu)

/-- Every complete semilattice (`Papers.arxiv_1607_03286.IsBoundedCompleteDCPO`) is dominated. -/
theorem IsBoundedCompleteDCPO.isDominatedDCPO {D : Type*} [PartialOrder D]
    [IsBoundedCompleteDCPO D] : IsDominatedDCPO D :=
  isDominatedDCPO_of_exists_isLUB_of_dominatedBelow fun A' _ ⟨x, _, hsub⟩ ↦
    IsBoundedCompleteDCPO.exists_isLUB_of_bddAbove
      ⟨WithScott.ofScott x, by rintro _ ⟨y, hy, rfl⟩; exact hsub hy⟩

/-- Every complete lattice is a bounded-complete dcpo. -/
scoped instance instIsBoundedCompleteDCPOOfCompleteLattice {L : Type*} [CompleteLattice L] :
    IsBoundedCompleteDCPO L where
  exists_isLUB_of_bddAbove S _ := ⟨sSup S, isLUB_sSup S⟩

/-- Every complete lattice is a dominated dcpo. -/
theorem isDominatedDCPO_of_completeLattice {L : Type*} [CompleteLattice L] : IsDominatedDCPO L :=
  IsBoundedCompleteDCPO.isDominatedDCPO

/-- The flat domain `{s : Set ℕ // s.Subsingleton}` of at-most-singleton subsets of `ℕ` is
directed-complete. -/
scoped instance instIsDirectedCompleteSubsingletonSetNat :
    IsDirectedComplete {s : Set ℕ // s.Subsingleton} where
  exists_isLUB D _ hdir := by
    refine ⟨⟨⋃₀ (Subtype.val '' D), fun x hx y hy ↦ ?_⟩,
      fun s hs _ ha ↦ ⟨s.1, ⟨s, hs, rfl⟩, ha⟩,
      fun b hb _ ⟨_, ⟨s, hs, rfl⟩, ha⟩ ↦ hb hs ha⟩
    obtain ⟨_, ⟨s₁, hs₁, rfl⟩, hx₁⟩ := hx
    obtain ⟨_, ⟨s₂, hs₂, rfl⟩, hy₂⟩ := hy
    obtain ⟨s₃, hs₃, h₁₃, h₂₃⟩ := hdir s₁ hs₁ s₂ hs₂
    exact s₃.2 (h₁₃ hx₁) (h₂₃ hy₂)

/-- The flat domain `{s : Set ℕ // s.Subsingleton}` is a bounded-complete dcpo. -/
scoped instance instIsBoundedCompleteDCPOSubsingletonSetNat :
    IsBoundedCompleteDCPO {s : Set ℕ // s.Subsingleton} where
  exists_isLUB_of_bddAbove := fun S ⟨b, hb⟩ ↦
    ⟨⟨⋃₀ (Subtype.val '' S),
        b.2.anti fun _ ⟨_, ⟨s, hs, rfl⟩, ha⟩ ↦ hb hs ha⟩,
      fun s hs _ ha ↦ ⟨s.1, ⟨s, hs, rfl⟩, ha⟩,
      fun _ hc _ ⟨_, ⟨s, hs, rfl⟩, ha⟩ ↦ hc hs ha⟩

/-- The flat domain `{s : Set ℕ // s.Subsingleton}` has no top element (`NoTopOrder`), hence is not
a complete lattice. -/
scoped instance instNoTopOrderSubsingletonSetNat :
    NoTopOrder {s : Set ℕ // s.Subsingleton} where
  exists_not_le s := by
    let s0 : {t : Set ℕ // t.Subsingleton} := ⟨{0}, Set.subsingleton_singleton⟩
    let s1 : {t : Set ℕ // t.Subsingleton} := ⟨{1}, Set.subsingleton_singleton⟩
    by_cases h0 : s0 ≤ s
    · refine ⟨s1, fun h1 ↦ ?_⟩
      have h01 : (0 : ℕ) = 1 := s.2 (h0 (Set.mem_singleton 0)) (h1 (Set.mem_singleton 1))
      omega
    · exact ⟨s0, h0⟩

/-- Under the standard linear order on `ℕ`, `WithBot ℕ` is not directed-complete because the
embedded chain `Set.range (Nat.cast : ℕ → WithBot ℕ)` has no upper bound. -/
theorem not_isDirectedComplete_withBot_nat : ¬ IsDirectedComplete (WithBot ℕ) := by
  intro hdc
  let C : Set (WithBot ℕ) := Set.range (fun n : ℕ ↦ (n : WithBot ℕ))
  have hdir : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨(max m n : ℕ), ⟨max m n, rfl⟩,
      WithBot.coe_le_coe.mpr (le_max_left m n), WithBot.coe_le_coe.mpr (le_max_right m n)⟩
  obtain ⟨u, hu⟩ := @IsDirectedComplete.exists_isLUB (WithBot ℕ) _ hdc C ⟨(0 : ℕ), 0, rfl⟩ hdir
  cases u with
  | bot =>
    exact absurd (hu.1 ⟨0, rfl⟩) (by simp)
  | coe k =>
    have hbad : ((k + 1 : ℕ) : WithBot ℕ) ≤ (k : WithBot ℕ) := hu.1 ⟨k + 1, rfl⟩
    exact Nat.not_succ_le_self k (WithBot.coe_le_coe.mp hbad)

/-- Separating witness: `{s : Set ℕ // s.Subsingleton}` is a nontrivial bounded-complete dcpo with
no greatest element. -/
theorem exists_isBoundedCompleteDCPO_and_noTopOrder :
    ∃ (D : Type) (_ : PartialOrder D), Nontrivial D ∧ IsBoundedCompleteDCPO D ∧ NoTopOrder D :=
  ⟨{s : Set ℕ // s.Subsingleton}, inferInstance,
    ⟨⟨⟨∅, Set.subsingleton_empty⟩, ⟨{0}, Set.subsingleton_singleton⟩,
      fun h ↦ Set.notMem_empty 0 (Subtype.mk.inj h ▸ Set.mem_singleton 0)⟩⟩,
    inferInstance, inferInstance⟩

/-- Every dcpo whose Scott topology is quasi-sober (hence sober) is strongly complete. -/
theorem isStronglyCompleteDCPO_of_quasiSober_withScott {D : Type*} [PartialOrder D]
    [IsDirectedComplete D] [QuasiSober (WithScott D)] : IsStronglyCompleteDCPO D where
  exists_isLUB_of_isIrreducible A hA := by
    obtain ⟨x, hx⟩ := QuasiSober.sober hA.closure isClosed_closure
    have hxcl : Set.Iic x = closure A := by
      rw [← IsScott.closure_singleton, hx.def]
    refine ⟨WithScott.ofScott x, ?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨y, hyA, rfl⟩
      have hyx : y ∈ Set.Iic x := hxcl.symm ▸ subset_closure hyA
      exact hyx
    · have hAsub : A ⊆ Set.Iic (WithScott.toScott b) :=
        fun y hyA ↦ hb ⟨y, hyA, rfl⟩
      have hxmem : x ∈ Set.Iic (WithScott.toScott b) :=
        (isClosed_Iic.closure_subset_iff.mpr hAsub) (hxcl ▸ Set.self_mem_Iic)
      exact hxmem

/-- Every dcpo whose Scott topology is quasi-sober (hence sober) is dominated. -/
theorem isDominatedDCPO_of_quasiSober_withScott {D : Type*} [PartialOrder D]
    [IsDirectedComplete D] [QuasiSober (WithScott D)] : IsDominatedDCPO D :=
  let _ : IsStronglyCompleteDCPO D := isStronglyCompleteDCPO_of_quasiSober_withScott
  IsStronglyCompleteDCPO.isDominatedDCPO

/-- Every continuous dcpo is dominated. -/
theorem isDominatedDCPO_of_isContinuousPreorder {D : Type*} [PartialOrder D]
    [IsDirectedComplete D] [IsContinuousPreorder D] : IsDominatedDCPO D :=
  isDominatedDCPO_of_quasiSober_withScott

/-- The order sobrification $\widehat{D}$ of any preorder `D` is a dominated dcpo. -/
instance OrderSobrification.instIsDominatedDCPO {D : Type*} [Preorder D] :
    IsDominatedDCPO (OrderSobrification D) :=
  IsStronglyCompleteDCPO.isDominatedDCPO

end SubsumedClasses

/-- A topological space `X` is *compact-saturated coherent* (often called *coherent* in
non-Hausdorff domain theory) if the intersection of any two compact saturated subsets of `X` is
compact. -/
class IsCompactSaturatedCoherent (X : Type*) [TopologicalSpace X] : Prop where
  /-- Binary intersections of compact saturated subsets are compact. -/
  isCompact_inter :
    ∀ ⦃K₁ K₂ : Set X⦄,
      TopologicalSpace.IsCompactSaturated K₁ →
      TopologicalSpace.IsCompactSaturated K₂ →
      IsCompact (K₁ ∩ K₂)

/-- Unfolding characterization of `Papers.arxiv_1607_03286.IsCompactSaturatedCoherent`. -/
@[simp, grind =]
theorem isCompactSaturatedCoherent_iff (X : Type*) [TopologicalSpace X] :
    IsCompactSaturatedCoherent X ↔
      ∀ ⦃K₁ K₂ : Set X⦄,
        TopologicalSpace.IsCompactSaturated K₁ →
        TopologicalSpace.IsCompactSaturated K₂ →
        IsCompact (K₁ ∩ K₂) :=
  ⟨fun h ↦ h.isCompact_inter, fun h ↦ ⟨h⟩⟩

/-- In a compact-saturated coherent space, binary intersections of compact saturated sets are
compact saturated. -/
theorem isCompactSaturated_inter {X : Type*} [TopologicalSpace X] [IsCompactSaturatedCoherent X]
    {K₁ K₂ : Set X} (h₁ : TopologicalSpace.IsCompactSaturated K₁)
    (h₂ : TopologicalSpace.IsCompactSaturated K₂) :
    TopologicalSpace.IsCompactSaturated (K₁ ∩ K₂) :=
  ⟨IsCompactSaturatedCoherent.isCompact_inter h₁ h₂,
    fun _ _ hxy hx ↦ ⟨h₁.stableUnderGeneralization hxy hx.1, h₂.stableUnderGeneralization hxy hx.2⟩⟩

section WellFilteredCoherent

private lemma nhdsKer_singleton_withScott_eq_Ici {P : Type*} [Preorder P] (a : WithScott P) :
    nhdsKer ({a} : Set (WithScott P)) = Set.Ici a := by
  ext y
  rw [mem_nhdsKer_singleton, specializes_iff_mem_closure, IsScott.closure_singleton, Set.mem_Iic,
    Set.mem_Ici]

private lemma isCompactSaturated_Ici_withScott {P : Type*} [Preorder P] (a : WithScott P) :
    TopologicalSpace.IsCompactSaturated (Set.Ici a) := by
  rw [← nhdsKer_singleton_withScott_eq_Ici]
  exact TopologicalSpace.isCompactSaturated_nhdsKer_singleton a

private lemma isCompactSaturated_biInter_Ici_withScott {P : Type*} [Preorder P]
    [IsCompactSaturatedCoherent (WithScott P)]
    {F : Finset (WithScott P)} (hF : F.Nonempty) :
    TopologicalSpace.IsCompactSaturated (⋂ a ∈ F, Set.Ici a) := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.mem_singleton, iInter_iInter_eq_left] using
      isCompactSaturated_Ici_withScott a
  | cons a s has _ ih =>
    have heq : (⋂ x ∈ s.cons a has, Set.Ici x) = Set.Ici a ∩ ⋂ x ∈ s, Set.Ici x := by
      ext y
      simp
    rw [heq]
    exact isCompactSaturated_inter (isCompactSaturated_Ici_withScott a) ih

/-- In a poset `D` whose Scott topology is well-filtered and compact-saturated coherent (which in
particular holds for every dcpo with a well-filtered, compact-saturated coherent Scott topology),
the set `upperBounds A` of upper bounds of any nonempty subset `A` of `Topology.WithScott D` is
compact saturated. -/
theorem isCompactSaturated_upperBounds_withScott {D : Type*} [PartialOrder D]
    [TopologicalSpace.IsWellFilteredSpace (WithScott D)]
    [IsCompactSaturatedCoherent (WithScott D)]
    {A : Set (WithScott D)} (hA : A.Nonempty) :
    TopologicalSpace.IsCompactSaturated (upperBounds A) := by
  classical
  let ℱ : Set (Set (WithScott D)) :=
    {K | ∃ F : Finset (WithScott D), F.Nonempty ∧ (F : Set (WithScott D)) ⊆ A ∧
      K = ⋂ a ∈ F, Set.Ici a}
  obtain ⟨a₀, ha₀⟩ := hA
  have hℱfilt : TopologicalSpace.IsFilteredFamily ℱ := by
    refine ⟨⟨Set.Ici a₀, {a₀}, Finset.singleton_nonempty a₀,
      by simpa using Set.singleton_subset_iff.mpr ha₀, by simp⟩, ?_⟩
    rintro _ ⟨F₁, hF₁ne, hF₁A, rfl⟩ _ ⟨F₂, _, hF₂A, rfl⟩
    refine ⟨⋂ a ∈ F₁ ∪ F₂, Set.Ici a,
      ⟨F₁ ∪ F₂, hF₁ne.mono Finset.subset_union_left,
        by rw [Finset.coe_union]; exact Set.union_subset hF₁A hF₂A, rfl⟩,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [mem_iInter, Finset.mem_union] at hx ⊢
      exact fun a ha ↦ hx a (Or.inl ha)
    · simp only [mem_iInter, Finset.mem_union] at hx ⊢
      exact fun a ha ↦ hx a (Or.inr ha)
  have hℱK : ∀ K ∈ ℱ, TopologicalSpace.IsCompactSaturated K := by
    rintro _ ⟨F, hFne, _, rfl⟩
    exact isCompactSaturated_biInter_Ici_withScott hFne
  have hsInter : ⋂₀ ℱ = upperBounds A := by
    ext x
    constructor
    · intro hx a ha
      have hmem : Set.Ici a ∈ ℱ :=
        ⟨{a}, Finset.singleton_nonempty a, by simpa using Set.singleton_subset_iff.mpr ha, by simp⟩
      exact hx (Set.Ici a) hmem
    · rintro hx _ ⟨F, _, hFA, rfl⟩
      exact mem_iInter₂.mpr fun a haF ↦ hx (hFA haF)
  rw [TopologicalSpace.isCompactSaturated_iff]
  refine ⟨isCompact_of_finite_subcover fun U hUopen hcov ↦ ?_, fun x y hyx hx a ha ↦ ?_⟩
  · rw [← hsInter] at hcov
    obtain ⟨K, hKℱ, hKU⟩ :=
      TopologicalSpace.IsWellFilteredSpace.exists_subset_of_sInter_subset hℱfilt hℱK
        (isOpen_iUnion hUopen) hcov
    obtain ⟨t, ht⟩ := (hℱK K hKℱ).isCompact.elim_finite_subcover U hUopen hKU
    exact ⟨t, (hsInter ▸ sInter_subset_of_mem hKℱ).trans ht⟩
  · have hxy : x ≤ y := by
      rw [← Set.mem_Iic, ← IsScott.closure_singleton]
      exact specializes_iff_mem_closure.mp hyx
    exact (hx ha).trans hxy

/-- Every dcpo whose Scott topology is well-filtered and compact-saturated coherent is dominated. -/
theorem isDominatedDCPO_of_isWellFilteredSpace_of_isCompactSaturatedCoherent {D : Type*}
    [PartialOrder D] [IsDirectedComplete D]
    [TopologicalSpace.IsWellFilteredSpace (WithScott D)]
    [IsCompactSaturatedCoherent (WithScott D)] :
    IsDominatedDCPO D := by
  refine ⟨fun A ↦ ?_⟩
  rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨OrderSobrification.isLowerSet_nabla A, fun 𝒮 h𝒮 h𝒮ne h𝒮dir B hB ↦ ?_⟩
  let φ : WithScott (OrderSobrification D) → Set (WithScott D) :=
    fun C ↦ upperBounds ((WithScott.ofScott C : OrderSobrification D) : Set (WithScott D))
  let ℱ : Set (Set (WithScott D)) := φ '' 𝒮
  have hℱfilt : TopologicalSpace.IsFilteredFamily ℱ := by
    refine ⟨h𝒮ne.image φ, ?_⟩
    rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
    obtain ⟨C₃, hC₃, h₁₃, h₂₃⟩ := h𝒮dir C₁ hC₁ C₂ hC₂
    exact ⟨φ C₃, ⟨C₃, hC₃, rfl⟩, upperBounds_mono_set h₁₃, upperBounds_mono_set h₂₃⟩
  have hℱK : ∀ K ∈ ℱ, TopologicalSpace.IsCompactSaturated K := by
    rintro _ ⟨C, _, rfl⟩
    exact isCompactSaturated_upperBounds_withScott (WithScott.ofScott C).nonempty
  have hmeet : (⋂₀ ℱ ∩ (A : Set (WithScott D))).Nonempty := by
    by_contra hdisj
    have hsub : ⋂₀ ℱ ⊆ (A : Set (WithScott D))ᶜ :=
      fun x hx hxA ↦ hdisj ⟨x, hx, hxA⟩
    obtain ⟨_, ⟨C₀, hC₀, rfl⟩, hC₀sub⟩ :=
      TopologicalSpace.IsWellFilteredSpace.exists_subset_of_sInter_subset hℱfilt hℱK
        A.isClosed.isOpen_compl hsub
    obtain ⟨x₀, hx₀A, hx₀ub⟩ := OrderSobrification.mem_nabla_iff.mp (h𝒮 hC₀)
    have hx₀φ : x₀ ∈ φ C₀ := fun y hy ↦ hx₀ub hy
    exact hC₀sub hx₀φ hx₀A
  obtain ⟨x, hxℱ, hxA⟩ := hmeet
  have hub : WithScott.toScott (OrderSobrification.unit (WithScott.ofScott x)) ∈
      upperBounds 𝒮 := by
    intro C hC𝒮 y hyC
    exact hxℱ (φ C) ⟨C, hC𝒮, rfl⟩ hyC
  exact OrderSobrification.mem_nabla_iff.mpr ⟨x, hxA, hB.2 hub⟩

/-- On any linear order `P`, `Topology.WithScott P` is compact-saturated coherent because any two
saturated (hence upper) subsets are comparable under inclusion. -/
theorem isCompactSaturatedCoherent_withScott_of_linearOrder {P : Type*} [LinearOrder P] :
    IsCompactSaturatedCoherent (WithScott P) where
  isCompact_inter K₁ K₂ h₁ h₂ := by
    have hup₁ : IsUpperSet K₁ := fun x y hxy hx ↦ by
      have hyx : y ⤳ x := by
        rw [specializes_iff_mem_closure, IsScott.closure_singleton]
        exact hxy
      exact h₁.stableUnderGeneralization hyx hx
    have hup₂ : IsUpperSet K₂ := fun x y hxy hx ↦ by
      have hyx : y ⤳ x := by
        rw [specializes_iff_mem_closure, IsScott.closure_singleton]
        exact hxy
      exact h₂.stableUnderGeneralization hyx hx
    by_cases hsub : K₁ ⊆ K₂
    · rw [Set.inter_eq_self_of_subset_left hsub]
      exact h₁.isCompact
    · obtain ⟨x, hx₁, hx₂⟩ := Set.not_subset.mp hsub
      have hsub₂ : K₂ ⊆ K₁ := fun y hy₂ ↦ by
        rcases le_total (WithScott.ofScott y) (WithScott.ofScott x) with hyx | hxy
        · exact (hx₂ (hup₂ hyx hy₂)).elim
        · exact hup₁ hxy hx₁
      rw [Set.inter_eq_self_of_subset_right hsub₂]
      exact h₂.isCompact

end WellFilteredCoherent

/-- The Scott topology on `unitInterval` is well-filtered. -/
theorem isWellFilteredSpace_withScott_unitInterval :
    TopologicalSpace.IsWellFilteredSpace (WithScott unitInterval) :=
  TopologicalSpace.IsWellFilteredSpace.of_quasiSober

/-- The Scott topology on `unitInterval` is compact-saturated coherent. -/
theorem isCompactSaturatedCoherent_withScott_unitInterval :
    IsCompactSaturatedCoherent (WithScott unitInterval) :=
  isCompactSaturatedCoherent_withScott_of_linearOrder

/-- Concrete non-degenerate joint witness for well-filtered and compact-saturated coherent Scott
spaces: `unitInterval` is a nontrivial dcpo whose Scott topology satisfies both
`TopologicalSpace.IsWellFilteredSpace` and `Papers.arxiv_1607_03286.IsCompactSaturatedCoherent`,
and hence is dominated. -/
theorem exists_nontrivial_isWellFilteredSpace_and_isCompactSaturatedCoherent_withScott :
    Nontrivial unitInterval ∧ IsDirectedComplete unitInterval ∧
      TopologicalSpace.IsWellFilteredSpace (WithScott unitInterval) ∧
      IsCompactSaturatedCoherent (WithScott unitInterval) ∧
      IsDominatedDCPO unitInterval := by
  let hWF := isWellFilteredSpace_withScott_unitInterval
  let hCoh := isCompactSaturatedCoherent_withScott_unitInterval
  exact ⟨inferInstance, inferInstance, hWF, hCoh,
    @isDominatedDCPO_of_isWellFilteredSpace_of_isCompactSaturatedCoherent unitInterval _ _ hWF hCoh⟩

/-! ### Section 3: Dominance and Non-Isomorphism of Johnstone's DCPO $\mathcal{S}$ -/

namespace JohnstoneDCPO

/-- Johnstone's non-sober dcpo `Papers.arxiv_1607_03286.JohnstoneDCPO` is not strongly complete
because `Set.univ` is Scott-irreducible without a greatest element. -/
theorem not_isStronglyCompleteDCPO : ¬ IsStronglyCompleteDCPO JohnstoneDCPO := by
  intro hsc
  obtain ⟨u, hu⟩ := @IsStronglyCompleteDCPO.exists_isLUB_of_isIrreducible JohnstoneDCPO _ hsc
    Set.univ isIrreducible_univ
  exact not_exists_isTop ⟨u, fun b ↦ hu.1 ⟨WithScott.toScott b, mem_univ _, rfl⟩⟩

/-- Johnstone's non-sober dcpo `Papers.arxiv_1607_03286.JohnstoneDCPO` is dominated. -/
instance instIsDominatedDCPO : IsDominatedDCPO JohnstoneDCPO where
  isClosed_nabla A := by
    rcases isClosed_and_isIrreducible_iff_Iic.mp ⟨A.isClosed, A.isIrreducible⟩ with hAuniv | ⟨x, hx⟩
    · rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
      refine ⟨OrderSobrification.isLowerSet_nabla A, fun 𝒮 h𝒮 h𝒮ne h𝒮dir B hB ↦ ?_⟩
      let S : Set JohnstoneDCPO :=
        {d : JohnstoneDCPO | WithScott.toScott (OrderSobrification.unit d) ∈ 𝒮}
      have hmemS : ∀ C ∈ 𝒮, ∃ d ∈ S, C = WithScott.toScott (OrderSobrification.unit d) := by
        intro C hC𝒮
        obtain ⟨x, _, hsub⟩ := OrderSobrification.mem_nabla_iff.mp (h𝒮 hC𝒮)
        rcases isClosed_and_isIrreducible_iff_Iic.mp
            ⟨(WithScott.ofScott C).isClosed, (WithScott.ofScott C).isIrreducible⟩ with
            hCuniv | ⟨y, hy⟩
        · exfalso
          refine not_exists_isTop ⟨WithScott.ofScott x, fun b ↦ ?_⟩
          have hb : WithScott.toScott b ∈
              ((WithScott.ofScott C : OrderSobrification JohnstoneDCPO) :
                Set (WithScott JohnstoneDCPO)) := by
            rw [hCuniv]
            exact mem_univ _
          exact hsub hb
        · have hCeq : WithScott.ofScott C = OrderSobrification.unit (WithScott.ofScott y) :=
            OrderSobrification.ext (hy.trans (by rw [OrderSobrification.coe_unit,
              WithScott.toScott_ofScott]))
          have hCeq' : C = WithScott.toScott (OrderSobrification.unit (WithScott.ofScott y)) := by
            rw [← hCeq, WithScott.toScott_ofScott]
          have hyS : WithScott.ofScott y ∈ S := by
            change WithScott.toScott (OrderSobrification.unit (WithScott.ofScott y)) ∈ 𝒮
            rwa [← hCeq']
          exact ⟨WithScott.ofScott y, hyS, hCeq'⟩
      have hSne : S.Nonempty := by
        obtain ⟨C₀, hC₀⟩ := h𝒮ne
        obtain ⟨d, hd, _⟩ := hmemS C₀ hC₀
        exact ⟨d, hd⟩
      have hSdir : DirectedOn (· ≤ ·) S := by
        intro d₁ hd₁ d₂ hd₂
        obtain ⟨C₃, hC₃, h₁₃, h₂₃⟩ := h𝒮dir _ hd₁ _ hd₂
        obtain ⟨d₃, hd₃S, rfl⟩ := hmemS C₃ hC₃
        exact ⟨d₃, hd₃S,
          (OrderSobrification.unitOrderEmbedding).map_rel_iff.mp h₁₃,
          (OrderSobrification.unitOrderEmbedding).map_rel_iff.mp h₂₃⟩
      let u : JohnstoneDCPO := directedSup S hSne hSdir
      have hu : IsLUB S u := isLUB_directedSup hSne hSdir
      have hlubU := OrderSobrification.scottContinuous_unit hSne hSdir hu
      have hlub𝒮 : IsLUB 𝒮 (WithScott.toScott (OrderSobrification.unit u)) := by
        refine ⟨fun C hC𝒮 ↦ ?_, fun W hW ↦ ?_⟩
        · obtain ⟨d, hdS, rfl⟩ := hmemS C hC𝒮
          exact hlubU.1 ⟨d, hdS, rfl⟩
        · refine @hlubU.2 (WithScott.ofScott W) ?_
          rintro _ ⟨d, hdS, rfl⟩
          exact hW hdS
      have hBeq : B = WithScott.toScott (OrderSobrification.unit u) := hB.unique hlub𝒮
      rw [hBeq]
      refine OrderSobrification.mem_nabla_iff.mpr ⟨WithScott.toScott u, ?_, Subset.rfl⟩
      rw [hAuniv]
      exact mem_univ _
    · have heq : OrderSobrification.nabla A = Set.Iic (WithScott.toScott A) := by
        ext B
        rw [OrderSobrification.mem_nabla_iff]
        refine ⟨fun h ↦ h.le, fun hle ↦ ⟨x, hx ▸ Set.self_mem_Iic, ?_⟩⟩
        have hsub : ((WithScott.ofScott B : OrderSobrification JohnstoneDCPO) :
            Set (WithScott JohnstoneDCPO)) ⊆ A := hle
        exact hsub.trans hx.subset
      rw [heq]
      exact isClosed_Iic

/-- `Papers.arxiv_1607_03286.JohnstoneDCPO` is not order-isomorphic to its order sobrification
`Papers.arxiv_1607_03286.OrderSobrification Papers.arxiv_1607_03286.JohnstoneDCPO` because the
latter has a top element (`Set.univ`) whereas the former has no greatest element. -/
theorem isEmpty_orderIso_sobrification :
    IsEmpty (JohnstoneDCPO ≃o OrderSobrification JohnstoneDCPO) := by
  refine ⟨fun e ↦ ?_⟩
  let topS : OrderSobrification JohnstoneDCPO :=
    ⟨Set.univ, isClosed_univ, isIrreducible_univ⟩
  refine not_exists_isTop ⟨e.symm topS, fun b ↦ ?_⟩
  exact e.le_symm_apply.mpr (fun _ _ ↦ mem_univ _)

/-- The Scott-closed set lattices of `Papers.arxiv_1607_03286.JohnstoneDCPO` and its order
sobrification are not order-isomorphic, so $(\mathcal{S}, \widehat{\mathcal{S}})$ is not a
counterexample to the Ho--Zhao problem. -/
theorem isEmpty_closeds_orderIso_sobrification :
    IsEmpty (TopologicalSpace.Closeds (WithScott JohnstoneDCPO) ≃o
      TopologicalSpace.Closeds (WithScott (OrderSobrification JohnstoneDCPO))) := by
  refine ⟨fun e ↦ ?_⟩
  have hne : Nonempty (JohnstoneDCPO ≃o OrderSobrification JohnstoneDCPO) :=
    ((IsDominatedDCPO.tfae_orderIso JohnstoneDCPO
      (OrderSobrification JohnstoneDCPO)).out 2 1).mp (Nonempty.intro e)
  exact isEmpty_orderIso_sobrification.false hne.some

end JohnstoneDCPO

/-! ### Section 5.4 and Final Remarks: Non-Dominance of $\mathcal{H}$ and Singleton Faithfulness -/

namespace HoXiPoset

/-- The Ho--Xi dcpo `Papers.arxiv_1607_03286.HoXiPoset` is not dominated: the chain of
singleton-word level downsets `levelDownset [n]` lies in `nabla (levelDownset [])`, whereas its
supremum `levelDownset []` is not a principal ideal. -/
theorem not_isDominatedDCPO : ¬ IsDominatedDCPO HoXiPoset := by
  intro hdom
  let L₀ : OrderSobrification HoXiPoset :=
    ⟨levelDownset [], isClosed_levelDownset [], isIrreducible_levelDownset []⟩
  let L₁ : ℕ → OrderSobrification HoXiPoset := fun n ↦
    ⟨levelDownset [n], isClosed_levelDownset [n], isIrreducible_levelDownset [n]⟩
  have hmono : Monotone L₁ := by
    intro n₁ n₂ hle x hx
    rcases hle.eq_or_lt with rfl | hlt
    · exact hx
    · obtain ⟨m, hxm⟩ := mem_levelDownset_iff.mp hx
      have hm₁₂ : (⟨m, [n₁]⟩ : HoXiPoset) < ⟨m, [n₂]⟩ :=
        lt_iff_cases.mpr (Or.inl ⟨m, n₁, n₂, [], rfl, rfl, hlt⟩)
      exact mem_levelDownset_iff.mpr ⟨m, hxm.trans hm₁₂.le⟩
  let 𝒮 : Set (WithScott (OrderSobrification HoXiPoset)) :=
    Set.range fun n : ℕ ↦ WithScott.toScott (L₁ n)
  have h𝒮sub : 𝒮 ⊆ OrderSobrification.nabla L₀ := by
    rintro _ ⟨n, rfl⟩
    exact OrderSobrification.mem_nabla_iff.mpr
      ⟨WithScott.toScott ⟨n, []⟩, mem_levelDownset_iff.mpr ⟨n, le_rfl⟩,
        levelDownset_cons_subset n []⟩
  have h𝒮ne : 𝒮.Nonempty := ⟨WithScott.toScott (L₁ 0), 0, rfl⟩
  have h𝒮dir : DirectedOn (· ≤ ·) 𝒮 := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨WithScott.toScott (L₁ (max n₁ n₂)), ⟨max n₁ n₂, rfl⟩,
      hmono (le_max_left n₁ n₂), hmono (le_max_right n₁ n₂)⟩
  have hUeq : OrderSobrification.setBiUnion 𝒮 = ⋃ n : ℕ, levelDownset [n] := by
    ext x
    rw [OrderSobrification.mem_setBiUnion_iff, Set.mem_iUnion]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, hx⟩ ↦ ⟨n, hx⟩, fun ⟨n, hx⟩ ↦ ⟨WithScott.toScott (L₁ n), ⟨n, rfl⟩, hx⟩⟩
  have hclU : closure (OrderSobrification.setBiUnion 𝒮) = levelDownset [] := by
    rw [hUeq]
    exact closure_iUnion_levelDownset_cons []
  have hlub₀ := OrderSobrification.isLUB_closure_setBiUnion
    (isIrreducible_withScott_of_directedOn h𝒮ne h𝒮dir)
  have hL₀eq : L₀ = ⟨closure (OrderSobrification.setBiUnion 𝒮), isClosed_closure,
      (OrderSobrification.isIrreducible_setBiUnion
        (isIrreducible_withScott_of_directedOn h𝒮ne h𝒮dir)).closure⟩ :=
    OrderSobrification.ext hclU.symm
  have hlub : IsLUB 𝒮 (WithScott.toScott L₀) := by
    refine ⟨fun C hC ↦ ?_, fun W hW ↦ ?_⟩
    · have hle := hlub₀.1 (Set.mem_image_of_mem WithScott.ofScott hC)
      rwa [← hL₀eq] at hle
    · have hle := @hlub₀.2 (WithScott.ofScott W) (by rintro _ ⟨C, hC, rfl⟩; exact hW hC)
      rwa [← hL₀eq] at hle
  have hmem : WithScott.toScott L₀ ∈ OrderSobrification.nabla L₀ :=
    (IsScott.dirSupClosed_of_isClosed (hdom.isClosed_nabla L₀)) h𝒮sub h𝒮ne h𝒮dir hlub
  obtain ⟨x, hx⟩ := OrderSobrification.dominatedBelow_self_iff_mem_range_unit.mp
    (OrderSobrification.mem_nabla_iff.mp hmem)
  exact Iic_ne_levelDownset (WithScott.toScott x) [] (congrArg SetLike.coe hx)

/-- The singleton isomorphism class `{P | Nonempty (P ≃o Papers.arxiv_1607_03286.HoXiPoset)}` is
$\Gamma$-faithful. -/
theorem isGammaFaithful_singleton :
    IsGammaFaithful.{0} (fun P _ ↦ Nonempty (P ≃o HoXiPoset)) := by
  rw [isGammaFaithful_iff]
  rintro P Q _ _ ⟨eP⟩ ⟨eQ⟩ _
  exact ⟨eP.trans eQ.symm⟩

/-- `Papers.arxiv_1607_03286.HoXiPoset` belongs to the $\Gamma$-faithful singleton class `{P |
Nonempty (P ≃o Papers.arxiv_1607_03286.HoXiPoset)}` as a directed-complete poset that is not
dominated. -/
theorem exists_not_isDominatedDCPO_of_singleton :
    ∃ (P : Type) (_ : PartialOrder P),
      IsDirectedComplete P ∧ Nonempty (P ≃o HoXiPoset) ∧ ¬ IsDominatedDCPO P :=
  ⟨HoXiPoset, inferInstance, inferInstance, ⟨OrderIso.refl HoXiPoset⟩, not_isDominatedDCPO⟩

end HoXiPoset

/-- `Papers.arxiv_1607_03286.IsDominatedDCPO` is not literally maximal among $\Gamma$-faithful
classes of dcpos: the singleton isomorphism class of `Papers.arxiv_1607_03286.HoXiPoset` consists of
dcpos, is $\Gamma$-faithful, and is not contained in `Papers.arxiv_1607_03286.IsDominatedDCPO`. -/
theorem exists_isGammaFaithful_not_forall_isDominatedDCPO :
    ∃ C : ∀ (P : Type) [PartialOrder P], Prop,
      (∀ (P : Type) [PartialOrder P], C P → IsDirectedComplete P) ∧
        IsGammaFaithful.{0} C ∧
        ¬ ∀ (P : Type) [PartialOrder P], C P → IsDominatedDCPO P :=
  ⟨fun P _ ↦ Nonempty (P ≃o HoXiPoset),
    fun _ _ ⟨e⟩ ↦ IsDirectedComplete.of_orderIso e.symm,
    HoXiPoset.isGammaFaithful_singleton,
    fun hall ↦ HoXiPoset.not_isDominatedDCPO (hall HoXiPoset ⟨OrderIso.refl HoXiPoset⟩)⟩

end Papers.arxiv_1607_03286
