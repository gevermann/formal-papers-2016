module

public import Papers.arxiv_1611_05166.Basic

/-!
# Pointwise Ideal Convergence and Uniform Continuity Characterizations of Partial Maps

Formalization of pointwise ideal convergence and relative uniform continuity characterizations of
bornological ideal convergence of partial maps in Section 3 (Definition 3.4, Proposition 3.5,
Theorem 3.6, and Theorem 3.7) of Prasanta Malik and Argha Ghosh, *Convergence of partial maps via
bornology through ideal and its characterization* (`arXiv:1611.05166`, 2016-11-16, CC0 1.0):

1. **Pointwise `I`-convergence (`Papers.arxiv_1611_05166.PartialMap.IsPointwiseIdealLim`,
   `Papers.arxiv_1611_05166.PartialMap.IsPointwisePosIdealLim`,
   `Papers.arxiv_1611_05166.PartialMap.IsPointwiseCofinalPosIdealLim`)**: literal cofinal-subset
   pointwise `I`-convergence alongside its `I`-positive (`Γ₀ ∉ I`) and cofinal-`I`-positive
   (`IsCofinal Γ₀ ∧ Γ₀ ∉ I`) formulations, with upper bornological `I`-convergence to continuous
   partial maps implying `I`-positive pointwise convergence
   (`Papers.arxiv_1611_05166.PartialMap.prop_3_5_repaired`,
   `Papers.arxiv_1611_05166.PartialMap.prop_3_5_cofinal_pos`) and cofinal-ideal specialization
   recovering ordinary net pointwise convergence
   (`Papers.arxiv_1611_05166.PartialMap.prop_3_5_cofinal`).
2. **Sup-sup metric criterion and strong uniform continuity
   (`Papers.arxiv_1611_05166.PartialMap.IsSupSupIdealLim`,
   `Papers.arxiv_1611_05166.PartialMap.thm_3_6_necessity`,
   `Papers.arxiv_1611_05166.PartialMap.thm_3_6_repaired`)**: `ENNReal` `⨆`–`⨆` extended-distance
   criterion over bounded domain slices and its equivalence (paired with upper bornological domain
   convergence `Bornology.IsUpperFilterLim`) with upper bornological `I`-convergence to partial
   maps strongly uniformly continuous relative to `b`.
3. **Two-sided characterization under enlargement stability
   (`Papers.arxiv_1611_05166.PartialMap.thm_3_7_necessity`,
   `Papers.arxiv_1611_05166.PartialMap.thm_3_7_repaired`)**: equivalence between two-sided
   bornological `I`-convergence and the conjunction of
   `Papers.arxiv_1611_05166.PartialMap.IsSupSupIdealLim` with two-sided bornological domain
   convergence `Bornology.IsFilterLim` when `b` is stable under small enlargement and the limit map
   is uniformly continuous relative to `b`.
4. **Counterexamples and joint domain witnesses**: concrete counterexamples on `ℝ`
   (`Papers.arxiv_1611_05166.PartialMap.erratum_1_prop_3_5_counterexample`,
   `Papers.arxiv_1611_05166.PartialMap.erratum_1_literal_prop_3_5_false`,
   `Papers.arxiv_1611_05166.PartialMap.erratum_2_thm_3_6_counterexample`,
   `Papers.arxiv_1611_05166.PartialMap.erratum_2_literal_thm_3_6_false`,
   `Papers.arxiv_1611_05166.PartialMap.erratum_3_thm_3_7_counterexample`,
   `Papers.arxiv_1611_05166.PartialMap.erratum_3_literal_thm_3_7_false`) and non-constant continuous
   partial-map witnesses on `Papers.arxiv_1611_05166.PartialMap.unitIntervalShiftSeq` and
   `Papers.arxiv_1611_05166.PartialMap.unitIntervalId`.

## Main declarations

- `Papers.arxiv_1611_05166.PartialMap.IsPointwiseIdealLim`,
  `Papers.arxiv_1611_05166.PartialMap.isPointwiseIdealLim_def`,
  `Papers.arxiv_1611_05166.PartialMap.isPointwiseIdealLim_iff`: literal cofinal-subset pointwise
  `I`-convergence.
- `Papers.arxiv_1611_05166.PartialMap.IsPointwisePosIdealLim`,
  `Papers.arxiv_1611_05166.PartialMap.isPointwisePosIdealLim_def`,
  `Papers.arxiv_1611_05166.PartialMap.isPointwisePosIdealLim_iff`: `I`-positive subset (`Γ₀ ∉ I`)
  pointwise `I`-convergence.
- `Papers.arxiv_1611_05166.PartialMap.IsPointwiseCofinalPosIdealLim`,
  `Papers.arxiv_1611_05166.PartialMap.isPointwiseCofinalPosIdealLim_def`,
  `Papers.arxiv_1611_05166.PartialMap.isPointwiseCofinalPosIdealLim_iff`,
  `Papers.arxiv_1611_05166.PartialMap.isPointwiseIdealLim_cofinal_iff`: cofinal `I`-positive
  pointwise `I`-convergence and cofinal-ideal equivalence.
- `Papers.arxiv_1611_05166.PartialMap.prop_3_5_repaired`,
  `Papers.arxiv_1611_05166.PartialMap.prop_3_5_cofinal_pos`,
  `Papers.arxiv_1611_05166.PartialMap.prop_3_5_cofinal`: upper bornological `I`-convergence to a
  continuous partial map implies `I`-positive (and cofinal `I`-positive) pointwise convergence,
  specializing to cofinal-subset pointwise convergence for `Order.Ideal.cofinal Γ`.
- `Papers.arxiv_1611_05166.PartialMap.IsSupSupIdealLim`,
  `Papers.arxiv_1611_05166.PartialMap.isSupSupIdealLim_def`,
  `Papers.arxiv_1611_05166.PartialMap.isSupSupIdealLim_iff`: `ENNReal` `⨆`–`⨆` criterion along
  `I.toFilter`.
- `Papers.arxiv_1611_05166.PartialMap.thm_3_6_necessity`,
  `Papers.arxiv_1611_05166.PartialMap.thm_3_6_repaired`: necessity of `IsSupSupIdealLim` and full
  characterization of `IsUpperIdealLim` under `Bornology.IsStrongUniformContinuousRel`.
- `Papers.arxiv_1611_05166.PartialMap.thm_3_7_necessity`,
  `Papers.arxiv_1611_05166.PartialMap.thm_3_7_repaired`: necessity and full characterization of
  `IsIdealLim` under `Bornology.IsEnlargementStable` and `Bornology.IsUniformContinuousRel`.
- `Papers.arxiv_1611_05166.PartialMap.erratum_1_prop_3_5_counterexample`,
  `Papers.arxiv_1611_05166.PartialMap.erratum_1_literal_prop_3_5_false`,
  `Papers.arxiv_1611_05166.PartialMap.erratum_2_thm_3_6_counterexample`,
  `Papers.arxiv_1611_05166.PartialMap.erratum_2_literal_thm_3_6_false`,
  `Papers.arxiv_1611_05166.PartialMap.erratum_3_thm_3_7_counterexample`,
  `Papers.arxiv_1611_05166.PartialMap.erratum_3_literal_thm_3_7_false`: concrete counterexamples on
  `ℝ` under all standing assumptions of the paper.
- `Papers.arxiv_1611_05166.PartialMap.isStrongUniformContinuousRel_unitIntervalId`,
  `Papers.arxiv_1611_05166.PartialMap.isUniformContinuousRel_unitIntervalId`,
  `Papers.arxiv_1611_05166.PartialMap.isPointwisePosIdealLim_unitIntervalShiftSeq_evenExtension`,
  `Papers.arxiv_1611_05166.PartialMap.isSupSupIdealLim_unitIntervalShiftSeq_evenExtension`: joint
  consistency witnesses on `unitIntervalShiftSeq` and `unitIntervalId` along
  `Order.Ideal.evenExtensionIdeal`.

## Source correspondence

- `main.tex` (`arXiv:1611.05166`, 2016-11-16, CC0 1.0,
  Prasanta Malik & Argha Ghosh):
  - Section 3, Definition 3.4 (lines 372–374):
    `Papers.arxiv_1611_05166.PartialMap.IsPointwiseIdealLim`,
    `Papers.arxiv_1611_05166.PartialMap.IsPointwisePosIdealLim`,
    `Papers.arxiv_1611_05166.PartialMap.IsPointwiseCofinalPosIdealLim`.
  - Section 3, Proposition 3.5 (lines 376–394):
    `Papers.arxiv_1611_05166.PartialMap.prop_3_5_repaired`,
    `Papers.arxiv_1611_05166.PartialMap.prop_3_5_cofinal_pos`,
    `Papers.arxiv_1611_05166.PartialMap.prop_3_5_cofinal`,
    `Papers.arxiv_1611_05166.PartialMap.erratum_1_prop_3_5_counterexample`,
    `Papers.arxiv_1611_05166.PartialMap.erratum_1_literal_prop_3_5_false`.
  - Section 3, Theorem 3.6 (lines 396–428):
    `Papers.arxiv_1611_05166.PartialMap.IsSupSupIdealLim`,
    `Papers.arxiv_1611_05166.PartialMap.thm_3_6_necessity`,
    `Papers.arxiv_1611_05166.PartialMap.thm_3_6_repaired`,
    `Papers.arxiv_1611_05166.PartialMap.erratum_2_thm_3_6_counterexample`,
    `Papers.arxiv_1611_05166.PartialMap.erratum_2_literal_thm_3_6_false`.
  - Section 3, Theorem 3.7 (lines 430–463):
    `Papers.arxiv_1611_05166.PartialMap.thm_3_7_necessity`,
    `Papers.arxiv_1611_05166.PartialMap.thm_3_7_repaired`,
    `Papers.arxiv_1611_05166.PartialMap.erratum_3_thm_3_7_counterexample`,
    `Papers.arxiv_1611_05166.PartialMap.erratum_3_literal_thm_3_7_false`.

## Formalization notes

In `arXiv:1611.05166` (2016-11-16; see `README.md`, `## Formalization Notes`):
1. **Definition 3.4 and Proposition 3.5 (lines 372–394)**: Definition 3.4 quantifies over cofinal
   subsets `Γ₀ ⊆ Γ`. For `I = Order.Ideal.cofinal Γ` on a nonempty directed set, `IsCofinal Γ₀`
   coincides with `Γ₀ ∉ I` (`(I.trace Γ₀).IsProper`), but for strictly larger nontrivial
   $D$-admissible ideals such as `Order.Ideal.evenExtensionIdeal` on `ℕ`, a cofinal subset can
   belong to `I`, where domain membership `x ∈ D` fails (`erratum_1_literal_prop_3_5_false`).
   Replacing `IsCofinal Γ₀` by `Γ₀ ∉ I` (or `IsCofinal Γ₀ ∧ Γ₀ ∉ I`) yields `prop_3_5_repaired`
   and `prop_3_5_cofinal_pos`.
2. **Theorem 3.6 (lines 396–428)**: The sufficiency direction (lines 405–428) omits upper
   bornological domain convergence `D ∈ ℬ_I^+-lim D_γ` (`Bornology.IsUpperFilterLim`); without
   upper domain convergence, disjoint domains taking identical constant values satisfy the sup-sup
   condition while failing `IsUpperIdealLim` (`erratum_2_literal_thm_3_6_false`). Pairing
   `IsSupSupIdealLim` with `Bornology.IsUpperFilterLim` yields `thm_3_6_repaired`. (Line 405 also
   misnumbers the cross-reference to Proposition 3.2 / Beer et al. [1, Prop. 3.5] as
   `proposition 3.5`.)
3. **Theorem 3.7 (lines 430–463)**: Condition (2) states only lower bornological domain convergence
   `Bornology.IsLowerFilterLim`, relying on Theorem 3.6 (written `theorem 3.2` on line 444) for the
   upper half; adding upper domain convergence (so full two-sided domain convergence
   `Bornology.IsFilterLim` holds) is necessary and sufficient (`erratum_3_literal_thm_3_7_false`,
   `thm_3_7_repaired`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1611_05166.PartialMap

/-! ### Pointwise ideal convergence of partial maps -/

section PointwiseDefs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Literal cofinal-subset pointwise `I`-convergence of a net of partial maps `u_net` to `u`:
whenever `Γ₀ ⊆ Γ` is cofinal and `x ∈ (u_net γ).domain` for every `γ ∈ Γ₀`, we have
`x ∈ u.domain` and `fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, ...⟩` converges to `u.toFun ⟨x, hx⟩` along
`(I.trace Γ₀).toFilter`. -/
def IsPointwiseIdealLim {Γ : Type*} [Preorder Γ] (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  ∀ (Γ₀ : Set Γ) (_ : IsCofinal Γ₀) (x : X) (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
    ∃ hx : x ∈ u.domain,
      Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
        (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩))

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsPointwiseIdealLim`. -/
theorem isPointwiseIdealLim_def {Γ : Type*} [Preorder Γ] (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsPointwiseIdealLim I u_net u =
      (∀ (Γ₀ : Set Γ) (_ : IsCofinal Γ₀) (x : X) (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
        ∃ hx : x ∈ u.domain,
          Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
            (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩))) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsPointwiseIdealLim`. -/
@[simp, grind =]
theorem isPointwiseIdealLim_iff {Γ : Type*} [Preorder Γ] {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsPointwiseIdealLim I u_net u ↔
      ∀ (Γ₀ : Set Γ) (_ : IsCofinal Γ₀) (x : X) (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
        ∃ hx : x ∈ u.domain,
          Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
            (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩)) :=
  Iff.rfl

/-- Positive-subset pointwise `I`-convergence of a net of partial maps `u_net` to `u`: whenever
`Γ₀ ∉ I` (equivalently `(I.trace Γ₀).IsProper`) and `x ∈ (u_net γ).domain` for every `γ ∈ Γ₀`, we
have `x ∈ u.domain` and `fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, ...⟩` converges to `u.toFun ⟨x, hx⟩`
along `(I.trace Γ₀).toFilter`. -/
def IsPointwisePosIdealLim {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  ∀ (Γ₀ : Set Γ) (_ : Γ₀ ∉ I) (x : X) (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
    ∃ hx : x ∈ u.domain,
      Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
        (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩))

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsPointwisePosIdealLim`. -/
theorem isPointwisePosIdealLim_def {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsPointwisePosIdealLim I u_net u =
      (∀ (Γ₀ : Set Γ) (_ : Γ₀ ∉ I) (x : X) (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
        ∃ hx : x ∈ u.domain,
          Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
            (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩))) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsPointwisePosIdealLim`. -/
@[simp, grind =]
theorem isPointwisePosIdealLim_iff {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsPointwisePosIdealLim I u_net u ↔
      ∀ (Γ₀ : Set Γ) (_ : Γ₀ ∉ I) (x : X) (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
        ∃ hx : x ∈ u.domain,
          Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
            (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩)) :=
  Iff.rfl

/-- Cofinal-and-`I`-positive pointwise `I`-convergence of a net of partial maps `u_net` to `u`,
testing all subsets `Γ₀ ⊆ Γ` satisfying `IsCofinal Γ₀ ∧ Γ₀ ∉ I`. -/
def IsPointwiseCofinalPosIdealLim {Γ : Type*} [Preorder Γ] (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  ∀ (Γ₀ : Set Γ) (_ : IsCofinal Γ₀ ∧ Γ₀ ∉ I) (x : X) (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
    ∃ hx : x ∈ u.domain,
      Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
        (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩))

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsPointwiseCofinalPosIdealLim`. -/
theorem isPointwiseCofinalPosIdealLim_def {Γ : Type*} [Preorder Γ] (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsPointwiseCofinalPosIdealLim I u_net u =
      (∀ (Γ₀ : Set Γ) (_ : IsCofinal Γ₀ ∧ Γ₀ ∉ I) (x : X)
          (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
        ∃ hx : x ∈ u.domain,
          Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
            (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩))) :=
  rfl

/-- Unfolding characterization of
`Papers.arxiv_1611_05166.PartialMap.IsPointwiseCofinalPosIdealLim`. -/
@[simp, grind =]
theorem isPointwiseCofinalPosIdealLim_iff {Γ : Type*} [Preorder Γ] {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsPointwiseCofinalPosIdealLim I u_net u ↔
      ∀ (Γ₀ : Set Γ) (_ : IsCofinal Γ₀ ∧ Γ₀ ∉ I) (x : X)
          (hxγ : ∀ γ ∈ Γ₀, x ∈ (u_net γ).domain),
        ∃ hx : x ∈ u.domain,
          Filter.Tendsto (fun γ : Γ₀ ↦ (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩)
            (I.trace Γ₀).toFilter (𝓝 (u.toFun ⟨x, hx⟩)) :=
  Iff.rfl

/-- Over a nonempty directed preorder `Γ`, literal cofinal-subset pointwise convergence for
`Order.Ideal.cofinal Γ` coincides with `I`-positive pointwise convergence for
`Order.Ideal.cofinal Γ`. -/
theorem isPointwiseIdealLim_cofinal_iff {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsPointwiseIdealLim (Order.Ideal.cofinal Γ) u_net u ↔
      IsPointwisePosIdealLim (Order.Ideal.cofinal Γ) u_net u := by
  rw [isPointwiseIdealLim_iff, isPointwisePosIdealLim_iff]
  refine forall_congr' fun Γ₀ ↦ ?_
  rw [Order.Ideal.isCofinal_iff_notMem_cofinal]

end PointwiseDefs

/-! ### Upper bornological ideal convergence to continuous partial maps -/

section PointwiseFromUpper

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {b : Bornology X}

/-- Upper bornological `I`-convergence of a net `u_net` to a continuous partial map `u` implies
`I`-positive pointwise `I`-convergence of `u_net` to `u`. -/
theorem prop_3_5_repaired {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (hu : u.IsContinuous) (h : IsUpperIdealLim b I u_net u) :
    IsPointwisePosIdealLim I u_net u := by
  rw [isPointwisePosIdealLim_iff]
  intro Γ₀ hΓ₀ x hxγ
  have htr_neBot : (I.trace Γ₀).toFilter.NeBot :=
    (Order.Ideal.isProper_trace_iff.mpr hΓ₀).neBot_toFilter
  have hdom := prop_3_1_upper h
  have hx : x ∈ u.domain := by
    rw [← u.isClosed_domain.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hmem : {γ : Γ | (u_net γ).domain ∩ {x} ⊆ Metric.thickening ε u.domain} ∈ I.toFilter :=
      Bornology.isUpperFilterLim_iff.mp hdom {x} (@Bornology.isBounded_singleton X b x) ε hε
    have hmem_tr :
        Subtype.val ⁻¹' {γ : Γ | (u_net γ).domain ∩ {x} ⊆ Metric.thickening ε u.domain} ∈
          (I.trace Γ₀).toFilter := by
      rw [Order.Ideal.toFilter_trace]
      exact Filter.preimage_mem_comap hmem
    obtain ⟨γ, hγ⟩ := htr_neBot.nonempty_of_mem hmem_tr
    have hx_th : x ∈ Metric.thickening ε u.domain := hγ ⟨hxγ γ.1 γ.2, Set.mem_singleton x⟩
    exact Metric.mem_thickening_iff.mp hx_th
  refine ⟨hx, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuous_iff.mp (isContinuous_iff.mp hu) ⟨x, hx⟩ (ε / 2) (half_pos hε)
  let δ := min δ₁ (ε / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hε)
  have hgr : {γ : Γ | (u_net γ).graph ∩ ({x} ×ˢ Set.univ) ⊆ Metric.thickening δ u.graph} ∈
      I.toFilter :=
    Bornology.isUpperFilterLim_induced_fst_iff.mp (thm_3_4_graph_upper.mpr h)
      {x} (@Bornology.isBounded_singleton X b x) δ hδ_pos
  have hgr_tr :
      Subtype.val ⁻¹'
        {γ : Γ | (u_net γ).graph ∩ ({x} ×ˢ Set.univ) ⊆ Metric.thickening δ u.graph} ∈
        (I.trace Γ₀).toFilter := by
    rw [Order.Ideal.toFilter_trace]
    exact Filter.preimage_mem_comap hgr
  refine Filter.mem_of_superset hgr_tr fun γ hγ ↦ ?_
  have hp : (x, (u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩) ∈ (u_net γ.1).graph ∩ ({x} ×ˢ Set.univ) :=
    ⟨((u_net γ.1).mem_graph_iff _).mpr ⟨hxγ γ.1 γ.2, rfl⟩, Set.mem_singleton x, Set.mem_univ _⟩
  obtain ⟨q, hq_gr, hdist⟩ := Metric.mem_thickening_iff.mp (hγ hp)
  obtain ⟨hqD, hq_eq⟩ := (u.mem_graph_iff q).mp hq_gr
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hqx_lt : dist (⟨q.1, hqD⟩ : u.domain) ⟨x, hx⟩ < δ₁ := by
    change dist q.1 x < δ₁
    rw [dist_comm]
    exact hdist.1.trans_le (min_le_left δ₁ (ε / 2))
  have hu_lt : dist (u.toFun ⟨q.1, hqD⟩) (u.toFun ⟨x, hx⟩) < ε / 2 := hδ₁ ⟨q.1, hqD⟩ hqx_lt
  have hy_lt : dist ((u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩) (u.toFun ⟨q.1, hqD⟩) < ε / 2 := by
    rw [hq_eq]
    exact hdist.2.trans_le (min_le_right δ₁ (ε / 2))
  calc
    dist ((u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩) (u.toFun ⟨x, hx⟩) ≤
        dist ((u_net γ.1).toFun ⟨x, hxγ γ.1 γ.2⟩) (u.toFun ⟨q.1, hqD⟩) +
          dist (u.toFun ⟨q.1, hqD⟩) (u.toFun ⟨x, hx⟩) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hy_lt hu_lt
    _ = ε := add_halves ε

/-- Upper bornological `I`-convergence of a net `u_net` over a preorder `Γ` to a continuous partial
map `u` implies cofinal-and-`I`-positive pointwise `I`-convergence. -/
theorem prop_3_5_cofinal_pos {Γ : Type*} [Preorder Γ] {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (hu : u.IsContinuous) (h : IsUpperIdealLim b I u_net u) :
    IsPointwiseCofinalPosIdealLim I u_net u := by
  rw [isPointwiseCofinalPosIdealLim_iff]
  intro Γ₀ hΓ₀
  exact isPointwisePosIdealLim_iff.mp (prop_3_5_repaired hu h) Γ₀ hΓ₀.2

/-- Over a nonempty directed preorder `Γ`, upper bornological net convergence `IsUpperLim b u_net u`
to a continuous partial map `u` implies cofinal-subset pointwise convergence along
`Order.Ideal.cofinal Γ`. -/
theorem prop_3_5_cofinal {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (hu : u.IsContinuous) (h : IsUpperLim b u_net u) :
    IsPointwiseIdealLim (Order.Ideal.cofinal Γ) u_net u :=
  isPointwiseIdealLim_cofinal_iff.mpr (prop_3_5_repaired hu (isUpperLim_iff.mp h))

end PointwiseFromUpper

/-! ### Counterexample to literal cofinal-subset pointwise ideal convergence -/

section Erratum1

/-- The domain of `Papers.arxiv_1611_05166.PartialMap.zeroConst` is `{(0 : ℝ)}`. -/
@[simp, grind =]
theorem domain_zeroConst : zeroConst.domain = {0} :=
  rfl

/-- Evaluation of `Papers.arxiv_1611_05166.PartialMap.zeroConst` returns `0`. -/
@[simp, grind =]
theorem toFun_zeroConst (x : zeroConst.domain) : zeroConst.toFun x = 0 :=
  rfl

/-- Constant partial map `0` supported on `{0, 1} ⊆ ℝ`. -/
def zeroOneZeroConst : PartialMap ℝ ℝ :=
  constOn {0, 1} (Set.insert_nonempty 0 {1})
    ((Set.finite_singleton (1 : ℝ)).insert 0).isClosed 0

/-- The domain of `Papers.arxiv_1611_05166.PartialMap.zeroOneZeroConst` is `{0, 1}`. -/
@[simp, grind =]
theorem domain_zeroOneZeroConst : zeroOneZeroConst.domain = {0, 1} :=
  rfl

/-- Evaluation of `Papers.arxiv_1611_05166.PartialMap.zeroOneZeroConst` returns `0`. -/
@[simp, grind =]
theorem toFun_zeroOneZeroConst (x : zeroOneZeroConst.domain) : zeroOneZeroConst.toFun x = 0 :=
  rfl

/-- `Papers.arxiv_1611_05166.PartialMap.zeroOneZeroConst` is continuous. -/
theorem isContinuous_zeroOneZeroConst : zeroOneZeroConst.IsContinuous :=
  isContinuous_constOn _ _ _ 0

/-- Sequence of continuous partial maps equal to `zeroOneZeroConst` (`{0, 1} ↦ 0`) on
`Set.range (2 * ·)` and `zeroConst` (`{0} ↦ 0`) on odd indices. -/
noncomputable def evenZeroOneSeq (n : ℕ) : PartialMap ℝ ℝ :=
  have := Classical.propDecidable (n ∈ Set.range (2 * · : ℕ → ℕ))
  if n ∈ Set.range (2 * · : ℕ → ℕ) then zeroOneZeroConst else zeroConst

/-- On `Set.range (2 * ·)`, `evenZeroOneSeq` evaluates to `zeroOneZeroConst`. -/
theorem evenZeroOneSeq_of_mem_range {n : ℕ} (hn : n ∈ Set.range (2 * · : ℕ → ℕ)) :
    evenZeroOneSeq n = zeroOneZeroConst := by
  classical
  change (if n ∈ Set.range (2 * · : ℕ → ℕ) then zeroOneZeroConst else zeroConst) = zeroOneZeroConst
  simp only [hn, ↓reduceIte]

/-- Outside `Set.range (2 * ·)`, `evenZeroOneSeq` evaluates to `zeroConst`. -/
theorem evenZeroOneSeq_of_notMem_range {n : ℕ} (hn : n ∉ Set.range (2 * · : ℕ → ℕ)) :
    evenZeroOneSeq n = zeroConst := by
  classical
  change (if n ∈ Set.range (2 * · : ℕ → ℕ) then zeroOneZeroConst else zeroConst) = zeroConst
  simp only [hn, ↓reduceIte]

/-- Every term of `evenZeroOneSeq` is a continuous partial map. -/
theorem isContinuous_evenZeroOneSeq (n : ℕ) : (evenZeroOneSeq n).IsContinuous := by
  by_cases hn : n ∈ Set.range (2 * · : ℕ → ℕ)
  · rw [evenZeroOneSeq_of_mem_range hn]
    exact isContinuous_zeroOneZeroConst
  · rw [evenZeroOneSeq_of_notMem_range hn]
    exact isContinuous_zeroConst

private lemma isIdealLim_of_eq_mem_toFilter {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (heq : {γ : Γ | u_net γ = u} ∈ I.toFilter) :
    IsIdealLim b I u_net u := by
  have hc := isIdealLim_const b I u
  refine isIdealLim_iff.mpr ⟨isLowerIdealLim_iff.mpr fun B hB ε hε ↦ ?_,
    isUpperIdealLim_iff.mpr fun B hB ε hε ↦ ?_⟩
  · refine Filter.mem_of_superset (Filter.inter_mem heq (isLowerIdealLim_iff.mp hc.1 B hB ε hε))
      fun γ ⟨hγeq, hγc⟩ B₁ hB₁ ↦ ?_
    rw [hγeq]
    exact hγc B₁ hB₁
  · refine Filter.mem_of_superset (Filter.inter_mem heq (isUpperIdealLim_iff.mp hc.2 B hB ε hε))
      fun γ ⟨hγeq, hγc⟩ B₁ hB₁ ↦ ?_
    rw [hγeq]
    exact hγc B₁ hB₁

/-- Concrete counterexample on `ℝ` with `Γ = ℕ` and the nontrivial $D$-admissible ideal
`Order.Ideal.evenExtensionIdeal`: the sequence `evenZeroOneSeq` of continuous partial maps
bornologically `I`-converges (both lower and upper) to the continuous partial map `zeroConst`, yet
fails literal cofinal-subset pointwise `I`-convergence because `1 ∈ (evenZeroOneSeq n).domain` on
the cofinal ideal-null set `Set.range (2 * ·)` while `1 ∉ zeroConst.domain`. -/
theorem erratum_1_prop_3_5_counterexample :
    Order.Ideal.evenExtensionIdeal.IsNontrivial ∧
      Order.Ideal.evenExtensionIdeal.IsDAdmissible ∧
      (∀ n : ℕ, (evenZeroOneSeq n).IsContinuous) ∧
      zeroConst.IsContinuous ∧
      IsIdealLim (inferInstance : Bornology ℝ) Order.Ideal.evenExtensionIdeal
        evenZeroOneSeq zeroConst ∧
      ¬ IsPointwiseIdealLim Order.Ideal.evenExtensionIdeal evenZeroOneSeq zeroConst := by
  refine ⟨Order.Ideal.isNontrivial_evenExtensionIdeal,
    Order.Ideal.isDAdmissible_evenExtensionIdeal,
    isContinuous_evenZeroOneSeq, isContinuous_zeroConst, ?_, ?_⟩
  · refine isIdealLim_of_eq_mem_toFilter ?_
    rw [Order.Ideal.mem_toFilter_iff]
    refine Order.Ideal.evenExtensionIdeal.lower (fun n hn ↦ ?_)
      Order.Ideal.range_two_mul_mem_evenExtensionIdeal
    by_contra hnot
    exact hn (evenZeroOneSeq_of_notMem_range hnot)
  · intro hpw
    have hxγ : ∀ n ∈ Set.range (2 * · : ℕ → ℕ), (1 : ℝ) ∈ (evenZeroOneSeq n).domain := by
      intro n hn
      rw [evenZeroOneSeq_of_mem_range hn, domain_zeroOneZeroConst]
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    obtain ⟨hx, -⟩ :=
      isPointwiseIdealLim_iff.mp hpw (Set.range (2 * · : ℕ → ℕ))
        Order.Ideal.isCofinal_range_two_mul 1 hxγ
    rw [domain_zeroConst, Set.mem_singleton_iff] at hx
    norm_num at hx

/-- Negation of the literal universal statement quantifying over arbitrary cofinal subsets `Γ₀`
without requiring `Γ₀ ∉ I`, even under nontriviality and $D$-admissibility of `I`. -/
theorem erratum_1_literal_prop_3_5_false :
    ¬ (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (b : Bornology X)
        (Γ : Type) [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
        (I : Order.Ideal (Set Γ)), I.IsNontrivial → I.IsDAdmissible →
        ∀ (u_net : Γ → PartialMap X Y) (u : PartialMap X Y),
          u.IsContinuous → IsUpperIdealLim b I u_net u → IsPointwiseIdealLim I u_net u) := by
  intro hall
  obtain ⟨hnt, hda, -, hu, hlim, hnot_pw⟩ := erratum_1_prop_3_5_counterexample
  exact hnot_pw (hall ℝ ℝ (inferInstance : Bornology ℝ) ℕ Order.Ideal.evenExtensionIdeal
    hnt hda evenZeroOneSeq zeroConst hu hlim.isUpperIdealLim)

end Erratum1

/-! ### Sup-sup metric criterion and strong uniform continuity characterization -/

section SupSupAndUpper

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The `ENNReal` `⨆`–`⨆` extended-distance criterion along `I.toFilter` relative to a bornology
`b`: for every `b`-bounded `B ⊆ X` and every `ε > 0`, there exists `ζ > 0` such that the set of
indices `γ` where `edist (u.toFun x) ((u_net γ).toFun z)` has double supremum strictly below
`ENNReal.ofReal ε` over `z ∈ (u_net γ).domain ∩ B` and `x ∈ u.domain ∩ Metric.ball z ζ` belongs to
`I.toFilter`. -/
def IsSupSupIdealLim (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) : Prop :=
  ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
    ∃ ζ : ℝ, 0 < ζ ∧
      {γ : Γ | ⨆ (z : (u_net γ).domain) (_ : (z : X) ∈ B),
        ⨆ (x : u.domain) (_ : (x : X) ∈ Metric.ball (z : X) ζ),
          edist (u.toFun x) ((u_net γ).toFun z) < ENNReal.ofReal ε} ∈ I.toFilter

/-- Definitional unfolding of `Papers.arxiv_1611_05166.PartialMap.IsSupSupIdealLim`. -/
theorem isSupSupIdealLim_def (b : Bornology X) {Γ : Type*} (I : Order.Ideal (Set Γ))
    (u_net : Γ → PartialMap X Y) (u : PartialMap X Y) :
    IsSupSupIdealLim b I u_net u =
      (∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∃ ζ : ℝ, 0 < ζ ∧
          {γ : Γ | ⨆ (z : (u_net γ).domain) (_ : (z : X) ∈ B),
            ⨆ (x : u.domain) (_ : (x : X) ∈ Metric.ball (z : X) ζ),
              edist (u.toFun x) ((u_net γ).toFun z) < ENNReal.ofReal ε} ∈ I.toFilter) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1611_05166.PartialMap.IsSupSupIdealLim`. -/
@[simp, grind =]
theorem isSupSupIdealLim_iff {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y} :
    IsSupSupIdealLim b I u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∃ ζ : ℝ, 0 < ζ ∧
          {γ : Γ | ⨆ (z : (u_net γ).domain) (_ : (z : X) ∈ B),
            ⨆ (x : u.domain) (_ : (x : X) ∈ Metric.ball (z : X) ζ),
              edist (u.toFun x) ((u_net γ).toFun z) < ENNReal.ofReal ε} ∈ I.toFilter :=
  Iff.rfl

/-- Necessity of the sup-sup metric criterion: if `u` is strongly uniformly continuous relative to
`b`, then upper bornological `I`-convergence of `u_net` to `u` implies
`IsSupSupIdealLim b I u_net u`. -/
theorem thm_3_6_necessity {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (hu : Bornology.IsStrongUniformContinuousRel b u.domain u.toFun)
    (h : IsUpperIdealLim b I u_net u) :
    IsSupSupIdealLim b I u_net u := by
  rw [isSupSupIdealLim_iff]
  intro B hB ε hε
  let η : ℝ := ε / 3
  have hη_pos : 0 < η := by positivity
  have h2η_lt : 2 * η < ε := by linarith [show η = ε / 3 from rfl]
  obtain ⟨δ, hδ_pos, hδ⟩ := Bornology.isStrongUniformContinuousRel_iff.mp hu B hB η hη_pos
  let ζ : ℝ := min δ (2 * η) / 2
  have hζ_pos : 0 < ζ := half_pos (lt_min hδ_pos (by positivity))
  have h2ζ_le_δ : 2 * ζ ≤ δ := by
    linarith [show ζ = min δ (2 * η) / 2 from rfl, min_le_left δ (2 * η)]
  have hζ_le_η : ζ ≤ η := by
    linarith [show ζ = min δ (2 * η) / 2 from rfl, min_le_right δ (2 * η)]
  have hζ_lt_δ : ζ < δ := by linarith
  have hinf_mem :
      {γ : Γ | ⨆ (z : (u_net γ).domain) (_ : (z : X) ∈ B),
        ⨅ (x : u.domain) (_ : (x : X) ∈ Metric.ball (z : X) ζ),
          edist (u.toFun x) ((u_net γ).toFun z) < ENNReal.ofReal ζ} ∈ I.toFilter :=
    prop_3_2_upper_iff_iSup_iInf.mp h B hB ζ hζ_pos
  refine ⟨ζ, hζ_pos, Filter.mem_of_superset hinf_mem fun γ hγ_inf ↦ ?_⟩
  refine (iSup₂_le fun z hzB ↦ iSup₂_le fun x hx_ball ↦ ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr h2η_lt)
  have hz_inf_lt :
      ⨅ (w : u.domain) (_ : (w : X) ∈ Metric.ball (z : X) ζ),
        edist (u.toFun w) ((u_net γ).toFun z) < ENNReal.ofReal ζ :=
    (le_iSup₂ (f := fun (z : (u_net γ).domain) (_ : (z : X) ∈ B) ↦
      ⨅ (w : u.domain) (_ : (w : X) ∈ Metric.ball (z : X) ζ),
        edist (u.toFun w) ((u_net γ).toFun z)) z hzB).trans_lt (Set.mem_ofPred.mp hγ_inf)
  rw [iInf_lt_iff] at hz_inf_lt
  obtain ⟨w, hw_lt⟩ := hz_inf_lt
  rw [iInf_lt_iff] at hw_lt
  obtain ⟨hw_ball, hedist_wz⟩ := hw_lt
  have hx_th : (x : X) ∈ Metric.thickening δ B :=
    Metric.ball_subset_thickening hzB δ (Metric.ball_subset_ball hζ_lt_δ.le hx_ball)
  have hw_th : (w : X) ∈ Metric.thickening δ B :=
    Metric.ball_subset_thickening hzB δ (Metric.ball_subset_ball hζ_lt_δ.le hw_ball)
  have hdist_xw : dist (x : X) (w : X) < δ := by
    have hxz : dist (x : X) (z : X) < ζ := Metric.mem_ball.mp hx_ball
    have hwz : dist (z : X) (w : X) < ζ := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hw_ball
    calc
      dist (x : X) (w : X) ≤ dist (x : X) (z : X) + dist (z : X) (w : X) := dist_triangle _ _ _
      _ < ζ + ζ := add_lt_add hxz hwz
      _ = 2 * ζ := (two_mul ζ).symm
      _ ≤ δ := h2ζ_le_δ
  have hu_xw : dist (u.toFun x) (u.toFun w) < η := hδ x w hx_th hw_th hdist_xw
  have hdist_wz : dist (u.toFun w) ((u_net γ).toFun z) < ζ := by
    rw [edist_dist] at hedist_wz
    exact (ENNReal.ofReal_lt_ofReal_iff hζ_pos).mp hedist_wz
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    dist (u.toFun x) ((u_net γ).toFun z) ≤
        dist (u.toFun x) (u.toFun w) + dist (u.toFun w) ((u_net γ).toFun z) :=
      dist_triangle _ _ _
    _ ≤ η + ζ := add_le_add hu_xw.le hdist_wz.le
    _ ≤ η + η := add_le_add le_rfl hζ_le_η
    _ = 2 * η := (two_mul η).symm

/-- For a partial map `u` that is strongly uniformly continuous relative to `b`, upper bornological
`I`-convergence `IsUpperIdealLim b I u_net u` is equivalent to upper bornological convergence of
domains `Bornology.IsUpperFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain` together
with `IsSupSupIdealLim b I u_net u`. -/
theorem thm_3_6_repaired {b : Bornology X} {Γ : Type*} {I : Order.Ideal (Set Γ)}
    {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}
    (hu : Bornology.IsStrongUniformContinuousRel b u.domain u.toFun) :
    IsUpperIdealLim b I u_net u ↔
      Bornology.IsUpperFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain ∧
        IsSupSupIdealLim b I u_net u := by
  refine ⟨fun h ↦ ⟨prop_3_1_upper h, thm_3_6_necessity hu h⟩, ?_⟩
  rintro ⟨hdom, hsup⟩
  rw [prop_3_2_upper_iff_iSup_iInf]
  intro B hB ε hε
  obtain ⟨ζ, hζ_pos, hsup_mem⟩ := isSupSupIdealLim_iff.mp hsup B hB ε hε
  let r : ℝ := min ζ ε
  have hr_pos : 0 < r := lt_min hζ_pos hε
  have hdom_mem : {γ : Γ | (u_net γ).domain ∩ B ⊆ Metric.thickening r u.domain} ∈ I.toFilter :=
    Bornology.isUpperFilterLim_iff.mp hdom B hB r hr_pos
  refine Filter.mem_of_superset (Filter.inter_mem hdom_mem hsup_mem) ?_
  rintro γ ⟨hγ_dom, hγ_sup⟩
  refine (iSup₂_mono fun z hzB ↦ ?_).trans_lt (Set.mem_ofPred.mp hγ_sup)
  obtain ⟨x₀, hx₀D, hdist_zx₀⟩ := Metric.mem_thickening_iff.mp (hγ_dom ⟨z.2, hzB⟩)
  let x' : u.domain := ⟨x₀, hx₀D⟩
  have hx'_ε : (x' : X) ∈ Metric.ball (z : X) ε := by
    rw [Metric.mem_ball, dist_comm]
    exact hdist_zx₀.trans_le (min_le_right ζ ε)
  have hx'_ζ : (x' : X) ∈ Metric.ball (z : X) ζ := by
    rw [Metric.mem_ball, dist_comm]
    exact hdist_zx₀.trans_le (min_le_left ζ ε)
  exact (iInf₂_le x' hx'_ε).trans
    (le_iSup₂ (f := fun (x : u.domain) (_ : (x : X) ∈ Metric.ball (z : X) ζ) ↦
      edist (u.toFun x) ((u_net γ).toFun z)) x' hx'_ζ)

end SupSupAndUpper

/-! ### Counterexample to sufficiency of the sup-sup criterion without upper domain convergence -/

section Erratum2

/-- Concrete counterexample on `ℝ` with the metric bornology, `Γ = ℕ`, and the nontrivial
$D$-admissible ideal `Order.Ideal.cofinal ℕ`: for `u = zeroConst` (`{0} ↦ 0`) and the constant
sequence `fun _ : ℕ ↦ singletonConst 10 0` (`{10} ↦ 0`), `u` is strongly uniformly continuous
relative to the metric bornology and `IsSupSupIdealLim` holds, yet `IsUpperIdealLim` fails because
the domains `{10}` do not upper bornologically converge to `{0}`. -/
theorem erratum_2_thm_3_6_counterexample :
    (Order.Ideal.cofinal ℕ).IsNontrivial ∧
      (Order.Ideal.cofinal ℕ).IsDAdmissible ∧
      Bornology.IsStrongUniformContinuousRel (inferInstance : Bornology ℝ)
        zeroConst.domain zeroConst.toFun ∧
      IsSupSupIdealLim (inferInstance : Bornology ℝ) (Order.Ideal.cofinal ℕ)
        (fun _ : ℕ ↦ singletonConst 10 0) zeroConst ∧
      ¬ IsUpperIdealLim (inferInstance : Bornology ℝ) (Order.Ideal.cofinal ℕ)
        (fun _ : ℕ ↦ singletonConst 10 0) zeroConst := by
  refine ⟨Order.Ideal.isNontrivial_cofinal, Order.Ideal.isDAdmissible_cofinal,
    uniformContinuous_const.isStrongUniformContinuousRel, ?_, ?_⟩
  · rw [isSupSupIdealLim_iff]
    intro B _ ε hε
    refine ⟨20, by norm_num, Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ ?_⟩
    have hzero :
        ⨆ (z : (singletonConst (10 : ℝ) (0 : ℝ)).domain) (_ : (z : ℝ) ∈ B),
          ⨆ (x : zeroConst.domain) (_ : (x : ℝ) ∈ Metric.ball (z : ℝ) 20),
            edist (zeroConst.toFun x) ((singletonConst (10 : ℝ) (0 : ℝ)).toFun z) ≤ 0 :=
      iSup₂_le fun z _ ↦ iSup₂_le fun x _ ↦ by
        rw [toFun_zeroConst, toFun_singletonConst, edist_self]
    exact hzero.trans_lt (ENNReal.ofReal_pos.mpr hε)
  · intro hup
    have hdom := isUpperFilterLim_cofinal_iff_eventually_atTop.mp
      (prop_3_1_upper hup) {10} Bornology.isBounded_singleton 1 one_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
    have hmem : (10 : ℝ) ∈ Metric.thickening 1 zeroConst.domain :=
      hN N le_rfl ⟨by simp, Set.mem_singleton 10⟩
    rw [domain_zeroConst, Metric.thickening_singleton, Metric.mem_ball, Real.dist_eq] at hmem
    norm_num at hmem

/-- Negation of the literal equivalence between `IsUpperIdealLim` and `IsSupSupIdealLim` when
upper bornological domain convergence is omitted. -/
theorem erratum_2_literal_thm_3_6_false :
    ¬ (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (b : Bornology X)
        (Γ : Type) [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
        (I : Order.Ideal (Set Γ)), I.IsNontrivial → I.IsDAdmissible →
        ∀ (u_net : Γ → PartialMap X Y) (u : PartialMap X Y),
          Bornology.IsStrongUniformContinuousRel b u.domain u.toFun →
          (IsUpperIdealLim b I u_net u ↔ IsSupSupIdealLim b I u_net u)) := by
  intro hall
  obtain ⟨hnt, hda, hsuc, hsup, hnot_up⟩ := erratum_2_thm_3_6_counterexample
  exact hnot_up ((hall ℝ ℝ (inferInstance : Bornology ℝ) ℕ (Order.Ideal.cofinal ℕ)
    hnt hda (fun _ ↦ singletonConst 10 0) zeroConst hsuc).mpr hsup)

end Erratum2

/-! ### Two-sided characterization under enlargement-stable bornologies -/

section EnlargementStableTwoSided

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {b : Bornology X}
  {Γ : Type*} {I : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}

/-- Under an enlargement-stable bornology `b` and uniform continuity of `u` relative to `b`,
two-sided bornological `I`-convergence `IsIdealLim b I u_net u` implies both `IsSupSupIdealLim`
and lower bornological domain convergence `Bornology.IsLowerFilterLim`. -/
theorem thm_3_7_necessity (hb : Bornology.IsEnlargementStable X b)
    (hu : Bornology.IsUniformContinuousRel b u.domain u.toFun)
    (h : IsIdealLim b I u_net u) :
    IsSupSupIdealLim b I u_net u ∧
      Bornology.IsLowerFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain :=
  ⟨thm_3_6_necessity (hb.isStrongUniformContinuousRel hu) h.isUpperIdealLim,
    prop_3_1_lower h.isLowerIdealLim⟩

/-- Under an enlargement-stable bornology `b` and uniform continuity of `u` relative to `b`,
two-sided bornological `I`-convergence `IsIdealLim b I u_net u` is equivalent to the conjunction of
`IsSupSupIdealLim b I u_net u` and two-sided bornological domain convergence
`Bornology.IsFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain`. -/
theorem thm_3_7_repaired (hb : Bornology.IsEnlargementStable X b)
    (hu : Bornology.IsUniformContinuousRel b u.domain u.toFun) :
    IsIdealLim b I u_net u ↔
      IsSupSupIdealLim b I u_net u ∧
        Bornology.IsFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain := by
  refine ⟨fun h ↦ ⟨(thm_3_7_necessity hb hu h).1, prop_3_1 h⟩, ?_⟩
  rintro ⟨hsup, hdom⟩
  have hsuc : Bornology.IsStrongUniformContinuousRel b u.domain u.toFun :=
    hb.isStrongUniformContinuousRel hu
  have hup : IsUpperIdealLim b I u_net u :=
    (thm_3_6_repaired hsuc).mpr ⟨hdom.isUpperFilterLim, hsup⟩
  refine isIdealLim_iff.mpr ⟨prop_3_3_lower_iff_iSup_iInf.mpr fun B hB ε hε ↦ ?_, hup⟩
  obtain ⟨ζ₁, hζ₁_pos, hζ₁_le_ε, hB₁⟩ := hb.isBounded_thickening_of_le hB hε
  obtain ⟨ζ₂, hζ₂_pos, hC⟩ :=
    isSupSupIdealLim_iff.mp hsup (Metric.thickening ζ₁ B) hB₁ (ε / 2) (half_pos hε)
  let ζ : ℝ := min ζ₁ ζ₂
  have hζ_pos : 0 < ζ := lt_min hζ₁_pos hζ₂_pos
  have hζ_le_ε : ζ ≤ ε := (min_le_left ζ₁ ζ₂).trans hζ₁_le_ε
  have hE : {γ : Γ | u.domain ∩ B ⊆ Metric.thickening ζ (u_net γ).domain} ∈ I.toFilter :=
    Bornology.isLowerFilterLim_iff.mp hdom.isLowerFilterLim B hB ζ hζ_pos
  refine Filter.mem_of_superset (Filter.inter_mem hC hE) ?_
  rintro γ ⟨hγC, hγE⟩
  refine (iSup₂_le fun z hzB ↦ ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  obtain ⟨x₀, hx₀D, hdist_zx₀⟩ := Metric.mem_thickening_iff.mp (hγE ⟨z.2, hzB⟩)
  let w : (u_net γ).domain := ⟨x₀, hx₀D⟩
  have hw_th : (w : X) ∈ Metric.thickening ζ₁ B := by
    refine Metric.ball_subset_thickening hzB ζ₁ ?_
    rw [Metric.mem_ball, dist_comm]
    exact hdist_zx₀.trans_le (min_le_left ζ₁ ζ₂)
  have hz_ball : (z : X) ∈ Metric.ball (w : X) ζ₂ := by
    rw [Metric.mem_ball]
    exact hdist_zx₀.trans_le (min_le_right ζ₁ ζ₂)
  have hw_ball : (w : X) ∈ Metric.ball (z : X) ε := by
    rw [Metric.mem_ball, dist_comm]
    exact hdist_zx₀.trans_le hζ_le_ε
  have hedist_zw : edist (u.toFun z) ((u_net γ).toFun w) ≤ ENNReal.ofReal (ε / 2) := by
    have hle₁ :
        edist (u.toFun z) ((u_net γ).toFun w) ≤
          ⨆ (y : u.domain) (_ : (y : X) ∈ Metric.ball (w : X) ζ₂),
            edist (u.toFun y) ((u_net γ).toFun w) :=
      le_iSup₂ (f := fun (y : u.domain) (_ : (y : X) ∈ Metric.ball (w : X) ζ₂) ↦
        edist (u.toFun y) ((u_net γ).toFun w)) z hz_ball
    have hle₂ :
        ⨆ (y : u.domain) (_ : (y : X) ∈ Metric.ball (w : X) ζ₂),
          edist (u.toFun y) ((u_net γ).toFun w) ≤
        ⨆ (v : (u_net γ).domain) (_ : (v : X) ∈ Metric.thickening ζ₁ B),
          ⨆ (y : u.domain) (_ : (y : X) ∈ Metric.ball (v : X) ζ₂),
            edist (u.toFun y) ((u_net γ).toFun v) :=
      le_iSup₂ (f := fun (v : (u_net γ).domain) (_ : (v : X) ∈ Metric.thickening ζ₁ B) ↦
        ⨆ (y : u.domain) (_ : (y : X) ∈ Metric.ball (v : X) ζ₂),
          edist (u.toFun y) ((u_net γ).toFun v)) w hw_th
    exact (hle₁.trans hle₂).trans hγC.le
  exact (iInf₂_le w hw_ball).trans hedist_zw

end EnlargementStableTwoSided

/-! ### Counterexample to two-sided sufficiency with lower-only domain convergence -/

section Erratum3

/-- Constant partial map `0` supported on `{0, 10} ⊆ ℝ`. -/
def zeroTenZeroConst : PartialMap ℝ ℝ :=
  constOn {0, 10} (Set.insert_nonempty 0 {10})
    ((Set.finite_singleton (10 : ℝ)).insert 0).isClosed 0

/-- The domain of `Papers.arxiv_1611_05166.PartialMap.zeroTenZeroConst` is `{0, 10}`. -/
@[simp, grind =]
theorem domain_zeroTenZeroConst : zeroTenZeroConst.domain = {0, 10} :=
  rfl

/-- Evaluation of `Papers.arxiv_1611_05166.PartialMap.zeroTenZeroConst` returns `0`. -/
@[simp, grind =]
theorem toFun_zeroTenZeroConst (x : zeroTenZeroConst.domain) : zeroTenZeroConst.toFun x = 0 :=
  rfl

/-- `Papers.arxiv_1611_05166.PartialMap.zeroTenZeroConst` is continuous. -/
theorem isContinuous_zeroTenZeroConst : zeroTenZeroConst.IsContinuous :=
  isContinuous_constOn _ _ _ 0

/-- Concrete counterexample on `ℝ` with the enlargement-stable metric bornology, `Γ = ℕ`, and the
nontrivial $D$-admissible ideal `Order.Ideal.cofinal ℕ`: for `u = zeroConst` (`{0} ↦ 0`) and the
constant sequence `fun _ : ℕ ↦ zeroTenZeroConst` (`{0, 10} ↦ 0`), `u` is uniformly continuous
relative to the metric bornology, `IsSupSupIdealLim` holds, and `Bornology.IsLowerFilterLim` of the
domains holds (since `{0} ⊆ {0, 10}`), yet `IsIdealLim` fails because `{0, 10}` does not upper
bornologically converge to `{0}`. -/
theorem erratum_3_thm_3_7_counterexample :
    Bornology.IsEnlargementStable ℝ (inferInstance : Bornology ℝ) ∧
      (Order.Ideal.cofinal ℕ).IsNontrivial ∧
      (Order.Ideal.cofinal ℕ).IsDAdmissible ∧
      Bornology.IsUniformContinuousRel (inferInstance : Bornology ℝ)
        zeroConst.domain zeroConst.toFun ∧
      IsSupSupIdealLim (inferInstance : Bornology ℝ) (Order.Ideal.cofinal ℕ)
        (fun _ : ℕ ↦ zeroTenZeroConst) zeroConst ∧
      Bornology.IsLowerFilterLim (inferInstance : Bornology ℝ)
        (Order.Ideal.cofinal ℕ).toFilter (fun _ : ℕ ↦ zeroTenZeroConst.domain) zeroConst.domain ∧
      ¬ IsIdealLim (inferInstance : Bornology ℝ) (Order.Ideal.cofinal ℕ)
        (fun _ : ℕ ↦ zeroTenZeroConst) zeroConst := by
  refine ⟨Bornology.isEnlargementStable_metric ℝ, Order.Ideal.isNontrivial_cofinal,
    Order.Ideal.isDAdmissible_cofinal, uniformContinuous_const.isUniformContinuousRel, ?_, ?_, ?_⟩
  · rw [isSupSupIdealLim_iff]
    intro B _ ε hε
    refine ⟨20, by norm_num, Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ ?_⟩
    have hzero :
        ⨆ (z : zeroTenZeroConst.domain) (_ : (z : ℝ) ∈ B),
          ⨆ (x : zeroConst.domain) (_ : (x : ℝ) ∈ Metric.ball (z : ℝ) 20),
            edist (zeroConst.toFun x) (zeroTenZeroConst.toFun z) ≤ 0 :=
      iSup₂_le fun z _ ↦ iSup₂_le fun x _ ↦ by
        rw [toFun_zeroConst, toFun_zeroTenZeroConst, edist_self]
    exact hzero.trans_lt (ENNReal.ofReal_pos.mpr hε)
  · rw [Bornology.isLowerFilterLim_iff]
    intro B _ ε hε
    refine Filter.mem_of_superset Filter.univ_mem fun _ _ x hx ↦ ?_
    have hx0 : x = 0 := by
      have hxD : x ∈ zeroConst.domain := hx.1
      rwa [domain_zeroConst, Set.mem_singleton_iff] at hxD
    refine Metric.self_subset_thickening hε _ ?_
    rw [domain_zeroTenZeroConst, hx0]
    exact Set.mem_insert 0 {10}
  · intro hlim
    have hdom := isUpperFilterLim_cofinal_iff_eventually_atTop.mp
      (prop_3_1_upper hlim.isUpperIdealLim) {10} Bornology.isBounded_singleton 1 one_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
    have hmem : (10 : ℝ) ∈ Metric.thickening 1 zeroConst.domain := by
      refine hN N le_rfl ⟨?_, Set.mem_singleton 10⟩
      rw [domain_zeroTenZeroConst]
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton 10)
    rw [domain_zeroConst, Metric.thickening_singleton, Metric.mem_ball, Real.dist_eq] at hmem
    norm_num at hmem

/-- Negation of the literal two-sided equivalence when upper bornological domain convergence is
omitted from the domain condition. -/
theorem erratum_3_literal_thm_3_7_false :
    ¬ (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (b : Bornology X),
        Bornology.IsEnlargementStable X b →
        ∀ (Γ : Type) [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
          (I : Order.Ideal (Set Γ)), I.IsNontrivial → I.IsDAdmissible →
          ∀ (u_net : Γ → PartialMap X Y) (u : PartialMap X Y),
            Bornology.IsUniformContinuousRel b u.domain u.toFun →
            (IsIdealLim b I u_net u ↔
              IsSupSupIdealLim b I u_net u ∧
                Bornology.IsLowerFilterLim b I.toFilter
                  (fun γ ↦ (u_net γ).domain) u.domain)) := by
  intro hall
  obtain ⟨henl, hnt, hda, huc, hsup, hlow, hnot_lim⟩ := erratum_3_thm_3_7_counterexample
  exact hnot_lim ((hall ℝ ℝ (inferInstance : Bornology ℝ) henl ℕ (Order.Ideal.cofinal ℕ)
    hnt hda (fun _ ↦ zeroTenZeroConst) zeroConst huc).mpr ⟨hsup, hlow⟩)

end Erratum3

/-! ### Joint consistency witnesses on non-constant continuous partial maps -/

section Benchmarks

/-- Every shifted identity map `unitIntervalShiftSeq n` (`x ↦ x + 1 / (n + 1)` on `[0, 1]`) is a
continuous partial map. -/
theorem isContinuous_unitIntervalShiftSeq (n : ℕ) : (unitIntervalShiftSeq n).IsContinuous := by
  rw [isContinuous_iff]
  have hfun : (unitIntervalShiftSeq n).toFun =
      fun x : (unitIntervalShiftSeq n).domain ↦ (x : ℝ) + 1 / ((n : ℝ) + 1) := by
    funext x
    exact toFun_unitIntervalShiftSeq n x
  rw [hfun]
  exact continuous_subtype_val.add continuous_const

/-- The identity partial map `unitIntervalId` on `[0, 1] ⊆ ℝ` is strongly uniformly continuous
relative to the metric bornology on `ℝ`. -/
theorem isStrongUniformContinuousRel_unitIntervalId :
    Bornology.IsStrongUniformContinuousRel (inferInstance : Bornology ℝ)
      unitIntervalId.domain unitIntervalId.toFun :=
  uniformContinuous_subtype_val.isStrongUniformContinuousRel

/-- The identity partial map `unitIntervalId` on `[0, 1] ⊆ ℝ` is uniformly continuous relative to
the metric bornology on `ℝ`. -/
theorem isUniformContinuousRel_unitIntervalId :
    Bornology.IsUniformContinuousRel (inferInstance : Bornology ℝ)
      unitIntervalId.domain unitIntervalId.toFun :=
  isStrongUniformContinuousRel_unitIntervalId.isUniformContinuousRel

/-- Positive-subset pointwise `I`-convergence witness: `unitIntervalShiftSeq` converges pointwise on
every `I`-positive subset to `unitIntervalId` along `Order.Ideal.evenExtensionIdeal`. -/
theorem isPointwisePosIdealLim_unitIntervalShiftSeq_evenExtension :
    IsPointwisePosIdealLim Order.Ideal.evenExtensionIdeal
      unitIntervalShiftSeq unitIntervalId :=
  prop_3_5_repaired isContinuous_unitIntervalId
    isIdealLim_unitIntervalShiftSeq_evenExtension.isUpperIdealLim

/-- Cofinal-and-`I`-positive pointwise `I`-convergence witness for `unitIntervalShiftSeq` and
`unitIntervalId` along `Order.Ideal.evenExtensionIdeal`. -/
theorem isPointwiseCofinalPosIdealLim_unitIntervalShiftSeq_evenExtension :
    IsPointwiseCofinalPosIdealLim Order.Ideal.evenExtensionIdeal
      unitIntervalShiftSeq unitIntervalId :=
  prop_3_5_cofinal_pos isContinuous_unitIntervalId
    isIdealLim_unitIntervalShiftSeq_evenExtension.isUpperIdealLim

/-- Sup-sup metric criterion witness: `unitIntervalShiftSeq` satisfies `IsSupSupIdealLim` to
`unitIntervalId` relative to the metric bornology on `ℝ` along `Order.Ideal.evenExtensionIdeal`,
deduced via `thm_3_6_repaired`. -/
theorem isSupSupIdealLim_unitIntervalShiftSeq_evenExtension :
    IsSupSupIdealLim (inferInstance : Bornology ℝ) Order.Ideal.evenExtensionIdeal
      unitIntervalShiftSeq unitIntervalId :=
  ((thm_3_6_repaired isStrongUniformContinuousRel_unitIntervalId).mp
    isIdealLim_unitIntervalShiftSeq_evenExtension.isUpperIdealLim).2

/-- Joint consistency witness on `𝒞[ℝ, ℝ]` with the nontrivial $D$-admissible ideal
`Order.Ideal.evenExtensionIdeal` (strictly coarser than `Order.Ideal.cofinal ℕ`): the non-constant
continuous partial map `unitIntervalId` and the shifted sequence `unitIntervalShiftSeq` jointly
satisfy enlargement stability, strong and relative uniform continuity, two-sided bornological
`I`-convergence reconstructed via `thm_3_7_repaired`, `I`-positive pointwise convergence, and the
sup-sup metric criterion. -/
theorem joint_satisfiability_unitIntervalShiftSeq_evenExtension :
    Order.Ideal.evenExtensionIdeal.IsNontrivial ∧
      Order.Ideal.evenExtensionIdeal.IsDAdmissible ∧
      Order.Ideal.cofinal ℕ < Order.Ideal.evenExtensionIdeal ∧
      (∀ n : ℕ, (unitIntervalShiftSeq n).IsContinuous) ∧
      unitIntervalId.IsContinuous ∧
      (∃ x y : unitIntervalId.domain, unitIntervalId.toFun x ≠ unitIntervalId.toFun y) ∧
      IsPointwisePosIdealLim Order.Ideal.evenExtensionIdeal
        unitIntervalShiftSeq unitIntervalId ∧
      IsSupSupIdealLim (inferInstance : Bornology ℝ) Order.Ideal.evenExtensionIdeal
        unitIntervalShiftSeq unitIntervalId ∧
      IsIdealLim (inferInstance : Bornology ℝ) Order.Ideal.evenExtensionIdeal
        unitIntervalShiftSeq unitIntervalId := by
  refine ⟨Order.Ideal.isNontrivial_evenExtensionIdeal,
    Order.Ideal.isDAdmissible_evenExtensionIdeal,
    Order.Ideal.cofinal_lt_evenExtensionIdeal,
    isContinuous_unitIntervalShiftSeq,
    isContinuous_unitIntervalId,
    ⟨⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, by norm_num⟩,
    isPointwisePosIdealLim_unitIntervalShiftSeq_evenExtension,
    isSupSupIdealLim_unitIntervalShiftSeq_evenExtension,
    (thm_3_7_repaired (Bornology.isEnlargementStable_metric ℝ)
      isUniformContinuousRel_unitIntervalId).mpr
      ⟨isSupSupIdealLim_unitIntervalShiftSeq_evenExtension,
        isFilterLim_domain_unitIntervalShiftSeq_evenExtension⟩⟩

end Benchmarks

end Papers.arxiv_1611_05166.PartialMap
