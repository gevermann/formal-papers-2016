module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Tien-Son Pham, Nguyen Van
   Tuyen, "On the existence of Pareto solutions for polynomial vector optimization problems",
   arXiv:1611.07108, https://arxiv.org/abs/1611.07108, DOI:
   https://doi.org/10.1007/s10107-018-1271-7. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_07108.KhovanskiiPalaisSmale
public import Papers.arxiv_1611_07108.PalaisSmaleProperness

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Existence of Pareto Solutions and Frank–Wolfe Type Theorems

Formalizes the Section 4 Pareto existence theory, boundedness and `(RSPS)` comparisons, affine
vector optimization results, and the toric Frank–Wolfe type theorem under standard Lean axioms
for Do Sang Kim, Tien-Son Pham, and Nguyen Van Tuyen, *On the existence of Pareto solutions for
polynomial vector optimization problems* (`arXiv:1611.07108`).

## Main declarations

- `Papers.arxiv_1611_07108.exists_paretoSolution_of_nonempty_isCompact_sectionAt`,
  `Papers.arxiv_1611_07108.theorem_4_1`,
  `Papers.arxiv_1611_07108.IsPolynomialMap.isProperMap_tfae`,
  `Papers.arxiv_1611_07108.corollary_4_1`: existence of Pareto solutions from nonempty compact
  image sections, equivalence and existence at a bounded nonempty sublevel, and global equivalence
  and existence when all image sections are bounded.
- `Papers.arxiv_1611_07108.IsBoundedFromBelow`,
  `Papers.arxiv_1611_07108.IsQuasiboundedFromBelow`,
  `Papers.arxiv_1611_07108.isBoundedFromBelow_iff_isQuasiboundedFromBelow`,
  `Papers.arxiv_1611_07108.IsBoundedFromBelow.isBoundedSection_all`,
  `Papers.arxiv_1611_07108.isBoundedFromBelow_iff_forall_isBoundedSection_dim_one`,
  `Papers.arxiv_1611_07108.antidiagLinearMap`: comparison between boundedness from below,
  quasiboundedness from below, and boundedness of all image sections, with the scalar equivalence
  and a two-objective polynomial counterexample.
- `Papers.arxiv_1611_07108.SatisfiesRSPS`,
  `Papers.arxiv_1611_07108.SatisfiesRSPS.palaisSmaleValuesAtInf_eq_empty`,
  `Papers.arxiv_1611_07108.rspsCounterexampleMap`,
  `Papers.arxiv_1611_07108.not_satisfiesRSPS_rspsCounterexampleMap`: the refined subdifferential
  Palais–Smale `(RSPS)` condition, its implication for global Palais–Smale emptiness, and the
  proper quadratic counterexample $f(x_1, x_2) = (x_1^2 + x_2^2, x_1^2 - x_2^2)$ failing `(RSPS)`.
- `Papers.arxiv_1611_07108.affinePolyMap`,
  `Papers.arxiv_1611_07108.rabierNu_affinePolyMap_pos_of_linearIndependent`,
  `Papers.arxiv_1611_07108.corollary_4_2`,
  `Papers.arxiv_1611_07108.not_isBoundedSection_affinePolyMap_of_linearIndependent`,
  `Papers.arxiv_1611_07108.paretoSolutions_affinePolyMap_eq_univ_of_mem_range_isBoundedSection`:
  linear/affine vector optimization maps, uniform positivity of the Rabier function under row
  linear independence, the paper's affine corollary, surjectivity and absence of bounded sections
  on unconstrained $\mathbb{R}^n$ under linear independence, and the unconstrained affine Pareto
  theorem for nonempty bounded sections without linear independence.
- `Papers.arxiv_1611_07108.palaisSmaleValuesAtInf_polyEvalMap_eq_empty_of_convenient_khovanskii`,
  `Papers.arxiv_1611_07108.corollary_4_3_of_mem_range`,
  `Papers.arxiv_1611_07108.corollary_4_3_dim_one`,
  `Papers.arxiv_1611_07108.frankWolfeCounterexampleSys`,
  `Papers.arxiv_1611_07108.corollary_4_3_empty_section_counterexample`,
  `Papers.arxiv_1611_07108.intendedFrankWolfeSys`,
  `Papers.arxiv_1611_07108.intendedDomain_frankWolfe_witness`: Frank–Wolfe type Pareto existence
  for convenient, Khovanskii non-degenerate polynomial maps, unconditional scalar specialization,
  the empty-section counterexample for $m = 2$, and a non-degenerate vector polynomial witness.

## Source correspondence

Corresponds to `MAPR-D-17-00181_R2.tex`, Section 4:
- Theorem 4.1 (`\label{Theorem41}`, lines 601–618) and Corollary 4.1 (`\label{Corollary41}`,
  lines 621–632).
- Remark 4.1 (lines 634–660): boundedness from below vs. quasiboundedness from below vs. bounded
  sections, and the `(RSPS)` comparison with $f(x_1, x_2) = (x_1^2 + x_2^2, x_1^2 - x_2^2)$.
- Corollary 4.2 (linear vector optimization, lines 699–710): proved verbatim in `corollary_4_2`;
  note that on unconstrained $\mathbb{R}^n$, linear independence of $\{a_1, \ldots, a_m\}$
  ($m \ge 1$) implies $f(\mathbb{R}^n) = \mathbb{R}^m$ so no section is bounded
  (`not_isBoundedSection_affinePolyMap_of_linearIndependent`), while dropping linear independence
  yields `paretoSolutions_affinePolyMap_eq_univ_of_mem_range_isBoundedSection` on nonempty bounded
  sections.
- Corollary 4.3 (Frank–Wolfe type theorem, lines 742–747): `corollary_4_3_of_mem_range`,
  `corollary_4_3_of_nonempty_section`, and `corollary_4_3_dim_one`.

## Formalization notes

In `MAPR-D-17-00181_R2.tex`, lines 742–747 (`arXiv:1611.07108`, Corollary 4.3, Frank–Wolfe type
theorem), the hypothesis states *"If $f(\mathbb{R}^n)$ has a bounded section"* without requiring
$\bar t \in f(\mathbb{R}^n)$ (equivalently, that the bounded section $[f(\mathbb{R}^n)]_{\bar t}$
be nonempty), and the proof invokes Theorem 4.1 directly. Theorem 4.1 explicitly assumes
$\bar t \in f(\mathbb{R}^n)$. When $m = 1$, an empty section $[f(\mathbb{R}^n)]_{\bar t} =
\emptyset$ forces $f$ to be bounded from below by $\bar t$, so $[f(\mathbb{R}^n)]_{f(0)}$ is a
nonempty bounded section and the corollary holds unconditionally (`corollary_4_3_dim_one`). For
$m \ge 2$, however, an empty section $[f(\mathbb{R}^n)]_{\bar t} = \emptyset$ is trivially bounded
($[f(\mathbb{R}^n)]_{\bar t} \subseteq a + \mathbb{R}^m_+$) without preventing unboundedness along
another objective: for $f(x_1, x_2) = ((x_1 - x_2)^2, x_1 + 2 x_2)$ on
$\mathbb{R}^2 \to \mathbb{R}^2$, $f$ is convenient and Khovanskii non-degenerate at infinity and
$[f(\mathbb{R}^2)]_{(-1, 0)} = \emptyset$ is bounded, yet $\mathrm{sol}(\mathrm{VP}) = \emptyset$
(`frankWolfeCounterexampleSys`, `corollary_4_3_empty_section_counterexample`). Requiring
$\bar t \in f(\mathbb{R}^n)$ (or nonemptiness of the bounded section) restores the conclusion for
all $m \ge 1$ (`corollary_4_3_of_mem_range`, `corollary_4_3_of_nonempty_section`).
-/

@[expose] public section

namespace Papers.arxiv_1611_07108

open Filter Function MvPolynomial Set Topology

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma abs_apply_le_norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |v i| ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [norm_nonneg v, abs_nonneg (v i), sq_abs (v i)]

/-! ### 1. Existence of Pareto Solutions from Sublevel and Global Properness -/

section ExistenceTheorems
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- **Compact section scalarization**: for any map $f \colon \mathbb{R}^n \to \mathbb{R}^m$, if
an image section $[f(\mathbb{R}^n)]_{\bar t}$ is nonempty and compact, then $f$ admits at least
one Pareto solution. -/
theorem exists_paretoSolution_of_nonempty_isCompact_sectionAt
    {tbar : EuclideanSpace ℝ (Fin m)}
    (hne : (sectionAt (Set.range f) tbar).Nonempty)
    (hcomp : IsCompact (sectionAt (Set.range f) tbar)) :
    (paretoSolutions f).Nonempty := by
  let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ ∑ i : Fin m, y i
  have hφ : Continuous φ :=
    continuous_finsetSum Finset.univ fun i _ ↦ (coordCLM m i).continuous
  obtain ⟨_, ⟨⟨xStar, rfl⟩, hxStar_le⟩, hmin⟩ := hcomp.exists_isMinOn hne hφ.continuousOn
  refine ⟨xStar, ?_⟩
  rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE]
  refine ⟨subset_closure ⟨xStar, rfl⟩, fun x hle ↦ ?_⟩
  have hfx_mem : f x ∈ sectionAt (Set.range f) tbar :=
    ⟨⟨x, rfl⟩, euclidLE_trans hle hxStar_le⟩
  have hsum_eq : ∑ i : Fin m, f x i = ∑ i : Fin m, f xStar i :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) (hmin hfx_mem)
  ext i
  exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hsum_eq i (Finset.mem_univ i)

/-- If $f$ is a polynomial map, $\bar t \in f(\mathbb{R}^n)$, $[f(\mathbb{R}^n)]_{\bar t}$ is
bounded, and $f$ is proper at sublevel $\bar t$, then $f$ admits a Pareto solution. -/
theorem exists_paretoSolution_of_isProperAtSublevel (hf : IsPolynomialMap f)
    {tbar : EuclideanSpace ℝ (Fin m)} (htbar : tbar ∈ Set.range f)
    (hbdd : IsBoundedSection (Set.range f) tbar) (hprop : IsProperAtSublevel f tbar) :
    (paretoSolutions f).Nonempty :=
  exists_paretoSolution_of_nonempty_isCompact_sectionAt ⟨tbar, htbar, euclidLE_refl tbar⟩
    (hprop.isCompact_sectionAt_range hf.continuous hbdd)

/-- If $f$ is a polynomial map with $m \ge 1$, $\bar t \in f(\mathbb{R}^n)$,
$[f(\mathbb{R}^n)]_{\bar t}$ is bounded, and $f$ is $M$-tame at sublevel $\bar t$
($T_{\infty, \le \bar t}(f) = \emptyset$), then $f$ admits a Pareto solution. -/
theorem exists_paretoSolution_of_tangencySublevel_eq_empty (hf : IsPolynomialMap f) (hm : 1 ≤ m)
    {tbar : EuclideanSpace ℝ (Fin m)} (htbar : tbar ∈ Set.range f)
    (hbdd : IsBoundedSection (Set.range f) tbar)
    (htan : tangencySublevel f (toWithTopVec tbar) = ∅) :
    (paretoSolutions f).Nonempty :=
  exists_paretoSolution_of_isProperAtSublevel hf htbar hbdd
    (((hf.isProperAtSublevel_tfae hm hbdd).out 4 1).mp htan)

/-- If $f$ is a polynomial map with $m \ge 1$, $\bar t \in f(\mathbb{R}^n)$,
$[f(\mathbb{R}^n)]_{\bar t}$ is bounded, and $f$ satisfies the weak Palais–Smale condition at
sublevel $\bar t$ ($K_{\infty, \le \bar t}(f) = \emptyset$), then $f$ admits a Pareto solution. -/
theorem exists_paretoSolution_of_weakPalaisSmaleSublevel_eq_empty (hf : IsPolynomialMap f)
    (hm : 1 ≤ m) {tbar : EuclideanSpace ℝ (Fin m)} (htbar : tbar ∈ Set.range f)
    (hbdd : IsBoundedSection (Set.range f) tbar)
    (hwps : weakPalaisSmaleSublevel f (toWithTopVec tbar) = ∅) :
    (paretoSolutions f).Nonempty :=
  exists_paretoSolution_of_isProperAtSublevel hf htbar hbdd
    (((hf.isProperAtSublevel_tfae hm hbdd).out 3 1).mp hwps)

/-- If $f$ is a polynomial map with $m \ge 1$, $\bar t \in f(\mathbb{R}^n)$,
$[f(\mathbb{R}^n)]_{\bar t}$ is bounded, and $f$ satisfies the Palais–Smale condition at sublevel
$\bar t$ ($\widetilde{K}_{\infty, \le \bar t}(f) = \emptyset$), then $f$ admits a Pareto solution.
-/
theorem exists_paretoSolution_of_palaisSmaleSublevel_eq_empty (hf : IsPolynomialMap f)
    (hm : 1 ≤ m) {tbar : EuclideanSpace ℝ (Fin m)} (htbar : tbar ∈ Set.range f)
    (hbdd : IsBoundedSection (Set.range f) tbar)
    (hps : palaisSmaleSublevel f (toWithTopVec tbar) = ∅) :
    (paretoSolutions f).Nonempty :=
  exists_paretoSolution_of_isProperAtSublevel hf htbar hbdd
    (((hf.isProperAtSublevel_tfae hm hbdd).out 2 1).mp hps)

/-- **Sublevel Pareto existence theorem**: for any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$ ($m \ge 1$) and any $\bar t \in f(\mathbb{R}^n)$ whose
section $[f(\mathbb{R}^n)]_{\bar t}$ is bounded, sublevel properness, the Palais–Smale condition,
the weak Palais–Smale condition, and $M$-tameness at sublevel $\bar t$ are equivalent, and any one
of them implies that $f$ admits a Pareto solution. -/
theorem theorem_4_1 (hf : IsPolynomialMap f) (hm : 1 ≤ m) {tbar : EuclideanSpace ℝ (Fin m)}
    (htbar : tbar ∈ Set.range f) (hbdd : IsBoundedSection (Set.range f) tbar) :
    [IsProperAtSublevel f tbar, palaisSmaleSublevel f (toWithTopVec tbar) = ∅,
     weakPalaisSmaleSublevel f (toWithTopVec tbar) = ∅,
     tangencySublevel f (toWithTopVec tbar) = ∅].TFAE ∧
    ((IsProperAtSublevel f tbar ∨ palaisSmaleSublevel f (toWithTopVec tbar) = ∅ ∨
      weakPalaisSmaleSublevel f (toWithTopVec tbar) = ∅ ∨
      tangencySublevel f (toWithTopVec tbar) = ∅) →
      (paretoSolutions f).Nonempty) := by
  refine ⟨hf.isProperAtSublevel_tfae hm hbdd, ?_⟩
  rintro (h1 | h2 | h3 | h4)
  · exact exists_paretoSolution_of_isProperAtSublevel hf htbar hbdd h1
  · exact exists_paretoSolution_of_palaisSmaleSublevel_eq_empty hf hm htbar hbdd h2
  · exact exists_paretoSolution_of_weakPalaisSmaleSublevel_eq_empty hf hm htbar hbdd h3
  · exact exists_paretoSolution_of_tangencySublevel_eq_empty hf hm htbar hbdd h4

private lemma isProperMap_palaisSmaleValuesAtInf_eq_empty (hprop : IsProperMap f) :
    palaisSmaleValuesAtInf f = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨x, hx_norm, hx_f, -⟩ := mem_palaisSmaleValuesAtInf_iff.mp ht
  let A : Set (EuclideanSpace ℝ (Fin m)) := insert t (Set.range fun k ↦ f (x k))
  have hcomp : IsCompact (f ⁻¹' A) :=
    isProperMap_iff_forall_isCompact_preimage.mp hprop A hx_f.isCompact_insert_range
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hcomp.isBounded
  obtain ⟨k, hk⟩ := (hx_norm.eventually (eventually_gt_atTop R)).exists
  have hle : dist (x k) 0 ≤ R := hR (Or.inr ⟨k, rfl⟩)
  rw [dist_zero_right] at hle
  linarith

/-- **Global equivalence under bounded sections**: for any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$ ($m \ge 1$) such that $[f(\mathbb{R}^n)]_t$ is bounded
for every $t \in \mathbb{R}^m$, global properness, the Palais–Smale condition
$\widetilde{K}_\infty(f) = \emptyset$, the weak Palais–Smale condition $K_\infty(f) = \emptyset$,
and $M$-tameness $T_\infty(f) = \emptyset$ are mutually equivalent. -/
theorem IsPolynomialMap.isProperMap_tfae (hf : IsPolynomialMap f) (hm : 1 ≤ m)
    (hbdd_all : ∀ t : EuclideanSpace ℝ (Fin m), IsBoundedSection (Set.range f) t) :
    [IsProperMap f, palaisSmaleValuesAtInf f = ∅, weakPalaisSmaleValuesAtInf f = ∅,
     tangencyValuesAtInf f = ∅].TFAE := by
  tfae_have 1 → 2 := fun h ↦ isProperMap_palaisSmaleValuesAtInf_eq_empty h
  tfae_have 2 → 3 := fun h ↦
    eq_empty_of_subset (weakPalaisSmaleSublevel_subset_palaisSmaleSublevel f ⊤) h
  tfae_have 3 → 4 := fun h ↦ by
    rw [← tangencySublevel_top_eq]
    exact eq_empty_of_subset (hf.tangencySublevel_subset_weakPalaisSmaleSublevel hm ⊤) h
  tfae_have 4 → 1 := by
    intro htan tbar
    have hsub : tangencySublevel f (toWithTopVec tbar) = ∅ := by
      refine eq_empty_of_subset (tangencySublevel_subset_sectionAtTop f (toWithTopVec tbar)) ?_
      rw [sectionAtTop_def, htan, empty_inter]
    exact ((hf.isProperAtSublevel_tfae hm (hbdd_all tbar)).out 4 1).mp hsub
  tfae_finish

/-- If $f$ is a proper polynomial map whose image sections $[f(\mathbb{R}^n)]_t$ are bounded for
all $t \in \mathbb{R}^m$, then $f$ admits a Pareto solution. -/
theorem exists_paretoSolution_of_isProperMap (hf : IsPolynomialMap f)
    (hbdd_all : ∀ t : EuclideanSpace ℝ (Fin m), IsBoundedSection (Set.range f) t)
    (hprop : IsProperMap f) :
    (paretoSolutions f).Nonempty :=
  exists_paretoSolution_of_isProperAtSublevel hf ⟨0, rfl⟩ (hbdd_all (f 0)) (hprop (f 0))

/-- If $f$ is a polynomial map with $m \ge 1$, every section $[f(\mathbb{R}^n)]_t$ is bounded, and
$\widetilde{K}_\infty(f) = \emptyset$, then $f$ admits a Pareto solution. -/
theorem exists_paretoSolution_of_palaisSmaleValuesAtInf_eq_empty (hf : IsPolynomialMap f)
    (hm : 1 ≤ m) (hbdd_all : ∀ t : EuclideanSpace ℝ (Fin m), IsBoundedSection (Set.range f) t)
    (hps : palaisSmaleValuesAtInf f = ∅) :
    (paretoSolutions f).Nonempty :=
  exists_paretoSolution_of_isProperMap hf hbdd_all
    (((hf.isProperMap_tfae hm hbdd_all).out 2 1).mp hps)

/-- If $f$ is a polynomial map with $m \ge 1$, every section $[f(\mathbb{R}^n)]_t$ is bounded, and
$K_\infty(f) = \emptyset$, then $f$ admits a Pareto solution. -/
theorem exists_paretoSolution_of_weakPalaisSmaleValuesAtInf_eq_empty (hf : IsPolynomialMap f)
    (hm : 1 ≤ m) (hbdd_all : ∀ t : EuclideanSpace ℝ (Fin m), IsBoundedSection (Set.range f) t)
    (hwps : weakPalaisSmaleValuesAtInf f = ∅) :
    (paretoSolutions f).Nonempty :=
  exists_paretoSolution_of_isProperMap hf hbdd_all
    (((hf.isProperMap_tfae hm hbdd_all).out 3 1).mp hwps)

/-- If $f$ is a polynomial map with $m \ge 1$, every section $[f(\mathbb{R}^n)]_t$ is bounded, and
$T_\infty(f) = \emptyset$, then $f$ admits a Pareto solution. -/
theorem exists_paretoSolution_of_tangencyValuesAtInf_eq_empty (hf : IsPolynomialMap f)
    (hm : 1 ≤ m) (hbdd_all : ∀ t : EuclideanSpace ℝ (Fin m), IsBoundedSection (Set.range f) t)
    (htan : tangencyValuesAtInf f = ∅) :
    (paretoSolutions f).Nonempty :=
  exists_paretoSolution_of_isProperMap hf hbdd_all
    (((hf.isProperMap_tfae hm hbdd_all).out 4 1).mp htan)

/-- **Global Pareto existence corollary**: for any polynomial map
$f \colon \mathbb{R}^n \to \mathbb{R}^m$ ($m \ge 1$) such that $[f(\mathbb{R}^n)]_t$ is bounded
for all $t \in \mathbb{R}^m$, global properness, $\widetilde{K}_\infty(f) = \emptyset$,
$K_\infty(f) = \emptyset$, and $T_\infty(f) = \emptyset$ are equivalent, and any one of them
implies that $f$ admits a Pareto solution. -/
theorem corollary_4_1 (hf : IsPolynomialMap f) (hm : 1 ≤ m)
    (hbdd_all : ∀ t : EuclideanSpace ℝ (Fin m), IsBoundedSection (Set.range f) t) :
    [IsProperMap f, palaisSmaleValuesAtInf f = ∅, weakPalaisSmaleValuesAtInf f = ∅,
     tangencyValuesAtInf f = ∅].TFAE ∧
    ((IsProperMap f ∨ palaisSmaleValuesAtInf f = ∅ ∨ weakPalaisSmaleValuesAtInf f = ∅ ∨
      tangencyValuesAtInf f = ∅) →
      (paretoSolutions f).Nonempty) := by
  refine ⟨hf.isProperMap_tfae hm hbdd_all, ?_⟩
  rintro (h1 | h2 | h3 | h4)
  · exact exists_paretoSolution_of_isProperMap hf hbdd_all h1
  · exact exists_paretoSolution_of_palaisSmaleValuesAtInf_eq_empty hf hm hbdd_all h2
  · exact exists_paretoSolution_of_weakPalaisSmaleValuesAtInf_eq_empty hf hm hbdd_all h3
  · exact exists_paretoSolution_of_tangencyValuesAtInf_eq_empty hf hm hbdd_all h4

end ExistenceTheorems

/-! ### 2. Boundedness from Below, Quasiboundedness, and the `(RSPS)` Condition -/

section BoundedBelowAndRSPS
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- A map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is **bounded from below** if
$f(\mathbb{R}^n) \subseteq a + \mathbb{R}^m_+$ for some $a \in \mathbb{R}^m$. -/
def IsBoundedFromBelow (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ a : EuclideanSpace ℝ (Fin m), Set.range f ⊆ {t | ∃ v ∈ nonnegOrthant m, t = a + v}

theorem isBoundedFromBelow_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsBoundedFromBelow f =
      (∃ a : EuclideanSpace ℝ (Fin m), Set.range f ⊆ {t | ∃ v ∈ nonnegOrthant m, t = a + v}) :=
  rfl

/-- Coordinatewise characterization of `IsBoundedFromBelow`. -/
theorem isBoundedFromBelow_iff_euclidLE :
    IsBoundedFromBelow f ↔ ∃ a : EuclideanSpace ℝ (Fin m), ∀ x, euclidLE a (f x) := by
  rw [isBoundedFromBelow_def]
  refine exists_congr fun a ↦ ⟨fun h x ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨v, hv, hfx⟩ := h ⟨x, rfl⟩
    exact fun i ↦ by rw [hfx]; exact le_add_of_nonneg_right (hv i)
  · rintro ⟨x, rfl⟩
    exact ⟨f x - a, euclidLE_iff_sub_mem_nonnegOrthant.mp (h x), (add_sub_cancel a (f x)).symm⟩

/-- A map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is **quasibounded from below** if
$f(\mathbb{R}^n) \subseteq A + \mathbb{R}^m_+$ for some bounded set $A \subseteq \mathbb{R}^m$. -/
def IsQuasiboundedFromBelow (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ A : Set (EuclideanSpace ℝ (Fin m)), Bornology.IsBounded A ∧
    Set.range f ⊆ {t | ∃ a ∈ A, ∃ v ∈ nonnegOrthant m, t = a + v}

theorem isQuasiboundedFromBelow_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsQuasiboundedFromBelow f =
      (∃ A : Set (EuclideanSpace ℝ (Fin m)), Bornology.IsBounded A ∧
        Set.range f ⊆ {t | ∃ a ∈ A, ∃ v ∈ nonnegOrthant m, t = a + v}) := rfl

/-- Coordinatewise characterization of `IsQuasiboundedFromBelow`. -/
theorem isQuasiboundedFromBelow_iff_euclidLE :
    IsQuasiboundedFromBelow f ↔
      ∃ A : Set (EuclideanSpace ℝ (Fin m)), Bornology.IsBounded A ∧
        ∀ x, ∃ a ∈ A, euclidLE a (f x) := by
  rw [isQuasiboundedFromBelow_def]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨a, ha, v, hv, hfx⟩ := h ⟨x, rfl⟩
    exact ⟨a, ha, fun i ↦ by rw [hfx]; exact le_add_of_nonneg_right (hv i)⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha, hle⟩ := h x
    exact ⟨a, ha, f x - a, euclidLE_iff_sub_mem_nonnegOrthant.mp hle,
      (add_sub_cancel a (f x)).symm⟩

/-- A map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is bounded from below if and only if it is
quasibounded from below. -/
theorem isBoundedFromBelow_iff_isQuasiboundedFromBelow :
    IsBoundedFromBelow f ↔ IsQuasiboundedFromBelow f := by
  rw [isBoundedFromBelow_iff_euclidLE, isQuasiboundedFromBelow_iff_euclidLE]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨{a}, Bornology.isBounded_singleton, fun x ↦ ⟨a, rfl, ha x⟩⟩, ?_⟩
  rintro ⟨A, hAbdd, hA⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hAbdd
  refine ⟨WithLp.toLp 2 (fun _ ↦ -max R 0), fun x i ↦ ?_⟩
  obtain ⟨a, haA, hle⟩ := hA x
  have hd : dist a 0 ≤ R := hR haA
  rw [dist_zero_right] at hd
  change -max R 0 ≤ f x i
  linarith [hle i, abs_apply_le_norm a i, neg_abs_le (a i), le_max_left R 0]

/-- If $f$ is bounded from below, then every image section $[f(\mathbb{R}^n)]_t$ is bounded. -/
theorem IsBoundedFromBelow.isBoundedSection_all (h : IsBoundedFromBelow f)
    (t : EuclideanSpace ℝ (Fin m)) : IsBoundedSection (Set.range f) t := by
  obtain ⟨a, ha⟩ := isBoundedFromBelow_iff_euclidLE.mp h
  exact isBoundedSection_iff_euclidLE.mpr ⟨a, by rintro _ ⟨⟨x, rfl⟩, _⟩; exact ha x⟩

/-- In the scalar case $m = 1$, $f \colon \mathbb{R}^n \to \mathbb{R}^1$ is bounded from below if
and only if $[f(\mathbb{R}^n)]_t$ is bounded for every $t \in \mathbb{R}^1$. -/
theorem isBoundedFromBelow_iff_forall_isBoundedSection_dim_one
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1)} :
    IsBoundedFromBelow f ↔ ∀ t : EuclideanSpace ℝ (Fin 1), IsBoundedSection (Set.range f) t := by
  refine ⟨fun h ↦ h.isBoundedSection_all, fun hall ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := isBoundedSection_iff_euclidLE.mp (hall (f 0))
  rw [isBoundedFromBelow_iff_euclidLE]
  refine ⟨WithLp.toLp 2 ![min (a₀ 0) (f 0 0)], fun x i ↦ ?_⟩
  fin_cases i
  change min (a₀ 0) (f 0 0) ≤ f x 0
  by_cases hle : f x 0 ≤ f 0 0
  · have hmem : f x ∈ sectionAt (Set.range f) (f 0) :=
      ⟨⟨x, rfl⟩, fun j ↦ by fin_cases j; exact hle⟩
    exact (min_le_left _ _).trans (ha₀ (f x) hmem 0)
  · exact (min_le_right _ _).trans (le_of_not_ge hle)

/-- The linear polynomial map $f \colon \mathbb{R}^1 \to \mathbb{R}^2$, $x_1 \mapsto (x_1, -x_1)$,
whose image sections are all bounded even though $f$ is not bounded from below. -/
noncomputable def antidiagLinearMap (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, -x 0]

theorem antidiagLinearMap_def (x : EuclideanSpace ℝ (Fin 1)) :
    antidiagLinearMap x = WithLp.toLp 2 ![x 0, -x 0] := rfl

@[simp, grind =] theorem antidiagLinearMap_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    antidiagLinearMap x 0 = x 0 := rfl

@[simp, grind =] theorem antidiagLinearMap_apply_one (x : EuclideanSpace ℝ (Fin 1)) :
    antidiagLinearMap x 1 = -x 0 := rfl

/-- `antidiagLinearMap` is a polynomial map $\mathbb{R}^1 \to \mathbb{R}^2$. -/
theorem isPolynomialMap_antidiagLinearMap : IsPolynomialMap antidiagLinearMap :=
  ⟨![X 0, -X 0], fun x i ↦ by fin_cases i <;> simp⟩

/-- Every image section of `antidiagLinearMap` is bounded. -/
theorem isBoundedSection_antidiagLinearMap (t : EuclideanSpace ℝ (Fin 2)) :
    IsBoundedSection (Set.range antidiagLinearMap) t := by
  rw [isBoundedSection_iff_euclidLE]
  refine ⟨WithLp.toLp 2 ![-t 1, -t 0], ?_⟩
  rintro _ ⟨⟨x, rfl⟩, hle⟩ i
  have h0 : x 0 ≤ t 0 := hle 0
  have h1 : -x 0 ≤ t 1 := hle 1
  fin_cases i
  · change -t 1 ≤ x 0; linarith
  · change -t 0 ≤ -x 0; linarith

/-- `antidiagLinearMap` is not bounded from below. -/
theorem not_isBoundedFromBelow_antidiagLinearMap : ¬ IsBoundedFromBelow antidiagLinearMap := by
  intro h
  obtain ⟨a, ha⟩ := isBoundedFromBelow_iff_euclidLE.mp h
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 - a 1]
  have hle : a 1 ≤ antidiagLinearMap x 1 := ha x 1
  have hval : antidiagLinearMap x 1 = a 1 - 1 := by simp [x]
  linarith

/-- For $m = 2$, there exists a polynomial map $f \colon \mathbb{R}^1 \to \mathbb{R}^2$ whose image
sections $[f(\mathbb{R}^1)]_t$ are bounded for all $t \in \mathbb{R}^2$, yet $f$ is not bounded
from below. -/
theorem exists_forall_isBoundedSection_and_not_isBoundedFromBelow :
    ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2),
      IsPolynomialMap f ∧ (∀ t, IsBoundedSection (Set.range f) t) ∧ ¬ IsBoundedFromBelow f :=
  ⟨antidiagLinearMap, isPolynomialMap_antidiagLinearMap, isBoundedSection_antidiagLinearMap,
    not_isBoundedFromBelow_antidiagLinearMap⟩

/-- A map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ satisfies the **refined subdifferential
Palais–Smale `(RSPS)` condition** if every sequence $x^k \in \mathbb{R}^n$ with
$\nu_f(x^k) \to 0$ and $\{f(x^k)\} \subseteq A + \mathbb{R}^m_+$ for some bounded set
$A \subseteq \mathbb{R}^m$ admits a convergent subsequence. -/
def SatisfiesRSPS (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin m))),
    Bornology.IsBounded A →
    Tendsto (fun k ↦ rabierNu f (x k)) atTop (𝓝 0) →
    (∀ k, ∃ a ∈ A, euclidLE a (f (x k))) →
    ∃ (xStar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar)

theorem satisfiesRSPS_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    SatisfiesRSPS f =
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin m))),
        Bornology.IsBounded A →
        Tendsto (fun k ↦ rabierNu f (x k)) atTop (𝓝 0) →
        (∀ k, ∃ a ∈ A, euclidLE a (f (x k))) →
        ∃ (xStar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar)) := rfl

/-- Equivalent Minkowski-sum set-inclusion formulation $\{f(x^k)\} \subseteq A + \mathbb{R}^m_+$ of
`SatisfiesRSPS`. -/
theorem satisfiesRSPS_iff_range_subset :
    SatisfiesRSPS f ↔
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin m))),
        Bornology.IsBounded A →
        Tendsto (fun k ↦ rabierNu f (x k)) atTop (𝓝 0) →
        Set.range (fun k ↦ f (x k)) ⊆ {t | ∃ a ∈ A, ∃ v ∈ nonnegOrthant m, t = a + v} →
        ∃ (xStar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar) := by
  rw [satisfiesRSPS_def]
  refine forall_congr' fun x ↦ forall_congr' fun A ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_left ⟨?_, fun hsub k ↦ ?_⟩
  · intro h _ ⟨k, hk⟩
    rw [← hk]
    obtain ⟨a, ha, hle⟩ := h k
    exact ⟨a, ha, f (x k) - a, euclidLE_iff_sub_mem_nonnegOrthant.mp hle,
      (add_sub_cancel a (f (x k))).symm⟩
  · obtain ⟨a, ha, v, hv, hfx⟩ := hsub ⟨k, rfl⟩
    dsimp at hfx
    exact ⟨a, ha, fun i ↦ by rw [hfx]; exact le_add_of_nonneg_right (hv i)⟩

/-- Every map satisfying `(RSPS)` satisfies the global Palais–Smale condition
$\widetilde{K}_\infty(f) = \emptyset$. -/
theorem SatisfiesRSPS.palaisSmaleValuesAtInf_eq_empty (hrsps : SatisfiesRSPS f) :
    palaisSmaleValuesAtInf f = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨x, hx_norm, hx_f, hx_nu⟩ := mem_palaisSmaleValuesAtInf_iff.mp ht
  let A : Set (EuclideanSpace ℝ (Fin m)) := Set.range fun k ↦ f (x k)
  have hA_bdd : Bornology.IsBounded A :=
    hx_f.isCompact_insert_range.isBounded.subset (Set.subset_insert _ _)
  obtain ⟨xStar, φ, hφ, hx_conv⟩ :=
    hrsps x A hA_bdd hx_nu fun k ↦ ⟨f (x k), ⟨k, rfl⟩, euclidLE_refl _⟩
  exact not_tendsto_atTop_of_tendsto_nhds hx_conv.norm (hx_norm.comp hφ.tendsto_atTop)

/-- The polynomial map $f \colon \mathbb{R}^2 \to \mathbb{R}^2$,
$f(x_1, x_2) = (x_1^2 + x_2^2, x_1^2 - x_2^2)$, which is proper (hence satisfies the Palais–Smale
condition) yet fails `(RSPS)`. -/
noncomputable def rspsCounterexampleMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2, x 0 ^ 2 - x 1 ^ 2]

theorem rspsCounterexampleMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    rspsCounterexampleMap x = WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2, x 0 ^ 2 - x 1 ^ 2] := rfl

@[simp, grind =] theorem rspsCounterexampleMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rspsCounterexampleMap x 0 = x 0 ^ 2 + x 1 ^ 2 := rfl

@[simp, grind =] theorem rspsCounterexampleMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    rspsCounterexampleMap x 1 = x 0 ^ 2 - x 1 ^ 2 := rfl

/-- `rspsCounterexampleMap` is a polynomial map $\mathbb{R}^2 \to \mathbb{R}^2$. -/
theorem isPolynomialMap_rspsCounterexampleMap : IsPolynomialMap rspsCounterexampleMap :=
  ⟨![X 0 ^ 2 + X 1 ^ 2, X 0 ^ 2 - X 1 ^ 2], fun x i ↦ by fin_cases i <;> simp⟩

/-- `rspsCounterexampleMap` is a proper map on $\mathbb{R}^2$. -/
theorem isProperMap_rspsCounterexampleMap : IsProperMap rspsCounterexampleMap := by
  rw [isProperMap_iff_forall_isCompact_preimage]
  intro A hA
  refine Metric.isCompact_of_isClosed_isBounded
    (hA.isClosed.preimage isPolynomialMap_rspsCounterexampleMap.continuous) ?_
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hA.isBounded
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨√(max R 0), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hd : dist (rspsCounterexampleMap x) 0 ≤ R := hR hx
  rw [dist_zero_right] at hd
  have hsq : ‖x‖ ^ 2 ≤ max R 0 := by
    have hnorm : ‖x‖ ^ 2 = rspsCounterexampleMap x 0 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    linarith [hnorm, abs_apply_le_norm (rspsCounterexampleMap x) 0,
      le_abs_self (rspsCounterexampleMap x 0), le_max_left R 0]
  exact Real.le_sqrt_of_sq_le hsq

/-- Because `rspsCounterexampleMap` is proper, its global Palais–Smale value set at infinity is
empty. -/
theorem palaisSmaleValuesAtInf_rspsCounterexampleMap :
    palaisSmaleValuesAtInf rspsCounterexampleMap = ∅ :=
  isProperMap_palaisSmaleValuesAtInf_eq_empty isProperMap_rspsCounterexampleMap

private lemma gradient_rspsCounterexampleMap_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ rspsCounterexampleMap y 0) x = WithLp.toLp 2 ![2 * x 0, 2 * x 1] := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ rspsCounterexampleMap y 0) =
      fun y ↦ MvPolynomial.eval y.ofLp (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
    ext y; simp
  rw [heq, gradient_mvPolynomial_eval]; ext j; fin_cases j <;> simp

private lemma gradient_rspsCounterexampleMap_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ rspsCounterexampleMap y 1) x = WithLp.toLp 2 ![2 * x 0, -2 * x 1] := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ rspsCounterexampleMap y 1) =
      fun y ↦ MvPolynomial.eval y.ofLp (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
    ext y; simp
  rw [heq, gradient_mvPolynomial_eval]; ext j; fin_cases j <;> simp

/-- Along the first coordinate axis $(k, 0) \in \mathbb{R}^2$, the Rabier function of
`rspsCounterexampleMap` vanishes identically. -/
theorem rabierNu_rspsCounterexampleMap_axis (k : ℕ) :
    rabierNu rspsCounterexampleMap (WithLp.toLp 2 ![(k : ℝ), 0]) = 0 := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(k : ℝ), 0]
  let lam : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
  have hlam : lam ∈ l1UnitSphere 2 := by
    rw [mem_l1UnitSphere_iff, Fin.sum_univ_two]; norm_num [lam]
  have hcomb : ∑ i : Fin 2, lam i • gradient (fun y ↦ rspsCounterexampleMap y i) x = 0 := by
    rw [Fin.sum_univ_two, gradient_rspsCounterexampleMap_zero, gradient_rspsCounterexampleMap_one]
    ext j; fin_cases j
    · simp [lam, x]
    · simp [lam, x]
  have hle := rabierNu_le_of_mem_l1UnitSphere (f := rspsCounterexampleMap) (x := x) hlam
  rw [hcomb, norm_zero] at hle
  exact le_antisymm hle (rabierNu_nonneg _ _)

/-- Along $(k, 0) \in \mathbb{R}^2$, `rspsCounterexampleMap` takes values in $\mathbb{R}^2_+$. -/
theorem euclidLE_zero_rspsCounterexampleMap_axis (k : ℕ) :
    euclidLE 0 (rspsCounterexampleMap (WithLp.toLp 2 ![(k : ℝ), 0])) := by
  intro i; fin_cases i
  · change 0 ≤ (k : ℝ) ^ 2 + 0 ^ 2; positivity
  · change 0 ≤ (k : ℝ) ^ 2 - 0 ^ 2; simp

/-- `rspsCounterexampleMap` does not satisfy `(RSPS)`, showing that `(RSPS)` is strictly stronger
than the Palais–Smale condition $\widetilde{K}_\infty(f) = \emptyset$. -/
theorem not_satisfiesRSPS_rspsCounterexampleMap : ¬ SatisfiesRSPS rspsCounterexampleMap := by
  intro hrsps
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![(k : ℝ), 0]
  have hx_nu : Tendsto (fun k ↦ rabierNu rspsCounterexampleMap (x k)) atTop (𝓝 0) := by
    simp_rw [x, rabierNu_rspsCounterexampleMap_axis]; exact tendsto_const_nhds
  obtain ⟨xStar, φ, hφ, hx_conv⟩ := hrsps x {(0 : EuclideanSpace ℝ (Fin 2))}
    Bornology.isBounded_singleton hx_nu
    fun k ↦ ⟨0, rfl, euclidLE_zero_rspsCounterexampleMap_axis k⟩
  have hx_norm : Tendsto (fun k ↦ ‖x k‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    have hle : |(x k) 0| ≤ ‖x k‖ := abs_apply_le_norm (x k) 0
    have hval : |(x k) 0| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    linarith
  exact not_tendsto_atTop_of_tendsto_nhds hx_conv.norm (hx_norm.comp hφ.tendsto_atTop)

end BoundedBelowAndRSPS

/-! ### 3. Linear and Affine Vector Optimization Problems -/

section AffineVectorOptimization
variable {n m : ℕ}

/-- The affine vector map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ with components
$f_i(x) = \langle a_i, x \rangle + b_i$. -/
noncomputable def affinePolyMap (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ inner ℝ (a i) x + b i

theorem affinePolyMap_def (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    affinePolyMap a b x = WithLp.toLp 2 fun i ↦ inner ℝ (a i) x + b i := rfl

@[simp, grind =] theorem affinePolyMap_apply (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    affinePolyMap a b x i = inner ℝ (a i) x + b i := rfl

/-- Every affine vector map `affinePolyMap a b` is a polynomial map. -/
theorem isPolynomialMap_affinePolyMap (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : IsPolynomialMap (affinePolyMap a b) := by
  refine ⟨fun i ↦ (∑ j : Fin n, C (a i j) * X j) + C (b i), fun x i ↦ ?_⟩
  simp only [affinePolyMap_apply, map_add, map_sum, map_mul, eval_C, eval_X,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact congrArg (· + b i) (Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (a i j))

/-- The Euclidean gradient of the $i$-th component of `affinePolyMap a b` is identically $a_i$. -/
theorem gradient_affinePolyMap (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    gradient (fun y ↦ affinePolyMap a b y i) x = a i := by
  have hgrad :
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (a i) y + b i) (a i) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (((innerSL ℝ (a i)).hasFDerivAt).add_const (b i)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
  exact hgrad.gradient

/-- When $m \ge 1$ and $\{a_1, \ldots, a_m\}$ is linearly independent over $\mathbb{R}$, the Rabier
function of `affinePolyMap a b` is a strictly positive constant $\delta > 0$ on $\mathbb{R}^n$. -/
theorem rabierNu_affinePolyMap_pos_of_linearIndependent (hm : 1 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : LinearIndependent ℝ a)
    (b : EuclideanSpace ℝ (Fin m)) :
    ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin n), rabierNu (affinePolyMap a b) x = δ := by
  have hconst : ∀ x : EuclideanSpace ℝ (Fin n),
      rabierNu (affinePolyMap a b) x = rabierNu (affinePolyMap a b) 0 := fun x ↦ by
    simp only [rabierNu_def, gradient_affinePolyMap]
  obtain ⟨lam, hlam, heq⟩ := exists_mem_l1UnitSphere_eq_rabierNu hm (affinePolyMap a b) 0
  simp only [gradient_affinePolyMap] at heq
  refine ⟨rabierNu (affinePolyMap a b) 0, ?_, hconst⟩
  rw [gt_iff_lt, ← heq, norm_pos_iff]
  intro hsum0
  have hzero : ∀ i : Fin m, lam i = 0 := Fintype.linearIndependent_iff.mp ha lam hsum0
  have h1 : ∑ i : Fin m, |lam i| = 1 := hlam
  simp [hzero] at h1

/-- Under row linear independence ($m \ge 1$), every extended-sublevel Palais–Smale set of
`affinePolyMap a b` is empty. -/
theorem palaisSmaleSublevel_affinePolyMap_eq_empty_of_linearIndependent (hm : 1 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : LinearIndependent ℝ a)
    (b : EuclideanSpace ℝ (Fin m)) (tbar : Fin m → WithTop ℝ) :
    palaisSmaleSublevel (affinePolyMap a b) tbar = ∅ := by
  obtain ⟨δ, hδ_pos, hnu⟩ := rabierNu_affinePolyMap_pos_of_linearIndependent hm ha b
  rw [eq_empty_iff_forall_notMem]
  rintro t ⟨x, -, -, -, hx_nu⟩
  simp_rw [hnu] at hx_nu
  linarith [tendsto_nhds_unique tendsto_const_nhds hx_nu]

/-- Under row linear independence ($m \ge 1$), $\widetilde{K}_\infty(f) = \emptyset$ for
`affinePolyMap a b`. -/
theorem palaisSmaleValuesAtInf_affinePolyMap_eq_empty_of_linearIndependent (hm : 1 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : LinearIndependent ℝ a)
    (b : EuclideanSpace ℝ (Fin m)) :
    palaisSmaleValuesAtInf (affinePolyMap a b) = ∅ :=
  palaisSmaleSublevel_affinePolyMap_eq_empty_of_linearIndependent hm ha b ⊤

/-- Under row linear independence ($m \ge 1$), $K_\infty(f) = \emptyset$ for `affinePolyMap a b`.
-/
theorem weakPalaisSmaleValuesAtInf_affinePolyMap_eq_empty_of_linearIndependent (hm : 1 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : LinearIndependent ℝ a)
    (b : EuclideanSpace ℝ (Fin m)) :
    weakPalaisSmaleValuesAtInf (affinePolyMap a b) = ∅ :=
  eq_empty_of_subset (weakPalaisSmaleSublevel_subset_palaisSmaleSublevel _ ⊤)
    (palaisSmaleValuesAtInf_affinePolyMap_eq_empty_of_linearIndependent hm ha b)

/-- Under row linear independence ($m \ge 1$), $T_\infty(f) = \emptyset$ for `affinePolyMap a b`.
-/
theorem tangencyValuesAtInf_affinePolyMap_eq_empty_of_linearIndependent (hm : 1 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : LinearIndependent ℝ a)
    (b : EuclideanSpace ℝ (Fin m)) :
    tangencyValuesAtInf (affinePolyMap a b) = ∅ := by
  rw [← tangencySublevel_top_eq]
  exact eq_empty_of_subset
    ((isPolynomialMap_affinePolyMap a b).tangencySublevel_subset_weakPalaisSmaleSublevel hm ⊤)
    (weakPalaisSmaleValuesAtInf_affinePolyMap_eq_empty_of_linearIndependent hm ha b)

/-- When $\{a_1, \ldots, a_m\}$ is linearly independent over $\mathbb{R}$, `affinePolyMap a b` is
surjective onto $\mathbb{R}^m$. -/
theorem range_affinePolyMap_eq_univ_of_linearIndependent
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : LinearIndependent ℝ a)
    (b : EuclideanSpace ℝ (Fin m)) :
    Set.range (affinePolyMap a b) = Set.univ := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ inner ℝ (a i) x
      map_add' := fun x y ↦ by ext i; simp [inner_add_right]
      map_smul' := fun r x ↦ by ext i; simp [inner_smul_right] }
  have hrange_top : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((Submodule.orthogonal_eq_bot_iff.not).mpr hne)
    have hcomb0 : ∑ i : Fin m, w i • a i = 0 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_zero_left, sum_inner]
      simp_rw [inner_smul_left, starRingEnd_apply, star_trivial]
      have horth_v : inner ℝ (T v) w = 0 :=
        real_inner_comm w (T v) ▸ (Submodule.mem_orthogonal' _ w).mp hw_orth _ ⟨v, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth_v
      simp only [T, star_trivial] at horth_v
      exact horth_v
    exact hw_ne (by ext i; exact Fintype.linearIndependent_iff.mp ha w hcomb0 i)
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  have hy_mem : y - b ∈ LinearMap.range T := by rw [hrange_top]; trivial
  obtain ⟨x, hx⟩ := hy_mem
  refine ⟨x, ?_⟩
  ext i
  have hxi : inner ℝ (a i) x = y i - b i := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hx
  simp [hxi]

/-- On unconstrained $\mathbb{R}^n$, if $m \ge 1$ and $\{a_1, \ldots, a_m\}$ is linearly
independent, then `affinePolyMap a b` has no bounded image sections. -/
theorem not_isBoundedSection_affinePolyMap_of_linearIndependent (hm : 1 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : LinearIndependent ℝ a)
    (b tbar : EuclideanSpace ℝ (Fin m)) :
    ¬ IsBoundedSection (Set.range (affinePolyMap a b)) tbar := by
  rw [range_affinePolyMap_eq_univ_of_linearIndependent ha b, isBoundedSection_iff_euclidLE]
  rintro ⟨c, hc⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let t : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ min (tbar i) (c i - 1)
  have ht_mem : t ∈ sectionAt Set.univ tbar := ⟨trivial, fun i ↦ min_le_left _ _⟩
  linarith [hc t ht_mem i₀, min_le_right (tbar i₀) (c i₀ - 1)]

/-- **Linear vector optimization corollary**: if $m \ge 1$, $\{a_1, \ldots, a_m\}$ is linearly
independent, and $f = \mathrm{affinePolyMap}\,a\,b$ has a bounded section, then $f$ admits a
Pareto solution. -/
theorem corollary_4_2 (hm : 1 ≤ m) {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : LinearIndependent ℝ a) (b : EuclideanSpace ℝ (Fin m))
    (hbdd : ∃ tbar : EuclideanSpace ℝ (Fin m),
      IsBoundedSection (Set.range (affinePolyMap a b)) tbar) :
    (paretoSolutions (affinePolyMap a b)).Nonempty := by
  obtain ⟨tbar, hbdd_tbar⟩ := hbdd
  have htbar : tbar ∈ Set.range (affinePolyMap a b) := by
    rw [range_affinePolyMap_eq_univ_of_linearIndependent ha b]; trivial
  exact exists_paretoSolution_of_palaisSmaleSublevel_eq_empty
    (isPolynomialMap_affinePolyMap a b) hm htbar hbdd_tbar
    (palaisSmaleSublevel_affinePolyMap_eq_empty_of_linearIndependent hm ha b _)

/-- **Unconstrained affine Pareto theorem (without linear independence)**: for any affine vector map
$f(x) = (\langle a_i, x \rangle + b_i)_i$, if $f(\mathbb{R}^n)$ has a nonempty bounded section
$[f(\mathbb{R}^n)]_{\bar t}$ ($\bar t \in f(\mathbb{R}^n)$), then every point of $\mathbb{R}^n$ is
a Pareto solution of $f$, and in particular `paretoSolutions f` is nonempty. -/
theorem paretoSolutions_affinePolyMap_eq_univ_of_mem_range_isBoundedSection
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {tbar : EuclideanSpace ℝ (Fin m)} (htbar : tbar ∈ Set.range (affinePolyMap a b))
    (hbdd : IsBoundedSection (Set.range (affinePolyMap a b)) tbar) :
    paretoSolutions (affinePolyMap a b) = Set.univ ∧
      (paretoSolutions (affinePolyMap a b)).Nonempty := by
  have huniv : paretoSolutions (affinePolyMap a b) = Set.univ := by
    obtain ⟨x₀, rfl⟩ := htbar
    obtain ⟨c, hc⟩ := isBoundedSection_iff_euclidLE.mp hbdd
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE]
    refine ⟨subset_closure ⟨x, rfl⟩, fun y hle ↦ ?_⟩
    by_contra hne
    have hex_i : ∃ i₀ : Fin m, affinePolyMap a b y i₀ < affinePolyMap a b x i₀ := by
      by_contra! hall
      exact hne (by ext i; exact le_antisymm (hle i) (hall i))
    obtain ⟨i₀, hi₀⟩ := hex_i
    let δ : ℝ := affinePolyMap a b x i₀ - affinePolyMap a b y i₀
    have hδ_pos : 0 < δ := sub_pos.mpr hi₀
    let s : ℝ := max ((affinePolyMap a b x₀ i₀ - c i₀ + 1) / δ) 0
    have hs_nn : 0 ≤ s := le_max_right _ _
    have hray : ∀ i : Fin m, affinePolyMap a b (x₀ + s • (y - x)) i =
        affinePolyMap a b x₀ i + s * (affinePolyMap a b y i - affinePolyMap a b x i) := fun i ↦ by
      simp only [affinePolyMap_apply, inner_add_right, inner_smul_right, inner_sub_right]; ring
    have hmem : affinePolyMap a b (x₀ + s • (y - x)) ∈
        sectionAt (Set.range (affinePolyMap a b)) (affinePolyMap a b x₀) :=
      ⟨⟨x₀ + s • (y - x), rfl⟩, fun i ↦ by
        rw [hray i]
        exact add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos hs_nn (sub_nonpos.mpr (hle i)))⟩
    have hci : c i₀ ≤ affinePolyMap a b (x₀ + s • (y - x)) i₀ := hc _ hmem i₀
    rw [hray i₀, show affinePolyMap a b y i₀ - affinePolyMap a b x i₀ = -δ by ring] at hci
    have hmul_ge : affinePolyMap a b x₀ i₀ - c i₀ + 1 ≤ s * δ :=
      (div_le_iff₀ hδ_pos).mp (le_max_left _ _)
    linarith
  exact ⟨huniv, ⟨0, by rw [huniv]; trivial⟩⟩

/-- Non-vacuous affine witness $f(x_1) = (x_1, -x_1)$ on $\mathbb{R}^1 \to \mathbb{R}^2$ admitting
a nonempty bounded section at $0$ and having nonempty Pareto solution set $\mathbb{R}^1$. -/
theorem exists_affinePolyMap_mem_range_isBoundedSection_nonempty_paretoSolutions :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 1)) (b tbar : EuclideanSpace ℝ (Fin 2)),
      tbar ∈ Set.range (affinePolyMap a b) ∧
      IsBoundedSection (Set.range (affinePolyMap a b)) tbar ∧
      paretoSolutions (affinePolyMap a b) = Set.univ := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  have heq : affinePolyMap a 0 = antidiagLinearMap := by
    ext x i; fin_cases i <;>
      simp [a, affinePolyMap, antidiagLinearMap, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct]
  have htbar : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range (affinePolyMap a 0) :=
    ⟨0, by rw [heq]; ext i; fin_cases i <;> simp⟩
  have hbdd : IsBoundedSection (Set.range (affinePolyMap a 0)) 0 := by
    rw [heq]; exact isBoundedSection_antidiagLinearMap 0
  exact ⟨a, 0, 0, htbar, hbdd,
    (paretoSolutions_affinePolyMap_eq_univ_of_mem_range_isBoundedSection a 0 htbar hbdd).1⟩

end AffineVectorOptimization

/-! ### 4. Frank–Wolfe Type Theorem, Empty-Section Counterexample, and Intended-Domain Witness -/

section FrankWolfeAndWitnesses
variable {n m : ℕ}

/-- **Đinh–Hà–Phạm asymptotic Palais–Smale vanishing**: for $m \ge 1$ and any polynomial system
$p \colon \mathrm{Fin}\,m \to \mathbb{R}[X_0, \ldots, X_{n-1}]$ that is convenient and Khovanskii
non-degenerate at infinity, $\widetilde{K}_\infty(f) = \emptyset$ for $f = \mathrm{polyEvalMap}\,p$.
-/
theorem palaisSmaleValuesAtInf_polyEvalMap_eq_empty_of_convenient_khovanskii (hm : 1 ≤ m)
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (hconv : IsConvenientSystem p) (hkhov : IsKhovanskiiNondegenerateInf p) :
    palaisSmaleValuesAtInf (polyEvalMap p) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨x, hx_norm, hx_f, hx_nu⟩ := mem_palaisSmaleValuesAtInf_iff.mp ht
  exact not_exists_palaisSmale_seq_of_convenient_khovanskii hm hconv hkhov ⟨t, x, hx_norm, hx_f,
    hx_nu⟩

/-- For $m \ge 1$, convenience and Khovanskii non-degeneracy at infinity imply
$K_\infty(f) = \emptyset$. -/
theorem weakPalaisSmaleValuesAtInf_polyEvalMap_eq_empty_of_convenient_khovanskii (hm : 1 ≤ m)
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (hconv : IsConvenientSystem p) (hkhov : IsKhovanskiiNondegenerateInf p) :
    weakPalaisSmaleValuesAtInf (polyEvalMap p) = ∅ :=
  eq_empty_of_subset (weakPalaisSmaleSublevel_subset_palaisSmaleSublevel _ ⊤)
    (palaisSmaleValuesAtInf_polyEvalMap_eq_empty_of_convenient_khovanskii hm hconv hkhov)

/-- For $m \ge 1$, convenience and Khovanskii non-degeneracy at infinity imply
$T_\infty(f) = \emptyset$. -/
theorem tangencyValuesAtInf_polyEvalMap_eq_empty_of_convenient_khovanskii (hm : 1 ≤ m)
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (hconv : IsConvenientSystem p) (hkhov : IsKhovanskiiNondegenerateInf p) :
    tangencyValuesAtInf (polyEvalMap p) = ∅ := by
  rw [← tangencySublevel_top_eq]
  exact eq_empty_of_subset
    ((isPolynomialMap_polyEvalMap p).tangencySublevel_subset_weakPalaisSmaleSublevel hm ⊤)
    (weakPalaisSmaleValuesAtInf_polyEvalMap_eq_empty_of_convenient_khovanskii hm hconv hkhov)

/-- For $m \ge 1$, convenience and Khovanskii non-degeneracy at infinity imply
$\widetilde{K}_{\infty, \le \bar t}(f) = \emptyset$ for every extended sublevel bound $\bar t$. -/
theorem palaisSmaleSublevel_polyEvalMap_eq_empty_of_convenient_khovanskii (hm : 1 ≤ m)
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (hconv : IsConvenientSystem p) (hkhov : IsKhovanskiiNondegenerateInf p)
    (tbar : Fin m → WithTop ℝ) :
    palaisSmaleSublevel (polyEvalMap p) tbar = ∅ := by
  refine eq_empty_of_subset (palaisSmaleSublevel_subset_sectionAtTop (polyEvalMap p) tbar) ?_
  rw [sectionAtTop_def,
    palaisSmaleValuesAtInf_polyEvalMap_eq_empty_of_convenient_khovanskii hm hconv hkhov,
    empty_inter]

/-- Existence of a bounded section at a point $\bar t \in f(\mathbb{R}^n)$ is equivalent to
existence of a nonempty bounded section $[f(\mathbb{R}^n)]_{\bar t}$. -/
theorem exists_mem_range_isBoundedSection_iff_exists_nonempty_isBoundedSection
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (∃ tbar ∈ Set.range f, IsBoundedSection (Set.range f) tbar) ↔
      ∃ tbar : EuclideanSpace ℝ (Fin m),
        (sectionAt (Set.range f) tbar).Nonempty ∧ IsBoundedSection (Set.range f) tbar := by
  refine ⟨fun ⟨tbar, htbar, hbdd⟩ ↦ ⟨tbar, ⟨tbar, htbar, euclidLE_refl tbar⟩, hbdd⟩, ?_⟩
  rintro ⟨tbar, ⟨t₀, ht₀_range, ht₀_le⟩, hbdd⟩
  obtain ⟨a, ha⟩ := isBoundedSection_iff_euclidLE.mp hbdd
  exact ⟨t₀, ht₀_range,
    isBoundedSection_iff_euclidLE.mpr ⟨a, fun t ht ↦ ha t ⟨ht.1, euclidLE_trans ht.2 ht₀_le⟩⟩⟩

/-- **Frank–Wolfe type Pareto existence theorem (general $m \ge 1$)**: if
$p \colon \mathrm{Fin}\,m \to \mathbb{R}[X_0, \ldots, X_{n-1}]$ is convenient and Khovanskii
non-degenerate at infinity, and there exists $\bar t \in f(\mathbb{R}^n)$ such that the section
$[f(\mathbb{R}^n)]_{\bar t}$ is bounded (for $f = \mathrm{polyEvalMap}\,p$), then $f$ admits a
Pareto solution. -/
theorem corollary_4_3_of_mem_range (hm : 1 ≤ m) {p : Fin m → MvPolynomial (Fin n) ℝ}
    (hconv : IsConvenientSystem p) (hkhov : IsKhovanskiiNondegenerateInf p)
    (hbdd : ∃ tbar ∈ Set.range (polyEvalMap p),
      IsBoundedSection (Set.range (polyEvalMap p)) tbar) :
    (paretoSolutions (polyEvalMap p)).Nonempty := by
  obtain ⟨tbar, htbar, hbdd_tbar⟩ := hbdd
  exact exists_paretoSolution_of_palaisSmaleSublevel_eq_empty (isPolynomialMap_polyEvalMap p) hm
    htbar hbdd_tbar
    (palaisSmaleSublevel_polyEvalMap_eq_empty_of_convenient_khovanskii hm hconv hkhov _)

/-- **Frank–Wolfe type Pareto existence theorem (nonempty bounded section form)**: if $m \ge 1$,
$p$ is convenient and Khovanskii non-degenerate at infinity, and $f(\mathbb{R}^n)$ admits a
nonempty bounded section $[f(\mathbb{R}^n)]_{\bar t}$, then $f$ admits a Pareto solution. -/
theorem corollary_4_3_of_nonempty_section (hm : 1 ≤ m) {p : Fin m → MvPolynomial (Fin n) ℝ}
    (hconv : IsConvenientSystem p) (hkhov : IsKhovanskiiNondegenerateInf p)
    (hbdd : ∃ tbar : EuclideanSpace ℝ (Fin m),
      (sectionAt (Set.range (polyEvalMap p)) tbar).Nonempty ∧
        IsBoundedSection (Set.range (polyEvalMap p)) tbar) :
    (paretoSolutions (polyEvalMap p)).Nonempty :=
  corollary_4_3_of_mem_range hm hconv hkhov
    ((exists_mem_range_isBoundedSection_iff_exists_nonempty_isBoundedSection _).mpr hbdd)

/-- **Scalar Frank–Wolfe type theorem ($m = 1$, unconditional)**: if
$p \colon \mathrm{Fin}\,1 \to \mathbb{R}[X_0, \ldots, X_{n-1}]$ is convenient and Khovanskii
non-degenerate at infinity and $f(\mathbb{R}^n)$ has any bounded section (empty or nonempty), then
$f = \mathrm{polyEvalMap}\,p$ attains its global minimum (admits a Pareto solution). -/
theorem corollary_4_3_dim_one {p : Fin 1 → MvPolynomial (Fin n) ℝ}
    (hconv : IsConvenientSystem p) (hkhov : IsKhovanskiiNondegenerateInf p)
    (hbdd : ∃ tbar : EuclideanSpace ℝ (Fin 1),
      IsBoundedSection (Set.range (polyEvalMap p)) tbar) :
    (paretoSolutions (polyEvalMap p)).Nonempty := by
  obtain ⟨tbar, hbdd_tbar⟩ := hbdd
  by_cases hne : (sectionAt (Set.range (polyEvalMap p)) tbar).Nonempty
  · exact corollary_4_3_of_nonempty_section le_rfl hconv hkhov ⟨tbar, hne, hbdd_tbar⟩
  · have hbelow : IsBoundedFromBelow (polyEvalMap p) := by
      rw [isBoundedFromBelow_iff_euclidLE]
      refine ⟨tbar, fun x i ↦ ?_⟩
      fin_cases i
      by_contra hlt; push Not at hlt
      exact hne ⟨polyEvalMap p x, ⟨x, rfl⟩, fun j ↦ by fin_cases j; exact hlt.le⟩
    exact corollary_4_3_of_mem_range le_rfl hconv hkhov
      ⟨polyEvalMap p 0, ⟨0, rfl⟩, hbelow.isBoundedSection_all _⟩

/-! #### Toric Newton Face Helpers for Two-Variable Polynomial Systems -/

private lemma convex_dotProduct_le_const {k : ℕ} (q : Fin k → ℝ) (B : ℝ) :
    Convex ℝ {v : Fin k → ℝ | dotProduct q v ≤ B} := by
  intro a ha b hb s r hs hr hsr
  simp only [mem_ofPred_eq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
  calc ∑ i : Fin k, q i * (s * a i + r * b i)
      = s * ∑ i : Fin k, q i * a i + r * ∑ i : Fin k, q i * b i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ s * B + r * B :=
        add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb hr)
    _ = B := by rw [← add_mul, hsr, one_mul]

private lemma pos_weight_of_mem_systemNewtonBoundaryInf_fin2 {k : ℕ}
    (p : Fin k → MvPolynomial (Fin 2) ℝ) {Δ : Set (Fin 2 → ℝ)}
    (hΔ : Δ ∈ systemNewtonBoundaryInf p) (q : Fin 2 → ℝ)
    (hΔq : Δ = exposedMaxFace (systemNewtonPolyhedronInf p) q) :
    0 < q 0 ∨ 0 < q 1 := by
  by_contra! hle
  refine hΔ.2 ?_
  rw [hΔq]
  refine ⟨zero_mem_systemNewtonPolyhedronInf p, ?_⟩
  rintro v ⟨κ, hκ, rfl⟩
  have hsum : dotProduct q (∑ i : Fin k, κ i) = ∑ i : Fin k, dotProduct q (κ i) := by
    simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum, dotProduct_zero]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [nonneg_of_mem_newtonPolyhedronInf (hκ i) 0,
    nonneg_of_mem_newtonPolyhedronInf (hκ i) 1, hle.1, hle.2]

private lemma principalPartInf_eq_self_of_forall_mem {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    {S : Set (Fin k → ℝ)} (h : ∀ u ∈ p.support, MvPolynomial.exponentCast u ∈ S) :
    principalPartInf p S = p := by
  ext u
  by_cases hu : u ∈ p.support
  · exact coeff_principalPartInf_of_mem p (h u hu)
  · by_cases hm : MvPolynomial.exponentCast u ∈ S
    · exact coeff_principalPartInf_of_mem p hm
    · rw [coeff_principalPartInf_of_notMem p hm, MvPolynomial.notMem_support_iff.mp hu]

private lemma eval_principalPartInf_eq_of_unique_mem {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    {S : Set (Fin k → ℝ)} {uStar : Fin k →₀ ℕ} (huStar : uStar ∈ p.support)
    (hmem : MvPolynomial.exponentCast uStar ∈ S)
    (honly : ∀ u ∈ p.support, u ≠ uStar → MvPolynomial.exponentCast u ∉ S) (x : Fin k → ℝ) :
    MvPolynomial.eval x (principalPartInf p S) = p.coeff uStar * ∏ j : Fin k, x j ^ uStar j := by
  classical
  rw [eval_principalPartInf, Finset.sum_eq_single uStar]
  · rw [ite_eq_left hmem]
  · intro u hu hne; rw [ite_eq_right (honly u hu hne)]
  · intro hnot; exact absurd huStar hnot

private lemma X_pow_eq_monomial_one {k : ℕ} (j : Fin k) (d : ℕ) :
    (X j ^ d : MvPolynomial (Fin k) ℝ) = MvPolynomial.monomial (Finsupp.single j d) 1 := by
  ext u; simp [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_monomial, eq_comm]

private lemma isConvenientPoly_binomial_fin2 {a b : ℝ} {d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < d) :
    IsConvenientPoly (C a * X 0 ^ d + C b * X 1 ^ d : MvPolynomial (Fin 2) ℝ) := by
  have hmon : (C a * X 0 ^ d + C b * X 1 ^ d : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 d) a +
        MvPolynomial.monomial (Finsupp.single 1 d) b := by
    rw [X_pow_eq_monomial_one 0 d, X_pow_eq_monomial_one 1 d, MvPolynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial, mul_one, mul_one]
  have h01 : Finsupp.single (0 : Fin 2) d ≠ Finsupp.single 1 d := fun h ↦ by
    have heq := DFunLike.congr_fun h 0; simp at heq; omega
  rw [isConvenientPoly_iff_exists_axis_monomial, hmon]
  intro j; fin_cases j <;> dsimp
  · refine ⟨d, hd, MvPolynomial.mem_support_iff.mpr ?_⟩
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial, ite_true]
    rw [ite_eq_right h01.symm, add_zero]; exact ha
  · refine ⟨d, hd, MvPolynomial.mem_support_iff.mpr ?_⟩
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial, ite_true]
    rw [ite_eq_right h01, zero_add]; exact hb

private lemma quad_trinomial_eq_monomials (c : ℝ) :
    (X 0 ^ 2 + C c * (X 0 * X 1) + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 2) 1 +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) c +
        MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
  have hmul : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  rw [X_pow_eq_monomial_one 0 2, X_pow_eq_monomial_one 1 2, hmul,
    MvPolynomial.C_mul_monomial, mul_one]

private lemma isConvenientPoly_quad_trinomial (c : ℝ) :
    IsConvenientPoly (X 0 ^ 2 + C c * (X 0 * X 1) + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
  rw [isConvenientPoly_iff_exists_axis_monomial, quad_trinomial_eq_monomials c]
  have h20_02 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 0
  have h11_20 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 2 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 0
  have h11_02 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 2 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 1
  intro j; fin_cases j <;> dsimp
  · refine ⟨2, by decide, MvPolynomial.mem_support_iff.mpr ?_⟩
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial, ite_true]
    rw [ite_eq_right h11_20, ite_eq_right h20_02.symm]; norm_num
  · refine ⟨2, by decide, MvPolynomial.mem_support_iff.mpr ?_⟩
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial, ite_true]
    rw [ite_eq_right h20_02, ite_eq_right h11_02]; norm_num

private lemma eq_weight_and_eval_zero_of_quad_trinomial {k : ℕ}
    (p : Fin k → MvPolynomial (Fin 2) ℝ) (i₀ : Fin k) (c : ℝ)
    (hp₀ : p i₀ = X 0 ^ 2 + C c * (X 0 * X 1) + X 1 ^ 2)
    {Δ : Set (Fin 2 → ℝ)} (hΔ : Δ ∈ systemNewtonBoundaryInf p)
    {q : Fin 2 → ℝ} (hΔq : Δ = exposedMaxFace (systemNewtonPolyhedronInf p) q)
    {x : Fin 2 → ℝ} (hx : ∀ j : Fin 2, x j ≠ 0)
    (hz : MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 i₀) = 0) :
    0 < q 0 ∧ q 0 = q 1 ∧ MvPolynomial.eval x (p i₀) = 0 := by
  classical
  let u20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let u02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let u11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have h20_ne_02 : u20 ≠ u02 := fun h ↦ by simpa [u20, u02] using DFunLike.congr_fun h 0
  have h11_ne_20 : u11 ≠ u20 := fun h ↦ by simpa [u11, u20] using DFunLike.congr_fun h 0
  have h11_ne_02 : u11 ≠ u02 := fun h ↦ by simpa [u11, u02] using DFunLike.congr_fun h 1
  have hmon : p i₀ = MvPolynomial.monomial u20 1 + MvPolynomial.monomial u11 c +
      MvPolynomial.monomial u02 1 := hp₀.trans (quad_trinomial_eq_monomials c)
  have hc20 : (p i₀).coeff u20 = 1 := by
    rw [hmon]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial, ite_true]
    rw [ite_eq_right h11_ne_20, ite_eq_right h20_ne_02.symm]; ring
  have hc02 : (p i₀).coeff u02 = 1 := by
    rw [hmon]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_monomial, ite_true]
    rw [ite_eq_right h20_ne_02, ite_eq_right h11_ne_02]; ring
  have hs20 : u20 ∈ (p i₀).support := MvPolynomial.mem_support_iff.mpr (by norm_num [hc20])
  have hs02 : u02 ∈ (p i₀).support := MvPolynomial.mem_support_iff.mpr (by norm_num [hc02])
  have hsupp : (p i₀).support ⊆ {u20, u02, u11} := fun u hu ↦ by
    by_cases h0 : u = u20
    · simp [h0]
    · by_cases h1 : u = u02
      · simp [h1]
      · by_cases h2 : u = u11
        · simp [h2]
        · exfalso; apply MvPolynomial.mem_support_iff.mp hu; rw [hmon]
          simp [MvPolynomial.coeff_monomial, Ne.symm h0, Ne.symm h1, Ne.symm h2]
  have hcomp : systemFaceComponent p Δ hΔ.1 i₀ =
      exposedMaxFace (newtonPolyhedronInf (p i₀)) q := by
    convert congrFun (systemFaceComponent_exposedMaxFace p q) i₀ using 2
  have hpos_q : 0 < q 0 ∨ 0 < q 1 := pos_weight_of_mem_systemNewtonBoundaryInf_fin2 p hΔ q hΔq
  have hd20 : dotProduct q (MvPolynomial.exponentCast u20) = 2 * q 0 := by
    simp [u20, dotProduct, Fin.sum_univ_two]; ring
  have hd02 : dotProduct q (MvPolynomial.exponentCast u02) = 2 * q 1 := by
    simp [u02, dotProduct, Fin.sum_univ_two]; ring
  have hd11 : dotProduct q (MvPolynomial.exponentCast u11) = q 0 + q 1 := by
    simp [u11, dotProduct, Fin.sum_univ_two]
  have hbound : ∀ B : ℝ, 2 * q 0 ≤ B → 2 * q 1 ≤ B → 0 ≤ B →
      ∀ v ∈ newtonPolyhedronInf (p i₀), dotProduct q v ≤ B := fun B hB0 hB1 hBnn v hv ↦ by
    refine convexHull_min ?_ (convex_dotProduct_le_const q B) hv
    rintro w (⟨u, hu, rfl⟩ | rfl)
    · rcases Finset.mem_insert.mp (hsupp hu) with rfl | hu'
      · exact show dotProduct q (MvPolynomial.exponentCast u20) ≤ B by linarith
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact show dotProduct q (MvPolynomial.exponentCast u02) ≤ B by linarith
        · rw [Finset.mem_singleton.mp hu'']
          exact show dotProduct q (MvPolynomial.exponentCast u11) ≤ B by linarith
    · simp [hBnn]
  by_cases hlt01 : q 0 < q 1
  · have hq1 : 0 < q 1 := hpos_q.elim (fun h0 ↦ by linarith) id
    have hin : MvPolynomial.exponentCast u02 ∈ systemFaceComponent p Δ hΔ.1 i₀ := by
      rw [hcomp]; exact ⟨exponentCast_mem_newtonPolyhedronInf hs02, fun v hv ↦
        hd02 ▸ hbound (2 * q 1) (by linarith) le_rfl (by linarith) v hv⟩
    have honly : ∀ u ∈ (p i₀).support, u ≠ u02 →
        MvPolynomial.exponentCast u ∉ systemFaceComponent p Δ hΔ.1 i₀ := fun u hu hne hmem ↦ by
      rw [hcomp] at hmem
      have hle := hmem.2 _ (exponentCast_mem_newtonPolyhedronInf hs02)
      rcases Finset.mem_insert.mp (hsupp hu) with rfl | hu'
      · linarith [hd20, hd02]
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact hne rfl
        · rw [Finset.mem_singleton.mp hu''] at hle; linarith [hd11, hd02]
    have hx1 : x 1 ^ 2 = 0 := by
      rw [systemPrincipalPartInf_apply,
        eval_principalPartInf_eq_of_unique_mem (p i₀) hs02 hin honly x,
        hc02, one_mul, Fin.prod_univ_two] at hz
      simpa [u02] using hz
    exact absurd (by nlinarith : x 1 = 0) (hx 1)
  · by_cases hlt10 : q 1 < q 0
    · have hq0 : 0 < q 0 := hpos_q.elim id (fun h1 ↦ by linarith)
      have hin : MvPolynomial.exponentCast u20 ∈ systemFaceComponent p Δ hΔ.1 i₀ := by
        rw [hcomp]; exact ⟨exponentCast_mem_newtonPolyhedronInf hs20, fun v hv ↦
          hd20 ▸ hbound (2 * q 0) le_rfl (by linarith) (by linarith) v hv⟩
      have honly : ∀ u ∈ (p i₀).support, u ≠ u20 →
          MvPolynomial.exponentCast u ∉ systemFaceComponent p Δ hΔ.1 i₀ := fun u hu hne hmem ↦ by
        rw [hcomp] at hmem
        have hle := hmem.2 _ (exponentCast_mem_newtonPolyhedronInf hs20)
        rcases Finset.mem_insert.mp (hsupp hu) with rfl | hu'
        · exact hne rfl
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · linarith [hd20, hd02]
          · rw [Finset.mem_singleton.mp hu''] at hle; linarith [hd11, hd20]
      have hx0 : x 0 ^ 2 = 0 := by
        rw [systemPrincipalPartInf_apply,
          eval_principalPartInf_eq_of_unique_mem (p i₀) hs20 hin honly x,
          hc20, one_mul, Fin.prod_univ_two] at hz
        simpa [u20] using hz
      exact absurd (by nlinarith : x 0 = 0) (hx 0)
    · have hqeq : q 0 = q 1 := le_antisymm (not_lt.mp hlt10) (not_lt.mp hlt01)
      have hq0 : 0 < q 0 := hpos_q.elim id (fun h1 ↦ by linarith)
      have hpΔ : systemPrincipalPartInf p Δ hΔ.1 i₀ = p i₀ := by
        rw [systemPrincipalPartInf_apply]
        refine principalPartInf_eq_self_of_forall_mem (p i₀) fun u hu ↦ ?_
        rw [hcomp]
        refine ⟨exponentCast_mem_newtonPolyhedronInf hu, fun v hv ↦ ?_⟩
        have hdu : dotProduct q (MvPolynomial.exponentCast u) = 2 * q 0 := by
          rcases Finset.mem_insert.mp (hsupp hu) with rfl | hu'
          · exact hd20
          · rcases Finset.mem_insert.mp hu' with rfl | hu''
            · linarith [hd02]
            · rw [Finset.mem_singleton.mp hu'']; linarith [hd11]
        rw [hdu]; exact hbound (2 * q 0) le_rfl (by linarith) (by linarith) v hv
      exact ⟨hq0, hqeq, hpΔ ▸ hz⟩

/-! #### Empty-Section Counterexample for $m = 2$ -/

/-- The two-variable, two-objective polynomial system
$p(x_1, x_2) = ((x_1 - x_2)^2, x_1 + 2 x_2)$, which is convenient and Khovanskii non-degenerate at
infinity and has an empty (hence bounded) section at $(-1, 0)$, yet admits no Pareto solutions. -/
noncomputable def frankWolfeCounterexampleSys : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![(X 0 - X 1) ^ 2, X 0 + C 2 * X 1]

theorem frankWolfeCounterexampleSys_def :
    frankWolfeCounterexampleSys =
      ![(X 0 - X 1) ^ 2, (X 0 + C 2 * X 1 : MvPolynomial (Fin 2) ℝ)] := rfl

@[simp, grind =] theorem frankWolfeCounterexampleSys_zero :
    frankWolfeCounterexampleSys 0 = (X 0 - X 1) ^ 2 := rfl

@[simp, grind =] theorem frankWolfeCounterexampleSys_one :
    frankWolfeCounterexampleSys 1 = X 0 + C 2 * X 1 := rfl

private lemma frankWolfeCounterexampleSys_zero_eq_trinomial :
    frankWolfeCounterexampleSys 0 = X 0 ^ 2 + C (-2) * (X 0 * X 1) + X 1 ^ 2 := by
  rw [frankWolfeCounterexampleSys_zero, map_neg,
    show (C 2 : MvPolynomial (Fin 2) ℝ) = 2 from rfl]
  ring

/-- `frankWolfeCounterexampleSys` is a convenient polynomial system. -/
theorem isConvenientSystem_frankWolfeCounterexampleSys :
    IsConvenientSystem frankWolfeCounterexampleSys := by
  intro i; fin_cases i
  · change IsConvenientPoly (frankWolfeCounterexampleSys 0)
    rw [frankWolfeCounterexampleSys_zero_eq_trinomial]
    exact isConvenientPoly_quad_trinomial (-2)
  · change IsConvenientPoly (frankWolfeCounterexampleSys 1)
    convert isConvenientPoly_binomial_fin2 (a := 1) (b := 2) (d := 1)
      one_ne_zero two_ne_zero zero_lt_one using 1
    simp

/-- `frankWolfeCounterexampleSys` is Khovanskii non-degenerate at infinity: for every boundary
face $\Delta \in \mathcal{N}_\infty(f)$, $(\mathbb{R} \setminus \{0\})^2 \cap f_\Delta^{-1}(0)$ is
empty. -/
theorem isKhovanskiiNondegenerateInf_frankWolfeCounterexampleSys :
    IsKhovanskiiNondegenerateInf frankWolfeCounterexampleSys := by
  let p := frankWolfeCounterexampleSys
  let u10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let u01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hsupp1 : (p 1).support ⊆ {u10, u01} := fun u hu ↦ by
    by_cases h0 : u = u10
    · simp [h0]
    · by_cases h1 : u = u01
      · simp [h1]
      · exfalso; apply MvPolynomial.mem_support_iff.mp hu
        change (frankWolfeCounterexampleSys 1).coeff u = 0
        rw [frankWolfeCounterexampleSys_one, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, mul_one]
        simp [u10, u01, MvPolynomial.coeff_monomial, Ne.symm h0, Ne.symm h1]
  intro Δ hΔ x hx hzero
  obtain ⟨q, hΔq, -⟩ := hΔ.1.exists_weight_eq_sSup
  obtain ⟨hq0, hqeq, hz0⟩ := eq_weight_and_eval_zero_of_quad_trinomial p 0 (-2)
    frankWolfeCounterexampleSys_zero_eq_trinomial hΔ hΔq hx (hzero 0)
  have hcomp1 : systemFaceComponent p Δ hΔ.1 1 = exposedMaxFace (newtonPolyhedronInf (p 1)) q := by
    convert congrFun (systemFaceComponent_exposedMaxFace p q) 1 using 2
  have hd10 : dotProduct q (MvPolynomial.exponentCast u10) = q 0 := by
    simp [u10, dotProduct, Fin.sum_univ_two]
  have hd01 : dotProduct q (MvPolynomial.exponentCast u01) = q 1 := by
    simp [u01, dotProduct, Fin.sum_univ_two]
  have hpΔ1 : systemPrincipalPartInf p Δ hΔ.1 1 = p 1 := by
    rw [systemPrincipalPartInf_apply]
    refine principalPartInf_eq_self_of_forall_mem (p 1) fun u hu ↦ ?_
    rw [hcomp1]
    refine ⟨exponentCast_mem_newtonPolyhedronInf hu, fun v hv ↦ ?_⟩
    have hdu : dotProduct q (MvPolynomial.exponentCast u) = q 0 := by
      rcases Finset.mem_insert.mp (hsupp1 hu) with rfl | hu'
      · exact hd10
      · rw [Finset.mem_singleton.mp hu']; linarith [hd01]
    rw [hdu]
    refine convexHull_min ?_ (convex_dotProduct_le_const q (q 0)) hv
    rintro w (⟨u', hu', rfl⟩ | rfl)
    · rcases Finset.mem_insert.mp (hsupp1 hu') with rfl | hu''
      · exact show dotProduct q (MvPolynomial.exponentCast u10) ≤ q 0 by linarith
      · rw [Finset.mem_singleton.mp hu'']
        exact show dotProduct q (MvPolynomial.exponentCast u01) ≤ q 0 by linarith
    · simp [hq0.le]
  have hz1 := hzero 1
  rw [hpΔ1] at hz1
  change MvPolynomial.eval x (frankWolfeCounterexampleSys 0) = 0 at hz0
  change MvPolynomial.eval x (frankWolfeCounterexampleSys 1) = 0 at hz1
  simp only [frankWolfeCounterexampleSys_zero, frankWolfeCounterexampleSys_one, map_pow, map_sub,
    map_add, map_mul, eval_X, eval_C] at hz0 hz1
  have hxeq : x 0 = x 1 := by nlinarith
  exact absurd (by linarith : x 0 = 0) (hx 0)

/-- At $\bar t = (-1, 0) \in \mathbb{R}^2$, the image section of `frankWolfeCounterexampleSys` is
empty and therefore bounded. -/
theorem isBoundedSection_frankWolfeCounterexampleSys :
    sectionAt (Set.range (polyEvalMap frankWolfeCounterexampleSys))
      (WithLp.toLp 2 ![-1, (0 : ℝ)]) = ∅ ∧
    IsBoundedSection (Set.range (polyEvalMap frankWolfeCounterexampleSys))
      (WithLp.toLp 2 ![-1, (0 : ℝ)]) := by
  have hempty : sectionAt (Set.range (polyEvalMap frankWolfeCounterexampleSys))
      (WithLp.toLp 2 ![-1, (0 : ℝ)]) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨x, rfl⟩, hle⟩
    have h0 : polyEvalMap frankWolfeCounterexampleSys x 0 ≤ -1 := hle 0
    have hnn : 0 ≤ polyEvalMap frankWolfeCounterexampleSys x 0 := by simp [sq_nonneg]
    linarith
  exact ⟨hempty, ⟨0, by simp [hempty]⟩⟩

/-- `frankWolfeCounterexampleSys` admits no Pareto solutions on $\mathbb{R}^2$. -/
theorem paretoSolutions_frankWolfeCounterexampleSys_eq_empty :
    paretoSolutions (polyEvalMap frankWolfeCounterexampleSys) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE] at hx
  let s : ℝ := (x 0 + 2 * x 1) / 3 - 1
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, s]
  have hle : euclidLE (polyEvalMap frankWolfeCounterexampleSys y)
      (polyEvalMap frankWolfeCounterexampleSys x) := by
    intro i; fin_cases i
    · simp [y, sq_nonneg]
    · simp only [Fin.mk_one, polyEvalMap_apply, frankWolfeCounterexampleSys_one, map_add, map_mul,
        eval_X, eval_C]
      change s + 2 * s ≤ x 0 + 2 * x 1
      dsimp [s]; linarith
  have heq : polyEvalMap frankWolfeCounterexampleSys y 1 =
      polyEvalMap frankWolfeCounterexampleSys x 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hx.2 y hle)
  simp only [polyEvalMap_apply, frankWolfeCounterexampleSys_one, map_add, map_mul, eval_X,
    eval_C] at heq
  change s + 2 * s = x 0 + 2 * x 1 at heq
  dsimp [s] at heq; linarith

/-- **Empty-section counterexample for $m = 2$**: `frankWolfeCounterexampleSys` is convenient and
Khovanskii non-degenerate at infinity and its image has a bounded (empty) section at $(-1, 0)$, yet
it has no Pareto solutions. -/
theorem corollary_4_3_empty_section_counterexample :
    IsConvenientSystem frankWolfeCounterexampleSys ∧
    IsKhovanskiiNondegenerateInf frankWolfeCounterexampleSys ∧
    (∃ tbar : EuclideanSpace ℝ (Fin 2),
      IsBoundedSection (Set.range (polyEvalMap frankWolfeCounterexampleSys)) tbar) ∧
    paretoSolutions (polyEvalMap frankWolfeCounterexampleSys) = ∅ :=
  ⟨isConvenientSystem_frankWolfeCounterexampleSys,
    isKhovanskiiNondegenerateInf_frankWolfeCounterexampleSys,
    ⟨WithLp.toLp 2 ![-1, 0], isBoundedSection_frankWolfeCounterexampleSys.2⟩,
    paretoSolutions_frankWolfeCounterexampleSys_eq_empty⟩

/-! #### Non-Degenerate Intended-Domain Witness ($n = 2, m = 2$) -/

/-- The non-convex vector polynomial system
$p(x_1, x_2) = (x_1^2 + x_2^2, x_1^3 + x_2^3)$ on $\mathbb{R}^2 \to \mathbb{R}^2$, which is
convenient, Khovanskii non-degenerate at infinity, not bounded from below, and admits a nonempty
bounded section at $(1, 1)$ with multiple distinct Pareto solutions. -/
noncomputable def intendedFrankWolfeSys : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 ^ 2 + X 1 ^ 2, X 0 ^ 3 + X 1 ^ 3]

theorem intendedFrankWolfeSys_def :
    intendedFrankWolfeSys =
      ![X 0 ^ 2 + X 1 ^ 2, (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) ℝ)] := rfl

@[simp, grind =] theorem intendedFrankWolfeSys_zero :
    intendedFrankWolfeSys 0 = X 0 ^ 2 + X 1 ^ 2 := rfl

@[simp, grind =] theorem intendedFrankWolfeSys_one :
    intendedFrankWolfeSys 1 = X 0 ^ 3 + X 1 ^ 3 := rfl

/-- `intendedFrankWolfeSys` is a convenient polynomial system. -/
theorem isConvenientSystem_intendedFrankWolfeSys : IsConvenientSystem intendedFrankWolfeSys := by
  intro i; fin_cases i
  · convert isConvenientPoly_binomial_fin2 (a := 1) (b := 1) (d := 2)
      one_ne_zero one_ne_zero (by decide) using 1
    simp
  · convert isConvenientPoly_binomial_fin2 (a := 1) (b := 1) (d := 3)
      one_ne_zero one_ne_zero (by decide) using 1
    simp

/-- `intendedFrankWolfeSys` is Khovanskii non-degenerate at infinity. -/
theorem isKhovanskiiNondegenerateInf_intendedFrankWolfeSys :
    IsKhovanskiiNondegenerateInf intendedFrankWolfeSys := by
  intro Δ hΔ x hx hzero
  obtain ⟨q, hΔq, -⟩ := hΔ.1.exists_weight_eq_sSup
  obtain ⟨-, -, hz0⟩ := eq_weight_and_eval_zero_of_quad_trinomial intendedFrankWolfeSys 0 0
    (by simp [intendedFrankWolfeSys_zero]) hΔ hΔq hx (hzero 0)
  simp only [intendedFrankWolfeSys_zero, map_add, map_pow, eval_X] at hz0
  linarith [sq_pos_of_ne_zero (hx 0), sq_pos_of_ne_zero (hx 1)]

/-- `polyEvalMap intendedFrankWolfeSys` is not bounded from below on $\mathbb{R}^2$. -/
theorem not_isBoundedFromBelow_intendedFrankWolfeSys :
    ¬ IsBoundedFromBelow (polyEvalMap intendedFrankWolfeSys) := by
  intro h
  obtain ⟨a, ha⟩ := isBoundedFromBelow_iff_euclidLE.mp h
  let r : ℝ := max (1 - a 1) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr_ge : 1 - a 1 ≤ r := le_max_left _ _
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r, 0]
  have hle : a 1 ≤ polyEvalMap intendedFrankWolfeSys x 1 := ha x 1
  have hval : polyEvalMap intendedFrankWolfeSys x 1 = -r ^ 3 := by simp [x]; ring
  have hpow : r ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 1)]
  linarith

/-- The target vector $(1, 1) \in \mathbb{R}^2$ lies in the image of
`polyEvalMap intendedFrankWolfeSys` (attained at $(1, 0)$). -/
theorem mem_range_intendedFrankWolfeSys :
    WithLp.toLp 2 ![1, (1 : ℝ)] ∈ Set.range (polyEvalMap intendedFrankWolfeSys) :=
  ⟨WithLp.toLp 2 ![1, 0], by ext i; fin_cases i <;> simp⟩

/-- The image section of `polyEvalMap intendedFrankWolfeSys` at $(1, 1)$ is bounded. -/
theorem isBoundedSection_intendedFrankWolfeSys :
    IsBoundedSection (Set.range (polyEvalMap intendedFrankWolfeSys))
      (WithLp.toLp 2 ![1, (1 : ℝ)]) := by
  rw [isBoundedSection_iff_euclidLE]
  refine ⟨WithLp.toLp 2 ![0, -2], ?_⟩
  rintro _ ⟨⟨x, rfl⟩, hle⟩ i
  have h0 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by simpa using hle 0
  fin_cases i
  · simp only [Fin.zero_eta, polyEvalMap_apply, intendedFrankWolfeSys_zero, map_add, map_pow,
      eval_X]
    change 0 ≤ x 0 ^ 2 + x 1 ^ 2; positivity
  · simp only [Fin.mk_one, polyEvalMap_apply, intendedFrankWolfeSys_one, map_add, map_pow,
      eval_X]
    change -2 ≤ x 0 ^ 3 + x 1 ^ 3
    have hx0_ge : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1)]
    have hx1_ge : -1 ≤ x 1 := by nlinarith [sq_nonneg (x 1 + 1), sq_nonneg (x 0)]
    have hc0 : -1 ≤ x 0 ^ 3 := by nlinarith [sq_nonneg (x 0 - 1 / 2)]
    have hc1 : -1 ≤ x 1 ^ 3 := by nlinarith [sq_nonneg (x 1 - 1 / 2)]
    linarith

/-- The origin $(0, 0) \in \mathbb{R}^2$ is a Pareto solution of `intendedFrankWolfeSys`. -/
theorem zero_mem_paretoSolutions_intendedFrankWolfeSys :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ paretoSolutions (polyEvalMap intendedFrankWolfeSys) := by
  rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE]
  refine ⟨subset_closure ⟨0, rfl⟩, fun x hle ↦ ?_⟩
  have h0 : x 0 ^ 2 + x 1 ^ 2 ≤ 0 := by simpa using hle 0
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- The point $(-1, 0) \in \mathbb{R}^2$ is also a Pareto solution of `intendedFrankWolfeSys`, with
distinct Pareto value $(1, -1)$. -/
theorem neg_e0_mem_paretoSolutions_intendedFrankWolfeSys :
    WithLp.toLp 2 ![-1, (0 : ℝ)] ∈ paretoSolutions (polyEvalMap intendedFrankWolfeSys) := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  rw [mem_paretoSolutions_iff, mem_paretoValues_iff_euclidLE]
  refine ⟨subset_closure ⟨xStar, rfl⟩, fun x hle ↦ ?_⟩
  have h0 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by simpa [xStar] using hle 0
  have h1 : x 0 ^ 3 + x 1 ^ 3 ≤ -1 := by
    have h1' := hle 1
    simp at h1'
    linarith
  have hx0_ge : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1)]
  have hx1_ge : -1 ≤ x 1 := by nlinarith [sq_nonneg (x 1 + 1), sq_nonneg (x 0)]
  have hsum_nn : 0 ≤ x 0 ^ 2 * (x 0 + 1) + x 1 ^ 2 * (x 1 + 1) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (sq_nonneg _) (by linarith))
  have h0_eq : x 0 ^ 2 + x 1 ^ 2 = 1 := by linarith
  have h1_eq : x 0 ^ 3 + x 1 ^ 3 = -1 := by linarith
  ext i; fin_cases i
  · simp [h0_eq]
  · simp [h1_eq]
    ring

/-- **Intended-domain joint satisfiability witness** for the Frank–Wolfe type Pareto existence
theorem: `intendedFrankWolfeSys` ($f(x_1, x_2) = (x_1^2 + x_2^2, x_1^3 + x_2^3)$ on
$\mathbb{R}^2 \to \mathbb{R}^2$) is convenient and Khovanskii non-degenerate at infinity, is not
bounded from below, admits a nonempty bounded section at $(1, 1) \in f(\mathbb{R}^2)$, and has a
nonempty multi-point set of Pareto solutions. -/
theorem intendedDomain_frankWolfe_witness :
    IsConvenientSystem intendedFrankWolfeSys ∧
    IsKhovanskiiNondegenerateInf intendedFrankWolfeSys ∧
    ¬ IsBoundedFromBelow (polyEvalMap intendedFrankWolfeSys) ∧
    WithLp.toLp 2 ![1, (1 : ℝ)] ∈ Set.range (polyEvalMap intendedFrankWolfeSys) ∧
    IsBoundedSection (Set.range (polyEvalMap intendedFrankWolfeSys))
      (WithLp.toLp 2 ![1, (1 : ℝ)]) ∧
    (paretoSolutions (polyEvalMap intendedFrankWolfeSys)).Nonempty :=
  ⟨isConvenientSystem_intendedFrankWolfeSys,
    isKhovanskiiNondegenerateInf_intendedFrankWolfeSys,
    not_isBoundedFromBelow_intendedFrankWolfeSys,
    mem_range_intendedFrankWolfeSys,
    isBoundedSection_intendedFrankWolfeSys,
    corollary_4_3_of_mem_range (by decide) isConvenientSystem_intendedFrankWolfeSys
      isKhovanskiiNondegenerateInf_intendedFrankWolfeSys
      ⟨WithLp.toLp 2 ![1, 1], mem_range_intendedFrankWolfeSys,
        isBoundedSection_intendedFrankWolfeSys⟩⟩

end FrankWolfeAndWitnesses

end Papers.arxiv_1611_07108
