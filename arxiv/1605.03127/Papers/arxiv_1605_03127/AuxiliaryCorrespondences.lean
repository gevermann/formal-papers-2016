module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche,
   "On the existence of solutions for a generalized strong vector quasi-equilibrium problem",
   arXiv:1605.03127 (v1), https://arxiv.org/abs/1605.03127. Original paper copyright (c) 2016
   Monica Patriche, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Auxiliary Correspondences, Cone Continuity, and Diagonal Existence Theorems

This module formalizes the foundational definitions and Section 2 auxiliary existence theorems for
set-valued correspondences from Monica Patriche, *On the existence of solutions for a generalized
strong vector quasi-equilibrium problem* (`arXiv:1605.03127v1`, Sections 1–2):

- Graphs (`Papers.arxiv_1605_03127.correspondenceGraph`) and graph-adherence correspondences
  (`Papers.arxiv_1605_03127.graphAdherence`), closedness of adherence graphs and fibers, closure
  inclusion $\mathrm{cl}\,T(x) \subseteq \overline{T}(x)$, and lower hemicontinuity of
  $\overline{T}$ when $\overline{T}(x) \subseteq \mathrm{cl}\,T(x)$ and $T$ has open lower
  sections.
- The generalized strong vector quasi-equilibrium problem solution predicate
  (`Papers.arxiv_1605_03127.IsGSVQEPSolution`).
- Upper and lower cone continuity (`Papers.arxiv_1605_03127.IsUpperConeContinuousAt`,
  `Papers.arxiv_1605_03127.IsUpperConeContinuous`,
  `Papers.arxiv_1605_03127.IsLowerConeContinuousAt`,
  `Papers.arxiv_1605_03127.IsLowerConeContinuous`) and proper cone quasi-convexity
  (`Papers.arxiv_1605_03127.IsProperlyConeQuasiconvex`).
- Yannelis–Prabhakar continuous selection for correspondences with nonempty convex values and open
  lower sections on paracompact Hausdorff spaces
  (`Papers.arxiv_1605_03127.exists_continuous_selection_of_hasOpenLowerSections`), proved via
  partitions of unity.
- Diagonal intersection, fixed-point disjointness, and decreasing open-neighborhood approximation
  theorems on nonempty compact convex subsets of Hausdorff locally convex real topological vector
  spaces (`Papers.arxiv_1605_03127.exists_mem_diag_of_openLower_convexUpper`,
  `Papers.arxiv_1605_03127.exists_fixedPt_disjoint_of_openLowerSections`,
  `Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_disjoint`,
  `Papers.arxiv_1605_03127.exists_fixedPt_disjoint_of_graphAdherence`,
  `Papers.arxiv_1605_03127.exists_diag_empty_of_convex_open`,
  `Papers.arxiv_1605_03127.exists_mem_diag_of_decreasing_open_approx`,
  `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_approx`, and
  `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_literal_approx`).

## Main declarations

- `Papers.arxiv_1605_03127.correspondenceGraph`, `Papers.arxiv_1605_03127.graphAdherence`,
  `Papers.arxiv_1605_03127.subset_graphAdherence`,
  `Papers.arxiv_1605_03127.closure_subset_graphAdherence`,
  `Papers.arxiv_1605_03127.correspondenceGraph_graphAdherence`,
  `Papers.arxiv_1605_03127.isClosed_correspondenceGraph_graphAdherence`,
  `Papers.arxiv_1605_03127.isClosed_graphAdherence_apply`,
  `Papers.arxiv_1605_03127.lowerHemicontinuous_graphAdherence_of_subset_closure`: correspondence
  graphs and graph adherence.
- `Papers.arxiv_1605_03127.IsGSVQEPSolution`: solution predicate for the generalized strong vector
  quasi-equilibrium problem.
- `Papers.arxiv_1605_03127.IsUpperConeContinuousAt`,
  `Papers.arxiv_1605_03127.IsUpperConeContinuous`,
  `Papers.arxiv_1605_03127.IsLowerConeContinuousAt`,
  `Papers.arxiv_1605_03127.IsLowerConeContinuous`,
  `Papers.arxiv_1605_03127.isLowerConeContinuous_neg_iff`,
  `Papers.arxiv_1605_03127.isLowerConeContinuous_neg_singleton`: upper and lower cone continuity.
- `Papers.arxiv_1605_03127.IsProperlyConeQuasiconvex`,
  `Papers.arxiv_1605_03127.isProperlyConeQuasiconvex_iff_of_convex`: proper cone quasi-convexity.
- `Papers.arxiv_1605_03127.exists_continuous_selection_of_hasOpenLowerSections`: Yannelis–Prabhakar
  continuous selection lemma.
- `Papers.arxiv_1605_03127.exists_mem_diag_of_openLower_convexUpper`,
  `Papers.arxiv_1605_03127.exists_fixedPt_disjoint_of_openLowerSections`,
  `Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_disjoint`,
  `Papers.arxiv_1605_03127.exists_fixedPt_disjoint_of_graphAdherence`,
  `Papers.arxiv_1605_03127.exists_diag_empty_of_convex_open`,
  `Papers.arxiv_1605_03127.exists_mem_diag_of_decreasing_open_approx`,
  `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_approx`,
  `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_literal_approx`: Section 2 auxiliary
  diagonal and fixed-point disjointness theorems.

## Source correspondence

Anchored to `arXiv:1605.03127v1` (`main.tex`, lines 66–374):

- Section 1 problem formulation (`main.tex` lines 66–71):
  `Papers.arxiv_1605_03127.IsGSVQEPSolution`, `Papers.arxiv_1605_03127.isGSVQEPSolution_def`,
  `Papers.arxiv_1605_03127.isGSVQEPSolution_iff`.
- Section 2 Lemma 1 (Yannelis–Prabhakar selection, `main.tex` lines 87–96):
  `Papers.arxiv_1605_03127.exists_continuous_selection_of_hasOpenLowerSections`.
- Section 2 graph adherence (`main.tex` lines 98–102):
  `Papers.arxiv_1605_03127.correspondenceGraph`, `Papers.arxiv_1605_03127.correspondenceGraph_def`,
  `Papers.arxiv_1605_03127.mem_correspondenceGraph_iff`,
  `Papers.arxiv_1605_03127.graphAdherence`, `Papers.arxiv_1605_03127.graphAdherence_def`,
  `Papers.arxiv_1605_03127.mem_graphAdherence_iff`,
  `Papers.arxiv_1605_03127.subset_graphAdherence`,
  `Papers.arxiv_1605_03127.closure_subset_graphAdherence`,
  `Papers.arxiv_1605_03127.correspondenceGraph_graphAdherence`,
  `Papers.arxiv_1605_03127.isClosed_correspondenceGraph_graphAdherence`,
  `Papers.arxiv_1605_03127.isClosed_graphAdherence_apply`,
  `Papers.arxiv_1605_03127.lowerHemicontinuous_graphAdherence_of_subset_closure`.
- Section 2 upper and lower $C$-continuity (`main.tex` lines 103–112):
  `Papers.arxiv_1605_03127.IsUpperConeContinuousAt`,
  `Papers.arxiv_1605_03127.isUpperConeContinuousAt_def`,
  `Papers.arxiv_1605_03127.isUpperConeContinuousAt_iff`,
  `Papers.arxiv_1605_03127.IsUpperConeContinuous`,
  `Papers.arxiv_1605_03127.isUpperConeContinuous_def`,
  `Papers.arxiv_1605_03127.isUpperConeContinuous_iff`,
  `Papers.arxiv_1605_03127.IsLowerConeContinuousAt`,
  `Papers.arxiv_1605_03127.isLowerConeContinuousAt_def`,
  `Papers.arxiv_1605_03127.isLowerConeContinuousAt_iff`,
  `Papers.arxiv_1605_03127.IsLowerConeContinuous`,
  `Papers.arxiv_1605_03127.isLowerConeContinuous_def`,
  `Papers.arxiv_1605_03127.isLowerConeContinuous_iff`,
  `Papers.arxiv_1605_03127.isLowerConeContinuous_neg_iff`,
  `Papers.arxiv_1605_03127.isLowerConeContinuous_neg_singleton`.
- Section 2 proper $C$-quasi-convexity (`main.tex` lines 116–123):
  `Papers.arxiv_1605_03127.IsProperlyConeQuasiconvex`,
  `Papers.arxiv_1605_03127.isProperlyConeQuasiconvex_def`,
  `Papers.arxiv_1605_03127.isProperlyConeQuasiconvex_iff`,
  `Papers.arxiv_1605_03127.isProperlyConeQuasiconvex_iff_of_convex`.
- Section 2 Theorem 1 (`main.tex` lines 128–159):
  `Papers.arxiv_1605_03127.exists_mem_diag_of_openLower_convexUpper`.
- Section 2 Theorem 2 (`main.tex` lines 163–205):
  `Papers.arxiv_1605_03127.exists_fixedPt_disjoint_of_openLowerSections`.
- Section 2 Theorem 3 (`main.tex` lines 211–239):
  `Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_disjoint`,
  `Papers.arxiv_1605_03127.exists_fixedPt_disjoint_of_graphAdherence`.
- Section 2 Corollary 1 (`main.tex` lines 242–256):
  `Papers.arxiv_1605_03127.exists_diag_empty_of_convex_open`.
- Section 2 Theorem 4 (`main.tex` lines 259–303):
  `Papers.arxiv_1605_03127.exists_mem_diag_of_decreasing_open_approx`.
- Section 2 Theorem 5 (`main.tex` lines 308–374):
  `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_approx`,
  `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_literal_approx`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for detailed notes and Lean counterexamples:

- In Theorem 4 condition d) (`main.tex` line 279, `arXiv:1605.03127v1`), the conclusion of the
  neighborhood approximation hypothesis is printed as $G_k \subseteq \mathcal{C}$ rather than
  $G_k \subseteq G$; the proof of Theorem 4 (`main.tex` line 296) and the application in Theorem 5
  condition c4) (`main.tex` line 341) use $G_k \subseteq G$, which is formalized in
  `Papers.arxiv_1605_03127.exists_mem_diag_of_decreasing_open_approx`.
- In Theorem 5 condition c) (`main.tex` line 325, `arXiv:1605.03127v1`), $U_k$ is introduced as
  $\{(x, y) \in X \times X : A(x) \cap P_k(x, y) = \emptyset\}$, whereas conditions c1)–c2),
  lines 354–360 of the proof, and Theorem 7 use
  $\overline{A}(x) \cap P_k(x, y) = \emptyset$. Both formulations are formalized here:
  `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_approx` uses $\overline{A}(x)$, and
  `Papers.arxiv_1605_03127.exists_adherenceFixedPt_disjoint_of_literal_approx` deduces the literal
  $A(x)$ statement as an immediate consequence via $A(x) \subseteq \overline{A}(x)$.
-/

public section

open scoped Pointwise Topology

namespace Papers.arxiv_1605_03127

section GraphAdherence

/-- The graph $\mathrm{Gr}\,T := \{(x, y) \in X \times Y \mid y \in T(x)\}$ of a set-valued
correspondence $T : X \to \mathcal{P}(Y)$. -/
@[expose] def correspondenceGraph {X Y : Type*} (T : X → Set Y) : Set (X × Y) :=
  {p : X × Y | p.2 ∈ T p.1}

/-- Definitional unfolding of `correspondenceGraph`. -/
lemma correspondenceGraph_def {X Y : Type*} (T : X → Set Y) :
    correspondenceGraph T = {p : X × Y | p.2 ∈ T p.1} :=
  rfl

@[simp, grind =]
lemma mem_correspondenceGraph_iff {X Y : Type*} {T : X → Set Y} {p : X × Y} :
    p ∈ correspondenceGraph T ↔ p.2 ∈ T p.1 :=
  Iff.rfl

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The graph-adherence correspondence $\overline{T} : X \to \mathcal{P}(Y)$ defined by
$\overline{T}(x) := \{y \in Y \mid (x, y) \in \mathrm{cl}_{X \times Y}(\mathrm{Gr}\,T)\}$. -/
@[expose] def graphAdherence (T : X → Set Y) (x : X) : Set Y :=
  {y : Y | (x, y) ∈ closure (correspondenceGraph T)}

/-- Definitional unfolding of `graphAdherence`. -/
lemma graphAdherence_def (T : X → Set Y) (x : X) :
    graphAdherence T x = {y : Y | (x, y) ∈ closure (correspondenceGraph T)} :=
  rfl

@[simp, grind =]
lemma mem_graphAdherence_iff {T : X → Set Y} {x : X} {y : Y} :
    y ∈ graphAdherence T x ↔ (x, y) ∈ closure (correspondenceGraph T) :=
  Iff.rfl

/-- Every fiber $T(x)$ of a correspondence is contained in its graph-adherence fiber
$\overline{T}(x)$. -/
lemma subset_graphAdherence {T : X → Set Y} {x : X} :
    T x ⊆ graphAdherence T x :=
  fun _ hy ↦ subset_closure hy

/-- Every fiber $\overline{T}(x)$ of `graphAdherence` is closed in $Y$. -/
lemma isClosed_graphAdherence_apply {T : X → Set Y} {x : X} :
    IsClosed (graphAdherence T x) :=
  isClosed_closure.preimage (continuous_const.prodMk continuous_id)

/-- For every correspondence $T : X \to \mathcal{P}(Y)$ between topological spaces and every
$x \in X$, the fiber closure satisfies $\mathrm{cl}\,T(x) \subseteq \overline{T}(x)$. -/
lemma closure_subset_graphAdherence {T : X → Set Y} {x : X} :
    closure (T x) ⊆ graphAdherence T x :=
  closure_minimal subset_graphAdherence isClosed_graphAdherence_apply

/-- The graph of the adherence correspondence $\overline{T}$ coincides with the closure of the
graph of $T$ in $X \times Y$. -/
@[simp]
lemma correspondenceGraph_graphAdherence {T : X → Set Y} :
    correspondenceGraph (graphAdherence T) = closure (correspondenceGraph T) :=
  rfl

/-- The graph of the adherence correspondence $\overline{T}$ is closed in $X \times Y$. -/
lemma isClosed_correspondenceGraph_graphAdherence {T : X → Set Y} :
    IsClosed (correspondenceGraph (graphAdherence T)) :=
  isClosed_closure

/-- If $T : X \to \mathcal{P}(Y)$ has open lower sections and satisfies
$\overline{T}(x) \subseteq \mathrm{cl}\,T(x)$ for every $x \in X$, then its graph-adherence
correspondence $\overline{T}$ is lower hemicontinuous. -/
theorem lowerHemicontinuous_graphAdherence_of_subset_closure {T : X → Set Y}
    (hT_open : HasOpenLowerSections T) (hsub : ∀ x : X, graphAdherence T x ⊆ closure (T x)) :
    LowerHemicontinuous (graphAdherence T) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  have heq : {x : X | (graphAdherence T x ∩ U).Nonempty} = {x : X | (T x ∩ U).Nonempty} := by
    ext x
    refine ⟨fun h ↦ ?_, fun h ↦ h.mono (Set.inter_subset_inter_left U subset_graphAdherence)⟩
    exact (closure_inter_open_nonempty_iff hU).mp (h.mono (Set.inter_subset_inter_left U (hsub x)))
  rw [heq]
  exact lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hT_open.lowerHemicontinuous U hU

end Topological

end GraphAdherence

section GSVQEP

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point $x^* \in X$ is a solution of the generalized strong vector quasi-equilibrium problem
associated with cone $C \subseteq Y$, constraint correspondence $A : X \to \mathcal{P}(X)$, and
bifunction/trifunction correspondence $F : X \times X \times X \to \mathcal{P}(Y)$ if
$x^* \in \overline{A}(x^*)$ and $F(u, x^*, z) \not\subseteq \mathrm{int}\,C$ for all
$u, z \in A(x^*)$. -/
@[expose] def IsGSVQEPSolution (C : Set Y) (A : X → Set X) (F : X × X × X → Set Y) (xStar : X) :
    Prop :=
  xStar ∈ graphAdherence A xStar ∧
    ∀ u ∈ A xStar, ∀ z ∈ A xStar, ¬ F (u, xStar, z) ⊆ interior C

/-- Definitional unfolding of `IsGSVQEPSolution`. -/
lemma isGSVQEPSolution_def (C : Set Y) (A : X → Set X) (F : X × X × X → Set Y) (xStar : X) :
    IsGSVQEPSolution C A F xStar ↔
      xStar ∈ graphAdherence A xStar ∧
        ∀ u ∈ A xStar, ∀ z ∈ A xStar, ¬ F (u, xStar, z) ⊆ interior C :=
  Iff.rfl

@[simp, grind =]
lemma isGSVQEPSolution_iff {C : Set Y} {A : X → Set X} {F : X × X × X → Set Y} {xStar : X} :
    IsGSVQEPSolution C A F xStar ↔
      xStar ∈ graphAdherence A xStar ∧
        ∀ u ∈ A xStar, ∀ z ∈ A xStar, ¬ F (u, xStar, z) ⊆ interior C :=
  Iff.rfl

end GSVQEP

section ConeContinuity

variable {α Y : Type*} [TopologicalSpace α] [AddCommGroup Y] [TopologicalSpace Y]

/-- A correspondence $T : \alpha \to \mathcal{P}(Y)$ into a topological additive group $Y$ is upper
$C$-continuous at $x_0 \in \alpha$ if for every neighborhood $U$ of $0 \in Y$ there exists a
neighborhood $V$ of $x_0$ such that $T(x) \subseteq T(x_0) + U + C$ for all $x \in V$. -/
@[expose] def IsUpperConeContinuousAt (C : Set Y) (T : α → Set Y) (x₀ : α) : Prop :=
  ∀ U ∈ 𝓝 (0 : Y), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, T x ⊆ T x₀ + U + C

/-- Definitional unfolding of `IsUpperConeContinuousAt`. -/
lemma isUpperConeContinuousAt_def (C : Set Y) (T : α → Set Y) (x₀ : α) :
    IsUpperConeContinuousAt C T x₀ ↔
      ∀ U ∈ 𝓝 (0 : Y), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, T x ⊆ T x₀ + U + C :=
  Iff.rfl

@[simp, grind =]
lemma isUpperConeContinuousAt_iff {C : Set Y} {T : α → Set Y} {x₀ : α} :
    IsUpperConeContinuousAt C T x₀ ↔
      ∀ U ∈ 𝓝 (0 : Y), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, T x ⊆ T x₀ + U + C :=
  Iff.rfl

/-- A correspondence $T : \alpha \to \mathcal{P}(Y)$ is upper $C$-continuous if it is upper
$C$-continuous at every point $x_0 \in \alpha$. -/
@[expose] def IsUpperConeContinuous (C : Set Y) (T : α → Set Y) : Prop :=
  ∀ x₀ : α, IsUpperConeContinuousAt C T x₀

/-- Definitional unfolding of `IsUpperConeContinuous`. -/
lemma isUpperConeContinuous_def (C : Set Y) (T : α → Set Y) :
    IsUpperConeContinuous C T ↔ ∀ x₀ : α, IsUpperConeContinuousAt C T x₀ :=
  Iff.rfl

@[simp, grind =]
lemma isUpperConeContinuous_iff {C : Set Y} {T : α → Set Y} :
    IsUpperConeContinuous C T ↔ ∀ x₀ : α, IsUpperConeContinuousAt C T x₀ :=
  Iff.rfl

/-- A correspondence $T : \alpha \to \mathcal{P}(Y)$ into a topological additive group $Y$ is lower
$C$-continuous at $x_0 \in \alpha$ if for every neighborhood $U$ of $0 \in Y$ there exists a
neighborhood $V$ of $x_0$ such that $T(x_0) \subseteq T(x) + U - C$ for all $x \in V$. -/
@[expose] def IsLowerConeContinuousAt (C : Set Y) (T : α → Set Y) (x₀ : α) : Prop :=
  ∀ U ∈ 𝓝 (0 : Y), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, T x₀ ⊆ T x + U - C

/-- Definitional unfolding of `IsLowerConeContinuousAt`. -/
lemma isLowerConeContinuousAt_def (C : Set Y) (T : α → Set Y) (x₀ : α) :
    IsLowerConeContinuousAt C T x₀ ↔
      ∀ U ∈ 𝓝 (0 : Y), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, T x₀ ⊆ T x + U - C :=
  Iff.rfl

@[simp, grind =]
lemma isLowerConeContinuousAt_iff {C : Set Y} {T : α → Set Y} {x₀ : α} :
    IsLowerConeContinuousAt C T x₀ ↔
      ∀ U ∈ 𝓝 (0 : Y), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, T x₀ ⊆ T x + U - C :=
  Iff.rfl

/-- A correspondence $T : \alpha \to \mathcal{P}(Y)$ is lower $C$-continuous if it is lower
$C$-continuous at every point $x_0 \in \alpha$. -/
@[expose] def IsLowerConeContinuous (C : Set Y) (T : α → Set Y) : Prop :=
  ∀ x₀ : α, IsLowerConeContinuousAt C T x₀

/-- Definitional unfolding of `IsLowerConeContinuous`. -/
lemma isLowerConeContinuous_def (C : Set Y) (T : α → Set Y) :
    IsLowerConeContinuous C T ↔ ∀ x₀ : α, IsLowerConeContinuousAt C T x₀ :=
  Iff.rfl

@[simp, grind =]
lemma isLowerConeContinuous_iff {C : Set Y} {T : α → Set Y} :
    IsLowerConeContinuous C T ↔ ∀ x₀ : α, IsLowerConeContinuousAt C T x₀ :=
  Iff.rfl

/-- Lower $(-C)$-continuity of $T : \alpha \to \mathcal{P}(Y)$ is equivalent to requiring that for
every $x_0 \in \alpha$ and neighborhood $U$ of $0 \in Y$, there exists $V \in \mathcal{N}(x_0)$
with $T(x_0) \subseteq T(x) + U + C$ for all $x \in V$. -/
lemma isLowerConeContinuous_neg_iff {C : Set Y} {T : α → Set Y} :
    IsLowerConeContinuous (-C) T ↔
      ∀ (x₀ : α), ∀ U ∈ 𝓝 (0 : Y), ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, T x₀ ⊆ T x + U + C := by
  simp only [isLowerConeContinuous_iff, isLowerConeContinuousAt_iff, sub_neg_eq_add]

/-- If $Y$ is a topological additive group, $0 \in C$, and $f : \alpha \to Y$ is continuous, then
the singleton correspondence $x \mapsto \{f(x)\}$ is lower $(-C)$-continuous. -/
theorem isLowerConeContinuous_neg_singleton [IsTopologicalAddGroup Y]
    {C : Set Y} {f : α → Y} (hf : Continuous f) (h0C : (0 : Y) ∈ C) :
    IsLowerConeContinuous (-C) (fun x ↦ {f x}) := by
  rw [isLowerConeContinuous_neg_iff]
  intro x₀ U hU
  have hpre : (fun x : α ↦ f x₀ - f x) ⁻¹' U ∈ 𝓝 x₀ :=
    (continuous_const.sub hf).continuousAt (by simpa using hU)
  refine ⟨(fun x : α ↦ f x₀ - f x) ⁻¹' U, hpre, fun x hx ↦ ?_⟩
  rw [Set.singleton_subset_iff]
  have hmem : f x + (f x₀ - f x) + 0 ∈ ({f x} : Set Y) + U + C :=
    Set.add_mem_add (Set.add_mem_add (Set.mem_singleton (f x)) hx) h0C
  simpa [add_sub_cancel] using hmem

end ConeContinuity

section ProperConeQuasiconvexity

variable {E Y : Type*} [AddCommMonoid E] [Module ℝ E] [Add Y]

/-- A correspondence $T : X \to \mathcal{P}(Y)$ defined on a subset $X \subseteq E$ of a real
module is properly $C$-quasi-convex if for all $x_1, x_2 \in X$, $t \in [0, 1]$, and $z \in X$ with
$z = t x_1 + (1 - t) x_2$, either $T(x_1) \subseteq T(z) + C$ or $T(x_2) \subseteq T(z) + C$. -/
@[expose] def IsProperlyConeQuasiconvex (X : Set E) (C : Set Y) (T : X → Set Y) : Prop :=
  ∀ (x₁ x₂ : X) (t : ℝ), t ∈ Set.Icc 0 1 →
    ∀ z : X, (z : E) = t • (x₁ : E) + (1 - t) • (x₂ : E) →
      T x₁ ⊆ T z + C ∨ T x₂ ⊆ T z + C

/-- Definitional unfolding of `IsProperlyConeQuasiconvex`. -/
lemma isProperlyConeQuasiconvex_def (X : Set E) (C : Set Y) (T : X → Set Y) :
    IsProperlyConeQuasiconvex X C T ↔
      ∀ (x₁ x₂ : X) (t : ℝ), t ∈ Set.Icc 0 1 →
        ∀ z : X, (z : E) = t • (x₁ : E) + (1 - t) • (x₂ : E) →
          T x₁ ⊆ T z + C ∨ T x₂ ⊆ T z + C :=
  Iff.rfl

@[simp, grind =]
lemma isProperlyConeQuasiconvex_iff {X : Set E} {C : Set Y} {T : X → Set Y} :
    IsProperlyConeQuasiconvex X C T ↔
      ∀ (x₁ x₂ : X) (t : ℝ), t ∈ Set.Icc 0 1 →
        ∀ z : X, (z : E) = t • (x₁ : E) + (1 - t) • (x₂ : E) →
          T x₁ ⊆ T z + C ∨ T x₂ ⊆ T z + C :=
  Iff.rfl

/-- When $X \subseteq E$ is convex, proper $C$-quasi-convexity of $T : X \to \mathcal{P}(Y)$ is
equivalent to requiring $T(x_1) \subseteq T(t x_1 + (1 - t) x_2) + C$ or
$T(x_2) \subseteq T(t x_1 + (1 - t) x_2) + C$ for all $x_1, x_2 \in X$ and $t \in [0, 1]$. -/
lemma isProperlyConeQuasiconvex_iff_of_convex {X : Set E} {C : Set Y} {T : X → Set Y}
    (hX : Convex ℝ X) :
    IsProperlyConeQuasiconvex X C T ↔
      ∀ (x₁ x₂ : X) (t : ℝ) (ht : t ∈ Set.Icc 0 1),
        T x₁ ⊆
            T ⟨t • (x₁ : E) + (1 - t) • (x₂ : E),
              hX x₁.2 x₂.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)⟩ + C ∨
          T x₂ ⊆
            T ⟨t • (x₁ : E) + (1 - t) • (x₂ : E),
              hX x₁.2 x₂.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)⟩ + C := by
  refine ⟨fun h x₁ x₂ t ht ↦ h x₁ x₂ t ht _ rfl, fun h x₁ x₂ t ht z hz ↦ ?_⟩
  have hzeq : z = ⟨t • (x₁ : E) + (1 - t) • (x₂ : E),
      hX x₁.2 x₂.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)⟩ :=
    Subtype.ext hz
  rw [hzeq]
  exact h x₁ x₂ t ht

end ProperConeQuasiconvexity

section ContinuousSelection

/-- Yannelis–Prabhakar continuous selection theorem: every correspondence $T : X \to \mathcal{P}(Y)$
from a paracompact Hausdorff space $X$ into a real topological vector space $Y$ with nonempty
convex values and open lower sections admits a continuous selection $f : X \to Y$ satisfying
$f(x) \in T(x)$ for all $x \in X$. -/
theorem exists_continuous_selection_of_hasOpenLowerSections {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul ℝ Y]
    {T : X → Set Y} (hT_ne : ∀ x : X, (T x).Nonempty)
    (hT_conv : ∀ x : X, Convex ℝ (T x)) (hT_open : HasOpenLowerSections T) :
    ∃ f : X → Y, Continuous f ∧ ∀ x : X, f x ∈ T x := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hT_conv fun x ↦
    let ⟨c, hc⟩ := hT_ne x
    ⟨c, hT_open x c hc⟩
  exact ⟨g, g.continuous, hg⟩

end ContinuousSelection

section AuxiliaryExistenceTheorems

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, and let $\mathcal{C} \subseteq X \times X$ have open lower sections
$\{x \in X \mid (x, y) \in \mathcal{C}\}$ for every $y \in X$ and nonempty convex upper sections
$\{y \in X \mid (x, y) \in \mathcal{C}\}$ for every $x \in X$. Then there exists $x^* \in X$ such
that $(x^*, x^*) \in \mathcal{C}$. -/
theorem exists_mem_diag_of_openLower_convexUpper {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {𝒞 : Set (X × X)} (ha : ∀ y : X, IsOpen {x : X | (x, y) ∈ 𝒞})
    (hb_conv : ∀ x : X, Convex ℝ (Subtype.val '' {y : X | (x, y) ∈ 𝒞}))
    (hb_ne : ∀ x : X, {y : X | (x, y) ∈ 𝒞}.Nonempty) :
    ∃ xStar : X, (xStar, xStar) ∈ 𝒞 := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_compact
  have : Nonempty X := hX_ne.to_subtype
  let T : X → Set E := fun x ↦ Subtype.val '' {y : X | (x, y) ∈ 𝒞}
  have hT_ne : ∀ x : X, (T x).Nonempty := fun x ↦ (hb_ne x).image Subtype.val
  have hT_open : HasOpenLowerSections T := by
    rw [hasOpenLowerSections_iff_isOpen]
    intro z
    by_cases hz : z ∈ X
    · have heq : {x : X | z ∈ T x} = {x : X | (x, ⟨z, hz⟩) ∈ 𝒞} := by
        ext x
        refine ⟨fun ⟨y, hy𝒞, hyz⟩ ↦ ?_, fun hx𝒞 ↦ ⟨⟨z, hz⟩, hx𝒞, rfl⟩⟩
        have hy : y = ⟨z, hz⟩ := Subtype.ext hyz
        exact hy ▸ hy𝒞
      rw [heq]
      exact ha ⟨z, hz⟩
    · have heq : {x : X | z ∈ T x} = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨y, -, hyz⟩
        exact hz (hyz ▸ y.2)
      rw [heq]
      exact isOpen_empty
  obtain ⟨g, hg_cont, hg_mem⟩ :=
    exists_continuous_selection_of_hasOpenLowerSections hT_ne hb_conv hT_open
  have hgX : ∀ x : X, g x ∈ X := by
    intro x
    rcases hg_mem x with ⟨y, -, hy_eq⟩
    exact hy_eq ▸ y.2
  let f : X → X := fun x ↦ ⟨g x, hgX x⟩
  have hf_cont : Continuous f := hg_cont.subtype_mk hgX
  have hconv_univ : Convex ℝ (Subtype.val '' (Set.univ : Set X)) := by
    rwa [Set.image_univ, Subtype.range_coe]
  obtain ⟨xStar, -, hxFix⟩ := exists_isFixedPt_of_continuousOn_injOn
    (Set.univ_nonempty (α := X)) isCompact_univ continuous_subtype_val.continuousOn
    Subtype.coe_injective.injOn hconv_univ hf_cont.continuousOn (Set.mapsTo_univ f Set.univ)
  rcases hg_mem xStar with ⟨y, hy𝒞, hy_eq⟩
  have hy_xStar : y = xStar := Subtype.ext (hy_eq.trans (congrArg Subtype.val hxFix))
  exact ⟨xStar, hy_xStar ▸ hy𝒞⟩

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, and let $A : X \to \mathcal{P}(X)$ and $P : X \times X \to \mathcal{P}(X)$ be
correspondences such that $A$ has convex values and open lower sections, while for every $x \in X$
the set $\{y \in X \mid A(x) \cap P(x, y) = \emptyset\}$ is convex and meets $A(x)$, and for every
$y \in X$ the set $\{x \in X \mid A(x) \cap P(x, y) = \emptyset\}$ is open. Then there exists
$x^* \in X$ with $x^* \in A(x^*)$ and $A(x^*) \cap P(x^*, x^*) = \emptyset$. -/
theorem exists_fixedPt_disjoint_of_openLowerSections {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {A : X → Set X} {P : X × X → Set X}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (hb : ∀ x : X, ({y : X | A x ∩ P (x, y) = ∅} ∩ A x).Nonempty)
    (hc : ∀ x : X, Convex ℝ (Subtype.val '' {y : X | A x ∩ P (x, y) = ∅}))
    (hd : ∀ y : X, IsOpen {x : X | A x ∩ P (x, y) = ∅}) :
    ∃ xStar : X, xStar ∈ A xStar ∧ A xStar ∩ P (xStar, xStar) = ∅ := by
  let 𝒞 : Set (X × X) := {p : X × X | A p.1 ∩ P p = ∅} ∩ correspondenceGraph A
  have h_lower : ∀ y : X, IsOpen {x : X | (x, y) ∈ 𝒞} := fun y ↦
    (hd y).inter (hasOpenLowerSections_iff_isOpen.mp ha_open y)
  have h_upper_conv : ∀ x : X, Convex ℝ (Subtype.val '' {y : X | (x, y) ∈ 𝒞}) := by
    intro x
    change Convex ℝ (Subtype.val '' ({y : X | A x ∩ P (x, y) = ∅} ∩ A x))
    rw [Set.image_inter Subtype.coe_injective]
    exact (hc x).inter (ha_conv x)
  obtain ⟨xStar, hxStar⟩ := exists_mem_diag_of_openLower_convexUpper
    hX_ne hX_conv hX_compact h_lower h_upper_conv hb
  exact ⟨xStar, hxStar.2, hxStar.1⟩

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, and let $A : X \to \mathcal{P}(X)$ and $P : X \times X \to \mathcal{P}(X)$ be
correspondences such that $A$ has convex values and open lower sections, while for every $x \in X$
the set $\{y \in X \mid \overline{A}(x) \cap P(x, y) = \emptyset\}$ is convex and meets $A(x)$, and
for every $y \in X$ the set $\{x \in X \mid \overline{A}(x) \cap P(x, y) = \emptyset\}$ is open.
Then there exists $x^* \in X$ with $x^* \in A(x^*)$ and
$\overline{A}(x^*) \cap P(x^*, x^*) = \emptyset$. -/
theorem exists_fixedPt_graphAdherence_disjoint {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {A : X → Set X} {P : X × X → Set X}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (hb : ∀ x : X, ({y : X | graphAdherence A x ∩ P (x, y) = ∅} ∩ A x).Nonempty)
    (hc : ∀ x : X, Convex ℝ (Subtype.val '' {y : X | graphAdherence A x ∩ P (x, y) = ∅}))
    (hd : ∀ y : X, IsOpen {x : X | graphAdherence A x ∩ P (x, y) = ∅}) :
    ∃ xStar : X, xStar ∈ A xStar ∧ graphAdherence A xStar ∩ P (xStar, xStar) = ∅ := by
  classical
  let P' : X × X → Set X := fun p ↦ if graphAdherence A p.1 ∩ P p = ∅ then ∅ else Set.univ
  have hA_ne : ∀ x : X, A x ≠ ∅ := fun x ↦ ((hb x).mono Set.inter_subset_right).ne_empty
  have heq : ∀ x y : X, (A x ∩ P' (x, y) = ∅) ↔ (graphAdherence A x ∩ P (x, y) = ∅) := by
    intro x y
    by_cases h : graphAdherence A x ∩ P (x, y) = ∅
    · simp [P', h]
    · simp [P', h, hA_ne x]
  obtain ⟨xStar, hxA, hdisj⟩ := exists_fixedPt_disjoint_of_openLowerSections (P := P')
    hX_ne hX_conv hX_compact ha_conv ha_open (by simpa only [heq] using hb)
    (by simpa only [heq] using hc) (by simpa only [heq] using hd)
  exact ⟨xStar, hxA, (heq xStar xStar).mp hdisj⟩

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, and let $A : X \to \mathcal{P}(X)$ and $P : X \times X \to \mathcal{P}(X)$ be
correspondences such that $A$ has convex values and open lower sections, while for every $x \in X$
the set $\{y \in X \mid \overline{A}(x) \cap P(x, y) = \emptyset\}$ is convex and meets $A(x)$, and
for every $y \in X$ the set $\{x \in X \mid \overline{A}(x) \cap P(x, y) = \emptyset\}$ is open.
Then there exists $x^* \in X$ with $x^* \in A(x^*)$ and $A(x^*) \cap P(x^*, x^*) = \emptyset$. -/
theorem exists_fixedPt_disjoint_of_graphAdherence {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {A : X → Set X} {P : X × X → Set X}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (hb : ∀ x : X, ({y : X | graphAdherence A x ∩ P (x, y) = ∅} ∩ A x).Nonempty)
    (hc : ∀ x : X, Convex ℝ (Subtype.val '' {y : X | graphAdherence A x ∩ P (x, y) = ∅}))
    (hd : ∀ y : X, IsOpen {x : X | graphAdherence A x ∩ P (x, y) = ∅}) :
    ∃ xStar : X, xStar ∈ A xStar ∧ A xStar ∩ P (xStar, xStar) = ∅ := by
  obtain ⟨xStar, hxA, hdisj⟩ :=
    exists_fixedPt_graphAdherence_disjoint hX_ne hX_conv hX_compact ha_conv ha_open hb hc hd
  exact ⟨xStar, hxA,
    Set.eq_empty_of_subset (Set.inter_subset_inter_left _ subset_graphAdherence) hdisj⟩

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, and let $P : X \times X \to \mathcal{P}(X)$ satisfy that
$\{y \in X \mid P(x, y) = \emptyset\}$ is nonempty and convex for every $x \in X$ and
$\{x \in X \mid P(x, y) = \emptyset\}$ is open for every $y \in X$. Then there exists $x^* \in X$
such that $P(x^*, x^*) = \emptyset$. -/
theorem exists_diag_empty_of_convex_open {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {P : X × X → Set X} (ha_ne : ∀ x : X, {y : X | P (x, y) = ∅}.Nonempty)
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' {y : X | P (x, y) = ∅}))
    (hb : ∀ y : X, IsOpen {x : X | P (x, y) = ∅}) :
    ∃ xStar : X, P (xStar, xStar) = ∅ :=
  exists_mem_diag_of_openLower_convexUpper (𝒞 := {p : X × X | P p = ∅})
    hX_ne hX_conv hX_compact hb ha_conv ha_ne

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, let $\mathcal{C} \subseteq X \times X$ be closed, and let
$(G_k)_{k \in \mathbb{N}^+}$ be a decreasing sequence of subsets of $X \times X$ having open lower
sections and nonempty convex upper sections such that every open neighborhood $O \supseteq
\mathcal{C}$ contains $G_k$ for some $k \in \mathbb{N}^+$. Then there exists $x^* \in X$ with
$(x^*, x^*) \in \mathcal{C}$. -/
theorem exists_mem_diag_of_decreasing_open_approx {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {𝒞 : Set (X × X)} (h𝒞_closed : IsClosed 𝒞) {G : ℕ+ → Set (X × X)}
    (ha : ∀ (k : ℕ+) (y : X), IsOpen {x : X | (x, y) ∈ G k})
    (hb_conv : ∀ (k : ℕ+) (x : X), Convex ℝ (Subtype.val '' {y : X | (x, y) ∈ G k}))
    (hb_ne : ∀ (k : ℕ+) (x : X), {y : X | (x, y) ∈ G k}.Nonempty)
    (hc : ∀ k : ℕ+, G (k + 1) ⊆ G k)
    (hd : ∀ O : Set (X × X), IsOpen O → 𝒞 ⊆ O → ∃ k : ℕ+, G k ⊆ O) :
    ∃ xStar : X, (xStar, xStar) ∈ 𝒞 := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_compact
  choose xk hxk using fun k : ℕ+ ↦
    exists_mem_diag_of_openLower_convexUpper hX_ne hX_conv hX_compact (ha k) (hb_conv k) (hb_ne k)
  have hG_anti : Antitone (fun n : ℕ ↦ G n.succPNat) :=
    antitone_nat_of_succ_le fun n ↦ hc n.succPNat
  let xseq : ℕ → X := fun n ↦ xk n.succPNat
  obtain ⟨xStar, -, hxStar_cl⟩ :=
    isCompact_univ.exists_clusterPt (f := Filter.map xseq Filter.atTop)
      (Filter.le_principal_iff.mpr Filter.univ_mem)
  refine ⟨xStar, ?_⟩
  by_contra hnot
  obtain ⟨O, W, hO_open, hW_open, h𝒞O, hxW, hdisj⟩ :=
    h𝒞_closed.isCompact.separation_of_notMem hnot
  obtain ⟨k₁, hk₁⟩ := hd O hO_open h𝒞O
  have hxk_O : ∀ᶠ n : ℕ in Filter.atTop, (xseq n, xseq n) ∈ O := by
    refine Filter.eventually_atTop.mpr ⟨k₁.natPred, fun n hn ↦ hk₁ ?_⟩
    have hk₁_eq : k₁.natPred.succPNat = k₁ := Subtype.ext (PNat.natPred_add_one k₁)
    rw [← hk₁_eq]
    exact hG_anti hn (hxk n.succPNat)
  have hdiag_cont : Continuous (fun x : X ↦ (x, x)) := continuous_id.prodMk continuous_id
  have hpreW_open : IsOpen ((fun x : X ↦ (x, x)) ⁻¹' W) := hW_open.preimage hdiag_cont
  have hfreq_W : ∃ᶠ n : ℕ in Filter.atTop, (xseq n, xseq n) ∈ W := by
    rw [ClusterPt, Filter.inf_neBot_iff_frequently_left] at hxStar_cl
    exact hxStar_cl (hpreW_open.mem_nhds hxW)
  obtain ⟨n, hnW, hnO⟩ := (hfreq_W.and_eventually hxk_O).exists
  exact Set.disjoint_left.mp hdisj hnO hnW

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, let $A : X \to \mathcal{P}(X)$ have convex values and open lower sections, let
$P : X \times X \to \mathcal{P}(X)$ be such that
$\{(x, y) \in X \times X \mid \overline{A}(x) \cap P(x, y) = \emptyset\}$ is closed, and let
$(P_k)_{k \in \mathbb{N}^+}$ be an increasing sequence of correspondences approximating the
disjointness locus on $\mathrm{Gr}\,\overline{A}$ via
$\{(x, y) \in X \times X \mid \overline{A}(x) \cap P_k(x, y) = \emptyset\} \cap \mathrm{Gr}\,A$
with convex upper sections meeting $A(x)$ and open lower sections. Then there exists $x^* \in X$
satisfying $x^* \in \overline{A}(x^*)$ and $A(x^*) \cap P(x^*, x^*) = \emptyset$. -/
theorem exists_adherenceFixedPt_disjoint_of_approx {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {A : X → Set X} {P : X × X → Set X}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (hb_closed : IsClosed {p : X × X | graphAdherence A p.1 ∩ P p = ∅})
    {Pseq : ℕ+ → X × X → Set X}
    (hc1_conv : ∀ (k : ℕ+) (x : X),
      Convex ℝ (Subtype.val '' {y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅}))
    (hc1_ne : ∀ (k : ℕ+) (x : X),
      ({y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅} ∩ A x).Nonempty)
    (hc2 : ∀ (k : ℕ+) (y : X), IsOpen {x : X | graphAdherence A x ∩ Pseq k (x, y) = ∅})
    (hc3 : ∀ (k : ℕ+) (p : X × X), Pseq k p ⊆ Pseq (k + 1) p)
    (hc4 : ∀ O : Set (X × X), IsOpen O →
      ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
        correspondenceGraph (graphAdherence A)) ⊆ O →
      ∃ k : ℕ+, ({p : X × X | graphAdherence A p.1 ∩ Pseq k p = ∅} ∩
        correspondenceGraph A) ⊆ O) :
    ∃ xStar : X, xStar ∈ graphAdherence A xStar ∧ A xStar ∩ P (xStar, xStar) = ∅ := by
  let 𝒞 : Set (X × X) :=
    {p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩ correspondenceGraph (graphAdherence A)
  let G : ℕ+ → Set (X × X) := fun k ↦
    {p : X × X | graphAdherence A p.1 ∩ Pseq k p = ∅} ∩ correspondenceGraph A
  have h𝒞_closed : IsClosed 𝒞 := hb_closed.inter isClosed_correspondenceGraph_graphAdherence
  have hG_lower : ∀ (k : ℕ+) (y : X), IsOpen {x : X | (x, y) ∈ G k} := fun k y ↦
    (hc2 k y).inter (hasOpenLowerSections_iff_isOpen.mp ha_open y)
  have hG_conv : ∀ (k : ℕ+) (x : X), Convex ℝ (Subtype.val '' {y : X | (x, y) ∈ G k}) := by
    intro k x
    change Convex ℝ (Subtype.val '' ({y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅} ∩ A x))
    rw [Set.image_inter Subtype.coe_injective]
    exact (hc1_conv k x).inter (ha_conv x)
  have hG_dec : ∀ k : ℕ+, G (k + 1) ⊆ G k := fun k p hp ↦
    ⟨Set.eq_empty_of_subset (Set.inter_subset_inter_right _ (hc3 k p)) hp.1, hp.2⟩
  obtain ⟨xStar, hxStar⟩ := exists_mem_diag_of_decreasing_open_approx
    hX_ne hX_conv hX_compact h𝒞_closed hG_lower hG_conv hc1_ne hG_dec hc4
  exact ⟨xStar, hxStar.2,
    Set.eq_empty_of_subset (Set.inter_subset_inter_left _ subset_graphAdherence) hxStar.1⟩

/-- Variant of `exists_adherenceFixedPt_disjoint_of_approx` in which the open-neighborhood
approximation condition uses $\{(x, y) \in X \times X \mid A(x) \cap P_k(x, y) = \emptyset\} \cap
\mathrm{Gr}\,A \subseteq O$. -/
theorem exists_adherenceFixedPt_disjoint_of_literal_approx {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {A : X → Set X} {P : X × X → Set X}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (hb_closed : IsClosed {p : X × X | graphAdherence A p.1 ∩ P p = ∅})
    {Pseq : ℕ+ → X × X → Set X}
    (hc1_conv : ∀ (k : ℕ+) (x : X),
      Convex ℝ (Subtype.val '' {y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅}))
    (hc1_ne : ∀ (k : ℕ+) (x : X),
      ({y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅} ∩ A x).Nonempty)
    (hc2 : ∀ (k : ℕ+) (y : X), IsOpen {x : X | graphAdherence A x ∩ Pseq k (x, y) = ∅})
    (hc3 : ∀ (k : ℕ+) (p : X × X), Pseq k p ⊆ Pseq (k + 1) p)
    (hc4 : ∀ O : Set (X × X), IsOpen O →
      ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
        correspondenceGraph (graphAdherence A)) ⊆ O →
      ∃ k : ℕ+, ({p : X × X | A p.1 ∩ Pseq k p = ∅} ∩
        correspondenceGraph A) ⊆ O) :
    ∃ xStar : X, xStar ∈ graphAdherence A xStar ∧ A xStar ∩ P (xStar, xStar) = ∅ := by
  refine exists_adherenceFixedPt_disjoint_of_approx hX_ne hX_conv hX_compact ha_conv ha_open
    hb_closed hc1_conv hc1_ne hc2 hc3 fun O hO h𝒞O ↦ ?_
  obtain ⟨k, hk⟩ := hc4 O hO h𝒞O
  refine ⟨k, fun p hp ↦ hk ⟨?_, hp.2⟩⟩
  exact Set.eq_empty_of_subset (Set.inter_subset_inter_left _ subset_graphAdherence) hp.1

end AuxiliaryExistenceTheorems

end Papers.arxiv_1605_03127
