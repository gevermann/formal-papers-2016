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

public import Papers.arxiv_1605_03127.AuxiliaryCorrespondences

import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Existence Theorems for Generalized Strong Vector Quasi-Equilibrium Problems

This module formalizes the Section 3 main existence results for generalized strong vector
quasi-equilibrium problems (GSVQEP) from Monica Patriche, *On the existence of solutions for a
generalized strong vector quasi-equilibrium problem* (`arXiv:1605.03127v1`, lines 376–627),
together with an interior-shift approximation theorem under upper hemicontinuity and a concrete
two-dimensional Pareto equilibrium benchmark on the unit square:

- Topological and convex sublocus lemmas for lower $(-C)$-continuous, properly $C$-quasi-convex,
  and upper hemicontinuous correspondences
  (`Papers.arxiv_1605_03127.subset_closed_of_forall_nhds_zero_add`,
  `Papers.arxiv_1605_03127.convex_disjoint_graphAdherence_coneSublocus`,
  `Papers.arxiv_1605_03127.isClosed_coneSublocus_of_isLowerConeContinuous_neg`,
  `Papers.arxiv_1605_03127.isOpen_disjoint_graphAdherence_coneSublocus`, and
  `Papers.arxiv_1605_03127.isClosed_nonInterior_locus`).
- Existence of fixed-point GSVQEP solutions under lower $(-C)$-continuity in $(u, z)$ and proper
  $C$-quasi-convexity in $y$
  (`Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_not_subset_cone` and
  `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex`).
- Existence of GSVQEP solutions via approximating sequences of correspondences without convexity
  assumptions on $F$ (`Papers.arxiv_1605_03127.exists_isGSVQEPSolution_of_approx`).
- Existence of GSVQEP solutions under the literal interior non-inclusion hypothesis of Theorem 6
  when $C$ is a closed convex cone with nonempty interior, $\overline{A}$ is lower hemicontinuous,
  and $F$ is upper hemicontinuous with compact values, proved via the interior-shift sequence
  $F_k(q) = F(q) - \{k^{-1} e\}$
  (`exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous`).
- A concrete two-dimensional Pareto equilibrium problem on $[0, 1]^2 \subseteq \mathbb{R}^2$ with
  non-constant constraint correspondence and multi-valued box-valued payoff correspondence
  satisfying all hypotheses of both main existence theorems
  (`Papers.arxiv_1605_03127.paretoSquare`, `Papers.arxiv_1605_03127.paretoCone`,
  `Papers.arxiv_1605_03127.paretoConstraint`, `Papers.arxiv_1605_03127.paretoBox`,
  `Papers.arxiv_1605_03127.paretoPayoff`,
  `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_paretoSquare`, and
  `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_paretoSquare`).

## Main declarations

- `Papers.arxiv_1605_03127.subset_closed_of_forall_nhds_zero_add`,
  `Papers.arxiv_1605_03127.convex_disjoint_graphAdherence_coneSublocus`,
  `Papers.arxiv_1605_03127.isClosed_coneSublocus_of_isLowerConeContinuous_neg`,
  `Papers.arxiv_1605_03127.isOpen_disjoint_graphAdherence_coneSublocus`,
  `Papers.arxiv_1605_03127.isClosed_nonInterior_locus`: topological and convex sublocus lemmas for
  Section 3 proofs.
- `Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_not_subset_cone`,
  `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex`: existence of
  a fixed-point GSVQEP solution under lower $(-C)$-continuity and proper $C$-quasi-convexity.
- `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_of_approx`: existence of a GSVQEP solution via
  approximating correspondences without convexity of $F$.
- `exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous`:
  interior-shift approximation theorem establishing GSVQEP existence under the interior
  non-inclusion condition $F(u, y, z) \not\subseteq \mathrm{int}\,C$.
- `Papers.arxiv_1605_03127.paretoSquare`, `Papers.arxiv_1605_03127.paretoCone`,
  `Papers.arxiv_1605_03127.paretoConstraint`, `Papers.arxiv_1605_03127.paretoBox`,
  `Papers.arxiv_1605_03127.paretoPayoff`, `Papers.arxiv_1605_03127.paretoCone_pointed`,
  `Papers.arxiv_1605_03127.interior_paretoCone_nonempty`,
  `Papers.arxiv_1605_03127.paretoConstraint_nonconstant`,
  `Papers.arxiv_1605_03127.paretoPayoff_nontrivial`,
  `Papers.arxiv_1605_03127.lowerHemicontinuous_graphAdherence_paretoConstraint`,
  `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_paretoSquare`,
  `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_paretoSquare`: two-dimensional Pareto
  equilibrium benchmark on $[0, 1]^2$.

## Source correspondence

Anchored to `arXiv:1605.03127v1` (`main.tex`, lines 376–627):

- Section 3 Theorem 6 convexity step (`main.tex` lines 423–457):
  `Papers.arxiv_1605_03127.convex_disjoint_graphAdherence_coneSublocus`.
- Section 3 Theorem 6 closedness/openness step (`main.tex` lines 459–499):
  `Papers.arxiv_1605_03127.subset_closed_of_forall_nhds_zero_add`,
  `Papers.arxiv_1605_03127.isClosed_coneSublocus_of_isLowerConeContinuous_neg`,
  `Papers.arxiv_1605_03127.isOpen_disjoint_graphAdherence_coneSublocus`.
- Section 3 Theorem 6 (`main.tex` lines 389–504):
  `Papers.arxiv_1605_03127.exists_fixedPt_graphAdherence_not_subset_cone`,
  `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex`,
  `exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous`.
- Section 3 Theorem 7 closedness of $U$ (`main.tex` lines 568–593):
  `Papers.arxiv_1605_03127.isClosed_nonInterior_locus`.
- Section 3 Theorem 7 (`main.tex` lines 510–626):
  `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_of_approx`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for detailed notes and Lean counterexamples:

- In Section 1 (`main.tex` lines 63–64) and Theorems 6–7 (`main.tex` lines 390, 511, 528,
  `arXiv:1605.03127v1`), $F$ and $C$ are written with codomain $X$ ($F : X \times X \times X \to
  2^X$, $C \subseteq X$), whereas $X$ is compact while $C$ is a nontrivial closed convex cone and
  the definitions of cone continuity and proper $C$-quasi-convexity (`main.tex` lines 103–123) take
  values in an ambient topological vector space $Y$; all results here are stated for general target
  spaces $Y$ (specializing to $Y = E$ when $F$ takes values in the ambient space of $X$).
- In Theorem 6 condition b) (`main.tex` lines 397–400, `arXiv:1605.03127v1`), the hypothesis is
  printed as $F(u, y, z) \not\subseteq \mathrm{int}\,C$ for $u, z \in \overline{A}(x)$, whereas line
  420 of the proof uses $\{y \in X : \overline{A}(x) \cap P(x, y) = \emptyset\} \cap A(x) \neq
  \emptyset$ with $P(x, y) = \{u \in X : \exists z \in \overline{A}(x),\; F(u, y, z) \subseteq C\}$
  (requiring $F(u, y, z) \not\subseteq C$, because closedness of $C$ is needed in lines 479–495 to
  show openness of $D(y)$). Both repairs are formalized:
  `Papers.arxiv_1605_03127.exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex` strengthens
  b) to $F(u, y, z) \not\subseteq C$, and
  `exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous`
  retains $F(u, y, z) \not\subseteq \mathrm{int}\,C$ when $\overline{A}$ is lower hemicontinuous and
  $F$ is upper hemicontinuous with compact values via the interior-shift approximation
  $F_k(q) = F(q) - \{k^{-1} e\}$.
- In Theorem 7 (`main.tex` lines 529–536 and 598–603, `arXiv:1605.03127v1`), $U_k$ is introduced
  using $F_k(u, y, z) \not\subseteq \mathrm{int}\,C$ and condition d1) quantifies $z \in A(x)$ with
  $\mathrm{int}\,C$, whereas lines 598–617 equate $U_k$ with $\{(x, y) \in X \times X :
  \overline{A}(x) \cap P_k(x, y) = \emptyset\}$ where $P_k(x, y) = \{u \in X : \exists z \in
  \overline{A}(x),\; F_k(u, y, z) \subseteq C\}$. In addition, line 565 defines $P(x, y)$ using $C$
  rather than $\mathrm{int}\,C$, whereas $U$ in line 568 uses $\mathrm{int}\,C$ (whose closedness
  follows directly from upper hemicontinuity of $F$ and lower hemicontinuity of $\overline{A}$
  without compactness of the target space). These aligned conditions are formalized in
  `Papers.arxiv_1605_03127.exists_isGSVQEPSolution_of_approx`.
-/

public section

open scoped Pointwise Topology

namespace Papers.arxiv_1605_03127

section SublocusLemmas

/-- In a topological additive group $Y$, if $C \subseteq Y$ is closed and $S \subseteq U + C$ for
every neighborhood $U$ of $0 \in Y$, then $S \subseteq C$. -/
theorem subset_closed_of_forall_nhds_zero_add {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] {C S : Set Y} (hC : IsClosed C)
    (hS : ∀ U ∈ 𝓝 (0 : Y), S ⊆ U + C) : S ⊆ C := by
  intro y hyS
  by_contra hyC
  have hU : {u : Y | y - u ∉ C} ∈ 𝓝 (0 : Y) :=
    (hC.isOpen_compl.preimage (continuous_const.sub continuous_id)).mem_nhds (by simpa using hyC)
  rcases Set.mem_add.mp (hS _ hU hyS) with ⟨u, hu, c, hc, huc⟩
  exact hu (by simpa [← huc] using hc)

/-- Let $X$ be a convex subset of a topological real module $E$, let $C \subseteq Y$ satisfy
$C + C \subseteq C$, let $A : X \to \mathcal{P}(X)$ be a correspondence, and let
$F : X \times X \times X \to \mathcal{P}(Y)$ be properly $C$-quasi-convex in its second argument
for all $u, z \in X$. Then for each $x \in X$, the set
$\{y \in X \mid \overline{A}(x) \cap \{u \in X \mid \exists z \in \overline{A}(x),\;
F(u, y, z) \subseteq C\} = \emptyset\}$ has convex image in $E$. -/
theorem convex_disjoint_graphAdherence_coneSublocus {E Y : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [Add Y] {X : Set E} (hX_conv : Convex ℝ X) {C : Set Y}
    (hCC : C + C ⊆ C) {A : X → Set X} {F : X × X × X → Set Y}
    (hd : ∀ u z : X, IsProperlyConeQuasiconvex X C (fun y ↦ F (u, y, z))) (x : X) :
    Convex ℝ (Subtype.val ''
      {y : X | graphAdherence A x ∩
        {u : X | ∃ z ∈ graphAdherence A x, F (u, y, z) ⊆ C} = ∅}) := by
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ t₁ t₂ ht₁ ht₂ ht
  have hw_mem : t₁ • (y₁ : E) + t₂ • (y₂ : E) ∈ X := hX_conv y₁.2 y₂.2 ht₁ ht₂ ht
  let w : X := ⟨t₁ • (y₁ : E) + t₂ • (y₂ : E), hw_mem⟩
  refine ⟨w, Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hu, z, hz, hwC⟩ ↦ ?_, rfl⟩
  have ht_icc : t₁ ∈ Set.Icc 0 1 := ⟨ht₁, by linarith⟩
  have hw_eq : (w : E) = t₁ • (y₁ : E) + (1 - t₁) • (y₂ : E) := by
    simp [w, eq_sub_of_add_eq' ht]
  rcases isProperlyConeQuasiconvex_iff.mp (hd u z) y₁ y₂ t₁ ht_icc w hw_eq with h₁ | h₂
  · have hy₁C : F (u, y₁, z) ⊆ C := fun v hv ↦ by
      rcases Set.mem_add.mp (h₁ hv) with ⟨b, hb, c, hc, rfl⟩
      exact hCC (Set.add_mem_add (hwC hb) hc)
    exact Set.eq_empty_iff_forall_notMem.mp hy₁ u ⟨hu, z, hz, hy₁C⟩
  · have hy₂C : F (u, y₂, z) ⊆ C := fun v hv ↦ by
      rcases Set.mem_add.mp (h₂ hv) with ⟨b, hb, c, hc, rfl⟩
      exact hCC (Set.add_mem_add (hwC hb) hc)
    exact Set.eq_empty_iff_forall_notMem.mp hy₂ u ⟨hu, z, hz, hy₂C⟩

/-- If $Y$ is a topological additive group, $C \subseteq Y$ is closed with $C + C \subseteq C$, and
$T : \alpha \to \mathcal{P}(Y)$ is lower $(-C)$-continuous on a topological space $\alpha$, then
the sublocus $\{a \in \alpha \mid T(a) \subseteq C\}$ is closed in $\alpha$. -/
theorem isClosed_coneSublocus_of_isLowerConeContinuous_neg {α Y : Type*} [TopologicalSpace α]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] {C : Set Y}
    (hC_closed : IsClosed C) (hCC : C + C ⊆ C) {T : α → Set Y}
    (hT : IsLowerConeContinuous (-C) T) : IsClosed {a : α | T a ⊆ C} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a₀ ha₀
  have hnot : ¬ ∀ U ∈ 𝓝 (0 : Y), T a₀ ⊆ U + C := fun hall ↦
    ha₀ (subset_closed_of_forall_nhds_zero_add hC_closed hall)
  push Not at hnot
  rcases hnot with ⟨U, hU, hTU⟩
  rcases isLowerConeContinuous_neg_iff.mp hT a₀ U hU with ⟨V, hV, hVT⟩
  refine Filter.mem_of_superset hV fun a ha haC ↦ hTU fun v hv ↦ ?_
  rcases Set.mem_add.mp (hVT a ha hv) with ⟨w, hw, c₂, hc₂, rfl⟩
  rcases Set.mem_add.mp hw with ⟨c₁, hc₁, u, hu, rfl⟩
  have hsum : c₁ + u + c₂ = u + (c₁ + c₂) := by abel
  rw [hsum]
  exact Set.add_mem_add hu (hCC (Set.add_mem_add (haC hc₁) hc₂))

/-- If $X$ is a compact subset of a topological space $E$, $C \subseteq Y$ is a closed subset of a
topological additive group $Y$ satisfying $C + C \subseteq C$, $A : X \to \mathcal{P}(X)$ is a
correspondence, and $(u, z) \mapsto F(u, y, z)$ is lower $(-C)$-continuous on $X \times X$, then
$\{x \in X \mid \overline{A}(x) \cap \{u \in X \mid \exists z \in \overline{A}(x),\;
F(u, y, z) \subseteq C\} = \emptyset\}$ is open in $X$. -/
theorem isOpen_disjoint_graphAdherence_coneSublocus {E Y : Type*} [TopologicalSpace E]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] {X : Set E}
    (hX_compact : IsCompact X) {C : Set Y} (hC_closed : IsClosed C) (hCC : C + C ⊆ C)
    {A : X → Set X} {F : X × X × X → Set Y} {y : X}
    (hc : IsLowerConeContinuous (-C) (fun p : X × X ↦ F (p.1, y, p.2))) :
    IsOpen {x : X | graphAdherence A x ∩
      {u : X | ∃ z ∈ graphAdherence A x, F (u, y, z) ⊆ C} = ∅} := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_compact
  let K : Set (X × (X × X)) :=
    {q : X × (X × X) |
      (q.1, q.2.1) ∈ correspondenceGraph (graphAdherence A) ∧
      (q.1, q.2.2) ∈ correspondenceGraph (graphAdherence A) ∧
      F (q.2.1, y, q.2.2) ⊆ C}
  have hK₁ : IsClosed {q : X × (X × X) |
      (q.1, q.2.1) ∈ correspondenceGraph (graphAdherence A)} :=
    isClosed_correspondenceGraph_graphAdherence.preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hK₂ : IsClosed {q : X × (X × X) |
      (q.1, q.2.2) ∈ correspondenceGraph (graphAdherence A)} :=
    isClosed_correspondenceGraph_graphAdherence.preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hK₃ : IsClosed {q : X × (X × X) | F (q.2.1, y, q.2.2) ⊆ C} :=
    (isClosed_coneSublocus_of_isLowerConeContinuous_neg hC_closed hCC hc).preimage continuous_snd
  have hK_closed : IsClosed K := hK₁.inter (hK₂.inter hK₃)
  have hproj_closed : IsClosed (Prod.fst '' K) := isClosedMap_fst_of_compactSpace K hK_closed
  have heq : (Prod.fst '' K)ᶜ =
      {x : X | graphAdherence A x ∩
        {u : X | ∃ z ∈ graphAdherence A x, F (u, y, z) ⊆ C} = ∅} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_image, Prod.exists, mem_correspondenceGraph_iff,
      Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Set.mem_ofPred_eq, K]
    constructor
    · intro hnot u ⟨hu, z, hz, hF⟩
      exact hnot ⟨x, u, z, ⟨hu, hz, hF⟩, rfl⟩
    · rintro hall ⟨x', u, z, ⟨hu, hz, hF⟩, rfl⟩
      exact hall u ⟨hu, z, hz, hF⟩
  rw [← heq]
  exact hproj_closed.isOpen_compl

/-- For any topological spaces $X$ and $Y$, subset $C \subseteq Y$, correspondence
$A : X \to \mathcal{P}(X)$ with lower hemicontinuous graph adherence $\overline{A}$, and upper
hemicontinuous correspondence $F : X \times X \times X \to \mathcal{P}(Y)$, the locus
$\{(x, y) \in X \times X \mid \forall u \in \overline{A}(x),\; \forall z \in \overline{A}(x),\;
F(u, y, z) \not\subseteq \mathrm{int}\,C\}$ is closed in $X \times X$. -/
theorem isClosed_nonInterior_locus {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set Y} {A : X → Set X} {F : X × X × X → Set Y}
    (hA_lhc : LowerHemicontinuous (graphAdherence A)) (hF_uhc : UpperHemicontinuous F) :
    IsClosed {p : X × X |
      ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1, ¬ F (u, p.2, z) ⊆ interior C} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x₀, y₀⟩ hp₀
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hp₀
  push Not at hp₀
  rcases hp₀ with ⟨u₀, hu₀, z₀, hz₀, hF₀⟩
  have hV_open : IsOpen {q : X × X × X | F q ⊆ interior C} :=
    upperHemicontinuous_iff_isOpen_preimage_Iic.mp hF_uhc (interior C) isOpen_interior
  obtain ⟨Wu, Wyz, hWu, hWyz, hu₀W, hyzW, hprod₁⟩ :=
    isOpen_prod_iff.mp hV_open u₀ (y₀, z₀) hF₀
  obtain ⟨Wy, Wz, hWy, hWz, hy₀W, hz₀W, hprod₂⟩ :=
    isOpen_prod_iff.mp hWyz y₀ z₀ hyzW
  have hO₁ : IsOpen {x : X | (graphAdherence A x ∩ Wu).Nonempty} :=
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hA_lhc Wu hWu
  have hO₂ : IsOpen {x : X | (graphAdherence A x ∩ Wz).Nonempty} :=
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hA_lhc Wz hWz
  refine ⟨({x : X | (graphAdherence A x ∩ Wu).Nonempty} ∩
      {x : X | (graphAdherence A x ∩ Wz).Nonempty}) ×ˢ Wy, ?_,
      (hO₁.inter hO₂).prod hWy, ⟨⟨⟨u₀, hu₀, hu₀W⟩, ⟨z₀, hz₀, hz₀W⟩⟩, hy₀W⟩⟩
  rintro ⟨x, y⟩ ⟨⟨⟨u, huA, huW⟩, ⟨z, hzA, hzW⟩⟩, hyW⟩ hall
  exact hall u huA z hzA (hprod₁ ⟨huW, hprod₂ ⟨hyW, hzW⟩⟩)

private lemma graphAdherence_inter_coneSublocus_eq_empty_iff {E Y : Type*} [TopologicalSpace E]
    {X : Set E} {S : Set Y} {A : X → Set X} {G : X × X × X → Set Y} {x y : X} :
    graphAdherence A x ∩ {u : X | ∃ z ∈ graphAdherence A x, G (u, y, z) ⊆ S} = ∅ ↔
      ∀ u ∈ graphAdherence A x, ∀ z ∈ graphAdherence A x, ¬ G (u, y, z) ⊆ S := by
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun h u hu z hz hG ↦ h u ⟨hu, z, hz, hG⟩,
    fun h u ⟨hu, z, hz, hG⟩ ↦ h u hu z hz hG⟩

end SublocusLemmas

section MainExistenceTheorems

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

section TopologicalAddGroupTarget

variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, let $C \subseteq Y$ be a closed additively closed subset of a topological
additive group $Y$, let $A : X \to \mathcal{P}(X)$ have convex values and open lower sections, and
let $F : X \times X \times X \to \mathcal{P}(Y)$ satisfy:
- for every $x \in X$, there exists $y \in A(x)$ such that $F(u, y, z) \not\subseteq C$ for all
  $u, z \in \overline{A}(x)$;
- for every $y \in X$, $(u, z) \mapsto F(u, y, z)$ is lower $(-C)$-continuous on $X \times X$;
- for all $u, z \in X$, $y \mapsto F(u, y, z)$ is properly $C$-quasi-convex on $X$.

Then there exists $x^* \in X$ such that $x^* \in A(x^*)$ and $F(u, x^*, z) \not\subseteq C$ for all
$u, z \in \overline{A}(x^*)$. -/
theorem exists_fixedPt_graphAdherence_not_subset_cone {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {C : Set Y} (hC_closed : IsClosed C) (hCC : C + C ⊆ C)
    {A : X → Set X} {F : X × X × X → Set Y}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (hb : ∀ x : X, ∃ y ∈ A x,
      ∀ u ∈ graphAdherence A x, ∀ z ∈ graphAdherence A x, ¬ F (u, y, z) ⊆ C)
    (hc : ∀ y : X, IsLowerConeContinuous (-C) (fun p : X × X ↦ F (p.1, y, p.2)))
    (hd : ∀ u z : X, IsProperlyConeQuasiconvex X C (fun y ↦ F (u, y, z))) :
    ∃ xStar : X, xStar ∈ A xStar ∧
      ∀ u ∈ graphAdherence A xStar, ∀ z ∈ graphAdherence A xStar, ¬ F (u, xStar, z) ⊆ C := by
  let P : X × X → Set X := fun p ↦ {u : X | ∃ z ∈ graphAdherence A p.1, F (u, p.2, z) ⊆ C}
  have hb' : ∀ x : X, ({y : X | graphAdherence A x ∩ P (x, y) = ∅} ∩ A x).Nonempty := by
    intro x
    obtain ⟨y, hyA, hy⟩ := hb x
    exact ⟨y, graphAdherence_inter_coneSublocus_eq_empty_iff.mpr hy, hyA⟩
  obtain ⟨xStar, hxA, hdisj⟩ := exists_fixedPt_graphAdherence_disjoint (P := P)
    hX_ne hX_conv hX_compact ha_conv ha_open hb'
    (convex_disjoint_graphAdherence_coneSublocus hX_conv hCC hd)
    (fun y ↦ isOpen_disjoint_graphAdherence_coneSublocus hX_compact hC_closed hCC (hc y))
  exact ⟨xStar, hxA, graphAdherence_inter_coneSublocus_eq_empty_iff.mp hdisj⟩

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, let $C \subseteq Y$ be a closed additively closed subset of a topological
additive group $Y$, let $A : X \to \mathcal{P}(X)$ have convex values and open lower sections, and
let $F : X \times X \times X \to \mathcal{P}(Y)$ satisfy:
- for every $x \in X$, there exists $y \in A(x)$ such that $F(u, y, z) \not\subseteq C$ for all
  $u, z \in \overline{A}(x)$;
- for every $y \in X$, $(u, z) \mapsto F(u, y, z)$ is lower $(-C)$-continuous on $X \times X$;
- for all $u, z \in X$, $y \mapsto F(u, y, z)$ is properly $C$-quasi-convex on $X$.

Then there exists a fixed point $x^* \in A(x^*)$ that solves the generalized strong vector
quasi-equilibrium problem (`IsGSVQEPSolution C A F xStar`). -/
theorem exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {C : Set Y} (hC_closed : IsClosed C) (hCC : C + C ⊆ C)
    {A : X → Set X} {F : X × X × X → Set Y}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (hb : ∀ x : X, ∃ y ∈ A x,
      ∀ u ∈ graphAdherence A x, ∀ z ∈ graphAdherence A x, ¬ F (u, y, z) ⊆ C)
    (hc : ∀ y : X, IsLowerConeContinuous (-C) (fun p : X × X ↦ F (p.1, y, p.2)))
    (hd : ∀ u z : X, IsProperlyConeQuasiconvex X C (fun y ↦ F (u, y, z))) :
    ∃ xStar : X, xStar ∈ A xStar ∧ IsGSVQEPSolution C A F xStar := by
  obtain ⟨xStar, hxA, hnotC⟩ := exists_fixedPt_graphAdherence_not_subset_cone
    hX_ne hX_conv hX_compact hC_closed hCC ha_conv ha_open hb hc hd
  refine ⟨xStar, hxA, isGSVQEPSolution_iff.mpr ⟨subset_graphAdherence hxA, fun u hu z hz hsub ↦ ?_⟩⟩
  exact hnotC u (subset_graphAdherence hu) z (subset_graphAdherence hz) (hsub.trans interior_subset)

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, let $C \subseteq Y$ be a closed additively closed subset of a topological
additive group $Y$, let $A : X \to \mathcal{P}(X)$ have convex values, open lower sections, and
lower hemicontinuous graph adherence $\overline{A}$, let
$F : X \times X \times X \to \mathcal{P}(Y)$ be upper hemicontinuous, and let
$(F_k)_{k \in \mathbb{N}^+}$ be a sequence of correspondences $X \times X \times X \to
\mathcal{P}(Y)$ such that:
- for each $k$ and $x \in X$, there exists $y \in A(x)$ with $F_k(u, y, z) \not\subseteq C$ for all
  $u, z \in \overline{A}(x)$;
- for each $k$ and $u, z \in X$, $y \mapsto F_k(u, y, z)$ is properly $C$-quasi-convex on $X$;
- for each $k$ and $y \in X$, $(u, z) \mapsto F_k(u, y, z)$ is lower $(-C)$-continuous;
- if $\exists z \in \overline{A}(x)$ with $F_k(u, y, z) \subseteq C$, then $\exists z' \in
  \overline{A}(x)$ with $F_{k+1}(u, y, z') \subseteq C$;
- every open neighborhood $O$ of $\{(x, y) \mid \forall u, z \in \overline{A}(x),\; F(u, y, z)
  \not\subseteq \mathrm{int}\,C\} \cap \mathrm{Gr}\,\overline{A}$ contains $\{(x, y) \mid \forall
  u, z \in \overline{A}(x),\; F_k(u, y, z) \not\subseteq C\} \cap \mathrm{Gr}\,A$ for some $k$.

Then there exists $x^* \in X$ solving the generalized strong vector quasi-equilibrium problem
(`IsGSVQEPSolution C A F xStar`). -/
theorem exists_isGSVQEPSolution_of_approx {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {C : Set Y} (hC_closed : IsClosed C) (hCC : C + C ⊆ C)
    {A : X → Set X} {F : X × X × X → Set Y}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (ha_lhc : LowerHemicontinuous (graphAdherence A)) (hb_uhc : UpperHemicontinuous F)
    {Fseq : ℕ+ → X × X × X → Set Y}
    (hd1 : ∀ (k : ℕ+) (x : X), ∃ y ∈ A x,
      ∀ u ∈ graphAdherence A x, ∀ z ∈ graphAdherence A x, ¬ Fseq k (u, y, z) ⊆ C)
    (hd2 : ∀ (k : ℕ+) (u z : X), IsProperlyConeQuasiconvex X C (fun y ↦ Fseq k (u, y, z)))
    (hd3 : ∀ (k : ℕ+) (y : X), IsLowerConeContinuous (-C) (fun p : X × X ↦ Fseq k (p.1, y, p.2)))
    (hd4 : ∀ (k : ℕ+) (x y u : X),
      (∃ z ∈ graphAdherence A x, Fseq k (u, y, z) ⊆ C) →
        ∃ z' ∈ graphAdherence A x, Fseq (k + 1) (u, y, z') ⊆ C)
    (hd5 : ∀ O : Set (X × X), IsOpen O →
      ({p : X × X | ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1,
        ¬ F (u, p.2, z) ⊆ interior C} ∩ correspondenceGraph (graphAdherence A)) ⊆ O →
      ∃ k : ℕ+, ({p : X × X | ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1,
        ¬ Fseq k (u, p.2, z) ⊆ C} ∩ correspondenceGraph A) ⊆ O) :
    ∃ xStar : X, IsGSVQEPSolution C A F xStar := by
  let P : X × X → Set X := fun p ↦ {u : X | ∃ z ∈ graphAdherence A p.1, F (u, p.2, z) ⊆ interior C}
  let Pseq : ℕ+ → X × X → Set X :=
    fun k p ↦ {u : X | ∃ z ∈ graphAdherence A p.1, Fseq k (u, p.2, z) ⊆ C}
  have hP_eq : {p : X × X | graphAdherence A p.1 ∩ P p = ∅} =
      {p : X × X | ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1,
        ¬ F (u, p.2, z) ⊆ interior C} := by
    ext ⟨x, y⟩
    exact graphAdherence_inter_coneSublocus_eq_empty_iff
  have hPseq_eq : ∀ k : ℕ+, {p : X × X | graphAdherence A p.1 ∩ Pseq k p = ∅} =
      {p : X × X | ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1,
        ¬ Fseq k (u, p.2, z) ⊆ C} := by
    intro k
    ext ⟨x, y⟩
    exact graphAdherence_inter_coneSublocus_eq_empty_iff
  have hb_closed : IsClosed {p : X × X | graphAdherence A p.1 ∩ P p = ∅} := by
    rw [hP_eq]
    exact isClosed_nonInterior_locus ha_lhc hb_uhc
  have hc1_ne : ∀ (k : ℕ+) (x : X),
      ({y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅} ∩ A x).Nonempty := by
    intro k x
    obtain ⟨y, hyA, hy⟩ := hd1 k x
    exact ⟨y, graphAdherence_inter_coneSublocus_eq_empty_iff.mpr hy, hyA⟩
  have hc4 : ∀ O : Set (X × X), IsOpen O →
      ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
        correspondenceGraph (graphAdherence A)) ⊆ O →
      ∃ k : ℕ+, ({p : X × X | graphAdherence A p.1 ∩ Pseq k p = ∅} ∩
        correspondenceGraph A) ⊆ O := by
    intro O hO hsub
    rw [hP_eq] at hsub
    obtain ⟨k, hk⟩ := hd5 O hO hsub
    refine ⟨k, ?_⟩
    rwa [hPseq_eq k]
  obtain ⟨xStar, hxAdh, hdisj⟩ := exists_adherenceFixedPt_disjoint_of_approx
    hX_ne hX_conv hX_compact ha_conv ha_open hb_closed
    (fun k ↦ convex_disjoint_graphAdherence_coneSublocus hX_conv hCC (hd2 k))
    hc1_ne
    (fun k y ↦ isOpen_disjoint_graphAdherence_coneSublocus hX_compact hC_closed hCC (hd3 k y))
    (fun k p u hu ↦ hd4 k p.1 p.2 u hu)
    hc4
  refine ⟨xStar, isGSVQEPSolution_iff.mpr ⟨hxAdh, fun u hu z hz hsub ↦ ?_⟩⟩
  exact Set.eq_empty_iff_forall_notMem.mp hdisj u ⟨hu, z, subset_graphAdherence hz, hsub⟩

end TopologicalAddGroupTarget

end MainExistenceTheorems

section InteriorShiftApprox

private lemma smul_mem_interior_cone {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    [TopologicalSpace Y] [ContinuousSMul ℝ Y] {C : Set Y}
    (hC_smul : ∀ c ∈ C, ∀ t : ℝ, 0 < t → t • c ∈ C)
    {e : Y} (he : e ∈ interior C) {t : ℝ} (ht : 0 < t) :
    t • e ∈ interior C := by
  refine mem_interior.mpr ⟨(fun y : Y ↦ t⁻¹ • y) ⁻¹' interior C, ?_,
    isOpen_interior.preimage (continuous_const.smul continuous_id), ?_⟩
  · intro y hy
    have hmem : t⁻¹ • y ∈ C := interior_subset hy
    have htsmul : t • (t⁻¹ • y) ∈ C := hC_smul _ hmem t ht
    rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at htsmul
  · change t⁻¹ • (t • e) ∈ interior C
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

private lemma add_mem_interior_cone {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] {C : Set Y} (hCC : C + C ⊆ C)
    {a c : Y} (ha : a ∈ interior C) (hc : c ∈ C) :
    a + c ∈ interior C := by
  refine mem_interior.mpr ⟨(fun y : Y ↦ y - c) ⁻¹' interior C, ?_,
    isOpen_interior.preimage (continuous_id.sub continuous_const), ?_⟩
  · intro y hy
    have hmem : y - c ∈ C := interior_subset hy
    have hsum : y - c + c ∈ C := hCC (Set.add_mem_add hmem hc)
    rwa [sub_add_cancel] at hsum
  · change a + c - c ∈ interior C
    rwa [add_sub_cancel_right]

private lemma inv_pnat_diff_pos (k : ℕ+) :
    0 < ((k : ℝ)⁻¹) - (((k + 1 : ℕ+) : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hlt : (k : ℝ) < ((k + 1 : ℕ+) : ℝ) := by exact_mod_cast lt_add_one (k : ℕ)
  exact sub_pos.mpr (inv_strictAnti₀ hk_pos hlt)

private lemma interior_shift_open_approx {E Y : Type*} [TopologicalSpace E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] {X : Set E} (hX_compact : IsCompact X)
    {C : Set Y} (hCC : C + C ⊆ C) (hC_smul : ∀ c ∈ C, ∀ t : ℝ, 0 < t → t • c ∈ C)
    {e : Y} (he : e ∈ interior C) {A : X → Set X} {F : X × X × X → Set Y}
    (ha_lhc : LowerHemicontinuous (graphAdherence A))
    (hF_uhc : UpperHemicontinuous F) (hF_compact : ∀ q : X × X × X, IsCompact (F q))
    {O : Set (X × X)} (hO : IsOpen O)
    (hsubO : ({p : X × X | ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1,
      ¬ F (u, p.2, z) ⊆ interior C} ∩ correspondenceGraph (graphAdherence A)) ⊆ O) :
    ∃ k : ℕ+, ({p : X × X | ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1,
      ¬ F (u, p.2, z) - {((k : ℝ)⁻¹) • e} ⊆ C} ∩ correspondenceGraph A) ⊆ O := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_compact
  let ε : ℕ+ → ℝ := fun k ↦ ((k : ℝ)⁻¹)
  have hε_pos : ∀ k : ℕ+, 0 < ε k := fun k ↦ inv_pos.mpr (Nat.cast_pos.mpr k.pos)
  let W : ℕ → Set Y := fun n ↦ {ε n.succPNat • e} + interior C
  have hW_open : ∀ n : ℕ, IsOpen (W n) := by
    intro n
    have heq : W n = (fun y : Y ↦ y - ε n.succPNat • e) ⁻¹' interior C := by
      ext y
      simp only [W, Set.mem_add, Set.mem_singleton_iff, exists_eq_left, Set.mem_preimage]
      exact ⟨fun ⟨w, hw, hwy⟩ ↦ by simpa [← hwy] using hw,
        fun hy ↦ ⟨y - ε n.succPNat • e, hy, add_sub_cancel _ _⟩⟩
    rw [heq]
    exact isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hW_mono : Monotone W := by
    refine monotone_nat_of_le_succ fun n y hy ↦ ?_
    rcases Set.mem_add.mp hy with ⟨_, rfl, w, hw, rfl⟩
    have hdiffC : (ε n.succPNat - ε (n.succPNat + 1)) • e ∈ C :=
      hC_smul e (interior_subset he) _ (inv_pnat_diff_pos n.succPNat)
    have hw' : w + (ε n.succPNat - ε (n.succPNat + 1)) • e ∈ interior C :=
      add_mem_interior_cone hCC hw hdiffC
    have heq : ε n.succPNat • e + w =
        ε (n + 1).succPNat • e + (w + (ε n.succPNat - ε (n.succPNat + 1)) • e) := by
      have hsucc : (n + 1).succPNat = n.succPNat + 1 := rfl
      rw [hsucc, sub_smul]
      abel
    rw [heq]
    exact Set.add_mem_add (Set.mem_singleton _) hw'
  have hint_cover : interior C ⊆ ⋃ n : ℕ, W n := by
    intro v hv
    have hcont : Continuous (fun t : ℝ ↦ v - t • e) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ v - t • e) ⁻¹' interior C ∈ 𝓝 (0 : ℝ) :=
      (isOpen_interior.preimage hcont).mem_nhds (by simpa using hv)
    obtain ⟨l, u, ⟨hl_neg, hu_pos⟩, hlu_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hu_pos
    have hmem_Ioo : ε n.succPNat ∈ Set.Ioo l u :=
      ⟨hl_neg.trans (hε_pos n.succPNat), by simpa [ε, one_div] using hn⟩
    have hv_sub : v - ε n.succPNat • e ∈ interior C := hlu_sub hmem_Ioo
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have heq : ε n.succPNat • e + (v - ε n.succPNat • e) = v := add_sub_cancel _ _
    exact heq ▸ Set.add_mem_add (Set.mem_singleton _) hv_sub
  let K : ℕ → Set (X × X) := fun n ↦
    {p : X × X | ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1,
      ¬ F (u, p.2, z) ⊆ W n} ∩ correspondenceGraph (graphAdherence A) ∩ Oᶜ
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := by
    intro n
    have hW_int : interior (W n) = W n := (hW_open n).interior_eq
    have hcl : IsClosed {p : X × X | ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1,
        ¬ F (u, p.2, z) ⊆ W n} := by
      simpa only [hW_int] using isClosed_nonInterior_locus (C := W n) ha_lhc hF_uhc
    exact (hcl.inter isClosed_correspondenceGraph_graphAdherence).inter hO.isClosed_compl
  have hK_anti : Antitone K := fun m n hmn p hp ↦
    ⟨⟨fun u hu z hz hsub ↦ hp.1.1 u hu z hz (hsub.trans (hW_mono hmn)), hp.1.2⟩, hp.2⟩
  have hK_iInter : (⋂ n : ℕ, K n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    have hp0 : p ∈ K 0 := Set.mem_iInter.mp hp 0
    refine hp0.2 (hsubO ⟨fun u hu z hz hF_int ↦ ?_, hp0.1.2⟩)
    obtain ⟨s, hs⟩ := (hF_compact (u, p.2, z)).elim_finite_subcover W hW_open
      (hF_int.trans hint_cover)
    let N : ℕ := s.sup id
    have hFN : F (u, p.2, z) ⊆ W N := by
      intro w hw
      rcases Set.mem_iUnion₂.mp (hs hw) with ⟨i, hi, hwi⟩
      exact hW_mono (Finset.le_sup (f := id) hi) hwi
    exact (Set.mem_iInter.mp hp N).1.1 u hu z hz hFN
  have hcov : K 0 ⊆ ⋃ n : ℕ, (K n)ᶜ := by
    intro p _
    rw [← Set.compl_iInter, hK_iInter, Set.compl_empty]
    exact Set.mem_univ p
  obtain ⟨s, hs⟩ := (hK_closed 0).isCompact.elim_finite_subcover (fun n : ℕ ↦ (K n)ᶜ)
    (fun n ↦ (hK_closed n).isOpen_compl) hcov
  let N : ℕ := s.sup id
  refine ⟨N.succPNat, fun p hp ↦ ?_⟩
  by_contra hpO
  have hpKN : p ∈ K N := by
    refine ⟨⟨fun u hu z hz hFW ↦ hp.1 u hu z hz fun v hv ↦ ?_, ?_⟩, hpO⟩
    · rcases Set.mem_sub.mp hv with ⟨w, hw, _, rfl, rfl⟩
      rcases Set.mem_add.mp (hFW hw) with ⟨_, rfl, c, hc_int, hwc⟩
      have hc_eq : w - ε N.succPNat • e = c := by rw [← hwc, add_sub_cancel_left]
      exact hc_eq ▸ interior_subset hc_int
    · rw [mem_correspondenceGraph_iff]
      exact subset_graphAdherence (mem_correspondenceGraph_iff.mp hp.2)
  have hpK0 : p ∈ K 0 := hK_anti (Nat.zero_le N) hpKN
  rcases Set.mem_iUnion₂.mp (hs hpK0) with ⟨i, hi, hpKi⟩
  exact hpKi (hK_anti (Finset.le_sup (f := id) hi) hpKN)

/-- Let $X$ be a nonempty compact convex subset of a Hausdorff locally convex real topological
vector space $E$, let $C \subseteq Y$ be a closed convex cone with nonempty interior in a real
topological vector space $Y$, let $A : X \to \mathcal{P}(X)$ have convex values, open lower
sections, and lower hemicontinuous graph adherence $\overline{A}$, and let
$F : X \times X \times X \to \mathcal{P}(Y)$ be upper hemicontinuous with compact values and
satisfy:
- for every $x \in X$, there exists $y \in A(x)$ such that $F(u, y, z) \not\subseteq
  \mathrm{int}\,C$ for all $u, z \in \overline{A}(x)$;
- for every $y \in X$, $(u, z) \mapsto F(u, y, z)$ is lower $(-C)$-continuous on $X \times X$;
- for all $u, z \in X$, $y \mapsto F(u, y, z)$ is properly $C$-quasi-convex on $X$.

Then there exists $x^* \in X$ solving the generalized strong vector quasi-equilibrium problem
(`IsGSVQEPSolution C A F xStar`). -/
theorem exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous
    {E Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] {X : Set E}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_compact : IsCompact X)
    {C : Set Y} (hC_closed : IsClosed C) (hCC : C + C ⊆ C)
    (hC_smul : ∀ c ∈ C, ∀ t : ℝ, 0 < t → t • c ∈ C) (hC_int : (interior C).Nonempty)
    {A : X → Set X} {F : X × X × X → Set Y}
    (ha_conv : ∀ x : X, Convex ℝ (Subtype.val '' A x)) (ha_open : HasOpenLowerSections A)
    (ha_lhc : LowerHemicontinuous (graphAdherence A))
    (hF_uhc : UpperHemicontinuous F) (hF_compact : ∀ q : X × X × X, IsCompact (F q))
    (hb : ∀ x : X, ∃ y ∈ A x,
      ∀ u ∈ graphAdherence A x, ∀ z ∈ graphAdherence A x, ¬ F (u, y, z) ⊆ interior C)
    (hc : ∀ y : X, IsLowerConeContinuous (-C) (fun p : X × X ↦ F (p.1, y, p.2)))
    (hd : ∀ u z : X, IsProperlyConeQuasiconvex X C (fun y ↦ F (u, y, z))) :
    ∃ xStar : X, IsGSVQEPSolution C A F xStar := by
  obtain ⟨e, he⟩ := hC_int
  let ε : ℕ+ → ℝ := fun k ↦ ((k : ℝ)⁻¹)
  have hε_pos : ∀ k : ℕ+, 0 < ε k := fun k ↦ inv_pos.mpr (Nat.cast_pos.mpr k.pos)
  let Fseq : ℕ+ → X × X × X → Set Y := fun k q ↦ F q - {ε k • e}
  have hsub_iff : ∀ (k : ℕ+) (q : X × X × X),
      Fseq k q ⊆ C ↔ ∀ w ∈ F q, w - ε k • e ∈ C := by
    intro k q
    exact ⟨fun hsub w hw ↦ hsub (Set.sub_mem_sub hw (Set.mem_singleton _)),
      fun hall v hv ↦ by rcases Set.mem_sub.mp hv with ⟨w, hw, _, rfl, rfl⟩; exact hall w hw⟩
  have hd1 : ∀ (k : ℕ+) (x : X), ∃ y ∈ A x,
      ∀ u ∈ graphAdherence A x, ∀ z ∈ graphAdherence A x, ¬ Fseq k (u, y, z) ⊆ C := by
    intro k x
    obtain ⟨y, hyA, hy⟩ := hb x
    refine ⟨y, hyA, fun u hu z hz hsub ↦ hy u hu z hz fun w hw ↦ ?_⟩
    have hwC : w - ε k • e ∈ C := (hsub_iff k (u, y, z)).mp hsub w hw
    have he_int : ε k • e ∈ interior C := smul_mem_interior_cone hC_smul he (hε_pos k)
    have hsum : ε k • e + (w - ε k • e) = w := add_sub_cancel _ _
    exact hsum ▸ add_mem_interior_cone hCC he_int hwC
  have hshift : ∀ {S T : Set Y} {d : Y}, S ⊆ T + C → S - {d} ⊆ (T - {d}) + C := by
    intro S T d hST v hv
    rcases Set.mem_sub.mp hv with ⟨a, ha, u, hu, rfl⟩
    rw [Set.mem_singleton_iff.mp hu]
    rcases Set.mem_add.mp (hST ha) with ⟨b, hb, c, hcC, rfl⟩
    have heq : b + c - d = (b - d) + c := by abel
    rw [heq]
    exact Set.add_mem_add (Set.sub_mem_sub hb (Set.mem_singleton _)) hcC
  have hd2 : ∀ (k : ℕ+) (u z : X), IsProperlyConeQuasiconvex X C (fun y ↦ Fseq k (u, y, z)) := by
    intro k u z
    rw [isProperlyConeQuasiconvex_iff]
    intro y₁ y₂ t ht w hw
    exact (isProperlyConeQuasiconvex_iff.mp (hd u z) y₁ y₂ t ht w hw).imp hshift hshift
  have hd3 : ∀ (k : ℕ+) (y : X),
      IsLowerConeContinuous (-C) (fun p : X × X ↦ Fseq k (p.1, y, p.2)) := by
    intro k y
    rw [isLowerConeContinuous_neg_iff]
    intro p₀ U hU
    obtain ⟨V, hV, hVF⟩ := isLowerConeContinuous_neg_iff.mp (hc y) p₀ U hU
    refine ⟨V, hV, fun p hp v hv ↦ ?_⟩
    rcases Set.mem_sub.mp hv with ⟨a, ha, _, rfl, rfl⟩
    rcases Set.mem_add.mp (hVF p hp ha) with ⟨bu, hbu, c, hcC, rfl⟩
    rcases Set.mem_add.mp hbu with ⟨b, hb, u, huU, rfl⟩
    have heq : b + u + c - ε k • e = (b - ε k • e) + u + c := by abel
    rw [heq]
    exact Set.add_mem_add
      (Set.add_mem_add (Set.sub_mem_sub hb (Set.mem_singleton _)) huU) hcC
  have hd4 : ∀ (k : ℕ+) (x y u : X),
      (∃ z ∈ graphAdherence A x, Fseq k (u, y, z) ⊆ C) →
        ∃ z' ∈ graphAdherence A x, Fseq (k + 1) (u, y, z') ⊆ C := by
    rintro k x y u ⟨z, hz, hsub⟩
    refine ⟨z, hz, (hsub_iff (k + 1) (u, y, z)).mpr fun w hw ↦ ?_⟩
    have hwk : w - ε k • e ∈ C := (hsub_iff k (u, y, z)).mp hsub w hw
    have hdiffC : (ε k - ε (k + 1)) • e ∈ C :=
      hC_smul e (interior_subset he) _ (inv_pnat_diff_pos k)
    have heq : w - ε (k + 1) • e = (w - ε k • e) + (ε k - ε (k + 1)) • e := by
      rw [sub_smul]
      abel
    rw [heq]
    exact hCC (Set.add_mem_add hwk hdiffC)
  exact exists_isGSVQEPSolution_of_approx hX_ne hX_conv hX_compact hC_closed hCC
    ha_conv ha_open ha_lhc hF_uhc hd1 hd2 hd3 hd4
    (fun _ hO hsubO ↦
      interior_shift_open_approx hX_compact hCC hC_smul he ha_lhc hF_uhc hF_compact hO hsubO)

end InteriorShiftApprox

section ParetoSquareBenchmark

/-- The compact convex unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
@[expose] def paretoSquare : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}

/-- Definitional unfolding of `paretoSquare`. -/
lemma paretoSquare_def :
    paretoSquare = {x : Fin 2 → ℝ | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1} :=
  rfl

@[simp, grind =]
lemma mem_paretoSquare_iff {x : Fin 2 → ℝ} :
    x ∈ paretoSquare ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- The standard pointed closed convex Pareto cone $\mathbb{R}_+^2 \subseteq \mathbb{R}^2$. -/
@[expose] def paretoCone : Set (Fin 2 → ℝ) :=
  {v : Fin 2 → ℝ | 0 ≤ v 0 ∧ 0 ≤ v 1}

/-- Definitional unfolding of `paretoCone`. -/
lemma paretoCone_def :
    paretoCone = {v : Fin 2 → ℝ | 0 ≤ v 0 ∧ 0 ≤ v 1} :=
  rfl

@[simp, grind =]
lemma mem_paretoCone_iff {v : Fin 2 → ℝ} :
    v ∈ paretoCone ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 :=
  Iff.rfl

/-- Concrete state-dependent constraint correspondence $A : [0, 1]^2 \to \mathcal{P}([0, 1]^2)$
given by $A(x) = \{y \in [0, 1]^2 \mid |y_0 - x_0 / 2| < 3 / 4 \land |y_1 - x_1 / 2| < 3 / 4\}$. -/
@[expose] def paretoConstraint (x : paretoSquare) : Set paretoSquare :=
  {y : paretoSquare |
    |(y : Fin 2 → ℝ) 0 - (x : Fin 2 → ℝ) 0 / 2| < 3 / 4 ∧
    |(y : Fin 2 → ℝ) 1 - (x : Fin 2 → ℝ) 1 / 2| < 3 / 4}

/-- Definitional unfolding of `paretoConstraint`. -/
lemma paretoConstraint_def (x : paretoSquare) :
    paretoConstraint x =
      {y : paretoSquare |
        |(y : Fin 2 → ℝ) 0 - (x : Fin 2 → ℝ) 0 / 2| < 3 / 4 ∧
        |(y : Fin 2 → ℝ) 1 - (x : Fin 2 → ℝ) 1 / 2| < 3 / 4} :=
  rfl

@[simp, grind =]
lemma mem_paretoConstraint_iff {x y : paretoSquare} :
    y ∈ paretoConstraint x ↔
      |(y : Fin 2 → ℝ) 0 - (x : Fin 2 → ℝ) 0 / 2| < 3 / 4 ∧
      |(y : Fin 2 → ℝ) 1 - (x : Fin 2 → ℝ) 1 / 2| < 3 / 4 :=
  Iff.rfl

/-- The compact box $[-1/2, 0]^2 \subseteq \mathbb{R}^2$ generating the multi-valued fiber of
`paretoPayoff`. -/
@[expose] def paretoBox : Set (Fin 2 → ℝ) :=
  {b : Fin 2 → ℝ | b 0 ∈ Set.Icc (-1 / 2) 0 ∧ b 1 ∈ Set.Icc (-1 / 2) 0}

/-- Definitional unfolding of `paretoBox`. -/
lemma paretoBox_def :
    paretoBox = {b : Fin 2 → ℝ | b 0 ∈ Set.Icc (-1 / 2) 0 ∧ b 1 ∈ Set.Icc (-1 / 2) 0} :=
  rfl

@[simp, grind =]
lemma mem_paretoBox_iff {b : Fin 2 → ℝ} :
    b ∈ paretoBox ↔ b 0 ∈ Set.Icc (-1 / 2) 0 ∧ b 1 ∈ Set.Icc (-1 / 2) 0 :=
  Iff.rfl

/-- Multi-valued payoff correspondence $F : [0, 1]^2 \times [0, 1]^2 \times [0, 1]^2 \to
\mathcal{P}(\mathbb{R}^2)$ given by translating `paretoBox` by the vector with coordinates
$(y_0 + y_1) - (u_i + z_i) / 2$. -/
@[expose] noncomputable def paretoPayoff
    (q : paretoSquare × paretoSquare × paretoSquare) : Set (Fin 2 → ℝ) :=
  {fun i : Fin 2 ↦ (q.2.1 : Fin 2 → ℝ) 0 + (q.2.1 : Fin 2 → ℝ) 1 -
    ((q.1 : Fin 2 → ℝ) i + (q.2.2 : Fin 2 → ℝ) i) / 2} + paretoBox

/-- Definitional unfolding of `paretoPayoff`. -/
lemma paretoPayoff_def (q : paretoSquare × paretoSquare × paretoSquare) :
    paretoPayoff q =
      {fun i : Fin 2 ↦ (q.2.1 : Fin 2 → ℝ) 0 + (q.2.1 : Fin 2 → ℝ) 1 -
        ((q.1 : Fin 2 → ℝ) i + (q.2.2 : Fin 2 → ℝ) i) / 2} + paretoBox :=
  rfl

@[simp, grind =]
lemma mem_paretoPayoff_iff {q : paretoSquare × paretoSquare × paretoSquare} {v : Fin 2 → ℝ} :
    v ∈ paretoPayoff q ↔
      v - (fun i : Fin 2 ↦ (q.2.1 : Fin 2 → ℝ) 0 + (q.2.1 : Fin 2 → ℝ) 1 -
        ((q.1 : Fin 2 → ℝ) i + (q.2.2 : Fin 2 → ℝ) i) / 2) ∈ paretoBox := by
  rw [paretoPayoff_def, Set.singleton_add]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using hb
  · intro hv
    exact ⟨_, hv, add_sub_cancel _ _⟩

private lemma paretoSquare_eq_pi :
    paretoSquare = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_paretoSquare_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two]

private lemma paretoBox_eq_pi :
    paretoBox = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) 0) := by
  ext b
  simp only [mem_paretoBox_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two]

private lemma zero_mem_paretoSquare : (0 : Fin 2 → ℝ) ∈ paretoSquare := by
  simp

private lemma paretoSquare_nonempty : paretoSquare.Nonempty :=
  ⟨0, zero_mem_paretoSquare⟩

private lemma convex_paretoSquare : Convex ℝ paretoSquare := by
  rw [paretoSquare_eq_pi]
  exact convex_pi fun _ _ ↦ convex_Icc 0 1

private lemma isCompact_paretoSquare : IsCompact paretoSquare := by
  rw [paretoSquare_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_paretoBox : IsCompact paretoBox := by
  rw [paretoBox_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isClosed_paretoCone : IsClosed paretoCone :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le continuous_const (continuous_apply 1))

private lemma paretoCone_add_subset : paretoCone + paretoCone ⊆ paretoCone := by
  intro v hv
  rcases Set.mem_add.mp hv with ⟨a, ha, b, hb, rfl⟩
  exact ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩

private lemma paretoCone_smul {c : Fin 2 → ℝ} (hc : c ∈ paretoCone) {t : ℝ} (ht : 0 < t) :
    t • c ∈ paretoCone :=
  ⟨mul_nonneg ht.le hc.1, mul_nonneg ht.le hc.2⟩

/-- The Pareto cone $\mathbb{R}_+^2$ is pointed: $\mathbb{R}_+^2 \cap (-\mathbb{R}_+^2) = \{0\}$. -/
theorem paretoCone_pointed : paretoCone ∩ -paretoCone = {0} := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_neg, mem_paretoCone_iff, Pi.neg_apply, neg_nonneg,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h0', h1'⟩⟩
    ext i
    revert i
    rw [Fin.forall_fin_two]
    simp only [Pi.zero_apply]
    exact ⟨by linarith, by linarith⟩
  · rintro rfl
    simp

/-- The Pareto cone $\mathbb{R}_+^2$ has nonempty interior in $\mathbb{R}^2$. -/
theorem interior_paretoCone_nonempty : (interior paretoCone).Nonempty := by
  refine ⟨fun _ : Fin 2 ↦ (1 : ℝ), mem_interior.mpr ⟨{v : Fin 2 → ℝ | 0 < v 0 ∧ 0 < v 1},
    fun v hv ↦ ⟨hv.1.le, hv.2.le⟩,
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1)), ?_⟩⟩
  norm_num

/-- The constraint correspondence `paretoConstraint` varies genuinely with the state $x \in
[0, 1]^2$. -/
theorem paretoConstraint_nonconstant :
    ∃ x₁ x₂ : paretoSquare, paretoConstraint x₁ ≠ paretoConstraint x₂ := by
  let x₁ : paretoSquare := ⟨0, zero_mem_paretoSquare⟩
  let x₂ : paretoSquare := ⟨fun _ ↦ 1, by norm_num⟩
  refine ⟨x₁, x₂, fun heq ↦ ?_⟩
  have hx₂_mem : x₂ ∈ paretoConstraint x₂ := by
    simp only [mem_paretoConstraint_iff, x₂]
    norm_num
  have hx₂_mem₁ : x₂ ∈ paretoConstraint x₁ := heq ▸ hx₂_mem
  simp only [mem_paretoConstraint_iff, x₁, x₂, Pi.zero_apply] at hx₂_mem₁
  norm_num at hx₂_mem₁

/-- Every value `paretoPayoff q` contains at least two distinct vectors in $\mathbb{R}^2$. -/
theorem paretoPayoff_nontrivial (q : paretoSquare × paretoSquare × paretoSquare) :
    (paretoPayoff q).Nontrivial := by
  let a : Fin 2 → ℝ := fun i ↦ (q.2.1 : Fin 2 → ℝ) 0 + (q.2.1 : Fin 2 → ℝ) 1 -
    ((q.1 : Fin 2 → ℝ) i + (q.2.2 : Fin 2 → ℝ) i) / 2
  refine ⟨a, ?_, a + fun _ ↦ (-1 / 2 : ℝ), ?_, fun h ↦ ?_⟩
  · simp only [mem_paretoPayoff_iff, a, sub_self, mem_paretoBox_iff, Pi.zero_apply, Set.mem_Icc]
    norm_num
  · simp only [mem_paretoPayoff_iff, a, add_sub_cancel_left, mem_paretoBox_iff]
    norm_num
  · have h0 := congrFun h 0
    simp only [Pi.add_apply] at h0
    linarith

private lemma zero_mem_paretoConstraint (x : paretoSquare) :
    (⟨0, zero_mem_paretoSquare⟩ : paretoSquare) ∈ paretoConstraint x := by
  rcases x with ⟨x, hx0, hx1⟩
  simp only [mem_paretoConstraint_iff, Pi.zero_apply, zero_sub, abs_neg]
  constructor <;> rw [abs_of_nonneg (by linarith [hx0.1, hx1.1])] <;> linarith [hx0.2, hx1.2]

private lemma convex_paretoConstraint (x : paretoSquare) :
    Convex ℝ (Subtype.val '' paretoConstraint x) := by
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ t₁ t₂ ht₁ ht₂ ht
  have hw_mem : t₁ • (y₁ : Fin 2 → ℝ) + t₂ • (y₂ : Fin 2 → ℝ) ∈ paretoSquare :=
    convex_paretoSquare y₁.2 y₂.2 ht₁ ht₂ ht
  refine ⟨⟨t₁ • (y₁ : Fin 2 → ℝ) + t₂ • (y₂ : Fin 2 → ℝ), hw_mem⟩, ?_, rfl⟩
  rw [mem_paretoConstraint_iff] at hy₁ hy₂ ⊢
  have hcoord : ∀ i : Fin 2,
      |(y₁ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2| < 3 / 4 →
      |(y₂ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2| < 3 / 4 →
      |t₁ * (y₁ : Fin 2 → ℝ) i + t₂ * (y₂ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2| < 3 / 4 := by
    intro i h₁ h₂
    have h₁' : (y₁ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2 ∈ Set.Ioo (-(3 / 4)) (3 / 4) :=
      abs_lt.mp h₁
    have h₂' : (y₂ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2 ∈ Set.Ioo (-(3 / 4)) (3 / 4) :=
      abs_lt.mp h₂
    have hmem := convex_Ioo (-(3 / 4) : ℝ) (3 / 4) h₁' h₂' ht₁ ht₂ ht
    have heq : t₁ • ((y₁ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2) +
        t₂ • ((y₂ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2) =
        t₁ * (y₁ : Fin 2 → ℝ) i + t₂ * (y₂ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2 := by
      simp only [smul_eq_mul]
      calc t₁ * ((y₁ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2) +
            t₂ * ((y₂ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2)
          = t₁ * (y₁ : Fin 2 → ℝ) i + t₂ * (y₂ : Fin 2 → ℝ) i -
              (t₁ + t₂) * ((x : Fin 2 → ℝ) i / 2) := by ring
        _ = t₁ * (y₁ : Fin 2 → ℝ) i + t₂ * (y₂ : Fin 2 → ℝ) i - (x : Fin 2 → ℝ) i / 2 := by
            rw [ht, one_mul]
    rw [heq] at hmem
    exact abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩
  exact ⟨hcoord 0 hy₁.1 hy₂.1, hcoord 1 hy₁.2 hy₂.2⟩

private lemma hasOpenLowerSections_paretoConstraint : HasOpenLowerSections paretoConstraint := by
  rw [hasOpenLowerSections_iff_isOpen]
  intro y
  have hcont0 : Continuous (fun x : paretoSquare ↦
      |(y : Fin 2 → ℝ) 0 - (x : Fin 2 → ℝ) 0 / 2|) :=
    (continuous_const.sub (((continuous_apply 0).comp continuous_subtype_val).div_const 2)).abs
  have hcont1 : Continuous (fun x : paretoSquare ↦
      |(y : Fin 2 → ℝ) 1 - (x : Fin 2 → ℝ) 1 / 2|) :=
    (continuous_const.sub (((continuous_apply 1).comp continuous_subtype_val).div_const 2)).abs
  exact (isOpen_lt hcont0 continuous_const).inter (isOpen_lt hcont1 continuous_const)

private lemma shrink_sub_half_abs_lt {a b t : ℝ} (hb : b ∈ Set.Icc 0 1)
    (h_abs : |a - b / 2| ≤ 3 / 4) (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    |(1 - t) * a - b / 2| < 3 / 4 := by
  rcases abs_le.mp h_abs with ⟨hlo, hhi⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
  have h_up1 : (1 - t) * a ≤ (1 - t) * (b / 2 + 3 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) h1t
  have h_up2 : 0 < t * (b / 2 + 3 / 4) := mul_pos ht_pos (by linarith [hb.1])
  have h_up3 : (1 - t) * (b / 2 + 3 / 4) - b / 2 = 3 / 4 - t * (b / 2 + 3 / 4) := by ring
  have h_lo1 : (1 - t) * (b / 2 - 3 / 4) ≤ (1 - t) * a :=
    mul_le_mul_of_nonneg_left (by linarith) h1t
  have h_lo2 : 0 < t * (3 / 4 - b / 2) := mul_pos ht_pos (by linarith [hb.2])
  have h_lo3 : (1 - t) * (b / 2 - 3 / 4) - b / 2 = -(3 / 4) + t * (3 / 4 - b / 2) := by ring
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The graph adherence $\overline{A}$ of `paretoConstraint` is lower hemicontinuous on
`paretoSquare`. -/
theorem lowerHemicontinuous_graphAdherence_paretoConstraint :
    LowerHemicontinuous (graphAdherence paretoConstraint) := by
  refine lowerHemicontinuous_graphAdherence_of_subset_closure
    hasOpenLowerSections_paretoConstraint fun x y hy ↦ ?_
  have hclosed_le : IsClosed {p : paretoSquare × paretoSquare |
      |(p.2 : Fin 2 → ℝ) 0 - (p.1 : Fin 2 → ℝ) 0 / 2| ≤ 3 / 4 ∧
      |(p.2 : Fin 2 → ℝ) 1 - (p.1 : Fin 2 → ℝ) 1 / 2| ≤ 3 / 4} := by
    have hc0 : Continuous (fun p : paretoSquare × paretoSquare ↦
        |(p.2 : Fin 2 → ℝ) 0 - (p.1 : Fin 2 → ℝ) 0 / 2|) :=
      (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).sub
        (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).div_const 2)).abs
    have hc1 : Continuous (fun p : paretoSquare × paretoSquare ↦
        |(p.2 : Fin 2 → ℝ) 1 - (p.1 : Fin 2 → ℝ) 1 / 2|) :=
      (((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)).sub
        (((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)).div_const 2)).abs
    exact (isClosed_le hc0 continuous_const).inter (isClosed_le hc1 continuous_const)
  have hgr_sub : correspondenceGraph paretoConstraint ⊆
      {p : paretoSquare × paretoSquare |
        |(p.2 : Fin 2 → ℝ) 0 - (p.1 : Fin 2 → ℝ) 0 / 2| ≤ 3 / 4 ∧
        |(p.2 : Fin 2 → ℝ) 1 - (p.1 : Fin 2 → ℝ) 1 / 2| ≤ 3 / 4} :=
    fun p hp ↦ ⟨(mem_paretoConstraint_iff.mp (mem_correspondenceGraph_iff.mp hp)).1.le,
      (mem_paretoConstraint_iff.mp (mem_correspondenceGraph_iff.mp hp)).2.le⟩
  have hle := closure_minimal hgr_sub hclosed_le (mem_graphAdherence_iff.mp hy)
  rw [mem_closure_iff_nhds]
  intro U hU
  have hγ_cont : Continuous (fun t : ℝ ↦ (1 - t) • (y : Fin 2 → ℝ)) :=
    (continuous_const.sub continuous_id).smul continuous_const
  obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV_open
  have hW_nhds : (fun t : ℝ ↦ (1 - t) • (y : Fin 2 → ℝ)) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
    (hW_open.preimage hγ_cont).mem_nhds (by simpa using hyV)
  obtain ⟨l, u, ⟨hl_neg, hu_pos⟩, hlu_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW_nhds
  let t : ℝ := min (u / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hu_pos) (by norm_num)
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have ht_lt_u : t < u := (min_le_left _ _).trans_lt (half_lt_self hu_pos)
  have hmem_sq : (1 - t) • (y : Fin 2 → ℝ) ∈ paretoSquare := by
    have h0 := zero_mem_paretoSquare
    have hconv := convex_paretoSquare y.2 h0 (sub_nonneg.mpr ht_le_one) ht_pos.le
      (sub_add_cancel 1 t)
    simpa using hconv
  let yt : paretoSquare := ⟨(1 - t) • (y : Fin 2 → ℝ), hmem_sq⟩
  have hytW : (yt : Fin 2 → ℝ) ∈ W := hlu_sub ⟨hl_neg.trans ht_pos, ht_lt_u⟩
  refine ⟨yt, hVU hytW, mem_paretoConstraint_iff.mpr ?_⟩
  exact ⟨shrink_sub_half_abs_lt x.2.1 hle.1 ht_pos ht_le_one,
    shrink_sub_half_abs_lt x.2.2 hle.2 ht_pos ht_le_one⟩

private lemma continuous_paretoBaseMap :
    Continuous (fun q : paretoSquare × paretoSquare × paretoSquare ↦
      fun i : Fin 2 ↦ (q.2.1 : Fin 2 → ℝ) 0 + (q.2.1 : Fin 2 → ℝ) 1 -
        ((q.1 : Fin 2 → ℝ) i + (q.2.2 : Fin 2 → ℝ) i) / 2) := by
  refine continuous_pi fun i ↦ ?_
  have hy : Continuous (fun q : paretoSquare × paretoSquare × paretoSquare ↦
      (q.2.1 : Fin 2 → ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hu : Continuous (fun q : paretoSquare × paretoSquare × paretoSquare ↦
      (q.1 : Fin 2 → ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun q : paretoSquare × paretoSquare × paretoSquare ↦
      (q.2.2 : Fin 2 → ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (((continuous_apply 0).comp hy).add ((continuous_apply 1).comp hy)).sub
    ((((continuous_apply i).comp hu).add ((continuous_apply i).comp hz)).div_const 2)

private lemma upperHemicontinuous_paretoPayoff : UpperHemicontinuous paretoPayoff := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro q₀ O hO hsub
  let g : paretoSquare × paretoSquare × paretoSquare → (Fin 2 → ℝ) :=
    fun q i ↦ (q.2.1 : Fin 2 → ℝ) 0 + (q.2.1 : Fin 2 → ℝ) 1 -
      ((q.1 : Fin 2 → ℝ) i + (q.2.2 : Fin 2 → ℝ) i) / 2
  let Φ : (paretoSquare × paretoSquare × paretoSquare) × (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun p ↦ g p.1 + p.2
  have hΦ_cont : Continuous Φ :=
    (continuous_paretoBaseMap.comp continuous_fst).add continuous_snd
  have hprod : ({q₀} : Set (paretoSquare × paretoSquare × paretoSquare)) ×ˢ paretoBox ⊆
      Φ ⁻¹' O := by
    rintro ⟨q, b⟩ ⟨rfl, hb⟩
    exact hsub (by rw [paretoPayoff_def]; exact Set.add_mem_add (Set.mem_singleton _) hb)
  obtain ⟨V, W, hV_open, _, hqV, hBW, hVW⟩ := generalized_tube_lemma
    (s := {q₀}) isCompact_singleton isCompact_paretoBox (hO.preimage hΦ_cont) hprod
  refine Filter.mem_of_superset (hV_open.mem_nhds (hqV rfl)) fun q hq v hv ↦ ?_
  rw [paretoPayoff_def] at hv
  rcases Set.mem_add.mp hv with ⟨a, ha, b, hb, rfl⟩
  rw [Set.mem_singleton_iff.mp ha]
  have hqb : (q, b) ∈ V ×ˢ W := ⟨hq, hBW hb⟩
  exact hVW hqb

private lemma isCompact_paretoPayoff (q : paretoSquare × paretoSquare × paretoSquare) :
    IsCompact (paretoPayoff q) := by
  rw [paretoPayoff_def]
  exact isCompact_singleton.add isCompact_paretoBox

private lemma isLowerConeContinuous_paretoPayoff (y : paretoSquare) :
    IsLowerConeContinuous (-paretoCone)
      (fun p : paretoSquare × paretoSquare ↦ paretoPayoff (p.1, y, p.2)) := by
  rw [isLowerConeContinuous_neg_iff]
  intro p₀ U hU
  let g : paretoSquare × paretoSquare → (Fin 2 → ℝ) :=
    fun p i ↦ (y : Fin 2 → ℝ) 0 + (y : Fin 2 → ℝ) 1 -
      ((p.1 : Fin 2 → ℝ) i + (p.2 : Fin 2 → ℝ) i) / 2
  have hg_cont : Continuous g :=
    continuous_paretoBaseMap.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have h0C : (0 : Fin 2 → ℝ) ∈ paretoCone := by simp
  obtain ⟨V, hV, hVg⟩ := isLowerConeContinuous_neg_iff.mp
    (isLowerConeContinuous_neg_singleton hg_cont h0C) p₀ U hU
  refine ⟨V, hV, fun p hp v hv ↦ ?_⟩
  rw [paretoPayoff_def] at hv
  rcases Set.mem_add.mp hv with ⟨a, ha, b, hb, rfl⟩
  rw [Set.mem_singleton_iff.mp ha]
  have hg_mem : g p₀ ∈ ({g p} : Set (Fin 2 → ℝ)) + U + paretoCone := hVg p hp rfl
  rcases Set.mem_add.mp hg_mem with ⟨wu, hwu, c, hc, hsum₁⟩
  rcases Set.mem_add.mp hwu with ⟨_, ha', u, hu, rfl⟩
  rw [Set.mem_singleton_iff.mp ha'] at hsum₁
  have heq : g p₀ + b = (g p + b) + u + c := by
    rw [← hsum₁]
    abel
  rw [heq, paretoPayoff_def]
  exact Set.add_mem_add
    (Set.add_mem_add (Set.add_mem_add (Set.mem_singleton _) hb) hu) hc

private lemma isProperlyConeQuasiconvex_paretoPayoff (u z : paretoSquare) :
    IsProperlyConeQuasiconvex paretoSquare paretoCone
      (fun y : paretoSquare ↦ paretoPayoff (u, y, z)) := by
  rw [isProperlyConeQuasiconvex_iff]
  intro y₁ y₂ t ht w hw
  have hsum_eq : (w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1 =
      t * ((y₁ : Fin 2 → ℝ) 0 + (y₁ : Fin 2 → ℝ) 1) +
        (1 - t) * ((y₂ : Fin 2 → ℝ) 0 + (y₂ : Fin 2 → ℝ) 1) := by
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    linarith
  have hge : (w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1 ≤
        (y₁ : Fin 2 → ℝ) 0 + (y₁ : Fin 2 → ℝ) 1 ∨
      (w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1 ≤
        (y₂ : Fin 2 → ℝ) 0 + (y₂ : Fin 2 → ℝ) 1 := by
    by_contra! hlt
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [zero_mul, sub_zero, one_mul, zero_add] at hsum_eq
      linarith [hlt.2]
    · have h1 : t * ((y₁ : Fin 2 → ℝ) 0 + (y₁ : Fin 2 → ℝ) 1) <
          t * ((w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1) :=
        mul_lt_mul_of_pos_left hlt.1 ht_pos
      have h2 : (1 - t) * ((y₂ : Fin 2 → ℝ) 0 + (y₂ : Fin 2 → ℝ) 1) ≤
          (1 - t) * ((w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1) :=
        mul_le_mul_of_nonneg_left hlt.2.le (sub_nonneg.mpr ht.2)
      have h3 : t * ((w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1) +
          (1 - t) * ((w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1) =
          (w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1 := by ring
      linarith
  have hinc : ∀ y : paretoSquare,
      (w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1 ≤ (y : Fin 2 → ℝ) 0 + (y : Fin 2 → ℝ) 1 →
        paretoPayoff (u, y, z) ⊆ paretoPayoff (u, w, z) + paretoCone := by
    intro y hle v hv
    rw [paretoPayoff_def] at hv ⊢
    rcases Set.mem_add.mp hv with ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
    let d : ℝ := ((y : Fin 2 → ℝ) 0 + (y : Fin 2 → ℝ) 1) -
      ((w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1)
    have hd_nonneg : 0 ≤ d := sub_nonneg.mpr hle
    have hc_cone : (fun _ : Fin 2 ↦ d) ∈ paretoCone := ⟨hd_nonneg, hd_nonneg⟩
    refine Set.mem_add.mpr ⟨(fun i : Fin 2 ↦ (w : Fin 2 → ℝ) 0 + (w : Fin 2 → ℝ) 1 -
      ((u : Fin 2 → ℝ) i + (z : Fin 2 → ℝ) i) / 2) + b,
      Set.add_mem_add (Set.mem_singleton _) hb, fun _ ↦ d, hc_cone, ?_⟩
    ext i
    simp only [Pi.add_apply, d]
    ring
  rcases hge with h₁ | h₂
  · exact Or.inl (hinc y₁ h₁)
  · exact Or.inr (hinc y₂ h₂)

private lemma exists_mem_paretoConstraint_not_subset_paretoCone (x : paretoSquare) :
    ∃ y ∈ paretoConstraint x,
      ∀ u ∈ graphAdherence paretoConstraint x,
        ∀ z ∈ graphAdherence paretoConstraint x, ¬ paretoPayoff (u, y, z) ⊆ paretoCone := by
  let y₀ : paretoSquare := ⟨0, zero_mem_paretoSquare⟩
  refine ⟨y₀, zero_mem_paretoConstraint x, fun u _ z _ hsub ↦ ?_⟩
  let v : Fin 2 → ℝ :=
    (fun i : Fin 2 ↦ (y₀ : Fin 2 → ℝ) 0 + (y₀ : Fin 2 → ℝ) 1 -
      ((u : Fin 2 → ℝ) i + (z : Fin 2 → ℝ) i) / 2) + fun _ ↦ (-1 / 2 : ℝ)
  have hv_mem : v ∈ paretoPayoff (u, y₀, z) := by
    rw [paretoPayoff_def]
    refine Set.add_mem_add (Set.mem_singleton _) ?_
    rw [mem_paretoBox_iff]
    norm_num
  have hvC := (mem_paretoCone_iff.mp (hsub hv_mem)).1
  have hu0 : 0 ≤ (u : Fin 2 → ℝ) 0 := u.2.1.1
  have hz0 : 0 ≤ (z : Fin 2 → ℝ) 0 := z.2.1.1
  simp only [v, y₀, Pi.add_apply, Pi.zero_apply] at hvC
  linarith

/-- On the two-dimensional unit square $[0, 1]^2$ with the Pareto cone $\mathbb{R}_+^2$, state
constraint `paretoConstraint`, and multi-valued box payoff `paretoPayoff`, there exists a fixed
point $x^* \in A(x^*)$ solving the generalized strong vector quasi-equilibrium problem via
`exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex`. -/
theorem exists_fixedPt_isGSVQEPSolution_paretoSquare :
    ∃ xStar : paretoSquare,
      xStar ∈ paretoConstraint xStar ∧
        IsGSVQEPSolution paretoCone paretoConstraint paretoPayoff xStar :=
  exists_fixedPt_isGSVQEPSolution_of_properlyConeQuasiconvex
    paretoSquare_nonempty convex_paretoSquare isCompact_paretoSquare
    isClosed_paretoCone paretoCone_add_subset
    convex_paretoConstraint hasOpenLowerSections_paretoConstraint
    exists_mem_paretoConstraint_not_subset_paretoCone
    isLowerConeContinuous_paretoPayoff isProperlyConeQuasiconvex_paretoPayoff

/-- On the two-dimensional unit square $[0, 1]^2$ with the Pareto cone $\mathbb{R}_+^2$, state
constraint `paretoConstraint`, and multi-valued box payoff `paretoPayoff`, all hypotheses of the
interior-shift existence theorem
`exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous` hold jointly and yield a
solution of the generalized strong vector quasi-equilibrium problem. -/
theorem exists_isGSVQEPSolution_paretoSquare :
    ∃ xStar : paretoSquare,
      IsGSVQEPSolution paretoCone paretoConstraint paretoPayoff xStar :=
  exists_isGSVQEPSolution_of_properlyConeQuasiconvex_of_upperHemicontinuous
    paretoSquare_nonempty convex_paretoSquare isCompact_paretoSquare
    isClosed_paretoCone paretoCone_add_subset
    (fun _ hc _ ht ↦ paretoCone_smul hc ht) interior_paretoCone_nonempty
    convex_paretoConstraint hasOpenLowerSections_paretoConstraint
    lowerHemicontinuous_graphAdherence_paretoConstraint
    upperHemicontinuous_paretoPayoff isCompact_paretoPayoff
    (fun x ↦
      let ⟨y, hyA, hy⟩ := exists_mem_paretoConstraint_not_subset_paretoCone x
      ⟨y, hyA, fun u hu z hz hsub ↦ hy u hu z hz (hsub.trans interior_subset)⟩)
    isLowerConeContinuous_paretoPayoff isProperlyConeQuasiconvex_paretoPayoff

end ParetoSquareBenchmark

end Papers.arxiv_1605_03127
