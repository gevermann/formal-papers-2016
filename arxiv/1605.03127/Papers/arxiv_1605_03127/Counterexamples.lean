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

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples for Statement Discrepancies in Generalized Strong Vector Quasi-Equilibrium

This module formalizes counterexamples on canonical real topological vector space carriers
documenting four statement discrepancies in Monica Patriche, *On the existence of solutions for a
generalized strong vector quasi-equilibrium problem* (`arXiv:1605.03127v1`):

- Cone triviality inside compact sets
  (`Papers.arxiv_1605_03127.eq_zero_of_mem_cone_subset_isCompact`,
  `Papers.arxiv_1605_03127.interior_eq_empty_of_cone_subset_isCompact`, and
  `Papers.arxiv_1605_03127.subspace_interior_eq_empty_of_cone_subset_unitInterval`), showing that no
  cone contained in a compact subset of a nontrivial Hausdorff real topological vector space can
  have nonempty interior.
- Approximation-locus non-inclusion and adherence-vs-fiber upper-section inequality
  (`Papers.arxiv_1605_03127.counterexample_theorem5_approx_not_subset_target` and
  `Papers.arxiv_1605_03127.counterexample_theorem5_literal_upper_section_ne`) on
  $X = [0, 1] \subseteq \mathbb{R}$.
- Non-existence of fixed-point strong vector quasi-equilibrium solutions under the interior-cone
  avoidance hypothesis (`Papers.arxiv_1605_03127.counterexample_literal_theorem6`) on $X = [0, 1]$
  with $C = [0, \infty)$.
- Non-existence of generalized strong vector quasi-equilibrium solutions under the literal
  approximation hypotheses (`Papers.arxiv_1605_03127.counterexample_literal_theorem7`) on
  $X = [0, 1]$ with $C = [0, \infty)$.

## Main declarations

- `Papers.arxiv_1605_03127.eq_zero_of_mem_cone_subset_isCompact`,
  `Papers.arxiv_1605_03127.interior_eq_empty_of_cone_subset_isCompact`,
  `Papers.arxiv_1605_03127.subspace_interior_eq_empty_of_cone_subset_unitInterval`: every cone
  inside a compact subset of a Hausdorff real topological vector space is contained in $\{0\}$ and
  has empty ambient and subspace interior.
- `Papers.arxiv_1605_03127.nonzeroSecondCoordCorrespondence`,
  `Papers.arxiv_1605_03127.invThresholdCorrespondence`,
  `Papers.arxiv_1605_03127.counterexample_theorem5_approx_not_subset_target`: counterexample showing
  that open-neighborhood approximation does not force $G_k \subseteq \mathcal{C}$ for any $k \in
  \mathbb{N}^+$.
- `Papers.arxiv_1605_03127.strictSubunitCorrespondence`,
  `Papers.arxiv_1605_03127.rightEndpointCorrespondence`,
  `Papers.arxiv_1605_03127.counterexample_theorem5_literal_upper_section_ne`: counterexample
  separating literal fiber disjointness from graph-adherence disjointness on upper sections.
- `Papers.arxiv_1605_03127.halfLowerPuncturedTopCorrespondence`,
  `Papers.arxiv_1605_03127.bilinearBoundaryTrifunction`,
  `Papers.arxiv_1605_03127.counterexample_literal_theorem6`: counterexample to the literal
  formulation of Section 3's first main existence statement when condition b) excludes
  $\mathrm{int}\,C$ rather than $C$.
- `Papers.arxiv_1605_03127.slidingHalfIntervalCorrespondence`,
  `Papers.arxiv_1605_03127.shiftedLinearTrifunction`,
  `Papers.arxiv_1605_03127.farEndpointStepApprox`,
  `Papers.arxiv_1605_03127.counterexample_literal_theorem7`: counterexample to the literal
  formulation of Section 3's approximation existence statement when condition d1) quantifies
  $z \in A(x)$ and excludes $\mathrm{int}\,C$.

## Source correspondence

Anchored to `arXiv:1605.03127v1` (`main.tex`):

- Section 1 standing cone assumption (`main.tex` lines 61–64):
  `Papers.arxiv_1605_03127.eq_zero_of_mem_cone_subset_isCompact`,
  `Papers.arxiv_1605_03127.interior_eq_empty_of_cone_subset_isCompact`,
  `Papers.arxiv_1605_03127.subspace_interior_eq_empty_of_cone_subset_unitInterval`.
- Section 2 Theorem 4 condition d) (`main.tex` line 279) and Theorem 5 proof (`main.tex` lines 325,
  354, 364–366): `Papers.arxiv_1605_03127.nonzeroSecondCoordCorrespondence`,
  `Papers.arxiv_1605_03127.invThresholdCorrespondence`,
  `Papers.arxiv_1605_03127.counterexample_theorem5_approx_not_subset_target`,
  `Papers.arxiv_1605_03127.strictSubunitCorrespondence`,
  `Papers.arxiv_1605_03127.rightEndpointCorrespondence`,
  `Papers.arxiv_1605_03127.counterexample_theorem5_literal_upper_section_ne`.
- Section 3 Theorem 6 condition b) (`main.tex` lines 389–421):
  `Papers.arxiv_1605_03127.halfLowerPuncturedTopCorrespondence`,
  `Papers.arxiv_1605_03127.bilinearBoundaryTrifunction`,
  `Papers.arxiv_1605_03127.counterexample_literal_theorem6`.
- Section 3 Theorem 7 condition d) (`main.tex` lines 510–560):
  `Papers.arxiv_1605_03127.slidingHalfIntervalCorrespondence`,
  `Papers.arxiv_1605_03127.shiftedLinearTrifunction`,
  `Papers.arxiv_1605_03127.farEndpointStepApprox`,
  `Papers.arxiv_1605_03127.counterexample_literal_theorem7`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for detailed notes and repaired existence theorems:

- In Section 1 (`main.tex` lines 63–64, `arXiv:1605.03127v1`), $C$ is written as a closed convex
  cone satisfying $C \subset X$ and $\mathrm{int}\,C \neq \emptyset$ with $F : X \times X \times X
  \to 2^X$; because $X$ is compact, any cone $C \subseteq X$ satisfies $C \subseteq \{0\}$ and has
  empty interior, so $C$ and values of $F$ must instead lie in an ambient real topological vector
  space (such as $E$ or a target space $Y$, as in `main.tex` lines 116–123).
- In Section 2 Theorem 4 condition d) (`main.tex` line 279) and the proof of Theorem 5 (`main.tex`
  lines 364–366), the printed conclusion $G_k \subseteq \mathcal{C}$ does not follow from
  open-neighborhood approximation $G_k \subseteq G$, and in Theorem 5 (`main.tex` lines 325 vs 354)
  defining $U_k$ via $A(x)$ rather than $\overline{A}(x)$ breaks the claimed equality
  $G_k^+(x) = U_k^+(x) \cap A(x)$.
- In Section 3 Theorem 6 condition b) (`main.tex` lines 397–400), requiring
  $F(u, y, z) \not\subseteq \mathrm{int}\,C$ rather than $F(u, y, z) \not\subseteq C$ allows
  boundary values in $\partial C$ and fails to imply the conclusion of Theorem 6.
- In Section 3 Theorem 7 condition d) (`main.tex` lines 529–536), quantifying $z \in A(x)$ in d1)
  while defining $U_k$ with $z \in \overline{A}(x)$ (together with $\not\subseteq \mathrm{int}\,C$
  rather than $\not\subseteq C$) allows $U_k = \emptyset$ and fails to imply existence of a
  solution.
-/

public section

open scoped Pointwise Topology

namespace Papers.arxiv_1605_03127

/-! ### Cones Contained in Compact Subsets -/

section CompactCone

/-- In any Hausdorff real topological vector space $E$, every element of a subset $C \subseteq X$
closed under positive real scalar multiplication inside a compact set $X \subseteq E$ must equal
$0$. -/
theorem eq_zero_of_mem_cone_subset_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℝ E] {X C : Set E}
    (hX_compact : IsCompact X) (hCX : C ⊆ X)
    (hC_cone : ∀ c ∈ C, ∀ t : ℝ, 0 < t → t • c ∈ C) :
    ∀ c ∈ C, c = 0 := by
  intro c hc
  by_contra hc0
  let u : ℕ → E := fun n ↦ ((n : ℝ) + 1) • c
  have huX : ∀ n : ℕ, u n ∈ X := fun n ↦
    hCX (hC_cone c hc ((n : ℝ) + 1) (Nat.cast_add_one_pos n))
  obtain ⟨xStar, -, hxStar_cl⟩ := hX_compact.exists_clusterPt
    (f := Filter.map u Filter.atTop)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall huX)))
  obtain ⟨W₀, Wc, hW₀_open, _, h0W₀, hcWc, hdisj⟩ := t2_separation (Ne.symm hc0)
  have hsmul_nhds : (fun p : ℝ × E ↦ p.1 • p.2) ⁻¹' W₀ ∈ 𝓝 ((0 : ℝ), xStar) := by
    refine continuous_smul.continuousAt (hW₀_open.mem_nhds ?_)
    simpa only [zero_smul] using h0W₀
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsmul_nhds
  rcases hsmul_nhds with ⟨U, hU, V, hV, hUV⟩
  have hinv_tendsto : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hev_U : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) + 1)⁻¹ ∈ U := hinv_tendsto hU
  have hfreq_V : ∃ᶠ n : ℕ in Filter.atTop, u n ∈ V := by
    rw [ClusterPt, Filter.inf_neBot_iff_frequently_left] at hxStar_cl
    exact hxStar_cl hV
  obtain ⟨n, hnV, hnU⟩ := (hfreq_V.and_eventually hev_U).exists
  have hmem : (((n : ℝ) + 1)⁻¹) • u n ∈ W₀ := @hUV (((n : ℝ) + 1)⁻¹, u n) ⟨hnU, hnV⟩
  have hne : (n : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos n).ne'
  have hcancel : (((n : ℝ) + 1)⁻¹) • u n = c := by
    dsimp [u]
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [hcancel] at hmem
  exact Set.disjoint_left.mp hdisj hmem hcWc

/-- In any nontrivial Hausdorff real topological vector space $E$, every subset $C \subseteq X$
closed under positive real scalar multiplication inside a compact set $X \subseteq E$ has empty
interior. -/
theorem interior_eq_empty_of_cone_subset_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [ContinuousSMul ℝ E] [Nontrivial E] {X C : Set E}
    (hX_compact : IsCompact X) (hCX : C ⊆ X)
    (hC_cone : ∀ c ∈ C, ∀ t : ℝ, 0 < t → t • c ∈ C) :
    interior C = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx0 : x = 0 :=
    eq_zero_of_mem_cone_subset_isCompact hX_compact hCX hC_cone x (interior_subset hx)
  subst hx0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hcont : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have hnhds : (fun t : ℝ ↦ t • v) ⁻¹' interior C ∈ 𝓝 (0 : ℝ) := by
    refine hcont.continuousAt (isOpen_interior.mem_nhds ?_)
    simpa only [zero_smul] using hx
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hhalf_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
    linarith
  have hv_mem : (ε / 2) • v ∈ C := interior_subset (hball hhalf_mem)
  have hv_zero : (ε / 2) • v = 0 :=
    eq_zero_of_mem_cone_subset_isCompact hX_compact hCX hC_cone _ hv_mem
  have hhalf_ne : ε / 2 ≠ 0 := (half_pos hε_pos).ne'
  have hv_eq : v = 0 := by
    rw [← one_smul ℝ v, ← inv_mul_cancel₀ hhalf_ne, mul_smul, hv_zero, smul_zero]
  exact hv hv_eq

/-- For every subset $C \subseteq [0, 1]$ of $\mathbb{R}$ closed under positive real scalar
multiplication, even the subspace interior of $C \cap [0, 1]$ inside $[0, 1]$ is empty. -/
theorem subspace_interior_eq_empty_of_cone_subset_unitInterval {C : Set ℝ}
    (hCX : C ⊆ Set.Icc (0 : ℝ) 1) (hC_cone : ∀ c ∈ C, ∀ t : ℝ, 0 < t → t • c ∈ C) :
    interior ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' C) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxC : (x : ℝ) ∈ C :=
    @interior_subset _ _ ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' C) x hx
  have hx0 : (x : ℝ) = 0 :=
    eq_zero_of_mem_cone_subset_isCompact isCompact_Icc hCX hC_cone (x : ℝ) hxC
  have hnhds : (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' C ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp hx
  rw [nhds_induced, Filter.mem_comap] at hnhds
  rcases hnhds with ⟨U, hU, hsub⟩
  rw [hx0] at hU
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
  have hδ_Icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le, (min_le_right _ _).trans (by norm_num)⟩
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hδC : δ ∈ C := @hsub ⟨δ, hδ_Icc⟩ (hball hδ_ball)
  have hδ0 : δ = 0 := eq_zero_of_mem_cone_subset_isCompact isCompact_Icc hCX hC_cone δ hδC
  exact hδ_pos.ne' hδ0

end CompactCone

/-! ### Shared Unit-Interval and Nonnegative-Ray Infrastructure -/

section SharedHelpers

private lemma unitInterval_zero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

private lemma unitInterval_one_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

private lemma unitInterval_threeQuarters_mem : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> norm_num

private lemma nonnegRay_properties :
    let C : Set ℝ := Set.Ici (0 : ℝ)
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ (∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C) ∧
      C ∩ -C ⊆ {(0 : ℝ)} ∧ (interior C).Nonempty := by
  refine ⟨⟨0, le_rfl⟩, isClosed_Ici, convex_Ici 0, fun _ hc _ ht ↦ mul_nonneg ht hc, ?_, ?_⟩
  · intro c ⟨hc1, hc2⟩
    simp only [Set.mem_Ici, Set.mem_neg, Set.mem_singleton_iff] at hc1 hc2 ⊢
    linarith
  · rw [interior_Ici]; exact ⟨1, zero_lt_one⟩

private lemma upperHemicontinuous_singleton_of_continuous {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {g : α → β} (hg : Continuous g) :
    UpperHemicontinuous (fun x ↦ ({g x} : Set β)) :=
  (show UpperHemicontinuous (fun y : β ↦ ({y} : Set β)) from fun _ _ ht ↦ by
    dsimp only at ht; rw [nhdsSet_singleton] at ht
    obtain ⟨U, hUt, hU, hyU⟩ := mem_nhds_iff.mp ht
    filter_upwards [hU.mem_nhds hyU] with _ hy'
    rw [nhdsSet_singleton]
    exact Filter.mem_of_superset (hU.mem_nhds hy') hUt).comp hg

end SharedHelpers

/-! ### Approximation Inclusion and Adherence-Section Counterexamples -/

section ApproximationCounterexamples

/-- Correspondence $P : [0, 1] \times [0, 1] \to \mathcal{P}([0, 1])$ given by
$P(x, y) := \{u \in [0, 1] \mid y \neq 0\}$. -/
@[expose] def nonzeroSecondCoordCorrespondence
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  {_u : Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) ≠ 0}

/-- Definitional unfolding of `nonzeroSecondCoordCorrespondence`. -/
lemma nonzeroSecondCoordCorrespondence_def (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    nonzeroSecondCoordCorrespondence p = {_u : Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) ≠ 0} := rfl

/-- Membership characterization for `nonzeroSecondCoordCorrespondence`. -/
@[simp, grind =]
lemma mem_nonzeroSecondCoordCorrespondence_iff
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} {u : Set.Icc (0 : ℝ) 1} :
    u ∈ nonzeroSecondCoordCorrespondence p ↔ (p.2 : ℝ) ≠ 0 := Iff.rfl

/-- Sequence of correspondences $P_k : [0, 1] \times [0, 1] \to \mathcal{P}([0, 1])$ given by
$P_k(x, y) := \{u \in [0, 1] \mid k^{-1} < y\}$ for $k \in \mathbb{N}^+$. -/
@[expose] def invThresholdCorrespondence (k : ℕ+)
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  {_u : Set.Icc (0 : ℝ) 1 | (k : ℝ)⁻¹ < (p.2 : ℝ)}

/-- Definitional unfolding of `invThresholdCorrespondence`. -/
lemma invThresholdCorrespondence_def (k : ℕ+) (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    invThresholdCorrespondence k p = {_u : Set.Icc (0 : ℝ) 1 | (k : ℝ)⁻¹ < (p.2 : ℝ)} := rfl

/-- Membership characterization for `invThresholdCorrespondence`. -/
@[simp, grind =]
lemma mem_invThresholdCorrespondence_iff {k : ℕ+}
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} {u : Set.Icc (0 : ℝ) 1} :
    u ∈ invThresholdCorrespondence k p ↔ (k : ℝ)⁻¹ < (p.2 : ℝ) := Iff.rfl

private lemma graphAdherence_const_univ {α : Type*} [TopologicalSpace α] (x : α) :
    graphAdherence (fun _ : α ↦ (Set.univ : Set α)) x = Set.univ :=
  Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ subset_graphAdherence trivial⟩

private lemma univ_inter_nonzeroSecondCoord_eq_empty_iff
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    graphAdherence (fun _ : Set.Icc (0 : ℝ) 1 ↦ (Set.univ : Set (Set.Icc (0 : ℝ) 1))) p.1 ∩
        nonzeroSecondCoordCorrespondence p = ∅ ↔ (p.2 : ℝ) = 0 := by
  rw [graphAdherence_const_univ, Set.univ_inter, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ by_contra fun hne ↦ h ⟨0, unitInterval_zero_mem⟩
    (mem_nonzeroSecondCoordCorrespondence_iff.mpr hne),
    fun h u hu ↦ (mem_nonzeroSecondCoordCorrespondence_iff.mp hu) h⟩

private lemma univ_inter_invThreshold_eq_empty_iff (k : ℕ+)
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    graphAdherence (fun _ : Set.Icc (0 : ℝ) 1 ↦ (Set.univ : Set (Set.Icc (0 : ℝ) 1))) p.1 ∩
        invThresholdCorrespondence k p = ∅ ↔ (p.2 : ℝ) ≤ (k : ℝ)⁻¹ := by
  rw [graphAdherence_const_univ, Set.univ_inter, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ le_of_not_gt fun hlt ↦
    h ⟨0, unitInterval_zero_mem⟩ (mem_invThresholdCorrespondence_iff.mpr hlt),
    fun hle _ hlt ↦ not_lt_of_ge hle (mem_invThresholdCorrespondence_iff.mp hlt)⟩

private lemma literal_univ_inter_invThreshold_eq_empty_iff (k : ℕ+)
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ∩ invThresholdCorrespondence k p = ∅ ↔
      (p.2 : ℝ) ≤ (k : ℝ)⁻¹ := by
  rw [Set.univ_inter, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ le_of_not_gt fun hlt ↦
    h ⟨0, unitInterval_zero_mem⟩ (mem_invThresholdCorrespondence_iff.mpr hlt),
    fun hle _ hlt ↦ not_lt_of_ge hle (mem_invThresholdCorrespondence_iff.mp hlt)⟩

/-- On $X = [0, 1] \subseteq \mathbb{R}$ with $A(x) = X$, $P(x, y) = \{u \in X \mid y \neq 0\}$,
and $P_k(x, y) = \{u \in X \mid k^{-1} < y\}$, all hypotheses of open-neighborhood approximation
for disjointness correspondences hold, yet for no $k \in \mathbb{N}^+$ is the $k$-th approximating
locus contained in the target closed locus. -/
theorem counterexample_theorem5_approx_not_subset_target :
    let X : Set ℝ := Set.Icc (0 : ℝ) 1
    let A : X → Set X := fun _ ↦ Set.univ
    let P : X × X → Set X := nonzeroSecondCoordCorrespondence
    let Pseq : ℕ+ → X × X → Set X := invThresholdCorrespondence
    X.Nonempty ∧ Convex ℝ X ∧ IsCompact X ∧
      (∀ x : X, (A x).Nonempty) ∧ (∀ x : X, Convex ℝ (Subtype.val '' A x)) ∧
      HasOpenLowerSections A ∧
      IsClosed {p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∧
      ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
        correspondenceGraph (graphAdherence A)).Nonempty ∧
      (∀ (k : ℕ+) (x : X),
        Convex ℝ (Subtype.val '' {y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅})) ∧
      (∀ (k : ℕ+) (x : X),
        ({y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅} ∩ A x).Nonempty) ∧
      (∀ (k : ℕ+) (y : X), IsOpen {x : X | graphAdherence A x ∩ Pseq k (x, y) = ∅}) ∧
      (∀ (k : ℕ+) (p : X × X), Pseq k p ⊆ Pseq (k + 1) p) ∧
      (∀ O : Set (X × X), IsOpen O →
        ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
          correspondenceGraph (graphAdherence A)) ⊆ O →
        ∃ k : ℕ+, ({p : X × X | graphAdherence A p.1 ∩ Pseq k p = ∅} ∩
          correspondenceGraph A) ⊆ O) ∧
      (∀ O : Set (X × X), IsOpen O →
        ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
          correspondenceGraph (graphAdherence A)) ⊆ O →
        ∃ k : ℕ+, ({p : X × X | A p.1 ∩ Pseq k p = ∅} ∩ correspondenceGraph A) ⊆ O) ∧
      (¬ ∃ k : ℕ+,
        ({p : X × X | graphAdherence A p.1 ∩ Pseq k p = ∅} ∩ correspondenceGraph A) ⊆
          ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
            correspondenceGraph (graphAdherence A))) ∧
      (¬ ∃ k : ℕ+,
        ({p : X × X | A p.1 ∩ Pseq k p = ∅} ∩ correspondenceGraph A) ⊆
          ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
            correspondenceGraph (graphAdherence A))) := by
  let X : Set ℝ := Set.Icc (0 : ℝ) 1
  let A : X → Set X := fun _ ↦ Set.univ
  let P : X × X → Set X := nonzeroSecondCoordCorrespondence
  let Pseq : ℕ+ → X × X → Set X := invThresholdCorrespondence
  have hX_compact : IsCompact X := isCompact_Icc
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_compact
  let x₀ : X := ⟨0, unitInterval_zero_mem⟩
  have hhc4 : ∀ O : Set (X × X), IsOpen O →
      ({p : X × X | graphAdherence A p.1 ∩ P p = ∅} ∩
        correspondenceGraph (graphAdherence A)) ⊆ O →
      ∃ k : ℕ+, ({p : X × X | graphAdherence A p.1 ∩ Pseq k p = ∅} ∩
        correspondenceGraph A) ⊆ O := by
    intro O hO hsub
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ p : X × X, (p.2 : ℝ) ≤ ((n.succPNat : ℝ))⁻¹ ∧ p ∈ Oᶜ := fun n ↦
      let ⟨p, hpG, hpO⟩ := Set.not_subset.mp (hnot n.succPNat)
      ⟨p, (univ_inter_invThreshold_eq_empty_iff n.succPNat p).mp hpG.1, hpO⟩
    choose pseq hp_le hp_compl using hex
    obtain ⟨pStar, hpStar_compl, hpStar_cl⟩ := hO.isClosed_compl.isCompact.exists_clusterPt
      (f := Filter.map pseq Filter.atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hp_compl)))
    have htend : Filter.Tendsto (fun n : ℕ ↦ (pseq n).2.1) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹))
        tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
        (fun n ↦ (pseq n).2.2.1) (fun n ↦ by simpa using hp_le n)
    have hpStar_cl2 : ClusterPt (pStar.2 : ℝ)
        (Filter.map (fun n : ℕ ↦ (pseq n).2.1) Filter.atTop) := by
      have hcont2 : Continuous (fun p : X × X ↦ (p.2 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      have hmap := hpStar_cl.map hcont2.continuousAt Filter.tendsto_map
      rwa [Filter.map_map, Function.comp_def] at hmap
    have hpStar_zero : (pStar.2 : ℝ) = 0 := eq_of_nhds_neBot (hpStar_cl2.mono htend)
    exact hpStar_compl (hsub
      ⟨(univ_inter_nonzeroSecondCoord_eq_empty_iff pStar).mpr hpStar_zero,
        mem_correspondenceGraph_iff.mpr (subset_graphAdherence trivial)⟩)
  refine ⟨⟨0, unitInterval_zero_mem⟩, convex_Icc 0 1, hX_compact,
    fun _ ↦ ⟨x₀, trivial⟩, ?_, HasOpenLowerSections.const, ?_, ?_, ?_, ?_, ?_, ?_,
    hhc4, ?_, ?_, ?_⟩
  · intro _
    rw [Set.image_univ, Subtype.range_coe]
    exact convex_Icc 0 1
  · have heq : {p : X × X | graphAdherence A p.1 ∩ P p = ∅} = {p : X × X | (p.2 : ℝ) = 0} :=
      Set.ext univ_inter_nonzeroSecondCoord_eq_empty_iff
    rw [heq]
    exact isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  · exact ⟨(x₀, x₀), (univ_inter_nonzeroSecondCoord_eq_empty_iff (x₀, x₀)).mpr rfl,
      mem_correspondenceGraph_iff.mpr (subset_graphAdherence trivial)⟩
  · intro k x
    have heq : Subtype.val '' {y : X | graphAdherence A x ∩ Pseq k (x, y) = ∅} =
        X ∩ Set.Iic (k : ℝ)⁻¹ := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun ⟨y, hy, hyr⟩ ↦
        ⟨hyr ▸ y.2, hyr ▸ (univ_inter_invThreshold_eq_empty_iff k (x, y)).mp hy⟩,
        fun ⟨hrX, hrk⟩ ↦ ⟨⟨r, hrX⟩,
          (univ_inter_invThreshold_eq_empty_iff k (x, ⟨r, hrX⟩)).mpr hrk, rfl⟩⟩
    rw [heq]
    exact (convex_Icc 0 1).inter (convex_Iic _)
  · intro k x
    exact ⟨x₀, (univ_inter_invThreshold_eq_empty_iff k (x, x₀)).mpr
      (inv_nonneg.mpr (Nat.cast_nonneg k)), trivial⟩
  · intro k y
    have heq : {x : X | graphAdherence A x ∩ Pseq k (x, y) = ∅} =
        {x : X | (y : ℝ) ≤ (k : ℝ)⁻¹} :=
      Set.ext fun x ↦ univ_inter_invThreshold_eq_empty_iff k (x, y)
    rw [heq]
    exact isOpen_const
  · intro k p u hu
    rw [mem_invThresholdCorrespondence_iff] at hu ⊢
    exact lt_of_le_of_lt (inv_anti₀ (Nat.cast_pos.mpr k.pos)
      (by exact_mod_cast Nat.le_add_right (k : ℕ) 1)) hu
  · intro O hO hsub
    obtain ⟨k, hk⟩ := hhc4 O hO hsub
    exact ⟨k, fun p hp ↦ hk ⟨(univ_inter_invThreshold_eq_empty_iff k p).mpr
      ((literal_univ_inter_invThreshold_eq_empty_iff k p).mp hp.1), hp.2⟩⟩
  · rintro ⟨k, hk⟩
    let yk : X := ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
      inv_le_one_of_one_le₀ (by exact_mod_cast (one_le : (1 : ℕ+) ≤ k))⟩
    have hmem : (x₀, yk) ∈ {p : X × X | graphAdherence A p.1 ∩ Pseq k p = ∅} ∩
        correspondenceGraph A :=
      ⟨(univ_inter_invThreshold_eq_empty_iff k (x₀, yk)).mpr le_rfl,
        mem_correspondenceGraph_iff.mpr trivial⟩
    exact inv_ne_zero (Nat.cast_ne_zero.mpr k.ne_zero)
      ((univ_inter_nonzeroSecondCoord_eq_empty_iff (x₀, yk)).mp (hk hmem).1)
  · rintro ⟨k, hk⟩
    let yk : X := ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
      inv_le_one_of_one_le₀ (by exact_mod_cast (one_le : (1 : ℕ+) ≤ k))⟩
    have hmem : (x₀, yk) ∈ {p : X × X | A p.1 ∩ Pseq k p = ∅} ∩ correspondenceGraph A :=
      ⟨(literal_univ_inter_invThreshold_eq_empty_iff k (x₀, yk)).mpr le_rfl,
        mem_correspondenceGraph_iff.mpr trivial⟩
    exact inv_ne_zero (Nat.cast_ne_zero.mpr k.ne_zero)
      ((univ_inter_nonzeroSecondCoord_eq_empty_iff (x₀, yk)).mp (hk hmem).1)

/-- Constant correspondence $A : [0, 1] \to \mathcal{P}([0, 1])$ given by
$A(x) := \{y \in [0, 1] \mid y < 1\}$. -/
@[expose] def strictSubunitCorrespondence (_x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < 1}

/-- Definitional unfolding of `strictSubunitCorrespondence`. -/
lemma strictSubunitCorrespondence_def (x : Set.Icc (0 : ℝ) 1) :
    strictSubunitCorrespondence x = {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < 1} := rfl

/-- Membership characterization for `strictSubunitCorrespondence`. -/
@[simp, grind =]
lemma mem_strictSubunitCorrespondence_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ strictSubunitCorrespondence x ↔ (y : ℝ) < 1 := Iff.rfl

/-- Constant correspondence $P_k : [0, 1] \times [0, 1] \to \mathcal{P}([0, 1])$ taking value
$\{1\}$. -/
@[expose] def rightEndpointCorrespondence
    (_p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  {⟨1, ⟨zero_le_one, le_rfl⟩⟩}

/-- Definitional unfolding of `rightEndpointCorrespondence`. -/
lemma rightEndpointCorrespondence_def (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    rightEndpointCorrespondence p = {⟨1, ⟨zero_le_one, le_rfl⟩⟩} := rfl

/-- Membership characterization for `rightEndpointCorrespondence`. -/
@[simp, grind =]
lemma mem_rightEndpointCorrespondence_iff
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} {u : Set.Icc (0 : ℝ) 1} :
    u ∈ rightEndpointCorrespondence p ↔ u = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := Iff.rfl

/-- On $X = [0, 1]$ with $A(x) = [0, 1)$ and $P_k(x, y) = \{1\}$, $A$ has nonempty convex values
and open lower sections, yet for every $x \in X$ the upper section using $A(x)$ is $[0, 1)$
whereas the upper section using $\overline{A}(x)$ is empty. -/
theorem counterexample_theorem5_literal_upper_section_ne :
    let X : Set ℝ := Set.Icc (0 : ℝ) 1
    let A : X → Set X := strictSubunitCorrespondence
    let Pk : X × X → Set X := rightEndpointCorrespondence
    X.Nonempty ∧ Convex ℝ X ∧ IsCompact X ∧
      (∀ x : X, (A x).Nonempty) ∧ (∀ x : X, Convex ℝ (Subtype.val '' A x)) ∧
      HasOpenLowerSections A ∧
      (∀ x : X,
        {y : X | A x ∩ Pk (x, y) = ∅} ∩ A x ≠
          {y : X | graphAdherence A x ∩ Pk (x, y) = ∅} ∩ A x) := by
  let X : Set ℝ := Set.Icc (0 : ℝ) 1
  let A : X → Set X := strictSubunitCorrespondence
  let Pk : X × X → Set X := rightEndpointCorrespondence
  let x₀ : X := ⟨0, unitInterval_zero_mem⟩
  let x₁ : X := ⟨1, unitInterval_one_mem⟩
  refine ⟨⟨0, unitInterval_zero_mem⟩, convex_Icc 0 1, isCompact_Icc,
    fun _ ↦ ⟨x₀, mem_strictSubunitCorrespondence_iff.mpr zero_lt_one⟩,
    ?_, HasOpenLowerSections.const, ?_⟩
  · intro x
    have heq : Subtype.val '' A x = Set.Ico (0 : ℝ) 1 := by
      ext r
      simp only [Set.mem_image, Set.mem_Ico]
      exact ⟨fun ⟨y, hy, hyr⟩ ↦ ⟨hyr ▸ y.2.1, hyr ▸ mem_strictSubunitCorrespondence_iff.mp hy⟩,
        fun ⟨hr0, hr1⟩ ↦ ⟨⟨r, hr0, hr1.le⟩, mem_strictSubunitCorrespondence_iff.mpr hr1, rfl⟩⟩
    rw [heq]
    exact convex_Ico 0 1
  · intro x heq
    have hx₀_lhs : x₀ ∈ {y : X | A x ∩ Pk (x, y) = ∅} ∩ A x := by
      refine ⟨Set.eq_empty_iff_forall_notMem.mpr ?_,
        mem_strictSubunitCorrespondence_iff.mpr zero_lt_one⟩
      rintro u ⟨huA, huPk⟩
      rw [mem_strictSubunitCorrespondence_iff] at huA
      rw [mem_rightEndpointCorrespondence_iff] at huPk
      rw [huPk] at huA; exact lt_irrefl (1 : ℝ) huA
    have hx₁_cl : x₁ ∈ closure (A x) := by
      rw [mem_closure_iff]
      intro V hV hx₁V
      rw [isOpen_induced_iff] at hV
      rcases hV with ⟨U, hU, rfl⟩
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU (1 : ℝ) hx₁V
      let r : ℝ := max 0 (1 - ε / 2)
      have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
      have hyr_ball : r ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hr1], by linarith [le_max_right (0 : ℝ) (1 - ε / 2)]⟩
      exact ⟨⟨r, le_max_left _ _, hr1.le⟩, hball hyr_ball, hr1⟩
    have hx₀_rhs : x₀ ∈ {y : X | graphAdherence A x ∩ Pk (x, y) = ∅} ∩ A x := heq ▸ hx₀_lhs
    have hmem : x₁ ∈ graphAdherence A x ∩ Pk (x, x₀) := ⟨closure_subset_graphAdherence hx₁_cl, rfl⟩
    rw [hx₀_rhs.1] at hmem
    exact hmem

end ApproximationCounterexamples

/-! ### Counterexample to Interior-Cone Avoidance in Quasi-Convex Equilibrium -/

section LiteralTheorem6Counterexample

/-- Constraint correspondence $A : [0, 1] \to \mathcal{P}([0, 1])$ given by
$A(x) := \{y \in [0, 1] \mid x / 2 < y \text{ and } (x = 1 \Rightarrow y < 1)\}$, so that
$A(x) = (x / 2, 1]$ for $x \in [0, 1)$ and $A(1) = (1 / 2, 1)$. -/
@[expose] def halfLowerPuncturedTopCorrespondence (x : Set.Icc (0 : ℝ) 1) :
    Set (Set.Icc (0 : ℝ) 1) :=
  {y : Set.Icc (0 : ℝ) 1 | (x : ℝ) / 2 < (y : ℝ) ∧ ((x : ℝ) = 1 → (y : ℝ) < 1)}

/-- Definitional unfolding of `halfLowerPuncturedTopCorrespondence`. -/
lemma halfLowerPuncturedTopCorrespondence_def (x : Set.Icc (0 : ℝ) 1) :
    halfLowerPuncturedTopCorrespondence x =
      {y : Set.Icc (0 : ℝ) 1 | (x : ℝ) / 2 < (y : ℝ) ∧ ((x : ℝ) = 1 → (y : ℝ) < 1)} := rfl

/-- Membership characterization for `halfLowerPuncturedTopCorrespondence`. -/
@[simp, grind =]
lemma mem_halfLowerPuncturedTopCorrespondence_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ halfLowerPuncturedTopCorrespondence x ↔
      (x : ℝ) / 2 < (y : ℝ) ∧ ((x : ℝ) = 1 → (y : ℝ) < 1) := Iff.rfl

/-- Singleton-valued trifunction $F : [0, 1]^3 \to \mathcal{P}(\mathbb{R})$ given by
$F(u, y, z) := \{(1 - y)(1 - 2u)\}$. -/
@[expose] def bilinearBoundaryTrifunction
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Set ℝ :=
  {(1 - (p.2.1 : ℝ)) * (1 - 2 * (p.1 : ℝ))}

/-- Definitional unfolding of `bilinearBoundaryTrifunction`. -/
lemma bilinearBoundaryTrifunction_def
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    bilinearBoundaryTrifunction p = {(1 - (p.2.1 : ℝ)) * (1 - 2 * (p.1 : ℝ))} := rfl

/-- Membership characterization for `bilinearBoundaryTrifunction`. -/
@[simp, grind =]
lemma mem_bilinearBoundaryTrifunction_iff
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} {t : ℝ} :
    t ∈ bilinearBoundaryTrifunction p ↔ t = (1 - (p.2.1 : ℝ)) * (1 - 2 * (p.1 : ℝ)) := Iff.rfl

private lemma halfLowerPuncturedTop_adherence_le {x u : Set.Icc (0 : ℝ) 1}
    (hu : u ∈ graphAdherence halfLowerPuncturedTopCorrespondence x) :
    (x : ℝ) / 2 ≤ (u : ℝ) := by
  rw [mem_graphAdherence_iff] at hu
  have hcl : IsClosed {q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (q.1 : ℝ) / 2 ≤ (q.2 : ℝ)} :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).div_const 2)
      (continuous_subtype_val.comp continuous_snd)
  have hsub : correspondenceGraph halfLowerPuncturedTopCorrespondence ⊆
      {q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (q.1 : ℝ) / 2 ≤ (q.2 : ℝ)} :=
    fun q hq ↦ (mem_halfLowerPuncturedTopCorrespondence_iff.mp
      (mem_correspondenceGraph_iff.mp hq)).1.le
  exact closure_minimal hsub hcl hu

private lemma halfLowerPuncturedTop_hasOpenLowerSections :
    HasOpenLowerSections halfLowerPuncturedTopCorrespondence := by
  rw [hasOpenLowerSections_iff_isOpen]
  intro y
  have h1 : IsOpen {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) / 2 < (y : ℝ)} :=
    isOpen_lt (continuous_subtype_val.div_const 2) continuous_const
  have h2 : IsOpen {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 1 → (y : ℝ) < 1} := by
    by_cases hy : (y : ℝ) < 1
    · have heq : {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 1 → (y : ℝ) < 1} = Set.univ :=
        Set.ext fun _ ↦ by simp [hy]
      rw [heq]
      exact isOpen_univ
    · have heq : {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 1 → (y : ℝ) < 1} =
          ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' {(1 : ℝ)})ᶜ :=
        Set.ext fun _ ↦ by simp [hy]
      rw [heq]
      exact (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl
  exact h1.inter h2

private lemma bilinearBoundaryTrifunction_quasiconvex (u z : Set.Icc (0 : ℝ) 1) :
    IsProperlyConeQuasiconvex (Set.Icc (0 : ℝ) 1) (Set.Ici (0 : ℝ))
      (fun y ↦ bilinearBoundaryTrifunction (u, y, z)) := by
  rw [isProperlyConeQuasiconvex_iff]
  intro y₁ y₂ t ht w hw
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦ (1 - (y : ℝ)) * (1 - 2 * (u : ℝ))
  have hgw : g w = t * g y₁ + (1 - t) * g y₂ := by
    dsimp [g]; rw [hw]; simp only [smul_eq_mul]; ring
  rcases le_total (g y₂) (g y₁) with hle | hle
  · left
    rw [bilinearBoundaryTrifunction_def, bilinearBoundaryTrifunction_def, Set.singleton_subset_iff]
    have hmem : g w + (g y₁ - g w) ∈ ({g w} : Set ℝ) + Set.Ici (0 : ℝ) :=
      Set.add_mem_add (Set.mem_singleton _) (sub_nonneg.mpr (by nlinarith [ht.1, ht.2]))
    simpa only [add_sub_cancel] using hmem
  · right
    rw [bilinearBoundaryTrifunction_def, bilinearBoundaryTrifunction_def, Set.singleton_subset_iff]
    have hmem : g w + (g y₂ - g w) ∈ ({g w} : Set ℝ) + Set.Ici (0 : ℝ) :=
      Set.add_mem_add (Set.mem_singleton _) (sub_nonneg.mpr (by nlinarith [ht.1, ht.2]))
    simpa only [add_sub_cancel] using hmem

/-- On $X = [0, 1]$ with pointed closed convex cone $C = [0, \infty)$ having nonempty interior, the
correspondences `halfLowerPuncturedTopCorrespondence` and `bilinearBoundaryTrifunction` satisfy all
standing assumptions on $X$ and $C$, nonempty convex values and open lower sections of $A$, lower
$(-C)$-continuity of $(u, z) \mapsto F(u, y, z)$, proper $C$-quasi-convexity of
$y \mapsto F(u, y, z)$, and $\forall x \in X,\, \exists y \in A(x),\, \forall u, z \in
\overline{A}(x),\, F(u, y, z) \not\subseteq \mathrm{int}\,C$, yet there is no $x^* \in A(x^*)$ such
that $F(u, x^*, z) \not\subseteq \mathrm{int}\,C$ for all $u, z \in A(x^*)$. -/
theorem counterexample_literal_theorem6 :
    let X : Set ℝ := Set.Icc (0 : ℝ) 1
    let C : Set ℝ := Set.Ici (0 : ℝ)
    let A : X → Set X := halfLowerPuncturedTopCorrespondence
    let F : X × X × X → Set ℝ := bilinearBoundaryTrifunction
    X.Nonempty ∧ Convex ℝ X ∧ IsCompact X ∧
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      (∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C) ∧
      C ∩ -C ⊆ {(0 : ℝ)} ∧ (interior C).Nonempty ∧
      (∀ q : X × X × X, (F q).Nonempty) ∧
      (∀ x : X, (A x).Nonempty) ∧ (∀ x : X, Convex ℝ (Subtype.val '' A x)) ∧
      HasOpenLowerSections A ∧
      (∀ x : X, ∃ y ∈ A x, ∀ u ∈ graphAdherence A x, ∀ z ∈ graphAdherence A x,
        ¬ F (u, y, z) ⊆ interior C) ∧
      (∀ y : X, IsLowerConeContinuous (-C) (fun p : X × X ↦ F (p.1, y, p.2))) ∧
      (∀ u z : X, IsProperlyConeQuasiconvex X C (fun y : X ↦ F (u, y, z))) ∧
      (¬ ∃ xStar : X, xStar ∈ A xStar ∧
        ∀ u ∈ A xStar, ∀ z ∈ A xStar, ¬ F (u, xStar, z) ⊆ interior C) := by
  let X : Set ℝ := Set.Icc (0 : ℝ) 1
  let C : Set ℝ := Set.Ici (0 : ℝ)
  let A : X → Set X := halfLowerPuncturedTopCorrespondence
  let F : X × X × X → Set ℝ := bilinearBoundaryTrifunction
  rcases nonnegRay_properties with ⟨hC_ne, hC_cl, hC_conv, hC_cone, hC_pt, hC_int⟩
  refine ⟨⟨0, unitInterval_zero_mem⟩, convex_Icc 0 1, isCompact_Icc,
    hC_ne, hC_cl, hC_conv, hC_cone, hC_pt, hC_int,
    fun _ ↦ ⟨_, rfl⟩, ?_, ?_, halfLowerPuncturedTop_hasOpenLowerSections,
    ?_, ?_, bilinearBoundaryTrifunction_quasiconvex, ?_⟩
  · exact fun x ↦
      ⟨⟨3 / 4, unitInterval_threeQuarters_mem⟩, by linarith [x.2.2], fun _ ↦ by norm_num⟩
  · intro x
    by_cases hx1 : (x : ℝ) = 1
    · have heq : Subtype.val '' A x = Set.Ioo (1 / 2 : ℝ) 1 := by
        ext r
        simp only [Set.mem_image, Set.mem_Ioo]
        refine ⟨fun ⟨y, hy, hyr⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
        · have hy' := mem_halfLowerPuncturedTopCorrespondence_iff.mp hy
          exact ⟨by linarith [hy'.1, hx1, hyr], hyr ▸ hy'.2 hx1⟩
        · exact ⟨⟨r, by linarith, hhi.le⟩,
            mem_halfLowerPuncturedTopCorrespondence_iff.mpr ⟨by linarith [hx1], fun _ ↦ hhi⟩, rfl⟩
      rw [heq]
      exact convex_Ioo _ _
    · have heq : Subtype.val '' A x = X ∩ Set.Ioi ((x : ℝ) / 2) := by
        ext r
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Ioi]
        refine ⟨fun ⟨y, hy, hyr⟩ ↦ ?_, fun ⟨hrX, hr_gt⟩ ↦ ?_⟩
        · have hy' := mem_halfLowerPuncturedTopCorrespondence_iff.mp hy
          exact ⟨hyr ▸ y.2, hyr ▸ hy'.1⟩
        · exact ⟨⟨r, hrX⟩,
            mem_halfLowerPuncturedTopCorrespondence_iff.mpr ⟨hr_gt, fun h ↦ absurd h hx1⟩, rfl⟩
      rw [heq]
      exact (convex_Icc 0 1).inter (convex_Ioi _)
  · intro x
    by_cases hx1 : (x : ℝ) = 1
    · refine ⟨⟨3 / 4, unitInterval_threeQuarters_mem⟩,
        ⟨by linarith, fun _ ↦ by norm_num⟩, fun u hu _ _ hsub ↦ ?_⟩
      have hu_ge : (1 : ℝ) / 2 ≤ (u : ℝ) := by linarith [halfLowerPuncturedTop_adherence_le hu]
      rw [bilinearBoundaryTrifunction_def, interior_Ici, Set.singleton_subset_iff,
        Set.mem_Ioi] at hsub
      nlinarith
    · have hx_lt1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
      refine ⟨⟨1, unitInterval_one_mem⟩, ⟨by linarith, fun h ↦ absurd h hx1⟩,
        fun u _ _ _ hsub ↦ ?_⟩
      rw [bilinearBoundaryTrifunction_def, interior_Ici, Set.singleton_subset_iff,
        Set.mem_Ioi] at hsub
      linarith
  · intro y
    exact isLowerConeContinuous_neg_singleton
      (continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
          : Continuous (fun p : X × X ↦ (1 - (y : ℝ)) * (1 - 2 * (p.1 : ℝ))))
      (le_rfl : (0 : ℝ) ∈ C)
  · rintro ⟨xStar, hxStarA, hsol⟩
    rw [mem_halfLowerPuncturedTopCorrespondence_iff] at hxStarA
    have hxStar_ne1 : (xStar : ℝ) ≠ 1 := fun h1 ↦ by linarith [hxStarA.2 h1]
    have hxStar_lt1 : (xStar : ℝ) < 1 := lt_of_le_of_ne xStar.2.2 hxStar_ne1
    let uVal : ℝ := ((xStar : ℝ) / 2 + 1 / 2) / 2
    let u : X := ⟨uVal, by dsimp [uVal]; linarith [xStar.2.1], by dsimp [uVal]; linarith⟩
    have huA : u ∈ A xStar := mem_halfLowerPuncturedTopCorrespondence_iff.mpr
      ⟨by dsimp [u, uVal]; linarith, fun h ↦ absurd h hxStar_ne1⟩
    apply hsol u huA xStar (mem_halfLowerPuncturedTopCorrespondence_iff.mpr hxStarA)
    rw [bilinearBoundaryTrifunction_def, interior_Ici, Set.singleton_subset_iff, Set.mem_Ioi]
    exact mul_pos (by linarith) (by dsimp [u, uVal]; linarith)

end LiteralTheorem6Counterexample

/-! ### Counterexample to Literal Approximation Hypotheses in GSVQEP -/

section LiteralTheorem7Counterexample

/-- Constraint correspondence $A : [0, 1] \to \mathcal{P}([0, 1])$ given by the open interval
$A(x) := ((1 - x) / 2,\, (1 - x) / 2 + 1 / 2)$ of length $1 / 2$. -/
@[expose] def slidingHalfIntervalCorrespondence (x : Set.Icc (0 : ℝ) 1) :
    Set (Set.Icc (0 : ℝ) 1) :=
  {y : Set.Icc (0 : ℝ) 1 | (1 - (x : ℝ)) / 2 < (y : ℝ) ∧ (y : ℝ) < (1 - (x : ℝ)) / 2 + 1 / 2}

/-- Definitional unfolding of `slidingHalfIntervalCorrespondence`. -/
lemma slidingHalfIntervalCorrespondence_def (x : Set.Icc (0 : ℝ) 1) :
    slidingHalfIntervalCorrespondence x =
      {y : Set.Icc (0 : ℝ) 1 |
        (1 - (x : ℝ)) / 2 < (y : ℝ) ∧ (y : ℝ) < (1 - (x : ℝ)) / 2 + 1 / 2} := rfl

/-- Membership characterization for `slidingHalfIntervalCorrespondence`. -/
@[simp, grind =]
lemma mem_slidingHalfIntervalCorrespondence_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ slidingHalfIntervalCorrespondence x ↔
      (1 - (x : ℝ)) / 2 < (y : ℝ) ∧ (y : ℝ) < (1 - (x : ℝ)) / 2 + 1 / 2 := Iff.rfl

/-- Singleton-valued trifunction $F : [0, 1]^3 \to \mathcal{P}(\mathbb{R})$ given by
$F(u, y, z) := \{3 / 4 - y\}$. -/
@[expose] noncomputable def shiftedLinearTrifunction
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Set ℝ :=
  {3 / 4 - (p.2.1 : ℝ)}

/-- Definitional unfolding of `shiftedLinearTrifunction`. -/
lemma shiftedLinearTrifunction_def
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    shiftedLinearTrifunction p = {3 / 4 - (p.2.1 : ℝ)} := rfl

/-- Membership characterization for `shiftedLinearTrifunction`. -/
@[simp, grind =]
lemma mem_shiftedLinearTrifunction_iff
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} {t : ℝ} :
    t ∈ shiftedLinearTrifunction p ↔ t = 3 / 4 - (p.2.1 : ℝ) := Iff.rfl

/-- Constant sequence of step correspondences $F_k : [0, 1]^3 \to \mathcal{P}(\mathbb{R})$ taking
value $\{1\}$ when $|u - z| \ge 1 / 2$ and $\{0\}$ when $|u - z| < 1 / 2$. -/
@[expose] def farEndpointStepApprox (_k : ℕ+)
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : Set ℝ :=
  {t : ℝ | (1 / 2 ≤ |(p.1 : ℝ) - (p.2.2 : ℝ)| ∧ t = 1) ∨
    (|(p.1 : ℝ) - (p.2.2 : ℝ)| < 1 / 2 ∧ t = 0)}

/-- Definitional unfolding of `farEndpointStepApprox`. -/
lemma farEndpointStepApprox_def (k : ℕ+)
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    farEndpointStepApprox k p =
      {t : ℝ | (1 / 2 ≤ |(p.1 : ℝ) - (p.2.2 : ℝ)| ∧ t = 1) ∨
        (|(p.1 : ℝ) - (p.2.2 : ℝ)| < 1 / 2 ∧ t = 0)} := rfl

/-- Membership characterization for `farEndpointStepApprox`. -/
@[simp, grind =]
lemma mem_farEndpointStepApprox_iff {k : ℕ+}
    {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} {t : ℝ} :
    t ∈ farEndpointStepApprox k p ↔
      (1 / 2 ≤ |(p.1 : ℝ) - (p.2.2 : ℝ)| ∧ t = 1) ∨
        (|(p.1 : ℝ) - (p.2.2 : ℝ)| < 1 / 2 ∧ t = 0) := Iff.rfl

private lemma slidingHalfInterval_midpoint_mem (x : Set.Icc (0 : ℝ) 1) :
    ∃ m : Set.Icc (0 : ℝ) 1, m ∈ slidingHalfIntervalCorrespondence x := by
  let mVal : ℝ := (1 - (x : ℝ)) / 2 + 1 / 4
  exact ⟨⟨mVal, by dsimp [mVal]; linarith [x.2.2], by dsimp [mVal]; linarith [x.2.1]⟩,
    by dsimp [mVal]; linarith, by dsimp [mVal]; linarith⟩

private lemma slidingHalfInterval_adherence_bounds {x y : Set.Icc (0 : ℝ) 1}
    (hy : y ∈ graphAdherence slidingHalfIntervalCorrespondence x) :
    (1 - (x : ℝ)) / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ (1 - (x : ℝ)) / 2 + 1 / 2 := by
  rw [mem_graphAdherence_iff] at hy
  have hcont1 : Continuous (fun q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      (1 - (q.1 : ℝ)) / 2) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2
  have hcont2 : Continuous (fun q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hcl : IsClosed {q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
      (1 - (q.1 : ℝ)) / 2 ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ (1 - (q.1 : ℝ)) / 2 + 1 / 2} :=
    (isClosed_le hcont1 hcont2).inter (isClosed_le hcont2 (hcont1.add continuous_const))
  have hsub : correspondenceGraph slidingHalfIntervalCorrespondence ⊆
      {q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        (1 - (q.1 : ℝ)) / 2 ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ (1 - (q.1 : ℝ)) / 2 + 1 / 2} :=
    fun _ hq ↦
      let hmem := mem_slidingHalfIntervalCorrespondence_iff.mp (mem_correspondenceGraph_iff.mp hq)
      ⟨hmem.1.le, hmem.2.le⟩
  exact closure_minimal hsub hcl hy

private lemma mem_closure_slidingHalfInterval_of_bounds {x y : Set.Icc (0 : ℝ) 1}
    (hlo : (1 - (x : ℝ)) / 2 ≤ (y : ℝ)) (hhi : (y : ℝ) ≤ (1 - (x : ℝ)) / 2 + 1 / 2) :
    y ∈ closure (slidingHalfIntervalCorrespondence x) := by
  rw [mem_closure_iff]
  intro V hV hyV
  rw [isOpen_induced_iff] at hV
  rcases hV with ⟨U, hU, rfl⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU (y : ℝ) hyV
  let m : ℝ := (1 - (x : ℝ)) / 2 + 1 / 4
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
  let r : ℝ := (1 - δ) * (y : ℝ) + δ * m
  have hr_lo : (1 - (x : ℝ)) / 2 < r := by dsimp [r, m]; nlinarith
  have hr_hi : r < (1 - (x : ℝ)) / 2 + 1 / 2 := by dsimp [r, m]; nlinarith
  have hm_bounds : 0 ≤ m ∧ m ≤ 1 :=
    ⟨by dsimp [m]; linarith [x.2.2], by dsimp [m]; linarith [x.2.1]⟩
  have hr_ball : r ∈ Metric.ball (y : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, show r - (y : ℝ) = δ * (m - (y : ℝ)) by dsimp [r]; ring,
      abs_lt]
    exact ⟨by nlinarith [y.2.1, y.2.2, hm_bounds.1, hm_bounds.2],
      by nlinarith [y.2.1, y.2.2, hm_bounds.1, hm_bounds.2]⟩
  exact ⟨⟨r, by linarith [x.2.2], by linarith [x.2.1]⟩, hball hr_ball, hr_lo, hr_hi⟩

private lemma slidingHalfInterval_hasOpenLowerSections :
    HasOpenLowerSections slidingHalfIntervalCorrespondence := by
  rw [hasOpenLowerSections_iff_isOpen]
  intro y
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (1 - (x : ℝ)) / 2) :=
    (continuous_const.sub continuous_subtype_val).div_const 2
  exact (isOpen_lt hcont continuous_const).inter
    (isOpen_lt continuous_const (hcont.add continuous_const))

private lemma farEndpointStepApprox_lowerConeContinuous (k : ℕ+) (y : Set.Icc (0 : ℝ) 1) :
    IsLowerConeContinuous (-Set.Ici (0 : ℝ))
      (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
        farEndpointStepApprox k (p.1, y, p.2)) := by
  rw [isLowerConeContinuous_neg_iff]
  intro p₀ W hW
  have h0W : (0 : ℝ) ∈ W := mem_of_mem_nhds hW
  by_cases hlt : |(p₀.1 : ℝ) - (p₀.2 : ℝ)| < 1 / 2
  · have hV_open : IsOpen {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        |(p.1 : ℝ) - (p.2 : ℝ)| < 1 / 2} := isOpen_lt
      (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).abs) continuous_const
    refine ⟨_, hV_open.mem_nhds hlt, fun p hp t ht ↦ ?_⟩
    rcases mem_farEndpointStepApprox_iff.mp ht with ⟨hge, _⟩ | ⟨_, rfl⟩
    · exact absurd hlt (not_lt_of_ge hge)
    · have hp0 : (0 : ℝ) ∈ farEndpointStepApprox k (p.1, y, p.2) :=
        mem_farEndpointStepApprox_iff.mpr (Or.inr ⟨hp, rfl⟩)
      simpa using Set.add_mem_add (Set.add_mem_add hp0 h0W) (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
  · refine ⟨Set.univ, Filter.univ_mem, fun p _ t ht ↦ ?_⟩
    rcases mem_farEndpointStepApprox_iff.mp ht with ⟨_, rfl⟩ | ⟨hlt', _⟩
    · rcases lt_or_ge |(p.1 : ℝ) - (p.2 : ℝ)| (1 / 2) with hp_lt | hp_ge
      · have hp0 : (0 : ℝ) ∈ farEndpointStepApprox k (p.1, y, p.2) :=
          mem_farEndpointStepApprox_iff.mpr (Or.inr ⟨hp_lt, rfl⟩)
        simpa using Set.add_mem_add (Set.add_mem_add hp0 h0W)
          (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))
      · have hp1 : (1 : ℝ) ∈ farEndpointStepApprox k (p.1, y, p.2) :=
          mem_farEndpointStepApprox_iff.mpr (Or.inl ⟨hp_ge, rfl⟩)
        simpa using Set.add_mem_add (Set.add_mem_add hp1 h0W)
          (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
    · exact absurd hlt' hlt

/-- On $X = [0, 1]$ with pointed closed convex cone $C = [0, \infty)$ having nonempty interior, the
correspondences `slidingHalfIntervalCorrespondence`, `shiftedLinearTrifunction`, and
`farEndpointStepApprox` satisfy all standing assumptions on $X$ and $C$, nonempty convex values and
open lower sections of $A$, lower hemicontinuity of $\overline{A}$, upper hemicontinuity and
nonempty closed values of $F$, nonemptiness of $U \cap \mathrm{Gr}\,\overline{A}$, and all literal
approximation conditions (with $z \in A(x)$ and $\not\subseteq \mathrm{int}\,C$ in the pointwise
witness condition, proper $C$-quasi-convexity, lower $(-C)$-continuity, monotonicity on $C$, and
open-neighborhood inclusion of $U_k \cap \mathrm{Gr}\,A$), yet no $x^* \in X$ is a solution of the
generalized strong vector quasi-equilibrium problem for $(C, A, F)$. -/
theorem counterexample_literal_theorem7 :
    let X : Set ℝ := Set.Icc (0 : ℝ) 1
    let C : Set ℝ := Set.Ici (0 : ℝ)
    let A : X → Set X := slidingHalfIntervalCorrespondence
    let F : X × X × X → Set ℝ := shiftedLinearTrifunction
    let Fseq : ℕ+ → X × X × X → Set ℝ := farEndpointStepApprox
    let U : Set (X × X) := {p : X × X |
      ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1, ¬ F (u, p.2, z) ⊆ interior C}
    let Uk : ℕ+ → Set (X × X) := fun k ↦ {p : X × X |
      ∀ u ∈ graphAdherence A p.1, ∀ z ∈ graphAdherence A p.1, ¬ Fseq k (u, p.2, z) ⊆ interior C}
    X.Nonempty ∧ Convex ℝ X ∧ IsCompact X ∧
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      (∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C) ∧
      C ∩ -C ⊆ {(0 : ℝ)} ∧ (interior C).Nonempty ∧
      (∀ x : X, (A x).Nonempty) ∧ (∀ x : X, Convex ℝ (Subtype.val '' A x)) ∧
      HasOpenLowerSections A ∧ LowerHemicontinuous (graphAdherence A) ∧
      UpperHemicontinuous F ∧ (∀ q : X × X × X, (F q).Nonempty) ∧
      (∀ q : X × X × X, IsClosed (F q)) ∧
      (U ∩ correspondenceGraph (graphAdherence A)).Nonempty ∧
      (∀ (k : ℕ+) (q : X × X × X), (Fseq k q).Nonempty) ∧
      (∀ (k : ℕ+) (x : X), ∃ y ∈ A x, ∀ u ∈ graphAdherence A x, ∀ z ∈ A x,
        ¬ Fseq k (u, y, z) ⊆ interior C) ∧
      (∀ (k : ℕ+) (u z : X), IsProperlyConeQuasiconvex X C (fun y : X ↦ Fseq k (u, y, z))) ∧
      (∀ (k : ℕ+) (y : X), IsLowerConeContinuous (-C) (fun p : X × X ↦ Fseq k (p.1, y, p.2))) ∧
      (∀ (k : ℕ+) (x y u : X), (∃ z ∈ graphAdherence A x, Fseq k (u, y, z) ⊆ C) →
        ∃ z' ∈ graphAdherence A x, Fseq (k + 1) (u, y, z') ⊆ C) ∧
      (∀ O : Set (X × X), IsOpen O → (U ∩ correspondenceGraph (graphAdherence A)) ⊆ O →
        ∃ k : ℕ+, (Uk k ∩ correspondenceGraph A) ⊆ O) ∧
      (¬ ∃ xStar : X, IsGSVQEPSolution C A F xStar) := by
  let X : Set ℝ := Set.Icc (0 : ℝ) 1
  let C : Set ℝ := Set.Ici (0 : ℝ)
  let A : X → Set X := slidingHalfIntervalCorrespondence
  let F : X × X × X → Set ℝ := shiftedLinearTrifunction
  let Fseq : ℕ+ → X × X × X → Set ℝ := farEndpointStepApprox
  rcases nonnegRay_properties with ⟨hC_ne, hC_cl, hC_conv, hC_cone, hC_pt, hC_int⟩
  have hA_sub_cl : ∀ x : X, graphAdherence A x ⊆ closure (A x) := fun x _ hy ↦
    let ⟨hlo, hhi⟩ := slidingHalfInterval_adherence_bounds hy
    mem_closure_slidingHalfInterval_of_bounds hlo hhi
  refine ⟨⟨0, unitInterval_zero_mem⟩, convex_Icc 0 1, isCompact_Icc,
    hC_ne, hC_cl, hC_conv, hC_cone, hC_pt, hC_int,
    slidingHalfInterval_midpoint_mem, ?_, slidingHalfInterval_hasOpenLowerSections,
    lowerHemicontinuous_graphAdherence_of_subset_closure
      slidingHalfInterval_hasOpenLowerSections hA_sub_cl,
    ?_, fun _ ↦ ⟨_, rfl⟩, fun _ ↦ isClosed_singleton, ?_, ?_, ?_, ?_,
    farEndpointStepApprox_lowerConeContinuous,
    fun _ _ _ _ h ↦ h, ?_, ?_⟩
  · intro x
    have heq : Subtype.val '' A x = Set.Ioo ((1 - (x : ℝ)) / 2) ((1 - (x : ℝ)) / 2 + 1 / 2) := by
      ext r
      simp only [Set.mem_image, Set.mem_Ioo]
      refine ⟨fun ⟨y, hy, hyr⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
      · have hy' := mem_slidingHalfIntervalCorrespondence_iff.mp hy
        exact ⟨hyr ▸ hy'.1, hyr ▸ hy'.2⟩
      · exact ⟨⟨r, by linarith [x.2.2], by linarith [x.2.1]⟩,
          mem_slidingHalfIntervalCorrespondence_iff.mpr ⟨hlo, hhi⟩, rfl⟩
    rw [heq]
    exact convex_Ioo _ _
  · exact upperHemicontinuous_singleton_of_continuous
      (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  · let x₀ : X := ⟨0, unitInterval_zero_mem⟩
    let y₃₄ : X := ⟨3 / 4, unitInterval_threeQuarters_mem⟩
    have hyA : y₃₄ ∈ A x₀ := by
      rw [mem_slidingHalfIntervalCorrespondence_iff]; constructor <;> norm_num
    refine ⟨(x₀, y₃₄), fun _ _ _ _ hsub ↦ ?_,
      mem_correspondenceGraph_iff.mpr (subset_graphAdherence hyA)⟩
    rw [shiftedLinearTrifunction_def, interior_Ici, Set.singleton_subset_iff, Set.mem_Ioi] at hsub
    norm_num [y₃₄] at hsub
  · intro _ q
    rcases lt_or_ge |(q.1 : ℝ) - (q.2.2 : ℝ)| (1 / 2) with hlt | hge
    · exact ⟨0, Or.inr ⟨hlt, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨hge, rfl⟩⟩
  · intro k x
    obtain ⟨y, hy⟩ := slidingHalfInterval_midpoint_mem x
    refine ⟨y, hy, fun u hu z hz hsub ↦ ?_⟩
    have hu_bds := slidingHalfInterval_adherence_bounds hu
    rw [mem_slidingHalfIntervalCorrespondence_iff] at hz
    have hlt : |(u : ℝ) - (z : ℝ)| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h0_pos : (0 : ℝ) ∈ interior C :=
      hsub (mem_farEndpointStepApprox_iff.mpr (Or.inr ⟨hlt, rfl⟩))
    rw [interior_Ici, Set.mem_Ioi] at h0_pos
    exact lt_irrefl (0 : ℝ) h0_pos
  · intro k u z
    rw [isProperlyConeQuasiconvex_iff]
    exact fun _ _ _ _ w _ ↦ Or.inl fun s hs ↦ by
      have hmem : s + 0 ∈ Fseq k (u, w, z) + C := Set.add_mem_add hs (le_rfl : (0 : ℝ) ∈ C)
      simpa using hmem
  · intro _ _ _
    refine ⟨1, ?_⟩
    rintro p ⟨hp, -⟩
    exfalso
    let uLo : X := ⟨(1 - (p.1 : ℝ)) / 2, by linarith [p.1.2.2], by linarith [p.1.2.1]⟩
    let zHi : X := ⟨(1 - (p.1 : ℝ)) / 2 + 1 / 2, by linarith [p.1.2.2], by linarith [p.1.2.1]⟩
    have hu_adh : uLo ∈ graphAdherence A p.1 := closure_subset_graphAdherence
      (mem_closure_slidingHalfInterval_of_bounds le_rfl (by dsimp [uLo]; linarith))
    have hz_adh : zHi ∈ graphAdherence A p.1 := closure_subset_graphAdherence
      (mem_closure_slidingHalfInterval_of_bounds (by dsimp [zHi]; linarith) le_rfl)
    apply hp uLo hu_adh zHi hz_adh
    intro t ht
    have habs : |(uLo : ℝ) - (zHi : ℝ)| = 1 / 2 := by
      rw [show (uLo : ℝ) - (zHi : ℝ) = -(1 / 2) by dsimp [uLo, zHi]; ring]
      norm_num
    rcases (habs ▸ mem_farEndpointStepApprox_iff.mp ht) with ⟨_, rfl⟩ | ⟨hlt, _⟩
    · rw [interior_Ici]
      exact zero_lt_one
    · exact absurd hlt (lt_irrefl _)
  · rintro ⟨xStar, hxStar⟩
    rcases isGSVQEPSolution_iff.mp hxStar with ⟨hx_adh, hx_avoid⟩
    have hx_le : (xStar : ℝ) ≤ 2 / 3 := by
      linarith [(slidingHalfInterval_adherence_bounds hx_adh).2]
    obtain ⟨m, hm⟩ := slidingHalfInterval_midpoint_mem xStar
    apply hx_avoid m hm m hm
    rw [shiftedLinearTrifunction_def, interior_Ici, Set.singleton_subset_iff, Set.mem_Ioi]
    linarith

end LiteralTheorem7Counterexample

end Papers.arxiv_1605_03127
