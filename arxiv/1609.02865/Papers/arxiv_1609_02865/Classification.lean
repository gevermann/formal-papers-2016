module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla,
"Classifying locally compact semitopological polycyclic monoids",
arXiv:1609.02865 (v2), https://arxiv.org/abs/1609.02865v2.
Original paper copyright (c) 2016 Serhii Bardyla, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Structure
public import PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Topological

import PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Submonoid
import Papers.arxiv_1609_02865.FiniteRank

/-!
# Classification of Locally Compact Semitopological Polycyclic Monoids

Formalization (under standard Lean axioms) of Lemmas 10–12, the Alexandroff one-point
compactification identification, the Main Theorem, and the Corollary of Serhii Bardyla,
*Classifying locally compact semitopological polycyclic monoids* (`arXiv:1609.02865v2`), together
with concrete finite-rank (`Bool`, rank `2`) and countably-infinite-rank (`ℕ`, rank `ℵ₀`) model
verifications.

For any Hausdorff locally compact semitopological polycyclic monoid $S$:
- If $S$ is not discrete, every compact neighborhood $U_0$ of $0$ contains all but finitely many
  elements of $\mathcal{R}_1$ (Lemma 10), all but finitely many elements of every Green
  $\mathcal{R}$-class $\mathcal{R}_x$ (Lemma 11), and all but finitely many elements of $S$
  itself, so $S$ is compact (Lemma 12) and carries the topology of the Alexandroff one-point
  compactification of the discrete space $S \setminus \{0\}$.
- Consequently, $S$ is either discrete or compact (exclusively), and is topologically isomorphic
  either to $\mathcal{P}_\kappa^d$ or to $\mathcal{P}_\kappa^c$ for a unique cardinal
  $\kappa \ge 2$ (`Main Theorem`).
- When multiplication on $S$ is jointly continuous, the compact branch is ruled out and $S$ is
  discrete and topologically isomorphic to $\mathcal{P}_\kappa^d$ for a unique cardinal
  $\kappa \ge 2$ (`Corollary`).

## Main declarations

- `Papers.arxiv_1609_02865.finite_greenRClass_one_diff`: Lemma 10,
  finiteness of $\mathcal{R}_1 \setminus U_0$ for any compact neighborhood $U_0 \in \mathcal{N}(0)$
  in a non-discrete locally compact Hausdorff semitopological polycyclic monoid.
- `Papers.arxiv_1609_02865.finite_greenRClass_diff`: Lemma 11,
  finiteness of $\mathcal{R}_x \setminus U_0$ for every $x \in S$.
- `Papers.arxiv_1609_02865.finite_compl_of_isCompact_mem_nhds_zero`,
  `Papers.arxiv_1609_02865.compactSpace_of_not_discreteTopology`,
  `Papers.arxiv_1609_02865.finite_compl_and_compactSpace`: Lemma 12,
  finiteness of $S \setminus U_0$ and compactness of $S$ when $S$ is non-discrete.
- `Papers.arxiv_1609_02865.instDiscreteTopologyNonzeroSubtype`,
  `Papers.arxiv_1609_02865.discreteTopology_nonzero_subtype`,
  `Papers.arxiv_1609_02865.isOpen_iff_zero_mem_imp_compl_finite`,
  `Papers.arxiv_1609_02865.homeomorphOnePoint`: discreteness of $S \setminus \{0\}$,
  open-set characterization $0 \in U \Rightarrow (S \setminus U\text{ finite})$, and explicit
  homeomorphism $S \simeq_t (S \setminus \{0\}) \cup \{\infty\}$ with the Alexandroff one-point
  compactification.
- `Papers.arxiv_1609_02865.discreteTopology_or_compactSpace`,
  `Papers.arxiv_1609_02865.not_discreteTopology_and_compactSpace`,
  `Papers.arxiv_1609_02865.isEmpty_continuousMulEquiv_discrete_and_compact`,
  `Papers.arxiv_1609_02865.existsUnique_cardinal_continuousMulEquiv_discrete_or_compact`
  (`Main Theorem` dichotomy, branch exclusivity, and unique cardinal classification).
- `Papers.arxiv_1609_02865.discreteTopology_of_continuousMul`,
  `Papers.arxiv_1609_02865.existsUnique_cardinal_continuousMulEquiv_discrete`:
  the `Corollary` for locally compact topological polycyclic monoids.
- `Papers.arxiv_1609_02865.compactPolycyclicMonoid_bool_rank_two`,
  `Papers.arxiv_1609_02865.compactPolycyclicMonoid_nat_rank_aleph0`,
  `Papers.arxiv_1609_02865.discretePolycyclicMonoid_nat_rank_aleph0`:
  concrete finite-rank (`Bool`, cardinal `2`) and countable-rank (`ℕ`, cardinal `ℵ₀`) realizations.

## Source correspondence

- `main.tex` (`arXiv:1609.02865v2`):
  - `Main Theorem` (`\begin{mtheo*}`, lines 108–109):
    `Papers.arxiv_1609_02865.discreteTopology_or_compactSpace`,
    `Papers.arxiv_1609_02865.not_discreteTopology_and_compactSpace`,
    `Papers.arxiv_1609_02865.isEmpty_continuousMulEquiv_discrete_and_compact`,
    `Papers.arxiv_1609_02865.existsUnique_cardinal_continuousMulEquiv_discrete_or_compact`
  - `Corollary` (`\begin{coro*}`, lines 113–114):
    `Papers.arxiv_1609_02865.discreteTopology_of_continuousMul`,
    `Papers.arxiv_1609_02865.existsUnique_cardinal_continuousMulEquiv_discrete`
  - Lemma 10 (`\label{l5}`, lines 210–235):
    `Papers.arxiv_1609_02865.finite_greenRClass_one_diff`
  - Lemma 11 (`\label{c2}`, lines 237–241):
    `Papers.arxiv_1609_02865.finite_greenRClass_diff`
  - One-point compactification identification (line 243):
    `Papers.arxiv_1609_02865.instDiscreteTopologyNonzeroSubtype`,
    `Papers.arxiv_1609_02865.discreteTopology_nonzero_subtype`,
    `Papers.arxiv_1609_02865.isOpen_iff_zero_mem_imp_compl_finite`,
    `Papers.arxiv_1609_02865.homeomorphOnePoint`
  - Lemma 12 (`\label{main2}`, lines 246–251):
    `Papers.arxiv_1609_02865.finite_compl_of_isCompact_mem_nhds_zero`,
    `Papers.arxiv_1609_02865.compactSpace_of_not_discreteTopology`,
    `Papers.arxiv_1609_02865.finite_compl_and_compactSpace`

## Implementation notes

All theorem and lemma statements in `arXiv:1609.02865v2` hold verbatim. Two minor proof-internal
notational details are made explicit in the formalization:
- In Lemma 10 (`\label{l5}`, Case 1, line 220), $U_F$ is written as
  $(U_0 \cap \mathcal{R}_1) \setminus \bigcup_{g \in F} W_g$ without the prefix-closure operator
  ${\downarrow}$ on $W_g$ (which is included on ${\downarrow} A_g$ in Lemma 7 and Case 2);
  subtracting ${\downarrow} W_g$ keeps the removed set finite and ensures right-cancellation of
  generator factors out of ${\downarrow} W_g$.
- In Lemma 12 (`\label{main2}`, lines 250–251), $S = \bigcup_{u \in S^+} \mathcal{R}_{u^{-1}}$
  refers to $S \setminus \{0\} = \bigcup_{u \in S^+} \mathcal{R}_{u^{-1}}$ (since $0 \in U_0$,
  $S \setminus U_0 \subseteq S \setminus \{0\}$), and the final inclusion
  $V_0 \subset U_0 \setminus (C \cdot g)$ expresses the disjointness
  $C \cdot g \subseteq U_0 \setminus V_0$ (using maximality of $v_u$ for $C \cdot g \subseteq U_0$).
-/

@[expose] public section

universe u

namespace Papers.arxiv_1609_02865

open Filter Set Topology Semigroup PaperLib.Semigroup
open scoped PaperLib.Semigroup

/-! ### 1. Cofiniteness of $\mathcal{R}_1$ and All $\mathcal{R}$-Classes -/

private lemma infinite_image_const_mul_of_ne_zero {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] {T : Set S} (hT : T.Infinite) (v : S) (hne : ∀ y ∈ T, v * y ≠ 0) :
    ((v * ·) '' T).Infinite := by
  intro hfin
  have hsub : T ⊆ ⋃ c ∈ (v * ·) '' T, {y : S | v * y * 1 = c} := fun y hy ↦
    mem_biUnion ⟨y, hy, rfl⟩ (by simp only [mem_ofPred_eq, mul_one])
  refine hT ((hfin.biUnion ?_).subset hsub)
  rintro _ ⟨y, hy, rfl⟩
  exact finite_mul_eq_fiber (fun h ↦ hne y hy (by rw [h, zero_mul]))
    (fun h ↦ hne y hy (by rw [← mul_one (v * y), h, mul_zero])) (hne y hy)

private lemma mul_right_injective_of_mem_gen {S : Type u} [InverseMonoidWithZero S] {Λ : Set S}
    (hΛ : IsPolycyclicGeneratingSet Λ) {g : S} (hg : g ∈ Λ) :
    Function.Injective (· * g : S → S) := fun x y hxy ↦ by
  simpa only [mul_assoc, hΛ.mul_star_self hg, mul_one] using congrArg (· * star g) hxy

private lemma finite_subset_compl_of_mul_gen_mem {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S]
    {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) {U₀ : Set S} (hU₀_comp : IsCompact U₀)
    (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) {g : S} (hg : g ∈ Λ) {C : Set S} (hC : C ⊆ U₀ᶜ)
    (hmul : ∀ c ∈ C, c * g ∈ U₀) : C.Finite := by
  have hpre : (· * star g) ⁻¹' U₀ ∈ 𝓝 (0 : S) :=
    (continuous_mul_const (star g)).continuousAt.preimage_mem_nhds
      (by simpa only [zero_mul] using hU₀_nhds)
  have himg_sub : (· * g) '' C ⊆ U₀ \ ((· * star g) ⁻¹' U₀) := by
    rintro _ ⟨c, hcC, rfl⟩
    refine ⟨hmul c hcC, fun hcg_pre ↦ hC hcC ?_⟩
    have hc_back : (c * g) * star g ∈ U₀ := hcg_pre
    rwa [mul_assoc, hΛ.mul_star_self hg, mul_one] at hc_back
  exact (finite_image_iff (mul_right_injective_of_mem_gen hΛ hg).injOn).mp
    ((finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hpre).subset himg_sub)

private lemma exists_finite_subset_infinite_inter_polycyclicSubmonoid {S : Type u}
    [InverseMonoidWithZero S] [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SeparatelyContinuousMul S] {Λ : Set S}
    (hΛ : IsPolycyclicGeneratingSet Λ) (hnd : ¬ DiscreteTopology S) {U₀ : Set S}
    (hU₀_comp : IsCompact U₀) (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) :
    ∃ F ⊆ Λ, F.Finite ∧ (U₀ ∩ (polycyclicSubmonoid F : Set S)).Infinite := by
  by_contra hnot
  have hCase : ∀ F ⊆ Λ, F.Finite → (U₀ ∩ (polycyclicSubmonoid F : Set S)).Finite :=
    fun F hF hF_fin ↦ not_infinite.mp fun hinf ↦ hnot ⟨F, hF, hF_fin, hinf⟩
  have hU₀R₁_inf : (U₀ ∩ greenRClass (1 : S)).Infinite :=
    infinite_inter_greenRClass_of_ne_zero hnd hU₀_comp hU₀_nhds hΛ.zero_ne_one.symm
  obtain ⟨g₀, hg₀⟩ := hΛ.isGeneratingSet.nonempty
  let F : Set S := {g₀}
  have hF_sub : F ⊆ Λ := singleton_subset_iff.mpr hg₀
  have hF_fin : F.Finite := finite_singleton g₀
  have hF_ne : F.Nonempty := singleton_nonempty g₀
  let W : Set S := {a ∈ U₀ ∩ greenRClass (1 : S) | a * g₀ ∉ U₀}
  have hpre : (· * g₀) ⁻¹' U₀ ∈ 𝓝 (0 : S) :=
    (continuous_mul_const g₀).continuousAt.preimage_mem_nhds
      (by simpa only [zero_mul] using hU₀_nhds)
  have hW_fin : W.Finite :=
    (finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hpre).subset
      fun _ ⟨⟨haU, _⟩, hag⟩ ↦ ⟨haU, hag⟩
  let U_F : Set S := (U₀ ∩ greenRClass (1 : S)) \ setPrefixes hΛ W
  have hUF_inf : U_F.Infinite := hU₀R₁_inf.sdiff (finite_setPrefixes hΛ hW_fin)
  obtain ⟨v, hv_UF⟩ := hUF_inf.nonempty
  have hUF_mul : ∀ y ∈ Submonoid.closure F, ∀ x ∈ U_F, x * y ∈ U_F := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem g hgF =>
      have hgg₀ : g = g₀ := mem_singleton_iff.mp hgF
      rw [hgg₀]
      intro z ⟨⟨hzU, hzR⟩, hzP⟩
      have hz_pos : z ∈ posSubmonoid Λ := (mem_posSubmonoid_iff_greenR_one hΛ).mpr hzR
      have hg₀_pos : g₀ ∈ posSubmonoid Λ := mem_posSubmonoid_of_mem hg₀
      have hzg_pos : z * g₀ ∈ posSubmonoid Λ := Submonoid.mul_mem _ hz_pos hg₀_pos
      have hzg_R : z * g₀ ∈ greenRClass (1 : S) :=
        (mem_posSubmonoid_iff_greenR_one hΛ).mp hzg_pos
      have hzg_U : z * g₀ ∈ U₀ := by
        by_contra hnotU
        exact hzP <| (mem_setPrefixes_iff hΛ).mpr
          ⟨z, ⟨⟨hzU, hzR⟩, hnotU⟩, self_mem_wordPrefixes_of_mem_posSubmonoid hΛ hz_pos⟩
      refine ⟨⟨hzg_U, hzg_R⟩, fun hzgP ↦ hzP ?_⟩
      exact mem_setPrefixes_of_mul_mem hΛ hz_pos hg₀_pos hzgP
    | one =>
      intro x hx
      simpa only [mul_one] using hx
    | mul y₁ y₂ _ _ ih₁ ih₂ =>
      intro x hx
      rw [← mul_assoc]
      exact ih₂ (x * y₁) (ih₁ x hx)
  obtain ⟨D, hD_sub, hD_fin, hFD, -, hvD⟩ :=
    exists_finite_superset_mem_polycyclicSubmonoid hΛ hF_sub hF_fin v
  have hcl_inf : (Submonoid.closure F : Set S).Infinite := by
    rw [← polycyclicSubmonoid_inter_greenRClass_one hΛ hF_sub]
    exact infinite_polycyclicSubmonoid_inter_greenRClass_one hΛ hF_sub hF_ne
  have himg_inf : ((v * ·) '' (Submonoid.closure F : Set S)).Infinite :=
    infinite_image_const_mul_of_ne_zero hcl_inf v fun y hy ↦ by
      have hvyR : v * y ∈ greenRClass (1 : S) := (hUF_mul y hy v hv_UF).1.2
      exact fun h0 ↦ hΛ.zero_ne_one (greenR_zero_left.mp (h0 ▸ hvyR)).symm
  have himg_sub : (v * ·) '' (Submonoid.closure F : Set S) ⊆
      U₀ ∩ (polycyclicSubmonoid D : Set S) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyD_cl : y ∈ (Submonoid.closure D : Set S) := Submonoid.closure_mono hFD hy
    rw [← polycyclicSubmonoid_inter_greenRClass_one hΛ hD_sub] at hyD_cl
    exact ⟨(hUF_mul y hy v hv_UF).1.1, Submonoid.mul_mem _ hvD hyD_cl.1⟩
  exact himg_inf ((hCase D hD_sub hD_fin).subset himg_sub)

private lemma finite_polycyclicSubmonoid_diff_of_infinite_inter {S : Type u}
    [InverseMonoidWithZero S] [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SeparatelyContinuousMul S] {Λ F D : Set S}
    (hΛ : IsPolycyclicGeneratingSet Λ) {U₀ : Set S} (hU₀_comp : IsCompact U₀)
    (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) (hF_sub : F ⊆ Λ)
    (hUF_inf : (U₀ ∩ (polycyclicSubmonoid F : Set S)).Infinite)
    (hD_sub : D ⊆ Λ) (hD_fin : D.Finite) (hFD : F ⊆ D)
    (hD_nontriv : ∃ x ∈ D, ∃ y ∈ D, x ≠ y) :
    ((polycyclicSubmonoid D : Set S) \ U₀).Finite := by
  let SD := polycyclicSubmonoid D
  have hSD_closed : IsClosed (SD : Set S) :=
    isClosed_of_zero_mem (zero_mem_polycyclicSubmonoid D)
  have : LocallyCompactSpace SD := hSD_closed.locallyCompactSpace
  have : SeparatelyContinuousMul SD :=
    { continuous_const_mul := fun {a} ↦ Continuous.subtype_mk
        ((continuous_const_mul a.1).comp continuous_subtype_val) _
      continuous_mul_const := fun {b} ↦ Continuous.subtype_mk
        ((continuous_mul_const b.1).comp continuous_subtype_val) _ }
  let D' : Set SD := {x : SD | (x : S) ∈ D}
  have hD'_gen : IsPolycyclicGeneratingSet D' :=
    isPolycyclicGeneratingSet_polycyclicSubmonoid hΛ hD_sub hD_nontriv
  have hD'_fin : D'.Finite := finite_polycyclicGeneratingSet_polycyclicSubmonoid hD_fin
  have hF_le_SD : (polycyclicSubmonoid F : Set S) ⊆ (SD : Set S) := by
    intro x hx
    rcases (mem_polycyclicSubmonoid_iff hΛ hF_sub).mp hx with rfl | ⟨u, hu, w, hw, rfl⟩
    · exact zero_mem_polycyclicSubmonoid D
    · exact (mem_polycyclicSubmonoid_iff hΛ hD_sub).mpr
        (Or.inr ⟨u, Submonoid.closure_mono hFD hu, w, Submonoid.closure_mono hFD hw, rfl⟩)
  have hSD_nd : ¬ DiscreteTopology SD := fun hSD_disc ↦ by
    obtain ⟨W, hW_open, hW_pre⟩ :=
      isOpen_induced_iff.mp (@isOpen_discrete _ _ hSD_disc ({(0 : SD)} : Set SD))
    have h0W : (0 : S) ∈ W := by
      have h0_mem : (0 : SD) ∈ Subtype.val ⁻¹' W := hW_pre ▸ mem_singleton (0 : SD)
      simpa only [mem_preimage, coe_zero_polycyclicSubmonoid] using h0_mem
    have hUW_fin : (U₀ \ W).Finite :=
      finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp (hW_open.mem_nhds h0W)
    have hsub_diff : (U₀ ∩ (polycyclicSubmonoid F : Set S)) \ {0} ⊆ U₀ \ W := by
      rintro x ⟨⟨hxU, hxF⟩, hx0⟩
      refine ⟨hxU, fun hxW ↦ hx0 ?_⟩
      have hxSD : (⟨x, hF_le_SD hxF⟩ : SD) ∈ ({(0 : SD)} : Set SD) := hW_pre ▸ hxW
      simpa only [mem_singleton_iff, Subtype.ext_iff, coe_zero_polycyclicSubmonoid] using hxSD
    exact (hUF_inf.sdiff (finite_singleton 0)) (hUW_fin.subset hsub_diff)
  let U₀' : Set SD := Subtype.val ⁻¹' U₀
  have hU₀'_comp : IsCompact U₀' :=
    hSD_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hU₀_comp
  have hU₀'_nhds : U₀' ∈ 𝓝 (0 : SD) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (by simpa only [coe_zero_polycyclicSubmonoid] using hU₀_nhds)
  have hcompl_fin : U₀'ᶜ.Finite :=
    finite_compl_of_finite hD'_gen hD'_fin hSD_nd hU₀'_comp hU₀'_nhds
  refine (hcompl_fin.image Subtype.val).subset ?_
  rintro z ⟨hzSD, hzU₀⟩
  exact ⟨⟨z, hzSD⟩, hzU₀, rfl⟩

private lemma finite_greenRClass_one_diff_of_infinite_inter {S : Type u}
    [InverseMonoidWithZero S] [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SeparatelyContinuousMul S] {Λ F : Set S}
    (hΛ : IsPolycyclicGeneratingSet Λ) {U₀ : Set S} (hU₀_comp : IsCompact U₀)
    (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) (hF_sub : F ⊆ Λ) (hF_fin : F.Finite)
    (hUF_inter_inf : (U₀ ∩ (polycyclicSubmonoid F : Set S)).Infinite) :
    (greenRClass (1 : S) \ U₀).Finite := by
  let A : Set S := greenRClass (1 : S) \ U₀
  by_contra hA_not_fin
  have hA_inf : A.Infinite := hA_not_fin
  have hF_ne : F.Nonempty := by
    by_contra hF_empty
    rw [not_nonempty_iff_eq_empty] at hF_empty
    have hsub01 : (polycyclicSubmonoid F : Set S) ⊆ {0, 1} := by
      intro x hx
      rw [hF_empty] at hx
      rcases (mem_polycyclicSubmonoid_iff hΛ (empty_subset Λ)).mp hx with
        rfl | ⟨u, hu, w, hw, rfl⟩
      · exact Or.inl rfl
      · rw [Submonoid.closure_empty] at hu hw
        rw [Submonoid.mem_bot.mp hu, Submonoid.mem_bot.mp hw, star_one, one_mul]
        exact Or.inr rfl
    exact hUF_inter_inf (((finite_singleton (1 : S)).insert 0).subset
      (inter_subset_right.trans hsub01))
  let A_g : S → Set S := fun g ↦ {a ∈ A | a * g ∈ U₀}
  have hAg_fin : ∀ g ∈ F, (A_g g).Finite := fun g hgF ↦
    finite_subset_compl_of_mul_gen_mem hΛ hU₀_comp hU₀_nhds (hF_sub hgF)
      (fun _ ha ↦ ha.1.2) (fun _ ha ↦ ha.2)
  let P_F : Set S := ⋃ g ∈ F, setPrefixes hΛ (A_g g)
  have hPF_fin : P_F.Finite := hF_fin.biUnion fun g hgF ↦ finite_setPrefixes hΛ (hAg_fin g hgF)
  let A_F : Set S := A \ P_F
  obtain ⟨v, hv_AF⟩ := (hA_inf.sdiff hPF_fin).nonempty
  have hAF_mul : ∀ y ∈ Submonoid.closure F, ∀ x ∈ A_F, x * y ∈ A_F := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem g hgF =>
      intro x ⟨⟨hxR, hxU⟩, hxP⟩
      have hgΛ : g ∈ Λ := hF_sub hgF
      have hx_pos : x ∈ posSubmonoid Λ := (mem_posSubmonoid_iff_greenR_one hΛ).mpr hxR
      have hg_pos : g ∈ posSubmonoid Λ := mem_posSubmonoid_of_mem hgΛ
      have hxg_pos : x * g ∈ posSubmonoid Λ := Submonoid.mul_mem _ hx_pos hg_pos
      have hxg_R : x * g ∈ greenRClass (1 : S) :=
        (mem_posSubmonoid_iff_greenR_one hΛ).mp hxg_pos
      have hxg_notU : x * g ∉ U₀ := fun hxgU ↦ hxP <| mem_biUnion hgF <|
        (mem_setPrefixes_iff hΛ).mpr
          ⟨x, ⟨⟨hxR, hxU⟩, hxgU⟩, self_mem_wordPrefixes_of_mem_posSubmonoid hΛ hx_pos⟩
      refine ⟨⟨hxg_R, hxg_notU⟩, fun hxgP ↦ hxP ?_⟩
      obtain ⟨f, hfF, hxg_pref⟩ := mem_iUnion₂.mp hxgP
      exact mem_biUnion hfF (mem_setPrefixes_of_mul_mem hΛ hx_pos hg_pos hxg_pref)
    | one =>
      intro x hx
      simpa only [mul_one] using hx
    | mul y₁ y₂ _ _ ih₁ ih₂ =>
      intro x hx
      rw [← mul_assoc]
      exact ih₂ (x * y₁) (ih₁ x hx)
  obtain ⟨D, hD_sub, hD_fin, hFD, hD_nontriv, hvD⟩ :=
    exists_finite_superset_mem_polycyclicSubmonoid hΛ hF_sub hF_fin v
  have hSD_diff_fin : ((polycyclicSubmonoid D : Set S) \ U₀).Finite :=
    finite_polycyclicSubmonoid_diff_of_infinite_inter hΛ hU₀_comp hU₀_nhds hF_sub hUF_inter_inf
      hD_sub hD_fin hFD hD_nontriv
  have hcl_inf : (Submonoid.closure F : Set S).Infinite := by
    rw [← polycyclicSubmonoid_inter_greenRClass_one hΛ hF_sub]
    exact infinite_polycyclicSubmonoid_inter_greenRClass_one hΛ hF_sub hF_ne
  have himg_inf : ((v * ·) '' (Submonoid.closure F : Set S)).Infinite :=
    infinite_image_const_mul_of_ne_zero hcl_inf v fun y hy ↦ by
      have hvyR : v * y ∈ greenRClass (1 : S) := (hAF_mul y hy v hv_AF).1.1
      exact fun h0 ↦ hΛ.zero_ne_one (greenR_zero_left.mp (h0 ▸ hvyR)).symm
  have himg_sub : (v * ·) '' (Submonoid.closure F : Set S) ⊆
      (polycyclicSubmonoid D : Set S) \ U₀ := by
    rintro _ ⟨y, hy, rfl⟩
    have hyD_cl : y ∈ (Submonoid.closure D : Set S) := Submonoid.closure_mono hFD hy
    rw [← polycyclicSubmonoid_inter_greenRClass_one hΛ hD_sub] at hyD_cl
    exact ⟨Submonoid.mul_mem _ hvD hyD_cl.1, (hAF_mul y hy v hv_AF).1.2⟩
  exact himg_inf (hSD_diff_fin.subset himg_sub)

/-- In any non-discrete locally compact Hausdorff semitopological polycyclic monoid `S`, for every
compact neighborhood `U₀` of `0`, the set difference `greenRClass 1 \ U₀` is finite. -/
theorem finite_greenRClass_one_diff {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) {U₀ : Set S}
    (hU₀_comp : IsCompact U₀) (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) :
    (greenRClass (1 : S) \ U₀).Finite := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  obtain ⟨F, hF_sub, hF_fin, hUF_inf⟩ :=
    exists_finite_subset_infinite_inter_polycyclicSubmonoid hΛ hnd hU₀_comp hU₀_nhds
  exact finite_greenRClass_one_diff_of_infinite_inter hΛ hU₀_comp hU₀_nhds hF_sub hF_fin hUF_inf

/-- In any non-discrete locally compact Hausdorff semitopological polycyclic monoid `S`, every
compact neighborhood `U₀` of `0` contains all but finitely many elements of every Green
$\mathcal{R}$-class `greenRClass x` (`x : S`). -/
theorem finite_greenRClass_diff {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) {U₀ : Set S}
    (hU₀_comp : IsCompact U₀) (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) (x : S) :
    (greenRClass x \ U₀).Finite := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  by_cases hx : x = 0
  · rw [hx, greenRClass_zero]
    exact (finite_singleton (0 : S)).sdiff
  · obtain ⟨u, hu, hxu, -⟩ := exists_mem_posSubmonoid_greenRClass_eq hΛ hx
    let V₀ : Set S := (star u * ·) ⁻¹' U₀
    have hV₀_nhds : V₀ ∈ 𝓝 (0 : S) :=
      (continuous_const_mul (star u)).continuousAt.preimage_mem_nhds
        (by simpa only [mul_zero] using hU₀_nhds)
    have hR₁_diff_V₀ : (greenRClass (1 : S) \ V₀).Finite := by
      have hsub : greenRClass (1 : S) \ V₀ ⊆ (greenRClass (1 : S) \ U₀) ∪ (U₀ \ V₀) :=
        fun y ⟨hyR, hyV⟩ ↦
          by_cases (fun hyU : y ∈ U₀ ↦ Or.inr ⟨hyU, hyV⟩) (fun hyU ↦ Or.inl ⟨hyR, hyU⟩)
      exact ((finite_greenRClass_one_diff hnd hU₀_comp hU₀_nhds).union
        (finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hV₀_nhds)).subset hsub
    have himg_sub : greenRClass x \ U₀ ⊆ (star u * ·) '' (greenRClass (1 : S) \ V₀) := by
      rintro z ⟨hzR, hzU⟩
      rw [hxu, greenRClass_star_pos hΛ hu, ← greenRClass_one_eq_posSubmonoid hΛ] at hzR
      obtain ⟨y, hyR₁, rfl⟩ := hzR
      exact ⟨y, ⟨hyR₁, hzU⟩, rfl⟩
    exact (hR₁_diff_V₀.image (star u * ·)).subset himg_sub

/-! ### 2. Finite Complement, Compactness, and One-Point Compactification -/

/-- In any non-discrete locally compact Hausdorff semitopological polycyclic monoid `S`, the
complement `U₀ᶜ` of every compact neighborhood `U₀` of `0` is finite. -/
theorem finite_compl_of_isCompact_mem_nhds_zero {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) {U₀ : Set S}
    (hU₀_comp : IsCompact U₀) (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) :
    U₀ᶜ.Finite := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  by_contra hcompl_not_fin
  have hcompl_inf : U₀ᶜ.Infinite := hcompl_not_fin
  let B : Set (posSubmonoid Λ) :=
    {u : posSubmonoid Λ | (greenRClass (star (u : S)) \ U₀).Nonempty}
  have hB_inf : B.Infinite := by
    intro hB_fin
    have hsub : U₀ᶜ ⊆ ⋃ u ∈ B, (greenRClass (star (u : S)) \ U₀) := by
      intro x hx
      have hx0 : x ≠ 0 := fun hx0 ↦ hx (hx0 ▸ mem_of_mem_nhds hU₀_nhds)
      obtain ⟨u₀, hu₀, hxu₀, -⟩ := exists_mem_posSubmonoid_greenRClass_eq hΛ hx0
      have hxR : x ∈ greenRClass (star u₀) := hxu₀ ▸ GreenR.refl x
      exact mem_biUnion (x := (⟨u₀, hu₀⟩ : posSubmonoid Λ)) ⟨x, hxR, hx⟩ ⟨hxR, hx⟩
    exact hcompl_inf
      ((hB_fin.biUnion fun u _ ↦
        finite_greenRClass_diff hnd hU₀_comp hU₀_nhds (star (u : S))).subset hsub)
  have hchoice : ∀ u : B, ∃ v : posSubmonoid Λ,
      star (u.1 : S) * (v : S) ∈ U₀ᶜ ∧ ∀ g ∈ Λ, (star (u.1 : S) * (v : S)) * g ∈ U₀ := by
    intro u
    let φ : posSubmonoid Λ → S := fun v ↦ star (u.1 : S) * (v : S)
    have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦
      ((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ).mp h).2
    let M : Set (posSubmonoid Λ) := {v : posSubmonoid Λ | φ v ∈ U₀ᶜ}
    have hM_sub : M ⊆ φ ⁻¹' (greenRClass (star (u.1 : S)) \ U₀) := fun v hv ↦ by
      refine ⟨?_, hv⟩
      rw [greenRClass_star_pos hΛ u.1.2]
      exact ⟨v.1, v.2, rfl⟩
    have hM_fin : M.Finite :=
      ((finite_greenRClass_diff hnd hU₀_comp hU₀_nhds (star (u.1 : S))).preimage
        hφ_inj.injOn).subset hM_sub
    have hM_ne : M.Nonempty := by
      obtain ⟨x, hxR, hxU⟩ := u.2
      rw [greenRClass_star_pos hΛ u.1.2] at hxR
      obtain ⟨v₀, hv₀, rfl⟩ := hxR
      exact ⟨⟨v₀, hv₀⟩, hxU⟩
    obtain ⟨v, hvF, hvmax⟩ := Finset.exists_max_image hM_fin.toFinset (posWordLength hΛ)
      (hM_fin.toFinset_nonempty.mpr hM_ne)
    refine ⟨v, hM_fin.mem_toFinset.mp hvF, fun g hg ↦ ?_⟩
    by_contra hnotU
    let w : posSubmonoid Λ := v * ⟨g, mem_posSubmonoid_of_mem hg⟩
    have hwM : w ∈ M := by
      change star (u.1 : S) * ((v : S) * g) ∈ U₀ᶜ
      rwa [← mul_assoc]
    have hle : posWordLength hΛ w ≤ posWordLength hΛ v := hvmax w (hM_fin.mem_toFinset.mpr hwM)
    have hlen : posWordLength hΛ w = posWordLength hΛ v + 1 := by
      rw [posWordLength_mul, posWordLength_gen hΛ hg]
    omega
  choose v hv_compl hv_mul using hchoice
  let ψ : B → S := fun u ↦ star (u.1 : S) * (v u : S)
  have hψ_inj : Function.Injective ψ := fun u₁ u₂ h ↦
    Subtype.ext (((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ).mp h).1)
  have : Infinite B := hB_inf.to_subtype
  obtain ⟨g, hg⟩ := hΛ.isGeneratingSet.nonempty
  exact (infinite_range_of_injective hψ_inj)
    (finite_subset_compl_of_mul_gen_mem hΛ hU₀_comp hU₀_nhds hg
      (by rintro _ ⟨u, rfl⟩; exact hv_compl u)
      (by rintro _ ⟨u, rfl⟩; exact hv_mul u g hg))

/-- Every non-discrete locally compact Hausdorff semitopological polycyclic monoid `S` is
compact. -/
theorem compactSpace_of_not_discreteTopology {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) :
    CompactSpace S := by
  obtain ⟨U₀, hU₀_comp, hU₀_nhds⟩ := exists_compact_mem_nhds (0 : S)
  refine ⟨?_⟩
  rw [← union_compl_self U₀]
  exact hU₀_comp.union (finite_compl_of_isCompact_mem_nhds_zero hnd hU₀_comp hU₀_nhds).isCompact

/-- For any compact neighborhood `U₀` of `0` in a non-discrete locally compact Hausdorff
semitopological polycyclic monoid `S`, the complement `U₀ᶜ` is finite and `S` is compact. -/
theorem finite_compl_and_compactSpace {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) {U₀ : Set S}
    (hU₀_comp : IsCompact U₀) (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) :
    U₀ᶜ.Finite ∧ CompactSpace S := by
  have hfin : U₀ᶜ.Finite := finite_compl_of_isCompact_mem_nhds_zero hnd hU₀_comp hU₀_nhds
  exact ⟨hfin, ⟨union_compl_self U₀ ▸ hU₀_comp.union hfin.isCompact⟩⟩

/-- In any Hausdorff semitopological polycyclic monoid `S`, the subtype `{x : S // x ≠ 0}` of
nonzero elements carries the discrete topology. -/
scoped instance instDiscreteTopologyNonzeroSubtype {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S] :
    DiscreteTopology {x : S // x ≠ 0} :=
  discreteTopology_iff_isOpen_singleton.mpr fun a ↦ by
    have hpre : Subtype.val ⁻¹' ({a.1} : Set S) = {a} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
    rw [← hpre]
    exact (isOpen_singleton_of_ne_zero a.2).preimage continuous_subtype_val

/-- The nonzero subspace `{x : S // x ≠ 0}` of a Hausdorff semitopological polycyclic monoid `S`
carries the discrete topology. -/
theorem discreteTopology_nonzero_subtype (S : Type u) [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S] :
    DiscreteTopology {x : S // x ≠ 0} :=
  inferInstance

/-- In any non-discrete locally compact Hausdorff semitopological polycyclic monoid `S`, a subset
`U : Set S` is open if and only if `(0 : S) ∈ U → Uᶜ.Finite`. -/
theorem isOpen_iff_zero_mem_imp_compl_finite {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) (U : Set S) :
    IsOpen U ↔ ((0 : S) ∈ U → Uᶜ.Finite) :=
  (CompactPolycyclicMonoid.isOpen_iff_compact_t1_isolated.mpr
    ⟨compactSpace_of_not_discreteTopology hnd, inferInstance,
      fun _ ha ↦ isOpen_singleton_of_ne_zero ha⟩) U

/-- Any non-discrete locally compact Hausdorff semitopological polycyclic monoid `S` is
homeomorphic to the Alexandroff one-point compactification `OnePoint {x : S // x ≠ 0}` of the
discrete space `{x : S // x ≠ 0}`, sending `0 ↦ ∞` and `x ≠ 0 ↦ ↑⟨x, hx⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def homeomorphOnePoint {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) :
    S ≃ₜ OnePoint {x : S // x ≠ 0} := by
  classical
  let X := {x : S // x ≠ 0}
  let toFun : S → OnePoint X := fun x ↦
    if hx : x = 0 then OnePoint.infty else ((⟨x, hx⟩ : X) : OnePoint X)
  let invFun : OnePoint X → S := fun p ↦ p.elim 0 Subtype.val
  let e : S ≃ OnePoint X :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        by_cases hx : x = 0 <;> simp [toFun, invFun, hx]
      right_inv := fun p ↦ by
        induction p using OnePoint.rec with
        | infty => simp [toFun, invFun]
        | coe y => simp [toFun, invFun, y.2] }
  refine e.toHomeomorph fun U ↦ ?_
  by_cases hU : OnePoint.infty ∈ U
  · have h0 : (0 : S) ∈ e ⁻¹' U := by
      change toFun 0 ∈ U
      simp [toFun, hU]
    rw [isOpen_iff_zero_mem_imp_compl_finite hnd, OnePoint.isOpen_iff_of_mem hU]
    have hcomp_iff : (e ⁻¹' U)ᶜ.Finite ↔ (((↑) : X → OnePoint X) ⁻¹' U)ᶜ.Finite := by
      have himg : ((↑) : X → OnePoint X) '' (((↑) : X → OnePoint X) ⁻¹' U)ᶜ = Uᶜ := by
        ext p
        induction p using OnePoint.rec with
        | infty => simp [hU]
        | coe y => simp
      calc (e ⁻¹' U)ᶜ.Finite ↔ (e '' (e ⁻¹' U)ᶜ).Finite :=
            (finite_image_iff e.injective.injOn).symm
        _ ↔ Uᶜ.Finite := by rw [← preimage_compl, e.image_preimage]
        _ ↔ (((↑) : X → OnePoint X) '' (((↑) : X → OnePoint X) ⁻¹' U)ᶜ).Finite := by rw [himg]
        _ ↔ (((↑) : X → OnePoint X) ⁻¹' U)ᶜ.Finite :=
            finite_image_iff OnePoint.coe_injective.injOn
    exact ⟨fun hf ↦ ⟨isClosed_discrete _, isCompact_iff_finite.mpr (hcomp_iff.mp (hf h0))⟩,
      fun ⟨_, hc⟩ _ ↦ hcomp_iff.mpr (isCompact_iff_finite.mp hc)⟩
  · have h0 : (0 : S) ∉ e ⁻¹' U := by
      change toFun 0 ∉ U
      simp [toFun, hU]
    rw [isOpen_iff_zero_mem_imp_compl_finite hnd, OnePoint.isOpen_iff_of_notMem hU]
    exact ⟨fun _ ↦ isOpen_discrete _, fun _ hmem ↦ False.elim (h0 hmem)⟩

/-- `homeomorphOnePoint` maps `0` to the point at infinity `∞`. -/
@[simp, grind =] theorem homeomorphOnePoint_zero {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) :
    homeomorphOnePoint hnd (0 : S) = OnePoint.infty := by
  classical
  change (if _ : (0 : S) = 0 then OnePoint.infty else _) = OnePoint.infty
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

/-- `homeomorphOnePoint` maps every nonzero element `x` (`hx : x ≠ 0`) to `↑⟨x, hx⟩`. -/
@[simp, grind =] theorem homeomorphOnePoint_of_ne_zero {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) {x : S} (hx : x ≠ 0) :
    homeomorphOnePoint hnd x =
      ((⟨x, hx⟩ : {y : S // y ≠ 0}) : OnePoint {y : S // y ≠ 0}) := by
  classical
  change (if h : x = 0 then OnePoint.infty else _) = _
  split_ifs with h
  · exact False.elim (hx h)
  · rfl

/-- Pointwise evaluation formula for `homeomorphOnePoint` under any `Decidable (x = 0)` instance. -/
theorem homeomorphOnePoint_apply {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) (x : S) [Decidable (x = 0)] :
    homeomorphOnePoint hnd x =
      if hx : x = 0 then OnePoint.infty
      else ((⟨x, hx⟩ : {y : S // y ≠ 0}) : OnePoint {y : S // y ≠ 0}) := by
  by_cases hx : x = 0
  · subst hx
    simp only [homeomorphOnePoint_zero, ↓reduceDIte]
  · simp only [homeomorphOnePoint_of_ne_zero hnd hx, hx, ↓reduceDIte]

/-- `(homeomorphOnePoint hnd).symm` maps `∞` back to `0`. -/
@[simp, grind =] theorem homeomorphOnePoint_symm_infty {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) :
    (homeomorphOnePoint hnd).symm OnePoint.infty = (0 : S) := rfl

/-- `(homeomorphOnePoint hnd).symm` maps a finite point `↑y` back to `(y : S)`. -/
@[simp, grind =] theorem homeomorphOnePoint_symm_some {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) (y : {x : S // x ≠ 0}) :
    (homeomorphOnePoint hnd).symm (y : OnePoint {x : S // x ≠ 0}) = (y : S) := rfl

/-! ### 3. Main Dichotomy, Rank Uniqueness, and Topological-Monoid Corollary -/

private lemma discreteTopology_of_continuous_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] {f : X → Y} (hf : Continuous f)
    (hinj : Function.Injective f) : DiscreteTopology X :=
  discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have hpre : f ⁻¹' {f x} = {x} := ext fun y ↦ by
      simp only [mem_preimage, mem_singleton_iff, hinj.eq_iff]
    exact hpre ▸ (isOpen_discrete {f x}).preimage hf

/-- Every Hausdorff locally compact semitopological polycyclic monoid `S` is either discrete or
compact. -/
theorem discreteTopology_or_compactSpace (S : Type u) [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] :
    DiscreteTopology S ∨ CompactSpace S :=
  by_cases Or.inl fun hnd ↦ Or.inr (compactSpace_of_not_discreteTopology hnd)

/-- Mutual exclusivity of the dichotomy: no topological polycyclic monoid `S` can be
simultaneously discrete and compact (since every polycyclic monoid is infinite). -/
theorem not_discreteTopology_and_compactSpace (S : Type u) [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] :
    ¬ (DiscreteTopology S ∧ CompactSpace S) := by
  rintro ⟨_, _⟩
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  have : Nonempty Λ := hΛ.isGeneratingSet.nonempty.to_subtype
  have hinf : Infinite S :=
    Infinite.of_injective (polycyclicEvalMulEquiv hΛ) (polycyclicEvalMulEquiv hΛ).injective
  exact hinf.not_finite finite_of_compact_of_discrete

/-- Branch exclusivity in the classification: for any cardinal `κ`, a topological polycyclic
monoid `S` cannot be topologically isomorphic to both `DiscreteCardinalPolycyclicMonoid κ` and
`CompactCardinalPolycyclicMonoid κ`. -/
theorem isEmpty_continuousMulEquiv_discrete_and_compact (S : Type u) [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] (κ : Cardinal.{u}) :
    ¬ (Nonempty (S ≃ₜ* DiscreteCardinalPolycyclicMonoid κ) ∧
      Nonempty (S ≃ₜ* CompactCardinalPolycyclicMonoid κ)) := by
  rintro ⟨⟨e₁⟩, ⟨e₂⟩⟩
  have hdisc : DiscreteTopology S :=
    discreteTopology_of_continuous_injective e₁.continuous e₁.injective
  have hcomp : CompactSpace S := e₂.symm.toHomeomorph.compactSpace
  exact not_discreteTopology_and_compactSpace S ⟨hdisc, hcomp⟩

/-- Every Hausdorff locally compact semitopological polycyclic monoid `S` is topologically
isomorphic either to `DiscreteCardinalPolycyclicMonoid κ` ($\mathcal{P}_\kappa^d$) or to
`CompactCardinalPolycyclicMonoid κ` ($\mathcal{P}_\kappa^c$) for a unique cardinal `κ` satisfying
`2 ≤ κ`. -/
theorem existsUnique_cardinal_continuousMulEquiv_discrete_or_compact (S : Type u)
    [InverseMonoidWithZero S] [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SeparatelyContinuousMul S] :
    ∃! κ : Cardinal.{u}, 2 ≤ κ ∧
      (Nonempty (S ≃ₜ* DiscreteCardinalPolycyclicMonoid κ) ∨
        Nonempty (S ≃ₜ* CompactCardinalPolycyclicMonoid κ)) := by
  obtain ⟨κ, ⟨hκ, ⟨e⟩⟩, huniq⟩ := existsUnique_cardinal_mulEquiv S
  refine ⟨κ, ⟨hκ, ?_⟩, fun κ' ⟨hκ', hbranch⟩ ↦ ?_⟩
  · by_cases hd : DiscreteTopology S
    · exact Or.inl ⟨DiscretePolycyclicMonoid.continuousMulEquivOfMulEquiv e⟩
    · exact Or.inr ⟨CompactPolycyclicMonoid.continuousMulEquivOfMulEquiv e
        (isOpen_iff_zero_mem_imp_compl_finite hd)⟩
  · rcases hbranch with hbranch | hbranch
    · obtain ⟨φ⟩ := hbranch
      exact huniq κ' ⟨hκ', ⟨φ.toMulEquiv.trans DiscretePolycyclicMonoid.toPolycyclic⟩⟩
    · obtain ⟨φ⟩ := hbranch
      exact huniq κ' ⟨hκ', ⟨φ.toMulEquiv.trans CompactPolycyclicMonoid.toPolycyclic⟩⟩

/-- Every Hausdorff locally compact topological polycyclic monoid `S` (with jointly continuous
multiplication) is discrete. -/
theorem discreteTopology_of_continuousMul (S : Type u) [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [ContinuousMul S] :
    DiscreteTopology S := by
  by_contra hnd
  obtain ⟨κ, ⟨hκ, hbranch⟩, -⟩ := existsUnique_cardinal_continuousMulEquiv_discrete_or_compact S
  rcases hbranch with hbranch | hbranch
  · obtain ⟨φ⟩ := hbranch
    exact hnd (discreteTopology_of_continuous_injective φ.continuous φ.injective)
  · obtain ⟨φ⟩ := hbranch
    refine not_continuousMul_compactCardinalPolycyclicMonoid hκ ⟨?_⟩
    have heq : (fun p : CompactCardinalPolycyclicMonoid κ × CompactCardinalPolycyclicMonoid κ ↦
        p.1 * p.2) = fun p ↦ φ (φ.symm p.1 * φ.symm p.2) := by
      ext p
      rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply]
    rw [heq]
    exact φ.continuous.comp
      ((φ.symm.continuous.comp continuous_fst).mul (φ.symm.continuous.comp continuous_snd))

/-- Every Hausdorff locally compact topological polycyclic monoid `S` is topologically isomorphic
to `DiscreteCardinalPolycyclicMonoid κ` ($\mathcal{P}_\kappa^d$) for a unique cardinal `κ`
satisfying `2 ≤ κ`. -/
theorem existsUnique_cardinal_continuousMulEquiv_discrete (S : Type u) [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [ContinuousMul S] :
    ∃! κ : Cardinal.{u}, 2 ≤ κ ∧ Nonempty (S ≃ₜ* DiscreteCardinalPolycyclicMonoid κ) := by
  have : DiscreteTopology S := discreteTopology_of_continuousMul S
  obtain ⟨κ, ⟨hκ, ⟨e⟩⟩, huniq⟩ := existsUnique_cardinal_mulEquiv S
  exact ⟨κ, ⟨hκ, ⟨DiscretePolycyclicMonoid.continuousMulEquivOfMulEquiv e⟩⟩,
    fun κ' ⟨hκ', ⟨φ⟩⟩ ↦ huniq κ' ⟨hκ', ⟨φ.toMulEquiv.trans DiscretePolycyclicMonoid.toPolycyclic⟩⟩⟩

/-! ### 4. Concrete Finite-Rank and Countable-Rank Realizations -/

/-- `CompactPolycyclicMonoid Bool` is a non-discrete compact Hausdorff locally compact
semitopological polycyclic monoid topologically isomorphic to
`CompactCardinalPolycyclicMonoid 2`. -/
theorem compactPolycyclicMonoid_bool_rank_two :
    IsPolycyclicMonoid (CompactPolycyclicMonoid Bool) ∧
      T2Space (CompactPolycyclicMonoid Bool) ∧
      LocallyCompactSpace (CompactPolycyclicMonoid Bool) ∧
      SeparatelyContinuousMul (CompactPolycyclicMonoid Bool) ∧
      ¬ DiscreteTopology (CompactPolycyclicMonoid Bool) ∧
      CompactSpace (CompactPolycyclicMonoid Bool) ∧
      Nonempty (CompactPolycyclicMonoid Bool ≃ₜ*
        CompactCardinalPolycyclicMonoid (2 : Cardinal.{0})) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    CompactPolycyclicMonoid.not_discreteTopology, inferInstance,
    compactPolycyclicMonoid_continuousMulEquiv_iff.mpr
      (Cardinal.mk_bool.trans (Cardinal.mk_out 2).symm)⟩

/-- `CompactPolycyclicMonoid ℕ` is a non-discrete compact Hausdorff locally compact semitopological
polycyclic monoid topologically isomorphic to
`CompactCardinalPolycyclicMonoid Cardinal.aleph0`. -/
theorem compactPolycyclicMonoid_nat_rank_aleph0 :
    IsPolycyclicMonoid (CompactPolycyclicMonoid ℕ) ∧
      T2Space (CompactPolycyclicMonoid ℕ) ∧
      LocallyCompactSpace (CompactPolycyclicMonoid ℕ) ∧
      SeparatelyContinuousMul (CompactPolycyclicMonoid ℕ) ∧
      ¬ DiscreteTopology (CompactPolycyclicMonoid ℕ) ∧
      CompactSpace (CompactPolycyclicMonoid ℕ) ∧
      Nonempty (CompactPolycyclicMonoid ℕ ≃ₜ*
        CompactCardinalPolycyclicMonoid Cardinal.aleph0.{0}) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    CompactPolycyclicMonoid.not_discreteTopology, inferInstance,
    compactPolycyclicMonoid_continuousMulEquiv_iff.mpr
      (Cardinal.mk_nat.trans (Cardinal.mk_out Cardinal.aleph0.{0}).symm)⟩

/-- `DiscretePolycyclicMonoid ℕ` is a discrete non-compact Hausdorff locally compact topological
polycyclic monoid topologically isomorphic to
`DiscreteCardinalPolycyclicMonoid Cardinal.aleph0`. -/
theorem discretePolycyclicMonoid_nat_rank_aleph0 :
    IsPolycyclicMonoid (DiscretePolycyclicMonoid ℕ) ∧
      T2Space (DiscretePolycyclicMonoid ℕ) ∧
      LocallyCompactSpace (DiscretePolycyclicMonoid ℕ) ∧
      ContinuousMul (DiscretePolycyclicMonoid ℕ) ∧
      DiscreteTopology (DiscretePolycyclicMonoid ℕ) ∧
      ¬ CompactSpace (DiscretePolycyclicMonoid ℕ) ∧
      Nonempty (DiscretePolycyclicMonoid ℕ ≃ₜ*
        DiscreteCardinalPolycyclicMonoid Cardinal.aleph0.{0}) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    DiscretePolycyclicMonoid.not_compactSpace,
    discretePolycyclicMonoid_continuousMulEquiv_iff.mpr
      (Cardinal.mk_nat.trans (Cardinal.mk_out Cardinal.aleph0.{0}).symm)⟩

end Papers.arxiv_1609_02865
