module

public import Papers.arxiv_1611_05166.PartialMaps

/-!
# Domain Projection, Inf-Sup Metric Criteria, and Graphical Convergence of Partial Maps

Formalization of the foundational characterizations of bornological ideal convergence of partial
maps in Section 3 (Propositions 3.1–3.3 and Theorem 3.4) of Prasanta Malik and Argha Ghosh,
*Convergence of partial maps via bornology through ideal and its characterization*
(`arXiv:1611.05166`, 2016-11-16, CC0 1.0):

1. **Domain projection (`Papers.arxiv_1611_05166.PartialMap.prop_3_1_lower`,
   `Papers.arxiv_1611_05166.PartialMap.prop_3_1_upper`,
   `Papers.arxiv_1611_05166.PartialMap.prop_3_1`)**: lower, upper, and two-sided bornological
   `I`-convergence of a net of partial maps implies the corresponding bornological convergence of
   their underlying domains along `I.toFilter`.
2. **Inf-sup `ENNReal` metric characterizations
   (`Papers.arxiv_1611_05166.PartialMap.prop_3_2_upper_iff_iSup_iInf`,
   `Papers.arxiv_1611_05166.PartialMap.prop_3_3_lower_iff_iSup_iInf`)**: upper and lower
   bornological `I`-convergence are characterized via `⨆`–`⨅` extended-distance inequalities over
   bounded slices of the domains, avoiding real infimum/supremum junk-value defaults on empty or
   unbounded slices.
3. **Graphical convergence
   (`Papers.arxiv_1611_05166.PartialMap.graph_inter_prod_univ_subset_thickening_iff`,
   `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph_lower`,
   `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph_upper`,
   `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph`,
   `Papers.arxiv_1611_05166.PartialMap.isLim_iff_graph_eventually_atTop`)**: equivalence between
   bornological `I`-convergence of partial maps relative to `b` and bornological convergence of
   their graphs in `X × Y` (under the box product metric) relative to the cylinder bornology
   `@Bornology.induced (X × Y) X b Prod.fst`.
4. **Concrete non-constant and negative benchmarks**: domain convergence, graphical convergence,
   `ENNReal` `⨆`–`⨅` convergence, and graphical non-convergence witnesses on
   `Papers.arxiv_1611_05166.PartialMap.unitIntervalShiftSeq`,
   `Papers.arxiv_1611_05166.PartialMap.unitIntervalId`, and
   `Papers.arxiv_1611_05166.PartialMap.zeroConst`.

## Main declarations

- `Papers.arxiv_1611_05166.PartialMap.prop_3_1_lower`,
  `Papers.arxiv_1611_05166.PartialMap.prop_3_1_upper`,
  `Papers.arxiv_1611_05166.PartialMap.prop_3_1`: lower, upper, and two-sided bornological
  `I`-convergence of partial maps project to bornological filter convergence of their domains along
  `I.toFilter`.
- `Papers.arxiv_1611_05166.PartialMap.prop_3_2_upper_iff_iSup_iInf`: `ENNReal` `⨆`–`⨅` metric
  characterization of `Papers.arxiv_1611_05166.PartialMap.IsUpperIdealLim`.
- `Papers.arxiv_1611_05166.PartialMap.prop_3_3_lower_iff_iSup_iInf`: `ENNReal` `⨆`–`⨅` metric
  characterization of `Papers.arxiv_1611_05166.PartialMap.IsLowerIdealLim`.
- `Papers.arxiv_1611_05166.PartialMap.graph_inter_prod_univ_subset_thickening_iff`: pointwise
  equivalence between cylinder-slice graph thickening inclusion under the box metric on `X × Y` and
  restricted-image thickening inclusion across all subsets `B₁ ⊆ B`.
- `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph_lower`,
  `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph_upper`,
  `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph`: lower, upper, and two-sided graphical
  convergence characterizations of bornological `I`-convergence under
  `@Bornology.induced (X × Y) X b Prod.fst`.
- `Papers.arxiv_1611_05166.PartialMap.isLim_iff_graph_eventually_atTop`: cofinal-net specialization
  characterizing `Papers.arxiv_1611_05166.PartialMap.IsLim` via eventual vertical-cylinder graph
  inclusions along `Filter.atTop`.
- `Papers.arxiv_1611_05166.PartialMap.isFilterLim_domain_unitIntervalShiftSeq_evenExtension`,
  `Papers.arxiv_1611_05166.PartialMap.isFilterLim_graph_unitIntervalShiftSeq_evenExtension`,
  `Papers.arxiv_1611_05166.PartialMap.iSup_iInf_upper_unitIntervalShiftSeq_evenExtension`,
  `Papers.arxiv_1611_05166.PartialMap.iSup_iInf_lower_unitIntervalShiftSeq_evenExtension`,
  `Papers.arxiv_1611_05166.PartialMap.not_isFilterLim_graph_const_zeroConst_unitIntervalId`:
  concrete witnesses on `ℝ`.

## Source correspondence

- `main.tex` (`arXiv:1611.05166`, 2016-11-16, CC0 1.0,
  Prasanta Malik & Argha Ghosh):
  - Section 2, visual description following Definition 2.8:
    `Papers.arxiv_1611_05166.PartialMap.graph_inter_prod_univ_subset_thickening_iff`,
    `Papers.arxiv_1611_05166.PartialMap.isLim_iff_graph_eventually_atTop`.
  - Section 3, Proposition 3.1(i): `Papers.arxiv_1611_05166.PartialMap.prop_3_1_lower`.
  - Section 3, Proposition 3.1(ii): `Papers.arxiv_1611_05166.PartialMap.prop_3_1_upper`.
  - Section 3, Proposition 3.1 (two-sided): `Papers.arxiv_1611_05166.PartialMap.prop_3_1`.
  - Section 3, Proposition 3.2: `Papers.arxiv_1611_05166.PartialMap.prop_3_2_upper_iff_iSup_iInf`.
  - Section 3, Proposition 3.3: `Papers.arxiv_1611_05166.PartialMap.prop_3_3_lower_iff_iSup_iInf`.
  - Section 3, Theorem 3.4(1): `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph_lower`.
  - Section 3, Theorem 3.4(2): `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph_upper`.
  - Section 3, Theorem 3.4 (two-sided): `Papers.arxiv_1611_05166.PartialMap.thm_3_4_graph`.

## Implementation notes

None on these results; see `README.md` (`## Formalization Notes`) for Proposition 3.5 and
Theorems 3.6–3.7.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_1611_05166.PartialMap

section Characterizations

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {b : Bornology X}
  {Γ : Type*} {I : Order.Ideal (Set Γ)} {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}

/-! ### Domain projection of bornological ideal convergence -/

private lemma domain_inter_subset_thickening_of_imageOn {v w : PartialMap X Y} {B : Set X} {ε : ℝ}
    (h : ∀ B₁ ⊆ B, v.imageOn B₁ ⊆ Metric.thickening ε (w.imageOn (Metric.thickening ε B₁))) :
    v.domain ∩ B ⊆ Metric.thickening ε w.domain := by
  rintro x ⟨hxD, hxB⟩
  have hmem : v.toFun ⟨x, hxD⟩ ∈ v.imageOn {x} :=
    (v.mem_imageOn_iff {x} _).mpr ⟨⟨x, hxD⟩, Set.mem_singleton x, rfl⟩
  obtain ⟨y, hy, -⟩ := Metric.mem_thickening_iff.mp (h {x} (Set.singleton_subset_iff.mpr hxB) hmem)
  obtain ⟨z, hz, -⟩ := (w.mem_imageOn_iff _ y).mp hy
  rw [Metric.thickening_singleton, Metric.mem_ball, dist_comm] at hz
  exact Metric.mem_thickening_iff.mpr ⟨(z : X), z.2, hz⟩

/-- Lower bornological `I`-convergence of a net of partial maps `u_net` to `u` relative to `b`
implies lower bornological convergence of their domains `fun γ ↦ (u_net γ).domain` to `u.domain`
along `I.toFilter`. -/
theorem prop_3_1_lower (h : IsLowerIdealLim b I u_net u) :
    Bornology.IsLowerFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain := by
  rw [isLowerIdealLim_iff] at h
  rw [Bornology.isLowerFilterLim_iff]
  intro B hB ε hε
  exact Filter.mem_of_superset (h B hB ε hε) fun _ hγ ↦
    domain_inter_subset_thickening_of_imageOn hγ

/-- Upper bornological `I`-convergence of a net of partial maps `u_net` to `u` relative to `b`
implies upper bornological convergence of their domains `fun γ ↦ (u_net γ).domain` to `u.domain`
along `I.toFilter`. -/
theorem prop_3_1_upper (h : IsUpperIdealLim b I u_net u) :
    Bornology.IsUpperFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain := by
  rw [isUpperIdealLim_iff] at h
  rw [Bornology.isUpperFilterLim_iff]
  intro B hB ε hε
  exact Filter.mem_of_superset (h B hB ε hε) fun _ hγ ↦
    domain_inter_subset_thickening_of_imageOn hγ

/-- Two-sided bornological `I`-convergence of a net of partial maps `u_net` to `u` relative to `b`
implies two-sided bornological convergence of their domains `fun γ ↦ (u_net γ).domain` to
`u.domain` along `I.toFilter`. -/
theorem prop_3_1 (h : IsIdealLim b I u_net u) :
    Bornology.IsFilterLim b I.toFilter (fun γ ↦ (u_net γ).domain) u.domain :=
  Bornology.isFilterLim_iff.mpr
    ⟨prop_3_1_lower h.isLowerIdealLim, prop_3_1_upper h.isUpperIdealLim⟩

/-! ### Inf-sup `ENNReal` metric characterizations -/

private lemma iSup_iInf_lt_of_imageOn_subset_thickening_half {v w : PartialMap X Y} {B : Set X}
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ B₁ ⊆ B, v.imageOn B₁ ⊆
      Metric.thickening (ε / 2) (w.imageOn (Metric.thickening (ε / 2) B₁))) :
    ⨆ (z : v.domain) (_ : (z : X) ∈ B),
      ⨅ (x : w.domain) (_ : (x : X) ∈ Metric.ball (z : X) ε),
        edist (v.toFun z) (w.toFun x) < ENNReal.ofReal ε := by
  refine (iSup₂_le fun z hzB ↦ ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  have hmem : v.toFun z ∈ v.imageOn {(z : X)} :=
    (v.mem_imageOn_iff {(z : X)} _).mpr ⟨z, Set.mem_singleton _, rfl⟩
  have hth := h {(z : X)} (Set.singleton_subset_iff.mpr hzB) hmem
  obtain ⟨y, hy_img, hedist⟩ := (Metric.mem_thickening_iff_exists_edist_lt _ _).mp hth
  obtain ⟨x, hx_th, rfl⟩ := (w.mem_imageOn_iff _ y).mp hy_img
  rw [Metric.thickening_singleton] at hx_th
  have hx_ball : (x : X) ∈ Metric.ball (z : X) ε :=
    Metric.ball_subset_ball (half_lt_self hε).le hx_th
  exact (iInf₂_le x hx_ball).trans hedist.le

private lemma imageOn_subset_thickening_of_iSup_iInf_lt {v w : PartialMap X Y} {B : Set X} {ε : ℝ}
    (h : ⨆ (z : v.domain) (_ : (z : X) ∈ B),
      ⨅ (x : w.domain) (_ : (x : X) ∈ Metric.ball (z : X) ε),
        edist (v.toFun z) (w.toFun x) < ENNReal.ofReal ε) :
    ∀ B₁ ⊆ B, v.imageOn B₁ ⊆ Metric.thickening ε (w.imageOn (Metric.thickening ε B₁)) := by
  intro B₁ hB₁ y hy
  obtain ⟨z, hzB₁, rfl⟩ := (v.mem_imageOn_iff B₁ y).mp hy
  have hz_lt :
      ⨅ (x : w.domain) (_ : (x : X) ∈ Metric.ball (z : X) ε),
        edist (v.toFun z) (w.toFun x) < ENNReal.ofReal ε :=
    (le_iSup₂ (f := fun (z : v.domain) (_ : (z : X) ∈ B) ↦
      ⨅ (x : w.domain) (_ : (x : X) ∈ Metric.ball (z : X) ε),
        edist (v.toFun z) (w.toFun x)) z (hB₁ hzB₁)).trans_lt h
  rw [iInf_lt_iff] at hz_lt
  obtain ⟨x, hx_lt⟩ := hz_lt
  rw [iInf_lt_iff] at hx_lt
  obtain ⟨hx_ball, hedist⟩ := hx_lt
  refine (Metric.mem_thickening_iff_exists_edist_lt _ _).mpr ⟨w.toFun x, ?_, hedist⟩
  exact (w.mem_imageOn_iff _ _).mpr ⟨x, Metric.ball_subset_thickening hzB₁ ε hx_ball, rfl⟩

private lemma filter_forall_imageOn_iff_iSup_iInf {F : Filter Γ}
    {v_net w_net : Γ → PartialMap X Y} :
    (∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
      {γ : Γ | ∀ B₁ ⊆ B, (v_net γ).imageOn B₁ ⊆
        Metric.thickening ε ((w_net γ).imageOn (Metric.thickening ε B₁))} ∈ F) ↔
    (∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
      {γ : Γ | ⨆ (z : (v_net γ).domain) (_ : (z : X) ∈ B),
        ⨅ (x : (w_net γ).domain) (_ : (x : X) ∈ Metric.ball (z : X) ε),
          edist ((v_net γ).toFun z) ((w_net γ).toFun x) < ENNReal.ofReal ε} ∈ F) := by
  refine ⟨fun h B hB ε hε ↦ ?_, fun h B hB ε hε ↦ ?_⟩
  · refine Filter.mem_of_superset (h B hB (ε / 2) (half_pos hε)) fun _ hγ ↦ ?_
    exact iSup_iInf_lt_of_imageOn_subset_thickening_half hε hγ
  · refine Filter.mem_of_superset (h B hB ε hε) fun _ hγ ↦ ?_
    exact imageOn_subset_thickening_of_iSup_iInf_lt hγ

/-- Upper bornological `I`-convergence of `u_net` to `u` relative to `b` holds if and only if for
every `b`-bounded `B ⊆ X` and every `ε > 0`, the set of indices `γ` for which the `ENNReal`
supremum over `z ∈ (u_net γ).domain ∩ B` of the infimum over `x ∈ u.domain ∩ ball z ε` of
`edist (u.toFun x) ((u_net γ).toFun z)` is strictly below `ENNReal.ofReal ε` belongs to
`I.toFilter`. -/
theorem prop_3_2_upper_iff_iSup_iInf :
    IsUpperIdealLim b I u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ⨆ (z : (u_net γ).domain) (_ : (z : X) ∈ B),
          ⨅ (x : u.domain) (_ : (x : X) ∈ Metric.ball (z : X) ε),
            edist (u.toFun x) ((u_net γ).toFun z) < ENNReal.ofReal ε} ∈ I.toFilter := by
  rw [isUpperIdealLim_iff,
    filter_forall_imageOn_iff_iSup_iInf (v_net := u_net) (w_net := fun _ ↦ u)]
  simp_rw [edist_comm]

/-- Lower bornological `I`-convergence of `u_net` to `u` relative to `b` holds if and only if for
every `b`-bounded `B ⊆ X` and every `ε > 0`, the set of indices `γ` for which the `ENNReal`
supremum over `z ∈ u.domain ∩ B` of the infimum over `x ∈ (u_net γ).domain ∩ ball z ε` of
`edist (u.toFun z) ((u_net γ).toFun x)` is strictly below `ENNReal.ofReal ε` belongs to
`I.toFilter`. -/
theorem prop_3_3_lower_iff_iSup_iInf :
    IsLowerIdealLim b I u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | ⨆ (z : u.domain) (_ : (z : X) ∈ B),
          ⨅ (x : (u_net γ).domain) (_ : (x : X) ∈ Metric.ball (z : X) ε),
            edist (u.toFun z) ((u_net γ).toFun x) < ENNReal.ofReal ε} ∈ I.toFilter := by
  rw [isLowerIdealLim_iff]
  exact filter_forall_imageOn_iff_iSup_iInf (v_net := fun _ ↦ u) (w_net := u_net)

/-! ### Graphical convergence characterization -/

/-- For partial maps `v w : PartialMap X Y`, a subset `B ⊆ X`, and radius `ε : ℝ`, inclusion of
the vertical cylinder slice `v.graph ∩ (B ×ˢ Set.univ)` in `Metric.thickening ε w.graph` (with
respect to the box metric on `X × Y`) is equivalent to
`v.imageOn B₁ ⊆ Metric.thickening ε (w.imageOn (Metric.thickening ε B₁))` for all `B₁ ⊆ B`. -/
theorem graph_inter_prod_univ_subset_thickening_iff (v w : PartialMap X Y) (B : Set X) (ε : ℝ) :
    v.graph ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε w.graph ↔
      ∀ B₁ ⊆ B, v.imageOn B₁ ⊆ Metric.thickening ε (w.imageOn (Metric.thickening ε B₁)) := by
  refine ⟨fun h B₁ hB₁ y hy ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨z, hzB₁, rfl⟩ := (v.mem_imageOn_iff B₁ y).mp hy
    have hp : ((z : X), v.toFun z) ∈ v.graph ∩ (B ×ˢ Set.univ) :=
      ⟨(v.mem_graph_iff _).mpr ⟨z.2, rfl⟩, hB₁ hzB₁, Set.mem_univ _⟩
    obtain ⟨q, hq_gr, hdist⟩ := Metric.mem_thickening_iff.mp (h hp)
    obtain ⟨hqD, hq_eq⟩ := (w.mem_graph_iff q).mp hq_gr
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hq_th : q.1 ∈ Metric.thickening ε B₁ := by
      refine Metric.ball_subset_thickening hzB₁ ε ?_
      rw [Metric.mem_ball, dist_comm]
      exact hdist.1
    refine Metric.mem_thickening_iff.mpr ⟨w.toFun ⟨q.1, hqD⟩, ?_, ?_⟩
    · exact (w.mem_imageOn_iff _ _).mpr ⟨⟨q.1, hqD⟩, hq_th, rfl⟩
    · simpa [hq_eq] using hdist.2
  · obtain ⟨hp_gr, hpB, -⟩ := hp
    obtain ⟨hpD, hp_eq⟩ := (v.mem_graph_iff p).mp hp_gr
    have hy : p.2 ∈ v.imageOn {p.1} :=
      (v.mem_imageOn_iff {p.1} p.2).mpr ⟨⟨p.1, hpD⟩, Set.mem_singleton p.1, hp_eq⟩
    have hy_th := h {p.1} (Set.singleton_subset_iff.mpr hpB) hy
    obtain ⟨y, hy_img, hdist_y⟩ := Metric.mem_thickening_iff.mp hy_th
    obtain ⟨x, hx_th, rfl⟩ := (w.mem_imageOn_iff _ y).mp hy_img
    rw [Metric.thickening_singleton, Metric.mem_ball, dist_comm] at hx_th
    refine Metric.mem_thickening_iff.mpr ⟨((x : X), w.toFun x), ?_, ?_⟩
    · exact (w.mem_graph_iff _).mpr ⟨x.2, rfl⟩
    · rw [Prod.dist_eq]
      exact max_lt hx_th hdist_y

/-- Lower bornological convergence of the graphs `fun γ ↦ (u_net γ).graph` to `u.graph` along
`I.toFilter` relative to the cylinder bornology `@Bornology.induced (X × Y) X b Prod.fst` is
equivalent to lower bornological `I`-convergence of `u_net` to `u` relative to `b`. -/
theorem thm_3_4_graph_lower :
    Bornology.IsLowerFilterLim (@Bornology.induced (X × Y) X b Prod.fst) I.toFilter
      (fun γ ↦ (u_net γ).graph) u.graph ↔ IsLowerIdealLim b I u_net u := by
  rw [Bornology.isLowerFilterLim_induced_fst_iff, isLowerIdealLim_iff]
  refine forall₄_congr fun B _ ε _ ↦ ?_
  simp only [graph_inter_prod_univ_subset_thickening_iff]

/-- Upper bornological convergence of the graphs `fun γ ↦ (u_net γ).graph` to `u.graph` along
`I.toFilter` relative to the cylinder bornology `@Bornology.induced (X × Y) X b Prod.fst` is
equivalent to upper bornological `I`-convergence of `u_net` to `u` relative to `b`. -/
theorem thm_3_4_graph_upper :
    Bornology.IsUpperFilterLim (@Bornology.induced (X × Y) X b Prod.fst) I.toFilter
      (fun γ ↦ (u_net γ).graph) u.graph ↔ IsUpperIdealLim b I u_net u := by
  rw [Bornology.isUpperFilterLim_induced_fst_iff, isUpperIdealLim_iff]
  refine forall₄_congr fun B _ ε _ ↦ ?_
  simp only [graph_inter_prod_univ_subset_thickening_iff]

/-- Two-sided bornological convergence of the graphs `fun γ ↦ (u_net γ).graph` to `u.graph` along
`I.toFilter` relative to the cylinder bornology `@Bornology.induced (X × Y) X b Prod.fst` is
equivalent to two-sided bornological `I`-convergence of `u_net` to `u` relative to `b`. -/
theorem thm_3_4_graph :
    Bornology.IsFilterLim (@Bornology.induced (X × Y) X b Prod.fst) I.toFilter
      (fun γ ↦ (u_net γ).graph) u.graph ↔ IsIdealLim b I u_net u := by
  rw [Bornology.isFilterLim_iff, isIdealLim_iff, thm_3_4_graph_lower, thm_3_4_graph_upper]

end Characterizations

section NetGraphLim

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {b : Bornology X}
  {Γ : Type*} [Preorder Γ] {u_net : Γ → PartialMap X Y} {u : PartialMap X Y}

/-- Two-sided net bornological convergence `IsLim b u_net u` holds if and only if for every
`b`-bounded `B ⊆ X` and every `ε > 0`, eventually along `Filter.atTop` both vertical-cylinder
graph inclusions `u.graph ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε (u_net γ).graph` and
`(u_net γ).graph ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε u.graph` hold under the box metric. -/
theorem isLim_iff_graph_eventually_atTop :
    IsLim b u_net u ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ γ in Filter.atTop,
          u.graph ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε (u_net γ).graph ∧
          (u_net γ).graph ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε u.graph := by
  rw [isLim_iff, ← thm_3_4_graph, Bornology.isFilterLim_induced_fst_iff,
    Order.Ideal.toFilter_cofinal]
  change (∀ B, _ → ∀ ε, 0 < ε → ∀ᶠ γ in Filter.atTop, _) ∧
      (∀ B, _ → ∀ ε, 0 < ε → ∀ᶠ γ in Filter.atTop, _) ↔ _
  simp only [← forall_and, ← Filter.eventually_and]

end NetGraphLim

section Benchmarks

/-- Domain projection witness: the domains of `unitIntervalShiftSeq` bornologically converge to
`unitIntervalId.domain` along `Order.Ideal.evenExtensionIdeal.toFilter` relative to the metric
bornology on `ℝ`. -/
theorem isFilterLim_domain_unitIntervalShiftSeq_evenExtension :
    Bornology.IsFilterLim (inferInstance : Bornology ℝ) Order.Ideal.evenExtensionIdeal.toFilter
      (fun n ↦ (unitIntervalShiftSeq n).domain) unitIntervalId.domain :=
  prop_3_1 isIdealLim_unitIntervalShiftSeq_evenExtension

/-- Graphical convergence witness: the graphs of `unitIntervalShiftSeq` bornologically converge to
`unitIntervalId.graph` along `Order.Ideal.evenExtensionIdeal.toFilter` relative to the cylinder
bornology `@Bornology.induced (ℝ × ℝ) ℝ inferInstance Prod.fst`. -/
theorem isFilterLim_graph_unitIntervalShiftSeq_evenExtension :
    Bornology.IsFilterLim
      (@Bornology.induced (ℝ × ℝ) ℝ (inferInstance : Bornology ℝ) Prod.fst)
      Order.Ideal.evenExtensionIdeal.toFilter
      (fun n ↦ (unitIntervalShiftSeq n).graph) unitIntervalId.graph :=
  thm_3_4_graph.mpr isIdealLim_unitIntervalShiftSeq_evenExtension

/-- Upper `ENNReal` `⨆`–`⨅` witness for `unitIntervalShiftSeq` converging to `unitIntervalId`
along `Order.Ideal.evenExtensionIdeal.toFilter`. -/
theorem iSup_iInf_upper_unitIntervalShiftSeq_evenExtension :
    ∀ B : Set ℝ, Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
      {n : ℕ | ⨆ (z : (unitIntervalShiftSeq n).domain) (_ : (z : ℝ) ∈ B),
        ⨅ (x : unitIntervalId.domain) (_ : (x : ℝ) ∈ Metric.ball (z : ℝ) ε),
          edist (unitIntervalId.toFun x) ((unitIntervalShiftSeq n).toFun z) <
            ENNReal.ofReal ε} ∈ Order.Ideal.evenExtensionIdeal.toFilter :=
  prop_3_2_upper_iff_iSup_iInf.mp isIdealLim_unitIntervalShiftSeq_evenExtension.isUpperIdealLim

/-- Lower `ENNReal` `⨆`–`⨅` witness for `unitIntervalShiftSeq` converging to `unitIntervalId`
along `Order.Ideal.evenExtensionIdeal.toFilter`. -/
theorem iSup_iInf_lower_unitIntervalShiftSeq_evenExtension :
    ∀ B : Set ℝ, Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
      {n : ℕ | ⨆ (z : unitIntervalId.domain) (_ : (z : ℝ) ∈ B),
        ⨅ (x : (unitIntervalShiftSeq n).domain) (_ : (x : ℝ) ∈ Metric.ball (z : ℝ) ε),
          edist (unitIntervalId.toFun z) ((unitIntervalShiftSeq n).toFun x) <
            ENNReal.ofReal ε} ∈ Order.Ideal.evenExtensionIdeal.toFilter :=
  prop_3_3_lower_iff_iSup_iInf.mp isIdealLim_unitIntervalShiftSeq_evenExtension.isLowerIdealLim

/-- Negative graphical witness: the constant sequence `fun _ : ℕ ↦ zeroConst.graph` does not
bornologically converge to `unitIntervalId.graph` along `(Order.Ideal.cofinal ℕ).toFilter`
relative to `@Bornology.induced (ℝ × ℝ) ℝ inferInstance Prod.fst`. -/
theorem not_isFilterLim_graph_const_zeroConst_unitIntervalId :
    ¬ Bornology.IsFilterLim
        (@Bornology.induced (ℝ × ℝ) ℝ (inferInstance : Bornology ℝ) Prod.fst)
        (Order.Ideal.cofinal ℕ).toFilter
        (fun _ : ℕ ↦ zeroConst.graph) unitIntervalId.graph := by
  rw [thm_3_4_graph, ← isLim_iff]
  exact not_isLim_const_zeroConst_unitIntervalId

end Benchmarks

end Papers.arxiv_1611_05166.PartialMap
