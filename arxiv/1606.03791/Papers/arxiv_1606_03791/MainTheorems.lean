module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Wenxia Li, Fan Lü, Martijn de
   Vries, "Univoque bases and Hausdorff dimensions", arXiv:1606.03791,
   https://arxiv.org/abs/1606.03791. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_03791.CascadeDimension
public import Papers.arxiv_1606_03791.DimensionLower
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Perfect
import Mathlib.Tactic.TFAE

/-!
# Main Hausdorff-Dimension Characterizations of Univoque Bases (`arXiv:1606.03791`)

Completes the formalization of Kong, Li, Lü, and de Vries (`arXiv:1606.03791`, revised 2017-04-02)
by establishing the two three-way Hausdorff-dimension characterizations of `univoqueBases M` and
`closure (univoqueBases M)`, the absence of isolated points in `univoqueBases M` and
`closure (univoqueBases M)`, the projection-base replacements replacing `piBase ((M : ℝ) + 1)` by
`piBase ρ`, Sidorov's local Hausdorff-dimension question for `twoExpansionsBases M` above the
Komornik–Loreti constant, and intended-domain non-vacuity witnesses. Every declaration is proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1606_03791.theorem11_ii_iff_iii`,
  `Papers.arxiv_1606_03791.theorem11_univoqueBases_tfae`: Theorem 1.1 three-way equivalence
  characterizing `q ∈ univoqueBases M` for `q ∈ (1, M + 1]`.
* `Papers.arxiv_1606_03791.theorem12_i_iff_ii`,
  `Papers.arxiv_1606_03791.theorem12_i_iff_iii`,
  `Papers.arxiv_1606_03791.theorem12_ii_iff_iii`,
  `Papers.arxiv_1606_03791.theorem12_closure_univoqueBases_tfae`: Theorem 1.2 three-way
  equivalence characterizing `q ∈ closure (univoqueBases M) \ (⋃ {q_0^*} ∪ {q'(M)})` for
  `q ∈ (1, M + 1]`.
* `Papers.arxiv_1606_03791.preperfect_univoqueBases`,
  `Papers.arxiv_1606_03791.perfect_closure_univoqueBases`: absence of isolated points in
  `univoqueBases M` and perfection of `closure (univoqueBases M)`.
* `Papers.arxiv_1606_03791.theorem11_univoqueBases_forall_piBase_rho_iff`,
  `Papers.arxiv_1606_03791.theorem11_univoqueBases_piBase_rho_iff`,
  `Papers.arxiv_1606_03791.theorem12_closure_univoqueBases_piBase_rho_iff`: replacement of
  `piBase ((M : ℝ) + 1)` by `piBase ρ` for `r ≤ ρ ≤ M + 1` and `q ≤ ρ ≤ M + 1`.
* `Papers.arxiv_1606_03791.corollary13_dimH_twoExpansionsBases_pos`: Corollary 1.3 showing
  `0 < dimH (twoExpansionsBases M ∩ (komornikLoretiConst M, komornikLoretiConst M + δ))` for
  every `δ > 0`.
* `Papers.arxiv_1606_03791.exists_isComponentBlock`,
  `Papers.arxiv_1606_03791.exists_interior_theorem11_witness`,
  `Papers.arxiv_1606_03791.exists_interior_theorem12_witness`: intended-domain non-vacuity
  witnesses for all `M ≥ 1`.

## Source correspondence

* `main.tex`: Theorem 1.1 (`\label{th:11}`, lines 201–213), Theorem 1.2 (`\label{th:12}`,
  lines 215–226, proof lines 797–821), isolated-points remark (line 228), `π_ρ` projection remark
  (line 230), and Corollary 1.3 (`\label{cor:13}`, lines 233–235).
-/

public section

namespace Papers.arxiv_1606_03791

open Filter Topology PaperLib.Real.BetaExpansion

section Theorem11

/-- For `0 < M` and `q ∈ (1, M + 1]`, positive Hausdorff dimension of the projected code-set
difference `π_{M+1}(U'_r \ U'_q)` for all `r ∈ (q, M + 1]` is equivalent to positive Hausdorff
dimension of `univoqueBases M ∩ (q, r)` for all `r ∈ (q, M + 1]`. -/
theorem theorem11_ii_iff_iii {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    (∀ r ∈ Set.Ioc q ((M : ℝ) + 1),
        0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M r \ univoqueCodeSet M q))) ↔
      ∀ r ∈ Set.Ioc q ((M : ℝ) + 1),
        0 < dimH (univoqueBases M ∩ Set.Ioo q r) :=
  (theorem11_i_iff_ii hM hq).symm.trans (theorem11_i_iff_iii hM hq)

/-- For `0 < M` and `q ∈ (1, M + 1]`, the following are equivalent:
`q ∈ univoqueBases M`; `0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M r \
univoqueCodeSet M q))` for every `r ∈ (q, M + 1]`; and
`0 < dimH (univoqueBases M ∩ (q, r))` for every `r ∈ (q, M + 1]`. -/
theorem theorem11_univoqueBases_tfae {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    List.TFAE
      [q ∈ univoqueBases M,
       ∀ r ∈ Set.Ioc q ((M : ℝ) + 1),
         0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M r \ univoqueCodeSet M q)),
       ∀ r ∈ Set.Ioc q ((M : ℝ) + 1),
         0 < dimH (univoqueBases M ∩ Set.Ioo q r)] := by
  tfae_have 1 ↔ 2 := theorem11_i_iff_ii hM hq
  tfae_have 1 ↔ 3 := theorem11_i_iff_iii hM hq
  tfae_finish

end Theorem11

section Theorem12

private lemma mem_Ioc_or_exists_mem_Ioc_of_notMem_closure_diff {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1))
    (hq_not : q ∉ closure (univoqueBases M) \
      ((⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
          {univoqueComponentRight M t}) ∪ {komornikLoretiConst M})) :
    q ∈ Set.Ioc (1 : ℝ) (komornikLoretiConst M) ∨
      ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧
        q ∈ Set.Ioc (univoqueComponentLeft M t) (univoqueComponentRight M t) := by
  by_cases hq_cl : q ∈ closure (univoqueBases M)
  · have hq_end : q ∈ (⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
        {univoqueComponentRight M t}) ∪ {komornikLoretiConst M} := by
      by_contra hnot_end
      exact hq_not ⟨hq_cl, hnot_end⟩
    rcases hq_end with hright | hkl
    · obtain ⟨t, ht, hqt⟩ := Set.mem_iUnion₂.mp hright
      rw [Set.mem_singleton_iff.mp hqt]
      exact Or.inr ⟨t, ht,
        ⟨univoqueComponentLeft_lt_univoqueComponentRight hM ht.isAdmissibleBlock, le_rfl⟩⟩
    · rw [Set.mem_singleton_iff.mp hkl]
      exact Or.inl ⟨one_lt_komornikLoretiConst hM, le_rfl⟩
  · have hq_comp : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1) \ closure (univoqueBases M) := ⟨hq, hq_cl⟩
    rw [complement_closure_univoqueBases hM] at hq_comp
    rcases hq_comp with hkl | hcomp
    · exact Or.inl ⟨hkl.1, hkl.2.le⟩
    · obtain ⟨t, ht, hqt⟩ := Set.mem_iUnion₂.mp hcomp
      exact Or.inr ⟨t, ht, ⟨hqt.1, hqt.2.le⟩⟩

private lemma add_one_mem_closure_diff_endpoints {M : ℕ} (hM : 0 < M) :
    (M : ℝ) + 1 ∈ closure (univoqueBases M) \
      ((⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
          {univoqueComponentRight M t}) ∪ {komornikLoretiConst M}) := by
  refine ⟨subset_closure (add_one_mem_univoqueBases hM), ?_⟩
  rintro (hright | hkl)
  · obtain ⟨t, ht, hqt⟩ := Set.mem_iUnion₂.mp hright
    exact (univoqueComponentRight_lt_add_one hM ht.isAdmissibleBlock).ne'
      (Set.mem_singleton_iff.mp hqt)
  · exact (komornikLoretiConst_lt_add_one hM).ne' (Set.mem_singleton_iff.mp hkl)

private lemma exists_componentRight_mem_Ioo_of_mem_closure_diff {M : ℕ} (hM : 0 < M) {q p : ℝ}
    (hq_mem : q ∈ closure (univoqueBases M) \
      ((⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
          {univoqueComponentRight M t}) ∪ {komornikLoretiConst M}))
    (hpq : p < q) :
    ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧
      univoqueComponentRight M t ∈ Set.Ioo p q := by
  have hq_sb : IsShiftBoundedBase M q := (mem_closure_univoqueBases_iff hM).mp hq_mem.1
  have hq_kl : q ≠ komornikLoretiConst M := fun heq ↦
    hq_mem.2 (Or.inr (Set.mem_singleton_iff.mpr heq))
  have hq_right :
      ∀ t : List (Fin (M + 1)), IsComponentBlock t → q ≠ univoqueComponentRight M t :=
    fun t ht heq ↦ hq_mem.2 (Or.inl (Set.mem_biUnion ht heq))
  exact exists_univoqueComponentRight_mem_Ioo_of_isShiftBoundedBase hM hq_sb hq_kl hq_right hpq

/-- For `0 < M` and `q ∈ (1, M + 1]`, `q` belongs to `closure (univoqueBases M)` outside
`komornikLoretiConst M` and all component right endpoints `univoqueComponentRight M t` if and
only if `0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M q \ univoqueCodeSet M p))` for
every `p ∈ (1, q)`. -/
theorem theorem12_i_iff_ii {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    q ∈ closure (univoqueBases M) \
        ((⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
            {univoqueComponentRight M t}) ∪ {komornikLoretiConst M}) ↔
      ∀ p ∈ Set.Ioo (1 : ℝ) q,
        0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M q \ univoqueCodeSet M p)) := by
  constructor
  · intro hq_mem p hp
    obtain ⟨t, ht, hpt, htq⟩ :=
      exists_componentRight_mem_Ioo_of_mem_closure_diff hM hq_mem hp.2
    have hsub : univoqueCodeSet M q \ univoqueCodeSet M (univoqueComponentRight M t) ⊆
        univoqueCodeSet M q \ univoqueCodeSet M p :=
      Set.sdiff_subset_sdiff_right (univoqueCodeSet_mono hM hp.1 hpt.le (htq.le.trans hq.2))
    exact lt_of_lt_of_le (lemma33_dimH_pos hM ht.isAdmissibleBlock htq hq.2)
      (dimH_mono (Set.image_mono hsub))
  · intro hp_pos
    by_contra hq_not
    rcases mem_Ioc_or_exists_mem_Ioc_of_notMem_closure_diff hM hq hq_not with
        hkl | ⟨t, ht, hqt⟩
    · let p := (1 + q) / 2
      have hp1 : 1 < p := by dsimp only [p]; linarith [hkl.1]
      have hpq : p < q := by dsimp only [p]; linarith [hkl.1]
      have hpos := hp_pos p ⟨hp1, hpq⟩
      have hsub : univoqueCodeSet M q \ univoqueCodeSet M p ⊆
          univoqueCodeSet M (komornikLoretiConst M) :=
        Set.sdiff_subset.trans
          (univoqueCodeSet_mono hM hkl.1 hkl.2 (komornikLoretiConst_lt_add_one hM).le)
      have hzero : dimH (piBase ((M : ℝ) + 1) ''
          (univoqueCodeSet M q \ univoqueCodeSet M p)) ≤ 0 :=
        (dimH_mono (Set.image_mono hsub)).trans_eq
          (dimH_piBase_univoqueCodeSet_komornikLoretiConst hM)
      exact not_lt_of_ge hzero hpos
    · let p := univoqueComponentLeft M t
      have hp1 : 1 < p :=
        (one_lt_komornikLoretiConst hM).trans ht.komornikLoretiConst_lt_left
      have hpos := hp_pos p ⟨hp1, hqt.1⟩
      have hq0r_M : univoqueComponentRight M t ≤ (M : ℝ) + 1 :=
        (univoqueComponentRight_lt_add_one hM ht.isAdmissibleBlock).le
      have hsub : univoqueCodeSet M q \ univoqueCodeSet M p ⊆
          univoqueCodeSet M (univoqueComponentRight M t) \
            univoqueCodeSet M (univoqueComponentLeft M t) :=
        fun x hx ↦ ⟨univoqueCodeSet_mono hM hq.1 hqt.2 hq0r_M hx.1, hx.2⟩
      have hzero : dimH (piBase ((M : ℝ) + 1) ''
          (univoqueCodeSet M q \ univoqueCodeSet M p)) ≤ 0 :=
        (dimH_mono (Set.image_mono hsub)).trans_eq (lemma34_dimH_component_diff_eq_zero hM ht)
      exact not_lt_of_ge hzero hpos

/-- For `0 < M` and `q ∈ (1, M + 1]`, `q` belongs to `closure (univoqueBases M)` outside
`komornikLoretiConst M` and all component right endpoints `univoqueComponentRight M t` if and
only if `0 < dimH (univoqueBases M ∩ (p, q))` for every `p ∈ (1, q)`. -/
theorem theorem12_i_iff_iii {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    q ∈ closure (univoqueBases M) \
        ((⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
            {univoqueComponentRight M t}) ∪ {komornikLoretiConst M}) ↔
      ∀ p ∈ Set.Ioo (1 : ℝ) q,
        0 < dimH (univoqueBases M ∩ Set.Ioo p q) := by
  constructor
  · intro hq_mem p hp
    obtain ⟨t, ht, hpt, htq⟩ :=
      exists_componentRight_mem_Ioo_of_mem_closure_diff hM hq_mem hp.2
    exact lt_of_lt_of_le
      (lemma37_dimH_univoqueBases_component_pos hM ht.isAdmissibleBlock htq hq.2)
      (dimH_mono fun x hx ↦ ⟨hx.1, hpt.trans hx.2.1, hx.2.2⟩)
  · intro hp_pos
    have hdisj : ∀ p ∈ Set.Ioo (1 : ℝ) q,
        (∀ x ∈ univoqueBases M, x ∉ Set.Ioo p q) → False := fun p hp hno ↦ by
      have hempty : univoqueBases M ∩ Set.Ioo p q = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hno x hx.1 hx.2
      have h0 := hp_pos p hp
      rw [hempty, dimH_empty] at h0
      exact lt_irrefl 0 h0
    by_contra hq_not
    rcases mem_Ioc_or_exists_mem_Ioc_of_notMem_closure_diff hM hq hq_not with
        hkl | ⟨t, ht, hqt⟩
    · let p := (1 + q) / 2
      have hp1 : 1 < p := by dsimp only [p]; linarith [hkl.1]
      have hpq : p < q := by dsimp only [p]; linarith [hkl.1]
      exact hdisj p ⟨hp1, hpq⟩ fun x hx_u hx_Ioo ↦
        not_lt_of_ge (komornikLoretiConst_le_of_mem_univoqueBases hM hx_u)
          (hx_Ioo.2.trans_le hkl.2)
    · let p := univoqueComponentLeft M t
      have hp1 : 1 < p :=
        (one_lt_komornikLoretiConst hM).trans ht.komornikLoretiConst_lt_left
      exact hdisj p ⟨hp1, hqt.1⟩ fun x hx_u hx_Ioo ↦
        not_isShiftBoundedBase_of_mem_Ioo_component hM ht.isAdmissibleBlock
          ⟨hx_Ioo.1, hx_Ioo.2.trans_le hqt.2⟩
          (mem_univoqueBases_subset_isShiftBoundedBase hM hx_u)

/-- For `0 < M` and `q ∈ (1, M + 1]`, positive Hausdorff dimension of
`piBase ((M : ℝ) + 1) '' (univoqueCodeSet M q \ univoqueCodeSet M p)` for all `p ∈ (1, q)` is
equivalent to positive Hausdorff dimension of `univoqueBases M ∩ (p, q)` for all `p ∈ (1, q)`. -/
theorem theorem12_ii_iff_iii {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    (∀ p ∈ Set.Ioo (1 : ℝ) q,
        0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M q \ univoqueCodeSet M p))) ↔
      ∀ p ∈ Set.Ioo (1 : ℝ) q,
        0 < dimH (univoqueBases M ∩ Set.Ioo p q) :=
  (theorem12_i_iff_ii hM hq).symm.trans (theorem12_i_iff_iii hM hq)

/-- For `0 < M` and `q ∈ (1, M + 1]`, the following are equivalent:
`q ∈ closure (univoqueBases M) \ (⋃ {univoqueComponentRight M t} ∪ {komornikLoretiConst M})`;
`0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M q \ univoqueCodeSet M p))` for every
`p ∈ (1, q)`; and `0 < dimH (univoqueBases M ∩ (p, q))` for every `p ∈ (1, q)`. -/
theorem theorem12_closure_univoqueBases_tfae {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    List.TFAE
      [q ∈ closure (univoqueBases M) \
          ((⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
              {univoqueComponentRight M t}) ∪ {komornikLoretiConst M}),
       ∀ p ∈ Set.Ioo (1 : ℝ) q,
         0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M q \ univoqueCodeSet M p)),
       ∀ p ∈ Set.Ioo (1 : ℝ) q,
         0 < dimH (univoqueBases M ∩ Set.Ioo p q)] := by
  tfae_have 1 ↔ 2 := theorem12_i_iff_ii hM hq
  tfae_have 1 ↔ 3 := theorem12_i_iff_iii hM hq
  tfae_finish

end Theorem12

section RemarksAndCorollary

/-- For every `0 < M`, the set `univoqueBases M` has no isolated points (`Preperfect`). -/
theorem preperfect_univoqueBases {M : ℕ} (hM : 0 < M) : Preperfect (univoqueBases M) := by
  rw [preperfect_iff_nhds]
  intro q hq U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hq_Ioc : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1) := univoqueBases_subset_Ioc M hq
  rcases eq_or_lt_of_le hq_Ioc.2 with rfl | hq_lt
  · let p := max ((1 + ((M : ℝ) + 1)) / 2) (((M : ℝ) + 1) - ε)
    have hp1 : 1 < p := lt_of_lt_of_le (by linarith [hq_Ioc.1]) (le_max_left _ _)
    have hpM : p < (M : ℝ) + 1 := max_lt (by linarith [hq_Ioc.1]) (by linarith)
    have hpos : 0 < dimH (univoqueBases M ∩ Set.Ioo p ((M : ℝ) + 1)) :=
      (theorem12_i_iff_iii hM hq_Ioc).mp (add_one_mem_closure_diff_endpoints hM) p ⟨hp1, hpM⟩
    have hne : (univoqueBases M ∩ Set.Ioo p ((M : ℝ) + 1)).Nonempty := by
      refine Set.nonempty_iff_ne_empty.mpr fun hempty ↦ ?_
      rw [hempty, dimH_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨y, hy_u, hy_gt, hy_lt⟩ := hne
    have hy_eps : (M : ℝ) + 1 - ε < y := (le_max_right _ _).trans_lt hy_gt
    have hy_ball : y ∈ Metric.ball ((M : ℝ) + 1) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    exact ⟨y, ⟨hball hy_ball, hy_u⟩, hy_lt.ne⟩
  · let r := min (q + ε) ((M : ℝ) + 1)
    have hqr : q < r := lt_min (by linarith) hq_lt
    have hrM : r ≤ (M : ℝ) + 1 := min_le_right _ _
    have hpos : 0 < dimH (univoqueBases M ∩ Set.Ioo q r) :=
      (theorem11_i_iff_iii hM hq_Ioc).mp hq r ⟨hqr, hrM⟩
    have hne : (univoqueBases M ∩ Set.Ioo q r).Nonempty := by
      refine Set.nonempty_iff_ne_empty.mpr fun hempty ↦ ?_
      rw [hempty, dimH_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨y, hy_u, hy_gt, hy_lt⟩ := hne
    have hy_eps : y < q + ε := hy_lt.trans_le (min_le_left _ _)
    have hy_ball : y ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    exact ⟨y, ⟨hball hy_ball, hy_u⟩, hy_gt.ne'⟩

/-- For every `0 < M`, `closure (univoqueBases M)` is a perfect set (closed and without isolated
points). -/
theorem perfect_closure_univoqueBases {M : ℕ} (hM : 0 < M) :
    Perfect (closure (univoqueBases M)) :=
  (preperfect_univoqueBases hM).perfect_closure

/-- Uniform `π_ρ` projection characterization of `univoqueBases M`: for `0 < M` and
`q ∈ (1, M + 1]`, `q ∈ univoqueBases M` if and only if
`0 < dimH (piBase ρ '' (univoqueCodeSet M r \ univoqueCodeSet M q))` for every `r ∈ (q, M + 1]`
and every `ρ ∈ [r, M + 1]`. -/
theorem theorem11_univoqueBases_forall_piBase_rho_iff {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    q ∈ univoqueBases M ↔
      ∀ r ∈ Set.Ioc q ((M : ℝ) + 1), ∀ ρ ∈ Set.Icc r ((M : ℝ) + 1),
        0 < dimH (piBase ρ '' (univoqueCodeSet M r \ univoqueCodeSet M q)) := by
  constructor
  · intro hq_ub r hr ρ hρ
    let s := (q + r) / 2
    have hqs : q < s := by dsimp only [s]; linarith [hr.1]
    have hsr : s < r := by dsimp only [s]; linarith [hr.1]
    have hs1 : 1 < s := hq.1.trans hqs
    have hsM : s ≤ (M : ℝ) + 1 := hsr.le.trans hr.2
    have hpos_s :
        0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M s \ univoqueCodeSet M q)) :=
      (theorem11_i_iff_ii hM hq).mp hq_ub s ⟨hqs, hsM⟩
    have hle_rho :
        dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M s \ univoqueCodeSet M q)) ≤
          dimH (piBase ρ '' (univoqueCodeSet M s \ univoqueCodeSet M q)) :=
      dimH_piBase_add_one_le_of_subset_univoqueCodeSet hM hs1 (hsr.trans_le hρ.1) hρ.2
        Set.sdiff_subset
    have hsub : univoqueCodeSet M s \ univoqueCodeSet M q ⊆
        univoqueCodeSet M r \ univoqueCodeSet M q :=
      fun x hx ↦ ⟨univoqueCodeSet_mono hM hs1 hsr.le hr.2 hx.1, hx.2⟩
    exact lt_of_lt_of_le hpos_s (hle_rho.trans (dimH_mono (Set.image_mono hsub)))
  · intro hall
    exact (theorem11_i_iff_ii hM hq).mpr fun r hr ↦ hall r hr ((M : ℝ) + 1) ⟨hr.2, le_rfl⟩

/-- Choice-wise `π_{ρ(r)}` projection characterization of `univoqueBases M`: for `0 < M`,
`q ∈ (1, M + 1]`, and any projection-base family `ρ : ℝ → ℝ` with `ρ r ∈ [r, M + 1]` for every
`r ∈ (q, M + 1]`, `q ∈ univoqueBases M` if and only if
`0 < dimH (piBase (ρ r) '' (univoqueCodeSet M r \ univoqueCodeSet M q))` for every
`r ∈ (q, M + 1]`. -/
theorem theorem11_univoqueBases_piBase_rho_iff {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) {ρ : ℝ → ℝ}
    (hρ : ∀ r ∈ Set.Ioc q ((M : ℝ) + 1), ρ r ∈ Set.Icc r ((M : ℝ) + 1)) :
    q ∈ univoqueBases M ↔
      ∀ r ∈ Set.Ioc q ((M : ℝ) + 1),
        0 < dimH (piBase (ρ r) '' (univoqueCodeSet M r \ univoqueCodeSet M q)) := by
  constructor
  · intro hq_ub r hr
    exact (theorem11_univoqueBases_forall_piBase_rho_iff hM hq).mp hq_ub r hr (ρ r) (hρ r hr)
  · intro hpos
    by_contra hq_not
    have hnot_all := mt (theorem11_i_iff_ii hM hq).mpr hq_not
    push Not at hnot_all
    obtain ⟨r₀, hr₀, hle₀⟩ := hnot_all
    let r := (q + r₀) / 2
    have hqr : q < r := by dsimp only [r]; linarith [hr₀.1]
    have hrr₀ : r < r₀ := by dsimp only [r]; linarith [hr₀.1]
    have hr1 : 1 < r := hq.1.trans hqr
    have hrM_lt : r < (M : ℝ) + 1 := hrr₀.trans_le hr₀.2
    have hr_mem : r ∈ Set.Ioc q ((M : ℝ) + 1) := ⟨hqr, hrM_lt.le⟩
    have hsub : univoqueCodeSet M r \ univoqueCodeSet M q ⊆
        univoqueCodeSet M r₀ \ univoqueCodeSet M q :=
      fun x hx ↦ ⟨univoqueCodeSet_mono hM hr1 hrr₀.le hr₀.2 hx.1, hx.2⟩
    have hzero_M1 :
        dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M r \ univoqueCodeSet M q)) = 0 :=
      nonpos_iff_eq_zero.mp ((dimH_mono (Set.image_mono hsub)).trans hle₀)
    have hρ1 : 1 < ρ r := hr1.trans_le (hρ r hr_mem).1
    have hle_rho := dimH_piBase_le_of_subset_univoqueCodeSet hM hr1 hrM_lt hρ1
      (Set.sdiff_subset : univoqueCodeSet M r \ univoqueCodeSet M q ⊆ univoqueCodeSet M r)
    rw [hzero_M1, mul_zero] at hle_rho
    exact not_lt_of_ge hle_rho (hpos r hr_mem)

/-- General `π_ρ` projection characterization of `closure (univoqueBases M)` outside component
right endpoints and `komornikLoretiConst M`: for `0 < M`, `q ∈ (1, M + 1]`, and any projection
base `ρ ∈ [q, M + 1]`, `q` lies in
`closure (univoqueBases M) \ (⋃ {univoqueComponentRight M t} ∪ {komornikLoretiConst M})` if and
only if `0 < dimH (piBase ρ '' (univoqueCodeSet M q \ univoqueCodeSet M p))` for every
`p ∈ (1, q)`. -/
theorem theorem12_closure_univoqueBases_piBase_rho_iff {M : ℕ} (hM : 0 < M) {q ρ : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) (hρ : ρ ∈ Set.Icc q ((M : ℝ) + 1)) :
    q ∈ closure (univoqueBases M) \
        ((⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
            {univoqueComponentRight M t}) ∪ {komornikLoretiConst M}) ↔
      ∀ p ∈ Set.Ioo (1 : ℝ) q,
        0 < dimH (piBase ρ '' (univoqueCodeSet M q \ univoqueCodeSet M p)) := by
  constructor
  · intro hq_mem p hp
    obtain ⟨t, ht, hpt, htq⟩ :=
      exists_componentRight_mem_Ioo_of_mem_closure_diff hM hq_mem hp.2
    let s := (univoqueComponentRight M t + q) / 2
    have hts : univoqueComponentRight M t < s := by dsimp only [s]; linarith
    have hsq : s < q := by dsimp only [s]; linarith
    have hs1 : 1 < s := (hp.1.trans hpt).trans hts
    have hpos_s :
        0 < dimH (piBase ((M : ℝ) + 1) ''
          (univoqueCodeSet M s \ univoqueCodeSet M (univoqueComponentRight M t))) :=
      lemma33_dimH_pos hM ht.isAdmissibleBlock hts (hsq.le.trans hq.2)
    have hle_rho :
        dimH (piBase ((M : ℝ) + 1) ''
            (univoqueCodeSet M s \ univoqueCodeSet M (univoqueComponentRight M t))) ≤
          dimH (piBase ρ ''
            (univoqueCodeSet M s \ univoqueCodeSet M (univoqueComponentRight M t))) :=
      dimH_piBase_add_one_le_of_subset_univoqueCodeSet hM hs1 (hsq.trans_le hρ.1) hρ.2
        Set.sdiff_subset
    have hsub :
        univoqueCodeSet M s \ univoqueCodeSet M (univoqueComponentRight M t) ⊆
          univoqueCodeSet M q \ univoqueCodeSet M p :=
      Set.sdiff_subset_sdiff (univoqueCodeSet_mono hM hs1 hsq.le hq.2)
        (univoqueCodeSet_mono hM hp.1 hpt.le (htq.le.trans hq.2))
    exact lt_of_lt_of_le hpos_s (hle_rho.trans (dimH_mono (Set.image_mono hsub)))
  · intro hpos
    by_contra hq_not
    have hq_ne_top : q ≠ (M : ℝ) + 1 := fun heq ↦
      hq_not (heq ▸ add_one_mem_closure_diff_endpoints hM)
    have hq_lt : q < (M : ℝ) + 1 := lt_of_le_of_ne hq.2 hq_ne_top
    have hnot_all := mt (theorem12_i_iff_ii hM hq).mpr hq_not
    push Not at hnot_all
    obtain ⟨p, hp, hle_p⟩ := hnot_all
    have hzero_M1 :
        dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M q \ univoqueCodeSet M p)) = 0 :=
      nonpos_iff_eq_zero.mp hle_p
    have hρ1 : 1 < ρ := hq.1.trans_le hρ.1
    have hle_rho := dimH_piBase_le_of_subset_univoqueCodeSet hM hq.1 hq_lt hρ1
      (Set.sdiff_subset : univoqueCodeSet M q \ univoqueCodeSet M p ⊆ univoqueCodeSet M q)
    rw [hzero_M1, mul_zero] at hle_rho
    exact not_lt_of_ge hle_rho (hpos p hp)

/-- For every `0 < M` and every `δ > 0`, the set of two-expansions bases `twoExpansionsBases M`
in `(komornikLoretiConst M, komornikLoretiConst M + δ)` has strictly positive Hausdorff
dimension. -/
theorem corollary13_dimH_twoExpansionsBases_pos {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    0 < dimH (twoExpansionsBases M ∩
      Set.Ioo (komornikLoretiConst M) (komornikLoretiConst M + δ)) := by
  have hkl_mem : komornikLoretiConst M ∈ univoqueBases M := komornikLoretiConst_mem_univoqueBases hM
  have hkl_Ioc : komornikLoretiConst M ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1) :=
    univoqueBases_subset_Ioc M hkl_mem
  have hkl_lt : komornikLoretiConst M < (M : ℝ) + 1 := komornikLoretiConst_lt_add_one hM
  let r := min (komornikLoretiConst M + δ) ((M : ℝ) + 1)
  have hkl_r : komornikLoretiConst M < r := lt_min (by linarith) hkl_lt
  have hr_le : r ≤ (M : ℝ) + 1 := min_le_right _ _
  have hpos : 0 < dimH (univoqueBases M ∩ Set.Ioo (komornikLoretiConst M) r) :=
    (theorem11_i_iff_iii hM hkl_Ioc).mp hkl_mem r ⟨hkl_r, hr_le⟩
  refine lt_of_lt_of_le hpos (dimH_mono fun q hq ↦ ?_)
  exact ⟨univoqueBases_subset_twoExpansionsBases hM hq.1, hq.2.1,
    hq.2.2.trans_le (min_le_left _ _)⟩

end RemarksAndCorollary

section NonVacuityWitnesses

/-- For every `M ≥ 1`, there exists at least one connected component block `t` generating a
component `(univoqueComponentLeft M t, univoqueComponentRight M t)` of
`(komornikLoretiConst M, M + 1) \ closure (univoqueBases M)`. -/
theorem exists_isComponentBlock {M : ℕ} (hM : 0 < M) :
    ∃ t : List (Fin (M + 1)), IsComponentBlock t := by
  obtain ⟨t, ht, -⟩ := exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases hM
    (komornikLoretiConst_mem_univoqueBases hM) (komornikLoretiConst_lt_add_one hM)
    (komornikLoretiConst_lt_add_one hM)
  exact ⟨t, ht⟩

/-- Intended-domain interior witness for the first main characterization: for every `M ≥ 1`,
`komornikLoretiConst M` lies strictly inside `(1, M + 1)` and belongs to `univoqueBases M`. -/
theorem exists_interior_theorem11_witness {M : ℕ} (hM : 0 < M) :
    ∃ q ∈ Set.Ioo (1 : ℝ) ((M : ℝ) + 1), q ∈ univoqueBases M :=
  ⟨komornikLoretiConst M,
    ⟨one_lt_komornikLoretiConst hM, komornikLoretiConst_lt_add_one hM⟩,
    komornikLoretiConst_mem_univoqueBases hM⟩

/-- Intended-domain interior witness for the second main characterization: for every `M ≥ 1`,
there exists `q ∈ (1, M + 1)` belonging to
`closure (univoqueBases M) \ (⋃ {univoqueComponentRight M t} ∪ {komornikLoretiConst M})`. -/
theorem exists_interior_theorem12_witness {M : ℕ} (hM : 0 < M) :
    ∃ q ∈ Set.Ioo (1 : ℝ) ((M : ℝ) + 1),
      q ∈ closure (univoqueBases M) \
        ((⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
            {univoqueComponentRight M t}) ∪ {komornikLoretiConst M}) := by
  obtain ⟨t, ht⟩ := exists_isComponentBlock hM
  refine ⟨univoqueComponentLeft M t,
    ⟨(one_lt_komornikLoretiConst hM).trans ht.komornikLoretiConst_lt_left,
      univoqueComponentLeft_lt_add_one hM ht.isAdmissibleBlock⟩,
    ht.left_mem_closure_diff.1, ?_⟩
  rintro (hright | hkl)
  · obtain ⟨t', ht', hqt'⟩ := Set.mem_iUnion₂.mp hright
    rw [Set.mem_singleton_iff] at hqt'
    exact ht.left_mem_closure_diff.2
      (hqt' ▸ univoqueComponentRight_mem_univoqueBases hM ht'.isAdmissibleBlock)
  · rw [Set.mem_singleton_iff] at hkl
    exact ht.left_mem_closure_diff.2 (hkl ▸ komornikLoretiConst_mem_univoqueBases hM)

end NonVacuityWitnesses

end Papers.arxiv_1606_03791
