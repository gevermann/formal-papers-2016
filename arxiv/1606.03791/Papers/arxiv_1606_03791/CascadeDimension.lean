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

public import Papers.arxiv_1606_03791.Preliminaries
public import Papers.arxiv_1606_03791.SubshiftEmbed
public import PaperLib.NumberTheory.DiophantineApproximation.UnivoqueBase.Dimension

/-!
# Cascade Dimension Vanishing and Equivalence `(i) ↔ (ii)`

Formalizes the zero Hausdorff dimension of the projected code-set jump across each connected
component `(q_0, q_0^*)` of `(q'(M), M + 1) \ closure (univoqueBases M)` together with the
equivalence `(i) ↔ (ii)` of the first main characterization theorem of Kong, Li, Lü, and de Vries
(`arXiv:1606.03791`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1606_03791.lemma34_dimH_component_diff_eq_zero`: for every connected component
  block `t`, `dim_H π_{M+1}(U'_{q_0^*} \ U'_{q_0}) = 0`.
* `Papers.arxiv_1606_03791.theorem11_i_iff_ii`: for `q ∈ (1, M + 1]`, `q ∈ univoqueBases M` if
  and only if `0 < dim_H π_{M+1}(U'_r \ U'_q)` for every `r ∈ (q, M + 1]`.

## Source correspondence

* `main.tex`: Lemma 3.4 (`\label{lem:34}`, lines 551–603) and Theorem 1.1 (`\label{th:11}`,
  lines 201–213) `(i) ↔ (ii)` proof (lines 609–635).
-/

public section

namespace Papers.arxiv_1606_03791

open Filter Topology PaperLib.Real.BetaExpansion

section Lemma34

private lemma shiftSeq_iterate_mem_univoqueCodeSet {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) {d : ℕ → Fin (M + 1)} (hd : d ∈ univoqueCodeSet M q) (k : ℕ) :
    shiftSeq^[k] d ∈ univoqueCodeSet M q := by
  rw [mem_univoqueCodeSet_iff_shift hM hq1 hqM] at hd ⊢
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [shiftSeq_iterate] at hn
    rw [← Function.iterate_add_apply, show n + 1 + k = n + k + 1 by omega]
    exact hd.1 (n + k) hn
  · rw [shiftSeq_iterate] at hn
    rw [← Function.iterate_add_apply, show n + 1 + k = n + k + 1 by omega]
    exact hd.2 (n + k) hn

private lemma reflectSeq_mem_univoqueCodeSet {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) {d : ℕ → Fin (M + 1)} (hd : d ∈ univoqueCodeSet M q) :
    reflectSeq d ∈ univoqueCodeSet M q := by
  rw [mem_univoqueCodeSet_iff_shift hM hq1 hqM] at hd ⊢
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hpos : 0 < d n := by
      rw [reflectSeq_apply, Fin.lt_def, Fin.val_rev, Fin.val_last] at hn
      rw [Fin.lt_def, Fin.val_zero]; omega
    have hlt := toLex_reflectSeq_lt_iff.mpr (hd.2 n hpos)
    rwa [reflectSeq_shift_iterate, reflectSeq_reflectSeq] at hlt
  · have hlt_d : d n < Fin.last M := by
      rw [reflectSeq_apply, Fin.lt_def, Fin.val_zero, Fin.val_rev] at hn
      rw [Fin.lt_def, Fin.val_last]; omega
    have hlt := toLex_reflectSeq_lt_iff.mpr (hd.1 n hlt_d)
    rwa [reflectSeq_shift_iterate] at hlt

private lemma eq_prependWord_of_shiftSeq_iterate_eq {α : Type*} {d c : ℕ → α} {m : ℕ}
    (h : shiftSeq^[m] d = c) :
    d = prependWord (List.ofFn fun i : Fin m ↦ d i) c := by
  ext n
  by_cases hn : n < m
  · rw [prependWord_of_lt _ _ (by simpa using hn), List.getElem_ofFn]
  · rw [prependWord_of_le _ _ (by simpa using Nat.le_of_not_lt hn), ← h, shiftSeq_iterate]
    simp only [List.length_ofFn, Nat.sub_add_cancel (Nat.le_of_not_lt hn)]

private lemma periodic_or_cascade_of_pos_viol {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ univoqueCodeSet M (univoqueComponentRight M t)) {m : ℕ} (hdm : d m < Fin.last M)
    (hle : toLex (periodicSeq t ht.length_pos) ≤ toLex (shiftSeq^[m + 1] d)) :
    (∃ w : List (Fin (M + 1)), d = prependWord w (periodicSeq t ht.length_pos)) ∨
      ∃ u : ℕ, IsCascadeSeq t (shiftSeq^[u] d) := by
  have hq_Ioc := univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht)
  set p := t.length
  have hp : 0 < p := ht.length_pos
  set e₀ := shiftSeq^[m + 1] d
  have he₀_mem : e₀ ∈ univoqueCodeSet M (univoqueComponentRight M t) :=
    shiftSeq_iterate_mem_univoqueCodeSet hM hq_Ioc.1 hq_Ioc.2 hd (m + 1)
  have he₀_lt : toLex e₀ < toLex (gtmLimit t) := by
    have h1 := ((mem_univoqueCodeSet_iff_shift hM hq_Ioc.1 hq_Ioc.2 d).mp hd).1 m hdm
    rwa [univoqueComponentRight_quasiGreedyExp hM ht] at h1
  rcases eq_or_lt_of_le hle with heq | hlt
  · have he₀_eq : e₀ = periodicSeq t hp := congrArg ofLex heq.symm
    exact Or.inl ⟨List.ofFn fun i : Fin (m + 1) ↦ d i,
      eq_prependWord_of_shiftSeq_iterate_eq he₀_eq⟩
  · obtain ⟨idx, hpre, hidx⟩ := lexLt_iff.mp hlt
    set k := idx / p
    set r := idx % p
    have hr : r < p := Nat.mod_lt idx hp
    have hidx_eq : k * p + r = idx := by
      calc k * p + r = p * (idx / p) + idx % p := by ring
        _ = idx := Nat.div_add_mod idx p
    set u := k * p + (m + 1)
    set e := shiftSeq^[k * p] e₀
    have he_eq : e = shiftSeq^[u] d :=
      (Function.iterate_add_apply shiftSeq (k * p) (m + 1) d).symm
    have he_mem : e ∈ univoqueCodeSet M (univoqueComponentRight M t) :=
      shiftSeq_iterate_mem_univoqueCodeSet hM hq_Ioc.1 hq_Ioc.2 he₀_mem (k * p)
    let w : List (Fin (M + 1)) := List.ofFn fun j : Fin p ↦ e j
    have hw_len : t.length = w.length := by simp [w, p]
    have hw_gt : wordLt t w := by
      rw [wordLt_iff_of_length_eq hw_len]
      refine ⟨r, hr, fun j hj ↦ ?_, ?_⟩
      · have h1 := hpre (k * p + j) (by omega)
        rw [periodicSeq_mul_length_add t hp k j, periodicSeq_of_lt t hp (hj.trans hr)] at h1
        rw [h1, List.getElem_ofFn]; dsimp only [e]; rw [shiftSeq_iterate]
        exact congrArg e₀ (Nat.add_comm _ _)
      · have h1 := hidx
        rw [← hidx_eq, periodicSeq_mul_length_add t hp k r, periodicSeq_of_lt t hp hr] at h1
        simpa only [w, List.getElem_ofFn, e, shiftSeq_iterate, Nat.add_comm r (k * p)] using h1
    have he_lt : toLex e < toLex (gtmLimit t) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · simpa [e, hk0] using he₀_lt
      · have hkp_pos : 0 < k * p := Nat.mul_pos hk_pos hp
        have he₀_last : e₀ (k * p - 1) < Fin.last M := by
          have h1 := (hpre (k * p - 1) (by omega)).symm
          have hsplit : k * p - 1 = (k - 1) * p + (p - 1) := by
            have hmul : k * p = (k - 1) * p + p := by
              calc k * p = (k - 1 + 1) * p := by congr 1; omega
                _ = (k - 1) * p + p := by ring
            omega
          rw [h1, hsplit, periodicSeq_mul_length_add t hp (k - 1) (p - 1),
            periodicSeq_of_lt t hp (Nat.sub_lt hp zero_lt_one)]
          simpa [List.getLast_eq_getElem, p] using ht.getLast_lt
        have hshift := ((mem_univoqueCodeSet_iff_shift hM hq_Ioc.1 hq_Ioc.2 e₀).mp he₀_mem).1
          (k * p - 1) he₀_last
        rwa [Nat.sub_add_cancel hkp_pos, univoqueComponentRight_quasiGreedyExp hM ht] at hshift
    have hw_le : wordLe w (gtmPrefix t 0) := by
      by_contra hnot
      have hlt_w : wordLt (gtmPrefix t 0) w := not_wordLe_iff_wordLt.mp hnot
      have hlen_gp : (gtmPrefix t 0).length = w.length := by simp [w, p]
      have hgtm_agree :
          ∀ j (hj : j < (gtmPrefix t 0).length), gtmLimit t j = (gtmPrefix t 0)[j] :=
        fun j hj ↦ gtmLimit_eq_wordSucc_gtmIter ht.ne_nil 0 j
          (by simpa [gtmPrefix_length] using hj)
      have hw_agree : ∀ j (hj : j < w.length), e j = w[j] := fun j _ ↦ by simp [w]
      exact not_lt_of_gt he_lt (lexLt_of_prefix_wordLt hlen_gp hlt_w hgtm_agree hw_agree)
    have hw_ge : wordLe (gtmPrefix t 0) w := by
      rw [gtmPrefix_zero]
      exact (wordSucc_le_iff_wordLt ht.ne_nil hw_len ht.getLast_lt).mpr hw_gt
    have hw_eq : w = gtmPrefix t 0 := by
      rcases (wordLe_iff_eq_or_wordLt (by simp [w, p])).mp hw_le with heq | hlt_w
      · exact heq
      · exact (not_wordLt_iff_wordLe.mpr hw_ge hlt_w).elim
    refine Or.inr ⟨u, ?_⟩
    rw [← he_eq]
    exact isCascadeSeq_of_mem_univoqueCodeSet_univoqueComponentRight hM ht he_mem hw_eq he_lt.le

private lemma component_diff_subset_periodic_or_cascade {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsComponentBlock t)
    {d : ℕ → Fin (M + 1)}
    (hd : d ∈ univoqueCodeSet M (univoqueComponentRight M t) \
      univoqueCodeSet M (univoqueComponentLeft M t)) :
    (∃ w : List (Fin (M + 1)),
        d = prependWord w (periodicSeq t ht.length_pos) ∨
        d = prependWord w (periodicSeq (reflectWord t) (by simpa using ht.length_pos))) ∨
      ∃ u : ℕ, IsCascadeSeq t (shiftSeq^[u] d) := by
  have ht_adm : IsAdmissibleBlock t := ht.isAdmissibleBlock
  have hp : 0 < t.length := ht.length_pos
  have hq0_1 : 1 < univoqueComponentLeft M t :=
    (one_lt_komornikLoretiConst hM).trans ht.komornikLoretiConst_lt_left
  have hq0_M : univoqueComponentLeft M t ≤ (M : ℝ) + 1 :=
    (univoqueComponentLeft_lt_add_one hM ht_adm).le
  have hnot_q0 := hd.2
  rw [mem_univoqueCodeSet_iff_shift hM hq0_1 hq0_M,
    univoqueComponentLeft_quasiGreedyExp hM ht_adm] at hnot_q0
  push Not at hnot_q0
  by_cases hcase1 :
      ∃ m, d m < Fin.last M ∧ toLex (periodicSeq t hp) ≤ toLex (shiftSeq^[m + 1] d)
  · obtain ⟨m, hdm, hle⟩ := hcase1
    rcases periodic_or_cascade_of_pos_viol hM ht_adm hd.1 hdm hle with ⟨w, hw⟩ | hcas
    · exact Or.inl ⟨w, Or.inl hw⟩
    · exact Or.inr hcas
  · obtain ⟨m, hdm_pos, hle_ref⟩ := hnot_q0 fun m hdm ↦ by
      by_contra hge
      exact hcase1 ⟨m, hdm, not_lt.mp hge⟩
    have hq0r_Ioc :=
      univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht_adm)
    have hd_ref : reflectSeq d ∈ univoqueCodeSet M (univoqueComponentRight M t) :=
      reflectSeq_mem_univoqueCodeSet hM hq0r_Ioc.1 hq0r_Ioc.2 hd.1
    have hdm_ref : reflectSeq d m < Fin.last M := by
      rw [reflectSeq_apply, Fin.lt_def, Fin.val_rev, Fin.val_last]
      have : 0 < (d m).1 := hdm_pos
      omega
    have hle_ref' : toLex (periodicSeq t hp) ≤ toLex (shiftSeq^[m + 1] (reflectSeq d)) := by
      have h1 := toLex_reflectSeq_le_iff.mpr (not_lt.mp hle_ref)
      rwa [reflectSeq_reflectSeq, reflectSeq_shift_iterate] at h1
    rcases periodic_or_cascade_of_pos_viol hM ht_adm hd_ref hdm_ref hle_ref' with
        ⟨w, hw⟩ | ⟨u, hu⟩
    · refine Or.inl ⟨reflectWord w, Or.inr ?_⟩
      have hd_eq : d = reflectSeq (reflectSeq d) := (reflectSeq_reflectSeq d).symm
      rw [hd_eq, hw, reflectSeq_prependWord, reflectSeq_periodicSeq]
    · refine Or.inr ⟨u, ?_⟩
      have hu' := hu.reflectSeq
      rwa [reflectSeq_shift_iterate, reflectSeq_reflectSeq] at hu'

/-- For every connected component `(q_0, q_0^*)` of `(q'(M), M + 1) \ closure (univoqueBases M)`
generated by `t`, the projected code-set difference `π_{M+1}(U'_{q_0^*} \ U'_{q_0})` has
Hausdorff dimension `0`. -/
theorem lemma34_dimH_component_diff_eq_zero {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsComponentBlock t) :
    dimH (piBase ((M : ℝ) + 1) ''
      (univoqueCodeSet M (univoqueComponentRight M t) \
        univoqueCodeSet M (univoqueComponentLeft M t))) = 0 := by
  have hp : 0 < t.length := ht.length_pos
  have href_pos : 0 < (reflectWord t).length := by simpa using hp
  let S_per₁ : Set (ℕ → Fin (M + 1)) :=
    Set.range fun w : List (Fin (M + 1)) ↦ prependWord w (periodicSeq t hp)
  let S_per₂ : Set (ℕ → Fin (M + 1)) :=
    Set.range fun w : List (Fin (M + 1)) ↦ prependWord w (periodicSeq (reflectWord t) href_pos)
  let S_cas : Set (ℕ → Fin (M + 1)) :=
    {d : ℕ → Fin (M + 1) | ∃ u : ℕ, IsCascadeSeq t (shiftSeq^[u] d)}
  have hsub_seq :
      univoqueCodeSet M (univoqueComponentRight M t) \
        univoqueCodeSet M (univoqueComponentLeft M t) ⊆ (S_per₁ ∪ S_per₂) ∪ S_cas := by
    intro d hd
    rcases component_diff_subset_periodic_or_cascade hM ht hd with
        ⟨w, rfl | rfl⟩ | hcas
    · exact Or.inl (Or.inl ⟨w, rfl⟩)
    · exact Or.inl (Or.inr ⟨w, rfl⟩)
    · exact Or.inr hcas
  have hcnt : (S_per₁ ∪ S_per₂).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  have hdim_per : dimH (piBase ((M : ℝ) + 1) '' (S_per₁ ∪ S_per₂)) = 0 :=
    (hcnt.image (piBase ((M : ℝ) + 1))).dimH_zero
  have hdim_cas : dimH (piBase ((M : ℝ) + 1) '' S_cas) = 0 :=
    dimH_piBase_exists_shift_isCascadeSeq hM ht.isAdmissibleBlock
  have hsub_img :
      piBase ((M : ℝ) + 1) ''
        (univoqueCodeSet M (univoqueComponentRight M t) \
          univoqueCodeSet M (univoqueComponentLeft M t)) ⊆
        (piBase ((M : ℝ) + 1) '' (S_per₁ ∪ S_per₂)) ∪ (piBase ((M : ℝ) + 1) '' S_cas) := by
    rw [← Set.image_union]
    exact Set.image_mono hsub_seq
  exact nonpos_iff_eq_zero.mp
    ((dimH_mono hsub_img).trans_eq ((dimH_union _ _).trans (by simp [hdim_per, hdim_cas])))

end Lemma34

section Theorem11IffII

private lemma mem_Ioo_or_exists_mem_Ico_of_notMem_univoqueBases {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) (hq_not : q ∉ univoqueBases M) :
    q ∈ Set.Ioo (1 : ℝ) (komornikLoretiConst M) ∨
      ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧
        q ∈ Set.Ico (univoqueComponentLeft M t) (univoqueComponentRight M t) := by
  by_cases hq_cl : q ∈ closure (univoqueBases M)
  · have hmem_diff : q ∈ closure (univoqueBases M) \ univoqueBases M := ⟨hq_cl, hq_not⟩
    rw [closure_univoqueBases_diff_eq_range_univoqueComponentLeft hM] at hmem_diff
    rcases hmem_diff with ⟨⟨t, ht⟩, rfl⟩
    exact Or.inr ⟨t, ht, le_rfl,
      univoqueComponentLeft_lt_univoqueComponentRight hM ht.isAdmissibleBlock⟩
  · have hmem_comp : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1) \ closure (univoqueBases M) :=
      ⟨hq, hq_cl⟩
    rw [complement_closure_univoqueBases hM] at hmem_comp
    rcases hmem_comp with hkl | hcomp
    · exact Or.inl hkl
    · obtain ⟨t, ht, hqt⟩ := Set.mem_iUnion₂.mp hcomp
      exact Or.inr ⟨t, ht, hqt.1.le, hqt.2⟩

/-- For `0 < M` and `q ∈ (1, M + 1]`, `q` is a univoque base (`q ∈ univoqueBases M`) if and only
if `0 < dim_H π_{M+1}(U'_r \ U'_q)` for every `r ∈ (q, M + 1]`. -/
theorem theorem11_i_iff_ii {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    q ∈ univoqueBases M ↔
      ∀ r ∈ Set.Ioc q ((M : ℝ) + 1),
        0 < dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M r \ univoqueCodeSet M q)) := by
  constructor
  · intro hq_ub r hr
    have hqM_lt : q < (M : ℝ) + 1 := lt_of_lt_of_le hr.1 hr.2
    obtain ⟨t, ht, hqt, htr⟩ :=
      exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases hM hq_ub hqM_lt hr.1
    have hq0r_M : univoqueComponentRight M t ≤ (M : ℝ) + 1 :=
      (univoqueComponentRight_lt_add_one hM ht.isAdmissibleBlock).le
    have hsub : univoqueCodeSet M r \ univoqueCodeSet M (univoqueComponentRight M t) ⊆
        univoqueCodeSet M r \ univoqueCodeSet M q :=
      Set.sdiff_subset_sdiff_right (univoqueCodeSet_mono hM hq.1 hqt.le hq0r_M)
    exact lt_of_lt_of_le (lemma33_dimH_pos hM ht.isAdmissibleBlock htr hr.2)
      (dimH_mono (Set.image_mono hsub))
  · intro hr_pos
    by_contra hq_not
    rcases mem_Ioo_or_exists_mem_Ico_of_notMem_univoqueBases hM hq hq_not with
        hkl | ⟨t, ht, hq0_le, hq_lt⟩
    · let r := (q + komornikLoretiConst M) / 2
      have hqr : q < r := by dsimp only [r]; linarith [hkl.2]
      have hr_kl : r < komornikLoretiConst M := by dsimp only [r]; linarith [hkl.2]
      have hr1 : 1 < r := hq.1.trans hqr
      have hrM : r ≤ (M : ℝ) + 1 := (hr_kl.trans (komornikLoretiConst_lt_add_one hM)).le
      have hpos := hr_pos r ⟨hqr, hrM⟩
      have hzero : dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M r \ univoqueCodeSet M q)) ≤
          0 :=
        (dimH_mono (Set.image_mono Set.sdiff_subset)).trans_eq
          (dimH_piBase_univoqueCodeSet_of_lt_komornikLoretiConst hM hr1 hr_kl)
      exact not_lt_of_ge hzero hpos
    · let r := (q + univoqueComponentRight M t) / 2
      have hqr : q < r := by dsimp only [r]; linarith
      have hr_lt : r < univoqueComponentRight M t := by dsimp only [r]; linarith
      have hq0_1 : 1 < univoqueComponentLeft M t :=
        (one_lt_komornikLoretiConst hM).trans ht.komornikLoretiConst_lt_left
      have hq0r_M : univoqueComponentRight M t ≤ (M : ℝ) + 1 :=
        (univoqueComponentRight_lt_add_one hM ht.isAdmissibleBlock).le
      have hrM : r ≤ (M : ℝ) + 1 := hr_lt.le.trans hq0r_M
      have hpos := hr_pos r ⟨hqr, hrM⟩
      have hsub : univoqueCodeSet M r \ univoqueCodeSet M q ⊆
          univoqueCodeSet M (univoqueComponentRight M t) \
            univoqueCodeSet M (univoqueComponentLeft M t) :=
        Set.sdiff_subset_sdiff (univoqueCodeSet_mono hM (hq.1.trans hqr) hr_lt.le hq0r_M)
          (univoqueCodeSet_mono hM hq0_1 hq0_le hq.2)
      have hzero : dimH (piBase ((M : ℝ) + 1) '' (univoqueCodeSet M r \ univoqueCodeSet M q)) ≤
          0 :=
        (dimH_mono (Set.image_mono hsub)).trans_eq (lemma34_dimH_component_diff_eq_zero hM ht)
      exact not_lt_of_ge hzero hpos

end Theorem11IffII

end Papers.arxiv_1606_03791
