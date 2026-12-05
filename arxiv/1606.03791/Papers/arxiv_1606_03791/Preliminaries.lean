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

public import PaperLib.NumberTheory.DiophantineApproximation.UnivoqueBase.Closure

/-!
# Preliminaries for arXiv:1606.03791

Assembles the Section 1 and Section 2 background statements from Kong, Li, Lü, and de Vries
(`arXiv:1606.03791`, revised 2017-04-02) on top of the `PaperLib.Real.BetaExpansion` API in
`PaperLib`: the connected component decomposition of `(1, M + 1] \ closure (univoqueBases M)`,
Parry's theorems for greedy and quasi-greedy expansions, lexicographic characterizations of
`univoqueCodeSet M q` and `univoqueBases M`, component-endpoint quasi-greedy expansions,
generalized Thue–Morse prefix inequalities, and density of de Vries–Komornik right endpoints
(including the repaired version of Lemma 2.6(i) requiring `q ≠ M + 1`).

## Main declarations

* `Papers.arxiv_1606_03791.complement_closure_univoqueBases`,
  `Papers.arxiv_1606_03791.component_endpoints_structure`: equation `(1.1)` decomposition.
* `Papers.arxiv_1606_03791.lemma21_quasiGreedyExp_bijOn`,
  `Papers.arxiv_1606_03791.lemma21_greedyExp_bijOn`: Lemma 2.1 (i)–(ii).
* `Papers.arxiv_1606_03791.lemma22_isInfiniteSeq_greedyExp_iff`,
  `Papers.arxiv_1606_03791.lemma22_quasiGreedyExp_of_finite_greedy`,
  `Papers.arxiv_1606_03791.lemma22_continuousWithinAt_quasiGreedyExp_Iic`,
  `Papers.arxiv_1606_03791.lemma22_continuousWithinAt_greedyExp_Ici`: Lemma 2.2 (i)–(iii).
* `Papers.arxiv_1606_03791.lemma23_mem_univoqueCodeSet_iff`,
  `Papers.arxiv_1606_03791.lemma23_univoqueCodeSet_mono`: Lemma 2.3.
* `Papers.arxiv_1606_03791.lemma24_mem_univoqueBases_iff`: Lemma 2.4.
* `Papers.arxiv_1606_03791.component_block_quasiGreedyExp`,
  `Papers.arxiv_1606_03791.existsUnique_isComponentBlock_left_eq`: unique admissible block
  generation of connected component endpoints.
* `Papers.arxiv_1606_03791.lemma25_gtm_prefix_ineq`: Lemma 2.5.
* `Papers.arxiv_1606_03791.lemma26_i_repaired`,
  `Papers.arxiv_1606_03791.lemma26_ii`: Lemma 2.6 (i) (repaired) and (ii).
* `Papers.arxiv_1606_03791.closure_deVriesKomornik_eq_closure_univoqueBases`: density of
  de Vries–Komornik numbers in `closure (univoqueBases M)`.

## Source correspondence

* `main.tex`: Eq. `(1.1)` (`\label{eq:11}`, lines 190–193), Lemma 2.1 (`\label{lem:21}`,
  lines 268–283), Lemma 2.2 (`\label{lem:22}`, lines 285–296), Lemma 2.3 (`\label{lem:23}`,
  lines 300–310), Lemma 2.4 (`\label{lem:24}`, lines 314–320), component generation display
  (lines 324–335), Lemma 2.5 (`\label{lem:25}`, lines 349–355), Lemma 2.6 (`\label{lem:26}`,
  lines 358–364), and the density remark for de Vries–Komornik numbers (line 366).

## Formalization notes

Lemma 2.6(i) (line 361) omits the boundary guard `q ≠ M + 1`; `lemma26_i_repaired` assumes
`q ∈ univoqueBases M \ {(M : ℝ) + 1}`, while `Errata.lean` formalizes the counterexample at
`q = M + 1`. See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Topology PaperLib.Real.BetaExpansion

namespace Papers.arxiv_1606_03791

/-- Complement decomposition of `(1, M + 1] \ closure (univoqueBases M)` into
`(1, komornikLoretiConst M)` and pairwise disjoint connected component intervals
`(univoqueComponentLeft M t, univoqueComponentRight M t)`. -/
theorem complement_closure_univoqueBases {M : ℕ} (hM : 0 < M) :
    Set.Ioc (1 : ℝ) ((M : ℝ) + 1) \ closure (univoqueBases M) =
      Set.Ioo (1 : ℝ) (komornikLoretiConst M) ∪
        ⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
          Set.Ioo (univoqueComponentLeft M t) (univoqueComponentRight M t) :=
  Ioc_diff_closure_univoqueBases_eq hM

/-- Connected component endpoints satisfy: left endpoints sweep
`closure (univoqueBases M) \ univoqueBases M`, right endpoints lie in `univoqueBases M`, and
components are pairwise disjoint from `(1, komornikLoretiConst M)` and from one another. -/
theorem component_endpoints_structure {M : ℕ} (hM : 0 < M) :
    (closure (univoqueBases M) \ univoqueBases M =
      Set.range fun t : {t : List (Fin (M + 1)) // IsComponentBlock t} ↦
        univoqueComponentLeft M t.1) ∧
    (∀ t : List (Fin (M + 1)), IsComponentBlock t →
      univoqueComponentRight M t ∈ univoqueBases M) ∧
    (∀ t : List (Fin (M + 1)), IsComponentBlock t →
      Disjoint (Set.Ioo (1 : ℝ) (komornikLoretiConst M))
        (Set.Ioo (univoqueComponentLeft M t) (univoqueComponentRight M t))) ∧
    {t : List (Fin (M + 1)) | IsComponentBlock t}.PairwiseDisjoint
      (fun t ↦ Set.Ioo (univoqueComponentLeft M t) (univoqueComponentRight M t)) :=
  ⟨closure_univoqueBases_diff_eq_range_univoqueComponentLeft hM,
   fun _ ht ↦ univoqueComponentRight_mem_univoqueBases hM ht.isAdmissibleBlock,
   fun _ ht ↦ disjoint_Ioo_komornikLoreti_univoqueComponent ht,
   pairwiseDisjoint_univoqueComponent_Ioo M⟩

/-- The map `q ↦ quasiGreedyExp M q` is a strictly increasing bijection from `[1, M + 1]`
onto infinite quasi-greedy sequences over `{0, ..., M}`. -/
theorem lemma21_quasiGreedyExp_bijOn {M : ℕ} (hM : 0 < M) :
    StrictMonoOn (fun q ↦ toLex (quasiGreedyExp M q)) (Set.Icc (1 : ℝ) ((M : ℝ) + 1)) ∧
    Set.BijOn (fun q ↦ toLex (quasiGreedyExp M q)) (Set.Icc (1 : ℝ) ((M : ℝ) + 1))
      {α : Lex (ℕ → Fin (M + 1)) | IsQuasiGreedySeq (ofLex α)} :=
  ⟨strictMonoOn_toLex_quasiGreedyExp hM, bijOn_quasiGreedyExp hM⟩

/-- The map `q ↦ greedyExp M q` is a strictly increasing bijection from `[1, M + 1]`
onto greedy sequences over `{0, ..., M}`. -/
theorem lemma21_greedyExp_bijOn {M : ℕ} (hM : 0 < M) :
    StrictMonoOn (fun q ↦ toLex (greedyExp M q)) (Set.Icc (1 : ℝ) ((M : ℝ) + 1)) ∧
    Set.BijOn (fun q ↦ toLex (greedyExp M q)) (Set.Icc (1 : ℝ) ((M : ℝ) + 1))
      {β : Lex (ℕ → Fin (M + 1)) | IsGreedySeq (ofLex β)} :=
  ⟨strictMonoOn_toLex_greedyExp hM, bijOn_greedyExp hM⟩

/-- For `q ∈ [1, M + 1]`, `greedyExp M q` is infinite if and only if
`greedyExp M q = quasiGreedyExp M q`. -/
theorem lemma22_isInfiniteSeq_greedyExp_iff {M : ℕ} (hM : 0 < M) :
    ∀ q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1),
      IsInfiniteSeq (greedyExp M q) ↔ greedyExp M q = quasiGreedyExp M q :=
  isInfiniteSeq_greedyExp_iff hM

/-- If `greedyExp M q = appendZeroSeq w` with `w ≠ []` and `0 < w.getLast`, then
`quasiGreedyExp M q` is the periodic repetition of `wordPred w`. -/
theorem lemma22_quasiGreedyExp_of_finite_greedy {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1)) {w : List (Fin (M + 1))} (hw : w ≠ [])
    (hlast : 0 < w.getLast hw) (hgreedy : greedyExp M q = appendZeroSeq w) :
    quasiGreedyExp M q = periodicSeq (wordPred w)
      (by rw [wordPred_length]; exact List.length_pos_of_ne_nil hw) :=
  quasiGreedyExp_eq_periodicSeq_of_appendZeroSeq hM hq hw hlast hgreedy

/-- The map `q ↦ quasiGreedyExp M q` is left-continuous at every `q ∈ [1, M + 1]`. -/
theorem lemma22_continuousWithinAt_quasiGreedyExp_Iic {M : ℕ} (hM : 0 < M) :
    ∀ q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1),
      ContinuousWithinAt (quasiGreedyExp M) (Set.Icc 1 q) q := by
  intro q hq
  rcases eq_or_lt_of_le hq.1 with rfl | hq1
  · rw [Set.Icc_self]
    exact continuousWithinAt_singleton
  · exact continuousWithinAt_quasiGreedyExp_Iic hM q ⟨hq1, hq.2⟩

/-- The map `q ↦ greedyExp M q` is right-continuous at every `q ∈ [1, M + 1]`. -/
theorem lemma22_continuousWithinAt_greedyExp_Ici {M : ℕ} (hM : 0 < M) :
    ∀ q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1),
      ContinuousWithinAt (greedyExp M) (Set.Icc q ((M : ℝ) + 1)) q := by
  intro q hq
  rcases eq_or_lt_of_le hq.2 with rfl | hqM
  · rw [Set.Icc_self]
    exact continuousWithinAt_singleton
  · exact continuousWithinAt_greedyExp_Ici hM q ⟨hq.1, hqM⟩

/-- Lexicographic shift characterization of `univoqueCodeSet M q` for `q ∈ (1, M + 1]`. -/
theorem lemma23_mem_univoqueCodeSet_iff {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) (d : ℕ → Fin (M + 1)) :
    d ∈ univoqueCodeSet M q ↔
      (∀ n, d n < Fin.last M → toLex (shiftSeq^[n + 1] d) < toLex (quasiGreedyExp M q)) ∧
      (∀ n, 0 < d n → toLex (reflectSeq (quasiGreedyExp M q)) < toLex (shiftSeq^[n + 1] d)) :=
  mem_univoqueCodeSet_iff_shift hM hq1 hqM d

/-- Monotonicity of `univoqueCodeSet M q` in `q ∈ (1, M + 1]`. -/
theorem lemma23_univoqueCodeSet_mono {M : ℕ} (hM : 0 < M) {q r : ℝ} (hq1 : 1 < q)
    (hqr : q ≤ r) (hrM : r ≤ (M : ℝ) + 1) :
    univoqueCodeSet M q ⊆ univoqueCodeSet M r :=
  univoqueCodeSet_mono hM hq1 hqr hrM

/-- For `q ∈ (1, M + 1)`, `q ∈ univoqueBases M` if and only if every positive shift of
`quasiGreedyExp M q` stays strictly between `reflectSeq (quasiGreedyExp M q)` and
`quasiGreedyExp M q`. -/
theorem lemma24_mem_univoqueBases_iff {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q < (M : ℝ) + 1) :
    q ∈ univoqueBases M ↔
      ∀ n ≥ 1,
        toLex (reflectSeq (quasiGreedyExp M q)) < toLex (shiftSeq^[n] (quasiGreedyExp M q)) ∧
        toLex (shiftSeq^[n] (quasiGreedyExp M q)) < toLex (quasiGreedyExp M q) :=
  mem_univoqueBases_iff_shift hM hq1 hqM

/-- For a connected component `(univoqueComponentLeft M t, univoqueComponentRight M t)` generated
by a component block `t`, the left endpoint has periodic quasi-greedy expansion `t^∞` and the
right endpoint has generalized Thue–Morse quasi-greedy expansion `gtmLimit t`. -/
theorem component_block_quasiGreedyExp {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsComponentBlock t) :
    quasiGreedyExp M (univoqueComponentLeft M t) = periodicSeq t ht.length_pos ∧
      quasiGreedyExp M (univoqueComponentRight M t) = gtmLimit t :=
  ⟨univoqueComponentLeft_quasiGreedyExp hM ht.isAdmissibleBlock,
   univoqueComponentRight_quasiGreedyExp hM ht.isAdmissibleBlock⟩

/-- Every left endpoint `q ∈ closure (univoqueBases M) \ univoqueBases M` is generated by a
unique component block `t`. -/
theorem existsUnique_isComponentBlock_left_eq {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ closure (univoqueBases M) \ univoqueBases M) :
    ∃! t : List (Fin (M + 1)), IsComponentBlock t ∧ univoqueComponentLeft M t = q := by
  have hq_sb : IsShiftBoundedBase M q := (mem_closure_univoqueBases_iff hM).mp hq.1
  obtain ⟨t, ⟨ht_adm, ht_eq⟩, ht_uniq⟩ :=
    exists_isAdmissibleBlock_left_eq_of_isShiftBoundedBase hM hq_sb hq.2
  refine ⟨t, ⟨isComponentBlock_iff.mpr ⟨ht_adm, ht_eq.symm ▸ hq_sb⟩, ht_eq⟩, ?_⟩
  rintro t' ⟨ht'_cb, ht'_eq⟩
  exact ht_uniq t' ⟨ht'_cb.isAdmissibleBlock, ht'_eq⟩

/-- For a connected component generated by `t` of length `p`, the generalized Thue–Morse
sequence `(θ_i) = quasiGreedyExp M (univoqueComponentRight M t)` satisfies the finite-prefix
reflection and shift inequalities at every scale `2 ^ n * p` and offset `0 ≤ i < 2 ^ n * p`. -/
theorem lemma25_gtm_prefix_ineq {M : ℕ} (hM : 0 < M) {t : List (Fin (M + 1))}
    (ht : IsComponentBlock t) (n i : ℕ) (hi : i < 2 ^ n * t.length) :
    let θ := quasiGreedyExp M (univoqueComponentRight M t)
    wordLt (reflectWord (List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ θ j))
      (List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ θ (i + j)) ∧
    wordLe (List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ θ (i + j))
      (List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ θ j) := by
  dsimp only
  rw [univoqueComponentRight_quasiGreedyExp hM ht.isAdmissibleBlock]
  exact gtmLimit_prefix_ineq ht.isAdmissibleBlock n i hi

/-- Every `q ∈ univoqueBases M \ {(M : ℝ) + 1}` is the limit of a strictly decreasing sequence
of component right endpoints `univoqueComponentRight M (t n)`. -/
theorem lemma26_i_repaired {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ univoqueBases M \ {(M : ℝ) + 1}) :
    ∃ t : ℕ → List (Fin (M + 1)),
      (∀ n, IsComponentBlock (t n)) ∧
      StrictAnti (fun n ↦ univoqueComponentRight M (t n)) ∧
      Tendsto (fun n ↦ univoqueComponentRight M (t n)) atTop (𝓝 q) := by
  have hqM : q < (M : ℝ) + 1 :=
    lt_of_le_of_ne (univoqueBases_subset_Ioc M hq.1).2 (by simpa using hq.2)
  exact exists_antitone_univoqueComponentRight_tendsto hM hq.1 hqM

/-- Every `q ∈ closure (univoqueBases M)` that is neither `komornikLoretiConst M` nor a
component right endpoint `univoqueComponentRight M t` is the limit of a strictly increasing
sequence of component right endpoints `univoqueComponentRight M (t n)`. -/
theorem lemma26_ii {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : q ∈ closure (univoqueBases M))
    (hq_kl : q ≠ komornikLoretiConst M)
    (hq_right : ∀ t : List (Fin (M + 1)), IsComponentBlock t → q ≠ univoqueComponentRight M t) :
    ∃ t : ℕ → List (Fin (M + 1)),
      (∀ n, IsComponentBlock (t n)) ∧
      StrictMono (fun n ↦ univoqueComponentRight M (t n)) ∧
      Tendsto (fun n ↦ univoqueComponentRight M (t n)) atTop (𝓝 q) :=
  exists_strictMono_univoqueComponentRight_tendsto hM
    ((mem_closure_univoqueBases_iff hM).mp hq) hq_kl hq_right

/-- The set of de Vries–Komornik numbers `⋃ {univoqueComponentRight M t}` is dense in
`closure (univoqueBases M)`. -/
theorem closure_deVriesKomornik_eq_closure_univoqueBases {M : ℕ} (hM : 0 < M) :
    closure (⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
      {univoqueComponentRight M t}) = closure (univoqueBases M) := by
  let D : Set ℝ :=
    ⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t}, {univoqueComponentRight M t}
  refine Set.Subset.antisymm (closure_mono ?_) ?_
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx
    rw [Set.mem_singleton_iff.mp hxt]
    exact univoqueComponentRight_mem_univoqueBases hM ht.isAdmissibleBlock
  · intro q hq
    by_cases hqD : q ∈ D
    · exact subset_closure hqD
    · by_cases hq_kl : q = komornikLoretiConst M
      · subst hq_kl
        have hkl_mem : komornikLoretiConst M ∈ univoqueBases M \ {(M : ℝ) + 1} :=
          ⟨komornikLoretiConst_mem_univoqueBases hM,
            Set.mem_singleton_iff.not.mpr (komornikLoretiConst_lt_add_one hM).ne⟩
        obtain ⟨t, ht, -, htend⟩ := lemma26_i_repaired hM hkl_mem
        exact mem_closure_of_tendsto htend
          (Filter.Eventually.of_forall fun n ↦ Set.mem_biUnion (ht n) rfl)
      · have hq_right :
            ∀ t : List (Fin (M + 1)), IsComponentBlock t → q ≠ univoqueComponentRight M t :=
          fun t ht heq ↦ hqD (Set.mem_biUnion ht heq)
        obtain ⟨t, ht, -, htend⟩ := lemma26_ii hM hq hq_kl hq_right
        exact mem_closure_of_tendsto htend
          (Filter.Eventually.of_forall fun n ↦ Set.mem_biUnion (ht n) rfl)

end Papers.arxiv_1606_03791
