module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Claridge, Ioannis Chatzigeorgiou,
   "Probability of Partially Decoding Network-Coded Messages", arXiv:1607.04725 (v1),
   https://arxiv.org/abs/1607.04725, DOI: https://doi.org/10.1109/LCOMM.2017.2704110. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1607_04725.NonSystematic

/-!
# Systematic RLNC Partial Decoding Probabilities

This module formalizes Proposition 2 (Eq. (11)), Remark 2 (Eq. (14)), and the systematic broadcast
erasure channel recovery probabilities (Eq. (15)) from Sections 3 and 4 of Claridge and
Chatzigeorgiou (`arXiv:1607.04725v1`) under standard Lean axioms:
- The initialization-phase identity `sysProbAtLeast_eq_sysInitFormula` (Remark 2, Eq. (14)),
  showing that for $n_\mathrm{T} \le k$ and $n \le n_\mathrm{T}$,
  $P_{\mathrm{s}}(|X| \ge x \mid N = n) = 1$ if $x \le n$ and $0$ if $x > n$.
- Hypergeometric enumeration of $n$-packet reception patterns containing $h$ source packets
  and $n - h$ coded packets (`card_powersetCard_filter_srcCount`, Eq. (12)).
- Submatrix reduction of systematic received coding matrices (`sysReceived_rank_eq_add`,
  `card_recoveredIndices_sysReceived_eq_add`, `natCard_projCodedMatrix_fiber`), decomposing
  rank and recovered packet counts into $h$ directly received source packets plus a residual
  $(n - h) \times (k - h)$ non-systematic coding matrix $\mathbf{M}'$.
- The closed-form systematic RLNC partial-decoding probability `sysProbAtLeast_eq_formula`
  (Proposition 2, Eq. (11)).
- Reduction of the broadcast erasure channel expectation `becFullSum` to `becProbAtLeast`
  for systematic RLNC in both $k \le n_\mathrm{T}$ and $n_\mathrm{T} \le k$ regimes
  (`becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_le`,
  `becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_ge`, Eq. (15)).
- Concrete evaluations over $\mathbb{F}_2$ (`ZMod 2`).

## Main declarations

- `srcFinset`, `projCodedMatrix`: received source-packet index filter and $(n - h) \times (k - h)$
  residual coded submatrix.
- `sysProbAtLeast_eq_sysInitFormula`: Remark 2 (Eq. (14)).
- `card_powersetCard_filter_srcCount`: Eq. (12) counting $n$-subsets with $h$ source packets.
- `sysReceived_rank_eq_add`, `card_recoveredIndices_sysReceived_eq_add`: reduction of rank and
  recovered packet count to the $(n - h) \times (k - h)$ residual coded submatrix.
- `sysProbAtLeast_eq_formula`: Proposition 2 (Eq. (11)).
- `becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_le`,
  `becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_ge`: Eq. (15) for systematic RLNC.
- `sysProbAtLeast_zmod_two_post`, `sysProbAtLeast_zmod_two_init`: concrete $\mathbb{F}_2$
  evaluations.

## Source correspondence

- Claridge and Chatzigeorgiou (`arXiv:1607.04725v1`, `nonIEEE_final_version.tex`):
  - Section 3, Eq. (12): `card_powersetCard_filter_srcCount`.
  - Section 3, Eq. (13) and Proposition 2, Eq. (11): `sysProbAtLeast_eq_formula`.
  - Section 3, Remark 2, Eq. (14): `sysProbAtLeast_eq_sysInitFormula`.
  - Section 4, Eq. (15) (systematic case):
    `becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_le`,
    `becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_ge`.
-/

public section

namespace Papers.arxiv_1607_04725

/-- Packet indices in `Fin nT` corresponding to systematic source packets ($t < k$). -/
def srcFinset (k nT : ℕ) : Finset (Fin nT) :=
  Finset.univ.filter (fun t : Fin nT ↦ t.1 < k)

section SystematicInitialization

private def liftFinLT {nT k : ℕ} (hnT : nT ≤ k) : Fin nT ↪ Fin k where
  toFun t := ⟨t.1, lt_of_lt_of_le t.2 hnT⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

private lemma recoveredIndices_sysReceivedMatrix_of_le {F : Type*} [Field F] {nT n k : ℕ}
    (hnT : nT ≤ k) (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (C : Matrix (Fin (nT - k)) (Fin k) F) :
    recoveredIndices (sysReceivedMatrix T C) = T.1.map (liftFinLT hnT) := by
  ext i
  rw [mem_recoveredIndices_iff, Finset.mem_map]
  constructor
  · intro hi
    rw [rowSpace_def] at hi
    by_contra hnot
    have hle :
        Submodule.span F (Set.range (sysReceivedMatrix T C)) ≤
          Submodule.span F (unitVec F k '' { j : Fin k | j ≠ i }) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      apply Submodule.subset_span
      let t := T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 a
      have ht_mem : t ∈ T.1 := Finset.orderEmbOfFin_mem _ _ _
      have ht_lt : t.1 < k := lt_of_lt_of_le t.2 hnT
      have hrow : sysReceivedMatrix T C a = unitVec F k ⟨t.1, ht_lt⟩ := by
        rw [sysReceivedMatrix_def]
        exact sysCodingMatrix_row_of_lt C t ht_lt
      refine ⟨⟨t.1, ht_lt⟩, ?_, hrow.symm⟩
      intro hji
      exact hnot ⟨t, ht_mem, hji⟩
    exact (linearIndependent_unitVec (F := F) k).notMem_span_image
      (s := { j : Fin k | j ≠ i }) (fun h ↦ h rfl) (hle hi)
  · rintro ⟨t, ht, rfl⟩
    have hmem_range : t ∈ Set.range (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact ht
    rcases hmem_range with ⟨a, ha⟩
    have hrow : sysReceivedMatrix T C a = unitVec F k (liftFinLT hnT t) := by
      have ht_lt : t.1 < k := lt_of_lt_of_le t.2 hnT
      change sysCodingMatrix k nT C
        (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 a) = _
      rw [ha]
      exact sysCodingMatrix_row_of_lt C t ht_lt
    rw [← hrow]
    exact row_mem_rowSpace (sysReceivedMatrix T C) a

/-- **Remark 2** (Eq. (14)): during the systematic initialization phase
$n_\mathrm{T} \le k$, collecting $n \le n_\mathrm{T}$ packets recovers at least $x$ source
packets with probability $1$ when $x \le n$ and $0$ when $x > n$. -/
theorem sysProbAtLeast_eq_sysInitFormula (F : Type*) [Field F] [Fintype F] {nT n k : ℕ}
    (hnT : nT ≤ k) (hnnT : n ≤ nT) (x : ℕ) :
    sysProbAtLeast F nT n k x = sysInitFormula n x := by
  classical
  rw [sysProbAtLeast_def, sysInitFormula_def]
  have hcard_each :
      ∀ p : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ×
        Matrix (Fin (nT - k)) (Fin k) F,
        (recoveredIndices (sysReceivedMatrix p.1 p.2)).card = n := fun p ↦ by
    rw [recoveredIndices_sysReceivedMatrix_of_le hnT p.1 p.2, Finset.card_map]
    exact (Finset.mem_powersetCard.mp p.1.2).2
  have hdenom_pos :
      (0 : ℝ) < (nT.choose n : ℝ) * (Fintype.card F : ℝ) ^ ((nT - k) * k) :=
    mul_pos (by exact_mod_cast Nat.choose_pos hnnT) (pow_pos (by exact_mod_cast Fintype.card_pos) _)
  split_ifs with hxn
  · have huniv :
        Nat.card { p : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ×
            Matrix (Fin (nT - k)) (Fin k) F //
          x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } =
        nT.choose n * Fintype.card F ^ ((nT - k) * k) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt :
          (Finset.univ.filter (fun p : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ×
              Matrix (Fin (nT - k)) (Fin k) F ↦
            x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card)) = Finset.univ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hcard_each p]
        exact hxn
      rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_fin]
      have hcard_mat : Fintype.card (Matrix (Fin (nT - k)) (Fin k) F) =
          Fintype.card F ^ ((nT - k) * k) := by
        rw [← Nat.card_eq_fintype_card]
        change Nat.card (Fin (nT - k) → Fin k → F) = _
        rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [hcard_mat]
    rw [huniv, Nat.cast_mul, Nat.cast_pow]
    exact div_self hdenom_pos.ne'
  · have hemp :
        IsEmpty { p : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ×
            Matrix (Fin (nT - k)) (Fin k) F //
          x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } :=
      ⟨fun p ↦ hxn (hcard_each p.1 ▸ p.2)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

end SystematicInitialization

section SystematicPacketSplit

private lemma card_srcFinset {k nT : ℕ} (hk : k ≤ nT) :
    (srcFinset k nT).card = k := by
  have hbij : (srcFinset k nT).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i _
      exact ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
  simpa using hbij

private lemma card_compl_srcFinset {k nT : ℕ} (hk : k ≤ nT) :
    (Finset.univ \ srcFinset k nT).card = nT - k := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_srcFinset hk]

/-- Eq. (12): for $k \le n_\mathrm{T}$, the number of $n$-element subsets
$T \subseteq \{0, \dots, n_\mathrm{T} - 1\}$ containing $h$ source packet indices ($t < k$) is
$\binom{k}{h} \binom{n_\mathrm{T} - k}{n - h}$ for $h \le n$, and $0$ otherwise. -/
theorem card_powersetCard_filter_srcCount {k nT : ℕ} (hk : k ≤ nT) (n h : ℕ) :
    (((Finset.univ : Finset (Fin nT)).powersetCard n).filter
        (fun T ↦ (T ∩ srcFinset k nT).card = h)).card =
      if h ≤ n then k.choose h * (nT - k).choose (n - h) else 0 := by
  split_ifs with hhn
  · have hbij :
        (((Finset.univ : Finset (Fin nT)).powersetCard n).filter
          (fun T ↦ (T ∩ srcFinset k nT).card = h)).card =
        ((srcFinset k nT).powersetCard h ×ˢ
          (Finset.univ \ srcFinset k nT).powersetCard (n - h)).card := by
      refine Finset.card_bij (fun T _ ↦ (T ∩ srcFinset k nT, T \ srcFinset k nT)) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTn, hTh⟩
        have hTcard : T.card = n := (Finset.mem_powersetCard.mp hTn).2
        have hsum : (T ∩ srcFinset k nT).card + (T \ srcFinset k nT).card = T.card :=
          Finset.card_inter_add_card_sdiff T (srcFinset k nT)
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_right, hTh⟩, ⟨?_, ?_⟩⟩
        · intro t ht
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, (Finset.mem_sdiff.mp ht).2⟩
        · dsimp only
          omega
      · intro T₁ _ T₂ _ heq
        have h1 : T₁ ∩ srcFinset k nT = T₂ ∩ srcFinset k nT := congrArg Prod.fst heq
        have h2 : T₁ \ srcFinset k nT = T₂ \ srcFinset k nT := congrArg Prod.snd heq
        ext t
        by_cases ht : t ∈ srcFinset k nT
        · have hm := Finset.ext_iff.mp h1 t
          simp only [Finset.mem_inter, ht, and_true] at hm
          exact hm
        · have hm := Finset.ext_iff.mp h2 t
          simp only [Finset.mem_sdiff, ht, not_false_eq_true, and_true] at hm
          exact hm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
        rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
        rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
        have hdisj : Disjoint p.1 p.2 :=
          Finset.disjoint_left.mpr fun t htA htB ↦
            (Finset.mem_sdiff.mp (hBsub htB)).2 (hAsub htA)
        have hinter : (p.1 ∪ p.2) ∩ srcFinset k nT = p.1 := by
          ext t
          simp only [Finset.mem_inter, Finset.mem_union]
          refine ⟨?_, fun ht ↦ ⟨Or.inl ht, hAsub ht⟩⟩
          rintro ⟨htA | htB, htsrc⟩
          · exact htA
          · exact False.elim ((Finset.mem_sdiff.mp (hBsub htB)).2 htsrc)
        have hsdiff : (p.1 ∪ p.2) \ srcFinset k nT = p.2 := by
          ext t
          simp only [Finset.mem_sdiff, Finset.mem_union]
          refine ⟨?_, fun ht ↦ ⟨Or.inr ht, (Finset.mem_sdiff.mp (hBsub ht)).2⟩⟩
          rintro ⟨htA | htB, hnot⟩
          · exact False.elim (hnot (hAsub htA))
          · exact htB
        refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, ?_⟩, Prod.ext hinter hsdiff⟩
        · rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
        · rw [hinter, hAcard]
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      card_srcFinset hk, card_compl_srcFinset hk]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T hTn hTh
    have hTcard : T.card = n := (Finset.mem_powersetCard.mp hTn).2
    have hle : (T ∩ srcFinset k nT).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    omega

end SystematicPacketSplit

section SystematicSubmatrixReduction

private def srcIndexSet {nT k : ℕ} (T : Finset (Fin nT)) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ ∃ t ∈ T, t.1 = i.1)

private def codIndexSet {nT k : ℕ} (T : Finset (Fin nT)) : Finset (Fin (nT - k)) :=
  Finset.univ.filter (fun j : Fin (nT - k) ↦ ∃ t ∈ T, k ≤ t.1 ∧ t.1 - k = j.1)

private lemma card_srcIndexSet_eq {nT k : ℕ} (T : Finset (Fin nT)) :
    (srcIndexSet (k := k) T).card = (T ∩ srcFinset k nT).card := by
  refine Finset.card_bij (fun i hi ↦ Classical.choose (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
  · intro i hi
    have ht := Classical.choose_spec (Finset.mem_filter.mp hi).2
    exact Finset.mem_inter.mpr ⟨ht.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have ht₁ := Classical.choose_spec (Finset.mem_filter.mp hi₁).2
    have ht₂ := Classical.choose_spec (Finset.mem_filter.mp hi₂).2
    have hv := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro t ht
    rcases Finset.mem_inter.mp ht with ⟨htT, htsrc⟩
    have htk : t.1 < k := (Finset.mem_filter.mp htsrc).2
    refine ⟨⟨t.1, htk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, htT, rfl⟩⟩, ?_⟩
    have hs := Classical.choose_spec (⟨t, htT, rfl⟩ : ∃ s ∈ T, s.1 = t.1)
    exact Fin.ext hs.2

private lemma card_codIndexSet_eq {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT))) :
    (codIndexSet (k := k) T.1).card = n - (T.1 ∩ srcFinset k nT).card := by
  have hTcard : T.1.card = n := (Finset.mem_powersetCard.mp T.2).2
  have hsum : (T.1 ∩ srcFinset k nT).card + (T.1 \ srcFinset k nT).card = T.1.card :=
    Finset.card_inter_add_card_sdiff T.1 (srcFinset k nT)
  have hbij : (codIndexSet (k := k) T.1).card = (T.1 \ srcFinset k nT).card := by
    refine Finset.card_bij (fun j hj ↦ Classical.choose (Finset.mem_filter.mp hj).2) ?_ ?_ ?_
    · intro j hj
      have ht := Classical.choose_spec (Finset.mem_filter.mp hj).2
      refine Finset.mem_sdiff.mpr ⟨ht.1, fun hsrc ↦ ?_⟩
      have hlt := (Finset.mem_filter.mp hsrc).2
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have ht₁ := Classical.choose_spec (Finset.mem_filter.mp hj₁).2
      have ht₂ := Classical.choose_spec (Finset.mem_filter.mp hj₂).2
      have hv := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro t ht
      rcases Finset.mem_sdiff.mp ht with ⟨htT, hnot⟩
      have htk : k ≤ t.1 := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      refine ⟨⟨t.1 - k, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, htT, htk, rfl⟩⟩, ?_⟩
      have hs := Classical.choose_spec
        (⟨t, htT, htk, rfl⟩ : ∃ s ∈ T.1, k ≤ s.1 ∧ s.1 - k = t.1 - k)
      exact Fin.ext (by omega)
  omega

private lemma card_compl_srcIndexSet {nT k : ℕ} (T : Finset (Fin nT)) :
    (Finset.univ \ srcIndexSet (k := k) T).card = k - (T ∩ srcFinset k nT).card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_srcIndexSet_eq]

private lemma card_compl_codIndexSet {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT))) :
    (Finset.univ \ codIndexSet (k := k) T.1).card =
      (nT - k) - (n - (T.1 ∩ srcFinset k nT).card) := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_codIndexSet_eq]

private def finsetSumComplEquiv {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    s ⊕ (Finset.univ \ s : Finset α) ≃ α where
  toFun
    | Sum.inl x => x.1
    | Sum.inr x => x.1
  invFun x :=
    if h : x ∈ s then Sum.inl ⟨x, h⟩
    else Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp [hx]
    · simp [(Finset.mem_sdiff.mp hx).2]
  right_inv x := by
    by_cases h : x ∈ s <;> simp [h]

private noncomputable def colEquivOf {nT k : ℕ} (T : Finset (Fin nT)) :
    Fin (T ∩ srcFinset k nT).card ⊕ Fin (k - (T ∩ srcFinset k nT).card) ≃ Fin k :=
  (Equiv.sumCongr
    ((srcIndexSet (k := k) T).orderIsoOfFin (card_srcIndexSet_eq T)).toEquiv
    ((Finset.univ \ srcIndexSet (k := k) T).orderIsoOfFin
      (card_compl_srcIndexSet T)).toEquiv).trans
    (finsetSumComplEquiv (srcIndexSet (k := k) T))

private noncomputable def rowEquivOf {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT))) :
    Fin (n - (T.1 ∩ srcFinset k nT).card) ⊕
      Fin ((nT - k) - (n - (T.1 ∩ srcFinset k nT).card)) ≃ Fin (nT - k) :=
  (Equiv.sumCongr
    ((codIndexSet (k := k) T.1).orderIsoOfFin (card_codIndexSet_eq T)).toEquiv
    ((Finset.univ \ codIndexSet (k := k) T.1).orderIsoOfFin
      (card_compl_codIndexSet T)).toEquiv).trans
    (finsetSumComplEquiv (codIndexSet (k := k) T.1))

private lemma colEquivOf_inl_mem {nT k : ℕ} (T : Finset (Fin nT))
    (a : Fin (T ∩ srcFinset k nT).card) :
    colEquivOf (k := k) T (Sum.inl a) ∈ srcIndexSet (k := k) T :=
  (((srcIndexSet (k := k) T).orderIsoOfFin (card_srcIndexSet_eq T)) a).2

private lemma colEquivOf_inr_not_mem {nT k : ℕ} (T : Finset (Fin nT))
    (c : Fin (k - (T ∩ srcFinset k nT).card)) :
    colEquivOf (k := k) T (Sum.inr c) ∉ srcIndexSet (k := k) T :=
  (Finset.mem_sdiff.mp
    ((((Finset.univ \ srcIndexSet (k := k) T).orderIsoOfFin
      (card_compl_srcIndexSet T)) c).2)).2

private lemma rowEquivOf_inl_mem {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (b : Fin (n - (T.1 ∩ srcFinset k nT).card)) :
    rowEquivOf (k := k) T (Sum.inl b) ∈ codIndexSet (k := k) T.1 :=
  (((codIndexSet (k := k) T.1).orderIsoOfFin (card_codIndexSet_eq T)) b).2

private lemma rowEquivOf_inr_not_mem {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (d : Fin ((nT - k) - (n - (T.1 ∩ srcFinset k nT).card))) :
    rowEquivOf (k := k) T (Sum.inr d) ∉ codIndexSet (k := k) T.1 :=
  (Finset.mem_sdiff.mp
    ((((Finset.univ \ codIndexSet (k := k) T.1).orderIsoOfFin
      (card_compl_codIndexSet T)) d).2)).2

/-- The $(n - h) \times (k - h)$ residual coded submatrix obtained from $C$ by restricting to
the $n - h$ received coded packet rows and the $k - h$ unreceived source columns. -/
noncomputable def projCodedMatrix {F : Type*} {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (C : Matrix (Fin (nT - k)) (Fin k) F) :
    Matrix (Fin (n - (T.1 ∩ srcFinset k nT).card))
      (Fin (k - (T.1 ∩ srcFinset k nT).card)) F :=
  fun b c ↦ C (rowEquivOf (k := k) T (Sum.inl b)) (colEquivOf (k := k) T.1 (Sum.inr c))

private def extendRightLinearMap {F : Type*} [CommRing F] {h m k : ℕ} (e : Fin h ⊕ Fin m ≃ Fin k) :
    (Fin m → F) →ₗ[F] (Fin k → F) where
  toFun v j := Sum.elim (fun _ ↦ 0) v (e.symm j)
  map_add' u v := by
    ext j
    dsimp only [Pi.add_apply]
    rcases e.symm j with _ | c <;> simp
  map_smul' a v := by
    ext j
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rcases e.symm j with _ | c <;> simp

private lemma extendRightLinearMap_apply_inl {F : Type*} [CommRing F] {h m k : ℕ}
    (e : Fin h ⊕ Fin m ≃ Fin k) (v : Fin m → F) (a : Fin h) :
    extendRightLinearMap e v (e (Sum.inl a)) = 0 := by
  simp [extendRightLinearMap]

private lemma extendRightLinearMap_apply_inr {F : Type*} [CommRing F] {h m k : ℕ}
    (e : Fin h ⊕ Fin m ≃ Fin k) (v : Fin m → F) (c : Fin m) :
    extendRightLinearMap e v (e (Sum.inr c)) = v c := by
  simp [extendRightLinearMap]

private lemma extendRightLinearMap_injective {F : Type*} [CommRing F] {h m k : ℕ}
    (e : Fin h ⊕ Fin m ≃ Fin k) :
    Function.Injective (extendRightLinearMap (F := F) e) := by
  intro u v huv
  ext c
  have h := congrFun huv (e (Sum.inr c))
  simpa [extendRightLinearMap_apply_inr] using h

private lemma rowSpace_sysReceivedMatrix_eq_sup {F : Type*} [Field F] {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (C : Matrix (Fin (nT - k)) (Fin k) F) :
    rowSpace (sysReceivedMatrix T C) =
      Submodule.span F
          (Set.range (fun a ↦ unitVec F k (colEquivOf (k := k) T.1 (Sum.inl a)))) ⊔
        (rowSpace (projCodedMatrix T C)).map
          (extendRightLinearMap (colEquivOf (k := k) T.1)) := by
  let eC := colEquivOf (k := k) T.1
  let eR := rowEquivOf (k := k) T
  let S_unit := Submodule.span F (Set.range (fun a ↦ unitVec F k (eC (Sum.inl a))))
  let ι := extendRightLinearMap (F := F) eC
  change rowSpace (sysReceivedMatrix T C) = S_unit ⊔ (rowSpace (projCodedMatrix T C)).map ι
  have hrow_decomp :
      ∀ b : Fin (n - (T.1 ∩ srcFinset k nT).card),
        C (eR (Sum.inl b)) =
          (∑ a : Fin (T.1 ∩ srcFinset k nT).card,
            C (eR (Sum.inl b)) (eC (Sum.inl a)) • unitVec F k (eC (Sum.inl a))) +
          ι (projCodedMatrix T C b) := by
    intro b
    ext j
    have hj_eq : eC (eC.symm j) = j := eC.apply_symm_apply j
    rcases hx : eC.symm j with a₀ | c₀
    · have hj_val : j = eC (Sum.inl a₀) := by rw [← hj_eq, hx]
      rw [hj_val]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
      have hι : ι (projCodedMatrix T C b) (eC (Sum.inl a₀)) = 0 :=
        extendRightLinearMap_apply_inl eC (projCodedMatrix T C b) a₀
      rw [hι, add_zero, Finset.sum_eq_single a₀]
      · simp
      · intro a _ hne
        have hne' : eC (Sum.inl a₀) ≠ eC (Sum.inl a) := fun h ↦
          hne (Sum.inl.inj (eC.injective h.symm))
        simp [hne']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ a₀))
    · have hj_val : j = eC (Sum.inr c₀) := by rw [← hj_eq, hx]
      rw [hj_val]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
      have hι : ι (projCodedMatrix T C b) (eC (Sum.inr c₀)) =
          C (eR (Sum.inl b)) (eC (Sum.inr c₀)) :=
        extendRightLinearMap_apply_inr eC (projCodedMatrix T C b) c₀
      have hzero :
          (∑ a : Fin (T.1 ∩ srcFinset k nT).card,
            C (eR (Sum.inl b)) (eC (Sum.inl a)) *
              if eC (Sum.inr c₀) = eC (Sum.inl a) then (1 : F) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : eC (Sum.inr c₀) ≠ eC (Sum.inl a) := fun h ↦ nomatch eC.injective h
        simp [hne]
      rw [hzero, zero_add, hι]
  refine le_antisymm ?_ ?_
  · rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    let t := T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 r
    have ht_mem : t ∈ T.1 := Finset.orderEmbOfFin_mem _ _ _
    by_cases htk : t.1 < k
    · have hrow : sysReceivedMatrix T C r = unitVec F k ⟨t.1, htk⟩ := by
        rw [sysReceivedMatrix_def]
        exact sysCodingMatrix_row_of_lt C t htk
      rw [hrow]
      have hi_mem : (⟨t.1, htk⟩ : Fin k) ∈ srcIndexSet (k := k) T.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht_mem, rfl⟩⟩
      rcases hx : eC.symm ⟨t.1, htk⟩ with a | c
      · have heq : (⟨t.1, htk⟩ : Fin k) = eC (Sum.inl a) := by
          rw [← eC.apply_symm_apply ⟨t.1, htk⟩, hx]
        rw [heq]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)
      · have hnot := colEquivOf_inr_not_mem (k := k) T.1 c
        have heq : (⟨t.1, htk⟩ : Fin k) = eC (Sum.inr c) := by
          rw [← eC.apply_symm_apply ⟨t.1, htk⟩, hx]
        rw [heq] at hi_mem
        exact False.elim (hnot hi_mem)
    · have htk' : k ≤ t.1 := not_lt.mp htk
      have hrow : sysReceivedMatrix T C r = C ⟨t.1 - k, by omega⟩ := by
        rw [sysReceivedMatrix_def]
        exact sysCodingMatrix_row_of_ge C t htk'
      rw [hrow]
      have hj_mem : (⟨t.1 - k, by omega⟩ : Fin (nT - k)) ∈ codIndexSet (k := k) T.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht_mem, htk', rfl⟩⟩
      rcases hy : eR.symm ⟨t.1 - k, by omega⟩ with b | d
      · have heq : (⟨t.1 - k, by omega⟩ : Fin (nT - k)) = eR (Sum.inl b) := by
          rw [← eR.apply_symm_apply ⟨t.1 - k, by omega⟩, hy]
        rw [heq, hrow_decomp b]
        refine Submodule.add_mem_sup
          (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
          (Submodule.mem_map_of_mem (row_mem_rowSpace (projCodedMatrix T C) b))
      · have hnot := rowEquivOf_inr_not_mem (k := k) T d
        have heq : (⟨t.1 - k, by omega⟩ : Fin (nT - k)) = eR (Sum.inr d) := by
          rw [← eR.apply_symm_apply ⟨t.1 - k, by omega⟩, hy]
        rw [heq] at hj_mem
        exact False.elim (hnot hj_mem)
  · have hunit_mem : ∀ a : Fin (T.1 ∩ srcFinset k nT).card,
        unitVec F k (eC (Sum.inl a)) ∈ rowSpace (sysReceivedMatrix T C) := fun a ↦ by
      rcases (Finset.mem_filter.mp (colEquivOf_inl_mem (k := k) T.1 a)).2 with ⟨t, ht_mem, hti⟩
      have hmem_range :
          t ∈ Set.range (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2) := by
        rw [Finset.range_orderEmbOfFin]
        exact ht_mem
      rcases hmem_range with ⟨r, hr⟩
      have htk : t.1 < k := by omega
      have hrow : sysReceivedMatrix T C r = unitVec F k (eC (Sum.inl a)) := by
        have hrow' : sysReceivedMatrix T C r = unitVec F k ⟨t.1, htk⟩ := by
          change sysCodingMatrix k nT C
            (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 r) = _
          rw [hr]
          exact sysCodingMatrix_row_of_lt C t htk
        have heq : (⟨t.1, htk⟩ : Fin k) = eC (Sum.inl a) := Fin.ext hti
        rw [hrow', heq]
      rw [← hrow]
      exact row_mem_rowSpace (sysReceivedMatrix T C) r
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hunit_mem a
    · rw [Submodule.map_le_iff_le_comap, rowSpace_def, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      change ι (projCodedMatrix T C b) ∈ rowSpace (sysReceivedMatrix T C)
      rcases (Finset.mem_filter.mp (rowEquivOf_inl_mem (k := k) T b)).2 with
        ⟨t, ht_mem, htk, htj⟩
      have hmem_range :
          t ∈ Set.range (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2) := by
        rw [Finset.range_orderEmbOfFin]
        exact ht_mem
      rcases hmem_range with ⟨r, hr⟩
      have hrow : sysReceivedMatrix T C r = C (eR (Sum.inl b)) := by
        have hrow' : sysReceivedMatrix T C r = C ⟨t.1 - k, by omega⟩ := by
          change sysCodingMatrix k nT C
            (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 r) = _
          rw [hr]
          exact sysCodingMatrix_row_of_ge C t htk
        have heq : (⟨t.1 - k, by omega⟩ : Fin (nT - k)) = eR (Sum.inl b) := Fin.ext htj
        rw [hrow', heq]
      have hC_mem : C (eR (Sum.inl b)) ∈ rowSpace (sysReceivedMatrix T C) := by
        rw [← hrow]
        exact row_mem_rowSpace (sysReceivedMatrix T C) r
      have hdiff : ι (projCodedMatrix T C b) =
          C (eR (Sum.inl b)) -
            (∑ a : Fin (T.1 ∩ srcFinset k nT).card,
              C (eR (Sum.inl b)) (eC (Sum.inl a)) • unitVec F k (eC (Sum.inl a))) :=
        eq_sub_of_add_eq' (hrow_decomp b).symm
      rw [hdiff]
      exact Submodule.sub_mem _ hC_mem
        (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hunit_mem a))

private lemma disjoint_sysReceived_submodules {F : Type*} [Field F] {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (C : Matrix (Fin (nT - k)) (Fin k) F) :
    Disjoint
      (Submodule.span F
        (Set.range (fun a ↦ unitVec F k (colEquivOf (k := k) T.1 (Sum.inl a)))))
      ((rowSpace (projCodedMatrix T C)).map
        (extendRightLinearMap (colEquivOf (k := k) T.1))) := by
  rw [Submodule.disjoint_def]
  intro v hv1 hv2
  rcases Submodule.mem_map.mp hv2 with ⟨w, _, rfl⟩
  have hw_zero : w = 0 := by
    ext c
    have hle :
        Submodule.span F
            (Set.range (fun a ↦ unitVec F k (colEquivOf (k := k) T.1 (Sum.inl a)))) ≤
          LinearMap.ker (LinearMap.proj (colEquivOf (k := k) T.1 (Sum.inr c))) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, unitVec_apply,
        ite_eq_right_iff]
      intro hEq
      exact nomatch (colEquivOf (k := k) T.1).injective hEq
    have h0 := hle hv1
    simp only [LinearMap.mem_ker, LinearMap.proj_apply, extendRightLinearMap_apply_inr] at h0
    exact h0
  simp [hw_zero]

/-- Rank decomposition for systematic RLNC: if $T$ contains $h = |T \cap \{0, \dots, k - 1\}|$
source packets, then $\mathrm{rank}(\mathbf{M}_T) = h + \mathrm{rank}(\mathbf{M}')$, where
$\mathbf{M}'$ is the $(n - h) \times (k - h)$ submatrix of received coded packets restricted to
unreceived source columns. -/
theorem sysReceived_rank_eq_add {F : Type*} [Field F] {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (C : Matrix (Fin (nT - k)) (Fin k) F) :
    (sysReceivedMatrix T C).rank =
      (T.1 ∩ srcFinset k nT).card + (projCodedMatrix T C).rank := by
  rw [← finrank_rowSpace_eq_rank, ← finrank_rowSpace_eq_rank,
    rowSpace_sysReceivedMatrix_eq_sup T C]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F
      (Set.range (fun a ↦ unitVec F k (colEquivOf (k := k) T.1 (Sum.inl a)))))
    ((rowSpace (projCodedMatrix T C)).map
      (extendRightLinearMap (colEquivOf (k := k) T.1)))
  rw [(disjoint_sysReceived_submodules T C).eq_bot, finrank_bot, add_zero] at hdim
  have hli :
      LinearIndependent F (fun a ↦ unitVec F k (colEquivOf (k := k) T.1 (Sum.inl a))) :=
    (linearIndependent_unitVec k).comp _
      ((colEquivOf (k := k) T.1).injective.comp Sum.inl_injective)
  have hmap :
      Module.finrank F
          ((rowSpace (projCodedMatrix T C)).map
            (extendRightLinearMap (colEquivOf (k := k) T.1))) =
        Module.finrank F (rowSpace (projCodedMatrix T C)) := by
    let e := LinearEquiv.ofInjective (extendRightLinearMap (F := F) (colEquivOf (k := k) T.1))
      (extendRightLinearMap_injective (colEquivOf (k := k) T.1))
    have hmap' :
        (rowSpace (projCodedMatrix T C)).map
            (extendRightLinearMap (F := F) (colEquivOf (k := k) T.1)) =
          ((rowSpace (projCodedMatrix T C)).map (e : _ →ₗ[F] _)).map
            (LinearMap.range
              (extendRightLinearMap (F := F) (colEquivOf (k := k) T.1))).subtype := by
      ext v
      simp only [Submodule.mem_map, Submodule.coe_subtype]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e w, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
    rw [hmap', Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
  rw [hdim, finrank_span_eq_card hli, Fintype.card_fin, hmap]

/-- Recovered packet index decomposition for systematic RLNC: if $T$ contains
$h = |T \cap \{0, \dots, k - 1\}|$ source packets, then
$|X(\mathbf{M}_T)| = h + |X(\mathbf{M}')|$. -/
theorem card_recoveredIndices_sysReceived_eq_add {F : Type*} [Field F] {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (C : Matrix (Fin (nT - k)) (Fin k) F) :
    (recoveredIndices (sysReceivedMatrix T C)).card =
      (T.1 ∩ srcFinset k nT).card + (recoveredIndices (projCodedMatrix T C)).card := by
  let eC := colEquivOf (k := k) T.1
  let embR : Fin (k - (T.1 ∩ srcFinset k nT).card) ↪ Fin k :=
    ⟨fun c ↦ eC (Sum.inr c), eC.injective.comp Sum.inr_injective⟩
  have heq :
      recoveredIndices (sysReceivedMatrix T C) =
        srcIndexSet (k := k) T.1 ∪ (recoveredIndices (projCodedMatrix T C)).map embR := by
    ext i
    rw [mem_recoveredIndices_iff, Finset.mem_union, Finset.mem_map,
      rowSpace_sysReceivedMatrix_eq_sup T C]
    rcases hx : eC.symm i with a | c
    · have hi_val : i = eC (Sum.inl a) := by rw [← eC.apply_symm_apply i, hx]
      have hi_src : i ∈ srcIndexSet (k := k) T.1 := by
        rw [hi_val]
        exact colEquivOf_inl_mem (k := k) T.1 a
      refine ⟨fun _ ↦ Or.inl hi_src, fun _ ↦ ?_⟩
      rw [hi_val]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)
    · have hi_val : i = eC (Sum.inr c) := by rw [← eC.apply_symm_apply i, hx]
      have hi_not : i ∉ srcIndexSet (k := k) T.1 := by
        rw [hi_val]
        exact colEquivOf_inr_not_mem (k := k) T.1 c
      simp only [hi_not, false_or, embR, Function.Embedding.coeFn_mk]
      constructor
      · intro hmem
        rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
        rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
        have hu_zero : ∀ c' : Fin (k - (T.1 ∩ srcFinset k nT).card),
            u (eC (Sum.inr c')) = 0 := fun c' ↦ by
          have hle :
              Submodule.span F (Set.range (fun a ↦ unitVec F k (eC (Sum.inl a)))) ≤
                LinearMap.ker (LinearMap.proj (eC (Sum.inr c'))) := by
            rw [Submodule.span_le]
            rintro _ ⟨a, rfl⟩
            simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, unitVec_apply,
              ite_eq_right_iff]
            intro hEq
            exact nomatch eC.injective hEq
          exact hle hu
        have hw_eq : w = unitVec F _ c := by
          ext c'
          have h := congrFun huv (eC (Sum.inr c'))
          simp only [Pi.add_apply, hu_zero c', zero_add, unitVec_apply, hi_val] at h
          have hι : extendRightLinearMap eC w (eC (Sum.inr c')) = w c' :=
            extendRightLinearMap_apply_inr eC w c'
          rw [hι] at h
          by_cases hcc : c' = c
          · subst hcc; simpa using h
          · have hne : eC (Sum.inr c') ≠ eC (Sum.inr c) := fun hEq ↦
              hcc (Sum.inr.inj (eC.injective hEq))
            rw [ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq hne)] at h
            rw [h, unitVec_apply, ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq hcc)]
        refine ⟨c, (mem_recoveredIndices_iff _ c).mpr ?_, hi_val.symm⟩
        rwa [← hw_eq]
      · rintro ⟨c', hc', hEq⟩
        have hcc : c' = c := Sum.inr.inj (eC.injective (hEq.trans hi_val))
        subst hcc
        have hunit :
            extendRightLinearMap (F := F) eC (unitVec F _ c') =
              unitVec F k (eC (Sum.inr c')) := by
          ext j
          rcases hy : eC.symm j with a | d
          · have hj_val : j = eC (Sum.inl a) := by rw [← eC.apply_symm_apply j, hy]
            have hne : eC (Sum.inl a) ≠ eC (Sum.inr c') := fun hEq' ↦
              nomatch eC.injective hEq'
            rw [hj_val, extendRightLinearMap_apply_inl, unitVec_apply,
              ite_eq_right_iff.mpr (fun hEq' ↦ absurd hEq' hne)]
          · have hj_val : j = eC (Sum.inr d) := by rw [← eC.apply_symm_apply j, hy]
            rw [hj_val, extendRightLinearMap_apply_inr, unitVec_apply, unitVec_apply]
            by_cases hdc : d = c'
            · subst hdc; simp
            · have hne : eC (Sum.inr d) ≠ eC (Sum.inr c') := fun hEq' ↦
                hdc (Sum.inr.inj (eC.injective hEq'))
              rw [ite_eq_right_iff.mpr (fun hEq' ↦ absurd hEq' hdc),
                ite_eq_right_iff.mpr (fun hEq' ↦ absurd hEq' hne)]
        rw [hi_val, ← hunit]
        exact Submodule.mem_sup_right
          (Submodule.mem_map_of_mem ((mem_recoveredIndices_iff _ c').mp hc'))
  have hdisj :
      Disjoint (srcIndexSet (k := k) T.1) ((recoveredIndices (projCodedMatrix T C)).map embR) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_map.mp hi2 with ⟨c, _, rfl⟩
    exact colEquivOf_inr_not_mem (k := k) T.1 c hi1
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, card_srcIndexSet_eq]

private noncomputable def fiberOfProjCoded {F : Type*} {nT n k : ℕ}
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (M' : Matrix (Fin (n - (T.1 ∩ srcFinset k nT).card))
      (Fin (k - (T.1 ∩ srcFinset k nT).card)) F) :
    { C : Matrix (Fin (nT - k)) (Fin k) F // projCodedMatrix T C = M' } ≃
      (Fin (n - (T.1 ∩ srcFinset k nT).card) → Fin (T.1 ∩ srcFinset k nT).card → F) ×
      (Fin ((nT - k) - (n - (T.1 ∩ srcFinset k nT).card)) →
        Fin (T.1 ∩ srcFinset k nT).card → F) ×
      (Fin ((nT - k) - (n - (T.1 ∩ srcFinset k nT).card)) →
        Fin (k - (T.1 ∩ srcFinset k nT).card) → F) where
  toFun C :=
    (fun b a ↦ C.1 (rowEquivOf (k := k) T (Sum.inl b)) (colEquivOf (k := k) T.1 (Sum.inl a)),
     fun e a ↦ C.1 (rowEquivOf (k := k) T (Sum.inr e)) (colEquivOf (k := k) T.1 (Sum.inl a)),
     fun e d ↦ C.1 (rowEquivOf (k := k) T (Sum.inr e)) (colEquivOf (k := k) T.1 (Sum.inr d)))
  invFun g :=
    ⟨fun r c ↦
      Sum.elim
        (fun b ↦ Sum.elim (g.1 b) (M' b) ((colEquivOf (k := k) T.1).symm c))
        (fun e ↦ Sum.elim (g.2.1 e) (g.2.2 e) ((colEquivOf (k := k) T.1).symm c))
        ((rowEquivOf (k := k) T).symm r),
      by
        ext b d
        simp [projCodedMatrix]⟩
  left_inv C := by
    refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
    have hr_eq : rowEquivOf (k := k) T ((rowEquivOf (k := k) T).symm r) = r :=
      (rowEquivOf (k := k) T).apply_symm_apply r
    have hc_eq : colEquivOf (k := k) T.1 ((colEquivOf (k := k) T.1).symm c) = c :=
      (colEquivOf (k := k) T.1).apply_symm_apply c
    dsimp only
    rcases hr : (rowEquivOf (k := k) T).symm r with b | e <;>
      rcases hc : (colEquivOf (k := k) T.1).symm c with a | d
    · simp only [Sum.elim_inl]
      have hr' : rowEquivOf (k := k) T (Sum.inl b) = r := by rw [← hr, hr_eq]
      have hc' : colEquivOf (k := k) T.1 (Sum.inl a) = c := by rw [← hc, hc_eq]
      rw [hr', hc']
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hM : M' b d = C.1 (rowEquivOf (k := k) T (Sum.inl b))
          (colEquivOf (k := k) T.1 (Sum.inr d)) :=
        congrFun (congrFun C.2.symm b) d
      have hr' : rowEquivOf (k := k) T (Sum.inl b) = r := by rw [← hr, hr_eq]
      have hc' : colEquivOf (k := k) T.1 (Sum.inr d) = c := by rw [← hc, hc_eq]
      rw [hM, hr', hc']
    · simp only [Sum.elim_inr, Sum.elim_inl]
      have hr' : rowEquivOf (k := k) T (Sum.inr e) = r := by rw [← hr, hr_eq]
      have hc' : colEquivOf (k := k) T.1 (Sum.inl a) = c := by rw [← hc, hc_eq]
      rw [hr', hc']
    · simp only [Sum.elim_inr]
      have hr' : rowEquivOf (k := k) T (Sum.inr e) = r := by rw [← hr, hr_eq]
      have hc' : colEquivOf (k := k) T.1 (Sum.inr d) = c := by rw [← hc, hc_eq]
      rw [hr', hc']
  right_inv g := by
    rcases g with ⟨g1, g2, g3⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · ext b a; simp
    · ext e a; simp
    · ext e d; simp

/-- Uniform fiber cardinality of the submatrix projection `projCodedMatrix T` from
$(n_\mathrm{T} - k) \times k$ coded matrices to $(n - h) \times (k - h)$ residual coded
matrices. -/
theorem natCard_projCodedMatrix_fiber {F : Type*} [Fintype F] {nT n k : ℕ}
    (hk : k ≤ nT) (_hnnT : n ≤ nT)
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)))
    (M' : Matrix (Fin (n - (T.1 ∩ srcFinset k nT).card))
      (Fin (k - (T.1 ∩ srcFinset k nT).card)) F) :
    Nat.card { C : Matrix (Fin (nT - k)) (Fin k) F // projCodedMatrix T C = M' } =
      Fintype.card F ^
        ((nT - k) * k -
          (n - (T.1 ∩ srcFinset k nT).card) * (k - (T.1 ∩ srcFinset k nT).card)) := by
  rw [Nat.card_congr (fiberOfProjCoded T M')]
  set h := (T.1 ∩ srcFinset k nT).card
  have hsum : (T.1 ∩ srcFinset k nT).card + (T.1 \ srcFinset k nT).card = T.1.card :=
    Finset.card_inter_add_card_sdiff T.1 (srcFinset k nT)
  have hTcard : T.1.card = n := (Finset.mem_powersetCard.mp T.2).2
  have hcod_le : (T.1 \ srcFinset k nT).card ≤ (Finset.univ \ srcFinset k nT).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  rw [card_compl_srcFinset hk] at hcod_le
  have hsrc_le : h ≤ k := by
    have hle : (T.1 ∩ srcFinset k nT).card ≤ (srcFinset k nT).card :=
      Finset.card_le_card Finset.inter_subset_right
    rwa [card_srcFinset hk] at hle
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1
  have h1 : n - h ≤ nT - k := by omega
  have h2 : h * (n - h) + (h * (nT - k - (n - h)) + (k - h) * (nT - k - (n - h))) +
      (k - h) * (n - h) = (nT - k) * k := by
    calc
      h * (n - h) + (h * (nT - k - (n - h)) + (k - h) * (nT - k - (n - h))) +
          (k - h) * (n - h)
        = (h + (k - h)) * (n - h) + (h + (k - h)) * (nT - k - (n - h)) := by ring
      _ = (h + (k - h)) * ((n - h) + (nT - k - (n - h))) := by ring
      _ = k * (nT - k) := by rw [Nat.add_sub_of_le hsrc_le, Nat.add_sub_of_le h1]
      _ = (nT - k) * k := Nat.mul_comm k (nT - k)
  rw [← h2, Nat.mul_comm (k - h) (n - h), Nat.add_sub_cancel_right]

end SystematicSubmatrixReduction

section SystematicFormula

private lemma card_sys_fixed_T_rank_and_recovered {F : Type*} [Field F] [Fintype F]
    {nT n k : ℕ} (hk : k ≤ nT) (hnnT : n ≤ nT)
    (T : Finset.powersetCard n (Finset.univ : Finset (Fin nT))) (r x : ℕ) :
    Nat.card { C : Matrix (Fin (nT - k)) (Fin k) F //
        (sysReceivedMatrix T C).rank = r ∧
          x ≤ (recoveredIndices (sysReceivedMatrix T C)).card } =
      if (T.1 ∩ srcFinset k nT).card ≤ r then
        Fintype.card F ^
            ((nT - k) * k -
              (n - (T.1 ∩ srcFinset k nT).card) * (k - (T.1 ∩ srcFinset k nT).card)) *
          Nat.card { M' : Matrix (Fin (n - (T.1 ∩ srcFinset k nT).card))
              (Fin (k - (T.1 ∩ srcFinset k nT).card)) F //
            M'.rank = r - (T.1 ∩ srcFinset k nT).card ∧
              max 0 (x - (T.1 ∩ srcFinset k nT).card) ≤ (recoveredIndices M').card }
      else 0 := by
  classical
  set h := (T.1 ∩ srcFinset k nT).card
  split_ifs with hhr
  · let sC := Finset.univ.filter (fun C : Matrix (Fin (nT - k)) (Fin k) F ↦
      (sysReceivedMatrix T C).rank = r ∧ x ≤ (recoveredIndices (sysReceivedMatrix T C)).card)
    let tM := Finset.univ.filter (fun M' : Matrix (Fin (n - h)) (Fin (k - h)) F ↦
      M'.rank = r - h ∧ max 0 (x - h) ≤ (recoveredIndices M').card)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change sC.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f := projCodedMatrix T) (t := tM)]
    · have hsum :
          ∑ M' ∈ tM, (sC.filter (fun C ↦ projCodedMatrix T C = M')).card =
          ∑ _M' ∈ tM, Fintype.card F ^ ((nT - k) * k - (n - h) * (k - h)) := by
        refine Finset.sum_congr rfl fun M' hM' ↦ ?_
        have hM'p := (Finset.mem_filter.mp hM').2
        have hfilt :
            sC.filter (fun C ↦ projCodedMatrix T C = M') =
            Finset.univ.filter (fun C : Matrix (Fin (nT - k)) (Fin k) F ↦
              projCodedMatrix T C = M') := by
          ext C
          simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hC ↦ hC.2, fun hC ↦ ⟨⟨?_, ?_⟩, hC⟩⟩
          · rw [sysReceived_rank_eq_add T C, hC, hM'p.1]; omega
          · rw [card_recoveredIndices_sysReceived_eq_add T C, hC]
            have hle : max 0 (x - h) ≤ (recoveredIndices M').card := hM'p.2
            omega
        rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          natCard_projCodedMatrix_fiber hk hnnT T M']
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    · intro C hC
      have hCp := (Finset.mem_filter.mp hC).2
      rw [sysReceived_rank_eq_add T C, card_recoveredIndices_sysReceived_eq_add T C] at hCp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨by omega, by omega⟩⟩)
  · have hemp :
        IsEmpty { C : Matrix (Fin (nT - k)) (Fin k) F //
          (sysReceivedMatrix T C).rank = r ∧
            x ≤ (recoveredIndices (sysReceivedMatrix T C)).card } :=
      ⟨fun C ↦ by
        have h1 := C.2.1
        rw [sysReceived_rank_eq_add T C.1] at h1
        omega⟩
    rw [Nat.card_of_isEmpty]

private lemma prod_sub_pow_ne_zero_sys (F : Type*) [Field F] [Fintype F] {m r : ℕ} (hrm : r ≤ m) :
    (∏ i ∈ Finset.range r, ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ i)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hir : i < r := Finset.mem_range.mp hi
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  exact sub_ne_zero.mpr (pow_lt_pow_right₀ hq (hir.trans_le hrm)).ne'

private lemma qBinom_nat_pos_cast_sys {q k r : ℕ} (hrk : r ≤ k) :
    qBinom (q : ℝ) k r ≠ 0 := by
  have hcast : ((qBinom q k r : ℕ) : ℝ) = qBinom (q : ℝ) k r := by
    simpa using RingHom.map_qBinom (Nat.castRingHom ℝ) q k r
  rw [← hcast]
  exact_mod_cast (Nat.qBinom_pos q hrk).ne'

private lemma natCast_qBinom_sys (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℝ) = qBinom (q : ℝ) n k := by
  simpa using RingHom.map_qBinom (Nat.castRingHom ℝ) q n k

/-- **Proposition 2** (Eq. (11)): if $k$ source packets and
$n_\mathrm{T} - k$ uniformly random linear combinations of those $k$ source packets are
transmitted ($k \le n_\mathrm{T}$), the probability that a receiving node recovers at least
$x \le k$ source packets from $n \le n_\mathrm{T}$ received packets is given by `sysFormula`. -/
theorem sysProbAtLeast_eq_formula (F : Type*) [Field F] [Fintype F] {nT n k x : ℕ}
    (hk : k ≤ nT) (hnnT : n ≤ nT) (_hxk : x ≤ k) :
    sysProbAtLeast F nT n k x = sysFormula (Fintype.card F) nT n k x := by
  classical
  rw [sysProbAtLeast_def, sysFormula_def]
  let P_all := (Finset.univ : Finset (Fin nT)).powersetCard n
  let Ω := Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ×
    Matrix (Fin (nT - k)) (Fin k) F
  have hpart_r :
      Nat.card { p : Ω // x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } =
      ∑ r ∈ Finset.Icc x (min n k),
        Nat.card { p : Ω //
          (sysReceivedMatrix p.1 p.2).rank = r ∧
            x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } := by
    let s0 := Finset.univ.filter (fun p : Ω ↦
      x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change s0.card = _
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : Ω ↦ (sysReceivedMatrix p.1 p.2).rank) (t := Finset.Icc x (min n k))]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext p
      simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨hp'.trans (card_recoveredIndices_le_rank _), le_min ?_ ?_⟩)
      · simpa [Fintype.card_fin] using (sysReceivedMatrix p.1 p.2).rank_le_height
      · simpa [Fintype.card_fin] using (sysReceivedMatrix p.1 p.2).rank_le_width
  change ((Nat.card { p : Ω //
      x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } : ℕ) : ℝ) / _ = _
  rw [hpart_r, Nat.cast_sum, div_eq_mul_inv,
    mul_comm _ (((nT.choose n : ℝ) * (Fintype.card F : ℝ) ^ ((nT - k) * k))⁻¹),
    Finset.mul_sum, one_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hxr : x ≤ r := (Finset.mem_Icc.mp hr).1
  have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2.trans (min_le_left n k)
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2.trans (min_le_right n k)
  have hpart_h :
      Nat.card { p : Ω //
        (sysReceivedMatrix p.1 p.2).rank = r ∧
          x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } =
      ∑ h ∈ Finset.Icc (max 0 (n + k - nT)) r,
        Nat.card { p : Ω //
          ((sysReceivedMatrix p.1 p.2).rank = r ∧
            x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card) ∧
          (p.1.1 ∩ srcFinset k nT).card = h } := by
    let sr := Finset.univ.filter (fun p : Ω ↦
      (sysReceivedMatrix p.1 p.2).rank = r ∧
        x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change sr.card = _
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : Ω ↦ (p.1.1 ∩ srcFinset k nT).card)
      (t := Finset.Icc (max 0 (n + k - nT)) r)]
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext p
      simp only [sr, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
      · have hTcard : p.1.1.card = n := (Finset.mem_powersetCard.mp p.1.2).2
        have hsum : (p.1.1 ∩ srcFinset k nT).card + (p.1.1 \ srcFinset k nT).card = p.1.1.card :=
          Finset.card_inter_add_card_sdiff p.1.1 (srcFinset k nT)
        have hcod_le : (p.1.1 \ srcFinset k nT).card ≤ (Finset.univ \ srcFinset k nT).card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
        rw [card_compl_srcFinset hk] at hcod_le
        have hmin_ge : n + k - nT ≤ (p.1.1 ∩ srcFinset k nT).card := by omega
        exact Nat.max_le.mpr ⟨Nat.zero_le _, hmin_ge⟩
      · have h1 := hp'.1
        rw [sysReceived_rank_eq_add p.1 p.2] at h1
        have hle : (p.1.1 ∩ srcFinset k nT).card ≤ r := by omega
        exact hle
  rw [hpart_h, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hh_min : max 0 (n + k - nT) ≤ h := (Finset.mem_Icc.mp hh).1
  have hhr : h ≤ r := (Finset.mem_Icc.mp hh).2
  have hhn : h ≤ n := hhr.trans hrn
  have hhk : h ≤ k := hhr.trans hrk
  have hfiber_T :
      Nat.card { p : Ω //
        ((sysReceivedMatrix p.1 p.2).rank = r ∧
          x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card) ∧
        (p.1.1 ∩ srcFinset k nT).card = h } =
      k.choose h * (nT - k).choose (n - h) *
        (Fintype.card F ^ ((nT - k) * k - (n - h) * (k - h)) *
          Nat.card { M' : Matrix (Fin (n - h)) (Fin (k - h)) F //
            M'.rank = r - h ∧ max 0 (x - h) ≤ (recoveredIndices M').card }) := by
    let srh := Finset.univ.filter (fun p : Ω ↦
      ((sysReceivedMatrix p.1 p.2).rank = r ∧
        x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card) ∧
      (p.1.1 ∩ srcFinset k nT).card = h)
    let tT := (P_all.filter (fun T ↦ (T ∩ srcFinset k nT).card = h)).attach.image
      (fun T ↦ (⟨T.1, (Finset.mem_filter.mp T.2).1⟩ :
        Finset.powersetCard n (Finset.univ : Finset (Fin nT))))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change srh.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Ω ↦ p.1) (t := tT)]
    · have hsum_T :
          ∑ T ∈ tT, (srh.filter (fun p ↦ p.1 = T)).card =
          ∑ _T ∈ tT,
            (Fintype.card F ^ ((nT - k) * k - (n - h) * (k - h)) *
              Nat.card { M' : Matrix (Fin (n - h)) (Fin (k - h)) F //
                M'.rank = r - h ∧ max 0 (x - h) ≤ (recoveredIndices M').card }) := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rcases Finset.mem_image.mp hT with ⟨T₀, _, rfl⟩
        have hTh : (T₀.1 ∩ srcFinset k nT).card = h := (Finset.mem_filter.mp T₀.2).2
        let Tsub : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) :=
          ⟨T₀.1, (Finset.mem_filter.mp T₀.2).1⟩
        have hbij_C :
            (srh.filter (fun p ↦ p.1 = Tsub)).card =
            Nat.card { C : Matrix (Fin (nT - k)) (Fin k) F //
              (sysReceivedMatrix Tsub C).rank = r ∧
                x ≤ (recoveredIndices (sysReceivedMatrix Tsub C)).card } := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hp0 := (Finset.mem_filter.mp hp'.1).2
            rw [hp'.2] at hp0
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0.1⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext (h1.trans h2.symm) heq
          · intro C hC
            exact ⟨(Tsub, C), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(Finset.mem_filter.mp hC).2, hTh⟩⟩,
                rfl⟩, rfl⟩
        change (srh.filter (fun p ↦ p.1 = Tsub)).card = _
        rw [hbij_C, card_sys_fixed_T_rank_and_recovered hk hnnT Tsub r x]
        have hTh' : (Tsub.1 ∩ srcFinset k nT).card = h := hTh
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hTh' ▸ hhr) hn)]
        congr 1
        · congr 1; rw [hTh']
        · have hsub_eq :
              { M' : Matrix (Fin (n - (Tsub.1 ∩ srcFinset k nT).card))
                  (Fin (k - (Tsub.1 ∩ srcFinset k nT).card)) F //
                M'.rank = r - (Tsub.1 ∩ srcFinset k nT).card ∧
                  max 0 (x - (Tsub.1 ∩ srcFinset k nT).card) ≤ (recoveredIndices M').card } =
              { M' : Matrix (Fin (n - h)) (Fin (k - h)) F //
                M'.rank = r - h ∧ max 0 (x - h) ≤ (recoveredIndices M').card } := by
            rw [hTh']
          rw [hsub_eq]
      rw [hsum_T, Finset.sum_const, smul_eq_mul, Finset.card_image_of_injective,
        Finset.card_attach, card_powersetCard_filter_srcCount hk n h,
        ite_eq_left_iff.mpr (fun hn ↦ absurd hhn hn)]
      intro a b hab
      exact Subtype.ext
        (congrArg (fun T : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ↦ T.1) hab)
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [tT, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨p.1.1, Finset.mem_filter.mpr ⟨p.1.2, hp'.2⟩, rfl⟩
  have hinner_eval :
      ((Nat.card { M' : Matrix (Fin (n - h)) (Fin (k - h)) F //
          M'.rank = r - h ∧ max 0 (x - h) ≤ (recoveredIndices M').card } : ℕ) : ℝ) =
      (∏ l ∈ Finset.range (r - h),
          ((Fintype.card F : ℝ) ^ (n - h) - (Fintype.card F : ℝ) ^ l)) *
        (∑ i ∈ Finset.Icc (max 0 (x - h)) (r - h),
          ((k - h).choose i : ℝ) *
            ∑ j ∈ Finset.range (k - h - i + 1),
              (-1 : ℝ) ^ j * ((k - h - i).choose j : ℝ) *
                (qBinomZ (Fintype.card F) (k - h - i - j) (((r - h : ℕ) : ℤ) - i - j) : ℝ)) := by
    have hxr' : max 0 (x - h) ≤ r - h := by omega
    have hrn' : r - h ≤ n - h := by omega
    have hrk' : r - h ≤ k - h := by omega
    have hcor := condProbAtLeastRank_eq_formula F hxr' hrn' hrk'
    rw [condProbAtLeastRank_def, condAtLeastFormula_def, Matrix.natCard_fin_rank_eq,
      Matrix.rankCount_eq_prod_mul_qBinom] at hcor
    have hcast_prod :
        ((∏ l ∈ Finset.range (r - h),
            (Fintype.card F ^ (n - h) - Fintype.card F ^ l) : ℕ) : ℝ) =
        ∏ l ∈ Finset.range (r - h),
          ((Fintype.card F : ℝ) ^ (n - h) - (Fintype.card F : ℝ) ^ l) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hln : l ≤ n - h := (Finset.mem_range.mp hl).le.trans hrn'
      rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos hln), Nat.cast_pow, Nat.cast_pow]
    have hprod_ne := prod_sub_pow_ne_zero_sys F hrn'
    have hqb_ne : qBinom (Fintype.card F : ℝ) (k - h) (r - h) ≠ 0 :=
      qBinom_nat_pos_cast_sys hrk'
    rw [Nat.cast_mul, hcast_prod, natCast_qBinom_sys] at hcor
    have hmul := congrArg
      (fun z : ℝ ↦ z * ((∏ l ∈ Finset.range (r - h),
        ((Fintype.card F : ℝ) ^ (n - h) - (Fintype.card F : ℝ) ^ l)) *
        qBinom (Fintype.card F : ℝ) (k - h) (r - h))) hcor
    rw [div_mul_cancel₀ _ (mul_ne_zero hprod_ne hqb_ne)] at hmul
    have hrhs :
        1 / qBinom (Fintype.card F : ℝ) (k - h) (r - h) *
          (∑ i ∈ Finset.Icc (max 0 (x - h)) (r - h),
            ((k - h).choose i : ℝ) *
              ∑ j ∈ Finset.range (k - h - i + 1),
                (-1 : ℝ) ^ j * ((k - h - i).choose j : ℝ) *
                  (qBinomZ (Fintype.card F) (k - h - i - j) (((r - h : ℕ) : ℤ) - i - j) : ℝ)) *
          ((∏ l ∈ Finset.range (r - h),
            ((Fintype.card F : ℝ) ^ (n - h) - (Fintype.card F : ℝ) ^ l)) *
            qBinom (Fintype.card F : ℝ) (k - h) (r - h)) =
        (∏ l ∈ Finset.range (r - h),
            ((Fintype.card F : ℝ) ^ (n - h) - (Fintype.card F : ℝ) ^ l)) *
          (∑ i ∈ Finset.Icc (max 0 (x - h)) (r - h),
            ((k - h).choose i : ℝ) *
              ∑ j ∈ Finset.range (k - h - i + 1),
                (-1 : ℝ) ^ j * ((k - h - i).choose j : ℝ) *
                  (qBinomZ (Fintype.card F) (k - h - i - j)
                    (((r - h : ℕ) : ℤ) - i - j) : ℝ)) := by
      field_simp [hqb_ne]
    rwa [hrhs] at hmul
  have hpow_identity :
      ((Fintype.card F : ℝ) ^ ((nT - k) * k))⁻¹ *
        ((Fintype.card F : ℝ) ^ ((nT - k) * k - (n - h) * (k - h))) =
      (Fintype.card F : ℝ) ^ (-(((n - h) * (k - h) : ℕ) : ℤ)) := by
    have hq_ne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hnh_le : n - h ≤ nT - k := by
      have hmax : n + k - nT ≤ h := le_trans (le_max_right _ _) hh_min
      omega
    have hsub_le : (n - h) * (k - h) ≤ (nT - k) * k :=
      Nat.mul_le_mul hnh_le (Nat.sub_le k h)
    rw [← zpow_natCast _ ((nT - k) * k),
      ← zpow_natCast _ ((nT - k) * k - (n - h) * (k - h)), ← zpow_neg, ← zpow_add₀ hq_ne]
    have hexp : -(((nT - k) * k : ℕ) : ℤ) + (((nT - k) * k - (n - h) * (k - h) : ℕ) : ℤ) =
        -(((n - h) * (k - h) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hsub_le]
      ring
    rw [hexp]
  rw [hfiber_T, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hinner_eval]
  calc
    ((nT.choose n : ℝ) * (Fintype.card F : ℝ) ^ ((nT - k) * k))⁻¹ *
        ((k.choose h : ℝ) * ((nT - k).choose (n - h) : ℝ) *
          ((Fintype.card F : ℝ) ^ ((nT - k) * k - (n - h) * (k - h)) *
            ((∏ l ∈ Finset.range (r - h),
                ((Fintype.card F : ℝ) ^ (n - h) - (Fintype.card F : ℝ) ^ l)) *
              (∑ i ∈ Finset.Icc (max 0 (x - h)) (r - h),
                ((k - h).choose i : ℝ) *
                  ∑ j ∈ Finset.range (k - h - i + 1),
                    (-1 : ℝ) ^ j * ((k - h - i).choose j : ℝ) *
                      (qBinomZ (Fintype.card F) (k - h - i - j)
                        (((r - h : ℕ) : ℤ) - i - j) : ℝ)))))
      = (nT.choose n : ℝ)⁻¹ *
          ((k.choose h : ℝ) * ((nT - k).choose (n - h) : ℝ) *
            (((Fintype.card F : ℝ) ^ ((nT - k) * k))⁻¹ *
              (Fintype.card F : ℝ) ^ ((nT - k) * k - (n - h) * (k - h))) *
            (∏ l ∈ Finset.range (r - h),
              ((Fintype.card F : ℝ) ^ (n - h) - (Fintype.card F : ℝ) ^ l)) *
            (∑ i ∈ Finset.Icc (max 0 (x - h)) (r - h),
              ((k - h).choose i : ℝ) *
                ∑ j ∈ Finset.range (k - h - i + 1),
                  (-1 : ℝ) ^ j * ((k - h - i).choose j : ℝ) *
                    (qBinomZ (Fintype.card F) (k - h - i - j)
                      (((r - h : ℕ) : ℤ) - i - j) : ℝ))) := by
        rw [mul_inv]; ring
    _ = (nT.choose n : ℝ)⁻¹ *
          ((k.choose h : ℝ) * ((nT - k).choose (n - h) : ℝ) *
            (Fintype.card F : ℝ) ^ (-(((n - h) * (k - h) : ℕ) : ℤ)) *
            (∏ l ∈ Finset.range (r - h),
              ((Fintype.card F : ℝ) ^ (n - h) - (Fintype.card F : ℝ) ^ l)) *
            (∑ i ∈ Finset.Icc (max 0 (x - h)) (r - h),
              ((k - h).choose i : ℝ) *
                ∑ j ∈ Finset.range (k - h - i + 1),
                  (-1 : ℝ) ^ j * ((k - h - i).choose j : ℝ) *
                    (qBinomZ (Fintype.card F) (k - h - i - j)
                      (((r - h : ℕ) : ℤ) - i - j) : ℝ))) := by
        rw [hpow_identity]

/-- When fewer than $x$ packets are received ($n < x$), the systematic partial-decoding
probability is zero. -/
theorem sysProbAtLeast_eq_zero_of_lt (F : Type*) [Field F] [Fintype F] {nT n k x : ℕ}
    (h : n < x) :
    sysProbAtLeast F nT n k x = 0 := by
  rw [sysProbAtLeast_def]
  have hemp :
      IsEmpty { p : Finset.powersetCard n (Finset.univ : Finset (Fin nT)) ×
          Matrix (Fin (nT - k)) (Fin k) F //
        x ≤ (recoveredIndices (sysReceivedMatrix p.1 p.2)).card } :=
    ⟨fun ⟨⟨T, C⟩, hx⟩ ↦ by
      have hle : (recoveredIndices (sysReceivedMatrix T C)).card ≤
          (sysReceivedMatrix T C).rank := card_recoveredIndices_le_rank _
      have hrk : (sysReceivedMatrix T C).rank ≤ n := by
        simpa [Fintype.card_fin] using (sysReceivedMatrix T C).rank_le_height
      dsimp only at hx
      omega⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

/-- Eq. (15) for systematic RLNC with $k \le n_\mathrm{T}$ over a
broadcast erasure channel: the full binomial sum truncates to $n \ge x$ and equals
`becProbAtLeast` evaluated at `sysFormula`. -/
theorem becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_le (F : Type*) [Field F] [Fintype F]
    {nT k x : ℕ} (hk : k ≤ nT) (hxk : x ≤ k) (ε : ℝ) :
    becFullSum nT ε (fun n ↦ sysProbAtLeast F nT n k x) =
      becProbAtLeast nT x ε (fun n ↦ sysFormula (Fintype.card F) nT n k x) := by
  rw [becFullSum_def, becProbAtLeast_def]
  have hfilter :
      (Finset.range (nT + 1)).filter (fun n ↦ x ≤ n) = Finset.Icc x nT := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Icc]
    tauto
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnnT : n ≤ nT := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  split_ifs with hxn
  · rw [sysProbAtLeast_eq_formula F hk hnnT hxk]
  · rw [sysProbAtLeast_eq_zero_of_lt F (not_le.mp hxn), mul_zero]

/-- Eq. (15) for systematic RLNC during initialization ($n_\mathrm{T} \le k$)
over a broadcast erasure channel: the full binomial sum truncates to $n \ge x$ and equals
`becProbAtLeast` evaluated at `sysInitFormula`. -/
theorem becFullSum_sysProbAtLeast_eq_becProbAtLeast_of_ge (F : Type*) [Field F] [Fintype F]
    {nT k : ℕ} (hnT : nT ≤ k) (x : ℕ) (ε : ℝ) :
    becFullSum nT ε (fun n ↦ sysProbAtLeast F nT n k x) =
      becProbAtLeast nT x ε (fun n ↦ sysInitFormula n x) := by
  rw [becFullSum_def, becProbAtLeast_def]
  have hfilter :
      (Finset.range (nT + 1)).filter (fun n ↦ x ≤ n) = Finset.Icc x nT := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Icc]
    tauto
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnnT : n ≤ nT := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  split_ifs with hxn
  · rw [sysProbAtLeast_eq_sysInitFormula F hnT hnnT x]
  · rw [sysProbAtLeast_eq_zero_of_lt F (not_le.mp hxn), mul_zero]

end SystematicFormula

section ConcreteWitnesses

/-- Concrete non-vacuity witness over $\mathbb{F}_2$ (`ZMod 2`) for Proposition 2:
with $n_\mathrm{T} = 3$, $k = 2$, $n = 2$, $x = 2$,
$P_{\mathrm{s}}(|X| \ge 2 \mid N = 2) = 2 / 3$. -/
theorem sysProbAtLeast_zmod_two_post :
    sysProbAtLeast (ZMod 2) 3 2 2 2 = 2 / 3 := by
  rw [sysProbAtLeast_eq_formula (ZMod 2) (by decide : 2 ≤ 3) (by decide : 2 ≤ 3)
    (by decide : 2 ≤ 2), sysFormula_def, ZMod.card]
  have hmin : min 2 2 = 2 := rfl
  have hhmin : max 0 (2 + 2 - 3) = 1 := rfl
  rw [hmin, hhmin, Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  have hxmax1 : max 0 (2 - 1) = 1 := rfl
  have hxmax2 : max 0 (2 - 2) = 0 := rfl
  rw [hxmax1, hxmax2, Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty]
  norm_num [qBinomZ_def, qBinom_def]

/-- Concrete non-vacuity witness over $\mathbb{F}_2$ (`ZMod 2`) for Remark 2:
with $n_\mathrm{T} = 2 \le k = 3$, $n = 2$, $x = 1$,
$P_{\mathrm{s}}(|X| \ge 1 \mid N = 2) = 1$. -/
theorem sysProbAtLeast_zmod_two_init :
    sysProbAtLeast (ZMod 2) 2 2 3 1 = 1 := by
  rw [sysProbAtLeast_eq_sysInitFormula (ZMod 2) (by decide : 2 ≤ 3) (by decide : 2 ≤ 2) 1,
    sysInitFormula_of_le (by decide : 1 ≤ 2)]

end ConcreteWitnesses

end Papers.arxiv_1607_04725
