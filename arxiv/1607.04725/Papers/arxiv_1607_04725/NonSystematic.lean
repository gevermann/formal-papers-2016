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

public import Papers.arxiv_1607_04725.InclusionExclusion

/-!
# Non-Systematic RLNC Partial Decoding Probabilities

This module formalizes Proposition 1 (Eq. (7)) and the non-systematic broadcast erasure channel
recovery probability (Eq. (15)) from Sections 3 and 4 of Claridge and Chatzigeorgiou
(`arXiv:1607.04725v1`) under standard Lean axioms:
- The $q$-binomial rank-product identity `nonSys_rank_identity` (Eq. (10)):
  $\frac{\binom{n}{r}_q}{\binom{k}{r}_q} \prod_{\ell=0}^{r-1} (q^k - q^\ell) =
  \prod_{\ell=0}^{r-1} (q^n - q^\ell)$.
- Conditioning on matrix rank `nonSysProbAtLeast_eq_sum_rank` (Eq. (8)).
- The closed-form non-systematic RLNC partial-decoding probability `nonSysProbAtLeast_eq_formula`
  (Proposition 1, Eq. (7)).
- Reduction of the broadcast erasure channel expectation `becFullSum` to `becProbAtLeast`
  for non-systematic RLNC (`becFullSum_nonSysProbAtLeast_eq_becProbAtLeast`, Eq. (15)).
- Concrete evaluations over $\mathbb{F}_2$ (`ZMod 2`).

## Main declarations

- `nonSys_rank_identity`: Eq. (10) relating $n \times k$ and $k \times n$ rank products via
  Gaussian binomial coefficients.
- `nonSysProbAtLeast_eq_sum_rank`: decomposition of $P_{\mathrm{ns}}(|X| \ge x \mid N = n)$ by
  matrix rank $r \in \{x, \dots, \min(n, k)\}$ (Eq. (8)).
- `nonSysProbAtLeast_eq_formula`: Proposition 1 (Eq. (7)).
- `becFullSum_nonSysProbAtLeast_eq_becProbAtLeast`: Eq. (15) for non-systematic RLNC over a
  broadcast erasure channel.
- `nonSysProbAtLeast_zmod_two_one`, `nonSysProbAtLeast_zmod_two_two`: concrete $\mathbb{F}_2$
  evaluations.

## Source correspondence

- Claridge and Chatzigeorgiou (`arXiv:1607.04725v1`, `nonIEEE_final_version.tex`):
  - Section 3, Eq. (8): `nonSysProbAtLeast_eq_sum_rank`.
  - Section 3, Eq. (10): `nonSys_rank_identity`.
  - Section 3, Proposition 1, Eq. (7): `nonSysProbAtLeast_eq_formula`.
  - Section 4, Eq. (15) (non-systematic case):
    `becFullSum_nonSysProbAtLeast_eq_becProbAtLeast`.
-/

public section

namespace Papers.arxiv_1607_04725

section NonSystematicAnalysis

private lemma natCast_qBinom (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℝ) = qBinom (q : ℝ) n k := by
  simpa using RingHom.map_qBinom (Nat.castRingHom ℝ) q n k

private lemma qBinom_nat_pos_cast {q k r : ℕ} (hrk : r ≤ k) :
    qBinom (q : ℝ) k r ≠ 0 := by
  rw [← natCast_qBinom]
  exact_mod_cast (Nat.qBinom_pos q hrk).ne'

/-- Eq. (10): for $q \ge 1$ and $r \le k$,
$\frac{\binom{n}{r}_q}{\binom{k}{r}_q} \prod_{\ell=0}^{r-1}(q^k - q^\ell) =
\prod_{\ell=0}^{r-1}(q^n - q^\ell)$. -/
theorem nonSys_rank_identity {q n k r : ℕ} (hq : 1 ≤ q) (hrk : r ≤ k) :
    ((qBinom (q : ℝ) n r) / (qBinom (q : ℝ) k r)) *
      (∏ l ∈ Finset.range r, ((q : ℝ) ^ k - (q : ℝ) ^ l)) =
    ∏ l ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ l) := by
  have hnat :
      qBinom q n r * (∏ l ∈ Finset.range r, (q ^ k - q ^ l)) =
      qBinom q k r * (∏ l ∈ Finset.range r, (q ^ n - q ^ l)) := by
    rw [← Matrix.rankCount_eq_qBinom_mul_prod q n k r,
      ← Matrix.rankCount_eq_qBinom_mul_prod q k n r, Matrix.rankCount_comm]
  have hcast :
      qBinom (q : ℝ) n r * (∏ l ∈ Finset.range r, ((q : ℝ) ^ k - (q : ℝ) ^ l)) =
      qBinom (q : ℝ) k r * (∏ l ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ l)) := by
    have h1 :
        ((qBinom q n r * (∏ l ∈ Finset.range r, (q ^ k - q ^ l)) : ℕ) : ℝ) =
        ((qBinom q k r * (∏ l ∈ Finset.range r, (q ^ n - q ^ l)) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    have hprod_k :
        ((∏ l ∈ Finset.range r, (q ^ k - q ^ l) : ℕ) : ℝ) =
        ∏ l ∈ Finset.range r, ((q : ℝ) ^ k - (q : ℝ) ^ l) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hlk : l ≤ k := (Finset.mem_range.mp hl).le.trans hrk
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq hlk), Nat.cast_pow, Nat.cast_pow]
    have hprod_n :
        ((∏ l ∈ Finset.range r, (q ^ n - q ^ l) : ℕ) : ℝ) =
        ∏ l ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ l) := by
      rcases le_or_gt r n with hrn | hnr
      · rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hln : l ≤ n := (Finset.mem_range.mp hl).le.trans hrn
        rw [Nat.cast_sub (Nat.pow_le_pow_right hq hln), Nat.cast_pow, Nat.cast_pow]
      · have hzero_nat : ∏ l ∈ Finset.range r, (q ^ n - q ^ l) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hnr) ?_
          exact Nat.sub_eq_zero_of_le (le_refl _)
        have hzero_real : ∏ l ∈ Finset.range r, ((q : ℝ) ^ n - (q : ℝ) ^ l) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hnr) ?_
          simp
        rw [hzero_nat, Nat.cast_zero, hzero_real]
    simpa [Nat.cast_mul, natCast_qBinom, hprod_k, hprod_n] using h1
  rw [div_mul_eq_mul_div, div_eq_iff (qBinom_nat_pos_cast hrk)]
  linarith

/-- Eq. (8): decomposition of $P_{\mathrm{ns}}(|X| \ge x \mid N = n)$
by matrix rank $r \in \{x, \dots, \min(n, k)\}$. -/
theorem nonSysProbAtLeast_eq_sum_rank (F : Type*) [Field F] [Fintype F] (n k x : ℕ) :
    nonSysProbAtLeast F n k x =
      ∑ r ∈ Finset.Icc x (min n k),
        (((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ) /
          ((Fintype.card F : ℝ) ^ (n * k))) *
          condProbAtLeastRank F n k r x := by
  classical
  rw [nonSysProbAtLeast_def]
  have hpart :
      Nat.card { M : Matrix (Fin n) (Fin k) F // x ≤ (recoveredIndices M).card } =
      ∑ r ∈ Finset.Icc x (min n k),
        Nat.card { M : Matrix (Fin n) (Fin k) F //
          M.rank = r ∧ x ≤ (recoveredIndices M).card } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := fun M : Matrix (Fin n) (Fin k) F ↦ M.rank)
        (t := Finset.Icc x (min n k))]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hMx, hMr⟩ ↦ ⟨hMr, hMx⟩, fun ⟨hMr, hMx⟩ ↦ ⟨hMx, hMr⟩⟩
    · intro M hM
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc] at hM ⊢
      refine ⟨hM.trans (card_recoveredIndices_le_rank M), le_min ?_ ?_⟩
      · simpa [Fintype.card_fin] using M.rank_le_height
      · simpa [Fintype.card_fin] using M.rank_le_width
  rw [hpart, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2.trans (min_le_left n k)
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2.trans (min_le_right n k)
  have hdenom_pos : 0 < Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } := by
    rw [Matrix.natCard_fin_rank_eq]
    exact Matrix.rankCount_pos Fintype.one_lt_card hrn hrk
  have hdenom_ne :
      ((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hdenom_pos.ne'
  rw [condProbAtLeastRank_def]
  field_simp [hdenom_ne]

/-- **Proposition 1** (Eq. (7)): if a receiving node collects
$n$ uniformly random linear combinations of $k$ source packets over $F$, the probability that
at least $x$ source packets are recovered is
$P_{\mathrm{ns}}(|X| \ge x \mid N = n) = \frac{1}{q^{nk}} \sum_{r=x}^{\min(n,k)}
\left(\sum_{i=x}^r \binom{k}{i} \sum_{j=0}^{k-i} (-1)^j \binom{k-i}{j}
\binom{k-i-j}{r-i-j}_q\right) \prod_{\ell=0}^{r-1}(q^n - q^\ell)$. -/
theorem nonSysProbAtLeast_eq_formula (F : Type*) [Field F] [Fintype F] (n k x : ℕ) :
    nonSysProbAtLeast F n k x = nonSysFormula (Fintype.card F) n k x := by
  rw [nonSysProbAtLeast_eq_sum_rank, nonSysFormula_def, one_div, inv_mul_eq_div, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hxr : x ≤ r := (Finset.mem_Icc.mp hr).1
  have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2.trans (min_le_left n k)
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2.trans (min_le_right n k)
  rw [condProbAtLeastRank_eq_formula F hxr hrn hrk, condAtLeastFormula_def,
    Matrix.natCard_fin_rank_eq, Matrix.rankCount_eq_prod_mul_qBinom]
  have hcast_prod :
      ((∏ i ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ i) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range r, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_range.mp hi).le.trans hrn
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos hin), Nat.cast_pow, Nat.cast_pow]
  have hqbinom_ne : qBinom (Fintype.card F : ℝ) k r ≠ 0 :=
    qBinom_nat_pos_cast hrk
  rw [Nat.cast_mul, hcast_prod, natCast_qBinom]
  field_simp [hqbinom_ne]

/-- When fewer than $x$ packets are received ($n < x$), the non-systematic partial-decoding
probability is zero. -/
theorem nonSysProbAtLeast_eq_zero_of_lt (F : Type*) [Field F] [Fintype F] {n k x : ℕ}
    (h : n < x) :
    nonSysProbAtLeast F n k x = 0 := by
  rw [nonSysProbAtLeast_eq_formula, nonSysFormula_def]
  have hemp : Finset.Icc x (min n k) = ∅ := Finset.Icc_eq_empty (by omega)
  simp [hemp]

/-- Eq. (15) for non-systematic RLNC over a broadcast erasure channel:
the full binomial sum over $n \in \{0, \dots, n_\mathrm{T}\}$ truncates to $n \ge x$ and
equals `becProbAtLeast` evaluated at `nonSysFormula`. -/
theorem becFullSum_nonSysProbAtLeast_eq_becProbAtLeast (F : Type*) [Field F] [Fintype F]
    (nT k x : ℕ) (ε : ℝ) :
    becFullSum nT ε (fun n ↦ nonSysProbAtLeast F n k x) =
      becProbAtLeast nT x ε (fun n ↦ nonSysFormula (Fintype.card F) n k x) := by
  rw [becFullSum_def, becProbAtLeast_def]
  have hfilter :
      (Finset.range (nT + 1)).filter (fun n ↦ x ≤ n) = Finset.Icc x nT := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Icc]
    tauto
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with hxn
  · rw [nonSysProbAtLeast_eq_formula]
  · rw [nonSysProbAtLeast_eq_zero_of_lt F (not_le.mp hxn), mul_zero]

end NonSystematicAnalysis

section ConcreteWitnesses

/-- Concrete non-vacuity witness over $\mathbb{F}_2$ (`ZMod 2`): for $n = 2$, $k = 2$, $x = 1$,
$P_{\mathrm{ns}}(|X| \ge 1 \mid N = 2) = 12 / 16 = 3 / 4$. -/
theorem nonSysProbAtLeast_zmod_two_one :
    nonSysProbAtLeast (ZMod 2) 2 2 1 = 3 / 4 := by
  rw [nonSysProbAtLeast_eq_formula, nonSysFormula_def, ZMod.card]
  have hmin : min 2 2 = 2 := rfl
  rw [hmin, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.range_zero,
    Finset.sum_empty, Finset.prod_empty]
  norm_num [qBinomZ_def, qBinom_def]

/-- Concrete non-vacuity witness over $\mathbb{F}_2$ (`ZMod 2`): for $n = 2$, $k = 2$, $x = 2$,
$P_{\mathrm{ns}}(|X| \ge 2 \mid N = 2) = 6 / 16 = 3 / 8$. -/
theorem nonSysProbAtLeast_zmod_two_two :
    nonSysProbAtLeast (ZMod 2) 2 2 2 = 3 / 8 := by
  rw [nonSysProbAtLeast_eq_formula, nonSysFormula_def, ZMod.card]
  have hmin : min 2 2 = 2 := rfl
  rw [hmin, Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty]
  norm_num [qBinomZ_def, qBinom_def]

end ConcreteWitnesses

end Papers.arxiv_1607_04725
