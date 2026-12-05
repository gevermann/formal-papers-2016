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

public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_1607_04725.Defs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Inclusion–Exclusion and Conditional Partial-Decoding Probabilities Given Rank

This module formalizes Section 3 of Claridge and Chatzigeorgiou (`arXiv:1607.04725v1`), deriving
closed-form expressions for the conditional probability that a uniformly random $n \times k$
matrix $\mathbf{M}$ over a finite field $\mathbb{F}_q$ of rank $r$ recovers a prescribed subset,
exact number, or minimum number of source packets under standard Lean axioms:
- The Principle of Inclusion and Exclusion on supersets (`pie_superset`, Lemma 1).
- Exact enumeration of $n \times k$ matrices with prescribed rowspace `W` (`natCard_rowSpace_eq`)
  and of rank-$r$ matrices whose rowspace contains a given subspace `W₀`
  (`natCard_rank_and_le_rowSpace`, `natCard_rank_and_le_rowSpace_qBinomZ`).
- The subspace containment probability $g(S) = P(S \subseteq X \mid R = r, N = n)$
  (`condProbSubsetSuperset_eq_qBinomZ`, `condProbSubsetSuperset_eq`, Eq. (2)).
- The exact subset recovery probability $f(S) = P(X = S \mid R = r, N = n)$
  (`condProbRecoveredIndicesEq_eq`, Eq. (4)).
- Closed-form conditional partial-decoding probabilities $P(|X| = x \mid R = r, N = n)$
  (`condProbExactRank_eq_formula`, Theorem 1, Eq. (1)) and $P(|X| \ge x \mid R = r, N = n)$
  (`condProbAtLeastRank_eq_formula`, Corollary 1, Eq. (6)).
- Concrete evaluations over $\mathbb{F}_2$ (`ZMod 2`).

## Main declarations

- `pie_superset`: Principle of Inclusion and Exclusion on supersets in a finite powerset.
- `natCard_rowSpace_eq`: number of $n \times k$ matrices over $F$ with rowspace equal to $W$.
- `natCard_rank_and_le_rowSpace`, `natCard_rank_and_le_rowSpace_qBinomZ`: number of rank-$r$
  matrices of size $n \times k$ over $F$ whose rowspace contains $W_0$.
- `natCard_rank_and_subset_recoveredIndices`: number of rank-$r$ matrices of size $n \times k$
  over $F$ recovering at least the packet index set $S$.
- `condProbSubsetSuperset_eq_qBinomZ`, `condProbSubsetSuperset_eq`: conditional probability
  $P(S \subseteq X \mid R = r, N = n)$ from Eq. (2).
- `condProbRecoveredIndicesEq_eq`: conditional probability $P(X = S \mid R = r, N = n)$ from
  Eq. (4).
- `condProbExactRank_eq_formula`: Theorem 1 (Eq. (1)).
- `condProbAtLeastRank_eq_formula`: Corollary 1 (Eq. (6)).
- `condProbExactRank_zmod_two_zero`, `condProbExactRank_zmod_two_one`,
  `condProbAtLeastRank_zmod_two_zero`: concrete $\mathbb{F}_2$ evaluations.

## Source correspondence

- Claridge and Chatzigeorgiou (`arXiv:1607.04725v1`, `nonIEEE_final_version.tex`):
  - Section 3, Lemma 1: `pie_superset`.
  - Section 3, Eq. (2): `natCard_rowSpace_eq`, `natCard_rank_and_le_rowSpace`,
    `condProbSubsetSuperset_eq`.
  - Section 3, Eq. (4): `condProbRecoveredIndicesEq_eq`.
  - Section 3, Theorem 1, Eq. (1): `condProbExactRank_eq_formula`.
  - Section 3, Corollary 1, Eq. (6): `condProbAtLeastRank_eq_formula`.
-/

public section

namespace Papers.arxiv_1607_04725

open scoped Matrix

section SupersetPIE

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ K ∈ A.powerset, (-1 : ℝ) ^ K.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.insert_ne_empty a s))]
    · have himg :
          ∑ K ∈ s.powerset.image (insert a), (-1 : ℝ) ^ K.card =
            -∑ K ∈ s.powerset, (-1 : ℝ) ^ K.card := by
        rw [Finset.sum_image]
        · have hcongr :
              ∑ K ∈ s.powerset, (-1 : ℝ) ^ (insert a K).card =
                ∑ K ∈ s.powerset, -((-1 : ℝ) ^ K.card) := by
            refine Finset.sum_congr rfl fun K hK ↦ ?_
            have haK : a ∉ K := fun h ↦ ha (Finset.mem_powerset.mp hK h)
            rw [Finset.card_insert_of_notMem haK, pow_succ', neg_one_mul]
          rw [hcongr, Finset.sum_neg_distrib]
        · intro K₁ hK₁ K₂ hK₂ hins
          have ha1 : a ∉ K₁ := fun h ↦ ha (Finset.mem_powerset.mp hK₁ h)
          have ha2 : a ∉ K₂ := fun h ↦ ha (Finset.mem_powerset.mp hK₂ h)
          rw [← Finset.erase_insert ha1, hins, Finset.erase_insert ha2]
      rw [himg, ih, add_neg_cancel]
    · refine Finset.disjoint_left.mpr fun K hK1 hK2 ↦ ?_
      rcases Finset.mem_image.mp hK2 with ⟨K', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self a K'))

private lemma sum_interval_powerset {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (hST : S ⊆ T) (φ : Finset α → ℝ) :
    ∑ J ∈ Finset.univ.filter (fun J : Finset α ↦ S ⊆ J ∧ J ⊆ T), φ (J \ S) =
      ∑ K ∈ (T \ S).powerset, φ K := by
  refine Finset.sum_bij (fun J _ ↦ J \ S) ?_ ?_ ?_ ?_
  · intro J hJ
    exact Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hJ).2.2 le_rfl)
  · intro J₁ hJ₁ J₂ hJ₂ heq
    rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hJ₁).2.1, heq,
      Finset.union_sdiff_of_subset (Finset.mem_filter.mp hJ₂).2.1]
  · intro K hK
    have hKsub : K ⊆ T \ S := Finset.mem_powerset.mp hK
    refine ⟨S ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
      Finset.union_subset hST (hKsub.trans Finset.sdiff_subset)⟩, ?_⟩
    rw [Finset.union_sdiff_cancel_left]
    exact Finset.disjoint_left.mpr fun x hxS hxK ↦ (Finset.mem_sdiff.mp (hKsub hxK)).2 hxS
  · intro _ _
    rfl

/-- **Principle of Inclusion and Exclusion on Supersets** (Lemma 1): if
$g(S) = \sum_{J \supseteq S} f(J)$ for all $S \subseteq \alpha$, then
$f(S) = \sum_{J \supseteq S} (-1)^{|J \setminus S|} g(J)$. -/
theorem pie_superset {α : Type*} [Fintype α] [DecidableEq α] (f g : Finset α → ℝ)
    (hg : ∀ S : Finset α, g S = ∑ J ∈ Finset.univ.filter (fun J ↦ S ⊆ J), f J)
    (S : Finset α) :
    f S = ∑ J ∈ Finset.univ.filter (fun J ↦ S ⊆ J), (-1 : ℝ) ^ (J \ S).card * g J := by
  simp_rw [hg, Finset.mul_sum]
  have hswap :
      (∑ J ∈ Finset.univ.filter (fun J : Finset α ↦ S ⊆ J),
        ∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ J ⊆ T),
          (-1 : ℝ) ^ (J \ S).card * f T) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ S ⊆ T),
        ∑ J ∈ Finset.univ.filter (fun J : Finset α ↦ S ⊆ J ∧ J ⊆ T),
          (-1 : ℝ) ^ (J \ S).card * f T := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.trans hp.2, hp.1, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Sigma.ext (congrArg (fun q : Σ _ : Finset α, Finset α ↦ q.2) heq)
        (heq_of_eq (congrArg Sigma.fst heq))
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.2⟩⟩, rfl⟩
    · intro _ _
      rfl
  rw [hswap]
  have hinner :
      (∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ S ⊆ T),
        ∑ J ∈ Finset.univ.filter (fun J : Finset α ↦ S ⊆ J ∧ J ⊆ T),
          (-1 : ℝ) ^ (J \ S).card * f T) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset α ↦ S ⊆ T),
        (if T = S then 1 else 0) * f T := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
    rw [← Finset.sum_mul, sum_interval_powerset S T hST (fun K ↦ (-1 : ℝ) ^ K.card),
      sum_powerset_neg_one_pow_card]
    have hemp : T \ S = ∅ ↔ T = S :=
      ⟨fun h ↦ Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hST,
        fun h ↦ h ▸ Finset.sdiff_self S⟩
    by_cases hTS : T = S
    · simp [hTS]
    · have hne : T \ S ≠ ∅ := fun h ↦ hTS (hemp.mp h)
      simp [hne, hTS]
  rw [hinner]
  simp

end SupersetPIE

section RowspaceCounting

private lemma rowSpace_mul_le_right {F : Type*} [CommRing F] {n r k : ℕ}
    (L : Matrix (Fin n) (Fin r) F) (B : Matrix (Fin r) (Fin k) F) :
    rowSpace (L * B) ≤ rowSpace B := by
  intro v hv
  obtain ⟨c, rfl⟩ := (mem_rowSpace_iff (L * B) v).mp hv
  rw [← Matrix.vecMul_vecMul]
  exact (mem_rowSpace_iff B _).mpr ⟨Matrix.vecMul c L, rfl⟩

private lemma rank_mul_eq_left_of_row_rank {F : Type*} [Field F] {n r k : ℕ}
    (L : Matrix (Fin n) (Fin r) F) (B : Matrix (Fin r) (Fin k) F) (hB : B.rank = r) :
    (L * B).rank = L.rank := by
  rw [← Matrix.rank_transpose (L * B), Matrix.transpose_mul,
    Matrix.rank_mul_eq_right_of_rank_eq_card Bᵀ Lᵀ
      (by simpa [Matrix.rank_transpose, Fintype.card_fin] using hB),
    Matrix.rank_transpose]

/-- Over a finite field $F$ of cardinality $q = |F|$, the number of $n \times k$ matrices whose
rowspace equals a fixed $r$-dimensional subspace $W \le F^k$ is
$\prod_{i=0}^{r-1} (q^n - q^i)$. -/
theorem natCard_rowSpace_eq (F : Type*) [Field F] [Fintype F] (n k : ℕ)
    (W : Submodule F (Fin k → F)) :
    Nat.card { M : Matrix (Fin n) (Fin k) F // rowSpace M = W } =
      ∏ i ∈ Finset.range (Module.finrank F W),
        (Fintype.card F ^ n - Fintype.card F ^ i) := by
  set r := Module.finrank F W
  let b : Module.Basis (Fin r) F W := Module.finBasis F W
  let B : Matrix (Fin r) (Fin k) F := fun i j ↦ (b i : Fin k → F) j
  have hBli : LinearIndependent F B.row :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hBrank : B.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hBli, Fintype.card_fin]
  have hBrow : rowSpace B = W := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [rowSpace_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b i).2
    · rw [finrank_rowSpace_eq_rank, hBrank]
  let φ : { L : Matrix (Fin n) (Fin r) F // L.rank = r } →
      { M : Matrix (Fin n) (Fin k) F // rowSpace M = W } := fun L ↦
    ⟨L.1 * B, by
      refine Submodule.eq_of_le_of_finrank_eq
        ((rowSpace_mul_le_right L.1 B).trans hBrow.le) ?_
      rw [finrank_rowSpace_eq_rank, rank_mul_eq_left_of_row_rank L.1 B hBrank, L.2]⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun L₁ L₂ h ↦ ?_, fun M ↦ ?_⟩
    · have hmul : L₁.1 * B = L₂.1 * B := congrArg Subtype.val h
      have hinj : Function.Injective B.vecMul :=
        (Matrix.rank_eq_card_iff_vecMul_injective B).mp
          (by simpa [Fintype.card_fin] using hBrank)
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      have hrow : B.vecMul (L₁.1 i) = B.vecMul (L₂.1 i) := by
        calc B.vecMul (L₁.1 i) = (L₁.1 * B) i := rfl
          _ = (L₂.1 * B) i := congrFun hmul i
          _ = B.vecMul (L₂.1 i) := rfl
      exact congrFun (hinj hrow) j
    · have hex : ∀ i : Fin n, ∃ c : Fin r → F, Matrix.vecMul c B = M.1 i := fun i ↦ by
        have hmemW : M.1 i ∈ W := by
          have h1 := row_mem_rowSpace M.1 i
          rw [M.2] at h1
          exact h1
        have hmemB : M.1 i ∈ rowSpace B := by
          rw [hBrow]
          exact hmemW
        exact (mem_rowSpace_iff B (M.1 i)).mp hmemB
      let L : Matrix (Fin n) (Fin r) F := fun i ↦ Classical.choose (hex i)
      have hLB : L * B = M.1 := Matrix.ext fun i j ↦
        congrFun (Classical.choose_spec (hex i)) j
      have hLrank : L.rank = r := by
        rw [← rank_mul_eq_left_of_row_rank L B hBrank, hLB, ← finrank_rowSpace_eq_rank, M.2]
      exact ⟨⟨L, hLrank⟩, Subtype.ext hLB⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Matrix.natCard_fin_rank_eq,
    Matrix.rankCount_eq_prod_mul_qBinom, qBinom_self, mul_one]

/-- Over a finite field $F$ of cardinality $q = |F|$, for a subspace $W_0 \le F^k$ with
$\dim_F W_0 \le r$, the number of $n \times k$ matrices $\mathbf{M}$ of rank $r$ satisfying
$W_0 \le \mathrm{Row}(\mathbf{M})$ is
$\binom{k - \dim_F W_0}{r - \dim_F W_0}_q \prod_{i=0}^{r-1} (q^n - q^i)$. -/
theorem natCard_rank_and_le_rowSpace (F : Type*) [Field F] [Fintype F] (n k r : ℕ)
    (W₀ : Submodule F (Fin k → F)) (hW₀ : Module.finrank F W₀ ≤ r) :
    Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r ∧ W₀ ≤ rowSpace M } =
      qBinom (Fintype.card F) (k - Module.finrank F W₀) (r - Module.finrank F W₀) *
        ∏ i ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  classical
  let d₀ := Module.finrank F W₀
  let subSet := Finset.univ.filter
    (fun W : Submodule F (Fin k → F) ↦
      W₀ ≤ W ∧ W ≤ (⊤ : Submodule F (Fin k → F)) ∧ Module.finrank F W = d₀ + (r - d₀))
  have hpart :
      (Finset.univ.filter
        (fun M : Matrix (Fin n) (Fin k) F ↦ M.rank = r ∧ W₀ ≤ rowSpace M)).card =
      ∑ W ∈ subSet,
        (Finset.univ.filter (fun M : Matrix (Fin n) (Fin k) F ↦ rowSpace M = W)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rowSpace) (t := subSet)]
    · refine Finset.sum_congr rfl fun W hW ↦ ?_
      have hW' := (Finset.mem_filter.mp hW).2
      have hdimW : Module.finrank F W = r := by rw [hW'.2.2, Nat.add_sub_of_le hW₀]
      congr 1
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hMW⟩ ↦ hMW, fun hMW ↦ ⟨⟨?_, hMW ▸ hW'.1⟩, hMW⟩⟩
      rw [← finrank_rowSpace_eq_rank, hMW, hdimW]
    · intro M hM
      have hM' := (Finset.mem_filter.mp hM).2
      simp only [subSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hM'.2, le_top, ?_⟩
      rw [finrank_rowSpace_eq_rank, hM'.1, Nat.add_sub_of_le hW₀]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hpart]
  have hfiber :
      ∑ W ∈ subSet,
        (Finset.univ.filter (fun M : Matrix (Fin n) (Fin k) F ↦ rowSpace M = W)).card =
      ∑ _W ∈ subSet,
        ∏ i ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ i) := by
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hW' := (Finset.mem_filter.mp hW).2
    have hdimW : Module.finrank F W = r := by rw [hW'.2.2, Nat.add_sub_of_le hW₀]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_rowSpace_eq, hdimW]
  rw [hfiber, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card,
    Submodule.natCard_le_and_le_and_finrank_eq (u := W₀) (a := ⊤) le_top (r - d₀),
    Nat.card_eq_fintype_card, finrank_top, Module.finrank_fin_fun]

/-- Integer-lower-index version of `natCard_rank_and_le_rowSpace`, valid for all $r \in \mathbb{N}$
without assuming $\dim_F W_0 \le r$. -/
theorem natCard_rank_and_le_rowSpace_qBinomZ (F : Type*) [Field F] [Fintype F] (n k r : ℕ)
    (W₀ : Submodule F (Fin k → F)) :
    Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r ∧ W₀ ≤ rowSpace M } =
      qBinomZ (Fintype.card F) (k - Module.finrank F W₀) ((r : ℤ) - Module.finrank F W₀) *
        ∏ i ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  rcases le_or_gt (Module.finrank F W₀) r with hle | hgt
  · rw [qBinomZ_sub_of_le _ _ hle]
    exact natCard_rank_and_le_rowSpace F n k r W₀ hle
  · have hemp : IsEmpty { M : Matrix (Fin n) (Fin k) F // M.rank = r ∧ W₀ ≤ rowSpace M } :=
      ⟨fun M ↦ by
        have h1 : Module.finrank F W₀ ≤ M.1.rank := by
          rw [← finrank_rowSpace_eq_rank]
          exact Submodule.finrank_mono M.2.2
        have h2 := M.2.1
        omega⟩
    rw [Nat.card_of_isEmpty, qBinomZ_sub_of_gt _ _ hgt, zero_mul]

/-- Over a finite field $F$ of cardinality $q = |F|$, the number of $n \times k$ matrices
$\mathbf{M}$ of rank $r$ recovering at least the packet index set $S \subseteq \{0, \dots, k - 1\}$
is $\binom{k - |S|}{r - |S|}_q \prod_{i=0}^{r-1} (q^n - q^i)$. -/
theorem natCard_rank_and_subset_recoveredIndices (F : Type*) [Field F] [Fintype F]
    (n k r : ℕ) (S : Finset (Fin k)) :
    Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r ∧ S ⊆ recoveredIndices M } =
      qBinomZ (Fintype.card F) (k - S.card) ((r : ℤ) - S.card) *
        ∏ i ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  let W₀ : Submodule F (Fin k → F) := Submodule.span F (Set.range fun i : S ↦ unitVec F k i.1)
  have hdim : Module.finrank F W₀ = S.card := by
    have hli : LinearIndependent F (fun i : S ↦ unitVec F k i.1) :=
      (linearIndependent_unitVec k).comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have heq :
      { M : Matrix (Fin n) (Fin k) F // M.rank = r ∧ S ⊆ recoveredIndices M } =
      { M : Matrix (Fin n) (Fin k) F // M.rank = r ∧ W₀ ≤ rowSpace M } := by
    congr 1
    ext M
    refine and_congr_right fun _ ↦ ?_
    rw [Submodule.span_le]
    refine ⟨fun hS v hv ↦ ?_,
      fun hW i hi ↦ (mem_recoveredIndices_iff M i).mpr (hW ⟨⟨i, hi⟩, rfl⟩)⟩
    rcases hv with ⟨⟨i, hi⟩, rfl⟩
    exact (mem_recoveredIndices_iff M i).mp (hS hi)
  rw [heq, natCard_rank_and_le_rowSpace_qBinomZ, hdim]

private lemma prod_sub_pow_ne_zero (F : Type*) [Field F] [Fintype F] {n r : ℕ} (hrn : r ≤ n) :
    (∏ i ∈ Finset.range r, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hir : i < r := Finset.mem_range.mp hi
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  exact sub_ne_zero.mpr (pow_lt_pow_right₀ hq (hir.trans_le hrn)).ne'

private lemma natCast_qBinom (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℝ) = qBinom (q : ℝ) n k := by
  simpa using RingHom.map_qBinom (Nat.castRingHom ℝ) q n k

private lemma natCast_qBinomZ (q n : ℕ) (m : ℤ) :
    ((qBinomZ q n m : ℕ) : ℝ) = qBinomZ (q : ℝ) n m := by
  rw [qBinomZ_def, qBinomZ_def]
  split_ifs <;> simp [natCast_qBinom]

/-- Conditional probability $g(S) = P(S \subseteq X \mid R = r, N = n)$ expressed with
integer-lower-index Gaussian binomial coefficients (Eq. (2), valid for all
$S \subseteq \{0, \dots, k - 1\}$). -/
theorem condProbSubsetSuperset_eq_qBinomZ (F : Type*) [Field F] [Fintype F] {n k r : ℕ}
    (hrn : r ≤ n) (_hrk : r ≤ k) (S : Finset (Fin k)) :
    ((Nat.card { M : Matrix (Fin n) (Fin k) F //
        M.rank = r ∧ S ⊆ recoveredIndices M } : ℕ) : ℝ) /
      ((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ) =
      (qBinomZ (Fintype.card F) (k - S.card) ((r : ℤ) - S.card) : ℝ) /
        (qBinom (Fintype.card F) k r : ℝ) := by
  rw [natCard_rank_and_subset_recoveredIndices, Matrix.natCard_fin_rank_eq,
    Matrix.rankCount_eq_prod_mul_qBinom]
  have hcast_prod :
      ((∏ i ∈ Finset.range r, (Fintype.card F ^ n - Fintype.card F ^ i) : ℕ) : ℝ) =
        ∏ i ∈ Finset.range r, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir : i < r := Finset.mem_range.mp hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (hir.le.trans hrn)),
      Nat.cast_pow, Nat.cast_pow]
  rw [Nat.cast_mul, Nat.cast_mul, hcast_prod, natCast_qBinomZ, natCast_qBinom,
    mul_comm _ (qBinom (Fintype.card F : ℝ) k r)]
  exact mul_div_mul_right _ _ (prod_sub_pow_ne_zero F hrn)

/-- Conditional probability $g(S) = P(S \subseteq X \mid R = r, N = n) =
\binom{k - |S|}{r - |S|}_q / \binom{k}{r}_q$ from Eq. (2) when $|S| \le r$. -/
theorem condProbSubsetSuperset_eq (F : Type*) [Field F] [Fintype F] {n k r : ℕ}
    (hrn : r ≤ n) (hrk : r ≤ k) (S : Finset (Fin k)) (hSr : S.card ≤ r) :
    ((Nat.card { M : Matrix (Fin n) (Fin k) F //
        M.rank = r ∧ S ⊆ recoveredIndices M } : ℕ) : ℝ) /
      ((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ) =
      (qBinom (Fintype.card F) (k - S.card) (r - S.card) : ℝ) /
        (qBinom (Fintype.card F) k r : ℝ) := by
  rw [condProbSubsetSuperset_eq_qBinomZ F hrn hrk S, qBinomZ_sub_of_le _ _ hSr]

end RowspaceCounting

section ExactAndAtLeastRank

private lemma sum_powerset_sdiff_eq_sum_range (k : ℕ) (S : Finset (Fin k)) (φ : ℕ → ℝ) :
    ∑ K ∈ (Finset.univ \ S).powerset, φ K.card =
      ∑ j ∈ Finset.range (k - S.card + 1), ((k - S.card).choose j : ℝ) * φ j := by
  have hcard_diff : (Finset.univ \ S).card = k - S.card := by
    rw [Finset.card_sdiff]
    simp
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ \ S).powerset)
    (t := Finset.range (k - S.card + 1))
    (g := Finset.card)
    (f := fun K ↦ φ K.card)
    (fun K hK ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff, ← hcard_diff]
      exact Finset.card_le_card (Finset.mem_powerset.mp hK))
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt :
      (Finset.univ \ S).powerset.filter (fun K ↦ K.card = j) =
        (Finset.univ \ S).powersetCard j := by
    ext K
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hsum :
      ∑ K ∈ (Finset.univ \ S).powersetCard j, φ K.card =
        ∑ _K ∈ (Finset.univ \ S).powersetCard j, φ j :=
    Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_powersetCard.mp hK).2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, hcard_diff, nsmul_eq_mul]

/-- Conditional probability $f(S) = P(X = S \mid R = r, N = n)$ that a uniformly random
$n \times k$ matrix $\mathbf{M}$ over $F$ of rank $r$ recovers precisely the source packet
index set $S \subseteq \{0, \dots, k - 1\}$, from Eq. (4). -/
theorem condProbRecoveredIndicesEq_eq (F : Type*) [Field F] [Fintype F] {n k r : ℕ}
    (hrn : r ≤ n) (hrk : r ≤ k) (S : Finset (Fin k)) :
    ((Nat.card { M : Matrix (Fin n) (Fin k) F //
        M.rank = r ∧ recoveredIndices M = S } : ℕ) : ℝ) /
      ((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ) =
      (1 / (qBinom (Fintype.card F) k r : ℝ)) *
        ∑ j ∈ Finset.range (k - S.card + 1),
          (-1 : ℝ) ^ j * ((k - S.card).choose j : ℝ) *
            (qBinomZ (Fintype.card F) (k - S.card - j) ((r : ℤ) - S.card - j) : ℝ) := by
  classical
  let denom : ℝ := (Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ)
  let f : Finset (Fin k) → ℝ := fun J ↦
    ((Nat.card { M : Matrix (Fin n) (Fin k) F //
        M.rank = r ∧ recoveredIndices M = J } : ℕ) : ℝ) / denom
  let g : Finset (Fin k) → ℝ := fun J ↦
    ((Nat.card { M : Matrix (Fin n) (Fin k) F //
        M.rank = r ∧ J ⊆ recoveredIndices M } : ℕ) : ℝ) / denom
  have hg : ∀ U : Finset (Fin k),
      g U = ∑ J ∈ Finset.univ.filter (fun J ↦ U ⊆ J), f J := by
    intro U
    simp only [g, f, div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    norm_cast
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := recoveredIndices)
        (t := Finset.univ.filter (fun J : Finset (Fin k) ↦ U ⊆ J))]
    · refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hUJ : U ⊆ J := (Finset.mem_filter.mp hJ).2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hMr, _⟩, hMJ⟩ ↦ ⟨hMr, hMJ⟩,
        fun ⟨hMr, hMJ⟩ ↦ ⟨⟨hMr, hMJ ▸ hUJ⟩, hMJ⟩⟩
    · intro M hM
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2.2⟩)
  have hpie := pie_superset f g hg S
  have hpie' :
      f S = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) ↦ S ⊆ J),
        (-1 : ℝ) ^ (J \ S).card *
          ((qBinomZ (Fintype.card F) (k - J.card) ((r : ℤ) - J.card) : ℝ) /
            (qBinom (Fintype.card F) k r : ℝ)) := by
    rw [hpie]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [show g J = _ from condProbSubsetSuperset_eq_qBinomZ F hrn hrk J]
  have hrew :
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) ↦ S ⊆ J),
        (-1 : ℝ) ^ (J \ S).card *
          ((qBinomZ (Fintype.card F) (k - J.card) ((r : ℤ) - J.card) : ℝ) /
            (qBinom (Fintype.card F) k r : ℝ))) =
      (1 / (qBinom (Fintype.card F) k r : ℝ)) *
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) ↦ S ⊆ J),
          (-1 : ℝ) ^ (J \ S).card *
            (qBinomZ (Fintype.card F) (k - S.card - (J \ S).card)
              ((r : ℤ) - S.card - (J \ S).card) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJcard : (J \ S).card + S.card = J.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hJ).2
    have hsub1 : k - J.card = k - S.card - (J \ S).card := by omega
    have hsub2 : (r : ℤ) - (J.card : ℤ) = (r : ℤ) - (S.card : ℤ) - ((J \ S).card : ℤ) := by
      omega
    rw [hsub1, hsub2]
    ring
  have huniv_inter :
      Finset.univ.filter (fun J : Finset (Fin k) ↦ S ⊆ J) =
        Finset.univ.filter (fun J : Finset (Fin k) ↦ S ⊆ J ∧ J ⊆ Finset.univ) := by
    ext J
    simp
  change f S = _
  rw [hpie', hrew, huniv_inter,
    sum_interval_powerset S Finset.univ (Finset.subset_univ S)
      (fun K ↦ (-1 : ℝ) ^ K.card *
        (qBinomZ (Fintype.card F) (k - S.card - K.card) ((r : ℤ) - S.card - K.card) : ℝ)),
    sum_powerset_sdiff_eq_sum_range k S
      (fun j ↦ (-1 : ℝ) ^ j *
        (qBinomZ (Fintype.card F) (k - S.card - j) ((r : ℤ) - S.card - j) : ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Theorem 1** (Eq. (1)): given a uniformly
random $n \times k$ matrix $\mathbf{M}$ over $F$ of rank $r$, the conditional probability that
$\mathrm{Row}(\mathbf{M})$ contains exactly $x \le r$ unit vectors is
$P(|X| = x \mid R = r, N = n) = \frac{\binom{k}{x}}{\binom{k}{r}_q}
\sum_{j=0}^{k-x} (-1)^j \binom{k-x}{j} \binom{k-x-j}{r-x-j}_q$. -/
theorem condProbExactRank_eq_formula (F : Type*) [Field F] [Fintype F] {n k r x : ℕ}
    (_hxr : x ≤ r) (hrn : r ≤ n) (hrk : r ≤ k) :
    condProbExactRank F n k r x = condExactFormula (Fintype.card F) k r x := by
  classical
  rw [condProbExactRank_def, condExactFormula_def]
  have hpart :
      Nat.card { M : Matrix (Fin n) (Fin k) F //
        M.rank = r ∧ (recoveredIndices M).card = x } =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard x,
        Nat.card { M : Matrix (Fin n) (Fin k) F //
          M.rank = r ∧ recoveredIndices M = S } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := recoveredIndices)
        (t := (Finset.univ : Finset (Fin k)).powersetCard x)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hScard : S.card = x := (Finset.mem_powersetCard.mp hS).2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hMr, _⟩, hMS⟩ ↦ ⟨hMr, hMS⟩,
        fun ⟨hMr, hMS⟩ ↦ ⟨⟨hMr, hMS ▸ hScard⟩, hMS⟩⟩
    · intro M hM
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at hM ⊢
      exact ⟨Finset.subset_univ _, hM.2⟩
  rw [hpart, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  have hsum :
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard x,
        ((Nat.card { M : Matrix (Fin n) (Fin k) F //
            M.rank = r ∧ recoveredIndices M = S } : ℕ) : ℝ) *
          (((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ))⁻¹) =
      ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard x,
        (1 / (qBinom (Fintype.card F) k r : ℝ)) *
          ∑ j ∈ Finset.range (k - x + 1),
            (-1 : ℝ) ^ j * ((k - x).choose j : ℝ) *
              (qBinomZ (Fintype.card F) (k - x - j) ((r : ℤ) - x - j) : ℝ) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = x := (Finset.mem_powersetCard.mp hS).2
    rw [← div_eq_mul_inv, condProbRecoveredIndicesEq_eq F hrn hrk S, hScard]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  ring

/-- **Corollary 1** (Eq. (6)): given a uniformly
random $n \times k$ matrix $\mathbf{M}$ over $F$ of rank $r$, the conditional probability that
$\mathrm{Row}(\mathbf{M})$ contains at least $x \le r$ unit vectors is
$P(|X| \ge x \mid R = r, N = n) = \frac{1}{\binom{k}{r}_q}
\sum_{i=x}^{r} \binom{k}{i} \sum_{j=0}^{k-i} (-1)^j \binom{k-i}{j}
\binom{k-i-j}{r-i-j}_q$. -/
theorem condProbAtLeastRank_eq_formula (F : Type*) [Field F] [Fintype F] {n k r x : ℕ}
    (_hxr : x ≤ r) (hrn : r ≤ n) (hrk : r ≤ k) :
    condProbAtLeastRank F n k r x = condAtLeastFormula (Fintype.card F) k r x := by
  classical
  rw [condProbAtLeastRank_def, condAtLeastFormula_def]
  have hpart :
      Nat.card { M : Matrix (Fin n) (Fin k) F //
        M.rank = r ∧ x ≤ (recoveredIndices M).card } =
      ∑ i ∈ Finset.Icc x r,
        Nat.card { M : Matrix (Fin n) (Fin k) F //
          M.rank = r ∧ (recoveredIndices M).card = i } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := fun M : Matrix (Fin n) (Fin k) F ↦
        (recoveredIndices M).card) (t := Finset.Icc x r)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hxi : x ≤ i := (Finset.mem_Icc.mp hi).1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hMr, _⟩, hMi⟩ ↦ ⟨hMr, hMi⟩,
        fun ⟨hMr, hMi⟩ ↦ ⟨⟨hMr, hMi ▸ hxi⟩, hMi⟩⟩
    · intro M hM
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc] at hM ⊢
      exact ⟨hM.2, hM.1 ▸ card_recoveredIndices_le_rank M⟩
  rw [hpart, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  have hsum :
      (∑ i ∈ Finset.Icc x r,
        ((Nat.card { M : Matrix (Fin n) (Fin k) F //
            M.rank = r ∧ (recoveredIndices M).card = i } : ℕ) : ℝ) *
          (((Nat.card { M : Matrix (Fin n) (Fin k) F // M.rank = r } : ℕ) : ℝ))⁻¹) =
      ∑ i ∈ Finset.Icc x r, condExactFormula (Fintype.card F) k r i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
    rw [← div_eq_mul_inv, ← condProbExactRank_def, condProbExactRank_eq_formula F hir hrn hrk]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condExactFormula_def]
  ring

end ExactAndAtLeastRank

section ConcreteWitnesses

/-- Concrete non-vacuity witness over $\mathbb{F}_2$ (`ZMod 2`): for $n = 2$, $k = 2$, $r = 1$,
$P(|X| = 0 \mid R = 1, N = 2) = 1/3$. -/
theorem condProbExactRank_zmod_two_zero :
    condProbExactRank (ZMod 2) 2 2 1 0 = 1 / 3 := by
  rw [condProbExactRank_eq_formula (ZMod 2) (by decide : 0 ≤ 1) (by decide : 1 ≤ 2)
    (by decide : 1 ≤ 2), condExactFormula_def, ZMod.card]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [qBinomZ_def, qBinom_def]

/-- Concrete non-vacuity witness over $\mathbb{F}_2$ (`ZMod 2`): for $n = 2$, $k = 2$, $r = 1$,
$P(|X| = 1 \mid R = 1, N = 2) = 2/3$. -/
theorem condProbExactRank_zmod_two_one :
    condProbExactRank (ZMod 2) 2 2 1 1 = 2 / 3 := by
  rw [condProbExactRank_eq_formula (ZMod 2) (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    (by decide : 1 ≤ 2), condExactFormula_def, ZMod.card]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [qBinomZ_def, qBinom_def]

/-- Concrete non-vacuity witness over $\mathbb{F}_2$ (`ZMod 2`): for $n = 2$, $k = 2$, $r = 1$,
$P(|X| \ge 0 \mid R = 1, N = 2) = 1$. -/
theorem condProbAtLeastRank_zmod_two_zero :
    condProbAtLeastRank (ZMod 2) 2 2 1 0 = 1 := by
  rw [condProbAtLeastRank_eq_formula (ZMod 2) (by decide : 0 ≤ 1) (by decide : 1 ≤ 2)
    (by decide : 1 ≤ 2), condAtLeastFormula_def, ZMod.card]
  simp only [Finset.sum_Icc_succ_top (by decide : 0 ≤ 1), Finset.Icc_self,
    Finset.sum_singleton, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [qBinomZ_def, qBinom_def]

end ConcreteWitnesses

end Papers.arxiv_1607_04725
