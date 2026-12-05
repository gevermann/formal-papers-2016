module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Boutiche, "Some Aspects of
   the Wiener Index for Sun Graphs", arXiv:1603.06099v1, https://arxiv.org/abs/1603.06099v1.
   Original paper copyright (c) 2016 Mohamed Amine Boutiche, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Papers.arxiv_1603_06099.SunGraph

/-!
# The Hosoya (Wiener) Polynomial of Sun Graphs

This module formalizes Section 4 of Mohamed Amine Boutiche, *"Some Aspects of the Wiener Index
for Sun Graphs"* (`arXiv:1603.06099`, `arXiv:1603.06099v1`), under standard Lean axioms.

We define the Hosoya (Wiener) polynomial `hosoyaPolynomial G` ($H(G, t)$) of any finite simple
graph `G`, establish its coefficient, degree, and diameter-sum characterizations, prove that its
formal and real first derivatives at `t = 1` equal `G.wienerIndex`, derive the closed-form
cubic polynomial for every $k$-sun graph ($k \ge 3$) together with the $3$-sun quadratic
specialization, and re-obtain the Wiener index $k(4k - 5)$ via differentiation at $t = 1$.

## Main declarations

* `Papers.arxiv_1603_06099.hosoyaPolynomial`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_def`,
  `Papers.arxiv_1603_06099.coeff_hosoyaPolynomial`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_eq_sum_Icc_of_ediam_le`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_eq_sum_Icc_diam`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_eval`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_eval_of_ediam_le`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_eval_eq_sum_diam`,
  `Papers.arxiv_1603_06099.natDegree_hosoyaPolynomial_le_of_ediam_le`,
  `Papers.arxiv_1603_06099.natDegree_hosoyaPolynomial_le_diam`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_bot`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_eq_zero_of_subsingleton`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_top`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_congr_iso`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_eval_zero`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_eval_one_of_connected`,
  `Papers.arxiv_1603_06099.derivative_hosoyaPolynomial_eval_one`,
  `Papers.arxiv_1603_06099.deriv_hosoyaPolynomial_eval_one`,
  `Papers.arxiv_1603_06099.derivative_hosoyaPolynomial_eval_one_eq_sum_diam`:
  Hosoya (Wiener) polynomial API, diameter expansions, isomorphism invariance, and the Wiener
  index identity $W(G) = H'(G, 1)$.
* `Papers.arxiv_1603_06099.hosoyaPolynomial_sunGraph`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_sunGraph_eval`,
  `Papers.arxiv_1603_06099.IsKSunGraph.hosoyaPolynomial_eq`,
  `Papers.arxiv_1603_06099.IsKSunGraph.hosoyaPolynomial_eval`,
  `Papers.arxiv_1603_06099.IsSunGraph.exists_hosoyaPolynomial_eq`,
  `Papers.arxiv_1603_06099.natDegree_hosoyaPolynomial_sunGraph_three`,
  `Papers.arxiv_1603_06099.IsKSunGraph.natDegree_hosoyaPolynomial_three`,
  `Papers.arxiv_1603_06099.natDegree_hosoyaPolynomial_sunGraph_of_four_le`,
  `Papers.arxiv_1603_06099.IsKSunGraph.natDegree_hosoyaPolynomial_of_four_le`,
  `Papers.arxiv_1603_06099.IsKSunGraph.natDegree_hosoyaPolynomial_eq_diam`:
  exact Hosoya polynomial and degree characterizations for $k$-sun graphs ($k \ge 3$).
* `Papers.arxiv_1603_06099.derivative_hosoyaPolynomial_sunGraph`,
  `Papers.arxiv_1603_06099.IsKSunGraph.derivative_hosoyaPolynomial_eq`,
  `Papers.arxiv_1603_06099.IsKSunGraph.deriv_hosoyaPolynomial_eq`,
  `Papers.arxiv_1603_06099.IsKSunGraph.wienerIndex_via_hosoyaPolynomial_deriv`:
  derivative of $H(G, t)$ and evaluation at $t = 1$ recovering $W(G) = k(4k - 5)$.
* `Papers.arxiv_1603_06099.hosoyaPolynomial_sunGraph_three`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_sunGraph_three_eval`,
  `Papers.arxiv_1603_06099.IsKSunGraph.hosoyaPolynomial_three`,
  `Papers.arxiv_1603_06099.IsKSunGraph.hosoyaPolynomial_three_eval`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_sunGraph_three_benchmark`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_sunGraph_four_benchmark`,
  `Papers.arxiv_1603_06099.hosoyaPolynomial_sunGraph_five_benchmark`,
  `Papers.arxiv_1603_06099.wienerIndex_sunGraph_three_ne_sum_index_pow_one`:
  specialization to $S_3$, concrete benchmarks on $S_3$, $S_4$, and Figure 1's $S_5$, and the
  discrepancy witness for the inline display of Section 4.

## Source correspondence

`main.tex` (`arXiv:1603.06099`, `arXiv:1603.06099v1`):
* Section 4, lines 318–325 (definition of the Hosoya polynomial $H(G, t)$ and $W(G) = H'(G, 1)$):
  `hosoyaPolynomial`, `hosoyaPolynomial_eq_sum_Icc_diam`, `hosoyaPolynomial_eval_eq_sum_diam`,
  `derivative_hosoyaPolynomial_eval_one`, `deriv_hosoyaPolynomial_eval_one`,
  `derivative_hosoyaPolynomial_eval_one_eq_sum_diam`.
* Section 4, Theorem 7, lines 327–353 ($H(G, t)$ for $k$-sun graphs):
  `hosoyaPolynomial_sunGraph`, `IsKSunGraph.hosoyaPolynomial_eq`,
  `IsKSunGraph.hosoyaPolynomial_eval`, `natDegree_hosoyaPolynomial_sunGraph_three`,
  `natDegree_hosoyaPolynomial_sunGraph_of_four_le`.
* Section 4, Remark 8, lines 355–360 (recomputing $W(G) = k(4k - 5)$ via $H'(G, 1)$):
  `IsKSunGraph.derivative_hosoyaPolynomial_eq`,
  `IsKSunGraph.wienerIndex_via_hosoyaPolynomial_deriv`.
* Section 4, Corollary 9, lines 364–367 ($H(S_3, t) = 9t + 6t^2$) and Figure 1 ($S_5$):
  `hosoyaPolynomial_sunGraph_three`, `hosoyaPolynomial_sunGraph_three_eval`,
  `IsKSunGraph.hosoyaPolynomial_three`, `IsKSunGraph.hosoyaPolynomial_three_eval`,
  `hosoyaPolynomial_sunGraph_three_benchmark`, `hosoyaPolynomial_sunGraph_four_benchmark`,
  `hosoyaPolynomial_sunGraph_five_benchmark`.

## Formalization notes

* In Section 4 of `arXiv:1603.06099v1` (`main.tex`, line 325), the inline display writes
  $W(G) = \sum_{k=1}^{D} k . t^{k}$, omitting the distance-pair count factor $d(G, k)$ and
  retaining the indeterminate $t^{k}$ rather than evaluating at $t = 1$. Differentiating
  $H(G, t) = \sum_{k=1}^{D} d(G, k) t^k$ at $t = 1$ gives
  $W(G) = H'(G, 1) = \sum_{k=1}^{D} k \, d(G, k)$ (`derivative_hosoyaPolynomial_eval_one`,
  `deriv_hosoyaPolynomial_eval_one`, `derivative_hosoyaPolynomial_eval_one_eq_sum_diam`);
  `wienerIndex_sunGraph_three_ne_sum_index_pow_one` witnesses the discrepancy on `sunGraph 3`
  ($21 \ne 3$).
-/

public section

open scoped Finset

namespace Papers.arxiv_1603_06099

/-! ### 1. Hosoya (Wiener) Polynomial and General Properties -/

section HosoyaAPI

variable {V W : Type*}

/-- The *Hosoya (Wiener) polynomial* `H(G, t)` of a finite simple graph `G`, defined as
`∑ d ∈ Finset.Icc 1 (Fintype.card V), C (distPairCount G d : ℝ) * X ^ d`. -/
noncomputable def hosoyaPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℝ :=
  ∑ d ∈ Finset.Icc 1 (Fintype.card V), Polynomial.C (distPairCount G d : ℝ) * Polynomial.X ^ d

/-- Definitional unfolding of `hosoyaPolynomial`. -/
theorem hosoyaPolynomial_def [Fintype V] (G : SimpleGraph V) :
    hosoyaPolynomial G =
      ∑ d ∈ Finset.Icc 1 (Fintype.card V),
        Polynomial.C (distPairCount G d : ℝ) * Polynomial.X ^ d := by
  rfl

/-- For every `d : ℕ`, the `d`-th coefficient of `hosoyaPolynomial G` equals
`(distPairCount G d : ℝ)`. This holds unconditionally for `d = 0` and for `d > Fintype.card V`
since `distPairCount G d = 0` in both cases. -/
@[simp, grind =]
theorem coeff_hosoyaPolynomial [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    (hosoyaPolynomial G).coeff d = (distPairCount G d : ℝ) := by
  rw [hosoyaPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d ∈ Finset.Icc 1 (Fintype.card V)
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb)]
    · intro hnot
      exact False.elim (hnot hd)
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with hd0 | hdc
      · have hz : d = 0 := by omega
        subst hz
        simp
      · rw [distPairCount_eq_zero_of_card_le G hdc.le, Nat.cast_zero]
    · intro b hb
      have hne : d ≠ b := fun h ↦ hd (h ▸ hb)
      rw [ite_eq_right hne]

private lemma coeff_sum_Icc_distPairCount (f : ℕ → ℕ) (D d : ℕ) :
    (∑ k ∈ Finset.Icc 1 D, Polynomial.C (f k : ℝ) * Polynomial.X ^ k).coeff d =
      if d ∈ Finset.Icc 1 D then (f d : ℝ) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hd
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb)]
    · intro hnot
      exact False.elim (hnot hd)
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : d ≠ b := fun h ↦ hd (h ▸ hb)
    rw [ite_eq_right hne]

/-- If `G.ediam ≤ D`, then `hosoyaPolynomial G` equals the truncated sum over `Finset.Icc 1 D`. -/
theorem hosoyaPolynomial_eq_sum_Icc_of_ediam_le [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : G.ediam ≤ D) :
    hosoyaPolynomial G =
      ∑ d ∈ Finset.Icc 1 D, Polynomial.C (distPairCount G d : ℝ) * Polynomial.X ^ d := by
  ext d
  rw [coeff_hosoyaPolynomial, coeff_sum_Icc_distPairCount]
  split_ifs with hd
  · rfl
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
    rcases hd with hd0 | hdD
    · have hz : d = 0 := by omega
      subst hz
      simp
    · have hlt : G.ediam < (d : ℕ∞) := lt_of_le_of_lt hD (by exact_mod_cast hdD)
      rw [distPairCount_eq_zero_of_ediam_lt hlt, Nat.cast_zero]

private lemma ediam_le_diam_of_connected [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.ediam ≤ (G.diam : ℕ∞) :=
  (ENat.natCast_toNat hG.ediam_ne_top).symm.le

/-- For every connected finite simple graph `G`, `hosoyaPolynomial G` equals the sum over distances
`1 ≤ d ≤ G.diam`. -/
theorem hosoyaPolynomial_eq_sum_Icc_diam [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    hosoyaPolynomial G =
      ∑ d ∈ Finset.Icc 1 G.diam, Polynomial.C (distPairCount G d : ℝ) * Polynomial.X ^ d :=
  hosoyaPolynomial_eq_sum_Icc_of_ediam_le (ediam_le_diam_of_connected hG)

/-- Evaluation formula for `hosoyaPolynomial G` at any real point `t : ℝ`. -/
theorem hosoyaPolynomial_eval [Fintype V] (G : SimpleGraph V) (t : ℝ) :
    (hosoyaPolynomial G).eval t =
      ∑ d ∈ Finset.Icc 1 (Fintype.card V), (distPairCount G d : ℝ) * t ^ d := by
  rw [hosoyaPolynomial_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp

/-- Evaluation formula for `hosoyaPolynomial G` truncated at any diameter bound `G.ediam ≤ D`. -/
theorem hosoyaPolynomial_eval_of_ediam_le [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : G.ediam ≤ D) (t : ℝ) :
    (hosoyaPolynomial G).eval t = ∑ d ∈ Finset.Icc 1 D, (distPairCount G d : ℝ) * t ^ d := by
  rw [hosoyaPolynomial_eq_sum_Icc_of_ediam_le hD, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp

/-- For a connected finite simple graph `G`, evaluating `hosoyaPolynomial G` at `t : ℝ` gives
`∑ d ∈ Finset.Icc 1 G.diam, (distPairCount G d : ℝ) * t ^ d`. -/
theorem hosoyaPolynomial_eval_eq_sum_diam [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (t : ℝ) :
    (hosoyaPolynomial G).eval t = ∑ d ∈ Finset.Icc 1 G.diam, (distPairCount G d : ℝ) * t ^ d :=
  hosoyaPolynomial_eval_of_ediam_le (ediam_le_diam_of_connected hG) t

/-- Any upper bound `G.ediam ≤ D` bounds `(hosoyaPolynomial G).natDegree ≤ D`. -/
theorem natDegree_hosoyaPolynomial_le_of_ediam_le [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : G.ediam ≤ D) : (hosoyaPolynomial G).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  rw [coeff_hosoyaPolynomial, Nat.cast_eq_zero]
  exact distPairCount_eq_zero_of_ediam_lt (lt_of_le_of_lt hD (by exact_mod_cast hm))

/-- For a connected finite simple graph `G`, `(hosoyaPolynomial G).natDegree ≤ G.diam`. -/
theorem natDegree_hosoyaPolynomial_le_diam [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    (hosoyaPolynomial G).natDegree ≤ G.diam :=
  natDegree_hosoyaPolynomial_le_of_ediam_le (ediam_le_diam_of_connected hG)

/-- On any nonempty finite vertex type, `(hosoyaPolynomial G).natDegree < Fintype.card V`. -/
theorem natDegree_hosoyaPolynomial_lt_card [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (hosoyaPolynomial G).natDegree < Fintype.card V := by
  have hle : (hosoyaPolynomial G).natDegree ≤ Fintype.card V - 1 := by
    rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    rw [coeff_hosoyaPolynomial, Nat.cast_eq_zero]
    have hm' : Fintype.card V - 1 < m := by exact_mod_cast hm
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    exact distPairCount_eq_zero_of_card_le G (by omega)
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- The empty simple graph `⊥` on any finite vertex type has Hosoya polynomial `0`. -/
@[simp, grind =]
theorem hosoyaPolynomial_bot [Fintype V] : hosoyaPolynomial (⊥ : SimpleGraph V) = 0 := by
  ext d
  rw [coeff_hosoyaPolynomial, Polynomial.coeff_zero, Nat.cast_eq_zero]
  rcases eq_or_ne d 0 with rfl | hd0
  · exact distPairCount_zero ⊥
  · have hd1 : 1 ≤ d := by omega
    rw [distPairCount_eq_card_sym2_dist ⊥ hd1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, SimpleGraph.dist_bot]
      omega

/-- Any finite simple graph on a subsingleton vertex type has Hosoya polynomial `0`. -/
theorem hosoyaPolynomial_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : hosoyaPolynomial G = 0 := by
  ext d
  rw [coeff_hosoyaPolynomial, Polynomial.coeff_zero, Nat.cast_eq_zero]
  rcases eq_or_ne d 0 with rfl | hd0
  · exact distPairCount_zero G
  · have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    exact distPairCount_eq_zero_of_card_le G (by omega)

/-- The complete graph `⊤` on a finite vertex type `V` has Hosoya polynomial
`(|V| * (|V| - 1) / 2) * X`. -/
theorem hosoyaPolynomial_top [Fintype V] :
    hosoyaPolynomial (⊤ : SimpleGraph V) =
      Polynomial.C ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) * Polynomial.X := by
  have hed : (⊤ : SimpleGraph V).ediam ≤ 1 := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · have hadj : (⊤ : SimpleGraph V).Adj u v := huv
      rw [(⊤ : SimpleGraph V).edist_eq_one_iff_adj.mpr hadj]
  rw [hosoyaPolynomial_eq_sum_Icc_of_ediam_le hed]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_singleton, pow_one]
  congr 1
  classical
  have h1 : distPairCount (⊤ : SimpleGraph V) 1 = Fintype.card V * (Fintype.card V - 1) / 2 := by
    rw [distPairCount_one, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
  have h2 : 2 * distPairCount (⊤ : SimpleGraph V) 1 = Fintype.card V * (Fintype.card V - 1) := by
    rw [h1]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  by_cases hV : Fintype.card V = 0
  · have hzero : distPairCount (⊤ : SimpleGraph V) 1 = 0 := by rw [h1, hV]
    rw [hzero, hV]
    simp
  · have hpos : 1 ≤ Fintype.card V := Nat.one_le_iff_ne_zero.mpr hV
    have hcast : ((2 * distPairCount (⊤ : SimpleGraph V) 1 : ℕ) : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := congrArg Nat.cast h2
    push_cast [Nat.cast_sub hpos] at hcast
    congr 1
    linarith

/-- Graph isomorphisms preserve `hosoyaPolynomial`. -/
theorem hosoyaPolynomial_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : hosoyaPolynomial G = hosoyaPolynomial H := by
  ext d
  simp only [coeff_hosoyaPolynomial, distPairCount_congr_iso e d]

/-- The Hosoya polynomial always vanishes at `t = 0`. -/
theorem hosoyaPolynomial_eval_zero [Fintype V] (G : SimpleGraph V) :
    (hosoyaPolynomial G).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hosoyaPolynomial, distPairCount_zero,
    Nat.cast_zero]

/-- Evaluating `hosoyaPolynomial G` at `t = 1` counts all unordered pairs of distinct vertices
when `G.ediam ≤ D`, yielding `|V| * (|V| - 1) / 2`. -/
theorem hosoyaPolynomial_eval_one_of_ediam_le [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : G.ediam ≤ D) :
    (hosoyaPolynomial G).eval 1 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  rw [hosoyaPolynomial_eval_of_ediam_le hD 1]
  have hsum : (∑ d ∈ Finset.Icc 1 D, (distPairCount G d : ℝ) * (1 : ℝ) ^ d) =
      ∑ d ∈ Finset.Icc 1 D, (distPairCount G d : ℝ) := by
    simp
  rw [hsum]
  have h2 := two_mul_sum_distPairCount_Icc_of_ediam_le hD
  by_cases hV : Fintype.card V = 0
  · rw [hV] at h2
    have hz : ∑ d ∈ Finset.Icc 1 D, distPairCount G d = 0 := by omega
    rw [← Nat.cast_sum, hz, hV]
    norm_num
  · have hpos : 1 ≤ Fintype.card V := Nat.one_le_iff_ne_zero.mpr hV
    have hcast : ((2 * ∑ d ∈ Finset.Icc 1 D, distPairCount G d : ℕ) : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := congrArg Nat.cast h2
    push_cast [Nat.cast_sub hpos] at hcast
    linarith

/-- In a connected finite simple graph `G`, `(hosoyaPolynomial G).eval 1 = |V| * (|V| - 1) / 2`. -/
theorem hosoyaPolynomial_eval_one_of_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (hosoyaPolynomial G).eval 1 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 :=
  hosoyaPolynomial_eval_one_of_ediam_le (ediam_le_diam_of_connected hG)

/-- Explicit sum representation of the formal derivative `(hosoyaPolynomial G).derivative`. -/
theorem derivative_hosoyaPolynomial_eq_sum [Fintype V] (G : SimpleGraph V) :
    (hosoyaPolynomial G).derivative =
      ∑ d ∈ Finset.Icc 1 (Fintype.card V),
        Polynomial.C ((d : ℝ) * (distPairCount G d : ℝ)) * Polynomial.X ^ (d - 1) := by
  rw [hosoyaPolynomial_def, Polynomial.derivative_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow, mul_comm (distPairCount G d : ℝ) (d : ℝ)]

/-- Truncated sum representation of `(hosoyaPolynomial G).derivative` under `G.ediam ≤ D`. -/
theorem derivative_hosoyaPolynomial_eq_sum_of_ediam_le [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : G.ediam ≤ D) :
    (hosoyaPolynomial G).derivative =
      ∑ d ∈ Finset.Icc 1 D,
        Polynomial.C ((d : ℝ) * (distPairCount G d : ℝ)) * Polynomial.X ^ (d - 1) := by
  rw [hosoyaPolynomial_eq_sum_Icc_of_ediam_le hD, Polynomial.derivative_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow, mul_comm (distPairCount G d : ℝ) (d : ℝ)]

/-- Diameter-sum representation of `(hosoyaPolynomial G).derivative` for connected `G`. -/
theorem derivative_hosoyaPolynomial_eq_sum_diam [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (hosoyaPolynomial G).derivative =
      ∑ d ∈ Finset.Icc 1 G.diam,
        Polynomial.C ((d : ℝ) * (distPairCount G d : ℝ)) * Polynomial.X ^ (d - 1) :=
  derivative_hosoyaPolynomial_eq_sum_of_ediam_le (ediam_le_diam_of_connected hG)

/-- Coefficients of `(hosoyaPolynomial G).derivative` equal `(d + 1) * distPairCount G (d + 1)`. -/
theorem coeff_derivative_hosoyaPolynomial [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    (hosoyaPolynomial G).derivative.coeff d =
      ((d + 1 : ℕ) : ℝ) * (distPairCount G (d + 1) : ℝ) := by
  rw [Polynomial.coeff_derivative, coeff_hosoyaPolynomial, mul_comm]
  push_cast
  rfl

/-- Evaluating the formal derivative `(hosoyaPolynomial G).derivative` at `1` equals the Wiener
index `(G.wienerIndex : ℝ)` for every finite simple graph `G`. -/
theorem derivative_hosoyaPolynomial_eval_one [Fintype V] (G : SimpleGraph V) :
    (hosoyaPolynomial G).derivative.eval 1 = (G.wienerIndex : ℝ) := by
  rw [derivative_hosoyaPolynomial_eq_sum, Polynomial.eval_finsetSum,
    wienerIndex_eq_sum_Icc_card_mul_distPairCount G]
  push_cast
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp

/-- The analytic real derivative of `t ↦ (hosoyaPolynomial G).eval t` at `t = 1` equals the
Wiener index `(G.wienerIndex : ℝ)` for every finite simple graph `G`. -/
theorem deriv_hosoyaPolynomial_eval_one [Fintype V] (G : SimpleGraph V) :
    deriv (fun t : ℝ ↦ (hosoyaPolynomial G).eval t) 1 = (G.wienerIndex : ℝ) := by
  rw [Polynomial.deriv, derivative_hosoyaPolynomial_eval_one]

/-- In a connected finite simple graph `G`, evaluating `(hosoyaPolynomial G).derivative` at `1`
equals `∑ d ∈ Finset.Icc 1 G.diam, (d : ℝ) * (distPairCount G d : ℝ)`. -/
theorem derivative_hosoyaPolynomial_eval_one_eq_sum_diam [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (hosoyaPolynomial G).derivative.eval 1 =
      ∑ d ∈ Finset.Icc 1 G.diam, (d : ℝ) * (distPairCount G d : ℝ) := by
  rw [derivative_hosoyaPolynomial_eval_one, wienerIndex_eq_sum_mul_distPairCount hG]
  push_cast
  rfl

/-- Concrete discrepancy witness on `sunGraph 3` (`diam = 2`): `((sunGraph 3).wienerIndex : ℝ)`
and `deriv (fun t : ℝ ↦ (hosoyaPolynomial (sunGraph 3)).eval t) 1` both equal `21`, whereas
`∑ k ∈ Finset.Icc 1 (sunGraph 3).diam, (k : ℝ) * (1 : ℝ) ^ k = 3` when the distance-pair count
factor `d(G, k)` is omitted. -/
theorem wienerIndex_sunGraph_three_ne_sum_index_pow_one :
    IsKSunGraph 3 (sunGraph 3) ∧ (sunGraph 3).Connected ∧ (sunGraph 3).diam = 2 ∧
      ((sunGraph 3).wienerIndex : ℝ) = 21 ∧
      deriv (fun t : ℝ ↦ (hosoyaPolynomial (sunGraph 3)).eval t) 1 = 21 ∧
      (∑ k ∈ Finset.Icc 1 (sunGraph 3).diam, (k : ℝ) * (1 : ℝ) ^ k) = 3 ∧
      ((sunGraph 3).wienerIndex : ℝ) ≠
        ∑ k ∈ Finset.Icc 1 (sunGraph 3).diam, (k : ℝ) * (1 : ℝ) ^ k := by
  have hsun : IsKSunGraph 3 (sunGraph 3) := isKSunGraph_sunGraph (by decide)
  have hconn : (sunGraph 3).Connected := connected_sunGraph (by decide)
  have hdiam : (sunGraph 3).diam = 2 := diam_sunGraph_three
  have hw : ((sunGraph 3).wienerIndex : ℝ) = 21 := by
    rw [wienerIndex_sunGraph (by decide)]
    norm_num
  have hderiv : deriv (fun t : ℝ ↦ (hosoyaPolynomial (sunGraph 3)).eval t) 1 = 21 := by
    rw [deriv_hosoyaPolynomial_eval_one, hw]
  have hsum : (∑ k ∈ Finset.Icc 1 (sunGraph 3).diam, (k : ℝ) * (1 : ℝ) ^ k) = 3 := by
    rw [hdiam]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc]
    simp
    norm_num
  refine ⟨hsun, hconn, hdiam, hw, hderiv, hsum, ?_⟩
  rw [hw, hsum]
  norm_num

end HosoyaAPI

/-! ### 2. Hosoya Polynomial of `k`-Sun Graphs -/

section SunGraphHosoya

variable {V : Type*}

private lemma distPairCount_sunGraph_one_real {k : ℕ} (hk : 3 ≤ k) :
    (distPairCount (sunGraph k) 1 : ℝ) = (1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3) := by
  have h := two_mul_distPairCount_sunGraph_one hk
  have hcast : ((2 * distPairCount (sunGraph k) 1 : ℕ) : ℝ) = ((k * (k + 3) : ℕ) : ℝ) :=
    congrArg Nat.cast h
  push_cast at hcast
  linarith

private lemma distPairCount_sunGraph_two_real {k : ℕ} (hk : 3 ≤ k) :
    (distPairCount (sunGraph k) 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rw [distPairCount_sunGraph_two hk]
  push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
  rfl

private lemma distPairCount_sunGraph_three_real {k : ℕ} (hk : 3 ≤ k) :
    (distPairCount (sunGraph k) 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 3) / 2 := by
  have h := two_mul_distPairCount_sunGraph_three hk
  have hcast : ((2 * distPairCount (sunGraph k) 3 : ℕ) : ℝ) = ((k * (k - 3) : ℕ) : ℝ) :=
    congrArg Nat.cast h
  push_cast [Nat.cast_sub hk] at hcast
  linarith

/-- Exact Hosoya polynomial of the canonical `k`-sun graph `sunGraph k` (`3 ≤ k`):
`H(sunGraph k, t) = (1 / 2) * k * (k + 3) * t + k * (k - 1) * t ^ 2 + k * (k - 3) / 2 * t ^ 3`.
-/
theorem hosoyaPolynomial_sunGraph {k : ℕ} (hk : 3 ≤ k) :
    hosoyaPolynomial (sunGraph k) =
      Polynomial.C ((1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3)) * Polynomial.X +
        Polynomial.C ((k : ℝ) * ((k : ℝ) - 1)) * Polynomial.X ^ 2 +
        Polynomial.C ((k : ℝ) * ((k : ℝ) - 3) / 2) * Polynomial.X ^ 3 := by
  rw [hosoyaPolynomial_eq_sum_Icc_of_ediam_le (ediam_sunGraph_le_three k)]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_one]
  rw [distPairCount_sunGraph_one_real hk, distPairCount_sunGraph_two_real hk,
    distPairCount_sunGraph_three_real hk, add_assoc]

/-- Evaluation formula for `hosoyaPolynomial (sunGraph k)` (`3 ≤ k`) at any `t : ℝ`. -/
theorem hosoyaPolynomial_sunGraph_eval {k : ℕ} (hk : 3 ≤ k) (t : ℝ) :
    (hosoyaPolynomial (sunGraph k)).eval t =
      (1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3) * t + (k : ℝ) * ((k : ℝ) - 1) * t ^ 2 +
        (k : ℝ) * ((k : ℝ) - 3) / 2 * t ^ 3 := by
  rw [hosoyaPolynomial_sunGraph hk]
  simp [mul_assoc]

/-- Exact Hosoya polynomial of any `k`-sun graph `G`:
`H(G, t) = (1 / 2) * k * (k + 3) * t + k * (k - 1) * t ^ 2 + k * (k - 3) / 2 * t ^ 3`. -/
theorem IsKSunGraph.hosoyaPolynomial_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) :
    hosoyaPolynomial G =
      Polynomial.C ((1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3)) * Polynomial.X +
        Polynomial.C ((k : ℝ) * ((k : ℝ) - 1)) * Polynomial.X ^ 2 +
        Polynomial.C ((k : ℝ) * ((k : ℝ) - 3) / 2) * Polynomial.X ^ 3 := by
  rw [hosoyaPolynomial_congr_iso hG.iso, hosoyaPolynomial_sunGraph hG.three_le]

/-- Evaluation formula for `hosoyaPolynomial G` at any `t : ℝ` for any `k`-sun graph `G`. -/
theorem IsKSunGraph.hosoyaPolynomial_eval [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) (t : ℝ) :
    (hosoyaPolynomial G).eval t =
      (1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3) * t + (k : ℝ) * ((k : ℝ) - 1) * t ^ 2 +
        (k : ℝ) * ((k : ℝ) - 3) / 2 * t ^ 3 := by
  rw [hosoyaPolynomial_congr_iso hG.iso, hosoyaPolynomial_sunGraph_eval hG.three_le t]

/-- Every sun graph `G` has the cubic Hosoya polynomial of a `k`-sun graph for some `3 ≤ k`. -/
theorem IsSunGraph.exists_hosoyaPolynomial_eq [Fintype V] {G : SimpleGraph V}
    (hG : IsSunGraph G) :
    ∃ k : ℕ, 3 ≤ k ∧
      hosoyaPolynomial G =
        Polynomial.C ((1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3)) * Polynomial.X +
          Polynomial.C ((k : ℝ) * ((k : ℝ) - 1)) * Polynomial.X ^ 2 +
          Polynomial.C ((k : ℝ) * ((k : ℝ) - 3) / 2) * Polynomial.X ^ 3 := by
  rw [isSunGraph_iff] at hG
  obtain ⟨k, hk⟩ := hG
  exact ⟨k, hk.three_le, hk.hosoyaPolynomial_eq⟩

/-- The `3`-sun graph `sunGraph 3` has Hosoya polynomial degree `2` (since `W_3(sunGraph 3) = 0`).
-/
theorem natDegree_hosoyaPolynomial_sunGraph_three :
    (hosoyaPolynomial (sunGraph 3)).natDegree = 2 := by
  refine le_antisymm (natDegree_hosoyaPolynomial_le_of_ediam_le ediam_sunGraph_three.le) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [coeff_hosoyaPolynomial, distPairCount_sunGraph_two (by decide)]
  norm_num

/-- Every `3`-sun graph `G` has Hosoya polynomial degree `2`. -/
theorem IsKSunGraph.natDegree_hosoyaPolynomial_three [Fintype V] {G : SimpleGraph V}
    (hG : IsKSunGraph 3 G) : (hosoyaPolynomial G).natDegree = 2 := by
  rw [hosoyaPolynomial_congr_iso hG.iso, natDegree_hosoyaPolynomial_sunGraph_three]

/-- For `4 ≤ k`, the canonical `k`-sun graph `sunGraph k` has Hosoya polynomial degree `3`. -/
theorem natDegree_hosoyaPolynomial_sunGraph_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    (hosoyaPolynomial (sunGraph k)).natDegree = 3 := by
  refine le_antisymm (natDegree_hosoyaPolynomial_le_of_ediam_le (ediam_sunGraph_le_three k)) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [coeff_hosoyaPolynomial, distPairCount_sunGraph_three_real (by omega)]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk3 : (k : ℝ) - 3 ≠ 0 := by
    have : (3 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 3 < k)
    linarith
  positivity

/-- For `4 ≤ k`, every `k`-sun graph `G` has Hosoya polynomial degree `3`. -/
theorem IsKSunGraph.natDegree_hosoyaPolynomial_of_four_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 4 ≤ k) (hG : IsKSunGraph k G) : (hosoyaPolynomial G).natDegree = 3 := by
  rw [hosoyaPolynomial_congr_iso hG.iso, natDegree_hosoyaPolynomial_sunGraph_of_four_le hk]

/-- For every `k`-sun graph `G`, the polynomial degree `(hosoyaPolynomial G).natDegree` equals the
graph diameter `G.diam`. -/
theorem IsKSunGraph.natDegree_hosoyaPolynomial_eq_diam [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) : (hosoyaPolynomial G).natDegree = G.diam := by
  rw [hosoyaPolynomial_congr_iso hG.iso, ← hG.iso.diam_eq]
  rcases eq_or_lt_of_le hG.three_le with rfl | hk4
  · rw [natDegree_hosoyaPolynomial_sunGraph_three, diam_sunGraph_three]
  · rw [natDegree_hosoyaPolynomial_sunGraph_of_four_le hk4, diam_sunGraph_of_four_le hk4]

end SunGraphHosoya

/-! ### 3. Wiener Index of Sun Graphs via the First Derivative -/

section DerivativeAndWiener

variable {V : Type*}

/-- Formal derivative of `hosoyaPolynomial (sunGraph k)` (`3 ≤ k`). -/
theorem derivative_hosoyaPolynomial_sunGraph {k : ℕ} (hk : 3 ≤ k) :
    (hosoyaPolynomial (sunGraph k)).derivative =
      Polynomial.C ((1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3)) +
        Polynomial.C (2 * (k : ℝ) * ((k : ℝ) - 1)) * Polynomial.X +
        Polynomial.C (3 * ((k : ℝ) * ((k : ℝ) - 3) / 2)) * Polynomial.X ^ 2 := by
  rw [hosoyaPolynomial_sunGraph hk]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X,
    Polynomial.derivative_C_mul_X_pow]
  norm_num
  ring

/-- Formal derivative of `hosoyaPolynomial G` for any `k`-sun graph `G`. -/
theorem IsKSunGraph.derivative_hosoyaPolynomial_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) :
    (hosoyaPolynomial G).derivative =
      Polynomial.C ((1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3)) +
        Polynomial.C (2 * (k : ℝ) * ((k : ℝ) - 1)) * Polynomial.X +
        Polynomial.C (3 * ((k : ℝ) * ((k : ℝ) - 3) / 2)) * Polynomial.X ^ 2 := by
  rw [hosoyaPolynomial_congr_iso hG.iso, derivative_hosoyaPolynomial_sunGraph hG.three_le]

/-- Analytic derivative of `s ↦ (hosoyaPolynomial G).eval s` at any `t : ℝ` for a `k`-sun graph
`G`. -/
theorem IsKSunGraph.deriv_hosoyaPolynomial_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) (t : ℝ) :
    deriv (fun s : ℝ ↦ (hosoyaPolynomial G).eval s) t =
      (1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3) + 2 * (k : ℝ) * ((k : ℝ) - 1) * t +
        3 * ((k : ℝ) * ((k : ℝ) - 3) / 2) * t ^ 2 := by
  rw [Polynomial.deriv, hG.derivative_hosoyaPolynomial_eq]
  simp [mul_assoc]

/-- Recomputing the Wiener index of any `k`-sun graph `G` as the derivative of `H(G, t)` at
`t = 1`, obtaining `(G.wienerIndex : ℝ) = k * (4 * k - 5)`. -/
theorem IsKSunGraph.wienerIndex_via_hosoyaPolynomial_deriv [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSunGraph k G) :
    (G.wienerIndex : ℝ) = deriv (fun t : ℝ ↦ (hosoyaPolynomial G).eval t) 1 ∧
      deriv (fun t : ℝ ↦ (hosoyaPolynomial G).eval t) 1 =
        (1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3) + 2 * (k : ℝ) * ((k : ℝ) - 1) +
          3 * ((k : ℝ) * ((k : ℝ) - 3) / 2) ∧
      (1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) + 3) + 2 * (k : ℝ) * ((k : ℝ) - 1) +
          3 * ((k : ℝ) * ((k : ℝ) - 3) / 2) =
        (k : ℝ) * (4 * (k : ℝ) - 5) := by
  refine ⟨(deriv_hosoyaPolynomial_eval_one G).symm, ?_, by ring⟩
  simpa using hG.deriv_hosoyaPolynomial_eq 1

/-- The cubic coefficient `(hosoyaPolynomial G).coeff 3` equals `(wienerPolarityIndex G : ℝ)` for
every finite simple graph `G`. -/
theorem coeff_hosoyaPolynomial_three_eq_wienerPolarityIndex [Fintype V] (G : SimpleGraph V) :
    (hosoyaPolynomial G).coeff 3 = (wienerPolarityIndex G : ℝ) := by
  rw [coeff_hosoyaPolynomial, wienerPolarityIndex_def]

end DerivativeAndWiener

/-! ### 4. Specialization to `S_3` and Concrete Benchmarks -/

section CorollaryAndBenchmarks

variable {V : Type*}

/-- Hosoya polynomial of the canonical `3`-sun graph `sunGraph 3`:
`H(sunGraph 3, t) = 9 * t + 6 * t ^ 2`. -/
theorem hosoyaPolynomial_sunGraph_three :
    hosoyaPolynomial (sunGraph 3) = 9 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
  rw [hosoyaPolynomial_sunGraph (by decide)]
  norm_num
  simp [Polynomial.C_ofNat]

/-- Evaluation formula for `hosoyaPolynomial (sunGraph 3)` at any `t : ℝ`:
`(hosoyaPolynomial (sunGraph 3)).eval t = 9 * t + 6 * t ^ 2`. -/
theorem hosoyaPolynomial_sunGraph_three_eval (t : ℝ) :
    (hosoyaPolynomial (sunGraph 3)).eval t = 9 * t + 6 * t ^ 2 := by
  rw [hosoyaPolynomial_sunGraph_three]
  simp

/-- Hosoya polynomial of any `3`-sun graph `G`:
`H(G, t) = 9 * t + 6 * t ^ 2`. -/
theorem IsKSunGraph.hosoyaPolynomial_three [Fintype V] {G : SimpleGraph V}
    (hG : IsKSunGraph 3 G) :
    hosoyaPolynomial G = 9 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
  rw [hosoyaPolynomial_congr_iso hG.iso, hosoyaPolynomial_sunGraph_three]

/-- Evaluation formula for `hosoyaPolynomial G` at any `t : ℝ` for any `3`-sun graph `G`:
`(hosoyaPolynomial G).eval t = 9 * t + 6 * t ^ 2`. -/
theorem IsKSunGraph.hosoyaPolynomial_three_eval [Fintype V] {G : SimpleGraph V}
    (hG : IsKSunGraph 3 G) (t : ℝ) :
    (hosoyaPolynomial G).eval t = 9 * t + 6 * t ^ 2 := by
  rw [hG.hosoyaPolynomial_three]
  simp

/-- Concrete benchmark on `sunGraph 3`: `H(sunGraph 3, t) = 9t + 6t^2`, degree `2`,
`H(S_3, 1) = 15`, `H'(S_3, 1) = 21 = W(S_3)`, and `W_P(S_3) = 0`. -/
theorem hosoyaPolynomial_sunGraph_three_benchmark :
    IsKSunGraph 3 (sunGraph 3) ∧
      hosoyaPolynomial (sunGraph 3) = 9 * Polynomial.X + 6 * Polynomial.X ^ 2 ∧
      (hosoyaPolynomial (sunGraph 3)).natDegree = 2 ∧
      (hosoyaPolynomial (sunGraph 3)).eval 1 = 15 ∧
      deriv (fun t : ℝ ↦ (hosoyaPolynomial (sunGraph 3)).eval t) 1 = 21 ∧
      ((sunGraph 3).wienerIndex : ℝ) = 21 ∧
      wienerPolarityIndex (sunGraph 3) = 0 := by
  have hsun : IsKSunGraph 3 (sunGraph 3) := isKSunGraph_sunGraph (by decide)
  refine ⟨hsun, hosoyaPolynomial_sunGraph_three, natDegree_hosoyaPolynomial_sunGraph_three, ?_, ?_,
    ?_, ?_⟩
  · rw [hosoyaPolynomial_sunGraph_three_eval]; norm_num
  · rw [deriv_hosoyaPolynomial_eval_one, wienerIndex_sunGraph (by decide)]; norm_num
  · rw [wienerIndex_sunGraph (by decide)]; norm_num
  · rw [wienerPolarityIndex_sunGraph (by decide)]

/-- Concrete benchmark on `sunGraph 4`: `H(sunGraph 4, t) = 14t + 12t^2 + 2t^3`, degree `3`,
`H(S_4, 1) = 28`, and `H'(S_4, 1) = 44 = W(S_4)`. -/
theorem hosoyaPolynomial_sunGraph_four_benchmark :
    IsKSunGraph 4 (sunGraph 4) ∧
      hosoyaPolynomial (sunGraph 4) =
        14 * Polynomial.X + 12 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 ∧
      (hosoyaPolynomial (sunGraph 4)).natDegree = 3 ∧
      (hosoyaPolynomial (sunGraph 4)).eval 1 = 28 ∧
      deriv (fun t : ℝ ↦ (hosoyaPolynomial (sunGraph 4)).eval t) 1 = 44 ∧
      ((sunGraph 4).wienerIndex : ℝ) = 44 := by
  have hsun : IsKSunGraph 4 (sunGraph 4) := isKSunGraph_sunGraph (by decide)
  have hpoly : hosoyaPolynomial (sunGraph 4) =
      14 * Polynomial.X + 12 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 := by
    rw [hosoyaPolynomial_sunGraph (by decide)]
    norm_num
    simp [Polynomial.C_ofNat]
  refine ⟨hsun, hpoly, natDegree_hosoyaPolynomial_sunGraph_of_four_le (by decide), ?_, ?_, ?_⟩
  · rw [hpoly]; norm_num
  · rw [deriv_hosoyaPolynomial_eval_one, wienerIndex_sunGraph (by decide)]; norm_num
  · rw [wienerIndex_sunGraph (by decide)]; norm_num

/-- Concrete benchmark on Figure 1's `5`-sun graph `sunGraph 5`:
`H(sunGraph 5, t) = 20t + 20t^2 + 5t^3`, degree `3`, `H(S_5, 1) = 45`, and
`H'(S_5, 1) = 75 = W(S_5)`. -/
theorem hosoyaPolynomial_sunGraph_five_benchmark :
    IsKSunGraph 5 (sunGraph 5) ∧
      hosoyaPolynomial (sunGraph 5) =
        20 * Polynomial.X + 20 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 ∧
      (hosoyaPolynomial (sunGraph 5)).natDegree = 3 ∧
      (hosoyaPolynomial (sunGraph 5)).eval 1 = 45 ∧
      deriv (fun t : ℝ ↦ (hosoyaPolynomial (sunGraph 5)).eval t) 1 = 75 ∧
      ((sunGraph 5).wienerIndex : ℝ) = 75 := by
  have hsun : IsKSunGraph 5 (sunGraph 5) := isKSunGraph_sunGraph (by decide)
  have hpoly : hosoyaPolynomial (sunGraph 5) =
      20 * Polynomial.X + 20 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 := by
    rw [hosoyaPolynomial_sunGraph (by decide)]
    norm_num
    simp [Polynomial.C_ofNat]
  refine ⟨hsun, hpoly, natDegree_hosoyaPolynomial_sunGraph_of_four_le (by decide), ?_, ?_, ?_⟩
  · rw [hpoly]; norm_num
  · rw [deriv_hosoyaPolynomial_eval_one, wienerIndex_sunGraph (by decide)]; norm_num
  · rw [wienerIndex_sunGraph (by decide)]; norm_num

/-- Non-sun benchmark on the complete graph `⊤ : SimpleGraph (Fin 4)`: `H(K_4, t) = 6t`,
`H(K_4, 1) = 6`, and `H'(K_4, 1) = 6 = W(K_4)`. -/
theorem hosoyaPolynomial_complete_fin_four_benchmark :
    hosoyaPolynomial (⊤ : SimpleGraph (Fin 4)) = 6 * Polynomial.X ∧
      (hosoyaPolynomial (⊤ : SimpleGraph (Fin 4))).eval 1 = 6 ∧
      deriv (fun t : ℝ ↦ (hosoyaPolynomial (⊤ : SimpleGraph (Fin 4))).eval t) 1 = 6 ∧
      ((⊤ : SimpleGraph (Fin 4)).wienerIndex : ℝ) = 6 := by
  have hpoly : hosoyaPolynomial (⊤ : SimpleGraph (Fin 4)) = 6 * Polynomial.X := by
    rw [hosoyaPolynomial_top]
    norm_num
    simp [Polynomial.C_ofNat]
  refine ⟨hpoly, ?_, ?_, ?_⟩
  · rw [hpoly]; norm_num
  · rw [deriv_hosoyaPolynomial_eval_one, SimpleGraph.wienerIndex_top]; norm_num
  · rw [SimpleGraph.wienerIndex_top]; norm_num

end CorollaryAndBenchmarks

end Papers.arxiv_1603_06099
