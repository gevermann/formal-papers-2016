module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Makarychev, Yury Makarychev, "A
   Union of Euclidean Metric Spaces is Euclidean", arXiv:1602.08426,
   https://arxiv.org/abs/1602.08426, DOI: https://doi.org/10.19086/da.876. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1602_08426.BipartiteLaplacian
public import Papers.arxiv_1602_08426.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_1602_08426.RudinShapiroWalsh

/-!
# Lower Bound on Euclidean Distortion for Unions of Metric Spaces

This module formalizes Section 3 and the lower-bound claims of Section 1.2 from Konstantin
Makarychev and Yury Makarychev, *"A Union of Euclidean Metric Spaces is Euclidean"*
(`arXiv:1602.08426`, Discrete Analysis 2016:14), under standard Lean axioms.

Because the paper's probabilistic argument for Lemma 3.1 (using uniform random `G(n, n, 1/2)`)
fails for `1 ≤ n ≤ 3` and has success probability `< 2/3` for large `n` (formalized in
`Papers/arxiv_1602_08426/Errata.lean`), we give an explicit deterministic proof of
`lemma_edge_decomp` for all `n ≥ 4`:
* For `n ≥ 784`, a Rudin--Shapiro-weighted Walsh--Hadamard sign matrix partitions `K_{n,n}` with
  explicit spectral error at most `28 / √n`.
* For `4 ≤ n < 784`, a balanced cycle partition `(G₁, G₂)` makes both `G₁` and `G₂` connected, and
  sphere compactness on zero-sum vectors provides a uniform constant `c` valid for all `n ≥ 4`.

## Main declarations

* `Papers.arxiv_1602_08426.lemma_edge_decomp`: deterministic spectral edge decomposition of
  `K_{n,n}` into `(G₁, G₂)` for all `n ≥ 4` (Lemma 3.1).
* `Papers.arxiv_1602_08426.lemma_P_ineq`,
  `Papers.arxiv_1602_08426.lemma_P_ineq_euclidean`: edge-expectation comparison between `Gᵢ`
  and `K_{n,n}` (Lemma 3.2).
* `Papers.arxiv_1602_08426.theorem_lowerbound`: for every `ε > 0`, construction of a finite
  metric space `X = A ∪ B` with `A, B` isometric to `(n - 1)`-dimensional regular simplices and
  every `ℓ₂^∞` embedding having distortion at least `3 - ε` (Theorem 1.2).
* `Papers.arxiv_1602_08426.three_le_unionEuclideanDistortion`,
  `Papers.arxiv_1602_08426.max_le_unionEuclideanDistortion`: universal lower bounds
  `3 ≤ D(D_A, D_B)` (for `1 ≤ D_A, D_B`) and `max D_A D_B ≤ D(D_A, D_B)` (for `0 ≤ D_A, D_B`).

## Source correspondence

* Section 1.2, Theorem 1.2 (`makarychev2016.tex:223-232`) — `theorem_lowerbound`,
  `three_le_unionEuclideanDistortion`, `max_le_unionEuclideanDistortion`.
* Section 3, Lemmas 3.1–3.2 & Theorem 1.2 (`makarychev2016.tex:564-649`) — `lemma_edge_decomp`,
  `lemma_P_ineq`, `theorem_lowerbound`.

## Formalization notes

See `Papers/arxiv_1602_08426/Errata.lean` and the `## Formalization Notes` section of `README.md`
for formal disproofs of the `1 ≤ n ≤ 3` cases and the `≥ 2/3` probability bound on uniform random
`G(n, n, 1/2)` in the original proof of Lemma 3.1.
-/

open scoped ENNReal NNReal

namespace Papers.arxiv_1602_08426

public section

/-! ### Rudin--Shapiro Edge Partition and Spectral Domination (Lemma 3.1) -/

private noncomputable def rsGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => rsSign i.1 j.1 = 1
    | Sum.inr j, Sum.inl i => rsSign i.1 j.1 = 1
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

private noncomputable def rsComplGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => rsSign i.1 j.1 ≠ 1
    | Sum.inr j, Sum.inl i => rsSign i.1 j.1 ≠ 1
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

private lemma rsGraph_le {n : ℕ} (u v : Fin n ⊕ Fin n) :
    (rsGraph n).Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v := by
  rcases u with a | b <;> rcases v with a' | b' <;> simp [rsGraph, completeBipartiteGraph_adj]

private lemma rsComplGraph_le {n : ℕ} (u v : Fin n ⊕ Fin n) :
    (rsComplGraph n).Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v := by
  rcases u with a | b <;> rcases v with a' | b' <;> simp [rsComplGraph, completeBipartiteGraph_adj]

private lemma rsGraph_part {n : ℕ} (u v : Fin n ⊕ Fin n)
    (hK : (completeBipartiteGraph (Fin n) (Fin n)).Adj u v) :
    (rsGraph n).Adj u v ↔ ¬ (rsComplGraph n).Adj u v := by
  rcases u with a | b <;> rcases v with a' | b' <;>
    simp_all [rsGraph, rsComplGraph, completeBipartiteGraph_adj]

private lemma rsGraph_spectral_error {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hG : ∀ u v, G.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hsgn : ∃ ε ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ i j : Fin n,
      (if G.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0) - 1 / 2 =
        ε * (rsSign i.1 j.1 / 2))
    (x : Fin n ⊕ Fin n → ℝ) :
    |Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x -
        (1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ
          ((completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) x x| ≤
      (14 / Real.sqrt n) * ((1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ
        ((completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) x x) := by
  let K := completeBipartiteGraph (Fin n) (Fin n)
  let c₀ : ℝ := ((∑ i : Fin n, x (Sum.inl i)) + ∑ j : Fin n, x (Sum.inr j)) / (2 * (n : ℝ))
  let u : Fin n → ℝ := fun i ↦ x (Sum.inl i) - c₀
  let v : Fin n → ℝ := fun j ↦ x (Sum.inr j) - c₀
  let x' : Fin n ⊕ Fin n → ℝ := Sum.elim u v
  have hx' : x' = fun w ↦ x w - c₀ := by ext (i | j) <;> rfl
  rw [← lapMatrix_toLinearMap₂'_sub_const G x c₀, ← lapMatrix_toLinearMap₂'_sub_const K x c₀, ← hx']
  have hsum_uv : ∑ i : Fin n, u i + ∑ j : Fin n, v j = 0 := by
    simp only [u, v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
    dsimp [c₀]; field_simp [h2n]; ring
  have hK_adj : ∀ i j : Fin n, K.Adj (Sum.inl i) (Sum.inr j) := fun i j ↦ by
    simp [K, completeBipartiteGraph_adj]
  have hK_lower : ((n : ℝ) / 2) * (∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2) ≤
      (1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x' x' := by
    rw [bipartite_lapMatrix_toLinearMap₂' K (fun _ _ h ↦ h)]
    have hK_eq :
        (∑ i : Fin n, ∑ j : Fin n, if K.Adj (Sum.inl i) (Sum.inr j) then
          (x' (Sum.inl i) - x' (Sum.inr j)) ^ 2 else 0) =
          (n : ℝ) * (∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2) -
            2 * (∑ i : Fin n, u i) * (∑ j : Fin n, v j) := by
      simp only [hK_adj, ↓reduceIte, x', Sum.elim_inl, Sum.elim_inr]
      have hsq : ∀ i j : Fin n, (u i - v j) ^ 2 = u i ^ 2 - 2 * (u i * v j) + v j ^ 2 :=
        fun i j ↦ by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hK_eq, (by linarith : ∑ j : Fin n, v j = -∑ i : Fin n, u i)]
    nlinarith [sq_nonneg (∑ i : Fin n, u i)]
  obtain ⟨ε, hε, hdiff⟩ := hsgn
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hLHS :
      Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x' x' -
          (1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x' x' =
        (ε / 2) * ∑ i : Fin n, ∑ j : Fin n,
          (rsSign i.1 j.1 * u i ^ 2 + rsSign i.1 j.1 * v j ^ 2 -
            2 * (rsSign i.1 j.1 * u i * v j)) := by
    rw [bipartite_lapMatrix_toLinearMap₂' G hG, bipartite_lapMatrix_toLinearMap₂' K (fun _ _ h ↦ h),
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if G.Adj (Sum.inl i) (Sum.inr j) then (u i - v j) ^ 2 else 0) -
        1 / 2 * (if K.Adj (Sum.inl i) (Sum.inr j) then (u i - v j) ^ 2 else 0) = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hK_adj i j) h]
    have hite : (if G.Adj (Sum.inl i) (Sum.inr j) then (u i - v j) ^ 2 else 0) =
        (if G.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0) * (u i - v j) ^ 2 := by
      split_ifs <;> ring
    rw [hite]; calc
      _ = ((if G.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0) - 1 / 2) * (u i - v j) ^ 2 := by
          ring
      _ = (ε * (rsSign i.1 j.1 / 2)) * (u i - v j) ^ 2 := by rw [hdiff i j]
      _ = _ := by ring
  have hRHS :
      (∑ i : Fin n, ∑ j : Fin n, (rsSign i.1 j.1 * u i ^ 2 + rsSign i.1 j.1 * v j ^ 2 -
        2 * (rsSign i.1 j.1 * u i * v j))) =
        ∑ i : Fin n, (∑ j : Fin n, rsSign i.1 j.1) * u i ^ 2 +
          ∑ j : Fin n, (∑ i : Fin n, rsSign i.1 j.1) * v j ^ 2 -
          2 * ∑ i : Fin n, ∑ j : Fin n, rsSign i.1 j.1 * u i * v j := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1; congr 1; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  let S2 : ℝ := ∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2
  have hterm1 : |∑ i : Fin n, (∑ j : Fin n, rsSign i.1 j.1) * u i ^ 2| ≤
      12 * Real.sqrt n * ∑ i : Fin n, u i ^ 2 := by
    calc
      _ ≤ ∑ i : Fin n, |(∑ j : Fin n, rsSign i.1 j.1) * u i ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |∑ j : Fin n, rsSign i.1 j.1| * u i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg (u i))]
      _ ≤ ∑ i : Fin n, (12 * Real.sqrt n) * u i ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (rsSign_row_sum_bound n i.1) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]
  have hterm2 : |∑ j : Fin n, (∑ i : Fin n, rsSign i.1 j.1) * v j ^ 2| ≤
      12 * Real.sqrt n * ∑ j : Fin n, v j ^ 2 := by
    calc
      _ ≤ ∑ j : Fin n, |(∑ i : Fin n, rsSign i.1 j.1) * v j ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |∑ i : Fin n, rsSign i.1 j.1| * v j ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg (v j))]
      _ ≤ ∑ j : Fin n, (12 * Real.sqrt n) * v j ^ 2 := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (rsSign_col_sum_bound n j.1) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]
  have hsqrt2 : Real.sqrt (2 * n) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      (Real.sqrt_nonneg _)
  have h2b : 2 * |∑ i : Fin n, ∑ j : Fin n, rsSign i.1 j.1 * u i * v j| ≤
      2 * Real.sqrt n * S2 := by
    have := mul_le_mul_of_nonneg_left (rsSign_bilinear_bound hn u v) (by norm_num : (0 : ℝ) ≤ 2)
    have hS2_nn : 0 ≤ S2 := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  have hinner :
      |∑ i : Fin n, (∑ j : Fin n, rsSign i.1 j.1) * u i ^ 2 +
        ∑ j : Fin n, (∑ i : Fin n, rsSign i.1 j.1) * v j ^ 2 -
        2 * ∑ i : Fin n, ∑ j : Fin n, rsSign i.1 j.1 * u i * v j| ≤
        14 * Real.sqrt n * S2 := by
    have h1 := abs_sub
      (∑ i : Fin n, (∑ j : Fin n, rsSign i.1 j.1) * u i ^ 2 +
        ∑ j : Fin n, (∑ i : Fin n, rsSign i.1 j.1) * v j ^ 2)
      (2 * ∑ i : Fin n, ∑ j : Fin n, rsSign i.1 j.1 * u i * v j)
    have h2 := abs_add_le
      (∑ i : Fin n, (∑ j : Fin n, rsSign i.1 j.1) * u i ^ 2)
      (∑ j : Fin n, (∑ i : Fin n, rsSign i.1 j.1) * v j ^ 2)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith [show 12 * Real.sqrt n * ∑ i : Fin n, u i ^ 2 +
        12 * Real.sqrt n * ∑ j : Fin n, v j ^ 2 + 2 * Real.sqrt n * S2 =
        14 * Real.sqrt n * S2 by dsimp [S2]; ring]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hbound1 : |Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x' x' -
        (1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x' x'| ≤ (7 * Real.sqrt n) * S2 := by
    rw [hLHS, hRHS, abs_mul, abs_div, hε_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hS2_le : (n : ℝ) * S2 ≤ Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x' x' := by
    dsimp [S2] at hK_lower ⊢; linarith
  have hn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc
    _ ≤ (7 * Real.sqrt n) * S2 := hbound1
    _ = (7 / Real.sqrt n) * (Real.sqrt n * Real.sqrt n * S2) := by
        field_simp [hsqrt_pos.ne']
    _ = (7 / Real.sqrt n) * ((n : ℝ) * S2) := by rw [hn_sq]
    _ ≤ (7 / Real.sqrt n) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x' x' :=
        mul_le_mul_of_nonneg_left hS2_le (by positivity)
    _ = _ := by ring

private lemma spectral_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    {δ₀ δ : ℝ} (hδ₀ : 0 ≤ δ₀) (hδ : δ₀ ≤ δ)
    (h1 : Matrix.PosSemidef ((1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ₀)⁻¹ • G.lapMatrix ℝ))
    (h2 : Matrix.PosSemidef ((1 + δ₀) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ)) :
    Matrix.PosSemidef ((1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ)⁻¹ • G.lapMatrix ℝ) ∧
      Matrix.PosSemidef ((1 + δ) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) := by
  have hinv_le : (1 + δ)⁻¹ ≤ (1 + δ₀)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hG_psd := SimpleGraph.posSemidef_lapMatrix ℝ G
  exact ⟨(show (1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ)⁻¹ • G.lapMatrix ℝ =
      ((1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ₀)⁻¹ • G.lapMatrix ℝ) +
        ((1 + δ₀)⁻¹ - (1 + δ)⁻¹) • G.lapMatrix ℝ by ext i j; simp; ring) ▸
      h1.add (hG_psd.smul (sub_nonneg.mpr hinv_le)),
    (show (1 + δ) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ =
      ((1 + δ₀) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) +
        (δ - δ₀) • G.lapMatrix ℝ by ext i j; simp; ring) ▸
      h2.add (hG_psd.smul (sub_nonneg.mpr hδ))⟩

private lemma spectral_large_n {n : ℕ} (hn : 784 ≤ n) (δ : ℝ) (hδ : 28 / Real.sqrt n ≤ δ) :
    let K := completeBipartiteGraph (Fin n) (Fin n)
    ∀ [DecidableRel (rsGraph n).Adj] [DecidableRel (rsComplGraph n).Adj] [DecidableRel K.Adj],
      Matrix.PosSemidef ((1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ)⁻¹ • (rsGraph n).lapMatrix ℝ) ∧
      Matrix.PosSemidef ((1 + δ) • (rsGraph n).lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) ∧
      Matrix.PosSemidef ((1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ)⁻¹ • (rsComplGraph n).lapMatrix ℝ) ∧
      Matrix.PosSemidef ((1 + δ) • (rsComplGraph n).lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) := by
  intro K _ _ _
  have hn1 : 1 ≤ n := by omega
  have hsqrt_ge : (28 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  let η : ℝ := 14 / Real.sqrt n
  have hη_half : η ≤ 1 / 2 := by dsimp [η]; rw [div_le_iff₀ (by positivity)]; linarith
  let δ₀ : ℝ := 28 / Real.sqrt n
  have hstep : ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      (∀ u v, G.Adj u v → K.Adj u v) →
      (∃ ε ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ i j : Fin n,
        (if G.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0) - 1 / 2 =
          ε * (rsSign i.1 j.1 / 2)) →
      Matrix.PosSemidef ((1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ)⁻¹ • G.lapMatrix ℝ) ∧
        Matrix.PosSemidef ((1 + δ) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) := by
    intro G _ hG hsgn
    have hK_symm := SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := K)
    have hG_symm := SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := G)
    have hK_nn : ∀ x, 0 ≤ Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x := fun x ↦ by
      rw [Matrix.toLinearMap₂'_apply', ← star_trivial x]
      exact (SimpleGraph.posSemidef_lapMatrix ℝ K).dotProduct_mulVec_nonneg x
    have h1 : Matrix.PosSemidef ((1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ₀)⁻¹ • G.lapMatrix ℝ) := by
      rw [posSemidef_sub_iff_quadratic (isSymm_smul _ hK_symm) (isSymm_smul _ hG_symm)]
      intro x
      have hup : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x ≤
          (1 + η) * ((1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x) := by
        linarith [(abs_le.mp (rsGraph_spectral_error hn1 G hG hsgn x)).2]
      have h12 : 1 + η ≤ 1 + δ₀ := by dsimp [δ₀, η]; gcongr; norm_num
      have hle : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x ≤
          (1 + δ₀) * ((1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x) :=
        hup.trans (mul_le_mul_of_nonneg_right h12 (by linarith [hK_nn x]))
      have hpos0 : 0 < 1 + δ₀ := by dsimp [δ₀]; positivity
      have hinv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos0.le)
      rw [← mul_assoc, inv_mul_cancel₀ hpos0.ne', one_mul] at hinv
      simpa [Matrix.toLinearMap₂'_apply', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        hinv
    have h2 : Matrix.PosSemidef ((1 + δ₀) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) := by
      rw [posSemidef_sub_iff_quadratic (isSymm_smul _ hG_symm) (isSymm_smul _ hK_symm)]
      intro x
      have hlo : (1 - η) * ((1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x) ≤
          Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x := by
        linarith [(abs_le.mp (rsGraph_spectral_error hn1 G hG hsgn x)).1]
      have hprod : 1 ≤ (1 + δ₀) * (1 - η) := by
        have hη_nn : 0 ≤ η := by dsimp [η]; positivity
        have : δ₀ = 2 * η := by dsimp [δ₀, η]; ring
        rw [this]; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 1 + δ₀)
      have hmul2 := mul_le_mul_of_nonneg_right hprod
        (by linarith [hK_nn x] : 0 ≤ (1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x)
      have hfinal : (1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x ≤
          (1 + δ₀) * Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x :=
        calc
          _ = 1 * ((1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x) :=
              (one_mul _).symm
          _ ≤ (1 + δ₀) * (1 - η) *
              ((1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x) := hmul2
          _ = (1 + δ₀) * ((1 - η) *
              ((1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x)) := mul_assoc _ _ _
          _ ≤ (1 + δ₀) * Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x := hmul
      simpa [Matrix.toLinearMap₂'_apply', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        hfinal
    exact spectral_monotone G K (by positivity) hδ h1 h2
  have hsgn1 : ∃ ε ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ i j : Fin n,
      (if (rsGraph n).Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0) - 1 / 2 =
        ε * (rsSign i.1 j.1 / 2) := ⟨1, Or.inl rfl, fun i j ↦ by
    rcases rsSign_pm_one i.1 j.1 with h | h <;> simp [rsGraph, h] <;> norm_num⟩
  have hsgn2 : ∃ ε ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ i j : Fin n,
      (if (rsComplGraph n).Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0) - 1 / 2 =
        ε * (rsSign i.1 j.1 / 2) := ⟨-1, Or.inr rfl, fun i j ↦ by
    rcases rsSign_pm_one i.1 j.1 with h | h <;> simp [rsComplGraph, h]; norm_num⟩
  have r1 := hstep (rsGraph n) rsGraph_le hsgn1
  have r2 := hstep (rsComplGraph n) rsComplGraph_le hsgn2
  exact ⟨r1.1, r1.2, r2.1, r2.2⟩

/-- **Lemma 3.1**: For every `n ≥ 4`, the complete bipartite graph
`K_{n,n}` admits an edge-partition `(G₁, G₂)` whose Laplacians satisfy
`(1 + δ)⁻¹ Lᵢ ⪯ (1 / 2) L_K ⪯ (1 + δ) Lᵢ` with `δ = c / √n` for a universal constant `c > 0`. -/
theorem lemma_edge_decomp :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n →
      ∃ G₁ G₂ : SimpleGraph (Fin n ⊕ Fin n),
        (∀ u v, G₁.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v) ∧
        (∀ u v, G₂.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v) ∧
        (∀ u v, (completeBipartiteGraph (Fin n) (Fin n)).Adj u v →
          (G₁.Adj u v ↔ ¬ G₂.Adj u v)) ∧
        (let δ := c / Real.sqrt n
        ∀ [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
          [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj],
          Matrix.PosSemidef ((1 / 2 : ℝ) •
            (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
            (1 + δ)⁻¹ • G₁.lapMatrix ℝ) ∧
          Matrix.PosSemidef ((1 + δ) • G₁.lapMatrix ℝ -
            (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) ∧
          Matrix.PosSemidef ((1 / 2 : ℝ) •
            (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
            (1 + δ)⁻¹ • G₂.lapMatrix ℝ) ∧
          Matrix.PosSemidef ((1 + δ) • G₂.lapMatrix ℝ -
            (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ)) := by
  classical
  have hsmall : ∀ n : ℕ, 4 ≤ n → ∃ κ : ℝ, 0 < κ ∧
      (∀ [DecidableRel (cycleBipartiteGraph n).Adj]
        [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj],
        Matrix.PosSemidef (κ • (cycleBipartiteGraph n).lapMatrix ℝ -
          (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ)) ∧
      (∀ [DecidableRel (cycleComplBipartiteGraph n).Adj]
        [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj],
        Matrix.PosSemidef (κ • (cycleComplBipartiteGraph n).lapMatrix ℝ -
          (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ)) := by
    intro n hn
    obtain ⟨κ₁, hκ₁_pos, hκ₁⟩ := exists_kappa_of_connected_bipartite (by omega)
      (cycleBipartiteGraph n) cycleBipartiteGraph_le (cycleBipartiteGraph_connected hn)
    obtain ⟨κ₂, hκ₂_pos, hκ₂⟩ := exists_kappa_of_connected_bipartite (by omega)
      (cycleComplBipartiteGraph n) cycleComplBipartiteGraph_le
      (cycleComplBipartiteGraph_connected hn)
    let κ := max κ₁ κ₂
    refine ⟨κ, lt_max_of_lt_left hκ₁_pos, fun {_} {_} ↦ ?_, fun {_} {_} ↦ ?_⟩
    · rw [show κ • (cycleBipartiteGraph n).lapMatrix ℝ -
          (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ =
          (κ₁ • (cycleBipartiteGraph n).lapMatrix ℝ -
            (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) +
          (κ - κ₁) • (cycleBipartiteGraph n).lapMatrix ℝ by ext i j; simp; ring]
      exact hκ₁.add ((SimpleGraph.posSemidef_lapMatrix ℝ _).smul (sub_nonneg.mpr (le_max_left _ _)))
    · rw [show κ • (cycleComplBipartiteGraph n).lapMatrix ℝ -
          (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ =
          (κ₂ • (cycleComplBipartiteGraph n).lapMatrix ℝ -
            (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) +
          (κ - κ₂) • (cycleComplBipartiteGraph n).lapMatrix ℝ by ext i j; simp; ring]
      exact hκ₂.add ((SimpleGraph.posSemidef_lapMatrix ℝ _).smul
        (sub_nonneg.mpr (le_max_right _ _)))
  choose κ hκ using hsmall
  let term : ℕ → ℝ := fun m ↦ if hm : 4 ≤ m then Real.sqrt m * max 1 ((κ m hm) / 2) else 0
  have hterm_nn : ∀ m, 0 ≤ term m := fun m ↦ by dsimp [term]; split_ifs <;> positivity
  let c : ℝ := 28 + ∑ m ∈ Finset.Ico 4 784, term m
  have hc_pos : 0 < c := by
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 4 784, term m := Finset.sum_nonneg fun m _ ↦ hterm_nn m
    linarith
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  by_cases hn_big : 784 ≤ n
  · refine ⟨rsGraph n, rsComplGraph n, rsGraph_le, rsComplGraph_le, rsGraph_part, ?_⟩
    intro δ _ _ _
    have hc28 : 28 ≤ c := by
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 4 784, term m := Finset.sum_nonneg fun m _ ↦ hterm_nn m
      dsimp [c]; linarith
    exact spectral_large_n hn_big δ (div_le_div_of_nonneg_right hc28 (Real.sqrt_nonneg _))
  · push Not at hn_big
    refine ⟨cycleBipartiteGraph n, cycleComplBipartiteGraph n, cycleBipartiteGraph_le,
      cycleComplBipartiteGraph_le, cycleBipartiteGraph_part, ?_⟩
    intro δ _ _ _
    let K := completeBipartiteGraph (Fin n) (Fin n)
    have hterm_le : Real.sqrt n * max 1 ((κ n hn) / 2) ≤ c := by
      have hle_sum := Finset.single_le_sum (fun m _ ↦ hterm_nn m) (Finset.mem_Ico.mpr ⟨hn, hn_big⟩)
      have heq : term n = Real.sqrt n * max 1 ((κ n hn) / 2) := by dsimp [term]; split_ifs; rfl
      dsimp [c]; linarith
    have hδ_ge : max 1 ((κ n hn) / 2) ≤ δ := by
      dsimp [δ]; rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
    have hδ1 : 1 ≤ δ := (le_max_left _ _).trans hδ_ge
    have hδκ : (κ n hn) / 2 ≤ δ := (le_max_right _ _).trans hδ_ge
    have hstep : ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
        (∀ u v, G.Adj u v → K.Adj u v) →
        Matrix.PosSemidef ((κ n hn) • G.lapMatrix ℝ - K.lapMatrix ℝ) →
        Matrix.PosSemidef ((1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ)⁻¹ • G.lapMatrix ℝ) ∧
          Matrix.PosSemidef ((1 + δ) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) := by
      intro G _ hG hκG
      have hG_psd := SimpleGraph.posSemidef_lapMatrix ℝ G
      constructor
      · have hinv : (1 + δ)⁻¹ ≤ (1 / 2 : ℝ) := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        rw [show (1 / 2 : ℝ) • K.lapMatrix ℝ - (1 + δ)⁻¹ • G.lapMatrix ℝ =
            (1 / 2 : ℝ) • (K.lapMatrix ℝ - G.lapMatrix ℝ) +
              ((1 / 2 : ℝ) - (1 + δ)⁻¹) • G.lapMatrix ℝ by ext i j; simp; ring]
        exact ((posSemidef_lapMatrix_sub_of_le G hG).smul (by norm_num)).add
          (hG_psd.smul (sub_nonneg.mpr hinv))
      · have hhalf : (1 / 2 : ℝ) • ((κ n hn) • G.lapMatrix ℝ - K.lapMatrix ℝ) =
            ((κ n hn) / 2) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ := by ext i j; simp; ring
        have hbase : Matrix.PosSemidef
            (((κ n hn) / 2) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) :=
          hhalf ▸ (hκG.smul (by norm_num))
        rw [show (1 + δ) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ =
            (((κ n hn) / 2) • G.lapMatrix ℝ - (1 / 2 : ℝ) • K.lapMatrix ℝ) +
              (1 + δ - (κ n hn) / 2) • G.lapMatrix ℝ by ext i j; simp; ring]
        exact hbase.add (hG_psd.smul (by linarith))
    have r1 := hstep (cycleBipartiteGraph n) cycleBipartiteGraph_le (hκ n hn).2.1
    have r2 := hstep (cycleComplBipartiteGraph n) cycleComplBipartiteGraph_le (hκ n hn).2.2
    exact ⟨r1.1, r1.2, r2.1, r2.2⟩

private lemma lemma_edge_decomp_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 4 ≤ n ∧ ∃ G₁ G₂ : SimpleGraph (Fin n ⊕ Fin n),
      (∀ u v, G₁.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v) ∧
      (∀ u v, G₂.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v) ∧
      (∀ u v, (completeBipartiteGraph (Fin n) (Fin n)).Adj u v →
        (G₁.Adj u v ↔ ¬ G₂.Adj u v)) ∧
      (∀ [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
        [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj],
        Matrix.PosSemidef ((1 / 2 : ℝ) •
          (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
          (1 + δ)⁻¹ • G₁.lapMatrix ℝ) ∧
        Matrix.PosSemidef ((1 + δ) • G₁.lapMatrix ℝ -
          (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ) ∧
        Matrix.PosSemidef ((1 / 2 : ℝ) •
          (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ -
          (1 + δ)⁻¹ • G₂.lapMatrix ℝ) ∧
        Matrix.PosSemidef ((1 + δ) • G₂.lapMatrix ℝ -
          (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ)) := by
  obtain ⟨c, hc, hdecomp⟩ := lemma_edge_decomp
  obtain ⟨N, hN⟩ := exists_nat_gt ((c / δ) ^ 2)
  let n := max 4 N
  have hcδ_le : c / Real.sqrt n ≤ δ := by
    have hsq : (c / δ) ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_right 4 N)
    have hlt := (Real.lt_sqrt (by positivity)).mpr hsq
    rw [div_lt_iff₀ hδ] at hlt
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith)
  obtain ⟨G₁, G₂, hG₁, hG₂, hpart, hspec⟩ := hdecomp n (le_max_left 4 N)
  refine ⟨n, le_max_left 4 N, G₁, G₂, hG₁, hG₂, hpart, fun {_} {_} {_} ↦ ?_⟩
  obtain ⟨a1, a2, b1, b2⟩ := hspec
  have hδ₀ : 0 ≤ c / Real.sqrt n := div_nonneg hc.le (Real.sqrt_nonneg _)
  have m1 := spectral_monotone G₁ (completeBipartiteGraph (Fin n) (Fin n)) hδ₀ hcδ_le a1 a2
  have m2 := spectral_monotone G₂ (completeBipartiteGraph (Fin n) (Fin n)) hδ₀ hcδ_le b1 b2
  exact ⟨m1.1, m1.2, m2.1, m2.2⟩

/-! ### Edge-Expectation Comparison (Lemma 3.2) -/

/-- **Lemma 3.2**: If a bipartite subgraph `G' ≤ K_{n,n}` (`n ≥ 1`, `δ ≥ 0`)
satisfies `(1 + δ)⁻¹ L_{G'} ⪯ (1 / 2) L_K ⪯ (1 + δ) L_{G'}`, then for any map
`f : Fin n ⊕ Fin n → lp (fun _ : ℕ ↦ ℝ) 2`, the average squared distance over `G'` is within a
multiplicative factor `(1 + δ)^2` of that over `K_{n,n}`. -/
theorem lemma_P_ineq {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (G' : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G'.Adj]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hG' : ∀ u v, G'.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hlower : Matrix.PosSemidef ((1 / 2 : ℝ) •
      (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ - (1 + δ)⁻¹ • G'.lapMatrix ℝ))
    (hupper : Matrix.PosSemidef ((1 + δ) • G'.lapMatrix ℝ -
      (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ))
    (f : Fin n ⊕ Fin n → lp (fun _ : ℕ ↦ ℝ) 2) :
    ((1 + δ) ^ 2)⁻¹ * edgeAvgSqDist (completeBipartiteGraph (Fin n) (Fin n)) f ≤
        edgeAvgSqDist G' f ∧
      edgeAvgSqDist G' f ≤
        (1 + δ) ^ 2 * edgeAvgSqDist (completeBipartiteGraph (Fin n) (Fin n)) f := by
  let K := completeBipartiteGraph (Fin n) (Fin n)
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hK_symm := SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := K)
  have hG'_symm := SimpleGraph.isSymm_lapMatrix (R := ℝ) (G := G')
  have hq_lo : ∀ x : Fin n ⊕ Fin n → ℝ,
      (1 + δ)⁻¹ * Matrix.toLinearMap₂' ℝ (G'.lapMatrix ℝ) x x ≤
        (1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x := fun x ↦ by
    have hle := (posSemidef_sub_iff_quadratic (isSymm_smul _ hK_symm)
      (isSymm_smul _ hG'_symm)).mp hlower x
    simpa [Matrix.toLinearMap₂'_apply', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hle
  have hq_hi : ∀ x : Fin n ⊕ Fin n → ℝ,
      (1 / 2 : ℝ) * Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) x x ≤
        (1 + δ) * Matrix.toLinearMap₂' ℝ (G'.lapMatrix ℝ) x x := fun x ↦ by
    have hle := (posSemidef_sub_iff_quadratic (isSymm_smul _ hG'_symm)
      (isSymm_smul _ hK_symm)).mp hupper x
    simpa [Matrix.toLinearMap₂'_apply', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hle
  let hvec : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hvec_G' : Matrix.toLinearMap₂' ℝ (G'.lapMatrix ℝ) hvec hvec = (G'.edgeFinset.card : ℝ) := by
    rw [bipartite_lapMatrix_toLinearMap₂' G' hG', bipartite_card_edgeFinset G' hG']
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hvec]
  have hvec_K : Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ) hvec hvec = (K.edgeFinset.card : ℝ) := by
    rw [bipartite_lapMatrix_toLinearMap₂' K (fun _ _ h ↦ h),
      bipartite_card_edgeFinset K (fun _ _ h ↦ h)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hvec]
  have hE_eq : (K.edgeFinset.card : ℝ) = (n : ℝ) * (n : ℝ) := by
    rw [bipartite_card_edgeFinset K (fun _ _ h ↦ h)]
    have hadj : ∀ i j : Fin n, K.Adj (Sum.inl i) (Sum.inr j) := fun i j ↦ by
      simp [K, completeBipartiteGraph_adj]
    simp [hadj]
  have hE_pos : 0 < (K.edgeFinset.card : ℝ) := by rw [hE_eq]; positivity
  have hE'_ub : (G'.edgeFinset.card : ℝ) ≤ (1 + δ) * (K.edgeFinset.card : ℝ) / 2 := by
    have h := hq_lo hvec; rw [hvec_G', hvec_K] at h
    have h' := mul_le_mul_of_nonneg_left h h1δ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h1δ_pos.ne', one_mul] at h'; linarith
  have hE'_lb : (K.edgeFinset.card : ℝ) / (2 * (1 + δ)) ≤ (G'.edgeFinset.card : ℝ) := by
    have h := hq_hi hvec; rw [hvec_G', hvec_K] at h; rw [div_le_iff₀ (by positivity)]; linarith
  have hE'_pos : 0 < (G'.edgeFinset.card : ℝ) :=
    lt_of_lt_of_le (div_pos hE_pos (by positivity)) hE'_lb
  have h_summable : ∀ u v : Fin n ⊕ Fin n, Summable (fun j : ℕ ↦ (f u j - f v j) ^ 2) :=
    fun u v ↦ by
      have hs := (lp.memℓp (f u - f v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using hs
  have hnorm_tsum : ∀ u v : Fin n ⊕ Fin n, ‖f u - f v‖ ^ 2 = ∑' j : ℕ, (f u j - f v j) ^ 2 :=
    fun u v ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num)]
      have hnn : 0 ≤ ∑' j : ℕ, ‖(f u - f v) j‖ ^ (2 : ℝ) := tsum_nonneg fun _ ↦ by positivity
      simp only [ENNReal.toReal_ofNat]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      simp only [one_div, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        Real.rpow_one, Real.rpow_two]
      exact tsum_congr fun j ↦ by simp [sq_abs]
  have hsum_graph : ∀ (H : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel H.Adj],
      (∀ u v, H.Adj u v → K.Adj u v) →
      (∑ i : Fin n, ∑ j : Fin n,
        if H.Adj (Sum.inl i) (Sum.inr j) then ‖f (Sum.inl i) - f (Sum.inr j)‖ ^ 2 else 0) =
        ∑' k : ℕ, Matrix.toLinearMap₂' ℝ (H.lapMatrix ℝ)
          (fun u ↦ f u k) (fun u ↦ f u k) := by
    intro H _ hH
    have heq_inner : ∀ i j : Fin n,
        (if H.Adj (Sum.inl i) (Sum.inr j) then ‖f (Sum.inl i) - f (Sum.inr j)‖ ^ 2 else 0) =
          ∑' k : ℕ, (if H.Adj (Sum.inl i) (Sum.inr j) then
            (f (Sum.inl i) k - f (Sum.inr j) k) ^ 2 else 0) := fun i j ↦ by
      split_ifs <;> simp [hnorm_tsum]
    have hsum_ij : ∀ i j : Fin n,
        Summable (fun k : ℕ ↦ if H.Adj (Sum.inl i) (Sum.inr j) then
          (f (Sum.inl i) k - f (Sum.inr j) k) ^ 2 else 0) := fun i j ↦ by
      split_ifs
      · exact h_summable _ _
      · exact summable_zero
    simp_rw [heq_inner]
    have hswap1 : ∀ i : Fin n,
        (∑ j : Fin n, ∑' k : ℕ, if H.Adj (Sum.inl i) (Sum.inr j) then
          (f (Sum.inl i) k - f (Sum.inr j) k) ^ 2 else 0) =
          ∑' k : ℕ, ∑ j : Fin n, if H.Adj (Sum.inl i) (Sum.inr j) then
            (f (Sum.inl i) k - f (Sum.inr j) k) ^ 2 else 0 := fun i ↦
      (Summable.tsum_finsetSum fun j _ ↦ hsum_ij i j).symm
    simp_rw [hswap1]
    rw [← Summable.tsum_finsetSum (fun i _ ↦ summable_sum fun j _ ↦ hsum_ij i j)]
    exact tsum_congr fun k ↦ (bipartite_lapMatrix_toLinearMap₂' H hH (fun u ↦ f u k)).symm
  have hsum_H : ∀ (H : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel H.Adj],
      (∀ u v, H.Adj u v → K.Adj u v) →
      Summable (fun k : ℕ ↦ Matrix.toLinearMap₂' ℝ (H.lapMatrix ℝ)
        (fun u ↦ f u k) (fun u ↦ f u k)) := fun H _ hH ↦ by
    have heq : (fun k : ℕ ↦ Matrix.toLinearMap₂' ℝ (H.lapMatrix ℝ)
        (fun u ↦ f u k) (fun u ↦ f u k)) = fun k : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n,
          if H.Adj (Sum.inl i) (Sum.inr j) then (f (Sum.inl i) k - f (Sum.inr j) k) ^ 2 else 0 :=
      funext fun k ↦ bipartite_lapMatrix_toLinearMap₂' H hH _
    rw [heq]; refine summable_sum fun i _ ↦ summable_sum fun j _ ↦ ?_
    split_ifs
    · exact h_summable _ _
    · exact summable_zero
  let S' : ℝ := ∑' k : ℕ, Matrix.toLinearMap₂' ℝ (G'.lapMatrix ℝ)
    (fun u ↦ f u k) (fun u ↦ f u k)
  let S : ℝ := ∑' k : ℕ, Matrix.toLinearMap₂' ℝ (K.lapMatrix ℝ)
    (fun u ↦ f u k) (fun u ↦ f u k)
  have hS'_nn : 0 ≤ S' := tsum_nonneg fun k ↦ by
    rw [Matrix.toLinearMap₂'_apply', ← star_trivial (fun u ↦ f u k)]
    exact (SimpleGraph.posSemidef_lapMatrix ℝ G').dotProduct_mulVec_nonneg _
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ by
    rw [Matrix.toLinearMap₂'_apply', ← star_trivial (fun u ↦ f u k)]
    exact (SimpleGraph.posSemidef_lapMatrix ℝ K).dotProduct_mulVec_nonneg _
  have hS_lo : (1 + δ)⁻¹ * S' ≤ (1 / 2 : ℝ) * S := by
    dsimp [S', S]; rw [← tsum_mul_left, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k ↦ hq_lo (fun u ↦ f u k))
      ((hsum_H G' hG').mul_left _) ((hsum_H K (fun _ _ h ↦ h)).mul_left _)
  have hS_hi : (1 / 2 : ℝ) * S ≤ (1 + δ) * S' := by
    dsimp [S', S]; rw [← tsum_mul_left, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k ↦ hq_hi (fun u ↦ f u k))
      ((hsum_H K (fun _ _ h ↦ h)).mul_left _) ((hsum_H G' hG').mul_left _)
  rw [edgeAvgSqDist_bipartite_eq G' hG' f, hsum_graph G' hG',
    edgeAvgSqDist_bipartite_eq K (fun _ _ h ↦ h) f, hsum_graph K (fun _ _ h ↦ h)]
  constructor
  · have hnum : S / (2 * (1 + δ)) ≤ S' := by rw [div_le_iff₀ (by positivity)]; linarith
    calc
      ((1 + δ) ^ 2)⁻¹ * (S / (K.edgeFinset.card : ℝ))
          = (S / (2 * (1 + δ))) / ((1 + δ) * (K.edgeFinset.card : ℝ) / 2) := by
            field_simp [h1δ_pos.ne', hE_pos.ne']
      _ ≤ S' / ((1 + δ) * (K.edgeFinset.card : ℝ) / 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ S' / (G'.edgeFinset.card : ℝ) := div_le_div_of_nonneg_left hS'_nn hE'_pos hE'_ub
  · have hnum : S' ≤ (1 + δ) * S / 2 := by
      have := mul_le_mul_of_nonneg_left hS_lo h1δ_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ h1δ_pos.ne', one_mul] at this; linarith
    calc
      S' / (G'.edgeFinset.card : ℝ)
          ≤ ((1 + δ) * S / 2) / (G'.edgeFinset.card : ℝ) :=
            div_le_div_of_nonneg_right hnum hE'_pos.le
      _ ≤ ((1 + δ) * S / 2) / ((K.edgeFinset.card : ℝ) / (2 * (1 + δ))) :=
            div_le_div_of_nonneg_left (by positivity) (div_pos hE_pos (by positivity)) hE'_lb
      _ = (1 + δ) ^ 2 * (S / (K.edgeFinset.card : ℝ)) := by field_simp [h1δ_pos.ne', hE_pos.ne']

/-- Finite-dimensional `EuclideanSpace ℝ (Fin d)` version of `lemma_P_ineq`. -/
theorem lemma_P_ineq_euclidean {n d : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (G' : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G'.Adj]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj]
    (hG' : ∀ u v, G'.Adj u v → (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hlower : Matrix.PosSemidef ((1 / 2 : ℝ) •
      (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ - (1 + δ)⁻¹ • G'.lapMatrix ℝ))
    (hupper : Matrix.PosSemidef ((1 + δ) • G'.lapMatrix ℝ -
      (1 / 2 : ℝ) • (completeBipartiteGraph (Fin n) (Fin n)).lapMatrix ℝ))
    (f : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin d)) :
    ((1 + δ) ^ 2)⁻¹ * edgeAvgSqDist (completeBipartiteGraph (Fin n) (Fin n)) f ≤
        edgeAvgSqDist G' f ∧
      edgeAvgSqDist G' f ≤
        (1 + δ) ^ 2 * edgeAvgSqDist (completeBipartiteGraph (Fin n) (Fin n)) f := by
  let ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (l2SpaceToEll2 d).comp (l2SpaceFinEquiv d).symm.toLinearIsometry
  have hnorm : ∀ (H : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel H.Adj],
      edgeAvgSqDist H (ι ∘ f) = edgeAvgSqDist H f := fun H _ ↦ by
    simp only [edgeAvgSqDist_def]; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => dsimp; rw [← ι.map_sub, ι.norm_map]
  simpa only [hnorm] using lemma_P_ineq hn hδ G' hG' hlower hupper (ι ∘ f)

/-! ### Lower Bound Theorem (Theorem 1.2) -/

private structure LowerBoundVert (n : ℕ) (G₁ : SimpleGraph (Fin n ⊕ Fin n)) where
  val : Fin n ⊕ Fin n
  deriving DecidableEq

private noncomputable def lbDist {n : ℕ} (G₁ : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G₁.Adj] (u v : LowerBoundVert n G₁) : ℝ :=
  if u = v then 0
  else match u.val, v.val with
    | Sum.inl _, Sum.inl _ => 2
    | Sum.inr _, Sum.inr _ => 2
    | Sum.inl i, Sum.inr j => if G₁.Adj (Sum.inl i) (Sum.inr j) then 1 else 3
    | Sum.inr j, Sum.inl i => if G₁.Adj (Sum.inr j) (Sum.inl i) then 1 else 3

private lemma lbDist_self {n : ℕ} (G₁ : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G₁.Adj]
    (u : LowerBoundVert n G₁) : lbDist G₁ u u = 0 := by simp [lbDist]

private lemma lbDist_comm {n : ℕ} (G₁ : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G₁.Adj]
    (u v : LowerBoundVert n G₁) : lbDist G₁ u v = lbDist G₁ v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := fun h ↦ huv h.symm
    rcases u with ⟨a | b⟩ <;> rcases v with ⟨a' | b'⟩ <;>
      simp only [lbDist, huv, hvu, ↓reduceIte, G₁.adj_comm]

private lemma lbDist_ge_one {n : ℕ} (G₁ : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G₁.Adj]
    {u v : LowerBoundVert n G₁} (huv : u ≠ v) : 1 ≤ lbDist G₁ u v := by
  rcases u with ⟨a | b⟩ <;> rcases v with ⟨a' | b'⟩ <;>
    simp only [lbDist, huv, ↓reduceIte] <;> (try split_ifs) <;> norm_num

private lemma lbDist_le_three {n : ℕ} (G₁ : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G₁.Adj]
    (u v : LowerBoundVert n G₁) : lbDist G₁ u v ≤ 3 := by
  by_cases huv : u = v
  · simp [lbDist, huv]
  · rcases u with ⟨a | b⟩ <;> rcases v with ⟨a' | b'⟩ <;>
      simp only [lbDist, huv, ↓reduceIte] <;> (try split_ifs) <;> norm_num

private lemma lbDist_triangle {n : ℕ} (G₁ : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G₁.Adj]
    (u v w : LowerBoundVert n G₁) : lbDist G₁ u w ≤ lbDist G₁ u v + lbDist G₁ v w := by
  by_cases huv : u = v; · subst huv; simp [lbDist_self]
  by_cases hvw : v = w; · subst hvw; simp [lbDist_self]
  by_cases huw : u = w
  · subst huw; rw [lbDist_self]; linarith [lbDist_ge_one G₁ huv, lbDist_ge_one G₁ hvw]
  have h1 := lbDist_ge_one G₁ huv
  have h2 := lbDist_ge_one G₁ hvw
  rcases u with ⟨a | b⟩ <;> rcases w with ⟨a' | b'⟩
  · have : lbDist G₁ ⟨Sum.inl a⟩ ⟨Sum.inl a'⟩ ≤ 2 := by simp [lbDist, huw]
    linarith
  · rcases v with ⟨av | bv⟩
    · have : lbDist G₁ ⟨Sum.inl a⟩ ⟨Sum.inl av⟩ = 2 := by simp [lbDist, huv]
      linarith [lbDist_le_three G₁ ⟨Sum.inl a⟩ ⟨Sum.inr b'⟩]
    · have : lbDist G₁ ⟨Sum.inr bv⟩ ⟨Sum.inr b'⟩ = 2 := by simp [lbDist, hvw]
      linarith [lbDist_le_three G₁ ⟨Sum.inl a⟩ ⟨Sum.inr b'⟩]
  · rcases v with ⟨av | bv⟩
    · have : lbDist G₁ ⟨Sum.inl av⟩ ⟨Sum.inl a'⟩ = 2 := by simp [lbDist, hvw]
      linarith [lbDist_le_three G₁ ⟨Sum.inr b⟩ ⟨Sum.inl a'⟩]
    · have : lbDist G₁ ⟨Sum.inr b⟩ ⟨Sum.inr bv⟩ = 2 := by simp [lbDist, huv]
      linarith [lbDist_le_three G₁ ⟨Sum.inr b⟩ ⟨Sum.inl a'⟩]
  · have : lbDist G₁ ⟨Sum.inr b⟩ ⟨Sum.inr b'⟩ ≤ 2 := by simp [lbDist, huw]
    linarith

@[instance_reducible]
private noncomputable def lbMetricSpace {n : ℕ} (G₁ : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G₁.Adj] : MetricSpace (LowerBoundVert n G₁) where
  dist := lbDist G₁
  dist_self := lbDist_self G₁
  dist_comm := lbDist_comm G₁
  dist_triangle := lbDist_triangle G₁
  eq_of_dist_eq_zero {u v} h := by
    by_contra huv; linarith [lbDist_ge_one G₁ huv]

private lemma regularSimplex_isometry {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ : Fin n → L2Space ((n - 1 : ℕ) : ℕ∞),
      ∀ i j : Fin n, dist (φ i) (φ j) = if i = j then 0 else 2 := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) ⟨0, hn⟩; simp [ones] at this
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (n - 1) hones_ne
  let e : (ℝ ∙ ones)ᗮ ≃ₗᵢ[ℝ] L2Space ((n - 1 : ℕ) : ℕ∞) :=
    b.repr.trans (l2SpaceFinEquiv (n - 1)).symm
  let basis_vec : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    WithLp.toLp 2 (fun k ↦ if k = i then Real.sqrt 2 else 0)
  let simp_vec : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    basis_vec i - (Real.sqrt 2 / (n : ℝ)) • ones
  have hmem : ∀ i : Fin n, simp_vec i ∈ (ℝ ∙ ones)ᗮ := fun i ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, simp_vec, basis_vec, ones, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn_pos : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_pos]; ring
  let φ : Fin n → L2Space ((n - 1 : ℕ) : ℕ∞) := fun i ↦ e ⟨simp_vec i, hmem i⟩
  refine ⟨φ, fun i j ↦ ?_⟩
  have hdist_eq : dist (φ i) (φ j) = dist (basis_vec i) (basis_vec j) := by
    change dist (e ⟨simp_vec i, hmem i⟩) (e ⟨simp_vec j, hmem j⟩) =
      dist (basis_vec i) (basis_vec j)
    rw [e.dist_map, dist_eq_norm, dist_eq_norm]
    change ‖simp_vec i - simp_vec j‖ = ‖basis_vec i - basis_vec j‖
    simp only [simp_vec, sub_sub_sub_cancel_right]
  rw [hdist_eq]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : (∑ k : Fin n, ‖(basis_vec i - basis_vec j) k‖ ^ 2) = 4 := by
      have hterm : ∀ k : Fin n, ‖(basis_vec i - basis_vec j) k‖ ^ 2 =
          (if k = i then (2 : ℝ) else 0) + (if k = j then 2 else 0) := fun k ↦ by
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, basis_vec]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij
        · simp [hki, hij]
        · simp [hkj, Ne.symm hij]
        · simp [hki, hkj]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Theorem 1.2**: For every `ε > 0`, there exists a finite metric
space `X = A ∪ B` (`|A| = |B| = n`) such that `A` and `B` embed isometrically into
`L2Space ((n - 1 : ℕ) : ℕ∞)`, yet every bi-Lipschitz embedding of `X` into `ℓ₂^∞` has distortion
at least `3 - ε`. -/
theorem theorem_lowerbound (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (A B : Set X) (n : ℕ),
      A ∪ B = Set.univ ∧ A.ncard = n ∧ B.ncard = n ∧
      (∃ φ_A : A → L2Space ((n - 1 : ℕ) : ℕ∞), Isometry φ_A) ∧
      (∃ φ_B : B → L2Space ((n - 1 : ℕ) : ℕ∞), Isometry φ_B) ∧
      ∀ (f : X → lp (fun _ : ℕ ↦ ℝ) 2) (D : ℝ),
        Metric.IsBiLipschitzDistortion D f → 3 - ε ≤ D := by
  classical
  let ε' := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  let δ := ε' / 10
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨n, hn4, G₁, G₂, hG₁, hG₂, hpart, hspec⟩ := lemma_edge_decomp_of_pos hδ_pos
  let _ : MetricSpace (LowerBoundVert n G₁) := lbMetricSpace G₁
  have hfin : Finite (LowerBoundVert n G₁) :=
    Finite.of_equiv (Fin n ⊕ Fin n)
      ⟨fun x ↦ ⟨x⟩, fun x ↦ x.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  let A : Set (LowerBoundVert n G₁) := Set.range (fun i : Fin n ↦ ⟨Sum.inl i⟩)
  let B : Set (LowerBoundVert n G₁) := Set.range (fun j : Fin n ↦ ⟨Sum.inr j⟩)
  have hAB : A ∪ B = Set.univ := by ext ⟨u⟩; rcases u with i | j <;> simp [A, B]
  have hA_card : A.ncard = n := by
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ Sum.inl.inj (congrArg LowerBoundVert.val h)),
      Nat.card_fin]
  have hB_card : B.ncard = n := by
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ Sum.inr.inj (congrArg LowerBoundVert.val h)),
      Nat.card_fin]
  obtain ⟨φ₀, hφ₀⟩ := regularSimplex_isometry (by omega : 1 ≤ n)
  let pickA : A → Fin n := fun a ↦ Classical.choose a.2
  have hpickA : ∀ a : A, (⟨Sum.inl (pickA a)⟩ : LowerBoundVert n G₁) = a.1 :=
    fun a ↦ Classical.choose_spec a.2
  let pickB : B → Fin n := fun b ↦ Classical.choose b.2
  have hpickB : ∀ b : B, (⟨Sum.inr (pickB b)⟩ : LowerBoundVert n G₁) = b.1 :=
    fun b ↦ Classical.choose_spec b.2
  have hφA : Isometry (fun a : A ↦ φ₀ (pickA a)) := by
    rw [isometry_iff_dist_eq]; intro a₁ a₂
    rw [hφ₀, Subtype.dist_eq, ← hpickA a₁, ← hpickA a₂]
    by_cases h : pickA a₁ = pickA a₂
    · simp [h]
    · have hne : (⟨Sum.inl (pickA a₁)⟩ : LowerBoundVert n G₁) ≠ ⟨Sum.inl (pickA a₂)⟩ :=
        fun heq ↦ h (Sum.inl.inj (congrArg LowerBoundVert.val heq))
      change (if _ then _ else _) = lbDist G₁ ⟨Sum.inl (pickA a₁)⟩ ⟨Sum.inl (pickA a₂)⟩
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]; simp [lbDist, hne]
  have hφB : Isometry (fun b : B ↦ φ₀ (pickB b)) := by
    rw [isometry_iff_dist_eq]; intro b₁ b₂
    rw [hφ₀, Subtype.dist_eq, ← hpickB b₁, ← hpickB b₂]
    by_cases h : pickB b₁ = pickB b₂
    · simp [h]
    · have hne : (⟨Sum.inr (pickB b₁)⟩ : LowerBoundVert n G₁) ≠ ⟨Sum.inr (pickB b₂)⟩ :=
        fun heq ↦ h (Sum.inr.inj (congrArg LowerBoundVert.val heq))
      change (if _ then _ else _) = lbDist G₁ ⟨Sum.inr (pickB b₁)⟩ ⟨Sum.inr (pickB b₂)⟩
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]; simp [lbDist, hne]
  refine ⟨LowerBoundVert n G₁, inferInstance, hfin, A, B, n, hAB, hA_card, hB_card,
    ⟨_, hφA⟩, ⟨_, hφB⟩, fun f D hf ↦ ?_⟩
  have : Nontrivial (LowerBoundVert n G₁) :=
    ⟨⟨⟨Sum.inl ⟨0, by omega⟩⟩, ⟨Sum.inr ⟨0, by omega⟩⟩, by simp⟩⟩
  have hD1 : 1 ≤ D := hf.one_le
  obtain ⟨c, hc, hdist⟩ := (Metric.isBiLipschitzDistortion_iff).mp hf
  let f' : Fin n ⊕ Fin n → lp (fun _ : ℕ ↦ ℝ) 2 := fun v ↦ f ⟨v⟩
  let K := completeBipartiteGraph (Fin n) (Fin n)
  obtain ⟨h1_lo, h1_hi, h2_lo, h2_hi⟩ := hspec
  have hP1 := lemma_P_ineq (by omega) hδ_pos.le G₁ hG₁ h1_lo h1_hi f'
  have hP2 := lemma_P_ineq (by omega) hδ_pos.le G₂ hG₂ h2_lo h2_hi f'
  have havg1_ub : edgeAvgSqDist G₁ f' ≤ (D * c) ^ 2 := by
    rw [edgeAvgSqDist_bipartite_eq G₁ hG₁ f', bipartite_card_edgeFinset G₁ hG₁,
      div_le_iff₀ (bipartite_edgeFinset_pos_of_upper (by omega) G₁ hG₁ h1_hi)]
    calc
      (∑ i : Fin n, ∑ j : Fin n, if G₁.Adj (Sum.inl i) (Sum.inr j) then
          ‖f' (Sum.inl i) - f' (Sum.inr j)‖ ^ 2 else 0)
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              (if G₁.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0) * (D * c) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hadj : G₁.Adj (Sum.inl i) (Sum.inr j)
            · simp only [hadj, ↓reduceIte, one_mul]
              have hd : dist (⟨Sum.inl i⟩ : LowerBoundVert n G₁) ⟨Sum.inr j⟩ = 1 := by
                change lbDist G₁ _ _ = 1; simp [lbDist, hadj]
              have hup := (hdist ⟨Sum.inl i⟩ ⟨Sum.inr j⟩).2
              rw [hd, mul_one, dist_eq_norm] at hup
              exact pow_le_pow_left₀ (norm_nonneg _) hup 2
            · simp [hadj]
      _ = (D * c) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            if G₁.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have havg2_lb : (3 * c) ^ 2 ≤ edgeAvgSqDist G₂ f' := by
    rw [edgeAvgSqDist_bipartite_eq G₂ hG₂ f', bipartite_card_edgeFinset G₂ hG₂,
      le_div_iff₀ (bipartite_edgeFinset_pos_of_upper (by omega) G₂ hG₂ h2_hi)]
    calc
      ((3 * c) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          if G₂.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0)
          = ∑ i : Fin n, ∑ j : Fin n,
              (if G₂.Adj (Sum.inl i) (Sum.inr j) then (1 : ℝ) else 0) * (3 * c) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, if G₂.Adj (Sum.inl i) (Sum.inr j) then
            ‖f' (Sum.inl i) - f' (Sum.inr j)‖ ^ 2 else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hadj2 : G₂.Adj (Sum.inl i) (Sum.inr j)
          · have hadj1 : ¬ G₁.Adj (Sum.inl i) (Sum.inr j) :=
              fun h1 ↦ (hpart _ _ (hG₂ _ _ hadj2)).mp h1 hadj2
            simp only [hadj2, ↓reduceIte]
            have hd : dist (⟨Sum.inl i⟩ : LowerBoundVert n G₁) ⟨Sum.inr j⟩ = 3 := by
              change lbDist G₁ _ _ = 3; simp [lbDist, hadj1]
            have hlo := (hdist ⟨Sum.inl i⟩ ⟨Sum.inr j⟩).1
            rw [hd, dist_eq_norm] at hlo
            rw [one_mul]
            exact pow_le_pow_left₀ (by positivity) (by dsimp [f']; linarith) 2
          · simp [hadj2]
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hchain : (3 * c) ^ 2 ≤ (1 + δ) ^ 4 * (D * c) ^ 2 := by
    have hK_le : edgeAvgSqDist K f' ≤ (1 + δ) ^ 2 * edgeAvgSqDist G₁ f' := by
      have hmul := mul_le_mul_of_nonneg_left hP1.1 (by positivity : 0 ≤ (1 + δ) ^ 2)
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h1δ_pos.ne'), one_mul] at hmul
    calc
      (3 * c) ^ 2 ≤ edgeAvgSqDist G₂ f' := havg2_lb
      _ ≤ (1 + δ) ^ 2 * edgeAvgSqDist K f' := hP2.2
      _ ≤ (1 + δ) ^ 2 * ((1 + δ) ^ 2 * edgeAvgSqDist G₁ f') :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ ≤ (1 + δ) ^ 2 * ((1 + δ) ^ 2 * (D * c) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg1_ub (by positivity))
            (by positivity)
      _ = (1 + δ) ^ 4 * (D * c) ^ 2 := by ring
  have hmul_D : 3 ≤ (1 + δ) ^ 2 * D := by
    have hsq : 9 ≤ ((1 + δ) ^ 2 * D) ^ 2 :=
      le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hc)
    nlinarith [show 0 ≤ (1 + δ) ^ 2 * D by positivity]
  have hε_bound : (3 - ε) * (1 + δ) ^ 2 ≤ 3 := by
    by_cases hε3 : ε ≤ 3
    · have h1δ : (1 + δ) ^ 2 ≤ 1 + ε' / 3 := by
        have hε'1 : ε' ≤ 1 := min_le_right ε 1
        dsimp [δ]; nlinarith
      have hε'ε : ε' ≤ ε := min_le_left ε 1
      calc
        (3 - ε) * (1 + δ) ^ 2 ≤ (3 - ε) * (1 + ε' / 3) :=
            mul_le_mul_of_nonneg_left h1δ (by linarith)
        _ ≤ (3 - ε') * (1 + ε' / 3) := by nlinarith
        _ = 3 - ε' ^ 2 / 3 := by ring
        _ ≤ 3 := by linarith [sq_nonneg ε']
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by norm_num)
  exact le_of_mul_le_mul_right (by linarith) (pow_pos h1δ_pos 2)

/-! ### Universal Distortion Lower Bounds (`makarychev2016.tex:223-224`) -/

/-- Universal constant `3` lower bound on `unionEuclideanDistortion D_A D_B` whenever
`1 ≤ D_A` and `1 ≤ D_B`. -/
theorem three_le_unionEuclideanDistortion (D_A D_B : ℝ) (hA : 1 ≤ D_A) (hB : 1 ≤ D_B) :
    ENNReal.ofReal 3 ≤ unionEuclideanDistortion D_A D_B := by
  by_contra hlt
  push Not at hlt
  have htop : unionEuclideanDistortion D_A D_B ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
  let r : ℝ := (unionEuclideanDistortion D_A D_B).toReal
  have hr_lt : r < 3 := by
    have hlt' : ENNReal.ofReal r < ENNReal.ofReal 3 := by
      simpa [r, ENNReal.ofReal_toReal htop] using hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3)).mp hlt'
  let ε : ℝ := (3 - r) / 2
  obtain ⟨X, _, _, A, B, n, hAB, _, _, ⟨φA, hφA⟩, ⟨φB, hφB⟩, hlow⟩ :=
    theorem_lowerbound ε (by dsimp [ε]; linarith)
  have hfA : Metric.IsBiLipschitzDistortion D_A (fun a : A ↦ l2SpaceToEll2 (n - 1 : ℕ) (φA a)) :=
    ((l2SpaceToEll2 (n - 1 : ℕ)).isometry.comp hφA).isBiLipschitzDistortion.mono hA
  have hfB : Metric.IsBiLipschitzDistortion D_B (fun b : B ↦ l2SpaceToEll2 (n - 1 : ℕ) (φB b)) :=
    ((l2SpaceToEll2 (n - 1 : ℕ)).isometry.comp hφB).isBiLipschitzDistortion.mono hB
  have hinf_le :
      (⨅ (D : ℝ≥0) (_ : ∃ h : X → lp (fun _ : ℕ ↦ ℝ) 2,
          Metric.IsBiLipschitzDistortion (D : ℝ) h), (D : ℝ≥0∞)) ≤
        unionEuclideanDistortion D_A D_B := by
    rw [unionEuclideanDistortion_def]
    exact le_iSup_of_le X (le_iSup_of_le inferInstance
      (le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le hAB
        (le_iSup_of_le ⟨_, hfA⟩ (le_iSup_of_le ⟨_, hfB⟩ le_rfl))))))
  have h3_le_inf : ENNReal.ofReal (3 - ε) ≤
      ⨅ (D : ℝ≥0) (_ : ∃ h : X → lp (fun _ : ℕ ↦ ℝ) 2,
        Metric.IsBiLipschitzDistortion (D : ℝ) h), (D : ℝ≥0∞) := by
    refine le_iInf fun D ↦ le_iInf fun ⟨h, hh⟩ ↦ ?_
    exact (ENNReal.ofReal_le_ofReal (hlow h (D : ℝ) hh)).trans_eq ENNReal.ofReal_coe_nnreal
  have hreal_le : 3 - ε ≤ r := by
    have h := ENNReal.toReal_mono htop (h3_le_inf.trans hinf_le)
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    rwa [ENNReal.toReal_ofReal (by dsimp [ε]; linarith)] at h
  dsimp [ε] at hreal_le; linarith

private structure CubeVertex (m : ℕ) where
  coord : Fin m → Bool
  deriving DecidableEq

private def hammingCount {m : ℕ} (x y : CubeVertex m) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ x.coord i ≠ y.coord i).card

private lemma hammingCount_eq_zero_iff {m : ℕ} (x y : CubeVertex m) :
    hammingCount x y = 0 ↔ x = y := by
  simp only [hammingCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not]
  refine ⟨fun h ↦ ?_, fun h _ ↦ by rw [h]⟩
  rcases x with ⟨fx⟩; rcases y with ⟨fy⟩
  simp only [CubeVertex.mk.injEq]; exact funext h

private lemma hammingCount_comm {m : ℕ} (x y : CubeVertex m) :
    hammingCount x y = hammingCount y x := by
  simp only [hammingCount, ne_comm]

private lemma hammingCount_triangle {m : ℕ} (x y z : CubeVertex m) :
    hammingCount x z ≤ hammingCount x y + hammingCount y z := by
  simp only [hammingCount]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_contra h; push Not at h; exact hi (h.1.trans h.2)

private lemma hammingCount_le {m : ℕ} (x y : CubeVertex m) : hammingCount x y ≤ m := by
  simpa [hammingCount] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
    (fun i ↦ x.coord i ≠ y.coord i)

@[instance_reducible]
private noncomputable def snowflakeCubeMetric {m : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    MetricSpace (CubeVertex m) where
  dist x y := ((hammingCount x y : ℝ)) ^ α
  dist_self x := by simp [(hammingCount_eq_zero_iff x x).mpr rfl, Real.zero_rpow hα0.ne']
  dist_comm x y := by simp [hammingCount_comm]
  dist_triangle x y z := by
    have htri : (hammingCount x z : ℝ) ≤ (hammingCount x y : ℝ) + (hammingCount y z : ℝ) := by
      exact_mod_cast hammingCount_triangle x y z
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) htri hα0.le).trans
      (Real.rpow_add_le_add_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) hα0.le hα1)
  eq_of_dist_eq_zero {x y} h := by
    have h0 : (hammingCount x y : ℝ) = 0 := by
      by_contra hne
      have hpos : 0 < (hammingCount x y : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
      linarith [Real.rpow_pos_of_pos hpos α]
    exact (hammingCount_eq_zero_iff x y).mp (by exact_mod_cast h0)

private lemma enflo_cube_inequality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∀ (m : ℕ) (g : (Fin m → Bool) → H),
      ∑ x : Fin m → Bool, ‖g x - g (fun i ↦ !(x i))‖ ^ 2 ≤
        ∑ i : Fin m, ∑ x : Fin m → Bool, ‖g x - g (Function.update x i (!(x i)))‖ ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro g
    have heq : ∀ x : Fin 0 → Bool, (fun i ↦ !(x i)) = x := fun x ↦ funext fun i ↦ Fin.elim0 i
    simp [heq]
  | succ k ih =>
    intro g
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun x ↦ (x 0, Fin.tail x),
        fun ⟨b, y⟩ ↦ by ext <;> simp [Fin.tail], fun x ↦ Fin.cons_self_tail x⟩
    let invK : (Fin k → Bool) ≃ (Fin k → Bool) :=
      ⟨fun y j ↦ !(y j), fun y j ↦ !(y j),
        fun y ↦ funext fun j ↦ Bool.not_not (y j), fun y ↦ funext fun j ↦ Bool.not_not (y j)⟩
    have hnot_e : ∀ b y, (fun i : Fin (k + 1) ↦ !(e (b, y) i)) = e (!b, invK y) := fun b y ↦ by
      ext i; induction i using Fin.cases with | zero => rfl | succ j => rfl
    have h4pt : ∀ a b c d : H, ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 ≤
        ‖a - b‖ ^ 2 + ‖c - d‖ ^ 2 + ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 := fun a b c d ↦ by
      have hid : ‖a - b‖ ^ 2 + ‖c - d‖ ^ 2 + ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 -
          (‖a - d‖ ^ 2 + ‖b - c‖ ^ 2) = ‖(a + d) - (b + c)‖ ^ 2 := by
        simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right,
          real_inner_comm]
        ring
      linarith [sq_nonneg ‖(a + d) - (b + c)‖]
    have hLHS : ∑ x : Fin (k + 1) → Bool, ‖g x - g (fun i ↦ !(x i))‖ ^ 2 =
        ∑ y : Fin k → Bool,
          (‖g (e (false, y)) - g (e (true, invK y))‖ ^ 2 +
            ‖g (e (true, y)) - g (e (false, invK y))‖ ^ 2) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [hnot_e]; rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ add_comm _ _
    have h4sum :
        (∑ y : Fin k → Bool, (‖g (e (false, y)) - g (e (true, invK y))‖ ^ 2 +
          ‖g (e (true, y)) - g (e (false, invK y))‖ ^ 2)) ≤
        (∑ y : Fin k → Bool, (‖g (e (false, y)) - g (e (true, y))‖ ^ 2 +
          ‖g (e (false, invK y)) - g (e (true, invK y))‖ ^ 2)) +
        ((∑ y : Fin k → Bool, ‖g (e (false, y)) - g (e (false, invK y))‖ ^ 2) +
          ∑ y : Fin k → Bool, ‖g (e (true, y)) - g (e (true, invK y))‖ ^ 2) := by
      have hpw : ∀ y : Fin k → Bool,
          ‖g (e (false, y)) - g (e (true, invK y))‖ ^ 2 +
            ‖g (e (true, y)) - g (e (false, invK y))‖ ^ 2 ≤
          (‖g (e (false, y)) - g (e (true, y))‖ ^ 2 +
            ‖g (e (false, invK y)) - g (e (true, invK y))‖ ^ 2) +
          (‖g (e (false, y)) - g (e (false, invK y))‖ ^ 2 +
            ‖g (e (true, y)) - g (e (true, invK y))‖ ^ 2) := fun y ↦ by
        have h := h4pt (g (e (false, y))) (g (e (true, y))) (g (e (false, invK y)))
          (g (e (true, invK y)))
        linarith
      calc
        _ ≤ ∑ y : Fin k → Bool,
            ((‖g (e (false, y)) - g (e (true, y))‖ ^ 2 +
              ‖g (e (false, invK y)) - g (e (true, invK y))‖ ^ 2) +
            (‖g (e (false, y)) - g (e (false, invK y))‖ ^ 2 +
              ‖g (e (true, y)) - g (e (true, invK y))‖ ^ 2)) :=
            Finset.sum_le_sum fun y _ ↦ hpw y
        _ = _ := by simp only [Finset.sum_add_distrib]
    have h_edge0 :
        (∑ y : Fin k → Bool, (‖g (e (false, y)) - g (e (true, y))‖ ^ 2 +
          ‖g (e (false, invK y)) - g (e (true, invK y))‖ ^ 2)) =
        ∑ x : Fin (k + 1) → Bool, ‖g x - g (Function.update x 0 (!(x 0)))‖ ^ 2 := by
      have h_inv := Equiv.sum_comp invK (fun y ↦ ‖g (e (false, y)) - g (e (true, y))‖ ^ 2)
      rw [Finset.sum_add_distrib, h_inv, ← two_mul, ← Equiv.sum_comp e, Fintype.sum_prod_type,
        Fintype.sum_bool]
      have hup_t : ∀ y, Function.update (e (true, y)) 0 (!(e (true, y) 0)) = e (false, y) := by
        intro y; ext i; induction i using Fin.cases with | zero => rfl | succ j => simp [e]
      have hup_f : ∀ y, Function.update (e (false, y)) 0 (!(e (false, y) 0)) = e (true, y) := by
        intro y; ext i; induction i using Fin.cases with | zero => rfl | succ j => simp [e]
      simp_rw [hup_t, hup_f, norm_sub_rev (g (e (true, _))) (g (e (false, _)))]
      rw [← two_mul]
    have h_ih_f := ih (fun y ↦ g (e (false, y)))
    have h_ih_t := ih (fun y ↦ g (e (true, y)))
    have h_edge_succ :
        (∑ j : Fin k, ∑ y : Fin k → Bool,
          ‖g (e (false, y)) - g (e (false, Function.update y j (!(y j))))‖ ^ 2) +
        (∑ j : Fin k, ∑ y : Fin k → Bool,
          ‖g (e (true, y)) - g (e (true, Function.update y j (!(y j))))‖ ^ 2) =
        ∑ j : Fin k, ∑ x : Fin (k + 1) → Bool,
          ‖g x - g (Function.update x j.succ (!(x j.succ)))‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      have hup_b : ∀ b y, Function.update (e (b, y)) j.succ (!(e (b, y) j.succ)) =
          e (b, Function.update y j (!(y j))) := fun b y ↦ by
        ext i; induction i using Fin.cases with
        | zero => simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        | succ i' => by_cases hi : i' = j <;> simp [e, hi]
      simp_rw [hup_b]
      exact add_comm _ _
    have hrhs_split := Fin.sum_univ_succ
      (fun i : Fin (k + 1) ↦ ∑ x : Fin (k + 1) → Bool, ‖g x - g (Function.update x i (!(x i)))‖ ^ 2)
    change ∑ x : Fin (k + 1) → Bool, ‖g x - g (fun i ↦ !(x i))‖ ^ 2 ≤ _
    rw [hLHS, hrhs_split, ← h_edge0, ← h_edge_succ]
    change ∑ x, ‖g (e (false, x)) - g (e (false, invK x))‖ ^ 2 ≤ _ at h_ih_f
    change ∑ x, ‖g (e (true, x)) - g (e (true, invK x))‖ ^ 2 ≤ _ at h_ih_t
    linarith

private lemma real_le_unionEuclideanDistortion_left (D₁ D₂ : ℝ) (_ : 0 ≤ D₁) (_ : 0 ≤ D₂) :
    ENNReal.ofReal D₁ ≤ unionEuclideanDistortion D₁ D₂ := by
  by_cases hD1 : D₁ < 1
  · let X := {x : ℝ // x = 0 ∨ x = 1}
    let A : Set X := {⟨0, Or.inl rfl⟩}
    let B : Set X := {⟨1, Or.inr rfl⟩}
    have hAB : A ∪ B = Set.univ := by ext ⟨x, hx⟩; rcases hx with rfl | rfl <;> simp [A, B]
    have hfA : ∃ f : A → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D₁ f :=
      ⟨fun _ ↦ 0, Metric.IsBiLipschitzDistortion.of_subsingleton D₁ _⟩
    have hfB : ∃ g : B → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D₂ g :=
      ⟨fun _ ↦ 0, Metric.IsBiLipschitzDistortion.of_subsingleton D₂ _⟩
    have : Nontrivial X :=
      ⟨⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ by
        have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at h01⟩⟩
    have h1_le : (1 : ℝ≥0∞) ≤ unionEuclideanDistortion D₁ D₂ := by
      have hinf_le :
          (⨅ (D : ℝ≥0) (_ : ∃ h : X → lp (fun _ : ℕ ↦ ℝ) 2,
              Metric.IsBiLipschitzDistortion (D : ℝ) h), (D : ℝ≥0∞)) ≤
            unionEuclideanDistortion D₁ D₂ := by
        rw [unionEuclideanDistortion_def]
        exact le_iSup_of_le X (le_iSup_of_le inferInstance
          (le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le hAB
            (le_iSup_of_le hfA (le_iSup_of_le hfB le_rfl))))))
      refine le_trans (le_iInf fun D ↦ le_iInf fun ⟨h, hh⟩ ↦ ?_) hinf_le
      exact_mod_cast hh.one_le
    exact (ENNReal.ofReal_le_ofReal hD1.le).trans (by simpa using h1_le)
  · push Not at hD1
    let m : ℕ := Nat.ceil (D₁ ^ 2) + 2
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    let α : ℝ := 1 / 2 + Real.log D₁ / Real.log m
    have hD1_pos : 0 < D₁ := by linarith
    have hα_lo : 1 / 2 ≤ α := by
      dsimp [α]; linarith [div_nonneg (Real.log_nonneg hD1) hlogm_pos.le]
    have hα_pos : 0 < α := by linarith
    have hD1_sq_le_m : D₁ ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (D₁ ^ 2) ≤ m))
    have hα_hi : α ≤ 1 := by
      have hlog_le := Real.log_le_log (by positivity) hD1_sq_le_m
      rw [Real.log_pow, Nat.cast_ofNat] at hlog_le
      have hdiv : Real.log D₁ / Real.log m ≤ 1 / 2 := by rw [div_le_iff₀ hlogm_pos]; linarith
      dsimp [α]; linarith
    have hm_pow : (m : ℝ) ^ (α - 1 / 2) = D₁ := by
      have heq : α - 1 / 2 = Real.log D₁ / Real.log m := by dsimp [α]; ring
      rw [heq, Real.rpow_def_of_pos hm_pos, mul_div_cancel₀ _ hlogm_pos.ne', Real.exp_log hD1_pos]
    let _ : MetricSpace (CubeVertex m) := snowflakeCubeMetric hα_pos hα_hi
    let A : Set (CubeVertex m) := Set.univ
    let B : Set (CubeVertex m) := ∅
    have hAB : A ∪ B = Set.univ := by simp [A, B]
    let ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
      (l2SpaceToEll2 m).comp (l2SpaceFinEquiv m).symm.toLinearIsometry
    let embed : CubeVertex m → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun x ↦ D₁ • ι (WithLp.toLp 2 fun i ↦ if x.coord i then 1 else 0)
    have hnorm_embed : ∀ x y : CubeVertex m,
        dist (embed x) (embed y) = D₁ * ((hammingCount x y : ℝ)) ^ (1 / 2 : ℝ) := fun x y ↦ by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hD1_pos,
        ← ι.map_sub, ι.norm_map, EuclideanSpace.norm_eq]
      congr 1
      have hsum : (∑ i : Fin m, ‖(WithLp.toLp 2 (fun i ↦ if x.coord i then (1 : ℝ) else 0) -
          WithLp.toLp 2 (fun i ↦ if y.coord i then (1 : ℝ) else 0)) i‖ ^ 2) =
          (hammingCount x y : ℝ) := by
        have hterm : ∀ i : Fin m,
            ‖(WithLp.toLp 2 (fun i ↦ if x.coord i then (1 : ℝ) else 0) -
              WithLp.toLp 2 (fun i ↦ if y.coord i then (1 : ℝ) else 0)) i‖ ^ 2 =
              if x.coord i ≠ y.coord i then (1 : ℝ) else 0 := fun i ↦ by
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          cases x.coord i <;> cases y.coord i <;> norm_num
        simp_rw [hterm, hammingCount, Finset.sum_boole]
      rw [hsum, Real.sqrt_eq_rpow]
    have hfA : ∃ f : A → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D₁ f := by
      refine ⟨fun a ↦ embed a.1, ⟨1, zero_lt_one, fun x y ↦ ?_⟩⟩
      rw [one_mul, mul_one, Subtype.dist_eq, hnorm_embed]
      by_cases hxy : x.1 = y.1
      · simp [hxy, (hammingCount_eq_zero_iff y.1 y.1).mpr rfl]
      · have hcount_pos : 1 ≤ hammingCount x.1 y.1 := by
          have hne : hammingCount x.1 y.1 ≠ 0 := fun h0 ↦ hxy ((hammingCount_eq_zero_iff _ _).mp h0)
          omega
        have hk1 : (1 : ℝ) ≤ (hammingCount x.1 y.1 : ℝ) := by exact_mod_cast hcount_pos
        have hkm : (hammingCount x.1 y.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hammingCount_le x.1 y.1
        have hpow_le := Real.rpow_le_rpow (by positivity) hkm (by linarith : 0 ≤ α - 1 / 2)
        have hpow_ge := Real.one_le_rpow hk1 (by linarith : 0 ≤ α - 1 / 2)
        rw [hm_pow] at hpow_le
        have hsplit : (hammingCount x.1 y.1 : ℝ) ^ α =
            (hammingCount x.1 y.1 : ℝ) ^ (1 / 2 : ℝ) *
              (hammingCount x.1 y.1 : ℝ) ^ (α - 1 / 2) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hd_eq : dist x.1 y.1 = (hammingCount x.1 y.1 : ℝ) ^ α := rfl
        have hsqrt_nn : 0 ≤ (hammingCount x.1 y.1 : ℝ) ^ (1 / 2 : ℝ) := by positivity
        rw [hd_eq, hsplit]
        refine ⟨?_, ?_⟩
        · calc
            _ ≤ (hammingCount x.1 y.1 : ℝ) ^ (1 / 2 : ℝ) * D₁ :=
                mul_le_mul_of_nonneg_left hpow_le hsqrt_nn
            _ = D₁ * (hammingCount x.1 y.1 : ℝ) ^ (1 / 2 : ℝ) := mul_comm _ _
        · calc
            D₁ * (hammingCount x.1 y.1 : ℝ) ^ (1 / 2 : ℝ)
                = D₁ * ((hammingCount x.1 y.1 : ℝ) ^ (1 / 2 : ℝ) * 1) := by ring
            _ ≤ D₁ * ((hammingCount x.1 y.1 : ℝ) ^ (1 / 2 : ℝ) *
                  (hammingCount x.1 y.1 : ℝ) ^ (α - 1 / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ge hsqrt_nn) hD1_pos.le
    have hfB : ∃ g : B → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D₂ g :=
      ⟨fun _ ↦ 0, Metric.IsBiLipschitzDistortion.of_subsingleton D₂ _⟩
    have hinf_le :
        (⨅ (D : ℝ≥0) (_ : ∃ h : CubeVertex m → lp (fun _ : ℕ ↦ ℝ) 2,
            Metric.IsBiLipschitzDistortion (D : ℝ) h), (D : ℝ≥0∞)) ≤
          unionEuclideanDistortion D₁ D₂ := by
      rw [unionEuclideanDistortion_def]
      exact le_iSup_of_le (CubeVertex m) (le_iSup_of_le inferInstance
        (le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le hAB
          (le_iSup_of_le hfA (le_iSup_of_le hfB le_rfl))))))
    refine le_trans (le_iInf fun D ↦ le_iInf fun ⟨h, hh⟩ ↦ ?_) hinf_le
    have hD1_le_D : D₁ ≤ (D : ℝ) := by
      have : Nontrivial (CubeVertex m) :=
        ⟨⟨⟨fun _ ↦ false⟩, ⟨fun _ ↦ true⟩, fun heq ↦ by
          have := congrFun (congrArg CubeVertex.coord heq) ⟨0, by omega⟩; simp at this⟩⟩
      have hD_pos : 0 ≤ (D : ℝ) := by linarith [hh.one_le]
      obtain ⟨c, hc, hdist⟩ := (Metric.isBiLipschitzDistortion_iff).mp hh
      have henflo := enflo_cube_inequality m (fun x ↦ h ⟨x⟩)
      have hLHS : (2 ^ m : ℝ) * c ^ 2 * (m : ℝ) ^ (2 * α) ≤
          ∑ x : Fin m → Bool, ‖h ⟨x⟩ - h ⟨fun i ↦ !(x i)⟩‖ ^ 2 := by
        have hterm : ∀ x : Fin m → Bool,
            c ^ 2 * (m : ℝ) ^ (2 * α) ≤ ‖h ⟨x⟩ - h ⟨fun i ↦ !(x i)⟩‖ ^ 2 := fun x ↦ by
          have hcnt : hammingCount (⟨x⟩ : CubeVertex m) ⟨fun i ↦ !(x i)⟩ = m := by
            simp [hammingCount]
          have hd : dist (⟨x⟩ : CubeVertex m) ⟨fun i ↦ !(x i)⟩ = (m : ℝ) ^ α := by
            change ((hammingCount _ _ : ℝ)) ^ α = _; rw [hcnt]
          have hlo := (hdist ⟨x⟩ ⟨fun i ↦ !(x i)⟩).1
          rw [hd, dist_eq_norm] at hlo
          have hsq := pow_le_pow_left₀ (by positivity) hlo 2
          rwa [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ α) 2,
            ← Real.rpow_mul hm_pos.le, show α * (2 : ℕ) = 2 * α by ring] at hsq
        calc
          (2 ^ m : ℝ) * c ^ 2 * (m : ℝ) ^ (2 * α)
              = ∑ _x : Fin m → Bool, c ^ 2 * (m : ℝ) ^ (2 * α) := by
                simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]; ring
          _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hterm x
      have hRHS :
          (∑ i : Fin m, ∑ x : Fin m → Bool, ‖h ⟨x⟩ - h ⟨Function.update x i (!(x i))⟩‖ ^ 2) ≤
            (m : ℝ) * (2 ^ m : ℝ) * (D : ℝ) ^ 2 * c ^ 2 := by
        have hterm : ∀ (i : Fin m) (x : Fin m → Bool),
            ‖h ⟨x⟩ - h ⟨Function.update x i (!(x i))⟩‖ ^ 2 ≤ (D : ℝ) ^ 2 * c ^ 2 := fun i x ↦ by
          have hcnt : hammingCount (⟨x⟩ : CubeVertex m) ⟨Function.update x i (!(x i))⟩ = 1 := by
            have hflt : Finset.univ.filter
                (fun j : Fin m ↦ x j ≠ Function.update x i (!(x i)) j) = {i} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              by_cases hj : j = i <;> simp [hj]
            simp [hammingCount, hflt]
          have hd : dist (⟨x⟩ : CubeVertex m) ⟨Function.update x i (!(x i))⟩ = 1 := by
            change ((hammingCount _ _ : ℝ)) ^ α = _; rw [hcnt, Nat.cast_one, Real.one_rpow]
          have hhi := (hdist ⟨x⟩ ⟨Function.update x i (!(x i))⟩).2
          rw [hd, mul_one, dist_eq_norm] at hhi
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hhi 2
        calc
          _ ≤ ∑ _i : Fin m, ∑ _x : Fin m → Bool, (D : ℝ) ^ 2 * c ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ hterm i x
          _ = (m : ℝ) * (2 ^ m : ℝ) * (D : ℝ) ^ 2 * c ^ 2 := by
              simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]; ring
      have hpow_ineq : (m : ℝ) ^ (2 * α) ≤ (m : ℝ) * (D : ℝ) ^ 2 :=
        le_of_mul_le_mul_right (by linarith [hLHS.trans (henflo.trans hRHS)])
          (by positivity : 0 < (2 ^ m : ℝ) * c ^ 2)
      have hm_pow2 : (m : ℝ) ^ (2 * α) = (m : ℝ) * D₁ ^ 2 := by
        rw [show (2 * α : ℝ) = 1 + (α - 1 / 2) * (2 : ℕ) by ring, Real.rpow_add hm_pos,
          Real.rpow_one, Real.rpow_mul hm_pos.le, Real.rpow_natCast, hm_pow]
      have hD1_sq : D₁ ^ 2 ≤ (D : ℝ) ^ 2 := le_of_mul_le_mul_left (hm_pow2 ▸ hpow_ineq) hm_pos
      nlinarith
    exact (ENNReal.ofReal_le_ofReal hD1_le_D).trans_eq ENNReal.ofReal_coe_nnreal

private lemma unionEuclideanDistortion_comm (D_A D_B : ℝ) :
    unionEuclideanDistortion D_A D_B = unionEuclideanDistortion D_B D_A := by
  rw [unionEuclideanDistortion_def, unionEuclideanDistortion_def]
  refine le_antisymm ?_ ?_ <;>
  · refine iSup₂_le fun X _ ↦ iSup₂_le fun A B ↦ iSup_le fun hAB ↦
      iSup₂_le fun hfA hfB ↦ ?_
    rw [Set.union_comm] at hAB
    exact le_iSup_of_le X (le_iSup_of_le inferInstance (le_iSup_of_le B
      (le_iSup_of_le A (le_iSup_of_le hAB (le_iSup_of_le hfB (le_iSup_of_le hfA le_rfl))))))

/-- Universal lower bound `max D_A D_B ≤ unionEuclideanDistortion D_A D_B` for all
`0 ≤ D_A, D_B`. -/
theorem max_le_unionEuclideanDistortion (D_A D_B : ℝ) (hA : 0 ≤ D_A) (hB : 0 ≤ D_B) :
    ENNReal.ofReal (max D_A D_B) ≤ unionEuclideanDistortion D_A D_B := by
  rcases le_total D_B D_A with hBA | hAB
  · rw [max_eq_left hBA]; exact real_le_unionEuclideanDistortion_left D_A D_B hA hB
  · rw [max_eq_right hAB, unionEuclideanDistortion_comm]
    exact real_le_unionEuclideanDistortion_left D_B D_A hB hA

end

end Papers.arxiv_1602_08426
