module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua You, Man Yang, JInxi Li, Liyong Ren,
   "Spectrum of a class of matrices and its applications", arXiv:1612.00648,
   https://arxiv.org/abs/1612.00648. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_00648.GraphK

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Radius of Connected Simple Graphs with Given Vertex Connectivity

This module formalizes the Main Theorem and Proposition 5.2 of Section 5 ("Spectral radius of
connected graphs with given connectivity", `main.tex` lines
893–1044) of Lihua You, Man Yang, Jinxi Li, and Liyong Ren, *Spectrum of a class of matrices and its
applications* (`arXiv:1612.00648v1`), in Lean under standard Lean axioms.

## Main declarations

- **Quotient characteristic polynomials of $K(n, k, p)$ and $K(n, k, 1)$**:
  `charpoly_quotientMatrix_adjMatrix_graphK`, `charpoly_quotientMatrix_adjMatrix_graphK_one`,
  `charpoly_quotientMatrix_signlessLapMatrix_graphK`,
  `charpoly_quotientMatrix_distMatrix_graphK`, `charpoly_quotientMatrix_distMatrix_graphK_one`,
  `charpoly_quotientMatrix_distSignlessLapMatrix_graphK`,
  `charpoly_quotientMatrix_distSignlessLapMatrix_graphK_one`,
  `charpoly_quotientMatrix_lapMatrix_graphK`, `charpoly_quotientMatrix_distLapMatrix_graphK`.
- **Section 5 Main Theorem (`\label{eq51}`–`\label{eq54}`) and erratum counterexample**:
  `graphAdjSpectralRadius_le_of_inConnClass`, `graphSignlessLapSpectralRadius_le_of_inConnClass`,
  `distSpectralRadius_ge_of_inConnClass`, `distSignlessLapSpectralRadius_ge_of_inConnClass`,
  `graph_connectivity_spectral_bounds`, `distSignlessLapSpectralRadius_graphK_three_one_one`,
  `not_isRoot_literal_eq54_graphK_three_one_one`.
- **Proposition 5.2**:
  `roots_charpoly_lapMatrix_graphK`, `roots_charpoly_map_complex_lapMatrix_graphK`,
  `roots_charpoly_distLapMatrix_graphK`, `roots_charpoly_map_complex_distLapMatrix_graphK`.

## Source correspondence

All references below correspond to `main.tex` (`arXiv:1612.00648v1`,
lines 893–1044):
- Main Theorem of Section 5 (`\label{eq51}`–`\label{eq54}`, lines 893–1001):
  `graphAdjSpectralRadius_le_of_inConnClass`, `graphSignlessLapSpectralRadius_le_of_inConnClass`,
  `distSpectralRadius_ge_of_inConnClass`, `distSignlessLapSpectralRadius_ge_of_inConnClass`,
  `graph_connectivity_spectral_bounds`, and `not_isRoot_literal_eq54_graphK_three_one_one`.
- Proposition 5.2 (`\label{prop52}`, lines 1008–1043):
  `roots_charpoly_lapMatrix_graphK`, `roots_charpoly_map_complex_lapMatrix_graphK`,
  `roots_charpoly_distLapMatrix_graphK`, `roots_charpoly_map_complex_distLapMatrix_graphK`.

## Formalization Notes

In `arXiv:1612.00648v1`, equation on line 918 prints the linear coefficient of the
characteristic polynomial of $B(\mathcal{Q}(K(n, k, 1)))$ as $8n^2 - 19kn - 24n + 8k + 16$. The
expansion from lines 995–998 at $p = 1$, $q = n - k - 1$ gives $8n^2 - 3kn - 24n + 8k + 16$ instead
(`charpoly_quotientMatrix_distSignlessLapMatrix_graphK_one`). On $K(3, 1, 1) \in \mathcal{C}(3, 1)$
($P_3$), $q^D(K(3, 1, 1)) = \frac{7 + \sqrt{17}}{2} \approx 5.562$ is a root of the repaired cubic
$\lambda^3 - 8\lambda^2 + 15\lambda - 8 = (\lambda - 1)(\lambda^2 - 7\lambda + 8)$, whereas the
literal `-19kn` polynomial $\lambda^3 - 8\lambda^2 - 33\lambda - 8$ evaluates to
$-48 \cdot \frac{7 + \sqrt{17}}{2} \ne 0$ (`not_isRoot_literal_eq54_graphK_three_one_one`).
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix Polynomial

namespace Papers.arxiv_1612_00648

/-! ### 1. Characteristic Polynomials of Quotient Matrices of $K(n, k, p)$ -/

section QuotientCharpolys

private lemma natCast_sub_sub_eq {n k p : ℕ} (hpk : p + k ≤ n) :
    ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]

private lemma natCast_sub_sub_pred_eq {n k p : ℕ} (hp1 : 1 ≤ p) (hpk : p + k ≤ n) :
    ((n - (p - 1) - k : ℕ) : ℝ) = (n : ℝ) - p - k + 1 := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hp1, Nat.cast_one]
  ring

private lemma charpoly_of_fin3_entries (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ) :
    (!![a₀₀, a₀₁, a₀₂; a₁₀, a₁₁, a₁₂; a₂₀, a₂₁, a₂₂] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      Polynomial.X ^ 3 -
      Polynomial.C (a₀₀ + a₁₁ + a₂₂) * Polynomial.X ^ 2 +
      Polynomial.C ((a₀₀ * a₁₁ - a₀₁ * a₁₀) + (a₀₀ * a₂₂ - a₀₂ * a₂₀) +
        (a₁₁ * a₂₂ - a₁₂ * a₂₁)) * Polynomial.X -
      Polynomial.C (a₀₀ * a₁₁ * a₂₂ - a₀₀ * a₁₂ * a₂₁ - a₀₁ * a₁₀ * a₂₂ +
        a₀₁ * a₁₂ * a₂₀ + a₀₂ * a₁₀ * a₂₁ - a₀₂ * a₁₁ * a₂₀) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  rfl

/-- Characteristic polynomial of $B(A(K(n, k, p)))$. -/
theorem charpoly_quotientMatrix_adjMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (quotientMatrix Sigma.fst ((graphK n k p).adjMatrix ℝ)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 +
        Polynomial.C ((p : ℝ) * ((n - p - k : ℕ) : ℝ) - 2 * n + 3) * Polynomial.X +
        Polynomial.C ((p : ℝ) * ((n - p - k : ℕ) : ℝ) - n +
          (p : ℝ) * ((n - p - k : ℕ) : ℝ) * k + 1) := by
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  rw [quotientMatrix_adjMatrix_graphK hk1 hp1 hpn, charpoly_of_fin3_entries]
  simp only [hq, map_add, map_sub, map_mul, map_zero, map_one, map_ofNat]
  ring

/-- Specialization of `charpoly_quotientMatrix_adjMatrix_graphK` at `p = 1`. -/
theorem charpoly_quotientMatrix_adjMatrix_graphK_one {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    (quotientMatrix Sigma.fst ((graphK n k 1).adjMatrix ℝ)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
        Polynomial.C ((n : ℝ) + k - 2) * Polynomial.X +
        Polynomial.C ((k : ℝ) * ((n : ℝ) - k - 2)) := by
  have hp1 : 1 ≤ n - k - 1 := by omega
  have hq : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - k := by
    simpa only [Nat.cast_one] using natCast_sub_sub_eq (n := n) (k := k) (p := 1) (by omega)
  rw [charpoly_quotientMatrix_adjMatrix_graphK hk1 le_rfl hp1, hq]
  simp only [Nat.cast_one, map_sub, map_add, map_mul, map_one, map_ofNat]
  ring

/-- Characteristic polynomial of $B(Q(K(n, k, p)))$ and its exact factorization. -/
theorem charpoly_quotientMatrix_signlessLapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (quotientMatrix Sigma.fst ((graphK n k p).signlessLapMatrix ℝ)).charpoly =
      (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * (n : ℝ) + k - 4) * Polynomial.X +
          Polynomial.C (2 * (k : ℝ) * (n - 1) - 4 * (n - 1) +
            4 * p * ((n - p - k : ℕ) : ℝ))) := by
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  rw [quotientMatrix_signlessLapMatrix_graphK hk1 hp1 hpn, charpoly_of_fin3_entries]
  simp only [hq, map_add, map_sub, map_mul, map_zero, map_one, map_ofNat]
  ring

/-- Characteristic polynomial of $B(\mathcal{D}(K(n, k, p)))$. -/
theorem charpoly_quotientMatrix_distMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (quotientMatrix Sigma.fst ((graphK n k p).distanceMatrix ℝ)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
        Polynomial.C (3 * (p : ℝ) * ((n - p - k : ℕ) : ℝ) + 2 * n - 3) * Polynomial.X +
        Polynomial.C ((p : ℝ) * ((n - p - k : ℕ) : ℝ) * k -
          3 * p * ((n - p - k : ℕ) : ℝ) - n + 1) := by
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  rw [quotientMatrix_distMatrix_graphK hk1 hp1 hpn, charpoly_of_fin3_entries]
  simp only [hq, map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- Specialization of `charpoly_quotientMatrix_distMatrix_graphK` at `p = 1`. -/
theorem charpoly_quotientMatrix_distMatrix_graphK_one {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    (quotientMatrix Sigma.fst ((graphK n k 1).distanceMatrix ℝ)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
        Polynomial.C (5 * (n : ℝ) - 3 * k - 6) * Polynomial.X +
        Polynomial.C ((k : ℝ) * n - (k : ℝ) ^ 2 + 2 * k - 4 * n + 4) := by
  have hp1 : 1 ≤ n - k - 1 := by omega
  have hq : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - k := by
    simpa only [Nat.cast_one] using natCast_sub_sub_eq (n := n) (k := k) (p := 1) (by omega)
  rw [charpoly_quotientMatrix_distMatrix_graphK hk1 le_rfl hp1, hq]
  simp only [Nat.cast_one, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- Characteristic polynomial of $B(\mathcal{Q}(K(n, k, p)))$. -/
theorem charpoly_quotientMatrix_distSignlessLapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    let q : ℝ := ((n - p - k : ℕ) : ℝ)
    (quotientMatrix Sigma.fst ((graphK n k p).distSignlessLapMatrix ℝ)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (5 * (p : ℝ) + 5 * q + 4 * k - 6) * Polynomial.X ^ 2 +
        Polynomial.C (8 * (p : ℝ) ^ 2 + 8 * q ^ 2 + 5 * (k : ℝ) ^ 2 + 12 * p * q +
          13 * p * k + 13 * q * k - 20 * p - 20 * q - 16 * k + 12) * Polynomial.X +
        Polynomial.C (-4 * (p : ℝ) ^ 3 - 4 * q ^ 3 - 2 * (k : ℝ) ^ 3 - 8 * p ^ 2 * q -
          8 * p * q ^ 2 - 10 * p ^ 2 * k - 10 * q ^ 2 * k - 8 * p * k ^ 2 - 8 * q * k ^ 2 -
          16 * p * q * k + 16 * p ^ 2 + 16 * q ^ 2 + 10 * k ^ 2 + 24 * p * q + 26 * p * k +
          26 * q * k - 20 * p - 20 * q - 16 * k + 8) := by
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  rw [quotientMatrix_distSignlessLapMatrix_graphK hk1 hp1 hpn, charpoly_of_fin3_entries]
  simp only [hq, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- Specialization of `charpoly_quotientMatrix_distSignlessLapMatrix_graphK` at `p = 1`, repairing
the `-19kn` typo in equation to `-3kn`. -/
theorem charpoly_quotientMatrix_distSignlessLapMatrix_graphK_one {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    (quotientMatrix Sigma.fst ((graphK n k 1).distSignlessLapMatrix ℝ)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (5 * (n : ℝ) - k - 6) * Polynomial.X ^ 2 +
        Polynomial.C (8 * (n : ℝ) ^ 2 - 3 * k * n - 24 * n + 8 * k + 16) * Polynomial.X +
        Polynomial.C (-4 * (n : ℝ) ^ 3 + 2 * (k + 10) * n ^ 2 -
          2 * (5 * k + 16) * n + 12 * k + 16) := by
  have hp1 : 1 ≤ n - k - 1 := by omega
  have hq : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - k := by
    simpa only [Nat.cast_one] using natCast_sub_sub_eq (n := n) (k := k) (p := 1) (by omega)
  rw [charpoly_quotientMatrix_distSignlessLapMatrix_graphK hk1 le_rfl hp1]
  rw [hq]
  simp only [Nat.cast_one, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
  ring

end QuotientCharpolys

/-! ### 2. Strict Monotonicity in `p` and Section 5 Main Theorem -/

section MainTheorem

private lemma realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (B : Matrix I I ℝ)
    (hB : ∀ i j, 0 ≤ B i j) :
    IsGreatest {r : ℝ | B.charpoly.IsRoot r} B.realSpectralRadius := by
  have hspec := isGreatest_spectrum_realSpectralRadius_of_nonneg hB
  refine ⟨Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec.1, fun r hr ↦ ?_⟩
  exact hspec.2 (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr)

private lemma exists_gt_isRoot_of_monic_deg3_eval_neg (a b c r : ℝ)
    (hr : (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).eval r < 0) :
    ∃ s : ℝ, r < s ∧ (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).IsRoot s := by
  let P : ℝ[X] := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  let M : ℝ := max (|r| + 1) (1 + |a| + |b| + |c|)
  have hMr : r < M := lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self r) (lt_add_one _))
    (le_max_left _ _)
  have hM1 : 1 ≤ M := le_trans (by linarith [abs_nonneg r]) (le_max_left _ _)
  have hM_bound : 1 + |a| + |b| + |c| ≤ M := le_max_right _ _
  have hP_M : 0 < P.eval M := by
    have hev : P.eval M = M ^ 3 + a * M ^ 2 + b * M + c := by
      simp [P]
    have ha : -(|a| * M ^ 2) ≤ a * M ^ 2 := by
      nlinarith [neg_abs_le a, sq_nonneg M]
    have hb : -(|b| * M) ≤ b * M := by
      nlinarith [neg_abs_le b, hM1]
    have hc : -|c| ≤ c := neg_abs_le c
    have hM2_le : M ≤ M ^ 2 := by nlinarith [hM1]
    have hbM : |b| * M ≤ |b| * M ^ 2 := mul_le_mul_of_nonneg_left hM2_le (abs_nonneg b)
    have hcM : |c| ≤ |c| * M ^ 2 := by nlinarith [abs_nonneg c, hM1, hM2_le]
    have hcomb : (1 + |a| + |b| + |c|) * M ^ 2 ≤ M ^ 3 := by
      nlinarith [sq_nonneg M]
    nlinarith [sq_nonneg M]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval r) (P.eval M) := ⟨hr.le, hP_M.le⟩
  obtain ⟨s, ⟨hrs, _⟩, hs0⟩ := intermediate_value_Icc hMr.le P.continuous.continuousOn h0_mem
  have hrs_lt : r < s := hrs.lt_of_ne (fun h ↦ by rw [← h] at hs0; linarith)
  exact ⟨s, hrs_lt, hs0⟩

private lemma exists_gt_isRoot_of_sub_deg3_eval_neg (a b c r : ℝ)
    (hr : (Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).eval r < 0) :
    ∃ s : ℝ, r < s ∧ (Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).IsRoot s := by
  have hr' : (Polynomial.X ^ 3 + Polynomial.C (-a) * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).eval r < 0 := by
    simpa [sub_eq_add_neg, map_neg] using hr
  obtain ⟨s, hrs, hs⟩ := exists_gt_isRoot_of_monic_deg3_eval_neg (-a) b c r hr'
  refine ⟨s, hrs, ?_⟩
  simpa [Polynomial.IsRoot, sub_eq_add_neg, map_neg] using hs

private lemma realSpectralRadius_graphK_eq_quotient {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    graphAdjSpectralRadius (graphK n k p) =
      (quotientMatrix Sigma.fst ((graphK n k p).adjMatrix ℝ)).realSpectralRadius ∧
    graphSignlessLapSpectralRadius (graphK n k p) =
      (quotientMatrix Sigma.fst ((graphK n k p).signlessLapMatrix ℝ)).realSpectralRadius ∧
    distSpectralRadius (graphK n k p) =
      (quotientMatrix Sigma.fst ((graphK n k p).distanceMatrix ℝ)).realSpectralRadius ∧
    (graphK n k p).distSignlessLapSpectralRadius =
      (quotientMatrix Sigma.fst ((graphK n k p).distSignlessLapMatrix ℝ)).realSpectralRadius := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  have heqA : IsEquitableBlockPartition Sigma.fst ((graphK n k p).adjMatrix ℝ) := by
    rw [adjMatrix_graphK_eq_affineOnes]
    exact isEquitableBlockPartition_affineOnesBlockMatrix _ _ _ _
  have heqQ : IsEquitableBlockPartition Sigma.fst ((graphK n k p).signlessLapMatrix ℝ) := by
    rw [signlessLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn]
    exact isEquitableBlockPartition_affineOnesBlockMatrix _ _ _ _
  have heqD : IsEquitableBlockPartition Sigma.fst ((graphK n k p).distanceMatrix ℝ) := by
    rw [distMatrix_graphK_eq_affineOnes hk1]
    exact isEquitableBlockPartition_affineOnesBlockMatrix _ _ _ _
  have heqQD : IsEquitableBlockPartition Sigma.fst ((graphK n k p).distSignlessLapMatrix ℝ) := by
    rw [distSignlessLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn]
    exact isEquitableBlockPartition_affineOnesBlockMatrix _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [graphAdjSpectralRadius_eq_realSpectralRadius]
    exact (heqA.realSpectralRadius_quotientMatrix_eq fun u v ↦ by
      simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num).symm
  · rw [graphSignlessLapSpectralRadius_eq_realSpectralRadius]
    exact (heqQ.realSpectralRadius_quotientMatrix_eq (SimpleGraph.signlessLapMatrix_nonneg _)).symm
  · rw [distSpectralRadius_def]
    exact (heqD.realSpectralRadius_quotientMatrix_eq ((graphK n k p).distanceMatrix_nonneg)).symm
  · rw [SimpleGraph.distSignlessLapSpectralRadius_def]
    exact (heqQD.realSpectralRadius_quotientMatrix_eq
      ((graphK n k p).distSignlessLapMatrix_nonneg)).symm

private lemma adj_graphK_strict_step {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp2 : 2 ≤ p) (hpq : p ≤ n - p - k) :
    graphAdjSpectralRadius (graphK n k p) < graphAdjSpectralRadius (graphK n k (p - 1)) := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hp1_sub : 1 ≤ p - 1 := by omega
  have hpn : p ≤ n - k - 1 := by omega
  have hpn_sub : p - 1 ≤ n - k - 1 := by omega
  let Bp := quotientMatrix Sigma.fst ((graphK n k p).adjMatrix ℝ)
  let Bpm := quotientMatrix Sigma.fst ((graphK n k (p - 1)).adjMatrix ℝ)
  have hBp_nn : ∀ i j, 0 ≤ Bp i j :=
    quotientMatrix_nonneg Sigma.fst fun u v ↦ by
      simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hBpm_nn : ∀ i j, 0 ≤ Bpm i j :=
    quotientMatrix_nonneg Sigma.fst fun u v ↦ by
      simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hρp_eq := (realSpectralRadius_graphK_eq_quotient hk1 hp1 hpn).1
  have hρpm_eq := (realSpectralRadius_graphK_eq_quotient hk1 hp1_sub hpn_sub).1
  set r := graphAdjSpectralRadius (graphK n k p)
  have hr_root : Bp.charpoly.eval r = 0 := by
    have hgr := realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot Bp hBp_nn
    rw [← hρp_eq] at hgr
    exact hgr.1.eq_zero
  have hr_nn : 0 ≤ r := Bp.realSpectralRadius_nonneg.trans_eq hρp_eq.symm
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  have hq_sub : ((n - (p - 1) - k : ℕ) : ℝ) = (n : ℝ) - p - k + 1 :=
    natCast_sub_sub_pred_eq hp1 (by omega)
  have hdiff : Bp.charpoly.eval r - Bpm.charpoly.eval r =
      (((n - p - k : ℕ) : ℝ) - p + 1) * (r + k + 1) := by
    rw [charpoly_quotientMatrix_adjMatrix_graphK hk1 hp1 hpn,
      charpoly_quotientMatrix_adjMatrix_graphK hk1 hp1_sub hpn_sub]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hq, hq_sub, Nat.cast_sub hp1, Nat.cast_one]
    ring
  have hneg : Bpm.charpoly.eval r < 0 := by
    have hpos1 : (0 : ℝ) < ((n - p - k : ℕ) : ℝ) - p + 1 := by
      have : (p : ℝ) ≤ ((n - p - k : ℕ) : ℝ) := by exact_mod_cast hpq
      linarith
    have hpos2 : (0 : ℝ) < r + k + 1 := by positivity
    linarith [mul_pos hpos1 hpos2]
  rw [charpoly_quotientMatrix_adjMatrix_graphK hk1 hp1_sub hpn_sub] at hneg
  obtain ⟨s, hrs, hs_root⟩ := exists_gt_isRoot_of_sub_deg3_eval_neg _ _ _ r hneg
  have hs_root_Bpm : Bpm.charpoly.IsRoot s := by
    rw [charpoly_quotientMatrix_adjMatrix_graphK hk1 hp1_sub hpn_sub]
    exact hs_root
  have hs_le := (realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot Bpm hBpm_nn).2
    hs_root_Bpm
  linarith

private lemma dist_graphK_strict_step {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp2 : 2 ≤ p) (hpq : p ≤ n - p - k) :
    distSpectralRadius (graphK n k (p - 1)) < distSpectralRadius (graphK n k p) := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hp1_sub : 1 ≤ p - 1 := by omega
  have hpn : p ≤ n - k - 1 := by omega
  have hpn_sub : p - 1 ≤ n - k - 1 := by omega
  let Bp := quotientMatrix Sigma.fst ((graphK n k p).distanceMatrix ℝ)
  let Bpm := quotientMatrix Sigma.fst ((graphK n k (p - 1)).distanceMatrix ℝ)
  have hBp_nn : ∀ i j, 0 ≤ Bp i j :=
    quotientMatrix_nonneg Sigma.fst (graphK n k p).distanceMatrix_nonneg
  have hBpm_nn : ∀ i j, 0 ≤ Bpm i j :=
    quotientMatrix_nonneg Sigma.fst (graphK n k (p - 1)).distanceMatrix_nonneg
  have hρp_eq := (realSpectralRadius_graphK_eq_quotient hk1 hp1 hpn).2.2.1
  have hρpm_eq := (realSpectralRadius_graphK_eq_quotient hk1 hp1_sub hpn_sub).2.2.1
  set r := distSpectralRadius (graphK n k (p - 1))
  have hr_root : Bpm.charpoly.eval r = 0 := by
    have hgr := realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot Bpm hBpm_nn
    rw [← hρpm_eq] at hgr
    exact hgr.1.eq_zero
  have hr_ge : (n : ℝ) - 1 ≤ r := by
    have : Nonempty (GraphKVertex n k (p - 1)) := ⟨⟨1, ⟨0, hk1⟩⟩⟩
    have hrow_ge : ∀ v : GraphKVertex n k (p - 1),
        (n : ℝ) - 1 ≤ matrixRowSum ((graphK n k (p - 1)).distanceMatrix ℝ) v := by
      intro v
      have htr : n - 1 ≤ (graphK n k (p - 1)).transmission v := by
        rw [transmission_graphK hk1 (by omega)]
        rcases v with ⟨i, _⟩
        fin_cases i <;> simp <;> omega
      have hcast : ((graphK n k (p - 1)).transmission v : ℝ) =
          matrixRowSum ((graphK n k (p - 1)).distanceMatrix ℝ) v := by
        rw [matrixRowSum_def, SimpleGraph.transmission_def]
        simp [SimpleGraph.distanceMatrix_apply]
      rw [← hcast]
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      rw [← hn1]
      exact Nat.cast_le.mpr htr
    have hinf := inf_matrixRowSum_le_realSpectralRadius (graphK n k (p - 1)).distanceMatrix_nonneg
    rw [← distSpectralRadius_def] at hinf
    have hmin_ge : (n : ℝ) - 1 ≤
        Finset.univ.inf' Finset.univ_nonempty
          (matrixRowSum ((graphK n k (p - 1)).distanceMatrix ℝ)) :=
      Finset.le_inf' _ _ fun v _ ↦ hrow_ge v
    exact hmin_ge.trans hinf
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  have hq_sub : ((n - (p - 1) - k : ℕ) : ℝ) = (n : ℝ) - p - k + 1 :=
    natCast_sub_sub_pred_eq hp1 (by omega)
  have hdiff : Bp.charpoly.eval r - Bpm.charpoly.eval r =
      -(((n - p - k : ℕ) : ℝ) - p + 1) * (3 * r + 3 - k) := by
    rw [charpoly_quotientMatrix_distMatrix_graphK hk1 hp1 hpn,
      charpoly_quotientMatrix_distMatrix_graphK hk1 hp1_sub hpn_sub]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hq, hq_sub, Nat.cast_sub hp1, Nat.cast_one]
    ring
  have hneg : Bp.charpoly.eval r < 0 := by
    have hpos1 : (0 : ℝ) < ((n - p - k : ℕ) : ℝ) - p + 1 := by
      have : (p : ℝ) ≤ ((n - p - k : ℕ) : ℝ) := by exact_mod_cast hpq
      linarith
    have hpos2 : (0 : ℝ) < 3 * r + 3 - k := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) - 2 := by
        have : k + 2 ≤ n := by omega
        have h' : (k : ℝ) + 2 ≤ n := by exact_mod_cast this
        linarith
      have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    linarith [mul_pos hpos1 hpos2]
  rw [charpoly_quotientMatrix_distMatrix_graphK hk1 hp1 hpn] at hneg
  have hneg' : (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 +
      Polynomial.C (-(3 * (p : ℝ) * ((n - p - k : ℕ) : ℝ) + 2 * n - 3)) * Polynomial.X +
      Polynomial.C ((p : ℝ) * ((n - p - k : ℕ) : ℝ) * k -
        3 * p * ((n - p - k : ℕ) : ℝ) - n + 1)).eval r < 0 := by
    convert hneg using 1
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  obtain ⟨s, hrs, hs_root⟩ := exists_gt_isRoot_of_sub_deg3_eval_neg _ _ _ r hneg'
  have hs_root_Bp : Bp.charpoly.IsRoot s := by
    rw [charpoly_quotientMatrix_distMatrix_graphK hk1 hp1 hpn]
    rw [Polynomial.IsRoot.def] at hs_root ⊢
    convert hs_root using 1
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hs_le := (realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot Bp hBp_nn).2
    hs_root_Bp
  linarith

private lemma distSignlessLap_graphK_strict_step {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp2 : 2 ≤ p) (hpq : p ≤ n - p - k) :
    (graphK n k (p - 1)).distSignlessLapSpectralRadius <
      (graphK n k p).distSignlessLapSpectralRadius := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hp1_sub : 1 ≤ p - 1 := by omega
  have hpn : p ≤ n - k - 1 := by omega
  have hpn_sub : p - 1 ≤ n - k - 1 := by omega
  let Bp := quotientMatrix Sigma.fst ((graphK n k p).distSignlessLapMatrix ℝ)
  let Bpm := quotientMatrix Sigma.fst ((graphK n k (p - 1)).distSignlessLapMatrix ℝ)
  have hBp_nn : ∀ i j, 0 ≤ Bp i j :=
    quotientMatrix_nonneg Sigma.fst (graphK n k p).distSignlessLapMatrix_nonneg
  have hBpm_nn : ∀ i j, 0 ≤ Bpm i j :=
    quotientMatrix_nonneg Sigma.fst (graphK n k (p - 1)).distSignlessLapMatrix_nonneg
  have hρp_eq := (realSpectralRadius_graphK_eq_quotient hk1 hp1 hpn).2.2.2
  have hρpm_eq := (realSpectralRadius_graphK_eq_quotient hk1 hp1_sub hpn_sub).2.2.2
  set r := (graphK n k (p - 1)).distSignlessLapSpectralRadius
  have hr_root : Bpm.charpoly.eval r = 0 := by
    have hgr := realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot Bpm hBpm_nn
    rw [← hρpm_eq] at hgr
    exact hgr.1.eq_zero
  have hr_gt : (n : ℝ) - 2 < r := by
    have : Nonempty (GraphKVertex n k (p - 1)) := ⟨⟨1, ⟨0, hk1⟩⟩⟩
    have hrow_ge : ∀ v : GraphKVertex n k (p - 1),
        2 * ((n : ℝ) - 1) ≤ matrixRowSum ((graphK n k (p - 1)).distSignlessLapMatrix ℝ) v := by
      intro v
      have htr : n - 1 ≤ (graphK n k (p - 1)).transmission v := by
        rw [transmission_graphK hk1 (by omega)]
        rcases v with ⟨i, _⟩
        fin_cases i <;> simp <;> omega
      have hrow_eq : matrixRowSum ((graphK n k (p - 1)).distSignlessLapMatrix ℝ) v =
          2 * ((graphK n k (p - 1)).transmission v : ℝ) := by
        rw [matrixRowSum_def]
        have hsum_split : ∑ w : GraphKVertex n k (p - 1),
              (graphK n k (p - 1)).distSignlessLapMatrix ℝ v w =
            (graphK n k (p - 1)).distSignlessLapMatrix ℝ v v +
              ∑ w ∈ Finset.univ.erase v, (graphK n k (p - 1)).distSignlessLapMatrix ℝ v w :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
        rw [hsum_split, SimpleGraph.distSignlessLapMatrix_apply_eq]
        have hrem : ∑ w ∈ Finset.univ.erase v,
              (graphK n k (p - 1)).distSignlessLapMatrix ℝ v w =
            ((graphK n k (p - 1)).transmission v : ℝ) := by
          rw [SimpleGraph.transmission_def, Nat.cast_sum,
            ← Finset.add_sum_erase _ (fun w ↦ ((graphK n k (p - 1)).dist v w : ℝ))
              (Finset.mem_univ v), SimpleGraph.dist_self, Nat.cast_zero, zero_add]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ (Finset.ne_of_mem_erase hw).symm]
        rw [hrem]
        ring
      rw [hrow_eq]
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      rw [← hn1]
      have htrR : ((n - 1 : ℕ) : ℝ) ≤ ((graphK n k (p - 1)).transmission v : ℝ) :=
        Nat.cast_le.mpr htr
      linarith
    have hinf := inf_matrixRowSum_le_realSpectralRadius
      (graphK n k (p - 1)).distSignlessLapMatrix_nonneg
    rw [← SimpleGraph.distSignlessLapSpectralRadius_def] at hinf
    have hmin_ge : 2 * ((n : ℝ) - 1) ≤
        Finset.univ.inf' Finset.univ_nonempty
          (matrixRowSum ((graphK n k (p - 1)).distSignlessLapMatrix ℝ)) :=
      Finset.le_inf' _ _ fun v _ ↦ hrow_ge v
    have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  have hq_sub : ((n - (p - 1) - k : ℕ) : ℝ) = (n : ℝ) - p - k + 1 :=
    natCast_sub_sub_pred_eq hp1 (by omega)
  have hdiff : Bp.charpoly.eval r - Bpm.charpoly.eval r =
      -4 * (r - ((n : ℝ) - 2)) * (((n - p - k : ℕ) : ℝ) - p + 1) := by
    rw [charpoly_quotientMatrix_distSignlessLapMatrix_graphK hk1 hp1 hpn,
      charpoly_quotientMatrix_distSignlessLapMatrix_graphK hk1 hp1_sub hpn_sub]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hq, hq_sub, Nat.cast_sub hp1, Nat.cast_one]
    ring
  have hneg : Bp.charpoly.eval r < 0 := by
    have hpos1 : (0 : ℝ) < r - ((n : ℝ) - 2) := sub_pos.mpr hr_gt
    have hpos2 : (0 : ℝ) < ((n - p - k : ℕ) : ℝ) - p + 1 := by
      have : (p : ℝ) ≤ ((n - p - k : ℕ) : ℝ) := by exact_mod_cast hpq
      linarith
    nlinarith
  rw [charpoly_quotientMatrix_distSignlessLapMatrix_graphK hk1 hp1 hpn] at hneg
  obtain ⟨s, hrs, hs_root⟩ := exists_gt_isRoot_of_sub_deg3_eval_neg _ _ _ r hneg
  have hs_root_Bp : Bp.charpoly.IsRoot s := by
    rw [charpoly_quotientMatrix_distSignlessLapMatrix_graphK hk1 hp1 hpn]
    exact hs_root
  have hs_le := (realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot Bp hBp_nn).2
    hs_root_Bp
  linarith

private lemma graphK_signlessLapSpectralRadius_eq {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    graphSignlessLapSpectralRadius (graphK n k p) =
      (2 * (n : ℝ) + k - 4 +
        Real.sqrt (((k : ℝ) - 2 * n) ^ 2 + 16 * p * (k - n + p))) / 2 := by
  classical
  let B := quotientMatrix Sigma.fst ((graphK n k p).signlessLapMatrix ℝ)
  have hB_nn : ∀ i j, 0 ≤ B i j :=
    quotientMatrix_nonneg Sigma.fst ((graphK n k p).signlessLapMatrix_nonneg)
  have hq_eq := (realSpectralRadius_graphK_eq_quotient hk1 hp1 hpn).2.1
  have hgr := realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot B hB_nn
  let D : ℝ := ((k : ℝ) - 2 * n) ^ 2 + 16 * p * (k - n + p)
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  have hD_eq : D = (2 * (n : ℝ) + k - 4) ^ 2 -
      4 * (2 * (k : ℝ) * (n - 1) - 4 * (n - 1) + 4 * p * ((n - p - k : ℕ) : ℝ)) := by
    dsimp only [D]; rw [hq]; ring
  have hD_pos : 0 < D := by
    have hD2 : D = (k : ℝ) * (4 * n - 3 * k) + 4 * ((n : ℝ) - k - 2 * p) ^ 2 := by
      dsimp only [D]; ring
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have h4n3k : (0 : ℝ) < 4 * n - 3 * k := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) - 2 := by
        have : k + 2 ≤ n := by omega
        have h' : (k : ℝ) + 2 ≤ n := by exact_mod_cast this
        linarith
      have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    rw [hD2]
    positivity
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  let r₀ : ℝ := (2 * (n : ℝ) + k - 4 + Real.sqrt D) / 2
  have hr₀_root : B.charpoly.IsRoot r₀ := by
    rw [Polynomial.IsRoot.def, charpoly_quotientMatrix_signlessLapMatrix_graphK hk1 hp1 hpn]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    have hquad : r₀ ^ 2 - (2 * (n : ℝ) + k - 4) * r₀ +
        (2 * (k : ℝ) * (n - 1) - 4 * (n - 1) + 4 * p * ((n - p - k : ℕ) : ℝ)) = 0 := by
      have hquad_D : 4 * (r₀ ^ 2 - (2 * (n : ℝ) + k - 4) * r₀ +
          (2 * (k : ℝ) * (n - 1) - 4 * (n - 1) + 4 * p * ((n - p - k : ℕ) : ℝ))) =
          Real.sqrt D ^ 2 - (D) := by
        dsimp only [r₀, D]; rw [hq]; ring
      rw [hsq, sub_self] at hquad_D
      linarith
    rw [hquad, mul_zero]
  have hr₀_max : ∀ r : ℝ, B.charpoly.IsRoot r → r ≤ r₀ := by
    intro r hr
    rw [Polynomial.IsRoot.def,
      charpoly_quotientMatrix_signlessLapMatrix_graphK hk1 hp1 hpn] at hr
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hr
    rcases hr with hr1 | hr2
    · have hr_eq : r = (n : ℝ) - 2 := sub_eq_zero.mp hr1
      have h2r₀ : 2 * r₀ - 2 * ((n : ℝ) - 2) = (k : ℝ) + Real.sqrt D := by
        dsimp only [r₀]; ring
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hsqrt_nn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
      linarith
    · have h4 : (2 * r - (2 * (n : ℝ) + k - 4)) ^ 2 = (Real.sqrt D) ^ 2 := by
        rw [hsq, hD_eq]; linear_combination 4 * hr2
      have habs : 2 * r - (2 * (n : ℝ) + k - 4) ≤ Real.sqrt D := by
        nlinarith [Real.sqrt_nonneg D]
      dsimp only [r₀]
      linarith
  have hB_eq_r₀ : B.realSpectralRadius = r₀ :=
    hgr.unique ⟨hr₀_root, hr₀_max⟩
  exact hq_eq.trans hB_eq_r₀

private lemma strict_of_not_one_by_symm {n k : ℕ} {F : ℕ → ℝ}
    (hstep : ∀ p₀, 2 ≤ p₀ → p₀ ≤ n - k - p₀ → F p₀ < F (p₀ - 1))
    (hsymm : ∀ p₀, p₀ + k ≤ n → F p₀ = F (n - k - p₀))
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) (hne1 : p ≠ 1) (hneq : p ≠ n - k - 1) :
    F p < F 1 := by
  have hind : ∀ d : ℕ, ∀ p₀ : ℕ, 2 ≤ p₀ → p₀ ≤ n - k - p₀ → p₀ - 2 = d → F p₀ < F 1 := by
    intro d
    induction d with
    | zero =>
      intro p₀ hp₀ hp₀q hd
      have hp₀2 : p₀ = 2 := by omega
      subst hp₀2
      exact hstep 2 (by omega) hp₀q
    | succ d' ih =>
      intro p₀ hp₀ hp₀q hd
      exact (hstep p₀ hp₀ hp₀q).trans (ih (p₀ - 1) (by omega) (by omega) (by omega))
  by_cases hpq : p ≤ n - k - p
  · exact hind (p - 2) p (by omega) hpq rfl
  · rw [hsymm p (by omega)]
    exact hind (n - k - p - 2) (n - k - p) (by omega) (by omega) rfl

private lemma adj_graphK_strict_of_not_one {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) (hne1 : p ≠ 1) (hneq : p ≠ n - k - 1) :
    graphAdjSpectralRadius (graphK n k p) < graphAdjSpectralRadius (graphK n k 1) :=
  strict_of_not_one_by_symm (n := n) (k := k)
    (F := fun q ↦ graphAdjSpectralRadius (graphK n k q))
    (fun p₀ hp₀ hp₀q ↦ adj_graphK_strict_step hk1 hp₀ (by omega))
    (fun p₀ hpk ↦ graphAdjSpectralRadius_eq_of_iso (graphKSymmIso hpk))
    hp1 hpn hne1 hneq

private lemma dist_graphK_strict_of_not_one {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) (hne1 : p ≠ 1) (hneq : p ≠ n - k - 1) :
    distSpectralRadius (graphK n k 1) < distSpectralRadius (graphK n k p) := by
  have h := strict_of_not_one_by_symm (n := n) (k := k)
    (F := fun q ↦ -distSpectralRadius (graphK n k q))
    (fun p₀ hp₀ hp₀q ↦ neg_lt_neg (dist_graphK_strict_step hk1 hp₀ (by omega)))
    (fun p₀ hpk ↦ congrArg Neg.neg (distSpectralRadius_eq_of_iso (graphKSymmIso hpk)))
    hp1 hpn hne1 hneq
  linarith

private lemma distSignlessLap_graphK_strict_of_not_one {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) (hne1 : p ≠ 1) (hneq : p ≠ n - k - 1) :
    (graphK n k 1).distSignlessLapSpectralRadius <
      (graphK n k p).distSignlessLapSpectralRadius := by
  have h := strict_of_not_one_by_symm (n := n) (k := k)
    (F := fun q ↦ -(graphK n k q).distSignlessLapSpectralRadius)
    (fun p₀ hp₀ hp₀q ↦ neg_lt_neg (distSignlessLap_graphK_strict_step hk1 hp₀ (by omega)))
    (fun p₀ hpk ↦ congrArg Neg.neg
      (SimpleGraph.Iso.distSignlessLapSpectralRadius_eq (graphKSymmIso hpk)))
    hp1 hpn hne1 hneq
  linarith

private lemma signlessLap_graphK_strict_of_not_one {n k p : ℕ} (hk1 : 1 ≤ k)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) (hne1 : p ≠ 1) (hneq : p ≠ n - k - 1) :
    graphSignlessLapSpectralRadius (graphK n k p) <
      graphSignlessLapSpectralRadius (graphK n k 1) := by
  rw [graphK_signlessLapSpectralRadius_eq hk1 hp1 hpn,
    graphK_signlessLapSpectralRadius_eq hk1 le_rfl (by omega)]
  have hlt : ((k : ℝ) - 2 * n) ^ 2 + 16 * p * (k - n + p) <
      ((k : ℝ) - 2 * n) ^ 2 + 16 * 1 * (k - n + 1) := by
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hq_gt : (1 : ℝ) < (n : ℝ) - k - p := by
      have : p + 1 < n - k := by omega
      have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub (by omega)
      have hsub : (p : ℝ) + 1 < (n : ℝ) - k := by rw [← hnk]; exact_mod_cast this
      linarith
    have hprod : 16 * ((p : ℝ) - 1) * ((n : ℝ) - k - p - 1) > 0 := by positivity
    linarith
  have hsqrt : Real.sqrt (((k : ℝ) - 2 * n) ^ 2 + 16 * p * (k - n + p)) <
      Real.sqrt (((k : ℝ) - 2 * n) ^ 2 + 16 * 1 * (k - n + 1)) := by
    refine Real.sqrt_lt_sqrt ?_ hlt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have h4n3k : (0 : ℝ) < 4 * n - 3 * k := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) - 2 := by
        have : k + 2 ≤ n := by omega
        have h' : (k : ℝ) + 2 ≤ n := by exact_mod_cast this
        linarith
      have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    have hid : ((k : ℝ) - 2 * n) ^ 2 + 16 * p * (k - n + p) =
        (k : ℝ) * (4 * n - 3 * k) + 4 * ((n : ℝ) - k - 2 * p) ^ 2 := by ring
    rw [hid]
    positivity
  simp only [Nat.cast_one, mul_one] at hsqrt ⊢
  linarith [hsqrt]

/-- **Section 5 Main Theorem (i)**: for `G ∈ \mathcal{C}(n, k)` (`1 ≤ k ≤ n - 2`),
`ρ(G) ≤ ρ(K(n, k, 1))`, where `ρ(K(n, k, 1))` is the largest real root of
`λ^3 - (n - 3)λ^2 - (n + k - 2)λ + k(n - k - 2) = 0`, with equality iff `G ≃g K(n, k, 1)`. -/
theorem graphAdjSpectralRadius_le_of_inConnClass {n k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hG : InConnClass n k G) :
    graphAdjSpectralRadius G ≤ graphAdjSpectralRadius (graphK n k 1) ∧
      IsGreatest
        {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
          Polynomial.C ((n : ℝ) + k - 2) * Polynomial.X +
          Polynomial.C ((k : ℝ) * ((n : ℝ) - k - 2))).IsRoot r}
        (graphAdjSpectralRadius (graphK n k 1)) ∧
      (graphAdjSpectralRadius G = graphAdjSpectralRadius (graphK n k 1) ↔
        Nonempty (G ≃g graphK n k 1)) := by
  classical
  have hchar : IsGreatest
      {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
        Polynomial.C ((n : ℝ) + k - 2) * Polynomial.X +
        Polynomial.C ((k : ℝ) * ((n : ℝ) - k - 2))).IsRoot r}
      (graphAdjSpectralRadius (graphK n k 1)) := by
    have hB_nn : ∀ i j, 0 ≤ quotientMatrix Sigma.fst ((graphK n k 1).adjMatrix ℝ) i j :=
      quotientMatrix_nonneg Sigma.fst (fun u v : GraphKVertex n k 1 ↦ by
        rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
    have hgr := realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot _ hB_nn
    rw [charpoly_quotientMatrix_adjMatrix_graphK_one hk1 hkn] at hgr
    rwa [(realSpectralRadius_graphK_eq_quotient hk1 le_rfl (by omega)).1]
  obtain ⟨p, hp1, hpn, H, -, ⟨ψ⟩, ⟨hGp, hGp_iff⟩, -, -, -⟩ :=
    exists_le_iso_graphK_of_inConnClass hk1 hkn hG
  have hp_le : graphAdjSpectralRadius (graphK n k p) ≤ graphAdjSpectralRadius (graphK n k 1) := by
    by_cases h1 : p = 1
    · subst h1; exact le_rfl
    · by_cases hq : p = n - k - 1
      · have hsymm : graphAdjSpectralRadius (graphK n k p) =
            graphAdjSpectralRadius (graphK n k 1) := by
          have : n - k - p = 1 := by omega
          exact (graphAdjSpectralRadius_eq_of_iso (graphKSymmIso (by omega))).trans
            (by rw [this])
        exact hsymm.le
      · exact (adj_graphK_strict_of_not_one hk1 hp1 hpn h1 hq).le
  refine ⟨hGp.trans hp_le, hchar, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ graphAdjSpectralRadius_eq_of_iso e⟩⟩
  have h1 : p = 1 ∨ p = n - k - 1 := by
    by_contra! hneither
    have hlt := adj_graphK_strict_of_not_one hk1 hp1 hpn hneither.1 hneither.2
    linarith
  have hp_eq : graphAdjSpectralRadius (graphK n k p) = graphAdjSpectralRadius (graphK n k 1) := by
    rcases h1 with rfl | hq
    · rfl
    · have : n - k - p = 1 := by omega
      exact (graphAdjSpectralRadius_eq_of_iso (graphKSymmIso (by omega))).trans (by rw [this])
  have hGH : G = H := hGp_iff.mp (heq.trans hp_eq.symm)
  obtain ⟨e1⟩ := (nonempty_iso_graphK_one_iff hk1 hp1 hpn).mpr h1
  exact ⟨(hGH ▸ ψ).trans e1⟩

/-- **Section 5 Main Theorem (ii)**: for `G ∈ \mathcal{C}(n, k)`
(`1 ≤ k ≤ n - 2`), `q(G) ≤ q(K(n, k, 1)) = (2n + k - 4 + √((2n - k - 4)^2 + 8k)) / 2`, with
equality iff `G ≃g K(n, k, 1)`. -/
theorem graphSignlessLapSpectralRadius_le_of_inConnClass {n k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hG : InConnClass n k G) :
    graphSignlessLapSpectralRadius G ≤ graphSignlessLapSpectralRadius (graphK n k 1) ∧
      graphSignlessLapSpectralRadius (graphK n k 1) =
        (2 * (n : ℝ) + k - 4 + Real.sqrt ((2 * (n : ℝ) - k - 4) ^ 2 + 8 * k)) / 2 ∧
      (graphSignlessLapSpectralRadius G = graphSignlessLapSpectralRadius (graphK n k 1) ↔
        Nonempty (G ≃g graphK n k 1)) := by
  have heval : graphSignlessLapSpectralRadius (graphK n k 1) =
      (2 * (n : ℝ) + k - 4 + Real.sqrt ((2 * (n : ℝ) - k - 4) ^ 2 + 8 * k)) / 2 := by
    rw [graphK_signlessLapSpectralRadius_eq hk1 le_rfl (by omega)]
    congr 3
    simp only [Nat.cast_one]
    ring
  obtain ⟨p, hp1, hpn, H, -, ⟨ψ⟩, -, ⟨hGp, hGp_iff⟩, -, -⟩ :=
    exists_le_iso_graphK_of_inConnClass hk1 hkn hG
  have hp_le : graphSignlessLapSpectralRadius (graphK n k p) ≤
      graphSignlessLapSpectralRadius (graphK n k 1) := by
    by_cases h1 : p = 1
    · subst h1; exact le_rfl
    · by_cases hq : p = n - k - 1
      · have hsymm : graphSignlessLapSpectralRadius (graphK n k p) =
            graphSignlessLapSpectralRadius (graphK n k 1) := by
          have : n - k - p = 1 := by omega
          exact (graphSignlessLapSpectralRadius_eq_of_iso (graphKSymmIso (by omega))).trans
            (by rw [this])
        exact hsymm.le
      · exact (signlessLap_graphK_strict_of_not_one hk1 hp1 hpn h1 hq).le
  refine ⟨hGp.trans hp_le, heval,
    ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ graphSignlessLapSpectralRadius_eq_of_iso e⟩⟩
  have h1 : p = 1 ∨ p = n - k - 1 := by
    by_contra! hneither
    have hlt := signlessLap_graphK_strict_of_not_one hk1 hp1 hpn hneither.1 hneither.2
    linarith
  have hp_eq : graphSignlessLapSpectralRadius (graphK n k p) =
      graphSignlessLapSpectralRadius (graphK n k 1) := by
    rcases h1 with rfl | hq
    · rfl
    · have : n - k - p = 1 := by omega
      exact (graphSignlessLapSpectralRadius_eq_of_iso (graphKSymmIso (by omega))).trans
        (by rw [this])
  have hGH : G = H := hGp_iff.mp (heq.trans hp_eq.symm)
  obtain ⟨e1⟩ := (nonempty_iso_graphK_one_iff hk1 hp1 hpn).mpr h1
  exact ⟨(hGH ▸ ψ).trans e1⟩

/-- **Section 5 Main Theorem (iii)**: for `G ∈ \mathcal{C}(n, k)`
(`1 ≤ k ≤ n - 2`), `ρ^D(G) ≥ ρ^D(K(n, k, 1))`, where `ρ^D(K(n, k, 1))` is the largest real root of
`λ^3 - (n - 3)λ^2 - (5n - 3k - 6)λ + kn - k^2 + 2k - 4n + 4 = 0`, with equality iff
`G ≃g K(n, k, 1)`. -/
theorem distSpectralRadius_ge_of_inConnClass {n k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hG : InConnClass n k G) :
    distSpectralRadius (graphK n k 1) ≤ distSpectralRadius G ∧
      IsGreatest
        {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
          Polynomial.C (5 * (n : ℝ) - 3 * k - 6) * Polynomial.X +
          Polynomial.C ((k : ℝ) * n - (k : ℝ) ^ 2 + 2 * k - 4 * n + 4)).IsRoot r}
        (distSpectralRadius (graphK n k 1)) ∧
      (distSpectralRadius G = distSpectralRadius (graphK n k 1) ↔
        Nonempty (G ≃g graphK n k 1)) := by
  classical
  have hchar : IsGreatest
      {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
        Polynomial.C (5 * (n : ℝ) - 3 * k - 6) * Polynomial.X +
        Polynomial.C ((k : ℝ) * n - (k : ℝ) ^ 2 + 2 * k - 4 * n + 4)).IsRoot r}
      (distSpectralRadius (graphK n k 1)) := by
    have hB_nn := quotientMatrix_nonneg Sigma.fst (graphK n k 1).distanceMatrix_nonneg
    have hgr := realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot _ hB_nn
    rw [charpoly_quotientMatrix_distMatrix_graphK_one hk1 hkn] at hgr
    rwa [(realSpectralRadius_graphK_eq_quotient hk1 le_rfl (by omega)).2.2.1]
  obtain ⟨p, hp1, hpn, H, -, ⟨ψ⟩, -, -, ⟨hGp, hGp_iff⟩, -⟩ :=
    exists_le_iso_graphK_of_inConnClass hk1 hkn hG
  have hp_le : distSpectralRadius (graphK n k 1) ≤ distSpectralRadius (graphK n k p) := by
    by_cases h1 : p = 1
    · subst h1; exact le_rfl
    · by_cases hq : p = n - k - 1
      · have hsymm : distSpectralRadius (graphK n k p) = distSpectralRadius (graphK n k 1) := by
          have : n - k - p = 1 := by omega
          exact (distSpectralRadius_eq_of_iso (graphKSymmIso (by omega))).trans (by rw [this])
        exact hsymm.symm.le
      · exact (dist_graphK_strict_of_not_one hk1 hp1 hpn h1 hq).le
  refine ⟨hp_le.trans hGp, hchar, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ distSpectralRadius_eq_of_iso e⟩⟩
  have h1 : p = 1 ∨ p = n - k - 1 := by
    by_contra! hneither
    have hlt := dist_graphK_strict_of_not_one hk1 hp1 hpn hneither.1 hneither.2
    linarith
  have hp_eq : distSpectralRadius (graphK n k p) = distSpectralRadius (graphK n k 1) := by
    rcases h1 with rfl | hq
    · rfl
    · have : n - k - p = 1 := by omega
      exact (distSpectralRadius_eq_of_iso (graphKSymmIso (by omega))).trans (by rw [this])
  have hGH : G = H := hGp_iff.mp (heq.trans hp_eq.symm)
  obtain ⟨e1⟩ := (nonempty_iso_graphK_one_iff hk1 hp1 hpn).mpr h1
  exact ⟨(hGH ▸ ψ).trans e1⟩

/-- **Section 5 Main Theorem (iv)** (repaired `\label{eq54}`): for `G ∈ \mathcal{C}(n, k)`
(`1 ≤ k ≤ n - 2`), `q^D(G) ≥ q^D(K(n, k, 1))`, where `q^D(K(n, k, 1))` is the largest real root of
`λ^3 - (5n - k - 6)λ^2 + (8n^2 - 3kn - 24n + 8k + 16)λ - 4n^3 + 2(k + 10)n^2 - 2(5k + 16)n +
12k + 16 = 0` (repairing the `-19kn` typo in equation (5.4) of the paper), with equality iff
`G ≃g K(n, k, 1)`. -/
theorem distSignlessLapSpectralRadius_ge_of_inConnClass {n k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hG : InConnClass n k G) :
    (graphK n k 1).distSignlessLapSpectralRadius ≤ G.distSignlessLapSpectralRadius ∧
      IsGreatest
        {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C (5 * (n : ℝ) - k - 6) * Polynomial.X ^ 2 +
          Polynomial.C (8 * (n : ℝ) ^ 2 - 3 * k * n - 24 * n + 8 * k + 16) * Polynomial.X +
          Polynomial.C (-4 * (n : ℝ) ^ 3 + 2 * (k + 10) * n ^ 2 -
            2 * (5 * k + 16) * n + 12 * k + 16)).IsRoot r}
        (graphK n k 1).distSignlessLapSpectralRadius ∧
      (G.distSignlessLapSpectralRadius = (graphK n k 1).distSignlessLapSpectralRadius ↔
        Nonempty (G ≃g graphK n k 1)) := by
  classical
  have hchar : IsGreatest
      {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C (5 * (n : ℝ) - k - 6) * Polynomial.X ^ 2 +
        Polynomial.C (8 * (n : ℝ) ^ 2 - 3 * k * n - 24 * n + 8 * k + 16) * Polynomial.X +
        Polynomial.C (-4 * (n : ℝ) ^ 3 + 2 * (k + 10) * n ^ 2 -
          2 * (5 * k + 16) * n + 12 * k + 16)).IsRoot r}
      (graphK n k 1).distSignlessLapSpectralRadius := by
    have hB_nn := quotientMatrix_nonneg Sigma.fst (graphK n k 1).distSignlessLapMatrix_nonneg
    have hgr := realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot _ hB_nn
    rw [charpoly_quotientMatrix_distSignlessLapMatrix_graphK_one hk1 hkn] at hgr
    rwa [(realSpectralRadius_graphK_eq_quotient hk1 le_rfl (by omega)).2.2.2]
  obtain ⟨p, hp1, hpn, H, -, ⟨ψ⟩, -, -, -, ⟨hGp, hGp_iff⟩⟩ :=
    exists_le_iso_graphK_of_inConnClass hk1 hkn hG
  have hp_le : (graphK n k 1).distSignlessLapSpectralRadius ≤
      (graphK n k p).distSignlessLapSpectralRadius := by
    by_cases h1 : p = 1
    · subst h1; exact le_rfl
    · by_cases hq : p = n - k - 1
      · have hsymm : (graphK n k p).distSignlessLapSpectralRadius =
            (graphK n k 1).distSignlessLapSpectralRadius := by
          have : n - k - p = 1 := by omega
          exact (SimpleGraph.Iso.distSignlessLapSpectralRadius_eq
            (graphKSymmIso (by omega))).trans (by rw [this])
        exact hsymm.symm.le
      · exact (distSignlessLap_graphK_strict_of_not_one hk1 hp1 hpn h1 hq).le
  refine ⟨hp_le.trans hGp, hchar,
    ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ SimpleGraph.Iso.distSignlessLapSpectralRadius_eq e⟩⟩
  have h1 : p = 1 ∨ p = n - k - 1 := by
    by_contra! hneither
    have hlt := distSignlessLap_graphK_strict_of_not_one hk1 hp1 hpn hneither.1 hneither.2
    linarith
  have hp_eq : (graphK n k p).distSignlessLapSpectralRadius =
      (graphK n k 1).distSignlessLapSpectralRadius := by
    rcases h1 with rfl | hq
    · rfl
    · have : n - k - p = 1 := by omega
      exact (SimpleGraph.Iso.distSignlessLapSpectralRadius_eq
        (graphKSymmIso (by omega))).trans (by rw [this])
  have hGH : G = H := hGp_iff.mp (heq.trans hp_eq.symm)
  obtain ⟨e1⟩ := (nonempty_iso_graphK_one_iff hk1 hp1 hpn).mpr h1
  exact ⟨(hGH ▸ ψ).trans e1⟩

/-- Combined Section 5 Main Theorem assembling parts `(i)`–`(iv)` for every `G ∈ \mathcal{C}(n, k)`
(`1 ≤ k ≤ n - 2`). -/
theorem graph_connectivity_spectral_bounds {n k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hG : InConnClass n k G) :
    (graphAdjSpectralRadius G ≤ graphAdjSpectralRadius (graphK n k 1) ∧
      IsGreatest
        {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
          Polynomial.C ((n : ℝ) + k - 2) * Polynomial.X +
          Polynomial.C ((k : ℝ) * ((n : ℝ) - k - 2))).IsRoot r}
        (graphAdjSpectralRadius (graphK n k 1)) ∧
      (graphAdjSpectralRadius G = graphAdjSpectralRadius (graphK n k 1) ↔
        Nonempty (G ≃g graphK n k 1))) ∧
    (graphSignlessLapSpectralRadius G ≤ graphSignlessLapSpectralRadius (graphK n k 1) ∧
      graphSignlessLapSpectralRadius (graphK n k 1) =
        (2 * (n : ℝ) + k - 4 + Real.sqrt ((2 * (n : ℝ) - k - 4) ^ 2 + 8 * k)) / 2 ∧
      (graphSignlessLapSpectralRadius G = graphSignlessLapSpectralRadius (graphK n k 1) ↔
        Nonempty (G ≃g graphK n k 1))) ∧
    (distSpectralRadius (graphK n k 1) ≤ distSpectralRadius G ∧
      IsGreatest
        {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 3) * Polynomial.X ^ 2 -
          Polynomial.C (5 * (n : ℝ) - 3 * k - 6) * Polynomial.X +
          Polynomial.C ((k : ℝ) * n - (k : ℝ) ^ 2 + 2 * k - 4 * n + 4)).IsRoot r}
        (distSpectralRadius (graphK n k 1)) ∧
      (distSpectralRadius G = distSpectralRadius (graphK n k 1) ↔
        Nonempty (G ≃g graphK n k 1))) ∧
    ((graphK n k 1).distSignlessLapSpectralRadius ≤ G.distSignlessLapSpectralRadius ∧
      IsGreatest
        {r : ℝ | (Polynomial.X ^ 3 - Polynomial.C (5 * (n : ℝ) - k - 6) * Polynomial.X ^ 2 +
          Polynomial.C (8 * (n : ℝ) ^ 2 - 3 * k * n - 24 * n + 8 * k + 16) * Polynomial.X +
          Polynomial.C (-4 * (n : ℝ) ^ 3 + 2 * (k + 10) * n ^ 2 -
            2 * (5 * k + 16) * n + 12 * k + 16)).IsRoot r}
        (graphK n k 1).distSignlessLapSpectralRadius ∧
      (G.distSignlessLapSpectralRadius = (graphK n k 1).distSignlessLapSpectralRadius ↔
        Nonempty (G ≃g graphK n k 1))) :=
  ⟨graphAdjSpectralRadius_le_of_inConnClass hk1 hkn hG,
    graphSignlessLapSpectralRadius_le_of_inConnClass hk1 hkn hG,
    distSpectralRadius_ge_of_inConnClass hk1 hkn hG,
    distSignlessLapSpectralRadius_ge_of_inConnClass hk1 hkn hG⟩

/-- Exact evaluation of $q^D(K(3, 1, 1))$ ($P_3$): `graphK 3 1 1 ∈ \mathcal{C}(3, 1)` and
`q^D(K(3, 1, 1)) = (7 + √17) / 2`. -/
theorem distSignlessLapSpectralRadius_graphK_three_one_one :
    InConnClass 3 1 (graphK 3 1 1) ∧
    (graphK 3 1 1).distSignlessLapSpectralRadius = (7 + Real.sqrt 17) / 2 := by
  classical
  refine ⟨inConnClass_graphK le_rfl le_rfl (by omega), ?_⟩
  let B := quotientMatrix Sigma.fst ((graphK 3 1 1).distSignlessLapMatrix ℝ)
  have hB_nn := quotientMatrix_nonneg Sigma.fst (graphK 3 1 1).distSignlessLapMatrix_nonneg
  have hgr := realSpectralRadius_quotientMatrix_isGreatest_charpoly_isRoot B hB_nn
  have hq := (realSpectralRadius_graphK_eq_quotient (n := 3) (k := 1) (p := 1)
    le_rfl le_rfl (by omega)).2.2.2
  have hcp : B.charpoly = (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C 7 * Polynomial.X +
      Polynomial.C 8) := by
    rw [charpoly_quotientMatrix_distSignlessLapMatrix_graphK_one (n := 3) (k := 1) le_rfl
      (by omega)]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have h1 : (5 * (3 : ℝ) - 1 - 6) = 8 := by norm_num
    have h2 : (8 * (3 : ℝ) ^ 2 - 3 * 1 * 3 - 24 * 3 + 8 * 1 + 16) = 15 := by norm_num
    have h3 : (-4 * (3 : ℝ) ^ 3 + 2 * (1 + 10) * 3 ^ 2 - 2 * (5 * 1 + 16) * 3 + 12 * 1 + 16) =
        -8 := by norm_num
    rw [h1, h2, h3, Polynomial.C_neg]
    simp only [map_ofNat]
    ring
  let r₀ : ℝ := (7 + Real.sqrt 17) / 2
  have hr₀_sq : r₀ ^ 2 - 7 * r₀ + 8 = 0 := by
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have h1 : 4 * (r₀ ^ 2 - 7 * r₀ + 8) = Real.sqrt 17 ^ 2 - 17 := by
      dsimp only [r₀]; ring
    rw [hsq, sub_self] at h1
    linarith
  have hr₀_root : B.charpoly.IsRoot r₀ := by
    rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]
    rw [hr₀_sq, mul_zero]
  have hr₀_max : ∀ r : ℝ, B.charpoly.IsRoot r → r ≤ r₀ := by
    intro r hr
    rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
      mul_eq_zero] at hr
    have hs_nn : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
    have hs_gt : 4 < Real.sqrt 17 := by
      have : Real.sqrt (4 ^ 2) < Real.sqrt 17 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    rcases hr with hr1 | hr2
    · have : r = 1 := sub_eq_zero.mp hr1
      dsimp only [r₀]; linarith
    · have h4 : (2 * r - 7) ^ 2 = Real.sqrt 17 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        linear_combination 4 * hr2
      have hle : 2 * r - 7 ≤ Real.sqrt 17 := by nlinarith
      dsimp only [r₀]; linarith
  have hB_eq : B.realSpectralRadius = r₀ := hgr.unique ⟨hr₀_root, hr₀_max⟩
  exact hq.trans hB_eq

/-- Explicit counterexample to the literal `-19kn` coefficient in equation (`\label{eq54}`, line
918 of `arXiv:1612.00648v1`): for `n = 3, k = 1`, `graphK 3 1 1 ∈ \mathcal{C}(3, 1)` yet
`q^D(K(3, 1, 1)) = (7 + √17) / 2` is not a root of the literal polynomial
`λ^3 - (5n - k - 6)λ^2 + (8n^2 - 19kn - 24n + 8k + 16)λ - 4n^3 + 2(k + 10)n^2 - 2(5k + 16)n +
12k + 16`. -/
theorem not_isRoot_literal_eq54_graphK_three_one_one :
    let n : ℝ := 3
    let k : ℝ := 1
    let P_lit : ℝ[X] :=
      Polynomial.X ^ 3 - Polynomial.C (5 * n - k - 6) * Polynomial.X ^ 2 +
        Polynomial.C (8 * n ^ 2 - 19 * k * n - 24 * n + 8 * k + 16) * Polynomial.X +
        Polynomial.C (-4 * n ^ 3 + 2 * (k + 10) * n ^ 2 - 2 * (5 * k + 16) * n + 12 * k + 16)
    InConnClass 3 1 (graphK 3 1 1) ∧
      ¬ P_lit.IsRoot (graphK 3 1 1).distSignlessLapSpectralRadius := by
  dsimp only
  obtain ⟨hin, heq⟩ := distSignlessLapSpectralRadius_graphK_three_one_one
  refine ⟨hin, fun hroot ↦ ?_⟩
  rw [heq, Polynomial.IsRoot.def] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hzero : ((7 + Real.sqrt 17) / 2) ^ 3 - 8 * ((7 + Real.sqrt 17) / 2) ^ 2 +
      15 * ((7 + Real.sqrt 17) / 2) - 8 = 0 := by
    have hquad : ((7 + Real.sqrt 17) / 2) ^ 2 - 7 * ((7 + Real.sqrt 17) / 2) + 8 = 0 := by
      have h1 : 4 * (((7 + Real.sqrt 17) / 2) ^ 2 - 7 * ((7 + Real.sqrt 17) / 2) + 8) =
          Real.sqrt 17 ^ 2 - 17 := by ring
      rw [hsq, sub_self] at h1
      linarith
    linear_combination (((7 + Real.sqrt 17) / 2) - 1) * hquad
  have hdiff : ((7 + Real.sqrt 17) / 2) ^ 3 - (5 * 3 - 1 - 6) * ((7 + Real.sqrt 17) / 2) ^ 2 +
      (8 * 3 ^ 2 - 19 * 1 * 3 - 24 * 3 + 8 * 1 + 16) * ((7 + Real.sqrt 17) / 2) +
      (-4 * 3 ^ 3 + 2 * (1 + 10) * 3 ^ 2 - 2 * (5 * 1 + 16) * 3 + 12 * 1 + 16) =
      (((7 + Real.sqrt 17) / 2) ^ 3 - 8 * ((7 + Real.sqrt 17) / 2) ^ 2 +
        15 * ((7 + Real.sqrt 17) / 2) - 8) - 48 * ((7 + Real.sqrt 17) / 2) := by ring
  linarith

end MainTheorem

/-! ### 3. Proposition 5.2: Laplacian and Distance Laplacian Spectra of $K(n, k, p)$ -/

section Proposition52

/-- Real characteristic polynomial of $B(L(K(n, k, p)))$ factors as `X * (X - k) * (X - n)`. -/
theorem charpoly_quotientMatrix_lapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (quotientMatrix Sigma.fst ((graphK n k p).lapMatrix ℝ)).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (k : ℝ)) *
        (Polynomial.X - Polynomial.C (n : ℝ)) := by
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  rw [quotientMatrix_lapMatrix_graphK hk1 hp1 hpn, charpoly_of_fin3_entries]
  simp only [hq, map_add, map_sub, map_mul, map_zero, map_neg]
  ring

/-- Real characteristic polynomial of $B(\mathcal{L}(K(n, k, p)))$ factors as
`X * (X - n) * (X - (2n - k))`. -/
theorem charpoly_quotientMatrix_distLapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (quotientMatrix Sigma.fst ((graphK n k p).distLapMatrix ℝ)).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (n : ℝ)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) + p + ((n - p - k : ℕ) : ℝ))) := by
  have hq : ((n - p - k : ℕ) : ℝ) = (n : ℝ) - p - k := natCast_sub_sub_eq (by omega)
  rw [quotientMatrix_distLapMatrix_graphK hk1 hp1 hpn, charpoly_of_fin3_entries]
  simp only [hq, map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

/-- **Proposition 5.2 (i)** (`\label{prop52}`, real spectrum): exact real eigenvalue multiset of
$L(K(n, k, p))$. -/
theorem roots_charpoly_lapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    ((graphK n k p).lapMatrix ℝ).charpoly.roots =
      {0, (k : ℝ)} + Multiset.replicate k (n : ℝ) +
        Multiset.replicate (p - 1) ((p : ℝ) + k) +
        Multiset.replicate (n - p - k - 1) (((n - p - k : ℕ) : ℝ) + k) := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [lapMatrix_graphK_eq_affineOnes hk1 hp1 hpn, roots_charpoly_affineOnesBlockMatrix]
  rw [← lapMatrix_graphK_eq_affineOnes hk1 hp1 hpn,
    charpoly_quotientMatrix_lapMatrix_graphK hk1 hp1 hpn]
  have hX0 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hXk : (Polynomial.X - Polynomial.C (k : ℝ) : ℝ[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have hXn : (Polynomial.X - Polynomial.C (n : ℝ) : ℝ[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hX0 hXk) hXn),
    Polynomial.roots_mul (mul_ne_zero hX0 hXk),
    Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [Fin.sum_univ_three]
  change ({(0 : ℝ)} + {(k : ℝ)} + {(n : ℝ)}) +
      (Multiset.replicate (Fintype.card (Fin p) - 1) ((p : ℝ) + k) +
        Multiset.replicate (Fintype.card (Fin k) - 1) (n : ℝ) +
        Multiset.replicate (Fintype.card (Fin (n - p - k)) - 1)
          (((n - p - k : ℕ) : ℝ) + k)) = _
  simp only [Fintype.card_fin]
  have hk_rep : Multiset.replicate k (n : ℝ) =
      {(n : ℝ)} + Multiset.replicate (k - 1) (n : ℝ) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, Multiset.replicate_add]
    rfl
  have h0k : ({(0 : ℝ), (k : ℝ)} : Multiset ℝ) = {(0 : ℝ)} + {(k : ℝ)} := by rfl
  rw [hk_rep, h0k]
  abel

/-- **Proposition 5.2 (i)** (`\label{prop52}`, complex spectrum): exact complex eigenvalue multiset
of $L(K(n, k, p))$. -/
theorem roots_charpoly_map_complex_lapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (((graphK n k p).lapMatrix ℝ).map Complex.ofRealHom).charpoly.roots =
      {0, (k : ℂ)} + Multiset.replicate k (n : ℂ) +
        Multiset.replicate (p - 1) (((p : ℝ) + k : ℝ) : ℂ) +
        Multiset.replicate (n - p - k - 1) ((((n - p - k : ℕ) : ℝ) + k : ℝ) : ℂ) := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [lapMatrix_graphK_eq_affineOnes hk1 hp1 hpn,
    roots_charpoly_map_complex_affineOnesBlockMatrix]
  rw [← lapMatrix_graphK_eq_affineOnes hk1 hp1 hpn,
    Matrix.charpoly_map, charpoly_quotientMatrix_lapMatrix_graphK hk1 hp1 hpn]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.ofRealHom_eq_coe]
  change (Polynomial.X * (Polynomial.X - Polynomial.C (k : ℂ)) *
      (Polynomial.X - Polynomial.C (n : ℂ))).roots +
      ∑ i, Multiset.replicate (Fintype.card (Fin (![p, k, n - p - k] i)) - 1)
        ((![(p : ℝ) + k, (n : ℝ), ((n - p - k : ℕ) : ℝ) + k] i : ℝ) : ℂ) = _
  have hX0 : (Polynomial.X : ℂ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hXk : (Polynomial.X - Polynomial.C (k : ℂ) : ℂ[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have hXn : (Polynomial.X - Polynomial.C (n : ℂ) : ℂ[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hX0 hXk) hXn),
    Polynomial.roots_mul (mul_ne_zero hX0 hXk),
    Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [Fin.sum_univ_three]
  change ({(0 : ℂ)} + {(k : ℂ)} + {(n : ℂ)}) +
      (Multiset.replicate (Fintype.card (Fin p) - 1) (((p : ℝ) + k : ℝ) : ℂ) +
        Multiset.replicate (Fintype.card (Fin k) - 1) (n : ℂ) +
        Multiset.replicate (Fintype.card (Fin (n - p - k)) - 1)
          ((((n - p - k : ℕ) : ℝ) + k : ℝ) : ℂ)) = _
  simp only [Fintype.card_fin]
  have hk_rep : Multiset.replicate k (n : ℂ) =
      {(n : ℂ)} + Multiset.replicate (k - 1) (n : ℂ) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, Multiset.replicate_add]
    rfl
  have h0k : ({(0 : ℂ), (k : ℂ)} : Multiset ℂ) = {(0 : ℂ)} + {(k : ℂ)} := by rfl
  rw [hk_rep, h0k]
  abel

/-- **Proposition 5.2 (ii)** (`\label{prop52}`, real spectrum): exact real eigenvalue multiset of
$\mathcal{L}(K(n, k, p))$. -/
theorem roots_charpoly_distLapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    ((graphK n k p).distLapMatrix ℝ).charpoly.roots =
      {0, (n : ℝ) + p + ((n - p - k : ℕ) : ℝ)} + Multiset.replicate k (n : ℝ) +
        Multiset.replicate (p - 1) ((n : ℝ) + ((n - p - k : ℕ) : ℝ)) +
        Multiset.replicate (n - p - k - 1) ((n : ℝ) + p) := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [distLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn, roots_charpoly_affineOnesBlockMatrix]
  rw [← distLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn,
    charpoly_quotientMatrix_distLapMatrix_graphK hk1 hp1 hpn]
  have hX0 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hXn : (Polynomial.X - Polynomial.C (n : ℝ) : ℝ[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have hXnpq : (Polynomial.X - Polynomial.C ((n : ℝ) + p + ((n - p - k : ℕ) : ℝ)) : ℝ[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hX0 hXn) hXnpq),
    Polynomial.roots_mul (mul_ne_zero hX0 hXn),
    Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [Fin.sum_univ_three]
  change ({(0 : ℝ)} + {(n : ℝ)} + {(n : ℝ) + p + ((n - p - k : ℕ) : ℝ)}) +
      (Multiset.replicate (Fintype.card (Fin p) - 1) ((n : ℝ) + ((n - p - k : ℕ) : ℝ)) +
        Multiset.replicate (Fintype.card (Fin k) - 1) (n : ℝ) +
        Multiset.replicate (Fintype.card (Fin (n - p - k)) - 1) ((n : ℝ) + p)) = _
  simp only [Fintype.card_fin]
  have hk_rep : Multiset.replicate k (n : ℝ) =
      {(n : ℝ)} + Multiset.replicate (k - 1) (n : ℝ) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, Multiset.replicate_add]
    rfl
  have h0s : ({(0 : ℝ), (n : ℝ) + p + ((n - p - k : ℕ) : ℝ)} : Multiset ℝ) =
      {(0 : ℝ)} + {(n : ℝ) + p + ((n - p - k : ℕ) : ℝ)} := by rfl
  rw [hk_rep, h0s]
  abel

/-- **Proposition 5.2 (ii)** (`\label{prop52}`, complex spectrum): exact complex eigenvalue multiset
of $\mathcal{L}(K(n, k, p))$. -/
theorem roots_charpoly_map_complex_distLapMatrix_graphK {n k p : ℕ}
    (hk1 : 1 ≤ k) (hp1 : 1 ≤ p) (hpn : p ≤ n - k - 1) :
    (((graphK n k p).distLapMatrix ℝ).map Complex.ofRealHom).charpoly.roots =
      {0, (((n : ℝ) + p + ((n - p - k : ℕ) : ℝ) : ℝ) : ℂ)} + Multiset.replicate k (n : ℂ) +
        Multiset.replicate (p - 1) (((n : ℝ) + ((n - p - k : ℕ) : ℝ) : ℝ) : ℂ) +
        Multiset.replicate (n - p - k - 1) (((n : ℝ) + p : ℝ) : ℂ) := by
  let _ : ∀ i : Fin 3, Nonempty (Fin (![p, k, n - p - k] i)) :=
    nonempty_graphKBlocks hk1 hp1 hpn
  rw [distLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn,
    roots_charpoly_map_complex_affineOnesBlockMatrix]
  rw [← distLapMatrix_graphK_eq_affineOnes hk1 hp1 hpn,
    Matrix.charpoly_map, charpoly_quotientMatrix_distLapMatrix_graphK hk1 hp1 hpn]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Complex.ofRealHom_eq_coe]
  change (Polynomial.X * (Polynomial.X - Polynomial.C (n : ℂ)) *
      (Polynomial.X - Polynomial.C (((n : ℝ) + p + ((n - p - k : ℕ) : ℝ) : ℝ) : ℂ))).roots +
      ∑ i, Multiset.replicate (Fintype.card (Fin (![p, k, n - p - k] i)) - 1)
        ((![(n : ℝ) + ((n - p - k : ℕ) : ℝ), (n : ℝ), (n : ℝ) + p] i : ℝ) : ℂ) = _
  have hX0 : (Polynomial.X : ℂ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hXn : (Polynomial.X - Polynomial.C (n : ℂ) : ℂ[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  have hXnpq :
      (Polynomial.X - Polynomial.C (((n : ℝ) + p + ((n - p - k : ℕ) : ℝ) : ℝ) : ℂ) : ℂ[X]) ≠
        0 :=
    (Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hX0 hXn) hXnpq),
    Polynomial.roots_mul (mul_ne_zero hX0 hXn),
    Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [Fin.sum_univ_three]
  change ({(0 : ℂ)} + {(n : ℂ)} + {(((n : ℝ) + p + ((n - p - k : ℕ) : ℝ) : ℝ) : ℂ)}) +
      (Multiset.replicate (Fintype.card (Fin p) - 1)
          (((n : ℝ) + ((n - p - k : ℕ) : ℝ) : ℝ) : ℂ) +
        Multiset.replicate (Fintype.card (Fin k) - 1) (n : ℂ) +
        Multiset.replicate (Fintype.card (Fin (n - p - k)) - 1) (((n : ℝ) + p : ℝ) : ℂ)) = _
  simp only [Fintype.card_fin]
  have hk_rep : Multiset.replicate k (n : ℂ) =
      {(n : ℂ)} + Multiset.replicate (k - 1) (n : ℂ) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, Multiset.replicate_add]
    rfl
  have h0s : ({(0 : ℂ), (((n : ℝ) + p + ((n - p - k : ℕ) : ℝ) : ℝ) : ℂ)} : Multiset ℂ) =
      {(0 : ℂ)} + {(((n : ℝ) + p + ((n - p - k : ℕ) : ℝ) : ℝ) : ℂ)} := by rfl
  rw [hk_rep, h0s]
  abel

end Proposition52

end Papers.arxiv_1612_00648
