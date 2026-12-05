module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yijin Gao, "One Example about the Relationship
between the CD Inequality and CDE' Inequality", arXiv:1610.05871 (v1),
https://arxiv.org/abs/1610.05871. Original paper copyright (c) 2016 Yijin Gao, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# Discrete Laplacians, Iterated Gradient Operators, and Curvature-Dimension Conditions

This module formalizes the foundational definitions, operator identities, and relationships between
the discrete Bakry–Émery curvature-dimension conditions $CD(K, n)$, $CDE(K, n)$, and $CDE'(K, n)$
on locally finite simple graphs from Section 2 of Yijin Gao,
*One Example about the Relationship between the CD Inequality and CDE' Inequality*
(`arXiv:1610.05871v1`).

## Main declarations

- Vertex weights, valuation differences, and walk connectedness:
  `Papers.arxiv_1610_05871.invDegWeight`, `Papers.arxiv_1610_05871.invDegWeight_def`,
  `Papers.arxiv_1610_05871.invDegWeight_nonneg`,
  `Papers.arxiv_1610_05871.invDegWeight_pos_iff`, `Papers.arxiv_1610_05871.valDiff`,
  `Papers.arxiv_1610_05871.valDiff_def`, `Papers.arxiv_1610_05871.valDiff_apply`,
  `Papers.arxiv_1610_05871.valDiff_self`, `Papers.arxiv_1610_05871.valDiff_symm`,
  `Papers.arxiv_1610_05871.valDiff_add_valDiff`,
  `Papers.arxiv_1610_05871.connected_iff_nonempty_and_exists_adj_seq`.
- Normalized Laplacian and iterated gradient operators:
  `Papers.arxiv_1610_05871.normLaplacian`, `Papers.arxiv_1610_05871.normLaplacian_def`,
  `Papers.arxiv_1610_05871.normLaplacian_const`, `Papers.arxiv_1610_05871.normLaplacian_add`,
  `Papers.arxiv_1610_05871.normLaplacian_smul`, `Papers.arxiv_1610_05871.normLaplacian_neg`,
  `Papers.arxiv_1610_05871.normLaplacian_add_const`, `Papers.arxiv_1610_05871.gammaLeibniz`,
  `Papers.arxiv_1610_05871.gammaLeibniz_def`, `Papers.arxiv_1610_05871.gammaLeibniz_comm`,
  `Papers.arxiv_1610_05871.gammaLeibniz_eq_half_sum`, `Papers.arxiv_1610_05871.gammaSq`,
  `Papers.arxiv_1610_05871.gammaSq_def`, `Papers.arxiv_1610_05871.gammaIter`,
  `Papers.arxiv_1610_05871.gammaIter_zero`, `Papers.arxiv_1610_05871.gammaIter_succ`,
  `Papers.arxiv_1610_05871.gammaIter_one_eq_gammaLeibniz`, `Papers.arxiv_1610_05871.gammaTwo`,
  `Papers.arxiv_1610_05871.gammaTwo_def`,
  `Papers.arxiv_1610_05871.gammaTwo_eq_half_normLaplacian_sub`.
- Curvature-dimension conditions:
  `Papers.arxiv_1610_05871.SatisfiesCDAt`, `Papers.arxiv_1610_05871.satisfiesCDAt_iff`,
  `Papers.arxiv_1610_05871.SatisfiesCD`, `Papers.arxiv_1610_05871.satisfiesCD_iff`,
  `Papers.arxiv_1610_05871.tildeGammaTwo`, `Papers.arxiv_1610_05871.tildeGammaTwo_def`,
  `Papers.arxiv_1610_05871.SatisfiesCDEAt`, `Papers.arxiv_1610_05871.satisfiesCDEAt_iff`,
  `Papers.arxiv_1610_05871.SatisfiesCDE`, `Papers.arxiv_1610_05871.satisfiesCDE_iff`,
  `Papers.arxiv_1610_05871.SatisfiesCDEPrimeAt`,
  `Papers.arxiv_1610_05871.satisfiesCDEPrimeAt_iff`,
  `Papers.arxiv_1610_05871.SatisfiesCDEPrime`,
  `Papers.arxiv_1610_05871.satisfiesCDEPrime_iff`.
- Section 2 identities, counterexample, and implications:
  `Papers.arxiv_1610_05871.gammaSq_eq_half_sum_valDiff_sq`,
  `Papers.arxiv_1610_05871.gammaTwo_eq_half_sq_add_double_sum`,
  `Papers.arxiv_1610_05871.gammaTwo_unhalved_ne_on_pathGraph_three`,
  `Papers.arxiv_1610_05871.normLaplacian_sq_le_mul_normLaplacian_log_sq`,
  `Papers.arxiv_1610_05871.SatisfiesCDEPrimeAt.satisfiesCDEAt`,
  `Papers.arxiv_1610_05871.SatisfiesCDEPrime.satisfiesCDE`,
  `Papers.arxiv_1610_05871.satisfiesCDAt_of_satisfiesCDEPrimeAt`,
  `Papers.arxiv_1610_05871.satisfiesCD_of_satisfiesCDEPrime`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1610.05871v1`), Section 2 (lines 121–206):
- Lines 123–126 (vertex measure `\mu_x = 1 / d_x`, Definitions 2.1–2.2: difference in valuations,
  locally finite and connected graphs): `invDegWeight`, `valDiff`,
  `connected_iff_nonempty_and_exists_adj_seq`.
- Lines 127–131 (Definitions 2.3–2.5: normalized Laplacian and `\Gamma`, `\Gamma_i`, `\Gamma_2`
  operators): `normLaplacian`, `gammaLeibniz`, `gammaSq`, `gammaIter`, `gammaTwo`,
  `gammaTwo_eq_half_normLaplacian_sub`.
- Lines 133–136 (Definitions 2.6–2.8: $CD(K, n)$, $CDE(K, n)$, and $CDE'(K, n)$ conditions):
  `SatisfiesCD`, `SatisfiesCDE`, `SatisfiesCDEPrime`.
- Lines 138–152 (Lemma 2.9): `gammaSq_eq_half_sum_valDiff_sq`.
- Lines 155–191 (Lemma 2.10, amended identity and counterexample):
  `gammaTwo_eq_half_sq_add_double_sum`, `gammaTwo_unhalved_ne_on_pathGraph_three`.
- Lines 193–201 (Lemma 2.11, $CDE'(K, n) \implies CDE(K, n)$):
  `normLaplacian_sq_le_mul_normLaplacian_log_sq`, `SatisfiesCDEPrimeAt.satisfiesCDEAt`,
  `SatisfiesCDEPrime.satisfiesCDE`.
- Lines 203–206 (Lemma 2.12, Münch's implication $CDE'(K, n) \implies CD(K, n)$):
  `satisfiesCDAt_of_satisfiesCDEPrimeAt`, `satisfiesCD_of_satisfiesCDEPrime`.

## Formalization notes

- **Lemma 2.10 (`main.tex`, `arXiv:1610.05871v1`, line 155)**:
  the lemma statement writes `\mu_x \sum_{y \in N_x} \mu_y \sum_{z \in N_y} ...` without the
  leading factor `1 / 2` on the double sum (whereas line 185 of the proof retains `1 / 2`, while
  writing `\mu_y` in place of `\mu_x`, and Section 3 uses the intended factor `1 / 2`). The theorem
  `gammaTwo_eq_half_sq_add_double_sum` proves the exact identity with `(1 / 2) * invDegWeight G x`,
  and `gammaTwo_unhalved_ne_on_pathGraph_three` exhibits a counterexample to the literal un-halved
  formula on `pathGraph 3` with strictly positive function `![2, 1, 1]` at vertex `0`
  (`5 / 8 ≠ 3 / 4`).
- **Minor notation slips in `arXiv:1610.05871v1`**: lines 135–136 write `CDE(K, n)` and lowercase
  `k` in the definition of $CDE'(K, n)$; line 196 omits the leading `\mu_x` factor when expanding
  `\Delta \log f(x)` (restored by multiplying by `\mu_x \ge 0` in
  `normLaplacian_sq_le_mul_normLaplacian_log_sq`); and line 200 omits the `-\Gamma(f, \Gamma(f)/f)`
  term of `tildeGammaTwo` when rewriting $CDE'(K, n)$ into $CDE(K, n)$.
-/

public section

open Filter SimpleGraph
open scoped BigOperators Topology

namespace Papers.arxiv_1610_05871

section Basic

variable {V : Type*}

/-- Inverse degree vertex weight `\mu_x = (deg x)⁻¹` on a locally finite simple graph
(taking the value `0` at isolated vertices of degree `0`). -/
@[expose] noncomputable def invDegWeight (G : SimpleGraph V) [G.LocallyFinite] (x : V) : ℝ :=
  (G.degree x : ℝ)⁻¹

lemma invDegWeight_def (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    invDegWeight G x = (G.degree x : ℝ)⁻¹ := rfl

/-- Nonnegativity of the inverse degree vertex weight `invDegWeight G x`. -/
theorem invDegWeight_nonneg (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    0 ≤ invDegWeight G x := by
  rw [invDegWeight_def]
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

/-- `invDegWeight G x` is strictly positive if and only if `x` has positive degree. -/
theorem invDegWeight_pos_iff (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    0 < invDegWeight G x ↔ 0 < G.degree x := by
  rw [invDegWeight_def, inv_pos, Nat.cast_pos]

/-- Difference in valuations `f(x, y) = f(y) - f(x)` for a real-valued vertex function `f`. -/
@[expose] def valDiff (f : V → ℝ) (x y : V) : ℝ := f y - f x

lemma valDiff_def (f : V → ℝ) (x y : V) : valDiff f x y = f y - f x := rfl

@[simp, grind =]
lemma valDiff_apply (f : V → ℝ) (x y : V) : valDiff f x y = f y - f x := rfl

lemma valDiff_self (f : V → ℝ) (x : V) : valDiff f x x = 0 := sub_self (f x)

/-- Antisymmetry of valuation differences: `f(y, x) = -f(x, y)`. -/
theorem valDiff_symm (f : V → ℝ) (x y : V) : valDiff f y x = -valDiff f x y := by
  rw [valDiff_def, valDiff_def]
  ring

/-- Cocycle identity for valuation differences: `f(x, y) + f(y, z) = f(x, z)`. -/
theorem valDiff_add_valDiff (f : V → ℝ) (x y z : V) :
    valDiff f x y + valDiff f y z = valDiff f x z := by
  rw [valDiff_def, valDiff_def, valDiff_def]
  ring

private lemma nonempty_walk_of_adj_seq {G : SimpleGraph V} :
    ∀ (n : ℕ) (seq : Fin (n + 1) → V),
      (∀ i : Fin n, G.Adj (seq i.castSucc) (seq i.succ)) →
      Nonempty (G.Walk (seq 0) (seq (Fin.last n)))
  | 0, _, _ => ⟨Walk.nil⟩
  | n + 1, seq, hadj => by
    obtain ⟨w⟩ := nonempty_walk_of_adj_seq n (fun j ↦ seq j.succ) (fun j ↦ hadj j.succ)
    exact ⟨Walk.cons (hadj 0) w⟩

/-- A simple graph is connected if and only if its vertex type is nonempty and every pair of
vertices is joined by a finite sequence of adjacent vertices. -/
theorem connected_iff_nonempty_and_exists_adj_seq (G : SimpleGraph V) :
    G.Connected ↔
      Nonempty V ∧
        ∀ x y : V, ∃ (n : ℕ) (seq : Fin (n + 1) → V),
          seq 0 = x ∧ seq (Fin.last n) = y ∧
            ∀ i : Fin n, G.Adj (seq i.castSucc) (seq i.succ) := by
  constructor
  · intro hconn
    refine ⟨hconn.nonempty, fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected x y
    refine ⟨w.length, fun i ↦ w.getVert i.1, w.getVert_zero, w.getVert_length, fun i ↦ ?_⟩
    exact w.adj_getVert_succ i.isLt
  · rintro ⟨hne, hseq⟩
    refine G.connected_iff.mpr ⟨fun x y ↦ ?_, hne⟩
    obtain ⟨n, seq, h0, hlast, hadj⟩ := hseq x y
    obtain ⟨w⟩ := nonempty_walk_of_adj_seq n seq hadj
    rw [← h0, ← hlast]
    exact ⟨w⟩

end Basic

section Operators

variable {V : Type*}

/-- Normalized graph Laplacian `\Delta f(x) = \mu_x \sum_{y \in N_x} (f(y) - f(x))` on a
locally finite simple graph. -/
@[expose]
noncomputable def normLaplacian (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  invDegWeight G x * ∑ y ∈ G.neighborFinset x, (f y - f x)

lemma normLaplacian_def (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    normLaplacian G f x = invDegWeight G x * ∑ y ∈ G.neighborFinset x, (f y - f x) := rfl

@[simp]
lemma normLaplacian_const (G : SimpleGraph V) [G.LocallyFinite] (c : ℝ) (x : V) :
    normLaplacian G (fun _ ↦ c) x = 0 := by
  simp [normLaplacian_def]

/-- Additivity of `normLaplacian` in the vertex function. -/
theorem normLaplacian_add (G : SimpleGraph V) [G.LocallyFinite] (f g : V → ℝ) (x : V) :
    normLaplacian G (fun v ↦ f v + g v) x = normLaplacian G f x + normLaplacian G g x := by
  rw [normLaplacian_def, normLaplacian_def, normLaplacian_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Homogeneity of `normLaplacian` under scalar multiplication. -/
theorem normLaplacian_smul (G : SimpleGraph V) [G.LocallyFinite] (c : ℝ) (f : V → ℝ) (x : V) :
    normLaplacian G (fun v ↦ c * f v) x = c * normLaplacian G f x := by
  rw [normLaplacian_def, normLaplacian_def]
  have hsum : (∑ y ∈ G.neighborFinset x, (c * f y - c * f x)) =
      c * ∑ y ∈ G.neighborFinset x, (f y - f x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- Negation equivariance of `normLaplacian`. -/
theorem normLaplacian_neg (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    normLaplacian G (fun v ↦ -f v) x = -normLaplacian G f x := by
  have h : (fun v ↦ -f v) = fun v ↦ (-1 : ℝ) * f v := funext fun v ↦ by ring
  rw [h, normLaplacian_smul]
  ring

/-- Constant-shift invariance of `normLaplacian`. -/
theorem normLaplacian_add_const (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℝ) (c : ℝ) (x : V) :
    normLaplacian G (fun v ↦ f v + c) x = normLaplacian G f x := by
  rw [normLaplacian_add, normLaplacian_const, add_zero]

/-- Bilinear gradient (carré du champ) operator
`\Gamma(f, g)(x) = \frac{1}{2}(\Delta(fg) - f\Delta g - g\Delta f)(x)`. -/
@[expose] noncomputable def gammaLeibniz (G : SimpleGraph V) [G.LocallyFinite]
    (f g : V → ℝ) (x : V) : ℝ :=
  (1 / 2) * (normLaplacian G (fun v ↦ f v * g v) x -
    f x * normLaplacian G g x - g x * normLaplacian G f x)

lemma gammaLeibniz_def (G : SimpleGraph V) [G.LocallyFinite] (f g : V → ℝ) (x : V) :
    gammaLeibniz G f g x =
      (1 / 2) * (normLaplacian G (fun v ↦ f v * g v) x -
        f x * normLaplacian G g x - g x * normLaplacian G f x) := rfl

/-- Diagonal gradient operator `\Gamma(f)(x) = \Gamma(f, f)(x)`. -/
@[expose] noncomputable def gammaSq (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  gammaLeibniz G f f x

lemma gammaSq_def (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    gammaSq G f x = gammaLeibniz G f f x := rfl

/-- Symmetry of `gammaLeibniz` in its two function arguments. -/
theorem gammaLeibniz_comm (G : SimpleGraph V) [G.LocallyFinite] (f g : V → ℝ) (x : V) :
    gammaLeibniz G f g x = gammaLeibniz G g f x := by
  rw [gammaLeibniz_def, gammaLeibniz_def]
  have hmul : (fun v ↦ f v * g v) = fun v ↦ g v * f v := funext fun v ↦ mul_comm _ _
  rw [hmul]
  ring

/-- Neighbor-sum expansion of `gammaLeibniz`:
`\Gamma(f, g)(x) = \frac{1}{2} \mu_x \sum_{y \in N_x} f(x, y) g(x, y)`. -/
theorem gammaLeibniz_eq_half_sum (G : SimpleGraph V) [G.LocallyFinite] (f g : V → ℝ) (x : V) :
    gammaLeibniz G f g x =
      (1 / 2) * invDegWeight G x *
        ∑ y ∈ G.neighborFinset x, valDiff f x y * valDiff g x y := by
  rw [gammaLeibniz_def, normLaplacian_def, normLaplacian_def, normLaplacian_def]
  have hsum :
      (∑ y ∈ G.neighborFinset x, (f y * g y - f x * g x)) -
        f x * ∑ y ∈ G.neighborFinset x, (g y - g x) -
        g x * ∑ y ∈ G.neighborFinset x, (f y - f x) =
        ∑ y ∈ G.neighborFinset x, valDiff f x y * valDiff g x y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [valDiff_def, valDiff_def]; ring
  calc (1 / 2) * (invDegWeight G x * ∑ y ∈ G.neighborFinset x, (f y * g y - f x * g x) -
          f x * (invDegWeight G x * ∑ y ∈ G.neighborFinset x, (g y - g x)) -
          g x * (invDegWeight G x * ∑ y ∈ G.neighborFinset x, (f y - f x)))
      = (1 / 2) * invDegWeight G x *
          ((∑ y ∈ G.neighborFinset x, (f y * g y - f x * g x)) -
            f x * ∑ y ∈ G.neighborFinset x, (g y - g x) -
            g x * ∑ y ∈ G.neighborFinset x, (f y - f x)) := by ring
    _ = (1 / 2) * invDegWeight G x *
          ∑ y ∈ G.neighborFinset x, valDiff f x y * valDiff g x y := by rw [hsum]

/-- First lemma of Section 2 (Lemma 2.9):
`\Gamma(f)(x) = \frac{1}{2} \mu_x \sum_{y \in N_x} f(x, y)^2`. -/
theorem gammaSq_eq_half_sum_valDiff_sq (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℝ) (x : V) :
    gammaSq G f x =
      (1 / 2) * invDegWeight G x * ∑ y ∈ G.neighborFinset x, (valDiff f x y) ^ 2 := by
  rw [gammaSq_def, gammaLeibniz_eq_half_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ (sq (valDiff f x y)).symm

/-- Iterated gradient operators `\Gamma_i(f, g)` defined recursively from `\Gamma_0(f, g) = fg`. -/
@[expose] noncomputable def gammaIter (G : SimpleGraph V) [G.LocallyFinite] :
    ℕ → (V → ℝ) → (V → ℝ) → V → ℝ
  | 0, f, g, x => f x * g x
  | i + 1, f, g, x =>
    (1 / 2) * (normLaplacian G (gammaIter G i f g) x -
      gammaIter G i f (normLaplacian G g) x -
      gammaIter G i (normLaplacian G f) g x)

@[simp]
lemma gammaIter_zero (G : SimpleGraph V) [G.LocallyFinite] (f g : V → ℝ) (x : V) :
    gammaIter G 0 f g x = f x * g x := rfl

lemma gammaIter_succ (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) (f g : V → ℝ) (x : V) :
    gammaIter G (i + 1) f g x =
      (1 / 2) * (normLaplacian G (gammaIter G i f g) x -
        gammaIter G i f (normLaplacian G g) x -
        gammaIter G i (normLaplacian G f) g x) := rfl

/-- At level `i = 1`, `gammaIter` equals `gammaLeibniz`. -/
theorem gammaIter_one_eq_gammaLeibniz (G : SimpleGraph V) [G.LocallyFinite]
    (f g : V → ℝ) (x : V) :
    gammaIter G 1 f g x = gammaLeibniz G f g x := by
  have h0 : gammaIter G 0 f g = fun v ↦ f v * g v := funext (gammaIter_zero G f g)
  rw [gammaIter_succ, h0, gammaIter_zero, gammaIter_zero, gammaLeibniz_def]
  ring

/-- Second-order iterated gradient operator `\Gamma_2(f)(x) = \Gamma_2(f, f)(x)`. -/
@[expose]
noncomputable def gammaTwo (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  gammaIter G 2 f f x

lemma gammaTwo_def (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    gammaTwo G f x = gammaIter G 2 f f x := rfl

/-- Explicit expansion `\Gamma_2(f)(x) = \frac{1}{2} \Delta\Gamma(f)(x) - \Gamma(f, \Delta f)(x)`.
-/
theorem gammaTwo_eq_half_normLaplacian_sub (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℝ) (x : V) :
    gammaTwo G f x =
      (1 / 2) * normLaplacian G (gammaSq G f) x - gammaLeibniz G f (normLaplacian G f) x := by
  have h1 : gammaIter G 1 f f = gammaSq G f :=
    funext fun v ↦ (gammaIter_one_eq_gammaLeibniz G f f v).trans (gammaSq_def G f v).symm
  rw [gammaTwo_def, gammaIter_succ, h1, gammaIter_one_eq_gammaLeibniz,
    gammaIter_one_eq_gammaLeibniz, gammaLeibniz_comm G (normLaplacian G f) f]
  ring

private lemma invDegWeight_mul_degree_of_pos {G : SimpleGraph V} [G.LocallyFinite] {x : V}
    (hx : 0 < G.degree x) :
    invDegWeight G x * (G.degree x : ℝ) = 1 := by
  rw [invDegWeight_def]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hx.ne')

private lemma normLaplacian_gammaSq_eq {G : SimpleGraph V} [G.LocallyFinite]
    (f : V → ℝ) {x : V} (hxpos : 0 < G.degree x) :
    normLaplacian G (gammaSq G f) x =
      (1 / 2) * invDegWeight G x *
        ∑ y ∈ G.neighborFinset x,
          invDegWeight G y *
            ∑ z ∈ G.neighborFinset y, ((valDiff f y z) ^ 2 - (valDiff f x y) ^ 2) := by
  have hxmul : invDegWeight G x * (G.degree x : ℝ) = 1 := invDegWeight_mul_degree_of_pos hxpos
  rw [normLaplacian_def, Finset.sum_sub_distrib, Finset.sum_const,
    G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_sub, ← mul_assoc, hxmul, one_mul,
    gammaSq_eq_half_sum_valDiff_sq G f x]
  have hterm1 :
      (∑ y ∈ G.neighborFinset x, gammaSq G f y) =
        (1 / 2) * ∑ y ∈ G.neighborFinset x,
          invDegWeight G y * ∑ z ∈ G.neighborFinset y, (valDiff f y z) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [gammaSq_eq_half_sum_valDiff_sq, mul_assoc]
  have hterm2 :
      invDegWeight G x * ∑ y ∈ G.neighborFinset x, (valDiff f x y) ^ 2 =
        invDegWeight G x * ∑ y ∈ G.neighborFinset x,
          invDegWeight G y * ∑ z ∈ G.neighborFinset y, (valDiff f x y) ^ 2 := by
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    have hypos : 0 < G.degree y := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm⟩
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, ← mul_assoc,
      invDegWeight_mul_degree_of_pos hypos, one_mul]
  rw [hterm1, mul_left_comm (invDegWeight G x) (1 / 2), mul_assoc, hterm2, ← mul_sub,
    ← mul_sub, ← mul_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]

private lemma gammaLeibniz_normLaplacian_eq {G : SimpleGraph V} [G.LocallyFinite]
    (f : V → ℝ) (x : V) :
    gammaLeibniz G f (normLaplacian G f) x =
      -(1 / 2) * (normLaplacian G f x) ^ 2 +
        (1 / 2) * invDegWeight G x *
          ∑ y ∈ G.neighborFinset x,
            invDegWeight G y *
              ∑ z ∈ G.neighborFinset y, valDiff f x y * valDiff f y z := by
  rw [gammaLeibniz_def, normLaplacian_def, normLaplacian_def]
  have hsum :
      (∑ y ∈ G.neighborFinset x, (f y * normLaplacian G f y - f x * normLaplacian G f x)) -
        f x * ∑ y ∈ G.neighborFinset x, (normLaplacian G f y - normLaplacian G f x) =
        ∑ y ∈ G.neighborFinset x,
          invDegWeight G y * ∑ z ∈ G.neighborFinset y, valDiff f x y * valDiff f y z := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hlin : (f y * normLaplacian G f y - f x * normLaplacian G f x) -
        f x * (normLaplacian G f y - normLaplacian G f x) =
        valDiff f x y * normLaplacian G f y := by
      rw [valDiff_def]; ring
    rw [hlin, normLaplacian_def, mul_left_comm, Finset.mul_sum]
    rfl
  calc (1 / 2) * (invDegWeight G x *
          ∑ y ∈ G.neighborFinset x, (f y * normLaplacian G f y - f x * normLaplacian G f x) -
          f x * (invDegWeight G x *
            ∑ y ∈ G.neighborFinset x, (normLaplacian G f y - normLaplacian G f x)) -
          normLaplacian G f x * normLaplacian G f x)
      = -(1 / 2) * (normLaplacian G f x) ^ 2 +
          (1 / 2) * invDegWeight G x *
            ((∑ y ∈ G.neighborFinset x,
                (f y * normLaplacian G f y - f x * normLaplacian G f x)) -
              f x * ∑ y ∈ G.neighborFinset x,
                (normLaplacian G f y - normLaplacian G f x)) := by ring
    _ = -(1 / 2) * (normLaplacian G f x) ^ 2 +
          (1 / 2) * invDegWeight G x *
            ∑ y ∈ G.neighborFinset x,
              invDegWeight G y *
                ∑ z ∈ G.neighborFinset y, valDiff f x y * valDiff f y z := by rw [hsum]

/-- Repaired second lemma of Section 2:
`\Gamma_2(f)(x)` equals `\frac{1}{2}(\Delta f)^2(x)` plus
`\frac{1}{2} \mu_x \sum_{y \in N_x} \mu_y \sum_{z \in N_y} (f(y, z)^2 - \frac{1}{2} f(x, z)^2)`.
-/
theorem gammaTwo_eq_half_sq_add_double_sum (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℝ) (x : V) :
    gammaTwo G f x =
      (1 / 2) * (normLaplacian G f x) ^ 2 +
        (1 / 2) * invDegWeight G x *
          ∑ y ∈ G.neighborFinset x,
            invDegWeight G y *
              ∑ z ∈ G.neighborFinset y,
                ((valDiff f y z) ^ 2 - (1 / 2) * (valDiff f x z) ^ 2) := by
  by_cases hx0 : G.degree x = 0
  · have hnx : G.neighborFinset x = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hx0]
    have hμ0 : invDegWeight G x = 0 := by simp [invDegWeight_def, hx0]
    rw [gammaTwo_eq_half_normLaplacian_sub, normLaplacian_def, gammaLeibniz_def,
      normLaplacian_def, normLaplacian_def, normLaplacian_def, hnx, hμ0]
    simp
  · have hxpos : 0 < G.degree x := Nat.pos_of_ne_zero hx0
    rw [gammaTwo_eq_half_normLaplacian_sub, normLaplacian_gammaSq_eq f hxpos,
      gammaLeibniz_normLaplacian_eq f x]
    have hcomb :
        (1 / 2) * ((1 / 2) * invDegWeight G x *
            ∑ y ∈ G.neighborFinset x, invDegWeight G y *
              ∑ z ∈ G.neighborFinset y, ((valDiff f y z) ^ 2 - (valDiff f x y) ^ 2)) -
          (1 / 2) * invDegWeight G x *
            ∑ y ∈ G.neighborFinset x, invDegWeight G y *
              ∑ z ∈ G.neighborFinset y, valDiff f x y * valDiff f y z =
          (1 / 2) * invDegWeight G x *
            ∑ y ∈ G.neighborFinset x, invDegWeight G y *
              ∑ z ∈ G.neighborFinset y, ((valDiff f y z) ^ 2 - (1 / 2) * (valDiff f x z) ^ 2) := by
      have hfactor :
          (1 / 2) * ((1 / 2) * invDegWeight G x *
              ∑ y ∈ G.neighborFinset x, invDegWeight G y *
                ∑ z ∈ G.neighborFinset y, ((valDiff f y z) ^ 2 - (valDiff f x y) ^ 2)) -
            (1 / 2) * invDegWeight G x *
              ∑ y ∈ G.neighborFinset x, invDegWeight G y *
                ∑ z ∈ G.neighborFinset y, valDiff f x y * valDiff f y z =
            (1 / 2) * invDegWeight G x *
              ((1 / 2) * ∑ y ∈ G.neighborFinset x, invDegWeight G y *
                  ∑ z ∈ G.neighborFinset y, ((valDiff f y z) ^ 2 - (valDiff f x y) ^ 2) -
                ∑ y ∈ G.neighborFinset x, invDegWeight G y *
                  ∑ z ∈ G.neighborFinset y, valDiff f x y * valDiff f y z) := by ring
      rw [hfactor]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hyfac :
          (1 / 2) * (invDegWeight G y *
              ∑ z ∈ G.neighborFinset y, ((valDiff f y z) ^ 2 - (valDiff f x y) ^ 2)) -
            invDegWeight G y * ∑ z ∈ G.neighborFinset y, valDiff f x y * valDiff f y z =
            invDegWeight G y *
              ((1 / 2) * ∑ z ∈ G.neighborFinset y, ((valDiff f y z) ^ 2 - (valDiff f x y) ^ 2) -
                ∑ z ∈ G.neighborFinset y, valDiff f x y * valDiff f y z) := by ring
      rw [hyfac]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← valDiff_add_valDiff f x y z]
      ring
    linarith

private lemma pathGraph3_neighborFinset_zero :
    (pathGraph 3).neighborFinset 0 = {1} := by
  ext y
  fin_cases y <;> simp [pathGraph_adj]

private lemma pathGraph3_neighborFinset_one :
    (pathGraph 3).neighborFinset 1 = {0, 2} := by
  ext y
  fin_cases y <;> simp [pathGraph_adj]

private lemma pathGraph3_degree_zero : (pathGraph 3).degree 0 = 1 := by
  rw [← (pathGraph 3).card_neighborFinset_eq_degree, pathGraph3_neighborFinset_zero]
  simp

private lemma pathGraph3_degree_one : (pathGraph 3).degree 1 = 2 := by
  rw [← (pathGraph 3).card_neighborFinset_eq_degree, pathGraph3_neighborFinset_one]
  decide

/-- Counterexample to the literal un-halved statement of the second lemma in Section 2: on the
connected locally finite path graph `pathGraph 3` and the strictly positive function `![2, 1, 1]`,
`gammaTwo` at vertex `0` evaluates to `5 / 8`, whereas the un-halved expression evaluates to
`3 / 4`. -/
theorem gammaTwo_unhalved_ne_on_pathGraph_three :
    (pathGraph 3).Connected ∧
      (∀ v : Fin 3, 0 < (![2, 1, 1] : Fin 3 → ℝ) v) ∧
      gammaTwo (pathGraph 3) ![2, 1, 1] 0 ≠
        (1 / 2) * (normLaplacian (pathGraph 3) ![2, 1, 1] 0) ^ 2 +
          invDegWeight (pathGraph 3) 0 *
            ∑ y ∈ (pathGraph 3).neighborFinset 0,
              invDegWeight (pathGraph 3) y *
                ∑ z ∈ (pathGraph 3).neighborFinset y,
                  ((valDiff ![2, 1, 1] y z) ^ 2 - (1 / 2) * (valDiff ![2, 1, 1] 0 z) ^ 2) := by
  refine ⟨connected_pathGraph_add_one 2, fun v ↦ by fin_cases v <;> norm_num, ?_⟩
  let f : Fin 3 → ℝ := ![2, 1, 1]
  have hΔ : normLaplacian (pathGraph 3) f 0 = -1 := by
    rw [normLaplacian_def, invDegWeight_def, pathGraph3_degree_zero, pathGraph3_neighborFinset_zero]
    norm_num [f]
  have hdbl :
      invDegWeight (pathGraph 3) 0 *
          ∑ y ∈ (pathGraph 3).neighborFinset 0,
            invDegWeight (pathGraph 3) y *
              ∑ z ∈ (pathGraph 3).neighborFinset y,
                ((valDiff f y z) ^ 2 - (1 / 2) * (valDiff f 0 z) ^ 2) = 1 / 4 := by
    rw [invDegWeight_def, pathGraph3_degree_zero, pathGraph3_neighborFinset_zero,
      Finset.sum_singleton, invDegWeight_def, pathGraph3_degree_one, pathGraph3_neighborFinset_one,
      Finset.sum_pair (by decide)]
    norm_num [f, valDiff_def]
  have hγ2 : gammaTwo (pathGraph 3) f 0 = 5 / 8 := by
    rw [gammaTwo_eq_half_sq_add_double_sum, mul_assoc, hdbl, hΔ]
    norm_num
  have hunhalved :
      (1 / 2) * (normLaplacian (pathGraph 3) f 0) ^ 2 +
          invDegWeight (pathGraph 3) 0 *
            ∑ y ∈ (pathGraph 3).neighborFinset 0,
              invDegWeight (pathGraph 3) y *
                ∑ z ∈ (pathGraph 3).neighborFinset y,
                  ((valDiff f y z) ^ 2 - (1 / 2) * (valDiff f 0 z) ^ 2) = 3 / 4 := by
    rw [hΔ, hdbl]
    norm_num
  change gammaTwo (pathGraph 3) f 0 ≠ _
  rw [hγ2, hunhalved]
  norm_num

end Operators

section CurvatureConditions

variable {V : Type*}

/-- Pointwise Bakry–Émery curvature-dimension condition `CD(K, n)` at vertex `x`. -/
def SatisfiesCDAt (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, (1 / n) * (normLaplacian G f x) ^ 2 + K * gammaSq G f x ≤ gammaTwo G f x

lemma satisfiesCDAt_iff (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) (x : V) :
    SatisfiesCDAt G K n x ↔
      ∀ f : V → ℝ, (1 / n) * (normLaplacian G f x) ^ 2 + K * gammaSq G f x ≤ gammaTwo G f x :=
  Iff.rfl

/-- Global Bakry–Émery curvature-dimension condition `CD(K, n)` holding at every vertex. -/
def SatisfiesCD (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) : Prop :=
  ∀ x : V, SatisfiesCDAt G K n x

lemma satisfiesCD_iff (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) :
    SatisfiesCD G K n ↔ ∀ x : V, SatisfiesCDAt G K n x := Iff.rfl

/-- Exponential curvature operator
`\tilde{\Gamma}_2(f)(x) = \Gamma_2(f)(x) - \Gamma(f, \Gamma(f)/f)(x)`. -/
@[expose] noncomputable def tildeGammaTwo (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℝ) (x : V) : ℝ :=
  gammaTwo G f x - gammaLeibniz G f (fun v ↦ gammaSq G f v / f v) x

lemma tildeGammaTwo_def (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    tildeGammaTwo G f x =
      gammaTwo G f x - gammaLeibniz G f (fun v ↦ gammaSq G f v / f v) x := rfl

/-- Pointwise exponential curvature-dimension condition `CDE(K, n)` at vertex `x`. -/
def SatisfiesCDEAt (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, (∀ v, 0 < f v) → normLaplacian G f x < 0 →
    (1 / n) * (normLaplacian G f x) ^ 2 + K * gammaSq G f x ≤ tildeGammaTwo G f x

lemma satisfiesCDEAt_iff (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) (x : V) :
    SatisfiesCDEAt G K n x ↔
      ∀ f : V → ℝ, (∀ v, 0 < f v) → normLaplacian G f x < 0 →
        (1 / n) * (normLaplacian G f x) ^ 2 + K * gammaSq G f x ≤ tildeGammaTwo G f x :=
  Iff.rfl

/-- Global exponential curvature-dimension condition `CDE(K, n)` holding at every vertex. -/
def SatisfiesCDE (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) : Prop :=
  ∀ x : V, SatisfiesCDEAt G K n x

lemma satisfiesCDE_iff (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) :
    SatisfiesCDE G K n ↔ ∀ x : V, SatisfiesCDEAt G K n x := Iff.rfl

/-- Pointwise modified exponential curvature-dimension condition `CDE'(K, n)` at vertex `x`. -/
def SatisfiesCDEPrimeAt (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) (x : V) : Prop :=
  ∀ f : V → ℝ, (∀ v, 0 < f v) → normLaplacian G f x < 0 →
    (1 / n) * f x ^ 2 * (normLaplacian G (fun v ↦ Real.log (f v)) x) ^ 2 + K * gammaSq G f x ≤
      tildeGammaTwo G f x

lemma satisfiesCDEPrimeAt_iff (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) (x : V) :
    SatisfiesCDEPrimeAt G K n x ↔
      ∀ f : V → ℝ, (∀ v, 0 < f v) → normLaplacian G f x < 0 →
        (1 / n) * f x ^ 2 * (normLaplacian G (fun v ↦ Real.log (f v)) x) ^ 2 +
          K * gammaSq G f x ≤ tildeGammaTwo G f x :=
  Iff.rfl

/-- Global modified exponential curvature-dimension condition `CDE'(K, n)` holding at every
vertex. -/
def SatisfiesCDEPrime (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) : Prop :=
  ∀ x : V, SatisfiesCDEPrimeAt G K n x

lemma satisfiesCDEPrime_iff (G : SimpleGraph V) [G.LocallyFinite] (K n : ℝ) :
    SatisfiesCDEPrime G K n ↔ ∀ x : V, SatisfiesCDEPrimeAt G K n x := Iff.rfl

/-- Pointwise logarithmic Laplacian inequality: for any strictly positive `f : V → ℝ` with
`\Delta f(x) < 0`, `(\Delta f(x))^2 ≤ f(x)^2 (\Delta \log f(x))^2`. -/
theorem normLaplacian_sq_le_mul_normLaplacian_log_sq {G : SimpleGraph V} [G.LocallyFinite]
    {f : V → ℝ} {x : V} (hf : ∀ v, 0 < f v) (hΔ : normLaplacian G f x < 0) :
    (normLaplacian G f x) ^ 2 ≤ f x ^ 2 * (normLaplacian G (fun v ↦ Real.log (f v)) x) ^ 2 := by
  have hfx : 0 < f x := hf x
  have hsum_le :
      ∑ y ∈ G.neighborFinset x, (Real.log (f y) - Real.log (f x)) ≤
        ∑ y ∈ G.neighborFinset x, (f y - f x) / f x := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hf y) hfx)
    rw [Real.log_div (hf y).ne' hfx.ne'] at hlog
    have hsub : f y / f x - 1 = (f y - f x) / f x := by rw [sub_div, div_self hfx.ne']
    linarith
  have hlap_le : normLaplacian G (fun v ↦ Real.log (f v)) x ≤ normLaplacian G f x / f x := by
    rw [normLaplacian_def, normLaplacian_def, mul_div_assoc, Finset.sum_div]
    exact mul_le_mul_of_nonneg_left hsum_le (invDegWeight_nonneg G x)
  have hmul_le : f x * normLaplacian G (fun v ↦ Real.log (f v)) x ≤ normLaplacian G f x := by
    calc f x * normLaplacian G (fun v ↦ Real.log (f v)) x
        ≤ f x * (normLaplacian G f x / f x) := mul_le_mul_of_nonneg_left hlap_le hfx.le
      _ = normLaplacian G f x := mul_div_cancel₀ _ hfx.ne'
  have hsq :
      (normLaplacian G f x) ^ 2 ≤ (f x * normLaplacian G (fun v ↦ Real.log (f v)) x) ^ 2 := by
    nlinarith
  simpa [mul_pow] using hsq

/-- Pointwise implication `CDE'(K, n) → CDE(K, n)` when `0 < n`. -/
theorem SatisfiesCDEPrimeAt.satisfiesCDEAt {G : SimpleGraph V} [G.LocallyFinite]
    {K n : ℝ} {x : V} (hn : 0 < n) (h : SatisfiesCDEPrimeAt G K n x) :
    SatisfiesCDEAt G K n x := by
  intro f hf hΔ
  have h1 : (1 / n) * (normLaplacian G f x) ^ 2 ≤
      (1 / n) * f x ^ 2 * (normLaplacian G (fun v ↦ Real.log (f v)) x) ^ 2 :=
    (mul_le_mul_of_nonneg_left (normLaplacian_sq_le_mul_normLaplacian_log_sq hf hΔ)
      (one_div_nonneg.mpr hn.le)).trans_eq (mul_assoc _ _ _).symm
  exact (add_le_add h1 le_rfl).trans (h f hf hΔ)

/-- Global implication `CDE'(K, n) → CDE(K, n)` when `0 < n`. -/
theorem SatisfiesCDEPrime.satisfiesCDE {G : SimpleGraph V} [G.LocallyFinite]
    {K n : ℝ} (hn : 0 < n) (h : SatisfiesCDEPrime G K n) :
    SatisfiesCDE G K n :=
  fun x ↦ (h x).satisfiesCDEAt hn

end CurvatureConditions

section MunchImplication

variable {V : Type*}

private lemma valDiff_const_add (c : ℝ) (f : V → ℝ) (x y : V) :
    valDiff (fun v ↦ c + f v) x y = valDiff f x y := by
  rw [valDiff_def, valDiff_def]
  ring

private lemma valDiff_smul (c : ℝ) (f : V → ℝ) (x y : V) :
    valDiff (fun v ↦ c * f v) x y = c * valDiff f x y := by
  rw [valDiff_def, valDiff_def]
  ring

private lemma normLaplacian_const_add (G : SimpleGraph V) [G.LocallyFinite]
    (c : ℝ) (f : V → ℝ) (x : V) :
    normLaplacian G (fun v ↦ c + f v) x = normLaplacian G f x := by
  have hfun : (fun v ↦ c + f v) = fun v ↦ f v + c := funext fun v ↦ add_comm _ _
  rw [hfun, normLaplacian_add_const]

private lemma gammaLeibniz_const_add_left (G : SimpleGraph V) [G.LocallyFinite]
    (c : ℝ) (f g : V → ℝ) (x : V) :
    gammaLeibniz G (fun v ↦ c + f v) g x = gammaLeibniz G f g x := by
  rw [gammaLeibniz_eq_half_sum, gammaLeibniz_eq_half_sum]
  simp only [valDiff_const_add]

private lemma gammaLeibniz_smul_left (G : SimpleGraph V) [G.LocallyFinite]
    (c : ℝ) (f g : V → ℝ) (x : V) :
    gammaLeibniz G (fun v ↦ c * f v) g x = c * gammaLeibniz G f g x := by
  rw [gammaLeibniz_eq_half_sum, gammaLeibniz_eq_half_sum]
  simp only [valDiff_smul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma gammaLeibniz_smul_right (G : SimpleGraph V) [G.LocallyFinite]
    (c : ℝ) (f g : V → ℝ) (x : V) :
    gammaLeibniz G f (fun v ↦ c * g v) x = c * gammaLeibniz G f g x := by
  rw [gammaLeibniz_comm, gammaLeibniz_smul_left, gammaLeibniz_comm]

private lemma gammaSq_const_add (G : SimpleGraph V) [G.LocallyFinite]
    (c : ℝ) (f : V → ℝ) (x : V) :
    gammaSq G (fun v ↦ c + f v) x = gammaSq G f x := by
  rw [gammaSq_eq_half_sum_valDiff_sq, gammaSq_eq_half_sum_valDiff_sq]
  simp only [valDiff_const_add]

private lemma gammaSq_smul (G : SimpleGraph V) [G.LocallyFinite]
    (c : ℝ) (f : V → ℝ) (x : V) :
    gammaSq G (fun v ↦ c * f v) x = c ^ 2 * gammaSq G f x := by
  rw [gammaSq_eq_half_sum_valDiff_sq, gammaSq_eq_half_sum_valDiff_sq]
  simp only [valDiff_smul, mul_pow, ← Finset.mul_sum]
  ring

private lemma gammaSq_neg (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    gammaSq G (fun v ↦ -f v) x = gammaSq G f x := by
  have hfun : (fun v ↦ -f v) = fun v ↦ (-1 : ℝ) * f v := funext fun v ↦ by ring
  rw [hfun, gammaSq_smul]
  ring

private lemma gammaTwo_const_add (G : SimpleGraph V) [G.LocallyFinite]
    (c : ℝ) (f : V → ℝ) (x : V) :
    gammaTwo G (fun v ↦ c + f v) x = gammaTwo G f x := by
  have hγ : gammaSq G (fun v ↦ c + f v) = gammaSq G f :=
    funext fun v ↦ gammaSq_const_add G c f v
  have hΔ : normLaplacian G (fun v ↦ c + f v) = normLaplacian G f :=
    funext fun v ↦ normLaplacian_const_add G c f v
  rw [gammaTwo_eq_half_normLaplacian_sub, gammaTwo_eq_half_normLaplacian_sub, hγ, hΔ,
    gammaLeibniz_const_add_left]

private lemma gammaTwo_smul (G : SimpleGraph V) [G.LocallyFinite]
    (c : ℝ) (f : V → ℝ) (x : V) :
    gammaTwo G (fun v ↦ c * f v) x = c ^ 2 * gammaTwo G f x := by
  have hγ : gammaSq G (fun v ↦ c * f v) = fun v ↦ c ^ 2 * gammaSq G f v :=
    funext fun v ↦ gammaSq_smul G c f v
  have hΔ : normLaplacian G (fun v ↦ c * f v) = fun v ↦ c * normLaplacian G f v :=
    funext fun v ↦ normLaplacian_smul G c f v
  rw [gammaTwo_eq_half_normLaplacian_sub, gammaTwo_eq_half_normLaplacian_sub, hγ, hΔ,
    normLaplacian_smul, gammaLeibniz_smul_left, gammaLeibniz_smul_right]
  ring

private lemma gammaTwo_neg (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    gammaTwo G (fun v ↦ -f v) x = gammaTwo G f x := by
  have hfun : (fun v ↦ -f v) = fun v ↦ (-1 : ℝ) * f v := funext fun v ↦ by ring
  rw [hfun, gammaTwo_smul]
  ring

private lemma normLaplacian_congr {G : SimpleGraph V} [G.LocallyFinite] {f₁ f₂ : V → ℝ} {x : V}
    (hx : f₁ x = f₂ x) (hnb : ∀ y ∈ G.neighborFinset x, f₁ y = f₂ y) :
    normLaplacian G f₁ x = normLaplacian G f₂ x := by
  rw [normLaplacian_def, normLaplacian_def]
  congr 1
  exact Finset.sum_congr rfl fun y hy ↦ by rw [hnb y hy, hx]

private lemma gammaSq_congr {G : SimpleGraph V} [G.LocallyFinite] {f₁ f₂ : V → ℝ} {x : V}
    (hx : f₁ x = f₂ x) (hnb : ∀ y ∈ G.neighborFinset x, f₁ y = f₂ y) :
    gammaSq G f₁ x = gammaSq G f₂ x := by
  rw [gammaSq_eq_half_sum_valDiff_sq, gammaSq_eq_half_sum_valDiff_sq]
  congr 1
  exact Finset.sum_congr rfl fun y hy ↦ by rw [valDiff_def, valDiff_def, hnb y hy, hx]

private lemma gammaTwo_congr {G : SimpleGraph V} [G.LocallyFinite] {f₁ f₂ : V → ℝ} {x : V}
    (hx : f₁ x = f₂ x) (hnb : ∀ y ∈ G.neighborFinset x, f₁ y = f₂ y)
    (hnb2 : ∀ y ∈ G.neighborFinset x, ∀ z ∈ G.neighborFinset y, f₁ z = f₂ z) :
    gammaTwo G f₁ x = gammaTwo G f₂ x := by
  rw [gammaTwo_eq_half_sq_add_double_sum, gammaTwo_eq_half_sq_add_double_sum,
    normLaplacian_congr hx hnb]
  congr 2
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun z hz ↦ by
    rw [valDiff_def, valDiff_def, valDiff_def, valDiff_def, hx, hnb y hy, hnb2 y hy z hz]

private lemma tendsto_normLaplacian {G : SimpleGraph V} [G.LocallyFinite] {l : Filter ℝ}
    {F : ℝ → V → ℝ} {g : V → ℝ} (hF : ∀ v, Tendsto (fun t ↦ F t v) l (𝓝 (g v))) (x : V) :
    Tendsto (fun t ↦ normLaplacian G (F t) x) l (𝓝 (normLaplacian G g x)) := by
  simp only [normLaplacian_def]
  refine tendsto_const_nhds.mul ?_
  exact tendsto_finsetSum _ fun y _ ↦ (hF y).sub (hF x)

private lemma tendsto_gammaLeibniz {G : SimpleGraph V} [G.LocallyFinite] {l : Filter ℝ}
    {F₁ F₂ : ℝ → V → ℝ} {g₁ g₂ : V → ℝ}
    (hF₁ : ∀ v, Tendsto (fun t ↦ F₁ t v) l (𝓝 (g₁ v)))
    (hF₂ : ∀ v, Tendsto (fun t ↦ F₂ t v) l (𝓝 (g₂ v))) (x : V) :
    Tendsto (fun t ↦ gammaLeibniz G (F₁ t) (F₂ t) x) l (𝓝 (gammaLeibniz G g₁ g₂ x)) := by
  simp only [gammaLeibniz_eq_half_sum, valDiff_def]
  refine tendsto_const_nhds.mul ?_
  exact tendsto_finsetSum _ fun y _ ↦ ((hF₁ y).sub (hF₁ x)).mul ((hF₂ y).sub (hF₂ x))

private lemma tendsto_gammaSq {G : SimpleGraph V} [G.LocallyFinite] {l : Filter ℝ}
    {F : ℝ → V → ℝ} {g : V → ℝ} (hF : ∀ v, Tendsto (fun t ↦ F t v) l (𝓝 (g v))) (x : V) :
    Tendsto (fun t ↦ gammaSq G (F t) x) l (𝓝 (gammaSq G g x)) := by
  simpa only [gammaSq_def] using tendsto_gammaLeibniz hF hF x

private lemma tendsto_gammaTwo {G : SimpleGraph V} [G.LocallyFinite] {l : Filter ℝ}
    {F : ℝ → V → ℝ} {g : V → ℝ} (hF : ∀ v, Tendsto (fun t ↦ F t v) l (𝓝 (g v))) (x : V) :
    Tendsto (fun t ↦ gammaTwo G (F t) x) l (𝓝 (gammaTwo G g x)) := by
  simp only [gammaTwo_eq_half_normLaplacian_sub]
  have h1 : Tendsto (fun t ↦ normLaplacian G (gammaSq G (F t)) x) l
      (𝓝 (normLaplacian G (gammaSq G g) x)) :=
    tendsto_normLaplacian (fun v ↦ tendsto_gammaSq hF v) x
  have h2 : Tendsto (fun t ↦ gammaLeibniz G (F t) (normLaplacian G (F t)) x) l
      (𝓝 (gammaLeibniz G g (normLaplacian G g) x)) :=
    tendsto_gammaLeibniz hF (fun v ↦ tendsto_normLaplacian hF v) x
  exact (tendsto_const_nhds.mul h1).sub h2

private lemma tendsto_log_one_add_mul_div (a : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.log (1 + ε * a) / ε) (𝓝[>] 0) (𝓝 a) := by
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ 0 < 1 + ε * a := by
    have hcont : Continuous fun ε : ℝ ↦ 1 + ε * a := by fun_prop
    have hopen : IsOpen {ε : ℝ | 0 < 1 + ε * a} := isOpen_lt continuous_const hcont
    have h1 : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), 0 < 1 + ε * a :=
      hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * a)
    exact eventually_mem_nhdsWithin.and (h1.filter_mono nhdsWithin_le_nhds)
  have hlower : Tendsto (fun ε : ℝ ↦ a / (1 + ε * a)) (𝓝[>] 0) (𝓝 a) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ a / (1 + ε * a)) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hmem] with ε ⟨hε, hpos⟩
    have hle := Real.one_sub_inv_le_log_of_pos hpos
    have hsub : 1 - (1 + ε * a)⁻¹ = (ε * a) / (1 + ε * a) := by
      field_simp [hpos.ne']
      ring
    rw [hsub] at hle
    calc a / (1 + ε * a)
        = (ε * a) / (1 + ε * a) / ε := by field_simp [hε.ne']
      _ ≤ Real.log (1 + ε * a) / ε := div_le_div_of_nonneg_right hle hε.le
  · filter_upwards [hmem] with ε ⟨hε, hpos⟩
    have hle := Real.log_le_sub_one_of_pos hpos
    have hsub : 1 + ε * a - 1 = ε * a := by ring
    rw [hsub] at hle
    calc Real.log (1 + ε * a) / ε
        ≤ (ε * a) / ε := div_le_div_of_nonneg_right hle hε.le
      _ = a := by field_simp [hε.ne']

private lemma cdePrime_scaled_ineq {G : SimpleGraph V} [G.LocallyFinite]
    {K n : ℝ} {x : V} (h : SatisfiesCDEPrimeAt G K n x)
    {g₀ : V → ℝ} (hg₀ : normLaplacian G g₀ x < 0)
    {ε : ℝ} (hε : 0 < ε) (hf_pos : ∀ v, 0 < 1 + ε * g₀ v) :
    (1 / n) * (1 + ε * g₀ x) ^ 2 *
        (normLaplacian G (fun v ↦ Real.log (1 + ε * g₀ v) / ε) x) ^ 2 +
        K * gammaSq G g₀ x ≤
      gammaTwo G g₀ x -
        ε * gammaLeibniz G g₀ (fun v ↦ gammaSq G g₀ v / (1 + ε * g₀ v)) x := by
  let f : V → ℝ := fun v ↦ 1 + ε * g₀ v
  have hf_lap : normLaplacian G f x < 0 := by
    change normLaplacian G (fun v ↦ 1 + ε * g₀ v) x < 0
    rw [normLaplacian_const_add, normLaplacian_smul]
    exact mul_neg_of_pos_of_neg hε hg₀
  have hcde := h f hf_pos hf_lap
  have hlog_eq :
      normLaplacian G (fun v ↦ Real.log (f v)) x =
        ε * normLaplacian G (fun v ↦ Real.log (f v) / ε) x := by
    rw [← normLaplacian_smul]
    congr 1
    ext v
    exact (mul_div_cancel₀ _ hε.ne').symm
  have hγ_eps : gammaSq G f x = ε ^ 2 * gammaSq G g₀ x := by
    change gammaSq G (fun v ↦ 1 + ε * g₀ v) x = _
    rw [gammaSq_const_add, gammaSq_smul]
  have hγ2_eps : gammaTwo G f x = ε ^ 2 * gammaTwo G g₀ x := by
    change gammaTwo G (fun v ↦ 1 + ε * g₀ v) x = _
    rw [gammaTwo_const_add, gammaTwo_smul]
  have hcorr_eps :
      gammaLeibniz G f (fun v ↦ gammaSq G f v / f v) x =
        ε ^ 3 * gammaLeibniz G g₀ (fun v ↦ gammaSq G g₀ v / f v) x := by
    have hsq_fun : (fun v ↦ gammaSq G f v / f v) =
        fun v ↦ ε ^ 2 * (gammaSq G g₀ v / f v) := funext fun v ↦ by
      change gammaSq G (fun u ↦ 1 + ε * g₀ u) v / f v = _
      rw [gammaSq_const_add, gammaSq_smul]
      ring
    change gammaLeibniz G (fun v ↦ 1 + ε * g₀ v) (fun v ↦ gammaSq G f v / f v) x = _
    rw [gammaLeibniz_const_add_left, gammaLeibniz_smul_left, hsq_fun, gammaLeibniz_smul_right]
    ring
  have hdiv := div_le_div_of_nonneg_right hcde (sq_nonneg ε)
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have h_lhs :
      ((1 / n) * (f x) ^ 2 * (normLaplacian G (fun v ↦ Real.log (f v)) x) ^ 2 +
          K * gammaSq G f x) / ε ^ 2 =
        (1 / n) * (f x) ^ 2 * (normLaplacian G (fun v ↦ Real.log (f v) / ε) x) ^ 2 +
          K * gammaSq G g₀ x := by
    rw [hlog_eq, hγ_eps, mul_pow]
    calc ((1 / n) * (f x) ^ 2 * (ε ^ 2 * (normLaplacian G (fun v ↦ Real.log (f v) / ε) x) ^ 2) +
            K * (ε ^ 2 * gammaSq G g₀ x)) / ε ^ 2
        = ((1 / n) * (f x) ^ 2 * (normLaplacian G (fun v ↦ Real.log (f v) / ε) x) ^ 2 +
            K * gammaSq G g₀ x) * ε ^ 2 / ε ^ 2 := by ring
      _ = _ := mul_div_cancel_right₀ _ hε2
  have h_rhs :
      tildeGammaTwo G f x / ε ^ 2 =
        gammaTwo G g₀ x - ε * gammaLeibniz G g₀ (fun v ↦ gammaSq G g₀ v / f v) x := by
    rw [tildeGammaTwo_def, hγ2_eps, hcorr_eps]
    calc (ε ^ 2 * gammaTwo G g₀ x -
            ε ^ 3 * gammaLeibniz G g₀ (fun v ↦ gammaSq G g₀ v / f v) x) / ε ^ 2
        = (gammaTwo G g₀ x -
            ε * gammaLeibniz G g₀ (fun v ↦ gammaSq G g₀ v / f v) x) * ε ^ 2 / ε ^ 2 := by ring
      _ = _ := mul_div_cancel_right₀ _ hε2
  rwa [h_lhs, h_rhs] at hdiv

private lemma satisfiesCDAt_of_satisfiesCDEPrimeAt_of_neg_of_bounded {G : SimpleGraph V}
    [G.LocallyFinite] {K n : ℝ} {x : V} (h : SatisfiesCDEPrimeAt G K n x)
    {g₀ : V → ℝ} (hg₀ : normLaplacian G g₀ x < 0)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ v : V, |g₀ v| < M) :
    (1 / n) * (normLaplacian G g₀ x) ^ 2 + K * gammaSq G g₀ x ≤ gammaTwo G g₀ x := by
  have hε_mem : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < M⁻¹ := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < M⁻¹ := Iio_mem_nhds (inv_pos.mpr hM)
    exact eventually_mem_nhdsWithin.and (h1.filter_mono nhdsWithin_le_nhds)
  have hf_ineq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 / n) * (1 + ε * g₀ x) ^ 2 *
          (normLaplacian G (fun v ↦ Real.log (1 + ε * g₀ v) / ε) x) ^ 2 +
          K * gammaSq G g₀ x ≤
        gammaTwo G g₀ x -
          ε * gammaLeibniz G g₀ (fun v ↦ gammaSq G g₀ v / (1 + ε * g₀ v)) x := by
    filter_upwards [hε_mem] with ε ⟨hε, hεM⟩
    have hf_pos : ∀ v, 0 < 1 + ε * g₀ v := fun v ↦ by
      have habs : |ε * g₀ v| < 1 := by
        rw [abs_mul, abs_of_pos hε]
        calc ε * |g₀ v| ≤ ε * M := mul_le_mul_of_nonneg_left (hbound v).le hε.le
          _ < M⁻¹ * M := mul_lt_mul_of_pos_right hεM hM
          _ = 1 := inv_mul_cancel₀ hM.ne'
      linarith [(abs_lt.mp habs).1]
    exact cdePrime_scaled_ineq h hg₀ hε hf_pos
  have hf_lim : ∀ v, Tendsto (fun ε : ℝ ↦ 1 + ε * g₀ v) (𝓝[>] 0) (𝓝 1) := fun v ↦ by
    have hcont : Continuous fun ε : ℝ ↦ 1 + ε * g₀ v := by fun_prop
    have h0 : Tendsto (fun ε : ℝ ↦ 1 + ε * g₀ v) (𝓝[>] 0) (𝓝 (1 + 0 * g₀ v)) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [zero_mul, add_zero] at h0
  have hlog_lim :
      Tendsto (fun ε : ℝ ↦ normLaplacian G (fun v ↦ Real.log (1 + ε * g₀ v) / ε) x)
        (𝓝[>] 0) (𝓝 (normLaplacian G g₀ x)) :=
    tendsto_normLaplacian (F := fun ε v ↦ Real.log (1 + ε * g₀ v) / ε)
      (fun v ↦ tendsto_log_one_add_mul_div (g₀ v)) x
  have hcorr_lim :
      Tendsto (fun ε : ℝ ↦ gammaLeibniz G g₀ (fun v ↦ gammaSq G g₀ v / (1 + ε * g₀ v)) x)
        (𝓝[>] 0) (𝓝 (gammaLeibniz G g₀ (gammaSq G g₀) x)) := by
    refine tendsto_gammaLeibniz (F₁ := fun _ ↦ g₀)
      (F₂ := fun ε v ↦ gammaSq G g₀ v / (1 + ε * g₀ v))
      (g₁ := g₀) (g₂ := gammaSq G g₀) (fun _ ↦ tendsto_const_nhds) (fun v ↦ ?_) x
    have hdiv : Tendsto (fun ε : ℝ ↦ gammaSq G g₀ v / (1 + ε * g₀ v)) (𝓝[>] 0)
        (𝓝 (gammaSq G g₀ v / 1)) :=
      tendsto_const_nhds.div (hf_lim v) one_ne_zero
    rwa [div_one] at hdiv
  have hlhs_lim :
      Tendsto (fun ε : ℝ ↦
        (1 / n) * (1 + ε * g₀ x) ^ 2 *
            (normLaplacian G (fun v ↦ Real.log (1 + ε * g₀ v) / ε) x) ^ 2 +
          K * gammaSq G g₀ x)
        (𝓝[>] 0) (𝓝 ((1 / n) * (normLaplacian G g₀ x) ^ 2 + K * gammaSq G g₀ x)) := by
    rw [show (1 / n) * (normLaplacian G g₀ x) ^ 2 + K * gammaSq G g₀ x =
        (1 / n) * (1 : ℝ) ^ 2 * (normLaplacian G g₀ x) ^ 2 + K * gammaSq G g₀ x by ring]
    exact ((tendsto_const_nhds.mul ((hf_lim x).pow 2)).mul (hlog_lim.pow 2)).add
      tendsto_const_nhds
  have hrhs_lim :
      Tendsto (fun ε : ℝ ↦
        gammaTwo G g₀ x - ε * gammaLeibniz G g₀ (fun v ↦ gammaSq G g₀ v / (1 + ε * g₀ v)) x)
        (𝓝[>] 0) (𝓝 (gammaTwo G g₀ x)) := by
    have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := tendsto_const_nhds (x := gammaTwo G g₀ x).sub (hε0.mul hcorr_lim)
    rwa [zero_mul, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hf_ineq

private lemma satisfiesCDAt_of_satisfiesCDEPrimeAt_of_neg {G : SimpleGraph V} [G.LocallyFinite]
    {K n : ℝ} {x : V} (h : SatisfiesCDEPrimeAt G K n x)
    {g : V → ℝ} (hg : normLaplacian G g x < 0) :
    (1 / n) * (normLaplacian G g x) ^ 2 + K * gammaSq G g x ≤ gammaTwo G g x := by
  classical
  let s : Finset V :=
    insert x (G.neighborFinset x ∪ (G.neighborFinset x).biUnion fun y ↦ G.neighborFinset y)
  let g₀ : V → ℝ := fun v ↦ if v ∈ s then g v else 0
  have hx : g₀ x = g x := by simp [g₀, s]
  have hnb : ∀ y ∈ G.neighborFinset x, g₀ y = g y := fun y hy ↦ by
    have hy_mem : y ∈ s := Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
    simp [g₀, hy_mem]
  have hnb2 : ∀ y ∈ G.neighborFinset x, ∀ z ∈ G.neighborFinset y, g₀ z = g z :=
    fun y hy z hz ↦ by
      have hz_mem : z ∈ s := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩))
      simp [g₀, hz_mem]
  have hΔ_eq : normLaplacian G g₀ x = normLaplacian G g x := normLaplacian_congr hx hnb
  have hγ_eq : gammaSq G g₀ x = gammaSq G g x := gammaSq_congr hx hnb
  have hγ2_eq : gammaTwo G g₀ x = gammaTwo G g x := gammaTwo_congr hx hnb hnb2
  have hg₀_lap : normLaplacian G g₀ x < 0 := hΔ_eq ▸ hg
  let M : ℝ := 1 + ∑ u ∈ s, |g u|
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun u _ ↦ abs_nonneg (g u))
  have hbound : ∀ v : V, |g₀ v| < M := fun v ↦ by
    dsimp only [g₀]
    split_ifs with hv
    · have hle : |g v| ≤ ∑ u ∈ s, |g u| := Finset.single_le_sum (fun u _ ↦ abs_nonneg (g u)) hv
      linarith
    · simpa [abs_zero] using hM
  rw [← hΔ_eq, ← hγ_eq, ← hγ2_eq]
  exact satisfiesCDAt_of_satisfiesCDEPrimeAt_of_neg_of_bounded h hg₀_lap hM hbound

/-- Fourth lemma of Section 2 (Münch's implication): pointwise `CDE'(K, n)` implies pointwise
`CD(K, n)` for all `K, n : ℝ`. -/
theorem satisfiesCDAt_of_satisfiesCDEPrimeAt {G : SimpleGraph V} [G.LocallyFinite]
    {K n : ℝ} {x : V} (h : SatisfiesCDEPrimeAt G K n x) :
    SatisfiesCDAt G K n x := by
  classical
  intro g
  rcases lt_trichotomy (normLaplacian G g x) 0 with hlt | heq | hgt
  · exact satisfiesCDAt_of_satisfiesCDEPrimeAt_of_neg h hlt
  · by_cases hx0 : G.degree x = 0
    · have hnx : G.neighborFinset x = ∅ := by
        rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hx0]
      have hμ0 : invDegWeight G x = 0 := by simp [invDegWeight_def, hx0]
      have hγ : gammaSq G g x = 0 := by simp [gammaSq_eq_half_sum_valDiff_sq, hnx, hμ0]
      have hγ2 : gammaTwo G g x = 0 := by
        rw [gammaTwo_eq_half_normLaplacian_sub, normLaplacian_def, gammaLeibniz_def,
          normLaplacian_def, normLaplacian_def, normLaplacian_def, hnx, hμ0]
        simp
      rw [heq, hγ, hγ2]
      norm_num
    · have hxpos : 0 < G.degree x := Nat.pos_of_ne_zero hx0
      have hxmul : invDegWeight G x * (G.degree x : ℝ) = 1 := invDegWeight_mul_degree_of_pos hxpos
      let gδ : ℝ → V → ℝ := fun δ v ↦ if v = x then g v + δ else g v
      have hineq : ∀ᶠ δ : ℝ in 𝓝[>] 0,
          (1 / n) * (normLaplacian G (gδ δ) x) ^ 2 + K * gammaSq G (gδ δ) x ≤
            gammaTwo G (gδ δ) x := by
        filter_upwards [eventually_mem_nhdsWithin] with δ (hδ : 0 < δ)
        have hlap : normLaplacian G (gδ δ) x < 0 := by
          have hsum :
              (∑ y ∈ G.neighborFinset x, (gδ δ y - gδ δ x)) =
                (∑ y ∈ G.neighborFinset x, (g y - g x)) - (G.degree x : ℝ) * δ := by
            have hcongr :
                (∑ y ∈ G.neighborFinset x, (gδ δ y - gδ δ x)) =
                  ∑ y ∈ G.neighborFinset x, ((g y - g x) - δ) := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hne : y ≠ x := ((G.mem_neighborFinset x y).mp hy).ne.symm
              simp [gδ, hne]
              ring
            rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
              nsmul_eq_mul]
          rw [normLaplacian_def, hsum, mul_sub, ← normLaplacian_def, heq, zero_sub, ← mul_assoc,
            hxmul, one_mul]
          linarith
        exact satisfiesCDAt_of_satisfiesCDEPrimeAt_of_neg h hlap
      have hg_lim : ∀ v, Tendsto (fun δ : ℝ ↦ gδ δ v) (𝓝[>] 0) (𝓝 (g v)) := fun v ↦ by
        dsimp only [gδ]
        split_ifs
        · have hcont : Continuous fun δ : ℝ ↦ g v + δ := by fun_prop
          simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · exact tendsto_const_nhds
      have hlhs_lim :
          Tendsto (fun δ : ℝ ↦
            (1 / n) * (normLaplacian G (gδ δ) x) ^ 2 + K * gammaSq G (gδ δ) x)
            (𝓝[>] 0) (𝓝 ((1 / n) * (normLaplacian G g x) ^ 2 + K * gammaSq G g x)) :=
        (tendsto_const_nhds.mul ((tendsto_normLaplacian hg_lim x).pow 2)).add
          (tendsto_const_nhds.mul (tendsto_gammaSq hg_lim x))
      exact le_of_tendsto_of_tendsto hlhs_lim (tendsto_gammaTwo hg_lim x) hineq
  · have hneg : normLaplacian G (fun v ↦ -g v) x < 0 := by
      rw [normLaplacian_neg]
      linarith
    have hcd := satisfiesCDAt_of_satisfiesCDEPrimeAt_of_neg h hneg
    rw [normLaplacian_neg, neg_sq, gammaSq_neg, gammaTwo_neg] at hcd
    exact hcd

/-- Fourth lemma of Section 2 (Münch's implication): global `CDE'(K, n)` implies global
`CD(K, n)` for all `K, n : ℝ`. -/
theorem satisfiesCD_of_satisfiesCDEPrime {G : SimpleGraph V} [G.LocallyFinite]
    {K n : ℝ} (h : SatisfiesCDEPrime G K n) :
    SatisfiesCD G K n :=
  fun x ↦ satisfiesCDAt_of_satisfiesCDEPrimeAt (h x)

end MunchImplication

end Papers.arxiv_1610_05871
