module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Ramezani, "Cospectral lifts of graphs",
   arXiv:1601.02354 (v1), https://arxiv.org/abs/1601.02354v1. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1601_02354.Preliminaries

/-!
# Main Results: Spectra of Abelian Lifts and Cospectral Lifts of `6`-Vertex Graphs

This module formalizes Section 3 ("Main result", up to Corollary 1) of F. Ramezani,
*Cospectral lifts of graphs* (`arXiv:1601.02354v1`):

1. **Simple-graph lift spectrum, roots of unity, and symmetric constant lifts** (lines 203–244):
   - `spectrumMultiset_groupLift_eq_fiber_sum` (Theorem 2): for a finite simple graph `G` and a
     group signature `s : G.OrderedEdge → Gr` (in particular any `k`-cyclic or `k`-Abelian
     signature), given a common eigenbasis `b` of `{P_{s e} | e : G.OrderedEdge}`, the spectrum
     multiset of `G(s)` is the multiset union of the spectra of the fiber matrices `A_x` (`x ∈ b`).
   - `eigenvalue_permMatrix_pow_card_eq_one` (Lemma 2): every eigenvalue of `P_g` (`g ∈ Gr`) is a
     `|Gr|`-th root of unity.
   - `areCospectral_constGroupLift_of_isSymm` (Lemma 3): if `G` and `H` are cospectral finite
     simple graphs and `P_g` is symmetric, then the constant lifts `G_g` and `H_g` are cospectral.
2. **The `6`-vertex cospectral non-isomorphic base graphs `baseG` and `baseH`** (lines 252–281):
   - `baseG` and `baseH` on `Fin 6`, determined by the `6 × 6` parameterized fiber matrices
     `A(G)_x` and `A(H)_x` on lines 267–281.
   - `baseG_areCospectral_baseH`: `baseG` and `baseH` share characteristic polynomial
     `X ^ 6 - 7 * X ^ 4 - 4 * X ^ 3 + 7 * X ^ 2 + 4 * X - 1` and are cospectral.
   - `isEmpty_iso_baseG_baseH`: `baseG` and `baseH` are non-isomorphic (maximum degree `3` vs `5`).
3. **Algebraic fiber characteristic polynomials and Theorem 3** (lines 267–323):
   - `fiberMatrixG_charpoly` and `fiberMatrixH_charpoly`: closed-form `6 × 6` characteristic
     polynomials of `A(G)_x` and `A(H)_x` over any field.
   - `inv_sum_eq_two_iff_div_eq`: over any field `K` with nonzero `v, w, y, z`,
     `w * z / (v * y) + v * y / (w * z) = 2 ↔ w / v = y / z`.
   - `baseG_baseH_groupLift_areCospectral` (Theorem 3): if `s` and `s'` are `k`-Abelian signatures
     on `baseG` and `baseH` into `Gr` such that for every character `ψ` of `Gr` the edge
     eigenvalues satisfy `w / v = y / z` and
     `2 * (x * v / w + w / (x * v)) =`
     `y₁ * r₁ / z₁ + z₁ / (y₁ * r₁) + u₁ * w₁ / v₁ + v₁ / (u₁ * w₁)`,
     then `baseG.groupLift s` and `baseH.groupLift s'` are cospectral.
4. **Corollary 1: repaired statement (`v₁ = w`) and counterexample to unguarded statement**
   (lines 324–327):
   - `baseG_baseH_groupLift_areCospectral_of_constraints` (repaired Corollary 1): under the
     signature identities `z = v * y / w`, `u₁ = x`, `y₁ = x`, `w₁ = v`, `r₁ = v`, `z₁ = w`,
     **and** `v₁ = w`, the lifts `baseG.groupLift s` and `baseH.groupLift s'` are cospectral.
   - `not_areCospectral_cor1CounterSig`: a `Multiplicative (ZMod 2)` counterexample satisfying all
     printed constraints of Corollary 1 (`z = v * y / w`, `u₁ = y₁ = x`, `w₁ = r₁ = v`, `z₁ = w`
     identically at the group/signature level, with `v₁ ≠ w`), for which `baseG(s)` and `baseH(s')`
     are **not** cospectral (`det (2 I - A(baseG(s))) = 2025 ≠ 945 = det (2 I - A(baseH(s')))`),
     and a `Multiplicative (ZMod 3)` counterexample `not_areCospectral_cor1CounterSigZMod3` matching
     the `k = 3` setting of Example 1 (`det (2 I - A) = -91125 ≠ -32805`).

## Main declarations

- `Papers.arxiv_1601_02354.spectrumMultiset_groupLift_eq_fiber_sum`,
  `Papers.arxiv_1601_02354.spectrumMultiset_cyclicLift_eq_sum`,
  `Papers.arxiv_1601_02354.eigenvalue_permMatrix_pow_card_eq_one`,
  `Papers.arxiv_1601_02354.areCospectral_constGroupLift_of_isSymm`
- `Papers.arxiv_1601_02354.baseG`, `Papers.arxiv_1601_02354.baseH`,
  `Papers.arxiv_1601_02354.baseG_areCospectral_baseH`,
  `Papers.arxiv_1601_02354.isEmpty_iso_baseG_baseH`
- `Papers.arxiv_1601_02354.fiberMatrixG`, `Papers.arxiv_1601_02354.fiberMatrixH`,
  `Papers.arxiv_1601_02354.fiberMatrixG_charpoly`,
  `Papers.arxiv_1601_02354.fiberMatrixH_charpoly`
- `Papers.arxiv_1601_02354.baseG_baseH_groupLift_areCospectral`
- `Papers.arxiv_1601_02354.baseG_baseH_groupLift_areCospectral_of_constraints`,
  `Papers.arxiv_1601_02354.not_areCospectral_cor1CounterSig`,
  `Papers.arxiv_1601_02354.not_areCospectral_cor1CounterSigZMod3`

## Source correspondence

Corresponds to `liftcospec.tex`, Section 3 (lines 192–327, `arXiv:1601.02354v1`):
- Lines 203–216 (Theorem 2): `spectrumMultiset_groupLift_eq_fiber_sum`,
  `spectrumMultiset_cyclicLift_eq_sum`.
- Lines 218–226 (Lemma 2): `eigenvalue_permMatrix_pow_card_eq_one`.
- Lines 228–244 (Lemma 3): `areCospectral_constGroupLift_of_isSymm`.
- Lines 252–281 (6-vertex cospectral graphs `G, H` and fiber matrices `A(G)_x, A(H)_x`):
  `baseG`, `baseH`, `baseG_areCospectral_baseH`, `isEmpty_iso_baseG_baseH`,
  `fiberMatrixG`, `fiberMatrixH`, `fiberMatrixG_charpoly`, `fiberMatrixH_charpoly`.
- Lines 293–323 (Theorem 3): `baseG_baseH_groupLift_areCospectral`.
- Lines 324–327 (Corollary 1): `baseG_baseH_groupLift_areCospectral_of_constraints` (repaired with
  `v₁ = w`), `not_areCospectral_cor1CounterSig`, `not_areCospectral_cor1CounterSigZMod3`.

## Formalization notes

- **Corollary 1 (`liftcospec.tex`, lines 324–327, `arXiv:1601.02354v1`)**: The printed constraints
  `z = vy / w`, `u₁ = y₁ = x`, `w₁ = r₁ = v`, `z₁ = w` leave `v₁ = λ_x(P_{s'(1, 3)})`
  unconstrained. Substituting them into the second equation of Theorem 3 gives
  `x * v / w + w / (x * v) + x * v / v₁ + v₁ / (x * v)`, which need not equal
  `2 * (x * v / w + w / (x * v))` unless `v₁ = w` (or `v₁ = x * v * w⁻¹ * x * v`, with `v₁ = w`
  the group-signature specialization used in Example 1 where `s'(1, 3) = id = s(2, 4)`). See
  `not_areCospectral_cor1CounterSig`, `not_areCospectral_cor1CounterSigZMod3`, and `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_1601_02354

/-! ### 1. Theorem 2, Lemma 2, and Lemma 3 -/

section GeneralMainResults

/-- **Simple-graph lift eigenvalue decomposition**: for a finite simple graph `G` on a linearly
ordered vertex set `V`, a signature `s : G.OrderedEdge → Gr` into a finite group `Gr`, and any
common eigenbasis `b : Module.Basis ι ℂ (Gr → ℂ)` of `{P_{s e} | e : G.OrderedEdge}`, the spectrum
multiset of `G(s)` (embedded into `ℂ`) is the multiset union of the eigenvalue multisets of the
fiber matrices `A_x` (`x ∈ b`), where `A_x(i, j) = λ_x(P_{s(i, j)})` for `i < j` adjacent,
`λ_x(P_{s(j, i)})⁻¹` for `i > j` adjacent, and `0` otherwise (`0` on the diagonal and non-edges). -/
theorem spectrumMultiset_groupLift_eq_fiber_sum {V Gr ι : Type*} [LinearOrder V] [Fintype V]
    [Group Gr] [Fintype Gr] [DecidableEq Gr] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : G.OrderedEdge → Gr)
    (b : Module.Basis ι ℂ (Gr → ℂ))
    (heig : ∀ (k : ι) (e : G.OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (s e) *ᵥ b k = μ • b k) :
    (G.groupLift s).spectrumMultiset.map Complex.ofReal =
      ∑ k : ι, (G.groupLiftFiberMatrix s (fun g ↦
        Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k))).charpoly.roots :=
  SimpleGraph.spectrumMultiset_groupLift_eq_sum G s b heig

/-- Explicit `k`-cyclic specialization of Theorem 2: for `Gr = Multiplicative (ZMod k)` (`k > 0`),
using the character eigenbasis `Matrix.rightRegCharBasis` expresses the spectrum multiset of `G(s)`
as the multiset union over all characters `ψ` of `ZMod k`. -/
theorem spectrumMultiset_cyclicLift_eq_sum {V : Type*} [LinearOrder V] [Fintype V]
    (k : ℕ) [NeZero k] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : G.OrderedEdge → Multiplicative (ZMod k)) :
    (G.groupLift s).spectrumMultiset.map Complex.ofReal =
      ∑ ψ : AddChar (Additive (Multiplicative (ZMod k))) ℂ,
        (G.groupLiftFiberMatrix s (fun g ↦ ψ (Additive.ofMul g))).charpoly.roots := by
  let Gr := Multiplicative (ZMod k)
  let b := Matrix.rightRegCharBasis Gr
  have heig : ∀ (ψ : AddChar (Additive Gr) ℂ) (e : G.OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (s e) *ᵥ b ψ = μ • b ψ := fun ψ e ↦
    ⟨ψ (Additive.ofMul (s e)), by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Gr ψ (s e)⟩
  rw [spectrumMultiset_groupLift_eq_fiber_sum G s b heig]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  have hfun : (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b ψ)) =
      fun g ↦ ψ (Additive.ofMul g) := by
    ext g
    exact Matrix.rayleighEigval_eq_of_mulVec (b.ne_zero ψ) (by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Gr ψ g)
  rw [hfun]

/-- **Eigenvalues of permutation matrices are roots of unity**: for any finite group `Gr`, any
`g ∈ Gr`, and any field `K`, every eigenvalue `μ` of `P_g` satisfies `μ ^ |Gr| = 1`. -/
theorem eigenvalue_permMatrix_pow_card_eq_one {Gr K : Type*} [Group Gr] [Fintype Gr]
    [DecidableEq Gr] [Field K] (g : Gr) {μ : K} {v : Gr → K} (hv : v ≠ 0)
    (heig : Matrix.rightRegPermMatrix Gr K g *ᵥ v = μ • v) :
    μ ^ Fintype.card Gr = 1 :=
  Matrix.eigenvalue_rightRegPermMatrix_pow_card_eq_one Gr g hv heig

/-- **Cospectrality of symmetric constant lifts**: if `G` and `H` are cospectral finite simple
graphs and `g ∈ Gr` has a symmetric permutation matrix `P_g`, then the constant lifts `G_g` and
`H_g` are cospectral. -/
theorem areCospectral_constGroupLift_of_isSymm {V W Gr : Type*} [LinearOrder V] [Fintype V]
    [LinearOrder W] [Fintype W] [Group Gr] [Fintype Gr] [DecidableEq Gr]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G.AreCospectral H) (g : Gr) (hsym : (Matrix.rightRegPermMatrix Gr ℝ g).IsSymm) :
    (G.constGroupLift g).AreCospectral (H.constGroupLift g) :=
  hGH.constGroupLift g hsym

end GeneralMainResults

/-! ### 2. Six-Vertex Cospectral Base Graphs `G` and `H` -/

/-- Adjacency relation of the `6`-vertex graph `G` (`0`-indexed `Fin 6` corresponding to
`{1, …, 6}` in `A(G)_x`, lines 267–274): `(0,1), (1,2), (1,3), (2,3), (2,4), (3,4), (4,5)`. -/
abbrev baseGAdj (i j : Fin 6) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
  (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)

/-- The `6`-vertex base graph `G` of Section 3.1 (`A(G)_x`, lines 267–274): a diamond on
`{1, 2, 3, 4}` (`0`-indexed) with pendant leaves `0` attached to `1` and `5` attached to `4`. -/
def baseG : SimpleGraph (Fin 6) where
  Adj := baseGAdj
  symm := ⟨fun a b h ↦ by revert h; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨fun a h ↦ by revert h; fin_cases a <;> decide⟩

/-- Decidable adjacency instance for `baseG`. -/
instance instDecidableRelBaseGAdj : DecidableRel baseG.Adj := fun i j ↦
  inferInstanceAs (Decidable (baseGAdj i j))

/-- Adjacency relation of the `6`-vertex graph `H` (`0`-indexed `Fin 6` corresponding to
`{1, …, 6}` in `A(H)_x`, lines 274–281): `(0,1), (0,2), (1,2), (2,3), (2,4), (2,5), (4,5)`. -/
abbrev baseHAdj (i j : Fin 6) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
  (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)

/-- The `6`-vertex base graph `H` of Section 3.1 (`A(H)_x`, lines 274–281): two triangles
`{0, 1, 2}` and `{2, 4, 5}` sharing vertex `2`, together with a pendant leaf `3` at vertex `2`. -/
def baseH : SimpleGraph (Fin 6) where
  Adj := baseHAdj
  symm := ⟨fun a b h ↦ by revert h; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨fun a h ↦ by revert h; fin_cases a <;> decide⟩

/-- Decidable adjacency instance for `baseH`. -/
instance instDecidableRelBaseHAdj : DecidableRel baseH.Adj := fun i j ↦
  inferInstanceAs (Decidable (baseHAdj i j))

/-! ### 3. Explicit `6 × 6` Determinant and Fiber Characteristic Polynomials -/

private def sub4Idx : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2

private def sub5Idx : Fin 5 → Fin 4 → Fin 5
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 4 | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3

private def sub6Idx : Fin 6 → Fin 5 → Fin 6
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 5
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 5
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 4 | 2, 4 => 5
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4 | 3, 4 => 5
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 5
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 2 | 5, 3 => 3 | 5, 4 => 4

private lemma det_fin_four_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = M 0 0 * (M.submatrix (sub4Idx 0) (sub4Idx 0)).det -
      M 0 1 * (M.submatrix (sub4Idx 0) (sub4Idx 1)).det +
      M 0 2 * (M.submatrix (sub4Idx 0) (sub4Idx 2)).det -
      M 0 3 * (M.submatrix (sub4Idx 0) (sub4Idx 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs : (Fin.succ : Fin 3 → Fin 4) = sub4Idx 0 ∧ Fin.succAbove 0 = sub4Idx 0 ∧
      Fin.succAbove 1 = sub4Idx 1 ∧ Fin.succAbove 2 = sub4Idx 2 ∧ Fin.succAbove 3 = sub4Idx 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)
  rcases hs with ⟨hr, h0, h1, h2, h3⟩; simp [hr, h0, h1, h2, h3]; ring

private lemma det_fin_five_expand {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det = M 0 0 * (M.submatrix (sub5Idx 0) (sub5Idx 0)).det -
      M 0 1 * (M.submatrix (sub5Idx 0) (sub5Idx 1)).det +
      M 0 2 * (M.submatrix (sub5Idx 0) (sub5Idx 2)).det -
      M 0 3 * (M.submatrix (sub5Idx 0) (sub5Idx 3)).det +
      M 0 4 * (M.submatrix (sub5Idx 0) (sub5Idx 4)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hs : (Fin.succ : Fin 4 → Fin 5) = sub5Idx 0 ∧ Fin.succAbove 0 = sub5Idx 0 ∧
      Fin.succAbove 1 = sub5Idx 1 ∧ Fin.succAbove 2 = sub5Idx 2 ∧ Fin.succAbove 3 = sub5Idx 3 ∧
      Fin.succAbove 4 = sub5Idx 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)
  rcases hs with ⟨hr, h0, h1, h2, h3, h4⟩; simp [hr, h0, h1, h2, h3, h4]; ring

private lemma det_fin_six_expand {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) :
    M.det = M 0 0 * (M.submatrix (sub6Idx 0) (sub6Idx 0)).det -
      M 0 1 * (M.submatrix (sub6Idx 0) (sub6Idx 1)).det +
      M 0 2 * (M.submatrix (sub6Idx 0) (sub6Idx 2)).det -
      M 0 3 * (M.submatrix (sub6Idx 0) (sub6Idx 3)).det +
      M 0 4 * (M.submatrix (sub6Idx 0) (sub6Idx 4)).det -
      M 0 5 * (M.submatrix (sub6Idx 0) (sub6Idx 5)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  have hs : (Fin.succ : Fin 5 → Fin 6) = sub6Idx 0 ∧ Fin.succAbove 0 = sub6Idx 0 ∧
      Fin.succAbove 1 = sub6Idx 1 ∧ Fin.succAbove 2 = sub6Idx 2 ∧ Fin.succAbove 3 = sub6Idx 3 ∧
      Fin.succAbove 4 = sub6Idx 4 ∧ Fin.succAbove 5 = sub6Idx 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)
  rcases hs with ⟨hr, h0, h1, h2, h3, h4, h5⟩; simp [hr, h0, h1, h2, h3, h4, h5]; ring

/-- The parameterized `6 × 6` fiber matrix `A(G)_x` from `liftcospec.tex`, lines 267–274, over a
field `K`. -/
def fiberMatrixG {K : Type*} [DivisionRing K] (u v w x y z r : K) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun
    | 0, 1 => u | 1, 0 => u⁻¹
    | 1, 2 => v | 2, 1 => v⁻¹
    | 1, 3 => w | 3, 1 => w⁻¹
    | 2, 3 => x | 3, 2 => x⁻¹
    | 2, 4 => y | 4, 2 => y⁻¹
    | 3, 4 => z | 4, 3 => z⁻¹
    | 4, 5 => r | 5, 4 => r⁻¹
    | _, _ => 0

/-- The parameterized `6 × 6` fiber matrix `A(H)_x` from `liftcospec.tex`, lines 274–281, over a
field `K`. -/
def fiberMatrixH {K : Type*} [DivisionRing K] (u₁ v₁ w₁ x₁ y₁ z₁ r₁ : K) :
    Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun
    | 0, 1 => u₁ | 1, 0 => u₁⁻¹
    | 0, 2 => v₁ | 2, 0 => v₁⁻¹
    | 1, 2 => w₁ | 2, 1 => w₁⁻¹
    | 2, 3 => x₁ | 3, 2 => x₁⁻¹
    | 2, 4 => y₁ | 4, 2 => y₁⁻¹
    | 2, 5 => z₁ | 5, 2 => z₁⁻¹
    | 4, 5 => r₁ | 5, 4 => r₁⁻¹
    | _, _ => 0

private def charMatrixGFun {R : Type*} [Ring R] (t u u' v v' w w' x x' y y' z z' r r' : R) :
    Fin 6 → Fin 6 → R
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => t
  | 0, 1 => -u | 1, 0 => -u'
  | 1, 2 => -v | 2, 1 => -v'
  | 1, 3 => -w | 3, 1 => -w'
  | 2, 3 => -x | 3, 2 => -x'
  | 2, 4 => -y | 4, 2 => -y'
  | 3, 4 => -z | 4, 3 => -z'
  | 4, 5 => -r | 5, 4 => -r'
  | _, _ => 0

private def charMatrixHFun {R : Type*} [Ring R]
    (t u₁ u₁' v₁ v₁' w₁ w₁' x₁ x₁' y₁ y₁' z₁ z₁' r₁ r₁' : R) : Fin 6 → Fin 6 → R
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => t
  | 0, 1 => -u₁ | 1, 0 => -u₁'
  | 0, 2 => -v₁ | 2, 0 => -v₁'
  | 1, 2 => -w₁ | 2, 1 => -w₁'
  | 2, 3 => -x₁ | 3, 2 => -x₁'
  | 2, 4 => -y₁ | 4, 2 => -y₁'
  | 2, 5 => -z₁ | 5, 2 => -z₁'
  | 4, 5 => -r₁ | 5, 4 => -r₁'
  | _, _ => 0

private lemma det_charMatrixGFun {R : Type*} [CommRing R]
    (t u u' v v' w w' x x' y y' z z' r r' : R)
    (hu : u * u' = 1) (hv : v * v' = 1) (hw : w * w' = 1) (hx : x * x' = 1)
    (hy : y * y' = 1) (hz : z * z' = 1) (hr : r * r' = 1) :
    (Matrix.of (charMatrixGFun t u u' v v' w w' x x' y y' z z' r r')).det =
      t ^ 6 - 7 * t ^ 4 - (x * v * w' + w * x' * v' + x * z * y' + y * x' * z') * t ^ 3 +
      (9 - (w * z * v' * y' + v * y * w' * z')) * t ^ 2 +
      (x * v * w' + w * x' * v' + x * z * y' + y * x' * z') * t - 1 := by
  rw [det_fin_six_expand]
  repeat rw [det_fin_five_expand]
  repeat rw [det_fin_four_expand]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_three, sub6Idx, sub5Idx,
    sub4Idx, charMatrixGFun]
  calc _
      = t ^ 6 - ((u * u') + (v * v') + (w * w') + (x * x') + (y * y') + (z * z') + (r * r')) *
            t ^ 4 -
          (x * v * w' + w * x' * v' + x * z * y' + y * x' * z') * t ^ 3 +
          ((r * r') * ((u * u') + (v * v') + (w * w') + (x * x')) +
            (u * u') * ((x * x') + (y * y') + (z * z')) +
            (v * v') * (z * z') + (w * w') * (y * y') -
            (w * z * v' * y' + v * y * w' * z')) * t ^ 2 +
          ((r * r') * (x * v * w' + w * x' * v') +
            (u * u') * (x * z * y' + y * x' * z')) * t -
          (r * r') * (u * u') * (x * x') := by ring
    _ = _ := by rw [hu, hv, hw, hx, hy, hz, hr]; ring

/-- Exact characteristic polynomial of the `6 × 6` fiber matrix `A(G)_x` over any field `K` when
all `7` edge weights are nonzero:
`χ(A(G)_x, X) = X^6 - 7 X^4 - (xv/w + w/(xv) + xz/y + y/(xz)) X^3`
`+ (9 - (wz/(vy) + vy/(wz))) X^2 + (xv/w + w/(xv) + xz/y + y/(xz)) X - 1`. -/
theorem fiberMatrixG_charpoly {K : Type*} [Field K] {u v w x y z r : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hr : r ≠ 0) :
    (fiberMatrixG u v w x y z r).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 -
      Polynomial.C (x * v / w + w / (x * v) + x * z / y + y / (x * z)) * Polynomial.X ^ 3 +
      Polynomial.C (9 - (w * z / (v * y) + v * y / (w * z))) * Polynomial.X ^ 2 +
      Polynomial.C (x * v / w + w / (x * v) + x * z / y + y / (x * z)) * Polynomial.X - 1 := by
  have hmat : (fiberMatrixG u v w x y z r).charmatrix =
      Matrix.of (charMatrixGFun Polynomial.X
        (Polynomial.C u) (Polynomial.C u⁻¹) (Polynomial.C v) (Polynomial.C v⁻¹)
        (Polynomial.C w) (Polynomial.C w⁻¹) (Polynomial.C x) (Polynomial.C x⁻¹)
        (Polynomial.C y) (Polynomial.C y⁻¹) (Polynomial.C z) (Polynomial.C z⁻¹)
        (Polynomial.C r) (Polynomial.C r⁻¹)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fiberMatrixG, charMatrixGFun]
  have hunit : ∀ {a : K}, a ≠ 0 → Polynomial.C a * Polynomial.C a⁻¹ = 1 := fun ha ↦ by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1]
  rw [Matrix.charpoly, hmat, det_charMatrixGFun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hunit hu) (hunit hv) (hunit hw) (hunit hx) (hunit hy) (hunit hz) (hunit hr)]
  simp only [← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_sub,
    ← Polynomial.C_ofNat, ← Polynomial.C_1]
  have hc1 : x * v * w⁻¹ + w * x⁻¹ * v⁻¹ + x * z * y⁻¹ + y * x⁻¹ * z⁻¹ =
      x * v / w + w / (x * v) + x * z / y + y / (x * z) := by field_simp
  have hc2 : 9 - (w * z * v⁻¹ * y⁻¹ + v * y * w⁻¹ * z⁻¹) =
      9 - (w * z / (v * y) + v * y / (w * z)) := by field_simp
  rw [hc1, hc2]

private lemma det_charMatrixHFun {R : Type*} [CommRing R]
    (t u₁ u₁' v₁ v₁' w₁ w₁' x₁ x₁' y₁ y₁' z₁ z₁' r₁ r₁' : R)
    (hu : u₁ * u₁' = 1) (hv : v₁ * v₁' = 1) (hw : w₁ * w₁' = 1) (hx : x₁ * x₁' = 1)
    (hy : y₁ * y₁' = 1) (hz : z₁ * z₁' = 1) (hr : r₁ * r₁' = 1) :
    (Matrix.of (charMatrixHFun t u₁ u₁' v₁ v₁' w₁ w₁' x₁ x₁' y₁ y₁' z₁ z₁' r₁ r₁')).det =
      t ^ 6 - 7 * t ^ 4 -
      (y₁ * r₁ * z₁' + z₁ * y₁' * r₁' + u₁ * w₁ * v₁' + v₁ * u₁' * w₁') * t ^ 3 +
      7 * t ^ 2 +
      (y₁ * r₁ * z₁' + z₁ * y₁' * r₁' + u₁ * w₁ * v₁' + v₁ * u₁' * w₁') * t - 1 := by
  rw [det_fin_six_expand]
  repeat rw [det_fin_five_expand]
  repeat rw [det_fin_four_expand]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_three, sub6Idx, sub5Idx,
    sub4Idx, charMatrixHFun]
  calc _
      = t ^ 6 - ((u₁ * u₁') + (v₁ * v₁') + (w₁ * w₁') + (x₁ * x₁') + (y₁ * y₁') +
            (z₁ * z₁') + (r₁ * r₁')) * t ^ 4 -
          (y₁ * r₁ * z₁' + z₁ * y₁' * r₁' + u₁ * w₁ * v₁' + v₁ * u₁' * w₁') * t ^ 3 +
          ((r₁ * r₁') * ((u₁ * u₁') + (v₁ * v₁') + (w₁ * w₁') + (x₁ * x₁')) +
            (u₁ * u₁') * ((x₁ * x₁') + (y₁ * y₁') + (z₁ * z₁'))) * t ^ 2 +
          ((r₁ * r₁') * (u₁ * w₁ * v₁' + v₁ * u₁' * w₁') +
            (u₁ * u₁') * (y₁ * r₁ * z₁' + z₁ * y₁' * r₁')) * t -
          (r₁ * r₁') * (u₁ * u₁') * (x₁ * x₁') := by ring
    _ = _ := by rw [hu, hv, hw, hx, hy, hz, hr]; ring

/-- Exact characteristic polynomial of the `6 × 6` fiber matrix `A(H)_x` over any field `K` when
all `7` edge weights are nonzero:
`χ(A(H)_x, X) = X^6 - 7 X^4 - (y₁r₁/z₁ + z₁/(y₁r₁) + u₁w₁/v₁ + v₁/(u₁w₁)) X^3`
`+ 7 X^2 + (y₁r₁/z₁ + z₁/(y₁r₁) + u₁w₁/v₁ + v₁/(u₁w₁)) X - 1`. -/
theorem fiberMatrixH_charpoly {K : Type*} [Field K] {u₁ v₁ w₁ x₁ y₁ z₁ r₁ : K}
    (hu : u₁ ≠ 0) (hv : v₁ ≠ 0) (hw : w₁ ≠ 0) (hx : x₁ ≠ 0) (hy : y₁ ≠ 0) (hz : z₁ ≠ 0)
    (hr : r₁ ≠ 0) :
    (fiberMatrixH u₁ v₁ w₁ x₁ y₁ z₁ r₁).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 -
      Polynomial.C (y₁ * r₁ / z₁ + z₁ / (y₁ * r₁) + u₁ * w₁ / v₁ + v₁ / (u₁ * w₁)) *
        Polynomial.X ^ 3 +
      7 * Polynomial.X ^ 2 +
      Polynomial.C (y₁ * r₁ / z₁ + z₁ / (y₁ * r₁) + u₁ * w₁ / v₁ + v₁ / (u₁ * w₁)) *
        Polynomial.X - 1 := by
  have hmat : (fiberMatrixH u₁ v₁ w₁ x₁ y₁ z₁ r₁).charmatrix =
      Matrix.of (charMatrixHFun Polynomial.X
        (Polynomial.C u₁) (Polynomial.C u₁⁻¹) (Polynomial.C v₁) (Polynomial.C v₁⁻¹)
        (Polynomial.C w₁) (Polynomial.C w₁⁻¹) (Polynomial.C x₁) (Polynomial.C x₁⁻¹)
        (Polynomial.C y₁) (Polynomial.C y₁⁻¹) (Polynomial.C z₁) (Polynomial.C z₁⁻¹)
        (Polynomial.C r₁) (Polynomial.C r₁⁻¹)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fiberMatrixH, charMatrixHFun]
  have hunit : ∀ {a : K}, a ≠ 0 → Polynomial.C a * Polynomial.C a⁻¹ = 1 := fun ha ↦ by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1]
  rw [Matrix.charpoly, hmat, det_charMatrixHFun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hunit hu) (hunit hv) (hunit hw) (hunit hx) (hunit hy) (hunit hz) (hunit hr)]
  simp only [← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_ofNat, ← Polynomial.C_1]
  have hc1 : y₁ * r₁ * z₁⁻¹ + z₁ * y₁⁻¹ * r₁⁻¹ + u₁ * w₁ * v₁⁻¹ + v₁ * u₁⁻¹ * w₁⁻¹ =
      y₁ * r₁ / z₁ + z₁ / (y₁ * r₁) + u₁ * w₁ / v₁ + v₁ / (u₁ * w₁) := by field_simp
  rw [hc1]

/-! ### 4. Cospectrality and Non-Isomorphism of `baseG` and `baseH` -/

private def baseGAdjBool : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2
  | 2, 4 | 4, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 4 => true
  | _, _ => false

private lemma baseG_adj_iff_bool (i j : Fin 6) : baseG.Adj i j ↔ baseGAdjBool i j = true := by
  fin_cases i <;> fin_cases j <;> decide

private def baseHAdjBool : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2
  | 2, 4 | 4, 2 | 2, 5 | 5, 2 | 4, 5 | 5, 4 => true
  | _, _ => false

private lemma baseH_adj_iff_bool (i j : Fin 6) : baseH.Adj i j ↔ baseHAdjBool i j = true := by
  fin_cases i <;> fin_cases j <;> decide

/-- Characteristic polynomial of `baseG` over `ℝ`. -/
theorem charpoly_adjMatrix_baseG :
    (baseG.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 +
      7 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1 := by
  have hA : baseG.adjMatrix ℝ = fiberMatrixG 1 1 1 1 1 1 1 := by
    ext i j
    simp only [SimpleGraph.adjMatrix_apply, baseG_adj_iff_bool, fiberMatrixG, Matrix.of_apply,
      inv_one]
    fin_cases i <;> fin_cases j <;> rfl
  rw [hA, fiberMatrixG_charpoly one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    one_ne_zero one_ne_zero one_ne_zero]
  norm_num
  simp only [Polynomial.C_ofNat]

/-- Characteristic polynomial of `baseH` over `ℝ`. -/
theorem charpoly_adjMatrix_baseH :
    (baseH.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 +
      7 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1 := by
  have hA : baseH.adjMatrix ℝ = fiberMatrixH 1 1 1 1 1 1 1 := by
    ext i j
    simp only [SimpleGraph.adjMatrix_apply, baseH_adj_iff_bool, fiberMatrixH, Matrix.of_apply,
      inv_one]
    fin_cases i <;> fin_cases j <;> rfl
  rw [hA, fiberMatrixH_charpoly one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    one_ne_zero one_ne_zero one_ne_zero]
  norm_num
  simp only [Polynomial.C_ofNat]

/-- The `6`-vertex graphs `baseG` and `baseH` are cospectral. -/
theorem baseG_areCospectral_baseH : baseG.AreCospectral baseH := by
  rw [SimpleGraph.areCospectral_def, charpoly_adjMatrix_baseG, charpoly_adjMatrix_baseH]

/-- `baseG` and `baseH` are non-isomorphic: vertex `2` in `baseH` has `5` neighbors, whereas
every vertex in `baseG` has at most `3` neighbors. -/
theorem isEmpty_iso_baseG_baseH : IsEmpty (baseG ≃g baseH) := by
  refine ⟨fun φ ↦ ?_⟩
  have hdegH : baseH.degree 2 = 5 := by decide
  have hdegG : ∀ u : Fin 6, baseG.degree u ≤ 3 := fun u ↦ by fin_cases u <;> decide
  have heq : baseG.degree (φ.symm 2) = baseH.degree 2 := φ.symm.degree_eq 2
  have hle := hdegG (φ.symm 2)
  omega

/-! ### 5. Ordered-Edge Accessors and Theorem 3 -/

/-- Canonical ordered edges of `baseG` corresponding to `(u, v, w, x, y, z, r)`. -/
def baseGEdge01 : baseG.OrderedEdge := ⟨(0, 1), by decide, by decide⟩
/-- Ordered edge `(1, 2)` of `baseG` (`v`). -/
def baseGEdge12 : baseG.OrderedEdge := ⟨(1, 2), by decide, by decide⟩
/-- Ordered edge `(1, 3)` of `baseG` (`w`). -/
def baseGEdge13 : baseG.OrderedEdge := ⟨(1, 3), by decide, by decide⟩
/-- Ordered edge `(2, 3)` of `baseG` (`x`). -/
def baseGEdge23 : baseG.OrderedEdge := ⟨(2, 3), by decide, by decide⟩
/-- Ordered edge `(2, 4)` of `baseG` (`y`). -/
def baseGEdge24 : baseG.OrderedEdge := ⟨(2, 4), by decide, by decide⟩
/-- Ordered edge `(3, 4)` of `baseG` (`z`). -/
def baseGEdge34 : baseG.OrderedEdge := ⟨(3, 4), by decide, by decide⟩
/-- Ordered edge `(4, 5)` of `baseG` (`r`). -/
def baseGEdge45 : baseG.OrderedEdge := ⟨(4, 5), by decide, by decide⟩

/-- Canonical ordered edges of `baseH` corresponding to `(u₁, v₁, w₁, x₁, y₁, z₁, r₁)`. -/
def baseHEdge01 : baseH.OrderedEdge := ⟨(0, 1), by decide, by decide⟩
/-- Ordered edge `(0, 2)` of `baseH` (`v₁`). -/
def baseHEdge02 : baseH.OrderedEdge := ⟨(0, 2), by decide, by decide⟩
/-- Ordered edge `(1, 2)` of `baseH` (`w₁`). -/
def baseHEdge12 : baseH.OrderedEdge := ⟨(1, 2), by decide, by decide⟩
/-- Ordered edge `(2, 3)` of `baseH` (`x₁`). -/
def baseHEdge23 : baseH.OrderedEdge := ⟨(2, 3), by decide, by decide⟩
/-- Ordered edge `(2, 4)` of `baseH` (`y₁`). -/
def baseHEdge24 : baseH.OrderedEdge := ⟨(2, 4), by decide, by decide⟩
/-- Ordered edge `(2, 5)` of `baseH` (`z₁`). -/
def baseHEdge25 : baseH.OrderedEdge := ⟨(2, 5), by decide, by decide⟩
/-- Ordered edge `(4, 5)` of `baseH` (`r₁`). -/
def baseHEdge45 : baseH.OrderedEdge := ⟨(4, 5), by decide, by decide⟩

/-- Identification of `baseG.groupLiftFiberMatrix s μ` with `fiberMatrixG`. -/
theorem baseG_groupLiftFiberMatrix_eq {Gr : Type*} (s : baseG.OrderedEdge → Gr) (μ : Gr → ℂ) :
    baseG.groupLiftFiberMatrix s μ =
      fiberMatrixG (μ (s baseGEdge01)) (μ (s baseGEdge12)) (μ (s baseGEdge13))
        (μ (s baseGEdge23)) (μ (s baseGEdge24)) (μ (s baseGEdge34)) (μ (s baseGEdge45)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [SimpleGraph.groupLiftFiberMatrix_apply_lt _ _ _ (by decide) (by decide)]; rfl)
    | (rw [SimpleGraph.groupLiftFiberMatrix_apply_gt _ _ _ (by decide) (by decide)]; rfl)
    | (rw [SimpleGraph.groupLiftFiberMatrix_apply_of_not_adj _ _ _ (by decide)]; rfl)

/-- Identification of `baseH.groupLiftFiberMatrix s' μ` with `fiberMatrixH`. -/
theorem baseH_groupLiftFiberMatrix_eq {Gr : Type*} (s' : baseH.OrderedEdge → Gr) (μ : Gr → ℂ) :
    baseH.groupLiftFiberMatrix s' μ =
      fiberMatrixH (μ (s' baseHEdge01)) (μ (s' baseHEdge02)) (μ (s' baseHEdge12))
        (μ (s' baseHEdge23)) (μ (s' baseHEdge24)) (μ (s' baseHEdge25)) (μ (s' baseHEdge45)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [SimpleGraph.groupLiftFiberMatrix_apply_lt _ _ _ (by decide) (by decide)]; rfl)
    | (rw [SimpleGraph.groupLiftFiberMatrix_apply_gt _ _ _ (by decide) (by decide)]; rfl)
    | (rw [SimpleGraph.groupLiftFiberMatrix_apply_of_not_adj _ _ _ (by decide)]; rfl)

/-- Equivalence `(w * z) / (v * y) + (v * y) / (w * z) = 2 ↔ w / v = y / z` used in the proof of
Theorem 3 (`liftcospec.tex`, Equation (1), lines 312–319). -/
theorem inv_sum_eq_two_iff_div_eq {K : Type*} [Field K] {v w y z : K}
    (hv : v ≠ 0) (hw : w ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w * z / (v * y) + v * y / (w * z) = 2 ↔ w / v = y / z := by
  have hvy : v * y ≠ 0 := mul_ne_zero hv hy
  have hwz : w * z ≠ 0 := mul_ne_zero hw hz
  constructor
  · intro h
    have hsq : (w * z - v * y) ^ 2 = 0 := by
      have hmul : (w * z / (v * y) + v * y / (w * z) - 2) * (v * y * (w * z)) = 0 := by
        rw [h, sub_self, zero_mul]
      have hexp : (w * z / (v * y) + v * y / (w * z) - 2) * (v * y * (w * z)) =
          (w * z - v * y) ^ 2 := by
        field_simp [hvy, hwz]; ring
      rwa [hexp] at hmul
    have heq : w * z = v * y := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [div_eq_div_iff hv hz, heq, mul_comm]
  · intro h
    have heq : w * z = v * y := by
      linear_combination (div_eq_div_iff hv hz).mp h
    rw [heq, div_self hvy]
    norm_num

private lemma addChar_ne_zero {Gr : Type*} [CommGroup Gr] [Finite Gr]
    (ψ : AddChar (Additive Gr) ℂ) (g : Gr) :
    ψ (Additive.ofMul g) ≠ 0 := by
  cases nonempty_fintype Gr
  intro hz
  have hpow : (ψ (Additive.ofMul g)) ^ Fintype.card Gr = 1 := by
    rw [← ψ.map_nsmul_eq_pow]
    have hcard : Fintype.card Gr • Additive.ofMul g = 0 := by
      change Additive.ofMul (g ^ Fintype.card Gr) = 0
      rw [pow_card_eq_one]; rfl
    rw [hcard, ψ.map_zero_eq_one]
  have hpos : 0 < Fintype.card Gr := Fintype.card_pos
  rw [hz, zero_pow hpos.ne'] at hpow
  exact zero_ne_one hpow

/-- **Cospectrality of `k`-Abelian lifts of `baseG` and `baseH` (Theorem 3)**:
let `Gr` be a finite abelian group and `s : baseG.OrderedEdge → Gr`,
`s' : baseH.OrderedEdge → Gr` be signatures on `baseG` and `baseH`. If for every character `ψ` of
`Gr` (equivalently every common eigenvector in `Matrix.rightRegCharBasis Gr`), writing
`(u, v, w, x, y, z, r)` and `(u₁, v₁, w₁, x₁, y₁, z₁, r₁)` for the edge eigenvalues under `ψ`:
1. `w / v = y / z`, and
2. `2 * (x * v / w + w / (x * v)) = y₁ * r₁ / z₁ + z₁ / (y₁ * r₁) + u₁ * w₁ / v₁ + v₁ / (u₁ * w₁)`,
then the lifts `baseG.groupLift s` and `baseH.groupLift s'` are cospectral. -/
theorem baseG_baseH_groupLift_areCospectral {Gr : Type*} [CommGroup Gr] [Fintype Gr]
    [DecidableEq Gr] (s : baseG.OrderedEdge → Gr) (s' : baseH.OrderedEdge → Gr)
    (h1 : ∀ ψ : AddChar (Additive Gr) ℂ,
      ψ (Additive.ofMul (s baseGEdge13)) / ψ (Additive.ofMul (s baseGEdge12)) =
      ψ (Additive.ofMul (s baseGEdge24)) / ψ (Additive.ofMul (s baseGEdge34)))
    (h2 : ∀ ψ : AddChar (Additive Gr) ℂ,
      2 * (ψ (Additive.ofMul (s baseGEdge23)) * ψ (Additive.ofMul (s baseGEdge12)) /
            ψ (Additive.ofMul (s baseGEdge13)) +
          ψ (Additive.ofMul (s baseGEdge13)) /
            (ψ (Additive.ofMul (s baseGEdge23)) * ψ (Additive.ofMul (s baseGEdge12)))) =
      ψ (Additive.ofMul (s' baseHEdge24)) * ψ (Additive.ofMul (s' baseHEdge45)) /
        ψ (Additive.ofMul (s' baseHEdge25)) +
      ψ (Additive.ofMul (s' baseHEdge25)) /
        (ψ (Additive.ofMul (s' baseHEdge24)) * ψ (Additive.ofMul (s' baseHEdge45))) +
      ψ (Additive.ofMul (s' baseHEdge01)) * ψ (Additive.ofMul (s' baseHEdge12)) /
        ψ (Additive.ofMul (s' baseHEdge02)) +
      ψ (Additive.ofMul (s' baseHEdge02)) /
        (ψ (Additive.ofMul (s' baseHEdge01)) * ψ (Additive.ofMul (s' baseHEdge12)))) :
    (baseG.groupLift s).AreCospectral (baseH.groupLift s') := by
  let b := Matrix.rightRegCharBasis Gr
  have heigG : ∀ (ψ : AddChar (Additive Gr) ℂ) (e : baseG.OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (s e) *ᵥ b ψ = μ • b ψ := fun ψ e ↦
    ⟨ψ (Additive.ofMul (s e)), by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Gr ψ (s e)⟩
  have heigH : ∀ (ψ : AddChar (Additive Gr) ℂ) (e : baseH.OrderedEdge),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (s' e) *ᵥ b ψ = μ • b ψ := fun ψ e ↦
    ⟨ψ (Additive.ofMul (s' e)), by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Gr ψ (s' e)⟩
  refine SimpleGraph.groupLift_areCospectral_of_fiberCharpoly_eq s s' b b heigG heigH
    (Equiv.refl _) fun ψ ↦ ?_
  have hfun : (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b ψ)) =
      fun g ↦ ψ (Additive.ofMul g) := by
    ext g
    exact Matrix.rayleighEigval_eq_of_mulVec (b.ne_zero ψ) (by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Gr ψ g)
  dsimp only [Equiv.refl_apply]
  rw [hfun, baseG_groupLiftFiberMatrix_eq, baseH_groupLiftFiberMatrix_eq]
  set u := ψ (Additive.ofMul (s baseGEdge01))
  set v := ψ (Additive.ofMul (s baseGEdge12))
  set w := ψ (Additive.ofMul (s baseGEdge13))
  set x := ψ (Additive.ofMul (s baseGEdge23))
  set y := ψ (Additive.ofMul (s baseGEdge24))
  set z := ψ (Additive.ofMul (s baseGEdge34))
  set r := ψ (Additive.ofMul (s baseGEdge45))
  set u₁ := ψ (Additive.ofMul (s' baseHEdge01))
  set v₁ := ψ (Additive.ofMul (s' baseHEdge02))
  set w₁ := ψ (Additive.ofMul (s' baseHEdge12))
  set x₁ := ψ (Additive.ofMul (s' baseHEdge23))
  set y₁ := ψ (Additive.ofMul (s' baseHEdge24))
  set z₁ := ψ (Additive.ofMul (s' baseHEdge25))
  set r₁ := ψ (Additive.ofMul (s' baseHEdge45))
  have hv0 : v ≠ 0 := addChar_ne_zero ψ _
  have hw0 : w ≠ 0 := addChar_ne_zero ψ _
  have hx0 : x ≠ 0 := addChar_ne_zero ψ _
  have hy0 : y ≠ 0 := addChar_ne_zero ψ _
  have hz0 : z ≠ 0 := addChar_ne_zero ψ _
  rw [fiberMatrixG_charpoly (addChar_ne_zero ψ _) hv0 hw0 hx0 hy0 hz0 (addChar_ne_zero ψ _),
    fiberMatrixH_charpoly (addChar_ne_zero ψ _) (addChar_ne_zero ψ _) (addChar_ne_zero ψ _)
      (addChar_ne_zero ψ _) (addChar_ne_zero ψ _) (addChar_ne_zero ψ _) (addChar_ne_zero ψ _)]
  have heq1 : w * z / (v * y) + v * y / (w * z) = 2 :=
    (inv_sum_eq_two_iff_div_eq hv0 hw0 hy0 hz0).mpr (h1 ψ)
  have hzv : z / y = v / w := by
    have hmul : w * z = y * v := (div_eq_div_iff hv0 hz0).mp (h1 ψ)
    rw [div_eq_div_iff hy0 hw0]
    linear_combination hmul
  have hyz : y / z = w / v := (h1 ψ).symm
  have hcoeff3 : x * v / w + w / (x * v) + x * z / y + y / (x * z) =
      y₁ * r₁ / z₁ + z₁ / (y₁ * r₁) + u₁ * w₁ / v₁ + v₁ / (u₁ * w₁) := by
    have hxz : x * z / y = x * v / w := by
      rw [mul_div_assoc, hzv, mul_div_assoc]
    have hyxz : y / (x * z) = w / (x * v) := by
      calc y / (x * z) = x⁻¹ * (y / z) := by field_simp [hx0, hz0]
        _ = x⁻¹ * (w / v) := by rw [hyz]
        _ = w / (x * v) := by field_simp [hx0, hv0]
    calc x * v / w + w / (x * v) + x * z / y + y / (x * z)
        = 2 * (x * v / w + w / (x * v)) := by rw [hxz, hyxz]; ring
      _ = y₁ * r₁ / z₁ + z₁ / (y₁ * r₁) + u₁ * w₁ / v₁ + v₁ / (u₁ * w₁) := h2 ψ
  have h9 : (9 : ℂ) - 2 = 7 := by norm_num
  rw [heq1, hcoeff3]
  simp only [← Polynomial.C_ofNat]
  rw [h9]

/-! ### 6. Corollary 1: Repaired Constraints (`v₁ = w`) and Counterexamples -/

/-- **Repaired Corollary 1**: if `s : baseG.OrderedEdge → Gr` and `s' : baseH.OrderedEdge → Gr`
are `k`-Abelian signatures satisfying the eigenvalue identities `z = v * y / w`, `u₁ = x`,
`y₁ = x`, `w₁ = v`, `r₁ = v`, `z₁ = w`, **and** `v₁ = w` for every character `ψ` of `Gr` (in
particular, whenever the corresponding group elements coincide on those edges), then `baseG(s)` and
`baseH(s')` are cospectral. -/
theorem baseG_baseH_groupLift_areCospectral_of_constraints {Gr : Type*} [CommGroup Gr]
    [Fintype Gr] [DecidableEq Gr] (s : baseG.OrderedEdge → Gr) (s' : baseH.OrderedEdge → Gr)
    (hz : ∀ ψ : AddChar (Additive Gr) ℂ,
      ψ (Additive.ofMul (s baseGEdge34)) =
        ψ (Additive.ofMul (s baseGEdge12)) * ψ (Additive.ofMul (s baseGEdge24)) /
          ψ (Additive.ofMul (s baseGEdge13)))
    (hu₁ : ∀ ψ : AddChar (Additive Gr) ℂ,
      ψ (Additive.ofMul (s' baseHEdge01)) = ψ (Additive.ofMul (s baseGEdge23)))
    (hy₁ : ∀ ψ : AddChar (Additive Gr) ℂ,
      ψ (Additive.ofMul (s' baseHEdge24)) = ψ (Additive.ofMul (s baseGEdge23)))
    (hw₁ : ∀ ψ : AddChar (Additive Gr) ℂ,
      ψ (Additive.ofMul (s' baseHEdge12)) = ψ (Additive.ofMul (s baseGEdge12)))
    (hr₁ : ∀ ψ : AddChar (Additive Gr) ℂ,
      ψ (Additive.ofMul (s' baseHEdge45)) = ψ (Additive.ofMul (s baseGEdge12)))
    (hz₁ : ∀ ψ : AddChar (Additive Gr) ℂ,
      ψ (Additive.ofMul (s' baseHEdge25)) = ψ (Additive.ofMul (s baseGEdge13)))
    (hv₁ : ∀ ψ : AddChar (Additive Gr) ℂ,
      ψ (Additive.ofMul (s' baseHEdge02)) = ψ (Additive.ofMul (s baseGEdge13))) :
    (baseG.groupLift s).AreCospectral (baseH.groupLift s') := by
  refine baseG_baseH_groupLift_areCospectral s s' (fun ψ ↦ ?_) (fun ψ ↦ ?_)
  · have hv0 := addChar_ne_zero ψ (s baseGEdge12)
    have hw0 := addChar_ne_zero ψ (s baseGEdge13)
    have hy0 := addChar_ne_zero ψ (s baseGEdge24)
    rw [hz ψ]
    field_simp [hv0, hw0, hy0]
  · rw [hu₁ ψ, hy₁ ψ, hw₁ ψ, hr₁ ψ, hz₁ ψ, hv₁ ψ]
    ring

/-- Signature on `baseG` into `Multiplicative (ZMod k)` assigning the identity element `1` to
every ordered edge. -/
def cor1CounterSigG (k : ℕ) : baseG.OrderedEdge → Multiplicative (ZMod k) :=
  fun _ ↦ 1

/-- Signature on `baseH` into `Multiplicative (ZMod k)` assigning `Multiplicative.ofAdd 1` to
`(0, 2)` (`v₁`, corresponding to `(1, 3)` in `1`-indexed notation) and `1` to all other edges. -/
def cor1CounterSigH (k : ℕ) : baseH.OrderedEdge → Multiplicative (ZMod k) :=
  fun e ↦ if e = baseHEdge02 then Multiplicative.ofAdd (1 : ZMod k) else 1

private lemma charpoly_adjMatrix_map_ofReal {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] :
    (K.adjMatrix ℝ).charpoly.map Complex.ofRealHom = (K.adjMatrix ℂ).charpoly := by
  rw [← Matrix.charpoly_map]
  congr 1; ext a b; simp [SimpleGraph.adjMatrix_apply]

/-- **Counterexample to unguarded Corollary 1 over `Multiplicative (ZMod 2)`**: the signatures
`s = cor1CounterSigG 2` and `s' = cor1CounterSigH 2` satisfy every printed equation of Corollary 1
(`z = v * y / w`, `u₁ = y₁ = x`, `w₁ = r₁ = v`, `z₁ = w`) for all characters `ψ`, yet `baseG(s)`
and `baseH(s')` are **not** cospectral (`χ(A(baseG(s)))(2) = 2025 ≠ 945 = χ(A(baseH(s')))(2)`). -/
theorem not_areCospectral_cor1CounterSig :
    (let Gr := Multiplicative (ZMod 2)
     let s := cor1CounterSigG 2
     let s' := cor1CounterSigH 2
     (∀ ψ : AddChar (Additive Gr) ℂ,
        ψ (Additive.ofMul (s baseGEdge34)) =
          ψ (Additive.ofMul (s baseGEdge12)) * ψ (Additive.ofMul (s baseGEdge24)) /
            ψ (Additive.ofMul (s baseGEdge13)) ∧
        ψ (Additive.ofMul (s' baseHEdge01)) = ψ (Additive.ofMul (s baseGEdge23)) ∧
        ψ (Additive.ofMul (s' baseHEdge24)) = ψ (Additive.ofMul (s baseGEdge23)) ∧
        ψ (Additive.ofMul (s' baseHEdge12)) = ψ (Additive.ofMul (s baseGEdge12)) ∧
        ψ (Additive.ofMul (s' baseHEdge45)) = ψ (Additive.ofMul (s baseGEdge12)) ∧
        ψ (Additive.ofMul (s' baseHEdge25)) = ψ (Additive.ofMul (s baseGEdge13))) ∧
     ¬ (baseG.groupLift s).AreCospectral (baseH.groupLift s')) := by
  dsimp only
  refine ⟨fun ψ ↦ ?_, fun hcos ↦ ?_⟩
  · have h01 : cor1CounterSigH 2 baseHEdge01 = 1 := by decide
    have h24 : cor1CounterSigH 2 baseHEdge24 = 1 := by decide
    have h12 : cor1CounterSigH 2 baseHEdge12 = 1 := by decide
    have h45 : cor1CounterSigH 2 baseHEdge45 = 1 := by decide
    have h25 : cor1CounterSigH 2 baseHEdge25 = 1 := by decide
    simp [cor1CounterSigG, h01, h24, h12, h45, h25]
  · have hcharC :
        ((baseG.groupLift (cor1CounterSigG 2)).adjMatrix ℂ).charpoly =
        ((baseH.groupLift (cor1CounterSigH 2)).adjMatrix ℂ).charpoly := by
      rw [← charpoly_adjMatrix_map_ofReal (baseG.groupLift (cor1CounterSigG 2)),
        ← charpoly_adjMatrix_map_ofReal (baseH.groupLift (cor1CounterSigH 2)),
        (SimpleGraph.areCospectral_def _ _).mp hcos]
    let Z2 := Multiplicative (ZMod 2)
    let b := Matrix.rightRegCharBasis Z2
    let lam : AddChar (Additive Z2) ℂ → Z2 → ℂ :=
      fun ψ x ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Z2 ℂ x) (b ψ)
    have hlam : ∀ ψ x, lam ψ x = ψ (Additive.ofMul x) := fun ψ x ↦
      Matrix.rayleighEigval_eq_of_mulVec (b.ne_zero ψ) (by
        rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
        exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Z2 ψ x)
    have heigG : ∀ (ψ : AddChar (Additive Z2) ℂ) (e : baseG.OrderedEdge),
        ∃ μ : ℂ, Matrix.rightRegPermMatrix Z2 ℂ (cor1CounterSigG 2 e) *ᵥ b ψ = μ • b ψ :=
      fun ψ e ↦ ⟨ψ (Additive.ofMul (cor1CounterSigG 2 e)), by
        rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
        exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Z2 ψ _⟩
    have heigH : ∀ (ψ : AddChar (Additive Z2) ℂ) (e : baseH.OrderedEdge),
        ∃ μ : ℂ, Matrix.rightRegPermMatrix Z2 ℂ (cor1CounterSigH 2 e) *ᵥ b ψ = μ • b ψ :=
      fun ψ e ↦ ⟨ψ (Additive.ofMul (cor1CounterSigH 2 e)), by
        rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
        exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Z2 ψ _⟩
    have hprodG := SimpleGraph.charpoly_adjMatrix_groupLift_eq_prod baseG
      (cor1CounterSigG 2) b heigG
    have hprodH := SimpleGraph.charpoly_adjMatrix_groupLift_eq_prod baseH
      (cor1CounterSigH 2) b heigH
    have hinj : Function.Injective fun ψ : AddChar (Additive Z2) ℂ ↦
        ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) := fun ψ₁ ψ₂ h ↦ by
      ext x
      rcases (show x = 0 ∨ x = Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) by
        fin_cases x <;> [left; right] <;> rfl) with rfl | rfl
      · simp [AddChar.map_zero_eq_one]
      · exact h
    have hex_nontriv : ∃ ψ : AddChar (Additive Z2) ℂ,
        ψ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) ≠ 1 := by
      by_contra hnone; push Not at hnone
      have : Subsingleton (AddChar (Additive Z2) ℂ) :=
        ⟨fun ψ₁ ψ₂ ↦ hinj ((hnone ψ₁).trans (hnone ψ₂).symm)⟩
      have hle : Fintype.card (AddChar (Additive Z2) ℂ) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ Subsingleton.elim a b
      have h2 : Fintype.card (AddChar (Additive Z2) ℂ) = 2 := by
        rw [AddChar.card_eq, Fintype.card_additive, Fintype.card_multiplicative, ZMod.card]
      omega
    obtain ⟨ψ₁, hψ₁⟩ := hex_nontriv
    have hψ₁_eq : ψ₁ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) = -1 := by
      set w := ψ₁ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))
      have hw2 : w ^ 2 = 1 := by
        have hsum : Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) +
            Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) = 0 := by decide
        calc w ^ 2 = w * w := sq w
          _ = ψ₁ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) +
                Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) :=
              (ψ₁.map_add_eq_mul _ _).symm
          _ = 1 := by rw [hsum, ψ₁.map_zero_eq_one]
      exact (sq_eq_one_iff.mp hw2).resolve_left hψ₁
    have hne : (0 : AddChar (Additive Z2) ℂ) ≠ ψ₁ := fun h ↦ by
      have := congrArg (fun φ : AddChar (Additive Z2) ℂ ↦
        φ (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))) h
      simp [hψ₁_eq] at this; norm_num at this
    have huniv : (Finset.univ : Finset (AddChar (Additive Z2) ℂ)) = {0, ψ₁} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_pair hne, Finset.card_univ, AddChar.card_eq, Fintype.card_additive,
        Fintype.card_multiplicative, ZMod.card]
    have hevG : ∀ ψ : AddChar (Additive Z2) ℂ,
        (baseG.groupLiftFiberMatrix (cor1CounterSigG 2) (lam ψ)).charpoly.eval 2 = -45 :=
      fun ψ ↦ by
      have hfn : lam ψ = fun x ↦ ψ (Additive.ofMul x) := funext (hlam ψ)
      rw [hfn, baseG_groupLiftFiberMatrix_eq]
      simp only [cor1CounterSigG, ofMul_one, AddChar.map_zero_eq_one]
      rw [fiberMatrixG_charpoly one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
        one_ne_zero one_ne_zero]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      norm_num
    have hevH0 :
        (baseH.groupLiftFiberMatrix (cor1CounterSigH 2) (lam 0)).charpoly.eval 2 = -45 := by
      have hfn : lam 0 = fun x ↦ (0 : AddChar (Additive Z2) ℂ) (Additive.ofMul x) :=
        funext (hlam 0)
      rw [hfn, baseH_groupLiftFiberMatrix_eq]
      simp only [AddChar.zero_apply]
      rw [fiberMatrixH_charpoly one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
        one_ne_zero one_ne_zero]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      norm_num
    have hevH1 :
        (baseH.groupLiftFiberMatrix (cor1CounterSigH 2) (lam ψ₁)).charpoly.eval 2 = -21 := by
      have hfn : lam ψ₁ = fun x ↦ ψ₁ (Additive.ofMul x) := funext (hlam ψ₁)
      rw [hfn, baseH_groupLiftFiberMatrix_eq]
      have h01 : cor1CounterSigH 2 baseHEdge01 = 1 := by decide
      have h02 : cor1CounterSigH 2 baseHEdge02 = Multiplicative.ofAdd 1 := by decide
      have h12 : cor1CounterSigH 2 baseHEdge12 = 1 := by decide
      have h23 : cor1CounterSigH 2 baseHEdge23 = 1 := by decide
      have h24 : cor1CounterSigH 2 baseHEdge24 = 1 := by decide
      have h25 : cor1CounterSigH 2 baseHEdge25 = 1 := by decide
      have h45 : cor1CounterSigH 2 baseHEdge45 = 1 := by decide
      rw [h01, h02, h12, h23, h24, h25, h45]
      simp only [ofMul_one, AddChar.map_zero_eq_one, hψ₁_eq]
      rw [fiberMatrixH_charpoly one_ne_zero (by norm_num) one_ne_zero one_ne_zero one_ne_zero
        one_ne_zero one_ne_zero]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      norm_num
    have hev := congrArg (Polynomial.eval (2 : ℂ)) hcharC
    change Polynomial.eval 2 ((baseG.groupLift (cor1CounterSigG 2)).adjMatrix ℂ).charpoly =
      Polynomial.eval 2 ((baseH.groupLift (cor1CounterSigH 2)).adjMatrix ℂ).charpoly at hev
    rw [hprodG, hprodH, Polynomial.eval_prod, Polynomial.eval_prod] at hev
    change (∏ k, (baseG.groupLiftFiberMatrix (cor1CounterSigG 2) (lam k)).charpoly.eval 2) =
      ∏ k, (baseH.groupLiftFiberMatrix (cor1CounterSigH 2) (lam k)).charpoly.eval 2 at hev
    rw [huniv, Finset.prod_pair hne, Finset.prod_pair hne, hevG 0, hevG ψ₁, hevH0, hevH1] at hev
    norm_num at hev

/-- **Counterexample to unguarded Corollary 1 over `Multiplicative (ZMod 3)`** (`3`-Abelian lifts
matching the `k = 3` order of Example 1): `cor1CounterSigG 3` and `cor1CounterSigH 3` satisfy all
printed constraints of Corollary 1 for every character `ψ` of `ZMod 3`, yet `baseG(s)` and
`baseH(s')` are **not** cospectral (`χ(A(baseG(s)))(2) = -91125 ≠ -32805 = χ(A(baseH(s')))(2)`). -/
theorem not_areCospectral_cor1CounterSigZMod3 :
    (let Gr := Multiplicative (ZMod 3)
     let s := cor1CounterSigG 3
     let s' := cor1CounterSigH 3
     (∀ ψ : AddChar (Additive Gr) ℂ,
        ψ (Additive.ofMul (s baseGEdge34)) =
          ψ (Additive.ofMul (s baseGEdge12)) * ψ (Additive.ofMul (s baseGEdge24)) /
            ψ (Additive.ofMul (s baseGEdge13)) ∧
        ψ (Additive.ofMul (s' baseHEdge01)) = ψ (Additive.ofMul (s baseGEdge23)) ∧
        ψ (Additive.ofMul (s' baseHEdge24)) = ψ (Additive.ofMul (s baseGEdge23)) ∧
        ψ (Additive.ofMul (s' baseHEdge12)) = ψ (Additive.ofMul (s baseGEdge12)) ∧
        ψ (Additive.ofMul (s' baseHEdge45)) = ψ (Additive.ofMul (s baseGEdge12)) ∧
        ψ (Additive.ofMul (s' baseHEdge25)) = ψ (Additive.ofMul (s baseGEdge13))) ∧
     ¬ (baseG.groupLift s).AreCospectral (baseH.groupLift s')) := by
  dsimp only
  refine ⟨fun ψ ↦ ?_, fun hcos ↦ ?_⟩
  · have h01 : cor1CounterSigH 3 baseHEdge01 = 1 := by decide
    have h24 : cor1CounterSigH 3 baseHEdge24 = 1 := by decide
    have h12 : cor1CounterSigH 3 baseHEdge12 = 1 := by decide
    have h45 : cor1CounterSigH 3 baseHEdge45 = 1 := by decide
    have h25 : cor1CounterSigH 3 baseHEdge25 = 1 := by decide
    simp [cor1CounterSigG, h01, h24, h12, h45, h25]
  · have hcharC :
        ((baseG.groupLift (cor1CounterSigG 3)).adjMatrix ℂ).charpoly =
        ((baseH.groupLift (cor1CounterSigH 3)).adjMatrix ℂ).charpoly := by
      rw [← charpoly_adjMatrix_map_ofReal (baseG.groupLift (cor1CounterSigG 3)),
        ← charpoly_adjMatrix_map_ofReal (baseH.groupLift (cor1CounterSigH 3)),
        (SimpleGraph.areCospectral_def _ _).mp hcos]
    let Z3 := Multiplicative (ZMod 3)
    let g1 : Z3 := Multiplicative.ofAdd (1 : ZMod 3)
    let b := Matrix.rightRegCharBasis Z3
    let lam : AddChar (Additive Z3) ℂ → Z3 → ℂ :=
      fun ψ x ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Z3 ℂ x) (b ψ)
    have hlam : ∀ ψ x, lam ψ x = ψ (Additive.ofMul x) := fun ψ x ↦
      Matrix.rayleighEigval_eq_of_mulVec (b.ne_zero ψ) (by
        rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
        exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Z3 ψ x)
    have heigG : ∀ (ψ : AddChar (Additive Z3) ℂ) (e : baseG.OrderedEdge),
        ∃ μ : ℂ, Matrix.rightRegPermMatrix Z3 ℂ (cor1CounterSigG 3 e) *ᵥ b ψ = μ • b ψ :=
      fun ψ e ↦ ⟨ψ (Additive.ofMul (cor1CounterSigG 3 e)), by
        rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
        exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Z3 ψ _⟩
    have heigH : ∀ (ψ : AddChar (Additive Z3) ℂ) (e : baseH.OrderedEdge),
        ∃ μ : ℂ, Matrix.rightRegPermMatrix Z3 ℂ (cor1CounterSigH 3 e) *ᵥ b ψ = μ • b ψ :=
      fun ψ e ↦ ⟨ψ (Additive.ofMul (cor1CounterSigH 3 e)), by
        rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
        exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Z3 ψ _⟩
    have hprodG := SimpleGraph.charpoly_adjMatrix_groupLift_eq_prod baseG
      (cor1CounterSigG 3) b heigG
    have hprodH := SimpleGraph.charpoly_adjMatrix_groupLift_eq_prod baseH
      (cor1CounterSigH 3) b heigH
    have hinj : Function.Injective fun ψ : AddChar (Additive Z3) ℂ ↦
        ψ (Additive.ofMul g1) := fun ψ₁ ψ₂ h ↦ by
      ext x
      rcases (show x = 0 ∨ x = Additive.ofMul g1 ∨ x = Additive.ofMul g1 + Additive.ofMul g1 by
        fin_cases x <;> [left; right; right] <;> first | rfl | (left; rfl) | (right; rfl)) with
        rfl | rfl | rfl
      · simp [AddChar.map_zero_eq_one]
      · exact h
      · simp [AddChar.map_add_eq_mul, h]
    have hex_nontriv : ∃ ψ : AddChar (Additive Z3) ℂ, ψ (Additive.ofMul g1) ≠ 1 := by
      by_contra hnone; push Not at hnone
      have : Subsingleton (AddChar (Additive Z3) ℂ) :=
        ⟨fun ψ₁ ψ₂ ↦ hinj ((hnone ψ₁).trans (hnone ψ₂).symm)⟩
      have hle : Fintype.card (AddChar (Additive Z3) ℂ) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ Subsingleton.elim a b
      have h3 : Fintype.card (AddChar (Additive Z3) ℂ) = 3 := by
        rw [AddChar.card_eq, Fintype.card_additive, Fintype.card_multiplicative, ZMod.card]
      omega
    obtain ⟨ψ₁, hψ₁⟩ := hex_nontriv
    have hcube : ∀ ψ : AddChar (Additive Z3) ℂ, (ψ (Additive.ofMul g1)) ^ 3 = 1 := fun ψ ↦ by
      have hsum3 : Additive.ofMul g1 + Additive.ofMul g1 + Additive.ofMul g1 = 0 := by decide
      calc (ψ (Additive.ofMul g1)) ^ 3
          = ψ (Additive.ofMul g1 + Additive.ofMul g1 + Additive.ofMul g1) := by
              rw [ψ.map_add_eq_mul, ψ.map_add_eq_mul]; ring
        _ = 1 := by rw [hsum3, ψ.map_zero_eq_one]
    set w := ψ₁ (Additive.ofMul g1)
    have hw0 : w ≠ 0 := addChar_ne_zero ψ₁ g1
    have hsum_w : w ^ 2 + w + 1 = 0 := by
      have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
        calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
          _ = 0 := by rw [hcube ψ₁, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hψ₁)
    have hne01 : (0 : AddChar (Additive Z3) ℂ) ≠ ψ₁ := fun h ↦ by
      have := congrArg (fun φ : AddChar (Additive Z3) ℂ ↦ φ (Additive.ofMul g1)) h
      simp at this; exact hψ₁ this.symm
    have hne02 : (0 : AddChar (Additive Z3) ℂ) ≠ ψ₁ + ψ₁ := fun h ↦ by
      have := congrArg (fun φ : AddChar (Additive Z3) ℂ ↦ φ (Additive.ofMul g1)) h
      simp only [AddChar.zero_apply, AddChar.add_apply] at this
      have hw1 : w = 1 := by
        calc w = w * (w * w) := by rw [← this, mul_one]
          _ = w ^ 3 := by ring
          _ = 1 := hcube ψ₁
      exact hψ₁ hw1
    have hne12 : ψ₁ ≠ ψ₁ + ψ₁ := fun h ↦ by
      have := congrArg (fun φ : AddChar (Additive Z3) ℂ ↦ φ (Additive.ofMul g1)) h
      simp only [AddChar.add_apply] at this
      exact hψ₁ (mul_left_cancel₀ hw0 (this.symm.trans (mul_one w).symm))
    have huniv : (Finset.univ : Finset (AddChar (Additive Z3) ℂ)) = {0, ψ₁, ψ₁ + ψ₁} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
        Finset.card_pair hne12, Finset.card_univ, AddChar.card_eq, Fintype.card_additive,
        Fintype.card_multiplicative, ZMod.card]
    have hevG : ∀ ψ : AddChar (Additive Z3) ℂ,
        (baseG.groupLiftFiberMatrix (cor1CounterSigG 3) (lam ψ)).charpoly.eval 2 = -45 :=
      fun ψ ↦ by
      have hfn : lam ψ = fun x ↦ ψ (Additive.ofMul x) := funext (hlam ψ)
      rw [hfn, baseG_groupLiftFiberMatrix_eq]
      simp only [cor1CounterSigG, ofMul_one, AddChar.map_zero_eq_one]
      rw [fiberMatrixG_charpoly one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
        one_ne_zero one_ne_zero]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      norm_num
    have hevH : ∀ (ψ : AddChar (Additive Z3) ℂ),
        ψ (Additive.ofMul g1) ^ 2 + ψ (Additive.ofMul g1) + 1 = 0 →
        (baseH.groupLiftFiberMatrix (cor1CounterSigH 3) (lam ψ)).charpoly.eval 2 = -27 := by
      intro ψ hquad
      have hfn : lam ψ = fun x ↦ ψ (Additive.ofMul x) := funext (hlam ψ)
      rw [hfn, baseH_groupLiftFiberMatrix_eq]
      have h01 : cor1CounterSigH 3 baseHEdge01 = 1 := by decide
      have h02 : cor1CounterSigH 3 baseHEdge02 = g1 := by decide
      have h12 : cor1CounterSigH 3 baseHEdge12 = 1 := by decide
      have h23 : cor1CounterSigH 3 baseHEdge23 = 1 := by decide
      have h24 : cor1CounterSigH 3 baseHEdge24 = 1 := by decide
      have h25 : cor1CounterSigH 3 baseHEdge25 = 1 := by decide
      have h45 : cor1CounterSigH 3 baseHEdge45 = 1 := by decide
      rw [h01, h02, h12, h23, h24, h25, h45]
      set z := ψ (Additive.ofMul g1)
      have hz0 : z ≠ 0 := addChar_ne_zero ψ g1
      simp only [ofMul_one, AddChar.map_zero_eq_one]
      rw [fiberMatrixH_charpoly one_ne_zero hz0 one_ne_zero one_ne_zero one_ne_zero
        one_ne_zero one_ne_zero]
      have hcoeff : 1 * 1 / 1 + 1 / (1 * 1) + 1 * 1 / z + z / (1 * 1) = 1 := by
        field_simp [hz0]; linear_combination hquad
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      rw [hcoeff]; norm_num
    have hevH0 :
        (baseH.groupLiftFiberMatrix (cor1CounterSigH 3) (lam 0)).charpoly.eval 2 = -45 := by
      have hfn : lam 0 = fun x ↦ (0 : AddChar (Additive Z3) ℂ) (Additive.ofMul x) :=
        funext (hlam 0)
      rw [hfn, baseH_groupLiftFiberMatrix_eq]
      simp only [AddChar.zero_apply]
      rw [fiberMatrixH_charpoly one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
        one_ne_zero one_ne_zero]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      norm_num
    have hquad2 : ((ψ₁ + ψ₁) (Additive.ofMul g1)) ^ 2 + (ψ₁ + ψ₁) (Additive.ofMul g1) + 1 = 0 := by
      simp only [AddChar.add_apply]
      change (w * w) ^ 2 + w * w + 1 = 0
      linear_combination hsum_w + w * (sub_eq_zero.mpr (hcube ψ₁))
    have hev := congrArg (Polynomial.eval (2 : ℂ)) hcharC
    change Polynomial.eval 2 ((baseG.groupLift (cor1CounterSigG 3)).adjMatrix ℂ).charpoly =
      Polynomial.eval 2 ((baseH.groupLift (cor1CounterSigH 3)).adjMatrix ℂ).charpoly at hev
    rw [hprodG, hprodH, Polynomial.eval_prod, Polynomial.eval_prod] at hev
    change (∏ k, (baseG.groupLiftFiberMatrix (cor1CounterSigG 3) (lam k)).charpoly.eval 2) =
      ∏ k, (baseH.groupLiftFiberMatrix (cor1CounterSigH 3) (lam k)).charpoly.eval 2 at hev
    rw [huniv, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12,
      Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12,
      hevG 0, hevG ψ₁, hevG (ψ₁ + ψ₁), hevH0, hevH ψ₁ hsum_w, hevH (ψ₁ + ψ₁) hquad2] at hev
    norm_num at hev

end Papers.arxiv_1601_02354
