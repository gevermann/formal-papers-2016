module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Ramezani, "Cospectral lifts of graphs",
   arXiv:1601.02354 (v1), https://arxiv.org/abs/1601.02354v1. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1601_02354.MainResult

/-!
# Example 1: Cospectral Non-Isomorphic `18`-Vertex `3`-Lifts of `baseG` and `baseH`

This module formalizes Example 1 (Section 3.1, lines 328–363) of F. Ramezani,
*Cospectral lifts of graphs* (`arXiv:1601.02354v1`):

1. **Concrete permutations and signatures (`ex1SigG`, `ex1SigH`)**:
   - The permutations `perm123`, `perm132`, and `perm12` in `Equiv.Perm (Fin 3)` (`0`-indexed
     `{0, 1, 2}` for `{1, 2, 3}`).
   - `not_commute_perm12_perm123`: in `ex1SigG`, the pendant edge `(4, 5)` (`(5, 6)` in `1`-indexed
     notation) is assigned the transposition `perm12 = (1, 2)`, which does not commute with
     `perm123 = (1, 2, 3)` in `S₃`, so the literal image of `ex1SigG` generates a non-abelian
     group.
2. **Reduction to `ZMod 3`-Abelian lifts and intended-domain non-vacuity**:
   - `ex1AbelianSigG` and `ex1AbelianSigH`: genuine `Multiplicative (ZMod 3)` signatures matching
     all cyclic `3`-cycles of `ex1SigG` and `ex1SigH` (replacing `s(4, 5) = (1, 2)` on the pendant
     edge of `baseG` with the identity).
   - `ex1LiftGIsoAbelian : ex1LiftG ≃g baseG.groupLift ex1AbelianSigG` and
     `ex1LiftHIsoAbelian : ex1LiftH ≃g baseH.groupLift ex1AbelianSigH`: explicit graph
     isomorphisms identifying the `S₃`-lifts with `ZMod 3`-Abelian lifts.
   - `ex1AbelianLift_areCospectral`: `baseG.groupLift ex1AbelianSigG` and
     `baseH.groupLift ex1AbelianSigH` satisfy all `7` constraints of repaired Corollary 1
     (`baseG_baseH_groupLift_areCospectral_of_constraints`) — providing a concrete non-degenerate
     `18`-vertex intended-domain witness for both Theorem 3 and repaired Corollary 1 — and are
     therefore cospectral.
   - `ex1LiftG_areCospectral_ex1LiftH` and `isEmpty_iso_ex1LiftG_ex1LiftH`: the `18`-vertex lifts
     `ex1LiftG` and `ex1LiftH` are cospectral and non-isomorphic (maximum degree `3` vs `5`).
3. **Printed `18 × 18` adjacency matrices (`printedMatrixG`, `printedMatrixH`)**:
   - `adjMatrix_ex1LiftG_reindex_eq_printedMatrixG`: under the standard lexicographic vertex
     ordering `(u, a) ↦ 3 * u + a`, the adjacency matrix of `ex1LiftG` equals the printed `18 × 18`
     matrix `A(G(s))` on lines 336–353 entry-for-entry.
   - `adjMatrix_ex1LiftH_reindex_eq_printedMatrixH`: the printed `18 × 18` matrix `A(H(s'))` on
     lines 353–362 equals a vertex-relabeled copy of `ex1LiftH.adjMatrix ℝ` (swapping rows `14`/`16`
     and `15`/`17` across fibers `4` and `5`).
   - `charpoly_printedMatrixG_eq_printedMatrixH`: the two printed `18 × 18` matrices have identical
     characteristic polynomials over `ℝ`.

## Main declarations

- `Papers.arxiv_1601_02354.perm123`, `Papers.arxiv_1601_02354.perm132`,
  `Papers.arxiv_1601_02354.perm12`, `Papers.arxiv_1601_02354.not_commute_perm12_perm123`
- `Papers.arxiv_1601_02354.ex1SigG`, `Papers.arxiv_1601_02354.ex1SigH`,
  `Papers.arxiv_1601_02354.ex1LiftG`, `Papers.arxiv_1601_02354.ex1LiftH`
- `Papers.arxiv_1601_02354.ex1AbelianSigG`, `Papers.arxiv_1601_02354.ex1AbelianSigH`,
  `Papers.arxiv_1601_02354.ex1LiftGIsoAbelian`, `Papers.arxiv_1601_02354.ex1LiftHIsoAbelian`
- `Papers.arxiv_1601_02354.ex1AbelianLift_areCospectral`,
  `Papers.arxiv_1601_02354.ex1LiftG_areCospectral_ex1LiftH`,
  `Papers.arxiv_1601_02354.isEmpty_iso_ex1LiftG_ex1LiftH`
- `Papers.arxiv_1601_02354.printedMatrixG`, `Papers.arxiv_1601_02354.printedMatrixH`,
  `Papers.arxiv_1601_02354.adjMatrix_ex1LiftG_reindex_eq_printedMatrixG`,
  `Papers.arxiv_1601_02354.adjMatrix_ex1LiftH_reindex_eq_printedMatrixH`,
  `Papers.arxiv_1601_02354.charpoly_printedMatrixG_eq_printedMatrixH`

## Source correspondence

Corresponds to `liftcospec.tex`, Section 3.1, Example 1 (lines 328–363, `arXiv:1601.02354v1`).

## Formalization notes

- In Example 1 (`liftcospec.tex`, line 332, `arXiv:1601.02354v1`), `s(5, 6) = (1, 2)` is a
  transposition in `S₃` that does not commute with `s(4, 5) = (1, 2, 3)`
  (`not_commute_perm12_perm123`), so `s` is not literally a `3`-Abelian signature; however, since
  `(5, 6)` is a pendant edge of `G`, `G(s)` is isomorphic to the `ZMod 3`-Abelian lift replacing
  `s(5, 6)` by `id` (`ex1LiftGIsoAbelian`), and `G(s)` and `H(s')` remain cospectral
  (`ex1LiftG_areCospectral_ex1LiftH`), as do the printed `18 × 18` matrices
  (`charpoly_printedMatrixG_eq_printedMatrixH`, after accounting for the non-standard vertex
  ordering of `A(H(s'))`). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_1601_02354

/-! ### 1. Permutations in `Perm (Fin 3)` and Example 1 `S₃`-Signatures -/

/-- The `3`-cycle `(0, 1, 2)` (`(1, 2, 3)` in `1`-indexed notation) in `Equiv.Perm (Fin 3)`. -/
def perm123 : Equiv.Perm (Fin 3) where
  toFun := fun | 0 => 1 | 1 => 2 | 2 => 0
  invFun := fun | 0 => 2 | 1 => 0 | 2 => 1
  left_inv := fun a ↦ by fin_cases a <;> rfl
  right_inv := fun a ↦ by fin_cases a <;> rfl

/-- The inverse `3`-cycle `(0, 2, 1)` (`(1, 3, 2)` in `1`-indexed notation) in
`Equiv.Perm (Fin 3)`. -/
def perm132 : Equiv.Perm (Fin 3) where
  toFun := fun | 0 => 2 | 1 => 0 | 2 => 1
  invFun := fun | 0 => 1 | 1 => 2 | 2 => 0
  left_inv := fun a ↦ by fin_cases a <;> rfl
  right_inv := fun a ↦ by fin_cases a <;> rfl

/-- The transposition `(0, 1)` (`(1, 2)` in `1`-indexed notation) in `Equiv.Perm (Fin 3)`. -/
def perm12 : Equiv.Perm (Fin 3) where
  toFun := fun | 0 => 1 | 1 => 0 | 2 => 2
  invFun := fun | 0 => 1 | 1 => 0 | 2 => 2
  left_inv := fun a ↦ by fin_cases a <;> rfl
  right_inv := fun a ↦ by fin_cases a <;> rfl

/-- The transposition `perm12 = (1, 2)` assigned to `s(5, 6)` in Example 1 does not commute with
the `3`-cycle `perm123 = (1, 2, 3)` assigned to `s(4, 5)`. -/
theorem not_commute_perm12_perm123 : ¬ Commute perm12 perm123 := by
  intro h
  have h0 : (perm12 * perm123) 0 = (perm123 * perm12) 0 := congrArg (fun σ ↦ σ 0) h.eq
  revert h0; decide

/-- The permutation signature `s : baseG.OrderedEdge → Equiv.Perm (Fin 3)` of Example 1
(`liftcospec.tex`, line 332):
`s(1,2) = (1,2,3)`, `s(2,3) = (1,3,2)`, `s(2,4) = id`, `s(3,4) = (1,3,2)`,
`s(3,5) = (1,3,2)`, `s(4,5) = (1,2,3)`, `s(5,6) = (1,2)`. -/
def ex1SigG (e : baseG.OrderedEdge) : Equiv.Perm (Fin 3) :=
  if e = baseGEdge01 then perm123
  else if e = baseGEdge12 then perm132
  else if e = baseGEdge13 then 1
  else if e = baseGEdge23 then perm132
  else if e = baseGEdge24 then perm132
  else if e = baseGEdge34 then perm123
  else perm12

/-- The permutation signature `s' : baseH.OrderedEdge → Equiv.Perm (Fin 3)` of Example 1
(`liftcospec.tex`, line 333):
`s'(1,2) = (1,3,2)`, `s'(1,3) = id`, `s'(2,3) = (1,3,2)`, `s'(3,4) = id`,
`s'(3,5) = (1,3,2)`, `s'(3,6) = id`, `s'(5,6) = (1,3,2)`. -/
def ex1SigH (e : baseH.OrderedEdge) : Equiv.Perm (Fin 3) :=
  if e = baseHEdge01 then perm132
  else if e = baseHEdge02 then 1
  else if e = baseHEdge12 then perm132
  else if e = baseHEdge23 then 1
  else if e = baseHEdge24 then perm132
  else if e = baseHEdge25 then 1
  else perm132

/-- The `18`-vertex lift `G(s)` of `baseG` in Example 1. -/
abbrev ex1LiftG : SimpleGraph (Fin 6 × Fin 3) :=
  baseG.permLift ex1SigG

/-- The `18`-vertex lift `H(s')` of `baseH` in Example 1. -/
abbrev ex1LiftH : SimpleGraph (Fin 6 × Fin 3) :=
  baseH.permLift ex1SigH

/-! ### 2. Isomorphism to `ZMod 3`-Abelian Lifts and Cospectrality -/

/-- Abelian `Multiplicative (ZMod 3)` signature on `baseG` obtained from `ex1SigG` by identifying
`perm123` with `+1`, `perm132` with `+2`, and replacing the pendant-edge transposition `s(4, 5)` by
the identity `0`. -/
def ex1AbelianSigG (e : baseG.OrderedEdge) : Multiplicative (ZMod 3) :=
  if e = baseGEdge01 then Multiplicative.ofAdd 1
  else if e = baseGEdge12 then Multiplicative.ofAdd 2
  else if e = baseGEdge13 then Multiplicative.ofAdd 0
  else if e = baseGEdge23 then Multiplicative.ofAdd 2
  else if e = baseGEdge24 then Multiplicative.ofAdd 2
  else if e = baseGEdge34 then Multiplicative.ofAdd 1
  else Multiplicative.ofAdd 0

/-- Abelian `Multiplicative (ZMod 3)` signature on `baseH` matching `ex1SigH` under
`perm132 ↔ +2` and `1 ↔ 0`. -/
def ex1AbelianSigH (e : baseH.OrderedEdge) : Multiplicative (ZMod 3) :=
  if e = baseHEdge01 then Multiplicative.ofAdd 2
  else if e = baseHEdge02 then Multiplicative.ofAdd 0
  else if e = baseHEdge12 then Multiplicative.ofAdd 2
  else if e = baseHEdge23 then Multiplicative.ofAdd 0
  else if e = baseHEdge24 then Multiplicative.ofAdd 2
  else if e = baseHEdge25 then Multiplicative.ofAdd 0
  else Multiplicative.ofAdd 2

/-- Canonical bijection between `Fin 3` and `Multiplicative (ZMod 3)`. -/
def fin3EquivMulZMod3 : Fin 3 ≃ Multiplicative (ZMod 3) where
  toFun := fun | 0 => Multiplicative.ofAdd 0 | 1 => Multiplicative.ofAdd 1
               | 2 => Multiplicative.ofAdd 2
  invFun := fun a ↦ match Multiplicative.toAdd a with | 0 => 0 | 1 => 1 | 2 => 2
  left_inv := fun a ↦ by fin_cases a <;> rfl
  right_inv := fun a ↦ by fin_cases a <;> rfl

/-- Explicit graph isomorphism `ex1LiftG ≃g baseG.groupLift ex1AbelianSigG` untwisting the pendant
edge `(4, 5)` by applying `perm12` on fiber `u = 5`. -/
def ex1LiftGIsoAbelian : ex1LiftG ≃g baseG.groupLift ex1AbelianSigG where
  toEquiv :=
    { toFun := fun (u, a) ↦
        (u, fin3EquivMulZMod3 (if u = 5 then perm12 a else a))
      invFun := fun (u, b) ↦
        (u, if u = 5 then perm12 (fin3EquivMulZMod3.symm b) else fin3EquivMulZMod3.symm b)
      left_inv := fun ⟨u, a⟩ ↦ by fin_cases u <;> fin_cases a <;> rfl
      right_inv := fun ⟨u, b⟩ ↦ by fin_cases u <;> fin_cases b <;> rfl }
  map_rel_iff' := by
    rintro ⟨u, a⟩ ⟨v, b⟩
    fin_cases u <;> fin_cases v
    all_goals
      fin_cases a <;> fin_cases b <;>
        simp only [Equiv.coe_fn_mk] <;> decide

/-- Explicit graph isomorphism `ex1LiftH ≃g baseH.groupLift ex1AbelianSigH` induced directly by
the canonical fiber identification `Fin 3 ≃ Multiplicative (ZMod 3)`. -/
def ex1LiftHIsoAbelian : ex1LiftH ≃g baseH.groupLift ex1AbelianSigH where
  toEquiv :=
    { toFun := fun (u, a) ↦ (u, fin3EquivMulZMod3 a)
      invFun := fun (u, b) ↦ (u, fin3EquivMulZMod3.symm b)
      left_inv := fun ⟨u, a⟩ ↦ by fin_cases u <;> fin_cases a <;> rfl
      right_inv := fun ⟨u, b⟩ ↦ by fin_cases u <;> fin_cases b <;> rfl }
  map_rel_iff' := by
    rintro ⟨u, a⟩ ⟨v, b⟩
    fin_cases u <;> fin_cases v
    all_goals
      fin_cases a <;> fin_cases b <;>
        simp only [Equiv.coe_fn_mk] <;> decide

/-- **Non-vacuity and cospectrality of the `ZMod 3`-Abelian lifts in Example 1**:
`ex1AbelianSigG` and `ex1AbelianSigH` jointly satisfy all `7` constraints of repaired Corollary 1
(`baseG_baseH_groupLift_areCospectral_of_constraints`) and Theorem 3
(`baseG_baseH_groupLift_areCospectral`), yielding cospectral `18`-vertex lifts. -/
theorem ex1AbelianLift_areCospectral :
    (baseG.groupLift ex1AbelianSigG).AreCospectral (baseH.groupLift ex1AbelianSigH) := by
  refine baseG_baseH_groupLift_areCospectral_of_constraints ex1AbelianSigG ex1AbelianSigH
    (fun ψ ↦ ?_) (fun ψ ↦ ?_) (fun ψ ↦ ?_) (fun ψ ↦ ?_) (fun ψ ↦ ?_) (fun ψ ↦ ?_) (fun ψ ↦ ?_)
  · have h34 : ex1AbelianSigG baseGEdge34 = Multiplicative.ofAdd 1 := by decide
    have h12 : ex1AbelianSigG baseGEdge12 = Multiplicative.ofAdd 2 := by decide
    have h24 : ex1AbelianSigG baseGEdge24 = Multiplicative.ofAdd 2 := by decide
    have h13 : ex1AbelianSigG baseGEdge13 = 1 := by decide
    have hmul : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 2 =
        Multiplicative.ofAdd 1 := by decide
    rw [h34, h12, h24, h13, ofMul_one, ψ.map_zero_eq_one, div_one, ← ψ.map_add_eq_mul,
      ← ofMul_mul, hmul]
  · congr 2
  · congr 2
  · congr 2
  · congr 2
  · congr 2
  · congr 2

private lemma areCospectral_of_iso {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] {K : SimpleGraph U} {L : SimpleGraph W} [DecidableRel K.Adj]
    [DecidableRel L.Adj] (φ : K ≃g L) : K.AreCospectral L := by
  rw [SimpleGraph.areCospectral_def]
  have hre : (K.adjMatrix ℝ).reindex φ.toEquiv φ.toEquiv = L.adjMatrix ℝ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      ← φ.symm.map_rel_iff]
    rfl
  rw [← hre, Matrix.charpoly_reindex]

/-- The `18`-vertex lifts `ex1LiftG` and `ex1LiftH` of Example 1 are cospectral. -/
theorem ex1LiftG_areCospectral_ex1LiftH : ex1LiftG.AreCospectral ex1LiftH :=
  (areCospectral_of_iso ex1LiftGIsoAbelian).trans
    (ex1AbelianLift_areCospectral.trans (areCospectral_of_iso ex1LiftHIsoAbelian.symm))

/-- The `18`-vertex cospectral lifts `ex1LiftG` and `ex1LiftH` are non-isomorphic: vertex `(2, 0)`
in `ex1LiftH` has degree `5`, whereas every vertex in `ex1LiftG` has degree at most `3`. -/
theorem isEmpty_iso_ex1LiftG_ex1LiftH : IsEmpty (ex1LiftG ≃g ex1LiftH) := by
  refine ⟨fun φ ↦ ?_⟩
  have hdegH : ex1LiftH.degree (2, 0) = 5 := by decide
  have hdegG : ∀ x : Fin 6 × Fin 3, ex1LiftG.degree x ≤ 3 := by
    rintro ⟨u, a⟩
    fin_cases u <;> fin_cases a <;> decide
  have heq : ex1LiftG.degree (φ.symm (2, 0)) = ex1LiftH.degree (2, 0) :=
    φ.symm.degree_eq (2, 0)
  have hle := hdegG (φ.symm (2, 0))
  omega

/-! ### 3. Exact Verification of the Printed `18 × 18` Matrices `A(G(s))` and `A(H(s'))` -/

/-- Upper-triangular edge predicate of the printed `18 × 18` matrix `A(G(s))` in Example 1
(`liftcospec.tex`, lines 336–353). -/
def printedUpperAdjG : Fin 18 → Fin 18 → Bool
  | 0, 4 | 1, 5 | 2, 3
  | 3, 8 | 3, 9 | 4, 6 | 4, 10 | 5, 7 | 5, 11
  | 6, 11 | 6, 14 | 7, 9 | 7, 12 | 8, 10 | 8, 13
  | 9, 13 | 10, 14 | 11, 12
  | 12, 16 | 13, 15 | 14, 17 => true
  | _, _ => false

/-- The printed `18 × 18` matrix `A(G(s))` in Example 1 (`liftcospec.tex`, lines 336–353). -/
def printedMatrixG : Matrix (Fin 18) (Fin 18) ℝ :=
  Matrix.of fun i j ↦ if printedUpperAdjG i j || printedUpperAdjG j i then 1 else 0

/-- Upper-triangular edge predicate of the printed `18 × 18` matrix `A(H(s'))` in Example 1
(`liftcospec.tex`, lines 353–362). -/
def printedUpperAdjH : Fin 18 → Fin 18 → Bool
  | 0, 5 | 0, 8 | 1, 3 | 1, 6 | 2, 4 | 2, 7
  | 3, 7 | 4, 8 | 5, 6
  | 6, 11 | 6, 16 | 6, 17 | 7, 10 | 7, 13 | 7, 14 | 8, 9 | 8, 12 | 8, 15
  | 12, 17 | 13, 15 | 14, 16 => true
  | _, _ => false

/-- The printed `18 × 18` matrix `A(H(s'))` in Example 1 (`liftcospec.tex`, lines 353–362). -/
def printedMatrixH : Matrix (Fin 18) (Fin 18) ℝ :=
  Matrix.of fun i j ↦ if printedUpperAdjH i j || printedUpperAdjH j i then 1 else 0

/-- Standard lexicographic vertex bijection `(u, a) ↦ 3 * u + a` between `Fin 6 × Fin 3` and
`Fin 18`. -/
def fin6ProdFin3Equiv : Fin 6 × Fin 3 ≃ Fin 18 where
  toFun := fun (u, a) ↦ ⟨3 * u.1 + a.1, by omega⟩
  invFun := fun k ↦ (⟨k.1 / 3, by omega⟩, ⟨k.1 % 3, by omega⟩)
  left_inv := fun ⟨u, a⟩ ↦ by fin_cases u <;> fin_cases a <;> rfl
  right_inv := fun k ↦ by fin_cases k <;> rfl

/-- Vertex relabeling permutation on `Fin 18` relating the standard lexicographic vertex ordering
of `ex1LiftH` to the row/column ordering of `printedMatrixH`. -/
def printedMatrixHPerm : Equiv.Perm (Fin 18) where
  toFun k := match k.1 with
    | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3
    | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 11 | 10 => 10 | 11 => 9
    | 12 => 13 | 13 => 12 | 14 => 16 | 15 => 17 | 16 => 14 | _ => 15
  invFun k := match k.1 with
    | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4
    | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 11 | 10 => 10 | 11 => 9
    | 12 => 13 | 13 => 12 | 14 => 16 | 15 => 17 | 16 => 14 | _ => 15
  left_inv := fun k ↦ by fin_cases k <;> rfl
  right_inv := fun k ↦ by fin_cases k <;> rfl

private lemma ex1LiftG_adj_iff_printed (i j : Fin 18) :
    ex1LiftG.Adj (fin6ProdFin3Equiv.symm i) (fin6ProdFin3Equiv.symm j) ↔
      (printedUpperAdjG i j || printedUpperAdjG j i) = true := by
  fin_cases i
  all_goals
    fin_cases j <;> decide

private lemma ex1LiftH_adj_iff_printed (i j : Fin 18) :
    ex1LiftH.Adj (fin6ProdFin3Equiv.symm (printedMatrixHPerm.symm i))
        (fin6ProdFin3Equiv.symm (printedMatrixHPerm.symm j)) ↔
      (printedUpperAdjH i j || printedUpperAdjH j i) = true := by
  fin_cases i
  all_goals
    fin_cases j <;> decide

/-- Under the standard lexicographic vertex bijection `fin6ProdFin3Equiv`, the adjacency matrix of
`ex1LiftG` equals the printed `18 × 18` matrix `printedMatrixG` (`liftcospec.tex`, lines 336–353)
entry-for-entry. -/
theorem adjMatrix_ex1LiftG_reindex_eq_printedMatrixG :
    (ex1LiftG.adjMatrix ℝ).reindex fin6ProdFin3Equiv fin6ProdFin3Equiv = printedMatrixG := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    printedMatrixG, Matrix.of_apply, ex1LiftG_adj_iff_printed]

/-- Under `fin6ProdFin3Equiv.trans printedMatrixHPerm`, the adjacency matrix of `ex1LiftH` equals
the printed `18 × 18` matrix `printedMatrixH` (`liftcospec.tex`, lines 353–362). -/
theorem adjMatrix_ex1LiftH_reindex_eq_printedMatrixH :
    (ex1LiftH.adjMatrix ℝ).reindex (fin6ProdFin3Equiv.trans printedMatrixHPerm)
      (fin6ProdFin3Equiv.trans printedMatrixHPerm) = printedMatrixH := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    SimpleGraph.adjMatrix_apply, printedMatrixH, Matrix.of_apply, ex1LiftH_adj_iff_printed]

/-- The printed `18 × 18` matrices `A(G(s))` and `A(H(s'))` in Example 1 have identical
characteristic polynomials over `ℝ`. -/
theorem charpoly_printedMatrixG_eq_printedMatrixH :
    printedMatrixG.charpoly = printedMatrixH.charpoly := by
  rw [← adjMatrix_ex1LiftG_reindex_eq_printedMatrixG,
    ← adjMatrix_ex1LiftH_reindex_eq_printedMatrixH,
    Matrix.charpoly_reindex, Matrix.charpoly_reindex,
    (SimpleGraph.areCospectral_def _ _).mp ex1LiftG_areCospectral_ex1LiftH]

end Papers.arxiv_1601_02354
