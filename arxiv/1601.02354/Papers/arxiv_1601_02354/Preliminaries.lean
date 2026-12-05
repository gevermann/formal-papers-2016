module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Ramezani, "Cospectral lifts of graphs",
   arXiv:1601.02354 (v1), https://arxiv.org/abs/1601.02354v1. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AbelianLift

/-!
# Preliminaries on Group Lifts, Permutation Matrices, and Multigraph Spectra

This module formalizes Section 2 ("Preliminaries") of F. Ramezani,
*Cospectral lifts of graphs* (`arXiv:1601.02354v1`):

1. **Ordered edges, `k`-Abelian lifts, and Figure 1**:
   - The `4`-cycle graph `fig1Base` on `Fin 4` matching the vertex labeling `{1, 2, 3, 4}` of
     Figure 1 (`liftcospec.tex`, lines 135–152), where `{1, 2}` is completely joined to `{3, 4}`
     (`fig1BaseIsoCycleFour : fig1Base ≃g SimpleGraph.cycleGraph 4`).
   - The `Multiplicative (ZMod 2)`-signature `fig1Sig` with `s(1, 3) = 0`, `s(1, 4) = 0`,
     `s(2, 3) = 1`, `s(2, 4) = 0` (`liftcospec.tex`, line 137), its `2`-lift `fig1Lift`, and the
     explicit graph isomorphism `fig1LiftIsoCycleEight : fig1Lift ≃g SimpleGraph.cycleGraph 8`
     witnessing that the `2`-lift of `C₄` depicted in Figure 1 is the `8`-cycle `C₈`.
2. **Right-regular permutation representation (Lemma 1)**:
   - `permMatrixGLHom`: the group homomorphism `φ : Gr →* Matrix.GeneralLinearGroup Gr ℝ`
     sending each `g ∈ Gr` to its right-regular permutation matrix `P_g` (`liftcospec.tex`,
     lines 165–168; note that the paper writes `SL(n, ℝ)` while explicitly defining it inline as
     "the set of `n × n` real non-singular matrices", i.e. `GL(n, ℝ)`).
3. **Mohar–Tayfeh-Rezaie multigraph lift spectrum (Theorem 1)**:
   - `multigraph_lift_charpoly_roots_eq_sum`: for a finite multigraph `G : TauCeti.SerreGraph`,
     a gain assignment `φ : G.E → Gr` to a finite abelian group `Gr`, and any common eigenbasis `b`
     of `{P_{φ e} | e : G.E}`, the eigenvalue multiset of the derived lift `G.derivedGraph φ hφ`
     equals the multiset union of the eigenvalue multisets of the fiber matrices `A_x`
     (`liftcospec.tex`, lines 176–186).

## Main declarations

- `Papers.arxiv_1601_02354.fig1Base`, `Papers.arxiv_1601_02354.fig1BaseIsoCycleFour`
- `Papers.arxiv_1601_02354.fig1Sig`, `Papers.arxiv_1601_02354.fig1Lift`,
  `Papers.arxiv_1601_02354.fig1LiftIsoCycleEight`
- `Papers.arxiv_1601_02354.permMatrixGLHom`, `Papers.arxiv_1601_02354.permMatrixGLHom_apply`
- `Papers.arxiv_1601_02354.multigraph_lift_charpoly_roots_eq_sum`,
  `Papers.arxiv_1601_02354.multigraph_lift_charpoly_roots_eq_charBasis_sum`

## Source correspondence

Corresponds to `liftcospec.tex`, Section 2 (lines 114–186, `arXiv:1601.02354v1`):
- Lines 117–152 (`Ė`, `G(s)`, `G_g`, Figure 1): `SimpleGraph.OrderedEdge`,
  `SimpleGraph.groupLift`, `SimpleGraph.constGroupLift` (re-exported from
  `PaperLib.Combinatorics.SpectralGraph.AbelianLift`), `fig1Base`, `fig1BaseIsoCycleFour`,
  `fig1Sig`, `fig1Lift`, `fig1LiftIsoCycleEight`.
- Lines 155–168 (Definition of `P_g` and Lemma 1): `Matrix.rightRegPermMatrix`,
  `permMatrixGLHom`, `permMatrixGLHom_apply`.
- Lines 176–186 (Theorem 1): `multigraph_lift_charpoly_roots_eq_sum`,
  `multigraph_lift_charpoly_roots_eq_charBasis_sum`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_1601_02354

/-! ### 1. Figure 1: `2`-Lift of `C₄` Isomorphic to `C₈` -/

/-- The `4`-vertex cycle graph `G` drawn on the left of Figure 1 (with `0`-indexed vertices
`0, 1, 2, 3` corresponding to `{1, 2, 3, 4}` in the figure, so `{0, 1}` is completely joined to
`{2, 3}`). -/
def fig1Base : SimpleGraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Decidable adjacency instance for `fig1Base`. -/
instance instDecidableRelFig1BaseAdj : DecidableRel fig1Base.Adj := fun i j ↦
  inferInstanceAs (Decidable (
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)))

/-- Graph isomorphism `fig1Base ≃g SimpleGraph.cycleGraph 4` identifying `(0, 2, 1, 3)` with
`(0, 1, 2, 3)`. -/
def fig1BaseIsoCycleFour : fig1Base ≃g SimpleGraph.cycleGraph 4 where
  toEquiv :=
    { toFun := fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
      invFun := fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [fig1Base, SimpleGraph.cycleGraph_adj, Equiv.coe_fn_mk, Fin.isValue] <;> decide

/-- The `Multiplicative (ZMod 2)` signature of Figure 1 assigning `1` (the nontrivial element of
`ℤ₂`) to the ordered edge `(1, 2)` (`(2, 3)` in `1`-indexed notation) and `0` (identity) to the
other three ordered edges `(0, 2)`, `(0, 3)`, `(1, 3)`. -/
def fig1Sig : fig1Base.OrderedEdge → Multiplicative (ZMod 2) :=
  fun e ↦ if e.1.1 = 1 ∧ e.1.2 = 2 then Multiplicative.ofAdd (1 : ZMod 2) else 1

/-- The `2`-Abelian lift `G(s)` of `fig1Base` associated to `fig1Sig`. -/
abbrev fig1Lift : SimpleGraph (Fin 4 × Multiplicative (ZMod 2)) :=
  fig1Base.groupLift fig1Sig

/-- The `2`-lift `G(s)` in Figure 1 is isomorphic to the `8`-cycle `SimpleGraph.cycleGraph 8`. -/
def fig1LiftIsoCycleEight : fig1Lift ≃g SimpleGraph.cycleGraph 8 where
  toEquiv :=
    { toFun := fun (u, a) ↦ match u, Multiplicative.toAdd a with
        | 0, 0 => 0 | 2, 0 => 1 | 1, 1 => 2 | 3, 1 => 3
        | 0, 1 => 4 | 2, 1 => 5 | 1, 0 => 6 | 3, 0 => 7
      invFun := fun
        | 0 => (0, Multiplicative.ofAdd 0) | 1 => (2, Multiplicative.ofAdd 0)
        | 2 => (1, Multiplicative.ofAdd 1) | 3 => (3, Multiplicative.ofAdd 1)
        | 4 => (0, Multiplicative.ofAdd 1) | 5 => (2, Multiplicative.ofAdd 1)
        | 6 => (1, Multiplicative.ofAdd 0) | 7 => (3, Multiplicative.ofAdd 0)
      left_inv := fun ⟨u, a⟩ ↦ by fin_cases u <;> fin_cases a <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  map_rel_iff' := by
    rintro ⟨u, a⟩ ⟨v, b⟩
    fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;>
      simp only [SimpleGraph.cycleGraph_adj, Equiv.coe_fn_mk, Fin.isValue] <;> decide

/-! ### 2. Lemma 1: Right-Regular Permutation Homomorphism into Nonsingular Matrices -/

section PermMatrixHom

variable (Gr : Type*) [Group Gr] [Fintype Gr] [DecidableEq Gr]

/-- Right-regular permutation homomorphism `φ : Gr →* GL(Gr, ℝ)` sending `g ↦ P_g` into the group
of nonsingular real `Gr × Gr` matrices. Note that `P_{(1, 2)}` in `S₃` has determinant `-1`, so the
paper's inline definition of its target as "the set of `n × n` real non-singular matrices" denotes
`Matrix.GeneralLinearGroup Gr ℝ`. -/
def permMatrixGLHom : Gr →* Matrix.GeneralLinearGroup Gr ℝ :=
  Matrix.rightRegPermMatrixGLHom Gr ℝ

@[simp, grind =]
theorem permMatrixGLHom_apply (g : Gr) :
    (permMatrixGLHom Gr g : Matrix Gr Gr ℝ) = Matrix.rightRegPermMatrix Gr ℝ g :=
  rfl

end PermMatrixHom

/-! ### 3. Theorem 1: Mohar–Tayfeh-Rezaie Eigenvalue Decomposition for Multigraph Lifts -/

section MultigraphLift

universe u v

/-- **Mohar–Tayfeh-Rezaie multigraph lift theorem**: for a finite multigraph
`G : TauCeti.SerreGraph.{u, v}`, a gain assignment `φ : G.E → Gr` to a finite abelian group `Gr`,
and a common eigenbasis `b : Module.Basis ι ℂ (Gr → ℂ)` of the permutation matrices
`{P_{φ e} | e : G.E}`, the spectrum multiset of the lift `G.derivedGraph φ hφ` is the multiset
union of the eigenvalue multisets of the fiber matrices `A_x` (`x ∈ b`). -/
theorem multigraph_lift_charpoly_roots_eq_sum (G : TauCeti.SerreGraph.{u, v}) {Gr ι : Type*}
    [CommGroup Gr] [Fintype Gr] [DecidableEq Gr] [Fintype ι] [Fintype G.E] [Fintype G.V]
    [DecidableEq G.V] {φ : G.E → Gr} (hφ : G.IsGainAssignment φ)
    (b : Module.Basis ι ℂ (Gr → ℂ))
    (heig : ∀ (k : ι) (e : G.E),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (φ e) *ᵥ b k = μ • b k) :
    let _ : Fintype (G.derivedGraph φ hφ).V := inferInstanceAs (Fintype (Gr × G.V))
    let _ : DecidableEq (G.derivedGraph φ hφ).V := inferInstanceAs (DecidableEq (Gr × G.V))
    ((G.derivedGraph φ hφ).adjMatrix ℂ).charpoly.roots =
      ∑ k : ι, (G.gainFiberMatrix φ (fun g ↦
        Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b k))).charpoly.roots :=
  G.roots_charpoly_adjMatrix_derivedGraph_eq_sum hφ b heig

/-- Explicit character-basis specialization of `multigraph_lift_charpoly_roots_eq_sum`: for any
finite abelian group `Gr`, choosing `Matrix.rightRegCharBasis Gr` expresses the spectrum multiset of
`G.derivedGraph φ hφ` unconditionally as the sum over `ψ : AddChar (Additive Gr) ℂ` of the spectra
of `G.gainFiberMatrix φ (fun g ↦ ψ (Additive.ofMul g))`. -/
theorem multigraph_lift_charpoly_roots_eq_charBasis_sum (G : TauCeti.SerreGraph.{u, v})
    {Gr : Type*} [CommGroup Gr] [Fintype Gr] [DecidableEq Gr] [Fintype G.E] [Fintype G.V]
    [DecidableEq G.V] {φ : G.E → Gr} (hφ : G.IsGainAssignment φ) :
    let _ : Fintype (G.derivedGraph φ hφ).V := inferInstanceAs (Fintype (Gr × G.V))
    let _ : DecidableEq (G.derivedGraph φ hφ).V := inferInstanceAs (DecidableEq (Gr × G.V))
    ((G.derivedGraph φ hφ).adjMatrix ℂ).charpoly.roots =
      ∑ ψ : AddChar (Additive Gr) ℂ,
        (G.gainFiberMatrix φ (fun g ↦ ψ (Additive.ofMul g))).charpoly.roots := by
  let b := Matrix.rightRegCharBasis Gr
  have heig : ∀ (ψ : AddChar (Additive Gr) ℂ) (e : G.E),
      ∃ μ : ℂ, Matrix.rightRegPermMatrix Gr ℂ (φ e) *ᵥ b ψ = μ • b ψ := fun ψ e ↦
    ⟨ψ (Additive.ofMul (φ e)), by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Gr ψ (φ e)⟩
  have hroots := multigraph_lift_charpoly_roots_eq_sum G hφ b heig
  dsimp only at hroots ⊢
  rw [hroots]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  have hfun : (fun g ↦ Matrix.rayleighEigval (Matrix.rightRegPermMatrix Gr ℂ g) (b ψ)) =
      fun g ↦ ψ (Additive.ofMul g) := by
    ext g
    exact Matrix.rayleighEigval_eq_of_mulVec (b.ne_zero ψ) (by
      rw [Matrix.rightRegCharBasis_eq_rightRegCharVec]
      exact Matrix.rightRegPermMatrix_mulVec_rightRegCharVec Gr ψ g)
  rw [hfun]

end MultigraphLift

end Papers.arxiv_1601_02354
