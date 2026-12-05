module

public import Papers.arxiv_1606_08193.ChioCondensation
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian

/-!
# Super-Generalization of Chio Condensation and the Matrix-Tree Theorem

Formalizes the super-generalization matrix `supergenMatrix`, the common generalization of Chio
condensation and the matrix-tree theorem (Theorem 2.13: `det_supergenMatrix` and
`det_supergenMatrix_subtype`), the recovery of the generalized Chio theorem from it
(`det_genChioMatrix_of_det_supergenMatrix`), the `n = 3` super-generalization example (Example
2.14: `example_supergen_fin3`), the out-degree `outDeg`, the grounded outgoing Laplacian
`groundedOutLaplacian`, the matrix-tree theorem (Theorem 2.12, Equation (1):
`det_groundedOutLaplacian`), bridges to `DirectedMultigraph.outLaplacianMatrix`,
`DirectedMultigraph.arborescenceWeightSum`, and `{T : SimpleGraph (Fin n) // T.IsTree}`, and
concrete joint non-vacuity witnesses over `ℤ` and `ZMod 6`, following Darij Grinberg, Karthik
Karnik, and Anya Zhang, *From Chio Pivotal Condensation to the Matrix-Tree theorem*
(`arXiv:1606.08193v2`, `kazh-gen.tex`, revised 2026-05-07).

## Main declarations

All declarations live in `namespace Papers.arxiv_1606_08193`:

- **Super-generalization matrix and determinant theorem**:
  - `supergenMatrix`, `supergenMatrix_def`, `supergenMatrix_apply`, `map_supergenMatrix`
  - `det_supergenMatrix`, `det_supergenMatrix_subtype`
  - `det_genChioMatrix_of_det_supergenMatrix`
  - `example_supergen_fin3`
- **Out-degree, grounded outgoing Laplacian, and Matrix-Tree Theorem**:
  - `outDeg`, `outDeg_def`, `outDeg_apply`
  - `groundedOutLaplacian`, `groundedOutLaplacian_def`, `groundedOutLaplacian_apply`,
    `map_groundedOutLaplacian`
  - `det_groundedOutLaplacian`
- **Bridges to directed multigraph Laplacians, in-arborescences, and labeled trees**:
  - `groundedOutLaplacian_eq_submatrix_outLaplacianMatrix`
  - `sum_nPotentFinset_eq_arborescenceWeightSum`
  - `det_groundedOutLaplacian_eq_arborescenceWeightSum`
  - `det_groundedOutLaplacian_eq_sum_trees`
  - `det_groundedOutLaplacian_eq_sum_trees_symm`
- **Concrete joint non-vacuity witnesses**:
  - `witness_mtt_fin3_int`
  - `witness_supergen_zmod6`

## Source correspondence

Anchored to `kazh-gen.tex` (`arXiv:1606.08193v2`, revised 2026-05-07):

- Section 2.3, Theorem 2.12 (Equation (1), lines 439–456; proof in Section 3.2, lines 740–887):
  `outDeg`, `outDeg_def`, `outDeg_apply`, `groundedOutLaplacian`, `groundedOutLaplacian_def`,
  `groundedOutLaplacian_apply`, `map_groundedOutLaplacian`, `det_groundedOutLaplacian`.
- Section 2.3, discussion of equivalence with tree and arborescence sums (lines 458–495):
  `groundedOutLaplacian_eq_submatrix_outLaplacianMatrix`,
  `sum_nPotentFinset_eq_arborescenceWeightSum`,
  `det_groundedOutLaplacian_eq_arborescenceWeightSum`,
  `det_groundedOutLaplacian_eq_sum_trees`, `det_groundedOutLaplacian_eq_sum_trees_symm`.
- Section 2.4, Theorem 2.13 (lines 506–526; proof in Section 3.1, lines 643–734):
  `supergenMatrix`, `supergenMatrix_def`, `supergenMatrix_apply`, `map_supergenMatrix`,
  `det_supergenMatrix`, `det_supergenMatrix_subtype`.
- Section 2.4, remark recovering Theorem 2.9 from Theorem 2.13 (lines 528–530):
  `det_genChioMatrix_of_det_supergenMatrix`.
- Section 2.4, Example 2.14 (`n = 3`, lines 533–571):
  `example_supergen_fin3`.
-/

@[expose] public section

namespace Papers.arxiv_1606_08193

open Matrix

/-! ### 1. The Super-Generalization Matrix and Determinant Identity -/

/-- The `(n - 1) × (n - 1)` super-generalization matrix associated to `n × n` matrices `A` and `B`
(`2 ≤ n`) over a commutative ring `K` (Theorem 2.13), with `(i, j)`-entry
`A (castPredIdx i) (castPredIdx j) * (B * A) (castPredIdx i) (lastIdx _) -`
`A (castPredIdx i) (lastIdx _) * (B * A) (castPredIdx i) (castPredIdx j)`. -/
def supergenMatrix {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n - 1)) (Fin (n - 1)) K :=
  Matrix.of fun i j ↦
    A (castPredIdx i) (castPredIdx j) *
        (B * A) (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) -
      A (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) *
        (B * A) (castPredIdx i) (castPredIdx j)

/-- Definitional expansion of `supergenMatrix`. -/
theorem supergenMatrix_def {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) :
    supergenMatrix hn A B = Matrix.of fun i j ↦
      A (castPredIdx i) (castPredIdx j) *
          (B * A) (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) -
        A (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) *
          (B * A) (castPredIdx i) (castPredIdx j) :=
  rfl

/-- Entrywise evaluation of `supergenMatrix`. -/
@[simp, grind =]
theorem supergenMatrix_apply {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) (i j : Fin (n - 1)) :
    supergenMatrix hn A B i j =
      A (castPredIdx i) (castPredIdx j) *
          (B * A) (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) -
        A (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) *
          (B * A) (castPredIdx i) (castPredIdx j) :=
  rfl

/-- Applying a ring homomorphism entrywise preserves `supergenMatrix`. -/
@[simp]
theorem map_supergenMatrix {n : ℕ} (hn : 2 ≤ n) {K S F : Type*} [CommRing K] [CommRing S]
    [FunLike F K S] [RingHomClass F K S] (φ : F) (A B : Matrix (Fin n) (Fin n) K) :
    (supergenMatrix hn A B).map φ = supergenMatrix hn (A.map φ) (B.map φ) := by
  ext i j
  simp only [Matrix.map_apply, supergenMatrix_apply, map_sub, map_mul, Matrix.mul_apply, map_sum]

/-- Theorem 2.13 (`n`-potent finset form): for `2 ≤ n` and `n × n` matrices `A`, `B` over a
commutative ring `K`, `(supergenMatrix hn A B).det` equals
`(∑ f, nPotentWeight f B * nPotentAbut hn _ A) * A.det` summed over `nPotentFinset`. -/
theorem det_supergenMatrix {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) :
    (supergenMatrix hn A B).det =
      (∑ f ∈ (nPotentFinset (Nat.le_trans (by decide) hn)).attach,
        nPotentWeight f.1 B *
          nPotentAbut hn ((mem_nPotentFinset _ f.1).mp f.2) A) * A.det := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  let b : Fin (n - 1) → Fin n → K := fun i k ↦ B (castPredIdx i) k
  let d : Fin (n - 1) → Fin (n - 1) → Fin n → K := fun i j k ↦
    A (castPredIdx i) (castPredIdx j) * A k (lastIdx hn1) -
      A (castPredIdx i) (lastIdx hn1) * A k (castPredIdx j)
  have hG :
      supergenMatrix hn A B = Matrix.of fun i j : Fin (n - 1) ↦ ∑ k : Fin n, b i k * d i j k := by
    ext i j
    simp only [supergenMatrix_apply, Matrix.of_apply, Matrix.mul_apply, b, d,
      Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> ring
  rw [hG, det_row_sum_mul_eq_sum_fixed_lastIdx hn1 b d]
  have hsub :
      nPotentFinset hn1 ⊆
        Finset.univ.filter (fun f : Fin n → Fin n ↦ f (lastIdx hn1) = lastIdx hn1) := by
    intro f hf
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ f, ((mem_nPotentFinset hn1 f).mp hf).map_last⟩
  have hzero :
      ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin n ↦ f (lastIdx hn1) = lastIdx hn1),
        f ∉ nPotentFinset hn1 →
        (∏ i : Fin (n - 1), b i (f (castPredIdx i))) *
          (Matrix.of fun i j : Fin (n - 1) ↦ d i j (f (castPredIdx i))).det = 0 := by
    intro f hf_mem hf_not
    rw [Finset.mem_filter] at hf_mem
    have hnot : ¬ IsNPotent hn1 f := by
      rwa [← mem_nPotentFinset hn1 f]
    have hmat :
        (Matrix.of fun i j : Fin (n - 1) ↦ d i j (f (castPredIdx i))) =
          genChioMatrix hn1 A f :=
      (genChioMatrix_def hn1 A f).symm
    rw [hmat, det_genChioMatrix_eq_zero hn1 A hf_mem.2 hnot, mul_zero]
  rw [← Finset.sum_subset hsub hzero, ← Finset.sum_attach (nPotentFinset hn1),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hf_pot : IsNPotent hn1 f.1 := (mem_nPotentFinset hn1 f.1).mp f.2
  have hwt : (∏ i : Fin (n - 1), b i (f.1 (castPredIdx i))) = nPotentWeight f.1 B :=
    (nPotentWeight_def f.1 B).symm
  have hmat :
      (Matrix.of fun i j : Fin (n - 1) ↦ d i j (f.1 (castPredIdx i))) =
        genChioMatrix hn1 A f.1 :=
    (genChioMatrix_def hn1 A f.1).symm
  rw [hwt, hmat, det_genChioMatrix_eq_nPotentAbut_mul_det hn A hf_pot, mul_assoc]

/-- Subtype-sum form of `det_supergenMatrix` indexed by
`f : {f : Fin n → Fin n // IsNPotent _ f}`. -/
theorem det_supergenMatrix_subtype {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K)
    [Fintype {f : Fin n → Fin n // IsNPotent (Nat.le_trans (by decide) hn) f}] :
    (supergenMatrix hn A B).det =
      (∑ f : {f : Fin n → Fin n // IsNPotent (Nat.le_trans (by decide) hn) f},
        nPotentWeight f.1 B * nPotentAbut hn f.2 A) * A.det := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  rw [det_supergenMatrix hn A B]
  congr 1
  refine Finset.sum_bij
    (fun f _ ↦ ⟨f.1, (mem_nPotentFinset hn1 f.1).mp f.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ _ f₂ _ h
    exact Subtype.ext (congrArg (fun x : {f : Fin n → Fin n // IsNPotent hn1 f} ↦ x.1) h)
  · rintro ⟨f, hf⟩ _
    exact ⟨⟨f, (mem_nPotentFinset hn1 f).mpr hf⟩, Finset.mem_attach _ _, rfl⟩
  · intro f _
    rfl

/-- Recovering Theorem 2.9 (both non-`n`-potent vanishing and `n`-potent factorization, for
`2 ≤ n`) from `det_supergenMatrix` (Theorem 2.13) by setting
`B = Matrix.of fun i j ↦ kroneckerDelta j (f i)`. -/
theorem det_genChioMatrix_of_det_supergenMatrix {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) {f : Fin n → Fin n}
    (hfn : f (lastIdx (Nat.le_trans (by decide) hn)) =
      lastIdx (Nat.le_trans (by decide) hn)) :
    (¬ IsNPotent (Nat.le_trans (by decide) hn) f →
        (genChioMatrix (Nat.le_trans (by decide) hn) A f).det = 0) ∧
      (∀ hf : IsNPotent (Nat.le_trans (by decide) hn) f,
        (genChioMatrix (Nat.le_trans (by decide) hn) A f).det = nPotentAbut hn hf A * A.det) := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ kroneckerDelta j (f i)
  have hBA : ∀ i j : Fin n, (B * A) i j = A (f i) j := by
    intro i j
    simp only [Matrix.mul_apply, B, Matrix.of_apply, sum_kroneckerDelta_right_mul]
  have hmat : supergenMatrix hn A B = genChioMatrix hn1 A f := by
    ext i j
    simp only [supergenMatrix_apply, genChioMatrix_apply, hBA]
  have hwt_ne : ∀ g ∈ nPotentFinset hn1, g ≠ f → nPotentWeight g B = 0 := by
    intro g hg hgne
    have hg_pot : IsNPotent hn1 g := (mem_nPotentFinset hn1 g).mp hg
    have hex : ∃ i : Fin (n - 1), g (castPredIdx i) ≠ f (castPredIdx i) := by
      by_contra hall
      push Not at hall
      apply hgne
      funext x
      rcases eq_castPredIdx_or_eq_lastIdx hn1 x with ⟨i, rfl⟩ | rfl
      · exact hall i
      · exact hg_pot.map_last.trans hfn.symm
    obtain ⟨i₀, hi₀⟩ := hex
    rw [nPotentWeight_def]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [B, Matrix.of_apply, kroneckerDelta_of_ne hi₀]
  have hsuper := det_supergenMatrix hn A B
  rw [hmat] at hsuper
  refine ⟨fun hnot ↦ ?_, fun hf ↦ ?_⟩
  · have hsum0 :
        (∑ g ∈ (nPotentFinset hn1).attach,
          nPotentWeight g.1 B * nPotentAbut hn ((mem_nPotentFinset hn1 g.1).mp g.2) A) =
          0 := by
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      have hgne : g.1 ≠ f := fun heq ↦ hnot (heq ▸ (mem_nPotentFinset hn1 g.1).mp g.2)
      rw [hwt_ne g.1 g.2 hgne, zero_mul]
    rw [hsuper, hsum0, zero_mul]
  · have hf_mem : f ∈ nPotentFinset hn1 := (mem_nPotentFinset hn1 f).mpr hf
    have hsum1 :
        (∑ g ∈ (nPotentFinset hn1).attach,
          nPotentWeight g.1 B * nPotentAbut hn ((mem_nPotentFinset hn1 g.1).mp g.2) A) =
          nPotentAbut hn hf A := by
      rw [Finset.sum_eq_single (⟨f, hf_mem⟩ : {g // g ∈ nPotentFinset hn1})]
      · have hwt1 : nPotentWeight f B = 1 := by
          rw [nPotentWeight_def]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          simp only [B, Matrix.of_apply, kroneckerDelta_self]
        rw [hwt1, one_mul]
      · intro g _ hgne
        have hgne' : g.1 ≠ f := fun heq ↦ hgne (Subtype.ext heq)
        rw [hwt_ne g.1 g.2 hgne', zero_mul]
      · intro hnot
        exact absurd (Finset.mem_attach _ _) hnot
    rw [hsuper, hsum1]

/-- Example 2.14: explicit `n = 3` example of `det_supergenMatrix`: proves that the `3`-potent maps
are `{![2, 2, 2], ![1, 2, 2], ![2, 0, 2]}`, displays the `2 × 2` matrix `supergenMatrix`, and
evaluates `(supergenMatrix _ A B).det = (B 0 2 * B 1 2 * A 2 2 + B 0 1 * B 1 2 * A 1 2 +`
`B 0 2 * B 1 0 * A 0 2) * A.det`. -/
theorem example_supergen_fin3 {K : Type*} [CommRing K]
    (A B : Matrix (Fin 3) (Fin 3) K) :
    nPotentFinset (by decide : 1 ≤ 3) =
        ({![2, 2, 2], ![1, 2, 2], ![2, 0, 2]} : Finset (Fin 3 → Fin 3)) ∧
      supergenMatrix (by decide : 2 ≤ 3) A B =
        Matrix.of
          ![![A 0 0 * (B * A) 0 2 - A 0 2 * (B * A) 0 0,
              A 0 1 * (B * A) 0 2 - A 0 2 * (B * A) 0 1],
            ![A 1 0 * (B * A) 1 2 - A 1 2 * (B * A) 1 0,
              A 1 1 * (B * A) 1 2 - A 1 2 * (B * A) 1 1]] ∧
      (supergenMatrix (by decide : 2 ≤ 3) A B).det =
        (B 0 2 * B 1 2 * A 2 2 + B 0 1 * B 1 2 * A 1 2 + B 0 2 * B 1 0 * A 0 2) * A.det := by
  have hlast : lastIdx (by decide : 1 ≤ 3) = 2 := Fin.ext (by simp)
  have h0 : (castPredIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (by simp)
  have h1 : (castPredIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (by simp)
  let f₁ : Fin 3 → Fin 3 := ![2, 2, 2]
  let f₂ : Fin 3 → Fin 3 := ![1, 2, 2]
  let f₃ : Fin 3 → Fin 3 := ![2, 0, 2]
  have hn3 :
      nPotentFinset (by decide : 1 ≤ 3) =
        ({f₁, f₂, f₃} : Finset (Fin 3 → Fin 3)) := by
    ext f
    rw [mem_nPotentFinset, isNPotent_iff_forall_iterate_sub_one, hlast]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hfun : ∀ a b c : Fin 3, (f = ![a, b, c] ↔ f 0 = a ∧ f 1 = b ∧ f 2 = c) := fun a b c ↦ by
      constructor
      · intro h
        subst h
        simp
      · rintro ⟨hf0, hf1, hf2⟩
        ext i
        fin_cases i <;> simp [hf0, hf1, hf2]
    change (f 2 = 2 ∧ ∀ i : Fin 3, f^[3 - 1] i = 2) ↔ f = f₁ ∨ f = f₂ ∨ f = f₃
    simp only [f₁, f₂, f₃]
    rw [hfun, hfun, hfun]
    have hfor :
        (∀ i : Fin 3, f^[3 - 1] i = 2) ↔ f (f 0) = 2 ∧ f (f 1) = 2 ∧ f (f 2) = 2 := by
      refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i ↦ ?_⟩
      fin_cases i
      · exact a
      · exact b
      · exact c
    rw [hfor]
    by_cases h2 : f 2 = 2
    · have hf0 : f 0 = 0 ∨ f 0 = 1 ∨ f 0 = 2 := by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
        omega
      have hf1 : f 1 = 0 ∨ f 1 = 1 ∨ f 1 = 2 := by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
        omega
      rcases hf0 with h0' | h0' | h0' <;> rcases hf1 with h1' | h1' | h1' <;>
        simp [h0', h1', h2]
    · simp [h2]
  have hmat :
      supergenMatrix (by decide : 2 ≤ 3) A B =
        Matrix.of
          ![![A 0 0 * (B * A) 0 2 - A 0 2 * (B * A) 0 0,
              A 0 1 * (B * A) 0 2 - A 0 2 * (B * A) 0 1],
            ![A 1 0 * (B * A) 1 2 - A 1 2 * (B * A) 1 0,
              A 1 1 * (B * A) 1 2 - A 1 2 * (B * A) 1 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [supergenMatrix_apply, hlast, h0, h1]
  have hm₁ : f₁ ∈ nPotentFinset (by decide : 1 ≤ 3) := by
    rw [hn3]
    simp
  have hm₂ : f₂ ∈ nPotentFinset (by decide : 1 ≤ 3) := by
    rw [hn3]
    simp
  have hm₃ : f₃ ∈ nPotentFinset (by decide : 1 ≤ 3) := by
    rw [hn3]
    simp
  have hattach :
      (nPotentFinset (by decide : 1 ≤ 3)).attach =
        ({⟨f₁, hm₁⟩, ⟨f₂, hm₂⟩, ⟨f₃, hm₃⟩} :
          Finset {f : Fin 3 → Fin 3 // f ∈ nPotentFinset (by decide : 1 ≤ 3)}) := by
    ext ⟨g, hg⟩
    have hmem := hg
    rw [hn3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    simpa only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff] using hmem
  have hnot₁ :
      (⟨f₁, hm₁⟩ : {f // f ∈ nPotentFinset (by decide : 1 ≤ 3)}) ∉
        ({⟨f₂, hm₂⟩, ⟨f₃, hm₃⟩} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
    rintro (h | h)
    · have hc := congrFun h 0
      revert hc
      decide
    · have hc := congrFun h 1
      revert hc
      decide
  have hnot₂ :
      (⟨f₂, hm₂⟩ : {f // f ∈ nPotentFinset (by decide : 1 ≤ 3)}) ≠ ⟨f₃, hm₃⟩ := by
    intro h
    have hc : (![1, 2, 2] : Fin 3 → Fin 3) 0 = ![2, 0, 2] 0 := congrArg (fun x ↦ x.1 0) h
    revert hc
    decide
  have ht₁ :
      nPotentWeight f₁ B *
          nPotentAbut (by decide : 2 ≤ 3) ((mem_nPotentFinset _ f₁).mp hm₁) A =
        B 0 2 * B 1 2 * A 2 2 := by
    have hg : f₁ (castPredIdx (0 : Fin 2)) = lastIdx (by decide : 1 ≤ 3) := by
      rw [h0, hlast]
      rfl
    have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [nPotentWeight_def, Fin.prod_univ_two, h0, h1,
      nPotentAbut_eq_prod_erase (by decide : 2 ≤ 3) _ A hg, he, Finset.prod_singleton, h1, hlast]
    rfl
  have ht₂ :
      nPotentWeight f₂ B *
          nPotentAbut (by decide : 2 ≤ 3) ((mem_nPotentFinset _ f₂).mp hm₂) A =
        B 0 1 * B 1 2 * A 1 2 := by
    have hg : f₂ (castPredIdx (1 : Fin 2)) = lastIdx (by decide : 1 ≤ 3) := by
      rw [h1, hlast]
      rfl
    have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [nPotentWeight_def, Fin.prod_univ_two, h0, h1,
      nPotentAbut_eq_prod_erase (by decide : 2 ≤ 3) _ A hg, he, Finset.prod_singleton, h0, hlast]
    rfl
  have ht₃ :
      nPotentWeight f₃ B *
          nPotentAbut (by decide : 2 ≤ 3) ((mem_nPotentFinset _ f₃).mp hm₃) A =
        B 0 2 * B 1 0 * A 0 2 := by
    have hg : f₃ (castPredIdx (0 : Fin 2)) = lastIdx (by decide : 1 ≤ 3) := by
      rw [h0, hlast]
      rfl
    have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [nPotentWeight_def, Fin.prod_univ_two, h0, h1,
      nPotentAbut_eq_prod_erase (by decide : 2 ≤ 3) _ A hg, he, Finset.prod_singleton, h1, hlast]
    rfl
  have hdet :
      (supergenMatrix (by decide : 2 ≤ 3) A B).det =
        (B 0 2 * B 1 2 * A 2 2 + B 0 1 * B 1 2 * A 1 2 + B 0 2 * B 1 0 * A 0 2) * A.det := by
    rw [det_supergenMatrix (by decide : 2 ≤ 3) A B, hattach, Finset.sum_insert hnot₁,
      Finset.sum_pair hnot₂, ht₁, ht₂, ht₃, add_assoc]
  exact ⟨hn3, hmat, hdet⟩

/-! ### 2. Out-Degree, Grounded Outgoing Laplacian, and the Matrix-Tree Theorem -/

/-- The out-degree `d⁺(i) = ∑ j, W i j` of vertex `i : Fin n` with respect to an edge-weight
function `W : Fin n → Fin n → K` over an additive commutative monoid `K` (Theorem 2.12). -/
def outDeg {n : ℕ} {K : Type*} [AddCommMonoid K] (W : Fin n → Fin n → K) (i : Fin n) : K :=
  ∑ j : Fin n, W i j

/-- Definitional expansion of `outDeg`. -/
theorem outDeg_def {n : ℕ} {K : Type*} [AddCommMonoid K] (W : Fin n → Fin n → K) (i : Fin n) :
    outDeg W i = ∑ j : Fin n, W i j :=
  rfl

/-- Evaluation of `outDeg`. -/
@[simp, grind =]
theorem outDeg_apply {n : ℕ} {K : Type*} [AddCommMonoid K] (W : Fin n → Fin n → K) (i : Fin n) :
    outDeg W i = ∑ j : Fin n, W i j :=
  rfl

/-- The `(n - 1) × (n - 1)` grounded outgoing Laplacian matrix of a weight function
`W : Fin n → Fin n → K` (`1 ≤ n`) grounded at `lastIdx hn` (Theorem 2.12), with `(i, j)`-entry
`kroneckerDelta i j * outDeg W (castPredIdx i) - W (castPredIdx i) (castPredIdx j)`. -/
def groundedOutLaplacian {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (W : Fin n → Fin n → K) : Matrix (Fin (n - 1)) (Fin (n - 1)) K :=
  Matrix.of fun i j ↦
    kroneckerDelta i j * outDeg W (Fin.cast (Nat.sub_add_cancel hn) i.castSucc) -
      W (Fin.cast (Nat.sub_add_cancel hn) i.castSucc) (castPredIdx j)

/-- Definitional expansion of `groundedOutLaplacian`. -/
theorem groundedOutLaplacian_def {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (W : Fin n → Fin n → K) :
    groundedOutLaplacian hn W = Matrix.of fun i j ↦
      kroneckerDelta i j * outDeg W (castPredIdx i) -
        W (castPredIdx i) (castPredIdx j) :=
  rfl

/-- Entrywise evaluation of `groundedOutLaplacian`. -/
@[simp, grind =]
theorem groundedOutLaplacian_apply {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (W : Fin n → Fin n → K) (i j : Fin (n - 1)) :
    groundedOutLaplacian hn W i j =
      kroneckerDelta i j * outDeg W (castPredIdx i) -
        W (castPredIdx i) (castPredIdx j) :=
  rfl

/-- Applying a ring homomorphism entrywise preserves `groundedOutLaplacian`. -/
@[simp]
theorem map_groundedOutLaplacian {n : ℕ} (hn : 1 ≤ n) {K S F : Type*} [CommRing K] [CommRing S]
    [FunLike F K S] [RingHomClass F K S] (φ : F) (W : Fin n → Fin n → K) :
    (groundedOutLaplacian hn W).map φ = groundedOutLaplacian hn (fun i j ↦ φ (W i j)) := by
  ext i j
  simp only [Matrix.map_apply, groundedOutLaplacian_apply, outDeg_apply, map_sub, map_mul,
    map_kroneckerDelta, map_sum]

/-- Theorem 2.12 (Directed Matrix-Tree Theorem, Equation (1)): for `1 ≤ n` and any weight function
`W : Fin n → Fin n → K` over a commutative ring `K`, the determinant of `groundedOutLaplacian hn W`
equals `∑ f ∈ nPotentFinset hn, ∏ i, W (castPredIdx i) (f (castPredIdx i))`. -/
theorem det_groundedOutLaplacian {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (W : Fin n → Fin n → K) :
    (groundedOutLaplacian hn W).det =
      ∑ f ∈ nPotentFinset hn,
        ∏ i : Fin (n - 1), W (castPredIdx i) (f (castPredIdx i)) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · have hdet : (groundedOutLaplacian hn W).det = 1 := Matrix.det_fin_zero
    let f₀ : Fin 1 → Fin 1 := fun _ ↦ 0
    have hf₀_pot : IsNPotent hn f₀ :=
      (isNPotent_iff hn f₀).mpr
        ⟨Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    have huniv : nPotentFinset hn = {f₀} := by
      ext f
      rw [mem_nPotentFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _, fun h ↦ h ▸ hf₀_pot⟩
    rw [hdet, huniv, Finset.sum_singleton]
    exact (Finset.prod_eq_one fun i _ ↦ absurd i.2 (by simp)).symm
  · have hn2 : 2 ≤ n := hgt
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦
      (kroneckerDelta i j : K) +
        kroneckerDelta j (lastIdx hn) * (1 - kroneckerDelta i (lastIdx hn))
    let B : Matrix (Fin n) (Fin n) K := Matrix.of W
    have hA_last_col : ∀ i : Fin n, A i (lastIdx hn) = 1 := fun i ↦ by
      simp only [A, Matrix.of_apply, kroneckerDelta_self, one_mul]
      ring
    have hA_diag : ∀ i : Fin n, A i i = 1 := fun i ↦ by
      simp only [A, Matrix.of_apply, kroneckerDelta_self]
      by_cases hi : i = lastIdx hn
      · simp [hi]
      · simp [kroneckerDelta_of_ne hi]
    have hA_tri : A.BlockTriangular id := fun i j hij ↦ by
      have hne : i ≠ j := Fin.ne_of_gt hij
      have hj_ne_last : j ≠ lastIdx hn := by
        intro hj
        have hval := congrArg Fin.val hj
        rw [val_lastIdx] at hval
        have hi_lt : (i : ℕ) < n := i.2
        have hj_lt : (j : ℕ) < (i : ℕ) := hij
        omega
      simp only [A, Matrix.of_apply, kroneckerDelta_of_ne hne, kroneckerDelta_of_ne hj_ne_last,
        zero_mul, add_zero]
    have hA_det : A.det = 1 := by
      rw [hA_tri.det]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hblock :
          A.toSquareBlock id i =
            (1 : Matrix {j : Fin n // id j = i} {j : Fin n // id j = i} K) := by
        ext u v
        have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
        subst huv
        simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply_eq]
        exact hA_diag u.1
      rw [hblock, Matrix.det_one]
    have hBA : ∀ i j : Fin n,
        (B * A) i j =
          W i j + kroneckerDelta j (lastIdx hn) * (outDeg W i - W i (lastIdx hn)) :=
      fun i j ↦ by
        simp only [Matrix.mul_apply, B, A, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
          sum_mul_kroneckerDelta_right]
        congr 1
        calc
          ∑ k : Fin n,
              W i k * (kroneckerDelta j (lastIdx hn) * (1 - kroneckerDelta k (lastIdx hn)))
            = kroneckerDelta j (lastIdx hn) *
                ∑ k : Fin n, W i k * (1 - kroneckerDelta k (lastIdx hn)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
          _ = kroneckerDelta j (lastIdx hn) * (outDeg W i - W i (lastIdx hn)) := by
              congr 1
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_mul_kroneckerDelta_right,
                outDeg_apply]
    have hG : supergenMatrix hn2 A B = groundedOutLaplacian hn W := by
      ext i j
      have hi_ne : castPredIdx i ≠ lastIdx hn := castPredIdx_ne_lastIdx hn i
      have hj_ne : castPredIdx j ≠ lastIdx hn := castPredIdx_ne_lastIdx hn j
      have hAij : A (castPredIdx i) (castPredIdx j) = kroneckerDelta i j := by
        simp only [A, Matrix.of_apply, kroneckerDelta_of_ne hj_ne, zero_mul, add_zero]
        by_cases hij : i = j
        · subst hij
          simp
        · have hij' : castPredIdx i ≠ castPredIdx j :=
            fun h ↦ hij (castPredIdx_injective h)
          rw [kroneckerDelta_of_ne hij, kroneckerDelta_of_ne hij']
      have hBA_last :
          (B * A) (castPredIdx i) (lastIdx hn) = outDeg W (castPredIdx i) := by
        rw [hBA, kroneckerDelta_self, one_mul, add_sub_cancel]
      have hBA_ij : (B * A) (castPredIdx i) (castPredIdx j) =
          W (castPredIdx i) (castPredIdx j) := by
        rw [hBA, kroneckerDelta_of_ne hj_ne, zero_mul, add_zero]
      simp only [supergenMatrix_apply, groundedOutLaplacian_apply, hAij, hA_last_col, one_mul,
        hBA_last, hBA_ij]
    have habut :
        ∀ {f : Fin n → Fin n} (hf : IsNPotent hn f), nPotentAbut hn2 hf A = 1 := by
      intro f hf
      obtain ⟨g, hg⟩ := hf.exists_castPredIdx_eq_lastIdx hn2
      rw [nPotentAbut_eq_prod_erase hn2 hf A hg]
      exact Finset.prod_eq_one fun i _ ↦ hA_last_col _
    rw [← hG, det_supergenMatrix hn2 A B, hA_det, mul_one]
    have hsum :
        (∑ f ∈ (nPotentFinset hn).attach,
          nPotentWeight f.1 B * nPotentAbut hn2 ((mem_nPotentFinset _ f.1).mp f.2) A) =
          ∑ f ∈ nPotentFinset hn,
            ∏ i : Fin (n - 1), W (castPredIdx i) (f (castPredIdx i)) := by
      calc
        ∑ f ∈ (nPotentFinset hn).attach,
            nPotentWeight f.1 B * nPotentAbut hn2 ((mem_nPotentFinset _ f.1).mp f.2) A
          = ∑ f ∈ (nPotentFinset hn).attach,
              ∏ i : Fin (n - 1), W (castPredIdx i) (f.1 (castPredIdx i)) := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [habut _, mul_one, nPotentWeight_def]
            rfl
        _ = ∑ f ∈ nPotentFinset hn,
              ∏ i : Fin (n - 1), W (castPredIdx i) (f (castPredIdx i)) :=
            Finset.sum_attach (nPotentFinset hn)
              (fun f ↦ ∏ i : Fin (n - 1), W (castPredIdx i) (f (castPredIdx i)))
    exact hsum

/-! ### 3. Bridges to Directed Multigraph Laplacians, In-Arborescences, and Labeled Trees -/

/-- `groundedOutLaplacian hn W` equals the `(castPredIdx, castPredIdx)` principal submatrix of
`(completeDigraph (Fin n)).outLaplacianMatrix (Function.uncurry W)`. -/
theorem groundedOutLaplacian_eq_submatrix_outLaplacianMatrix {n : ℕ} (hn : 1 ≤ n)
    {K : Type*} [CommRing K] (W : Fin n → Fin n → K) :
    groundedOutLaplacian hn W =
      ((completeDigraph (Fin n)).outLaplacianMatrix
        (Function.uncurry W)).submatrix castPredIdx castPredIdx := by
  let G := completeDigraph (Fin n)
  ext i j
  simp only [groundedOutLaplacian_apply, Matrix.submatrix_apply,
    DirectedMultigraph.outLaplacianMatrix_apply]
  have hout : (∑ e ∈ G.outEdges (castPredIdx i), Function.uncurry W e) =
      outDeg W (castPredIdx i) := by
    rw [outDeg_apply]
    symm
    refine Finset.sum_bij (fun k _ ↦ (castPredIdx i, k)) ?_ ?_ ?_ ?_
    · intro k _
      rw [DirectedMultigraph.mem_outEdges]
      exact completeDigraph_src (castPredIdx i, k)
    · intro k₁ _ k₂ _ h
      exact (Prod.ext_iff.mp h).2
    · intro e he
      rw [DirectedMultigraph.mem_outEdges] at he
      have hsrc : e.1 = castPredIdx i :=
        (completeDigraph_src e).symm.trans he
      exact ⟨e.2, Finset.mem_univ _, Prod.ext hsrc.symm rfl⟩
    · intro k _
      rfl
  have hfilt :
      (G.outEdges (castPredIdx i)).filter (fun e ↦ G.tgt e = castPredIdx j) =
        {(castPredIdx i, castPredIdx j)} := by
    ext e
    rw [Finset.mem_filter, DirectedMultigraph.mem_outEdges, Finset.mem_singleton, Prod.ext_iff]
    have hsrc : G.src e = e.1 := completeDigraph_src e
    have htgt : G.tgt e = e.2 := completeDigraph_tgt e
    rw [hsrc, htgt]
  rw [hout, hfilt, Finset.sum_singleton, Function.uncurry_apply_pair]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : castPredIdx i ≠ castPredIdx j := fun h ↦ hij (castPredIdx_injective h)
    simp [hij, hij']

/-- The sum over `nPotentFinset hn` of `∏ i, W (castPredIdx i) (f (castPredIdx i))` equals
`(completeDigraph (Fin n)).arborescenceWeightSum (Function.uncurry W)` rooted at `lastIdx hn`. -/
theorem sum_nPotentFinset_eq_arborescenceWeightSum {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (W : Fin n → Fin n → K) :
    (∑ f ∈ nPotentFinset hn,
        ∏ i : Fin (n - 1), W (castPredIdx i) (f (castPredIdx i))) =
      (completeDigraph (Fin n)).arborescenceWeightSum
        (Function.uncurry W) (lastIdx hn) := by
  classical
  rw [DirectedMultigraph.arborescenceWeightSum_def]
  refine Finset.sum_bij
    (fun f hf ↦ (nPotentEquivInArborescence hn
      ⟨f, (mem_nPotentFinset hn f).mp hf⟩).1)
    (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (nPotentEquivInArborescence hn
        ⟨f, (mem_nPotentFinset hn f).mp hf⟩).2⟩)
    ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ heq
    have hsub :
        nPotentEquivInArborescence hn
            ⟨f₁, (mem_nPotentFinset hn f₁).mp hf₁⟩ =
          nPotentEquivInArborescence hn
            ⟨f₂, (mem_nPotentFinset hn f₂).mp hf₂⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val ((nPotentEquivInArborescence hn).injective hsub)
  · intro T hT
    have hT_arb := (Finset.mem_filter.mp hT).2
    let f_sub := (nPotentEquivInArborescence hn).symm ⟨T, hT_arb⟩
    refine ⟨f_sub.1, (mem_nPotentFinset hn f_sub.1).mpr f_sub.2, ?_⟩
    exact congrArg Subtype.val
      ((nPotentEquivInArborescence hn).apply_symm_apply ⟨T, hT_arb⟩)
  · intro f hf
    rw [nPotentEquivInArborescence_apply_val]
    have hinj :
        Set.InjOn (fun i : Fin (n - 1) ↦ (castPredIdx i, f (castPredIdx i)))
          (Finset.univ : Finset (Fin (n - 1))) := by
      intro i₁ _ i₂ _ h
      exact castPredIdx_injective (congrArg Prod.fst h)
    rw [Finset.prod_image hinj]
    rfl

/-- Bridge connecting `groundedOutLaplacian` directly to `DirectedMultigraph.arborescenceWeightSum`
on `completeDigraph (Fin n)` (Section 2.3, Theorem 2.12 and Footnote 5). -/
theorem det_groundedOutLaplacian_eq_arborescenceWeightSum {n : ℕ} (hn : 1 ≤ n) {K : Type*}
    [CommRing K] (W : Fin n → Fin n → K) :
    (groundedOutLaplacian hn W).det =
      (completeDigraph (Fin n)).arborescenceWeightSum
        (Function.uncurry W) (lastIdx hn) := by
  rw [det_groundedOutLaplacian hn W, sum_nPotentFinset_eq_arborescenceWeightSum hn W]

/-- Tree-sum form of Theorem 2.12 via `nPotentEquivTree`: expresses
`(groundedOutLaplacian hn W).det` as a sum over all labeled trees `T` on `Fin n`, with each tree
weighted along its unique paths oriented toward the root `lastIdx hn`. -/
theorem det_groundedOutLaplacian_eq_sum_trees {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (W : Fin n → Fin n → K) [Fintype {T : SimpleGraph (Fin n) // T.IsTree}] :
    (groundedOutLaplacian hn W).det =
      ∑ T : {T : SimpleGraph (Fin n) // T.IsTree},
        ∏ i : Fin (n - 1),
          W (castPredIdx i) (T.2.rootParent (lastIdx hn) (castPredIdx i)) := by
  rw [det_groundedOutLaplacian hn W]
  refine Finset.sum_bij
    (fun f hf ↦ nPotentEquivTree hn ⟨f, (mem_nPotentFinset hn f).mp hf⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ heq
    exact congrArg Subtype.val ((nPotentEquivTree hn).injective heq)
  · intro T _
    let f_sub := (nPotentEquivTree hn).symm T
    exact ⟨f_sub.1, (mem_nPotentFinset hn f_sub.1).mpr f_sub.2,
      (nPotentEquivTree hn).apply_symm_apply T⟩
  · intro f hf
    have hpar :
        ((nPotentEquivTree hn).symm
            (nPotentEquivTree hn
              ⟨f, (mem_nPotentFinset hn f).mp hf⟩)).1 = f :=
      congrArg Subtype.val
        ((nPotentEquivTree hn).symm_apply_apply
          ⟨f, (mem_nPotentFinset hn f).mp hf⟩)
    rw [nPotentEquivTree_symm_apply] at hpar
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hpar]

/-- Undirected edge-weight form of `det_groundedOutLaplacian_eq_sum_trees` when
`W : Fin n → Fin n → K` is symmetric (`W i j = W j i`), weighting each tree `T` by
`∏ e ∈ T.1.edgeFinsetClassical, SimpleGraph.sym2Weight W e`. -/
theorem det_groundedOutLaplacian_eq_sum_trees_symm {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (W : Fin n → Fin n → K) (hw : ∀ i j : Fin n, W i j = W j i)
    [Fintype {T : SimpleGraph (Fin n) // T.IsTree}] :
    (groundedOutLaplacian hn W).det =
      ∑ T : {T : SimpleGraph (Fin n) // T.IsTree},
        ∏ e ∈ T.1.edgeFinsetClassical, SimpleGraph.sym2Weight W e := by
  classical
  rw [det_groundedOutLaplacian hn W]
  refine Finset.sum_bij
    (fun f hf ↦ nPotentEquivTree hn ⟨f, (mem_nPotentFinset hn f).mp hf⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ heq
    exact congrArg Subtype.val ((nPotentEquivTree hn).injective heq)
  · intro T _
    let f_sub := (nPotentEquivTree hn).symm T
    exact ⟨f_sub.1, (mem_nPotentFinset hn f_sub.1).mpr f_sub.2,
      (nPotentEquivTree hn).apply_symm_apply T⟩
  · intro f hf
    let f_sub : {g : Fin n → Fin n // IsNPotent hn g} :=
      ⟨f, (mem_nPotentFinset hn f).mp hf⟩
    let T := nPotentEquivTree hn f_sub
    have hedge : T.1.edgeFinsetClassical =
        Finset.univ.image fun i : Fin (n - 1) ↦ s(castPredIdx i, f (castPredIdx i)) := by
      rw [SimpleGraph.edgeFinsetClassical_eq_edgeFinset,
        nPotentEquivTree_apply_edgeFinset hn f_sub]
    have hcard_T : T.1.edgeFinsetClassical.card + 1 = Fintype.card (Fin n) := by
      rw [SimpleGraph.edgeFinsetClassical_eq_edgeFinset]
      exact T.2.card_edgeFinset
    have hcard_img :
        (Finset.univ.image fun i : Fin (n - 1) ↦
          s(castPredIdx i, f (castPredIdx i))).card =
          (Finset.univ : Finset (Fin (n - 1))).card := by
      rw [← hedge, Finset.card_univ, Fintype.card_fin]
      rw [Fintype.card_fin] at hcard_T
      omega
    have hinj :
        Set.InjOn (fun i : Fin (n - 1) ↦ s(castPredIdx i, f (castPredIdx i)))
          (Finset.univ : Finset (Fin (n - 1))) :=
      Finset.card_image_iff.mp hcard_img
    rw [hedge, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (SimpleGraph.sym2Weight_mk_of_symm hw (castPredIdx i) (f (castPredIdx i))).symm

/-! ### 4. Concrete Joint Non-Vacuity Witnesses -/

/-- Concrete joint non-vacuity witness on `Fin 3` over `ℤ` for an asymmetric directed weight
matrix with nonzero diagonal loops (`W = ![![1, 2, 3], ![5, 4, 7], ![11, 13, 17]]`): exhibits
the `2 × 2` grounded Laplacian `![![5, -2], ![-5, 12]]` of determinant `50`, and verifies joint
agreement across `det_groundedOutLaplacian`, `arborescenceWeightSum`,
`DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum`, and the sum over
`{T : SimpleGraph (Fin 3) // T.IsTree}`. -/
theorem witness_mtt_fin3_int :
    let W : Fin 3 → Fin 3 → ℤ := fun i j ↦
      (![![1, 2, 3], ![5, 4, 7], ![11, 13, 17]] : Fin 3 → Fin 3 → ℤ) i j
    let hn : 1 ≤ 3 := by decide
    groundedOutLaplacian hn W = Matrix.of ![![5, -2], ![-5, 12]] ∧
      (groundedOutLaplacian hn W).det = 50 ∧
      (∑ f ∈ nPotentFinset hn,
        ∏ i : Fin 2, W (castPredIdx i) (f (castPredIdx i))) = 50 ∧
      (completeDigraph (Fin 3)).arborescenceWeightSum
        (Function.uncurry W) (lastIdx hn) = 50 ∧
      (((completeDigraph (Fin 3)).outLaplacianMatrix
        (Function.uncurry W)).submatrix
          (fun x : {v : Fin 3 // v ≠ lastIdx hn} ↦ x.1)
          (fun x : {v : Fin 3 // v ≠ lastIdx hn} ↦ x.1)).det = 50 ∧
      ∀ [Fintype {T : SimpleGraph (Fin 3) // T.IsTree}],
        (∑ T : {T : SimpleGraph (Fin 3) // T.IsTree},
          ∏ i : Fin 2, W (castPredIdx i)
            (T.2.rootParent (lastIdx hn) (castPredIdx i))) = 50 := by
  intro W hn
  have h0 : (castPredIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (by simp)
  have h1 : (castPredIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (by simp)
  have hL : groundedOutLaplacian hn W = Matrix.of ![![5, -2], ![-5, 12]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [groundedOutLaplacian_apply, outDeg_apply, Fin.sum_univ_three, h0, h1, W]
  have hdet : (groundedOutLaplacian hn W).det = 50 := by
    rw [hL, Matrix.det_fin_two]
    norm_num
  have hmtt :
      (∑ f ∈ nPotentFinset hn,
          ∏ i : Fin 2, W (castPredIdx i) (f (castPredIdx i))) = 50 :=
    (det_groundedOutLaplacian hn W).symm.trans hdet
  have harb :
      (completeDigraph (Fin 3)).arborescenceWeightSum
        (Function.uncurry W) (lastIdx hn) = 50 :=
    (det_groundedOutLaplacian_eq_arborescenceWeightSum hn W).symm.trans hdet
  have hsub_det :
      (((completeDigraph (Fin 3)).outLaplacianMatrix
        (Function.uncurry W)).submatrix
          (fun x : {v : Fin 3 // v ≠ lastIdx hn} ↦ x.1)
          (fun x : {v : Fin 3 // v ≠ lastIdx hn} ↦ x.1)).det = 50 := by
    rw [DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum]
    exact harb
  refine ⟨hL, hdet, hmtt, harb, hsub_det, fun [Fintype {T : SimpleGraph (Fin 3) // T.IsTree}] ↦ ?_⟩
  exact (det_groundedOutLaplacian_eq_sum_trees hn W).symm.trans hdet

/-- Concrete joint non-vacuity witness for `det_supergenMatrix` over the non-domain ring `ZMod 6`,
with `A = ![![1, 0, 2], ![0, 1, 3], ![1, 1, 2]]` (whose determinant `3` and entire last column
`(2, 3, 2)` are zero divisors in `ZMod 6`) and `B = ![![0, 1, 1], ![2, 0, 1], ![1, 2, 3]]`: both
sides of `det_supergenMatrix` equal `3 ≠ 0` in `ZMod 6`. -/
theorem witness_supergen_zmod6 :
    let A : Matrix (Fin 3) (Fin 3) (ZMod 6) := Matrix.of ![![1, 0, 2], ![0, 1, 3], ![1, 1, 2]]
    let B : Matrix (Fin 3) (Fin 3) (ZMod 6) := Matrix.of ![![0, 1, 1], ![2, 0, 1], ![1, 2, 3]]
    let hn : 2 ≤ 3 := by decide
    A.det = 3 ∧
      A.det ≠ 0 ∧
      (supergenMatrix hn A B).det = 3 ∧
      (supergenMatrix hn A B).det ≠ 0 ∧
      (∑ f ∈ (nPotentFinset (Nat.le_trans (by decide) hn)).attach,
        nPotentWeight f.1 B *
          nPotentAbut hn ((mem_nPotentFinset _ f.1).mp f.2) A) * A.det = 3 := by
  intro A B hn
  have hA_det : A.det = 3 := by
    rw [Matrix.det_fin_three]
    decide
  have hG :
      supergenMatrix hn A B = Matrix.of ![![3, 2], ![3, 3]] := by
    have hlast : lastIdx (Nat.le_trans (by decide) hn) = 2 := Fin.ext (by simp)
    have hpred : ∀ k : Fin 2,
        (castPredIdx k : Fin 3) = if k = 0 then 0 else 1 := fun k ↦ by
      fin_cases k <;> exact Fin.ext (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [supergenMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, hlast, hpred,
          A, B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        decide
  have hG_det : (supergenMatrix hn A B).det = 3 := by
    rw [hG, Matrix.det_fin_two]
    decide
  have hsum :
      (∑ f ∈ (nPotentFinset (Nat.le_trans (by decide) hn)).attach,
        nPotentWeight f.1 B *
          nPotentAbut hn ((mem_nPotentFinset _ f.1).mp f.2) A) * A.det = 3 :=
    (det_supergenMatrix hn A B).symm.trans hG_det
  exact ⟨hA_det, by rw [hA_det]; decide, hG_det, by rw [hG_det]; decide, hsum⟩

end Papers.arxiv_1606_08193
