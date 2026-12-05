module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akihiro Munemasa and Pritta Etriana Putri, "Transforming a matrix into a standard form",
arXiv:1610.07389 (v1), https://arxiv.org/abs/1610.07389. Original paper copyright (c) 2016
Akihiro Munemasa and Pritta Etriana Putri, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1610_07389.LemmaP1

/-!
# Lemma 2.2

Formalization of Lemma 2.2 from `arXiv:1610.07389v1` (Section 2, lines 279–328):
for any $A_1 \in T_0^{m \times n_1}$ and $A_2 \in T_0^{m \times n_2}$, there exist monomial
$T_0$-matrices $M_1 \in \mathbb{M}_m$ and $M_2 \in \mathbb{M}_{n_2}$ such that
$\begin{bmatrix} M_1 A_1 & M_1 A_2 M_2 \end{bmatrix}$ satisfies `(S1)` and `(S4)`, and
$M_1 A_2 M_2$ satisfies `(S2)` and `(S3)'`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1610_07389`:

- `lemma_P2`: Lemma 2.2 (`main.tex`, lines 279–328).

## Source correspondence

- `main.tex` (`arXiv:1610.07389v1`):
  - Section 2, Lemma 2.2 (lines 279–328): `lemma_P2`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1610_07389

variable {R : Type*} [CommRing R]

private lemma exists_monomial_col_onesZeros {T : Subgroup Rˣ} {m : ℕ} [DecidableEq R]
    {v : Fin m → R} (hv : ∀ i, v i ∈ unitSubgroupWithZero T) :
    ∃ M ∈ monomialTMatrices T m,
      ∀ i : Fin m, ∑ k : Fin m, M i k * v k =
        if (i : ℕ) < (Finset.univ.filter fun k : Fin m ↦ v k ≠ 0).card then 1 else 0 := by
  obtain ⟨τ, hτ⟩ := exists_perm_partition (fun k : Fin m ↦ v k ≠ 0)
  have hu_ex : ∀ i : Fin m, ∃ u : Rˣ, u ∈ T ∧ (v (τ i) ≠ 0 → (u : R) * v (τ i) = 1) := by
    intro i
    by_cases hvi : v (τ i) = 0
    · exact ⟨1, T.one_mem, fun hc ↦ (hc hvi).elim⟩
    · rcases exists_unit_of_mem_unitSubgroupWithZero_of_ne_zero (hv (τ i)) hvi with ⟨u, huT, hui⟩
      refine ⟨u⁻¹, T.inv_mem huT, fun _ ↦ ?_⟩
      rw [← hui, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  choose u huT huv using hu_ex
  let M : Matrix (Fin m) (Fin m) R := monomialMatrix τ u
  refine ⟨M, monomialMatrix_mem_monomialTMatrices τ huT, fun i ↦ ?_⟩
  have hsum : ∑ k : Fin m, M i k * v k = (u i : R) * v (τ i) := by
    have hcol : ∑ k : Fin m, M i k * v k =
        (M * Matrix.of fun k (_ : Fin 1) ↦ v k) i 0 := rfl
    rw [hcol, monomialMatrix_mul_apply]
    rfl
  rw [hsum]
  by_cases hlt : (i : ℕ) < (Finset.univ.filter fun k : Fin m ↦ v k ≠ 0).card
  · simp only [hlt, ↓reduceIte]
    exact huv i ((hτ i).mpr hlt)
  · simp only [hlt, ↓reduceIte]
    have hv0 : v (τ i) = 0 := not_not.mp fun hne ↦ hlt ((hτ i).mp hne)
    rw [hv0, mul_zero]

private lemma card_row_support_monomial_mul_le {T : Subgroup Rˣ} {m n r : ℕ} [DecidableEq R]
    {M : Matrix (Fin m) (Fin m) R} {A : Matrix (Fin m) (Fin n) R}
    (hM : M ∈ monomialTMatrices T m)
    (hcard : ∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card ≤ r)
    (i : Fin m) :
    (Finset.univ.filter fun j : Fin n ↦ (M * A) i j ≠ 0).card ≤ r := by
  rcases hM with ⟨σ, u, _, hMe⟩
  have hMeq : M = monomialMatrix σ u := Matrix.ext hMe
  rw [hMeq]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ (monomialMatrix σ u * A) i j ≠ 0) ⊆
      (Finset.univ.filter fun j : Fin n ↦ A (σ i) j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, monomialMatrix_mul_apply] at hj ⊢
    intro h0
    exact hj (by rw [h0, mul_zero])
  exact (Finset.card_le_card hsub).trans (hcard (σ i))

private lemma no_zero_col_of_monomial_mul {T : Subgroup Rˣ} {m t : ℕ}
    {P : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin m) (Fin t) R} {M : Matrix (Fin t) (Fin t) R}
    (hP : P ∈ permMatrices R m) (hM : M ∈ monomialTMatrices T t)
    (hB : ∀ j : Fin t, ∃ i : Fin m, B i j ≠ 0) :
    ∀ j : Fin t, ∃ i : Fin m, (P * B * M) i j ≠ 0 := by
  rcases hP with ⟨σ, rfl⟩
  rcases hM with ⟨τ, u, _, hMe⟩
  have hMeq : M = monomialMatrix τ u := Matrix.ext hMe
  rw [hMeq]
  intro j
  rcases hB (τ.symm j) with ⟨i, hi⟩
  refine ⟨σ.symm i, ?_⟩
  rw [mul_monomialMatrix_apply, permMatrix_mul_apply, Equiv.apply_symm_apply]
  intro h0
  have hmul : B i (τ.symm j) * (u (τ.symm j) : R) * ((u (τ.symm j))⁻¹ : Rˣ) =
      0 * ((u (τ.symm j))⁻¹ : Rˣ) :=
    congrArg (fun x : R ↦ x * ((u (τ.symm j))⁻¹ : Rˣ)) h0
  simp only [zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
  exact hi hmul

private lemma rowLexLE_of_colCast {T : Subgroup Rˣ} [LinearOrder (TZero T)] {a b : ℕ}
    (h : a = b) {u₁ u₂ : Fin a → R} {v₁ v₂ : Fin b → R}
    (hu : ∀ j : Fin a, u₁ j = v₁ (finCongr h j))
    (hv : ∀ j : Fin a, u₂ j = v₂ (finCongr h j))
    (hle : RowLexLE T v₁ v₂) :
    RowLexLE T u₁ u₂ := by
  rcases hle with ⟨k, hpre, ha, hb, hlt⟩ | heq
  · left
    let k' : Fin a := finCongr h.symm k
    have hk_eq : finCongr h k' = k := by simp [k']
    have hval1 : u₁ k' = v₁ k := by rw [hu k', hk_eq]
    have hval2 : u₂ k' = v₂ k := by rw [hv k', hk_eq]
    refine ⟨k', fun j hj ↦ ?_, hval1.symm ▸ ha, hval2.symm ▸ hb, ?_⟩
    · rw [hu j, hv j]
      exact hpre (finCongr h j) (Fin.lt_def.mpr (Fin.lt_def.mp hj))
    · have heq1 : TZero.mk (u₁ k') (hval1.symm ▸ ha) = TZero.mk (v₁ k) ha := TZero.ext hval1
      have heq2 : TZero.mk (u₂ k') (hval2.symm ▸ hb) = TZero.mk (v₂ k) hb := TZero.ext hval2
      rw [heq1, heq2]
      exact hlt
  · right
    funext j
    rw [hu j, hv j]
    exact congrFun heq (finCongr h j)

private lemma rowLexLT_of_col_one_zero {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {n : ℕ} {a b : Fin n → R} (k : Fin n)
    (hpre : ∀ j : Fin n, j < k → a j = b j)
    (ha : a k = 1) (hb : b k = 0) (hnt : Nontrivial R) :
    RowLexLT T a b := by
  refine ⟨k, hpre, ha ▸ one_mem_unitSubgroupWithZero T, hb ▸ zero_mem_unitSubgroupWithZero T, ?_⟩
  have h1 : TZero.mk (a k) (ha ▸ one_mem_unitSubgroupWithZero T) = (1 : TZero T) := TZero.ext ha
  have h0 : TZero.mk (b k) (hb ▸ zero_mem_unitSubgroupWithZero T) = (0 : TZero T) := TZero.ext hb
  rw [h1, h0]
  exact hord.one_lt_of_ne_one (TZero.one_ne_zero T).symm

private lemma lemma_P2_aux {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) :
    ∀ m : ℕ, ∀ (n₁ n₂ : ℕ) (A₁ : Matrix (Fin m) (Fin n₁) R)
      (A₂ : Matrix (Fin m) (Fin n₂) R),
      A₁ ∈ tZeroMatrices T m n₁ → A₂ ∈ tZeroMatrices T m n₂ →
      ∃ M₁ ∈ monomialTMatrices T m, ∃ M₂ ∈ monomialTMatrices T n₂,
        HasRowFirstNonzeroOne (hcat (M₁ * A₁) (M₁ * A₂ * M₂)) ∧
        HasRowsLexOrdered T (hcat (M₁ * A₁) (M₁ * A₂ * M₂)) ∧
        HasColFirstNonzeroOne (M₁ * A₂ * M₂) ∧
        HasFirstNonzeroRowOnesZeros (M₁ * A₂ * M₂) := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n₁ n₂ A₁ A₂ hA₁ hA₂
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨1, one_mem_monomialTMatrices T 0, 1, one_mem_monomialTMatrices T n₂,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ i ↦ i.elim0, fun i ↦ i.elim0⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hA₁0 : A₁ = 0
    · -- Case 1: A₁ = 0 (covers n₁ = 0 as well)
      subst hA₁0
      by_cases hA₂0 : A₂ = 0
      · subst hA₂0
        refine ⟨1, one_mem_monomialTMatrices T m, 1, one_mem_monomialTMatrices T n₂, ?_, ?_, ?_, ?_⟩
        · intro i j hne _
          cases j using Fin.addCases <;> simp at hne
        · intro i₁ i₂ _
          right
          funext j
          cases j using Fin.addCases <;> simp
        · intro j i hne _; simp at hne
        · intro i hne _; exact (hne (by funext j; simp)).elim
      · -- A₂ ≠ 0, so Nontrivial R and 0 < n₂
        have hnt : Nontrivial R := by
          by_contra hsub
          have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hsub
          exact hA₂0 (Subsingleton.elim _ _)
        have hn₂_pos : 0 < n₂ := by
          by_contra hn0
          have hn : n₂ = 0 := Nat.eq_zero_of_not_pos hn0
          subst hn
          apply hA₂0
          ext _ j
          exact j.elim0
        -- Sufficient to normalize A₂ alone into (S1), (S4), (S2), (S3)'
        suffices hA₂_goal : ∃ M₁ ∈ monomialTMatrices T m, ∃ M₂ ∈ monomialTMatrices T n₂,
            HasRowFirstNonzeroOne (M₁ * A₂ * M₂) ∧
            HasRowsLexOrdered T (M₁ * A₂ * M₂) ∧
            HasColFirstNonzeroOne (M₁ * A₂ * M₂) ∧
            HasFirstNonzeroRowOnesZeros (M₁ * A₂ * M₂) by
          rcases hA₂_goal with ⟨M₁, hM₁, M₂, hM₂, hS1, hS4, hS2, hS3'⟩
          refine ⟨M₁, hM₁, M₂, hM₂, ?_, ?_, hS2, hS3'⟩
          · rw [Matrix.mul_zero]
            exact hasRowFirstNonzeroOne_hcat_zero_left hS1
          · rw [Matrix.mul_zero]
            exact hasRowsLexOrdered_hcat_zero_left hS4
        -- Step 1: Pick a row i₀ of A₂ with maximum support size r ≥ 1
        let suppCard : Fin m → ℕ :=
          fun i ↦ (Finset.univ.filter fun j : Fin n₂ ↦ A₂ i j ≠ 0).card
        have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ suppCard huniv_ne
        let r : ℕ := suppCard i₀
        have hr_pos : 0 < r := by
          have hex : ∃ (i : Fin m) (j : Fin n₂), A₂ i j ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hA₂0 (Matrix.ext hall)
          rcases hex with ⟨i, j, hij⟩
          have hpos_i : 0 < suppCard i := Finset.card_pos.mpr ⟨j, by simp [hij]⟩
          exact Nat.lt_of_lt_of_le hpos_i (hi₀_max i (Finset.mem_univ i))
        have hr_le : r ≤ n₂ := by
          simpa [r, suppCard] using
            Finset.card_le_univ (Finset.univ.filter fun j : Fin n₂ ↦ A₂ i₀ j ≠ 0)
        -- Swap row i₀ to row 0 and normalize row 0 to r ones followed by zeros
        let P_row0 : Matrix (Fin m) (Fin m) R :=
          (Equiv.swap (⟨0, hm_pos⟩ : Fin m) i₀).permMatrix R
        have hP_row0 : P_row0 ∈ permMatrices R m := permMatrix_mem_permMatrices _
        obtain ⟨M_col0, hM_col0, hrow_i₀⟩ :=
          exists_monomial_row_onesZeros (T := T) (fun j ↦ hA₂ i₀ j)
        let X₁ : Matrix (Fin m) (Fin n₂) R := P_row0 * A₂ * M_col0
        have hX₁_mem : X₁ ∈ tZeroMatrices T m n₂ :=
          mul_mem_tZeroMatrices_right
            (mul_mem_tZeroMatrices_left (permMatrices_subset_monomialTMatrices T m hP_row0) hA₂)
            hM_col0
        have hX₁_row0 : ∀ j : Fin n₂, X₁ ⟨0, hm_pos⟩ j = if (j : ℕ) < r then 1 else 0 := by
          intro j
          have hmul : X₁ ⟨0, hm_pos⟩ j = (A₂ * M_col0) i₀ j := by
            simp only [X₁, P_row0, Matrix.mul_assoc, permMatrix_mul_apply, Equiv.swap_apply_left]
          rw [hmul]
          simpa [Matrix.mul_apply, r, suppCard] using hrow_i₀ j
        have hX₁_card : ∀ i : Fin m, (Finset.univ.filter fun j : Fin n₂ ↦ X₁ i j ≠ 0).card ≤ r := by
          intro i
          rw [show X₁ = P_row0 * (A₂ * M_col0) by simp [X₁, Matrix.mul_assoc]]
          refine card_row_support_monomial_mul_le
            (permMatrices_subset_monomialTMatrices T m hP_row0) (fun k ↦ ?_) i
          rw [card_row_support_mul_monomial hM_col0 k]
          exact hi₀_max k (Finset.mem_univ k)
        -- Step 2: Normalize column 0 on rows 1..m-1 while fixing row 0
        let m_rest : ℕ := m - 1
        have hm_split1 : 1 + m_rest = m := by omega
        let eR1 : Fin (1 + m_rest) ≃ Fin m := finCongr hm_split1
        let col0_rest : Fin m_rest → R := fun i ↦ X₁ (eR1 (Fin.natAdd 1 i)) ⟨0, hn₂_pos⟩
        have hcol0_mem : ∀ i, col0_rest i ∈ unitSubgroupWithZero T :=
          fun i ↦ hX₁_mem (eR1 (Fin.natAdd 1 i)) ⟨0, hn₂_pos⟩
        obtain ⟨N_rest, hN_rest, hN_col0⟩ := exists_monomial_col_onesZeros (T := T) hcol0_mem
        let m₁ : ℕ := (Finset.univ.filter fun i : Fin m_rest ↦ col0_rest i ≠ 0).card
        have hm₁_le : m₁ ≤ m_rest := by
          simpa [m₁] using
            Finset.card_le_univ (Finset.univ.filter fun i : Fin m_rest ↦ col0_rest i ≠ 0)
        let m₂ : ℕ := m_rest - m₁
        have hm_rest_add : m₁ + m₂ = m_rest := Nat.add_sub_cancel' hm₁_le
        have hm₂_lt : m₂ < m := by omega
        let M_row1_blk : Matrix (Fin (1 + m_rest)) (Fin (1 + m_rest)) R :=
          blockDiag (1 : Matrix (Fin 1) (Fin 1) R) N_rest
        let M_row1 : Matrix (Fin m) (Fin m) R := Matrix.reindex eR1 eR1 M_row1_blk
        have hM_row1 : M_row1 ∈ monomialTMatrices T m :=
          monomialTMatrices_cast hm_split1
            (blockDiag_mem_monomialTMatrices (one_mem_monomialTMatrices T 1) hN_rest)
        let X₂ : Matrix (Fin m) (Fin n₂) R := M_row1 * X₁
        have hX₂_mem : X₂ ∈ tZeroMatrices T m n₂ :=
          mul_mem_tZeroMatrices_left hM_row1 hX₁_mem
        have hX₂_card : ∀ i : Fin m, (Finset.univ.filter fun j : Fin n₂ ↦ X₂ i j ≠ 0).card ≤ r :=
          card_row_support_monomial_mul_le hM_row1 hX₁_card
        have hX₂_row0 : ∀ j : Fin n₂, X₂ ⟨0, hm_pos⟩ j = if (j : ℕ) < r then 1 else 0 := by
          intro j
          have h0eq : (⟨0, hm_pos⟩ : Fin m) = eR1 (Fin.castAdd m_rest 0) := by ext; rfl
          rw [show X₂ ⟨0, hm_pos⟩ j = (M_row1 * X₁) (eR1 (Fin.castAdd m_rest 0)) j by rw [← h0eq]]
          rw [Matrix.mul_apply, ← Equiv.sum_comp eR1, Fin.sum_univ_add]
          simp only [M_row1, M_row1_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, blockDiag_apply_castAdd_castAdd,
            blockDiag_apply_castAdd_natAdd, zero_mul, Finset.sum_const_zero, add_zero,
            Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]
          rw [← h0eq]
          exact hX₁_row0 j
        have hX₂_col0_rest : ∀ i : Fin m_rest,
            X₂ (eR1 (Fin.natAdd 1 i)) ⟨0, hn₂_pos⟩ = if (i : ℕ) < m₁ then 1 else 0 := by
          intro i
          rw [show X₂ (eR1 (Fin.natAdd 1 i)) ⟨0, hn₂_pos⟩ =
              (M_row1 * X₁) (eR1 (Fin.natAdd 1 i)) ⟨0, hn₂_pos⟩ from rfl]
          rw [Matrix.mul_apply, ← Equiv.sum_comp eR1, Fin.sum_univ_add]
          simp only [M_row1, M_row1_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, blockDiag_apply_natAdd_castAdd,
            blockDiag_apply_natAdd_natAdd, zero_mul, Finset.sum_const_zero, zero_add]
          exact hN_col0 i
        -- Step 3: Partition columns r..n₂-1 according to whether nonzero in rows 1..m₁
        let n_tail : ℕ := n₂ - r
        have hn₂_split1 : r + n_tail = n₂ := Nat.add_sub_cancel' hr_le
        let eC1 : Fin (r + n_tail) ≃ Fin n₂ := finCongr hn₂_split1
        let eR_mid : Fin (m₁ + m₂) ≃ Fin m_rest := finCongr hm_rest_add
        let colNonzeroMid : Fin n_tail → Prop :=
          fun j ↦ ∃ i : Fin m₁, X₂ (eR1 (Fin.natAdd 1 (eR_mid (Fin.castAdd m₂ i))))
            (eC1 (Fin.natAdd r j)) ≠ 0
        obtain ⟨τ_col, hτ_col⟩ := exists_perm_partition colNonzeroMid
        let t : ℕ := (Finset.univ.filter colNonzeroMid).card
        have ht_le : t ≤ n_tail := by
          simpa [t] using Finset.card_le_univ (Finset.univ.filter colNonzeroMid)
        let n₂' : ℕ := n_tail - t
        have hn_tail_add : t + n₂' = n_tail := Nat.add_sub_cancel' ht_le
        let P_col_blk : Matrix (Fin (r + n_tail)) (Fin (r + n_tail)) R :=
          blockDiag (1 : Matrix (Fin r) (Fin r) R) (Equiv.Perm.permMatrix R τ_col.symm)
        let P_col : Matrix (Fin n₂) (Fin n₂) R := Matrix.reindex eC1 eC1 P_col_blk
        have hP_col : P_col ∈ permMatrices R n₂ :=
          permMatrices_cast hn₂_split1
            (blockDiag_mem_permMatrices (one_mem_permMatrices r) (permMatrix_mem_permMatrices _))
        let X₃ : Matrix (Fin m) (Fin n₂) R := X₂ * P_col
        have hX₃_mem : X₃ ∈ tZeroMatrices T m n₂ :=
          mul_mem_tZeroMatrices_right hX₂_mem
            (permMatrices_subset_monomialTMatrices T n₂ hP_col)
        have hX₃_card : ∀ i : Fin m, (Finset.univ.filter fun j : Fin n₂ ↦ X₃ i j ≠ 0).card ≤ r := by
          intro i
          rw [card_row_support_mul_monomial (permMatrices_subset_monomialTMatrices T n₂ hP_col) i]
          exact hX₂_card i
        have hX₃_left : ∀ (i : Fin m) (j : Fin r),
            X₃ i (eC1 (Fin.castAdd n_tail j)) = X₂ i (eC1 (Fin.castAdd n_tail j)) := by
          intro i j
          rw [show X₃ i _ = (X₂ * P_col) i _ from rfl, Matrix.mul_apply, ← Equiv.sum_comp eC1,
            Fin.sum_univ_add]
          have hright0 : ∑ x : Fin n_tail, X₂ i (eC1 (Fin.natAdd r x)) *
              P_col (eC1 (Fin.natAdd r x)) (eC1 (Fin.castAdd n_tail j)) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp [P_col, P_col_blk]
          rw [hright0, add_zero]
          have hterm : ∀ x : Fin r, X₂ i (eC1 (Fin.castAdd n_tail x)) *
              P_col (eC1 (Fin.castAdd n_tail x)) (eC1 (Fin.castAdd n_tail j)) =
              X₂ i (eC1 (Fin.castAdd n_tail x)) * (1 : Matrix (Fin r) (Fin r) R) x j := fun x ↦ by
            simp only [P_col, P_col_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_apply_apply, blockDiag_apply_castAdd_castAdd]
          simp_rw [hterm]
          simp [Matrix.one_apply]
        have hX₃_right : ∀ (i : Fin m) (j : Fin n_tail),
            X₃ i (eC1 (Fin.natAdd r j)) = X₂ i (eC1 (Fin.natAdd r (τ_col j))) := by
          intro i j
          rw [show X₃ i _ = (X₂ * P_col) i _ from rfl, Matrix.mul_apply, ← Equiv.sum_comp eC1,
            Fin.sum_univ_add]
          have hleft0 : ∑ x : Fin r, X₂ i (eC1 (Fin.castAdd n_tail x)) *
              P_col (eC1 (Fin.castAdd n_tail x)) (eC1 (Fin.natAdd r j)) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp [P_col, P_col_blk]
          rw [hleft0, zero_add]
          have hterm : ∀ x : Fin n_tail, X₂ i (eC1 (Fin.natAdd r x)) *
              P_col (eC1 (Fin.natAdd r x)) (eC1 (Fin.natAdd r j)) =
              X₂ i (eC1 (Fin.natAdd r x)) * (Equiv.Perm.permMatrix R τ_col.symm) x j := fun x ↦ by
            simp only [P_col, P_col_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_apply_apply, blockDiag_apply_natAdd_natAdd]
          simp_rw [hterm]
          have hmul := mul_permMatrix_apply
            (Matrix.of fun (_ : Fin 1) (x : Fin n_tail) ↦ X₂ i (eC1 (Fin.natAdd r x)))
            τ_col.symm 0 j
          simpa [Matrix.mul_apply] using hmul
        have hX₃_row0 : ∀ j : Fin n₂, X₃ ⟨0, hm_pos⟩ j = if (j : ℕ) < r then 1 else 0 := by
          intro j
          by_cases hj : (j : ℕ) < r
          · let j' : Fin r := ⟨j.val, hj⟩
            have hj_eq : j = eC1 (Fin.castAdd n_tail j') := by ext; rfl
            rw [hj_eq, hX₃_left, hX₂_row0]
          · let j' : Fin n_tail := ⟨j.val - r, by omega⟩
            have hj_eq : j = eC1 (Fin.natAdd r j') := by ext; simp [eC1, j']; omega
            rw [hj_eq, hX₃_right, hX₂_row0]
            simp [eC1]
        have hX₃_col0 : ∀ i : Fin m, X₃ i ⟨0, hn₂_pos⟩ = X₂ i ⟨0, hn₂_pos⟩ := by
          intro i
          have h0 : (⟨0, hn₂_pos⟩ : Fin n₂) = eC1 (Fin.castAdd n_tail ⟨0, hr_pos⟩) := by ext; rfl
          rw [h0, hX₃_left]
        -- Extract blocks of X₃: rows split 1 + m₁ + m₂, cols split 1 + (r - 1) + t + n₂'
        let r₁ : ℕ := r - 1
        have hr_split : 1 + r₁ = r := by omega
        let eC_r : Fin (1 + r₁) ≃ Fin r := finCongr hr_split
        let eC_tail : Fin (t + n₂') ≃ Fin n_tail := finCongr hn_tail_add
        let rowMid : Fin m₁ → Fin m := fun i ↦ eR1 (Fin.natAdd 1 (eR_mid (Fin.castAdd m₂ i)))
        let rowBot : Fin m₂ → Fin m := fun i ↦ eR1 (Fin.natAdd 1 (eR_mid (Fin.natAdd m₁ i)))
        let colR1 : Fin r₁ → Fin n₂ := fun j ↦ eC1 (Fin.castAdd n_tail (eC_r (Fin.natAdd 1 j)))
        let colT : Fin t → Fin n₂ := fun j ↦ eC1 (Fin.natAdd r (eC_tail (Fin.castAdd n₂' j)))
        let colN2' : Fin n₂' → Fin n₂ := fun j ↦ eC1 (Fin.natAdd r (eC_tail (Fin.natAdd t j)))
        let B₁ : Matrix (Fin m₁) (Fin r₁) R := Matrix.of fun i j ↦ X₃ (rowMid i) (colR1 j)
        let B₂ : Matrix (Fin m₁) (Fin t) R := Matrix.of fun i j ↦ X₃ (rowMid i) (colT j)
        let C₁₁ : Matrix (Fin m₂) (Fin r₁) R := Matrix.of fun i j ↦ X₃ (rowBot i) (colR1 j)
        let C₁₂ : Matrix (Fin m₂) (Fin t) R := Matrix.of fun i j ↦ X₃ (rowBot i) (colT j)
        let C₂ : Matrix (Fin m₂) (Fin n₂') R := Matrix.of fun i j ↦ X₃ (rowBot i) (colN2' j)
        have hB₁_mem : B₁ ∈ tZeroMatrices T m₁ r₁ := fun i j ↦ hX₃_mem _ _
        have hB₂_mem : B₂ ∈ tZeroMatrices T m₁ t := fun i j ↦ hX₃_mem _ _
        have hC₁₁_mem : C₁₁ ∈ tZeroMatrices T m₂ r₁ := fun i j ↦ hX₃_mem _ _
        have hC₁₂_mem : C₁₂ ∈ tZeroMatrices T m₂ t := fun i j ↦ hX₃_mem _ _
        have hC₂_mem : C₂ ∈ tZeroMatrices T m₂ n₂' := fun i j ↦ hX₃_mem _ _
        have hB₂_no_zero_col : ∀ j : Fin t, ∃ i : Fin m₁, B₂ i j ≠ 0 := by
          intro j
          have hj_lt : (eC_tail (Fin.castAdd n₂' j) : ℕ) < t := by simp [eC_tail]
          rcases (hτ_col (eC_tail (Fin.castAdd n₂' j))).mpr hj_lt with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          change X₃ (rowMid i) (colT j) ≠ 0
          rw [show colT j = eC1 (Fin.natAdd r (eC_tail (Fin.castAdd n₂' j))) from rfl, hX₃_right]
          exact hi
        have hmid_colN2'_zero : ∀ (i : Fin m₁) (j : Fin n₂'), X₃ (rowMid i) (colN2' j) = 0 := by
          intro i j
          rw [show colN2' j = eC1 (Fin.natAdd r (eC_tail (Fin.natAdd t j))) from rfl, hX₃_right]
          by_contra hne
          have hlt := (hτ_col (eC_tail (Fin.natAdd t j))).mp ⟨i, hne⟩
          have hge : t ≤ (eC_tail (Fin.natAdd t j) : ℕ) := by simp [eC_tail]
          omega
        -- Step 4: Apply Lemma 2.1 to (B₁, B₂)
        obtain ⟨P, hP, M, hM, hS2_B₂, _, hS4_B⟩ := lemma_P1 hord hB₁_mem hB₂_mem
        -- Step 5: Apply IH (m₂ < m) to (C₁', C₂) where C₁' = hcat C₁₁ (C₁₂ * M)
        let C₁' : Matrix (Fin m₂) (Fin (r₁ + t)) R := hcat C₁₁ (C₁₂ * M)
        have hC₁'_mem : C₁' ∈ tZeroMatrices T m₂ (r₁ + t) :=
          hcat_mem_tZeroMatrices_iff.mpr ⟨hC₁₁_mem, mul_mem_tZeroMatrices_right hC₁₂_mem hM⟩
        obtain ⟨M₁', hM₁', M₂', hM₂', hS1_C, hS4_C, hS2_C, _⟩ :=
          ih m₂ hm₂_lt (r₁ + t) n₂' C₁' C₂ hC₁'_mem hC₂_mem
        -- Step 6: Assemble L ∈ 𝕄_m and R_mat ∈ 𝕄_{n₂}
        let L_rest : Matrix (Fin m_rest) (Fin m_rest) R :=
          Matrix.reindex eR_mid eR_mid (blockDiag P M₁')
        have hL_rest : L_rest ∈ monomialTMatrices T m_rest :=
          monomialTMatrices_cast hm_rest_add
            (blockDiag_mem_monomialTMatrices (permMatrices_subset_monomialTMatrices T m₁ hP) hM₁')
        let L : Matrix (Fin m) (Fin m) R :=
          Matrix.reindex eR1 eR1 (blockDiag (1 : Matrix (Fin 1) (Fin 1) R) L_rest)
        have hL : L ∈ monomialTMatrices T m :=
          monomialTMatrices_cast hm_split1
            (blockDiag_mem_monomialTMatrices (one_mem_monomialTMatrices T 1) hL_rest)
        let R_tail : Matrix (Fin n_tail) (Fin n_tail) R :=
          Matrix.reindex eC_tail eC_tail (blockDiag M M₂')
        have hR_tail : R_tail ∈ monomialTMatrices T n_tail :=
          monomialTMatrices_cast hn_tail_add (blockDiag_mem_monomialTMatrices hM hM₂')
        let R_mat : Matrix (Fin n₂) (Fin n₂) R :=
          Matrix.reindex eC1 eC1 (blockDiag (1 : Matrix (Fin r) (Fin r) R) R_tail)
        have hR_mat : R_mat ∈ monomialTMatrices T n₂ :=
          monomialTMatrices_cast hn₂_split1
            (blockDiag_mem_monomialTMatrices (one_mem_monomialTMatrices T r) hR_tail)
        let M₁_fin : Matrix (Fin m) (Fin m) R := L * (M_row1 * P_row0)
        let M₂_fin : Matrix (Fin n₂) (Fin n₂) R := M_col0 * (P_col * R_mat)
        have hM₁_fin : M₁_fin ∈ monomialTMatrices T m :=
          mul_mem_monomialTMatrices hL
            (mul_mem_monomialTMatrices hM_row1 (permMatrices_subset_monomialTMatrices T m hP_row0))
        have hM₂_fin : M₂_fin ∈ monomialTMatrices T n₂ :=
          mul_mem_monomialTMatrices hM_col0
            (mul_mem_monomialTMatrices (permMatrices_subset_monomialTMatrices T n₂ hP_col) hR_mat)
        let Y : Matrix (Fin m) (Fin n₂) R := L * X₃ * R_mat
        have hY_eq : M₁_fin * A₂ * M₂_fin = Y := by
          simp only [Y, M₁_fin, M₂_fin, X₃, X₂, X₁, Matrix.mul_assoc]
        have hY_mem : Y ∈ tZeroMatrices T m n₂ :=
          mul_mem_tZeroMatrices_right (mul_mem_tZeroMatrices_left hL hX₃_mem) hR_mat
        have hY_card : ∀ i : Fin m, (Finset.univ.filter fun j : Fin n₂ ↦ Y i j ≠ 0).card ≤ r := by
          intro i
          rw [show Y = (L * X₃) * R_mat from rfl, card_row_support_mul_monomial hR_mat i]
          exact card_row_support_monomial_mul_le hL hX₃_card i
        -- Compute block entries of L * X₃ and Y = L * X₃ * R_mat
        have hLX₃_row0 : ∀ j : Fin n₂, (L * X₃) ⟨0, hm_pos⟩ j = X₃ ⟨0, hm_pos⟩ j := by
          intro j
          have h0eq : (⟨0, hm_pos⟩ : Fin m) = eR1 (Fin.castAdd m_rest 0) := by ext; rfl
          rw [h0eq, Matrix.mul_apply, ← Equiv.sum_comp eR1, Fin.sum_univ_add]
          simp [L, Matrix.one_apply]
        have hLX₃_mid : ∀ (i : Fin m₁) (j : Fin n₂),
            (L * X₃) (rowMid i) j = ∑ k : Fin m₁, P i k * X₃ (rowMid k) j := by
          intro i j
          rw [Matrix.mul_apply, ← Equiv.sum_comp eR1, Fin.sum_univ_add]
          have htop0 : ∑ x : Fin 1, L (rowMid i) (eR1 (Fin.castAdd m_rest x)) *
              X₃ (eR1 (Fin.castAdd m_rest x)) j = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp [L, rowMid]
          rw [htop0, zero_add, ← Equiv.sum_comp eR_mid, Fin.sum_univ_add]
          have hbot0 : ∑ k : Fin m₂, L (rowMid i) (rowBot k) * X₃ (rowBot k) j = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [L, L_rest, rowMid, rowBot]
          rw [hbot0, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          simp [L, L_rest, rowMid]
        have hLX₃_bot : ∀ (i : Fin m₂) (j : Fin n₂),
            (L * X₃) (rowBot i) j = ∑ k : Fin m₂, M₁' i k * X₃ (rowBot k) j := by
          intro i j
          rw [Matrix.mul_apply, ← Equiv.sum_comp eR1, Fin.sum_univ_add]
          have htop0 : ∑ x : Fin 1, L (rowBot i) (eR1 (Fin.castAdd m_rest x)) *
              X₃ (eR1 (Fin.castAdd m_rest x)) j = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp [L, rowBot]
          rw [htop0, zero_add, ← Equiv.sum_comp eR_mid, Fin.sum_univ_add]
          have hmid0 : ∑ k : Fin m₁, L (rowBot i) (rowMid k) * X₃ (rowMid k) j = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [L, L_rest, rowMid, rowBot]
          rw [hmid0, zero_add]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          simp [L, L_rest, rowBot]
        have hY_left : ∀ (i : Fin m) (j : Fin r),
            Y i (eC1 (Fin.castAdd n_tail j)) = (L * X₃) i (eC1 (Fin.castAdd n_tail j)) := by
          intro i j
          rw [show Y i _ = (L * X₃ * R_mat) i _ from rfl, Matrix.mul_apply, ← Equiv.sum_comp eC1,
            Fin.sum_univ_add]
          have hright0 : ∑ x : Fin n_tail, (L * X₃) i (eC1 (Fin.natAdd r x)) *
              R_mat (eC1 (Fin.natAdd r x)) (eC1 (Fin.castAdd n_tail j)) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp [R_mat]
          rw [hright0, add_zero]
          have hterm : ∀ x : Fin r, (L * X₃) i (eC1 (Fin.castAdd n_tail x)) *
              R_mat (eC1 (Fin.castAdd n_tail x)) (eC1 (Fin.castAdd n_tail j)) =
              (L * X₃) i (eC1 (Fin.castAdd n_tail x)) * (1 : Matrix (Fin r) (Fin r) R) x j :=
            fun x ↦ by
              simp only [R_mat, Matrix.reindex_apply, Matrix.submatrix_apply,
                Equiv.symm_apply_apply, blockDiag_apply_castAdd_castAdd]
          simp_rw [hterm]
          simp [Matrix.one_apply]
        have hY_colT : ∀ (i : Fin m) (j : Fin t),
            Y i (colT j) = ∑ k : Fin t, (L * X₃) i (colT k) * M k j := by
          intro i j
          rw [show Y i _ = (L * X₃ * R_mat) i _ from rfl, Matrix.mul_apply, ← Equiv.sum_comp eC1,
            Fin.sum_univ_add]
          have hleft0 : ∑ x : Fin r, (L * X₃) i (eC1 (Fin.castAdd n_tail x)) *
              R_mat (eC1 (Fin.castAdd n_tail x)) (colT j) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp [R_mat, colT]
          rw [hleft0, zero_add, ← Equiv.sum_comp eC_tail, Fin.sum_univ_add]
          have hright0 : ∑ k : Fin n₂', (L * X₃) i (colN2' k) * R_mat (colN2' k) (colT j) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [R_mat, R_tail, colN2', colT]
          rw [hright0, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          simp [R_mat, R_tail, colT]
        have hY_colN2' : ∀ (i : Fin m) (j : Fin n₂'),
            Y i (colN2' j) = ∑ k : Fin n₂', (L * X₃) i (colN2' k) * M₂' k j := by
          intro i j
          rw [show Y i _ = (L * X₃ * R_mat) i _ from rfl, Matrix.mul_apply, ← Equiv.sum_comp eC1,
            Fin.sum_univ_add]
          have hleft0 : ∑ x : Fin r, (L * X₃) i (eC1 (Fin.castAdd n_tail x)) *
              R_mat (eC1 (Fin.castAdd n_tail x)) (colN2' j) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp [R_mat, colN2']
          rw [hleft0, zero_add, ← Equiv.sum_comp eC_tail, Fin.sum_univ_add]
          have hmid0 : ∑ k : Fin t, (L * X₃) i (colT k) * R_mat (colT k) (colN2' j) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [R_mat, R_tail, colT, colN2']
          rw [hmid0, zero_add]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          simp [R_mat, R_tail, colN2']
        -- Explicit values on every block of Y
        have hY_row0 : ∀ j : Fin n₂, Y ⟨0, hm_pos⟩ j = if (j : ℕ) < r then 1 else 0 := by
          intro j
          by_cases hj : (j : ℕ) < r
          · let j' : Fin r := ⟨j.val, hj⟩
            have hj_eq : j = eC1 (Fin.castAdd n_tail j') := by ext; rfl
            rw [hj_eq, hY_left, hLX₃_row0, hX₃_row0]
          · simp only [hj, ↓reduceIte]
            by_cases hjt : (j : ℕ) < r + t
            · let j' : Fin t := ⟨j.val - r, by omega⟩
              have hj_eq : j = colT j' := by ext; simp [colT, eC1, eC_tail, j']; omega
              rw [hj_eq, hY_colT]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [hLX₃_row0, hX₃_row0]
              have hk : ¬ (colT k : ℕ) < r := by simp [colT, eC1]
              simp [hk]
            · let j' : Fin n₂' := ⟨j.val - (r + t), by omega⟩
              have hj_eq : j = colN2' j' := by ext; simp [colN2', eC1, eC_tail, j']; omega
              rw [hj_eq, hY_colN2']
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [hLX₃_row0, hX₃_row0]
              have hk : ¬ (colN2' k : ℕ) < r := by simp [colN2', eC1]
              simp [hk]
        have hY_mid_col0 : ∀ i : Fin m₁, Y (rowMid i) ⟨0, hn₂_pos⟩ = 1 := by
          intro i
          have h0 : (⟨0, hn₂_pos⟩ : Fin n₂) = eC1 (Fin.castAdd n_tail ⟨0, hr_pos⟩) := by ext; rfl
          rw [h0, hY_left, hLX₃_mid]
          rcases hP with ⟨σ, rfl⟩
          have hsum : ∑ k : Fin m₁, σ.permMatrix R i k * X₃ (rowMid k) ⟨0, hn₂_pos⟩ =
              X₃ (rowMid (σ i)) ⟨0, hn₂_pos⟩ := by
            simp
          rw [← h0, hsum, hX₃_col0, show rowMid (σ i) =
              eR1 (Fin.natAdd 1 (eR_mid (Fin.castAdd m₂ (σ i)))) from rfl, hX₂_col0_rest]
          have hlt : (eR_mid (Fin.castAdd m₂ (σ i)) : ℕ) < m₁ := by simp [eR_mid]
          simp [hlt]
        have hY_bot_col0 : ∀ i : Fin m₂, Y (rowBot i) ⟨0, hn₂_pos⟩ = 0 := by
          intro i
          have h0 : (⟨0, hn₂_pos⟩ : Fin n₂) = eC1 (Fin.castAdd n_tail ⟨0, hr_pos⟩) := by ext; rfl
          rw [h0, hY_left, hLX₃_bot]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← h0, hX₃_col0, show rowBot k =
              eR1 (Fin.natAdd 1 (eR_mid (Fin.natAdd m₁ k))) from rfl, hX₂_col0_rest]
          have hge : ¬ (eR_mid (Fin.natAdd m₁ k) : ℕ) < m₁ := by simp [eR_mid]
          simp [hge]
        have hY_mid_colR1 : ∀ (i : Fin m₁) (j : Fin r₁), Y (rowMid i) (colR1 j) = (P * B₁) i j := by
          intro i j
          rw [show colR1 j = eC1 (Fin.castAdd n_tail (eC_r (Fin.natAdd 1 j))) from rfl,
            hY_left, hLX₃_mid, Matrix.mul_apply]
          rfl
        have hY_mid_colT : ∀ (i : Fin m₁) (j : Fin t),
            Y (rowMid i) (colT j) = (P * B₂ * M) i j := by
          intro i j
          rw [hY_colT, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [hLX₃_mid, Matrix.mul_apply]
          rfl
        have hY_mid_colN2' : ∀ (i : Fin m₁) (j : Fin n₂'), Y (rowMid i) (colN2' j) = 0 := by
          intro i j
          rw [hY_colN2']
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hLX₃_mid]
          have h0 : ∑ l : Fin m₁, P i l * X₃ (rowMid l) (colN2' k) = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by rw [hmid_colN2'_zero l k, mul_zero]
          rw [h0, zero_mul]
        have hY_bot_colR1 : ∀ (i : Fin m₂) (j : Fin r₁),
            Y (rowBot i) (colR1 j) = (M₁' * C₁₁) i j := by
          intro i j
          rw [show colR1 j = eC1 (Fin.castAdd n_tail (eC_r (Fin.natAdd 1 j))) from rfl,
            hY_left, hLX₃_bot, Matrix.mul_apply]
          rfl
        have hY_bot_colT : ∀ (i : Fin m₂) (j : Fin t),
            Y (rowBot i) (colT j) = (M₁' * (C₁₂ * M)) i j := by
          intro i j
          rw [hY_colT, ← Matrix.mul_assoc M₁' C₁₂ M, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [hLX₃_bot, Matrix.mul_apply]
          rfl
        have hY_bot_colN2' : ∀ (i : Fin m₂) (j : Fin n₂'),
            Y (rowBot i) (colN2' j) = (M₁' * C₂ * M₂') i j := by
          intro i j
          rw [hY_colN2', Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [hLX₃_bot, Matrix.mul_apply]
          rfl
        -- Unified bottom-row bridge to hcat (M₁' * C₁') (M₁' * C₂ * M₂') on columns ≥ 1
        have hn_bot_eq : n₂ - 1 = (r₁ + t) + n₂' := by omega
        have hY_bot_tail : ∀ (i : Fin m₂) (j : Fin (n₂ - 1)),
            Y (rowBot i) ⟨j.val + 1, by omega⟩ =
              hcat (M₁' * C₁') (M₁' * C₂ * M₂') i (finCongr hn_bot_eq j) := by
          intro i j
          by_cases hj1 : (j : ℕ) < r₁
          · let j₁ : Fin r₁ := ⟨j.val, hj1⟩
            have hjL : (⟨j.val + 1, by omega⟩ : Fin n₂) = colR1 j₁ := by
              ext; simp [colR1, eC1, eC_r, j₁]; omega
            have hjR : finCongr hn_bot_eq j = Fin.castAdd n₂' (Fin.castAdd t j₁) := by
              ext; rfl
            rw [hjL, hjR, hY_bot_colR1, hcat_apply_castAdd]
            dsimp only [C₁']
            rw [mul_hcat, hcat_apply_castAdd]
          · by_cases hj2 : (j : ℕ) < r₁ + t
            · let jt : Fin t := ⟨j.val - r₁, by omega⟩
              have hjL : (⟨j.val + 1, by omega⟩ : Fin n₂) = colT jt := by
                ext; simp [colT, eC1, eC_tail, jt]; omega
              have hjR : finCongr hn_bot_eq j = Fin.castAdd n₂' (Fin.natAdd r₁ jt) := by
                ext; simp [jt]; omega
              rw [hjL, hjR, hY_bot_colT, hcat_apply_castAdd]
              dsimp only [C₁']
              rw [mul_hcat, hcat_apply_natAdd]
            · let j₂ : Fin n₂' := ⟨j.val - (r₁ + t), by omega⟩
              have hjL : (⟨j.val + 1, by omega⟩ : Fin n₂) = colN2' j₂ := by
                ext; simp [colN2', eC1, eC_tail, j₂]; omega
              have hjR : finCongr hn_bot_eq j = Fin.natAdd (r₁ + t) j₂ := by
                ext; simp [j₂]; omega
              rw [hjL, hjR, hY_bot_colN2', hcat_apply_natAdd]
        -- Unified middle-row bridge to hcat (P * B₁) (P * B₂ * M) on columns 1..r+t-1
        have hY_mid_tail : ∀ (i : Fin m₁) (j : Fin (n₂ - 1)),
            Y (rowMid i) ⟨j.val + 1, by omega⟩ =
              hcat (hcat (P * B₁) (P * B₂ * M)) (0 : Matrix (Fin m₁) (Fin n₂') R) i
                (finCongr hn_bot_eq j) := by
          intro i j
          by_cases hj1 : (j : ℕ) < r₁
          · let j₁ : Fin r₁ := ⟨j.val, hj1⟩
            have hjL : (⟨j.val + 1, by omega⟩ : Fin n₂) = colR1 j₁ := by
              ext; simp [colR1, eC1, eC_r, j₁]; omega
            have hjR : finCongr hn_bot_eq j = Fin.castAdd n₂' (Fin.castAdd t j₁) := by
              ext; rfl
            rw [hjL, hjR, hY_mid_colR1, hcat_apply_castAdd, hcat_apply_castAdd]
          · by_cases hj2 : (j : ℕ) < r₁ + t
            · let jt : Fin t := ⟨j.val - r₁, by omega⟩
              have hjL : (⟨j.val + 1, by omega⟩ : Fin n₂) = colT jt := by
                ext; simp [colT, eC1, eC_tail, jt]; omega
              have hjR : finCongr hn_bot_eq j = Fin.castAdd n₂' (Fin.natAdd r₁ jt) := by
                ext; simp [jt]; omega
              rw [hjL, hjR, hY_mid_colT, hcat_apply_castAdd, hcat_apply_natAdd]
            · let j₂ : Fin n₂' := ⟨j.val - (r₁ + t), by omega⟩
              have hjL : (⟨j.val + 1, by omega⟩ : Fin n₂) = colN2' j₂ := by
                ext; simp [colN2', eC1, eC_tail, j₂]; omega
              have hjR : finCongr hn_bot_eq j = Fin.natAdd (r₁ + t) j₂ := by
                ext; simp [j₂]; omega
              rw [hjL, hjR, hY_mid_colN2', hcat_apply_natAdd, Matrix.zero_apply]
        -- Now verify all four conclusions on Y!
        refine ⟨M₁_fin, hM₁_fin, M₂_fin, hM₂_fin, ?_, ?_, ?_, ?_⟩ <;> rw [hY_eq]
        · -- (S1) on Y
          intro i j hne hprev
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
            subst hi_eq
            by_cases hj0 : j.val = 0
            · have hj_eq : j = ⟨0, hn₂_pos⟩ := Fin.ext hj0
              rw [hj_eq, hY_row0]; simp [hr_pos]
            · have hlt : (⟨0, hn₂_pos⟩ : Fin n₂) < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero hj0)
              have h01 : (0 : R) = 1 :=
                (hprev ⟨0, hn₂_pos⟩ hlt).symm.trans (by rw [hY_row0]; simp [hr_pos])
              exact (zero_ne_one h01).elim
          · by_cases hi1 : i.val < 1 + m₁
            · let i₁ : Fin m₁ := ⟨i.val - 1, by omega⟩
              have hi_eq : i = rowMid i₁ := by ext; simp [rowMid, eR1, eR_mid, i₁]; omega
              rw [hi_eq] at hne hprev ⊢
              by_cases hj0 : j.val = 0
              · have hj_eq : j = ⟨0, hn₂_pos⟩ := Fin.ext hj0
                rw [hj_eq, hY_mid_col0]
              · have hlt : (⟨0, hn₂_pos⟩ : Fin n₂) < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero hj0)
                have h01 : (0 : R) = 1 :=
                  (hprev ⟨0, hn₂_pos⟩ hlt).symm.trans (hY_mid_col0 i₁)
                exact (zero_ne_one h01).elim
            · let i₂ : Fin m₂ := ⟨i.val - (1 + m₁), by omega⟩
              have hi_eq : i = rowBot i₂ := by ext; simp [rowBot, eR1, eR_mid, i₂]; omega
              rw [hi_eq] at hne hprev ⊢
              have hj_pos : 0 < j.val := by
                by_contra hj0
                have hj_eq : j = ⟨0, hn₂_pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos hj0)
                rw [hj_eq, hY_bot_col0] at hne
                exact hne rfl
              let j' : Fin (n₂ - 1) := ⟨j.val - 1, by omega⟩
              have hj_eq : j = ⟨j'.val + 1, by omega⟩ := by ext; dsimp [j']; omega
              rw [hj_eq, hY_bot_tail] at hne ⊢
              refine hS1_C i₂ (finCongr hn_bot_eq j') hne fun k hk ↦ ?_
              let k' : Fin (n₂ - 1) := finCongr hn_bot_eq.symm k
              have hk_eq : finCongr hn_bot_eq k' = k := by simp [k']
              have hk_lt : (⟨k'.val + 1, by omega⟩ : Fin n₂) < j :=
                Fin.lt_def.mpr (by
                  have hlt : k'.val < j'.val := Fin.lt_def.mp hk
                  dsimp [j', k'] at hlt ⊢; omega)
              have h0 := hprev ⟨k'.val + 1, by omega⟩ hk_lt
              rwa [hY_bot_tail, hk_eq] at h0
        · -- (S4) on Y
          intro a b hab
          by_cases ha0 : a.val = 0
          · have ha_eq : a = ⟨0, hm_pos⟩ := Fin.ext ha0
            rw [ha_eq]
            exact rowLexLE_of_onesZeros_le_support hord hr_le (fun j ↦ hY_mem b j) hY_row0
              (hY_card b)
          · by_cases ha1 : a.val < 1 + m₁
            · let i₁ : Fin m₁ := ⟨a.val - 1, by omega⟩
              have ha_eq : a = rowMid i₁ := by ext; simp [rowMid, eR1, eR_mid, i₁]; omega
              by_cases hb1 : b.val < 1 + m₁
              · let j₁ : Fin m₁ := ⟨b.val - 1, by omega⟩
                have hb_eq : b = rowMid j₁ := by ext; simp [rowMid, eR1, eR_mid, j₁]; omega
                have hij : i₁ ≤ j₁ := Fin.le_def.mpr (by
                  have : a.val ≤ b.val := hab; dsimp [i₁, j₁]; omega)
                have hS4_ext := hasRowsLexOrdered_hcat_zero_right (n₂ := n₂') hS4_B i₁ j₁ hij
                have htail_le : RowLexLE T
                    (fun k : Fin (n₂ - 1) ↦ Y a ⟨k.val + 1, by omega⟩)
                    (fun k : Fin (n₂ - 1) ↦ Y b ⟨k.val + 1, by omega⟩) :=
                  rowLexLE_of_colCast hn_bot_eq
                    (fun k ↦ by have h := hY_mid_tail i₁ k; rwa [← ha_eq] at h)
                    (fun k ↦ by have h := hY_mid_tail j₁ k; rwa [← hb_eq] at h) hS4_ext
                have hn₂_1 : 1 + (n₂ - 1) = n₂ := by omega
                have hcol0_eq : Y a ⟨0, hn₂_pos⟩ = Y b ⟨0, hn₂_pos⟩ := by
                  rw [ha_eq, hb_eq, hY_mid_col0, hY_mid_col0]
                have hcat_le : RowLexLE T
                    (Fin.addCases (fun _ : Fin 1 ↦ Y a ⟨0, hn₂_pos⟩)
                      (fun k : Fin (n₂ - 1) ↦ Y a ⟨k.val + 1, by omega⟩))
                    (Fin.addCases (fun _ : Fin 1 ↦ Y a ⟨0, hn₂_pos⟩)
                      (fun k : Fin (n₂ - 1) ↦ Y b ⟨k.val + 1, by omega⟩)) :=
                  rowLexLE_hcat_right htail_le
                refine rowLexLE_of_colCast hn₂_1.symm (fun k ↦ ?_) (fun k ↦ ?_) hcat_le
                · by_cases hk0 : k.val = 0
                  · have hk_eq : k = ⟨0, hn₂_pos⟩ := Fin.ext hk0
                    have hfc : finCongr hn₂_1.symm k = Fin.castAdd (n₂ - 1) 0 := by ext; exact hk0
                    rw [hfc, Fin.addCases_left, hk_eq]
                  · let k' : Fin (n₂ - 1) := ⟨k.val - 1, by omega⟩
                    have hfc : finCongr hn₂_1.symm k = Fin.natAdd 1 k' := by
                      ext; simp [k']; omega
                    rw [hfc, Fin.addCases_right]
                    congr 1; ext; dsimp [k']; omega
                · by_cases hk0 : k.val = 0
                  · have hk_eq : k = ⟨0, hn₂_pos⟩ := Fin.ext hk0
                    have hfc : finCongr hn₂_1.symm k = Fin.castAdd (n₂ - 1) 0 := by ext; exact hk0
                    rw [hfc, Fin.addCases_left, hk_eq, hcol0_eq]
                  · let k' : Fin (n₂ - 1) := ⟨k.val - 1, by omega⟩
                    have hfc : finCongr hn₂_1.symm k = Fin.natAdd 1 k' := by
                      ext; simp [k']; omega
                    rw [hfc, Fin.addCases_right]
                    congr 1; ext; dsimp [k']; omega
              · -- a in middle block, b in bottom block: col 0 is 1 vs 0!
                let j₂ : Fin m₂ := ⟨b.val - (1 + m₁), by omega⟩
                have hb_eq : b = rowBot j₂ := by ext; simp [rowBot, eR1, eR_mid, j₂]; omega
                left
                exact rowLexLT_of_col_one_zero hord ⟨0, hn₂_pos⟩
                  (fun j hj ↦ (Nat.not_lt_zero j.val hj).elim)
                  (by rw [ha_eq, hY_mid_col0]) (by rw [hb_eq, hY_bot_col0]) hnt
            · -- Both a and b in bottom block
              let i₂ : Fin m₂ := ⟨a.val - (1 + m₁), by omega⟩
              let j₂ : Fin m₂ := ⟨b.val - (1 + m₁), by omega⟩
              have ha_eq : a = rowBot i₂ := by ext; simp [rowBot, eR1, eR_mid, i₂]; omega
              have hb_eq : b = rowBot j₂ := by ext; simp [rowBot, eR1, eR_mid, j₂]; omega
              have hij : i₂ ≤ j₂ := Fin.le_def.mpr (by
                have : a.val ≤ b.val := hab; dsimp [i₂, j₂]; omega)
              have htail_le : RowLexLE T
                  (fun k : Fin (n₂ - 1) ↦ Y a ⟨k.val + 1, by omega⟩)
                  (fun k : Fin (n₂ - 1) ↦ Y b ⟨k.val + 1, by omega⟩) :=
                rowLexLE_of_colCast hn_bot_eq
                  (fun k ↦ by have h := hY_bot_tail i₂ k; rwa [← ha_eq] at h)
                  (fun k ↦ by have h := hY_bot_tail j₂ k; rwa [← hb_eq] at h) (hS4_C i₂ j₂ hij)
              have hn₂_1 : 1 + (n₂ - 1) = n₂ := by omega
              have hcol0_eq : Y a ⟨0, hn₂_pos⟩ = Y b ⟨0, hn₂_pos⟩ := by
                rw [ha_eq, hb_eq, hY_bot_col0, hY_bot_col0]
              have hcat_le : RowLexLE T
                  (Fin.addCases (fun _ : Fin 1 ↦ Y a ⟨0, hn₂_pos⟩)
                    (fun k : Fin (n₂ - 1) ↦ Y a ⟨k.val + 1, by omega⟩))
                  (Fin.addCases (fun _ : Fin 1 ↦ Y a ⟨0, hn₂_pos⟩)
                    (fun k : Fin (n₂ - 1) ↦ Y b ⟨k.val + 1, by omega⟩)) :=
                rowLexLE_hcat_right htail_le
              refine rowLexLE_of_colCast hn₂_1.symm (fun k ↦ ?_) (fun k ↦ ?_) hcat_le
              · by_cases hk0 : k.val = 0
                · have hk_eq : k = ⟨0, hn₂_pos⟩ := Fin.ext hk0
                  have hfc : finCongr hn₂_1.symm k = Fin.castAdd (n₂ - 1) 0 := by ext; exact hk0
                  rw [hfc, Fin.addCases_left, hk_eq]
                · let k' : Fin (n₂ - 1) := ⟨k.val - 1, by omega⟩
                  have hfc : finCongr hn₂_1.symm k = Fin.natAdd 1 k' := by ext; simp [k']; omega
                  rw [hfc, Fin.addCases_right]
                  congr 1; ext; dsimp [k']; omega
              · by_cases hk0 : k.val = 0
                · have hk_eq : k = ⟨0, hn₂_pos⟩ := Fin.ext hk0
                  have hfc : finCongr hn₂_1.symm k = Fin.castAdd (n₂ - 1) 0 := by ext; exact hk0
                  rw [hfc, Fin.addCases_left, hk_eq, hcol0_eq]
                · let k' : Fin (n₂ - 1) := ⟨k.val - 1, by omega⟩
                  have hfc : finCongr hn₂_1.symm k = Fin.natAdd 1 k' := by ext; simp [k']; omega
                  rw [hfc, Fin.addCases_right]
                  congr 1; ext; dsimp [k']; omega
        · -- (S2) on Y
          intro j i hne hprev
          by_cases hjr : (j : ℕ) < r
          · by_cases hi0 : i.val = 0
            · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
              rw [hi_eq, hY_row0]; simp [hjr]
            · have hlt : (⟨0, hm_pos⟩ : Fin m) < i := Fin.lt_def.mpr (Nat.pos_of_ne_zero hi0)
              have h01 : (0 : R) = 1 :=
                (hprev ⟨0, hm_pos⟩ hlt).symm.trans (by rw [hY_row0]; simp [hjr])
              exact (zero_ne_one h01).elim
          · by_cases hjt : (j : ℕ) < r + t
            · let jt : Fin t := ⟨j.val - r, by omega⟩
              have hj_eq : j = colT jt := by ext; simp [colT, eC1, eC_tail, jt]; omega
              by_cases hi0 : i.val = 0
              · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
                rw [hi_eq, hY_row0] at hne
                simp [hjr] at hne
              · by_cases hi1 : i.val < 1 + m₁
                · let i₁ : Fin m₁ := ⟨i.val - 1, by omega⟩
                  have hi_eq : i = rowMid i₁ := by ext; simp [rowMid, eR1, eR_mid, i₁]; omega
                  rw [hi_eq, hj_eq, hY_mid_colT] at hne ⊢
                  refine hS2_B₂ jt i₁ hne fun k hk ↦ ?_
                  have hk_lt : rowMid k < i := by
                    rw [hi_eq]; exact Fin.lt_def.mpr (by
                      have hlt : k.val < i₁.val := Fin.lt_def.mp hk
                      simp [rowMid, eR1, eR_mid]; omega)
                  have h0 := hprev (rowMid k) hk_lt
                  rwa [hj_eq, hY_mid_colT] at h0
                · -- Impossible: P * B₂ * M has no zero column, so some middle row is nonzero!
                  exfalso
                  rcases no_zero_col_of_monomial_mul hP hM hB₂_no_zero_col jt with ⟨k, hk⟩
                  have hk_lt : rowMid k < i :=
                    Fin.lt_def.mpr (by simp [rowMid, eR1, eR_mid]; omega)
                  have h0 := hprev (rowMid k) hk_lt
                  rw [hj_eq, hY_mid_colT] at h0
                  exact hk h0
            · let j₂ : Fin n₂' := ⟨j.val - (r + t), by omega⟩
              have hj_eq : j = colN2' j₂ := by ext; simp [colN2', eC1, eC_tail, j₂]; omega
              by_cases hi0 : i.val = 0
              · have hi_eq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
                rw [hi_eq, hY_row0] at hne
                simp [hjr] at hne
              · by_cases hi1 : i.val < 1 + m₁
                · let i₁ : Fin m₁ := ⟨i.val - 1, by omega⟩
                  have hi_eq : i = rowMid i₁ := by ext; simp [rowMid, eR1, eR_mid, i₁]; omega
                  rw [hi_eq, hj_eq, hY_mid_colN2'] at hne
                  exact (hne rfl).elim
                · let i₂ : Fin m₂ := ⟨i.val - (1 + m₁), by omega⟩
                  have hi_eq : i = rowBot i₂ := by ext; simp [rowBot, eR1, eR_mid, i₂]; omega
                  rw [hi_eq, hj_eq, hY_bot_colN2'] at hne ⊢
                  refine hS2_C j₂ i₂ hne fun k hk ↦ ?_
                  have hk_lt : rowBot k < i := by
                    rw [hi_eq]; exact Fin.lt_def.mpr (by
                      have hlt : k.val < i₂.val := Fin.lt_def.mp hk
                      simp [rowBot, eR1, eR_mid]; omega)
                  have h0 := hprev (rowBot k) hk_lt
                  rwa [hj_eq, hY_bot_colN2'] at h0
        · -- (S3)' on Y (row 0 is already r ones followed by zeros!)
          have hS3 : HasFirstRowOnesZeros Y := by
            intro _
            refine ⟨r, hr_pos, hr_le, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
            · rw [hY_row0 j]; simp [hj]
            · rw [hY_row0 j]; simp [not_lt_of_ge hj]
          exact hS3.hasFirstNonzeroRowOnesZeros
    · -- Case 2: A₁ ≠ 0
      have hnt : Nontrivial R := by
        by_contra hsub
        have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hsub
        exact hA₁0 (Subsingleton.elim _ _)
      let nzCols : Finset (Fin n₁) := Finset.univ.filter fun j : Fin n₁ ↦ ∃ i : Fin m, A₁ i j ≠ 0
      have hnzCols_ne : nzCols.Nonempty := by
        have hex : ∃ (i : Fin m) (j : Fin n₁), A₁ i j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hA₁0 (Matrix.ext hall)
        rcases hex with ⟨i, j, hij⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij⟩⟩
      let tCol : Fin n₁ := nzCols.min' hnzCols_ne
      have htCol_ne : ∃ i : Fin m, A₁ i tCol ≠ 0 := by
        have hm := Finset.min'_mem nzCols hnzCols_ne
        simpa [nzCols] using hm
      have hA₁_lt_tCol : ∀ (i : Fin m) (j : Fin n₁), j < tCol → A₁ i j = 0 := by
        intro i j hjt
        by_contra hne
        have hjmem : j ∈ nzCols := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hne⟩
        exact not_le_of_gt hjt (Finset.min'_le nzCols j hjmem)
      -- Normalize column tCol of A₁ to m₁ ones followed by m₂ zeros
      obtain ⟨M_row0, hM_row0, hcol_tCol⟩ :=
        exists_monomial_col_onesZeros (T := T) (fun i ↦ hA₁ i tCol)
      let m₁ : ℕ := (Finset.univ.filter fun i : Fin m ↦ A₁ i tCol ≠ 0).card
      have hm₁_pos : 0 < m₁ := by
        rcases htCol_ne with ⟨i, hi⟩
        exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      have hm₁_le : m₁ ≤ m := by
        simpa [m₁] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ A₁ i tCol ≠ 0)
      let m₂ : ℕ := m - m₁
      have hm_add : m₁ + m₂ = m := Nat.add_sub_cancel' hm₁_le
      have hm₂_lt : m₂ < m := by omega
      let X₁ : Matrix (Fin m) (Fin n₁) R := M_row0 * A₁
      let X₂ : Matrix (Fin m) (Fin n₂) R := M_row0 * A₂
      have hX₁_mem : X₁ ∈ tZeroMatrices T m n₁ := mul_mem_tZeroMatrices_left hM_row0 hA₁
      have hX₂_mem : X₂ ∈ tZeroMatrices T m n₂ := mul_mem_tZeroMatrices_left hM_row0 hA₂
      have hX₁_lt_tCol : ∀ (i : Fin m) (j : Fin n₁), j < tCol → X₁ i j = 0 := by
        intro i j hjt
        rw [show X₁ i j = ∑ k : Fin m, M_row0 i k * A₁ k j from rfl]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hA₁_lt_tCol k j hjt, mul_zero]
      have hX₁_tCol : ∀ i : Fin m, X₁ i tCol = if (i : ℕ) < m₁ then 1 else 0 := hcol_tCol
      -- Partition columns of X₂ into s columns nonzero on top m₁ rows and n₂' zero columns
      let eR : Fin (m₁ + m₂) ≃ Fin m := finCongr hm_add
      let rowTop : Fin m₁ → Fin m := fun i ↦ eR (Fin.castAdd m₂ i)
      let rowBot : Fin m₂ → Fin m := fun i ↦ eR (Fin.natAdd m₁ i)
      let colNzTop : Fin n₂ → Prop := fun j ↦ ∃ i : Fin m₁, X₂ (rowTop i) j ≠ 0
      obtain ⟨τ_col, hτ_col⟩ := exists_perm_partition colNzTop
      let s : ℕ := (Finset.univ.filter colNzTop).card
      have hs_le : s ≤ n₂ := by
        simpa [s] using Finset.card_le_univ (Finset.univ.filter colNzTop)
      let n₂' : ℕ := n₂ - s
      have hn₂_add : s + n₂' = n₂ := Nat.add_sub_cancel' hs_le
      let eC : Fin (s + n₂') ≃ Fin n₂ := finCongr hn₂_add
      let P_col : Matrix (Fin n₂) (Fin n₂) R := Equiv.Perm.permMatrix R τ_col.symm
      have hP_col : P_col ∈ permMatrices R n₂ :=
        permMatrix_mem_permMatrices (τ_col.symm : Equiv.Perm (Fin n₂))
      let Y₂ : Matrix (Fin m) (Fin n₂) R := X₂ * P_col
      have hY₂_mem : Y₂ ∈ tZeroMatrices T m n₂ :=
        mul_mem_tZeroMatrices_right hX₂_mem (permMatrices_subset_monomialTMatrices T n₂ hP_col)
      have hY₂_apply : ∀ (i : Fin m) (j : Fin n₂), Y₂ i j = X₂ i (τ_col j) := by
        intro i j
        simp [Y₂, P_col]
      -- Extract blocks of X₁ (after tCol) and Y₂
      let t : ℕ := tCol.val
      let n₁_rem : ℕ := n₁ - (t + 1)
      have hn₁_add : (t + 1) + n₁_rem = n₁ := by have := tCol.isLt; omega
      let colRem : Fin n₁_rem → Fin n₁ := fun j ↦ ⟨(t + 1) + j.val, by omega⟩
      let colS : Fin s → Fin n₂ := fun j ↦ eC (Fin.castAdd n₂' j)
      let colN2' : Fin n₂' → Fin n₂ := fun j ↦ eC (Fin.natAdd s j)
      let B₁ : Matrix (Fin m₁) (Fin n₁_rem) R := Matrix.of fun i j ↦ X₁ (rowTop i) (colRem j)
      let D₁ : Matrix (Fin m₂) (Fin n₁_rem) R := Matrix.of fun i j ↦ X₁ (rowBot i) (colRem j)
      let B₂ : Matrix (Fin m₁) (Fin s) R := Matrix.of fun i j ↦ Y₂ (rowTop i) (colS j)
      let D₂ : Matrix (Fin m₂) (Fin s) R := Matrix.of fun i j ↦ Y₂ (rowBot i) (colS j)
      let C₂ : Matrix (Fin m₂) (Fin n₂') R := Matrix.of fun i j ↦ Y₂ (rowBot i) (colN2' j)
      have hB₁_mem : B₁ ∈ tZeroMatrices T m₁ n₁_rem := fun i j ↦ hX₁_mem _ _
      have hD₁_mem : D₁ ∈ tZeroMatrices T m₂ n₁_rem := fun i j ↦ hX₁_mem _ _
      have hB₂_mem : B₂ ∈ tZeroMatrices T m₁ s := fun i j ↦ hY₂_mem _ _
      have hD₂_mem : D₂ ∈ tZeroMatrices T m₂ s := fun i j ↦ hY₂_mem _ _
      have hC₂_mem : C₂ ∈ tZeroMatrices T m₂ n₂' := fun i j ↦ hY₂_mem _ _
      have hB₂_no_zero_col : ∀ j : Fin s, ∃ i : Fin m₁, B₂ i j ≠ 0 := by
        intro j
        have hj_lt : (colS j : ℕ) < s := by simp [colS, eC]
        rcases (hτ_col (colS j)).mpr hj_lt with ⟨i, hi⟩
        exact ⟨i, by rw [show B₂ i j = Y₂ (rowTop i) (colS j) from rfl, hY₂_apply]; exact hi⟩
      have htop_colN2'_zero : ∀ (i : Fin m₁) (j : Fin n₂'), Y₂ (rowTop i) (colN2' j) = 0 := by
        intro i j
        rw [hY₂_apply]
        by_contra hne
        have hlt := (hτ_col (colN2' j)).mp ⟨i, hne⟩
        have hge : s ≤ (colN2' j : ℕ) := by simp [colN2', eC]
        omega
      -- Apply Lemma 2.1 to (B₁, B₂)
      obtain ⟨P, hP, M, hM, hS2_B₂, hS3'_B₂, hS4_B⟩ := lemma_P1 hord hB₁_mem hB₂_mem
      -- Apply IH (m₂ < m) to (C₁, C₂) where C₁ = hcat D₁ (D₂ * M)
      let C₁ : Matrix (Fin m₂) (Fin (n₁_rem + s)) R := hcat D₁ (D₂ * M)
      have hC₁_mem : C₁ ∈ tZeroMatrices T m₂ (n₁_rem + s) :=
        hcat_mem_tZeroMatrices_iff.mpr ⟨hD₁_mem, mul_mem_tZeroMatrices_right hD₂_mem hM⟩
      obtain ⟨M₁', hM₁', M₂', hM₂', hS1_C, hS4_C, hS2_C, hS3'_C⟩ :=
        ih m₂ hm₂_lt (n₁_rem + s) n₂' C₁ C₂ hC₁_mem hC₂_mem
      -- Assemble L ∈ 𝕄_m and R_mat ∈ 𝕄_{n₂}
      let L : Matrix (Fin m) (Fin m) R := Matrix.reindex eR eR (blockDiag P M₁')
      have hL : L ∈ monomialTMatrices T m :=
        monomialTMatrices_cast hm_add
          (blockDiag_mem_monomialTMatrices (permMatrices_subset_monomialTMatrices T m₁ hP) hM₁')
      let R_mat : Matrix (Fin n₂) (Fin n₂) R := Matrix.reindex eC eC (blockDiag M M₂')
      have hR_mat : R_mat ∈ monomialTMatrices T n₂ :=
        monomialTMatrices_cast hn₂_add (blockDiag_mem_monomialTMatrices hM hM₂')
      let M₁_fin : Matrix (Fin m) (Fin m) R := L * M_row0
      let M₂_fin : Matrix (Fin n₂) (Fin n₂) R := P_col * R_mat
      have hM₁_fin : M₁_fin ∈ monomialTMatrices T m := mul_mem_monomialTMatrices hL hM_row0
      have hM₂_fin : M₂_fin ∈ monomialTMatrices T n₂ :=
        mul_mem_monomialTMatrices (permMatrices_subset_monomialTMatrices T n₂ hP_col) hR_mat
      let Z₁ : Matrix (Fin m) (Fin n₁) R := L * X₁
      let Z₂ : Matrix (Fin m) (Fin n₂) R := L * Y₂ * R_mat
      have hZ₁_eq : M₁_fin * A₁ = Z₁ := by simp only [Z₁, M₁_fin, X₁, Matrix.mul_assoc]
      have hZ₂_eq : M₁_fin * A₂ * M₂_fin = Z₂ := by
        simp only [Z₂, M₁_fin, M₂_fin, Y₂, X₂, Matrix.mul_assoc]
      -- Compute block entries of Z₁ and Z₂
      have hL_top : ∀ {p : ℕ} (W : Matrix (Fin m) (Fin p) R) (i : Fin m₁) (j : Fin p),
          (L * W) (rowTop i) j = ∑ k : Fin m₁, P i k * W (rowTop k) j := by
        intro p W i j
        rw [Matrix.mul_apply, ← Equiv.sum_comp eR, Fin.sum_univ_add]
        have hbot0 : ∑ k : Fin m₂, L (rowTop i) (rowBot k) * W (rowBot k) j = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [L, rowTop, rowBot]
        rw [hbot0, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp [L, rowTop]
      have hL_bot : ∀ {p : ℕ} (W : Matrix (Fin m) (Fin p) R) (i : Fin m₂) (j : Fin p),
          (L * W) (rowBot i) j = ∑ k : Fin m₂, M₁' i k * W (rowBot k) j := by
        intro p W i j
        rw [Matrix.mul_apply, ← Equiv.sum_comp eR, Fin.sum_univ_add]
        have htop0 : ∑ k : Fin m₁, L (rowBot i) (rowTop k) * W (rowTop k) j = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [L, rowTop, rowBot]
        rw [htop0, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp [L, rowBot]
      have hZ₁_lt_tCol : ∀ (i : Fin m) (j : Fin n₁), j < tCol → Z₁ i j = 0 := by
        intro i j hjt
        rw [show Z₁ i j = ∑ k : Fin m, L i k * X₁ k j from rfl]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hX₁_lt_tCol k j hjt, mul_zero]
      have hZ₁_top_tCol : ∀ i : Fin m₁, Z₁ (rowTop i) tCol = 1 := by
        intro i
        dsimp only [Z₁]
        rw [hL_top]
        rcases hP with ⟨σ, rfl⟩
        have hsum : ∑ k : Fin m₁, σ.permMatrix R i k * X₁ (rowTop k) tCol =
            X₁ (rowTop (σ i)) tCol := by
          simp
        rw [hsum, hX₁_tCol]
        have hlt : (rowTop (σ i) : ℕ) < m₁ := by simp [rowTop, eR]
        simp [hlt]
      have hZ₁_bot_tCol : ∀ i : Fin m₂, Z₁ (rowBot i) tCol = 0 := by
        intro i
        dsimp only [Z₁]
        rw [hL_bot]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hX₁_tCol]
        have hge : ¬ (rowBot k : ℕ) < m₁ := by simp [rowBot, eR]
        simp [hge]
      have hZ₁_top_rem : ∀ (i : Fin m₁) (j : Fin n₁_rem),
          Z₁ (rowTop i) (colRem j) = (P * B₁) i j := by
        intro i j
        dsimp only [Z₁]
        rw [hL_top, Matrix.mul_apply]
        rfl
      have hZ₁_bot_rem : ∀ (i : Fin m₂) (j : Fin n₁_rem),
          Z₁ (rowBot i) (colRem j) = (M₁' * D₁) i j := by
        intro i j
        dsimp only [Z₁]
        rw [hL_bot, Matrix.mul_apply]
        rfl
      have hZ₂_colS : ∀ (i : Fin m) (j : Fin s),
          Z₂ i (colS j) = ∑ k : Fin s, (L * Y₂) i (colS k) * M k j := by
        intro i j
        rw [show Z₂ i _ = (L * Y₂ * R_mat) i _ from rfl, Matrix.mul_apply, ← Equiv.sum_comp eC,
          Fin.sum_univ_add]
        have hright0 : ∑ k : Fin n₂', (L * Y₂) i (colN2' k) * R_mat (colN2' k) (colS j) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [R_mat, colN2', colS]
        rw [hright0, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp [R_mat, colS]
      have hZ₂_colN2' : ∀ (i : Fin m) (j : Fin n₂'),
          Z₂ i (colN2' j) = ∑ k : Fin n₂', (L * Y₂) i (colN2' k) * M₂' k j := by
        intro i j
        rw [show Z₂ i _ = (L * Y₂ * R_mat) i _ from rfl, Matrix.mul_apply, ← Equiv.sum_comp eC,
          Fin.sum_univ_add]
        have hleft0 : ∑ k : Fin s, (L * Y₂) i (colS k) * R_mat (colS k) (colN2' j) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [R_mat, colS, colN2']
        rw [hleft0, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp [R_mat, colN2']
      have hZ₂_top_colS : ∀ (i : Fin m₁) (j : Fin s),
          Z₂ (rowTop i) (colS j) = (P * B₂ * M) i j := by
        intro i j
        rw [hZ₂_colS, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [hL_top, Matrix.mul_apply]
        rfl
      have hZ₂_top_colN2' : ∀ (i : Fin m₁) (j : Fin n₂'), Z₂ (rowTop i) (colN2' j) = 0 := by
        intro i j
        rw [hZ₂_colN2']
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hL_top]
        have h0 : ∑ l : Fin m₁, P i l * Y₂ (rowTop l) (colN2' k) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [htop_colN2'_zero l k, mul_zero]
        rw [h0, zero_mul]
      have hZ₂_bot_colS : ∀ (i : Fin m₂) (j : Fin s),
          Z₂ (rowBot i) (colS j) = (M₁' * (D₂ * M)) i j := by
        intro i j
        rw [hZ₂_colS, ← Matrix.mul_assoc M₁' D₂ M, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [hL_bot, Matrix.mul_apply]
        rfl
      have hZ₂_bot_colN2' : ∀ (i : Fin m₂) (j : Fin n₂'),
          Z₂ (rowBot i) (colN2' j) = (M₁' * C₂ * M₂') i j := by
        intro i j
        rw [hZ₂_colN2', Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [hL_bot, Matrix.mul_apply]
        rfl
      -- Unified tail bridges on columns ≥ t + 1 of hcat Z₁ Z₂
      let n_tail_all : ℕ := n₁_rem + n₂
      have hn_all_eq : (t + 1) + n_tail_all = n₁ + n₂ := by omega
      have hn_tail_eq : n_tail_all = (n₁_rem + s) + n₂' := by omega
      have hZ_top_tail : ∀ (i : Fin m₁) (j : Fin n_tail_all),
          hcat Z₁ Z₂ (rowTop i) ⟨(t + 1) + j.val, by omega⟩ =
            hcat (hcat (P * B₁) (P * B₂ * M)) (0 : Matrix (Fin m₁) (Fin n₂') R) i
              (finCongr hn_tail_eq j) := by
        intro i j
        by_cases hj1 : (j : ℕ) < n₁_rem
        · let j₁ : Fin n₁_rem := ⟨j.val, hj1⟩
          have hjL : (⟨(t + 1) + j.val, by omega⟩ : Fin (n₁ + n₂)) =
              Fin.castAdd n₂ (colRem j₁) := by
            ext; simp [colRem, j₁]
          have hjR : finCongr hn_tail_eq j = Fin.castAdd n₂' (Fin.castAdd s j₁) := by ext; rfl
          rw [hjL, hjR, hcat_apply_castAdd, hZ₁_top_rem, hcat_apply_castAdd, hcat_apply_castAdd]
        · by_cases hj2 : (j : ℕ) < n₁_rem + s
          · let js : Fin s := ⟨j.val - n₁_rem, by omega⟩
            have hjL : (⟨(t + 1) + j.val, by omega⟩ : Fin (n₁ + n₂)) =
                Fin.natAdd n₁ (colS js) := by
              ext; simp [colS, eC, js]; omega
            have hjR : finCongr hn_tail_eq j = Fin.castAdd n₂' (Fin.natAdd n₁_rem js) := by
              ext; simp [js]; omega
            rw [hjL, hjR, hcat_apply_natAdd, hZ₂_top_colS, hcat_apply_castAdd, hcat_apply_natAdd]
          · let j₂ : Fin n₂' := ⟨j.val - (n₁_rem + s), by omega⟩
            have hjL : (⟨(t + 1) + j.val, by omega⟩ : Fin (n₁ + n₂)) =
                Fin.natAdd n₁ (colN2' j₂) := by
              ext; simp [colN2', eC, j₂]; omega
            have hjR : finCongr hn_tail_eq j = Fin.natAdd (n₁_rem + s) j₂ := by
              ext; simp [j₂]; omega
            rw [hjL, hjR, hcat_apply_natAdd, hZ₂_top_colN2', hcat_apply_natAdd, Matrix.zero_apply]
      have hZ_bot_tail : ∀ (i : Fin m₂) (j : Fin n_tail_all),
          hcat Z₁ Z₂ (rowBot i) ⟨(t + 1) + j.val, by omega⟩ =
            hcat (M₁' * C₁) (M₁' * C₂ * M₂') i (finCongr hn_tail_eq j) := by
        intro i j
        by_cases hj1 : (j : ℕ) < n₁_rem
        · let j₁ : Fin n₁_rem := ⟨j.val, hj1⟩
          have hjL : (⟨(t + 1) + j.val, by omega⟩ : Fin (n₁ + n₂)) =
              Fin.castAdd n₂ (colRem j₁) := by
            ext; simp [colRem, j₁]
          have hjR : finCongr hn_tail_eq j = Fin.castAdd n₂' (Fin.castAdd s j₁) := by ext; rfl
          rw [hjL, hjR, hcat_apply_castAdd, hZ₁_bot_rem, hcat_apply_castAdd]
          dsimp only [C₁]
          rw [mul_hcat, hcat_apply_castAdd]
        · by_cases hj2 : (j : ℕ) < n₁_rem + s
          · let js : Fin s := ⟨j.val - n₁_rem, by omega⟩
            have hjL : (⟨(t + 1) + j.val, by omega⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ (colS js) := by
              ext; simp [colS, eC, js]; omega
            have hjR : finCongr hn_tail_eq j = Fin.castAdd n₂' (Fin.natAdd n₁_rem js) := by
              ext; simp [js]; omega
            rw [hjL, hjR, hcat_apply_natAdd, hZ₂_bot_colS, hcat_apply_castAdd]
            dsimp only [C₁]
            rw [mul_hcat, hcat_apply_natAdd]
          · let j₂ : Fin n₂' := ⟨j.val - (n₁_rem + s), by omega⟩
            have hjL : (⟨(t + 1) + j.val, by omega⟩ : Fin (n₁ + n₂)) =
                Fin.natAdd n₁ (colN2' j₂) := by
              ext; simp [colN2', eC, j₂]; omega
            have hjR : finCongr hn_tail_eq j = Fin.natAdd (n₁_rem + s) j₂ := by
              ext; simp [j₂]; omega
            rw [hjL, hjR, hcat_apply_natAdd, hZ₂_bot_colN2', hcat_apply_natAdd]
      -- Verify all four conclusions!
      refine ⟨M₁_fin, hM₁_fin, M₂_fin, hM₂_fin, ?_, ?_, ?_, ?_⟩
      · rw [hZ₁_eq, hZ₂_eq]
        intro i j hne hprev
        by_cases hi1 : i.val < m₁
        · let i₁ : Fin m₁ := ⟨i.val, hi1⟩
          have hi_eq : i = rowTop i₁ := by ext; rfl
          rw [hi_eq] at hne hprev ⊢
          by_cases hjt : (j : ℕ) < t
          · have hjL : j = Fin.castAdd n₂ ⟨j.val, by omega⟩ := Fin.ext rfl
            rw [hjL, hcat_apply_castAdd] at hne
            exact (hne (hZ₁_lt_tCol _ _ (Fin.lt_def.mpr hjt))).elim
          · by_cases hjeq : (j : ℕ) = t
            · have hjL : j = Fin.castAdd n₂ tCol := Fin.ext hjeq
              rw [hjL, hcat_apply_castAdd, hZ₁_top_tCol]
            · have hlt : Fin.castAdd n₂ tCol < j :=
                Fin.lt_def.mpr (by simp only [Fin.val_castAdd]; dsimp [t] at hjt hjeq; omega)
              have h01 : (0 : R) = 1 :=
                (hprev (Fin.castAdd n₂ tCol) hlt).symm.trans
                  (by rw [hcat_apply_castAdd, hZ₁_top_tCol])
              exact (zero_ne_one h01).elim
        · let i₂ : Fin m₂ := ⟨i.val - m₁, by omega⟩
          have hi_eq : i = rowBot i₂ := by ext; simp [rowBot, eR, i₂]; omega
          rw [hi_eq] at hne hprev ⊢
          have hj_ge : t + 1 ≤ j.val := by
            by_contra hlt
            have hle : j.val ≤ t := by omega
            have hjL : j = Fin.castAdd n₂ ⟨j.val, by have := tCol.isLt; omega⟩ := Fin.ext rfl
            rw [hjL, hcat_apply_castAdd] at hne
            rcases Nat.eq_or_lt_of_le hle with heq | hlt'
            · have : (⟨j.val, by have := tCol.isLt; omega⟩ : Fin n₁) = tCol := Fin.ext heq
              rw [this, hZ₁_bot_tCol] at hne
              exact hne rfl
            · exact hne (hZ₁_lt_tCol _ _ (Fin.lt_def.mpr hlt'))
          let j' : Fin n_tail_all := ⟨j.val - (t + 1), by omega⟩
          have hj_eq : j = ⟨(t + 1) + j'.val, by omega⟩ := by ext; dsimp [j']; omega
          rw [hj_eq, hZ_bot_tail] at hne ⊢
          refine hS1_C i₂ (finCongr hn_tail_eq j') hne fun k hk ↦ ?_
          let k' : Fin n_tail_all := finCongr hn_tail_eq.symm k
          have hk_eq : finCongr hn_tail_eq k' = k := by simp [k']
          have hk_lt : (⟨(t + 1) + k'.val, by omega⟩ : Fin (n₁ + n₂)) < j :=
            Fin.lt_def.mpr (by
              have hlt : k'.val < j'.val := Fin.lt_def.mp hk
              dsimp [j', k'] at hlt ⊢; omega)
          have h0 := hprev ⟨(t + 1) + k'.val, by omega⟩ hk_lt
          rwa [hZ_bot_tail, hk_eq] at h0
      · -- (S4) on hcat Z₁ Z₂
        rw [hZ₁_eq, hZ₂_eq]
        intro a b hab
        by_cases ha1 : a.val < m₁
        · let i₁ : Fin m₁ := ⟨a.val, ha1⟩
          have ha_eq : a = rowTop i₁ := by ext; rfl
          by_cases hb1 : b.val < m₁
          · let j₁ : Fin m₁ := ⟨b.val, hb1⟩
            have hb_eq : b = rowTop j₁ := by ext; rfl
            have hij : i₁ ≤ j₁ := Fin.le_def.mpr (Fin.le_def.mp hab)
            have hS4_ext := hasRowsLexOrdered_hcat_zero_right (n₂ := n₂') hS4_B i₁ j₁ hij
            have htail_le : RowLexLE T
                (fun k : Fin n_tail_all ↦ hcat Z₁ Z₂ a ⟨(t + 1) + k.val, by omega⟩)
                (fun k : Fin n_tail_all ↦ hcat Z₁ Z₂ b ⟨(t + 1) + k.val, by omega⟩) :=
              rowLexLE_of_colCast hn_tail_eq
                (fun k ↦ by have h := hZ_top_tail i₁ k; rwa [← ha_eq] at h)
                (fun k ↦ by have h := hZ_top_tail j₁ k; rwa [← hb_eq] at h) hS4_ext
            have hpre_eq : ∀ k : Fin (t + 1),
                hcat Z₁ Z₂ a ⟨k.val, by omega⟩ = hcat Z₁ Z₂ b ⟨k.val, by omega⟩ := by
              intro k
              have hkL : (⟨k.val, by omega⟩ : Fin (n₁ + n₂)) =
                  Fin.castAdd n₂ ⟨k.val, by have := tCol.isLt; omega⟩ := Fin.ext rfl
              rw [hkL, hcat_apply_castAdd, hcat_apply_castAdd]
              rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp k.isLt) with heq | hlt
              · have hk_eq : (⟨k.val, by have := tCol.isLt; omega⟩ : Fin n₁) = tCol := Fin.ext heq
                rw [hk_eq, ha_eq, hb_eq, hZ₁_top_tCol, hZ₁_top_tCol]
              · rw [hZ₁_lt_tCol _ _ (Fin.lt_def.mpr hlt), hZ₁_lt_tCol _ _ (Fin.lt_def.mpr hlt)]
            have hcat_le : RowLexLE T
                (Fin.addCases (fun k : Fin (t + 1) ↦ hcat Z₁ Z₂ a ⟨k.val, by omega⟩)
                  (fun k : Fin n_tail_all ↦ hcat Z₁ Z₂ a ⟨(t + 1) + k.val, by omega⟩))
                (Fin.addCases (fun k : Fin (t + 1) ↦ hcat Z₁ Z₂ a ⟨k.val, by omega⟩)
                  (fun k : Fin n_tail_all ↦ hcat Z₁ Z₂ b ⟨(t + 1) + k.val, by omega⟩)) :=
              rowLexLE_hcat_right htail_le
            refine rowLexLE_of_colCast hn_all_eq.symm (fun k ↦ ?_) (fun k ↦ ?_) hcat_le
            · by_cases hk : (k : ℕ) < t + 1
              · let k' : Fin (t + 1) := ⟨k.val, hk⟩
                have hfc : finCongr hn_all_eq.symm k = Fin.castAdd n_tail_all k' := by ext; rfl
                rw [hfc, Fin.addCases_left]
              · let k' : Fin n_tail_all := ⟨k.val - (t + 1), by omega⟩
                have hfc : finCongr hn_all_eq.symm k = Fin.natAdd (t + 1) k' := by
                  ext; simp [k']; omega
                rw [hfc, Fin.addCases_right]
                congr 1; ext; dsimp [k']; omega
            · by_cases hk : (k : ℕ) < t + 1
              · let k' : Fin (t + 1) := ⟨k.val, hk⟩
                have hfc : finCongr hn_all_eq.symm k = Fin.castAdd n_tail_all k' := by ext; rfl
                rw [hfc, Fin.addCases_left, hpre_eq k']
              · let k' : Fin n_tail_all := ⟨k.val - (t + 1), by omega⟩
                have hfc : finCongr hn_all_eq.symm k = Fin.natAdd (t + 1) k' := by
                  ext; simp [k']; omega
                rw [hfc, Fin.addCases_right]
                congr 1; ext; dsimp [k']; omega
          · -- a in top block, b in bottom block: col tCol is 1 vs 0!
            let j₂ : Fin m₂ := ⟨b.val - m₁, by omega⟩
            have hb_eq : b = rowBot j₂ := by ext; simp [rowBot, eR, j₂]; omega
            left
            refine rowLexLT_of_col_one_zero hord (Fin.castAdd n₂ tCol) (fun j hj ↦ ?_)
              (by rw [ha_eq, hcat_apply_castAdd, hZ₁_top_tCol])
              (by rw [hb_eq, hcat_apply_castAdd, hZ₁_bot_tCol]) hnt
            have hjt : (j : ℕ) < t := Fin.lt_def.mp hj
            have hjL : j = Fin.castAdd n₂ ⟨j.val, by have := tCol.isLt; omega⟩ := Fin.ext rfl
            rw [hjL, hcat_apply_castAdd, hcat_apply_castAdd,
              hZ₁_lt_tCol _ _ (Fin.lt_def.mpr hjt), hZ₁_lt_tCol _ _ (Fin.lt_def.mpr hjt)]
        · -- Both a and b in bottom block
          let i₂ : Fin m₂ := ⟨a.val - m₁, by omega⟩
          let j₂ : Fin m₂ := ⟨b.val - m₁, by omega⟩
          have ha_eq : a = rowBot i₂ := by ext; simp [rowBot, eR, i₂]; omega
          have hb_eq : b = rowBot j₂ := by ext; simp [rowBot, eR, j₂]; omega
          have hij : i₂ ≤ j₂ := Fin.le_def.mpr (by
            have : a.val ≤ b.val := hab; dsimp [i₂, j₂]; omega)
          have htail_le : RowLexLE T
              (fun k : Fin n_tail_all ↦ hcat Z₁ Z₂ a ⟨(t + 1) + k.val, by omega⟩)
              (fun k : Fin n_tail_all ↦ hcat Z₁ Z₂ b ⟨(t + 1) + k.val, by omega⟩) :=
            rowLexLE_of_colCast hn_tail_eq
              (fun k ↦ by have h := hZ_bot_tail i₂ k; rwa [← ha_eq] at h)
              (fun k ↦ by have h := hZ_bot_tail j₂ k; rwa [← hb_eq] at h) (hS4_C i₂ j₂ hij)
          have hpre_eq : ∀ k : Fin (t + 1),
              hcat Z₁ Z₂ a ⟨k.val, by omega⟩ = hcat Z₁ Z₂ b ⟨k.val, by omega⟩ := by
            intro k
            have hkL : (⟨k.val, by omega⟩ : Fin (n₁ + n₂)) =
                Fin.castAdd n₂ ⟨k.val, by have := tCol.isLt; omega⟩ := Fin.ext rfl
            rw [hkL, hcat_apply_castAdd, hcat_apply_castAdd]
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp k.isLt) with heq | hlt
            · have hk_eq : (⟨k.val, by have := tCol.isLt; omega⟩ : Fin n₁) = tCol := Fin.ext heq
              rw [hk_eq, ha_eq, hb_eq, hZ₁_bot_tCol, hZ₁_bot_tCol]
            · rw [hZ₁_lt_tCol _ _ (Fin.lt_def.mpr hlt), hZ₁_lt_tCol _ _ (Fin.lt_def.mpr hlt)]
          have hcat_le : RowLexLE T
              (Fin.addCases (fun k : Fin (t + 1) ↦ hcat Z₁ Z₂ a ⟨k.val, by omega⟩)
                (fun k : Fin n_tail_all ↦ hcat Z₁ Z₂ a ⟨(t + 1) + k.val, by omega⟩))
              (Fin.addCases (fun k : Fin (t + 1) ↦ hcat Z₁ Z₂ a ⟨k.val, by omega⟩)
                (fun k : Fin n_tail_all ↦ hcat Z₁ Z₂ b ⟨(t + 1) + k.val, by omega⟩)) :=
            rowLexLE_hcat_right htail_le
          refine rowLexLE_of_colCast hn_all_eq.symm (fun k ↦ ?_) (fun k ↦ ?_) hcat_le
          · by_cases hk : (k : ℕ) < t + 1
            · let k' : Fin (t + 1) := ⟨k.val, hk⟩
              have hfc : finCongr hn_all_eq.symm k = Fin.castAdd n_tail_all k' := by ext; rfl
              rw [hfc, Fin.addCases_left]
            · let k' : Fin n_tail_all := ⟨k.val - (t + 1), by omega⟩
              have hfc : finCongr hn_all_eq.symm k = Fin.natAdd (t + 1) k' := by
                ext; simp [k']; omega
              rw [hfc, Fin.addCases_right]
              congr 1; ext; dsimp [k']; omega
          · by_cases hk : (k : ℕ) < t + 1
            · let k' : Fin (t + 1) := ⟨k.val, hk⟩
              have hfc : finCongr hn_all_eq.symm k = Fin.castAdd n_tail_all k' := by ext; rfl
              rw [hfc, Fin.addCases_left, hpre_eq k']
            · let k' : Fin n_tail_all := ⟨k.val - (t + 1), by omega⟩
              have hfc : finCongr hn_all_eq.symm k = Fin.natAdd (t + 1) k' := by
                ext; simp [k']; omega
              rw [hfc, Fin.addCases_right]
              congr 1; ext; dsimp [k']; omega
      · -- (S2) on Z₂
        rw [hZ₂_eq]
        intro j i hne hprev
        by_cases hjs : (j : ℕ) < s
        · let js : Fin s := ⟨j.val, hjs⟩
          have hj_eq : j = colS js := by ext; rfl
          by_cases hi1 : i.val < m₁
          · let i₁ : Fin m₁ := ⟨i.val, hi1⟩
            have hi_eq : i = rowTop i₁ := by ext; rfl
            rw [hi_eq, hj_eq, hZ₂_top_colS] at hne ⊢
            refine hS2_B₂ js i₁ hne fun k hk ↦ ?_
            have hk_lt : rowTop k < i := by
              rw [hi_eq]; exact Fin.lt_def.mpr (Fin.lt_def.mp hk)
            have h0 := hprev (rowTop k) hk_lt
            rwa [hj_eq, hZ₂_top_colS] at h0
          · exfalso
            rcases no_zero_col_of_monomial_mul hP hM hB₂_no_zero_col js with ⟨k, hk⟩
            have hk_lt : rowTop k < i := Fin.lt_def.mpr (by simp [rowTop, eR]; omega)
            have h0 := hprev (rowTop k) hk_lt
            rw [hj_eq, hZ₂_top_colS] at h0
            exact hk h0
        · let j₂ : Fin n₂' := ⟨j.val - s, by omega⟩
          have hj_eq : j = colN2' j₂ := by ext; simp [colN2', eC, j₂]; omega
          by_cases hi1 : i.val < m₁
          · let i₁ : Fin m₁ := ⟨i.val, hi1⟩
            have hi_eq : i = rowTop i₁ := by ext; rfl
            rw [hi_eq, hj_eq, hZ₂_top_colN2'] at hne
            exact (hne rfl).elim
          · let i₂ : Fin m₂ := ⟨i.val - m₁, by omega⟩
            have hi_eq : i = rowBot i₂ := by ext; simp [rowBot, eR, i₂]; omega
            rw [hi_eq, hj_eq, hZ₂_bot_colN2'] at hne ⊢
            refine hS2_C j₂ i₂ hne fun k hk ↦ ?_
            have hk_lt : rowBot k < i := by
              rw [hi_eq]; exact Fin.lt_def.mpr (by
                have hlt : k.val < i₂.val := Fin.lt_def.mp hk
                simp [rowBot, eR]; omega)
            have h0 := hprev (rowBot k) hk_lt
            rwa [hj_eq, hZ₂_bot_colN2'] at h0
      · -- (S3)' on Z₂
        rw [hZ₂_eq]
        intro i hne hprev
        by_cases hi1 : i.val < m₁
        · let i₁ : Fin m₁ := ⟨i.val, hi1⟩
          have hi_eq : i = rowTop i₁ := by ext; rfl
          have hPBM_ne : (P * B₂ * M) i₁ ≠ 0 := by
            intro h0
            apply hne
            funext j
            by_cases hjs : (j : ℕ) < s
            · let js : Fin s := ⟨j.val, hjs⟩
              have hj_eq : j = colS js := by ext; rfl
              rw [hi_eq, hj_eq, hZ₂_top_colS]
              exact congrFun h0 js
            · let j₂ : Fin n₂' := ⟨j.val - s, by omega⟩
              have hj_eq : j = colN2' j₂ := by ext; simp [colN2', eC, j₂]; omega
              rw [hi_eq, hj_eq, hZ₂_top_colN2']
              rfl
          have hPBM_prev : ∀ k : Fin m₁, k < i₁ → (P * B₂ * M) k = 0 := by
            intro k hk
            have hk_lt : rowTop k < i := by rw [hi_eq]; exact Fin.lt_def.mpr (Fin.lt_def.mp hk)
            have h0 := hprev (rowTop k) hk_lt
            funext js
            rw [← hZ₂_top_colS]
            exact congrFun h0 (colS js)
          rcases hS3'_B₂ i₁ hPBM_ne hPBM_prev with ⟨k, hk1, hks, h1, h0⟩
          refine ⟨k, hk1, by omega, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · let js : Fin s := ⟨j.val, Nat.lt_of_lt_of_le hj hks⟩
            have hj_eq : j = colS js := by ext; rfl
            rw [hi_eq, hj_eq, hZ₂_top_colS]
            exact h1 js hj
          · by_cases hjs : (j : ℕ) < s
            · let js : Fin s := ⟨j.val, hjs⟩
              have hj_eq : j = colS js := by ext; rfl
              rw [hi_eq, hj_eq, hZ₂_top_colS]
              exact h0 js hj
            · let j₂ : Fin n₂' := ⟨j.val - s, by omega⟩
              have hj_eq : j = colN2' j₂ := by ext; simp [colN2', eC, j₂]; omega
              rw [hi_eq, hj_eq, hZ₂_top_colN2']
        · -- i is in bottom block; this forces s = 0 (since P * B₂ * M has no zero column!)
          have hs0 : s = 0 := by
            by_contra hs_ne
            have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
            rcases no_zero_col_of_monomial_mul hP hM hB₂_no_zero_col ⟨0, hs_pos⟩ with ⟨k, hk⟩
            have hk_lt : rowTop k < i := Fin.lt_def.mpr (by simp [rowTop, eR]; omega)
            have h0 := congrFun (hprev (rowTop k) hk_lt) (colS ⟨0, hs_pos⟩)
            rw [hZ₂_top_colS] at h0
            exact hk h0
          let i₂ : Fin m₂ := ⟨i.val - m₁, by omega⟩
          have hi_eq : i = rowBot i₂ := by ext; simp [rowBot, eR, i₂]; omega
          have hC_ne : (M₁' * C₂ * M₂') i₂ ≠ 0 := by
            intro h0
            apply hne
            funext j
            let j₂ : Fin n₂' := ⟨j.val - s, by omega⟩
            have hj_eq : j = colN2' j₂ := by ext; simp [colN2', eC, j₂, hs0]
            rw [hi_eq, hj_eq, hZ₂_bot_colN2']
            exact congrFun h0 j₂
          have hC_prev : ∀ k : Fin m₂, k < i₂ → (M₁' * C₂ * M₂') k = 0 := by
            intro k hk
            have hk_lt : rowBot k < i := by
              rw [hi_eq]; exact Fin.lt_def.mpr (by
                have hlt : k.val < i₂.val := Fin.lt_def.mp hk
                simp [rowBot, eR]; omega)
            have h0 := hprev (rowBot k) hk_lt
            funext j₂
            rw [← hZ₂_bot_colN2']
            exact congrFun h0 (colN2' j₂)
          rcases hS3'_C i₂ hC_ne hC_prev with ⟨k, hk1, hkn, h1, h0⟩
          refine ⟨k, hk1, by omega, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · let j₂ : Fin n₂' := ⟨j.val - s, by omega⟩
            have hj_eq : j = colN2' j₂ := by ext; simp [colN2', eC, j₂, hs0]
            rw [hi_eq, hj_eq, hZ₂_bot_colN2']
            exact h1 j₂ (by dsimp [j₂]; omega)
          · let j₂ : Fin n₂' := ⟨j.val - s, by omega⟩
            have hj_eq : j = colN2' j₂ := by ext; simp [colN2', eC, j₂, hs0]
            rw [hi_eq, hj_eq, hZ₂_bot_colN2']
            exact h0 j₂ (by dsimp [j₂]; omega)

/-- **Lemma 2.2**: Given $A_1 \in T_0^{m \times n_1}$ and
$A_2 \in T_0^{m \times n_2}$ and a linear order on $T_0$ with $\min(T_0) = 1$ and $\max(T_0) = 0$,
there exist monomial $T_0$-matrices $M_1 \in \mathbb{M}_m$ and $M_2 \in \mathbb{M}_{n_2}$ such
that $\begin{bmatrix} M_1 A_1 & M_1 A_2 M_2 \end{bmatrix}$ satisfies `(S1)` and `(S4)`, and
$M_1 A_2 M_2$ satisfies `(S2)` and `(S3)'`. -/
theorem lemma_P2 {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {m n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin m) (Fin n₁) R} {A₂ : Matrix (Fin m) (Fin n₂) R}
    (hA₁ : A₁ ∈ tZeroMatrices T m n₁) (hA₂ : A₂ ∈ tZeroMatrices T m n₂) :
    ∃ M₁ ∈ monomialTMatrices T m, ∃ M₂ ∈ monomialTMatrices T n₂,
      HasRowFirstNonzeroOne (hcat (M₁ * A₁) (M₁ * A₂ * M₂)) ∧
      HasRowsLexOrdered T (hcat (M₁ * A₁) (M₁ * A₂ * M₂)) ∧
      HasColFirstNonzeroOne (M₁ * A₂ * M₂) ∧
      HasFirstNonzeroRowOnesZeros (M₁ * A₂ * M₂) :=
  lemma_P2_aux hord m n₁ n₂ A₁ A₂ hA₁ hA₂

end Papers.arxiv_1610_07389

end
