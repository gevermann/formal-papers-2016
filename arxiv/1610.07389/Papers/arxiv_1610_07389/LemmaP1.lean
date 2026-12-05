module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akihiro Munemasa and Pritta Etriana Putri, "Transforming a matrix into a standard form",
arXiv:1610.07389 (v1), https://arxiv.org/abs/1610.07389. Original paper copyright (c) 2016
Akihiro Munemasa and Pritta Etriana Putri, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1610_07389.BlockHelpers

/-!
# Lemma 2.1

Formalization of Lemma 2.1 from `arXiv:1610.07389v1` (Section 2, lines 196–277):
for any $A_1 \in T_0^{m \times n_1}$ and $A_2 \in T_0^{m \times n_2}$, there exist a permutation
matrix $P \in \mathbb{P}_m$ and a monomial $T_0$-matrix $M \in \mathbb{M}_{n_2}$ such that
$P A_2 M$ satisfies `(S2)` and `(S3)'`, and $\begin{bmatrix} P A_1 & P A_2 M \end{bmatrix}$
satisfies `(S4)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1610_07389`:

- `lemma_P1`: Lemma 2.1 (`main.tex`, lines 196–277).

## Source correspondence

- `main.tex` (`arXiv:1610.07389v1`):
  - Section 2, Lemma 2.1 (lines 196–277): `lemma_P1`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1610_07389

variable {R : Type*} [CommRing R]

private lemma reindex_mul_left {a b n : ℕ} (e : Fin a ≃ Fin b)
    (P : Matrix (Fin a) (Fin a) R) (X : Matrix (Fin b) (Fin n) R) :
    Matrix.reindex e.symm (Equiv.refl (Fin n)) (Matrix.reindex e e P * X) =
      P * Matrix.reindex e.symm (Equiv.refl (Fin n)) X := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.coe_refl, id_eq, Matrix.mul_apply]
  rw [← Equiv.sum_comp e]
  simp

private lemma reindex_mul_right {a b n p : ℕ} (e : Fin a ≃ Fin b)
    (X : Matrix (Fin b) (Fin n) R) (Y : Matrix (Fin n) (Fin p) R) :
    Matrix.reindex e.symm (Equiv.refl (Fin p)) (X * Y) =
      Matrix.reindex e.symm (Equiv.refl (Fin n)) X * Y := by
  ext i j
  simp [Matrix.mul_apply]

private lemma vcat_zero_mul {m₁ m₂ n p : ℕ} (B : Matrix (Fin m₂) (Fin n) R)
    (M : Matrix (Fin n) (Fin p) R) :
    vcat (0 : Matrix (Fin m₁) (Fin n) R) B * M =
      vcat (0 : Matrix (Fin m₁) (Fin p) R) (B * M) := by
  ext i j
  cases i using Fin.addCases <;> simp [Matrix.mul_apply]

private theorem lemma_P1_aux {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) :
    ∀ n₂ : ℕ, ∀ m : ℕ, ∀ (n₁ : ℕ) (A₁ : Matrix (Fin m) (Fin n₁) R)
      (A₂ : Matrix (Fin m) (Fin n₂) R),
      A₁ ∈ tZeroMatrices T m n₁ → A₂ ∈ tZeroMatrices T m n₂ →
      ∃ P ∈ permMatrices R m, ∃ M ∈ monomialTMatrices T n₂,
        HasColFirstNonzeroOne (P * A₂ * M) ∧
        HasFirstNonzeroRowOnesZeros (P * A₂ * M) ∧
        HasRowsLexOrdered T (hcat (P * A₁) (P * A₂ * M)) := by
  classical
  intro n₂
  induction n₂ using Nat.strongRecOn with
  | ind n₂ ih_n₂ =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih_m =>
      intro n₁ A₁ A₂ hA₁ hA₂
      by_cases hA₂0 : A₂ = 0
      · subst hA₂0
        obtain ⟨P, hP, hlex⟩ := exists_perm_hasRowsLexOrdered hA₁
        refine ⟨P, hP, 1, one_mem_monomialTMatrices T n₂, ?_, ?_, ?_⟩
        · simp only [Matrix.mul_zero, Matrix.zero_mul]
          intro j i hne _
          exact (hne rfl).elim
        · simp only [Matrix.mul_zero, Matrix.zero_mul]
          intro i hne _
          exact (hne rfl).elim
        · simp only [Matrix.mul_zero, Matrix.zero_mul]
          exact hasRowsLexOrdered_hcat_zero_right hlex
      · have hm_pos : 0 < m := by
          by_contra hm0
          have hm : m = 0 := Nat.eq_zero_of_not_pos hm0
          subst hm
          apply hA₂0
          ext i
          exact i.elim0
        -- Step 1: WLOG sort A₁ into lexicographical order
        obtain ⟨P₀, hP₀, hlexA₁⟩ := exists_perm_hasRowsLexOrdered hA₁
        let B₁ : Matrix (Fin m) (Fin n₁) R := P₀ * A₁
        let B₂ : Matrix (Fin m) (Fin n₂) R := P₀ * A₂
        have hB₁_mem : B₁ ∈ tZeroMatrices T m n₁ :=
          mul_mem_tZeroMatrices_left (permMatrices_subset_monomialTMatrices T m hP₀) hA₁
        have hB₂_mem : B₂ ∈ tZeroMatrices T m n₂ :=
          mul_mem_tZeroMatrices_left (permMatrices_subset_monomialTMatrices T m hP₀) hA₂
        have hB₂_ne : B₂ ≠ 0 := by
          intro h0
          apply hA₂0
          rcases exists_inv_mem_monomialTMatrices
            (permMatrices_subset_monomialTMatrices T m hP₀) with ⟨N₀, _, _, hNP⟩
          calc
            A₂ = 1 * A₂ := (Matrix.one_mul A₂).symm
            _ = (N₀ * P₀) * A₂ := by rw [hNP]
            _ = N₀ * B₂ := by simp [B₂, Matrix.mul_assoc]
            _ = 0 := by rw [h0, Matrix.mul_zero]
        suffices hgoal : ∃ P ∈ permMatrices R m, ∃ M ∈ monomialTMatrices T n₂,
            HasColFirstNonzeroOne (P * B₂ * M) ∧
            HasFirstNonzeroRowOnesZeros (P * B₂ * M) ∧
            HasRowsLexOrdered T (hcat (P * B₁) (P * B₂ * M)) by
          rcases hgoal with ⟨P, hP, M, hM, hS2, hS3', hS4⟩
          refine ⟨P * P₀, mul_mem_permMatrices hP hP₀, M, hM, ?_, ?_, ?_⟩
          · simpa [B₂, Matrix.mul_assoc] using hS2
          · simpa [B₂, Matrix.mul_assoc] using hS3'
          · simpa [B₁, B₂, Matrix.mul_assoc] using hS4
        -- Step 2: Identify the first constant-row block of B₁
        let a₀ : Fin n₁ → R := B₁ ⟨0, hm_pos⟩
        let eqA₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ B₁ i = a₀
        let m₁ : ℕ := eqA₀.card
        have hm₁_pos : 0 < m₁ := by
          have h0mem : (⟨0, hm_pos⟩ : Fin m) ∈ eqA₀ := by simp [eqA₀, a₀]
          exact Finset.card_pos.mpr ⟨⟨0, hm_pos⟩, h0mem⟩
        have hm₁_le : m₁ ≤ m := by
          simpa [m₁] using (Finset.card_le_univ eqA₀)
        have hB₁_eq_iff : ∀ i : Fin m, B₁ i = a₀ ↔ (i : ℕ) < m₁ := by
          have hdown : ∀ i j : Fin m, j ≤ i → B₁ i = a₀ → B₁ j = a₀ := by
            intro i j hji hi
            have h0j : RowLexLE T a₀ (B₁ j) := hlexA₁ ⟨0, hm_pos⟩ j (Nat.zero_le _)
            have hji' : RowLexLE T (B₁ j) a₀ := hi ▸ hlexA₁ j i hji
            rcases h0j with hlt1 | heq1
            · rcases hji' with hlt2 | heq2
              · exact (RowLexLT.irrefl a₀ (hlt1.trans hlt2)).elim
              · exact heq2
            · exact heq1.symm
          have hset : eqA₀ = Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < m₁ := by
            by_cases hall : ∀ i : Fin m, B₁ i = a₀
            · have heqU : eqA₀ = Finset.univ := by
                ext i; simp [eqA₀, hall i]
              have hm₁_eq : m₁ = m := by simp [m₁, heqU]
              ext i
              simp [eqA₀, hall i, hm₁_eq]
            · push Not at hall
              let D : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ B₁ i ≠ a₀
              have hDne : D.Nonempty := by
                rcases hall with ⟨i, hi⟩
                exact ⟨i, by simp [D, hi]⟩
              let k : Fin m := D.min' hDne
              have hk_ne : B₁ k ≠ a₀ := by
                have hm := Finset.min'_mem D hDne
                simpa [D] using hm
              have heq_k : eqA₀ = Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k.val := by
                ext i
                simp only [eqA₀, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hi
                  by_contra hge
                  have hki : k ≤ i := Fin.le_def.mpr (Nat.le_of_not_lt hge)
                  exact hk_ne (hdown i k hki hi)
                · intro hik
                  by_contra hne
                  have hiD : i ∈ D := by simp [D, hne]
                  exact not_le_of_gt hik (Finset.min'_le D i hiD)
              have hcard_k : eqA₀.card = k.val := by
                rw [heq_k]
                exact card_filter_lt_eq (le_of_lt k.isLt)
              simpa [m₁, hcard_k] using heq_k
          intro i
          have hmem : i ∈ eqA₀ ↔ i ∈ Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < m₁ := by
            rw [hset]
          simpa [eqA₀] using hmem
        have hB₁_lt_of_ge : ∀ i : Fin m, m₁ ≤ (i : ℕ) → RowLexLT T a₀ (B₁ i) := by
          intro i hi
          have hne : B₁ i ≠ a₀ := fun h ↦ not_lt_of_ge hi ((hB₁_eq_iff i).mp h)
          exact (hlexA₁ ⟨0, hm_pos⟩ i (Nat.zero_le _)).resolve_right (Ne.symm hne)
        -- Step 3: Check whether the top m₁ rows of B₂ are all zero
        by_cases htop0 : ∀ i : Fin m, (i : ℕ) < m₁ → B₂ i = 0
        · -- Subcase C1: top block of B₂ is zero; delete first m₁ rows and use ih_m
          have hm₁_lt : m₁ < m := by
            by_contra hge
            have hm₁_eq : m₁ = m := le_antisymm hm₁_le (Nat.le_of_not_lt hge)
            apply hB₂_ne
            ext i j
            have hi : (i : ℕ) < m₁ := hm₁_eq.symm ▸ i.isLt
            exact congrFun (htop0 i hi) j
          let m₂ : ℕ := m - m₁
          have hm_add : m₁ + m₂ = m := Nat.add_sub_cancel' hm₁_le
          have hm₂_lt : m₂ < m := by omega
          let eRow : Fin (m₁ + m₂) ≃ Fin m := finCongr hm_add
          let B₁_bot : Matrix (Fin m₂) (Fin n₁) R :=
            Matrix.of fun i j ↦ B₁ (eRow (Fin.natAdd m₁ i)) j
          let B₂_bot : Matrix (Fin m₂) (Fin n₂) R :=
            Matrix.of fun i j ↦ B₂ (eRow (Fin.natAdd m₁ i)) j
          have hB₁_bot_mem : B₁_bot ∈ tZeroMatrices T m₂ n₁ :=
            fun i j ↦ hB₁_mem (eRow (Fin.natAdd m₁ i)) j
          have hB₂_bot_mem : B₂_bot ∈ tZeroMatrices T m₂ n₂ :=
            fun i j ↦ hB₂_mem (eRow (Fin.natAdd m₁ i)) j
          obtain ⟨P', hP', M, hM, hS2', hS3'', hS4'⟩ :=
            ih_m m₂ hm₂_lt n₁ B₁_bot B₂_bot hB₁_bot_mem hB₂_bot_mem
          let P_blk : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) R :=
            blockDiag (1 : Matrix (Fin m₁) (Fin m₁) R) P'
          have hP_blk : P_blk ∈ permMatrices R (m₁ + m₂) :=
            blockDiag_mem_permMatrices (one_mem_permMatrices m₁) hP'
          let P : Matrix (Fin m) (Fin m) R := Matrix.reindex eRow eRow P_blk
          have hP : P ∈ permMatrices R m := permMatrices_cast hm_add hP_blk
          let B₁_top : Matrix (Fin m₁) (Fin n₁) R := Matrix.of fun _ j ↦ a₀ j
          have hB₁_vcat : Matrix.reindex eRow.symm (Equiv.refl _) B₁ = vcat B₁_top B₁_bot := by
            ext i j
            cases i using Fin.addCases with
            | left i₁ =>
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                Equiv.refl_symm, Equiv.coe_refl, id_eq, vcat_apply_castAdd, B₁_top, Matrix.of_apply]
              have hlt : (eRow (Fin.castAdd m₂ i₁) : ℕ) < m₁ := by simp [eRow]
              exact congrFun ((hB₁_eq_iff _).mpr hlt) j
            | right i₂ => simp [B₁_bot]
          have hB₂_vcat : Matrix.reindex eRow.symm (Equiv.refl _) B₂ =
              vcat (0 : Matrix (Fin m₁) (Fin n₂) R) B₂_bot := by
            ext i j
            cases i using Fin.addCases with
            | left i₁ =>
              simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                Equiv.refl_symm, Equiv.coe_refl, id_eq, vcat_apply_castAdd, Matrix.zero_apply]
              have hlt : (eRow (Fin.castAdd m₂ i₁) : ℕ) < m₁ := by simp [eRow]
              exact congrFun (htop0 _ hlt) j
            | right i₂ => simp [B₂_bot]
          have hPB₁_eq : Matrix.reindex eRow.symm (Equiv.refl _) (P * B₁) =
              vcat B₁_top (P' * B₁_bot) := by
            calc
              Matrix.reindex eRow.symm (Equiv.refl _) (P * B₁)
                = P_blk * Matrix.reindex eRow.symm (Equiv.refl _) B₁ :=
                    reindex_mul_left eRow P_blk B₁
              _ = P_blk * vcat B₁_top B₁_bot := by rw [hB₁_vcat]
              _ = vcat B₁_top (P' * B₁_bot) := by simp [P_blk, blockDiag_mul_vcat]
          have hPB₂M_eq : Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂ * M) =
              vcat (0 : Matrix (Fin m₁) (Fin n₂) R) (P' * B₂_bot * M) := by
            calc
              Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂ * M)
                = Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂) * M :=
                    reindex_mul_right eRow (P * B₂) M
              _ = (P_blk * Matrix.reindex eRow.symm (Equiv.refl _) B₂) * M := by
                    rw [reindex_mul_left eRow P_blk B₂]
              _ = (P_blk * vcat (0 : Matrix (Fin m₁) (Fin n₂) R) B₂_bot) * M := by
                    rw [hB₂_vcat]
              _ = vcat (0 : Matrix (Fin m₁) (Fin n₂) R) (P' * B₂_bot) * M := by
                    simp [P_blk, blockDiag_mul_vcat]
              _ = vcat (0 : Matrix (Fin m₁) (Fin n₂) R) (P' * B₂_bot * M) :=
                    vcat_zero_mul (P' * B₂_bot) M
          refine ⟨P, hP, M, hM, ?_, ?_, ?_⟩
          · -- (S2)
            have hS2_vcat := hasColFirstNonzeroOne_vcat_zero (m₁ := m₁) hS2'
            rw [← hPB₂M_eq] at hS2_vcat
            intro j i hne hprev
            have hne' : Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂ * M) (eRow.symm i) j ≠ 0 :=
              by simpa using hne
            have hprev' : ∀ i' : Fin (m₁ + m₂), i' < eRow.symm i →
                Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂ * M) i' j = 0 := by
              intro i' hi'
              have hi'' : eRow i' < i := Fin.lt_def.mpr (Fin.lt_def.mp hi')
              simpa using hprev (eRow i') hi''
            simpa using hS2_vcat j (eRow.symm i) hne' hprev'
          · -- (S3)'
            have hS3_vcat := hasFirstNonzeroRowOnesZeros_vcat_zero (m₁ := m₁) hS3''
            rw [← hPB₂M_eq] at hS3_vcat
            intro i hne hprev
            have hne' : Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂ * M) (eRow.symm i) ≠ 0 := by
              intro h0; apply hne; funext j; simpa using congrFun h0 j
            have hprev' : ∀ i' : Fin (m₁ + m₂), i' < eRow.symm i →
                Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂ * M) i' = 0 := by
              intro i' hi'
              have hi'' : eRow i' < i := Fin.lt_def.mpr (Fin.lt_def.mp hi')
              funext j
              simpa using congrFun (hprev (eRow i') hi'') j
            simpa using hS3_vcat (eRow.symm i) hne' hprev'
          · -- (S4)
            have htop_lex : HasRowsLexOrdered T
                (hcat B₁_top (0 : Matrix (Fin m₁) (Fin n₂) R)) := by
              intro i₁ i₂ _
              right
              funext j
              cases j using Fin.addCases <;> simp [B₁_top]
            have hcross : ∀ (i₁ : Fin m₁) (i₂ : Fin m₂),
                RowLexLE T (hcat B₁_top (0 : Matrix (Fin m₁) (Fin n₂) R) i₁)
                  (hcat (P' * B₁_bot) (P' * B₂_bot * M) i₂) := by
              intro i₁ i₂
              rcases hP' with ⟨σ', rfl⟩
              have hlt_left : RowLexLT T a₀ ((σ'.permMatrix R * B₁_bot) i₂) := by
                have hrow_eq : (σ'.permMatrix R * B₁_bot) i₂ =
                    B₁ (eRow (Fin.natAdd m₁ (σ' i₂))) := by
                  funext j
                  simp [B₁_bot]
                rw [hrow_eq]
                exact hB₁_lt_of_ge _ (by simp [eRow])
              rw [hcat_row, hcat_row]
              left
              exact rowLexLT_hcat_of_left hlt_left
            have hS4_vcat : HasRowsLexOrdered T
                (vcat (hcat B₁_top (0 : Matrix (Fin m₁) (Fin n₂) R))
                  (hcat (P' * B₁_bot) (P' * B₂_bot * M))) :=
              hasRowsLexOrdered_vcat htop_lex hS4' hcross
            rw [← hcat_vcat, ← hPB₁_eq, ← hPB₂M_eq] at hS4_vcat
            intro i₁ i₂ hij
            have hij' : eRow.symm i₁ ≤ eRow.symm i₂ := Fin.le_def.mpr (Fin.le_def.mp hij)
            have hres := hS4_vcat (eRow.symm i₁) (eRow.symm i₂) hij'
            have heq1 : hcat (Matrix.reindex eRow.symm (Equiv.refl _) (P * B₁))
                (Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂ * M)) (eRow.symm i₁) =
                hcat (P * B₁) (P * B₂ * M) i₁ := by
              funext j; cases j using Fin.addCases <;> simp
            have heq2 : hcat (Matrix.reindex eRow.symm (Equiv.refl _) (P * B₁))
                (Matrix.reindex eRow.symm (Equiv.refl _) (P * B₂ * M)) (eRow.symm i₂) =
                hcat (P * B₁) (P * B₂ * M) i₂ := by
              funext j; cases j using Fin.addCases <;> simp
            rwa [heq1, heq2] at hres
        · -- Subcase C2: some row in top m₁ rows of B₂ is nonzero
          push Not at htop0
          let topIdx : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < m₁
          have htop_ne : topIdx.Nonempty := by
            rcases htop0 with ⟨i, hi, _⟩
            exact ⟨i, by simp [topIdx, hi]⟩
          let suppCard : Fin m → ℕ :=
            fun i ↦ (Finset.univ.filter fun j : Fin n₂ ↦ B₂ i j ≠ 0).card
          obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image topIdx suppCard htop_ne
          have hi₀_lt : (i₀ : ℕ) < m₁ := (Finset.mem_filter.mp hi₀_mem).2
          let s : ℕ := suppCard i₀
          have hs_pos : 0 < s := by
            rcases htop0 with ⟨i, hi, hne⟩
            have hi_mem : i ∈ topIdx := by simp [topIdx, hi]
            have hne_ex : ∃ j : Fin n₂, B₂ i j ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hne (funext hall)
            rcases hne_ex with ⟨j, hj⟩
            have hpos_i : 0 < suppCard i := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
            exact Nat.lt_of_lt_of_le hpos_i (hi₀_max i hi_mem)
          have hs_le : s ≤ n₂ := by
            simpa [s, suppCard] using
              (Finset.card_le_univ (Finset.univ.filter fun j : Fin n₂ ↦ B₂ i₀ j ≠ 0))
          obtain ⟨M₀, hM₀, hrow_i₀⟩ :=
            exists_monomial_row_onesZeros (T := T) (fun j ↦ hB₂_mem i₀ j)
          have hB₂M₀_mem : B₂ * M₀ ∈ tZeroMatrices T m n₂ :=
            mul_mem_tZeroMatrices_right hB₂_mem hM₀
          have hB₂M₀_i₀ : ∀ j : Fin n₂, (B₂ * M₀) i₀ j = if (j : ℕ) < s then 1 else 0 := by
            intro j
            simpa [Matrix.mul_apply, s, suppCard] using hrow_i₀ j
          by_cases hs_eq : s = n₂
          · -- Case s = n₂: row i₀ of B₂ * M₀ is all ones; sort hcat B₁ (B₂ * M₀)
            have hcat_mem : hcat B₁ (B₂ * M₀) ∈ tZeroMatrices T m (n₁ + n₂) :=
              hcat_mem_tZeroMatrices_iff.mpr ⟨hB₁_mem, hB₂M₀_mem⟩
            obtain ⟨P, hP, hlex⟩ := exists_perm_hasRowsLexOrdered hcat_mem
            have hP_hcat : P * hcat B₁ (B₂ * M₀) = hcat (P * B₁) (P * B₂ * M₀) := by
              ext i j
              cases j using Fin.addCases <;> simp [mul_hcat, Matrix.mul_assoc]
            rw [hP_hcat] at hlex
            have hi₀_min : ∀ i : Fin m, RowLexLE T (hcat B₁ (B₂ * M₀) i₀)
                (hcat B₁ (B₂ * M₀) i) := by
              intro i
              by_cases hilt : (i : ℕ) < m₁
              · have heq_left : B₁ i₀ = B₁ i :=
                  ((hB₁_eq_iff i₀).mpr hi₀_lt).trans ((hB₁_eq_iff i).mpr hilt).symm
                have hright : RowLexLE T ((B₂ * M₀) i₀) ((B₂ * M₀) i) := by
                  refine rowLexLE_of_onesZeros_le_support hord hs_le (fun j ↦ hB₂M₀_mem i j)
                    hB₂M₀_i₀ ?_
                  rw [card_row_support_mul_monomial hM₀ i]
                  exact hi₀_max i (by simp [topIdx, hilt])
                rw [hcat_row, hcat_row, heq_left]
                exact rowLexLE_hcat_right (a₁ := B₁ i) hright
              · have hlt_left : RowLexLT T (B₁ i₀) (B₁ i) := by
                  rw [(hB₁_eq_iff i₀).mpr hi₀_lt]
                  exact hB₁_lt_of_ge i (Nat.le_of_not_lt hilt)
                rw [hcat_row, hcat_row]
                left
                exact rowLexLT_hcat_of_left hlt_left
            have hrow0_eq : hcat (P * B₁) (P * B₂ * M₀) ⟨0, hm_pos⟩ =
                hcat B₁ (B₂ * M₀) i₀ := by
              rcases hP with ⟨σ, rfl⟩
              have hle1 : RowLexLE T (hcat B₁ (B₂ * M₀) i₀)
                  (hcat (σ.permMatrix R * B₁) (σ.permMatrix R * B₂ * M₀) ⟨0, hm_pos⟩) := by
                have hrow : hcat (σ.permMatrix R * B₁) (σ.permMatrix R * B₂ * M₀) ⟨0, hm_pos⟩ =
                    hcat B₁ (B₂ * M₀) (σ ⟨0, hm_pos⟩) := by
                  funext j
                  cases j using Fin.addCases with
                  | left j₁ => simp
                  | right j₂ => simp [Matrix.mul_assoc]
                rw [hrow]
                exact hi₀_min (σ ⟨0, hm_pos⟩)
              have hle2 : RowLexLE T
                  (hcat (σ.permMatrix R * B₁) (σ.permMatrix R * B₂ * M₀) ⟨0, hm_pos⟩)
                  (hcat B₁ (B₂ * M₀) i₀) := by
                have hrow : hcat (σ.permMatrix R * B₁) (σ.permMatrix R * B₂ * M₀) (σ.symm i₀) =
                    hcat B₁ (B₂ * M₀) i₀ := by
                  funext j
                  cases j using Fin.addCases with
                  | left j₁ => simp
                  | right j₂ => simp [Matrix.mul_assoc]
                rw [← hrow]
                exact hlex ⟨0, hm_pos⟩ (σ.symm i₀) (Nat.zero_le _)
              rcases hle1 with hlt1 | heq1
              · rcases hle2 with hlt2 | heq2
                · exact (RowLexLT.irrefl _ (hlt1.trans hlt2)).elim
                · exact heq2
              · exact heq1.symm
            have hPB₂M₀_row0 : ∀ j : Fin n₂, (P * B₂ * M₀) ⟨0, hm_pos⟩ j = 1 := by
              intro j
              have h := congrFun hrow0_eq (Fin.natAdd n₁ j)
              simp only [hcat_apply_natAdd] at h
              have hjs : (j : ℕ) < s := hs_eq.symm ▸ j.isLt
              rw [h, hB₂M₀_i₀ j]
              simp [hjs]
            refine ⟨P, hP, M₀, hM₀, ?_, ?_, hlex⟩
            · intro j i hne hprev
              by_cases hi0 : i = ⟨0, hm_pos⟩
              · subst hi0; exact hPB₂M₀_row0 j
              · have hlt : (⟨0, hm_pos⟩ : Fin m) < i :=
                  Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv))
                have h01 : (0 : R) = 1 := (hprev ⟨0, hm_pos⟩ hlt).symm.trans (hPB₂M₀_row0 j)
                have : Subsingleton R := subsingleton_of_zero_eq_one h01
                exact Subsingleton.elim _ _
            · have hS3 : HasFirstRowOnesZeros (P * B₂ * M₀) := by
                intro _
                exact ⟨n₂, hs_eq ▸ hs_pos, le_rfl, fun j _ ↦ hPB₂M₀_row0 j,
                  fun j hj ↦ (not_lt_of_ge hj j.isLt).elim⟩
              exact hS3.hasFirstNonzeroRowOnesZeros
          · -- Case s < n₂: swap row 0 and row i₀, delete row 0, apply ih_n₂ on n₂' = n₂ - s
            let n₂' : ℕ := n₂ - s
            have hn₂_add : s + n₂' = n₂ := Nat.add_sub_cancel' hs_le
            have hn₂'_lt : n₂' < n₂ := by omega
            let P_swap : Matrix (Fin m) (Fin m) R :=
              (Equiv.swap (⟨0, hm_pos⟩ : Fin m) i₀).permMatrix R
            have hP_swap : P_swap ∈ permMatrices R m := permMatrix_mem_permMatrices _
            have hP_swap_B₁ : P_swap * B₁ = B₁ := by
              ext i j
              rw [permMatrix_mul_apply]
              by_cases h0 : i = ⟨0, hm_pos⟩
              · rw [h0, Equiv.swap_apply_left]
                exact congrFun ((hB₁_eq_iff i₀).mpr hi₀_lt) j
              · by_cases hi : i = i₀
                · rw [hi, Equiv.swap_apply_right]
                  exact congrFun ((hB₁_eq_iff i₀).mpr hi₀_lt).symm j
                · rw [Equiv.swap_apply_of_ne_of_ne h0 hi]
            let C₂ : Matrix (Fin m) (Fin n₂) R := P_swap * (B₂ * M₀)
            have hC₂_mem : C₂ ∈ tZeroMatrices T m n₂ :=
              mul_mem_tZeroMatrices_left (permMatrices_subset_monomialTMatrices T m hP_swap)
                hB₂M₀_mem
            have hC₂_row0 : ∀ j : Fin n₂, C₂ ⟨0, hm_pos⟩ j = if (j : ℕ) < s then 1 else 0 := by
              intro j
              simp only [C₂, P_swap, permMatrix_mul_apply, Equiv.swap_apply_left]
              exact hB₂M₀_i₀ j
            have hC₂_top_card : ∀ i : Fin m, (i : ℕ) < m₁ →
                (Finset.univ.filter fun j : Fin n₂ ↦ C₂ i j ≠ 0).card ≤ s := by
              intro i hi
              have hrow : C₂ i = (B₂ * M₀) (Equiv.swap (⟨0, hm_pos⟩ : Fin m) i₀ i) := by
                funext j; simp [C₂, P_swap]
              rw [hrow, card_row_support_mul_monomial hM₀]
              have hsw_lt : (Equiv.swap (⟨0, hm_pos⟩ : Fin m) i₀ i : ℕ) < m₁ := by
                by_cases h0 : i = ⟨0, hm_pos⟩
                · rw [h0, Equiv.swap_apply_left]; exact hi₀_lt
                · by_cases hi' : i = i₀
                  · rw [hi', Equiv.swap_apply_right]; exact hm₁_pos
                  · rw [Equiv.swap_apply_of_ne_of_ne h0 hi']; exact hi
              exact hi₀_max _ (by simp [topIdx, hsw_lt])
            let m' : ℕ := m - 1
            have hm_split : 1 + m' = m := by omega
            let eR : Fin (1 + m') ≃ Fin m := finCongr hm_split
            let eC : Fin (s + n₂') ≃ Fin n₂ := finCongr hn₂_add
            let A₁_tail : Matrix (Fin m') (Fin n₁) R :=
              Matrix.of fun i j ↦ B₁ (eR (Fin.natAdd 1 i)) j
            let C₂_left : Matrix (Fin m') (Fin s) R :=
              Matrix.of fun i j ↦ C₂ (eR (Fin.natAdd 1 i)) (eC (Fin.castAdd n₂' j))
            let A₁' : Matrix (Fin m') (Fin (n₁ + s)) R := hcat A₁_tail C₂_left
            let A₂' : Matrix (Fin m') (Fin n₂') R :=
              Matrix.of fun i j ↦ C₂ (eR (Fin.natAdd 1 i)) (eC (Fin.natAdd s j))
            have hA₁'_mem : A₁' ∈ tZeroMatrices T m' (n₁ + s) :=
              hcat_mem_tZeroMatrices_iff.mpr
                ⟨fun i j ↦ hB₁_mem _ j, fun i j ↦ hC₂_mem _ _⟩
            have hA₂'_mem : A₂' ∈ tZeroMatrices T m' n₂' :=
              fun i j ↦ hC₂_mem _ _
            obtain ⟨P', hP', M', hM', hS2', hS3'', hS4'⟩ :=
              ih_n₂ n₂' hn₂'_lt m' (n₁ + s) A₁' A₂' hA₁'_mem hA₂'_mem
            let P_ext_blk : Matrix (Fin (1 + m')) (Fin (1 + m')) R :=
              blockDiag (1 : Matrix (Fin 1) (Fin 1) R) P'
            let P_ext : Matrix (Fin m) (Fin m) R := Matrix.reindex eR eR P_ext_blk
            have hP_ext : P_ext ∈ permMatrices R m :=
              permMatrices_cast hm_split
                (blockDiag_mem_permMatrices (one_mem_permMatrices 1) hP')
            let M_ext_blk : Matrix (Fin (s + n₂')) (Fin (s + n₂')) R :=
              blockDiag (1 : Matrix (Fin s) (Fin s) R) M'
            let M_ext : Matrix (Fin n₂) (Fin n₂) R := Matrix.reindex eC eC M_ext_blk
            have hM_ext : M_ext ∈ monomialTMatrices T n₂ :=
              monomialTMatrices_cast hn₂_add
                (blockDiag_mem_monomialTMatrices (one_mem_monomialTMatrices T s) hM')
            let P_final : Matrix (Fin m) (Fin m) R := P_ext * P_swap
            let M_final : Matrix (Fin n₂) (Fin n₂) R := M₀ * M_ext
            have hP_final : P_final ∈ permMatrices R m := mul_mem_permMatrices hP_ext hP_swap
            have hM_final : M_final ∈ monomialTMatrices T n₂ := mul_mem_monomialTMatrices hM₀ hM_ext
            have hP_final_B₁ : P_final * B₁ = P_ext * B₁ := by
              dsimp only [P_final]
              rw [Matrix.mul_assoc, hP_swap_B₁]
            have hP_final_B₂M : P_final * B₂ * M_final = P_ext * C₂ * M_ext := by
              simp only [P_final, M_final, C₂, Matrix.mul_assoc]
            rcases hP' with ⟨σ', rfl⟩
            have hP_ext_mul_row0 : ∀ {p : ℕ} (X : Matrix (Fin m) (Fin p) R) (j : Fin p),
                (P_ext * X) ⟨0, hm_pos⟩ j = X ⟨0, hm_pos⟩ j := by
              intro p X j
              have h0eq : (⟨0, hm_pos⟩ : Fin m) = eR (Fin.castAdd m' 0) := by ext; rfl
              rw [h0eq, Matrix.mul_apply, ← Equiv.sum_comp eR, Fin.sum_univ_add]
              simp [P_ext, P_ext_blk, Matrix.one_apply]
            have hP_ext_mul_row0_B₁ : ∀ j : Fin n₁,
                (P_ext * B₁) ⟨0, hm_pos⟩ j = a₀ j :=
              fun j ↦ hP_ext_mul_row0 B₁ j
            have hP_ext_mul_succ_B₁ : ∀ (i : Fin m') (j : Fin n₁),
                (P_ext * B₁) (eR (Fin.natAdd 1 i)) j = (σ'.permMatrix R * A₁_tail) i j := by
              intro i j
              rw [Matrix.mul_apply, ← Equiv.sum_comp eR, Fin.sum_univ_add]
              simp [P_ext, P_ext_blk, A₁_tail, Matrix.mul_apply]
            have hP_ext_C₂M_row0 : ∀ j : Fin n₂,
                (P_ext * C₂ * M_ext) ⟨0, hm_pos⟩ j = if (j : ℕ) < s then 1 else 0 := by
              intro j
              rw [Matrix.mul_apply]
              have hsum : ∑ k : Fin n₂, (P_ext * C₂) ⟨0, hm_pos⟩ k * M_ext k j =
                  ∑ k : Fin n₂, (if (k : ℕ) < s then (1 : R) else 0) * M_ext k j := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hP_ext_mul_row0 C₂ k, hC₂_row0 k]
              rw [hsum, ← Equiv.sum_comp eC, Fin.sum_univ_add]
              have hleft_sum : ∑ x : Fin s,
                  (if (eC (Fin.castAdd n₂' x) : ℕ) < s then (1 : R) else 0) *
                    M_ext (eC (Fin.castAdd n₂' x)) j =
                  ∑ x : Fin s, M_ext (eC (Fin.castAdd n₂' x)) j := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                have hx : (eC (Fin.castAdd n₂' x) : ℕ) < s := by simp [eC]
                simp [hx]
              have hright_sum : ∑ x : Fin n₂',
                  (if (eC (Fin.natAdd s x) : ℕ) < s then (1 : R) else 0) *
                    M_ext (eC (Fin.natAdd s x)) j = 0 := by
                refine Finset.sum_eq_zero fun x _ ↦ ?_
                have hx : ¬ (eC (Fin.natAdd s x) : ℕ) < s := by simp [eC]
                simp [hx]
              rw [hleft_sum, hright_sum, add_zero]
              by_cases hjs : (j : ℕ) < s
              · simp only [hjs, ↓reduceIte]
                have hj_eq : j = eC (Fin.castAdd n₂' ⟨j.val, hjs⟩) := by ext; simp [eC]
                rw [hj_eq]
                have hterm : ∀ x : Fin s,
                    M_ext (eC (Fin.castAdd n₂' x)) (eC (Fin.castAdd n₂' ⟨j.val, hjs⟩)) =
                      (1 : Matrix (Fin s) (Fin s) R) x ⟨j.val, hjs⟩ := fun x ↦ by
                  simp only [M_ext, M_ext_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
                    Equiv.symm_apply_apply, blockDiag_apply_castAdd_castAdd]
                simp_rw [hterm]
                simp [Matrix.one_apply]
              · simp only [hjs, ↓reduceIte]
                have hsub : j.val - s < n₂' := by omega
                have hj_eq : j = eC (Fin.natAdd s ⟨j.val - s, hsub⟩) := by
                  ext; simp [eC]; omega
                rw [hj_eq]
                refine Finset.sum_eq_zero fun x _ ↦ ?_
                simp only [M_ext, M_ext_blk, Matrix.reindex_apply, Matrix.submatrix_apply,
                  Equiv.symm_apply_apply, blockDiag_apply_castAdd_natAdd]
            have hP_ext_C₂M_succ_left : ∀ (i : Fin m') (j : Fin s),
                (P_ext * C₂ * M_ext) (eR (Fin.natAdd 1 i)) (eC (Fin.castAdd n₂' j)) =
                  (σ'.permMatrix R * C₂_left) i j := by
              intro i j
              rw [Matrix.mul_apply, ← Equiv.sum_comp eC, Fin.sum_univ_add]
              have hright0 : ∑ x : Fin n₂',
                  (P_ext * C₂) (eR (Fin.natAdd 1 i)) (eC (Fin.natAdd s x)) *
                    M_ext (eC (Fin.natAdd s x)) (eC (Fin.castAdd n₂' j)) = 0 := by
                refine Finset.sum_eq_zero fun x _ ↦ ?_
                simp [M_ext, M_ext_blk]
              rw [hright0, add_zero]
              have hleft : ∑ x : Fin s,
                  (P_ext * C₂) (eR (Fin.natAdd 1 i)) (eC (Fin.castAdd n₂' x)) *
                    M_ext (eC (Fin.castAdd n₂' x)) (eC (Fin.castAdd n₂' j)) =
                  (P_ext * C₂) (eR (Fin.natAdd 1 i)) (eC (Fin.castAdd n₂' j)) := by
                simp [M_ext, M_ext_blk, Matrix.one_apply]
              rw [hleft, Matrix.mul_apply, ← Equiv.sum_comp eR, Fin.sum_univ_add]
              simp [P_ext, P_ext_blk, C₂_left, Matrix.mul_apply]
            have hP_ext_C₂M_succ_right : ∀ (i : Fin m') (j : Fin n₂'),
                (P_ext * C₂ * M_ext) (eR (Fin.natAdd 1 i)) (eC (Fin.natAdd s j)) =
                  (σ'.permMatrix R * A₂' * M') i j := by
              intro i j
              rw [Matrix.mul_apply, ← Equiv.sum_comp eC, Fin.sum_univ_add]
              have hleft0 : ∑ x : Fin s,
                  (P_ext * C₂) (eR (Fin.natAdd 1 i)) (eC (Fin.castAdd n₂' x)) *
                    M_ext (eC (Fin.castAdd n₂' x)) (eC (Fin.natAdd s j)) = 0 := by
                refine Finset.sum_eq_zero fun x _ ↦ ?_
                simp [M_ext, M_ext_blk]
              rw [hleft0, zero_add, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hM_eq : M_ext (eC (Fin.natAdd s x)) (eC (Fin.natAdd s j)) = M' x j := by
                simp [M_ext, M_ext_blk]
              rw [hM_eq]
              congr 1
              rw [Matrix.mul_apply, ← Equiv.sum_comp eR, Fin.sum_univ_add]
              simp [P_ext, P_ext_blk, A₂', Matrix.mul_apply]
            refine ⟨P_final, hP_final, M_final, hM_final, ?_, ?_, ?_⟩
            · -- (S2)
              rw [hP_final_B₂M]
              intro j i hne hprev
              by_cases hjs : (j : ℕ) < s
              · by_cases hi0 : i = ⟨0, hm_pos⟩
                · subst hi0
                  rw [hP_ext_C₂M_row0 j]
                  simp [hjs]
                · have hlt : (⟨0, hm_pos⟩ : Fin m) < i :=
                    Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv))
                  have hrow0 : (P_ext * C₂ * M_ext) ⟨0, hm_pos⟩ j = 1 := by
                    rw [hP_ext_C₂M_row0 j]; simp [hjs]
                  have h01 : (0 : R) = 1 := (hprev ⟨0, hm_pos⟩ hlt).symm.trans hrow0
                  have : Subsingleton R := subsingleton_of_zero_eq_one h01
                  exact Subsingleton.elim _ _
              · have hsub_j : j.val - s < n₂' := by omega
                let j' : Fin n₂' := ⟨j.val - s, hsub_j⟩
                have hj_eq : j = eC (Fin.natAdd s j') := by ext; simp [eC, j']; omega
                by_cases hi0 : i = ⟨0, hm_pos⟩
                · subst hi0
                  exfalso
                  exact hne (by rw [hP_ext_C₂M_row0 j]; simp [hjs])
                · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)
                  let i' : Fin m' := ⟨i.val - 1, by omega⟩
                  have hi_eq : i = eR (Fin.natAdd 1 i') := by ext; simp [eR, i']; omega
                  rw [hi_eq, hj_eq, hP_ext_C₂M_succ_right] at hne ⊢
                  refine hS2' j' i' hne fun r hr ↦ ?_
                  have hr_lt : eR (Fin.natAdd 1 r) < i :=
                    Fin.lt_def.mpr (by rw [hi_eq]; exact Nat.add_lt_add_left (Fin.lt_def.mp hr) 1)
                  have h0 := hprev (eR (Fin.natAdd 1 r)) hr_lt
                  rwa [hj_eq, hP_ext_C₂M_succ_right] at h0
            · -- (S3)'
              rw [hP_final_B₂M]
              have hS3 : HasFirstRowOnesZeros (P_ext * C₂ * M_ext) := by
                intro _
                refine ⟨s, hs_pos, hs_le, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
                · rw [hP_ext_C₂M_row0 j]; simp [hj]
                · rw [hP_ext_C₂M_row0 j]; simp [not_lt_of_ge hj]
              exact hS3.hasFirstNonzeroRowOnesZeros
            · -- (S4)
              rw [hP_final_B₁, hP_final_B₂M]
              intro r₁ r₂ hr
              by_cases hr₁ : r₁ = ⟨0, hm_pos⟩
              · subst hr₁
                by_cases hr₂ : r₂ = ⟨0, hm_pos⟩
                · subst hr₂; exact RowLexLE.refl _
                · have hr₂_pos : 0 < r₂.val := Nat.pos_of_ne_zero fun hv ↦ hr₂ (Fin.ext hv)
                  let i₂' : Fin m' := ⟨r₂.val - 1, by omega⟩
                  have hr₂_eq : r₂ = eR (Fin.natAdd 1 i₂') := by ext; simp [eR, i₂']; omega
                  let origIdx : Fin m := eR (Fin.natAdd 1 (σ' i₂'))
                  have hrow_left_0 : (P_ext * B₁) ⟨0, hm_pos⟩ = a₀ := funext hP_ext_mul_row0_B₁
                  have hrow_left_r₂ : (P_ext * B₁) r₂ = B₁ origIdx := by
                    funext j
                    rw [hr₂_eq, hP_ext_mul_succ_B₁]
                    simp [A₁_tail, origIdx]
                  by_cases horig : (origIdx : ℕ) < m₁
                  · have hleft_eq : (P_ext * B₁) r₂ = a₀ :=
                      hrow_left_r₂.trans ((hB₁_eq_iff origIdx).mpr horig)
                    have hright_r₂_eq : (P_ext * C₂ * M_ext) r₂ = (C₂ * M_ext) origIdx := by
                      funext j
                      rw [hr₂_eq, Matrix.mul_apply, Matrix.mul_apply]
                      refine Finset.sum_congr rfl fun k _ ↦ ?_
                      congr 1
                      rw [Matrix.mul_apply, ← Equiv.sum_comp eR, Fin.sum_univ_add]
                      simp [P_ext, P_ext_blk, origIdx]
                    have hright_mem : ∀ j, (P_ext * C₂ * M_ext) r₂ j ∈ unitSubgroupWithZero T := by
                      have hmem := mul_mem_tZeroMatrices_right
                        (mul_mem_tZeroMatrices_left
                          (permMatrices_subset_monomialTMatrices T m hP_ext) hC₂_mem) hM_ext
                      exact fun j ↦ hmem r₂ j
                    have hright_le : RowLexLE T ((P_ext * C₂ * M_ext) ⟨0, hm_pos⟩)
                        ((P_ext * C₂ * M_ext) r₂) := by
                      refine rowLexLE_of_onesZeros_le_support hord hs_le hright_mem
                        hP_ext_C₂M_row0 ?_
                      rw [hright_r₂_eq, card_row_support_mul_monomial hM_ext origIdx]
                      exact hC₂_top_card origIdx horig
                    rw [hcat_row, hcat_row, hrow_left_0, hleft_eq]
                    exact rowLexLE_hcat_right hright_le
                  · have hlt_left : RowLexLT T ((P_ext * B₁) ⟨0, hm_pos⟩) ((P_ext * B₁) r₂) := by
                      rw [hrow_left_0, hrow_left_r₂]
                      exact hB₁_lt_of_ge origIdx (Nat.le_of_not_lt horig)
                    rw [hcat_row, hcat_row]
                    left
                    exact rowLexLT_hcat_of_left hlt_left
              · have hr₁_pos : 0 < r₁.val := Nat.pos_of_ne_zero fun hv ↦ hr₁ (Fin.ext hv)
                have hr₂_pos : 0 < r₂.val := Nat.lt_of_lt_of_le hr₁_pos hr
                let i₁' : Fin m' := ⟨r₁.val - 1, by omega⟩
                let i₂' : Fin m' := ⟨r₂.val - 1, by omega⟩
                have hr₁_eq : r₁ = eR (Fin.natAdd 1 i₁') := by ext; simp [eR, i₁']; omega
                have hr₂_eq : r₂ = eR (Fin.natAdd 1 i₂') := by ext; simp [eR, i₂']; omega
                have hi_le : i₁' ≤ i₂' := Fin.le_def.mpr (by
                  have : r₁.val ≤ r₂.val := hr
                  dsimp [i₁', i₂']; omega)
                have hcast_eq : n₁ + n₂ = (n₁ + s) + n₂' := by omega
                have hrow_eq : ∀ (i' : Fin m') (j : Fin (n₁ + n₂)),
                    hcat (P_ext * B₁) (P_ext * C₂ * M_ext) (eR (Fin.natAdd 1 i')) j =
                    hcat (σ'.permMatrix R * A₁') (σ'.permMatrix R * A₂' * M') i'
                      (finCongr hcast_eq j) := by
                  intro i' j
                  by_cases hj1 : (j : ℕ) < n₁
                  · let j₁ : Fin n₁ := ⟨j.val, hj1⟩
                    have hjL : j = Fin.castAdd n₂ j₁ := Fin.ext rfl
                    have hjR : finCongr hcast_eq j =
                        Fin.castAdd n₂' (Fin.castAdd s j₁) := by ext; rfl
                    rw [hjR, hjL, hcat_apply_castAdd, hcat_apply_castAdd, hP_ext_mul_succ_B₁]
                    rw [permMatrix_mul_apply, permMatrix_mul_apply]
                    dsimp only [A₁']
                    rw [hcat_apply_castAdd]
                  · by_cases hj2 : (j : ℕ) < n₁ + s
                    · let js : Fin s := ⟨j.val - n₁, by omega⟩
                      have hjL : j = Fin.natAdd n₁ (eC (Fin.castAdd n₂' js)) := by
                        ext; simp [eC, js]; omega
                      have hjR : finCongr hcast_eq j =
                          Fin.castAdd n₂' (Fin.natAdd n₁ js) := by
                        ext; simp [js]; omega
                      rw [hjR, hjL, hcat_apply_natAdd, hcat_apply_castAdd, hP_ext_C₂M_succ_left]
                      rw [permMatrix_mul_apply, permMatrix_mul_apply]
                      dsimp only [A₁']
                      rw [hcat_apply_natAdd]
                    · let j₂ : Fin n₂' := ⟨j.val - (n₁ + s), by omega⟩
                      have hjL : j = Fin.natAdd n₁ (eC (Fin.natAdd s j₂)) := by
                        ext; simp [eC, j₂]; omega
                      have hjR : finCongr hcast_eq j = Fin.natAdd (n₁ + s) j₂ := by
                        ext; simp [j₂]; omega
                      rw [hjR, hjL, hcat_apply_natAdd, hcat_apply_natAdd, hP_ext_C₂M_succ_right]
                rcases hS4' i₁' i₂' hi_le with ⟨k, hpre, ha, hb, hlt⟩ | heq
                · left
                  let k' : Fin (n₁ + n₂) := finCongr hcast_eq.symm k
                  have hk_eq : finCongr hcast_eq k' = k := by simp [k']
                  have hval_a : hcat (P_ext * B₁) (P_ext * C₂ * M_ext) r₁ k' =
                      hcat (σ'.permMatrix R * A₁') (σ'.permMatrix R * A₂' * M') i₁' k := by
                    rw [hr₁_eq, hrow_eq i₁' k', hk_eq]
                  have hval_b : hcat (P_ext * B₁) (P_ext * C₂ * M_ext) r₂ k' =
                      hcat (σ'.permMatrix R * A₁') (σ'.permMatrix R * A₂' * M') i₂' k := by
                    rw [hr₂_eq, hrow_eq i₂' k', hk_eq]
                  refine ⟨k', fun j hj ↦ ?_, hval_a.symm ▸ ha, hval_b.symm ▸ hb, ?_⟩
                  · rw [hr₁_eq, hr₂_eq, hrow_eq i₁' j, hrow_eq i₂' j]
                    exact hpre (finCongr hcast_eq j) (Fin.lt_def.mpr (Fin.lt_def.mp hj))
                  · have heq_a : TZero.mk (hcat (P_ext * B₁) (P_ext * C₂ * M_ext) r₁ k')
                        (hval_a.symm ▸ ha) =
                        TZero.mk (hcat (σ'.permMatrix R * A₁') (σ'.permMatrix R * A₂' * M') i₁' k)
                          ha :=
                      TZero.ext hval_a
                    have heq_b : TZero.mk (hcat (P_ext * B₁) (P_ext * C₂ * M_ext) r₂ k')
                        (hval_b.symm ▸ hb) =
                        TZero.mk (hcat (σ'.permMatrix R * A₁') (σ'.permMatrix R * A₂' * M') i₂' k)
                          hb :=
                      TZero.ext hval_b
                    rw [heq_a, heq_b]
                    exact hlt
                · right
                  funext j
                  rw [hr₁_eq, hr₂_eq, hrow_eq i₁' j, hrow_eq i₂' j]
                  exact congrFun heq (finCongr hcast_eq j)

/-- **Lemma 2.1**: Given $A_1 \in T_0^{m \times n_1}$ and
$A_2 \in T_0^{m \times n_2}$ and a linear order on $T_0$ with $\min(T_0) = 1$ and $\max(T_0) = 0$,
there exist a permutation matrix $P \in \mathbb{P}_m$ and a monomial $T_0$-matrix
$M \in \mathbb{M}_{n_2}$ such that $P A_2 M$ satisfies `(S2)` and `(S3)'`, and
$\begin{bmatrix} P A_1 & P A_2 M \end{bmatrix}$ satisfies `(S4)`. -/
theorem lemma_P1 {T : Subgroup Rˣ} [LinearOrder (TZero T)]
    (hord : IsTZeroLinearOrder T) {m n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin m) (Fin n₁) R} {A₂ : Matrix (Fin m) (Fin n₂) R}
    (hA₁ : A₁ ∈ tZeroMatrices T m n₁) (hA₂ : A₂ ∈ tZeroMatrices T m n₂) :
    ∃ P ∈ permMatrices R m, ∃ M ∈ monomialTMatrices T n₂,
      HasColFirstNonzeroOne (P * A₂ * M) ∧
      HasFirstNonzeroRowOnesZeros (P * A₂ * M) ∧
      HasRowsLexOrdered T (hcat (P * A₁) (P * A₂ * M)) :=
  lemma_P1_aux hord n₂ m n₁ A₁ A₂ hA₁ hA₂

end Papers.arxiv_1610_07389

end
