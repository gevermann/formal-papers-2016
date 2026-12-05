module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akihiro Munemasa and Pritta Etriana Putri, "Transforming a matrix into a standard form",
arXiv:1610.07389 (v1), https://arxiv.org/abs/1610.07389. Original paper copyright (c) 2016
Akihiro Munemasa and Pritta Etriana Putri, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1610_07389.WeighingMatrix

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Counterexample to the Four-Step Weighing-Matrix Normalization Algorithm

Formalization of Algorithm 1.3 and Counterexample 1.4 from `arXiv:1610.07389v1`
(Section 1, lines 125–182), demonstrating on an explicit $6 \times 6$ complex unit weighing matrix
$W$ of weight $w = 4$ over $\{0, \pm i, \pm 1\}$ ordered by $1 \prec -1 \prec i \prec -i \prec 0$
that the four-step normalization procedure from Best, Kharaghani, and Ramp [Disc. Math. 313 (2013),
Theorem 5] fails to produce a matrix in standard form—both along the explicit execution trace
$W = W^{(1)} \to W^{(2)} = W^{(3)} \to W^{(4)}$ in the paper and across *every* valid choice of
column and row permutations in Steps (3) and (4)—while exhibiting an explicit monomially equivalent
standard-form matrix `counterexampleWStd`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1610_07389`:

- **Fourth-roots-of-unity alphabet and total order ($1 \prec -1 \prec i \prec -i \prec 0$)**:
  - `fourthRootsSubgroup`: $\{u \in \mathbb{C}^\times : u^4 = 1\} = \{\pm 1, \pm i\}$.
  - `fourthRootsLinearOrder`, `isTZeroLinearOrder_fourthRoots`, `fourthRoots_order_chain`.
- **Algorithm 1.3**:
  - `algStep1`, `algStep2`: row-leading and column-leading inverse scaling maps
    $W \mapsto W^{(1)} \mapsto W^{(2)}$.
  - `IsAlgStep3`, `IsAlgStep4`, `IsAlgorithmC1Output`: full four-step relation $W \mapsto W^{(4)}$.
- **Counterexample 1.4 and universal refutation of Algorithm 1.3**:
  - `counterexampleW`, `counterexampleW2`, `counterexampleW4`, `counterexampleWStd`.
  - `isUnitWeighingMatrix_counterexampleW`: $W$ is a $6 \times 6$ unit weighing matrix of weight
    $4$.
  - `algStep1_counterexampleW`, `algStep2_counterexampleW`,
    `isAlgorithmC1Output_counterexampleW4`, `not_isStandardForm_counterexampleW4`: exact trace of
    Counterexample 1.4.
  - `not_hasRowFirstNonzeroOne_of_isAlgorithmC1Output_counterexampleW`,
    `not_forall_isAlgorithmC1Output_isStandardForm`: every valid execution of Algorithm 1.3 on
    `counterexampleW` fails condition `(S1)`.
  - `isMonomialEquiv_counterexampleW_std`, `isStandardForm_counterexampleWStd`: explicit standard
    form of `counterexampleW`.

## Source correspondence

- `main.tex` (`arXiv:1610.07389v1`):
  - Algorithm 1.3 (lines 127–135): `algStep1`, `algStep2`, `IsAlgStep3`,
    `IsAlgStep4`, `IsAlgorithmC1Output`, `not_forall_isAlgorithmC1Output_isStandardForm`.
  - Counterexample 1.4 (lines 139–181): `fourthRootsSubgroup`, `fourthRootsLinearOrder`,
    `isTZeroLinearOrder_fourthRoots`, `counterexampleW`, `counterexampleW2`, `counterexampleW4`,
    `isUnitWeighingMatrix_counterexampleW`, `isAlgorithmC1Output_counterexampleW4`,
    `not_isStandardForm_counterexampleW4`, `counterexampleWStd`,
    `isMonomialEquiv_counterexampleW_std`, `isStandardForm_counterexampleWStd`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1610_07389

section FourthRootsAlphabet

/-- The subgroup $T = \{\pm 1, \pm i\} = \{u \in \mathbb{C}^\times : u^4 = 1\} \le
\mathbb{C}^\times$ of fourth roots of unity. -/
def fourthRootsSubgroup : Subgroup ℂˣ where
  carrier := {u : ℂˣ | u ^ 4 = 1}
  one_mem' := one_pow 4
  mul_mem' {a b} ha hb := by
    change (a * b) ^ 4 = 1
    rw [mul_pow, ha, hb, one_mul]
  inv_mem' {a} ha := by
    change a⁻¹ ^ 4 = 1
    rw [inv_pow, ha, inv_one]

@[simp]
theorem mem_fourthRootsSubgroup_iff {u : ℂˣ} :
    u ∈ fourthRootsSubgroup ↔ u ^ 4 = 1 := Iff.rfl

/-- Every fourth root of unity lies on the complex unit circle (`fourthRootsSubgroup ≤
unitCircleSubgroup`). -/
theorem fourthRootsSubgroup_le_unitCircleSubgroup :
    fourthRootsSubgroup ≤ unitCircleSubgroup := by
  intro u hu
  rw [mem_unitCircleSubgroup_iff]
  have hpow : (u : ℂ) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  have hnorm4 : ‖(u : ℂ)‖ ^ 4 = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnn : 0 ≤ ‖(u : ℂ)‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖(u : ℂ)‖ ^ 2 - 1), sq_nonneg (‖(u : ℂ)‖ - 1)]

/-- Explicit enumeration $T_0 = \{1, -1, i, -i, 0\}$ for `fourthRootsSubgroup`. -/
@[simp, grind =]
theorem mem_unitSubgroupWithZero_fourthRootsSubgroup_iff {z : ℂ} :
    z ∈ unitSubgroupWithZero fourthRootsSubgroup ↔
      z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I ∨ z = 0 := by
  rw [mem_unitSubgroupWithZero_iff]
  constructor
  · rintro (⟨u, hu, heq⟩ | rfl)
    · rw [← heq]
      have hpow : (u : ℂ) ^ 4 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
      have hfac : ((u : ℂ) - 1) * ((u : ℂ) + 1) * ((u : ℂ) - Complex.I) *
          ((u : ℂ) + Complex.I) = 0 := by
        calc
          ((u : ℂ) - 1) * ((u : ℂ) + 1) * ((u : ℂ) - Complex.I) * ((u : ℂ) + Complex.I)
            = ((u : ℂ) ^ 2 - 1) * ((u : ℂ) ^ 2 - Complex.I ^ 2) := by ring
          _ = (u : ℂ) ^ 4 - 1 := by rw [Complex.I_sq]; ring
          _ = 0 := sub_eq_zero.mpr hpow
      rcases mul_eq_zero.mp hfac with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨1, fourthRootsSubgroup.one_mem, Units.val_one⟩
    · refine Or.inl ⟨Units.mk0 (-1) (by norm_num), ?_, rfl⟩
      rw [mem_fourthRootsSubgroup_iff]
      ext
      norm_num
    · refine Or.inl ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_, rfl⟩
      rw [mem_fourthRootsSubgroup_iff]
      ext
      calc
        Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    · refine Or.inl ⟨Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero), ?_, rfl⟩
      rw [mem_fourthRootsSubgroup_iff]
      ext
      calc
        (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    · exact Or.inr rfl

theorem tZeroMatrices_fourthRoots_subset_unitCircle (m n : ℕ) :
    tZeroMatrices fourthRootsSubgroup m n ⊆ tZeroMatrices unitCircleSubgroup m n := by
  intro A hA i j
  rcases mem_unitSubgroupWithZero_iff.mp (hA i j) with ⟨u, hu, heq⟩ | h0
  · rw [← heq]
    exact coe_mem_unitSubgroupWithZero (fourthRootsSubgroup_le_unitCircleSubgroup hu)
  · rw [h0]
    exact zero_mem_unitSubgroupWithZero unitCircleSubgroup

theorem monomialTMatrices_fourthRoots_subset_unitCircle (m : ℕ) :
    monomialTMatrices fourthRootsSubgroup m ⊆ monomialTMatrices unitCircleSubgroup m := by
  rintro M ⟨σ, u, hu, hM⟩
  exact ⟨σ, u, fun i ↦ fourthRootsSubgroup_le_unitCircleSubgroup (hu i), hM⟩

theorem IsMonomialEquiv.of_fourthRoots {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (h : IsMonomialEquiv fourthRootsSubgroup A B) :
    IsMonomialEquiv unitCircleSubgroup A B := by
  rcases h with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  exact ⟨M₁, monomialTMatrices_fourthRoots_subset_unitCircle m hM₁,
    M₂, monomialTMatrices_fourthRoots_subset_unitCircle n hM₂, rfl⟩

/-- Element `-1` in `TZero fourthRootsSubgroup`. -/
def fourthRootsNegOne : TZero fourthRootsSubgroup :=
  TZero.mk (-1) (by simp)

/-- Element `i` in `TZero fourthRootsSubgroup`. -/
def fourthRootsI : TZero fourthRootsSubgroup :=
  TZero.mk Complex.I (by simp)

/-- Element `-i` in `TZero fourthRootsSubgroup`. -/
def fourthRootsNegI : TZero fourthRootsSubgroup :=
  TZero.mk (-Complex.I) (by simp)

@[simp]
theorem val_fourthRootsNegOne : fourthRootsNegOne.val = -1 := rfl

@[simp]
theorem val_fourthRootsI : fourthRootsI.val = Complex.I := rfl

@[simp]
theorem val_fourthRootsNegI : fourthRootsNegI.val = -Complex.I := rfl

end FourthRootsAlphabet

end Papers.arxiv_1610_07389

end

public section

namespace Papers.arxiv_1610_07389

private noncomputable def fourthRootsRank (x : TZero fourthRootsSubgroup) : ℕ :=
  @ite _ (x.val = 1) (Classical.propDecidable _) 0
    (@ite _ (x.val = -1) (Classical.propDecidable _) 1
      (@ite _ (x.val = Complex.I) (Classical.propDecidable _) 2
        (@ite _ (x.val = -Complex.I) (Classical.propDecidable _) 3 4)))

private lemma fourthRootsRank_of_val_eq_one {x : TZero fourthRootsSubgroup} (h : x.val = 1) :
    fourthRootsRank x = 0 :=
  (@ite_eq_left_iff _ (x.val = 1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (hc h).elim

private lemma fourthRootsRank_of_val_eq_neg_one {x : TZero fourthRootsSubgroup} (h : x.val = -1) :
    fourthRootsRank x = 1 := by
  have h1 : x.val ≠ 1 := by rw [h]; norm_num
  dsimp only [fourthRootsRank]
  rw [(@ite_eq_right_iff _ (x.val = 1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (h1 hc).elim]
  exact (@ite_eq_left_iff _ (x.val = -1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (hc h).elim

private lemma fourthRootsRank_of_val_eq_I {x : TZero fourthRootsSubgroup}
    (h : x.val = Complex.I) : fourthRootsRank x = 2 := by
  have h1 : x.val ≠ 1 := by rw [h]; norm_num [Complex.ext_iff]
  have h2 : x.val ≠ -1 := by rw [h]; norm_num [Complex.ext_iff]
  dsimp only [fourthRootsRank]
  rw [(@ite_eq_right_iff _ (x.val = 1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (h1 hc).elim,
    (@ite_eq_right_iff _ (x.val = -1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (h2 hc).elim]
  exact (@ite_eq_left_iff _ (x.val = Complex.I) (Classical.propDecidable _) _ _).mpr
    fun hc ↦ (hc h).elim

private lemma fourthRootsRank_of_val_eq_neg_I {x : TZero fourthRootsSubgroup}
    (h : x.val = -Complex.I) : fourthRootsRank x = 3 := by
  have h1 : x.val ≠ 1 := by rw [h]; norm_num [Complex.ext_iff]
  have h2 : x.val ≠ -1 := by rw [h]; norm_num [Complex.ext_iff]
  have h3 : x.val ≠ Complex.I := by rw [h]; norm_num [Complex.ext_iff]
  dsimp only [fourthRootsRank]
  rw [(@ite_eq_right_iff _ (x.val = 1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (h1 hc).elim,
    (@ite_eq_right_iff _ (x.val = -1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (h2 hc).elim,
    (@ite_eq_right_iff _ (x.val = Complex.I) (Classical.propDecidable _) _ _).mpr
      fun hc ↦ (h3 hc).elim]
  exact (@ite_eq_left_iff _ (x.val = -Complex.I) (Classical.propDecidable _) _ _).mpr
    fun hc ↦ (hc h).elim

private lemma fourthRootsRank_of_val_eq_zero {x : TZero fourthRootsSubgroup} (h : x.val = 0) :
    fourthRootsRank x = 4 := by
  have h1 : x.val ≠ 1 := by rw [h]; norm_num
  have h2 : x.val ≠ -1 := by rw [h]; norm_num
  have h3 : x.val ≠ Complex.I := by rw [h]; norm_num [Complex.ext_iff]
  have h4 : x.val ≠ -Complex.I := by rw [h]; norm_num [Complex.ext_iff]
  dsimp only [fourthRootsRank]
  rw [(@ite_eq_right_iff _ (x.val = 1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (h1 hc).elim,
    (@ite_eq_right_iff _ (x.val = -1) (Classical.propDecidable _) _ _).mpr fun hc ↦ (h2 hc).elim,
    (@ite_eq_right_iff _ (x.val = Complex.I) (Classical.propDecidable _) _ _).mpr
      fun hc ↦ (h3 hc).elim]
  exact (@ite_eq_right_iff _ (x.val = -Complex.I) (Classical.propDecidable _) _ _).mpr
    fun hc ↦ (h4 hc).elim

private lemma fourthRootsRank_eq_cases (x : TZero fourthRootsSubgroup) :
    (x.val = 1 ∧ fourthRootsRank x = 0) ∨
      (x.val = -1 ∧ fourthRootsRank x = 1) ∨
      (x.val = Complex.I ∧ fourthRootsRank x = 2) ∨
      (x.val = -Complex.I ∧ fourthRootsRank x = 3) ∨
      (x.val = 0 ∧ fourthRootsRank x = 4) := by
  rcases mem_unitSubgroupWithZero_fourthRootsSubgroup_iff.mp x.prop with h | h | h | h | h
  · exact Or.inl ⟨h, fourthRootsRank_of_val_eq_one h⟩
  · exact Or.inr (Or.inl ⟨h, fourthRootsRank_of_val_eq_neg_one h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, fourthRootsRank_of_val_eq_I h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, fourthRootsRank_of_val_eq_neg_I h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, fourthRootsRank_of_val_eq_zero h⟩)))

private lemma fourthRootsRank_injective : Function.Injective fourthRootsRank := by
  intro x y hxy
  apply TZero.ext
  rcases fourthRootsRank_eq_cases x with ⟨hx, rx⟩ | ⟨hx, rx⟩ | ⟨hx, rx⟩ | ⟨hx, rx⟩ | ⟨hx, rx⟩ <;>
    rcases fourthRootsRank_eq_cases y with ⟨hy, ry⟩ | ⟨hy, ry⟩ | ⟨hy, ry⟩ | ⟨hy, ry⟩ | ⟨hy, ry⟩ <;>
    rw [rx, ry] at hxy <;>
    first | (rw [hx, hy]; done) | (exfalso; omega)

/-- The total ordering $1 \prec -1 \prec i \prec -i \prec 0$ on $\{0, \pm i, \pm 1\}$. -/
@[instance_reducible]
noncomputable def fourthRootsLinearOrder : LinearOrder (TZero fourthRootsSubgroup) :=
  LinearOrder.lift' fourthRootsRank fourthRootsRank_injective

/-- `fourthRootsLinearOrder` satisfies $\min(T_0) = 1$ and $\max(T_0) = 0$. -/
theorem isTZeroLinearOrder_fourthRoots :
    @IsTZeroLinearOrder ℂ _ fourthRootsSubgroup fourthRootsLinearOrder := by
  let _ : LinearOrder (TZero fourthRootsSubgroup) := fourthRootsLinearOrder
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change fourthRootsRank 1 ≤ fourthRootsRank x
    rw [fourthRootsRank_of_val_eq_one (x := 1) rfl]
    exact Nat.zero_le _
  · change fourthRootsRank x ≤ fourthRootsRank 0
    rw [fourthRootsRank_of_val_eq_zero (x := 0) rfl]
    rcases fourthRootsRank_eq_cases x with ⟨_, r⟩ | ⟨_, r⟩ | ⟨_, r⟩ | ⟨_, r⟩ | ⟨_, r⟩ <;>
      rw [r] <;> omega

/-- Explicit strict chain $1 \prec -1 \prec i \prec -i \prec 0$ under `fourthRootsLinearOrder`. -/
theorem fourthRoots_order_chain :
    let _ : LinearOrder (TZero fourthRootsSubgroup) := fourthRootsLinearOrder
    (1 : TZero fourthRootsSubgroup) < fourthRootsNegOne ∧
      fourthRootsNegOne < fourthRootsI ∧
      fourthRootsI < fourthRootsNegI ∧
      fourthRootsNegI < (0 : TZero fourthRootsSubgroup) := by
  let _ : LinearOrder (TZero fourthRootsSubgroup) := fourthRootsLinearOrder
  refine ⟨?_, ?_, ?_, ?_⟩
  · change fourthRootsRank 1 < fourthRootsRank fourthRootsNegOne
    rw [fourthRootsRank_of_val_eq_one (x := 1) rfl,
      fourthRootsRank_of_val_eq_neg_one (x := fourthRootsNegOne) rfl]
    omega
  · change fourthRootsRank fourthRootsNegOne < fourthRootsRank fourthRootsI
    rw [fourthRootsRank_of_val_eq_neg_one (x := fourthRootsNegOne) rfl,
      fourthRootsRank_of_val_eq_I (x := fourthRootsI) rfl]
    omega
  · change fourthRootsRank fourthRootsI < fourthRootsRank fourthRootsNegI
    rw [fourthRootsRank_of_val_eq_I (x := fourthRootsI) rfl,
      fourthRootsRank_of_val_eq_neg_I (x := fourthRootsNegI) rfl]
    omega
  · change fourthRootsRank fourthRootsNegI < fourthRootsRank 0
    rw [fourthRootsRank_of_val_eq_neg_I (x := fourthRootsNegI) rfl,
      fourthRootsRank_of_val_eq_zero (x := 0) rfl]
    omega

section AlgorithmC1

/-- Inverse of the first nonzero entry of a complex vector `v : Fin n → ℂ` (or `1` if `v = 0`). -/
noncomputable def leadEntryInv {n : ℕ} (v : Fin n → ℂ) : ℂ :=
  let S : Finset (Fin n) := @Finset.filter (Fin n) (fun j ↦ v j ≠ 0) (Classical.decPred _)
    Finset.univ
  if h : S.Nonempty then (v (S.min' h))⁻¹ else 1

theorem leadEntryInv_eq_inv_of_first_nonzero {n : ℕ} {v : Fin n → ℂ} {j₀ : Fin n}
    (hj₀ : v j₀ ≠ 0) (hprev : ∀ j' : Fin n, j' < j₀ → v j' = 0) :
    leadEntryInv v = (v j₀)⁻¹ := by
  dsimp only [leadEntryInv]
  set S : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun j ↦ v j ≠ 0) (Classical.decPred _) Finset.univ
  have hmem : j₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj₀
  have hne : S.Nonempty := ⟨j₀, hmem⟩
  split_ifs
  have hmin_eq : S.min' hne = j₀ := by
    apply le_antisymm (Finset.min'_le S j₀ hmem)
    by_contra hlt
    have hlt' : S.min' hne < j₀ := lt_of_not_ge hlt
    have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem
    exact hmin_mem (hprev (S.min' hne) hlt')
  rw [hmin_eq]

/-- Step (1) of the four-step normalization procedure: multiply each row `i` of `W` by $r_i^{-1}$,
where $r_i$ is the first nonzero entry in row `i`. -/
noncomputable def algStep1 {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ leadEntryInv (W i) * W i j

@[simp]
theorem algStep1_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    algStep1 W i j = leadEntryInv (W i) * W i j := by
  simp [algStep1]

theorem algStep1_apply_of_first_nonzero {m n : ℕ} {W : Matrix (Fin m) (Fin n) ℂ}
    {i : Fin m} {j₀ : Fin n} (hj₀ : W i j₀ ≠ 0) (hprev : ∀ j' : Fin n, j' < j₀ → W i j' = 0)
    (j : Fin n) :
    algStep1 W i j = (W i j₀)⁻¹ * W i j := by
  rw [algStep1_apply, leadEntryInv_eq_inv_of_first_nonzero hj₀ hprev]

theorem hasRowFirstNonzeroOne_algStep1 {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℂ) :
    HasRowFirstNonzeroOne (algStep1 W) := by
  rw [hasRowFirstNonzeroOne_iff]
  intro i j hne hprev
  have hWj : W i j ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hWprev : ∀ j' : Fin n, j' < j → W i j' = 0 := by
    intro j' hj'
    by_contra hWj'
    have hlead : leadEntryInv (W i) ≠ 0 := by
      dsimp only [leadEntryInv]
      split_ifs with hS
      · have hmin_mem := Finset.min'_mem _ hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem
        exact inv_ne_zero hmin_mem
      · exact one_ne_zero
    exact mul_ne_zero hlead hWj' (hprev j' hj')
  rw [algStep1_apply_of_first_nonzero hWj hWprev j, inv_mul_cancel₀ hWj]

theorem algStep1_eq_self_of_hasRowFirstNonzeroOne {m n : ℕ} {W : Matrix (Fin m) (Fin n) ℂ}
    (hS1 : HasRowFirstNonzeroOne W) : algStep1 W = W := by
  ext i j
  by_cases hrow : ∃ k : Fin n, W i k ≠ 0
  · let S : Finset (Fin n) :=
      @Finset.filter (Fin n) (fun k ↦ W i k ≠ 0) (Classical.decPred _) Finset.univ
    have hne : S.Nonempty := by
      rcases hrow with ⟨k, hk⟩
      exact ⟨k, by simp [S, hk]⟩
    let j₀ := S.min' hne
    have hj₀ : W i j₀ ≠ 0 := by
      have hm : j₀ ∈ S := Finset.min'_mem S hne
      simpa [S] using hm
    have hprev : ∀ j' : Fin n, j' < j₀ → W i j' = 0 := by
      intro j' hj'
      by_contra hne'
      have hm : j' ∈ S := by simp [S, hne']
      exact not_le_of_gt hj' (Finset.min'_le S j' hm)
    have h1 : W i j₀ = 1 := hasRowFirstNonzeroOne_iff.mp hS1 i j₀ hj₀ hprev
    rw [algStep1_apply_of_first_nonzero hj₀ hprev j, h1, inv_one, one_mul]
  · push Not at hrow
    simp [hrow j]

/-- Step (2) of the four-step normalization procedure: multiply each column `j` of `W₁` by
$c_j^{-1}$, where $c_j$ is the first nonzero entry in column `j`. -/
noncomputable def algStep2 {m n : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ W₁ i j * leadEntryInv (fun i' ↦ W₁ i' j)

@[simp]
theorem algStep2_apply {m n : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    algStep2 W₁ i j = W₁ i j * leadEntryInv (fun i' ↦ W₁ i' j) := by
  simp [algStep2]

theorem algStep2_apply_of_first_nonzero {m n : ℕ} {W₁ : Matrix (Fin m) (Fin n) ℂ}
    {j : Fin n} {i₀ : Fin m} (hi₀ : W₁ i₀ j ≠ 0) (hprev : ∀ i' : Fin m, i' < i₀ → W₁ i' j = 0)
    (i : Fin m) :
    algStep2 W₁ i j = W₁ i j * (W₁ i₀ j)⁻¹ := by
  rw [algStep2_apply, leadEntryInv_eq_inv_of_first_nonzero (v := fun i' ↦ W₁ i' j) hi₀ hprev]

theorem hasColFirstNonzeroOne_algStep2 {m n : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℂ) :
    HasColFirstNonzeroOne (algStep2 W₁) := by
  rw [hasColFirstNonzeroOne_iff]
  intro j i hne hprev
  have hW1i : W₁ i j ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hW1prev : ∀ i' : Fin m, i' < i → W₁ i' j = 0 := by
    intro i' hi'
    by_contra hW1i'
    have hlead : leadEntryInv (fun k ↦ W₁ k j) ≠ 0 := by
      dsimp only [leadEntryInv]
      split_ifs with hS
      · have hmin_mem := Finset.min'_mem _ hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem
        exact inv_ne_zero hmin_mem
      · exact one_ne_zero
    exact mul_ne_zero hW1i' hlead (hprev i' hi')
  rw [algStep2_apply_of_first_nonzero hW1i hW1prev i, mul_inv_cancel₀ hW1i]

/-- Step (3) of the four-step normalization procedure: permute the columns of `W₂` so that the
first row consists of ones followed by zeros (which for a positive-weight unit weighing matrix of
weight `w` places all `w` ones in the first `w` columns). -/
def IsAlgStep3 {m n : ℕ} (W₂ W₃ : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ P ∈ permMatrices ℂ n, W₃ = W₂ * P ∧ HasFirstRowOnesZeros W₃

/-- Step (4) of the four-step normalization procedure: sort the rows of `W₃` into lexicographical
order with respect to the ordering on `TZero T`. -/
def IsAlgStep4 (T : Subgroup ℂˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (W₃ W₄ : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ P ∈ permMatrices ℂ m, W₄ = P * W₃ ∧ HasRowsLexOrdered T W₄

/-- Full relational specification of the four-step normalization procedure $W \mapsto W^{(4)}$ from
Best–Kharaghani–Ramp `[DB1, Theorem 5]`. -/
def IsAlgorithmC1Output (T : Subgroup ℂˣ) [LinearOrder (TZero T)] {m n : ℕ}
    (W W₄ : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ W₃, IsAlgStep3 (algStep2 (algStep1 W)) W₃ ∧ IsAlgStep4 T W₃ W₄

end AlgorithmC1

section CounterexampleMatrices

private lemma strictMono_fin_of_lt_succ {α : Type*} [Preorder α] {n : ℕ} {f : Fin (n + 1) → α}
    (h : ∀ i : Fin n, f i.castSucc < f i.succ) : StrictMono f := by
  have hnat : ∀ (b : ℕ) (hb : b < n + 1) (a : Fin (n + 1)), a.val < b → f a < f ⟨b, hb⟩ := by
    intro b
    induction b with
    | zero => intro _ _ ha; omega
    | succ b ih =>
      intro hb a ha
      have hstep : f ⟨b, by omega⟩ < f ⟨b + 1, hb⟩ := h ⟨b, by omega⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ha) with heq | hlt
      · have ha_eq : a = ⟨b, by omega⟩ := Fin.ext heq
        rwa [ha_eq]
      · exact (ih (by omega) a hlt).trans hstep
  intro a b hab
  exact hnat b.val b.isLt a hab

/-- The $6 \times 6$ complex matrix $W$ over $\{0, \pm i, \pm 1\}$ of weight $w = 4$:
$$\begin{bmatrix}
1 & -i & i & 1 & 0 & 0 \\
0 & 1 & 1 & 0 & i & i \\
1 & 0 & 0 & -1 & -i & i \\
1 & 0 & 0 & -1 & i & -i \\
0 & 1 & 1 & 0 & -i & -i \\
1 & i & -i & 1 & 0 & 0
\end{bmatrix}.$$ -/
noncomputable def counterexampleW : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of ![![1, -Complex.I, Complex.I, 1, 0, 0],
    ![0, 1, 1, 0, Complex.I, Complex.I],
    ![1, 0, 0, -1, -Complex.I, Complex.I],
    ![1, 0, 0, -1, Complex.I, -Complex.I],
    ![0, 1, 1, 0, -Complex.I, -Complex.I],
    ![1, Complex.I, -Complex.I, 1, 0, 0]]

/-- The matrix $W^{(2)} = W^{(3)}$ obtained after Step (2) on `counterexampleW`. -/
noncomputable def counterexampleW2 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of ![![1, 1, 1, 1, 0, 0],
    ![0, Complex.I, -Complex.I, 0, 1, 1],
    ![1, 0, 0, -1, -1, 1],
    ![1, 0, 0, -1, 1, -1],
    ![0, Complex.I, -Complex.I, 0, -1, -1],
    ![1, -1, -1, 1, 0, 0]]

/-- The matrix $W^{(4)}$ obtained after Step (4) (sorting rows under $1 \prec -1 \prec i \prec -i
\prec 0$) on `counterexampleW`. -/
noncomputable def counterexampleW4 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of ![![1, 1, 1, 1, 0, 0],
    ![1, -1, -1, 1, 0, 0],
    ![1, 0, 0, -1, 1, -1],
    ![1, 0, 0, -1, -1, 1],
    ![0, Complex.I, -Complex.I, 0, 1, 1],
    ![0, Complex.I, -Complex.I, 0, -1, -1]]

/-- Explicit standard-form $6 \times 6$ unit weighing matrix monomially equivalent to
`counterexampleW` under $1 \prec -1 \prec i \prec -i \prec 0$. -/
noncomputable def counterexampleWStd : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of ![![1, 1, 1, 1, 0, 0],
    ![1, -1, -1, 1, 0, 0],
    ![1, 0, 0, -1, 1, 1],
    ![1, 0, 0, -1, -1, -1],
    ![0, 1, -1, 0, Complex.I, -Complex.I],
    ![0, 1, -1, 0, -Complex.I, Complex.I]]

theorem counterexampleW_mem_tZeroMatrices_fourthRoots :
    counterexampleW ∈ tZeroMatrices fourthRootsSubgroup 6 6 := by
  rw [mem_tZeroMatrices_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [counterexampleW]

/-- `counterexampleW` is a $6 \times 6$ complex unit weighing matrix of weight $w = 4$. -/
theorem isUnitWeighingMatrix_counterexampleW :
    IsUnitWeighingMatrix 4 counterexampleW := by
  rw [isUnitWeighingMatrix_iff]
  refine ⟨tZeroMatrices_fourthRoots_subset_unitCircle 6 6
    counterexampleW_mem_tZeroMatrices_fourthRoots, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp [counterexampleW, Matrix.conjTranspose_apply, Complex.ext_iff] <;>
    ring

/-- The first nonzero entry in every row of `counterexampleW` is already `1`. -/
theorem hasRowFirstNonzeroOne_counterexampleW :
    HasRowFirstNonzeroOne counterexampleW := by
  rw [hasRowFirstNonzeroOne_iff]
  intro i j hne hprev
  fin_cases i
  · by_cases hj : j = 0
    · subst hj; rfl
    · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hj))
  · fin_cases j
    · exact (hne rfl).elim
    · rfl
    · exfalso; exact one_ne_zero (hprev 1 (by decide))
    · exact (hne rfl).elim
    · exfalso; exact one_ne_zero (hprev 1 (by decide))
    · exfalso; exact one_ne_zero (hprev 1 (by decide))
  · by_cases hj : j = 0
    · subst hj; rfl
    · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hj))
  · by_cases hj : j = 0
    · subst hj; rfl
    · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hj))
  · fin_cases j
    · exact (hne rfl).elim
    · rfl
    · exfalso; exact one_ne_zero (hprev 1 (by decide))
    · exact (hne rfl).elim
    · exfalso; exact one_ne_zero (hprev 1 (by decide))
    · exfalso; exact one_ne_zero (hprev 1 (by decide))
  · by_cases hj : j = 0
    · subst hj; rfl
    · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hj))

/-- Step (1) leaves `counterexampleW` unchanged (`W^{(1)} = W`). -/
@[simp]
theorem algStep1_counterexampleW : algStep1 counterexampleW = counterexampleW :=
  algStep1_eq_self_of_hasRowFirstNonzeroOne hasRowFirstNonzeroOne_counterexampleW

private lemma counterexampleW_col_lead (j : Fin 6) :
    leadEntryInv (fun i ↦ counterexampleW i j) =
      ![1, Complex.I, -Complex.I, 1, -Complex.I, -Complex.I] j := by
  have no_lt_zero : ∀ i' : Fin 6, i' < 0 → False := fun i' h ↦ Nat.not_lt_zero i'.val h
  have eq0_of_lt1 : ∀ i' : Fin 6, i' < 1 → i' = 0 := by
    intro i' h
    ext
    exact Nat.lt_one_iff.mp h
  fin_cases j
  · rw [leadEntryInv_eq_inv_of_first_nonzero (j₀ := 0) (by simp [counterexampleW])
      (fun i' h ↦ (no_lt_zero i' h).elim)]
    simp [counterexampleW]
  · rw [leadEntryInv_eq_inv_of_first_nonzero (j₀ := 0)
      (by simp [counterexampleW, Complex.I_ne_zero])
      (fun i' h ↦ (no_lt_zero i' h).elim)]
    simp [counterexampleW]
  · rw [leadEntryInv_eq_inv_of_first_nonzero (j₀ := 0)
      (by simp [counterexampleW, Complex.I_ne_zero])
      (fun i' h ↦ (no_lt_zero i' h).elim)]
    simp [counterexampleW]
  · rw [leadEntryInv_eq_inv_of_first_nonzero (j₀ := 0) (by simp [counterexampleW])
      (fun i' h ↦ (no_lt_zero i' h).elim)]
    simp [counterexampleW]
  · rw [leadEntryInv_eq_inv_of_first_nonzero (j₀ := 1)
      (by simp [counterexampleW, Complex.I_ne_zero])
      (fun i' h ↦ by rw [eq0_of_lt1 i' h]; simp [counterexampleW])]
    simp [counterexampleW]
  · rw [leadEntryInv_eq_inv_of_first_nonzero (j₀ := 1)
      (by simp [counterexampleW, Complex.I_ne_zero])
      (fun i' h ↦ by rw [eq0_of_lt1 i' h]; simp [counterexampleW])]
    simp [counterexampleW]

/-- Step (2) transforms `counterexampleW` into `counterexampleW2`. -/
@[simp]
theorem algStep2_counterexampleW : algStep2 counterexampleW = counterexampleW2 := by
  ext i j
  rw [algStep2_apply, counterexampleW_col_lead j]
  fin_cases i <;> fin_cases j <;> simp [counterexampleW, counterexampleW2]

theorem hasFirstRowOnesZeros_counterexampleW2 :
    HasFirstRowOnesZeros counterexampleW2 := by
  rw [hasFirstRowOnesZeros_iff]
  intro _
  refine ⟨4, by omega, by omega, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | simp [counterexampleW2]
  · fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | simp [counterexampleW2]

/-- Step (3) accepts `W^{(3)} = W^{(2)}` with the identity column permutation (`1 ∈ ℙ_6`). -/
theorem isAlgStep3_counterexampleW2 :
    IsAlgStep3 counterexampleW2 counterexampleW2 :=
  ⟨1, one_mem_permMatrices 6, by simp, hasFirstRowOnesZeros_counterexampleW2⟩

theorem counterexampleW4_mem_tZeroMatrices_fourthRoots :
    counterexampleW4 ∈ tZeroMatrices fourthRootsSubgroup 6 6 := by
  rw [mem_tZeroMatrices_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [counterexampleW4]

/-- The rows of `counterexampleW4` are in strict lexicographical order under
$1 \prec -1 \prec i \prec -i \prec 0$. -/
theorem hasRowsStrictLexOrdered_counterexampleW4 :
    @HasRowsStrictLexOrdered ℂ _ fourthRootsSubgroup fourthRootsLinearOrder 6 6
      counterexampleW4 := by
  let _ : LinearOrder (TZero fourthRootsSubgroup) := fourthRootsLinearOrder
  rcases fourthRoots_order_chain with ⟨h1_neg1, hneg1_I, hI_negI, hnegI_0⟩
  have hneg1_0 : fourthRootsNegOne < (0 : TZero fourthRootsSubgroup) :=
    (hneg1_I.trans hI_negI).trans hnegI_0
  have h1_0 : (1 : TZero fourthRootsSubgroup) < (0 : TZero fourthRootsSubgroup) :=
    h1_neg1.trans hneg1_0
  rw [hasRowsStrictLexOrdered_iff_strictMono counterexampleW4_mem_tZeroMatrices_fourthRoots]
  refine strictMono_fin_of_lt_succ fun i : Fin 5 ↦
    (rowLexLT_iff_toLex_lt
      (fun j ↦ counterexampleW4_mem_tZeroMatrices_fourthRoots i.castSucc j)
      (fun j ↦ counterexampleW4_mem_tZeroMatrices_fourthRoots i.succ j)).mp ?_
  fin_cases i <;> dsimp only
  · refine ⟨1, fun j hj ↦ ?_, by simp [counterexampleW4], by simp [counterexampleW4], ?_⟩
    · have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
      subst hj0; simp [counterexampleW4]
    · simpa [counterexampleW4, fourthRootsNegOne] using h1_neg1
  · refine ⟨1, fun j hj ↦ ?_, by simp [counterexampleW4], by simp [counterexampleW4], ?_⟩
    · have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
      subst hj0; simp [counterexampleW4]
    · simpa [counterexampleW4, fourthRootsNegOne] using hneg1_0
  · refine ⟨4, fun j hj ↦ ?_, by simp [counterexampleW4], by simp [counterexampleW4], ?_⟩
    · rw [Fin.lt_def] at hj
      fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | simp [counterexampleW4]
    · simpa [counterexampleW4, fourthRootsNegOne] using h1_neg1
  · refine ⟨0, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim,
      by simp [counterexampleW4], by simp [counterexampleW4], ?_⟩
    simpa [counterexampleW4] using h1_0
  · refine ⟨4, fun j hj ↦ ?_, by simp [counterexampleW4], by simp [counterexampleW4], ?_⟩
    · rw [Fin.lt_def] at hj
      fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | simp [counterexampleW4]
    · simpa [counterexampleW4, fourthRootsNegOne] using h1_neg1

/-- Step (4) transforms `counterexampleW2` into `counterexampleW4` via the row permutation
`[0 ↦ 0, 1 ↦ 5, 2 ↦ 3, 3 ↦ 2, 4 ↦ 1, 5 ↦ 4]`. -/
theorem isAlgStep4_counterexampleW2 :
    @IsAlgStep4 fourthRootsSubgroup fourthRootsLinearOrder 6 6
      counterexampleW2 counterexampleW4 := by
  let _ : LinearOrder (TZero fourthRootsSubgroup) := fourthRootsLinearOrder
  let τ : Equiv.Perm (Fin 6) :=
    (Equiv.swap (1 : Fin 6) 4 * Equiv.swap (1 : Fin 6) 5) * Equiv.swap (2 : Fin 6) 3
  refine ⟨τ.permMatrix ℂ, permMatrix_mem_permMatrices τ, ?_,
    hasRowsStrictLexOrdered_counterexampleW4.hasRowsLexOrdered⟩
  ext i j
  rw [permMatrix_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [τ, Equiv.swap_apply_def, counterexampleW2, counterexampleW4]

/-- `counterexampleW4` is a valid output of the four-step normalization procedure on
`counterexampleW`. -/
theorem isAlgorithmC1Output_counterexampleW4 :
    @IsAlgorithmC1Output fourthRootsSubgroup fourthRootsLinearOrder 6 6
      counterexampleW counterexampleW4 := by
  refine ⟨counterexampleW2, ?_, isAlgStep4_counterexampleW2⟩
  rw [algStep1_counterexampleW, algStep2_counterexampleW]
  exact isAlgStep3_counterexampleW2

/-- `counterexampleW4` fails condition `(S1)`: row `4` has first nonzero entry `i ≠ 1`. -/
theorem not_hasRowFirstNonzeroOne_counterexampleW4 :
    ¬ HasRowFirstNonzeroOne counterexampleW4 := by
  rw [hasRowFirstNonzeroOne_iff]
  intro hS1
  have hne : counterexampleW4 4 1 ≠ 0 := by
    simp [counterexampleW4, Complex.I_ne_zero]
  have hprev : ∀ j' : Fin 6, j' < 1 → counterexampleW4 4 j' = 0 := by
    intro j' hj'
    have hj0 : j' = 0 := Fin.ext (Nat.lt_one_iff.mp hj')
    subst hj0
    simp [counterexampleW4]
  have h1 : counterexampleW4 4 1 = 1 := hS1 4 1 hne hprev
  have hI1 : (Complex.I : ℂ) = 1 := by simpa [counterexampleW4] using h1
  norm_num [Complex.ext_iff] at hI1

/-- `counterexampleW4` also fails condition `(S2)`: column `5` has first nonzero entry `-1 ≠ 1`. -/
theorem not_hasColFirstNonzeroOne_counterexampleW4 :
    ¬ HasColFirstNonzeroOne counterexampleW4 := by
  rw [hasColFirstNonzeroOne_iff]
  intro hS2
  have hne : counterexampleW4 2 5 ≠ 0 := by
    simp [counterexampleW4]
  have hprev : ∀ i' : Fin 6, i' < 2 → counterexampleW4 i' 5 = 0 := by
    intro i' hi'
    rw [Fin.lt_def] at hi'
    fin_cases i' <;> dsimp only at hi' ⊢ <;> first | omega | simp [counterexampleW4]
  have h1 : counterexampleW4 2 5 = 1 := hS2 5 2 hne hprev
  have hneg1 : (-1 : ℂ) = 1 := by simpa [counterexampleW4] using h1
  norm_num at hneg1

/-- `counterexampleW4` is *not* in standard form under `fourthRootsLinearOrder`. -/
theorem not_isStandardForm_counterexampleW4 :
    ¬ @IsStandardForm ℂ _ fourthRootsSubgroup fourthRootsLinearOrder 6 6 counterexampleW4 := by
  let _ : LinearOrder (TZero fourthRootsSubgroup) := fourthRootsLinearOrder
  rw [isStandardForm_iff]
  intro h
  exact not_hasRowFirstNonzeroOne_counterexampleW4 h.1

/-- Universal failure of Step (1) preservation on `counterexampleW`: for *any* subgroup `T ≤ ℂˣ`,
*any* linear order on `TZero T`, and *any* valid choices of permutations in Steps (3) and (4),
every output `W₄` of `IsAlgorithmC1Output T counterexampleW W₄` violates `(S1)`. -/
theorem not_hasRowFirstNonzeroOne_of_isAlgorithmC1Output_counterexampleW
    {T : Subgroup ℂˣ} [LinearOrder (TZero T)] {W₄ : Matrix (Fin 6) (Fin 6) ℂ}
    (hout : IsAlgorithmC1Output T counterexampleW W₄) :
    ¬ HasRowFirstNonzeroOne W₄ := by
  rcases hout with ⟨W₃, ⟨P₃, ⟨σ, rfl⟩, rfl, hS3⟩, ⟨P₄, ⟨τ, rfl⟩, rfl, _⟩⟩
  rw [algStep1_counterexampleW, algStep2_counterexampleW] at hS3 ⊢
  rcases hasFirstRowOnesZeros_iff.mp hS3 (by omega) with ⟨k, hk1, hk6, h1, h0⟩
  have hW2_row0_lt4 : ∀ c : Fin 6, (c : ℕ) < 4 → counterexampleW2 0 c = 1 := by
    intro c hc
    fin_cases c <;> dsimp only at hc ⊢ <;> first | omega | simp [counterexampleW2]
  have hW2_row0_ge4 : ∀ c : Fin 6, 4 ≤ (c : ℕ) → counterexampleW2 0 c = 0 := by
    intro c hc
    fin_cases c <;> dsimp only at hc ⊢ <;> first | omega | simp [counterexampleW2]
  have hmap_lt4 : ∀ j : Fin 6, (σ.symm j : ℕ) < 4 ↔ (j : ℕ) < k := by
    intro j
    constructor
    · intro hlt
      by_contra hge
      have hzj : (counterexampleW2 * σ.permMatrix ℂ) 0 j = 0 := h0 j (Nat.le_of_not_lt hge)
      rw [mul_permMatrix_apply] at hzj
      exact one_ne_zero ((hW2_row0_lt4 (σ.symm j) hlt).symm.trans hzj)
    · intro hlt
      by_contra hge
      have hoj : (counterexampleW2 * σ.permMatrix ℂ) 0 j = 1 := h1 j hlt
      rw [mul_permMatrix_apply] at hoj
      exact zero_ne_one ((hW2_row0_ge4 (σ.symm j) (Nat.le_of_not_lt hge)).symm.trans hoj)
  let j_I : Fin 6 := σ 1
  have hj_I_lt_k : (j_I : ℕ) < k := (hmap_lt4 j_I).mp (by simp [j_I])
  have hW3_j_I : (counterexampleW2 * σ.permMatrix ℂ) 1 j_I = Complex.I := by
    rw [mul_permMatrix_apply]
    simp [j_I, counterexampleW2]
  let i_star : Fin 6 := τ.symm 1
  have hrow_eq : ∀ j : Fin 6,
      (τ.permMatrix ℂ * (counterexampleW2 * σ.permMatrix ℂ)) i_star j =
        (counterexampleW2 * σ.permMatrix ℂ) 1 j := by
    intro j
    rw [permMatrix_mul_apply]
    simp [i_star]
  let S : Finset (Fin 6) :=
    @Finset.filter (Fin 6)
      (fun j ↦ (τ.permMatrix ℂ * (counterexampleW2 * σ.permMatrix ℂ)) i_star j ≠ 0)
      (Classical.decPred _) Finset.univ
  have hmem_I : j_I ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hrow_eq, hW3_j_I]
    exact Complex.I_ne_zero
  have hSne : S.Nonempty := ⟨j_I, hmem_I⟩
  let j₀ : Fin 6 := S.min' hSne
  have hj₀_ne : (τ.permMatrix ℂ * (counterexampleW2 * σ.permMatrix ℂ)) i_star j₀ ≠ 0 := by
    have hm : j₀ ∈ S := Finset.min'_mem S hSne
    simpa [S] using hm
  have hj₀_prev : ∀ j' : Fin 6, j' < j₀ →
      (τ.permMatrix ℂ * (counterexampleW2 * σ.permMatrix ℂ)) i_star j' = 0 := by
    intro j' hj'
    by_contra hne'
    have hm : j' ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hne'
    exact not_le_of_gt hj' (Finset.min'_le S j' hm)
  have hj₀_le : j₀ ≤ j_I := Finset.min'_le S j_I hmem_I
  have hj₀_lt_k : (j₀ : ℕ) < k := Nat.lt_of_le_of_lt hj₀_le hj_I_lt_k
  have hc_lt4 : (σ.symm j₀ : ℕ) < 4 := (hmap_lt4 j₀).mpr hj₀_lt_k
  have hW2_row1_ne1 : ∀ c : Fin 6, (c : ℕ) < 4 → counterexampleW2 1 c ≠ 1 := by
    intro c hc
    fin_cases c <;> dsimp only at hc ⊢
    · simp [counterexampleW2]
    · simp [counterexampleW2, Complex.ext_iff]
    · simp [counterexampleW2, Complex.ext_iff]
    · simp [counterexampleW2]
    · omega
    · omega
  intro hS1
  have hval1 : (τ.permMatrix ℂ * (counterexampleW2 * σ.permMatrix ℂ)) i_star j₀ = 1 :=
    hasRowFirstNonzeroOne_iff.mp hS1 i_star j₀ hj₀_ne hj₀_prev
  rw [hrow_eq j₀, mul_permMatrix_apply] at hval1
  exact hW2_row1_ne1 (σ.symm j₀) hc_lt4 hval1

/-- Refutation of the universal standard-form claim for the four-step normalization procedure: for
any linear order `ord` on `TZero unitCircleSubgroup`, it is *not* true that every execution of
`IsAlgorithmC1Output` on every unit weighing matrix produces a matrix in standard form. -/
theorem not_forall_isAlgorithmC1Output_isStandardForm
    (ord : LinearOrder (TZero unitCircleSubgroup)) :
    ¬ (∀ (n w : ℕ) (W W₄ : Matrix (Fin n) (Fin n) ℂ),
        IsUnitWeighingMatrix w W →
        @IsAlgorithmC1Output unitCircleSubgroup ord n n W W₄ →
        @IsStandardForm ℂ _ unitCircleSubgroup ord n n W₄) := by
  let _ : LinearOrder (TZero unitCircleSubgroup) := ord
  intro hall
  have hW2_mem : counterexampleW2 ∈ tZeroMatrices unitCircleSubgroup 6 6 := by
    rw [mem_tZeroMatrices_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [counterexampleW2, mem_unitSubgroupWithZero_unitCircleSubgroup_iff]
  let rowKey : Fin 6 → Lex (Fin 6 → TZero unitCircleSubgroup) :=
    fun i ↦ toLex (fun j ↦ TZero.mk (counterexampleW2 i j) (hW2_mem i j))
  let τ : Equiv.Perm (Fin 6) := _root_.Tuple.sort rowKey
  have hmono : Monotone (rowKey ∘ τ) := _root_.Tuple.monotone_sort rowKey
  let W₄ : Matrix (Fin 6) (Fin 6) ℂ := τ.permMatrix ℂ * counterexampleW2
  have hW4_mem : W₄ ∈ tZeroMatrices unitCircleSubgroup 6 6 :=
    mul_mem_tZeroMatrices_left
      (permMatrices_subset_monomialTMatrices unitCircleSubgroup 6 (permMatrix_mem_permMatrices τ))
      hW2_mem
  have hW4_lex : HasRowsLexOrdered unitCircleSubgroup W₄ := by
    rw [hasRowsLexOrdered_iff_monotone hW4_mem]
    intro a b hab
    have hstep : rowKey (τ a) ≤ rowKey (τ b) := hmono hab
    have ha_eq : (toLex fun j : Fin 6 ↦ TZero.mk (W₄ a j) (hW4_mem a j)) = rowKey (τ a) := by
      congr 1
      funext j
      exact TZero.ext (by simp [W₄])
    have hb_eq : (toLex fun j : Fin 6 ↦ TZero.mk (W₄ b j) (hW4_mem b j)) = rowKey (τ b) := by
      congr 1
      funext j
      exact TZero.ext (by simp [W₄])
    dsimp only
    rw [ha_eq, hb_eq]
    exact hstep
  have hout : IsAlgorithmC1Output unitCircleSubgroup counterexampleW W₄ := by
    refine ⟨counterexampleW2, ?_, ⟨τ.permMatrix ℂ, permMatrix_mem_permMatrices τ, rfl, hW4_lex⟩⟩
    rw [algStep1_counterexampleW, algStep2_counterexampleW]
    exact isAlgStep3_counterexampleW2
  have hstd := hall 6 4 counterexampleW W₄ isUnitWeighingMatrix_counterexampleW hout
  exact not_hasRowFirstNonzeroOne_of_isAlgorithmC1Output_counterexampleW hout
    (isStandardForm_iff.mp hstd).1

theorem counterexampleWStd_mem_tZeroMatrices_fourthRoots :
    counterexampleWStd ∈ tZeroMatrices fourthRootsSubgroup 6 6 := by
  rw [mem_tZeroMatrices_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [counterexampleWStd]

/-- Explicit monomial equivalence between `counterexampleW` and `counterexampleWStd` over
`fourthRootsSubgroup` (and hence over `unitCircleSubgroup`). -/
theorem isMonomialEquiv_counterexampleW_std :
    IsMonomialEquiv fourthRootsSubgroup counterexampleW counterexampleWStd := by
  let σ₁ : Equiv.Perm (Fin 6) := Equiv.swap (1 : Fin 6) 5 * Equiv.swap (2 : Fin 6) 3
  let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let unegI : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  have huI : uI ∈ fourthRootsSubgroup := by
    rw [mem_fourthRootsSubgroup_iff]; ext
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hunegI : unegI ∈ fourthRootsSubgroup := by
    rw [mem_fourthRootsSubgroup_iff]; ext
    calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  let u₁ : Fin 6 → ℂˣ := ![1, 1, 1, 1, unegI, unegI]
  let u₂ : Fin 6 → ℂˣ := ![1, uI, unegI, 1, unegI, uI]
  have hu₁ : ∀ i, u₁ i ∈ fourthRootsSubgroup := by
    intro i
    fin_cases i <;> simp [u₁, fourthRootsSubgroup.one_mem, hunegI]
  have hu₂ : ∀ i, u₂ i ∈ fourthRootsSubgroup := by
    intro i
    fin_cases i <;> simp [u₂, fourthRootsSubgroup.one_mem, huI, hunegI]
  have hsymm1 : (1 : Equiv.Perm (Fin 6)).symm = 1 := rfl
  refine ⟨monomialMatrix σ₁ u₁, monomialMatrix_mem_monomialTMatrices σ₁ hu₁,
    monomialMatrix 1 u₂, monomialMatrix_mem_monomialTMatrices 1 hu₂, ?_⟩
  ext i j
  rw [mul_monomialMatrix_apply, monomialMatrix_mul_apply, hsymm1]
  fin_cases i <;> fin_cases j <;>
    simp [σ₁, Equiv.swap_apply_def, u₁, u₂, uI, unegI, counterexampleW, counterexampleWStd]

/-- `counterexampleWStd` is a $6 \times 6$ unit weighing matrix of weight $4$. -/
theorem isUnitWeighingMatrix_counterexampleWStd :
    IsUnitWeighingMatrix 4 counterexampleWStd :=
  isUnitWeighingMatrix_counterexampleW.of_isMonomialEquiv
    isMonomialEquiv_counterexampleW_std.of_fourthRoots

/-- `counterexampleWStd` has strictly ordered rows under $1 \prec -1 \prec i \prec -i \prec 0$. -/
theorem hasRowsStrictLexOrdered_counterexampleWStd :
    @HasRowsStrictLexOrdered ℂ _ fourthRootsSubgroup fourthRootsLinearOrder 6 6
      counterexampleWStd := by
  let _ : LinearOrder (TZero fourthRootsSubgroup) := fourthRootsLinearOrder
  rcases fourthRoots_order_chain with ⟨h1_neg1, hneg1_I, hI_negI, hnegI_0⟩
  have hneg1_0 : fourthRootsNegOne < (0 : TZero fourthRootsSubgroup) :=
    (hneg1_I.trans hI_negI).trans hnegI_0
  have h1_0 : (1 : TZero fourthRootsSubgroup) < (0 : TZero fourthRootsSubgroup) :=
    h1_neg1.trans hneg1_0
  rw [hasRowsStrictLexOrdered_iff_strictMono counterexampleWStd_mem_tZeroMatrices_fourthRoots]
  refine strictMono_fin_of_lt_succ fun i : Fin 5 ↦
    (rowLexLT_iff_toLex_lt
      (fun j ↦ counterexampleWStd_mem_tZeroMatrices_fourthRoots i.castSucc j)
      (fun j ↦ counterexampleWStd_mem_tZeroMatrices_fourthRoots i.succ j)).mp ?_
  fin_cases i <;> dsimp only
  · refine ⟨1, fun j hj ↦ ?_, by simp [counterexampleWStd], by simp [counterexampleWStd], ?_⟩
    · have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
      subst hj0; simp [counterexampleWStd]
    · simpa [counterexampleWStd, fourthRootsNegOne] using h1_neg1
  · refine ⟨1, fun j hj ↦ ?_, by simp [counterexampleWStd], by simp [counterexampleWStd], ?_⟩
    · have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
      subst hj0; simp [counterexampleWStd]
    · simpa [counterexampleWStd, fourthRootsNegOne] using hneg1_0
  · refine ⟨4, fun j hj ↦ ?_, by simp [counterexampleWStd], by simp [counterexampleWStd], ?_⟩
    · rw [Fin.lt_def] at hj
      fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | simp [counterexampleWStd]
    · simpa [counterexampleWStd, fourthRootsNegOne] using h1_neg1
  · refine ⟨0, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim,
      by simp [counterexampleWStd], by simp [counterexampleWStd], ?_⟩
    simpa [counterexampleWStd] using h1_0
  · refine ⟨4, fun j hj ↦ ?_, by simp [counterexampleWStd], by simp [counterexampleWStd], ?_⟩
    · rw [Fin.lt_def] at hj
      fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | simp [counterexampleWStd]
    · simpa [counterexampleWStd, fourthRootsI, fourthRootsNegI] using hI_negI

/-- `counterexampleWStd` is in standard form under $1 \prec -1 \prec i \prec -i \prec 0$. -/
theorem isStandardForm_counterexampleWStd :
    @IsStandardForm ℂ _ fourthRootsSubgroup fourthRootsLinearOrder 6 6 counterexampleWStd := by
  let _ : LinearOrder (TZero fourthRootsSubgroup) := fourthRootsLinearOrder
  rw [isStandardForm_iff]
  refine ⟨?_, ?_, ?_, hasRowsStrictLexOrdered_counterexampleWStd.hasRowsLexOrdered⟩
  · rw [hasRowFirstNonzeroOne_iff]
    intro i j hne hprev
    fin_cases i
    · by_cases hj : j = 0
      · subst hj; rfl
      · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hj))
    · by_cases hj : j = 0
      · subst hj; rfl
      · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hj))
    · by_cases hj : j = 0
      · subst hj; rfl
      · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hj))
    · by_cases hj : j = 0
      · subst hj; rfl
      · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hj))
    · fin_cases j
      · exact (hne rfl).elim
      · rfl
      · exfalso; exact one_ne_zero (hprev 1 (by decide))
      · exact (hne rfl).elim
      · exfalso; exact one_ne_zero (hprev 1 (by decide))
      · exfalso; exact one_ne_zero (hprev 1 (by decide))
    · fin_cases j
      · exact (hne rfl).elim
      · rfl
      · exfalso; exact one_ne_zero (hprev 1 (by decide))
      · exact (hne rfl).elim
      · exfalso; exact one_ne_zero (hprev 1 (by decide))
      · exfalso; exact one_ne_zero (hprev 1 (by decide))
  · rw [hasColFirstNonzeroOne_iff]
    intro j i hne hprev
    fin_cases j
    · by_cases hi : i = 0
      · subst hi; rfl
      · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hi))
    · by_cases hi : i = 0
      · subst hi; rfl
      · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hi))
    · by_cases hi : i = 0
      · subst hi; rfl
      · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hi))
    · by_cases hi : i = 0
      · subst hi; rfl
      · exfalso; exact one_ne_zero (hprev 0 (Fin.pos_iff_ne_zero.mpr hi))
    · fin_cases i
      · exact (hne rfl).elim
      · exact (hne rfl).elim
      · rfl
      · exfalso; exact one_ne_zero (hprev 2 (by decide))
      · exfalso; exact one_ne_zero (hprev 2 (by decide))
      · exfalso; exact one_ne_zero (hprev 2 (by decide))
    · fin_cases i
      · exact (hne rfl).elim
      · exact (hne rfl).elim
      · rfl
      · exfalso; exact one_ne_zero (hprev 2 (by decide))
      · exfalso; exact one_ne_zero (hprev 2 (by decide))
      · exfalso; exact one_ne_zero (hprev 2 (by decide))
  · rw [hasFirstRowOnesZeros_iff]
    intro _
    refine ⟨4, by omega, by omega, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | simp [counterexampleWStd]
    · fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | simp [counterexampleWStd]

end CounterexampleMatrices

end Papers.arxiv_1610_07389

end
