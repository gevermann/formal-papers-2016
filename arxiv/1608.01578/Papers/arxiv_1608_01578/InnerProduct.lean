module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_1608_01578.AlgebraicStructure

/-!
# Inner Product on `(Σ_μ, ∔)`

This module formalizes the inner product, norm, and metric on `(Σ_μ, ∔)` from Section 3 of
Kuize Zhang, "Basis for the linear space of matrices under equivalence" (`arXiv:1608.01578v1`),
exhibits counterexamples showing that the unnormalized definition (Equation (32))
fails additivity and the triangle inequality when matrix representatives reduce in dimension,
and constructs the repaired row-normalized inner product making `(Σ_μ, ∔)` a real
`InnerProductSpace`.

## Main declarations

* `Papers.arxiv_1608_01578.frobOnCommonMultiple`: unnormalized Frobenius inner product on a
  common positive row multiple `T`.
* `Papers.arxiv_1608_01578.paperInner`, `Papers.arxiv_1608_01578.paperNorm`,
  `Papers.arxiv_1608_01578.paperDist`: Zhang's unnormalized inner product
  (Equation (32)), induced norm (Equation (33)), and metric (Equation (34))
  evaluated on unique irreducible representatives.
* `Papers.arxiv_1608_01578.errata_paperInner_not_additive`,
  `Papers.arxiv_1608_01578.errata_paperDist_not_triangle`: explicit counterexamples on `Σ_1`
  showing that `paperInner` is not additive and `paperDist` violates the triangle inequality.
* `Papers.arxiv_1608_01578.ratioNormInner`, `Papers.arxiv_1608_01578.normInner`: the
  repaired row-normalized inner product `(1 / t) * ⟪A ⊗ I_{t/A.rows}, B ⊗ I_{t/B.rows}⟫`.
* `Papers.arxiv_1608_01578.QuotientSigma.innerProductSpaceOfPos`: `InnerProductSpace ℝ`
  instance on `(Σ_μ, ∔)` for every `μ > 0`.

## Source correspondence

Corresponds to `basis.tex` (`arXiv:1608.01578v1`), Section 3
(Equations (32)–(34)).

## Formalization Notes

In Section 3 (Equations (32)–(34)), omitting the normalization factor
`1 / t` causes `⟪𝒜, ℬ⟫` to fail additivity when a sum reduces in size (e.g.
`x = ⟨diag(2, 1)⟩`, `y = ⟨diag(0, 1)⟩`, `z = ⟨[1]⟩` give `⟪x ∔ y, z⟫ = 2 ≠ 4 = ⟪x, z⟫ + ⟪y, z⟫`)
and `d(𝒜, ℬ)` to violate the triangle inequality (e.g. `x = ⟨[1]⟩`, `y = 0`, `z = ⟨diag(0, -1)⟩`
give `d(x, z) = √5 > 2 = d(x, y) + d(y, z)`). Dividing by `t` (`normInner`) restores full
representation invariance and all inner-product-space axioms.
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open Matrix PaperLib.Matrix

section CommonLiftFrobenius

/-- Common column count identity: if `A, B : RatioMatrix μ` and `A.rows ∣ T`,
`B.rows ∣ T`, then `A.cols * (T / A.rows) = B.cols * (T / B.rows)`. -/
theorem common_multiple_cols_eq {μ : ℚ} (A B : RatioMatrix μ) {T : ℕ}
    (hA : A.rows ∣ T) (hB : B.rows ∣ T) :
    A.cols * (T / A.rows) = B.cols * (T / B.rows) := by
  have htA : A.rows * (T / A.rows) = T := Nat.mul_div_cancel' hA
  have htB : B.rows * (T / B.rows) = T := Nat.mul_div_cancel' hB
  have hcross : A.rows * B.cols = B.rows * A.cols := RatioMatrix.mul_cols_eq_rows_mul A B
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos A.rows_pos B.rows_pos)
  calc
    (A.rows * B.rows) * (A.cols * (T / A.rows)) =
        (A.rows * (T / A.rows)) * (B.rows * A.cols) := by ring
    _ = T * (A.rows * B.cols) := by rw [htA, hcross]
    _ = (B.rows * (T / B.rows)) * (A.rows * B.cols) := by rw [htB]
    _ = (A.rows * B.rows) * (B.cols * (T / B.rows)) := by ring

/-- Entrywise evaluation of `(X.toPosMatrix.kronOne _).val` inside `frobOnCommonMultiple`. -/
private theorem ratioMatrix_kronOne_val {μ : ℚ} (X : RatioMatrix μ) {T : ℕ}
    (hsX : 0 < T / X.rows) (hrX : X.rows * (T / X.rows) = T)
    (i : Fin T) (j : Fin (X.cols * (T / X.rows))) :
    (X.toPosMatrix.kronOne hsX).val (Fin.cast hrX.symm i) j =
      kroneckerReindex X.val (1 : Matrix (Fin (T / X.rows)) (Fin (T / X.rows)) ℝ)
        (Fin.cast hrX.symm i) j := rfl

/-- Unnormalized Frobenius inner product `⟪A ⊗ I_{T/A.rows}, B ⊗ I_{T/B.rows}⟫` evaluated on any
common positive row multiple `T` of `A.rows` and `B.rows`. -/
def frobOnCommonMultiple {μ : ℚ} (A B : RatioMatrix μ) (T : ℕ) (hT : 0 < T)
    (hA : A.rows ∣ T) (hB : B.rows ∣ T) : ℝ :=
  let hs₁ : 0 < T / A.rows := Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos
  let hs₂ : 0 < T / B.rows := Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos
  let hr₁ : A.rows * (T / A.rows) = T := Nat.mul_div_cancel' hA
  let hr₂ : B.rows * (T / B.rows) = T := Nat.mul_div_cancel' hB
  let hc : A.cols * (T / A.rows) = B.cols * (T / B.rows) := common_multiple_cols_eq A B hA hB
  ∑ i : Fin T, ∑ j : Fin (A.cols * (T / A.rows)),
    (A.toPosMatrix.kronOne hs₁).val (Fin.cast hr₁.symm i) j *
      (B.toPosMatrix.kronOne hs₂).val (Fin.cast hr₂.symm i) (Fin.cast hc j)

/-- Congruence of `frobOnCommonMultiple` under equality of matrix arguments. -/
theorem frobOnCommonMultiple_congr {μ : ℚ} {A₁ A₂ B₁ B₂ : RatioMatrix μ}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    {T₁ T₂ : ℕ} (hT : T₁ = T₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hA₁ : A₁.rows ∣ T₁) (hB₁ : B₁.rows ∣ T₁)
    (hA₂ : A₂.rows ∣ T₂) (hB₂ : B₂.rows ∣ T₂) :
    frobOnCommonMultiple A₁ B₁ T₁ hT₁ hA₁ hB₁ = frobOnCommonMultiple A₂ B₂ T₂ hT₂ hA₂ hB₂ := by
  subst hA; subst hB; subst hT; rfl

/-- Self Frobenius inner product on a common multiple is nonnegative. -/
theorem frobOnCommonMultiple_self_nonneg {μ : ℚ} (A : RatioMatrix μ) (T : ℕ) (hT : 0 < T)
    (hA : A.rows ∣ T) :
    0 ≤ frobOnCommonMultiple A A T hT hA hA := by
  dsimp [frobOnCommonMultiple]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Evaluation of `frobOnCommonMultiple D D D.rows` as the sum of squared entries of `D`. -/
theorem frobOnCommonMultiple_self_rows {μ : ℚ} (D : RatioMatrix μ) :
    frobOnCommonMultiple D D D.rows D.rows_pos (dvd_refl _) (dvd_refl _) =
      ∑ i : Fin D.rows, ∑ j : Fin D.cols, (D.val i j) ^ 2 := by
  dsimp [frobOnCommonMultiple]
  have hcols_self : D.cols * (D.rows / D.rows) = D.cols := by
    rw [Nat.div_self D.rows_pos, mul_one]
  have hterm_eq : ∀ (i : Fin D.rows) (j : Fin (D.cols * (D.rows / D.rows))),
      (D.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
        (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i) j *
      (D.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
        (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i)
        (Fin.cast (common_multiple_cols_eq D D (dvd_refl _) (dvd_refl _)) j) =
      (D.val i (finCongr hcols_self j)) ^ 2 := by
    intro i j
    have hk : ∀ (c : Fin (D.cols * (D.rows / D.rows))) (hc : c.1 = j.1),
        (D.toPosMatrix.kronOne
          (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
          (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i) c =
        D.val i (finCongr hcols_self j) := by
      intro c hc
      have h0 : (D.toPosMatrix.kronOne
          (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
          (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i) c =
          D.val ⟨i.1 / (D.rows / D.rows),
            (finProdFinEquiv.symm (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i)).1.2⟩
            ⟨c.1 / (D.rows / D.rows), (finProdFinEquiv.symm c).1.2⟩ *
          (1 : Matrix (Fin (D.rows / D.rows)) (Fin (D.rows / D.rows)) ℝ)
            ⟨i.1 % (D.rows / D.rows), Nat.mod_lt _
              (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)⟩
            ⟨c.1 % (D.rows / D.rows), Nat.mod_lt _
              (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)⟩ := by
        change kroneckerReindex D.val
            (1 : Matrix (Fin (D.rows / D.rows)) (Fin (D.rows / D.rows)) ℝ)
            (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i) c = _
        rw [kroneckerReindex_apply]
        rfl
      rw [h0]
      simp only [Nat.div_self D.rows_pos, Nat.div_one, Nat.mod_one, Matrix.one_apply,
        ↓reduceIte, mul_one]
      congr 1; ext; exact hc
    exact (congr_arg₂ (· * ·) (hk j rfl)
      (hk (Fin.cast (common_multiple_cols_eq D D (dvd_refl _) (dvd_refl _)) j) rfl)).trans
      (sq _).symm
  have hreidx_col : ∀ (f : Fin (D.cols * (D.rows / D.rows)) → ℝ),
      ∑ j, f j = ∑ j : Fin D.cols, f ((finCongr hcols_self).symm j) :=
    fun f ↦ (Equiv.sum_comp (finCongr hcols_self).symm f).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j : Fin (D.cols * (D.rows / D.rows)),
        (D.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
          (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i) j *
        (D.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd D.rows_pos (dvd_refl _)) D.rows_pos)).val
          (Fin.cast (Nat.mul_div_cancel' (dvd_refl _)).symm i)
          (Fin.cast (common_multiple_cols_eq D D (dvd_refl _) (dvd_refl _)) j)
      = ∑ j : Fin (D.cols * (D.rows / D.rows)), (D.val i (finCongr hcols_self j)) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ hterm_eq i j
    _ = ∑ j : Fin D.cols, (D.val i j) ^ 2 := by
          rw [hreidx_col]
          simp only [Equiv.apply_symm_apply]

/-- Symmetry of `frobOnCommonMultiple`. -/
theorem frobOnCommonMultiple_comm {μ : ℚ} (A B : RatioMatrix μ) (T : ℕ) (hT : 0 < T)
    (hA : A.rows ∣ T) (hB : B.rows ∣ T) :
    frobOnCommonMultiple A B T hT hA hB = frobOnCommonMultiple B A T hT hB hA := by
  dsimp [frobOnCommonMultiple]
  have hc := common_multiple_cols_eq A B hA hB
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hc j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.cast_injective hc h)
    (fun b _ ↦ ⟨Fin.cast hc.symm b, Finset.mem_univ _, by simp⟩) fun j _ ↦ ?_
  rw [mul_comm]
  rfl

/-- Scaling the common row multiple `T ↦ m * T` (`0 < m`) multiplies `frobOnCommonMultiple`
by `m`. -/
theorem frobOnCommonMultiple_mul_left {μ : ℚ} (A B : RatioMatrix μ)
    {m T : ℕ} (hm : 0 < m) (hT : 0 < T) (hA : A.rows ∣ T) (hB : B.rows ∣ T) :
    frobOnCommonMultiple A B (m * T) (Nat.mul_pos hm hT)
        (dvd_mul_of_dvd_right hA m) (dvd_mul_of_dvd_right hB m) =
      (m : ℝ) * frobOnCommonMultiple A B T hT hA hB := by
  dsimp [frobOnCommonMultiple]
  set sA := T / A.rows
  set sB := T / B.rows
  have hsA_mul : A.rows * sA = T := Nat.mul_div_cancel' hA
  have hsB_mul : B.rows * sB = T := Nat.mul_div_cancel' hB
  have hsA_m : (m * T) / A.rows = m * sA := Nat.mul_div_assoc m hA
  have hsB_m : (m * T) / B.rows = m * sB := Nat.mul_div_assoc m hB
  have hc₀ : A.cols * sA = B.cols * sB := common_multiple_cols_eq A B hA hB
  have hc₁ : A.cols * ((m * T) / A.rows) = (A.cols * sA) * m := by
    rw [hsA_m]; ring
  have hreidx_i : ∀ (f : Fin (m * T) → ℝ),
      ∑ i : Fin (m * T), f i =
        ∑ p : Fin T × Fin m, f (Fin.cast (mul_comm T m) (finProdFinEquiv p)) := by
    intro f
    refine Finset.sum_bij
      (fun i _ ↦ finProdFinEquiv.symm (Fin.cast (mul_comm m T) i))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ a₂ _ _ h ↦ Fin.cast_injective (mul_comm m T) (finProdFinEquiv.symm.injective h))
      (fun p _ ↦ ⟨Fin.cast (mul_comm T m) (finProdFinEquiv p), Finset.mem_univ _, by simp⟩)
      fun i _ ↦ ?_
    congr 1; ext
    simp only [finProdFinEquiv, Fin.val_cast, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Fin.coe_divNat, Fin.coe_modNat]
    exact (Nat.mod_add_div i.1 m).symm
  have hreidx_j : ∀ (g : Fin (A.cols * ((m * T) / A.rows)) → ℝ),
      ∑ j : Fin (A.cols * ((m * T) / A.rows)), g j =
        ∑ q : Fin (A.cols * sA) × Fin m, g (Fin.cast hc₁.symm (finProdFinEquiv q)) := by
    intro g
    refine Finset.sum_bij
      (fun j _ ↦ finProdFinEquiv.symm (Fin.cast hc₁ j))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ a₂ _ _ h ↦ Fin.cast_injective hc₁ (finProdFinEquiv.symm.injective h))
      (fun q _ ↦ ⟨Fin.cast hc₁.symm (finProdFinEquiv q), Finset.mem_univ _, by simp⟩)
      fun j _ ↦ ?_
    congr 1; ext
    simp only [finProdFinEquiv, Fin.val_cast, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Fin.coe_divNat, Fin.coe_modNat]
    exact (Nat.mod_add_div j.1 m).symm
  rw [hreidx_i]
  simp_rw [hreidx_j]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (i₀ : Fin T) (w : Fin m) (j₀ : Fin (A.cols * sA)) (w' : Fin m)
      (hs₁' : 0 < (m * T) / A.rows) (hr₁' : A.rows * ((m * T) / A.rows) = m * T)
      (hs₂' : 0 < (m * T) / B.rows) (hr₂' : B.rows * ((m * T) / B.rows) = m * T)
      (hc' : A.cols * ((m * T) / A.rows) = B.cols * ((m * T) / B.rows)),
      ((A.toPosMatrix.kronOne hs₁').val
          (Fin.cast hr₁'.symm (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w))))
          (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w'))) *
        (B.toPosMatrix.kronOne hs₂').val
          (Fin.cast hr₂'.symm (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w))))
          (Fin.cast hc' (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w'))))) =
      if w = w' then
        (A.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos)).val
            (Fin.cast hsA_mul.symm i₀) j₀ *
          (B.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos)).val
            (Fin.cast hsB_mul.symm i₀) (Fin.cast hc₀ j₀)
      else 0 := by
    intro i₀ w j₀ w' hs₁' hr₁' hs₂' hr₂' hc'
    have hdiv_step : ∀ (x m s w : ℕ), 0 < m → w < m → (x * m + w) / (m * s) = x / s := by
      intro x m s w hm' hw'
      calc
        (x * m + w) / (m * s) = (m * x + w) / m / s := by
          rw [mul_comm x m, Nat.div_div_eq_div_mul]
        _ = x / s := by
          rw [Nat.mul_add_div hm', Nat.div_eq_of_lt hw', add_zero]
    have hmod_step : ∀ (x m s w : ℕ), 0 < s → w < m →
        (x * m + w) % (m * s) = (x % s) * m + w := by
      intro x m s w hs' hw'
      have h1 : x * m + w = (m * s) * (x / s) + ((x % s) * m + w) := by
        have := (Nat.div_add_mod x s).symm
        nlinarith
      have hlt : (x % s) * m + w < m * s := by
        have h1' : (x % s + 1) * m ≤ s * m := Nat.mul_le_mul_right m (Nat.mod_lt x hs')
        rw [Nat.add_mul, one_mul, mul_comm s m] at h1'
        omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hlhs_kron : ((A.toPosMatrix.kronOne hs₁').val
          (Fin.cast hr₁'.symm (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w))))
          (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w'))) *
        (B.toPosMatrix.kronOne hs₂').val
          (Fin.cast hr₂'.symm (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w))))
          (Fin.cast hc' (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w'))))) =
      (kroneckerReindex A.val (1 : Matrix (Fin ((m * T) / A.rows)) (Fin ((m * T) / A.rows)) ℝ)
          (Fin.cast hr₁'.symm (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w))))
          (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w'))) *
        kroneckerReindex B.val (1 : Matrix (Fin ((m * T) / B.rows)) (Fin ((m * T) / B.rows)) ℝ)
          (Fin.cast hr₂'.symm (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w))))
          (Fin.cast hc' (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w'))))) := rfl
    have hrhs_kron : ((A.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos)).val
          (Fin.cast hsA_mul.symm i₀) j₀ *
        (B.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos)).val
          (Fin.cast hsB_mul.symm i₀) (Fin.cast hc₀ j₀)) =
      (kroneckerReindex A.val (1 : Matrix (Fin (T / A.rows)) (Fin (T / A.rows)) ℝ)
          (Fin.cast hsA_mul.symm i₀) j₀ *
        kroneckerReindex B.val (1 : Matrix (Fin (T / B.rows)) (Fin (T / B.rows)) ℝ)
          (Fin.cast hsB_mul.symm i₀) (Fin.cast hc₀ j₀)) := rfl
    rw [hlhs_kron, hrhs_kron, kroneckerReindex_apply, kroneckerReindex_apply]
    simp only [Matrix.one_apply, Fin.ext_iff, Fin.divNat, Fin.modNat]
    have hi_val : (finProdFinEquiv (i₀, w)).1 = i₀.1 * m + w.1 := by
      simp [finProdFinEquiv]; ring
    have hj_val : (finProdFinEquiv (j₀, w')).1 = j₀.1 * m + w'.1 := by
      simp [finProdFinEquiv]; ring
    have hsA_pos : 0 < sA := Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos
    have hsB_pos : 0 < sB := Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos
    have hi_div : (i₀.1 * m + w.1) / ((m * T) / A.rows) = i₀.1 / sA := by
      rw [hsA_m]; exact hdiv_step i₀.1 m sA w.1 hm w.2
    have hj_div : (j₀.1 * m + w'.1) / ((m * T) / A.rows) = j₀.1 / sA := by
      rw [hsA_m]; exact hdiv_step j₀.1 m sA w'.1 hm w'.2
    have hi_divB : (i₀.1 * m + w.1) / ((m * T) / B.rows) = i₀.1 / sB := by
      rw [hsB_m]; exact hdiv_step i₀.1 m sB w.1 hm w.2
    have hj_divB : (j₀.1 * m + w'.1) / ((m * T) / B.rows) = j₀.1 / sB := by
      rw [hsB_m]; exact hdiv_step j₀.1 m sB w'.1 hm w'.2
    have hi_modA : (i₀.1 * m + w.1) % ((m * T) / A.rows) = (i₀.1 % sA) * m + w.1 := by
      rw [hsA_m]; exact hmod_step i₀.1 m sA w.1 hsA_pos w.2
    have hj_modA : (j₀.1 * m + w'.1) % ((m * T) / A.rows) = (j₀.1 % sA) * m + w'.1 := by
      rw [hsA_m]; exact hmod_step j₀.1 m sA w'.1 hsA_pos w'.2
    have hi_modB : (i₀.1 * m + w.1) % ((m * T) / B.rows) = (i₀.1 % sB) * m + w.1 := by
      rw [hsB_m]; exact hmod_step i₀.1 m sB w.1 hsB_pos w.2
    have hj_modB : (j₀.1 * m + w'.1) % ((m * T) / B.rows) = (j₀.1 % sB) * m + w'.1 := by
      rw [hsB_m]; exact hmod_step j₀.1 m sB w'.1 hsB_pos w'.2
    by_cases hw : w = w'
    · subst hw
      have hA_eq : A.val ⟨(Fin.cast hr₁'.symm
              (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w)))).1 /
            ((m * T) / A.rows), (finProdFinEquiv.symm (Fin.cast hr₁'.symm
              (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w))))).1.2⟩
          ⟨(Fin.cast hc₁.symm (finProdFinEquiv (j₀, w))).1 / ((m * T) / A.rows),
            (finProdFinEquiv.symm (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w)))).1.2⟩ =
          A.val ⟨(Fin.cast hsA_mul.symm i₀).1 / (T / A.rows),
              (finProdFinEquiv.symm (Fin.cast hsA_mul.symm i₀)).1.2⟩
            ⟨j₀.1 / (T / A.rows), (finProdFinEquiv.symm j₀).1.2⟩ := by
        congr 1
        · ext; simp only [Fin.val_cast, hi_val]; exact hi_div
        · ext; simp only [Fin.val_cast, hj_val]; exact hj_div
      have hB_eq : B.val ⟨(Fin.cast hr₂'.symm
              (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w)))).1 /
            ((m * T) / B.rows), (finProdFinEquiv.symm (Fin.cast hr₂'.symm
              (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w))))).1.2⟩
          ⟨(Fin.cast hc' (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w)))).1 /
            ((m * T) / B.rows), (finProdFinEquiv.symm (Fin.cast hc'
              (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w))))).1.2⟩ =
          B.val ⟨(Fin.cast hsB_mul.symm i₀).1 / (T / B.rows),
              (finProdFinEquiv.symm (Fin.cast hsB_mul.symm i₀)).1.2⟩
            ⟨(Fin.cast hc₀ j₀).1 / (T / B.rows),
              (finProdFinEquiv.symm (Fin.cast hc₀ j₀)).1.2⟩ := by
        congr 1
        · ext; simp only [Fin.val_cast, hi_val]; exact hi_divB
        · ext; simp only [Fin.val_cast, hj_val]; exact hj_divB
      have hmodA_iff : (Fin.cast hr₁'.symm
              (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w)))).1 %
            ((m * T) / A.rows) =
          (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w))).1 % ((m * T) / A.rows) ↔
          (Fin.cast hsA_mul.symm i₀).1 % (T / A.rows) = j₀.1 % (T / A.rows) := by
        simp only [Fin.val_cast, hi_val, hj_val]
        change (i₀.1 * m + w.1) % ((m * T) / A.rows) = (j₀.1 * m + w.1) % ((m * T) / A.rows) ↔
          i₀.1 % sA = j₀.1 % sA
        rw [hi_modA, hj_modA, add_right_cancel_iff, Nat.mul_left_inj (Nat.ne_of_gt hm)]
      have hmodB_iff : (Fin.cast hr₂'.symm
              (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w)))).1 %
            ((m * T) / B.rows) =
          (Fin.cast hc' (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w)))).1 %
            ((m * T) / B.rows) ↔
          (Fin.cast hsB_mul.symm i₀).1 % (T / B.rows) = (Fin.cast hc₀ j₀).1 % (T / B.rows) := by
        simp only [Fin.val_cast, hi_val, hj_val]
        change (i₀.1 * m + w.1) % ((m * T) / B.rows) = (j₀.1 * m + w.1) % ((m * T) / B.rows) ↔
          i₀.1 % sB = j₀.1 % sB
        rw [hi_modB, hj_modB, add_right_cancel_iff, Nat.mul_left_inj (Nat.ne_of_gt hm)]
      simp only [hA_eq, hB_eq, ↓reduceIte, hmodA_iff, hmodB_iff, kroneckerReindex_apply,
        Fin.divNat, Fin.modNat, Matrix.one_apply, Fin.ext_iff]
    · have hw_ne : (w.1 = w'.1) ↔ False :=
        ⟨fun h ↦ hw (Fin.ext h), False.elim⟩
      have hmodA_iff :
          ((Fin.cast hr₁'.symm
              (Fin.cast (mul_comm T m) (finProdFinEquiv (i₀, w)))).1 %
            ((m * T) / A.rows) =
          (Fin.cast hc₁.symm (finProdFinEquiv (j₀, w'))).1 % ((m * T) / A.rows)) ↔ False := by
        simp only [Fin.val_cast, hi_val, hj_val]
        rw [hi_modA, hj_modA]
        refine ⟨fun h ↦ hw (Fin.ext ?_), False.elim⟩
        have h1 : ((i₀.1 % sA) * m + w.1) % m = w.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w.2]
        have h2 : ((j₀.1 % sA) * m + w'.1) % m = w'.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w'.2]
        rw [← h1, ← h2, h]
      simp only [hw_ne, ↓reduceIte, mul_zero, zero_mul, hmodA_iff]
  rw [show ((m : ℝ) * ∑ i : Fin T, ∑ j : Fin (A.cols * sA),
      (A.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos)).val
          (Fin.cast hsA_mul.symm i) j *
        (B.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos)).val
          (Fin.cast hsB_mul.symm i) (Fin.cast hc₀ j)) =
      ∑ i₀ : Fin T, ∑ _w : Fin m, ∑ j₀ : Fin (A.cols * sA),
        (A.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos)).val
            (Fin.cast hsA_mul.symm i₀) j₀ *
          (B.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos)).val
            (Fin.cast hsB_mul.symm i₀) (Fin.cast hc₀ j₀) by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]]
  refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  refine Eq.trans
    (Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun w' _ ↦
      hterm i₀ w j₀ w'
        (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm hT) (dvd_mul_of_dvd_right hA m)) A.rows_pos)
        (Nat.mul_div_cancel' (dvd_mul_of_dvd_right hA m))
        (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm hT) (dvd_mul_of_dvd_right hB m)) B.rows_pos)
        (Nat.mul_div_cancel' (dvd_mul_of_dvd_right hB m))
        (common_multiple_cols_eq A B (dvd_mul_of_dvd_right hA m) (dvd_mul_of_dvd_right hB m))) ?_
  have hsum_w' : ∀ (i₀ : Fin T) (w : Fin m) (j₀ : Fin (A.cols * sA))
      (hrA : A.rows * sA = T) (hrB : B.rows * sB = T),
      (∑ w' : Fin m, if w = w' then
        (A.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos)).val
            (Fin.cast hrA.symm i₀) j₀ *
          (B.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos)).val
            (Fin.cast hrB.symm i₀) (Fin.cast hc₀ j₀)
      else 0) =
      (A.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos)).val
          (Fin.cast hrA.symm i₀) j₀ *
        (B.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos)).val
          (Fin.cast hrB.symm i₀) (Fin.cast hc₀ j₀) := by
    intro i₀ w j₀ hrA hrB
    rw [Finset.sum_eq_single w]
    · simp only [↓reduceIte]
    · intro w' _ hne; simp only [Ne.symm hne, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ w) hnot
  simp_rw [hsum_w' _ _ _ hsA_mul hsB_mul]

/-- Row-normalized Frobenius inner product `(1 / T) * frobOnCommonMultiple` is independent of the
choice of common multiple `T` of `A.rows` and `B.rows`. -/
theorem frobOnCommonMultiple_div_eq {μ : ℚ} (A B : RatioMatrix μ)
    {T₁ T₂ : ℕ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hA₁ : A.rows ∣ T₁) (hB₁ : B.rows ∣ T₁)
    (hA₂ : A.rows ∣ T₂) (hB₂ : B.rows ∣ T₂) :
    frobOnCommonMultiple A B T₁ hT₁ hA₁ hB₁ / (T₁ : ℝ) =
      frobOnCommonMultiple A B T₂ hT₂ hA₂ hB₂ / (T₂ : ℝ) := by
  have hT₁_ne : (T₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT₁)
  have hT₂_ne : (T₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT₂)
  have h1 := frobOnCommonMultiple_mul_left A B hT₂ hT₁ hA₁ hB₁
  have h2 := frobOnCommonMultiple_mul_left A B hT₁ hT₂ hA₂ hB₂
  have heq : frobOnCommonMultiple A B (T₂ * T₁) (Nat.mul_pos hT₂ hT₁)
      (dvd_mul_of_dvd_right hA₁ T₂) (dvd_mul_of_dvd_right hB₁ T₂) =
      frobOnCommonMultiple A B (T₁ * T₂) (Nat.mul_pos hT₁ hT₂)
        (dvd_mul_of_dvd_right hA₂ T₁) (dvd_mul_of_dvd_right hB₂ T₁) := by
    have hcongr : ∀ {N₁ N₂ : ℕ} (hN : N₁ = N₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
        (hA₁' : A.rows ∣ N₁) (hB₁' : B.rows ∣ N₁) (hA₂' : A.rows ∣ N₂) (hB₂' : B.rows ∣ N₂),
        frobOnCommonMultiple A B N₁ hN₁ hA₁' hB₁' =
          frobOnCommonMultiple A B N₂ hN₂ hA₂' hB₂' := by
      intro N₁ N₂ hN _ _ _ _ _ _; subst hN; rfl
    exact hcongr (mul_comm T₂ T₁) _ _ _ _ _ _
  rw [h1, h2] at heq
  rw [div_eq_div_iff hT₁_ne hT₂_ne]
  linarith

/-- Compatibility of `frobOnCommonMultiple` with `RatioMatrix.kronOne`: replacing `A` by
`A.kronOne hs` at any common multiple `T` divisible by `(A.kronOne hs).rows` leaves
`frobOnCommonMultiple` unchanged. -/
theorem frobOnCommonMultiple_kronOne_left {μ : ℚ} (A B : RatioMatrix μ) {s T : ℕ}
    (hs : 0 < s) (hT : 0 < T) (hAs : (A.kronOne hs).rows ∣ T) (hB : B.rows ∣ T) :
    frobOnCommonMultiple (A.kronOne hs) B T hT hAs hB =
      frobOnCommonMultiple A B T hT (dvd_trans (dvd_mul_right A.rows s) hAs) hB := by
  have hA : A.rows ∣ T := dvd_trans (dvd_mul_right A.rows s) hAs
  have hkr : (A.kronOne hs).toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hAs)
      (A.kronOne hs).rows_pos) =
      A.toPosMatrix.kronOne (Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos) := by
    change (A.toPosMatrix.kronOne hs).kronOne _ = A.toPosMatrix.kronOne _
    rw [A.toPosMatrix.kronOne_kronOne hs _]
    congr 1
    have h1 : (A.rows * s) * (T / (A.rows * s)) = T := Nat.mul_div_cancel' hAs
    have h2 : A.rows * (T / A.rows) = T := Nat.mul_div_cancel' hA
    apply Nat.eq_of_mul_eq_mul_left A.rows_pos
    calc
      A.rows * (s * (T / (A.rows * s))) = (A.rows * s) * (T / (A.rows * s)) := by ring
      _ = T := h1
      _ = A.rows * (T / A.rows) := h2.symm
  dsimp [frobOnCommonMultiple]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcA : (A.kronOne hs).cols * (T / (A.kronOne hs).rows) = A.cols * (T / A.rows) := by
    have h1 : (A.kronOne hs).cols * (T / (A.kronOne hs).rows) = B.cols * (T / B.rows) :=
      common_multiple_cols_eq (A.kronOne hs) B hAs hB
    have h2 : A.cols * (T / A.rows) = B.cols * (T / B.rows) :=
      common_multiple_cols_eq A B hA hB
    exact h1.trans h2.symm
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hcA j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.cast_injective hcA h)
    (fun b _ ↦ ⟨Fin.cast hcA.symm b, Finset.mem_univ _, by simp⟩) fun j _ ↦ ?_
  congr 1
  have hsub : ∀ {X Y : PosMatrix} (h : X = Y) (hr₁ : T = X.rows) (hr₂ : T = Y.rows)
      (hc₁ : (A.kronOne hs).cols * (T / (A.kronOne hs).rows) = X.cols)
      (hc₂ : A.cols * (T / A.rows) = Y.cols),
      X.val (Fin.cast hr₁ i) (Fin.cast hc₁ j) =
        Y.val (Fin.cast hr₂ i) (Fin.cast hc₂ (Fin.cast hcA j)) := by
    intro X Y h _ _ _ _; subst h; rfl
  exact hsub hkr _ _ rfl rfl

end CommonLiftFrobenius

section PaperUnnormalizedInnerProduct

/-- Unique irreducible representative of `A : RatioMatrix μ` (Theorem 8). -/
noncomputable def RatioMatrix.irreducibleRep {μ : ℚ} (A : RatioMatrix μ) : RatioMatrix μ :=
  let h := exists_irreducible A.toPosMatrix
  let A₀ := Classical.choose h
  have hspec := Classical.choose_spec h
  { rows := A₀.rows
    cols := A₀.cols
    rows_pos := A₀.rows_pos
    cols_pos := A₀.cols_pos
    ratio_eq := (PosMatrix.ratio_eq_of_leftIdEquiv hspec.1).symm.trans A.ratio_eq
    val := A₀.val }

theorem RatioMatrix.irreducibleRep_toPosMatrix {μ : ℚ} (A : RatioMatrix μ) :
    LeftIdEquiv A.toPosMatrix A.irreducibleRep.toPosMatrix ∧
      IsIrreducible A.irreducibleRep.toPosMatrix :=
  Classical.choose_spec (exists_irreducible A.toPosMatrix)

theorem RatioMatrix.irreducibleRep_eq_of_leftIdEquiv {μ : ℚ} {A B : RatioMatrix μ}
    (heq : LeftIdEquiv A.toPosMatrix B.toPosMatrix) :
    A.irreducibleRep = B.irreducibleRep := by
  have hA := A.irreducibleRep_toPosMatrix
  have hB := B.irreducibleRep_toPosMatrix
  apply RatioMatrix.toPosMatrix_injective
  exact unique_irreducible hA.2 hB.2
    (leftIdEquiv_trans (leftIdEquiv_symm hA.1) (leftIdEquiv_trans heq hB.1))

theorem RatioMatrix.irreducibleRep_eq_self {μ : ℚ} {A : RatioMatrix μ}
    (hirr : IsIrreducible A.toPosMatrix) :
    A.irreducibleRep = A := by
  have hA := A.irreducibleRep_toPosMatrix
  apply RatioMatrix.toPosMatrix_injective
  exact unique_irreducible hA.2 hirr (leftIdEquiv_symm hA.1)

/-- Unique irreducible representative of an equivalence class `𝒜 ∈ Σ_μ` (Theorem 8). -/
noncomputable def QuotientSigma.irreducibleRep {μ : ℚ} (x : QuotientSigma μ) : RatioMatrix μ :=
  Quotient.lift RatioMatrix.irreducibleRep
    (fun _ _ h ↦ RatioMatrix.irreducibleRep_eq_of_leftIdEquiv h) x

@[simp]
theorem QuotientSigma.irreducibleRep_mk {μ : ℚ} (A : RatioMatrix μ) :
    (QuotientSigma.mk A).irreducibleRep = A.irreducibleRep :=
  rfl

/-- Zhang's unnormalized inner product on `Σ_μ` (Equation (32)):
`⟪𝒜, ℬ⟫ := ⟪A ⊗ I_{t/(μp)}, B ⊗ I_{t/(μq)}⟫` where `A, B` are the unique irreducible
representatives of `𝒜, ℬ` and `t = lcm(A.rows, B.rows)`. -/
noncomputable def paperInner {μ : ℚ} (x y : QuotientSigma μ) : ℝ :=
  let A := x.irreducibleRep
  let B := y.irreducibleRep
  let t := Nat.lcm A.rows B.rows
  frobOnCommonMultiple A B t (Nat.lcm_pos A.rows_pos B.rows_pos)
    (Nat.dvd_lcm_left A.rows B.rows) (Nat.dvd_lcm_right A.rows B.rows)

/-- Zhang's norm induced by Equation (32) (Equation (33)):
`‖𝒜‖ := √⟪𝒜, 𝒜⟫`. -/
noncomputable def paperNorm {μ : ℚ} (x : QuotientSigma μ) : ℝ :=
  Real.sqrt (paperInner x x)

/-- Zhang's distance induced by Equation (33) (Equation (34)):
`d(𝒜, ℬ) := ‖𝒜 ⊟ ℬ‖`. -/
noncomputable def paperDist {μ : ℚ} (x y : QuotientSigma μ) : ℝ :=
  paperNorm (QuotientSigma.sts x y)

/-- Expressing `paperDist x y` directly as `√(paperInner (x ⊟ y) (x ⊟ y))`. -/
theorem paperDist_eq_sqrt_paperInner {μ : ℚ} (x y : QuotientSigma μ) :
    paperDist x y = Real.sqrt (paperInner (QuotientSigma.sts x y) (QuotientSigma.sts x y)) :=
  rfl

/-- Evaluation of `paperInner` on irreducible representatives `A, B : RatioMatrix μ`. -/
theorem paperInner_mk_of_isIrreducible {μ : ℚ} (A B : RatioMatrix μ)
    (hA : IsIrreducible A.toPosMatrix) (hB : IsIrreducible B.toPosMatrix) :
    paperInner (QuotientSigma.mk A) (QuotientSigma.mk B) =
      frobOnCommonMultiple A B (Nat.lcm A.rows B.rows) (Nat.lcm_pos A.rows_pos B.rows_pos)
        (Nat.dvd_lcm_left A.rows B.rows) (Nat.dvd_lcm_right A.rows B.rows) := by
  have hA' : (QuotientSigma.mk A).irreducibleRep = A :=
    (QuotientSigma.irreducibleRep_mk A).trans (A.irreducibleRep_eq_self hA)
  have hB' : (QuotientSigma.mk B).irreducibleRep = B :=
    (QuotientSigma.irreducibleRep_mk B).trans (B.irreducibleRep_eq_self hB)
  dsimp [paperInner]
  exact frobOnCommonMultiple_congr hA' hB'
    (congr_arg₂ Nat.lcm (congr_arg RatioMatrix.rows hA') (congr_arg RatioMatrix.rows hB'))
    _ _ _ _ _ _

private lemma posMatrix_ext {A B : PosMatrix} (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (hv : ∀ (i : Fin A.rows) (j : Fin A.cols),
      A.val i j = B.val (Fin.cast hr i) (Fin.cast hc j)) :
    A = B := by
  rcases A with ⟨rA, cA, hrA, hcA, vA⟩
  rcases B with ⟨rB, cB, hrB, hcB, vB⟩
  dsimp at hr hc hv
  subst hr hc
  congr 1
  ext i j
  exact hv i j

private lemma posMatrix_val_eq {A B : PosMatrix} (h : A = B)
    (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (i : Fin A.rows) (j : Fin A.cols) :
    A.val i j = B.val (Fin.cast hr i) (Fin.cast hc j) := by
  subst h; rfl

private lemma isIrreducible_of_rows_eq_one {μ : ℚ} (M : RatioMatrix μ) (hM : M.rows = 1) :
    IsIrreducible M.toPosMatrix := by
  rintro ⟨B, s, hs, heq⟩
  have hrows : M.rows = B.rows * s := congr_arg PosMatrix.rows heq
  have hB : 1 ≤ B.rows := B.rows_pos
  nlinarith

private lemma isIrreducible_of_rows_eq_two_diag (M : RatioMatrix 1)
    (h0r : 0 < M.rows) (h1r : 1 < M.rows) (h0c : 0 < M.cols) (h1c : 1 < M.cols)
    (hM : M.rows = 2) (hne : M.val ⟨0, h0r⟩ ⟨0, h0c⟩ ≠ M.val ⟨1, h1r⟩ ⟨1, h1c⟩) :
    IsIrreducible M.toPosMatrix := by
  rintro ⟨B, s, hs, heq⟩
  have hrows_eq : M.toPosMatrix.rows = (B.kronOne _).rows := congr_arg PosMatrix.rows heq
  have hcols_eq : M.toPosMatrix.cols = (B.kronOne _).cols := congr_arg PosMatrix.cols heq
  have hrows : 2 = B.rows * s := hM ▸ hrows_eq
  have hB_pos : 0 < B.rows := B.rows_pos
  have hs2 : s = 2 := by nlinarith
  have hB1 : B.rows = 1 := by nlinarith
  have hcol : M.cols = 2 := by
    have hrat := M.ratio_eq
    rw [hM] at hrat
    have hc_ne : (M.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt M.cols_pos)
    rw [div_eq_one_iff_eq hc_ne] at hrat
    exact_mod_cast hrat.symm
  have hcols : 2 = B.cols * s := hcol ▸ hcols_eq
  have hBc1 : B.cols = 1 := by nlinarith
  have h00 := posMatrix_val_eq heq hrows_eq hcols_eq ⟨0, h0r⟩ ⟨0, h0c⟩
  have h11 := posMatrix_val_eq heq hrows_eq hcols_eq ⟨1, h1r⟩ ⟨1, h1c⟩
  rw [RatioMatrix.toPosMatrix_val, PosMatrix.kronOne_val] at h00 h11
  have h00' : M.val ⟨0, h0r⟩ ⟨0, h0c⟩ =
      kroneckerReindex B.val 1 ⟨0, hrows ▸ zero_lt_two⟩ ⟨0, hcols ▸ zero_lt_two⟩ := h00
  have h11' : M.val ⟨1, h1r⟩ ⟨1, h1c⟩ =
      kroneckerReindex B.val 1 ⟨1, hrows ▸ one_lt_two⟩ ⟨1, hcols ▸ one_lt_two⟩ := h11
  rw [kroneckerReindex_apply] at h00' h11'
  simp only [Fin.divNat, Fin.modNat, Matrix.one_apply,
    ↓reduceIte, mul_one] at h00' h11'
  refine hne (h00'.trans (Eq.trans ?_ h11'.symm))
  congr 1 <;> ext <;> change 0 / s = 1 / s <;> simp [hs2]

private def mkOneMat (a : ℝ) : RatioMatrix 1 :=
  ⟨1, 1, zero_lt_one, zero_lt_one, by norm_num, Matrix.of fun _ _ ↦ a⟩

private def mkTwoDiagMat (d₀ d₁ : ℝ) : RatioMatrix 1 :=
  ⟨2, 2, zero_lt_two, zero_lt_two, by norm_num,
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then d₀ else if i = 1 ∧ j = 1 then d₁ else 0⟩

private lemma ratio_kronOne_val_apply {μ : ℚ} (A : RatioMatrix μ) {s : ℕ} (hs : 0 < s)
    (i : Fin (A.toPosMatrix.kronOne hs).rows) (j : Fin (A.toPosMatrix.kronOne hs).cols) :
    (A.toPosMatrix.kronOne hs).val i j =
      A.val ⟨i.1 / s, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩
        ⟨j.1 / s, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.2)⟩ *
      (if i.1 % s = j.1 % s then 1 else 0) := by
  rw [PosMatrix.kronOne_val, RatioMatrix.toPosMatrix_val]
  change kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ) ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ = _
  rw [kroneckerReindex_apply]
  simp only [Fin.divNat, Fin.modNat, Matrix.one_apply, Fin.ext_iff]

private theorem frobOnCommonMultiple_apply {μ : ℚ} (A B : RatioMatrix μ) (T : ℕ) (hT : 0 < T)
    (hA : A.rows ∣ T) (hB : B.rows ∣ T) :
    frobOnCommonMultiple A B T hT hA hB =
      ∑ i : Fin T, ∑ j : Fin (A.cols * (T / A.rows)),
        (A.val ⟨i.1 / (T / A.rows), Nat.div_lt_of_lt_mul (by
            have h1 := Nat.mul_div_cancel' hA; rw [mul_comm] at h1; omega)⟩
          ⟨j.1 / (T / A.rows), Nat.div_lt_of_lt_mul (by
            have _ := mul_comm (T / A.rows) A.cols; linarith [j.2])⟩ *
          (if i.1 % (T / A.rows) = j.1 % (T / A.rows) then 1 else 0)) *
        (B.val ⟨i.1 / (T / B.rows), Nat.div_lt_of_lt_mul (by
            have h1 := Nat.mul_div_cancel' hB; rw [mul_comm] at h1; omega)⟩
          ⟨j.1 / (T / B.rows), Nat.div_lt_of_lt_mul (by
            have h1 := common_multiple_cols_eq A B hA hB
            have _ := mul_comm B.cols (T / B.rows)
            linarith [j.2])⟩ *
          (if i.1 % (T / B.rows) = j.1 % (T / B.rows) then 1 else 0)) := by
  dsimp only [frobOnCommonMultiple]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hA_val := ratio_kronOne_val_apply A (Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos)
    (Fin.cast (Nat.mul_div_cancel' hA).symm i) j
  have hB_val := ratio_kronOne_val_apply B (Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos)
    (Fin.cast (Nat.mul_div_cancel' hB).symm i) (Fin.cast (common_multiple_cols_eq A B hA hB) j)
  rw [hA_val, hB_val]
  rfl

private theorem frob_one_by_one (a b : ℝ)
    (hA : (mkOneMat a).rows ∣ 1 := by dsimp [mkOneMat]; norm_num)
    (hB : (mkOneMat b).rows ∣ 1 := by dsimp [mkOneMat]; norm_num) :
    frobOnCommonMultiple (mkOneMat a) (mkOneMat b) 1 zero_lt_one hA hB = a * b := by
  rw [frobOnCommonMultiple_apply]
  simp only [Finset.sum_fin_eq_sum_range]
  simp [mkOneMat]

private theorem frob_two_by_two_diag_one (d₀ d₁ c : ℝ)
    (hA : (mkTwoDiagMat d₀ d₁).rows ∣ 2 := by dsimp [mkTwoDiagMat]; norm_num)
    (hB : (mkOneMat c).rows ∣ 2 := by dsimp [mkOneMat]; norm_num) :
    frobOnCommonMultiple (mkTwoDiagMat d₀ d₁) (mkOneMat c) 2 zero_lt_two hA hB =
      (d₀ + d₁) * c := by
  rw [frobOnCommonMultiple_apply]
  simp only [Finset.sum_fin_eq_sum_range]
  simp [mkTwoDiagMat, mkOneMat, Finset.sum_range_succ]
  ring

private theorem frob_two_by_two_diag_self (d₀ d₁ : ℝ)
    (hA : (mkTwoDiagMat d₀ d₁).rows ∣ 2 := by dsimp [mkTwoDiagMat]; norm_num)
    (hB : (mkTwoDiagMat d₀ d₁).rows ∣ 2 := by dsimp [mkTwoDiagMat]; norm_num) :
    frobOnCommonMultiple (mkTwoDiagMat d₀ d₁) (mkTwoDiagMat d₀ d₁) 2 zero_lt_two hA hB =
      d₀ * d₀ + d₁ * d₁ := by
  rw [frobOnCommonMultiple_apply]
  simp only [Finset.sum_fin_eq_sum_range]
  simp [mkTwoDiagMat, Finset.sum_range_succ]

private lemma posMatrix_ext_one {A B : PosMatrix} (hrA : A.rows = 1) (hcA : A.cols = 1)
    (hrB : B.rows = 1) (hcB : B.cols = 1)
    (hv : ∀ (i j : Fin 1),
      A.val ⟨i.1, hrA.symm ▸ i.2⟩ ⟨j.1, hcA.symm ▸ j.2⟩ =
      B.val ⟨i.1, hrB.symm ▸ i.2⟩ ⟨j.1, hcB.symm ▸ j.2⟩) : A = B := by
  refine posMatrix_ext (hrA.trans hrB.symm) (hcA.trans hcB.symm) fun i j ↦ ?_
  exact hv ⟨i.1, hrA ▸ i.2⟩ ⟨j.1, hcA ▸ j.2⟩

private lemma posMatrix_ext_two {A B : PosMatrix} (hrA : A.rows = 2) (hcA : A.cols = 2)
    (hrB : B.rows = 2) (hcB : B.cols = 2)
    (hv : ∀ (i j : Fin 2),
      A.val ⟨i.1, hrA.symm ▸ i.2⟩ ⟨j.1, hcA.symm ▸ j.2⟩ =
      B.val ⟨i.1, hrB.symm ▸ i.2⟩ ⟨j.1, hcB.symm ▸ j.2⟩) : A = B := by
  refine posMatrix_ext (hrA.trans hrB.symm) (hcA.trans hcB.symm) fun i j ↦ ?_
  exact hv ⟨i.1, hrA ▸ i.2⟩ ⟨j.1, hcA ▸ j.2⟩

private lemma ratio_leftSta_val_apply {μ : ℚ} (A B : RatioMatrix μ)
    (i : Fin (A.leftSta B).rows) (j : Fin (A.leftSta B).cols) :
    (A.leftSta B).val i j =
      A.val ⟨i.1 / (Nat.lcm A.rows B.rows / A.rows),
          Nat.div_lt_of_lt_mul
            (by rw [mul_comm, Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)]; exact i.2)⟩
        ⟨j.1 / (Nat.lcm A.rows B.rows / A.rows),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.2)⟩ *
        (if i.1 % (Nat.lcm A.rows B.rows / A.rows) = j.1 % (Nat.lcm A.rows B.rows / A.rows)
          then 1 else 0) +
      B.val ⟨i.1 / (Nat.lcm A.rows B.rows / B.rows),
          Nat.div_lt_of_lt_mul
            (by rw [mul_comm, Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)]; exact i.2)⟩
        ⟨j.1 / (Nat.lcm A.rows B.rows / B.rows),
          Nat.div_lt_of_lt_mul (by
            rw [mul_comm, ← sta_cols_eq A.rows_pos (RatioMatrix.mul_cols_eq_rows_mul A B)]
            exact j.2)⟩ *
        (if i.1 % (Nat.lcm A.rows B.rows / B.rows) = j.1 % (Nat.lcm A.rows B.rows / B.rows)
          then 1 else 0) := by
  rw [RatioMatrix.leftSta_val]
  change leftSta A.rows_pos (RatioMatrix.mul_cols_eq_rows_mul A B) A.val B.val
    ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ = _
  rw [leftSta_apply, kroneckerReindex_apply, kroneckerReindex_apply]
  simp only [Fin.divNat, Fin.modNat, Matrix.one_apply,
    Fin.ext_iff, Fin.val_cast]

/-- Explicit counterexample showing Equation (32) (`paperInner`) is not additive in
`(Σ_1, ∔)`: for `x = ⟨diag(2, 1)⟩`, `y = ⟨diag(0, 1)⟩`, and `z = ⟨[1]⟩`, we have
`x ∔ y = ⟨[2]⟩` (irreducible of size `1 × 1`), so `⟪x ∔ y, z⟫ = 2 ≠ 4 = ⟪x, z⟫ + ⟪y, z⟫`. -/
theorem errata_paperInner_not_additive :
    ∃ (x y z : QuotientSigma 1),
      paperInner (QuotientSigma.sta x y) z ≠ paperInner x z + paperInner y z := by
  let Ax := mkTwoDiagMat 2 1
  let Ay := mkTwoDiagMat 0 1
  let Az := mkOneMat 1
  let A2 := mkOneMat 2
  have hirr_x : IsIrreducible Ax.toPosMatrix :=
    isIrreducible_of_rows_eq_two_diag Ax zero_lt_two one_lt_two zero_lt_two one_lt_two rfl
      (by simp [Ax, mkTwoDiagMat])
  have hirr_y : IsIrreducible Ay.toPosMatrix :=
    isIrreducible_of_rows_eq_two_diag Ay zero_lt_two one_lt_two zero_lt_two one_lt_two rfl
      (by simp [Ay, mkTwoDiagMat])
  have hirr_z : IsIrreducible Az.toPosMatrix := isIrreducible_of_rows_eq_one Az rfl
  have hirr_2 : IsIrreducible A2.toPosMatrix := isIrreducible_of_rows_eq_one A2 rfl
  have hsta : QuotientSigma.sta (QuotientSigma.mk Ax) (QuotientSigma.mk Ay) =
      QuotientSigma.mk A2 := by
    rw [QuotientSigma.sta_mk]
    apply Quotient.sound
    refine ⟨1, 2, zero_lt_one, zero_lt_two, ?_⟩
    rw [PosMatrix.kronOne_one]
    have hr1 : (Ax.leftSta Ay).toPosMatrix.rows = 2 := by
      rw [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSta_rows]
      dsimp [Ax, Ay, mkTwoDiagMat]; decide
    have hc1 : (Ax.leftSta Ay).toPosMatrix.cols = 2 := by
      rw [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSta_cols]
      dsimp [Ax, Ay, mkTwoDiagMat]; decide
    have hr2 : (A2.toPosMatrix.kronOne zero_lt_two).rows = 2 := rfl
    have hc2 : (A2.toPosMatrix.kronOne zero_lt_two).cols = 2 := rfl
    refine posMatrix_ext_two hr1 hc1 hr2 hc2 fun i j ↦ ?_
    change (Ax.leftSta Ay).val
        ⟨i.1, by rw [RatioMatrix.toPosMatrix_rows] at hr1; omega⟩
        ⟨j.1, by rw [RatioMatrix.toPosMatrix_cols] at hc1; omega⟩ =
      (A2.toPosMatrix.kronOne zero_lt_two).val
        ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    rw [ratio_leftSta_val_apply, ratio_kronOne_val_apply]
    fin_cases i <;> fin_cases j <;>
      dsimp [Ax, Ay, A2, mkTwoDiagMat, mkOneMat] <;>
      norm_num
  refine ⟨QuotientSigma.mk Ax, QuotientSigma.mk Ay, QuotientSigma.mk Az, ?_⟩
  rw [hsta, paperInner_mk_of_isIrreducible A2 Az hirr_2 hirr_z,
    paperInner_mk_of_isIrreducible Ax Az hirr_x hirr_z,
    paperInner_mk_of_isIrreducible Ay Az hirr_y hirr_z]
  dsimp [A2, Az, Ax, Ay]
  have hf1 : frobOnCommonMultiple (mkOneMat 2) (mkOneMat 1)
      (Nat.lcm (mkOneMat 2).rows (mkOneMat 1).rows)
      (Nat.lcm_pos (mkOneMat 2).rows_pos (mkOneMat 1).rows_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) = 2 * 1 :=
    (frobOnCommonMultiple_congr rfl rfl
      (by dsimp [mkOneMat]; decide) _ _ _ _ _ _).trans (frob_one_by_one 2 1)
  have hf2 : frobOnCommonMultiple (mkTwoDiagMat 2 1) (mkOneMat 1)
      (Nat.lcm (mkTwoDiagMat 2 1).rows (mkOneMat 1).rows)
      (Nat.lcm_pos (mkTwoDiagMat 2 1).rows_pos (mkOneMat 1).rows_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) = (2 + 1) * 1 :=
    (frobOnCommonMultiple_congr rfl rfl
      (by dsimp [mkTwoDiagMat, mkOneMat]; decide) _ _ _ _ _ _).trans
      (frob_two_by_two_diag_one 2 1 1)
  have hf3 : frobOnCommonMultiple (mkTwoDiagMat 0 1) (mkOneMat 1)
      (Nat.lcm (mkTwoDiagMat 0 1).rows (mkOneMat 1).rows)
      (Nat.lcm_pos (mkTwoDiagMat 0 1).rows_pos (mkOneMat 1).rows_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) = (0 + 1) * 1 :=
    (frobOnCommonMultiple_congr rfl rfl
      (by dsimp [mkTwoDiagMat, mkOneMat]; decide) _ _ _ _ _ _).trans
      (frob_two_by_two_diag_one 0 1 1)
  rw [hf1, hf2, hf3]
  norm_num

private lemma ratio_neg_val_apply {μ : ℚ} (A : RatioMatrix μ)
    (i : Fin A.neg.rows) (j : Fin A.neg.cols) :
    A.neg.val i j = -(A.val ⟨i.1, i.2⟩ ⟨j.1, j.2⟩) := rfl

/-- Explicit counterexample showing Equation (34) (`paperDist`) violates the triangle
inequality on `Σ_1`: for `x = ⟨[1]⟩`, `y = 0 = ⟨[0]⟩`, and `z = ⟨diag(0, -1)⟩`, we have
`d(x, y) = 1`, `d(y, z) = 1`, and `d(x, z) = ‖⟨diag(1, 2)⟩‖ = √5 > 2 = d(x, y) + d(y, z)`. -/
theorem errata_paperDist_not_triangle :
    ∃ (x y z : QuotientSigma 1),
      paperDist x y + paperDist y z < paperDist x z := by
  let A1 := mkOneMat 1
  let A0 := mkOneMat 0
  let Az := mkTwoDiagMat 0 (-1)
  let Axz := mkTwoDiagMat 1 2
  let Ay_pos := mkTwoDiagMat 0 1
  have hirr_1 : IsIrreducible A1.toPosMatrix := isIrreducible_of_rows_eq_one A1 rfl
  have hirr_xz : IsIrreducible Axz.toPosMatrix :=
    isIrreducible_of_rows_eq_two_diag Axz zero_lt_two one_lt_two zero_lt_two one_lt_two rfl
      (by simp [Axz, mkTwoDiagMat])
  have hirr_ypos : IsIrreducible Ay_pos.toPosMatrix :=
    isIrreducible_of_rows_eq_two_diag Ay_pos zero_lt_two one_lt_two zero_lt_two one_lt_two rfl
      (by simp [Ay_pos, mkTwoDiagMat])
  have hsts_xy : QuotientSigma.sts (QuotientSigma.mk A1) (QuotientSigma.mk A0) =
      QuotientSigma.mk A1 := by
    rw [QuotientSigma.sts_mk]
    apply Quotient.sound
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    rw [PosMatrix.kronOne_one, PosMatrix.kronOne_one]
    have hr1 : (A1.leftSts A0).toPosMatrix.rows = 1 := by
      rw [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSts_rows]
      dsimp [A1, A0, mkOneMat]; decide
    have hc1 : (A1.leftSts A0).toPosMatrix.cols = 1 := by
      rw [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSts_cols]
      dsimp [A1, A0, mkOneMat]; decide
    refine posMatrix_ext_one hr1 hc1 rfl rfl fun i j ↦ ?_
    change (A1.leftSta A0.neg).val
        ⟨i.1, by
          rw [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSts_rows] at hr1
          rw [RatioMatrix.leftSta_rows, RatioMatrix.neg_rows]; omega⟩
        ⟨j.1, by
          rw [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSts_cols] at hc1
          rw [RatioMatrix.leftSta_cols, RatioMatrix.neg_rows]; omega⟩ =
      A1.val ⟨i.1, i.2⟩ ⟨j.1, j.2⟩
    rw [ratio_leftSta_val_apply, ratio_neg_val_apply]
    simp only [RatioMatrix.neg_rows]
    fin_cases i; fin_cases j
    dsimp [A1, A0, mkOneMat]
    norm_num
  have hsts_yz : QuotientSigma.sts (QuotientSigma.mk A0) (QuotientSigma.mk Az) =
      QuotientSigma.mk Ay_pos := by
    rw [QuotientSigma.sts_mk]
    apply Quotient.sound
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    rw [PosMatrix.kronOne_one, PosMatrix.kronOne_one]
    have hr1 : (A0.leftSts Az).toPosMatrix.rows = 2 := by
      rw [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSts_rows]
      dsimp [A0, Az, mkOneMat, mkTwoDiagMat]; decide
    have hc1 : (A0.leftSts Az).toPosMatrix.cols = 2 := by
      rw [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSts_cols]
      dsimp [A0, Az, mkOneMat, mkTwoDiagMat]; decide
    refine posMatrix_ext_two hr1 hc1 rfl rfl fun i j ↦ ?_
    change (A0.leftSta Az.neg).val
        ⟨i.1, by
          rw [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSts_rows] at hr1
          rw [RatioMatrix.leftSta_rows, RatioMatrix.neg_rows]; omega⟩
        ⟨j.1, by
          rw [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSts_cols] at hc1
          rw [RatioMatrix.leftSta_cols, RatioMatrix.neg_rows]; omega⟩ =
      Ay_pos.val ⟨i.1, i.2⟩ ⟨j.1, j.2⟩
    rw [ratio_leftSta_val_apply, ratio_neg_val_apply]
    simp only [RatioMatrix.neg_rows]
    fin_cases i <;> fin_cases j <;>
      dsimp [A0, Az, Ay_pos, mkOneMat, mkTwoDiagMat] <;>
      norm_num
  have hsts_xz : QuotientSigma.sts (QuotientSigma.mk A1) (QuotientSigma.mk Az) =
      QuotientSigma.mk Axz := by
    rw [QuotientSigma.sts_mk]
    apply Quotient.sound
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    rw [PosMatrix.kronOne_one, PosMatrix.kronOne_one]
    have hr1 : (A1.leftSts Az).toPosMatrix.rows = 2 := by
      rw [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSts_rows]
      dsimp [A1, Az, mkOneMat, mkTwoDiagMat]; decide
    have hc1 : (A1.leftSts Az).toPosMatrix.cols = 2 := by
      rw [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSts_cols]
      dsimp [A1, Az, mkOneMat, mkTwoDiagMat]; decide
    refine posMatrix_ext_two hr1 hc1 rfl rfl fun i j ↦ ?_
    change (A1.leftSta Az.neg).val
        ⟨i.1, by
          rw [RatioMatrix.toPosMatrix_rows, RatioMatrix.leftSts_rows] at hr1
          rw [RatioMatrix.leftSta_rows, RatioMatrix.neg_rows]; omega⟩
        ⟨j.1, by
          rw [RatioMatrix.toPosMatrix_cols, RatioMatrix.leftSts_cols] at hc1
          rw [RatioMatrix.leftSta_cols, RatioMatrix.neg_rows]; omega⟩ =
      Axz.val ⟨i.1, i.2⟩ ⟨j.1, j.2⟩
    rw [ratio_leftSta_val_apply, ratio_neg_val_apply]
    simp only [RatioMatrix.neg_rows]
    fin_cases i <;> fin_cases j <;>
      dsimp [A1, Az, Axz, mkOneMat, mkTwoDiagMat] <;>
      norm_num
  refine ⟨QuotientSigma.mk A1, QuotientSigma.mk A0, QuotientSigma.mk Az, ?_⟩
  rw [paperDist, paperDist, paperDist, hsts_xy, hsts_yz, hsts_xz]
  dsimp [paperNorm]
  rw [paperInner_mk_of_isIrreducible A1 A1 hirr_1 hirr_1,
    paperInner_mk_of_isIrreducible Ay_pos Ay_pos hirr_ypos hirr_ypos,
    paperInner_mk_of_isIrreducible Axz Axz hirr_xz hirr_xz]
  dsimp [A1, Ay_pos, Axz]
  have hf1 : frobOnCommonMultiple (mkOneMat 1) (mkOneMat 1)
      (Nat.lcm (mkOneMat 1).rows (mkOneMat 1).rows)
      (Nat.lcm_pos (mkOneMat 1).rows_pos (mkOneMat 1).rows_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) = 1 * 1 :=
    (frobOnCommonMultiple_congr rfl rfl
      (by dsimp [mkOneMat]; decide) _ _ _ _ _ _).trans (frob_one_by_one 1 1)
  have hf2 : frobOnCommonMultiple (mkTwoDiagMat 0 1) (mkTwoDiagMat 0 1)
      (Nat.lcm (mkTwoDiagMat 0 1).rows (mkTwoDiagMat 0 1).rows)
      (Nat.lcm_pos (mkTwoDiagMat 0 1).rows_pos (mkTwoDiagMat 0 1).rows_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) = 0 * 0 + 1 * 1 :=
    (frobOnCommonMultiple_congr rfl rfl
      (by dsimp [mkTwoDiagMat]; decide) _ _ _ _ _ _).trans
      (frob_two_by_two_diag_self 0 1)
  have hf3 : frobOnCommonMultiple (mkTwoDiagMat 1 2) (mkTwoDiagMat 1 2)
      (Nat.lcm (mkTwoDiagMat 1 2).rows (mkTwoDiagMat 1 2).rows)
      (Nat.lcm_pos (mkTwoDiagMat 1 2).rows_pos (mkTwoDiagMat 1 2).rows_pos)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) = 1 * 1 + 2 * 2 :=
    (frobOnCommonMultiple_congr rfl rfl
      (by dsimp [mkTwoDiagMat]; decide) _ _ _ _ _ _).trans
      (frob_two_by_two_diag_self 1 2)
  rw [hf1, hf2, hf3]
  norm_num
  have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end PaperUnnormalizedInnerProduct

section RowNormalizedInnerProduct

/-- Row-normalized Frobenius inner product on representatives `A, B : RatioMatrix μ`:
`⟪A ⊗ I_{t/A.rows}, B ⊗ I_{t/B.rows}⟫ / t` with `t = lcm(A.rows, B.rows)`. -/
noncomputable def ratioNormInner {μ : ℚ} (A B : RatioMatrix μ) : ℝ :=
  frobOnCommonMultiple A B (Nat.lcm A.rows B.rows) (Nat.lcm_pos A.rows_pos B.rows_pos)
    (Nat.dvd_lcm_left A.rows B.rows) (Nat.dvd_lcm_right A.rows B.rows) /
    (Nat.lcm A.rows B.rows : ℝ)

theorem ratioNormInner_eq_div {μ : ℚ} (A B : RatioMatrix μ) {T : ℕ} (hT : 0 < T)
    (hA : A.rows ∣ T) (hB : B.rows ∣ T) :
    ratioNormInner A B = frobOnCommonMultiple A B T hT hA hB / (T : ℝ) :=
  frobOnCommonMultiple_div_eq A B (Nat.lcm_pos A.rows_pos B.rows_pos) hT
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) hA hB

theorem ratioNormInner_kronOne_left {μ : ℚ} (A B : RatioMatrix μ) {s : ℕ} (hs : 0 < s) :
    ratioNormInner (A.kronOne hs) B = ratioNormInner A B := by
  let T := Nat.lcm (A.kronOne hs).rows B.rows
  have hT : 0 < T := Nat.lcm_pos (A.kronOne hs).rows_pos B.rows_pos
  have hAs : (A.kronOne hs).rows ∣ T := Nat.dvd_lcm_left _ _
  have hB : B.rows ∣ T := Nat.dvd_lcm_right _ _
  have hA : A.rows ∣ T := dvd_trans (dvd_mul_right A.rows s) hAs
  rw [ratioNormInner_eq_div (A.kronOne hs) B hT hAs hB,
    ratioNormInner_eq_div A B hT hA hB,
    frobOnCommonMultiple_kronOne_left A B hs hT hAs hB]

theorem ratioNormInner_comm {μ : ℚ} (A B : RatioMatrix μ) :
    ratioNormInner A B = ratioNormInner B A := by
  let T := Nat.lcm A.rows B.rows
  have hT : 0 < T := Nat.lcm_pos A.rows_pos B.rows_pos
  rw [ratioNormInner_eq_div A B hT (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _),
    ratioNormInner_eq_div B A hT (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _),
    frobOnCommonMultiple_comm]

theorem ratioNormInner_kronOne_right {μ : ℚ} (A B : RatioMatrix μ) {s : ℕ} (hs : 0 < s) :
    ratioNormInner A (B.kronOne hs) = ratioNormInner A B := by
  rw [ratioNormInner_comm, ratioNormInner_kronOne_left, ratioNormInner_comm]

/-- `ratioNormInner` is invariant under `LeftIdEquiv` on both arguments. -/
theorem ratioNormInner_eq_of_leftIdEquiv {μ : ℚ} {A A' B B' : RatioMatrix μ}
    (hA : LeftIdEquiv A.toPosMatrix A'.toPosMatrix)
    (hB : LeftIdEquiv B.toPosMatrix B'.toPosMatrix) :
    ratioNormInner A B = ratioNormInner A' B' := by
  rcases hA with ⟨s₁, t₁, hs₁, ht₁, hAt⟩
  rcases hB with ⟨s₂, t₂, hs₂, ht₂, hBt⟩
  have hA_eq : A.kronOne hs₁ = A'.kronOne ht₁ := RatioMatrix.toPosMatrix_injective hAt
  have hB_eq : B.kronOne hs₂ = B'.kronOne ht₂ := RatioMatrix.toPosMatrix_injective hBt
  calc
    ratioNormInner A B = ratioNormInner (A.kronOne hs₁) (B.kronOne hs₂) := by
      rw [ratioNormInner_kronOne_left, ratioNormInner_kronOne_right]
    _ = ratioNormInner (A'.kronOne ht₁) (B'.kronOne ht₂) := by rw [hA_eq, hB_eq]
    _ = ratioNormInner A' B' := by
      rw [ratioNormInner_kronOne_left, ratioNormInner_kronOne_right]

/-- Repaired row-normalized inner product on `Σ_μ`:
`⟪𝒜, ℬ⟫_norm := (1 / t) * ⟪A ⊗ I_{t/A.rows}, B ⊗ I_{t/B.rows}⟫`.
Unlike Equation (32), this inner product is independent of the choice of
representatives and makes `(Σ_μ, ∔)` a genuine real `InnerProductSpace`. -/
noncomputable def normInner {μ : ℚ} (x y : QuotientSigma μ) : ℝ :=
  Quotient.lift₂ ratioNormInner
    (fun _ _ _ _ h₁ h₂ ↦ ratioNormInner_eq_of_leftIdEquiv h₁ h₂) x y

@[simp]
theorem normInner_mk {μ : ℚ} (A B : RatioMatrix μ) :
    normInner (QuotientSigma.mk A) (QuotientSigma.mk B) = ratioNormInner A B :=
  rfl

theorem normInner_comm {μ : ℚ} (x y : QuotientSigma μ) :
    normInner y x = normInner x y := by
  refine Quotient.inductionOn₂ x y fun A B ↦ ?_
  exact ratioNormInner_comm B A

theorem normInner_self_nonneg {μ : ℚ} (x : QuotientSigma μ) :
    0 ≤ normInner x x := by
  refine Quotient.inductionOn x fun A ↦ ?_
  change 0 ≤ normInner (QuotientSigma.mk A) (QuotientSigma.mk A)
  rw [normInner_mk, ratioNormInner_eq_div A A A.rows_pos (dvd_refl _) (dvd_refl _)]
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  dsimp [frobOnCommonMultiple]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_self_nonneg _

theorem normInner_self_eq_zero {μ : ℚ} (hμ : 0 < μ) (x : QuotientSigma μ) :
    normInner x x = 0 → x = QuotientSigma.zeroOfPos hμ := by
  refine Quotient.inductionOn x fun A hzero ↦ ?_
  change normInner (QuotientSigma.mk A) (QuotientSigma.mk A) = 0 at hzero
  rw [normInner_mk, ratioNormInner_eq_div A A A.rows_pos (dvd_refl _) (dvd_refl _)] at hzero
  have hT_ne : (A.rows : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.rows_pos)
  have hsum0 : frobOnCommonMultiple A A A.rows A.rows_pos (dvd_refl _) (dvd_refl _) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right hT_ne
  dsimp [frobOnCommonMultiple] at hsum0
  change ∑ i : Fin A.rows, ∑ j : Fin (A.cols * (A.rows / A.rows)),
    kroneckerReindex A.val (1 : Matrix (Fin (A.rows / A.rows)) (Fin (A.rows / A.rows)) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (dvd_refl A.rows)).symm i) j *
    kroneckerReindex A.val (1 : Matrix (Fin (A.rows / A.rows)) (Fin (A.rows / A.rows)) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (dvd_refl A.rows)).symm i) j = 0 at hsum0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)]
    at hsum0
  have hAval : A.val = 0 := by
    ext i j
    have hi := hsum0 i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ mul_self_nonneg _)] at hi
    have hj := mul_self_eq_zero.mp
      (hi (Fin.cast (by rw [Nat.div_self A.rows_pos, mul_one]) j) (Finset.mem_univ _))
    simp only [kroneckerReindex_apply, Nat.div_self A.rows_pos,
      Fin.divNat, Fin.modNat, Fin.val_cast, Nat.div_one, Nat.mod_one, Matrix.one_apply,
      ↓reduceIte, mul_one] at hj
    exact hj
  exact Quotient.sound (QuotientSigma.zeroMatrix_leftIdEquiv A _ hAval rfl)

private theorem mod_mul_iff (x y q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    (x / r % q = y / r % q ∧ x % r = y % r) ↔ x % (q * r) = y % (q * r) := by
  have hx1 := (Nat.div_add_mod x r).symm
  have hy1 := (Nat.div_add_mod y r).symm
  have hx2 := (Nat.div_add_mod (x / r) q).symm
  have hy2 := (Nat.div_add_mod (y / r) q).symm
  have hltx : x / r % q * r + x % r < q * r := by
    have hlt1 : (x / r % q + 1) * r ≤ q * r := Nat.mul_le_mul_right _ (Nat.mod_lt _ hq)
    have hlt2 : x % r < r := Nat.mod_lt _ hr
    rw [Nat.add_mul, one_mul] at hlt1
    omega
  have hlty : y / r % q * r + y % r < q * r := by
    have hlt1 : (y / r % q + 1) * r ≤ q * r := Nat.mul_le_mul_right _ (Nat.mod_lt _ hq)
    have hlt2 : y % r < r := Nat.mod_lt _ hr
    rw [Nat.add_mul, one_mul] at hlt1
    omega
  have hxd : x = (q * r) * (x / r / q) + (x / r % q * r + x % r) := by nlinarith
  have hyd : y = (q * r) * (y / r / q) + (y / r % q * r + y % r) := by nlinarith
  have hmodx : x % (q * r) = x / r % q * r + x % r := by
    calc
      x % (q * r) = ((q * r) * (x / r / q) + (x / r % q * r + x % r)) % (q * r) :=
        congr_arg (· % (q * r)) hxd
      _ = x / r % q * r + x % r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltx]
  have hmody : y % (q * r) = y / r % q * r + y % r := by
    calc
      y % (q * r) = ((q * r) * (y / r / q) + (y / r % q * r + y % r)) % (q * r) :=
        congr_arg (· % (q * r)) hyd
      _ = y / r % q * r + y % r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlty]
  rw [hmodx, hmody]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]
  · intro h
    have hr1 : x % r < r := Nat.mod_lt _ hr
    have hr2 : y % r < r := Nat.mod_lt _ hr
    have hmodr : x % r = y % r := by
      have h1 := congr_arg (· % r) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] using h1
    refine ⟨?_, hmodr⟩
    have hmul_eq : (x / r % q) * r = (y / r % q) * r := by omega
    exact Nat.eq_of_mul_eq_mul_right hr hmul_eq

theorem normInner_add_left {μ : ℚ} (x y z : QuotientSigma μ) :
    normInner (QuotientSigma.sta x y) z = normInner x z + normInner y z := by
  refine Quotient.inductionOn₃ x y z fun A B C ↦ ?_
  change normInner (QuotientSigma.sta (QuotientSigma.mk A) (QuotientSigma.mk B))
      (QuotientSigma.mk C) =
    normInner (QuotientSigma.mk A) (QuotientSigma.mk C) +
      normInner (QuotientSigma.mk B) (QuotientSigma.mk C)
  rw [QuotientSigma.sta_mk, normInner_mk, normInner_mk, normInner_mk]
  obtain ⟨T, hT, hAB, hA, hB, hC⟩ :
      ∃ T : ℕ, 0 < T ∧ (A.leftSta B).rows ∣ T ∧ A.rows ∣ T ∧ B.rows ∣ T ∧ C.rows ∣ T := by
    refine ⟨Nat.lcm (Nat.lcm A.rows B.rows) C.rows,
      Nat.lcm_pos (Nat.lcm_pos A.rows_pos B.rows_pos) C.rows_pos,
      Nat.dvd_lcm_left _ _, ?_, ?_, Nat.dvd_lcm_right _ _⟩
    · exact dvd_trans (Nat.dvd_lcm_left A.rows B.rows) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (Nat.dvd_lcm_right A.rows B.rows) (Nat.dvd_lcm_left _ _)
  obtain ⟨R, hR, hR_eq, hRA_dvd, hRB_dvd⟩ :
      ∃ R : ℕ, 0 < R ∧ (A.leftSta B).rows = R ∧ A.rows ∣ R ∧ B.rows ∣ R :=
    ⟨Nat.lcm A.rows B.rows, Nat.lcm_pos A.rows_pos B.rows_pos, rfl,
      Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  rw [ratioNormInner_eq_div (A.leftSta B) C hT hAB hC,
    ratioNormInner_eq_div A C hT hA hC,
    ratioNormInner_eq_div B C hT hB hC,
    ← add_div]
  congr 1
  dsimp [frobOnCommonMultiple]
  have hcAB : (A.leftSta B).cols * (T / (A.leftSta B).rows) = A.cols * (T / A.rows) := by
    have h1 := common_multiple_cols_eq (A.leftSta B) C hAB hC
    have h2 := common_multiple_cols_eq A C hA hC
    exact h1.trans h2.symm
  have hcB : B.cols * (T / B.rows) = A.cols * (T / A.rows) :=
    (common_multiple_cols_eq A B hA hB).symm
  have hcAC : A.cols * (T / A.rows) = C.cols * (T / C.rows) := common_multiple_cols_eq A C hA hC
  have hcBC : B.cols * (T / B.rows) = C.cols * (T / C.rows) := common_multiple_cols_eq B C hB hC
  have hcABC : (A.leftSta B).cols * (T / (A.leftSta B).rows) = C.cols * (T / C.rows) :=
    common_multiple_cols_eq (A.leftSta B) C hAB hC
  have hsA' : 0 < T / A.rows := Nat.div_pos (Nat.le_of_dvd hT hA) A.rows_pos
  have hsB' : 0 < T / B.rows := Nat.div_pos (Nat.le_of_dvd hT hB) B.rows_pos
  have hsC' : 0 < T / C.rows := Nat.div_pos (Nat.le_of_dvd hT hC) C.rows_pos
  have hsAB' : 0 < T / (A.leftSta B).rows :=
    Nat.div_pos (Nat.le_of_dvd hT hAB) (A.leftSta B).rows_pos
  have hrA' : A.rows * (T / A.rows) = T := Nat.mul_div_cancel' hA
  have hrB' : B.rows * (T / B.rows) = T := Nat.mul_div_cancel' hB
  have hrC' : C.rows * (T / C.rows) = T := Nat.mul_div_cancel' hC
  have hrAB' : (A.leftSta B).rows * (T / (A.leftSta B).rows) = T := Nat.mul_div_cancel' hAB
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsumB :
      ∑ j : Fin (B.cols * (T / B.rows)),
        (B.toPosMatrix.kronOne hsB').val (Fin.cast hrB'.symm i) j *
          (C.toPosMatrix.kronOne hsC').val (Fin.cast hrC'.symm i) (Fin.cast hcBC j) =
      ∑ j : Fin (A.cols * (T / A.rows)),
        (B.toPosMatrix.kronOne hsB').val (Fin.cast hrB'.symm i) (Fin.cast hcB.symm j) *
          (C.toPosMatrix.kronOne hsC').val (Fin.cast hrC'.symm i) (Fin.cast hcAC j) := by
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hcB j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.cast_injective hcB h)
      (fun b _ ↦ ⟨Fin.cast hcB.symm b, Finset.mem_univ _, by simp⟩) fun j _ ↦ ?_
    congr 1
  have hsumAB :
      ∑ j : Fin ((A.leftSta B).cols * (T / (A.leftSta B).rows)),
        ((A.leftSta B).toPosMatrix.kronOne hsAB').val (Fin.cast hrAB'.symm i) j *
          (C.toPosMatrix.kronOne hsC').val (Fin.cast hrC'.symm i) (Fin.cast hcABC j) =
      ∑ j : Fin (A.cols * (T / A.rows)),
        ((A.leftSta B).toPosMatrix.kronOne hsAB').val (Fin.cast hrAB'.symm i)
          (Fin.cast hcAB.symm j) *
          (C.toPosMatrix.kronOne hsC').val (Fin.cast hrC'.symm i) (Fin.cast hcAC j) := by
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hcAB j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.cast_injective hcAB h)
      (fun b _ ↦ ⟨Fin.cast hcAB.symm b, Finset.mem_univ _, by simp⟩) fun j _ ↦ ?_
    congr 1
  rw [hsumAB, hsumB, ← Finset.sum_add_distrib]
  have hR_dvd_T : R ∣ T := hR_eq ▸ hAB
  have hR_mul : R * (T / R) = T := Nat.mul_div_cancel' hR_dvd_T
  have hRA : A.rows * (R / A.rows) = R := Nat.mul_div_cancel' hRA_dvd
  have hRB : B.rows * (R / B.rows) = R := Nat.mul_div_cancel' hRB_dvd
  set sR := T / R
  set sA := T / A.rows
  set sB := T / B.rows
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_mul]
  congr 1
  have hkronAB : ((A.leftSta B).toPosMatrix.kronOne hsAB').val
      (Fin.cast hrAB'.symm i) (Fin.cast hcAB.symm j) =
      kroneckerReindex (A.leftSta B).val
        (1 : Matrix (Fin (T / (A.leftSta B).rows)) (Fin (T / (A.leftSta B).rows)) ℝ)
        (Fin.cast hrAB'.symm i) (Fin.cast hcAB.symm j) := rfl
  have hkronB : (B.toPosMatrix.kronOne hsB').val
      (Fin.cast hrB'.symm i) (Fin.cast hcB.symm j) =
      kroneckerReindex B.val (1 : Matrix (Fin (T / B.rows)) (Fin (T / B.rows)) ℝ)
        (Fin.cast hrB'.symm i) (Fin.cast hcB.symm j) := rfl
  have hkronA : (A.toPosMatrix.kronOne hsA').val (Fin.cast hrA'.symm i) j =
      kroneckerReindex A.val (1 : Matrix (Fin (T / A.rows)) (Fin (T / A.rows)) ℝ)
        (Fin.cast hrA'.symm i) j := rfl
  rw [hkronAB, hkronB, hkronA,
    kroneckerReindex_apply, kroneckerReindex_apply, kroneckerReindex_apply]
  have hleftSta_val : ∀ (p : Fin (A.leftSta B).rows) (q : Fin (A.leftSta B).cols),
      (A.leftSta B).val p q =
        kroneckerReindex A.val (1 : Matrix (Fin (R / A.rows)) (Fin (R / A.rows)) ℝ)
          (Fin.cast hRA.symm (Fin.cast hR_eq p))
          (Fin.cast (by
            have h1 : (A.leftSta B).cols = A.cols * (R / A.rows) := by
              change A.cols * (Nat.lcm A.rows B.rows / A.rows) = A.cols * (R / A.rows)
              rw [show Nat.lcm A.rows B.rows = R from hR_eq]
            exact h1) q) +
        kroneckerReindex B.val (1 : Matrix (Fin (R / B.rows)) (Fin (R / B.rows)) ℝ)
          (Fin.cast hRB.symm (Fin.cast hR_eq p))
          (Fin.cast (by
            have h1 : (A.leftSta B).cols = B.cols * (R / B.rows) := by
              change A.cols * (Nat.lcm A.rows B.rows / A.rows) = B.cols * (R / B.rows)
              rw [show Nat.lcm A.rows B.rows = R from hR_eq]
              exact common_multiple_cols_eq A B hRA_dvd hRB_dvd
            exact h1) q) := by
    intro p q
    have hR_lcm : Nat.lcm A.rows B.rows = R := hR_eq
    rw [ratio_leftSta_val_apply]
    simp only [kroneckerReindex_apply, Fin.divNat, Fin.modNat, Matrix.one_apply,
      Fin.ext_iff, Fin.val_cast, hR_lcm]
  rw [hleftSta_val]
  have hcast_val : ∀ {n m : ℕ} (h : n = m) (x : Fin n), (Fin.cast h x).1 = x.1 := fun _ _ ↦ rfl
  simp only [kroneckerReindex_apply, Fin.divNat, Fin.modNat, Matrix.one_apply,
    Fin.ext_iff, hcast_val]
  have hsA : (R / A.rows) * sR = sA := by
    apply Nat.eq_of_mul_eq_mul_left A.rows_pos
    calc
      A.rows * ((R / A.rows) * sR) = (A.rows * (R / A.rows)) * sR := by ring
      _ = R * sR := by rw [hRA]
      _ = T := hR_mul
      _ = A.rows * sA := hrA'.symm
  have hsB : (R / B.rows) * sR = sB := by
    apply Nat.eq_of_mul_eq_mul_left B.rows_pos
    calc
      B.rows * ((R / B.rows) * sR) = (B.rows * (R / B.rows)) * sR := by ring
      _ = R * sR := by rw [hRB]
      _ = T := hR_mul
      _ = B.rows * sB := hrB'.symm
  have hiA : i.1 / sR / (R / A.rows) = i.1 / sA := by
    rw [Nat.div_div_eq_div_mul, mul_comm sR, hsA]
  have hjA : j.1 / sR / (R / A.rows) = j.1 / sA := by
    rw [Nat.div_div_eq_div_mul, mul_comm sR, hsA]
  have hiB : i.1 / sR / (R / B.rows) = i.1 / sB := by
    rw [Nat.div_div_eq_div_mul, mul_comm sR, hsB]
  have hjB : j.1 / sR / (R / B.rows) = j.1 / sB := by
    rw [Nat.div_div_eq_div_mul, mul_comm sR, hsB]
  have hmodA : (i.1 / sR % (R / A.rows) = j.1 / sR % (R / A.rows) ∧
      i.1 % sR = j.1 % sR) ↔ i.1 % sA = j.1 % sA := by
    rw [← hsA]
    exact mod_mul_iff i.1 j.1 (R / A.rows) sR
      (Nat.div_pos (Nat.le_of_dvd hR hRA_dvd) A.rows_pos)
      (Nat.div_pos (Nat.le_of_dvd hT hR_dvd_T) hR)
  have hmodB : (i.1 / sR % (R / B.rows) = j.1 / sR % (R / B.rows) ∧
      i.1 % sR = j.1 % sR) ↔ i.1 % sB = j.1 % sB := by
    rw [← hsB]
    exact mod_mul_iff i.1 j.1 (R / B.rows) sR
      (Nat.div_pos (Nat.le_of_dvd hR hRB_dvd) B.rows_pos)
      (Nat.div_pos (Nat.le_of_dvd hT hR_dvd_T) hR)
  have hiA_lt : i.1 / sA < A.rows := Nat.div_lt_of_lt_mul (by rw [mul_comm, hrA']; exact i.2)
  have hjA_lt : j.1 / sA < A.cols :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm A.cols (T / A.rows) ▸ j.2)
  have hiB_lt : i.1 / sB < B.rows := Nat.div_lt_of_lt_mul (by rw [mul_comm, hrB']; exact i.2)
  have hjB_lt : j.1 / sB < B.cols :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm B.cols sB ▸ (j.2.trans_eq hcB.symm))
  have hiA_lt' : i.1 / sR / (R / A.rows) < A.rows := by rw [hiA]; exact hiA_lt
  have hjA_lt' : j.1 / sR / (R / A.rows) < A.cols := by rw [hjA]; exact hjA_lt
  have hiB_lt' : i.1 / sR / (R / B.rows) < B.rows := by rw [hiB]; exact hiB_lt
  have hjB_lt' : j.1 / sR / (R / B.rows) < B.cols := by rw [hjB]; exact hjB_lt
  have hA_term : (A.val ⟨i.1 / sR / (R / A.rows), hiA_lt'⟩ ⟨j.1 / sR / (R / A.rows), hjA_lt'⟩ *
        (if i.1 / sR % (R / A.rows) = j.1 / sR % (R / A.rows) then (1 : ℝ) else 0)) *
      (if i.1 % sR = j.1 % sR then 1 else 0) =
      A.val ⟨i.1 / sA, hiA_lt⟩ ⟨j.1 / sA, hjA_lt⟩ *
        (if i.1 % sA = j.1 % sA then 1 else 0) := by
    have hAv : A.val ⟨i.1 / sR / (R / A.rows), hiA_lt'⟩ ⟨j.1 / sR / (R / A.rows), hjA_lt'⟩ =
        A.val ⟨i.1 / sA, hiA_lt⟩ ⟨j.1 / sA, hjA_lt⟩ := by
      congr 1 <;> ext <;> [exact hiA; exact hjA]
    rw [hAv]
    by_cases h1 : i.1 / sR % (R / A.rows) = j.1 / sR % (R / A.rows) <;>
      by_cases h2 : i.1 % sR = j.1 % sR
    · have h3 : i.1 % sA = j.1 % sA := hmodA.mp ⟨h1, h2⟩
      simp [h1, h2, h3]
    · have h3 : ¬ i.1 % sA = j.1 % sA := fun h ↦ h2 (hmodA.mpr h).2
      simp [h1, h2, h3]
    · have h3 : ¬ i.1 % sA = j.1 % sA := fun h ↦ h1 (hmodA.mpr h).1
      simp [h1, h2, h3]
    · have h3 : ¬ i.1 % sA = j.1 % sA := fun h ↦ h1 (hmodA.mpr h).1
      simp [h1, h2, h3]
  have hB_term : (B.val ⟨i.1 / sR / (R / B.rows), hiB_lt'⟩ ⟨j.1 / sR / (R / B.rows), hjB_lt'⟩ *
        (if i.1 / sR % (R / B.rows) = j.1 / sR % (R / B.rows) then (1 : ℝ) else 0)) *
      (if i.1 % sR = j.1 % sR then 1 else 0) =
      B.val ⟨i.1 / sB, hiB_lt⟩ ⟨j.1 / sB, hjB_lt⟩ *
        (if i.1 % sB = j.1 % sB then 1 else 0) := by
    have hBv : B.val ⟨i.1 / sR / (R / B.rows), hiB_lt'⟩ ⟨j.1 / sR / (R / B.rows), hjB_lt'⟩ =
        B.val ⟨i.1 / sB, hiB_lt⟩ ⟨j.1 / sB, hjB_lt⟩ := by
      congr 1 <;> ext <;> [exact hiB; exact hjB]
    rw [hBv]
    by_cases h1 : i.1 / sR % (R / B.rows) = j.1 / sR % (R / B.rows) <;>
      by_cases h2 : i.1 % sR = j.1 % sR
    · have h3 : i.1 % sB = j.1 % sB := hmodB.mp ⟨h1, h2⟩
      simp [h1, h2, h3]
    · have h3 : ¬ i.1 % sB = j.1 % sB := fun h ↦ h2 (hmodB.mpr h).2
      simp [h1, h2, h3]
    · have h3 : ¬ i.1 % sB = j.1 % sB := fun h ↦ h1 (hmodB.mpr h).1
      simp [h1, h2, h3]
    · have h3 : ¬ i.1 % sB = j.1 % sB := fun h ↦ h1 (hmodB.mpr h).1
      simp [h1, h2, h3]
  have hT_div : T / (A.leftSta B).rows = sR := congr_arg (T / ·) hR_eq
  rw [add_mul]
  simp only [hT_div]
  rw [hA_term, hB_term]

theorem normInner_smul_left {μ : ℚ} (r : ℝ) (x y : QuotientSigma μ) :
    normInner (QuotientSigma.smul r x) y = r * normInner x y := by
  refine Quotient.inductionOn₂ x y fun A B ↦ ?_
  change normInner (QuotientSigma.smul r (QuotientSigma.mk A)) (QuotientSigma.mk B) =
    r * normInner (QuotientSigma.mk A) (QuotientSigma.mk B)
  rw [QuotientSigma.smul_mk, normInner_mk, normInner_mk]
  have hT : 0 < Nat.lcm A.rows B.rows := Nat.lcm_pos A.rows_pos B.rows_pos
  have hdvd1 : (RatioMatrix.smul r A).rows ∣ Nat.lcm A.rows B.rows :=
    Nat.dvd_lcm_left A.rows B.rows
  have hdvd2 : B.rows ∣ Nat.lcm A.rows B.rows := Nat.dvd_lcm_right A.rows B.rows
  rw [ratioNormInner_eq_div (RatioMatrix.smul r A) B hT hdvd1 hdvd2,
    ratioNormInner_eq_div A B hT (Nat.dvd_lcm_left A.rows B.rows) (Nat.dvd_lcm_right A.rows B.rows),
    ← mul_div_assoc]
  congr 1
  have hkron_smul_eq : ∀ (i : Fin (Nat.lcm A.rows B.rows))
      (j : Fin (A.cols * (Nat.lcm A.rows B.rows / A.rows))),
      kroneckerReindex (r • A.val) (1 : Matrix (Fin (Nat.lcm A.rows B.rows / A.rows))
        (Fin (Nat.lcm A.rows B.rows / A.rows)) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left A.rows B.rows)).symm i) j =
      r * kroneckerReindex A.val (1 : Matrix (Fin (Nat.lcm A.rows B.rows / A.rows))
        (Fin (Nat.lcm A.rows B.rows / A.rows)) ℝ)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left A.rows B.rows)).symm i) j := by
    intro i j
    simp only [kroneckerReindex_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  dsimp [frobOnCommonMultiple]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlhs_entry : ((RatioMatrix.smul r A).toPosMatrix.kronOne
      (Nat.div_pos (Nat.le_of_dvd hT hdvd1) (RatioMatrix.smul r A).rows_pos)).val
      (Fin.cast (Nat.mul_div_cancel' hdvd1).symm i) j *
    (B.toPosMatrix.kronOne
      (Nat.div_pos (Nat.le_of_dvd hT hdvd2) B.rows_pos)).val
      (Fin.cast (Nat.mul_div_cancel' hdvd2).symm i)
      (Fin.cast (common_multiple_cols_eq (RatioMatrix.smul r A) B hdvd1 hdvd2) j) =
    (kroneckerReindex (r • A.val) (1 : Matrix (Fin (Nat.lcm A.rows B.rows / A.rows))
      (Fin (Nat.lcm A.rows B.rows / A.rows)) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left A.rows B.rows)).symm i) j) *
    (kroneckerReindex B.val (1 : Matrix (Fin (Nat.lcm A.rows B.rows / B.rows))
      (Fin (Nat.lcm A.rows B.rows / B.rows)) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right A.rows B.rows)).symm i)
      (Fin.cast (common_multiple_cols_eq A B
        (Nat.dvd_lcm_left A.rows B.rows) (Nat.dvd_lcm_right A.rows B.rows)) j)) := rfl
  have hrhs_entry : (A.toPosMatrix.kronOne
      (Nat.div_pos (Nat.le_of_dvd hT (Nat.dvd_lcm_left A.rows B.rows)) A.rows_pos)).val
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left A.rows B.rows)).symm i) j *
    (B.toPosMatrix.kronOne
      (Nat.div_pos (Nat.le_of_dvd hT (Nat.dvd_lcm_right A.rows B.rows)) B.rows_pos)).val
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right A.rows B.rows)).symm i)
      (Fin.cast (common_multiple_cols_eq A B
        (Nat.dvd_lcm_left A.rows B.rows) (Nat.dvd_lcm_right A.rows B.rows)) j) =
    (kroneckerReindex A.val (1 : Matrix (Fin (Nat.lcm A.rows B.rows / A.rows))
      (Fin (Nat.lcm A.rows B.rows / A.rows)) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left A.rows B.rows)).symm i) j) *
    (kroneckerReindex B.val (1 : Matrix (Fin (Nat.lcm A.rows B.rows / B.rows))
      (Fin (Nat.lcm A.rows B.rows / B.rows)) ℝ)
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right A.rows B.rows)).symm i)
      (Fin.cast (common_multiple_cols_eq A B
        (Nat.dvd_lcm_left A.rows B.rows) (Nat.dvd_lcm_right A.rows B.rows)) j)) := rfl
  rw [hlhs_entry, hrhs_entry, hkron_smul_eq i j]
  ring

section InnerProductInstance

/-- Local additive group instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instAddCommGroupQuotientSigmaInner {μ : ℚ} [Fact (0 < μ)] :
    AddCommGroup (QuotientSigma μ) :=
  QuotientSigma.addCommGroupOfPos Fact.out

/-- Local `ℝ`-module instance on `QuotientSigma μ` for `[Fact (0 < μ)]`. -/
noncomputable local instance instModuleRealQuotientSigmaInner {μ : ℚ} [Fact (0 < μ)] :
    Module ℝ (QuotientSigma μ) :=
  QuotientSigma.moduleOfPos Fact.out

/-- Core inner product data for `(Σ_μ, ∔)` (`0 < μ`) under `normInner`. -/
@[instance_reducible]
noncomputable def QuotientSigma.innerProductSpaceCore {μ : ℚ} [Fact (0 < μ)] :
    InnerProductSpace.Core ℝ (QuotientSigma μ) where
  inner x y := normInner x y
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact normInner_comm x y
  re_inner_nonneg x := normInner_self_nonneg x
  add_left x y z := normInner_add_left x y z
  smul_left x y r := by
    simp only [starRingEnd_apply, star_trivial]
    exact normInner_smul_left r x y
  definite x hx := normInner_self_eq_zero Fact.out x hx

/-- `NormedAddCommGroup` on `QuotientSigma μ` induced by the repaired row-normalized inner
product `normInner`. -/
@[instance_reducible]
noncomputable def QuotientSigma.normedAddCommGroupOfPos {μ : ℚ} [Fact (0 < μ)] :
    NormedAddCommGroup (QuotientSigma μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := QuotientSigma.innerProductSpaceCore)

/-- `InnerProductSpace ℝ` on `(Σ_μ, ∔)` induced by the repaired row-normalized inner product
`normInner`. -/
@[instance_reducible]
noncomputable def QuotientSigma.innerProductSpaceOfPos {μ : ℚ} [Fact (0 < μ)] :
    @InnerProductSpace ℝ (QuotientSigma μ) _
      QuotientSigma.normedAddCommGroupOfPos.toSeminormedAddCommGroup :=
  @InnerProductSpace.ofCore ℝ (QuotientSigma μ) _ _ _
    QuotientSigma.innerProductSpaceCore.toCore

end InnerProductInstance

end RowNormalizedInnerProduct

end Papers.arxiv_1608_01578
