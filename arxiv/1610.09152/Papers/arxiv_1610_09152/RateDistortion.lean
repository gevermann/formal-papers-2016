module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Fracastoro, Sophie Marie Fosson,
   Enrico Magli, "Steerable Discrete Cosine Transform", arXiv:1610.09152 (v2),
   https://arxiv.org/abs/1610.09152, DOI: https://doi.org/10.1109/TIP.2016.2623489. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1610_09152.SteerableDCT

/-!
# Rate-Distortion Formulation and Coordinate Subproblems for Steerable DCT

Formalization of Section 3.1 (`predef.tex` lines 308–353) and the analytical coordinate-wise
subproblems of Section 4.1 (`predef.tex` lines 361–415) of Fracastoro, Fosson, and Magli,
*Steerable Discrete Cosine Transform* (`arXiv:1610.09152v2`).

## Main declarations

- `l0Norm` / `diffOpMatrix` / `numSubbands`: the $\ell_0$ pseudo-norm, the first-order discrete
  difference matrix $B \in \mathbb{R}^{p \times p}$, and the subband count $s = \|B\theta\|_0$.
- `distortion` / `coeffRate` / `angleRate` / `rdLagrangian`: the reconstruction distortion
  $D(\mathbf{c}, \theta) = \|\mathcal{I} - V(\theta)\mathbf{c}\|_2^2$, rates $R_{\mathbf{c}}$,
  $R_{\theta}$, and Lagrangian objective $J(\mathbf{c}, \theta)$ (Equation (11)).
- `rdLagrangian_nonneg` / `rdLagrangian_coercive_bound` / `exists_global_minimizer_rdLagrangian`:
  lower boundedness, coercivity as $\|\mathbf{c}\|_2 \to \infty$, and existence of a global
  minimizer on quantized codebooks (`predef.tex:352`).
- `hardThreshold` / `hardThreshold_minimizes_coeff_unquantized` / `exactQuantCoeffUpdate`:
  one-step orthogonal hard thresholding (Blumensath and Davies 2008, `predef.tex:350`) and exact
  coefficient minimization (`predef.tex:365-375`).
- `sinusoidalCoeffMatrix` / `invSdctTransform_eq_diag_add_sinusoidal` /
  `singleAngleObjective_min_on_Icc`: factorization
  $V(\theta)\mathbf{c} = V\Delta\mathbf{c} + W(\mathbf{c})(\cos\theta_1, \sin\theta_1, \dots)^T$
  and single-angle distortion minimization over $[0, \pi]$ (`predef.tex:393-411`).

## Source correspondence

- `predef.tex` lines 308–415 (Section 3.1, Equations (8)–(11),
  and Section 4.1 coordinate updates).
-/

public section

namespace Papers.arxiv_1610_09152

open Matrix

section SubbandRate

/-- The `ℓ₀` pseudo-norm `‖x‖₀` counting the number of non-zero entries of `x : ι → ℝ`. -/
noncomputable def l0Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0).card

/-- `‖0‖₀ = 0`. -/
@[simp]
theorem l0Norm_zero {ι : Type*} [Fintype ι] : l0Norm (0 : ι → ℝ) = 0 := by
  simp [l0Norm]

/-- Upper bound `‖x‖₀ ≤ Fintype.card ι`. -/
theorem l0Norm_le_card {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l0Norm x ≤ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

/-- First-order discrete difference matrix `B ∈ ℝ^{p × p}` (`predef.tex:327-332`) with
`B_{0,0} = 1`, `B_{i,i} = 1`, `B_{i,i-1} = -1` for `i ≥ 1`, and `0` elsewhere. -/
def diffOpMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val = j.val + 1 then -1
    else 0

/-- First component `(B *ᵥ θ) 0 = θ 0`. -/
theorem diffOp_mulVec_zero {p : ℕ} (θ : Fin p → ℝ) {i : Fin p} (hi : i.val = 0) :
    (diffOpMatrix p *ᵥ θ) i = θ i := by
  simp only [Matrix.mulVec, dotProduct, diffOpMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hj_ne : i ≠ j := hji.symm
    have hsucc : ¬ i.val = j.val + 1 := by omega
    simp [hj_ne, hsucc]
  · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))

/-- Subsequent components `(B *ᵥ θ) i = θ i - θ (i - 1)` for `0 < i.val`. -/
theorem diffOp_mulVec_succ {p : ℕ} (θ : Fin p → ℝ) {i : Fin p} (hi : 0 < i.val) :
    (diffOpMatrix p *ᵥ θ) i = θ i - θ ⟨i.val - 1, by omega⟩ := by
  let prev : Fin p := ⟨i.val - 1, by omega⟩
  have hne : i ≠ prev := by
    intro h; have := congrArg Fin.val h; dsimp [prev] at this; omega
  simp only [Matrix.mulVec, dotProduct, diffOpMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_add i prev hne]
  · have hsucc : i.val = prev.val + 1 := by dsimp [prev]; omega
    simp [hne, hsucc]
    ring
  · rintro j _ ⟨hji, hjprev⟩
    have hj1 : i ≠ j := hji.symm
    have hj2 : ¬ i.val = j.val + 1 := by
      intro heq
      apply hjprev
      ext; dsimp [prev]; omega
    simp [hj1, hj2]
  · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))
  · intro hp_mem; exact False.elim (hp_mem (Finset.mem_univ prev))

/-- Number of subbands `s = ‖B θ‖₀` (`predef.tex:324`). -/
noncomputable def numSubbands (p : ℕ) (θ : Fin p → ℝ) : ℕ :=
  l0Norm (diffOpMatrix p *ᵥ θ)

/-- At `θ = 0`, `numSubbands p 0 = 0`. -/
@[simp]
theorem numSubbands_zero (p : ℕ) : numSubbands p 0 = 0 := by
  have h0 : diffOpMatrix p *ᵥ (0 : Fin p → ℝ) = 0 := Matrix.mulVec_zero _
  simp [numSubbands, h0]

/-- Local subband jump count affected when coordinate `j` of `θ` is replaced by `x`
(`predef.tex:384`). -/
noncomputable def localSubbandPenalty (p : ℕ) (θ : Fin p → ℝ) (j : Fin p) (x : ℝ) : ℕ :=
  (if h0 : 0 < j.val then (if x - θ ⟨j.val - 1, by omega⟩ = 0 then 0 else 1)
   else (if x = 0 then 0 else 1)) +
  (if h1 : j.val + 1 < p then (if θ ⟨j.val + 1, h1⟩ - x = 0 then 0 else 1) else 0)

/-- Exact coordinate decomposition of `numSubbands p (Function.update θ j x)` (`predef.tex:384`):
updating `θ_j` only affects differences at indices `j` and `j + 1`. -/
theorem numSubbands_update (p : ℕ) (θ : Fin p → ℝ) (j : Fin p) (x : ℝ) :
    numSubbands p (Function.update θ j x) =
      (Finset.univ.filter fun i : Fin p ↦
        i.val ≠ j.val ∧ i.val ≠ j.val + 1 ∧ (diffOpMatrix p *ᵥ θ) i ≠ 0).card +
      localSubbandPenalty p θ j x := by
  classical
  let sAll := Finset.univ.filter fun i : Fin p ↦ (diffOpMatrix p *ᵥ Function.update θ j x) i ≠ 0
  let sRest := Finset.univ.filter fun i : Fin p ↦
    i.val ≠ j.val ∧ i.val ≠ j.val + 1 ∧ (diffOpMatrix p *ᵥ Function.update θ j x) i ≠ 0
  let sLocal := Finset.univ.filter fun i : Fin p ↦
    (i.val = j.val ∨ i.val = j.val + 1) ∧ (diffOpMatrix p *ᵥ Function.update θ j x) i ≠ 0
  have hdisj : Disjoint sRest sLocal := by
    rw [Finset.disjoint_filter]
    intro i _ ⟨h1, h2, _⟩ ⟨h12, _⟩
    rcases h12 with ha | hb
    · exact h1 ha
    · exact h2 hb
  have hunion : sAll = sRest ∪ sLocal := by
    ext i
    simp only [sAll, sRest, sLocal, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases h1 : i.val = j.val
      · exact Or.inr ⟨Or.inl h1, h⟩
      · by_cases h2 : i.val = j.val + 1
        · exact Or.inr ⟨Or.inr h2, h⟩
        · exact Or.inl ⟨h1, h2, h⟩
    · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact h
  have hrest_eq :
      sRest = Finset.univ.filter fun i : Fin p ↦
        i.val ≠ j.val ∧ i.val ≠ j.val + 1 ∧ (diffOpMatrix p *ᵥ θ) i ≠ 0 := by
    ext i
    simp only [sRest, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
    have hij : i ≠ j := fun h ↦ h1 (congrArg Fin.val h)
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [diffOp_mulVec_zero _ hi0, diffOp_mulVec_zero _ hi0, Function.update_of_ne hij]
    · have hprev : (⟨i.val - 1, by omega⟩ : Fin p) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [diffOp_mulVec_succ _ hipos, diffOp_mulVec_succ _ hipos,
        Function.update_of_ne hij, Function.update_of_ne hprev]
  have hlocal_eq : sLocal.card = localSubbandPenalty p θ j x := by
    by_cases h1 : j.val + 1 < p
    · let j1 : Fin p := ⟨j.val + 1, h1⟩
      have hne : j ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega
      have hsub : sLocal ⊆ ({j, j1} : Finset (Fin p)) := by
        intro i hi
        simp only [sLocal, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hi.1 with ha | hb
        · left; exact Fin.ext ha
        · right; exact Fin.ext hb
      have hcard_inter : ({j, j1} ∩ sLocal).card = sLocal.card := by
        rw [Finset.inter_comm, Finset.inter_eq_left.mpr hsub]
      rw [← hcard_inter, Finset.inter_filter, Finset.inter_univ, Finset.card_filter,
        Finset.sum_pair hne]
      have hj_diff :
          (diffOpMatrix p *ᵥ Function.update θ j x) j =
            if h0 : 0 < j.val then x - θ ⟨j.val - 1, by omega⟩ else x := by
        split_ifs with h0
        · have hprev : (⟨j.val - 1, by omega⟩ : Fin p) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [diffOp_mulVec_succ _ h0, Function.update_self, Function.update_of_ne hprev]
        · rw [diffOp_mulVec_zero _ (by omega), Function.update_self]
      have hj1_diff :
          (diffOpMatrix p *ᵥ Function.update θ j x) j1 = θ j1 - x := by
        have hj1pos : 0 < j1.val := by dsimp [j1]; omega
        have hprev : (⟨j1.val - 1, by omega⟩ : Fin p) = j := by ext; dsimp [j1]
        rw [diffOp_mulVec_succ _ hj1pos, hprev, Function.update_self,
          Function.update_of_ne hne.symm]
      simp only [hj_diff, hj1_diff, localSubbandPenalty]
      split_ifs <;> simp_all [j1]
    · have hsub : sLocal ⊆ ({j} : Finset (Fin p)) := by
        intro i hi
        simp only [sLocal, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_singleton]
        rcases hi.1 with ha | hb
        · exact Fin.ext ha
        · exact False.elim (h1 (hb ▸ i.isLt))
      have hcard_inter : ({j} ∩ sLocal).card = sLocal.card := by
        rw [Finset.inter_comm, Finset.inter_eq_left.mpr hsub]
      rw [← hcard_inter, Finset.inter_filter, Finset.inter_univ, Finset.card_filter,
        Finset.sum_singleton]
      have hj_diff :
          (diffOpMatrix p *ᵥ Function.update θ j x) j =
            if h0 : 0 < j.val then x - θ ⟨j.val - 1, by omega⟩ else x := by
        split_ifs with h0
        · have hprev : (⟨j.val - 1, by omega⟩ : Fin p) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [diffOp_mulVec_succ _ h0, Function.update_self, Function.update_of_ne hprev]
        · rw [diffOp_mulVec_zero _ (by omega), Function.update_self]
      simp only [hj_diff, localSubbandPenalty]
      split_ifs <;> simp_all
  change sAll.card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj, hrest_eq, hlocal_eq]

end SubbandRate

section RDObjective

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²`. -/
def sqL2Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i : ι, (x i) ^ 2

/-- `0 ≤ ‖x‖₂²`. -/
theorem sqL2Norm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ sqL2Norm x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Reconstruction distortion `D(c, θ) = ‖ℐ - V(θ) c‖₂²` (`predef.tex:311`, Eq. `(8)`). -/
noncomputable def distortion (n : ℕ) (img c : Fin n × Fin n → ℝ)
    (θ : Fin (numRotPairs n) → ℝ) : ℝ :=
  sqL2Norm (img - invSdctTransform n θ c)

/-- Transform coefficient rate `R_c = α ‖c‖₀` (`predef.tex:317`, Eq. `(9)`). -/
noncomputable def coeffRate (n : ℕ) (α : ℝ) (c : Fin n × Fin n → ℝ) : ℝ :=
  α * (l0Norm c : ℝ)

/-- Rotation angles rate `R_θ = ‖B θ‖₀ (⌈log₂ q_θ⌉ + ⌈log₂ p⌉)` (`predef.tex:337`, Eq. `(10)`). -/
noncomputable def angleRate (n q_θ : ℕ) (θ : Fin (numRotPairs n) → ℝ) : ℝ :=
  (numSubbands (numRotPairs n) θ : ℝ) *
    ((Nat.clog 2 q_θ : ℝ) + (Nat.clog 2 (numRotPairs n) : ℝ))

/-- Rate-distortion Lagrangian functional `J(c, θ) = D(c, θ) + λ (R_c + R_θ)`
(`predef.tex:341-345`, Equation (11)). -/
noncomputable def rdLagrangian (n q_θ : ℕ) (α lam : ℝ) (img c : Fin n × Fin n → ℝ)
    (θ : Fin (numRotPairs n) → ℝ) : ℝ :=
  distortion n img c θ + lam * (coeffRate n α c + angleRate n q_θ θ)

/-- Transform-domain diagonalization of distortion (`predef.tex:366`):
`‖ℐ - V(θ) c‖₂² = ∑ i, (c i - (V(θ)ᵀ ℐ) i)²` by orthogonality of `V(θ)`. -/
theorem distortion_eq_sum_sq_sub (n : ℕ) (img c : Fin n × Fin n → ℝ)
    (θ : Fin (numRotPairs n) → ℝ) :
    distortion n img c θ = ∑ i : Fin n × Fin n, (c i - sdctTransform n θ img i) ^ 2 := by
  have horth := sdctMatrix_transpose_mul_self n θ
  have hdot_iso : ∀ u : Fin n × Fin n → ℝ,
      sqL2Norm (sdctMatrix n θ *ᵥ u) = sqL2Norm u := by
    intro u
    simp only [sqL2Norm]
    have h1 : ∑ x, (sdctMatrix n θ *ᵥ u) x ^ 2 =
        dotProduct (sdctMatrix n θ *ᵥ u) (sdctMatrix n θ *ᵥ u) := by
      simp [dotProduct, sq]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
      Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hdiff : img - invSdctTransform n θ c =
      sdctMatrix n θ *ᵥ (sdctTransform n θ img - c) := by
    rw [Matrix.mulVec_sub, invSdctTransform_def, sdctTransform_def, Matrix.mulVec_mulVec,
      sdctMatrix_mul_transpose, Matrix.one_mulVec]
  rw [distortion, hdiff, hdot_iso]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- Inner-product expansion of distortion (`predef.tex:390`):
`‖ℐ - V(θ) c‖₂² = ‖ℐ‖₂² - 2 ℐᵀ V(θ) c + ‖c‖₂²`. -/
theorem distortion_eq_norm_sub_inner (n : ℕ) (img c : Fin n × Fin n → ℝ)
    (θ : Fin (numRotPairs n) → ℝ) :
    distortion n img c θ =
      sqL2Norm img - 2 * ∑ x : Fin n × Fin n, img x * (sdctMatrix n θ *ᵥ c) x +
        sqL2Norm c := by
  have horth := sdctMatrix_transpose_mul_self n θ
  have hnorm_c : sqL2Norm (sdctMatrix n θ *ᵥ c) = sqL2Norm c := by
    simp only [sqL2Norm]
    have h1 : ∑ x, (sdctMatrix n θ *ᵥ c) x ^ 2 =
        dotProduct (sdctMatrix n θ *ᵥ c) (sdctMatrix n θ *ᵥ c) := by
      simp [dotProduct, sq]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
      Matrix.one_mulVec]
    simp [dotProduct, sq]
  rw [distortion, ← hnorm_c]
  simp only [sqL2Norm, invSdctTransform_def, Pi.sub_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Nonnegativity of `rdLagrangian` for `0 ≤ α` and `0 ≤ lam` (`predef.tex:352`). -/
theorem rdLagrangian_nonneg (n q_θ : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (img c : Fin n × Fin n → ℝ) (θ : Fin (numRotPairs n) → ℝ) :
    0 ≤ rdLagrangian n q_θ α lam img c θ := by
  have hd : 0 ≤ distortion n img c θ := sqL2Norm_nonneg _
  have hrc : 0 ≤ coeffRate n α c := by unfold coeffRate; positivity
  have hrθ : 0 ≤ angleRate n q_θ θ := by unfold angleRate; positivity
  unfold rdLagrangian
  nlinarith

/-- Coercivity bound (`predef.tex:352`): for `0 ≤ α` and `0 ≤ lam`,
`‖c‖₂² / 2 - ‖ℐ‖₂² ≤ J(c, θ)` uniformly in `θ`, so `J(c, θ) → +∞` as `‖c‖₂² → +∞`. -/
theorem rdLagrangian_coercive_bound (n q_θ : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (img c : Fin n × Fin n → ℝ) (θ : Fin (numRotPairs n) → ℝ) :
    sqL2Norm c / 2 - sqL2Norm img ≤ rdLagrangian n q_θ α lam img c θ := by
  have hd_lower : sqL2Norm c / 2 - sqL2Norm img ≤ distortion n img c θ := by
    rw [distortion_eq_sum_sq_sub]
    have hnorm_y : sqL2Norm (sdctTransform n θ img) = sqL2Norm img := by
      simp only [sqL2Norm, sdctTransform_def]
      have h1 : ∑ i, ((sdctMatrix n θ)ᵀ *ᵥ img) i ^ 2 =
          dotProduct ((sdctMatrix n θ)ᵀ *ᵥ img) ((sdctMatrix n θ)ᵀ *ᵥ img) := by
        simp [dotProduct, sq]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, sdctMatrix_mul_transpose, Matrix.one_mulVec]
      simp [dotProduct, sq]
    rw [← hnorm_y]
    simp only [sqL2Norm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg (c i - 2 * sdctTransform n θ img i)]
  have hrc : 0 ≤ coeffRate n α c := by unfold coeffRate; positivity
  have hrθ : 0 ≤ angleRate n q_θ θ := by unfold angleRate; positivity
  unfold rdLagrangian
  nlinarith

/-- At `θ = 0`, `rdLagrangian n q_θ α lam img c 0` reduces to the 2D-DCT rate-distortion cost
`‖ℐ - V c‖₂² + λ R_c` (`predef.tex:452`). -/
theorem rdLagrangian_zero_angles (n q_θ : ℕ) (α lam : ℝ)
    (img c : Fin n × Fin n → ℝ) :
    rdLagrangian n q_θ α lam img c 0 =
      sqL2Norm (img - dct2DMatrix n *ᵥ c) + lam * coeffRate n α c := by
  simp [rdLagrangian, distortion, invSdctTransform_def, sdctMatrix_zero, angleRate,
    numSubbands_zero]

/-- Well-posedness and global minimum existence (`predef.tex:352`): for any nonempty finite
quantization codebooks `Q_c, Q_θ : Finset ℝ`, `J(c, θ)` attains a global minimum on
`Q_c^{n²} × Q_θ^p`. -/
theorem exists_global_minimizer_rdLagrangian (n q_θ : ℕ) (α lam : ℝ)
    (img : Fin n × Fin n → ℝ) {Q_c Q_θ : Finset ℝ} (hQc : Q_c.Nonempty) (hQθ : Q_θ.Nonempty) :
    ∃ (c_opt : Fin n × Fin n → ℝ) (θ_opt : Fin (numRotPairs n) → ℝ),
      (∀ i, c_opt i ∈ Q_c) ∧ (∀ r, θ_opt r ∈ Q_θ) ∧
      ∀ (c : Fin n × Fin n → ℝ) (θ : Fin (numRotPairs n) → ℝ),
        (∀ i, c i ∈ Q_c) → (∀ r, θ r ∈ Q_θ) →
        rdLagrangian n q_θ α lam img c_opt θ_opt ≤ rdLagrangian n q_θ α lam img c θ := by
  classical
  have : Nonempty Q_c := hQc.to_subtype
  have : Nonempty Q_θ := hQθ.to_subtype
  let obj : (Fin n × Fin n → Q_c) × (Fin (numRotPairs n) → Q_θ) → ℝ :=
    fun p ↦ rdLagrangian n q_θ α lam img (fun i ↦ (p.1 i).1) (fun r ↦ (p.2 r).1)
  obtain ⟨p_min, _, hp_min⟩ :=
    Finset.exists_min_image Finset.univ obj Finset.univ_nonempty
  refine ⟨fun i ↦ (p_min.1 i).1, fun r ↦ (p_min.2 r).1,
    fun i ↦ (p_min.1 i).2, fun r ↦ (p_min.2 r).2, ?_⟩
  intro c θ hc hθ
  exact hp_min (⟨fun i ↦ ⟨c i, hc i⟩, fun r ↦ ⟨θ r, hθ r⟩⟩) (Finset.mem_univ _)

end RDObjective

section HardThresholding

/-- Hard-thresholding operator `ℋ_τ(x)` (`predef.tex:372-373`), setting `x` to `0` when
`|x| ≤ τ` and leaving `x` unchanged when `|x| > τ`. -/
noncomputable def hardThreshold (τ x : ℝ) : ℝ :=
  if |x| ≤ τ then 0 else x

/-- Scalar `ℓ₀`-penalized quadratic minimization (Blumensath and Davies 2008, `predef.tex:350`):
for `0 ≤ τ`, `hardThreshold τ y` globally minimizes `(c - y)² + τ² ‖c‖₀` over `c ∈ ℝ`. -/
theorem hardThreshold_minimizes_scalar {τ : ℝ} (hτ : 0 ≤ τ) (y c : ℝ) :
    (hardThreshold τ y - y) ^ 2 + τ ^ 2 * (if hardThreshold τ y = 0 then 0 else 1) ≤
      (c - y) ^ 2 + τ ^ 2 * (if c = 0 then 0 else 1) := by
  unfold hardThreshold
  by_cases hy : |y| ≤ τ
  · simp only [hy, ↓reduceIte, zero_sub, neg_sq, mul_zero, add_zero]
    have hy_sq : y ^ 2 ≤ τ ^ 2 := by
      nlinarith [sq_abs y, abs_nonneg y]
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte, mul_one]
      nlinarith [sq_nonneg (c - y)]
  · have hy_lt : τ < |y| := not_le.mp hy
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_lt; linarith
    have hy_sq : τ ^ 2 ≤ y ^ 2 := by
      nlinarith [sq_abs y]
    simp only [hy, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, hy_ne, mul_one, zero_add]
    by_cases hc : c = 0
    · simp only [hc, zero_sub, neg_sq, ↓reduceIte, mul_zero, add_zero]
      exact hy_sq
    · simp only [hc, ↓reduceIte, mul_one]
      nlinarith [sq_nonneg (c - y)]

/-- One-step orthogonal hard thresholding (`predef.tex:350`): for fixed `θ` and `0 ≤ α, lam`,
`c*(i) = ℋ_{√(λα)}((V(θ)ᵀ ℐ)_i)` minimizes `J(c, θ)` over all `c ∈ ℝ^{n²}`. -/
theorem hardThreshold_minimizes_coeff_unquantized (n q_θ : ℕ) {α lam : ℝ}
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (img : Fin n × Fin n → ℝ)
    (θ : Fin (numRotPairs n) → ℝ) (c : Fin n × Fin n → ℝ) :
    rdLagrangian n q_θ α lam img
        (fun i ↦ hardThreshold (Real.sqrt (lam * α)) (sdctTransform n θ img i)) θ ≤
      rdLagrangian n q_θ α lam img c θ := by
  let τ := Real.sqrt (lam * α)
  have hτ : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ_sq : τ ^ 2 = lam * α := Real.sq_sqrt (mul_nonneg hlam hα)
  have hterm : ∀ u : Fin n × Fin n → ℝ,
      distortion n img u θ + lam * coeffRate n α u =
        ∑ i : Fin n × Fin n,
          ((u i - sdctTransform n θ img i) ^ 2 + τ ^ 2 * (if u i = 0 then 0 else 1)) := by
    intro u
    rw [distortion_eq_sum_sq_sub]
    unfold coeffRate l0Norm
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hτ_sq]
    by_cases h0 : u i = 0 <;> simp [h0]
  unfold rdLagrangian
  have hle :
      distortion n img (fun i ↦ hardThreshold τ (sdctTransform n θ img i)) θ +
        lam * coeffRate n α (fun i ↦ hardThreshold τ (sdctTransform n θ img i)) ≤
      distortion n img c θ + lam * coeffRate n α c := by
    rw [hterm, hterm]
    exact Finset.sum_le_sum fun i _ ↦ hardThreshold_minimizes_scalar hτ _ _
  linarith

/-- Quantized coefficient update (`predef.tex:371-375`): selects between `0` and the nearest
codeword `quant (y_i)` to minimize `(c_i - y_i)² + λ α ‖c_i‖₀` over `Q_c`. -/
noncomputable def exactQuantCoeffUpdate (n : ℕ) (α lam : ℝ) (quant : ℝ → ℝ)
    (img : Fin n × Fin n → ℝ) (θ : Fin (numRotPairs n) → ℝ) (i : Fin n × Fin n) : ℝ :=
  let y := sdctTransform n θ img i
  let q := quant y
  if y ^ 2 ≤ (q - y) ^ 2 + lam * α then 0 else q

private lemma exactQuant_scalar_le {w : ℝ} (hw : 0 ≤ w) (y q c : ℝ)
    (hnear : (q - y) ^ 2 ≤ (c - y) ^ 2) :
    ((if y ^ 2 ≤ (q - y) ^ 2 + w then 0 else q) - y) ^ 2 +
        w * (if (if y ^ 2 ≤ (q - y) ^ 2 + w then 0 else q) = 0 then 0 else 1) ≤
      (c - y) ^ 2 + w * (if c = 0 then 0 else 1) := by
  by_cases hcond : y ^ 2 ≤ (q - y) ^ 2 + w
  · simp only [hcond, ↓reduceIte, zero_sub, neg_sq, mul_zero, add_zero]
    by_cases hc0 : c = 0
    · simp [hc0]
    · simp only [hc0, ↓reduceIte, mul_one]
      linarith
  · have hcond_gt : (q - y) ^ 2 + w < y ^ 2 := not_le.mp hcond
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, zero_sub, neg_sq] at hcond_gt
      linarith
    simp only [hcond, ↓reduceIte, hq_ne, mul_one]
    by_cases hc0 : c = 0
    · simp only [hc0, zero_sub, neg_sq, ↓reduceIte, mul_zero, add_zero]
      linarith
    · simp only [hc0, ↓reduceIte, mul_one]
      linarith

/-- Exact optimality of `exactQuantCoeffUpdate` over any codebook `Q_c` containing `0`
(`predef.tex:365-375`). -/
theorem exactQuantCoeffUpdate_minimizes_rdLagrangian (n q_θ : ℕ) {α lam : ℝ}
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) {Q_c : Set ℝ} {quant : ℝ → ℝ}
    (hquant_near : ∀ x : ℝ, ∀ q ∈ Q_c, |quant x - x| ≤ |q - x|)
    (img : Fin n × Fin n → ℝ) (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) (hc : ∀ i, c i ∈ Q_c) :
    rdLagrangian n q_θ α lam img (exactQuantCoeffUpdate n α lam quant img θ) θ ≤
      rdLagrangian n q_θ α lam img c θ := by
  have hla : 0 ≤ lam * α := mul_nonneg hlam hα
  have hterm : ∀ u : Fin n × Fin n → ℝ,
      distortion n img u θ + lam * coeffRate n α u =
        ∑ i : Fin n × Fin n,
          ((u i - sdctTransform n θ img i) ^ 2 + (lam * α) * (if u i = 0 then 0 else 1)) := by
    intro u
    rw [distortion_eq_sum_sq_sub]
    unfold coeffRate l0Norm
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0' : u i = 0 <;> simp [h0']
  unfold rdLagrangian
  have hle :
      distortion n img (exactQuantCoeffUpdate n α lam quant img θ) θ +
        lam * coeffRate n α (exactQuantCoeffUpdate n α lam quant img θ) ≤
      distortion n img c θ + lam * coeffRate n α c := by
    rw [hterm, hterm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnear_sq :
        (quant (sdctTransform n θ img i) - sdctTransform n θ img i) ^ 2 ≤
          (c i - sdctTransform n θ img i) ^ 2 := by
      have h1 := hquant_near (sdctTransform n θ img i) (c i) (hc i)
      nlinarith [sq_abs (quant (sdctTransform n θ img i) - sdctTransform n θ img i),
        sq_abs (c i - sdctTransform n θ img i),
        abs_nonneg (quant (sdctTransform n θ img i) - sdctTransform n θ img i),
        abs_nonneg (c i - sdctTransform n θ img i)]
    exact exactQuant_scalar_le hla (sdctTransform n θ img i)
      (quant (sdctTransform n θ img i)) (c i) hnear_sq
  linarith

/-- Membership of `exactQuantCoeffUpdate` in `Q_c` when `0 ∈ Q_c`. -/
theorem exactQuantCoeffUpdate_mem {n : ℕ} {α lam : ℝ} {Q_c : Set ℝ} (h0 : (0 : ℝ) ∈ Q_c)
    {quant : ℝ → ℝ} (hquant_mem : ∀ x, quant x ∈ Q_c)
    (img : Fin n × Fin n → ℝ) (θ : Fin (numRotPairs n) → ℝ) (i : Fin n × Fin n) :
    exactQuantCoeffUpdate n α lam quant img θ i ∈ Q_c := by
  dsimp only [exactQuantCoeffUpdate]
  split_ifs
  · exact h0
  · exact hquant_mem _

end HardThresholding

section SingleAngleOptimization

/-- Sinusoidal expansion matrix `W(c) ∈ ℝ^{n² × 2p}` (`predef.tex:395`) whose `(r, false)` column
multiplies `cos(θ_r)` and `(r, true)` column multiplies `sin(θ_r)` in `V R̃(θ) c`. -/
noncomputable def sinusoidalCoeffMatrix (n : ℕ) (c : Fin n × Fin n → ℝ) :
    Matrix (Fin n × Fin n) (Fin (numRotPairs n) × Bool) ℝ :=
  Matrix.of fun x rb ↦
    let p := (zigzagPairEquiv n rb.1).1
    if rb.2 then
      dct2DMatrix n x p * c (p.2, p.1) - dct2DMatrix n x (p.2, p.1) * c p
    else
      dct2DMatrix n x p * c p + dct2DMatrix n x (p.2, p.1) * c (p.2, p.1)

/-- Trig vector `(cos(θ_1), sin(θ_1), ..., cos(θ_p), sin(θ_p))ᵀ` (`predef.tex:395`). -/
noncomputable def angleTrigVec (p : ℕ) (θ : Fin p → ℝ) : Fin p × Bool → ℝ :=
  fun rb ↦ if rb.2 then Real.sin (θ rb.1) else Real.cos (θ rb.1)

/-- Decomposition `V(θ) c = V Δ c + W(c) (cos(θ_1), sin(θ_1), ...)ᵀ` (`predef.tex:401`). -/
theorem invSdctTransform_eq_diag_add_sinusoidal (n : ℕ) (θ : Fin (numRotPairs n) → ℝ)
    (c : Fin n × Fin n → ℝ) :
    invSdctTransform n θ c =
      dct2DMatrix n *ᵥ (fun q ↦ if q.1 = q.2 then c q else 0) +
        sinusoidalCoeffMatrix n c *ᵥ angleTrigVec (numRotPairs n) θ := by
  rw [invSdctTransform_def, sdctMatrix_def, ← Matrix.mulVec_mulVec]
  ext x
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  let low := Finset.univ.filter fun q : Fin n × Fin n ↦ q.2.val < q.1.val
  let up := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1.val < q.2.val
  let diag := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 = q.2
  have hdisj1 : Disjoint low up := by
    rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
  have hdisj2 : Disjoint (low ∪ up) diag := by
    rw [Finset.disjoint_left]
    intro q hlu hd
    simp only [low, up, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff] at hlu hd
    omega
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = (low ∪ up) ∪ diag := by
    ext q
    rcases Nat.lt_trichotomy q.1.val q.2.val with hlt | heq | hgt
    · simp only [low, up, diag, Finset.mem_univ, Finset.union_assoc, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      exact Or.inr (Or.inl hlt)
    · simp only [low, up, diag, Finset.mem_univ, Finset.union_assoc, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      exact Or.inr (Or.inr (Fin.ext heq))
    · simp only [low, up, diag, Finset.mem_univ, Finset.union_assoc, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      exact Or.inl hgt
  have hdiag_eq :
      ∑ q ∈ diag, dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q =
        ∑ q : Fin n × Fin n, dct2DMatrix n x q * (if q.1 = q.2 then c q else 0) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hq
    · rw [sdctRotMatrix_mulVec_diag θ c hq]
    · simp
  have hup_eq :
      ∑ q ∈ up, dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q =
        ∑ q ∈ low, dct2DMatrix n x (q.2, q.1) * (sdctRotMatrix n θ *ᵥ c) (q.2, q.1) := by
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [up, low, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro q₁ _ q₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [up, low, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨(q.2, q.1), hq, rfl⟩
    · intro _ _; rfl
  have hpairs_eq :
      ∑ q ∈ low,
        (dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q +
          dct2DMatrix n x (q.2, q.1) * (sdctRotMatrix n θ *ᵥ c) (q.2, q.1)) =
      ∑ rb : Fin (numRotPairs n) × Bool,
        sinusoidalCoeffMatrix n c x rb * angleTrigVec (numRotPairs n) θ rb := by
    rw [Fintype.sum_prod_type]
    have hbij_low :
        ∑ q ∈ low,
          (dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q +
            dct2DMatrix n x (q.2, q.1) * (sdctRotMatrix n θ *ᵥ c) (q.2, q.1)) =
        ∑ s : StrictLowerPair n,
          (dct2DMatrix n x s.1 * (sdctRotMatrix n θ *ᵥ c) s.1 +
            dct2DMatrix n x (s.1.2, s.1.1) * (sdctRotMatrix n θ *ᵥ c) (s.1.2, s.1.1)) := by
      symm
      refine Finset.sum_bij (fun (s : StrictLowerPair n) _ ↦ s.1) ?_ ?_ ?_ ?_
      · intro s _
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and]
        exact s.2
      · intro s₁ _ s₂ _ h; exact Subtype.ext h
      · intro q hq
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij_low, ← Equiv.sum_comp (zigzagPairEquiv n)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set s := zigzagPairEquiv n r
    have hlow_v := sdctRotMatrix_mulVec_lower θ c s.2
    have hgt : (s.1.2, s.1.1).1.val < (s.1.2, s.1.1).2.val := s.2
    have hup_v := sdctRotMatrix_mulVec_upper (p := (s.1.2, s.1.1)) θ c hgt
    have heta : (⟨((s.1.2, s.1.1).2, (s.1.2, s.1.1).1), hgt⟩ : StrictLowerPair n) = s := by
      ext <;> rfl
    rw [hlow_v, hup_v]
    dsimp only
    rw [heta, Fintype.sum_bool]
    simp only [sinusoidalCoeffMatrix, angleTrigVec, Matrix.of_apply, ↓reduceIte,
      Bool.false_eq_true, s, Equiv.symm_apply_apply]
    ring
  calc
    ∑ q : Fin n × Fin n, dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q
        = ∑ q ∈ (low ∪ up) ∪ diag, dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q := by
          rw [← huniv]
    _ = (∑ q ∈ low, dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q +
          ∑ q ∈ up, dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q) +
          ∑ q ∈ diag, dct2DMatrix n x q * (sdctRotMatrix n θ *ᵥ c) q := by
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    _ = (∑ q : Fin n × Fin n, dct2DMatrix n x q * (if q.1 = q.2 then c q else 0)) +
          ∑ rb : Fin (numRotPairs n) × Bool,
            sinusoidalCoeffMatrix n c x rb * angleTrigVec (numRotPairs n) θ rb := by
          rw [hdiag_eq, hup_eq, ← Finset.sum_add_distrib, hpairs_eq, add_comm]

/-- Single-angle distortion formula (`predef.tex:406`): varying only `θ_j` changes
`D(c, θ[j ↦ φ])` by `-2 ((ℐᵀ W^{(2j)}) cos φ + (ℐᵀ W^{(2j+1)}) sin φ)`. -/
theorem distortion_update_angle (n : ℕ) (img c : Fin n × Fin n → ℝ)
    (θ : Fin (numRotPairs n) → ℝ) (j : Fin (numRotPairs n)) (φ : ℝ) :
    let a := ∑ x : Fin n × Fin n, img x * sinusoidalCoeffMatrix n c x (j, false)
    let b := ∑ x : Fin n × Fin n, img x * sinusoidalCoeffMatrix n c x (j, true)
    distortion n img c (Function.update θ j φ) =
      distortion n img c (Function.update θ j 0) + 2 * a -
        2 * (a * Real.cos φ + b * Real.sin φ) := by
  dsimp only
  set a := ∑ x : Fin n × Fin n, img x * sinusoidalCoeffMatrix n c x (j, false)
  set b := ∑ x : Fin n × Fin n, img x * sinusoidalCoeffMatrix n c x (j, true)
  have hdiff_vec :
      sdctMatrix n (Function.update θ j φ) *ᵥ c -
        sdctMatrix n (Function.update θ j 0) *ᵥ c =
      fun x ↦
        sinusoidalCoeffMatrix n c x (j, false) * (Real.cos φ - 1) +
        sinusoidalCoeffMatrix n c x (j, true) * Real.sin φ := by
    have h1 := invSdctTransform_eq_diag_add_sinusoidal n (Function.update θ j φ) c
    have h0 := invSdctTransform_eq_diag_add_sinusoidal n (Function.update θ j 0) c
    rw [invSdctTransform_def] at h1 h0
    ext x
    simp only [Pi.sub_apply]
    rw [h1, h0]
    simp only [Pi.add_apply, add_sub_add_left_eq_sub, Matrix.mulVec, dotProduct,
      ← Finset.sum_sub_distrib]
    have hne_pair : (j, false) ≠ (j, true) :=
      fun h ↦ Bool.false_ne_true (congrArg Prod.snd h)
    rw [Finset.sum_eq_add (j, false) (j, true) hne_pair]
    · simp only [angleTrigVec, Function.update_self, ↓reduceIte, Bool.false_eq_true,
        Real.cos_zero, Real.sin_zero]
      ring
    · rintro ⟨r, b'⟩ _ ⟨hne1, hne2⟩
      have hr : r ≠ j := by
        intro heq; subst heq
        cases b'
        · exact hne1 rfl
        · exact hne2 rfl
      simp [angleTrigVec, Function.update_of_ne hr]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [distortion_eq_norm_sub_inner, distortion_eq_norm_sub_inner]
  have hinner_diff :
      (∑ x, img x * (sdctMatrix n (Function.update θ j φ) *ᵥ c) x) -
      (∑ x, img x * (sdctMatrix n (Function.update θ j 0) *ᵥ c) x) =
      a * (Real.cos φ - 1) + b * Real.sin φ := by
    rw [← Finset.sum_sub_distrib]
    have hterm :
        ∑ x, (img x * (sdctMatrix n (Function.update θ j φ) *ᵥ c) x -
          img x * (sdctMatrix n (Function.update θ j 0) *ᵥ c) x) =
        ∑ x, img x *
          (sdctMatrix n (Function.update θ j φ) *ᵥ c -
            sdctMatrix n (Function.update θ j 0) *ᵥ c) x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Pi.sub_apply]
      ring
    rw [hterm, hdiff_vec]
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, a, b]
  linarith

/-- Derivative of the single-angle objective `-2 (a cos φ + b sin φ)` (`predef.tex:408`):
its derivative `2 (a sin φ - b cos φ)` vanishes at `sparsifyingAngle b a`. -/
theorem hasDerivAt_singleAngleObjective (a b φ : ℝ) :
    HasDerivAt (fun t ↦ -2 * (a * Real.cos t + b * Real.sin t))
      (2 * (a * Real.sin φ - b * Real.cos φ)) φ := by
  have h1 := ((Real.hasDerivAt_cos φ).const_mul a).add ((Real.hasDerivAt_sin φ).const_mul b)
  convert h1.const_mul (-2 : ℝ) using 1
  ring

/-- Stationarity of `sparsifyingAngle b a` (`predef.tex:410`):
`2 * (a * sin(sparsifyingAngle b a) - b * cos(sparsifyingAngle b a)) = 0`. -/
theorem singleAngleDerivative_sparsifyingAngle (a b : ℝ) :
    2 * (a * Real.sin (sparsifyingAngle b a) - b * Real.cos (sparsifyingAngle b a)) = 0 := by
  have h0 := cos_mul_sub_sin_mul_sparsifyingAngle b a
  linarith

/-- Exact minimization of `-2 (a cos φ + b sin φ)` over `[0, π]` (`predef.tex:411`):
the minimum on `[0, π]` is attained among `{0, π, sparsifyingAngle b a}`. -/
theorem singleAngleObjective_min_on_Icc (a b : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 Real.pi) :
    min (-2 * (a * Real.cos 0 + b * Real.sin 0))
      (min (-2 * (a * Real.cos Real.pi + b * Real.sin Real.pi))
        (-2 * (a * Real.cos (sparsifyingAngle b a) + b * Real.sin (sparsifyingAngle b a)))) ≤
      -2 * (a * Real.cos φ + b * Real.sin φ) := by
  set φ_opt := sparsifyingAngle b a
  have hstat : Real.cos φ_opt * b - Real.sin φ_opt * a = 0 :=
    cos_mul_sub_sin_mul_sparsifyingAngle b a
  have hpyth_opt : Real.sin φ_opt ^ 2 + Real.cos φ_opt ^ 2 = 1 := Real.sin_sq_add_cos_sq φ_opt
  have hpyth_φ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hcs : (a * Real.cos φ + b * Real.sin φ) ^ 2 ≤
      (a * Real.cos φ_opt + b * Real.sin φ_opt) ^ 2 := by
    have hnorm_opt : (a * Real.cos φ_opt + b * Real.sin φ_opt) ^ 2 = a ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (Real.cos φ_opt * b - Real.sin φ_opt * a)]
    have hcs_φ : (a * Real.cos φ + b * Real.sin φ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (a * Real.sin φ - b * Real.cos φ)]
    linarith
  by_cases hopt_nonneg : 0 ≤ a * Real.cos φ_opt + b * Real.sin φ_opt
  · have hle : a * Real.cos φ + b * Real.sin φ ≤ a * Real.cos φ_opt + b * Real.sin φ_opt := by
      nlinarith
    have hmin_le :
        min (-2 * (a * Real.cos 0 + b * Real.sin 0))
          (min (-2 * (a * Real.cos Real.pi + b * Real.sin Real.pi))
            (-2 * (a * Real.cos φ_opt + b * Real.sin φ_opt))) ≤
          -2 * (a * Real.cos φ_opt + b * Real.sin φ_opt) :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  · have hopt_neg : a * Real.cos φ_opt + b * Real.sin φ_opt < 0 := not_le.mp hopt_nonneg
    have hsin_opt_nonneg : 0 ≤ Real.sin φ_opt :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sparsifyingAngle_mem_Icc b a).1
        (sparsifyingAngle_mem_Icc b a).2
    have hb_nonpos : b ≤ 0 := by
      by_contra hb_pos
      have hb_gt : 0 < b := not_le.mp hb_pos
      have hsin_a : Real.sin φ_opt * a = Real.cos φ_opt * b := by linarith
      have hprod : Real.sin φ_opt * (a * Real.cos φ_opt + b * Real.sin φ_opt) = b := by
        calc
          Real.sin φ_opt * (a * Real.cos φ_opt + b * Real.sin φ_opt)
              = (Real.sin φ_opt * a) * Real.cos φ_opt + b * Real.sin φ_opt ^ 2 := by ring
          _ = (Real.cos φ_opt * b) * Real.cos φ_opt + b * Real.sin φ_opt ^ 2 := by rw [hsin_a]
          _ = b * (Real.sin φ_opt ^ 2 + Real.cos φ_opt ^ 2) := by ring
          _ = b := by rw [hpyth_opt, mul_one]
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos hsin_opt_nonneg hopt_neg.le
      linarith
    have hsin_φ_nonneg : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
    have hcos_bounds : -1 ≤ Real.cos φ ∧ Real.cos φ ≤ 1 :=
      ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
    by_cases ha : 0 ≤ a
    · have hle0 : a * Real.cos φ + b * Real.sin φ ≤ a * Real.cos 0 + b * Real.sin 0 := by
        simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero]
        nlinarith
      have hmin_le := min_le_left (-2 * (a * Real.cos 0 + b * Real.sin 0))
        (min (-2 * (a * Real.cos Real.pi + b * Real.sin Real.pi))
          (-2 * (a * Real.cos φ_opt + b * Real.sin φ_opt)))
      linarith
    · have hlepi :
          a * Real.cos φ + b * Real.sin φ ≤ a * Real.cos Real.pi + b * Real.sin Real.pi := by
        simp only [Real.cos_pi, mul_neg, mul_one, Real.sin_pi, mul_zero, add_zero]
        nlinarith
      have hmin_le :
          min (-2 * (a * Real.cos 0 + b * Real.sin 0))
            (min (-2 * (a * Real.cos Real.pi + b * Real.sin Real.pi))
              (-2 * (a * Real.cos φ_opt + b * Real.sin φ_opt))) ≤
            -2 * (a * Real.cos Real.pi + b * Real.sin Real.pi) :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith

end SingleAngleOptimization

end Papers.arxiv_1610_09152
