module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chiarini, L. Cioletti, "Bounds on the
   Quenched Pressure and Main Eigenvalue of the Ruelle Operator for Brownian Type Potentials",
   arXiv:1603.00857 (v1), https://arxiv.org/abs/1603.00857v1. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_1603_00857.ShiftMetricAndHolder
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.ThermodynamicFormalism.ConvexPressureApprox.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Ruelle Transfer Operators, Random Potentials, and Theorem A

Ruelle transfer operators $\mathscr{L}_f$ on $C(\Omega_m)$ and $C^\gamma(\Omega_m, \mathbb{K})$,
random potential predicates, Theorem A (the Ruelle–Perron–Frobenius theorem with spectral gap and
uniform convergence), Gelfand spectral radius identity, and benchmark witnesses for
Chiarini–Cioletti (`arXiv:1603.00857v1`). Publicly re-exports
`Papers.arxiv_1603_00857.ShiftMetricAndHolder`.

## Main declarations
- Ruelle transfer operators: `ruelleOp`, `ruelleOpComplex`, `ruelleOpC`, `ruelleOpH`,
  `ruelleOpHC`, `ruelleOp_eq_sftTransferOp`.
- Random potentials: `IsRandomPotential`, `IsContinuousRandomPotential`.
- Theorem A & spectral gap: `ruellePerronFrobenius_holder`, `ruellePerronFrobenius_holder_binary`,
  `gelfandRadius_ruelleOpC_eq_of_eig`, plus zero-potential and non-constant Hölder witnesses.

## Source correspondence
- `ruellebrownian.tex` (`arXiv:1603.00857v1`), Section 1 (ll. 140–218): `ruelleOp`,
  `ruellePerronFrobenius_holder` (Theorem A, ll. 175–204), and `IsRandomPotential` /
  `IsContinuousRandomPotential` (Definition 1, ll. 210–218).
- General-$m$ extension in Section 7 (ll. 1001–1008).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1603_00857

open scoped Papers.arxiv_1603_00857

/-! ### 3. Ruelle Transfer Operators $\mathscr{L}_f$ on $C(\Omega_m)$ and $C^\gamma(\Omega_m)$ -/

section RuelleOperator

lemma oneSidedInverseBranch_fullRel_eq_consShift {m : ℕ} (a : Fin m) (x : ShiftSpace m) :
    Dynamics.oneSidedInverseBranch (Dynamics.FullRel (Fin m)) a x = consShift a x :=
  Dynamics.oneSidedInverseBranch_of_mem (Dynamics.mem_oneSidedBranchDomain_iff.mpr trivial)

/-- Raw Ruelle transfer operator $\mathscr{L}_f(\varphi)(x) = \sum_{a=0}^{m-1}
\exp(f(ax)) \varphi(ax)$ on `ShiftSpace m → ℝ`. -/
noncomputable def ruelleOp (m : ℕ) (f φ : ShiftSpace m → ℝ) (x : ShiftSpace m) : ℝ :=
  ∑ a : Fin m, Real.exp (f (consShift a x)) * φ (consShift a x)

lemma ruelleOp_def (m : ℕ) (f φ : ShiftSpace m → ℝ) (x : ShiftSpace m) :
    ruelleOp m f φ x = ∑ a : Fin m, Real.exp (f (consShift a x)) * φ (consShift a x) := rfl

theorem ruelleOp_eq_sftTransferOp (m : ℕ) (f φ : ShiftSpace m → ℝ) (x : ShiftSpace m) :
    ruelleOp m f φ x = Dynamics.sftTransferOp (Dynamics.FullRel (Fin m)) f φ x := by
  rw [ruelleOp_def, Dynamics.sftTransferOp_apply, Dynamics.sftBranchTransferOp_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Dynamics.branchWeight_of_mem (Dynamics.mem_oneSidedBranchDomain_iff.mpr trivial),
    oneSidedInverseBranch_fullRel_eq_consShift]

theorem ruelleOp_iterate_eq_sftTransferOp (m : ℕ) (f φ : ShiftSpace m → ℝ) (n : ℕ)
    (x : ShiftSpace m) :
    (ruelleOp m f)^[n] φ x = (Dynamics.sftTransferOp (Dynamics.FullRel (Fin m)) f)^[n] φ x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (ruelleOp m f)^[k] φ = (Dynamics.sftTransferOp (Dynamics.FullRel (Fin m)) f)^[k] φ from
        funext ih, ruelleOp_eq_sftTransferOp]

/-- Complex-valued Ruelle transfer operator on `ShiftSpace m → ℂ`. -/
noncomputable def ruelleOpComplex (m : ℕ) (f : ShiftSpace m → ℝ) (φ : ShiftSpace m → ℂ)
    (x : ShiftSpace m) : ℂ :=
  ∑ a : Fin m, (Real.exp (f (consShift a x)) : ℂ) * φ (consShift a x)

lemma ruelleOpComplex_ofReal (m : ℕ) (f φ : ShiftSpace m → ℝ) (x : ShiftSpace m) :
    ruelleOpComplex m f (fun y ↦ (φ y : ℂ)) x = (ruelleOp m f φ x : ℂ) := by
  simp [ruelleOpComplex, ruelleOp_def, Complex.ofReal_sum]

private lemma continuous_ruelleOp_of_continuous {m : ℕ} {f φ : ShiftSpace m → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) : Continuous (ruelleOp m f φ) := by
  have hc : ∀ a : Fin m, Continuous (fun x ↦ Real.exp (f (consShift a x)) * φ (consShift a x)) :=
    fun a ↦ (Real.continuous_exp.comp (hf.comp (continuous_consShift m a))).mul
      (hφ.comp (continuous_consShift m a))
  change Continuous (fun x ↦ ∑ a : Fin m, Real.exp (f (consShift a x)) * φ (consShift a x))
  fun_prop

/-- Bounded linear Ruelle transfer operator $\mathscr{L}_f : C(\Omega_m, \mathbb{R}) \to
C(\Omega_m, \mathbb{R})$. -/
noncomputable def ruelleOpC (m : ℕ) (f : C(ShiftSpace m, ℝ)) :
    C(ShiftSpace m, ℝ) →L[ℝ] C(ShiftSpace m, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨ruelleOp m f φ, by
        exact continuous_ruelleOp_of_continuous f.continuous φ.continuous⟩
      map_add' := fun φ₁ φ₂ ↦ ContinuousMap.ext fun x ↦ by
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ruelleOp_def, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ ContinuousMap.ext fun x ↦ by
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, ruelleOp_def,
          Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    ((m : ℝ) * Real.exp ‖f‖)
    (fun φ ↦ ContinuousMap.norm_le _ (by positivity) |>.mpr fun x ↦ by
      change |ruelleOp m f φ x| ≤ (m : ℝ) * Real.exp ‖f‖ * ‖φ‖; rw [ruelleOp_def]
      calc |∑ a : Fin m, Real.exp (f (consShift a x)) * φ (consShift a x)|
          ≤ ∑ a : Fin m, |Real.exp (f (consShift a x)) * φ (consShift a x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin m, Real.exp ‖f‖ * ‖φ‖ := Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (Real.exp_le_exp.mpr (f.apply_le_norm _))
              (φ.norm_coe_le_norm _) (abs_nonneg _) (Real.exp_pos _).le
        _ = (m : ℝ) * Real.exp ‖f‖ * ‖φ‖ := by simp [mul_assoc])

@[simp] lemma ruelleOpC_apply (m : ℕ) (f φ : C(ShiftSpace m, ℝ)) (x : ShiftSpace m) :
    ruelleOpC m f φ x = ruelleOp m f φ x := rfl

lemma ruelleOpC_iterate_apply (m : ℕ) (f φ : C(ShiftSpace m, ℝ)) (n : ℕ) (x : ShiftSpace m) :
    ((ruelleOpC m f)^[n] φ) x = (ruelleOp m f)^[n] φ x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ruelleOpC_apply,
      show ⇑((ruelleOpC m f)^[k] φ) = (ruelleOp m f)^[k] φ from funext ih]

lemma ruelleOpC_pow_apply (m : ℕ) (f φ : C(ShiftSpace m, ℝ)) (n : ℕ) :
    (ruelleOpC m f ^ n) φ = (ruelleOpC m f)^[n] φ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      Function.iterate_succ_apply']

private lemma abs_exp_sub_exp_le {B u v : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |Real.exp u - Real.exp v| ≤ Real.exp B * |u - v| := by
  have hstep : ∀ {a b : ℝ}, b ≤ a → a ≤ B → Real.exp a - Real.exp b ≤ Real.exp B * (a - b) := by
    intro a b hba haB
    have h1 : 1 - (a - b) ≤ Real.exp (-(a - b)) := by linarith [Real.add_one_le_exp (-(a - b))]
    have h2 : Real.exp (a - b) - 1 ≤ (a - b) * Real.exp (a - b) := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (a - b)).le
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', sub_mul, one_mul] at hm; linarith
    calc Real.exp a - Real.exp b = Real.exp b * (Real.exp (a - b) - 1) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      _ ≤ Real.exp b * ((a - b) * Real.exp (a - b)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos b).le
      _ = Real.exp a * (a - b) := by
          rw [← mul_assoc, mul_comm (Real.exp b), mul_assoc, ← Real.exp_add, add_sub_cancel,
            mul_comm]
      _ ≤ Real.exp B * (a - b) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr haB) (sub_nonneg.mpr hba)
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hstep hvu ((le_abs_self u).trans hu)
  · rw [abs_sub_comm, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hstep huv ((le_abs_self v).trans hv)

private lemma ruelleBranch_holder_bound {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (f : HolderContinuous m γ ℝ) (φ : HolderContinuous m γ 𝕜) (a : Fin m) :
    let B := ‖f.toContinuousMap‖
    let H := HolderContinuous.holderQuotSup f
    let u : ShiftSpace m → 𝕜 := fun x ↦ Real.exp (f (consShift a x)) • φ (consShift a x)
    Continuous u ∧ (∀ x, ‖u x‖ ≤ Real.exp B * ‖φ‖) ∧
      (∀ x y : ShiftSpace m, x ≠ y →
        ‖u x - u y‖ / shiftDist m x y ^ γ ≤ Real.exp B * (H + 1) * ‖φ‖) := by
  intro B H u
  refine ⟨(Real.continuous_exp.comp (f.continuous.comp (continuous_consShift m a))).smul
    (φ.continuous.comp (continuous_consShift m a)), fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (f.toContinuousMap.apply_le_norm _))
      (φ.norm_apply_le_norm _) (norm_nonneg _) (Real.exp_pos _).le
  · have hd_pos : 0 < shiftDist m x y ^ γ := Real.rpow_pos_of_pos (shiftDist_pos hxy) γ
    have h12 : (1 / 2 : ℝ) ^ γ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hγ0.le
    have hd_cons : shiftDist m (consShift a x) (consShift a y) ^ γ =
        (1 / 2 : ℝ) ^ γ * shiftDist m x y ^ γ := by
      rw [shiftDist_consShift, Real.mul_rpow (by norm_num) (shiftDist_nonneg m x y)]
    have hexp : |Real.exp (f (consShift a x)) - Real.exp (f (consShift a y))| ≤
        Real.exp B * (H * ((1 / 2 : ℝ) ^ γ * shiftDist m x y ^ γ)) := by
      calc |Real.exp (f (consShift a x)) - Real.exp (f (consShift a y))|
          ≤ Real.exp B * |f (consShift a x) - f (consShift a y)| :=
            abs_exp_sub_exp_le (f.toContinuousMap.norm_coe_le_norm _)
              (f.toContinuousMap.norm_coe_le_norm _)
        _ ≤ Real.exp B * (H * shiftDist m (consShift a x) (consShift a y) ^ γ) := by
            gcongr; simpa only [Real.norm_eq_abs] using
              f.norm_sub_le_holderQuotSup_mul (consShift a x) (consShift a y)
        _ = _ := by rw [hd_cons]
    have hφd : ‖φ (consShift a x) - φ (consShift a y)‖ ≤
        HolderContinuous.holderQuotSup φ * ((1 / 2 : ℝ) ^ γ * shiftDist m x y ^ γ) := by
      calc ‖φ (consShift a x) - φ (consShift a y)‖
          ≤ HolderContinuous.holderQuotSup φ * shiftDist m (consShift a x) (consShift a y) ^ γ :=
            φ.norm_sub_le_holderQuotSup_mul (consShift a x) (consShift a y)
        _ = _ := by rw [hd_cons]
    have hsplit : u x - u y =
        (Real.exp (f (consShift a x)) - Real.exp (f (consShift a y))) • φ (consShift a x) +
          Real.exp (f (consShift a y)) • (φ (consShift a x) - φ (consShift a y)) := by
      simp only [u, sub_smul, smul_sub]; abel
    rw [div_le_iff₀ hd_pos, hsplit]; have hH : 0 ≤ H := HolderContinuous.holderQuotSup_nonneg f
    have ht1 : ‖(Real.exp (f (consShift a x)) - Real.exp (f (consShift a y))) •
        φ (consShift a x)‖ ≤ Real.exp B * H * ‖φ‖ * shiftDist m x y ^ γ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.exp (f (consShift a x)) - Real.exp (f (consShift a y))| * ‖φ (consShift a x)‖
          ≤ Real.exp B * (H * ((1 / 2 : ℝ) ^ γ * shiftDist m x y ^ γ)) * ‖φ‖ :=
            mul_le_mul hexp (φ.norm_apply_le_norm _) (norm_nonneg _) (by positivity)
        _ ≤ Real.exp B * (H * (1 * shiftDist m x y ^ γ)) * ‖φ‖ := by
            gcongr
        _ = _ := by ring
    have ht2 : ‖Real.exp (f (consShift a y)) • (φ (consShift a x) - φ (consShift a y))‖ ≤
        Real.exp B * ‖φ‖ * shiftDist m x y ^ γ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (f (consShift a y)) * ‖φ (consShift a x) - φ (consShift a y)‖
          ≤ Real.exp B * (HolderContinuous.holderQuotSup φ *
              ((1 / 2 : ℝ) ^ γ * shiftDist m x y ^ γ)) :=
            mul_le_mul (Real.exp_le_exp.mpr (f.toContinuousMap.apply_le_norm _)) hφd
              (norm_nonneg _) (Real.exp_pos B).le
        _ ≤ Real.exp B * (‖φ‖ * (1 * shiftDist m x y ^ γ)) := by
            gcongr; exact φ.holderQuotSup_le_norm
        _ = _ := by ring
    calc ‖_ + _‖ ≤ _ := norm_add_le _ _
      _ ≤ Real.exp B * H * ‖φ‖ * shiftDist m x y ^ γ +
            Real.exp B * ‖φ‖ * shiftDist m x y ^ γ := add_le_add ht1 ht2
      _ = Real.exp B * (H + 1) * ‖φ‖ * shiftDist m x y ^ γ := by ring

private lemma ruelleOpHolder_quot_le {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (f : HolderContinuous m γ ℝ) (φ : HolderContinuous m γ 𝕜) {x y : ShiftSpace m}
    (hxy : x ≠ y) :
    ‖(∑ a : Fin m, Real.exp (f (consShift a x)) • φ (consShift a x)) -
        (∑ a : Fin m, Real.exp (f (consShift a y)) • φ (consShift a y))‖ /
        shiftDist m x y ^ γ ≤
      (m : ℝ) * Real.exp ‖f.toContinuousMap‖ * (HolderContinuous.holderQuotSup f + 1) * ‖φ‖ := by
  have hd_pos : 0 < shiftDist m x y ^ γ := Real.rpow_pos_of_pos (shiftDist_pos hxy) γ
  rw [← Finset.sum_sub_distrib, div_le_iff₀ hd_pos]
  calc ‖∑ a : Fin m, (Real.exp (f (consShift a x)) • φ (consShift a x) -
          Real.exp (f (consShift a y)) • φ (consShift a y))‖
      ≤ ∑ a : Fin m, ‖Real.exp (f (consShift a x)) • φ (consShift a x) -
          Real.exp (f (consShift a y)) • φ (consShift a y)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin m, Real.exp ‖f.toContinuousMap‖ *
          (HolderContinuous.holderQuotSup f + 1) * ‖φ‖ * shiftDist m x y ^ γ :=
        Finset.sum_le_sum fun a _ ↦
          (div_le_iff₀ hd_pos).mp ((ruelleBranch_holder_bound hγ0 f φ a).2.2 x y hxy)
    _ = _ := by simp [mul_assoc]

/-- Underlying $\gamma$-Hölder action of the Ruelle transfer operator $\mathscr{L}_f$ on
`HolderContinuous m γ 𝕜`. -/
noncomputable def ruelleOpHolderApply {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (f : HolderContinuous m γ ℝ) (φ : HolderContinuous m γ 𝕜) : HolderContinuous m γ 𝕜 :=
  ⟨⟨fun x ↦ ∑ a : Fin m, Real.exp (f (consShift a x)) • φ (consShift a x), by
    have hc : ∀ a : Fin m, Continuous fun x ↦ Real.exp (f (consShift a x)) • φ (consShift a x) :=
      fun a ↦ (ruelleBranch_holder_bound hγ0 f φ a).1
    fun_prop⟩,
    by exact ⟨(m : ℝ) * Real.exp ‖f.toContinuousMap‖ * (HolderContinuous.holderQuotSup f + 1) * ‖φ‖,
      by rintro _ ⟨x, y, hxy, rfl⟩; exact ruelleOpHolder_quot_le hγ0 f φ hxy⟩⟩

private lemma ruelleOpHolderApply_norm_le {m : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (f : HolderContinuous m γ ℝ) (φ : HolderContinuous m γ 𝕜) :
    ‖ruelleOpHolderApply hγ0 f φ‖ ≤
      (m : ℝ) * Real.exp ‖f.toContinuousMap‖ * (HolderContinuous.holderQuotSup f + 2) * ‖φ‖ := by
  have hH1 : 0 ≤ HolderContinuous.holderQuotSup f + 1 :=
    add_nonneg (HolderContinuous.holderQuotSup_nonneg f) zero_le_one
  have hC : 0 ≤ (m : ℝ) * Real.exp ‖f.toContinuousMap‖ * ‖φ‖ := by positivity
  have hQ : 0 ≤ (m : ℝ) * Real.exp ‖f.toContinuousMap‖ *
      (HolderContinuous.holderQuotSup f + 1) * ‖φ‖ := by positivity
  have hsup : ‖(ruelleOpHolderApply hγ0 f φ).toContinuousMap‖ ≤
      (m : ℝ) * Real.exp ‖f.toContinuousMap‖ * ‖φ‖ := by
    rw [ContinuousMap.norm_le _ hC]; intro x
    calc ‖∑ a : Fin m, Real.exp (f (consShift a x)) • φ (consShift a x)‖
        ≤ ∑ a : Fin m, ‖Real.exp (f (consShift a x)) • φ (consShift a x)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin m, Real.exp ‖f.toContinuousMap‖ * ‖φ‖ :=
          Finset.sum_le_sum fun a _ ↦ (ruelleBranch_holder_bound hγ0 f φ a).2.1 x
      _ = _ := by simp [mul_assoc]
  have hsemi : HolderContinuous.holderQuotSup (ruelleOpHolderApply hγ0 f φ) ≤
      (m : ℝ) * Real.exp ‖f.toContinuousMap‖ * (HolderContinuous.holderQuotSup f + 1) * ‖φ‖ :=
    HolderContinuous.holderQuotSup_le hQ fun x y hxy ↦ ruelleOpHolder_quot_le hγ0 f φ hxy
  rw [HolderContinuous.norm_def]
  linarith [show (m : ℝ) * Real.exp ‖f.toContinuousMap‖ * ‖φ‖ +
      (m : ℝ) * Real.exp ‖f.toContinuousMap‖ * (HolderContinuous.holderQuotSup f + 1) * ‖φ‖ =
      (m : ℝ) * Real.exp ‖f.toContinuousMap‖ * (HolderContinuous.holderQuotSup f + 2) * ‖φ‖ by
    ring]

/-- Bounded real-linear Ruelle transfer operator $\mathscr{L}_f : C^\gamma(\Omega_m, \mathbb{R})
\to C^\gamma(\Omega_m, \mathbb{R})$. -/
noncomputable def ruelleOpH (m : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (f : HolderContinuous m γ ℝ) :
    HolderContinuous m γ ℝ →L[ℝ] HolderContinuous m γ ℝ :=
  LinearMap.mkContinuous
    { toFun := ruelleOpHolderApply hγ0 f
      map_add' := fun φ₁ φ₂ ↦ HolderContinuous.ext fun x ↦ by
        simp only [ruelleOpHolderApply, HolderContinuous.coe_mk, ContinuousMap.coe_mk,
          HolderContinuous.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ HolderContinuous.ext fun x ↦ by
        simp only [ruelleOpHolderApply, HolderContinuous.coe_mk, ContinuousMap.coe_mk,
          HolderContinuous.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    ((m : ℝ) * Real.exp ‖f.toContinuousMap‖ * (HolderContinuous.holderQuotSup f + 2))
    (by exact ruelleOpHolderApply_norm_le hγ0 f)

@[simp] lemma ruelleOpH_apply (m : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (f φ : HolderContinuous m γ ℝ)
    (x : ShiftSpace m) : ruelleOpH m hγ0 f φ x = ruelleOp m f φ x := by
  simp only [ruelleOpH, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ruelleOpHolderApply, HolderContinuous.coe_mk, ContinuousMap.coe_mk, smul_eq_mul, ruelleOp_def]

lemma ruelleOpH_iterate_apply (m : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (f φ : HolderContinuous m γ ℝ)
    (n : ℕ) (x : ShiftSpace m) : ((ruelleOpH m hγ0 f)^[n] φ) x = (ruelleOp m f)^[n] φ x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ruelleOpH_apply,
      show ⇑((ruelleOpH m hγ0 f)^[k] φ) = (ruelleOp m f)^[k] φ from funext ih]

/-- Bounded complex-linear Ruelle transfer operator $\mathscr{L}_f : C^\gamma(\Omega_m, \mathbb{C})
\to C^\gamma(\Omega_m, \mathbb{C})$. -/
noncomputable def ruelleOpHC (m : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (f : HolderContinuous m γ ℝ) :
    HolderContinuous m γ ℂ →L[ℂ] HolderContinuous m γ ℂ :=
  LinearMap.mkContinuous
    { toFun := ruelleOpHolderApply hγ0 f
      map_add' := fun φ₁ φ₂ ↦ HolderContinuous.ext fun x ↦ by
        simp only [ruelleOpHolderApply, HolderContinuous.coe_mk, ContinuousMap.coe_mk,
          HolderContinuous.add_apply, Complex.real_smul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ HolderContinuous.ext fun x ↦ by
        simp only [ruelleOpHolderApply, HolderContinuous.coe_mk, ContinuousMap.coe_mk,
          HolderContinuous.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    ((m : ℝ) * Real.exp ‖f.toContinuousMap‖ * (HolderContinuous.holderQuotSup f + 2))
    (by exact ruelleOpHolderApply_norm_le hγ0 f)

@[simp] lemma ruelleOpHC_apply (m : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (f : HolderContinuous m γ ℝ)
    (φ : HolderContinuous m γ ℂ) (x : ShiftSpace m) :
    ruelleOpHC m hγ0 f φ x = ruelleOpComplex m f φ x := by
  simp only [ruelleOpHC, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ruelleOpHolderApply, HolderContinuous.coe_mk, ContinuousMap.coe_mk, Complex.real_smul,
    ruelleOpComplex]

lemma ruelleOpHC_toComplex (m : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (f g : HolderContinuous m γ ℝ) :
    ruelleOpHC m hγ0 f (HolderContinuous.toComplex g) =
      HolderContinuous.toComplex (ruelleOpH m hγ0 f g) :=
  HolderContinuous.ext fun x ↦ by
    rw [ruelleOpHC_apply, HolderContinuous.toComplex_apply, ruelleOpH_apply]
    exact ruelleOpComplex_ofReal m f g x

lemma ruelleOpHC_pow_toComplex (m : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (f g : HolderContinuous m γ ℝ)
    (n : ℕ) :
    (ruelleOpHC m hγ0 f ^ n) (HolderContinuous.toComplex g) =
      HolderContinuous.toComplex ((ruelleOpH m hγ0 f)^[n] g) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      Function.iterate_succ_apply', ruelleOpHC_toComplex]

end RuelleOperator

/-! ### 4. Random Potentials (Definition 1) -/

section RandomPotential

/-- A random potential on `ShiftSpace m` is a map `X : Ψ → ShiftSpace m → ℝ` such that
`ψ ↦ X ψ x` is measurable for every `x : ShiftSpace m`. -/
def IsRandomPotential (m : ℕ) {Ψ : Type*} [MeasurableSpace Ψ] (X : Ψ → ShiftSpace m → ℝ) : Prop :=
  ∀ x : ShiftSpace m, Measurable (fun ψ ↦ X ψ x)

@[simp, grind =] lemma isRandomPotential_iff {m : ℕ} {Ψ : Type*} [MeasurableSpace Ψ]
    {X : Ψ → ShiftSpace m → ℝ} :
    IsRandomPotential m X ↔ ∀ x : ShiftSpace m, Measurable (fun ψ ↦ X ψ x) := Iff.rfl

/-- A continuous random potential is a random potential `X` such that `x ↦ X ψ x` is
continuous for `P`-almost all `ψ ∈ Ψ`. -/
def IsContinuousRandomPotential (m : ℕ) {Ψ : Type*} [MeasurableSpace Ψ]
    (P : Measure Ψ) (X : Ψ → ShiftSpace m → ℝ) : Prop :=
  IsRandomPotential m X ∧ ∀ᵐ ψ ∂P, Continuous (X ψ)

@[simp, grind =] lemma isContinuousRandomPotential_iff {m : ℕ} {Ψ : Type*} [MeasurableSpace Ψ]
    {P : Measure Ψ} {X : Ψ → ShiftSpace m → ℝ} :
    IsContinuousRandomPotential m P X ↔ IsRandomPotential m X ∧ ∀ᵐ ψ ∂P, Continuous (X ψ) :=
  Iff.rfl

end RandomPotential

/-! ### 5. Theorem A: Ruelle–Perron–Frobenius Theorem for $\gamma$-Hölder Potentials -/

section RuellePerronFrobenius

private lemma integrable_continuous {α E : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] [CompactSpace α] [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ]
    (φ : C(α, E)) : Integrable φ μ :=
  φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

private lemma ruelleOpC_iterate_abs_le {m : ℕ} (f φ : C(ShiftSpace m, ℝ)) (n : ℕ)
    (x : ShiftSpace m) : |(ruelleOpC m f)^[n] φ x| ≤ ‖φ‖ * (ruelleOpC m f)^[n] 1 x := by
  induction n generalizing x with
  | zero => simpa using φ.norm_coe_le_norm x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ruelleOpC_apply,
      ruelleOpC_apply, ruelleOp_def, ruelleOp_def, Finset.mul_sum]
    calc |∑ a : Fin m, Real.exp (f (consShift a x)) * ((ruelleOpC m f)^[k] φ) (consShift a x)|
        ≤ ∑ a : Fin m, |Real.exp (f (consShift a x)) * ((ruelleOpC m f)^[k] φ) (consShift a x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, ‖φ‖ * (Real.exp (f (consShift a x)) *
            ((ruelleOpC m f)^[k] 1) (consShift a x)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (f (consShift a x)) * |((ruelleOpC m f)^[k] φ) (consShift a x)|
              ≤ Real.exp (f (consShift a x)) * (‖φ‖ * ((ruelleOpC m f)^[k] 1) (consShift a x)) :=
                mul_le_mul_of_nonneg_left (ih (consShift a x)) (Real.exp_pos _).le
            _ = _ := by ring

private lemma ruelleOpC_iterate_add {m : ℕ} (f φ₁ φ₂ : C(ShiftSpace m, ℝ)) (n : ℕ) :
    (ruelleOpC m f)^[n] (φ₁ + φ₂) = (ruelleOpC m f)^[n] φ₁ + (ruelleOpC m f)^[n] φ₂ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma ruelleOpC_iterate_smul {m : ℕ} (f : C(ShiftSpace m, ℝ)) (c : ℝ)
    (φ : C(ShiftSpace m, ℝ)) (n : ℕ) : (ruelleOpC m f)^[n] (c • φ) = c • (ruelleOpC m f)^[n] φ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private lemma ruelleOpC_iterate_mono {m : ℕ} (f : C(ShiftSpace m, ℝ))
    {φ₁ φ₂ : C(ShiftSpace m, ℝ)} (h : ∀ y, φ₁ y ≤ φ₂ y) (n : ℕ) (x : ShiftSpace m) :
    (ruelleOpC m f)^[n] φ₁ x ≤ (ruelleOpC m f)^[n] φ₂ x := by
  induction n generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ruelleOpC_apply,
      ruelleOpC_apply, ruelleOp_def, ruelleOp_def]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ih _) (Real.exp_pos _).le

private lemma ruelleOpC_iterate_one_bounds {m : ℕ} [NeZero m] {f h : C(ShiftSpace m, ℝ)}
    {lam : ℝ} (hlam : 0 < lam) (hpos : ∀ x, 0 < h x) (heig : ruelleOpC m f h = lam • h) :
    ∃ c₀ M : ℝ, 0 < c₀ ∧ 0 < M ∧ (∀ x, c₀ ≤ h x ∧ h x ≤ M) ∧
      ∀ n x, (c₀ / M) * lam ^ n ≤ (ruelleOpC m f)^[n] 1 x ∧
        (ruelleOpC m f)^[n] 1 x ≤ (M / c₀) * lam ^ n := by
  have hne : (Set.univ : Set (ShiftSpace m)).Nonempty := ⟨constZero m, mem_univ _⟩
  obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne h.continuous.continuousOn
  let c₀ := h x₀; have hc₀ : 0 < c₀ := hpos x₀
  let M := ‖h‖; have hM : 0 < M := hc₀.trans_le (h.apply_le_norm x₀)
  have hLn_h (n : ℕ) : (ruelleOpC m f)^[n] h = (lam ^ n) • h := by
    induction n with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, heig, smul_smul, pow_succ]
  refine ⟨c₀, M, hc₀, hM, fun x ↦ ⟨hmin (mem_univ x), h.apply_le_norm x⟩, fun n x ↦ ⟨?_, ?_⟩⟩
  · have hm := ruelleOpC_iterate_mono f (fun y ↦
      show ((M⁻¹ • h) : C(ShiftSpace m, ℝ)) y ≤ (1 : C(ShiftSpace m, ℝ)) y by
        rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply, inv_mul_eq_div,
          div_le_one hM]; exact h.apply_le_norm y) n x
    rw [ruelleOpC_iterate_smul, hLn_h n, ContinuousMap.smul_apply, smul_eq_mul] at hm
    have hlo : (c₀ / M) * lam ^ n ≤ M⁻¹ * (lam ^ n * h x) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmin (mem_univ x))
        (pow_nonneg hlam.le n)) (inv_nonneg.mpr hM.le)
      calc (c₀ / M) * lam ^ n = M⁻¹ * (lam ^ n * c₀) := by ring
        _ ≤ M⁻¹ * (lam ^ n * h x) := h1
    exact hlo.trans hm
  · have hm := ruelleOpC_iterate_mono f (fun y ↦
      show (1 : C(ShiftSpace m, ℝ)) y ≤ ((c₀⁻¹ • h) : C(ShiftSpace m, ℝ)) y by
        rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply, inv_mul_eq_div,
          one_le_div hc₀]; exact hmin (mem_univ y)) n x
    rw [ruelleOpC_iterate_smul, hLn_h n, ContinuousMap.smul_apply, smul_eq_mul] at hm
    calc (ruelleOpC m f)^[n] 1 x ≤ c₀⁻¹ * (lam ^ n * h x) := hm
      _ ≤ c₀⁻¹ * (lam ^ n * M) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h.apply_le_norm x) (pow_nonneg hlam.le n))
          (inv_nonneg.mpr hc₀.le)
      _ = (M / c₀) * lam ^ n := by ring

private lemma uniform_converge_of_rpf {m : ℕ} [NeZero m] {γ : ℝ} (hγ0 : 0 < γ)
    {f h : HolderContinuous m γ ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x, 0 < h x) (heig : ruelleOpH m hγ0 f h = lam • h)
    {ν : ProbabilityMeasure (ShiftSpace m)} {C θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hgap : ∀ g : HolderContinuous m γ ℝ, ∀ n : ℕ,
      ‖(lam⁻¹ ^ n) • ((ruelleOpH m hγ0 f)^[n] g) -
        (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h‖ ≤ C * θ ^ n * ‖g‖)
    (φ : C(ShiftSpace m, ℝ)) :
    Tendsto (fun n : ℕ ↦
      ‖(lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ) -
        (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap‖)
      atTop (𝓝 0) := by
  let fC : C(ShiftSpace m, ℝ) := f.toContinuousMap
  have heigC : ruelleOpC m fC h.toContinuousMap = lam • h.toContinuousMap :=
    ContinuousMap.ext fun x ↦ by
      have := DFunLike.congr_fun heig x; simpa [ruelleOpC_apply, ruelleOpH_apply, fC] using this
  obtain ⟨c₀, M, hc₀, hM, hhbds, h1bds⟩ := ruelleOpC_iterate_one_bounds hlam hpos heigC
  have hLn_bound (ψ : C(ShiftSpace m, ℝ)) (n : ℕ) :
      ‖(lam⁻¹ ^ n) • ((ruelleOpC m fC)^[n] ψ)‖ ≤ (M / c₀) * ‖ψ‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    rw [ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) n)]
    have hstep1 := mul_le_mul_of_nonneg_left (ruelleOpC_iterate_abs_le fC ψ n x)
      (pow_nonneg (inv_nonneg.mpr hlam.le) n)
    have hstep2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1bds n x).2
      (norm_nonneg ψ)) (pow_nonneg (inv_nonneg.mpr hlam.le) n)
    calc lam⁻¹ ^ n * |((ruelleOpC m fC)^[n] ψ) x|
        ≤ lam⁻¹ ^ n * (‖ψ‖ * (ruelleOpC m fC)^[n] 1 x) := hstep1
      _ ≤ lam⁻¹ ^ n * (‖ψ‖ * ((M / c₀) * lam ^ n)) := hstep2
      _ = (M / c₀) * ‖ψ‖ * (lam⁻¹ * lam) ^ n := by rw [mul_pow]; ring
      _ = (M / c₀) * ‖ψ‖ := by rw [inv_mul_cancel₀ hlam.ne', one_pow, mul_one]
  rw [Metric.tendsto_atTop]; intro ε hε
  let K := M / c₀ + M + 1; have hK : 0 < K := by positivity
  let δ := ε / (2 * K); have hδ : 0 < δ := by positivity
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) δ hδ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 2 : ℝ) < 1)
  let proj : ShiftSpace m → ShiftSpace m := fun x ↦
    ⟨fun k ↦ if k < N then x.1 k else 0, fun _ ↦ trivial⟩
  have hproj : ∀ x y : ShiftSpace m, Dynamics.OneSidedAgreesUpTo N x y → φ (proj x) = φ (proj y) :=
    fun x y hxy ↦ congrArg φ (Subtype.ext (funext fun k ↦
      if hk : k < N then by simp only [proj, hk, ↓reduceIte]; exact hxy k hk
      else by simp only [proj, hk, ↓reduceIte]))
  let g : HolderContinuous m γ ℝ := HolderContinuous.ofIsHolderOnShift
    (isHolderOnShift_of_locallyConstant hγ0 hproj ⟨‖φ‖, fun x ↦ φ.norm_coe_le_norm (proj x)⟩)
  have hdiff : ‖φ - g.toContinuousMap‖ ≤ δ := by
    rw [ContinuousMap.norm_le _ hδ.le]; intro x
    rw [ContinuousMap.sub_apply, HolderContinuous.coe_toContinuousMap,
      HolderContinuous.ofIsHolderOnShift_apply, Real.norm_eq_abs, ← Real.dist_eq]
    exact (huc ((shiftDist_lt_iff_oneSidedAgreesUpTo.mpr fun k hk ↦ by
      simp [proj, hk]).trans hN)).le
  have ht_g : Tendsto (fun n : ℕ ↦ C * θ ^ n * ‖g‖) atTop (𝓝 0) := by
    simpa [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1)).mul_const ‖g‖
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht_g (ε / 2) (half_pos hε)
  refine ⟨N₁, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let err₁ := (lam⁻¹ ^ n) • ((ruelleOpC m fC)^[n] (φ - g.toContinuousMap)) -
    (∫ y, (φ - g.toContinuousMap) y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap
  let err₂ := (lam⁻¹ ^ n) • ((ruelleOpC m fC)^[n] g.toContinuousMap) -
    (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap
  have hsplit : (lam⁻¹ ^ n) • ((ruelleOpC m fC)^[n] φ) -
      (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap = err₁ + err₂ := by
    have hint := integral_sub (integrable_continuous (ν : Measure (ShiftSpace m)) φ)
      (integrable_continuous (ν : Measure (ShiftSpace m)) g.toContinuousMap)
    have hint' : ∫ y, (φ - g.toContinuousMap) y ∂(ν : Measure (ShiftSpace m)) =
        ∫ y, φ y ∂(ν : Measure (ShiftSpace m)) - ∫ y, g y ∂(ν : Measure (ShiftSpace m)) := hint
    dsimp only [err₁, err₂]
    conv_lhs => rw [show φ = (φ - g.toContinuousMap) + g.toContinuousMap from
      (sub_add_cancel _ _).symm, ruelleOpC_iterate_add]
    rw [smul_add, hint', sub_smul]; abel_nf
  have herr₁ : ‖err₁‖ < ε / 2 := by
    have hnorm_int : |∫ y, (φ - g.toContinuousMap) y ∂(ν : Measure (ShiftSpace m))| ≤
        ‖φ - g.toContinuousMap‖ := by
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        MeasureTheory.norm_integral_le_of_norm_le_const (μ := (ν : Measure (ShiftSpace m)))
          (.of_forall fun y ↦ (φ - g.toContinuousMap).norm_coe_le_norm y)
    have hhM : ‖h.toContinuousMap‖ ≤ M := (ContinuousMap.norm_le _ hM.le).mpr fun x ↦ by
      rw [Real.norm_eq_abs, HolderContinuous.coe_toContinuousMap, abs_of_pos (hpos x)]
      exact (hhbds x).2
    have hle : ‖err₁‖ ≤ (M / c₀ + M) * δ := by
      dsimp only [err₁]
      calc ‖(lam⁻¹ ^ n) • ((ruelleOpC m fC)^[n] (φ - g.toContinuousMap)) -
              (∫ y, (φ - g.toContinuousMap) y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap‖
          ≤ ‖(lam⁻¹ ^ n) • ((ruelleOpC m fC)^[n] (φ - g.toContinuousMap))‖ +
              ‖(∫ y, (φ - g.toContinuousMap) y ∂(ν : Measure (ShiftSpace m))) •
                h.toContinuousMap‖ := norm_sub_le _ _
        _ ≤ (M / c₀) * ‖φ - g.toContinuousMap‖ +
              |∫ y, (φ - g.toContinuousMap) y ∂(ν : Measure (ShiftSpace m))| * M :=
            add_le_add (hLn_bound _ n) (by
              rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hhM (abs_nonneg _))
        _ ≤ (M / c₀) * δ + δ * M := add_le_add (mul_le_mul_of_nonneg_left hdiff (by positivity))
            (mul_le_mul_of_nonneg_right (hnorm_int.trans hdiff) hM.le)
        _ = (M / c₀ + M) * δ := by ring
    calc ‖err₁‖ ≤ (M / c₀ + M) * δ := hle
      _ < K * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε / 2 := by dsimp [δ]; field_simp [hK.ne']
  have herr₂ : ‖err₂‖ < ε / 2 := by
    have hC2 : ‖err₂‖ ≤ ‖(lam⁻¹ ^ n) • ((ruelleOpH m hγ0 f)^[n] g) -
        (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h‖ := by
      have htoC : err₂ = ((lam⁻¹ ^ n) • ((ruelleOpH m hγ0 f)^[n] g) -
            (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h).toContinuousMap :=
        ContinuousMap.ext fun x ↦ by
          simp only [err₂, fC, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
            ruelleOpC_iterate_apply, HolderContinuous.coe_toContinuousMap,
            HolderContinuous.sub_apply, HolderContinuous.smul_apply, ruelleOpH_iterate_apply]
      rw [htoC]; exact HolderContinuous.toContinuousMap_norm_le _
    have hC0 : 0 ≤ C := by
      have h1 := hgap (HolderContinuous.const m γ 1) 0
      simp only [pow_zero, one_smul, Function.iterate_zero_apply, mul_one,
        HolderContinuous.norm_const, norm_one] at h1
      exact (norm_nonneg _).trans h1
    have hN1n := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hC0 (pow_nonneg hθ0.le n))
      (norm_nonneg g))] at hN1n
    exact hC2.trans_lt ((hgap g n).trans_lt hN1n)
  change ‖(lam⁻¹ ^ n) • ((ruelleOpC m fC)^[n] φ) -
      (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap‖ < ε
  rw [hsplit]
  calc ‖err₁ + err₂‖ ≤ ‖err₁‖ + ‖err₂‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add herr₁ herr₂
    _ = ε := add_halves ε

private lemma unique_eigenmeasure_of_rpf {m : ℕ} {γ : ℝ}
    {f h : HolderContinuous m γ ℝ} {lam : ℝ} (hlam : 0 < lam)
    {ν : ProbabilityMeasure (ShiftSpace m)}
    (hconv : ∀ φ : C(ShiftSpace m, ℝ),
      Tendsto (fun n : ℕ ↦
        ‖(lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ) -
          (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap‖)
        atTop (𝓝 0))
    (μ : ProbabilityMeasure (ShiftSpace m))
    (hμ : ∀ φ : C(ShiftSpace m, ℝ),
      ∫ x, ruelleOpC m f φ x ∂(μ : Measure (ShiftSpace m)) =
        lam * ∫ x, φ x ∂(μ : Measure (ShiftSpace m))) :
    μ = ν := by
  have hμ_it (φ : C(ShiftSpace m, ℝ)) (n : ℕ) :
      ∫ x, ((lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ)) x ∂(μ : Measure (ShiftSpace m)) =
        ∫ x, φ x ∂(μ : Measure (ShiftSpace m)) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : (lam⁻¹ ^ (k + 1)) • ((ruelleOpC m f)^[k + 1] φ) =
          lam⁻¹ • ruelleOpC m f ((lam⁻¹ ^ k) • ((ruelleOpC m f)^[k] φ)) := by
        rw [Function.iterate_succ_apply', map_smul, smul_smul, pow_succ']
      rw [h1]
      change ∫ x, lam⁻¹ * ruelleOpC m f ((lam⁻¹ ^ k) • ((ruelleOpC m f)^[k] φ)) x
          ∂(μ : Measure (ShiftSpace m)) = _
      rw [integral_const_mul, hμ, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]; exact ih
  have hint_eq (φ : C(ShiftSpace m, ℝ)) :
      ∫ x, φ x ∂(μ : Measure (ShiftSpace m)) =
        (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) *
          ∫ x, h x ∂(μ : Measure (ShiftSpace m)) := by
    have hdiff_tendsto : Tendsto (fun n : ℕ ↦
        |∫ x, ((lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ) -
            (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap) x
            ∂(μ : Measure (ShiftSpace m))|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ by
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          MeasureTheory.norm_integral_le_of_norm_le_const (μ := (μ : Measure (ShiftSpace m)))
            (.of_forall fun x ↦ ((lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ) -
              (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap).norm_coe_le_norm x))
        (hconv φ)
    have hconst_seq (n : ℕ) :
        ∫ x, ((lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ) -
            (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap) x
            ∂(μ : Measure (ShiftSpace m)) =
          ∫ x, φ x ∂(μ : Measure (ShiftSpace m)) -
            (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) *
              ∫ x, h x ∂(μ : Measure (ShiftSpace m)) := by
      have hsub : ∫ x, ((lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ) -
            (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap) x
            ∂(μ : Measure (ShiftSpace m)) =
          ∫ x, ((lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ)) x ∂(μ : Measure (ShiftSpace m)) -
            ∫ x, ((∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap) x
              ∂(μ : Measure (ShiftSpace m)) :=
        integral_sub (integrable_continuous _ _) (integrable_continuous _ _)
      rw [hsub, hμ_it φ n]; congr 1
      change ∫ x, (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) * h x ∂(μ : Measure (ShiftSpace m)) = _
      rw [integral_const_mul]
    simp_rw [hconst_seq] at hdiff_tendsto
    have h0 := abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff_tendsto)
    linarith
  have hint_h : ∫ x, h x ∂(μ : Measure (ShiftSpace m)) = 1 := by
    have h1 := hint_eq 1
    simp only [ContinuousMap.one_apply, integral_const, probReal_univ, smul_eq_mul, mul_one,
      one_mul] at h1; exact h1.symm
  exact Subtype.ext (congrArg FiniteMeasure.toMeasure
    (MeasureTheory.FiniteMeasure.ext_of_forall_integral_eq
      (μ := μ.toFiniteMeasure) (ν := ν.toFiniteMeasure) fun φ ↦ by
        have hφ := hint_eq φ.toContinuousMap; rw [hint_h, mul_one] at hφ; exact hφ))

private lemma spectral_gap_of_rpf {m : ℕ} [NeZero m] {γ : ℝ} (hγ0 : 0 < γ)
    {f h : HolderContinuous m γ ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x, 0 < h x) (heig : ruelleOpH m hγ0 f h = lam • h)
    {ν : ProbabilityMeasure (ShiftSpace m)} (hint_h : ∫ x, h x ∂(ν : Measure (ShiftSpace m)) = 1)
    (hdual : ∀ φ : C(ShiftSpace m, ℝ),
      ∫ x, ruelleOpC m f φ x ∂(ν : Measure (ShiftSpace m)) =
        lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m)))
    {C θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hgap : ∀ g : HolderContinuous m γ ℝ, ∀ n : ℕ,
      ‖(lam⁻¹ ^ n) • ((ruelleOpH m hγ0 f)^[n] g) -
        (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h‖ ≤ C * θ ^ n * ‖g‖) :
    let L := ruelleOpHC m hγ0 f
    spectralRadius ℂ L = ENNReal.ofReal lam ∧
      (lam : ℂ) ∈ spectrum ℂ L ∧
      (∀ φ : HolderContinuous m γ ℂ, L φ = (lam : ℂ) • φ →
        ∃ c : ℂ, φ = c • HolderContinuous.toComplex h) ∧
      (∃ r : ℝ, 0 ≤ r ∧ r < lam ∧ ∀ z ∈ spectrum ℂ L, z ≠ (lam : ℂ) → ‖z‖ ≤ r) := by
  intro L; let E := HolderContinuous m γ ℂ
  have hnt : Nontrivial E := ⟨⟨HolderContinuous.const m γ 1, 0, fun h0 ↦ by
    have := DFunLike.congr_fun h0 (constZero m)
    rw [HolderContinuous.const_apply, HolderContinuous.zero_apply] at this; exact one_ne_zero this⟩⟩
  let Λ : StrongDual ℂ E :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ ∫ x, φ x ∂(ν : Measure (ShiftSpace m))
        map_add' := fun φ₁ φ₂ ↦ integral_add
          (integrable_continuous _ φ₁.toContinuousMap)
          (integrable_continuous _ φ₂.toContinuousMap)
        map_smul' := fun c φ ↦ by
          change ∫ x, c • φ x ∂(ν : Measure (ShiftSpace m)) =
            c • ∫ x, φ x ∂(ν : Measure (ShiftSpace m))
          exact integral_smul c (φ : ShiftSpace m → ℂ) }
      1
      (fun φ ↦ by
        change ‖∫ x, φ x ∂(ν : Measure (ShiftSpace m))‖ ≤ 1 * ‖φ‖; rw [one_mul]
        simpa only [probReal_univ, mul_one] using
          MeasureTheory.norm_integral_le_of_norm_le_const (μ := (ν : Measure (ShiftSpace m)))
            (.of_forall fun x ↦ φ.norm_apply_le_norm x))
  have hΛ_toComplex (g : HolderContinuous m γ ℝ) :
      Λ (HolderContinuous.toComplex g) = ((∫ x, g x ∂(ν : Measure (ShiftSpace m)) : ℝ) : ℂ) :=
    integral_ofReal
  have hΛ_h : Λ (HolderContinuous.toComplex h) = 1 := by
    rw [hΛ_toComplex, hint_h, Complex.ofReal_one]
  have hΛ_L (φ : E) : Λ (L φ) = (lam : ℂ) * Λ φ := by
    have hL_real (g : HolderContinuous m γ ℝ) :
        Λ (L (HolderContinuous.toComplex g)) = (lam : ℂ) * Λ (HolderContinuous.toComplex g) := by
      rw [ruelleOpHC_toComplex, hΛ_toComplex, hΛ_toComplex, ← Complex.ofReal_mul]
      congr 1; exact hdual g.toContinuousMap
    conv_lhs => rw [φ.eq_rePart_add_I_smul_imPart]
    conv_rhs => rw [φ.eq_rePart_add_I_smul_imPart]
    simp only [map_add, map_smul, smul_eq_mul, hL_real]; ring
  let P : E →L[ℂ] E := Λ.smulRight (HolderContinuous.toComplex h)
  let Q : E →L[ℂ] E := 1 - P
  let R : E →L[ℂ] E := L * Q
  have hPQ_add : P + Q = 1 := add_sub_cancel _ _
  have hPP : P * P = P := ContinuousLinearMap.ext fun φ ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change Λ (Λ φ • HolderContinuous.toComplex h) • HolderContinuous.toComplex h =
      Λ φ • HolderContinuous.toComplex h
    rw [map_smul, hΛ_h, smul_eq_mul, mul_one]
  have hPQ : P * Q = 0 := ContinuousLinearMap.ext fun φ ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
      map_sub, show P (P φ) = (P * P) φ from rfl, hPP, sub_self, zero_apply]
  have hLP : L * P = (lam : ℂ) • P := ContinuousLinearMap.ext fun φ ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change L (Λ φ • HolderContinuous.toComplex h) =
      (lam : ℂ) • (Λ φ • HolderContinuous.toComplex h)
    rw [map_smul, show L (HolderContinuous.toComplex h) =
        (lam : ℂ) • HolderContinuous.toComplex h from by
      rw [ruelleOpHC_toComplex, heig]
      exact HolderContinuous.ext fun x ↦ by simp [Complex.real_smul],
      smul_smul, smul_smul, mul_comm]
  have hPL : P * L = (lam : ℂ) • P := ContinuousLinearMap.ext fun φ ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change Λ (L φ) • HolderContinuous.toComplex h =
      (lam : ℂ) • (Λ φ • HolderContinuous.toComplex h)
    rw [hΛ_L, smul_smul]
  have hQQ : Q * Q = Q := by rw [show Q = 1 - P from rfl, mul_sub, mul_one,
    show (1 - P) * P = P - P * P from by rw [sub_mul, one_mul], hPP, sub_self, sub_zero]
  have hLQ_eq_QL : L * Q = Q * L := by
    rw [show Q = 1 - P from rfl, mul_sub, sub_mul, mul_one, one_mul, hLP, hPL]
  have hQR : Q * R = R := by rw [show R = L * Q from rfl, ← mul_assoc, ← hLQ_eq_QL, mul_assoc, hQQ]
  have hRQ : R * Q = R := by rw [show R = L * Q from rfl, mul_assoc, hQQ]
  have hLPow (n : ℕ) : (L ^ n) * P = ((lam : ℂ) ^ n) • P := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, hLP, smul_smul, pow_succ]
  have hRPow (n : ℕ) (hn : 1 ≤ n) : R ^ n = L ^ n - ((lam : ℂ) ^ n) • P := by
    have hQn : Q ^ n = Q := by
      induction n with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [pow_succ, ih hk, hQQ]
    rw [show R = L * Q from rfl, Commute.mul_pow hLQ_eq_QL, hQn,
      show Q = 1 - P from rfl, mul_sub, mul_one, hLPow n]
  have hR_bound : ∃ CR ≥ 0, ∀ n : ℕ, ‖R ^ n‖ ≤ CR * (lam * θ) ^ n := by
    have hC0 : 0 ≤ C := by
      have h1 := hgap (HolderContinuous.const m γ 1) 0
      simp only [pow_zero, one_smul, Function.iterate_zero_apply, mul_one,
        HolderContinuous.norm_const, norm_one] at h1
      exact (norm_nonneg _).trans h1
    refine ⟨max (2 * C) 1, zero_le_one.trans (le_max_right _ _), fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, mul_one]; exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
      have herr (g : HolderContinuous m γ ℝ) :
          ‖(L ^ n) (HolderContinuous.toComplex g) -
              ((lam : ℂ) ^ n) • P (HolderContinuous.toComplex g)‖ ≤ C * (lam * θ) ^ n * ‖g‖ := by
        have hvec : (L ^ n) (HolderContinuous.toComplex g) -
            ((lam : ℂ) ^ n) • P (HolderContinuous.toComplex g) =
            ((lam : ℂ) ^ n) • HolderContinuous.toComplex
              ((lam⁻¹ ^ n) • ((ruelleOpH m hγ0 f)^[n] g) -
                (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h) := by
          rw [ruelleOpHC_pow_toComplex]
          rw [show P (HolderContinuous.toComplex g) =
              Λ (HolderContinuous.toComplex g) • HolderContinuous.toComplex h from rfl,
            hΛ_toComplex, smul_smul]
          refine HolderContinuous.ext fun x ↦ ?_
          have hinv : (lam : ℂ) ^ n * ((lam⁻¹ ^ n : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hlam.ne',
              one_pow, Complex.ofReal_one]
          have hsubE : ∀ u v : E, (u - v) x = u x - v x := fun _ _ ↦ rfl
          have hsmulE : ∀ (c : ℂ) (u : E), (c • u) x = c * u x := fun _ _ ↦ rfl
          rw [hsubE, hsmulE, HolderContinuous.toComplex_apply, HolderContinuous.toComplex_apply,
            hsmulE, HolderContinuous.toComplex_apply, HolderContinuous.sub_apply,
            HolderContinuous.smul_apply, HolderContinuous.smul_apply, smul_eq_mul, smul_eq_mul,
            Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
          rw [mul_sub, ← mul_assoc ((lam : ℂ) ^ n), hinv, one_mul, mul_assoc]
        rw [hvec, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam.le,
          HolderContinuous.norm_toComplex]
        calc lam ^ n * ‖(lam⁻¹ ^ n) • ((ruelleOpH m hγ0 f)^[n] g) -
                (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h‖
            ≤ lam ^ n * (C * θ ^ n * ‖g‖) :=
              mul_le_mul_of_nonneg_left (hgap g n) (pow_nonneg hlam.le n)
          _ = C * (lam * θ) ^ n * ‖g‖ := by rw [mul_pow]; ring
      rw [hRPow n hn, sub_apply, smul_apply]
      have hsplit_R : (L ^ n) φ - ((lam : ℂ) ^ n) • P φ =
          ((L ^ n) (HolderContinuous.toComplex (HolderContinuous.rePart φ)) -
            ((lam : ℂ) ^ n) • P (HolderContinuous.toComplex (HolderContinuous.rePart φ))) +
          Complex.I • ((L ^ n) (HolderContinuous.toComplex (HolderContinuous.imPart φ)) -
            ((lam : ℂ) ^ n) • P (HolderContinuous.toComplex (HolderContinuous.imPart φ))) := by
        conv_lhs => rw [φ.eq_rePart_add_I_smul_imPart]
        simp only [map_add, map_smul, smul_sub]
        rw [smul_add, smul_comm ((lam : ℂ) ^ n) Complex.I]; abel_nf
      rw [hsplit_R]
      calc ‖_ + _‖ ≤ ‖_‖ + ‖Complex.I • _‖ := norm_add_le _ _
        _ ≤ C * (lam * θ) ^ n * ‖HolderContinuous.rePart φ‖ +
            C * (lam * θ) ^ n * ‖HolderContinuous.imPart φ‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]; exact add_le_add (herr _) (herr _)
        _ ≤ C * (lam * θ) ^ n * ‖φ‖ + C * (lam * θ) ^ n * ‖φ‖ := add_le_add
            (mul_le_mul_of_nonneg_left (HolderContinuous.norm_rePart_le φ) (by positivity))
            (mul_le_mul_of_nonneg_left (HolderContinuous.norm_imPart_le φ) (by positivity))
        _ = (2 * C) * (lam * θ) ^ n * ‖φ‖ := by ring
        _ ≤ max (2 * C) 1 * (lam * θ) ^ n * ‖φ‖ := by gcongr; exact le_max_left _ _
  obtain ⟨CR, _, hCR⟩ := hR_bound
  have hrad_R : spectralRadius ℂ R ≤ ENNReal.ofReal (lam * θ) := by
    rw [spectrum.spectralRadius_eq_gelfandRadius]
    exact ENNReal.ofReal_le_ofReal (gelfandRadius_le_of_bound (by positivity) hCR)
  have hres_R : ∀ z : ℂ, lam * θ < ‖z‖ → z ∈ resolventSet ℂ R := fun z hz ↦ by
    refine spectrum.mem_resolventSet_of_spectralRadius_lt (hrad_R.trans_lt ?_)
    have hnn : (lam * θ).toNNReal < ‖z‖₊ := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal (lam * θ) (by positivity), coe_nnNorm]; exact hz
    rw [← Real.coe_toNNReal (lam * θ) (by positivity), ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_lt_coe]
    exact hnn
  have hspec_sub : ∀ z ∈ spectrum ℂ L, z ≠ (lam : ℂ) → z ∈ spectrum ℂ R := by
    intro z hzL hzne; by_contra hzR; obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp hzR
    rw [Algebra.algebraMap_eq_smul_one] at hu
    let w : E →L[ℂ] E := ↑u⁻¹
    have huL : w * (z • 1 - R) = 1 := by rw [← hu]; exact Units.inv_mul u
    have huR : (z • 1 - R) * w = 1 := by rw [← hu]; exact Units.mul_inv u
    have hcommQ : (z • (1 : E →L[ℂ] E) - R) * Q = Q * (z • (1 : E →L[ℂ] E) - R) :=
      (Commute.sub_left (Commute.smul_left (Commute.one_left Q) z) (hRQ.trans hQR.symm)).eq
    have huQ : w * Q = Q * w := calc
      w * Q = w * Q * ((z • 1 - R) * w) := by rw [huR, mul_one]
      _ = w * (Q * (z • 1 - R)) * w := by simp only [mul_assoc]
      _ = (w * (z • 1 - R)) * Q * w := by rw [← hcommQ]; simp only [mul_assoc]
      _ = Q * w := by rw [huL, one_mul]
    have hLPz : (z • (1 : E →L[ℂ] E) - L) * P = (z - (lam : ℂ)) • P := by
      rw [sub_mul, Algebra.smul_mul_assoc, one_mul, hLP, sub_smul]
    have hPzL : P * (z • (1 : E →L[ℂ] E) - L) = (z - (lam : ℂ)) • P := by
      rw [mul_sub, Algebra.mul_smul_comm, mul_one, hPL, sub_smul]
    have hLQz : (z • (1 : E →L[ℂ] E) - L) * Q = (z • (1 : E →L[ℂ] E) - R) * Q := by
      rw [sub_mul, sub_mul, Algebra.smul_mul_assoc, one_mul, hRQ]
    have hQzL : Q * (z • (1 : E →L[ℂ] E) - L) = Q * (z • (1 : E →L[ℂ] E) - R) := by
      rw [mul_sub, mul_sub, Algebra.mul_smul_comm, mul_one, hLQ_eq_QL.symm, hQR]
    let v : E →L[ℂ] E := (z - (lam : ℂ))⁻¹ • P + w * Q
    have hv_left : v * (z • 1 - L) = 1 := by
      dsimp only [v]
      rw [add_mul, Algebra.smul_mul_assoc, hPzL, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hzne),
        one_smul, mul_assoc w Q (z • 1 - L), hQzL,
        ← mul_assoc w Q (z • 1 - R), huQ,
        mul_assoc Q w (z • 1 - R), huL, mul_one, hPQ_add]
    have hv_right : (z • 1 - L) * v = 1 := by
      dsimp only [v]
      rw [mul_add, Algebra.mul_smul_comm, hLPz, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hzne),
        one_smul, huQ, ← mul_assoc (z • 1 - L) Q w, hLQz,
        mul_assoc (z • 1 - R) Q w, ← huQ,
        ← mul_assoc (z • 1 - R) w Q, huR, one_mul, hPQ_add]
    exact (spectrum.mem_iff.mp hzL) ⟨⟨z • 1 - L, v, hv_right, hv_left⟩, rfl⟩
  have hlam_mem : (lam : ℂ) ∈ spectrum ℂ L := by
    rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]; intro hbij
    rw [Algebra.algebraMap_eq_smul_one] at hbij
    have hker : ((lam : ℂ) • (1 : E →L[ℂ] E) - L) (HolderContinuous.toComplex h) = 0 := by
      rw [sub_apply, smul_apply, one_apply_eq_self, ruelleOpHC_toComplex, heig,
        show HolderContinuous.toComplex (lam • h) = (lam : ℂ) • HolderContinuous.toComplex h from
          HolderContinuous.ext fun x ↦ by simp [Complex.real_smul], sub_self]
    have heq0 : HolderContinuous.toComplex h = 0 := hbij.1 (by rw [hker, map_zero])
    have hval := congrArg Complex.re (DFunLike.congr_fun heq0 (constZero m))
    simp only [HolderContinuous.toComplex_apply, Complex.ofReal_re, HolderContinuous.zero_apply,
      Complex.zero_re] at hval
    exact (hpos (constZero m)).ne' hval
  have hrad_L : spectralRadius ℂ L = ENNReal.ofReal lam := by
    rw [spectralRadius_eq_of_unital]; refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
    · by_cases hzl : z = (lam : ℂ)
      · subst hzl
        simp [ENNReal.ofReal, Real.toNNReal_of_nonneg hlam.le, Real.nnNorm_of_nonneg hlam.le]
      · have hz_norm : ‖z‖ ≤ lam * θ := by by_contra! hgt; exact hspec_sub z hz hzl (hres_R z hgt)
        have h1 : (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal ‖z‖ := by simp [ENNReal.ofReal]
        exact h1.trans (ENNReal.ofReal_le_ofReal (hz_norm.trans (by nlinarith)))
    · refine le_iSup₂_of_le (lam : ℂ) hlam_mem ?_
      simp [ENNReal.ofReal, Real.toNNReal_of_nonneg hlam.le, Real.nnNorm_of_nonneg hlam.le]
  have hsimple : ∀ φ : E, L φ = (lam : ℂ) • φ → ∃ c : ℂ, φ = c • HolderContinuous.toComplex h := by
    intro φ hφ
    have hlam_res : (lam : ℂ) ∈ resolventSet ℂ R :=
      hres_R (lam : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]; nlinarith)
    have hQ0 : ((lam : ℂ) • (1 : E →L[ℂ] E) - R) (Q φ) = 0 := by
      calc ((lam : ℂ) • (1 : E →L[ℂ] E) - R) (Q φ)
          = Q ((lam : ℂ) • φ) - (R * Q) φ := by
            rw [sub_apply, smul_apply, one_apply_eq_self, map_smul]; rfl
        _ = Q ((lam : ℂ) • φ) - (Q * L) φ := by
            rw [show R = L * Q from rfl, mul_assoc, hQQ, hLQ_eq_QL]
        _ = Q ((lam : ℂ) • φ - L φ) := by
            rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]
        _ = 0 := by rw [hφ, sub_self, map_zero]
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp
      (spectrum.mem_resolventSet_iff.mp hlam_res)).1
    rw [Algebra.algebraMap_eq_smul_one] at hinj
    have hQφ : Q φ = 0 := hinj (by rw [hQ0, map_zero])
    refine ⟨Λ φ, ?_⟩
    calc φ = (P + Q) φ := by rw [hPQ_add, one_apply_eq_self]
      _ = Λ φ • HolderContinuous.toComplex h := by change P φ + Q φ = _; rw [hQφ, add_zero]; rfl
  refine ⟨hrad_L, hlam_mem, hsimple, lam * ((θ + 1) / 2), by positivity, by nlinarith,
    fun z hz hzl ↦ ?_⟩
  have hz_le : ‖z‖ ≤ lam * θ := by by_contra! hgt; exact hspec_sub z hz hzl (hres_R z hgt)
  nlinarith

/-- Ruelle–Perron–Frobenius theorem on `ShiftSpace m` (`[NeZero m]`) for any $\gamma$-Hölder
potential `f : HolderContinuous m γ ℝ` (`γ > 0`), providing the simple maximal eigenvalue `lam`,
strictly positive $\gamma$-Hölder eigenfunction `h`, unique dual eigenprobability `ν`, complex
spectral gap, and uniform convergence of rescaled Ruelle iterates. -/
theorem ruellePerronFrobenius_holder (m : ℕ) [NeZero m] {γ : ℝ} (hγ0 : 0 < γ)
    (f : HolderContinuous m γ ℝ) :
    ∃ (lam : ℝ) (h : HolderContinuous m γ ℝ) (ν : ProbabilityMeasure (ShiftSpace m)),
      0 < lam ∧ (∀ x : ShiftSpace m, 0 < h x) ∧
      ∫ x, h x ∂(ν : Measure (ShiftSpace m)) = 1 ∧
      ruelleOpH m hγ0 f h = lam • h ∧
      (∀ φ : C(ShiftSpace m, ℝ),
        ∫ x, ruelleOpC m f φ x ∂(ν : Measure (ShiftSpace m)) =
          lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m))) ∧
      (∀ μ : ProbabilityMeasure (ShiftSpace m),
        (∀ φ : C(ShiftSpace m, ℝ),
          ∫ x, ruelleOpC m f φ x ∂(μ : Measure (ShiftSpace m)) =
            lam * ∫ x, φ x ∂(μ : Measure (ShiftSpace m))) → μ = ν) ∧
      spectralRadius ℂ (ruelleOpHC m hγ0 f) = ENNReal.ofReal lam ∧
      (lam : ℂ) ∈ spectrum ℂ (ruelleOpHC m hγ0 f) ∧
      (∀ φ : HolderContinuous m γ ℂ, ruelleOpHC m hγ0 f φ = (lam : ℂ) • φ →
        ∃ c : ℂ, φ = c • HolderContinuous.toComplex h) ∧
      (∃ r : ℝ, 0 ≤ r ∧ r < lam ∧
        ∀ z ∈ spectrum ℂ (ruelleOpHC m hγ0 f), z ≠ (lam : ℂ) → ‖z‖ ≤ r) ∧
      (∀ φ : C(ShiftSpace m, ℝ),
        Tendsto (fun n : ℕ ↦
          ‖(lam⁻¹ ^ n) • ((ruelleOpC m f)^[n] φ) -
            (∫ y, φ y ∂(ν : Measure (ShiftSpace m))) • h.toContinuousMap‖)
          atTop (𝓝 0)) := by
  let ρ : ℝ := (2 : ℝ) ^ (-γ)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two (-γ)
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨lam, h₀, m_eig, _, _, hRG⟩ := Dynamics.ruelle_perronFrobenius_gibbs_of_isPrimitive
    (Dynamics.isPrimitive_transitionMatrix_fullRel (A := Fin m)) hρ0 hρ1 (f.isOneSidedHolder hγ0)
  have hlam : 0 < lam := hRG.eigval_pos
  let h : HolderContinuous m γ ℝ := HolderContinuous.ofIsHolderOnShift
    ((isHolderOnShift_iff_isOneSidedHolder hγ0).mpr hRG.isOneSidedHolder_eigenfunc)
  let : IsProbabilityMeasure m_eig := hRG.isProbabilityMeasure_m
  let ν : ProbabilityMeasure (ShiftSpace m) := m_eig.toProbabilityMeasure
  have hint_h : ∫ x, h x ∂(ν : Measure (ShiftSpace m)) = 1 := hRG.integral_eigenfunc_m
  have heig : ruelleOpH m hγ0 f h = lam • h := HolderContinuous.ext fun x ↦ by
    rw [ruelleOpH_apply, ruelleOp_eq_sftTransferOp, HolderContinuous.smul_apply, smul_eq_mul]
    exact hRG.sftTransferOp_eigenfunc x
  have hdual : ∀ φ : C(ShiftSpace m, ℝ),
      ∫ x, ruelleOpC m f φ x ∂(ν : Measure (ShiftSpace m)) =
        lam * ∫ x, φ x ∂(ν : Measure (ShiftSpace m)) := fun φ ↦ by
    simp only [ruelleOpC_apply, ruelleOp_eq_sftTransferOp]
    exact hRG.integral_sftTransferOp_m φ φ.continuous.measurable ⟨‖φ‖, fun x ↦ φ.norm_coe_le_norm x⟩
  obtain ⟨C₀, _, θ, ⟨hθ0, hθ1⟩, hgap₀⟩ := hRG.spectral_gap
  have hgap : ∀ g : HolderContinuous m γ ℝ, ∀ n : ℕ,
      ‖(lam⁻¹ ^ n) • ((ruelleOpH m hγ0 f)^[n] g) -
        (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h‖ ≤ ((2 : ℝ) ^ γ * C₀) * θ ^ n * ‖g‖ := by
    intro g n; have hpt := hgap₀ g (g.isOneSidedHolder hγ0) n
    have hnorm_eq : Dynamics.oneSidedHolderNorm ρ
          (fun x ↦ lam⁻¹ ^ n * (Dynamics.sftTransferOp (Dynamics.FullRel (Fin m)) f)^[n] g x -
            (∫ y, g y ∂m_eig) * h₀ x) =
        Dynamics.oneSidedHolderNorm ρ ((lam⁻¹ ^ n) • ((ruelleOpH m hγ0 f)^[n] g) -
          (∫ y, g y ∂(ν : Measure (ShiftSpace m))) • h) := by
      congr 1; ext x
      simp only [HolderContinuous.sub_apply, HolderContinuous.smul_apply, smul_eq_mul,
        ruelleOpH_iterate_apply, ruelleOp_iterate_eq_sftTransferOp]; rfl
    rw [hnorm_eq] at hpt
    have hC₀ : 0 ≤ C₀ := by
      have h1 := hgap₀ (fun _ ↦ 1) (Dynamics.isOneSidedHolder_const hρ0 1) 0
      simp only [pow_zero, one_mul, Function.iterate_zero_apply] at h1
      have h1_pos : 0 < Dynamics.oneSidedHolderNorm ρ (fun _ : ShiftSpace m ↦ (1 : ℝ)) := by
        have hsup1 : 1 ≤ Dynamics.oneSidedSupNorm (fun _ : ShiftSpace m ↦ (1 : ℝ)) := by
          rw [Dynamics.oneSidedSupNorm_def]
          exact le_csSup ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩ ⟨constZero m, by simp⟩
        rw [Dynamics.oneSidedHolderNorm_def]
        linarith [Dynamics.oneSidedHolderSeminorm_nonneg hρ0 (fun _ : ShiftSpace m ↦ (1 : ℝ))]
      nlinarith [Dynamics.oneSidedHolderNorm_nonneg hρ0
        (fun x ↦ (1 : ℝ) - (∫ y, (1 : ℝ) ∂m_eig) * h₀ x)]
    calc ‖_‖ ≤ (2 : ℝ) ^ γ * Dynamics.oneSidedHolderNorm ρ _ :=
          HolderContinuous.norm_le_two_rpow_mul_oneSidedHolderNorm hγ0 _
      _ ≤ (2 : ℝ) ^ γ * (C₀ * θ ^ n * Dynamics.oneSidedHolderNorm ρ g) :=
          mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg zero_le_two γ)
      _ ≤ (2 : ℝ) ^ γ * (C₀ * θ ^ n * ‖g‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (HolderContinuous.oneSidedHolderNorm_le_norm hγ0 g)
            (mul_nonneg hC₀ (pow_nonneg hθ0.le n))) (Real.rpow_nonneg zero_le_two γ)
      _ = ((2 : ℝ) ^ γ * C₀) * θ ^ n * ‖g‖ := by ring
  have hconv := uniform_converge_of_rpf hγ0 hlam hRG.eigenfunc_pos heig hθ0 hθ1 hgap
  have huniq := unique_eigenmeasure_of_rpf hlam hconv
  obtain ⟨hrad, hmem, hsimple, hgap_spec⟩ :=
    spectral_gap_of_rpf hγ0 hlam hRG.eigenfunc_pos heig hint_h hdual hθ0 hθ1 hgap
  exact ⟨lam, h, ν, hlam, hRG.eigenfunc_pos, hint_h, heig, hdual, huniq, hrad, hmem, hsimple,
    hgap_spec, hconv⟩

/-- Binary specialization (`m = 2`) of `ruellePerronFrobenius_holder`. -/
theorem ruellePerronFrobenius_holder_binary {γ : ℝ} (hγ0 : 0 < γ)
    (f : HolderContinuous 2 γ ℝ) :
    ∃ (lam : ℝ) (h : HolderContinuous 2 γ ℝ) (ν : ProbabilityMeasure BinaryShiftSpace),
      0 < lam ∧ (∀ x : BinaryShiftSpace, 0 < h x) ∧
      ∫ x, h x ∂(ν : Measure BinaryShiftSpace) = 1 ∧
      ruelleOpH 2 hγ0 f h = lam • h ∧
      (∀ φ : C(BinaryShiftSpace, ℝ),
        ∫ x, ruelleOpC 2 f φ x ∂(ν : Measure BinaryShiftSpace) =
          lam * ∫ x, φ x ∂(ν : Measure BinaryShiftSpace)) ∧
      (∀ μ : ProbabilityMeasure BinaryShiftSpace,
        (∀ φ : C(BinaryShiftSpace, ℝ),
          ∫ x, ruelleOpC 2 f φ x ∂(μ : Measure BinaryShiftSpace) =
            lam * ∫ x, φ x ∂(μ : Measure BinaryShiftSpace)) → μ = ν) ∧
      spectralRadius ℂ (ruelleOpHC 2 hγ0 f) = ENNReal.ofReal lam ∧
      (lam : ℂ) ∈ spectrum ℂ (ruelleOpHC 2 hγ0 f) ∧
      (∀ φ : HolderContinuous 2 γ ℂ, ruelleOpHC 2 hγ0 f φ = (lam : ℂ) • φ →
        ∃ c : ℂ, φ = c • HolderContinuous.toComplex h) ∧
      (∃ r : ℝ, 0 ≤ r ∧ r < lam ∧
        ∀ z ∈ spectrum ℂ (ruelleOpHC 2 hγ0 f), z ≠ (lam : ℂ) → ‖z‖ ≤ r) ∧
      (∀ φ : C(BinaryShiftSpace, ℝ),
        Tendsto (fun n : ℕ ↦
          ‖(lam⁻¹ ^ n) • ((ruelleOpC 2 f)^[n] φ) -
            (∫ y, φ y ∂(ν : Measure BinaryShiftSpace)) • h.toContinuousMap‖)
          atTop (𝓝 0)) :=
  ruellePerronFrobenius_holder 2 hγ0 f

/-- Gelfand spectral radius identity `gelfandRadius (ruelleOpC m f) = lam`. -/
theorem gelfandRadius_ruelleOpC_eq_of_eig (m : ℕ) [NeZero m] {f h : C(ShiftSpace m, ℝ)}
    {lam : ℝ} (hlam : 0 < lam) (hpos : ∀ x, 0 < h x) (heig : ruelleOpC m f h = lam • h) :
    gelfandRadius (ruelleOpC m f) = lam := by
  obtain ⟨c₀, M, hc₀, hM, _, h1bds⟩ := ruelleOpC_iterate_one_bounds hlam hpos heig
  have hup_1 (n : ℕ) : ‖(ruelleOpC m f)^[n] 1‖ ≤ (M / c₀) * lam ^ n := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    have hnn : 0 ≤ (ruelleOpC m f)^[n] 1 x := by
      induction n generalizing x with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ruelleOpC_apply, ruelleOp_def]; exact
          Finset.sum_nonneg fun a _ ↦ mul_nonneg (Real.exp_pos _).le (ih _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact (h1bds n x).2
  have hpow_le (n : ℕ) : ‖ruelleOpC m f ^ n‖ ≤ (M / c₀) * lam ^ n :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ by
      rw [ruelleOpC_pow_apply]
      have hbd : ‖(ruelleOpC m f)^[n] φ‖ ≤ ‖φ‖ * ‖(ruelleOpC m f)^[n] 1‖ :=
        ContinuousMap.norm_le _ (by positivity) |>.mpr fun x ↦
          (ruelleOpC_iterate_abs_le f φ n x).trans (mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (by
              simpa [Real.norm_eq_abs] using ((ruelleOpC m f)^[n] 1).norm_coe_le_norm x))
            (norm_nonneg φ))
      calc ‖(ruelleOpC m f)^[n] φ‖ ≤ ‖φ‖ * ‖(ruelleOpC m f)^[n] 1‖ := hbd
        _ ≤ ‖φ‖ * ((M / c₀) * lam ^ n) := mul_le_mul_of_nonneg_left (hup_1 n) (norm_nonneg φ)
        _ = (M / c₀) * lam ^ n * ‖φ‖ := by ring
  refine le_antisymm (gelfandRadius_le_of_bound hlam.le hpow_le) ?_
  have ht_lo : Tendsto (fun n : ℕ ↦ ((c₀ / M) ^ (n : ℝ)⁻¹) * lam) atTop (𝓝 lam) := by
    simpa using (((Real.continuous_const_rpow (div_pos hc₀ hM).ne').tendsto' 0 1
      (Real.rpow_zero _)).comp tendsto_inv_atTop_nhds_zero_nat).mul_const lam
  refine le_of_tendsto_of_tendsto ht_lo (tendsto_gelfandRadius (ruelleOpC m f)) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hnorm1 : (c₀ / M) * lam ^ n ≤ ‖ruelleOpC m f ^ n‖ := by
    have hle := ContinuousLinearMap.le_opNorm (ruelleOpC m f ^ n) (1 : C(ShiftSpace m, ℝ))
    have h1 : ‖(1 : C(ShiftSpace m, ℝ))‖ = 1 := by
      have hne : Nonempty (ShiftSpace m) := ⟨constZero m⟩
      rw [ContinuousMap.norm_eq_iSup_norm]; simp
    rw [ruelleOpC_pow_apply, h1, mul_one] at hle
    exact ((h1bds n (constZero m)).1.trans (((ruelleOpC m f)^[n] 1).apply_le_norm _)).trans hle
  calc (c₀ / M) ^ (n : ℝ)⁻¹ * lam = ((c₀ / M) * lam ^ n) ^ (n : ℝ)⁻¹ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast hlam.le hn]
    _ ≤ ‖ruelleOpC m f ^ n‖ ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hnorm1 (by positivity)

/-! ### Benchmark Witnesses and Non-Vacuity Checks -/

/-- Zero-potential Ruelle operator benchmark on `ShiftSpace m` (`1 ≤ m`): `ruelleOp m 0 1 = m`. -/
theorem ruelleOp_zero_one (m : ℕ) (x : ShiftSpace m) :
    ruelleOp m 0 (fun _ ↦ 1) x = (m : ℝ) := by simp [ruelleOp_def]

/-- Non-constant `1/2`-Hölder potential witness on `BinaryShiftSpace` (`m = 2`). -/
noncomputable def binaryFirstCoordPotential : HolderContinuous 2 (1 / 2) ℝ :=
  HolderContinuous.ofIsHolderOnShift (isHolderOnShift_of_locallyConstant (m := 2) (γ := 1 / 2)
    (g := fun x : BinaryShiftSpace ↦ if (x.1 0).val = 0 then (1 : ℝ) else 0) (by norm_num)
    (fun x y hxy ↦ by have h0 : x.1 0 = y.1 0 := hxy 0 zero_lt_one; simp [h0])
    ⟨1, fun x ↦ by by_cases hx : (x.1 0).val = 0 <;> simp [hx]⟩)

theorem binaryFirstCoordPotential_nonconst :
    binaryFirstCoordPotential (constZero 2) ≠ binaryFirstCoordPotential (constOne 2) := by
  simp [binaryFirstCoordPotential]

theorem ruellePerronFrobenius_binaryFirstCoordPotential_nonvacuous :
    ∃ (lam : ℝ) (h : HolderContinuous 2 (1 / 2) ℝ) (_ν : ProbabilityMeasure BinaryShiftSpace),
      0 < lam ∧ ruelleOpH 2 (by norm_num) binaryFirstCoordPotential h = lam • h ∧
      (lam : ℂ) ∈ spectrum ℂ (ruelleOpHC 2 (by norm_num) binaryFirstCoordPotential) := by
  obtain ⟨lam, h, ν, hlam, _, _, heig, _, _, _, hspec, _, _, _⟩ :=
    ruellePerronFrobenius_holder_binary (by norm_num) binaryFirstCoordPotential
  exact ⟨lam, h, ν, hlam, heig, hspec⟩

/-- `m = 3` non-vacuity witness for `ruellePerronFrobenius_holder` on `ShiftSpace 3`. -/
theorem ruellePerronFrobenius_ternary_zero_witness :
    ∃ (lam : ℝ) (h : HolderContinuous 3 (1 / 2) ℝ) (_ν : ProbabilityMeasure (ShiftSpace 3)),
      0 < lam ∧ ruelleOpH 3 (by norm_num) 0 h = lam • h ∧
      gelfandRadius (ruelleOpC 3 0) = lam := by
  obtain ⟨lam, h, ν, hlam, hpos, _, heig, _, _, _, _, _, _, _⟩ :=
    ruellePerronFrobenius_holder 3 (by norm_num) (0 : HolderContinuous 3 (1 / 2) ℝ)
  have heigC : ruelleOpC 3 0 h.toContinuousMap = lam • h.toContinuousMap :=
    ContinuousMap.ext fun x ↦ by
      have := DFunLike.congr_fun heig x; simpa [ruelleOpC_apply, ruelleOpH_apply] using this
  exact ⟨lam, h, ν, hlam, heig, gelfandRadius_ruelleOpC_eq_of_eig 3 hlam hpos heigC⟩

/-- Negative witness: the point indicator at `constZero 2` is not `1/2`-Hölder. -/
theorem not_isHolderOnShift_point_constZero :
    ¬ IsHolderOnShift 2 (1 / 2) (Set.indicator {constZero 2} (fun _ ↦ (1 : ℝ))) := by
  intro h
  have hopen : IsOpen ((Set.indicator {constZero 2} (fun _ ↦ (1 : ℝ))) ⁻¹' Set.Ioi (1 / 2 : ℝ)) :=
    isOpen_Ioi.preimage h.continuous
  obtain ⟨ε, hε, hball⟩ := (isOpen_iff_shiftDist 2 _).mp hopen (constZero 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let y : BinaryShiftSpace := ⟨fun k ↦ if k < n then 0 else 1, fun _ ↦ trivial⟩
  have hy_mem : y ∈ (Set.indicator {constZero 2} (fun _ ↦ (1 : ℝ))) ⁻¹' Set.Ioi (1 / 2 : ℝ) :=
    hball y ((shiftDist_lt_iff_oneSidedAgreesUpTo.mpr fun k hk ↦ by
      simp [y, ite_eq_left hk]).trans hn)
  have hy_eq : y = constZero 2 := by
    by_contra hne
    simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne)] at hy_mem
    norm_num at hy_mem
  have hn_eq := congrArg (fun z : BinaryShiftSpace ↦ z.1 n) hy_eq; simp [y] at hn_eq

/-- Witness of a genuine `IsContinuousRandomPotential` on `BinaryShiftSpace` over `ℝ`. -/
theorem exists_nontrivial_isContinuousRandomPotential :
    ∃ X : ℝ → BinaryShiftSpace → ℝ,
      IsContinuousRandomPotential 2 (Measure.dirac (1 : ℝ)) X ∧
      X 1 (constZero 2) ≠ X 1 (constOne 2) := by
  refine ⟨fun ψ x ↦ ψ * (if x.1 0 = 0 then (1 : ℝ) else 0), ⟨fun x ↦ ?_, ?_⟩, by simp⟩
  · by_cases hx : x.1 0 = 0 <;> simp [hx, measurable_id']
  · filter_upwards with ψ
    refine continuous_const.mul ?_
    have hcl : IsClopen {x : BinaryShiftSpace | x.1 0 = 0} :=
      (isClopen_discrete {0}).preimage ((continuous_apply 0).comp continuous_subtype_val)
    have hfn : (fun x : BinaryShiftSpace ↦ if x.1 0 = 0 then (1 : ℝ) else 0) =
        Set.indicator {x : BinaryShiftSpace | x.1 0 = 0} (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x.1 0 = 0 <;> simp [Set.indicator, hx]
    rw [hfn]
    exact continuous_indicator (by rw [hcl.frontier_eq]; simp) continuousOn_const

end RuellePerronFrobenius

end Papers.arxiv_1603_00857
