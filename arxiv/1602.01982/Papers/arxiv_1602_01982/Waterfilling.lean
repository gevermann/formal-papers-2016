module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony V. Mampilly, Srikrishna Bhashyam,
   "On the Capacity of the Half-Duplex MIMO Gaussian Diamond Channel", arXiv:1602.01982 (v1),
   https://arxiv.org/abs/1602.01982. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Fiedler
public import Papers.arxiv_1602_01982.RateBounds
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Analysis.Matrix.SymmetricAdjoint
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Appendix Lemmas and One-Step Iterative Waterfilling Convergence

Formalization of Appendix Lemma 3, Appendix Lemma 4, and the one-step iterative waterfilling
sum-rate bound `C_sum - C'_MAC ≤ n / 2` (Eq. (14)) of Mampilly and Bhashyam (`arXiv:1602.01982v1`).

## Main declarations
- `prop1Fun`, `prop1_le`, `prop1_lt_of_zero_right`, `prop1_tendsto_atTop`, `prop1_sSup`:
  Appendix Lemma 3 (`sup_{x ≥ 0, y ≥ 0} (1 + 2x + 2y)/((1 + x/n)(1 + y/n)) = 2n`).
- `fiedler_det_add_le`, `fiedler_det_add_le_posSemidef`: Appendix Lemma 4 (Fiedler's upper
  determinant inequality).
- `Csum_sub_Cmac1'_lt`, `Csum_sub_Cmac2'_lt`, `Csum_sub_Cmac1'_le`, `Csum_sub_Cmac2'_le`:
  unconditional proof of the one-step iterative waterfilling bound `C_sum - C'_MAC ≤ n / 2` bits.

## Source correspondence
- Appendix Lemma 3 (`antony-isit16.tex`, lines 526–545, Eqs. (20)–(21)).
- Appendix Lemma 4 (`antony-isit16.tex`, lines 547–554).
- Section III.C (`antony-isit16.tex`, lines 416–425, Eq. (14)).
-/

namespace Papers.arxiv_1602_01982

open Matrix
open scoped MatrixOrder

public section

noncomputable section

/-! ### Appendix Lemma 3 (`prop1`) -/

/-- The two-variable rational function `f(x, y) = (1 + 2x + 2y) / ((1 + x/n)(1 + y/n))`. -/
def prop1Fun (n : ℕ) (x y : ℝ) : ℝ :=
  (1 + 2 * x + 2 * y) / ((1 + x / n) * (1 + y / n))

theorem prop1Fun_def (n : ℕ) (x y : ℝ) :
    prop1Fun n x y = (1 + 2 * x + 2 * y) / ((1 + x / n) * (1 + y / n)) := by
  unfold prop1Fun; rfl

/-- Upper bound `f(x, y) ≤ 2n` for `n ≥ 1` and `x, y ≥ 0`. -/
theorem prop1_le {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    prop1Fun n x y ≤ 2 * n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1x : 0 < 1 + x / n := by positivity
  have h1y : 0 < 1 + y / n := by positivity
  rw [prop1Fun_def, div_le_iff₀ (mul_pos h1x h1y)]
  have hexpand : 2 * (n : ℝ) * ((1 + x / n) * (1 + y / n)) - (1 + 2 * x + 2 * y) =
      (2 * (n : ℝ) - 1) + 2 * x * y / n := by
    field_simp
    ring
  have hdiff : 0 ≤ (2 * (n : ℝ) - 1) + 2 * x * y / n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hxy : 0 ≤ 2 * x * y / n := by positivity
    linarith
  linarith

/-- Strict upper bound `f(x, 0) < 2n` for `n ≥ 1` and `x ≥ 0`. -/
theorem prop1_lt_of_zero_right {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    prop1Fun n x 0 < 2 * n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1x : 0 < 1 + x / n := by positivity
  rw [prop1Fun_def]
  simp only [mul_zero, add_zero, zero_div, mul_one]
  rw [div_lt_iff₀ h1x]
  have hexpand : 2 * (n : ℝ) * (1 + x / n) - (1 + 2 * x) = 2 * (n : ℝ) - 1 := by
    field_simp
    ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Limit `lim_{x → ∞} f(x, 0) = 2n` for `n ≥ 1`. -/
theorem prop1_tendsto_atTop {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun x : ℝ ↦ prop1Fun n x 0) Filter.atTop (nhds (2 * n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : ∀ᶠ x : ℝ in Filter.atTop,
      (1 / x + 2) / (1 / x + 1 / n) = prop1Fun n x 0 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [prop1Fun_def]
    have hx_ne : x ≠ 0 := hx.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
    ring
  refine Filter.Tendsto.congr' heq ?_
  have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hnum : Filter.Tendsto (fun x : ℝ ↦ 1 / x + 2) Filter.atTop (nhds (0 + 2)) :=
    hinv.add tendsto_const_nhds
  have hden : Filter.Tendsto (fun x : ℝ ↦ 1 / x + 1 / (n : ℝ)) Filter.atTop (nhds (0 + 1 / n)) :=
    hinv.add tendsto_const_nhds
  have hlim : (0 + 2) / (0 + 1 / (n : ℝ)) = 2 * n := by
    field_simp
    ring
  rw [← hlim]
  exact hnum.div hden (by positivity)

/-- Appendix Lemma 3 (`prop1`): `sup_{x ≥ 0, y ≥ 0} f(x, y) = 2n` for `n ≥ 1`. -/
theorem prop1_sSup {n : ℕ} (hn : 1 ≤ n) :
    sSup {r | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ r = prop1Fun n x y} = 2 * n := by
  let S : Set ℝ := {r | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ r = prop1Fun n x y}
  have hne : S.Nonempty := ⟨prop1Fun n 0 0, 0, 0, le_rfl, le_rfl, rfl⟩
  have hle : sSup S ≤ 2 * n := by
    refine csSup_le hne ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact prop1_le hn hx hy
  have hge : 2 * (n : ℝ) ≤ sSup S := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hmem : ∀ᶠ x : ℝ in Filter.atTop, 2 * (n : ℝ) - ε < prop1Fun n x 0 :=
      (prop1_tendsto_atTop hn).eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨x, hxf, hx0⟩ := (hmem.and (Filter.eventually_ge_atTop (0 : ℝ))).exists
    have hbdd : BddAbove S := ⟨2 * n, by rintro _ ⟨a, b, ha, hb, rfl⟩; exact prop1_le hn ha hb⟩
    have hsup : prop1Fun n x 0 ≤ sSup S := le_csSup hbdd ⟨x, 0, hx0, le_rfl, rfl⟩
    linarith
  exact le_antisymm hle hge

/-! ### Appendix Lemma 4 (`fiedler`) -/

/-- Appendix Lemma 4 (`fiedler`): Fiedler's upper determinant inequality for real symmetric
matrices `C, D` whose smallest eigenvalues have nonnegative sum. -/
theorem fiedler_det_add_le {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) (hD : D.IsHermitian)
    (hc : ∀ h : 0 < n,
      0 ≤ hC.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, by simpa using Nat.sub_lt h zero_lt_one⟩ +
        hD.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, by simpa using Nat.sub_lt h zero_lt_one⟩) :
    (C + D).det ≤
      ∏ i : Fin n,
        (hC.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) +
          hD.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i).rev) := by
  have hc' : ∀ h : 0 < Fintype.card (Fin n),
      0 ≤ hC.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt h zero_lt_one⟩ +
        hD.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt h zero_lt_one⟩ := by
    intro h
    have hpos : 0 < n := by simpa using h
    exact hc hpos
  have hF := hC.det_add_le_prod_eigenvalues₀_add_rev_real hD hc'
  refine hF.trans_eq ?_
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  rw [← e.prod_comp]
  rfl

/-- Positive-semidefinite specialization of Fiedler's upper determinant inequality. -/
theorem fiedler_det_add_le_posSemidef {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (C + D).det ≤
      ∏ i : Fin n,
        (hC.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) +
          hD.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i).rev) :=
  fiedler_det_add_le hC.isHermitian hD.isHermitian fun _ ↦
    add_nonneg (hC.eigenvalues₀_nonneg _) (hD.eigenvalues₀_nonneg _)

/-! ### Spectral Helpers and One-Step Iterative Waterfilling Convergence -/

private lemma posSemidef_add_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (1 + A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · exact Matrix.IsHermitian.add Matrix.isHermitian_one hA.isHermitian
  · have hxpos : 0 < star x ⬝ᵥ x := by
      simpa [star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
    have hAx : 0 ≤ star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_nonneg x
    simpa [add_mulVec, dotProduct_add] using add_pos_of_pos_of_nonneg hxpos hAx

private lemma det_eq_prod_one_add_eigenvalues {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) (t : ℝ) :
    (1 + t • Z).det = ∏ i : Fin n, (1 + t * hZ.eigenvalues i) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hZ.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hZ.eigenvectorUnitary
  have hspec : Z = U * diagonal hZ.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hZ.spectral_theorem
  have h1 : U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U = 1 := by
    rw [Matrix.mul_one, hU]
  have h2 : U * (t • diagonal hZ.eigenvalues) * star U = t • Z := by
    calc U * (t • diagonal hZ.eigenvalues) * star U
        = t • (U * diagonal hZ.eigenvalues * star U) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = t • Z := by rw [← hspec]
  have hcomb : 1 + t • Z = U * diagonal (fun i ↦ 1 + t * hZ.eigenvalues i) * star U := by
    have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) + t • diagonal hZ.eigenvalues =
        diagonal (fun i ↦ 1 + t * hZ.eigenvalues i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc 1 + t • Z = U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U +
            U * (t • diagonal hZ.eigenvalues) * star U := by rw [h1, h2]
      _ = U * (1 + t • diagonal hZ.eigenvalues) * star U := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * diagonal (fun i ↦ 1 + t * hZ.eigenvalues i) * star U := by rw [hdiag]
  rw [hcomb, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc U.det * (∏ i, (1 + t * hZ.eigenvalues i)) * (star U).det
      = (U.det * (star U).det) * (∏ i, (1 + t * hZ.eigenvalues i)) := by ring
    _ = (U * star U).det * (∏ i, (1 + t * hZ.eigenvalues i)) := by rw [Matrix.det_mul]
    _ = ∏ i, (1 + t * hZ.eigenvalues i) := by rw [hU, Matrix.det_one, one_mul]

private lemma det_one_add_le_one_add_trace_div_pow {n : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    (1 + X).det ≤ (1 + X.trace / n) ^ n := by
  have hdet : (1 + X).det = ∏ i : Fin n, (1 + hX.isHermitian.eigenvalues i) := by
    simpa using det_eq_prod_one_add_eigenvalues hX.isHermitian 1
  have htr : X.trace = ∑ i : Fin n, hX.isHermitian.eigenvalues i := by
    simpa using hX.isHermitian.trace_eq_sum_eigenvalues
  have hnonneg : ∀ i : Fin n, 0 ≤ 1 + hX.isHermitian.eigenvalues i := fun i ↦
    add_nonneg zero_le_one (hX.eigenvalues_nonneg i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard : (∑ _i : Fin n, (1 : ℝ) / n) = 1 := by
    simp [Finset.sum_const, hn_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n ↦ (1 : ℝ) / n) (fun i ↦ 1 + hX.isHermitian.eigenvalues i)
    (fun _ _ ↦ by positivity) hcard (fun i _ ↦ hnonneg i)
  have hpow : (∏ i : Fin n, (1 + hX.isHermitian.eigenvalues i) ^ ((1 : ℝ) / n)) ^ n =
      ∏ i : Fin n, (1 + hX.isHermitian.eigenvalues i) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hnonneg i), one_div_mul_cancel hn_pos.ne',
      Real.rpow_one]
  have hrhs : ∑ i : Fin n, ((1 : ℝ) / n) * (1 + hX.isHermitian.eigenvalues i) =
      1 + X.trace / n := by
    calc ∑ i : Fin n, ((1 : ℝ) / n) * (1 + hX.isHermitian.eigenvalues i)
        = (∑ _i : Fin n, (1 : ℝ) / n) +
            ((1 : ℝ) / n) * ∑ i : Fin n, hX.isHermitian.eigenvalues i := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 + X.trace / n := by rw [hcard, htr]; ring
  rw [hdet, ← hpow]
  rw [hrhs] at hamgm
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hnonneg i) _) hamgm n

private lemma hasDerivAt_prod_one_add_mul {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∏ i ∈ s, (1 + t * a i)) (∑ i ∈ s, a i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert x s hxs ih =>
      have hx : HasDerivAt (fun t : ℝ ↦ 1 + t * a x) (a x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a x)).const_add (1 : ℝ)
      have hmul : HasDerivAt (fun t : ℝ ↦ (1 + t * a x) * ∏ i ∈ s, (1 + t * a i))
          (a x * (∏ i ∈ s, (1 + (0 : ℝ) * a i)) + (1 + (0 : ℝ) * a x) * ∑ i ∈ s, a i) 0 :=
        hx.mul ih
      simpa [Finset.prod_insert hxs, Finset.sum_insert hxs] using hmul

private lemma sqrt_posDef_and_inv_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    let S := CFC.sqrt M
    S.PosDef ∧ S * S = M ∧ S⁻¹ * S⁻¹ = M⁻¹ ∧ S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 := by
  dsimp only
  set S := CFC.sqrt M
  have hM0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM0
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hS_det : IsUnit S.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hM_det.ne_zero ?_
    rw [← hS_sq, Matrix.det_mul, h0, mul_zero]
  have hS_pd : S.PosDef := by
    rw [hS_psd.isHermitian.posDef_iff_eigenvalues_pos]
    intro i
    refine lt_of_le_of_ne (hS_psd.eigenvalues_nonneg i) (Ne.symm fun h0 ↦ ?_)
    have hdet0 : S.det = 0 := by
      rw [hS_psd.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
    exact hS_det.ne_zero hdet0
  have hmul1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hmul2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hinv_sq : S⁻¹ * S⁻¹ = M⁻¹ := by
    have hmul : (S⁻¹ * S⁻¹) * M = 1 := by
      calc (S⁻¹ * S⁻¹) * M = S⁻¹ * (S⁻¹ * (S * S)) := by rw [← hS_sq, Matrix.mul_assoc]
        _ = S⁻¹ * ((S⁻¹ * S) * S) := by rw [← Matrix.mul_assoc S⁻¹ S S]
        _ = S⁻¹ * (1 * S) := by rw [hmul2]
        _ = 1 := by rw [Matrix.one_mul, hmul2]
    exact (Matrix.inv_eq_left_inv hmul).symm
  exact ⟨hS_pd, hS_sq, hinv_sq, hmul1, hmul2⟩

private lemma trace_inv_one_add_mul_sub_nonpos {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {K1 Q1 : Matrix (Fin n) (Fin n) ℝ}
    (hK1 : K1 ∈ spectraplex n 1) (hK1_opt : mimoRateBits H K1 = mimoCapacity H 1)
    (hQ1 : Q1 ∈ spectraplex n 1) :
    let N := 1 + H * K1 * Hᵀ
    let A1 := H * K1 * Hᵀ
    let Astar := H * Q1 * Hᵀ
    (N⁻¹ * (Astar - A1)).trace ≤ 0 := by
  dsimp only
  set A1 := H * K1 * Hᵀ
  set N := 1 + A1
  set Astar := H * Q1 * Hᵀ
  have hK1_psd : K1.PosSemidef := (mem_spectraplex_iff.mp hK1).1
  have hK1_tr : K1.trace ≤ 1 := (mem_spectraplex_iff.mp hK1).2
  have hQ1_psd : Q1.PosSemidef := (mem_spectraplex_iff.mp hQ1).1
  have hQ1_tr : Q1.trace ≤ 1 := (mem_spectraplex_iff.mp hQ1).2
  have hA1 : A1.PosSemidef := by
    simpa [A1, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK1_psd.mul_mul_conjTranspose_same H
  have hN : N.PosDef := posSemidef_add_one hA1
  obtain ⟨hS1_pd, hS1_sq, hS1_inv, hS1_mul_inv, hinv_mul_S1⟩ := sqrt_posDef_and_inv_sq hN
  set S1 := CFC.sqrt N
  have hAstar_herm : Astar.IsHermitian := by
    have h : Astar.PosSemidef := by
      simpa [Astar, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hQ1_psd.mul_mul_conjTranspose_same H
    exact h.isHermitian
  set Z := S1⁻¹ * (Astar - A1) * S1⁻¹
  have hZ_herm : Z.IsHermitian := by
    have hdiff : (Astar - A1).IsHermitian := hAstar_herm.sub hA1.isHermitian
    have hS1inv_sym : S1⁻¹ᵀ = S1⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS1_pd.inv.isHermitian.eq
    simpa [Z, Matrix.conjTranspose_eq_transpose_of_trivial, hS1inv_sym] using
      Matrix.isHermitian_conjTranspose_mul_mul S1⁻¹ hdiff
  have hZ_det : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → (1 + t • Z).det ≤ 1 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    let Qt : Matrix (Fin n) (Fin n) ℝ := (1 - t) • K1 + t • Q1
    have hQt_psd : Qt.PosSemidef := (hK1_psd.smul ht1).add (hQ1_psd.smul ht0)
    have hQt_tr : Qt.trace ≤ 1 := by
      have htr : Qt.trace = (1 - t) * K1.trace + t * Q1.trace := by
        simp [Qt, Matrix.trace_add, Matrix.trace_smul]
      rw [htr]
      nlinarith
    have hQt_mem : Qt ∈ spectraplexOf (Fin n) 1 := mem_spectraplexOf_iff.mpr ⟨hQt_psd, hQt_tr⟩
    have hcap : mimoRateBits H Qt ≤ mimoRateBits H K1 := by
      have h1 := mimoRateBits_le_mimoCapacity H hQt_mem
      rwa [← hK1_opt] at h1
    have hdet_Qt : (1 + H * Qt * Hᵀ).det ≤ N.det := by
      rw [mimoRateBits_def, mimoRateBits_def] at hcap
      have hlog : Real.logb 2 (1 + H * Qt * Hᵀ).det ≤ Real.logb 2 N.det := by linarith
      by_contra! hlt
      have hlt_log := Real.logb_lt_logb (b := 2) (by norm_num) hN.det_pos hlt
      linarith
    have hQt_eq : 1 + H * Qt * Hᵀ = N + t • (Astar - A1) := by
      have hmul : H * Qt * Hᵀ = (1 - t) • A1 + t • Astar := by
        simp [Qt, A1, Astar, Matrix.mul_add, Matrix.add_mul]
      rw [hmul, sub_smul, one_smul]
      ext i j; simp [N]; ring
    have hconj : N + t • (Astar - A1) = S1 * (1 + t • Z) * S1 := by
      calc N + t • (Astar - A1)
          = S1 * S1 + t • ((S1 * S1⁻¹) * (Astar - A1) * (S1⁻¹ * S1)) := by
            rw [hS1_sq, hS1_mul_inv, hinv_mul_S1, Matrix.one_mul, Matrix.mul_one]
        _ = S1 * (1 : Matrix (Fin n) (Fin n) ℝ) * S1 + S1 * (t • Z) * S1 := by
            simp only [Z, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = S1 * (1 + t • Z) * S1 := by simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hQt_eq, hconj, Matrix.det_mul, Matrix.det_mul, mul_comm (S1.det * (1 + t • Z).det) S1.det,
      ← mul_assoc S1.det S1.det _, ← Matrix.det_mul S1 S1, hS1_sq] at hdet_Qt
    have hN_pos : 0 < N.det := hN.det_pos
    nlinarith
  let f : ℝ → ℝ := fun t ↦ ∏ i : Fin n, (1 + t * hZ_herm.eigenvalues i)
  have hf_eq : ∀ t : ℝ, (1 + t • Z).det = f t := fun t ↦ det_eq_prod_one_add_eigenvalues hZ_herm t
  have hf_deriv : HasDerivAt f (∑ i : Fin n, hZ_herm.eigenvalues i) 0 :=
    hasDerivAt_prod_one_add_mul Finset.univ hZ_herm.eigenvalues
  have htend : Filter.Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ * (f t - f 0)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : Fin n, hZ_herm.eigenvalues i)) := by
    simpa [sub_zero, zero_add, smul_eq_mul] using hf_deriv.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (t - 0)⁻¹ * (f t - f 0) ≤ 0 := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      refine mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hIoo] with t ht
    have hft : f t ≤ 1 := by rw [← hf_eq]; exact hZ_det t ⟨ht.1, ht.2.le⟩
    have hf0 : f 0 = 1 := by simp [f]
    rw [sub_zero, hf0]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hft)
  have hsum_nonpos : ∑ i : Fin n, hZ_herm.eigenvalues i ≤ 0 :=
    le_of_tendsto_of_tendsto htend tendsto_const_nhds hev
  have htr_eq : (N⁻¹ * (Astar - A1)).trace = ∑ i : Fin n, hZ_herm.eigenvalues i := by
    calc (N⁻¹ * (Astar - A1)).trace = ((S1⁻¹ * S1⁻¹) * (Astar - A1)).trace := by rw [hS1_inv]
      _ = (S1⁻¹ * (S1⁻¹ * (Astar - A1))).trace := by rw [Matrix.mul_assoc]
      _ = ((S1⁻¹ * (Astar - A1)) * S1⁻¹).trace :=
          Matrix.trace_mul_comm S1⁻¹ (S1⁻¹ * (Astar - A1))
      _ = Z.trace := rfl
      _ = ∑ i : Fin n, hZ_herm.eigenvalues i := by simpa using hZ_herm.trace_eq_sum_eigenvalues
  rw [htr_eq]
  exact hsum_nonpos

private lemma oneStep_waterfill_gap_lt {n : ℕ} (hn : 1 ≤ n)
    (H1 H2 : Matrix (Fin n) (Fin n) ℝ)
    {K1 Q1star Q2star K2' : Matrix (Fin n) (Fin n) ℝ}
    (hK1 : K1 ∈ spectraplex n 1) (hK1_opt : mimoRateBits H1 K1 = mimoCapacity H1 1)
    (hQ1star : Q1star ∈ spectraplex n 1) (hQ2star : Q2star ∈ spectraplex n 1)
    (hK2'_max : (1 / 2) * Real.logb 2 (1 + H1 * K1 * H1ᵀ + H2 * Q2star * H2ᵀ).det ≤
      (1 / 2) * Real.logb 2 (1 + H1 * K1 * H1ᵀ + H2 * K2' * H2ᵀ).det) :
    (1 / 2) * Real.logb 2 (1 + H1 * Q1star * H1ᵀ + H2 * Q2star * H2ᵀ).det -
      (1 / 2) * Real.logb 2 (1 + H1 * K1 * H1ᵀ + H2 * K2' * H2ᵀ).det <
      (n : ℝ) / 2 := by
  set A1 := H1 * K1 * H1ᵀ
  set Astar := H1 * Q1star * H1ᵀ
  set Bstar := H2 * Q2star * H2ᵀ
  set N := 1 + A1
  set M := 1 + A1 + Bstar
  have hK1_psd : K1.PosSemidef := (mem_spectraplex_iff.mp hK1).1
  have hQ1_psd : Q1star.PosSemidef := (mem_spectraplex_iff.mp hQ1star).1
  have hQ2_psd : Q2star.PosSemidef := (mem_spectraplex_iff.mp hQ2star).1
  have hA1 : A1.PosSemidef := by
    simpa [A1, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK1_psd.mul_mul_conjTranspose_same H1
  have hAstar : Astar.PosSemidef := by
    simpa [Astar, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ1_psd.mul_mul_conjTranspose_same H1
  have hBstar : Bstar.PosSemidef := by
    simpa [Bstar, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ2_psd.mul_mul_conjTranspose_same H2
  have hN : N.PosDef := posSemidef_add_one hA1
  have hM : M.PosDef := by
    simpa [M, add_assoc] using posSemidef_add_one (hA1.add hBstar)
  obtain ⟨hSM_pd, hSM_sq, hSM_inv, hSM_mul_inv, hinv_mul_SM⟩ := sqrt_posDef_and_inv_sq hM
  set SM := CFC.sqrt M
  set X := SM⁻¹ * Astar * SM⁻¹
  have hSMinv_sym : SM⁻¹ᵀ = SM⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSM_pd.inv.isHermitian.eq
  have hX_psd : X.PosSemidef := by
    simpa [X, Matrix.conjTranspose_eq_transpose_of_trivial, hSMinv_sym] using
      hAstar.mul_mul_conjTranspose_same SM⁻¹
  have hMA_det : (1 + Astar + Bstar).det ≤ M.det * (1 + X).det := by
    have hle : 1 + (Astar + Bstar) ≤ M + Astar := by
      rw [Matrix.le_iff]
      have hdiff : (M + Astar) - (1 + (Astar + Bstar)) = A1 := by
        ext i j; simp [M]; ring
      rw [hdiff]
      exact hA1
    have hdet1 : (1 + Astar + Bstar).det ≤ (M + Astar).det := by
      have h1 := (posSemidef_add_one (hAstar.add hBstar)).posSemidef.det_le_det hle
      simpa [add_assoc] using h1
    have hconj : M + Astar = SM * (1 + X) * SM := by
      calc M + Astar = SM * SM + (SM * SM⁻¹) * Astar * (SM⁻¹ * SM) := by
            rw [hSM_sq, hSM_mul_inv, hinv_mul_SM, Matrix.one_mul, Matrix.mul_one]
        _ = SM * (1 : Matrix (Fin n) (Fin n) ℝ) * SM + SM * X * SM := by
            simp only [X, Matrix.mul_one, Matrix.mul_assoc]
        _ = SM * (1 + X) * SM := by simp only [Matrix.mul_add, Matrix.add_mul]
    have hdet2 : (M + Astar).det = M.det * (1 + X).det := by
      rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm (SM.det * (1 + X).det) SM.det,
        ← mul_assoc SM.det SM.det _, ← Matrix.det_mul SM SM, hSM_sq]
    linarith
  have hX_tr : X.trace < n := by
    have hX_tr_eq : X.trace = (M⁻¹ * Astar).trace := by
      calc X.trace = (SM⁻¹ * (Astar * SM⁻¹)).trace := by simp only [X, Matrix.mul_assoc]
        _ = ((Astar * SM⁻¹) * SM⁻¹).trace := Matrix.trace_mul_comm SM⁻¹ (Astar * SM⁻¹)
        _ = (Astar * (SM⁻¹ * SM⁻¹)).trace := by rw [Matrix.mul_assoc]
        _ = (Astar * M⁻¹).trace := by rw [hSM_inv]
        _ = (M⁻¹ * Astar).trace := Matrix.trace_mul_comm Astar M⁻¹
    have hM_le_N : M⁻¹ ≤ N⁻¹ := hN.inv_le_inv (by
      rw [Matrix.le_iff]
      have hdiff : M - N = Bstar := by ext i j; simp [M, N]
      rw [hdiff]
      exact hBstar)
    have hinv_diff_psd : (N⁻¹ - M⁻¹).PosSemidef := Matrix.le_iff.mp hM_le_N
    have hMA_le_NA : (M⁻¹ * Astar).trace ≤ (N⁻¹ * Astar).trace := by
      have hprod_nn : 0 ≤ ((N⁻¹ - M⁻¹) * Astar).trace := by
        have heq := hAstar.trace_sqrt_mul_mul_sqrt (N⁻¹ - M⁻¹)
        rw [← heq]
        have h1 : (CFC.sqrt Astar * (N⁻¹ - M⁻¹) * (CFC.sqrt Astar)ᴴ).PosSemidef :=
          hinv_diff_psd.mul_mul_conjTranspose_same (CFC.sqrt Astar)
        have hsqrt_sym : (CFC.sqrt Astar)ᴴ = CFC.sqrt Astar := by
          have hs_psd : (CFC.sqrt Astar).PosSemidef :=
            Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Astar)
          exact hs_psd.isHermitian.eq
        rw [hsqrt_sym] at h1
        exact h1.trace_nonneg
      have hsub : ((N⁻¹ - M⁻¹) * Astar).trace = (N⁻¹ * Astar).trace - (M⁻¹ * Astar).trace := by
        simp [Matrix.sub_mul, Matrix.trace_sub]
      linarith
    have hKKT : (N⁻¹ * (Astar - A1)).trace ≤ 0 :=
      trace_inv_one_add_mul_sub_nonpos H1 hK1 hK1_opt hQ1star
    have hNA_le_NA1 : (N⁻¹ * Astar).trace ≤ (N⁻¹ * A1).trace := by
      have hsub : (N⁻¹ * (Astar - A1)).trace = (N⁻¹ * Astar).trace - (N⁻¹ * A1).trace := by
        simp [Matrix.mul_sub, Matrix.trace_sub]
      linarith
    have hNA1_eq : (N⁻¹ * A1).trace = (n : ℝ) - N⁻¹.trace := by
      have hN_mul : N⁻¹ * N = 1 :=
        Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit)
      have hA1_eq : A1 = N - 1 := by ext i j; simp [N]
      calc (N⁻¹ * A1).trace = (N⁻¹ * N - N⁻¹).trace := by
            rw [hA1_eq, Matrix.mul_sub, Matrix.mul_one]
        _ = (1 - N⁻¹).trace := by rw [hN_mul]
        _ = (1 : Matrix (Fin n) (Fin n) ℝ).trace - N⁻¹.trace := Matrix.trace_sub _ _
        _ = (n : ℝ) - N⁻¹.trace := by simp [Matrix.trace]
    have hNinv_pos : 0 < N⁻¹.trace := by
      have hpos : ∀ i : Fin n, 0 < N⁻¹ i i := fun i ↦ hN.inv.diag_pos
      exact Finset.sum_pos (fun i _ ↦ hpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    linarith
  have h1X_lt : (1 + X).det < (2 : ℝ) ^ n := by
    have h1 := det_one_add_le_one_add_trace_div_pow hn hX_psd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hbase : 1 + X.trace / n < 2 := by
      have hdiv : X.trace / n < 1 := (div_lt_one hn_pos).mpr hX_tr
      linarith
    have hnn : 0 ≤ 1 + X.trace / n := by
      have htr0 : 0 ≤ X.trace := hX_psd.trace_nonneg
      positivity
    exact h1.trans_lt (pow_lt_pow_left₀ hbase hnn (Nat.ne_of_gt hn))
  have hdet_full_lt : (1 + Astar + Bstar).det < M.det * (2 : ℝ) ^ n :=
    hMA_det.trans_lt (mul_lt_mul_of_pos_left h1X_lt hM.det_pos)
  have hpos_lhs : 0 < (1 + Astar + Bstar).det := by
    simpa [add_assoc] using (posSemidef_add_one (hAstar.add hBstar)).det_pos
  have hlog_lt : Real.logb 2 (1 + Astar + Bstar).det < Real.logb 2 M.det + n := by
    have h1 : Real.logb 2 (1 + Astar + Bstar).det < Real.logb 2 (M.det * (2 : ℝ) ^ n) :=
      Real.logb_lt_logb (b := 2) (by norm_num) hpos_lhs hdet_full_lt
    have h2 : Real.logb 2 (M.det * (2 : ℝ) ^ n) = Real.logb 2 M.det + n := by
      rw [Real.logb_mul hM.det_pos.ne' (pow_ne_zero n (by norm_num)),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    linarith
  linarith

/-- Strict one-step iterative waterfilling bound for `(K₁₃, K'₂₃)` when `n ≥ 1`. -/
theorem Csum_sub_Cmac1'_lt {n : ℕ} (hn : 1 ≤ n) (ch : DiamondChannel n) :
    Csum ch - Cmac1' ch < (n : ℝ) / 2 := by
  obtain ⟨Q1star, hQ1star, Q2star, hQ2star, hCsum, _⟩ := exists_optimalMacCov ch
  have hK13_opt : mimoRateBits ch.H13 (K13 ch) = mimoCapacity ch.H13 1 := by
    rw [K13_rate_eq ch, C13_def]
  have hK2' : (1 / 2) * Real.logb 2
      (1 + ch.H13 * K13 ch * ch.H13ᵀ + ch.H23 * Q2star * ch.H23ᵀ).det ≤
      (1 / 2) * Real.logb 2
        (1 + ch.H13 * K13 ch * ch.H13ᵀ + ch.H23 * K23' ch * ch.H23ᵀ).det := by
    have h := macSumRate_le_K23' ch hQ2star
    rwa [macSumRate_def, macSumRate_def] at h
  have hgap := oneStep_waterfill_gap_lt hn ch.H13 ch.H23
    (K13_mem_spectraplex ch) hK13_opt hQ1star hQ2star hK2'
  have h1 : Csum ch = (1 / 2) * Real.logb 2
      (1 + ch.H13 * Q1star * ch.H13ᵀ + ch.H23 * Q2star * ch.H23ᵀ).det := by
    rw [← hCsum, macSumRate_def]
  have h2 : Cmac1' ch = (1 / 2) * Real.logb 2
      (1 + ch.H13 * K13 ch * ch.H13ᵀ + ch.H23 * K23' ch * ch.H23ᵀ).det := by
    rw [Cmac1'_def, macSumRate_def]
  linarith

/-- Non-strict one-step iterative waterfilling bound for `(K₁₃, K'₂₃)` for all `n : ℕ`. -/
theorem Csum_sub_Cmac1'_le {n : ℕ} (ch : DiamondChannel n) :
    Csum ch - Cmac1' ch ≤ (n : ℝ) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC1 : Csum ch = 0 := by
      obtain ⟨Q1, _, Q2, _, heq, _⟩ := exists_optimalMacCov ch
      rw [← heq, macSumRate_def, Matrix.det_isEmpty, Real.logb_one, mul_zero]
    have hC2 : Cmac1' ch = 0 := by
      rw [Cmac1'_def, macSumRate_def, Matrix.det_isEmpty, Real.logb_one, mul_zero]
    simp [hC1, hC2]
  · exact (Csum_sub_Cmac1'_lt hn ch).le

/-- Strict one-step iterative waterfilling bound for `(K'₁₃, K₂₃)` when `n ≥ 1`. -/
theorem Csum_sub_Cmac2'_lt {n : ℕ} (hn : 1 ≤ n) (ch : DiamondChannel n) :
    Csum ch - Cmac2' ch < (n : ℝ) / 2 := by
  obtain ⟨Q1star, hQ1star, Q2star, hQ2star, hCsum, _⟩ := exists_optimalMacCov ch
  have hK23_opt : mimoRateBits ch.H23 (K23 ch) = mimoCapacity ch.H23 1 := by
    rw [K23_rate_eq ch, C23_def]
  have hswap_mat : ∀ A B : Matrix (Fin n) (Fin n) ℝ, 1 + A + B = 1 + B + A := fun A B ↦ by
    rw [add_assoc, add_comm A B, ← add_assoc]
  have hK1' : (1 / 2) * Real.logb 2
      (1 + ch.H23 * K23 ch * ch.H23ᵀ + ch.H13 * Q1star * ch.H13ᵀ).det ≤
      (1 / 2) * Real.logb 2
        (1 + ch.H23 * K23 ch * ch.H23ᵀ + ch.H13 * K13' ch * ch.H13ᵀ).det := by
    have h := macSumRate_le_K13' ch hQ1star
    rw [macSumRate_def, macSumRate_def, hswap_mat (ch.H13 * Q1star * ch.H13ᵀ),
      hswap_mat (ch.H13 * K13' ch * ch.H13ᵀ)] at h
    exact h
  have hgap := oneStep_waterfill_gap_lt hn ch.H23 ch.H13
    (K23_mem_spectraplex ch) hK23_opt hQ2star hQ1star hK1'
  have h1 : Csum ch = (1 / 2) * Real.logb 2
      (1 + ch.H23 * Q2star * ch.H23ᵀ + ch.H13 * Q1star * ch.H13ᵀ).det := by
    rw [← hCsum, macSumRate_def, hswap_mat]
  have h2 : Cmac2' ch = (1 / 2) * Real.logb 2
      (1 + ch.H23 * K23 ch * ch.H23ᵀ + ch.H13 * K13' ch * ch.H13ᵀ).det := by
    rw [Cmac2'_def, macSumRate_def, hswap_mat]
  linarith

/-- Non-strict one-step iterative waterfilling bound for `(K'₁₃, K₂₃)` for all `n : ℕ`. -/
theorem Csum_sub_Cmac2'_le {n : ℕ} (ch : DiamondChannel n) :
    Csum ch - Cmac2' ch ≤ (n : ℝ) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC1 : Csum ch = 0 := by
      obtain ⟨Q1, _, Q2, _, heq, _⟩ := exists_optimalMacCov ch
      rw [← heq, macSumRate_def, Matrix.det_isEmpty, Real.logb_one, mul_zero]
    have hC2 : Cmac2' ch = 0 := by
      rw [Cmac2'_def, macSumRate_def, Matrix.det_isEmpty, Real.logb_one, mul_zero]
    simp [hC1, hC2]
  · exact (Csum_sub_Cmac2'_lt hn ch).le

end

end

end Papers.arxiv_1602_01982
