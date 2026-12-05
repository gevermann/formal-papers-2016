module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_04711.KhachiyanFoundations
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness and Completeness of the Finite-Precision Khachiyan Ellipsoid Method

This module proves soundness (`mem_of_lpFeasible`), completeness (`lpFeasible_of_mem`), and
equivalence (`lpFeasible_eq_true_iff`) of `lpFeasible` with respect to
`Cslib.Complexity.LPFeasibility`.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity
open scoped Matrix Nat

section MainSoundnessAndCompleteness

/-- Decoding a scaled integer vector `cHat` by `2 ^ (-p)`. -/
private noncomputable def decodeVec (n p : ℕ) (cHat : List ℤ) : Fin n → ℝ :=
  fun i => (cHat.getD i.1 0 : ℝ) / ((2 ^ p : ℕ) : ℝ)

/-- Decoding a scaled integer matrix `AHat` by `2 ^ (-p)`. -/
private noncomputable def decodeMat (n p : ℕ) (AHat : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((AHat.getD i.1 []).getD j.1 0 : ℝ) / ((2 ^ p : ℕ) : ℝ)

/-- Helper lookup for `(List.range n).map f`. -/
private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- Rounded center update computed inside `ellipsoidStep`. -/
private def cutCNew (n : ℕ) (twoPowH : ℤ) (cHat w : List ℤ) (s : ℕ) : List ℤ :=
  (List.range n).map fun i => cHat.getD i 0 - intDiv (w.getD i 0 * twoPowH) ((n + 1) * s)

/-- Rounded shape-matrix update computed inside `ellipsoidStep`. -/
private def cutANew (n : ℕ) (AHat : List (List ℤ)) (w : List ℤ) (q : ℤ) : List (List ℤ) :=
  let kTau : ℕ := 16 * n * (n + 1)
  if decide (n = 1) then
    let a00 := (AHat.getD 0 []).getD 0 0
    [[intDiv (((kTau + 3 : ℕ) : ℤ) * a00) (4 * kTau)]]
  else
    let numScale : ℤ := ((kTau + 3 : ℕ) : ℤ) * ((n * n : ℕ) : ℤ)
    let denNat : ℕ := kTau * (n * n - 1) * (n + 1) * q.toNat
    (List.range n).map fun i =>
      let wi := w.getD i 0
      let rowA := AHat.getD i []
      (List.range n).map fun j =>
        let wj := w.getD j 0
        let aij := rowA.getD j 0
        intDiv (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) denNat

/-- Unfolding `ellipsoidStep` when a violated row is found and all guards succeed. -/
private theorem ellipsoidStep_eq_update
    {C : List LinearInequality} {n : ℕ} {twoPowH twoPowP twoPowPEps cap : ℤ}
    {cHat : List ℤ} {AHat : List (List ℤ)} {row : LinearInequality}
    (hfind : C.find? (isRowViolated n twoPowP twoPowPEps cHat) = some row)
    (hq : ¬ dotZ n row.coeffs
      ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs) ≤ 0)
    (hs : Nat.sqrt
      (dotZ n row.coeffs
        ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs)).toNat ≠ 0)
    (hvec : vecWithinCap cap
      (cutCNew n twoPowH cHat
        ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs)
        (Nat.sqrt
          (dotZ n row.coeffs
            ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs)).toNat)) = true)
    (hmat : matWithinCap cap
      (cutANew n AHat
        ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs)
        (dotZ n row.coeffs
          ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs))) = true) :
    ellipsoidStep (C, n, twoPowH, twoPowP, twoPowPEps, cap) (false, false, cHat, AHat) =
      (false, false,
        cutCNew n twoPowH cHat
          ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs)
          (Nat.sqrt
            (dotZ n row.coeffs
              ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs)).toNat),
        cutANew n AHat
          ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs)
          (dotZ n row.coeffs
            ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs))) := by
  rw [ellipsoidStep_eq]
  dsimp only
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hfind]
  have hq' : decide (dotZ n row.coeffs
      ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs) ≤ 0) = false :=
    decide_eq_false hq
  have hs' : decide (Nat.sqrt
      (dotZ n row.coeffs
        ((List.range n).map fun i => dotZ n (AHat.getD i []) row.coeffs)).toNat = 0) = false :=
    decide_eq_false hs
  rw [hq']
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hs']
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (if vecWithinCap cap (cutCNew n twoPowH cHat _ _) &&
      matWithinCap cap (cutANew n AHat _ _) then
    (false, false, cutCNew n twoPowH cHat _ _, cutANew n AHat _ _)
  else (false, true, [], [])) = _
  rw [hvec, hmat]
  rfl

/-- Symmetry and entrywise rounding error for `cutANew`. -/
private theorem cutANew_rounding {n p : ℕ} (hn_pos : 1 ≤ n)
    {AHat : List (List ℤ)} {w : List ℤ} {q : ℤ} {a : Fin n → ℝ}
    (hAt_pd : (decodeMat n p AHat).PosDef)
    (ha_ne0 : a ≠ 0)
    (hw_real : ∀ i : Fin n, (w.getD i.1 0 : ℝ) / ((2 ^ p : ℕ) : ℝ) = (decodeMat n p AHat *ᵥ a) i)
    (hq_real : (q : ℝ) / ((2 ^ p : ℕ) : ℝ) = a ⬝ᵥ (decodeMat n p AHat *ᵥ a))
    (hq_pos : 0 < q) :
    let At := decodeMat n p AHat
    let A' := Matrix.centralCutShape At a
    let Atilde := decodeMat n p (cutANew n AHat w q)
    let tau : ℝ := ((16 * n * (n + 1) : ℕ) : ℝ)⁻¹
    Atilde.IsSymm ∧ ∀ i j : Fin n, |Atilde i j - (1 + 3 * tau) * A' i j| ≤ ((2 ^ p : ℕ) : ℝ)⁻¹ := by
  intro At A' Atilde tau
  have h2p_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  set kTau : ℕ := 16 * n * (n + 1)
  have hkTau_pos : 0 < kTau := by positivity
  have hq_toNat : (q.toNat : ℝ) = (q : ℝ) := by
    have : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
    exact_mod_cast this
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, Atilde, decodeMat, Matrix.of_apply, cutANew]
    by_cases hn1 : n = 1
    · have hij : i = j := Fin.ext (by omega)
      subst hij; rfl
    · simp only [hn1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hij_eq : (AHat.getD j.1 []).getD i.1 0 = (AHat.getD i.1 []).getD j.1 0 := by
        have hsymR : At j i = At i j := congrFun (congrFun hAt_pd.isHermitian.isSymm.eq i) j
        simp only [At, decodeMat, Matrix.of_apply] at hsymR
        exact_mod_cast (div_left_inj₀ h2p_pos.ne').mp hsymR
      rw [getD_map_range n _ [] j.isLt, getD_map_range n _ 0 i.isLt,
        getD_map_range n _ [] i.isLt, getD_map_range n _ 0 j.isLt, hij_eq]
      congr 3
      ring
  · intro i j
    by_cases hn1 : n = 1
    · have hi0 : i.1 = 0 := by omega
      have hj0 : j.1 = 0 := by omega
      have hcard1 : Fintype.card (Fin n) = 1 := by rw [Fintype.card_fin]; exact hn1
      have hA'1 : A' i j = (1 / 4 : ℝ) * At i j := by
        dsimp only [A']
        rw [Matrix.centralCutShape_of_card_eq_one hAt_pd ha_ne0 hcard1,
          Matrix.smul_apply, smul_eq_mul]
      have hANew_ij : ((cutANew n AHat w q).getD i.1 []).getD j.1 0 =
          intDiv (((kTau + 3 : ℕ) : ℤ) * (AHat.getD 0 []).getD 0 0) (4 * kTau) := by
        simp [cutANew, hn1, hi0, hj0, kTau]
      have hAt_ij : At i j = ((AHat.getD 0 []).getD 0 0 : ℝ) / ((2 ^ p : ℕ) : ℝ) := by
        simp [At, decodeMat, hi0, hj0]
      have hdiv := intDiv_abs_sub_le_one
        (((kTau + 3 : ℕ) : ℤ) * (AHat.getD 0 []).getD 0 0) (by positivity : 0 < 4 * kTau)
      have hexact : ((1 + 3 * tau) * A' i j) * ((2 ^ p : ℕ) : ℝ) =
          ((((kTau + 3 : ℕ) : ℤ) * (AHat.getD 0 []).getD 0 0 : ℤ) : ℝ) /
            ((4 * kTau : ℕ) : ℝ) := by
        rw [hA'1, hAt_ij]
        have htau_eq : tau = ((kTau : ℕ) : ℝ)⁻¹ := rfl
        rw [htau_eq]
        push_cast
        have : ((kTau : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkTau_pos.ne'
        field_simp
      have hsub : |Atilde i j - (1 + 3 * tau) * A' i j| =
          |((((kTau + 3 : ℕ) : ℤ) * (AHat.getD 0 []).getD 0 0 : ℤ) : ℝ) /
              ((4 * kTau : ℕ) : ℝ) -
            (intDiv (((kTau + 3 : ℕ) : ℤ) * (AHat.getD 0 []).getD 0 0) (4 * kTau) : ℝ)| /
            ((2 ^ p : ℕ) : ℝ) := by
        dsimp only [Atilde, decodeMat]
        rw [Matrix.of_apply, hANew_ij, abs_sub_comm, ← hexact]
        have h1 : (1 + 3 * tau) * A' i j -
              (intDiv (((kTau + 3 : ℕ) : ℤ) * (AHat.getD 0 []).getD 0 0) (4 * kTau) : ℝ) /
                ((2 ^ p : ℕ) : ℝ) =
            ((1 + 3 * tau) * A' i j * ((2 ^ p : ℕ) : ℝ) -
              (intDiv (((kTau + 3 : ℕ) : ℤ) * (AHat.getD 0 []).getD 0 0) (4 * kTau) : ℝ)) /
              ((2 ^ p : ℕ) : ℝ) := by
          field_simp [h2p_pos.ne']
        rw [h1, abs_div, abs_of_pos h2p_pos]
      rw [hsub]
      exact (div_le_iff₀ h2p_pos).mpr (by rw [inv_mul_cancel₀ h2p_pos.ne']; exact hdiv)
    · have hn2 : 2 ≤ n := by omega
      have hcard2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn2
      have hA'2 : A' i j = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
          (At i j - (2 / ((n : ℝ) + 1)) * ((At *ᵥ a) i * (At *ᵥ a) j / (a ⬝ᵥ (At *ᵥ a)))) := by
        dsimp only [A']
        rw [Matrix.centralCutShape_of_two_le_card At a hcard2]
        simp only [Fintype.card_fin, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Matrix.centralCutDir, Pi.smul_apply]
        have hq_posR : 0 < a ⬝ᵥ (At *ᵥ a) := by rw [← hq_real]; positivity
        have hsqrt_ne : Real.sqrt (a ⬝ᵥ (At *ᵥ a)) ≠ 0 := (Real.sqrt_pos.mpr hq_posR).ne'
        congr 1; congr 1
        field_simp [hsqrt_ne]
        rw [Real.sq_sqrt hq_posR.le]
        ring
      let numScale : ℤ := ((kTau + 3 : ℕ) : ℤ) * ((n * n : ℕ) : ℤ)
      let denNat : ℕ := kTau * (n * n - 1) * (n + 1) * q.toNat
      have hden_pos : 0 < denNat := by
        have hnn4 : 4 ≤ n * n := by nlinarith
        have hnn1 : 0 < n * n - 1 := by omega
        have hqn : 0 < q.toNat := by omega
        dsimp only [denNat]; positivity
      let aij : ℤ := (AHat.getD i.1 []).getD j.1 0
      let wi : ℤ := w.getD i.1 0
      let wj : ℤ := w.getD j.1 0
      have hANew_ij : ((cutANew n AHat w q).getD i.1 []).getD j.1 0 =
          intDiv (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) denNat := by
        simp only [cutANew, hn1, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [getD_map_range n _ [] i.isLt, getD_map_range n _ 0 j.isLt]
      have hdiv := intDiv_abs_sub_le_one
        (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) hden_pos
      have hdenR : (denNat : ℝ) =
          ((kTau : ℕ) : ℝ) * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) + 1) * (q : ℝ) := by
        have hsub : ((n * n - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
          have h1 : 1 ≤ n * n := by nlinarith
          rw [Nat.cast_sub h1]; push_cast; ring
        dsimp only [denNat]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsub, hq_toNat]
        push_cast; ring
      have hexact : ((1 + 3 * tau) * A' i j) * ((2 ^ p : ℕ) : ℝ) =
          ((numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj) : ℤ) : ℝ) /
            (denNat : ℝ) := by
        rw [hA'2, ← hw_real i, ← hw_real j, ← hq_real, hdenR]
        have hAt_ij : At i j = (aij : ℝ) / ((2 ^ p : ℕ) : ℝ) := rfl
        rw [hAt_ij]
        have htau_eq : tau = ((kTau : ℕ) : ℝ)⁻¹ := rfl
        rw [htau_eq]
        dsimp only [numScale, wi, wj]
        push_cast
        have hk_ne : ((kTau : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkTau_pos.ne'
        have hnn_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          nlinarith
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        have hq_ne : (q : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
          exact this.ne'
        field_simp [hk_ne, hnn_ne, hn1_ne, hq_ne, h2p_pos.ne']
      have hsub : |Atilde i j - (1 + 3 * tau) * A' i j| =
          |((numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj) : ℤ) : ℝ) /
              (denNat : ℝ) -
            (intDiv (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) denNat : ℝ)| /
            ((2 ^ p : ℕ) : ℝ) := by
        dsimp only [Atilde, decodeMat]
        rw [Matrix.of_apply, hANew_ij, abs_sub_comm, ← hexact]
        have h1 : (1 + 3 * tau) * A' i j -
              (intDiv (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) denNat : ℝ) /
                ((2 ^ p : ℕ) : ℝ) =
            ((1 + 3 * tau) * A' i j * ((2 ^ p : ℕ) : ℝ) -
              (intDiv (numScale * (((n + 1 : ℕ) : ℤ) * q * aij - 2 * wi * wj)) denNat : ℝ)) /
              ((2 ^ p : ℕ) : ℝ) := by
          field_simp [h2p_pos.ne']
        rw [h1, abs_div, abs_of_pos h2p_pos]
      rw [hsub]
      exact (div_le_iff₀ h2p_pos).mpr (by rw [inv_mul_cancel₀ h2p_pos.ne']; exact hdiv)

/-- Coordinatewise and `L^2` rounding error for `cutCNew`. -/
private theorem cutCNew_rounding {n b e1 e2 hprec numIters t : ℕ}
    (hn_pos : 1 ≤ n) (ht_le : t ≤ numIters)
    (hhprec_ge : (4 * n + 10) + b + numIters + 2 * e1 + 3 * e2 ≤ hprec)
    {cHat w : List ℤ} {AHat : List (List ℤ)} {q : ℤ} {a : Fin n → ℝ}
    (hAt_pd : (decodeMat n (2 * hprec) AHat).PosDef)
    (hquad_t : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (decodeMat n (2 * hprec) AHat *ᵥ v) ≤
        (2 : ℝ) ^ t * (((2 ^ e1 : ℕ) : ℝ) ^ 2) * (v ⬝ᵥ v))
    (ha_bound : ∀ j : Fin n, |a j| ≤ ((2 ^ b : ℕ) : ℝ))
    (hw_real : ∀ i : Fin n,
      (w.getD i.1 0 : ℝ) / ((2 ^ (2 * hprec) : ℕ) : ℝ) = (decodeMat n (2 * hprec) AHat *ᵥ a) i)
    (hq_real : (q : ℝ) / ((2 ^ (2 * hprec) : ℕ) : ℝ) = a ⬝ᵥ (decodeMat n (2 * hprec) AHat *ᵥ a))
    (hq_ge_delta : (((2 ^ e2 : ℕ) : ℝ)⁻¹) ^ 2 ≤ a ⬝ᵥ (decodeMat n (2 * hprec) AHat *ᵥ a))
    (hq_pos : 0 < q)
    (hs_ge_half : ((2 ^ e2 : ℕ) : ℝ)⁻¹ * ((2 ^ hprec : ℕ) : ℝ) / 2 ≤ ((Nat.sqrt q.toNat : ℕ) : ℝ))
    (hs_pos : 0 < Nat.sqrt q.toNat) :
    let p := 2 * hprec
    let At := decodeMat n p AHat
    let ct := decodeVec n p cHat
    let c' := Matrix.centralCutCenter At ct a
    let ctilde := decodeVec n p (cutCNew n ((2 : ℤ) ^ hprec) cHat w (Nat.sqrt q.toNat))
    let tau : ℝ := ((16 * n * (n + 1) : ℕ) : ℝ)⁻¹
    let delta : ℝ := ((2 ^ e2 : ℕ) : ℝ)⁻¹
    (c' - ctilde) ⬝ᵥ (c' - ctilde) ≤ (tau / 2 * delta) ^ 2 := by
  intro p At ct c' ctilde tau delta
  set s := Nat.sqrt q.toNat
  set R : ℝ := ((2 ^ e1 : ℕ) : ℝ)
  have h2p_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have h2h_pos : (0 : ℝ) < ((2 ^ hprec : ℕ) : ℝ) := by positivity
  have hdelta_pos : (0 : ℝ) < delta := by dsimp only [delta]; positivity
  have h2p_sq : ((2 ^ p : ℕ) : ℝ) = ((2 ^ hprec : ℕ) : ℝ) ^ 2 := by
    have : 2 ^ p = (2 ^ hprec) ^ 2 := by dsimp only [p]; rw [← pow_mul, mul_comm]
    exact_mod_cast this
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_toNat : (q.toNat : ℝ) = (q : ℝ) := by
    have : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
    exact_mod_cast this
  have hs_ne0 : s ≠ 0 := hs_pos.ne'
  have hc_coord_le : ∀ i : Fin n, |ctilde i - c' i| ≤ tau * delta / (2 * (n : ℝ)) := by
    intro i
    have hAt_entry : ∀ j : Fin n, |At i j| ≤ (2 : ℝ) ^ t * R ^ 2 := fun j =>
      abs_entry_le_of_quad_le hAt_pd hquad_t i j
    have hwi_bound : |(w.getD i.1 0 : ℝ)| ≤
        (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2) * ((2 ^ p : ℕ) : ℝ) := by
      have hwi_eq : (w.getD i.1 0 : ℝ) = (At *ᵥ a) i * ((2 ^ p : ℕ) : ℝ) := by
        rw [← hw_real i, div_mul_cancel₀ _ h2p_pos.ne']
      rw [hwi_eq, abs_mul, abs_of_pos h2p_pos]
      have hAta : |(At *ᵥ a) i| ≤ (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2) := by
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ j : Fin n, At i j * a j|
            ≤ ∑ j : Fin n, |At i j * a j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, ((2 : ℝ) ^ t * R ^ 2) * ((2 ^ b : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hAt_entry j) (ha_bound j) (abs_nonneg _) (by positivity)
          _ = (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2) := by simp; ring
      exact mul_le_mul_of_nonneg_right hAta h2p_pos.le
    have hcNew_i : (cutCNew n ((2 : ℤ) ^ hprec) cHat w s).getD i.1 0 =
        cHat.getD i.1 0 - intDiv (w.getD i.1 0 * (2 : ℤ) ^ hprec) ((n + 1) * s) :=
      getD_map_range n _ 0 i.isLt
    have hdiv := intDiv_abs_sub_le_one (w.getD i.1 0 * (2 : ℤ) ^ hprec)
      (by positivity : 0 < (n + 1) * s)
    have hc'_i : c' i = ct i -
        ((w.getD i.1 0 : ℝ) * ((2 ^ hprec : ℕ) : ℝ)) /
          (((n : ℝ) + 1) * Real.sqrt (q : ℝ) * ((2 ^ p : ℕ) : ℝ)) := by
      simp only [c', Matrix.centralCutCenter, Matrix.centralCutDir, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
      rw [← hw_real i, ← hq_real]
      have hsqrt_p : Real.sqrt ((q : ℝ) / ((2 ^ p : ℕ) : ℝ)) =
          Real.sqrt (q : ℝ) / ((2 ^ hprec : ℕ) : ℝ) := by
        rw [Real.sqrt_div hq_posR.le, h2p_sq, Real.sqrt_sq h2h_pos.le]
      rw [hsqrt_p]
      have hq_sqrt_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_posR).ne'
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      congr 1
      field_simp [hq_sqrt_ne, hn1_ne, h2h_pos.ne', h2p_pos.ne']
      rfl
    have hctilde_i : ctilde i = ct i -
        (intDiv (w.getD i.1 0 * (2 : ℤ) ^ hprec) ((n + 1) * s) : ℝ) /
          ((2 ^ p : ℕ) : ℝ) := by
      dsimp only [ctilde, ct, decodeVec]
      rw [show q.toNat.sqrt = s from rfl, hcNew_i, Int.cast_sub, sub_div]
    have htri : |ctilde i - c' i| ≤
        |((w.getD i.1 0 * (2 : ℤ) ^ hprec : ℤ) : ℝ) / (((n + 1) * s : ℕ) : ℝ) -
          (intDiv (w.getD i.1 0 * (2 : ℤ) ^ hprec) ((n + 1) * s) : ℝ)| /
          ((2 ^ p : ℕ) : ℝ) +
        |(w.getD i.1 0 : ℝ) * ((2 ^ hprec : ℕ) : ℝ) *
          (1 / (((n : ℝ) + 1) * (s : ℝ)) - 1 / (((n : ℝ) + 1) * Real.sqrt (q : ℝ)))| /
          ((2 ^ p : ℕ) : ℝ) := by
      rw [hctilde_i, hc'_i]
      have halg : ct i - (intDiv (w.getD i.1 0 * (2 : ℤ) ^ hprec) ((n + 1) * s) : ℝ) /
            ((2 ^ p : ℕ) : ℝ) -
          (ct i - ((w.getD i.1 0 : ℝ) * ((2 ^ hprec : ℕ) : ℝ)) /
            (((n : ℝ) + 1) * Real.sqrt (q : ℝ) * ((2 ^ p : ℕ) : ℝ))) =
          (((w.getD i.1 0 * (2 : ℤ) ^ hprec : ℤ) : ℝ) / (((n + 1) * s : ℕ) : ℝ) -
            (intDiv (w.getD i.1 0 * (2 : ℤ) ^ hprec) ((n + 1) * s) : ℝ)) /
            ((2 ^ p : ℕ) : ℝ) -
          ((w.getD i.1 0 : ℝ) * ((2 ^ hprec : ℕ) : ℝ) *
            (1 / (((n : ℝ) + 1) * (s : ℝ)) - 1 / (((n : ℝ) + 1) * Real.sqrt (q : ℝ)))) /
            ((2 ^ p : ℕ) : ℝ) := by
        push_cast
        have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_ne0
        have hq_sqrt_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_posR).ne'
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hsR, hq_sqrt_ne, hn1_ne, h2p_pos.ne']
        ring
      rw [halg]
      have h := abs_sub
        ((((w.getD i.1 0 * (2 : ℤ) ^ hprec : ℤ) : ℝ) / (((n + 1) * s : ℕ) : ℝ) -
          (intDiv (w.getD i.1 0 * (2 : ℤ) ^ hprec) ((n + 1) * s) : ℝ)) / ((2 ^ p : ℕ) : ℝ))
        (((w.getD i.1 0 : ℝ) * ((2 ^ hprec : ℕ) : ℝ) *
          (1 / (((n : ℝ) + 1) * (s : ℝ)) - 1 / (((n : ℝ) + 1) * Real.sqrt (q : ℝ)))) /
          ((2 ^ p : ℕ) : ℝ))
      simpa only [abs_div, abs_of_pos h2p_pos] using h
    have hpart1 : |((w.getD i.1 0 * (2 : ℤ) ^ hprec : ℤ) : ℝ) / (((n + 1) * s : ℕ) : ℝ) -
        (intDiv (w.getD i.1 0 * (2 : ℤ) ^ hprec) ((n + 1) * s) : ℝ)| / ((2 ^ p : ℕ) : ℝ) ≤
        ((2 ^ p : ℕ) : ℝ)⁻¹ :=
      (div_le_iff₀ h2p_pos).mpr (by rw [inv_mul_cancel₀ h2p_pos.ne']; exact hdiv)
    have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hq_posR.le]
      have : s * s ≤ q.toNat := Nat.sqrt_le q.toNat
      rw [← hq_toNat, sq]; exact_mod_cast this
    have hsqrt_sub_s : Real.sqrt (q : ℝ) - (s : ℝ) ≤ 1 := by
      have hlt : q.toNat < (s + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt q.toNat; simpa [sq, s] using this
      have hltR : (q : ℝ) < ((s : ℝ) + 1) ^ 2 := by rw [← hq_toNat]; exact_mod_cast hlt
      have : Real.sqrt (q : ℝ) < (s : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).mpr hltR
      linarith
    have hsqrt_ge : delta * ((2 ^ hprec : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
      have hsq : (delta * ((2 ^ hprec : ℕ) : ℝ)) ^ 2 ≤ (q : ℝ) := by
        rw [mul_pow, ← h2p_sq]
        rw [← hq_real] at hq_ge_delta
        exact (le_div_iff₀ h2p_pos).mp hq_ge_delta
      rw [← Real.sqrt_sq (by positivity : 0 ≤ delta * ((2 ^ hprec : ℕ) : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    have hdiff_inv : |1 / (((n : ℝ) + 1) * (s : ℝ)) -
        1 / (((n : ℝ) + 1) * Real.sqrt (q : ℝ))| ≤
        2 / (delta ^ 2 * ((2 ^ p : ℕ) : ℝ)) := by
      have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hsqR : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_posR
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have heq : 1 / (((n : ℝ) + 1) * (s : ℝ)) - 1 / (((n : ℝ) + 1) * Real.sqrt (q : ℝ)) =
          (Real.sqrt (q : ℝ) - (s : ℝ)) / (((n : ℝ) + 1) * (s : ℝ) * Real.sqrt (q : ℝ)) := by
        field_simp
      rw [heq, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      have hden_ge : delta ^ 2 * ((2 ^ p : ℕ) : ℝ) / 2 ≤
          ((n : ℝ) + 1) * (s : ℝ) * Real.sqrt (q : ℝ) := by
        have hprod : (delta * ((2 ^ hprec : ℕ) : ℝ) / 2) * (delta * ((2 ^ hprec : ℕ) : ℝ)) ≤
            (s : ℝ) * Real.sqrt (q : ℝ) :=
          mul_le_mul hs_ge_half hsqrt_ge (by positivity) (by positivity)
        have hprod2 : (s : ℝ) * Real.sqrt (q : ℝ) ≤
            ((n : ℝ) + 1) * (s : ℝ) * Real.sqrt (q : ℝ) := by
          nlinarith [mul_pos hsR hsqR]
        rw [h2p_sq]
        nlinarith
      calc (Real.sqrt (q : ℝ) - (s : ℝ)) / (((n : ℝ) + 1) * (s : ℝ) * Real.sqrt (q : ℝ))
          ≤ 1 / (((n : ℝ) + 1) * (s : ℝ) * Real.sqrt (q : ℝ)) :=
            div_le_div_of_nonneg_right hsqrt_sub_s (by positivity)
        _ ≤ 1 / (delta ^ 2 * ((2 ^ p : ℕ) : ℝ) / 2) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
        _ = 2 / (delta ^ 2 * ((2 ^ p : ℕ) : ℝ)) := by field_simp
    have hpart2 : |(w.getD i.1 0 : ℝ) * ((2 ^ hprec : ℕ) : ℝ) *
          (1 / (((n : ℝ) + 1) * (s : ℝ)) - 1 / (((n : ℝ) + 1) * Real.sqrt (q : ℝ)))| /
          ((2 ^ p : ℕ) : ℝ) ≤
        (2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2)) /
          (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos h2h_pos]
      have hmul : |(w.getD i.1 0 : ℝ)| * ((2 ^ hprec : ℕ) : ℝ) *
            |1 / (((n : ℝ) + 1) * (s : ℝ)) - 1 / (((n : ℝ) + 1) * Real.sqrt (q : ℝ))| ≤
          ((n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2) * ((2 ^ p : ℕ) : ℝ)) *
            ((2 ^ hprec : ℕ) : ℝ) * (2 / (delta ^ 2 * ((2 ^ p : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hwi_bound h2h_pos.le) hdiff_inv
          (abs_nonneg _) (by positivity)
      have hdiv2 := div_le_div_of_nonneg_right hmul h2p_pos.le
      calc _ ≤ _ := hdiv2
        _ = (2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2)) /
              (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ)) := by
            rw [h2p_sq]
            field_simp [h2h_pos.ne', hdelta_pos.ne']
    have h2t : (2 : ℝ) ^ t ≤ ((2 ^ numIters : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) ht_le
    have hpow_dom :
        (4 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * (((2 ^ numIters : ℕ) : ℝ) * R ^ 2)) /
          (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ)) ≤
        tau * delta / (2 * (n : ℝ)) := by
      dsimp only [tau, delta, R]
      have hnat : 8 * n * n * (16 * n * (n + 1)) * 2 ^ b * 2 ^ numIters *
          (2 ^ e1) ^ 2 * (2 ^ e2) ^ 3 ≤ 2 ^ hprec := by
        have hpoly : 8 * n * n * (16 * n * (n + 1)) ≤ 2 ^ (4 * n + 10) := by
          have ha := Nat.lt_two_pow_self (n := n)
          have hb' := Nat.lt_two_pow_self (n := n + 1)
          have h1' : 128 * n ≤ 2 ^ 7 * 2 ^ n := Nat.mul_le_mul_left 128 ha.le
          have h2' : 128 * n * n ≤ 2 ^ 7 * 2 ^ n * 2 ^ n := Nat.mul_le_mul h1' ha.le
          have h3' : 128 * n * n * n ≤ 2 ^ 7 * 2 ^ n * 2 ^ n * 2 ^ n :=
            Nat.mul_le_mul h2' ha.le
          have h4' := Nat.mul_le_mul h3' hb'.le
          calc 8 * n * n * (16 * n * (n + 1)) = 128 * n * n * n * (n + 1) := by ring
            _ ≤ 2 ^ 7 * 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ (n + 1) := h4'
            _ = 2 ^ (4 * n + 8) := by
                rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
            _ ≤ 2 ^ (4 * n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 8 * n * n * (16 * n * (n + 1)) * 2 ^ b * 2 ^ numIters *
              (2 ^ e1) ^ 2 * (2 ^ e2) ^ 3
            ≤ 2 ^ (4 * n + 10) * 2 ^ b * 2 ^ numIters * 2 ^ (2 * e1) * 2 ^ (3 * e2) := by
              rw [← pow_mul, mul_comm e1 2, ← pow_mul, mul_comm e2 3]
              gcongr
          _ = 2 ^ ((4 * n + 10) + b + numIters + 2 * e1 + 3 * e2) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          _ ≤ 2 ^ hprec := Nat.pow_le_pow_right (by norm_num) hhprec_ge
      have hnatR : (8 : ℝ) * (n : ℝ) * (n : ℝ) * ((16 * n * (n + 1) : ℕ) : ℝ) *
          ((2 ^ b : ℕ) : ℝ) * ((2 ^ numIters : ℕ) : ℝ) *
          ((2 ^ e1 : ℕ) : ℝ) ^ 2 * ((2 ^ e2 : ℕ) : ℝ) ^ 3 ≤ ((2 ^ hprec : ℕ) : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at h ⊢; linarith
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hkR : (0 : ℝ) < ((16 * n * (n + 1) : ℕ) : ℝ) := by positivity
      have he2R : (0 : ℝ) < ((2 ^ e2 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlhs : 4 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) *
            (((2 ^ numIters : ℕ) : ℝ) * ((2 ^ e1 : ℕ) : ℝ) ^ 2) * (2 * (n : ℝ)) =
          8 * (n : ℝ) * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 ^ numIters : ℕ) : ℝ) *
            ((2 ^ e1 : ℕ) : ℝ) ^ 2 := by ring
      have hrhs : (((16 * n * (n + 1) : ℕ) : ℝ)⁻¹ * ((2 ^ e2 : ℕ) : ℝ)⁻¹) *
            (((2 ^ e2 : ℕ) : ℝ)⁻¹ ^ 2 * ((2 ^ hprec : ℕ) : ℝ)) =
          ((2 ^ hprec : ℕ) : ℝ) /
            (((16 * n * (n + 1) : ℕ) : ℝ) * ((2 ^ e2 : ℕ) : ℝ) ^ 3) := by
        field_simp [hkR.ne', he2R.ne']
      rw [hlhs, hrhs, le_div_iff₀ (by positivity)]
      linarith
    have hinv2p_le : ((2 ^ p : ℕ) : ℝ)⁻¹ ≤
        (2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2)) /
          (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ)) := by
      rw [h2p_sq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2) := by
        have hn1' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
        have hb1' : (1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have ht1' : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        have hR1' : (1 : ℝ) ≤ R ^ 2 :=
          one_le_pow₀ (by dsimp only [R]; exact_mod_cast Nat.one_le_two_pow)
        have ha : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hn1']
        have hb : (1 : ℝ) ≤ 2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) :=
          one_le_mul_of_one_le_of_one_le ha hb1'
        have hc : (1 : ℝ) ≤ (2 : ℝ) ^ t * R ^ 2 := one_le_mul_of_one_le_of_one_le ht1' hR1'
        exact one_le_mul_of_one_le_of_one_le hb hc
      have hd1 : delta ^ 2 ≤ ((2 ^ hprec : ℕ) : ℝ) := by
        have hd_le1 : delta ≤ 1 := by
          dsimp only [delta]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
        have hd_sq : delta ^ 2 ≤ 1 := pow_le_one₀ hdelta_pos.le hd_le1
        have h2h1 : (1 : ℝ) ≤ ((2 ^ hprec : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        exact hd_sq.trans h2h1
      calc 1 * (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ))
          = delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ) := one_mul _
        _ ≤ ((2 ^ hprec : ℕ) : ℝ) * ((2 ^ hprec : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hd1 h2h_pos.le
        _ = ((2 ^ hprec : ℕ) : ℝ) ^ 2 := (sq _).symm
        _ = 1 * ((2 ^ hprec : ℕ) : ℝ) ^ 2 := (one_mul _).symm
        _ ≤ (2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2)) *
              ((2 ^ hprec : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    have hmono : (2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * ((2 : ℝ) ^ t * R ^ 2)) /
          (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ)) ≤
        (2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * (((2 ^ numIters : ℕ) : ℝ) * R ^ 2)) /
          (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ)) := by gcongr
    have htwice : 2 * ((2 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * (((2 ^ numIters : ℕ) : ℝ) * R ^ 2)) /
          (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ))) =
        (4 * (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * (((2 ^ numIters : ℕ) : ℝ) * R ^ 2)) /
          (delta ^ 2 * ((2 ^ hprec : ℕ) : ℝ)) := by ring
    linarith only [htri, hpart1, hpart2, hinv2p_le, hmono, htwice, hpow_dom]
  simp only [dotProduct, Pi.sub_apply]
  have hneach : ∀ i : Fin n, (c' i - ctilde i) * (c' i - ctilde i) ≤
      (tau * delta / (2 * (n : ℝ))) ^ 2 := fun i => by
    rw [← sq, ← sq_abs, abs_sub_comm]
    exact sq_le_sq' (by linarith [abs_nonneg (ctilde i - c' i), hc_coord_le i]) (hc_coord_le i)
  calc ∑ i : Fin n, (c' i - ctilde i) * (c' i - ctilde i)
      ≤ ∑ _i : Fin n, (tau * delta / (2 * (n : ℝ))) ^ 2 :=
        Finset.sum_le_sum fun i _ => hneach i
    _ = (n : ℝ) * (tau * delta / (2 * (n : ℝ))) ^ 2 := by simp
    _ = (tau / 2 * delta) ^ 2 / (n : ℝ) := by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
    _ ≤ (tau / 2 * delta) ^ 2 / 1 :=
        div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (Nat.one_le_cast.mpr hn_pos)
    _ = (tau / 2 * delta) ^ 2 := div_one _

/-- The magnitude guards `vecWithinCap` and `matWithinCap` succeed on `cutCNew` and `cutANew`. -/
private theorem cut_cap_guards {n e1 p t capExp : ℕ}
    (hcap_ge : t + 2 + 2 * e1 + p ≤ capExp)
    {cHat w : List ℤ} {AHat : List (List ℤ)} {twoPowH q : ℤ} {s : ℕ}
    {x_star : Fin n → ℝ}
    (hx_le_R : ∀ i : Fin n, |x_star i| ≤ ((2 ^ e1 : ℕ) : ℝ))
    (hAtilde_pd : (decodeMat n p (cutANew n AHat w q)).PosDef)
    (hquad_next : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (decodeMat n p (cutANew n AHat w q) *ᵥ v) ≤
        (2 : ℝ) ^ (t + 1) * (((2 ^ e1 : ℕ) : ℝ) ^ 2) * (v ⬝ᵥ v))
    (hx_mem : x_star ∈ Matrix.ellipsoid (decodeMat n p (cutANew n AHat w q))
      (decodeVec n p (cutCNew n twoPowH cHat w s))) :
    vecWithinCap ((2 : ℤ) ^ capExp) (cutCNew n twoPowH cHat w s) = true ∧
      matWithinCap ((2 : ℤ) ^ capExp) (cutANew n AHat w q) = true := by
  set R : ℝ := ((2 ^ e1 : ℕ) : ℝ)
  set cNew := cutCNew n twoPowH cHat w s
  set ANew := cutANew n AHat w q
  set ctilde := decodeVec n p cNew
  set Atilde := decodeMat n p ANew
  have h2p_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have hcap_le_pow : ((2 : ℝ) ^ (t + 1) * R ^ 2) * ((2 ^ p : ℕ) : ℝ) ≤
      (((2 : ℤ) ^ capExp : ℤ) : ℝ) := by
    have h1 : 2 ^ (t + 1) * (2 ^ e1) ^ 2 * 2 ^ p ≤ 2 ^ capExp := by
      rw [← pow_mul, mul_comm e1 2, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1R : ((2 ^ (t + 1) * (2 ^ e1) ^ 2 * 2 ^ p : ℕ) : ℝ) ≤
        ((2 ^ capExp : ℕ) : ℝ) := by exact_mod_cast h1
    dsimp only [R]; push_cast at h1R ⊢; exact h1R
  constructor
  · rw [vecWithinCap_eq_true_iff]
    intro z hz
    obtain ⟨i_val, hi_lt, rfl⟩ := List.getElem_of_mem hz
    have hi_n : i_val < n := by
      simp only [cNew, cutCNew, List.length_map, List.length_range] at hi_lt
      exact hi_lt
    let i : Fin n := ⟨i_val, hi_n⟩
    have hzi : (cNew[i_val]'hi_lt : ℝ) = ctilde i * ((2 ^ p : ℕ) : ℝ) := by
      dsimp only [ctilde, decodeVec]
      rw [List.getD_eq_getElem _ _ hi_lt, div_mul_cancel₀ _ h2p_pos.ne']
    have hdiff := abs_center_sub_le_sqrt hAtilde_pd (by positivity) hquad_next hx_mem i
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (t + 1) * R ^ 2) ≤ (2 : ℝ) ^ (t + 1) * R ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 1) * R ^ 2 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
        have : (1 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast Nat.one_le_two_pow
        nlinarith
      calc Real.sqrt ((2 : ℝ) ^ (t + 1) * R ^ 2)
          ≤ Real.sqrt (((2 : ℝ) ^ (t + 1) * R ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (2 : ℝ) ^ (t + 1) * R ^ 2 := Real.sqrt_sq (by positivity)
    have hct_abs : |ctilde i| ≤ 2 * ((2 : ℝ) ^ (t + 1) * R ^ 2) := by
      have h1 : |ctilde i| ≤ |ctilde i - x_star i| + |x_star i| := by
        have := abs_add_le (ctilde i - x_star i) (x_star i)
        simpa using this
      have hR_le : R ≤ (2 : ℝ) ^ (t + 1) * R ^ 2 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
        have : (1 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast Nat.one_le_two_pow
        nlinarith
      linarith [hx_le_R i]
    have hcap2 : 2 * ((2 : ℝ) ^ (t + 1) * R ^ 2) * ((2 ^ p : ℕ) : ℝ) ≤
        (((2 : ℤ) ^ capExp : ℤ) : ℝ) := by
      have h1 : 2 * 2 ^ (t + 1) * (2 ^ e1) ^ 2 * 2 ^ p ≤ 2 ^ capExp := by
        rw [← pow_mul, mul_comm e1 2, ← pow_succ', ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1R : ((2 * 2 ^ (t + 1) * (2 ^ e1) ^ 2 * 2 ^ p : ℕ) : ℝ) ≤
          ((2 ^ capExp : ℕ) : ℝ) := by exact_mod_cast h1
      dsimp only [R]; push_cast at h1R ⊢; linarith
    have hz_abs : |(cNew[i_val]'hi_lt : ℝ)| ≤ (((2 : ℤ) ^ capExp : ℤ) : ℝ) := by
      rw [hzi, abs_mul, abs_of_pos h2p_pos]
      exact (mul_le_mul_of_nonneg_right hct_abs h2p_pos.le).trans hcap2
    have hz_absZ := abs_le.mp hz_abs
    exact ⟨by exact_mod_cast hz_absZ.1, by exact_mod_cast hz_absZ.2⟩
  · rw [matWithinCap_eq_true_iff]
    intro rowA hrowA z hz
    obtain ⟨i_val, hi_lt, rfl⟩ := List.getElem_of_mem hrowA
    obtain ⟨j_val, hj_lt, rfl⟩ := List.getElem_of_mem hz
    have hi_n : i_val < n := by
      by_cases hn1 : n = 1
      · simp only [ANew, cutANew, hn1, decide_true, ↓reduceIte, List.length_cons,
          List.length_nil] at hi_lt
        omega
      · simp only [ANew, cutANew, hn1, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_map, List.length_range] at hi_lt
        exact hi_lt
    have hj_n : j_val < n := by
      by_cases hn1 : n = 1
      · have hi0 : i_val = 0 := by omega
        subst hi0
        simp only [ANew, cutANew, hn1, decide_true, ↓reduceIte, List.getElem_cons_zero,
          List.length_cons, List.length_nil] at hj_lt
        omega
      · simp only [ANew, cutANew, hn1, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.getElem_map, List.getElem_range, List.length_map, List.length_range] at hj_lt
        exact hj_lt
    let i : Fin n := ⟨i_val, hi_n⟩
    let j : Fin n := ⟨j_val, hj_n⟩
    have hzij : (ANew[i_val][j_val] : ℝ) = Atilde i j * ((2 ^ p : ℕ) : ℝ) := by
      dsimp only [Atilde, decodeMat]
      rw [Matrix.of_apply, List.getD_eq_getElem _ _ hi_lt,
        List.getD_eq_getElem _ _ hj_lt, div_mul_cancel₀ _ h2p_pos.ne']
    have hent := abs_entry_le_of_quad_le hAtilde_pd hquad_next i j
    have hz_abs : |(ANew[i_val][j_val] : ℝ)| ≤ (((2 : ℤ) ^ capExp : ℤ) : ℝ) := by
      rw [hzij, abs_mul, abs_of_pos h2p_pos]
      exact (mul_le_mul_of_nonneg_right hent h2p_pos.le).trans hcap_le_pow
    have hz_absZ := abs_le.mp hz_abs
    exact ⟨by exact_mod_cast hz_absZ.1, by exact_mod_cast hz_absZ.2⟩

/-- **Soundness of `lpFeasible`**: if `lpFeasible C = true`, then `C ∈ LPFeasibility`. -/
theorem mem_of_lpFeasible {C : List LinearInequality} (h : lpFeasible C = true) :
    C ∈ LPFeasibility := by
  rw [lpFeasible_eq] at h
  dsimp only at h
  set n := sysMaxCols C
  by_cases hn0 : n = 0
  · simp only [hn0, decide_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at h
    refine ⟨fun _ => 0, fun c hc => ?_⟩
    have hlen : c.coeffs.length = 0 := Nat.eq_zero_of_le_zero (hn0 ▸ sysMaxCols_ge C c hc)
    rw [hlen]
    simp only [Finset.range_zero, Finset.sum_empty]
    exact_mod_cast h c hc
  · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    set m := C.length
    set b := sysMaxBitSize C
    set e1 := khachE1 n m b
    set hprec := khachHalfPrec n m b
    set p := 2 * hprec
    set numIters := khachNumIters n m b
    set par : EllipsoidParams :=
      (C, n, (2 : ℤ) ^ hprec, (2 : ℤ) ^ p, (2 : ℤ) ^ (p - e1), (2 : ℤ) ^ (khachCapExp n m b))
    set init : EllipsoidState :=
      (false, false, List.replicate n 0, initShape n ((2 : ℤ) ^ (2 * e1 + p)))
    have hsound_iter : ∀ k : ℕ, ((ellipsoidStep par)^[k] init).1 = true →
        ∃ x : Fin n → ℝ, ∀ i : Fin m,
          ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
            (LPFeasibility.rhs C i : ℝ) + ((2 ^ e1 : ℕ) : ℝ)⁻¹ := by
      intro k
      induction k with
      | zero => simp [init]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        set st := (ellipsoidStep par)^[k] init
        intro hst'
        by_cases hprev : st.1 = true
        · exact ih hprev
        · by_cases hfail : st.2.1 = true
          · rw [ellipsoidStep_eq] at hst'
            simp only [hprev, hfail, Bool.or_true, ↓reduceIte] at hst'
            exact absurd hst' (by decide)
          · rw [ellipsoidStep_eq] at hst'
            simp only [hprev, hfail, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hst'
            cases hfind : C.find? (isRowViolated n par.2.2.2.1 par.2.2.2.2.1 st.2.2.1) with
            | some row =>
              rw [hfind] at hst'
              dsimp only at hst'
              split_ifs at hst'
            | none =>
              have hno_viol : ∀ c ∈ C,
                  isRowViolated n par.2.2.2.1 par.2.2.2.2.1 st.2.2.1 c = false := fun c hc =>
                Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind c hc)
              refine ⟨decodeVec n p st.2.2.1, fun i => ?_⟩
              have hci := hno_viol C[i.1] (List.getElem_mem i.2)
              rw [isRowViolated_eq] at hci
              simp only [decide_eq_false_iff_not, not_lt, par] at hci
              rw [dotZ_eq_sum] at hci
              have hciR : (∑ j : Fin n, (C[i.1].coeffs.getD j.1 0 : ℝ) *
                  (st.2.2.1.getD j.1 0 : ℝ)) ≤
                  (C[i.1].bound : ℝ) * ((2 ^ p : ℕ) : ℝ) + ((2 ^ (p - e1) : ℕ) : ℝ) := by
                exact_mod_cast hci
              have h2p_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
              have he1_le_p : e1 ≤ p := by dsimp only [p, hprec]; rw [khachHalfPrec_eq]; omega
              have hpow_div : ((2 ^ (p - e1) : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) =
                  ((2 ^ e1 : ℕ) : ℝ)⁻¹ := by
                have hpe : (2 ^ p : ℕ) = 2 ^ (p - e1) * 2 ^ e1 := by
                  rw [← pow_add, Nat.sub_add_cancel he1_le_p]
                have hpeR : ((2 ^ p : ℕ) : ℝ) =
                    ((2 ^ (p - e1) : ℕ) : ℝ) * ((2 ^ e1 : ℕ) : ℝ) := by exact_mod_cast hpe
                rw [hpeR]
                have h1 : (0 : ℝ) < ((2 ^ (p - e1) : ℕ) : ℝ) := by positivity
                have h2 : (0 : ℝ) < ((2 ^ e1 : ℕ) : ℝ) := by positivity
                field_simp
              have hdiv := div_le_div_of_nonneg_right hciR h2p_pos.le
              have hlhs : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ
                  decodeVec n p st.2.2.1) i =
                  (∑ j : Fin n, (C[i.1].coeffs.getD j.1 0 : ℝ) * (st.2.2.1.getD j.1 0 : ℝ)) /
                    ((2 ^ p : ℕ) : ℝ) := by
                simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix,
                  Matrix.of_apply, decodeVec, Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ => by ring
              have hrhs : ((C[i.1].bound : ℝ) * ((2 ^ p : ℕ) : ℝ) + ((2 ^ (p - e1) : ℕ) : ℝ)) /
                  ((2 ^ p : ℕ) : ℝ) = (LPFeasibility.rhs C i : ℝ) + ((2 ^ e1 : ℕ) : ℝ)⁻¹ := by
                rw [add_div, mul_div_cancel_right₀ _ h2p_pos.ne', hpow_div]
                rfl
              rw [hlhs, ← hrhs]
              exact hdiv
    by_contra hnot
    exact perturbation_infeasible (sysMaxCols_ge C) hnot (hsound_iter (numIters + 1) h)

/-- Single-step invariant preservation for `ellipsoidStep`. -/
private theorem ellipsoid_one_step {C : List LinearInequality}
    {n b e1 e2 hprec numIters capExp t : ℕ}
    (hn_pos : 1 ≤ n) (ht_le : t ≤ numIters)
    (he1_le_p : e1 ≤ 2 * hprec)
    (he2_le_h : e2 + 2 ≤ hprec)
    (hloew_exp : 4 * n + 6 + 2 * e2 ≤ 2 * hprec)
    (hcent_exp : (4 * n + 10) + b + numIters + 2 * e1 + 3 * e2 ≤ hprec)
    (hcap_ge : t + 2 + 2 * e1 + 2 * hprec ≤ capExp)
    (hCbounds : ∀ c ∈ C, |c.bound| < 2 ^ b ∧ ∀ a ∈ c.coeffs, |a| < 2 ^ b)
    {x_star : Fin n → ℝ}
    (hx_le_R : ∀ i : Fin n, |x_star i| ≤ ((2 ^ e1 : ℕ) : ℝ))
    (hball_feas : ∀ x ∈
      Matrix.ellipsoid ((((2 ^ e2 : ℕ) : ℝ)⁻¹ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star,
      ∀ i : Fin C.length,
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
          (LPFeasibility.rhs C i : ℝ) + ((2 ^ e1 : ℕ) : ℝ)⁻¹)
    {st : EllipsoidState}
    (hst_not_found : st.1 = false) (hst_not_fail : st.2.1 = false)
    (hAt_pd : (decodeMat n (2 * hprec) st.2.2.2).PosDef)
    (hball_t : Matrix.ellipsoid ((((2 ^ e2 : ℕ) : ℝ)⁻¹ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
      x_star ⊆ Matrix.ellipsoid (decodeMat n (2 * hprec) st.2.2.2)
        (decodeVec n (2 * hprec) st.2.2.1))
    (hquad_t : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (decodeMat n (2 * hprec) st.2.2.2 *ᵥ v) ≤
        (2 : ℝ) ^ t * (((2 ^ e1 : ℕ) : ℝ) ^ 2) * (v ⬝ᵥ v))
    (hvol_t : MeasureTheory.volume
      (Matrix.ellipsoid (decodeMat n (2 * hprec) st.2.2.2) (decodeVec n (2 * hprec) st.2.2.1)) ≤
      ENNReal.ofReal (Real.exp (-(t : ℝ) / (4 * ((n : ℝ) + 1)))) *
        MeasureTheory.volume
          (Matrix.ellipsoid ((((2 ^ e1 : ℕ) : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)) :
    let p := 2 * hprec
    let par : EllipsoidParams :=
      (C, n, (2 : ℤ) ^ hprec, (2 : ℤ) ^ p, (2 : ℤ) ^ (p - e1), (2 : ℤ) ^ capExp)
    let st' := ellipsoidStep par st
    st'.1 = true ∨
      (st'.2.1 = false ∧
        (decodeMat n p st'.2.2.2).PosDef ∧
        Matrix.ellipsoid ((((2 ^ e2 : ℕ) : ℝ)⁻¹ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star ⊆
          Matrix.ellipsoid (decodeMat n p st'.2.2.2) (decodeVec n p st'.2.2.1) ∧
        (∀ v : Fin n → ℝ,
          v ⬝ᵥ (decodeMat n p st'.2.2.2 *ᵥ v) ≤
            (2 : ℝ) ^ (t + 1) * (((2 ^ e1 : ℕ) : ℝ) ^ 2) * (v ⬝ᵥ v)) ∧
        MeasureTheory.volume
          (Matrix.ellipsoid (decodeMat n p st'.2.2.2) (decodeVec n p st'.2.2.1)) ≤
          ENNReal.ofReal (Real.exp (-((t + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
            MeasureTheory.volume
              (Matrix.ellipsoid
                ((((2 ^ e1 : ℕ) : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)) := by
  intro p par st'
  set R : ℝ := ((2 ^ e1 : ℕ) : ℝ)
  set delta : ℝ := ((2 ^ e2 : ℕ) : ℝ)⁻¹
  set At := decodeMat n p st.2.2.2
  set ct := decodeVec n p st.2.2.1
  have h2p_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have h2h_pos : (0 : ℝ) < ((2 ^ hprec : ℕ) : ℝ) := by positivity
  have hdelta_pos : (0 : ℝ) < delta := by dsimp only [delta]; positivity
  have h2p_sq : ((2 ^ p : ℕ) : ℝ) = ((2 ^ hprec : ℕ) : ℝ) ^ 2 := by
    have : 2 ^ p = (2 ^ hprec) ^ 2 := by dsimp only [p]; rw [← pow_mul, mul_comm]
    exact_mod_cast this
  cases hfind : C.find? (isRowViolated n ((2 : ℤ) ^ p) ((2 : ℤ) ^ (p - e1)) st.2.2.1) with
  | none =>
    left
    dsimp only [st', par]
    rw [ellipsoidStep_eq]
    simp only [hst_not_found, hst_not_fail, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hfind]
  | some row =>
    right
    have hrow_mem : row ∈ C := List.mem_of_find?_eq_some hfind
    have hrow_viol : isRowViolated n ((2 : ℤ) ^ p) ((2 : ℤ) ^ (p - e1)) st.2.2.1 row = true :=
      List.find?_some hfind
    let aZ : Fin n → ℤ := fun j => row.coeffs.getD j.1 0
    let a : Fin n → ℝ := fun j => (aZ j : ℝ)
    obtain ⟨i₀_val, hi₀_lt, hrow_eq⟩ := List.getElem_of_mem hrow_mem
    let i₀ : Fin C.length := ⟨i₀_val, hi₀_lt⟩
    have ha_row : ∀ x : Fin n → ℝ,
        a ⬝ᵥ x = ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i₀ := fun x => by
      simp [a, aZ, dotProduct, Matrix.mulVec, LPFeasibility.matrix, hrow_eq, i₀]
    have hviolR : (row.bound : ℝ) + ((2 ^ e1 : ℕ) : ℝ)⁻¹ < a ⬝ᵥ ct := by
      rw [isRowViolated_eq_true_iff] at hrow_viol
      rw [dotZ_eq_sum] at hrow_viol
      have hR : (row.bound : ℝ) * ((2 ^ p : ℕ) : ℝ) + ((2 ^ (p - e1) : ℕ) : ℝ) <
          ∑ j : Fin n, (aZ j : ℝ) * (st.2.2.1.getD j.1 0 : ℝ) := by exact_mod_cast hrow_viol
      have hdiv := div_lt_div_of_pos_right hR h2p_pos
      have hpow_div : ((2 ^ (p - e1) : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) = ((2 ^ e1 : ℕ) : ℝ)⁻¹ := by
        have hpe : (2 ^ p : ℕ) = 2 ^ (p - e1) * 2 ^ e1 := by
          rw [← pow_add, Nat.sub_add_cancel he1_le_p]
        have hpeR : ((2 ^ p : ℕ) : ℝ) =
            ((2 ^ (p - e1) : ℕ) : ℝ) * ((2 ^ e1 : ℕ) : ℝ) := by exact_mod_cast hpe
        rw [hpeR]
        have : (0 : ℝ) < ((2 ^ (p - e1) : ℕ) : ℝ) := by positivity
        have : (0 : ℝ) < ((2 ^ e1 : ℕ) : ℝ) := by positivity
        field_simp
      have hlhs : ((row.bound : ℝ) * ((2 ^ p : ℕ) : ℝ) + ((2 ^ (p - e1) : ℕ) : ℝ)) /
          ((2 ^ p : ℕ) : ℝ) = (row.bound : ℝ) + ((2 ^ e1 : ℕ) : ℝ)⁻¹ := by
        rw [add_div, mul_div_cancel_right₀ _ h2p_pos.ne', hpow_div]
      have hrhs : (∑ j : Fin n, (aZ j : ℝ) * (st.2.2.1.getD j.1 0 : ℝ)) / ((2 ^ p : ℕ) : ℝ) =
          a ⬝ᵥ ct := by
        simp only [a, ct, decodeVec, dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rwa [hlhs, hrhs] at hdiv
    have hball_half : ∀ x ∈ Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
        x_star, a ⬝ᵥ x ≤ a ⬝ᵥ ct := fun x hx => by
      have h1 := hball_feas x hx i₀
      rw [← ha_row x] at h1
      have h2 : (LPFeasibility.rhs C i₀ : ℝ) = (row.bound : ℝ) := by
        simp [LPFeasibility.rhs, i₀, hrow_eq]
      rw [h2] at h1
      linarith
    have ha_ne0 : a ≠ 0 := by
      intro ha0
      have h1 := hball_feas x_star (Matrix.center_mem_ellipsoid _ _) i₀
      rw [← ha_row x_star, ha0, zero_dotProduct] at h1
      rw [ha0, zero_dotProduct] at hviolR
      have h2 : (LPFeasibility.rhs C i₀ : ℝ) = (row.bound : ℝ) := by
        simp [LPFeasibility.rhs, i₀, hrow_eq]
      rw [h2] at h1
      linarith
    have ha_norm_ge1 : (1 : ℝ) ≤ a ⬝ᵥ a := by
      have hex : ∃ j : Fin n, aZ j ≠ 0 := by
        by_contra hall; push Not at hall
        apply ha_ne0; funext j; simp [a, hall j]
      obtain ⟨j₀, hj₀⟩ := hex
      have hj1 : (1 : ℝ) ≤ a j₀ * a j₀ := by
        have h1 : (1 : ℤ) ≤ aZ j₀ * aZ j₀ := by
          rcases lt_or_gt_of_ne hj₀ with h | h <;> nlinarith
        dsimp only [a]
        exact_mod_cast h1
      exact hj1.trans (Finset.single_le_sum (f := fun j => a j * a j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ j₀))
    have ha_bound : ∀ j : Fin n, |a j| ≤ ((2 ^ b : ℕ) : ℝ) := fun j => by
      dsimp only [a, aZ]
      by_cases hj : j.1 < row.coeffs.length
      · exact_mod_cast (hCbounds row hrow_mem).2 _ (List.getD_mem 0 hj) |>.le
      · rw [List.getD_eq_default _ _ (not_lt.mp hj), Int.cast_zero, abs_zero]; positivity
    let w : List ℤ := (List.range n).map fun i => dotZ n (st.2.2.2.getD i []) row.coeffs
    let q : ℤ := dotZ n row.coeffs w
    have hw_real : ∀ i : Fin n, (w.getD i.1 0 : ℝ) / ((2 ^ p : ℕ) : ℝ) = (At *ᵥ a) i := fun i => by
      rw [getD_map_range n _ 0 i.isLt, dotZ_eq_sum]
      simp only [Int.cast_sum, Int.cast_mul, At, decodeMat, Matrix.mulVec, dotProduct,
        Matrix.of_apply, a, aZ, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hq_real : (q : ℝ) / ((2 ^ p : ℕ) : ℝ) = a ⬝ᵥ (At *ᵥ a) := by
      simp only [q, dotZ_eq_sum, Int.cast_sum, Int.cast_mul]
      rw [Finset.sum_div]
      simp only [dotProduct, a, aZ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_div_assoc, hw_real i]
    have hspec_t := (spectral_lower_bound_of_ball_subset hAt_pd hdelta_pos hball_t).2
    have hq_ge_delta : delta ^ 2 ≤ a ⬝ᵥ (At *ᵥ a) := by have := hspec_t a; nlinarith
    have hdelta_2h : (4 : ℝ) ≤ delta * ((2 ^ hprec : ℕ) : ℝ) := by
      dsimp only [delta]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1 : 4 * 2 ^ e2 ≤ 2 ^ hprec := by
        calc 4 * 2 ^ e2 = 2 ^ (e2 + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ hprec := Nat.pow_le_pow_right (by norm_num) he2_le_h
      exact_mod_cast h1
    have hq_ge16 : (16 : ℝ) ≤ (q : ℝ) := by
      have hq1 : delta ^ 2 * ((2 ^ p : ℕ) : ℝ) ≤ (q : ℝ) := by
        rw [← hq_real] at hq_ge_delta
        exact (le_div_iff₀ h2p_pos).mp hq_ge_delta
      rw [h2p_sq] at hq1; nlinarith
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := by linarith
      exact_mod_cast this
    have hnot_qle : ¬ q ≤ 0 := not_le.mpr hq_pos
    let s : ℕ := Nat.sqrt q.toNat
    have hq_toNat : (q.toNat : ℝ) = (q : ℝ) := by
      have : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
      exact_mod_cast this
    have hs_ge_half : delta * ((2 ^ hprec : ℕ) : ℝ) / 2 ≤ (s : ℝ) := by
      have hsqrt_ge : delta * ((2 ^ hprec : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
        have hsq : (delta * ((2 ^ hprec : ℕ) : ℝ)) ^ 2 ≤ (q : ℝ) := by
          rw [mul_pow, ← h2p_sq, ← hq_real] at *
          have := (le_div_iff₀ h2p_pos).mp hq_ge_delta
          linarith
        rw [← Real.sqrt_sq (by positivity : 0 ≤ delta * ((2 ^ hprec : ℕ) : ℝ))]
        exact Real.sqrt_le_sqrt hsq
      have hs_lt : Real.sqrt (q : ℝ) < (s : ℝ) + 1 := by
        have hlt : q.toNat < (s + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt q.toNat; simpa [sq, s] using this
        have hltR : (q : ℝ) < ((s : ℝ) + 1) ^ 2 := by rw [← hq_toNat]; exact_mod_cast hlt
        exact (Real.sqrt_lt' (by positivity)).mpr hltR
      linarith
    have hs_pos : 0 < s := by
      have : (0 : ℝ) < (s : ℝ) := by linarith
      exact_mod_cast this
    let tau : ℝ := ((16 * n * (n + 1) : ℕ) : ℝ)⁻¹
    have htau_pos : 0 < tau := by dsimp only [tau]; positivity
    have htau_le16 : tau ≤ 1 / 16 := by
      dsimp only [tau]
      have : (16 : ℝ) ≤ (16 * n * (n + 1) : ℕ) := by
        have : 16 ≤ 16 * n * (n + 1) := by nlinarith
        exact_mod_cast this
      rw [one_div]; exact inv_anti₀ (by norm_num) this
    let A' := Matrix.centralCutShape At a
    let c' := Matrix.centralCutCenter At ct a
    have hA'_pd : A'.PosDef := hAt_pd.centralCutShape ha_ne0
    have hball_exact :
        Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star ⊆
          Matrix.ellipsoid A' c' := fun x hx =>
      Matrix.ellipsoid_inter_halfspace_subset hAt_pd ha_ne0 ct ⟨hball_t hx, hball_half x hx⟩
    have hspec_A' := (spectral_lower_bound_of_ball_subset hA'_pd hdelta_pos hball_exact).2
    let cNew := cutCNew n ((2 : ℤ) ^ hprec) st.2.2.1 w s
    let ANew := cutANew n st.2.2.2 w q
    let ctilde := decodeVec n p cNew
    let Atilde := decodeMat n p ANew
    obtain ⟨hAtilde_symm, hAtilde_err⟩ :=
      cutANew_rounding hn_pos hAt_pd ha_ne0 hw_real hq_real hq_pos
    have hn_inv2p_le : (n : ℝ) * ((2 ^ p : ℕ) : ℝ)⁻¹ ≤ tau * delta ^ 2 := by
      dsimp only [tau, delta]
      have h1 : n * (16 * n * (n + 1)) * (2 ^ e2) ^ 2 ≤ 2 ^ p := by
        have hnk : n * (16 * n * (n + 1)) ≤ 2 ^ (4 * n + 6) := by
          have ha := Nat.lt_two_pow_self (n := n)
          have hb' := Nat.lt_two_pow_self (n := n + 1)
          have h1' : 16 * n ≤ 2 ^ 4 * 2 ^ n := Nat.mul_le_mul_left 16 ha.le
          have h2' : 16 * n * n ≤ 2 ^ 4 * 2 ^ n * 2 ^ n := Nat.mul_le_mul h1' ha.le
          have h3' := Nat.mul_le_mul h2' hb'.le
          calc n * (16 * n * (n + 1)) = 16 * n * n * (n + 1) := by ring
            _ ≤ 2 ^ 4 * 2 ^ n * 2 ^ n * 2 ^ (n + 1) := h3'
            _ = 2 ^ (3 * n + 5) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
            _ ≤ 2 ^ (4 * n + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc n * (16 * n * (n + 1)) * (2 ^ e2) ^ 2
            ≤ 2 ^ (4 * n + 6) * 2 ^ (2 * e2) := by
              rw [← pow_mul, mul_comm e2 2]; exact Nat.mul_le_mul_right _ hnk
          _ = 2 ^ (4 * n + 6 + 2 * e2) := (pow_add _ _ _).symm
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hloew_exp
      have h1R : (n : ℝ) * (((16 * n * (n + 1) : ℕ) : ℝ) * ((2 ^ e2 : ℕ) : ℝ) ^ 2) ≤
          ((2 ^ p : ℕ) : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr h1
        push_cast at h ⊢; linarith
      rw [inv_pow ((2 ^ e2 : ℕ) : ℝ) 2, ← mul_inv, ← div_eq_mul_inv, div_le_iff₀ h2p_pos,
        inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith only [h1R]
    have hloew_both : ∀ v : Fin n → ℝ,
        (1 + 2 * tau) * (v ⬝ᵥ (A' *ᵥ v)) ≤ v ⬝ᵥ (Atilde *ᵥ v) ∧
        v ⬝ᵥ (Atilde *ᵥ v) ≤ (1 + 4 * tau) * (v ⬝ᵥ (A' *ᵥ v)) := fun v => by
      let E := Atilde - (1 + 3 * tau) • A'
      have hE : ∀ i j, |E i j| ≤ ((2 ^ p : ℕ) : ℝ)⁻¹ := fun i j => by
        dsimp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact hAtilde_err i j
      have hEv := abs_dotProduct_mulVec_le (by positivity) hE v
      have hdiff : v ⬝ᵥ (E *ᵥ v) = v ⬝ᵥ (Atilde *ᵥ v) - (1 + 3 * tau) * (v ⬝ᵥ (A' *ᵥ v)) := by
        simp [E, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
      rw [hdiff] at hEv
      have htauA' : (n : ℝ) * ((2 ^ p : ℕ) : ℝ)⁻¹ * (v ⬝ᵥ v) ≤ tau * (v ⬝ᵥ (A' *ᵥ v)) := by
        have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg _
        calc (n : ℝ) * ((2 ^ p : ℕ) : ℝ)⁻¹ * (v ⬝ᵥ v)
            ≤ tau * delta ^ 2 * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hn_inv2p_le hvv
          _ = tau * (delta ^ 2 * (v ⬝ᵥ v)) := by ring
          _ ≤ tau * (v ⬝ᵥ (A' *ᵥ v)) := mul_le_mul_of_nonneg_left (hspec_A' v) htau_pos.le
      have habs := abs_le.mp (hEv.trans htauA')
      constructor <;> linarith
    have hAtilde_pd : Atilde.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · change Atildeᴴ = Atilde
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hAtilde_symm
      have h1 := hA'_pd.dotProduct_mulVec_pos hv
      have h2 := (hloew_both v).1
      simp only [star_trivial] at h1 ⊢
      nlinarith
    have hc_l2 : (c' - ctilde) ⬝ᵥ (c' - ctilde) ≤ (tau / 2 * delta) ^ 2 :=
      cutCNew_rounding hn_pos ht_le hcent_exp hAt_pd hquad_t ha_bound hw_real hq_real hq_ge_delta
        hq_pos hs_ge_half hs_pos
    have hball_next :
        Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star ⊆
          Matrix.ellipsoid Atilde ctilde :=
      hball_exact.trans (ellipsoid_subset_of_approx hA'_pd hAtilde_pd hdelta_pos htau_pos
        htau_le16 hball_exact (fun v => (hloew_both v).1) hc_l2)
    have hquad_next : ∀ v : Fin n → ℝ,
        v ⬝ᵥ (Atilde *ᵥ v) ≤ (2 : ℝ) ^ (t + 1) * R ^ 2 * (v ⬝ᵥ v) := fun v => by
      have h1 := (hloew_both v).2
      have h2 := centralCutShape_le_four_thirds hAt_pd ha_ne0 v
      have h3 := hquad_t v
      have hnn : 0 ≤ v ⬝ᵥ (At *ᵥ v) := by
        simpa using hAt_pd.posSemidef.dotProduct_mulVec_nonneg v
      have hfac : (1 + 4 * tau) * (4 / 3 : ℝ) ≤ 2 := by linarith
      calc v ⬝ᵥ (Atilde *ᵥ v)
          ≤ (1 + 4 * tau) * (v ⬝ᵥ (A' *ᵥ v)) := h1
        _ ≤ (1 + 4 * tau) * ((4 / 3 : ℝ) * (v ⬝ᵥ (At *ᵥ v))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((1 + 4 * tau) * (4 / 3 : ℝ)) * (v ⬝ᵥ (At *ᵥ v)) := by ring
        _ ≤ 2 * (v ⬝ᵥ (At *ᵥ v)) := mul_le_mul_of_nonneg_right hfac hnn
        _ ≤ 2 * ((2 : ℝ) ^ t * R ^ 2 * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = (2 : ℝ) ^ (t + 1) * R ^ 2 * (v ⬝ᵥ v) := by rw [pow_succ]; ring
    have hvol_next : MeasureTheory.volume (Matrix.ellipsoid Atilde ctilde) ≤
        ENNReal.ofReal (Real.exp (-((t + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
          MeasureTheory.volume
            (Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
      have htau_le_n : tau ≤ 1 / (16 * (n : ℝ) * ((n : ℝ) + 1)) := by
        dsimp only [tau]; rw [one_div]; push_cast; rfl
      have hlt := volume_perturbed_lt hAt_pd hAtilde_pd ha_ne0 rfl ct ctilde htau_pos
        htau_le_n (fun v => (hloew_both v).2)
      calc MeasureTheory.volume (Matrix.ellipsoid Atilde ctilde)
          ≤ ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) *
              MeasureTheory.volume (Matrix.ellipsoid At ct) := hlt.le
        _ ≤ ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) *
              (ENNReal.ofReal (Real.exp (-(t : ℝ) / (4 * ((n : ℝ) + 1)))) *
                MeasureTheory.volume
                  (Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)) :=
            mul_le_mul_of_nonneg_left hvol_t bot_le
        _ = ENNReal.ofReal (Real.exp (-((t + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
              MeasureTheory.volume
                (Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 3; push_cast; ring
    obtain ⟨hguard_vec, hguard_mat⟩ := cut_cap_guards hcap_ge hx_le_R hAtilde_pd hquad_next
      (hball_next (Matrix.center_mem_ellipsoid _ _))
    have hstep_eq : st' = (false, false, cNew, ANew) := by
      have hst_eq : st = (false, false, st.2.2.1, st.2.2.2) := by
        rcases st with ⟨f1, f2, cH, AH⟩
        simp only at hst_not_found hst_not_fail
        subst hst_not_found; subst hst_not_fail; rfl
      dsimp only [st', par]
      rw [hst_eq]
      exact ellipsoidStep_eq_update hfind hnot_qle hs_pos.ne' hguard_vec hguard_mat
    rw [hstep_eq]
    exact ⟨rfl, hAtilde_pd, hball_next, hquad_next, hvol_next⟩

/-- Once `st.1 = true`, `ellipsoidStep` keeps `st.1 = true`. -/
private theorem ellipsoidStep_of_found (par : EllipsoidParams) {st : EllipsoidState}
    (h : st.1 = true) : (ellipsoidStep par st).1 = true := by
  rw [ellipsoidStep_eq]
  simp [h]

/-- Completeness invariant preserved across all iterations `t ≤ khachNumIters + 1`. -/
private theorem ellipsoid_step_invariant {C : List LinearInequality}
    (hn_pos : 1 ≤ sysMaxCols C) (hfeas : C ∈ LPFeasibility) :
    let n := sysMaxCols C
    let m := C.length
    let b := sysMaxBitSize C
    let e1 := khachE1 n m b
    let e2 := khachE2 n m b
    let hprec := khachHalfPrec n m b
    let p := 2 * hprec
    let numIters := khachNumIters n m b
    let R : ℝ := ((2 ^ e1 : ℕ) : ℝ)
    let delta : ℝ := ((2 ^ e2 : ℕ) : ℝ)⁻¹
    let par : EllipsoidParams :=
      (C, n, (2 : ℤ) ^ hprec, (2 : ℤ) ^ p, (2 : ℤ) ^ (p - e1), (2 : ℤ) ^ (khachCapExp n m b))
    let init : EllipsoidState :=
      (false, false, List.replicate n 0, initShape n ((2 : ℤ) ^ (2 * e1 + p)))
    ∃ x_star : Fin n → ℝ,
      ∀ t : ℕ, t ≤ numIters + 1 →
        let st := (ellipsoidStep par)^[t] init
        st.1 = true ∨
          (st.2.1 = false ∧
            (decodeMat n p st.2.2.2).PosDef ∧
            Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star ⊆
              Matrix.ellipsoid (decodeMat n p st.2.2.2) (decodeVec n p st.2.2.1) ∧
            (∀ v : Fin n → ℝ,
              v ⬝ᵥ (decodeMat n p st.2.2.2 *ᵥ v) ≤ (2 : ℝ) ^ t * R ^ 2 * (v ⬝ᵥ v)) ∧
            MeasureTheory.volume
              (Matrix.ellipsoid (decodeMat n p st.2.2.2) (decodeVec n p st.2.2.1)) ≤
              ENNReal.ofReal (Real.exp (-(t : ℝ) / (4 * ((n : ℝ) + 1)))) *
                MeasureTheory.volume
                  (Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)) := by
  intro n m b e1 e2 hprec p numIters R delta par init
  obtain ⟨x_star, hx_star_bd, hball_init, hball_feas⟩ :=
    perturbation_feasible_ball hn_pos (sysMaxCols_ge C) hfeas
  obtain ⟨_, hCbounds⟩ := sysMaxBitSize_bounds C
  have h2p_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have hR_pos : (0 : ℝ) < R := by dsimp only [R]; positivity
  have hx_le_R : ∀ i : Fin n, |x_star i| ≤ R := fun i => by
    have hpow : 2 ^ khachE0 n m b ≤ 2 ^ e1 :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp only [e1]; rw [khachE1_eq]; omega)
    have hpowR : ((2 ^ khachE0 n m b : ℕ) : ℝ) ≤ R := by
      dsimp only [R]; exact_mod_cast hpow
    exact (hx_star_bd i).trans hpowR
  refine ⟨x_star, fun t => ?_⟩
  induction t with
  | zero =>
    intro _
    right
    dsimp only [Function.iterate_zero, id_eq, init]
    have hA0 : decodeMat n p (initShape n ((2 : ℤ) ^ (2 * e1 + p))) =
        (R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      have hent_eq : ((initShape n ((2 : ℤ) ^ (2 * e1 + p))).getD i.1 []).getD j.1 0 =
          if i.1 == j.1 then ((2 : ℤ) ^ (2 * e1 + p)) else 0 := by
        rw [initShape_eq, getD_map_range n _ [] i.isLt, getD_map_range n _ 0 j.isLt]
      simp only [decodeMat, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hent_eq]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, ↓reduceIte, Int.cast_pow, Int.cast_ofNat, mul_one, R]
        have hpow : ((2 : ℝ) ^ (2 * e1 + p)) = ((2 ^ e1 : ℕ) : ℝ) ^ 2 * ((2 ^ p : ℕ) : ℝ) := by
          push_cast; rw [pow_add, pow_mul, ← pow_mul, mul_comm 2 e1, pow_mul]
        rw [hpow, mul_div_cancel_right₀ _ h2p_pos.ne']
      · have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hij, Int.cast_zero, zero_div, mul_zero]
    have hc0 : decodeVec n p (List.replicate n 0) = 0 := by
      ext i
      simp only [decodeVec, Pi.zero_apply]
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate, Int.cast_zero,
        zero_div]
    rw [hA0, hc0]
    refine ⟨rfl, Matrix.PosDef.sq_smul_one hR_pos.ne', hball_init, ?_, ?_⟩
    · intro v
      simp only [pow_zero, one_mul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul, le_refl]
    · simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, one_mul,
        le_refl]
  | succ t ih =>
    intro ht_le
    rcases ih (by omega) with hfound | ⟨hfail, hAt_pd, hball_t, hquad_t, hvol_t⟩
    · left
      rw [Function.iterate_succ_apply']
      exact ellipsoidStep_of_found par hfound
    · rw [Function.iterate_succ_apply']
      set st := (ellipsoidStep par)^[t] init
      cases hst_found : st.1 with
      | true =>
        left
        exact ellipsoidStep_of_found par hst_found
      | false =>
        have he1_le_p : e1 ≤ 2 * hprec := by dsimp only [hprec]; rw [khachHalfPrec_eq]; omega
        have he2_le_h : e2 + 2 ≤ hprec := by dsimp only [hprec]; rw [khachHalfPrec_eq]; omega
        have hloew_exp : 4 * n + 6 + 2 * e2 ≤ 2 * hprec := by
          dsimp only [hprec]; rw [khachHalfPrec_eq]; omega
        have hcent_exp : (4 * n + 10) + b + numIters + 2 * e1 + 3 * e2 ≤ hprec := by
          dsimp only [hprec]; rw [khachHalfPrec_eq]; omega
        have hcap_ge : t + 2 + 2 * e1 + 2 * hprec ≤ khachCapExp n m b := by
          rw [khachCapExp_eq]; dsimp only [hprec, numIters, e1]; omega
        exact ellipsoid_one_step (n := n) (b := b) (e1 := e1) (e2 := e2) (hprec := hprec)
          (numIters := numIters) (capExp := khachCapExp n m b) (t := t)
          hn_pos (by omega) he1_le_p he2_le_h hloew_exp hcent_exp hcap_ge
          hCbounds hx_le_R hball_feas hst_found hfail hAt_pd hball_t hquad_t hvol_t

/-- **Completeness of `lpFeasible`**: if `C ∈ LPFeasibility`, then `lpFeasible C = true`. -/
theorem lpFeasible_of_mem {C : List LinearInequality} (hfeas : C ∈ LPFeasibility) :
    lpFeasible C = true := by
  rw [lpFeasible_eq]
  dsimp only
  set n := sysMaxCols C
  by_cases hn0 : n = 0
  · simp only [hn0, decide_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
    obtain ⟨x, hx⟩ := hfeas
    intro c hc
    have hlen : c.coeffs.length = 0 := Nat.eq_zero_of_le_zero (hn0 ▸ sysMaxCols_ge C c hc)
    have hcx := hx c hc
    rw [hlen] at hcx
    simp only [Finset.range_zero, Finset.sum_empty] at hcx
    exact_mod_cast hcx
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
    set m := C.length
    set b := sysMaxBitSize C
    set e1 := khachE1 n m b
    set e2 := khachE2 n m b
    set hprec := khachHalfPrec n m b
    set p := 2 * hprec
    set numIters := khachNumIters n m b
    set R : ℝ := ((2 ^ e1 : ℕ) : ℝ)
    set delta : ℝ := ((2 ^ e2 : ℕ) : ℝ)⁻¹
    obtain ⟨x_star, hinv⟩ := ellipsoid_step_invariant hn_pos hfeas
    rcases hinv (numIters + 1) le_rfl with hfound | ⟨_, _, hball, _, hvol⟩
    · exact hfound
    · exfalso
      have hR_pos : (0 : ℝ) < R := by dsimp only [R]; positivity
      have hdelta_pos : (0 : ℝ) < delta := by dsimp only [delta]; positivity
      have hvol_le : MeasureTheory.volume
          (Matrix.ellipsoid ((delta ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x_star) ≤
          ENNReal.ofReal (Real.exp (-((numIters + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
            MeasureTheory.volume
              (Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) :=
        (MeasureTheory.measure_mono hball).trans hvol
      rw [Matrix.volume_ellipsoid_sq_smul_one hdelta_pos x_star,
        Matrix.volume_ellipsoid_sq_smul_one hR_pos 0, Fintype.card_fin, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hvol_le
      have hunit_pos := Matrix.volume_ellipsoid_one_zero_pos (ι := Fin n)
      have hunit_top := Matrix.volume_ellipsoid_one_zero_lt_top (ι := Fin n)
      have hreal_le : delta ^ n ≤
          Real.exp (-((numIters + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1))) * R ^ n := by
        by_contra hgt
        push Not at hgt
        have hlt_of : ENNReal.ofReal
            (Real.exp (-((numIters + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1))) * R ^ n) <
            ENNReal.ofReal (delta ^ n) :=
          (ENNReal.ofReal_lt_ofReal_iff (pow_pos hdelta_pos n)).mpr hgt
        have hlt_vol := ENNReal.mul_lt_mul_left hunit_pos.ne' hunit_top.ne hlt_of
        exact not_lt_of_ge hvol_le hlt_vol
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hRd_lt : (R / delta) ^ n <
          Real.exp (((numIters + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1))) := by
        have hRd_eq : R / delta = (2 : ℝ) ^ (e1 + e2) := by
          dsimp only [R, delta]
          rw [div_inv_eq_mul]
          push_cast
          rw [← pow_add]
        rw [hRd_eq, ← pow_mul]
        have h1 : (2 : ℝ) ^ ((e1 + e2) * n) < (Real.exp 1) ^ ((e1 + e2) * n) := by
          have hexp_pos : 0 < (e1 + e2) * n := by
            have : 0 < e1 := by dsimp only [e1]; rw [khachE1_eq]; omega
            positivity
          exact pow_lt_pow_left₀ h2_lt_e (by norm_num) hexp_pos.ne'
        rw [← Real.exp_nat_mul, mul_one] at h1
        have h2 : (((e1 + e2) * n : ℕ) : ℝ) ≤
            ((numIters + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)) := by
          rw [le_div_iff₀ (by positivity)]
          have : (e1 + e2) * n * (4 * (n + 1)) ≤ numIters + 1 := by
            dsimp only [numIters]; rw [khachNumIters_eq]; nlinarith
          have hR : (((e1 + e2) * n * (4 * (n + 1)) : ℕ) : ℝ) ≤ ((numIters + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at hR ⊢
          linarith
        exact lt_of_lt_of_le h1 (Real.exp_le_exp.mpr h2)
      have hcontra : Real.exp (-((numIters + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1))) * R ^ n <
          delta ^ n := by
        rw [neg_div, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
        have h := mul_lt_mul_of_pos_right hRd_lt (pow_pos hdelta_pos n)
        rw [div_pow, div_mul_cancel₀ _ (pow_pos hdelta_pos n).ne'] at h
        linarith
      linarith

/-- **Main soundness and completeness theorem for `lpFeasible`**:
`lpFeasible C = true ↔ C ∈ Cslib.Complexity.LPFeasibility`. -/
theorem lpFeasible_eq_true_iff (C : List LinearInequality) :
    lpFeasible C = true ↔ C ∈ LPFeasibility :=
  ⟨mem_of_lpFeasible, lpFeasible_of_mem⟩

end MainSoundnessAndCompleteness

end Papers.arxiv_1610_04711
