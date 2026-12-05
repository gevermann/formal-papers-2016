module

/- Source paper attribution (adapted work):
   Adapted from: Sethupathy Subramanian, Udaya Kumar, "Stable Galerkin Finite Element Scheme for
   the Simulation of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields",
   arXiv:1608.01185v2 (2016; revised 2026-06-04), https://arxiv.org/abs/1608.01185,
   DOI: 10.1049/iet-smt.2016.0162.
   Copyright: Postprint subject to Institution of Engineering and Technology Copyright
   (Copyright (c) 2016 the author(s) / IET); licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source text; no endorsement
   by the original authors or copyright holder is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Analytical 1D Difference-Equation Solution and Peak Error Bound

Formalization under standard Lean axioms of the 1D analytical difference-equation theory and
peak oscillation error analysis from Subramanian and Kumar (`arXiv:1608.01185v2`):

1. **1D Difference Equations & BVP Uniqueness**: `Papers.arxiv_1608_01185.diffOp1D`,
   `Papers.arxiv_1608_01185.pulseField`, `Papers.arxiv_1608_01185.galerkinRhs1D`,
   `Papers.arxiv_1608_01185.proposedRhs1D`, and `Papers.arxiv_1608_01185.eq_on_of_diffOp1D_eq`
   (valid for every `Pe ≠ -1`, including `Pe = 1`).
2. **Five-Subdomain Analytical Solution**: generic `Papers.arxiv_1608_01185.fiveDomainSol` over
   subdomains `B`, `F`, `C`, `G`, `D` (`mf = mg = 3`, `1 ≤ mc` for interior joins) and
   instantiations `Papers.arxiv_1608_01185.galerkinSol1D` and
   `Papers.arxiv_1608_01185.proposedSol1D`, proving BCs, all four joining equalities, and global
   interior satisfaction for all `Pe > 0` (`Pe ≠ 1`) and `mb mc md : ℕ`.
3. **Oscillation Error Evaluation**: `Papers.arxiv_1608_01185.oscillationError` evaluated in closed
   form in both `r = pecletRatio Pe` and `Pe` for both schemes (for `1 ≤ mc`).
4. **Peak Error Calculus & `< 5%` Bound**: derivative and monotonicity of
   `Papers.arxiv_1608_01185.proposedRelError`, global bound
   `|proposedRelError Pe| ≤ 1 / 27 < 1 / 20` for `1 ≤ Pe` (strict `< 5%` of `|B|` when `B ≠ 0`,
   equality at `Pe = 2`), `O(Pe⁻²)` decay, Galerkin limit `1 / 3` as `Pe → ∞`, and witnesses at
   `(Pe = 2, Δz = 1/4, mc = 9, mb = md = 30)`, `(Pe = 200, Δz = 1/5, mc = 12, mb = md = 38)`, and
   `(Pe = 400, Δz = 17/100, mc = 15, mb = md = 46)`.

## Main declarations

* `Papers.arxiv_1608_01185.diffOp1D`, `Papers.arxiv_1608_01185.pulseField`,
  `Papers.arxiv_1608_01185.galerkinRhs1D`, `Papers.arxiv_1608_01185.proposedRhs1D`,
  `Papers.arxiv_1608_01185.eq_on_of_diffOp1D_eq`,
  `Papers.arxiv_1608_01185.not_eq_on_diffOp1D_neg_one_witness`.
* `Papers.arxiv_1608_01185.pecletRatio`, `Papers.arxiv_1608_01185.pecletRatio_ne_zero`,
  `Papers.arxiv_1608_01185.pecletRatio_ne_one`, `Papers.arxiv_1608_01185.lam`,
  `Papers.arxiv_1608_01185.ypc`,
  `Papers.arxiv_1608_01185.ypfGalerkin`, `Papers.arxiv_1608_01185.ypgGalerkin`,
  `Papers.arxiv_1608_01185.ypfProposed`, `Papers.arxiv_1608_01185.ypgProposed`.
* `Papers.arxiv_1608_01185.coeffG2`, `Papers.arxiv_1608_01185.coeffC2`,
  `Papers.arxiv_1608_01185.coeffF2`,
  `Papers.arxiv_1608_01185.coeffB2`, `Papers.arxiv_1608_01185.coeffB1`,
  `Papers.arxiv_1608_01185.coeffF1`,
  `Papers.arxiv_1608_01185.coeffC1`, `Papers.arxiv_1608_01185.coeffG1`,
  `Papers.arxiv_1608_01185.coeffD1`,
  `Papers.arxiv_1608_01185.domainBSol`, `Papers.arxiv_1608_01185.domainFSol`,
  `Papers.arxiv_1608_01185.domainCSol`, `Papers.arxiv_1608_01185.domainGSol`,
  `Papers.arxiv_1608_01185.domainDSol`, `Papers.arxiv_1608_01185.fiveDomainSol`,
  `Papers.arxiv_1608_01185.galerkinSol1D`, `Papers.arxiv_1608_01185.proposedSol1D`,
  `Papers.arxiv_1608_01185.galerkinSol1D_valid`, `Papers.arxiv_1608_01185.proposedSol1D_valid`.
* `Papers.arxiv_1608_01185.oscillationError`, `Papers.arxiv_1608_01185.galerkinC2`,
  `Papers.arxiv_1608_01185.proposedC2`,
  `Papers.arxiv_1608_01185.oscillationError_proposedC2_eq_ratio`,
  `Papers.arxiv_1608_01185.oscillationError_proposedC2_eq_pe`,
  `Papers.arxiv_1608_01185.oscillationError_galerkinC2_eq_ratio`,
  `Papers.arxiv_1608_01185.oscillationError_galerkinC2_eq_pe`.
* `Papers.arxiv_1608_01185.proposedRelError`, `Papers.arxiv_1608_01185.galerkinRelError`,
  `Papers.arxiv_1608_01185.hasDerivAt_proposedRelError`,
  `Papers.arxiv_1608_01185.proposedRelError_antitoneOn`,
  `Papers.arxiv_1608_01185.proposedRelError_monotoneOn`,
  `Papers.arxiv_1608_01185.abs_proposedRelError_le`,
  `Papers.arxiv_1608_01185.abs_proposedRelError_lt`,
  `Papers.arxiv_1608_01185.abs_oscillationError_proposed_le`,
  `Papers.arxiv_1608_01185.abs_oscillationError_proposed_lt`,
  `Papers.arxiv_1608_01185.abs_proposedRelError_le_inv_sq`,
  `Papers.arxiv_1608_01185.tendsto_proposedRelError_atTop`,
  `Papers.arxiv_1608_01185.tendsto_galerkinRelError_atTop`,
  `Papers.arxiv_1608_01185.witness_proposed_pe2`,
  `Papers.arxiv_1608_01185.witness_galerkin_pe200`,
  `Papers.arxiv_1608_01185.witness_proposed_pe400`.

## Source correspondence

* `iet_SS_UK.tex` (`arXiv:1608.01185v2`):
  - Section 2.1, Eqs. (4) and (9): `Papers.arxiv_1608_01185.diffOp1D`,
    `Papers.arxiv_1608_01185.galerkinRhs1D`, `Papers.arxiv_1608_01185.proposedRhs1D`.
  - Appendix 4.2 (Fig. 8, Eqs. (46)–(53)):
    `Papers.arxiv_1608_01185.pecletRatio`, `Papers.arxiv_1608_01185.lam`,
    `Papers.arxiv_1608_01185.ypc`,
    `Papers.arxiv_1608_01185.ypfGalerkin`, `Papers.arxiv_1608_01185.ypgGalerkin`,
    `Papers.arxiv_1608_01185.ypfProposed`, `Papers.arxiv_1608_01185.ypgProposed`,
    `Papers.arxiv_1608_01185.coeffG2`–`Papers.arxiv_1608_01185.coeffD1`,
    `Papers.arxiv_1608_01185.fiveDomainSol`,
    `Papers.arxiv_1608_01185.galerkinSol1D_valid`,
    `Papers.arxiv_1608_01185.proposedSol1D_valid`.
  - Appendix 4.2.1, Eqs. (54)–(56):
    `Papers.arxiv_1608_01185.oscillationError`,
    `Papers.arxiv_1608_01185.oscillationError_proposedC2_eq_ratio`,
    `Papers.arxiv_1608_01185.oscillationError_proposedC2_eq_pe`,
    `Papers.arxiv_1608_01185.oscillationError_galerkinC2_eq_ratio`,
    `Papers.arxiv_1608_01185.oscillationError_galerkinC2_eq_pe`,
    `Papers.arxiv_1608_01185.hasDerivAt_proposedRelError`,
    `Papers.arxiv_1608_01185.abs_proposedRelError_le`,
    `Papers.arxiv_1608_01185.abs_oscillationError_proposed_lt`,
    `Papers.arxiv_1608_01185.tendsto_galerkinRelError_atTop`,
    `Papers.arxiv_1608_01185.witness_proposed_pe2`,
    `Papers.arxiv_1608_01185.witness_galerkin_pe200`,
    `Papers.arxiv_1608_01185.witness_proposed_pe400`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01185

/-! ### 1D Difference Operator, Pulse Field, and BVP Uniqueness -/

noncomputable section DifferenceBVP

/-- Three-point 1D Galerkin finite-element convection-diffusion difference operator at node `k`:
`(-1 - Pe) Y(k - 1) + 2 Y(k) + (-1 + Pe) Y(k + 1)`. -/
def diffOp1D (Pe : ℝ) (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  (-1 - Pe) * Y (k - 1) + 2 * Y k + (-1 + Pe) * Y (k + 1)
theorem diffOp1D_def (Pe : ℝ) (Y : ℕ → ℝ) (k : ℕ) :
    diffOp1D Pe Y k = (-1 - Pe) * Y (k - 1) + 2 * Y k + (-1 + Pe) * Y (k + 1) := rfl
@[simp] theorem diffOp1D_const (Pe c : ℝ) (k : ℕ) : diffOp1D Pe (fun _ ↦ c) k = 0 := by
  rw [diffOp1D_def]; ring
@[simp, grind =] theorem diffOp1D_zero (Pe : ℝ) (k : ℕ) : diffOp1D Pe 0 k = 0 :=
  diffOp1D_const Pe 0 k
@[simp] theorem diffOp1D_add (Pe : ℝ) (Y₁ Y₂ : ℕ → ℝ) (k : ℕ) :
    diffOp1D Pe (fun i ↦ Y₁ i + Y₂ i) k = diffOp1D Pe Y₁ k + diffOp1D Pe Y₂ k := by
  simp only [diffOp1D_def]; ring
@[simp] theorem diffOp1D_neg (Pe : ℝ) (Y : ℕ → ℝ) (k : ℕ) :
    diffOp1D Pe (fun i ↦ -Y i) k = -diffOp1D Pe Y k := by simp only [diffOp1D_def]; ring
@[simp] theorem diffOp1D_sub (Pe : ℝ) (Y₁ Y₂ : ℕ → ℝ) (k : ℕ) :
    diffOp1D Pe (fun i ↦ Y₁ i - Y₂ i) k = diffOp1D Pe Y₁ k - diffOp1D Pe Y₂ k := by
  simp only [diffOp1D_def]; ring
@[simp] theorem diffOp1D_smul (Pe c : ℝ) (Y : ℕ → ℝ) (k : ℕ) :
    diffOp1D Pe (fun i ↦ c * Y i) k = c * diffOp1D Pe Y k := by simp only [diffOp1D_def]; ring

/-- Discrete boxcar pulse field equal to `B` on `mb + 2 ≤ k ≤ mb + mc + 4` and `0` elsewhere. -/
def pulseField (B : ℝ) (mb mc k : ℕ) : ℝ :=
  if mb + 2 ≤ k ∧ k ≤ mb + mc + 4 then B else 0
theorem pulseField_def (B : ℝ) (mb mc k : ℕ) :
    pulseField B mb mc k = if mb + 2 ≤ k ∧ k ≤ mb + mc + 4 then B else 0 := rfl
@[simp, grind =] theorem pulseField_of_lt (B : ℝ) {mb mc k : ℕ} (hk : k < mb + 2) :
    pulseField B mb mc k = 0 := by
  simp only [pulseField_def]; split_ifs with h <;> first | omega | rfl
@[simp, grind =] theorem pulseField_of_mem (B : ℝ) {mb mc k : ℕ} (h₁ : mb + 2 ≤ k)
    (h₂ : k ≤ mb + mc + 4) : pulseField B mb mc k = B := by
  simp only [pulseField_def, h₁, h₂, and_self, ↓reduceIte]
@[simp, grind =] theorem pulseField_of_gt (B : ℝ) {mb mc k : ℕ} (hk : mb + mc + 4 < k) :
    pulseField B mb mc k = 0 := by
  simp only [pulseField_def]; split_ifs with h <;> first | omega | rfl

/-- Standard Galerkin right-hand side `2 * Pe * dz * ((Bx(k-1) + 4 Bx(k) + Bx(k+1)) / 6)`. -/
def galerkinRhs1D (Pe dz : ℝ) (Bx : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * Pe * dz * ((Bx (k - 1) + 4 * Bx k + Bx (k + 1)) / 6)
theorem galerkinRhs1D_def (Pe dz : ℝ) (Bx : ℕ → ℝ) (k : ℕ) :
    galerkinRhs1D Pe dz Bx k = 2 * Pe * dz * ((Bx (k - 1) + 4 * Bx k + Bx (k + 1)) / 6) := rfl

/-- Proposed averaged-input right-hand side
`2 * Pe * dz * ((Bx(k-1) + 2 Bx(k) + Bx(k+1)) / 4)`. -/
def proposedRhs1D (Pe dz : ℝ) (Bx : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * Pe * dz * ((Bx (k - 1) + 2 * Bx k + Bx (k + 1)) / 4)
theorem proposedRhs1D_def (Pe dz : ℝ) (Bx : ℕ → ℝ) (k : ℕ) :
    proposedRhs1D Pe dz Bx k = 2 * Pe * dz * ((Bx (k - 1) + 2 * Bx k + Bx (k + 1)) / 4) := rfl

private theorem weighted_pulse_stencil (w B : ℝ) (hw : w + 2 ≠ 0) (mb mc : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) :
    (pulseField B mb mc (k - 1) + w * pulseField B mb mc k + pulseField B mb mc (k + 1)) /
        (w + 2) =
      if k ≤ mb then 0
      else if k = mb + 1 then B / (w + 2)
      else if k = mb + 2 then (w + 1) * B / (w + 2)
      else if k ≤ mb + mc + 3 then B
      else if k = mb + mc + 4 then (w + 1) * B / (w + 2)
      else if k = mb + mc + 5 then B / (w + 2)
      else 0 := by
  simp only [pulseField_def]; split_ifs <;> first | omega | (field_simp [hw]; ring)

/-- Discrete 1D convection-diffusion BVP uniqueness: for every `Pe ≠ -1` (in particular every
`Pe > 0`, including `Pe = 1`) and `N ≥ 1`, any two grid functions agreeing at `0`, satisfying
`Y (N - 1) = Y N`, and having equal `diffOp1D Pe` values on `1 ≤ k ≤ N - 1` agree on all
`k ≤ N`. -/
theorem eq_on_of_diffOp1D_eq {Pe : ℝ} (hPe : Pe ≠ -1) {N : ℕ} (hN : 1 ≤ N)
    {Y₁ Y₂ : ℕ → ℝ} (h0 : Y₁ 0 = Y₂ 0)
    (hR₁ : Y₁ (N - 1) = Y₁ N) (hR₂ : Y₂ (N - 1) = Y₂ N)
    (hInt : ∀ k, 1 ≤ k → k ≤ N - 1 → diffOp1D Pe Y₁ k = diffOp1D Pe Y₂ k) :
    ∀ k ≤ N, Y₁ k = Y₂ k := by
  let D : ℕ → ℝ := fun k ↦ Y₁ k - Y₂ k
  have hPeNeg : -1 - Pe ≠ 0 := fun h ↦ hPe (by linarith)
  have hDN : ∀ j, j ≤ N → D (N - j) = D N := by
    intro j; induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj; rcases j with _ | _ | j
      · simp [D]
      · simp [D, hR₁, hR₂]
      · have hDk : D (N - (j + 1)) = D N := ih (j + 1) (by omega) (by omega)
        have hDk1 : D (N - j) = D N := ih j (by omega) (by omega)
        have hdiff : diffOp1D Pe D (N - (j + 1)) = 0 := by
          simp only [D, diffOp1D_sub, hInt (N - (j + 1)) (by omega) (by omega), sub_self]
        rw [diffOp1D_def, show N - (j + 1) - 1 = N - (j + 2) by omega,
          show N - (j + 1) + 1 = N - j by omega, hDk, hDk1] at hdiff
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp (show (-1 - Pe) * (D (N - (j + 2)) - D N) = 0 by linarith)).resolve_left
            hPeNeg)
  have hD0 : D N = 0 := by simpa [D, h0] using (hDN N le_rfl).symm
  intro k hk
  have hDk : D k = D N := by
    have h := hDN (N - k) (Nat.sub_le N k); rwa [show N - (N - k) = k by omega] at h
  exact sub_eq_zero.mp (hDk.trans hD0)

/-- Sharpness witness for `Papers.arxiv_1608_01185.eq_on_of_diffOp1D_eq`: at `Pe = -1`, the
homogeneous discrete BVP admits a nonzero solution for every `N ≥ 2`. -/
theorem not_eq_on_diffOp1D_neg_one_witness {N : ℕ} (hN : 2 ≤ N) :
    ∃ Y : ℕ → ℝ, Y 0 = 0 ∧ Y (N - 1) = Y N ∧
      (∀ k, 1 ≤ k → k ≤ N - 1 → diffOp1D (-1) Y k = 0) ∧ Y N ≠ 0 := by
  refine ⟨fun k ↦ if k = 0 then 0 else 1, rfl, ?_, ?_, by simp [show N ≠ 0 by omega]⟩
  · simp [show N - 1 ≠ 0 by omega, show N ≠ 0 by omega]
  · intro k hk _; simp [diffOp1D_def, show k ≠ 0 by omega]; norm_num

end DifferenceBVP

/-! ### Characteristic Ratio, Particular Solutions, and Five-Subdomain Solution -/

noncomputable section FiveDomainAnalytical

/-- Characteristic root `r = (-1 - Pe) / (-1 + Pe)` of the homogeneous difference equation. -/
def pecletRatio (Pe : ℝ) : ℝ := (-1 - Pe) / (-1 + Pe)
theorem pecletRatio_def (Pe : ℝ) : pecletRatio Pe = (-1 - Pe) / (-1 + Pe) := rfl

/-- For `Pe > 0` with `Pe ≠ 1`, `pecletRatio Pe ≠ 0`. -/
theorem pecletRatio_ne_zero {Pe : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1) : pecletRatio Pe ≠ 0 :=
  div_ne_zero (by linarith) (fun h ↦ hPe1 (by linarith))

/-- For `Pe > 0` with `Pe ≠ 1`, `pecletRatio Pe ≠ 1`. -/
theorem pecletRatio_ne_one {Pe : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1) : pecletRatio Pe ≠ 1 := by
  rw [pecletRatio_def]; intro h
  linarith [(div_eq_one_iff_eq (fun h0 ↦ hPe1 (by linarith))).mp h]

private theorem pecletRatio_char_poly {Pe : ℝ} (hPe1 : Pe ≠ 1) :
    (-1 - Pe) + 2 * pecletRatio Pe + (-1 + Pe) * pecletRatio Pe ^ 2 = 0 := by
  rw [pecletRatio_def]; field_simp [show -1 + Pe ≠ 0 from fun h ↦ hPe1 (by linarith)]; ring

private theorem pecletRatio_sub_one {Pe : ℝ} (hPe1 : Pe ≠ 1) :
    pecletRatio Pe - 1 = (-2 * Pe) / (-1 + Pe) := by
  rw [pecletRatio_def]; field_simp [show -1 + Pe ≠ 0 from fun h ↦ hPe1 (by linarith)]; ring

private theorem diffOp1D_homog {Pe a b : ℝ} (hPe1 : Pe ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    diffOp1D Pe (fun i ↦ a + b * pecletRatio Pe ^ i) k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [diffOp1D_def, show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega]
  have hid : (-1 - Pe) * (a + b * pecletRatio Pe ^ m) + 2 * (a + b * pecletRatio Pe ^ (m + 1)) +
      (-1 + Pe) * (a + b * pecletRatio Pe ^ (m + 2)) =
    b * pecletRatio Pe ^ m * ((-1 - Pe) + 2 * pecletRatio Pe + (-1 + Pe) * pecletRatio Pe ^ 2) := by
    ring
  rw [hid, pecletRatio_char_poly hPe1, mul_zero]

private theorem stencil_add_homog {Pe a b : ℝ} (hPe1 : Pe ≠ 1) (p : ℕ → ℝ) (m : ℕ) :
    (-1 - Pe) * (a + b * pecletRatio Pe ^ m + p m) +
      2 * (a + b * pecletRatio Pe ^ (m + 1) + p (m + 1)) +
      (-1 + Pe) * (a + b * pecletRatio Pe ^ (m + 1 + 1) + p (m + 1 + 1)) =
    (-1 - Pe) * p m + 2 * p (m + 1) + (-1 + Pe) * p (m + 1 + 1) := by
  have h := diffOp1D_homog hPe1 (a := a) (b := b) (k := m + 1) (by omega)
  rw [diffOp1D_def, Nat.add_sub_cancel] at h; linarith

/-- Normalized flux-step scale `λ = B * Δz`. -/
def lam (B dz : ℝ) : ℝ := B * dz
theorem lam_def (B dz : ℝ) : lam B dz = B * dz := rfl

/-- Particular solution on subdomain `C`, indexed on `ℤ` to handle `mc = 0`. -/
def ypc (lam : ℝ) (n : ℤ) : ℝ := lam * n
theorem ypc_def (lam : ℝ) (n : ℤ) : ypc lam n = lam * n := rfl
@[simp, grind =] theorem ypc_zero (lam : ℝ) : ypc lam 0 = 0 := by simp [ypc_def]

private theorem ypc_stencil (Pe lam : ℝ) (n : ℤ) :
    (-1 - Pe) * ypc lam (n - 1) + 2 * ypc lam n + (-1 + Pe) * ypc lam (n + 1) = 2 * Pe * lam := by
  simp only [ypc_def, Int.cast_sub, Int.cast_add, Int.cast_one]; ring

/-- Particular solution on the left transition subdomain `F` for the Galerkin scheme. -/
def ypfGalerkin (lam r n : ℝ) : ℝ :=
  -(lam / 24) * n ^ 4 + (lam * (r - 2) / (6 * (r - 1))) * n ^ 3 +
    (lam * (r ^ 2 - 5) / (8 * (r - 1) ^ 2)) * n ^ 2 -
    (lam * (r ^ 3 - 10 * r ^ 2 + 17 * r + 4) / (12 * (r - 1) ^ 3)) * n
theorem ypfGalerkin_def (lam r n : ℝ) :
    ypfGalerkin lam r n = -(lam / 24) * n ^ 4 + (lam * (r - 2) / (6 * (r - 1))) * n ^ 3 +
      (lam * (r ^ 2 - 5) / (8 * (r - 1) ^ 2)) * n ^ 2 -
      (lam * (r ^ 3 - 10 * r ^ 2 + 17 * r + 4) / (12 * (r - 1) ^ 3)) * n := rfl
@[simp, grind =] theorem ypfGalerkin_zero (lam r : ℝ) : ypfGalerkin lam r 0 = 0 := by
  simp [ypfGalerkin_def]

/-- Particular solution on the right transition subdomain `G` for the Galerkin scheme. -/
def ypgGalerkin (lam r n : ℝ) : ℝ :=
  (lam / 24) * n ^ 4 - (lam * (r - 2) / (6 * (r - 1))) * n ^ 3 -
    (lam * (r ^ 2 - 5) / (8 * (r - 1) ^ 2)) * n ^ 2 +
    (lam * (13 * r ^ 3 - 46 * r ^ 2 + 53 * r - 8) / (12 * (r - 1) ^ 3)) * n
theorem ypgGalerkin_def (lam r n : ℝ) :
    ypgGalerkin lam r n = (lam / 24) * n ^ 4 - (lam * (r - 2) / (6 * (r - 1))) * n ^ 3 -
      (lam * (r ^ 2 - 5) / (8 * (r - 1) ^ 2)) * n ^ 2 +
      (lam * (13 * r ^ 3 - 46 * r ^ 2 + 53 * r - 8) / (12 * (r - 1) ^ 3)) * n := rfl
@[simp, grind =] theorem ypgGalerkin_zero (lam r : ℝ) : ypgGalerkin lam r 0 = 0 := by
  simp [ypgGalerkin_def]

/-- Particular solution on the left transition subdomain `F` for the proposed scheme. -/
def ypfProposed (lam r n : ℝ) : ℝ :=
  -(lam / 48) * n ^ 4 + (lam * (r - 2) / (12 * (r - 1))) * n ^ 3 +
    (lam * (7 * r ^ 2 - 8 * r - 11) / (48 * (r - 1) ^ 2)) * n ^ 2 +
    (lam * (r ^ 3 + 8 * r ^ 2 - 19 * r - 2) / (24 * (r - 1) ^ 3)) * n
theorem ypfProposed_def (lam r n : ℝ) :
    ypfProposed lam r n = -(lam / 48) * n ^ 4 + (lam * (r - 2) / (12 * (r - 1))) * n ^ 3 +
      (lam * (7 * r ^ 2 - 8 * r - 11) / (48 * (r - 1) ^ 2)) * n ^ 2 +
      (lam * (r ^ 3 + 8 * r ^ 2 - 19 * r - 2) / (24 * (r - 1) ^ 3)) * n := rfl
@[simp, grind =] theorem ypfProposed_zero (lam r : ℝ) : ypfProposed lam r 0 = 0 := by
  simp [ypfProposed_def]

/-- Particular solution on the right transition subdomain `G` for the proposed scheme. -/
def ypgProposed (lam r n : ℝ) : ℝ :=
  (lam / 48) * n ^ 4 - (lam * (r - 2) / (12 * (r - 1))) * n ^ 3 -
    (lam * (7 * r ^ 2 - 8 * r - 11) / (48 * (r - 1) ^ 2)) * n ^ 2 +
    (lam * (23 * r ^ 3 - 80 * r ^ 2 + 91 * r - 22) / (24 * (r - 1) ^ 3)) * n
theorem ypgProposed_def (lam r n : ℝ) :
    ypgProposed lam r n = (lam / 48) * n ^ 4 - (lam * (r - 2) / (12 * (r - 1))) * n ^ 3 -
      (lam * (7 * r ^ 2 - 8 * r - 11) / (48 * (r - 1) ^ 2)) * n ^ 2 +
      (lam * (23 * r ^ 3 - 80 * r ^ 2 + 91 * r - 22) / (24 * (r - 1) ^ 3)) * n := rfl
@[simp, grind =] theorem ypgProposed_zero (lam r : ℝ) : ypgProposed lam r 0 = 0 := by
  simp [ypgProposed_def]

/-- Complementary-solution coefficient `g₂` on subdomain `G` (`mg = 3`). -/
def coeffG2 (ypg : ℝ → ℝ) (r : ℝ) : ℝ := r * (ypg 2 - ypg 3) / (r ^ 3 * (r - 1))
theorem coeffG2_def (ypg : ℝ → ℝ) (r : ℝ) :
    coeffG2 ypg r = r * (ypg 2 - ypg 3) / (r ^ 3 * (r - 1)) := rfl

/-- Complementary-solution coefficient `c₂` on subdomain `C`. -/
def coeffC2 (ypg : ℝ → ℝ) (lam r : ℝ) (mc : ℕ) : ℝ :=
  r * (ypc lam ((mc : ℤ) - 1) - ypc lam mc) / (r ^ mc * (r - 1)) +
    coeffG2 ypg r / r ^ mc + ypg 1 / (r ^ mc * (r - 1)) + lam / r ^ mc
theorem coeffC2_def (ypg : ℝ → ℝ) (lam r : ℝ) (mc : ℕ) :
    coeffC2 ypg lam r mc = r * (ypc lam ((mc : ℤ) - 1) - ypc lam mc) / (r ^ mc * (r - 1)) +
      coeffG2 ypg r / r ^ mc + ypg 1 / (r ^ mc * (r - 1)) + lam / r ^ mc := rfl

/-- Complementary-solution coefficient `f₂` on subdomain `F` (`mf = 3`). -/
def coeffF2 (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mc : ℕ) : ℝ :=
  r * (ypf 2 - ypf 3) / (r ^ 3 * (r - 1)) + coeffC2 ypg lam r mc / r ^ 3 +
    ypc lam 1 / (r ^ 3 * (r - 1)) + lam / r ^ 3
theorem coeffF2_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mc : ℕ) :
    coeffF2 ypf ypg lam r mc = r * (ypf 2 - ypf 3) / (r ^ 3 * (r - 1)) +
      coeffC2 ypg lam r mc / r ^ 3 + ypc lam 1 / (r ^ 3 * (r - 1)) + lam / r ^ 3 := rfl

/-- Complementary-solution coefficient `b₂` on subdomain `B`. -/
def coeffB2 (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) : ℝ :=
  coeffF2 ypf ypg lam r mc / r ^ mb + ypf 1 / (r ^ mb * (r - 1))
theorem coeffB2_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    coeffB2 ypf ypg lam r mb mc =
      coeffF2 ypf ypg lam r mc / r ^ mb + ypf 1 / (r ^ mb * (r - 1)) := rfl

/-- Complementary-solution constant `b₁ = -b₂` on subdomain `B`. -/
def coeffB1 (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) : ℝ := -coeffB2 ypf ypg lam r mb mc
theorem coeffB1_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    coeffB1 ypf ypg lam r mb mc = -coeffB2 ypf ypg lam r mb mc := rfl

/-- Complementary-solution constant `f₁` on subdomain `F`. -/
def coeffF1 (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) : ℝ :=
  coeffB1 ypf ypg lam r mb mc + coeffB2 ypf ypg lam r mb mc * r ^ mb - coeffF2 ypf ypg lam r mc
theorem coeffF1_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    coeffF1 ypf ypg lam r mb mc =
      coeffB1 ypf ypg lam r mb mc + coeffB2 ypf ypg lam r mb mc * r ^ mb -
        coeffF2 ypf ypg lam r mc := rfl

/-- Complementary-solution constant `c₁` on subdomain `C` (`mf = 3`). -/
def coeffC1 (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) : ℝ :=
  coeffF1 ypf ypg lam r mb mc + coeffF2 ypf ypg lam r mc * r ^ 3 + ypf 3 - coeffC2 ypg lam r mc
theorem coeffC1_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    coeffC1 ypf ypg lam r mb mc =
      coeffF1 ypf ypg lam r mb mc + coeffF2 ypf ypg lam r mc * r ^ 3 + ypf 3 -
        coeffC2 ypg lam r mc := rfl

/-- Complementary-solution constant `g₁` on subdomain `G`. -/
def coeffG1 (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) : ℝ :=
  coeffC1 ypf ypg lam r mb mc + coeffC2 ypg lam r mc * r ^ mc + ypc lam mc - coeffG2 ypg r
theorem coeffG1_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    coeffG1 ypf ypg lam r mb mc =
      coeffC1 ypf ypg lam r mb mc + coeffC2 ypg lam r mc * r ^ mc + ypc lam mc -
        coeffG2 ypg r := rfl

/-- Constant solution `d₁` on subdomain `D` (`mg = 3`, `d₂ = 0`). -/
def coeffD1 (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) : ℝ :=
  coeffG1 ypf ypg lam r mb mc + coeffG2 ypg r * r ^ 3 + ypg 3
theorem coeffD1_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    coeffD1 ypf ypg lam r mb mc =
      coeffG1 ypf ypg lam r mb mc + coeffG2 ypg r * r ^ 3 + ypg 3 := rfl

/-- Local analytical solution on subdomain `B`. -/
def domainBSol (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc nb : ℕ) : ℝ :=
  coeffB1 ypf ypg lam r mb mc + coeffB2 ypf ypg lam r mb mc * r ^ nb
/-- Local analytical solution on subdomain `F`. -/
def domainFSol (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc nf : ℕ) : ℝ :=
  coeffF1 ypf ypg lam r mb mc + coeffF2 ypf ypg lam r mc * r ^ nf + ypf nf
/-- Local analytical solution on subdomain `C`. -/
def domainCSol (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc nc : ℕ) : ℝ :=
  coeffC1 ypf ypg lam r mb mc + coeffC2 ypg lam r mc * r ^ nc + ypc lam nc
/-- Local analytical solution on subdomain `G`. -/
def domainGSol (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc ng : ℕ) : ℝ :=
  coeffG1 ypf ypg lam r mb mc + coeffG2 ypg r * r ^ ng + ypg ng
/-- Local analytical solution on subdomain `D`. -/
def domainDSol (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc _nd : ℕ) : ℝ :=
  coeffD1 ypf ypg lam r mb mc

theorem domainBSol_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc nb : ℕ) :
    domainBSol ypf ypg lam r mb mc nb =
      coeffB1 ypf ypg lam r mb mc + coeffB2 ypf ypg lam r mb mc * r ^ nb := rfl
theorem domainFSol_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc nf : ℕ) :
    domainFSol ypf ypg lam r mb mc nf =
      coeffF1 ypf ypg lam r mb mc + coeffF2 ypf ypg lam r mc * r ^ nf + ypf nf := rfl
theorem domainCSol_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc nc : ℕ) :
    domainCSol ypf ypg lam r mb mc nc =
      coeffC1 ypf ypg lam r mb mc + coeffC2 ypg lam r mc * r ^ nc + ypc lam nc := rfl
theorem domainGSol_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc ng : ℕ) :
    domainGSol ypf ypg lam r mb mc ng =
      coeffG1 ypf ypg lam r mb mc + coeffG2 ypg r * r ^ ng + ypg ng := rfl
theorem domainDSol_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc nd : ℕ) :
    domainDSol ypf ypg lam r mb mc nd = coeffD1 ypf ypg lam r mb mc := rfl

/-- Global five-subdomain analytical solution assembled across `B`, `F`, `C`, `G`, `D`. -/
def fiveDomainSol (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc k : ℕ) : ℝ :=
  if k ≤ mb then domainBSol ypf ypg lam r mb mc k
  else if k ≤ mb + 3 then domainFSol ypf ypg lam r mb mc (k - mb)
  else if k ≤ mb + mc + 3 then domainCSol ypf ypg lam r mb mc (k - (mb + 3))
  else if k ≤ mb + mc + 6 then domainGSol ypf ypg lam r mb mc (k - (mb + mc + 3))
  else domainDSol ypf ypg lam r mb mc (k - (mb + mc + 6))
theorem fiveDomainSol_def (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc k : ℕ) :
    fiveDomainSol ypf ypg lam r mb mc k =
      if k ≤ mb then domainBSol ypf ypg lam r mb mc k
      else if k ≤ mb + 3 then domainFSol ypf ypg lam r mb mc (k - mb)
      else if k ≤ mb + mc + 3 then domainCSol ypf ypg lam r mb mc (k - (mb + 3))
      else if k ≤ mb + mc + 6 then domainGSol ypf ypg lam r mb mc (k - (mb + mc + 3))
      else domainDSol ypf ypg lam r mb mc (k - (mb + mc + 6)) := rfl

@[simp, grind =] theorem domainBSol_zero (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    domainBSol ypf ypg lam r mb mc 0 = 0 := by simp [domainBSol, coeffB1_def]

/-- First joining equality `y_B(mb) = y_F(0)` when `ypf 0 = 0`. -/
theorem domainBSol_end_eq_domainFSol_zero (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ)
    (hypf0 : ypf 0 = 0) :
    domainBSol ypf ypg lam r mb mc mb = domainFSol ypf ypg lam r mb mc 0 := by
  simp only [domainBSol, domainFSol, coeffF1_def, pow_zero, mul_one, Nat.cast_zero, hypf0]; ring

/-- Second joining equality `y_F(3) = y_C(0)`. -/
theorem domainFSol_three_eq_domainCSol_zero (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    domainFSol ypf ypg lam r mb mc 3 = domainCSol ypf ypg lam r mb mc 0 := by
  simp [domainFSol, domainCSol, coeffC1_def]

/-- Third joining equality `y_C(mc) = y_G(0)` when `ypg 0 = 0`. -/
theorem domainCSol_end_eq_domainGSol_zero (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ)
    (hypg0 : ypg 0 = 0) :
    domainCSol ypf ypg lam r mb mc mc = domainGSol ypf ypg lam r mb mc 0 := by
  simp only [domainCSol, domainGSol, coeffG1_def, pow_zero, mul_one, Nat.cast_zero, hypg0]; ring

/-- Fourth joining equality `y_G(3) = y_D(0)`. -/
theorem domainGSol_three_eq_domainDSol_zero (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ) :
    domainGSol ypf ypg lam r mb mc 3 = domainDSol ypf ypg lam r mb mc 0 := by
  simp [domainGSol, domainDSol, coeffD1_def]

private theorem domainBSol_succ_end_eq_domainFSol_one (ypf ypg : ℝ → ℝ) (lam : ℝ) {r : ℝ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (mb mc : ℕ) :
    domainBSol ypf ypg lam r mb mc (mb + 1) = domainFSol ypf ypg lam r mb mc 1 := by
  simp only [domainBSol, domainFSol, coeffF1_def, coeffB2_def, pow_succ, Nat.cast_one]
  field_simp [pow_ne_zero mb hr0, sub_ne_zero.mpr hr1]; ring

private theorem domainFSol_two_eq_domainCSol_neg_one (ypf ypg : ℝ → ℝ) (lam : ℝ) {r : ℝ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (mb mc : ℕ) :
    domainFSol ypf ypg lam r mb mc 2 =
      coeffC1 ypf ypg lam r mb mc + coeffC2 ypg lam r mc / r + ypc lam (-1) := by
  simp only [domainFSol, coeffC1_def, coeffF2_def, ypc_def, Int.cast_neg, Int.cast_one]
  norm_num; field_simp [hr0, sub_ne_zero.mpr hr1]; ring

private theorem domainCSol_succ_end_eq_domainGSol_one (ypf ypg : ℝ → ℝ) (lam : ℝ) {r : ℝ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (mb mc : ℕ) :
    domainCSol ypf ypg lam r mb mc (mc + 1) = domainGSol ypf ypg lam r mb mc 1 := by
  simp only [domainCSol, domainGSol, coeffG1_def, coeffC2_def, ypc_def, pow_succ,
    Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  field_simp [pow_ne_zero mc hr0, sub_ne_zero.mpr hr1]; ring

private theorem domainGSol_two_eq_three (ypf ypg : ℝ → ℝ) (lam : ℝ) {r : ℝ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (mb mc : ℕ) :
    domainGSol ypf ypg lam r mb mc 2 = domainGSol ypf ypg lam r mb mc 3 := by
  simp only [domainGSol, coeffG2_def]; norm_num; field_simp [hr0, sub_ne_zero.mpr hr1]; ring

private theorem fiveDomainSol_eq_B (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ)
    {k : ℕ} (hk : k ≤ mb) :
    fiveDomainSol ypf ypg lam r mb mc k = domainBSol ypf ypg lam r mb mc k := by
  simp [fiveDomainSol_def, hk]

private theorem fiveDomainSol_eq_F (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ)
    (hypf0 : ypf 0 = 0) {k : ℕ} (hk1 : mb ≤ k) (hk2 : k ≤ mb + 3) :
    fiveDomainSol ypf ypg lam r mb mc k = domainFSol ypf ypg lam r mb mc (k - mb) := by
  rw [fiveDomainSol_def]; split_ifs with h1
  · rw [show k = mb by omega, Nat.sub_self]
    exact domainBSol_end_eq_domainFSol_zero ypf ypg lam r mb mc hypf0
  · rfl

private theorem fiveDomainSol_eq_C (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ)
    (hypf0 : ypf 0 = 0) {k : ℕ} (hk1 : mb + 3 ≤ k) (hk2 : k ≤ mb + mc + 3) :
    fiveDomainSol ypf ypg lam r mb mc k = domainCSol ypf ypg lam r mb mc (k - (mb + 3)) := by
  by_cases h : k ≤ mb + 3
  · rw [fiveDomainSol_eq_F ypf ypg lam r mb mc hypf0 (by omega) h,
      show k = mb + 3 by omega, show mb + 3 - mb = 3 by omega, Nat.sub_self]
    exact domainFSol_three_eq_domainCSol_zero ypf ypg lam r mb mc
  · rw [fiveDomainSol_def]; split_ifs <;> first | omega | rfl

private theorem fiveDomainSol_eq_G (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ)
    (hypf0 : ypf 0 = 0) (hypg0 : ypg 0 = 0) {k : ℕ}
    (hk1 : mb + mc + 3 ≤ k) (hk2 : k ≤ mb + mc + 6) :
    fiveDomainSol ypf ypg lam r mb mc k =
      domainGSol ypf ypg lam r mb mc (k - (mb + mc + 3)) := by
  by_cases h : k ≤ mb + mc + 3
  · rw [fiveDomainSol_eq_C ypf ypg lam r mb mc hypf0 (by omega) h,
      show k = mb + mc + 3 by omega, show mb + mc + 3 - (mb + 3) = mc by omega, Nat.sub_self]
    exact domainCSol_end_eq_domainGSol_zero ypf ypg lam r mb mc hypg0
  · rw [fiveDomainSol_def]; split_ifs <;> first | omega | rfl

private theorem fiveDomainSol_eq_D (ypf ypg : ℝ → ℝ) (lam r : ℝ) (mb mc : ℕ)
    (hypf0 : ypf 0 = 0) (hypg0 : ypg 0 = 0) {k : ℕ} (hk : mb + mc + 6 ≤ k) :
    fiveDomainSol ypf ypg lam r mb mc k =
      domainDSol ypf ypg lam r mb mc (k - (mb + mc + 6)) := by
  by_cases h : k ≤ mb + mc + 6
  · rw [fiveDomainSol_eq_G ypf ypg lam r mb mc hypf0 hypg0 (by omega) h,
      show k = mb + mc + 6 by omega, show mb + mc + 6 - (mb + mc + 3) = 3 by omega, Nat.sub_self]
    exact domainGSol_three_eq_domainDSol_zero ypf ypg lam r mb mc
  · rw [fiveDomainSol_def]; split_ifs <;> first | omega | rfl

private theorem fiveDomainSol_valid_generic {Pe dz B w : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1)
    (hw : w + 2 ≠ 0) (ypf ypg : ℝ → ℝ) (hypf0 : ypf 0 = 0) (hypg0 : ypg 0 = 0)
    (hypf1 : (-1 - Pe) * ypf 0 + 2 * ypf 1 + (-1 + Pe) * ypf 2 = 2 * Pe * dz * (B / (w + 2)))
    (hypf2 : (-1 - Pe) * ypf 1 + 2 * ypf 2 + (-1 + Pe) * ypf 3 =
      2 * Pe * dz * ((w + 1) * B / (w + 2)))
    (hypg1 : (-1 - Pe) * ypg 0 + 2 * ypg 1 + (-1 + Pe) * ypg 2 =
      2 * Pe * dz * ((w + 1) * B / (w + 2)))
    (hypg2 : (-1 - Pe) * ypg 1 + 2 * ypg 2 + (-1 + Pe) * ypg 3 = 2 * Pe * dz * (B / (w + 2)))
    (mb mc md : ℕ) :
    fiveDomainSol ypf ypg (lam B dz) (pecletRatio Pe) mb mc 0 = 0 ∧
      fiveDomainSol ypf ypg (lam B dz) (pecletRatio Pe) mb mc (mb + mc + md + 6 - 1) =
        fiveDomainSol ypf ypg (lam B dz) (pecletRatio Pe) mb mc (mb + mc + md + 6) ∧
      (∀ k, 1 ≤ k → k ≤ mb + mc + md + 6 - 1 →
        diffOp1D Pe (fiveDomainSol ypf ypg (lam B dz) (pecletRatio Pe) mb mc) k =
          2 * Pe * dz *
            ((pulseField B mb mc (k - 1) + w * pulseField B mb mc k + pulseField B mb mc (k + 1)) /
              (w + 2))) := by
  have hr0 := pecletRatio_ne_zero hPe0 hPe1
  have hr1 := pecletRatio_ne_one hPe0 hPe1
  have hpoly := pecletRatio_char_poly hPe1
  refine ⟨by simp [fiveDomainSol_eq_B _ _ _ _ mb mc (Nat.zero_le mb)], ?_, ?_⟩
  · by_cases hmd : md = 0
    · subst hmd
      rw [show mb + mc + 0 + 6 - 1 = mb + mc + 5 by omega,
        show mb + mc + 0 + 6 = mb + mc + 6 by omega,
        fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
        fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
        show mb + mc + 5 - (mb + mc + 3) = 2 by omega,
        show mb + mc + 6 - (mb + mc + 3) = 3 by omega]
      exact domainGSol_two_eq_three ypf ypg (lam B dz) hr0 hr1 mb mc
    · rw [fiveDomainSol_eq_D _ _ _ _ mb mc hypf0 hypg0 (by omega),
        fiveDomainSol_eq_D _ _ _ _ mb mc hypf0 hypg0 (by omega)]; rfl
  · intro k hk1 _
    rw [weighted_pulse_stencil w B hw mb mc hk1]
    by_cases hB : k ≤ mb
    · rw [ite_eq_left hB, mul_zero, diffOp1D_def]
      by_cases hkm : k = mb
      · rw [hkm, fiveDomainSol_eq_B _ _ _ _ mb mc (Nat.sub_le mb 1),
          fiveDomainSol_eq_B _ _ _ _ mb mc le_rfl,
          fiveDomainSol_eq_F _ _ _ _ mb mc hypf0 (by omega) (by omega),
          show mb + 1 - mb = 1 by omega,
          ← domainBSol_succ_end_eq_domainFSol_one ypf ypg (lam B dz) hr0 hr1 mb mc, ← hkm]
        exact diffOp1D_homog hPe1 hk1
      · rw [fiveDomainSol_eq_B _ _ _ _ mb mc (by omega),
          fiveDomainSol_eq_B _ _ _ _ mb mc hB, fiveDomainSol_eq_B _ _ _ _ mb mc (by omega)]
        exact diffOp1D_homog hPe1 hk1
    · rw [ite_eq_right hB]; by_cases hF1 : k = mb + 1
      · subst hF1
        rw [ite_eq_left rfl, diffOp1D_def,
          fiveDomainSol_eq_F _ _ _ _ mb mc hypf0 (by omega) (by omega),
          fiveDomainSol_eq_F _ _ _ _ mb mc hypf0 (by omega) (by omega),
          fiveDomainSol_eq_F _ _ _ _ mb mc hypf0 (by omega) (by omega),
          show mb + 1 - 1 - mb = 0 by omega, show mb + 1 - mb = 1 by omega,
          show mb + 1 + 1 - mb = 2 by omega]
        simp only [domainFSol]; rw [stencil_add_homog hPe1 (fun n ↦ ypf n) 0]; simpa using hypf1
      · rw [ite_eq_right hF1]; by_cases hF2 : k = mb + 2
        · subst hF2
          rw [ite_eq_left rfl, diffOp1D_def,
            fiveDomainSol_eq_F _ _ _ _ mb mc hypf0 (by omega) (by omega),
            fiveDomainSol_eq_F _ _ _ _ mb mc hypf0 (by omega) (by omega),
            fiveDomainSol_eq_F _ _ _ _ mb mc hypf0 (by omega) (by omega),
            show mb + 2 - 1 - mb = 1 by omega, show mb + 2 - mb = 2 by omega,
            show mb + 2 + 1 - mb = 3 by omega]
          simp only [domainFSol]; rw [stencil_add_homog hPe1 (fun n ↦ ypf n) 1]
          simpa [show (1 + 1 : ℕ) = 2 by rfl, show (1 + 1 + 1 : ℕ) = 3 by rfl] using hypf2
        · rw [ite_eq_right hF2]; by_cases hC : k ≤ mb + mc + 3
          · rw [ite_eq_left hC]
            have hCr : fiveDomainSol ypf ypg (lam B dz) (pecletRatio Pe) mb mc (k + 1) =
                domainCSol ypf ypg (lam B dz) (pecletRatio Pe) mb mc (k - (mb + 3) + 1) := by
              by_cases hCe : k = mb + mc + 3
              · subst hCe
                rw [fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
                  show mb + mc + 3 + 1 - (mb + mc + 3) = 1 by omega,
                  show mb + mc + 3 - (mb + 3) = mc by omega]
                exact (domainCSol_succ_end_eq_domainGSol_one ypf ypg (lam B dz) hr0 hr1 mb mc).symm
              · rw [fiveDomainSol_eq_C _ _ _ _ mb mc hypf0 (by omega) (by omega),
                  show k + 1 - (mb + 3) = k - (mb + 3) + 1 by omega]
            by_cases hC0 : k = mb + 3
            · subst hC0
              rw [diffOp1D_def, hCr,
                fiveDomainSol_eq_F _ _ _ _ mb mc hypf0 (by omega) (by omega),
                fiveDomainSol_eq_C _ _ _ _ mb mc hypf0 le_rfl (by omega),
                show mb + 3 - 1 - mb = 2 by omega, show mb + 3 - (mb + 3) = 0 by omega,
                domainFSol_two_eq_domainCSol_neg_one ypf ypg (lam B dz) hr0 hr1 mb mc]
              simp only [domainCSol, zero_add, pow_zero, mul_one, pow_one, ypc_def, Int.cast_neg,
                Nat.cast_zero, Int.cast_zero, mul_zero, add_zero, Nat.cast_one, Int.cast_one,
                lam_def]
              have hid :
                  (-1 - Pe) * (coeffC1 ypf ypg (B * dz) (pecletRatio Pe) mb mc +
                      coeffC2 ypg (B * dz) (pecletRatio Pe) mc / pecletRatio Pe + B * dz * -1) +
                    2 * (coeffC1 ypf ypg (B * dz) (pecletRatio Pe) mb mc +
                      coeffC2 ypg (B * dz) (pecletRatio Pe) mc) +
                    (-1 + Pe) * (coeffC1 ypf ypg (B * dz) (pecletRatio Pe) mb mc +
                      coeffC2 ypg (B * dz) (pecletRatio Pe) mc * pecletRatio Pe + B * dz) =
                    coeffC2 ypg (B * dz) (pecletRatio Pe) mc / pecletRatio Pe *
                      ((-1 - Pe) + 2 * pecletRatio Pe + (-1 + Pe) * pecletRatio Pe ^ 2) +
                    2 * Pe * dz * B := by field_simp [hr0]; ring
              rw [hid, hpoly]; ring
            · rw [diffOp1D_def, hCr,
                fiveDomainSol_eq_C _ _ _ _ mb mc hypf0 (by omega) (by omega),
                fiveDomainSol_eq_C _ _ _ _ mb mc hypf0 (by omega) hC]
              obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show mb + 4 ≤ k by omega)
              rw [show k - 1 - (mb + 3) = m by omega, show k - (mb + 3) = m + 1 by omega]
              simp only [domainCSol]; rw [stencil_add_homog hPe1 (fun n ↦ ypc (lam B dz) n) m]
              have hp := ypc_stencil Pe (lam B dz) (m + 1 : ℕ)
              simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
                lam_def, ypc_def] at hp ⊢
              linarith
          · rw [ite_eq_right hC]; by_cases hG1 : k = mb + mc + 4
            · subst hG1
              rw [ite_eq_left rfl, diffOp1D_def,
                fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
                fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
                fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
                show mb + mc + 4 - 1 - (mb + mc + 3) = 0 by omega,
                show mb + mc + 4 - (mb + mc + 3) = 1 by omega,
                show mb + mc + 4 + 1 - (mb + mc + 3) = 2 by omega]
              simp only [domainGSol]; rw [stencil_add_homog hPe1 (fun n ↦ ypg n) 0]
              simpa using hypg1
            · rw [ite_eq_right hG1]; by_cases hG2 : k = mb + mc + 5
              · subst hG2
                rw [ite_eq_left rfl, diffOp1D_def,
                  fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
                  fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
                  fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
                  show mb + mc + 5 - 1 - (mb + mc + 3) = 1 by omega,
                  show mb + mc + 5 - (mb + mc + 3) = 2 by omega,
                  show mb + mc + 5 + 1 - (mb + mc + 3) = 3 by omega]
                simp only [domainGSol]; rw [stencil_add_homog hPe1 (fun n ↦ ypg n) 1]
                simpa [show (1 + 1 : ℕ) = 2 by rfl, show (1 + 1 + 1 : ℕ) = 3 by rfl] using hypg2
              · rw [ite_eq_right hG2, mul_zero, diffOp1D_def]
                have hDl : fiveDomainSol ypf ypg (lam B dz) (pecletRatio Pe) mb mc (k - 1) =
                    coeffD1 ypf ypg (lam B dz) (pecletRatio Pe) mb mc := by
                  by_cases hk6 : k = mb + mc + 6
                  · subst hk6
                    rw [fiveDomainSol_eq_G _ _ _ _ mb mc hypf0 hypg0 (by omega) (by omega),
                      show mb + mc + 6 - 1 - (mb + mc + 3) = 2 by omega,
                      domainGSol_two_eq_three ypf ypg (lam B dz) hr0 hr1 mb mc,
                      domainGSol_three_eq_domainDSol_zero]; rfl
                  · rw [fiveDomainSol_eq_D _ _ _ _ mb mc hypf0 hypg0 (by omega)]; rfl
                rw [hDl, fiveDomainSol_eq_D _ _ _ _ mb mc hypf0 hypg0 (by omega),
                  fiveDomainSol_eq_D _ _ _ _ mb mc hypf0 hypg0 (by omega)]
                simp only [domainDSol]; ring

private theorem ypfGalerkin_eqs {Pe dz B : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1) :
    ((-1 - Pe) * ypfGalerkin (lam B dz) (pecletRatio Pe) 0 +
        2 * ypfGalerkin (lam B dz) (pecletRatio Pe) 1 +
        (-1 + Pe) * ypfGalerkin (lam B dz) (pecletRatio Pe) 2 = 2 * Pe * dz * (B / (4 + 2))) ∧
      ((-1 - Pe) * ypfGalerkin (lam B dz) (pecletRatio Pe) 1 +
        2 * ypfGalerkin (lam B dz) (pecletRatio Pe) 2 +
        (-1 + Pe) * ypfGalerkin (lam B dz) (pecletRatio Pe) 3 =
        2 * Pe * dz * ((4 + 1) * B / (4 + 2))) := by
  rw [ypfGalerkin_def, ypfGalerkin_def, ypfGalerkin_def, ypfGalerkin_def,
    pecletRatio_sub_one hPe1, pecletRatio_def, lam_def]
  constructor <;> (field_simp [show -1 + Pe ≠ 0 from fun h ↦ hPe1 (by linarith), hPe0.ne']; ring)

private theorem ypgGalerkin_eqs {Pe dz B : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1) :
    ((-1 - Pe) * ypgGalerkin (lam B dz) (pecletRatio Pe) 0 +
        2 * ypgGalerkin (lam B dz) (pecletRatio Pe) 1 +
        (-1 + Pe) * ypgGalerkin (lam B dz) (pecletRatio Pe) 2 =
        2 * Pe * dz * ((4 + 1) * B / (4 + 2))) ∧
      ((-1 - Pe) * ypgGalerkin (lam B dz) (pecletRatio Pe) 1 +
        2 * ypgGalerkin (lam B dz) (pecletRatio Pe) 2 +
        (-1 + Pe) * ypgGalerkin (lam B dz) (pecletRatio Pe) 3 = 2 * Pe * dz * (B / (4 + 2))) := by
  rw [ypgGalerkin_def, ypgGalerkin_def, ypgGalerkin_def, ypgGalerkin_def,
    pecletRatio_sub_one hPe1, pecletRatio_def, lam_def]
  constructor <;> (field_simp [show -1 + Pe ≠ 0 from fun h ↦ hPe1 (by linarith), hPe0.ne']; ring)

private theorem ypfProposed_eqs {Pe dz B : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1) :
    ((-1 - Pe) * ypfProposed (lam B dz) (pecletRatio Pe) 0 +
        2 * ypfProposed (lam B dz) (pecletRatio Pe) 1 +
        (-1 + Pe) * ypfProposed (lam B dz) (pecletRatio Pe) 2 = 2 * Pe * dz * (B / (2 + 2))) ∧
      ((-1 - Pe) * ypfProposed (lam B dz) (pecletRatio Pe) 1 +
        2 * ypfProposed (lam B dz) (pecletRatio Pe) 2 +
        (-1 + Pe) * ypfProposed (lam B dz) (pecletRatio Pe) 3 =
        2 * Pe * dz * ((2 + 1) * B / (2 + 2))) := by
  rw [ypfProposed_def, ypfProposed_def, ypfProposed_def, ypfProposed_def,
    pecletRatio_sub_one hPe1, pecletRatio_def, lam_def]
  constructor <;> (field_simp [show -1 + Pe ≠ 0 from fun h ↦ hPe1 (by linarith), hPe0.ne']; ring)

private theorem ypgProposed_eqs {Pe dz B : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1) :
    ((-1 - Pe) * ypgProposed (lam B dz) (pecletRatio Pe) 0 +
        2 * ypgProposed (lam B dz) (pecletRatio Pe) 1 +
        (-1 + Pe) * ypgProposed (lam B dz) (pecletRatio Pe) 2 =
        2 * Pe * dz * ((2 + 1) * B / (2 + 2))) ∧
      ((-1 - Pe) * ypgProposed (lam B dz) (pecletRatio Pe) 1 +
        2 * ypgProposed (lam B dz) (pecletRatio Pe) 2 +
        (-1 + Pe) * ypgProposed (lam B dz) (pecletRatio Pe) 3 = 2 * Pe * dz * (B / (2 + 2))) := by
  rw [ypgProposed_def, ypgProposed_def, ypgProposed_def, ypgProposed_def,
    pecletRatio_sub_one hPe1, pecletRatio_def, lam_def]
  constructor <;> (field_simp [show -1 + Pe ≠ 0 from fun h ↦ hPe1 (by linarith), hPe0.ne']; ring)

/-- Global five-subdomain analytical solution for the Galerkin finite-element scheme. -/
def galerkinSol1D (Pe dz B : ℝ) (mb mc k : ℕ) : ℝ :=
  fiveDomainSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
    (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc k
theorem galerkinSol1D_def (Pe dz B : ℝ) (mb mc k : ℕ) :
    galerkinSol1D Pe dz B mb mc k =
      fiveDomainSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
        (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc k := rfl

/-- Global five-subdomain analytical solution for the proposed averaged-input scheme. -/
def proposedSol1D (Pe dz B : ℝ) (mb mc k : ℕ) : ℝ :=
  fiveDomainSol (ypfProposed (lam B dz) (pecletRatio Pe))
    (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc k
theorem proposedSol1D_def (Pe dz B : ℝ) (mb mc k : ℕ) :
    proposedSol1D Pe dz B mb mc k =
      fiveDomainSol (ypfProposed (lam B dz) (pecletRatio Pe))
        (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc k := rfl

/-- Global validity of `Papers.arxiv_1608_01185.galerkinSol1D` for all `Pe > 0` (`Pe ≠ 1`), `dz B
: ℝ`,
and `mb mc md : ℕ`: left/right BCs, all four joining equalities, and interior satisfaction of the
Galerkin difference equation on `1 ≤ k ≤ (mb + mc + md + 6) - 1`. -/
theorem galerkinSol1D_valid {Pe : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1) (dz B : ℝ) (mb mc md : ℕ) :
    galerkinSol1D Pe dz B mb mc 0 = 0 ∧
      galerkinSol1D Pe dz B mb mc (mb + mc + md + 6 - 1) =
        galerkinSol1D Pe dz B mb mc (mb + mc + md + 6) ∧
      domainBSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
          (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc mb =
        domainFSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
          (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 0 ∧
      domainFSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
          (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 3 =
        domainCSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
          (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 0 ∧
      domainCSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
          (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc mc =
        domainGSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
          (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 0 ∧
      domainGSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
          (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 3 =
        domainDSol (ypfGalerkin (lam B dz) (pecletRatio Pe))
          (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 0 ∧
      (∀ k, 1 ≤ k → k ≤ mb + mc + md + 6 - 1 →
        diffOp1D Pe (galerkinSol1D Pe dz B mb mc) k =
          galerkinRhs1D Pe dz (pulseField B mb mc) k) := by
  have hf := ypfGalerkin_eqs (dz := dz) (B := B) hPe0 hPe1
  have hg := ypgGalerkin_eqs (dz := dz) (B := B) hPe0 hPe1
  rcases fiveDomainSol_valid_generic hPe0 hPe1 (w := 4) (by norm_num)
    _ _ (ypfGalerkin_zero _ _) (ypgGalerkin_zero _ _) hf.1 hf.2 hg.1 hg.2 mb mc md with
    ⟨h0, hN, hint⟩
  refine ⟨h0, hN,
    domainBSol_end_eq_domainFSol_zero _ _ _ _ mb mc (ypfGalerkin_zero _ _),
    domainFSol_three_eq_domainCSol_zero _ _ _ _ mb mc,
    domainCSol_end_eq_domainGSol_zero _ _ _ _ mb mc (ypgGalerkin_zero _ _),
    domainGSol_three_eq_domainDSol_zero _ _ _ _ mb mc, fun k hk1 hkN ↦ ?_⟩
  have hk := hint k hk1 hkN; rw [galerkinRhs1D_def]; norm_num at hk ⊢; exact hk

/-- Global validity of `Papers.arxiv_1608_01185.proposedSol1D` for all `Pe > 0` (`Pe ≠ 1`), `dz B
: ℝ`,
and `mb mc md : ℕ`: left/right BCs, all four joining equalities, and interior satisfaction of the
proposed difference equation on `1 ≤ k ≤ (mb + mc + md + 6) - 1`. -/
theorem proposedSol1D_valid {Pe : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1) (dz B : ℝ) (mb mc md : ℕ) :
    proposedSol1D Pe dz B mb mc 0 = 0 ∧
      proposedSol1D Pe dz B mb mc (mb + mc + md + 6 - 1) =
        proposedSol1D Pe dz B mb mc (mb + mc + md + 6) ∧
      domainBSol (ypfProposed (lam B dz) (pecletRatio Pe))
          (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc mb =
        domainFSol (ypfProposed (lam B dz) (pecletRatio Pe))
          (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 0 ∧
      domainFSol (ypfProposed (lam B dz) (pecletRatio Pe))
          (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 3 =
        domainCSol (ypfProposed (lam B dz) (pecletRatio Pe))
          (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 0 ∧
      domainCSol (ypfProposed (lam B dz) (pecletRatio Pe))
          (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc mc =
        domainGSol (ypfProposed (lam B dz) (pecletRatio Pe))
          (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 0 ∧
      domainGSol (ypfProposed (lam B dz) (pecletRatio Pe))
          (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 3 =
        domainDSol (ypfProposed (lam B dz) (pecletRatio Pe))
          (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mb mc 0 ∧
      (∀ k, 1 ≤ k → k ≤ mb + mc + md + 6 - 1 →
        diffOp1D Pe (proposedSol1D Pe dz B mb mc) k =
          proposedRhs1D Pe dz (pulseField B mb mc) k) := by
  have hf := ypfProposed_eqs (dz := dz) (B := B) hPe0 hPe1
  have hg := ypgProposed_eqs (dz := dz) (B := B) hPe0 hPe1
  rcases fiveDomainSol_valid_generic hPe0 hPe1 (w := 2) (by norm_num)
    _ _ (ypfProposed_zero _ _) (ypgProposed_zero _ _) hf.1 hf.2 hg.1 hg.2 mb mc md with
    ⟨h0, hN, hint⟩
  refine ⟨h0, hN,
    domainBSol_end_eq_domainFSol_zero _ _ _ _ mb mc (ypfProposed_zero _ _),
    domainFSol_three_eq_domainCSol_zero _ _ _ _ mb mc,
    domainCSol_end_eq_domainGSol_zero _ _ _ _ mb mc (ypgProposed_zero _ _),
    domainGSol_three_eq_domainDSol_zero _ _ _ _ mb mc, fun k hk1 hkN ↦ ?_⟩
  have hk := hint k hk1 hkN; rw [proposedRhs1D_def]; norm_num at hk ⊢; exact hk

end FiveDomainAnalytical

/-! ### Oscillation Error Evaluation -/

noncomputable section OscillationErrorEval

/-- Mid-domain oscillation error `b̂ = c₂ (r^(mc - 1) - r^mc) / Δz` at the exit of subdomain `C`.
-/
def oscillationError (c₂ r dz : ℝ) (mc : ℕ) : ℝ := c₂ * (r ^ (mc - 1) - r ^ mc) / dz
theorem oscillationError_def (c₂ r dz : ℝ) (mc : ℕ) :
    oscillationError c₂ r dz mc = c₂ * (r ^ (mc - 1) - r ^ mc) / dz := rfl

/-- Complementary-solution coefficient `c₂` instantiated for the Galerkin scheme. -/
def galerkinC2 (Pe dz B : ℝ) (mc : ℕ) : ℝ :=
  coeffC2 (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mc
theorem galerkinC2_def (Pe dz B : ℝ) (mc : ℕ) :
    galerkinC2 Pe dz B mc =
      coeffC2 (ypgGalerkin (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mc := rfl

/-- Complementary-solution coefficient `c₂` instantiated for the proposed scheme. -/
def proposedC2 (Pe dz B : ℝ) (mc : ℕ) : ℝ :=
  coeffC2 (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mc
theorem proposedC2_def (Pe dz B : ℝ) (mc : ℕ) :
    proposedC2 Pe dz B mc =
      coeffC2 (ypgProposed (lam B dz) (pecletRatio Pe)) (lam B dz) (pecletRatio Pe) mc := rfl

private theorem oscillationError_coeffC2 (ypg : ℝ → ℝ) {r dz B : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hdz : dz ≠ 0) {mc : ℕ} (hmc : 1 ≤ mc) :
    oscillationError (coeffC2 ypg (lam B dz) r mc) r dz mc =
      (lam B dz - (ypg 2 - ypg 3) / r ^ 2 - ypg 1) / (r * dz) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hmc
  simp only [oscillationError_def, show m + 1 - 1 = m by omega, coeffC2_def, coeffG2_def,
    ypc_def, pow_succ, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one]
  field_simp [hr0, pow_ne_zero m hr0, sub_ne_zero.mpr hr1, hdz]; ring

/-- Proposed-scheme oscillation error in terms of `r = pecletRatio Pe`:
`B * (r ^ 2 + 2 * r + 1) / (4 * r ^ 3)`. -/
theorem oscillationError_proposedC2_eq_ratio {Pe dz B : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1)
    (hdz : dz ≠ 0) {mc : ℕ} (hmc : 1 ≤ mc) :
    oscillationError (proposedC2 Pe dz B mc) (pecletRatio Pe) dz mc =
      B * (pecletRatio Pe ^ 2 + 2 * pecletRatio Pe + 1) / (4 * pecletRatio Pe ^ 3) := by
  have hr0 := pecletRatio_ne_zero hPe0 hPe1
  have hr1 := pecletRatio_ne_one hPe0 hPe1
  rw [proposedC2_def, oscillationError_coeffC2 _ hr0 hr1 hdz hmc]
  simp only [ypgProposed_def, lam_def]; field_simp [hr0, sub_ne_zero.mpr hr1, hdz]; ring

/-- Proposed-scheme oscillation error in terms of `Pe`: `B * (1 - Pe) / (1 + Pe) ^ 3`. -/
theorem oscillationError_proposedC2_eq_pe {Pe dz B : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1)
    (hdz : dz ≠ 0) {mc : ℕ} (hmc : 1 ≤ mc) :
    oscillationError (proposedC2 Pe dz B mc) (pecletRatio Pe) dz mc =
      B * (1 - Pe) / (1 + Pe) ^ 3 := by
  rw [oscillationError_proposedC2_eq_ratio hPe0 hPe1 hdz hmc, pecletRatio_def]
  field_simp [show -1 + Pe ≠ 0 from fun h ↦ hPe1 (by linarith), show (1 + Pe : ℝ) ≠ 0 by linarith,
    show (-1 - Pe : ℝ) ≠ 0 by linarith]; ring

/-- Galerkin-scheme oscillation error in terms of `r = pecletRatio Pe`:
`B * (r ^ 2 + 4 * r + 1) / (6 * r ^ 3)`. -/
theorem oscillationError_galerkinC2_eq_ratio {Pe dz B : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1)
    (hdz : dz ≠ 0) {mc : ℕ} (hmc : 1 ≤ mc) :
    oscillationError (galerkinC2 Pe dz B mc) (pecletRatio Pe) dz mc =
      B * (pecletRatio Pe ^ 2 + 4 * pecletRatio Pe + 1) / (6 * pecletRatio Pe ^ 3) := by
  have hr0 := pecletRatio_ne_zero hPe0 hPe1
  have hr1 := pecletRatio_ne_one hPe0 hPe1
  rw [galerkinC2_def, oscillationError_coeffC2 _ hr0 hr1 hdz hmc]
  simp only [ypgGalerkin_def, lam_def]; field_simp [hr0, sub_ne_zero.mpr hr1, hdz]; ring

/-- Galerkin-scheme oscillation error in terms of `Pe`:
`B * (Pe ^ 2 - 3) * (Pe - 1) / (3 * (Pe + 1) ^ 3)`. -/
theorem oscillationError_galerkinC2_eq_pe {Pe dz B : ℝ} (hPe0 : 0 < Pe) (hPe1 : Pe ≠ 1)
    (hdz : dz ≠ 0) {mc : ℕ} (hmc : 1 ≤ mc) :
    oscillationError (galerkinC2 Pe dz B mc) (pecletRatio Pe) dz mc =
      B * (Pe ^ 2 - 3) * (Pe - 1) / (3 * (Pe + 1) ^ 3) := by
  rw [oscillationError_galerkinC2_eq_ratio hPe0 hPe1 hdz hmc, pecletRatio_def]
  field_simp [show -1 + Pe ≠ 0 from fun h ↦ hPe1 (by linarith), show (Pe + 1 : ℝ) ≠ 0 by linarith,
    show (-1 - Pe : ℝ) ≠ 0 by linarith]; ring

end OscillationErrorEval

/-! ### Peak Error Calculus, `< 5%` Bound, Asymptotics, and Concrete Witnesses -/

noncomputable section PeakErrorAnalysis

/-- Dimensionless relative oscillation error `(1 - Pe) / (1 + Pe) ^ 3` of the proposed scheme. -/
def proposedRelError (Pe : ℝ) : ℝ := (1 - Pe) / (1 + Pe) ^ 3
theorem proposedRelError_def (Pe : ℝ) : proposedRelError Pe = (1 - Pe) / (1 + Pe) ^ 3 := rfl

/-- Dimensionless relative oscillation error `(Pe ^ 2 - 3) * (Pe - 1) / (3 * (Pe + 1) ^ 3)` of
the Galerkin scheme. -/
def galerkinRelError (Pe : ℝ) : ℝ := (Pe ^ 2 - 3) * (Pe - 1) / (3 * (Pe + 1) ^ 3)
theorem galerkinRelError_def (Pe : ℝ) :
    galerkinRelError Pe = (Pe ^ 2 - 3) * (Pe - 1) / (3 * (Pe + 1) ^ 3) := rfl

@[simp, grind =] theorem proposedRelError_two : proposedRelError 2 = -(1 / 27) := by
  rw [proposedRelError_def]; norm_num

/-- Exact derivative of `Papers.arxiv_1608_01185.proposedRelError` at `Pe ≠ -1`:
`(2 * Pe - 4) / (1 + Pe) ^ 4`. -/
theorem hasDerivAt_proposedRelError {Pe : ℝ} (hPe : Pe ≠ -1) :
    HasDerivAt proposedRelError ((2 * Pe - 4) / (1 + Pe) ^ 4) Pe := by
  have h1p : 1 + Pe ≠ 0 := fun h ↦ hPe (by linarith)
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) Pe :=
    HasDerivAt.sub (hasDerivAt_const Pe (1 : ℝ)) (hasDerivAt_id Pe)
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x) (0 + 1) Pe :=
    HasDerivAt.add (hasDerivAt_const Pe (1 : ℝ)) (hasDerivAt_id Pe)
  have hdiv : HasDerivAt (fun x : ℝ ↦ (1 - x) / (1 + x) ^ 3)
      (((0 - 1) * (1 + Pe) ^ 3 - (1 - Pe) * (↑3 * (1 + Pe) ^ (3 - 1) * (0 + 1))) /
        ((1 + Pe) ^ 3) ^ 2) Pe := hnum.div (hbase.pow 3) (pow_ne_zero 3 h1p)
  exact hdiv.congr_deriv (by field_simp [h1p]; ring)

private theorem proposedRelError_sub {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    proposedRelError y - proposedRelError x =
      (y - x) * ((x - 2) * (y + 1) ^ 2 + (y - 2) * (x + 1) ^ 2 + (x - y) ^ 2) /
        ((1 + x) ^ 3 * (1 + y) ^ 3) := by
  rw [proposedRelError_def, proposedRelError_def]
  field_simp [show 1 + x ≠ 0 by linarith, show 1 + y ≠ 0 by linarith]; ring

/-- On `[1, 2]`, `Papers.arxiv_1608_01185.proposedRelError` is antitone (decreasing toward `-1 /
27`). -/
theorem proposedRelError_antitoneOn : AntitoneOn proposedRelError (Set.Icc 1 2) := by
  intro x hx y hy hxy
  have hsub := proposedRelError_sub (x := x) (y := y) (by linarith [hx.1]) (by linarith [hy.1])
  have hquad : (x - 2) * (y + 1) ^ 2 + (y - 2) * (x + 1) ^ 2 + (x - y) ^ 2 =
      (x + 1) * (y + 1) * (x + y - 4) - 2 * (x - y) ^ 2 := by ring
  have hfac : (x + 1) * (y + 1) * (x + y - 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith [hx.1]) (by linarith [hy.1])) (by linarith [hx.2, hy.2])
  have hnum : (y - x) * ((x - 2) * (y + 1) ^ 2 + (y - 2) * (x + 1) ^ 2 + (x - y) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [sq_nonneg (x - y)])
  have hden : 0 < (1 + x) ^ 3 * (1 + y) ^ 3 :=
    mul_pos (pow_pos (by linarith [hx.1]) 3) (pow_pos (by linarith [hy.1]) 3)
  linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le]

/-- On `[2, ∞)`, `Papers.arxiv_1608_01185.proposedRelError` is monotone (increasing toward `0`).
-/
theorem proposedRelError_monotoneOn : MonotoneOn proposedRelError (Set.Ici 2) := by
  intro x hx y hy hxy
  have hx2 : 2 ≤ x := hx; have hy2 : 2 ≤ y := hy
  have hsub := proposedRelError_sub (x := x) (y := y) (by linarith) (by linarith)
  have ht1 : 0 ≤ (x - 2) * (y + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have ht2 : 0 ≤ (y - 2) * (x + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hnum : 0 ≤ (y - x) * ((x - 2) * (y + 1) ^ 2 + (y - 2) * (x + 1) ^ 2 + (x - y) ^ 2) :=
    mul_nonneg (by linarith) (by linarith [sq_nonneg (x - y)])
  have hden : 0 < (1 + x) ^ 3 * (1 + y) ^ 3 :=
    mul_pos (pow_pos (by linarith) 3) (pow_pos (by linarith) 3)
  linarith [div_nonneg hnum hden.le]

/-- For every `Pe ≥ 1`, `Papers.arxiv_1608_01185.proposedRelError Pe ≤ 0`. -/
theorem proposedRelError_nonpos {Pe : ℝ} (hPe : 1 ≤ Pe) : proposedRelError Pe ≤ 0 := by
  rw [proposedRelError_def]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Global peak error bound: for all `1 ≤ Pe`, `|proposedRelError Pe| ≤ 1 / 27`. -/
theorem abs_proposedRelError_le {Pe : ℝ} (hPe : 1 ≤ Pe) : |proposedRelError Pe| ≤ 1 / 27 := by
  have hneg : -(1 / 27 : ℝ) ≤ proposedRelError Pe := by
    by_cases hle : Pe ≤ 2
    · simpa [proposedRelError_two] using
        proposedRelError_antitoneOn ⟨hPe, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    · have h2 : 2 ≤ Pe := le_of_not_ge hle
      simpa [proposedRelError_two] using
        proposedRelError_monotoneOn (le_rfl : (2 : ℝ) ∈ Set.Ici 2) h2 h2
  rw [abs_of_nonpos (proposedRelError_nonpos hPe)]; linarith

/-- Strict `< 5%` relative peak bound: for all `1 ≤ Pe`, `|proposedRelError Pe| < 1 / 20`. -/
theorem abs_proposedRelError_lt {Pe : ℝ} (hPe : 1 ≤ Pe) : |proposedRelError Pe| < 1 / 20 := by
  linarith [abs_proposedRelError_le hPe]

/-- Global peak oscillation error bound for the proposed scheme: for `1 ≤ Pe` (`Pe ≠ 1`),
`dz ≠ 0`, `B : ℝ`, and `1 ≤ mc`, `|oscillationError| ≤ |B| / 27`. -/
theorem abs_oscillationError_proposed_le {Pe dz B : ℝ} (hPe : 1 ≤ Pe) (hPe1 : Pe ≠ 1)
    (hdz : dz ≠ 0) {mc : ℕ} (hmc : 1 ≤ mc) :
    |oscillationError (proposedC2 Pe dz B mc) (pecletRatio Pe) dz mc| ≤ |B| / 27 := by
  rw [oscillationError_proposedC2_eq_pe (by linarith) hPe1 hdz hmc,
    show B * (1 - Pe) / (1 + Pe) ^ 3 = B * proposedRelError Pe by
      rw [proposedRelError_def, mul_div_assoc], abs_mul]
  calc
    |B| * |proposedRelError Pe| ≤ |B| * (1 / 27) :=
      mul_le_mul_of_nonneg_left (abs_proposedRelError_le hPe) (abs_nonneg B)
    _ = |B| / 27 := by ring

/-- Strict `< 5%` oscillation error bound for the proposed scheme when `B ≠ 0`:
`|oscillationError| < (5 / 100) * |B|`. -/
theorem abs_oscillationError_proposed_lt {Pe dz B : ℝ} (hPe : 1 ≤ Pe) (hPe1 : Pe ≠ 1)
    (hdz : dz ≠ 0) {mc : ℕ} (hmc : 1 ≤ mc) (hB : B ≠ 0) :
    |oscillationError (proposedC2 Pe dz B mc) (pecletRatio Pe) dz mc| < (5 / 100 : ℝ) * |B| := by
  have hBpos : 0 < |B| := abs_pos.mpr hB
  calc
    |oscillationError (proposedC2 Pe dz B mc) (pecletRatio Pe) dz mc| ≤ |B| / 27 :=
      abs_oscillationError_proposed_le hPe hPe1 hdz hmc
    _ < (5 / 100 : ℝ) * |B| := by linarith

/-- Quadratic asymptotic decay bound: `|proposedRelError Pe| ≤ 1 / Pe ^ 2` for `1 ≤ Pe`. -/
theorem abs_proposedRelError_le_inv_sq {Pe : ℝ} (hPe : 1 ≤ Pe) :
    |proposedRelError Pe| ≤ 1 / Pe ^ 2 := by
  rw [abs_of_nonpos (proposedRelError_nonpos hPe), proposedRelError_def,
    show -((1 - Pe) / (1 + Pe) ^ 3) = (Pe - 1) / (1 + Pe) ^ 3 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- As `Pe → ∞`, the relative oscillation error of the proposed scheme tends to `0`. -/
theorem tendsto_proposedRelError_atTop :
    Filter.Tendsto proposedRelError Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun Pe : ℝ ↦ Pe⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hp2 := Filter.Tendsto.pow hinv 2
  have hp3 := Filter.Tendsto.pow hinv 3
  have hdiv : Filter.Tendsto
      (fun Pe : ℝ ↦ (Pe⁻¹ ^ 3 - Pe⁻¹ ^ 2) / (1 + 3 * Pe⁻¹ + 3 * Pe⁻¹ ^ 2 + Pe⁻¹ ^ 3))
      Filter.atTop (nhds ((0 ^ 3 - 0 ^ 2) / (1 + 3 * 0 + 3 * 0 ^ 2 + 0 ^ 3))) :=
    (hp3.sub hp2).div
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
        (tendsto_const_nhds.mul hp2)).add hp3) (by norm_num)
  rw [show (0 ^ 3 - 0 ^ 2) / (1 + 3 * 0 + 3 * 0 ^ 2 + 0 ^ 3 : ℝ) = 0 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Pe hPe
  rw [proposedRelError_def]
  field_simp [hPe.ne', show 1 + Pe ≠ 0 by linarith,
    show 1 + 3 * Pe⁻¹ + 3 * Pe⁻¹ ^ 2 + Pe⁻¹ ^ 3 ≠ 0 by positivity]; ring

/-- As `Pe → ∞`, the relative oscillation error of the Galerkin scheme tends to `1 / 3`. -/
theorem tendsto_galerkinRelError_atTop :
    Filter.Tendsto galerkinRelError Filter.atTop (nhds (1 / 3)) := by
  have hinv : Filter.Tendsto (fun Pe : ℝ ↦ Pe⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hp2 := Filter.Tendsto.pow hinv 2
  have hp3 := Filter.Tendsto.pow hinv 3
  have hdiv : Filter.Tendsto
      (fun Pe : ℝ ↦ (1 - Pe⁻¹ - 3 * Pe⁻¹ ^ 2 + 3 * Pe⁻¹ ^ 3) /
        (3 + 9 * Pe⁻¹ + 9 * Pe⁻¹ ^ 2 + 3 * Pe⁻¹ ^ 3))
      Filter.atTop
      (nhds ((1 - 0 - 3 * 0 ^ 2 + 3 * 0 ^ 3) / (3 + 9 * 0 + 9 * 0 ^ 2 + 3 * 0 ^ 3))) :=
    (((tendsto_const_nhds.sub hinv).sub (tendsto_const_nhds.mul hp2)).add
        (tendsto_const_nhds.mul hp3)).div
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
        (tendsto_const_nhds.mul hp2)).add (tendsto_const_nhds.mul hp3)) (by norm_num)
  rw [show (1 - 0 - 3 * 0 ^ 2 + 3 * 0 ^ 3) / (3 + 9 * 0 + 9 * 0 ^ 2 + 3 * 0 ^ 3 : ℝ) = 1 / 3 by
    norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Pe hPe
  rw [galerkinRelError_def]
  field_simp [hPe.ne', show Pe + 1 ≠ 0 by linarith,
    show 3 + 9 * Pe⁻¹ + 9 * Pe⁻¹ ^ 2 + 3 * Pe⁻¹ ^ 3 ≠ 0 by positivity]; ring

/-- Concrete witness at `Pe = 2`, `Δz = 1 / 4`, `mc = 9`, `mb = 30`, `md = 30` for the proposed
scheme: global discrete BVP validity, exact peak oscillation error `-B / 27`, and `|error| < 5%`.
-/
theorem witness_proposed_pe2 (B : ℝ) :
    proposedSol1D 2 (1 / 4) B 30 9 0 = 0 ∧
      proposedSol1D 2 (1 / 4) B 30 9 74 = proposedSol1D 2 (1 / 4) B 30 9 75 ∧
      (∀ k, 1 ≤ k → k ≤ 74 →
        diffOp1D 2 (proposedSol1D 2 (1 / 4) B 30 9) k =
          proposedRhs1D 2 (1 / 4) (pulseField B 30 9) k) ∧
      oscillationError (proposedC2 2 (1 / 4) B 9) (pecletRatio 2) (1 / 4) 9 = -(B / 27) ∧
      |proposedRelError 2| = 1 / 27 ∧ |proposedRelError 2| < 1 / 20 := by
  rcases proposedSol1D_valid (Pe := 2) (by norm_num) (by norm_num) (1 / 4) B 30 9 30 with
    ⟨h0, hN, _, _, _, _, hint⟩
  have hosc := oscillationError_proposedC2_eq_pe (Pe := 2) (dz := 1 / 4) (B := B) (mc := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have habs : |proposedRelError 2| = 1 / 27 := by rw [proposedRelError_two]; norm_num
  exact ⟨h0, hN, hint, by rw [hosc]; ring, habs, by linarith⟩

/-- Concrete witness at `Pe = 200`, `Δz = 1 / 5`, `mc = 12`, `mb = 38`, `md = 38` for the Galerkin
scheme: global discrete BVP validity and exact oscillation error `(7959403 / 24361803) * B`. -/
theorem witness_galerkin_pe200 (B : ℝ) :
    galerkinSol1D 200 (1 / 5) B 38 12 0 = 0 ∧
      galerkinSol1D 200 (1 / 5) B 38 12 93 = galerkinSol1D 200 (1 / 5) B 38 12 94 ∧
      (∀ k, 1 ≤ k → k ≤ 93 →
        diffOp1D 200 (galerkinSol1D 200 (1 / 5) B 38 12) k =
          galerkinRhs1D 200 (1 / 5) (pulseField B 38 12) k) ∧
      oscillationError (galerkinC2 200 (1 / 5) B 12) (pecletRatio 200) (1 / 5) 12 =
        B * (7959403 / 24361803) := by
  rcases galerkinSol1D_valid (Pe := 200) (by norm_num) (by norm_num) (1 / 5) B 38 12 38 with
    ⟨h0, hN, _, _, _, _, hint⟩
  have hosc := oscillationError_galerkinC2_eq_pe (Pe := 200) (dz := 1 / 5) (B := B) (mc := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h0, hN, hint, by rw [hosc]; ring⟩

/-- Concrete witness at `Pe = 400`, `Δz = 17 / 100`, `mc = 15`, `mb = 46`, `md = 46` for the
proposed scheme: global discrete BVP validity, exact oscillation error `-(399 / 64481201) * B`,
and quadratic decay verification `|proposedRelError 400| ≤ 1 / 400 ^ 2`. -/
theorem witness_proposed_pe400 (B : ℝ) :
    proposedSol1D 400 (17 / 100) B 46 15 0 = 0 ∧
      proposedSol1D 400 (17 / 100) B 46 15 112 = proposedSol1D 400 (17 / 100) B 46 15 113 ∧
      (∀ k, 1 ≤ k → k ≤ 112 →
        diffOp1D 400 (proposedSol1D 400 (17 / 100) B 46 15) k =
          proposedRhs1D 400 (17 / 100) (pulseField B 46 15) k) ∧
      oscillationError (proposedC2 400 (17 / 100) B 15) (pecletRatio 400) (17 / 100) 15 =
        B * (-(399 / 64481201)) ∧
      |proposedRelError 400| ≤ 1 / 400 ^ 2 := by
  rcases proposedSol1D_valid (Pe := 400) (by norm_num) (by norm_num) (17 / 100) B 46 15 46 with
    ⟨h0, hN, _, _, _, _, hint⟩
  have hosc := oscillationError_proposedC2_eq_pe (Pe := 400) (dz := 17 / 100) (B := B) (mc := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h0, hN, hint, by rw [hosc]; ring, abs_proposedRelError_le_inv_sq (by norm_num)⟩

end PeakErrorAnalysis

end Papers.arxiv_1608_01185
