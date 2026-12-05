module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisi Jiang, Juling Zeng, "An Effective
   Limited Feedback Scheme for FD-MIMO Based on Noncoherent Detection and Kronecker Product
   Codebook", arXiv:1605.00724 (v1), https://arxiv.org/abs/1605.00724. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# MISO Beamforming System Model, 3D UPA Channels, and Kronecker Product Codebooks

Formalizes the MISO limited-feedback beamforming model, the 3D Uniform Planar Array (UPA)
multipath and fully correlated channel models, and the Phase-Shift Keying (PSK) Kronecker
Product Codebook (KPC) construction.

## Main declarations

* `Papers.arxiv_1605_00724.misoReceive`: MISO received signal $y = \mathbf{H}\mathbf{w}x + n$.
* `Papers.arxiv_1605_00724.beamformingGain`: Normalized beamforming SNR gain
  $|\mathbf{H}\mathbf{w}|^2 / \|\mathbf{w}\|_2^2$.
* `Papers.arxiv_1605_00724.IsEGT`: Equal Gain Transmission condition $|w_t| = 1 / \sqrt{M_t}$.
* `Papers.arxiv_1605_00724.UPAParams`: Uniform Planar Array geometry
  $(M_{tH}, M_{tV}, d_H, d_V, \lambda)$.
* `Papers.arxiv_1605_00724.steering3D`: Single-path 3D UPA array response
  $\partial(\Theta) = \mathrm{vec}(\partial_H(\mu)\partial_V^T(\upsilon))$.
* `Papers.arxiv_1605_00724.multipathChannel`, `Papers.arxiv_1605_00724.fullCorrChannel`:
  Multipath and full-spatial-correlation 3D channel models.
* `Papers.arxiv_1605_00724.pskCodebook`, `Papers.arxiv_1605_00724.kpcCodebook`:
  Phase-normalized PSK codebooks and their Kronecker product codebook $W_K = W_V \otimes W_H$.

## Source correspondence

* `globecom.tex` (`arXiv:1605.00724v1`): Section II (Eqs. (1)–(4)) and Section III
  (Eq. (5), Table I).

## Formalization notes

* Section III (`globecom.tex`, line 178) writes $w_V^1 = 1/M_{tV}$ and $w_H^1 = 1/M_{tH}$, whereas
  Section II (line 126) specifies Equal Gain Transmission $|w_t| = 1/\sqrt{M_t}$ and
  $\|\mathbf{w}\|_2^2 = 1$. Here PSK codebooks use the unit-norm factor $1/\sqrt{M}$; see
  `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_00724

open Complex Real Matrix

/-- MISO received signal $y = \mathbf{H}\mathbf{w}x + n$ for channel vector
`H : Fin M_t → ℂ`, beamforming vector `w : Fin M_t → ℂ`, transmitted symbol `x : ℂ`,
and additive noise `n : ℂ`. -/
noncomputable def misoReceive {M_t : ℕ} (H w : Fin M_t → ℂ) (x n : ℂ) : ℂ :=
  (∑ t : Fin M_t, H t * w t) * x + n

lemma misoReceive_def {M_t : ℕ} (H w : Fin M_t → ℂ) (x n : ℂ) :
    misoReceive H w x n = (∑ t : Fin M_t, H t * w t) * x + n :=
  rfl

/-- Squared Euclidean norm $\sum_t |v_t|^2$ of a complex vector `v : ι → ℂ`. -/
noncomputable def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

lemma vecNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ∑ i : ι, ‖v i‖ ^ 2 :=
  rfl

@[simp]
lemma vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma vecNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [funext_iff]

lemma vecNormSq_pos_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 < vecNormSq v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [vecNormSq_nonneg, true_and, ne_eq, vecNormSq_eq_zero_iff]

/-- Complex bilinear pairing $\mathbf{H}\mathbf{v} = \sum_i H_i v_i$ between a row channel
`H : ι → ℂ` and a column beamforming vector `v : ι → ℂ`. -/
noncomputable def channelPair {ι : Type*} [Fintype ι] (H v : ι → ℂ) : ℂ :=
  ∑ i : ι, H i * v i

lemma channelPair_def {ι : Type*} [Fintype ι] (H v : ι → ℂ) :
    channelPair H v = ∑ i : ι, H i * v i :=
  rfl

/-- Normalized beamforming SNR gain $|\mathbf{H}\mathbf{v}|^2 / \|\mathbf{v}\|_2^2$. -/
noncomputable def beamformingGain {ι : Type*} [Fintype ι] (H v : ι → ℂ) : ℝ :=
  ‖channelPair H v‖ ^ 2 / vecNormSq v

lemma beamformingGain_def {ι : Type*} [Fintype ι] (H v : ι → ℂ) :
    beamformingGain H v = ‖channelPair H v‖ ^ 2 / vecNormSq v :=
  rfl

@[simp]
lemma beamformingGain_nonneg {ι : Type*} [Fintype ι] (H v : ι → ℂ) :
    0 ≤ beamformingGain H v :=
  div_nonneg (sq_nonneg _) (vecNormSq_nonneg v)

lemma beamformingGain_smul {ι : Type*} [Fintype ι] (H v : ι → ℂ) {c : ℂ} (hc : c ≠ 0) :
    beamformingGain H (c • v) = beamformingGain H v := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hpair : channelPair H (c • v) = c * channelPair H v := by
    simp only [channelPair_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hnorm : vecNormSq (c • v) = ‖c‖ ^ 2 * vecNormSq v := by
    simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [beamformingGain_def, hpair, hnorm, norm_mul, mul_pow]
  exact mul_div_mul_left _ _ hc2

/-- Equal Gain Transmission (EGT) property: every antenna weight has modulus $1 / \sqrt{M_t}$. -/
def IsEGT {M_t : ℕ} (w : Fin M_t → ℂ) : Prop :=
  ∀ t : Fin M_t, ‖w t‖ = 1 / Real.sqrt M_t

lemma isEGT_iff {M_t : ℕ} (w : Fin M_t → ℂ) :
    IsEGT w ↔ ∀ t : Fin M_t, ‖w t‖ = 1 / Real.sqrt M_t :=
  Iff.rfl

/-- Any EGT beamforming vector on $M_t \ge 1$ transmit antennas has unit Euclidean norm
$\|\mathbf{w}\|_2^2 = 1$. -/
lemma IsEGT.vecNormSq_eq_one {M_t : ℕ} [NeZero M_t] {w : Fin M_t → ℂ} (hw : IsEGT w) :
    vecNormSq w = 1 := by
  have hpos : (0 : ℝ) < M_t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M_t))
  rw [vecNormSq_def]
  rw [isEGT_iff] at hw
  have hsum : ∑ t : Fin M_t, ‖w t‖ ^ 2 = (M_t : ℝ) * (1 / Real.sqrt M_t) ^ 2 := by
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, one_div, inv_pow, Real.sq_sqrt hpos.le]
  exact mul_inv_cancel₀ hpos.ne'

/-- Parameters of a 3D Uniform Planar Array (UPA): horizontal and vertical antenna counts
$M_{tH}, M_{tV} \ge 1$, element spacings $d_H, d_V > 0$, and carrier wavelength $\lambda > 0$. -/
structure UPAParams where
  /-- Number of horizontal transmit antennas $M_{tH}$. -/
  M_tH : ℕ
  /-- Number of vertical transmit antennas $M_{tV}$. -/
  M_tV : ℕ
  /-- Horizontal antenna spacing $d_H$. -/
  d_H : ℝ
  /-- Vertical antenna spacing $d_V$. -/
  d_V : ℝ
  /-- Carrier wavelength $\lambda$. -/
  wavelength : ℝ
  hM_tH : 0 < M_tH
  hM_tV : 0 < M_tV
  hd_H : 0 < d_H
  hd_V : 0 < d_V
  hwavelength : 0 < wavelength

/-- Total number of transmit antennas $M_t = M_{tH} M_{tV}$ in the UPA. -/
def UPAParams.numAntennas (P : UPAParams) : ℕ :=
  P.M_tH * P.M_tV

lemma UPAParams.numAntennas_def (P : UPAParams) : P.numAntennas = P.M_tH * P.M_tV :=
  rfl

lemma UPAParams.numAntennas_pos (P : UPAParams) : 0 < P.numAntennas :=
  Nat.mul_pos P.hM_tH P.hM_tV

/-- Horizontal spatial phase frequency $\mu = \frac{2\pi}{\lambda} d_H \cos\varphi \sin\theta$
for elevation angle $\theta$ and azimuth angle $\varphi$. -/
noncomputable def spatialFreqH (P : UPAParams) (θ φ : ℝ) : ℝ :=
  2 * Real.pi / P.wavelength * P.d_H * Real.cos φ * Real.sin θ

lemma spatialFreqH_def (P : UPAParams) (θ φ : ℝ) :
    spatialFreqH P θ φ = 2 * Real.pi / P.wavelength * P.d_H * Real.cos φ * Real.sin θ :=
  rfl

/-- Vertical spatial phase frequency $\upsilon = \frac{2\pi}{\lambda} d_V \cos\theta$
for elevation angle $\theta$. -/
noncomputable def spatialFreqV (P : UPAParams) (θ : ℝ) : ℝ :=
  2 * Real.pi / P.wavelength * P.d_V * Real.cos θ

lemma spatialFreqV_def (P : UPAParams) (θ : ℝ) :
    spatialFreqV P θ = 2 * Real.pi / P.wavelength * P.d_V * Real.cos θ :=
  rfl

/-- Horizontal UPA steering vector $\partial_H(\mu) =
[1, e^{-j\mu}, \dots, e^{-j(M_{tH}-1)\mu}]^T$. -/
noncomputable def steeringH (M_tH : ℕ) (μ : ℝ) : Fin M_tH → ℂ :=
  fun m ↦ Complex.exp (-Complex.I * (m : ℂ) * (μ : ℂ))

@[simp]
lemma steeringH_apply (M_tH : ℕ) (μ : ℝ) (m : Fin M_tH) :
    steeringH M_tH μ m = Complex.exp (-Complex.I * (m : ℂ) * (μ : ℂ)) :=
  rfl

lemma steeringH_zero (M_tH : ℕ) [NeZero M_tH] (μ : ℝ) :
    steeringH M_tH μ 0 = 1 := by
  simp

/-- Vertical UPA steering vector $\partial_V(\upsilon) =
[1, e^{-j\upsilon}, \dots, e^{-j(M_{tV}-1)\upsilon}]^T$. -/
noncomputable def steeringV (M_tV : ℕ) (υ : ℝ) : Fin M_tV → ℂ :=
  fun n ↦ Complex.exp (-Complex.I * (n : ℂ) * (υ : ℂ))

@[simp]
lemma steeringV_apply (M_tV : ℕ) (υ : ℝ) (n : Fin M_tV) :
    steeringV M_tV υ n = Complex.exp (-Complex.I * (n : ℂ) * (υ : ℂ)) :=
  rfl

lemma steeringV_zero (M_tV : ℕ) [NeZero M_tV] (υ : ℝ) :
    steeringV M_tV υ 0 = 1 := by
  simp

/-- Rank-one outer product matrix $\mathbf{u}\mathbf{v}^T : \mathrm{Matrix}\,m\,n\,\mathbb{C}$. -/
def outerProd {m n : Type*} (u : m → ℂ) (v : n → ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ u i * v j

@[simp]
lemma outerProd_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (i : m) (j : n) :
    outerProd u v i j = u i * v j :=
  rfl

/-- Single-path normalized impulse response
$\partial(\Theta) = \mathrm{vec}(\partial_H(\mu)\partial_V^T(\upsilon))$
for AoD $\Theta = (\theta, \varphi)$, on $\mathrm{Fin}\,M_{tV} \times \mathrm{Fin}\,M_{tH}$. -/
noncomputable def steering3D (P : UPAParams) (θ φ : ℝ) :
    Fin P.M_tV × Fin P.M_tH → ℂ :=
  Matrix.vec (outerProd (steeringH P.M_tH (spatialFreqH P θ φ))
    (steeringV P.M_tV (spatialFreqV P θ)))

@[simp]
lemma steering3D_apply (P : UPAParams) (θ φ : ℝ) (n : Fin P.M_tV) (m : Fin P.M_tH) :
    steering3D P θ φ (n, m) =
      steeringH P.M_tH (spatialFreqH P θ φ) m * steeringV P.M_tV (spatialFreqV P θ) n :=
  rfl

/-- Multi-path 3D channel impulse response
$h(t) = \sum_{i=1}^{I_{MPC}} \alpha_i(t) \partial(\Theta_i)$. -/
noncomputable def multipathChannel (P : UPAParams) {I_MPC : ℕ}
    (α : Fin I_MPC → ℂ) (θ φ : Fin I_MPC → ℝ) :
    Fin P.M_tV × Fin P.M_tH → ℂ :=
  fun nm ↦ ∑ i : Fin I_MPC, α i * steering3D P (θ i) (φ i) nm

lemma multipathChannel_apply (P : UPAParams) {I_MPC : ℕ}
    (α : Fin I_MPC → ℂ) (θ φ : Fin I_MPC → ℝ) (nm : Fin P.M_tV × Fin P.M_tH) :
    multipathChannel P α θ φ nm = ∑ i : Fin I_MPC, α i * steering3D P (θ i) (φ i) nm :=
  rfl

/-- Full spatial correlation 3D channel $h(t) = \alpha(t) \partial(\Theta)$. -/
noncomputable def fullCorrChannel (P : UPAParams) (α : ℂ) (θ φ : ℝ) :
    Fin P.M_tV × Fin P.M_tH → ℂ :=
  α • steering3D P θ φ

@[simp]
lemma fullCorrChannel_apply (P : UPAParams) (α : ℂ) (θ φ : ℝ) (nm : Fin P.M_tV × Fin P.M_tH) :
    fullCorrChannel P α θ φ nm = α * steering3D P θ φ nm :=
  rfl

/-- $N$-PSK constellation symbol $e^{j 2\pi k / N}$. -/
noncomputable def pskSymbol (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

lemma pskSymbol_def (N : ℕ) (k : ℤ) :
    pskSymbol N k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) :=
  rfl

@[simp]
lemma pskSymbol_zero (N : ℕ) : pskSymbol N 0 = 1 := by
  simp [pskSymbol]

@[simp]
lemma norm_pskSymbol (N : ℕ) (k : ℤ) : ‖pskSymbol N k‖ = 1 := by
  have harg : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [pskSymbol_def, harg, Complex.norm_exp_ofReal_mul_I]

lemma pskSymbol_add (N : ℕ) (a b : ℤ) :
    pskSymbol N (a + b) = pskSymbol N a * pskSymbol N b := by
  rw [pskSymbol_def, pskSymbol_def, pskSymbol_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma pskSymbol_periodic (N : ℕ) [NeZero N] (k : ℤ) :
    pskSymbol N (k + N) = pskSymbol N k := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [pskSymbol_add, pskSymbol_def, pskSymbol_def]
  have h1 : (2 : ℂ) * Real.pi * Complex.I * ((N : ℤ) : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp [hN]
  rw [h1, Complex.exp_two_pi_mul_I, mul_one]

/-- Phase-normalized $N$-PSK codeword of length $M$ determined by phase index vector
`g : Fin M → Fin N` with `g 0 = 0`, scaled by $1 / \sqrt{M}$ for unit Euclidean norm. -/
noncomputable def pskCodeword (M N : ℕ) (g : Fin M → Fin N) : Fin M → ℂ :=
  fun m ↦ ((1 / Real.sqrt M : ℝ) : ℂ) * pskSymbol N (g m : ℕ)

@[simp]
lemma pskCodeword_apply (M N : ℕ) (g : Fin M → Fin N) (m : Fin M) :
    pskCodeword M N g m = ((1 / Real.sqrt M : ℝ) : ℂ) * pskSymbol N (g m : ℕ) :=
  rfl

lemma norm_pskCodeword_apply (M N : ℕ) (g : Fin M → Fin N) (m : Fin M) :
    ‖pskCodeword M N g m‖ = 1 / Real.sqrt M := by
  rw [pskCodeword_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), norm_pskSymbol, mul_one]

lemma vecNormSq_pskCodeword {M N : ℕ} [NeZero M] (g : Fin M → Fin N) :
    vecNormSq (pskCodeword M N g) = 1 :=
  IsEGT.vecNormSq_eq_one fun m ↦ norm_pskCodeword_apply M N g m

/-- Phase-normalized $N$-PSK codebook $W_X$ of length $M$ (with $0$-th entry normalized to
phase $0$, i.e. $g_0 = 0$). -/
def pskCodebook (M N : ℕ) [NeZero M] [NeZero N] : Set (Fin M → ℂ) :=
  { w | ∃ g : Fin M → Fin N, g 0 = 0 ∧ w = pskCodeword M N g }

lemma mem_pskCodebook_iff {M N : ℕ} [NeZero M] [NeZero N] {w : Fin M → ℂ} :
    w ∈ pskCodebook M N ↔ ∃ g : Fin M → Fin N, g 0 = 0 ∧ w = pskCodeword M N g :=
  Iff.rfl

/-- Kronecker product of two vectors
$\mathbf{w}_V \otimes \mathbf{w}_H = \mathrm{vec}(\mathbf{w}_H \mathbf{w}_V^T)$
indexed on $\mathrm{Fin}\,M_{tV} \times \mathrm{Fin}\,M_{tH}$. -/
def vecKron {M_tV M_tH : ℕ} (w_V : Fin M_tV → ℂ) (w_H : Fin M_tH → ℂ) :
    Fin M_tV × Fin M_tH → ℂ :=
  Matrix.vec (outerProd w_H w_V)

@[simp]
lemma vecKron_apply {M_tV M_tH : ℕ} (w_V : Fin M_tV → ℂ) (w_H : Fin M_tH → ℂ)
    (n : Fin M_tV) (m : Fin M_tH) :
    vecKron w_V w_H (n, m) = w_H m * w_V n :=
  rfl

/-- Kronecker Product Codebook $W_K = W_V \otimes W_H$ formed from vertical codebook
`pskCodebook M_tV N_V` and horizontal codebook `pskCodebook M_tH N_H`. -/
def kpcCodebook (M_tV M_tH N_V N_H : ℕ) [NeZero M_tV] [NeZero M_tH] [NeZero N_V] [NeZero N_H] :
    Set (Fin M_tV × Fin M_tH → ℂ) :=
  { w | ∃ w_V ∈ pskCodebook M_tV N_V, ∃ w_H ∈ pskCodebook M_tH N_H, w = vecKron w_V w_H }

lemma mem_kpcCodebook_iff {M_tV M_tH N_V N_H : ℕ}
    [NeZero M_tV] [NeZero M_tH] [NeZero N_V] [NeZero N_H]
    {w : Fin M_tV × Fin M_tH → ℂ} :
    w ∈ kpcCodebook M_tV M_tH N_V N_H ↔
      ∃ w_V ∈ pskCodebook M_tV N_V, ∃ w_H ∈ pskCodebook M_tH N_H, w = vecKron w_V w_H :=
  Iff.rfl

/-- Every KPC codeword has entrywise modulus $1 / \sqrt{M_{tV} M_{tH}}$
(Equal Gain Transmission). -/
lemma norm_apply_of_mem_kpcCodebook {M_tV M_tH N_V N_H : ℕ}
    [NeZero M_tV] [NeZero M_tH] [NeZero N_V] [NeZero N_H]
    {w : Fin M_tV × Fin M_tH → ℂ} (hw : w ∈ kpcCodebook M_tV M_tH N_V N_H)
    (nm : Fin M_tV × Fin M_tH) :
    ‖w nm‖ = 1 / Real.sqrt (M_tV * M_tH : ℕ) := by
  rw [mem_kpcCodebook_iff] at hw
  rcases hw with ⟨w_V, ⟨g_V, _, rfl⟩, w_H, ⟨g_H, _, rfl⟩, rfl⟩
  rw [vecKron_apply, norm_mul, norm_pskCodeword_apply, norm_pskCodeword_apply]
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), one_div_mul_one_div, mul_comm]

/-- Every KPC codeword has unit Euclidean norm $\|\mathbf{w}\|_2^2 = 1$. -/
lemma vecNormSq_eq_one_of_mem_kpcCodebook {M_tV M_tH N_V N_H : ℕ}
    [NeZero M_tV] [NeZero M_tH] [NeZero N_V] [NeZero N_H]
    {w : Fin M_tV × Fin M_tH → ℂ} (hw : w ∈ kpcCodebook M_tV M_tH N_V N_H) :
    vecNormSq w = 1 := by
  have hpos : (0 : ℝ) < (M_tV * M_tH : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne M_tV))
      (Nat.pos_of_ne_zero (NeZero.ne M_tH)))
  rw [vecNormSq_def]
  have hsum : ∑ nm : Fin M_tV × Fin M_tH, ‖w nm‖ ^ 2 =
      ((M_tV * M_tH : ℕ) : ℝ) * (1 / Real.sqrt (M_tV * M_tH : ℕ)) ^ 2 := by
    simp [norm_apply_of_mem_kpcCodebook hw]
  rw [hsum, one_div, inv_pow, Real.sq_sqrt hpos.le]
  exact mul_inv_cancel₀ hpos.ne'

end Papers.arxiv_1605_00724
