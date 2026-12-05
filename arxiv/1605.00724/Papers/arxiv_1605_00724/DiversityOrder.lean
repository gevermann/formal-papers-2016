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

public import Papers.arxiv_1605_00724.DualityAndDecomposition
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Full Diversity Order of Kronecker Product Codebooks in MISO Limited Feedback

Formalizes Section V of `arXiv:1605.00724v1`: the asymptotic diversity order definition (eq. 15),
the unitarity of the Kronecker DFT sub-codebook $U_K = U_H \otimes U_V$ (eq. 16), the embedding
of DFT Kronecker columns into the PSK Kronecker Product Codebook $W_K$, the unconditional proofs
of Lo's maximum diversity bound ($D \le M_t$) and Love–Heath Lemma 1 over i.i.d. Rayleigh fading
channels, and Corollary 1 (full diversity order $D = M_{tV} M_{tH}$ for KPC).

## Main declarations

* `Papers.arxiv_1605_00724.dftKroneckerHV`, `Papers.arxiv_1605_00724.dftKronecker`:
  Kronecker product DFT matrices $U_H \otimes U_V$ and $U_V \otimes U_H$.
* `Papers.arxiv_1605_00724.dftKroneckerHV_mul_conjTranspose`: Unitarity identity
  $U_K U_K^H = I_K$ (Eq. (16)).
* `Papers.arxiv_1605_00724.dftKronecker_col_mem_kpcCodebook`: Membership of all
  $M_{tV} M_{tH}$ Kronecker DFT columns in $W_K = W_V \otimes W_H$ whenever
  $M_{tV} \mid N_V$ and $M_{tH} \mid N_H$.
* `Papers.arxiv_1605_00724.kpc_tight_frame_sum`,
  `Papers.arxiv_1605_00724.exists_kpc_gain_ge_div`: Tight-frame identity and uniform
  $\|\mathbf{H}\|_2^2 / M_t$ gain lower bound for $W_K$ whenever
  $(M_{tV} = 1 \lor N_V \ge 2) \land (M_{tH} = 1 \lor N_H \ge 2)$.
* `Papers.arxiv_1605_00724.AchievesDiversityOrder`: Asymptotic diversity order
  $\lim_{\gamma \to \infty} \log P_e(\gamma) / \log \gamma = -D$ (Eq. (15)).
* `Papers.arxiv_1605_00724.diversityOrder_le_numAntennas`: Lo (1999) maximum achievable
  diversity order $D \le M_t$.
* `Papers.arxiv_1605_00724.achievesDiversityOrder_of_gain_lower_bound`,
  `Papers.arxiv_1605_00724.achievesDiversityOrder_of_orthogonal_subset`: Full diversity order from
  a uniform linear gain lower bound and Love & Heath (2003) Lemma 1 over i.i.d. Rayleigh fading.
* `Papers.arxiv_1605_00724.kpc_achieves_full_diversity_order`: Corollary 1 establishing that
  a MISO limited-feedback system employing KPC achieves full diversity order $D = M_t$ under the
  exact necessary-and-sufficient constellation condition
  $(M_{tV} = 1 \lor N_V \ge 2) \land (M_{tH} = 1 \lor N_H \ge 2)$.

## Source correspondence

* `globecom.tex` (`arXiv:1605.00724v1`): Section V (Eq. (15), Eq. (16), and Corollary 1).

## Formalization notes

* The paper's DFT-subset proof of Corollary 1 ($U_K \subseteq W_K$) requires $M_{tV} \mid N_V$
  and $M_{tH} \mid N_H$, whereas Corollary 1 itself holds for every non-trivial PSK constellation
  satisfying $(M_{tV} = 1 \lor N_V \ge 2) \land (M_{tH} = 1 \lor N_H \ge 2)$ via the KPC
  tight-frame identity (`kpc_tight_frame_sum`), failing only when a multi-antenna dimension uses
  a trivial $1$-PSK constellation ($N = 1, M \ge 2$). See `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_00724

open Complex Real Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped Kronecker NNReal ENNReal

/-- Horizontal $M_{tH} \times M_{tH}$ unitary DFT matrix $U_H$. -/
noncomputable def dftBlockH (M_tH : ℕ) : Matrix (Fin M_tH) (Fin M_tH) ℂ :=
  Matrix.dftMatrix M_tH

/-- Vertical $M_{tV} \times M_{tV}$ unitary DFT matrix $U_V$. -/
noncomputable def dftBlockV (M_tV : ℕ) : Matrix (Fin M_tV) (Fin M_tV) ℂ :=
  Matrix.dftMatrix M_tV

/-- Kronecker product DFT matrix $U_K = U_H \otimes U_V$ in the paper's horizontal-first
ordering (Section V, eq. 16). -/
noncomputable def dftKroneckerHV (M_tH M_tV : ℕ) :
    Matrix (Fin M_tH × Fin M_tV) (Fin M_tH × Fin M_tV) ℂ :=
  dftBlockH M_tH ⊗ₖ dftBlockV M_tV

/-- Kronecker product DFT matrix $U_V \otimes U_H$ matching the product indexing
`Fin M_tV × Fin M_tH` of `vecKron` and `kpcCodebook`. -/
noncomputable def dftKronecker (M_tV M_tH : ℕ) :
    Matrix (Fin M_tV × Fin M_tH) (Fin M_tV × Fin M_tH) ℂ :=
  dftBlockV M_tV ⊗ₖ dftBlockH M_tH

@[simp]
lemma dftKronecker_apply (M_tV M_tH : ℕ) (n : Fin M_tV) (m : Fin M_tH)
    (j_V : Fin M_tV) (j_H : Fin M_tH) :
    dftKronecker M_tV M_tH (n, m) (j_V, j_H) =
      Matrix.dftMatrix M_tV n j_V * Matrix.dftMatrix M_tH m j_H :=
  rfl

/-- Equation (16): $U_K U_K^H = (U_H \otimes U_V)(U_H \otimes U_V)^H
= (U_H U_H^H) \otimes (U_V U_V^H) = I_H \otimes I_V = I_K$. -/
theorem dftKroneckerHV_mul_conjTranspose (M_tH M_tV : ℕ) [NeZero M_tH] [NeZero M_tV] :
    dftKroneckerHV M_tH M_tV * (dftKroneckerHV M_tH M_tV)ᴴ = 1 := by
  have hH : dftBlockH M_tH * (dftBlockH M_tH)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup M_tH)
  have hV : dftBlockV M_tV * (dftBlockV M_tV)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup M_tV)
  calc
    dftKroneckerHV M_tH M_tV * (dftKroneckerHV M_tH M_tV)ᴴ
        = (dftBlockH M_tH ⊗ₖ dftBlockV M_tV) * (dftBlockH M_tH ⊗ₖ dftBlockV M_tV)ᴴ := rfl
    _ = (dftBlockH M_tH ⊗ₖ dftBlockV M_tV) * ((dftBlockH M_tH)ᴴ ⊗ₖ (dftBlockV M_tV)ᴴ) := by
          rw [Matrix.conjTranspose_kronecker]
    _ = (dftBlockH M_tH * (dftBlockH M_tH)ᴴ) ⊗ₖ (dftBlockV M_tV * (dftBlockV M_tV)ᴴ) := by
          rw [← Matrix.mul_kronecker_mul]
    _ = (1 : Matrix (Fin M_tH) (Fin M_tH) ℂ) ⊗ₖ (1 : Matrix (Fin M_tV) (Fin M_tV) ℂ) := by
          rw [hH, hV]
    _ = 1 := Matrix.one_kronecker_one

/-- Unitarity of $U_V \otimes U_H$ in `Matrix.unitaryGroup (Fin M_tV × Fin M_tH) ℂ`. -/
theorem dftKronecker_mem_unitaryGroup (M_tV M_tH : ℕ) [NeZero M_tV] [NeZero M_tH] :
    dftKronecker M_tV M_tH ∈ Matrix.unitaryGroup (Fin M_tV × Fin M_tH) ℂ :=
  Matrix.kronecker_mem_unitary
    (Matrix.dftMatrix_mem_unitaryGroup M_tV)
    (Matrix.dftMatrix_mem_unitaryGroup M_tH)

/-- Every column $j$ of the $M \times M$ DFT matrix belongs to the phase-normalized $N$-PSK
codebook `pskCodebook M N` whenever $M \mid N$. -/
theorem dftColumn_mem_pskCodebook {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (j : Fin M) :
    (Matrix.dftMatrix M).col j ∈ pskCodebook M N := by
  rcases hMN with ⟨q, hN_eq⟩
  have hN_pos : (0 : ℤ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_ne' : (N : ℤ) ≠ 0 := hN_pos.ne'
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let raw : Fin M → ℤ := fun i ↦ -(i.1 : ℤ) * (j.1 : ℤ) * (q : ℤ)
  let g : Fin M → Fin N := fun i ↦
    ⟨(raw i % (N : ℤ)).toNat, by
      have h0 : 0 ≤ raw i % (N : ℤ) := Int.emod_nonneg _ hN_ne'
      have hlt : raw i % (N : ℤ) < N := Int.emod_lt_of_pos _ hN_pos
      omega⟩
  refine ⟨g, ?_, ?_⟩
  · ext
    simp [g, raw]
  · ext i
    simp only [Matrix.col_apply, Matrix.dftMatrix_apply, pskCodeword_apply, pskSymbol_def]
    have hcoeff : ((Real.sqrt M : ℂ)⁻¹) = ((1 / Real.sqrt M : ℝ) : ℂ) := by
      push_cast
      simp [one_div]
    rw [hcoeff]
    congr 1
    have hmod_nat : ((g i : ℕ) : ℤ) = raw i % (N : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hN_pos.ne')
    obtain ⟨k, hk⟩ : ∃ k : ℤ, raw i = raw i % (N : ℤ) + (N : ℤ) * k :=
      ⟨raw i / (N : ℤ), (Int.emod_add_mul_ediv _ _).symm⟩
    have hraw_eq :
        (2 : ℂ) * Real.pi * Complex.I * ((g i : ℕ) : ℂ) / (N : ℂ) =
          -2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (M : ℂ) +
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hcast_mod : (((g i : ℕ) : ℤ) : ℂ) = (raw i : ℂ) - (N : ℂ) * (k : ℂ) := by
        rw [hmod_nat]
        have hk' : ((raw i % (N : ℤ) : ℤ) : ℂ) = (raw i : ℂ) - (N : ℂ) * (k : ℂ) := by
          have := congr_arg (Int.cast (R := ℂ)) hk
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
          calc
            ((raw i % (N : ℤ) : ℤ) : ℂ)
                = ((raw i % (N : ℤ) : ℤ) : ℂ) + (N : ℂ) * (k : ℂ) - (N : ℂ) * (k : ℂ) := by ring
            _ = (raw i : ℂ) - (N : ℂ) * (k : ℂ) := by rw [← this]
        exact hk'
      have hN_cast : (N : ℂ) = (M : ℂ) * (q : ℂ) := by
        exact_mod_cast hN_eq
      have hraw_cast : (raw i : ℂ) = -((i : ℂ) * (j : ℂ) * (q : ℂ)) := by
        dsimp only [raw]
        push_cast
        ring
      have hq_ne : (q : ℂ) ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hN_cast
        exact hN_ne hN_cast
      calc
        (2 : ℂ) * Real.pi * Complex.I * ((g i : ℕ) : ℂ) / (N : ℂ)
            = (2 : ℂ) * Real.pi * Complex.I * (((g i : ℕ) : ℤ) : ℂ) / (N : ℂ) := by
              norm_cast
        _ = (2 : ℂ) * Real.pi * Complex.I * ((raw i : ℂ) - (N : ℂ) * (k : ℂ)) / (N : ℂ) := by
              rw [hcast_mod]
        _ = (2 : ℂ) * Real.pi * Complex.I * (-((i : ℂ) * (j : ℂ) * (q : ℂ))) /
              ((M : ℂ) * (q : ℂ)) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              rw [hraw_cast, hN_cast]
              push_cast
              field_simp [hM_ne, hq_ne]
              ring
        _ = -2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (M : ℂ) +
              ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              field_simp [hM_ne, hq_ne]
    symm
    have hraw_eq' :
        (2 : ℂ) * Real.pi * Complex.I * (((g i : ℕ) : ℤ) : ℂ) / (N : ℂ) =
          -2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (M : ℂ) +
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simpa using hraw_eq
    rw [hraw_eq', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Column `(j_V, j_H)` of `dftKronecker M_tV M_tH` is the Kronecker vector product
`vecKron (dftMatrix M_tV).col j_V (dftMatrix M_tH).col j_H`. -/
lemma dftKronecker_col_eq_vecKron (M_tV M_tH : ℕ) (j_V : Fin M_tV) (j_H : Fin M_tH) :
    (dftKronecker M_tV M_tH).col (j_V, j_H) =
      vecKron ((Matrix.dftMatrix M_tV).col j_V) ((Matrix.dftMatrix M_tH).col j_H) := by
  ext ⟨n, m⟩
  simp only [Matrix.col_apply, dftKronecker, dftBlockV, dftBlockH, Matrix.kroneckerMap_apply,
    vecKron_apply]
  ring

/-- Every column of the Kronecker DFT matrix $U_V \otimes U_H$ belongs to the KPC
$W_K = W_V \otimes W_H$ whenever $M_{tV} \mid N_V$ and $M_{tH} \mid N_H$. -/
theorem dftKronecker_col_mem_kpcCodebook {M_tV M_tH N_V N_H : ℕ}
    [NeZero M_tV] [NeZero M_tH] [NeZero N_V] [NeZero N_H]
    (hV : M_tV ∣ N_V) (hH : M_tH ∣ N_H) (j : Fin M_tV × Fin M_tH) :
    (dftKronecker M_tV M_tH).col j ∈ kpcCodebook M_tV M_tH N_V N_H := by
  rw [dftKronecker_col_eq_vecKron]
  exact ⟨_, dftColumn_mem_pskCodebook hV j.1, _, dftColumn_mem_pskCodebook hH j.2, rfl⟩

/-- The $M_{tV} M_{tH}$ columns of `dftKronecker M_tV M_tH` form an orthonormal family in
`EuclideanSpace ℂ (Fin M_tV × Fin M_tH)`. -/
theorem dftKronecker_cols_orthonormal (M_tV M_tH : ℕ) [NeZero M_tV] [NeZero M_tH] :
    Orthonormal ℂ (fun j : Fin M_tV × Fin M_tH ↦
      WithLp.toLp 2 ((dftKronecker M_tV M_tH).col j)) := by
  have hu : (dftKronecker M_tV M_tH)ᴴ * dftKronecker M_tV M_tH = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (dftKronecker_mem_unitaryGroup M_tV M_tH)
  rw [orthonormal_iff_ite]
  intro i j
  have hij := congr_fun (congr_fun hu i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.col_apply] at hij ⊢
  convert hij using 2 with k
  simp [mul_comm]

/-- Maximum number of pairwise orthogonal nonzero vectors in $\mathbb{C}^{\iota}$ is
$\mathrm{Fintype.card}\,\iota$. -/
theorem card_le_of_pairwise_orth {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℂ))
    (hnz : ∀ u ∈ S, u ≠ 0)
    (horth : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → hermInner u v = 0) :
    S.card ≤ Fintype.card ι := by
  classical
  have hli : LinearIndependent ℂ (fun u : S ↦ (u.1 : ι → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg u
    have hinner_zero : hermInner u.1 (∑ v : S, g v • v.1) = 0 := by
      rw [hg]
      simp [hermInner_def]
    have hsum : hermInner u.1 (∑ v : S, g v • v.1) = g u * (vecNormSq u.1 : ℂ) := by
      simp only [hermInner_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ v : S,
          ∑ i : ι, star (u.1 i) * (g v * v.1 i) =
            if v = u then g u * (vecNormSq u.1 : ℂ) else 0 := by
        intro v
        split_ifs with hvu
        · subst hvu
          simp only [vecNormSq_def, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_pow, sq]
        · have h0 : hermInner u.1 v.1 = 0 :=
            horth u.1 u.2 v.1 v.2 (fun h ↦ hvu (Subtype.ext h.symm))
          calc
            ∑ i : ι, star (u.1 i) * (g v * v.1 i)
                = g v * hermInner u.1 v.1 := by
                  simp only [hermInner_def, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  ring
            _ = 0 := by rw [h0, mul_zero]
      simp_rw [hterm]
      simp
    rw [hsum, mul_eq_zero] at hinner_zero
    rcases hinner_zero with hgu | hnorm0
    · exact hgu
    · exfalso
      have hreal : vecNormSq u.1 = 0 := by exact_mod_cast hnorm0
      exact hnz u.1 u.2 ((vecNormSq_eq_zero_iff u.1).mp hreal)
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-- Cauchy–Schwarz upper bound on normalized beamforming SNR gain:
$|\mathbf{H}\mathbf{v}|^2 / \|\mathbf{v}\|_2^2 \le \|\mathbf{H}\|_2^2$ for every
$\mathbf{v} \ne 0$. -/
theorem beamformingGain_le_vecNormSq {ι : Type*} [Fintype ι] (H v : ι → ℂ) (hv : v ≠ 0) :
    beamformingGain H v ≤ vecNormSq H := by
  have hv_pos : 0 < vecNormSq v := (vecNormSq_pos_iff v).mpr hv
  rw [beamformingGain_def, div_le_iff₀ hv_pos]
  have hcs := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 (fun i ↦ star (H i))) (WithLp.toLp 2 v)
  have hinner : inner ℂ (WithLp.toLp 2 (fun i ↦ star (H i))) (WithLp.toLp 2 v) =
      channelPair H v := by
    rw [PiLp.inner_apply]
    simp [channelPair_def, mul_comm]
  have hnormH : ‖WithLp.toLp 2 (fun i ↦ star (H i))‖ ^ 2 = vecNormSq H := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [vecNormSq_def]
  have hnormv : ‖WithLp.toLp 2 v‖ ^ 2 = vecNormSq v := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [vecNormSq_def]
  rw [hinner] at hcs
  have hsq : ‖channelPair H v‖ ^ 2 ≤
      (‖WithLp.toLp 2 (fun i ↦ star (H i))‖ * ‖WithLp.toLp 2 v‖) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  rw [mul_pow, hnormH, hnormv] at hsq
  exact hsq

/-- Parseval identity for any orthonormal family indexing $\iota$:
$\sum_{j \in \iota} |\mathbf{H}\mathbf{u}_j|^2 = \|\mathbf{H}\|_2^2$. -/
theorem parseval_channelPair_orthonormal {ι : Type*} [Fintype ι]
    (u : ι → (ι → ℂ))
    (horth : Orthonormal ℂ (fun j ↦ WithLp.toLp 2 (u j)))
    (H : ι → ℂ) :
    ∑ j : ι, ‖channelPair H (u j)‖ ^ 2 = vecNormSq H := by
  classical
  let U : Matrix ι ι ℂ := Matrix.of fun i j ↦ u j i
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j₁ j₂
    rw [orthonormal_iff_ite] at horth
    have h12 := horth j₁ j₂
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.star_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.one_apply, U] at h12 ⊢
    convert h12 using 2 with i
    simp only [Complex.star_def, mul_comm]
  have hUUH : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hcomplex :
      ((∑ j : ι, ‖channelPair H (u j)‖ ^ 2 : ℝ) : ℂ) = ((vecNormSq H : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [Complex.ofReal_sum, hnorm_sq, channelPair_def, star_sum, star_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hdiag :
        ∑ i₂ : ι, ∑ j : ι, ∑ i₁ : ι, H i₁ * u j i₁ * (star (u j i₂) * star (H i₂)) =
          ∑ i₂ : ι, H i₂ * star (H i₂) := by
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      have hswap :
          ∑ j : ι, ∑ i₁ : ι, H i₁ * u j i₁ * (star (u j i₂) * star (H i₂)) =
            ∑ i₁ : ι, H i₁ * star (H i₂) * (U * Uᴴ) i₁ i₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Finset.mul_sum, U]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hswap, hUUH]
      simp [Matrix.one_apply]
    rw [hdiag, vecNormSq_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hnorm_sq (H i)).symm
  exact Complex.ofReal_injective hcomplex

/-- If a codebook $W \subseteq \mathbb{C}^{\iota}$ contains $\mathrm{Fintype.card}\,\iota$
orthonormal vectors, then for every channel $\mathbf{H}$ there exists $\mathbf{w} \in W$
with $\mathbf{w} \ne 0$ and $\mathrm{beamformingGain}(\mathbf{H}, \mathbf{w})
\ge \|\mathbf{H}\|_2^2 / \mathrm{Fintype.card}\,\iota$. -/
theorem exists_orth_gain_ge_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (W : Set (ι → ℂ))
    (u : ι → (ι → ℂ))
    (huW : ∀ j, u j ∈ W)
    (horth : Orthonormal ℂ (fun j ↦ WithLp.toLp 2 (u j)))
    (H : ι → ℂ) :
    ∃ w ∈ W, w ≠ 0 ∧ vecNormSq H / (Fintype.card ι : ℝ) ≤ beamformingGain H w := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun j : ι ↦ ‖channelPair H (u j)‖ ^ 2) Finset.univ_nonempty
  have hsum_le : ∑ j : ι, ‖channelPair H (u j)‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * ‖channelPair H (u j₀)‖ ^ 2 := by
    calc
      ∑ j : ι, ‖channelPair H (u j)‖ ^ 2
          ≤ ∑ _j : ι, ‖channelPair H (u j₀)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hj₀_max j (Finset.mem_univ j)
      _ = (Fintype.card ι : ℝ) * ‖channelPair H (u j₀)‖ ^ 2 := by
            simp
  rw [parseval_channelPair_orthonormal u horth H] at hsum_le
  have hnorm_uj0 : vecNormSq (u j₀) = 1 := by
    have h1 := horth.1 j₀
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) h1
    dsimp only at hsq
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    simpa [vecNormSq_def] using hsq
  have huj0_ne : u j₀ ≠ 0 := by
    intro h0
    rw [h0, vecNormSq_def] at hnorm_uj0
    simp at hnorm_uj0
  refine ⟨u j₀, huW j₀, huj0_ne, ?_⟩
  rw [beamformingGain_def, hnorm_uj0, div_one, div_le_iff₀ hcard_pos]
  linarith

/-- Equation (15): diversity order $D$ achieved by average symbol error probability $P_e(\gamma)$
as average SNR $\gamma = E_x / N_0 \to \infty$:
$\lim_{\gamma \to \infty} \frac{\log P_e(\gamma)}{\log \gamma} = -D$. -/
def AchievesDiversityOrder (Pe : ℝ → ℝ) (D : ℝ) : Prop :=
  Tendsto (fun γ : ℝ ↦ Real.log (Pe γ) / Real.log γ) atTop (nhds (-D))

/-- i.i.d. Rayleigh fading channel $\mathbf{H} \sim \mathcal{CN}(0, I_{\iota})$: the real and
imaginary components of $\mathbf{H}$ across all antennas are mutually independent Gaussian
random variables with mean $0$ and variance $1/2$. -/
def IsIIDRayleighChannel {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : Ω → ι → ℂ) : Prop :=
  IsProbabilityMeasure P ∧
    let X : ι ⊕ ι → Ω → ℝ := fun p ω ↦
      Sum.elim (fun i ↦ (H ω i).re) (fun i ↦ (H ω i).im) p
    (∀ p, Measurable (X p)) ∧
    iIndepFun X P ∧
    ∀ p, P.map (X p) = gaussianReal 0 (1 / 2)

/-- Laplace transform of the square of a $\mathcal{N}(0, 1/2)$ random variable:
$\int e^{-s x^2} \, d\mathcal{N}(0, 1/2)(x) = (1 + s)^{-1/2}$ for all $s \ge 0$. -/
lemma gaussian_half_sq_mgf {s : ℝ} (hs : 0 ≤ s) :
    ∫ x : ℝ, Real.exp (-s * x ^ 2) ∂(gaussianReal 0 (1 / 2)) =
      (Real.sqrt (1 + s))⁻¹ := by
  have hv : ((1 / 2 : ℝ≥0)) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hintegrand : ∀ x : ℝ,
      gaussianPDFReal 0 (1 / 2) x • Real.exp (-s * x ^ 2) =
        (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 + s) * x ^ 2) := by
    intro x
    simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero, NNReal.coe_ofNat, NNReal.coe_div,
      NNReal.coe_one]
    have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    have hpi_half : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [h2, hpi_half, div_one, mul_assoc, ← Real.exp_add]
    have hexp : -x ^ 2 + -s * x ^ 2 = -(1 + s) * x ^ 2 := by ring
    rw [hexp]
  simp_rw [hintegrand]
  rw [integral_const_mul, integral_gaussian (1 + s), Real.sqrt_div Real.pi_nonneg]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi_ne]

private lemma integrable_exp_neg_mul_vecNormSq {ι : Type*} [Fintype ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → ι → ℂ} (hH : IsIIDRayleighChannel P H)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-t * vecNormSq (H ω))) P := by
  rcases hH with ⟨_, hmeas, _, _⟩
  let X : ι ⊕ ι → Ω → ℝ := fun p ω ↦
    Sum.elim (fun i ↦ (H ω i).re) (fun i ↦ (H ω i).im) p
  have hmeas_fn : Measurable (fun ω ↦ Real.exp (-t * vecNormSq (H ω))) := by
    refine Real.measurable_exp.comp (measurable_const.mul ?_)
    simp_rw [vecNormSq_def]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hcoord : ∀ ω, ‖H ω i‖ ^ 2 = (X (Sum.inl i) ω) ^ 2 + (X (Sum.inr i) ω) ^ 2 := by
      intro ω
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rfl
    simp_rw [hcoord]
    exact ((hmeas (Sum.inl i)).pow_const 2).add ((hmeas (Sum.inr i)).pow_const 2)
  refine Integrable.of_bound hmeas_fn.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (vecNormSq_nonneg _)

/-- Exact moment generating function of $\|\mathbf{H}\|_2^2$ under i.i.d. Rayleigh fading
$\mathbf{H} \sim \mathcal{CN}(0, I_{\iota})$:
$\mathbb{E}[e^{-s \|\mathbf{H}\|_2^2}] = ((1 + s)^{\mathrm{Fintype.card}\,\iota})^{-1}$
for every $s \ge 0$. -/
theorem rayleigh_normSq_mgf {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → ι → ℂ} (hH : IsIIDRayleighChannel P H)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * vecNormSq (H ω)) ∂P =
      (((1 + s) ^ Fintype.card ι)⁻¹) := by
  have hbound_int := integrable_exp_neg_mul_vecNormSq hH hs
  rcases hH with ⟨_, hmeas, hindep, hlaw⟩
  let X : ι ⊕ ι → Ω → ℝ := fun p ω ↦
    Sum.elim (fun i ↦ (H ω i).re) (fun i ↦ (H ω i).im) p
  let Y : ι ⊕ ι → Ω → ℝ≥0∞ := fun p ω ↦
    ENNReal.ofReal (Real.exp (-s * (X p ω) ^ 2))
  have hY_meas : ∀ p, Measurable (Y p) := fun p ↦
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul ((hmeas p).pow_const 2))))
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun p x ↦ ENNReal.ofReal (Real.exp (-s * x ^ 2)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2))))
  have hexp_eq : ∀ ω,
      ENNReal.ofReal (Real.exp (-s * vecNormSq (H ω))) = ∏ p : ι ⊕ ι, Y p ω := by
    intro ω
    have hsum : -s * vecNormSq (H ω) = ∑ p : ι ⊕ ι, (-s * (X p ω) ^ 2) := by
      rw [vecNormSq_def, Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnorm_sq : ‖H ω i‖ ^ 2 = (H ω i).re ^ 2 + (H ω i).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      simp only [X, Sum.elim_inl, Sum.elim_inr, hnorm_sq]
      ring
    rw [hsum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
  have hlint :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * vecNormSq (H ω))) ∂P =
        ∏ p : ι ⊕ ι, ∫⁻ ω, Y p ω ∂P := by
    simp_rw [hexp_eq]
    exact lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Y hY_indep hY_meas
  have hfactor : ∀ p : ι ⊕ ι,
      ∫⁻ ω, Y p ω ∂P = ENNReal.ofReal ((Real.sqrt (1 + s))⁻¹) := by
    intro p
    have hphi_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-s * x ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2)))
    have hmap : ∫⁻ ω, Y p ω ∂P =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-s * x ^ 2)) ∂(P.map (X p)) :=
      (lintegral_map hphi_meas (hmeas p)).symm
    rw [hmap, hlaw p]
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-s * x ^ 2)) (gaussianReal 0 (1 / 2)) := by
      refine Integrable.of_bound
        ((Real.measurable_exp.comp
          (measurable_const.mul (measurable_id.pow_const 2))).aestronglyMeasurable)
        1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      nlinarith [sq_nonneg x]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      gaussian_half_sq_mgf hs]
  simp_rw [hfactor] at hlint
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_sum, ← two_mul,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hlint
  have hpow : ((Real.sqrt (1 + s))⁻¹) ^ (2 * Fintype.card ι) =
      ((1 + s) ^ Fintype.card ι)⁻¹ := by
    rw [pow_mul, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + s), inv_pow]
  rw [hpow] at hlint
  rw [← ofReal_integral_eq_lintegral_ofReal hbound_int
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (inv_nonneg.mpr (pow_nonneg (by linarith) _))).mp hlint

/-- Auxiliary asymptotic limit: for any constants $c > 0$, $a > 0$, and $M \in \mathbb{N}$,
$\lim_{\gamma \to \infty} \frac{\log(c (1 + a \gamma)^{-M})}{\log \gamma} = -M$. -/
private lemma tendsto_log_const_mul_inv_pow {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (M : ℕ) :
    Tendsto (fun γ : ℝ ↦ Real.log (c * ((1 + a * γ) ^ M)⁻¹) / Real.log γ)
      atTop (nhds (-(M : ℝ))) := by
  have h_eq : ∀ᶠ γ : ℝ in atTop,
      Real.log (c * ((1 + a * γ) ^ M)⁻¹) / Real.log γ =
        Real.log c / Real.log γ - (M : ℝ) * (Real.log (1 + a * γ) / Real.log γ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
    have hpos : 0 < 1 + a * γ := by positivity
    rw [Real.log_mul hc.ne' (inv_ne_zero (pow_ne_zero M hpos.ne')),
      Real.log_inv, Real.log_pow]
    ring
  rw [tendsto_congr' h_eq]
  have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h1 : Tendsto (fun γ : ℝ ↦ Real.log c / Real.log γ) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hratio : Tendsto (fun γ : ℝ ↦ Real.log (1 + a * γ) / Real.log γ) atTop (nhds 1) := by
    have h_rewrite : ∀ᶠ γ : ℝ in atTop,
        Real.log (1 + a * γ) / Real.log γ =
          1 + Real.log (γ⁻¹ + a) / Real.log γ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
      have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
      have hlog_ne : Real.log γ ≠ 0 := (Real.log_pos hγ1).ne'
      have hfac : 1 + a * γ = γ * (γ⁻¹ + a) := by
        field_simp [hγ_pos.ne']
      have hpos2 : 0 < γ⁻¹ + a := by positivity
      rw [hfac, Real.log_mul hγ_pos.ne' hpos2.ne', add_div, div_self hlog_ne]
    rw [tendsto_congr' h_rewrite]
    have h_arg : Tendsto (fun γ : ℝ ↦ γ⁻¹ + a) atTop (nhds a) := by
      simpa using tendsto_inv_atTop_zero.add_const a
    have h_inner : Tendsto (fun γ : ℝ ↦ Real.log (γ⁻¹ + a)) atTop (nhds (Real.log a)) :=
      (Real.continuousAt_log ha.ne').tendsto.comp h_arg
    have h_quot : Tendsto (fun γ : ℝ ↦ Real.log (γ⁻¹ + a) / Real.log γ) atTop (nhds 0) :=
      h_inner.div_atTop hlog_atTop
    simpa using tendsto_const_nhds.add h_quot
  have hsub := h1.sub ((tendsto_const_nhds (x := (M : ℝ))).mul hratio)
  simpa using hsub

/-- Lo (1999) maximum achievable diversity order: over an $M_t \times 1$ i.i.d. Rayleigh
fading channel, no beamforming scheme whose per-realization gain is bounded by
$g(\mathbf{H}) \le \|\mathbf{H}\|_2^2$ can achieve diversity order exceeding $M_t$. -/
theorem diversityOrder_le_numAntennas {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → ι → ℂ} (hH : IsIIDRayleighChannel P H)
    {Pe : ℝ → ℝ} {PeCond : ℝ → ℝ → ℝ} {g : Ω → ℝ}
    {c_lo a_hi D : ℝ} (hc_lo : 0 < c_lo) (ha_hi : 0 < a_hi)
    (hPe_eq : ∀ γ > 0, Pe γ = ∫ ω, PeCond γ (g ω) ∂P)
    (hPe_int : ∀ γ > 0, Integrable (fun ω ↦ PeCond γ (g ω)) P)
    (hcond_lo : ∀ γ > 0, ∀ x ≥ 0, c_lo * Real.exp (-a_hi * γ * x) ≤ PeCond γ x)
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg_le : ∀ ω, g ω ≤ vecNormSq (H ω))
    (hdiv : AchievesDiversityOrder Pe D) :
    D ≤ (Fintype.card ι : ℝ) := by
  have h_le : ∀ᶠ γ : ℝ in atTop,
      Real.log (c_lo * (((1 + a_hi * γ) ^ Fintype.card ι)⁻¹)) / Real.log γ ≤
        Real.log (Pe γ) / Real.log γ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    have h_exp_int : Integrable (fun ω ↦ c_lo * Real.exp (-(a_hi * γ) * vecNormSq (H ω))) P :=
      (integrable_exp_neg_mul_vecNormSq hH (mul_nonneg ha_hi.le hγ_pos.le)).const_mul _
    have hPe_ge : c_lo * (((1 + a_hi * γ) ^ Fintype.card ι)⁻¹) ≤ Pe γ := by
      rw [hPe_eq γ hγ_pos, ← rayleigh_normSq_mgf hH (mul_nonneg ha_hi.le hγ_pos.le),
        ← integral_const_mul]
      refine integral_mono h_exp_int (hPe_int γ hγ_pos) fun ω ↦ ?_
      have h1 : c_lo * Real.exp (-(a_hi * γ) * vecNormSq (H ω)) ≤
          c_lo * Real.exp (-a_hi * γ * g ω) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_lo.le
        have hmul_le : a_hi * γ * g ω ≤ a_hi * γ * vecNormSq (H ω) :=
          mul_le_mul_of_nonneg_left (hg_le ω) (mul_nonneg ha_hi.le hγ_pos.le)
        linarith
      exact h1.trans (hcond_lo γ hγ_pos (g ω) (hg_nonneg ω))
    exact Real.log_le_log (by positivity) hPe_ge
  have hlim_lo := tendsto_log_const_mul_inv_pow hc_lo ha_hi (Fintype.card ι)
  have hneg_le : -(Fintype.card ι : ℝ) ≤ -D := le_of_tendsto_of_tendsto hlim_lo hdiv h_le
  linarith

/-- For any non-trivial PSK constellation size $N \ge 2$, the primitive symbol $e^{j 2\pi / N}$ is
not equal to $1$. -/
private lemma pskSymbol_one_ne_one {N : ℕ} (hN : 2 ≤ N) : pskSymbol N 1 ≠ 1 := by
  intro h1
  rw [pskSymbol_def, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul : (2 : ℂ) * Real.pi * Complex.I * (1 : ℂ) =
      (2 : ℂ) * Real.pi * Complex.I * ((k : ℂ) * (N : ℂ)) := by
    have hk' : (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (N : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := hk
    have hclear := congr_arg (fun z : ℂ ↦ z * (N : ℂ)) hk'
    rw [div_mul_cancel₀ _ hN_ne] at hclear
    push_cast at hclear ⊢
    linear_combination hclear
  have hkn_c : (1 : ℂ) = (k : ℂ) * (N : ℂ) := mul_left_cancel₀ h2pi_ne hmul
  have hkn : (1 : ℤ) = k * (N : ℤ) := by exact_mod_cast hkn_c
  have habs : 1 = k.natAbs * N := by
    have := congr_arg Int.natAbs hkn
    simpa [Int.natAbs_mul] using this
  have hle : N ≤ 1 := Nat.le_of_dvd one_pos ⟨k.natAbs, by linarith⟩
  omega

/-- Advancing a `Fin N` phase index by `1` modulo `N` multiplies `pskSymbol N` by
`pskSymbol N 1`. -/
private lemma pskSymbol_fin_add_one {N : ℕ} [NeZero N] (a : Fin N) :
    pskSymbol N ((⟨(a.1 + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ : Fin N) : ℕ) =
      pskSymbol N 1 * pskSymbol N (a : ℕ) := by
  have hlt_or_eq : a.1 + 1 < N ∨ a.1 + 1 = N := Nat.lt_or_eq_of_le (Nat.succ_le_of_lt a.2)
  rcases hlt_or_eq with hlt | heq
  · have hmod : (a.1 + 1) % N = a.1 + 1 := Nat.mod_eq_of_lt hlt
    change pskSymbol N (((a.1 + 1) % N : ℕ) : ℤ) = _
    rw [hmod]
    have hcast : ((a.1 + 1 : ℕ) : ℤ) = 1 + (a.1 : ℤ) := by omega
    rw [hcast, pskSymbol_add]
  · have hmod : (a.1 + 1) % N = 0 := by rw [heq, Nat.mod_self]
    change pskSymbol N (((a.1 + 1) % N : ℕ) : ℤ) = _
    rw [hmod, Nat.cast_zero, ← pskSymbol_add]
    have hcast : (1 : ℤ) + (a.1 : ℤ) = 0 + (N : ℤ) := by omega
    rw [hcast, pskSymbol_periodic]

/-- Finite index set of phase-normalized $N$-PSK grid vectors
$g : \mathrm{Fin}\,M \to \mathrm{Fin}\,N$ with $g(0) = 0$. -/
def normalizedPSKGrids (M N : ℕ) [NeZero M] [NeZero N] : Finset (Fin M → Fin N) :=
  Finset.filter (fun g : Fin M → Fin N ↦ g 0 = 0) Finset.univ

lemma normalizedPSKGrids_nonempty (M N : ℕ) [NeZero M] [NeZero N] :
    (normalizedPSKGrids M N).Nonempty :=
  ⟨fun _ ↦ 0, by simp [normalizedPSKGrids]⟩

/-- Phase-orthogonality identity over `normalizedPSKGrids M N`: whenever $M = 1$ or $N \ge 2$,
the cross-correlation sum $\sum_{g : g(0)=0} \omega^{g(i_1)} \overline{\omega^{g(i_2)}}$ equals
$|W_X| \cdot \delta_{i_1, i_2}$. -/
theorem sum_psk_phase_mul_conj {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M = 1 ∨ 2 ≤ N) (i₁ i₂ : Fin M) :
    ∑ g ∈ normalizedPSKGrids M N,
        pskSymbol N (g i₁ : ℕ) * star (pskSymbol N (g i₂ : ℕ)) =
      if i₁ = i₂ then ((normalizedPSKGrids M N).card : ℂ) else 0 := by
  by_cases h12 : i₁ = i₂
  · subst h12
    simp only [↓reduceIte]
    have hterm : ∀ g ∈ normalizedPSKGrids M N,
        pskSymbol N (g i₁ : ℕ) * star (pskSymbol N (g i₁ : ℕ)) = 1 := by
      intro g _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pskSymbol]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  · simp only [h12, ↓reduceIte]
    have hN : 2 ≤ N := by
      rcases hMN with hM1 | hN2
      · exfalso
        apply h12
        ext
        omega
      · exact hN2
    have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    let stepUp : Fin N → Fin N := fun a ↦ ⟨(a.1 + 1) % N, Nat.mod_lt _ hN_pos⟩
    let stepDn : Fin N → Fin N := fun a ↦ ⟨(a.1 + (N - 1)) % N, Nat.mod_lt _ hN_pos⟩
    have hup_dn : ∀ a : Fin N, stepUp (stepDn a) = a := by
      intro a
      ext
      simp only [stepUp, stepDn, Nat.mod_add_mod]
      have hsum : a.1 + (N - 1) + 1 = a.1 + N := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    have hdn_up : ∀ a : Fin N, stepDn (stepUp a) = a := by
      intro a
      ext
      simp only [stepUp, stepDn, Nat.mod_add_mod]
      have hsum : a.1 + 1 + (N - 1) = a.1 + N := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    have hshift_zero : ∀ (m₀ : Fin M), m₀ ≠ 0 →
        ∀ (c : ℂ), c ≠ 1 →
        (∀ g ∈ normalizedPSKGrids M N,
          pskSymbol N ((Function.update g m₀ (stepUp (g m₀))) i₁ : ℕ) *
            star (pskSymbol N ((Function.update g m₀ (stepUp (g m₀))) i₂ : ℕ)) =
          c * (pskSymbol N (g i₁ : ℕ) * star (pskSymbol N (g i₂ : ℕ)))) →
        ∑ g ∈ normalizedPSKGrids M N,
          pskSymbol N (g i₁ : ℕ) * star (pskSymbol N (g i₂ : ℕ)) = 0 := by
      intro m₀ hm₀ c hc hmul
      set S : ℂ := ∑ g ∈ normalizedPSKGrids M N,
        pskSymbol N (g i₁ : ℕ) * star (pskSymbol N (g i₂ : ℕ))
      have hS_eq : S = c * S := by
        calc
          S = ∑ g ∈ normalizedPSKGrids M N,
                pskSymbol N ((Function.update g m₀ (stepUp (g m₀))) i₁ : ℕ) *
                  star (pskSymbol N ((Function.update g m₀ (stepUp (g m₀))) i₂ : ℕ)) := by
                refine (Finset.sum_bij (fun g _ ↦ Function.update g m₀ (stepUp (g m₀)))
                  ?_ ?_ ?_ ?_).symm
                · intro g hg
                  simp only [normalizedPSKGrids, Finset.mem_filter, Finset.mem_univ, true_and]
                    at hg ⊢
                  rw [Function.update_of_ne hm₀.symm, hg]
                · intro g₁ _ g₂ _ heq
                  funext m
                  by_cases hm : m = m₀
                  · subst hm
                    have hval := congr_fun heq m
                    simp only [Function.update_self] at hval
                    have := congr_arg stepDn hval
                    simpa only [hdn_up] using this
                  · have hval := congr_fun heq m
                    simpa only [Function.update_of_ne hm] using hval
                · intro g hg
                  refine ⟨Function.update g m₀ (stepDn (g m₀)), ?_, ?_⟩
                  · simp only [normalizedPSKGrids, Finset.mem_filter, Finset.mem_univ, true_and]
                      at hg ⊢
                    rw [Function.update_of_ne hm₀.symm, hg]
                  · funext m
                    by_cases hm : m = m₀
                    · subst hm
                      simp only [Function.update_self, hup_dn]
                    · simp only [Function.update_of_ne hm]
                · intro _ _; rfl
          _ = ∑ g ∈ normalizedPSKGrids M N,
                c * (pskSymbol N (g i₁ : ℕ) * star (pskSymbol N (g i₂ : ℕ))) :=
                Finset.sum_congr rfl hmul
          _ = c * S := by rw [← Finset.mul_sum]
      have hfactor : (c - 1) * S = 0 := by linear_combination -hS_eq
      exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hc)
    by_cases hi1 : i₁ ≠ 0
    · refine hshift_zero i₁ hi1 (pskSymbol N 1) (pskSymbol_one_ne_one hN) fun g _ ↦ ?_
      rw [Function.update_self, Function.update_of_ne (Ne.symm h12),
        pskSymbol_fin_add_one (g i₁)]
      ring
    · push Not at hi1
      have hi2 : i₂ ≠ 0 := by
        intro h0
        exact h12 (hi1.trans h0.symm)
      have hstar_ne : star (pskSymbol N 1) ≠ 1 := by
        intro h1
        apply pskSymbol_one_ne_one hN
        simpa using congr_arg star h1
      refine hshift_zero i₂ hi2 (star (pskSymbol N 1)) hstar_ne fun g _ ↦ ?_
      rw [Function.update_of_ne h12, Function.update_self,
        pskSymbol_fin_add_one (g i₂), star_mul]
      ring

/-- Tight-frame identity for the Kronecker Product Codebook $W_K = W_V \otimes W_H$:
whenever $(M_{tV} = 1 \lor N_V \ge 2)$ and $(M_{tH} = 1 \lor N_H \ge 2)$, the sum of squared
projections $|\mathbf{H}\mathbf{w}|^2$ over all normalized KPC codewords equals
$\frac{|W_K|}{M_{tV} M_{tH}} \|\mathbf{H}\|_2^2$. -/
theorem kpc_tight_frame_sum {M_tV M_tH N_V N_H : ℕ}
    [NeZero M_tV] [NeZero M_tH] [NeZero N_V] [NeZero N_H]
    (hV : M_tV = 1 ∨ 2 ≤ N_V) (hH : M_tH = 1 ∨ 2 ≤ N_H)
    (H : Fin M_tV × Fin M_tH → ℂ) :
    ∑ g_V ∈ normalizedPSKGrids M_tV N_V, ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
        ‖channelPair H (vecKron (pskCodeword M_tV N_V g_V) (pskCodeword M_tH N_H g_H))‖ ^ 2 =
      (((normalizedPSKGrids M_tV N_V).card * (normalizedPSKGrids M_tH N_H).card : ℕ) : ℝ) /
        ((M_tV * M_tH : ℕ) : ℝ) * vecNormSq H := by
  have hMV_pos : (0 : ℝ) < M_tV := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M_tV))
  have hMH_pos : (0 : ℝ) < M_tH := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M_tH))
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hscale_sq :
      ((1 / Real.sqrt M_tV : ℝ) : ℂ) * ((1 / Real.sqrt M_tH : ℝ) : ℂ) *
        (star ((1 / Real.sqrt M_tV : ℝ) : ℂ) * star ((1 / Real.sqrt M_tH : ℝ) : ℂ)) =
      (((M_tV * M_tH : ℕ) : ℂ))⁻¹ := by
    have hVsq : (1 / Real.sqrt M_tV) * (1 / Real.sqrt M_tV) = (M_tV : ℝ)⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hMV_pos.le, one_div]
    have hHsq : (1 / Real.sqrt M_tH) * (1 / Real.sqrt M_tH) = (M_tH : ℝ)⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hMH_pos.le, one_div]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [show ((1 / Real.sqrt M_tV : ℝ) : ℂ) * ((1 / Real.sqrt M_tH : ℝ) : ℂ) *
        (((1 / Real.sqrt M_tV : ℝ) : ℂ) * ((1 / Real.sqrt M_tH : ℝ) : ℂ)) =
        (((1 / Real.sqrt M_tV) * (1 / Real.sqrt M_tV) : ℝ) : ℂ) *
          (((1 / Real.sqrt M_tH) * (1 / Real.sqrt M_tH) : ℝ) : ℂ) by push_cast; ring]
    rw [hVsq, hHsq]
    push_cast
    rw [mul_inv]
  have hcomplex :
      ((∑ g_V ∈ normalizedPSKGrids M_tV N_V, ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
          ‖channelPair H (vecKron (pskCodeword M_tV N_V g_V)
            (pskCodeword M_tH N_H g_H))‖ ^ 2 : ℝ) : ℂ) =
      (((((normalizedPSKGrids M_tV N_V).card * (normalizedPSKGrids M_tH N_H).card : ℕ) : ℝ) /
        ((M_tV * M_tH : ℕ) : ℝ) * vecNormSq H : ℝ) : ℂ) := by
    have hterm_expand : ∀ (g_V : Fin M_tV → Fin N_V) (g_H : Fin M_tH → Fin N_H),
        ((‖channelPair H (vecKron (pskCodeword M_tV N_V g_V)
            (pskCodeword M_tH N_H g_H))‖ ^ 2 : ℝ) : ℂ) =
        (((M_tV * M_tH : ℕ) : ℂ))⁻¹ *
          ∑ p₁ : Fin M_tV × Fin M_tH, ∑ p₂ : Fin M_tV × Fin M_tH,
            (H p₁ * star (H p₂)) *
              (pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
              (pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))) := by
      intro g_V g_H
      rw [hnorm_sq, channelPair_def, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨n₁, m₁⟩ _ ↦ Finset.sum_congr rfl fun ⟨n₂, m₂⟩ _ ↦ ?_
      simp only [vecKron_apply, pskCodeword_apply, star_mul]
      calc
        H (n₁, m₁) * (((1 / Real.sqrt M_tH : ℝ) : ℂ) * pskSymbol N_H (g_H m₁ : ℕ) *
              (((1 / Real.sqrt M_tV : ℝ) : ℂ) * pskSymbol N_V (g_V n₁ : ℕ))) *
            (star (pskSymbol N_V (g_V n₂ : ℕ)) * star ((1 / Real.sqrt M_tV : ℝ) : ℂ) *
              (star (pskSymbol N_H (g_H m₂ : ℕ)) * star ((1 / Real.sqrt M_tH : ℝ) : ℂ)) *
              star (H (n₂, m₂)))
            = (((1 / Real.sqrt M_tV : ℝ) : ℂ) * ((1 / Real.sqrt M_tH : ℝ) : ℂ) *
                (star ((1 / Real.sqrt M_tV : ℝ) : ℂ) * star ((1 / Real.sqrt M_tH : ℝ) : ℂ))) *
              ((H (n₁, m₁) * star (H (n₂, m₂))) *
                (pskSymbol N_V (g_V n₁ : ℕ) * star (pskSymbol N_V (g_V n₂ : ℕ))) *
                (pskSymbol N_H (g_H m₁ : ℕ) * star (pskSymbol N_H (g_H m₂ : ℕ)))) := by ring
        _ = (((M_tV * M_tH : ℕ) : ℂ))⁻¹ *
              ((H (n₁, m₁) * star (H (n₂, m₂))) *
                (pskSymbol N_V (g_V n₁ : ℕ) * star (pskSymbol N_V (g_V n₂ : ℕ))) *
                (pskSymbol N_H (g_H m₁ : ℕ) * star (pskSymbol N_H (g_H m₂ : ℕ)))) := by
              rw [hscale_sq]
    simp only [Complex.ofReal_sum]
    simp_rw [hterm_expand, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner :
        ∑ p₁ : Fin M_tV × Fin M_tH,
          ∑ g_V ∈ normalizedPSKGrids M_tV N_V,
            ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
              ∑ p₂ : Fin M_tV × Fin M_tH,
                (H p₁ * star (H p₂)) *
                  (pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
                  (pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))) =
        (((normalizedPSKGrids M_tV N_V).card * (normalizedPSKGrids M_tH N_H).card : ℕ) : ℂ) *
          (vecNormSq H : ℂ) := by
      have hswap_outer :
          ∀ p₁ : Fin M_tV × Fin M_tH,
            ∑ g_V ∈ normalizedPSKGrids M_tV N_V,
              ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
                ∑ p₂ : Fin M_tV × Fin M_tH,
                  (H p₁ * star (H p₂)) *
                    (pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
                    (pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))) =
            (((normalizedPSKGrids M_tV N_V).card * (normalizedPSKGrids M_tH N_H).card : ℕ) : ℂ) *
              (H p₁ * star (H p₁)) := by
        intro p₁
        have hstep1 :
            ∑ g_V ∈ normalizedPSKGrids M_tV N_V,
              ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
                ∑ p₂ : Fin M_tV × Fin M_tH,
                  (H p₁ * star (H p₂)) *
                    (pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
                    (pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))) =
            ∑ p₂ : Fin M_tV × Fin M_tH,
              (H p₁ * star (H p₂)) *
                (∑ g_V ∈ normalizedPSKGrids M_tV N_V,
                  pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
                (∑ g_H ∈ normalizedPSKGrids M_tH N_H,
                  pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))) := by
          trans (∑ g_V ∈ normalizedPSKGrids M_tV N_V,
              ∑ p₂ : Fin M_tV × Fin M_tH,
                ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
                  (H p₁ * star (H p₂)) *
                    (pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
                    (pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))))
          · refine Finset.sum_congr rfl fun g_V _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hstep1]
        have hdiag : ∀ p₂ : Fin M_tV × Fin M_tH,
            (H p₁ * star (H p₂)) *
              (∑ g_V ∈ normalizedPSKGrids M_tV N_V,
                pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
              (∑ g_H ∈ normalizedPSKGrids M_tH N_H,
                pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))) =
            if p₂ = p₁ then
              (((normalizedPSKGrids M_tV N_V).card * (normalizedPSKGrids M_tH N_H).card : ℕ) : ℂ) *
                (H p₁ * star (H p₁))
            else 0 := by
          intro p₂
          rw [sum_psk_phase_mul_conj hV p₁.1 p₂.1, sum_psk_phase_mul_conj hH p₁.2 p₂.2]
          by_cases hp : p₂ = p₁
          · subst hp
            simp only [↓reduceIte, Nat.cast_mul]
            ring
          · simp only [hp, ↓reduceIte]
            by_cases h1 : p₁.1 = p₂.1
            · have h2 : p₁.2 ≠ p₂.2 := fun h2 ↦ hp (Prod.ext h1.symm h2.symm)
              simp [h1, h2]
            · simp [h1]
        simp_rw [hdiag]
        simp
      simp_rw [hswap_outer, ← Finset.mul_sum, vecNormSq_def, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun p₁ _ ↦ (hnorm_sq (H p₁)).symm
    have hrearrange :
        ∑ g_V ∈ normalizedPSKGrids M_tV N_V,
          ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
            ∑ p₁ : Fin M_tV × Fin M_tH,
              ∑ p₂ : Fin M_tV × Fin M_tH,
                (H p₁ * star (H p₂)) *
                  (pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
                  (pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))) =
        ∑ p₁ : Fin M_tV × Fin M_tH,
          ∑ g_V ∈ normalizedPSKGrids M_tV N_V,
            ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
              ∑ p₂ : Fin M_tV × Fin M_tH,
                (H p₁ * star (H p₂)) *
                  (pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
                  (pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))) := by
      trans (∑ g_V ∈ normalizedPSKGrids M_tV N_V,
          ∑ p₁ : Fin M_tV × Fin M_tH,
            ∑ g_H ∈ normalizedPSKGrids M_tH N_H,
              ∑ p₂ : Fin M_tV × Fin M_tH,
                (H p₁ * star (H p₂)) *
                  (pskSymbol N_V (g_V p₁.1 : ℕ) * star (pskSymbol N_V (g_V p₂.1 : ℕ))) *
                  (pskSymbol N_H (g_H p₁.2 : ℕ) * star (pskSymbol N_H (g_H p₂.2 : ℕ))))
      · refine Finset.sum_congr rfl fun g_V _ ↦ Finset.sum_comm
      exact Finset.sum_comm
    rw [Finset.sum_comm]
    rw [hrearrange, hinner]
    push_cast
    ring
  exact Complex.ofReal_injective hcomplex

/-- Uniform gain lower bound for the Kronecker Product Codebook $W_K = W_V \otimes W_H$:
whenever $(M_{tV} = 1 \lor N_V \ge 2)$ and $(M_{tH} = 1 \lor N_H \ge 2)$, for every channel
$\mathbf{H}$ there exists $\mathbf{w} \in W_K$ with $\mathbf{w} \ne 0$ and
$\mathrm{beamformingGain}(\mathbf{H}, \mathbf{w}) \ge \|\mathbf{H}\|_2^2 / (M_{tV} M_{tH})$. -/
theorem exists_kpc_gain_ge_div {M_tV M_tH N_V N_H : ℕ}
    [NeZero M_tV] [NeZero M_tH] [NeZero N_V] [NeZero N_H]
    (hV : M_tV = 1 ∨ 2 ≤ N_V) (hH : M_tH = 1 ∨ 2 ≤ N_H)
    (H : Fin M_tV × Fin M_tH → ℂ) :
    ∃ w ∈ kpcCodebook M_tV M_tH N_V N_H,
      w ≠ 0 ∧ vecNormSq H / ((M_tV * M_tH : ℕ) : ℝ) ≤ beamformingGain H w := by
  let S := normalizedPSKGrids M_tV N_V ×ˢ normalizedPSKGrids M_tH N_H
  have hS_ne : S.Nonempty :=
    (normalizedPSKGrids_nonempty M_tV N_V).product (normalizedPSKGrids_nonempty M_tH N_H)
  let mkW : (Fin M_tV → Fin N_V) × (Fin M_tH → Fin N_H) → (Fin M_tV × Fin M_tH → ℂ) :=
    fun p ↦ vecKron (pskCodeword M_tV N_V p.1) (pskCodeword M_tH N_H p.2)
  obtain ⟨p₀, hp₀, hp₀_max⟩ := Finset.exists_max_image S (fun p ↦ ‖channelPair H (mkW p)‖ ^ 2) hS_ne
  have hp₀_mem : mkW p₀ ∈ kpcCodebook M_tV M_tH N_V N_H := by
    have hmem := Finset.mem_product.mp hp₀
    have hgV : p₀.1 0 = 0 := (Finset.mem_filter.mp hmem.1).2
    have hgH : p₀.2 0 = 0 := (Finset.mem_filter.mp hmem.2).2
    exact ⟨_, ⟨p₀.1, hgV, rfl⟩, _, ⟨p₀.2, hgH, rfl⟩, rfl⟩
  have hnorm_one : vecNormSq (mkW p₀) = 1 := vecNormSq_eq_one_of_mem_kpcCodebook hp₀_mem
  have hp₀_nz : mkW p₀ ≠ 0 := by
    intro h0
    rw [h0, (vecNormSq_eq_zero_iff (0 : Fin M_tV × Fin M_tH → ℂ)).mpr rfl] at hnorm_one
    norm_num at hnorm_one
  have hsum_le :
      ∑ p ∈ S, ‖channelPair H (mkW p)‖ ^ 2 ≤ (S.card : ℝ) * ‖channelPair H (mkW p₀)‖ ^ 2 := by
    calc
      ∑ p ∈ S, ‖channelPair H (mkW p)‖ ^ 2
          ≤ ∑ _p ∈ S, ‖channelPair H (mkW p₀)‖ ^ 2 := Finset.sum_le_sum fun p hp ↦ hp₀_max p hp
      _ = (S.card : ℝ) * ‖channelPair H (mkW p₀)‖ ^ 2 := by simp
  have hsum_eq :
      ∑ p ∈ S, ‖channelPair H (mkW p)‖ ^ 2 =
        (S.card : ℝ) / ((M_tV * M_tH : ℕ) : ℝ) * vecNormSq H := by
    rw [Finset.sum_product, kpc_tight_frame_sum hV hH H, Finset.card_product]
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hgain_le : vecNormSq H / ((M_tV * M_tH : ℕ) : ℝ) ≤ ‖channelPair H (mkW p₀)‖ ^ 2 := by
    rw [hsum_eq] at hsum_le
    have hmul : (S.card : ℝ) * (vecNormSq H / ((M_tV * M_tH : ℕ) : ℝ)) ≤
        (S.card : ℝ) * ‖channelPair H (mkW p₀)‖ ^ 2 := by
      linarith [show (S.card : ℝ) / ((M_tV * M_tH : ℕ) : ℝ) * vecNormSq H =
        (S.card : ℝ) * (vecNormSq H / ((M_tV * M_tH : ℕ) : ℝ)) by ring]
    exact le_of_mul_le_mul_left hmul hcard_pos
  refine ⟨mkW p₀, hp₀_mem, hp₀_nz, ?_⟩
  rw [beamformingGain_def, hnorm_one, div_one]
  exact hgain_le

/-- Full diversity order from a uniform linear gain lower bound: over an i.i.d. Rayleigh fading
channel $\mathbf{H} \sim \mathcal{CN}(0, I_{\iota})$, any beamforming scheme whose gain satisfies
$c \|\mathbf{H}\|_2^2 \le g(\mathbf{H}) \le \|\mathbf{H}\|_2^2$ for a fixed constant $c > 0$
achieves full diversity order $D = \mathrm{Fintype.card}\,\iota$. -/
theorem achievesDiversityOrder_of_gain_lower_bound {ι : Type*} [Fintype ι]
    [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → ι → ℂ} (hH : IsIIDRayleighChannel P H)
    {Pe : ℝ → ℝ} {PeCond : ℝ → ℝ → ℝ} {g : Ω → ℝ}
    {c c_lo c_hi a_lo a_hi : ℝ}
    (hc : 0 < c) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (ha_lo : 0 < a_lo) (ha_hi : 0 < a_hi)
    (hPe_eq : ∀ γ > 0, Pe γ = ∫ ω, PeCond γ (g ω) ∂P)
    (hPe_int : ∀ γ > 0, Integrable (fun ω ↦ PeCond γ (g ω)) P)
    (hcond_bounds : ∀ γ > 0, ∀ x ≥ 0,
      c_lo * Real.exp (-a_hi * γ * x) ≤ PeCond γ x ∧
      PeCond γ x ≤ c_hi * Real.exp (-a_lo * γ * x))
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg_le : ∀ ω, g ω ≤ vecNormSq (H ω))
    (hg_ge : ∀ ω, c * vecNormSq (H ω) ≤ g ω) :
    AchievesDiversityOrder Pe (Fintype.card ι : ℝ) := by
  have hPe_ge_fn : ∀ γ > 0, c_lo * (((1 + a_hi * γ) ^ Fintype.card ι)⁻¹) ≤ Pe γ := by
    intro γ hγ_pos
    have h_exp_int : Integrable (fun ω ↦ c_lo * Real.exp (-(a_hi * γ) * vecNormSq (H ω))) P :=
      (integrable_exp_neg_mul_vecNormSq hH (mul_nonneg ha_hi.le hγ_pos.le)).const_mul _
    rw [hPe_eq γ hγ_pos, ← rayleigh_normSq_mgf hH (mul_nonneg ha_hi.le hγ_pos.le),
      ← integral_const_mul]
    refine integral_mono h_exp_int (hPe_int γ hγ_pos) fun ω ↦ ?_
    have h1 : c_lo * Real.exp (-(a_hi * γ) * vecNormSq (H ω)) ≤
        c_lo * Real.exp (-a_hi * γ * g ω) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_lo.le
      have hmul_le : a_hi * γ * g ω ≤ a_hi * γ * vecNormSq (H ω) :=
        mul_le_mul_of_nonneg_left (hg_le ω) (mul_nonneg ha_hi.le hγ_pos.le)
      linarith
    exact h1.trans (hcond_bounds γ hγ_pos (g ω) (hg_nonneg ω)).1
  have h_squeeze_lo : ∀ᶠ γ : ℝ in atTop,
      Real.log (c_lo * (((1 + a_hi * γ) ^ Fintype.card ι)⁻¹)) / Real.log γ ≤
        Real.log (Pe γ) / Real.log γ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos hγ1).le
    exact Real.log_le_log (by positivity) (hPe_ge_fn γ hγ_pos)
  have h_squeeze_hi : ∀ᶠ γ : ℝ in atTop,
      Real.log (Pe γ) / Real.log γ ≤
        Real.log (c_hi * (((1 + (a_lo * c) * γ) ^ Fintype.card ι)⁻¹)) / Real.log γ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ1
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos hγ1).le
    have h_exp_int :
        Integrable (fun ω ↦ c_hi * Real.exp (-((a_lo * c) * γ) * vecNormSq (H ω))) P :=
      (integrable_exp_neg_mul_vecNormSq hH
        (mul_nonneg (mul_nonneg ha_lo.le hc.le) hγ_pos.le)).const_mul _
    have hPe_pos : 0 < Pe γ :=
      lt_of_lt_of_le (by positivity) (hPe_ge_fn γ hγ_pos)
    have hPe_le : Pe γ ≤ c_hi * (((1 + (a_lo * c) * γ) ^ Fintype.card ι)⁻¹) := by
      rw [hPe_eq γ hγ_pos,
        ← rayleigh_normSq_mgf hH (mul_nonneg (mul_nonneg ha_lo.le hc.le) hγ_pos.le),
        ← integral_const_mul]
      refine integral_mono (hPe_int γ hγ_pos) h_exp_int fun ω ↦ ?_
      have h1 : PeCond γ (g ω) ≤ c_hi * Real.exp (-a_lo * γ * g ω) :=
        (hcond_bounds γ hγ_pos (g ω) (hg_nonneg ω)).2
      have h2 : c_hi * Real.exp (-a_lo * γ * g ω) ≤
          c_hi * Real.exp (-((a_lo * c) * γ) * vecNormSq (H ω)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_hi.le
        have hmul_le : (a_lo * c) * γ * vecNormSq (H ω) ≤ a_lo * γ * g ω := by
          have : (a_lo * c) * γ * vecNormSq (H ω) = a_lo * γ * (c * vecNormSq (H ω)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (hg_ge ω) (mul_nonneg ha_lo.le hγ_pos.le)
        linarith
      exact h1.trans h2
    exact Real.log_le_log hPe_pos hPe_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_log_const_mul_inv_pow hc_lo ha_hi (Fintype.card ι))
    (tendsto_log_const_mul_inv_pow hc_hi (mul_pos ha_lo hc) (Fintype.card ι))
    h_squeeze_lo h_squeeze_hi

/-- Love & Heath (2003) Lemma 1 (proved unconditionally): if a MISO beamforming feasible set
$W \subseteq \mathbb{C}^{\iota}$ contains $\mathrm{Fintype.card}\,\iota$ orthonormal vectors
and the selection rule achieves at least the gain of those vectors, then over an i.i.d.
Rayleigh fading channel $\mathbf{H} \sim \mathcal{CN}(0, I_{\iota})$ the system achieves full
diversity order $D = \mathrm{Fintype.card}\,\iota$. -/
theorem achievesDiversityOrder_of_orthogonal_subset {ι : Type*} [Fintype ι]
    [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → ι → ℂ} (hH : IsIIDRayleighChannel P H)
    (W : Set (ι → ℂ))
    (u : ι → (ι → ℂ))
    (huW : ∀ j, u j ∈ W)
    (horth : Orthonormal ℂ (fun j ↦ WithLp.toLp 2 (u j)))
    {Pe : ℝ → ℝ} {PeCond : ℝ → ℝ → ℝ} {g : Ω → ℝ}
    {c_lo c_hi a_lo a_hi : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (ha_lo : 0 < a_lo) (ha_hi : 0 < a_hi)
    (hPe_eq : ∀ γ > 0, Pe γ = ∫ ω, PeCond γ (g ω) ∂P)
    (hPe_int : ∀ γ > 0, Integrable (fun ω ↦ PeCond γ (g ω)) P)
    (hcond_bounds : ∀ γ > 0, ∀ x ≥ 0,
      c_lo * Real.exp (-a_hi * γ * x) ≤ PeCond γ x ∧
      PeCond γ x ≤ c_hi * Real.exp (-a_lo * γ * x))
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg_le : ∀ ω, g ω ≤ vecNormSq (H ω))
    (hg_ach : ∀ ω, ∀ w ∈ W, w ≠ 0 → beamformingGain (H ω) w ≤ g ω) :
    AchievesDiversityOrder Pe (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine achievesDiversityOrder_of_gain_lower_bound hH (inv_pos.mpr hcard_pos)
    hc_lo hc_hi ha_lo ha_hi hPe_eq hPe_int hcond_bounds hg_nonneg hg_le fun ω ↦ ?_
  obtain ⟨w, hwW, hw_ne, hgain_w⟩ := exists_orth_gain_ge_div W u huW horth (H ω)
  rw [inv_mul_eq_div]
  exact hgain_w.trans (hg_ach ω w hwW hw_ne)

/-- Corollary 1 (`globecom.tex`, Section V): a MISO limited-feedback wireless system employing
the Kronecker Product Codebook $W_K = W_V \otimes W_H$ achieves the full diversity order
$D = M_t = M_{tV} M_{tH}$ whenever $(M_{tV} = 1 \lor N_V \ge 2)$ and
$(M_{tH} = 1 \lor N_H \ge 2)$. -/
theorem kpc_achieves_full_diversity_order (P : UPAParams)
    (N_V N_H : ℕ) [NeZero N_V] [NeZero N_H]
    (hV : P.M_tV = 1 ∨ 2 ≤ N_V) (hH_const : P.M_tH = 1 ∨ 2 ≤ N_H)
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → Fin P.M_tV × Fin P.M_tH → ℂ}
    (hRayleigh : IsIIDRayleighChannel μ H)
    {Pe : ℝ → ℝ} {PeCond : ℝ → ℝ → ℝ} {g : Ω → ℝ}
    {c_lo c_hi a_lo a_hi : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (ha_lo : 0 < a_lo) (ha_hi : 0 < a_hi)
    (hPe_eq : ∀ γ > 0, Pe γ = ∫ ω, PeCond γ (g ω) ∂μ)
    (hPe_int : ∀ γ > 0, Integrable (fun ω ↦ PeCond γ (g ω)) μ)
    (hcond_bounds : ∀ γ > 0, ∀ x ≥ 0,
      c_lo * Real.exp (-a_hi * γ * x) ≤ PeCond γ x ∧
      PeCond γ x ≤ c_hi * Real.exp (-a_lo * γ * x))
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg_le : ∀ ω, g ω ≤ vecNormSq (H ω))
    (hg_ach :
      have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
      have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
      ∀ ω, ∀ w ∈ kpcCodebook P.M_tV P.M_tH N_V N_H, w ≠ 0 → beamformingGain (H ω) w ≤ g ω) :
    AchievesDiversityOrder Pe (P.numAntennas : ℝ) := by
  have : NeZero P.M_tV := ⟨P.hM_tV.ne'⟩
  have : NeZero P.M_tH := ⟨P.hM_tH.ne'⟩
  have hcard : (Fintype.card (Fin P.M_tV × Fin P.M_tH) : ℝ) = (P.numAntennas : ℝ) := by
    rw [UPAParams.numAntennas_def]
    simp [mul_comm]
  have hpos : (0 : ℝ) < ((P.M_tV * P.M_tH : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos P.hM_tV P.hM_tH)
  rw [← hcard]
  refine achievesDiversityOrder_of_gain_lower_bound hRayleigh (inv_pos.mpr hpos)
    hc_lo hc_hi ha_lo ha_hi hPe_eq hPe_int hcond_bounds hg_nonneg hg_le fun ω ↦ ?_
  obtain ⟨w, hwW, hw_ne, hgain_w⟩ := exists_kpc_gain_ge_div hV hH_const (H ω)
  rw [inv_mul_eq_div]
  exact hgain_w.trans (hg_ach ω w hwW hw_ne)

end Papers.arxiv_1605_00724
