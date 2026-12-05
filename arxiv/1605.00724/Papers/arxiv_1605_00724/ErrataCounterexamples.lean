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

public import Papers.arxiv_1605_00724.DiversityOrder

/-!
# Formalization Counterexamples for `arXiv:1605.00724v1`

Provides machine-checked witnesses on the actual package carriers for the statement and proof-step
clarifications documented in `README.md` (`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_1605_00724.erratum_section3_normalization_counterexample`: Demonstrates that
  using $1/M_{tV}$ and $1/M_{tH}$ instead of $1/\sqrt{M_{tV}}$ and $1/\sqrt{M_{tH}}$ in
  Section III (`globecom.tex`, line 178) violates the Equal Gain Transmission unit-norm
  constraint $\|\mathbf{w}\|_2^2 = 1$ (giving $\|\mathbf{w}\|_2^2 = 1/4$ at
  $M_{tV} = M_{tH} = 2$).
* `Papers.arxiv_1605_00724.erratum_eq9_transpose_reverses_ranking`: Demonstrates that omitting
  conjugation in Eq. (9) ($\mathbf{H}^T$ instead of $\mathbf{H}^H$) strictly reverses the
  codeword ranking on $\mathbf{H} = (1, i)$.
* `Papers.arxiv_1605_00724.erratum_corollary1_dft_not_in_kpc`: Scoped to Section V's DFT-subset
  proof step (`globecom.tex`, lines 344–389): without $M_{tV} \mid N_V$ and $M_{tH} \mid N_H$,
  Kronecker DFT columns need not belong to $W_K = W_V \otimes W_H$ (at
  $M_{tV} = 1, M_{tH} = 3, N_V = 1, N_H = 2$).
* `Papers.arxiv_1605_00724.erratum_corollary1_no_orthogonal_pair`: Scoped to Section V's
  orthogonal-subset proof step: at $M_{tV} = 1, M_{tH} = 3, N_V = 1, N_H = 2$, $W_K$ contains no
  orthogonal pair at all (even though Corollary 1 itself still holds with full diversity $D = 3$
  via the tight-frame identity `kpc_tight_frame_sum`).
* `Papers.arxiv_1605_00724.erratum_corollary1_trivial_constellation_null_channel`: Proves the
  true failure boundary of Corollary 1: whenever $(M_{tV} \ge 2 \land N_V = 1)$ or
  $(M_{tH} \ge 2 \land N_H = 1)$, there exists a nonzero channel orthogonal to every codeword in
  $W_K$.
* `Papers.arxiv_1605_00724.erratum_corollary1_trivial_constellation_diversity_le_one`: Proves
  diversity-order collapse $D \le 1 < 2$ at $M_{tV} = 1, M_{tH} = 2, N_V = 1, N_H = 1$ on any
  i.i.d. Rayleigh fading channel.

## Source correspondence

* `globecom.tex` (`arXiv:1605.00724v1`): Section III (line 178), Section IV-A (Eq. (9)),
  and Section V (Corollary 1, lines 338–390).
-/

@[expose] public section

namespace Papers.arxiv_1605_00724

open Complex Real Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Counterexample for Section III (`globecom.tex`, line 178): at $M_{tV} = M_{tH} = 2$ and
$N_V = N_H = 2$, the $1/M_{tV}$ and $1/M_{tH}$ normalization gives
$\mathbf{w} = \mathbf{w}_V \otimes \mathbf{w}_H$ with $\|\mathbf{w}\|_2^2 = 1/4 \ne 1$,
violating the Equal Gain Transmission constraint (`IsEGT w` and `vecNormSq w = 1`). -/
theorem erratum_section3_normalization_counterexample :
    let w_V : Fin 2 → ℂ := fun m ↦ ((1 / (2 : ℝ) : ℝ) : ℂ) * pskSymbol 2 (m : ℕ)
    let w_H : Fin 2 → ℂ := fun m ↦ ((1 / (2 : ℝ) : ℝ) : ℂ) * pskSymbol 2 (m : ℕ)
    let w : Fin 2 × Fin 2 → ℂ := vecKron w_V w_H
    vecNormSq w = 1 / 4 ∧ vecNormSq w ≠ 1 := by
  intro w_V w_H w
  have hnorm_V : vecNormSq w_V = 1 / 2 := by
    rw [vecNormSq_def, Fin.sum_univ_two]
    simp only [w_V, norm_mul, Complex.norm_real, norm_pskSymbol, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hnorm_H : vecNormSq w_H = 1 / 2 := by
    rw [vecNormSq_def, Fin.sum_univ_two]
    simp only [w_H, norm_mul, Complex.norm_real, norm_pskSymbol, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hnorm_w : vecNormSq w = 1 / 4 := by
    dsimp only [w]
    rw [vecNormSq_vecKron]
    nlinarith
  exact ⟨hnorm_w, by linarith⟩

/-- Counterexample for Section IV-A, Eq. (9) (`globecom.tex`, line 226): on the complex channel
$\mathbf{H} = (1, i)$, codeword $\mathbf{v}_1 = (1, -i)$ strictly outperforms
$\mathbf{v}_2 = (1, i)$ in beamforming SNR gain ($2 > 0$) and under the conjugate-transposed
GLRT metric (`star ∘ H`, $0 < 2$), whereas omitting conjugation (literal $\mathbf{H}^T$) strictly
reverses the ranking ($2 > 0$). -/
theorem erratum_eq9_transpose_reverses_ranking :
    let H : Fin 2 → ℂ := ![1, Complex.I]
    let v₁ : Fin 2 → ℂ := ![1, -Complex.I]
    let v₂ : Fin 2 → ℂ := ![1, Complex.I]
    beamformingGain H v₂ < beamformingGain H v₁ ∧
      glrtMetric (fun i ↦ star (H i)) v₁ < glrtMetric (fun i ↦ star (H i)) v₂ ∧
      glrtMetric H v₂ < glrtMetric H v₁ := by
  intro H v₁ v₂
  have hv₁ : v₁ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [v₁] at this
  have hv₂ : v₂ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [v₂] at this
  have hnv₁ : vecNormSq v₁ = 2 := by simp [vecNormSq_def, Fin.sum_univ_two, v₁]; norm_num
  have hnH : vecNormSq H = 2 := by simp [vecNormSq_def, Fin.sum_univ_two, H]; norm_num
  have hnHs : vecNormSq (fun i ↦ star (H i)) = 2 := by
    simp [vecNormSq_def, Fin.sum_univ_two, H]; norm_num
  have hcp₁ : channelPair H v₁ = 2 := by simp [channelPair_def, Fin.sum_univ_two, H, v₁]; norm_num
  have hcp₂ : channelPair H v₂ = 0 := by simp [channelPair_def, Fin.sum_univ_two, H, v₂]
  have hhi₁ : hermInner H v₁ = 0 := by simp [hermInner_def, Fin.sum_univ_two, H, v₁]
  have hhi₂ : hermInner H v₂ = 2 := by simp [hermInner_def, Fin.sum_univ_two, H, v₂]; norm_num
  have hg₁ : beamformingGain H v₁ = 2 := by rw [beamformingGain_def, hcp₁, hnv₁]; norm_num
  have hg₂ : beamformingGain H v₂ = 0 := by rw [beamformingGain_def, hcp₂, hnH]; norm_num
  have hglrt_s₁ : glrtMetric (fun i ↦ star (H i)) v₁ = 0 := by
    rw [glrtMetric_eq _ _ hv₁, hnHs, hermInner_star_eq_channelPair, hcp₁, hnv₁]; norm_num
  have hglrt_s₂ : glrtMetric (fun i ↦ star (H i)) v₂ = 2 := by
    rw [glrtMetric_eq _ _ hv₂, hnHs, hermInner_star_eq_channelPair, hcp₂, hnH]; norm_num
  have hglrt_t₁ : glrtMetric H v₁ = 2 := by
    rw [glrtMetric_eq _ _ hv₁, hnH, hhi₁, hnv₁]; norm_num
  have hglrt_t₂ : glrtMetric H v₂ = 0 := by
    rw [glrtMetric_eq _ _ hv₂, hnH, hhi₂]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma pskSymbol_two_im_eq_zero (k : ℤ) : (pskSymbol 2 k).im = 0 := by
  rw [pskSymbol_def]
  have harg : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) / ((2 : ℕ) : ℂ) =
      (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_int_mul_pi]

/-- Proof-step witness for Section V, Corollary 1 (`globecom.tex`, lines 344–389): when
$M_{tV} = 1, M_{tH} = 3, N_V = 1, N_H = 2$ (so $M_{tH} \nmid N_H$), column $(0, 1)$ of the
Kronecker DFT matrix $U_V \otimes U_H$ does not belong to `kpcCodebook 1 3 1 2`. This shows
the paper's DFT-containment proof step requires divisibility, even though Corollary 1 itself
still holds here with full diversity $D = 3$ via `kpc_tight_frame_sum`. -/
theorem erratum_corollary1_dft_not_in_kpc :
    (dftKronecker 1 3).col ((0 : Fin 1), (1 : Fin 3)) ∉ kpcCodebook 1 3 1 2 := by
  rintro ⟨w_V, _, w_H, ⟨g_H, _, rfl⟩, hcol⟩
  have h1 : (dftKronecker 1 3).col ((0 : Fin 1), (1 : Fin 3)) ((0 : Fin 1), (1 : Fin 3)) =
      vecKron w_V (pskCodeword 3 2 g_H) ((0 : Fin 1), (1 : Fin 3)) :=
    congr_fun hcol ((0 : Fin 1), (1 : Fin 3))
  have h0 : (dftKronecker 1 3).col ((0 : Fin 1), (1 : Fin 3)) ((0 : Fin 1), (0 : Fin 3)) =
      vecKron w_V (pskCodeword 3 2 g_H) ((0 : Fin 1), (0 : Fin 3)) :=
    congr_fun hcol ((0 : Fin 1), (0 : Fin 3))
  simp only [Matrix.col_apply, dftKronecker_apply,
    Matrix.dftMatrix_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_div, Complex.exp_zero, mul_one,
    Nat.cast_ofNat, Real.sqrt_one, vecKron_apply, pskCodeword_apply] at h0 h1
  norm_num at h0 h1
  have hratio : pskSymbol 2 (g_H 1 : ℕ) =
      Complex.exp (-2 * Real.pi * Complex.I / 3) * pskSymbol 2 (g_H 0 : ℕ) := by
    have hsqrt_ne : ((Real.sqrt 3 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hwV_ne : w_V 0 ≠ 0 := by
      intro hw0
      rw [hw0, mul_zero] at h0
      exact hsqrt_ne h0
    have h1' : w_V 0 * (((Real.sqrt 3 : ℂ)⁻¹) * pskSymbol 2 (g_H 1 : ℕ)) =
        Complex.exp (-2 * Real.pi * Complex.I / 3) *
          (w_V 0 * (((Real.sqrt 3 : ℂ)⁻¹) * pskSymbol 2 (g_H 0 : ℕ))) := by
      calc
        w_V 0 * (((Real.sqrt 3 : ℂ)⁻¹) * pskSymbol 2 (g_H 1 : ℕ))
            = (((Real.sqrt 3 : ℂ)⁻¹) * pskSymbol 2 (g_H 1 : ℕ)) * w_V 0 := by ring
        _ = (Real.sqrt 3 : ℂ)⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I) / 3) := h1.symm
        _ = Complex.exp (-2 * Real.pi * Complex.I / 3) * (Real.sqrt 3 : ℂ)⁻¹ := by ring
        _ = Complex.exp (-2 * Real.pi * Complex.I / 3) *
              (((Real.sqrt 3 : ℂ)⁻¹) * pskSymbol 2 (g_H 0 : ℕ) * w_V 0) := by
              conv_lhs => rw [h0]
        _ = Complex.exp (-2 * Real.pi * Complex.I / 3) *
              (w_V 0 * (((Real.sqrt 3 : ℂ)⁻¹) * pskSymbol 2 (g_H 0 : ℕ))) := by ring
    exact mul_left_cancel₀ hsqrt_ne (mul_left_cancel₀ hwV_ne (by linear_combination h1'))
  have him_lhs : (pskSymbol 2 (g_H 1 : ℕ)).im = 0 := pskSymbol_two_im_eq_zero _
  have him_rhs :
      (Complex.exp (-2 * Real.pi * Complex.I / 3) * pskSymbol 2 (g_H 0 : ℕ)).im ≠ 0 := by
    have harg : (-2 : ℂ) * Real.pi * Complex.I / 3 =
        ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      pskSymbol_two_im_eq_zero, mul_zero, zero_add, Real.sin_neg]
    have hsin_ne : Real.sin (2 * Real.pi / 3) ≠ 0 := by
      have hsin_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        have hpi_sub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [hpi_sub, Real.sin_pi_sub, Real.sin_pi_div_three]
      rw [hsin_val]
      positivity
    have hre_ne : (pskSymbol 2 (g_H 0 : ℕ)).re ≠ 0 := by
      intro hre0
      have hnorm1 : ‖pskSymbol 2 (g_H 0 : ℕ)‖ = 1 := norm_pskSymbol 2 _
      have hsq : (pskSymbol 2 (g_H 0 : ℕ)).re ^ 2 + (pskSymbol 2 (g_H 0 : ℕ)).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm1, one_pow]
      rw [hre0, pskSymbol_two_im_eq_zero] at hsq
      norm_num at hsq
    exact mul_ne_zero (neg_ne_zero.mpr hsin_ne) hre_ne
  rw [hratio] at him_lhs
  exact him_rhs him_lhs

/-- Proof-step witness at $M_{tV} = 1, M_{tH} = 3, N_V = 1, N_H = 2$: the KPC $W_K$ contains
no orthogonal pair of codewords at all (every pairwise Hermitian inner product is an odd integer
multiple of $1/3$), so Love & Heath's orthogonal-subset proof step cannot apply directly even
though `kpcCodebook 1 3 1 2` still achieves full diversity $D = 3$ via `kpc_tight_frame_sum`. -/
theorem erratum_corollary1_no_orthogonal_pair :
    ∀ u ∈ kpcCodebook 1 3 1 2, ∀ v ∈ kpcCodebook 1 3 1 2, hermInner u v ≠ 0 := by
  rintro u ⟨w_Vu, ⟨g_Vu, _, rfl⟩, w_Hu, ⟨g_Hu, _, rfl⟩, rfl⟩
    v ⟨w_Vv, ⟨g_Vv, _, rfl⟩, w_Hv, ⟨g_Hv, _, rfl⟩, rfl⟩
  have hpsk2_one : pskSymbol 2 1 = -1 := by
    rw [pskSymbol_def]
    have hpi : (2 : ℂ) * Real.pi * Complex.I * (1 : ℤ) / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [hpi, Complex.exp_pi_mul_I]
  have hsign : ∀ (a b : Fin 2),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        star (pskSymbol 2 (a : ℕ)) * pskSymbol 2 (b : ℕ) = (s : ℂ) := by
    intro a b
    fin_cases a <;> fin_cases b
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp
    · refine ⟨-1, Or.inr rfl, ?_⟩
      change star (pskSymbol 2 0) * pskSymbol 2 1 = ((-1 : ℤ) : ℂ)
      rw [pskSymbol_zero, hpsk2_one]
      norm_num
    · refine ⟨-1, Or.inr rfl, ?_⟩
      change star (pskSymbol 2 1) * pskSymbol 2 0 = ((-1 : ℤ) : ℂ)
      rw [pskSymbol_zero, hpsk2_one]
      norm_num
    · refine ⟨1, Or.inl rfl, ?_⟩
      change star (pskSymbol 2 1) * pskSymbol 2 1 = ((1 : ℤ) : ℂ)
      rw [hpsk2_one]
      norm_num
  have hcoord : ∀ m : Fin 3,
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        star (vecKron (pskCodeword 1 1 g_Vu) (pskCodeword 3 2 g_Hu) (0, m)) *
          vecKron (pskCodeword 1 1 g_Vv) (pskCodeword 3 2 g_Hv) (0, m) =
            ((1 / 3 : ℝ) : ℂ) * (s : ℂ) := by
    intro m
    obtain ⟨s, hs, hsym⟩ := hsign (g_Hu m) (g_Hv m)
    refine ⟨s, hs, ?_⟩
    have hv0 : g_Vu 0 = 0 := Subsingleton.elim _ _
    have hw0 : g_Vv 0 = 0 := Subsingleton.elim _ _
    simp only [vecKron_apply, pskCodeword_apply, hv0, hw0, Fin.val_zero, Nat.cast_zero,
      pskSymbol_zero, mul_one]
    norm_num
    have hsq : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = 1 / 3 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    calc
      ((Real.sqrt 3 : ℂ)⁻¹) * (starRingEnd ℂ) (pskSymbol 2 (g_Hu m : ℕ)) *
          (((Real.sqrt 3 : ℂ)⁻¹) * pskSymbol 2 (g_Hv m : ℕ))
          = (((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹)) *
              (star (pskSymbol 2 (g_Hu m : ℕ)) * pskSymbol 2 (g_Hv m : ℕ)) := by
              rw [Complex.star_def]
              ring
      _ = 1 / 3 * (s : ℂ) := by rw [hsq, hsym]
  obtain ⟨s₀, hs₀, hc₀⟩ := hcoord 0
  obtain ⟨s₁, hs₁, hc₁⟩ := hcoord 1
  obtain ⟨s₂, hs₂, hc₂⟩ := hcoord 2
  rw [hermInner_def, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three,
    hc₀, hc₁, hc₂]
  intro hzero
  have hsum_ne : (s₀ : ℂ) + (s₁ : ℂ) + (s₂ : ℂ) ≠ 0 := by
    intro hs_zero
    have hs_int : s₀ + s₁ + s₂ = 0 := by exact_mod_cast hs_zero
    omega
  have h13_ne : ((1 / 3 : ℝ) : ℂ) ≠ 0 := by norm_num
  apply hsum_ne
  apply mul_left_cancel₀ h13_ne
  linear_combination hzero

/-- True failure boundary for Section V, Corollary 1: whenever a multi-antenna dimension uses a
trivial $1$-PSK constellation ($(M_{tV} \ge 2 \land N_V = 1)$ or $(M_{tH} \ge 2 \land N_H = 1)$),
there exists a nonzero channel $\mathbf{H}$ with $\|\mathbf{H}\|_2^2 = 2$ that lies in the exact
null space of every codeword in `kpcCodebook M_tV M_tH N_V N_H`. -/
theorem erratum_corollary1_trivial_constellation_null_channel
    {M_tV M_tH N_V N_H : ℕ} [NeZero M_tV] [NeZero M_tH] [NeZero N_V] [NeZero N_H]
    (hfail : (2 ≤ M_tV ∧ N_V = 1) ∨ (2 ≤ M_tH ∧ N_H = 1)) :
    ∃ H : Fin M_tV × Fin M_tH → ℂ,
      vecNormSq H = 2 ∧
      ∀ w ∈ kpcCodebook M_tV M_tH N_V N_H, beamformingGain H w = 0 := by
  classical
  rcases hfail with ⟨hMV, rfl⟩ | ⟨hMH, rfl⟩
  · let n₀ : Fin M_tV := ⟨0, by omega⟩
    let n₁ : Fin M_tV := ⟨1, by omega⟩
    let m₀ : Fin M_tH := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M_tH)⟩
    have hn_ne : n₀ ≠ n₁ := by intro h; have := congr_arg Fin.val h; simp [n₀, n₁] at this
    let H : Fin M_tV × Fin M_tH → ℂ := fun p ↦
      if p = (n₀, m₀) then 1 else if p = (n₁, m₀) then -1 else 0
    refine ⟨H, ?_, ?_⟩
    · have hpair_ne : (n₀, m₀) ≠ (n₁, m₀) := fun h ↦ hn_ne (congr_arg Prod.fst h)
      have hsum : vecNormSq H = ‖H (n₀, m₀)‖ ^ 2 + ‖H (n₁, m₀)‖ ^ 2 := by
        rw [vecNormSq_def]
        have hsub : Finset.sum Finset.univ (fun p : Fin M_tV × Fin M_tH ↦ ‖H p‖ ^ 2) =
            Finset.sum ({(n₀, m₀), (n₁, m₀)} : Finset (Fin M_tV × Fin M_tH))
              (fun p ↦ ‖H p‖ ^ 2) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [H, hp.1, hp.2]
        rw [hsub, Finset.sum_pair hpair_ne]
      rw [hsum]
      simp [H, hpair_ne.symm]
      norm_num
    · intro w hw
      rcases hw with ⟨w_V, ⟨g_V, _, rfl⟩, w_H, ⟨g_H, _, rfl⟩, rfl⟩
      have hpair_ne : (n₀, m₀) ≠ (n₁, m₀) := fun h ↦ hn_ne (congr_arg Prod.fst h)
      have hcp :
          channelPair H (vecKron (pskCodeword M_tV 1 g_V) (pskCodeword M_tH N_H g_H)) = 0 := by
        rw [channelPair_def]
        have hsub :
            Finset.sum Finset.univ
              (fun p : Fin M_tV × Fin M_tH ↦
                H p * vecKron (pskCodeword M_tV 1 g_V) (pskCodeword M_tH N_H g_H) p) =
            Finset.sum ({(n₀, m₀), (n₁, m₀)} : Finset (Fin M_tV × Fin M_tH))
              (fun p ↦ H p * vecKron (pskCodeword M_tV 1 g_V) (pskCodeword M_tH N_H g_H) p) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [H, hp.1, hp.2]
        rw [hsub, Finset.sum_pair hpair_ne]
        have hg0 : g_V n₀ = 0 := Subsingleton.elim _ _
        have hg1 : g_V n₁ = 0 := Subsingleton.elim _ _
        simp [H, hpair_ne.symm, vecKron_apply, pskCodeword_apply, hg0, hg1]
      simp [beamformingGain_def, hcp]
  · let n₀ : Fin M_tV := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M_tV)⟩
    let m₀ : Fin M_tH := ⟨0, by omega⟩
    let m₁ : Fin M_tH := ⟨1, by omega⟩
    have hm_ne : m₀ ≠ m₁ := by intro h; have := congr_arg Fin.val h; simp [m₀, m₁] at this
    let H : Fin M_tV × Fin M_tH → ℂ := fun p ↦
      if p = (n₀, m₀) then 1 else if p = (n₀, m₁) then -1 else 0
    refine ⟨H, ?_, ?_⟩
    · have hpair_ne : (n₀, m₀) ≠ (n₀, m₁) := fun h ↦ hm_ne (congr_arg Prod.snd h)
      have hsum : vecNormSq H = ‖H (n₀, m₀)‖ ^ 2 + ‖H (n₀, m₁)‖ ^ 2 := by
        rw [vecNormSq_def]
        have hsub : Finset.sum Finset.univ (fun p : Fin M_tV × Fin M_tH ↦ ‖H p‖ ^ 2) =
            Finset.sum ({(n₀, m₀), (n₀, m₁)} : Finset (Fin M_tV × Fin M_tH))
              (fun p ↦ ‖H p‖ ^ 2) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [H, hp.1, hp.2]
        rw [hsub, Finset.sum_pair hpair_ne]
      rw [hsum]
      simp [H, hpair_ne.symm]
      norm_num
    · intro w hw
      rcases hw with ⟨w_V, ⟨g_V, _, rfl⟩, w_H, ⟨g_H, _, rfl⟩, rfl⟩
      have hpair_ne : (n₀, m₀) ≠ (n₀, m₁) := fun h ↦ hm_ne (congr_arg Prod.snd h)
      have hcp :
          channelPair H (vecKron (pskCodeword M_tV N_V g_V) (pskCodeword M_tH 1 g_H)) = 0 := by
        rw [channelPair_def]
        have hsub :
            Finset.sum Finset.univ
              (fun p : Fin M_tV × Fin M_tH ↦
                H p * vecKron (pskCodeword M_tV N_V g_V) (pskCodeword M_tH 1 g_H) p) =
            Finset.sum ({(n₀, m₀), (n₀, m₁)} : Finset (Fin M_tV × Fin M_tH))
              (fun p ↦ H p * vecKron (pskCodeword M_tV N_V g_V) (pskCodeword M_tH 1 g_H) p) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [H, hp.1, hp.2]
        rw [hsub, Finset.sum_pair hpair_ne]
        have hg0 : g_H m₀ = 0 := Subsingleton.elim _ _
        have hg1 : g_H m₁ = 0 := Subsingleton.elim _ _
        simp [H, hpair_ne.symm, vecKron_apply, pskCodeword_apply, hg0, hg1]
      simp [beamformingGain_def, hcp]

/-- True diversity-order collapse at $M_{tV} = 1, M_{tH} = 2, N_V = 1, N_H = 1$: since
`kpcCodebook 1 2 1 1` is a singleton `{w₀}` with `w₀ = (1/√2, 1/√2)`, the effective projected
channel `Z = (H(0,0) + H(0,1)) / √2` is a single scalar $\mathcal{CN}(0, 1)$ Rayleigh variable,
so any achievable diversity order satisfies $D \le 1 < 2 = M_t$. -/
theorem erratum_corollary1_trivial_constellation_diversity_le_one
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → Fin 1 × Fin 2 → ℂ}
    (hRayleigh : IsIIDRayleighChannel μ H)
    {Pe : ℝ → ℝ} {PeCond : ℝ → ℝ → ℝ} {g : Ω → ℝ}
    {c_lo a_hi D : ℝ} (hc_lo : 0 < c_lo) (ha_hi : 0 < a_hi)
    (hPe_eq : ∀ γ > 0, Pe γ = ∫ ω, PeCond γ (g ω) ∂μ)
    (hPe_int : ∀ γ > 0, Integrable (fun ω ↦ PeCond γ (g ω)) μ)
    (hcond_lo : ∀ γ > 0, ∀ x ≥ 0, c_lo * Real.exp (-a_hi * γ * x) ≤ PeCond γ x)
    (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg_le_kpc : ∀ ω, ∃ w ∈ kpcCodebook 1 2 1 1, g ω ≤ beamformingGain (H ω) w)
    (hdiv : AchievesDiversityOrder Pe D) :
    D ≤ 1 := by
  let w₀ : Fin 1 × Fin 2 → ℂ := vecKron (pskCodeword 1 1 0) (pskCodeword 2 1 0)
  let Z : Ω → Fin 1 → ℂ := fun ω _ ↦ channelPair (H ω) w₀
  have hw₀_unique : ∀ w ∈ kpcCodebook 1 2 1 1, w = w₀ := by
    rintro w ⟨w_V, ⟨g_V, _, rfl⟩, w_H, ⟨g_H, _, rfl⟩, rfl⟩
    have hgV : g_V = 0 := Subsingleton.elim _ _
    have hgH : g_H = 0 := Subsingleton.elim _ _
    rw [hgV, hgH]
  have hw₀_norm : vecNormSq w₀ = 1 :=
    vecNormSq_eq_one_of_mem_kpcCodebook ⟨_, ⟨0, rfl, rfl⟩, _, ⟨0, rfl, rfl⟩, rfl⟩
  have hZ_re : ∀ ω, (Z ω 0).re =
      (1 / Real.sqrt 2) * ((H ω (0, 0)).re + (H ω (0, 1)).re) := by
    intro ω
    have hcp : channelPair (H ω) w₀ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (H ω (0, 0) + H ω (0, 1)) := by
      simp only [channelPair_def, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        w₀, vecKron_apply, pskCodeword_apply, Pi.zero_apply, Fin.val_zero, Nat.cast_zero,
        pskSymbol_zero, mul_one, Nat.cast_one, Real.sqrt_one, div_one, Complex.ofReal_one]
      ring
    change (channelPair (H ω) w₀).re = _
    rw [hcp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re]
  have hZ_im : ∀ ω, (Z ω 0).im =
      (1 / Real.sqrt 2) * ((H ω (0, 0)).im + (H ω (0, 1)).im) := by
    intro ω
    have hcp : channelPair (H ω) w₀ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (H ω (0, 0) + H ω (0, 1)) := by
      simp only [channelPair_def, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        w₀, vecKron_apply, pskCodeword_apply, Pi.zero_apply, Fin.val_zero, Nat.cast_zero,
        pskSymbol_zero, mul_one, Nat.cast_one, Real.sqrt_one, div_one, Complex.ofReal_one]
      ring
    change (channelPair (H ω) w₀).im = _
    rw [hcp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im]
  have hZ_rayleigh : IsIIDRayleighChannel μ Z := by
    rcases hRayleigh with ⟨hprob, hX_meas, hX_indep, hX_law⟩
    let X : (Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2) → Ω → ℝ := fun p ω ↦
      Sum.elim (fun i ↦ (H ω i).re) (fun i ↦ (H ω i).im) p
    let Y : Fin 1 ⊕ Fin 1 → Ω → ℝ := fun p ω ↦
      Sum.elim (fun i ↦ (Z ω i).re) (fun i ↦ (Z ω i).im) p
    have hY_inl : Y (Sum.inl 0) = fun ω ↦
        (1 / Real.sqrt 2) * (X (Sum.inl (0, 0)) ω + X (Sum.inl (0, 1)) ω) := by
      funext ω; exact hZ_re ω
    have hY_inr : Y (Sum.inr 0) = fun ω ↦
        (1 / Real.sqrt 2) * (X (Sum.inr (0, 0)) ω + X (Sum.inr (0, 1)) ω) := by
      funext ω; exact hZ_im ω
    have hY_meas : ∀ p, Measurable (Y p) := by
      intro p
      rcases p with i | i
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [hY_inl]
        exact measurable_const.mul ((hX_meas _).add (hX_meas _))
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [hY_inr]
        exact measurable_const.mul ((hX_meas _).add (hX_meas _))
    have hscale_law : ∀ (p₁ p₂ : (Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2)), p₁ ≠ p₂ →
        μ.map (fun ω ↦ (1 / Real.sqrt 2) * (X p₁ ω + X p₂ ω)) = gaussianReal 0 (1 / 2) := by
      intro p₁ p₂ hne
      have hind12 : IndepFun (X p₁) (X p₂) μ := hX_indep.indepFun hne
      have hlaw1 : HasLaw (X p₁) (gaussianReal 0 (1 / 2)) μ :=
        ⟨(hX_meas p₁).aemeasurable, hX_law p₁⟩
      have hlaw2 : HasLaw (X p₂) (gaussianReal 0 (1 / 2)) μ :=
        ⟨(hX_meas p₂).aemeasurable, hX_law p₂⟩
      have hsum_law : HasLaw (X p₁ + X p₂) (gaussianReal 0 1) μ := by
        refine ⟨((hX_meas p₁).add (hX_meas p₂)).aemeasurable, ?_⟩
        have hadd := gaussianReal_add_gaussianReal_of_indepFun hind12 hlaw1 hlaw2
        convert hadd using 2 <;> norm_num
      have hmul_law := gaussianReal_const_mul hsum_law (1 / Real.sqrt 2)
      convert hmul_law.map_eq using 2
      · norm_num
      · ext
        simp [one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hY_law : ∀ p, μ.map (Y p) = gaussianReal 0 (1 / 2) := by
      intro p
      rcases p with i | i
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [hY_inl]
        exact hscale_law (Sum.inl (0, 0)) (Sum.inl (0, 1)) (by decide)
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [hY_inr]
        exact hscale_law (Sum.inr (0, 0)) (Sum.inr (0, 1)) (by decide)
    have hY_indep : iIndepFun Y μ := by
      let S_re : Finset ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2)) :=
        {Sum.inl (0, 0), Sum.inl (0, 1)}
      let S_im : Finset ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2)) :=
        {Sum.inr (0, 0), Sum.inr (0, 1)}
      have hdisj : Disjoint S_re S_im := by decide
      have hblock := hX_indep.indepFun_finset S_re S_im hdisj hX_meas
      let f_re : (S_re → ℝ) → ℝ := fun v ↦
        (1 / Real.sqrt 2) * (v ⟨Sum.inl (0, 0), by simp [S_re]⟩ +
          v ⟨Sum.inl (0, 1), by simp [S_re]⟩)
      let f_im : (S_im → ℝ) → ℝ := fun v ↦
        (1 / Real.sqrt 2) * (v ⟨Sum.inr (0, 0), by simp [S_im]⟩ +
          v ⟨Sum.inr (0, 1), by simp [S_im]⟩)
      have hf_re_meas : Measurable f_re :=
        measurable_const.mul ((measurable_pi_apply _).add (measurable_pi_apply _))
      have hf_im_meas : Measurable f_im :=
        measurable_const.mul ((measurable_pi_apply _).add (measurable_pi_apply _))
      have hind_re_im : IndepFun (Y (Sum.inl 0)) (Y (Sum.inr 0)) μ := by
        simpa only [Function.comp_def, f_re, f_im, hY_inl, hY_inr] using
          hblock.comp hf_re_meas hf_im_meas
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro s sets hsets
      by_cases h0 : Sum.inl (0 : Fin 1) ∈ s <;> by_cases h1 : Sum.inr (0 : Fin 1) ∈ s
      · have hs : s = {Sum.inl 0, Sum.inr 0} := by
          ext p; rcases p with i | i <;> fin_cases i <;> simp [h0, h1]
        rw [hs, Finset.prod_pair (by decide : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ Sum.inr 0),
          Finset.set_biInter_insert, Finset.set_biInter_singleton]
        exact hind_re_im.measure_inter_preimage_eq_mul _ _ (hsets _ h0) (hsets _ h1)
      · have hs : s = {Sum.inl 0} := by
          ext p; rcases p with i | i <;> fin_cases i <;> simp [h0, h1]
        simp [hs]
      · have hs : s = {Sum.inr 0} := by
          ext p; rcases p with i | i <;> fin_cases i <;> simp [h0, h1]
        simp [hs]
      · have hs : s = ∅ := by
          ext p; rcases p with i | i <;> fin_cases i <;> simp [h0, h1]
        simp [hs]
    exact ⟨hprob, hY_meas, hY_indep, hY_law⟩
  have hg_le_Z : ∀ ω, g ω ≤ vecNormSq (Z ω) := by
    intro ω
    obtain ⟨w, hw, hle⟩ := hg_le_kpc ω
    rw [hw₀_unique w hw, beamformingGain_def, hw₀_norm, div_one] at hle
    simpa [vecNormSq_def, Z] using hle
  have hD := diversityOrder_le_numAntennas hZ_rayleigh hc_lo ha_hi hPe_eq hPe_int hcond_lo
    hg_nonneg hg_le_Z hdiv
  simpa using hD

end Papers.arxiv_1605_00724
